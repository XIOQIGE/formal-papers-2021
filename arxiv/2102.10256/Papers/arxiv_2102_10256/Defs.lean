module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Generalized Group Testing: Models, Designs, and Structural Parameters

Foundational definitions, structural parameter relations, sensitivity and concentration
functionals, and canonical finite probability models for non-adaptive generalized group testing
with monotone probabilistic measurement functions `f : ℕ → ℝ`.

## Main declarations

- **Measurement functions & noise regimes**: `classicalTestFn`, `linearGapTestFn`,
  `classicalNoisyTestFn`, `thresholdTestFn`, `linearTestFn`, `powerLinearTestFn`,
  `IsNoisyTestFn`, `IsNoiselessTestFn`, `IsOneSidedNoiselessTestFn`, `IsNearNoiselessFamily`,
  `IsOneSidedNearNoiselessFamily`.
- **Bernoulli test design & structural bounds**: `itemInclPosProbNonDef`, `itemInclPosProbDef`,
  `itemExclPosProbNonDef`, `itemExclPosProbDef`, `itemInclSensitivity`, `itemExclSensitivity`,
  `minTestSensitivity`, `inclParticipation`, `exclParticipation`, `reqTests`, `reqTestsRule1`,
  `reqTestsRule2`, `reqTestsUpper`, `optDesignProb`, `relation_quantities_prob_chain`,
  `itemExclSensitivity_eq`, `max_sensitivity_le_minTestSensitivity`, `reqTestsUpper_le_3606`.
- **Sensitivity & concentration parameters**: `intervalBeta`, `sensitivityParam`,
  `ofReal_sensitivityParam_eq_iInf`, `hypergeomTestMean`, `hypergeomTestVar`, `optPoolSize`,
  `concentrationParam`, `hypergeomTestMean_eq_integral`, `hypergeomTestVar_eq_variance`,
  `one_le_concentrationParam`.
- **Combinatorial decoding & finite probability models**: `poolSize`, `poolDefectives`,
  `itemInclTests`, `itemInclPosTests`, `itemExclTests`, `itemExclPosTests`, `decodeRule1`,
  `decodeRule2`, `bernoulliDecode`, `uniformDefectivePMF`, `bernoulliBitPMF`,
  `bernoulliMatrixPMF`, `testOutcomePMF`, `bernoulliDesignPMF`, `bernoulliDesignMeasure`,
  `nonAdaptiveTrialPMF`, `nonAdaptiveTrialMeasure`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{f(x)_classical}`,
  `problem_formulation.tex`, `\label{ex:dwf}` (`main_results.tex`):
  test functions and noise predicates.
- `\label{eq:def:p-p+}`,
  `\label{eq:def:m}`–`\label{eq:def:cpn}` (`test_design.tex`, `lem_convert_delta_nabla.tex`,
  `proof_of_algo_error.tex`, `proof_coros.tex`): Bernoulli design parameters and `optDesignProb`.
- `\label{eq:def:beta}`, `\label{eq:cv:def:X*}`
  (`main_results.tex`, `lem_existence_final.tex`, `converse.tex`):
  `intervalBeta`, `sensitivityParam`, `hypergeomTestMean`, `hypergeomTestVar`, `optPoolSize`,
  `concentrationParam`.
- `problem_formulation.tex`,
  `\label{eq:classification_large_q}` (`test_design.tex`): decoding rules and finite PMFs/measures.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_10256

/-! ### Test functions and noise classification -/

/-- Classical noiseless disjunctive measurement function (`0` at `0`, `1` at `x ≥ 1`). -/
def classicalTestFn : ℕ → ℝ := fun x ↦ if x = 0 then 0 else 1
lemma classicalTestFn_def : classicalTestFn = fun x ↦ if x = 0 then 0 else 1 := rfl
lemma classicalTestFn_apply (x : ℕ) : classicalTestFn x = if x = 0 then 0 else 1 := rfl
@[simp, grind =] lemma classicalTestFn_zero : classicalTestFn 0 = 0 := rfl
@[simp, grind =] lemma classicalTestFn_of_ne_zero {x : ℕ} (hx : x ≠ 0) :
    classicalTestFn x = 1 := ite_eq_right hx
@[simp, grind =] lemma classicalTestFn_succ (x : ℕ) : classicalTestFn (x + 1) = 1 := rfl
lemma classicalTestFn_of_one_le {x : ℕ} (hx : 1 ≤ x) : classicalTestFn x = 1 :=
  ite_eq_right (Nat.ne_of_gt hx)
/-- `classicalTestFn` is monotone on `ℕ`. -/
lemma monotone_classicalTestFn : Monotone classicalTestFn := by
  intro x y hxy; by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0 <;> simp [hy]
  · simp [hx, show y ≠ 0 by omega]
/-- `classicalTestFn` takes values in `[0, 1]`. -/
lemma classicalTestFn_mem_Icc (x : ℕ) : classicalTestFn x ∈ Set.Icc 0 1 := by
  by_cases hx : x = 0 <;> simp [hx]

/-- Linear-gap measurement function (`0` up to `l`, linear on `(l, u)`, `1` from `u`). -/
def linearGapTestFn (l u : ℕ) : ℕ → ℝ :=
  fun x ↦ if x ≤ l then 0 else if x < u then ((x : ℝ) - l) / ((u : ℝ) - l) else 1
lemma linearGapTestFn_def (l u : ℕ) : linearGapTestFn l u =
    fun x ↦ if x ≤ l then 0 else if x < u then ((x : ℝ) - l) / ((u : ℝ) - l) else 1 := rfl
lemma linearGapTestFn_apply (l u x : ℕ) : linearGapTestFn l u x =
    if x ≤ l then 0 else if x < u then ((x : ℝ) - l) / ((u : ℝ) - l) else 1 := rfl
@[simp] lemma linearGapTestFn_of_le {l u x : ℕ} (hx : x ≤ l) : linearGapTestFn l u x = 0 :=
  ite_eq_left hx
@[simp] lemma linearGapTestFn_of_lt_of_lt {l u x : ℕ} (hlx : l < x) (hxu : x < u) :
    linearGapTestFn l u x = ((x : ℝ) - l) / ((u : ℝ) - l) := by
  rw [linearGapTestFn_apply, ite_eq_right (not_le.mpr hlx), ite_eq_left hxu]
@[simp] lemma linearGapTestFn_of_ge {l u x : ℕ} (hlu : l < u) (hux : u ≤ x) :
    linearGapTestFn l u x = 1 := by
  rw [linearGapTestFn_apply, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hux)]
/-- `linearGapTestFn l u` is monotone whenever `l < u`. -/
lemma monotone_linearGapTestFn {l u : ℕ} (hlu : l < u) : Monotone (linearGapTestFn l u) := by
  intro x y hxy; have hden : (0 : ℝ) < (u : ℝ) - l := sub_pos.mpr (Nat.cast_lt.mpr hlu)
  by_cases hxl : x ≤ l
  · rw [linearGapTestFn_of_le hxl]; by_cases hyl : y ≤ l
    · rw [linearGapTestFn_of_le hyl]
    · by_cases hyu : y < u
      · rw [linearGapTestFn_of_lt_of_lt (not_le.mp hyl) hyu]
        exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hden.le
      · rw [linearGapTestFn_of_ge hlu (not_lt.mp hyu)]; norm_num
  · have hlx : l < x := not_le.mp hxl; by_cases hxu : x < u
    · rw [linearGapTestFn_of_lt_of_lt hlx hxu]; by_cases hyu : y < u
      · rw [linearGapTestFn_of_lt_of_lt (lt_of_lt_of_le hlx hxy) hyu]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hxy) _) hden.le
      · rw [linearGapTestFn_of_ge hlu (not_lt.mp hyu)]
        exact (div_le_one hden).mpr (sub_le_sub_right (Nat.cast_le.mpr hxu.le) _)
    · rw [linearGapTestFn_of_ge hlu (not_lt.mp hxu),
        linearGapTestFn_of_ge hlu (le_trans (not_lt.mp hxu) hxy)]
/-- `linearGapTestFn l u` takes values in `[0, 1]` whenever `l < u`. -/
lemma linearGapTestFn_mem_Icc {l u : ℕ} (hlu : l < u) (x : ℕ) :
    linearGapTestFn l u x ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · simpa [linearGapTestFn_of_le (Nat.zero_le l)] using monotone_linearGapTestFn hlu (Nat.zero_le x)
  · by_cases hxu : x ≤ u
    · simpa [linearGapTestFn_of_ge hlu le_rfl] using monotone_linearGapTestFn hlu hxu
    · rw [linearGapTestFn_of_ge hlu (by omega)]

/-- Classical noisy measurement function (`a` at `0`, `b` at `x ≥ 1`). -/
def classicalNoisyTestFn (a b : ℝ) : ℕ → ℝ := fun x ↦ if x = 0 then a else b
lemma classicalNoisyTestFn_def (a b : ℝ) :
    classicalNoisyTestFn a b = fun x ↦ if x = 0 then a else b := rfl
lemma classicalNoisyTestFn_apply (a b : ℝ) (x : ℕ) :
    classicalNoisyTestFn a b x = if x = 0 then a else b := rfl
@[simp, grind =] lemma classicalNoisyTestFn_zero (a b : ℝ) : classicalNoisyTestFn a b 0 = a := rfl
@[simp, grind =] lemma classicalNoisyTestFn_of_ne_zero (a b : ℝ) {x : ℕ} (hx : x ≠ 0) :
    classicalNoisyTestFn a b x = b := ite_eq_right hx
@[simp, grind =] lemma classicalNoisyTestFn_succ (a b : ℝ) (x : ℕ) :
    classicalNoisyTestFn a b (x + 1) = b := rfl
/-- `classicalNoisyTestFn a b` is monotone when `a ≤ b`. -/
lemma monotone_classicalNoisyTestFn {a b : ℝ} (hab : a ≤ b) :
    Monotone (classicalNoisyTestFn a b) := by
  intro x y hxy; by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0 <;> simp [hy, hab]
  · simp [hx, show y ≠ 0 by omega]
/-- `classicalNoisyTestFn a b` takes values in `[0, 1]` when `0 ≤ a ≤ b ≤ 1`. -/
lemma classicalNoisyTestFn_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (x : ℕ) :
    classicalNoisyTestFn a b x ∈ Set.Icc 0 1 := by
  by_cases hx : x = 0 <;> simp [hx] <;> constructor <;> linarith

/-- Threshold measurement function (`0` for `x ≤ l`, `1` for `x > l`). -/
def thresholdTestFn (l : ℕ) : ℕ → ℝ := fun x ↦ if x ≤ l then 0 else 1
lemma thresholdTestFn_def (l : ℕ) : thresholdTestFn l = fun x ↦ if x ≤ l then 0 else 1 := rfl
lemma thresholdTestFn_apply (l x : ℕ) : thresholdTestFn l x = if x ≤ l then 0 else 1 := rfl
@[simp, grind =] lemma thresholdTestFn_zero : thresholdTestFn 0 = classicalTestFn := by
  ext x; simp [thresholdTestFn_apply, classicalTestFn_apply]
@[simp] lemma thresholdTestFn_of_le {l x : ℕ} (hx : x ≤ l) : thresholdTestFn l x = 0 :=
  ite_eq_left hx
@[simp] lemma thresholdTestFn_of_lt {l x : ℕ} (hx : l < x) : thresholdTestFn l x = 1 :=
  ite_eq_right (not_le.mpr hx)
/-- `thresholdTestFn l` is monotone for every threshold `l`. -/
lemma monotone_thresholdTestFn (l : ℕ) : Monotone (thresholdTestFn l) := by
  intro x y hxy; by_cases hy : y ≤ l
  · rw [thresholdTestFn_of_le (le_trans hxy hy), thresholdTestFn_of_le hy]
  · rw [thresholdTestFn_of_lt (not_le.mp hy)]
    by_cases hx : x ≤ l <;> simp [thresholdTestFn_apply, hx]
/-- `thresholdTestFn l` takes values in `[0, 1]`. -/
lemma thresholdTestFn_mem_Icc (l x : ℕ) : thresholdTestFn l x ∈ Set.Icc 0 1 := by
  by_cases hx : x ≤ l <;> simp [thresholdTestFn_apply, hx]

/-- Linear measurement function (`x / d` for `x ≤ d`, `1` above `d`). -/
def linearTestFn (d : ℕ) : ℕ → ℝ := fun x ↦ if x ≤ d then (x : ℝ) / d else 1
lemma linearTestFn_def (d : ℕ) : linearTestFn d = fun x ↦ if x ≤ d then (x : ℝ) / d else 1 := rfl
lemma linearTestFn_apply (d x : ℕ) : linearTestFn d x = if x ≤ d then (x : ℝ) / d else 1 := rfl
@[simp] lemma linearTestFn_of_le {d x : ℕ} (hx : x ≤ d) : linearTestFn d x = (x : ℝ) / d :=
  ite_eq_left hx
@[simp] lemma linearTestFn_of_lt {d x : ℕ} (hx : d < x) : linearTestFn d x = 1 :=
  ite_eq_right (not_le.mpr hx)
lemma linearTestFn_of_ge {d x : ℕ} (hd : 1 ≤ d) (hx : d ≤ x) : linearTestFn d x = 1 := by
  by_cases hxd : x = d
  · subst hxd; simp [Nat.cast_ne_zero.mpr (by omega : x ≠ 0)]
  · exact linearTestFn_of_lt (lt_of_le_of_ne hx (Ne.symm hxd))
/-- `linearTestFn d` is monotone for `1 ≤ d`. -/
lemma monotone_linearTestFn {d : ℕ} (hd : 1 ≤ d) : Monotone (linearTestFn d) := by
  intro x y hxy; have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hy : y ≤ d
  · rw [linearTestFn_of_le (le_trans hxy hy), linearTestFn_of_le hy]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hd0.le
  · rw [linearTestFn_of_lt (not_le.mp hy)]; by_cases hx : x ≤ d
    · rw [linearTestFn_of_le hx]; exact (div_le_one hd0).mpr (Nat.cast_le.mpr hx)
    · rw [linearTestFn_of_lt (not_le.mp hx)]
/-- `linearTestFn d` takes values in `[0, 1]` for `1 ≤ d`. -/
lemma linearTestFn_mem_Icc {d : ℕ} (hd : 1 ≤ d) (x : ℕ) : linearTestFn d x ∈ Set.Icc 0 1 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hx : x ≤ d
  · rw [linearTestFn_of_le hx]
    exact ⟨div_nonneg (Nat.cast_nonneg x) hd0.le, (div_le_one hd0).mpr (Nat.cast_le.mpr hx)⟩
  · rw [linearTestFn_of_lt (not_le.mp hx)]; exact ⟨zero_le_one, le_rfl⟩

/-- Fractional-slope linear measurement function (`x / d ^ w` for `x ≤ d ^ w`, `1` above). -/
def powerLinearTestFn (d : ℕ) (w : ℝ) : ℕ → ℝ :=
  fun x ↦ if (x : ℝ) ≤ (d : ℝ) ^ w then (x : ℝ) / (d : ℝ) ^ w else 1
lemma powerLinearTestFn_def (d : ℕ) (w : ℝ) : powerLinearTestFn d w =
    fun x : ℕ ↦ if (x : ℝ) ≤ (d : ℝ) ^ w then (x : ℝ) / (d : ℝ) ^ w else 1 := rfl
lemma powerLinearTestFn_apply (d : ℕ) (w : ℝ) (x : ℕ) : powerLinearTestFn d w x =
    if (x : ℝ) ≤ (d : ℝ) ^ w then (x : ℝ) / (d : ℝ) ^ w else 1 := rfl
@[simp] lemma powerLinearTestFn_of_le {d : ℕ} {w : ℝ} {x : ℕ} (hx : (x : ℝ) ≤ (d : ℝ) ^ w) :
    powerLinearTestFn d w x = (x : ℝ) / (d : ℝ) ^ w := ite_eq_left hx
@[simp] lemma powerLinearTestFn_of_lt {d : ℕ} {w : ℝ} {x : ℕ} (hx : (d : ℝ) ^ w < x) :
    powerLinearTestFn d w x = 1 := ite_eq_right (not_le.mpr hx)
/-- `powerLinearTestFn d w` is monotone when `1 ≤ d` and `0 ≤ w`. -/
lemma monotone_powerLinearTestFn {d : ℕ} {w : ℝ} (hd : 1 ≤ d) (hw : 0 ≤ w) :
    Monotone (powerLinearTestFn d w) := by
  intro x y hxy
  have hdw0 : (0 : ℝ) < (d : ℝ) ^ w :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_rpow (Nat.one_le_cast.mpr hd) hw)
  have hxyR : (x : ℝ) ≤ y := Nat.cast_le.mpr hxy
  by_cases hy : (y : ℝ) ≤ (d : ℝ) ^ w
  · rw [powerLinearTestFn_of_le (le_trans hxyR hy), powerLinearTestFn_of_le hy]
    exact div_le_div_of_nonneg_right hxyR hdw0.le
  · rw [powerLinearTestFn_of_lt (not_le.mp hy)]; by_cases hx : (x : ℝ) ≤ (d : ℝ) ^ w
    · rw [powerLinearTestFn_of_le hx]; exact (div_le_one hdw0).mpr hx
    · rw [powerLinearTestFn_of_lt (not_le.mp hx)]
/-- `powerLinearTestFn d w` takes values in `[0, 1]` when `1 ≤ d` and `0 ≤ w`. -/
lemma powerLinearTestFn_mem_Icc {d : ℕ} {w : ℝ} (hd : 1 ≤ d) (hw : 0 ≤ w) (x : ℕ) :
    powerLinearTestFn d w x ∈ Set.Icc 0 1 := by
  have hdw0 : (0 : ℝ) < (d : ℝ) ^ w :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_rpow (Nat.one_le_cast.mpr hd) hw)
  by_cases hx : (x : ℝ) ≤ (d : ℝ) ^ w
  · rw [powerLinearTestFn_of_le hx]
    exact ⟨div_nonneg (Nat.cast_nonneg x) hdw0.le, (div_le_one hdw0).mpr hx⟩
  · rw [powerLinearTestFn_of_lt (not_le.mp hx)]; exact ⟨zero_le_one, le_rfl⟩

/-- A test function `f` is noisy at sparsity `d` if `0 < f 0 < f d < 1`. -/
def IsNoisyTestFn (f : ℕ → ℝ) (d : ℕ) : Prop := 0 < f 0 ∧ f 0 < f d ∧ f d < 1
lemma isNoisyTestFn_def (f : ℕ → ℝ) (d : ℕ) :
    IsNoisyTestFn f d = (0 < f 0 ∧ f 0 < f d ∧ f d < 1) := rfl
@[simp, grind =] lemma isNoisyTestFn_iff {f : ℕ → ℝ} {d : ℕ} :
    IsNoisyTestFn f d ↔ 0 < f 0 ∧ f 0 < f d ∧ f d < 1 := Iff.rfl
/-- A test function `f` is noiseless at sparsity `d` if `f 0 = 0` and `f d = 1`. -/
def IsNoiselessTestFn (f : ℕ → ℝ) (d : ℕ) : Prop := f 0 = 0 ∧ f d = 1
lemma isNoiselessTestFn_def (f : ℕ → ℝ) (d : ℕ) :
    IsNoiselessTestFn f d = (f 0 = 0 ∧ f d = 1) := rfl
@[simp, grind =] lemma isNoiselessTestFn_iff {f : ℕ → ℝ} {d : ℕ} :
    IsNoiselessTestFn f d ↔ f 0 = 0 ∧ f d = 1 := Iff.rfl
/-- A test function `f` is one-sided noiseless at sparsity `d` if `f 0 = 0` or `f d = 1`. -/
def IsOneSidedNoiselessTestFn (f : ℕ → ℝ) (d : ℕ) : Prop := f 0 = 0 ∨ f d = 1
lemma isOneSidedNoiselessTestFn_def (f : ℕ → ℝ) (d : ℕ) :
    IsOneSidedNoiselessTestFn f d = (f 0 = 0 ∨ f d = 1) := rfl
@[simp, grind =] lemma isOneSidedNoiselessTestFn_iff {f : ℕ → ℝ} {d : ℕ} :
    IsOneSidedNoiselessTestFn f d ↔ f 0 = 0 ∨ f d = 1 := Iff.rfl
lemma IsNoiselessTestFn.isOneSidedNoiselessTestFn {f : ℕ → ℝ} {d : ℕ}
    (h : IsNoiselessTestFn f d) : IsOneSidedNoiselessTestFn f d := Or.inl h.1
/-- A `d`-indexed family `F` is near-noiseless if `F d 0 → 0` and `F d d → 1` as `d → ∞`. -/
def IsNearNoiselessFamily (F : ℕ → ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1)
lemma isNearNoiselessFamily_def (F : ℕ → ℕ → ℝ) : IsNearNoiselessFamily F =
    (Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1)) := rfl
@[simp, grind =] lemma isNearNoiselessFamily_iff {F : ℕ → ℕ → ℝ} : IsNearNoiselessFamily F ↔
    Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1) := Iff.rfl
/-- A `d`-indexed family `F` is one-sided near-noiseless if `F d 0 → 0` or `F d d → 1`. -/
def IsOneSidedNearNoiselessFamily (F : ℕ → ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∨
    Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1)
lemma isOneSidedNearNoiselessFamily_def (F : ℕ → ℕ → ℝ) : IsOneSidedNearNoiselessFamily F =
    (Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1)) := rfl
@[simp, grind =] lemma isOneSidedNearNoiselessFamily_iff {F : ℕ → ℕ → ℝ} :
    IsOneSidedNearNoiselessFamily F ↔ Filter.Tendsto (fun d ↦ F d 0) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun d ↦ F d d) Filter.atTop (nhds 1) := Iff.rfl
lemma IsNearNoiselessFamily.isOneSidedNearNoiselessFamily {F : ℕ → ℕ → ℝ}
    (h : IsNearNoiselessFamily F) : IsOneSidedNearNoiselessFamily F := Or.inl h.1

/-! ### Bernoulli test design and decoding parameters -/

/-- Item-included non-defective positivity probability `P(-, q)`. -/
def itemInclPosProbNonDef (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * f j
lemma itemInclPosProbNonDef_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : itemInclPosProbNonDef f d q =
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * f j := rfl
/-- Item-included defective positivity probability `P(+, q)`. -/
def itemInclPosProbDef (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - 1 - j) * f (j + 1)
lemma itemInclPosProbDef_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : itemInclPosProbDef f d q =
    ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - 1 - j) * f (j + 1) := rfl
/-- Item-excluded non-defective positivity probability `Q(-, q)`. -/
def itemExclPosProbNonDef (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * f j
lemma itemExclPosProbNonDef_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : itemExclPosProbNonDef f d q =
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * f j := rfl
/-- Item-excluded defective positivity probability `Q(+, q)`. -/
def itemExclPosProbDef (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - 1 - j) * f j
lemma itemExclPosProbDef_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : itemExclPosProbDef f d q =
    ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - 1 - j) * f j := rfl
/-- Item-included test sensitivity `Δ(q) = P(+, q) - P(-, q)`. -/
def itemInclSensitivity (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
lemma itemInclSensitivity_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    itemInclSensitivity f d q = itemInclPosProbDef f d q - itemInclPosProbNonDef f d q := rfl
/-- Item-excluded test sensitivity `∇(q) = Q(-, q) - Q(+, q)`. -/
def itemExclSensitivity (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  itemExclPosProbNonDef f d q - itemExclPosProbDef f d q
lemma itemExclSensitivity_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    itemExclSensitivity f d q = itemExclPosProbNonDef f d q - itemExclPosProbDef f d q := rfl
/-- Minimal test sensitivity `P_min(q) = min(P(+, q), 1 - Q(+, q))`. -/
def minTestSensitivity (f : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  min (itemInclPosProbDef f d q) (1 - itemExclPosProbDef f d q)
lemma minTestSensitivity_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    minTestSensitivity f d q = min (itemInclPosProbDef f d q) (1 - itemExclPosProbDef f d q) := rfl

@[fun_prop] lemma continuous_itemInclPosProbNonDef (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemInclPosProbNonDef f d) := by unfold itemInclPosProbNonDef; fun_prop
@[fun_prop] lemma continuous_itemInclPosProbDef (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemInclPosProbDef f d) := by unfold itemInclPosProbDef; fun_prop
@[fun_prop] lemma continuous_itemExclPosProbNonDef (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemExclPosProbNonDef f d) := by unfold itemExclPosProbNonDef; fun_prop
@[fun_prop] lemma continuous_itemExclPosProbDef (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemExclPosProbDef f d) := by unfold itemExclPosProbDef; fun_prop
/-- `itemInclSensitivity f d` is continuous on `ℝ`. -/
@[fun_prop] lemma continuous_itemInclSensitivity (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemInclSensitivity f d) := by unfold itemInclSensitivity; fun_prop
@[fun_prop] lemma continuous_itemExclSensitivity (f : ℕ → ℝ) (d : ℕ) :
    Continuous (itemExclSensitivity f d) := by unfold itemExclSensitivity; fun_prop
/-- `minTestSensitivity f d` is continuous on `ℝ`. -/
@[fun_prop] lemma continuous_minTestSensitivity (f : ℕ → ℝ) (d : ℕ) :
    Continuous (minTestSensitivity f d) := by unfold minTestSensitivity; fun_prop

private lemma sum_binomial_weights (m : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) = 1 := by
  have h := add_pow q (1 - q) m; rw [add_sub_cancel, one_pow] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm
private lemma binomial_weight_nonneg (m j : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    0 ≤ (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _))
    (pow_nonneg (sub_nonneg.mpr hq.2) _)
private lemma binomial_sum_split (g : ℕ → ℝ) (m : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g j =
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m + 1 - j) * g j) +
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (m - j) * g j := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : m + 1 - j = (m - j) + 1 := by have := Finset.mem_range.mp hj; omega
  rw [hjm, pow_succ, pow_succ]; ring
private lemma itemInclPosProbNonDef_succ_split (f : ℕ → ℝ) (m : ℕ) (q : ℝ) :
    itemInclPosProbNonDef f (m + 1) q =
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m + 1 - j) * f j) +
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (m - j) * f (j + 1) := by
  rw [itemInclPosProbNonDef_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  have hpas : ∑ j ∈ Finset.range (m + 1),
      (((m + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (m + 1 - (j + 1)) * f (j + 1)) =
      (∑ j ∈ Finset.range (m + 1), (m.choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (m - j) *
        f (j + 1)) + ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ (j + 1) *
        (1 - q) ^ (m - j) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]; ring
  rw [hpas, add_comm ((∑ j ∈ Finset.range (m + 1), _) + _), ← add_assoc]; congr 1; rw [add_comm]
  rw [Finset.sum_range_succ (fun j ↦
    (m.choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (m - j) * f (j + 1))]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (fun j ↦ (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m + 1 - j) * f j)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_comm]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Nat.succ_sub_succ_eq_sub]

/-- Forward-difference binomial expansion of `itemInclSensitivity f d q` (`Δ(q)`). -/
theorem itemInclSensitivity_eq_sum (f : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) (q : ℝ) :
    itemInclSensitivity f d q = ∑ j ∈ Finset.range d,
      ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * (f (j + 1) - f j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [itemInclSensitivity_def, itemInclPosProbNonDef_succ_split, itemInclPosProbDef_def]
  simp only [Nat.add_sub_cancel]; rw [binomial_sum_split (fun j ↦ f (j + 1)) m q]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Forward-difference binomial expansion of `itemExclSensitivity f d q` (`∇(q)`). -/
theorem itemExclSensitivity_eq_sum (f : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) (q : ℝ) :
    itemExclSensitivity f d q = ∑ j ∈ Finset.range d,
      ((d - 1).choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (d - 1 - j) * (f (j + 1) - f j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [itemExclSensitivity_def]
  change itemInclPosProbNonDef f (m + 1) q - itemExclPosProbDef f (m + 1) q = _
  rw [itemInclPosProbNonDef_succ_split, itemExclPosProbDef_def]; simp only [Nat.add_sub_cancel]
  rw [binomial_sum_split f m q, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Conversion identity `∇(q) = (q / (1 - q)) * Δ(q)` for `1 ≤ d` and `q ≠ 1`. -/
theorem itemExclSensitivity_eq {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : q ≠ 1) :
    itemExclSensitivity f d q = q / (1 - q) * itemInclSensitivity f d q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [itemExclSensitivity_eq_sum f hd q, itemInclSensitivity_eq_sum f hd q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdj : d - j = (d - 1 - j) + 1 := by have := Finset.mem_range.mp hj; omega
  rw [hdj, pow_succ, pow_succ]; field_simp [h1q]
/-- `P(-, q)` and `Q(-, q)` agree identically for all `f`, `d`, and `q`. -/
theorem itemInclPosProbNonDef_eq_itemExclPosProbNonDef (f : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    itemInclPosProbNonDef f d q = itemExclPosProbNonDef f d q := rfl

lemma itemInclPosProbNonDef_mem_Icc {f : ℕ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) (d : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) : itemInclPosProbNonDef f d q ∈ Set.Icc 0 1 := by
  rw [itemInclPosProbNonDef_def]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (binomial_weight_nonneg d j hq) (hf j).1, ?_⟩
  exact (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hf j).2 (binomial_weight_nonneg d j hq)).trans_eq
    (by simp [sum_binomial_weights])
lemma itemExclPosProbNonDef_mem_Icc {f : ℕ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) (d : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) : itemExclPosProbNonDef f d q ∈ Set.Icc 0 1 :=
  itemInclPosProbNonDef_mem_Icc hf d hq
lemma itemInclPosProbDef_mem_Icc {f : ℕ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) {d : ℕ} (hd : 1 ≤ d)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) : itemInclPosProbDef f d q ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [itemInclPosProbDef_def]; simp only [Nat.add_sub_cancel]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (binomial_weight_nonneg m j hq) (hf (j + 1)).1, ?_⟩
  exact (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hf (j + 1)).2 (binomial_weight_nonneg m j hq)).trans_eq
    (by simp [sum_binomial_weights])
lemma itemExclPosProbDef_mem_Icc {f : ℕ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) {d : ℕ} (hd : 1 ≤ d)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) : itemExclPosProbDef f d q ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [itemExclPosProbDef_def]; simp only [Nat.add_sub_cancel]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (binomial_weight_nonneg m j hq) (hf j).1, ?_⟩
  exact (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hf j).2 (binomial_weight_nonneg m j hq)).trans_eq
    (by simp [sum_binomial_weights])

/-- Upper bound `P(+, q) ≤ f d` for monotone `f`, `1 ≤ d`, and `q ∈ [0, 1]`. -/
theorem itemInclPosProbDef_le {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf : Monotone f)
    (hq : q ∈ Set.Icc 0 1) : itemInclPosProbDef f d q ≤ f d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [itemInclPosProbDef_def]
  simp only [Nat.add_sub_cancel]
  exact (Finset.sum_le_sum (g := fun j ↦
      (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * f (m + 1)) fun j hj ↦
    mul_le_mul_of_nonneg_left (hf (by have := Finset.mem_range.mp hj; omega))
      (binomial_weight_nonneg m j hq)).trans_eq
    (by rw [← Finset.sum_mul, sum_binomial_weights, one_mul])
/-- Lower bound `f 0 ≤ Q(+, q)` for monotone `f`, `1 ≤ d`, and `q ∈ [0, 1]`. -/
theorem le_itemExclPosProbDef {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf : Monotone f)
    (hq : q ∈ Set.Icc 0 1) : f 0 ≤ itemExclPosProbDef f d q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [itemExclPosProbDef_def]
  simp only [Nat.add_sub_cancel]
  have h0 : f 0 = ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * f 0 := by
    rw [← Finset.sum_mul, sum_binomial_weights, one_mul]
  exact h0.trans_le (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hf (Nat.zero_le j)) (binomial_weight_nonneg m j hq))

private lemma exists_lt_step_of_lt {f : ℕ → ℝ} {d : ℕ} (hlt : f 0 < f d) :
    ∃ j ∈ Finset.range d, f j < f (j + 1) := by
  by_contra! h
  have hle : ∑ j ∈ Finset.range d, (f (j + 1) - f j) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ sub_nonpos.mpr (h j hj)
  linarith [Finset.sum_range_sub f d]

/-- Strict positivity `0 < Δ(q)` for `1 ≤ d`, monotone `f` with `f 0 < f d`, and `q ∈ (0, 1)`. -/
theorem itemInclSensitivity_pos {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf : Monotone f)
    (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) : 0 < itemInclSensitivity f d q := by
  rw [itemInclSensitivity_eq_sum f hd q]
  obtain ⟨j₀, hj₀, hfj₀⟩ := exists_lt_step_of_lt hlt
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, hj₀, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1.le _))
      (pow_nonneg (sub_nonneg.mpr hq.2.le) _)) (sub_nonneg.mpr (hf (Nat.le_succ j)))
  · have hchoose : 0 < ((d - 1).choose j₀ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by have := Finset.mem_range.mp hj₀; omega)
    exact mul_pos (mul_pos (mul_pos hchoose (pow_pos hq.1 _))
      (pow_pos (sub_pos.mpr hq.2) _)) (sub_pos.mpr hfj₀)
/-- Strict inequality `P(-, q) < P(+, q)` for `1 ≤ d`, monotone `f` with `f 0 < f d`, and
`q ∈ (0, 1)`. -/
theorem itemInclPosProbNonDef_lt_itemInclPosProbDef {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    itemInclPosProbNonDef f d q < itemInclPosProbDef f d q :=
  sub_pos.mp (itemInclSensitivity_pos hd hf hlt hq)
/-- Strict positivity `0 < ∇(q)` for `1 ≤ d`, monotone `f` with `f 0 < f d`, and `q ∈ (0, 1)`. -/
theorem itemExclSensitivity_pos {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf : Monotone f)
    (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) : 0 < itemExclSensitivity f d q := by
  rw [itemExclSensitivity_eq hd hq.2.ne]
  exact mul_pos (div_pos hq.1 (sub_pos.mpr hq.2)) (itemInclSensitivity_pos hd hf hlt hq)
/-- Strict inequality `Q(+, q) < Q(-, q)` for `1 ≤ d`, monotone `f` with `f 0 < f d`, and
`q ∈ (0, 1)`. -/
theorem itemExclPosProbDef_lt_itemExclPosProbNonDef {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    itemExclPosProbDef f d q < itemExclPosProbNonDef f d q :=
  sub_pos.mp (itemExclSensitivity_pos hd hf hlt hq)
/-- Full ordering chain `f 0 ≤ Q(+, q) < Q(-, q) = P(-, q) < P(+, q) ≤ f d` for `q ∈ (0, 1)`. -/
theorem relation_quantities_prob_chain {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf : Monotone f)
    (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    f 0 ≤ itemExclPosProbDef f d q ∧ itemExclPosProbDef f d q < itemExclPosProbNonDef f d q ∧
      itemInclPosProbNonDef f d q = itemExclPosProbNonDef f d q ∧
      itemInclPosProbNonDef f d q < itemInclPosProbDef f d q ∧
      itemInclPosProbDef f d q ≤ f d :=
  ⟨le_itemExclPosProbDef hd hf (Ioo_subset_Icc_self hq),
    itemExclPosProbDef_lt_itemExclPosProbNonDef hd hf hlt hq, rfl,
    itemInclPosProbNonDef_lt_itemInclPosProbDef hd hf hlt hq,
    itemInclPosProbDef_le hd hf (Ioo_subset_Icc_self hq)⟩

lemma min_itemInclPosProbNonDef_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    min (itemInclPosProbNonDef f d q) (1 - itemInclPosProbNonDef f d q) ≤
      minTestSensitivity f d q := by
  have hc := relation_quantities_prob_chain hd hf hlt hq; rw [minTestSensitivity_def]
  exact min_le_min hc.2.2.2.1.le (by linarith [hc.2.1, hc.2.2.1])
lemma min_itemInclPosProbDef_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    min (itemInclPosProbDef f d q) (1 - itemInclPosProbDef f d q) ≤ minTestSensitivity f d q := by
  have hc := relation_quantities_prob_chain hd hf hlt hq; rw [minTestSensitivity_def]
  exact min_le_min le_rfl (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1])
lemma min_itemExclPosProbNonDef_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    min (itemExclPosProbNonDef f d q) (1 - itemExclPosProbNonDef f d q) ≤
      minTestSensitivity f d q := by
  rw [← itemInclPosProbNonDef_eq_itemExclPosProbNonDef]
  exact min_itemInclPosProbNonDef_le_minTestSensitivity hd hf hlt hq
lemma min_itemExclPosProbDef_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf : Monotone f) (hlt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    min (itemExclPosProbDef f d q) (1 - itemExclPosProbDef f d q) ≤ minTestSensitivity f d q := by
  have hc := relation_quantities_prob_chain hd hf hlt hq; rw [minTestSensitivity_def]
  exact min_le_min (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1]) le_rfl

/-- Minimal sensitivity dominates both `Δ(q)` and `∇(q)`: `max(Δ(q), ∇(q)) ≤ P_min(q)`. -/
theorem max_sensitivity_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hq : q ∈ Set.Ioo 0 1) :
    max (itemInclSensitivity f d q) (itemExclSensitivity f d q) ≤ minTestSensitivity f d q := by
  have hc := relation_quantities_prob_chain hd hf_mono hf_lt hq
  have hf0 : 0 ≤ f 0 := (hf_mem 0).1; have hfd : f d ≤ 1 := (hf_mem d).2
  rw [max_le_iff, minTestSensitivity_def, itemInclSensitivity_def, itemExclSensitivity_def]
  exact ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
/-- Upper bound `P_min(q) ≤ 1` when `f` takes values in `[0, 1]`. -/
theorem minTestSensitivity_le_one {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) : minTestSensitivity f d q ≤ 1 :=
  (min_le_left _ _).trans
    ((itemInclPosProbDef_le hd hf_mono (Ioo_subset_Icc_self hq)).trans (hf_mem d).2)
/-- Strict positivity `0 < P_min(q)` for `1 ≤ d`, monotone `f : ℕ → [0, 1]` with `f 0 < f d`, and
`q ∈ (0, 1)`. -/
theorem minTestSensitivity_pos {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    0 < minTestSensitivity f d q :=
  (itemInclSensitivity_pos hd hf_mono hf_lt hq).trans_le
    ((le_max_left _ _).trans (max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq))
/-- Lower bound `min(f 0, 1 - f d) ≤ P_min(q)` for `q ∈ (0, 1)`. -/
theorem min_le_minTestSensitivity {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_lt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    min (f 0) (1 - f d) ≤ minTestSensitivity f d q := by
  have hc := relation_quantities_prob_chain hd hf_mono hf_lt hq
  rw [minTestSensitivity_def]; exact min_le_min (by linarith) (by linarith)
/-- Upper bound `P_min(q) ≤ min(f d, 1 - f 0)` for `q ∈ (0, 1)`. -/
theorem minTestSensitivity_le_min {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hq : q ∈ Set.Ioo 0 1) : minTestSensitivity f d q ≤ min (f d) (1 - f 0) := by
  have hq' := Ioo_subset_Icc_self hq; rw [minTestSensitivity_def]
  exact min_le_min (itemInclPosProbDef_le hd hf_mono hq')
    (sub_le_sub_left (le_itemExclPosProbDef hd hf_mono hq') 1)

/-- Item-included test participation threshold `m` for Rule 1 decoding. -/
def inclParticipation (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  (832 / 100) * minTestSensitivity f d q / (itemInclSensitivity f d q) ^ 2 *
    Real.logb 2 (2 * (n : ℝ) / ε)
lemma inclParticipation_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : inclParticipation f n d ε q =
    (832 / 100) * minTestSensitivity f d q / (itemInclSensitivity f d q) ^ 2 *
      Real.logb 2 (2 * (n : ℝ) / ε) := rfl
/-- Item-excluded test participation threshold `s` for Rule 2 decoding. -/
def exclParticipation (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  (832 / 100) * minTestSensitivity f d q / (itemExclSensitivity f d q) ^ 2 *
    Real.logb 2 (2 * (n : ℝ) / ε)
lemma exclParticipation_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : exclParticipation f n d ε q =
    (832 / 100) * minTestSensitivity f d q / (itemExclSensitivity f d q) ^ 2 *
      Real.logb 2 (2 * (n : ℝ) / ε) := rfl
/-- Required test-count threshold `Γ(q)` for combined Bernoulli decoding. -/
def reqTests (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  13 * (1 - q) / (3 * q) * inclParticipation f n d ε q
lemma reqTests_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) :
    reqTests f n d ε q = 13 * (1 - q) / (3 * q) * inclParticipation f n d ε q := rfl
/-- Required test-count threshold `Γ₁(q)` for Decoding Rule 1. -/
def reqTestsRule1 (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  13 / (6 * q) * inclParticipation f n d ε q
lemma reqTestsRule1_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) :
    reqTestsRule1 f n d ε q = 13 / (6 * q) * inclParticipation f n d ε q := rfl
/-- Required test-count threshold `Γ₂(q)` for Decoding Rule 2. -/
def reqTestsRule2 (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  13 / (6 * (1 - q)) * exclParticipation f n d ε q
lemma reqTestsRule2_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) :
    reqTestsRule2 f n d ε q = 13 / (6 * (1 - q)) * exclParticipation f n d ε q := rfl
/-- Tractable upper-envelope test-count functional `Γ̂(q) = Γ(q) / P_min(q)`. -/
def reqTestsUpper (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) : ℝ :=
  reqTests f n d ε q / minTestSensitivity f d q
lemma reqTestsUpper_def (f : ℕ → ℝ) (n d : ℕ) (ε q : ℝ) :
    reqTestsUpper f n d ε q = reqTests f n d ε q / minTestSensitivity f d q := rfl

private lemma logb_two_mul_div_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
  refine Real.logb_pos (by norm_num) ?_
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; rw [one_lt_div hε.1]; linarith [hε.2]
lemma inclParticipation_pos {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) : 0 < inclParticipation f n d ε q := by
  rw [inclParticipation_def]
  have hpmin := minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq
  have hdelta := itemInclSensitivity_pos hd hf_mono hf_lt hq
  have hlog := logb_two_mul_div_pos hn hε; positivity
lemma exclParticipation_eq_mul_inclParticipation {f : ℕ → ℝ} (n : ℕ) {d : ℕ} (ε : ℝ) {q : ℝ}
    (hd : 1 ≤ d) (hq : q ∈ Set.Ioo 0 1) :
    exclParticipation f n d ε q = ((1 - q) / q) ^ 2 * inclParticipation f n d ε q := by
  rw [exclParticipation_def, inclParticipation_def, itemExclSensitivity_eq hd hq.2.ne]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
lemma reqTestsRule2_eq {f : ℕ → ℝ} (n : ℕ) {d : ℕ} (ε : ℝ) {q : ℝ} (hd : 1 ≤ d)
    (hq : q ∈ Set.Ioo 0 1) : reqTestsRule2 f n d ε q = (1 - q) / q * reqTestsRule1 f n d ε q := by
  rw [reqTestsRule2_def, reqTestsRule1_def, exclParticipation_eq_mul_inclParticipation n ε hd hq]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
lemma reqTestsRule1_le_reqTests {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq0 : 0 < q) (hq2 : q ≤ 1 / 2) :
    reqTestsRule1 f n d ε q ≤ reqTests f n d ε q := by
  have hm := (inclParticipation_pos hd hn hf_mono hf_mem hf_lt hε ⟨hq0, by linarith⟩).le
  rw [reqTestsRule1_def, reqTests_def]; refine mul_le_mul_of_nonneg_right ?_ hm
  rw [show 13 / (6 * q) = (13 / 6) / q by ring,
    show 13 * (1 - q) / (3 * q) = (13 * (1 - q) / 3) / q by ring]
  exact div_le_div_of_nonneg_right (by linarith) hq0.le
lemma reqTestsRule2_le_reqTests {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq2 : 1 / 2 < q) (hq1 : q < 1) :
    reqTestsRule2 f n d ε q ≤ reqTests f n d ε q := by
  have hq : q ∈ Set.Ioo 0 1 := ⟨by linarith, hq1⟩
  have hm := (inclParticipation_pos hd hn hf_mono hf_mem hf_lt hε hq).le
  rw [reqTestsRule2_eq n ε hd hq, reqTestsRule1_def, reqTests_def]
  rw [show (1 - q) / q * (13 / (6 * q) * inclParticipation f n d ε q) =
    (13 * (1 - q) / (6 * q ^ 2)) * inclParticipation f n d ε q by field_simp [hq.1.ne']]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)) hm

/-- Factorization `Γ(q) = P_min(q) * Γ̂(q)` for `q ∈ (0, 1)`. -/
theorem reqTests_eq_minTestSensitivity_mul_reqTestsUpper {f : ℕ → ℝ} (n : ℕ) {d : ℕ} (ε : ℝ)
    {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    reqTests f n d ε q = minTestSensitivity f d q * reqTestsUpper f n d ε q := by
  rw [reqTestsUpper_def, mul_div_cancel₀ _ (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq).ne']
/-- Exact closed form of `Γ̂(q)` canceling `P_min(q)`. -/
theorem reqTestsUpper_eq {f : ℕ → ℝ} (n : ℕ) {d : ℕ} (ε : ℝ) {q : ℝ} (hd : 1 ≤ d)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hq : q ∈ Set.Ioo 0 1) : reqTestsUpper f n d ε q =
      (2704 / 75) * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) *
        Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hpmin := (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq).ne'
  have hdelta := (itemInclSensitivity_pos hd hf_mono hf_lt hq).ne'
  rw [reqTestsUpper_def, reqTests_def, inclParticipation_def]
  field_simp [hpmin, hdelta, hq.1.ne']; ring
/-- Upper-envelope bound `Γ(q) ≤ Γ̂(q)` for `q ∈ (0, 1)`. -/
theorem reqTests_le_reqTestsUpper {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    reqTests f n d ε q ≤ reqTestsUpper f n d ε q := by
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq]
  have hpos : 0 ≤ reqTestsUpper f n d ε q := by
    rw [reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    have hdelta := itemInclSensitivity_pos hd hf_mono hf_lt hq
    have hlog := logb_two_mul_div_pos hn hε; have hq0 : 0 < q := hq.1; positivity
  exact mul_le_of_le_one_left hpos (minTestSensitivity_le_one hd hf_mono hf_mem hq)
/-- Decimal upper bound `Γ̂(q) ≤ 36.06 * (1 - q) / (q * Δ(q)²) * log₂(2n / ε)`. -/
theorem reqTestsUpper_le_3606 {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) : reqTestsUpper f n d ε q ≤
      (3606 / 100) * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) *
        Real.logb 2 (2 * (n : ℝ) / ε) := by
  rw [reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
  have h1q : 0 ≤ 1 - q := (sub_pos.mpr hq.2).le
  have hden : 0 ≤ q * (itemInclSensitivity f d q) ^ 2 := mul_nonneg hq.1.le (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) hden) (logb_two_mul_div_pos hn hε).le

private lemma itemInclSensitivity_le_one_sub_mul_gap {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf_mono : Monotone f) (hq : q ∈ Set.Ioo 0 1) :
    itemInclSensitivity f d q ≤ (1 - q) * (f d - f 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; have hq' := Ioo_subset_Icc_self hq
  rw [itemInclSensitivity_eq_sum f hd q]; simp only [Nat.add_sub_cancel]
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m + 1 - j) * (f (j + 1) - f j) =
      (1 - q) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * (f (j + 1) - f j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : m + 1 - j = (m - j) + 1 := by have := Finset.mem_range.mp hj; omega
    rw [hjm, pow_succ]; ring
  rw [hsplit]; refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hq.2.le)
  refine (Finset.sum_le_sum (g := fun j ↦ 1 * (f (j + 1) - f j)) fun j hj ↦ ?_).trans_eq
    (by simp only [one_mul]; exact Finset.sum_range_sub f (m + 1))
  have hw1 : (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ binomial_weight_nonneg m k hq') hj).trans_eq
      (sum_binomial_weights m q)
  exact mul_le_mul_of_nonneg_right hw1 (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))

lemma exists_optDesignProb {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_lt : f 0 < f d) : ∃ qStar ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      (1 - qStar) / (qStar * (itemInclSensitivity f d qStar) ^ 2) ≤
        (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) := by
  let g : ℝ → ℝ := fun q ↦ (1 - q) / (q * (itemInclSensitivity f d q) ^ 2)
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hg12_pos : 0 < g (1 / 2) := by
    have hΔ := itemInclSensitivity_pos hd hf_mono hf_lt h12; dsimp [g]; positivity
  let C : ℝ := (f d - f 0) ^ 2; have hC_pos : 0 < C := sq_pos_of_pos (sub_pos.mpr hf_lt)
  let δ : ℝ := min (1 / 4) (1 / (2 * g (1 / 2) * C + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc δ (1 - δ) := ⟨by linarith, by linarith⟩
  have hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo 0 1 := fun q hq ↦
    ⟨lt_of_lt_of_le hδ_pos hq.1, lt_of_le_of_lt hq.2 (by linarith)⟩
  have hcont : ContinuousOn g (Set.Icc δ (1 - δ)) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_id
      ((continuous_itemInclSensitivity f d).continuousOn.pow 2)) fun q hq ↦ ?_
    have hqIoo := hsub hq; have hΔne := (itemInclSensitivity_pos hd hf_mono hf_lt hqIoo).ne'
    exact mul_ne_zero hqIoo.1.ne' (pow_ne_zero 2 hΔne)
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 2, h12_mem⟩ hcont
  refine ⟨qStar, hsub hqStar_mem, fun q hq ↦ ?_⟩
  by_cases hq_in : q ∈ Set.Icc δ (1 - δ)
  · exact hqStar_min hq_in
  · refine (hqStar_min h12_mem).trans ?_
    have hprod_lt : q * (1 - q) < δ := by
      rcases not_and_or.mp hq_in with h1 | h2
      · have hq_lt : q < δ := not_le.mp h1; nlinarith [hq.1, hq.2]
      · have h1q_lt : 1 - q < δ := by linarith [not_le.mp h2]
        nlinarith [hq.1, hq.2]
    have hδ_bound : δ * (g (1 / 2) * C) < 1 := by
      have hden : 0 < 2 * g (1 / 2) * C + 1 := by positivity
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [one_div_mul_eq_div, div_lt_one hden]; linarith [mul_pos hg12_pos hC_pos]
    have hΔ_pos := itemInclSensitivity_pos hd hf_mono hf_lt hq
    have hΔ_le := itemInclSensitivity_le_one_sub_mul_gap hd hf_mono hq
    have hsq : (itemInclSensitivity f d q) ^ 2 ≤ (1 - q) ^ 2 * C :=
      (pow_le_pow_left₀ hΔ_pos.le hΔ_le 2).trans_eq (mul_pow _ _ 2)
    have hlower : 1 / (q * (1 - q) * C) ≤ g q := by
      dsimp [g, C]
      rw [show 1 / (q * (1 - q) * (f d - f 0) ^ 2) =
        (1 - q) / (q * ((1 - q) ^ 2 * (f d - f 0) ^ 2)) by
          field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']]
      exact div_le_div_of_nonneg_left (sub_pos.mpr hq.2).le
        (mul_pos hq.1 (sq_pos_of_pos hΔ_pos)) (mul_le_mul_of_nonneg_left hsq hq.1.le)
    refine (le_div_iff₀ (mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) hC_pos) |>.mpr ?_).trans hlower
    have : g (1 / 2) * (q * (1 - q) * C) < δ * (g (1 / 2) * C) := by
      rw [show g (1 / 2) * (q * (1 - q) * C) = q * (1 - q) * (g (1 / 2) * C) by ring]
      exact mul_lt_mul_of_pos_right hprod_lt (mul_pos hg12_pos hC_pos)
    linarith

/-- Optimal Bernoulli test-design probability `q* ∈ (0, 1)` minimizing `(1 - q) / (q * Δ(q)²)`. -/
def optDesignProb (f : ℕ → ℝ) (d : ℕ) : ℝ := by
  classical exact if h : 1 ≤ d ∧ Monotone f ∧ f 0 < f d then
    (exists_optDesignProb h.1 h.2.1 h.2.2).choose else 1 / 2
lemma optDesignProb_def (f : ℕ → ℝ) (d : ℕ) : optDesignProb f d = by
    classical exact if h : 1 ≤ d ∧ Monotone f ∧ f 0 < f d then
      (exists_optDesignProb h.1 h.2.1 h.2.2).choose else 1 / 2 := rfl
/-- `optDesignProb f d` always lies in `(0, 1)`. -/
theorem optDesignProb_mem_Ioo (f : ℕ → ℝ) (d : ℕ) : optDesignProb f d ∈ Set.Ioo 0 1 := by
  classical rw [optDesignProb_def]; split_ifs with h
  · exact (exists_optDesignProb h.1 h.2.1 h.2.2).choose_spec.1
  · exact ⟨by norm_num, by norm_num⟩
/-- Global optimality of `optDesignProb f d` for `(1 - q) / (q * Δ(q)²)` over `q ∈ (0, 1)`. -/
theorem optDesignProb_le {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_lt : f 0 < f d) (hq : q ∈ Set.Ioo 0 1) :
    (1 - optDesignProb f d) /
        (optDesignProb f d * (itemInclSensitivity f d (optDesignProb f d)) ^ 2) ≤
      (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) := by
  classical have h : 1 ≤ d ∧ Monotone f ∧ f 0 < f d := ⟨hd, hf_mono, hf_lt⟩
  have hopt : optDesignProb f d = (exists_optDesignProb h.1 h.2.1 h.2.2).choose := by
    rw [optDesignProb_def]; split_ifs; rfl
  rw [hopt]; exact (exists_optDesignProb h.1 h.2.1 h.2.2).choose_spec.2 q hq
/-- `optDesignProb f d` minimizes `reqTestsUpper f n d ε q` over all `q ∈ (0, 1)`. -/
theorem reqTestsUpper_optDesignProb_le {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    reqTestsUpper f n d ε (optDesignProb f d) ≤ reqTestsUpper f n d ε q := by
  have hqStar := optDesignProb_mem_Ioo f d
  rw [reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hqStar,
    reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
  refine mul_le_mul_of_nonneg_right ?_ (logb_two_mul_div_pos hn hε).le
  rw [show (2704 / 75) * (1 - optDesignProb f d) /
      (optDesignProb f d * (itemInclSensitivity f d (optDesignProb f d)) ^ 2) =
      (2704 / 75) * ((1 - optDesignProb f d) /
        (optDesignProb f d * (itemInclSensitivity f d (optDesignProb f d)) ^ 2)) by ring,
    show (2704 / 75) * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) =
      (2704 / 75) * ((1 - q) / (q * (itemInclSensitivity f d q) ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (optDesignProb_le hd hf_mono hf_lt hq) (by norm_num)

/-! ### Section IV sensitivity and concentration parameters -/

/-- Interval amortization factor `β(d, L, U) = min(U - L, √(L + 1), √(d - U + 1))`. -/
def intervalBeta (d L U : ℕ) : ℝ :=
  min ((U : ℝ) - L) (min (Real.sqrt ((L : ℝ) + 1)) (Real.sqrt ((d - U : ℕ) + 1)))
lemma intervalBeta_def (d L U : ℕ) : intervalBeta d L U =
    min ((U : ℝ) - L) (min (Real.sqrt ((L : ℝ) + 1)) (Real.sqrt ((d - U : ℕ) + 1))) := rfl
lemma intervalBeta_pos {d L U : ℕ} (hLU : L < U) (_hUd : U ≤ d) : 0 < intervalBeta d L U := by
  rw [intervalBeta_def]; exact lt_min (sub_pos.mpr (Nat.cast_lt.mpr hLU))
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))

/-- Inverse-sensitivity objective `(β(d, L, U) * (f U - f L) / (U - L))²` on `[L, U]`. -/
def sensitivityInvTerm (f : ℕ → ℝ) (d L U : ℕ) : ℝ :=
  (intervalBeta d L U * (f U - f L) / ((U : ℝ) - L)) ^ 2
private lemma sensitivityInvTerm_pos {f : ℕ → ℝ} {d L U : ℕ} (hLU : L < U) (hUd : U ≤ d)
    (hf : f L < f U) : 0 < sensitivityInvTerm f d L U := by
  have hβ := intervalBeta_pos hLU hUd; have hf' : 0 < f U - f L := sub_pos.mpr hf
  have hden : 0 < (U : ℝ) - L := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  rw [sensitivityInvTerm]; positivity
private lemma sensitivityInvTerm_inv {f : ℕ → ℝ} {d L U : ℕ} (hLU : L < U) (hUd : U ≤ d)
    (hf : f L < f U) : (sensitivityInvTerm f d L U)⁻¹ =
      (1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2 := by
  have hβ : intervalBeta d L U ≠ 0 := (intervalBeta_pos hLU hUd).ne'
  have hf' : f U - f L ≠ 0 := (sub_pos.mpr hf).ne'
  have hden : (U : ℝ) - L ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hLU)).ne'
  rw [sensitivityInvTerm]; field_simp [hβ, hf', hden]

/-- Finite set of ordered pairs `(L, U)` with `0 ≤ L < U ≤ d`. -/
def sensitivityPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic d ×ˢ Finset.Iic d).filter (fun p ↦ p.1 < p.2)
private lemma mem_sensitivityPairs {d : ℕ} {p : ℕ × ℕ} :
    p ∈ sensitivityPairs d ↔ p.1 < p.2 ∧ p.2 ≤ d := by
  simp only [sensitivityPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]; omega
private lemma sensitivityPairs_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (sensitivityPairs d).Nonempty := ⟨(0, d), (@mem_sensitivityPairs d (0, d)).mpr ⟨hd, le_rfl⟩⟩

/-- Sensitivity parameter `H(f)` minimizing `(1 / β · (U - L) / (f U - f L))²` over
`0 ≤ L < U ≤ d` (computed via the inverse of the maximum reciprocal square, or `0` if `d = 0`). -/
def sensitivityParam (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if h : (sensitivityPairs d).Nonempty then
    ((sensitivityPairs d).sup' h (fun p ↦ sensitivityInvTerm f d p.1 p.2))⁻¹ else 0
lemma sensitivityParam_def (f : ℕ → ℝ) (d : ℕ) : sensitivityParam f d =
    if h : (sensitivityPairs d).Nonempty then
      ((sensitivityPairs d).sup' h (fun p ↦ sensitivityInvTerm f d p.1 p.2))⁻¹ else 0 := rfl
private lemma sup'_sensitivityInvTerm_pos {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_lt : f 0 < f d) :
    0 < (sensitivityPairs d).sup' (sensitivityPairs_nonempty hd)
      (fun p ↦ sensitivityInvTerm f d p.1 p.2) :=
  (sensitivityInvTerm_pos hd le_rfl hf_lt).trans_le
    (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ sensitivityInvTerm f d p.1 p.2)
      ((@mem_sensitivityPairs d (0, d)).mpr ⟨hd, le_rfl⟩))

/-- Strict positivity `0 < H(f)` when `1 ≤ d`, `Monotone f`, and `f 0 < f d`. -/
theorem sensitivityParam_pos {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (_hf_mono : Monotone f)
    (hf_lt : f 0 < f d) : 0 < sensitivityParam f d := by
  rw [sensitivityParam_def, dite_eq_left (sensitivityPairs_nonempty hd)]
  exact inv_pos.mpr (sup'_sensitivityInvTerm_pos hd hf_lt)
/-- Upper bound on `H(f)` from any interval `0 ≤ L < U ≤ d` with `f L < f U`. -/
theorem sensitivityParam_le_of_lt {f : ℕ → ℝ} {d L U : ℕ} (hLU : L < U) (hUd : U ≤ d)
    (hf : f L < f U) :
    sensitivityParam f d ≤ (1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2 := by
  have hd : 1 ≤ d := by omega
  rw [sensitivityParam_def, dite_eq_left (sensitivityPairs_nonempty hd),
    ← sensitivityInvTerm_inv hLU hUd hf]
  exact inv_anti₀ (sensitivityInvTerm_pos hLU hUd hf)
    (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ sensitivityInvTerm f d p.1 p.2)
      ((@mem_sensitivityPairs d (L, U)).mpr ⟨hLU, hUd⟩))
/-- Attainment of `H(f)` at an optimal pair `0 ≤ L < U ≤ d` with `f L < f U`. -/
theorem exists_lt_sensitivityParam_eq {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_lt : f 0 < f d) : ∃ L U : ℕ, L < U ∧ U ≤ d ∧ f L < f U ∧
      sensitivityParam f d = (1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2 := by
  have hne := sensitivityPairs_nonempty hd
  obtain ⟨⟨L, U⟩, hp_mem, hp_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p ↦ sensitivityInvTerm f d p.1 p.2)
  obtain ⟨hLU, hUd⟩ := mem_sensitivityPairs.mp hp_mem
  have hpos_sup : 0 < sensitivityInvTerm f d L U := by
    rw [← hp_eq]; exact sup'_sensitivityInvTerm_pos hd hf_lt
  have hne_zero : f U - f L ≠ 0 := fun h0 ↦ by
    have hzero : sensitivityInvTerm f d L U = 0 := by simp [sensitivityInvTerm, h0]
    linarith
  have hf_lt_pair : f L < f U :=
    lt_of_le_of_ne (hf_mono hLU.le) (Ne.symm (sub_ne_zero.mp hne_zero))
  refine ⟨L, U, hLU, hUd, hf_lt_pair, ?_⟩
  rw [sensitivityParam_def, dite_eq_left hne, hp_eq, sensitivityInvTerm_inv hLU hUd hf_lt_pair]
/-- Extended-nonnegative characterization of `H(f)` as the exact infimum over `0 ≤ L < U ≤ d`. -/
theorem ofReal_sensitivityParam_eq_iInf {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_lt : f 0 < f d) : ENNReal.ofReal (sensitivityParam f d) =
      ⨅ (L : ℕ) (U : ℕ) (_ : L < U) (_ : U ≤ d),
        (ENNReal.ofReal ((U : ℝ) - L) /
          (ENNReal.ofReal (intervalBeta d L U) * ENNReal.ofReal (f U - f L))) ^ 2 := by
  have hconv : ∀ {L U : ℕ}, L < U → U ≤ d → f L < f U →
      ENNReal.ofReal ((1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2) =
        (ENNReal.ofReal ((U : ℝ) - L) /
          (ENNReal.ofReal (intervalBeta d L U) * ENNReal.ofReal (f U - f L))) ^ 2 := by
    intro L U hLU hUd hf; have hβ := intervalBeta_pos hLU hUd; have hfpos := sub_pos.mpr hf
    have heq : 1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L)) =
        ((U : ℝ) - L) / (intervalBeta d L U * (f U - f L)) := by
      rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [heq, ENNReal.ofReal_pow (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU.le))
      (mul_pos hβ hfpos).le), ENNReal.ofReal_div_of_pos (mul_pos hβ hfpos),
      ENNReal.ofReal_mul hβ.le]
  refine le_antisymm (le_iInf fun L ↦ le_iInf fun U ↦ le_iInf fun hLU ↦ le_iInf fun hUd ↦ ?_) ?_
  · by_cases hf : f L < f U
    · exact (ENNReal.ofReal_le_ofReal (sensitivityParam_le_of_lt hLU hUd hf)).trans_eq
        (hconv hLU hUd hf)
    · have hf_eq : f U - f L = 0 := by linarith [hf_mono hLU.le, not_lt.mp hf]
      have hne : ENNReal.ofReal ((U : ℝ) - L) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hLU))).ne'
      rw [hf_eq, ENNReal.ofReal_zero, mul_zero, ENNReal.div_zero hne, ENNReal.top_pow (by norm_num)]
      exact le_top
  · obtain ⟨L, U, hLU, hUd, hf, hEq⟩ := exists_lt_sensitivityParam_eq hd hf_mono hf_lt
    rw [hEq, hconv hLU hUd hf]
    exact iInf_le_of_le L (iInf_le_of_le U (iInf_le_of_le hLU (iInf_le _ hUd)))

/-- Hypergeometric test-positivity mean `μ(χ) = ∑ a, H(n, d, χ)(a) * f(a)`. -/
def hypergeomTestMean (f : ℕ → ℝ) (n d χ : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * f a
lemma hypergeomTestMean_def (f : ℕ → ℝ) (n d χ : ℕ) : hypergeomTestMean f n d χ =
    ∑ a ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * f a := rfl
/-- Hypergeometric test-positivity variance `σ²(χ) = ∑ a, H(n, d, χ)(a) * (f(a) - μ(χ))²`. -/
def hypergeomTestVar (f : ℕ → ℝ) (n d χ : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1),
    (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
      (f a - hypergeomTestMean f n d χ) ^ 2
lemma hypergeomTestVar_def (f : ℕ → ℝ) (n d χ : ℕ) : hypergeomTestVar f n d χ =
    ∑ a ∈ Finset.range (d + 1), (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
      (f a - hypergeomTestMean f n d χ) ^ 2 := rfl

private lemma hypergeometricWeight_eq_zero_of_lt_left {n d χ a : ℕ} (ha : d < a) :
    TauCeti.Probability.hypergeometricWeight n d χ a = 0 := by
  by_contra h
  have hmem := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ a).mp h; omega
private lemma sum_range_hypergeom_eq_sample {M : Type*} [AddCommMonoid M] (n d χ : ℕ)
    (g : ℕ → M) (hg0 : ∀ a, TauCeti.Probability.hypergeometricWeight n d χ a = 0 → g a = 0) :
    ∑ a ∈ Finset.range (d + 1), g a = ∑ a ∈ Finset.range (χ + 1), g a := by
  have hsub : ∀ a ∈ Finset.range (min d χ + 1),
      a ∈ Finset.range (d + 1) ∧ a ∈ Finset.range (χ + 1) := fun a ha ↦ by
    rw [Finset.mem_range] at ha; simp only [Finset.mem_range]; omega
  have hs1 : ∑ a ∈ Finset.range (d + 1), g a = ∑ a ∈ Finset.range (min d χ + 1), g a := by
    refine (Finset.sum_subset (fun a ha ↦ (hsub a ha).1) fun a ha hnot ↦ ?_).symm
    rw [Finset.mem_range] at ha hnot
    exact hg0 a (TauCeti.Probability.hypergeometricWeight_of_not_le (by omega))
  have hs2 : ∑ a ∈ Finset.range (χ + 1), g a = ∑ a ∈ Finset.range (min d χ + 1), g a := by
    refine (Finset.sum_subset (fun a ha ↦ (hsub a ha).2) fun a ha hnot ↦ ?_).symm
    rw [Finset.mem_range] at ha hnot
    exact hg0 a (hypergeometricWeight_eq_zero_of_lt_left (by omega))
  rw [hs1, hs2]
private lemma sum_hypergeometricWeight_toReal {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) :
    ∑ a ∈ Finset.range (d + 1), (TauCeti.Probability.hypergeometricWeight n d χ a).toReal = 1 := by
  have hsum : ∑ a ∈ Finset.range (d + 1), TauCeti.Probability.hypergeometricWeight n d χ a = 1 := by
    rw [sum_range_hypergeom_eq_sample n d χ _ (fun _ h ↦ h)]
    exact TauCeti.Probability.sum_hypergeometricWeight hd hχ
  rw [← ENNReal.toReal_sum (fun a _ ↦ TauCeti.Probability.hypergeometricWeight_ne_top n d χ a hχ),
    hsum, ENNReal.toReal_one]

/-- Bridge between `hypergeomTestMean f n d χ` and expectation under `hypergeometricMeasure`. -/
theorem hypergeomTestMean_eq_integral (f : ℕ → ℝ) {n d : ℕ} (χ : ℕ) (hd : d ≤ n) :
    hypergeomTestMean f n d χ = ∫ a, f a ∂(TauCeti.Probability.hypergeometricMeasure n d χ) := by
  rw [TauCeti.Probability.integral_hypergeometricMeasure f hd, hypergeomTestMean_def]
  simp only [smul_eq_mul]; exact sum_range_hypergeom_eq_sample n d χ _ (fun a ha ↦ by simp [ha])
/-- Bridge between `hypergeomTestVar f n d χ` and variance under `hypergeometricMeasure`. -/
theorem hypergeomTestVar_eq_variance (f : ℕ → ℝ) {n d : ℕ} (χ : ℕ) (hd : d ≤ n) :
    hypergeomTestVar f n d χ = variance f (TauCeti.Probability.hypergeometricMeasure n d χ) := by
  have hm := hypergeomTestMean_eq_integral f χ hd
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    ← hm, TauCeti.Probability.integral_hypergeometricMeasure _ hd, hypergeomTestVar_def]
  simp only [smul_eq_mul]; exact sum_range_hypergeom_eq_sample n d χ _ (fun a ha ↦ by simp [ha])

/-- Remark 2 lower bound `f 0 ≤ μ(χ)` for monotone `f` when `d ≤ n` and `χ ≤ n`. -/
theorem le_hypergeomTestMean {f : ℕ → ℝ} {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n)
    (hf_mono : Monotone f) : f 0 ≤ hypergeomTestMean f n d χ := by
  rw [hypergeomTestMean_def]
  have h0 : f 0 = ∑ a ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * f 0 := by
    rw [← Finset.sum_mul, sum_hypergeometricWeight_toReal hd hχ, one_mul]
  exact h0.trans_le (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hf_mono (Nat.zero_le a)) ENNReal.toReal_nonneg)
/-- Remark 2 upper bound `μ(χ) ≤ f d` for monotone `f` when `d ≤ n` and `χ ≤ n`. -/
theorem hypergeomTestMean_le {f : ℕ → ℝ} {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n)
    (hf_mono : Monotone f) : hypergeomTestMean f n d χ ≤ f d := by
  rw [hypergeomTestMean_def]
  exact (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
    (hf_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, sum_hypergeometricWeight_toReal hd hχ, one_mul])

/-- Second-moment identity `σ²(χ) = (∑ a, H(n, d, χ)(a) * f(a)²) - μ(χ)²`. -/
theorem hypergeomTestVar_eq_sum_sq_sub {f : ℕ → ℝ} {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) :
    hypergeomTestVar f n d χ =
      (∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (f a) ^ 2) -
        (hypergeomTestMean f n d χ) ^ 2 := by
  rw [hypergeomTestVar_def]
  have hexp : ∑ a ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
        (f a - hypergeomTestMean f n d χ) ^ 2 =
      (∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (f a) ^ 2) -
        2 * hypergeomTestMean f n d χ * hypergeomTestMean f n d χ +
        (hypergeomTestMean f n d χ) ^ 2 *
          (∑ a ∈ Finset.range (d + 1),
            (TauCeti.Probability.hypergeometricWeight n d χ a).toReal) := by
    rw [hypergeomTestMean_def]
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hexp, sum_hypergeometricWeight_toReal hd hχ]; ring
/-- Variance upper bound `σ²(χ) ≤ μ(χ) * (1 - μ(χ))` when `f : ℕ → [0, 1]`. -/
theorem hypergeomTestVar_le_mul_one_sub {f : ℕ → ℝ} {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) :
    hypergeomTestVar f n d χ ≤ hypergeomTestMean f n d χ * (1 - hypergeomTestMean f n d χ) := by
  rw [hypergeomTestVar_eq_sum_sq_sub hd hχ]
  have hsq : ∑ a ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (f a) ^ 2 ≤
      hypergeomTestMean f n d χ := by
    rw [hypergeomTestMean_def]
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    nlinarith [(hf_mem a).1, (hf_mem a).2]
  linarith

private lemma mean_mem_Ioo_of_var_pos {f : ℕ → ℝ} {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hvar : 0 < hypergeomTestVar f n d χ) :
    hypergeomTestMean f n d χ ∈ Set.Ioo 0 1 := by
  have hpos := hvar.trans_le (hypergeomTestVar_le_mul_one_sub hd hχ hf_mem)
  have hm0 := (hf_mem 0).1.trans (le_hypergeomTestMean hd hχ hf_mono)
  have hm1 := (hypergeomTestMean_le hd hχ hf_mono).trans (hf_mem d).2
  refine ⟨?_, ?_⟩
  · by_contra! h0; rw [le_antisymm h0 hm0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  · by_contra! h1; rw [le_antisymm hm1 h1, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Existence of a non-trivial pool size `χ ∈ {1, ..., n - 1}` with `0 < σ²(χ)` and
`μ(χ) ∈ (0, 1)` whenever `1 ≤ d < n`, `Monotone f`, and `f 0 < f d`. -/
theorem exists_pool_hypergeomTestVar_pos {f : ℕ → ℝ} {n d : ℕ} (_hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    ∃ χ ∈ Finset.Icc 1 (n - 1),
      0 < hypergeomTestVar f n d χ ∧ hypergeomTestMean f n d χ ∈ Set.Ioo 0 1 := by
  obtain ⟨j₀, hj₀, hfj₀⟩ := exists_lt_step_of_lt hf_lt
  have hj₀d : j₀ < d := Finset.mem_range.mp hj₀; let χ : ℕ := j₀ + 1
  have hχ_mem : χ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hχ_le : χ ≤ n := by omega
  have hw0 : 0 < (TauCeti.Probability.hypergeometricWeight n d χ j₀).toReal :=
    ENNReal.toReal_pos
      ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ j₀).mpr (by omega))
      (TauCeti.Probability.hypergeometricWeight_ne_top n d χ j₀ hχ_le)
  have hw1 : 0 < (TauCeti.Probability.hypergeometricWeight n d χ (j₀ + 1)).toReal :=
    ENNReal.toReal_pos
      ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ (j₀ + 1)).mpr (by omega))
      (TauCeti.Probability.hypergeometricWeight_ne_top n d χ (j₀ + 1) hχ_le)
  have hvar : 0 < hypergeomTestVar f n d χ := by
    rw [hypergeomTestVar_def]
    have hsum_pos : 0 < (TauCeti.Probability.hypergeometricWeight n d χ j₀).toReal *
        (f j₀ - hypergeomTestMean f n d χ) ^ 2 +
        (TauCeti.Probability.hypergeometricWeight n d χ (j₀ + 1)).toReal *
          (f (j₀ + 1) - hypergeomTestMean f n d χ) ^ 2 := by
      by_contra! hle
      have h1 : 0 ≤ (TauCeti.Probability.hypergeometricWeight n d χ j₀).toReal *
          (f j₀ - hypergeomTestMean f n d χ) ^ 2 := by positivity
      have h2 : 0 ≤ (TauCeti.Probability.hypergeometricWeight n d χ (j₀ + 1)).toReal *
          (f (j₀ + 1) - hypergeomTestMean f n d χ) ^ 2 := by positivity
      have hsq0 : (f j₀ - hypergeomTestMean f n d χ) ^ 2 = 0 := by nlinarith
      have hsq1 : (f (j₀ + 1) - hypergeomTestMean f n d χ) ^ 2 = 0 := by nlinarith
      linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0), sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)]
    have hpair : ({j₀, j₀ + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ha ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun a ↦ (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
        (f a - hypergeomTestMean f n d χ) ^ 2) (fun _ _ _ ↦ by positivity)
    rw [Finset.sum_pair (by omega)] at hle; exact hsum_pos.trans_le hle
  exact ⟨χ, hχ_mem, hvar, mean_mem_Ioo_of_var_pos hdn.le hχ_le hf_mono hf_mem hvar⟩

/-- Normalized variance ratio `σ²(χ) / (μ(χ) * (1 - μ(χ)))` for pool size `χ`. -/
def poolVarianceRatio (f : ℕ → ℝ) (n d χ : ℕ) : ℝ :=
  hypergeomTestVar f n d χ / (hypergeomTestMean f n d χ * (1 - hypergeomTestMean f n d χ))
lemma exists_optPoolSize {f : ℕ → ℝ} {n d : ℕ} (hn : 1 < n) :
    ∃ χ ∈ Finset.Icc 1 (n - 1), ∀ χ' ∈ Finset.Icc 1 (n - 1),
      poolVarianceRatio f n d χ' ≤ poolVarianceRatio f n d χ := by
  have hne : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨χ, hχ_mem, hχ_eq⟩ := Finset.exists_mem_eq_sup' hne (poolVarianceRatio f n d)
  exact ⟨χ, hχ_mem, fun χ' hχ' ↦ hχ_eq ▸ Finset.le_sup' (poolVarianceRatio f n d) hχ'⟩

/-- Optimal pool size `χ* ∈ {1, ..., n - 1}` maximizing `σ²(χ) / (μ(χ) * (1 - μ(χ)))`,
defaulting to `1` when `n ≤ 1`. -/
def optPoolSize (f : ℕ → ℝ) (n d : ℕ) : ℕ :=
  if h : 1 < n then (exists_optPoolSize (f := f) (d := d) h).choose else 1
lemma optPoolSize_def (f : ℕ → ℝ) (n d : ℕ) : optPoolSize f n d =
    if h : 1 < n then (exists_optPoolSize (f := f) (d := d) h).choose else 1 := rfl
/-- `optPoolSize f n d` lies in `{1, ..., n - 1}` whenever `1 < n`. -/
theorem optPoolSize_mem_Icc (f : ℕ → ℝ) {n : ℕ} (d : ℕ) (hn : 1 < n) :
    optPoolSize f n d ∈ Finset.Icc 1 (n - 1) := by
  rw [optPoolSize_def, dite_eq_left hn]
  exact (exists_optPoolSize (f := f) (d := d) hn).choose_spec.1

/-- Concentration parameter `h(f) = min_{1 ≤ χ ≤ n - 1} μ(χ)(1 - μ(χ)) / σ²(χ)`. -/
def concentrationParam (f : ℕ → ℝ) (n d : ℕ) : ℝ :=
  (poolVarianceRatio f n d (optPoolSize f n d))⁻¹
lemma concentrationParam_def (f : ℕ → ℝ) (n d : ℕ) : concentrationParam f n d =
    (hypergeomTestVar f n d (optPoolSize f n d) /
      (hypergeomTestMean f n d (optPoolSize f n d) *
        (1 - hypergeomTestMean f n d (optPoolSize f n d))))⁻¹ := rfl
/-- Ratio bound `σ²(χ) / (μ(χ)(1 - μ(χ))) ≤ (h(f))⁻¹` for every `χ ∈ {1, ..., n - 1}`. -/
theorem div_le_inv_concentrationParam {f : ℕ → ℝ} {n d χ : ℕ} (_hd1 : 1 ≤ d) (hdn : d < n)
    (_hf_mono : Monotone f) (_hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (_hf_lt : f 0 < f d)
    (hχ : χ ∈ Finset.Icc 1 (n - 1)) :
    hypergeomTestVar f n d χ / (hypergeomTestMean f n d χ * (1 - hypergeomTestMean f n d χ)) ≤
      (concentrationParam f n d)⁻¹ := by
  have hn : 1 < n := by omega
  have hopt : optPoolSize f n d = (exists_optPoolSize (f := f) (d := d) hn).choose := by
    rw [optPoolSize_def, dite_eq_left hn]
  rw [concentrationParam_def, inv_inv]
  change poolVarianceRatio f n d χ ≤ poolVarianceRatio f n d (optPoolSize f n d)
  rw [hopt]; exact (exists_optPoolSize (f := f) (d := d) hn).choose_spec.2 χ hχ
/-- At the optimal pool size `χ*`, the hypergeometric variance is strictly positive. -/
theorem hypergeomTestVar_optPoolSize_pos {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    0 < hypergeomTestVar f n d (optPoolSize f n d) := by
  obtain ⟨χ₀, hχ₀_mem, hvar₀, hmean₀⟩ :=
    exists_pool_hypergeomTestVar_pos hd1 hdn hf_mono hf_mem hf_lt
  have hratio₀ : 0 < hypergeomTestVar f n d χ₀ /
      (hypergeomTestMean f n d χ₀ * (1 - hypergeomTestMean f n d χ₀)) :=
    div_pos hvar₀ (mul_pos hmean₀.1 (sub_pos.mpr hmean₀.2))
  have hle := div_le_inv_concentrationParam hd1 hdn hf_mono hf_mem hf_lt hχ₀_mem
  rw [concentrationParam_def, inv_inv] at hle
  have hopt_pos := hratio₀.trans_le hle
  by_contra! hle0
  have hvar_zero : hypergeomTestVar f n d (optPoolSize f n d) = 0 := by
    have hnn : 0 ≤ hypergeomTestVar f n d (optPoolSize f n d) := by
      rw [hypergeomTestVar_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  rw [hvar_zero, zero_div] at hopt_pos; exact lt_irrefl 0 hopt_pos
/-- At the optimal pool size `χ*`, the hypergeometric mean lies strictly in `(0, 1)`. -/
theorem hypergeomTestMean_optPoolSize_mem_Ioo {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    hypergeomTestMean f n d (optPoolSize f n d) ∈ Set.Ioo 0 1 := by
  have hn : 1 < n := by omega
  have hχ_le : optPoolSize f n d ≤ n := by
    have := (Finset.mem_Icc.mp (optPoolSize_mem_Icc f d hn)).2; omega
  exact mean_mem_Ioo_of_var_pos hdn.le hχ_le hf_mono hf_mem
    (hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt)
/-- Explicit formula `h(f) = μ(χ*)(1 - μ(χ*)) / σ²(χ*)`. -/
theorem concentrationParam_eq_optPoolSize {f : ℕ → ℝ} {n d : ℕ} : concentrationParam f n d =
    hypergeomTestMean f n d (optPoolSize f n d) *
      (1 - hypergeomTestMean f n d (optPoolSize f n d)) /
      hypergeomTestVar f n d (optPoolSize f n d) := by rw [concentrationParam_def, inv_div]
/-- Minimality of `h(f)`: for any `χ ∈ {1, ..., n - 1}` with `0 < σ²(χ)`,
`h(f) ≤ μ(χ)(1 - μ(χ)) / σ²(χ)`. -/
theorem concentrationParam_le_of_var_pos {f : ℕ → ℝ} {n d χ : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hχ : χ ∈ Finset.Icc 1 (n - 1)) (hvar : 0 < hypergeomTestVar f n d χ) :
    concentrationParam f n d ≤
      hypergeomTestMean f n d χ * (1 - hypergeomTestMean f n d χ) / hypergeomTestVar f n d χ := by
  have hχ_le : χ ≤ n := by have := (Finset.mem_Icc.mp hχ).2; omega
  have hmean_pos := hvar.trans_le (hypergeomTestVar_le_mul_one_sub hdn.le hχ_le hf_mem)
  have hrec := inv_anti₀ (div_pos hvar hmean_pos)
    (div_le_inv_concentrationParam hd1 hdn hf_mono hf_mem hf_lt hχ)
  simpa [inv_inv, inv_div] using hrec
/-- Remark 3 lower bound `1 ≤ h(f)` whenever `1 ≤ d < n`, `Monotone f`, `f : ℕ → [0, 1]`, and
`f 0 < f d`. -/
theorem one_le_concentrationParam {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    1 ≤ concentrationParam f n d := by
  have hn : 1 < n := by omega
  have hχ_le : optPoolSize f n d ≤ n := by
    have := (Finset.mem_Icc.mp (optPoolSize_mem_Icc f d hn)).2; omega
  rw [concentrationParam_eq_optPoolSize,
    one_le_div (hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt)]
  exact hypergeomTestVar_le_mul_one_sub hdn.le hχ_le hf_mem

/-! ### Combinatorial pool statistics, decoding rules, and finite probability models -/

/-- Pool size `χ_t` of test `t` in test matrix `M`. -/
def poolSize {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (t : Fin T) : ℕ :=
  (Finset.univ.filter fun i ↦ M t i).card
lemma poolSize_def {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (t : Fin T) :
    poolSize M t = (Finset.univ.filter fun i ↦ M t i).card := rfl
lemma poolSize_le {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (t : Fin T) :
    poolSize M t ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
/-- Number of defective items in `D` included in test `t` of test matrix `M`. -/
def poolDefectives {T n : ℕ} (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool)
    (t : Fin T) : ℕ := (D.filter fun i ↦ M t i).card
lemma poolDefectives_def {T n : ℕ} (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool)
    (t : Fin T) : poolDefectives D M t = (D.filter fun i ↦ M t i).card := rfl
lemma poolDefectives_eq_card_inter {T n : ℕ} (D : Finset (Fin n))
    (M : Matrix (Fin T) (Fin n) Bool) (t : Fin T) :
    poolDefectives D M t = (D ∩ Finset.univ.filter fun i ↦ M t i).card := by
  rw [poolDefectives_def]; congr 1; ext i; simp
lemma poolDefectives_le_card {T n : ℕ} (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool)
    (t : Fin T) : poolDefectives D M t ≤ D.card := Finset.card_filter_le _ _
/-- Number `m_i` of tests in `M` that include item `i`. -/
def itemInclTests {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t ↦ M t i).card
lemma itemInclTests_def {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) :
    itemInclTests M i = (Finset.univ.filter fun t ↦ M t i).card := rfl
/-- Number `m_i^+` of tests in `M` that include item `i` and yield positive outcome `Y`. -/
def itemInclPosTests {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : ℕ := (Finset.univ.filter fun t ↦ M t i && Y t).card
lemma itemInclPosTests_def {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : itemInclPosTests M Y i = (Finset.univ.filter fun t ↦ M t i && Y t).card := rfl
/-- Number `s_i` of tests in `M` that exclude item `i`. -/
def itemExclTests {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t ↦ !M t i).card
lemma itemExclTests_def {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) :
    itemExclTests M i = (Finset.univ.filter fun t ↦ !M t i).card := rfl
/-- Number `s_i^+` of tests in `M` that exclude item `i` and yield positive outcome `Y`. -/
def itemExclPosTests {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : ℕ := (Finset.univ.filter fun t ↦ !M t i && Y t).card
lemma itemExclPosTests_def {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : itemExclPosTests M Y i = (Finset.univ.filter fun t ↦ !M t i && Y t).card := rfl
lemma itemInclPosTests_le {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : itemInclPosTests M Y i ≤ itemInclTests M i :=
  Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
lemma itemExclPosTests_le {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (i : Fin n) : itemExclPosTests M Y i ≤ itemExclTests M i :=
  Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
lemma itemInclTests_add_itemExclTests {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) :
    itemInclTests M i + itemExclTests M i = T := by
  rw [itemInclTests_def, itemExclTests_def]
  simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
    (p := fun t ↦ M t i = true)

/-- Decoding Rule 1: declares item `i` defective iff `m_i^+ / m_i > (P(-, q) + P(+, q)) / 2`. -/
def decodeRule1 (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
      (itemInclPosTests M Y i : ℝ) / (itemInclTests M i : ℝ)
lemma decodeRule1_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : decodeRule1 f d q M Y =
      Finset.univ.filter fun i ↦ (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
        (itemInclPosTests M Y i : ℝ) / (itemInclTests M i : ℝ) := rfl
@[simp, grind =] lemma mem_decodeRule1 {f : ℕ → ℝ} {d : ℕ} {q : ℝ} {T n : ℕ}
    {M : Matrix (Fin T) (Fin n) Bool} {Y : Fin T → Bool} {i : Fin n} :
    i ∈ decodeRule1 f d q M Y ↔ (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
      (itemInclPosTests M Y i : ℝ) / (itemInclTests M i : ℝ) := by
  rw [decodeRule1_def, Finset.mem_filter]; simp
/-- Decoding Rule 2: declares item `i` defective iff `s_i^+ / s_i ≤ (Q(-, q) + Q(+, q)) / 2`. -/
def decodeRule2 (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    (itemExclPosTests M Y i : ℝ) / (itemExclTests M i : ℝ) ≤
      (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2
lemma decodeRule2_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : decodeRule2 f d q M Y =
      Finset.univ.filter fun i ↦ (itemExclPosTests M Y i : ℝ) / (itemExclTests M i : ℝ) ≤
        (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2 := rfl
@[simp, grind =] lemma mem_decodeRule2 {f : ℕ → ℝ} {d : ℕ} {q : ℝ} {T n : ℕ}
    {M : Matrix (Fin T) (Fin n) Bool} {Y : Fin T → Bool} {i : Fin n} :
    i ∈ decodeRule2 f d q M Y ↔ (itemExclPosTests M Y i : ℝ) / (itemExclTests M i : ℝ) ≤
      (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2 := by
  rw [decodeRule2_def, Finset.mem_filter]; simp
/-- Combined Bernoulli decoder selecting Rule 1 when `q ≤ 1 / 2` and Rule 2 when `q > 1 / 2`. -/
def bernoulliDecode (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : Finset (Fin n) :=
  if q ≤ 1 / 2 then decodeRule1 f d q M Y else decodeRule2 f d q M Y
lemma bernoulliDecode_def (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : bernoulliDecode f d q M Y =
      if q ≤ 1 / 2 then decodeRule1 f d q M Y else decodeRule2 f d q M Y := rfl
lemma bernoulliDecode_of_le {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hq : q ≤ 1 / 2) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    bernoulliDecode f d q M Y = decodeRule1 f d q M Y := ite_eq_left hq
lemma bernoulliDecode_of_gt {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hq : 1 / 2 < q) {T n : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    bernoulliDecode f d q M Y = decodeRule2 f d q M Y := ite_eq_right (not_le.mpr hq)

lemma uniformDefectivePMF_sum (n d : ℕ) (hd : d ≤ n) :
    ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (if D.card = d then ((n.choose d : ℝ≥0∞))⁻¹ else 0) = 1 := by
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard d).card = n.choose d := by
    simp [Finset.card_powersetCard]
  calc ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (if D.card = d then ((n.choose d : ℝ≥0∞))⁻¹ else 0)
      = ∑ _D ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ((n.choose d : ℝ≥0∞))⁻¹ :=
        Finset.sum_congr rfl fun D hD ↦ ite_eq_left (Finset.mem_powersetCard.mp hD).2
    _ = (n.choose d : ℝ≥0∞) * ((n.choose d : ℝ≥0∞))⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne')
        (ENNReal.natCast_ne_top _)
/-- Uniform `PMF` over `d`-element defective subsets `D ⊆ Fin n`. -/
def uniformDefectivePMF (n d : ℕ) (hd : d ≤ n) : PMF (Finset (Fin n)) :=
  PMF.ofFinset (fun D ↦ if D.card = d then ((n.choose d : ℝ≥0∞))⁻¹ else 0)
    ((Finset.univ : Finset (Fin n)).powersetCard d) (uniformDefectivePMF_sum n d hd)
    (fun D hD ↦
      ite_eq_right fun heq ↦ hD (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, heq⟩))
lemma uniformDefectivePMF_def (n d : ℕ) (hd : d ≤ n) :
    (uniformDefectivePMF n d hd : Finset (Fin n) → ENNReal) =
      fun D ↦ if D.card = d then ((n.choose d : ℝ≥0∞))⁻¹ else 0 := rfl
@[simp, grind =] lemma uniformDefectivePMF_apply (n d : ℕ) (hd : d ≤ n) (D : Finset (Fin n)) :
    uniformDefectivePMF n d hd D = if D.card = d then ((n.choose d : ℝ≥0∞))⁻¹ else 0 := rfl
@[simp] lemma support_uniformDefectivePMF (n d : ℕ) (hd : d ≤ n) :
    (uniformDefectivePMF n d hd).support =
      ((Finset.univ : Finset (Fin n)).powersetCard d : Set (Finset (Fin n))) := by
  ext D; simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]
lemma toMeasure_uniformDefectivePMF (n d : ℕ) (hd : d ≤ n) :
    (uniformDefectivePMF n d hd).toMeasure =
      uniformOn ((Finset.univ : Finset (Fin n)).powersetCard d : Set (Finset (Fin n))) := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset]; refine Measure.ext_of_singleton fun D ↦ ?_
  rw [(uniformDefectivePMF n d hd).toMeasure_apply_singleton D (measurableSet_singleton D),
    Measure.uniformOfFinset_apply_singleton]
  simp [Finset.card_powersetCard, Finset.mem_powersetCard]

lemma bernoulliBitPMF_sum (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
/-- Bernoulli `PMF Bool` assigning `ENNReal.ofReal p` to `true` and `ENNReal.ofReal (1 - p)`
to `false`, for `p ∈ [0, 1]`. -/
def bernoulliBitPMF (p : ℝ) (hp : p ∈ Set.Icc 0 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (bernoulliBitPMF_sum p hp)
lemma bernoulliBitPMF_def (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliBitPMF p hp : Bool → ENNReal) =
      fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl
@[simp, grind =] lemma bernoulliBitPMF_apply (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    bernoulliBitPMF p hp b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl
lemma bernoulliBitPMF_toReal (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    (bernoulliBitPMF p hp b).toReal = if b then p else 1 - p := by
  cases b <;> simp [ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

lemma bernoulliMatrixPMF_sum (T n : ℕ) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    ∑ M : Matrix (Fin T) (Fin n) Bool, ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (M t i) =
      1 := by
  let e : (Fin T → Fin n → Bool) ≃ Matrix (Fin T) (Fin n) Bool := Matrix.of
  rw [← Fintype.sum_equiv e (fun f ↦ ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (f t i))
    (fun M ↦ ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (M t i)) (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (g : Fin n → Bool) ↦
    ∏ i : Fin n, bernoulliBitPMF q hq (g i))]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [← Fintype.prod_sum (fun (_ : Fin n) b ↦ bernoulliBitPMF q hq b)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_bool]; simpa [bernoulliBitPMF_apply] using bernoulliBitPMF_sum q hq
/-- Product `PMF` over `T × n` i.i.d. `Bernoulli(q)` binary test matrices. -/
def bernoulliMatrixPMF (T n : ℕ) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    PMF (Matrix (Fin T) (Fin n) Bool) :=
  PMF.ofFintype (fun M ↦ ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (M t i))
    (bernoulliMatrixPMF_sum T n q hq)
lemma bernoulliMatrixPMF_def (T n : ℕ) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    (bernoulliMatrixPMF T n q hq : Matrix (Fin T) (Fin n) Bool → ENNReal) =
      fun M ↦ ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (M t i) := rfl
@[simp, grind =] lemma bernoulliMatrixPMF_apply (T n : ℕ) (q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (M : Matrix (Fin T) (Fin n) Bool) :
    bernoulliMatrixPMF T n q hq M = ∏ t : Fin T, ∏ i : Fin n, bernoulliBitPMF q hq (M t i) := rfl

lemma testOutcomePMF_sum (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {T n : ℕ}
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) :
    ∑ Y : Fin T → Bool, ∏ t : Fin T, bernoulliBitPMF (f (poolDefectives D M t)) (hf _) (Y t) =
      1 := by
  rw [← Fintype.prod_sum (fun t b ↦ bernoulliBitPMF (f (poolDefectives D M t)) (hf _) b)]
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [Fintype.sum_bool]; simpa [bernoulliBitPMF_apply] using bernoulliBitPMF_sum _ (hf _)
/-- Conditional `PMF` on test outcome vectors `Y : Fin T → Bool` given defective set `D` and
test matrix `M`. -/
def testOutcomePMF (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {T n : ℕ}
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) : PMF (Fin T → Bool) :=
  PMF.ofFintype (fun Y ↦ ∏ t : Fin T, bernoulliBitPMF (f (poolDefectives D M t)) (hf _) (Y t))
    (testOutcomePMF_sum f hf D M)
lemma testOutcomePMF_def (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {T n : ℕ}
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) :
    (testOutcomePMF f hf D M : (Fin T → Bool) → ENNReal) =
      fun Y ↦ ∏ t : Fin T, bernoulliBitPMF (f (poolDefectives D M t)) (hf _) (Y t) := rfl
@[simp, grind =] lemma testOutcomePMF_apply (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {T n : ℕ}
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    testOutcomePMF f hf D M Y =
      ∏ t : Fin T, bernoulliBitPMF (f (poolDefectives D M t)) (hf _) (Y t) := rfl

/-- Joint `PMF` of `(D, M, Y)` under the Bernoulli(`q`) group-testing design. -/
def bernoulliDesignPMF (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    PMF (Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool)) :=
  (uniformDefectivePMF n d hd).bind fun D ↦ (bernoulliMatrixPMF T n q hq).bind fun M ↦
    (testOutcomePMF f hf D M).map fun Y ↦ (D, M, Y)
lemma bernoulliDesignPMF_def (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) : bernoulliDesignPMF f hf n d T hd q hq =
    (uniformDefectivePMF n d hd).bind fun D ↦ (bernoulliMatrixPMF T n q hq).bind fun M ↦
      (testOutcomePMF f hf D M).map fun Y ↦ (D, M, Y) := rfl
/-- Joint probability measure on `(D, M, Y)` under the Bernoulli(`q`) group-testing design. -/
def bernoulliDesignMeasure (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    Measure (Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool)) :=
  (bernoulliDesignPMF f hf n d T hd q hq).toMeasure
lemma bernoulliDesignMeasure_def (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) : bernoulliDesignMeasure f hf n d T hd q hq =
    (bernoulliDesignPMF f hf n d T hd q hq).toMeasure := rfl
instance isProbabilityMeasure_bernoulliDesignMeasure (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (n d T : ℕ) (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (bernoulliDesignMeasure f hf n d T hd q hq) := by
  rw [bernoulliDesignMeasure_def]; infer_instance
@[simp] lemma bernoulliDesignPMF_apply (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) (D : Finset (Fin n))
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    bernoulliDesignPMF f hf n d T hd q hq (D, M, Y) =
      uniformDefectivePMF n d hd D * bernoulliMatrixPMF T n q hq M *
        testOutcomePMF f hf D M Y := by
  classical rw [bernoulliDesignPMF_def, PMF.bind_apply, tsum_eq_single D]
  · rw [PMF.bind_apply, tsum_eq_single M]
    · rw [PMF.map_apply, tsum_eq_single Y]
      · simp [mul_assoc]
      · intro Y' hY'; simp [show (D, M, Y) ≠ (D, M, Y') by rintro ⟨⟩; exact hY' rfl]
    · intro M' hM'; rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_eq_zero_iff]; intro Y'
      simp [show (D, M, Y) ≠ (D, M', Y') by rintro ⟨⟩; exact hM' rfl]
  · intro D' hD'; rw [mul_eq_zero]; right; rw [PMF.bind_apply, tsum_eq_zero_iff]; intro M'
    rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_eq_zero_iff]; intro Y'
    simp [show (D, M, Y) ≠ (D', M', Y') by rintro ⟨⟩; exact hD' rfl]
@[simp] lemma bernoulliDesignMeasure_singleton (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (n d T : ℕ) (hd : d ≤ n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) (D : Finset (Fin n))
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    bernoulliDesignMeasure f hf n d T hd q hq {(D, M, Y)} =
      uniformDefectivePMF n d hd D * bernoulliMatrixPMF T n q hq M *
        testOutcomePMF f hf D M Y := by
  rw [bernoulliDesignMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    bernoulliDesignPMF_apply]

/-- Joint `PMF` of `(D, M, Y, Dhat)` for any non-adaptive design and decoder. -/
def nonAdaptiveTrialPMF (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    PMF (Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool) × Finset (Fin n)) :=
  (uniformDefectivePMF n d hd).bind fun D ↦ design.bind fun M ↦
    (testOutcomePMF f hf D M).bind fun Y ↦ (decoder M Y).map fun Dhat ↦ (D, M, Y, Dhat)
lemma nonAdaptiveTrialPMF_def (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    nonAdaptiveTrialPMF f hf n d T hd design decoder =
      (uniformDefectivePMF n d hd).bind fun D ↦ design.bind fun M ↦
        (testOutcomePMF f hf D M).bind fun Y ↦ (decoder M Y).map fun Dhat ↦ (D, M, Y, Dhat) := rfl
/-- Joint probability measure of `(D, M, Y, Dhat)` for any non-adaptive design and decoder. -/
def nonAdaptiveTrialMeasure (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    Measure (Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool) × Finset (Fin n)) :=
  (nonAdaptiveTrialPMF f hf n d T hd design decoder).toMeasure
lemma nonAdaptiveTrialMeasure_def (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    nonAdaptiveTrialMeasure f hf n d T hd design decoder =
      (nonAdaptiveTrialPMF f hf n d T hd design decoder).toMeasure := rfl
instance isProbabilityMeasure_nonAdaptiveTrialMeasure (f : ℕ → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ) (hd : d ≤ n)
    (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    IsProbabilityMeasure (nonAdaptiveTrialMeasure f hf n d T hd design decoder) := by
  rw [nonAdaptiveTrialMeasure_def]; infer_instance
@[simp] lemma nonAdaptiveTrialPMF_apply (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n)))
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (Dhat : Finset (Fin n)) :
    nonAdaptiveTrialPMF f hf n d T hd design decoder (D, M, Y, Dhat) =
      uniformDefectivePMF n d hd D * design M * testOutcomePMF f hf D M Y *
        decoder M Y Dhat := by
  classical rw [nonAdaptiveTrialPMF_def, PMF.bind_apply, tsum_eq_single D]
  · rw [PMF.bind_apply, tsum_eq_single M]
    · rw [PMF.bind_apply, tsum_eq_single Y]
      · rw [PMF.map_apply, tsum_eq_single Dhat]
        · simp [mul_assoc]
        · intro Dhat' hDhat'
          simp [show (D, M, Y, Dhat) ≠ (D, M, Y, Dhat') by rintro ⟨⟩; exact hDhat' rfl]
      · intro Y' hY'; rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_eq_zero_iff]; intro Dhat'
        simp [show (D, M, Y, Dhat) ≠ (D, M, Y', Dhat') by rintro ⟨⟩; exact hY' rfl]
    · intro M' hM'; rw [mul_eq_zero]; right; rw [PMF.bind_apply, tsum_eq_zero_iff]; intro Y'
      rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_eq_zero_iff]; intro Dhat'
      simp [show (D, M, Y, Dhat) ≠ (D, M', Y', Dhat') by rintro ⟨⟩; exact hM' rfl]
  · intro D' hD'; rw [mul_eq_zero]; right; rw [PMF.bind_apply, tsum_eq_zero_iff]; intro M'
    rw [mul_eq_zero]; right; rw [PMF.bind_apply, tsum_eq_zero_iff]; intro Y'
    rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_eq_zero_iff]; intro Dhat'
    simp [show (D, M, Y, Dhat) ≠ (D', M', Y', Dhat') by rintro ⟨⟩; exact hD' rfl]
@[simp] lemma nonAdaptiveTrialMeasure_singleton (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (n d T : ℕ) (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n)))
    (D : Finset (Fin n)) (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool)
    (Dhat : Finset (Fin n)) :
    nonAdaptiveTrialMeasure f hf n d T hd design decoder {(D, M, Y, Dhat)} =
      uniformDefectivePMF n d hd D * design M * testOutcomePMF f hf D M Y *
        decoder M Y Dhat := by
  rw [nonAdaptiveTrialMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), nonAdaptiveTrialPMF_apply]

end Papers.arxiv_2102_10256
