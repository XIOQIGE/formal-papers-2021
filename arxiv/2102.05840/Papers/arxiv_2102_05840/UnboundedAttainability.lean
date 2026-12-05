module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_05840.TotalVariation

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unbounded Metric Space Attainability Example (Section 6, Equation `(\ref{eq21})`)

This module formalizes in Lean under standard Lean axioms an explicit unbounded metric space
example on `ℝ` from Section 6 (`\ref{eq21}`, `main.tex:1171-1179`) of Liangang Ma,
*Sequential convergence on the space of Borel measures* (`arXiv:2102.05840`), showing that the
total variation distance between two Borel probability measures can be attained by both an open
set and a closed set while failing to be attained by any bounded set or by any continuous test
function in `MemMeasurableIcc 1`.

## Main declarations

- `eq21PosSet` and `eq21NegSet`: Disjoint unions of unit open intervals `(2n, 2n + 1)` and
  `(2n + 1, 2n + 2)` on `ℝ`.
- `eq21Mu` and `eq21Nu`: Borel probability measures on `ℝ` with geometric weights `2^{-(n+1)}`
  supported on `eq21PosSet` and `eq21NegSet`, respectively.
- `eq21_tvDist` and `eq21_tvIntegralSup_one`: Exact total variation distance `2`.
- `eq21_attained_isOpen` and `eq21_attained_isClosed`: Attainment of the total variation distance
  on the open set `eq21PosSet` and on the closed set `eq21NegSetᶜ`.
- `eq21_not_attained_isBounded`: Strict non-attainment on every bounded subset of `ℝ`.
- `eq21_not_attained_continuous`: Strict non-attainment on every continuous function in
  `MemMeasurableIcc 1`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.05840`, Section 6,
`main.tex:1171-1179`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_05840

section UnboundedAttainabilityExample

/-- Union of the open intervals `(2n, 2n + 1)` for `n : ℕ`. -/
def eq21PosSet : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)

/-- Union of the open intervals `(2n + 1, 2n + 2)` for `n : ℕ`. -/
def eq21NegSet : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)

/-- Borel probability measure on `ℝ` with density `2^{-(n+1)}` on each `(2n, 2n + 1)`. -/
def eq21Mu : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • volume.restrict (Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) +
      1))

/-- Borel probability measure on `ℝ` with density `2^{-(n+1)}` on each `(2n + 1, 2n + 2)`. -/
def eq21Nu : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) •
      volume.restrict (Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2))

private lemma isOpen_eq21PosSet : IsOpen eq21PosSet :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma isOpen_eq21NegSet : IsOpen eq21NegSet :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma measurableSet_eq21PosSet : MeasurableSet eq21PosSet :=
  isOpen_eq21PosSet.measurableSet

private lemma measurableSet_eq21NegSet : MeasurableSet eq21NegSet :=
  isOpen_eq21NegSet.measurableSet

private lemma disjoint_pos_interval {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Set.Ioo (2 * (m : ℝ)) (2 * (m : ℝ) + 1))
      (Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith [hxm.2, hxn.1]
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    linarith [hxn.2, hxm.1]

private lemma disjoint_neg_interval {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Set.Ioo (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 2))
      (Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith [hxm.2, hxn.1]
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    linarith [hxn.2, hxm.1]

private lemma disjoint_pos_neg_interval (m n : ℕ) :
    Disjoint (Set.Ioo (2 * (m : ℝ)) (2 * (m : ℝ) + 1))
      (Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases le_or_gt m n with hle | hgt
  · have hle' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
    linarith [hxm.2, hxn.1]
  · have hgt' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    linarith [hxn.2, hxm.1]

private lemma disjoint_eq21PosSet_eq21NegSet : Disjoint eq21PosSet eq21NegSet := by
  rw [eq21PosSet, eq21NegSet, disjoint_iUnion_left]
  intro m
  rw [disjoint_iUnion_right]
  intro n
  exact disjoint_pos_neg_interval m n

private lemma tsum_ofReal_half_pow_succ :
    (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) = 1 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have heq : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) =
      fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
    ext n
    rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf]
  rw [heq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    rw [← one_div]
    exact (ENNReal.add_halves 1).symm
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma eq21Mu_apply {S : Set ℝ} (hS : MeasurableSet S) :
    eq21Mu S = ∑' n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        volume (S ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) := by
  rw [eq21Mu, Measure.sum_apply _ hS]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS]

private lemma eq21Nu_apply {S : Set ℝ} (hS : MeasurableSet S) :
    eq21Nu S = ∑' n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        volume (S ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) := by
  rw [eq21Nu, Measure.sum_apply _ hS]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS]

instance instIsProbabilityMeasureEq21Mu : IsProbabilityMeasure eq21Mu where
  measure_univ := by
    rw [eq21Mu_apply MeasurableSet.univ]
    have h1 : ∀ n : ℕ,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
            volume (univ ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
      rw [univ_inter, Real.volume_Ioo]
      norm_num
    simp_rw [h1]
    exact tsum_ofReal_half_pow_succ

instance instIsProbabilityMeasureEq21Nu : IsProbabilityMeasure eq21Nu where
  measure_univ := by
    rw [eq21Nu_apply MeasurableSet.univ]
    have h1 : ∀ n : ℕ,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
            volume (univ ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
      rw [univ_inter, Real.volume_Ioo]
      norm_num
    simp_rw [h1]
    exact tsum_ofReal_half_pow_succ

private lemma eq21Mu_eq21PosSet : eq21Mu eq21PosSet = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [eq21Mu_apply measurableSet_eq21PosSet]
  have h1 : ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          volume (eq21PosSet ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
    have hsub : Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1) ⊆ eq21PosSet :=
      subset_iUnion (fun k : ℕ ↦ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) n
    rw [inter_eq_right.mpr hsub, Real.volume_Ioo]
    norm_num
  simp_rw [h1]
  exact tsum_ofReal_half_pow_succ.ge

private lemma eq21Nu_eq21PosSet : eq21Nu eq21PosSet = 0 := by
  rw [eq21Nu_apply measurableSet_eq21PosSet]
  have h1 : ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          volume (eq21PosSet ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) = 0 := fun n ↦ by
    have hsub : Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) ⊆ eq21NegSet :=
      subset_iUnion (fun k : ℕ ↦ Set.Ioo (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)) n
    have hdisj : Disjoint eq21PosSet (Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) :=
      disjoint_eq21PosSet_eq21NegSet.mono_right hsub
    rw [hdisj.inter_eq, measure_empty, mul_zero]
  simp_rw [h1, tsum_zero]

private lemma eq21Nu_eq21NegSet : eq21Nu eq21NegSet = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [eq21Nu_apply measurableSet_eq21NegSet]
  have h1 : ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          volume (eq21NegSet ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
    have hsub : Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) ⊆ eq21NegSet :=
      subset_iUnion (fun k : ℕ ↦ Set.Ioo (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)) n
    rw [inter_eq_right.mpr hsub, Real.volume_Ioo]
    norm_num
  simp_rw [h1]
  exact tsum_ofReal_half_pow_succ.ge

private lemma eq21Mu_eq21NegSet : eq21Mu eq21NegSet = 0 := by
  rw [eq21Mu_apply measurableSet_eq21NegSet]
  have h1 : ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          volume (eq21NegSet ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) = 0 := fun n ↦ by
    have hsub : Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1) ⊆ eq21PosSet :=
      subset_iUnion (fun k : ℕ ↦ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) n
    have hdisj : Disjoint eq21NegSet (Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) :=
      disjoint_eq21PosSet_eq21NegSet.symm.mono_right hsub
    rw [hdisj.inter_eq, measure_empty, mul_zero]
  simp_rw [h1, tsum_zero]

private lemma abs_eq21_measureReal_sub_le_one (A : Set ℝ) :
    |eq21Mu.real A - eq21Nu.real A| ≤ 1 := by
  have hμ1 : eq21Mu.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hν1 : eq21Nu.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  exact abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_nonneg (μ := eq21Nu) (s := A)],
     by linarith [measureReal_nonneg (μ := eq21Mu) (s := A)]⟩

/-- The total variation distance between `eq21Mu` and `eq21Nu` is `2`. -/
theorem eq21_tvDist : MeasureTheory.tvDist eq21Mu eq21Nu = 2 := by
  have huniv : eq21Mu univ = eq21Nu univ := by simp
  obtain ⟨h1, h2⟩ := tvIntegralSup_one_eq_tvDist_of_univ_eq eq21Mu eq21Nu huniv
  have hsup :
      sSup {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ r = |eq21Mu.real A - eq21Nu.real A|} = 1 := by
    refine le_antisymm (csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_) ?_
    · rintro _ ⟨A, _, rfl⟩
      exact abs_eq21_measureReal_sub_le_one A
    · have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧
          r = |eq21Mu.real A - eq21Nu.real A|} := by
        refine ⟨eq21PosSet, measurableSet_eq21PosSet, ?_⟩
        simp [measureReal_def, eq21Mu_eq21PosSet, eq21Nu_eq21PosSet]
      exact le_csSup ⟨1, fun _ ⟨A, _, hr⟩ ↦ hr ▸ abs_eq21_measureReal_sub_le_one A⟩ hmem
  linarith

/-- The unit-bounded measurable integral supremum `tvIntegralSup 1 eq21Mu eq21Nu` equals `2`. -/
theorem eq21_tvIntegralSup_one : tvIntegralSup 1 eq21Mu eq21Nu = 2 := by
  rw [tvIntegralSup_one_eq_tvDist, eq21_tvDist]

/-- The total variation distance `tvDist eq21Mu eq21Nu = 2` is attained by the open set
`eq21PosSet`. -/
theorem eq21_attained_isOpen :
    ∃ B : Set ℝ, IsOpen B ∧
      2 * |eq21Mu.real B - eq21Nu.real B| = MeasureTheory.tvDist eq21Mu eq21Nu := by
  refine ⟨eq21PosSet, isOpen_eq21PosSet, ?_⟩
  rw [eq21_tvDist]
  simp [measureReal_def, eq21Mu_eq21PosSet, eq21Nu_eq21PosSet]

/-- The total variation distance `tvDist eq21Mu eq21Nu = 2` is attained by the closed set
`eq21NegSetᶜ`. -/
theorem eq21_attained_isClosed :
    ∃ F : Set ℝ, IsClosed F ∧
      2 * |eq21Mu.real F - eq21Nu.real F| = MeasureTheory.tvDist eq21Mu eq21Nu := by
  refine ⟨eq21NegSetᶜ, isOpen_eq21NegSet.isClosed_compl, ?_⟩
  have hμc : eq21Mu.real eq21NegSetᶜ = 1 := by
    have hadd := measureReal_add_measureReal_compl (μ := eq21Mu) measurableSet_eq21NegSet
    rw [probReal_univ, measureReal_def, eq21Mu_eq21NegSet, ENNReal.toReal_zero] at hadd
    linarith
  have hνc : eq21Nu.real eq21NegSetᶜ = 0 := by
    have hadd := measureReal_add_measureReal_compl (μ := eq21Nu) measurableSet_eq21NegSet
    rw [probReal_univ, measureReal_def, eq21Nu_eq21NegSet, ENNReal.toReal_one] at hadd
    linarith
  rw [eq21_tvDist, hμc, hνc]
  norm_num

/-- No bounded subset of `ℝ` attains `tvDist eq21Mu eq21Nu = 2`. -/
theorem eq21_not_attained_isBounded :
    ∀ S : Set ℝ, Bornology.IsBounded S →
      2 * |eq21Mu.real S - eq21Nu.real S| < MeasureTheory.tvDist eq21Mu eq21Nu := by
  intro S hS
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
  let I : Set ℝ := Set.Iic (2 * (N : ℝ))
  have hSI : S ⊆ I := fun x hx ↦ by
    have hd : |x| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hx)
    have hxR : x ≤ max R 0 := (le_abs_self x).trans (hd.trans (le_max_left R 0))
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    change x ≤ 2 * (N : ℝ)
    linarith
  have hdisj_pos : Disjoint I (Set.Ioo (2 * (N : ℝ)) (2 * (N : ℝ) + 1)) := by
    rw [Set.disjoint_left]; intro x hxI hxO; linarith [show x ≤ 2 * (N : ℝ) from hxI, hxO.1]
  have hdisj_neg : Disjoint I (Set.Ioo (2 * (N : ℝ) + 1) (2 * (N : ℝ) + 2)) := by
    rw [Set.disjoint_left]; intro x hxI hxO; linarith [show x ≤ 2 * (N : ℝ) from hxI, hxO.1]
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
  have hw_sum : (∑' n : ℕ, w n) = 1 := tsum_ofReal_half_pow_succ
  have hsingle : w N = ∑' n : ℕ, if n = N then w n else 0 := (tsum_ite_eq N w).symm
  have hμ_le : eq21Mu I + w N ≤ 1 := by
    rw [eq21Mu_apply measurableSet_Iic, ← hw_sum, hsingle, ← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    by_cases hn : n = N
    · subst hn
      rw [hdisj_pos.inter_eq, measure_empty, mul_zero, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, add_zero]
      have hvol : volume (I ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) ≤ 1 := by
        refine (measure_mono inter_subset_right).trans_eq ?_
        rw [Real.volume_Ioo]; norm_num
      exact (mul_le_mul_of_nonneg_left hvol zero_le).trans_eq (mul_one _)
  have hν_le : eq21Nu I + w N ≤ 1 := by
    rw [eq21Nu_apply measurableSet_Iic, ← hw_sum, hsingle, ← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    by_cases hn : n = N
    · subst hn
      rw [hdisj_neg.inter_eq, measure_empty, mul_zero, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, add_zero]
      have hvol : volume (I ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) ≤ 1 := by
        refine (measure_mono inter_subset_right).trans_eq ?_
        rw [Real.volume_Ioo]; norm_num
      exact (mul_le_mul_of_nonneg_left hvol zero_le).trans_eq (mul_one _)
  have hwN_pos : (0 : ℝ) < (w N).toReal := by
    dsimp [w]
    rw [ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hμ_real : eq21Mu.real S ≤ 1 - (w N).toReal := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hμ_le
    rw [ENNReal.toReal_add (measure_ne_top eq21Mu I) ENNReal.ofReal_ne_top,
      ENNReal.toReal_one] at h1
    change eq21Mu.real I + (w N).toReal ≤ 1 at h1
    have hmono : eq21Mu.real S ≤ eq21Mu.real I := measureReal_mono hSI
    linarith
  have hν_real : eq21Nu.real S ≤ 1 - (w N).toReal := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hν_le
    rw [ENNReal.toReal_add (measure_ne_top eq21Nu I) ENNReal.ofReal_ne_top,
      ENNReal.toReal_one] at h1
    change eq21Nu.real I + (w N).toReal ≤ 1 at h1
    have hmono : eq21Nu.real S ≤ eq21Nu.real I := measureReal_mono hSI
    linarith
  have habs : |eq21Mu.real S - eq21Nu.real S| ≤ 1 - (w N).toReal :=
    abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := eq21Nu) (s := S)],
      by linarith [measureReal_nonneg (μ := eq21Mu) (s := S)]⟩
  rw [eq21_tvDist]
  linarith

private lemma eq21Mu_restrict_Ioo_zero_one :
    eq21Mu.restrict (Set.Ioo 0 1) = ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Ioo 0 1) := by
  ext S hS
  rw [Measure.restrict_apply hS, eq21Mu_apply (hS.inter measurableSet_Ioo)]
  have h0 : ∀ n : ℕ, n ≠ 0 →
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        volume ((S ∩ Set.Ioo 0 1) ∩ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) = 0 := fun n hn ↦ by
    have hdisj : Disjoint (S ∩ Set.Ioo 0 1) (Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) := by
      have h0n := disjoint_pos_interval hn.symm
      simpa using h0n.mono_left inter_subset_right
    rw [hdisj.inter_eq, measure_empty, mul_zero]
  rw [tsum_eq_single 0 h0, smul_apply, smul_eq_mul, Measure.restrict_apply hS]
  norm_num

private lemma eq21Nu_restrict_Ioo_one_two :
    eq21Nu.restrict (Set.Ioo 1 2) = ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Ioo 1 2) := by
  ext S hS
  rw [Measure.restrict_apply hS, eq21Nu_apply (hS.inter measurableSet_Ioo)]
  have h0 : ∀ n : ℕ, n ≠ 0 →
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        volume ((S ∩ Set.Ioo 1 2) ∩ Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) = 0 :=
          fun n hn ↦ by
    have hdisj : Disjoint (S ∩ Set.Ioo 1 2) (Set.Ioo (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) := by
      have h0n := disjoint_neg_interval hn.symm
      simpa using h0n.mono_left inter_subset_right
    rw [hdisj.inter_eq, measure_empty, mul_zero]
  rw [tsum_eq_single 0 h0, smul_apply, smul_eq_mul, Measure.restrict_apply hS]
  norm_num

private lemma false_of_eq21_integral_sub_eq_two {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_icc : MemMeasurableIcc 1 f)
    (heq : ∫ x, f x ∂eq21Mu - ∫ x, f x ∂eq21Nu = 2) : False := by
  have hint_μ : Integrable f eq21Mu := hf_icc.memBoundedMeasurable.integrable eq21Mu
  have hint_ν : Integrable f eq21Nu := hf_icc.memBoundedMeasurable.integrable eq21Nu
  have hbounds : ∀ x, -1 ≤ f x ∧ f x ≤ 1 := fun x ↦ (memMeasurableIcc_def 1 f).mp hf_icc |>.2 x
  have hμ_le : ∫ x, f x ∂eq21Mu ≤ 1 :=
    (integral_mono hint_μ (integrable_const (1 : ℝ)) fun x ↦ (hbounds x).2).trans_eq (by simp)
  have hν_ge : -1 ≤ ∫ x, f x ∂eq21Nu :=
    (integral_mono (integrable_const (-1 : ℝ)) hint_ν fun x ↦ (hbounds x).1).trans_eq' (by simp)
  have hμ1 : ∫ x, f x ∂eq21Mu = 1 := by linarith
  have hν1 : ∫ x, f x ∂eq21Nu = -1 := by linarith
  have hae_μ : (fun x ↦ 1 - f x) =ᵐ[eq21Mu] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hbounds x).2)
      ((integrable_const 1).sub hint_μ), integral_sub (integrable_const 1) hint_μ,
      integral_const, probReal_univ, one_smul, hμ1, sub_self]
  have hae_ν : (fun x ↦ f x - (-1 : ℝ)) =ᵐ[eq21Nu] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hbounds x).1)
      (hint_ν.sub (integrable_const (-1 : ℝ))), integral_sub hint_ν (integrable_const (-1 : ℝ)),
      integral_const, probReal_univ, one_smul, hν1, sub_self]
  have hae_Ioo1 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f x = 1 := by
    have h1 := ae_restrict_of_ae (s := Set.Ioo (0 : ℝ) 1) hae_μ
    rw [eq21Mu_restrict_Ioo_zero_one, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h1
    have hne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [ae_iff]
    exact measure_mono_null (s := {x | ¬ f x = 1}) (t := {x | ¬ (1 - f x = 0)})
      (fun x hx hfx ↦ hx (sub_eq_zero.mp hfx).symm) (h1.resolve_left hne)
  have hae_Ioo2 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), f x = -1 := by
    have h1 := ae_restrict_of_ae (s := Set.Ioo (1 : ℝ) 2) hae_ν
    rw [eq21Nu_restrict_Ioo_one_two, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h1
    have hne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [ae_iff]
    exact measure_mono_null (s := {x | ¬ f x = -1}) (t := {x | ¬ (f x - (-1 : ℝ) = 0)})
      (fun x hx hfx ↦ hx (sub_eq_zero.mp hfx)) (h1.resolve_left hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (1 / 2 : ℝ) (by norm_num)
  let r : ℝ := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  have h1_pos : 0 < volume.restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (1 - r) 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo (by linarith [min_le_right δ (1 / 2)]) le_rfl),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have h2_pos : 0 < volume.restrict (Set.Ioo (1 : ℝ) 2) (Set.Ioo 1 (1 + r)) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl (by linarith [min_le_right δ (1 / 2)])),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have h1_diff :
      volume.restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (1 - r) 1 \ {x | ¬ f x = 1}) ≠ 0 := by
    rw [measure_sdiff_null (ae_iff.mp hae_Ioo1)]
    exact h1_pos.ne'
  have h2_diff :
      volume.restrict (Set.Ioo (1 : ℝ) 2) (Set.Ioo 1 (1 + r) \ {x | ¬ f x = -1}) ≠ 0 := by
    rw [measure_sdiff_null (ae_iff.mp hae_Ioo2)]
    exact h2_pos.ne'
  obtain ⟨x₁, hx₁_mem, hx₁_not⟩ := MeasureTheory.nonempty_of_measure_ne_zero h1_diff
  obtain ⟨x₂, hx₂_mem, hx₂_not⟩ := MeasureTheory.nonempty_of_measure_ne_zero h2_diff
  have hx₁_val : f x₁ = 1 := not_not.mp hx₁_not
  have hx₂_val : f x₂ = -1 := not_not.mp hx₂_not
  have hx₁_dist : dist x₁ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_mem.2), neg_sub]
    linarith [hx₁_mem.1, min_le_left δ (1 / 2)]
  have hx₂_dist : dist x₂ 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₂_mem.1)]
    linarith [hx₂_mem.2, min_le_left δ (1 / 2)]
  have hd1 : |f x₁ - f 1| < 1 / 2 := by simpa [Real.dist_eq] using hδ hx₁_dist
  have hd2 : |f x₂ - f 1| < 1 / 2 := by simpa [Real.dist_eq] using hδ hx₂_dist
  rw [hx₁_val] at hd1
  rw [hx₂_val] at hd2
  have htri : |(1 : ℝ) - (-1)| ≤ |1 - f 1| + |(-1) - f 1| := by
    rw [show (1 : ℝ) - (-1) = (1 - f 1) - ((-1) - f 1) by ring]
    exact abs_sub _ _
  norm_num at htri
  linarith

/-- No continuous function in `MemMeasurableIcc 1` attains `tvIntegralSup 1 eq21Mu eq21Nu = 2`. -/
theorem eq21_not_attained_continuous :
    ∀ f : ℝ → ℝ, Continuous f → MemMeasurableIcc 1 f →
      |∫ x, f x ∂eq21Mu - ∫ x, f x ∂eq21Nu| < tvIntegralSup 1 eq21Mu eq21Nu := by
  intro f hf_cont hf_icc
  rw [eq21_tvIntegralSup_one]
  by_contra hnot
  push Not at hnot
  have hle : |∫ x, f x ∂eq21Mu - ∫ x, f x ∂eq21Nu| ≤ 2 := by
    calc |∫ x, f x ∂eq21Mu - ∫ x, f x ∂eq21Nu|
        ≤ tvIntegralSup 1 eq21Mu eq21Nu := by
          rw [tvIntegralSup_def]
          exact le_csSup ⟨2, by
            rintro _ ⟨g, hg, rfl⟩
            have h1 := (memMeasurableIcc_iff_abs_le.mp hg).2
            have hb : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] → |∫ x, g x ∂ρ| ≤ 1 := fun ρ _ ↦ by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm g).trans ((integral_mono
                (hg.memBoundedMeasurable.integrable ρ).norm (integrable_const 1) fun x ↦ by
                  simpa [Real.norm_eq_abs] using h1 x).trans_eq ?_)
              simp
            calc |∫ x, g x ∂eq21Mu - ∫ x, g x ∂eq21Nu|
                ≤ |∫ x, g x ∂eq21Mu| + |∫ x, g x ∂eq21Nu| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hb eq21Mu) (hb eq21Nu)
              _ = 2 := by norm_num⟩ ⟨f, hf_icc, rfl⟩
      _ = 2 := eq21_tvIntegralSup_one
  have heq_abs : |∫ x, f x ∂eq21Mu - ∫ x, f x ∂eq21Nu| = 2 := le_antisymm hle hnot
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp heq_abs with hpos | hneg
  · exact false_of_eq21_integral_sub_eq_two hf_cont hf_icc hpos
  · refine false_of_eq21_integral_sub_eq_two hf_cont.neg
      ((memMeasurableIcc_iff_abs_le.mpr ⟨hf_cont.neg.measurable, fun x ↦ by
        simpa using (memMeasurableIcc_iff_abs_le.mp hf_icc).2 x⟩)) ?_
    simp only [Pi.neg_apply, integral_neg]
    linarith

end UnboundedAttainabilityExample

end Papers.arxiv_2102_05840
