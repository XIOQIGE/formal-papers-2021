module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_05342.TauOneUniqueness
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Stationary Marginals and Mean Position `μ(d)` for `τ = 1`

This module formalizes the exact stationary physical-state marginals, the `d = 2` special case
(line 204), the closed-form expected position `μ(d)` across all four regimes `d < -1`, `d = -1`,
`d = 0`, and `d > 0` (Eq. (6), lines 208–216), and the reflection
sign-reversal and strict monotonicity theorems (lines 25, 150, 160, and 228–233) of Kamil
Łopuszański and Jacek Miękisz, *Random walks with asymmetric time delays*, `arXiv:2104.05342`
(`v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stationaryStateMarginal_apply_of_pos`: exact stationary physical-state probabilities `π({x})`
  for `d > 0` and `τ = 1`.
* `stationaryMarginal_d2_values`, `expectedPosition_tau1_d2`, `expectedPosition_tau1_d2_approx`:
  exact stationary distribution on `S' = {-3, ..., 4}` for `d = 2, τ = 1`, exact mean
  `μ(2) = -3 / 46`, and two-decimal agreement `|μ(2) - (-0.07)| < 0.005` (line 204).
* `expectedPosition_tau1_of_pos`, `expectedPosition_tau1_zero`, `expectedPosition_tau1_neg_one`,
  `expectedPosition_tau1_of_lt_neg_one`: exact closed-form analytical formula for the expected
  position `μ(d)` at `τ = 1` across all four regimes `d > 0`, `d = 0`, `d = -1`, and `d < -1`
  (Eq. (6)).
* `expectedPosition_tau1_neg_sub_one`, `expectedPosition_tau1_neg_of_pos`,
  `expectedPosition_tau1_pos_of_lt_neg_one`, `expectedPosition_tau1_strictAnti_pos`,
  `expectedPosition_tau1_strictAnti_neg`: reflection sign reversal and strict monotonicity.

## Source correspondence

* Stationary distribution `π` on `S'` and expected value `μ = -0.07` for `d = 2, τ = 1`
  (line 204) ↦ `stationaryMarginal_d2_values`, `expectedPosition_tau1_d2`,
  `expectedPosition_tau1_d2_approx`.
* Analytical formula `μ(d)` for `τ = 1` (Eq. (6), lines 208–216) ↦
  `expectedPosition_tau1_of_lt_neg_one`, `expectedPosition_tau1_neg_one`,
  `expectedPosition_tau1_zero`, `expectedPosition_tau1_of_pos`.
* Sign reversal under shifting fitness functions and monotonicity in `d` (lines 25, 150, 160,
  228–233) ↦ `expectedPosition_tau1_neg_sub_one`, `expectedPosition_tau1_neg_of_pos`,
  `expectedPosition_tau1_pos_of_lt_neg_one`, `expectedPosition_tau1_strictAnti_pos`,
  `expectedPosition_tau1_strictAnti_neg`.

## Formalization Notes

1. Line 204 reports `μ = -0.07` for `d = 2` and `τ = 1`; the exact stationary expectation is
   `μ(2) = -3 / 46 ≈ -0.06522`, which rounds to `-0.07` to two decimal places.
2. In Eq. (6) (`\label{eq:mu-of-d-tau1}`, lines 212–213), the boundary values at `d = -1` and
   `d = 0` are printed as `-1 / 16` and `1 / 13`. Exact summation of the stationary Markov chain
   gives `μ(-1) = -1 / 14` (`expectedPosition_tau1_neg_one`) and `μ(0) = 1 / 14`
   (`expectedPosition_tau1_zero`), preserving spatial reflection symmetry `μ(-1) = -μ(0)` and
   matching the Monte Carlo simulation points plotted in Fig. 7.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_05342

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Exact Physical-State Marginal and Expected Position `μ(d)` (Eq. 6 and Line 204) -/

/-- Exact stationary physical-state marginal `π({x})` for `0 < d` and `τ = 1`. -/
theorem stationaryStateMarginal_apply_of_pos {d : ℤ} (hd : 0 < d) (x : ℤ) :
    (stateMarginal (stationaryHistoryMeasure d)).real {x} =
      if x = -(d + 1) then 4 / (16 * (d : ℝ) + 14)
      else if -d ≤ x ∧ x ≤ d - 1 then 8 / (16 * (d : ℝ) + 14)
      else if x = d then 6 / (16 * (d : ℝ) + 14)
      else if x = d + 1 then 3 / (16 * (d : ℝ) + 14)
      else if x = d + 2 then 1 / (16 * (d : ℝ) + 14)
      else 0 := by
  have hadd := stateMarginal_tau1_eq_add (stationaryHistoryMeasure_invariant d) x
  have hreal : (stateMarginal (stationaryHistoryMeasure d)).real {x} =
      (stationaryHistoryWeight d (histRight x) : ℝ) +
        (stationaryHistoryWeight d (histLeft x) : ℝ) := by
    simp only [Measure.real, hadd, stationaryHistoryMeasure_apply_singleton]
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  rw [hreal, stationaryHistoryWeight_histRight_of_pos hd,
    stationaryHistoryWeight_histLeft_of_pos hd]
  split_ifs <;> first | omega | ring

/-- Exact stationary physical-state distribution `π` on `S' = {-3, ..., 4}` for `d = 2` and `τ = 1`
(line 204): mass `4 / 46` at `-3`, `8 / 46` at `-2, -1, 0, 1`, `6 / 46` at `2`, `3 / 46` at `3`,
and `1 / 46` at `4`. -/
theorem stationaryMarginal_d2_values :
    (stateMarginal (stationaryHistoryMeasure 2)).real {-3} = 4 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {-2} = 8 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {-1} = 8 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {0} = 8 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {1} = 8 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {2} = 6 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {3} = 3 / 46 ∧
      (stateMarginal (stationaryHistoryMeasure 2)).real {4} = 1 / 46 := by
  simp only [stationaryStateMarginal_apply_of_pos (by norm_num : (0 : ℤ) < 2)]
  norm_num

private theorem integrable_id_stationaryMarginal_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    Integrable (fun x : ℤ => (x : ℝ)) (stateMarginal (stationaryHistoryMeasure d)) := by
  have hprob : IsProbabilityMeasure (stationaryHistoryMeasure d) :=
    stationaryHistoryMeasure_isProbability d
  have : IsFiniteMeasure (stateMarginal (stationaryHistoryMeasure d)) := by
    rw [stateMarginal_def]; infer_instance
  have hsupp : ∀ x ∉ Finset.Icc (-(d + 1)) (d + 2),
      (stateMarginal (stationaryHistoryMeasure d)).real {x} * ‖(x : ℝ)‖ = 0 := by
    intro x hx
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
    by_cases hd0 : d = 0
    · subst hd0
      have hadd := stateMarginal_tau1_eq_add (stationaryHistoryMeasure_invariant 0) x
      have hreal : (stateMarginal (stationaryHistoryMeasure 0)).real {x} =
          (stationaryHistoryWeight 0 (histRight x) : ℝ) +
            (stationaryHistoryWeight 0 (histLeft x) : ℝ) := by
        simp only [Measure.real, hadd, stationaryHistoryMeasure_apply_singleton]
        rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
          ENNReal.coe_toReal, ENNReal.coe_toReal]
      rw [hreal, stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
      split_ifs <;> first | omega | simp
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      rw [stationaryStateMarginal_apply_of_pos hdpos]
      split_ifs <;> first | omega | simp
  rw [← Measure.sum_smul_dirac (stateMarginal (stationaryHistoryMeasure d))]
  refine MeasureTheory.integrable_sum_dirac (fun x => measure_ne_top _ {x}) ?_
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(d + 1)) (d + 2)) fun x hx => ?_
  exact hsupp x hx

private theorem integrable_id_stationaryMarginal (d : ℤ) :
    Integrable (fun x : ℤ => (x : ℝ)) (stateMarginal (stationaryHistoryMeasure d)) := by
  by_cases hd : 0 ≤ d
  · exact integrable_id_stationaryMarginal_of_nonneg hd
  · have hdpos : 0 ≤ -d - 1 := by omega
    have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hdpos
    have hrel : -(-d - 1) - 1 = d := by ring
    rw [hrel] at hmap
    have hmarg : stateMarginal (stationaryHistoryMeasure d) =
        (stateMarginal (stationaryHistoryMeasure (-d - 1))).map Neg.neg := by
      rw [← hmap]
      simp only [stateMarginal_def]
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext h
      simp [negHistory_apply]
    rw [hmarg, integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable)
      Measurable.of_discrete.aemeasurable]
    simpa [Function.comp_def] using (integrable_id_stationaryMarginal_of_nonneg hdpos).neg

/-- Exact analytical formula for the expected walker position `μ(d)` at `τ = 1` for `d > 0`
(Eq. (6), fourth branch): `μ(d) = (1 - 2d) / (16d + 14)`. -/
theorem expectedPosition_tau1_of_pos {d : ℤ} (hd : 0 < d) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure d)) =
      (1 - 2 * (d : ℝ)) / (16 * (d : ℝ) + 14) := by
  rw [expectedPosition_def]
  rw [MeasureTheory.integral_countable (integrable_id_stationaryMarginal d)]
  have hsupp : ∀ x ∉ Finset.Icc (-(d + 1)) (d + 2),
      (stateMarginal (stationaryHistoryMeasure d)).real {x} • (x : ℝ) = 0 := by
    intro x hx
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [smul_eq_mul, stationaryStateMarginal_apply_of_pos hd]
    split_ifs <;> first | omega | simp
  rw [tsum_eq_sum hsupp]
  simp only [smul_eq_mul]
  have hsplit : Finset.Icc (-(d + 1)) (d + 2) =
      insert (-(d + 1)) (insert d (insert (d + 1) (insert (d + 2)
        (Finset.Icc (-d) (d - 1))))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hm1 : (stateMarginal (stationaryHistoryMeasure d)).real {-(d + 1)} * ((-(d + 1) : ℤ) : ℝ) =
      (4 / (16 * (d : ℝ) + 14)) * (-(d : ℝ) - 1) := by
    rw [stationaryStateMarginal_apply_of_pos hd]; split_ifs <;> first | omega | (push_cast; ring)
  have h0 : (stateMarginal (stationaryHistoryMeasure d)).real {d} * (d : ℝ) =
      (6 / (16 * (d : ℝ) + 14)) * (d : ℝ) := by
    rw [stationaryStateMarginal_apply_of_pos hd]; split_ifs <;> first | omega | ring
  have h1 : (stateMarginal (stationaryHistoryMeasure d)).real {d + 1} * (((d + 1 : ℤ)) : ℝ) =
      (3 / (16 * (d : ℝ) + 14)) * ((d : ℝ) + 1) := by
    rw [stationaryStateMarginal_apply_of_pos hd]; split_ifs <;> first | omega | (push_cast; ring)
  have h2 : (stateMarginal (stationaryHistoryMeasure d)).real {d + 2} * (((d + 2 : ℤ)) : ℝ) =
      (1 / (16 * (d : ℝ) + 14)) * ((d : ℝ) + 2) := by
    rw [stationaryStateMarginal_apply_of_pos hd]; split_ifs <;> first | omega | (push_cast; ring)
  have hmid : ∑ x ∈ Finset.Icc (-d) (d - 1),
      (stateMarginal (stationaryHistoryMeasure d)).real {x} * (x : ℝ) =
        (8 / (16 * (d : ℝ) + 14)) * (-(d : ℝ)) := by
    have hpair : ∀ x ∈ Finset.Icc (-d) (d - 1),
        (stateMarginal (stationaryHistoryMeasure d)).real {x} * (x : ℝ) =
          (8 / (16 * (d : ℝ) + 14)) * (x : ℝ) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [stationaryStateMarginal_apply_of_pos hd]; split_ifs <;> first | omega | rfl
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    congr 1
    have hsplit_neg : Finset.Icc (-d) (d - 1) = insert (-d) (Finset.Icc (-(d - 1)) (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_neg, Finset.sum_insert (by simp)]
    have hsym : ∑ x ∈ Finset.Icc (-(d - 1)) (d - 1), (x : ℝ) = 0 := by
      have hinv_sum : ∑ x ∈ Finset.Icc (-(d - 1)) (d - 1), ((-x : ℤ) : ℝ) =
          ∑ x ∈ Finset.Icc (-(d - 1)) (d - 1), (x : ℝ) := by
        refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro a _ b _ h; exact neg_injective h
        · intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg y⟩
        · intro x _; rfl
      have hneg_sum : ∑ x ∈ Finset.Icc (-(d - 1)) (d - 1), ((-x : ℤ) : ℝ) =
          -∑ x ∈ Finset.Icc (-(d - 1)) (d - 1), (x : ℝ) := by
        simp [Finset.sum_neg_distrib]
      linarith
    rw [hsym]
    push_cast
    ring
  rw [hm1, h0, h1, h2, hmid]
  have hdR : (16 * (d : ℝ) + 14) ≠ 0 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  field_simp [hdR]
  ring

/-- Exact expected position `μ(2) = -3 / 46` for `d = 2` and `τ = 1` (line 204). -/
theorem expectedPosition_tau1_d2 :
    expectedPosition (stateMarginal (stationaryHistoryMeasure 2)) = -3 / 46 := by
  rw [expectedPosition_tau1_of_pos (by norm_num : (0 : ℤ) < 2)]
  norm_num

/-- Two-decimal-place agreement `|μ(2) - (-0.07)| < 0.005` matching `μ = -0.07` in line 204. -/
theorem expectedPosition_tau1_d2_approx :
    |expectedPosition (stateMarginal (stationaryHistoryMeasure 2)) - (-0.07)| < 0.005 := by
  rw [expectedPosition_tau1_d2]
  norm_num

/-- Exact expected position `μ(0) = 1 / 14` at `d = 0` and `τ = 1` (distinct from the printed
`1 / 13` in Eq. (6), line 213). -/
theorem expectedPosition_tau1_zero :
    expectedPosition (stateMarginal (stationaryHistoryMeasure 0)) = 1 / 14 ∧
      expectedPosition (stateMarginal (stationaryHistoryMeasure 0)) ≠ 1 / 13 := by
  have hval : expectedPosition (stateMarginal (stationaryHistoryMeasure 0)) = 1 / 14 := by
    rw [expectedPosition_def]
    rw [MeasureTheory.integral_countable (integrable_id_stationaryMarginal 0)]
    have hsupp : ∀ x ∉ Finset.Icc (-1) 2,
        (stateMarginal (stationaryHistoryMeasure 0)).real {x} • (x : ℝ) = 0 := by
      intro x hx
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
      have hadd := stateMarginal_tau1_eq_add (stationaryHistoryMeasure_invariant 0) x
      have hreal : (stateMarginal (stationaryHistoryMeasure 0)).real {x} =
          (stationaryHistoryWeight 0 (histRight x) : ℝ) +
            (stationaryHistoryWeight 0 (histLeft x) : ℝ) := by
        simp only [Measure.real, hadd, stationaryHistoryMeasure_apply_singleton]
        rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
          ENNReal.coe_toReal, ENNReal.coe_toReal]
      rw [smul_eq_mul, hreal, stationaryHistoryWeight_histRight_zero,
        stationaryHistoryWeight_histLeft_zero]
      split_ifs <;> first | omega | simp
    rw [tsum_eq_sum hsupp]
    have hvals : ∀ x : ℤ,
        (stateMarginal (stationaryHistoryMeasure 0)).real {x} =
          (stationaryHistoryWeight 0 (histRight x) : ℝ) +
            (stationaryHistoryWeight 0 (histLeft x) : ℝ) := by
      intro x
      have hadd := stateMarginal_tau1_eq_add (stationaryHistoryMeasure_invariant 0) x
      simp only [Measure.real, hadd, stationaryHistoryMeasure_apply_singleton]
      rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
        ENNReal.coe_toReal, ENNReal.coe_toReal]
    have hIcc : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [smul_eq_mul, hvals, stationaryHistoryWeight_histRight_zero,
      stationaryHistoryWeight_histLeft_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Reflection symmetry `μ(-d - 1) = -μ(d)` for every `d : ℤ` at `τ = 1`. -/
theorem expectedPosition_tau1_neg_sub_one (d : ℤ) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure (-d - 1))) =
      -expectedPosition (stateMarginal (stationaryHistoryMeasure d)) := by
  by_cases hd : 0 ≤ d
  · have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hd
    rw [← hmap]
    exact expectedPosition_stateMarginal_map_negHistory (stationaryHistoryMeasure d)
  · have hdpos : 0 ≤ -d - 1 := by omega
    have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hdpos
    have hrel : -(-d - 1) - 1 = d := by ring
    rw [hrel] at hmap
    conv_rhs => rw [← hmap]
    rw [expectedPosition_stateMarginal_map_negHistory (stationaryHistoryMeasure (-d - 1)),
      neg_neg]

/-- Exact expected position `μ(-1) = -1 / 14` at `d = -1` and `τ = 1` (distinct from the printed
`-1 / 16` in Eq. (6), line 212). -/
theorem expectedPosition_tau1_neg_one :
    expectedPosition (stateMarginal (stationaryHistoryMeasure (-1))) = -1 / 14 ∧
      expectedPosition (stateMarginal (stationaryHistoryMeasure (-1))) ≠ -1 / 16 := by
  have hval : expectedPosition (stateMarginal (stationaryHistoryMeasure (-1))) = -1 / 14 := by
    have h := expectedPosition_tau1_neg_sub_one 0
    norm_num at h
    rw [h, expectedPosition_tau1_zero.1]
    ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Exact analytical formula for the expected walker position `μ(d)` at `τ = 1` for `d < -1`
(Eq. (6), first branch): `μ(d) = (2d + 3) / (16d + 2)`. -/
theorem expectedPosition_tau1_of_lt_neg_one {d : ℤ} (hd : d < -1) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure d)) =
      (2 * (d : ℝ) + 3) / (16 * (d : ℝ) + 2) := by
  have hdpos : 0 < -d - 1 := by omega
  have h := expectedPosition_tau1_neg_sub_one (-d - 1)
  have hrel : -(-d - 1) - 1 = d := by ring
  rw [hrel, expectedPosition_tau1_of_pos hdpos] at h
  rw [h]
  push_cast
  have hden : (16 * (-(d : ℝ) - 1) + 14) = -(16 * (d : ℝ) + 2) := by ring
  rw [div_eq_mul_inv, div_eq_mul_inv, hden, inv_neg]
  ring

/-! ### Qualitative Properties: Sign Reversal and Monotonicity (Lines 25, 150, 160, 228–233) -/

/-- For every `d > 0`, the stationary expected position `μ(d)` at `τ = 1` is strictly negative. -/
theorem expectedPosition_tau1_neg_of_pos {d : ℤ} (hd : 0 < d) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure d)) < 0 := by
  rw [expectedPosition_tau1_of_pos hd]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For every `d < -1`, the stationary expected position `μ(d)` at `τ = 1` is strictly positive. -/
theorem expectedPosition_tau1_pos_of_lt_neg_one {d : ℤ} (hd : d < -1) :
    0 < expectedPosition (stateMarginal (stationaryHistoryMeasure d)) := by
  rw [expectedPosition_tau1_of_lt_neg_one hd]
  have hdR : (d : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (by omega : d ≤ -2)
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- On `d > 0`, `μ(d)` at `τ = 1` is strictly decreasing in `d` (line 150 and line 230). -/
theorem expectedPosition_tau1_strictAnti_pos {d₁ d₂ : ℤ} (hd₁ : 0 < d₁) (hlt : d₁ < d₂) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure d₂)) <
      expectedPosition (stateMarginal (stationaryHistoryMeasure d₁)) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hlt
  rw [expectedPosition_tau1_of_pos hd₁, expectedPosition_tau1_of_pos hd₂]
  have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have h2 : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
  have hden1 : (0 : ℝ) < 16 * (d₁ : ℝ) + 14 := by linarith
  have hden2 : (0 : ℝ) < 16 * (d₂ : ℝ) + 14 := by linarith
  rw [div_lt_div_iff₀ hden2 hden1]
  nlinarith

/-- On `d < -1`, `μ(d)` at `τ = 1` is strictly decreasing in `d` (equivalently, strictly
increasing in `|d|`, line 230). -/
theorem expectedPosition_tau1_strictAnti_neg {d₁ d₂ : ℤ} (hlt : d₁ < d₂) (hd₂ : d₂ < -1) :
    expectedPosition (stateMarginal (stationaryHistoryMeasure d₂)) <
      expectedPosition (stateMarginal (stationaryHistoryMeasure d₁)) := by
  have hd₁ : d₁ < -1 := lt_trans hlt hd₂
  rw [expectedPosition_tau1_of_lt_neg_one hd₁, expectedPosition_tau1_of_lt_neg_one hd₂]
  have h2 : (d₂ : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (by omega : d₂ ≤ -2)
  have h1 : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
  have hden1 : 16 * (d₁ : ℝ) + 2 < 0 := by linarith
  have hden2 : 16 * (d₂ : ℝ) + 2 < 0 := by linarith
  rw [← neg_div_neg_eq (2 * (d₂ : ℝ) + 3), ← neg_div_neg_eq (2 * (d₁ : ℝ) + 3),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Papers.arxiv_2104_05342
