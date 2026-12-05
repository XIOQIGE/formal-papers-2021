module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.UniformOneDim

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Dimensional Consensus Probability for `n = 4` Uniform Initial Opinions

Formalizes the three-branch exact evaluation of the consensus probability `P(C)` for `n = 4`
i.i.d. `Uniform([0, 1])` agents from Corollary `pCo2` of Hsin-Lun Li, "Probability of Consensus
of Hegselmann-Krause Dynamics" (`arXiv:2103.02756`), on both `ℝ` (`uniformMeasure 0 1`) and
`EuclideanSpace ℝ (Fin 1)` (`uniformBoxMeasure 1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02756.chainVol_three_of_le_one_sub_three_mul`,
  `chainVol_three_of_mid_left`, `chainVol_three_of_mid_right`,
  `chainVol_three_of_one_sub_le`: piecewise polynomial formulas for `chainVol 3 ε x`.
- `Papers.arxiv_2103_02756.probReal_consensus_uniform_fin_four_lt_third`,
  `probReal_consensus_uniform_fin_four_third_to_half`,
  `probReal_consensus_uniform_fin_four_ge_half`,
  `probReal_consensus_uniform_fin_four`: Corollary `pCo2` (`n = 4`, `uniformMeasure 0 1`).
- `Papers.arxiv_2103_02756.probReal_consensus_uniformBox_fin_four_lt_third`,
  `probReal_consensus_uniformBox_fin_four_third_to_half`,
  `probReal_consensus_uniformBox_fin_four_ge_half`,
  `probReal_consensus_uniformBox_fin_four`: Corollary `pCo2` (`n = 4`, `uniformBoxMeasure 1`).

## Source correspondence

- `main.tex`, Section 2 (`pCo2`, `n = 4`, L110–116) and
  Section 4 (L450–541).

## Formalization notes

None in `pCo2` (`n = 4`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter

namespace Papers.arxiv_2103_02756

section ChainVolThree

private theorem intervalIntegral_sub_left_pow (a b c : ℝ) (k : ℕ) :
    ∫ t in a..b, (c - t) ^ k = ((c - a) ^ (k + 1) - (c - b) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ k) c, integral_pow]

private theorem intervalIntegral_sub_left_linear (a b c : ℝ) :
    ∫ t in a..b, (c - t) = ((c - a) ^ 2 - (c - b) ^ 2) / 2 := by
  have h := intervalIntegral_sub_left_pow a b c 1
  simp only [pow_one] at h; rw [h]; norm_num

/-- Formula for `chainVol 3` on `[0, 1 - 3 * ε]`. -/
theorem chainVol_three_of_le_one_sub_three_mul {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - 3 * ε) : chainVol 3 ε x = ε ^ 3 := by
  rw [chainVol_succ 2 hε hx0 (by linarith), min_eq_left (by linarith),
    intervalIntegral.integral_congr (g := fun _ ↦ ε ^ 2) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact chainVol_two_of_le_one_sub_two_mul hε (hx0.trans ht.1) (by linarith [ht.2]),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Formula for `chainVol 3` on `[max 0 (1 - 3 * ε), 1 - 2 * ε]`. -/
theorem chainVol_three_of_mid_left {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x)
    (hx1 : 1 - 3 * ε ≤ x) (hx2 : x ≤ 1 - 2 * ε) :
    chainVol 3 ε x =
      5 * ε ^ 3 / 6 + ε ^ 2 * (1 - 2 * ε - x) / 2 - ε * (1 - 2 * ε - x) ^ 2 / 2 +
        (1 - 2 * ε - x) ^ 3 / 6 := by
  have hI1 : ∫ t in x..(1 - 2 * ε), chainVol 2 ε t = ε ^ 2 * (1 - 2 * ε - x) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε ^ 2) fun t ht ↦ by
        rw [Set.uIcc_of_le hx2] at ht
        exact chainVol_two_of_le_one_sub_two_mul hε (hx0.trans ht.1) ht.2,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ t in (1 - 2 * ε)..(x + ε), chainVol 2 ε t =
      ε * (ε ^ 2 - (1 - 2 * ε - x) ^ 2) / 2 + ε ^ 2 * (x + 3 * ε - 1) / 2 -
        (ε ^ 3 - (1 - 2 * ε - x) ^ 3) / 6 := by
    rw [intervalIntegral.integral_congr
        (g := fun t ↦ ε * (1 - ε - t) + (ε ^ 2 - (1 - ε - t) ^ 2) / 2) fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact chainVol_two_of_mid hε ((hx0.trans hx2).trans ht.1) ht.1 (by linarith [ht.2]),
      intervalIntegral_chainVol_two_mid]
    ring_nf
  rw [chainVol_succ 2 hε hx0 (by linarith), min_eq_left (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chainVol 2 ε hx0 hx2)
      (intervalIntegrable_chainVol 2 ε (by linarith) (by linarith)), hI1, hI2]
  ring

/-- Formula for `chainVol 3` on `[max 0 (1 - 2 * ε), 1 - ε]`. -/
theorem chainVol_three_of_mid_right {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x)
    (hx1 : 1 - 2 * ε ≤ x) (hx2 : x ≤ 1 - ε) :
    chainVol 3 ε x =
      ε ^ 3 / 6 + ε ^ 2 * (1 - ε - x) / 2 + ε * (1 - ε - x) ^ 2 / 2 -
        (1 - ε - x) ^ 3 / 3 := by
  have hε1 : ε ≤ 1 := by linarith
  have hI1 : ∫ t in x..(1 - ε), chainVol 2 ε t =
      ε * (1 - ε - x) ^ 2 / 2 + ε ^ 2 * (1 - ε - x) / 2 - (1 - ε - x) ^ 3 / 6 := by
    rw [intervalIntegral.integral_congr
        (g := fun t ↦ ε * (1 - ε - t) + (ε ^ 2 - (1 - ε - t) ^ 2) / 2) fun t ht ↦ by
          rw [Set.uIcc_of_le hx2] at ht
          exact chainVol_two_of_mid hε (hx0.trans ht.1) (hx1.trans ht.1) ht.2,
      intervalIntegral_chainVol_two_mid]
    ring
  have hI2 : ∫ t in (1 - ε)..(x + ε), chainVol 2 ε t =
      (ε ^ 3 - (1 - ε - x) ^ 3) / 6 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (1 - t) ^ 2 / 2) fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact chainVol_two_of_one_sub_le hε ht.1 (by linarith [ht.2]) hε1,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    ring_nf
  rw [chainVol_succ 2 hε hx0 (by linarith), min_eq_left (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chainVol 2 ε hx0 hx2)
      (intervalIntegrable_chainVol 2 ε (by linarith) (by linarith)), hI1, hI2]
  ring

/-- Formula for `chainVol 3` on `[1 - ε, 1]`. -/
theorem chainVol_three_of_one_sub_le {ε x : ℝ} (hε : 0 ≤ ε) (hx1 : 1 - ε ≤ x)
    (hx2 : x ≤ 1) (hε1 : ε ≤ 1) : chainVol 3 ε x = (1 - x) ^ 3 / 6 := by
  have hx0 : 0 ≤ x := by linarith
  rw [chainVol_succ 2 hε hx0 hx2, min_eq_right (by linarith),
    intervalIntegral.integral_congr (g := fun t ↦ (1 - t) ^ 2 / 2) fun t ht ↦ by
      rw [Set.uIcc_of_le hx2] at ht
      exact chainVol_two_of_one_sub_le hε (hx1.trans ht.1) ht.2 hε1,
    intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
  norm_num; ring

private theorem intervalIntegral_chainVol_three_mid_left (a b ε : ℝ) :
    ∫ x in a..b,
        (5 * ε ^ 3 / 6 + ε ^ 2 * (1 - 2 * ε - x) / 2 - ε * (1 - 2 * ε - x) ^ 2 / 2 +
          (1 - 2 * ε - x) ^ 3 / 6) =
      5 * ε ^ 3 * (b - a) / 6 + ε ^ 2 * ((1 - 2 * ε - a) ^ 2 - (1 - 2 * ε - b) ^ 2) / 4 -
        ε * ((1 - 2 * ε - a) ^ 3 - (1 - 2 * ε - b) ^ 3) / 6 +
        ((1 - 2 * ε - a) ^ 4 - (1 - 2 * ε - b) ^ 4) / 24 := by
  have h0 : ∫ _ in a..b, (5 * ε ^ 3 / 6 : ℝ) = 5 * ε ^ 3 * (b - a) / 6 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h1 : ∫ x in a..b, ε ^ 2 * (1 - 2 * ε - x) / 2 =
      ε ^ 2 * ((1 - 2 * ε - a) ^ 2 - (1 - 2 * ε - b) ^ 2) / 4 := by
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral_sub_left_linear]
    ring
  have h2 : ∫ x in a..b, ε * (1 - 2 * ε - x) ^ 2 / 2 =
      ε * ((1 - 2 * ε - a) ^ 3 - (1 - 2 * ε - b) ^ 3) / 6 := by
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral_sub_left_pow]
    push_cast; ring
  have h3 : ∫ x in a..b, (1 - 2 * ε - x) ^ 3 / 6 =
      ((1 - 2 * ε - a) ^ 4 - (1 - 2 * ε - b) ^ 4) / 24 := by
    rw [intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    push_cast; ring
  have hc0 : IntervalIntegrable (fun _ ↦ (5 * ε ^ 3 / 6 : ℝ)) volume a b :=
    intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun x ↦ ε ^ 2 * (1 - 2 * ε - x) / 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hc2 : IntervalIntegrable (fun x ↦ ε * (1 - 2 * ε - x) ^ 2 / 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hc3 : IntervalIntegrable (fun x ↦ (1 - 2 * ε - x) ^ 3 / 6) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((hc0.add hc1).sub hc2) hc3,
    intervalIntegral.integral_sub (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1, h0, h1, h2, h3]

private theorem intervalIntegral_chainVol_three_mid_right (a b ε : ℝ) :
    ∫ x in a..b,
        (ε ^ 3 / 6 + ε ^ 2 * (1 - ε - x) / 2 + ε * (1 - ε - x) ^ 2 / 2 -
          (1 - ε - x) ^ 3 / 3) =
      ε ^ 3 * (b - a) / 6 + ε ^ 2 * ((1 - ε - a) ^ 2 - (1 - ε - b) ^ 2) / 4 +
        ε * ((1 - ε - a) ^ 3 - (1 - ε - b) ^ 3) / 6 -
        ((1 - ε - a) ^ 4 - (1 - ε - b) ^ 4) / 12 := by
  have h0 : ∫ _ in a..b, (ε ^ 3 / 6 : ℝ) = ε ^ 3 * (b - a) / 6 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h1 : ∫ x in a..b, ε ^ 2 * (1 - ε - x) / 2 =
      ε ^ 2 * ((1 - ε - a) ^ 2 - (1 - ε - b) ^ 2) / 4 := by
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral_sub_left_linear]
    ring
  have h2 : ∫ x in a..b, ε * (1 - ε - x) ^ 2 / 2 =
      ε * ((1 - ε - a) ^ 3 - (1 - ε - b) ^ 3) / 6 := by
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral_sub_left_pow]
    push_cast; ring
  have h3 : ∫ x in a..b, (1 - ε - x) ^ 3 / 3 =
      ((1 - ε - a) ^ 4 - (1 - ε - b) ^ 4) / 12 := by
    rw [intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    push_cast; ring
  have hc0 : IntervalIntegrable (fun _ ↦ (ε ^ 3 / 6 : ℝ)) volume a b :=
    intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun x ↦ ε ^ 2 * (1 - ε - x) / 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hc2 : IntervalIntegrable (fun x ↦ ε * (1 - ε - x) ^ 2 / 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hc3 : IntervalIntegrable (fun x ↦ (1 - ε - x) ^ 3 / 3) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_sub ((hc0.add hc1).add hc2) hc3,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1, h0, h1, h2, h3]

end ChainVolThree

section FinFourUniformReal

/-- Corollary `pCo2` (`n = 4`, `0 < ε < 1 / 3`, `uniformMeasure 0 1`):
`P(C) = 24 * ε ^ 3 * (1 - 3 * ε) + 36 * ε ^ 4`. -/
theorem probReal_consensus_uniform_fin_four_lt_third {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε0 : 0 < ε) (hε13 : ε < 1 / 3) {X₀ : Fin 4 → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) = 24 * ε ^ 3 * (1 - 3 * ε) + 36 * ε ^ 4 := by
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have h01 : 0 ≤ 1 - 3 * ε := by linarith
  have h12 : 1 - 3 * ε ≤ 1 - 2 * ε := by linarith
  have h23 : 1 - 2 * ε ≤ 1 - ε := by linarith
  have h34 : 1 - ε ≤ 1 := by linarith
  have hA := intervalIntegrable_chainVol 3 ε le_rfl h01
  have hB := intervalIntegrable_chainVol 3 ε h01 h12
  have hC := intervalIntegrable_chainVol 3 ε (h01.trans h12) h23
  have hD := intervalIntegrable_chainVol 3 ε ((h01.trans h12).trans h23) h34
  have hI1 : ∫ x in (0 : ℝ)..(1 - 3 * ε), chainVol 3 ε x = ε ^ 3 * (1 - 3 * ε) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε ^ 3) fun x hx ↦ by
        rw [Set.uIcc_of_le h01] at hx
        exact chainVol_three_of_le_one_sub_three_mul hε0.le hx.1 hx.2,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ x in (1 - 3 * ε)..(1 - 2 * ε), chainVol 3 ε x = 23 * ε ^ 4 / 24 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ 5 * ε ^ 3 / 6 + ε ^ 2 * (1 - 2 * ε - x) / 2 -
          ε * (1 - 2 * ε - x) ^ 2 / 2 + (1 - 2 * ε - x) ^ 3 / 6) fun x hx ↦ by
          rw [Set.uIcc_of_le h12] at hx
          exact chainVol_three_of_mid_left hε0.le (h01.trans hx.1) hx.1 hx.2,
      intervalIntegral_chainVol_three_mid_left]
    ring
  have hI3 : ∫ x in (1 - 2 * ε)..(1 - ε), chainVol 3 ε x = ε ^ 4 / 2 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ ε ^ 3 / 6 + ε ^ 2 * (1 - ε - x) / 2 + ε * (1 - ε - x) ^ 2 / 2 -
          (1 - ε - x) ^ 3 / 3) fun x hx ↦ by
          rw [Set.uIcc_of_le h23] at hx
          exact chainVol_three_of_mid_right hε0.le ((h01.trans h12).trans hx.1) hx.1 hx.2,
      intervalIntegral_chainVol_three_mid_right]
    ring
  have hI4 : ∫ x in (1 - ε)..1, chainVol 3 ε x = ε ^ 4 / 24 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (1 - x) ^ 3 / 6) fun x hx ↦ by
        rw [Set.uIcc_of_le h34] at hx
        exact chainVol_three_of_one_sub_le hε0.le hx.1 hx.2 hε.2.le,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    norm_num; ring
  rw [probReal_consensus_eq_integral_chainVol (m := 3) le_rfl hε h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals ((hA.trans hB).trans hC) hD,
    ← intervalIntegral.integral_add_adjacent_intervals (hA.trans hB) hC,
    ← intervalIntegral.integral_add_adjacent_intervals hA hB, hI1, hI2, hI3, hI4]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 4`, `1 / 3 ≤ ε < 1 / 2`, `uniformMeasure 0 1`): exact polynomial
formula from `main.tex:113-114`. -/
theorem probReal_consensus_uniform_fin_four_third_to_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε13 : 1 / 3 ≤ ε) (hε12 : ε < 1 / 2) {X₀ : Fin 4 → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) =
      19 * ε ^ 4 - 4 * ε ^ 3 * (1 - 2 * ε) + (1 - 2 * ε) ^ 4 - 6 * ε ^ 2 * (3 * ε - 1) ^ 2 -
        4 * ε * (1 - 2 * ε) ^ 3 + 12 * ε ^ 3 * (1 - 2 * ε) + 12 * ε ^ 2 * (1 - 2 * ε) ^ 2 := by
  have hε0 : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith
  have h01 : 0 ≤ 1 - 2 * ε := by linarith
  have h12 : 1 - 2 * ε ≤ 1 - ε := by linarith
  have h23 : 1 - ε ≤ 1 := by linarith
  have hA := intervalIntegrable_chainVol 3 ε le_rfl h01
  have hB := intervalIntegrable_chainVol 3 ε h01 h12
  have hC := intervalIntegrable_chainVol 3 ε (h01.trans h12) h23
  have hI1 : ∫ x in (0 : ℝ)..(1 - 2 * ε), chainVol 3 ε x =
      5 * ε ^ 3 * (1 - 2 * ε) / 6 + ε ^ 2 * (1 - 2 * ε) ^ 2 / 4 -
        ε * (1 - 2 * ε) ^ 3 / 6 + (1 - 2 * ε) ^ 4 / 24 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ 5 * ε ^ 3 / 6 + ε ^ 2 * (1 - 2 * ε - x) / 2 -
          ε * (1 - 2 * ε - x) ^ 2 / 2 + (1 - 2 * ε - x) ^ 3 / 6) fun x hx ↦ by
          rw [Set.uIcc_of_le h01] at hx
          exact chainVol_three_of_mid_left hε0.le hx.1 (by linarith [hx.1]) hx.2,
      intervalIntegral_chainVol_three_mid_left]
    ring
  have hI2 : ∫ x in (1 - 2 * ε)..(1 - ε), chainVol 3 ε x = ε ^ 4 / 2 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ ε ^ 3 / 6 + ε ^ 2 * (1 - ε - x) / 2 + ε * (1 - ε - x) ^ 2 / 2 -
          (1 - ε - x) ^ 3 / 3) fun x hx ↦ by
          rw [Set.uIcc_of_le h12] at hx
          exact chainVol_three_of_mid_right hε0.le (h01.trans hx.1) hx.1 hx.2,
      intervalIntegral_chainVol_three_mid_right]
    ring
  have hI3 : ∫ x in (1 - ε)..1, chainVol 3 ε x = ε ^ 4 / 24 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (1 - x) ^ 3 / 6) fun x hx ↦ by
        rw [Set.uIcc_of_le h23] at hx
        exact chainVol_three_of_one_sub_le hε0.le hx.1 hx.2 hε1.le,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    norm_num; ring
  rw [probReal_consensus_eq_integral_chainVol (m := 3) le_rfl ⟨hε0, hε1⟩ h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals (hA.trans hB) hC,
    ← intervalIntegral.integral_add_adjacent_intervals hA hB, hI1, hI2, hI3]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 4`, `1 / 2 ≤ ε < 1`, `uniformMeasure 0 1`):
`P(C) = ε ^ 4 + 4 * ε ^ 3 * (1 - ε) + 6 * ε ^ 2 * (1 - ε) ^ 2 + 4 * ε * (1 - ε) ^ 3 -
2 * (1 - ε) ^ 4`. -/
theorem probReal_consensus_uniform_fin_four_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε12 : 1 / 2 ≤ ε) (hε1 : ε < 1) {X₀ : Fin 4 → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) =
      ε ^ 4 + 4 * ε ^ 3 * (1 - ε) + 6 * ε ^ 2 * (1 - ε) ^ 2 + 4 * ε * (1 - ε) ^ 3 -
        2 * (1 - ε) ^ 4 := by
  have hε0 : 0 < ε := by linarith
  have h01 : 0 ≤ 1 - ε := by linarith
  have h12 : 1 - ε ≤ 1 := by linarith
  have hI1 : ∫ x in (0 : ℝ)..(1 - ε), chainVol 3 ε x =
      ε ^ 3 * (1 - ε) / 6 + ε ^ 2 * (1 - ε) ^ 2 / 4 + ε * (1 - ε) ^ 3 / 6 -
        (1 - ε) ^ 4 / 12 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ ε ^ 3 / 6 + ε ^ 2 * (1 - ε - x) / 2 + ε * (1 - ε - x) ^ 2 / 2 -
          (1 - ε - x) ^ 3 / 3) fun x hx ↦ by
          rw [Set.uIcc_of_le h01] at hx
          exact chainVol_three_of_mid_right hε0.le hx.1 (by linarith [hx.1]) hx.2,
      intervalIntegral_chainVol_three_mid_right]
    ring
  have hI2 : ∫ x in (1 - ε)..1, chainVol 3 ε x = ε ^ 4 / 24 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (1 - x) ^ 3 / 6) fun x hx ↦ by
        rw [Set.uIcc_of_le h12] at hx
        exact chainVol_three_of_one_sub_le hε0.le hx.1 hx.2 hε1.le,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    norm_num; ring
  rw [probReal_consensus_eq_integral_chainVol (m := 3) le_rfl ⟨hε0, hε1⟩ h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chainVol 3 ε le_rfl h01)
      (intervalIntegrable_chainVol 3 ε h01 h12), hI1, hI2]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 4`, piecewise form, `uniformMeasure 0 1`). -/
theorem probReal_consensus_uniform_fin_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 4 → Ω → ℝ} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) =
      if ε < 1 / 3 then 24 * ε ^ 3 * (1 - 3 * ε) + 36 * ε ^ 4
      else if ε < 1 / 2 then
        19 * ε ^ 4 - 4 * ε ^ 3 * (1 - 2 * ε) + (1 - 2 * ε) ^ 4 - 6 * ε ^ 2 * (3 * ε - 1) ^ 2 -
          4 * ε * (1 - 2 * ε) ^ 3 + 12 * ε ^ 3 * (1 - 2 * ε) + 12 * ε ^ 2 * (1 - 2 * ε) ^ 2
      else
        ε ^ 4 + 4 * ε ^ 3 * (1 - ε) + 6 * ε ^ 2 * (1 - ε) ^ 2 + 4 * ε * (1 - ε) ^ 3 -
          2 * (1 - ε) ^ 4 := by
  split_ifs with h1 h2
  · exact probReal_consensus_uniform_fin_four_lt_third hε.1 h1 h_indep h_law
  · exact probReal_consensus_uniform_fin_four_third_to_half (not_lt.mp h1) h2 h_indep h_law
  · exact probReal_consensus_uniform_fin_four_ge_half (not_lt.mp h2) hε.2 h_indep h_law

end FinFourUniformReal

section FinFourUniformBox

/-- Corollary `pCo2` (`n = 4`, `0 < ε < 1 / 3`, `uniformBoxMeasure 1`). -/
theorem probReal_consensus_uniformBox_fin_four_lt_third {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε0 : 0 < ε) (hε13 : ε < 1 / 3)
    {X₀ : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) = 24 * ε ^ 3 * (1 - 3 * ε) + 36 * ε ^ 4 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_four_lt_third hε0 hε13 (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 4`, `1 / 3 ≤ ε < 1 / 2`, `uniformBoxMeasure 1`). -/
theorem probReal_consensus_uniformBox_fin_four_third_to_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε13 : 1 / 3 ≤ ε) (hε12 : ε < 1 / 2)
    {X₀ : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) =
      19 * ε ^ 4 - 4 * ε ^ 3 * (1 - 2 * ε) + (1 - 2 * ε) ^ 4 - 6 * ε ^ 2 * (3 * ε - 1) ^ 2 -
        4 * ε * (1 - 2 * ε) ^ 3 + 12 * ε ^ 3 * (1 - 2 * ε) + 12 * ε ^ 2 * (1 - 2 * ε) ^ 2 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_four_third_to_half hε13 hε12 (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 4`, `1 / 2 ≤ ε < 1`, `uniformBoxMeasure 1`). -/
theorem probReal_consensus_uniformBox_fin_four_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε12 : 1 / 2 ≤ ε) (hε1 : ε < 1)
    {X₀ : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) =
      ε ^ 4 + 4 * ε ^ 3 * (1 - ε) + 6 * ε ^ 2 * (1 - ε) ^ 2 + 4 * ε * (1 - ε) ^ 3 -
        2 * (1 - ε) ^ 4 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_four_ge_half hε12 hε1 (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 4`, piecewise form, `uniformBoxMeasure 1`). -/
theorem probReal_consensus_uniformBox_fin_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1)}
    (h_indep : iIndepFun X₀ P) (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) =
      if ε < 1 / 3 then 24 * ε ^ 3 * (1 - 3 * ε) + 36 * ε ^ 4
      else if ε < 1 / 2 then
        19 * ε ^ 4 - 4 * ε ^ 3 * (1 - 2 * ε) + (1 - 2 * ε) ^ 4 - 6 * ε ^ 2 * (3 * ε - 1) ^ 2 -
          4 * ε * (1 - 2 * ε) ^ 3 + 12 * ε ^ 3 * (1 - 2 * ε) + 12 * ε ^ 2 * (1 - 2 * ε) ^ 2
      else
        ε ^ 4 + 4 * ε ^ 3 * (1 - ε) + 6 * ε ^ 2 * (1 - ε) ^ 2 + 4 * ε * (1 - ε) ^ 3 -
          2 * (1 - ε) ^ 4 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_four hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

end FinFourUniformBox

end Papers.arxiv_2103_02756
