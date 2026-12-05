module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2109_10215.Defs
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing Average-Case Correctness of the Inverse QFT

This module formalizes Section 2 of Noah Linden and Ronald de Wolf, *Average-Case Verification of
the Quantum Fourier Transform Enables Worst-Case Phase Estimation* (`arXiv:2109.10215`),
specifically Theorem 1 (`th:testQFTmixed`, `main.tex:180-199`).

## Main definitions

* `Papers.arxiv_2109_10215.qftTestSingleRun`: one run of the lightweight QFT⁻¹ verification
  protocol (choose uniform `k ∈ ZMod (2^n)`, prepare product state `|k̂⟩`, apply `C`, measure in
  the computational basis, and output `true` (`1`) iff the outcome equals `k`, else `false` (`0`)).
* `Papers.arxiv_2109_10215.qftTestRuns`: `r` independent repetitions of `qftTestSingleRun`.
* `Papers.arxiv_2109_10215.qftTestEstimate`: empirical frequency of `false` (`0`) outcomes across
  `r` runs.

## Main results

* `qftTestSingleRun_false_toReal`: a single run outputs `0` (`false`) with probability exactly
  `avgInfidelity n C` (`main.tex:194`).
* `testQFT_mixed_hoeffding`: finite-sample Hoeffding concentration bound for `r` independent runs.
* `testQFT_mixed` (`th:testQFTmixed`): sample complexity `O(log(1/δ) / ε²)` for estimating
  `avgInfidelity n C` within additive error `ε` with success probability at least `1 - δ`.
-/

public section

namespace Papers.arxiv_2109_10215

open Finset Cslib.Quantum Cslib.Probability.PMF

/-- One run of the Section 2 average-case inverse-QFT test: sample `k ∈ ZMod (2^n)` uniformly,
prepare the `n`-qubit product state `|k̂⟩` (Eq. (1)), apply channel `C`, measure in the
computational basis, and output `true` (`1`) if the outcome equals `k`, and `false` (`0`)
otherwise. -/
noncomputable def qftTestSingleRun (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) : PMF Bool :=
  (uniformOfFintype (ZMod (2 ^ n))).bind fun k ↦
    (POVM.basis.measureDensity (C (pureState (fourierBasis n k)))
      (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_fourierBasis n k)))).map
      (fun m ↦ decide (m = k))

/-- In one run of the Section 2 test, the probability of outputting `true` (`1`) equals
`1 - avgInfidelity n C` (`main.tex:194`). -/
theorem qftTestSingleRun_true_toReal (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    (qftTestSingleRun n C true).toReal = 1 - avgInfidelity n C := by
  have hbind :
      qftTestSingleRun n C true =
        ∑ k : ZMod (2 ^ n),
          ((2 ^ n : ℕ) : ENNReal)⁻¹ *
            ENNReal.ofReal (POVM.basis.densityProb (C (pureState (fourierBasis n k))) k) := by
    rw [qftTestSingleRun, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_fintype]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [POVM.measureDensity_apply]
    · intro m _ hmk
      simp [hmk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hbind, ENNReal.toReal_sum]
  · have hterm : ∀ k : ZMod (2 ^ n),
        (((2 ^ n : ℕ) : ENNReal)⁻¹ *
            ENNReal.ofReal (POVM.basis.densityProb (C (pureState (fourierBasis n k))) k)).toReal =
          ((2 ^ n : ℕ) : ℝ)⁻¹ *
            POVM.basis.densityProb (C (pureState (fourierBasis n k))) k := fun k ↦ by
      have hnn : 0 ≤ POVM.basis.densityProb (C (pureState (fourierBasis n k))) k :=
        POVM.densityProb_nonneg _ (C.map_posSemidef (posSemidef_pureState _)) _
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hnn]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
      ← one_sub_avgInfidelity_eq_avg_densityProb]
  · intro k _
    exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'))
      ENNReal.ofReal_ne_top

/-- In one run of the Section 2 test, the probability of outputting `false` (`0`) equals
`avgInfidelity n C` (`main.tex:194`). -/
theorem qftTestSingleRun_false_toReal (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    (qftTestSingleRun n C false).toReal = avgInfidelity n C := by
  have hsum : (qftTestSingleRun n C true).toReal + (qftTestSingleRun n C false).toReal = 1 := by
    have htsum := (qftTestSingleRun n C).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at htsum
    have h := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
    exact h
  linarith [qftTestSingleRun_true_toReal n C]

/-- Distribution of `r` independent runs of the Section 2 QFT⁻¹ test. -/
noncomputable def qftTestRuns (n r : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) : PMF (Fin r → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin r ↦ qftTestSingleRun n C)

/-- Empirical frequency of `false` (`0`) outcomes across `r` test runs (`main.tex:198`). -/
noncomputable def qftTestEstimate (r : ℕ) (outcomes : Fin r → Bool) : ℝ :=
  (∑ i : Fin r, if outcomes i = false then (1 : ℝ) else 0) / (r : ℝ)

/-- Two-sided Hoeffding bound for `r ≥ 1` independent runs of the Section 2 QFT⁻¹ test. -/
theorem testQFT_mixed_hoeffding (n r : ℕ) (hr : 1 ≤ r)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {ε : ℝ} (hε : 0 ≤ ε) :
    ((qftTestRuns n r C).toOuterMeasure
      {ω | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|}).toReal ≤
        2 * Real.exp (-2 * (r : ℝ) * ε ^ 2) := by
  let score : Fin r → Bool → ℝ := fun _ b ↦ if b = false then 1 else 0
  have hscore : ∀ (i : Fin r) (b : Bool), b ∈ (qftTestSingleRun n C).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hhoef := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin r ↦ qftTestSingleRun n C)
    score hscore hε
  have hmean :
      (∑ _i : Fin r, ∑ b : Bool, (qftTestSingleRun n C b).toReal * score _i b) =
        (r : ℝ) * avgInfidelity n C := by
    simp only [Fintype.sum_bool, score, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
      mul_one, qftTestSingleRun_false_toReal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hevent :
      {ω : Fin r → Bool | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|} =
        {ω : Fin r → Bool |
          (Fintype.card (Fin r) : ℝ) * ε ≤
            |(∑ i : Fin r, score i (ω i)) -
              ∑ i : Fin r, ∑ b : Bool, (qftTestSingleRun n C b).toReal * score i b|} := by
    ext ω
    rw [hmean, Fintype.card_fin]
    have hdiff :
        (∑ i : Fin r, score i (ω i)) - (r : ℝ) * avgInfidelity n C =
          (r : ℝ) * (qftTestEstimate r ω - avgInfidelity n C) := by
      unfold qftTestEstimate
      dsimp only [score]
      field_simp [hrpos.ne']
    simp only [Set.mem_ofPred_eq, hdiff, abs_mul, abs_of_pos hrpos]
    exact (mul_le_mul_iff_right₀ hrpos).symm
  rw [qftTestRuns, hevent]
  simpa only [Fintype.card_fin] using hhoef

/-- **Theorem 1 (`th:testQFTmixed`, `main.tex:180-199`)**: for any `n`-qubit quantum channel `C`,
additive error `ε > 0`, and failure probability `δ ∈ (0, 1)`, repeating the single-run product-state
test `r = ⌈log(2/δ) / (2 ε²)⌉` times (so `r = O(log(1/δ) / ε²)` for `δ ≤ 1/2`) estimates
`avgInfidelity n C` within `< ε` (and hence `≤ ε`) with probability at least `1 - δ`. -/
theorem testQFT_mixed (n : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ Real.log (2 / δ) / (2 * ε ^ 2) + 1 ∧
      1 - δ ≤ ((qftTestRuns n r C).toOuterMeasure
        {ω | |qftTestEstimate r ω - avgInfidelity n C| < ε}).toReal := by
  let x : ℝ := Real.log (2 / δ) / (2 * ε ^ 2)
  have h2δ : (1 : ℝ) < 2 / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ
  have hx_pos : 0 < x := div_pos hlog_pos (by positivity)
  let r : ℕ := ⌈x⌉₊
  have hr_ge : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hx_pos hr_ge
    exact Nat.pos_of_ne_zero (by exact_mod_cast this.ne')
  have hr_le : (r : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  refine ⟨r, hr1, hr_le, ?_⟩
  have hfail :
      ((qftTestRuns n r C).toOuterMeasure
        {ω | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|}).toReal ≤ δ := by
    calc ((qftTestRuns n r C).toOuterMeasure
            {ω | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|}).toReal
        ≤ 2 * Real.exp (-2 * (r : ℝ) * ε ^ 2) := testQFT_mixed_hoeffding n r hr1 C hε.le
      _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
          gcongr
          have hmul : Real.log (2 / δ) ≤ 2 * (r : ℝ) * ε ^ 2 := by
            have h1 : Real.log (2 / δ) / (2 * ε ^ 2) * (2 * ε ^ 2) ≤ (r : ℝ) * (2 * ε ^ 2) :=
              mul_le_mul_of_nonneg_right hr_ge (by positivity)
            rw [div_mul_cancel₀ _ (by positivity)] at h1
            linarith
          linarith
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          field_simp
  have hcompl :
      {ω : Fin r → Bool | |qftTestEstimate r ω - avgInfidelity n C| < ε} =
        {ω : Fin r → Bool | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl]
  have hsum := toOuterMeasure_toReal_add_compl (qftTestRuns n r C)
    {ω | ε ≤ |qftTestEstimate r ω - avgInfidelity n C|}
  linarith

/-- Explicit `O(log(1/δ) / ε²)` sample-size bound for `δ ∈ (0, 1/2]`:
`log(2/δ) / (2 ε²) ≤ log(1/δ) / ε²`. -/
theorem testQFT_mixed_sample_bound {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    Real.log (2 / δ) / (2 * ε ^ 2) ≤ Real.log (1 / δ) / ε ^ 2 := by
  have hle : 2 / δ ≤ (1 / δ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    calc 2 / δ = 2 * (1 / δ) := by ring
      _ ≤ (1 / δ) * (1 / δ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / δ) ^ 2 := (sq _).symm
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    calc Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
  have hdiv : Real.log (2 / δ) / (2 * ε ^ 2) ≤ (2 * Real.log (1 / δ)) / (2 * ε ^ 2) :=
    div_le_div_of_nonneg_right hlog (by positivity)
  have heq : (2 * Real.log (1 / δ)) / (2 * ε ^ 2) = Real.log (1 / δ) / ε ^ 2 := by
    field_simp [hε.ne']
  linarith

end Papers.arxiv_2109_10215
