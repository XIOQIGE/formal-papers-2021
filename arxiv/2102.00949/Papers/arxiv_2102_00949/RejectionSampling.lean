module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Daróczy, Katalin Friedl, László
   Kabódi, Attila Pereszlényi, Dániel Szabó, "Quantum Inspired Adaptive Boosting",
   arXiv:2102.00949, https://arxiv.org/abs/2102.00949. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.Option
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Repeated-Trial Rejection Sampling over `PMF (Option α)`

This module provides the operational semantics for repeat-until-accept algorithms used throughout
Section 3 of `arXiv:2102.00949` (quantum post-selection in Section 3.1, the linear-time classical
rejection sampler of Algorithm 1 in Section 3.2, and the constant-time rejection sampler of
Algorithm 2 in Section 3.3).

A single trial is modeled as a probability mass function `step : PMF (Option α)`, where `some a`
represents accepting and outputting `a`, and `none` represents rejecting and repeating the trial
independently.

## Main definitions

* `Papers.arxiv_2102_00949.acceptProb`: single-trial acceptance probability `1 - step none`.
* `Papers.arxiv_2102_00949.rejectionPMF`: output distribution of repeating `step` until
  acceptance, defined directly as the geometric series over halting rounds
  `∑' k, (step none)^k * step (some a)`.
* `Papers.arxiv_2102_00949.trialCountPMF`: geometric distribution on the number of rejections
  before acceptance.
* `Papers.arxiv_2102_00949.expectedTrials`: expected number of trials until acceptance.

## Main results

* `Papers.arxiv_2102_00949.rejectionPMF_apply`: closed form
  `rejectionPMF step hacc a = step (some a) / (1 - step none)`.
* `Papers.arxiv_2102_00949.expectedTrials_eq`: exact identity
  `expectedTrials step hacc = (1 - (step none).toReal)⁻¹`.
-/

public section

namespace Papers.arxiv_2102_00949

open scoped ENNReal

section RejectionSampling

variable {α : Type*}

/-- Single-trial acceptance probability `1 - step none` of a rejection-sampling step. -/
noncomputable def acceptProb (step : PMF (Option α)) : ℝ≥0∞ :=
  1 - step none

theorem acceptProb_eq_tsum (step : PMF (Option α)) :
    acceptProb step = ∑' a : α, step (some a) := by
  have hsum : step none + ∑' a : α, step (some a) = 1 := by
    have h1 := step.tsum_coe
    rw [Cslib.Probability.tsum_option_eq] at h1
    exact h1
  have hne : step none ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum
    exact ENNReal.top_ne_one hsum
  rw [acceptProb]
  exact ENNReal.sub_eq_of_eq_add_rev hne hsum.symm

theorem acceptProb_ne_zero {step : PMF (Option α)} (hacc : step none < 1) :
    acceptProb step ≠ 0 := by
  rw [acceptProb]
  exact tsub_pos_of_lt hacc |>.ne'

theorem acceptProb_ne_top (step : PMF (Option α)) : acceptProb step ≠ ⊤ := by
  rw [acceptProb]
  exact ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)

theorem step_none_add_acceptProb (step : PMF (Option α)) :
    step none + acceptProb step = 1 := by
  rw [acceptProb, add_tsub_cancel_of_le (step.coe_le_one none)]

theorem step_none_lt_one_of_acceptProb_pos {step : PMF (Option α)} (hpos : 0 < acceptProb step) :
    step none < 1 := by
  rw [acceptProb] at hpos
  exact tsub_pos_iff_lt.mp hpos

theorem step_none_ne_top (step : PMF (Option α)) : step none ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (step.coe_le_one none) ENNReal.one_lt_top)

theorem step_some_ne_top (step : PMF (Option α)) (a : α) : step (some a) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (step.coe_le_one (some a)) ENNReal.one_lt_top)

private lemma step_none_toReal_lt_one {step : PMF (Option α)} (hacc : step none < 1) :
    (step none).toReal < 1 := by
  simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hacc

theorem one_sub_step_none_toReal_pos {step : PMF (Option α)} (hacc : step none < 1) :
    0 < 1 - (step none).toReal :=
  sub_pos.mpr (step_none_toReal_lt_one hacc)

/-- Output distribution of repeating `step` independently until acceptance (`some a`).
The probability of outputting `a` is the sum over all `k : ℕ` of rejecting `k` times and then
accepting `a` on trial `k + 1`. -/
noncomputable def rejectionPMF (step : PMF (Option α)) (hacc : step none < 1) : PMF α :=
  ⟨fun a ↦ ∑' k : ℕ, step none ^ k * step (some a), by
    rw [(CompleteLattice.summable).hasSum_iff]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.tsum_mul_left,
      ← acceptProb_eq_tsum, acceptProb]
    exact ENNReal.inv_mul_cancel (acceptProb_ne_zero hacc) (acceptProb_ne_top step)⟩

theorem rejectionPMF_apply (step : PMF (Option α)) (hacc : step none < 1) (a : α) :
    rejectionPMF step hacc a = step (some a) / (1 - step none) := by
  change (∑' k : ℕ, step none ^ k * step (some a)) = step (some a) / (1 - step none)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, div_eq_mul_inv, mul_comm]

theorem rejectionPMF_toReal (step : PMF (Option α)) (hacc : step none < 1) (a : α) :
    (rejectionPMF step hacc a).toReal = (step (some a)).toReal / (1 - (step none).toReal) := by
  rw [rejectionPMF_apply, ENNReal.toReal_div,
    ENNReal.toReal_sub_of_le (le_of_lt hacc) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Distribution of the number of rejected trials `k` preceding the first acceptance (so total
trials executed is `k + 1`). -/
noncomputable def trialCountPMF (step : PMF (Option α)) (hacc : step none < 1) : PMF ℕ :=
  ⟨fun k ↦ step none ^ k * (1 - step none), by
    rw [(CompleteLattice.summable).hasSum_iff, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.inv_mul_cancel (acceptProb_ne_zero hacc) (acceptProb_ne_top step)⟩

theorem trialCountPMF_apply (step : PMF (Option α)) (hacc : step none < 1) (k : ℕ) :
    trialCountPMF step hacc k = step none ^ k * (1 - step none) := by
  rfl

/-- Expected number of trials `∑' k, (k + 1) * Pr[halt on trial k + 1]` until acceptance. -/
noncomputable def expectedTrials (step : PMF (Option α)) (hacc : step none < 1) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (trialCountPMF step hacc k).toReal

theorem expectedTrials_eq (step : PMF (Option α)) (hacc : step none < 1) :
    expectedTrials step hacc = (1 - (step none).toReal)⁻¹ := by
  set r : ℝ := (step none).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := step_none_toReal_lt_one hacc
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * (trialCountPMF step hacc k).toReal =
        ((k : ℝ) * r ^ k + r ^ k) * (1 - r) := by
    intro k
    rw [trialCountPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (le_of_lt hacc) ENNReal.one_ne_top, ENNReal.toReal_one]
    push_cast
    ring
  have hsum1 : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsum2 : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hsum : HasSum (fun k : ℕ ↦ ((k : ℝ) * r ^ k + r ^ k) * (1 - r))
      ((r / (1 - r) ^ 2 + (1 - r)⁻¹) * (1 - r)) :=
    (hsum1.add hsum2).mul_right (1 - r)
  have hval : (r / (1 - r) ^ 2 + (1 - r)⁻¹) * (1 - r) = (1 - r)⁻¹ := by
    field_simp [h1r]
    ring
  rw [expectedTrials]
  simp_rw [hterm]
  rw [hsum.tsum_eq, hval]

theorem expectedTrials_nonneg (step : PMF (Option α)) (hacc : step none < 1) :
    0 ≤ expectedTrials step hacc := by
  rw [expectedTrials_eq]
  exact inv_nonneg.mpr (le_of_lt (one_sub_step_none_toReal_pos hacc))

theorem expectedTrials_le {step : PMF (Option α)} (hacc : step none < 1) {p : ℝ}
    (hp : 0 < p) (hle : p ≤ 1 - (step none).toReal) :
    expectedTrials step hacc ≤ p⁻¹ := by
  rw [expectedTrials_eq]
  exact inv_anti₀ hp hle

end RejectionSampling

end Papers.arxiv_2102_00949
