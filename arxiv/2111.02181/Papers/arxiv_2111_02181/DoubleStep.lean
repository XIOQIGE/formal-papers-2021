module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02181.Model
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Double-Step Model and Recursions

This module formalizes the first part of Section 3 ("A more sophisticated approach") of Helmut
Prodinger's *Knödel walks in a Böhm–Hornik environment* under standard Lean axioms.

By inspecting the two-layer walk after an even number of steps, the two-periodic imbalance between
`α` and `1 - α` levels out. This file constructs the double-step state graph (`EvenState`,
Figure 4), proves exact compatibility with the two-step composition of `stepWeight`, establishes
the bridge between Section 2 and Section 3 generating functions, and derives all 6 formal and
analytic double-step recursions.

## Main declarations

* `EvenState`, `EvenState.toKbhState`, `doubleStepWeight`: the even-step state graph, its
  embedding into `KbhState`, exact agreement with two single steps of `stepWeight`, row-sum
  conservation, nonnegativity, and the no-look-ahead distinction from `extraQ`.
* `evenUpperGF`, `evenLowerGF`, `evenExtraQGF`, `evenUpperEval`, `evenLowerEval`,
  `evenExtraQEval`: formal (`R⟦X⟧`) and real analytic (`|z| < 1`) double-step generating
  functions, exact bridges to Section 2 (`upperEval α z (2 * n) = evenUpperEval α (z ^ 2) n`,
  etc.), summability, and all 6 double-step recursions.

## Source correspondence

* `EvenState`, `doubleStepWeight`, Figure 4, no-look-ahead `sl`/`ls` example: Section 3,
  `main.tex`, lines 548–658.
* Six double-step recursions (`f_N, f_1, f_0, f_Q, g_N, g_0`): Section 3,
  `main.tex`, lines 659–668.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 1. Double-step state graph (`EvenState`) and Figure 4 transitions -/

/-- States reachable after an even number of steps: `.upper n` represents `.upper (2 * n)`,
`.lower n` represents `.lower (2 * n + 1)`, and `.extraQ` represents `.extraQ`. -/
inductive EvenState : Type | upper (n : ℕ) | lower (n : ℕ) | extraQ deriving DecidableEq

/-- Canonical embedding of `EvenState` into `KbhState`. -/
def EvenState.toKbhState : EvenState → KbhState
  | .upper n => .upper (2 * n)
  | .lower n => .lower (2 * n + 1)
  | .extraQ => .extraQ

/-- Explicit definition of `EvenState.toKbhState`. -/
theorem EvenState.toKbhState_def (s : EvenState) : s.toKbhState =
    match s with
    | .upper n => .upper (2 * n) | .lower n => .lower (2 * n + 1) | .extraQ => .extraQ := by rfl

/-- `toKbhState` maps `.upper n` to `.upper (2 * n)`. -/
@[simp, grind =] theorem EvenState.toKbhState_upper (n : ℕ) :
    (EvenState.upper n).toKbhState = .upper (2 * n) := by rfl

/-- `toKbhState` maps `.lower n` to `.lower (2 * n + 1)`. -/
@[simp, grind =] theorem EvenState.toKbhState_lower (n : ℕ) :
    (EvenState.lower n).toKbhState = .lower (2 * n + 1) := by rfl

/-- `toKbhState` fixes `.extraQ`. -/
@[simp, grind =] theorem EvenState.toKbhState_extraQ :
    EvenState.extraQ.toKbhState = .extraQ := by rfl

/-- `EvenState.toKbhState` is injective. -/
theorem EvenState.toKbhState_injective : Function.Injective EvenState.toKbhState := by
  intro s₁ s₂ h
  rcases s₁ with n₁ | n₁ | _ <;> rcases s₂ with n₂ | n₂ | _ <;> simp at h
  · rw [show n₁ = n₂ by omega]
  · rw [show n₁ = n₂ by omega]
  · rfl

section DoubleStepWeight

variable {R : Type*} [Ring R]

/-- Double-step transition weight matrix encoding Figure 4 of the source paper. -/
def doubleStepWeight (α : R) : EvenState → EvenState → R
  | .upper 0, .upper 0 => α ^ 2 + (1 - α) ^ 2
  | .upper 0, .upper 1 => α * (1 - α)
  | .upper 0, .lower 0 => α * (1 - α)
  | .upper (n + 1), s' =>
      if s' = .upper (n + 1) then α ^ 2 + (1 - α) ^ 2
      else if s' = .upper n then α * (1 - α)
      else if s' = .upper (n + 2) then α * (1 - α)
      else 0
  | .lower 0, .lower 0 => α ^ 2 + (1 - α) ^ 2
  | .lower 0, .lower 1 => α * (1 - α)
  | .lower 0, .extraQ => α * (1 - α)
  | .lower (n + 1), s' =>
      if s' = .lower (n + 1) then α ^ 2 + (1 - α) ^ 2
      else if s' = .lower n then α * (1 - α)
      else if s' = .lower (n + 2) then α * (1 - α)
      else 0
  | .extraQ, .extraQ => α ^ 2
  | .extraQ, .upper 0 => α * (1 - α)
  | .extraQ, .upper 1 => (1 - α) ^ 2
  | .extraQ, .lower 0 => α * (1 - α)
  | _, _ => 0

/-- Outgoing double-step weights from `.upper 0`. -/
@[simp, grind =] theorem doubleStepWeight_upper_zero (α : R) (s' : EvenState) :
    doubleStepWeight α (.upper 0) s' =
      if s' = .upper 0 then α ^ 2 + (1 - α) ^ 2
      else if s' = .upper 1 then α * (1 - α)
      else if s' = .lower 0 then α * (1 - α)
      else 0 := by
  rcases s' with (_ | _ | _) | (_ | _) | _ <;> rfl

/-- Outgoing double-step weights from `.upper (n + 1)`. -/
@[simp, grind =] theorem doubleStepWeight_upper_succ (α : R) (n : ℕ) (s' : EvenState) :
    doubleStepWeight α (.upper (n + 1)) s' =
      if s' = .upper (n + 1) then α ^ 2 + (1 - α) ^ 2
      else if s' = .upper n then α * (1 - α)
      else if s' = .upper (n + 2) then α * (1 - α)
      else 0 := by rfl

/-- Outgoing double-step weights from `.lower 0`. -/
@[simp, grind =] theorem doubleStepWeight_lower_zero (α : R) (s' : EvenState) :
    doubleStepWeight α (.lower 0) s' =
      if s' = .lower 0 then α ^ 2 + (1 - α) ^ 2
      else if s' = .lower 1 then α * (1 - α)
      else if s' = .extraQ then α * (1 - α)
      else 0 := by
  rcases s' with _ | (_ | _ | _) | _ <;> rfl

/-- Outgoing double-step weights from `.lower (n + 1)`. -/
@[simp, grind =] theorem doubleStepWeight_lower_succ (α : R) (n : ℕ) (s' : EvenState) :
    doubleStepWeight α (.lower (n + 1)) s' =
      if s' = .lower (n + 1) then α ^ 2 + (1 - α) ^ 2
      else if s' = .lower n then α * (1 - α)
      else if s' = .lower (n + 2) then α * (1 - α)
      else 0 := by rfl

/-- Outgoing double-step weights from `.extraQ`. -/
@[simp, grind =] theorem doubleStepWeight_extraQ (α : R) (s' : EvenState) :
    doubleStepWeight α .extraQ s' =
      if s' = .extraQ then α ^ 2
      else if s' = .upper 0 then α * (1 - α)
      else if s' = .upper 1 then (1 - α) ^ 2
      else if s' = .lower 0 then α * (1 - α)
      else 0 := by
  rcases s' with (_ | _ | _) | (_ | _) | _ <;> rfl

/-- Finite set of out-neighbors of an `EvenState` in the double-step graph. -/
def evenOutNeighbors : EvenState → Finset EvenState
  | .upper 0 => {.upper 0, .upper 1, .lower 0}
  | .upper (n + 1) => {.upper (n + 1), .upper n, .upper (n + 2)}
  | .lower 0 => {.lower 0, .lower 1, .extraQ}
  | .lower (n + 1) => {.lower (n + 1), .lower n, .lower (n + 2)}
  | .extraQ => {.extraQ, .upper 0, .upper 1, .lower 0}

/-- `doubleStepWeight α s s'` vanishes whenever `s' ∉ evenOutNeighbors s`. -/
theorem doubleStepWeight_eq_zero_of_notMem_evenOutNeighbors (α : R) {s s' : EvenState}
    (h : s' ∉ evenOutNeighbors s) : doubleStepWeight α s s' = 0 := by
  rcases s with (_ | n) | (_ | n) | _ <;> simp only [evenOutNeighbors, Finset.mem_insert,
    Finset.mem_singleton, not_or] at h
  · simp [h.1, h.2.1, h.2.2]
  · simp [h.1, h.2.1, h.2.2]
  · simp [h.1, h.2.1, h.2.2]
  · simp [h.1, h.2.1, h.2.2]
  · simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem two_step_ring_sum (α : R) :
    α ^ 2 + (1 - α) ^ 2 + (α * (1 - α) + α * (1 - α)) = 1 := by
  have h1 : (1 - α) ^ 2 = (1 - α) * (1 - α) := sq (1 - α)
  have h2 : α ^ 2 = α * α := sq α
  rw [h1, h2]
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

private theorem two_step_ring_sum_extraQ (α : R) :
    α ^ 2 + (α * (1 - α) + ((1 - α) ^ 2 + α * (1 - α))) = 1 := by
  have h1 : (1 - α) ^ 2 = (1 - α) * (1 - α) := sq (1 - α)
  have h2 : α ^ 2 = α * α := sq α
  rw [h1, h2]
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

/-- Outgoing double-step transition weights from any `EvenState` sum to `1`. -/
@[simp] theorem sum_evenOutNeighbors_doubleStepWeight (α : R) (s : EvenState) :
    (∑ s' ∈ evenOutNeighbors s, doubleStepWeight α s s') = 1 := by
  rcases s with (_ | n) | (_ | n) | _
  · rw [evenOutNeighbors, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [doubleStepWeight_upper_zero, ↓reduceIte, EvenState.upper.injEq]
    rw [ite_eq_right (fun h ↦ by omega)]
    exact two_step_ring_sum α
  · have h1 : EvenState.upper (n + 1) ∉
        ({EvenState.upper n, EvenState.upper (n + 2)} : Finset EvenState) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, EvenState.upper.injEq]
      omega
    have h2 : EvenState.upper n ≠ EvenState.upper (n + 2) := by simp
    rw [evenOutNeighbors, Finset.sum_insert h1, Finset.sum_pair h2]
    simp only [doubleStepWeight_upper_succ, ↓reduceIte, EvenState.upper.injEq]
    split_ifs <;> try omega
    exact two_step_ring_sum α
  · rw [evenOutNeighbors, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [doubleStepWeight_lower_zero, ↓reduceIte, EvenState.lower.injEq]
    rw [ite_eq_right (fun h ↦ by omega)]
    exact two_step_ring_sum α
  · have h1 : EvenState.lower (n + 1) ∉
        ({EvenState.lower n, EvenState.lower (n + 2)} : Finset EvenState) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, EvenState.lower.injEq]
      omega
    have h2 : EvenState.lower n ≠ EvenState.lower (n + 2) := by simp
    rw [evenOutNeighbors, Finset.sum_insert h1, Finset.sum_pair h2]
    simp only [doubleStepWeight_lower_succ, ↓reduceIte, EvenState.lower.injEq]
    split_ifs <;> try omega
    exact two_step_ring_sum α
  · rw [evenOutNeighbors, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    simp only [doubleStepWeight_extraQ, ↓reduceIte, reduceCtorEq]
    exact two_step_ring_sum_extraQ α

end DoubleStepWeight

private theorem sum_outNeighbors_mul_eval {R : Type*} [CommRing R] (α : R) (t : KbhState)
    (g : KbhState → R) :
    (∑ mid ∈ outNeighbors t, stepWeight α t mid * g mid) =
      let st := binParityEquiv.symm t
      arrivalWeight α st.2 .small * g (binParityEquiv (st.1.step .small, !st.2)) +
        arrivalWeight α st.2 .large * g (binParityEquiv (st.1.step .large, !st.2)) := by
  dsimp only
  set st := binParityEquiv.symm t
  set m₁ := binParityEquiv (st.1.step .small, !st.2)
  set m₂ := binParityEquiv (st.1.step .large, !st.2)
  have hne : m₁ ≠ m₂ := fun h ↦
    st.1.step_small_ne_step_large (Prod.mk.inj (binParityEquiv.injective h)).1
  have ht : t = binParityEquiv st := (binParityEquiv.apply_symm_apply t).symm
  have hm₁ : m₁ ∈ outNeighbors t := by
    by_contra hnot
    have h0 := stepWeight_eq_zero_of_notMem_outNeighbors (2 : ℤ) hnot
    have hs := stepWeight_binParityEquiv_step (2 : ℤ) st.1 st.2 .small
    rw [← ht] at hs
    rw [hs] at h0
    cases hst : st.2 <;> simp [hst] at h0
  have hm₂ : m₂ ∈ outNeighbors t := by
    by_contra hnot
    have h0 := stepWeight_eq_zero_of_notMem_outNeighbors (2 : ℤ) hnot
    have hs := stepWeight_binParityEquiv_step (2 : ℤ) st.1 st.2 .large
    rw [← ht] at hs
    rw [hs] at h0
    cases hst : st.2 <;> simp [hst] at h0
  have hsub : ({m₁, m₂} : Finset KbhState) ⊆ outNeighbors t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hzero : ∀ mid ∈ outNeighbors t, mid ∉ ({m₁, m₂} : Finset KbhState) →
      stepWeight α t mid * g mid = 0 := by
    intro mid _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hsum : stepWeight α t mid = 0 := by
      rw [ht, stepWeight_binParityEquiv_eq_sum α st.1 st.2 mid, sum_item]
      rw [ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), add_zero]
    rw [hsum, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hne]
  have h1 : stepWeight α t m₁ = arrivalWeight α st.2 .small := by
    rw [ht]; exact stepWeight_binParityEquiv_step α st.1 st.2 .small
  have h2 : stepWeight α t m₂ = arrivalWeight α st.2 .large := by
    rw [ht]; exact stepWeight_binParityEquiv_step α st.1 st.2 .large
  rw [h1, h2]

/-- Exact two-step compatibility: `doubleStepWeight α s s'` equals the sum over intermediate
`KbhState` out-neighbors of two single-step transitions `stepWeight α`. -/
theorem doubleStepWeight_eq_sum_stepWeight {R : Type*} [CommRing R] (α : R) (s s' : EvenState) :
    doubleStepWeight α s s' =
      ∑ mid ∈ outNeighbors s.toKbhState,
        stepWeight α s.toKbhState mid * stepWeight α mid s'.toKbhState := by
  rw [sum_outNeighbors_mul_eval]
  dsimp only
  rcases s with (_ | n) | (_ | n) | _
  · simp only [EvenState.toKbhState_upper, mul_zero, binParityEquiv_symm_upper]
    rcases s' with (_ | _ | k) | (_ | k) | _ <;> simp <;> ring
  · simp only [EvenState.toKbhState_upper, binParityEquiv_symm_upper,
      show (2 * (n + 1)) % 2 = 0 by omega, show decide (0 = 1) = false by decide,
      Bool.not_false, arrivalWeight_false_small, arrivalWeight_false_large]
    have hsm : binParityEquiv ((BinConfig.bins (2 * (n + 1))).step .small, true) =
        .upper (2 * n + 1) := by
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, BinConfig.step_bins_succ_small]
      simp [show (2 * n + 1) % 2 = 1 by omega]
    have hlg : binParityEquiv ((BinConfig.bins (2 * (n + 1))).step .large, true) =
        .upper (2 * n + 3) := by
      rw [BinConfig.step_bins_large]
      have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      simp [hidx, show (2 * n + 3) % 2 = 1 by omega]
    rw [hsm, hlg]
    simp only [show 2 * n + 3 = (2 * n + 2) + 1 by omega,
      stepWeight_upper_succ, show (2 * n + 1) % 2 = 1 by omega,
      show (2 * n + 2 + 1) % 2 = 1 by omega, show ¬((1 : ℕ) = 0) by decide, ite_false]
    rcases s' with m | m | _
    · rw [EvenState.toKbhState_upper, doubleStepWeight_upper_succ]
      simp only [KbhState.upper.injEq, EvenState.upper.injEq]
      split_ifs <;> first | omega | ring
    · simp only [EvenState.toKbhState_lower, doubleStepWeight]
      simp
    · simp only [EvenState.toKbhState_extraQ, doubleStepWeight]
      simp
  · simp only [EvenState.toKbhState_lower, mul_zero, zero_add, binParityEquiv_symm_lower]
    rcases s' with k | (_ | _ | k) | _ <;> simp <;> ring
  · simp only [EvenState.toKbhState_lower, binParityEquiv_symm_lower]
    have hmod : (!decide ((2 * (n + 1) + 1) % 2 = 1)) = false := by
      have hm : (2 * (n + 1) + 1) % 2 = 1 := by omega
      simp [hm]
    rw [hmod]
    simp only [Bool.not_false]
    have hsm : binParityEquiv ((BinConfig.bins (2 * (n + 1) + 1)).step .small, true) =
        .lower (2 * n + 2) := by
      have h2 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
      rw [h2, BinConfig.step_bins_succ_small]
      have hm1 : (2 * n + 2) % 2 = 0 := by omega
      simp [hm1]
    have hlg : binParityEquiv ((BinConfig.bins (2 * (n + 1) + 1)).step .large, true) =
        .lower (2 * n + 4) := by
      rw [BinConfig.step_bins_large]
      have hidx : 2 * (n + 1) + 1 + 1 = 2 * n + 4 := by omega
      simp [hidx, show (2 * n + 4) % 2 = 0 by omega]
    rw [hsm, hlg, arrivalWeight_false_small, arrivalWeight_false_large]
    simp only [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      show 2 * n + 4 = (2 * n + 3) + 1 by omega,
      stepWeight_lower_succ, show (2 * n + 1 + 1) % 2 = 0 by omega,
      show (2 * n + 3 + 1) % 2 = 0 by omega, ite_true]
    rcases s' with m | m | _
    · simp only [EvenState.toKbhState_upper, doubleStepWeight]
      simp
    · rw [EvenState.toKbhState_lower, doubleStepWeight_lower_succ]
      simp only [KbhState.lower.injEq, EvenState.lower.injEq]
      split_ifs <;> first | omega | ring
    · simp only [EvenState.toKbhState_extraQ, doubleStepWeight]
      simp
  · simp only [EvenState.toKbhState_extraQ, binParityEquiv_symm_extraQ]
    rcases s' with (_ | _ | k) | (_ | k) | _ <;> simp <;> ring

/-- For `α ∈ [0, 1]`, every double-step transition weight is nonnegative. -/
theorem doubleStepWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s s' : EvenState) :
    0 ≤ doubleStepWeight α s s' := by
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hmul : 0 ≤ α * (1 - α) := mul_nonneg hα0 h1
  have hsq : 0 ≤ α ^ 2 + (1 - α) ^ 2 := add_nonneg (sq_nonneg α) (sq_nonneg (1 - α))
  rcases s with (_ | n) | (_ | n) | _
  · simp only [doubleStepWeight_upper_zero]
    split_ifs <;> first | exact hsq | exact hmul | exact le_rfl
  · simp only [doubleStepWeight_upper_succ]
    split_ifs <;> first | exact hsq | exact hmul | exact le_rfl
  · simp only [doubleStepWeight_lower_zero]
    split_ifs <;> first | exact hsq | exact hmul | exact le_rfl
  · simp only [doubleStepWeight_lower_succ]
    split_ifs <;> first | exact hsq | exact hmul | exact le_rfl
  · simp only [doubleStepWeight_extraQ]
    split_ifs <;> first | exact sq_nonneg α | exact hmul | exact sq_nonneg (1 - α) | exact le_rfl

/-- No-look-ahead distinction from state `extraQ`: `sl` reaches `upper 2` (`(1 - α)^2`), whereas
`ls` returns to `extraQ` (`α^2`). -/
theorem runItems_extraQ_small_large :
    binParityEquiv (runItems (binParityEquiv.symm .extraQ) [.small, .large]) = .upper 2 := by
  simp

/-- From `extraQ`, the sequence `[.large, .small]` returns to `.extraQ`. -/
theorem runItems_extraQ_large_small :
    binParityEquiv (runItems (binParityEquiv.symm .extraQ) [.large, .small]) = .extraQ := by
  simp

/-- Word weight from `extraQ` (initial parity `false`) for `[.small, .large]` is `(1 - α)^2`. -/
theorem wordWeight_extraQ_small_large {R : Type*} [CommRing R] (α : R) :
    wordWeight α false [.small, .large] = (1 - α) ^ 2 := by
  simp [sq]

/-- Word weight from `extraQ` (initial parity `false`) for `[.large, .small]` is `α^2`. -/
theorem wordWeight_extraQ_large_small {R : Type*} [CommRing R] (α : R) :
    wordWeight α false [.large, .small] = α ^ 2 := by
  simp [sq]

/-! ### 2. Double-step formal & analytic generating functions and the 6 recursions -/

section DoubleGF

variable {R : Type*} [CommRing R]

/-- Formal double-step generating function
`f_n^{even}(X) = ∑ reachProb α (2m) (.upper (2n)) X^m`. -/
def evenUpperGF (α : R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ reachProb α (2 * m) (.upper (2 * n))

/-- Formal double-step generating function
`g_n^{even}(X) = ∑ reachProb α (2m) (.lower (2n+1)) X^m`. -/
def evenLowerGF (α : R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ reachProb α (2 * m) (.lower (2 * n + 1))

/-- Formal double-step generating function `f_Q^{even}(X) = ∑ reachProb α (2m) .extraQ X^m`. -/
def evenExtraQGF (α : R) : R⟦X⟧ := PowerSeries.mk fun m ↦ reachProb α (2 * m) .extraQ

/-- Explicit definition of `evenUpperGF`. -/
theorem evenUpperGF_def (α : R) (n : ℕ) :
    evenUpperGF α n = PowerSeries.mk fun m ↦ reachProb α (2 * m) (.upper (2 * n)) := by rfl

/-- Explicit definition of `evenLowerGF`. -/
theorem evenLowerGF_def (α : R) (n : ℕ) :
    evenLowerGF α n = PowerSeries.mk fun m ↦ reachProb α (2 * m) (.lower (2 * n + 1)) := by rfl

/-- Explicit definition of `evenExtraQGF`. -/
theorem evenExtraQGF_def (α : R) :
    evenExtraQGF α = PowerSeries.mk fun m ↦ reachProb α (2 * m) .extraQ := by rfl

/-- `m`-th coefficient of `evenUpperGF α n`. -/
@[simp, grind =] theorem coeff_evenUpperGF (α : R) (n m : ℕ) :
    PowerSeries.coeff m (evenUpperGF α n) = reachProb α (2 * m) (.upper (2 * n)) :=
  PowerSeries.coeff_mk m _

/-- `m`-th coefficient of `evenLowerGF α n`. -/
@[simp, grind =] theorem coeff_evenLowerGF (α : R) (n m : ℕ) :
    PowerSeries.coeff m (evenLowerGF α n) = reachProb α (2 * m) (.lower (2 * n + 1)) :=
  PowerSeries.coeff_mk m _

/-- `m`-th coefficient of `evenExtraQGF α`. -/
@[simp, grind =] theorem coeff_evenExtraQGF (α : R) (m : ℕ) :
    PowerSeries.coeff m (evenExtraQGF α) = reachProb α (2 * m) .extraQ :=
  PowerSeries.coeff_mk m _

/-- Constant term of `evenUpperGF α 0` is `1`. -/
@[simp, grind =] theorem constantCoeff_evenUpperGF_zero (α : R) :
    PowerSeries.constantCoeff (evenUpperGF α 0) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evenUpperGF, mul_zero]; simp

/-- Constant term of `evenUpperGF α (n + 1)` is `0`. -/
@[simp, grind =] theorem constantCoeff_evenUpperGF_succ (α : R) (n : ℕ) :
    PowerSeries.constantCoeff (evenUpperGF α (n + 1)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evenUpperGF, mul_zero,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  simp

/-- Constant term of `evenLowerGF α n` is `0`. -/
@[simp, grind =] theorem constantCoeff_evenLowerGF (α : R) (n : ℕ) :
    PowerSeries.constantCoeff (evenLowerGF α n) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evenLowerGF, mul_zero]; simp

/-- Constant term of `evenExtraQGF α` is `0`. -/
@[simp, grind =] theorem constantCoeff_evenExtraQGF (α : R) :
    PowerSeries.constantCoeff (evenExtraQGF α) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evenExtraQGF, mul_zero]; simp

private theorem reachProb_two_mul_succ_upper_zero (α : R) (m : ℕ) :
    reachProb α (2 * (m + 1)) (.upper 0) =
      α * (1 - α) * reachProb α (2 * m) (.upper 2) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) .extraQ := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, reachProb_succ_upper_zero,
    reachProb_succ_extraP, reachProb_succ_upper_one]
  ring

private theorem reachProb_two_mul_succ_upper_two (α : R) (m : ℕ) :
    reachProb α (2 * (m + 1)) (.upper 2) =
      α * (1 - α) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) (.upper 4) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper 2) +
        (1 - α) ^ 2 * reachProb α (2 * m) .extraQ := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, show (2 : ℕ) = 2 * 0 + 2 by decide,
    reachProb_succ_upper_even, reachProb_succ_upper_one, show (2 * 0 + 3 : ℕ) = 2 * 0 + 3 by rfl,
    reachProb_succ_upper_odd]
  ring

private theorem reachProb_two_mul_succ_upper_even_add_two (α : R) (m k : ℕ) :
    reachProb α (2 * (m + 1)) (.upper (2 * (k + 2))) =
      α * (1 - α) * reachProb α (2 * m) (.upper (2 * (k + 1))) +
        α * (1 - α) * reachProb α (2 * m) (.upper (2 * (k + 3))) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper (2 * (k + 2))) := by
  have h0 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have h1 : 2 * (k + 2) = 2 * (k + 1) + 2 := by omega
  rw [h0, h1, reachProb_succ_upper_even,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reachProb_succ_upper_odd]
  rw [show 2 * (k + 1) + 3 = 2 * (k + 1) + 3 by rfl, reachProb_succ_upper_odd]
  simp only [show 2 * k + 2 = 2 * (k + 1) by omega,
    show 2 * k + 4 = 2 * (k + 2) by omega,
    show 2 * (k + 1) + 2 = 2 * (k + 2) by omega,
    show 2 * (k + 1) + 4 = 2 * (k + 3) by omega]
  ring

private theorem reachProb_two_mul_succ_extraQ (α : R) (m : ℕ) :
    reachProb α (2 * (m + 1)) .extraQ =
      α * (1 - α) * reachProb α (2 * m) (.lower 1) +
        α ^ 2 * reachProb α (2 * m) .extraQ := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, reachProb_succ_extraQ, reachProb_succ_lower_zero]
  ring

private theorem reachProb_two_mul_succ_lower_one (α : R) (m : ℕ) :
    reachProb α (2 * (m + 1)) (.lower 1) =
      α * (1 - α) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) (.lower 3) +
        α * (1 - α) * reachProb α (2 * m) .extraQ +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.lower 1) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, reachProb_succ_lower_one,
    reachProb_succ_lower_zero, show (2 : ℕ) = 2 * 0 + 2 by decide, reachProb_succ_lower_even,
    reachProb_succ_extraP]
  ring

private theorem reachProb_two_mul_succ_lower_odd_succ (α : R) (m k : ℕ) :
    reachProb α (2 * (m + 1)) (.lower (2 * (k + 1) + 1)) =
      α * (1 - α) * reachProb α (2 * m) (.lower (2 * k + 1)) +
        α * (1 - α) * reachProb α (2 * m) (.lower (2 * (k + 2) + 1)) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.lower (2 * (k + 1) + 1)) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reachProb_succ_lower_odd,
    reachProb_succ_lower_even, show 2 * k + 4 = 2 * (k + 1) + 2 by omega,
    reachProb_succ_lower_even]
  simp only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
    show 2 * (k + 1) + 3 = 2 * (k + 2) + 1 by omega]
  ring

private theorem coeff_succ_C_mul_X_mul' (c : R) (φ : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.C c * PowerSeries.X * φ) =
      c * PowerSeries.coeff m φ := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private theorem coeff_succ_C_sum_sq_X_mul (α : R) (φ : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * φ) =
      (α ^ 2 + (1 - α) ^ 2) * PowerSeries.coeff m φ :=
  coeff_succ_C_mul_X_mul' _ φ m

/-- Formal double-step recursion for `evenUpperGF α (k + 2)`. -/
theorem evenUpperGF_add_two (α : R) (k : ℕ) : evenUpperGF α (k + 2) =
    PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α (k + 1) +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α (k + 3) +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * evenUpperGF α (k + 2) := by
  ext m
  rcases m with _ | m
  · simp [show 2 * (k + 2) = (2 * k + 3) + 1 by omega]
  · rw [coeff_evenUpperGF, map_add, map_add, coeff_succ_C_mul_X_mul',
      coeff_succ_C_mul_X_mul', coeff_succ_C_sum_sq_X_mul]
    simp only [coeff_evenUpperGF]
    exact reachProb_two_mul_succ_upper_even_add_two α m k

/-- Formal double-step recursion for `evenUpperGF α 1`. -/
theorem evenUpperGF_one (α : R) : evenUpperGF α 1 =
    PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α 0 +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α 2 +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * evenUpperGF α 1 +
      PowerSeries.C ((1 - α) ^ 2) * PowerSeries.X * evenExtraQGF α := by
  ext m
  rcases m with _ | m
  · simp [show (2 : ℕ) = 1 + 1 by decide]
  · rw [coeff_evenUpperGF, map_add, map_add, map_add, coeff_succ_C_mul_X_mul',
      coeff_succ_C_mul_X_mul', coeff_succ_C_sum_sq_X_mul, coeff_succ_C_mul_X_mul']
    simp only [coeff_evenUpperGF, coeff_evenExtraQGF]
    exact reachProb_two_mul_succ_upper_two α m

/-- Formal double-step recursion for `evenUpperGF α 0`. -/
theorem evenUpperGF_zero (α : R) : evenUpperGF α 0 =
    1 + PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α 1 +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * evenUpperGF α 0 +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenExtraQGF α := by
  ext m
  rcases m with _ | m
  · simp
  · rw [coeff_evenUpperGF, map_add, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right (fun h ↦ by omega), zero_add, coeff_succ_C_mul_X_mul', coeff_succ_C_sum_sq_X_mul,
      coeff_succ_C_mul_X_mul']
    simp only [coeff_evenUpperGF, coeff_evenExtraQGF]
    exact reachProb_two_mul_succ_upper_zero α m

/-- Formal double-step recursion for `evenExtraQGF α`. -/
theorem evenExtraQGF_eq (α : R) : evenExtraQGF α =
    PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenLowerGF α 0 +
      PowerSeries.C (α ^ 2) * PowerSeries.X * evenExtraQGF α := by
  ext m
  rcases m with _ | m
  · simp
  · rw [coeff_evenExtraQGF, map_add, coeff_succ_C_mul_X_mul',
      coeff_succ_C_mul_X_mul']
    simp only [coeff_evenLowerGF, coeff_evenExtraQGF]
    exact reachProb_two_mul_succ_extraQ α m

/-- Formal double-step recursion for `evenLowerGF α (k + 1)`. -/
theorem evenLowerGF_succ (α : R) (k : ℕ) : evenLowerGF α (k + 1) =
    PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenLowerGF α k +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenLowerGF α (k + 2) +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * evenLowerGF α (k + 1) := by
  ext m
  rcases m with _ | m
  · simp
  · rw [coeff_evenLowerGF, map_add, map_add, coeff_succ_C_mul_X_mul',
      coeff_succ_C_mul_X_mul', coeff_succ_C_sum_sq_X_mul]
    simp only [coeff_evenLowerGF]
    exact reachProb_two_mul_succ_lower_odd_succ α m k

/-- Formal double-step recursion for `evenLowerGF α 0`. -/
theorem evenLowerGF_zero (α : R) : evenLowerGF α 0 =
    PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenUpperGF α 0 +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenLowerGF α 1 +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X * evenExtraQGF α +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X * evenLowerGF α 0 := by
  ext m
  rcases m with _ | m
  · simp
  · rw [coeff_evenLowerGF, map_add, map_add, map_add, coeff_succ_C_mul_X_mul',
      coeff_succ_C_mul_X_mul', coeff_succ_C_mul_X_mul', coeff_succ_C_sum_sq_X_mul]
    simp only [coeff_evenUpperGF, coeff_evenLowerGF, coeff_evenExtraQGF]
    exact reachProb_two_mul_succ_lower_one α m

end DoubleGF

/-- Analytic double-step generating function `∑' m, reachProb α (2m) (.upper (2n)) * z ^ m`. -/
noncomputable def evenUpperEval (α z : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, reachProb α (2 * m) (.upper (2 * n)) * z ^ m

/-- Analytic double-step generating function `∑' m, reachProb α (2m) (.lower (2n+1)) * z ^ m`. -/
noncomputable def evenLowerEval (α z : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, reachProb α (2 * m) (.lower (2 * n + 1)) * z ^ m

/-- Analytic double-step generating function `∑' m, reachProb α (2m) .extraQ * z ^ m`. -/
noncomputable def evenExtraQEval (α z : ℝ) : ℝ :=
  ∑' m : ℕ, reachProb α (2 * m) .extraQ * z ^ m

/-- Explicit definition of `evenUpperEval`. -/
theorem evenUpperEval_def (α z : ℝ) (n : ℕ) :
    evenUpperEval α z n = ∑' m : ℕ, reachProb α (2 * m) (.upper (2 * n)) * z ^ m := by rfl

/-- Explicit definition of `evenLowerEval`. -/
theorem evenLowerEval_def (α z : ℝ) (n : ℕ) :
    evenLowerEval α z n = ∑' m : ℕ, reachProb α (2 * m) (.lower (2 * n + 1)) * z ^ m := by rfl

/-- Explicit definition of `evenExtraQEval`. -/
theorem evenExtraQEval_def (α z : ℝ) :
    evenExtraQEval α z = ∑' m : ℕ, reachProb α (2 * m) .extraQ * z ^ m := by rfl

/-- At `z = 0`, `evenUpperEval α 0 0 = 1`. -/
@[simp, grind =] theorem evenUpperEval_zero_zero (α : ℝ) : evenUpperEval α 0 0 = 1 := by
  rw [evenUpperEval_def, tsum_eq_single 0] <;> simp +contextual

/-- At `z = 0`, `evenUpperEval α 0 (n + 1) = 0`. -/
@[simp, grind =] theorem evenUpperEval_zero_succ (α : ℝ) (n : ℕ) :
    evenUpperEval α 0 (n + 1) = 0 := by
  rw [evenUpperEval_def, tsum_eq_single 0] <;>
    simp +contextual [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]

/-- At `z = 0`, `evenLowerEval α 0 n = 0`. -/
@[simp, grind =] theorem evenLowerEval_zero (α : ℝ) (n : ℕ) : evenLowerEval α 0 n = 0 := by
  rw [evenLowerEval_def, tsum_eq_single 0] <;> simp +contextual

/-- At `z = 0`, `evenExtraQEval α 0 = 0`. -/
@[simp, grind =] theorem evenExtraQEval_zero (α : ℝ) : evenExtraQEval α 0 = 0 := by
  rw [evenExtraQEval_def, tsum_eq_single 0] <;> simp +contextual

/-- Summability of the even-step series `reachProb α (2 * m) s * z ^ m` for `α ∈ [0, 1]`,
`|z| < 1`. -/
theorem summable_reachProb_two_mul_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : Summable (fun m : ℕ ↦ reachProb α (2 * m) s * z ^ m) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg z) hz)).of_norm
  rw [abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 (2 * m) s)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) m) (reachProb_le_one hα0 hα1 (2 * m) s)

private theorem tsum_two_mul_eq_tsum_of_odd_zero {f : ℕ → ℝ} (hodd : ∀ m, f (2 * m + 1) = 0) :
    (∑' m : ℕ, f (2 * m)) = ∑' k : ℕ, f k := by
  refine Function.Injective.tsum_eq (fun _ _ h ↦ by omega) (fun k hk ↦ ?_)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by omega⟩
  · exfalso; exact hk (hodd m)

/-- Exact bridge from Section 2 `upperEval α z (2 * n)` to `evenUpperEval α (z ^ 2) n`. -/
theorem upperEval_two_mul_eq_evenUpperEval (α z : ℝ) (n : ℕ) :
    upperEval α z (2 * n) = evenUpperEval α (z ^ 2) n := by
  rw [upperEval_def, evenUpperEval_def]
  symm
  refine (tsum_congr fun m ↦ ?_).trans (tsum_two_mul_eq_tsum_of_odd_zero fun m ↦ ?_)
  · rw [← pow_mul, mul_comm 2 m]
  · simp [reachProb_odd_upper_even]

/-- Exact bridge from Section 2 `lowerEval α z (2 * n + 1)` to `evenLowerEval α (z ^ 2) n`. -/
theorem lowerEval_two_mul_succ_eq_evenLowerEval (α z : ℝ) (n : ℕ) :
    lowerEval α z (2 * n + 1) = evenLowerEval α (z ^ 2) n := by
  rw [lowerEval_def, evenLowerEval_def]
  symm
  refine (tsum_congr fun m ↦ ?_).trans (tsum_two_mul_eq_tsum_of_odd_zero fun m ↦ ?_)
  · rw [← pow_mul, mul_comm 2 m]
  · simp [reachProb_odd_lower_odd]

/-- Exact bridge from Section 2 `extraQEval α z` to `evenExtraQEval α (z ^ 2)`. -/
theorem extraQEval_eq_evenExtraQEval (α z : ℝ) :
    extraQEval α z = evenExtraQEval α (z ^ 2) := by
  rw [extraQEval_def, evenExtraQEval_def]
  symm
  refine (tsum_congr fun m ↦ ?_).trans (tsum_two_mul_eq_tsum_of_odd_zero fun m ↦ ?_)
  · rw [← pow_mul, mul_comm 2 m]
  · rw [reachProb_odd_extraQ, zero_mul]

/-- Absolute summability of `evenUpperEval α z` across `n : ℕ` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_abs_evenUpperEval {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ |evenUpperEval α z n|) := by
  have hz_abs : 0 ≤ |z| := abs_nonneg z
  have hsqrt : |Real.sqrt (|z|)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hz)
  have hcomp := (summable_abs_upperEval hα0 hα1 hsqrt).comp_injective
    (fun _ _ h ↦ by dsimp at h; omega : Function.Injective (fun n : ℕ ↦ 2 * n))
  have hle : ∀ n : ℕ, |evenUpperEval α z n| ≤ |evenUpperEval α |z| n| := fun n ↦ by
    rw [evenUpperEval_def, evenUpperEval_def]
    have hnorm : Summable (fun m : ℕ ↦ ‖reachProb α (2 * m) (.upper (2 * n)) * z ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (abs_nonneg z) hz)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 _ _)]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) m) (reachProb_le_one hα0 hα1 _ _)
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm).trans ?_
    rw [abs_of_nonneg (tsum_nonneg fun m ↦ mul_nonneg (reachProb_nonneg hα0 hα1 _ _)
      (pow_nonneg (abs_nonneg z) m))]
    exact le_of_eq (tsum_congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 _ _)])
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle ?_
  have hsq : Real.sqrt (|z|) ^ 2 = |z| := Real.sq_sqrt hz_abs
  refine hcomp.congr fun n ↦ ?_
  change |upperEval α (Real.sqrt (|z|)) (2 * n)| = |evenUpperEval α |z| n|
  rw [upperEval_two_mul_eq_evenUpperEval, hsq]

/-- Absolute summability of `evenLowerEval α z` across `n : ℕ` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_abs_evenLowerEval {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ |evenLowerEval α z n|) := by
  have hz_abs : 0 ≤ |z| := abs_nonneg z
  have hsqrt : |Real.sqrt (|z|)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hz)
  have hcomp := (summable_abs_lowerEval hα0 hα1 hsqrt).comp_injective
    (fun _ _ h ↦ by dsimp at h; omega : Function.Injective (fun n : ℕ ↦ 2 * n + 1))
  have hle : ∀ n : ℕ, |evenLowerEval α z n| ≤ |evenLowerEval α |z| n| := fun n ↦ by
    rw [evenLowerEval_def, evenLowerEval_def]
    have hnorm : Summable (fun m : ℕ ↦ ‖reachProb α (2 * m) (.lower (2 * n + 1)) * z ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (abs_nonneg z) hz)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 _ _)]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) m) (reachProb_le_one hα0 hα1 _ _)
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm).trans ?_
    rw [abs_of_nonneg (tsum_nonneg fun m ↦ mul_nonneg (reachProb_nonneg hα0 hα1 _ _)
      (pow_nonneg (abs_nonneg z) m))]
    exact le_of_eq (tsum_congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 _ _)])
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle ?_
  have hsq : Real.sqrt (|z|) ^ 2 = |z| := Real.sq_sqrt hz_abs
  refine hcomp.congr fun n ↦ ?_
  change |lowerEval α (Real.sqrt (|z|)) (2 * n + 1)| = |evenLowerEval α |z| n|
  rw [lowerEval_two_mul_succ_eq_evenLowerEval, hsq]

private theorem tsum_two_mul_eq_zero_add {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : (∑' m : ℕ, reachProb α (2 * m) s * z ^ m) =
      reachProb α 0 s + z * ∑' m : ℕ, reachProb α (2 * (m + 1)) s * z ^ m := by
  rw [(summable_reachProb_two_mul_pow hα0 hα1 hz s).tsum_eq_zero_add, pow_zero, mul_one,
    ← tsum_mul_left]
  exact congrArg (reachProb α 0 s + ·) (tsum_congr fun m ↦ by rw [pow_succ]; ring)

private theorem tsum_two_step_even {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (c₁ c₂ : ℝ) (s₁ s₂ : KbhState) :
    (∑' m : ℕ, (c₁ * reachProb α (2 * m) s₁ + c₂ * reachProb α (2 * m) s₂) * z ^ m) =
      c₁ * (∑' m : ℕ, reachProb α (2 * m) s₁ * z ^ m) +
        c₂ * ∑' m : ℕ, reachProb α (2 * m) s₂ * z ^ m := by
  have h1 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₁).mul_left c₁
  have h2 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₂).mul_left c₂
  simp_rw [add_mul, mul_assoc]
  rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left]

private theorem tsum_three_step_even {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (c₁ c₂ c₃ : ℝ) (s₁ s₂ s₃ : KbhState) :
    (∑' m : ℕ, (c₁ * reachProb α (2 * m) s₁ + c₂ * reachProb α (2 * m) s₂ +
        c₃ * reachProb α (2 * m) s₃) * z ^ m) =
      c₁ * (∑' m : ℕ, reachProb α (2 * m) s₁ * z ^ m) +
        c₂ * (∑' m : ℕ, reachProb α (2 * m) s₂ * z ^ m) +
        c₃ * ∑' m : ℕ, reachProb α (2 * m) s₃ * z ^ m := by
  have h1 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₁).mul_left c₁
  have h2 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₂).mul_left c₂
  have h3 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₃).mul_left c₃
  simp_rw [add_mul, mul_assoc]
  rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left]

private theorem tsum_four_step_even {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (c₁ c₂ c₃ c₄ : ℝ) (s₁ s₂ s₃ s₄ : KbhState) :
    (∑' m : ℕ, (c₁ * reachProb α (2 * m) s₁ + c₂ * reachProb α (2 * m) s₂ +
        c₃ * reachProb α (2 * m) s₃ + c₄ * reachProb α (2 * m) s₄) * z ^ m) =
      c₁ * (∑' m : ℕ, reachProb α (2 * m) s₁ * z ^ m) +
        c₂ * (∑' m : ℕ, reachProb α (2 * m) s₂ * z ^ m) +
        c₃ * (∑' m : ℕ, reachProb α (2 * m) s₃ * z ^ m) +
        c₄ * ∑' m : ℕ, reachProb α (2 * m) s₄ * z ^ m := by
  have h1 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₁).mul_left c₁
  have h2 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₂).mul_left c₂
  have h3 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₃).mul_left c₃
  have h4 := (summable_reachProb_two_mul_pow hα0 hα1 hz s₄).mul_left c₄
  simp_rw [add_mul, mul_assoc]
  rw [Summable.tsum_add ((h1.add h2).add h3) h4, Summable.tsum_add (h1.add h2) h3,
    Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]

/-- Analytic double-step recursion for `evenExtraQEval` (before solving for `f_Q`). -/
theorem evenExtraQEval_eq_add {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    evenExtraQEval α z =
      z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenExtraQEval α z := by
  have h0 : evenExtraQEval α z =
      reachProb α 0 .extraQ + z * ∑' m : ℕ, reachProb α (2 * (m + 1)) .extraQ * z ^ m := by
    rw [evenExtraQEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz .extraQ
  conv_lhs => rw [h0]
  rw [reachProb_zero_extraQ, zero_add]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) .extraQ * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.lower 1) +
        α ^ 2 * reachProb α (2 * m) .extraQ) * z ^ m :=
    tsum_congr fun m ↦ by rw [reachProb_two_mul_succ_extraQ]
  rw [hrew, tsum_two_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower 1) * z ^ m) = evenLowerEval α z 0 by
    simp [evenLowerEval_def]]
  rw [← evenExtraQEval_def]
  ring

/-- Helper: `1 - z * α^2 ≠ 0` when `α ∈ [0, 1]` and `|z| < 1`. -/
theorem one_sub_mul_sq_ne_zero {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    1 - z * α ^ 2 ≠ 0 := by
  have h1 : |z * α ^ 2| < 1 := by
    rw [abs_mul, abs_sq]
    have ha2 : α ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg z, sq_nonneg α]
  linarith [abs_lt.mp h1]

/-- Closed analytic expression for `evenExtraQEval α z`. -/
theorem evenExtraQEval_eq {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    evenExtraQEval α z = z * α * (1 - α) * evenLowerEval α z 0 / (1 - z * α ^ 2) := by
  have hne : 1 - z * α ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα0 hα1 hz
  rw [eq_div_iff hne]
  linarith [evenExtraQEval_eq_add hα0 hα1 hz]

/-- Analytic double-step recursion for `evenUpperEval α z (k + 2)`. -/
theorem evenUpperEval_add_two {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    evenUpperEval α z (k + 2) =
      z * α * (1 - α) * evenUpperEval α z (k + 1) +
        z * α * (1 - α) * evenUpperEval α z (k + 3) +
        z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z (k + 2) := by
  have h0 : evenUpperEval α z (k + 2) =
      reachProb α 0 (.upper (2 * (k + 2))) +
        z * ∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper (2 * (k + 2))) * z ^ m := by
    rw [evenUpperEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz (.upper (2 * (k + 2)))
  conv_lhs => rw [h0]
  simp only [show 2 * (k + 2) = (2 * k + 3) + 1 by omega, reachProb_zero_upper_succ, zero_add]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper (2 * k + 3 + 1)) * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.upper (2 * (k + 1))) +
        α * (1 - α) * reachProb α (2 * m) (.upper (2 * (k + 3))) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper (2 * (k + 2)))) * z ^ m :=
    tsum_congr fun m ↦ by
      rw [show 2 * k + 3 + 1 = 2 * (k + 2) by omega,
        reachProb_two_mul_succ_upper_even_add_two]
  rw [hrew, tsum_three_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper (2 * (k + 1))) * z ^ m) =
    evenUpperEval α z (k + 1) by simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper (2 * (k + 3))) * z ^ m) =
    evenUpperEval α z (k + 3) by simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper (2 * (k + 2))) * z ^ m) =
    evenUpperEval α z (k + 2) by simp [evenUpperEval_def]]
  ring

/-- Analytic double-step recursion for `evenUpperEval α z 1`. -/
theorem evenUpperEval_one {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    evenUpperEval α z 1 =
      z * α * (1 - α) * evenUpperEval α z 0 +
        z * α * (1 - α) * evenUpperEval α z 2 +
        z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 1 +
        z * (1 - α) ^ 2 * evenExtraQEval α z := by
  have h0 : evenUpperEval α z 1 =
      reachProb α 0 (.upper 2) +
        z * ∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper 2) * z ^ m := by
    rw [evenUpperEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz (.upper 2)
  conv_lhs => rw [h0]
  simp only [show (2 : ℕ) = 1 + 1 by decide, reachProb_zero_upper_succ, zero_add]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper (1 + 1)) * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) (.upper 4) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper 2) +
        (1 - α) ^ 2 * reachProb α (2 * m) .extraQ) * z ^ m :=
    tsum_congr fun m ↦ by rw [show (1 + 1 : ℕ) = 2 by decide, reachProb_two_mul_succ_upper_two]
  rw [hrew, tsum_four_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 0) * z ^ m) = evenUpperEval α z 0 by
    simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 4) * z ^ m) = evenUpperEval α z 2 by
    simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 2) * z ^ m) = evenUpperEval α z 1 by
    simp [evenUpperEval_def]]
  rw [← evenExtraQEval_def]
  ring

/-- Analytic double-step recursion for `evenUpperEval α z 0`. -/
theorem evenUpperEval_zero {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    evenUpperEval α z 0 =
      1 + z * α * (1 - α) * evenUpperEval α z 1 +
        z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0 +
        z * α * (1 - α) * evenExtraQEval α z := by
  have h0 : evenUpperEval α z 0 =
      reachProb α 0 (.upper 0) +
        z * ∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper 0) * z ^ m := by
    rw [evenUpperEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz (.upper 0)
  conv_lhs => rw [h0]
  rw [reachProb_zero_upper_zero]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) (.upper 0) * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.upper 2) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) .extraQ) * z ^ m :=
    tsum_congr fun m ↦ by rw [reachProb_two_mul_succ_upper_zero]
  rw [hrew, tsum_three_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 2) * z ^ m) = evenUpperEval α z 1 by
    simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 0) * z ^ m) = evenUpperEval α z 0 by
    simp [evenUpperEval_def]]
  rw [← evenExtraQEval_def]
  ring

/-- Analytic double-step recursion for `evenLowerEval α z (k + 1)`. -/
theorem evenLowerEval_succ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    evenLowerEval α z (k + 1) =
      z * α * (1 - α) * evenLowerEval α z k +
        z * α * (1 - α) * evenLowerEval α z (k + 2) +
        z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z (k + 1) := by
  have h0 : evenLowerEval α z (k + 1) =
      reachProb α 0 (.lower (2 * (k + 1) + 1)) +
        z * ∑' m : ℕ, reachProb α (2 * (m + 1)) (.lower (2 * (k + 1) + 1)) * z ^ m := by
    rw [evenLowerEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz (.lower (2 * (k + 1) + 1))
  conv_lhs => rw [h0]
  rw [reachProb_zero_lower, zero_add]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) (.lower (2 * (k + 1) + 1)) * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.lower (2 * k + 1)) +
        α * (1 - α) * reachProb α (2 * m) (.lower (2 * (k + 2) + 1)) +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.lower (2 * (k + 1) + 1))) * z ^ m :=
    tsum_congr fun m ↦ by rw [reachProb_two_mul_succ_lower_odd_succ]
  rw [hrew, tsum_three_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower (2 * k + 1)) * z ^ m) =
    evenLowerEval α z k by simp [evenLowerEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower (2 * (k + 2) + 1)) * z ^ m) =
    evenLowerEval α z (k + 2) by simp [evenLowerEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower (2 * (k + 1) + 1)) * z ^ m) =
    evenLowerEval α z (k + 1) by simp [evenLowerEval_def]]
  ring

/-- Analytic double-step recursion for `evenLowerEval α z 0`. -/
theorem evenLowerEval_zero_eq {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    evenLowerEval α z 0 =
      z * α * (1 - α) * evenUpperEval α z 0 +
        z * α * (1 - α) * evenLowerEval α z 1 +
        z * α * (1 - α) * evenExtraQEval α z +
        z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z 0 := by
  have h0 : evenLowerEval α z 0 =
      reachProb α 0 (.lower 1) +
        z * ∑' m : ℕ, reachProb α (2 * (m + 1)) (.lower 1) * z ^ m := by
    rw [evenLowerEval_def]
    exact tsum_two_mul_eq_zero_add hα0 hα1 hz (.lower 1)
  conv_lhs => rw [h0]
  rw [reachProb_zero_lower, zero_add]
  have hrew : (∑' m : ℕ, reachProb α (2 * (m + 1)) (.lower 1) * z ^ m) =
      ∑' m : ℕ, (α * (1 - α) * reachProb α (2 * m) (.upper 0) +
        α * (1 - α) * reachProb α (2 * m) (.lower 3) +
        α * (1 - α) * reachProb α (2 * m) .extraQ +
        (α ^ 2 + (1 - α) ^ 2) * reachProb α (2 * m) (.lower 1)) * z ^ m :=
    tsum_congr fun m ↦ by rw [reachProb_two_mul_succ_lower_one]
  rw [hrew, tsum_four_step_even hα0 hα1 hz]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.upper 0) * z ^ m) = evenUpperEval α z 0 by
    simp [evenUpperEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower 1) * z ^ m) = evenLowerEval α z 0 by
    simp [evenLowerEval_def]]
  rw [show (∑' m : ℕ, reachProb α (2 * m) (.lower 3) * z ^ m) = evenLowerEval α z 1 by
    simp [evenLowerEval_def]]
  rw [← evenExtraQEval_def]
  ring


end Papers.arxiv_2111_02181
