module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.DiscountedDP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Elimination of Sense-Only Action and Three-Action Dynamic Programming

Formalization of Lemma 2 (Eq. (18)) and the reduced three-action
dynamic program (Eqs. (19)–(22)) from Section III and Appendix D of
`arXiv:2108.06007v1`.

## Main declarations

- **Three-action DP operators (Eqs. (19)–(22))**:
  `qVal3Ext`, `dpVal3Ext`, `dpPolicy3Ext`, `qVal3`, `dpVal3`, `dpPolicy3`, `optDiscVal3Ext`,
  `optDiscVal3`, `optDiscPolicy3Ext`, `optDiscPolicy3`.
- **Monotonicity of three-action DP values (Eqs. (16)–(17))**:
  `dpVal3Ext_mono_j`, `dpVal3Ext_mono_i`, `optDiscVal3Ext_mono_j`, `optDiscVal3Ext_mono_i`.
- **Action elimination and equivalence (Lemma 2)**:
  `dpValExt_eq_dpVal3Ext`, `tendsto_dpVal3Ext`, `optDiscValExt_eq_optDiscVal3Ext`,
  `optDiscVal_eq_optDiscVal3`, `optDiscVal3Ext_bellman`, `optDiscVal3_bellman`,
  `optDiscPolicy_eq_toAction`, `optDiscPolicy_ne_senseOnly`, `bellman_optimal_ne_senseOnly`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section III,
Lemma 2, and Eqs. (18)–(22)):

- **Lemma 2 (Eq. (18))**:
  `optDiscPolicy_ne_senseOnly`, `bellman_optimal_ne_senseOnly`.
- **Reduced 3-action DP (Eqs. (19)–(22))**:
  `dpVal3Ext`, `qVal3Ext`, `dpPolicy3Ext`, `optDiscVal3Ext_bellman`, `optDiscPolicy_eq_toAction`.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Three-Action Dynamic Programming Operators (Eqs. (19)–(22)) -/

/-- One-step 3-action Q-value on `ℕ × ℕ` (Eqs. (20)–(22)). -/
@[expose]
def qVal3Ext (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    ReducedAction → ℝ
  | .sleep => (j : ℝ) + α * V (i + 1) (j + 1)
  | .retransmit => (j : ℝ) + params.ω * params.eT +
      α * params.p * V (i + 1) (j + 1) + α * (1 - params.p) * V (i + 1) (i + 1)
  | .senseTransmit => (j : ℝ) + params.ω * (params.eT + params.eS) +
      α * params.p * V 1 (j + 1) + α * (1 - params.p) * V 1 1

@[simp, grind =]
theorem qVal3Ext_sleep (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal3Ext params α V i j .sleep = (j : ℝ) + α * V (i + 1) (j + 1) := rfl

@[simp, grind =]
theorem qVal3Ext_retransmit (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal3Ext params α V i j .retransmit = (j : ℝ) + params.ω * params.eT +
      α * params.p * V (i + 1) (j + 1) + α * (1 - params.p) * V (i + 1) (i + 1) := rfl

@[simp, grind =]
theorem qVal3Ext_senseTransmit (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal3Ext params α V i j .senseTransmit = (j : ℝ) + params.ω * (params.eT + params.eS) +
      α * params.p * V 1 (j + 1) + α * (1 - params.p) * V 1 1 := rfl

/-- `qVal4Ext` agrees with `qVal3Ext` on `ReducedAction`. -/
theorem qVal4Ext_toAction (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ)
    (u : ReducedAction) :
    qVal4Ext params α V i j u.toAction = qVal3Ext params α V i j u := by
  cases u with
  | sleep => rw [ReducedAction.toAction_sleep, qVal4Ext_sleep params, qVal3Ext_sleep]
  | retransmit =>
    rw [ReducedAction.toAction_retransmit, qVal4Ext_retransmit params, qVal3Ext_retransmit]
  | senseTransmit =>
    rw [ReducedAction.toAction_senseTransmit, qVal4Ext_senseTransmit params, qVal3Ext_senseTransmit]

/-- Finite-horizon 3-action DP value function `J_n(i, j)` on `ℕ × ℕ` (Eq. (19)). -/
@[expose]
noncomputable def dpVal3Ext (params : StatusUpdateParams) (α : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, i, j =>
    let q := qVal3Ext params α (dpVal3Ext params α n) i j
    q (argMin3 q)

@[simp, grind =]
theorem dpVal3Ext_zero (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    dpVal3Ext params α 0 i j = 0 := rfl

/-- Finite-horizon 3-action greedy policy `μ_n(i, j)` (Eq. (23)). -/
@[expose]
noncomputable def dpPolicy3Ext (params : StatusUpdateParams) (α : ℝ) (n i j : ℕ) :
    ReducedAction :=
  argMin3 (qVal3Ext params α (dpVal3Ext params α n) i j)

/-- One-step recursion for `dpVal3Ext`. -/
theorem dpVal3Ext_succ (params : StatusUpdateParams) (α : ℝ) (n i j : ℕ) :
    dpVal3Ext params α (n + 1) i j =
      qVal3Ext params α (dpVal3Ext params α n) i j (dpPolicy3Ext params α n i j) := rfl

/-- Action upper bound for `dpVal3Ext`. -/
theorem dpVal3Ext_succ_le (params : StatusUpdateParams) (α : ℝ) (n i j : ℕ)
    (u : ReducedAction) :
    dpVal3Ext params α (n + 1) i j ≤ qVal3Ext params α (dpVal3Ext params α n) i j u :=
  argMin3_le (qVal3Ext params α (dpVal3Ext params α n) i j) u

/-- One-step 3-action Q-value on `AoIState`. -/
noncomputable def qVal3 (params : StatusUpdateParams) (α : ℝ) (V : AoIState → ℝ)
    (x : AoIState) (u : ReducedAction) : ℝ :=
  qVal4 params α V x u.toAction

/-- Finite-horizon 3-action DP value function on `AoIState`. -/
noncomputable def dpVal3 (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState) : ℝ :=
  dpVal3Ext params α n x.aoiT x.aoiR

/-- Finite-horizon 3-action greedy policy on `AoIState`. -/
noncomputable def dpPolicy3 (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState) :
    ReducedAction :=
  dpPolicy3Ext params α n x.aoiT x.aoiR

/-- Infinite-horizon 3-action optimal value function on `ℕ × ℕ`. -/
@[expose]
noncomputable def optDiscVal3Ext (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ dpVal3Ext params α n i j)

theorem optDiscVal3Ext_def (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    optDiscVal3Ext params α i j =
      Filter.limUnder Filter.atTop (fun n ↦ dpVal3Ext params α n i j) := rfl

/-- Infinite-horizon 3-action optimal value function on `AoIState`. -/
@[expose]
noncomputable def optDiscVal3 (params : StatusUpdateParams) (α : ℝ) (x : AoIState) : ℝ :=
  optDiscVal3Ext params α x.aoiT x.aoiR

theorem optDiscVal3_def (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    optDiscVal3 params α x = optDiscVal3Ext params α x.aoiT x.aoiR := rfl

/-- Infinite-horizon 3-action optimal stationary deterministic policy `μ_α(i, j)`. -/
@[expose]
noncomputable def optDiscPolicy3Ext (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    ReducedAction :=
  argMin3 (qVal3Ext params α (optDiscVal3Ext params α) i j)

theorem optDiscPolicy3Ext_def (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    optDiscPolicy3Ext params α i j =
      argMin3 (qVal3Ext params α (optDiscVal3Ext params α) i j) := rfl

/-- Infinite-horizon 3-action optimal stationary deterministic policy on `AoIState`. -/
@[expose]
noncomputable def optDiscPolicy3 (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    ReducedAction :=
  optDiscPolicy3Ext params α x.aoiT x.aoiR

theorem optDiscPolicy3_def (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    optDiscPolicy3 params α x = optDiscPolicy3Ext params α x.aoiT x.aoiR := rfl

/-! ### Monotonicity of Three-Action DP Value Functions -/

private lemma dpVal3Ext_one (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    dpVal3Ext params α 1 i j = (j : ℝ) := by
  have hle : dpVal3Ext params α 1 i j ≤ (j : ℝ) := by
    simpa using dpVal3Ext_succ_le params α 0 i j .sleep
  have hge : (j : ℝ) ≤ dpVal3Ext params α 1 i j := by
    have hωS : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
    have hωT : 0 ≤ params.ω * params.eT := mul_nonneg params.hω.le params.heT.le
    rw [dpVal3Ext_succ]
    cases dpPolicy3Ext params α 0 i j <;>
      simp <;>
      linarith [Nat.cast_nonneg (α := ℝ) j]
  exact le_antisymm hle hge

/-- Monotonicity of 3-action DP values in `j` (Eq. (16)). -/
theorem dpVal3Ext_mono_j (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    1 ≤ dpVal3Ext params α n i (j + 1) - dpVal3Ext params α n i j := by
  induction n, hn using Nat.le_induction generalizing i j with
  | base =>
    rw [dpVal3Ext_one, dpVal3Ext_one]
    push_cast
    linarith
  | succ k hk ih =>
    have hnonneg : ∀ a b, dpVal3Ext params α k a b ≤ dpVal3Ext params α k a (b + 1) := by
      intro a b
      linarith [ih a b]
    rw [dpVal3Ext_succ]
    have hp0 := params.hp0.le
    cases hu : dpPolicy3Ext params α k i (j + 1) with
    | sleep =>
      have hle := dpVal3Ext_succ_le params α k i j .sleep
      simp only [qVal3Ext_sleep] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg (i + 1) (j + 1)) hα0]
    | retransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .retransmit
      simp only [qVal3Ext_retransmit] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg (i + 1) (j + 1)) (mul_nonneg hα0 hp0)]
    | senseTransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .senseTransmit
      simp only [qVal3Ext_senseTransmit] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg 1 (j + 1)) (mul_nonneg hα0 hp0)]

/-- Monotonicity of 3-action DP values in `i` (Eq. (17)). -/
theorem dpVal3Ext_mono_i (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    (n i j : ℕ) :
    0 ≤ dpVal3Ext params α n (i + 1) j - dpVal3Ext params α n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ k ih =>
    have hmono_i : ∀ a b, dpVal3Ext params α k a b ≤ dpVal3Ext params α k (a + 1) b := by
      intro a b
      linarith [ih a b]
    rw [dpVal3Ext_succ]
    have hp0 := params.hp0.le
    have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
    cases hu : dpPolicy3Ext params α k (i + 1) j with
    | sleep =>
      have hle := dpVal3Ext_succ_le params α k i j .sleep
      simp only [qVal3Ext_sleep] at hle ⊢
      linarith [mul_le_mul_of_nonneg_left (hmono_i (i + 1) (j + 1)) hα0]
    | retransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .retransmit
      simp only [qVal3Ext_retransmit] at hle ⊢
      have h1 := mul_le_mul_of_nonneg_left (hmono_i (i + 1) (j + 1)) (mul_nonneg hα0 hp0)
      have h2 : dpVal3Ext params α k (i + 1) (i + 1) ≤ dpVal3Ext params α k (i + 2) (i + 2) := by
        rcases k with _ | m
        · simp
        · have hj : dpVal3Ext params α (m + 1) (i + 2) (i + 1) ≤
              dpVal3Ext params α (m + 1) (i + 2) (i + 2) := by
            linarith [dpVal3Ext_mono_j params hα0 (Nat.succ_pos m) (i + 2) (i + 1)]
          exact (hmono_i (i + 1) (i + 1)).trans hj
      linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hp1)]
    | senseTransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .senseTransmit
      simp only [qVal3Ext_senseTransmit] at hle ⊢
      linarith

/-! ### Elimination of `senseOnly` (Lemma 2, Eq. (18)) and Equivalence -/

private lemma dpVal3Ext_le_one_add_sense (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    dpVal3Ext params α n i j ≤ dpVal3Ext params α n 1 j + params.ω * params.eS := by
  induction n, hn using Nat.le_induction generalizing i j with
  | base =>
    rw [dpVal3Ext_one, dpVal3Ext_one]
    linarith [mul_nonneg params.hω.le params.heS]
  | succ k hk ih =>
    have hp0 := params.hp0.le
    have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
    have hes : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
    rw [dpVal3Ext_succ, dpVal3Ext_succ]
    cases hu : dpPolicy3Ext params α k 1 j with
    | sleep =>
      have hle := dpVal3Ext_succ_le params α k i j .sleep
      rw [dpVal3Ext_succ] at hle
      simp only [qVal3Ext_sleep] at hle ⊢
      have h1 : dpVal3Ext params α k (i + 1) (j + 1) ≤
          dpVal3Ext params α k 1 (j + 1) + params.ω * params.eS := ih (i + 1) (j + 1)
      have h2 : dpVal3Ext params α k 1 (j + 1) ≤ dpVal3Ext params α k 2 (j + 1) := by
        linarith [dpVal3Ext_mono_i params hα0 k 1 (j + 1)]
      have h3 : α * (params.ω * params.eS) ≤ params.ω * params.eS := by nlinarith
      nlinarith
    | retransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .senseTransmit
      rw [dpVal3Ext_succ] at hle
      simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit] at hle ⊢
      have h1 : dpVal3Ext params α k 1 (j + 1) ≤ dpVal3Ext params α k 2 (j + 1) := by
        linarith [dpVal3Ext_mono_i params hα0 k 1 (j + 1)]
      have h2 : dpVal3Ext params α k 1 1 ≤ dpVal3Ext params α k 2 2 := by
        have ha : dpVal3Ext params α k 1 1 ≤ dpVal3Ext params α k 2 1 := by
          linarith [dpVal3Ext_mono_i params hα0 k 1 1]
        have hb : dpVal3Ext params α k 2 1 ≤ dpVal3Ext params α k 2 2 := by
          linarith [dpVal3Ext_mono_j params hα0 hk 2 1]
        exact ha.trans hb
      have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0 hp0)
      have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hp1)
      linarith
    | senseTransmit =>
      have hle := dpVal3Ext_succ_le params α k i j .senseTransmit
      rw [dpVal3Ext_succ] at hle
      simp only [qVal3Ext_senseTransmit] at hle ⊢
      linarith

private lemma dpVal3Ext_add_sense_le_senseOnly (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n i j : ℕ) :
    dpVal3Ext params α (n + 1) i j + (1 - α) * params.ω * params.eS ≤
      qVal4Ext params α (dpVal3Ext params α n) i j .senseOnly := by
  simp only [qVal4Ext_senseOnly]
  rcases n with _ | m
  · rw [dpVal3Ext_one]
    simp only [dpVal3Ext_zero, mul_zero, add_zero]
    have hes : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
    nlinarith
  · have hle : dpVal3Ext params α (m + 2) i j ≤
        (j : ℝ) + α * dpVal3Ext params α (m + 1) (i + 1) (j + 1) := by
      simpa only [qVal3Ext_sleep] using dpVal3Ext_succ_le params α (m + 1) i j .sleep
    have hsub := dpVal3Ext_le_one_add_sense params hα0 hα1 (Nat.succ_pos m) (i + 1) (j + 1)
    nlinarith

/-- Finite-horizon 4-action and 3-action DP value functions agree identically on `ℕ × ℕ`. -/
theorem dpValExt_eq_dpVal3Ext (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n i j : ℕ) :
    dpValExt params α n i j = dpVal3Ext params α n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ m ih =>
    have hq : qVal4Ext params α (dpValExt params α m) i j =
        qVal4Ext params α (dpVal3Ext params α m) i j := by
      ext u
      cases u <;> simp [ih]
    have hsense : qVal4Ext params α (dpVal3Ext params α m) i j
        (dpPolicy3Ext params α m i j).toAction ≤
        qVal4Ext params α (dpVal3Ext params α m) i j .senseOnly := by
      rw [qVal4Ext_toAction, ← dpVal3Ext_succ]
      have h1 := dpVal3Ext_add_sense_le_senseOnly params hα0 hα1 m i j
      have h2 : 0 ≤ (1 - α) * params.ω * params.eS :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) params.hω.le) params.heS
      linarith
    have harg : argMin4 (qVal4Ext params α (dpVal3Ext params α m) i j) =
        (dpPolicy3Ext params α m i j).toAction :=
      argMin4_eq_toAction (qVal4Ext params α (dpVal3Ext params α m) i j)
        (qVal3Ext params α (dpVal3Ext params α m) i j)
        (qVal4Ext_toAction params α (dpVal3Ext params α m) i j) hsense
    rw [dpValExt_succ, hq, harg, qVal4Ext_toAction, dpVal3Ext_succ]

/-- Finite-horizon 3-action DP value iteration converges to `optDiscVal3Ext`. -/
theorem tendsto_dpVal3Ext (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    Filter.Tendsto (fun n ↦ dpVal3Ext params α n i j) Filter.atTop
      (nhds (optDiscVal3Ext params α i j)) := by
  have heq : (fun n ↦ dpVal3Ext params α n i j) = fun n ↦ dpValExt params α n i j := by
    ext n
    exact (dpValExt_eq_dpVal3Ext params hα0 hα1.le n i j).symm
  have hlim : optDiscVal3Ext params α i j = optDiscValExt params α i j := by
    rw [optDiscVal3Ext_def, optDiscValExt_def, heq]
  rw [heq, hlim]
  exact tendsto_dpValExt params hα0 hα1 i j

/-- Infinite-horizon 4-action and 3-action optimal value functions agree on `ℕ × ℕ`. -/
theorem optDiscValExt_eq_optDiscVal3Ext (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscValExt params α i j = optDiscVal3Ext params α i j := by
  have heq : (fun n ↦ dpVal3Ext params α n i j) = fun n ↦ dpValExt params α n i j := by
    ext n
    exact (dpValExt_eq_dpVal3Ext params hα0 hα1.le n i j).symm
  rw [optDiscValExt_def, optDiscVal3Ext_def, heq]

/-- Infinite-horizon 4-action and 3-action optimal value functions agree on `AoIState`. -/
theorem optDiscVal_eq_optDiscVal3 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    optDiscVal params α x = optDiscVal3 params α x :=
  optDiscValExt_eq_optDiscVal3Ext params hα0 hα1 x.aoiT x.aoiR

/-- Infinite-horizon monotonicity of 3-action optimal values in `j` (Lemma 1). -/
theorem optDiscVal3Ext_mono_j (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    1 ≤ optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j := by
  rw [← optDiscValExt_eq_optDiscVal3Ext params hα0 hα1,
    ← optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
  exact optDiscValExt_mono_j params hα0 hα1 i j

/-- Infinite-horizon monotonicity of 3-action optimal values in `i` (Lemma 1). -/
theorem optDiscVal3Ext_mono_i (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    0 ≤ optDiscVal3Ext params α (i + 1) j - optDiscVal3Ext params α i j := by
  rw [← optDiscValExt_eq_optDiscVal3Ext params hα0 hα1,
    ← optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
  exact optDiscValExt_mono_i params hα0 hα1 i j

private lemma optDiscVal3Ext_le_one_add_sense (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscVal3Ext params α i j ≤ optDiscVal3Ext params α 1 j + params.ω * params.eS := by
  have h1 := tendsto_dpVal3Ext params hα0 hα1 i j
  have h2 := (tendsto_dpVal3Ext params hα0 hα1 1 j).add
    (tendsto_const_nhds (x := params.ω * params.eS))
  exact le_of_tendsto_of_tendsto h1 h2
    (Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ dpVal3Ext_le_one_add_sense params hα0 hα1.le hn i j⟩)

private lemma optDiscVal3Ext_add_sense_le_senseOnly (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscVal3Ext params α i j + (1 - α) * params.ω * params.eS ≤
      qVal4Ext params α (optDiscVal3Ext params α) i j .senseOnly := by
  have hlim : Filter.Tendsto (fun n ↦ dpVal3Ext params α (n + 1) i j) Filter.atTop
      (nhds (optDiscVal3Ext params α i j)) :=
    (tendsto_dpVal3Ext params hα0 hα1 i j).comp (Filter.tendsto_add_atTop_nat 1)
  have hq_lim := tendsto_qVal4Ext params hα0 hα1 i j .senseOnly
  have hq_eq : (fun n ↦ qVal4Ext params α (dpValExt params α n) i j .senseOnly) =
      fun n ↦ qVal4Ext params α (dpVal3Ext params α n) i j .senseOnly := by
    ext n
    simp [dpValExt_eq_dpVal3Ext params hα0 hα1.le]
  have hq_eq2 : qVal4Ext params α (optDiscValExt params α) i j .senseOnly =
      qVal4Ext params α (optDiscVal3Ext params α) i j .senseOnly := by
    simp [optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
  have hq_lim' : Filter.Tendsto
      (fun n ↦ qVal4Ext params α (dpVal3Ext params α n) i j .senseOnly) Filter.atTop
      (nhds (qVal4Ext params α (optDiscVal3Ext params α) i j .senseOnly)) := by
    rwa [hq_eq, hq_eq2] at hq_lim
  exact le_of_tendsto_of_tendsto (hlim.add tendsto_const_nhds) hq_lim'
    (Filter.Eventually.of_forall fun n ↦
      dpVal3Ext_add_sense_le_senseOnly params hα0 hα1.le n i j)

/-- Extended 3-action Bellman optimality equation on `ℕ × ℕ`. -/
theorem optDiscVal3Ext_bellman (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscVal3Ext params α i j =
      qVal3Ext params α (optDiscVal3Ext params α) i j (optDiscPolicy3Ext params α i j) := by
  have h1 := optDiscValExt_bellman params hα0 hα1 i j
  rw [optDiscValExt_eq_optDiscVal3Ext params hα0 hα1] at h1
  have hq : qVal4Ext params α (optDiscValExt params α) i j =
      qVal4Ext params α (optDiscVal3Ext params α) i j := by
    ext u
    cases u <;> simp [optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
  rw [hq] at h1
  set u4 := argMin4 (qVal4Ext params α (optDiscVal3Ext params α) i j)
  have hle : optDiscVal3Ext params α i j ≤
      qVal3Ext params α (optDiscVal3Ext params α) i j (optDiscPolicy3Ext params α i j) := by
    rw [h1, ← qVal4Ext_toAction]
    exact argMin4_le (qVal4Ext params α (optDiscVal3Ext params α) i j)
      (optDiscPolicy3Ext params α i j).toAction
  have hge : qVal3Ext params α (optDiscVal3Ext params α) i j (optDiscPolicy3Ext params α i j) ≤
      optDiscVal3Ext params α i j := by
    rw [h1]
    cases hu4 : u4 with
    | sleep => exact argMin3_le (qVal3Ext params α (optDiscVal3Ext params α) i j) .sleep
    | retransmit =>
      exact argMin3_le (qVal3Ext params α (optDiscVal3Ext params α) i j) .retransmit
    | senseTransmit =>
      exact argMin3_le (qVal3Ext params α (optDiscVal3Ext params α) i j) .senseTransmit
    | senseOnly =>
      have hsleep : qVal3Ext params α (optDiscVal3Ext params α) i j
          (optDiscPolicy3Ext params α i j) ≤
          qVal3Ext params α (optDiscVal3Ext params α) i j .sleep :=
        argMin3_le (qVal3Ext params α (optDiscVal3Ext params α) i j) .sleep
      have hsub := optDiscVal3Ext_le_one_add_sense params hα0 hα1 (i + 1) (j + 1)
      have hes : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
      simp only [qVal3Ext_sleep, qVal4Ext_senseOnly] at hsleep ⊢
      nlinarith
  exact le_antisymm hle hge

/-- Action upper bound in extended 3-action Bellman optimality: `J_α(i, j) ≤ Q_α(i, j, u)`. -/
theorem optDiscVal3Ext_le_qVal3Ext (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) (u : ReducedAction) :
    optDiscVal3Ext params α i j ≤ qVal3Ext params α (optDiscVal3Ext params α) i j u := by
  rw [optDiscVal3Ext_bellman params hα0 hα1 i j]
  exact argMin3_le (qVal3Ext params α (optDiscVal3Ext params α) i j) u

/-- 3-action Bellman optimality equation on `AoIState`. -/
theorem optDiscVal3_bellman (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    optDiscVal3 params α x =
      qVal3 params α (optDiscVal3 params α) x (optDiscPolicy3 params α x) := by
  have hq : qVal3 params α (optDiscVal3 params α) x (optDiscPolicy3 params α x) =
      qVal3Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR
        (optDiscPolicy3Ext params α x.aoiT x.aoiR) := by
    rw [qVal3]
    exact (qVal4_eq_qVal4Ext params α (optDiscVal3Ext params α) x _).trans
      (qVal4Ext_toAction params α (optDiscVal3Ext params α) x.aoiT x.aoiR _)
  rw [optDiscVal3, hq]
  exact optDiscVal3Ext_bellman params hα0 hα1 x.aoiT x.aoiR

/-- Canonical 4-action optimal policy factors through `ReducedAction.toAction`
(Lemma 2). -/
theorem optDiscPolicy_eq_toAction (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    optDiscPolicy params α x = (optDiscPolicy3 params α x).toAction := by
  have hq : qVal4Ext params α (optDiscValExt params α) x.aoiT x.aoiR =
      qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR := by
    ext u
    cases u <;> simp [optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
  have hsense : qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR
      (optDiscPolicy3Ext params α x.aoiT x.aoiR).toAction ≤
      qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR .senseOnly := by
    rw [qVal4Ext_toAction, ← optDiscVal3Ext_bellman params hα0 hα1 x.aoiT x.aoiR]
    have hle_lim := optDiscVal3Ext_add_sense_le_senseOnly params hα0 hα1 x.aoiT x.aoiR
    have hnonneg : 0 ≤ (1 - α) * params.ω * params.eS :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le) params.hω.le) params.heS
    linarith
  have hfun : qVal4 params α (optDiscVal params α) x =
      qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR := by
    rw [← hq]
    ext u
    exact qVal4_eq_qVal4Ext params α (optDiscValExt params α) x u
  rw [optDiscPolicy_def]
  dsimp only
  rw [hfun, optDiscPolicy3_def]
  exact argMin4_eq_toAction (qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR)
    (qVal3Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR)
    (qVal4Ext_toAction params α (optDiscVal3Ext params α) x.aoiT x.aoiR) hsense

/-- The canonical discounted-optimal stationary policy never selects `.senseOnly`
(Lemma 2). -/
theorem optDiscPolicy_ne_senseOnly (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    optDiscPolicy params α x ≠ .senseOnly := by
  rw [optDiscPolicy_eq_toAction params hα0 hα1 x]
  exact (optDiscPolicy3 params α x).toAction_ne_senseOnly

/-- When sensing energy is strictly positive (`E_s > 0`), `.senseOnly` is strictly suboptimal
in Bellman's equation for every state `x` (Lemma 2). -/
theorem bellman_optimal_ne_senseOnly (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (heS : 0 < params.eS) (x : AoIState) :
    optDiscVal params α x < qVal4 params α (optDiscVal params α) x .senseOnly := by
  have hq4 : qVal4 params α (optDiscVal params α) x .senseOnly =
      qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR .senseOnly := by
    have h1 := qVal4_eq_qVal4Ext params α (optDiscValExt params α) x .senseOnly
    have h2 : qVal4Ext params α (optDiscValExt params α) x.aoiT x.aoiR .senseOnly =
        qVal4Ext params α (optDiscVal3Ext params α) x.aoiT x.aoiR .senseOnly := by
      simp [optDiscValExt_eq_optDiscVal3Ext params hα0 hα1]
    exact h1.trans h2
  rw [optDiscVal_def, optDiscValExt_eq_optDiscVal3Ext params hα0 hα1, hq4]
  have hle_lim := optDiscVal3Ext_add_sense_le_senseOnly params hα0 hα1 x.aoiT x.aoiR
  have hpos : 0 < (1 - α) * params.ω * params.eS :=
    mul_pos (mul_pos (sub_pos.mpr hα1) params.hω) heS
  linarith

end Papers.arxiv_2108_06007
