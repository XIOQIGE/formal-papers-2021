module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.ThresholdStructure
public import Papers.arxiv_2108_06007.VanishingDiscount

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Average-Cost Threshold Policy Structure

Formalization of Section IV Lemma 6, Lemma 7, the
discounted threshold policy `discThresholdPolicy`, and Proposition 3 (`\label{thm:average}`,
Eq. (25)) together with Appendices I–J of `arXiv:2108.06007v1`, under standard Lean axioms.

## Main declarations

- **Upper AoIR threshold `j_α` and Lemma 6**:
  `jThresholdAlpha`, `one_le_jThresholdAlpha`, `jThresholdAlpha_le_jThreshold0`,
  `optDiscPolicy3Ext_eq_senseTransmit_of_ge_jAlpha`, `optDiscPolicy3Ext_eq_sleep_at_pred_jAlpha`,
  `optDiscPolicy3Ext_threshold_of_ge_jAlpha`, `optDiscVal3Ext_sub_of_ge_jAlpha`,
  `horizDiff_eq_succ_of_ge_jAlpha`, `horizDiff_lt_diagDiff_of_ge_jAlpha`.
- **Sub-thresholds `I_α(j)` and Lemma 7**:
  `subThresholdAlpha`, `one_le_subThresholdAlpha`, `subThresholdAlpha_le_iThresholdAlpha`,
  `subThresholdAlpha_mono`, `optDiscPolicy3Ext_threshold_of_lt_jAlpha`,
  `horizDiff_le_succ_of_lt_jAlpha`.
- **Discounted threshold policy and average-cost optimality**:
  `iThresholdAlpha_le_jThresholdAlpha`, `discThresholdPolicy`,
  `optDiscPolicy_eq_discThresholdPolicy`, `exists_threshold_optimal_avgPolicy`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section IV
`\label{sec:threshold}` and Appendices I–J).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Private `argMin3`, Value-Difference, and Elimination Helpers -/

private lemma argMin3_eq_sleep_iff (q : ReducedAction → ℝ) :
    argMin3 q = .sleep ↔ q .sleep < q .retransmit ∧ q .sleep < q .senseTransmit := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne (by simpa [h] using argMin3_le q .retransmit) (fun heq ↦ ?_),
      lt_of_le_of_ne (by simpa [h] using argMin3_le q .senseTransmit) (fun heq ↦ ?_)⟩
    · have hp := argMin3_prio q (u := .retransmit) (by rw [h, heq]); rw [h] at hp; simp at hp
    · have hp := argMin3_prio q (u := .senseTransmit) (by rw [h, heq]); rw [h] at hp; simp at hp
  · rintro ⟨h1, h2⟩
    cases hu : argMin3 q with
    | sleep => rfl
    | retransmit => have := argMin3_le q .sleep; rw [hu] at this; linarith
    | senseTransmit => have := argMin3_le q .sleep; rw [hu] at this; linarith

private lemma argMin3_eq_retransmit_iff (q : ReducedAction → ℝ) :
    argMin3 q = .retransmit ↔ q .retransmit < q .senseTransmit ∧ q .retransmit ≤ q .sleep := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne (by simpa [h] using argMin3_le q .senseTransmit) (fun heq ↦ ?_),
      by simpa [h] using argMin3_le q .sleep⟩
    have hp := argMin3_prio q (u := .senseTransmit) (by rw [h, heq]); rw [h] at hp; simp at hp
  · rintro ⟨h2, h0⟩
    cases hu : argMin3 q with
    | sleep =>
      have hle : q .sleep ≤ q .retransmit := by simpa [hu] using argMin3_le q .retransmit
      have hp := argMin3_prio q (u := .retransmit) (by rw [hu, le_antisymm hle h0])
      rw [hu] at hp; simp at hp
    | retransmit => rfl
    | senseTransmit => have := argMin3_le q .retransmit; rw [hu] at this; linarith

private lemma argMin3_eq_senseTransmit_iff (q : ReducedAction → ℝ) :
    argMin3 q = .senseTransmit ↔
      q .senseTransmit ≤ q .retransmit ∧ q .senseTransmit ≤ q .sleep := by
  constructor
  · intro h
    exact ⟨by simpa [h] using argMin3_le q .retransmit, by simpa [h] using argMin3_le q .sleep⟩
  · rintro ⟨h1, h0⟩
    cases hu : argMin3 q with
    | sleep =>
      have hle : q .sleep ≤ q .senseTransmit := by simpa [hu] using argMin3_le q .senseTransmit
      have hp := argMin3_prio q (u := .senseTransmit) (by rw [hu, le_antisymm hle h0])
      rw [hu] at hp; simp at hp
    | retransmit =>
      have hle : q .retransmit ≤ q .senseTransmit := by
        simpa [hu] using argMin3_le q .senseTransmit
      have hp := argMin3_prio q (u := .senseTransmit) (by rw [hu, le_antisymm hle h1])
      rw [hu] at hp; simp at hp
    | senseTransmit => rfl

private lemma optDiscPolicy3Ext_eq_at_iThreshold0Pos (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ} (hi : iThreshold0Pos params α ≤ i) (hj : 1 ≤ j) :
    optDiscPolicy3Ext params α i j = optDiscPolicy3Ext params α (iThreshold0Pos params α) j := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1k : 1 ≤ k := (one_le_iThreshold0Pos params α).trans hk
    have hi0k : iThreshold0 params α ≤ k := (iThreshold0_le_iThreshold0Pos params α).trans hk
    exact (optDiscPolicy3Ext_eq_succ_of_ge params hα0 hα1 k j h1k hj (Or.inl hi0k)).symm.trans ih

private lemma ne_sleep_of_succ_eq_retransmit (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ}
    (hsucc : optDiscPolicy3Ext params α (i + 1) j = .retransmit)
    (hlt : horizDiff params α (i + 1) (j + 1) < diagDiff params α (i + 1)) :
    optDiscPolicy3Ext params α i j ≠ .sleep := by
  intro hs
  have hbi := optDiscVal3Ext_bellman params hα0.le hα1 i j
  have hbi1 := optDiscVal3Ext_le_qVal3Ext params hα0.le hα1 (i + 1) j .sleep
  have hbs := optDiscVal3Ext_bellman params hα0.le hα1 (i + 1) j
  have hbs0 := optDiscVal3Ext_le_qVal3Ext params hα0.le hα1 i j .retransmit
  rw [hs, qVal3Ext_sleep] at hbi
  rw [qVal3Ext_sleep] at hbi1
  rw [hsucc, qVal3Ext_retransmit] at hbs
  rw [qVal3Ext_retransmit] at hbs0
  rw [horizDiff_def, diagDiff_def] at hlt
  have hstrict := mul_lt_mul_of_pos_left hlt (mul_pos hα0 (sub_pos.mpr params.hp1))
  linarith

private lemma horizDiff_eq_of_sleep (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ)
    (hp1 : optDiscPolicy3Ext params α i j = .sleep)
    (hp2 : optDiscPolicy3Ext params α (i + 1) j = .sleep) :
    horizDiff params α i j = α * horizDiff params α (i + 1) (j + 1) := by
  have hv1 := optDiscVal3Ext_bellman params hα0 hα1 i j
  have hv2 := optDiscVal3Ext_bellman params hα0 hα1 (i + 1) j
  rw [hp1, qVal3Ext_sleep] at hv1; rw [hp2, qVal3Ext_sleep] at hv2
  rw [horizDiff_def, horizDiff_def]; linarith

private lemma horizDiff_eq_of_retransmit (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ)
    (hp1 : optDiscPolicy3Ext params α i j = .retransmit)
    (hp2 : optDiscPolicy3Ext params α (i + 1) j = .retransmit) :
    horizDiff params α i j =
      α * params.p * horizDiff params α (i + 1) (j + 1) +
        α * (1 - params.p) * diagDiff params α (i + 1) := by
  have hv1 := optDiscVal3Ext_bellman params hα0 hα1 i j
  have hv2 := optDiscVal3Ext_bellman params hα0 hα1 (i + 1) j
  rw [hp1, qVal3Ext_retransmit] at hv1; rw [hp2, qVal3Ext_retransmit] at hv2
  rw [horizDiff_def, horizDiff_def, diagDiff_def]; linarith

private lemma horizDiff_le_of_retransmit (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ)
    (hp1 : optDiscPolicy3Ext params α i j = .retransmit) :
    horizDiff params α i j ≤
      α * params.p * horizDiff params α (i + 1) (j + 1) +
        α * (1 - params.p) * diagDiff params α (i + 1) := by
  have hv1 := optDiscVal3Ext_bellman params hα0 hα1 i j
  have hv2 := optDiscVal3Ext_le_qVal3Ext params hα0 hα1 (i + 1) j .retransmit
  rw [hp1, qVal3Ext_retransmit] at hv1; rw [qVal3Ext_retransmit] at hv2
  rw [horizDiff_def, horizDiff_def, diagDiff_def]; linarith

private lemma horizDiff_eq_zero_of_senseTransmit (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ)
    (hp1 : optDiscPolicy3Ext params α i j = .senseTransmit)
    (hp2 : optDiscPolicy3Ext params α (i + 1) j = .senseTransmit) :
    horizDiff params α i j = 0 := by
  have hv1 := optDiscVal3Ext_bellman params hα0 hα1 i j
  have hv2 := optDiscVal3Ext_bellman params hα0 hα1 (i + 1) j
  rw [hp1, qVal3Ext_senseTransmit] at hv1; rw [hp2, qVal3Ext_senseTransmit] at hv2
  rw [horizDiff_def]; linarith

private lemma ne_senseTransmit_of_sleep_lt (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {j iUpper : ℕ}
    (hupper : ∀ i, iUpper ≤ i → 1 ≤ i → optDiscPolicy3Ext params α i j = .sleep)
    (hlt_at : qVal3Ext params α (optDiscVal3Ext params α) iUpper j .sleep <
      qVal3Ext params α (optDiscVal3Ext params α) iUpper j .senseTransmit)
    {i : ℕ} (hi : 1 ≤ i) :
    optDiscPolicy3Ext params α i j ≠ .senseTransmit := by
  by_cases hi_ge : iUpper ≤ i
  · rw [hupper i hi_ge hi]; simp
  · have hle : i ≤ iUpper := Nat.le_of_not_ge hi_ge
    have hmono : ∀ a b, a ≤ b →
        optDiscVal3Ext params α (a + 1) (j + 1) ≤ optDiscVal3Ext params α (b + 1) (j + 1) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => linarith [ih, optDiscVal3Ext_mono_i params hα0 hα1 (m + 1) (j + 1)]
    have hmono' := hmono i iUpper hle
    have hq_lt : qVal3Ext params α (optDiscVal3Ext params α) i j .sleep <
        qVal3Ext params α (optDiscVal3Ext params α) i j .senseTransmit := by
      simp only [qVal3Ext_sleep, qVal3Ext_senseTransmit] at hlt_at ⊢
      nlinarith [mul_le_mul_of_nonneg_left hmono' hα0]
    intro hst
    rw [optDiscPolicy3Ext_def, argMin3_eq_senseTransmit_iff] at hst
    linarith [hst.2]

private lemma horizDiff_sum_le_of_le (params : StatusUpdateParams) (α : ℝ) (j₁ j₂ : ℕ)
    (hle : ∀ m : ℕ, 1 ≤ m → horizDiff params α m j₁ ≤ horizDiff params α m j₂) (i : ℕ) :
    optDiscVal3Ext params α (i + 1) j₁ - optDiscVal3Ext params α 1 j₁ ≤
      optDiscVal3Ext params α (i + 1) j₂ - optDiscVal3Ext params α 1 j₂ := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hm := hle (m + 1) (Nat.succ_pos m)
    rw [horizDiff_def, horizDiff_def] at hm; linarith

/-! ### Critical AoIR Threshold `jThresholdAlpha` -/

/-- Critical discounted AoIR threshold `j_α` defined as the smallest `j ≥ 1` above which
`senseTransmit` is optimal at `iThreshold0Pos params α` through `j₀`. -/
noncomputable def jThresholdAlpha (params : StatusUpdateParams) (α : ℝ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ ∀ k, j ≤ k → k ≤ jThreshold0 params α →
    optDiscPolicy3Ext params α (iThreshold0Pos params α) k = .senseTransmit}

/-- Definitional unfolding of `jThresholdAlpha`. -/
theorem jThresholdAlpha_def (params : StatusUpdateParams) (α : ℝ) :
    jThresholdAlpha params α =
      sInf {j : ℕ | 1 ≤ j ∧ ∀ k, j ≤ k → k ≤ jThreshold0 params α →
        optDiscPolicy3Ext params α (iThreshold0Pos params α) k = .senseTransmit} := by
  unfold jThresholdAlpha; rfl

/-- Expanded simp normal form of `jThresholdAlpha`. -/
@[simp]
theorem jThresholdAlpha_apply (params : StatusUpdateParams) (α : ℝ) :
    jThresholdAlpha params α =
      sInf {j : ℕ | 1 ≤ j ∧ ∀ k, j ≤ k →
        k ≤ Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) →
        optDiscPolicy3Ext params α
          (max 1 (Nat.ceil (params.ω * params.eS / (α * (1 - params.p))))) k =
          .senseTransmit} := by
  unfold jThresholdAlpha; simp only [iThreshold0Pos_apply, jThreshold0_apply]

private lemma jThreshold0_mem_jThresholdAlpha_set (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    jThreshold0 params α ∈ {j : ℕ | 1 ≤ j ∧ ∀ k, j ≤ k → k ≤ jThreshold0 params α →
      optDiscPolicy3Ext params α (iThreshold0Pos params α) k = .senseTransmit} := by
  refine ⟨one_le_jThreshold0 params hα0, fun k hk1 hk2 ↦ ?_⟩
  obtain rfl : k = jThreshold0 params α := le_antisymm hk2 hk1
  have hth := optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 (jThreshold0 params α) le_rfl
    (iThreshold0Pos params α) (one_le_iThreshold0Pos params α)
  have hle := iThresholdAlpha_le_iThreshold0Pos params hα0 hα1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle))] at hth
  exact hth

/-- Positivity `1 ≤ j_α` of the discounted AoIR threshold. -/
theorem one_le_jThresholdAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ jThresholdAlpha params α := by
  rw [jThresholdAlpha_def]
  exact (Nat.sInf_mem ⟨jThreshold0 params α, jThreshold0_mem_jThresholdAlpha_set params hα0 hα1⟩).1

/-- Upper bound `j_α ≤ j₀`. -/
theorem jThresholdAlpha_le_jThreshold0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    jThresholdAlpha params α ≤ jThreshold0 params α := by
  rw [jThresholdAlpha_def]
  exact Nat.sInf_le (jThreshold0_mem_jThresholdAlpha_set params hα0 hα1)

/-- For `i ≥ max 1 i₀` and `j ≥ j_α`, the optimal 3-action policy selects `.senseTransmit`. -/
theorem optDiscPolicy3Ext_eq_senseTransmit_of_ge_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ}
    (hi : iThreshold0Pos params α ≤ i) (hj : jThresholdAlpha params α ≤ j) :
    optDiscPolicy3Ext params α i j = .senseTransmit := by
  have hj1 : 1 ≤ j := (one_le_jThresholdAlpha params hα0 hα1).trans hj
  rw [optDiscPolicy3Ext_eq_at_iThreshold0Pos params hα0 hα1 hi hj1]
  by_cases hj0 : j ≤ jThreshold0 params α
  · have hmem := Nat.sInf_mem
      ⟨jThreshold0 params α, jThreshold0_mem_jThresholdAlpha_set params hα0 hα1⟩
    rw [← jThresholdAlpha_def] at hmem
    exact hmem.2 j hj hj0
  · have hth := optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 j (Nat.le_of_not_ge hj0)
      (iThreshold0Pos params α) (one_le_iThreshold0Pos params α)
    have hle := iThresholdAlpha_le_iThreshold0Pos params hα0 hα1
    rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle))] at hth

/-- If `1 < j_α`, then at column `j_α - 1` and `i ≥ max 1 i₀`, the optimal 3-action policy
selects `.sleep`. -/
theorem optDiscPolicy3Ext_eq_sleep_at_pred_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hj1 : 1 < jThresholdAlpha params α)
    {i : ℕ} (hi0 : iThreshold0 params α ≤ i) (hi1 : 1 ≤ i) :
    optDiscPolicy3Ext params α i (jThresholdAlpha params α - 1) = .sleep := by
  set jα := jThresholdAlpha params α
  have h1jm : 1 ≤ jα - 1 := Nat.le_sub_of_add_le hj1
  have hipos : iThreshold0Pos params α ≤ i := by rw [iThreshold0Pos_def]; exact max_le hi1 hi0
  rw [optDiscPolicy3Ext_eq_at_iThreshold0Pos params hα0 hα1 hipos h1jm]
  have hnr := optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 (iThreshold0Pos params α)
    (jα - 1) (Or.inl (iThreshold0_le_iThreshold0Pos params α))
  have hns : optDiscPolicy3Ext params α (iThreshold0Pos params α) (jα - 1) ≠ .senseTransmit := by
    intro hst
    have hmem_jα := Nat.sInf_mem
      ⟨jThreshold0 params α, jThreshold0_mem_jThresholdAlpha_set params hα0 hα1⟩
    rw [← jThresholdAlpha_def] at hmem_jα
    have hmem_pred : jα - 1 ∈ {j : ℕ | 1 ≤ j ∧ ∀ k, j ≤ k → k ≤ jThreshold0 params α →
        optDiscPolicy3Ext params α (iThreshold0Pos params α) k = .senseTransmit} := by
      refine ⟨h1jm, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkeq : k = jα - 1
      · rwa [hkeq]
      · exact hmem_jα.2 k (by omega) hk2
    have hle : jThresholdAlpha params α ≤ jα - 1 := by
      rw [jThresholdAlpha_def]; exact Nat.sInf_le hmem_pred
    omega
  cases hu : optDiscPolicy3Ext params α (iThreshold0Pos params α) (jα - 1) with
  | sleep => rfl
  | retransmit => exact absurd hu hnr
  | senseTransmit => exact absurd hu hns

/-! ### Lemma 6 -/

private lemma opt_retransmit_sub_senseTransmit_eq_succ (params : StatusUpdateParams) (α : ℝ)
    {j : ℕ} (hsub : ∀ m : ℕ, 1 ≤ m →
      optDiscVal3Ext params α m (j + 2) - optDiscVal3Ext params α m (j + 1) =
        1 / (1 - α * params.p)) (i : ℕ) :
    qVal3Ext params α (optDiscVal3Ext params α) i j .retransmit -
      qVal3Ext params α (optDiscVal3Ext params α) i j .senseTransmit =
    qVal3Ext params α (optDiscVal3Ext params α) i (j + 1) .retransmit -
      qVal3Ext params α (optDiscVal3Ext params α) i (j + 1) .senseTransmit := by
  have hi := hsub (i + 1) (Nat.succ_pos i)
  have h1 := hsub 1 le_rfl
  simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit]
  have hm := congrArg (α * params.p * ·) (by linarith :
    optDiscVal3Ext params α (i + 1) (j + 1) - optDiscVal3Ext params α 1 (j + 1) =
      optDiscVal3Ext params α (i + 1) (j + 2) - optDiscVal3Ext params α 1 (j + 2))
  linarith

private lemma lemma_jAlpha_step (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : ℕ} (hj : jThresholdAlpha params α ≤ j)
    (ih_pol : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i (j + 1) =
      if i < iThresholdAlpha params α then .retransmit else .senseTransmit)
    (ih_sub : ∀ i, 1 ≤ i →
      optDiscVal3Ext params α i (j + 2) - optDiscVal3Ext params α i (j + 1) =
        1 / (1 - α * params.p))
    (ih_lt : ∀ i, 1 ≤ i → horizDiff params α i (j + 1) < diagDiff params α i) :
    (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
      if i < iThresholdAlpha params α then .retransmit else .senseTransmit) ∧
    (∀ i, 1 ≤ i →
      optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
        1 / (1 - α * params.p)) ∧
    (∀ i, 1 ≤ i → horizDiff params α i j = horizDiff params α i (j + 1)) ∧
    (∀ i, 1 ≤ i → horizDiff params α i j < diagDiff params α i) := by
  set iα := iThresholdAlpha params α; set i0p := iThreshold0Pos params α
  have hiα1 : 1 ≤ iα := one_le_iThresholdAlpha params α
  have hi0p_le_s : qVal3Ext params α (optDiscVal3Ext params α) i0p j .senseTransmit ≤
      qVal3Ext params α (optDiscVal3Ext params α) i0p j .sleep := by
    have h := optDiscPolicy3Ext_eq_senseTransmit_of_ge_jAlpha params hα0 hα1 le_rfl hj
    rw [optDiscPolicy3Ext_def, argMin3_eq_senseTransmit_iff] at h; exact h.2
  have hval_ge_iα : ∀ m, iα ≤ m →
      optDiscVal3Ext params α m (j + 1) = optDiscVal3Ext params α (i0p + 1) (j + 1) := by
    intro m hm
    have hpm := ih_pol m (hiα1.trans hm)
    have hpi := ih_pol (i0p + 1) (Nat.succ_pos i0p)
    have hi0p_ge : iα ≤ i0p + 1 :=
      (iThresholdAlpha_le_iThreshold0Pos params hα0 hα1).trans (Nat.le_succ i0p)
    rw [ite_eq_right_iff.mpr (by omega)] at hpm
    rw [ite_eq_right_iff.mpr (by omega)] at hpi
    have hbm := optDiscVal3Ext_bellman params hα0.le hα1 m (j + 1)
    have hbi := optDiscVal3Ext_bellman params hα0.le hα1 (i0p + 1) (j + 1)
    rw [hpm, qVal3Ext_senseTransmit] at hbm; rw [hpi, qVal3Ext_senseTransmit] at hbi
    linarith
  have hne_sleep : ∀ i, iα ≤ i + 1 → optDiscPolicy3Ext params α i j ≠ .sleep := by
    intro i hi hsleep
    rw [optDiscPolicy3Ext_def, argMin3_eq_sleep_iff] at hsleep
    have hveq := hval_ge_iα (i + 1) hi
    have hq_lt := hsleep.2
    simp only [qVal3Ext_sleep, qVal3Ext_senseTransmit] at hq_lt hi0p_le_s
    rw [hveq] at hq_lt; linarith
  have hpol_ge : ∀ i, iα ≤ i → optDiscPolicy3Ext params α i j = .senseTransmit := by
    intro i hi
    have hsucc := ih_pol i (hiα1.trans hi)
    rw [ite_eq_right_iff.mpr (by omega), optDiscPolicy3Ext_def,
      argMin3_eq_senseTransmit_iff] at hsucc
    have hdiff := opt_retransmit_sub_senseTransmit_eq_succ params α ih_sub i
    have hnr : optDiscPolicy3Ext params α i j ≠ .retransmit := fun hret ↦ by
      rw [optDiscPolicy3Ext_def, argMin3_eq_retransmit_iff] at hret; linarith [hsucc.1, hret.1]
    have hns := hne_sleep i (Nat.le_succ_of_le hi)
    cases hu : optDiscPolicy3Ext params α i j <;> simp_all
  have hnst_lt : ∀ i, 1 ≤ i → i < iα → optDiscPolicy3Ext params α i j ≠ .senseTransmit := by
    intro i hi hilt hst
    have hsucc := ih_pol i hi
    rw [ite_eq_left_iff.mpr (by omega), optDiscPolicy3Ext_def, argMin3_eq_retransmit_iff] at hsucc
    rw [optDiscPolicy3Ext_def, argMin3_eq_senseTransmit_iff] at hst
    have hdiff := opt_retransmit_sub_senseTransmit_eq_succ params α ih_sub i
    linarith [hsucc.1, hst.1]
  have hpol_lt : ∀ d i, 1 ≤ i → i + d < iα → iα ≤ i + d + 1 →
      optDiscPolicy3Ext params α i j = .retransmit := by
    intro d; induction d with
    | zero =>
      intro i hi hlt htop
      have hns := hne_sleep i (by omega)
      have hnst := hnst_lt i hi (by omega)
      cases hu : optDiscPolicy3Ext params α i j <;> simp_all
    | succ d ih =>
      intro i hi hlt htop
      have hnext := ih (i + 1) (Nat.le_succ_of_le hi) (by omega) (by omega)
      have hns := ne_sleep_of_succ_eq_retransmit params hα0 hα1 hnext
        (ih_lt (i + 1) (Nat.le_succ_of_le hi))
      have hnst := hnst_lt i hi (by omega)
      cases hu : optDiscPolicy3Ext params α i j <;> simp_all
  have hpol : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
      if i < iα then .retransmit else .senseTransmit := by
    intro i hi; split_ifs with hlt
    · exact hpol_lt (iα - 1 - i) i hi (by omega) (by omega)
    · exact hpol_ge i (Nat.le_of_not_lt hlt)
  have hαp1 : 1 - α * params.p ≠ 0 := by nlinarith [params.hp0, params.hp1]
  have hsub : ∀ i, 1 ≤ i →
      optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
        1 / (1 - α * params.p) := by
    intro i hi
    have hp0 := hpol i hi; have hp1 := ih_pol i hi
    have hv0 := optDiscVal3Ext_bellman params hα0.le hα1 i j
    have hv1 := optDiscVal3Ext_bellman params hα0.le hα1 i (j + 1)
    rw [hp0] at hv0; rw [hp1] at hv1
    by_cases hlt : i < iα
    · rw [ite_eq_left_iff.mpr (by omega)] at hv0 hv1
      have hrec := ih_sub (i + 1) (Nat.succ_pos i)
      simp only [qVal3Ext_retransmit] at hv0 hv1
      have hstep : optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
          1 + α * params.p *
            (optDiscVal3Ext params α (i + 1) (j + 2) -
              optDiscVal3Ext params α (i + 1) (j + 1)) := by
        rw [hv1, hv0]; push_cast; ring
      rw [hstep, hrec]; field_simp; ring
    · rw [ite_eq_right_iff.mpr (by omega)] at hv0 hv1
      have hrec := ih_sub 1 le_rfl
      simp only [qVal3Ext_senseTransmit] at hv0 hv1
      have hstep : optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
          1 + α * params.p *
            (optDiscVal3Ext params α 1 (j + 2) - optDiscVal3Ext params α 1 (j + 1)) := by
        rw [hv1, hv0]; push_cast; ring
      rw [hstep, hrec]; field_simp; ring
  have hhoriz : ∀ i, 1 ≤ i → horizDiff params α i j = horizDiff params α i (j + 1) := fun i hi ↦ by
    rw [horizDiff_def, horizDiff_def]; linarith [hsub i hi, hsub (i + 1) (Nat.succ_pos i)]
  exact ⟨hpol, hsub, hhoriz, fun i hi ↦ by rw [hhoriz i hi]; exact ih_lt i hi⟩

private lemma lemma_jAlpha_aux (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (d : ℕ) :
    ∀ j : ℕ, jThresholdAlpha params α ≤ j → jThreshold0 params α ≤ j + d →
      (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
        if i < iThresholdAlpha params α then .retransmit else .senseTransmit) ∧
      (∀ i, 1 ≤ i →
        optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
          1 / (1 - α * params.p)) ∧
      (∀ i, 1 ≤ i → horizDiff params α i j = horizDiff params α i (j + 1)) ∧
      (∀ i, 1 ≤ i → horizDiff params α i j < diagDiff params α i) := by
  induction d with
  | zero =>
    intro j _ hj0; simp only [add_zero] at hj0
    exact ⟨fun i hi ↦ optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 j hj0 i hi,
      fun i hi ↦ optDiscVal3Ext_sub_of_ge_j0 params hα0 hα1 j hj0 i hi,
      fun i hi ↦ horizDiff_eq_succ_of_ge_j0 params hα0 hα1 i j hi hj0,
      fun i hi ↦ horizDiff_lt_diagDiff_of_ge_j0 params hα0 hα1 i j hi hj0⟩
  | succ d ih =>
    intro j hj hjd
    by_cases hj_le : jThreshold0 params α ≤ j + d
    · exact ih j hj hj_le
    · have ⟨ih_pol, ih_sub, _, ih_lt⟩ := ih (j + 1) (Nat.le_succ_of_le hj) (by omega)
      exact lemma_jAlpha_step params hα0 hα1 hj ih_pol ih_sub ih_lt

/-- Optimal discounted 3-action threshold structure for `j ≥ j_α` (`\label{lemma:jalpha}`,
Eq. (27)). -/
theorem optDiscPolicy3Ext_threshold_of_ge_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : ℕ} (hj : jThresholdAlpha params α ≤ j)
    {i : ℕ} (hi : 1 ≤ i) :
    optDiscPolicy3Ext params α i j =
      if i < iThresholdAlpha params α then .retransmit else .senseTransmit :=
  (lemma_jAlpha_aux params hα0 hα1 (jThreshold0 params α - j) j hj (by omega)).1 i hi

/-- Infinite-horizon value-difference identity for `j ≥ j_α` (`\label{lemma:jalpha}`,
Eq. (28)). -/
theorem optDiscVal3Ext_sub_of_ge_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : ℕ} (hj : jThresholdAlpha params α ≤ j)
    {i : ℕ} (hi : 1 ≤ i) :
    optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j =
      1 / (1 - α * params.p) :=
  (lemma_jAlpha_aux params hα0 hα1 (jThreshold0 params α - j) j hj (by omega)).2.1 i hi

/-- For `j ≥ j_α`, horizontal differences are constant in `j` (`\label{lemma:jalpha}`,
Eq. (31)). -/
theorem horizDiff_eq_succ_of_ge_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ} (hi : 1 ≤ i)
    (hj : jThresholdAlpha params α ≤ j) :
    horizDiff params α i j = horizDiff params α i (j + 1) :=
  (lemma_jAlpha_aux params hα0 hα1 (jThreshold0 params α - j) j hj (by omega)).2.2.1 i hi

/-- For `j ≥ j_α`, horizontal differences are strictly bounded by diagonal differences:
`L_α(i, j) < D_α(i)` (`\label{lemma:jalpha}`, Eq. (31)). -/
theorem horizDiff_lt_diagDiff_of_ge_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ} (hi : 1 ≤ i)
    (hj : jThresholdAlpha params α ≤ j) :
    horizDiff params α i j < diagDiff params α i :=
  (lemma_jAlpha_aux params hα0 hα1 (jThreshold0 params α - j) j hj (by omega)).2.2.2 i hi

/-! ### Sub-Thresholds `subThresholdAlpha` and Lemma 7 -/

/-- Optimal discounted sub-threshold `I_α(j)` at receiver AoI `j < j_α`,
defined as the smallest `i ≥ 1` where sleeping is optimal. -/
noncomputable def subThresholdAlpha (params : StatusUpdateParams) (α : ℝ) (j : ℕ) : ℕ :=
  max 1 (sInf {i : ℕ | 1 ≤ i ∧ optDiscPolicy3Ext params α i j = .sleep})

/-- Definitional unfolding of `subThresholdAlpha`. -/
theorem subThresholdAlpha_def (params : StatusUpdateParams) (α : ℝ) (j : ℕ) :
    subThresholdAlpha params α j =
      max 1 (sInf {i : ℕ | 1 ≤ i ∧ optDiscPolicy3Ext params α i j = .sleep}) := by
  unfold subThresholdAlpha; rfl

/-- Expanded simp normal form of `subThresholdAlpha`. -/
@[simp]
theorem subThresholdAlpha_apply (params : StatusUpdateParams) (α : ℝ) (j : ℕ) :
    subThresholdAlpha params α j =
      max 1 (sInf {i : ℕ | 1 ≤ i ∧ optDiscPolicy3Ext params α i j = .sleep}) := by
  unfold subThresholdAlpha; rfl

/-- Positivity `1 ≤ I_α(j)` of the discounted sub-threshold. -/
theorem one_le_subThresholdAlpha (params : StatusUpdateParams) (α : ℝ) (j : ℕ) :
    1 ≤ subThresholdAlpha params α j := by
  rw [subThresholdAlpha_def]; exact le_max_left 1 _

private lemma lemma_ij_threshold_of_mem_set (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j iUpper : ℕ}
    (hupper : ∀ i, iUpper ≤ i → 1 ≤ i → optDiscPolicy3Ext params α i j = .sleep)
    (hne_st : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j ≠ .senseTransmit)
    (hlt_succ : ∀ i, 1 ≤ i → horizDiff params α i (j + 1) < diagDiff params α i)
    (hiu1 : 1 ≤ iUpper) :
    (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
      if i < subThresholdAlpha params α j then .retransmit else .sleep) ∧
    subThresholdAlpha params α j ≤ iUpper := by
  set S : Set ℕ := {i : ℕ | 1 ≤ i ∧ optDiscPolicy3Ext params α i j = .sleep}
  have hmemU : iUpper ∈ S := ⟨hiu1, hupper iUpper le_rfl hiu1⟩
  have hsInf_mem := Nat.sInf_mem ⟨iUpper, hmemU⟩
  have hsub_eq : subThresholdAlpha params α j = sInf S := by
    rw [subThresholdAlpha_def]; exact max_eq_right hsInf_mem.1
  have hsleep_ge : ∀ i, subThresholdAlpha params α j ≤ i →
      optDiscPolicy3Ext params α i j = .sleep := by
    intro i hi; rw [hsub_eq] at hi
    induction i, hi using Nat.le_induction with
    | base => exact hsInf_mem.2
    | succ m hm ih =>
      by_contra hns
      have hret : optDiscPolicy3Ext params α (m + 1) j = .retransmit := by
        cases hu : optDiscPolicy3Ext params α (m + 1) j <;>
          simp_all [hne_st (m + 1) (Nat.succ_pos m)]
      exact absurd ih (ne_sleep_of_succ_eq_retransmit params hα0 hα1 hret
        (hlt_succ (m + 1) (Nat.succ_pos m)))
  refine ⟨fun i hi ↦ ?_, by rw [hsub_eq]; exact Nat.sInf_le hmemU⟩
  split_ifs with hlt
  · have hns : optDiscPolicy3Ext params α i j ≠ .sleep := fun hs ↦ by
      rw [hsub_eq] at hlt; exact (Nat.sInf_le (⟨hi, hs⟩ : i ∈ S)).not_gt hlt
    cases hu : optDiscPolicy3Ext params α i j <;> simp_all [hne_st i hi]
  · exact hsleep_ge i (Nat.le_of_not_lt hlt)

private lemma lemma_ij_base (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hj1 : 1 < jThresholdAlpha params α) :
    let j := jThresholdAlpha params α - 1
    (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
      if i < subThresholdAlpha params α j then .retransmit else .sleep) ∧
    subThresholdAlpha params α j ≤ iThresholdAlpha params α ∧
    (∀ i, 1 ≤ i → horizDiff params α i j ≤ horizDiff params α i (j + 1) ∧
      horizDiff params α i j < diagDiff params α i) := by
  intro j
  have hj_ge : jThresholdAlpha params α ≤ j + 1 := by omega
  have h1j : 1 ≤ j := Nat.le_sub_of_add_le hj1
  have hsub_ge := fun m ↦ optDiscVal3Ext_sub_of_ge_jAlpha params hα0 hα1 hj_ge (i := m)
  have hdiff_q := opt_retransmit_sub_senseTransmit_eq_succ params α hsub_ge
  have hi0p_sleep : optDiscPolicy3Ext params α (iThreshold0Pos params α) j = .sleep :=
    optDiscPolicy3Ext_eq_sleep_at_pred_jAlpha params hα0 hα1 hj1
      (iThreshold0_le_iThreshold0Pos params α) (one_le_iThreshold0Pos params α)
  have hi0p_lt : qVal3Ext params α (optDiscVal3Ext params α) (iThreshold0Pos params α) j .sleep <
      qVal3Ext params α (optDiscVal3Ext params α) (iThreshold0Pos params α) j .senseTransmit := by
    rw [optDiscPolicy3Ext_def, argMin3_eq_sleep_iff] at hi0p_sleep; exact hi0p_sleep.2
  have hne_st : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j ≠ .senseTransmit := fun i hi ↦
    ne_senseTransmit_of_sleep_lt params hα0.le hα1
      (fun m hm h1m ↦ optDiscPolicy3Ext_eq_sleep_at_pred_jAlpha params hα0 hα1 hj1
        ((iThreshold0_le_iThreshold0Pos params α).trans hm) h1m) hi0p_lt hi
  have hupper : ∀ i, iThresholdAlpha params α ≤ i → 1 ≤ i →
      optDiscPolicy3Ext params α i j = .sleep := by
    intro i hi h1i
    have hsucc := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge h1i
    rw [ite_eq_right_iff.mpr (by omega), optDiscPolicy3Ext_def,
      argMin3_eq_senseTransmit_iff] at hsucc
    have hnr : optDiscPolicy3Ext params α i j ≠ .retransmit := fun hret ↦ by
      rw [optDiscPolicy3Ext_def, argMin3_eq_retransmit_iff] at hret
      linarith [hdiff_q i, hsucc.1, hret.1]
    have hns := hne_st i h1i
    cases hu : optDiscPolicy3Ext params α i j <;> simp_all
  have hlt_succ : ∀ i, 1 ≤ i → horizDiff params α i (j + 1) < diagDiff params α i :=
    fun i hi ↦ horizDiff_lt_diagDiff_of_ge_jAlpha params hα0 hα1 hi hj_ge
  obtain ⟨hpol, hsub_le⟩ := lemma_ij_threshold_of_mem_set params hα0 hα1 hupper hne_st hlt_succ
    (one_le_iThresholdAlpha params α)
  refine ⟨hpol, hsub_le, fun i hi ↦ ?_⟩
  have hlt_d := hlt_succ i hi
  have hle_succ : horizDiff params α i j ≤ horizDiff params α i (j + 1) := by
    by_cases hge_iα : iThresholdAlpha params α ≤ i
    · have hp1 := hpol i hi; have hp2 := hpol (i + 1) (Nat.succ_pos i)
      rw [ite_eq_right_iff.mpr (by omega)] at hp1 hp2
      have hsp1 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge (Nat.succ_pos i)
      have hsp2 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge
        (Nat.succ_pos (i + 1))
      rw [ite_eq_right_iff.mpr (by omega)] at hsp1 hsp2
      have heq1 := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
      have heq2 := horizDiff_eq_zero_of_senseTransmit params hα0.le hα1 (i + 1) (j + 1) hsp1 hsp2
      have hmono := optDiscVal3Ext_mono_i params hα0.le hα1 i (j + 1)
      simp only [horizDiff_def] at heq1 heq2 ⊢; rw [heq2, mul_zero] at heq1; linarith
    · by_cases hlt1 : i + 1 < iThresholdAlpha params α
      · have hstep : horizDiff params α i j ≤
            α * params.p * horizDiff params α (i + 1) (j + 1) +
              α * (1 - params.p) * diagDiff params α (i + 1) := by
          have hp1 := hpol i hi
          by_cases hsub : i < subThresholdAlpha params α j
          · rw [ite_eq_left_iff.mpr (by omega)] at hp1
            exact horizDiff_le_of_retransmit params hα0.le hα1 i j hp1
          · have hp2 := hpol (i + 1) (Nat.succ_pos i)
            rw [ite_eq_right_iff.mpr (by omega)] at hp1 hp2
            have heq := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
            have hle_m := mul_le_mul_of_nonneg_left (hlt_succ (i + 1) (Nat.succ_pos i)).le
              (mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le))
            linarith
        have hsp1 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge hi
        have hsp2 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge (Nat.succ_pos i)
        rw [ite_eq_left_iff.mpr (by omega)] at hsp1 hsp2
        have hrhs := horizDiff_eq_of_retransmit params hα0.le hα1 i (j + 1) hsp1 hsp2
        have heq_h := horizDiff_eq_succ_of_ge_jAlpha params hα0 hα1 (Nat.succ_pos i) hj_ge
        rw [heq_h] at hstep; linarith
      · have heq_iα : i + 1 = iThresholdAlpha params α := by omega
        have hp1 := hpol i hi
        by_cases hsub : i < subThresholdAlpha params α j
        · rw [ite_eq_left_iff.mpr (by omega)] at hp1
          have hsp1 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge hi
          have hsp2 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge
            (Nat.succ_pos i)
          rw [ite_eq_left_iff.mpr (by omega)] at hsp1
          rw [ite_eq_right_iff.mpr (by omega)] at hsp2
          have hv1 := optDiscVal3Ext_bellman params hα0.le hα1 i j
          have hvs1 := optDiscVal3Ext_bellman params hα0.le hα1 i (j + 1)
          have hvs2 := optDiscVal3Ext_bellman params hα0.le hα1 (i + 1) (j + 1)
          have hv2_le := optDiscVal3Ext_le_qVal3Ext params hα0.le hα1 (i + 1) j .senseTransmit
          rw [hp1, qVal3Ext_retransmit] at hv1; rw [hsp1, qVal3Ext_retransmit] at hvs1
          rw [hsp2, qVal3Ext_senseTransmit] at hvs2; rw [qVal3Ext_senseTransmit] at hv2_le
          have h1 := hsub_ge (i + 1) (Nat.succ_pos i); have h2 := hsub_ge 1 le_rfl
          have hd : optDiscVal3Ext params α (i + 1) (j + 2) -
              optDiscVal3Ext params α (i + 1) (j + 1) =
              optDiscVal3Ext params α 1 (j + 2) - optDiscVal3Ext params α 1 (j + 1) := by linarith
          have hm := congrArg (α * params.p * ·) hd
          rw [horizDiff_def, horizDiff_def]; push_cast at hvs1 hvs2; linarith
        · have hp2 := hpol (i + 1) (Nat.succ_pos i)
          rw [ite_eq_right_iff.mpr (by omega)] at hp1 hp2
          have hsp1 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge
            (Nat.succ_pos i)
          have hsp2 := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 hj_ge
            (Nat.succ_pos (i + 1))
          rw [ite_eq_right_iff.mpr (by omega)] at hsp1 hsp2
          have heq1 := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
          have heq2 := horizDiff_eq_zero_of_senseTransmit params hα0.le hα1 (i + 1) (j + 1)
            hsp1 hsp2
          have hmono := optDiscVal3Ext_mono_i params hα0.le hα1 i (j + 1)
          simp only [horizDiff_def] at heq1 heq2 ⊢; rw [heq2, mul_zero] at heq1; linarith
  exact ⟨hle_succ, lt_of_le_of_lt hle_succ hlt_d⟩

private lemma lemma_ij_step (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : ℕ}
    (ih_pol : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i (j + 1) =
      if i < subThresholdAlpha params α (j + 1) then .retransmit else .sleep)
    (ih_horiz : ∀ i, 1 ≤ i → horizDiff params α i (j + 1) ≤ horizDiff params α i (j + 2) ∧
      horizDiff params α i (j + 1) < diagDiff params α i) :
    (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
      if i < subThresholdAlpha params α j then .retransmit else .sleep) ∧
    subThresholdAlpha params α j ≤ subThresholdAlpha params α (j + 1) ∧
    (∀ i, 1 ≤ i → horizDiff params α i j ≤ horizDiff params α i (j + 1) ∧
      horizDiff params α i j < diagDiff params α i) := by
  set I1 := subThresholdAlpha params α (j + 1)
  have hI1 : 1 ≤ I1 := one_le_subThresholdAlpha params α (j + 1)
  have h_sum_le := horizDiff_sum_le_of_le params α (j + 1) (j + 2) (fun m hm ↦ (ih_horiz m hm).1)
  have hupper : ∀ i, I1 ≤ i → 1 ≤ i → optDiscPolicy3Ext params α i j = .sleep := by
    intro i hi h1i
    have hs1 := ih_pol i h1i
    rw [ite_eq_right_iff.mpr (by omega), optDiscPolicy3Ext_def, argMin3_eq_sleep_iff] at hs1
    have hmj := optDiscVal3Ext_mono_j params hα0.le hα1 (i + 1) (j + 1)
    have hlt_ret : qVal3Ext params α (optDiscVal3Ext params α) i j .sleep <
        qVal3Ext params α (optDiscVal3Ext params α) i j .retransmit := by
      have hpos : 0 < α * (1 - params.p) := mul_pos hα0 (sub_pos.mpr params.hp1)
      simp only [qVal3Ext_sleep, qVal3Ext_retransmit] at hs1 ⊢; nlinarith
    have hlt_st : qVal3Ext params α (optDiscVal3Ext params α) i j .sleep <
        qVal3Ext params α (optDiscVal3Ext params α) i j .senseTransmit := by
      have hsum := h_sum_le i
      have hp0 := mul_nonneg hα0.le params.hp0.le
      have hp1 := mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le)
      simp only [qVal3Ext_sleep, qVal3Ext_senseTransmit] at hs1 ⊢; nlinarith
    rw [optDiscPolicy3Ext_def, argMin3_eq_sleep_iff]; exact ⟨hlt_ret, hlt_st⟩
  have hI1_lt_st : qVal3Ext params α (optDiscVal3Ext params α) I1 j .sleep <
      qVal3Ext params α (optDiscVal3Ext params α) I1 j .senseTransmit := by
    have hs := hupper I1 le_rfl hI1
    rw [optDiscPolicy3Ext_def, argMin3_eq_sleep_iff] at hs; exact hs.2
  have hne_st : ∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j ≠ .senseTransmit := fun i hi ↦
    ne_senseTransmit_of_sleep_lt params hα0.le hα1 hupper hI1_lt_st hi
  have hlt_succ : ∀ i, 1 ≤ i → horizDiff params α i (j + 1) < diagDiff params α i :=
    fun i hi ↦ (ih_horiz i hi).2
  obtain ⟨hpol, hsub_le⟩ := lemma_ij_threshold_of_mem_set params hα0 hα1 hupper hne_st hlt_succ hI1
  refine ⟨hpol, hsub_le, fun i hi ↦ ?_⟩
  have hlt_d := hlt_succ i hi
  have hle_succ : horizDiff params α i j ≤ horizDiff params α i (j + 1) := by
    by_cases hI1_le : I1 ≤ i
    · have hp1 := hpol i hi; have hp2 := hpol (i + 1) (Nat.succ_pos i)
      have hsp1 := ih_pol i hi; have hsp2 := ih_pol (i + 1) (Nat.succ_pos i)
      rw [ite_eq_right_iff.mpr (by omega)] at hp1 hp2 hsp1 hsp2
      have h1 := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
      have h2 := horizDiff_eq_of_sleep params hα0.le hα1 i (j + 1) hsp1 hsp2
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left (ih_horiz (i + 1) (Nat.succ_pos i)).1 hα0.le
    · by_cases hlt1 : i + 1 < I1
      · have hstep : horizDiff params α i j ≤
            α * params.p * horizDiff params α (i + 1) (j + 1) +
              α * (1 - params.p) * diagDiff params α (i + 1) := by
          have hp1 := hpol i hi
          by_cases hsub : i < subThresholdAlpha params α j
          · rw [ite_eq_left_iff.mpr (by omega)] at hp1
            exact horizDiff_le_of_retransmit params hα0.le hα1 i j hp1
          · have hp2 := hpol (i + 1) (Nat.succ_pos i)
            rw [ite_eq_right_iff.mpr (by omega)] at hp1 hp2
            have heq := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
            have hle_m := mul_le_mul_of_nonneg_left (hlt_succ (i + 1) (Nat.succ_pos i)).le
              (mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le))
            linarith
        have hsp1 := ih_pol i hi; have hsp2 := ih_pol (i + 1) (Nat.succ_pos i)
        rw [ite_eq_left_iff.mpr (by omega)] at hsp1 hsp2
        have hrhs := horizDiff_eq_of_retransmit params hα0.le hα1 i (j + 1) hsp1 hsp2
        have hm := mul_le_mul_of_nonneg_left (ih_horiz (i + 1) (Nat.succ_pos i)).1
          (mul_nonneg hα0.le params.hp0.le)
        linarith
      · have heq_I1 : i + 1 = I1 := by omega
        have hp2 := hpol (i + 1) (Nat.succ_pos i)
        have hsp1 := ih_pol i hi; have hsp2 := ih_pol (i + 1) (Nat.succ_pos i)
        rw [ite_eq_right_iff.mpr (by omega)] at hp2 hsp2
        rw [ite_eq_left_iff.mpr (by omega)] at hsp1
        have hp1 := hpol i hi
        by_cases hsub : i < subThresholdAlpha params α j
        · rw [ite_eq_left_iff.mpr (by omega)] at hp1
          have hv1 := optDiscVal3Ext_bellman params hα0.le hα1 i j
          have hv2 := optDiscVal3Ext_bellman params hα0.le hα1 (i + 1) j
          have hvs1 := optDiscVal3Ext_bellman params hα0.le hα1 i (j + 1)
          have hvs2 := optDiscVal3Ext_bellman params hα0.le hα1 (i + 1) (j + 1)
          rw [hp1, qVal3Ext_retransmit] at hv1; rw [hp2, qVal3Ext_sleep] at hv2
          rw [hsp1, qVal3Ext_retransmit] at hvs1; rw [hsp2, qVal3Ext_sleep] at hvs2
          have hih := (ih_horiz (i + 1) (Nat.succ_pos i)).1
          rw [horizDiff_def, horizDiff_def] at hih
          have hmj := optDiscVal3Ext_mono_j params hα0.le hα1 (i + 1) (j + 1)
          have hdiff : horizDiff params α i (j + 1) - horizDiff params α i j =
              α * params.p * ((optDiscVal3Ext params α (i + 2) (j + 2) -
                  optDiscVal3Ext params α (i + 1) (j + 2)) -
                (optDiscVal3Ext params α (i + 2) (j + 1) -
                  optDiscVal3Ext params α (i + 1) (j + 1))) +
              α * (1 - params.p) * (optDiscVal3Ext params α (i + 2) (j + 2) -
                optDiscVal3Ext params α (i + 2) (j + 1)) := by
            rw [horizDiff_def, horizDiff_def, hv1, hv2, hvs1, hvs2]; push_cast; ring
          have hm1 : 0 ≤ α * params.p * ((optDiscVal3Ext params α (i + 2) (j + 2) -
              optDiscVal3Ext params α (i + 1) (j + 2)) -
              (optDiscVal3Ext params α (i + 2) (j + 1) -
                optDiscVal3Ext params α (i + 1) (j + 1))) :=
            mul_nonneg (mul_nonneg hα0.le params.hp0.le) (by linarith)
          have hm2 : 0 ≤ α * (1 - params.p) * (optDiscVal3Ext params α (i + 2) (j + 2) -
              optDiscVal3Ext params α (i + 2) (j + 1)) :=
            mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le)) (by linarith)
          linarith
        · rw [ite_eq_right_iff.mpr (by omega)] at hp1
          have heq1 := horizDiff_eq_of_sleep params hα0.le hα1 i j hp1 hp2
          have hvs1 := optDiscVal3Ext_le_qVal3Ext params hα0.le hα1 i (j + 1) .sleep
          have hvs2 := optDiscVal3Ext_bellman params hα0.le hα1 (i + 1) (j + 1)
          rw [qVal3Ext_sleep] at hvs1; rw [hsp2, qVal3Ext_sleep] at hvs2
          have hm := mul_le_mul_of_nonneg_left (ih_horiz (i + 1) (Nat.succ_pos i)).1 hα0.le
          simp only [horizDiff_def, Nat.add_assoc, Nat.reduceAdd] at heq1 hvs1 hvs2 hm ⊢
          linarith
  exact ⟨hle_succ, lt_of_le_of_lt hle_succ hlt_d⟩

private lemma lemma_ij_aux (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (d : ℕ) :
    ∀ j : ℕ, 1 ≤ j → j < jThresholdAlpha params α → jThresholdAlpha params α ≤ j + d + 1 →
      (∀ i, 1 ≤ i → optDiscPolicy3Ext params α i j =
        if i < subThresholdAlpha params α j then .retransmit else .sleep) ∧
      subThresholdAlpha params α j ≤
        (if j + 1 < jThresholdAlpha params α
          then subThresholdAlpha params α (j + 1) else iThresholdAlpha params α) ∧
      (∀ i, 1 ≤ i → horizDiff params α i j ≤ horizDiff params α i (j + 1) ∧
        horizDiff params α i j < diagDiff params α i) := by
  induction d with
  | zero =>
    intro j hj1 hj2 hjd
    obtain rfl : j = jThresholdAlpha params α - 1 := by omega
    rw [ite_eq_right_iff.mpr (by omega)]
    exact lemma_ij_base params hα0 hα1 (by omega)
  | succ d ih =>
    intro j hj1 hj2 hjd
    by_cases hle : jThresholdAlpha params α ≤ j + d + 1
    · exact ih j hj1 hj2 hle
    · have hj_succ_lt : j + 1 < jThresholdAlpha params α := by omega
      have ⟨ih_pol, _, ih_horiz⟩ := ih (j + 1) (by omega) hj_succ_lt (by omega)
      rw [ite_eq_left_iff.mpr (by omega)]
      exact lemma_ij_step params hα0 hα1 ih_pol ih_horiz

/-- Optimal discounted 3-action threshold structure for `1 ≤ j < j_α` (`\label{lemma:ij}`,
Eq. (34)). -/
theorem optDiscPolicy3Ext_threshold_of_lt_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < jThresholdAlpha params α)
    (i : ℕ) (hi : 1 ≤ i) :
    optDiscPolicy3Ext params α i j =
      if i < subThresholdAlpha params α j then .retransmit else .sleep :=
  (lemma_ij_aux params hα0 hα1 (jThresholdAlpha params α - j - 1) j hj1 hj2 (by omega)).1 i hi

/-- Horizontal difference bounds for `1 ≤ j < j_α`: `L_α(i, j) ≤ L_α(i, j + 1) < D_α(i)`. -/
theorem horizDiff_le_succ_of_lt_jAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hj1 : 1 ≤ j)
    (hj2 : j < jThresholdAlpha params α) :
    horizDiff params α i j ≤ horizDiff params α i (j + 1) ∧
      horizDiff params α i j < diagDiff params α i :=
  (lemma_ij_aux params hα0 hα1 (jThresholdAlpha params α - j - 1) j hj1 hj2 (by omega)).2.2 i hi

/-- Monotonicity `I_α(j₁) ≤ I_α(j₂)` for `1 ≤ j₁ ≤ j₂ < j_α`. -/
theorem subThresholdAlpha_mono (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (j₁ j₂ : ℕ) (hj1 : 1 ≤ j₁) (hj12 : j₁ ≤ j₂)
    (hj2 : j₂ < jThresholdAlpha params α) :
    subThresholdAlpha params α j₁ ≤ subThresholdAlpha params α j₂ := by
  induction j₂, hj12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep := (lemma_ij_aux params hα0 hα1 (jThresholdAlpha params α - k - 1) k
      (hj1.trans hk) (by omega) (by omega)).2.1
    rw [ite_eq_left_iff.mpr (by omega)] at hstep
    exact (ih (by omega)).trans hstep

/-- Upper bound `I_α(j) ≤ i_α` for `1 ≤ j < j_α`. -/
theorem subThresholdAlpha_le_iThresholdAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < jThresholdAlpha params α) :
    subThresholdAlpha params α j ≤ iThresholdAlpha params α := by
  have hm := subThresholdAlpha_mono params hα0 hα1 j (jThresholdAlpha params α - 1) hj1
    (by omega) (by omega)
  have htop := (lemma_ij_aux params hα0 hα1 0 (jThresholdAlpha params α - 1)
    (by omega) (by omega) (by omega)).2.1
  rw [ite_eq_right_iff.mpr (by omega)] at htop
  exact hm.trans htop

/-! ### Discounted Threshold Policy and Threshold Ordering `i_α ≤ j_α` -/

/-- Threshold ordering `i_α ≤ j_α`. -/
theorem iThresholdAlpha_le_jThresholdAlpha (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    iThresholdAlpha params α ≤ jThresholdAlpha params α := by
  by_contra hlt
  have hlt' : jThresholdAlpha params α < iThresholdAlpha params α := Nat.lt_of_not_ge hlt
  set jα := jThresholdAlpha params α
  have hpol := optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 le_rfl
    (one_le_jThresholdAlpha params hα0 hα1)
  rw [ite_eq_left_iff.mpr (by omega)] at hpol
  exact absurd hpol (optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 jα jα (Or.inr le_rfl))

/-- Threshold policy parameters `(i_α, j_α, I_α)` representing the optimal `α`-discounted
policy (`\label{proof:average}`, Eq. (52)). -/
noncomputable def discThresholdPolicy (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : ThresholdPolicy where
  θT := iThresholdAlpha params α
  θR := jThresholdAlpha params α
  θSub := subThresholdAlpha params α
  one_le_θT := one_le_iThresholdAlpha params α
  θT_le_θR := iThresholdAlpha_le_jThresholdAlpha params hα0 hα1
  one_le_θSub := fun j _ _ ↦ one_le_subThresholdAlpha params α j
  θSub_le_θT := fun j hj1 hj2 ↦ subThresholdAlpha_le_iThresholdAlpha params hα0 hα1 j hj1 hj2
  θSub_mono := fun j₁ j₂ hj1 hj12 hj2 ↦
    subThresholdAlpha_mono params hα0 hα1 j₁ j₂ hj1 hj12 hj2

/-- Definitional unfolding of `discThresholdPolicy`. -/
theorem discThresholdPolicy_def (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    discThresholdPolicy params hα0 hα1 =
      { θT := iThresholdAlpha params α
        θR := jThresholdAlpha params α
        θSub := subThresholdAlpha params α
        one_le_θT := one_le_iThresholdAlpha params α
        θT_le_θR := iThresholdAlpha_le_jThresholdAlpha params hα0 hα1
        one_le_θSub := fun j _ _ ↦ one_le_subThresholdAlpha params α j
        θSub_le_θT := fun j hj1 hj2 ↦ subThresholdAlpha_le_iThresholdAlpha params hα0 hα1 j hj1 hj2
        θSub_mono := fun j₁ j₂ hj1 hj12 hj2 ↦
          subThresholdAlpha_mono params hα0 hα1 j₁ j₂ hj1 hj12 hj2 } := by
  unfold discThresholdPolicy; rfl

/-- Transmitter AoI threshold `θT` of `discThresholdPolicy` equals `iThresholdAlpha params α`. -/
theorem discThresholdPolicy_θT (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (discThresholdPolicy params hα0 hα1).θT = iThresholdAlpha params α := by
  unfold discThresholdPolicy; rfl

/-- Receiver AoI threshold `θR` of `discThresholdPolicy` equals `jThresholdAlpha params α`. -/
theorem discThresholdPolicy_θR (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (discThresholdPolicy params hα0 hα1).θR = jThresholdAlpha params α := by
  unfold discThresholdPolicy; rfl

/-- Sub-threshold `θSub` of `discThresholdPolicy` equals `subThresholdAlpha params α`. -/
theorem discThresholdPolicy_θSub (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (discThresholdPolicy params hα0 hα1).θSub = subThresholdAlpha params α := by
  unfold discThresholdPolicy; rfl

/-- The canonical discounted-optimal policy `optDiscPolicy params α` coincides pointwise on
`AoIState` with `(discThresholdPolicy params hα0 hα1).toPolicy`. -/
theorem optDiscPolicy_eq_discThresholdPolicy (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (x : AoIState) :
    optDiscPolicy params α x = (discThresholdPolicy params hα0 hα1).toPolicy x := by
  rw [optDiscPolicy_eq_toAction params hα0.le hα1 x, optDiscPolicy3_def]
  by_cases hj : x.aoiR < jThresholdAlpha params α
  · rw [optDiscPolicy3Ext_threshold_of_lt_jAlpha params hα0 hα1 x.aoiR x.one_le_aoiR hj
      x.aoiT x.one_le_aoiT]
    have hj' : x.aoiR < (discThresholdPolicy params hα0 hα1).θR := by rwa [discThresholdPolicy_θR]
    by_cases hi : x.aoiT < subThresholdAlpha params α x.aoiR
    · rw [ite_eq_left_iff.mpr (by omega)]
      have hi' : x.aoiT < (discThresholdPolicy params hα0 hα1).θSub x.aoiR := by
        rwa [discThresholdPolicy_θSub]
      exact (ThresholdPolicy.toPolicy_retransmit_of_lt _ hj' hi').symm
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hi' : (discThresholdPolicy params hα0 hα1).θSub x.aoiR ≤ x.aoiT := by
        rw [discThresholdPolicy_θSub]; exact Nat.le_of_not_lt hi
      exact (ThresholdPolicy.toPolicy_sleep_of_lt _ hj' hi').symm
  · rw [optDiscPolicy3Ext_threshold_of_ge_jAlpha params hα0 hα1 (Nat.le_of_not_lt hj)
      x.one_le_aoiT]
    have hj' : (discThresholdPolicy params hα0 hα1).θR ≤ x.aoiR := by
      rw [discThresholdPolicy_θR]; exact Nat.le_of_not_lt hj
    by_cases hi : x.aoiT < iThresholdAlpha params α
    · rw [ite_eq_left_iff.mpr (by omega)]
      have hi' : x.aoiT < (discThresholdPolicy params hα0 hα1).θT := by
        rwa [discThresholdPolicy_θT]
      exact (ThresholdPolicy.toPolicy_retransmit_of_ge _ hj' hi').symm
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hi' : (discThresholdPolicy params hα0 hα1).θT ≤ x.aoiT := by
        rw [discThresholdPolicy_θT]; exact Nat.le_of_not_lt hi
      exact (ThresholdPolicy.toPolicy_senseTransmit_of_ge _ hj' hi').symm

/-! ### Proposition 3 (`\label{thm:average}`, Eq. (25)) -/

private lemma twoPointPMF_self {β : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : β) :
    twoPointPMF q hq0 hq1 z z = PMF.pure z := by
  ext y; classical
  rw [twoPointPMF_apply, PMF.pure_apply]
  by_cases hy : y = z
  · subst hy; simp [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0]
  · simp [hy]

private lemma diagStateDist_of_ne_senseTransmit (params : StatusUpdateParams)
    (μ : DeterministicPolicy) (hne_so : ∀ x : AoIState, μ x ≠ .senseOnly)
    (hne_st : ∀ x : AoIState, μ x ≠ .senseTransmit) (k : ℕ) :
    stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov AoIState.init k =
      PMF.pure ⟨k + 1, k + 1, Nat.succ_pos k, le_rfl⟩ := by
  let d : ℕ → AoIState := fun m ↦ ⟨m + 1, m + 1, Nat.succ_pos m, le_rfl⟩
  change stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov AoIState.init k =
    PMF.pure (d k)
  induction k with
  | zero => rw [stateDistAt_zero]; rfl
  | succ m ih =>
    rw [stateDistAt_succ, ih, PMF.pure_bind, DeterministicPolicy.toMarkov_apply, PMF.pure_bind,
      transitionPMF_def]
    have h1 : (d m).ofNextSlotAges (μ (d m)).sense (μ (d m)).transmit true = d (m + 1) := by
      cases hu : μ (d m) with
      | sleep => ext <;> simp [d]
      | retransmit => ext <;> simp [d]
      | senseOnly => exact absurd hu (hne_so (d m))
      | senseTransmit => exact absurd hu (hne_st (d m))
    have h2 : (d m).ofNextSlotAges (μ (d m)).sense (μ (d m)).transmit false = d (m + 1) := by
      cases hu : μ (d m) with
      | sleep => ext <;> simp [d]
      | retransmit => ext <;> simp [d]
      | senseOnly => exact absurd hu (hne_so (d m))
      | senseTransmit => exact absurd hu (hne_st (d m))
    rw [h1, h2, twoPointPMF_self]

private lemma exists_senseTransmit_of_hasAvgCost (params : StatusUpdateParams)
    (μ : DeterministicPolicy) (gStar : ℝ) (hne_so : ∀ x : AoIState, μ x ≠ .senseOnly)
    (havg : HasAvgCost params μ.toMarkov AoIState.init gStar) :
    ∃ x' : AoIState, μ x' = .senseTransmit := by
  by_contra hnone; push Not at hnone
  have hstage : ∀ k : ℕ, (k : ℝ) + 1 ≤ stageExpectedCost params μ.toMarkov AoIState.init k := by
    intro k; rw [stageExpectedCost_def, diagStateDist_of_ne_senseTransmit params μ hne_so hnone k]
    classical
    let d_k : AoIState := ⟨k + 1, k + 1, Nat.succ_pos k, le_rfl⟩
    have hrew1 : (fun x : AoIState ↦ (PMF.pure d_k x).toReal *
        ∑' u : StatusUpdateAction, (μ.toMarkov k x u).toReal * stageCost params x u) =
        fun x ↦ if x = d_k then
          ∑' u : StatusUpdateAction, (μ.toMarkov k x u).toReal * stageCost params x u else 0 := by
      ext x; rw [PMF.pure_apply]; split_ifs with h <;> simp [h]
    have hrew2 : (fun u : StatusUpdateAction ↦
        (μ.toMarkov k d_k u).toReal * stageCost params d_k u) =
        fun u ↦ if u = μ d_k then stageCost params d_k (μ d_k) else 0 := by
      ext u; rw [DeterministicPolicy.toMarkov_apply, PMF.pure_apply]; split_ifs with h <;> simp [h]
    rw [hrew1, tsum_ite_eq, hrew2, tsum_ite_eq, stageCost_def]
    have hω : 0 ≤ params.ω * stageEnergy params (μ d_k) :=
      mul_nonneg params.hω.le (stageEnergy_nonneg params (μ d_k))
    dsimp [d_k]; push_cast; linarith
  have hsum_id : ∀ K : ℕ, (K : ℝ) * ((K : ℝ) + 1) ≤
      2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) := by
    intro K; induction K with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ]; push_cast; linarith
  have havg_ge : ∀ K : ℕ, 1 ≤ K →
      ((K : ℝ) + 1) / 2 ≤ finiteHorizonAvgCost params μ.toMarkov AoIState.init K := by
    intro K hK; have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hfh : finiteHorizonAvgCost params μ.toMarkov AoIState.init K =
        (∑ k ∈ Finset.range K, stageExpectedCost params μ.toMarkov AoIState.init k) / K := rfl
    rw [hfh, le_div_iff₀ hK_pos]
    have hsum_le : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ≤
        ∑ k ∈ Finset.range K, stageExpectedCost params μ.toMarkov AoIState.init k :=
      Finset.sum_le_sum fun k _ ↦ hstage k
    nlinarith [hsum_id K]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (havg.eventually (gt_mem_nhds (by linarith :
    gStar < gStar + 1)))
  set K := max (max K₀ 1) (Nat.ceil (2 * (gStar + 1)) + 1)
  have hK1 : 1 ≤ K := le_trans (le_max_right K₀ 1) (le_max_left _ _)
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left K₀ 1) (le_max_left _ _)
  have hK_gt : 2 * (gStar + 1) < (K : ℝ) + 1 := by
    have hceil : 2 * (gStar + 1) ≤ (Nat.ceil (2 * (gStar + 1)) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (2 * (gStar + 1)) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right (max K₀ 1) (Nat.ceil (2 * (gStar + 1)) + 1)
    push_cast at hcast; linarith
  linarith [hK₀ K hKK₀, havg_ge K hK1]

/-- Proposition 3 (`\label{thm:average}`, Eq. (25)): There exists an average-cost optimal
multi-threshold stationary deterministic policy `tp : ThresholdPolicy` and optimal average cost
`gStar : ℝ` achieving `HasAvgCost` from every initial state and minimizing `avgCostLimsup`
(and any existing `HasAvgCost`) across all Markov policies. -/
theorem exists_threshold_optimal_avgPolicy (params : StatusUpdateParams) :
    ∃ (tp : ThresholdPolicy) (gStar : ℝ),
      (∀ x₀ : AoIState, HasAvgCost params tp.toPolicy.toMarkov x₀ gStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState),
        avgCostLimsup params tp.toPolicy.toMarkov x₀ ≤ avgCostLimsup params π x₀) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ},
        HasAvgCost params π x₀ c → gStar ≤ c) := by
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    dsimp [α]; linarith
  have hα_lt1 : ∀ n, α n < 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    dsimp [α]; linarith [one_div_pos.mpr hn]
  have hα_lim : Filter.Tendsto α Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [α] using tendsto_const_nhds.sub hdiv
  obtain ⟨φ, μ, gStar, _, hμ_lim, hμ_ne, havg, hopt_limsup, hopt_has⟩ :=
    vanishing_discount_converges params α (fun n ↦ (hα_pos n).le) hα_lt1 hα_lim
  let δ : ℕ → ℝ := fun n ↦ α (φ n)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ hα_pos (φ n)
  have hδ_lt1 : ∀ n, δ n < 1 := fun n ↦ hα_lt1 (φ n)
  obtain ⟨x', hx'⟩ := exists_senseTransmit_of_hasAvgCost params μ gStar hμ_ne (havg AoIState.init)
  set j' := x'.aoiR
  let A' := {x : AoIState // x.aoiR ≤ j'}
  have hfinA' : Finite A' := by
    let f : A' → Fin (j' + 1) × Fin (j' + 1) := fun x ↦
      (⟨x.1.aoiT, Nat.lt_succ_of_le (x.1.aoiT_le_aoiR.trans x.2)⟩,
       ⟨x.1.aoiR, Nat.lt_succ_of_le x.2⟩)
    refine Finite.of_injective f fun x y hxy ↦ ?_
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    exact Subtype.ext (AoIState.ext hxy.1 hxy.2)
  let _instFintype : Fintype A' := Fintype.ofFinite A'
  choose Nx hNx using fun x : A' ↦ hμ_lim x.1
  set N₀ := Finset.univ.sup Nx
  have hN₀ : ∀ n ≥ N₀, ∀ x : AoIState, x.aoiR ≤ j' → optDiscPolicy params (δ n) x = μ x :=
    fun n hn x hx ↦ hNx ⟨x, hx⟩ n ((Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : A'))).trans hn)
  set tp := discThresholdPolicy params (hδ_pos N₀) (hδ_lt1 N₀)
  have hj_le_j' : ∀ n ≥ N₀, jThresholdAlpha params (δ n) ≤ j' := fun n hn ↦ by
    have hpol := hN₀ n hn x' le_rfl
    rw [hx', optDiscPolicy_eq_discThresholdPolicy params (hδ_pos n) (hδ_lt1 n) x'] at hpol
    by_contra hlt
    have hlt' : x'.aoiR < (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).θR := by
      rw [discThresholdPolicy_θR]; exact Nat.lt_of_not_ge hlt
    by_cases hsub : x'.aoiT < (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).θSub x'.aoiR
    · rw [ThresholdPolicy.toPolicy_retransmit_of_lt _ hlt' hsub] at hpol; cases hpol
    · rw [ThresholdPolicy.toPolicy_sleep_of_lt _ hlt' (Nat.le_of_not_lt hsub)] at hpol; cases hpol
  have hi_le_j' : ∀ n ≥ N₀, iThresholdAlpha params (δ n) ≤ j' := fun n hn ↦
    (iThresholdAlpha_le_jThresholdAlpha params (hδ_pos n) (hδ_lt1 n)).trans (hj_le_j' n hn)
  have hθT_eq : ∀ n ≥ N₀, iThresholdAlpha params (δ n) = tp.θT := fun n hn ↦ by
    have hcol : ∀ i (hi : 1 ≤ i) (hij : i ≤ j'),
        (if i < iThresholdAlpha params (δ n) then StatusUpdateAction.retransmit
          else .senseTransmit) =
        (if i < tp.θT then .retransmit else .senseTransmit) := by
      intro i hi hij
      let y : AoIState := ⟨i, j', hi, hij⟩
      have hy : optDiscPolicy params (δ n) y = optDiscPolicy params (δ N₀) y :=
        (hN₀ n hn y le_rfl).trans (hN₀ N₀ le_rfl y le_rfl).symm
      rw [optDiscPolicy_eq_discThresholdPolicy params (hδ_pos n) (hδ_lt1 n) y,
        optDiscPolicy_eq_discThresholdPolicy params (hδ_pos N₀) (hδ_lt1 N₀) y] at hy
      have hjn : (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).θR ≤ y.aoiR := by
        rw [discThresholdPolicy_θR]; exact hj_le_j' n hn
      have hj0 : tp.θR ≤ y.aoiR := by
        dsimp [tp]; rw [discThresholdPolicy_θR]; exact hj_le_j' N₀ le_rfl
      have hyn : (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).toPolicy y =
          if i < iThresholdAlpha params (δ n) then .retransmit else .senseTransmit := by
        split_ifs with hlt
        · exact ThresholdPolicy.toPolicy_retransmit_of_ge _ hjn (by
            simpa [y, discThresholdPolicy_θT] using hlt)
        · exact ThresholdPolicy.toPolicy_senseTransmit_of_ge _ hjn (by
            rw [discThresholdPolicy_θT]; exact Nat.le_of_not_lt hlt)
      have hy0 : tp.toPolicy y = if i < tp.θT then .retransmit else .senseTransmit := by
        split_ifs with hlt
        · exact ThresholdPolicy.toPolicy_retransmit_of_ge _ hj0 hlt
        · exact ThresholdPolicy.toPolicy_senseTransmit_of_ge _ hj0 (Nat.le_of_not_lt hlt)
      rwa [hyn, hy0] at hy
    have hle1 : tp.θT ≤ iThresholdAlpha params (δ n) := by
      have h := hcol (iThresholdAlpha params (δ n)) (one_le_iThresholdAlpha params (δ n))
        (hi_le_j' n hn)
      simp only [lt_self_iff_false, ↓reduceIte] at h
      by_contra hlt; rw [ite_eq_left_iff.mpr (by omega)] at h; cases h
    have hle2 : iThresholdAlpha params (δ n) ≤ tp.θT := by
      have h := hcol tp.θT tp.one_le_θT (by
        dsimp [tp]; rw [discThresholdPolicy_θT]; exact hi_le_j' N₀ le_rfl)
      simp only [lt_self_iff_false, ↓reduceIte] at h
      by_contra hlt; rw [ite_eq_left_iff.mpr (by omega)] at h; cases h
    exact le_antisymm hle2 hle1
  have hμ_eq : μ = tp.toPolicy := by
    ext x
    by_cases hx : x.aoiR ≤ j'
    · rw [← hN₀ N₀ le_rfl x hx, optDiscPolicy_eq_discThresholdPolicy params (hδ_pos N₀)
        (hδ_lt1 N₀) x]
    · obtain ⟨Nx, hNx⟩ := hμ_lim x
      set n := max N₀ Nx
      have hn0 : N₀ ≤ n := le_max_left N₀ Nx
      rw [← hNx n (le_max_right N₀ Nx), optDiscPolicy_eq_discThresholdPolicy params (hδ_pos n)
        (hδ_lt1 n) x]
      have hj_gt : j' < x.aoiR := Nat.lt_of_not_ge hx
      have hjn : (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).θR ≤ x.aoiR := by
        rw [discThresholdPolicy_θR]; exact (hj_le_j' n hn0).trans hj_gt.le
      have hj0 : tp.θR ≤ x.aoiR := by
        dsimp [tp]; rw [discThresholdPolicy_θR]; exact (hj_le_j' N₀ le_rfl).trans hj_gt.le
      have hin : (discThresholdPolicy params (hδ_pos n) (hδ_lt1 n)).θT = tp.θT := by
        rw [discThresholdPolicy_θT]; exact hθT_eq n hn0
      by_cases hi : x.aoiT < tp.θT
      · rw [ThresholdPolicy.toPolicy_retransmit_of_ge _ hjn (hin ▸ hi),
          ThresholdPolicy.toPolicy_retransmit_of_ge _ hj0 hi]
      · have hge := Nat.le_of_not_lt hi
        rw [ThresholdPolicy.toPolicy_senseTransmit_of_ge _ hjn (hin ▸ hge),
          ThresholdPolicy.toPolicy_senseTransmit_of_ge _ hj0 hge]
  subst hμ_eq
  exact ⟨tp, gStar, havg, hopt_limsup, hopt_has⟩

end Papers.arxiv_2108_06007
