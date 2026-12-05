module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2106_08610.RatioTest

import Papers.arxiv_2106_08610.ButmanReductions

/-!
# Feasible-Set Bounds, Nonzero-Gain Ratio Suprema, and Finite-Horizon Rate Hierarchy

This module establishes nonemptiness and uniform upper bounds for the linear-feedback optimization
feasible sets, proves the equivalence of general-gain and everywhere-nonzero-gain ratio-form
suprema under strictly positive power budgets, proves exact equality `(P2) = (B2)` across all
finite blocklengths (with blocklength monotonicity, asymptotic limit, and refutation of strict
`(P2) > (B2)` claims), proves exact equality `(P1) = (B1)` for all nonzero poles $c \ne 0$, and
establishes the strict finite-horizon gap `(P2) = (B2) < (B1) = (P1)` at blocklength $n = 2$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.butmanMutualInfoFormula_le_of_stepPowerRec_le`,
  `nonempty_butmanMutualInfoFormula_total`, `bddAbove_butmanMutualInfoFormula_total`,
  `nonempty_butmanMutualInfoFormula_pointwise`, `bddAbove_butmanMutualInfoFormula_pointwise`,
  `nonempty_butmanP1_feasible`, `bddAbove_butmanP1_feasible`, `nonempty_butmanP2_feasible`,
  `bddAbove_butmanP2_feasible`, `nonempty_butmanB1_feasible`, `bddAbove_butmanB1_feasible`:
  explicit deterministic bounds, nonemptiness, and boundedness above of all feasible sets.
* `Papers.arxiv_2106_08610.sSup_butmanMutualInfoFormula_total_eq_ne_zero`,
  `sSup_butmanMutualInfoFormula_pointwise_eq_ne_zero`: equality of the mutual-information supremum
  over all gain sequences and over everywhere-nonzero gain sequences in ratio form when the power
  budget is strictly positive.
* `Papers.arxiv_2106_08610.butmanP2Rate_eq_butmanB2Rate`,
  `no_butmanP2_strictly_exceeds_butmanB2Rate`, `butmanP2Rate_mono`, `tendsto_butmanP2Rate`:
  global optimality of `(B2)` for `(P2)` at every blocklength $n$, impossibility of strictly
  exceeding `(B2)` under constant step powers, blocklength monotonicity, and asymptotic limit.
* `Papers.arxiv_2106_08610.butmanB2Rate_le_butmanB1Rate`, `butmanB1Rate_le_butmanP1Rate`,
  `butmanP2Rate_le_butmanP1Rate`, `butmanP1Rate_eq_butmanB1Rate`,
  `butmanB2Rate_strict_lt_butmanB1Rate_fig3`, `butmanB2Rate_strict_lt_butmanB1Rate_two`:
  complete finite-horizon rate hierarchy `(P2) = (B2) ≤ (B1) = (P1)` for $c \ne 0$ and strict
  separation `(B2) < (B1)` at blocklength $n = 2$ (including at $K_W = 1$, $c = 1/2$).

## Source correspondence

* `arXiv:2106.08610v1`, Section I-B (Theorem `\ref{thm_bg_1}` parts (a)--(b)), Section I-C
  (Fact 7 `\label{ihara_8_ap}`--`\label{ihara_8_app}`), and Section I-D (`\label{sect:sim}`,
  Figure `\ref{fig:comparison2}`, blocklength monotonicity of `(P2)` at L708, and Observation 1.2
  at L970--972).

## Formalization Notes

See `README.md#formalization-notes` for the resolution of Observation 1.2: under constant
step-power constraints $\kappa_k = \kappa$, `butmanP2Rate_eq_butmanB2Rate` and
`no_butmanP2_strictly_exceeds_butmanB2Rate` show `(P2) = (B2)` identically, whereas under total
average power constraints `butmanB2Rate_strict_lt_butmanB1Rate_fig3` shows `(B2) < (B1) = (P1)`.
-/

public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2106_08610

/-! ### Boundedness and Nonemptiness of Linear-Feedback Feasible Sets -/

/-- Explicit deterministic upper bound on `butmanMutualInfoFormula` whenever every step power
$\kappa_k$ ($k < n$) is bounded above by $B$. -/
theorem butmanMutualInfoFormula_le_of_stepPowerRec_le {KΘ KV₁ B : ℝ} {KW c g : ℕ → ℝ} {n : ℕ}
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) :
    (∀ k < n, stepPowerRec KΘ KV₁ KW c g k ≤ B) →
      butmanMutualInfoFormula KΘ KV₁ KW c g n ≤
        match n with
        | 0 => 0
        | m + 1 =>
            2⁻¹ * Real.log ((B + KV₁) / KV₁) +
              2⁻¹ * ∑ k ∈ range m,
                Real.log ((2 * (1 + c (k + 1) ^ 2) * B + KW (k + 1)) / KW (k + 1)) := by
  intro hg
  cases n with
  | zero => rw [butmanMutualInfoFormula_zero]
  | succ m =>
    rw [butmanMutualInfoFormula_succ]
    have h0_le : stepPowerRec KΘ KV₁ KW c g 0 ≤ B := hg 0 (Nat.zero_lt_succ m)
    rw [stepPowerRec_zero] at h0_le
    have hlog0 : Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) ≤ Real.log ((B + KV₁) / KV₁) :=
      Real.log_le_log (div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁) hKV₁)
        (div_le_div_of_nonneg_right (by linarith) hKV₁.le)
    have hgk_mse : ∀ k < m + 1, g k ^ 2 * mseRec KΘ KV₁ KW c g k ≤ B := by
      rintro (_ | k) hk
      · exact (mul_le_mul_of_nonneg_left (mseRec_zero_le KW c g hKΘ hKV₁)
          (sq_nonneg _)).trans h0_le
      · exact (mul_le_mul_of_nonneg_left (mseRec_succ_le hKΘ hKV₁ hKW k) (sq_nonneg _)).trans
          ((stepPowerRec_succ KΘ KV₁ KW c g k).symm.le.trans (hg (k + 1) hk))
    have hsum : ∑ k ∈ range m,
          Real.log (((g (k + 1) - c (k + 1) * g k) ^ 2 *
            mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1)) ≤
        ∑ k ∈ range m,
          Real.log ((2 * (1 + c (k + 1) ^ 2) * B + KW (k + 1)) / KW (k + 1)) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < m := mem_range.mp hk
      have hm_nn : 0 ≤ mseRec KΘ KV₁ KW c g k := mseRec_nonneg hKΘ hKV₁ hKW k
      have hsq_le : (g (k + 1) - c (k + 1) * g k) ^ 2 ≤
          2 * g (k + 1) ^ 2 + 2 * c (k + 1) ^ 2 * g k ^ 2 := by
        nlinarith [sq_nonneg (g (k + 1) + c (k + 1) * g k)]
      have hstep1 : g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k ≤ B := by
        rw [← stepPowerRec_succ]; exact hg (k + 1) (by omega)
      have hstep0 : g k ^ 2 * mseRec KΘ KV₁ KW c g k ≤ B := hgk_mse k (by omega)
      have hprod_le : (g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k ≤
          2 * (1 + c (k + 1) ^ 2) * B := by
        have hmul := mul_le_mul_of_nonneg_right hsq_le hm_nn
        nlinarith [sq_nonneg (c (k + 1))]
      exact Real.log_le_log (div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg _) hm_nn) (hKW k)) (hKW k))
        (div_le_div_of_nonneg_right (by linarith) (hKW k).le)
    linarith

private theorem stepPowerRec_zero_gain (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ) (k : ℕ) :
    stepPowerRec KΘ KV₁ KW c (fun _ ↦ 0) k = 0 := by
  cases k <;> simp [stepPowerRec_zero, stepPowerRec_succ]

private theorem butmanMutualInfoFormula_zero_gain {KV₁ : ℝ} (KΘ : ℝ) {KW : ℕ → ℝ} (c : ℕ → ℝ)
    (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (n : ℕ) :
    butmanMutualInfoFormula KΘ KV₁ KW c (fun _ ↦ 0) n = 0 := by
  cases n with
  | zero => rw [butmanMutualInfoFormula_zero]
  | succ m =>
    rw [butmanMutualInfoFormula_succ]
    have h0 : ((0 : ℝ) ^ 2 * KΘ + KV₁) / KV₁ = 1 := by have := hKV₁.ne'; field_simp; ring
    have hsum : ∑ k ∈ range m, Real.log ((((0 : ℝ) - c (k + 1) * 0) ^ 2 *
        mseRec KΘ KV₁ KW c (fun _ ↦ 0) k + KW (k + 1)) / KW (k + 1)) = 0 :=
      sum_eq_zero fun k _ ↦ by
        have hk1 : (((0 : ℝ) - c (k + 1) * 0) ^ 2 *
            mseRec KΘ KV₁ KW c (fun _ ↦ 0) k + KW (k + 1)) / KW (k + 1) = 1 := by
          have := (hKW k).ne'; field_simp; ring
        rw [hk1, Real.log_one]
    rw [h0, Real.log_one, hsum]; ring

private theorem avg_butmanStepPower_le_of_eq {KW c κ : ℝ} {g : ℕ → ℝ} {n : ℕ}
    (hκ : 0 ≤ κ) (hpow : ∀ k < n, butmanStepPower KW c g k = κ) :
    (1 / (n : ℝ)) * (∑ k ∈ range n, butmanStepPower KW c g k) ≤ κ := by
  cases n with
  | zero => simp [hκ]
  | succ m =>
    have hsum : ∑ k ∈ range (m + 1), butmanStepPower KW c g k = ((m + 1 : ℕ) : ℝ) * κ := by
      rw [sum_congr rfl fun k hk ↦ hpow k (mem_range.mp hk), sum_const, card_range, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]

/-- The total-average-power feasible set of `butmanMutualInfoFormula` is nonempty whenever
$\kappa \ge 0$. -/
theorem nonempty_butmanMutualInfoFormula_total {KV₁ κ : ℝ} (KΘ : ℝ) {KW : ℕ → ℝ} (c : ℕ → ℝ)
    (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (hκ : 0 ≤ κ) (n : ℕ) :
    {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n}.Nonempty :=
  ⟨0, fun _ ↦ 0, by simp [stepPowerRec_zero_gain, hκ],
    (butmanMutualInfoFormula_zero_gain KΘ c hKV₁ hKW n).symm⟩

/-- The total-average-power feasible set of `butmanMutualInfoFormula` is bounded above. -/
theorem bddAbove_butmanMutualInfoFormula_total {KΘ KV₁ : ℝ} (κ : ℝ) {KW : ℕ → ℝ} (c : ℕ → ℝ)
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (n : ℕ) :
    BddAbove {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n} := by
  let B : ℝ := (n : ℝ) * κ
  refine ⟨match n with
    | 0 => 0
    | m + 1 =>
        2⁻¹ * Real.log ((B + KV₁) / KV₁) +
          2⁻¹ * ∑ k ∈ range m,
            Real.log ((2 * (1 + c (k + 1) ^ 2) * B + KW (k + 1)) / KW (k + 1)), ?_⟩
  rintro r ⟨g, hpow, rfl⟩
  refine butmanMutualInfoFormula_le_of_stepPowerRec_le hKΘ hKV₁ hKW fun k hk ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk)
  have hsum_le : ∑ j ∈ range n, stepPowerRec KΘ KV₁ KW c g j ≤ B := by
    have := mul_le_mul_of_nonneg_left hpow hn_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
  exact (single_le_sum (fun j _ ↦ stepPowerRec_nonneg hKΘ hKV₁ hKW j) (mem_range.mpr hk)).trans
    hsum_le

/-- The pointwise-power feasible set of `butmanMutualInfoFormula` indexed by `Fin n` is
nonempty when $\kappa_k \ge 0$ for all $k$. -/
theorem nonempty_butmanMutualInfoFormula_pointwise {KV₁ : ℝ} (KΘ : ℝ) {KW : ℕ → ℝ} (c : ℕ → ℝ)
    {n : ℕ} {κ : Fin n → ℝ} (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1))
    (hκ : ∀ k : Fin n, 0 ≤ κ k) :
    {r : ℝ | ∃ g : ℕ → ℝ, (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n}.Nonempty :=
  ⟨0, fun _ ↦ 0, fun k ↦ by rw [stepPowerRec_zero_gain]; exact hκ k,
    (butmanMutualInfoFormula_zero_gain KΘ c hKV₁ hKW n).symm⟩

/-- The pointwise-power feasible set of `butmanMutualInfoFormula` indexed by `Fin n` is
bounded above when $\kappa_k \ge 0$ for all $k$. -/
theorem bddAbove_butmanMutualInfoFormula_pointwise {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ)
    {n : ℕ} {κ : Fin n → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1))
    (hκ : ∀ k : Fin n, 0 ≤ κ k) :
    BddAbove {r : ℝ | ∃ g : ℕ → ℝ, (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n} := by
  let B : ℝ := ∑ j : Fin n, κ j
  cases n with
  | zero => refine ⟨0, fun r ⟨g, _, hr⟩ ↦ by rw [hr, butmanMutualInfoFormula_zero]⟩
  | succ m =>
    refine ⟨2⁻¹ * Real.log ((B + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range m,
          Real.log ((2 * (1 + c (k + 1) ^ 2) * B + KW (k + 1)) / KW (k + 1)), ?_⟩
    rintro r ⟨g, hpow, rfl⟩
    refine butmanMutualInfoFormula_le_of_stepPowerRec_le hKΘ hKV₁ hKW fun k hk ↦ ?_
    exact (hpow ⟨k, hk⟩).trans (single_le_sum (fun j _ ↦ hκ j) (mem_univ (⟨k, hk⟩ : Fin (m + 1))))

/-- Nonemptiness of the feasible rate set for `(P1)`. -/
theorem nonempty_butmanP1_feasible {KW κ : ℝ} (c : ℝ) (hKW : 0 < KW) (hκ : 0 ≤ κ) (n : ℕ) :
    {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, butmanStepPower KW c g k) ≤ κ ∧
      r = (1 / (n : ℝ)) *
        butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}.Nonempty :=
  ⟨0, fun _ ↦ 0, by simp [butmanStepPower_apply, stepPowerRec_zero_gain, hκ],
    by rw [butmanMutualInfoFormula_zero_gain 1 (fun _ ↦ c) hKW (fun _ ↦ hKW) n, mul_zero]⟩

/-- Boundedness above of the feasible rate set for `(P1)`. -/
theorem bddAbove_butmanP1_feasible {KW : ℝ} (c κ : ℝ) (hKW : 0 < KW) (n : ℕ) :
    BddAbove {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, butmanStepPower KW c g k) ≤ κ ∧
      r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} := by
  obtain ⟨M, hM⟩ := bddAbove_butmanMutualInfoFormula_total (KΘ := 1) (KV₁ := KW)
    κ (KW := fun _ ↦ KW) (fun _ ↦ c) zero_lt_one hKW (fun _ ↦ hKW) n
  refine ⟨(1 / (n : ℝ)) * M, fun r ⟨g, hpow, hr⟩ ↦ ?_⟩
  rw [hr]
  exact mul_le_mul_of_nonneg_left (hM ⟨g, by simpa [butmanStepPower_apply] using hpow, rfl⟩)
    (by positivity)

/-- Nonemptiness of the feasible rate set for `(P2)`. -/
theorem nonempty_butmanP2_feasible {KW κ : ℝ} (c : ℝ) (hKW : 0 < KW) (hκ : 0 ≤ κ) (n : ℕ) :
    {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, butmanStepPower KW c g k = κ) ∧
      r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}.Nonempty :=
  ⟨_, butmanB2Gains KW c κ, fun k _ ↦ butmanStepPower_butmanB2Gains c hKW hκ k, rfl⟩

/-- Boundedness above of the feasible rate set for `(P2)`. -/
theorem bddAbove_butmanP2_feasible {KW κ : ℝ} (c : ℝ) (hKW : 0 < KW) (hκ : 0 ≤ κ) (n : ℕ) :
    BddAbove {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, butmanStepPower KW c g k = κ) ∧
      r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} :=
  (bddAbove_butmanP1_feasible c κ hKW n).mono (by
    rintro _ ⟨g, hpow, hr⟩
    exact ⟨g, avg_butmanStepPower_le_of_eq hκ hpow, hr⟩)

/-- Nonemptiness of the feasible rate set for `(B1)`. -/
theorem nonempty_butmanB1_feasible {KW κ : ℝ} (c : ℝ) (hKW : 0 < KW) (hκ : 0 ≤ κ) (n : ℕ) :
    {r : ℝ | ∃ g : ℕ → ℝ, IsButmanSignStrategy c n g ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, butmanStepPower KW c g k) ≤ κ ∧
      r = (1 / (n : ℝ)) *
        butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}.Nonempty :=
  ⟨0, fun _ ↦ 0, by rw [isButmanSignStrategy_iff]; intro _ _; simp,
    by simp [butmanStepPower_apply, stepPowerRec_zero_gain, hκ],
    by rw [butmanMutualInfoFormula_zero_gain 1 (fun _ ↦ c) hKW (fun _ ↦ hKW) n, mul_zero]⟩

/-- Boundedness above of the feasible rate set for `(B1)`. -/
theorem bddAbove_butmanB1_feasible {KW : ℝ} (c κ : ℝ) (hKW : 0 < KW) (n : ℕ) :
    BddAbove {r : ℝ | ∃ g : ℕ → ℝ, IsButmanSignStrategy c n g ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, butmanStepPower KW c g k) ≤ κ ∧
      r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} :=
  (bddAbove_butmanP1_feasible c κ hKW n).mono (by
    rintro _ ⟨g, _, hp, hr⟩
    exact ⟨g, hp, hr⟩)

/-! ### Nonzero-Gain Perturbation Family and Ratio-Form Supremum Equivalences -/

private noncomputable def sgnOrOne (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem sgnOrOne_sq (x : ℝ) : (sgnOrOne x) ^ 2 = 1 := by
  unfold sgnOrOne; split_ifs <;> norm_num

private theorem sgnOrOne_mul_abs (x : ℝ) : sgnOrOne x * |x| = x := by
  unfold sgnOrOne; split_ifs with hx
  · rw [abs_of_nonneg hx, one_mul]
  · push Not at hx; rw [abs_of_neg hx]; ring

private noncomputable def pertState (KΘ KV₁ : ℝ) (KW c g q : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      let g0 := sgnOrOne (g 0) *
        Real.sqrt (((1 - ε) * stepPowerRec KΘ KV₁ KW c g 0 + ε * q 0) / KΘ)
      (g0, (KΘ * KV₁) / (g0 ^ 2 * KΘ + KV₁))
  | k + 1 =>
      let prev := pertState KΘ KV₁ KW c g q ε k
      let gk1 := sgnOrOne (g (k + 1)) *
        Real.sqrt (((1 - ε) * stepPowerRec KΘ KV₁ KW c g (k + 1) + ε * q (k + 1)) / prev.2)
      (gk1, (KW (k + 1) * prev.2) / ((gk1 - c (k + 1) * prev.1) ^ 2 * prev.2 + KW (k + 1)))

private noncomputable def pertGains (KΘ KV₁ : ℝ) (KW c g q : ℕ → ℝ) (ε : ℝ) (k : ℕ) : ℝ :=
  (pertState KΘ KV₁ KW c g q ε k).1

private theorem pertState_snd_eq (KΘ KV₁ : ℝ) (KW c g q : ℕ → ℝ) (ε : ℝ) (k : ℕ) :
    (pertState KΘ KV₁ KW c g q ε k).2 =
      mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k := by
  induction k with
  | zero => rw [mseRec_zero]; rfl
  | succ k ih => rw [mseRec_succ, ← ih]; rfl

private theorem pertGains_zero_eq (KΘ KV₁ : ℝ) (KW c g q : ℕ → ℝ) (ε : ℝ) :
    pertGains KΘ KV₁ KW c g q ε 0 =
      sgnOrOne (g 0) * Real.sqrt (((1 - ε) * stepPowerRec KΘ KV₁ KW c g 0 + ε * q 0) / KΘ) :=
  rfl

private theorem pertGains_succ_eq (KΘ KV₁ : ℝ) (KW c g q : ℕ → ℝ) (ε : ℝ) (k : ℕ) :
    pertGains KΘ KV₁ KW c g q ε (k + 1) =
      sgnOrOne (g (k + 1)) *
        Real.sqrt (((1 - ε) * stepPowerRec KΘ KV₁ KW c g (k + 1) + ε * q (k + 1)) /
          mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k) := by
  change sgnOrOne (g (k + 1)) *
      Real.sqrt (((1 - ε) * stepPowerRec KΘ KV₁ KW c g (k + 1) + ε * q (k + 1)) /
        (pertState KΘ KV₁ KW c g q ε k).2) = _
  rw [pertState_snd_eq]

private theorem mseRec_congr_prefix {KΘ KV₁ : ℝ} {KW c f₁ f₂ : ℕ → ℝ} :
    ∀ k, (∀ j ≤ k, f₁ j = f₂ j) → mseRec KΘ KV₁ KW c f₁ k = mseRec KΘ KV₁ KW c f₂ k
  | 0, h => by rw [mseRec_zero, mseRec_zero, h 0 le_rfl]
  | k + 1, h => by
    rw [mseRec_succ, mseRec_succ, mseRec_congr_prefix k fun j hj ↦ h j (Nat.le_succ_of_le hj),
      h k (Nat.le_succ k), h (k + 1) le_rfl]

private theorem pertGains_at_zero {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g q : ℕ → ℝ)
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) :
    pertGains KΘ KV₁ KW c g q 0 = g := by
  have hrec : ∀ k j, j ≤ k → pertGains KΘ KV₁ KW c g q 0 j = g j := fun k ↦ by
    induction k with
    | zero =>
      intro j hj; obtain rfl := Nat.le_zero.mp hj
      rw [pertGains_zero_eq, sub_zero, one_mul, zero_mul, add_zero, stepPowerRec_zero,
        mul_div_cancel_right₀ _ hKΘ.ne', Real.sqrt_sq_eq_abs, sgnOrOne_mul_abs]
    | succ k ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hle | rfl
      · exact ih j hle
      · rw [pertGains_succ_eq, mseRec_congr_prefix k ih, sub_zero, one_mul, zero_mul, add_zero,
          stepPowerRec_succ, mul_div_cancel_right₀ _ (mseRec_pos hKΘ hKV₁ hKW k).ne',
          Real.sqrt_sq_eq_abs, sgnOrOne_mul_abs]
  ext k; exact hrec k k le_rfl

private theorem continuous_pertGains_and_mseRec {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g q : ℕ → ℝ)
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    Continuous (fun ε ↦ pertGains KΘ KV₁ KW c g q ε k) ∧
      Continuous (fun ε ↦ mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k) := by
  induction k with
  | zero =>
    have hg0 : Continuous (fun ε ↦ pertGains KΘ KV₁ KW c g q ε 0) := by
      simp_rw [pertGains_zero_eq]
      exact continuous_const.mul (Real.continuous_sqrt.comp
        (((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).div_const KΘ))
    refine ⟨hg0, ?_⟩
    simp_rw [mseRec_zero]
    exact continuous_const.div (((hg0.pow 2).mul continuous_const).add continuous_const)
      fun _ ↦ (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁).ne'
  | succ k ih =>
    obtain ⟨hgk, hmk⟩ := ih
    have hgk1 : Continuous (fun ε ↦ pertGains KΘ KV₁ KW c g q ε (k + 1)) := by
      simp_rw [pertGains_succ_eq]
      exact continuous_const.mul (Real.continuous_sqrt.comp
        (((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).div hmk
          fun _ ↦ (mseRec_pos hKΘ hKV₁ hKW k).ne'))
    refine ⟨hgk1, ?_⟩
    simp_rw [mseRec_succ]
    exact (continuous_const.mul hmk).div
      ((((hgk1.sub (continuous_const.mul hgk)).pow 2).mul hmk).add continuous_const)
      fun _ ↦ (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg _) (mseRec_nonneg hKΘ hKV₁ hKW k)) (hKW k)).ne'

private theorem continuous_butmanMutualInfoFormula_pertGains {KΘ KV₁ : ℝ} {KW : ℕ → ℝ}
    (c g q : ℕ → ℝ) (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (n : ℕ) :
    Continuous (fun ε ↦ butmanMutualInfoFormula KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) n) := by
  cases n with
  | zero => simp_rw [butmanMutualInfoFormula_zero]; exact continuous_const
  | succ m =>
    simp_rw [butmanMutualInfoFormula_succ]
    have hg0 := (continuous_pertGains_and_mseRec c g q hKΘ hKV₁ hKW 0).1
    let f0 : ℝ → ℝ := fun ε ↦ ((pertGains KΘ KV₁ KW c g q ε 0) ^ 2 * KΘ + KV₁) / KV₁
    have hf0 : Continuous f0 :=
      (((hg0.pow 2).mul continuous_const).add continuous_const).div_const KV₁
    have hf0_ne : ∀ ε, f0 ε ≠ 0 := fun ε ↦
      (div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg (pertGains KΘ KV₁ KW c g q ε 0)) hKΘ.le) hKV₁) hKV₁).ne'
    have hlog0 : Continuous (fun ε ↦ Real.log (f0 ε)) :=
      continuous_iff_continuousAt.mpr fun ε ↦
        (Real.continuousAt_log (hf0_ne ε)).comp hf0.continuousAt
    have hterm : ∀ k, Continuous (fun ε ↦
        Real.log ((((pertGains KΘ KV₁ KW c g q ε (k + 1) -
          c (k + 1) * pertGains KΘ KV₁ KW c g q ε k) ^ 2 *
          mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k + KW (k + 1)) / KW (k + 1)))) :=
      fun k ↦ by
        obtain ⟨hgk, hmk⟩ := continuous_pertGains_and_mseRec c g q hKΘ hKV₁ hKW k
        have hgk1 := (continuous_pertGains_and_mseRec c g q hKΘ hKV₁ hKW (k + 1)).1
        let fk : ℝ → ℝ := fun ε ↦ (((pertGains KΘ KV₁ KW c g q ε (k + 1) -
            c (k + 1) * pertGains KΘ KV₁ KW c g q ε k) ^ 2 *
            mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k + KW (k + 1)) / KW (k + 1))
        have hfk : Continuous fk :=
          ((((hgk1.sub (continuous_const.mul hgk)).pow 2).mul hmk).add
            continuous_const).div_const (KW (k + 1))
        have hfk_ne : ∀ ε, fk ε ≠ 0 := fun _ ↦
          (div_pos (add_pos_of_nonneg_of_pos
            (mul_nonneg (sq_nonneg _) (mseRec_nonneg hKΘ hKV₁ hKW k)) (hKW k)) (hKW k)).ne'
        exact continuous_iff_continuousAt.mpr fun ε ↦
          (Real.continuousAt_log (hfk_ne ε)).comp hfk.continuousAt
    have hsum : ∀ d, Continuous (fun ε ↦ ∑ k ∈ range d,
        Real.log ((((pertGains KΘ KV₁ KW c g q ε (k + 1) -
          c (k + 1) * pertGains KΘ KV₁ KW c g q ε k) ^ 2 *
          mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k + KW (k + 1)) / KW (k + 1)))) :=
      fun d ↦ by
        induction d with
        | zero => simp_rw [sum_range_zero]; exact continuous_const
        | succ d ih => simp_rw [sum_range_succ]; exact ih.add (hterm d)
    exact (continuous_const.mul hlog0).add (continuous_const.mul (hsum m))

private theorem stepPowerRec_pertGains {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g q : ℕ → ℝ)
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ j, 0 < KW (j + 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hq : 0 < q k) :
    stepPowerRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k =
        (1 - ε) * stepPowerRec KΘ KV₁ KW c g k + ε * q k ∧
      0 < stepPowerRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k ∧
      pertGains KΘ KV₁ KW c g q ε k ≠ 0 := by
  have hcomb_pos : 0 < (1 - ε) * stepPowerRec KΘ KV₁ KW c g k + ε * q k :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (stepPowerRec_nonneg hKΘ hKV₁ hKW k)) (mul_pos hε0 hq)
  have hsp_eq : stepPowerRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k =
      (1 - ε) * stepPowerRec KΘ KV₁ KW c g k + ε * q k := by
    cases k with
    | zero =>
      rw [stepPowerRec_zero, pertGains_zero_eq, mul_pow, sgnOrOne_sq, one_mul,
        Real.sq_sqrt (div_nonneg hcomb_pos.le hKΘ.le), div_mul_cancel₀ _ hKΘ.ne']
    | succ k =>
      have hm_pos : 0 < mseRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k :=
        mseRec_pos hKΘ hKV₁ hKW k
      rw [stepPowerRec_succ, pertGains_succ_eq, mul_pow, sgnOrOne_sq, one_mul,
        Real.sq_sqrt (div_nonneg hcomb_pos.le hm_pos.le), div_mul_cancel₀ _ hm_pos.ne']
  have hsp_pos : 0 < stepPowerRec KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) k :=
    hsp_eq.symm ▸ hcomb_pos
  refine ⟨hsp_eq, hsp_pos, fun hzero ↦ ?_⟩
  cases k with
  | zero => rw [stepPowerRec_zero, hzero, zero_pow two_ne_zero, zero_mul] at hsp_pos; linarith
  | succ k => rw [stepPowerRec_succ, hzero, zero_pow two_ne_zero, zero_mul] at hsp_pos; linarith

private theorem ratioSum_eq_butmanMutualInfoFormula (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (m : ℕ)
    (hg : ∀ k < m + 1, g k ≠ 0) :
    2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range m,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1)) =
      butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1) := by
  rw [butmanMutualInfoFormula_eq_stepPowerRec KΘ KV₁ KW c g
    (fun k hk ↦ hg (k + 1) (Nat.succ_lt_succ hk)), stepPowerRec_zero]
  congr 2; exact sum_congr rfl fun k _ ↦ by rw [stepPowerRec_succ, mul_assoc]

private theorem le_of_continuousAt_zero_of_Ioo {F : ℝ → ℝ} {B : ℝ}
    (hCont : ContinuousAt F 0) (hBound : ∀ ε, 0 < ε → ε < 1 → F ε ≤ B) : F 0 ≤ B := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hCont (F 0 - B) (sub_pos.mpr hlt)
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 : |F ε - F 0| < F 0 - B := by simpa [Real.dist_eq] using hclose hd
  linarith [(abs_lt.mp h1).1, hBound ε hε0 hε1]

/-- Under a strictly positive total average power budget $\kappa > 0$, the supremum of
`butmanMutualInfoFormula` over all feasible gain sequences equals its supremum over
everywhere-nonzero gain sequences written in gain-ratio form. -/
theorem sSup_butmanMutualInfoFormula_total_eq_ne_zero {KΘ KV₁ κ : ℝ} {KW : ℕ → ℝ}
    (c : ℕ → ℝ) (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1))
    (hκ : 0 < κ) (n : ℕ) :
    sSup {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n} =
    sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, g k ≠ 0) ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = match n with
        | 0 => 0
        | m + 1 =>
            2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
              2⁻¹ * ∑ k ∈ range m,
                Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
                  g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))} := by
  cases n with
  | zero =>
    have hL : {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
        r = butmanMutualInfoFormula KΘ KV₁ KW c g 0} = {0} := by ext r; simp [hκ.le]
    have hR : {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < 0, g k ≠ 0) ∧
        (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
        r = (0 : ℝ)} = {0} := by ext r; simp [hκ.le]
    rw [hL, hR]
  | succ m =>
    set S := {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1)}
    set Snz := {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < m + 1, g k ≠ 0) ∧
      (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
      r = 2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range m,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))}
    have hSub : Snz ⊆ S := fun _ ⟨g, hnz, hpow, hr⟩ ↦
      ⟨g, hpow, hr.trans (ratioSum_eq_butmanMutualInfoFormula KΘ KV₁ KW c g m hnz)⟩
    have hBddS : BddAbove S := bddAbove_butmanMutualInfoFormula_total κ c hKΘ hKV₁ hKW (m + 1)
    have hBddSnz : BddAbove Snz := hBddS.mono hSub
    have hPertMem : ∀ g : ℕ → ℝ,
        (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c g k) ≤ κ →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
        butmanMutualInfoFormula KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g (fun _ ↦ κ) ε) (m + 1) ∈
          Snz := fun g hpow ε hε0 hε1 ↦ by
      let gε := pertGains KΘ KV₁ KW c g (fun _ ↦ κ) ε
      have hprops := fun k ↦
        stepPowerRec_pertGains (KW := KW) c g (fun _ ↦ κ) hKΘ hKV₁ hKW hε0 hε1 (k := k) hκ
      have hnz : ∀ k < m + 1, gε k ≠ 0 := fun k _ ↦ (hprops k).2.2
      refine ⟨gε, hnz, ?_, (ratioSum_eq_butmanMutualInfoFormula KΘ KV₁ KW c gε m hnz).symm⟩
      have hsum : ∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c gε k =
          (1 - ε) * (∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c g k) +
            ((m + 1 : ℕ) : ℝ) * (ε * κ) := by
        rw [sum_congr rfl fun k _ ↦ (hprops k).1, sum_add_distrib, ← mul_sum, sum_const,
          card_range, nsmul_eq_mul]
      have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h1 : (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c gε k =
          (1 - ε) * ((1 / ((m + 1 : ℕ) : ℝ)) *
            ∑ k ∈ range (m + 1), stepPowerRec KΘ KV₁ KW c g k) + ε * κ := by
        rw [hsum]; field_simp
      rw [h1]; nlinarith
    have hNonemptySnz : Snz.Nonempty :=
      ⟨_, hPertMem (fun _ ↦ 0) (by simp [stepPowerRec_zero_gain, hκ.le]) (1 / 2)
        (by norm_num) (by norm_num)⟩
    refine le_antisymm ?_ (csSup_le_csSup hBddS hNonemptySnz hSub)
    refine csSup_le (nonempty_butmanMutualInfoFormula_total KΘ c hKV₁ hKW hκ.le (m + 1)) ?_
    rintro r ⟨g, hpow, rfl⟩
    let F : ℝ → ℝ := fun ε ↦
      butmanMutualInfoFormula KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g (fun _ ↦ κ) ε) (m + 1)
    have hF0 : F 0 = butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1) := by
      dsimp [F]; rw [pertGains_at_zero c g (fun _ ↦ κ) hKΘ hKV₁ hKW]
    rw [← hF0]
    exact le_of_continuousAt_zero_of_Ioo
      (continuous_butmanMutualInfoFormula_pertGains c g (fun _ ↦ κ) hKΘ hKV₁ hKW
        (m + 1)).continuousAt
      fun ε hε0 hε1 ↦ le_csSup hBddSnz (hPertMem g hpow ε hε0 hε1)

/-- Under strictly positive pointwise power budgets $\kappa_k > 0$ for all $k : \mathrm{Fin}\,n$,
the supremum of `butmanMutualInfoFormula` over all feasible gain sequences equals its supremum
over everywhere-nonzero gain sequences written in gain-ratio form. -/
theorem sSup_butmanMutualInfoFormula_pointwise_eq_ne_zero {KΘ KV₁ : ℝ} {KW : ℕ → ℝ}
    (c : ℕ → ℝ) {n : ℕ} {κ : Fin n → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (hκ : ∀ k : Fin n, 0 < κ k) :
    sSup {r : ℝ | ∃ g : ℕ → ℝ,
      (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g n} =
    sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, g k ≠ 0) ∧
      (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = match n with
        | 0 => 0
        | m + 1 =>
            2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
              2⁻¹ * ∑ k ∈ range m,
                Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
                  g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))} := by
  cases n with
  | zero =>
    have hL : {r : ℝ | ∃ g : ℕ → ℝ,
        (∀ k : Fin 0, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
        r = butmanMutualInfoFormula KΘ KV₁ KW c g 0} = {0} := by ext r; simp
    have hR : {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < 0, g k ≠ 0) ∧
        (∀ k : Fin 0, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧ r = (0 : ℝ)} = {0} := by
      ext r; simp
    rw [hL, hR]
  | succ m =>
    set S := {r : ℝ | ∃ g : ℕ → ℝ,
      (∀ k : Fin (m + 1), stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1)}
    set Snz := {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < m + 1, g k ≠ 0) ∧
      (∀ k : Fin (m + 1), stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
      r = 2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range m,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))}
    let q : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then κ ⟨k, hk⟩ else 1
    have hq_pos : ∀ k, 0 < q k := fun k ↦ by
      dsimp only [q]
      split_ifs with hk
      · exact hκ ⟨k, hk⟩
      · exact zero_lt_one
    have hSub : Snz ⊆ S := fun _ ⟨g, hnz, hpow, hr⟩ ↦
      ⟨g, hpow, hr.trans (ratioSum_eq_butmanMutualInfoFormula KΘ KV₁ KW c g m hnz)⟩
    have hBddS : BddAbove S :=
      bddAbove_butmanMutualInfoFormula_pointwise c hKΘ hKV₁ hKW fun k ↦ (hκ k).le
    have hBddSnz : BddAbove Snz := hBddS.mono hSub
    have hPertMem : ∀ g : ℕ → ℝ,
        (∀ k : Fin (m + 1), stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
        butmanMutualInfoFormula KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) (m + 1) ∈ Snz :=
      fun g hpow ε hε0 hε1 ↦ by
        let gε := pertGains KΘ KV₁ KW c g q ε
        have hprops := fun k ↦
          stepPowerRec_pertGains (KW := KW) c g q hKΘ hKV₁ hKW hε0 hε1 (hq_pos k)
        have hnz : ∀ k < m + 1, gε k ≠ 0 := fun k _ ↦ (hprops k).2.2
        refine ⟨gε, hnz, fun k ↦ ?_,
          (ratioSum_eq_butmanMutualInfoFormula KΘ KV₁ KW c gε m hnz).symm⟩
        rw [(hprops k.val).1]
        have hqk : q k.val = κ k := by
          dsimp only [q]
          split_ifs with hk
          · rfl
          · exact absurd k.isLt hk
        rw [hqk]; nlinarith [hpow k]
    have hNonemptySnz : Snz.Nonempty :=
      ⟨_, hPertMem (fun _ ↦ 0) (fun k ↦ by rw [stepPowerRec_zero_gain]; exact (hκ k).le) (1 / 2)
        (by norm_num) (by norm_num)⟩
    refine le_antisymm ?_ (csSup_le_csSup hBddS hNonemptySnz hSub)
    refine csSup_le
      (nonempty_butmanMutualInfoFormula_pointwise KΘ c hKV₁ hKW fun k ↦ (hκ k).le) ?_
    rintro r ⟨g, hpow, rfl⟩
    let F : ℝ → ℝ :=
      fun ε ↦ butmanMutualInfoFormula KΘ KV₁ KW c (pertGains KΘ KV₁ KW c g q ε) (m + 1)
    have hF0 : F 0 = butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1) := by
      dsimp [F]; rw [pertGains_at_zero c g q hKΘ hKV₁ hKW]
    rw [← hF0]
    exact le_of_continuousAt_zero_of_Ioo
      (continuous_butmanMutualInfoFormula_pertGains c g q hKΘ hKV₁ hKW (m + 1)).continuousAt
      fun ε hε0 hε1 ↦ le_csSup hBddSnz (hPertMem g hpow ε hε0 hε1)

/-! ### Step-Power Dominance, Exact Equality `(P2) = (B2)`, Monotonicity, and Limit -/

private theorem butmanMutualInfoFormula_le_of_stepPower_eq_of_sub_sq {KW c : ℝ} {p h gAlt : ℕ → ℝ}
    {m : ℕ} (hKW : 0 < KW) (hp : ∀ k < m + 1, 0 ≤ p k)
    (hh : ∀ k < m + 1, butmanStepPower KW c h k = p k)
    (hg : ∀ k < m + 1, butmanStepPower KW c gAlt k = p k)
    (hsub : ∀ k < m, (gAlt (k + 1) - c * gAlt k) ^ 2 = (|gAlt (k + 1)| + |c| * |gAlt k|) ^ 2) :
    butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) h (m + 1) ≤
      butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) gAlt (m + 1) := by
  have hKW_pos : ∀ j, 0 < (fun _ : ℕ ↦ KW) (j + 1) := fun _ ↦ hKW
  rw [butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
    butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
    ← butmanMse_apply, ← butmanMse_apply]
  have hInv : ∀ k ≤ m,
      1 / butmanMse KW c h k ≤ 1 / butmanMse KW c gAlt k ∧ |h k| ≤ |gAlt k| := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hh0 : h 0 ^ 2 = p 0 := by
        have := hh 0 (Nat.zero_lt_succ m)
        rwa [butmanStepPower_apply, stepPowerRec_zero, mul_one] at this
      have hg0 : gAlt 0 ^ 2 = p 0 := by
        have := hg 0 (Nat.zero_lt_succ m)
        rwa [butmanStepPower_apply, stepPowerRec_zero, mul_one] at this
      exact ⟨(by rw [butmanMse_zero_eq, butmanMse_zero_eq, hh0, hg0] : _ = _).le,
        (by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hh0, hg0] : _ = _).le⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hu_le, habs_le⟩ := ih (Nat.le_of_succ_le hk1)
      have hmh_pos : 0 < butmanMse KW c h k := by
        rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW hKW_pos k
      have hmg_pos : 0 < butmanMse KW c gAlt k := by
        rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW hKW_pos k
      have hh_sq : h (k + 1) ^ 2 = p (k + 1) * (1 / butmanMse KW c h k) := by
        have hsp := hh (k + 1) (Nat.lt_succ_of_le hk1)
        rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply] at hsp
        have := hmh_pos.ne'; field_simp at hsp ⊢; linarith
      have hg_sq : gAlt (k + 1) ^ 2 = p (k + 1) * (1 / butmanMse KW c gAlt k) := by
        have hsp := hg (k + 1) (Nat.lt_succ_of_le hk1)
        rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply] at hsp
        have := hmg_pos.ne'; field_simp at hsp ⊢; linarith
      have habs1 : |h (k + 1)| ≤ |gAlt (k + 1)| := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hh_sq, hg_sq]
        exact Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hu_le (hp (k + 1) (Nat.lt_succ_of_le hk1)))
      have hsub_le : (h (k + 1) - c * h k) ^ 2 ≤ (gAlt (k + 1) - c * gAlt k) ^ 2 := by
        rw [← sq_abs (h (k + 1) - c * h k), hsub k (Nat.lt_of_succ_le hk1)]
        have htri : |h (k + 1) - c * h k| ≤ |gAlt (k + 1)| + |c| * |gAlt k| :=
          (abs_sub _ _).trans ((by rw [abs_mul] : _ = |h (k + 1)| + |c| * |h k|).le.trans
            (add_le_add habs1 (mul_le_mul_of_nonneg_left habs_le (abs_nonneg c))))
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hu1 : 1 / butmanMse KW c h (k + 1) ≤ 1 / butmanMse KW c gAlt (k + 1) := by
        rw [butmanMse_apply, butmanMse_apply, one_div_mseRec_succ_eq zero_lt_one hKW hKW_pos k,
          one_div_mseRec_succ_eq zero_lt_one hKW hKW_pos k, ← butmanMse_apply, ← butmanMse_apply]
        exact add_le_add hu_le (div_le_div_of_nonneg_right hsub_le hKW.le)
      exact ⟨hu1, habs1⟩
  have hm_pos : 0 < 1 / butmanMse KW c h m := by
    rw [butmanMse_apply]; exact div_pos zero_lt_one (mseRec_pos zero_lt_one hKW hKW_pos m)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (hInv m le_rfl).1) (by norm_num)

/-- Under exact constant step-power constraints $\kappa_k = \kappa$, Butman's alternating-sign
strategy is globally optimal at every finite blocklength $n$: `butmanP2Rate = butmanB2Rate`. -/
theorem butmanP2Rate_eq_butmanB2Rate {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (n : ℕ) :
    butmanP2Rate KW c κ n = butmanB2Rate KW c κ n := by
  cases n with
  | zero =>
    rw [butmanP2Rate_def, butmanB2Rate_zero]
    have hset : {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < 0, butmanStepPower KW c g k = κ) ∧
        r = (1 / ((0 : ℕ) : ℝ)) *
          butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g 0} = {0} := by ext r; simp
    rw [hset, csSup_singleton]
  | succ n =>
    rw [butmanP2Rate_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_butmanP2_feasible c hKW hκ (n + 1)) ?_
      rintro r ⟨g, hg, rfl⟩
      rw [← butmanMutualInfoFormula_butmanB2Gains c hKW hκ n]
      exact mul_le_mul_of_nonneg_left
        (butmanMutualInfoFormula_le_of_stepPower_eq_of_sub_sq hKW (fun _ _ ↦ hκ) hg
          (fun k _ ↦ butmanStepPower_butmanB2Gains c hKW hκ k)
          fun k _ ↦ butmanB2Gains_sub_sq_eq KW c κ k)
        (by positivity)
    · exact le_csSup (bddAbove_butmanP2_feasible c hKW hκ (n + 1))
        ⟨butmanB2Gains KW c κ, fun k _ ↦ butmanStepPower_butmanB2Gains c hKW hκ k,
          (butmanMutualInfoFormula_butmanB2Gains c hKW hκ n).symm⟩

/-- No constant-step-power gain sequence ($\kappa_k = \kappa$ for all $k < n$) can achieve a
per-unit-time mutual information rate strictly exceeding `butmanB2Rate KW c κ n`. -/
theorem no_butmanP2_strictly_exceeds_butmanB2Rate {KW κ : ℝ} (c : ℝ) (hKW : 0 < KW)
    (hκ : 0 ≤ κ) (n : ℕ) :
    ¬ ∃ g : ℕ → ℝ, (∀ k < n, butmanStepPower KW c g k = κ) ∧
      butmanB2Rate KW c κ n <
        (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n := by
  rintro ⟨g, hpow, hgt⟩
  have hle : (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n ≤
      butmanP2Rate KW c κ n := by
    rw [butmanP2Rate_def]; exact le_csSup (bddAbove_butmanP2_feasible c hKW hκ n) ⟨g, hpow, rfl⟩
  rw [butmanP2Rate_eq_butmanB2Rate c hKW hκ n] at hle; linarith

/-- For $K_W > 0$, $\kappa \ge 0$, and $|c| \le 1$, the constant-step-power rate
`butmanP2Rate KW c κ n` is nondecreasing in the blocklength $n \ge 1$. -/
theorem butmanP2Rate_mono {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    butmanP2Rate KW c κ m ≤ butmanP2Rate KW c κ n := by
  rw [butmanP2Rate_eq_butmanB2Rate c hKW hκ m, butmanP2Rate_eq_butmanB2Rate c hKW hκ n]
  exact butmanB2Rate_mono hKW hκ hc hm hmn

/-- For $K_W > 0$, $\kappa \ge 0$, and $|c| \le 1$, `butmanP2Rate KW c κ` converges as
$n \to \infty$ to `butmanRateOfChi (butmanQuarticRoot KW c κ)`. -/
theorem tendsto_butmanP2Rate {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1) :
    Tendsto (butmanP2Rate KW c κ) atTop (𝓝 (butmanRateOfChi (butmanQuarticRoot KW c κ))) :=
  (tendsto_butmanB2Rate hKW hκ hc).congr fun n ↦ (butmanP2Rate_eq_butmanB2Rate c hKW hκ n).symm

/-! ### Rate Hierarchy, Exact Equality `(P1) = (B1)`, and Strict Finite-Horizon Gap -/

/-- For $K_W > 0$, $\kappa \ge 0$, and $c \ne 0$, the constant-step-power sign-alternating rate
`(B2)` is bounded above by the average-power sign-alternating rate `(B1)`. -/
theorem butmanB2Rate_le_butmanB1Rate {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : c ≠ 0)
    (n : ℕ) :
    butmanB2Rate KW c κ n ≤ butmanB1Rate KW c κ n := by
  rw [butmanB1Rate_def]
  cases n with
  | zero =>
    rw [butmanB2Rate_zero]
    refine le_csSup (bddAbove_butmanB1_feasible c κ hKW 0) ⟨fun _ ↦ 0, ?_, by simp [hκ], by simp⟩
    rw [isButmanSignStrategy_iff]; intro _ _; simp
  | succ m =>
    exact le_csSup (bddAbove_butmanB1_feasible c κ hKW (m + 1))
      ⟨butmanB2Gains KW c κ, isButmanSignStrategy_butmanB2Gains hKW hκ (Or.inr hc) (m + 1),
        avg_butmanStepPower_le_of_eq hκ fun k _ ↦ butmanStepPower_butmanB2Gains c hKW hκ k,
        (butmanMutualInfoFormula_butmanB2Gains c hKW hκ m).symm⟩

/-- The sign-restricted average-power rate `(B1)` is bounded above by the unrestricted
average-power rate `(P1)`. -/
theorem butmanB1Rate_le_butmanP1Rate {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (n : ℕ) :
    butmanB1Rate KW c κ n ≤ butmanP1Rate KW c κ n := by
  rw [butmanB1Rate_def, butmanP1Rate_def]
  exact csSup_le_csSup (bddAbove_butmanP1_feasible c κ hKW n)
    (nonempty_butmanB1_feasible c hKW hκ n) fun _ ⟨g, _, hp, hr⟩ ↦ ⟨g, hp, hr⟩

/-- The constant-step-power rate `(P2)` is bounded above by the average-power rate `(P1)` for all
$K_W > 0$, $\kappa \ge 0$, $c \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem butmanP2Rate_le_butmanP1Rate {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (n : ℕ) :
    butmanP2Rate KW c κ n ≤ butmanP1Rate KW c κ n := by
  rw [butmanP2Rate_def, butmanP1Rate_def]
  exact csSup_le_csSup (bddAbove_butmanP1_feasible c κ hKW n)
    (nonempty_butmanP2_feasible c hKW hκ n) fun _ ⟨g, hpow, hr⟩ ↦
      ⟨g, avg_butmanStepPower_le_of_eq hκ hpow, hr⟩

private noncomputable def altState (KW c : ℝ) (p : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      let g0 := Real.sqrt (p 0)
      (g0, (1 * KW) / (g0 ^ 2 * 1 + KW))
  | k + 1 =>
      let prev := altState KW c p k
      let gk1 := (-Real.sign c) ^ (k + 1) * Real.sqrt (p (k + 1) / prev.2)
      (gk1, (KW * prev.2) / ((gk1 - c * prev.1) ^ 2 * prev.2 + KW))

private noncomputable def altGains (KW c : ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (altState KW c p k).1

private theorem altState_snd_eq (KW c : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    (altState KW c p k).2 = butmanMse KW c (altGains KW c p) k := by
  induction k with
  | zero => rw [butmanMse_apply, mseRec_zero]; rfl
  | succ k ih => rw [butmanMse_apply, mseRec_succ, ← butmanMse_apply, ← ih]; rfl

private theorem altGains_zero (KW c : ℝ) (p : ℕ → ℝ) :
    altGains KW c p 0 = Real.sqrt (p 0) := rfl

private theorem altGains_succ (KW c : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    altGains KW c p (k + 1) =
      (-Real.sign c) ^ (k + 1) * Real.sqrt (p (k + 1) / butmanMse KW c (altGains KW c p) k) := by
  change (-Real.sign c) ^ (k + 1) * Real.sqrt (p (k + 1) / (altState KW c p k).2) = _
  rw [altState_snd_eq]

private theorem sign_mul_real (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx,
      Real.sign_of_neg hy]; norm_num
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx,
      Real.sign_of_pos hy]; norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx,
      Real.sign_of_neg hy]; norm_num
  · simp
  · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]; norm_num

private theorem altGains_dominates {KW c : ℝ} {p h : ℕ → ℝ} {m : ℕ}
    (hKW : 0 < KW) (hc : c ≠ 0) (hp : ∀ k < m + 1, 0 < p k)
    (hh : ∀ k < m + 1, butmanStepPower KW c h k = p k) :
    IsButmanSignStrategy c (m + 1) (altGains KW c p) ∧
      (∀ k < m + 1, butmanStepPower KW c (altGains KW c p) k = p k) ∧
      butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) h (m + 1) ≤
        butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) (altGains KW c p) (m + 1) := by
  let gAlt := altGains KW c p
  have hs_sq : (-Real.sign c) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hc with hlt | hgt <;>
      [rw [Real.sign_of_neg hlt]; rw [Real.sign_of_pos hgt]] <;> norm_num
  have hs_abs : |-Real.sign c| = 1 := by
    rcases lt_or_gt_of_ne hc with hlt | hgt <;>
      [rw [Real.sign_of_neg hlt]; rw [Real.sign_of_pos hgt]] <;> norm_num
  have hneg_cs : -(c * (-Real.sign c)) = |c| := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hm_pos : ∀ j, 0 < butmanMse KW c gAlt j := fun j ↦ by
    rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW (fun _ ↦ hKW) j
  have habs_gAlt : ∀ j, |gAlt j| = match j with
      | 0 => Real.sqrt (p 0)
      | k + 1 => Real.sqrt (p (k + 1) / butmanMse KW c gAlt k) := by
    rintro (_ | k)
    · dsimp [gAlt]; rw [altGains_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    · dsimp [gAlt]; rw [altGains_succ, abs_mul, abs_pow, hs_abs, one_pow, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsign_mul_abs : ∀ j, gAlt j = (-Real.sign c) ^ j * |gAlt j| := by
    rintro (_ | k)
    · rw [pow_zero, one_mul, habs_gAlt 0]; rfl
    · rw [habs_gAlt (k + 1)]; exact altGains_succ KW c p k
  have hsub_sq : ∀ k, (gAlt (k + 1) - c * gAlt k) ^ 2 = (|gAlt (k + 1)| + |c| * |gAlt k|) ^ 2 :=
    fun k ↦ by
      conv_lhs => rw [hsign_mul_abs k, hsign_mul_abs (k + 1)]
      have hpow : ((-Real.sign c) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]
      calc
        ((-Real.sign c) ^ (k + 1) * |gAlt (k + 1)| - c * ((-Real.sign c) ^ k * |gAlt k|)) ^ 2
          = ((-Real.sign c) ^ k) ^ 2 *
              ((-Real.sign c) * |gAlt (k + 1)| - c * |gAlt k|) ^ 2 := by rw [pow_succ]; ring
        _ = (-Real.sign c) ^ 2 * ((-Real.sign c) * |gAlt (k + 1)| - c * |gAlt k|) ^ 2 := by
              rw [hpow, hs_sq]
        _ = ((-Real.sign c) ^ 2 * |gAlt (k + 1)| + (-(c * (-Real.sign c))) * |gAlt k|) ^ 2 := by
              ring
        _ = (|gAlt (k + 1)| + |c| * |gAlt k|) ^ 2 := by rw [hs_sq, one_mul, hneg_cs]
  have hPowAlt : ∀ k < m + 1, butmanStepPower KW c gAlt k = p k := by
    rintro (_ | k) hk
    · rw [butmanStepPower_apply, stepPowerRec_zero]
      dsimp [gAlt]; rw [altGains_zero, Real.sq_sqrt (hp 0 hk).le, mul_one]
    · rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply, ← sq_abs (gAlt (k + 1)),
        habs_gAlt (k + 1), Real.sq_sqrt (div_nonneg (hp (k + 1) hk).le (hm_pos k).le),
        div_mul_cancel₀ _ (hm_pos k).ne']
  have hSignAlt : IsButmanSignStrategy c (m + 1) gAlt := by
    rw [isButmanSignStrategy_iff]
    intro k hk
    have habs_pos : ∀ j < m + 1, 0 < |gAlt j| := by
      rintro (_ | j) hj
      · rw [habs_gAlt 0]; exact Real.sqrt_pos.mpr (hp 0 hj)
      · rw [habs_gAlt (j + 1)]; exact Real.sqrt_pos.mpr (div_pos (hp (j + 1) hj) (hm_pos j))
    have hs_sign : ∀ r : ℕ, Real.sign ((-Real.sign c) ^ r) = (-Real.sign c) ^ r := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, sign_mul_real, ih]
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · rw [Real.sign_of_pos hgt, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
    rw [hsign_mul_abs (k + 1), hsign_mul_abs k, sign_mul_real,
      Real.sign_of_pos (habs_pos (k + 1) hk), mul_one, hs_sign (k + 1),
      show c * ((-Real.sign c) ^ k * |gAlt k|) = (c * (-Real.sign c) ^ k) * |gAlt k| by ring,
      sign_mul_real, Real.sign_of_pos (habs_pos k (Nat.lt_of_succ_lt hk)), mul_one,
      sign_mul_real, hs_sign k, pow_succ']
    ring
  exact ⟨hSignAlt, hPowAlt, butmanMutualInfoFormula_le_of_stepPower_eq_of_sub_sq hKW
    (fun k hk ↦ (hp k hk).le) hh hPowAlt fun k _ ↦ hsub_sq k⟩

/-- Under total average power constraints with $K_W > 0$, $\kappa \ge 0$, and nonzero pole
$c \ne 0$, the unrestricted linear-feedback rate `(P1)` equals the sign-alternating rate `(B1)` at
every blocklength $n$. -/
theorem butmanP1Rate_eq_butmanB1Rate {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : c ≠ 0)
    (n : ℕ) :
    butmanP1Rate KW c κ n = butmanB1Rate KW c κ n := by
  refine le_antisymm ?_ (butmanB1Rate_le_butmanP1Rate c hKW hκ n)
  cases n with
  | zero =>
    rw [butmanP1Rate_def, butmanB1Rate_def]
    have hP1 : {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, butmanStepPower KW c g k) ≤ κ ∧
        r = (1 / ((0 : ℕ) : ℝ)) *
          butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g 0} = {0} := by ext r; simp [hκ]
    have hB1 : {r : ℝ | ∃ g : ℕ → ℝ, IsButmanSignStrategy c 0 g ∧
        (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, butmanStepPower KW c g k) ≤ κ ∧
        r = (1 / ((0 : ℕ) : ℝ)) *
          butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g 0} = {0} := by
      ext r; refine ⟨fun ⟨_, _, _, hr⟩ ↦ by simpa using hr, ?_⟩
      rintro rfl; refine ⟨fun _ ↦ 0, ?_, by simp [hκ], by simp⟩
      rw [isButmanSignStrategy_iff]; intro _ _; simp
    rw [hP1, hB1]
  | succ m =>
    have hKW_pos : ∀ j, 0 < (fun _ : ℕ ↦ KW) (j + 1) := fun _ ↦ hKW
    rw [butmanP1Rate_def]
    refine csSup_le (nonempty_butmanP1_feasible c hKW hκ (m + 1)) ?_
    rintro r ⟨g, hpow, rfl⟩
    rcases hκ.eq_or_lt with rfl | hκ_pos
    · have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsum_le : ∑ k ∈ range (m + 1), butmanStepPower KW c g k ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hpow hn_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul, mul_zero] at this
      have hg0 : ∀ k < m + 1, g k = 0 := fun k hk ↦ by
        have hsp_le : butmanStepPower KW c g k ≤ 0 :=
          (single_le_sum (fun j _ ↦ by
            rw [butmanStepPower_apply]; exact stepPowerRec_nonneg zero_lt_one hKW hKW_pos j)
            (mem_range.mpr hk)).trans hsum_le
        have hsp_ge : 0 ≤ butmanStepPower KW c g k := by
          rw [butmanStepPower_apply]; exact stepPowerRec_nonneg zero_lt_one hKW hKW_pos k
        have hsp0 : stepPowerRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k = 0 := by
          rw [← butmanStepPower_apply]; linarith
        cases k with
        | zero => rw [stepPowerRec_zero, mul_one] at hsp0; exact sq_eq_zero_iff.mp hsp0
        | succ k =>
          rw [stepPowerRec_succ] at hsp0
          exact sq_eq_zero_iff.mp
            ((mul_eq_zero.mp hsp0).resolve_right (mseRec_pos zero_lt_one hKW hKW_pos k).ne')
      have hinfo0 : butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (m + 1) = 0 := by
        rw [butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
          mseRec_congr_prefix m fun j hj ↦ hg0 j (Nat.lt_succ_of_le hj),
          ← butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
          butmanMutualInfoFormula_zero_gain 1 (fun _ ↦ c) hKW hKW_pos (m + 1)]
      rw [hinfo0, mul_zero, butmanB1Rate_def]
      refine le_csSup (bddAbove_butmanB1_feasible c 0 hKW (m + 1)) ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
      · rw [isButmanSignStrategy_iff]; intro _ _; simp
      · simp [butmanStepPower_apply, stepPowerRec_zero_gain]
      · rw [butmanMutualInfoFormula_zero_gain 1 (fun _ ↦ c) hKW hKW_pos (m + 1), mul_zero]
    · let N : ℝ := ((m + 1 : ℕ) : ℝ)
      have hN_pos : 0 < N := by dsimp [N]; positivity
      let F : ℝ → ℝ := fun ε ↦ (1 / N) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c)
        (pertGains 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (fun _ ↦ κ) ε) (m + 1)
      have hF0 : F 0 =
          (1 / N) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (m + 1) := by
        dsimp [F]; rw [pertGains_at_zero (fun _ ↦ c) g (fun _ ↦ κ) zero_lt_one hKW hKW_pos]
      rw [show (1 / ((m + 1 : ℕ) : ℝ)) *
          butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (m + 1) = F 0 from hF0.symm]
      refine le_of_continuousAt_zero_of_Ioo
        (continuous_const.mul (continuous_butmanMutualInfoFormula_pertGains
          (fun _ ↦ c) g (fun _ ↦ κ) zero_lt_one hKW hKW_pos (m + 1))).continuousAt
        fun ε hε0 hε1 ↦ ?_
      let gε := pertGains 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (fun _ ↦ κ) ε
      let pε : ℕ → ℝ := fun k ↦ butmanStepPower KW c gε k
      have hprops := fun k ↦ stepPowerRec_pertGains (KW := fun _ ↦ KW) (fun _ ↦ c) g (fun _ ↦ κ)
        zero_lt_one hKW hKW_pos hε0 hε1 (k := k) hκ_pos
      have hpε_pos : ∀ k < m + 1, 0 < pε k := fun k _ ↦ by
        dsimp [pε]; rw [butmanStepPower_apply]; exact (hprops k).2.1
      obtain ⟨hSignAlt, hPowAlt, hInfoLe⟩ := altGains_dominates hKW hc hpε_pos fun k _ ↦ rfl
      have hterm : ∀ k ∈ range (m + 1), butmanStepPower KW c (altGains KW c pε) k =
          (1 - ε) * butmanStepPower KW c g k + ε * κ := fun k hk ↦ by
        rw [hPowAlt k (mem_range.mp hk)]
        dsimp only [pε]; rw [butmanStepPower_apply, (hprops k).1, ← butmanStepPower_apply]
      have hsum : ∑ k ∈ range (m + 1), butmanStepPower KW c (altGains KW c pε) k =
          (1 - ε) * (∑ k ∈ range (m + 1), butmanStepPower KW c g k) + N * (ε * κ) := by
        rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have hAvgAlt : (1 / N) * (∑ k ∈ range (m + 1), butmanStepPower KW c
          (altGains KW c pε) k) ≤ κ := by
        have h1 : (1 / N) * (∑ k ∈ range (m + 1), butmanStepPower KW c (altGains KW c pε) k) =
            (1 - ε) * ((1 / N) * ∑ k ∈ range (m + 1), butmanStepPower KW c g k) + ε * κ := by
          rw [hsum]; have := hN_pos.ne'; field_simp
        rw [h1]
        have hpow' : (1 / N) * ∑ k ∈ range (m + 1), butmanStepPower KW c g k ≤ κ := hpow
        nlinarith
      refine (mul_le_mul_of_nonneg_left hInfoLe (by positivity)).trans ?_
      rw [butmanB1Rate_def]
      exact le_csSup (bddAbove_butmanB1_feasible c κ hKW (m + 1))
        ⟨altGains KW c pε, hSignAlt, hAvgAlt, rfl⟩

private theorem butmanB2Rate_lt_butmanB1Rate_at_two {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hu_sq : 587 / 225 < u ^ 2)
    (hgap : 587 / 225 + (362 / 225) * (587 / 225 + 2 * c * u + c ^ 2) <
      (-2 - c * (4 / 3)) ^ 2 + 25 / 9) :
    butmanB2Rate 1 c (362 / 225) 2 < butmanB1Rate 1 c (362 / 225) 2 := by
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 4 / 3 else -2
  have hSign : IsButmanSignStrategy c 2 g := by
    rw [isButmanSignStrategy_iff]
    intro k hk; obtain rfl : k = 0 := by omega
    dsimp [g]
    rw [Real.sign_of_neg (by norm_num), Real.sign_of_pos (mul_pos hc (by norm_num))]
  have hPow : (1 / ((2 : ℕ) : ℝ)) * (∑ k ∈ range 2, butmanStepPower 1 c g k) ≤ 362 / 225 := by
    rw [sum_range_succ, sum_range_one, butmanStepPower_apply, butmanStepPower_apply,
      stepPowerRec_zero, stepPowerRec_succ, mseRec_zero]
    dsimp [g]; norm_num
  let M : ℝ := (-2 - c * (4 / 3)) ^ 2 + 25 / 9
  have hVal : (1 / ((2 : ℕ) : ℝ)) *
      butmanMutualInfoFormula 1 1 (fun _ ↦ 1) (fun _ ↦ c) g 2 = (1 / 4 : ℝ) * Real.log M := by
    rw [butmanMutualInfoFormula_succ, sum_range_one, mseRec_zero]; dsimp [g]
    have h1 : (((4 / 3 : ℝ) ^ 2 * 1 + 1) / 1) = (25 / 9 : ℝ) := by norm_num
    have h2 : (((-2 - c * (4 / 3)) ^ 2 * (1 * 1 / ((4 / 3 : ℝ) ^ 2 * 1 + 1)) + 1) / 1) =
        (9 / 25 : ℝ) * M := by dsimp [M]; ring
    have hM_pos : 0 < (9 / 25 : ℝ) * M := by dsimp [M]; positivity
    rw [h1, h2]
    have hlog : Real.log (25 / 9 : ℝ) + Real.log ((9 / 25 : ℝ) * M) = Real.log M := by
      rw [← Real.log_mul (by norm_num) hM_pos.ne', show (25 / 9 : ℝ) * ((9 / 25 : ℝ) * M) = M
        by ring]
    linarith
  have hB1_ge : (1 / 4 : ℝ) * Real.log M ≤ butmanB1Rate 1 c (362 / 225) 2 := by
    rw [butmanB1Rate_def]
    exact le_csSup (bddAbove_butmanB1_feasible c (362 / 225) zero_lt_one 2)
      ⟨g, hSign, hPow, hVal.symm⟩
  have hB2_lt : butmanB2Rate 1 c (362 / 225) 2 < (1 / 4 : ℝ) * Real.log M := by
    rw [butmanB2Rate_succ, sum_range_one, butmanB2Chi_zero]
    set s := Real.sqrt (1 + (362 / 225 : ℝ) / 1)
    have hs_sq : s ^ 2 = 587 / 225 := by dsimp [s]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs_pos : 0 < s := by dsimp [s]; exact Real.sqrt_pos.mpr (by norm_num)
    have hs_lt : s < u := by
      dsimp [s]; rw [Real.sqrt_lt' hu]; linarith
    have ha_pos : (0 : ℝ) < 1 + (362 / 225 : ℝ) / 1 := by norm_num
    have hb_pos : (0 : ℝ) < 1 + (1 + |c| / s) ^ 2 * ((362 / 225 : ℝ) / 1) := by positivity
    have hprod_lt : (1 + (362 / 225 : ℝ) / 1) *
        (1 + (1 + |c| / s) ^ 2 * ((362 / 225 : ℝ) / 1)) < M := by
      rw [abs_of_pos hc]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have h1 : (1 + (362 / 225 : ℝ) / 1) = s ^ 2 := by linarith [hs_sq]
      have heq : (1 + (362 / 225 : ℝ) / 1) * (1 + (1 + c / s) ^ 2 * ((362 / 225 : ℝ) / 1)) =
          587 / 225 + (362 / 225) * (587 / 225 + 2 * c * s + c ^ 2) := by
        calc
          (1 + (362 / 225 : ℝ) / 1) * (1 + (1 + c / s) ^ 2 * ((362 / 225 : ℝ) / 1))
            = s ^ 2 + (362 / 225 : ℝ) * (s * (1 + c / s)) ^ 2 := by rw [h1]; ring
          _ = s ^ 2 + (362 / 225 : ℝ) * (s + c) ^ 2 := by congr 3; field_simp
          _ = s ^ 2 + (362 / 225 : ℝ) * (s ^ 2 + 2 * c * s + c ^ 2) := by ring
          _ = 587 / 225 + (362 / 225) * (587 / 225 + 2 * c * s + c ^ 2) := by rw [hs_sq]
      rw [heq]; dsimp [M]; nlinarith
    have hlog_add := (Real.log_mul ha_pos.ne' hb_pos.ne').symm
    have hlog_lt := Real.log_lt_log (mul_pos ha_pos hb_pos) hprod_lt
    rw [show (1 / (2 * ((1 + 1 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num]; linarith
  exact hB2_lt.trans_le hB1_ge

/-- Complete finite-horizon separation `(P2) = (B2) < (B1) = (P1)` at blocklength $n = 2$ for the
channel parameters $K_W = 1$, $c = 1 / 2$, and average power $\kappa = 362 / 225$. -/
theorem butmanB2Rate_strict_lt_butmanB1Rate_fig3 :
    butmanP2Rate 1 (1 / 2) (362 / 225) 2 = butmanB2Rate 1 (1 / 2) (362 / 225) 2 ∧
      butmanB2Rate 1 (1 / 2) (362 / 225) 2 < butmanB1Rate 1 (1 / 2) (362 / 225) 2 ∧
      butmanB1Rate 1 (1 / 2) (362 / 225) 2 = butmanP1Rate 1 (1 / 2) (362 / 225) 2 :=
  ⟨butmanP2Rate_eq_butmanB2Rate (1 / 2) zero_lt_one (by norm_num) 2,
    butmanB2Rate_lt_butmanB1Rate_at_two (u := 97 / 60) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    (butmanP1Rate_eq_butmanB1Rate zero_lt_one (by norm_num) (by norm_num) 2).symm⟩

/-- Strict suboptimality of constant step-power allocation `(B2)` relative to `(B1)` and `(P1)`
at finite blocklength $n = 2$ for stable channel parameters ($K_W = 1$, $c = 1$,
$\kappa = 362 / 225$). -/
theorem butmanB2Rate_strict_lt_butmanB1Rate_two :
    ∃ (KW c κ : ℝ), 0 < KW ∧ |c| ≤ 1 ∧ 0 < κ ∧
      butmanB2Rate KW c κ 2 < butmanB1Rate KW c κ 2 ∧
      butmanB2Rate KW c κ 2 < butmanP1Rate KW c κ 2 := by
  refine ⟨1, 1, 362 / 225, zero_lt_one, by norm_num, by norm_num, ?_⟩
  have hlt := butmanB2Rate_lt_butmanB1Rate_at_two (c := 1) (u := 49 / 30) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hlt, hlt.trans_le (butmanB1Rate_le_butmanP1Rate 1 zero_lt_one (by norm_num) 2)⟩

end Papers.arxiv_2106_08610
