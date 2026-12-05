module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eric Hallman, "A Refined Probabilistic Error Bound for Sums", arXiv:2104.06531 (2021-04-13),
https://arxiv.org/abs/2104.06531. Original paper copyright (c) 2021 Eric Hallman, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2104_06531.Defs

import PaperLib.Probability.Martingale.MaximalAzuma
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# First Structural Probabilistic Bound for Recursive Summation

This module formalizes Section 2.3 (Azuma–Hoeffding recalls) and Section 3 of Eric Hallman,
*A Refined Probabilistic Error Bound for Sums* (`arXiv:2104.06531v1`, dated 2021-04-13),
deriving the first all-orders probabilistic forward-error bound for left-to-right recursive
summation under independent mean-zero roundoff errors (as well as a general bridge permitting
random input data independent of the roundoff perturbations).

All declarations live in the `Papers.arxiv_2104_06531` namespace under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06531.azumaHoeffding_predictable`,
  `Papers.arxiv_2104_06531.maximalAzumaHoeffding_predictable`,
  `Papers.arxiv_2104_06531.maximalAzumaHoeffding_bad_event`: Section 2.3 Lemma 2.3
  predictable-interval and bad-event maximal Azuma–Hoeffding recalls expressed in terms of
  `failFactor`.
- `Papers.arxiv_2104_06531.forwardError_eq_sum`,
  `Papers.arxiv_2104_06531.forwardError_eq_sum_Icc`: exact algebraic expansion
  $E_n = \sum_{k=2}^n s_k \delta_k \prod_{j=k+1}^n (1 + \delta_j)$ of the forward rounding
  error from recursive summation.
- `Papers.arxiv_2104_06531.measureReal_max_abs_prod_one_add_sub_one_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_max_Icc_abs_prod_one_add_sub_one_gt_le`: maximal
  high-probability bound $\max_{1 \le k \le n} \lvert \prod_{j=k+1}^n (1 + \delta_j) - 1 \rvert
  \le \tilde{\gamma}_n(u, \delta_0)$ holding with failure probability at most $\delta_0$.
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_of_indep_data`: general
  random-data and independent-roundoff bridge bounding $|E_n|$ via a reversed joint filtration and
  predictable masking, with failure probability at most $\delta_0 + \eta$.
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simple`,
  `Papers.arxiv_2104_06531.IsSimpleRoundoff.measureReal_abs_forwardError_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simple_stochastic`: the
  deterministic-data all-orders structural bound $|E_n| \le u \|\mathbf{s}_n\| \lambda(\delta_0/2)
  (1 + \tilde{\gamma}_n(u, \delta_0/2))$, its `IsSimpleRoundoff` dot-notation wrapper, and its
  stochastic rounding specialization with $u \leftarrow 2u$.

## Source correspondence

- `main.tex`, Section 2.3, Lemma `` and its
  maximal/bad-event generalizations (lines 130–146):
  `Papers.arxiv_2104_06531.azumaHoeffding_predictable`,
  `Papers.arxiv_2104_06531.maximalAzumaHoeffding_predictable`,
  `Papers.arxiv_2104_06531.maximalAzumaHoeffding_bad_event` (recalling
  `PaperLib.Probability.Martingale.MaximalAzuma`).
- `main.tex`, Section 3, Lemma `` and
  Equation `` (lines 150–164):
  `Papers.arxiv_2104_06531.forwardError_eq_sum`,
  `Papers.arxiv_2104_06531.forwardError_eq_sum_Icc`.
- `main.tex`, Section 3, Lemma ``
  (lines 167–179):
  `Papers.arxiv_2104_06531.measureReal_max_abs_prod_one_add_sub_one_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_max_Icc_abs_prod_one_add_sub_one_gt_le`.
- `main.tex`, Section 3, Theorem `` and
  Section `` (lines 182–200):
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_of_indep_data`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simple`,
  `Papers.arxiv_2104_06531.IsSimpleRoundoff.measureReal_abs_forwardError_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simple_stochastic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06531

open MeasureTheory ProbabilityTheory

/-! ### Predictable-interval Azuma–Hoeffding recalls (Lemma 2.3) -/

section AzumaRecalls

/-- **Lemma 2.3 (predictable-interval Azuma–Hoeffding inequality)**: if `Z` is a martingale wrt
`ℱ` with increments `Z (k + 1) - Z k ∈ [a k, b k]` a.s. for `ℱ k`-measurable `a k, b k` and
`b k - a k ≤ 2 * c k` a.s., then for any `δ ∈ (0, 1)`,
$\mathbb{P}[|Z_N - Z_0| > \lambda(\delta)\|\mathbf{c}\|_2] \le \delta$. -/
theorem azumaHoeffding_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) (N : ℕ)
    {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) :
    P.real {ω |
        failFactor δ * Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2) < |Z N ω - Z 0 ω|} ≤ δ := by
  simpa only [← failFactor_def] using
    hZ.measureReal_abs_sub_gt_lambda_le_of_predictable_Icc N c hδ0 hδ1 ha hb hbound hwidth

/-- **Section 2.3 maximal Azuma–Hoeffding inequality**: under the hypotheses of
`azumaHoeffding_predictable`, the running-maximum deviation satisfies
$\mathbb{P}[\max_{0 \le k \le N} |Z_k - Z_0| > \lambda(\delta)\|\mathbf{c}\|_2] \le \delta$. -/
theorem maximalAzumaHoeffding_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) (N : ℕ)
    {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) :
    P.real {ω | ∃ k ≤ N,
        failFactor δ * Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2) < |Z k ω - Z 0 ω|} ≤ δ := by
  simpa only [← failFactor_def] using
    hZ.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc
      N c hδ0 hδ1 ha hb hbound hwidth

/-- **Section 2.3 maximal Azuma–Hoeffding inequality with predictable bad-event relaxation**:
when `c k` are `ℱ 0`-measurable with `0 ≤ c k` a.s., `∑ k < N, c k ^ 2 ≤ V` a.s., and the width
bound `b k - a k ≤ 2 * c k` fails with probability at most `η`,
$\mathbb{P}[\max_{0 \le k \le N} |Z_k - Z_0| > \lambda(\delta)\sqrt{V}] \le \delta + \eta$. -/
theorem maximalAzumaHoeffding_bad_event
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) (N : ℕ)
    {a b c : ℕ → Ω → ℝ} {V δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hc_nn : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ c k ω)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    (hbad : P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} ≤ η) :
    P.real {ω | ∃ k ≤ N, failFactor δ * Real.sqrt V < |Z k ω - Z 0 ω|} ≤ δ + η := by
  simpa only [← failFactor_def] using
    hZ.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_with_bad
      N hδ0 hδ1 ha hb hc hc_nn hbound hV hbad

end AzumaRecalls

/-! ### Exact forward-error expansion (Lemma 3.1) -/

section ForwardErrorExpansion

private lemma forwardError_eq_sum_of_le {n : ℕ} (x δ : Fin n → ℝ) {m : ℕ} (hm : m ≤ n) :
    forwardError x δ m =
      ∑ k : Fin n,
        if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m then
          exactPartialSum x ((k : ℕ) + 1) * δ k *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < m), (1 + δ j)
        else 0 := by
  induction m with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero =>
      rw [forwardError_one]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (1 ≤ (k : ℕ) ∧ (k : ℕ) < 1) := by omega
      simp only [hnot, ↓reduceIte]
    | succ s =>
      have hr1 : 1 ≤ s + 1 := by omega
      have hrn : s + 1 < n := hm
      rw [forwardError_succ x δ hr1 hrn, ih (Nat.le_of_lt hrn)]
      let k₀ : Fin n := ⟨s + 1, hrn⟩
      have hmul :
          (∑ k : Fin n,
            if 1 ≤ (k : ℕ) ∧ (k : ℕ) < s + 1 then
              exactPartialSum x ((k : ℕ) + 1) * δ k *
                ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < s + 1), (1 + δ j)
            else 0) * (1 + δ k₀) =
          ∑ k : Fin n,
            if 1 ≤ (k : ℕ) ∧ (k : ℕ) < s + 1 then
              exactPartialSum x ((k : ℕ) + 1) * δ k *
                ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < s + 2), (1 + δ j)
            else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · have hklt : k < k₀ := hk.2
          have hfilt :
              Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < s + 2) =
                insert k₀
                  (Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < s + 1)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hkj, hj2⟩
              by_cases hjeq : (j : ℕ) = s + 1
              · exact Or.inl (Fin.ext hjeq)
              · exact Or.inr ⟨hkj, by omega⟩
            · rintro (rfl | ⟨hkj, hj1⟩)
              · exact ⟨hklt, by simp [k₀]⟩
              · exact ⟨hkj, by omega⟩
          have hk₀_not :
              k₀ ∉ Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < s + 1) := by
            simp [k₀]
          rw [hfilt, Finset.prod_insert hk₀_not]
          ring
        · ring
      rw [hmul]
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hk₀_term :
          (if 1 ≤ (k₀ : ℕ) ∧ (k₀ : ℕ) < s + 2 then
            exactPartialSum x ((k₀ : ℕ) + 1) * δ k₀ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₀ < j ∧ (j : ℕ) < s + 2), (1 + δ j)
          else 0) = exactPartialSum x (s + 2) * δ k₀ := by
        have hcond : 1 ≤ (k₀ : ℕ) ∧ (k₀ : ℕ) < s + 2 := by simp [k₀]
        have hempty :
            Finset.univ.filter (fun j : Fin n ↦ k₀ < j ∧ (j : ℕ) < s + 2) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hkj, hj2⟩
          have h1 : s + 1 < (j : ℕ) := hkj
          omega
        simp [hcond, hempty, k₀]
      rw [hk₀_term, add_comm]
      congr 1
      have hk₀_lhs :
          (if 1 ≤ (k₀ : ℕ) ∧ (k₀ : ℕ) < s + 1 then
            exactPartialSum x ((k₀ : ℕ) + 1) * δ k₀ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₀ < j ∧ (j : ℕ) < s + 2), (1 + δ j)
          else 0) = 0 := by
        simp [k₀]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_lhs, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : (k : ℕ) ≠ s + 1 := fun hval ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hval)
      have hiff : (1 ≤ (k : ℕ) ∧ (k : ℕ) < s + 2) ↔ (1 ≤ (k : ℕ) ∧ (k : ℕ) < s + 1) := by
        omega
      simp only [hiff]

/-- Exact expansion of the forward rounding error `forwardError x δ n` as a weighted sum over
steps `1 ≤ k < n` (corresponding to 1-based indices `2 ≤ k ≤ n`) with trailing product
perturbations. -/
theorem forwardError_eq_sum {n : ℕ} (x δ : Fin n → ℝ) :
    forwardError x δ n =
      ∑ k : Fin n,
        if 1 ≤ (k : ℕ) then
          exactPartialSum x ((k : ℕ) + 1) * δ k *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j)
        else 0 := by
  rw [forwardError_eq_sum_of_le x δ le_rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkn : (k : ℕ) < n := k.isLt
  have hfilt :
      Finset.univ.filter (fun j : Fin n ↦ k < j ∧ (j : ℕ) < n) =
        Finset.univ.filter (fun j : Fin n ↦ k < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    exact j.isLt
  simp only [hkn, and_true, hfilt]

/-- One-based `Finset.Icc 2 n` form of the forward rounding error expansion
$E_n = \sum_{k=2}^n s_k \delta_k \prod_{j=k+1}^n (1 + \delta_j)$. -/
theorem forwardError_eq_sum_Icc {n : ℕ} (x δ : Fin n → ℝ) :
    forwardError x δ n =
      ∑ k ∈ Finset.Icc 2 n,
        exactPartialSum x k * (if hk : k - 1 < n then δ ⟨k - 1, hk⟩ else 0) *
          ∏ j ∈ Finset.Icc (k + 1) n,
            (1 + if hj : j - 1 < n then δ ⟨j - 1, hj⟩ else 0) := by
  rw [forwardError_eq_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 : 1 ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]
    exact ⟨by omega, k.isLt⟩
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change 1 ≤ m - 1
      omega
    · dsimp only
      omega
  · intro k _
    have hklt : (k : ℕ) + 1 - 1 < n := by simp [k.isLt]
    have hfin : (⟨(k : ℕ) + 1 - 1, hklt⟩ : Fin n) = k := Fin.ext (by simp)
    simp only [hklt, ↓reduceDIte, hfin]
    congr 1
    refine Finset.prod_bij (fun (j : Fin n) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Icc]
      exact ⟨Nat.succ_le_of_lt (Nat.succ_lt_succ hkj), j.isLt⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (k : ℕ) < m - 1
        omega
      · dsimp only
        omega
    · intro j _
      have hjlt : (j : ℕ) + 1 - 1 < n := by simp [j.isLt]
      have hjfin : (⟨(j : ℕ) + 1 - 1, hjlt⟩ : Fin n) = j := Fin.ext (by simp)
      simp only [hjlt, ↓reduceDIte, hjfin]

end ForwardErrorExpansion

/-! ### Elementary exponential and logarithm remainder bounds (Lemma 3.2) -/

section RealInequalities

/-- Symmetry bound $|e^x - 1| \le e^{|x|} - 1$ for every real $x$. -/
private lemma abs_exp_sub_one_le_exp_abs_sub_one (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · rw [abs_of_neg hx, abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx))]
    have hexp_mul : Real.exp x * (Real.exp (-x) - 1) = 1 - Real.exp x := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hle1 : Real.exp x ≤ 1 := (Real.exp_lt_one_iff.mpr hx).le
    have hnn : 0 ≤ Real.exp (-x) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_pos.mpr hx).le)
    calc
      -(Real.exp x - 1) = 1 - Real.exp x := by ring
      _ = Real.exp x * (Real.exp (-x) - 1) := hexp_mul.symm
      _ ≤ 1 * (Real.exp (-x) - 1) := mul_le_mul_of_nonneg_right hle1 hnn
      _ = Real.exp (-x) - 1 := one_mul _

/-- Nonnegativity of the quadratic-order remainder $x - \log(1 + x)$ on $(-1, \infty)$. -/
private lemma zero_le_sub_log_one_add {x : ℝ} (hx : -1 < x) :
    0 ≤ x - Real.log (1 + x) := by
  have hlog : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- Quadratic upper bound $x - \log(1 + x) \le u^2 / (1 - u)$ for all $|x| \le u < 1$. -/
private lemma sub_log_one_add_le {x u : ℝ} (hu : u < 1) (hx : |x| ≤ u) :
    x - Real.log (1 + x) ≤ u ^ 2 / (1 - u) := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have h1x_pos : 0 < 1 + x := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_le : 1 - u ≤ 1 + x := by linarith
  have hinv_log : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  rw [Real.log_inv] at hinv_log
  have hsub_le : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
    have hring : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by
      have hne : 1 + x ≠ 0 := h1x_pos.ne'
      field_simp [hne]
      ring
    linarith
  have hsq : x ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  calc
    x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := hsub_le
    _ ≤ u ^ 2 / (1 + x) := div_le_div_of_nonneg_right hsq h1x_pos.le
    _ ≤ u ^ 2 / (1 - u) := div_le_div_of_nonneg_left (sq_nonneg u) h1u_pos h1u_le

end RealInequalities

/-! ### Maximal product perturbation bound (Lemma 3.2) -/

section ProductTailBound

private lemma condExp_eq_zero_of_indep {Ω : Type*} {m₁ m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm₁ : m₁ ≤ mΩ) (hm : m ≤ mΩ) (hX_m₁ : Measurable[m₁] X)
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (hindep : Indep m₁ m P) :
    P[X | m] =ᵐ[P] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (m := m) (m₀ := mΩ) (μ := P) hm hX_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs0 : MeasurableSet s := hm s hs
  have hind_ind : IndepFun (s.indicator (fun _ : Ω ↦ (1 : ℝ))) X P := by
    rw [IndepFun_iff_Indep]
    have hsm_ind : StronglyMeasurable[m] (s.indicator (fun _ : Ω ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hs
    exact indep_of_indep_of_le hindep.symm hsm_ind.measurable.comap_le hX_m₁.comap_le
  have hmul : ∫ ω in s, X ω ∂P = ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω * X ω ∂P := by
    rw [← integral_indicator hs0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [integral_zero, eq_comm, hmul, hind_ind.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator hs0).aestronglyMeasurable
    (hX_m₁.mono hm₁ le_rfl).aestronglyMeasurable,
    hX_mean, mul_zero]

private lemma integrable_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {C : ℝ} (hX : Measurable X)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    Integrable X P := by
  refine Integrable.of_mem_Icc (-C) C hX.aemeasurable ?_
  filter_upwards [hbound] with ω hω
  exact abs_le.mp hω

private lemma abs_prod_one_add_sub_one_le_gammaTilde
    {n : ℕ} {δ : Fin n → ℝ} {u δ₀ S_bound : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hS_nn : 0 ≤ S_bound)
    (hδ_bdd : ∀ j : Fin n, |δ j| ≤ u)
    (hsum_bdd : ∀ k : Fin n,
      |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), δ j| ≤ S_bound)
    (hS_le : S_bound ≤ failFactor δ₀ * Real.sqrt n * u)
    (k : Fin n) :
    |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j) - 1| ≤
      gammaTilde n u δ₀ := by
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k < j)
  have hpos : ∀ j ∈ T, 0 < 1 + δ j := fun j _ ↦ by
    have := (abs_le.mp (hδ_bdd j)).1
    linarith
  have hprod_eq : ∏ j ∈ T, (1 + δ j) = Real.exp (∑ j ∈ T, Real.log (1 + δ j)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact (Real.exp_log (hpos j hj)).symm
  rw [hprod_eq]
  have hexp_abs := abs_exp_sub_one_le_exp_abs_sub_one (∑ j ∈ T, Real.log (1 + δ j))
  have hrem_nn : ∀ j ∈ T, 0 ≤ δ j - Real.log (1 + δ j) := fun j _ ↦
    zero_le_sub_log_one_add (by linarith [(abs_le.mp (hδ_bdd j)).1])
  have hrem_le : ∀ j ∈ T, δ j - Real.log (1 + δ j) ≤ u ^ 2 / (1 - u) := fun j _ ↦
    sub_log_one_add_le hu1 (hδ_bdd j)
  have hlog_split :
      ∑ j ∈ T, Real.log (1 + δ j) =
        (∑ j ∈ T, δ j) - ∑ j ∈ T, (δ j - Real.log (1 + δ j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrem_sum_nn : 0 ≤ ∑ j ∈ T, (δ j - Real.log (1 + δ j)) :=
    Finset.sum_nonneg fun j hj ↦ hrem_nn j hj
  have hT_card : (T.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (T.card_le_univ.trans_eq (Fintype.card_fin n))
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hrem_sum_le : ∑ j ∈ T, (δ j - Real.log (1 + δ j)) ≤ (n : ℝ) * u ^ 2 / (1 - u) := by
    calc
      ∑ j ∈ T, (δ j - Real.log (1 + δ j))
          ≤ ∑ _j ∈ T, (u ^ 2 / (1 - u)) := Finset.sum_le_sum fun j hj ↦ hrem_le j hj
      _ = (T.card : ℝ) * (u ^ 2 / (1 - u)) := by simp
      _ ≤ (n : ℝ) * (u ^ 2 / (1 - u)) :=
          mul_le_mul_of_nonneg_right hT_card (div_nonneg (sq_nonneg u) h1u_pos.le)
      _ = (n : ℝ) * u ^ 2 / (1 - u) := by ring
  have hS_div : S_bound ≤ S_bound / (1 - u) :=
    le_div_self hS_nn h1u_pos (by linarith)
  have hlog_abs :
      |∑ j ∈ T, Real.log (1 + δ j)| ≤
        (failFactor δ₀ * Real.sqrt n * u + n * u ^ 2) / (1 - u) := by
    calc
      |∑ j ∈ T, Real.log (1 + δ j)|
          = |(∑ j ∈ T, δ j) - ∑ j ∈ T, (δ j - Real.log (1 + δ j))| := by rw [hlog_split]
      _ ≤ |∑ j ∈ T, δ j| + |∑ j ∈ T, (δ j - Real.log (1 + δ j))| := abs_sub _ _
      _ = |∑ j ∈ T, δ j| + ∑ j ∈ T, (δ j - Real.log (1 + δ j)) := by
          rw [abs_of_nonneg hrem_sum_nn]
      _ ≤ S_bound + (n : ℝ) * u ^ 2 / (1 - u) := add_le_add (hsum_bdd k) hrem_sum_le
      _ ≤ S_bound / (1 - u) + (n : ℝ) * u ^ 2 / (1 - u) := add_le_add hS_div le_rfl
      _ ≤ (failFactor δ₀ * Real.sqrt n * u) / (1 - u) + (n : ℝ) * u ^ 2 / (1 - u) := by
          gcongr
      _ = (failFactor δ₀ * Real.sqrt n * u + n * u ^ 2) / (1 - u) := by ring
  rw [gammaTilde_def]
  exact hexp_abs.trans (sub_le_sub_right (Real.exp_le_exp.mpr hlog_abs) 1)

/-- **Lemma 3.2 (maximal product perturbation bound, `Fin n` form)**: for mutually independent
mean-zero random variables $\delta_0, \ldots, \delta_{n-1}$ satisfying $|\delta_k| \le u < 1$
almost surely and any failure probability $\delta_0 \in (0, 1)$,
$$\mathbb{P}\left[\max_{0 \le k < n} \left|\prod_{j > k} (1 + \delta_j) - 1\right| >
\tilde{\gamma}_n(u, \delta_0)\right] \le \delta_0.$$ -/
theorem measureReal_max_abs_prod_one_add_sub_one_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (δ : Fin n → Ω → ℝ) {u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ u) :
    P.real {ω | ∃ k : Fin n,
      gammaTilde n u δ₀ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|} ≤
      δ₀ := by
  let revIdx : Fin n → Fin n := fun i ↦ ⟨n - 1 - i.1, by omega⟩
  have hrevIdx_inj : Function.Injective revIdx := by
    intro i₁ i₂ h
    have hval : n - 1 - i₁.1 = n - 1 - i₂.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let δ_rev : Fin n → Ω → ℝ := fun i ω ↦ δ (revIdx i) ω
  have hδ_rev_indep : iIndepFun δ_rev P := hδ_indep.precomp hrevIdx_inj
  have hδ_rev_meas : ∀ i, Measurable (δ_rev i) := fun i ↦ hδ_meas (revIdx i)
  have hδ_rev_mean : ∀ i, ∫ ω, δ_rev i ω ∂P = 0 := fun i ↦ hδ_mean (revIdx i)
  have hδ_rev_bound : ∀ i, ∀ᵐ ω ∂P, |δ_rev i ω| ≤ u := fun i ↦ hδ_bound (revIdx i)
  let u_seq : ℕ → Ω → ℝ := fun k ω ↦ match k with
    | 0 => 0
    | i + 1 => seqExtend δ_rev i ω
  have hu_sm : ∀ k, StronglyMeasurable (u_seq k) := fun k ↦ by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ i => exact stronglyMeasurable_seqExtend hδ_rev_meas i
  let ℱ := Filtration.natural u_seq hu_sm
  let Z : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range m, seqExtend δ_rev i ω
  have hZ_zero : ∀ ω, Z 0 ω = 0 := fun _ ↦ by simp [Z]
  have hZ_adp : StronglyAdapted ℱ Z := fun m ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have him : i + 1 ≤ m := Finset.mem_range.mp hi
    exact (Filtration.stronglyAdapted_natural hu_sm).stronglyMeasurable_le him
  have hseq_int : ∀ i, Integrable (seqExtend δ_rev i) P := fun i ↦ by
    by_cases hi : i < n
    · rw [seqExtend_eq_of_lt δ_rev hi]
      exact integrable_of_ae_abs_le (hδ_rev_meas ⟨i, hi⟩) (hδ_rev_bound ⟨i, hi⟩)
    · rw [seqExtend_eq_zero_of_le δ_rev (not_lt.mp hi)]
      exact integrable_zero _ _ _
  have hZ_int : ∀ m, Integrable (Z m) P := fun m ↦ by
    have hsum : Z m = ∑ i ∈ Finset.range m, seqExtend δ_rev i := by
      ext ω
      simp [Z]
    rw [hsum]
    exact integrable_finsetSum' _ fun i _ ↦ hseq_int i
  have hZ_mg : Martingale Z ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hZ_adp hZ_int fun m ↦ ?_
    have hdiff : Z (m + 1) - Z m = seqExtend δ_rev m := by
      ext ω
      simp [Z, Finset.sum_range_succ]
    rw [hdiff]
    by_cases hm : m < n
    · rw [seqExtend_eq_of_lt δ_rev hm]
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m
      have hm_not : (⟨m, hm⟩ : Fin n) ∉ S := by
        simp [S]
      have hind_S :
          Indep (MeasurableSpace.comap (δ_rev ⟨m, hm⟩) inferInstance)
            (⨆ i ∈ S, MeasurableSpace.comap (δ_rev i) inferInstance) P := by
        have hsing := indep_iSup_of_disjoint (fun i ↦ (hδ_rev_meas i).comap_le)
          hδ_rev_indep.iIndep (S := ({⟨m, hm⟩} : Set (Fin n))) (T := (S : Set (Fin n)))
          (Set.disjoint_singleton_left.mpr hm_not)
        simpa [iSup_singleton] using hsing
      have hℱ_le : ℱ m ≤ ⨆ i ∈ S, MeasurableSpace.comap (δ_rev i) inferInstance := by
        refine iSup₂_le fun k hk ↦ ?_
        cases k with
        | zero =>
          have h0 : u_seq 0 = fun _ ↦ (0 : ℝ) := rfl
          rw [h0, MeasurableSpace.comap_const]
          exact bot_le
        | succ r =>
          have hr_lt : r < n := by omega
          have hreq : u_seq (r + 1) = δ_rev ⟨r, hr_lt⟩ := seqExtend_eq_of_lt δ_rev hr_lt
          rw [hreq]
          have hrS : (⟨r, hr_lt⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          exact le_biSup (fun i : Fin n ↦ MeasurableSpace.comap (δ_rev i) inferInstance) hrS
      have hind_ℱ :
          Indep (MeasurableSpace.comap (δ_rev ⟨m, hm⟩) inferInstance) (ℱ m) P :=
        indep_of_indep_of_le_right hind_S hℱ_le
      have hδ_int : Integrable (δ_rev ⟨m, hm⟩) P :=
        integrable_of_ae_abs_le (hδ_rev_meas ⟨m, hm⟩) (hδ_rev_bound ⟨m, hm⟩)
      exact condExp_eq_zero_of_indep (hδ_rev_meas ⟨m, hm⟩).comap_le (ℱ.le m)
        (comap_measurable (δ_rev ⟨m, hm⟩)) hδ_int (hδ_rev_mean ⟨m, hm⟩) hind_ℱ
    · rw [seqExtend_eq_zero_of_le δ_rev (not_lt.mp hm), condExp_zero]
  have hZ_bound : ∀ k < n, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (-u) u := fun k hk ↦ by
    have hdiff : ∀ ω, Z (k + 1) ω - Z k ω = δ_rev ⟨k, hk⟩ ω := fun ω ↦ by
      simp [Z, Finset.sum_range_succ, seqExtend_lt δ_rev hk ω]
    filter_upwards [hδ_rev_bound ⟨k, hk⟩] with ω hω
    rw [hdiff ω]
    exact abs_le.mp hω
  have hwidth : ∀ k < n, ∀ᵐ ω ∂P, u - (-u) ≤ 2 * u := fun _ _ ↦
    ae_of_all _ fun _ ↦ by linarith
  have hazuma :=
    hZ_mg.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc n (fun _ ↦ u) hδ0 hδ1
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
      hZ_bound hwidth
  have hlam :
      Real.sqrt (2 * Real.log (2 / δ₀)) * Real.sqrt (∑ _k ∈ Finset.range n, u ^ 2) =
        failFactor δ₀ * Real.sqrt n * u := by
    rw [← failFactor_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hu0, mul_assoc]
  rw [hlam] at hazuma
  have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin n, |δ j ω| ≤ u :=
    (ae_all_iff).mpr hδ_bound
  have hnull : P.real {ω | ¬ ∀ j : Fin n, |δ j ω| ≤ u} = 0 := by
    rw [measureReal_eq_zero_iff, ← ae_iff]
    exact hae_all
  have hsub :
      {ω | ∃ k : Fin n,
        gammaTilde n u δ₀ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|} ⊆
      {ω | ∃ m ≤ n, failFactor δ₀ * Real.sqrt n * u < |Z m ω - Z 0 ω|} ∪
        {ω | ¬ ∀ j : Fin n, |δ j ω| ≤ u} := by
    intro ω hω
    by_cases hbdd : ∀ j : Fin n, |δ j ω| ≤ u
    · left
      rw [Set.mem_ofPred_eq]
      by_contra hnot
      push Not at hnot
      rcases hω with ⟨k, hk_gt⟩
      have hsum_bdd : ∀ k' : Fin n,
          |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k' < j), δ j ω| ≤
            failFactor δ₀ * Real.sqrt n * u := by
        intro k'
        let m := n - 1 - k'.1
        have hm_le : m ≤ n := by omega
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k' < j), δ j ω = Z m ω - Z 0 ω := by
          rw [hZ_zero ω, sub_zero]
          dsimp only [Z]
          refine Finset.sum_bij (fun (j : Fin n) _ ↦ n - 1 - j.1) ?_ ?_ ?_ ?_
          · intro j hj
            have hkj : k' < j := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_range]
            have hjlt : (j : ℕ) < n := j.isLt
            have hkj' : (k' : ℕ) < (j : ℕ) := hkj
            dsimp only [m]
            omega
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
          · intro r hr
            rw [Finset.mem_range] at hr
            have hrn : n - 1 - r < n := by omega
            refine ⟨⟨n - 1 - r, hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change (k' : ℕ) < n - 1 - r
              dsimp only [m] at hr
              omega
            · dsimp only
              omega
          · intro j _
            have hjlt : n - 1 - j.1 < n := by omega
            rw [seqExtend_lt δ_rev hjlt ω]
            dsimp only [δ_rev, revIdx]
            congr 1
            ext
            dsimp only
            have hjl : j.1 < n := j.isLt
            omega
        rw [hsum_eq]
        exact hnot m hm_le
      have hS_nn : 0 ≤ failFactor δ₀ * Real.sqrt n * u :=
        mul_nonneg (mul_nonneg (failFactor_nonneg δ₀) (Real.sqrt_nonneg n)) hu0
      have hprod_le := abs_prod_one_add_sub_one_le_gammaTilde (n := n) (δ := fun j ↦ δ j ω)
        hu0 hu1 hS_nn hbdd hsum_bdd le_rfl k
      exact hk_gt.not_ge hprod_le
    · exact Or.inr hbdd
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Lemma 3.2 (maximal product perturbation bound, one-based `Finset.Icc 1 n` form)**:
for mutually independent mean-zero random variables $\delta_0, \ldots, \delta_{n-1}$ satisfying
$|\delta_k| \le u < 1$ almost surely and any $\delta_0 \in (0, 1)$,
$$\mathbb{P}\left[\max_{1 \le k \le n} \left|\prod_{j=k+1}^n (1 + \delta_{j-1}) - 1\right| >
\tilde{\gamma}_n(u, \delta_0)\right] \le \delta_0.$$ -/
theorem measureReal_max_Icc_abs_prod_one_add_sub_one_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (δ : Fin n → Ω → ℝ) {u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ u) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 n,
      gammaTilde n u δ₀ <
        |∏ j ∈ Finset.Icc (k + 1) n,
          (1 + if hj : j - 1 < n then δ ⟨j - 1, hj⟩ ω else 0) - 1|} ≤ δ₀ := by
  have hsub :
      {ω | ∃ k ∈ Finset.Icc 1 n,
        gammaTilde n u δ₀ <
          |∏ j ∈ Finset.Icc (k + 1) n,
            (1 + if hj : j - 1 < n then δ ⟨j - 1, hj⟩ ω else 0) - 1|} ⊆
      {ω | ∃ k : Fin n,
        gammaTilde n u δ₀ <
          |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|} := by
    rintro ω ⟨k, hk, hgt⟩
    rw [Finset.mem_Icc] at hk
    let k' : Fin n := ⟨k - 1, by omega⟩
    refine ⟨k', ?_⟩
    have hprod_eq :
        ∏ j ∈ Finset.Icc (k + 1) n,
            (1 + if hj : j - 1 < n then δ ⟨j - 1, hj⟩ ω else 0) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k' < j), (1 + δ j ω) := by
      refine Finset.prod_bij (fun j hj ↦ ⟨j - 1, by
        have hjm := Finset.mem_Icc.mp hj
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hjm := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change k - 1 < j - 1
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_Icc.mp hj₁
        have h2 := Finset.mem_Icc.mp hj₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · intro j hj
        have hkj : k' < j := (Finset.mem_filter.mp hj).2
        have hk'j : k - 1 < (j : ℕ) := hkj
        refine ⟨(j : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, ?_⟩
        ext
        simp
      · intro j hj
        have hjm := Finset.mem_Icc.mp hj
        have hjlt : j - 1 < n := by omega
        simp only [hjlt, ↓reduceDIte]
    rwa [← hprod_eq]
  exact (measureReal_mono hsub).trans
    (measureReal_max_abs_prod_one_add_sub_one_gt_le δ hu0 hu1 hδ0 hδ1
      hδ_indep hδ_meas hδ_mean hδ_bound)

end ProductTailBound

/-! ### First structural bound (Theorem 3.3) and independent-data bridge -/

section StructuralBound

private lemma indep_comap_sup_iSup {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {x δ : Fin n → Ω → ℝ}
    (hx_meas : ∀ i, Measurable (x i)) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_indep : iIndepFun δ P)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P)
    {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) :
    Indep (MeasurableSpace.comap (δ j) inferInstance)
      ((⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ⊔
        ⨆ k ∈ S, MeasurableSpace.comap (δ k) inferInstance) P := by
  let xVec : Ω → (Fin n → ℝ) := fun ω i ↦ x i ω
  let δVec : Ω → (Fin n → ℝ) := fun ω k ↦ δ k ω
  have hxVec_meas : Measurable xVec := Measurable.of_eval hx_meas
  have hδVec_meas : Measurable δVec := Measurable.of_eval hδ_meas
  let m : Option (Fin n) → MeasurableSpace Ω
    | none => MeasurableSpace.comap xVec inferInstance
    | some k => MeasurableSpace.comap (δ k) inferInstance
  have hm_le : ∀ t, m t ≤ mΩ := fun t ↦ by
    cases t with
    | none => exact hxVec_meas.comap_le
    | some k => exact (hδ_meas k).comap_le
  have hδk_le : ∀ k : Fin n,
      MeasurableSpace.comap (δ k) inferInstance ≤
        MeasurableSpace.comap δVec inferInstance := fun k ↦ by
    have hcomp : δ k = (fun v : Fin n → ℝ ↦ v k) ∘ δVec := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
  have hiIndep : iIndep m P := by
    rw [iIndep_iff]
    intro T A hA
    by_cases hnone : none ∈ T
    · let T' := T.erase none
      let S' : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ some k ∈ T'
      have hinter_eq : (⋂ t ∈ T', A t) = ⋂ k ∈ S', A (some k) := by
        ext ω
        simp only [Set.mem_iInter, S', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h k hk
          exact h (some k) hk
        · intro h t ht
          cases t with
          | none => exact absurd ht (Finset.notMem_erase none T)
          | some k => exact h k ht
      have hA_δVec :
          MeasurableSet[MeasurableSpace.comap δVec inferInstance] (⋂ k ∈ S', A (some k)) := by
        refine MeasurableSet.biInter (Finset.countable_toSet S') fun k hk ↦ ?_
        have hkT : some k ∈ T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).2
        exact hδk_le k _ (hA (some k) hkT)
      have hA_xVec : MeasurableSet[MeasurableSpace.comap xVec inferInstance] (A none) :=
        hA none hnone
      have hT_split : (⋂ t ∈ T, A t) = A none ∩ ⋂ k ∈ S', A (some k) := by
        rw [← hinter_eq, ← Finset.insert_erase hnone, Finset.set_biInter_insert]
      rw [hT_split, hxδ_indep.meas_inter hA_xVec hA_δVec]
      have hδ_prod : P (⋂ k ∈ S', A (some k)) = ∏ k ∈ S', P (A (some k)) :=
        hδ_indep.meas_biInter fun k hk ↦
          hA (some k) (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).2)
      rw [hδ_prod]
      have hprod_eq : ∏ k ∈ S', P (A (some k)) = ∏ t ∈ T', P (A t) := by
        refine Finset.prod_bij (fun k _ ↦ some k) ?_ ?_ ?_ ?_
        · intro k hk
          exact (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ heq
          exact Option.some.inj heq
        · intro t ht
          cases t with
          | none => exact absurd ht (Finset.notMem_erase none T)
          | some k => exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
        · intro _ _
          rfl
      have hT_eq : insert none T' = T := Finset.insert_erase hnone
      rw [hprod_eq, ← hT_eq, Finset.prod_insert (Finset.notMem_erase none T)]
    · let S' : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ some k ∈ T
      have hinter_eq : (⋂ t ∈ T, A t) = ⋂ k ∈ S', A (some k) := by
        ext ω
        simp only [Set.mem_iInter, S', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h k hk
          exact h (some k) hk
        · intro h t ht
          cases t with
          | none => exact absurd ht hnone
          | some k => exact h k ht
      rw [hinter_eq, hδ_indep.meas_biInter fun k hk ↦ hA (some k) (Finset.mem_filter.mp hk).2]
      refine Finset.prod_bij (fun k _ ↦ some k) ?_ ?_ ?_ ?_
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq
        exact Option.some.inj heq
      · intro t ht
        cases t with
        | none => exact absurd ht hnone
        | some k => exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      · intro _ _
        rfl
  let U : Set (Option (Fin n)) := {some j}
  let V : Set (Option (Fin n)) := insert none (some '' (S : Set (Fin n)))
  have hUV : Disjoint U V := by
    rw [Set.disjoint_singleton_left]
    rintro (h | ⟨k, hk, heq⟩)
    · cases h
    · exact hj (Option.some.inj heq ▸ hk)
  have hind := indep_iSup_of_disjoint hm_le hiIndep hUV
  have hU_eq : (⨆ t ∈ U, m t) = MeasurableSpace.comap (δ j) inferInstance := by
    simp [U, m]
  have hV_ge :
      (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ⊔
          ⨆ k ∈ S, MeasurableSpace.comap (δ k) inferInstance ≤
        ⨆ t ∈ V, m t := by
    refine sup_le ?_ ?_
    · refine iSup_le fun i ↦ ?_
      have hxi_le : MeasurableSpace.comap (x i) inferInstance ≤ m none := by
        have hcomp : x i = (fun v : Fin n → ℝ ↦ v i) ∘ xVec := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
      exact hxi_le.trans (le_biSup (s := V) m (Set.mem_insert _ _))
    · refine iSup₂_le fun k hk ↦ ?_
      exact le_biSup (s := V) m (Set.mem_insert_of_mem none ⟨k, hk, rfl⟩)
  rw [hU_eq] at hind
  exact indep_of_indep_of_le_right hind hV_ge

private def revDeltaTail {n : ℕ} {Ω : Type*} (δ : Fin n → Ω → ℝ) (r : ℕ) (ω : Ω) : ℝ :=
  if hr : 1 ≤ r ∧ r ≤ n - 1 then δ ⟨n - r, by omega⟩ ω else 0

private lemma stronglyMeasurable_revDeltaTail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} (hδ : ∀ k, Measurable (δ k)) (r : ℕ) :
    StronglyMeasurable (revDeltaTail δ r) := by
  by_cases hr : 1 ≤ r ∧ r ≤ n - 1
  · have heq : revDeltaTail δ r = δ ⟨n - r, by omega⟩ := by
      ext ω
      simp [revDeltaTail, hr]
    rw [heq]
    exact (hδ ⟨n - r, by omega⟩).stronglyMeasurable
  · have heq : revDeltaTail δ r = fun _ ↦ (0 : ℝ) := by
      ext ω
      simp [revDeltaTail, hr]
    rw [heq]
    exact stronglyMeasurable_const

private def revJointFiltration {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (x δ : Fin n → Ω → ℝ) (hx : ∀ i, Measurable (x i)) (hδ : ∀ k, Measurable (δ k)) :
    Filtration ℕ mΩ :=
  Filtration.const ℕ (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance)
      (iSup_le fun i ↦ (hx i).comap_le) ⊔
    Filtration.natural (revDeltaTail δ) (stronglyMeasurable_revDeltaTail hδ)

private def revProdTail {n : ℕ} {Ω : Type*} (δ : Fin n → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  if m < n - 1 then
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - m < (j : ℕ)), (1 + δ j ω)
  else 1

private lemma stronglyMeasurable_revProdTail {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hδ : ∀ k, Measurable (δ k)) (m : ℕ) :
    StronglyMeasurable[revJointFiltration x δ hx hδ m] (revProdTail δ m) := by
  by_cases hm : m < n - 1
  · have heq : revProdTail δ m = fun ω ↦
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - m < (j : ℕ)), (1 + δ j ω) := by
      ext ω
      simp [revProdTail, hm]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_prod _ fun j hj ↦ ?_
    have hkj : n - 1 - m < (j : ℕ) := (Finset.mem_filter.mp hj).2
    have hjlt : (j : ℕ) < n := j.isLt
    let r := n - (j : ℕ)
    have hr1 : 1 ≤ r := by omega
    have hrm : r ≤ m := by omega
    have hrn : r ≤ n - 1 := by omega
    have hrev_eq : (fun ω ↦ δ j ω) = revDeltaTail δ r := by
      ext ω
      have hfin : (⟨n - r, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only [r]; omega)
      simp [revDeltaTail, hr1, hrn, hfin]
    have hnat_le :
        Filtration.natural (revDeltaTail δ) (stronglyMeasurable_revDeltaTail hδ) m ≤
          revJointFiltration x δ hx hδ m := by
      rw [revJointFiltration, Filtration.coeFn_sup, Pi.sup_apply]
      exact le_sup_right
    have hδj_sm : StronglyMeasurable[revJointFiltration x δ hx hδ m] (fun ω ↦ δ j ω) := by
      rw [hrev_eq]
      exact ((Filtration.stronglyAdapted_natural
        (stronglyMeasurable_revDeltaTail hδ)).stronglyMeasurable_le hrm).mono hnat_le
    exact stronglyMeasurable_const.add hδj_sm
  · have heq : revProdTail δ m = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [revProdTail, hm]
    rw [heq]
    exact stronglyMeasurable_const

private def revMaskSet {n : ℕ} {Ω : Type*} (δ : Fin n → Ω → ℝ)
    (E_data : Set Ω) (γ : ℝ) (m : ℕ) : Set Ω :=
  E_data ∩ ⋂ r ∈ Finset.range (min (m + 1) (n - 1)), {ω | |revProdTail δ r ω - 1| ≤ γ}

private lemma measurableSet_revMaskSet {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hδ : ∀ k, Measurable (δ k))
    {E_data : Set Ω}
    (hE_m : MeasurableSet[⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance] E_data)
    (γ : ℝ) (m : ℕ) :
    MeasurableSet[revJointFiltration x δ hx hδ m] (revMaskSet δ E_data γ m) := by
  have hmData_le :
      (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ≤
        revJointFiltration x δ hx hδ m := by
    rw [revJointFiltration, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    exact le_sup_left
  refine (hmData_le E_data hE_m).inter ?_
  refine MeasurableSet.biInter
    (Finset.countable_toSet (Finset.range (min (m + 1) (n - 1)))) fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hr) (min_le_left _ _))
  have hsm : StronglyMeasurable[revJointFiltration x δ hx hδ m]
      (fun ω ↦ |revProdTail δ r ω - 1|) :=
    (((stronglyMeasurable_revProdTail hx hδ r).mono
      ((revJointFiltration x δ hx hδ).mono hrm)).sub stronglyMeasurable_const).norm
  exact measurableSet_le hsm.measurable measurable_const

private lemma stronglyMeasurable_exactPartialSum_rev {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hδ : ∀ k, Measurable (δ k)) (m : ℕ) :
    StronglyMeasurable[revJointFiltration x δ hx hδ 0]
      (fun ω ↦ exactPartialSum (fun i ↦ x i ω) (n - m)) := by
  simp_rw [exactPartialSum_def]
  have hmData_le :
      (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ≤
        revJointFiltration x δ hx hδ 0 := by
    rw [revJointFiltration, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    exact le_sup_left
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < n - m
  · simp only [hi, ↓reduceIte]
    have hxi_m : Measurable[⨆ j : Fin n, MeasurableSpace.comap (x j) inferInstance] (x i) :=
      (Measurable.of_comap_le le_rfl).mono
        (le_iSup (fun j : Fin n ↦ MeasurableSpace.comap (x j) inferInstance) i) le_rfl
    exact hxi_m.stronglyMeasurable.mono hmData_le
  · simp only [hi, ↓reduceIte]
    exact stronglyMeasurable_const

private noncomputable def revMaskedCoef {n : ℕ} {Ω : Type*} (x δ : Fin n → Ω → ℝ)
    (E_data : Set Ω) (γ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  if m < n - 1 then
    (revMaskSet δ E_data γ m).indicator (fun _ ↦ (1 : ℝ)) ω *
      (exactPartialSum (fun i ↦ x i ω) (n - m) * revProdTail δ m ω)
  else 0

private noncomputable def revMaskedInc {n : ℕ} {Ω : Type*} (x δ : Fin n → Ω → ℝ)
    (E_data : Set Ω) (γ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  if hm : m < n - 1 then revMaskedCoef x δ E_data γ m ω * δ ⟨n - 1 - m, by omega⟩ ω else 0

private noncomputable def revMaskedSum {n : ℕ} {Ω : Type*} (x δ : Fin n → Ω → ℝ)
    (E_data : Set Ω) (γ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.range m, revMaskedInc x δ E_data γ r ω

private lemma stronglyMeasurable_revMaskedCoef {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hδ : ∀ k, Measurable (δ k))
    {E_data : Set Ω}
    (hE_m : MeasurableSet[⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance] E_data)
    (γ : ℝ) (m : ℕ) :
    StronglyMeasurable[revJointFiltration x δ hx hδ m] (revMaskedCoef x δ E_data γ m) := by
  by_cases hm : m < n - 1
  · have heq : revMaskedCoef x δ E_data γ m = fun ω ↦
        (revMaskSet δ E_data γ m).indicator (fun _ ↦ (1 : ℝ)) ω *
          (exactPartialSum (fun i ↦ x i ω) (n - m) * revProdTail δ m ω) := by
      ext ω
      simp [revMaskedCoef, hm]
    rw [heq]
    exact (stronglyMeasurable_const.indicator (measurableSet_revMaskSet hx hδ hE_m γ m)).mul
      (((stronglyMeasurable_exactPartialSum_rev hx hδ m).mono
        ((revJointFiltration x δ hx hδ).mono (Nat.zero_le m))).mul
        (stronglyMeasurable_revProdTail hx hδ m))
  · have heq : revMaskedCoef x δ E_data γ m = fun _ ↦ (0 : ℝ) := by
      ext ω
      simp [revMaskedCoef, hm]
    rw [heq]
    exact stronglyMeasurable_const

private lemma abs_revMaskedCoef_le {n : ℕ} {Ω : Type*} (x δ : Fin n → Ω → ℝ)
    {E_data : Set Ω} {γ B : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hE_bound : ∀ ω ∈ E_data, ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B) (m : ℕ) (ω : Ω) :
    |revMaskedCoef x δ E_data γ m ω| ≤ B * (1 + γ) := by
  dsimp only [revMaskedCoef]
  split_ifs with hm
  · by_cases hω : ω ∈ revMaskSet δ E_data γ m
    · rw [Set.indicator_of_mem hω, one_mul, abs_mul]
      have hωE : ω ∈ E_data := hω.1
      have hs_le : |exactPartialSum (fun i ↦ x i ω) (n - m)| ≤ B := by
        let idx : Fin (n - 1) := ⟨n - 2 - m, by omega⟩
        have hidx_eq : idx.1 + 2 = n - m := by dsimp only [idx]; omega
        have hsq : exactPartialSum (fun i ↦ x i ω) (n - m) ^ 2 ≤
            ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 := by
          rw [norm_partialSumVec_sq]
          have hle := Finset.single_le_sum
            (fun j _ ↦ sq_nonneg (exactPartialSum (fun i ↦ x i ω) (j.1 + 2)))
            (Finset.mem_univ idx)
          simpa [hidx_eq] using hle
        have hsqB : exactPartialSum (fun i ↦ x i ω) (n - m) ^ 2 ≤ B ^ 2 :=
          hsq.trans (pow_le_pow_left₀ (norm_nonneg _) (hE_bound ω hωE) 2)
        simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hB] using Real.sqrt_le_sqrt hsqB
      have hm_mem : m ∈ Finset.range (min (m + 1) (n - 1)) := by
        rw [Finset.mem_range]
        exact lt_min (Nat.lt_succ_self m) hm
      have hmem_m := Set.mem_iInter₂.mp hω.2 m hm_mem
      have hprod_sub : |revProdTail δ m ω - 1| ≤ γ := hmem_m
      have hprod_le : |revProdTail δ m ω| ≤ 1 + γ := by
        calc
          |revProdTail δ m ω| = |(revProdTail δ m ω - 1) + 1| := by ring_nf
          _ ≤ |revProdTail δ m ω - 1| + |1| := abs_add_le _ _
          _ ≤ γ + 1 := by linarith [(abs_one : |(1 : ℝ)| = 1)]
          _ = 1 + γ := add_comm _ _
      exact mul_le_mul hs_le hprod_le (abs_nonneg _) hB
    · rw [Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact mul_nonneg hB (by linarith)
  · rw [abs_zero]
    exact mul_nonneg hB (by linarith)

private lemma martingale_revMaskedSum {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x δ : Fin n → Ω → ℝ} {u γ B : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hx_meas : ∀ i, Measurable (x i))
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ u)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P)
    {E_data : Set Ω}
    (hE_m : MeasurableSet[⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance] E_data)
    (hE_bound : ∀ ω ∈ E_data, ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B) :
    Martingale (revMaskedSum x δ E_data γ) (revJointFiltration x δ hx_meas hδ_meas) P := by
  let 𝒢 := revJointFiltration x δ hx_meas hδ_meas
  have hinc_meas : ∀ m, Measurable (revMaskedInc x δ E_data γ m) := fun m ↦ by
    by_cases hm : m < n - 1
    · have heq : revMaskedInc x δ E_data γ m =
          fun ω ↦ revMaskedCoef x δ E_data γ m ω * δ ⟨n - 1 - m, by omega⟩ ω := by
        ext ω
        simp [revMaskedInc, hm]
      rw [heq]
      exact ((stronglyMeasurable_revMaskedCoef hx_meas hδ_meas hE_m γ m).mono
        (𝒢.le m)).measurable.mul (hδ_meas ⟨n - 1 - m, by omega⟩)
    · have heq : revMaskedInc x δ E_data γ m = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [revMaskedInc, hm]
      rw [heq]
      exact measurable_const
  have hinc_int : ∀ m, Integrable (revMaskedInc x δ E_data γ m) P := fun m ↦ by
    by_cases hm : m < n - 1
    · refine integrable_of_ae_abs_le (hinc_meas m) (C := B * (1 + γ) * u) ?_
      filter_upwards [hδ_bound ⟨n - 1 - m, by omega⟩] with ω hω
      simp only [revMaskedInc, hm, ↓reduceDIte, abs_mul]
      exact mul_le_mul (abs_revMaskedCoef_le x δ hγ hB hE_bound m ω) hω
        (abs_nonneg _) (mul_nonneg hB (by linarith))
    · have heq : revMaskedInc x δ E_data γ m = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [revMaskedInc, hm]
      rw [heq]
      exact integrable_zero _ _ _
  have hZ_adp : StronglyAdapted 𝒢 (revMaskedSum x δ E_data γ) := fun m ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    by_cases hrn : r < n - 1
    · have heq : revMaskedInc x δ E_data γ r =
          fun ω ↦ revMaskedCoef x δ E_data γ r ω * revDeltaTail δ (r + 1) ω := by
        ext ω
        have h1 : 1 ≤ r + 1 := by omega
        have h2 : r + 1 ≤ n - 1 := by omega
        have hfin : (⟨n - (r + 1), by omega⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp [revMaskedInc, hrn, revDeltaTail, h1, h2, hfin]
      rw [heq]
      have hcoef_m : StronglyMeasurable[𝒢 m] (revMaskedCoef x δ E_data γ r) :=
        (stronglyMeasurable_revMaskedCoef hx_meas hδ_meas hE_m γ r).mono (𝒢.mono hrm.le)
      have hnat_le :
          Filtration.natural (revDeltaTail δ) (stronglyMeasurable_revDeltaTail hδ_meas) m ≤
            𝒢 m := by
        rw [show 𝒢 = revJointFiltration x δ hx_meas hδ_meas from rfl, revJointFiltration,
          Filtration.coeFn_sup, Pi.sup_apply]
        exact le_sup_right
      have hrev_m : StronglyMeasurable[𝒢 m] (revDeltaTail δ (r + 1)) :=
        ((Filtration.stronglyAdapted_natural
          (stronglyMeasurable_revDeltaTail hδ_meas)).stronglyMeasurable_le hrm).mono hnat_le
      exact hcoef_m.mul hrev_m
    · have heq : revMaskedInc x δ E_data γ r = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [revMaskedInc, hrn]
      rw [heq]
      exact stronglyMeasurable_const
  have hZ_int : ∀ m, Integrable (revMaskedSum x δ E_data γ m) P := fun m ↦ by
    have hsum :
        revMaskedSum x δ E_data γ m = ∑ r ∈ Finset.range m, revMaskedInc x δ E_data γ r := by
      ext ω
      simp [revMaskedSum]
    rw [hsum]
    exact integrable_finsetSum' _ fun r _ ↦ hinc_int r
  refine martingale_of_condExp_sub_eq_zero_nat hZ_adp hZ_int fun m ↦ ?_
  have hdiff : revMaskedSum x δ E_data γ (m + 1) - revMaskedSum x δ E_data γ m =
      revMaskedInc x δ E_data γ m := by
    ext ω
    simp [revMaskedSum, Finset.sum_range_succ]
  rw [hdiff]
  by_cases hm : m < n - 1
  · have heq : revMaskedInc x δ E_data γ m =
        fun ω ↦ revMaskedCoef x δ E_data γ m ω * δ ⟨n - 1 - m, by omega⟩ ω := by
      ext ω
      simp [revMaskedInc, hm]
    rw [heq]
    have hδ_int : Integrable (δ ⟨n - 1 - m, by omega⟩) P :=
      integrable_of_ae_abs_le (hδ_meas ⟨n - 1 - m, by omega⟩) (hδ_bound ⟨n - 1 - m, by omega⟩)
    have hinc_int' : Integrable (fun ω ↦ revMaskedCoef x δ E_data γ m ω *
        δ ⟨n - 1 - m, by omega⟩ ω) P := heq ▸ hinc_int m
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_revMaskedCoef hx_meas hδ_meas hE_m γ m) hinc_int' hδ_int
    let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ n - m ≤ (k : ℕ)
    have hj_not : (⟨n - 1 - m, by omega⟩ : Fin n) ∉ S := by
      simp [S]
      omega
    have hind_sup := indep_comap_sup_iSup hx_meas hδ_meas hδ_indep hxδ_indep hj_not
    have hG_le :
        𝒢 m ≤ (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ⊔
          ⨆ k ∈ S, MeasurableSpace.comap (δ k) inferInstance := by
      refine sup_le le_sup_left ?_
      refine le_trans ?_ le_sup_right
      refine iSup₂_le fun r hr ↦ ?_
      cases r with
      | zero =>
        have h0 : revDeltaTail δ 0 = fun _ ↦ (0 : ℝ) := by
          ext ω
          simp [revDeltaTail]
        rw [h0, MeasurableSpace.comap_const]
        exact bot_le
      | succ s =>
        have hr1 : 1 ≤ s + 1 := by omega
        have hrn : s + 1 ≤ n - 1 := by omega
        have hreq : revDeltaTail δ (s + 1) = δ ⟨n - (s + 1), by omega⟩ := by
          ext ω
          simp [revDeltaTail, hr1, hrn]
        rw [hreq]
        have hsS : (⟨n - (s + 1), by omega⟩ : Fin n) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change n - m ≤ n - (s + 1)
          omega
        exact le_biSup (fun k : Fin n ↦ MeasurableSpace.comap (δ k) inferInstance) hsS
    have hind_𝒢 :
        Indep (MeasurableSpace.comap (δ ⟨n - 1 - m, by omega⟩) inferInstance) (𝒢 m) P :=
      indep_of_indep_of_le_right hind_sup hG_le
    have hce_δ : P[δ ⟨n - 1 - m, by omega⟩ | 𝒢 m] =ᵐ[P] 0 :=
      condExp_eq_zero_of_indep (hδ_meas _).comap_le (𝒢.le m) (comap_measurable _)
        hδ_int (hδ_mean _) hind_𝒢
    filter_upwards [hpull, hce_δ] with ω hp hc
    change P[revMaskedCoef x δ E_data γ m * δ ⟨n - 1 - m, by omega⟩ | 𝒢 m] ω = 0
    rw [hp, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]
  · have heq : revMaskedInc x δ E_data γ m = 0 := by
      ext ω
      simp [revMaskedInc, hm]
    rw [heq, condExp_zero]

/-- **Random-data and independent-roundoffs forward-error bound**: if `x` and `δ` are mutually
independent families on a probability space (`x` measurable, `δ` independent mean-zero with
`|δ k| ≤ u < 1` a.s.), and `E_data` is a `σ(x)`-measurable good event on which
`‖partialSumVec (x · ω)‖ ≤ B` with `P.real E_dataᶜ ≤ η`, then for every `δ₀ ∈ (0, 1)`,
$$\mathbb{P}\left[|E_n| > u B \lambda(\delta_0 / 2)(1 + \tilde{\gamma}_n(u, \delta_0 / 2))\right]
\le \delta_0 + \eta.$$ -/
theorem measureReal_abs_forwardError_gt_le_of_indep_data
    {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ : Fin n → Ω → ℝ) {u δ₀ B η : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) (hB : 0 ≤ B)
    (hx_meas : ∀ i, Measurable (x i))
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ u)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P)
    {E_data : Set Ω}
    (hE_m : MeasurableSet[⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance] E_data)
    (hE_bound : ∀ ω ∈ E_data, ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B)
    (hE_prob : P.real E_dataᶜ ≤ η) :
    P.real {ω | u * B * failFactor (δ₀ / 2) * (1 + gammaTilde n u (δ₀ / 2)) <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ + η := by
  have hη : 0 ≤ η := measureReal_nonneg.trans hE_prob
  have hδ2_pos : 0 < δ₀ / 2 := by linarith
  have hδ2_lt1 : δ₀ / 2 < 1 := by linarith
  let γ : ℝ := gammaTilde n u (δ₀ / 2)
  have hγ_nn : 0 ≤ γ := gammaTilde_nonneg n hu0 hu1 (δ₀ / 2)
  by_cases hn : n ≤ 1
  · have hE_zero : ∀ ω, forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n = 0 := fun ω ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · exact forwardError_zero _ _
      · exact forwardError_one _ _
    have hrhs_nn : 0 ≤ u * B * failFactor (δ₀ / 2) * (1 + γ) := by
      have hfac := failFactor_nonneg (δ₀ / 2)
      positivity
    have hempty :
        {ω | u * B * failFactor (δ₀ / 2) * (1 + γ) <
          |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hE_zero ω, abs_zero, Set.mem_empty_iff_false, iff_false,
        not_lt]
      exact hrhs_nn
    rw [hempty, measureReal_empty]
    linarith
  have hn2 : 2 ≤ n := Nat.lt_of_not_ge hn
  let 𝒢 := revJointFiltration x δ hx_meas hδ_meas
  let Z := revMaskedSum x δ E_data γ
  have hZ_zero : ∀ ω, Z 0 ω = 0 := fun _ ↦ by simp [Z, revMaskedSum]
  have hZ_mg : Martingale Z 𝒢 P :=
    martingale_revMaskedSum hγ_nn hB hx_meas hδ_indep hδ_meas hδ_mean hδ_bound hxδ_indep
      hE_m hE_bound
  have hmData_le_G0 :
      (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance) ≤ 𝒢 0 := by
    rw [show 𝒢 = revJointFiltration x δ hx_meas hδ_meas from rfl, revJointFiltration,
      Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    exact le_sup_left
  let c : ℕ → Ω → ℝ := fun m ↦
    E_data.indicator fun ω ↦ u * (1 + γ) * |exactPartialSum (fun i ↦ x i ω) (n - m)|
  let a : ℕ → Ω → ℝ := fun m ω ↦ -c m ω
  let b : ℕ → Ω → ℝ := fun m ω ↦ c m ω
  have hc_sm : ∀ m < n - 1, StronglyMeasurable[𝒢 0] (c m) := fun m _ ↦
    (((stronglyMeasurable_exactPartialSum_rev hx_meas hδ_meas m).norm).const_mul
      (u * (1 + γ))).indicator (hmData_le_G0 E_data hE_m)
  have ha_sm : ∀ m < n - 1, StronglyMeasurable[𝒢 m] (a m) := fun m hm ↦
    ((hc_sm m hm).mono (𝒢.mono (Nat.zero_le m))).neg
  have hb_sm : ∀ m < n - 1, StronglyMeasurable[𝒢 m] (b m) := fun m hm ↦
    (hc_sm m hm).mono (𝒢.mono (Nat.zero_le m))
  have hZ_bound : ∀ m < n - 1, ∀ᵐ ω ∂P, Z (m + 1) ω - Z m ω ∈ Set.Icc (a m ω) (b m ω) := by
    intro m hm
    filter_upwards [hδ_bound ⟨n - 1 - m, by omega⟩] with ω hδm
    have hdiff : Z (m + 1) ω - Z m ω = revMaskedInc x δ E_data γ m ω := by
      simp [Z, revMaskedSum, Finset.sum_range_succ]
    rw [hdiff]
    dsimp only [a, b, c]
    by_cases hω : ω ∈ revMaskSet δ E_data γ m
    · have hωE : ω ∈ E_data := hω.1
      have hm_mem : m ∈ Finset.range (min (m + 1) (n - 1)) := by
        rw [Finset.mem_range]
        exact lt_min (Nat.lt_succ_self m) hm
      have hprod_sub : |revProdTail δ m ω - 1| ≤ γ := Set.mem_iInter₂.mp hω.2 m hm_mem
      have hprod_le : |revProdTail δ m ω| ≤ 1 + γ := by
        calc
          |revProdTail δ m ω| = |(revProdTail δ m ω - 1) + 1| := by ring_nf
          _ ≤ |revProdTail δ m ω - 1| + |1| := abs_add_le _ _
          _ ≤ γ + 1 := by linarith [(abs_one : |(1 : ℝ)| = 1)]
          _ = 1 + γ := add_comm _ _
      have habs_inc :
          |revMaskedInc x δ E_data γ m ω| ≤
            u * (1 + γ) * |exactPartialSum (fun i ↦ x i ω) (n - m)| := by
        simp only [revMaskedInc, revMaskedCoef, hm, ↓reduceDIte, ↓reduceIte,
          Set.indicator_of_mem hω, one_mul, abs_mul]
        calc
          |exactPartialSum (fun i ↦ x i ω) (n - m)| * |revProdTail δ m ω| *
              |δ ⟨n - 1 - m, by omega⟩ ω|
              ≤ |exactPartialSum (fun i ↦ x i ω) (n - m)| * (1 + γ) * u := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) hδm
                  (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith))
          _ = u * (1 + γ) * |exactPartialSum (fun i ↦ x i ω) (n - m)| := by ring
      rw [Set.indicator_of_mem hωE]
      exact abs_le.mp habs_inc
    · have hinc0 : revMaskedInc x δ E_data γ m ω = 0 := by
        simp [revMaskedInc, revMaskedCoef, hm, Set.indicator_of_notMem hω]
      rw [hinc0]
      by_cases hωE : ω ∈ E_data
      · rw [Set.indicator_of_mem hωE]
        have hnn : 0 ≤ u * (1 + γ) * |exactPartialSum (fun i ↦ x i ω) (n - m)| :=
          mul_nonneg (mul_nonneg hu0 (by linarith)) (abs_nonneg _)
        exact ⟨by linarith, hnn⟩
      · simp [Set.indicator_of_notMem hωE]
  have hwidth : ∀ m < n - 1, ∀ᵐ ω ∂P, b m ω - a m ω ≤ 2 * c m ω := fun _ _ ↦
    ae_of_all _ fun _ ↦ by dsimp only [a, b]; ring_nf; exact le_rfl
  let V : ℝ := (u * B * (1 + γ)) ^ 2
  have hV : ∀ᵐ ω ∂P, ∑ m ∈ Finset.range (n - 1), c m ω ^ 2 ≤ V := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hωE : ω ∈ E_data
    · have hsum_s :
          ∑ m ∈ Finset.range (n - 1), exactPartialSum (fun i ↦ x i ω) (n - m) ^ 2 =
            ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 := by
        rw [norm_partialSumVec_sq_eq_sum_Icc]
        refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Icc]
          exact ⟨by omega, by omega⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [Finset.mem_range] at hm₁ hm₂
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      calc
        ∑ m ∈ Finset.range (n - 1), c m ω ^ 2
            = ∑ m ∈ Finset.range (n - 1),
                (u * (1 + γ)) ^ 2 * exactPartialSum (fun i ↦ x i ω) (n - m) ^ 2 := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp only [c]
              rw [Set.indicator_of_mem hωE, mul_pow, sq_abs]
        _ = (u * (1 + γ)) ^ 2 *
              ∑ m ∈ Finset.range (n - 1), exactPartialSum (fun i ↦ x i ω) (n - m) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (u * (1 + γ)) ^ 2 * ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 := by rw [hsum_s]
        _ ≤ (u * (1 + γ)) ^ 2 * B ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (norm_nonneg _) (hE_bound ω hωE) 2
        _ = V := by dsimp only [V]; ring
    · have hsum0 : ∑ m ∈ Finset.range (n - 1), c m ω ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [c, Set.indicator_of_notMem hωE]
      rw [hsum0]
      exact sq_nonneg _
  have hazuma :=
    hZ_mg.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_of_measurable
      (n - 1) hδ2_pos hδ2_lt1 ha_sm hb_sm hc_sm hZ_bound hwidth hV
  have hthresh :
      Real.sqrt (2 * Real.log (2 / (δ₀ / 2))) * Real.sqrt V =
        u * B * failFactor (δ₀ / 2) * (1 + γ) := by
    have hV_sqrt : Real.sqrt V = u * B * (1 + γ) := by
      dsimp only [V]
      exact Real.sqrt_sq (mul_nonneg (mul_nonneg hu0 hB) (by linarith))
    rw [← failFactor_def, hV_sqrt]
    ring
  rw [hthresh] at hazuma
  have hprod_prob :=
    measureReal_max_abs_prod_one_add_sub_one_gt_le δ hu0 hu1 hδ2_pos hδ2_lt1
      hδ_indep hδ_meas hδ_mean hδ_bound
  have hsub :
      {ω | u * B * failFactor (δ₀ / 2) * (1 + γ) <
          |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ⊆
        {ω | ∃ k ≤ n - 1, u * B * failFactor (δ₀ / 2) * (1 + γ) < |Z k ω - Z 0 ω|} ∪
          (E_dataᶜ ∪
            {ω | ∃ k : Fin n,
              γ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|}) := by
    intro ω hω
    by_cases hωE : ω ∈ E_data
    · by_cases hωP : ∀ k : Fin n,
          |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1| ≤ γ
      · left
        refine ⟨n - 1, le_rfl, ?_⟩
        rw [hZ_zero ω, sub_zero]
        have hZ_eq : Z (n - 1) ω = forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n := by
          rw [forwardError_eq_sum, ← Finset.sum_filter]
          dsimp only [Z, revMaskedSum]
          refine Finset.sum_bij (fun r _ ↦ ⟨n - 1 - r, by omega⟩) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_range] at hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change 1 ≤ n - 1 - r
            omega
          · intro r₁ hr₁ r₂ hr₂ heq
            rw [Finset.mem_range] at hr₁ hr₂
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          · intro k hk
            have hk1 : 1 ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
            refine ⟨n - 1 - (k : ℕ), Finset.mem_range.mpr (by omega), ?_⟩
            ext
            dsimp only
            have hklt : (k : ℕ) < n := k.isLt
            omega
          · intro r hr
            rw [Finset.mem_range] at hr
            have hr_mask : ω ∈ revMaskSet δ E_data γ r := by
              refine ⟨hωE, Set.mem_iInter₂.mpr fun s hs ↦ ?_⟩
              have hsr : s < n - 1 := lt_of_lt_of_le (Finset.mem_range.mp hs) (min_le_right _ _)
              have hfilt_s :
                  Finset.univ.filter (fun j : Fin n ↦ n - 1 - s < (j : ℕ)) =
                    Finset.univ.filter (fun j : Fin n ↦ (⟨n - 1 - s, by omega⟩ : Fin n) < j) := by
                ext j
                simp [Fin.lt_def]
              simpa [revProdTail, hsr, hfilt_s] using hωP ⟨n - 1 - s, by omega⟩
            have hfilt_eq :
                Finset.univ.filter (fun j : Fin n ↦ n - 1 - r < (j : ℕ)) =
                  Finset.univ.filter (fun j : Fin n ↦ (⟨n - 1 - r, by omega⟩ : Fin n) < j) := by
              ext j
              simp [Fin.lt_def]
            have hidx_eq : n - r = (⟨n - 1 - r, by omega⟩ : Fin n).1 + 1 := by
              dsimp only
              omega
            simp only [revMaskedInc, revMaskedCoef, hr, ↓reduceDIte, ↓reduceIte,
              Set.indicator_of_mem hr_mask, one_mul, revProdTail, hfilt_eq, hidx_eq]
            ring
        rwa [hZ_eq]
      · right
        right
        push Not at hωP
        exact hωP
    · right
      left
      exact hωE
  have h1 :
      P.real {ω | u * B * failFactor (δ₀ / 2) * (1 + γ) <
          |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤
        P.real ({ω | ∃ k ≤ n - 1, u * B * failFactor (δ₀ / 2) * (1 + γ) < |Z k ω - Z 0 ω|} ∪
          (E_dataᶜ ∪
            {ω | ∃ k : Fin n,
              γ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|})) :=
    measureReal_mono hsub
  have h2 := measureReal_union_le (μ := P)
    {ω | ∃ k ≤ n - 1, u * B * failFactor (δ₀ / 2) * (1 + γ) < |Z k ω - Z 0 ω|}
    (E_dataᶜ ∪ {ω | ∃ k : Fin n,
      γ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|})
  have h3 := measureReal_union_le (μ := P) E_dataᶜ
    {ω | ∃ k : Fin n,
      γ < |∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (1 + δ j ω) - 1|}
  linarith

/-- **Theorem 3.3 (first structural probabilistic bound)**: for deterministic summands
`x : Fin n → ℝ` and mutually independent mean-zero roundoff errors `δ : Fin n → Ω → ℝ`
satisfying `|δ k| ≤ u < 1` almost surely, for every `δ₀ ∈ (0, 1)`,
$$\mathbb{P}\left[|E_n| > u \|\mathbf{s}_n\| \lambda(\delta_0 / 2)
(1 + \tilde{\gamma}_n(u, \delta_0 / 2))\right] \le \delta_0.$$ -/
theorem measureReal_abs_forwardError_gt_le_simple
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → ℝ) (δ : Fin n → Ω → ℝ) {u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ u) :
    P.real {ω | u * ‖partialSumVec x‖ * failFactor (δ₀ / 2) *
        (1 + gammaTilde n u (δ₀ / 2)) <
      |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  have hxδ : IndepFun (fun (_ : Ω) ↦ x) (fun ω j ↦ δ j ω) P :=
    indepFun_const_left x (fun ω j ↦ δ j ω)
  have h := measureReal_abs_forwardError_gt_le_of_indep_data
    (fun i _ ↦ x i) δ (η := 0) hu0 hu1 hδ0 hδ1 (norm_nonneg (partialSumVec x))
    (fun _ ↦ measurable_const) hδ_indep hδ_meas hδ_mean hδ_bound hxδ
    (E_data := Set.univ) MeasurableSet.univ (fun _ _ ↦ le_rfl)
    (by simp [measureReal_def])
  simpa only [add_zero] using h

/-- Dot-notation specialization of `measureReal_abs_forwardError_gt_le_simple` to an
`IsSimpleRoundoff` hypothesis bundle. -/
theorem IsSimpleRoundoff.measureReal_abs_forwardError_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin n → Ω → ℝ} {u : ℝ} (hδ : IsSimpleRoundoff δ u P)
    (x : Fin n → ℝ) {δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) :
    P.real {ω | u * ‖partialSumVec x‖ * failFactor (δ₀ / 2) *
        (1 + gammaTilde n u (δ₀ / 2)) <
      |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ :=
  measureReal_abs_forwardError_gt_le_simple x δ hu0 hu1 hδ0 hδ1
    hδ.iIndepFun hδ.measurable hδ.integral_eq_zero hδ.ae_abs_le

/-- **Section 3.1 stochastic rounding substitution**: under stochastic rounding, where the
relative perturbations are bounded by `2 * u < 1`, the first structural bound holds with
`u ← 2 * u`. -/
theorem measureReal_abs_forwardError_gt_le_simple_stochastic
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → ℝ) (δ : Fin n → Ω → ℝ) {u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : 2 * u < 1) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k, Measurable (δ k))
    (hδ_mean : ∀ k, ∫ ω, δ k ω ∂P = 0) (hδ_bound : ∀ k, ∀ᵐ ω ∂P, |δ k ω| ≤ 2 * u) :
    P.real {ω | (2 * u) * ‖partialSumVec x‖ * failFactor (δ₀ / 2) *
        (1 + gammaTilde n (2 * u) (δ₀ / 2)) <
      |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ :=
  measureReal_abs_forwardError_gt_le_simple x δ (by linarith) hu1 hδ0 hδ1
    hδ_indep hδ_meas hδ_mean hδ_bound

end StructuralBound

end Papers.arxiv_2104_06531
