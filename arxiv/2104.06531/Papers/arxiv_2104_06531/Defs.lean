module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eric Hallman, "A Refined Probabilistic Error Bound for Sums", arXiv:2104.06531 (2021-04-13),
https://arxiv.org/abs/2104.06531. Original paper copyright (c) 2021 Eric Hallman, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Filtration

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.Positivity

/-!
# Notation, Stochastic Rounding, and Probabilistic Roundoff Models

This module formalizes the foundational notation, failure-probability scaling factors, two-point
stochastic rounding distributions, filtration extensions, and probabilistic roundoff and data
models from Section 2 of Eric Hallman, *A Refined Probabilistic Error Bound for Sums*
(`arXiv:2104.06531v1`, dated 2021-04-13).

All declarations live in the `Papers.arxiv_2104_06531` namespace and connect directly to
`FloatingPoint.flSum`, `EuclideanSpace ℝ (Fin _)`, `ProbabilityTheory.bernoulliMeasure`,
`MeasureTheory.Filtration.natural`, and `ProbabilityTheory.iIndepFun` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06531.exactPartialSum`, `Papers.arxiv_2104_06531.recSum`,
  `Papers.arxiv_2104_06531.recSum_eq_flSum`, `Papers.arxiv_2104_06531.recSum_eq_flSum_take`,
  `Papers.arxiv_2104_06531.forwardError`, `Papers.arxiv_2104_06531.forwardError_succ`,
  `Papers.arxiv_2104_06531.partialSumVec`, `Papers.arxiv_2104_06531.norm_partialSumVec_sq`,
  `Papers.arxiv_2104_06531.norm_partialSumVec_sq_eq_sum_Icc`:
  exact partial sums $s_k$, left-to-right recursive computed sums $\hat{s}_k$ bridged to
  `FloatingPoint.flSum`, forward errors $E_k = \hat{s}_k - s_k$, and the Euclidean partial-sum
  vector $\mathbf{s}_n = (s_2, \ldots, s_n)$.
- `Papers.arxiv_2104_06531.failFactor`,
  `Papers.arxiv_2104_06531.failFactor_ten_pow_neg_sixteen_le_nine`,
  `Papers.arxiv_2104_06531.gammaTilde`: the logarithmic failure-probability factor
  $\lambda(\delta) = \sqrt{2 \log(2 / \delta)}$ (including the benchmark bound
  $\lambda(10^{-16}) \le 9$) and the all-orders exponential factor $\tilde{\gamma}_n(u, \delta)$.
- `Papers.arxiv_2104_06531.stochRoundMeasure`,
  `Papers.arxiv_2104_06531.isProbabilityMeasure_stochRoundMeasure`,
  `Papers.arxiv_2104_06531.integral_stochRoundMeasure`,
  `Papers.arxiv_2104_06531.integral_relErr_stochRoundMeasure`,
  `Papers.arxiv_2104_06531.ae_relErr_mem_Icc_stochRoundMeasure`,
  `Papers.arxiv_2104_06531.ae_relErr_mem_Icc_stochRoundMeasure_of_neg`,
  `Papers.arxiv_2104_06531.ae_abs_relErr_le_two_mul_stochRoundMeasure`: unbiased two-point
  stochastic rounding on an enclosing interval $[\mathrm{lo}, \mathrm{hi}]$ and its relative-error
  interval and magnitude bounds.
- `Papers.arxiv_2104_06531.seqExtend`, `Papers.arxiv_2104_06531.seqExtendTail`,
  `Papers.arxiv_2104_06531.refinedFiltration`, `Papers.arxiv_2104_06531.IsSimpleRoundoff`,
  `Papers.arxiv_2104_06531.isSimpleRoundoff_of_zero_head`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff`, `Papers.arxiv_2104_06531.IsIntervalData`,
  `Papers.arxiv_2104_06531.IsRefinedRoundoff`: natural and joint filtrations and the four
  probabilistic models of roundoff errors and random summands, together with implication bridges,
  the $\delta_1 = 0$ convention lift, and concrete `Bool` / `Fin 3 → Bool` non-vacuity witnesses.

## Source correspondence

- `main.tex`, Section 2.1 (Notation, lines 55–67) and Section 3
  (`tilde{\gamma}_n`, lines 173–175): `exactPartialSum`, `recSum`, `recSum_eq_flSum`,
  `forwardError`, `partialSumVec`, `failFactor`, `failFactor_ten_pow_neg_sixteen_le_nine`,
  `gammaTilde`, `isSimpleRoundoff_of_zero_head`.
- `main.tex`, Section 2.2, Equation ``
  (lines 75–81, 95): `stochRoundMeasure`, `isProbabilityMeasure_stochRoundMeasure`,
  `integral_stochRoundMeasure`, `integral_relErr_stochRoundMeasure`,
  `ae_relErr_mem_Icc_stochRoundMeasure`, `ae_relErr_mem_Icc_stochRoundMeasure_of_neg`,
  `ae_abs_relErr_le_two_mul_stochRoundMeasure`.
- `main.tex`, Section 2.2, Models ``,
  ``, ``, and `` (lines 84–112):
  `seqExtend`, `IsSimpleRoundoff`, `IsMeanIndepRoundoff`, `IsIntervalData`, `IsRefinedRoundoff`,
  `IsSimpleRoundoff.isMeanIndepRoundoff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06531

open FloatingPoint MeasureTheory ProbabilityTheory

/-! ### Exact partial sums, recursive summation, forward error, and partial-sum vectors -/

section SummationNotation

/-- Exact partial sum $s_k = \sum_{i < k} x_i$ of the first `k` entries of `x : Fin n → ℝ`. -/
noncomputable def exactPartialSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then x i else 0

/-- Definitional expansion of `Papers.arxiv_2104_06531.exactPartialSum`. -/
theorem exactPartialSum_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    exactPartialSum x k = ∑ i : Fin n, if (i : ℕ) < k then x i else 0 := by rfl

@[simp, grind =]
theorem exactPartialSum_zero {n : ℕ} (x : Fin n → ℝ) : exactPartialSum x 0 = 0 := by
  simp [exactPartialSum_def]

@[grind =]
theorem exactPartialSum_one {n : ℕ} (x : Fin n → ℝ) (h : 0 < n) :
    exactPartialSum x 1 = x ⟨0, h⟩ := by
  rw [exactPartialSum_def]
  rw [Finset.sum_eq_single ⟨0, h⟩]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun hval ↦ hi (Fin.ext hval)
    have hge : ¬ (i : ℕ) < 1 := by omega
    simp [hge]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

@[simp, grind =]
theorem exactPartialSum_succ {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    exactPartialSum x (k + 1) = exactPartialSum x k + x ⟨k, hk⟩ := by
  rw [exactPartialSum_def, exactPartialSum_def]
  have hsplit : ∀ i : Fin n,
      (if (i : ℕ) < k + 1 then x i else 0) =
        (if (i : ℕ) < k then x i else 0) + (if i = ⟨k, hk⟩ then x i else 0) := by
    intro i
    by_cases hik : (i : ℕ) < k
    · have hne : i ≠ ⟨k, hk⟩ := by
        intro heq
        subst heq
        simp at hik
      have hik1 : (i : ℕ) < k + 1 := by omega
      simp [hik, hik1, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp
      · have hval : (i : ℕ) ≠ k := fun hv ↦ heq (Fin.ext hv)
        have hnot1 : ¬ (i : ℕ) < k + 1 := by omega
        simp [hik, hnot1, heq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

@[simp, grind =]
theorem exactPartialSum_of_le {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    exactPartialSum x k = ∑ i : Fin n, x i := by
  rw [exactPartialSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hik : (i : ℕ) < k := lt_of_lt_of_le i.isLt hk
  simp [hik]

/-- Expresses `exactPartialSum x k` for `k ≤ n` as a `Fin k`-indexed sum via `Fin.castLE`. -/
theorem exactPartialSum_eq_sum_fin {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    exactPartialSum x k = ∑ i : Fin k, x (Fin.castLE hk i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hk
    rw [exactPartialSum_succ x hm, ih (Nat.le_of_lt hm), Fin.sum_univ_castSucc]
    rfl

/-- Linearity of `exactPartialSum` with respect to pointwise addition. -/
theorem exactPartialSum_add {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) :
    exactPartialSum (fun i ↦ x i + y i) k = exactPartialSum x k + exactPartialSum y k := by
  rw [exactPartialSum_def, exactPartialSum_def, exactPartialSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Linearity of `exactPartialSum` with respect to pointwise subtraction. -/
theorem exactPartialSum_sub {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) :
    exactPartialSum (fun i ↦ x i - y i) k = exactPartialSum x k - exactPartialSum y k := by
  rw [exactPartialSum_def, exactPartialSum_def, exactPartialSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Exact partial sum of a constant tuple `c` up to `k ≤ n` equals `k * c`. -/
theorem exactPartialSum_const {n : ℕ} (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    exactPartialSum (fun _ : Fin n ↦ c) k = (k : ℝ) * c := by
  rw [exactPartialSum_eq_sum_fin _ hk]
  simp

/-- Computed partial sums $\hat{s}_k$ of recursive left-to-right floating-point summation:
$\hat{s}_0 = 0$, $\hat{s}_1 = x_0$ (for $n > 0$), and
$\hat{s}_{k+1} = (\hat{s}_k + x_k)(1 + \delta_k)$ for $1 \le k < n$. -/
noncomputable def recSum {n : ℕ} (x δ : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => if h : 0 < n then x ⟨0, h⟩ else 0
  | k + 1 =>
      if hk : k < n then (recSum x δ k + x ⟨k, hk⟩) * (1 + δ ⟨k, hk⟩) else recSum x δ k

@[simp, grind =]
theorem recSum_zero {n : ℕ} (x δ : Fin n → ℝ) : recSum x δ 0 = 0 := by rfl

@[simp, grind =]
theorem recSum_one {n : ℕ} (x δ : Fin n → ℝ) (h : 0 < n) :
    recSum x δ 1 = x ⟨0, h⟩ := by
  simp [recSum, h]

@[simp, grind =]
theorem recSum_succ_of_lt {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    recSum x δ (k + 1) = (recSum x δ k + x ⟨k, hk⟩) * (1 + δ ⟨k, hk⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  simp [recSum, Nat.add_comm 1 m, show m + 1 < n by omega]

@[simp, grind =]
theorem recSum_succ_of_le {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    recSum x δ (k + 1) = recSum x δ k := by
  cases k with
  | zero =>
    have hn0 : ¬ 0 < n := by omega
    simp [recSum, hn0]
  | succ m =>
    have hnot : ¬ m + 1 < n := by omega
    simp [recSum, hnot]

/-- Above `n`, `recSum x δ k` stabilizes at `recSum x δ n`. -/
theorem recSum_of_le {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    recSum x δ k = recSum x δ n := by
  induction hk with
  | refl => rfl
  | @step m hnm ih => rw [recSum_succ_of_le x δ hnm, ih]

/-- For `k ≤ n`, `recSum x δ k` coincides with `FloatingPoint.flSum` on the `k`-element prefix. -/
theorem recSum_eq_flSum_take {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    recSum x δ k =
      flSum (fun i : Fin k ↦ x (Fin.castLE hk i)) (fun i : Fin k ↦ δ (Fin.castLE hk i)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      have hpos : 0 < n := hk
      rw [recSum_one x δ hpos, flSum_one]
      rfl
    | succ r =>
      have hr1 : 1 ≤ r + 1 := by omega
      have hrn : r + 1 < n := hk
      rw [recSum_succ_of_lt x δ hr1 hrn, flSum_succ_succ]
      have hinit_x :
          Fin.init (fun i : Fin (r + 2) ↦ x (Fin.castLE hk i)) =
            fun i : Fin (r + 1) ↦ x (Fin.castLE (Nat.le_of_lt hrn) i) := by
        ext i; rfl
      have hinit_δ :
          Fin.init (fun i : Fin (r + 2) ↦ δ (Fin.castLE hk i)) =
            fun i : Fin (r + 1) ↦ δ (Fin.castLE (Nat.le_of_lt hrn) i) := by
        ext i; rfl
      rw [hinit_x, hinit_δ, ← ih (Nat.le_of_lt hrn)]
      rfl

/-- Full-length recursive summation `recSum x δ n` equals `FloatingPoint.flSum x δ`. -/
theorem recSum_eq_flSum {n : ℕ} (x δ : Fin n → ℝ) :
    recSum x δ n = flSum x δ := by
  simpa using recSum_eq_flSum_take x δ le_rfl

/-- Forward rounding error $E_k = \hat{s}_k - s_k$ after `k` steps of recursive summation. -/
noncomputable def forwardError {n : ℕ} (x δ : Fin n → ℝ) (k : ℕ) : ℝ :=
  recSum x δ k - exactPartialSum x k

/-- Definitional expansion of `Papers.arxiv_2104_06531.forwardError`. -/
theorem forwardError_def {n : ℕ} (x δ : Fin n → ℝ) (k : ℕ) :
    forwardError x δ k = recSum x δ k - exactPartialSum x k := by rfl

@[simp, grind =]
theorem forwardError_zero {n : ℕ} (x δ : Fin n → ℝ) : forwardError x δ 0 = 0 := by
  simp [forwardError_def]

@[simp, grind =]
theorem forwardError_one {n : ℕ} (x δ : Fin n → ℝ) : forwardError x δ 1 = 0 := by
  rw [forwardError_def]
  by_cases hn : 0 < n
  · simp [hn]
  · have hn0 : n ≤ 0 := by omega
    have hrec : recSum x δ 1 = 0 := by rw [recSum_succ_of_le x δ hn0, recSum_zero]
    have hex : exactPartialSum x 1 = 0 := by
      rw [exactPartialSum_of_le x (by omega : n ≤ 1)]
      obtain rfl : n = 0 := by omega
      simp
    rw [hrec, hex, sub_self]

/-- Single-step forward error recurrence $E_{k+1} = E_k (1 + \delta_k) + s_{k+1} \delta_k$
for $1 \le k < n$. -/
@[simp, grind =]
theorem forwardError_succ {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    forwardError x δ (k + 1) =
      forwardError x δ k * (1 + δ ⟨k, hk⟩) + exactPartialSum x (k + 1) * δ ⟨k, hk⟩ := by
  rw [forwardError_def, forwardError_def, recSum_succ_of_lt x δ hk1 hk, exactPartialSum_succ x hk]
  ring

/-- Total forward error `forwardError x δ n` expressed via `flSum x δ - ∑ i, x i`. -/
theorem forwardError_eq_flSum_sub_sum {n : ℕ} (x δ : Fin n → ℝ) :
    forwardError x δ n = flSum x δ - ∑ i : Fin n, x i := by
  rw [forwardError_def, recSum_eq_flSum, exactPartialSum_of_le x le_rfl]

/-- Euclidean vector $\mathbf{s}_n = (s_2, \ldots, s_n) \in \mathbb{R}^{n-1}$ of nontrivial exact
partial sums. -/
noncomputable def partialSumVec {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 (fun j : Fin (n - 1) ↦ exactPartialSum x (j.1 + 2))

/-- Definitional expansion of `Papers.arxiv_2104_06531.partialSumVec`. -/
theorem partialSumVec_def {n : ℕ} (x : Fin n → ℝ) :
    partialSumVec x = WithLp.toLp 2 (fun j : Fin (n - 1) ↦ exactPartialSum x (j.1 + 2)) := by rfl

@[simp, grind =]
theorem partialSumVec_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) :
    (partialSumVec x).ofLp j = exactPartialSum x (j.1 + 2) := by rfl

/-- Squared Euclidean norm of `partialSumVec x` indexed over `Fin (n - 1)`. -/
theorem norm_partialSumVec_sq {n : ℕ} (x : Fin n → ℝ) :
    ‖partialSumVec x‖ ^ 2 = ∑ j : Fin (n - 1), exactPartialSum x (j.1 + 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, partialSumVec_apply]

/-- Squared Euclidean norm of `partialSumVec x` as $\sum_{k=2}^n s_k^2$. -/
theorem norm_partialSumVec_sq_eq_sum_Icc {n : ℕ} (x : Fin n → ℝ) :
    ‖partialSumVec x‖ ^ 2 = ∑ k ∈ Finset.Icc 2 n, exactPartialSum x k ^ 2 := by
  rw [norm_partialSumVec_sq]
  refine Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ j.1 + 2) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

end SummationNotation

/-! ### Failure-probability factor and all-orders exponential factor -/

section ScalingFactors

/-- Probabilistic failure-probability factor $\lambda(\delta) = \sqrt{2 \log(2 / \delta)}$. -/
noncomputable def failFactor (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 / δ))

/-- Definitional expansion of `Papers.arxiv_2104_06531.failFactor`. -/
theorem failFactor_def (δ : ℝ) : failFactor δ = Real.sqrt (2 * Real.log (2 / δ)) := by rfl

/-- `failFactor δ` is nonnegative for all `δ : ℝ`. -/
theorem failFactor_nonneg (δ : ℝ) : 0 ≤ failFactor δ :=
  Real.sqrt_nonneg _

/-- `failFactor δ` is strictly positive for `δ ∈ (0, 1)`. -/
theorem failFactor_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) : 0 < failFactor δ := by
  rcases hδ with ⟨h0, h1⟩
  rw [failFactor_def, Real.sqrt_pos]
  have hdiv : 1 < 2 / δ := (one_lt_div h0).mpr (by linarith)
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos hdiv
  linarith

/-- `failFactor` is antitone on `(0, ∞)`. -/
theorem failFactor_antitoneOn : AntitoneOn failFactor (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  rw [failFactor_def, failFactor_def]
  refine Real.sqrt_le_sqrt ?_
  have hpos₂ : 0 < 2 / δ₂ := div_pos zero_lt_two hδ₂
  have hdiv : 2 / δ₂ ≤ 2 / δ₁ := div_le_div_of_nonneg_left (by norm_num) hδ₁ hle
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos₂ hdiv) zero_le_two

/-- For `δ ∈ (0, 2]`, squaring `failFactor δ` recovers `2 * Real.log (2 / δ)`. -/
theorem failFactor_sq_of_mem_Ioc {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 2) :
    failFactor δ ^ 2 = 2 * Real.log (2 / δ) := by
  rcases hδ with ⟨h0, h2⟩
  rw [failFactor_def]
  refine Real.sq_sqrt ?_
  have hdiv : 1 ≤ 2 / δ := (one_le_div h0).mpr h2
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg hdiv
  linarith

/-- For `δ ∈ (0, 1)`, `failFactor δ ^ 2 = 2 * Real.log (2 / δ)`. -/
theorem failFactor_sq {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    failFactor δ ^ 2 = 2 * Real.log (2 / δ) :=
  failFactor_sq_of_mem_Ioc ⟨hδ.1, by linarith [hδ.2]⟩

/-- Azuma–Hoeffding tail inversion identity `2 * exp (-failFactor δ ^ 2 / 2) = δ` for
`δ ∈ (0, 2]`. -/
theorem two_mul_exp_neg_failFactor_sq_div_two {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 2) :
    2 * Real.exp (-failFactor δ ^ 2 / 2) = δ := by
  rw [failFactor_sq_of_mem_Ioc hδ]
  have hsimp : -(2 * Real.log (2 / δ)) / 2 = -Real.log (2 / δ) := by ring
  rw [hsimp, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ.1)]
  have hne : δ ≠ 0 := hδ.1.ne'
  field_simp

/-- Numerical slow-growth benchmark: at failure probability $\delta = 10^{-16}$,
$\lambda(10^{-16}) \le 9$. -/
theorem failFactor_ten_pow_neg_sixteen_le_nine :
    failFactor ((10 : ℝ) ^ (-16 : ℤ)) ≤ 9 := by
  rw [failFactor_def]
  set M : ℝ := 2 * (10 : ℝ) ^ (16 : ℕ)
  have hexp1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp40 : M ≤ Real.exp ((81 : ℝ) / 2) := by
    calc M ≤ (27 / 10 : ℝ) ^ 40 := by norm_num [M]
      _ ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) hexp1 40
      _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp ((81 : ℝ) / 2) := Real.exp_le_exp.mpr (by norm_num)
  have hdiv : (2 : ℝ) / (10 : ℝ) ^ (-16 : ℤ) = M := by norm_num [M]
  rw [hdiv]
  have hM_pos : 0 < M := by positivity
  have hlog : Real.log M ≤ (81 : ℝ) / 2 := (Real.log_le_iff_le_exp hM_pos).mpr hexp40
  have hsq9 : 2 * Real.log M ≤ (9 : ℝ) ^ 2 := by
    calc 2 * Real.log M ≤ 2 * ((81 : ℝ) / 2) := mul_le_mul_of_nonneg_left hlog zero_le_two
      _ = (9 : ℝ) ^ 2 := by norm_num
  calc Real.sqrt (2 * Real.log M)
      ≤ Real.sqrt ((9 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq9
    _ = 9 := Real.sqrt_sq (by norm_num)

/-- All-orders exponential product error factor
$\tilde{\gamma}_n(u, \delta) = \exp((\lambda(\delta)\sqrt{n}\,u + n u^2) / (1 - u)) - 1$. -/
noncomputable def gammaTilde (n : ℕ) (u δ : ℝ) : ℝ :=
  Real.exp ((failFactor δ * Real.sqrt n * u + n * u ^ 2) / (1 - u)) - 1

/-- Definitional expansion of `Papers.arxiv_2104_06531.gammaTilde`. -/
theorem gammaTilde_def (n : ℕ) (u δ : ℝ) :
    gammaTilde n u δ =
      Real.exp ((failFactor δ * Real.sqrt n * u + n * u ^ 2) / (1 - u)) - 1 := by rfl

/-- `gammaTilde n u δ` is nonnegative whenever `0 ≤ u < 1`. -/
theorem gammaTilde_nonneg (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (δ : ℝ) :
    0 ≤ gammaTilde n u δ := by
  rw [gammaTilde_def, sub_nonneg, Real.one_le_exp_iff]
  have hden : 0 < 1 - u := sub_pos.mpr hu1
  have hfac : 0 ≤ failFactor δ := failFactor_nonneg δ
  positivity

@[simp, grind =]
theorem gammaTilde_zero (u δ : ℝ) : gammaTilde 0 u δ = 0 := by
  simp [gammaTilde_def]

@[simp, grind =]
theorem gammaTilde_zero_unitRoundoff (n : ℕ) (δ : ℝ) : gammaTilde n 0 δ = 0 := by
  simp [gammaTilde_def]

end ScalingFactors

/-! ### Two-point stochastic rounding distribution -/

section StochasticRounding

/-- Stochastic rounding measure on `ℝ` for a real value `x` enclosed by grid endpoints
`lo < hi` with `lo ≤ x ≤ hi`: assigns probability `(x - lo) / (hi - lo)` to `hi` and
`1 - (x - lo) / (hi - lo)` to `lo`, defaulting to `Measure.dirac x` outside the strict
enclosure condition. -/
noncomputable def stochRoundMeasure (lo hi x : ℝ) : Measure ℝ := by
  classical
  exact
    if h : lo < hi ∧ lo ≤ x ∧ x ≤ hi then
      ProbabilityTheory.bernoulliMeasure hi lo
        ⟨(x - lo) / (hi - lo),
          div_nonneg (sub_nonneg.mpr h.2.1) (sub_pos.mpr h.1).le,
          (div_le_one (sub_pos.mpr h.1)).mpr (sub_le_sub_right h.2.2 lo)⟩
    else
      Measure.dirac x

/-- Characterization of `stochRoundMeasure lo hi x` as a two-point `bernoulliMeasure` when
`lo < hi` and `x ∈ [lo, hi]`. -/
theorem stochRoundMeasure_eq_bernoulliMeasure {lo hi x : ℝ}
    (hlt : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    stochRoundMeasure lo hi x =
      ProbabilityTheory.bernoulliMeasure hi lo
        ⟨(x - lo) / (hi - lo),
          div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hhi lo)⟩ := by
  classical
  have h : lo < hi ∧ lo ≤ x ∧ x ≤ hi := ⟨hlt, hlo, hhi⟩
  simp [stochRoundMeasure, h]

/-- Outside `lo < hi ∧ lo ≤ x ∧ x ≤ hi`, `stochRoundMeasure` reduces to `Measure.dirac x`. -/
theorem stochRoundMeasure_eq_dirac {lo hi x : ℝ}
    (h : ¬ (lo < hi ∧ lo ≤ x ∧ x ≤ hi)) :
    stochRoundMeasure lo hi x = Measure.dirac x := by
  classical
  simp [stochRoundMeasure, h]

@[simp, grind =]
theorem stochRoundMeasure_self (c x : ℝ) :
    stochRoundMeasure c c x = Measure.dirac x := by
  apply stochRoundMeasure_eq_dirac
  intro h
  exact lt_irrefl c h.1

/-- `stochRoundMeasure lo hi x` is always a probability measure. -/
instance isProbabilityMeasure_stochRoundMeasure (lo hi x : ℝ) :
    IsProbabilityMeasure (stochRoundMeasure lo hi x) := by
  by_cases h : lo < hi ∧ lo ≤ x ∧ x ≤ hi
  · rw [stochRoundMeasure_eq_bernoulliMeasure h.1 h.2.1 h.2.2]
    infer_instance
  · rw [stochRoundMeasure_eq_dirac h]
    infer_instance

/-- Unbiasedness of stochastic rounding:
$\int y\, d(\mathrm{stochRoundMeasure}(lo, hi, x))(y) = x$. -/
@[simp, grind =]
theorem integral_stochRoundMeasure (lo hi x : ℝ) :
    ∫ y, y ∂stochRoundMeasure lo hi x = x := by
  by_cases h : lo < hi ∧ lo ≤ x ∧ x ≤ hi
  · rw [stochRoundMeasure_eq_bernoulliMeasure h.1 h.2.1 h.2.2,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    have hne : hi - lo ≠ 0 := (sub_pos.mpr h.1).ne'
    field_simp
    ring
  · rw [stochRoundMeasure_eq_dirac h, integral_dirac]

/-- Zero-mean relative error of stochastic rounding for any nonzero real input `x ≠ 0`. -/
theorem integral_relErr_stochRoundMeasure {lo hi x : ℝ} (hx : x ≠ 0) :
    ∫ y, (y - x) / x ∂stochRoundMeasure lo hi x = 0 := by
  have hrew : (fun y : ℝ ↦ (y - x) / x) = fun y : ℝ ↦ y / x - 1 := by
    ext y
    rw [sub_div, div_self hx]
  have hint : Integrable (fun y : ℝ ↦ y / x) (stochRoundMeasure lo hi x) := by
    by_cases h : lo < hi ∧ lo ≤ x ∧ x ≤ hi
    · rw [stochRoundMeasure_eq_bernoulliMeasure h.1 h.2.1 h.2.2]
      exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
    · rw [stochRoundMeasure_eq_dirac h]
      exact integrable_dirac (by simp)
  rw [hrew, integral_sub hint (integrable_const 1), integral_div, integral_stochRoundMeasure,
    integral_const, probReal_univ, smul_eq_mul, mul_one, div_self hx, sub_self]

/-- Almost-sure interval containment and `2 * u` width bound for the relative error `(y - x) / x`
of stochastic rounding when `0 < x`, `lo < hi`, `lo ≤ x ≤ hi`, and `hi - lo ≤ 2 * u * |x|`. -/
theorem ae_relErr_mem_Icc_stochRoundMeasure {lo hi x u : ℝ}
    (hx : 0 < x) (hlt : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hwidth : hi - lo ≤ 2 * u * |x|) :
    ∀ᵐ y ∂stochRoundMeasure lo hi x,
      (y - x) / x ∈ Set.Icc ((lo - x) / x) ((hi - x) / x) ∧
        (hi - x) / x - (lo - x) / x ≤ 2 * u := by
  rw [stochRoundMeasure_eq_bernoulliMeasure hlt hlo hhi]
  have hae_pair :
      ∀ᵐ y ∂ProbabilityTheory.bernoulliMeasure hi lo
        ⟨(x - lo) / (hi - lo),
          div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hhi lo)⟩,
        y ∈ Set.Icc lo hi := by
    rw [ae_iff]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
      measurableSet_Icc.compl (by simp [hlt.le]) (by simp [hlt.le])
  have hspan : (hi - x) / x - (lo - x) / x ≤ 2 * u := by
    have hdiff : (hi - x) / x - (lo - x) / x = (hi - lo) / x := by ring
    rw [hdiff, div_le_iff₀ hx]
    rw [abs_of_pos hx] at hwidth
    exact hwidth
  filter_upwards [hae_pair] with y hy
  refine ⟨⟨?_, ?_⟩, hspan⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hy.1 x) hx.le
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hy.2 x) hx.le

/-- Almost-sure interval containment and `2 * u` width bound for the relative error `(y - x) / x`
of stochastic rounding when `x < 0`, `lo < hi`, `lo ≤ x ≤ hi`, and `hi - lo ≤ 2 * u * |x|`. -/
theorem ae_relErr_mem_Icc_stochRoundMeasure_of_neg {lo hi x u : ℝ}
    (hx : x < 0) (hlt : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hwidth : hi - lo ≤ 2 * u * |x|) :
    ∀ᵐ y ∂stochRoundMeasure lo hi x,
      (y - x) / x ∈ Set.Icc ((hi - x) / x) ((lo - x) / x) ∧
        (lo - x) / x - (hi - x) / x ≤ 2 * u := by
  rw [stochRoundMeasure_eq_bernoulliMeasure hlt hlo hhi]
  have hae_pair :
      ∀ᵐ y ∂ProbabilityTheory.bernoulliMeasure hi lo
        ⟨(x - lo) / (hi - lo),
          div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hhi lo)⟩,
        y ∈ Set.Icc lo hi := by
    rw [ae_iff]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
      measurableSet_Icc.compl (by simp [hlt.le]) (by simp [hlt.le])
  have hneg_pos : 0 < -x := neg_pos.mpr hx
  have hspan : (lo - x) / x - (hi - x) / x ≤ 2 * u := by
    have hdiff : (lo - x) / x - (hi - x) / x = (hi - lo) / (-x) := by
      have hxne : x ≠ 0 := hx.ne
      field_simp
      ring
    rw [hdiff, div_le_iff₀ hneg_pos]
    rw [abs_of_neg hx] at hwidth
    exact hwidth
  filter_upwards [hae_pair] with y hy
  refine ⟨⟨?_, ?_⟩, hspan⟩
  · rw [← neg_div_neg_eq (hi - x) x, ← neg_div_neg_eq (y - x) x]
    exact div_le_div_of_nonneg_right (by linarith [hy.2]) hneg_pos.le
  · rw [← neg_div_neg_eq (y - x) x, ← neg_div_neg_eq (lo - x) x]
    exact div_le_div_of_nonneg_right (by linarith [hy.1]) hneg_pos.le

/-- Almost-sure `2 * u` relative-error bound for stochastic rounding on any nonzero input `x`
enclosed by `lo ≤ x ≤ hi` with `hi - lo ≤ 2 * u * |x|`, covering both strict (`lo < hi`) and
degenerate (`lo = x = hi`) enclosures. -/
theorem ae_abs_relErr_le_two_mul_stochRoundMeasure {lo hi x u : ℝ}
    (hx : x ≠ 0) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hwidth : hi - lo ≤ 2 * u * |x|) :
    ∀ᵐ y ∂stochRoundMeasure lo hi x, |(y - x) / x| ≤ 2 * u := by
  by_cases hlt : lo < hi
  · rw [stochRoundMeasure_eq_bernoulliMeasure hlt hlo hhi]
    have hae_pair :
        ∀ᵐ y ∂ProbabilityTheory.bernoulliMeasure hi lo
          ⟨(x - lo) / (hi - lo),
            div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le,
            (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hhi lo)⟩,
          y ∈ Set.Icc lo hi := by
      rw [ae_iff]
      exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
        measurableSet_Icc.compl (by simp [hlt.le]) (by simp [hlt.le])
    filter_upwards [hae_pair] with y hy
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    have habs : |y - x| ≤ hi - lo := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact le_trans habs hwidth
  · have hnot : ¬ (lo < hi ∧ lo ≤ x ∧ x ≤ hi) := fun h ↦ hlt h.1
    rw [stochRoundMeasure_eq_dirac hnot, ae_dirac_iff]
    · have hnonneg : 0 ≤ 2 * u * |x| := le_trans (sub_nonneg.mpr (le_trans hlo hhi)) hwidth
      have h2u : 0 ≤ 2 * u := nonneg_of_mul_nonneg_left hnonneg (abs_pos.mpr hx)
      simpa using h2u
    · exact measurableSet_le
        (continuous_abs.measurable.comp ((measurable_id.sub_const x).div_const x))
        measurable_const

end StochasticRounding

/-! ### Sequence extensions, filtrations, and probabilistic roundoff/data models -/

section RoundoffModels

/-- Extension of a finite sequence of random variables `X : Fin n → Ω → ℝ` to `ℕ → Ω → ℝ` by
padding with `0` for indices `k ≥ n`. -/
def seqExtend {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if hk : k < n then X ⟨k, hk⟩ ω else 0

/-- Definitional expansion of `Papers.arxiv_2104_06531.seqExtend`. -/
theorem seqExtend_def {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) :
    seqExtend X k ω = if hk : k < n then X ⟨k, hk⟩ ω else 0 := by rfl

@[simp, grind =]
theorem seqExtend_lt {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) {k : ℕ} (hk : k < n) (ω : Ω) :
    seqExtend X k ω = X ⟨k, hk⟩ ω := by
  simp [seqExtend_def, hk]

@[simp, grind =]
theorem seqExtend_ge {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) {k : ℕ} (hk : n ≤ k) (ω : Ω) :
    seqExtend X k ω = 0 := by
  have hnot : ¬ k < n := not_lt.mpr hk
  simp [seqExtend_def, hnot]

/-- Function-level reduction of `seqExtend X k` for `k < n`. -/
theorem seqExtend_eq_of_lt {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) {k : ℕ} (hk : k < n) :
    seqExtend X k = X ⟨k, hk⟩ := by
  ext ω; exact seqExtend_lt X hk ω

/-- Function-level reduction of `seqExtend X k` to `0` for `n ≤ k`. -/
theorem seqExtend_eq_zero_of_le {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) {k : ℕ} (hk : n ≤ k) :
    seqExtend X k = 0 := by
  ext ω; exact seqExtend_ge X hk ω

/-- Each coordinate `seqExtend X k` is measurable whenever all `X i` are measurable. -/
@[simp]
theorem measurable_seqExtend {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} (hX : ∀ i : Fin n, Measurable (X i)) (k : ℕ) :
    Measurable (seqExtend X k) := by
  by_cases hk : k < n
  · rw [seqExtend_eq_of_lt X hk]
    exact hX ⟨k, hk⟩
  · rw [seqExtend_eq_zero_of_le X (not_lt.mp hk)]
    exact measurable_const

/-- Strong measurability of `seqExtend X k` from coordinatewise measurability of `X`. -/
theorem stronglyMeasurable_seqExtend {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} (hX : ∀ i : Fin n, Measurable (X i)) (k : ℕ) :
    StronglyMeasurable (seqExtend X k) :=
  (measurable_seqExtend hX k).stronglyMeasurable

/-- Coordinate `X ⟨j, hjn⟩` is strongly measurable with respect to step `k` of the natural
filtration of `seqExtend X` whenever `j ≤ k`. -/
theorem stronglyMeasurable_natural_seqExtend {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} (hX : ∀ i : Fin n, Measurable (X i))
    {j k : ℕ} (hjk : j ≤ k) (hjn : j < n) :
    StronglyMeasurable[Filtration.natural (seqExtend X) (stronglyMeasurable_seqExtend hX) k]
      (X ⟨j, hjn⟩) := by
  rw [← seqExtend_eq_of_lt X hjn]
  exact (Filtration.stronglyAdapted_natural
    (stronglyMeasurable_seqExtend hX)).stronglyMeasurable_le hjk

/-- Tail extension of `X : Fin n → Ω → ℝ` to `ℕ → Ω → ℝ` retaining indices `1 ≤ k < n`
(corresponding to rounding errors $\delta_2, \ldots, \delta_n$) and setting index `0` and `k ≥ n`
to `0`. -/
def seqExtendTail {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if hk : 1 ≤ k ∧ k < n then X ⟨k, hk.2⟩ ω else 0

/-- Definitional expansion of `Papers.arxiv_2104_06531.seqExtendTail`. -/
theorem seqExtendTail_def {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) :
    seqExtendTail X k ω = if hk : 1 ≤ k ∧ k < n then X ⟨k, hk.2⟩ ω else 0 := by rfl

@[simp, grind =]
theorem seqExtendTail_zero {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) :
    seqExtendTail X 0 ω = 0 := by
  simp [seqExtendTail_def]

@[simp, grind =]
theorem seqExtendTail_of_lt {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (ω : Ω) :
    seqExtendTail X k ω = X ⟨k, hkn⟩ ω := by
  simp [seqExtendTail_def, hk1, hkn]

@[simp, grind =]
theorem seqExtendTail_of_le {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    {k : ℕ} (hk : n ≤ k) (ω : Ω) :
    seqExtendTail X k ω = 0 := by
  have hnot : ¬ k < n := not_lt.mpr hk
  simp [seqExtendTail_def, hnot]

/-- Strong measurability of `seqExtendTail X k` when `X ⟨k, hkn⟩` is measurable for `1 ≤ k < n`. -/
theorem stronglyMeasurable_seqExtendTail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ}
    (hX : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (X ⟨k, hkn⟩)) (k : ℕ) :
    StronglyMeasurable (seqExtendTail X k) := by
  refine Measurable.stronglyMeasurable ?_
  by_cases hk : 1 ≤ k ∧ k < n
  · have heq : seqExtendTail X k = X ⟨k, hk.2⟩ := by
      ext ω; exact seqExtendTail_of_lt X hk.1 hk.2 ω
    rw [heq]
    exact hX k hk.1 hk.2
  · have heq : seqExtendTail X k = 0 := by
      ext ω; simp [seqExtendTail_def, hk]
    rw [heq]
    exact measurable_const

/-- Joint filtration $\mathcal{G}_k = \sigma(x) \sqcup \sigma(\delta_1, \ldots, \delta_k)$
generated by the random input data `x` at time `0` together with the rounding errors
`δ ⟨1, _⟩, ..., δ ⟨k, _⟩` ($\delta_2, \ldots, \delta_{k+1}$ in 1-based indexing). -/
def refinedFiltration {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (x δ : Fin n → Ω → ℝ) (hx : ∀ i : Fin n, Measurable (x i))
    (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩)) :
    Filtration ℕ mΩ :=
  Filtration.const ℕ (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance)
      (iSup_le fun i ↦ (hx i).comap_le) ⊔
    Filtration.natural (seqExtendTail δ) (stronglyMeasurable_seqExtendTail hδ)

/-- Definitional expansion of `Papers.arxiv_2104_06531.refinedFiltration`. -/
theorem refinedFiltration_def {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (x δ : Fin n → Ω → ℝ) (hx : ∀ i : Fin n, Measurable (x i))
    (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩)) :
    refinedFiltration x δ hx hδ =
      Filtration.const ℕ (⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance)
          (iSup_le fun i ↦ (hx i).comap_le) ⊔
        Filtration.natural (seqExtendTail δ) (stronglyMeasurable_seqExtendTail hδ) := by rfl

/-- Every input coordinate `x i` is strongly measurable with respect to `refinedFiltration` at all
steps `k` (including `k = 0`). -/
theorem stronglyMeasurable_data_refinedFiltration {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i : Fin n, Measurable (x i))
    (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩))
    (i : Fin n) (k : ℕ) :
    StronglyMeasurable[refinedFiltration x δ hx hδ k] (x i) := by
  have hm : Measurable[⨆ j : Fin n, MeasurableSpace.comap (x j) inferInstance] (x i) :=
    (Measurable.of_comap_le le_rfl).mono
      (le_iSup (fun j : Fin n ↦ MeasurableSpace.comap (x j) inferInstance) i) le_rfl
  have hle :
      ⨆ j : Fin n, MeasurableSpace.comap (x j) inferInstance ≤
        refinedFiltration x δ hx hδ k := by
    rw [refinedFiltration_def, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    exact le_sup_left
  exact hm.stronglyMeasurable.mono hle

/-- Every rounding error `δ ⟨j, hjn⟩` with `1 ≤ j ≤ k` is strongly measurable with respect to
`refinedFiltration` at step `k`. -/
theorem stronglyMeasurable_roundoff_refinedFiltration {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ : Fin n → Ω → ℝ} (hx : ∀ i : Fin n, Measurable (x i))
    (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩))
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hjn : j < n) :
    StronglyMeasurable[refinedFiltration x δ hx hδ k] (δ ⟨j, hjn⟩) := by
  have heq : δ ⟨j, hjn⟩ = seqExtendTail δ j := by
    ext ω; exact (seqExtendTail_of_lt δ hj1 hjn ω).symm
  rw [heq]
  have hadapt :
      StronglyMeasurable[Filtration.natural (seqExtendTail δ)
        (stronglyMeasurable_seqExtendTail hδ) k] (seqExtendTail δ j) :=
    (Filtration.stronglyAdapted_natural
      (stronglyMeasurable_seqExtendTail hδ)).stronglyMeasurable_le hjk
  have hle :
      Filtration.natural (seqExtendTail δ) (stronglyMeasurable_seqExtendTail hδ) k ≤
        refinedFiltration x δ hx hδ k := by
    rw [refinedFiltration_def, Filtration.coeFn_sup, Pi.sup_apply]
    exact le_sup_right
  exact hadapt.mono hle

/-- **Simple independent roundoff model**: the rounding errors `δ : Fin n → Ω → ℝ` are mutually
independent measurable random variables with expectation zero and almost-sure bound `|δ k| ≤ u`. -/
def IsSimpleRoundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun δ P ∧
    (∀ k : Fin n, Measurable (δ k)) ∧
    (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
    (∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ u)

/-- Definitional expansion of `Papers.arxiv_2104_06531.IsSimpleRoundoff`. -/
theorem isSimpleRoundoff_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) :
    IsSimpleRoundoff δ u P =
      (ProbabilityTheory.iIndepFun δ P ∧
        (∀ k : Fin n, Measurable (δ k)) ∧
        (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
        (∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ u)) := by rfl

@[simp, grind =]
theorem isSimpleRoundoff_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) :
    IsSimpleRoundoff δ u P ↔
      ProbabilityTheory.iIndepFun δ P ∧
        (∀ k : Fin n, Measurable (δ k)) ∧
        (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
        (∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ u) := by rfl

/-- Mutual independence of the rounding perturbations under `IsSimpleRoundoff`. -/
theorem IsSimpleRoundoff.iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} (h : IsSimpleRoundoff δ u P) :
    ProbabilityTheory.iIndepFun δ P := by
  exact h.1

/-- Coordinatewise measurability of `δ k` under `IsSimpleRoundoff`. -/
theorem IsSimpleRoundoff.measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} (h : IsSimpleRoundoff δ u P) (k : Fin n) :
    Measurable (δ k) := by
  exact h.2.1 k

/-- Zero expectation of each coordinate `δ k` under `IsSimpleRoundoff`. -/
theorem IsSimpleRoundoff.integral_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} (h : IsSimpleRoundoff δ u P) (k : Fin n) :
    ∫ ω, δ k ω ∂P = 0 := by
  exact h.2.2.1 k

/-- Almost-sure uniform magnitude bound `|δ k| ≤ u` under `IsSimpleRoundoff`. -/
theorem IsSimpleRoundoff.ae_abs_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} (h : IsSimpleRoundoff δ u P) (k : Fin n) :
    ∀ᵐ ω ∂P, |δ k ω| ≤ u := by
  exact h.2.2.2 k

/-- Under a finite measure, every coordinate of `IsSimpleRoundoff` is Bochner integrable. -/
theorem IsSimpleRoundoff.integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsSimpleRoundoff δ u P) (k : Fin n) :
    Integrable (δ k) P := by
  refine Integrable.of_mem_Icc (-u) u (h.measurable k).aemeasurable ?_
  filter_upwards [h.ae_abs_le k] with ω hω
  exact abs_le.mp hω

/-- Prepending a deterministic zero initial perturbation (`δ 0 = 0`, formalizing the convention
$\delta_1 = 0$) to a simple independent roundoff family on `Fin n` yields `IsSimpleRoundoff` on
`Fin (n + 1)` whenever `0 ≤ u`. -/
theorem isSimpleRoundoff_of_zero_head {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin (n + 1) → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : 0 ≤ u) (h0 : δ 0 = 0)
    (htail : IsSimpleRoundoff (fun k : Fin n ↦ δ k.succ) u P) :
    IsSimpleRoundoff δ u P := by
  rw [isSimpleRoundoff_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.succ ∈ S
    have hT_map : T.map ⟨Fin.succ, Fin.succ_injective n⟩ = S.erase 0 := by
      ext i
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      constructor
      · rintro ⟨k, hkS, rfl⟩
        exact ⟨Fin.succ_ne_zero k, hkS⟩
      · rintro ⟨hi0, hiS⟩
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        exact ⟨k, hiS, rfl⟩
    have htail_eq :
        P (⋂ i ∈ S.erase 0, δ i ⁻¹' sets i) = ∏ i ∈ S.erase 0, P (δ i ⁻¹' sets i) := by
      rw [← hT_map, Finset.prod_map]
      have hinter :
          (⋂ i ∈ T.map ⟨Fin.succ, Fin.succ_injective n⟩, δ i ⁻¹' sets i) =
            ⋂ k ∈ T, δ k.succ ⁻¹' sets k.succ := by
        ext ω
        simp
      rw [hinter]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp htail.iIndepFun) T
        (sets := fun k ↦ sets k.succ) (fun k hk ↦ hsets k.succ (Finset.mem_filter.mp hk).2)
    by_cases h0S : (0 : Fin (n + 1)) ∈ S
    · have hinter_split :
          (⋂ i ∈ S, δ i ⁻¹' sets i) =
            (δ 0 ⁻¹' sets 0) ∩ ⋂ i ∈ S.erase 0, δ i ⁻¹' sets i := by
        conv_lhs => rw [← Finset.insert_erase h0S]
        rw [Finset.set_biInter_insert]
      have hprod_split :
          ∏ i ∈ S, P (δ i ⁻¹' sets i) =
            P (δ 0 ⁻¹' sets 0) * ∏ i ∈ S.erase 0, P (δ i ⁻¹' sets i) := by
        rw [← Finset.mul_prod_erase S (fun i ↦ P (δ i ⁻¹' sets i)) h0S]
      rw [hinter_split, hprod_split]
      by_cases hmem0 : (0 : ℝ) ∈ sets 0
      · have hpre : δ 0 ⁻¹' sets 0 = Set.univ := by
          ext ω
          simp [h0, hmem0]
        rw [hpre, Set.univ_inter, measure_univ, one_mul, htail_eq]
      · have hpre : δ 0 ⁻¹' sets 0 = ∅ := by
          ext ω
          simp [h0, hmem0]
        rw [hpre, Set.empty_inter, measure_empty, zero_mul]
    · rw [← Finset.erase_eq_of_notMem h0S]
      exact htail_eq
  · intro k
    refine Fin.cases ?_ (fun j ↦ htail.measurable j) k
    rw [h0]
    exact measurable_const
  · intro k
    refine Fin.cases ?_ (fun j ↦ htail.integral_eq_zero j) k
    rw [h0]
    simp
  · intro k
    refine Fin.cases ?_ (fun j ↦ htail.ae_abs_le j) k
    rw [h0]
    exact Filter.Eventually.of_forall fun _ ↦ by simpa using hu

/-- **Mean-independent predictable-interval roundoff model**: on the natural filtration
`ℱ := Filtration.natural (seqExtend δ) _`, the rounding errors `δ` are measurable, integrable,
and mean-zero, and for each `1 ≤ k < n` the endpoints `a_k, b_k` are `ℱ (k - 1)`-predictable,
`P[δ_k | ℱ (k - 1)] = 0` a.e., `δ_k ∈ [a_k, b_k]` a.e., and `b_k - a_k ≤ 2 * u` a.e. -/
def IsMeanIndepRoundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ a b : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) : Prop :=
  ∃ hδ : ∀ k : Fin n, Measurable (δ k),
    (let ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend hδ)
    (∀ k : Fin n, Integrable (δ k) P) ∧
    (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
    (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)))

/-- Definitional expansion of `Papers.arxiv_2104_06531.IsMeanIndepRoundoff`. -/
theorem isMeanIndepRoundoff_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ a b : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) :
    IsMeanIndepRoundoff δ a b u P =
      (∃ hδ : ∀ k : Fin n, Measurable (δ k),
        (let ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend hδ)
        (∀ k : Fin n, Integrable (δ k) P) ∧
        (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
          StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
          StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
          P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
          (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
          (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)))) := by rfl

@[simp, grind =]
theorem isMeanIndepRoundoff_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (δ a b : Fin n → Ω → ℝ) (u : ℝ) (P : Measure Ω) :
    IsMeanIndepRoundoff δ a b u P ↔
      ∃ hδ : ∀ k : Fin n, Measurable (δ k),
        (let ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend hδ)
        (∀ k : Fin n, Integrable (δ k) P) ∧
        (∀ k : Fin n, ∫ ω, δ k ω ∂P = 0) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
          StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
          StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
          P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
          (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
          (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))) := by rfl

/-- Coordinatewise measurability of `δ k` under `IsMeanIndepRoundoff`. -/
theorem IsMeanIndepRoundoff.measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω}
    (h : IsMeanIndepRoundoff δ a b u P) (k : Fin n) :
    Measurable (δ k) := by
  exact h.choose k

/-- Coordinatewise Bochner integrability of `δ k` under `IsMeanIndepRoundoff`. -/
theorem IsMeanIndepRoundoff.integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω}
    (h : IsMeanIndepRoundoff δ a b u P) (k : Fin n) :
    Integrable (δ k) P := by
  exact h.choose_spec.1 k

/-- Zero expectation of each coordinate `δ k` under `IsMeanIndepRoundoff`. -/
theorem IsMeanIndepRoundoff.integral_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω}
    (h : IsMeanIndepRoundoff δ a b u P) (k : Fin n) :
    ∫ ω, δ k ω ∂P = 0 := by
  exact h.choose_spec.2.1 k

/-- Stepwise predictability, conditional centering, and interval bounds under
`IsMeanIndepRoundoff` for `1 ≤ k < n`. -/
theorem IsMeanIndepRoundoff.step {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω}
    (h : IsMeanIndepRoundoff δ a b u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable)
    StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u) := by
  exact h.choose_spec.2.2 k hk1 hkn

private lemma ae_nonpos_nonneg_of_condExp_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {X A B : Ω → ℝ} (hX : Integrable X P)
    (hA : StronglyMeasurable[m] A) (hB : StronglyMeasurable[m] B)
    (hcond : P[X | m] =ᵐ[P] 0) (hmem : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (A ω) (B ω)) :
    (∀ᵐ ω ∂P, A ω ≤ 0) ∧ (∀ᵐ ω ∂P, 0 ≤ B ω) := by
  constructor
  · set S : Set Ω := {ω | 0 < A ω}
    have hSm : MeasurableSet[m] S := hA.measurable measurableSet_Ioi
    have hS0 : MeasurableSet S := hm S hSm
    have hintS : ∫ ω in S, X ω ∂P = 0 := by
      rw [← setIntegral_condExp hm hX hSm]
      calc ∫ ω in S, P[X | m] ω ∂P
          = ∫ ω in S, (0 : ℝ) ∂P := setIntegral_congr_ae hS0 (hcond.mono fun _ hω _ ↦ hω)
        _ = 0 := by simp
    have hnonneg : ∀ᵐ ω ∂P.restrict S, 0 ≤ X ω := by
      rw [ae_restrict_iff' hS0]
      filter_upwards [hmem] with ω hω hωS
      exact le_trans (le_of_lt hωS) hω.1
    have hzero : ∀ᵐ ω ∂P.restrict S, X ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hX.integrableOn).mp hintS
    rw [ae_restrict_iff' hS0] at hzero
    filter_upwards [hmem, hzero] with ω hω hω0
    by_contra hlt
    push Not at hlt
    have hX0 : X ω = 0 := hω0 hlt
    linarith [hω.1]
  · set T : Set Ω := {ω | B ω < 0}
    have hTm : MeasurableSet[m] T := hB.measurable measurableSet_Iio
    have hT0 : MeasurableSet T := hm T hTm
    have hintT : ∫ ω in T, -X ω ∂P = 0 := by
      rw [integral_neg, neg_eq_zero, ← setIntegral_condExp hm hX hTm]
      calc ∫ ω in T, P[X | m] ω ∂P
          = ∫ ω in T, (0 : ℝ) ∂P := setIntegral_congr_ae hT0 (hcond.mono fun _ hω _ ↦ hω)
        _ = 0 := by simp
    have hnonneg : ∀ᵐ ω ∂P.restrict T, 0 ≤ -X ω := by
      rw [ae_restrict_iff' hT0]
      filter_upwards [hmem] with ω hω hωT
      linarith [hω.2, show B ω < 0 from hωT]
    have hzero : ∀ᵐ ω ∂P.restrict T, -X ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hX.neg.integrableOn).mp hintT
    rw [ae_restrict_iff' hT0] at hzero
    filter_upwards [hmem, hzero] with ω hω hω0
    by_contra hlt
    push Not at hlt
    have hX0 : -X ω = 0 := hω0 hlt
    linarith [hω.2]

/-- Under `IsMeanIndepRoundoff` on a finite measure space, the predictable endpoints straddle zero
(`a_k ≤ 0 ≤ b_k` a.e.) and hence satisfy `|δ_k| ≤ 2 * u` almost everywhere. -/
theorem IsMeanIndepRoundoff.ae_abs_le_two_mul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsMeanIndepRoundoff δ a b u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (∀ᵐ ω ∂P, a ⟨k, hkn⟩ ω ≤ 0 ∧ 0 ≤ b ⟨k, hkn⟩ ω) ∧
      (∀ᵐ ω ∂P, |δ ⟨k, hkn⟩ ω| ≤ 2 * u) := by
  set ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable)
  obtain ⟨ha, hb, hcond, hmem, hsub⟩ := h.step hk1 hkn
  obtain ⟨ha0, hb0⟩ :=
    ae_nonpos_nonneg_of_condExp_eq_zero (ℱ.le (k - 1)) (h.integrable ⟨k, hkn⟩) ha hb hcond hmem
  refine ⟨?_, ?_⟩
  · filter_upwards [ha0, hb0] with ω h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [ha0, hb0, hmem, hsub] with ω h1 h2 h3 h4
    exact abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- Every `IsSimpleRoundoff δ u P` instance on a probability space satisfies
`IsMeanIndepRoundoff` with constant predictable bounds `a = -u` and `b = u`. -/
theorem IsSimpleRoundoff.isMeanIndepRoundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSimpleRoundoff δ u P) :
    IsMeanIndepRoundoff δ (fun _ _ ↦ -u) (fun _ _ ↦ u) u P := by
  rw [isMeanIndepRoundoff_iff]
  refine ⟨h.measurable, h.integrable, h.integral_eq_zero, fun k hk1 hkn ↦ ?_⟩
  set ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable)
  refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, ?_, ?_, ?_⟩
  · have hind : Indep (MeasurableSpace.comap (δ ⟨k, hkn⟩) inferInstance) (ℱ (k - 1)) P := by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ k - 1
      have hk_notMem : (⟨k, hkn⟩ : Fin n) ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hind_fun : IndepFun (δ ⟨k, hkn⟩) (fun ω (j : S) ↦ δ j.1 ω) P := by
        simpa only [Function.comp_def, id_eq] using
          (h.iIndepFun.indepFun_finset {⟨k, hkn⟩} S
            (Finset.disjoint_singleton_left.mpr hk_notMem) h.measurable).comp
            (measurable_pi_apply ⟨⟨k, hkn⟩, Finset.mem_singleton_self _⟩) measurable_id
      have hle : ℱ (k - 1) ≤ MeasurableSpace.comap (fun ω (j : S) ↦ δ j.1 ω) inferInstance := by
        rw [Filtration.natural_eq_comap]
        let proj : (S → ℝ) → (Set.Iic (k - 1) → ℝ) := fun f j ↦
          f ⟨⟨j.1, by have hj : j.1 ≤ k - 1 := j.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        have hproj : Measurable proj :=
          Measurable.of_eval fun _ ↦ measurable_pi_apply _
        have hcomp :
            (fun ω (j : Set.Iic (k - 1)) ↦ seqExtend δ j.1 ω) =
              proj ∘ (fun ω (i : S) ↦ δ i.1 ω) := by
          ext ω j
          have hj : j.1 ≤ k - 1 := j.2
          exact seqExtend_lt δ (by omega) ω
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hproj.comap_le
      exact indep_of_indep_of_le_right hind_fun hle
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (k - 1)) (h.integrable ⟨k, hkn⟩)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have hs0 : MeasurableSet s := ℱ.le (k - 1) s hs
    have hind_ind : IndepFun (s.indicator (fun _ : Ω ↦ (1 : ℝ))) (δ ⟨k, hkn⟩) P := by
      rw [IndepFun_iff_Indep]
      have hsm_ind : StronglyMeasurable[ℱ (k - 1)] (s.indicator (fun _ : Ω ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator hs
      exact indep_of_indep_of_le_left hind.symm hsm_ind.measurable.comap_le
    have hmul : ∫ ω in s, δ ⟨k, hkn⟩ ω ∂P =
        ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω * δ ⟨k, hkn⟩ ω ∂P := by
      rw [← integral_indicator hs0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [integral_zero, eq_comm, hmul, hind_ind.integral_fun_mul_eq_mul_integral
      (measurable_const.indicator hs0).aestronglyMeasurable
      (h.measurable ⟨k, hkn⟩).aestronglyMeasurable,
      h.integral_eq_zero ⟨k, hkn⟩, mul_zero]
  · filter_upwards [h.ae_abs_le ⟨k, hkn⟩] with ω hω
    exact abs_le.mp hω
  · exact Filter.Eventually.of_forall fun _ ↦ by ring_nf; exact le_rfl

/-- **Probabilistic interval data model**: the summands `x : Fin n → Ω → ℝ` are mutually
independent measurable random variables of common expectation `μ_x` satisfying
`|x i - μ_x| ≤ C_x` almost everywhere. -/
def IsIntervalData {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Ω → ℝ) (μ_x C_x : ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun x P ∧
    (∀ i : Fin n, Measurable (x i)) ∧
    (∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x) ∧
    (∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)

/-- Definitional expansion of `Papers.arxiv_2104_06531.IsIntervalData`. -/
theorem isIntervalData_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Ω → ℝ) (μ_x C_x : ℝ) (P : Measure Ω) :
    IsIntervalData x μ_x C_x P =
      (ProbabilityTheory.iIndepFun x P ∧
        (∀ i : Fin n, Measurable (x i)) ∧
        (∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)) := by rfl

@[simp, grind =]
theorem isIntervalData_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Ω → ℝ) (μ_x C_x : ℝ) (P : Measure Ω) :
    IsIntervalData x μ_x C_x P ↔
      ProbabilityTheory.iIndepFun x P ∧
        (∀ i : Fin n, Measurable (x i)) ∧
        (∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x) := by rfl

/-- Mutual independence of the random summands under `IsIntervalData`. -/
theorem IsIntervalData.iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin n → Ω → ℝ} {μ_x C_x : ℝ} {P : Measure Ω} (h : IsIntervalData x μ_x C_x P) :
    ProbabilityTheory.iIndepFun x P := by
  exact h.1

/-- Coordinatewise measurability of `x i` under `IsIntervalData`. -/
theorem IsIntervalData.measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin n → Ω → ℝ} {μ_x C_x : ℝ} {P : Measure Ω} (h : IsIntervalData x μ_x C_x P)
    (i : Fin n) :
    Measurable (x i) := by
  exact h.2.1 i

/-- Common expectation `μ_x` of each coordinate `x i` under `IsIntervalData`. -/
theorem IsIntervalData.integral_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin n → Ω → ℝ} {μ_x C_x : ℝ} {P : Measure Ω} (h : IsIntervalData x μ_x C_x P)
    (i : Fin n) :
    ∫ ω, x i ω ∂P = μ_x := by
  exact h.2.2.1 i

/-- Almost-sure centered interval bound `|x i - μ_x| ≤ C_x` under `IsIntervalData`. -/
theorem IsIntervalData.ae_abs_sub_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin n → Ω → ℝ} {μ_x C_x : ℝ} {P : Measure Ω} (h : IsIntervalData x μ_x C_x P)
    (i : Fin n) :
    ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x := by
  exact h.2.2.2 i

/-- Under a finite measure, every coordinate of `IsIntervalData` is Bochner integrable. -/
theorem IsIntervalData.integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin n → Ω → ℝ} {μ_x C_x : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsIntervalData x μ_x C_x P) (i : Fin n) :
    Integrable (x i) P := by
  refine Integrable.of_mem_Icc (μ_x - C_x) (μ_x + C_x) (h.measurable i).aemeasurable ?_
  filter_upwards [h.ae_abs_sub_le i] with ω hω
  obtain ⟨h1, h2⟩ := abs_le.mp hω
  exact ⟨by linarith, by linarith⟩

theorem isIntervalData_zero_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Ω → ℝ) (C_x : ℝ) (P : Measure Ω) :
    IsIntervalData x 0 C_x P ↔ IsSimpleRoundoff x C_x P := by
  simp [isIntervalData_iff, isSimpleRoundoff_iff]

/-- **Refined joint data-and-roundoff model for recursive summation**: the data `x` satisfy
`IsIntervalData x μ_x C_x P`, and with respect to the joint filtration
`ℱ := refinedFiltration x δ _ _` of the data `x` and rounding errors `δ ⟨1, _⟩, ..., δ ⟨k - 1, _⟩`,
each rounding error `δ ⟨k, hkn⟩` (`1 ≤ k < n`) is measurable, integrable, mean-zero, conditionally
centered (`P[δ_k | ℱ (k - 1)] = 0` a.e.), and almost surely enclosed in `ℱ (k - 1)`-predictable
bounds `[a_k, b_k]` of width `b_k - a_k ≤ 2 * u`. -/
def IsRefinedRoundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x δ a b : Fin n → Ω → ℝ) (μ_x C_x u : ℝ) (P : Measure Ω) : Prop :=
  ∃ (hdata : IsIntervalData x μ_x C_x P)
    (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩)),
    (let ℱ := refinedFiltration x δ hdata.measurable hδ
    (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Integrable (δ ⟨k, hkn⟩) P) ∧
    (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → ∫ ω, δ ⟨k, hkn⟩ ω ∂P = 0) ∧
    (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)))

/-- Definitional expansion of `Papers.arxiv_2104_06531.IsRefinedRoundoff`. -/
theorem isRefinedRoundoff_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x δ a b : Fin n → Ω → ℝ) (μ_x C_x u : ℝ) (P : Measure Ω) :
    IsRefinedRoundoff x δ a b μ_x C_x u P =
      (∃ (hdata : IsIntervalData x μ_x C_x P)
        (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩)),
        (let ℱ := refinedFiltration x δ hdata.measurable hδ
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Integrable (δ ⟨k, hkn⟩) P) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → ∫ ω, δ ⟨k, hkn⟩ ω ∂P = 0) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
          StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
          StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
          P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
          (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
          (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)))) := by rfl

@[simp, grind =]
theorem isRefinedRoundoff_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x δ a b : Fin n → Ω → ℝ) (μ_x C_x u : ℝ) (P : Measure Ω) :
    IsRefinedRoundoff x δ a b μ_x C_x u P ↔
      ∃ (hdata : IsIntervalData x μ_x C_x P)
        (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩)),
        (let ℱ := refinedFiltration x δ hdata.measurable hδ
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Integrable (δ ⟨k, hkn⟩) P) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → ∫ ω, δ ⟨k, hkn⟩ ω ∂P = 0) ∧
        (∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
          StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
          StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
          P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
          (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
          (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))) := by rfl

/-- Underlying interval-data hypothesis extracted from `IsRefinedRoundoff`. -/
theorem IsRefinedRoundoff.isIntervalData {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) :
    IsIntervalData x μ_x C_x P := by
  exact h.choose

/-- Measurability of `δ ⟨k, hkn⟩` for `1 ≤ k < n` under `IsRefinedRoundoff`. -/
theorem IsRefinedRoundoff.measurable_roundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Measurable (δ ⟨k, hkn⟩) := by
  exact h.choose_spec.choose k hk1 hkn

/-- Bochner integrability of `δ ⟨k, hkn⟩` for `1 ≤ k < n` under `IsRefinedRoundoff`. -/
theorem IsRefinedRoundoff.integrable_roundoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Integrable (δ ⟨k, hkn⟩) P := by
  exact h.choose_spec.choose_spec.1 k hk1 hkn

/-- Zero expectation of `δ ⟨k, hkn⟩` for `1 ≤ k < n` under `IsRefinedRoundoff`. -/
theorem IsRefinedRoundoff.integral_roundoff_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∫ ω, δ ⟨k, hkn⟩ ω ∂P = 0 := by
  exact h.choose_spec.choose_spec.2.1 k hk1 hkn

/-- Stepwise joint predictability, conditional centering, and interval bounds under
`IsRefinedRoundoff` for `1 ≤ k < n`. -/
theorem IsRefinedRoundoff.step {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let ℱ := refinedFiltration x δ h.isIntervalData.measurable h.measurable_roundoff
    StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u) := by
  exact h.choose_spec.choose_spec.2.2 k hk1 hkn

/-- Under `IsRefinedRoundoff` on a finite measure space, the predictable endpoints straddle zero
(`a_k ≤ 0 ≤ b_k` a.e.) and hence satisfy `|δ_k| ≤ 2 * u` almost everywhere for `1 ≤ k < n`. -/
theorem IsRefinedRoundoff.ae_abs_le_two_mul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (∀ᵐ ω ∂P, a ⟨k, hkn⟩ ω ≤ 0 ∧ 0 ≤ b ⟨k, hkn⟩ ω) ∧
      (∀ᵐ ω ∂P, |δ ⟨k, hkn⟩ ω| ≤ 2 * u) := by
  set ℱ := refinedFiltration x δ h.isIntervalData.measurable h.measurable_roundoff
  obtain ⟨ha, hb, hcond, hmem, hsub⟩ := h.step hk1 hkn
  obtain ⟨ha0, hb0⟩ :=
    ae_nonpos_nonneg_of_condExp_eq_zero (ℱ.le (k - 1))
      (h.integrable_roundoff hk1 hkn) ha hb hcond hmem
  refine ⟨?_, ?_⟩
  · filter_upwards [ha0, hb0] with ω h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [ha0, hb0, hmem, hsub] with ω h1 h2 h3 h4
    exact abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩

end RoundoffModels

/-! ### Non-vacuity and benchmark witnesses -/

section BenchmarkWitnesses

/-- Nontrivial interior witness for `stochRoundMeasure`: rounding `x = 5 / 4` across the binade
neighbors `[1, 3 / 2]` with unit roundoff `u = 1 / 4` produces a genuine non-Dirac probability
measure with mean `5 / 4`, zero-mean relative error, and relative error bounded in `[-1 / 5, 1 / 5]`
of width `2 / 5 ≤ 2 * u`. -/
theorem exists_nontrivial_stochRoundMeasure :
    ∃ lo hi x u : ℝ,
      0 < u ∧ 0 < x ∧ lo < x ∧ x < hi ∧ hi - lo ≤ 2 * u * |x| ∧
        stochRoundMeasure lo hi x ≠ Measure.dirac x ∧
        ∫ y, y ∂stochRoundMeasure lo hi x = x ∧
        ∫ y, (y - x) / x ∂stochRoundMeasure lo hi x = 0 ∧
        (∀ᵐ y ∂stochRoundMeasure lo hi x,
          (y - x) / x ∈ Set.Icc ((lo - x) / x) ((hi - x) / x) ∧
            (hi - x) / x - (lo - x) / x ≤ 2 * u) := by
  refine ⟨1, 3 / 2, 5 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    integral_stochRoundMeasure _ _ _, integral_relErr_stochRoundMeasure (by norm_num),
    ae_relErr_mem_Icc_stochRoundMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    norm_num
  · intro heq
    have hval := congrArg (fun μ : Measure ℝ ↦ μ.real ({(5 / 4 : ℝ)} : Set ℝ)) heq
    rw [stochRoundMeasure_eq_bernoulliMeasure (by norm_num) (by norm_num) (by norm_num),
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_notMem _
        (measurableSet_singleton (5 / 4 : ℝ)) (by norm_num) (by norm_num)] at hval
    have hdirac : (Measure.dirac (5 / 4 : ℝ)).real ({(5 / 4 : ℝ)} : Set ℝ) = 1 := by
      simp [measureReal_def]
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    norm_num

/-- Concrete `Fin 3 → Bool` benchmark witness instantiating `IsSimpleRoundoff` (and hence
`IsMeanIndepRoundoff`) with symmetric `±1/8` perturbations under the 3-fold fair Bernoulli product
measure, exhibiting distinct nonzero forward errors across sample paths. -/
theorem exists_fin3_bool_isSimpleRoundoff :
    ∃ (P : Measure (Fin 3 → Bool)) (δ : Fin 3 → (Fin 3 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
        IsSimpleRoundoff δ (1 / 8) P ∧
        IsMeanIndepRoundoff δ (fun _ _ ↦ -(1 / 8)) (fun _ _ ↦ 1 / 8) (1 / 8) P ∧
        ∃ ω₁ ω₂ : Fin 3 → Bool,
          forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k ω₁) 3 ≠
            forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k ω₂) 3 := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μBit : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let P : Measure (Fin 3 → Bool) := Measure.pi (fun _ : Fin 3 ↦ μBit)
  let step : Bool → ℝ := fun b ↦ if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ)
  let δ : Fin 3 → (Fin 3 → Bool) → ℝ := fun k ω ↦ step (ω k)
  have hprob : IsProbabilityMeasure P := inferInstance
  have hIndep_eval : ProbabilityTheory.iIndepFun (fun (k : Fin 3) (ω : Fin 3 → Bool) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hIndep : ProbabilityTheory.iIndepFun δ P :=
    hIndep_eval.comp (fun _ ↦ step) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ k : Fin 3, Measurable (δ k) :=
    fun k ↦ (Measurable.of_discrete (f := step)).comp (measurable_pi_apply k)
  have hint_zero : ∀ k : Fin 3, ∫ ω, δ k ω ∂P = 0 := by
    intro k
    have hmp : MeasurePreserving (fun ω : Fin 3 → Bool ↦ ω k) P μBit :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μBit) k
    change ∫ ω, step (ω k) ∂P = 0
    rw [← integral_map (measurable_pi_apply k).aemeasurable
        (Measurable.of_discrete (f := step)).aestronglyMeasurable,
      hmp.map_eq, ProbabilityTheory.integral_bernoulliMeasure]
    simp [step, pHalf]
    ring
  have hbdd : ∀ k : Fin 3, ∀ᵐ ω ∂P, |δ k ω| ≤ 1 / 8 := by
    intro k
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    change |step (ω k)| ≤ 1 / 8
    cases ω k <;> norm_num [step]
  have hsimple : IsSimpleRoundoff δ (1 / 8) P := ⟨hIndep, hmeas, hint_zero, hbdd⟩
  refine ⟨P, δ, hprob, hsimple, hsimple.isMeanIndepRoundoff, fun _ ↦ true, fun _ ↦ false, ?_⟩
  have htrue :
      forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k (fun _ ↦ true)) 3 = 21 / 32 := by
    rw [forwardError_succ _ _ (by norm_num) (by norm_num),
      forwardError_succ _ _ (by norm_num) (by norm_num),
      forwardError_one, exactPartialSum_const _ (by norm_num),
      exactPartialSum_const _ (by norm_num)]
    norm_num [δ, step]
  have hfalse :
      forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k (fun _ ↦ false)) 3 = -(19 / 32) := by
    rw [forwardError_succ _ _ (by norm_num) (by norm_num),
      forwardError_succ _ _ (by norm_num) (by norm_num),
      forwardError_one, exactPartialSum_const _ (by norm_num),
      exactPartialSum_const _ (by norm_num)]
    norm_num [δ, step]
  rw [htrue, hfalse]
  norm_num

end BenchmarkWitnesses

end Papers.arxiv_2104_06531
