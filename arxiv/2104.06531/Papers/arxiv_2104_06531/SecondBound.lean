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
import Mathlib.Tactic.Positivity

/-!
# Second Structural Probabilistic Bound for Recursive Summation

This module formalizes Section 4 of Eric Hallman, *A Refined Probabilistic Error Bound for Sums*
(`arXiv:2104.06531v1`, dated 2021-04-13), deriving the all-orders structural forward-error bound
for recursive summation under mean-independent, predictably bounded rounding errors.

All declarations live in the `Papers.arxiv_2104_06531` namespace and connect directly to
`Papers.arxiv_2104_06531.exactPartialSum`, `Papers.arxiv_2104_06531.forwardError`,
`Papers.arxiv_2104_06531.partialSumVec`, `Papers.arxiv_2104_06531.failFactor`,
`Papers.arxiv_2104_06531.IsMeanIndepRoundoff`, `Papers.arxiv_2104_06531.IsRefinedRoundoff`,
and `MeasureTheory.Martingale` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06531.orderErrorTerm`,
  `Papers.arxiv_2104_06531.orderErrorTerm_eq_zero_of_le`,
  `Papers.arxiv_2104_06531.orderErrorTerm_one_eq_sum`,
  `Papers.arxiv_2104_06531.orderErrorTerm_succ_eq_sum`,
  `Papers.arxiv_2104_06531.forwardError_eq_sum_orderErrorTerm`: order-$j$ error terms
  $S_k^{(j)}$, their vanishing for $k \le j$, the hockey-stick summation identities, and the
  finite decomposition $E_k = \sum_{j=1}^{n-1} S_k^{(j)}$.
- `Papers.arxiv_2104_06531.martingale_orderErrorTerm`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.martingale_orderErrorTerm`,
  `Papers.arxiv_2104_06531.IsRefinedRoundoff.martingale_orderErrorTerm`: martingale property of
  $k \mapsto S_{k+1}^{(j)}$ with respect to filtrations supporting mean-independent, predictably
  bounded rounding errors (including `IsMeanIndepRoundoff` and `IsRefinedRoundoff`).
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound`:
  general $\mathcal{F}_0$-measurable random-data structural bound allowing a high-probability
  partial-sum norm event $E_{\mathrm{data}}$ with failure probability at most $\eta$.
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural_geom`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le_geom`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le`:
  deterministic-data all-orders structural bounds, both in unguarded geometric-sum form and in the
  closed-form quotient $(1 - \kappa^{n-1}) / (1 - \kappa)$ for $\kappa \ne 1$.
- `Papers.arxiv_2104_06531.exists_fin3_bool_secondBound_witness`: concrete non-vacuity witness on
  `Fin 3 → Bool` instantiating `IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le`.

## Source correspondence

- `main.tex`, Section 4, Equation ``
  and hockey-stick identities (lines 206–226): `Papers.arxiv_2104_06531.orderErrorTerm`,
  `Papers.arxiv_2104_06531.orderErrorTerm_eq_zero_of_le`,
  `Papers.arxiv_2104_06531.orderErrorTerm_one_eq_sum`,
  `Papers.arxiv_2104_06531.orderErrorTerm_succ_eq_sum`,
  `Papers.arxiv_2104_06531.forwardError_eq_sum_orderErrorTerm`.
- `main.tex`, Section 4, martingale property (line 227):
  `Papers.arxiv_2104_06531.martingale_orderErrorTerm`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.martingale_orderErrorTerm`,
  `Papers.arxiv_2104_06531.IsRefinedRoundoff.martingale_orderErrorTerm`.
- `main.tex`, Section 4, Theorem ``
  (lines 229–256):
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural_geom`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainStructural`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le_geom`,
  `Papers.arxiv_2104_06531.IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le`
  (providing both the unguarded geometric-sum form valid for all $\kappa \ge 0$ and the
  closed-form quotient $(1 - \kappa^{n-1})/(1 - \kappa)$ guarded by $n \ge 2$ and
  $\kappa \ne 1$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06531

open MeasureTheory ProbabilityTheory

/-! ### Order-$j$ error terms and hockey-stick identities -/

section OrderErrorTerms

/-- Order-`j` polynomial component $S_k^{(j)}$ of the recursive-summation forward error
$E_k = \hat{s}_k - s_k$ after `k` steps of recursive summation. -/
noncomputable def orderErrorTerm {n : ℕ} (x δ : Fin n → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 0
  | 1, k + 1 =>
      if hk : k < n then orderErrorTerm x δ 1 k + δ ⟨k, hk⟩ * exactPartialSum x (k + 1)
      else orderErrorTerm x δ 1 k
  | j + 2, k + 1 =>
      if hk : k < n then
        orderErrorTerm x δ (j + 2) k + δ ⟨k, hk⟩ * orderErrorTerm x δ (j + 1) k
      else orderErrorTerm x δ (j + 2) k

@[simp, grind =]
theorem orderErrorTerm_zero_order {n : ℕ} (x δ : Fin n → ℝ) (k : ℕ) :
    orderErrorTerm x δ 0 k = 0 := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem orderErrorTerm_zero_step {n : ℕ} (x δ : Fin n → ℝ) (j : ℕ) :
    orderErrorTerm x δ j 0 = 0 := by
  cases j <;> rfl

@[simp, grind =]
theorem orderErrorTerm_one_step {n : ℕ} (x δ : Fin n → ℝ) (j : ℕ) :
    orderErrorTerm x δ j 1 = 0 := by
  cases j <;> rfl

@[simp, grind =]
theorem orderErrorTerm_succ_one {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    orderErrorTerm x δ 1 (k + 1) =
      orderErrorTerm x δ 1 k + δ ⟨k, hk⟩ * exactPartialSum x (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  simp [orderErrorTerm, Nat.add_comm 1 m, show m + 1 < n by omega]

@[simp, grind =]
theorem orderErrorTerm_succ_succ {n : ℕ} (x δ : Fin n → ℝ) (j : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < n) :
    orderErrorTerm x δ (j + 2) (k + 1) =
      orderErrorTerm x δ (j + 2) k + δ ⟨k, hk⟩ * orderErrorTerm x δ (j + 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  simp [orderErrorTerm, Nat.add_comm 1 m, show m + 1 < n by omega]

@[simp, grind =]
theorem orderErrorTerm_succ_of_le {n : ℕ} (x δ : Fin n → ℝ) (j : ℕ) {k : ℕ} (hk : n ≤ k) :
    orderErrorTerm x δ j (k + 1) = orderErrorTerm x δ j k := by
  cases j with
  | zero => simp
  | succ r =>
    cases k with
    | zero => simp
    | succ m =>
      have hnot : ¬ m + 1 < n := by omega
      cases r with
      | zero => simp [orderErrorTerm, hnot]
      | succ s => simp [orderErrorTerm, hnot]

/-- Above `n`, `orderErrorTerm x δ j k` stabilizes at `orderErrorTerm x δ j n`. -/
theorem orderErrorTerm_of_le {n : ℕ} (x δ : Fin n → ℝ) (j : ℕ) {k : ℕ} (hk : n ≤ k) :
    orderErrorTerm x δ j k = orderErrorTerm x δ j n := by
  induction hk with
  | refl => rfl
  | @step m hnm ih => rw [orderErrorTerm_succ_of_le x δ j hnm, ih]

/-- Step recurrence for `orderErrorTerm x δ (j + 1) (k + 1)` when `1 ≤ j` and `1 ≤ k < n`. -/
theorem orderErrorTerm_succ_of_one_le {n : ℕ} (x δ : Fin n → ℝ) {j k : ℕ}
    (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hk : k < n) :
    orderErrorTerm x δ (j + 1) (k + 1) =
      orderErrorTerm x δ (j + 1) k + δ ⟨k, hk⟩ * orderErrorTerm x δ j k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 r]
  exact orderErrorTerm_succ_succ x δ r hk1 hk

/-- Vanishing of higher-order error terms: `orderErrorTerm x δ j k = 0` whenever `k ≤ j`. -/
theorem orderErrorTerm_eq_zero_of_le {n : ℕ} (x δ : Fin n → ℝ) {j k : ℕ} (hkj : k ≤ j) :
    orderErrorTerm x δ j k = 0 := by
  induction k generalizing j with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hj2 : 2 ≤ j := by omega
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj2
      rw [Nat.add_comm 2 s]
      by_cases hn : r + 1 < n
      · rw [orderErrorTerm_succ_succ x δ s (by omega) hn,
          ih (j := s + 2) (by omega), ih (j := s + 1) (by omega), mul_zero, add_zero]
      · rw [orderErrorTerm_succ_of_le x δ (s + 2) (by omega), ih (j := s + 2) (by omega)]

/-- First-order hockey-stick identity: $S_k^{(1)} = \sum_{1 \le i < k} \delta_i s_{i+1}$. -/
theorem orderErrorTerm_one_eq_sum {n : ℕ} (x δ : Fin n → ℝ) (k : ℕ) :
    orderErrorTerm x δ 1 k =
      ∑ i ∈ Finset.Ico 1 k, if hi : i < n then δ ⟨i, hi⟩ * exactPartialSum x (i + 1) else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ← ih]
      by_cases hn : r + 1 < n
      · rw [orderErrorTerm_succ_one x δ (by omega) hn]
        split_ifs
        rfl
      · rw [orderErrorTerm_succ_of_le x δ 1 (by omega)]
        split_ifs
        simp

/-- Higher-order hockey-stick identity: for $1 \le j$,
$S_k^{(j+1)} = \sum_{1 \le i < k} \delta_i S_i^{(j)}$. -/
theorem orderErrorTerm_succ_eq_sum {n : ℕ} (x δ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    orderErrorTerm x δ (j + 1) k =
      ∑ i ∈ Finset.Ico 1 k, if hi : i < n then δ ⟨i, hi⟩ * orderErrorTerm x δ j i else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ← ih]
      by_cases hn : r + 1 < n
      · rw [orderErrorTerm_succ_of_one_le x δ hj (by omega) hn]
        split_ifs
        rfl
      · rw [orderErrorTerm_succ_of_le x δ (j + 1) (by omega)]
        split_ifs
        simp

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ r ∈ Finset.range N, f (r + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Nat.sub_add_cancel hj.1]

/-- Finite polynomial-order decomposition of the forward error: for all `k ≤ n`,
$E_k = \sum_{j=1}^{n-1} S_k^{(j)}$. -/
theorem forwardError_eq_sum_orderErrorTerm {n : ℕ} (x δ : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    forwardError x δ k = ∑ j ∈ Finset.Icc 1 (n - 1), orderErrorTerm x δ j k := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hrn : r + 1 < n := hk
      have hn2 : 2 ≤ n := by omega
      have hsucc : n - 1 = (n - 2) + 1 := by omega
      have htop :
          ∑ s ∈ Finset.range (n - 2), orderErrorTerm x δ (s + 1) (r + 1) =
            ∑ s ∈ Finset.range (n - 1), orderErrorTerm x δ (s + 1) (r + 1) := by
        rw [hsucc, Finset.sum_range_succ,
          orderErrorTerm_eq_zero_of_le x δ (j := (n - 2) + 1) (k := r + 1) (by omega), add_zero]
      have hlhs :
          ∑ s ∈ Finset.range (n - 1), orderErrorTerm x δ (s + 1) (r + 1 + 1) =
            ∑ s ∈ Finset.range (n - 1), orderErrorTerm x δ (s + 1) (r + 1) +
              δ ⟨r + 1, hrn⟩ * exactPartialSum x (r + 1 + 1) +
              δ ⟨r + 1, hrn⟩ * ∑ s ∈ Finset.range (n - 2), orderErrorTerm x δ (s + 1) (r + 1) := by
        rw [hsucc, Finset.sum_range_succ', Finset.sum_range_succ']
        have hbody :
            ∑ s ∈ Finset.range (n - 2), orderErrorTerm x δ (s + 1 + 1) (r + 1 + 1) =
              ∑ s ∈ Finset.range (n - 2), orderErrorTerm x δ (s + 1 + 1) (r + 1) +
                δ ⟨r + 1, hrn⟩ *
                  ∑ s ∈ Finset.range (n - 2), orderErrorTerm x δ (s + 1) (r + 1) := by
          have hterm : ∀ s ∈ Finset.range (n - 2),
              orderErrorTerm x δ (s + 1 + 1) (r + 1 + 1) =
                orderErrorTerm x δ (s + 1 + 1) (r + 1) +
                  δ ⟨r + 1, hrn⟩ * orderErrorTerm x δ (s + 1) (r + 1) :=
            fun s _ ↦ orderErrorTerm_succ_succ x δ s (by omega) hrn
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hbody, Nat.zero_add, orderErrorTerm_succ_one x δ (by omega) hrn]
        ring
      rw [forwardError_succ x δ (by omega) hrn, ih (Nat.le_of_lt hrn),
        sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, hlhs, htop]
      ring

end OrderErrorTerms

/-! ### Martingale property of order-$j$ error terms -/

section MartingaleOrderErrorTerms

private lemma ae_abs_le_two_mul_of_roundoff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {δ a b : Fin n → Ω → ℝ} {u : ℝ}
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∀ᵐ ω ∂P, |δ ⟨k, hkn⟩ ω| ≤ 2 * u := by
  obtain ⟨_, hδ_int, ha, hb, hcond, hmem, hwidth⟩ := hround k hk1 hkn
  exact (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le (k - 1)) ha hb hδ_int hmem
    hwidth hcond).2.2

private lemma stronglyMeasurable_exactPartialSum {n : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} {x : Fin n → Ω → ℝ}
    (hx_sm : ∀ i : Fin n, StronglyMeasurable[m] (x i)) (k : ℕ) :
    StronglyMeasurable[m] (fun ω ↦ exactPartialSum (fun i ↦ x i ω) k) := by
  have hfn : (fun ω ↦ exactPartialSum (fun i ↦ x i ω) k) =
      ∑ i : Fin n, fun ω ↦ if (i : ℕ) < k then x i ω else 0 := by
    ext ω
    rw [exactPartialSum_def, Finset.sum_apply]
  rw [hfn]
  refine Finset.stronglyMeasurable_sum _ fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k
  · simp only [hik, ite_true]
    exact hx_sm i
  · simp only [hik, ite_false]
    exact stronglyMeasurable_zero

private lemma integrable_exactPartialSum {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : Fin n → Ω → ℝ}
    (hx_int : ∀ i : Fin n, Integrable (x i) P) (k : ℕ) :
    Integrable (fun ω ↦ exactPartialSum (fun i ↦ x i ω) k) P := by
  have hfn : (fun ω ↦ exactPartialSum (fun i ↦ x i ω) k) =
      ∑ i : Fin n, fun ω ↦ if (i : ℕ) < k then x i ω else 0 := by
    ext ω
    rw [exactPartialSum_def, Finset.sum_apply]
  rw [hfn]
  refine integrable_finsetSum' _ fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k
  · simp only [hik, ite_true]
    exact hx_int i
  · simp only [hik, ite_false]
    exact integrable_zero _ _ _

private lemma stronglyAdapted_orderErrorTerm_one {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {x δ : Fin n → Ω → ℝ}
    (hx_sm : ∀ i : Fin n, StronglyMeasurable[ℱ 0] (x i))
    (hδ_sm : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩)) :
    StronglyAdapted ℱ (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)) := by
  intro k
  induction k with
  | zero =>
    change StronglyMeasurable[ℱ 0] (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 1)
    simp only [orderErrorTerm_one_step]
    exact stronglyMeasurable_zero
  | succ m ih =>
    change StronglyMeasurable[ℱ (m + 1)]
      (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 2))
    by_cases hmn : m + 1 < n
    · have hfn : (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 2)) =
          (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 1) +
            δ ⟨m + 1, hmn⟩ ω * exactPartialSum (fun i ↦ x i ω) (m + 2)) := by
        ext ω
        exact orderErrorTerm_succ_one _ _ (by omega) hmn
      rw [hfn]
      exact (ih.mono (ℱ.mono (Nat.le_succ m))).add
        ((hδ_sm (m + 1) (by omega) hmn).mul
          ((stronglyMeasurable_exactPartialSum hx_sm (m + 2)).mono (ℱ.mono (Nat.zero_le _))))
    · have hfn : (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 2)) =
          fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 1) := by
        ext ω
        exact orderErrorTerm_succ_of_le _ _ 1 (by omega)
      rw [hfn]
      exact ih.mono (ℱ.mono (Nat.le_succ m))

/-- Under a filtration `ℱ` where `x` is `ℱ 0`-measurable and integrable and `δ` satisfies the
predictably bounded conditional mean-zero conditions for `1 ≤ k < n`, each order-`j` error
process `k ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)` is a martingale. -/
theorem martingale_orderErrorTerm {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {x δ a b : Fin n → Ω → ℝ} {u : ℝ}
    (hx_sm : ∀ i : Fin n, StronglyMeasurable[ℱ 0] (x i))
    (hx_int : ∀ i : Fin n, Integrable (x i) P)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))
    (j : ℕ) :
    Martingale (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)) ℱ P := by
  have hδ_bdd : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      ∀ᵐ ω ∂P, |δ ⟨k, hkn⟩ ω| ≤ 2 * u :=
    fun k hk1 hkn ↦ ae_abs_le_two_mul_of_roundoff hround hk1 hkn
  induction j with
  | zero =>
    simp only [orderErrorTerm_zero_order]
    exact martingale_const_fun ℱ P stronglyMeasurable_zero (integrable_zero _ _ _)
  | succ r ih =>
    cases r with
    | zero =>
      have hadp := stronglyAdapted_orderErrorTerm_one hx_sm (fun k hk1 hkn ↦ (hround k hk1 hkn).1)
      have hint : ∀ k, Integrable
          (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)) P := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          by_cases hmn : m + 1 < n
          · have hfn : (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 2)) =
                (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 1) +
                  δ ⟨m + 1, hmn⟩ ω * exactPartialSum (fun i ↦ x i ω) (m + 2)) := by
              ext ω
              exact orderErrorTerm_succ_one _ _ (by omega) hmn
            rw [hfn]
            refine ihm.add ((integrable_exactPartialSum hx_int (m + 2)).bdd_mul (c := 2 * u)
              (((hround (m + 1) (by omega) hmn).1).mono (ℱ.le (m + 1))).aestronglyMeasurable ?_)
            simpa only [Real.norm_eq_abs] using hδ_bdd (m + 1) (by omega) hmn
          · have hfn : (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 2)) =
                fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (m + 1) := by
              ext ω
              exact orderErrorTerm_succ_of_le _ _ 1 (by omega)
            rw [hfn]
            exact ihm
      refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
      by_cases hkn : k + 1 < n
      · have hdiff :
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 2)) -
              (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)) =
            fun ω ↦ δ ⟨k + 1, hkn⟩ ω * exactPartialSum (fun i ↦ x i ω) (k + 2) := by
          ext ω
          simp only [Pi.sub_apply]
          rw [orderErrorTerm_succ_one _ _ (by omega) hkn, add_sub_cancel_left]
        rw [hdiff]
        have hs_sm : StronglyMeasurable[ℱ k]
            (fun ω ↦ exactPartialSum (fun i ↦ x i ω) (k + 2)) :=
          (stronglyMeasurable_exactPartialSum hx_sm (k + 2)).mono (ℱ.mono (Nat.zero_le k))
        have hmul_int : Integrable
            (fun ω ↦ δ ⟨k + 1, hkn⟩ ω * exactPartialSum (fun i ↦ x i ω) (k + 2)) P := by
          refine (integrable_exactPartialSum hx_int (k + 2)).bdd_mul (c := 2 * u)
            (((hround (k + 1) (by omega) hkn).1).mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
          simpa only [Real.norm_eq_abs] using hδ_bdd (k + 1) (by omega) hkn
        have hpull := condExp_mul_of_stronglyMeasurable_right hs_sm hmul_int
          (hround (k + 1) (by omega) hkn).2.1
        have hce0 := (hround (k + 1) (by omega) hkn).2.2.2.2.1
        rw [Nat.add_sub_cancel] at hce0
        filter_upwards [hpull, hce0] with ω hp h0
        change P[(δ ⟨k + 1, hkn⟩) *
          (fun ω' ↦ exactPartialSum (fun i ↦ x i ω') (k + 2)) | ℱ k] ω = 0
        rw [hp, Pi.mul_apply, h0, Pi.zero_apply, zero_mul]
      · have hdiff :
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 2)) -
              (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)) = 0 := by
          ext ω
          simp only [Pi.sub_apply, Pi.zero_apply]
          rw [orderErrorTerm_succ_of_le _ _ 1 (by omega), sub_self]
        rw [hdiff, condExp_zero]
    | succ s =>
      have hadp : StronglyAdapted ℱ
          (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 1)) := by
        intro k
        induction k with
        | zero =>
          change StronglyMeasurable[ℱ 0]
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) 1)
          simp only [orderErrorTerm_one_step]
          exact stronglyMeasurable_zero
        | succ m ihm =>
          change StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 2))
          by_cases hmn : m + 1 < n
          · have hfn :
                (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 2)) =
                  fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 1) +
                    δ ⟨m + 1, hmn⟩ ω *
                      orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 1) (m + 1) := by
              ext ω
              exact orderErrorTerm_succ_succ _ _ s (by omega) hmn
            rw [hfn]
            exact (ihm.mono (ℱ.mono (Nat.le_succ m))).add
              (((hround (m + 1) (by omega) hmn).1).mul
                ((ih.stronglyMeasurable m).mono (ℱ.mono (Nat.le_succ m))))
          · have hfn :
                (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 2)) =
                  fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 1) := by
              ext ω
              exact orderErrorTerm_succ_of_le _ _ (s + 2) (by omega)
            rw [hfn]
            exact ihm.mono (ℱ.mono (Nat.le_succ m))
      have hint : ∀ k, Integrable
          (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 1)) P := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          by_cases hmn : m + 1 < n
          · have hfn :
                (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 2)) =
                  fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 1) +
                    δ ⟨m + 1, hmn⟩ ω *
                      orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 1) (m + 1) := by
              ext ω
              exact orderErrorTerm_succ_succ _ _ s (by omega) hmn
            rw [hfn]
            refine ihm.add ((ih.integrable m).bdd_mul (c := 2 * u)
              (((hround (m + 1) (by omega) hmn).1).mono (ℱ.le (m + 1))).aestronglyMeasurable ?_)
            simpa only [Real.norm_eq_abs] using hδ_bdd (m + 1) (by omega) hmn
          · have hfn :
                (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 2)) =
                  fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (m + 1) := by
              ext ω
              exact orderErrorTerm_succ_of_le _ _ (s + 2) (by omega)
            rw [hfn]
            exact ihm
      refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
      by_cases hkn : k + 1 < n
      · have hdiff :
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 2)) -
              (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 1)) =
            fun ω ↦ δ ⟨k + 1, hkn⟩ ω *
              orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 1) (k + 1) := by
          ext ω
          simp only [Pi.sub_apply]
          rw [orderErrorTerm_succ_succ _ _ s (by omega) hkn, add_sub_cancel_left]
        rw [hdiff]
        have hmul_int : Integrable (fun ω ↦ δ ⟨k + 1, hkn⟩ ω *
            orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 1) (k + 1)) P := by
          refine (ih.integrable k).bdd_mul (c := 2 * u)
            (((hround (k + 1) (by omega) hkn).1).mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
          simpa only [Real.norm_eq_abs] using hδ_bdd (k + 1) (by omega) hkn
        have hpull := condExp_mul_of_stronglyMeasurable_right (ih.stronglyMeasurable k) hmul_int
          (hround (k + 1) (by omega) hkn).2.1
        have hce0 := (hround (k + 1) (by omega) hkn).2.2.2.2.1
        rw [Nat.add_sub_cancel] at hce0
        filter_upwards [hpull, hce0] with ω hp h0
        change P[(δ ⟨k + 1, hkn⟩) *
          (fun ω' ↦ orderErrorTerm (fun i ↦ x i ω') (fun i ↦ δ i ω') (s + 1) (k + 1)) | ℱ k] ω = 0
        rw [hp, Pi.mul_apply, h0, Pi.zero_apply, zero_mul]
      · have hdiff :
            (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 2)) -
              (fun ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (s + 2) (k + 1)) = 0 := by
          ext ω
          simp only [Pi.sub_apply, Pi.zero_apply]
          rw [orderErrorTerm_succ_of_le _ _ (s + 2) (by omega), sub_self]
        rw [hdiff, condExp_zero]

/-- Under `IsMeanIndepRoundoff`, each order-`j` error process
`k ↦ orderErrorTerm x (fun i ↦ δ i ω) j (k + 1)` is a martingale wrt the natural filtration of
`seqExtend δ`. -/
theorem IsMeanIndepRoundoff.martingale_orderErrorTerm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMeanIndepRoundoff δ a b u P) (x : Fin n → ℝ) (j : ℕ) :
    Martingale (fun k ω ↦ orderErrorTerm x (fun i ↦ δ i ω) j (k + 1))
      (Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable)) P := by
  refine Papers.arxiv_2104_06531.martingale_orderErrorTerm (a := a) (b := b) (u := u)
    (fun _ ↦ stronglyMeasurable_const) (fun i ↦ integrable_const (x i))
    (fun k hk1 hkn ↦ ?_) j
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨stronglyMeasurable_natural_seqExtend h.measurable le_rfl hkn,
    h.integrable ⟨k, hkn⟩, ha, hb, hcond, hmem, hwidth⟩

/-- Under `IsRefinedRoundoff`, each order-`j` error process
`k ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)` is a martingale wrt
`refinedFiltration x δ _ _`. -/
theorem IsRefinedRoundoff.martingale_orderErrorTerm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) (j : ℕ) :
    Martingale (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1))
      (refinedFiltration x δ h.isIntervalData.measurable h.measurable_roundoff) P := by
  refine Papers.arxiv_2104_06531.martingale_orderErrorTerm (a := a) (b := b) (u := u)
    (fun i ↦ stronglyMeasurable_data_refinedFiltration h.isIntervalData.measurable
      h.measurable_roundoff i 0)
    (fun i ↦ h.isIntervalData.integrable i) (fun k hk1 hkn ↦ ?_) j
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨stronglyMeasurable_roundoff_refinedFiltration h.isIntervalData.measurable
      h.measurable_roundoff hk1 le_rfl hkn,
    h.integrable_roundoff hk1 hkn, ha, hb, hcond, hmem, hwidth⟩

end MartingaleOrderErrorTerms

/-! ### Second structural bound -/

section SecondStructuralBound

private lemma nonneg_of_roundoff_step {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} (hn : 2 ≤ n)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    0 ≤ u := by
  obtain ⟨_, _, _, _, _, hmem, hwidth⟩ := hround 1 le_rfl (by omega)
  obtain ⟨ω, hω_mem, hω_w⟩ := (hmem.and hwidth).exists
  have hab : a ⟨1, by omega⟩ ω ≤ b ⟨1, by omega⟩ ω := hω_mem.1.trans hω_mem.2
  linarith

private lemma mem_Icc_mul_minmax {a b d s : ℝ} (h : d ∈ Set.Icc a b) :
    d * s ∈ Set.Icc (min (a * s) (b * s)) (max (a * s) (b * s)) := by
  rcases le_total 0 s with hs | hs
  · have h1 : a * s ≤ d * s := mul_le_mul_of_nonneg_right h.1 hs
    have h2 : d * s ≤ b * s := mul_le_mul_of_nonneg_right h.2 hs
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 : b * s ≤ d * s := mul_le_mul_of_nonpos_right h.2 hs
    have h2 : d * s ≤ a * s := mul_le_mul_of_nonpos_right h.1 hs
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

private lemma max_sub_min_mul_le {a b s u C : ℝ} (hab : a ≤ b) (hwidth : b - a ≤ 2 * u)
    (hs : |s| ≤ C) :
    max (a * s) (b * s) - min (a * s) (b * s) ≤ 2 * (u * C) := by
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hu0 : 0 ≤ u := by linarith
  have hdiff : max (a * s) (b * s) - min (a * s) (b * s) = (b - a) * |s| := by
    rcases le_total 0 s with hs0 | hs0
    · have hle : a * s ≤ b * s := mul_le_mul_of_nonneg_right hab hs0
      rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg hs0]
      ring
    · have hle : b * s ≤ a * s := mul_le_mul_of_nonpos_right hab hs0
      rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos hs0]
      ring
  rw [hdiff]
  calc
    (b - a) * |s| ≤ (2 * u) * C :=
      mul_le_mul hwidth hs (abs_nonneg s) (by positivity)
    _ = 2 * (u * C) := by ring

private noncomputable def stepMask {Ω : Type*} (Z : ℕ → Ω → ℝ) (B : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => {ω' | ∀ r ≤ k, |Z r ω'| ≤ B}.indicator (fun _ ↦ (1 : ℝ)) ω

private lemma stepMask_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (B : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (stepMask Z B (k + 1)) := by
  let G : Set Ω := ⋂ r ∈ (Finset.range (k + 1) : Set ℕ), {ω | |Z r ω| ≤ B}
  have hG_m : MeasurableSet[ℱ k] G := by
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range (k + 1))) fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hr))
    have hZr : Measurable[ℱ k] fun ω ↦ |Z r ω| := ((hZ r).mono (ℱ.mono hrk)).norm.measurable
    exact measurableSet_le hZr measurable_const
  have heq : stepMask Z B (k + 1) = G.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    simp only [stepMask]
    congr 1
    ext ω'
    simp [G]
  rw [heq]
  exact stronglyMeasurable_const.indicator hG_m

private lemma stepMask_bdd {Ω : Type*} (Z : ℕ → Ω → ℝ) (B : ℝ) (k : ℕ) (ω : Ω) :
    |stepMask Z B (k + 1) ω| ≤ 1 := by
  simp only [stepMask]
  by_cases h : ∀ r ≤ k, |Z r ω| ≤ B
  · rw [Set.indicator_of_mem h]
    norm_num
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

private noncomputable def badOrderEvent {n : ℕ} {Ω : Type*} (x δ : Fin n → Ω → ℝ)
    (E_data : Set Ω) (kappa beta : ℝ) (j : ℕ) : Set Ω :=
  {ω | ∃ r ∈ Finset.Icc 1 j, ∃ k ≤ n - 1,
      kappa ^ (r - 1) * beta < |orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) r (k + 1)|} ∪
    E_dataᶜ

private lemma measureReal_bad_one_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {x δ a b : Fin n → Ω → ℝ} {u δ₀ B η : ℝ} {E_data : Set Ω}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hE_meas : MeasurableSet[ℱ 0] E_data)
    (hE_norm : ∀ ω ∈ E_data, ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B)
    (hE_fail : P.real E_dataᶜ ≤ η)
    (hx_sm : ∀ i : Fin n, StronglyMeasurable[ℱ 0] (x i))
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))
    (hZ1 : Martingale
      (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)) ℱ P) :
    let δ' := δ₀ / (n - 1 : ℝ)
    let lam := failFactor δ'
    let kappa := lam * Real.sqrt n * u
    P.real (badOrderEvent x δ E_data kappa (lam * B * u) 1) ≤ δ' + η := by
  intro δ' lam kappa
  have hden_ge : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hδ'_pos : 0 < δ' := div_pos hδ₀.1 (by linarith)
  have hδ'_lt : δ' < 1 := (div_le_self hδ₀.1.le hden_ge).trans_lt hδ₀.2
  let Z1 : ℕ → Ω → ℝ := fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) 1 (k + 1)
  let H1 : ℕ → Ω → ℝ := fun _ ω ↦ E_data.indicator (fun _ ↦ (1 : ℝ)) ω
  have hH1_sm : ∀ k, StronglyMeasurable[ℱ k] (H1 (k + 1)) := fun k ↦
    (stronglyMeasurable_const.indicator hE_meas).mono (ℱ.mono (Nat.zero_le k))
  have hH1_bdd : ∀ k, ∀ᵐ ω ∂P, |H1 (k + 1) ω| ≤ (1 : ℝ) := fun _ ↦
    ae_of_all _ fun ω ↦ by by_cases h : ω ∈ E_data <;> simp [H1, h]
  let M1 : ℕ → Ω → ℝ := martingaleTransform H1 Z1
  have hM1 : Martingale M1 ℱ P := hZ1.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH1_sm hH1_bdd
  let sMask : ℕ → Ω → ℝ := fun k ω ↦
    E_data.indicator (fun ω' ↦ exactPartialSum (fun i ↦ x i ω') (k + 2)) ω
  have hsMask_sm : ∀ k, StronglyMeasurable[ℱ 0] (sMask k) := fun k ↦
    (@stronglyMeasurable_exactPartialSum n Ω (ℱ 0) x hx_sm (k + 2)).indicator hE_meas
  let a1 : ℕ → Ω → ℝ := fun k ω ↦
    if hk : k + 1 < n then min (a ⟨k + 1, hk⟩ ω * sMask k ω) (b ⟨k + 1, hk⟩ ω * sMask k ω) else 0
  let b1 : ℕ → Ω → ℝ := fun k ω ↦
    if hk : k + 1 < n then max (a ⟨k + 1, hk⟩ ω * sMask k ω) (b ⟨k + 1, hk⟩ ω * sMask k ω) else 0
  let c1 : ℕ → Ω → ℝ := fun k ω ↦ u * |sMask k ω|
  have ha1 : ∀ k < n - 1, StronglyMeasurable[ℱ k] (a1 k) := fun k hk ↦ by
    have hkn : k + 1 < n := by omega
    have hfn : a1 k = fun ω ↦
        min (a ⟨k + 1, hkn⟩ ω * sMask k ω) (b ⟨k + 1, hkn⟩ ω * sMask k ω) := by
      ext ω; simp [a1, hkn]
    rw [hfn]
    have ha_k := (hround (k + 1) (by omega) hkn).2.2.1
    have hb_k := (hround (k + 1) (by omega) hkn).2.2.2.1
    rw [Nat.add_sub_cancel] at ha_k hb_k
    let _ : MeasurableSpace Ω := ℱ k
    exact (ha_k.mul ((hsMask_sm k).mono (ℱ.mono (Nat.zero_le k)))).inf
      (hb_k.mul ((hsMask_sm k).mono (ℱ.mono (Nat.zero_le k))))
  have hb1 : ∀ k < n - 1, StronglyMeasurable[ℱ k] (b1 k) := fun k hk ↦ by
    have hkn : k + 1 < n := by omega
    have hfn : b1 k = fun ω ↦
        max (a ⟨k + 1, hkn⟩ ω * sMask k ω) (b ⟨k + 1, hkn⟩ ω * sMask k ω) := by
      ext ω; simp [b1, hkn]
    rw [hfn]
    have ha_k := (hround (k + 1) (by omega) hkn).2.2.1
    have hb_k := (hround (k + 1) (by omega) hkn).2.2.2.1
    rw [Nat.add_sub_cancel] at ha_k hb_k
    let _ : MeasurableSpace Ω := ℱ k
    exact (ha_k.mul ((hsMask_sm k).mono (ℱ.mono (Nat.zero_le k)))).sup
      (hb_k.mul ((hsMask_sm k).mono (ℱ.mono (Nat.zero_le k))))
  have hc1 : ∀ k < n - 1, StronglyMeasurable[ℱ 0] (c1 k) := fun k _ ↦
    (hsMask_sm k).norm.const_mul u
  have hM1_diff : ∀ {k : ℕ} (hkn : k + 1 < n) (ω : Ω),
      M1 (k + 1) ω - M1 k ω = δ ⟨k + 1, hkn⟩ ω * sMask k ω := fun {k} hkn ω ↦ by
    rw [show M1 (k + 1) ω - M1 k ω = H1 (k + 1) ω * (Z1 (k + 1) ω - Z1 k ω) from by
      simpa only [smul_eq_mul] using martingaleTransform_sub_prev H1 Z1 k ω]
    have hZdiff : Z1 (k + 1) ω - Z1 k ω =
        δ ⟨k + 1, hkn⟩ ω * exactPartialSum (fun i ↦ x i ω) (k + 2) := by
      dsimp only [Z1]
      rw [orderErrorTerm_succ_one _ _ (by omega) hkn, add_sub_cancel_left]
    rw [hZdiff]
    by_cases hω : ω ∈ E_data <;> simp [H1, sMask, hω]
  have hbound1 : ∀ k < n - 1, ∀ᵐ ω ∂P, M1 (k + 1) ω - M1 k ω ∈ Set.Icc (a1 k ω) (b1 k ω) := by
    intro k hk
    have hkn : k + 1 < n := by omega
    filter_upwards [(hround (k + 1) (by omega) hkn).2.2.2.2.2.1] with ω hω
    rw [hM1_diff hkn ω]
    simpa [a1, b1, hkn] using mem_Icc_mul_minmax (s := sMask k ω) hω
  have hwidth1 : ∀ k < n - 1, ∀ᵐ ω ∂P, b1 k ω - a1 k ω ≤ 2 * c1 k ω := by
    intro k hk
    have hkn : k + 1 < n := by omega
    obtain ⟨_, _, _, _, _, hmem, hwidth⟩ := hround (k + 1) (by omega) hkn
    filter_upwards [hmem, hwidth] with ω hωm hωw
    simp only [a1, b1, hkn, dite_true, c1]
    exact max_sub_min_mul_le (hωm.1.trans hωm.2) hωw le_rfl
  have hV1 : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range (n - 1), c1 k ω ^ 2 ≤ (u * B) ^ 2 := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hω : ω ∈ E_data
    · have hsum : ∑ k ∈ Finset.range (n - 1), c1 k ω ^ 2 =
          u ^ 2 * ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 := by
        have hterm : ∀ k ∈ Finset.range (n - 1),
            c1 k ω ^ 2 = u ^ 2 * exactPartialSum (fun i ↦ x i ω) (k + 2) ^ 2 := by
          intro k _
          simp only [c1, sMask, Set.indicator_of_mem hω, mul_pow, sq_abs]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          ← Fin.sum_univ_eq_sum_range (fun k ↦ exactPartialSum (fun i ↦ x i ω) (k + 2) ^ 2)
            (n - 1),
          ← norm_partialSumVec_sq]
      rw [hsum, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hE_norm ω hω) 2) (sq_nonneg u)
    · have hzero : ∀ k ∈ Finset.range (n - 1), c1 k ω ^ 2 = 0 := fun k _ ↦ by
        simp [c1, sMask, Set.indicator_of_notMem hω]
      rw [Finset.sum_eq_zero hzero]
      exact sq_nonneg _
  have htail := hM1.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_of_measurable
    (n - 1) hδ'_pos hδ'_lt ha1 hb1 hc1 hbound1 hwidth1 hV1
  have hsub : badOrderEvent x δ E_data kappa (lam * B * u) 1 ⊆
      {ω | ∃ k ≤ n - 1,
        Real.sqrt (2 * Real.log (2 / δ')) * Real.sqrt ((u * B) ^ 2) < |M1 k ω - M1 0 ω|} ∪
        E_dataᶜ := by
    rintro ω (⟨r, hr, k, hk, hlt⟩ | hnotE)
    · by_cases hω : ω ∈ E_data
      · left
        have hr1 : r = 1 := by
          rw [Finset.mem_Icc] at hr
          omega
        subst hr1
        have hM1_eq : ∀ m, M1 m ω = Z1 m ω := fun m ↦ by
          induction m with
          | zero => simp [M1, Z1]
          | succ p ihp =>
            have hstep : M1 (p + 1) ω - M1 p ω = H1 (p + 1) ω * (Z1 (p + 1) ω - Z1 p ω) := by
              simpa only [smul_eq_mul] using martingaleTransform_sub_prev H1 Z1 p ω
            have hH1_one : H1 (p + 1) ω = 1 := Set.indicator_of_mem hω _
            rw [hH1_one, one_mul, ihp] at hstep
            linarith
        refine ⟨k, hk, ?_⟩
        have hM0 : M1 0 ω = 0 := martingaleTransform_zero H1 Z1 ω
        have hthresh : Real.sqrt (2 * Real.log (2 / δ')) * Real.sqrt ((u * B) ^ 2) =
            kappa ^ (1 - 1) * (lam * B * u) := by
          rw [← failFactor_def δ', Real.sqrt_sq (mul_nonneg hu hB)]
          change lam * (u * B) = kappa ^ 0 * (lam * B * u)
          ring
        rw [hM0, sub_zero, hM1_eq k, hthresh]
        exact hlt
      · exact Or.inr hω
    · exact Or.inr hnotE
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add htail hE_fail)

private lemma measureReal_bad_succ_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {x δ a b : Fin n → Ω → ℝ} {u δ₀ B : ℝ} {E_data : Set Ω}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u))
    {j : ℕ} (hj : 1 ≤ j)
    (hZj : Martingale
      (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)) ℱ P)
    (hZj1 : Martingale
      (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (j + 1) (k + 1)) ℱ P) :
    let δ' := δ₀ / (n - 1 : ℝ)
    let lam := failFactor δ'
    let kappa := lam * Real.sqrt n * u
    P.real (badOrderEvent x δ E_data kappa (lam * B * u) (j + 1)) ≤
      P.real (badOrderEvent x δ E_data kappa (lam * B * u) j) + δ' := by
  intro δ' lam kappa
  have hden_ge : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hδ'_pos : 0 < δ' := div_pos hδ₀.1 (by linarith)
  have hδ'_lt : δ' < 1 := (div_le_self hδ₀.1.le hden_ge).trans_lt hδ₀.2
  have hlam_nn : 0 ≤ lam := failFactor_nonneg δ'
  have hkappa_nn : 0 ≤ kappa := mul_nonneg (mul_nonneg hlam_nn (Real.sqrt_nonneg _)) hu
  let beta : ℝ := lam * B * u
  have hbeta_nn : 0 ≤ beta := mul_nonneg (mul_nonneg hlam_nn hB) hu
  let Bj : ℝ := kappa ^ (j - 1) * beta
  have hBj_nn : 0 ≤ Bj := mul_nonneg (pow_nonneg hkappa_nn _) hbeta_nn
  let Zj : ℕ → Ω → ℝ := fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)
  let Zj1 : ℕ → Ω → ℝ := fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) (j + 1) (k + 1)
  let H : ℕ → Ω → ℝ := stepMask Zj Bj
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) :=
    fun k ↦ stepMask_stronglyMeasurable hZj.stronglyAdapted Bj k
  have hH_bdd : ∀ k, ∀ᵐ ω ∂P, |H (k + 1) ω| ≤ (1 : ℝ) :=
    fun k ↦ ae_of_all _ fun ω ↦ stepMask_bdd Zj Bj k ω
  let M : ℕ → Ω → ℝ := martingaleTransform H Zj1
  have hM : Martingale M ℱ P := hZj1.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm hH_bdd
  let Y : ℕ → Ω → ℝ := fun k ω ↦ H (k + 1) ω * Zj k ω
  have hY_sm : ∀ k, StronglyMeasurable[ℱ k] (Y k) :=
    fun k ↦ (hH_sm k).mul (hZj.stronglyMeasurable k)
  have hY_bdd : ∀ k ω, |Y k ω| ≤ Bj := fun k ω ↦ by
    dsimp only [Y, H, stepMask]
    by_cases hcond : ∀ r ≤ k, |Zj r ω| ≤ Bj
    · rw [Set.indicator_of_mem hcond, one_mul]
      exact hcond k le_rfl
    · rw [Set.indicator_of_notMem hcond, zero_mul, abs_zero]
      exact hBj_nn
  let a' : ℕ → Ω → ℝ := fun k ω ↦
    if hk : k + 1 < n then min (a ⟨k + 1, hk⟩ ω * Y k ω) (b ⟨k + 1, hk⟩ ω * Y k ω) else 0
  let b' : ℕ → Ω → ℝ := fun k ω ↦
    if hk : k + 1 < n then max (a ⟨k + 1, hk⟩ ω * Y k ω) (b ⟨k + 1, hk⟩ ω * Y k ω) else 0
  let c' : ℕ → ℝ := fun _ ↦ u * Bj
  have ha' : ∀ k < n - 1, StronglyMeasurable[ℱ k] (a' k) := fun k hk ↦ by
    have hkn : k + 1 < n := by omega
    have hfn : a' k = fun ω ↦ min (a ⟨k + 1, hkn⟩ ω * Y k ω) (b ⟨k + 1, hkn⟩ ω * Y k ω) := by
      ext ω; simp [a', hkn]
    rw [hfn]
    have ha_k := (hround (k + 1) (by omega) hkn).2.2.1
    have hb_k := (hround (k + 1) (by omega) hkn).2.2.2.1
    rw [Nat.add_sub_cancel] at ha_k hb_k
    let _ : MeasurableSpace Ω := ℱ k
    exact (ha_k.mul (hY_sm k)).inf (hb_k.mul (hY_sm k))
  have hb' : ∀ k < n - 1, StronglyMeasurable[ℱ k] (b' k) := fun k hk ↦ by
    have hkn : k + 1 < n := by omega
    have hfn : b' k = fun ω ↦ max (a ⟨k + 1, hkn⟩ ω * Y k ω) (b ⟨k + 1, hkn⟩ ω * Y k ω) := by
      ext ω; simp [b', hkn]
    rw [hfn]
    have ha_k := (hround (k + 1) (by omega) hkn).2.2.1
    have hb_k := (hround (k + 1) (by omega) hkn).2.2.2.1
    rw [Nat.add_sub_cancel] at ha_k hb_k
    let _ : MeasurableSpace Ω := ℱ k
    exact (ha_k.mul (hY_sm k)).sup (hb_k.mul (hY_sm k))
  have hM_diff : ∀ {k : ℕ} (hkn : k + 1 < n) (ω : Ω),
      M (k + 1) ω - M k ω = δ ⟨k + 1, hkn⟩ ω * Y k ω := fun {k} hkn ω ↦ by
    rw [show M (k + 1) ω - M k ω = H (k + 1) ω * (Zj1 (k + 1) ω - Zj1 k ω) from by
      simpa only [smul_eq_mul] using martingaleTransform_sub_prev H Zj1 k ω]
    have hZdiff : Zj1 (k + 1) ω - Zj1 k ω = δ ⟨k + 1, hkn⟩ ω * Zj k ω := by
      dsimp only [Zj1, Zj]
      rw [orderErrorTerm_succ_of_one_le _ _ hj (by omega) hkn, add_sub_cancel_left]
    rw [hZdiff]
    dsimp only [Y]
    ring
  have hbound' : ∀ k < n - 1, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ∈ Set.Icc (a' k ω) (b' k ω) := by
    intro k hk
    have hkn : k + 1 < n := by omega
    filter_upwards [(hround (k + 1) (by omega) hkn).2.2.2.2.2.1] with ω hω
    rw [hM_diff hkn ω]
    simpa [a', b', hkn] using mem_Icc_mul_minmax (s := Y k ω) hω
  have hwidth' : ∀ k < n - 1, ∀ᵐ ω ∂P, b' k ω - a' k ω ≤ 2 * c' k := by
    intro k hk
    have hkn : k + 1 < n := by omega
    obtain ⟨_, _, _, _, _, hmem, hwidth⟩ := hround (k + 1) (by omega) hkn
    filter_upwards [hmem, hwidth] with ω hωm hωw
    simp only [a', b', hkn, dite_true, c']
    exact max_sub_min_mul_le (hωm.1.trans hωm.2) hωw (hY_bdd k ω)
  have htail := hM.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc
    (n - 1) c' hδ'_pos hδ'_lt ha' hb' hbound' hwidth'
  have hthresh : Real.sqrt (2 * Real.log (2 / δ')) *
      Real.sqrt (∑ k ∈ Finset.range (n - 1), c' k ^ 2) ≤ kappa * Bj := by
    dsimp only [c']
    rw [← failFactor_def δ', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hu hBj_nn)]
    have hsqrt_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt n := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast Nat.sub_le n 1
    calc
      lam * (Real.sqrt ((n - 1 : ℕ) : ℝ) * (u * Bj))
          ≤ lam * (Real.sqrt n * (u * Bj)) := by
            gcongr
      _ = kappa * Bj := by
            dsimp only [kappa]
            ring
  have hsub : badOrderEvent x δ E_data kappa beta (j + 1) ⊆
      badOrderEvent x δ E_data kappa beta j ∪
        {ω | ∃ k ≤ n - 1,
          Real.sqrt (2 * Real.log (2 / δ')) *
            Real.sqrt (∑ k ∈ Finset.range (n - 1), c' k ^ 2) < |M k ω - M 0 ω|} := by
    rintro ω (⟨r, hr, k, hk, hlt⟩ | hnotE)
    · rw [Finset.mem_Icc] at hr
      rcases lt_or_eq_of_le hr.2 with hlt_r | rfl
      · left; left
        exact ⟨r, Finset.mem_Icc.mpr ⟨hr.1, Nat.lt_succ_iff.mp hlt_r⟩, k, hk, hlt⟩
      · by_cases hbad_j : ω ∈ badOrderEvent x δ E_data kappa beta j
        · exact Or.inl hbad_j
        · right
          have hgood_j : ∀ m ≤ n - 1, |Zj m ω| ≤ Bj := fun m hm ↦ by
            by_contra hgt
            push Not at hgt
            exact hbad_j (Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj, le_rfl⟩, m, hm, hgt⟩)
          have hM_eq : ∀ m ≤ n - 1, M m ω = Zj1 m ω := fun m hm ↦ by
            induction m with
            | zero => simp [M, Zj1]
            | succ p ihp =>
              have hstep : M (p + 1) ω - M p ω = H (p + 1) ω * (Zj1 (p + 1) ω - Zj1 p ω) := by
                simpa only [smul_eq_mul] using martingaleTransform_sub_prev H Zj1 p ω
              have hHp : H (p + 1) ω = 1 := by
                simp only [H, stepMask]
                exact Set.indicator_of_mem (fun r hrp ↦ hgood_j r (by omega)) _
              rw [hHp, one_mul, ihp (Nat.le_of_succ_le hm)] at hstep
              linarith
          have hM0 : M 0 ω = 0 := martingaleTransform_zero H Zj1 ω
          have hpow : kappa ^ ((j + 1) - 1) * beta = kappa * Bj := by
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
            simp only [Bj, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
            rw [Nat.add_comm 1 s, pow_succ', mul_assoc]
          refine ⟨k, hk, hthresh.trans_lt ?_⟩
          rw [hM0, sub_zero, hM_eq k hk, ← hpow]
          exact hlt
    · left; right; exact hnotE
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl htail)

/-- General $\mathcal{F}_0$-measurable random-data structural forward-error bound: under
mean-independent, predictably bounded roundoffs of half-width `u`, if the partial-sum Euclidean
norm `‖partialSumVec (fun i ↦ x i ω)‖` is bounded by `B` on an $\mathcal{F}_0$-measurable event
`E_data` with `P.real E_dataᶜ ≤ η`, then with $\lambda = \lambda(\delta_0 / (n - 1))$ and
$\kappa = \lambda \sqrt{n} u$, the failure probability that $|E_n|$ exceeds
$(\sum_{j=0}^{n-2} \kappa^j) \lambda B u$ is at most $\delta_0 + \eta$. -/
theorem measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {x δ a b : Fin n → Ω → ℝ} {u δ₀ B η : ℝ} {E_data : Set Ω}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hE_meas : MeasurableSet[ℱ 0] E_data)
    (hE_norm : ∀ ω ∈ E_data, ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B)
    (hE_fail : P.real E_dataᶜ ≤ η)
    (hx_sm : ∀ i : Fin n, StronglyMeasurable[ℱ 0] (x i))
    (hx_int : ∀ i : Fin n, Integrable (x i) P)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    let lam := failFactor (δ₀ / (n - 1 : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * B * u <
        |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ + η := by
  intro lam kappa
  let δ' : ℝ := δ₀ / (n - 1 : ℝ)
  have hZ : ∀ j : ℕ,
      Martingale (fun k ω ↦ orderErrorTerm (fun i ↦ x i ω) (fun i ↦ δ i ω) j (k + 1)) ℱ P :=
    fun j ↦ martingale_orderErrorTerm hx_sm hx_int hround j
  have hbad_ind : ∀ j : ℕ, 1 ≤ j →
      P.real (badOrderEvent x δ E_data kappa (lam * B * u) j) ≤ (j : ℝ) * δ' + η := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      simpa only [Nat.cast_one, one_mul] using
        measureReal_bad_one_le hn hδ₀ hu hB hE_meas hE_norm hE_fail hx_sm hround (hZ 1)
    | @succ m hm ih =>
      have hstep := measureReal_bad_succ_le (E_data := E_data) (B := B)
        hn hδ₀ hu hB hround hm (hZ m) (hZ (m + 1))
      refine hstep.trans ?_
      push_cast
      linarith
  have hbad_top := hbad_ind (n - 1) (by omega)
  have hden_ne : (n - 1 : ℝ) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmul_top : ((n - 1 : ℕ) : ℝ) * δ' + η = δ₀ + η := by
    rw [hcast]
    dsimp only [δ']
    rw [mul_div_cancel₀ _ hden_ne]
  rw [hmul_top] at hbad_top
  have hsub : {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * B * u <
        |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ⊆
      badOrderEvent x δ E_data kappa (lam * B * u) (n - 1) := by
    intro ω hω
    by_contra hnot
    have hle_order : ∀ r ∈ Finset.Icc 1 (n - 1),
        |orderErrorTerm (fun i ↦ x i ω) (fun k ↦ δ k ω) r n| ≤
          kappa ^ (r - 1) * (lam * B * u) := by
      intro r hr
      by_contra hgt
      push Not at hgt
      have hn_eq : (n - 1) + 1 = n := by omega
      exact hnot (Or.inl ⟨r, hr, n - 1, le_rfl, by simpa only [hn_eq] using hgt⟩)
    have htri : |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n| ≤
        (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * B * u := by
      rw [forwardError_eq_sum_orderErrorTerm _ _ le_rfl]
      calc
        |∑ r ∈ Finset.Icc 1 (n - 1), orderErrorTerm (fun i ↦ x i ω) (fun k ↦ δ k ω) r n|
            ≤ ∑ r ∈ Finset.Icc 1 (n - 1),
                |orderErrorTerm (fun i ↦ x i ω) (fun k ↦ δ k ω) r n| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc 1 (n - 1), kappa ^ (r - 1) * (lam * B * u) :=
              Finset.sum_le_sum hle_order
        _ = ∑ j ∈ Finset.range (n - 1), kappa ^ j * (lam * B * u) := by
              rw [sum_Icc_one_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Nat.add_sub_cancel]
        _ = (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * B * u := by
              rw [← Finset.sum_mul]
              ring
    exact not_lt_of_ge htri hω
  exact (measureReal_mono hsub).trans hbad_top

/-- Deterministic-data second structural bound in unguarded geometric-sum form (valid for all
$\kappa \ge 0$): under a filtration supporting mean-independent, predictably bounded roundoff
errors of half-width `u`, the forward error satisfies
$|E_n| \le (\sum_{j=0}^{n-2} \kappa^j) \lambda \|\mathbf{s}_n\|_2 u$ outside an event of
probability at most $\delta_0$. -/
theorem measureReal_abs_forwardError_gt_le_mainStructural_geom
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (x : Fin n → ℝ) {δ a b : Fin n → Ω → ℝ} {u δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    let lam := failFactor (δ₀ / (n - 1 : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * ‖partialSumVec x‖ * u <
        |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  have hu : 0 ≤ u := nonneg_of_roundoff_step hn hround
  have hbound := measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound
    (E_data := Set.univ) (B := ‖partialSumVec x‖) (η := 0) (x := fun i _ ↦ x i)
    hn hδ₀ hu (norm_nonneg _) MeasurableSet.univ (fun _ _ ↦ le_rfl)
    (by simp) (fun _ ↦ stronglyMeasurable_const) (fun i ↦ integrable_const (x i)) hround
  simpa only [add_zero] using hbound

/-- Deterministic-data second structural bound in closed-form quotient form: when `kappa ≠ 1`,
$|E_n| \le \frac{1 - \kappa^{n-1}}{1 - \kappa} \lambda \|\mathbf{s}_n\|_2 u$ outside an event
of probability at most $\delta_0$. -/
theorem measureReal_abs_forwardError_gt_le_mainStructural
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (x : Fin n → ℝ) {δ a b : Fin n → Ω → ℝ} {u δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hκ : failFactor (δ₀ / (n - 1 : ℝ)) * Real.sqrt n * u ≠ 1)
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    let lam := failFactor (δ₀ / (n - 1 : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | ((1 - kappa ^ (n - 1)) / (1 - kappa)) * lam * ‖partialSumVec x‖ * u <
        |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  have hgeom := measureReal_abs_forwardError_gt_le_mainStructural_geom x hn hδ₀ hround
  have hsum_eq :
      (1 - (failFactor (δ₀ / (n - 1 : ℝ)) * Real.sqrt n * u) ^ (n - 1)) /
          (1 - failFactor (δ₀ / (n - 1 : ℝ)) * Real.sqrt n * u) =
        ∑ j ∈ Finset.range (n - 1),
          (failFactor (δ₀ / (n - 1 : ℝ)) * Real.sqrt n * u) ^ j := by
    rw [← neg_div_neg_eq (1 - _), neg_sub, neg_sub, ← geom_sum_eq hκ]
  simpa only [hsum_eq] using hgeom

/-- Dot-notation second structural bound in unguarded geometric-sum form for
`IsMeanIndepRoundoff`. -/
theorem IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le_geom
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMeanIndepRoundoff δ a b u P) (x : Fin n → ℝ) {δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1) :
    let lam := failFactor (δ₀ / (n - 1 : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) * lam * ‖partialSumVec x‖ * u <
        |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  refine measureReal_abs_forwardError_gt_le_mainStructural_geom
    (ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable))
    (a := a) (b := b) x hn hδ₀ fun k hk1 hkn ↦ ?_
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨stronglyMeasurable_natural_seqExtend h.measurable le_rfl hkn,
    h.integrable ⟨k, hkn⟩, ha, hb, hcond, hmem, hwidth⟩

/-- Dot-notation second structural bound in closed-form quotient form for `IsMeanIndepRoundoff`
when `kappa ≠ 1`. -/
theorem IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {δ a b : Fin n → Ω → ℝ} {u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMeanIndepRoundoff δ a b u P) (x : Fin n → ℝ) {δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hκ : failFactor (δ₀ / (n - 1 : ℝ)) * Real.sqrt n * u ≠ 1) :
    let lam := failFactor (δ₀ / (n - 1 : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | ((1 - kappa ^ (n - 1)) / (1 - kappa)) * lam * ‖partialSumVec x‖ * u <
        |forwardError x (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  refine measureReal_abs_forwardError_gt_le_mainStructural
    (ℱ := Filtration.natural (seqExtend δ) (stronglyMeasurable_seqExtend h.measurable))
    (a := a) (b := b) x hn hδ₀ hκ fun k hk1 hkn ↦ ?_
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨stronglyMeasurable_natural_seqExtend h.measurable le_rfl hkn,
    h.integrable ⟨k, hkn⟩, ha, hb, hcond, hmem, hwidth⟩

end SecondStructuralBound

/-! ### Non-vacuity witness -/

section BenchmarkWitnesses

/-- Non-vacuity witness on `Fin 3 → Bool`: instantiates
`IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le` on the concrete 3-bit Bernoulli roundoff
distribution from `exists_fin3_bool_isSimpleRoundoff` with unit data `(1, 1, 1)`, unit roundoff
`1 / 8`, and failure probability `1 / 4`, verifying both `kappa ≠ 1` and sample-path forward-error
variation. -/
theorem exists_fin3_bool_secondBound_witness :
    ∃ (P : Measure (Fin 3 → Bool)) (δ : Fin 3 → (Fin 3 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      IsMeanIndepRoundoff δ (fun _ _ ↦ -(1 / 8)) (fun _ _ ↦ 1 / 8) (1 / 8) P ∧
      (let lam := failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ))
       let kappa := lam * Real.sqrt 3 * (1 / 8 : ℝ)
       kappa ≠ 1 ∧
       P.real {ω | ((1 - kappa ^ (3 - 1)) / (1 - kappa)) * lam *
           ‖partialSumVec (fun _ : Fin 3 ↦ (1 : ℝ))‖ * (1 / 8 : ℝ) <
           |forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k ω) 3|} ≤ 1 / 4) ∧
      ∃ ω₁ ω₂ : Fin 3 → Bool,
        forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k ω₁) 3 ≠
          forwardError (fun _ : Fin 3 ↦ (1 : ℝ)) (fun k ↦ δ k ω₂) 3 := by
  obtain ⟨P, δ, hprob, _, hmean, ω₁, ω₂, hne⟩ := exists_fin3_bool_isSimpleRoundoff
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog : Real.log 16 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
  have hlam : failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ)) < Real.sqrt 8 := by
    rw [failFactor_def]
    have hdiv : (2 : ℝ) / ((1 / 4 : ℝ) / (3 - 1 : ℝ)) = 16 := by norm_num
    rw [hdiv]
    exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) (by linarith)
  have hsqrt8 : Real.sqrt 8 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hkappa_lt : failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ)) * Real.sqrt 3 * (1 / 8 : ℝ) < 1 := by
    have hlam3 : failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ)) < 3 := hlam.trans hsqrt8
    have h1 : failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ)) * Real.sqrt 3 < 3 * 2 :=
      mul_lt_mul'' hlam3 hsqrt3 (failFactor_nonneg _) (Real.sqrt_nonneg _)
    linarith
  refine ⟨P, δ, hprob, hmean,
    ⟨hkappa_lt.ne, hmean.measureReal_abs_forwardError_gt_le
      (fun _ : Fin 3 ↦ (1 : ℝ)) (by norm_num) ⟨by norm_num, by norm_num⟩ hkappa_lt.ne⟩,
    ω₁, ω₂, hne⟩

end BenchmarkWitnesses

end Papers.arxiv_2104_06531
