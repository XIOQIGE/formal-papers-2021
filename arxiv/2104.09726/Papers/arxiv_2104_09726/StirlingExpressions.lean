module

public import Papers.arxiv_2104_09726.StirlingIdentities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Explicit Expressions and Generating Functions for Higher-Level Stirling Numbers

This module formalizes Section 2 of Takao Komatsu, *Stirling numbers with level $2$ and
poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`), together with the power series
expansion of $(2\sin(x/2))^{2m}$ in terms of $\genfrac{\{}{\}}{0pt}{}{n}{m}_2$ used in Section 4.

## Main declarations

- `prod_range_erase_nat_sub`, `stirlingSecondLevel_eq_sum_div_prod`,
  `stirlingSecond_eq_sum_choose`, `stirlingSecondLevel_two_eq_sum_choose`,
  `stirlingSecondLevel_three_ne_binomial_formula`: finite-difference and binomial expressions
  for $\genfrac{\{}{\}}{0pt}{}{n}{k}_s$ at general $s \ge 1$, $s = 1$, and $s = 2$, plus the
  level-$3$ counterexample.
- `stirlingSecondLevel_eq_sum_sub`, `sum_neg_one_pow_choose_mul_pow_eq_zero`: alternating
  difference expression and vanishing identity for $2 \le k \le n$.
- `stirlingSecondLevelOGF`,
  `stirlingSecondLevelOGF_mul_prod_eq_X_pow`,
  `stirlingSecondLevelOGF_eq_X_pow_mul_prod`,
  `hasSum_stirlingSecondLevel_pow`: formal and convergent ordinary generating functions
  for $\genfrac{\{}{\}}{0pt}{}{n}{k}_s$.
- `complex_hasSum_stirlingSecondLevel_div_factorial`,
  `real_hasSum_stirlingSecondLevel_div_factorial`, `sum_exp_div_prod_erase_one_eq`,
  `complex_hasSum_stirlingSecondLevel_pow_mul_div_factorial`: corrected exponential generating
  functions and $s$-multisected generating series with denominator products starting at $i = 0$.
- `twoSinHalfSeries`, `twoSinHalfSeries_pow_two_mul`,
  `complex_hasSum_two_mul_sin_half_pow_two_mul`, `real_hasSum_two_mul_sin_half_pow_two_mul`:
  formal and convergent series for $(2\sin(x/2))^{2m}$ via $\genfrac{\{}{\}}{0pt}{}{n}{m}_2$.

## Source correspondence

- `main.tex`, Section 2 (lines 148–257): explicit expressions
  `ex:10`, `ex:20`, `ex:30`, `ex:32`, level-3 non-identity, Theorem `th:100`, OGF, Theorem
  `th:200` (with $i = 0$ repair), and Remarks 1–2.
- `main.tex`, Section 4 (lines 407–410): power series of
  $(2\sin(x/2))^{2m}$.

## Formalization Notes

- Theorem `th:200` (line 205) and Remark 2 (line 221) print $\prod_{i=1, i\ne j}^k (j^s - i^s)$
  omitting the $i = 0$ factor; the corrected statements here use $\prod_{i=0, i\ne j}^k
  (j^s - i^s)$ (`(Finset.range (k + 1)).erase j`), and the printed versions are disproved in
  `tsum_stirlingSecondLevel_div_factorial_ne_printed_erase_one` and
  `tsum_stirlingSecondLevel_pow_mul_div_factorial_ne_printed_erase_one`.
-/

@[expose] public section

open Finset PowerSeries

namespace Papers.arxiv_2104_09726

/-! ### Explicit finite-sum expressions for higher-level Stirling numbers -/

private lemma lagrange_zero_sum_eq_ite {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (j : ℚ) ^ (0 * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
      if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have hinj : Set.InjOn (fun i : ℕ ↦ (i : ℚ) ^ s) (Finset.range (k + 2)) := by
      intro a _ b _ hab
      have heqN : a ^ s = b ^ s :=
        Nat.cast_injective (R := ℚ) (by simpa only [← Nat.cast_pow] using hab)
      exact Nat.pow_left_injective (by omega : s ≠ 0) heqN
    have hdeg : (1 : Polynomial ℚ).degree < #(Finset.range (k + 2)) := by
      rw [Polynomial.degree_one, Finset.card_range]
      exact_mod_cast (by omega : 0 < k + 2)
    have hcoeff := Lagrange.coeff_eq_sum hinj hdeg
    simp only [Finset.card_range, Polynomial.coeff_one, Polynomial.eval_one, one_div] at hcoeff
    rw [ite_eq_right (by omega : ¬ k + 2 - 1 = 0)] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [div_eq_mul_inv]

private lemma sum_lagrange_stirlingSecondLevel_aux {s : ℕ} (hs : 1 ≤ s) (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
      (stirlingSecondLevel s n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    rw [lagrange_zero_sum_eq_ite hs k]
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by nlinarith : (n + 1) * s ≠ 0),
        zero_div, stirlingSecondLevel_succ_zero, Nat.cast_zero]
    | succ k =>
      have hstep :
          ∑ j ∈ Finset.range (k + 2),
              (j : ℚ) ^ ((n + 1) * s) /
                ∏ i ∈ (Finset.range (k + 2)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) -
            ((k + 1 : ℕ) : ℚ) ^ s *
              ∑ j ∈ Finset.range (k + 2),
                (j : ℚ) ^ (n * s) /
                  ∏ i ∈ (Finset.range (k + 2)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
            ∑ j ∈ Finset.range (k + 1),
              (j : ℚ) ^ (n * s) /
                ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ _ (k + 1)]
        have hlast :
            ((k + 1 : ℕ) : ℚ) ^ ((n + 1) * s) /
                ∏ i ∈ (Finset.range (k + 2)).erase (k + 1),
                  (((k + 1 : ℕ) : ℚ) ^ s - (i : ℚ) ^ s) -
              ((k + 1 : ℕ) : ℚ) ^ s *
                (((k + 1 : ℕ) : ℚ) ^ (n * s) /
                  ∏ i ∈ (Finset.range (k + 2)).erase (k + 1),
                    (((k + 1 : ℕ) : ℚ) ^ s - (i : ℚ) ^ s)) = 0 := by
          rw [add_mul, one_mul, pow_add]
          ring
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k + 1 := Finset.mem_range.mp hj
        have hmem : k + 1 ∈ (Finset.range (k + 2)).erase j :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have herase : ((Finset.range (k + 2)).erase j).erase (k + 1) =
            (Finset.range (k + 1)).erase j := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
        have hprod :
            ∏ i ∈ (Finset.range (k + 2)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
              ((j : ℚ) ^ s - ((k + 1 : ℕ) : ℚ) ^ s) *
                ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) := by
          rw [← Finset.mul_prod_erase _ _ hmem, herase]
        have hdiff_ne : (j : ℚ) ^ s - ((k + 1 : ℕ) : ℚ) ^ s ≠ 0 := by
          intro h0
          have heqN : j ^ s = (k + 1) ^ s := by exact_mod_cast sub_eq_zero.mp h0
          have := Nat.pow_left_injective (by omega : s ≠ 0) heqN
          omega
        rw [hprod]
        have hpow : (j : ℚ) ^ ((n + 1) * s) = (j : ℚ) ^ (n * s) * (j : ℚ) ^ s := by
          rw [add_mul, one_mul, pow_add]
        rw [hpow]
        field_simp [hdiff_ne]
      rw [ih k, ih (k + 1)] at hstep
      rw [stirlingSecondLevel_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      push_cast at hstep ⊢
      linarith

/-- For $s \ge 1$ and $n \ge 1$,
$\sum_{j=1}^k \frac{j^{ns}}{\prod_{i=0, i \ne j}^k (j^s - i^s)} = \genfrac{\{}{\}}{0pt}{}{n}{k}_s$
(extending `ex:10` to all $n \ge 1$). -/
theorem sum_Icc_div_prod_erase_eq_stirlingSecondLevel {s : ℕ} (hs : 1 ≤ s) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k,
        (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
      (stirlingSecondLevel s n k : ℚ) := by
  have h := sum_lagrange_stirlingSecondLevel_aux hs n k
  rw [Finset.sum_range_succ'] at h
  have hzero : ((0 : ℕ) : ℚ) ^ (n * s) = 0 := by
    rw [Nat.cast_zero, zero_pow (by nlinarith : n * s ≠ 0)]
  rw [hzero, zero_div, add_zero] at h
  have hIcc : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, hm, hmj⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  exact h

/-- Explicit finite-difference formula `ex:10` for higher-level Stirling numbers of the second
kind: for $s \ge 1$ and $1 \le k \le n$,
$\genfrac{\{}{\}}{0pt}{}{n}{k}_s =
\sum_{j=1}^k \frac{j^{ns}}{\prod_{i=0, i \ne j}^k (j^s - i^s)}$. -/
theorem stirlingSecondLevel_eq_sum_div_prod {s : ℕ} (hs : 1 ≤ s) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (stirlingSecondLevel s n k : ℚ) =
      ∑ j ∈ Finset.Icc 1 k,
        (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) :=
  (sum_Icc_div_prod_erase_eq_stirlingSecondLevel hs (hk.trans hkn) k).symm

/-- Sub-diagonal vanishing helper (Section 2, proof of Theorem `th:200`):
for $s \ge 1$ and $1 \le n \le k - 1$,
$\sum_{j=1}^k \frac{j^{ns}}{\prod_{i=0, i \ne j}^k (j^s - i^s)} = 0$. -/
theorem sum_Icc_pow_div_prod_erase_eq_zero {s : ℕ} (hs : 1 ≤ s) {n k : ℕ} (hn : 1 ≤ n)
    (hnk : n < k) :
    ∑ j ∈ Finset.Icc 1 k,
        (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) = 0 := by
  rw [sum_Icc_div_prod_erase_eq_stirlingSecondLevel hs hn k,
    stirlingSecondLevel_eq_zero_of_lt hnk, Nat.cast_zero]

/-- Constant-term helper (Section 2, proof of Theorem `th:200`):
for $s \ge 1$ and $k \ge 1$,
$\sum_{j=1}^k \frac{1}{\prod_{i=0, i \ne j}^k (j^s - i^s)} = \frac{(-1)^{k - 1}}{(k!)^s}$. -/
theorem sum_Icc_one_div_prod_erase_eq {s : ℕ} (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k,
        (1 : ℚ) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
      (-1 : ℚ) ^ (k - 1) / ((k.factorial : ℚ) ^ s) := by
  cases k with
  | zero => omega
  | succ k' =>
    have h := sum_lagrange_stirlingSecondLevel_aux hs 0 (k' + 1)
    rw [stirlingSecondLevel_zero_succ, Nat.cast_zero, Finset.sum_range_succ'] at h
    have hIcc : Finset.Icc 1 (k' + 1) = (Finset.range (k' + 1)).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, hm, hmj⟩ ↦ by omega⟩
    have hmain :
        ∑ j ∈ Finset.Icc 1 (k' + 1),
            (1 : ℚ) /
              ∏ i ∈ (Finset.range (k' + 2)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) =
          ∑ x ∈ Finset.range (k' + 1),
            ((x + 1 : ℕ) : ℚ) ^ (0 * s) /
              ∏ i ∈ (Finset.range (k' + 2)).erase (x + 1),
                (((x + 1 : ℕ) : ℚ) ^ s - (i : ℚ) ^ s) := by
      rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      simp
    have hzero_term :
        ∏ i ∈ (Finset.range (k' + 2)).erase 0, (((0 : ℕ) : ℚ) ^ s - (i : ℚ) ^ s) =
          (-1 : ℚ) ^ (k' + 1) * (((k' + 1).factorial : ℚ) ^ s) := by
      have herase : (Finset.range (k' + 2)).erase 0 =
          (Finset.range (k' + 1)).image (· + 1) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨m, hm, hmi⟩ ↦ by omega⟩
      rw [herase, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
      have hfac : ∀ m : ℕ,
          ∏ x ∈ Finset.range m, (((0 : ℕ) : ℚ) ^ s - ((x + 1 : ℕ) : ℚ) ^ s) =
            (-1 : ℚ) ^ m * ((m.factorial : ℚ) ^ s) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ, ihm, Nat.cast_zero, zero_pow (by omega : s ≠ 0), zero_sub,
            Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
          ring
      exact hfac (k' + 1)
    rw [hmain]
    have h0pow : ((0 : ℕ) : ℚ) ^ (0 * s) = 1 := by simp
    rw [h0pow, hzero_term] at h
    have hfac0 : ((k' + 1).factorial : ℚ) ^ s ≠ 0 := by positivity
    have hpow0 : (-1 : ℚ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [add_eq_zero_iff_eq_neg] at h
    rw [h, Nat.add_sub_cancel, pow_succ (-1 : ℚ) k']
    field_simp [hfac0, hpow0]
    rw [← pow_mul, mul_comm k' 2, pow_mul, neg_one_sq, one_pow]

/-- Denominator factorial identity `ex:20`: for $j \le k$,
$(k - j)! \, j! = (-1)^{k - j} \prod_{i=0, i \ne j}^k (j - i)$. -/
theorem prod_range_erase_nat_sub {k j : ℕ} (hjk : j ≤ k) :
    ((k - j).factorial * j.factorial : ℤ) =
      (-1 : ℤ) ^ (k - j) *
        ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℤ) - (i : ℤ)) := by
  have hsplit : (Finset.range (k + 1)).erase j = Finset.range j ∪ Finset.Icc (j + 1) k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Icc (j + 1) k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Icc] at hi2
    omega
  have hleft : ∏ i ∈ Finset.range j, ((j : ℤ) - (i : ℤ)) = (j.factorial : ℤ) := by
    clear hjk hsplit hdisj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, Nat.factorial_succ]
      have hcongr :
          ∏ x ∈ Finset.range j, (((j + 1 : ℕ) : ℤ) - ((x + 1 : ℕ) : ℤ)) =
            ∏ x ∈ Finset.range j, ((j : ℤ) - (x : ℤ)) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        push_cast; ring
      rw [hcongr, ih]
      push_cast; ring
  have hright :
      ∏ i ∈ Finset.Icc (j + 1) k, ((j : ℤ) - (i : ℤ)) =
        (-1 : ℤ) ^ (k - j) * ((k - j).factorial : ℤ) := by
    have hbij :
        ∏ i ∈ Finset.Icc (j + 1) k, ((j : ℤ) - (i : ℤ)) =
          ∏ x ∈ Finset.range (k - j), -((x + 1 : ℕ) : ℤ) := by
      refine Finset.prod_bij (fun i _ ↦ i - (j + 1)) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun x hx ↦ ⟨x + j + 1, by rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega,
          by omega⟩)
        (fun i hi ↦ ?_)
      · rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_Icc] at hi
        push_cast
        rw [Nat.cast_sub (by omega : j + 1 ≤ i)]
        push_cast
        ring
    rw [hbij]
    clear hsplit hdisj hleft hbij
    induction (k - j) with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, pow_succ]
      push_cast; ring
  rw [hsplit, Finset.prod_union hdisj, hleft, hright]
  have hsq : (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ (k - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((k - j).factorial * j.factorial : ℤ)
      = 1 * ((j.factorial : ℤ) * ((k - j).factorial : ℤ)) := by ring
    _ = ((-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ (k - j)) *
          ((j.factorial : ℤ) * ((k - j).factorial : ℤ)) := by rw [hsq]
    _ = (-1 : ℤ) ^ (k - j) *
          ((j.factorial : ℤ) * ((-1 : ℤ) ^ (k - j) * ((k - j).factorial : ℤ))) := by ring

private lemma prod_range_erase_sub_eq {K : Type*} [Field K] [CharZero K] {k j : ℕ} (hjk : j ≤ k) :
    ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : K) - (i : K)) =
      (-1 : K) ^ (k - j) * ((k - j).factorial : K) * (j.factorial : K) := by
  have hz : (-1 : K) ^ (k - j) *
      ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : K) - (i : K)) =
      (((k - j).factorial * j.factorial : ℤ) : K) := by
    exact_mod_cast (prod_range_erase_nat_sub hjk).symm
  have hpow : (-1 : K) ^ (k - j) * (-1 : K) ^ (k - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : K) - (i : K))
      = (-1 : K) ^ (k - j) * ((-1 : K) ^ (k - j) *
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : K) - (i : K))) := by
        rw [← mul_assoc, hpow, one_mul]
    _ = (-1 : K) ^ (k - j) * (((k - j).factorial * j.factorial : ℤ) : K) := by rw [hz]
    _ = (-1 : K) ^ (k - j) * ((k - j).factorial : K) * (j.factorial : K) := by
        push_cast; ring

/-- Classical explicit formula `ex:30` for Stirling numbers of the second kind ($1 \le k \le n$):
$\genfrac{\{}{\}}{0pt}{}{n}{k} = \frac{1}{k!} \sum_{j=1}^k (-1)^{k - j} \binom{k}{k - j} j^n$. -/
theorem stirlingSecond_eq_sum_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.stirlingSecond n k : ℚ) =
      (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - j) * ((k.choose (k - j) : ℚ) * (j : ℚ) ^ n) := by
  rw [← stirlingSecondLevel_one_left,
    stirlingSecondLevel_eq_sum_div_prod (by decide : 1 ≤ 1) hk hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hch : (k.choose (k - j) : ℚ) * ((k - j).factorial : ℚ) * (j.factorial : ℚ) =
      (k.factorial : ℚ) := by
    have hsub : k - (k - j) = j := Nat.sub_sub_self hjk
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k j)
    rw [hsub] at this
    exact_mod_cast this
  have hfac1 : ((k - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacK : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℚ) ^ (k - j) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp_rw [pow_one]
  rw [mul_one, prod_range_erase_sub_eq hjk]
  have hch0 : (k.choose (k - j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le k j)).ne'
  have hpow : (-1 : ℚ) ^ ((k - j) * 2) = 1 := by
    rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [hch0, hfac1, hfac2, hfacK, hsign]
  rw [← hch]
  ring_nf
  rw [hpow]
  ring

/-- Explicit formula `ex:32` for level-$2$ Stirling numbers of the second kind ($1 \le k \le n$):
$\genfrac{\{}{\}}{0pt}{}{n}{k}_2 = \frac{2}{(2k)!} \sum_{j=1}^k (-1)^{k - j} \binom{2k}{k - j}
j^{2n}$. -/
theorem stirlingSecondLevel_two_eq_sum_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (stirlingSecondLevel 2 n k : ℚ) =
      (2 / ((2 * k).factorial : ℚ)) *
        ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - j) * (((2 * k).choose (k - j) : ℚ) * (j : ℚ) ^ (2 * n)) := by
  rw [stirlingSecondLevel_two_eq_centralFactorialSecond, centralFactorialSecond_def, ← one_div]
  have hsplit : Finset.range (2 * k + 1) =
      Finset.range k ∪ insert k (Finset.Icc (k + 1) (2 * k)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range k) (insert k (Finset.Icc (k + 1) (2 * k))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    simp only [Finset.mem_insert, Finset.mem_Icc] at hi2
    omega
  have hnotmem : k ∉ Finset.Icc (k + 1) (2 * k) := by simp
  have hmid :
      (-1 : ℚ) ^ (2 * k - k) * ((2 * k).choose k : ℚ) *
          ((k : ℚ) - (2 * k : ℕ) / 2) ^ (2 * n) = 0 := by
    have h0 : (k : ℚ) - ((2 * k : ℕ) : ℚ) / 2 = 0 := by push_cast; ring
    rw [h0, zero_pow (by omega : 2 * n ≠ 0), mul_zero]
  have hleft :
      ∑ i ∈ Finset.range k,
          (-1 : ℚ) ^ (2 * k - i) * ((2 * k).choose i : ℚ) *
            ((i : ℚ) - ((2 * k : ℕ) : ℚ) / 2) ^ (2 * n) =
        ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - j) * (((2 * k).choose (k - j) : ℚ) * (j : ℚ) ^ (2 * n)) := by
    refine Finset.sum_bij (fun i _ ↦ k - i) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun j hj ↦ ⟨k - j, by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr (by omega)
    · rw [Finset.mem_range] at ha hb; omega
    · rw [Finset.mem_range] at hi
      have hsign : (-1 : ℚ) ^ (2 * k - i) = (-1 : ℚ) ^ i := by
        have h1 : 2 * k - i = i + 2 * (k - i) := by omega
        rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      have hbase :
          ((i : ℚ) - ((2 * k : ℕ) : ℚ) / 2) ^ (2 * n) = ((k - i : ℕ) : ℚ) ^ (2 * n) := by
        rw [Nat.cast_sub hi.le, pow_mul, pow_mul, show ((i : ℚ) - ((2 * k : ℕ) : ℚ) / 2) ^ 2 =
          ((k : ℚ) - (i : ℚ)) ^ 2 by push_cast; ring]
      rw [Nat.sub_sub_self hi.le, hsign, hbase, mul_assoc]
  have hright :
      ∑ i ∈ Finset.Icc (k + 1) (2 * k),
          (-1 : ℚ) ^ (2 * k - i) * ((2 * k).choose i : ℚ) *
            ((i : ℚ) - ((2 * k : ℕ) : ℚ) / 2) ^ (2 * n) =
        ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - j) * (((2 * k).choose (k - j) : ℚ) * (j : ℚ) ^ (2 * n)) := by
    refine Finset.sum_bij (fun i _ ↦ i - k) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun j hj ↦ ⟨k + j, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_Icc] at hi
      have hpow : 2 * k - i = k - (i - k) := by omega
      have hch : (2 * k).choose i = (2 * k).choose (k - (i - k)) := by
        rw [← hpow, Nat.choose_symm (by omega)]
      have hbase : (i : ℚ) - ((2 * k : ℕ) : ℚ) / 2 = ((i - k : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hpow, ← hch, hbase, mul_assoc]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnotmem, hmid, zero_add, hleft, hright]
  ring

/-- Counterexample showing the $s = 2$ binomial formula does not extend to $s = 3$ (line 172):
at $n = k = 2$, $\genfrac{\{}{\}}{0pt}{}{2}{2}_3 = 1 \ne \frac{29}{120}$. -/
theorem stirlingSecondLevel_three_ne_binomial_formula :
    (stirlingSecondLevel 3 2 2 : ℚ) ≠
      (3 / ((3 * 2).factorial : ℚ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          (-1 : ℚ) ^ (2 - j) * (((3 * 2).choose (2 - j) : ℚ) * (j : ℚ) ^ (3 * 2)) := by
  have hlhs : (stirlingSecondLevel 3 2 2 : ℚ) = 1 := by simp
  have hrhs :
      (3 / ((3 * 2).factorial : ℚ)) *
          ∑ j ∈ Finset.Icc (1 : ℕ) 2,
            (-1 : ℚ) ^ (2 - j) * (((3 * 2).choose (2 - j) : ℚ) * (j : ℚ) ^ (3 * 2)) =
        29 / 120 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by rfl, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
  rw [hlhs, hrhs]
  norm_num

/-- Theorem `th:100` (lines 178–185): for $s \ge 1$ and $2 \le k \le n$,
$\genfrac{\{}{\}}{0pt}{}{n}{k}_s =
\sum_{j=1}^{k - 1} \frac{j^{(k - 1)s}(j^{(n - k + 1)s} - k^{(n - k + 1)s})}
{\prod_{i=0, i \ne j}^k (j^s - i^s)}$. -/
theorem stirlingSecondLevel_eq_sum_sub {s : ℕ} (hs : 1 ≤ s) {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) :
    (stirlingSecondLevel s n k : ℚ) =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℚ) ^ ((k - 1) * s) *
            ((j : ℚ) ^ ((n - k + 1) * s) - (k : ℚ) ^ ((n - k + 1) * s)) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) := by
  rw [stirlingSecondLevel_eq_sum_div_prod hs (by omega : 1 ≤ k) hkn]
  have hvan :
      (k : ℚ) ^ ((n - k + 1) * s) *
          ∑ j ∈ Finset.Icc 1 k,
            (j : ℚ) ^ ((k - 1) * s) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) = 0 := by
    rw [sum_Icc_pow_div_prod_erase_eq_zero hs (by omega : 1 ≤ k - 1) (by omega : k - 1 < k),
      mul_zero]
  have hsub := sub_zero
    (∑ j ∈ Finset.Icc 1 k,
      (j : ℚ) ^ (n * s) /
        ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s))
  rw [← hsub, ← hvan, Finset.mul_sum]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
  rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
  have hk_exp : (k - 1) * s + (n - k + 1) * s = n * s := by
    rw [← add_mul, show k - 1 + (n - k + 1) = n by omega]
  have hk_term :
      (k : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase k, ((k : ℚ) ^ s - (i : ℚ) ^ s) -
        (k : ℚ) ^ ((n - k + 1) * s) *
          ((k : ℚ) ^ ((k - 1) * s) /
            ∏ i ∈ (Finset.range (k + 1)).erase k, ((k : ℚ) ^ s - (i : ℚ) ^ s)) = 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm ((k : ℚ) ^ ((n - k + 1) * s)),
      ← pow_add, hk_exp, sub_self]
  rw [add_sub_add_comm, hk_term, zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_exp : (j : ℚ) ^ (n * s) = (j : ℚ) ^ ((k - 1) * s) * (j : ℚ) ^ ((n - k + 1) * s) := by
    rw [← pow_add, hk_exp]
  rw [hj_exp]
  ring

/-- Remark (line 191): for every $k \ge 2$, $\sum_{j=1}^k (-1)^j \binom{k}{j} j^{k - 1} = 0$. -/
theorem sum_neg_one_pow_choose_mul_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j : ℤ) ^ (k - 1) = 0 := by
  suffices hQ :
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ (k - 1) = 0 by
    exact_mod_cast hQ
  have h0 := sum_Icc_pow_div_prod_erase_eq_zero (by decide : 1 ≤ 1) (by omega : 1 ≤ k - 1)
    (by omega : k - 1 < k)
  have hmul := congrArg (((-1 : ℚ) ^ k * (k.factorial : ℚ)) * ·) h0
  rw [mul_zero, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hch : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfac1 : ((k - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℚ) ^ (k - j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowk : (-1 : ℚ) ^ k = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  simp_rw [pow_one]
  rw [mul_one, prod_range_erase_sub_eq hjk, hpowk, ← hch]
  field_simp [hfac1, hfac2, hsign]

/-! ### Ordinary generating function (line 197) -/


/-- Formal ordinary generating power series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_s X^n =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_s X^n \in R\llbracket X \rrbracket$. -/
def stirlingSecondLevelOGF (s k : ℕ) (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (stirlingSecondLevel s n k : R)

/-- Unfolding identity for `stirlingSecondLevelOGF`. -/
theorem stirlingSecondLevelOGF_def (s k : ℕ) (R : Type*) [Semiring R] :
    stirlingSecondLevelOGF s k R =
      PowerSeries.mk fun n ↦ (stirlingSecondLevel s n k : R) :=
  rfl

@[simp, grind =]
theorem coeff_stirlingSecondLevelOGF (s k : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (stirlingSecondLevelOGF s k R) = (stirlingSecondLevel s n k : R) :=
  coeff_mk _ _

/-- Formal OGF product identity (line 197):
$\bigl(\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_s X^n\bigr)
\prod_{j=1}^k (1 - j^s X) = X^k$ over any commutative ring $R$. -/
theorem stirlingSecondLevelOGF_mul_prod_eq_X_pow (s k : ℕ) (R : Type*) [CommRing R] :
    stirlingSecondLevelOGF s k R *
        ∏ j ∈ Finset.Icc 1 k, (1 - PowerSeries.C ((j ^ s : ℕ) : R) * PowerSeries.X) =
      (PowerSeries.X : R⟦X⟧) ^ k := by
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, mul_one, pow_zero]
    ext n
    cases n <;> simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hstep :
        stirlingSecondLevelOGF s (k + 1) R *
            (1 - PowerSeries.C (((k + 1) ^ s : ℕ) : R) * PowerSeries.X) =
          PowerSeries.X * stirlingSecondLevelOGF s k R := by
      ext n
      rw [mul_sub, mul_one, mul_left_comm _ (PowerSeries.C _) PowerSeries.X, ← mul_assoc, map_sub]
      cases n with
      | zero => simp [coeff_zero_mul_X]
      | succ n =>
        rw [coeff_succ_mul_X, coeff_C_mul, coeff_succ_X_mul, coeff_stirlingSecondLevelOGF,
          coeff_stirlingSecondLevelOGF, coeff_stirlingSecondLevelOGF,
          stirlingSecondLevel_succ_succ, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]
    calc stirlingSecondLevelOGF s (k + 1) R *
            ∏ j ∈ Finset.Icc 1 (k + 1), (1 - PowerSeries.C ((j ^ s : ℕ) : R) * PowerSeries.X)
        = (stirlingSecondLevelOGF s (k + 1) R *
              (1 - PowerSeries.C (((k + 1) ^ s : ℕ) : R) * PowerSeries.X)) *
            ∏ j ∈ Finset.Icc 1 k, (1 - PowerSeries.C ((j ^ s : ℕ) : R) * PowerSeries.X) := by
          rw [hsplit, Finset.prod_insert hnotmem, mul_assoc]
      _ = (PowerSeries.X * stirlingSecondLevelOGF s k R) *
            ∏ j ∈ Finset.Icc 1 k, (1 - PowerSeries.C ((j ^ s : ℕ) : R) * PowerSeries.X) := by
          rw [hstep]
      _ = (PowerSeries.X : R⟦X⟧) ^ (k + 1) := by
          rw [mul_assoc, ih, pow_succ']

/-- Explicit formal OGF identity (line 197):
$\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_s X^n =
X^k \prod_{j=1}^k \frac{1}{1 - j^s X}$ over any commutative ring $R$. -/
theorem stirlingSecondLevelOGF_eq_X_pow_mul_prod (s k : ℕ) (R : Type*) [CommRing R] :
    stirlingSecondLevelOGF s k R =
      (PowerSeries.X : R⟦X⟧) ^ k *
        ∏ j ∈ Finset.Icc 1 k,
          PowerSeries.rescale ((j ^ s : ℕ) : R) (PowerSeries.invOneSubPow R 1).val := by
  have hunit : ∀ c : R,
      PowerSeries.rescale c (PowerSeries.invOneSubPow R 1).val *
          (1 - PowerSeries.C c * PowerSeries.X) = 1 := fun c ↦ by
    have h1 : (1 - PowerSeries.C c * PowerSeries.X : R⟦X⟧) =
        PowerSeries.rescale c ((1 - PowerSeries.X) ^ 1) := by
      simp [map_sub, map_one, PowerSeries.rescale_X]
    rw [h1, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow R 1, ← map_mul, Units.val_inv, map_one]
  have hmul :
      (∏ j ∈ Finset.Icc 1 k,
          PowerSeries.rescale ((j ^ s : ℕ) : R) (PowerSeries.invOneSubPow R 1).val) *
        (∏ j ∈ Finset.Icc 1 k, (1 - PowerSeries.C ((j ^ s : ℕ) : R) * PowerSeries.X)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ hunit ((j ^ s : ℕ) : R)
  have h := congrArg
    (· * ∏ j ∈ Finset.Icc 1 k,
      PowerSeries.rescale ((j ^ s : ℕ) : R) (PowerSeries.invOneSubPow R 1).val)
    (stirlingSecondLevelOGF_mul_prod_eq_X_pow s k R)
  rw [mul_assoc, mul_comm (∏ j ∈ Finset.Icc 1 k, (1 - _)), hmul, mul_one] at h
  exact h


private lemma stirlingSecondLevel_succ_succ_eq_sum (s n k : ℕ) :
    stirlingSecondLevel s (n + 1) (k + 1) =
      ∑ r ∈ Finset.range (n + 1),
        stirlingSecondLevel s r k * ((k + 1) ^ s) ^ (n - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      stirlingSecondLevel_succ_succ, ih, add_comm (stirlingSecondLevel s (n + 1) k)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ']
    ring

private lemma hasSum_stirlingSecondLevel_pow_of_forall {s k : ℕ} {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc 1 k, |x| * ((j ^ s : ℕ) : ℝ) < 1) :
    HasSum (fun n : ℕ ↦ (stirlingSecondLevel s n k : ℝ) * x ^ n)
      (x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - ((j ^ s : ℕ) : ℝ) * x)) := by
  induction k generalizing x with
  | zero =>
    rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, pow_zero, div_one]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    have hx_sub : ∀ j ∈ Finset.Icc 1 k, |x| * ((j ^ s : ℕ) : ℝ) < 1 := fun j hj ↦
      hx j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans
        (Nat.le_succ k)⟩)
    have hx_top : ‖(((k + 1) ^ s : ℕ) : ℝ) * x‖ < 1 := by
      have h1 := hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
      exact h1
    have hf_abs : HasSum (fun n : ℕ ↦ (stirlingSecondLevel s n k : ℝ) * |x| ^ n)
        (|x| ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - ((j ^ s : ℕ) : ℝ) * |x|)) := by
      refine ih fun j hj ↦ ?_
      rw [abs_abs]
      exact hx_sub j hj
    have hf_norm : Summable (fun n : ℕ ↦ ‖(stirlingSecondLevel s n k : ℝ) * x ^ n‖) := by
      refine hf_abs.summable.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (stirlingSecondLevel s n k)), abs_pow]
    have hg : HasSum (fun n : ℕ ↦ (((k + 1) ^ s : ℕ) : ℝ) ^ n * x ^ n)
        ((1 - (((k + 1) ^ s : ℕ) : ℝ) * x)⁻¹) := by
      simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hx_top
    have hg_norm : Summable (fun n : ℕ ↦ ‖(((k + 1) ^ s : ℕ) : ℝ) ^ n * x ^ n‖) := by
      have htop_abs : ‖(((k + 1) ^ s : ℕ) : ℝ) * |x|‖ < 1 := by simpa using hx_top
      refine (hasSum_geometric_of_norm_lt_one htop_abs).summable.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((k + 1) ^ s)), mul_pow]
    have hprod := (hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm).mul_left x
    rw [(ih hx_sub).tsum_eq, hg.tsum_eq] at hprod
    have hprod_ne : ∏ j ∈ Finset.Icc 1 k, (1 - ((j ^ s : ℕ) : ℝ) * x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hbd := hx_sub j hj
      have hle : ((j ^ s : ℕ) : ℝ) * x ≤ |x| * ((j ^ s : ℕ) : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self x) (Nat.cast_nonneg _)
      linarith
    have hlast_ne : 1 - (((k + 1) ^ s : ℕ) : ℝ) * x ≠ 0 := by
      have hbd := hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      have hle : (((k + 1) ^ s : ℕ) : ℝ) * x ≤ |x| * (((k + 1) ^ s : ℕ) : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self x) (Nat.cast_nonneg _)
      linarith
    have hlim :
        x * ((x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - ((j ^ s : ℕ) : ℝ) * x)) *
            (1 - (((k + 1) ^ s : ℕ) : ℝ) * x)⁻¹) =
          x ^ (k + 1) / ∏ j ∈ Finset.Icc 1 (k + 1), (1 - ((j ^ s : ℕ) : ℝ) * x) := by
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), pow_succ']
      field_simp [hprod_ne, hlast_ne]
    rw [hlim] at hprod
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, stirlingSecondLevel_zero_succ, Nat.cast_zero, zero_mul,
      sub_zero]
    refine hprod.congr_fun fun n ↦ ?_
    rw [stirlingSecondLevel_succ_succ_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpowx : x ^ (n + 1) = x * (x ^ r * x ^ (n - r)) := by
      rw [← pow_add, Nat.add_sub_of_le hrn, pow_succ']
    rw [hpowx]
    push_cast
    ring

/-- Convergent ordinary generating function (line 197): for $|x| \cdot k^s < 1$,
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k}{k}_s x^{m + k} =
\frac{x^k}{\prod_{j=1}^k (1 - j^s x)}$. -/
theorem hasSum_stirlingSecondLevel_pow {s k : ℕ} {x : ℝ}
    (hx : |x| * ((k ^ s : ℕ) : ℝ) < 1) :
    HasSum (fun m : ℕ ↦ (stirlingSecondLevel s (m + k) k : ℝ) * x ^ (m + k))
      (x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - ((j ^ s : ℕ) : ℝ) * x)) := by
  have h := hasSum_stirlingSecondLevel_pow_of_forall (s := s) (k := k) (x := x) fun j hj ↦ by
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hpow : ((j ^ s : ℕ) : ℝ) ≤ ((k ^ s : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hjk s
    nlinarith [abs_nonneg x]
  rw [← hasSum_nat_add_iff' k] at h
  have hzero :
      ∑ i ∈ Finset.range k, (stirlingSecondLevel s i k : ℝ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [stirlingSecondLevel_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rwa [hzero, sub_zero] at h

/-! ### Corrected exponential generating function and multisected variation (Theorem `th:200`) -/

private lemma sum_range_stirling_prefix_eq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (g : ℕ → ℂ)
    (hg0 : g 0 = 1) :
    ∑ n ∈ Finset.range k,
        ((∑ j ∈ Finset.Icc 1 k, (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) * g n =
      -((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ s)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ']
  have htail0 :
      ∑ n ∈ Finset.range k',
          ((∑ j ∈ Finset.Icc 1 (k' + 1), (j : ℚ) ^ ((n + 1) * s) /
            ∏ i ∈ (Finset.range (k' + 2)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) *
            g (n + 1) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [sum_Icc_pow_div_prod_erase_eq_zero hs (by omega : 1 ≤ n + 1)
      (by rw [Finset.mem_range] at hn; omega)]
    simp
  have h0 : 0 * s = 0 := zero_mul s
  simp_rw [h0, pow_zero]
  rw [htail0, zero_add, sum_Icc_one_div_prod_erase_eq hs (by omega : 1 ≤ k' + 1), hg0, mul_one]
  push_cast
  rw [Nat.succ_eq_add_one, pow_succ (-1 : ℂ) k']
  ring

/-- Corrected Theorem `th:200` (complex form, line 205 with denominator starting at $i = 0$):
for $s \ge 1$, $k \ge 1$, and all $z \in \mathbb{C}$,
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k}{k}_s \frac{z^{m + k}}{(m + k)!} =
\sum_{j=1}^k \frac{e^{j^s z}}{\prod_{i=0, i \ne j}^k (j^s - i^s)} + \frac{(-1)^k}{(k!)^s}$. -/
theorem complex_hasSum_stirlingSecondLevel_div_factorial {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (z : ℂ) :
    HasSum
        (fun m : ℕ ↦
          (stirlingSecondLevel s (m + k) k : ℂ) * z ^ (m + k) /
            (((m + k).factorial : ℂ)))
        (∑ j ∈ Finset.Icc 1 k,
            Complex.exp (((j ^ s : ℕ) : ℂ) * z) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℂ) ^ s - (i : ℂ) ^ s) +
          (-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ s)) := by
  let denom (j : ℕ) : ℂ := ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℂ) ^ s - (i : ℂ) ^ s)
  have hexp : ∀ j ∈ Finset.Icc 1 k,
      HasSum (fun n : ℕ ↦ ((((j ^ s : ℕ) : ℂ) * z) ^ n / (n.factorial : ℂ)) / denom j)
        (Complex.exp (((j ^ s : ℕ) : ℂ) * z) / denom j) := fun j _ ↦ by
    simpa only [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (((j ^ s : ℕ) : ℂ) * z)).div_const (denom j)
  have hsum := hasSum_sum hexp
  have hcast : ∀ n : ℕ,
      (∑ j ∈ Finset.Icc 1 k, ((((j ^ s : ℕ) : ℂ) * z) ^ n / (n.factorial : ℂ)) / denom j) =
        ((∑ j ∈ Finset.Icc 1 k, (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) *
          (z ^ n / (n.factorial : ℂ)) := fun n ↦ by
    push_cast [denom]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm s n]
    ring
  have hsum' :
      HasSum
          (fun n : ℕ ↦
            ((∑ j ∈ Finset.Icc 1 k, (j : ℚ) ^ (n * s) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) *
              (z ^ n / (n.factorial : ℂ)))
          (∑ j ∈ Finset.Icc 1 k, Complex.exp (((j ^ s : ℕ) : ℂ) * z) / denom j) :=
    hsum.congr_fun fun n ↦ (hcast n).symm
  rw [← hasSum_nat_add_iff' k] at hsum'
  have hhead := sum_range_stirling_prefix_eq hs hk (fun n ↦ z ^ n / (n.factorial : ℂ)) (by simp)
  rw [hhead, sub_neg_eq_add] at hsum'
  refine hsum'.congr_fun fun m ↦ ?_
  rw [← Rat.cast_natCast (stirlingSecondLevel s (m + k) k),
    stirlingSecondLevel_eq_sum_div_prod hs hk (by omega : k ≤ m + k)]
  ring

/-- Corrected Theorem `th:200` (real form, line 205 with denominator starting at $i = 0$):
for $s \ge 1$, $k \ge 1$, and all $x \in \mathbb{R}$,
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k}{k}_s \frac{x^{m + k}}{(m + k)!} =
\sum_{j=1}^k \frac{e^{j^s x}}{\prod_{i=0, i \ne j}^k (j^s - i^s)} + \frac{(-1)^k}{(k!)^s}$. -/
theorem real_hasSum_stirlingSecondLevel_div_factorial {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (x : ℝ) :
    HasSum
        (fun m : ℕ ↦
          (stirlingSecondLevel s (m + k) k : ℝ) * x ^ (m + k) /
            (((m + k).factorial : ℝ)))
        (∑ j ∈ Finset.Icc 1 k,
            Real.exp (((j ^ s : ℕ) : ℝ) * x) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) ^ s - (i : ℝ) ^ s) +
          (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ s)) := by
  have hC := Complex.hasSum_re (complex_hasSum_stirlingSecondLevel_div_factorial hs hk (x : ℂ))
  refine (hC.congr_fun fun m ↦ ?_).trans_eq ?_
  · have hm :
        (stirlingSecondLevel s (m + k) k : ℂ) * (x : ℂ) ^ (m + k) /
            ((m + k).factorial : ℂ) =
          (((stirlingSecondLevel s (m + k) k : ℝ) * x ^ (m + k) /
            ((m + k).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hm, Complex.ofReal_re]
  · have hlim :
        ∑ j ∈ Finset.Icc 1 k,
            Complex.exp (((j ^ s : ℕ) : ℂ) * (x : ℂ)) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℂ) ^ s - (i : ℂ) ^ s) +
            (-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ s) =
          ((∑ j ∈ Finset.Icc 1 k,
              Real.exp (((j ^ s : ℕ) : ℝ) * x) /
                ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) ^ s - (i : ℝ) ^ s) +
              (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ s) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

/-- Remark 1 (lines 213–216): at $s = 1$, the right-hand side of corrected Theorem `th:200`
equals $(e^x - 1)^k / k!$. -/
theorem sum_exp_div_prod_erase_one_eq (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 k,
        Real.exp ((j : ℝ) * x) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (i : ℝ)) +
      (-1 : ℝ) ^ k / (k.factorial : ℝ) =
      (Real.exp x - 1) ^ k / (k.factorial : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 k,
          Real.exp ((j : ℝ) * x) /
            ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (i : ℝ)) =
        (1 / (k.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc 1 k, (Real.exp x) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hch : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hch0 : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
    have hfac1 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacK : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hexp : Real.exp ((j : ℝ) * x) = (Real.exp x) ^ j := Real.exp_nat_mul x j
    have hpow : (-1 : ℝ) ^ ((k - j) * 2) = 1 := by
      rw [mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [prod_range_erase_sub_eq hjk, hexp, ← hch]
    field_simp [hch0, hfac1, hfac2, hfacK, hsign]
    ring_nf
    rw [hpow]
  rw [hsum, sub_eq_add_neg, add_pow]
  have hr : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, mul_one, Nat.sub_zero]
  ring

private lemma hasSum_multisection_exp {s : ℕ} (hs : 1 ≤ s) (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ (n * s) / ((n * s).factorial : ℂ))
      ((1 / (s : ℂ)) *
        ∑ l ∈ Finset.range s,
          Complex.exp (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ l * w)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hζ : IsPrimitiveRoot ζ s := Complex.isPrimitiveRoot_exp s (by omega)
  have hexp : ∀ l ∈ Finset.range s,
      HasSum (fun m : ℕ ↦ (1 / (s : ℂ)) * ((ζ ^ l * w) ^ m / (m.factorial : ℂ)))
        ((1 / (s : ℂ)) * Complex.exp (ζ ^ l * w)) := fun l _ ↦ by
    simpa only [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (ζ ^ l * w)).mul_left (1 / (s : ℂ))
  have hsum := hasSum_sum hexp
  rw [← Finset.mul_sum] at hsum
  have hfilter : ∀ m : ℕ,
      (∑ l ∈ Finset.range s, (1 / (s : ℂ)) * ((ζ ^ l * w) ^ m / (m.factorial : ℂ))) =
        if s ∣ m then w ^ m / (m.factorial : ℂ) else 0 := fun m ↦ by
    rw [← Finset.mul_sum]
    have hgeom : (∑ l ∈ Finset.range s, (ζ ^ l * w) ^ m / (m.factorial : ℂ)) =
        (∑ l ∈ Finset.range s, (ζ ^ m) ^ l) * (w ^ m / (m.factorial : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l m]
      ring
    rw [hgeom]
    by_cases hsm : s ∣ m
    · simp only [hsm, ↓reduceIte]
      have hzm : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr hsm
      rw [hzm]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hs0]
    · simp only [hsm, ↓reduceIte]
      have hzm : ζ ^ m ≠ 1 := mt (hζ.pow_eq_one_iff_dvd m).mp hsm
      rw [geom_sum_eq hzm, ← pow_mul, mul_comm m s, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div, zero_mul, mul_zero]
  have hsum' :
      HasSum (fun m : ℕ ↦ if s ∣ m then w ^ m / (m.factorial : ℂ) else 0)
        ((1 / (s : ℂ)) * ∑ l ∈ Finset.range s, Complex.exp (ζ ^ l * w)) :=
    hsum.congr_fun fun m ↦ (hfilter m).symm
  have hinj : Function.Injective (fun n : ℕ ↦ n * s) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) hab
  rw [← hinj.hasSum_iff (fun m hm ↦ ?_)] at hsum'
  · refine hsum'.congr_fun fun n ↦ ?_
    simp [dvd_mul_left]
  · rw [ite_eq_right]
    intro hdvd
    apply hm
    obtain ⟨n, rfl⟩ := hdvd
    exact ⟨n, mul_comm n s⟩

/-- Corrected Remark 2 (line 221 with denominator starting at $i = 0$):
for $s \ge 1$, $k \ge 1$, and all $z \in \mathbb{C}$, with $\zeta = e^{2\pi i / s}$,
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k}{k}_s \frac{z^{(m + k) s}}{((m + k) s)!} =
\frac{1}{s} \sum_{\ell=0}^{s - 1} \sum_{j=1}^k \frac{e^{\zeta^\ell j z}}
{\prod_{i=0, i \ne j}^k (j^s - i^s)} + \frac{(-1)^k}{(k!)^s}$. -/
theorem complex_hasSum_stirlingSecondLevel_pow_mul_div_factorial {s k : ℕ} (hs : 1 ≤ s)
    (hk : 1 ≤ k) (z : ℂ) :
    HasSum
        (fun m : ℕ ↦
          (stirlingSecondLevel s (m + k) k : ℂ) * z ^ ((m + k) * s) /
            (((m + k) * s).factorial : ℂ))
        ((1 / (s : ℂ)) *
            ∑ l ∈ Finset.range s,
              ∑ j ∈ Finset.Icc 1 k,
                Complex.exp
                    (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ l * (j : ℂ) * z) /
                  ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℂ) ^ s - (i : ℂ) ^ s) +
          (-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ s)) := by
  let denom (j : ℕ) : ℂ := ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℂ) ^ s - (i : ℂ) ^ s)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hj_sum : ∀ j ∈ Finset.Icc 1 k,
      HasSum (fun n : ℕ ↦ ((j : ℂ) * z) ^ (n * s) / ((n * s).factorial : ℂ) / denom j)
        (((1 / (s : ℂ)) * ∑ l ∈ Finset.range s, Complex.exp (ζ ^ l * (j : ℂ) * z)) / denom j) :=
    fun j _ ↦ by
      have h := (hasSum_multisection_exp hs ((j : ℂ) * z)).div_const (denom j)
      simpa only [ζ, mul_assoc] using h
  have hsum := hasSum_sum hj_sum
  have hlim :
      ∑ j ∈ Finset.Icc 1 k,
          ((1 / (s : ℂ)) * ∑ l ∈ Finset.range s, Complex.exp (ζ ^ l * (j : ℂ) * z)) / denom j =
        (1 / (s : ℂ)) *
          ∑ l ∈ Finset.range s,
            ∑ j ∈ Finset.Icc 1 k, Complex.exp (ζ ^ l * (j : ℂ) * z) / denom j := by
    simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlim] at hsum
  have hcast : ∀ n : ℕ,
      (∑ j ∈ Finset.Icc 1 k, ((j : ℂ) * z) ^ (n * s) / ((n * s).factorial : ℂ) / denom j) =
        ((∑ j ∈ Finset.Icc 1 k, (j : ℚ) ^ (n * s) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) *
          (z ^ (n * s) / ((n * s).factorial : ℂ)) := fun n ↦ by
    push_cast [denom]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hsum' :
      HasSum
          (fun n : ℕ ↦
            ((∑ j ∈ Finset.Icc 1 k, (j : ℚ) ^ (n * s) /
              ∏ i ∈ (Finset.range (k + 1)).erase j, ((j : ℚ) ^ s - (i : ℚ) ^ s) : ℚ) : ℂ) *
              (z ^ (n * s) / ((n * s).factorial : ℂ)))
          ((1 / (s : ℂ)) *
            ∑ l ∈ Finset.range s,
              ∑ j ∈ Finset.Icc 1 k, Complex.exp (ζ ^ l * (j : ℂ) * z) / denom j) :=
    hsum.congr_fun fun n ↦ (hcast n).symm
  rw [← hasSum_nat_add_iff' k] at hsum'
  have hhead := sum_range_stirling_prefix_eq hs hk
    (fun n ↦ z ^ (n * s) / ((n * s).factorial : ℂ)) (by simp)
  rw [hhead, sub_neg_eq_add] at hsum'
  refine hsum'.congr_fun fun m ↦ ?_
  rw [← Rat.cast_natCast (stirlingSecondLevel s (m + k) k),
    stirlingSecondLevel_eq_sum_div_prod hs hk (by omega : k ≤ m + k)]
  ring

/-- Counterexample showing Theorem `th:200` (line 205) cannot start the denominator product at
$i = 1$ (omitting $i = 0$): at $s = 1$, $k = 2$, $x = 0$, the left-hand side series evaluates to $0$
whereas the printed right-hand side evaluates to $\frac{1}{2}$. -/
theorem tsum_stirlingSecondLevel_div_factorial_ne_printed_erase_one :
    (∑' m : ℕ,
        (stirlingSecondLevel 1 (m + 2) 2 : ℝ) * (0 : ℝ) ^ (m + 2) /
          (((m + 2).factorial : ℝ))) ≠
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          Real.exp (((j ^ 1 : ℕ) : ℝ) * 0) /
            ∏ i ∈ (Finset.Icc (1 : ℕ) 2).erase j, ((j : ℝ) ^ 1 - (i : ℝ) ^ 1) +
        (-1 : ℝ) ^ 2 / ((Nat.factorial 2 : ℝ) ^ 1) := by
  have hlhs :
      (∑' m : ℕ,
          (stirlingSecondLevel 1 (m + 2) 2 : ℝ) * (0 : ℝ) ^ (m + 2) /
            (((m + 2).factorial : ℝ))) = 0 := by
    have hterm : ∀ m : ℕ,
        (stirlingSecondLevel 1 (m + 2) 2 : ℝ) * (0 : ℝ) ^ (m + 2) /
          (((m + 2).factorial : ℝ)) = 0 := fun m ↦ by
      rw [zero_pow (by omega : m + 2 ≠ 0), mul_zero, zero_div]
    simp_rw [hterm, tsum_zero]
  have hrhs :
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          Real.exp (((j ^ 1 : ℕ) : ℝ) * 0) /
            ∏ i ∈ (Finset.Icc (1 : ℕ) 2).erase j, ((j : ℝ) ^ 1 - (i : ℝ) ^ 1) +
        (-1 : ℝ) ^ 2 / ((Nat.factorial 2 : ℝ) ^ 1) = 1 / 2 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have h1 : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
    have h2 : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
    rw [hIcc, Finset.sum_pair (by decide), h1, h2]
    norm_num [Nat.factorial]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing Remark 2 (line 221) cannot start the denominator product at $i = 1$
(omitting $i = 0$): at $s = 2$, $k = 2$, $z = 0$, the left-hand side series evaluates to $0$ whereas
the printed right-hand side evaluates to $\frac{1}{4}$. -/
theorem tsum_stirlingSecondLevel_pow_mul_div_factorial_ne_printed_erase_one :
    (∑' m : ℕ,
        (stirlingSecondLevel 2 (m + 2) 2 : ℂ) * (0 : ℂ) ^ ((m + 2) * 2) /
          (((m + 2) * 2).factorial : ℂ)) ≠
      ((1 / (2 : ℂ)) *
          ∑ l ∈ Finset.range 2,
            ∑ j ∈ Finset.Icc (1 : ℕ) 2,
              Complex.exp
                  (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ)) ^ l * (j : ℂ) * 0) /
                ∏ i ∈ (Finset.Icc (1 : ℕ) 2).erase j, ((j : ℂ) ^ 2 - (i : ℂ) ^ 2) +
        (-1 : ℂ) ^ 2 / ((Nat.factorial 2 : ℂ) ^ 2)) := by
  have hlhs :
      (∑' m : ℕ,
          (stirlingSecondLevel 2 (m + 2) 2 : ℂ) * (0 : ℂ) ^ ((m + 2) * 2) /
            (((m + 2) * 2).factorial : ℂ)) = 0 := by
    have hterm : ∀ m : ℕ,
        (stirlingSecondLevel 2 (m + 2) 2 : ℂ) * (0 : ℂ) ^ ((m + 2) * 2) /
          (((m + 2) * 2).factorial : ℂ) = 0 := fun m ↦ by
      rw [zero_pow (by omega : (m + 2) * 2 ≠ 0), mul_zero, zero_div]
    simp_rw [hterm, tsum_zero]
  have hrhs :
      ((1 / (2 : ℂ)) *
          ∑ l ∈ Finset.range 2,
            ∑ j ∈ Finset.Icc (1 : ℕ) 2,
              Complex.exp
                  (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ)) ^ l * (j : ℂ) * 0) /
                ∏ i ∈ (Finset.Icc (1 : ℕ) 2).erase j, ((j : ℂ) ^ 2 - (i : ℂ) ^ 2) +
        (-1 : ℂ) ^ 2 / ((Nat.factorial 2 : ℂ) ^ 2)) = 1 / 4 := by
    have hinner : ∀ l : ℕ,
        ∑ j ∈ Finset.Icc (1 : ℕ) 2,
            Complex.exp
                (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ)) ^ l * (j : ℂ) * 0) /
              ∏ i ∈ (Finset.Icc (1 : ℕ) 2).erase j, ((j : ℂ) ^ 2 - (i : ℂ) ^ 2) =
          (0 : ℂ) := fun l ↦ by
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      have h1 : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
      have h2 : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h1, h2]
      simp only [mul_zero, Complex.exp_zero, Finset.prod_singleton, Nat.cast_ofNat, Nat.cast_one]
      norm_num
    simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num [Nat.factorial]
  rw [hlhs, hrhs]
  norm_num

/-! ### Power series of $(2\sin(x / 2))^{2m}$ (Section 4, line 409) -/


/-- Formal power series for $2 \sin(X / 2)$ over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{\ell=0}^{\infty} \frac{(-1)^\ell}{(2\ell + 1)! \, 2^{2\ell}} X^{2\ell + 1}$. -/
def twoSinHalfSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n % 2 = 1 then
      algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n - 1)))
    else 0

/-- Unfolding identity for `twoSinHalfSeries`. -/
theorem twoSinHalfSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    twoSinHalfSeries R =
      PowerSeries.mk fun n ↦
        if n % 2 = 1 then
          algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n - 1)))
        else 0 :=
  rfl

@[simp, grind =]
theorem coeff_twoSinHalfSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (twoSinHalfSeries R) =
      if n % 2 = 1 then
        algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n - 1)))
      else 0 :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_twoSinHalfSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (twoSinHalfSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_twoSinHalfSeries]
  simp

@[simp]
theorem map_twoSinHalfSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) :
    PowerSeries.map f (twoSinHalfSeries R) = twoSinHalfSeries S := by
  ext n
  rw [coeff_map, coeff_twoSinHalfSeries, coeff_twoSinHalfSeries]
  split_ifs <;> simp

private lemma C_I_mul_twoSinHalfSeries_complex :
    PowerSeries.C Complex.I * twoSinHalfSeries ℂ =
      PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I / 2) (PowerSeries.exp ℂ) := by
  ext n
  rw [coeff_C_mul, coeff_twoSinHalfSeries, map_sub, coeff_rescale, coeff_rescale]
  simp only [coeff_exp, eq_ratCast]
  rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have heven : (l + l) % 2 ≠ 1 := by omega
    rw [ite_eq_right heven, mul_zero, show (-Complex.I / 2) ^ (l + l) = (Complex.I / 2) ^ (l + l) by
      rw [← two_mul, pow_mul, pow_mul, neg_div, neg_sq], sub_self]
  · have hodd : (2 * l + 1) % 2 = 1 := by omega
    rw [ite_eq_left hodd, show (2 * l + 1) / 2 = l by omega, Nat.add_sub_cancel]
    have hpow : (Complex.I / 2) ^ (2 * l + 1) - (-Complex.I / 2) ^ (2 * l + 1) =
        Complex.I * ((-1 : ℂ) ^ l / (2 : ℂ) ^ (2 * l)) := by
      have hneg : (-Complex.I / 2 : ℂ) = -(Complex.I / 2) := neg_div _ _
      rw [hneg, (odd_two_mul_add_one l).neg_pow, sub_neg_eq_add, ← two_mul, pow_succ', div_pow,
        pow_mul, Complex.I_sq]
      ring
    push_cast
    calc Complex.I * ((-1 : ℂ) ^ l / (((2 * l + 1).factorial : ℂ) * (2 : ℂ) ^ (2 * l)))
        = Complex.I * ((-1 : ℂ) ^ l / (2 : ℂ) ^ (2 * l)) *
            (1 / ((2 * l + 1).factorial : ℂ)) := by ring
      _ = ((Complex.I / 2) ^ (2 * l + 1) - (-Complex.I / 2) ^ (2 * l + 1)) *
            (1 / ((2 * l + 1).factorial : ℂ)) := by rw [← hpow]
      _ = (Complex.I / 2) ^ (2 * l + 1) * (1 / ((2 * l + 1).factorial : ℂ)) -
            (-Complex.I / 2) ^ (2 * l + 1) * (1 / ((2 * l + 1).factorial : ℂ)) := by ring

/-- Formal power-series identity for $(2 \sin(X / 2))^{2m}$ over any commutative
$\mathbb{Q}$-algebra $R$ (Section 4, line 409):
$(2\sin(X/2))^{2m} = \sum_{n=m}^{\infty} (-1)^{n - m} \frac{(2m)!}{(2n)!}
\genfrac{\{}{\}}{0pt}{}{n}{m}_2 X^{2n}$. -/
theorem twoSinHalfSeries_pow_two_mul (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    (twoSinHalfSeries R) ^ (2 * m) =
      PowerSeries.mk fun r ↦
        if r % 2 = 0 ∧ 2 * m ≤ r then
          algebraMap ℚ R ((-1 : ℚ) ^ (r / 2 - m) * ((2 * m).factorial : ℚ) / (r.factorial : ℚ) *
            (stirlingSecondLevel 2 (r / 2) m : ℚ))
        else 0 := by
  suffices hQ : (twoSinHalfSeries ℚ) ^ (2 * m) =
      PowerSeries.mk fun r ↦
        if r % 2 = 0 ∧ 2 * m ≤ r then
          (-1 : ℚ) ^ (r / 2 - m) * ((2 * m).factorial : ℚ) / (r.factorial : ℚ) *
            (stirlingSecondLevel 2 (r / 2) m : ℚ)
        else 0 by
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hQ
    rw [map_pow, map_twoSinHalfSeries] at hmap
    rw [hmap]
    ext r
    rw [coeff_map, coeff_mk, coeff_mk]
    split_ifs <;> simp
  have hC : (twoSinHalfSeries ℂ) ^ (2 * m) =
      PowerSeries.mk fun r ↦
        if r % 2 = 0 ∧ 2 * m ≤ r then
          (((-1 : ℚ) ^ (r / 2 - m) * ((2 * m).factorial : ℚ) / (r.factorial : ℚ) *
            (stirlingSecondLevel 2 (r / 2) m : ℚ) : ℚ) : ℂ)
        else 0 := by
    have hres_eq :
        PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) -
            PowerSeries.rescale (-Complex.I / 2) (PowerSeries.exp ℂ) =
          PowerSeries.rescale Complex.I
            (PowerSeries.rescale (algebraMap ℚ ℂ (1 / 2)) (PowerSeries.exp ℂ) -
              PowerSeries.rescale (algebraMap ℚ ℂ (-1 / 2)) (PowerSeries.exp ℂ)) := by
      ext r
      simp only [map_sub, coeff_rescale, coeff_exp, eq_ratCast]
      push_cast
      rw [← mul_assoc (Complex.I ^ r), ← mul_assoc (Complex.I ^ r), ← mul_pow, ← mul_pow,
        show Complex.I * (1 / 2 : ℂ) = Complex.I / 2 by ring,
        show Complex.I * (-1 / 2 : ℂ) = -Complex.I / 2 by ring]
    have hpow :
        (PowerSeries.C Complex.I * twoSinHalfSeries ℂ) ^ (2 * m) =
          PowerSeries.rescale Complex.I
            (((2 * m).factorial : ℂ) • PowerSeries.centralFactorialSecondSeries ℂ (2 * m)) := by
      rw [C_I_mul_twoSinHalfSeries_complex, hres_eq, ← map_pow,
        PowerSeries.exp_half_sub_exp_neg_half_pow ℂ (2 * m)]
    have hI2m : (PowerSeries.C Complex.I : ℂ⟦X⟧) ^ (2 * m) = PowerSeries.C ((-1 : ℂ) ^ m) := by
      rw [← map_pow, pow_mul, Complex.I_sq]
    rw [mul_pow, hI2m] at hpow
    ext r
    have hc := congrArg (coeff r) hpow
    rw [coeff_C_mul, coeff_rescale, coeff_smul, coeff_centralFactorialSecondSeries,
      smul_eq_mul] at hc
    rw [coeff_mk]
    have hm1 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hdiv : (2 * n) / 2 = n := by omega
      rw [← two_mul] at hc ⊢
      have hIn : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by rw [pow_mul, Complex.I_sq]
      rw [hIn] at hc
      by_cases hmn : m ≤ n
      · rw [ite_eq_left (by simp [hmn]), hdiv]
        have heq : coeff (2 * n) ((twoSinHalfSeries ℂ) ^ (2 * m)) =
            (-1 : ℂ) ^ (n - m) * ((2 * m).factorial : ℂ) / ((2 * n).factorial : ℂ) *
              (stirlingSecondLevel 2 n m : ℂ) := by
          have hn_pow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (n - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hmn]
          rw [hn_pow] at hc
          apply mul_left_cancel₀ hm1
          calc (-1 : ℂ) ^ m * coeff (2 * n) ((twoSinHalfSeries ℂ) ^ (2 * m))
              = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (n - m) *
                  (((2 * m).factorial : ℂ) *
                    (algebraMap ℚ ℂ) (centralFactorialSecond (2 * n) (2 * m) /
                      ((2 * n).factorial : ℚ))) := hc
            _ = (-1 : ℂ) ^ m *
                  ((-1 : ℂ) ^ (n - m) * ((2 * m).factorial : ℂ) / ((2 * n).factorial : ℂ) *
                    (stirlingSecondLevel 2 n m : ℂ)) := by
                  rw [eq_ratCast, ← stirlingSecondLevel_two_eq_centralFactorialSecond]
                  push_cast; ring
        rw [heq]
        push_cast; ring
      · have hlt : 2 * n < 2 * m := by omega
        rw [ite_eq_right (by omega)]
        rw [centralFactorialSecond_eq_zero_of_lt hlt, zero_div,
          map_zero, mul_zero, mul_zero, mul_eq_zero] at hc
        exact hc.resolve_left hm1
    · have hodd : ¬((2 * n + 1) % 2 = 0 ∧ 2 * m ≤ 2 * n + 1) := by omega
      rw [ite_eq_right hodd]
      rw [centralFactorialSecond_eq_zero_of_odd_add ⟨n + m, by omega⟩, zero_div, map_zero, mul_zero,
        mul_zero, mul_eq_zero] at hc
      exact hc.resolve_left hm1
  ext r
  apply Rat.cast_injective (α := ℂ)
  have hmapQ : PowerSeries.map (algebraMap ℚ ℂ) ((twoSinHalfSeries ℚ) ^ (2 * m)) =
      (twoSinHalfSeries ℂ) ^ (2 * m) := by
    rw [map_pow, map_twoSinHalfSeries]
  have hcL := congrArg (coeff r) hmapQ
  rw [coeff_map, eq_ratCast] at hcL
  have hcR := congrArg (coeff r) hC
  rw [coeff_mk] at hcR
  rw [hcL, hcR, coeff_mk]
  split_ifs <;> simp


/-- Complex power series expansion for $(2\sin(z / 2))^{2m}$ (Section 4, line 409):
for every $m \in \mathbb{N}$ and $z \in \mathbb{C}$,
$\sum_{k=0}^{\infty} (-1)^k \frac{(2m)!}{(2(k + m))!} \genfrac{\{}{\}}{0pt}{}{k + m}{m}_2
z^{2(k + m)} = (2\sin(z / 2))^{2m}$. -/
theorem complex_hasSum_two_mul_sin_half_pow_two_mul (m : ℕ) (z : ℂ) :
    HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((2 * m).factorial : ℂ) / (((2 * (k + m)).factorial : ℂ)) *
            (stirlingSecondLevel 2 (k + m) m : ℂ) * z ^ (2 * (k + m)))
        ((2 * Complex.sin (z / 2)) ^ (2 * m)) := by
  have hsin : 2 * Complex.sin (z / 2) =
      -Complex.I * (Complex.exp (Complex.I * z / 2) - Complex.exp (-Complex.I * z / 2)) := by
    rw [Complex.sin]
    have h1 : -(z / 2) * Complex.I = -Complex.I * z / 2 := by ring
    have h2 : z / 2 * Complex.I = Complex.I * z / 2 := by ring
    rw [h1, h2]
    ring
  rw [hsin, mul_pow, show (-Complex.I : ℂ) ^ (2 * m) = (-1 : ℂ) ^ m by
    rw [pow_mul, neg_sq, Complex.I_sq], sub_eq_add_neg, add_pow]
  have hexp : ∀ j ∈ Finset.range (2 * m + 1),
      HasSum
        (fun r : ℕ ↦
          (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ)) *
            ((((j : ℂ) - (m : ℂ)) * Complex.I * z) ^ r / (r.factorial : ℂ)))
        ((-1 : ℂ) ^ m * ((Complex.exp (Complex.I * z / 2)) ^ j *
          (-Complex.exp (-Complex.I * z / 2)) ^ (2 * m - j) * ((2 * m).choose j : ℂ))) := by
    intro j hj
    have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hex :
        (Complex.exp (Complex.I * z / 2)) ^ j *
            (-Complex.exp (-Complex.I * z / 2)) ^ (2 * m - j) * ((2 * m).choose j : ℂ) =
          ((-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ)) *
            Complex.exp (((j : ℂ) - (m : ℂ)) * Complex.I * z) := by
      calc (Complex.exp (Complex.I * z / 2)) ^ j *
              (-Complex.exp (-Complex.I * z / 2)) ^ (2 * m - j) * ((2 * m).choose j : ℂ)
          = (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ) *
              (Complex.exp ((j : ℂ) * (Complex.I * z / 2)) *
                Complex.exp (((2 * m - j : ℕ) : ℂ) * (-Complex.I * z / 2))) := by
            rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; ring
        _ = (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ) *
              Complex.exp ((j : ℂ) * (Complex.I * z / 2) +
                ((2 * m - j : ℕ) : ℂ) * (-Complex.I * z / 2)) := by
            rw [← Complex.exp_add]
        _ = (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ) *
              Complex.exp (((j : ℂ) - (m : ℂ)) * Complex.I * z) := by
            rw [Nat.cast_sub hjle]
            congr 2
            push_cast
            ring
    rw [hex]
    simpa only [Complex.exp_eq_exp_ℂ, ← mul_assoc] using
      ((NormedSpace.expSeries_div_hasSum_exp (((j : ℂ) - (m : ℂ)) * Complex.I * z)).mul_left
        ((-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ))).mul_left ((-1 : ℂ) ^ m)
  have hsum := hasSum_sum hexp
  rw [← Finset.mul_sum] at hsum
  have hterm : ∀ r : ℕ,
      (∑ j ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ)) *
            ((((j : ℂ) - (m : ℂ)) * Complex.I * z) ^ r / (r.factorial : ℂ))) =
        (-1 : ℂ) ^ m * Complex.I ^ r * ((2 * m).factorial : ℂ) / (r.factorial : ℂ) *
          (centralFactorialSecond r (2 * m) : ℂ) * z ^ r := fun r ↦ by
    rw [centralFactorialSecond_def]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjm : (j : ℂ) - 2 * (m : ℂ) / 2 = (j : ℂ) - (m : ℂ) := by ring
    rw [hjm, mul_pow, mul_pow]
    field_simp [hfac]
  have hsum' :
      HasSum
          (fun r : ℕ ↦
            (-1 : ℂ) ^ m * Complex.I ^ r * ((2 * m).factorial : ℂ) / (r.factorial : ℂ) *
              (centralFactorialSecond r (2 * m) : ℂ) * z ^ r)
          ((-1 : ℂ) ^ m *
            ∑ x ∈ Finset.range (2 * m + 1),
              Complex.exp (Complex.I * z / 2) ^ x *
                (-Complex.exp (-Complex.I * z / 2)) ^ (2 * m - x) * ((2 * m).choose x : ℂ)) :=
    hsum.congr_fun fun r ↦ (hterm r).symm
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + m)) := fun a b hab ↦ by
    dsimp only at hab; omega
  rw [← hinj.hasSum_iff (fun r hr ↦ ?_)] at hsum'
  · refine hsum'.congr_fun fun k ↦ ?_
    have hk : (-1 : ℂ) ^ m * Complex.I ^ (2 * (k + m)) = (-1 : ℂ) ^ k := by
      rw [pow_mul, Complex.I_sq, ← pow_add, show m + (k + m) = k + 2 * m by omega, pow_add,
        pow_mul, neg_one_sq, one_pow, mul_one]
    dsimp only [Function.comp_apply]
    rw [← Rat.cast_natCast (stirlingSecondLevel 2 (k + m) m),
      stirlingSecondLevel_two_eq_centralFactorialSecond (k + m) m, ← hk]
  · rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hlt : n + n < 2 * m := by
        by_contra hle
        apply hr
        refine ⟨n - m, ?_⟩
        dsimp only; omega
      rw [centralFactorialSecond_eq_zero_of_lt hlt, Rat.cast_zero, mul_zero, zero_mul]
    · rw [centralFactorialSecond_eq_zero_of_odd_add ⟨n + m, by omega⟩, Rat.cast_zero, mul_zero,
        zero_mul]

/-- Real power series expansion for $(2\sin(x / 2))^{2m}$ (Section 4, line 409):
for every $m \in \mathbb{N}$ and $x \in \mathbb{R}$,
$\sum_{k=0}^{\infty} (-1)^k \frac{(2m)!}{(2(k + m))!} \genfrac{\{}{\}}{0pt}{}{k + m}{m}_2
x^{2(k + m)} = (2\sin(x / 2))^{2m}$. -/
theorem real_hasSum_two_mul_sin_half_pow_two_mul (m : ℕ) (x : ℝ) :
    HasSum
        (fun k : ℕ ↦
          (-1 : ℝ) ^ k * ((2 * m).factorial : ℝ) / (((2 * (k + m)).factorial : ℝ)) *
            (stirlingSecondLevel 2 (k + m) m : ℝ) * x ^ (2 * (k + m)))
        ((2 * Real.sin (x / 2)) ^ (2 * m)) := by
  have hC := Complex.hasSum_re (complex_hasSum_two_mul_sin_half_pow_two_mul m (x : ℂ))
  refine (hC.congr_fun fun k ↦ ?_).trans_eq ?_
  · have hk :
        (-1 : ℂ) ^ k * ((2 * m).factorial : ℂ) / ((2 * (k + m)).factorial : ℂ) *
            (stirlingSecondLevel 2 (k + m) m : ℂ) * (x : ℂ) ^ (2 * (k + m)) =
          (((-1 : ℝ) ^ k * ((2 * m).factorial : ℝ) / ((2 * (k + m)).factorial : ℝ) *
            (stirlingSecondLevel 2 (k + m) m : ℝ) * x ^ (2 * (k + m)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hk, Complex.ofReal_re]
  · have hlim :
        (2 * Complex.sin ((x : ℂ) / 2)) ^ (2 * m) =
          (((2 * Real.sin (x / 2)) ^ (2 * m) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hlim, Complex.ofReal_re]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for Section 2 explicit expressions and Section 4 trigonometric series. -/
theorem exists_stirlingExpressions_witness :
    Nontrivial ℝ ∧
      (stirlingSecondLevel 2 3 2 : ℚ) = 5 ∧
      (stirlingSecondLevel 3 2 2 : ℚ) ≠
        (3 / ((3 * 2).factorial : ℚ)) *
          ∑ j ∈ Finset.Icc (1 : ℕ) 2,
            (-1 : ℚ) ^ (2 - j) * (((3 * 2).choose (2 - j) : ℚ) * (j : ℚ) ^ (3 * 2)) ∧
      ∑ j ∈ Finset.Icc 1 3, (-1 : ℤ) ^ j * ((3 : ℕ).choose j : ℤ) * (j : ℤ) ^ 2 = 0 := by
  refine ⟨inferInstance, ?_, stirlingSecondLevel_three_ne_binomial_formula,
    sum_neg_one_pow_choose_mul_pow_eq_zero (by decide : 2 ≤ 3)⟩
  rw [stirlingSecondLevel_two_eq_sum_choose (by decide) (by decide),
    show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by decide)]
  norm_num [Nat.factorial]

end Papers.arxiv_2104_09726
