module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Fadis, B. Hebri, S. Khelifa,
   "Identification of a reversible catenary system by the measure of one compartment",
   arXiv:2112.06268, https://arxiv.org/abs/2112.06268. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_06268.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic

/-!
# Preliminary Moment Relations and Outflow Identity for Catenary Systems

This module formalizes Section 2.2 of `arXiv:2112.06268`, establishing the moment recurrences,
lower-triangular vanishing, superdiagonal product formula, nonvanishing of primary-compartment
modal weights, and the environment outflow formula:

1. **Moment recurrences** (`delta_zero_initial`, `delta_first_one`, `delta_first_succ`,
   `delta_mid_succ`, `delta_last_succ`, and the bundled `delta_moment_relations`).
2. **Sub-diagonal vanishing** (`delta_eq_zero_of_sub_ge_two` for all $n > 3$, together with the
   $n > 4$ specialization `delta_eq_zero_of_four_lt`).
3. **Superdiagonal product formula and nonvanishing** (`delta_diag_eq_prod` and
   `delta_diag_ne_zero`).
4. **Mode observability and outflow balance** (`beta_first_ne_zero`, `outflow_mul_sum_div_eq_neg`,
   `sum_beta_first_div_ne_zero`, `outflow_ne_zero`, and `outflow_eq_neg_div_sum`).

## Main declarations

* `Papers.arxiv_2112_06268.delta_zero_initial`
* `Papers.arxiv_2112_06268.delta_first_one`
* `Papers.arxiv_2112_06268.delta_first_succ`
* `Papers.arxiv_2112_06268.delta_mid_succ`
* `Papers.arxiv_2112_06268.delta_last_succ`
* `Papers.arxiv_2112_06268.delta_moment_relations`
* `Papers.arxiv_2112_06268.delta_eq_zero_of_sub_ge_two`
* `Papers.arxiv_2112_06268.delta_eq_zero_of_four_lt`
* `Papers.arxiv_2112_06268.delta_diag_eq_prod`
* `Papers.arxiv_2112_06268.delta_diag_ne_zero`
* `Papers.arxiv_2112_06268.beta_first_ne_zero`
* `Papers.arxiv_2112_06268.outflow_mul_sum_div_eq_neg`
* `Papers.arxiv_2112_06268.sum_beta_first_div_ne_zero`
* `Papers.arxiv_2112_06268.outflow_ne_zero`
* `Papers.arxiv_2112_06268.outflow_eq_neg_div_sum`

## Source correspondence

* Section 2.2 of `arXiv:2112.06268` (`main.tex`, lines 184–364):
  -  (`(2.3)`–`(2.6)`): `delta_moment_relations` (`delta_zero_initial`,
    `delta_first_one`, `delta_mid_succ`, `delta_last_succ`).
  - : `delta_eq_zero_of_sub_ge_two`, `delta_eq_zero_of_four_lt`.
  - : `delta_diag_eq_prod`.
  - : `delta_diag_ne_zero`.
* Section 3.2 of `arXiv:2112.06268` (`main.tex`, line 491):
  - Environment outflow identity $k_{1e} = -a / \sum_i (\beta_i^{1*} / \lambda_i^*)$:
    `outflow_eq_neg_div_sum`.

## Formalization Notes

None. (Note: `delta_eq_zero_of_sub_ge_two` generalizes  from $n > 4$ to all $n > 3$.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_06268

/-! ### 1. Moment Identities and Recurrences -/

/-- Zeroth moments under initial bolus injection: $\Delta_0^0 = a$ and $\Delta_j^0 = 0$ for
$j > 0$. -/
theorem delta_zero_initial {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (h0 : ∑ i : Fin n, β i ⟨0, hn⟩ = a)
    (hj : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    delta lam β ⟨0, hn⟩ 0 = a ∧ ∀ j : Fin n, 0 < j.val → delta lam β j 0 = 0 := by
  refine ⟨?_, fun j hjpos ↦ ?_⟩
  · simp only [delta_apply, pow_zero, one_mul, h0]
  · simp only [delta_apply, pow_zero, one_mul, hj j hjpos]

/-- First moment at the primary compartment: $\Delta_0^1 = k_{0,0} a$. -/
theorem delta_first_one {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, by omega⟩ = a)
    (h1 : ∑ i : Fin n, β i ⟨1, by omega⟩ = 0) :
    delta lam β ⟨0, by omega⟩ 1 = k ⟨0, by omega⟩ ⟨0, by omega⟩ * a := by
  simp only [delta_apply, pow_one]
  have hsum : ∑ i : Fin n, lam i * β i ⟨0, by omega⟩ =
      ∑ i : Fin n, (k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩ +
        k ⟨1, by omega⟩ ⟨0, by omega⟩ * β i ⟨1, by omega⟩) :=
    Finset.sum_congr rfl fun i _ ↦ hm.mode_zero i
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, mul_zero,
    add_zero]

/-- Primary-compartment moment recurrence for all $l \ge 1$:
$\Delta_0^l = k_{0,0} \Delta_0^{l-1} + k_{1,0} \Delta_1^{l-1}$. -/
theorem delta_first_succ {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hn k lam β) {l : ℕ} (hl : 1 ≤ l) :
    delta lam β ⟨0, by omega⟩ l =
      k ⟨0, by omega⟩ ⟨0, by omega⟩ * delta lam β ⟨0, by omega⟩ (l - 1) +
        k ⟨1, by omega⟩ ⟨0, by omega⟩ * delta lam β ⟨1, by omega⟩ (l - 1) := by
  cases l with
  | zero => omega
  | succ l' =>
    simp only [delta_apply, Nat.add_sub_cancel]
    have hsum : ∑ i : Fin n, lam i ^ (l' + 1) * β i ⟨0, by omega⟩ =
        ∑ i : Fin n, lam i ^ l' * (k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩ +
          k ⟨1, by omega⟩ ⟨0, by omega⟩ * β i ⟨1, by omega⟩) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, mul_assoc, hm.mode_zero i]
    rw [hsum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Interior-compartment moment recurrence for all $0 < j < n - 1$ and $l \ge 1$:
$\Delta_j^l = k_{j-1,j} \Delta_{j-1}^{l-1} + k_{j,j} \Delta_j^{l-1} +
k_{j+1,j} \Delta_{j+1}^{l-1}$. -/
theorem delta_mid_succ {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (j : Fin n) (hj0 : 0 < j.val) (hj1 : j.val + 1 < n) {l : ℕ} (hl : 1 ≤ l) :
    delta lam β j l =
      k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ (l - 1) +
        k j j * delta lam β j (l - 1) +
        k ⟨j.val + 1, hj1⟩ j * delta lam β ⟨j.val + 1, hj1⟩ (l - 1) := by
  cases l with
  | zero => omega
  | succ l' =>
    simp only [delta_apply, Nat.add_sub_cancel]
    have hsum : ∑ i : Fin n, lam i ^ (l' + 1) * β i j =
        ∑ i : Fin n, lam i ^ l' * (k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ +
          k j j * β i j + k ⟨j.val + 1, hj1⟩ j * β i ⟨j.val + 1, hj1⟩) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, mul_assoc, hm.mode_mid j hj0 hj1 i]
    rw [hsum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1 <;>
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Terminal-compartment moment recurrence for all $l \ge 1$:
$\Delta_{n-1}^l = k_{n-2,n-1} \Delta_{n-2}^{l-1} + k_{n-1,n-1} \Delta_{n-1}^{l-1}$. -/
theorem delta_last_succ {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hn k lam β) {l : ℕ} (hl : 1 ≤ l) :
    delta lam β ⟨n - 1, by omega⟩ l =
      k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * delta lam β ⟨n - 2, by omega⟩ (l - 1) +
        k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * delta lam β ⟨n - 1, by omega⟩ (l - 1) := by
  cases l with
  | zero => omega
  | succ l' =>
    simp only [delta_apply, Nat.add_sub_cancel]
    have hsum : ∑ i : Fin n, lam i ^ (l' + 1) * β i ⟨n - 1, by omega⟩ =
        ∑ i : Fin n, lam i ^ l' *
          (k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 2, by omega⟩ +
            k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, mul_assoc, hm.mode_last i]
    rw [hsum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Bundled moment identities and recurrences for an $n$-compartment catenary modal system
with primary bolus injection $\sum_i \beta_i^0 = a$ and $\sum_i \beta_i^j = 0$ for $j > 0$. -/
theorem delta_moment_relations {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, by omega⟩ = a)
    (hj : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    (delta lam β ⟨0, by omega⟩ 0 = a ∧ ∀ j : Fin n, 0 < j.val → delta lam β j 0 = 0) ∧
    (delta lam β ⟨0, by omega⟩ 1 = k ⟨0, by omega⟩ ⟨0, by omega⟩ * a) ∧
    (∀ (j : Fin n) (hj0 : 0 < j.val) (hj1 : j.val + 1 < n),
      ∀ l : ℕ, 1 ≤ l → l ≤ j.val + 1 →
        delta lam β j l =
          k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ (l - 1) +
            k j j * delta lam β j (l - 1) +
            k ⟨j.val + 1, hj1⟩ j * delta lam β ⟨j.val + 1, hj1⟩ (l - 1)) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ n →
      delta lam β ⟨n - 1, by omega⟩ l =
        k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * delta lam β ⟨n - 2, by omega⟩ (l - 1) +
          k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * delta lam β ⟨n - 1, by omega⟩ (l - 1)) :=
  ⟨delta_zero_initial (by omega) h0 hj,
    delta_first_one hm h0 (hj ⟨1, by omega⟩ (by simp)),
    fun j hj0 hj1 l hl _ ↦ delta_mid_succ hm j hj0 hj1 hl,
    fun l hl _ ↦ delta_last_succ hm hl⟩

/-! ### 2. Sub-Diagonal Vanishing of $\Delta_j^l$ -/

/-- Sub-diagonal vanishing of moments for all $n > 3$: whenever $l \ge 1$ and
$l + 1 \le j.\mathrm{val}$ (equivalently $j_{\mathrm{1\text{-}based}} - l \ge 2$),
$\Delta_j^l = 0$. -/
theorem delta_eq_zero_of_sub_ge_two {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∀ l : ℕ, 1 ≤ l → ∀ j : Fin n, l + 1 ≤ j.val → delta lam β j l = 0 := by
  intro l hl
  induction l with
  | zero => omega
  | succ l' ih =>
    intro j hjl
    cases l' with
    | zero =>
      have h0 : ∀ r : Fin n, 0 < r.val → delta lam β r 0 = 0 := fun r hr ↦ by
        simp only [delta_apply, pow_zero, one_mul, hj0 r hr]
      by_cases hj1 : j.val + 1 < n
      · rw [delta_mid_succ hm j (by omega) hj1 le_rfl]
        simp only [Nat.sub_self, h0 ⟨j.val - 1, by omega⟩ (by simp; omega),
          h0 j (by omega), h0 ⟨j.val + 1, hj1⟩ (by simp), mul_zero, add_zero]
      · have hj_lt : j.val < n := j.isLt
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
        rw [hj_eq, delta_last_succ hm le_rfl]
        simp only [Nat.sub_self, h0 ⟨n - 2, by omega⟩ (by simp; omega),
          h0 ⟨n - 1, by omega⟩ (by simp; omega), mul_zero, add_zero]
    | succ l'' =>
      have hl' : 1 ≤ l'' + 1 := by omega
      have hsub : l'' + 2 - 1 = l'' + 1 := by omega
      by_cases hj1 : j.val + 1 < n
      · rw [delta_mid_succ hm j (by omega) hj1 (by omega : 1 ≤ l'' + 2), hsub]
        rw [ih hl' ⟨j.val - 1, by omega⟩ (by simp; omega), ih hl' j (by omega),
          ih hl' ⟨j.val + 1, hj1⟩ (by simp; omega)]
        ring
      · have hj_lt : j.val < n := j.isLt
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
        rw [hj_eq, delta_last_succ hm (by omega : 1 ≤ l'' + 2), hsub]
        rw [ih hl' ⟨n - 2, by omega⟩ (by simp; omega),
          ih hl' ⟨n - 1, by omega⟩ (by simp; omega)]
        ring

/-- Sub-diagonal vanishing specialized to $n > 4$, $2 \le j.\mathrm{val}$, $1 \le l \le n - 2$,
and $l + 1 \le j.\mathrm{val}$. -/
theorem delta_eq_zero_of_four_lt {n : ℕ} (hn : 4 < n) {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem (by omega) k lam β)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∀ j : Fin n, 2 ≤ j.val → ∀ l : ℕ, 1 ≤ l → l ≤ n - 2 → l + 1 ≤ j.val →
      delta lam β j l = 0 :=
  fun j _ l hl _ hjl ↦ delta_eq_zero_of_sub_ge_two hm hj0 l hl j hjl

/-! ### 3. Superdiagonal Product Formula and Nonvanishing -/

/-- Superdiagonal moment product formula: for all $1 \le l < n$,
$\Delta_l^l = a \prod_{i=0}^{l-1} k_{i, i+1}$ (in 0-based indexing). -/
theorem delta_diag_eq_prod {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, by omega⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl_lt : l < n),
      delta lam β ⟨l, hl_lt⟩ l =
        a * ∏ i : Fin l, k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  intro l hl
  induction l with
  | zero => omega
  | succ l' ih =>
    intro hl_lt
    cases l' with
    | zero =>
      have h0d := delta_zero_initial (lam := lam) (by omega) h0 hj0
      have hmid := delta_mid_succ hm ⟨1, hl_lt⟩ (by simp) (by simp; omega) le_rfl
      rw [hmid]
      have h00 : (⟨(⟨1, hl_lt⟩ : Fin n).val - 1, by simp; omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      have h20 : (⟨(⟨1, hl_lt⟩ : Fin n).val + 1, by simp; omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
      have hprod1 : ∏ i : Fin (0 + 1), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
          k ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [Fin.prod_univ_one]
        rfl
      rw [hprod1, h00, h20, Nat.sub_self, h0d.1, h0d.2 ⟨1, hl_lt⟩ (by simp),
        h0d.2 ⟨2, by omega⟩ (by simp)]
      ring
    | succ l'' =>
      have hl' : 1 ≤ l'' + 1 := by omega
      have hih := ih hl' (by omega)
      have hprod : ∏ i : Fin (l'' + 2), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
          (∏ i : Fin (l'' + 1), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) *
            k ⟨l'' + 1, by omega⟩ ⟨l'' + 2, hl_lt⟩ := by
        simp [Fin.prod_univ_castSucc]
      rw [hprod]
      by_cases hlt : l'' + 2 + 1 < n
      · rw [delta_mid_succ hm ⟨l'' + 2, hl_lt⟩ (by simp) hlt (by omega : 1 ≤ l'' + 2)]
        have hprev : (⟨(⟨l'' + 2, hl_lt⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
            ⟨l'' + 1, by omega⟩ := by
          ext; simp
        have hnext : (⟨(⟨l'' + 2, hl_lt⟩ : Fin n).val + 1, hlt⟩ : Fin n) =
            ⟨l'' + 3, by omega⟩ := by
          ext; simp
        have hsub : l'' + 2 - 1 = l'' + 1 := by omega
        rw [hprev, hnext]
        have hd1 : delta lam β ⟨l'' + 1, by omega⟩ (l'' + 2 - 1) =
            a * ∏ i : Fin (l'' + 1), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
          rw [hsub, hih]
        have hd2 : delta lam β ⟨l'' + 2, hl_lt⟩ (l'' + 2 - 1) = 0 := by
          rw [hsub]
          exact delta_eq_zero_of_sub_ge_two hm hj0 (l'' + 1) hl' ⟨l'' + 2, hl_lt⟩ (by simp)
        have hd3 : delta lam β ⟨l'' + 3, by omega⟩ (l'' + 2 - 1) = 0 := by
          rw [hsub]
          exact delta_eq_zero_of_sub_ge_two hm hj0 (l'' + 1) hl' ⟨l'' + 3, by omega⟩ (by simp)
        rw [hd1, hd2, hd3]
        ring
      · have heq : l'' + 2 = n - 1 := by omega
        have hfin_eq : (⟨l'' + 2, hl_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext heq
        conv_lhs => rw [hfin_eq]
        rw [delta_last_succ hm (by omega : 1 ≤ l'' + 2)]
        have hfin_prev : (⟨n - 2, by omega⟩ : Fin n) = ⟨l'' + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hsub : l'' + 2 - 1 = l'' + 1 := by omega
        have hd1 : delta lam β ⟨n - 2, by omega⟩ (l'' + 2 - 1) =
            a * ∏ i : Fin (l'' + 1), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
          rw [hsub, hfin_prev, hih]
        have hd2 : delta lam β ⟨n - 1, by omega⟩ (l'' + 2 - 1) = 0 := by
          rw [hsub]
          exact delta_eq_zero_of_sub_ge_two hm hj0 (l'' + 1) hl' ⟨n - 1, by omega⟩ (by simp; omega)
        have hk1 : k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ =
            k ⟨l'' + 1, by omega⟩ ⟨l'' + 2, hl_lt⟩ := by
          rw [hfin_prev, ← hfin_eq]
        rw [hd1, hd2, hk1]
        ring

/-- Nonvanishing of superdiagonal moments: for any catenary matrix with nonzero initial bolus
$a \ne 0$, every superdiagonal moment $\Delta_l^l$ ($1 \le l < n$) is nonzero. -/
theorem delta_diag_ne_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∀ l : ℕ, 1 ≤ l → ∀ hl : l < n, delta lam β ⟨l, hl⟩ l ≠ 0 := by
  have hn := hc.three_lt
  intro l hl hl_lt
  rw [delta_diag_eq_prod hm h0 hj0 l hl hl_lt]
  refine mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  have hi_lt : i.val < l := i.isLt
  exact hc.forward_ne_zero ⟨i.val, by omega⟩ (by simp; omega)

/-! ### 4. Primary-Compartment Observability and Outflow Balance -/

private lemma beta_col_zero_of_first_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hc.three_lt k lam β) {i₀ : Fin n}
    (hi₀ : β i₀ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = 0) :
    ∀ j : Fin n, β i₀ j = 0 := by
  have hn := hc.three_lt
  have hval : ∀ m : ℕ, ∀ hm_lt : m < n, β i₀ ⟨m, hm_lt⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_lt
      match m with
      | 0 => exact hi₀
      | 1 =>
        have h0 := hm.mode_zero i₀
        rw [hi₀, mul_zero, mul_zero, zero_add] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (hc.backward_ne_zero ⟨0, by omega⟩ (by omega))
      | m' + 2 =>
        let jm : Fin n := ⟨m' + 1, by omega⟩
        have hmid := hm.mode_mid jm (by simp [jm]) (by simp [jm]; omega) i₀
        have him : β i₀ ⟨m', by omega⟩ = 0 := ih m' (by omega) (by omega)
        have hij : β i₀ jm = 0 := ih (m' + 1) (by omega) (by omega)
        have hprev : (⟨jm.val - 1, by omega⟩ : Fin n) = ⟨m', by omega⟩ := by ext; simp [jm]
        have hnext : (⟨jm.val + 1, by simp [jm]; omega⟩ : Fin n) = ⟨m' + 2, hm_lt⟩ := by
          ext; simp [jm]
        rw [hprev, hnext, him, hij, mul_zero, mul_zero, mul_zero, add_zero, zero_add] at hmid
        exact (mul_eq_zero.mp hmid.symm).resolve_left
          (hc.backward_ne_zero jm (by simp [jm]; omega))
  intro j
  exact hval j.val j.isLt

/-- In a reversible catenary modal system with nonzero primary bolus $a \ne 0$, every
primary-compartment modal weight $\beta_i^0$ is nonzero. -/
theorem beta_first_ne_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∀ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ≠ 0 := by
  intro i₀ hi₀
  have hhn := hc.three_lt
  have hcol : ∀ j : Fin n, β i₀ j = 0 := beta_col_zero_of_first_zero hc hm hi₀
  let P : Polynomial ℝ := ∏ r ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (lam r))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (lam r)
  have hP_deg : P.natDegree = n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (lam r)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hP_coeff : P.coeff (n - 1) = 1 := hP_deg ▸ hP_monic.leadingCoeff
  have hvanish : ∑ l ∈ Finset.range n,
      P.coeff l * delta lam β ⟨n - 1, by omega⟩ l = 0 := by
    have hswap : ∑ l ∈ Finset.range n, P.coeff l * delta lam β ⟨n - 1, by omega⟩ l =
        ∑ i : Fin n, (∑ l ∈ Finset.range n, P.coeff l * lam i ^ l) * β i ⟨n - 1, by omega⟩ := by
      simp only [delta_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have heval : ∑ l ∈ Finset.range n, P.coeff l * lam i ^ l = P.eval (lam i) := by
      rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n)]
    rw [heval]
    by_cases hi : i = i₀
    · rw [hi, hcol ⟨n - 1, by omega⟩, mul_zero]
    · have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hroot : P.eval (lam i) = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hmem (sub_self (lam i))
      rw [hroot, zero_mul]
  have hsingle : ∑ l ∈ Finset.range n, P.coeff l * delta lam β ⟨n - 1, by omega⟩ l =
      P.coeff (n - 1) * delta lam β ⟨n - 1, by omega⟩ (n - 1) := by
    refine Finset.sum_eq_single (n - 1) (fun l hl hne ↦ ?_) (fun hnot ↦ ?_)
    · have hl_lt : l < n := Finset.mem_range.mp hl
      have hzero_d : delta lam β ⟨n - 1, by omega⟩ l = 0 := by
        rcases Nat.eq_zero_or_pos l with rfl | hlpos
        · exact (delta_zero_initial (by omega) h0 hj0).2 ⟨n - 1, by omega⟩ (by simp; omega)
        · exact delta_eq_zero_of_sub_ge_two hm hj0 l hlpos ⟨n - 1, by omega⟩ (by simp; omega)
      rw [hzero_d, mul_zero]
    · exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  rw [hsingle, hP_coeff, one_mul] at hvanish
  exact delta_diag_ne_zero hc.toIsCatenaryMatrix ha hm h0 hj0 (n - 1) (by omega) (by omega) hvanish

private lemma sum_row_catenary {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) (r : Fin n) :
    ∑ j : Fin n, k r j = if r.val = 0 then -k1e else 0 := by
  have hn := hc.three_lt
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    simp only [hr0, ↓reduceIte]
    rw [hr_eq]
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, k j0 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have h2 : 2 ≤ Int.natAbs ((j0 : ℤ) - (j : ℤ)) := by
        have h0v : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have h1v : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        dsimp [j0]; omega
      exact hc.tridiag j0 j h2
    rw [hrest, add_zero, hc.diag_zero]
    ring
  · have hrne0 : r.val ≠ 0 := by omega
    simp only [hrne0, ↓reduceIte]
    by_cases hr1 : r.val + 1 < n
    · let jm : Fin n := ⟨r.val - 1, by omega⟩
      let jp : Fin n := ⟨r.val + 1, hr1⟩
      have hm_ne : jm ≠ r := by simp [jm, Fin.ext_iff]; omega
      have hp_ne : jp ≠ r := by simp [jp, Fin.ext_iff]
      have hp_nem : jp ≠ jm := by simp [jp, jm, Fin.ext_iff]; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ r⟩),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_erase.mpr ⟨hp_nem, Finset.mem_univ jp⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase jm).erase r).erase jp, k r j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j ≠ jp := (Finset.mem_erase.mp hj).1
        have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjm : j ≠ jm :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have h2 : 2 ≤ Int.natAbs ((r : ℤ) - (j : ℤ)) := by
          have hmv : j.val ≠ r.val - 1 := fun h ↦ hjm (Fin.ext h)
          have hrv : j.val ≠ r.val := fun h ↦ hjr (Fin.ext h)
          have hpv : j.val ≠ r.val + 1 := fun h ↦ hjp (Fin.ext h)
          omega
        exact hc.tridiag r j h2
      rw [hrest, add_zero, hc.diag_mid r hrpos hr1]
      ring
    · have hr_lt : r.val < n := r.isLt
      have hr_eq : r = ⟨n - 1, by omega⟩ := Fin.ext (show r.val = n - 1 by omega)
      rw [hr_eq]
      let jl : Fin n := ⟨n - 1, by omega⟩
      let jm : Fin n := ⟨n - 2, by omega⟩
      have hml : jm ≠ jl := by simp [jm, jl, Fin.ext_iff]; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hml.symm, Finset.mem_univ jl⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase jm).erase jl, k jl j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjl : j ≠ jl := (Finset.mem_erase.mp hj).1
        have hjm : j ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h2 : 2 ≤ Int.natAbs ((jl : ℤ) - (j : ℤ)) := by
          have hlv : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
          have hmv : j.val ≠ n - 2 := fun h ↦ hjm (Fin.ext h)
          have hj_lt : j.val < n := j.isLt
          dsimp [jl]; omega
        exact hc.tridiag jl j h2
      rw [hrest, add_zero, hc.diag_last]
      ring

/-- Conservation identity for the environment outflow rate: when every eigenvalue $\lambda_i$
is nonzero, $k_{1e} \sum_i (\beta_i^0 / \lambda_i) = -a$. -/
theorem outflow_mul_sum_div_eq_neg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    k1e * (∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ / lam i) = -a := by
  have hn := hc.three_lt
  have heig := (isCatenaryModalSystem_iff_transpose_mulVec hc lam β).mp hm
  have hmode_sum : ∀ i : Fin n,
      ∑ j : Fin n, β i j = -k1e * (β i ⟨0, by omega⟩ / lam i) := by
    intro i
    have hsum1 : lam i * ∑ j : Fin n, β i j = -k1e * β i ⟨0, by omega⟩ := by
      have h1 : lam i * ∑ j : Fin n, β i j = ∑ j : Fin n, (kᵀ *ᵥ (fun r ↦ β i r)) j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congr_fun (heig i) j
        simpa only [Pi.smul_apply, smul_eq_mul] using hj.symm
      rw [h1]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have h2 : ∑ r : Fin n, ∑ j : Fin n, k r j * β i r =
          ∑ r : Fin n, (∑ j : Fin n, k r j) * β i r := by
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
      rw [h2]
      have h3 : ∑ r : Fin n, (∑ j : Fin n, k r j) * β i r =
          (∑ j : Fin n, k ⟨0, by omega⟩ j) * β i ⟨0, by omega⟩ := by
        refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun r _ hrne ↦ ?_) (fun hnot ↦ ?_)
        · have hrpos : r.val ≠ 0 := fun h ↦ hrne (Fin.ext h)
          rw [sum_row_catenary hc r]
          simp only [hrpos, ↓reduceIte, zero_mul]
        · exfalso; exact hnot (Finset.mem_univ _)
      rw [h3, sum_row_catenary hc ⟨0, by omega⟩]
      simp only [↓reduceIte]
    have hli : lam i ≠ 0 := hlam_ne i
    have hmul : lam i * (∑ j : Fin n, β i j) = lam i * (-k1e * (β i ⟨0, by omega⟩ / lam i)) := by
      rw [hsum1]
      field_simp [hli]
    exact mul_left_cancel₀ hli hmul
  have htotal : ∑ i : Fin n, ∑ j : Fin n, β i j = a := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n, β i j = ∑ j : Fin n, ∑ i : Fin n, β i j :=
      Finset.sum_comm (f := fun i j ↦ β i j)
    rw [hswap]
    have hsingle : ∑ j : Fin n, ∑ i : Fin n, β i j = ∑ i : Fin n, β i ⟨0, by omega⟩ := by
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun j _ hjne ↦ ?_) (fun hnot ↦ ?_)
      · exact hj0 j (Nat.pos_of_ne_zero fun h ↦ hjne (Fin.ext h))
      · exfalso; exact hnot (Finset.mem_univ _)
    rw [hsingle, h0]
  have hsum_all : a = -k1e * ∑ i : Fin n, β i ⟨0, by omega⟩ / lam i := by
    rw [← htotal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hmode_sum i
  linarith

/-- Nonvanishing of $\sum_i (\beta_i^0 / \lambda_i)$ whenever all eigenvalues are nonzero and
the primary bolus satisfies $a \ne 0$. -/
theorem sum_beta_first_div_ne_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ / lam i ≠ 0 := by
  intro hsum0
  have h := outflow_mul_sum_div_eq_neg hc hlam_ne hm h0 hj0
  rw [hsum0, mul_zero] at h
  exact ha (neg_eq_zero.mp h.symm)

/-- Nonvanishing of the environment outflow rate $k_{1e}$ whenever all eigenvalues are nonzero
and the primary bolus satisfies $a \ne 0$. -/
theorem outflow_ne_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    k1e ≠ 0 := by
  intro hk0
  let S : ℝ := ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ / lam i
  have h : k1e * S = -a := outflow_mul_sum_div_eq_neg hc hlam_ne hm h0 hj0
  rw [hk0, zero_mul] at h
  exact ha (neg_eq_zero.mp h.symm)

/-- Explicit formula for the environment outflow rate in terms of primary-compartment modal
parameters: $k_{1e} = -a / \sum_i (\beta_i^0 / \lambda_i)$. -/
theorem outflow_eq_neg_div_sum {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    k1e = -a / (∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ / lam i) := by
  have hne := sum_beta_first_div_ne_zero hc ha hlam_ne hm h0 hj0
  have h := outflow_mul_sum_div_eq_neg hc hlam_ne hm h0 hj0
  exact eq_div_of_mul_eq hne h

end Papers.arxiv_2112_06268
