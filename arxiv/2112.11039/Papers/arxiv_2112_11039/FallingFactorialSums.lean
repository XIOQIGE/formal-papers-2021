module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim and Dae San Kim, "A finite sum involving generalized falling
   factorial polynomials and degenerate Eulerian polynomials", arXiv:2112.11039 (v1),
   https://arxiv.org/abs/2112.11039 (DOI: 10.1142/S0218348X22401910).
   Copyright (c) 2021 Taekyun Kim, Dae San Kim. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (see CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors
   is implied.
-/

public import Papers.arxiv_2112_11039.Preliminaries

/-!
# Finite Sums Involving Generalized Falling Factorial Polynomials

Finite summation identities for generalized falling factorial polynomials $(k)_{\alpha, \lambda}$
from Section 2 of Taekyun Kim and Dae San Kim, *A finite sum involving generalized falling
factorial polynomials and degenerate Eulerian polynomials* (`arXiv:2112.11039v1`).

Building on `Papers.arxiv_2112_11039.Preliminaries`, this module establishes the weighted
double-sum identity for $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} a_k$ in terms of degenerate
Stirling numbers of the second kind, specializes it to unweighted sums ($a_k = 1$), degenerate
$\lambda$-binomial sums, shifted-row degenerate Stirling sums, and degenerate Bernoulli
polynomial differences, and evaluates geometric falling-factorial sums ($a_k = x^k$) via
degenerate Frobenius--Euler polynomials over general algebraic carriers and on $\mathbb{R}$ and
$\mathbb{C}$.

## Main declarations

- `degenerateDescFactorial_natCast_eq_sum_choose`,
  `degenerateDescFactorial_natCast_eq_sum_choose_of_le`: binomial-factorial expansion of
  $(n)_{\alpha, \lambda}$ via degenerate Stirling numbers of the second kind.
- `sum_Icc_degenerateDescFactorial_mul_eq_sum_Icc_choose`,
  `sum_Icc_degenerateDescFactorial_mul`, `sum_Icc_degenerateDescFactorial_mul_real`: weighted
  finite sum $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} a_k$ over commutative rings and on
  $\mathbb{R}$.
- `sum_Icc_degenerateDescFactorial_eq_sum_Icc_choose`, `sum_Icc_choose_eq`,
  `sum_Icc_degenerateDescFactorial_eq_choose`,
  `sum_Icc_degenerateDescFactorial_eq_choose_real`, `sum_Icc_degBinom_eq`,
  `sum_Icc_degBinom_eq_real`: hockey-stick binomial evaluation of
  $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda}$ and $\sum_{k=n}^{m} \binom{k}{n}_\lambda$.
- `sum_Icc_choose_factorial_degStirlingSecond_succ`,
  `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ`,
  `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ_real`: shifted-row degenerate
  Stirling representation of $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda}$.
- `PowerSeries.degExp_sub_one_mul_sum_Icc_degExp`,
  `PowerSeries.sum_Icc_degExp_eq_mk_degBernoulli`, `PowerSeries.sum_Icc_degExp_eq_mk_sum`,
  `sum_Icc_degenerateDescFactorial_eq_degBernoulli`,
  `sum_Icc_degenerateDescFactorial_eq_degBernoulli_real`,
  `degBernoulli_sub_div_eq_sum_degStirlingSecond`,
  `degBernoulli_sub_div_eq_sum_degStirlingSecond_real`: formal exponential telescoping and
  degenerate Bernoulli representations of $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda}$.
- `sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_Icc`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_degStirlingSecond`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_degFrobeniusEulerSeries`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_degFrobeniusEuler`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_sum`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_complex`,
  `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond`,
  `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond_complex`: geometric falling-factorial sums
  $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} x^k$ via degenerate Stirling numbers and degenerate
  Frobenius--Euler polynomials over characteristic-zero fields and on $\mathbb{C}$.
- `exists_section2_witness`: concrete non-degenerate intended-domain witness at $\lambda = 2$,
  $\alpha = 2$, $m = 3$, $x = 2$.

## Source correspondence

Source file: `main.tex` (Section 2, lines 173--311):

- `\eqref{17}` (lines 176--180): `degenerateDescFactorial_natCast_eq_sum_choose`,
  `degenerateDescFactorial_natCast_eq_sum_choose_of_le`.
- `\eqref{19}` and Theorem 1 (lines 182--195):
  `sum_Icc_degenerateDescFactorial_mul_eq_sum_Icc_choose`,
  `sum_Icc_degenerateDescFactorial_mul`, `sum_Icc_degenerateDescFactorial_mul_real`.
- `\eqref{20}` (lines 196--199): `sum_Icc_degenerateDescFactorial_eq_sum_Icc_choose`.
- `\eqref{21}` (lines 201--203): `sum_Icc_choose_eq`.
- Theorem 2 (lines 205--210): `sum_Icc_degenerateDescFactorial_eq_choose`,
  `sum_Icc_degenerateDescFactorial_eq_choose_real`.
- `\eqref{23}` (lines 215--218): `sum_Icc_degBinom_eq`, `sum_Icc_degBinom_eq_real`.
- `\eqref{26-1}` and Theorem 3 (lines 235--248):
  `sum_Icc_choose_factorial_degStirlingSecond_succ`,
  `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ`,
  `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ_real`.
- `\eqref{28}`--`\eqref{30}` and Theorem 4 (lines 259--278):
  `PowerSeries.degExp_sub_one_mul_sum_Icc_degExp`,
  `PowerSeries.sum_Icc_degExp_eq_mk_degBernoulli`, `PowerSeries.sum_Icc_degExp_eq_mk_sum`,
  `sum_Icc_degenerateDescFactorial_eq_degBernoulli`,
  `sum_Icc_degenerateDescFactorial_eq_degBernoulli_real`,
  `degBernoulli_sub_div_eq_sum_degStirlingSecond`,
  `degBernoulli_sub_div_eq_sum_degStirlingSecond_real`.
- `\eqref{31}`, `\eqref{34}`--`\eqref{35}`, and Theorem 5 (lines 280--310):
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_Icc`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_degStirlingSecond`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_degFrobeniusEulerSeries`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_degFrobeniusEuler`,
  `PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_sum`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_complex`,
  `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond`,
  `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond_complex`.
- Section 2 intended-domain witness: `exists_section2_witness`.
-/

@[expose] public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2112_11039

/-! ### Weighted falling-factorial sums and binomial-Stirling expansions -/

section WeightedFallingFactorialSums

variable {R : Type*} [CommRing R]

/-- Expansion $(n)_{\alpha, \lambda} = \sum_{k=0}^{\alpha} S_{2, \lambda}(\alpha, k)\, k!
\binom{n}{k}$ at a natural-number argument over a commutative ring $R$. -/
theorem degenerateDescFactorial_natCast_eq_sum_choose (lam : R) (α n : ℕ) :
    degenerateDescFactorial lam (n : R) α =
      ∑ k ∈ Finset.range (α + 1),
        degStirlingSecond lam α k * (k.factorial : R) * (n.choose k : R) := by
  rw [degenerateDescFactorial_eq_sum_degStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc]

/-- Extended-range expansion $(n)_{\alpha, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(\alpha, k)\,
k! \binom{n}{k}$ for $\alpha \le n$. -/
theorem degenerateDescFactorial_natCast_eq_sum_choose_of_le {α n : ℕ} (hαn : α ≤ n) (lam : R) :
    degenerateDescFactorial lam (n : R) α =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam α k * (k.factorial : R) * (n.choose k : R) := by
  rw [degenerateDescFactorial_natCast_eq_sum_choose]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hαn)) fun k _ hk ↦ ?_
  rw [degStirlingSecond_eq_zero_of_lt lam (by simp only [Finset.mem_range, not_lt] at hk; omega),
    zero_mul, zero_mul]

private lemma degenerateDescFactorial_natCast_eq_sum_Icc_one {α : ℕ} (hα : 1 ≤ α) (lam : R)
    (n : ℕ) :
    degenerateDescFactorial lam (n : R) α =
      ∑ k ∈ Finset.Icc 1 n,
        degStirlingSecond lam α k * (k.factorial : R) * (n.choose k : R) := by
  rw [degenerateDescFactorial_natCast_eq_sum_choose]
  have h1 := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left α n)))
    (f := fun k ↦ degStirlingSecond lam α k * (k.factorial : R) * (n.choose k : R)) fun k _ hk ↦ by
      rw [degStirlingSecond_eq_zero_of_lt lam
        (by simp only [Finset.mem_range, not_lt] at hk; omega), zero_mul, zero_mul]
  have h2 := Finset.sum_subset (s₁ := Finset.Icc 1 n) (s₂ := Finset.range (max α n + 1))
    (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (f := fun k ↦ degStirlingSecond lam α k * (k.factorial : R) * (n.choose k : R))
    fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hk1 hk2
      rcases hk2 with hk0 | hkn
      · obtain rfl : k = 0 := by omega
        obtain ⟨α', rfl⟩ := Nat.exists_eq_add_of_le' hα; simp
      · rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, mul_zero]
  exact h1.trans h2.symm

/-- Termwise degenerate Stirling expansion $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} a_k =
\sum_{k=\alpha}^{m} a_k \sum_{j=1}^{k} S_{2, \lambda}(\alpha, j)\, j! \binom{k}{j}$ for
$\alpha \ge 1$. -/
theorem sum_Icc_degenerateDescFactorial_mul_eq_sum_Icc_choose {α : ℕ} (hα : 1 ≤ α) (m : ℕ)
    (lam : R) (a : ℕ → R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α * a k =
      ∑ k ∈ Finset.Icc α m,
        a k * ∑ j ∈ Finset.Icc 1 k,
          degStirlingSecond lam α j * (j.factorial : R) * (k.choose j : R) :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [degenerateDescFactorial_natCast_eq_sum_Icc_one hα lam k, mul_comm]

private lemma sum_Icc_one_Icc_one_comm (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 l, f k l =
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc k n, f k l := by
  have hl : ∀ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 l, f k l =
      ∑ k ∈ Finset.Icc 1 n, if k ≤ l then f k l else 0 := fun l hl ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_filter] at hl ⊢; omega)
      fun _ _ ↦ rfl
  have hk : ∀ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc k n, f k l =
      ∑ l ∈ Finset.Icc 1 n, if k ≤ l then f k l else 0 := fun k hk ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext l; simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hl, Finset.sum_comm, ← Finset.sum_congr rfl hk]

private lemma sum_Icc_one_degenerateDescFactorial_mul {α : ℕ} (hα : 1 ≤ α) (n : ℕ) (lam : R)
    (a : ℕ → R) :
    ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial lam (l : R) α * a l =
      ∑ k ∈ Finset.Icc 1 n,
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k n, (l.choose k : R) * a l := by
  calc
    ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial lam (l : R) α * a l
        = ∑ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 l,
            degStirlingSecond lam α k * (k.factorial : R) * ((l.choose k : R) * a l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [degenerateDescFactorial_natCast_eq_sum_Icc_one hα lam l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc k n,
          degStirlingSecond lam α k * (k.factorial : R) * ((l.choose k : R) * a l) :=
      sum_Icc_one_Icc_one_comm n _
    _ = ∑ k ∈ Finset.Icc 1 n,
          degStirlingSecond lam α k * (k.factorial : R) *
            ∑ l ∈ Finset.Icc k n, (l.choose k : R) * a l :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_Icc_eq_sub_sum_Icc_one {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m) (f : ℕ → R) :
    ∑ k ∈ Finset.Icc α m, f k =
      (∑ k ∈ Finset.Icc 1 m, f k) - ∑ k ∈ Finset.Icc 1 (α - 1), f k := by
  have hunion : Finset.Icc 1 m = Finset.Icc 1 (α - 1) ∪ Finset.Icc α m := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (α - 1)) (Finset.Icc α m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Weighted finite falling-factorial sum identity over a commutative ring $R$: for
$1 \le \alpha \le m$,
$\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} a_k =
\sum_{k=1}^{m} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{m} \binom{l}{k} a_l -
\sum_{k=1}^{\alpha - 1} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{\alpha - 1} \binom{l}{k} a_l$. -/
theorem sum_Icc_degenerateDescFactorial_mul {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m) (lam : R)
    (a : ℕ → R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α * a k =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k m, (l.choose k : R) * a l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k (α - 1), (l.choose k : R) * a l := by
  rw [sum_Icc_eq_sub_sum_Icc_one hα hm, sum_Icc_one_degenerateDescFactorial_mul hα m lam a,
    sum_Icc_one_degenerateDescFactorial_mul hα (α - 1) lam a]

/-- Unweighted finite sum expansion $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} =
\sum_{k=1}^{m} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{m} \binom{l}{k} -
\sum_{k=1}^{\alpha - 1} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{\alpha - 1} \binom{l}{k}$
for $1 \le \alpha \le m$. -/
theorem sum_Icc_degenerateDescFactorial_eq_sum_Icc_choose {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k m, (l.choose k : R)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k (α - 1), (l.choose k : R) := by
  simpa using sum_Icc_degenerateDescFactorial_mul hα hm lam (fun _ ↦ (1 : R))

end WeightedFallingFactorialSums

/-- Specialization of `sum_Icc_degenerateDescFactorial_mul` to real scalars $\mathbb{R}$. -/
theorem sum_Icc_degenerateDescFactorial_mul_real {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m) (lam : ℝ)
    (a : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : ℝ) α * a k =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : ℝ) *
          ∑ l ∈ Finset.Icc k m, (l.choose k : ℝ) * a l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : ℝ) *
          ∑ l ∈ Finset.Icc k (α - 1), (l.choose k : ℝ) * a l :=
  sum_Icc_degenerateDescFactorial_mul hα hm lam a

/-! ### Unweighted falling-factorial sums, hockey-stick evaluation, and degenerate binomial sums -/

/-- Upper-index hockey-stick identity $\sum_{l=k}^{m} \binom{l}{k} = \binom{m + 1}{k + 1}$ for
$k \le m$. -/
theorem sum_Icc_choose_eq {k m : ℕ} (hkm : k ≤ m) :
    ∑ l ∈ Finset.Icc k m, l.choose k = (m + 1).choose (k + 1) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih, add_comm, ← Nat.choose_succ_succ]

section UnweightedFallingFactorialSums

variable {R : Type*} [CommRing R]

/-- Closed binomial-Stirling formula $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} =
\sum_{k=1}^{m} S_{2, \lambda}(\alpha, k)\, k! \binom{m + 1}{k + 1} -
\sum_{k=1}^{\alpha - 1} S_{2, \lambda}(\alpha, k)\, k! \binom{\alpha}{k + 1}$ for
$1 \le \alpha \le m$. -/
theorem sum_Icc_degenerateDescFactorial_eq_choose {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : R) * ((m + 1).choose (k + 1) : R)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : R) * (α.choose (k + 1) : R) := by
  rw [sum_Icc_degenerateDescFactorial_eq_sum_Icc_choose hα hm lam]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← Nat.cast_sum, sum_Icc_choose_eq (Finset.mem_Icc.mp hk).2]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← Nat.cast_sum, sum_Icc_choose_eq (Finset.mem_Icc.mp hk).2, Nat.sub_add_cancel hα]

/-- Shifted-row degenerate Stirling summation identity for $\alpha \ge 1$ and $m \in \mathbb{N}$:
$\sum_{j=1}^{m} \binom{m}{j} (j - 1)!\,
(S_{2, \lambda}(\alpha + 1, j) + \alpha \lambda\, S_{2, \lambda}(\alpha, j)) =
\sum_{j=1}^{m} \binom{m + 1}{j + 1} j!\, S_{2, \lambda}(\alpha, j)$. -/
theorem sum_Icc_choose_factorial_degStirlingSecond_succ {α : ℕ} (hα : 1 ≤ α) (m : ℕ) (lam : R) :
    ∑ j ∈ Finset.Icc 1 m,
        (m.choose j : R) * ((j - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) j + (α : R) * lam * degStirlingSecond lam α j) =
      ∑ j ∈ Finset.Icc 1 m,
        ((m + 1).choose (j + 1) : R) * (j.factorial : R) * degStirlingSecond lam α j := by
  have hstep : ∀ j ∈ Finset.Icc 1 m,
      (m.choose j : R) * ((j - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) j + (α : R) * lam * degStirlingSecond lam α j) =
        (m.choose j : R) * (j.factorial : R) * degStirlingSecond lam α j +
          (m.choose j : R) * ((j - 1).factorial : R) * degStirlingSecond lam α (j - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfac : (j : R) * ((j - 1).factorial : R) = (j.factorial : R) := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [Nat.factorial_succ]
    rw [degStirlingSecond_succ_of_pos lam α hj1]
    linear_combination (m.choose j : R) * degStirlingSecond lam α j * hfac
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  set g : ℕ → R := fun i ↦
    (m.choose (i + 1) : R) * (i.factorial : R) * degStirlingSecond lam α i
  have hshift :
      ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : R) * ((j - 1).factorial : R) * degStirlingSecond lam α (j - 1) =
        ∑ j ∈ Finset.Icc 1 m, g j := by
    have hbij :
        ∑ j ∈ Finset.Icc 1 m,
            (m.choose j : R) * ((j - 1).factorial : R) * degStirlingSecond lam α (j - 1) =
          ∑ i ∈ Finset.range m, g i := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega,
          by simp⟩)
        fun j hj ↦ by dsimp only [g]; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
    have htop : ∑ i ∈ Finset.range (m + 1), g i = ∑ i ∈ Finset.range m, g i := by
      rw [Finset.sum_range_succ]; simp [g]
    have hbot : ∑ i ∈ Finset.range (m + 1), g i = ∑ j ∈ Finset.Icc 1 m, g j := by
      have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      obtain ⟨α', rfl⟩ := Nat.exists_eq_add_of_le' hα; simp [g]
    exact hbij.trans (htop.symm.trans hbot)
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]; rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Shifted-row degenerate Stirling formula for $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda}$ over
a commutative ring $R$: for $1 \le \alpha \le m$,
$\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} =
\sum_{k=1}^{m} \binom{m}{k} (k - 1)!\,
(S_{2, \lambda}(\alpha + 1, k) + \alpha \lambda\, S_{2, \lambda}(\alpha, k)) -
\sum_{k=1}^{\alpha - 1} \binom{\alpha - 1}{k} (k - 1)!\,
(S_{2, \lambda}(\alpha + 1, k) + \alpha \lambda\, S_{2, \lambda}(\alpha, k))$. -/
theorem sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ {α m : ℕ} (hα : 1 ≤ α)
    (hm : α ≤ m) (lam : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α =
      (∑ k ∈ Finset.Icc 1 m,
        (m.choose k : R) * ((k - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) k + (α : R) * lam * degStirlingSecond lam α k)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        ((α - 1).choose k : R) * ((k - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) k + (α : R) * lam * degStirlingSecond lam α k) := by
  rw [sum_Icc_degenerateDescFactorial_eq_choose hα hm lam,
    sum_Icc_choose_factorial_degStirlingSecond_succ hα m lam,
    sum_Icc_choose_factorial_degStirlingSecond_succ hα (α - 1) lam, Nat.sub_add_cancel hα]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

end UnweightedFallingFactorialSums

/-- Specialization of `sum_Icc_degenerateDescFactorial_eq_choose` to real scalars $\mathbb{R}$. -/
theorem sum_Icc_degenerateDescFactorial_eq_choose_real {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam : ℝ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : ℝ) α =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : ℝ) * ((m + 1).choose (k + 1) : ℝ)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : ℝ) * (α.choose (k + 1) : ℝ) :=
  sum_Icc_degenerateDescFactorial_eq_choose hα hm lam

/-- Specialization of `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ` to real scalars
$\mathbb{R}$. -/
theorem sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ_real {α m : ℕ} (hα : 1 ≤ α)
    (hm : α ≤ m) (lam : ℝ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : ℝ) α =
      (∑ k ∈ Finset.Icc 1 m,
        (m.choose k : ℝ) * ((k - 1).factorial : ℝ) *
          (degStirlingSecond lam (α + 1) k + (α : ℝ) * lam * degStirlingSecond lam α k)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        ((α - 1).choose k : ℝ) * ((k - 1).factorial : ℝ) *
          (degStirlingSecond lam (α + 1) k + (α : ℝ) * lam * degStirlingSecond lam α k) :=
  sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ hα hm lam

section DegBinomSums

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Finite sum of degenerate $\lambda$-binomial coefficients over a commutative
$\mathbb{Q}$-algebra $R$: for $1 \le n \le m$,
$\sum_{k=n}^{m} \binom{k}{n}_\lambda =
\frac{1}{n!} \sum_{k=1}^{m} S_{2, \lambda}(n, k)\, k! \binom{m + 1}{k + 1} -
\frac{1}{n!} \sum_{k=1}^{n - 1} S_{2, \lambda}(n, k)\, k! \binom{n}{k + 1}$. -/
theorem sum_Icc_degBinom_eq {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (lam : R) :
    ∑ k ∈ Finset.Icc n m, degBinom lam (k : R) n =
      (n.factorial : ℚ)⁻¹ •
        (∑ k ∈ Finset.Icc 1 m,
          degStirlingSecond lam n k * (k.factorial : R) * ((m + 1).choose (k + 1) : R)) -
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.Icc 1 (n - 1),
          degStirlingSecond lam n k * (k.factorial : R) * (n.choose (k + 1) : R) := by
  simp_rw [degBinom_def]
  rw [← Finset.smul_sum, sum_Icc_degenerateDescFactorial_eq_choose hn hm lam, smul_sub]

end DegBinomSums

/-- Specialization of `sum_Icc_degBinom_eq` to real scalars $\mathbb{R}$. -/
theorem sum_Icc_degBinom_eq_real {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (lam : ℝ) :
    ∑ k ∈ Finset.Icc n m, degBinom lam (k : ℝ) n =
      1 / (n.factorial : ℝ) *
        (∑ k ∈ Finset.Icc 1 m,
          degStirlingSecond lam n k * (k.factorial : ℝ) * ((m + 1).choose (k + 1) : ℝ)) -
      1 / (n.factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          degStirlingSecond lam n k * (k.factorial : ℝ) * (n.choose (k + 1) : ℝ) := by
  rw [sum_Icc_degBinom_eq hn hm lam]; simp [Algebra.smul_def, one_div]

/-! ### Degenerate Bernoulli representations of unweighted falling-factorial sums -/

section DegBernoulliSums

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Telescoping formal generating-series identity
$(e_\lambda(X) - 1) \sum_{k=\alpha}^{m} e_\lambda^k(X) =
e_\lambda^{m + 1}(X) - e_\lambda^\alpha(X)$ in $R\llbracket X \rrbracket$ for $\alpha \le m$. -/
theorem PowerSeries.degExp_sub_one_mul_sum_Icc_degExp {α m : ℕ} (hm : α ≤ m) (lam : R) :
    (PowerSeries.degExp lam 1 - 1) * (∑ k ∈ Finset.Icc α m, PowerSeries.degExp lam (k : R)) =
      PowerSeries.degExp lam ((m + 1 : ℕ) : R) - PowerSeries.degExp lam (α : R) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, sub_mul, one_mul, ← PowerSeries.degExp_add,
      add_comm (1 : R) (α : R), Nat.cast_add, Nat.cast_one]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), mul_add, ih, sub_mul, one_mul,
      ← PowerSeries.degExp_add, add_comm (1 : R) ((m + 1 : ℕ) : R),
      show (((m + 1 : ℕ) : R) + 1) = ((m + 1 + 1 : ℕ) : R) by push_cast; ring]
    ring

/-- Coefficient-by-coefficient expansion $\sum_{k=\alpha}^{m} e_\lambda^k(X) =
\sum_{j=0}^{\infty} \left(\sum_{k=\alpha}^{m} (k)_{j, \lambda}\right) \frac{X^j}{j!}$ in
$R\llbracket X \rrbracket$. -/
theorem PowerSeries.sum_Icc_degExp_eq_mk_sum (α m : ℕ) (lam : R) :
    ∑ k ∈ Finset.Icc α m, PowerSeries.degExp lam (k : R) =
      PowerSeries.mk fun j ↦
        (j.factorial : ℚ)⁻¹ • ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) j := by
  ext j; simp [map_sum, PowerSeries.coeff_degExp, Finset.smul_sum]

private lemma sum_Icc_degenerateDescFactorial_eq_degBernoulli_gen {α m : ℕ} (hm : α ≤ m) (lam : R)
    (j : ℕ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) j =
      ((j + 1 : ℕ) : ℚ)⁻¹ •
        (degBernoulliEval lam (j + 1) ((m : R) + 1) - degBernoulliEval lam (j + 1) (α : R)) := by
  have htel :
      degBernoulliEval lam (j + 1) ((m : R) + 1) - degBernoulliEval lam (j + 1) (α : R) =
        ((j + 1 : ℕ) : R) * ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) j := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]; exact degBernoulliEval_add_one_sub lam j (α : R)
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), mul_add]
      have hstep := degBernoulliEval_add_one_sub lam j ((m + 1 : ℕ) : R)
      have hcast : ((m + 1 : ℕ) : R) = (m : R) + 1 := by push_cast; ring
      rw [hcast] at hstep ⊢; linear_combination ih + hstep
  have hq : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [htel, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (j + 1), ← map_mul,
    inv_mul_cancel₀ hq, map_one, one_mul]

/-- Generating-series expansion $\sum_{k=\alpha}^{m} e_\lambda^k(X) =
\sum_{j=0}^{\infty} \frac{1}{j + 1}
(\beta_{j + 1, \lambda}(m + 1) - \beta_{j + 1, \lambda}(\alpha)) \frac{X^j}{j!}$ in
$R\llbracket X \rrbracket$ for $\alpha \le m$. -/
theorem PowerSeries.sum_Icc_degExp_eq_mk_degBernoulli {α m : ℕ} (hm : α ≤ m) (lam : R) :
    ∑ k ∈ Finset.Icc α m, PowerSeries.degExp lam (k : R) =
      PowerSeries.mk fun j ↦
        (j.factorial : ℚ)⁻¹ • (((j + 1 : ℕ) : ℚ)⁻¹ •
          (degBernoulliEval lam (j + 1) ((m : R) + 1) - degBernoulliEval lam (j + 1) (α : R))) := by
  rw [PowerSeries.sum_Icc_degExp_eq_mk_sum]; ext j
  simp [sum_Icc_degenerateDescFactorial_eq_degBernoulli_gen hm lam j]

/-- Degenerate Bernoulli difference formula $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} =
\frac{1}{\alpha + 1} (\beta_{\alpha + 1, \lambda}(m + 1) - \beta_{\alpha + 1, \lambda}(\alpha))$
over a commutative $\mathbb{Q}$-algebra $R$ for $\alpha \le m$. -/
theorem sum_Icc_degenerateDescFactorial_eq_degBernoulli {α m : ℕ} (hm : α ≤ m) (lam : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α =
      ((α + 1 : ℕ) : ℚ)⁻¹ •
        (degBernoulliEval lam (α + 1) ((m : R) + 1) - degBernoulliEval lam (α + 1) (α : R)) :=
  sum_Icc_degenerateDescFactorial_eq_degBernoulli_gen hm lam α

/-- Divided degenerate Bernoulli difference via degenerate Stirling numbers of the second kind
over a commutative $\mathbb{Q}$-algebra $R$ for $1 \le \alpha \le m$. -/
theorem degBernoulli_sub_div_eq_sum_degStirlingSecond {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam : R) :
    ((α + 1 : ℕ) : ℚ)⁻¹ •
        (degBernoulliEval lam (α + 1) ((m : R) + 1) - degBernoulliEval lam (α + 1) (α : R)) =
      (∑ k ∈ Finset.Icc 1 m,
        (m.choose k : R) * ((k - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) k + (α : R) * lam * degStirlingSecond lam α k)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        ((α - 1).choose k : R) * ((k - 1).factorial : R) *
          (degStirlingSecond lam (α + 1) k + (α : R) * lam * degStirlingSecond lam α k) := by
  rw [← sum_Icc_degenerateDescFactorial_eq_degBernoulli hm lam,
    sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ hα hm lam]

end DegBernoulliSums

/-- Specialization of `sum_Icc_degenerateDescFactorial_eq_degBernoulli` to real scalars
$\mathbb{R}$. -/
theorem sum_Icc_degenerateDescFactorial_eq_degBernoulli_real {α m : ℕ} (hm : α ≤ m) (lam : ℝ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : ℝ) α =
      1 / ((α : ℝ) + 1) *
        (degBernoulliEval lam (α + 1) ((m : ℝ) + 1) - degBernoulliEval lam (α + 1) (α : ℝ)) := by
  rw [sum_Icc_degenerateDescFactorial_eq_degBernoulli hm lam]; simp [Algebra.smul_def, one_div]

/-- Specialization of `degBernoulli_sub_div_eq_sum_degStirlingSecond` to real scalars
$\mathbb{R}$. -/
theorem degBernoulli_sub_div_eq_sum_degStirlingSecond_real {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam : ℝ) :
    1 / ((α : ℝ) + 1) *
        (degBernoulliEval lam (α + 1) ((m : ℝ) + 1) - degBernoulliEval lam (α + 1) (α : ℝ)) =
      (∑ k ∈ Finset.Icc 1 m,
        (m.choose k : ℝ) * ((k - 1).factorial : ℝ) *
          (degStirlingSecond lam (α + 1) k + (α : ℝ) * lam * degStirlingSecond lam α k)) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        ((α - 1).choose k : ℝ) * ((k - 1).factorial : ℝ) *
          (degStirlingSecond lam (α + 1) k + (α : ℝ) * lam * degStirlingSecond lam α k) := by
  rw [← sum_Icc_degenerateDescFactorial_eq_degBernoulli_real hm lam,
    sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ_real hα hm lam]

/-! ### Geometric falling-factorial sums and degenerate Frobenius--Euler polynomials -/

section GeometricFallingFactorialRing

variable {R : Type*} [CommRing R]

private lemma sum_Icc_choose_mul_pow_eq {k n : ℕ} (hkn : k ≤ n) (x : R) :
    ∑ l ∈ Finset.Icc k n, (l.choose k : R) * x ^ l =
      x ^ k * ∑ l ∈ Finset.Icc 0 (n - k), ((l + k).choose k : R) * x ^ l := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun l _ ↦ l - k)
    (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
    (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun j hj ↦ ⟨j + k, by simp only [Finset.mem_Icc] at hj ⊢; omega, Nat.add_sub_cancel _ _⟩)
    fun l hl ↦ ?_
  have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
  rw [Nat.sub_add_cancel hkl, ← mul_assoc, mul_comm (x ^ k), mul_assoc, ← pow_add,
    Nat.add_sub_of_le hkl]

/-- Geometric falling-factorial sum over a commutative ring $R$: for $1 \le \alpha \le m$,
$\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} x^k =
\sum_{k=1}^{m} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{m} \binom{l}{k} x^l -
\sum_{k=1}^{\alpha - 1} S_{2, \lambda}(\alpha, k)\, k! \sum_{l=k}^{\alpha - 1} \binom{l}{k} x^l$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_Icc {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    (lam x : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α * x ^ k =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k m, (l.choose k : R) * x ^ l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : R) *
          ∑ l ∈ Finset.Icc k (α - 1), (l.choose k : R) * x ^ l :=
  sum_Icc_degenerateDescFactorial_mul hα hm lam (fun k ↦ x ^ k)

/-- Shifted-index degenerate Stirling formula for $\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} x^k$
over a commutative ring $R$ for $1 \le \alpha \le m$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_degStirlingSecond {α m : ℕ} (hα : 1 ≤ α)
    (hm : α ≤ m) (lam x : R) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : R) α * x ^ k =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : R) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (m - k), ((l + k).choose k : R) * x ^ l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : R) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (α - k - 1), ((l + k).choose k : R) * x ^ l := by
  rw [sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_Icc hα hm lam x]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_Icc_choose_mul_pow_eq (Finset.mem_Icc.mp hk).2 x, ← mul_assoc]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_Icc_choose_mul_pow_eq (Finset.mem_Icc.mp hk).2 x, Nat.sub_right_comm α 1 k,
        ← mul_assoc]

end GeometricFallingFactorialRing

section DegFrobeniusEulerSums

variable {K : Type*} [Field K] [CharZero K]

private lemma sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_gen {α m : ℕ}
    (hm : α ≤ m) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : K) (n : ℕ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : K) n * x ^ k =
      1 / (x - 1) * (x ^ (m + 1) * degFrobeniusEulerEval lam x⁻¹ n ((m + 1 : ℕ) : K) -
        x ^ α * degFrobeniusEulerEval lam x⁻¹ n (α : K)) := by
  have hu : x⁻¹ ≠ 1 := inv_ne_one.mpr hx1
  have hstep : ∀ k : ℕ, x ^ (k + 1) * degFrobeniusEulerEval lam x⁻¹ n ((k + 1 : ℕ) : K) -
      x ^ k * degFrobeniusEulerEval lam x⁻¹ n (k : K) =
      (x - 1) * (degenerateDescFactorial lam (k : K) n * x ^ k) := fun k ↦ by
    have hd := degFrobeniusEulerEval_add_one_sub hu lam n (k : K)
    have hcast : ((k + 1 : ℕ) : K) = (k : K) + 1 := by push_cast; ring
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    rw [hcast, pow_succ]
    linear_combination x ^ k * x * hd + (x ^ k * degFrobeniusEulerEval lam x⁻¹ n (k : K) -
      x ^ k * degenerateDescFactorial lam (k : K) n) * hxx
  have htel : x ^ (m + 1) * degFrobeniusEulerEval lam x⁻¹ n ((m + 1 : ℕ) : K) -
      x ^ α * degFrobeniusEulerEval lam x⁻¹ n (α : K) =
      (x - 1) * ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : K) n * x ^ k := by
    induction m, hm using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]; exact hstep α
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), mul_add]
      linear_combination ih + hstep (m + 1)
  rw [htel, ← mul_assoc, one_div_mul_cancel (sub_ne_zero.mpr hx1), one_mul]

/-- Coefficient-series representation $\sum_{k=\alpha}^{m} e_\lambda^k(X) x^k =
\sum_{n=0}^{\infty} \left(\sum_{k=\alpha}^{m} (k)_{n, \lambda} x^k\right) \frac{X^n}{n!}$ in
$K\llbracket X \rrbracket$. -/
theorem PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_sum (α m : ℕ) (lam x : K) :
    ∑ k ∈ Finset.Icc α m, PowerSeries.C (x ^ k) * PowerSeries.degExp lam (k : K) =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ *
        ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : K) n * x ^ k := by
  ext n
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, PowerSeries.coeff_mk,
    Algebra.smul_def, map_inv₀, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Generating-series representation of $\sum_{k=\alpha}^{m} e_\lambda^k(X) x^k$ via
`PowerSeries.degFrobeniusEulerSeries` over a characteristic-zero field $K$ for $\alpha \le m$,
$x \neq 0$, and $x \neq 1$. -/
theorem PowerSeries.sum_Icc_degExp_mul_pow_eq_degFrobeniusEulerSeries {α m : ℕ} (hm : α ≤ m)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : K) :
    ∑ k ∈ Finset.Icc α m, PowerSeries.C (x ^ k) * PowerSeries.degExp lam (k : K) =
      PowerSeries.C (1 / (x - 1)) * (PowerSeries.C (x ^ (m + 1)) *
          PowerSeries.degFrobeniusEulerSeries lam x⁻¹ ((m + 1 : ℕ) : K) -
        PowerSeries.C (x ^ α) * PowerSeries.degFrobeniusEulerSeries lam x⁻¹ (α : K)) := by
  rw [PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_sum]; ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_degFrobeniusEulerSeries,
    sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_gen hm hx0 hx1 lam n]
  ring

/-- Explicit coefficient-series expansion $\sum_{k=\alpha}^{m} e_\lambda^k(X) x^k =
\frac{1}{x - 1} \sum_{n=0}^{\infty}
(x^{m + 1} H_{n, \lambda}(m + 1 \mid x^{-1}) - x^\alpha H_{n, \lambda}(\alpha \mid x^{-1}))
\frac{X^n}{n!}$ in $K\llbracket X \rrbracket$ for $\alpha \le m$, $x \neq 0$, and $x \neq 1$. -/
theorem PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_degFrobeniusEuler {α m : ℕ} (hm : α ≤ m)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : K) :
    ∑ k ∈ Finset.Icc α m, PowerSeries.C (x ^ k) * PowerSeries.degExp lam (k : K) =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (1 / (x - 1) *
        (x ^ (m + 1) * degFrobeniusEulerEval lam x⁻¹ n ((m + 1 : ℕ) : K) -
          x ^ α * degFrobeniusEulerEval lam x⁻¹ n (α : K))) := by
  rw [PowerSeries.sum_Icc_degExp_mul_pow_eq_mk_sum]; ext n
  simp [sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_gen hm hx0 hx1 lam n]

/-- Degenerate Frobenius--Euler evaluation of the geometric falling-factorial sum over a
characteristic-zero field $K$: for $\alpha \le m$, $x \neq 0$, and $x \neq 1$,
$\sum_{k=\alpha}^{m} (k)_{\alpha, \lambda} x^k =
\frac{1}{x - 1} (x^{m + 1} H_{\alpha, \lambda}(m + 1 \mid x^{-1}) -
x^\alpha H_{\alpha, \lambda}(\alpha \mid x^{-1}))$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler {α m : ℕ} (hm : α ≤ m)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : K) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : K) α * x ^ k =
      1 / (x - 1) *
        (x ^ (m + 1) * degFrobeniusEulerEval lam x⁻¹ α ((m + 1 : ℕ) : K) -
          x ^ α * degFrobeniusEulerEval lam x⁻¹ α (α : K)) :=
  sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_gen hm hx0 hx1 lam α

/-- Divided degenerate Frobenius--Euler difference expressed via degenerate Stirling numbers of
the second kind over a characteristic-zero field $K$ for $1 \le \alpha \le m$, $x \neq 0$, and
$x \neq 1$. -/
theorem degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond {α m : ℕ} (hα : 1 ≤ α) (hm : α ≤ m)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : K) :
    1 / (x - 1) *
        (x ^ (m + 1) * degFrobeniusEulerEval lam x⁻¹ α ((m + 1 : ℕ) : K) -
          x ^ α * degFrobeniusEulerEval lam x⁻¹ α (α : K)) =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond lam α k * (k.factorial : K) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (m - k), ((l + k).choose k : K) * x ^ l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond lam α k * (k.factorial : K) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (α - k - 1), ((l + k).choose k : K) * x ^ l := by
  rw [← sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler hm hx0 hx1 lam,
    sum_Icc_degenerateDescFactorial_mul_pow_eq_sum_degStirlingSecond hα hm lam x]

end DegFrobeniusEulerSums

/-- Specialization of `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler` to real
parameter $\lambda \in \mathbb{R}$ and complex variable $x \in \mathbb{C} \setminus \{0, 1\}$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_complex {α m : ℕ}
    (hm : α ≤ m) {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : ℝ) :
    ∑ k ∈ Finset.Icc α m, degenerateDescFactorial (lam : ℂ) (k : ℂ) α * x ^ k =
      1 / (x - 1) *
        (x ^ (m + 1) * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α ((m + 1 : ℕ) : ℂ) -
          x ^ α * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α (α : ℂ)) :=
  sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler hm hx0 hx1 (lam : ℂ)

/-- Specialization of `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond` to real parameter
$\lambda \in \mathbb{R}$ and complex variable $x \in \mathbb{C} \setminus \{0, 1\}$. -/
theorem degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond_complex {α m : ℕ} (hα : 1 ≤ α)
    (hm : α ≤ m) {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (lam : ℝ) :
    1 / (x - 1) *
        (x ^ (m + 1) * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α ((m + 1 : ℕ) : ℂ) -
          x ^ α * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α (α : ℂ)) =
      (∑ k ∈ Finset.Icc 1 m,
        degStirlingSecond (lam : ℂ) α k * (k.factorial : ℂ) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (m - k), ((l + k).choose k : ℂ) * x ^ l) -
      ∑ k ∈ Finset.Icc 1 (α - 1),
        degStirlingSecond (lam : ℂ) α k * (k.factorial : ℂ) * x ^ k *
          ∑ l ∈ Finset.Icc 0 (α - k - 1), ((l + k).choose k : ℂ) * x ^ l :=
  degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond hα hm hx0 hx1 (lam : ℂ)

/-! ### Non-vacuity witness -/

/-- Concrete intended-domain evaluation at $\lambda = 2$, $\alpha = 2$, $m = 3$, and $x = 2$,
verifying joint satisfiability of all positivity and non-degeneracy hypotheses alongside the
numerical values $\sum_{k=2}^{3} (k)_{2, 2} = 3$ and $\sum_{k=2}^{3} (k)_{2, 2}\, 2^k = 24$. -/
theorem exists_section2_witness :
    ∃ (lam : ℝ) (α m : ℕ) (x : ℂ), 1 ≤ α ∧ α ≤ m ∧ x ≠ 0 ∧ x ≠ 1 ∧
      ∑ k ∈ Finset.Icc α m, degenerateDescFactorial lam (k : ℝ) α = 3 ∧
      ∑ k ∈ Finset.Icc α m, degenerateDescFactorial (lam : ℂ) (k : ℂ) α * x ^ k = 24 ∧
      1 / ((α : ℝ) + 1) *
          (degBernoulliEval lam (α + 1) ((m : ℝ) + 1) - degBernoulliEval lam (α + 1) (α : ℝ)) = 3 ∧
      1 / (x - 1) *
          (x ^ (m + 1) * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α ((m + 1 : ℕ) : ℂ) -
            x ^ α * degFrobeniusEulerEval (lam : ℂ) x⁻¹ α (α : ℂ)) = 24 := by
  have hIcc : Finset.Icc (2 : ℕ) 3 = {2, 3} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 : ∑ k ∈ Finset.Icc (2 : ℕ) 3, degenerateDescFactorial (2 : ℝ) (k : ℝ) 2 = 3 := by
    rw [hIcc, Finset.sum_pair (by omega)]; norm_num [degenerateDescFactorial_two]
  have h2 : ∑ k ∈ Finset.Icc (2 : ℕ) 3,
      degenerateDescFactorial ((2 : ℝ) : ℂ) (k : ℂ) 2 * (2 : ℂ) ^ k = 24 := by
    rw [hIcc, Finset.sum_pair (by omega)]; norm_num [degenerateDescFactorial_two]
  refine ⟨2, 2, 3, 2, by omega, by omega, by norm_num, by norm_num, h1, h2, ?_, ?_⟩
  · rw [← sum_Icc_degenerateDescFactorial_eq_degBernoulli_real (by omega : 2 ≤ 3) 2]; exact h1
  · rw [← sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_complex (by omega : 2 ≤ 3)
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (2 : ℂ) ≠ 1) 2]; exact h2

end Papers.arxiv_2112_11039
