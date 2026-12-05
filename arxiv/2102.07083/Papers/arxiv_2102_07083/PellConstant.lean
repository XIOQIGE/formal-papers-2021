module

/- Source paper attribution (adapted work):
   Title: "Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant"
   Author: Zachary Hoelscher
   Source: arXiv:2102.07083 (arXiv:2102.07083v1, https://arxiv.org/abs/2102.07083);
   The PUMP Journal of Undergraduate Research, 4 (2021), 108-116.
   Copyright (c) 2021 Zachary Hoelscher. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source paper; attribution does not imply endorsement by the original author. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.Order.Monotone.UnimodalSequence

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Odd-Part Generating Function and $q$-Series Identity for the Pell Constant

This module formalizes the odd-numerator subset-sum generating function, the Gaussian $q$-binomial
product formula, Hoelscher's finite double $q$-series $F(q)$ and its reduction to the finite odd
product $\prod_{n=1}^j (1 + q^{2n-1})$, the limit identity and five-decimal bounds for the Pell
constant $\mathcal{P}_{\mathrm{Pell}} = 1 - \prod_{k=0}^\infty (1 - 2^{-(2k+1)})$, and the
unimodality/bimodality conjecture on multiple-of-$j$ coefficients from Hoelscher
(`arXiv:2102.07083v1`).

## Main declarations

* `qBinom_eq_prod_one_sub_pow_div`, `qBinom_eq_zero_of_lt`: finite-product quotient representation
  $\binom{m}{n}_q = \frac{\prod_{k=1}^m (1 - q^k)}{\prod_{k=1}^n (1 - q^k)
  \prod_{k=1}^{m-n} (1 - q^k)}$ and vanishing for $m < n$.
* `pellQSeries`, `pellQSeries_eq_mul_sums`, `pellQSeries_eq_qPochhammer`,
  `pellQSeries_eq_prod_range_odd`, `pellQSeries_eq_prod_odd`: Hoelscher's double $q$-series $F(q)$
  over $\mathbb{C}$, its factorization into two single sums, its $q$-Pochhammer evaluation
  $\frac{q}{q+1} (-1/q; q^2)_{j+1}$ for $q \ne 0$, and its odd-power product form
  $\prod_{n=1}^j (1 + q^{2n-1})$ for $q \ne 0$ and $q \ne -1$.
* `pellQSeries_neg_half_eq_ofReal_prod`, `re_pellQSeries_neg_half`, `im_pellQSeries_neg_half`:
  real-valued specialization of $F(-1/2)$.
* `pellConstant`, `multipliable_pellConstant_factor`, `tendsto_pellQSeries_neg_half`,
  `tendsto_one_sub_pellQSeries_neg_half`, `tendsto_one_sub_re_pellQSeries_neg_half`: the Pell
  constant $\mathcal{P}_{\mathrm{Pell}}$, convergence of its defining odd-power product, and the
  limit identity $\mathcal{P}_{\mathrm{Pell}} = 1 - \lim_{j \to \infty} F(-1/2)$.
* `pellConstant_pos`, `pellConstant_lt_one`, `pellConstant_gt_58057`, `pellConstant_lt_58058`:
  strict unit-interval bounds and the five-decimal enclosure
  $0.58057 < \mathcal{P}_{\mathrm{Pell}} < 0.58058$.
* `oddSubsetSumCount`, `prod_one_add_X_pow_odd`, `pellQSeries_eq_sum_oddSubsetSumCount`,
  `oddSubsetSumCount_symm`, `one_le_oddSubsetSumCount_self`: the odd-numerator subset-sum
  enumerator $f_{O_j}$, generating-function identities, palindromic symmetry, and
  $f_{O_j}(j) \ge 1$.
* `IsUnimodal`, `isUnimodal_iff_isUnimodalFin`, `IsBimodal`, `oddMultipleCoeffs`,
  `oddMultipleGeneratingPoly`, `coeff_oddMultipleGeneratingPoly`,
  `oddMultipleGeneratingPoly_eq_sum_filter`, `OddMultipleModeConjecture`,
  `isUnimodal_zero_cons_oddMultipleCoeffs_iff`, `isBimodal_zero_cons_oddMultipleCoeffs_iff`,
  `oddMultipleCoeffs_four`, `isUnimodal_oddMultipleCoeffs_four`, `oddMultipleCoeffs_six`,
  `not_isUnimodal_oddMultipleCoeffs_six`, `isBimodal_oddMultipleCoeffs_six`: unimodal/bimodal
  predicates, $G(q)$, coefficient extraction, filtered sum from Eq. (1.0.4), zero-index mode
  equivalence, open mode conjecture, and concrete $j = 4$ (unimodal) and $j = 6$ (bimodal)
  witnesses.

## Source correspondence

* `main.tex`:
  - Eq. (1.0.4) & Eq. (4.0.11) (`main.tex:205-207, 387-389`): `oddSubsetSumCount`,
    `oddSubsetSumCount_def`, `prod_one_add_X_pow_odd`, `pellQSeries_eq_sum_oddSubsetSumCount`,
    `oddSubsetSumCount_symm`, `one_le_oddSubsetSumCount_self`,
    `oddMultipleGeneratingPoly_eq_sum_filter`.
  - Theorem 1.0.4 (``, Eq. (1.0.5) & Section 4 Eqs. (4.0.1)–(4.0.10), (4.0.12)–(4.0.13),
    `main.tex:209-215, 347-399`): `pellQSeries`, `pellQSeries_def`, `pellQSeries_eq_mul_sums`,
    `pellQSeries_eq_qPochhammer`, `pellQSeries_eq_prod_range_odd`, `pellQSeries_eq_prod_odd`,
    `pellQSeries_neg_half_eq_ofReal_prod`, `re_pellQSeries_neg_half`, `im_pellQSeries_neg_half`,
    `pellConstant`, `pellConstant_def`, `multipliable_pellConstant_factor`,
    `tendsto_pellQSeries_neg_half`, `tendsto_one_sub_pellQSeries_neg_half`,
    `tendsto_one_sub_re_pellQSeries_neg_half`, `pellConstant_pos`, `pellConstant_lt_one`,
    `pellConstant_gt_58057`, `pellConstant_lt_58058`.
  - Eq. (1.0.6) (`main.tex:216-220`): `qBinom_eq_prod_one_sub_pow_div`, `qBinom_eq_zero_of_lt`.
  - Conjecture 1.0.5 (`main.tex:221-223`): `IsUnimodal`, `isUnimodal_def`, `isUnimodal_iff`,
    `isUnimodal_iff_isUnimodalFin`, `IsBimodal`, `isBimodal_def`, `isBimodal_iff`,
    `oddMultipleCoeffs`, `oddMultipleCoeffs_def`, `oddMultipleGeneratingPoly`,
    `oddMultipleGeneratingPoly_def`, `coeff_oddMultipleGeneratingPoly`,
    `oddMultipleGeneratingPoly_eq_sum_filter`, `OddMultipleModeConjecture`,
    `oddMultipleModeConjecture_def`, `oddMultipleModeConjecture_iff`,
    `isUnimodal_zero_cons_oddMultipleCoeffs_iff`, `isBimodal_zero_cons_oddMultipleCoeffs_iff`,
    `oddMultipleCoeffs_four`, `isUnimodal_oddMultipleCoeffs_four`, `oddMultipleCoeffs_six`,
    `not_isUnimodal_oddMultipleCoeffs_six`, `isBimodal_oddMultipleCoeffs_six`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_07083

/-! ### Gaussian $q$-binomial finite-product quotient formula -/

private lemma tauCeti_qPochhammer_self_eq_prod_Icc {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    TauCeti.qPochhammer q q r = ∏ k ∈ Finset.Icc 1 r, (1 - q ^ k) := by
  rw [TauCeti.qPochhammer_def, ← QAnalogue.qPochhammer_def,
    QAnalogue.qPochhammer_self_eq_prod_Icc]

/-- Finite-product quotient formula for Gaussian $q$-binomial coefficients over a field `K`: for
$n \le m$ and $q \in K$ with $\prod_{k = 1}^n (1 - q^k) \ne 0$ and
$\prod_{k = 1}^{m - n} (1 - q^k) \ne 0$,
$\binom{m}{n}_q = \frac{\prod_{k = 1}^m (1 - q^k)}{\prod_{k = 1}^n (1 - q^k)
\prod_{k = 1}^{m - n} (1 - q^k)}$. -/
theorem qBinom_eq_prod_one_sub_pow_div {K : Type*} [Field K] {q : K} {m n : ℕ} (hnm : n ≤ m)
    (hn : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) ≠ 0)
    (hmn : ∏ k ∈ Finset.Icc 1 (m - n), (1 - q ^ k) ≠ 0) :
    QAnalogue.qBinom q m n =
      (∏ k ∈ Finset.Icc 1 m, (1 - q ^ k)) /
        ((∏ k ∈ Finset.Icc 1 n, (1 - q ^ k)) * ∏ k ∈ Finset.Icc 1 (m - n), (1 - q ^ k)) := by
  rw [← tauCeti_qPochhammer_self_eq_prod_Icc] at hn hmn ⊢
  rw [← tauCeti_qPochhammer_self_eq_prod_Icc q n, ← tauCeti_qPochhammer_self_eq_prod_Icc q (m - n)]
  exact QCalculus.qBinom_eq_qPochhammer_div hnm hn hmn

/-- Gaussian $q$-binomial coefficients vanish whenever $m < n$. -/
theorem qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {m n : ℕ} (h : m < n) :
    QAnalogue.qBinom q m n = 0 :=
  QAnalogue.qBinom_eq_zero_of_lt q h

/-! ### Hoelscher's double $q$-series $F(q)$ and odd-power product reduction -/

/-- Hoelscher's finite double $q$-series $F(q)$ over $\mathbb{C}$ at truncation parameter $j \in
\mathbb{N}$, defined as a double sum over $0 \le m, n \le j + 1$ of fractional complex powers of
$-1$ and $q$ weighted by Gaussian $q$-binomial coefficients $\binom{j + 1}{n}_q
\binom{j + 1}{m}_q$. -/
noncomputable def pellQSeries (j : ℕ) (q : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (j + 2), ∑ n ∈ Finset.range (j + 2),
    ((-1 : ℂ) ^ ((3 * (n : ℂ)) / 2) * q ^ (((n : ℂ) ^ 2 - 2 * (n : ℂ) + 2) / 2) *
      (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) / (q + 1)) *
      QAnalogue.qBinom q (j + 1) n * QAnalogue.qBinom q (j + 1) m

/-- Explicit double-sum unfolding of `pellQSeries`. -/
theorem pellQSeries_def (j : ℕ) (q : ℂ) :
    pellQSeries j q =
      ∑ m ∈ Finset.range (j + 2), ∑ n ∈ Finset.range (j + 2),
        ((-1 : ℂ) ^ ((3 * (n : ℂ)) / 2) * q ^ (((n : ℂ) ^ 2 - 2 * (n : ℂ) + 2) / 2) *
          (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) / (q + 1)) *
          QAnalogue.qBinom q (j + 1) n * QAnalogue.qBinom q (j + 1) m := by
  rfl

/-- Factorization of `pellQSeries` into the product of two single Gaussian $q$-binomial sums over
$0 \le m \le j + 1$. -/
theorem pellQSeries_eq_mul_sums (j : ℕ) (q : ℂ) :
    pellQSeries j q =
      (∑ m ∈ Finset.range (j + 2),
        ((-1 : ℂ) ^ ((3 * (m : ℂ)) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ) + 2) / 2) / (q + 1)) *
          QAnalogue.qBinom q (j + 1) m) *
      (∑ m ∈ Finset.range (j + 2),
        (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) *
          QAnalogue.qBinom q (j + 1) m) := by
  rw [pellQSeries_def, mul_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma cast_choose_two (m : ℕ) :
    ((m.choose 2 : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma pellQSeries_right_term {q : ℂ} (hq0 : q ≠ 0) (m : ℕ) :
    (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) =
      (-1 : ℂ) ^ m * q ^ (m.choose 2) *
        (-((-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2))) ^ m := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  have h1 : (-1 : ℂ) ^ ((m : ℂ) / 2) = ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ m := by
    rw [Complex.cpow_def_of_ne_zero hm1, Complex.cpow_def_of_ne_zero hm1, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp (by ring)
  have h2 : q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) =
      q ^ (m.choose 2) * (q ^ (-(1 : ℂ) / 2)) ^ m := by
    rw [← Complex.cpow_natCast q (m.choose 2), Complex.cpow_def_of_ne_zero hq0,
      Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul,
      ← Complex.exp_add, cast_choose_two]
    exact congrArg Complex.exp (by ring)
  have hneg : (-1 : ℂ) ^ m * (-((-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2))) ^ m =
      ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ m * (q ^ (-(1 : ℂ) / 2)) ^ m := by
    rw [← mul_pow, ← mul_pow]
    ring
  calc
    (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2)
      = ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ m * (q ^ (m.choose 2) * (q ^ (-(1 : ℂ) / 2)) ^ m) := by
          rw [h1, h2]
    _ = q ^ (m.choose 2) * (((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ m * (q ^ (-(1 : ℂ) / 2)) ^ m) := by ring
    _ = (-1 : ℂ) ^ m * q ^ (m.choose 2) *
          (-((-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2))) ^ m := by
          rw [← hneg]
          ring

private lemma pellQSeries_left_term {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (-1 : ℂ) ^ ((3 * (n : ℂ)) / 2) * q ^ (((n : ℂ) ^ 2 - 2 * (n : ℂ) + 2) / 2) =
      q * (-1 : ℂ) ^ n * q ^ (n.choose 2) *
        ((-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2)) ^ n := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  have h1 : (-1 : ℂ) ^ ((3 * (n : ℂ)) / 2) = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ n := by
    calc
      (-1 : ℂ) ^ ((3 * (n : ℂ)) / 2)
        = Complex.exp ((n : ℂ) * (Complex.log (-1) + Complex.log (-1) * ((1 : ℂ) / 2))) := by
            rw [Complex.cpow_def_of_ne_zero hm1]
            exact congrArg Complex.exp (by ring)
      _ = (Complex.exp (Complex.log (-1)) *
            Complex.exp (Complex.log (-1) * ((1 : ℂ) / 2))) ^ n := by
            rw [Complex.exp_nat_mul, Complex.exp_add]
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ n := by
            rw [Complex.exp_log hm1, Complex.cpow_def_of_ne_zero hm1, mul_pow]
  have h2 : q ^ (((n : ℂ) ^ 2 - 2 * (n : ℂ) + 2) / 2) =
      q * q ^ (n.choose 2) * (q ^ (-(1 : ℂ) / 2)) ^ n := by
    have hq_exp : Complex.exp (Complex.log q) = q := Complex.exp_log hq0
    rw [← Complex.cpow_natCast q (n.choose 2), Complex.cpow_def_of_ne_zero hq0,
      Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul,
      ← hq_exp, ← Complex.exp_add, ← Complex.exp_add, hq_exp, cast_choose_two]
    exact congrArg Complex.exp (by ring)
  rw [h1, h2, mul_pow]
  ring

/-- Evaluation of `pellQSeries j q` as $\frac{q}{q + 1} (-1 / q; q^2)_{j + 1}$ for any nonzero
$q \in \mathbb{C}$ and $j \in \mathbb{N}$. -/
theorem pellQSeries_eq_qPochhammer {q : ℂ} (hq0 : q ≠ 0) (j : ℕ) :
    pellQSeries j q = q / (q + 1) * TauCeti.qPochhammer (-1 / q) (q ^ 2) (j + 1) := by
  set w : ℂ := -((-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2))
  have hw_sq : w ^ 2 = -1 / q := by
    have h1 : ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) = -1 := by
      rw [← Complex.cpow_nat_mul]
      norm_num
    have h2 : (q ^ (-(1 : ℂ) / 2)) ^ (2 : ℕ) = q⁻¹ := by
      rw [← Complex.cpow_nat_mul, show (2 : ℕ) * (-(1 : ℂ) / 2) = -1 by norm_num,
        Complex.cpow_neg_one]
    calc
      w ^ 2 = ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) * (q ^ (-(1 : ℂ) / 2)) ^ (2 : ℕ) := by
        dsimp only [w]
        ring
      _ = -1 * q⁻¹ := by rw [h1, h2]
      _ = -1 / q := by rw [div_eq_mul_inv]
  have hsum1 :
      (∑ m ∈ Finset.range (j + 2),
          ((-1 : ℂ) ^ ((3 * (m : ℂ)) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ) + 2) / 2) / (q + 1)) *
            QAnalogue.qBinom q (j + 1) m) =
        q / (q + 1) * TauCeti.qPochhammer (-w) q (j + 1) := by
    rw [QCalculus.qPochhammer_eq_sum_qBinom (-w) q (j + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hl := pellQSeries_left_term hq0 m
    have hnegw : -w = (-1 : ℂ) ^ ((1 : ℂ) / 2) * q ^ (-(1 : ℂ) / 2) := neg_neg _
    rw [hl, hnegw]
    ring
  have hsum2 :
      (∑ m ∈ Finset.range (j + 2),
          (-1 : ℂ) ^ ((m : ℂ) / 2) * q ^ (((m : ℂ) ^ 2 - 2 * (m : ℂ)) / 2) *
            QAnalogue.qBinom q (j + 1) m) =
        TauCeti.qPochhammer w q (j + 1) := by
    rw [QCalculus.qPochhammer_eq_sum_qBinom w q (j + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pellQSeries_right_term hq0 m]
    ring
  rw [pellQSeries_eq_mul_sums, hsum1, hsum2, mul_assoc, mul_comm (TauCeti.qPochhammer (-w) q _),
    ← QCalculus.qPochhammer_sq_sq w q (j + 1), hw_sq]

/-- Odd-power product evaluation `pellQSeries j q = ∏ k ∈ Finset.range j, (1 + q^(2k+1))` for
$q \ne 0$ and $q \ne -1$. -/
theorem pellQSeries_eq_prod_range_odd {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) (j : ℕ) :
    pellQSeries j q = ∏ k ∈ Finset.range j, (1 + q ^ (2 * k + 1)) := by
  have hq1' : q + 1 ≠ 0 := fun h ↦ hq1 (eq_neg_of_add_eq_zero_left h)
  rw [pellQSeries_eq_qPochhammer hq0 j, TauCeti.qPochhammer_succ_left, ← mul_assoc]
  have hlead : q / (q + 1) * (1 - -1 / q) = 1 := by
    field_simp [hq0, hq1']
    ring
  have harg : -1 / q * q ^ 2 = -q := by
    field_simp [hq0]
  rw [hlead, one_mul, harg, TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, pow_succ']
  ring

private lemma prod_Icc_odd_eq_prod_range {R : Type*} [CommSemiring R] (x : R) (j : ℕ) :
    (∏ n ∈ Finset.Icc 1 j, (1 + x ^ (2 * n - 1))) =
      ∏ k ∈ Finset.range j, (1 + x ^ (2 * k + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos j), Finset.prod_range_succ, ih,
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega]

/-- Odd-power product evaluation `pellQSeries j q = ∏ n ∈ Finset.Icc 1 j, (1 + q^(2n-1))` for
$q \ne 0$ and $q \ne -1$. -/
theorem pellQSeries_eq_prod_odd {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) (j : ℕ) :
    pellQSeries j q = ∏ n ∈ Finset.Icc 1 j, (1 + q ^ (2 * n - 1)) := by
  rw [prod_Icc_odd_eq_prod_range, pellQSeries_eq_prod_range_odd hq0 hq1 j]

/-- At $q = -1/2$, `pellQSeries j (-1/2)` equals the cast to $\mathbb{C}$ of the real partial
product $\prod_{k = 0}^{j - 1} (1 - (1 / 2)^{2k + 1})$. -/
theorem pellQSeries_neg_half_eq_ofReal_prod (j : ℕ) :
    pellQSeries j (-1 / 2 : ℂ) =
      ((∏ k ∈ Finset.range j, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) : ℝ) : ℂ) := by
  rw [pellQSeries_eq_prod_range_odd (by norm_num) (by norm_num) j]
  push_cast
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hodd : (-1 / 2 : ℂ) ^ (2 * k + 1) = -((1 / 2 : ℂ) ^ (2 * k + 1)) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Odd.neg_pow ⟨k, rfl⟩]
  rw [hodd, sub_eq_add_neg]

/-- The real part of `pellQSeries j (-1/2)` is the finite product
$\prod_{k = 0}^{j - 1} (1 - (1 / 2)^{2k + 1})$. -/
theorem re_pellQSeries_neg_half (j : ℕ) :
    (pellQSeries j (-1 / 2 : ℂ)).re =
      ∏ k ∈ Finset.range j, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := by
  rw [pellQSeries_neg_half_eq_ofReal_prod, Complex.ofReal_re]

/-- At $q = -1/2$, `pellQSeries j (-1/2)` has zero imaginary part for every $j \in \mathbb{N}$. -/
theorem im_pellQSeries_neg_half (j : ℕ) :
    (pellQSeries j (-1 / 2 : ℂ)).im = 0 := by
  rw [pellQSeries_neg_half_eq_ofReal_prod, Complex.ofReal_im]

/-! ### The Pell constant, limit identity, and five-decimal bounds -/

/-- The Pell constant $\mathcal{P}_{\mathrm{Pell}} = 1 - \prod_{k = 0}^\infty (1 - 2^{-(2k + 1)})$,
governing the asymptotic density of solutions to the negative Pell equation. -/
noncomputable def pellConstant : ℝ :=
  1 - ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1))

/-- Defining infinite-product formula for `pellConstant`. -/
theorem pellConstant_def :
    pellConstant = 1 - ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := by
  rfl

/-- Multipliability of the infinite product $\prod_{k = 0}^\infty (1 - (1 / 2)^{2k + 1})$
appearing in `pellConstant`. -/
theorem multipliable_pellConstant_factor :
    Multipliable (fun k : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (2 * k + 1)) :=
  TauCeti.multipliable_one_sub_pow_odd (by norm_num)

/-- As $j \to \infty$, `pellQSeries j (-1/2)` converges in $\mathbb{C}$ to
$1 - \mathcal{P}_{\mathrm{Pell}}$. -/
theorem tendsto_pellQSeries_neg_half :
    Filter.Tendsto (fun j : ℕ ↦ pellQSeries j (-1 / 2 : ℂ))
      Filter.atTop (nhds ((1 - pellConstant : ℝ) : ℂ)) := by
  have hreal : Filter.Tendsto (fun j : ℕ ↦ ∏ k ∈ Finset.range j, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (1 - pellConstant)) := by
    rw [pellConstant_def, sub_sub_cancel]
    exact multipliable_pellConstant_factor.tendsto_prod_tprod_nat
  exact ((Complex.continuous_ofReal.tendsto (1 - pellConstant)).comp hreal).congr fun j ↦
    (pellQSeries_neg_half_eq_ofReal_prod j).symm

/-- Hoelscher's $q$-series limit identity $\lim_{j \to \infty} (1 - F_j(-1/2)) =
\mathcal{P}_{\mathrm{Pell}}$ in $\mathbb{C}$. -/
theorem tendsto_one_sub_pellQSeries_neg_half :
    Filter.Tendsto (fun j : ℕ ↦ 1 - pellQSeries j (-1 / 2 : ℂ))
      Filter.atTop (nhds (pellConstant : ℂ)) := by
  have h := tendsto_const_nhds (x := (1 : ℂ)).sub tendsto_pellQSeries_neg_half
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel] using h

/-- Real-part form of Hoelscher's $q$-series limit identity:
$\lim_{j \to \infty} (1 - \mathrm{Re}(F_j(-1/2))) = \mathcal{P}_{\mathrm{Pell}}$ in $\mathbb{R}$. -/
theorem tendsto_one_sub_re_pellQSeries_neg_half :
    Filter.Tendsto (fun j : ℕ ↦ 1 - (pellQSeries j (-1 / 2 : ℂ)).re)
      Filter.atTop (nhds pellConstant) := by
  have hreal : Filter.Tendsto (fun j : ℕ ↦ ∏ k ∈ Finset.range j, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (1 - pellConstant)) := by
    rw [pellConstant_def, sub_sub_cancel]
    exact multipliable_pellConstant_factor.tendsto_prod_tprod_nat
  have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hreal).congr fun j ↦ by
    rw [← re_pellQSeries_neg_half]
  simpa only [sub_sub_cancel] using h

private lemma pellConstant_partial_prod_antitone {m n : ℕ} (hmn : m ≤ n) :
    (∏ k ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (2 * k + 1))) ≤
      ∏ k ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ k ∈ Finset.range (m + d), (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) :=
      Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr <|
        pow_le_one₀ (by norm_num) (by norm_num)
    have hle1 : 1 - (1 / 2 : ℝ) ^ (2 * (m + d) + 1) ≤ 1 :=
      sub_le_self 1 (by positivity)
    exact (mul_le_of_le_one_right hnn hle1).trans ih

private lemma one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (m : ℕ)
    (ha0 : ∀ k < m, 0 ≤ a k) (ha1 : ∀ k < m, a k ≤ 1) :
    1 - (∑ k ∈ Finset.range m, a k) ≤ ∏ k ∈ Finset.range m, (1 - a k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprev := ih (fun k hk ↦ ha0 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ ha1 k (Nat.lt_succ_of_lt hk))
    have hm0 : 0 ≤ a m := ha0 m (Nat.lt_succ_self m)
    have hm1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha1 m (Nat.lt_succ_self m))
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, a k :=
      Finset.sum_nonneg fun k hk ↦ ha0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    calc
      1 - (∑ k ∈ Finset.range m, a k + a m)
        ≤ (1 - ∑ k ∈ Finset.range m, a k) * (1 - a m) := by nlinarith
      _ ≤ (∏ k ∈ Finset.range m, (1 - a k)) * (1 - a m) :=
          mul_le_mul_of_nonneg_right hprev hm1

/-- Five-decimal lower bound $0.58057 < \mathcal{P}_{\mathrm{Pell}}$ for the Pell constant. -/
theorem pellConstant_gt_58057 : (58057 : ℝ) / 100000 < pellConstant := by
  have htprod_le :
      (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1))) ≤
        ∏ k ∈ Finset.range 8, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := by
    have hshift : Filter.Tendsto
        (fun m : ℕ ↦ ∏ k ∈ Finset.range (m + 8), (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))
        Filter.atTop (nhds (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))) :=
      (Filter.tendsto_add_atTop_iff_nat 8).mpr
        multipliable_pellConstant_factor.tendsto_prod_tprod_nat
    exact le_of_tendsto' hshift fun m ↦ pellConstant_partial_prod_antitone (Nat.le_add_left 8 m)
  have hnum : (∏ k ∈ Finset.range 8, (1 - (1 / 2 : ℝ) ^ (2 * k + 1))) <
      1 - (58057 : ℝ) / 100000 := by
    norm_num [Finset.prod_range_succ]
  rw [pellConstant_def]
  linarith

/-- Five-decimal upper bound $\mathcal{P}_{\mathrm{Pell}} < 0.58058$ for the Pell constant. -/
theorem pellConstant_lt_58058 : pellConstant < (58058 : ℝ) / 100000 := by
  set P4 : ℝ := ∏ k ∈ Finset.range 4, (1 - (1 / 2 : ℝ) ^ (2 * k + 1))
  have hP4_pos : 0 < P4 := by
    dsimp only [P4]
    norm_num [Finset.prod_range_succ]
  have htail : ∀ m : ℕ,
      P4 * (1 - (1 : ℝ) / 384) ≤
        ∏ k ∈ Finset.range (4 + m), (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := fun m ↦ by
    rw [Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left ?_ hP4_pos.le
    have hbern := one_sub_sum_le_prod_one_sub
      (fun k ↦ (1 / 2 : ℝ) ^ (2 * (4 + k) + 1)) m
      (fun k _ ↦ by positivity)
      (fun k _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
    have hgeom : (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (2 * (4 + k) + 1)) ≤ (1 : ℝ) / 384 := by
      have hrewrite : (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (2 * (4 + k) + 1)) =
          (1 / 512 : ℝ) * ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * (4 + k) + 1 = 9 + 2 * k by omega, pow_add, pow_mul]
        norm_num
      have htel : (3 / 4 : ℝ) * (∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k) =
          1 - (1 / 4 : ℝ) ^ m := by
        have h := geom_sum_mul_neg (1 / 4 : ℝ) m
        linarith
      have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
      rw [hrewrite]
      linarith
    linarith
  have htprod_ge :
      P4 * (1 - (1 : ℝ) / 384) ≤ ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) := by
    have hshift : Filter.Tendsto
        (fun m : ℕ ↦ ∏ k ∈ Finset.range (4 + m), (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))
        Filter.atTop (nhds (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * k + 1)))) := by
      simpa only [add_comm 4] using (Filter.tendsto_add_atTop_iff_nat 4).mpr
        multipliable_pellConstant_factor.tendsto_prod_tprod_nat
    exact ge_of_tendsto' hshift htail
  have hnum : 1 - P4 * (1 - (1 : ℝ) / 384) < (58058 : ℝ) / 100000 := by
    dsimp only [P4]
    norm_num [Finset.prod_range_succ]
  rw [pellConstant_def]
  linarith

/-- Strict positivity $0 < \mathcal{P}_{\mathrm{Pell}}$ of the Pell constant. -/
theorem pellConstant_pos : 0 < pellConstant :=
  lt_trans (by norm_num) pellConstant_gt_58057

/-- Strict upper bound $\mathcal{P}_{\mathrm{Pell}} < 1$ on the Pell constant. -/
theorem pellConstant_lt_one : pellConstant < 1 :=
  lt_trans pellConstant_lt_58058 (by norm_num)

/-! ### Odd-numerator subset-sum generating function, symmetry, and mode conjecture -/

/-- Number of subsets of the first $j$ positive odd integers $\{1, 3, \dots, 2j - 1\}$ whose
elements sum to $m$. -/
def oddSubsetSumCount (j m : ℕ) : ℕ :=
  ((Finset.range j).powerset.filter (fun S ↦ ∑ i ∈ S, (2 * i + 1) = m)).card

/-- Explicit filtered-powerset formula for `oddSubsetSumCount`. -/
theorem oddSubsetSumCount_def (j m : ℕ) :
    oddSubsetSumCount j m =
      ((Finset.range j).powerset.filter (fun S ↦ ∑ i ∈ S, (2 * i + 1) = m)).card := by
  rfl

private lemma sum_range_odd (j : ℕ) : ∑ i ∈ Finset.range j, (2 * i + 1) = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Palindromic symmetry $f_{O_j}(j^2 - m) = f_{O_j}(m)$ for $m \le j^2$ via complementation inside
$\{1, 3, \dots, 2j - 1\}$. -/
theorem oddSubsetSumCount_symm {j m : ℕ} (hm : m ≤ j ^ 2) :
    oddSubsetSumCount j (j ^ 2 - m) = oddSubsetSumCount j m := by
  rw [oddSubsetSumCount_def, oddSubsetSumCount_def]
  refine Finset.card_bij (fun S _ ↦ Finset.range j \ S) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    have hsplit : (∑ i ∈ Finset.range j \ S, (2 * i + 1)) + ∑ i ∈ S, (2 * i + 1) = j ^ 2 := by
      rw [Finset.sum_sdiff hS.1, sum_range_odd]
    refine ⟨Finset.sdiff_subset, ?_⟩
    omega
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
    have h1 := Finset.sdiff_sdiff_eq_self hS₁.1
    have h2 := Finset.sdiff_sdiff_eq_self hS₂.1
    rw [← h1, hEq, h2]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨Finset.range j \ T, ?_, Finset.sdiff_sdiff_eq_self hT.1⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    have hsplit : (∑ i ∈ Finset.range j \ T, (2 * i + 1)) + ∑ i ∈ T, (2 * i + 1) = j ^ 2 := by
      rw [Finset.sum_sdiff hT.1, sum_range_odd]
    refine ⟨Finset.sdiff_subset, ?_⟩
    omega

private lemma prod_range_one_add_X_pow_odd_eq_powerset (j : ℕ) :
    (∏ i ∈ Finset.range j, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * i + 1))) =
      ∑ S ∈ (Finset.range j).powerset,
        (Polynomial.X : Polynomial ℤ) ^ (∑ i ∈ S, (2 * i + 1)) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Polynomial generating-function identity
$\prod_{n = 1}^j (1 + X^{2n - 1}) = \sum_{m = 0}^{j^2} f_{O_j}(m) X^m$ in $\mathbb{Z}[X]$. -/
theorem prod_one_add_X_pow_odd (j : ℕ) :
    (∏ n ∈ Finset.Icc 1 j, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * n - 1))) =
      ∑ m ∈ Finset.range (j ^ 2 + 1),
        Polynomial.C (oddSubsetSumCount j m : ℤ) * Polynomial.X ^ m := by
  rw [prod_Icc_odd_eq_prod_range, prod_range_one_add_X_pow_odd_eq_powerset]
  have hmaps : ∀ S ∈ (Finset.range j).powerset,
      (∑ i ∈ S, (2 * i + 1)) ∈ Finset.range (j ^ 2 + 1) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_range]
    have hle : (∑ i ∈ S, (2 * i + 1)) ≤ ∑ i ∈ Finset.range j, (2 * i + 1) :=
      Finset.sum_le_sum_of_subset hS
    have htot := sum_range_odd j
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst :
      (∑ S ∈ (Finset.range j).powerset.filter (fun S ↦ ∑ i ∈ S, (2 * i + 1) = m),
          (Polynomial.X : Polynomial ℤ) ^ (∑ i ∈ S, (2 * i + 1))) =
        ∑ _S ∈ (Finset.range j).powerset.filter (fun S ↦ ∑ i ∈ S, (2 * i + 1) = m),
          (Polynomial.X : Polynomial ℤ) ^ m := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, Finset.sum_const, ← oddSubsetSumCount_def, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- Expansion of Hoelscher's double $q$-series `pellQSeries j q` as the odd-numerator subset-sum
generating polynomial $\sum_{m = 0}^{j^2} f_{O_j}(m) q^m$ for $q \ne 0$ and $q \ne -1$. -/
theorem pellQSeries_eq_sum_oddSubsetSumCount {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) (j : ℕ) :
    pellQSeries j q =
      ∑ m ∈ Finset.range (j ^ 2 + 1), (oddSubsetSumCount j m : ℂ) * q ^ m := by
  rw [pellQSeries_eq_prod_odd hq0 hq1 j]
  have heval := congrArg (Polynomial.aeval q) (prod_one_add_X_pow_odd j)
  simpa only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X, map_sum, map_mul,
    Polynomial.aeval_C, eq_intCast, Int.cast_natCast, map_natCast] using heval

/-- A list $l$ of natural numbers is unimodal if it is empty or admits a peak index $p$ up to which
$l$ is weakly increasing and from which $l$ is weakly decreasing. -/
def IsUnimodal (l : List ℕ) : Prop :=
  l = [] ∨ ∃ p : Fin l.length,
    (∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j]) ∧
      (∀ i j : Fin l.length, p ≤ i → i ≤ j → l[j] ≤ l[i])

/-- Explicit defining formula for `IsUnimodal`. -/
theorem isUnimodal_def (l : List ℕ) :
    IsUnimodal l =
      (l = [] ∨ ∃ p : Fin l.length,
        (∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p ≤ i → i ≤ j → l[j] ≤ l[i])) := by
  rfl

@[simp, grind =]
theorem isUnimodal_iff (l : List ℕ) :
    IsUnimodal l ↔
      l = [] ∨ ∃ p : Fin l.length,
        (∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p ≤ i → i ≤ j → l[j] ≤ l[i]) :=
  Iff.rfl

/-- Bridge between list unimodality `IsUnimodal` and `IsUnimodalFin` for nonempty lists. -/
theorem isUnimodal_iff_isUnimodalFin {l : List ℕ} (hl : l ≠ []) :
    IsUnimodal l ↔ IsUnimodalFin (fun i : Fin l.length ↦ l[i]) := by
  simp only [isUnimodal_iff, hl, false_or, isUnimodalFin_iff, isModeOfFin_iff]

/-- A list $l$ of natural numbers is bimodal if it is not unimodal and admits indices
$p_1 \le q \le p_2$ decomposing $l$ into weakly increasing, weakly decreasing, weakly increasing,
and weakly decreasing segments. -/
def IsBimodal (l : List ℕ) : Prop :=
  ¬ IsUnimodal l ∧ ∃ p₁ q p₂ : Fin l.length,
    p₁ ≤ q ∧ q ≤ p₂ ∧
      (∀ i j : Fin l.length, i ≤ j → j ≤ p₁ → l[i] ≤ l[j]) ∧
      (∀ i j : Fin l.length, p₁ ≤ i → i ≤ j → j ≤ q → l[j] ≤ l[i]) ∧
      (∀ i j : Fin l.length, q ≤ i → i ≤ j → j ≤ p₂ → l[i] ≤ l[j]) ∧
      (∀ i j : Fin l.length, p₂ ≤ i → i ≤ j → l[j] ≤ l[i])

/-- Explicit defining formula for `IsBimodal`. -/
theorem isBimodal_def (l : List ℕ) :
    IsBimodal l =
      (¬ IsUnimodal l ∧ ∃ p₁ q p₂ : Fin l.length,
        p₁ ≤ q ∧ q ≤ p₂ ∧
          (∀ i j : Fin l.length, i ≤ j → j ≤ p₁ → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p₁ ≤ i → i ≤ j → j ≤ q → l[j] ≤ l[i]) ∧
          (∀ i j : Fin l.length, q ≤ i → i ≤ j → j ≤ p₂ → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p₂ ≤ i → i ≤ j → l[j] ≤ l[i])) := by
  rfl

@[simp, grind =]
theorem isBimodal_iff (l : List ℕ) :
    IsBimodal l ↔
      ¬ IsUnimodal l ∧ ∃ p₁ q p₂ : Fin l.length,
        p₁ ≤ q ∧ q ≤ p₂ ∧
          (∀ i j : Fin l.length, i ≤ j → j ≤ p₁ → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p₁ ≤ i → i ≤ j → j ≤ q → l[j] ≤ l[i]) ∧
          (∀ i j : Fin l.length, q ≤ i → i ≤ j → j ≤ p₂ → l[i] ≤ l[j]) ∧
          (∀ i j : Fin l.length, p₂ ≤ i → i ≤ j → l[j] ≤ l[i]) :=
  Iff.rfl

/-- Sequence of coefficients $[q^{k j}] \prod_{n = 1}^j (1 + q^{2n - 1})$ for $1 \le k \le j - 1$,
counting subsets of $\{1, 3, \dots, 2j - 1\}$ summing to $k j$. -/
def oddMultipleCoeffs (j : ℕ) : List ℕ :=
  (List.range (j - 1)).map (fun r ↦ oddSubsetSumCount j ((r + 1) * j))

/-- Explicit list-map formula for `oddMultipleCoeffs`. -/
theorem oddMultipleCoeffs_def (j : ℕ) :
    oddMultipleCoeffs j =
      (List.range (j - 1)).map (fun r ↦ oddSubsetSumCount j ((r + 1) * j)) := by
  rfl

/-- Generating polynomial $G(q) = \sum_{k = 1}^{j - 1} f_{O_j}(k j) X^{k j}$ in $\mathbb{Z}[X]$
retaining the multiple-of-$j$ terms of $F(q)$ for $1 \le k \le j - 1$. -/
noncomputable def oddMultipleGeneratingPoly (j : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 (j - 1),
    Polynomial.C (oddSubsetSumCount j (k * j) : ℤ) * Polynomial.X ^ (k * j)

/-- Explicit finite-sum formula for `oddMultipleGeneratingPoly`. -/
theorem oddMultipleGeneratingPoly_def (j : ℕ) :
    oddMultipleGeneratingPoly j =
      ∑ k ∈ Finset.Icc 1 (j - 1),
        Polynomial.C (oddSubsetSumCount j (k * j) : ℤ) * Polynomial.X ^ (k * j) := by
  rfl

/-- The $m$-th coefficient of `oddMultipleGeneratingPoly j` equals $f_{O_j}(m)$ when $m = k j$
with $1 \le k \le j - 1$, and $0$ otherwise. -/
theorem coeff_oddMultipleGeneratingPoly (j m : ℕ) :
    (oddMultipleGeneratingPoly j).coeff m =
      if j ∣ m ∧ 1 ≤ m / j ∧ m / j ≤ j - 1 then (oddSubsetSumCount j m : ℤ) else 0 := by
  rw [oddMultipleGeneratingPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at h
      · exact hj
    rw [Finset.sum_eq_single (m / j)
      (fun k _ hne ↦ ite_eq_right_iff.mpr fun hm ↦
        absurd (by rw [hm, Nat.mul_div_cancel _ hj]) hne)
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr h.2) hnot)]
    simp only [Nat.div_mul_cancel h.1, ↓reduceIte]
  · refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hm ↦ absurd ?_ h
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
    have hj : 0 < j := by omega
    exact ⟨⟨k, by rw [hm, mul_comm]⟩,
      by rw [hm, Nat.mul_div_cancel _ hj]; exact ⟨hk1, hkj⟩⟩

/-- Filtered-sum equivalence connecting `oddMultipleGeneratingPoly j` directly to the
multiple-of-$j$ terms ($1 \le k \le j - 1$) of the full generating polynomial in
`prod_one_add_X_pow_odd`. -/
theorem oddMultipleGeneratingPoly_eq_sum_filter (j : ℕ) :
    oddMultipleGeneratingPoly j =
      ∑ m ∈ (Finset.range (j ^ 2 + 1)).filter (fun m ↦ j ∣ m ∧ 1 ≤ m / j ∧ m / j ≤ j - 1),
        Polynomial.C (oddSubsetSumCount j m : ℤ) * Polynomial.X ^ m := by
  rw [oddMultipleGeneratingPoly_def]
  refine Finset.sum_bij (fun k _ ↦ k * j) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hj : 0 < j := by omega
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ⟨k, mul_comm k j⟩, ?_⟩
    · have hkj : k * j ≤ j * j := Nat.mul_le_mul_right j (by omega)
      nlinarith
    · rwa [Nat.mul_div_cancel _ hj]
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    exact Nat.mul_right_cancel (by omega) h
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact ⟨m / j, Finset.mem_Icc.mpr hm.2.2, Nat.div_mul_cancel hm.2.1⟩

/-- Hoelscher's open conjecture that for every $j > 2$, the sequence `oddMultipleCoeffs j` of
positive multiple-of-$j$ coefficients below $j^2$ in $\prod_{n = 1}^j (1 + q^{2n - 1})$ is either
unimodal or bimodal. -/
def OddMultipleModeConjecture : Prop :=
  ∀ j : ℕ, 2 < j → IsUnimodal (oddMultipleCoeffs j) ∨ IsBimodal (oddMultipleCoeffs j)

/-- Explicit defining formula for `OddMultipleModeConjecture`. -/
theorem oddMultipleModeConjecture_def :
    OddMultipleModeConjecture =
      (∀ j : ℕ, 2 < j →
        IsUnimodal (oddMultipleCoeffs j) ∨ IsBimodal (oddMultipleCoeffs j)) := by
  rfl

@[simp, grind =]
theorem oddMultipleModeConjecture_iff :
    OddMultipleModeConjecture ↔
      ∀ j : ℕ, 2 < j →
        IsUnimodal (oddMultipleCoeffs j) ∨ IsBimodal (oddMultipleCoeffs j) :=
  Iff.rfl

/-- At $j = 4$, the multiple-of-$4$ odd-subset-sum coefficients for $k \in \{1, 2, 3\}$ equal
`[1, 2, 1]`. -/
theorem oddMultipleCoeffs_four : oddMultipleCoeffs 4 = [1, 2, 1] := by
  decide

/-- At $j = 4$, `oddMultipleCoeffs 4 = [1, 2, 1]` is unimodal. -/
theorem isUnimodal_oddMultipleCoeffs_four : IsUnimodal (oddMultipleCoeffs 4) := by
  rw [oddMultipleCoeffs_four, isUnimodal_iff]
  exact Or.inr ⟨⟨1, by decide⟩, by decide, by decide⟩

private lemma oddSubsetSumCount_six_six : oddSubsetSumCount 6 6 = 1 := by decide
private lemma oddSubsetSumCount_six_twelve : oddSubsetSumCount 6 12 = 3 := by decide
private lemma oddSubsetSumCount_six_eighteen : oddSubsetSumCount 6 18 = 2 := by decide

/-- At $j = 6$, the multiple-of-$6$ odd-subset-sum coefficients for $k \in \{1, 2, 3, 4, 5\}$ equal
`[1, 3, 2, 3, 1]`. -/
theorem oddMultipleCoeffs_six : oddMultipleCoeffs 6 = [1, 3, 2, 3, 1] := by
  have h24 : oddSubsetSumCount 6 24 = 3 := by
    have h := oddSubsetSumCount_symm (j := 6) (m := 12) (by decide)
    simpa using h.trans oddSubsetSumCount_six_twelve
  have h30 : oddSubsetSumCount 6 30 = 1 := by
    have h := oddSubsetSumCount_symm (j := 6) (m := 6) (by decide)
    simpa using h.trans oddSubsetSumCount_six_six
  rw [oddMultipleCoeffs_def]
  change [oddSubsetSumCount 6 6, oddSubsetSumCount 6 12, oddSubsetSumCount 6 18,
    oddSubsetSumCount 6 24, oddSubsetSumCount 6 30] = [1, 3, 2, 3, 1]
  rw [oddSubsetSumCount_six_six, oddSubsetSumCount_six_twelve, oddSubsetSumCount_six_eighteen,
    h24, h30]

/-- At $j = 6$, `oddMultipleCoeffs 6 = [1, 3, 2, 3, 1]` is not unimodal because the interior dip
$3 > 2 < 3$ obstructs any single peak. -/
theorem not_isUnimodal_oddMultipleCoeffs_six : ¬ IsUnimodal (oddMultipleCoeffs 6) := by
  rw [oddMultipleCoeffs_six, isUnimodal_iff]
  rintro (h0 | ⟨p, hinc, hdec⟩)
  · exact absurd h0 (by decide)
  · rcases le_total p ⟨2, by decide⟩ with hp | hp
    · have hbad : ([1, 3, 2, 3, 1] : List ℕ)[(⟨3, by decide⟩ : Fin 5)] ≤
          ([1, 3, 2, 3, 1] : List ℕ)[(⟨2, by decide⟩ : Fin 5)] :=
        hdec ⟨2, by decide⟩ ⟨3, by decide⟩ hp (by decide)
      exact absurd hbad (by decide)
    · have hbad : ([1, 3, 2, 3, 1] : List ℕ)[(⟨1, by decide⟩ : Fin 5)] ≤
          ([1, 3, 2, 3, 1] : List ℕ)[(⟨2, by decide⟩ : Fin 5)] :=
        hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) hp
      exact absurd hbad (by decide)

/-- At $j = 6$, `oddMultipleCoeffs 6 = [1, 3, 2, 3, 1]` is genuinely bimodal with peaks at indices
$1$ and $3$ and valley at index $2$. -/
theorem isBimodal_oddMultipleCoeffs_six : IsBimodal (oddMultipleCoeffs 6) := by
  have hnot := not_isUnimodal_oddMultipleCoeffs_six
  rw [oddMultipleCoeffs_six] at hnot ⊢
  rw [isBimodal_def]
  exact ⟨hnot, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- For every $j > 2$, at least one subset of $\{1, 3, \dots, 2j - 1\}$ sums to $j$. -/
theorem one_le_oddSubsetSumCount_self {j : ℕ} (hj : 2 < j) : 1 ≤ oddSubsetSumCount j j := by
  rw [oddSubsetSumCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · exact ⟨{0, m - 1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega,
      by rw [Finset.sum_pair (by omega)]; omega⟩⟩
  · exact ⟨{m}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ by
      simp only [Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega,
      by rw [Finset.sum_singleton]⟩⟩

private lemma oddMultipleCoeffs_head_le {j : ℕ} (hj : 2 < j) :
    ∃ h : 0 < (oddMultipleCoeffs j).length,
      oddSubsetSumCount j 0 ≤ (oddMultipleCoeffs j)[0]'h := by
  refine ⟨by simp only [oddMultipleCoeffs_def, List.length_map, List.length_range]; omega, ?_⟩
  have h0 : oddSubsetSumCount j 0 = 1 := by
    rw [oddSubsetSumCount_def, show (Finset.range j).powerset.filter
        (fun S ↦ ∑ i ∈ S, (2 * i + 1) = 0) = {∅} by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.sum_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
      exact ⟨fun ⟨_, hS⟩ i hi ↦ by have := hS i hi; omega,
        fun hS ↦ ⟨fun i hi ↦ absurd hi (hS i), fun i hi ↦ absurd hi (hS i)⟩⟩,
      Finset.card_singleton]
  simp only [h0, oddMultipleCoeffs_def, List.getElem_map, List.getElem_range, zero_add, one_mul]
  exact one_le_oddSubsetSumCount_self hj

private lemma val_sub_one_lt {a : ℕ} {l : List ℕ} (hl : 0 < l.length)
    (x : Fin (a :: l).length) : x.val - 1 < l.length := by
  have hx := x.isLt
  simp only [List.length_cons] at hx
  omega

private lemma cons_inc {a : ℕ} {l : List ℕ} (hl : 0 < l.length) (hal : a ≤ l[0])
    {p : Fin l.length} (h : ∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j])
    (i j : Fin (a :: l).length) (hij : i ≤ j) (hjp : j ≤ p.succ) :
    (a :: l)[i] ≤ (a :: l)[j] :=
  Fin.cases (Fin.cases (fun _ _ ↦ le_rfl) (fun j' _ hjp ↦
    hal.trans (h ⟨0, hl⟩ j' (Nat.zero_le _) (Fin.succ_le_succ_iff.mp hjp))) j)
    (fun i' ↦ Fin.cases (fun hij _ ↦ absurd hij (by simp)) (fun j' hij hjp ↦
      h i' j' (Fin.succ_le_succ_iff.mp hij) (Fin.succ_le_succ_iff.mp hjp)) j) i hij hjp

private lemma clamp_seg {a : ℕ} {l : List ℕ} (R : ℕ → ℕ → Prop) (hr : ∀ z, R z z)
    {x y : Fin (a :: l).length} (hl : 0 < l.length)
    (h : ∀ i j : Fin (a :: l).length, x ≤ i → i ≤ j → j ≤ y → R (a :: l)[i] (a :: l)[j])
    {i j : Fin l.length} (hi : (⟨x.val - 1, val_sub_one_lt hl x⟩ : Fin l.length) ≤ i)
    (hij : i ≤ j) (hj : j ≤ ⟨y.val - 1, val_sub_one_lt hl y⟩) : R l[i] l[j] :=
  (eq_or_lt_of_le hij).elim (fun e ↦ e ▸ hr _) fun hlt ↦ h i.succ j.succ
    (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hi; dsimp at *; omega))
    (Fin.succ_le_succ_iff.mpr hij) (Fin.le_iff_val_le_val.mpr (by
      have := Fin.lt_def.mp hlt; have := Fin.le_iff_val_le_val.mp hj; dsimp at *; omega))

private lemma cons_seg {a : ℕ} {l : List ℕ} (R : ℕ → ℕ → Prop) {x y : Fin l.length}
    (h : ∀ i j : Fin l.length, x ≤ i → i ≤ j → j ≤ y → R l[i] l[j])
    {i j : Fin (a :: l).length} (hi : x.succ ≤ i) (hij : i ≤ j) (hj : j ≤ y.succ) :
    R (a :: l)[i] (a :: l)[j] :=
  Fin.cases (fun hi _ _ ↦ absurd hi (by simp))
    (fun i' ↦ Fin.cases (fun _ hij _ ↦ absurd hij (by simp))
      (fun j' hi hij hj ↦ h i' j' (Fin.succ_le_succ_iff.mp hi) (Fin.succ_le_succ_iff.mp hij)
        (Fin.succ_le_succ_iff.mp hj)) j) i hi hij hj

private lemma cons_tail {a : ℕ} {l : List ℕ} (R : ℕ → ℕ → Prop) {x : Fin l.length}
    (h : ∀ i j : Fin l.length, x ≤ i → i ≤ j → R l[i] l[j])
    {i j : Fin (a :: l).length} (hi : x.succ ≤ i) (hij : i ≤ j) :
    R (a :: l)[i] (a :: l)[j] :=
  Fin.cases (fun hi _ ↦ absurd hi (by simp))
    (fun i' ↦ Fin.cases (fun _ hij ↦ absurd hij (by simp))
      (fun j' hi hij ↦ h i' j' (Fin.succ_le_succ_iff.mp hi) (Fin.succ_le_succ_iff.mp hij)) j)
    i hi hij

/-- Prepending $f_{O_j}(0) = 1$ ($k = 0$) to `oddMultipleCoeffs j` preserves unimodality
for every $j > 2$. -/
theorem isUnimodal_zero_cons_oddMultipleCoeffs_iff {j : ℕ} (hj : 2 < j) :
    IsUnimodal (oddSubsetSumCount j 0 :: oddMultipleCoeffs j) ↔
      IsUnimodal (oddMultipleCoeffs j) := by
  obtain ⟨hl, hal⟩ := oddMultipleCoeffs_head_le hj
  simp only [isUnimodal_iff, List.cons_ne_nil, List.ne_nil_of_length_pos hl, false_or]
  exact ⟨fun ⟨p, h1, h2⟩ ↦ ⟨⟨p.val - 1, val_sub_one_lt hl p⟩,
    fun i j hij hj ↦ clamp_seg (· ≤ ·) (fun _ ↦ le_rfl)
      (x := ⟨0, by simp⟩) hl (fun _ _ _ ↦ h1 _ _) (Nat.zero_le _) hij hj,
    fun i j hi hij ↦ h2 i.succ j.succ
      (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hi; dsimp at *; omega))
      (Fin.succ_le_succ_iff.mpr hij)⟩,
    fun ⟨p, h1, h2⟩ ↦ ⟨p.succ, cons_inc hl hal h1,
      fun i j hi hij ↦ cons_tail (fun u v ↦ v ≤ u) h2 hi hij⟩⟩

/-- Prepending $f_{O_j}(0) = 1$ ($k = 0$) to `oddMultipleCoeffs j` preserves bimodality
for every $j > 2$. -/
theorem isBimodal_zero_cons_oddMultipleCoeffs_iff {j : ℕ} (hj : 2 < j) :
    IsBimodal (oddSubsetSumCount j 0 :: oddMultipleCoeffs j) ↔
      IsBimodal (oddMultipleCoeffs j) := by
  obtain ⟨hl, hal⟩ := oddMultipleCoeffs_head_le hj
  simp only [isBimodal_iff, isUnimodal_zero_cons_oddMultipleCoeffs_iff hj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p₁, q, p₂, h1, h2, hi1, hd1, hi2, hd2⟩ ↦
    ⟨⟨p₁.val - 1, val_sub_one_lt hl p₁⟩, ⟨q.val - 1, val_sub_one_lt hl q⟩,
      ⟨p₂.val - 1, val_sub_one_lt hl p₂⟩,
      Nat.sub_le_sub_right h1 1, Nat.sub_le_sub_right h2 1,
      fun i j hij hj ↦ clamp_seg (· ≤ ·) (fun _ ↦ le_rfl) (x := ⟨0, by simp⟩) hl
        (fun _ _ _ ↦ hi1 _ _) (Nat.zero_le _) hij hj,
      fun i j hi hij hj ↦ clamp_seg (fun u v ↦ v ≤ u) (fun _ ↦ le_rfl) hl hd1 hi hij hj,
      fun i j hi hij hj ↦ clamp_seg (· ≤ ·) (fun _ ↦ le_rfl) hl hi2 hi hij hj,
      fun i j hi hij ↦ hd2 i.succ j.succ
        (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hi; dsimp at *; omega))
        (Fin.succ_le_succ_iff.mpr hij)⟩,
    fun ⟨p₁, q, p₂, h1, h2, hi1, hd1, hi2, hd2⟩ ↦
      ⟨p₁.succ, q.succ, p₂.succ, Fin.succ_le_succ_iff.mpr h1, Fin.succ_le_succ_iff.mpr h2,
        cons_inc hl hal hi1,
        fun i j hi hij hj ↦ cons_seg (fun u v ↦ v ≤ u) hd1 hi hij hj,
        fun i j hi hij hj ↦ cons_seg (· ≤ ·) hi2 hi hij hj,
        fun i j hi hij ↦ cons_tail (fun u v ↦ v ≤ u) hd2 hi hij⟩⟩

end Papers.arxiv_2102_07083
