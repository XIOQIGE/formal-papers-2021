module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1,
   https://arxiv.org/abs/2103.08015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08015.ExponentialGenFun

/-!
# Chebyshev–Fibonacci Binomial Identities via Exponential Generating Functions

This module formalizes Theorems 5, 6, and 7 of Section 4 of Robert Frontczak and Taras Goy,
*Chebyshev-Fibonacci polynomial relations using generating functions* (`arXiv:2103.08015v1`),
obtained by extracting `z ^ n / n!` coefficients from the exponential generating function
functional equations in `Papers.arxiv_2103_08015.ExponentialGenFun`.

## Main declarations

* Theorem 5 (``, ``) and Erratum 3 (`main.tex` lines 292–300):
  `ChebyshevFibonacci.sum_choose_chebyshevT_eq_sum_choose_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly`,
  `ChebyshevFibonacci.erratum_thm5_eq1_counterexample`, and
  `ChebyshevFibonacci.erratum_thm5_eq2_counterexample` (refuting the printed upper limit `n - 1`
  at `n = 1, x = 2`, which omits the `k = n` summand `2 ^ n * F_n(x)`).
* Theorem 6 (``, ``, `main.tex` lines 330–342):
  `ChebyshevFibonacci.sum_choose_chebyshevT_odd_eq_sum_choose_fibonacciPoly_odd` and
  `ChebyshevFibonacci.sum_choose_chebyshevU_odd_eq_sum_choose_fibonacciPoly_odd`.
* Theorem 7 (`main.tex` lines 356–367):
  `ChebyshevFibonacci.sum_choose_chebyshevT_even_eq_sum_choose_fibonacciPoly_even` and
  `ChebyshevFibonacci.sum_choose_chebyshevU_even_eq_sum_choose_fibonacciPoly_even`.

## Source correspondence

* `main.tex` Section 4, Theorem 5 (``,
  ``, lines 292–300):
  `ChebyshevFibonacci.sum_choose_chebyshevT_eq_sum_choose_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly`,
  `ChebyshevFibonacci.erratum_thm5_eq1_counterexample`,
  `ChebyshevFibonacci.erratum_thm5_eq2_counterexample`.
* `main.tex` Section 4, Theorem 6 (``,
  ``, lines 330–342):
  `ChebyshevFibonacci.sum_choose_chebyshevT_odd_eq_sum_choose_fibonacciPoly_odd`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_odd_eq_sum_choose_fibonacciPoly_odd`.
* `main.tex` Section 4, Theorem 7 (lines 356–367):
  `ChebyshevFibonacci.sum_choose_chebyshevT_even_eq_sum_choose_fibonacciPoly_even`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_even_eq_sum_choose_fibonacciPoly_even`.

## Formalization Notes

* Erratum 3 (`main.tex` Section 4, Theorem 5, lines 296 and 298):
  the printed upper summation bound `n - 1` on the right-hand sides of `` and
  `` omits the `k = n` summand `2 ^ n * F_n(x)` (present in the proof's unsimplified
  identities on lines 317–318). Refuted at `(n, x) = (1, 2)` (`2 ≠ 0`) in
  `ChebyshevFibonacci.erratum_thm5_eq1_counterexample` and
  `ChebyshevFibonacci.erratum_thm5_eq2_counterexample`, and repaired with upper bound `n`
  (`Finset.Icc 1 n`) in `ChebyshevFibonacci.sum_choose_chebyshevT_eq_sum_choose_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split`, and
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly`.
-/

public section

namespace Papers.arxiv_2103_08015

namespace ChebyshevFibonacci

open _root_.Polynomial

/-! ### Coefficient extraction and summation helpers -/

private lemma sqrt_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h; apply hz; rw [← complex_sqrt_sq z, h]; norm_num

private lemma factorial_mul_inv_factorial_rat (n : ℕ) :
    (n.factorial : ℂ) * algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ ℂ) n.factorial, ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma coeff_of_factorial_mul_coeff {S : PowerSeries ℂ} {a : ℕ → ℂ}
    (h : ∀ m, (m.factorial : ℂ) * PowerSeries.coeff m S = a m) (m : ℕ) :
    PowerSeries.coeff m S = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * a m := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [h m, ← mul_assoc, factorial_mul_inv_factorial_rat, one_mul]

private lemma factorial_mul_coeff_mul {a b : ℕ → ℂ} {f g : PowerSeries ℂ}
    (hf : ∀ m, PowerSeries.coeff m f = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * a m)
    (hg : ∀ m, PowerSeries.coeff m g = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * b m)
    (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k * b (n - k) := by
  have hf_eq : f = PowerSeries.egf a := by ext m; rw [hf m, PowerSeries.coeff_egf]
  have hg_eq : g = PowerSeries.egf b := by ext m; rw [hg m, PowerSeries.coeff_egf]
  rw [hf_eq, hg_eq, PowerSeries.egf_mul, PowerSeries.coeff_egf, ← mul_assoc,
    factorial_mul_inv_factorial_rat, one_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (n.choose i : ℂ) * a i * b j) n]

private lemma factorial_mul_coeff_mul_rev {a b : ℕ → ℂ} {f g : PowerSeries ℂ}
    (hf : ∀ m, PowerSeries.coeff m f = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * a m)
    (hg : ∀ m, PowerSeries.coeff m g = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * b m)
    (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a (n - k) * b k := by
  rw [factorial_mul_coeff_mul hf hg n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]

private lemma factorial_mul_coeff_coshSeries (a : ℂ) (m : ℕ) :
    (m.factorial : ℂ) * PowerSeries.coeff m (coshSeries a) =
      (1 / 2 : ℂ) * a ^ m * (1 + (-1 : ℂ) ^ m) := by
  rw [coeff_coshSeries, ← mul_assoc, factorial_mul_inv_factorial_rat, one_mul,
    neg_eq_neg_one_mul, mul_pow]; ring

private lemma factorial_mul_coeff_sinhSeries (a : ℂ) (m : ℕ) :
    (m.factorial : ℂ) * PowerSeries.coeff m (sinhSeries a) =
      (1 / 2 : ℂ) * a ^ m * (1 - (-1 : ℂ) ^ m) := by
  rw [coeff_sinhSeries, ← mul_assoc, factorial_mul_inv_factorial_rat, one_mul,
    neg_eq_neg_one_mul, mul_pow]; ring

private lemma coeff_coshSeries_simple (a : ℂ) :
    ∀ m, PowerSeries.coeff m (coshSeries a) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * ((1 / 2 : ℂ) * a ^ m * (1 + (-1 : ℂ) ^ m)) :=
  coeff_of_factorial_mul_coeff (factorial_mul_coeff_coshSeries a)

private lemma coeff_sinhSeries_simple (a : ℂ) :
    ∀ m, PowerSeries.coeff m (sinhSeries a) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * ((1 / 2 : ℂ) * a ^ m * (1 - (-1 : ℂ) ^ m)) :=
  coeff_of_factorial_mul_coeff (factorial_mul_coeff_sinhSeries a)

private lemma coeff_x_sinh_add_sqrt4_cosh (x a : ℂ) :
    ∀ m, PowerSeries.coeff m
        (x • sinhSeries a + Complex.sqrt (x ^ 2 + 4) • coshSeries a) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) *
        (a ^ m * (rho x - (-1 : ℂ) ^ m * sigma x)) :=
  coeff_of_factorial_mul_coeff fun m ↦ by
    rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (m.factorial : ℂ) x, factorial_mul_coeff_sinhSeries,
      mul_left_comm (m.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)), factorial_mul_coeff_coshSeries,
      rho_def, sigma_def]; ring

private lemma coeff_x_cosh_add_sqrt1_sinh (x a : ℂ) :
    ∀ m, PowerSeries.coeff m
        (x • coshSeries a + Complex.sqrt (x ^ 2 - 1) • sinhSeries a) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) *
        ((1 / 2 : ℂ) * a ^ m * (alpha x + (-1 : ℂ) ^ m * beta x)) :=
  coeff_of_factorial_mul_coeff fun m ↦ by
    rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (m.factorial : ℂ) x, factorial_mul_coeff_coshSeries,
      mul_left_comm (m.factorial : ℂ) (Complex.sqrt (x ^ 2 - 1)), factorial_mul_coeff_sinhSeries,
      alpha_def, beta_def]; ring

private lemma coeff_x_sinh_add_sqrt1_cosh (x a : ℂ) :
    ∀ m, PowerSeries.coeff m
        (x • sinhSeries a + Complex.sqrt (x ^ 2 - 1) • coshSeries a) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) *
        ((1 / 2 : ℂ) * a ^ m * (alpha x - (-1 : ℂ) ^ m * beta x)) :=
  coeff_of_factorial_mul_coeff fun m ↦ by
    rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (m.factorial : ℂ) x, factorial_mul_coeff_sinhSeries,
      mul_left_comm (m.factorial : ℂ) (Complex.sqrt (x ^ 2 - 1)), factorial_mul_coeff_coshSeries,
      alpha_def, beta_def]; ring

private lemma coeff_alpha_sq_sub_beta_sq_exp (x a : ℂ) :
    ∀ m, PowerSeries.coeff m
        (alpha x ^ 2 • PowerSeries.rescale a (PowerSeries.exp ℂ) -
          beta x ^ 2 • PowerSeries.rescale (-a) (PowerSeries.exp ℂ)) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) *
        (a ^ m * (alpha x ^ 2 - (-1 : ℂ) ^ m * beta x ^ 2)) :=
  coeff_of_factorial_mul_coeff fun m ↦ by
    rw [map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul, mul_sub,
      mul_left_comm (m.factorial : ℂ) (alpha x ^ 2), mul_left_comm (m.factorial : ℂ) (a ^ m),
      mul_left_comm (m.factorial : ℂ) (beta x ^ 2), mul_left_comm (m.factorial : ℂ) ((-a) ^ m),
      factorial_mul_inv_factorial_rat, mul_one, mul_one, neg_eq_neg_one_mul, mul_pow]; ring

private lemma coeff_rescale_egf {S : PowerSeries ℂ} {a : ℕ → ℂ}
    (h : ∀ m, PowerSeries.coeff m S = algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * a m)
    (r : ℂ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.rescale r S) =
      algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) * (r ^ m * a m) := by
  rw [PowerSeries.coeff_rescale, h m]; ring

private lemma sum_range_succ_eq_sum_Icc_of_zero (n : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  have h : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.sum_insert (by simp), hf, zero_add]

private lemma sum_Icc_eq_add_sum_Icc_sub_one {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 n, f k = f n + ∑ k ∈ Finset.Icc 1 (n - 1), f k := by
  have hunion : insert n (Finset.Icc 1 (n - 1)) = Finset.Icc 1 n := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-! ### Polynomial-extension and algebraic helpers -/

private lemma sqrt_eval_pow_two_mul (P : ℂ[X]) (x : ℂ) (m : ℕ) :
    (Complex.sqrt (P.eval x)) ^ (2 * m) = (P ^ m).eval x := by
  rw [pow_mul, complex_sqrt_sq, Polynomial.eval_pow]

private lemma one_sub_neg_one_pow_mul_sqrt_pow (P : ℂ[X]) (x : ℂ) (d : ℕ) :
    (1 - (-1 : ℂ) ^ d) * (Complex.sqrt (P.eval x)) ^ (d - 1) =
      (1 - (-1 : ℂ) ^ d) * (P ^ ((d - 1) / 2)).eval x := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h0 : (1 - (-1 : ℂ) ^ (m + m)) = 0 := by
      conv_lhs => rw [← two_mul, pow_mul]; norm_num
    rw [h0, zero_mul, zero_mul]
  · rw [show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega,
      sqrt_eval_pow_two_mul]

private lemma one_add_neg_one_pow_mul_sqrt_pow (P : ℂ[X]) (x : ℂ) (d : ℕ) :
    (1 + (-1 : ℂ) ^ d) * (Complex.sqrt (P.eval x)) ^ d =
      (1 + (-1 : ℂ) ^ d) * (P ^ (d / 2)).eval x := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega, sqrt_eval_pow_two_mul]
  · have h0 : (1 + (-1 : ℂ) ^ (2 * m + 1)) = 0 := by rw [pow_succ, pow_mul]; norm_num
    rw [h0, zero_mul, zero_mul]

private lemma alpha_sub_neg_one_pow_beta_mul_sqrt_pow (x : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    (Complex.sqrt (x ^ 2 - 1)) ^ (d - 1) * (alpha x - (-1 : ℂ) ^ d * beta x) =
      if Even d then
        2 * ((X ^ 2 - 1 : ℂ[X]) ^ (d / 2)).eval x
      else
        2 * x * ((X ^ 2 - 1 : ℂ[X]) ^ ((d - 1) / 2)).eval x := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)]
    have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
      conv_lhs => rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul, alpha_sub_beta]
    rcases m with _ | m
    · omega
    · rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega,
        show (m + 1 + (m + 1)) / 2 = m + 1 by omega]
      calc (Complex.sqrt (x ^ 2 - 1)) ^ (2 * m + 1) * (2 * Complex.sqrt (x ^ 2 - 1))
          = 2 * ((Complex.sqrt (x ^ 2 - 1)) ^ (2 * m) * (Complex.sqrt (x ^ 2 - 1)) ^ 2) := by
            rw [pow_succ', sq]; ring
        _ = 2 * ((X ^ 2 - 1 : ℂ[X]) ^ (m + 1)).eval x := by
            rw [pow_mul, complex_sqrt_sq, pow_succ']; simp; ring
  · have hodd : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim)]
    have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow, neg_one_mul, sub_neg_eq_add, alpha_add_beta,
      show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega,
      pow_mul, complex_sqrt_sq]; simp; ring

private lemma poly_eq_of_eq_on_nat_add_three {P Q : ℂ[X]}
    (h : ∀ m : ℕ, P.eval ((m : ℂ) + 3) = Q.eval ((m : ℂ) + 3)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := Set.range fun m : ℕ ↦ (m : ℂ) + 3) ?_
    (Set.infinite_range_of_injective fun _ _ h' ↦ Nat.cast_injective (add_right_cancel h'))
  rintro _ ⟨m, rfl⟩; exact h m

private lemma nat_add_three_ne_zero (m : ℕ) : (m : ℂ) + 3 ≠ 0 := by
  rw [show (m : ℂ) + 3 = ((m + 3 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma nat_add_three_sq_sub_one_ne_zero (m : ℕ) : ((m : ℂ) + 3) ^ 2 - 1 ≠ 0 := by
  rw [show ((m : ℂ) + 3) ^ 2 - 1 = ((m ^ 2 + 6 * m + 8 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma nat_add_three_sq_add_two_ne_zero (m : ℕ) : ((m : ℂ) + 3) ^ 2 + 2 ≠ 0 := by
  rw [show ((m : ℂ) + 3) ^ 2 + 2 = ((m ^ 2 + 6 * m + 11 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma nat_add_three_sq_add_four_ne_zero (m : ℕ) : ((m : ℂ) + 3) ^ 2 + 4 ≠ 0 := by
  rw [show ((m : ℂ) + 3) ^ 2 + 4 = ((m ^ 2 + 6 * m + 13 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma two_mul_nat_add_three_sq_sub_one_ne_zero (m : ℕ) :
    2 * ((m : ℂ) + 3) ^ 2 - 1 ≠ 0 := by
  rw [show 2 * ((m : ℂ) + 3) ^ 2 - 1 = ((2 * m ^ 2 + 12 * m + 17 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma sqrt_pow_sub_eq_mul_sqrt_pow_sub_one {z : ℂ} {n k : ℕ} (hk : k < n) :
    (Complex.sqrt z) ^ (n - k) = Complex.sqrt z * (Complex.sqrt z) ^ (n - 1 - k) := by
  conv_lhs => rw [show n - k = (n - 1 - k) + 1 by omega]
  rw [pow_succ]; ring

private lemma half_pow_cancel_lhs {n k : ℕ} (hkn : k ≤ n) :
    (1 / 2 : ℂ) ^ k * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (n - k)) = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n := by
  rw [mul_left_comm ((1 / 2 : ℂ) ^ k), ← pow_add, show k + (n - k) = n by omega]

private lemma half_pow_cancel_rhs {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (n - k) = (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ (k - 1) := by
  have hn : n = (n - k) + 1 + (k - 1) := by omega
  conv_rhs => rw [hn, pow_add, pow_add, pow_one, mul_assoc]
  rw [show (1 / 2 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (k - 1) = 1 by rw [← mul_pow]; norm_num]; ring

private lemma pow_mul_pow_inv_sub {a : ℂ} (ha : a ≠ 0) {u v w : ℕ} (h : u + v = w) :
    a ^ w * (a ^ v)⁻¹ = a ^ u := by
  rw [← h, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero v ha), mul_one]

/-! ### Theorem 5 and Erratum 3 -/

private noncomputable def thm5LHSPoly (n : ℕ) (S : ℕ → ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range n,
    C ((n.choose k : ℂ) * (1 - (-1 : ℂ) ^ (n - k))) * (X ^ 2 + 4) ^ ((n - k - 1) / 2) * S k

private lemma eval_thm5LHSPoly (n : ℕ) (S : ℕ → ℂ[X]) (z : ℂ) :
    (thm5LHSPoly n S).eval z =
      ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (z ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (S k).eval z := by
  simp only [thm5LHSPoly, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq := one_sub_neg_one_pow_mul_sqrt_pow (X ^ 2 + 4) z (n - k)
  simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hsq ⊢
  rw [show n - 1 - k = n - k - 1 by omega]
  linear_combination (n.choose k : ℂ) * (S k).eval z * hsq.symm

private lemma sum_choose_thm5_lhs_rewrite (x w : ℂ) (n : ℕ) (S : ℕ → ℂ) :
    (2 * w) * ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * ((1 / 2 : ℂ) ^ k * S k) *
          ((1 / 2 : ℂ) * (Complex.sqrt (x ^ 2 + 4) / 2) ^ (n - k) *
            (1 - (-1 : ℂ) ^ (n - k))) =
      w * Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) ^ n * ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * S k := by
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt := Finset.mem_range.mp hk
  rw [show Complex.sqrt (x ^ 2 + 4) / 2 = Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) by ring,
    mul_pow, sqrt_pow_sub_eq_mul_sqrt_pow_sub_one hlt]
  calc _ = ((1 / 2 : ℂ) ^ k * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (n - k))) *
            (2 * w * Complex.sqrt (x ^ 2 + 4) * (n.choose k : ℂ) *
              (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) * (1 - (-1 : ℂ) ^ (n - k)) * S k) := by ring
    _ = _ := by rw [half_pow_cancel_lhs (Nat.le_of_lt hlt)]; ring

private lemma sum_choose_thm5_rhs_rewrite (x : ℂ) (n m : ℕ) (hm : m < n) (d F : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 m,
        (n.choose k : ℂ) *
          ((1 / 2 : ℂ) * (Complex.sqrt (x ^ 2 - 1) / 2) ^ (n - k) * d k) * F k =
      Complex.sqrt (x ^ 2 - 1) * (1 / 2 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 m,
        (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) *
          (Complex.sqrt (x ^ 2 - 1)) ^ (n - 1 - k) * d k * F k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [show Complex.sqrt (x ^ 2 - 1) / 2 = Complex.sqrt (x ^ 2 - 1) * (1 / 2 : ℂ) by ring,
    mul_pow, sqrt_pow_sub_eq_mul_sqrt_pow_sub_one (by omega : k < n)]
  calc _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (n - k)) *
            ((n.choose k : ℂ) * Complex.sqrt (x ^ 2 - 1) *
              (Complex.sqrt (x ^ 2 - 1)) ^ (n - 1 - k) * d k * F k) := by ring
    _ = _ := by rw [half_pow_cancel_rhs hk.1 (by omega)]; ring

private lemma sum_choose_chebyshevT_eq_of_ne {x : ℂ} (hx4 : x ^ 2 + 4 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  have hcoeff := congrArg (fun S ↦ (n.factorial : ℂ) * PowerSeries.coeff n S)
    (tauSeries_functional_eq x)
  rw [PowerSeries.coeff_smul, smul_eq_mul, mul_left_comm (n.factorial : ℂ) (2 : ℂ),
    factorial_mul_coeff_mul (coeff_rescale_egf (coeff_tauSeries x) (1 / 2 : ℂ))
      (coeff_sinhSeries_simple (Complex.sqrt (x ^ 2 + 4) / 2)) n,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)),
    factorial_mul_coeff_mul (coeff_phiSeries x)
      (coeff_coshSeries_simple (Complex.sqrt (x ^ 2 - 1) / 2)) n,
    Finset.sum_range_succ, sum_range_succ_eq_sum_Icc_of_zero n _ (by simp)] at hcoeff
  simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero] at hcoeff
  have hL := sum_choose_thm5_lhs_rewrite x 1 n
    (fun k ↦ (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval x)
  simp only [mul_one, one_mul] at hL
  have hR :
      Complex.sqrt (x ^ 2 + 4) * ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) * (Polynomial.fibonacciPoly ℂ k).eval x *
            ((1 / 2 : ℂ) * (Complex.sqrt (x ^ 2 - 1) / 2) ^ (n - k) *
              (1 + (-1 : ℂ) ^ (n - k))) =
        Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - k) *
            (1 + (-1 : ℂ) ^ (n - k)) * (Polynomial.fibonacciPoly ℂ k).eval x := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show Complex.sqrt (x ^ 2 - 1) / 2 = Complex.sqrt (x ^ 2 - 1) * (1 / 2 : ℂ) by ring, mul_pow]
    calc _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (n - k)) *
              (Complex.sqrt (x ^ 2 + 4) * (n.choose k : ℂ) * (Polynomial.fibonacciPoly ℂ k).eval x *
                (Complex.sqrt (x ^ 2 - 1)) ^ (n - k) * (1 + (-1 : ℂ) ^ (n - k))) := by ring
      _ = _ := by rw [half_pow_cancel_rhs hk.1 hk.2]; ring
  rw [hL, hR] at hcoeff
  exact mul_left_cancel₀
    (mul_ne_zero (sqrt_ne_zero_of_ne hx4) (pow_ne_zero n (by norm_num : (1 / 2 : ℂ) ≠ 0))) hcoeff

/-- Binomial Chebyshev–Fibonacci identity of the first kind, repaired with upper summation bound
`n` (`Finset.Icc 1 n`) and holding for all `x : ℂ`. -/
theorem sum_choose_chebyshevT_eq_sum_choose_fibonacciPoly (x : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  let Q : ℂ[X] := ∑ k ∈ Finset.Icc 1 n,
    C ((n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (1 + (-1 : ℂ) ^ (n - k))) *
      (X ^ 2 - 1) ^ ((n - k) / 2) * fibonacciPoly ℂ k
  have hQ : ∀ z : ℂ, Q.eval z = ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (z ^ 2 - 1)) ^ (n - k) *
        (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ k).eval z := by
    intro z; simp only [Q, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq := one_add_neg_one_pow_mul_sqrt_pow (X ^ 2 - 1) z (n - k)
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hsq ⊢
    linear_combination (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (fibonacciPoly ℂ k).eval z * hsq.symm
  have hPQ : thm5LHSPoly n (fun k ↦ Chebyshev.T ℂ (k : ℤ)) = Q :=
    poly_eq_of_eq_on_nat_add_three fun m ↦ by
      simp only [eval_thm5LHSPoly, hQ]
      exact sum_choose_chebyshevT_eq_of_ne (nat_add_three_sq_add_four_ne_zero m) n
  rw [← eval_thm5LHSPoly, ← hQ, hPQ]

private lemma sum_choose_chebyshevU_split_of_ne {x : ℂ} (hx1 : x ^ 2 - 1 ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x =
      (if n = 0 then 0 else (2 : ℂ) ^ n * (Polynomial.fibonacciPoly ℂ n).eval x) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - 1 - k) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  rcases n with _ | m
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim)]
    have hcoeff := congrArg (fun S ↦ (m.succ.factorial : ℂ) * PowerSeries.coeff m.succ S)
      (omegaSeries_functional_eq x)
    rw [PowerSeries.coeff_smul, smul_eq_mul,
      mul_left_comm (m.succ.factorial : ℂ) (2 * Complex.sqrt (x ^ 2 - 1)),
      factorial_mul_coeff_mul_rev (coeff_sinhSeries_simple (Complex.sqrt (x ^ 2 + 4) / 2))
        (coeff_rescale_egf (coeff_omegaSeries x) (1 / 2 : ℂ)) m.succ,
      PowerSeries.coeff_smul, smul_eq_mul,
      mul_left_comm (m.succ.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)),
      factorial_mul_coeff_mul_rev
        (coeff_x_sinh_add_sqrt1_cosh x (Complex.sqrt (x ^ 2 - 1) / 2))
        (coeff_phiSeries x) m.succ,
      Finset.sum_range_succ, sum_range_succ_eq_sum_Icc_of_zero m.succ _ (by simp),
      sum_Icc_eq_add_sum_Icc_sub_one (Nat.succ_pos m)] at hcoeff
    simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero] at hcoeff
    have hL :
        (2 * Complex.sqrt (x ^ 2 - 1)) * ∑ k ∈ Finset.range m.succ,
            (m.succ.choose k : ℂ) *
              ((1 / 2 : ℂ) * (Complex.sqrt (x ^ 2 + 4) / 2) ^ (m.succ - k) *
                (1 - (-1 : ℂ) ^ (m.succ - k))) *
              ((1 / 2 : ℂ) ^ k * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x) =
          Complex.sqrt (x ^ 2 - 1) * Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) ^ m.succ *
            ∑ k ∈ Finset.range m.succ,
              (m.succ.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (m.succ - 1 - k) *
                (1 - (-1 : ℂ) ^ (m.succ - k)) * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x := by
      convert sum_choose_thm5_lhs_rewrite x (Complex.sqrt (x ^ 2 - 1)) m.succ
        (fun k ↦ (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x) using 3
      ring
    have hR_top :
        (m.succ.choose m.succ : ℂ) * ((1 / 2 : ℂ) * 1 * (alpha x - 1 * beta x)) *
            (Polynomial.fibonacciPoly ℂ m.succ).eval x =
          Complex.sqrt (x ^ 2 - 1) * (1 / 2 : ℂ) ^ m.succ *
            ((2 : ℂ) ^ m.succ * (Polynomial.fibonacciPoly ℂ m.succ).eval x) := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, alpha_sub_beta]
      have h2 : (1 / 2 : ℂ) ^ m.succ * (2 : ℂ) ^ m.succ = 1 := by rw [← mul_pow]; norm_num
      linear_combination
        Complex.sqrt (x ^ 2 - 1) * (Polynomial.fibonacciPoly ℂ m.succ).eval x * h2.symm
    have hR_rest := sum_choose_thm5_rhs_rewrite x m.succ (m.succ - 1) (by omega)
      (fun k ↦ alpha x - (-1 : ℂ) ^ (m.succ - k) * beta x)
      (fun k ↦ (Polynomial.fibonacciPoly ℂ k).eval x)
    rw [hL, hR_top, hR_rest, ← mul_add, ← mul_assoc,
      mul_left_comm (Complex.sqrt (x ^ 2 + 4)) (Complex.sqrt (x ^ 2 - 1)), ← mul_assoc] at hcoeff
    exact mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (sqrt_ne_zero_of_ne hx1) (sqrt_ne_zero_of_ne hx4))
        (pow_ne_zero m.succ (by norm_num : (1 / 2 : ℂ) ≠ 0))) hcoeff

/-- Unconditional split form of the binomial Chebyshev–Fibonacci identity of the second kind,
separating the `k = n` summand `2 ^ n * F_n(x)` so that no division by `√(x ^ 2 - 1)` is needed
and the identity holds for all `x : ℂ`. -/
theorem sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split (x : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x =
      (if n = 0 then 0 else (2 : ℂ) ^ n * (Polynomial.fibonacciPoly ℂ n).eval x) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - 1 - k) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  let Q : ℂ[X] :=
    (if n = 0 then 0 else C ((2 : ℂ) ^ n) * fibonacciPoly ℂ n) +
      ∑ k ∈ Finset.Icc 1 (n - 1),
        C ((n.choose k : ℂ) * (2 : ℂ) ^ (k - 1)) *
          (if Even (n - k) then 2 * (X ^ 2 - 1) ^ ((n - k) / 2)
           else 2 * X * (X ^ 2 - 1) ^ ((n - k - 1) / 2)) *
          fibonacciPoly ℂ k
  have hQ : ∀ z : ℂ, Q.eval z =
      (if n = 0 then 0 else (2 : ℂ) ^ n * (fibonacciPoly ℂ n).eval z) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (z ^ 2 - 1)) ^ (n - 1 - k) *
            (alpha z - (-1 : ℂ) ^ (n - k) * beta z) * (fibonacciPoly ℂ k).eval z := by
    intro z; simp only [Q, eval_add, eval_finsetSum, eval_mul, eval_C]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsq := alpha_sub_neg_one_pow_beta_mul_sqrt_pow z
        (by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega : 1 ≤ n - k)
      rw [show n - 1 - k = n - k - 1 by omega]
      split_ifs at hsq ⊢ <;> simp only [eval_mul, eval_ofNat, eval_X] at hsq ⊢ <;>
        linear_combination
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (fibonacciPoly ℂ k).eval z * hsq.symm
  have hPQ : thm5LHSPoly n (fun k ↦ Chebyshev.U ℂ (k : ℤ)) = Q :=
    poly_eq_of_eq_on_nat_add_three fun m ↦ by
      simp only [eval_thm5LHSPoly, hQ]
      exact sum_choose_chebyshevU_split_of_ne (nat_add_three_sq_sub_one_ne_zero m)
        (nat_add_three_sq_add_four_ne_zero m) n
  rw [← eval_thm5LHSPoly, ← hQ, hPQ]

/-- Binomial Chebyshev–Fibonacci identity of the second kind, repaired with upper summation bound
`n` (`Finset.Icc 1 n`) in `zpow` form away from `x ^ 2 - 1 = 0`. -/
theorem sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly {x : ℂ} (hx1 : x ^ 2 - 1 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) *
          (Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1 - (k : ℤ)) *
          (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  rw [sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split x n]
  rcases n with _ | m
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim),
      sum_Icc_eq_add_sum_Icc_sub_one (Nat.succ_pos m)]
    have hs_ne : Complex.sqrt (x ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hx1
    congr 1
    · simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, alpha_sub_beta]
      rw [show (m.succ : ℤ) - 1 - (m.succ : ℤ) = -1 by ring, zpow_neg_one, Nat.succ_sub_one,
        pow_succ]
      field_simp [hs_ne]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [show (m.succ : ℤ) - 1 - (k : ℤ) = ((m.succ - 1 - k : ℕ) : ℤ) by omega, zpow_natCast]

/-- Counterexample refuting the printed upper summation bound `n - 1` on the right-hand side of
the first binomial Chebyshev–Fibonacci identity: at `n = 1` and `x = 2`, the left-hand side equals
`2` while the right-hand side sum is empty (`0`). -/
theorem erratum_thm5_eq1_counterexample :
    ¬ ∀ (x : ℂ) (n : ℕ),
      ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval x =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) * (Complex.sqrt (x ^ 2 - 1)) ^ (n - k) *
            (1 + (-1 : ℂ) ^ (n - k)) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  intro h; have h1 := h (2 : ℂ) 1
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at h1
  norm_num at h1

/-- Counterexample refuting the printed upper summation bound `n - 1` on the right-hand side of
the second binomial Chebyshev–Fibonacci identity even on the non-degenerate locus `x ^ 2 - 1 ≠ 0`:
at `n = 1` and `x = 2`, the left-hand side equals `2` while the right-hand side sum is empty (`0`).
-/
theorem erratum_thm5_eq2_counterexample :
    ¬ ∀ (x : ℂ), x ^ 2 - 1 ≠ 0 → ∀ n : ℕ,
      ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4)) ^ (n - 1 - k) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval x =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : ℂ) * (2 : ℂ) ^ (k - 1) *
            (Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1 - (k : ℤ)) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (Polynomial.fibonacciPoly ℂ k).eval x := by
  intro h; have h1 := h (2 : ℂ) (by norm_num) 1
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at h1
  norm_num at h1

/-! ### Theorem 6 (odd-indexed Chebyshev–Fibonacci binomial identities) -/

private lemma zpow_nat_sub_eq_mul_zpow_sub_one {a : ℂ} (ha : a ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    a ^ (n - k) = a * a ^ ((n : ℤ) - 1 - (k : ℤ)) := by
  rw [← zpow_natCast, show ((n - k : ℕ) : ℤ) = 1 + ((n : ℤ) - 1 - (k : ℤ)) by omega,
    zpow_add₀ ha, zpow_one]

private lemma sum_choose_zpow_shift {A : ℂ} (hA : A ≠ 0) (n : ℕ) (c : ℂ) (d S : ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (c * A ^ (n - k) * d k) * S k =
      (c * A) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * A ^ ((n : ℤ) - 1 - (k : ℤ)) * d k * S k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [zpow_nat_sub_eq_mul_zpow_sub_one hA (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

private lemma odd_thm_zpow_factor {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0)
    (hx21 : 2 * x ^ 2 - 1 ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ (n - k) * ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) ^ k =
      ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) *
        (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
        ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ ((k : ℤ) - 1) := by
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  set C : ℂ := (4 * x ^ 2 - 2) / (x ^ 2 + 2)
  set D : ℂ := (2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))
  have hs1 : Complex.sqrt (x ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hx1
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hs1
  have hx3_ne : x ^ 3 + 2 * x ≠ 0 := by
    rw [show x ^ 3 + 2 * x = x * (x ^ 2 + 2) by ring]; exact mul_ne_zero hx hx2
  have hD : D ≠ 0 := div_ne_zero hx21 (mul_ne_zero hx3_ne hs1)
  have hCBD : C = B * D := by
    dsimp [B, C, D]; rw [show x ^ 3 + 2 * x = x * (x ^ 2 + 2) by ring]
    field_simp [hx, hs1, hx2]; ring
  have hn1 : B ^ (n : ℤ) = B * B ^ ((n : ℤ) - 1) := by
    conv_lhs => rw [show (n : ℤ) = 1 + ((n : ℤ) - 1) by ring]
    rw [zpow_add₀ hB, zpow_one]
  have hk1 : D ^ (k : ℤ) = D * D ^ ((k : ℤ) - 1) := by
    conv_lhs => rw [show (k : ℤ) = 1 + ((k : ℤ) - 1) by ring]
    rw [zpow_add₀ hD, zpow_one]
  calc B ^ (n - k) * C ^ k
      = B ^ (n - k) * (B * D) ^ k := by rw [← hCBD]
    _ = B ^ (n : ℤ) * D ^ (k : ℤ) := by
        rw [mul_pow B D k, ← mul_assoc, ← pow_add, show n - k + k = n by omega, zpow_natCast,
          zpow_natCast]
    _ = (B * B ^ ((n : ℤ) - 1)) * (D * D ^ ((k : ℤ) - 1)) := by rw [hn1, hk1]
    _ = C * B ^ ((n : ℤ) - 1) * D ^ ((k : ℤ) - 1) := by rw [hCBD]; ring

private lemma sum_choose_odd_rhs_rewrite {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx2 : x ^ 2 + 2 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) (w c : ℂ) (f g : ℕ → ℂ) :
    w * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (c * (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ (n - k) * f k) *
          (((4 * x ^ 2 - 2) / (x ^ 2 + 2)) ^ k * g k) =
      (w * c * ((4 * x ^ 2 - 2) / (x ^ 2 + 2))) *
        ((2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) *
              ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ ((k : ℤ) - 1) *
              f k * g k) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hz := odd_thm_zpow_factor hx hx1 hx2 hx21 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  linear_combination w * c * (n.choose k : ℂ) * f k * g k * hz

private lemma sum_choose_even_rhs_rewrite {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx2 : x ^ 2 + 2 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) (w : ℂ) (f g : ℕ → ℂ) :
    w * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) *
          ((1 / 2 : ℂ) * (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ (n - k) * f k) *
          (((4 * x ^ 2 - 2) / (x ^ 2 + 2)) ^ k * g k) =
      (w * (1 / 2 : ℂ) * ((4 * x ^ 2 - 2) / (x ^ 2 + 2))) *
        ((2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℂ) *
              ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
              f k * g k) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hz := odd_thm_zpow_factor hx hx1 hx2 hx21 hk.2
  have hexp : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by have := hk.1; omega
  rw [hexp, zpow_natCast] at hz
  linear_combination w * (1 / 2 : ℂ) * (n.choose k : ℂ) * f k * g k * hz

/-- Binomial identity relating odd-indexed Chebyshev polynomials of the first kind `T_{2k+1}(x)`
and odd-indexed Fibonacci polynomials `F_{2k+1}(x)`. -/
theorem sum_choose_chebyshevT_odd_eq_sum_choose_fibonacciPoly_odd
    {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ ((n : ℤ) - 1 - (k : ℤ)) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) *
          (Polynomial.Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ ((k : ℤ) - 1) *
            (alpha x + (-1 : ℂ) ^ (n - k) * beta x) *
            (Polynomial.fibonacciPoly ℂ (2 * k + 1)).eval x := by
  set A : ℂ := Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  set C : ℂ := (4 * x ^ 2 - 2) / (x ^ 2 + 2)
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero_of_ne hx4
  have h2x3 : 2 * x ^ 3 - x ≠ 0 := by
    rw [show 2 * x ^ 3 - x = x * (2 * x ^ 2 - 1) by ring]; exact mul_ne_zero hx hx21
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero hs4 h2x3) hx2
  have hC : C ≠ 0 := div_ne_zero (fun h ↦ hx21 (by linear_combination h / 2)) hx2
  have hcoeff := congrArg (fun S ↦ (n.factorial : ℂ) * PowerSeries.coeff n S)
    (tau1Series_functional_eq hx2)
  rw [show (2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) = A by dsimp [A]; ring,
    factorial_mul_coeff_mul_rev (coeff_x_sinh_add_sqrt4_cosh x A) (coeff_tau1Series x) n,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)),
    factorial_mul_coeff_mul_rev (coeff_x_cosh_add_sqrt1_sinh x B)
      (coeff_rescale_egf (coeff_phi1Series x) C) n,
    sum_choose_odd_rhs_rewrite hx hx1 hx2 hx21 n (Complex.sqrt (x ^ 2 + 4)) (1 / 2 : ℂ) _ _]
    at hcoeff
  have hL := sum_choose_zpow_shift hA n 1
    (fun k ↦ rho x - (-1 : ℂ) ^ (n - k) * sigma x)
    (fun k ↦ (Polynomial.Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x)
  simp only [one_mul] at hL
  rw [hL] at hcoeff
  have hAC : A = x * (Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) * C) := by
    dsimp [A, C]; field_simp [hx2]; ring
  conv_lhs at hcoeff => arg 1; rw [hAC]
  rw [mul_assoc x, mul_left_comm x] at hcoeff
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero hs4 (by norm_num : (1 / 2 : ℂ) ≠ 0)) hC) hcoeff

/-- Binomial identity relating odd-indexed Chebyshev polynomials of the second kind `U_{2k+1}(x)`
and odd-indexed Fibonacci polynomials `F_{2k+1}(x)`. -/
theorem sum_choose_chebyshevU_odd_eq_sum_choose_fibonacciPoly_odd
    {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) :
    (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ ((n : ℤ) - 1 - (k : ℤ)) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) *
          (Polynomial.Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 2) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ ((k : ℤ) - 1) *
            (alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2) *
            (Polynomial.fibonacciPoly ℂ (2 * k + 1)).eval x := by
  set A : ℂ := Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  set C : ℂ := (4 * x ^ 2 - 2) / (x ^ 2 + 2)
  have hs1 : Complex.sqrt (x ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hx1
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero_of_ne hx4
  have h2x3 : 2 * x ^ 3 - x ≠ 0 := by
    rw [show 2 * x ^ 3 - x = x * (2 * x ^ 2 - 1) by ring]; exact mul_ne_zero hx hx21
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero hs4 h2x3) hx2
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hs1
  have hC : C ≠ 0 := div_ne_zero (fun h ↦ hx21 (by linear_combination h / 2)) hx2
  have hcoeff := congrArg (fun S ↦ (n.factorial : ℂ) * PowerSeries.coeff n S)
    (omega1Series_functional_eq hx2 hx1)
  rw [show (2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) = A by dsimp [A]; ring,
    PowerSeries.coeff_smul, smul_eq_mul, mul_left_comm (n.factorial : ℂ) (2 : ℂ),
    factorial_mul_coeff_mul_rev (coeff_x_sinh_add_sqrt4_cosh x A) (coeff_omega1Series x) n,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1)),
    factorial_mul_coeff_mul_rev (coeff_alpha_sq_sub_beta_sq_exp x B)
      (coeff_rescale_egf (coeff_phi1Series x) C) n] at hcoeff
  have hL := sum_choose_zpow_shift hA n 1
    (fun k ↦ rho x - (-1 : ℂ) ^ (n - k) * sigma x)
    (fun k ↦ (Polynomial.Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x)
  have hR := sum_choose_odd_rhs_rewrite hx hx1 hx2 hx21 n
    (Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1)) 1
    (fun k ↦ alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2)
    (fun k ↦ (Polynomial.fibonacciPoly ℂ (2 * k + 1)).eval x)
  simp only [one_mul] at hL hR
  rw [hL, hR] at hcoeff
  have hBn : B ^ ((n : ℤ) - 1) = B * B ^ ((n : ℤ) - 2) := by
    rw [show (n : ℤ) - 1 = 1 + ((n : ℤ) - 2) by ring, zpow_add₀ hB, zpow_one]
  have h4A : 2 * A = (Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1) * C) * B *
      (1 / 2 : ℂ) := by
    dsimp [A, B, C]; field_simp [hx2, hs1]; ring
  rw [← mul_assoc (2 : ℂ) A, h4A, hBn] at hcoeff
  have hcoeff' :
      ((Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1) * C) * B) *
          ((1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * A ^ ((n : ℤ) - 1 - (k : ℤ)) *
              (rho x - (-1 : ℂ) ^ (n - k) * sigma x) *
              (Polynomial.Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x) =
        ((Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1) * C) * B) *
          (B ^ ((n : ℤ) - 2) * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) *
              ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ ((k : ℤ) - 1) *
              (alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2) *
              (Polynomial.fibonacciPoly ℂ (2 * k + 1)).eval x) := by
    linear_combination hcoeff
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (div_ne_zero hs4 hs1) hC) hB) hcoeff'

/-! ### Theorem 7 (even-indexed Chebyshev–Fibonacci binomial identities) -/

private noncomputable def thm7LHSPoly (n : ℕ) (S : ℕ → ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range n,
    C ((n.choose k : ℂ) * (1 - (-1 : ℂ) ^ (n - k))) *
      (X ^ 2 + 4) ^ ((n - k - 1) / 2) * (2 * X ^ 3 - X) ^ (n - k - 1) *
      (X ^ 2 + 2) ^ (k + 1) * S k

private lemma eval_thm7LHSPoly {z : ℂ} (hz2 : z ^ 2 + 2 ≠ 0) (n : ℕ) (S : ℕ → ℂ[X]) :
    (thm7LHSPoly n S).eval z =
      (z ^ 2 + 2) ^ n *
        ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) *
            (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^ (n - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) * (S k).eval z := by
  simp only [thm7LHSPoly, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsq := one_sub_neg_one_pow_mul_sqrt_pow (X ^ 2 + 4) z (n - k)
  simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hsq
  have hden := pow_mul_pow_inv_sub hz2 (show (k + 1) + (n - k - 1) = n by omega)
  have hstep :
      (z ^ 2 + 2) ^ n *
          ((n.choose k : ℂ) *
            (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^ (n - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) * (S k).eval z) =
        (n.choose k : ℂ) * ((1 - (-1 : ℂ) ^ (n - k)) * (Complex.sqrt (z ^ 2 + 4)) ^ (n - k - 1)) *
          ((2 * z ^ 3 - z) ^ (n - k - 1) *
            ((z ^ 2 + 2) ^ n * ((z ^ 2 + 2) ^ (n - k - 1))⁻¹) * (S k).eval z) := by
    rw [div_eq_mul_inv, mul_pow, mul_pow]; ring
  rw [hstep, hden, hsq]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; ring

private lemma sum_choose_chebyshevT_even_of_ne {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx2 : x ^ 2 + 2 ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) :
    x * ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ (n - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) *
          (Polynomial.Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
            (1 + (-1 : ℂ) ^ (n - k)) *
            (Polynomial.fibonacciPoly ℂ (2 * k)).eval x := by
  set A : ℂ := Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  set C : ℂ := (4 * x ^ 2 - 2) / (x ^ 2 + 2)
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero_of_ne hx4
  have hC : C ≠ 0 := div_ne_zero (fun h ↦ hx21 (by linear_combination h / 2)) hx2
  have hcoeff := congrArg (fun S ↦ (n.factorial : ℂ) * PowerSeries.coeff n S)
    (tau2Series_functional_eq hx2)
  rw [show (2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) = A by dsimp [A]; ring,
    PowerSeries.coeff_smul, smul_eq_mul, mul_left_comm (n.factorial : ℂ) (2 : ℂ),
    factorial_mul_coeff_mul_rev (coeff_sinhSeries_simple A) (coeff_tau2Series x) n,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)),
    factorial_mul_coeff_mul_rev (coeff_coshSeries_simple B)
      (coeff_rescale_egf (coeff_phi2Series x) C) n,
    Finset.sum_range_succ, sum_range_succ_eq_sum_Icc_of_zero n
      (fun k ↦ (n.choose k : ℂ) * ((1 / 2 : ℂ) * B ^ (n - k) * (1 + (-1 : ℂ) ^ (n - k))) *
        (C ^ k * (Polynomial.fibonacciPoly ℂ (2 * k)).eval x)) (by simp),
    sum_choose_even_rhs_rewrite hx hx1 hx2 hx21 n (Complex.sqrt (x ^ 2 + 4)) _ _] at hcoeff
  simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero] at hcoeff
  have hL :
      (2 : ℂ) * ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) * ((1 / 2 : ℂ) * A ^ (n - k) * (1 - (-1 : ℂ) ^ (n - k))) *
            (Polynomial.Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x =
        A * ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) * A ^ (n - k - 1) * (1 - (-1 : ℂ) ^ (n - k)) *
            (Polynomial.Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hApow : A ^ (n - k) = A * A ^ (n - k - 1) := by
      conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hApow]; ring
  have hAC : A = x * (Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) * C) := by
    dsimp [A, C]; field_simp [hx2]; ring
  rw [hL] at hcoeff
  conv_lhs at hcoeff => arg 1; rw [hAC]
  rw [mul_assoc x, mul_left_comm x] at hcoeff
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero hs4 (by norm_num : (1 / 2 : ℂ) ≠ 0)) hC) hcoeff

private lemma even_thm_q_factor {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 - 1 ≠ 0)
    (hz2 : z ^ 2 + 2 ≠ 0) {a a' b b' c c' k : ℕ}
    (ha : a' + (k - 1) = a) (hb : b' + (k - 1) = b) (hc : c' + (k - 1) = c) :
    z ^ a * (Complex.sqrt (z ^ 2 - 1)) ^ b * (z ^ 2 + 2) ^ c *
        ((2 * z ^ 2 - 1) / ((z ^ 3 + 2 * z) * Complex.sqrt (z ^ 2 - 1))) ^ (k - 1) =
      z ^ a' * (Complex.sqrt (z ^ 2 - 1)) ^ b' * (z ^ 2 + 2) ^ c' *
        (2 * z ^ 2 - 1) ^ (k - 1) := by
  have hs1 : Complex.sqrt (z ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hz1
  rw [div_pow, mul_pow, show z ^ 3 + 2 * z = z * (z ^ 2 + 2) by ring, mul_pow,
    div_eq_mul_inv, mul_inv, mul_inv]
  have hstep :
      z ^ a * (Complex.sqrt (z ^ 2 - 1)) ^ b * (z ^ 2 + 2) ^ c *
          ((2 * z ^ 2 - 1) ^ (k - 1) *
            ((z ^ (k - 1))⁻¹ * ((z ^ 2 + 2) ^ (k - 1))⁻¹ *
              ((Complex.sqrt (z ^ 2 - 1)) ^ (k - 1))⁻¹)) =
        (z ^ a * (z ^ (k - 1))⁻¹) *
          ((Complex.sqrt (z ^ 2 - 1)) ^ b * ((Complex.sqrt (z ^ 2 - 1)) ^ (k - 1))⁻¹) *
          ((z ^ 2 + 2) ^ c * ((z ^ 2 + 2) ^ (k - 1))⁻¹) * (2 * z ^ 2 - 1) ^ (k - 1) := by
    ring
  rw [hstep, pow_mul_pow_inv_sub hz ha, pow_mul_pow_inv_sub hs1 hb, pow_mul_pow_inv_sub hz2 hc]

/-- Binomial identity relating even-indexed Chebyshev polynomials of the first kind `T_{2k}(x)`
and even-indexed Fibonacci polynomials `F_{2k}(x)`. -/
theorem sum_choose_chebyshevT_even_eq_sum_choose_fibonacciPoly_even
    {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) (n : ℕ) :
    x * ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ (n - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) *
          (Polynomial.Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
            (1 + (-1 : ℂ) ^ (n - k)) *
            (Polynomial.fibonacciPoly ℂ (2 * k)).eval x := by
  let P : ℂ[X] := X * thm7LHSPoly n (fun k ↦ Chebyshev.T ℂ ((2 * k : ℕ) : ℤ))
  let Q : ℂ[X] := ∑ k ∈ Finset.Icc 1 n,
    C ((n.choose k : ℂ) * (2 : ℂ) ^ (n - 1) * (1 + (-1 : ℂ) ^ (n - k))) *
      X ^ (n - k) * (2 * X ^ 2 - 1) ^ (k - 1) * (X ^ 2 - 1) ^ ((n - k) / 2) *
      (X ^ 2 + 2) ^ (n + 1 - k) * fibonacciPoly ℂ (2 * k)
  have hP : ∀ z : ℂ, z ^ 2 + 2 ≠ 0 →
      P.eval z = (z ^ 2 + 2) ^ n *
        (z * ∑ k ∈ Finset.range n,
          (n.choose k : ℂ) *
            (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^ (n - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) *
            (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval z) := by
    intro z hz2; simp only [P, eval_mul, eval_X, eval_thm7LHSPoly hz2]; ring
  have hQ : ∀ z : ℂ, z ≠ 0 → z ^ 2 - 1 ≠ 0 → z ^ 2 + 2 ≠ 0 →
      Q.eval z = (z ^ 2 + 2) ^ n *
        ((2 * z * Complex.sqrt (z ^ 2 - 1)) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℂ) *
              ((2 * z ^ 2 - 1) / ((z ^ 3 + 2 * z) * Complex.sqrt (z ^ 2 - 1))) ^ (k - 1) *
              (1 + (-1 : ℂ) ^ (n - k)) *
              (fibonacciPoly ℂ (2 * k)).eval z) := by
    intro z hz hz1 hz2
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X,
      eval_ofNat, eval_one]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hsq := one_add_neg_one_pow_mul_sqrt_pow (X ^ 2 - 1) z (n - k)
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hsq
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, mul_pow, mul_pow]
    have hfac := even_thm_q_factor hz hz1 hz2
      (by omega : n - k + (k - 1) = n - 1) (by omega : n - k + (k - 1) = n - 1)
      (by omega : n + 1 - k + (k - 1) = n)
    linear_combination
      -((n.choose k : ℂ) * (2 : ℂ) ^ (n - 1) * (1 + (-1 : ℂ) ^ (n - k)) *
        (fibonacciPoly ℂ (2 * k)).eval z) * hfac +
      (n.choose k : ℂ) * (2 : ℂ) ^ (n - 1) * z ^ (n - k) * (2 * z ^ 2 - 1) ^ (k - 1) *
        (z ^ 2 + 2) ^ (n + 1 - k) * (fibonacciPoly ℂ (2 * k)).eval z * hsq.symm
  have hPQ : P = Q := poly_eq_of_eq_on_nat_add_three fun m ↦ by
    rw [hP _ (nat_add_three_sq_add_two_ne_zero m),
      hQ _ (nat_add_three_ne_zero m) (nat_add_three_sq_sub_one_ne_zero m)
        (nat_add_three_sq_add_two_ne_zero m)]
    congr 1
    exact sum_choose_chebyshevT_even_of_ne (nat_add_three_ne_zero m)
      (nat_add_three_sq_sub_one_ne_zero m) (nat_add_three_sq_add_two_ne_zero m)
      (nat_add_three_sq_add_four_ne_zero m) (two_mul_nat_add_three_sq_sub_one_ne_zero m) n
  have hev := congrArg (Polynomial.eval x) hPQ
  rw [hP x hx2, hQ x hx hx1 hx2] at hev
  exact mul_left_cancel₀ (pow_ne_zero n hx2) hev

private lemma sum_choose_chebyshevU_even_of_ne {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx2 : x ^ 2 + 2 ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (n : ℕ) :
    (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ ((n : ℤ) - (k : ℤ) - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) *
          (Polynomial.Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 2) *
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) *
            (Polynomial.fibonacciPoly ℂ (2 * k)).eval x := by
  set A : ℂ := Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  set C : ℂ := (4 * x ^ 2 - 2) / (x ^ 2 + 2)
  have hs1 : Complex.sqrt (x ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hx1
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero_of_ne hx4
  have h2x3 : 2 * x ^ 3 - x ≠ 0 := by
    rw [show 2 * x ^ 3 - x = x * (2 * x ^ 2 - 1) by ring]; exact mul_ne_zero hx hx21
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero hs4 h2x3) hx2
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hs1
  have hC : C ≠ 0 := div_ne_zero (fun h ↦ hx21 (by linear_combination h / 2)) hx2
  have hcoeff := congrArg (fun S ↦ (n.factorial : ℂ) * PowerSeries.coeff n S)
    (omega2Series_functional_eq hx2)
  rw [show (2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) = A by dsimp [A]; ring,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (2 * Complex.sqrt (x ^ 2 - 1)),
    factorial_mul_coeff_mul_rev (coeff_sinhSeries_simple A) (coeff_omega2Series x) n,
    PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm (n.factorial : ℂ) (Complex.sqrt (x ^ 2 + 4)),
    factorial_mul_coeff_mul_rev (coeff_x_sinh_add_sqrt1_cosh x B)
      (coeff_rescale_egf (coeff_phi2Series x) C) n,
    sum_range_succ_eq_sum_Icc_of_zero n
      (fun k ↦ (n.choose k : ℂ) *
        ((1 / 2 : ℂ) * B ^ (n - k) * (alpha x - (-1 : ℂ) ^ (n - k) * beta x)) *
        (C ^ k * (Polynomial.fibonacciPoly ℂ (2 * k)).eval x)) (by simp),
    sum_choose_zpow_shift hA n (1 / 2 : ℂ) _ _,
    sum_choose_even_rhs_rewrite hx hx1 hx2 hx21 n (Complex.sqrt (x ^ 2 + 4)) _ _] at hcoeff
  have hBn : B ^ ((n : ℤ) - 1) = B * B ^ ((n : ℤ) - 2) := by
    rw [show (n : ℤ) - 1 = 1 + ((n : ℤ) - 2) by ring, zpow_add₀ hB, zpow_one]
  have h2sA : (2 * Complex.sqrt (x ^ 2 - 1)) * ((1 / 2 : ℂ) * A) =
      (Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) * C) * B * (1 / 2 : ℂ) := by
    dsimp [A, B, C]; field_simp [hx2]; ring
  rw [← mul_assoc (2 * Complex.sqrt (x ^ 2 - 1)) ((1 / 2 : ℂ) * A), h2sA, hBn] at hcoeff
  have hsumL :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * A ^ ((n : ℤ) - 1 - (k : ℤ)) * (1 - (-1 : ℂ) ^ (n - k)) *
            (Polynomial.Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * A ^ ((n : ℤ) - (k : ℤ) - 1) * (1 - (-1 : ℂ) ^ (n - k)) *
            (Polynomial.Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n : ℤ) - 1 - (k : ℤ) = (n : ℤ) - (k : ℤ) - 1 by ring]
  rw [hsumL] at hcoeff
  have hcoeff' :
      ((Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) * C) * B) *
          ((1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * A ^ ((n : ℤ) - (k : ℤ) - 1) * (1 - (-1 : ℂ) ^ (n - k)) *
              (Polynomial.Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x) =
        ((Complex.sqrt (x ^ 2 + 4) * (1 / 2 : ℂ) * C) * B) *
          (B ^ ((n : ℤ) - 2) * ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℂ) *
              ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
              (alpha x - (-1 : ℂ) ^ (n - k) * beta x) *
              (Polynomial.fibonacciPoly ℂ (2 * k)).eval x) := by
    linear_combination hcoeff
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hs4 (by norm_num : (1 / 2 : ℂ) ≠ 0)) hC) hB) hcoeff'

/-- Binomial identity relating even-indexed Chebyshev polynomials of the second kind `U_{2k}(x)`
and even-indexed Fibonacci polynomials `F_{2k}(x)`. -/
theorem sum_choose_chebyshevU_even_eq_sum_choose_fibonacciPoly_even
    {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) (n : ℕ) :
    (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 3 - x) / (x ^ 2 + 2)) ^ ((n : ℤ) - (k : ℤ) - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) *
          (Polynomial.Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x =
      (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - 2) *
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) *
            ((2 * x ^ 2 - 1) / ((x ^ 3 + 2 * x) * Complex.sqrt (x ^ 2 - 1))) ^ (k - 1) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) *
            (Polynomial.fibonacciPoly ℂ (2 * k)).eval x := by
  rcases n with _ | _ | r
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    field_simp [hx, sqrt_ne_zero_of_ne hx1]; ring
  · let P : ℂ[X] :=
      C (1 / 2 : ℂ) * X * thm7LHSPoly (r + 2) (fun k ↦ Chebyshev.U ℂ ((2 * k : ℕ) : ℤ))
    let Q : ℂ[X] :=
      C ((2 : ℂ) ^ (r + 1)) * (2 * X ^ 2 - 1) ^ (r + 1) * (X ^ 2 + 2) *
          fibonacciPoly ℂ (2 * (r + 2)) +
        ∑ k ∈ Finset.Icc 1 (r + 1),
          C (((r + 2).choose k : ℂ) * (2 : ℂ) ^ r) *
            X ^ (r + 2 - k) * (2 * X ^ 2 - 1) ^ (k - 1) *
            (if Even (r + 2 - k) then 2 * (X ^ 2 - 1) ^ ((r + 2 - k) / 2)
             else 2 * X * (X ^ 2 - 1) ^ ((r + 2 - k - 1) / 2)) *
            (X ^ 2 + 2) ^ (r + 3 - k) * fibonacciPoly ℂ (2 * k)
    have hP : ∀ z : ℂ, z ^ 2 + 2 ≠ 0 →
        P.eval z = (z * (z ^ 2 + 2) ^ (r + 2)) *
          ((1 / 2 : ℂ) * ∑ k ∈ Finset.range (r + 3),
            ((r + 2).choose k : ℂ) *
              (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^
                (((r + 2 : ℕ) : ℤ) - (k : ℤ) - 1) *
              (1 - (-1 : ℂ) ^ (r + 2 - k)) *
              (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval z) := by
      intro z hz2
      rw [Finset.sum_range_succ]
      simp only [P, eval_mul, eval_C, eval_X, eval_thm7LHSPoly hz2, Nat.sub_self, pow_zero,
        sub_self, mul_zero, zero_mul, add_zero]
      have hfac :
          (1 / 2 : ℂ) * z * ((z ^ 2 + 2) ^ (r + 2) *
              ∑ k ∈ Finset.range (r + 2),
                ((r + 2).choose k : ℂ) *
                  (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^ (r + 2 - k - 1) *
                  (1 - (-1 : ℂ) ^ (r + 2 - k)) *
                  (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval z) =
            (z * (z ^ 2 + 2) ^ (r + 2)) * ((1 / 2 : ℂ) *
              ∑ k ∈ Finset.range (r + 2),
                ((r + 2).choose k : ℂ) *
                  (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 3 - z) / (z ^ 2 + 2)) ^ (r + 2 - k - 1) *
                  (1 - (-1 : ℂ) ^ (r + 2 - k)) *
                  (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval z) := by ring
      rw [hfac]; congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show ((r + 2 : ℕ) : ℤ) - (k : ℤ) - 1 = ((r + 2 - k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hQ : ∀ z : ℂ, z ≠ 0 → z ^ 2 - 1 ≠ 0 → z ^ 2 + 2 ≠ 0 →
        Q.eval z = (z * (z ^ 2 + 2) ^ (r + 2)) *
          ((2 * z * Complex.sqrt (z ^ 2 - 1)) ^ (((r + 2 : ℕ) : ℤ) - 2) *
            ∑ k ∈ Finset.Icc 1 (r + 2),
              ((r + 2).choose k : ℂ) *
                ((2 * z ^ 2 - 1) / ((z ^ 3 + 2 * z) * Complex.sqrt (z ^ 2 - 1))) ^ (k - 1) *
                (alpha z - (-1 : ℂ) ^ (r + 2 - k) * beta z) *
                (fibonacciPoly ℂ (2 * k)).eval z) := by
      intro z hz hz1 hz2
      have hs1 : Complex.sqrt (z ^ 2 - 1) ≠ 0 := sqrt_ne_zero_of_ne hz1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2),
        show ((r + 2 : ℕ) : ℤ) - 2 = (r : ℤ) by push_cast; ring, zpow_natCast,
        mul_add ((2 * z * Complex.sqrt (z ^ 2 - 1)) ^ r),
        mul_add (z * (z ^ 2 + 2) ^ (r + 2)), add_comm (z * (z ^ 2 + 2) ^ (r + 2) * _)]
      simp only [Q, eval_add]
      congr 1
      · have hev2 : (X ^ 2 + 2 : ℂ[X]).eval z = z ^ 2 + 2 := by simp [add_comm]
        simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one, hev2,
          Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, alpha_sub_beta,
          Nat.add_sub_cancel]
        rw [mul_pow, mul_pow, div_pow, mul_pow,
          show z ^ 3 + 2 * z = z * (z ^ 2 + 2) by ring, mul_pow,
          pow_succ (z ^ 2 + 2) (r + 1), pow_succ z r, pow_succ (Complex.sqrt (z ^ 2 - 1)) r]
        field_simp [hz, hs1, hz2]; ring
      · simp only [eval_finsetSum, eval_mul, eval_C]
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ r + 1 := (Finset.mem_Icc.mp hk).2
        have hsq := alpha_sub_neg_one_pow_beta_mul_sqrt_pow z
          (by have := hk1; have := hk2; omega : 1 ≤ r + 2 - k)
        rw [mul_pow, mul_pow]
        have hfac := even_thm_q_factor hz hz1 hz2
          (by omega : r + 2 - k + (k - 1) = r + 1) (by omega : r + 2 - k - 1 + (k - 1) = r)
          (by omega : r + 3 - k + (k - 1) = r + 2)
        have hlin :
            (z * (z ^ 2 + 2) ^ (r + 2)) *
                ((2 : ℂ) ^ r * z ^ r * (Complex.sqrt (z ^ 2 - 1)) ^ r *
                  (((r + 2).choose k : ℂ) *
                    ((2 * z ^ 2 - 1) / ((z ^ 3 + 2 * z) * Complex.sqrt (z ^ 2 - 1))) ^ (k - 1) *
                    (alpha z - (-1 : ℂ) ^ (r + 2 - k) * beta z) *
                    (fibonacciPoly ℂ (2 * k)).eval z)) =
              ((r + 2).choose k : ℂ) * (2 : ℂ) ^ r *
                (z ^ (r + 1) * (Complex.sqrt (z ^ 2 - 1)) ^ r * (z ^ 2 + 2) ^ (r + 2) *
                  ((2 * z ^ 2 - 1) / ((z ^ 3 + 2 * z) * Complex.sqrt (z ^ 2 - 1))) ^ (k - 1)) *
                (alpha z - (-1 : ℂ) ^ (r + 2 - k) * beta z) *
                (fibonacciPoly ℂ (2 * k)).eval z := by ring
        rw [hlin, hfac]
        split_ifs at hsq ⊢ <;>
          simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
            at hsq ⊢ <;>
          linear_combination
            ((r + 2).choose k : ℂ) * (2 : ℂ) ^ r * z ^ (r + 2 - k) *
              (2 * z ^ 2 - 1) ^ (k - 1) * (z ^ 2 + 2) ^ (r + 3 - k) *
              (fibonacciPoly ℂ (2 * k)).eval z * hsq.symm
    have hPQ : P = Q := poly_eq_of_eq_on_nat_add_three fun m ↦ by
      rw [hP _ (nat_add_three_sq_add_two_ne_zero m),
        hQ _ (nat_add_three_ne_zero m) (nat_add_three_sq_sub_one_ne_zero m)
          (nat_add_three_sq_add_two_ne_zero m)]
      congr 1
      exact sum_choose_chebyshevU_even_of_ne (nat_add_three_ne_zero m)
        (nat_add_three_sq_sub_one_ne_zero m) (nat_add_three_sq_add_two_ne_zero m)
        (nat_add_three_sq_add_four_ne_zero m) (two_mul_nat_add_three_sq_sub_one_ne_zero m) (r + 2)
    have hev := congrArg (Polynomial.eval x) hPQ
    rw [hP x hx2, hQ x hx hx1 hx2] at hev
    exact mul_left_cancel₀ (mul_ne_zero hx (pow_ne_zero (r + 2) hx2)) hev

end ChebyshevFibonacci

end Papers.arxiv_2103_08015
