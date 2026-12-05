module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1
   (https://arxiv.org/abs/2103.08015). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08015.ExponentialGenFun

/-!
# Mixed-Index Exponential Generating Function Identities (Theorem 8)

This module formalizes all 12 mixed-index binomial identities relating Chebyshev polynomials
`T_n`, `U_n` and Fibonacci polynomials `F_n` from Theorem 8 of Robert Frontczak and Taras Goy,
*Chebyshev-Fibonacci polynomial relations using generating functions* (`arXiv:2103.08015v1`),
together with explicit counterexamples for the five printing discrepancies (Errata 5–9).

## Main declarations

* Regime A (`T_{2k}`, `U_{2k}`, `T_{2k+1}`, `U_{2k+1}` paired with `F_k`):
  `ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_eq_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_eq_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly`.
* Regime B (`T_k`, `U_k` paired with `F_{2k+1}`, `F_{2k}`):
  `ChebyshevFibonacci.sum_choose_chebyshevT_eq_fibonacciPoly_two_mul_add_one`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul_add_one`,
  `ChebyshevFibonacci.sum_choose_chebyshevT_eq_fibonacciPoly_two_mul`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul`.
* Regime C (`T_{2k+1}`, `U_{2k+1}`, `T_{2k}`, `U_{2k}` paired with `F_{2k}`, `F_{2k+1}`):
  `ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly_two_mul`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly_two_mul`,
  `ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_eq_fibonacciPoly_two_mul_add_one`,
  `ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_eq_fibonacciPoly_two_mul_add_one`.
* Errata 5–9 counterexamples:
  `ChebyshevFibonacci.erratum_thm8_eq4_counterexample`,
  `ChebyshevFibonacci.erratum_thm8_eq6_counterexample`,
  `ChebyshevFibonacci.erratum_thm8_eq7_counterexample`,
  `ChebyshevFibonacci.erratum_thm8_eq8_counterexample`,
  `ChebyshevFibonacci.erratum_thm8_eq9_counterexample`.

## Source correspondence

* `main.tex` Section 4, Theorem 8 (lines 381–411): the 12 mixed
  identities and the five repaired printing discrepancies.

## Formalization Notes

* Erratum 5 (Eq. 4, line 391): the printed right-hand leading factor `x` omits a factor of `2`;
  repaired to `2 * x` in `ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly`
  and refuted at `(n, x) = (1, 2)` (`8 ≠ 4`) in
  `ChebyshevFibonacci.erratum_thm8_eq4_counterexample`.
* Erratum 6 (Eq. 6, line 394): the printed left-hand base `x * √(x^2 + 4) / x` has `x` in the
  denominator instead of `2`; repaired to `x * √(x^2 + 4) / 2` in
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul_add_one` and refuted at
  `(n, x) = (1, 3)` (`252 / 11 ≠ 186 / 11`) in
  `ChebyshevFibonacci.erratum_thm8_eq6_counterexample`.
* Erratum 7 (Eq. 7, line 396): the printed left-hand side omits the leading factor `x`; repaired in
  `ChebyshevFibonacci.sum_choose_chebyshevT_eq_fibonacciPoly_two_mul` and refuted at
  `(n, x) = (1, 2)` (`2 ≠ 4`) in `ChebyshevFibonacci.erratum_thm8_eq7_counterexample`.
* Erratum 8 (Eq. 8, line 401): the printed right-hand factor `α(x) + (-1)^(n-k) β(x)` has `+`
  instead of `-`; repaired to `α(x) - (-1)^(n-k) β(x)` in
  `ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul` and refuted at
  `(n, x) = (1, 2)` in `ChebyshevFibonacci.erratum_thm8_eq8_counterexample`.
* Erratum 9 (Eq. 9, line 402): the printed left-hand exponent `n - k` on `x * √(x^2 + 4) / 2`
  omits `- 1`; repaired to `((n : ℤ) - k - 1)` in
  `ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly_two_mul` and refuted
  at `(n, x) = (1, 2)` (`8 √8 ≠ 8`) in `ChebyshevFibonacci.erratum_thm8_eq9_counterexample`.
-/

public section

namespace Papers.arxiv_2103_08015
namespace ChebyshevFibonacci

open _root_.Polynomial

/-! ### Private binomial-EGF extraction and summation helpers -/

private lemma sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h; apply hz; rw [← complex_sqrt_sq z, h]; norm_num

private lemma egf_injective {a b : ℕ → ℂ} (h : PowerSeries.egf a = PowerSeries.egf b) : a = b := by
  ext n; have hc := congrArg (PowerSeries.coeff n) h; simp only [PowerSeries.coeff_egf] at hc
  exact mul_left_cancel₀ (by simp [Nat.factorial_ne_zero]) hc

private lemma rescale_egf (r : ℂ) (a : ℕ → ℂ) :
    PowerSeries.rescale r (PowerSeries.egf a) = PowerSeries.egf (fun n ↦ r ^ n * a n) := by
  ext n; simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_egf]; ring

private lemma egf_eq_rescale_one (a : ℕ → ℂ) :
    PowerSeries.egf a = PowerSeries.rescale (1 : ℂ) (PowerSeries.egf a) := by
  rw [PowerSeries.rescale_one, RingHom.id_apply]

private lemma lin_sinh_cosh_eq_egf (u v a p q : ℂ) (hp : u + v = 2 * p) (hq : v - u = 2 * q) :
    u • sinhSeries a + v • coshSeries a =
      PowerSeries.egf (fun m ↦ a ^ m * (p + (-1 : ℂ) ^ m * q)) := by
  ext m
  simp only [map_add, PowerSeries.coeff_smul, coeff_sinhSeries, coeff_coshSeries,
    PowerSeries.coeff_egf, smul_eq_mul]
  linear_combination algebraMap ℚ ℂ (1 / ↑m.factorial) * a ^ m * ((hp + (-1 : ℂ) ^ m * hq) / 2)

private lemma sinhSeries_eq_egf_parity (a : ℂ) :
    sinhSeries a = PowerSeries.egf (fun m ↦ a ^ m * ((1 - (-1 : ℂ) ^ m) / 2)) := by
  have h := lin_sinh_cosh_eq_egf 1 0 a (1 / 2) (-1 / 2) (by ring) (by ring)
  simp only [one_smul, zero_smul, add_zero] at h; exact h.trans (by congr 1; ext m; ring)

private lemma coshSeries_eq_egf_parity (a : ℂ) :
    coshSeries a = PowerSeries.egf (fun m ↦ a ^ m * ((1 + (-1 : ℂ) ^ m) / 2)) := by
  have h := lin_sinh_cosh_eq_egf 0 1 a (1 / 2) (1 / 2) (by ring) (by ring)
  simp only [one_smul, zero_smul, zero_add] at h; exact h.trans (by congr 1; ext m; ring)

private lemma x_sinh_add_sqrt_cosh_eq_egf (x a : ℂ) :
    x • sinhSeries a + Complex.sqrt (x ^ 2 - 1) • coshSeries a =
      PowerSeries.egf (fun m ↦ a ^ m * ((alpha x - (-1 : ℂ) ^ m * beta x) / 2)) :=
  (lin_sinh_cosh_eq_egf x (Complex.sqrt (x ^ 2 - 1)) a (alpha x / 2) (-beta x / 2)
    (by rw [alpha_def]; ring) (by rw [beta_def]; ring)).trans (by congr 1; ext m; ring)

private lemma x_cosh_add_sqrt_sinh_eq_egf (x a : ℂ) :
    x • coshSeries a + Complex.sqrt (x ^ 2 - 1) • sinhSeries a =
      PowerSeries.egf (fun m ↦ a ^ m * ((alpha x + (-1 : ℂ) ^ m * beta x) / 2)) := by
  rw [add_comm]
  exact (lin_sinh_cosh_eq_egf (Complex.sqrt (x ^ 2 - 1)) x a (alpha x / 2) (beta x / 2)
    (by rw [alpha_def]; ring) (by rw [beta_def]; ring)).trans (by congr 1; ext m; ring)

private lemma sq_sinh_add_two_xs_cosh_eq_egf (x a : ℂ) :
    (2 * x ^ 2 - 1) • sinhSeries a + (2 * x * Complex.sqrt (x ^ 2 - 1)) • coshSeries a =
      PowerSeries.egf (fun m ↦ a ^ m * ((alpha x ^ 2 - (-1 : ℂ) ^ m * beta x ^ 2) / 2)) := by
  have hα : alpha x ^ 2 = (2 * x ^ 2 - 1) + 2 * x * Complex.sqrt (x ^ 2 - 1) := by
    rw [alpha_def]; linear_combination complex_sqrt_sq (x ^ 2 - 1)
  have hβ : beta x ^ 2 = (2 * x ^ 2 - 1) - 2 * x * Complex.sqrt (x ^ 2 - 1) := by
    rw [beta_def]; linear_combination complex_sqrt_sq (x ^ 2 - 1)
  exact (lin_sinh_cosh_eq_egf (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1)) a
    (alpha x ^ 2 / 2) (-beta x ^ 2 / 2) (by rw [hα]; ring) (by rw [hβ]; ring)).trans
    (by congr 1; ext m; ring)

private lemma x_sinh_add_sqrt4_cosh_eq_egf (x a : ℂ) :
    x • sinhSeries a + Complex.sqrt (x ^ 2 + 4) • coshSeries a =
      PowerSeries.egf (fun m ↦ a ^ m * (rho x - (-1 : ℂ) ^ m * sigma x)) :=
  (lin_sinh_cosh_eq_egf x (Complex.sqrt (x ^ 2 + 4)) a (rho x) (-sigma x)
    (by rw [rho_def]; ring) (by rw [sigma_def]; ring)).trans (by congr 1; ext m; ring)

private lemma extract_egf_eq {cL cR rL rR aL aR : ℂ} {gL gR sL sR : ℕ → ℂ}
    (h : cL • (PowerSeries.egf (fun m ↦ aL ^ m * gL m) *
          PowerSeries.rescale rL (PowerSeries.egf sL)) =
        cR • (PowerSeries.egf (fun m ↦ aR ^ m * gR m) *
          PowerSeries.rescale rR (PowerSeries.egf sR))) (n : ℕ) :
    cL * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * rL ^ k * aL ^ (n - k) * gL (n - k) * sL k =
      cR * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * rR ^ k * aR ^ (n - k) * gR (n - k) * sR k := by
  rw [mul_comm (PowerSeries.egf (fun m ↦ aL ^ m * gL m)),
    mul_comm (PowerSeries.egf (fun m ↦ aR ^ m * gR m)),
    rescale_egf, rescale_egf, PowerSeries.egf_mul, PowerSeries.egf_mul,
    ← PowerSeries.egf_smul, ← PowerSeries.egf_smul] at h
  have heq := congrFun (egf_injective h) n
  simp only [Pi.smul_apply, smul_eq_mul] at heq
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k m ↦ (n.choose k : ℂ) * (rL ^ k * sL k) * (aL ^ m * gL m)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k m ↦ (n.choose k : ℂ) * (rR ^ k * sR k) * (aR ^ m * gR m))] at heq
  refine (Eq.trans ?_ heq).trans ?_
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_range_succ_eq_sum_Icc (n : ℕ) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m)
      from by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]; ring

private lemma pow_sub_eq_mul_zpow {a : ℂ} (ha : a ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    a ^ (n - k) = a * a ^ ((n : ℤ) - k - 1) := by
  have heq : (1 : ℤ) + ((n : ℤ) - k - 1) = ((n - k : ℕ) : ℤ) := by omega
  conv_lhs => rw [← zpow_natCast a (n - k), ← heq, zpow_add₀ ha, zpow_one]

private lemma pow_eq_mul_zpow {r : ℂ} (hr : r ≠ 0) (k : ℕ) : r ^ k = r * r ^ ((k : ℤ) - 1) := by
  have heq : (1 : ℤ) + ((k : ℤ) - 1) = (k : ℤ) := by omega
  conv_lhs => rw [← zpow_natCast r k, ← heq, zpow_add₀ hr, zpow_one]

private lemma lhs_zpow_eq (n : ℕ) (r : ℂ) {A : ℂ} (hA : A ≠ 0) (gL sL : ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * r ^ k * A ^ (n - k) * gL (n - k) * sL k =
      A * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * r ^ k * A ^ ((n : ℤ) - k - 1) * gL (n - k) * sL k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [pow_sub_eq_mul_zpow hA (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

private lemma lhs_zpow_both_eq (n : ℕ) {r C : ℂ} (hr : r ≠ 0) (hC : C ≠ 0) (gL sL : ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * r ^ k * C ^ (n - k) * gL (n - k) * sL k =
      (r * C) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * r ^ ((k : ℤ) - 1) * C ^ ((n : ℤ) - k - 1) * gL (n - k) * sL k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [pow_eq_mul_zpow hr k, pow_sub_eq_mul_zpow hC (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  ring

private lemma rhs_regimeA_eq (n : ℕ) (x B : ℂ) (gR : ℕ → ℂ) :
    Complex.sqrt (x ^ 2 + 4) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ k * B ^ (n - k) * (gR (n - k) / 2) *
          (fibonacciPoly ℂ k).eval x =
      (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) * B ^ (n - k) * gR (n - k) *
          (fibonacciPoly ℂ k).eval x := by
  rw [sum_range_succ_eq_sum_Icc n _ (by simp), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkpow : ((4 * x ^ 2 - 2) / x) ^ k =
      ((4 * x ^ 2 - 2) / x) ^ (k - 1) * ((4 * x ^ 2 - 2) / x) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hkpow]
  have hc : Complex.sqrt (x ^ 2 + 4) * ((4 * x ^ 2 - 2) / x) / 2 =
      Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x := by ring
  linear_combination ((n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) * B ^ (n - k) *
    gR (n - k) * (fibonacciPoly ℂ k).eval x) * hc

private lemma regimeA_U_nondeg (n : ℕ) {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) (gR U_seq : ℕ → ℂ)
    (hfe : (2 * Complex.sqrt (x ^ 2 - 1)) •
        (PowerSeries.egf (fun m ↦
            (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ m * ((1 - (-1 : ℂ) ^ m) / 2)) *
          PowerSeries.egf U_seq) =
      Complex.sqrt (x ^ 2 + 4) •
        (PowerSeries.egf (fun m ↦ (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ m * (gR m / 2)) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / x)
            (PowerSeries.egf fun k ↦ (fibonacciPoly ℂ k).eval x))) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * U_seq k =
      2 * x * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
          (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) * gR (n - k) *
          (fibonacciPoly ℂ k).eval x := by
  rw [egf_eq_rescale_one U_seq] at hfe
  have hex := extract_egf_eq hfe n
  set A : ℂ := Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x
  set B : ℂ := 2 * x * Complex.sqrt (x ^ 2 - 1)
  have hs1 : Complex.sqrt (x ^ 2 - 1) ≠ 0 := sqrt_ne_zero hx1
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero (sqrt_ne_zero hx4) hx21) hx
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hs1
  rw [lhs_zpow_eq n 1 hA (fun m ↦ (1 - (-1 : ℂ) ^ m) / 2) U_seq, rhs_regimeA_eq n x B gR] at hex
  have hR : A * ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
        B ^ (n - k) * gR (n - k) * (fibonacciPoly ℂ k).eval x =
      (Complex.sqrt (x ^ 2 - 1) * A) * (2 * x * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) * B ^ ((n : ℤ) - k - 1) *
          gR (n - k) * (fibonacciPoly ℂ k).eval x) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [pow_sub_eq_mul_zpow hB (Finset.mem_Icc.mp hk).2]
    have hc : A * B = Complex.sqrt (x ^ 2 - 1) * A * (2 * x) := by simp only [A, B]; ring
    linear_combination ((n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
      B ^ ((n : ℤ) - k - 1) * gR (n - k) * (fibonacciPoly ℂ k).eval x) * hc
  have hL : 2 * Complex.sqrt (x ^ 2 - 1) * (A * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * 1 ^ k * A ^ ((n : ℤ) - k - 1) *
          ((1 - (-1 : ℂ) ^ (n - k)) / 2) * U_seq k) =
      (Complex.sqrt (x ^ 2 - 1) * A) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * A ^ ((n : ℤ) - k - 1) * (1 - (-1 : ℂ) ^ (n - k)) * U_seq k := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hs1 hA) (hL.symm.trans (hex.trans hR))

private lemma regimeBC_T_identity (n : ℕ) {x r D cL : ℂ} (hx : x ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0)
    (fL gL gR T_seq F_seq : ℕ → ℂ) (hfL : ∀ m, cL * fL m = gL m)
    (hfe : cL • (PowerSeries.egf (fun m ↦ (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ m * fL m) *
          PowerSeries.rescale r (PowerSeries.egf T_seq)) =
        Complex.sqrt (x ^ 2 + 4) •
          (PowerSeries.egf (fun m ↦ D ^ m * (gR m / 2)) * PowerSeries.egf F_seq)) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * r ^ k * (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          gL (n - k) * T_seq k =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * D ^ (n - k) * gR (n - k) * F_seq k := by
  rw [egf_eq_rescale_one F_seq] at hfe
  have hex := extract_egf_eq hfe n
  set C : ℂ := x * Complex.sqrt (x ^ 2 + 4) / 2
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero hx4
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero hx hs4) two_ne_zero
  rw [lhs_zpow_eq n r hC _ _] at hex
  have hL : cL * (C * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * r ^ k *
        C ^ ((n : ℤ) - k - 1) * fL (n - k) * T_seq k) =
      (Complex.sqrt (x ^ 2 + 4) / 2) * (x * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        r ^ k * C ^ ((n : ℤ) - k - 1) * gL (n - k) * T_seq k) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hfL (n - k)]; simp only [C]; ring
  have hR : Complex.sqrt (x ^ 2 + 4) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * 1 ^ k * D ^ (n - k) * (gR (n - k) / 2) * F_seq k =
      (Complex.sqrt (x ^ 2 + 4) / 2) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * D ^ (n - k) * gR (n - k) * F_seq k := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact mul_left_cancel₀ (div_ne_zero hs4 two_ne_zero) (hL.symm.trans (hex.trans hR))

private lemma regimeBC_U_identity (n : ℕ) {x r D cL cL' kL kR : ℂ}
    (hx : x ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0) (hr : r ≠ 0) (hD : D ≠ 0)
    (fL gL gR U_seq F_seq : ℕ → ℂ) (hfL : ∀ m, cL * fL m = cL' * gL m)
    (hc : cL' * (r * (x * Complex.sqrt (x ^ 2 + 4) / 2)) * kR =
      (Complex.sqrt (x ^ 2 + 4) * (D / 2)) * kL)
    (hfe : cL • (PowerSeries.egf (fun m ↦ (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ m * fL m) *
          PowerSeries.rescale r (PowerSeries.egf U_seq)) =
        Complex.sqrt (x ^ 2 + 4) •
          (PowerSeries.egf (fun m ↦ D ^ m * (gR m / 2)) * PowerSeries.egf F_seq)) :
    kL * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * r ^ ((k : ℤ) - 1) *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) * gL (n - k) * U_seq k =
      kR * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * D ^ ((n : ℤ) - k - 1) * gR (n - k) * F_seq k := by
  rw [egf_eq_rescale_one F_seq] at hfe
  have hex := congrArg (kR * ·) (extract_egf_eq hfe n)
  set C : ℂ := x * Complex.sqrt (x ^ 2 + 4) / 2
  have hs4 : Complex.sqrt (x ^ 2 + 4) ≠ 0 := sqrt_ne_zero hx4
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero hx hs4) two_ne_zero
  rw [lhs_zpow_both_eq n hr hC _ _] at hex
  set Q : ℂ := Complex.sqrt (x ^ 2 + 4) * (D / 2)
  have hQ : Q ≠ 0 := mul_ne_zero hs4 (div_ne_zero hD two_ne_zero)
  have hc' : cL' * (r * C) * kR = Q * kL := by simpa only [Q, C] using hc
  have hL : kR * (cL * ((r * C) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        r ^ ((k : ℤ) - 1) * C ^ ((n : ℤ) - k - 1) * fL (n - k) * U_seq k)) =
      Q * (kL * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * r ^ ((k : ℤ) - 1) *
        C ^ ((n : ℤ) - k - 1) * gL (n - k) * U_seq k) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf := hfL (n - k)
    linear_combination (kR * (r * C) * ((n.choose k : ℂ) * r ^ ((k : ℤ) - 1) *
      C ^ ((n : ℤ) - k - 1) * U_seq k)) * hf + ((n.choose k : ℂ) * r ^ ((k : ℤ) - 1) *
        C ^ ((n : ℤ) - k - 1) * gL (n - k) * U_seq k) * hc'
  have hR : kR * (Complex.sqrt (x ^ 2 + 4) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * 1 ^ k * D ^ (n - k) * (gR (n - k) / 2) * F_seq k) =
      Q * (kR * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * D ^ ((n : ℤ) - k - 1) * gR (n - k) * F_seq k) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [pow_sub_eq_mul_zpow hD (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp only [Q]; ring
  exact mul_left_cancel₀ hQ (hL.symm.trans (hex.trans hR))

/-! ### Polynomial-extension helpers (`IsPolyOn`) -/

private def Nondeg (x : ℂ) : Prop :=
  x ≠ 0 ∧ x ^ 2 - 1 ≠ 0 ∧ x ^ 2 + 2 ≠ 0 ∧ x ^ 2 + 4 ≠ 0 ∧ 2 * x ^ 2 - 1 ≠ 0

private lemma nondeg_natCast {m : ℕ} (hm : 2 ≤ m) : Nondeg (m : ℂ) := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have h1 : (m : ℂ) ^ 2 - 1 = ((m ^ 2 - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have h21 : 2 * (m : ℂ) ^ 2 - 1 = ((2 * m ^ 2 - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  exact ⟨Nat.cast_ne_zero.mpr (by omega), h1 ▸ Nat.cast_ne_zero.mpr (by omega),
    by exact_mod_cast (by omega : m ^ 2 + 2 ≠ 0), by exact_mod_cast (by omega : m ^ 2 + 4 ≠ 0),
    h21 ▸ Nat.cast_ne_zero.mpr (by omega)⟩

private def IsPolyOn (C : ℂ → Prop) (f : ℂ → ℂ) : Prop :=
  ∃ P : ℂ[X], ∀ x, C x → f x = P.eval x

private lemma isPolyOn_const (C : ℂ → Prop) (c : ℂ) : IsPolyOn C (fun _ ↦ c) :=
  ⟨Polynomial.C c, fun _ _ ↦ by simp⟩

private lemma isPolyOn_id (C : ℂ → Prop) : IsPolyOn C (fun x ↦ x) :=
  ⟨Polynomial.X, fun _ _ ↦ by simp⟩

private lemma IsPolyOn.add {C : ℂ → Prop} {f g : ℂ → ℂ} (hf : IsPolyOn C f) (hg : IsPolyOn C g) :
    IsPolyOn C (fun x ↦ f x + g x) :=
  let ⟨P, hP⟩ := hf; let ⟨Q, hQ⟩ := hg; ⟨P + Q, fun x hx ↦ by simp [hP x hx, hQ x hx]⟩

private lemma IsPolyOn.sub {C : ℂ → Prop} {f g : ℂ → ℂ} (hf : IsPolyOn C f) (hg : IsPolyOn C g) :
    IsPolyOn C (fun x ↦ f x - g x) :=
  let ⟨P, hP⟩ := hf; let ⟨Q, hQ⟩ := hg; ⟨P - Q, fun x hx ↦ by simp [hP x hx, hQ x hx]⟩

private lemma IsPolyOn.mul {C : ℂ → Prop} {f g : ℂ → ℂ} (hf : IsPolyOn C f) (hg : IsPolyOn C g) :
    IsPolyOn C (fun x ↦ f x * g x) :=
  let ⟨P, hP⟩ := hf; let ⟨Q, hQ⟩ := hg; ⟨P * Q, fun x hx ↦ by simp [hP x hx, hQ x hx]⟩

private lemma IsPolyOn.pow {C : ℂ → Prop} {f : ℂ → ℂ} (hf : IsPolyOn C f) (m : ℕ) :
    IsPolyOn C (fun x ↦ f x ^ m) :=
  let ⟨P, hP⟩ := hf; ⟨P ^ m, fun x hx ↦ by simp [hP x hx]⟩

private lemma IsPolyOn.sum {C : ℂ → Prop} {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyOn C (f i)) : IsPolyOn C (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isPolyOn_const]
  | insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨P, hP⟩
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨Q, hQ⟩
    exact ⟨P + Q, fun x hx ↦ by
      simp only [Finset.sum_insert ha, Polynomial.eval_add, hP x hx, hQ x hx]⟩

private lemma IsPolyOn.congr {C : ℂ → Prop} {f g : ℂ → ℂ} (hf : IsPolyOn C f)
    (h : ∀ x, C x → f x = g x) : IsPolyOn C g :=
  let ⟨P, hP⟩ := hf; ⟨P, fun x hx ↦ (h x hx).symm.trans (hP x hx)⟩

private lemma isPolyOn_two_mul (C : ℂ → Prop) : IsPolyOn C (fun z ↦ 2 * z) :=
  (isPolyOn_const C 2).mul (isPolyOn_id C)

private lemma isPolyOn_four_sq_sub_two (C : ℂ → Prop) : IsPolyOn C (fun z ↦ 4 * z ^ 2 - 2) :=
  ((isPolyOn_const C 4).mul ((isPolyOn_id C).pow 2)).sub (isPolyOn_const C 2)

private lemma isPolyOn_sq_add_two (C : ℂ → Prop) : IsPolyOn C (fun z ↦ z ^ 2 + 2) :=
  ((isPolyOn_id C).pow 2).add (isPolyOn_const C 2)

private lemma isPolyOn_two_sq_sub_one (C : ℂ → Prop) : IsPolyOn C (fun z ↦ 2 * z ^ 2 - 1) :=
  ((isPolyOn_const C 2).mul ((isPolyOn_id C).pow 2)).sub (isPolyOn_const C 1)

private lemma isPolyOn_chebyshevT (C : ℂ → Prop) (k : ℤ) :
    IsPolyOn C (fun x ↦ (Chebyshev.T ℂ k).eval x) := ⟨Chebyshev.T ℂ k, fun _ _ ↦ rfl⟩

private lemma isPolyOn_chebyshevU (C : ℂ → Prop) (k : ℤ) :
    IsPolyOn C (fun x ↦ (Chebyshev.U ℂ k).eval x) := ⟨Chebyshev.U ℂ k, fun _ _ ↦ rfl⟩

private lemma isPolyOn_fibonacciPoly (C : ℂ → Prop) (k : ℕ) :
    IsPolyOn C (fun x ↦ (fibonacciPoly ℂ k).eval x) := ⟨fibonacciPoly ℂ k, fun _ _ ↦ rfl⟩

private lemma eq_of_isPolyOn {C : ℂ → Prop} {f g : ℂ → ℂ} (hf : IsPolyOn C f) (hg : IsPolyOn C g)
    (hC : ∀ m : ℕ, 2 ≤ m → C (m : ℂ)) (hnat : ∀ m : ℕ, 2 ≤ m → f (m : ℂ) = g (m : ℂ))
    {x : ℂ} (hx : C x) : f x = g x := by
  rcases hf with ⟨P, hP⟩; rcases hg with ⟨Q, hQ⟩
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ))
      fun a b h ↦ by simpa using Nat.cast_injective h).mono ?_
    rintro _ ⟨m, rfl⟩
    rw [Set.mem_ofPred_eq, ← hP _ (hC _ (by omega)), ← hQ _ (hC _ (by omega)), hnat _ (by omega)]
  rw [hP x hx, hQ x hx, hPQ]

private lemma sqrt_sq_pow_even (z : ℂ) (j : ℕ) : Complex.sqrt z ^ (2 * j) = z ^ j := by
  rw [pow_mul, complex_sqrt_sq]

private lemma neg_one_pow_even (j : ℕ) : (-1 : ℂ) ^ (2 * j) = 1 := by simp

private lemma neg_one_pow_odd (j : ℕ) : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
  rw [pow_add, pow_one, neg_one_pow_even, one_mul]

private lemma isPolyOn_zpow_sqrt4_one_sub {C : ℂ → Prop} {p q : ℂ → ℂ} (hp : IsPolyOn C p)
    (hq : IsPolyOn C q) (hq0 : ∀ x, C x → q x ≠ 0) {n m : ℕ} (hm : m ≤ n) :
    IsPolyOn C (fun x ↦ q x ^ n *
      (p x / q x * Complex.sqrt (x ^ 2 + 4)) ^ ((m : ℤ) - 1) * (1 - (-1 : ℂ) ^ m)) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (isPolyOn_const C 0).congr fun x _ ↦ by
      rw [← two_mul, neg_one_pow_even, sub_self, mul_zero]
  · refine (((hq.pow (n - 2 * j)).mul (hp.pow (2 * j))).mul
      ((((isPolyOn_id C).pow 2).add (isPolyOn_const C 4)).pow j) |>.mul
        (isPolyOn_const C 2)).congr fun x hx ↦ ?_
    have hq' := hq0 x hx
    rw [show ((2 * j + 1 : ℕ) : ℤ) - 1 = ((2 * j : ℕ) : ℤ) by omega, zpow_natCast,
      mul_pow, div_pow, sqrt_sq_pow_even, neg_one_pow_odd,
      show q x ^ n = q x ^ (n - 2 * j) * q x ^ (2 * j) by rw [← pow_add]; congr 1; omega]
    field_simp [hq']; ring

private lemma isPolyOn_pow_sqrt1_pair {C : ℂ → Prop} {p q P0 P1 : ℂ → ℂ} {g : ℂ → ℕ → ℂ}
    (hp : IsPolyOn C p) (hq : IsPolyOn C q) (hq0 : ∀ x, C x → q x ≠ 0)
    (hP0 : IsPolyOn C P0) (hP1 : IsPolyOn C P1)
    (hg0 : ∀ x, C x → g x 0 = P0 x) (hg1 : ∀ x, C x → g x 1 = P1 x * Complex.sqrt (x ^ 2 - 1))
    (hgper : ∀ x j, g x (j + 2) = g x j) {n m : ℕ} (hm : m ≤ n) :
    IsPolyOn C (fun x ↦ q x ^ n * (p x / q x * Complex.sqrt (x ^ 2 - 1)) ^ m * g x m) := by
  have hx1 : IsPolyOn C (fun x ↦ x ^ 2 - 1) := ((isPolyOn_id C).pow 2).sub (isPolyOn_const C 1)
  have hge : ∀ x j, g x (2 * j) = g x 0 := fun x j ↦ by
    induction j with | zero => rfl | succ j ih => rw [Nat.mul_succ, hgper, ih]
  have hgo : ∀ x j, g x (2 * j + 1) = g x 1 := fun x j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, hgper, ih]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine (((hq.pow (n - 2 * j)).mul (hp.pow (2 * j))).mul (hx1.pow j) |>.mul hP0).congr
      fun x hx ↦ ?_
    have hq' := hq0 x hx
    rw [← two_mul, hge, hg0 x hx, mul_pow, div_pow, sqrt_sq_pow_even,
      show q x ^ n = q x ^ (n - 2 * j) * q x ^ (2 * j) by rw [← pow_add]; congr 1; omega]
    field_simp [hq']
  · refine (((hq.pow (n - (2 * j + 1))).mul (hp.pow (2 * j + 1))).mul (hx1.pow (j + 1)) |>.mul
      hP1).congr fun x hx ↦ ?_
    have hqpow : q x ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ (hq0 x hx)
    rw [hgo, hg1 x hx, mul_pow, div_pow, pow_succ (Complex.sqrt (x ^ 2 - 1)) (2 * j),
      sqrt_sq_pow_even, show q x ^ n = q x ^ (n - (2 * j + 1)) * q x ^ (2 * j + 1) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hqpow]
    rw [complex_sqrt_sq]; ring

private lemma isPolyOn_zpow_sqrt1_pair {C : ℂ → Prop} (hC1 : ∀ x, C x → x ^ 2 - 1 ≠ 0)
    {p q Q0 Q1 : ℂ → ℂ} {g : ℂ → ℕ → ℂ} (hp : IsPolyOn C p) (hq : IsPolyOn C q)
    (hp0 : ∀ x, C x → p x ≠ 0) (hq0 : ∀ x, C x → q x ≠ 0)
    (hQ0 : IsPolyOn C Q0) (hQ1 : IsPolyOn C Q1)
    (hg0 : ∀ x, C x → g x 0 = Q0 x * Complex.sqrt (x ^ 2 - 1))
    (hg1 : ∀ x, C x → g x 1 = Q1 x) (hgper : ∀ x j, g x (j + 2) = g x j)
    {n m : ℕ} (hm : m ≤ n) :
    IsPolyOn C (fun x ↦ q x ^ n * p x *
      (p x / q x * Complex.sqrt (x ^ 2 - 1)) ^ ((m : ℤ) - 1) * g x m) := by
  have hx1 : IsPolyOn C (fun x ↦ x ^ 2 - 1) := ((isPolyOn_id C).pow 2).sub (isPolyOn_const C 1)
  have hge : ∀ x j, g x (2 * j) = g x 0 := fun x j ↦ by
    induction j with | zero => rfl | succ j ih => rw [Nat.mul_succ, hgper, ih]
  have hgo : ∀ x j, g x (2 * j + 1) = g x 1 := fun x j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, hgper, ih]
  cases m with
  | zero =>
    refine ((hq.pow (n + 1)).mul hQ0).congr fun x hx ↦ ?_
    have hp' := hp0 x hx; have hq' := hq0 x hx; have hs := sqrt_ne_zero (hC1 x hx)
    rw [hg0 x hx]; simp only [CharP.cast_eq_zero, zero_sub, zpow_neg_one]
    field_simp [hp', hq', hs]; ring
  | succ d =>
    rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine (((hq.pow (n - 2 * j)).mul (hp.pow (2 * j + 1))).mul (hx1.pow j) |>.mul hQ1).congr
        fun x hx ↦ ?_
      have hq' := hq0 x hx
      rw [← two_mul, hgo, hg1 x hx, show ((2 * j + 1 : ℕ) : ℤ) - 1 = ((2 * j : ℕ) : ℤ) by omega,
        zpow_natCast, mul_pow, div_pow, sqrt_sq_pow_even,
        show q x ^ n = q x ^ (n - 2 * j) * q x ^ (2 * j) by rw [← pow_add]; congr 1; omega]
      field_simp [hq']; ring
    · refine (((hq.pow (n - (2 * j + 1))).mul (hp.pow (2 * j + 2))).mul (hx1.pow (j + 1)) |>.mul
        hQ0).congr fun x hx ↦ ?_
      have hqpow : q x ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ (hq0 x hx)
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hge, hg0 x hx,
        show ((2 * (j + 1) : ℕ) : ℤ) - 1 = ((2 * j + 1 : ℕ) : ℤ) by omega, zpow_natCast,
        mul_pow, div_pow, pow_succ (Complex.sqrt (x ^ 2 - 1)) (2 * j),
        sqrt_sq_pow_even (x ^ 2 - 1) j,
        show q x ^ n = q x ^ (n - (2 * j + 1)) * q x ^ (2 * j + 1) by
          rw [← pow_add]; congr 1; omega]
      field_simp [hqpow]
      rw [complex_sqrt_sq]; ring

private lemma isPolyOn_div_pow_nat {C : ℂ → Prop} {p q : ℂ → ℂ} (hp : IsPolyOn C p)
    (hq : IsPolyOn C q) (hq0 : ∀ x, C x → q x ≠ 0) {n j : ℕ} (hj : j ≤ n) :
    IsPolyOn C (fun x ↦ q x ^ n * (p x / q x) ^ j) :=
  ((hq.pow (n - j)).mul (hp.pow j)).congr fun x hx ↦ by
    have hq' := hq0 x hx
    rw [div_pow, show q x ^ n = q x ^ (n - j) * q x ^ j by rw [← pow_add]; congr 1; omega]
    field_simp [hq']

private lemma isPolyOn_div_zpow {C : ℂ → Prop} {p q : ℂ → ℂ} (hp : IsPolyOn C p)
    (hq : IsPolyOn C q) (hp0 : ∀ x, C x → p x ≠ 0) (hq0 : ∀ x, C x → q x ≠ 0)
    {n k : ℕ} (hk : k ≤ n) : IsPolyOn C (fun x ↦ q x ^ n * p x * (p x / q x) ^ ((k : ℤ) - 1)) := by
  cases k with
  | zero =>
    exact (hq.pow (n + 1)).congr fun x hx ↦ by
      have hp' := hp0 x hx; have hq' := hq0 x hx
      simp only [CharP.cast_eq_zero, zero_sub, zpow_neg_one]; field_simp [hp', hq']; ring
  | succ j =>
    exact ((hq.pow (n - j)).mul (hp.pow (j + 1))).congr fun x hx ↦ by
      have hq' := hq0 x hx
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, zpow_natCast, div_pow,
        show q x ^ n = q x ^ (n - j) * q x ^ j by rw [← pow_add]; congr 1; omega]
      field_simp [hq']; ring

private lemma isPolyOn_lhs_regimeA {C : ℂ → Prop} (hC0 : ∀ x, C x → x ≠ 0) (n : ℕ)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ n) (T : ℕ → ℂ → ℂ) (hT : ∀ k, IsPolyOn C (T k)) :
    IsPolyOn C (fun x ↦ x ^ n * ∑ k ∈ s,
      (n.choose k : ℂ) * (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
        (1 - (-1 : ℂ) ^ (n - k)) * T k x) := by
  refine (IsPolyOn.sum s _ fun k hk ↦ ((isPolyOn_const C (n.choose k : ℂ)).mul
    (isPolyOn_zpow_sqrt4_one_sub (isPolyOn_two_sq_sub_one C) (isPolyOn_id C) hC0
      (n := n) (m := n - k) (by omega))).mul (hT k)).congr fun x _ ↦ ?_
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := hs k hk
  rw [show ((n : ℤ) - k - 1) = (((n - k : ℕ) : ℤ) - 1) by omega,
    show (2 * x ^ 2 - 1) / x * Complex.sqrt (x ^ 2 + 4) =
      Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x by ring]; ring

private lemma isPolyOn_rhs_regimeA {C : ℂ → Prop} (hC0 : ∀ x, C x → x ≠ 0) (n : ℕ)
    (lead : ℂ → ℂ) (fR : ℂ → ℕ → ℂ) (hfR : ∀ m ≤ n, IsPolyOn C (fun z ↦ lead z * fR z m)) :
    IsPolyOn C (fun z ↦ z ^ n * (lead z * ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * ((4 * z ^ 2 - 2) / z) ^ (k - 1) * fR z (n - k) *
        (fibonacciPoly ℂ k).eval z)) := by
  refine (IsPolyOn.sum (Finset.Icc 1 n) _ fun k hk ↦
    ((((isPolyOn_const C (n.choose k : ℂ)).mul ((isPolyOn_id C).pow (n - (k - 1)))).mul
      (isPolyOn_div_pow_nat (isPolyOn_four_sq_sub_two C) (isPolyOn_id C) hC0
        (n := k - 1) (j := k - 1) le_rfl)).mul
        (hfR (n - k) (Nat.sub_le n k))).mul (isPolyOn_fibonacciPoly C k)).congr fun z _ ↦ ?_
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1; have hkn := (Finset.mem_Icc.mp hk).2
  rw [show z ^ n = z ^ (n - (k - 1)) * z ^ (k - 1) by rw [← pow_add]; congr 1; omega]; ring

private lemma isPolyOn_lhs_regimeBC {C : ℂ → Prop} {q : ℂ → ℂ} (hq : IsPolyOn C q) (n : ℕ)
    (lead : ℂ → ℂ) (fP : ℂ → ℕ → ℂ)
    (hfP : ∀ k ≤ n, IsPolyOn C (fun x ↦ lead x * q x ^ k * fP x k))
    (T : ℕ → ℂ → ℂ) (hT : ∀ k, IsPolyOn C (T k)) :
    IsPolyOn C (fun x ↦ 2 ^ n * q x ^ n * (lead x * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * fP x k * (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
        (1 - (-1 : ℂ) ^ (n - k)) * T k x)) := by
  refine (IsPolyOn.sum (Finset.range (n + 1)) _ fun k hk ↦
    (((((isPolyOn_const C (n.choose k : ℂ)).mul ((isPolyOn_const C 2).pow k)).mul
      (hq.pow (n - k))).mul (hfP k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).mul
        (isPolyOn_zpow_sqrt4_one_sub (isPolyOn_id C) (isPolyOn_const C 2)
          (fun _ _ ↦ two_ne_zero) (n := n - k) (m := n - k) le_rfl)).mul
            (hT k)).congr fun x _ ↦ ?_
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (((n - k : ℕ) : ℤ) - 1) = (n : ℤ) - k - 1 by omega, div_mul_eq_mul_div x 2,
    show q x ^ n = q x ^ (n - k) * q x ^ k by rw [← pow_add]; congr 1; omega,
    show (2 : ℂ) ^ n = 2 ^ k * 2 ^ (n - k) by rw [← pow_add]; congr 1; omega]; ring

private lemma isPolyOn_rhs_regimeBC {C : ℂ → Prop} (n : ℕ) (s : Finset ℕ) (lead : ℂ → ℂ)
    (fR : ℂ → ℕ → ℂ) (hfR : ∀ m ≤ n, IsPolyOn C (fun z ↦ lead z * fR z m))
    (F : ℕ → ℂ → ℂ) (hF : ∀ k, IsPolyOn C (F k)) :
    IsPolyOn C (fun z ↦ lead z * ∑ k ∈ s, (n.choose k : ℂ) * fR z (n - k) * F k z) := by
  refine (IsPolyOn.sum s _ fun k _ ↦ ((isPolyOn_const C (n.choose k : ℂ)).mul
    (hfR (n - k) (Nat.sub_le n k))).mul (hF k)).congr fun z _ ↦ ?_
  simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Regime A (`T_{2k}`, `U_{2k}`, `T_{2k+1}`, `U_{2k+1}` with `F_k`) -/

/-- Mixed-index binomial identity pairing `T_{2k}(x)` and `F_k(x)`. -/
theorem sum_choose_chebyshevT_two_mul_eq_fibonacciPoly {n : ℕ} {x : ℂ} (hx : x ≠ 0) :
    ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ (n - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
          (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ (n - k) * (1 + (-1 : ℂ) ^ (n - k)) *
          (fibonacciPoly ℂ k).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0
  have hL : IsPolyOn C (fun z ↦ z ^ n * ∑ k ∈ Finset.range n,
        (n.choose k : ℂ) * (Complex.sqrt (z ^ 2 + 4) * (2 * z ^ 2 - 1) / z) ^ (n - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval z) :=
    (isPolyOn_lhs_regimeA (fun _ h ↦ h) n (Finset.range n)
      (fun _ hk ↦ (Finset.mem_range.mp hk).le)
      (fun k z ↦ (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval z)
      (fun k ↦ isPolyOn_chebyshevT C _)).congr fun z _ ↦ by
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn := Finset.mem_range.mp hk
        rw [show ((n : ℤ) - k - 1) = ((n - k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hR : IsPolyOn C (fun z ↦ z ^ n * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * z ^ 2 - 2) / z) ^ (k - 1) *
          (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ (n - k) * (1 + (-1 : ℂ) ^ (n - k)) *
          (fibonacciPoly ℂ k).eval z) :=
    (isPolyOn_rhs_regimeA (fun _ h ↦ h) n (fun _ ↦ 1)
      (fun z m ↦ (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ m * (1 + (-1 : ℂ) ^ m))
      (fun m hm ↦ (isPolyOn_pow_sqrt1_pair (g := fun _ j ↦ 1 + (-1 : ℂ) ^ j)
        (isPolyOn_two_mul C) (isPolyOn_const C 1) (fun _ _ ↦ one_ne_zero)
        (isPolyOn_const C 2) (isPolyOn_const C 0) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ by norm_num) (fun _ j ↦ by simp [pow_add]) (n := n) hm).congr
        fun z _ ↦ by simp)).congr fun z _ ↦ by
          rw [one_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine mul_left_cancel₀ (pow_ne_zero n hx) (eq_of_isPolyOn hL hR
    (fun m hm ↦ (nondeg_natCast hm).1) (fun m hm ↦ ?_) hx)
  congr 1; have hd := nondeg_natCast hm
  have hfe := tau2Series_rescale_phiSeries_functional_eq hd.1
  rw [sinhSeries_eq_egf_parity, coshSeries_eq_egf_parity, tau2Series_def, phiSeries_def,
    egf_eq_rescale_one (fun n ↦ (Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval _)] at hfe
  have hex := extract_egf_eq hfe n
  set A : ℂ := Complex.sqrt ((m : ℂ) ^ 2 + 4) * (2 * (m : ℂ) ^ 2 - 1) / m
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero (sqrt_ne_zero hd.2.2.2.1) hd.2.2.2.2) hd.1
  have hL' : (2 : ℂ) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * 1 ^ k * A ^ (n - k) *
        ((1 - (-1 : ℂ) ^ (n - k)) / 2) * (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval (m : ℂ) =
      A * ∑ k ∈ Finset.range n, (n.choose k : ℂ) * A ^ (n - k - 1) *
        (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval (m : ℂ) := by
    rw [Finset.sum_range_succ]; simp only [Nat.sub_self, pow_zero, sub_self, zero_div, mul_zero,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hApow : A ^ (n - k) = A ^ (n - k - 1) * A := by
      conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega, pow_succ]
    rw [hApow]; ring
  exact mul_left_cancel₀ hA
    (hL'.symm.trans (hex.trans (rhs_regimeA_eq n (m : ℂ) _ (fun j ↦ 1 + (-1 : ℂ) ^ j))))

/-- Mixed-index binomial identity pairing `U_{2k}(x)` and `F_k(x)`. -/
theorem sum_choose_chebyshevU_two_mul_eq_fibonacciPoly {n : ℕ} {x : ℂ} (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x =
      2 * x * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
          (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ k).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0 ∧ z ^ 2 - 1 ≠ 0
  have hL := isPolyOn_lhs_regimeA (fun _ h ↦ h.1) n (Finset.range (n + 1))
    (fun _ hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (fun k z ↦ (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevU C _)
  have hR : IsPolyOn C (fun z ↦ z ^ n * (2 * z * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * z ^ 2 - 2) / z) ^ (k - 1) *
          (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha z - (-1 : ℂ) ^ (n - k) * beta z) * (fibonacciPoly ℂ k).eval z)) :=
    (isPolyOn_rhs_regimeA (fun _ h ↦ h.1) n (fun z ↦ 2 * z)
      (fun z m ↦ (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ ((m : ℤ) - 1) *
        (alpha z - (-1 : ℂ) ^ m * beta z))
      (fun m hm ↦ (isPolyOn_zpow_sqrt1_pair (g := fun z j ↦ alpha z - (-1 : ℂ) ^ j * beta z)
        (fun _ h ↦ h.2) (isPolyOn_two_mul C) (isPolyOn_const C 1)
        (fun _ h ↦ mul_ne_zero two_ne_zero h.1) (fun _ _ ↦ one_ne_zero)
        (isPolyOn_const C 2) (isPolyOn_two_mul C) (fun _ _ ↦ by simp [alpha_sub_beta])
        (fun _ _ ↦ by simp [alpha_add_beta]) (fun _ j ↦ by simp [pow_add]) hm).congr
        fun z _ ↦ by simp only [one_pow, one_mul, div_one]; ring)).congr fun z _ ↦ by
          congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn := (Finset.mem_Icc.mp hk).2
          rw [show (((n - k : ℕ) : ℤ) - 1) = (n : ℤ) - k - 1 by omega]; ring
  exact mul_left_cancel₀ (pow_ne_zero n hx) (eq_of_isPolyOn hL hR
    (fun m hm ↦ ⟨(nondeg_natCast hm).1, (nondeg_natCast hm).2.1⟩)
    (fun m hm ↦ by
      congr 1; have hd := nondeg_natCast hm
      have hfe := omega2Series_rescale_phiSeries_functional_eq hd.1
      rw [sinhSeries_eq_egf_parity, x_sinh_add_sqrt_cosh_eq_egf, omega2Series_def,
        phiSeries_def] at hfe
      exact regimeA_U_nondeg n hd.1 hd.2.1 hd.2.2.2.1 hd.2.2.2.2 _ _ hfe) ⟨hx, hx1⟩)

/-- Mixed-index binomial identity pairing `T_{2k+1}(x)` and `F_k(x)`. -/
theorem sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly {n : ℕ} {x : ℂ} (hx : x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
          (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ (n - k) *
          (alpha x + (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ k).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0
  have hL := isPolyOn_lhs_regimeA (fun _ h ↦ h) n (Finset.range (n + 1))
    (fun _ hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (fun k z ↦ (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevT C _)
  have hR : IsPolyOn C (fun z ↦ z ^ n * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * z ^ 2 - 2) / z) ^ (k - 1) *
          (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ (n - k) *
          (alpha z + (-1 : ℂ) ^ (n - k) * beta z) * (fibonacciPoly ℂ k).eval z) :=
    (isPolyOn_rhs_regimeA (fun _ h ↦ h) n (fun _ ↦ 1)
      (fun z m ↦ (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ m * (alpha z + (-1 : ℂ) ^ m * beta z))
      (fun m hm ↦ (isPolyOn_pow_sqrt1_pair (g := fun z j ↦ alpha z + (-1 : ℂ) ^ j * beta z)
        (isPolyOn_two_mul C) (isPolyOn_const C 1) (fun _ _ ↦ one_ne_zero)
        (isPolyOn_two_mul C) (isPolyOn_const C 2) (fun _ _ ↦ by simp [alpha_add_beta])
        (fun _ _ ↦ by simp [← sub_eq_add_neg, alpha_sub_beta])
        (fun _ j ↦ by simp [pow_add]) (n := n) hm).congr
        fun z _ ↦ by simp)).congr fun z _ ↦ by
          rw [one_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine mul_left_cancel₀ (pow_ne_zero n hx) (eq_of_isPolyOn hL hR
    (fun m hm ↦ (nondeg_natCast hm).1) (fun m hm ↦ ?_) hx)
  congr 1; have hd := nondeg_natCast hm
  have hfe := tau1Series_rescale_phiSeries_functional_eq hd.1
  rw [sinhSeries_eq_egf_parity, x_cosh_add_sqrt_sinh_eq_egf, tau1Series_def, phiSeries_def,
    egf_eq_rescale_one (fun n ↦ (Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval _)] at hfe
  have hex := extract_egf_eq hfe n
  set A : ℂ := Complex.sqrt ((m : ℂ) ^ 2 + 4) * (2 * (m : ℂ) ^ 2 - 1) / m
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero (sqrt_ne_zero hd.2.2.2.1) hd.2.2.2.2) hd.1
  have hL' : (2 : ℂ) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * 1 ^ k * A ^ (n - k) *
        ((1 - (-1 : ℂ) ^ (n - k)) / 2) * (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval (m : ℂ) =
      A * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * A ^ ((n : ℤ) - k - 1) *
        (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval (m : ℂ) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [pow_sub_eq_mul_zpow hA (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  exact mul_left_cancel₀ hA (hL'.symm.trans (hex.trans
    (rhs_regimeA_eq n (m : ℂ) _ (fun j ↦ alpha (m : ℂ) + (-1 : ℂ) ^ j * beta (m : ℂ)))))

/-- Repaired mixed-index binomial identity pairing `U_{2k+1}(x)` and `F_k(x)` with leading
right-hand factor `2 * x`. -/
theorem sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly {n : ℕ} {x : ℂ} (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      2 * x * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
          (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2) * (fibonacciPoly ℂ k).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0 ∧ z ^ 2 - 1 ≠ 0
  have hL := isPolyOn_lhs_regimeA (fun _ h ↦ h.1) n (Finset.range (n + 1))
    (fun _ hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (fun k z ↦ (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevU C _)
  have hR : IsPolyOn C (fun z ↦ z ^ n * (2 * z * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((4 * z ^ 2 - 2) / z) ^ (k - 1) *
          (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha z ^ 2 - (-1 : ℂ) ^ (n - k) * beta z ^ 2) * (fibonacciPoly ℂ k).eval z)) :=
    (isPolyOn_rhs_regimeA (fun _ h ↦ h.1) n (fun z ↦ 2 * z)
      (fun z m ↦ (2 * z * Complex.sqrt (z ^ 2 - 1)) ^ ((m : ℤ) - 1) *
        (alpha z ^ 2 - (-1 : ℂ) ^ m * beta z ^ 2))
      (fun m hm ↦ (isPolyOn_zpow_sqrt1_pair
        (g := fun z j ↦ alpha z ^ 2 - (-1 : ℂ) ^ j * beta z ^ 2)
        (fun _ h ↦ h.2) (isPolyOn_two_mul C) (isPolyOn_const C 1)
        (fun _ h ↦ mul_ne_zero two_ne_zero h.1) (fun _ _ ↦ one_ne_zero)
        ((isPolyOn_const C 4).mul (isPolyOn_id C)) (isPolyOn_four_sq_sub_two C)
        (fun _ _ ↦ by simp [alpha_sq_sub_beta_sq]) (fun _ _ ↦ by simp [alpha_sq_add_beta_sq])
        (fun _ j ↦ by simp [pow_add]) hm).congr
        fun z _ ↦ by simp only [one_pow, one_mul, div_one]; ring)).congr fun z _ ↦ by
          congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn := (Finset.mem_Icc.mp hk).2
          rw [show (((n - k : ℕ) : ℤ) - 1) = (n : ℤ) - k - 1 by omega]; ring
  exact mul_left_cancel₀ (pow_ne_zero n hx) (eq_of_isPolyOn hL hR
    (fun m hm ↦ ⟨(nondeg_natCast hm).1, (nondeg_natCast hm).2.1⟩)
    (fun m hm ↦ by
      congr 1; have hd := nondeg_natCast hm
      have hfe := omega1Series_rescale_phiSeries_functional_eq hd.1
      rw [sinhSeries_eq_egf_parity, sq_sinh_add_two_xs_cosh_eq_egf, omega1Series_def,
        phiSeries_def] at hfe
      exact regimeA_U_nondeg n hd.1 hd.2.1 hd.2.2.2.1 hd.2.2.2.2 _ _ hfe) ⟨hx, hx1⟩)

/-! ### Regime B (`T_k`, `U_k` with `F_{2k+1}`, `F_{2k}`) -/

/-- Mixed-index binomial identity pairing `T_k(x)` and `F_{2k+1}(x)`. -/
theorem sum_choose_chebyshevT_eq_fibonacciPoly_two_mul_add_one {n : ℕ} {x : ℂ} (hx : x ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ k *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) * (Chebyshev.T ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ (2 * k + 1)).eval x := by
  have hfe := rescale_tauSeries_phi1Series_functional_eq hx
  rw [x_sinh_add_sqrt4_cosh_eq_egf, coshSeries_eq_egf_parity, tauSeries_def, phi1Series_def,
    ← one_smul ℂ ((PowerSeries.egf _) * _)] at hfe
  exact regimeBC_T_identity n hx hx4 _ _ _ _ _ (fun _ ↦ one_mul _) hfe

/-- Repaired mixed-index binomial identity pairing `U_k(x)` and `F_{2k+1}(x)` with left-hand
base `x * √(x^2 + 4) / 2`. -/
theorem sum_choose_chebyshevU_eq_fibonacciPoly_two_mul_add_one {n : ℕ} {x : ℂ} (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ ((k : ℤ) - 1) *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) * (Chebyshev.U ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ ((n : ℤ) - k - 1) *
          (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k + 1)).eval x := by
  have hfe := rescale_omegaSeries_phi1Series_functional_eq hx
  rw [x_sinh_add_sqrt4_cosh_eq_egf, x_sinh_add_sqrt_cosh_eq_egf, omegaSeries_def,
    phi1Series_def] at hfe
  have hU := regimeBC_U_identity (cL' := Complex.sqrt (x ^ 2 - 1)) (kL := x) (kR := 1)
    n hx hx4 (div_ne_zero hx2 (mul_ne_zero two_ne_zero hx))
    (div_ne_zero (mul_ne_zero hx2 (sqrt_ne_zero hx1)) (mul_ne_zero two_ne_zero hx))
    (fun j ↦ rho x - (-1 : ℂ) ^ j * sigma x) (fun j ↦ rho x - (-1 : ℂ) ^ j * sigma x)
    (fun j ↦ alpha x - (-1 : ℂ) ^ j * beta x) (fun k ↦ (Chebyshev.U ℂ (k : ℤ)).eval x)
    (fun k ↦ (fibonacciPoly ℂ (2 * k + 1)).eval x) (fun _ ↦ rfl) (by field_simp [hx]) hfe
  rwa [one_mul] at hU

/-- Repaired mixed-index binomial identity pairing `T_k(x)` and `F_{2k}(x)` with leading
left-hand factor `x`. -/
theorem sum_choose_chebyshevT_eq_fibonacciPoly_two_mul {n : ℕ} {x : ℂ} (hx : x ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ k *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ (2 * k)).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0
  have h2z : ∀ z, C z → 2 * z ≠ 0 := fun z hz ↦ mul_ne_zero two_ne_zero hz
  have hL := isPolyOn_lhs_regimeBC (isPolyOn_two_mul C) n (fun z ↦ z)
    (fun z k ↦ ((z ^ 2 + 2) / (2 * z)) ^ k)
    (fun k _ ↦ ((isPolyOn_id C).mul (isPolyOn_div_pow_nat (isPolyOn_sq_add_two C)
      (isPolyOn_two_mul C) h2z le_rfl)).congr fun z _ ↦ by ring)
    (fun k z ↦ (Chebyshev.T ℂ (k : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevT C k)
  have hR : IsPolyOn C (fun z ↦ 2 ^ n * ((2 * z) ^ n * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ (2 * k)).eval z)) :=
    ((isPolyOn_const C (2 ^ n)).mul (isPolyOn_rhs_regimeBC n (Finset.Icc 1 n)
      (fun z ↦ (2 * z) ^ n)
      (fun z m ↦ ((z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z)) ^ m * (1 + (-1 : ℂ) ^ m))
      (fun m hm ↦ (isPolyOn_pow_sqrt1_pair (g := fun _ j ↦ 1 + (-1 : ℂ) ^ j)
        (isPolyOn_sq_add_two C) (isPolyOn_two_mul C) h2z (isPolyOn_const C 2)
        (isPolyOn_const C 0) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
        (fun _ j ↦ by simp [pow_add]) hm).congr fun z _ ↦ by rw [div_mul_eq_mul_div]; ring)
      (fun k z ↦ (fibonacciPoly ℂ (2 * k)).eval z)
      (fun k ↦ isPolyOn_fibonacciPoly C (2 * k)))).congr fun z _ ↦ by
        congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpoly := eq_of_isPolyOn hL hR (fun m hm ↦ (nondeg_natCast hm).1) (fun m hm ↦ by
    have hd := nondeg_natCast hm
    have hfe := rescale_tauSeries_phi2Series_functional_eq hd.1
    rw [sinhSeries_eq_egf_parity, coshSeries_eq_egf_parity, tauSeries_def, phi2Series_def] at hfe
    have hT := regimeBC_T_identity n hd.1 hd.2.2.2.1 _ (fun m ↦ 1 - (-1 : ℂ) ^ m) _ _ _
      (fun _ ↦ by ring) hfe
    conv_rhs at hT => rw [sum_range_succ_eq_sum_Icc n _ (by simp [fibonacciPoly_zero])]
    linear_combination (2 ^ n * (2 * (m : ℂ)) ^ n) * hT) hx
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n two_ne_zero) (pow_ne_zero n (h2z x hx)))
    (by linear_combination hpoly)

/-- Repaired mixed-index binomial identity pairing `U_k(x)` and `F_{2k}(x)` with right-hand
factor `α(x) - (-1)^(n-k) β(x)`. -/
theorem sum_choose_chebyshevU_eq_fibonacciPoly_two_mul {n : ℕ} {x : ℂ} (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ ((k : ℤ) - 1) *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ (k : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ ((n : ℤ) - k - 1) *
          (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k)).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0 ∧ z ^ 2 - 1 ≠ 0 ∧ z ^ 2 + 2 ≠ 0
  have h2z : ∀ z, C z → 2 * z ≠ 0 := fun z h ↦ mul_ne_zero two_ne_zero h.1
  have hL := isPolyOn_lhs_regimeBC (isPolyOn_two_mul C) n (fun z ↦ z * (z ^ 2 + 2))
    (fun z k ↦ ((z ^ 2 + 2) / (2 * z)) ^ ((k : ℤ) - 1))
    (fun k _ ↦ ((isPolyOn_id C).mul (isPolyOn_div_zpow (isPolyOn_sq_add_two C)
      (isPolyOn_two_mul C) (fun _ h ↦ h.2.2) h2z le_rfl)).congr fun z _ ↦ by ring)
    (fun k z ↦ (Chebyshev.U ℂ (k : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevU C k)
  have hR : IsPolyOn C (fun z ↦ 2 ^ n * ((2 * z) ^ n * (z ^ 2 + 2) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          ((z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z)) ^ ((n : ℤ) - k - 1) *
          (alpha z - (-1 : ℂ) ^ (n - k) * beta z) * (fibonacciPoly ℂ (2 * k)).eval z)) :=
    ((isPolyOn_const C (2 ^ n)).mul (isPolyOn_rhs_regimeBC n (Finset.range (n + 1))
      (fun z ↦ (2 * z) ^ n * (z ^ 2 + 2))
      (fun z m ↦ ((z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z)) ^ ((m : ℤ) - 1) *
        (alpha z - (-1 : ℂ) ^ m * beta z))
      (fun m hm ↦ (isPolyOn_zpow_sqrt1_pair (g := fun z j ↦ alpha z - (-1 : ℂ) ^ j * beta z)
        (fun _ h ↦ h.2.1) (isPolyOn_sq_add_two C) (isPolyOn_two_mul C)
        (fun _ h ↦ h.2.2) h2z (isPolyOn_const C 2) (isPolyOn_two_mul C)
        (fun _ _ ↦ by simp [alpha_sub_beta]) (fun _ _ ↦ by simp [alpha_add_beta])
        (fun _ j ↦ by simp [pow_add]) hm).congr fun z _ ↦ by rw [div_mul_eq_mul_div]; ring)
      (fun k z ↦ (fibonacciPoly ℂ (2 * k)).eval z)
      (fun k ↦ isPolyOn_fibonacciPoly C (2 * k)))).congr fun z _ ↦ by
        congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show (((n - k : ℕ) : ℤ) - 1) = (n : ℤ) - k - 1 by omega]; ring
  have hpoly := eq_of_isPolyOn hL hR
    (fun m hm ↦ ⟨(nondeg_natCast hm).1, (nondeg_natCast hm).2.1, (nondeg_natCast hm).2.2.1⟩)
    (fun m hm ↦ by
      have hd := nondeg_natCast hm
      have hfe := rescale_omegaSeries_phi2Series_functional_eq hd.1
      rw [sinhSeries_eq_egf_parity, x_sinh_add_sqrt_cosh_eq_egf, omegaSeries_def,
        phi2Series_def] at hfe
      have hU := regimeBC_U_identity (cL' := Complex.sqrt ((m : ℂ) ^ 2 - 1))
        (kL := (m : ℂ)) (kR := 1) n hd.1 hd.2.2.2.1
        (div_ne_zero hd.2.2.1 (mul_ne_zero two_ne_zero hd.1))
        (div_ne_zero (mul_ne_zero hd.2.2.1 (sqrt_ne_zero hd.2.1)) (mul_ne_zero two_ne_zero hd.1))
        (fun j ↦ (1 - (-1 : ℂ) ^ j) / 2) (fun j ↦ 1 - (-1 : ℂ) ^ j)
        (fun j ↦ alpha (m : ℂ) - (-1 : ℂ) ^ j * beta (m : ℂ))
        (fun k ↦ (Chebyshev.U ℂ (k : ℤ)).eval (m : ℂ))
        (fun k ↦ (fibonacciPoly ℂ (2 * k)).eval (m : ℂ))
        (fun _ ↦ by ring) (by field_simp [hd.1]) hfe
      rw [one_mul] at hU
      linear_combination (2 ^ n * (2 * (m : ℂ)) ^ n * ((m : ℂ) ^ 2 + 2)) * hU) ⟨hx, hx1, hx2⟩
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero n two_ne_zero)
    (pow_ne_zero n (h2z x ⟨hx, hx1, hx2⟩))) hx2) (by linear_combination hpoly)

/-! ### Regime C (`T_{2k+1}`, `U_{2k+1}`, `T_{2k}`, `U_{2k}` with `F_{2k}`, `F_{2k+1}`)
-/

/-- Repaired mixed-index binomial identity pairing `T_{2k+1}(x)` and `F_{2k}(x)` with left-hand
exponent `(n : ℤ) - k - 1`. -/
theorem sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly_two_mul {n : ℕ} {x : ℂ}
    (hx21 : 2 * x ^ 2 - 1 ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) ^ k *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) ^ (n - k) *
          (alpha x + (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k)).eval x := by
  let C : ℂ → Prop := fun z ↦ 2 * z ^ 2 - 1 ≠ 0
  have h421 : ∀ z, C z → 4 * z ^ 2 - 2 ≠ 0 := fun z h ↦ by
    rw [show 4 * z ^ 2 - 2 = 2 * (2 * z ^ 2 - 1) by ring]; exact mul_ne_zero two_ne_zero h
  have hL := isPolyOn_lhs_regimeBC (isPolyOn_four_sq_sub_two C) n (fun z ↦ z)
    (fun z k ↦ ((z ^ 2 + 2) / (4 * z ^ 2 - 2)) ^ k)
    (fun k _ ↦ ((isPolyOn_id C).mul (isPolyOn_div_pow_nat (isPolyOn_sq_add_two C)
      (isPolyOn_four_sq_sub_two C) h421 le_rfl)).congr fun z _ ↦ by ring)
    (fun k z ↦ (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevT C _)
  have hR : IsPolyOn C (fun z ↦ 2 ^ (2 * n) * ((2 * z ^ 2 - 1) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (z * (z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z ^ 2 - 1)) ^ (n - k) *
          (alpha z + (-1 : ℂ) ^ (n - k) * beta z) * (fibonacciPoly ℂ (2 * k)).eval z)) :=
    ((isPolyOn_const C (2 ^ (2 * n))).mul (isPolyOn_rhs_regimeBC n
      (Finset.range (n + 1)) (fun z ↦ (2 * z ^ 2 - 1) ^ n)
      (fun z m ↦ (z * (z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z ^ 2 - 1)) ^ m *
        (alpha z + (-1 : ℂ) ^ m * beta z))
      (fun m hm ↦ (isPolyOn_pow_sqrt1_pair (g := fun z j ↦ alpha z + (-1 : ℂ) ^ j * beta z)
        ((isPolyOn_id C).mul (isPolyOn_sq_add_two C))
        (isPolyOn_two_sq_sub_one C) (fun _ h ↦ h) (isPolyOn_two_mul C) (isPolyOn_const C 2)
        (fun _ _ ↦ by simp [alpha_add_beta])
        (fun _ _ ↦ by simp [← sub_eq_add_neg, alpha_sub_beta])
        (fun _ j ↦ by simp [pow_add]) hm).congr fun z _ ↦ by rw [div_mul_eq_mul_div]; ring)
      (fun k z ↦ (fibonacciPoly ℂ (2 * k)).eval z)
      (fun k ↦ isPolyOn_fibonacciPoly C (2 * k)))).congr fun z _ ↦ by
        congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfac : ∀ z : ℂ, 2 ^ n * (4 * z ^ 2 - 2) ^ n =
      2 ^ (2 * n) * (2 * z ^ 2 - 1) ^ n := fun z ↦ by
    rw [show 4 * z ^ 2 - 2 = 2 * (2 * z ^ 2 - 1) by ring, mul_pow, Nat.two_mul n, pow_add]; ring
  have hpoly := eq_of_isPolyOn hL hR (fun m hm ↦ (nondeg_natCast hm).2.2.2.2) (fun m hm ↦ by
    have hd := nondeg_natCast hm
    have hfe := rescale_tau1Series_phi2Series_functional_eq hd.2.2.2.2
    rw [sinhSeries_eq_egf_parity, x_cosh_add_sqrt_sinh_eq_egf, tau1Series_def,
      phi2Series_def] at hfe
    have hT := regimeBC_T_identity n hd.1 hd.2.2.2.1 _ (fun m ↦ 1 - (-1 : ℂ) ^ m) _ _ _
      (fun _ ↦ by ring) hfe
    rw [hfac (m : ℂ)]
    linear_combination (2 ^ (2 * n) * (2 * (m : ℂ) ^ 2 - 1) ^ n) * hT) hx21
  rw [hfac x] at hpoly
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (2 * n) two_ne_zero)
    (pow_ne_zero n hx21)) (by linear_combination hpoly)

/-- Mixed-index binomial identity pairing `U_{2k+1}(x)` and `F_{2k}(x)`. -/
theorem sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly_two_mul {n : ℕ} {x : ℂ}
    (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) ^ ((k : ℤ) - 1) *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
      2 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2) * (fibonacciPoly ℂ (2 * k)).eval x := by
  let C : ℂ → Prop := fun z ↦ z ≠ 0 ∧ z ^ 2 - 1 ≠ 0 ∧ z ^ 2 + 2 ≠ 0 ∧ 2 * z ^ 2 - 1 ≠ 0
  have h421 : ∀ z, C z → 4 * z ^ 2 - 2 ≠ 0 := fun z h ↦ by
    rw [show 4 * z ^ 2 - 2 = 2 * (2 * z ^ 2 - 1) by ring]; exact mul_ne_zero two_ne_zero h.2.2.2
  have hL := isPolyOn_lhs_regimeBC (isPolyOn_four_sq_sub_two C) n (fun z ↦ z * (z ^ 2 + 2))
    (fun z k ↦ ((z ^ 2 + 2) / (4 * z ^ 2 - 2)) ^ ((k : ℤ) - 1))
    (fun k _ ↦ ((isPolyOn_id C).mul (isPolyOn_div_zpow (isPolyOn_sq_add_two C)
      (isPolyOn_four_sq_sub_two C) (fun _ h ↦ h.2.2.1) h421 le_rfl)).congr fun z _ ↦ by ring)
    (fun k z ↦ (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval z) (fun k ↦ isPolyOn_chebyshevU C _)
  have hR : IsPolyOn C (fun z ↦ 2 ^ (2 * n + 1) *
      ((2 * z ^ 2 - 1) ^ n * (z * (z ^ 2 + 2)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (z * (z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha z ^ 2 - (-1 : ℂ) ^ (n - k) * beta z ^ 2) *
          (fibonacciPoly ℂ (2 * k)).eval z)) :=
    ((isPolyOn_const C (2 ^ (2 * n + 1))).mul (isPolyOn_rhs_regimeBC n
      (Finset.range (n + 1)) (fun z ↦ (2 * z ^ 2 - 1) ^ n * (z * (z ^ 2 + 2)))
      (fun z m ↦ (z * (z ^ 2 + 2) * Complex.sqrt (z ^ 2 - 1) / (2 * z ^ 2 - 1)) ^ ((m : ℤ) - 1) *
        (alpha z ^ 2 - (-1 : ℂ) ^ m * beta z ^ 2))
      (fun m hm ↦ (isPolyOn_zpow_sqrt1_pair
        (g := fun z j ↦ alpha z ^ 2 - (-1 : ℂ) ^ j * beta z ^ 2) (fun _ h ↦ h.2.1)
        ((isPolyOn_id C).mul (isPolyOn_sq_add_two C)) (isPolyOn_two_sq_sub_one C)
        (fun _ h ↦ mul_ne_zero h.1 h.2.2.1) (fun _ h ↦ h.2.2.2)
        ((isPolyOn_const C 4).mul (isPolyOn_id C)) (isPolyOn_four_sq_sub_two C)
        (fun _ _ ↦ by simp [alpha_sq_sub_beta_sq]) (fun _ _ ↦ by simp [alpha_sq_add_beta_sq])
        (fun _ j ↦ by simp [pow_add]) hm).congr fun z _ ↦ by rw [div_mul_eq_mul_div]; ring)
      (fun k z ↦ (fibonacciPoly ℂ (2 * k)).eval z)
      (fun k ↦ isPolyOn_fibonacciPoly C (2 * k)))).congr fun z _ ↦ by
        congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show (((n - k : ℕ) : ℤ) - 1) = (n : ℤ) - k - 1 by omega]; ring
  have hfac : ∀ z : ℂ, 2 ^ n * (4 * z ^ 2 - 2) ^ n =
      2 ^ (2 * n) * (2 * z ^ 2 - 1) ^ n := fun z ↦ by
    rw [show 4 * z ^ 2 - 2 = 2 * (2 * z ^ 2 - 1) by ring, mul_pow, Nat.two_mul n, pow_add]; ring
  have hpoly := eq_of_isPolyOn hL hR
    (fun m hm ↦ ⟨(nondeg_natCast hm).1, (nondeg_natCast hm).2.1, (nondeg_natCast hm).2.2.1,
      (nondeg_natCast hm).2.2.2.2⟩)
    (fun m hm ↦ by
      have hd := nondeg_natCast hm
      have h421' : 4 * (m : ℂ) ^ 2 - 2 ≠ 0 := by
        rw [show 4 * (m : ℂ) ^ 2 - 2 = 2 * (2 * (m : ℂ) ^ 2 - 1) by ring]
        exact mul_ne_zero two_ne_zero hd.2.2.2.2
      have hfe := rescale_omega1Series_phi2Series_functional_eq hd.2.2.2.2
      rw [sinhSeries_eq_egf_parity, sq_sinh_add_two_xs_cosh_eq_egf, omega1Series_def,
        phi2Series_def] at hfe
      have hU := regimeBC_U_identity (cL' := Complex.sqrt ((m : ℂ) ^ 2 - 1)) (kL := 1) (kR := 2)
        n hd.1 hd.2.2.2.1 (div_ne_zero hd.2.2.1 h421')
        (div_ne_zero (mul_ne_zero (mul_ne_zero hd.1 hd.2.2.1) (sqrt_ne_zero hd.2.1)) hd.2.2.2.2)
        (fun j ↦ (1 - (-1 : ℂ) ^ j) / 2) (fun j ↦ 1 - (-1 : ℂ) ^ j)
        (fun j ↦ alpha (m : ℂ) ^ 2 - (-1 : ℂ) ^ j * beta (m : ℂ) ^ 2)
        (fun k ↦ (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval (m : ℂ))
        (fun k ↦ (fibonacciPoly ℂ (2 * k)).eval (m : ℂ)) (fun _ ↦ by ring) (by
          simp only [show 4 * (m : ℂ) ^ 2 - 2 = 2 * (2 * (m : ℂ) ^ 2 - 1) by ring]
          field_simp [hd.1, hd.2.2.2.2, two_ne_zero]) hfe
      rw [one_mul] at hU
      rw [hfac (m : ℂ), pow_succ 2 (2 * n)]
      linear_combination (2 ^ (2 * n) * ((2 * (m : ℂ) ^ 2 - 1) ^ n *
        ((m : ℂ) * ((m : ℂ) ^ 2 + 2)))) * hU) ⟨hx, hx1, hx2, hx21⟩
  rw [hfac x, pow_succ 2 (2 * n)] at hpoly
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (2 * n) two_ne_zero)
    (mul_ne_zero (pow_ne_zero n hx21) (mul_ne_zero hx hx2))) (by linear_combination hpoly)

/-- Mixed-index binomial identity pairing `T_{2k}(x)` and `F_{2k+1}(x)`. -/
theorem sum_choose_chebyshevT_two_mul_eq_fibonacciPoly_two_mul_add_one {n : ℕ} {x : ℂ}
    (hx : x ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0) (hx21 : 2 * x ^ 2 - 1 ≠ 0) :
    x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) ^ k *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) *
          (Chebyshev.T ℂ ((2 * k : ℕ) : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) ^ (n - k) *
          (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ (2 * k + 1)).eval x := by
  have hfe := rescale_tau2Series_phi1Series_functional_eq hx21
  rw [x_sinh_add_sqrt4_cosh_eq_egf, coshSeries_eq_egf_parity, tau2Series_def,
    phi1Series_def, ← one_smul ℂ ((PowerSeries.egf _) * _)] at hfe
  exact regimeBC_T_identity n hx hx4 _ _ _ _ _ (fun _ ↦ one_mul _) hfe

/-- Mixed-index binomial identity pairing `U_{2k}(x)` and `F_{2k+1}(x)`. -/
theorem sum_choose_chebyshevU_two_mul_eq_fibonacciPoly_two_mul_add_one {n : ℕ} {x : ℂ}
    (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx2 : x ^ 2 + 2 ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0)
    (hx21 : 2 * x ^ 2 - 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) ^ ((k : ℤ) - 1) *
          (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
          (rho x - (-1 : ℂ) ^ (n - k) * sigma x) *
          (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x =
      2 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k + 1)).eval x := by
  have h421 : 4 * x ^ 2 - 2 ≠ 0 := by
    rw [show 4 * x ^ 2 - 2 = 2 * (2 * x ^ 2 - 1) by ring]; exact mul_ne_zero two_ne_zero hx21
  have hfe := rescale_omega2Series_phi1Series_functional_eq hx21
  rw [x_sinh_add_sqrt4_cosh_eq_egf, x_sinh_add_sqrt_cosh_eq_egf, omega2Series_def,
    phi1Series_def] at hfe
  have hU := regimeBC_U_identity (cL' := Complex.sqrt (x ^ 2 - 1)) (kL := 1) (kR := 2)
    n hx hx4 (div_ne_zero hx2 h421)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hx hx2) (sqrt_ne_zero hx1)) hx21)
    (fun j ↦ rho x - (-1 : ℂ) ^ j * sigma x) (fun j ↦ rho x - (-1 : ℂ) ^ j * sigma x)
    (fun j ↦ alpha x - (-1 : ℂ) ^ j * beta x)
    (fun k ↦ (Chebyshev.U ℂ ((2 * k : ℕ) : ℤ)).eval x)
    (fun k ↦ (fibonacciPoly ℂ (2 * k + 1)).eval x) (fun _ ↦ rfl) (by
      simp only [show 4 * x ^ 2 - 2 = 2 * (2 * x ^ 2 - 1) by ring]
      field_simp [hx, hx21, two_ne_zero]) hfe
  rwa [one_mul] at hU

/-! ### Errata 5–9 counterexamples -/

/-- Counterexample refuting the un-doubled right-hand prefactor `x` in the `U_{2k+1}`–`F_k`
binomial identity: at `n = 1, x = 2`, the left-hand side is `8` while the right-hand side is `4`. -/
theorem erratum_thm8_eq4_counterexample :
    ¬ ∀ (n : ℕ) (x : ℂ), x ≠ 0 → x ^ 2 - 1 ≠ 0 →
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) ^ ((n : ℤ) - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
        x * ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) * ((4 * x ^ 2 - 2) / x) ^ (k - 1) *
            (2 * x * Complex.sqrt (x ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
            (alpha x ^ 2 - (-1 : ℂ) ^ (n - k) * beta x ^ 2) * (fibonacciPoly ℂ k).eval x := by
  intro h
  have hbad := h 1 2 (by norm_num) (by norm_num)
  have hgood := sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly (n := 1) (x := (2 : ℂ))
    (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, Chebyshev.U_one] at hbad hgood
  have h0 : (8 : ℂ) = 0 := by linear_combination 2 * hbad - hgood
  norm_num at h0

/-- Counterexample refuting the left-hand base `x * √(x^2 + 4) / x` in place of
`x * √(x^2 + 4) / 2` in the `U_k`–`F_{2k+1}` binomial identity at `n = 1, x = 3`. -/
theorem erratum_thm8_eq6_counterexample :
    ¬ ∀ (n : ℕ) (x : ℂ), x ≠ 0 → x ^ 2 - 1 ≠ 0 → x ^ 2 + 2 ≠ 0 → x ^ 2 + 4 ≠ 0 →
      x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ ((k : ℤ) - 1) *
            (x * Complex.sqrt (x ^ 2 + 4) / x) ^ ((n : ℤ) - k - 1) *
            (rho x - (-1 : ℂ) ^ (n - k) * sigma x) * (Chebyshev.U ℂ (k : ℤ)).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ ((n : ℤ) - k - 1) *
            (alpha x - (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k + 1)).eval x := by
  intro h
  have hbad := h 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgood := sum_choose_chebyshevU_eq_fibonacciPoly_two_mul_add_one (n := 1) (x := (3 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, Chebyshev.U_one] at hbad hgood
  have heq := hbad.trans hgood.symm
  have hs : Complex.sqrt 13 ≠ 0 := sqrt_ne_zero (by norm_num)
  field_simp [hs] at heq; norm_num at heq

/-- Counterexample refuting the omission of the leading left-hand factor `x` in the `T_k`–`F_{2k}`
binomial identity: at `n = 1, x = 2`, the left-hand side is `2` while the right-hand side is `4`. -/
theorem erratum_thm8_eq7_counterexample :
    ¬ ∀ (n : ℕ) (x : ℂ), x ≠ 0 →
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ k *
            (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ (k : ℤ)).eval x =
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) * ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ (n - k) *
            (1 + (-1 : ℂ) ^ (n - k)) * (fibonacciPoly ℂ (2 * k)).eval x := by
  intro h
  have hbad := h 1 2 (by norm_num)
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, Chebyshev.T_zero] at hbad

/-- Counterexample refuting the right-hand factor `α(x) + (-1)^(n-k) β(x)` in place of
`α(x) - (-1)^(n-k) β(x)` in the `U_k`–`F_{2k}` binomial identity at `n = 1, x = 2`. -/
theorem erratum_thm8_eq8_counterexample :
    ¬ ∀ (n : ℕ) (x : ℂ), x ≠ 0 → x ^ 2 - 1 ≠ 0 → x ^ 2 + 2 ≠ 0 →
      x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((x ^ 2 + 2) / (2 * x)) ^ ((k : ℤ) - 1) *
            (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ ((n : ℤ) - k - 1) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.U ℂ (k : ℤ)).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) ^ ((n : ℤ) - k - 1) *
            (alpha x + (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k)).eval x := by
  intro h
  have hbad := h 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hgood := sum_choose_chebyshevU_eq_fibonacciPoly_two_mul (n := 1) (x := (2 : ℂ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Finset.sum_range_one,
    fibonacciPoly_zero, fibonacciPoly_two] at hbad hgood
  have heq := hbad.symm.trans hgood
  have hs : Complex.sqrt 3 ≠ 0 := sqrt_ne_zero (by norm_num)
  field_simp [hs] at heq
  have hsq := congrArg (· ^ 2) heq
  rw [mul_pow, complex_sqrt_sq] at hsq; norm_num at hsq

/-- Counterexample refuting the left-hand exponent `n - k` in place of `n - k - 1` on
`x * √(x^2 + 4) / 2` in the `T_{2k+1}`–`F_{2k}` binomial identity at `n = 1, x = 2`. -/
theorem erratum_thm8_eq9_counterexample :
    ¬ ∀ (n : ℕ) (x : ℂ), 2 * x ^ 2 - 1 ≠ 0 →
      x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) ^ k *
            (x * Complex.sqrt (x ^ 2 + 4) / 2) ^ (n - k) *
            (1 - (-1 : ℂ) ^ (n - k)) * (Chebyshev.T ℂ ((2 * k + 1 : ℕ) : ℤ)).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) *
            (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) ^ (n - k) *
            (alpha x + (-1 : ℂ) ^ (n - k) * beta x) * (fibonacciPoly ℂ (2 * k)).eval x := by
  intro h
  have hbad := h 1 2 (by norm_num)
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, Chebyshev.T_one] at hbad
  have hsqrt : Complex.sqrt 8 = 1 := by linear_combination hbad / 8
  have h8 : Complex.sqrt 8 ^ 2 = 8 := complex_sqrt_sq 8
  rw [hsqrt] at h8; norm_num at h8

end ChebyshevFibonacci
end Papers.arxiv_2103_08015
