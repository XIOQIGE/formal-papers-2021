module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, Florian Luca, Robert
   Tichy, "On the Shorey-Tijdeman Diophantine equation involving terms of Lucas sequences",
   arXiv:2105.01569, https://arxiv.org/abs/2105.01569, DOI:
   https://doi.org/10.1016/j.indag.2021.08.001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_01569.Classification

/-!
# Numerical Cutoffs and Explicit Solutions for $\{0, \pm 1\}$ Coefficients

This module formalizes Section 3 (`Numerical examples`) of Ddamulira, Luca, and Tichy
(`arXiv:2105.01569v2`) for coefficients $A_1, A_2, A_3, A_4 \in \{0, \pm 1\}$ ($X = 1$, $r \le 14$):

1. Explicit golden-ratio power lower bounds including $\log 50 / \log \varphi < 9$ and
   $\log 500 / \log \varphi < 13$, wiring Theorem 3 (`classification_of_solutions`) at $X = 1$
   directly to the integer index cutoffs $k_4 \le 4$, $k_3 \le 12$, $k_2 \le 21$, $k_1 \le 27$
   and parametric exponent cutoffs $1 \le i \le 8$, $j \le 15$, $k \le 21$
   (`unit_coeff_classification_cutoffs`).
2. Uniqueness of the $r = 3$ sporadic identity $U_1(3) + U_1(3) + U_1(3) = U_2(3)$ among sorted
   $\{0, \pm 1\}$-coefficient equations with $r \ge 3$ and $A_1 = 1$
   (`sporadic_solution_r_ge_three_iff`, `sporadic_solution_r_eq_three`), plus a representative
   $r = 2$ Pell solution $U_3(2) = 2 U_2(2) + U_1(2)$.
3. Uniqueness of $X^2 - X - 1$ and $X^4 - X^3 - X - 1$ among $\{0, \pm 1\}$-coefficient
   three-term and four-term polynomials divisible by $X^2 - r X - 1$ for $r \ge 1$
   (`charPoly_dvd_threeTerm_iff`, `charPoly_dvd_fourTerm_iff`), yielding the two infinite
   Fibonacci parametric families $F_{n + 2} - F_{n + 1} - F_n - F_0 = 0$ and
   $F_{n + 4} - F_{n + 3} - F_{n + 1} - F_n = 0$ for all $n \ge 0$.

## Main declarations

* `Papers.arxiv_2105_01569.log_eight_div_log_goldenRatio_lt_five`,
  `Papers.arxiv_2105_01569.log_four_hundred_div_log_goldenRatio_lt_thirteen`,
  `Papers.arxiv_2105_01569.log_thirtyTwoThousand_div_log_goldenRatio_lt_twentyTwo`,
  `Papers.arxiv_2105_01569.log_sixHundredFortyThousand_div_log_goldenRatio_lt_twentyEight`:
  numerical sporadic index cutoffs at $X = 1$.
* `Papers.arxiv_2105_01569.two_mul_log_eight_div_log_goldenRatio_lt_nine`,
  `Papers.arxiv_2105_01569.log_fiveHundred_div_log_goldenRatio_lt_thirteen`,
  `Papers.arxiv_2105_01569.log_fifty_div_log_goldenRatio_lt_nine`,
  `Papers.arxiv_2105_01569.log_sixteenHundred_div_log_goldenRatio_lt_sixteen`,
  `Papers.arxiv_2105_01569.log_twentyFiveThousand_div_log_goldenRatio_lt_twentyTwo`:
  numerical parametric exponent cutoffs at $X = 1$.
* `Papers.arxiv_2105_01569.unit_coeff_classification_cutoffs`: direct specialization of
  `classification_of_solutions` at $X = 1$ to the explicit integer cutoffs.
* `Papers.arxiv_2105_01569.sporadic_solution_r_ge_three_iff` and
  `Papers.arxiv_2105_01569.sporadic_solution_r_eq_three`: uniqueness and explicit witness for
  $U_1(3) + U_1(3) + U_1(3) = U_2(3)$.
* `Papers.arxiv_2105_01569.charPoly_dvd_threeTerm_iff`,
  `Papers.arxiv_2105_01569.charPoly_dvd_fourTerm_iff`,
  `Papers.arxiv_2105_01569.charPoly_one_dvd_quadratic_trinomial`, and
  `Papers.arxiv_2105_01569.charPoly_one_dvd_quartic_quadrinomial`: uniqueness and divisibility
  witnesses for $X^2 - X - 1$ and $X^4 - X^3 - X - 1$.
* `Papers.arxiv_2105_01569.fibonacci_parametric_family_one` and
  `Papers.arxiv_2105_01569.fibonacci_parametric_family_two`: the two infinite Fibonacci
  parametric families.

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`), Section 3 (lines 396–413):
  * Lines 398–405 ($X = 1$ cutoffs $n_4 \le 4, n_3 \le 12, n_2 \le 21, n_1 \le 27$ and
    $1 \le i \le 8, j \le 15, k \le 21$): `unit_coeff_classification_cutoffs` and the nine
    numerical cutoff lemmas.
  * Lines 406–407 ($U_1 + U_1 + U_1 = U_2$ unique for $r \ge 3$):
    `sporadic_solution_r_ge_three_iff`, `sporadic_solution_r_eq_three`.
  * Lines 407–411 (uniqueness of $X^2 - X - 1$ and $X^4 - X^3 - X - 1$, and both Fibonacci
    identities): `charPoly_dvd_threeTerm_iff`, `charPoly_dvd_fourTerm_iff`,
    `charPoly_one_dvd_quadratic_trinomial`, `charPoly_one_dvd_quartic_quadrinomial`,
    `fibonacci_parametric_family_one`, `fibonacci_parametric_family_two`.

## Formalization notes

None in Section 3; see `README.md` (`## Formalization Notes`) for
Theorem 2 and Theorem 3 statement notes formalized in `ParameterBound.lean` and
`Classification.lean`.
-/

public section

namespace Papers.arxiv_2105_01569

open scoped Polynomial
open LehmerSequence

section NumericalCutoffs

/-- Rational lower bound $\varphi > 1.618$ for the golden ratio. -/
theorem goldenRatio_gt_rat : (1618 / 1000 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have hsqrt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Helper converting $B < \varphi^N$ ($B > 0$) into $\log B / \log \varphi < N$. -/
theorem div_log_goldenRatio_lt_of_lt_pow {B : ℝ} {N : ℕ} (hB : 0 < B)
    (h : B < Real.goldenRatio ^ N) :
    Real.log B / Real.log Real.goldenRatio < (N : ℝ) := by
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog : Real.log B < Real.log (Real.goldenRatio ^ N) := Real.log_lt_log hB h
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ hlogφ).mpr hlog

/-- Linearized golden-ratio power identity $\varphi^n = F_n \varphi + F_{n - 1}$ for $n \ge 1$. -/
theorem goldenRatio_pow_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    Real.goldenRatio ^ n =
      (Nat.fib n : ℝ) * Real.goldenRatio + (Nat.fib (n - 1) : ℝ) := by
  have h := lucasCharRootPos_pow_eq 1 hn
  simpa [lucasCharRootPos_one, lucasSeqInt_one_neg_one] using h

/-- Sporadic cutoff $n_4 \le 4$ at $X = 1$: $\log 8 / \log \varphi < 5$. -/
theorem log_eight_div_log_goldenRatio_lt_five :
    Real.log 8 / Real.log Real.goldenRatio < 5 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h5 := goldenRatio_pow_eq_fib 5 (by omega)
  have hφ := goldenRatio_gt_rat
  norm_num [Nat.fib_add_two] at h5 ⊢
  linarith

/-- Sporadic cutoff $n_3 \le 12$ at $X = 1$: $\log 400 / \log \varphi < 13$. -/
theorem log_four_hundred_div_log_goldenRatio_lt_thirteen :
    Real.log 400 / Real.log Real.goldenRatio < 13 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h13 := goldenRatio_pow_eq_fib 13 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf13 : Nat.fib 13 = 233 := by decide
  have hf12 : Nat.fib 12 = 144 := by decide
  rw [hf13, hf12] at h13
  norm_num at h13 ⊢
  linarith

/-- Sporadic cutoff $n_2 \le 21$ at $X = 1$: $\log 32000 / \log \varphi < 22$. -/
theorem log_thirtyTwoThousand_div_log_goldenRatio_lt_twentyTwo :
    Real.log 32000 / Real.log Real.goldenRatio < 22 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h22 := goldenRatio_pow_eq_fib 22 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf22 : Nat.fib 22 = 17711 := by decide
  have hf21 : Nat.fib 21 = 10946 := by decide
  rw [hf22, hf21] at h22
  norm_num at h22 ⊢
  linarith

/-- Sporadic cutoff $n_1 \le 27$ at $X = 1$: $\log 640000 / \log \varphi < 28$. -/
theorem log_sixHundredFortyThousand_div_log_goldenRatio_lt_twentyEight :
    Real.log 640000 / Real.log Real.goldenRatio < 28 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h28 := goldenRatio_pow_eq_fib 28 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf28 : Nat.fib 28 = 317811 := by decide
  have hf27 : Nat.fib 27 = 196418 := by decide
  rw [hf28, hf27] at h28
  norm_num at h28 ⊢
  linarith

/-- Parametric cutoff $i \le 8$ at $X = 1$: $2 \log 8 / \log \varphi < 9$. -/
theorem two_mul_log_eight_div_log_goldenRatio_lt_nine :
    2 * (Real.log 8 / Real.log Real.goldenRatio) < 9 := by
  have h9 := goldenRatio_pow_eq_fib 9 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf9 : Nat.fib 9 = 34 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  rw [hf9, hf8] at h9
  have h64 : Real.log 64 / Real.log Real.goldenRatio < 9 :=
    div_log_goldenRatio_lt_of_lt_pow (by norm_num) (by norm_num at h9 ⊢; linarith)
  have hlog64 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hlog64, mul_div_assoc] at h64
  exact h64

/-- Parametric cutoff $j \le 15$ at $X = 1$: $\log 1600 / \log \varphi < 16$. -/
theorem log_sixteenHundred_div_log_goldenRatio_lt_sixteen :
    Real.log 1600 / Real.log Real.goldenRatio < 16 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h16 := goldenRatio_pow_eq_fib 16 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf16 : Nat.fib 16 = 987 := by decide
  have hf15 : Nat.fib 15 = 610 := by decide
  rw [hf16, hf15] at h16
  norm_num at h16 ⊢
  linarith

/-- Parametric cutoff $k \le 21$ at $X = 1$: $\log 25000 / \log \varphi < 22$. -/
theorem log_twentyFiveThousand_div_log_goldenRatio_lt_twentyTwo :
    Real.log 25000 / Real.log Real.goldenRatio < 22 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h22 := goldenRatio_pow_eq_fib 22 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf22 : Nat.fib 22 = 17711 := by decide
  have hf21 : Nat.fib 21 = 10946 := by decide
  rw [hf22, hf21] at h22
  norm_num at h22 ⊢
  linarith

/-- Parametric cutoff $i \le 8$ (second family) at $X = 1$: $\log 50 / \log \varphi < 9$. -/
theorem log_fifty_div_log_goldenRatio_lt_nine :
    Real.log 50 / Real.log Real.goldenRatio < 9 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h9 := goldenRatio_pow_eq_fib 9 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf9 : Nat.fib 9 = 34 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  rw [hf9, hf8] at h9
  norm_num at h9 ⊢
  linarith

/-- Parametric cutoff $j \le 12$ (first family) at $X = 1$: $\log 500 / \log \varphi < 13$. -/
theorem log_fiveHundred_div_log_goldenRatio_lt_thirteen :
    Real.log 500 / Real.log Real.goldenRatio < 13 := by
  refine div_log_goldenRatio_lt_of_lt_pow (by norm_num) ?_
  have h13 := goldenRatio_pow_eq_fib 13 (by omega)
  have hφ := goldenRatio_gt_rat
  have hf13 : Nat.fib 13 = 233 := by decide
  have hf12 : Nat.fib 12 = 144 := by decide
  rw [hf13, hf12] at h13
  norm_num at h13 ⊢
  linarith

private lemma nat_le_of_real_le_lt {m K : ℕ} {R : ℝ} (hm : (m : ℝ) ≤ R) (hR : R < (K : ℝ)) :
    m ≤ K - 1 := by
  have hlt : m < K := Nat.cast_lt.mp (hm.trans_lt hR)
  omega

/-- Direct specialization of Theorem 3 (`classification_of_solutions`) to unit coefficient height
$X = \mathrm{coeffMax}(A, B, C, D) = 1$, converting all nine logarithmic bounds into the explicit
integer cutoffs $k_4 \le 4$, $k_3 \le 12$, $k_2 \le 21$, $k_1 \le 27$ (sporadic),
$1 \le i \le 8, j \le 12$ (first parametric family), and $1 \le i \le 8, j \le 15, k \le 21$
(second parametric family). -/
theorem unit_coeff_classification_cutoffs {r A B C D : ℤ} {n m n₁ m₁ : ℕ} (hr : 1 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0) (hCD : C = 0 → D = 0) (hX : coeffMax A B C D = 1)
    (heq : LucasPillaiEquation r A B C D n m n₁ m₁) :
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      k₄ ≤ k₃ ∧ k₃ ≤ k₂ ∧ k₂ < k₁ ∧
      k₁ = max n (if C = 0 then 0 else n₁) ∧
      n ≤ k₁ ∧ m ≤ k₁ ∧
      (if C = 0 then 0 else n₁) ≤ k₁ ∧
      (if D = 0 then 0 else m₁) ≤ k₁ ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 ∧
      A₁ * lucasSeqInt r (-1) k₁ + A₂ * lucasSeqInt r (-1) k₂ +
        A₃ * lucasSeqInt r (-1) k₃ + A₄ * lucasSeqInt r (-1) k₄ = 0 ∧
      k₄ ≤ 4 ∧ k₃ ≤ 12 ∧ k₂ ≤ 21 ∧ k₁ ≤ 27 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
            A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
      1 ≤ i ∧ i < j ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 ∧
      (∃ k₃ : ℕ,
        CoversActiveIndices C D n m n₁ m₁ (k₃ + j) (k₃ + i) k₃ 0 ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ s : ℕ → ℤ, s 0 = 0 →
            ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
              A₁ * s (k₃ + j) + A₂ * s (k₃ + i) + A₃ * s k₃ + A₄ * s 0) ∧
      i ≤ 8 ∧ j ≤ 12 ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i + (A₃ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j k : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
      1 ≤ i ∧ i < j ∧ j < k ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 ∧
      (∃ k₄ : ℕ,
        CoversActiveIndices C D n m n₁ m₁ (k₄ + k) (k₄ + j) (k₄ + i) k₄ ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ s : ℕ → ℤ, s 0 = 0 →
            ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
              A₁ * s (k₄ + k) + A₂ * s (k₄ + j) + A₃ * s (k₄ + i) + A₄ * s k₄) ∧
      i ≤ 8 ∧ j ≤ 15 ∧ k ≤ 21 ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ k + (A₂ : ℝ) * lucasCharRootPos r ^ j +
        (A₃ : ℝ) * lucasCharRootPos r ^ i + (A₄ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
          A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0) := by
  have hcls := classification_of_solutions hr hA hB hCD heq
  dsimp only at hcls
  rw [hX] at hcls
  rcases hcls with
      ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hA1, hA2, hk43, hk32, hk21, hk1_eq, hn_le, hm_le,
        hn1_le, hm1_le, hmax, heq4, hk4_b, hk3_b, hk2_b, hk1_b, hcouple⟩ |
      ⟨A₁, A₂, A₃, A₄, i, j, hA1, hA2, hA3, hi1, hij, hmax, hcov, hi_b, hj_b, hroot, hfam⟩ |
      ⟨A₁, A₂, A₃, A₄, i, j, k, hA1, hA2, hA3, hA4, hi1, hij, hjk, hmax, hcov, hi_b, hj_b,
        hk_b, hroot, hfam⟩
  · left
    have hmax' : coeffMax A₁ A₂ A₃ A₄ ≤ 2 := by simpa using hmax
    refine ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hA1, hA2, hk43, hk32, hk21, hk1_eq, hn_le, hm_le,
      hn1_le, hm1_le, hmax', heq4, ?_, ?_, ?_, ?_, hcouple⟩
    · exact nat_le_of_real_le_lt (K := 5)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hk4_b)
        (by simpa using log_eight_div_log_goldenRatio_lt_five)
    · exact nat_le_of_real_le_lt (K := 13)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hk3_b)
        (by simpa using log_four_hundred_div_log_goldenRatio_lt_thirteen)
    · exact nat_le_of_real_le_lt (K := 22)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hk2_b)
        (by simpa using log_thirtyTwoThousand_div_log_goldenRatio_lt_twentyTwo)
    · exact nat_le_of_real_le_lt (K := 28)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hk1_b)
        (by simpa using log_sixHundredFortyThousand_div_log_goldenRatio_lt_twentyEight)
  · right; left
    have hmax' : coeffMax A₁ A₂ A₃ A₄ ≤ 2 := by simpa using hmax
    refine ⟨A₁, A₂, A₃, A₄, i, j, hA1, hA2, hA3, hi1, hij, hmax', hcov, ?_, ?_, hroot, hfam⟩
    · exact nat_le_of_real_le_lt (K := 9)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hi_b)
        (by simpa using two_mul_log_eight_div_log_goldenRatio_lt_nine)
    · exact nat_le_of_real_le_lt (K := 13)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hj_b)
        (by simpa using log_fiveHundred_div_log_goldenRatio_lt_thirteen)
  · right; right
    have hmax' : coeffMax A₁ A₂ A₃ A₄ ≤ 2 := by simpa using hmax
    refine ⟨A₁, A₂, A₃, A₄, i, j, k, hA1, hA2, hA3, hA4, hi1, hij, hjk, hmax', hcov,
      ?_, ?_, ?_, hroot, hfam⟩
    · exact nat_le_of_real_le_lt (K := 9)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hi_b)
        (by simpa using log_fifty_div_log_goldenRatio_lt_nine)
    · exact nat_le_of_real_le_lt (K := 16)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hj_b)
        (by simpa using log_sixteenHundred_div_log_goldenRatio_lt_sixteen)
    · exact nat_le_of_real_le_lt (K := 22)
        (by simpa only [Int.cast_one, one_pow, mul_one] using hk_b)
        (by simpa using log_twentyFiveThousand_div_log_goldenRatio_lt_twentyTwo)

end NumericalCutoffs

section ExplicitSolutions

/-- Uniqueness of the $r = 3$ sporadic solution $U_1(3) + U_1(3) + U_1(3) = U_2(3)$ among sorted
four-term equations $U_{n_1}(r) + A_2 U_{n_2}(r) + A_3 U_{n_3}(r) + A_4 U_{n_4}(r) = 0$ with
$r \ge 3$, $A_2, A_3, A_4 \in \{0, \pm 1\}$, and $n_1 > n_2 \ge n_3 \ge n_4 \ge 0$. -/
theorem sporadic_solution_r_ge_three_iff {r A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ}
    (hr : 3 ≤ r) (hA₂ : |A₂| ≤ 1) (hA₃ : |A₃| ≤ 1) (hA₄ : |A₄| ≤ 1)
    (hn₄₃ : n₄ ≤ n₃) (hn₃₂ : n₃ ≤ n₂) (hn₂₁ : n₂ < n₁) :
    lucasSeqInt r (-1) n₁ + A₂ * lucasSeqInt r (-1) n₂ +
        A₃ * lucasSeqInt r (-1) n₃ + A₄ * lucasSeqInt r (-1) n₄ = 0 ↔
      r = 3 ∧ A₂ = -1 ∧ A₃ = -1 ∧ A₄ = -1 ∧ n₁ = 2 ∧ n₂ = 1 ∧ n₃ = 1 ∧ n₄ = 1 := by
  constructor
  · intro heq
    have hr1 : 1 ≤ r := by omega
    have hmono : Monotone (lucasSeqInt r (-1)) := lucasSeqInt_neg_one_mono hr1
    rcases n₂ with _ | _ | k
    · have hn3 : n₃ = 0 := by omega
      have hn4 : n₄ = 0 := by omega
      rw [hn3, hn4, lucasSeqInt_zero] at heq
      have hpos := lucasSeqInt_neg_one_pos hr1 hn₂₁
      linarith
    · have hU3_nn : 0 ≤ lucasSeqInt r (-1) n₃ := lucasSeqInt_neg_one_nonneg hr1 n₃
      have hU3_le : lucasSeqInt r (-1) n₃ ≤ 1 := by
        simpa [lucasSeqInt_one] using hmono hn₃₂
      have hU4_nn : 0 ≤ lucasSeqInt r (-1) n₄ := lucasSeqInt_neg_one_nonneg hr1 n₄
      have hU4_le : lucasSeqInt r (-1) n₄ ≤ 1 := by
        simpa [lucasSeqInt_one] using hmono (hn₄₃.trans hn₃₂)
      rw [lucasSeqInt_one] at heq
      have hb2 : -1 ≤ A₂ := (abs_le.mp hA₂).1
      have hb3 : -1 ≤ A₃ * lucasSeqInt r (-1) n₃ := by
        nlinarith [abs_le.mp hA₃, hU3_nn, hU3_le]
      have hb4 : -1 ≤ A₄ * lucasSeqInt r (-1) n₄ := by
        nlinarith [abs_le.mp hA₄, hU4_nn, hU4_le]
      have hn1_eq : n₁ = 2 := by
        by_contra! hne
        have h3 : lucasSeqInt r (-1) 3 ≤ lucasSeqInt r (-1) n₁ := hmono (by omega)
        rw [lucasSeqInt_three] at h3
        nlinarith
      subst hn1_eq
      rw [lucasSeqInt_two] at heq
      have hr_eq : r = 3 := by linarith
      have hA2_eq : A₂ = -1 := by linarith
      have hA3U : A₃ * lucasSeqInt r (-1) n₃ = -1 := by linarith
      have hA4U : A₄ * lucasSeqInt r (-1) n₄ = -1 := by linarith
      have hn3_eq : n₃ = 1 := by
        rcases Nat.eq_zero_or_pos n₃ with rfl | hn3_pos
        · simp at hA3U
        · omega
      have hn4_eq : n₄ = 1 := by
        rcases Nat.eq_zero_or_pos n₄ with rfl | hn4_pos
        · simp at hA4U
        · omega
      subst hn3_eq; subst hn4_eq
      rw [lucasSeqInt_one, mul_one] at hA3U hA4U
      exact ⟨hr_eq, hA2_eq, hA3U, hA4U, rfl, rfl, rfl, rfl⟩
    · have hUn1 : lucasSeqInt r (-1) (k + 3) ≤ lucasSeqInt r (-1) n₁ := hmono (by omega)
      rw [show k + 3 = (k + 1) + 2 from rfl, lucasSeqInt_neg_one_add_two] at hUn1
      have hUk1 : 1 ≤ lucasSeqInt r (-1) (k + 1) := lucasSeqInt_neg_one_pos hr1 (by omega)
      have hUk2_nn : 0 ≤ lucasSeqInt r (-1) (k + 2) := lucasSeqInt_neg_one_nonneg hr1 (k + 2)
      have hUn1_lb : 3 * lucasSeqInt r (-1) (k + 2) + 1 ≤ lucasSeqInt r (-1) n₁ := by nlinarith
      have hU3_nn : 0 ≤ lucasSeqInt r (-1) n₃ := lucasSeqInt_neg_one_nonneg hr1 n₃
      have hU3_le : lucasSeqInt r (-1) n₃ ≤ lucasSeqInt r (-1) (k + 2) := hmono hn₃₂
      have hU4_nn : 0 ≤ lucasSeqInt r (-1) n₄ := lucasSeqInt_neg_one_nonneg hr1 n₄
      have hU4_le : lucasSeqInt r (-1) n₄ ≤ lucasSeqInt r (-1) (k + 2) :=
        hmono (hn₄₃.trans hn₃₂)
      have hb2 : -lucasSeqInt r (-1) (k + 2) ≤ A₂ * lucasSeqInt r (-1) (k + 2) := by
        nlinarith [abs_le.mp hA₂, hUk2_nn]
      have hb3 : -lucasSeqInt r (-1) (k + 2) ≤ A₃ * lucasSeqInt r (-1) n₃ := by
        nlinarith [abs_le.mp hA₃, hU3_nn, hU3_le]
      have hb4 : -lucasSeqInt r (-1) (k + 2) ≤ A₄ * lucasSeqInt r (-1) n₄ := by
        nlinarith [abs_le.mp hA₄, hU4_nn, hU4_le]
      linarith
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [lucasSeqInt_two, lucasSeqInt_one]
    ring

/-- The unique $r = 3$ sporadic solution $U_1(3) + U_1(3) + U_1(3) = U_2(3)$ (with $U_2(3) = 3$)
and its Shorey–Tijdeman form $U_2(3) - 2 U_1(3) = U_1(3) + U_0(3)$. -/
theorem sporadic_solution_r_eq_three :
    lucasSeqInt 3 (-1) 1 + lucasSeqInt 3 (-1) 1 + lucasSeqInt 3 (-1) 1 = lucasSeqInt 3 (-1) 2 ∧
      LucasPillaiEquation 3 1 (-2) 1 1 2 1 1 0 := by
  refine ⟨by simp, ⟨by omega, by omega, ?_, ?_⟩⟩
  · simp
  · simp

/-- Representative Pell ($r = 2$) sporadic solution $U_3(2) - 2 U_2(2) = U_1(2) + 0 \cdot U_0(2)$
($5 - 4 = 1$). -/
theorem sporadic_pell_example_r_eq_two :
    lucasSeqInt 2 (-1) 3 = 2 * lucasSeqInt 2 (-1) 2 + lucasSeqInt 2 (-1) 1 ∧
      LucasPillaiEquation 2 1 (-2) 1 0 3 2 1 0 := by
  refine ⟨?_, ⟨by omega, by omega, ?_, ?_⟩⟩
  · simp
  · simp
  · simp

/-- Polynomial divisibility $(X^2 - X - 1) \mid (X^2 - X - 1)$ in $\mathbb{Z}[X]$ at $r = 1$. -/
theorem charPoly_one_dvd_quadratic_trinomial :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) ∣
      (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) :=
  dvd_rfl

/-- Polynomial divisibility $(X^2 - X - 1) \mid (X^4 - X^3 - X - 1)$ in $\mathbb{Z}[X]$ at $r = 1$,
witnessed by $X^4 - X^3 - X - 1 = (X^2 - X - 1)(X^2 + 1)$. -/
theorem charPoly_one_dvd_quartic_quadrinomial :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) ∣
      (Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X - 1 : ℤ[X]) :=
  ⟨Polynomial.X ^ 2 + 1, by ring⟩

private lemma int_linear_lucasCharRootPos_eq_zero {r a b : ℤ} (hr : 1 ≤ r)
    (h : (a : ℝ) * lucasCharRootPos r + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    have hb : (b : ℝ) = 0 := by simpa [ha] using h
    exact_mod_cast hb
  · exfalso
    have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hq : lucasCharRootPos r = (((-(b : ℚ) / (a : ℚ) : ℚ)) : ℝ) := by
      push_cast
      field_simp [ha_r]
      linarith
    exact (irrational_lucasCharRootPos hr) ⟨-(b : ℚ) / (a : ℚ), hq.symm⟩

/-- Uniqueness of $X^2 - X - 1$ among $\{0, \pm 1\}$-coefficient three-term polynomials
$X^j + \varepsilon_1 X^i + \varepsilon_2$ ($1 \le i < j$) divisible by $X^2 - r X - 1$ for
$r \ge 1$. -/
theorem charPoly_dvd_threeTerm_iff {r ε₁ ε₂ : ℤ} {i j : ℕ}
    (hr : 1 ≤ r) (hε₁ : |ε₁| ≤ 1) (hε₂ : |ε₂| ≤ 1) (hi : 1 ≤ i) (hij : i < j) :
    (Polynomial.X ^ 2 - Polynomial.C r * Polynomial.X - 1 : ℤ[X]) ∣
        (Polynomial.X ^ j + Polynomial.C ε₁ * Polynomial.X ^ i + Polynomial.C ε₂ : ℤ[X]) ↔
      r = 1 ∧ j = 2 ∧ i = 1 ∧ ε₁ = -1 ∧ ε₂ = -1 := by
  constructor
  · intro hdvd
    rw [lucasCharPoly_dvd_iff_aeval_lucasCharRootPos_eq_zero hr] at hdvd
    simp only [map_add, map_mul, map_pow, map_intCast, Polynomial.aeval_X,
      eq_intCast] at hdvd
    obtain ⟨hε1_lb, hε1_ub⟩ := abs_le.mp hε₁
    obtain ⟨hε2_lb, hε2_ub⟩ := abs_le.mp hε₂
    set α := lucasCharRootPos r
    have hα0 : 0 < α := lucasCharRootPos_pos r
    have hα1 : 1 < α := one_lt_lucasCharRootPos hr
    have hε1_r : (-1 : ℝ) ≤ (ε₁ : ℝ) := by exact_mod_cast hε1_lb
    have hε2_r : (-1 : ℝ) ≤ (ε₂ : ℝ) := by exact_mod_cast hε2_lb
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rcases (by omega : j = 2 ∨ 3 ≤ j) with rfl | hj3
      · have hi_eq : i = 1 := by omega
        subst hi_eq
        rw [pow_one] at hdvd
        have hsq : α ^ 2 = α + 1 := by simp [α]
        have hlin : ((1 + ε₁ : ℤ) : ℝ) * α + ((1 + ε₂ : ℤ) : ℝ) = 0 := by
          push_cast
          linear_combination hdvd - hsq
        obtain ⟨h1, h2⟩ := int_linear_lucasCharRootPos_eq_zero hr hlin
        exact ⟨rfl, rfl, rfl, by omega, by omega⟩
      · have hsq : α ^ 2 = α + 1 := by simp [α]
        have hpow : α ^ j = α ^ (j - 1) + α ^ (j - 2) := by
          have hj2 : j = (j - 2) + 2 := by omega
          have hj1 : j - 1 = (j - 2) + 1 := by omega
          conv_lhs => rw [hj2]
          rw [pow_add, hsq, mul_add, mul_one, ← pow_succ, ← hj1]
        have hij1 : α ^ i ≤ α ^ (j - 1) := pow_le_pow_right₀ hα1.le (by omega)
        have h1_lt : (1 : ℝ) < α ^ (j - 2) := one_lt_pow₀ hα1 (by omega)
        have hterm1 : -(α ^ i) ≤ (ε₁ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
        linarith
    · have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hα2 : (2 : ℝ) < α := hr_r.trans_lt (lt_lucasCharRootPos r)
      have hpow_j : α ^ j = α * α ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h1 : α ^ (j - 1) + α ^ (j - 1) < α ^ j := by
        rw [hpow_j]
        nlinarith [pow_pos hα0 (j - 1)]
      have hij1 : α ^ i ≤ α ^ (j - 1) := pow_le_pow_right₀ hα1.le (by omega)
      have h1_lt : (1 : ℝ) < α ^ (j - 1) := one_lt_pow₀ hα1 (by omega)
      have hterm1 : -(α ^ i) ≤ (ε₁ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
      linarith
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X - 1 : ℤ[X]) =
        Polynomial.X ^ 2 - Polynomial.X - 1 := by simp
    have h2 : (Polynomial.X ^ 2 + Polynomial.C (-1 : ℤ) * Polynomial.X ^ 1 +
        Polynomial.C (-1 : ℤ) : ℤ[X]) = Polynomial.X ^ 2 - Polynomial.X - 1 := by
      simp only [map_neg, map_one, neg_mul, one_mul, pow_one]
      ring
    rw [h1, h2]

/-- Uniqueness of $X^4 - X^3 - X - 1$ among $\{0, \pm 1\}$-coefficient four-term polynomials
$X^k + \varepsilon_1 X^j + \varepsilon_2 X^i + \varepsilon_3$ ($1 \le i < j < k$,
$\varepsilon_3 \in \{\pm 1\}$) divisible by $X^2 - r X - 1$ for $r \ge 1$. -/
theorem charPoly_dvd_fourTerm_iff {r ε₁ ε₂ ε₃ : ℤ} {i j k : ℕ}
    (hr : 1 ≤ r) (hε₁ : |ε₁| ≤ 1) (hε₂ : |ε₂| ≤ 1) (hε₃ : |ε₃| = 1)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) :
    (Polynomial.X ^ 2 - Polynomial.C r * Polynomial.X - 1 : ℤ[X]) ∣
        (Polynomial.X ^ k + Polynomial.C ε₁ * Polynomial.X ^ j +
          Polynomial.C ε₂ * Polynomial.X ^ i + Polynomial.C ε₃ : ℤ[X]) ↔
      r = 1 ∧ k = 4 ∧ j = 3 ∧ i = 1 ∧ ε₁ = -1 ∧ ε₂ = -1 ∧ ε₃ = -1 := by
  constructor
  · intro hdvd
    rw [lucasCharPoly_dvd_iff_aeval_lucasCharRootPos_eq_zero hr] at hdvd
    simp only [map_add, map_mul, map_pow, map_intCast, Polynomial.aeval_X,
      eq_intCast] at hdvd
    obtain ⟨hε1_lb, hε1_ub⟩ := abs_le.mp hε₁
    obtain ⟨hε2_lb, hε2_ub⟩ := abs_le.mp hε₂
    obtain ⟨hε3_lb, hε3_ub⟩ := abs_le.mp hε₃.le
    have hε3_ne : ε₃ ≠ 0 := by rintro rfl; simp at hε₃
    set α := lucasCharRootPos r
    have hα0 : 0 < α := lucasCharRootPos_pos r
    have hα1 : 1 < α := one_lt_lucasCharRootPos hr
    have hε1_r : (-1 : ℝ) ≤ (ε₁ : ℝ) := by exact_mod_cast hε1_lb
    have hε2_r : (-1 : ℝ) ≤ (ε₂ : ℝ) := by exact_mod_cast hε2_lb
    have hε3_r : (-1 : ℝ) ≤ (ε₃ : ℝ) := by exact_mod_cast hε3_lb
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hsq : α ^ 2 = α + 1 := by simp [α]
      have hcub : α ^ 3 = 2 * α + 1 := by linear_combination (α + 1) * hsq
      have hquart : α ^ 4 = 3 * α + 2 := by linear_combination α * hcub + 2 * hsq
      rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
      · have hi_eq : i = 1 := by omega
        have hj_eq : j = 2 := by omega
        subst hi_eq; subst hj_eq
        rw [pow_one] at hdvd
        have hlin : ((2 + ε₁ + ε₂ : ℤ) : ℝ) * α + ((1 + ε₁ + ε₃ : ℤ) : ℝ) = 0 := by
          push_cast
          linear_combination hdvd - hcub - (ε₁ : ℝ) * hsq
        obtain ⟨hc1, hc2⟩ := int_linear_lucasCharRootPos_eq_zero hr hlin
        omega
      · rcases (by omega : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [pow_one] at hdvd
          have hlin : ((3 + ε₁ + ε₂ : ℤ) : ℝ) * α + ((2 + ε₁ + ε₃ : ℤ) : ℝ) = 0 := by
            push_cast
            linear_combination hdvd - hquart - (ε₁ : ℝ) * hsq
          obtain ⟨hc1, hc2⟩ := int_linear_lucasCharRootPos_eq_zero hr hlin
          omega
        · rw [pow_one] at hdvd
          have hlin : ((3 + 2 * ε₁ + ε₂ : ℤ) : ℝ) * α + ((2 + ε₁ + ε₃ : ℤ) : ℝ) = 0 := by
            push_cast
            linear_combination hdvd - hquart - (ε₁ : ℝ) * hcub
          obtain ⟨hc1, hc2⟩ := int_linear_lucasCharRootPos_eq_zero hr hlin
          exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
        · have hlin : ((3 + 2 * ε₁ + ε₂ : ℤ) : ℝ) * α +
              ((2 + ε₁ + ε₂ + ε₃ : ℤ) : ℝ) = 0 := by
            push_cast
            linear_combination hdvd - hquart - (ε₁ : ℝ) * hcub - (ε₂ : ℝ) * hsq
          obtain ⟨hc1, hc2⟩ := int_linear_lucasCharRootPos_eq_zero hr hlin
          omega
      · have hfib_pow : ∀ m : ℕ, 2 ≤ m → α ^ m = α ^ (m - 1) + α ^ (m - 2) := fun m hm ↦ by
          have hm2 : m = (m - 2) + 2 := by omega
          have hm1 : m - 1 = (m - 2) + 1 := by omega
          conv_lhs => rw [hm2]
          rw [pow_add, hsq, mul_add, mul_one, ← pow_succ, ← hm1]
        have hk_rec : α ^ k = α ^ (k - 1) + α ^ (k - 2) := hfib_pow k (by omega)
        have hk1_rec : α ^ (k - 1) = α ^ (k - 2) + α ^ (k - 3) := hfib_pow (k - 1) (by omega)
        have hk2_rec : α ^ (k - 2) = α ^ (k - 3) + α ^ (k - 4) := hfib_pow (k - 2) (by omega)
        have hε1_eq : ε₁ = -1 := by
          by_contra! hne
          have hε1_nn : (0 : ℝ) ≤ (ε₁ : ℝ) := by exact_mod_cast (by omega : 0 ≤ ε₁)
          have hterm1 : 0 ≤ (ε₁ : ℝ) * α ^ j := mul_nonneg hε1_nn (pow_nonneg hα0.le j)
          have hi_le : α ^ i ≤ α ^ (k - 2) := pow_le_pow_right₀ hα1.le (by omega)
          have hterm2 : -(α ^ i) ≤ (ε₂ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
          have h1_lt : (1 : ℝ) < α ^ (k - 1) := one_lt_pow₀ hα1 (by omega)
          linarith
        subst hε1_eq
        have hj_eq : j = k - 1 := by
          by_contra! hne
          have hj_le : α ^ j ≤ α ^ (k - 2) := pow_le_pow_right₀ hα1.le (by omega)
          have hi_le : α ^ i ≤ α ^ (k - 3) := pow_le_pow_right₀ hα1.le (by omega)
          have hterm2 : -(α ^ i) ≤ (ε₂ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
          have h1_lt : (1 : ℝ) < α ^ (k - 2) := one_lt_pow₀ hα1 (by omega)
          norm_num only [Int.cast_neg, Int.cast_one] at hdvd
          linarith
        subst hj_eq
        norm_num only [Int.cast_neg, Int.cast_one] at hdvd
        rcases (by omega : i = k - 2 ∨ i ≤ k - 3) with hi_eq | hi_le
        · subst hi_eq
          by_cases hε2_eq : ε₂ = -1
          · subst hε2_eq
            norm_num only [Int.cast_neg, Int.cast_one] at hdvd
            have hε3_zero : (ε₃ : ℝ) = 0 := by linarith
            have hε3_z : ε₃ = 0 := by exact_mod_cast hε3_zero
            omega
          · have hε2_nn : (0 : ℝ) ≤ (ε₂ : ℝ) := by exact_mod_cast (by omega : 0 ≤ ε₂)
            have hterm2 : 0 ≤ (ε₂ : ℝ) * α ^ (k - 2) := mul_nonneg hε2_nn (pow_nonneg hα0.le _)
            have h1_lt : (1 : ℝ) < α ^ (k - 2) := one_lt_pow₀ hα1 (by omega)
            linarith
        · have hi_pow : α ^ i ≤ α ^ (k - 3) := pow_le_pow_right₀ hα1.le hi_le
          have hterm2 : -(α ^ i) ≤ (ε₂ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
          have h1_lt : (1 : ℝ) < α ^ (k - 4) := one_lt_pow₀ hα1 (by omega)
          linarith
    · have hsq : α ^ 2 = (r : ℝ) * α + 1 := lucasCharRootPos_sq r
      have hcub : α ^ 3 = ((r : ℝ) ^ 2 + 1) * α + (r : ℝ) := by
        linear_combination (α + (r : ℝ)) * hsq
      have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hr2_ge : (2 : ℝ) ≤ (r : ℝ) ^ 2 - (r : ℝ) := by nlinarith
      have hdiff3 : α ^ 2 + α + 1 < α ^ 3 := by nlinarith
      have hkm : α ^ (k - 1) + α ^ (k - 2) + α ^ (k - 3) < α ^ k := by
        have hk3 : α ^ k = α ^ (k - 3) * α ^ 3 := by rw [← pow_add]; congr 1; omega
        have hk2 : α ^ (k - 1) = α ^ (k - 3) * α ^ 2 := by rw [← pow_add]; congr 1; omega
        have hk1 : α ^ (k - 2) = α ^ (k - 3) * α := by rw [← pow_succ]; congr 1; omega
        rw [hk3, hk2, hk1]
        nlinarith [pow_pos hα0 (k - 3)]
      have hj_le : α ^ j ≤ α ^ (k - 1) := pow_le_pow_right₀ hα1.le (by omega)
      have hi_le : α ^ i ≤ α ^ (k - 2) := pow_le_pow_right₀ hα1.le (by omega)
      have h1_le : (1 : ℝ) ≤ α ^ (k - 3) := one_le_pow₀ hα1.le
      have hterm1 : -(α ^ j) ≤ (ε₁ : ℝ) * α ^ j := by nlinarith [pow_nonneg hα0.le j]
      have hterm2 : -(α ^ i) ≤ (ε₂ : ℝ) * α ^ i := by nlinarith [pow_nonneg hα0.le i]
      linarith
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X - 1 : ℤ[X]) =
        Polynomial.X ^ 2 - Polynomial.X - 1 := by simp
    have h2 : (Polynomial.X ^ 4 + Polynomial.C (-1 : ℤ) * Polynomial.X ^ 3 +
        Polynomial.C (-1 : ℤ) * Polynomial.X ^ 1 + Polynomial.C (-1 : ℤ) : ℤ[X]) =
        Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X - 1 := by
      simp only [map_neg, map_one, neg_mul, one_mul, pow_one]
      ring
    rw [h1, h2]
    exact charPoly_one_dvd_quartic_quadrinomial

/-- First infinite Fibonacci parametric family $F_{n + 2} - F_{n + 1} - F_n - F_0 = 0$ for all
$n \ge 0$, proved both via polynomial divisibility on `lucasSeqInt 1 (-1)` and on `Nat.fib`. -/
theorem fibonacci_parametric_family_one :
    (∀ n : ℕ,
      lucasSeqInt 1 (-1) (n + 2) - lucasSeqInt 1 (-1) (n + 1) -
        lucasSeqInt 1 (-1) n - lucasSeqInt 1 (-1) 0 = 0) ∧
    (∀ n : ℕ,
      (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) -
        (Nat.fib n : ℤ) - (Nat.fib 0 : ℤ) = 0) := by
  have hroot : ((1 : ℤ) : ℝ) * lucasCharRootPos 1 ^ 2 + ((-1 : ℤ) : ℝ) * lucasCharRootPos 1 ^ 1 +
      ((-1 : ℤ) : ℝ) = 0 := by
    push_cast
    rw [lucasCharRootPos_one, pow_one, Real.goldenRatio_sq]
    ring
  obtain ⟨_, hfam⟩ := threeTerm_parametric_solution (A₁ := 1) (A₂ := -1) (A₃ := -1) (-1)
    (i := 1) (j := 2) (by omega : (1 : ℤ) ≤ 1) hroot
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have h := hfam n
    linear_combination h
  · have h := hfam n
    simp only [lucasSeqInt_one_neg_one] at h
    linear_combination h

/-- Second infinite Fibonacci parametric family $F_{n + 4} - F_{n + 3} - F_{n + 1} - F_n = 0$ for
all $n \ge 0$, proved both via polynomial divisibility on `lucasSeqInt 1 (-1)` and on `Nat.fib`. -/
theorem fibonacci_parametric_family_two :
    (∀ n : ℕ,
      lucasSeqInt 1 (-1) (n + 4) - lucasSeqInt 1 (-1) (n + 3) -
        lucasSeqInt 1 (-1) (n + 1) - lucasSeqInt 1 (-1) n = 0) ∧
    (∀ n : ℕ,
      (Nat.fib (n + 4) : ℤ) - (Nat.fib (n + 3) : ℤ) -
        (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) = 0) := by
  have hroot : ((1 : ℤ) : ℝ) * lucasCharRootPos 1 ^ 4 + ((-1 : ℤ) : ℝ) * lucasCharRootPos 1 ^ 3 +
      ((-1 : ℤ) : ℝ) * lucasCharRootPos 1 ^ 1 + ((-1 : ℤ) : ℝ) = 0 := by
    have hdvd := charPoly_one_dvd_quartic_quadrinomial
    have hpoly : (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X - 1 : ℤ[X]) ∣
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X - 1 : ℤ[X]) := by
      simpa using hdvd
    have haeval := (lucasCharPoly_dvd_iff_aeval_lucasCharRootPos_eq_zero
      (by omega : (1 : ℤ) ≤ 1) _).mp hpoly
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at haeval
    push_cast
    linear_combination haeval
  obtain ⟨_, hfam⟩ := fourTerm_parametric_solution (A₁ := 1) (A₂ := -1) (A₃ := -1) (A₄ := -1)
    (i := 1) (j := 3) (k := 4) (by omega : (1 : ℤ) ≤ 1) hroot
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have h := hfam n
    linear_combination h
  · have h := hfam n
    simp only [lucasSeqInt_one_neg_one] at h
    linear_combination h

end ExplicitSolutions

end Papers.arxiv_2105_01569
