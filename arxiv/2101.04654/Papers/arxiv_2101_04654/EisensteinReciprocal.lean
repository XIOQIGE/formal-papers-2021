module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.ImprovementA
public import Papers.arxiv_2101_04654.ImprovementB
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reciprocals of the Weight-4 Eisenstein Series

Formalization of the Section 3.2 definitions, growth-series bounds, and recursive coefficient
inequalities of Heim and Neuhauser (`arXiv:2101.04654`) for the reciprocal of the weight-$4$
Eisenstein series $E_4(q) = 1 + 240 \sum_{n=1}^{\infty} \sigma_3(n) q^n$. (Theorem
`abschaetzung`, Eq (`eq:beta`), Table 1, Remark $\varepsilon_2 = 1 / 982$, Table 2, and the
analytic reciprocal identity on $\mathbb{H}$ appear in
`Papers.arxiv_2101_04654.EisensteinReciprocalAsymptotics`.)

## Main declarations

* `sigma3Seq`, `bernoulli_four_eq`, `eisenstein4Factor`, `eight_div_abs_bernoulli_four`: the
  cubic divisor-sum sequence $\sigma_3$ and the weight-$4$ Bernoulli normalization $-8 / B_4 = 240$.
* `eisenstein4RecipCoeff`, `eisenstein4RecipCoeff_one_dvd`, `eisenstein4RecipCoeff_eq_eval_qPoly`,
  `eisenstein4RecipCoeff_generating_series`, `eisenstein4RecipCoeff_mul_qExpansion_E4`: integer
  coefficients $\beta_n$ of $1 / E_4(q)$, their divisibility by $\beta_1 = -240$, their
  identification with $Q_n^{\sigma_3}(-240)$, and the formal power series identity
  $(\sum_{n=0}^\infty \beta_n q^n) E_4(q) = 1$.
* `sigma3_le_three_halves_cube`, `three_halves_cube_le_nine_choose`, `gOneRadius_sigma3_ge_one`,
  `gTwoRadius_sigma3_ge_one`, `gOneSeries_sigma3_le`, `gOneSeries_sigma3_at_87_20000`,
  `norm_nine_sigma3_sub_le`, `gTwoSeries_sigma3_le`, `gTwoSeries_sigma3_at_87_20000`,
  `gTwoSeries_sigma3_at_3_50`: divisor-sum and growth-series majorants for $\sigma_3$.
* `eisenstein4RecipCoeff_old_bounds`, `eisenstein4RecipCoeff_sub_mul_lt`,
  `eisenstein4RecipCoeff_bounds_A`, `eisenstein4RecipCoeff_sub_shift_lt`,
  `eisenstein4RecipCoeff_bounds_B`, `eisenstein4RecipCoeff_sign`,
  `eisenstein4RecipCoeff_sign_int`: recursive growth inequalities and strict sign alternation for
  $\beta_n$.
* `eisenstein4_L619_counterexample`, `eisenstein4_L665_literal_counterexample`,
  `eisenstein4_L667_literal_counterexample`, `eisenstein4_L667_repaired_at_one_counterexample`,
  `eisenstein4_L668_at_one_counterexample`: concrete counterexamples documenting compiled source
  discrepancies and boundary indices.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`), Section 3.2:
  * Weight-4 Eisenstein series and reciprocal coefficients $\beta_n$: `sigma3Seq`,
    `bernoulli_four_eq`, `eisenstein4Factor`, `eisenstein4RecipCoeff`,
    `eisenstein4RecipCoeff_one_dvd`, `eisenstein4RecipCoeff_eq_eval_qPoly`,
    `eisenstein4RecipCoeff_generating_series`, `eisenstein4RecipCoeff_mul_qExpansion_E4`.
  * Eq (`eq:sigma3`) and proof of $\kappa_2 \le 20408906 / 85347$: `sigma3_le_three_halves_cube`,
    `three_halves_cube_le_nine_choose`, `gOneSeries_sigma3_le`, `gOneSeries_sigma3_at_87_20000`,
    `norm_nine_sigma3_sub_le`, `gTwoSeries_sigma3_le`, `gTwoSeries_sigma3_at_87_20000`.
  * Minimal $\kappa_2 = 539 / 16$ parameter choice: `gTwoSeries_sigma3_at_3_50` (with
    $T = 3 / 50$) and `eisenstein4_L619_counterexample` (printed $T = 3 / 20$).
  * Display of five inequalities for $\beta_n$ and $(-1)^n \beta_n > 0$:
    `eisenstein4RecipCoeff_old_bounds`, `eisenstein4RecipCoeff_sub_mul_lt`,
    `eisenstein4RecipCoeff_bounds_A`, `eisenstein4RecipCoeff_sub_shift_lt`,
    `eisenstein4RecipCoeff_bounds_B`, `eisenstein4RecipCoeff_sign`,
    `eisenstein4RecipCoeff_sign_int`, plus literal/boundary counterexamples.

## Formalization notes

* At $\varepsilon_2 = 5 / 21$, the printed parameter $T_{\varepsilon_2} = 3 / 20$ gives
  $\kappa_2 \ne 539 / 16$ and $G_2(3 / 20) > 5 / 21$, while $T = 3 / 50$ satisfies
  $G_2(3 / 50) < 5 / 21$ and yields $\kappa_2 = 539 / 16$
  (`eisenstein4_L619_counterexample`, `gTwoSeries_sigma3_at_3_50`).
* In the five-line display for $\beta_n$, the second and fourth inequalities omit the factor
  $\beta_{n-1}$ inside the left-hand difference, and the shifted inequalities apply for
  $n \ge 2$ (`eisenstein4_L665_literal_counterexample`, `eisenstein4_L667_literal_counterexample`,
  `eisenstein4_L667_repaired_at_one_counterexample`, `eisenstein4_L668_at_one_counterexample`,
  `eisenstein4RecipCoeff_sub_mul_lt`, `eisenstein4RecipCoeff_sub_shift_lt`,
  `eisenstein4RecipCoeff_bounds_B`).
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

section Definitions

/-- The cubic divisor-sum sequence `n ↦ (ArithmeticFunction.sigma 3 n : K)` valued in a
semiring `K`. -/
def sigma3Seq (K : Type*) [Semiring K] (n : ℕ) : K :=
  (ArithmeticFunction.sigma 3 n : K)

/-- Definitional simplification for `sigma3Seq`. -/
@[simp]
theorem sigma3Seq_apply (K : Type*) [Semiring K] (n : ℕ) :
    sigma3Seq K n = (ArithmeticFunction.sigma 3 n : K) := by
  rw [sigma3Seq]

private lemma sigma3_zero : ArithmeticFunction.sigma 3 0 = 0 := by
  simp

private lemma sigma3_one : ArithmeticFunction.sigma 3 1 = 1 := by
  decide

private lemma sigma3_two : ArithmeticFunction.sigma 3 2 = 9 := by
  decide

private lemma sigma3_three : ArithmeticFunction.sigma 3 3 = 28 := by
  decide

private lemma sigma3_four : ArithmeticFunction.sigma 3 4 = 73 := by
  decide

private lemma sigma3_five : ArithmeticFunction.sigma 3 5 = 126 := by
  decide

private lemma sigma3_six : ArithmeticFunction.sigma 3 6 = 252 := by
  decide

/-- Value `sigma3Seq K 0 = 0`. -/
theorem sigma3Seq_zero (K : Type*) [Semiring K] : sigma3Seq K 0 = 0 := by
  simp

/-- Value `sigma3Seq K 1 = 1`. -/
theorem sigma3Seq_one (K : Type*) [Semiring K] : sigma3Seq K 1 = 1 := by
  simp

/-- Value `sigma3Seq K 2 = 9`. -/
theorem sigma3Seq_two (K : Type*) [Semiring K] : sigma3Seq K 2 = 9 := by
  simp [sigma3_two]

/-- Value `sigma3Seq K 3 = 28`. -/
theorem sigma3Seq_three (K : Type*) [Semiring K] : sigma3Seq K 3 = 28 := by
  simp [sigma3_three]

/-- Value `sigma3Seq K 4 = 73`. -/
theorem sigma3Seq_four (K : Type*) [Semiring K] : sigma3Seq K 4 = 73 := by
  simp [sigma3_four]

/-- Value `sigma3Seq K 5 = 126`. -/
theorem sigma3Seq_five (K : Type*) [Semiring K] : sigma3Seq K 5 = 126 := by
  simp [sigma3_five]

/-- Value `sigma3Seq K 6 = 252`. -/
theorem sigma3Seq_six (K : Type*) [Semiring K] : sigma3Seq K 6 = 252 := by
  simp [sigma3_six]

/-- The fourth Bernoulli number satisfies `bernoulli 4 = -1 / 30`. -/
theorem bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), _root_.bernoulli'_four]

/-- The Eisenstein series normalization factor `-(2 * 4) / bernoulli 4 = 240`. -/
theorem eisenstein4Factor : -(2 * (4 : ℚ)) / _root_.bernoulli 4 = 240 := by
  rw [bernoulli_four_eq]
  norm_num

/-- Real absolute-value normalization `8 / |bernoulli 4| = 240`. -/
theorem eight_div_abs_bernoulli_four : (8 : ℝ) / |((_root_.bernoulli 4 : ℚ) : ℝ)| = 240 := by
  rw [bernoulli_four_eq]
  norm_num

/-- Integer coefficients $\beta_n$ of the reciprocal Eisenstein series $1 / E_4(q)$, defined
recursively by $\beta_0 = 1$ and
$\beta_{n+1} = -240 \sum_{k=1}^{n+1} \sigma_3(k) \beta_{n+1-k}$. -/
def eisenstein4RecipCoeff : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    -240 * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      (ArithmeticFunction.sigma 3 k.1 : ℤ) * eisenstein4RecipCoeff (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk := Finset.mem_Icc.mp k.2
  omega

/-- Constant term `eisenstein4RecipCoeff 0 = 1`. -/
@[simp, grind =]
theorem eisenstein4RecipCoeff_zero : eisenstein4RecipCoeff 0 = 1 := by
  rw [eisenstein4RecipCoeff]

/-- Recursive formula for `eisenstein4RecipCoeff (n + 1)`. -/
theorem eisenstein4RecipCoeff_succ (n : ℕ) :
    eisenstein4RecipCoeff (n + 1) =
      -240 * ∑ k ∈ Finset.Icc 1 (n + 1),
        (ArithmeticFunction.sigma 3 k : ℤ) * eisenstein4RecipCoeff (n + 1 - k) := by
  rw [eisenstein4RecipCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    (ArithmeticFunction.sigma 3 k : ℤ) * eisenstein4RecipCoeff (n + 1 - k)

/-- Unified defining formula for `eisenstein4RecipCoeff n`. -/
theorem eisenstein4RecipCoeff_def (n : ℕ) :
    eisenstein4RecipCoeff n =
      if n = 0 then 1
      else -240 * ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 3 k : ℤ) * eisenstein4RecipCoeff (n - k) := by
  cases n with
  | zero => simp
  | succ m => simp [eisenstein4RecipCoeff_succ]

/-- Explicit value `eisenstein4RecipCoeff 1 = -240`. -/
theorem eisenstein4RecipCoeff_one : eisenstein4RecipCoeff 1 = -240 := by
  rw [eisenstein4RecipCoeff_succ]
  simp

/-- Explicit value `eisenstein4RecipCoeff 2 = 55440`. -/
theorem eisenstein4RecipCoeff_two : eisenstein4RecipCoeff 2 = 55440 := by
  rw [eisenstein4RecipCoeff_succ]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [sigma3_one, sigma3_two, eisenstein4RecipCoeff_one]

/-- Every positive-index coefficient `eisenstein4RecipCoeff n` (`1 ≤ n`) is divisible by `-240`. -/
theorem eisenstein4RecipCoeff_one_dvd (n : ℕ) (hn : 1 ≤ n) :
    (-240 : ℤ) ∣ eisenstein4RecipCoeff n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [eisenstein4RecipCoeff_succ]
    exact dvd_mul_right _ _

/-- Identification of `(eisenstein4RecipCoeff n : K)` with the specialization
`(qPoly (sigma3Seq K) n).eval (-240)` over any field `K`. -/
theorem eisenstein4RecipCoeff_eq_eval_qPoly {K : Type*} [Field K] (n : ℕ) :
    (eisenstein4RecipCoeff n : K) = (qPoly (sigma3Seq K) n).eval (-240) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eisenstein4RecipCoeff_succ, eval_qPoly_succ]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      rw [sigma3Seq_apply, ih (m + 1 - k) (by omega)]

/-- Formal generating series identity linking `eisenstein4RecipCoeff` to the canonical weight-$4$
Eisenstein series `PaperLib.PowerSeries.eisensteinSeriesQ K 2`. -/
theorem eisenstein4RecipCoeff_generating_series {K : Type*} [Field K] [Algebra ℚ K] :
    (PowerSeries.mk fun n ↦ (eisenstein4RecipCoeff n : K)) *
        PaperLib.PowerSeries.eisensteinSeriesQ K 2 = 1 := by
  have hE4 :
      PaperLib.PowerSeries.eisensteinSeriesQ K 2 =
        1 - PowerSeries.C (-240 : K) * PowerSeries.mk fun n ↦
          if n = 0 then 0 else sigma3Seq K n := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PaperLib.PowerSeries.constantCoeff_eisensteinSeriesQ]
      simp
    | succ m =>
      have hlhs : PowerSeries.coeff (m + 1) (PaperLib.PowerSeries.eisensteinSeriesQ K 2) =
          -algebraMap ℚ K (4 * (2 : ℚ) / _root_.bernoulli (2 * 2)) *
            (ArithmeticFunction.sigma (2 * 2 - 1) (m + 1) : K) :=
        PaperLib.PowerSeries.coeff_eisensteinSeriesQ_of_pos K (m := 2) (N := m + 1) (by decide)
          (Nat.succ_pos m)
      have hfac : 4 * (2 : ℚ) / _root_.bernoulli (2 * 2) = -240 := by
        norm_num [bernoulli_four_eq]
      rw [hlhs, hfac, map_neg, map_ofNat]
      simp [sigma3Seq_apply]
  have hcoeff :
      (PowerSeries.mk fun n ↦ (eisenstein4RecipCoeff n : K)) =
        PowerSeries.mk fun n ↦ (qPoly (sigma3Seq K) n).eval (-240) := by
    ext n
    simp [eisenstein4RecipCoeff_eq_eval_qPoly]
  rw [hE4, hcoeff]
  exact qPoly_generating_series (sigma3Seq K) (-240)

/-- The generating series of `eisenstein4RecipCoeff` is the formal reciprocal of the
$q$-expansion of the level-one weight-$4$ Eisenstein modular form `ModularForm.E₄`. -/
theorem eisenstein4RecipCoeff_mul_qExpansion_E4 :
    (PowerSeries.mk fun n ↦ (eisenstein4RecipCoeff n : ℂ)) *
        UpperHalfPlane.qExpansion 1 ModularForm.E₄ = 1 := by
  have hE4 :
      UpperHalfPlane.qExpansion 1 ModularForm.E₄ = PaperLib.PowerSeries.eisensteinSeriesQ ℂ 2 := by
    rw [TauCeti.ModularForm.qExpansion_E₄_eq,
      PaperLib.PowerSeries.eisensteinSeriesQ_of_pos ℂ (by decide),
      show 4 * ((2 : ℕ) : ℚ) / _root_.bernoulli (2 * 2) = -240 by norm_num [bernoulli_four_eq],
      map_add, map_one, map_mul, map_ofNat, ← map_ofNat (PowerSeries.C (R := ℂ)) 240]
    ext n
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    simp [TauCeti.coeff_divisorSumSeries]
  exact hE4 ▸ eisenstein4RecipCoeff_generating_series (K := ℂ)

end Definitions

section GrowthBounds

private lemma sum_Icc_inv_cube_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 3 ≤ 3 / 2 - 1 / (2 * (k : ℝ) ^ 2) := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      norm_num
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hih := ih hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hstep :
          (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 ≤
            1 / (2 * (n : ℝ) ^ 2) - 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hden : 0 < 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 := by positivity
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith

/-- Elementary upper bound $\sigma_3(k) \le \frac{3}{2} k^3$ for all `1 ≤ k`. -/
theorem sigma3_le_three_halves_cube {k : ℕ} (hk : 1 ≤ k) :
    (ArithmeticFunction.sigma 3 k : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 3 := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  have hbij :
      ∑ d ∈ k.divisors, (d : ℝ) ^ 3 = (k : ℝ) ^ 3 * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ ↦ k / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk_ne⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hq_pos : 0 < k / d₁ := Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd₁))
        (Nat.pos_of_mem_divisors hd₁)
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    · intro d hd
      refine ⟨k / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk_ne⟩,
        ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk_ne
    · intro d hd
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hq_pos : (0 : ℝ) < (k / d : ℕ) :=
        Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hk hd_dvd) (Nat.pos_of_mem_divisors hd))
      have hmul : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd
      have hcube : (d : ℝ) ^ 3 * ((k / d : ℕ) : ℝ) ^ 3 = (k : ℝ) ^ 3 := by
        rw [← mul_pow, hmul]
      field_simp [hq_pos.ne']
      linarith
  rw [hbij]
  have hsub : k.divisors ⊆ Finset.Icc 1 k := by
    intro d hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)⟩
  have hsum_le :
      ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) ^ 3 ≤ ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
  have hinv_le : ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 3 ≤ 3 / 2 := by
    have h1 := sum_Icc_inv_cube_le k hk
    have h2 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) ^ 2) := by positivity
    linarith
  have htot : ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 3 / 2 := hsum_le.trans hinv_le
  nlinarith [pow_nonneg hk_pos.le 3]

private lemma six_mul_choose_three (k : ℕ) :
    6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, mul_add, ih]
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (m + 1)).two_dvd)
    have h3 : 6 * (m + 2).choose 2 = 3 * ((m + 2) * (m + 1)) := by omega
    linarith

/-- Binomial majorant $\frac{3}{2} k^3 \le 9 \binom{k + 2}{3}$ for every natural number `k`. -/
theorem three_halves_cube_le_nine_choose (k : ℕ) :
    (3 / 2 : ℝ) * (k : ℝ) ^ 3 ≤ 9 * ((k + 2).choose 3 : ℝ) := by
  have h6 : (6 : ℝ) * ((k + 2).choose 3 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) := by
    exact_mod_cast six_mul_choose_three k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [sq_nonneg (k : ℝ)]

/-- Difference estimate $| \sigma_3(k+1) - 9 \sigma_3(k) | \le 15 (k+1)^3 \le 90 \binom{k+3}{3}$
for all `1 ≤ k`. -/
theorem norm_nine_sigma3_sub_le {k : ℕ} (hk : 1 ≤ k) :
    ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ ≤ 15 * ((k : ℝ) + 1) ^ 3 ∧
      15 * ((k : ℝ) + 1) ^ 3 ≤ 90 * ((k + 3).choose 3 : ℝ) := by
  have h1 : (ArithmeticFunction.sigma 3 (k + 1) : ℝ) ≤ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ 3 := by
    simpa [Nat.cast_add, Nat.cast_one] using sigma3_le_three_halves_cube (k := k + 1) (by omega)
  have h2 : (ArithmeticFunction.sigma 3 k : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 3 :=
    sigma3_le_three_halves_cube hk
  have hcube : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  have htri :
      ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ ≤
        (ArithmeticFunction.sigma 3 (k + 1) : ℝ) + 9 * (ArithmeticFunction.sigma 3 k : ℝ) := by
    calc
      ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖
          ≤ ‖sigma3Seq ℂ (k + 1)‖ + ‖sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ := norm_sub_le _ _
      _ = (ArithmeticFunction.sigma 3 (k + 1) : ℝ) + 9 * (ArithmeticFunction.sigma 3 k : ℝ) := by
        rw [sigma3Seq_two, norm_mul, sigma3Seq_apply, sigma3Seq_apply, Complex.norm_natCast,
          Complex.norm_natCast, Complex.norm_ofNat]
  have hbinom := three_halves_cube_le_nine_choose (k + 1)
  push_cast at hbinom
  refine ⟨by linarith, ?_⟩
  have hch : (k + 1 + 2).choose 3 = (k + 3).choose 3 := by ring_nf
  rw [hch] at hbinom
  linarith

private lemma hasSum_choose_three_mul_pow {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun k : ℕ ↦ ((k + 3).choose 3 : ℝ) * T ^ k) (1 / (1 - T) ^ 4) := by
  have hnorm : ‖T‖ < 1 := by
    rw [Real.norm_of_nonneg hT₀]
    exact hT₁
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3 hnorm

private lemma summable_gOneTerm_sigma3 {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    Summable (gOneTerm (sigma3Seq ℂ) T) := by
  have hmaj : Summable (fun k : ℕ ↦ 9 * (((k + 3).choose 3 : ℝ) * T ^ k)) :=
    (hasSum_choose_three_mul_pow hT₀ hT₁).summable.mul_left 9
  refine Summable.of_nonneg_of_le (gOneTerm_nonneg _ hT₀) (fun k ↦ ?_) hmaj
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [gOneTerm_of_one_le _ _ (Nat.pos_of_ne_zero hk), sigma3Seq_apply, Complex.norm_natCast]
    have hs := sigma3_le_three_halves_cube (k := k + 1) (by omega)
    have hc := three_halves_cube_le_nine_choose (k + 1)
    have hle : (ArithmeticFunction.sigma 3 (k + 1) : ℝ) ≤ 9 * ((k + 3).choose 3 : ℝ) :=
      hs.trans hc
    calc
      (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * T ^ k
          ≤ (9 * ((k + 3).choose 3 : ℝ)) * T ^ k := by gcongr
      _ = 9 * (((k + 3).choose 3 : ℝ) * T ^ k) := by ring

private lemma summable_gTwoTerm_sigma3 {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    Summable (gTwoTerm (sigma3Seq ℂ) T) := by
  have hmaj : Summable (fun k : ℕ ↦ 90 * (((k + 3).choose 3 : ℝ) * T ^ k)) :=
    (hasSum_choose_three_mul_pow hT₀ hT₁).summable.mul_left 90
  refine Summable.of_nonneg_of_le (gTwoTerm_nonneg _ hT₀) (fun k ↦ ?_) hmaj
  by_cases hk : k < 2
  · rw [gTwoTerm_lt_two _ _ hk]
    positivity
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt hk
    rw [gTwoTerm_of_two_le _ _ hk2]
    have hbd := norm_nine_sigma3_sub_le (k := k) (by omega)
    have hle :
        ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ ≤ 90 * ((k + 3).choose 3 : ℝ) :=
      hbd.1.trans hbd.2
    calc
      ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ * T ^ k
          ≤ (90 * ((k + 3).choose 3 : ℝ)) * T ^ k := by gcongr
      _ = 90 * (((k + 3).choose 3 : ℝ) * T ^ k) := by ring

private lemma one_le_of_forall_ofReal_le {R : ℝ≥0∞}
    (h : ∀ T : ℝ, 0 ≤ T → T < 1 → ENNReal.ofReal T ≤ R) :
    (1 : ℝ≥0∞) ≤ R := by
  by_contra hlt
  push Not at hlt
  have hne : R ≠ ⊤ := ne_top_of_lt hlt
  have hr_nonneg : 0 ≤ R.toReal := ENNReal.toReal_nonneg
  have hr_lt : R.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hne (by simp)).mpr hlt
    simpa using this
  let T : ℝ := (R.toReal + 1) / 2
  have hT₀ : 0 ≤ T := by dsimp [T]; linarith
  have hT₁ : T < 1 := by dsimp [T]; linarith
  have hR_lt_T : R < ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [T]; linarith)).mpr (by dsimp [T]; linarith)
  exact not_lt_of_ge (h T hT₀ hT₁) hR_lt_T

/-- The first growth series of `sigma3Seq ℂ` has radius of convergence at least `1`. -/
theorem gOneRadius_sigma3_ge_one : (1 : ℝ≥0∞) ≤ gOneRadius (sigma3Seq ℂ) :=
  one_le_of_forall_ofReal_le fun _ hT₀ hT₁ ↦
    le_gOneRadius_of_summable hT₀ (summable_gOneTerm_sigma3 hT₀ hT₁)

/-- The second growth series of `sigma3Seq ℂ` has radius of convergence at least `1`. -/
theorem gTwoRadius_sigma3_ge_one : (1 : ℝ≥0∞) ≤ gTwoRadius (sigma3Seq ℂ) :=
  one_le_of_forall_ofReal_le fun _ hT₀ hT₁ ↦
    le_gTwoRadius_of_summable hT₀ (summable_gTwoTerm_sigma3 hT₀ hT₁)

private lemma tsum_le_tsum_sub_range {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (N : ℕ)
    (hrest : ∀ k, N ≤ k → f k ≤ g k) :
    (∑' k : ℕ, f k) ≤
      (∑' k : ℕ, g k) - (∑ k ∈ Finset.range N, (g k - f k)) := by
  have hsplit_f :
      (∑' k : ℕ, f k) = (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, f (k + N) :=
    (hf.sum_add_tsum_nat_add N).symm
  have hsplit_g :
      (∑' k : ℕ, g k) = (∑ k ∈ Finset.range N, g k) + ∑' k : ℕ, g (k + N) :=
    (hg.sum_add_tsum_nat_add N).symm
  have htail : (∑' k : ℕ, f (k + N)) ≤ ∑' k : ℕ, g (k + N) :=
    ((summable_nat_add_iff N).mpr hf).tsum_le_tsum (fun k ↦ hrest (k + N) (by omega))
      ((summable_nat_add_iff N).mpr hg)
  rw [hsplit_f, hsplit_g, Finset.sum_sub_distrib]
  linarith

/-- Closed-form majorant for `gOneSeries (sigma3Seq ℂ) T` on `[0, 1)`. -/
theorem gOneSeries_sigma3_le {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gOneSeries (sigma3Seq ℂ) T ≤ 9 / (1 - T) ^ 4 - 9 - 27 * T - 62 * T ^ 2 := by
  have hs := summable_gOneTerm_sigma3 hT₀ hT₁
  have hmaj_sum : HasSum (fun k : ℕ ↦ 9 * (((k + 3).choose 3 : ℝ) * T ^ k)) (9 / (1 - T) ^ 4) := by
    have h := (hasSum_choose_three_mul_pow hT₀ hT₁).mul_left 9
    rwa [mul_one_div] at h
  have hle := tsum_le_tsum_sub_range hs hmaj_sum.summable 3 (fun k hk ↦ by
    rw [gOneTerm_of_one_le _ _ (by omega), sigma3Seq_apply, Complex.norm_natCast]
    have hbd : (ArithmeticFunction.sigma 3 (k + 1) : ℝ) ≤ 9 * ((k + 3).choose 3 : ℝ) :=
      (sigma3_le_three_halves_cube (k := k + 1) (by omega)).trans
        (three_halves_cube_le_nine_choose (k + 1))
    calc
      (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * T ^ k
          ≤ (9 * ((k + 3).choose 3 : ℝ)) * T ^ k := by gcongr
      _ = 9 * (((k + 3).choose 3 : ℝ) * T ^ k) := by ring)
  rw [gOneSeries_def]
  rw [hmaj_sum.tsum_eq] at hle
  have hfin :
      ∑ k ∈ Finset.range 3,
          (9 * (((k + 3).choose 3 : ℝ) * T ^ k) - gOneTerm (sigma3Seq ℂ) T k) =
        9 + 27 * T + 62 * T ^ 2 := by
    have hc53 : Nat.choose 5 3 = 10 := by decide
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [gOneTerm_zero, gOneTerm_of_one_le _ _ (by decide), gOneTerm_of_one_le _ _ (by decide),
      sigma3Seq_two, sigma3Seq_three, Complex.norm_ofNat, Complex.norm_ofNat, hc53]
    norm_num
    ring
  linarith

/-- Quantitative evaluation of `gOneSeries (sigma3Seq ℂ)` and `kappaA` at `T = 87 / 20000` and
`ε = 1 / 25`. -/
theorem gOneSeries_sigma3_at_87_20000 :
    gOneSeries (sigma3Seq ℂ) (87 / 20000) ≤
        1248274072444709335238721 / 31446822595409952200000000 ∧
      gOneSeries (sigma3Seq ℂ) (87 / 20000) < 1 / 25 ∧
      kappaA (1 / 25) (87 / 20000) = 62500 / 261 ∧
      kappaA (1 / 25) (87 / 20000) < 240 := by
  have hle := gOneSeries_sigma3_le (T := 87 / 20000) (by norm_num) (by norm_num)
  have hval :
      (9 : ℝ) / (1 - 87 / 20000) ^ 4 - 9 - 27 * (87 / 20000) - 62 * (87 / 20000) ^ 2 =
        1248274072444709335238721 / 31446822595409952200000000 := by
    norm_num
  rw [hval] at hle
  have hlt : gOneSeries (sigma3Seq ℂ) (87 / 20000) < 1 / 25 :=
    hle.trans_lt (by norm_num)
  have hκ : kappaA (1 / 25) (87 / 20000) = 62500 / 261 := by
    rw [kappaA_def]
    norm_num
  exact ⟨hle, hlt, hκ, by rw [hκ]; norm_num⟩

private lemma norm_gTwo_sigma3_two :
    ‖sigma3Seq ℂ 3 - sigma3Seq ℂ 2 * sigma3Seq ℂ 2‖ = 53 := by
  rw [sigma3Seq_three, sigma3Seq_two]
  have h : (28 : ℂ) - 9 * 9 = (-53 : ℝ) := by norm_num
  rw [h, Complex.norm_real]
  norm_num

private lemma norm_gTwo_sigma3_three :
    ‖sigma3Seq ℂ 4 - sigma3Seq ℂ 2 * sigma3Seq ℂ 3‖ = 179 := by
  rw [sigma3Seq_four, sigma3Seq_two, sigma3Seq_three]
  have h : (73 : ℂ) - 9 * 28 = (-179 : ℝ) := by norm_num
  rw [h, Complex.norm_real]
  norm_num

private lemma norm_gTwo_sigma3_four :
    ‖sigma3Seq ℂ 5 - sigma3Seq ℂ 2 * sigma3Seq ℂ 4‖ = 531 := by
  rw [sigma3Seq_five, sigma3Seq_two, sigma3Seq_four]
  have h : (126 : ℂ) - 9 * 73 = (-531 : ℝ) := by norm_num
  rw [h, Complex.norm_real]
  norm_num

private lemma norm_gTwo_sigma3_five :
    ‖sigma3Seq ℂ 6 - sigma3Seq ℂ 2 * sigma3Seq ℂ 5‖ = 882 := by
  rw [sigma3Seq_six, sigma3Seq_two, sigma3Seq_five]
  have h : (252 : ℂ) - 9 * 126 = (-882 : ℝ) := by norm_num
  rw [h, Complex.norm_real]
  norm_num

private lemma gTwoSeries_sigma3_le_six {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gTwoSeries (sigma3Seq ℂ) T ≤
      90 / (1 - T) ^ 4 - 90 - 360 * T - 847 * T ^ 2 - 1621 * T ^ 3 - 2619 * T ^ 4 -
        4158 * T ^ 5 := by
  have hs := summable_gTwoTerm_sigma3 hT₀ hT₁
  have hmaj_sum :
      HasSum (fun k : ℕ ↦ 90 * (((k + 3).choose 3 : ℝ) * T ^ k)) (90 / (1 - T) ^ 4) := by
    have h := (hasSum_choose_three_mul_pow hT₀ hT₁).mul_left 90
    rwa [mul_one_div] at h
  have hle := tsum_le_tsum_sub_range hs hmaj_sum.summable 6 (fun k hk ↦ by
    rw [gTwoTerm_of_two_le _ _ (by omega)]
    have hbd := norm_nine_sigma3_sub_le (k := k) (by omega)
    have hle' :
        ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ ≤ 90 * ((k + 3).choose 3 : ℝ) :=
      hbd.1.trans hbd.2
    calc
      ‖sigma3Seq ℂ (k + 1) - sigma3Seq ℂ 2 * sigma3Seq ℂ k‖ * T ^ k
          ≤ (90 * ((k + 3).choose 3 : ℝ)) * T ^ k := by gcongr
      _ = 90 * (((k + 3).choose 3 : ℝ) * T ^ k) := by ring)
  rw [gTwoSeries_def]
  rw [hmaj_sum.tsum_eq] at hle
  have hfin :
      ∑ k ∈ Finset.range 6,
          (90 * (((k + 3).choose 3 : ℝ) * T ^ k) - gTwoTerm (sigma3Seq ℂ) T k) =
        90 + 360 * T + 847 * T ^ 2 + 1621 * T ^ 3 + 2619 * T ^ 4 + 4158 * T ^ 5 := by
    have hc53 : Nat.choose 5 3 = 10 := by decide
    have hc63 : Nat.choose 6 3 = 20 := by decide
    have hc73 : Nat.choose 7 3 = 35 := by decide
    have hc83 : Nat.choose 8 3 = 56 := by decide
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [gTwoTerm_lt_two _ _ (by decide), gTwoTerm_lt_two _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      norm_gTwo_sigma3_two, norm_gTwo_sigma3_three, norm_gTwo_sigma3_four, norm_gTwo_sigma3_five,
      hc53, hc63, hc73, hc83]
    norm_num
    ring
  linarith

/-- Closed-form majorant for `gTwoSeries (sigma3Seq ℂ) T` on `[0, 1)`. -/
theorem gTwoSeries_sigma3_le {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gTwoSeries (sigma3Seq ℂ) T ≤
      90 / (1 - T) ^ 4 - 90 - 360 * T - 847 * T ^ 2 - 1621 * T ^ 3 - 2619 * T ^ 4 := by
  have h6 := gTwoSeries_sigma3_le_six hT₀ hT₁
  have h5 : 0 ≤ 4158 * T ^ 5 := by positivity
  linarith

/-- Quantitative evaluation of `gTwoSeries (sigma3Seq ℂ)` and `kappaB` at `T = 87 / 20000` and
`ε = 1 / 982`. -/
theorem gTwoSeries_sigma3_at_87_20000 :
    gTwoSeries (sigma3Seq ℂ) (87 / 20000) ≤
        25605878110865247894531439480101 / 25157458076327961760000000000000000 ∧
      gTwoSeries (sigma3Seq ℂ) (87 / 20000) < 1 / 982 ∧
      kappaB (sigma3Seq ℂ) (1 / 982) (87 / 20000) = 20408906 / 85347 ∧
      kappaB (sigma3Seq ℂ) (1 / 982) (87 / 20000) < 240 := by
  have hle := gTwoSeries_sigma3_le (T := 87 / 20000) (by norm_num) (by norm_num)
  have hval :
      (90 : ℝ) / (1 - 87 / 20000) ^ 4 - 90 - 360 * (87 / 20000) - 847 * (87 / 20000) ^ 2 -
          1621 * (87 / 20000) ^ 3 - 2619 * (87 / 20000) ^ 4 =
        25605878110865247894531439480101 / 25157458076327961760000000000000000 := by
    norm_num
  rw [hval] at hle
  have hlt : gTwoSeries (sigma3Seq ℂ) (87 / 20000) < 1 / 982 :=
    hle.trans_lt (by norm_num)
  have hκ : kappaB (sigma3Seq ℂ) (1 / 982) (87 / 20000) = 20408906 / 85347 := by
    rw [kappaB_def, sigma3Seq_two, Complex.norm_ofNat]
    norm_num
  exact ⟨hle, hlt, hκ, by rw [hκ]; norm_num⟩

/-- Parameter verification at `ε = 5 / 21` and `T = 3 / 50`, yielding `gTwoSeries < 5 / 21` and
`kappaB = 539 / 16`. -/
theorem gTwoSeries_sigma3_at_3_50 :
    gTwoSeries (sigma3Seq ℂ) (3 / 50) < 5 / 21 ∧
      kappaB (sigma3Seq ℂ) (5 / 21) (3 / 50) = 539 / 16 := by
  have hle := gTwoSeries_sigma3_le_six (T := 3 / 50) (by norm_num) (by norm_num)
  have hlt : gTwoSeries (sigma3Seq ℂ) (3 / 50) < 5 / 21 :=
    hle.trans_lt (by norm_num)
  have hκ : kappaB (sigma3Seq ℂ) (5 / 21) (3 / 50) = 539 / 16 := by
    rw [kappaB_def, sigma3Seq_two, Complex.norm_ofNat]
    norm_num
  exact ⟨hlt, hκ⟩

/-- Counterexample showing that `T = 3 / 20` fails both `kappaB = 539 / 16` and
`gTwoSeries (sigma3Seq ℂ) T ≤ 5 / 21`. -/
theorem eisenstein4_L619_counterexample :
    kappaB (sigma3Seq ℂ) (5 / 21) (3 / 20) ≠ 539 / 16 ∧
      ¬ (gTwoSeries (sigma3Seq ℂ) (3 / 20) ≤ 5 / 21) := by
  constructor
  · rw [kappaB_def, sigma3Seq_two, Complex.norm_ofNat]
    norm_num
  · intro hle
    have hlow := norm_sub_sq_mul_le_gTwoSeries (g := sigma3Seq ℂ) (T := 3 / 20) (by norm_num)
      (summable_gTwoTerm_sigma3 (by norm_num) (by norm_num))
    rw [sq, norm_gTwo_sigma3_two] at hlow
    linarith

end GrowthBounds

section RecipCoeffProperties

private lemma oneSeq_pos (k : ℕ) (hk : 1 ≤ k) : 0 < oneSeq ℝ k := by
  cases k with
  | zero => omega
  | succ m => simp

private lemma oneSeq_mono (k : ℕ) (hk : 1 ≤ k) : oneSeq ℝ k ≤ oneSeq ℝ (k + 1) := by
  cases k with
  | zero => omega
  | succ m => simp

private lemma oneSeq_le_one (k : ℕ) : oneSeq ℝ k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m => simp

private lemma attachedPoly_sigma3_oneSeq_eval_neg240_C (n : ℕ) :
    (attachedPoly (sigma3Seq ℂ) (fun k ↦ (oneSeq ℝ k : ℂ)) n).eval (-240 : ℂ) =
      (eisenstein4RecipCoeff n : ℂ) := by
  have hone : (fun k ↦ (oneSeq ℝ k : ℂ)) = oneSeq ℂ := by
    ext k
    cases k <;> simp
  rw [hone, ← qPoly_def, ← eisenstein4RecipCoeff_eq_eval_qPoly (K := ℂ)]

private lemma attachedPoly_sigma3_oneSeq_eval_neg240_R (n : ℕ) :
    (attachedPoly (sigma3Seq ℝ) (oneSeq ℝ) n).eval (-240 : ℝ) =
      (eisenstein4RecipCoeff n : ℝ) := by
  rw [← qPoly_def, ← eisenstein4RecipCoeff_eq_eval_qPoly (K := ℝ)]

private lemma ofReal_lt_gOneRadius_sigma3 {T : ℝ} (hT₁ : T < 1) :
    ENNReal.ofReal T < gOneRadius (sigma3Seq ℂ) :=
  lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hT₁) gOneRadius_sigma3_ge_one

private lemma ofReal_lt_gTwoRadius_sigma3 {T : ℝ} (hT₁ : T < 1) :
    ENNReal.ofReal T < gTwoRadius (sigma3Seq ℂ) :=
  lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hT₁) gTwoRadius_sigma3_ge_one

private lemma sigma3Seq_real_to_complex :
    (fun k ↦ (sigma3Seq ℝ k : ℂ)) = sigma3Seq ℂ := by
  ext k
  simp [sigma3Seq_apply]

/-- Classical two-sided multiplicative growth bounds
`(1 / 2) |β₁ β_{n-1}| < |βₙ| < (3 / 2) |β₁ β_{n-1}|` for `1 ≤ n`. -/
theorem eisenstein4RecipCoeff_old_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| <
        |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| <
        (3 / 2 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| := by
  have hG : gOneSeries (sigma3Seq ℂ) (2 / 200) ≤ 1 / 2 := by
    have hle := gOneSeries_sigma3_le (T := 2 / 200) (by norm_num) (by norm_num)
    exact hle.trans (by norm_num)
  have hx : (200 : ℝ) * oneSeq ℝ (n - 1) < ‖(-240 : ℂ)‖ := by
    have h1 := oneSeq_le_one (n - 1)
    rw [norm_neg, Complex.norm_ofNat]
    linarith
  have hb := norm_eval_attachedPoly_old_bounds (g := sigma3Seq ℂ) (h := oneSeq ℝ) (κ := 200)
    (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono (by norm_num)
    (ofReal_lt_gOneRadius_sigma3 (by norm_num)) hG hn hx
  rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hb
  have hn1 : oneSeq ℝ n = 1 := by cases n with | zero => omega | succ m => simp
  rw [hn1, norm_neg, Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_intCast] at hb
  rw [eisenstein4RecipCoeff_one, abs_mul]
  norm_num at hb ⊢
  constructor <;> linarith

/-- Remainder inequality `|βₙ - β₁ β_{n-1}| < (1 / 25) |β₁ β_{n-1}|` for `1 ≤ n`. -/
theorem eisenstein4RecipCoeff_sub_mul_lt {n : ℕ} (hn : 1 ≤ n) :
    |(eisenstein4RecipCoeff n : ℝ) -
        (eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| <
      (1 / 25 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| := by
  have hA := gOneSeries_sigma3_at_87_20000
  have hx : kappaA (1 / 25) (87 / 20000) * oneSeq ℝ (n - 1) < ‖(-240 : ℂ)‖ := by
    have h1 := oneSeq_le_one (n - 1)
    rw [hA.2.2.1, norm_neg, Complex.norm_ofNat]
    linarith
  have hsub := eval_attachedPoly_sub_div_lt (g := sigma3Seq ℂ) (h := oneSeq ℝ)
    (ε := 1 / 25) (T := 87 / 20000) (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
    (by norm_num) (by norm_num) (by norm_num) (ofReal_lt_gOneRadius_sigma3 (by norm_num))
    hA.2.1.le hn hx
  rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hsub
  have hn1 : oneSeq ℝ n = 1 := by cases n with | zero => omega | succ m => simp
  rw [hn1, Complex.ofReal_one, div_one, div_one, norm_neg, Complex.norm_ofNat,
    Complex.norm_intCast] at hsub
  have hcast :
      ((eisenstein4RecipCoeff n : ℂ) - (-240 : ℂ) * (eisenstein4RecipCoeff (n - 1) : ℂ)) =
        (((eisenstein4RecipCoeff n : ℝ) -
          (eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ) : ℝ) : ℂ) := by
    rw [eisenstein4RecipCoeff_one]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hsub
  rw [eisenstein4RecipCoeff_one, abs_mul]
  rw [eisenstein4RecipCoeff_one] at hsub
  have h240 : |((-240 : ℤ) : ℝ)| = 240 := by norm_num
  rw [h240]
  push_cast at hsub ⊢
  linarith

/-- Two-sided growth bounds `(1 - 1 / 25) |β₁ β_{n-1}| < |βₙ| < (1 + 1 / 25) |β₁ β_{n-1}|`
for `1 ≤ n`. -/
theorem eisenstein4RecipCoeff_bounds_A {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / 25 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| <
        |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| <
        (1 + 1 / 25 : ℝ) *
          |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| := by
  have hA := gOneSeries_sigma3_at_87_20000
  have hx : kappaA (1 / 25) (87 / 20000) * oneSeq ℝ (n - 1) < ‖(-240 : ℂ)‖ := by
    have h1 := oneSeq_le_one (n - 1)
    rw [hA.2.2.1, norm_neg, Complex.norm_ofNat]
    linarith
  have hb := norm_eval_attachedPoly_bounds_A (g := sigma3Seq ℂ) (h := oneSeq ℝ)
    (ε := 1 / 25) (T := 87 / 20000) (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
    (by norm_num) (by norm_num) (by norm_num) (ofReal_lt_gOneRadius_sigma3 (by norm_num))
    hA.2.1.le hn hx
  rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hb
  have hn1 : oneSeq ℝ n = 1 := by cases n with | zero => omega | succ m => simp
  rw [hn1, div_one, norm_neg, Complex.norm_ofNat, Complex.norm_intCast,
    Complex.norm_intCast] at hb
  rw [eisenstein4RecipCoeff_one, abs_mul]
  norm_num at hb ⊢
  constructor <;> linarith

/-- Shifted remainder inequality `|βₙ - (β₁ + 9) β_{n-1}| < (1 / 982) |β₁ β_{n-1}|` for `2 ≤ n`. -/
theorem eisenstein4RecipCoeff_sub_shift_lt {n : ℕ} (hn : 2 ≤ n) :
    |(eisenstein4RecipCoeff n : ℝ) -
        ((eisenstein4RecipCoeff 1 : ℝ) + 9) * (eisenstein4RecipCoeff (n - 1) : ℝ)| <
      (1 / 982 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff (n - 1) : ℝ)| := by
  have hB := gTwoSeries_sigma3_at_87_20000
  have hx : kappaB (sigma3Seq ℂ) (1 / 982) (87 / 20000) * oneSeq ℝ (n - 1) < ‖(-240 : ℂ)‖ := by
    have h1 := oneSeq_le_one (n - 1)
    rw [hB.2.2.1, norm_neg, Complex.norm_ofNat]
    linarith
  have hsub := eval_attachedPoly_sub_shift_lt (g := sigma3Seq ℂ) (h := oneSeq ℝ)
    (ε := 1 / 982) (T := 87 / 20000) (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
    (by norm_num) (by norm_num) (by norm_num) (ofReal_lt_gTwoRadius_sigma3 (by norm_num))
    hB.2.1.le (by omega) hx
  rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hsub
  have hn1 : oneSeq ℝ n = 1 := by cases n with | zero => omega | succ m => simp
  have hn2 : oneSeq ℝ (n - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp
  rw [hn1, hn2, sigma3Seq_two, Complex.ofReal_one, mul_one, div_one, div_one, norm_neg,
    Complex.norm_ofNat, Complex.norm_intCast] at hsub
  have hcast :
      ((eisenstein4RecipCoeff n : ℂ) - ((-240 : ℂ) + 9) * (eisenstein4RecipCoeff (n - 1) : ℂ)) =
        (((eisenstein4RecipCoeff n : ℝ) -
          ((eisenstein4RecipCoeff 1 : ℝ) + 9) * (eisenstein4RecipCoeff (n - 1) : ℝ) : ℝ) : ℂ) := by
    rw [eisenstein4RecipCoeff_one]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hsub
  rw [eisenstein4RecipCoeff_one, abs_mul]
  rw [eisenstein4RecipCoeff_one] at hsub
  have h240 : |((-240 : ℤ) : ℝ)| = 240 := by norm_num
  rw [h240]
  push_cast at hsub ⊢
  linarith

/-- Shifted two-sided growth bounds
`|231 + (1 / 982) β₁| |β_{n-1}| < |βₙ| < |231 - (1 / 982) β₁| |β_{n-1}|` for `2 ≤ n`. -/
theorem eisenstein4RecipCoeff_bounds_B {n : ℕ} (hn : 2 ≤ n) :
    |231 + (1 / 982 : ℝ) * (eisenstein4RecipCoeff 1 : ℝ)| * |(eisenstein4RecipCoeff (n - 1) : ℝ)| <
        |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| <
        |231 - (1 / 982 : ℝ) * (eisenstein4RecipCoeff 1 : ℝ)| *
          |(eisenstein4RecipCoeff (n - 1) : ℝ)| := by
  have hB := gTwoSeries_sigma3_at_87_20000
  have hx : kappaB (sigma3Seq ℂ) (1 / 982) (87 / 20000) * oneSeq ℝ (n - 1) < ‖(-240 : ℂ)‖ := by
    have h1 := oneSeq_le_one (n - 1)
    rw [hB.2.2.1, norm_neg, Complex.norm_ofNat]
    linarith
  have hb := norm_eval_attachedPoly_bounds_B (g := sigma3Seq ℂ) (h := oneSeq ℝ)
    (ε := 1 / 982) (T := 87 / 20000) (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
    (by norm_num) (by norm_num) (by norm_num) (ofReal_lt_gTwoRadius_sigma3 (by norm_num))
    hB.2.1.le (by omega) hx
  rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hb
  have hn1 : oneSeq ℝ n = 1 := by cases n with | zero => omega | succ m => simp
  have hn2 : oneSeq ℝ (n - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp
  rw [hn1, hn2, sigma3Seq_two, Complex.ofReal_one, mul_one, div_one, norm_neg, Complex.norm_ofNat,
    Complex.norm_intCast, Complex.norm_intCast] at hb
  have h231 : ‖(-240 : ℂ) + 9‖ = 231 := by
    have h : (-240 : ℂ) + 9 = (-231 : ℝ) := by norm_num
    rw [h, Complex.norm_real]
    norm_num
  rw [h231] at hb
  rw [eisenstein4RecipCoeff_one]
  norm_num at hb ⊢
  exact hb

/-- Strict alternating sign `0 < (-1)^n * βₙ` for all `n : ℕ` (over `ℝ`). -/
theorem eisenstein4RecipCoeff_sign (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) := by
  have hA := gOneSeries_sigma3_at_87_20000
  have hx : (-240 : ℝ) < -kappaA (1 / 25) (87 / 20000) * oneSeq ℝ (n - 1) := by
    have h1 := oneSeq_le_one (n - 1)
    rw [hA.2.2.1]
    linarith
  have hR : ENNReal.ofReal (87 / 20000) < gOneRadius (fun k ↦ (sigma3Seq ℝ k : ℂ)) := by
    rw [sigma3Seq_real_to_complex]
    exact ofReal_lt_gOneRadius_sigma3 (by norm_num)
  have hG : gOneSeries (fun k ↦ (sigma3Seq ℝ k : ℂ)) (87 / 20000) ≤ 1 / 25 := by
    rw [sigma3Seq_real_to_complex]
    exact hA.2.1.le
  have hs := eval_attachedPoly_real_sign_A (g := sigma3Seq ℝ) (h := oneSeq ℝ)
    (ε := 1 / 25) (T := 87 / 20000) (sigma3Seq_one ℝ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
    (by norm_num) (by norm_num) (by norm_num) hR hG n hx
  rwa [attachedPoly_sigma3_oneSeq_eval_neg240_R] at hs

/-- Strict alternating sign `0 < (-1)^n * βₙ` for all `n : ℕ` (over `ℤ`). -/
theorem eisenstein4RecipCoeff_sign_int (n : ℕ) :
    0 < (-1 : ℤ) ^ n * eisenstein4RecipCoeff n := by
  have h := eisenstein4RecipCoeff_sign n
  exact_mod_cast h

/-- Counterexample at `n = 2` to the literal unpaired inequality
`|βₙ - β₁| |β_{n-1}| < (1 / 25) |β₁ β_{n-1}|`. -/
theorem eisenstein4_L665_literal_counterexample :
    ¬ (|(eisenstein4RecipCoeff 2 : ℝ) - (eisenstein4RecipCoeff 1 : ℝ)| *
          |(eisenstein4RecipCoeff 1 : ℝ)| <
        (1 / 25 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff 1 : ℝ)|) := by
  rw [eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_one]
  norm_num

/-- Counterexample at `n = 2` to the literal inequality
`|βₙ - (β₁ + 9)| < (1 / 982) |β₁ β_{n-1}|`. -/
theorem eisenstein4_L667_literal_counterexample :
    ¬ (|(eisenstein4RecipCoeff 2 : ℝ) - ((eisenstein4RecipCoeff 1 : ℝ) + 9)| <
        (1 / 982 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff 1 : ℝ)|) := by
  rw [eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_one]
  norm_num

/-- Counterexample at `n = 1` showing the repaired shifted remainder inequality requires `2 ≤ n`. -/
theorem eisenstein4_L667_repaired_at_one_counterexample :
    ¬ (|(eisenstein4RecipCoeff 1 : ℝ) -
          ((eisenstein4RecipCoeff 1 : ℝ) + 9) * (eisenstein4RecipCoeff 0 : ℝ)| <
        (1 / 982 : ℝ) * |(eisenstein4RecipCoeff 1 : ℝ) * (eisenstein4RecipCoeff 0 : ℝ)|) := by
  rw [eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_zero]
  norm_num

/-- Counterexample at `n = 1` showing the shifted upper bound requires `2 ≤ n`. -/
theorem eisenstein4_L668_at_one_counterexample :
    ¬ (|(eisenstein4RecipCoeff 1 : ℝ)| <
        |231 - (1 / 982 : ℝ) * (eisenstein4RecipCoeff 1 : ℝ)| *
          |(eisenstein4RecipCoeff 0 : ℝ)|) := by
  rw [eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_zero]
  norm_num

end RecipCoeffProperties

end Papers.arxiv_2101_04654
