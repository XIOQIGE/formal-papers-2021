module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "The gamma function and a
   certain sequence of differences", arXiv:2106.01983 (v1), https://arxiv.org/abs/2106.01983.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Factorial Roots, Gamma-Root Differences, and Series Machinery

This module formalizes the introductory sequence definitions and the analytic series machinery of
David E. Radford, *The gamma function and a certain sequence of differences* (`arXiv:2106.01983v1`),
under standard Lean axioms.

For $a > 1$, we construct the least positive integer $n_a$ satisfying $a^n \le n!$, prove its
characterization as the unique integer $n \ge 2$ with $a \in (\sqrt[n-1]{(n-1)!}, \sqrt[n]{n!}]$,
and introduce the interval-length sequence $\sigma_n = \sqrt[n+1]{(n+1)!} - \sqrt[n]{n!}$. On
$(0, \infty)$, we define $f(x) = \frac{\ln \Gamma(x + 1)}{x}$ and $G(x) = \Gamma(x + 1)^{1/x} =
e^{f(x)}$, establish their $C^\infty$ smoothness, connect $\sigma_n$ to $G'(x)$ via the Mean Value
Theorem, and derive the Weierstrass and Hurwitz series representations, integral-test bounds, and
asymptotic limits for $f$, $x f'$, $x^2 f''$, and $g(x) = \sum_{n=1}^\infty \frac{x}{(x + n)^2}$.

## Main declarations

* `Papers.arxiv_2106_01983.factorialRoot`: $\sqrt[n]{n!} = (n!)^{1/n}$, with
  `strictMonoOn_factorialRoot` on $[1, \infty)$.
* `Papers.arxiv_2106_01983.minFactorialGePow`: the smallest $n \ge 1$ with $a^n \le n!$, together
  with `eq_minFactorialGePow_iff`, `existsUnique_two_le_mem_Ioc_factorialRoot`, and benchmark
  values `minFactorialGePow_one` and `minFactorialGePow_two`.
* `Papers.arxiv_2106_01983.sigmaSeq`: $\sigma_n = ((n + 1)!)^{1/(n + 1)} - (n!)^{1/n}$ and
  `sigmaSeq_pos`.
* `Papers.arxiv_2106_01983.logGammaDiv`, `Papers.arxiv_2106_01983.gammaRoot`:
  $f(x) = \frac{\ln \Gamma(x + 1)}{x}$ and $G(x) = \Gamma(x + 1)^{1/x}$, with $C^\infty$ regularity
  on $(0, \infty)$, `deriv_gammaRoot`, `deriv2_gammaRoot`, and
  `exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot`.
* `Papers.arxiv_2106_01983.hasSum_weierstrass_log_Gamma`, `log_Gamma_eq_tsum`,
  `logGammaDiv_eq_tsum`, `deriv_log_Gamma_eq_tsum`, `mul_deriv_logGammaDiv_eq_tsum`: infinite
  series expansions for $\ln \Gamma(x)$, $f(x)$, $(\ln \Gamma)'(x)$, and $x f'(x)$ on $(0, \infty)$.
* `Papers.arxiv_2106_01983.trigammaTail`: $g(x) = \sum_{n=1}^\infty \frac{x}{(x + n)^2}$, sign
  criterion `deriv2_gammaRoot_neg_iff` for $G''(x) < 0$, strict integral-test bounds
  `div_add_one_lt_trigammaTail` and `trigammaTail_lt_one_sub_inv_sq`, `tendsto_trigammaTail`, and
  `trigammaTail_natCast`.
* `Papers.arxiv_2106_01983.sq_mul_deriv2_logGammaDiv_eq_tsum`, `deriv2_logGammaDiv_neg`,
  `tendsto_sq_mul_deriv2_logGammaDiv`, `strictConvexOn_neg_logGammaDiv`, `convexOn_neg_logGammaDiv`,
  `better_log_lower_lt_log_one_add`, and `neg_half_mul_deriv2_lt_deriv_logGammaDiv`: series and
  integral-test analysis of $x^2 f''(x)$, convexity of $-f$, and refined logarithmic lower bound.

## Source correspondence

* `` (Section 0, lines 45–50): `factorialRoot`, `strictMonoOn_factorialRoot`,
  `exists_pos_pow_le_factorial`, `minFactorialGePow`, `two_le_minFactorialGePow`,
  `mem_Ioc_factorialRoot_minFactorialGePow`, `eq_minFactorialGePow_iff`,
  `existsUnique_two_le_mem_Ioc_factorialRoot`, `minFactorialGePow_two`, `sigmaSeq`, `sigmaSeq_pos`.
* `` (Section 1, lines 61–70) & ``:
  `Gamma_natCast_eq_factorial`, `Gamma_natCast_add_one_eq_factorial`, `logGammaDiv`, `gammaRoot`,
  `gammaRoot_eq_exp_logGammaDiv`, `contDiffOn_logGammaDiv_Ioi`, `contDiffOn_gammaRoot_Ioi`,
  `sigmaSeq_eq_gammaRoot_sub`, `exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot`.
* `` & `` (lines 71–78): `deriv_gammaRoot`,
  `deriv2_gammaRoot`, `deriv2_gammaRoot_neg_iff_deriv2_logGammaDiv`.
* `` & series for $\ln \Gamma$, $f$, $(\ln \Gamma)'$ (lines 79–95):
  `mul_logGammaDiv_eq`, `summable_weierstrass_log_Gamma_term`, `hasSum_weierstrass_log_Gamma`,
  `log_Gamma_eq_tsum`, `hasSum_logGammaDiv`, `logGammaDiv_eq_tsum`,
  `deriv_log_Gamma_eq_digamma`, `hasSum_deriv_log_Gamma`, `deriv_log_Gamma_eq_tsum`.
* `` & `` (lines 96–104): `mul_deriv_logGammaDiv_eq`,
  `mul_deriv_logGammaDiv_eq_digamma`, `mul_deriv_logGammaDiv_eq_digamma_add_one`,
  `summable_mul_deriv_logGammaDiv_term`, `hasSum_mul_deriv_logGammaDiv`,
  `mul_deriv_logGammaDiv_eq_tsum`, `div_one_add_lt_log_one_add`, `log_one_add_lt`,
  `mul_deriv_logGammaDiv_pos`, `deriv_logGammaDiv_pos`.
* `` & `` (lines 103–110): `mul_deriv2_logGammaDiv_eq`,
  `hasSum_deriv2_log_Gamma`, `trigammaTail`, `sq_mul_deriv2_add_sq_deriv_logGammaDiv`,
  `trigammaTail_eq_sq_mul_deriv2_add`, `deriv2_gammaRoot_neg_iff`.
* `` & `` (lines 111–126):
  `hasSum_sq_mul_deriv2_logGammaDiv`, `sq_mul_deriv2_logGammaDiv_eq_tsum`,
  `strictAntiOn_deriv2_logGammaDiv_kernel`, `deriv2_logGammaDiv_kernel_pos`,
  `integrableOn_deriv2_logGammaDiv_kernel`, `integral_deriv2_logGammaDiv_kernel`,
  `sq_mul_deriv2_logGammaDiv_neg`, `deriv2_logGammaDiv_neg`, `tendsto_sq_mul_deriv2_logGammaDiv`,
  `strictConvexOn_neg_logGammaDiv`, `convexOn_neg_logGammaDiv`,
  `div_one_add_lt_better_log_lower`, `better_log_lower_lt_log_one_add`,
  `neg_half_mul_deriv2_lt_deriv_logGammaDiv`.
* `` & `` (lines 127–138): `strictAntiOn_trigammaTail_kernel`,
  `integrableOn_trigammaTail_kernel`, `integral_trigammaTail_kernel`,
  `div_add_one_lt_trigammaTail`, `trigammaTail_lt_one_sub_inv_sq`, `tendsto_trigammaTail`,
  `trigammaTail_natCast`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2106_01983

/-! ### Factorial roots, minimal factorial threshold, and the sequence $\sigma_n$ -/

/-- The $n$-th root of $n!$, defined as $(n!)^{1/n}$ on $\mathbb{N}$. -/
def factorialRoot (n : ℕ) : ℝ := (n.factorial : ℝ) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `factorialRoot`. -/
theorem factorialRoot_def (n : ℕ) : factorialRoot n = (n.factorial : ℝ) ^ (1 / (n : ℝ)) := (rfl)

/-- At $n = 1$, $\sqrt[1]{1!} = 1$. -/
@[simp, grind =]
theorem factorialRoot_one : factorialRoot 1 = 1 := by simp [factorialRoot_def]

private theorem factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private theorem factorial_pow_succ_lt_succ_factorial_pow {n : ℕ} (hn : 1 ≤ n) :
    n.factorial ^ (n + 1) < (n + 1).factorial ^ n := by
  have hlt : n.factorial < (n + 1) ^ n :=
    (factorial_le_pow n).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega))
  calc
    n.factorial ^ (n + 1) = n.factorial ^ n * n.factorial := pow_succ n.factorial n
    _ < n.factorial ^ n * (n + 1) ^ n :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos n.factorial_pos)
    _ = (n + 1).factorial ^ n := by rw [Nat.factorial_succ, mul_pow, mul_comm]

private theorem factorialRoot_pow_self {n : ℕ} (hn : 1 ≤ n) :
    factorialRoot n ^ n = (n.factorial : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [factorialRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hn0, Real.rpow_one]

private theorem factorialRoot_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    factorialRoot n < factorialRoot (n + 1) := by
  have hnn_n : 0 ≤ factorialRoot n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnn_s : 0 ≤ factorialRoot (n + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (pow_lt_pow_iff_left₀ hnn_n hnn_s (by positivity : n * (n + 1) ≠ 0)).mp ?_
  rw [pow_mul, factorialRoot_pow_self hn, mul_comm n (n + 1), pow_mul,
    factorialRoot_pow_self (by omega : 1 ≤ n + 1)]
  exact_mod_cast factorial_pow_succ_lt_succ_factorial_pow hn

/-- The sequence $n \mapsto (n!)^{1/n}$ is strictly increasing for $n \ge 1$. -/
theorem strictMonoOn_factorialRoot : StrictMonoOn factorialRoot (Set.Ici 1) := by
  intro a ha b _ hab
  induction hab with
  | refl => exact factorialRoot_lt_succ ha
  | step hle ih =>
    have hm : 1 ≤ _ := le_trans ha (Nat.le_of_succ_le hle)
    exact (ih hm).trans (factorialRoot_lt_succ hm)

/-- For every $n \ge 1$, $1 \le (n!)^{1/n}$. -/
theorem one_le_factorialRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ factorialRoot n := by
  simpa only [factorialRoot_one] using
    strictMonoOn_factorialRoot.monotoneOn Set.self_mem_Ici hn hn

/-- For every $n \ge 1$, $(n!)^{1/n} > 0$. -/
theorem factorialRoot_pos {n : ℕ} (hn : 1 ≤ n) : 0 < factorialRoot n :=
  zero_lt_one.trans_le (one_le_factorialRoot hn)

private theorem le_factorialRoot_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a ≤ factorialRoot n ↔ a ^ n ≤ (n.factorial : ℝ) := by
  rw [← factorialRoot_pow_self hn]
  exact (pow_le_pow_iff_left₀ ha (factorialRoot_pos hn).le (by omega : n ≠ 0)).symm

private theorem factorialRoot_lt_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    factorialRoot n < a ↔ (n.factorial : ℝ) < a ^ n := by
  rw [← not_le, le_factorialRoot_iff ha hn, not_le]

/-- For every real number $a$, there exists an integer $n \ge 1$ such that $a^n \le n!$. -/
theorem exists_pos_pow_le_factorial (a : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ a ^ n ≤ (n.factorial : ℝ) := by
  rcases le_or_gt a 1 with ha | ha
  · exact ⟨1, le_rfl, by simpa using ha⟩
  · have htend := (Real.summable_pow_div_factorial a).tendsto_atTop_zero
    obtain ⟨n, hn1, hlt⟩ :=
      ((eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds zero_lt_one))).exists
    exact ⟨n, hn1, ((div_lt_one (Nat.cast_pos.mpr n.factorial_pos)).mp hlt).le⟩

/-- The smallest positive integer $n \ge 1$ satisfying $a^n \le n!$. -/
def minFactorialGePow (a : ℝ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_pos_pow_le_factorial a)

/-- Definitional unfolding of `minFactorialGePow`. -/
theorem minFactorialGePow_def (a : ℝ) :
    minFactorialGePow a =
      @Nat.find _ (Classical.decPred _) (exists_pos_pow_le_factorial a) := (rfl)

/-- `minFactorialGePow a` is a positive integer satisfying $a^{n_a} \le n_a!$. -/
theorem minFactorialGePow_spec (a : ℝ) :
    1 ≤ minFactorialGePow a ∧
      a ^ minFactorialGePow a ≤ ((minFactorialGePow a).factorial : ℝ) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_pos_pow_le_factorial a)

/-- Minimality of `minFactorialGePow a` among positive integers $n \ge 1$ with $a^n \le n!$. -/
theorem minFactorialGePow_le {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ (n.factorial : ℝ)) :
    minFactorialGePow a ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) (exists_pos_pow_le_factorial a) n ⟨hn, h⟩

private theorem factorial_lt_pow_of_lt_minFactorialGePow {a : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < minFactorialGePow a) : (m.factorial : ℝ) < a ^ m := by
  have hnot := @Nat.find_min _ (Classical.decPred _) (exists_pos_pow_le_factorial a) m hm
  push Not at hnot
  exact hnot hm1

/-- At $a = 1$, the minimal positive integer $n$ with $1^n \le n!$ is $1$. -/
@[simp, grind =]
theorem minFactorialGePow_one : minFactorialGePow 1 = 1 :=
  le_antisymm (minFactorialGePow_le le_rfl (by norm_num)) (minFactorialGePow_spec 1).1

/-- For $a > 1$, the minimal positive integer $n_a$ satisfying $a^n \le n!$ satisfies $2 \le n_a$.
-/
theorem two_le_minFactorialGePow {a : ℝ} (ha : 1 < a) : 2 ≤ minFactorialGePow a := by
  obtain ⟨h1, hpow⟩ := minFactorialGePow_spec a
  by_contra hlt
  have heq : minFactorialGePow a = 1 := by omega
  rw [heq] at hpow
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow
  linarith

/-- For $a > 1$, $a$ lies in $(\sqrt[n_a - 1]{(n_a - 1)!}, \sqrt[n_a]{n_a!}]$. -/
theorem mem_Ioc_factorialRoot_minFactorialGePow {a : ℝ} (ha : 1 < a) :
    a ∈ Set.Ioc (factorialRoot (minFactorialGePow a - 1))
      (factorialRoot (minFactorialGePow a)) := by
  have h2 : 2 ≤ minFactorialGePow a := two_le_minFactorialGePow ha
  have ha0 : 0 ≤ a := by linarith
  refine ⟨(factorialRoot_lt_iff ha0 (by omega)).mpr
    (factorial_lt_pow_of_lt_minFactorialGePow (by omega) (by omega)),
    (le_factorialRoot_iff ha0 (by omega)).mpr (minFactorialGePow_spec a).2⟩

/-- Characterization of `minFactorialGePow a` for $a > 1$: $n = n_a$ if and only if $n \ge 2$ and
$a \in (\sqrt[n-1]{(n-1)!}, \sqrt[n]{n!}]$. -/
theorem eq_minFactorialGePow_iff {a : ℝ} (ha : 1 < a) (n : ℕ) :
    n = minFactorialGePow a ↔
      2 ≤ n ∧ a ∈ Set.Ioc (factorialRoot (n - 1)) (factorialRoot n) := by
  refine ⟨fun h ↦ h ▸ ⟨two_le_minFactorialGePow ha, mem_Ioc_factorialRoot_minFactorialGePow ha⟩,
    ?_⟩
  rintro ⟨hn2, hgt, hle⟩
  have hm2 : 2 ≤ minFactorialGePow a := two_le_minFactorialGePow ha
  obtain ⟨hm_gt, hm_le⟩ := mem_Ioc_factorialRoot_minFactorialGePow ha
  rcases lt_trichotomy n (minFactorialGePow a) with hlt | heq | hgt_n
  · linarith [strictMonoOn_factorialRoot.monotoneOn (by change 1 ≤ n; omega)
      (by change 1 ≤ minFactorialGePow a - 1; omega) (by omega : n ≤ minFactorialGePow a - 1)]
  · exact heq
  · linarith [strictMonoOn_factorialRoot.monotoneOn (by change 1 ≤ minFactorialGePow a; omega)
      (by change 1 ≤ n - 1; omega) (by omega : minFactorialGePow a ≤ n - 1)]

/-- For every $a > 1$, there exists a unique integer $n \ge 2$ such that
$a \in (\sqrt[n-1]{(n-1)!}, \sqrt[n]{n!}]$. -/
theorem existsUnique_two_le_mem_Ioc_factorialRoot {a : ℝ} (ha : 1 < a) :
    ∃! n : ℕ, 2 ≤ n ∧ a ∈ Set.Ioc (factorialRoot (n - 1)) (factorialRoot n) :=
  ⟨minFactorialGePow a, (eq_minFactorialGePow_iff ha _).mp rfl,
    fun n hn ↦ (eq_minFactorialGePow_iff ha n).mpr hn⟩

/-- Benchmark value: at $a = 2$, the smallest positive integer $n$ with $2^n \le n!$ is $4$. -/
@[simp, grind =]
theorem minFactorialGePow_two : minFactorialGePow 2 = 4 := by
  symm
  rw [eq_minFactorialGePow_iff one_lt_two]
  refine ⟨by omega, ?_, ?_⟩
  · rw [factorialRoot_lt_iff (by norm_num : (0 : ℝ) ≤ 2) (by omega : 1 ≤ 4 - 1)]
    norm_num [Nat.factorial]
  · rw [le_factorialRoot_iff (by norm_num : (0 : ℝ) ≤ 2) (by omega : 1 ≤ 4)]
    norm_num [Nat.factorial]

/-- The sequence of interval lengths $\sigma_n = ((n + 1)!)^{1/(n + 1)} - (n!)^{1/n}$. -/
def sigmaSeq (n : ℕ) : ℝ :=
  ((n + 1).factorial : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) - (n.factorial : ℝ) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `sigmaSeq`. -/
theorem sigmaSeq_def (n : ℕ) :
    sigmaSeq n =
      ((n + 1).factorial : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) - (n.factorial : ℝ) ^ (1 / (n : ℝ)) :=
  (rfl)

/-- `sigmaSeq n` is the forward difference `factorialRoot (n + 1) - factorialRoot n`. -/
theorem sigmaSeq_eq_factorialRoot_sub (n : ℕ) :
    sigmaSeq n = factorialRoot (n + 1) - factorialRoot n := (rfl)

/-- Every difference $\sigma_n$ with $n \ge 1$ is strictly positive. -/
theorem sigmaSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaSeq n := by
  rw [sigmaSeq_eq_factorialRoot_sub, sub_pos]
  exact strictMonoOn_factorialRoot hn (by change 1 ≤ n + 1; omega) (Nat.lt_succ_self n)

/-! ### The functions $f(x) = \frac{\ln \Gamma(x + 1)}{x}$ and $G(x) = \Gamma(x + 1)^{1/x}$ -/

/-- For every integer $n \ge 1$, $\Gamma(n) = (n - 1)!$. -/
theorem Gamma_natCast_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  push_cast
  simpa using Real.Gamma_nat_eq_factorial k

/-- For every natural number $n$, $\Gamma(n + 1) = n!$. -/
theorem Gamma_natCast_add_one_eq_factorial (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) :=
  Real.Gamma_nat_eq_factorial n

/-- The normalized logarithmic Gamma quotient $f(x) = \frac{\ln \Gamma(x + 1)}{x}$. -/
def logGammaDiv (x : ℝ) : ℝ := Real.log (Real.Gamma (x + 1)) / x

/-- Definitional unfolding of `logGammaDiv`. -/
theorem logGammaDiv_def (x : ℝ) : logGammaDiv x = Real.log (Real.Gamma (x + 1)) / x := (rfl)

/-- At $x = 1$, $f(1) = \ln \Gamma(2) / 1 = 0$. -/
@[simp, grind =]
theorem logGammaDiv_one : logGammaDiv 1 = 0 := by
  rw [logGammaDiv_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.log_one, zero_div]

/-- The continuous interpolation $G(x) = \Gamma(x + 1)^{1/x}$ of $\sqrt[n]{n!}$. -/
def gammaRoot (x : ℝ) : ℝ := Real.Gamma (x + 1) ^ (1 / x)

/-- Definitional unfolding of `gammaRoot`. -/
theorem gammaRoot_def (x : ℝ) : gammaRoot x = Real.Gamma (x + 1) ^ (1 / x) := (rfl)

/-- At $x = 1$, $G(1) = \Gamma(2)^1 = 1$. -/
@[simp, grind =]
theorem gammaRoot_one : gammaRoot 1 = 1 := by
  rw [gammaRoot_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.one_rpow]

/-- For $x > 0$, $G(x) = e^{f(x)}$. -/
theorem gammaRoot_eq_exp_logGammaDiv {x : ℝ} (hx : 0 < x) :
    gammaRoot x = Real.exp (logGammaDiv x) := by
  rw [gammaRoot_def, logGammaDiv_def,
    Real.rpow_def_of_pos (Real.Gamma_pos_of_pos (by linarith : 0 < x + 1))]
  congr 1; ring

/-- For $x > 0$, $G(x) > 0$. -/
theorem gammaRoot_pos {x : ℝ} (hx : 0 < x) : 0 < gammaRoot x := by
  rw [gammaRoot_eq_exp_logGammaDiv hx]
  exact Real.exp_pos _

/-- At every natural number $n$, $G(n) = (n!)^{1/n}$. -/
theorem gammaRoot_natCast_eq_rpow (n : ℕ) :
    gammaRoot (n : ℝ) = (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
  rw [gammaRoot_def, Real.Gamma_nat_eq_factorial]

/-- For every integer $n \ge 1$, $G(n) = \sqrt[n]{n!}$. -/
theorem gammaRoot_natCast {n : ℕ} (hn : 1 ≤ n) : gammaRoot (n : ℝ) = factorialRoot n := by
  rw [gammaRoot_eq_exp_logGammaDiv (Nat.cast_pos.mpr hn), logGammaDiv_def,
    Real.Gamma_nat_eq_factorial, factorialRoot_def,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr n.factorial_pos)]
  congr 1; ring

/-! ### Smoothness on $(0, \infty)$ and Mean Value Theorem representation -/

private theorem contDiffAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.log (Real.Gamma y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (TauCeti.logGamma (y : ℂ)).re) x :=
    (TauCeti.analyticOnNhd_logGamma (x : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hx)).contDiffAt.real_of_complex
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [TauCeti.logGamma_ofReal hy, Complex.ofReal_re]

private theorem contDiffAt_logGammaDiv {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ logGammaDiv x := by
  have hshift : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.log (Real.Gamma (y + 1))) x :=
    (contDiffAt_log_Gamma (by linarith : 0 < x + 1)).comp x (contDiffAt_id.add contDiffAt_const)
  exact (hshift.div contDiffAt_id hx.ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- The function $f(x) = \frac{\ln \Gamma(x + 1)}{x}$ is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_logGammaDiv_Ioi : ContDiffOn ℝ ∞ logGammaDiv (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_logGammaDiv hx).contDiffWithinAt

private theorem contDiffAt_gammaRoot {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ gammaRoot x := by
  have hexp : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.exp (logGammaDiv y)) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_logGammaDiv hx)
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact gammaRoot_eq_exp_logGammaDiv hy

/-- The function $G(x) = \Gamma(x + 1)^{1/x}$ is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_gammaRoot_Ioi : ContDiffOn ℝ ∞ gammaRoot (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_gammaRoot hx).contDiffWithinAt

/-- `logGammaDiv` is differentiable at every $x > 0$. -/
theorem differentiableAt_logGammaDiv {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ logGammaDiv x :=
  (contDiffAt_logGammaDiv hx).differentiableAt (by simp)

/-- The first derivative `deriv logGammaDiv` is differentiable at every $x > 0$. -/
theorem differentiableAt_deriv_logGammaDiv {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv logGammaDiv) x := by
  have hd : ContDiffOn ℝ ∞ (deriv logGammaDiv) (Set.Ioi 0) :=
    contDiffOn_logGammaDiv_Ioi.deriv_of_isOpen isOpen_Ioi (by simp)
  exact (hd x hx).differentiableWithinAt (by simp) |>.differentiableAt (Ioi_mem_nhds hx)

/-- `gammaRoot` is differentiable at every $x > 0$. -/
theorem differentiableAt_gammaRoot {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ gammaRoot x :=
  (contDiffAt_gammaRoot hx).differentiableAt (by simp)

/-- The first derivative `deriv gammaRoot` is differentiable at every $x > 0$. -/
theorem differentiableAt_deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv gammaRoot) x := by
  have hd : ContDiffOn ℝ ∞ (deriv gammaRoot) (Set.Ioi 0) :=
    contDiffOn_gammaRoot_Ioi.deriv_of_isOpen isOpen_Ioi (by simp)
  exact (hd x hx).differentiableWithinAt (by simp) |>.differentiableAt (Ioi_mem_nhds hx)

/-- For $n \ge 1$, $\sigma_n = G(n + 1) - G(n)$ in cast form. -/
theorem sigmaSeq_eq_gammaRoot_natCast_sub {n : ℕ} (hn : 1 ≤ n) :
    sigmaSeq n = gammaRoot ((n + 1 : ℕ) : ℝ) - gammaRoot (n : ℝ) := by
  rw [sigmaSeq_eq_factorialRoot_sub, gammaRoot_natCast hn,
    gammaRoot_natCast (by omega : 1 ≤ n + 1)]

/-- For $n \ge 1$, $\sigma_n = G(n + 1) - G(n)$. -/
theorem sigmaSeq_eq_gammaRoot_sub {n : ℕ} (hn : 1 ≤ n) :
    sigmaSeq n = gammaRoot ((n : ℝ) + 1) - gammaRoot (n : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one] using sigmaSeq_eq_gammaRoot_natCast_sub hn

/-- Mean Value Theorem representation of $\sigma_n$: for every $n \ge 1$, there exists
$x \in (n, n + 1)$ such that $\sigma_n = G'(x)$. -/
theorem exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), sigmaSeq n = deriv gammaRoot x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcont : ContinuousOn gammaRoot (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    contDiffOn_gammaRoot_Ioi.continuousOn.mono fun _ hy ↦ hn_pos.trans_le hy.1
  have hdiff : DifferentiableOn ℝ gammaRoot (Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :=
    fun _ hy ↦ (differentiableAt_gammaRoot (hn_pos.trans hy.1)).differentiableWithinAt
  obtain ⟨x, hx, hslope⟩ :=
    exists_deriv_eq_slope gammaRoot (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hdiff
  refine ⟨x, hx, ?_⟩
  rw [sigmaSeq_eq_gammaRoot_sub hn]
  rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one] at hslope
  exact hslope.symm

/-! ### Derivatives of $G(x) = e^{f(x)}$ and reduction of $G''(x) < 0$ -/

private theorem hasDerivAt_gammaRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaRoot (deriv logGammaDiv x * gammaRoot x) x := by
  refine ((differentiableAt_logGammaDiv hx).hasDerivAt.exp).congr_of_eventuallyEq ?_
    |>.congr_deriv (by rw [← gammaRoot_eq_exp_logGammaDiv hx, mul_comm])
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact gammaRoot_eq_exp_logGammaDiv hy

/-- First derivative formula $G'(x) = f'(x) G(x)$ for $x > 0$. -/
theorem deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    deriv gammaRoot x = deriv logGammaDiv x * gammaRoot x :=
  (hasDerivAt_gammaRoot hx).deriv

/-- Second derivative formula $G''(x) = (f''(x) + f'(x)^2) G(x)$ for $x > 0$. -/
theorem deriv2_gammaRoot {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x =
      (deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2) * gammaRoot x := by
  have hd : HasDerivAt (deriv gammaRoot)
      (deriv (deriv logGammaDiv) x * gammaRoot x +
        deriv logGammaDiv x * (deriv logGammaDiv x * gammaRoot x)) x := by
    refine ((differentiableAt_deriv_logGammaDiv hx).hasDerivAt.mul
      (hasDerivAt_gammaRoot hx)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_gammaRoot hy
  rw [hd.deriv]; ring

/-- For $x > 0$, $G''(x) < 0$ holds if and only if $f''(x) + f'(x)^2 < 0$. -/
theorem deriv2_gammaRoot_neg_iff_deriv2_logGammaDiv {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x < 0 ↔
      deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2 < 0 := by
  rw [deriv2_gammaRoot hx, mul_neg_iff]
  have hG : 0 < gammaRoot x := gammaRoot_pos hx
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.left, fun h ↦ Or.inr ⟨h, hG⟩⟩

/-! ### Functional relation for $x f(x)$, logarithmic bounds, and Weierstrass series -/

/-- Functional relation $x f(x) = \ln x + \ln \Gamma(x)$ for $x > 0$. -/
theorem mul_logGammaDiv_eq {x : ℝ} (hx : 0 < x) :
    x * logGammaDiv x = Real.log x + Real.log (Real.Gamma x) := by
  rw [logGammaDiv_def, mul_div_cancel₀ _ hx.ne', Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

/-- Standard strict upper bound $\ln(1 + a) < a$ for $a > 0$. -/
theorem log_one_add_lt {a : ℝ} (ha : 0 < a) : Real.log (1 + a) < a := by
  linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + a) (by linarith : 1 + a ≠ 1)]

/-- Standard strict lower bound $\frac{a}{1 + a} < \ln(1 + a)$ for $a > 0$. -/
theorem div_one_add_lt_log_one_add {a : ℝ} (ha : 0 < a) :
    a / (1 + a) < Real.log (1 + a) := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + a))
    (inv_ne_one.mpr (by linarith : 1 + a ≠ 1))
  rw [Real.log_inv] at h
  have halg : (1 + a)⁻¹ - 1 = -(a / (1 + a)) := by field_simp [show 1 + a ≠ 0 by linarith]; ring
  linarith

/-- On $(0, \infty)$, the derivative of $\ln \circ \Gamma$ coincides with `Real.digamma`. -/
theorem deriv_log_Gamma_eq_digamma {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x = Real.digamma x :=
  (Real.digamma_eq_deriv_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).symm

/-- Paired partial-fraction `HasSum` for $(\ln \Gamma)'(x) + \gamma + \frac{1}{x}$ on $(0, \infty)$.
-/
theorem hasSum_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (x + ((n : ℝ) + 1)))
      (deriv (Real.log ∘ Real.Gamma) x + Real.eulerMascheroniConstant + 1 / x) := by
  have hnonpole (m : ℕ) : ((x : ℂ) + 1) ≠ -(m : ℂ) := fun hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries ((x : ℂ) + 1)).hasSum
  have hval : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((x : ℂ) + 1) + (n : ℂ)))).re =
      deriv (Real.log ∘ Real.Gamma) x + Real.eulerMascheroniConstant + 1 / x := by
    have hg := Complex.digamma_eq_gaussSeries hnonpole
    have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((x : ℂ) + 1) + (n : ℂ))) =
        Complex.digamma ((x + 1 : ℝ) : ℂ) + Real.eulerMascheroniConstant := by
      push_cast; linear_combination -hg
    rw [htsum, Complex.digamma_ofReal, ← Complex.ofReal_add, Complex.ofReal_re,
      Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      deriv_log_Gamma_eq_digamma hx]
    ring
  rw [hval] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hcast : 1 / ((n : ℂ) + 1) - 1 / (((x : ℂ) + 1) + (n : ℂ)) =
      ((1 / ((n : ℝ) + 1) - 1 / (x + ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; congr 2; ring
  rw [hcast, Complex.ofReal_re]

/-- Series expansion for $(\ln \Gamma)'(x)$ on $(0, \infty)$. -/
theorem deriv_log_Gamma_eq_tsum {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x =
      -Real.eulerMascheroniConstant - 1 / x +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + ((n : ℝ) + 1))) := by
  linarith [(hasSum_deriv_log_Gamma hx).tsum_eq]

/-- Summability of $\sum_{n=1}^\infty \left(\frac{x}{n} - \ln\left(1 + \frac{x}{n}\right)\right)$
for $x > 0$. -/
theorem summable_weierstrass_log_Gamma_term {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ x / ((n : ℝ) + 1) - Real.log (1 + x / ((n : ℝ) + 1))) := by
  have hu : Summable (fun n : ℕ ↦ x ^ 2 / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left (x ^ 2)).congr
      fun n ↦ by push_cast; ring
  refine Summable.of_nonneg_of_le
    (fun n ↦ by linarith [log_one_add_lt (by positivity : 0 < x / ((n : ℝ) + 1))]) (fun n ↦ ?_) hu
  set a : ℝ := x / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  have hlow := div_one_add_lt_log_one_add ha
  have h2 : a - a / (1 + a) = a ^ 2 / (1 + a) := by
    field_simp [show 1 + a ≠ 0 by linarith]; ring
  have h3 : a ^ 2 / (1 + a) ≤ a ^ 2 := div_le_self (sq_nonneg a) (by linarith)
  linarith [div_pow x ((n : ℝ) + 1) 2]

private theorem hasDerivAt_weierstrass_term (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ z / ((n : ℝ) + 1) - Real.log (1 + z / ((n : ℝ) + 1)))
      (1 / ((n : ℝ) + 1) - 1 / (y + ((n : ℝ) + 1))) y := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlin : HasDerivAt (fun z : ℝ ↦ z / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) y := by
    simpa only [one_div] using (hasDerivAt_id' y).div_const ((n : ℝ) + 1)
  have hpos : 1 + y / ((n : ℝ) + 1) ≠ 0 := by positivity
  have hyn : y + ((n : ℝ) + 1) ≠ 0 := by positivity
  refine (hlin.sub ((hlin.const_add 1).log hpos)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  field_simp [hn1.ne', hyn, hpos]; ring

private theorem hasDerivAt_tsum_weierstrass {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun z : ℝ ↦ ∑' n : ℕ, (z / ((n : ℝ) + 1) - Real.log (1 + z / ((n : ℝ) + 1))))
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + ((n : ℝ) + 1)))) x := by
  let R : ℝ := max x 1 + 1
  have hxU : x ∈ Set.Ioo 0 R := ⟨hx, by dsimp [R]; linarith [le_max_left x 1]⟩
  have h1U : (1 : ℝ) ∈ Set.Ioo 0 R := ⟨zero_lt_one, by dsimp [R]; linarith [le_max_right x 1]⟩
  have hu : Summable (fun n : ℕ ↦ R / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left R).congr
      fun n ↦ by push_cast; ring
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 R).isPreconnected
    (fun n _ hy ↦ hasDerivAt_weierstrass_term n hy.1) (fun n y hy ↦ ?_) h1U
    (summable_weierstrass_log_Gamma_term zero_lt_one) hxU
  obtain ⟨hy_pos, hy_lt⟩ := hy
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hyn : 0 < y + ((n : ℝ) + 1) := by positivity
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn1 (by linarith))),
    div_sub_div _ _ hn1.ne' hyn.ne', show 1 * (y + ((n : ℝ) + 1)) - ((n : ℝ) + 1) * 1 = y by ring]
  exact div_le_div₀ (by linarith) hy_lt.le (by positivity) (by nlinarith)

private theorem tsum_weierstrass_one :
    (∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - Real.log (1 + 1 / ((n : ℝ) + 1)))) =
      Real.eulerMascheroniConstant := by
  have hsum_eq (N : ℕ) :
      (∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - Real.log (1 + 1 / ((n : ℝ) + 1)))) =
        Real.eulerMascheroniSeq N := by
    have hlog (n : ℕ) : Real.log (1 + 1 / ((n : ℝ) + 1)) =
        Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show 1 + 1 / ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) by
        push_cast; field_simp [hn1.ne']]
      exact Real.log_div (by positivity) hn1.ne'
    simp_rw [Finset.sum_sub_distrib, hlog]
    have htel := Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at htel
    rw [htel, Real.eulerMascheroniSeq, harmonic, Rat.cast_sum]
    exact congrArg (· - _) (Finset.sum_congr rfl fun n _ ↦ by push_cast; ring)
  exact tendsto_nhds_unique
    (summable_weierstrass_log_Gamma_term zero_lt_one).hasSum.tendsto_sum_nat
    (by simp_rw [hsum_eq]; exact Real.tendsto_eulerMascheroniSeq)

/-- Weierstrass `HasSum` expansion for $\ln \Gamma(x) + \gamma x + \ln x$ on $(0, \infty)$. -/
theorem hasSum_weierstrass_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ x / ((n : ℝ) + 1) - Real.log (1 + x / ((n : ℝ) + 1)))
      (Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * x + Real.log x) := by
  let H : ℝ → ℝ := fun y ↦ -Real.eulerMascheroniConstant * y - Real.log y +
    (∑' n : ℕ, (y / ((n : ℝ) + 1) - Real.log (1 + y / ((n : ℝ) + 1)))) - Real.log (Real.Gamma y)
  have hderiv0 {y : ℝ} (hy : 0 < y) : HasDerivAt H 0 y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -Real.eulerMascheroniConstant * z)
        (-Real.eulerMascheroniConstant) y := by
      simpa using (hasDerivAt_id' y).const_mul (-Real.eulerMascheroniConstant)
    have h2 : HasDerivAt Real.log (1 / y) y := by
      simpa only [one_div] using Real.hasDerivAt_log hy.ne'
    have h3 := hasDerivAt_tsum_weierstrass hy
    rw [(hasSum_deriv_log_Gamma hy).tsum_eq, deriv_log_Gamma_eq_digamma hy] at h3
    have h4 : HasDerivAt (fun z : ℝ ↦ Real.log (Real.Gamma z)) (Real.digamma y) y :=
      Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hconst {a b : ℝ} (ha : 0 < a) (hab : a < b) : H a = H b := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope H hab
      (fun _ hy ↦ (hderiv0 (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun _ hy ↦ (hderiv0 (ha.trans hy.1)).differentiableAt.differentiableWithinAt)
    rw [(hderiv0 (ha.trans hc.1)).deriv] at hslope
    have hzero : H b - H a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  have hHx : H x = H 1 := by
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact hconst hx hlt
    · rfl
    · exact (hconst zero_lt_one hgt).symm
  have hH1 : H 1 = 0 := by
    dsimp [H]; rw [tsum_weierstrass_one, Real.Gamma_one, Real.log_one]; ring
  have htsum : (∑' n : ℕ, (x / ((n : ℝ) + 1) - Real.log (1 + x / ((n : ℝ) + 1)))) =
      Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * x + Real.log x := by
    dsimp [H] at hHx; linarith
  rw [← htsum]
  exact (summable_weierstrass_log_Gamma_term hx).hasSum

/-- Weierstrass series formula for $\ln \Gamma(x)$ on $(0, \infty)$. -/
theorem log_Gamma_eq_tsum {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma x) =
      -Real.eulerMascheroniConstant * x - Real.log x +
        ∑' n : ℕ, (x / ((n : ℝ) + 1) - Real.log (1 + x / ((n : ℝ) + 1))) := by
  linarith [(hasSum_weierstrass_log_Gamma hx).tsum_eq]

/-- `HasSum` expansion for $f(x) + \gamma$ on $(0, \infty)$. -/
theorem hasSum_logGammaDiv {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / x * Real.log (1 + x / ((n : ℝ) + 1)))
      (logGammaDiv x + Real.eulerMascheroniConstant) := by
  have h := (hasSum_weierstrass_log_Gamma hx).mul_left (1 / x)
  have hsum : 1 / x * (Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * x + Real.log x) =
      logGammaDiv x + Real.eulerMascheroniConstant := by
    have hxf := mul_logGammaDiv_eq hx
    field_simp [hx.ne']; linarith
  rw [hsum] at h
  exact h.congr_fun fun n ↦ by field_simp [hx.ne', show ((n : ℝ) + 1) ≠ 0 by positivity]

/-- Infinite series representation for $f(x) = \frac{\ln \Gamma(x + 1)}{x}$ on $(0, \infty)$. -/
theorem logGammaDiv_eq_tsum {x : ℝ} (hx : 0 < x) :
    logGammaDiv x =
      -Real.eulerMascheroniConstant +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / x * Real.log (1 + x / ((n : ℝ) + 1))) := by
  linarith [(hasSum_logGammaDiv hx).tsum_eq]

/-! ### Identities and series for $x f'(x)$ -/

/-- Differential identity $x f'(x) = \frac{1}{x} + (\ln \Gamma)'(x) - f(x)$ for $x > 0$. -/
theorem mul_deriv_logGammaDiv_eq {x : ℝ} (hx : 0 < x) :
    x * deriv logGammaDiv x = 1 / x + deriv (Real.log ∘ Real.Gamma) x - logGammaDiv x := by
  have hev : (fun y : ℝ ↦ y * logGammaDiv y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Real.log y + Real.log (Real.Gamma y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact mul_logGammaDiv_eq hy
  have hlhs := (hasDerivAt_id' x).mul (differentiableAt_logGammaDiv hx).hasDerivAt
  have h1 : HasDerivAt Real.log (1 / x) x := by
    simpa only [one_div] using Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (Real.log ∘ Real.Gamma) (deriv (Real.log ∘ Real.Gamma) x) x := by
    rw [deriv_log_Gamma_eq_digamma hx]
    exact Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [(hlhs.congr_of_eventuallyEq hev.symm).unique (h1.add h2)]

/-- Digamma form $x f'(x) = \frac{1}{x} + \psi(x) - f(x)$ for $x > 0$. -/
theorem mul_deriv_logGammaDiv_eq_digamma {x : ℝ} (hx : 0 < x) :
    x * deriv logGammaDiv x = 1 / x + Real.digamma x - logGammaDiv x := by
  rw [mul_deriv_logGammaDiv_eq hx, deriv_log_Gamma_eq_digamma hx]

/-- Shifted digamma form $x f'(x) = \psi(x + 1) - f(x)$ for $x > 0$. -/
theorem mul_deriv_logGammaDiv_eq_digamma_add_one {x : ℝ} (hx : 0 < x) :
    x * deriv logGammaDiv x = Real.digamma (x + 1) - logGammaDiv x := by
  rw [mul_deriv_logGammaDiv_eq_digamma hx,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring

/-- `HasSum` expansion for $x f'(x)$ on $(0, \infty)$. -/
theorem hasSum_mul_deriv_logGammaDiv {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1)))
      (x * deriv logGammaDiv x) := by
  have h := (hasSum_deriv_log_Gamma hx).sub (hasSum_logGammaDiv hx)
  rw [show (deriv (Real.log ∘ Real.Gamma) x + Real.eulerMascheroniConstant + 1 / x) -
    (logGammaDiv x + Real.eulerMascheroniConstant) = x * deriv logGammaDiv x by
      rw [mul_deriv_logGammaDiv_eq hx]; ring] at h
  exact h.congr_fun fun _ ↦ by ring

/-- Summability of $\sum_{n=1}^\infty \left(\frac{1}{x}\ln\left(1 + \frac{x}{n}\right) -
\frac{1}{x + n}\right)$ for $x > 0$. -/
theorem summable_mul_deriv_logGammaDiv_term {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ 1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1))) :=
  (hasSum_mul_deriv_logGammaDiv hx).summable

/-- Infinite series formula for $x f'(x)$ on $(0, \infty)$. -/
theorem mul_deriv_logGammaDiv_eq_tsum {x : ℝ} (hx : 0 < x) :
    x * deriv logGammaDiv x =
      ∑' n : ℕ, (1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1))) :=
  (hasSum_mul_deriv_logGammaDiv hx).tsum_eq.symm

/-- For every $x > 0$, $x f'(x) > 0$. -/
theorem mul_deriv_logGammaDiv_pos {x : ℝ} (hx : 0 < x) : 0 < x * deriv logGammaDiv x := by
  have hterm (n : ℕ) :
      0 < 1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1)) := by
    set a : ℝ := x / ((n : ℝ) + 1)
    have hlow := div_one_add_lt_log_one_add (by positivity : 0 < a)
    have hid : 1 / x * (a / (1 + a)) = 1 / (x + ((n : ℝ) + 1)) := by
      dsimp [a]
      field_simp [hx.ne', show ((n : ℝ) + 1) ≠ 0 by positivity,
        show x + ((n : ℝ) + 1) ≠ 0 by positivity, show 1 + x / ((n : ℝ) + 1) ≠ 0 by positivity]
      ring
    rw [← hid, ← mul_sub]
    exact mul_pos (one_div_pos.mpr hx) (sub_pos.mpr hlow)
  exact hasSum_lt (f := fun _ ↦ (0 : ℝ)) (i := 0) (fun n ↦ (hterm n).le) (hterm 0)
    hasSum_zero (hasSum_mul_deriv_logGammaDiv hx)

/-- For every $x > 0$, $f'(x) > 0$. -/
theorem deriv_logGammaDiv_pos {x : ℝ} (hx : 0 < x) : 0 < deriv logGammaDiv x :=
  (mul_pos_iff_of_pos_left hx).mp (mul_deriv_logGammaDiv_pos hx)

/-! ### Second derivative identities, shifted trigamma series $g(x)$, and criterion for $G'' < 0$ -/

/-- On $(0, \infty)$, $(\ln \Gamma)''(x)$ equals `deriv Real.digamma x`. -/
theorem deriv2_log_Gamma_eq_deriv_digamma {x : ℝ} (hx : 0 < x) :
    deriv (deriv (Real.log ∘ Real.Gamma)) x = deriv Real.digamma x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact deriv_log_Gamma_eq_digamma hy

/-- On $(0, \infty)$, $(\ln \Gamma)''(x)$ equals `Real.polygamma 1 x`. -/
theorem deriv2_log_Gamma_eq_polygamma_one {x : ℝ} (hx : 0 < x) :
    deriv (deriv (Real.log ∘ Real.Gamma)) x = Real.polygamma 1 x := by
  rw [deriv2_log_Gamma_eq_deriv_digamma hx, ← Real.polygamma_one]

/-- Differential identity $x f''(x) = -\frac{1}{x^2} + (\ln \Gamma)''(x) - 2 f'(x)$ for $x > 0$. -/
theorem mul_deriv2_logGammaDiv_eq {x : ℝ} (hx : 0 < x) :
    x * deriv (deriv logGammaDiv) x =
      -1 / x ^ 2 + deriv (deriv (Real.log ∘ Real.Gamma)) x - 2 * deriv logGammaDiv x := by
  have hev : (fun y : ℝ ↦ y * deriv logGammaDiv y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ 1 / y + Real.digamma y - logGammaDiv y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact mul_deriv_logGammaDiv_eq_digamma hy
  have hlhs := (hasDerivAt_id' x).mul (differentiableAt_deriv_logGammaDiv hx).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / x ^ 2) x := by
    simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
  have h2 : HasDerivAt Real.digamma (deriv Real.digamma x) x := by
    simpa only [funext Real.polygamma_zero] using
      (Real.differentiableAt_polygamma 0
        (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).hasDerivAt
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique
    ((h1.add h2).sub (differentiableAt_logGammaDiv hx).hasDerivAt)
  rw [deriv2_log_Gamma_eq_deriv_digamma hx]
  linarith

/-- Hurwitz series `HasSum` for $(\ln \Gamma)''(x) = \sum_{n=0}^\infty \frac{1}{(x + n)^2}$ on
$(0, \infty)$. -/
theorem hasSum_deriv2_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / (x + (n : ℝ)) ^ 2) (deriv (deriv (Real.log ∘ Real.Gamma)) x) := by
  rw [deriv2_log_Gamma_eq_polygamma_one hx]
  exact (Real.hasSum_polygamma_of_pos (le_refl 1) hx).congr_fun fun _ ↦ by simp

/-- The shifted scaled trigamma series $g(x) = \sum_{n=1}^\infty \frac{x}{(x + n)^2}$. -/
def trigammaTail (x : ℝ) : ℝ := ∑' n : ℕ, x / (x + ((n : ℝ) + 1)) ^ 2

/-- Definitional unfolding of `trigammaTail`. -/
theorem trigammaTail_def (x : ℝ) :
    trigammaTail x = ∑' n : ℕ, x / (x + ((n : ℝ) + 1)) ^ 2 := (rfl)

private theorem hasSum_trigammaTail_mul_deriv_digamma {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ x / (x + ((n : ℝ) + 1)) ^ 2)
      (x * (deriv Real.digamma x - 1 / x ^ 2)) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv2_log_Gamma hx)
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
    deriv2_log_Gamma_eq_deriv_digamma hx] at hshift
  exact (hshift.mul_left x).congr_fun fun _ ↦ by rw [mul_one_div]

/-- Closed-form expression $g(x) = x (\psi'(x) - 1 / x^2)$ for $x > 0$. -/
theorem trigammaTail_eq_mul_deriv_digamma_sub {x : ℝ} (hx : 0 < x) :
    trigammaTail x = x * (deriv Real.digamma x - 1 / x ^ 2) :=
  (hasSum_trigammaTail_mul_deriv_digamma hx).tsum_eq

/-- `HasSum` for `trigammaTail x` on $(0, \infty)$. -/
theorem hasSum_trigammaTail {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ x / (x + ((n : ℝ) + 1)) ^ 2) (trigammaTail x) := by
  rw [trigammaTail_eq_mul_deriv_digamma_sub hx]
  exact hasSum_trigammaTail_mul_deriv_digamma hx

/-- Summability of $\sum_{n=1}^\infty \frac{x}{(x + n)^2}$ for $x > 0$. -/
theorem summable_trigammaTail_term {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ x / (x + ((n : ℝ) + 1)) ^ 2) :=
  (hasSum_trigammaTail hx).summable

/-- For every $x > 0$, $g(x) > 0$. -/
theorem trigammaTail_pos {x : ℝ} (hx : 0 < x) : 0 < trigammaTail x := by
  have hterm (n : ℕ) : 0 < x / (x + ((n : ℝ) + 1)) ^ 2 := by positivity
  exact hasSum_lt (f := fun _ ↦ (0 : ℝ)) (i := 0) (fun n ↦ (hterm n).le) (hterm 0)
    hasSum_zero (hasSum_trigammaTail hx)

/-- Identity $g(x) = x^2 f''(x) + 2 x f'(x)$ for $x > 0$. -/
theorem trigammaTail_eq_sq_mul_deriv2_add {x : ℝ} (hx : 0 < x) :
    trigammaTail x = x ^ 2 * deriv (deriv logGammaDiv) x + 2 * (x * deriv logGammaDiv x) := by
  have h := mul_deriv2_logGammaDiv_eq hx
  rw [deriv2_log_Gamma_eq_deriv_digamma hx] at h
  rw [trigammaTail_eq_mul_deriv_digamma_sub hx]
  linear_combination -x * h

/-- Fundamental identity
$x^2 (f''(x) + f'(x)^2) = \sum_{n=1}^\infty \frac{x}{(x + n)^2} + (1 - x f'(x))^2 - 1$ for $x > 0$.
-/
theorem sq_mul_deriv2_add_sq_deriv_logGammaDiv {x : ℝ} (hx : 0 < x) :
    x ^ 2 * (deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2) =
      (∑' n : ℕ, x / (x + ((n : ℝ) + 1)) ^ 2) + (1 - x * deriv logGammaDiv x) ^ 2 - 1 := by
  rw [← trigammaTail_def, trigammaTail_eq_sq_mul_deriv2_add hx]; ring

/-- Named-series form $x^2 (f''(x) + f'(x)^2) = g(x) + (1 - x f'(x))^2 - 1$ for $x > 0$. -/
theorem sq_mul_deriv2_add_sq_deriv_logGammaDiv_eq_trigammaTail {x : ℝ} (hx : 0 < x) :
    x ^ 2 * (deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2) =
      trigammaTail x + (1 - x * deriv logGammaDiv x) ^ 2 - 1 :=
  sq_mul_deriv2_add_sq_deriv_logGammaDiv hx

/-- Main sign criterion: for $x > 0$, $G''(x) < 0$ if and only if
$\sum_{n=1}^\infty \frac{x}{(x + n)^2} + (1 - x f'(x))^2 < 1$. -/
theorem deriv2_gammaRoot_neg_iff {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x < 0 ↔
      (∑' n : ℕ, x / (x + ((n : ℝ) + 1)) ^ 2) + (1 - x * deriv logGammaDiv x) ^ 2 < 1 := by
  rw [deriv2_gammaRoot_neg_iff_deriv2_logGammaDiv hx, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos hx),
    mul_zero, sq_mul_deriv2_add_sq_deriv_logGammaDiv hx]
  constructor <;> intro h <;> linarith

/-- Named-series sign criterion: for $x > 0$, $G''(x) < 0$ if and only if
$g(x) + (1 - x f'(x))^2 < 1$. -/
theorem deriv2_gammaRoot_neg_iff_trigammaTail {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x < 0 ↔
      trigammaTail x + (1 - x * deriv logGammaDiv x) ^ 2 < 1 :=
  deriv2_gammaRoot_neg_iff hx

/-! ### Reusable strict integral test on $[1, \infty)$ -/

private theorem strict_integral_test_Ioi_one {D : ℝ → ℝ}
    (hcont : ContinuousOn D (Set.Ici 1))
    (hanti : StrictAntiOn D (Set.Ici 1))
    (hnn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ D t)
    (hint : IntegrableOn D (Set.Ioi (1 : ℝ))) :
    (∫ t in Set.Ioi (1 : ℝ), D t < ∑' n : ℕ, D ((n : ℝ) + 1)) ∧
      (∑' n : ℕ, D ((n : ℝ) + 1) < D 1 + ∫ t in Set.Ioi (1 : ℝ), D t) := by
  have hsum0 : Summable (fun n : ℕ ↦ D (n : ℝ)) :=
    (by simpa using hanti.antitoneOn : AntitoneOn D (Set.Ici ((1 : ℕ) : ℝ)))
      |>.summable_of_integrableOn_Ioi (by simpa using hint)
      (fun t ht ↦ hnn t (le_of_lt (by simpa using ht)))
  have hsum1 : Summable (fun n : ℕ ↦ D ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum0
  have hsum2 : Summable (fun n : ℕ ↦ D ((n : ℝ) + 2)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr hsum0
  have hint_Ioc : IntegrableOn D (Set.Ioc 1 2) := hint.mono_set Ioc_subset_Ioi_self
  have hint_Ioi2 : IntegrableOn D (Set.Ioi (2 : ℝ)) :=
    hint.mono_set (Ioi_subset_Ioi one_le_two)
  have hsplit_int : ∫ t in Set.Ioi (1 : ℝ), D t =
      (∫ t in (1 : ℝ)..2, D t) + ∫ t in Set.Ioi (2 : ℝ), D t := by
    rw [intervalIntegral.integral_of_le one_le_two,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi2,
      Ioc_union_Ioi_eq_Ioi one_le_two]
  have hcont12 : ContinuousOn D (Set.Icc 1 2) := hcont.mono fun _ ht ↦ ht.1
  have hD2_lt_D1 : D 2 < D 1 :=
    hanti Set.self_mem_Ici (by norm_num : (2 : ℝ) ∈ Set.Ici 1) one_lt_two
  have hint_lt_D1 : (∫ t in (1 : ℝ)..2, D t) < D 1 := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      one_lt_two hcont12 continuousOn_const
      (fun _ ht ↦ hanti.antitoneOn Set.self_mem_Ici (le_of_lt ht.1) (le_of_lt ht.1))
      ⟨2, right_mem_Icc.mpr one_le_two, hD2_lt_D1⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt
    linarith
  have hD2_lt_int : D 2 < ∫ t in (1 : ℝ)..2, D t := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      one_lt_two continuousOn_const hcont12
      (fun t ht ↦ hanti.antitoneOn (le_of_lt ht.1) (by norm_num : (2 : ℝ) ∈ Set.Ici 1) ht.2)
      ⟨1, left_mem_Icc.mpr one_le_two, hD2_lt_D1⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt
    linarith
  have hanti2 : AntitoneOn D (Set.Ici ((2 : ℕ) : ℝ)) :=
    hanti.antitoneOn.mono fun _ ht ↦ le_trans one_le_two (by simpa using ht)
  have hlow2 : ∫ t in Set.Ioi (2 : ℝ), D t ≤ ∑' n : ℕ, D ((n + 2 : ℕ) : ℝ) := by
    simpa using hanti2.integral_le_tsum_comp_add 2 hsum0
      (fun t ht ↦ hnn t (le_trans one_le_two (le_of_lt (by simpa using ht))))
  have hhigh2 : ∑' n : ℕ, D ((n + 2 + 1 : ℕ) : ℝ) ≤ ∫ t in Set.Ioi (2 : ℝ), D t := by
    simpa using hanti2.tsum_comp_add_le_integral 2 (by simpa using hint_Ioi2)
      (fun t ht ↦ hnn t (le_trans one_le_two (le_of_lt (by simpa using ht))))
  have htsum_split1 : (∑' n : ℕ, D ((n : ℝ) + 1)) = D 1 + ∑' n : ℕ, D ((n + 2 : ℕ) : ℝ) := by
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add]
    exact congrArg (D 1 + ·) (tsum_congr fun _ ↦ by congr 1; push_cast; ring)
  have htsum_split2 : (∑' n : ℕ, D ((n + 2 : ℕ) : ℝ)) =
      D 2 + ∑' n : ℕ, D ((n + 2 + 1 : ℕ) : ℝ) := by
    have hs : Summable (fun n : ℕ ↦ D ((n + 2 : ℕ) : ℝ)) :=
      hsum2.congr fun _ ↦ by congr 1; push_cast; ring
    rw [hs.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-! ### Series, integral test, negativity, limit, and convexity for $x^2 f''(x)$ -/

/-- `HasSum` expansion for $\frac{1}{2} x^2 f''(x)$ on $(0, \infty)$. -/
theorem hasSum_sq_mul_deriv2_logGammaDiv {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun n : ℕ ↦
        (3 * x + 2 * ((n : ℝ) + 1)) / (2 * (x + ((n : ℝ) + 1)) ^ 2) -
          1 / x * Real.log (1 + x / ((n : ℝ) + 1)))
      (x ^ 2 * deriv (deriv logGammaDiv) x / 2) := by
  have hdiff := ((hasSum_trigammaTail hx).sub ((hasSum_mul_deriv_logGammaDiv hx).mul_left 2))
    |>.mul_left (1 / 2)
  rw [show 1 / 2 * (trigammaTail x - 2 * (x * deriv logGammaDiv x)) =
    x ^ 2 * deriv (deriv logGammaDiv) x / 2 by rw [trigammaTail_eq_sq_mul_deriv2_add hx]; ring]
    at hdiff
  refine hdiff.congr_fun fun n ↦ ?_
  field_simp [hx.ne', show x + ((n : ℝ) + 1) ≠ 0 by positivity]; ring

/-- Infinite series formula for $x^2 f''(x)$ on $(0, \infty)$. -/
theorem sq_mul_deriv2_logGammaDiv_eq_tsum {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv logGammaDiv) x =
      2 * ∑' n : ℕ,
        ((3 * x + 2 * ((n : ℝ) + 1)) / (2 * (x + ((n : ℝ) + 1)) ^ 2) -
          1 / x * Real.log (1 + x / ((n : ℝ) + 1))) := by
  linarith [(hasSum_sq_mul_deriv2_logGammaDiv hx).tsum_eq]

private theorem hasDerivAt_deriv2_logGammaDiv_kernel {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ 1 / x * Real.log (1 + x / u) - (3 * x + 2 * u) / (2 * (x + u) ^ 2))
      (-(x ^ 2 / (t * (x + t) ^ 3))) t := by
  have hxt : 0 < x + t := by linarith
  have hd_log1 : HasDerivAt (fun u : ℝ ↦ Real.log (x + u)) (1 / (x + t)) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).const_add x).log hxt.ne'
  have hd_log2 : HasDerivAt Real.log (1 / t) t := by
    simpa only [one_div] using Real.hasDerivAt_log ht.ne'
  have hd1 := (hd_log1.sub hd_log2).const_mul (1 / x)
  have hd_sq : HasDerivAt (fun u : ℝ ↦ ((x + u) ^ 2)⁻¹)
      (-(2 * (x + t)) / ((x + t) ^ 2) ^ 2) t :=
    ((((hasDerivAt_id' t).const_add x).pow 2).congr_deriv (by ring)).inv (pow_ne_zero 2 hxt.ne')
  have hd_inv := ((hasDerivAt_id' t).const_add x).inv hxt.ne'
  have hd2 := (hd_sq.const_mul (x / 2)).add hd_inv
  refine ((hd1.sub hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    have hxu : 0 < x + u := by linarith
    dsimp only [Pi.sub_def, Pi.add_def, Pi.pow_def, Pi.inv_def]
    rw [show 1 + x / u = (x + u) / u by field_simp [hu.ne']; ring, Real.log_div hxu.ne' hu.ne']
    congr 1
    field_simp [hxu.ne']; ring
  · field_simp [hx.ne', ht.ne', hxt.ne']; ring

private theorem tendsto_deriv2_logGammaDiv_kernel_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ 1 + x / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add (1 : ℝ)
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + x / t)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    simpa using hlog.const_mul (1 / x)
  have h2 : Tendsto (fun t : ℝ ↦ (3 * x + 2 * t) / (2 * (x + t) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun _ _ ↦ by positivity)
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
      ((tendsto_const_nhds (x := (3 : ℝ) / 2)).div_atTop
        (tendsto_atTop_add_const_left atTop x tendsto_id))
    have hxt : 0 < x + t := by linarith
    calc
      (3 * x + 2 * t) / (2 * (x + t) ^ 2)
        ≤ (3 * (x + t)) / (2 * (x + t) ^ 2) := by gcongr; linarith
      _ = (3 / 2) / (x + t) := by field_simp [hxt.ne']
  simpa using h1.sub h2

/-- For fixed $x > 0$, $D(t) = \frac{1}{x}\ln\left(1 + \frac{x}{t}\right) -
\frac{3x + 2t}{2(x + t)^2}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_deriv2_logGammaDiv_kernel {x : ℝ} (hx : 0 < x) :
    StrictAntiOn
      (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2))
      (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_deriv2_logGammaDiv_kernel hx ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht
  rw [(hasDerivAt_deriv2_logGammaDiv_kernel hx ht).deriv]
  linarith [show 0 < x ^ 2 / (t * (x + t) ^ 3) by positivity]

/-- For all $x > 0$ and $t > 0$,
$\frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{3x + 2t}{2(x + t)^2} > 0$. -/
theorem deriv2_logGammaDiv_kernel_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2) := by
  let D : ℝ → ℝ :=
    fun u ↦ 1 / x * Real.log (1 + x / u) - (3 * x + 2 * u) / (2 * (x + u) ^ 2)
  have hanti := strictAntiOn_deriv2_logGammaDiv_kernel hx
  have hnn (s : ℝ) (hs : 0 < s) : 0 ≤ D s := by
    refine le_of_tendsto (tendsto_deriv2_logGammaDiv_kernel_atTop hx) ?_
    filter_upwards [eventually_gt_atTop s] with u hu
    exact (hanti (mem_Ioi.mpr hs) (mem_Ioi.mpr (hs.trans hu)) hu).le
  exact (hnn (t + 1) (by linarith)).trans_lt
    (hanti (mem_Ioi.mpr ht) (mem_Ioi.mpr (by linarith)) (by linarith))

private theorem hasDerivAt_deriv2_logGammaDiv_antideriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ u / x * Real.log (1 + x / u) - u / (2 * (x + u)))
      (1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2)) t := by
  have hxt : 0 < x + t := by linarith
  have hd_u : HasDerivAt (fun u : ℝ ↦ u / x) (1 / x) t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const x
  have hd_logs : HasDerivAt (fun u : ℝ ↦ Real.log (x + u) - Real.log u)
      (1 / (x + t) - 1 / t) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (x + u)) (1 / (x + t)) t := by
      simpa only [one_div] using ((hasDerivAt_id' t).const_add x).log hxt.ne'
    have h2 : HasDerivAt Real.log (1 / t) t := by
      simpa only [one_div] using Real.hasDerivAt_log ht.ne'
    exact h1.sub h2
  have hd_inv := ((hasDerivAt_id' t).const_add x).inv hxt.ne'
  have hd2 := (hasDerivAt_const t (1 / 2 : ℝ)).sub (hd_inv.const_mul (x / 2))
  refine (((hd_u.mul hd_logs).sub hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    have hxu : 0 < x + u := by linarith
    dsimp only [Pi.sub_def, Pi.mul_def, Pi.inv_def]
    rw [show 1 + x / u = (x + u) / u by field_simp [hu.ne']; ring, Real.log_div hxu.ne' hu.ne']
    congr 1
    field_simp [hxu.ne']; ring
  · rw [show 1 + x / t = (x + t) / t by field_simp [ht.ne']; ring, Real.log_div hxt.ne' ht.ne']
    field_simp [hx.ne', ht.ne', hxt.ne']; ring

private theorem tendsto_deriv2_logGammaDiv_antideriv_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ t / x * Real.log (1 + x / t) - t / (2 * (x + t))) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun t : ℝ ↦ t / x * Real.log (1 + x / t)) atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun t : ℝ ↦ t / (t + x)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ ↦ 1 - x / (t + x)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop x tendsto_id))
      rw [sub_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp [show t + x ≠ 0 by linarith]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
    · have h := div_one_add_lt_log_one_add (by positivity : 0 < x / t)
      have hid : t / x * ((x / t) / (1 + x / t)) = t / (t + x) := by
        field_simp [hx.ne', ht.ne', show t + x ≠ 0 by linarith, show 1 + x / t ≠ 0 by positivity]
      rw [← hid]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    · calc
        t / x * Real.log (1 + x / t) ≤ t / x * (x / t) :=
          mul_le_mul_of_nonneg_left (log_one_add_lt (by positivity)).le (by positivity)
        _ = 1 := by field_simp [hx.ne', ht.ne']
  have h2 : Tendsto (fun t : ℝ ↦ t / (2 * (x + t))) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun t : ℝ ↦ 1 / 2 - x / (2 * (x + t))) atTop (𝓝 (1 / 2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_left atTop x tendsto_id).const_mul_atTop zero_lt_two))
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp [show x + t ≠ 0 by linarith]; ring
  convert h1.sub h2 using 2; norm_num

/-- Integrability of $t \mapsto \frac{1}{x}\ln\left(1 + \frac{x}{t}\right) -
\frac{3x + 2t}{2(x + t)^2}$ on $(1, \infty)$ for $x > 0$. -/
theorem integrableOn_deriv2_logGammaDiv_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2))
      (Set.Ioi (1 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_deriv2_logGammaDiv_antideriv hx (zero_lt_one.trans_le ht))
    (fun _ ht ↦ (deriv2_logGammaDiv_kernel_pos hx (zero_lt_one.trans ht)).le)
    (tendsto_deriv2_logGammaDiv_antideriv_atTop hx)

/-- Improper integral evaluation
$\int_1^\infty \left(\frac{1}{x}\ln\left(1 + \frac{x}{t}\right) -
\frac{3x + 2t}{2(x + t)^2}\right) dt = \frac{1}{2} - \left(\frac{1}{x}\ln(1 + x) -
\frac{1}{2(x + 1)}\right)$ for $x > 0$. -/
theorem integral_deriv2_logGammaDiv_kernel {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (1 : ℝ),
        (1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2)) =
      1 / 2 - (1 / x * Real.log (1 + x) - 1 / (2 * (x + 1))) := by
  simpa only [div_one] using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht ↦ hasDerivAt_deriv2_logGammaDiv_antideriv hx (zero_lt_one.trans_le ht))
    (fun _ ht ↦ (deriv2_logGammaDiv_kernel_pos hx (zero_lt_one.trans ht)).le)
    (tendsto_deriv2_logGammaDiv_antideriv_atTop hx)

/-- For every $x > 0$, $x^2 f''(x) < 0$. -/
theorem sq_mul_deriv2_logGammaDiv_neg {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv logGammaDiv) x < 0 := by
  have hpos : 0 < -(x ^ 2 * deriv (deriv logGammaDiv) x / 2) :=
    hasSum_lt (f := fun _ ↦ (0 : ℝ)) (i := 0)
      (fun n ↦ by linarith [deriv2_logGammaDiv_kernel_pos hx (by positivity : 0 < (n : ℝ) + 1)])
      (by linarith [deriv2_logGammaDiv_kernel_pos hx (by positivity : 0 < ((0 : ℕ) : ℝ) + 1)])
      hasSum_zero (hasSum_sq_mul_deriv2_logGammaDiv hx).neg
  linarith

/-- For every $x > 0$, $f''(x) < 0$. -/
theorem deriv2_logGammaDiv_neg {x : ℝ} (hx : 0 < x) :
    deriv (deriv logGammaDiv) x < 0 := by
  by_contra! hge
  linarith [mul_nonneg (sq_nonneg x) hge, sq_mul_deriv2_logGammaDiv_neg hx]

private theorem tendsto_one_div_mul_log_one_add_atTop :
    Tendsto (fun x : ℝ ↦ 1 / x * Real.log (1 + x)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / (1 + x)) atTop (𝓝 0) :=
    hlog.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hrat : Tendsto (fun x : ℝ ↦ (1 + x) / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 / x + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp [hx.ne']
  have hmul := hcomp.mul hrat
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp [hx.ne', show 1 + x ≠ 0 by linarith]

/-- Asymptotic limit $\lim_{x \to \infty} x^2 f''(x) = -1$. -/
theorem tendsto_sq_mul_deriv2_logGammaDiv :
    Tendsto (fun x : ℝ ↦ x ^ 2 * deriv (deriv logGammaDiv) x) atTop (𝓝 (-1)) := by
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ,
    (1 / x * Real.log (1 + x / ((n : ℝ) + 1)) -
      (3 * x + 2 * ((n : ℝ) + 1)) / (2 * (x + ((n : ℝ) + 1)) ^ 2))
  have hS_lim : Tendsto S atTop (𝓝 (1 / 2)) := by
    let L : ℝ → ℝ := fun x ↦ 1 / 2 - (1 / x * Real.log (1 + x) - 1 / (2 * (x + 1)))
    let U : ℝ → ℝ := fun x ↦
      (1 / x * Real.log (1 + x) - (3 * x + 2) / (2 * (x + 1) ^ 2)) + L x
    have hinv1 : Tendsto (fun x : ℝ ↦ 1 / (2 * (x + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop 1 tendsto_id).const_mul_atTop zero_lt_two)
    have hL : Tendsto L atTop (𝓝 (1 / 2)) := by
      simpa [L] using tendsto_const_nhds.sub (tendsto_one_div_mul_log_one_add_atTop.sub hinv1)
    have h3 : Tendsto (fun x : ℝ ↦ 3 * (1 / (2 * (x + 1)))) atTop (𝓝 0) := by
      simpa using hinv1.const_mul 3
    have hrat : Tendsto (fun x : ℝ ↦ (3 * x + 2) / (2 * (x + 1) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun _ _ ↦ by positivity)
        (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_) h3
      have hx1 : 0 < x + 1 := by linarith
      calc
        (3 * x + 2) / (2 * (x + 1) ^ 2)
          ≤ (3 * (x + 1)) / (2 * (x + 1) ^ 2) := by gcongr; linarith
        _ = 3 * (1 / (2 * (x + 1))) := by field_simp [hx1.ne']
    have hU : Tendsto U atTop (𝓝 (1 / 2)) := by
      simpa [U] using (tendsto_one_div_mul_log_one_add_atTop.sub hrat).add hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
      (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
      (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
    · have htest := strict_integral_test_Ioi_one
        (D := fun t ↦ 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2))
        (fun _ ht ↦ (hasDerivAt_deriv2_logGammaDiv_kernel hx
          (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
        ((strictAntiOn_deriv2_logGammaDiv_kernel hx).mono fun _ ht ↦ zero_lt_one.trans_le ht)
        (fun _ ht ↦ (deriv2_logGammaDiv_kernel_pos hx (zero_lt_one.trans_le ht)).le)
        (integrableOn_deriv2_logGammaDiv_kernel hx)
      rw [integral_deriv2_logGammaDiv_kernel hx] at htest
      exact htest.1.le
    · have htest := strict_integral_test_Ioi_one
        (D := fun t ↦ 1 / x * Real.log (1 + x / t) - (3 * x + 2 * t) / (2 * (x + t) ^ 2))
        (fun _ ht ↦ (hasDerivAt_deriv2_logGammaDiv_kernel hx
          (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
        ((strictAntiOn_deriv2_logGammaDiv_kernel hx).mono fun _ ht ↦ zero_lt_one.trans_le ht)
        (fun _ ht ↦ (deriv2_logGammaDiv_kernel_pos hx (zero_lt_one.trans_le ht)).le)
        (integrableOn_deriv2_logGammaDiv_kernel hx)
      rw [integral_deriv2_logGammaDiv_kernel hx] at htest
      simpa only [U, L, div_one, mul_one] using htest.2.le
  have hm := hS_lim.const_mul (-2)
  rw [show (-2 : ℝ) * (1 / 2) = -1 by ring] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hS_eq : S x = -(x ^ 2 * deriv (deriv logGammaDiv) x / 2) := by
    rw [← (hasSum_sq_mul_deriv2_logGammaDiv hx).neg.tsum_eq]
    exact tsum_congr fun _ ↦ by ring
  change -2 * S x = x ^ 2 * deriv (deriv logGammaDiv) x
  rw [hS_eq]; ring

/-- The function $-f(x) = -\frac{\ln \Gamma(x + 1)}{x}$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_neg_logGammaDiv : StrictConvexOn ℝ (Set.Ioi 0) (-logGammaDiv) :=
  (strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) contDiffOn_logGammaDiv_Ioi.continuousOn
    fun _ hx ↦ deriv2_logGammaDiv_neg hx).neg

/-- The function $-f(x) = -\frac{\ln \Gamma(x + 1)}{x}$ is convex on $(0, \infty)$. -/
theorem convexOn_neg_logGammaDiv : ConvexOn ℝ (Set.Ioi 0) (-logGammaDiv) :=
  strictConvexOn_neg_logGammaDiv.convexOn

/-- Comparison of rational lower bounds: $\frac{a}{1 + a} < \frac{3 a^2 + 2 a}{2 (1 + a)^2}$ for
$a > 0$. -/
theorem div_one_add_lt_better_log_lower {a : ℝ} (ha : 0 < a) :
    a / (1 + a) < (3 * a ^ 2 + 2 * a) / (2 * (1 + a) ^ 2) := by
  have hdiff : (3 * a ^ 2 + 2 * a) / (2 * (1 + a) ^ 2) - a / (1 + a) =
      a ^ 2 / (2 * (1 + a) ^ 2) := by field_simp [show 1 + a ≠ 0 by linarith]; ring
  linarith [show 0 < a ^ 2 / (2 * (1 + a) ^ 2) by positivity]

/-- Refined rational lower bound $\frac{3 a^2 + 2 a}{2 (1 + a)^2} < \ln(1 + a)$ for $a > 0$. -/
theorem better_log_lower_lt_log_one_add {a : ℝ} (ha : 0 < a) :
    (3 * a ^ 2 + 2 * a) / (2 * (1 + a) ^ 2) < Real.log (1 + a) := by
  have hD1 := deriv2_logGammaDiv_kernel_pos ha zero_lt_one
  simp only [div_one, mul_one] at hD1
  have hmul := mul_pos ha hD1
  have hid : a * (1 / a * Real.log (1 + a) - (3 * a + 2) / (2 * (a + 1) ^ 2)) =
      Real.log (1 + a) - (3 * a ^ 2 + 2 * a) / (2 * (1 + a) ^ 2) := by
    field_simp [ha.ne', show a + 1 ≠ 0 by linarith, show 1 + a ≠ 0 by linarith]; ring
  linarith

/-- Derivative comparison $-\frac{x}{2} f''(x) < f'(x)$ for all $x > 0$. -/
theorem neg_half_mul_deriv2_lt_deriv_logGammaDiv {x : ℝ} (hx : 0 < x) :
    -(x / 2) * deriv (deriv logGammaDiv) x < deriv logGammaDiv x := by
  have hg : 0 < trigammaTail x := trigammaTail_pos hx
  rw [trigammaTail_eq_sq_mul_deriv2_add hx] at hg
  have hdiv : 0 < (x ^ 2 * deriv (deriv logGammaDiv) x + 2 * (x * deriv logGammaDiv x)) /
      (2 * x) := div_pos hg (by positivity)
  have hid : (x ^ 2 * deriv (deriv logGammaDiv) x + 2 * (x * deriv logGammaDiv x)) / (2 * x) =
      x / 2 * deriv (deriv logGammaDiv) x + deriv logGammaDiv x := by
    field_simp [hx.ne']
  linarith

/-! ### Integral-test bounds, asymptotic limit, and integer values for $g(x)$ -/

/-- For fixed $x > 0$, $t \mapsto \frac{x}{(x + t)^2}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_trigammaTail_kernel {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun t : ℝ ↦ x / (x + t) ^ 2) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have hxt₁ : 0 < x + t₁ := by linarith [mem_Ioi.mp ht₁]
  exact div_lt_div_of_pos_left hx (by positivity) (by nlinarith : (x + t₁) ^ 2 < (x + t₂) ^ 2)

private theorem hasDerivAt_trigammaTail_antideriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ -(x / (x + u))) (x / (x + t) ^ 2) t := by
  have hxt : x + t ≠ 0 := by linarith
  exact ((((hasDerivAt_id' t).const_add x).inv hxt).const_mul (-x)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.inv_def]; ring) |>.congr_deriv (by ring)

private theorem tendsto_trigammaTail_antideriv_atTop {x : ℝ} :
    Tendsto (fun t : ℝ ↦ -(x / (x + t))) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop x tendsto_id)).neg

/-- Integrability of $t \mapsto \frac{x}{(x + t)^2}$ on $(1, \infty)$ for $x > 0$. -/
theorem integrableOn_trigammaTail_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ x / (x + t) ^ 2) (Set.Ioi (1 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_trigammaTail_antideriv hx (zero_lt_one.trans_le ht))
    (fun t ht ↦ by have : 0 < t := zero_lt_one.trans ht; positivity)
    tendsto_trigammaTail_antideriv_atTop

/-- Improper integral evaluation $\int_1^\infty \frac{x}{(x + t)^2}\,dt = \frac{x}{x + 1}$ for
$x > 0$. -/
theorem integral_trigammaTail_kernel {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (1 : ℝ), x / (x + t) ^ 2 = x / (x + 1) := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht ↦ hasDerivAt_trigammaTail_antideriv hx (zero_lt_one.trans_le ht))
    (fun t ht ↦ by have : 0 < t := zero_lt_one.trans ht; positivity)
    tendsto_trigammaTail_antideriv_atTop

private theorem continuousOn_trigammaTail_kernel {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ x / (x + t) ^ 2) (Set.Ici 1) :=
  ContinuousOn.div continuousOn_const ((continuousOn_const.add continuousOn_id).pow 2)
    fun t (ht : 1 ≤ t) ↦ by positivity

/-- Strict integral-test lower bound $\frac{x}{x + 1} < g(x)$ for $x > 0$. -/
theorem div_add_one_lt_trigammaTail {x : ℝ} (hx : 0 < x) :
    x / (x + 1) < trigammaTail x := by
  have htest := strict_integral_test_Ioi_one (continuousOn_trigammaTail_kernel hx)
    ((strictAntiOn_trigammaTail_kernel hx).mono fun _ ht ↦ zero_lt_one.trans_le ht)
    (fun t ht ↦ by have : 0 < t := zero_lt_one.trans_le ht; positivity)
    (integrableOn_trigammaTail_kernel hx)
  rw [integral_trigammaTail_kernel hx, ← trigammaTail_def] at htest
  exact htest.1

/-- Strict integral-test upper bound $g(x) < 1 - \frac{1}{(x + 1)^2}$ for $x > 0$. -/
theorem trigammaTail_lt_one_sub_inv_sq {x : ℝ} (hx : 0 < x) :
    trigammaTail x < 1 - 1 / (x + 1) ^ 2 := by
  have htest := strict_integral_test_Ioi_one (continuousOn_trigammaTail_kernel hx)
    ((strictAntiOn_trigammaTail_kernel hx).mono fun _ ht ↦ zero_lt_one.trans_le ht)
    (fun t ht ↦ by have : 0 < t := zero_lt_one.trans_le ht; positivity)
    (integrableOn_trigammaTail_kernel hx)
  rw [integral_trigammaTail_kernel hx, ← trigammaTail_def] at htest
  have hid : x / (x + 1) ^ 2 + x / (x + 1) = 1 - 1 / (x + 1) ^ 2 := by
    field_simp [show x + 1 ≠ 0 by linarith]; ring
  linarith [htest.2]

/-- Asymptotic limit $\lim_{x \to \infty} g(x) = 1$. -/
theorem tendsto_trigammaTail : Tendsto trigammaTail atTop (nhds 1) := by
  have hlow : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / (x + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp [show x + 1 ≠ 0 by linarith]; ring
  have hhigh : Tendsto (fun x : ℝ ↦ 1 - 1 / (x + 1) ^ 2) atTop (𝓝 1) := by
    have hsq : Tendsto (fun x : ℝ ↦ (x + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (eventually_gt_atTop 0 |>.mono fun _ hx ↦ (div_add_one_lt_trigammaTail hx).le)
    (eventually_gt_atTop 0 |>.mono fun _ hx ↦ (trigammaTail_lt_one_sub_inv_sq hx).le)

/-- Positive-integer evaluation $g(m) = m \left(\frac{\pi^2}{6} - \sum_{n=1}^m \frac{1}{n^2}\right)$
for $m \ge 1$. -/
theorem trigammaTail_natCast {m : ℕ} (hm : 1 ≤ m) :
    trigammaTail (m : ℝ) =
      (m : ℝ) * (Real.pi ^ 2 / 6 - ∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [trigammaTail_eq_mul_deriv_digamma_sub hm_pos, ← Real.polygamma_one]
  have hadd1 := Real.polygamma_add_one_of_pos (le_refl 1) hm_pos
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, neg_one_mul, neg_div] at hadd1
  rw [show Real.polygamma 1 (m : ℝ) - 1 / (m : ℝ) ^ 2 = Real.polygamma 1 ((m : ℝ) + 1) by linarith,
    add_comm (m : ℝ) 1, Real.polygamma_add_nat_of_pos (le_refl 1) zero_lt_one m,
    Real.polygamma_one_one]
  have hsum_eq :
      (∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ) / (1 + (k : ℝ)) ^ (1 + 1)) =
        -(∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    change _ = ∑ n ∈ Finset.Ico 1 (m + 1), -(1 / (n : ℝ) ^ 2)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsum_eq]; ring

end Papers.arxiv_2106_01983
