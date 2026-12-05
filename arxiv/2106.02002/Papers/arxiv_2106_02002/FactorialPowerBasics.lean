module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2106_02002.GammaRoot
public import Papers.arxiv_2106_02002.SigmaSequence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Papers.arxiv_2106_02002.RobbinsFunctions

/-!
# Factorial-Power Comparison, $n_a$, Classical $e$-Approximations, and Numerical Tables

This module formalizes the foundational factorial-power theory underlying the main minimality
theorem for $a^n \le n!$ under standard Lean axioms.

We define $n_a = \min \{n \ge 1 : a^n \le n!\}$ (`minFactGePow`), establish strict monotonicity,
divergence, and the unique-interval characterization of $n_a$ via $t_n = \sqrt[n]{n!}$, prove
monotonicity and convergence of $(1 + 1/n)^n$ and $(1 + 1/n)^{n+1}$ with product formulas for
$\epsilon_n$ and $\delta_n$, deduce the limits $n / t_n \to e$, $\sqrt[n]{\delta_n} \to 1$,
$t_{n+1} - t_n \to 1/e$, and $n_a / a \to e$, handle the small-$a$ complement $1 < a \le 3 / e$,
and verify the Robbins-based $\sigma_{10^k}$ table ($1 \le k \le 12$) and $n = 10^{12}$ bounds.

## Source correspondence

* `main.tex`, Section 6 (``):
  - Lines 533–538 (``): `factorial_lt_pow_of_lt`, `le_of_pow_le_factorial`,
    `exists_pow_le_factorial`, `minFactGePow`, `isLeast_minFactGePow`, `two_le_minFactGePow`,
    `pow_minFactGePow_le_factorial`, `factorial_lt_pow_of_lt_minFactGePow`,
    `factorial_pred_lt_pow_pred`, `minFactGePow_mem_Ioc_factorialRoot`.
  - Lines 539–550 (``): `factorialRoot_div_pow_ge`,
    `strictMonoOn_factorialRoot`, `tendsto_factorialRoot_atTop`, `existsUnique_factorialRoot_Ioc`,
    `minFactGePow_eq_iff`, `pow_lt_factorial_of_minFactGePow_lt`, `one_lt_factorialRoot`,
    `minFactGePow_factorialRoot`, `monotoneOn_minFactGePow`, `tendsto_minFactGePow_atTop`.
  - Lines 552–577 (``–``): `one_add_inv_pow_lt_exp`,
    `exp_lt_one_add_inv_pow_succ`, `strictMonoOn_one_add_inv_pow`,
    `strictAntiOn_one_add_inv_pow_succ`, `tendsto_one_add_inv_pow_atTop`,
    `tendsto_one_add_inv_pow_succ_atTop`, `eulerApproxRatio`, `eulerApproxProd`,
    `eulerApproxRatio_mem_Ioo`, `eulerApproxProd_mem_Ioo`, `eulerApproxProd_eq`,
    `factorialRoot_eq_div_eulerApproxProd_rpow`, `natCast_add_one_lt_scaledFactorialRoot`,
    `tendsto_div_factorialRoot_atTop`, `tendsto_eulerApproxProd_rpow_atTop`,
    `inv_exp_lt_factorialRoot_sub`, `tendsto_factorialRoot_sub_atTop`,
    `tendsto_minFactGePow_div_atTop`.
  - Line 609: `sq_lt_two_of_le_three_div_exp`, `minFactGePow_eq_two_of_le_three_div_exp`.
  - Lines 611–622: `scaledFactorialRoot_exp_bounds`, `sigmaSeq_scaledFactorialRoot_ten_pow`,
    `scaledFactorialRoot_ten_pow_twelve_bounds`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_2106_02002

/-! ### Elementary factorial-power comparisons and the minimal index $n_a$ -/

private theorem strictMonoOn_Ici_of_lt_succ {f : ℕ → ℝ} {a : ℕ}
    (h : ∀ n, a ≤ n → f n < f (n + 1)) : StrictMonoOn f (Ici a) := by
  intro m hm n hn hmn
  simp only [mem_Ici] at hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hn hmn
  induction d with
  | zero => simpa using h m hm
  | succ d ih =>
    simpa [Nat.add_assoc] using ih.trans (h (m + d + 1) (by omega))

private theorem strictAntiOn_Ici_of_succ_lt {f : ℕ → ℝ} {a : ℕ}
    (h : ∀ n, a ≤ n → f (n + 1) < f n) : StrictAntiOn f (Ici a) := by
  intro m hm n hn hmn
  simp only [mem_Ici] at hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hn hmn
  induction d with
  | zero => simpa using h m hm
  | succ d ih =>
    simpa [Nat.add_assoc] using (h (m + d + 1) (by omega)).trans ih

private theorem factorialRoot_pos (n : ℕ) : 0 < factorialRoot n := by
  rw [factorialRoot_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) _

private theorem factorialRoot_pow_self {n : ℕ} (hn : 1 ≤ n) :
    factorialRoot n ^ n = (n.factorial : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [factorialRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hn_ne, Real.rpow_one]

private theorem le_factorialRoot_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a ≤ factorialRoot n ↔ a ^ n ≤ (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    exact (pow_le_pow_left₀ ha h n).trans_eq (factorialRoot_pow_self hn)
  · intro h
    have hr := Real.rpow_le_rpow (pow_nonneg ha n) h (one_div_nonneg.mpr hn_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne',
      Real.rpow_one, ← factorialRoot_def] at hr

private theorem factorialRoot_lt_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    factorialRoot n < a ↔ (n.factorial : ℝ) < a ^ n := by
  rw [← not_le, ← not_le, le_factorialRoot_iff ha hn]

private theorem lt_factorialRoot_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a < factorialRoot n ↔ a ^ n < (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    exact (pow_lt_pow_left₀ h ha (by omega)).trans_eq (factorialRoot_pow_self hn)
  · intro h
    have hr := Real.rpow_lt_rpow (pow_nonneg ha n) h (one_div_pos.mpr hn_pos)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne',
      Real.rpow_one, ← factorialRoot_def] at hr

/-- If $n \ge 1$ and $n < a$, then $n! < a^n$. -/
theorem factorial_lt_pow_of_lt {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (hna : (n : ℝ) < a) :
    (n.factorial : ℝ) < a ^ n := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  exact hle.trans_lt (pow_lt_pow_left₀ hna (Nat.cast_nonneg n) (by omega))

/-- Contrapositive factorial comparison: if $n \ge 1$ and $a^n \le n!$, then $a \le n$. -/
theorem le_of_pow_le_factorial {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ (n.factorial : ℝ)) :
    a ≤ (n : ℝ) := by
  by_contra hlt
  push Not at hlt
  exact (factorial_lt_pow_of_lt hn hlt).not_ge h

/-- For every real number $a$, there exists a positive integer $n \ge 1$ with $a^n \le n!$. -/
theorem exists_pow_le_factorial (a : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ a ^ n ≤ (n.factorial : ℝ) := by
  have hlim : Tendsto (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial a).tendsto_atTop_zero
  have hev := (hlim.eventually_lt_const zero_lt_one).and (eventually_ge_atTop (1 : ℕ))
  obtain ⟨n, hlt, hn1⟩ := hev.exists
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact ⟨n, hn1, ((div_lt_one hfac_pos).mp hlt).le⟩

/-- The least positive integer $n \ge 1$ satisfying $a^n \le n!$. -/
noncomputable def minFactGePow (a : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ a ^ n ≤ (n.factorial : ℝ)}

/-- Definitional unfolding of `minFactGePow`. -/
theorem minFactGePow_def (a : ℝ) :
    minFactGePow a = sInf {n : ℕ | 1 ≤ n ∧ a ^ n ≤ (n.factorial : ℝ)} := by
  rfl

/-- For every $a : \mathbb{R}$, `minFactGePow a` is the least element of
$\{n \ge 1 \mid a^n \le n!\}$. -/
theorem isLeast_minFactGePow (a : ℝ) :
    IsLeast {n : ℕ | 1 ≤ n ∧ a ^ n ≤ (n.factorial : ℝ)} (minFactGePow a) := by
  rw [minFactGePow_def]
  exact ⟨Nat.sInf_mem (exists_pow_le_factorial a), fun _ hm ↦ Nat.sInf_le hm⟩

/-- For $a > 1$, `minFactGePow a ≥ 2`. -/
theorem two_le_minFactGePow {a : ℝ} (ha : 1 < a) : 2 ≤ minFactGePow a := by
  have ⟨h1, hpow⟩ := (isLeast_minFactGePow a).1
  by_contra hlt
  have heq : minFactGePow a = 1 := by omega
  rw [heq] at hpow
  norm_num at hpow
  linarith

/-- For every $a : \mathbb{R}$, $a^{n_a} \le (n_a)!$. -/
theorem pow_minFactGePow_le_factorial (a : ℝ) :
    a ^ minFactGePow a ≤ ((minFactGePow a).factorial : ℝ) :=
  (isLeast_minFactGePow a).1.2

/-- Every positive integer $n < n_a$ satisfies $n! < a^n$. -/
theorem factorial_lt_pow_of_lt_minFactGePow {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlt : n < minFactGePow a) : (n.factorial : ℝ) < a ^ n := by
  by_contra hge
  push Not at hge
  have hle : minFactGePow a ≤ n := (isLeast_minFactGePow a).2 ⟨hn, hge⟩
  omega

/-- For $a > 1$, $(n_a - 1)! < a^{n_a - 1}$. -/
theorem factorial_pred_lt_pow_pred {a : ℝ} (ha : 1 < a) :
    ((minFactGePow a - 1).factorial : ℝ) < a ^ (minFactGePow a - 1) := by
  have h2 := two_le_minFactGePow ha
  exact factorial_lt_pow_of_lt_minFactGePow (by omega) (by omega)

/-- For $a > 1$, $n_a \ge 2$ and $\sqrt[n_a - 1]{(n_a - 1)!} < a \le \sqrt[n_a]{(n_a)!}$. -/
theorem minFactGePow_mem_Ioc_factorialRoot {a : ℝ} (ha : 1 < a) :
    2 ≤ minFactGePow a ∧
      factorialRoot (minFactGePow a - 1) < a ∧ a ≤ factorialRoot (minFactGePow a) := by
  have h2 := two_le_minFactGePow ha
  have ha0 : 0 ≤ a := by linarith
  exact ⟨h2, (factorialRoot_lt_iff ha0 (by omega)).mpr (factorial_pred_lt_pow_pred ha),
    (le_factorialRoot_iff ha0 (by omega)).mpr (pow_minFactGePow_le_factorial a)⟩

/-! ### Properties of $t_n = \sqrt[n]{n!}$ and unique-interval characterization of $n_a$ -/

/-- For $n \ge 1$, $(t_{n+1} / t_n)^{n+1} = (n + 1) / t_n \ge 1 + 1 / n$. -/
theorem factorialRoot_div_pow_ge {n : ℕ} (hn : 1 ≤ n) :
    (factorialRoot (n + 1) / factorialRoot n) ^ (n + 1) = (n + 1 : ℝ) / factorialRoot n ∧
      1 + 1 / (n : ℝ) ≤ (n + 1 : ℝ) / factorialRoot n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have ht_pos : 0 < factorialRoot n := factorialRoot_pos n
  constructor
  · rw [div_pow, factorialRoot_pow_self (by omega), pow_succ, factorialRoot_pow_self hn,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hfac_pos.ne', ht_pos.ne']
  · have ht_le : factorialRoot n ≤ (n : ℝ) := by
      have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      have hpow : factorialRoot n ^ n ≤ (n : ℝ) ^ n := by
        rw [factorialRoot_pow_self hn]; exact hfac_le
      exact le_of_pow_le_pow_left₀ (by omega) hn_pos.le hpow
    have hdiv : (n + 1 : ℝ) / (n : ℝ) ≤ (n + 1 : ℝ) / factorialRoot n :=
      div_le_div_of_nonneg_left (by positivity) ht_pos ht_le
    have hrew : (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith

/-- The sequence $t_n = \sqrt[n]{n!}$ is strictly increasing on $\{n \ge 1\}$. -/
theorem strictMonoOn_factorialRoot : StrictMonoOn factorialRoot (Ici 1) := by
  refine strictMonoOn_Ici_of_lt_succ fun n hn ↦ ?_
  obtain ⟨heq, hge⟩ := factorialRoot_div_pow_ge hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_gt : 1 < (factorialRoot (n + 1) / factorialRoot n) ^ (n + 1) := by
    rw [heq]; linarith [one_div_pos.mpr hn_pos]
  have hratio_gt : 1 < factorialRoot (n + 1) / factorialRoot n := by
    by_contra hle
    push Not at hle
    have h1 := pow_le_pow_left₀
      (div_nonneg (factorialRoot_pos _).le (factorialRoot_pos _).le) hle (n + 1)
    rw [one_pow] at h1
    linarith
  exact (one_lt_div (factorialRoot_pos n)).mp hratio_gt

/-- The sequence $t_n = \sqrt[n]{n!}$ diverges to $+\infty$. -/
theorem tendsto_factorialRoot_atTop : Tendsto factorialRoot atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  let a : ℝ := max B 2
  have ha : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_right B 2)
  obtain ⟨h2, _, ha_le⟩ := minFactGePow_mem_Ioc_factorialRoot ha
  refine eventually_atTop.mpr ⟨minFactGePow a, fun n hn ↦ ?_⟩
  have hmono := strictMonoOn_factorialRoot.monotoneOn
    (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hn
  exact (le_max_left B 2).trans (ha_le.trans hmono)

/-- For $a > 1$, an integer $n$ equals `minFactGePow a` if and only if
$n \ge 2$ and $t_{n - 1} < a \le t_n$. -/
theorem minFactGePow_eq_iff {a : ℝ} (ha : 1 < a) {n : ℕ} :
    minFactGePow a = n ↔ 2 ≤ n ∧ factorialRoot (n - 1) < a ∧ a ≤ factorialRoot n := by
  constructor
  · rintro rfl; exact minFactGePow_mem_Ioc_factorialRoot ha
  · rintro ⟨hn2, hlo, hhi⟩
    obtain ⟨hm2, hmlo, hmhi⟩ := minFactGePow_mem_Ioc_factorialRoot ha
    rcases Nat.lt_trichotomy (minFactGePow a) n with hlt | heq | hgt
    · have hle := strictMonoOn_factorialRoot.monotoneOn
        (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega : minFactGePow a ≤ n - 1)
      linarith
    · exact heq
    · have hle := strictMonoOn_factorialRoot.monotoneOn
        (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega : n ≤ minFactGePow a - 1)
      linarith

/-- For every $a > 1$, there is a unique integer $n \ge 2$ with $t_{n - 1} < a \le t_n$, namely
`minFactGePow a`. -/
theorem existsUnique_factorialRoot_Ioc {a : ℝ} (ha : 1 < a) :
    ∃! n : ℕ, 2 ≤ n ∧ factorialRoot (n - 1) < a ∧ a ≤ factorialRoot n :=
  ⟨minFactGePow a, minFactGePow_mem_Ioc_factorialRoot ha,
    fun _ hn ↦ ((minFactGePow_eq_iff ha).mpr hn).symm⟩

/-- For $a > 1$ and $n > n_a$, $a^n < n!$. -/
theorem pow_lt_factorial_of_minFactGePow_lt {a : ℝ} (ha : 1 < a) {n : ℕ}
    (hn : minFactGePow a < n) : a ^ n < (n.factorial : ℝ) := by
  obtain ⟨h2, _, hle⟩ := minFactGePow_mem_Ioc_factorialRoot ha
  have hlt := strictMonoOn_factorialRoot (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hn
  exact (lt_factorialRoot_iff (by linarith) (by omega)).mp (hle.trans_lt hlt)

/-- For every integer $n \ge 2$, $1 < \sqrt[n]{n!}$. -/
theorem one_lt_factorialRoot {n : ℕ} (hn : 2 ≤ n) : 1 < factorialRoot n := by
  rw [← factorialRoot_one]
  exact strictMonoOn_factorialRoot (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)

/-- For every integer $n \ge 2$, `minFactGePow (factorialRoot n) = n`. -/
theorem minFactGePow_factorialRoot {n : ℕ} (hn : 2 ≤ n) :
    minFactGePow (factorialRoot n) = n :=
  (minFactGePow_eq_iff (one_lt_factorialRoot hn)).mpr
    ⟨hn, strictMonoOn_factorialRoot (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega),
      le_rfl⟩

/-- `minFactGePow` is monotone on $(1, \infty)$. -/
theorem monotoneOn_minFactGePow : MonotoneOn minFactGePow (Ioi 1) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := le_trans zero_le_one (mem_Ioi.mp ha).le
  have hb_mem := (isLeast_minFactGePow b).1
  exact (isLeast_minFactGePow a).2 ⟨hb_mem.1, (pow_le_pow_left₀ ha0 hab _).trans hb_mem.2⟩

/-- As $a \to \infty$, `minFactGePow a` diverges to $+\infty$. -/
theorem tendsto_minFactGePow_atTop : Tendsto minFactGePow atTop atTop := by
  refine tendsto_atTop.mpr fun N ↦ ?_
  let M : ℕ := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hgt1 : 1 < factorialRoot M := one_lt_factorialRoot hM2
  refine eventually_atTop.mpr ⟨factorialRoot M, fun a ha ↦ ?_⟩
  have hmono := monotoneOn_minFactGePow hgt1 (hgt1.trans_le ha) ha
  rw [minFactGePow_factorialRoot hM2] at hmono
  exact (le_max_left N 2).trans hmono

/-! ### Classical $e$-approximations, $\epsilon_n$, $\delta_n$, and asymptotic limits -/

/-- For every $n \ge 1$, $(1 + 1 / n)^n < e$. -/
theorem one_add_inv_pow_lt_exp {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 + 1 / (n : ℝ) < Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_lt_exp (one_div_pos.mpr hn_pos).ne']
  have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : n ≠ 0)
  rwa [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne'] at hpow

/-- For every $n \ge 1$, $e < (1 + 1 / n)^{n + 1}$. -/
theorem exp_lt_one_add_inv_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : -(1 / ((n : ℝ) + 1)) + 1 < Real.exp (-(1 / ((n : ℝ) + 1))) :=
    Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_pos.mpr hn1_pos).ne')
  have hrew : -(1 / ((n : ℝ) + 1)) + 1 = (1 + 1 / (n : ℝ))⁻¹ := by
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [hrew, Real.exp_neg] at h1
  have hinv : Real.exp (1 / ((n : ℝ) + 1)) < 1 + 1 / (n : ℝ) :=
    (inv_lt_inv₀ (by positivity) (Real.exp_pos _)).mp h1
  have hpow := pow_lt_pow_left₀ hinv (Real.exp_pos _).le (Nat.succ_ne_zero n)
  rwa [← Real.exp_nat_mul, Nat.cast_succ, mul_one_div_cancel hn1_pos.ne'] at hpow

/-- The sequence $n \mapsto (1 + 1 / n)^n$ is strictly increasing on $\{n \ge 1\}$. -/
theorem strictMonoOn_one_add_inv_pow :
    StrictMonoOn (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ n) (Ici 1) := by
  refine strictMonoOn_Ici_of_lt_succ fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hx_ge : (-2 : ℝ) ≤ -(1 / ((n : ℝ) + 1) ^ 2) := by
    have hle : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hbern := one_add_mul_le_pow hx_ge n
  have hmul_gt :
      1 < ((n : ℝ) + 2) / ((n : ℝ) + 1) * (1 + (n : ℝ) * -(1 / ((n : ℝ) + 1) ^ 2)) := by
    have hdiff : ((n : ℝ) + 2) / ((n : ℝ) + 1) * (1 + (n : ℝ) * -(1 / ((n : ℝ) + 1) ^ 2)) - 1 =
        1 / ((n : ℝ) + 1) ^ 3 := by field_simp [hn1_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 3 by positivity]
  have hratio : 1 < ((n : ℝ) + 2) / ((n : ℝ) + 1) * (1 + -(1 / ((n : ℝ) + 1) ^ 2)) ^ n :=
    hmul_gt.trans_le (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hprod := mul_lt_mul_of_pos_left hratio (by positivity : 0 < (1 + 1 / (n : ℝ)) ^ n)
  rw [mul_one] at hprod
  have hident : (1 + 1 / (n : ℝ)) ^ n *
      (((n : ℝ) + 2) / ((n : ℝ) + 1) * (1 + -(1 / ((n : ℝ) + 1) ^ 2)) ^ n) =
      (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
    have hfac : (1 + 1 / (n : ℝ)) * (1 + -(1 / ((n : ℝ) + 1) ^ 2)) =
        1 + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hlast : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn1_pos.ne']; ring
    calc
      _ = ((1 + 1 / (n : ℝ)) * (1 + -(1 / ((n : ℝ) + 1) ^ 2))) ^ n *
            (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by rw [mul_pow]; ring
      _ = (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by rw [hfac, hlast, pow_succ]
  rwa [hident] at hprod

/-- The sequence $n \mapsto (1 + 1 / n)^{n + 1}$ is strictly decreasing on $\{n \ge 1\}$. -/
theorem strictAntiOn_one_add_inv_pow_succ :
    StrictAntiOn (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ (n + 1)) (Ici 1) := by
  refine strictAntiOn_Ici_of_succ_lt fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hx_ge : (-2 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 2)) by positivity]
  have hbern := one_add_mul_le_pow hx_ge (n + 1)
  have hmul_gt : 1 < ((n : ℝ) + 1) / ((n : ℝ) + 2) *
      (1 + ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 2)))) := by
    have hdiff : ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (1 + ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 2)))) - 1 =
        1 / ((n : ℝ) * ((n : ℝ) + 2) ^ 2) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne', hn2_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) * ((n : ℝ) + 2) ^ 2) by positivity]
  have hratio : 1 < ((n : ℝ) + 1) / ((n : ℝ) + 2) *
      (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) :=
    hmul_gt.trans_le (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hprod := mul_lt_mul_of_pos_left hratio
    (by positivity : 0 < (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2))
  rw [mul_one] at hprod
  have hident : (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2) *
      (((n : ℝ) + 1) / ((n : ℝ) + 2) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1)) =
      (1 + 1 / (n : ℝ)) ^ (n + 1) := by
    have hcancel : (1 + 1 / ((n + 1 : ℕ) : ℝ)) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn1_pos.ne', hn2_pos.ne']; ring
    have hfac : (1 + 1 / ((n + 1 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) =
        1 + 1 / (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne']; ring
    calc
      _ = ((1 + 1 / ((n + 1 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2)))) ^ (n + 1) *
            ((1 + 1 / ((n + 1 : ℕ) : ℝ)) * (((n : ℝ) + 1) / ((n : ℝ) + 2))) := by
          rw [pow_succ, mul_pow]; ring
      _ = (1 + 1 / (n : ℝ)) ^ (n + 1) := by rw [hfac, hcancel, mul_one]
  rwa [hident] at hprod

/-- The limit $\lim_{n \to \infty} (1 + 1 / n)^n = e$. -/
theorem tendsto_one_add_inv_pow_atTop :
    Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_div_pow_exp (1 : ℝ)

/-- The limit $\lim_{n \to \infty} (1 + 1 / n)^{n + 1} = e$. -/
theorem tendsto_one_add_inv_pow_succ_atTop :
    Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmul := tendsto_one_add_inv_pow_atTop.mul h1
  rw [mul_one] at hmul
  exact hmul.congr fun n ↦ (pow_succ _ n).symm

/-- The ratio $\epsilon_n = (1 + 1 / n)^n / e$. -/
noncomputable def eulerApproxRatio (n : ℕ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ n / Real.exp 1

/-- Definitional unfolding of `eulerApproxRatio`. -/
theorem eulerApproxRatio_def (n : ℕ) :
    eulerApproxRatio n = (1 + 1 / (n : ℝ)) ^ n / Real.exp 1 := by
  rfl

/-- The cumulative product $\delta_n = \prod_{k = 1}^n \epsilon_k$. -/
noncomputable def eulerApproxProd (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, eulerApproxRatio k

/-- Definitional unfolding of `eulerApproxProd`. -/
theorem eulerApproxProd_def (n : ℕ) :
    eulerApproxProd n = ∏ k ∈ Finset.Icc 1 n, eulerApproxRatio k := by
  rfl

/-- For every $n \ge 1$, $\epsilon_n \in (0, 1)$. -/
theorem eulerApproxRatio_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    eulerApproxRatio n ∈ Ioo 0 1 := by
  rw [eulerApproxRatio_def]
  exact ⟨by positivity, (div_lt_one (Real.exp_pos 1)).mpr (one_add_inv_pow_lt_exp hn)⟩

/-- For every $n \ge 1$, $\delta_n \in (0, 1)$. -/
theorem eulerApproxProd_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    eulerApproxProd n ∈ Ioo 0 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [eulerApproxProd_def, Finset.Icc_self, Finset.prod_singleton]
      exact eulerApproxRatio_mem_Ioo le_rfl
    · obtain ⟨hih0, hih1⟩ := ih (by omega)
      obtain ⟨he0, he1⟩ := eulerApproxRatio_mem_Ioo (n := m + 1) (by omega)
      rw [eulerApproxProd_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        ← eulerApproxProd_def]
      exact ⟨mul_pos hih0 he0, (mul_lt_mul_of_pos_left he1 hih0).trans (by linarith)⟩

/-- Closed form for $\delta_n$: for every $n \ge 1$,
$\delta_n = (n + 1)^n / (n! \, e^n)$. -/
theorem eulerApproxProd_eq {n : ℕ} (hn : 1 ≤ n) :
    eulerApproxProd n = ((n + 1 : ℝ) ^ n) / ((n.factorial : ℝ) * Real.exp 1 ^ n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [eulerApproxProd_def, Finset.Icc_self, Finset.prod_singleton, eulerApproxRatio_def]
      norm_num
    · have hih := ih (by omega)
      rw [eulerApproxProd_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        ← eulerApproxProd_def, hih, eulerApproxRatio_def]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hbase : 1 + 1 / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) := by
        push_cast; field_simp [hm_pos.ne']
      rw [hbase, div_pow, Nat.factorial_succ, Nat.cast_mul, pow_succ (Real.exp 1) m]
      push_cast
      field_simp [hm_pos.ne', hfac_pos.ne', hexp_pos.ne']
      ring

/-- Exact relation between $(n + 1) / e$, $\sqrt[n]{\delta_n n!}$, and $\sqrt[n]{n!}$ for
$n \ge 1$. -/
theorem factorialRoot_eq_div_eulerApproxProd_rpow {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℝ) / Real.exp 1 = (eulerApproxProd n * (n.factorial : ℝ)) ^ (1 / (n : ℝ))) ∧
      ((eulerApproxProd n * (n.factorial : ℝ)) ^ (1 / (n : ℝ)) < factorialRoot n) ∧
      (factorialRoot n = (n + 1 : ℝ) / (Real.exp 1 * eulerApproxProd n ^ (1 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  obtain ⟨hd0, hd1⟩ := eulerApproxProd_mem_Ioo hn
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : eulerApproxProd n * (n.factorial : ℝ) = ((n + 1 : ℝ) / Real.exp 1) ^ n := by
    rw [eulerApproxProd_eq hn, div_pow]; field_simp [hfac_pos.ne', hexp_pos.ne']
  have h1 :
      (n + 1 : ℝ) / Real.exp 1 = (eulerApproxProd n * (n.factorial : ℝ)) ^ (1 / (n : ℝ)) := by
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have h2 : (eulerApproxProd n * (n.factorial : ℝ)) ^ (1 / (n : ℝ)) < factorialRoot n := by
    rw [factorialRoot_def]
    refine Real.rpow_lt_rpow (mul_nonneg hd0.le hfac_pos.le) ?_ (one_div_pos.mpr hn_pos)
    exact (mul_lt_mul_of_pos_right hd1 hfac_pos).trans_eq (one_mul _)
  have h3 : factorialRoot n = (n + 1 : ℝ) / (Real.exp 1 * eulerApproxProd n ^ (1 / (n : ℝ))) := by
    have hdr_pos : 0 < eulerApproxProd n ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hd0 _
    rw [Real.mul_rpow hd0.le hfac_pos.le, ← factorialRoot_def] at h1
    field_simp [hexp_pos.ne', hdr_pos.ne'] at h1 ⊢
    linarith
  exact ⟨h1, h2, h3⟩

/-- For every $n \ge 1$, $n + 1 < e \sqrt[n]{n!}$. -/
theorem natCast_add_one_lt_scaledFactorialRoot {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) + 1 < scaledFactorialRoot n := by
  obtain ⟨h1, h2, _⟩ := factorialRoot_eq_div_eulerApproxProd_rpow hn
  rw [scaledFactorialRoot_def]
  linarith [(div_lt_iff₀ (Real.exp_pos 1)).mp (h1.trans_lt h2)]

/-- The asymptotic limit $\lim_{n \to \infty} n / \sqrt[n]{n!} = e$. -/
theorem tendsto_div_factorialRoot_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / factorialRoot n) atTop (𝓝 (Real.exp 1)) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hL : Tendsto (fun n : ℕ ↦ robbinsLowerFactor (n : ℝ)) atTop (𝓝 1) :=
    tendsto_robbinsLowerFactor_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ ↦ robbinsUpperFactor (n : ℝ)) atTop (𝓝 1) :=
    tendsto_robbinsUpperFactor_atTop.comp tendsto_natCast_atTop_atTop
  have hP : Tendsto (fun n : ℕ ↦ selfRoot (2 * (n : ℝ))) atTop (𝓝 1) :=
    tendsto_selfRoot_atTop.comp h2n
  have hlo : Tendsto (fun n : ℕ ↦ Real.exp 1 / (robbinsUpperFactor (n : ℝ) *
      selfRoot (2 * (n : ℝ)))) atTop (𝓝 (Real.exp 1)) := by
    have h := (tendsto_const_nhds (x := Real.exp 1)).div (hR.mul hP) (by norm_num)
    rw [mul_one, div_one] at h
    exact h.congr fun _ ↦ rfl
  have hhi : Tendsto (fun n : ℕ ↦ Real.exp 1 / (robbinsLowerFactor (n : ℝ) *
      selfRoot (2 * (n : ℝ)))) atTop (𝓝 (Real.exp 1)) := by
    have h := (tendsto_const_nhds (x := Real.exp 1)).div (hL.mul hP) (by norm_num)
    rw [mul_one, div_one] at h
    exact h.congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hupp := exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul hn
    rw [scaledSelfRoot_def, ← factorialRoot_def] at hupp
    have hRP_pos : 0 < robbinsUpperFactor (n : ℝ) * selfRoot (2 * (n : ℝ)) :=
      mul_pos (robbinsUpperFactor_pos _) (selfRoot_pos (by positivity))
    exact (div_le_div_iff₀ hRP_pos (factorialRoot_pos n)).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlow := half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow hn
    rw [scaledSelfRoot_def, ← factorialRoot_def] at hlow
    have hLP_pos : 0 < robbinsLowerFactor (n : ℝ) * selfRoot (2 * (n : ℝ)) :=
      mul_pos (robbinsLowerFactor_pos _) (selfRoot_pos (by positivity))
    exact (div_le_div_iff₀ (factorialRoot_pos n) hLP_pos).mpr (by linarith)

/-- The asymptotic limit $\lim_{n \to \infty} \sqrt[n]{\delta_n} = 1$. -/
theorem tendsto_eulerApproxProd_rpow_atTop :
    Tendsto (fun n : ℕ ↦ eulerApproxProd n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hfrac : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hprod : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) *
      ((n : ℝ) / factorialRoot n) / Real.exp 1) atTop (𝓝 1) := by
    have h := (hfrac.mul tendsto_div_factorialRoot_atTop).div_const (Real.exp 1)
    rwa [one_mul, div_self (Real.exp_pos 1).ne'] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ht_pos : 0 < factorialRoot n := factorialRoot_pos n
  have hdr_pos : 0 < eulerApproxProd n ^ (1 / (n : ℝ)) :=
    Real.rpow_pos_of_pos (eulerApproxProd_mem_Ioo hn).1 _
  have h3 := (factorialRoot_eq_div_eulerApproxProd_rpow hn).2.2
  field_simp [hn_pos.ne', hexp_pos.ne', ht_pos.ne', hdr_pos.ne'] at h3 ⊢
  nlinarith

/-- For every $n \ge 1$, $1 / e < t_{n + 1} - t_n$. -/
theorem inv_exp_lt_factorialRoot_sub {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.exp 1 < factorialRoot (n + 1) - factorialRoot n := by
  have h1 := one_lt_factorialRootDiff hn
  rw [factorialRootDiff_def, scaledFactorialRoot_def, scaledFactorialRoot_def, ← mul_sub] at h1
  exact (div_lt_iff₀' (Real.exp_pos 1)).mpr h1

/-- The interval-length limit $\lim_{n \to \infty} (t_{n + 1} - t_n) = 1 / e$. -/
theorem tendsto_factorialRoot_sub_atTop :
    Tendsto (fun n : ℕ ↦ factorialRoot (n + 1) - factorialRoot n) atTop (𝓝 (1 / Real.exp 1)) := by
  refine (tendsto_factorialRootDiff_atTop.div_const (Real.exp 1)).congr fun n ↦ ?_
  rw [factorialRootDiff_def, scaledFactorialRoot_def, scaledFactorialRoot_def, ← mul_sub,
    mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']

/-- The asymptotic ratio limit $\lim_{a \to \infty} n_a / a = e$. -/
theorem tendsto_minFactGePow_div_atTop :
    Tendsto (fun a : ℝ ↦ (minFactGePow a : ℝ) / a) atTop (𝓝 (Real.exp 1)) := by
  have hlo : Tendsto (fun a : ℝ ↦ (minFactGePow a : ℝ) / factorialRoot (minFactGePow a))
      atTop (𝓝 (Real.exp 1)) :=
    tendsto_div_factorialRoot_atTop.comp tendsto_minFactGePow_atTop
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) / factorialRoot (n - 1)) atTop (𝓝 (Real.exp 1)) := by
    have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop := tendsto_sub_atTop_nat 1
    have h1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / factorialRoot (n - 1))
        atTop (𝓝 (Real.exp 1)) :=
      tendsto_div_factorialRoot_atTop.comp hsub
    have h2 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsub))
    have hmul := h2.mul h1
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    field_simp [hnm1_pos.ne']
    rw [hcast]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (hshift.comp tendsto_minFactGePow_atTop) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
      (minFactGePow_mem_Ioc_factorialRoot ha).2.2
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (factorialRoot_pos _)
      (minFactGePow_mem_Ioc_factorialRoot ha).2.1.le

/-! ### Small-$a$ complement ($1 < a \le 3 / e$) -/

/-- For $1 < a \le 3 / e$, $a^2 < 2$. -/
theorem sq_lt_two_of_le_three_div_exp {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 3 / Real.exp 1) :
    a ^ 2 < 2 := by
  have hlt : 3 / Real.exp 1 < 3 / (27 / 10 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [Real.exp_one_gt_d9])
  nlinarith

/-- For $1 < a \le 3 / e$, `minFactGePow a = 2`. -/
theorem minFactGePow_eq_two_of_le_three_div_exp {a : ℝ} (ha1 : 1 < a)
    (ha2 : a ≤ 3 / Real.exp 1) : minFactGePow a = 2 := by
  refine (minFactGePow_eq_iff ha1).mpr ⟨le_rfl, by simpa using ha1, ?_⟩
  refine (le_factorialRoot_iff (by linarith) (by decide)).mpr ?_
  have hsq := sq_lt_two_of_le_three_div_exp ha1 ha2
  norm_num [Nat.factorial]
  linarith

/-! ### Exponential Robbins bounds, $\sigma_{10^k}$ table, and $n = 10^{12}$ enclosure -/

/-- Exponential form of Robbins's two-sided bounds on $T_n = e \sqrt[n]{n!}$ for $n \ge 1$. -/
theorem scaledFactorialRoot_exp_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.exp (Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) +
        1 / ((12 * (n : ℝ) + 1) * (n : ℝ))) < scaledFactorialRoot n ∧
      scaledFactorialRoot n <
        (n : ℝ) * Real.exp (Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) +
          1 / (12 * (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2pin_pos : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := by positivity
  have hrew (c : ℝ) : (1 / 2 : ℝ) * (Real.pi ^ (1 / (2 * (n : ℝ))) * Real.exp c) *
      scaledSelfRoot (2 * (n : ℝ)) =
      (n : ℝ) * Real.exp (Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) + c) := by
    rw [scaledSelfRoot_def, selfRoot_def]
    have hmul : Real.pi ^ (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) =
        (2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) := by
      rw [← Real.mul_rpow Real.pi_pos.le h2n_pos.le]; congr 1; ring
    calc
      _ = (n : ℝ) * ((Real.pi ^ (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) ^ (1 / (2 * (n : ℝ)))) *
            Real.exp c) := by ring
      _ = (n : ℝ) * ((2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) * Real.exp c) := by rw [hmul]
      _ = (n : ℝ) * Real.exp (Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) + c) := by
          rw [Real.rpow_def_of_pos h2pin_pos, mul_one_div, ← Real.exp_add]
  have hlo := half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow hn
  have hhi := exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul hn
  rw [robbinsLowerFactor_def, hrew, ← factorialRoot_def, ← scaledFactorialRoot_def] at hlo
  rw [robbinsUpperFactor_def, hrew, ← factorialRoot_def, ← scaledFactorialRoot_def] at hhi
  exact ⟨hlo, hhi⟩

private theorem exp_quadratic_lower {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private theorem exp_cubic_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + (2 / 9) * u ^ 3 := by
  have h := Real.exp_bound' hu0 hu1 (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private theorem log_two_pi_bounds :
    (18367 / 10000 : ℝ) < Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) < 1839 / 1000 := by
  have hsplit : Real.log (2 * Real.pi) = Real.log 2 + Real.log 3 + Real.log (Real.pi / 3) := by
    rw [show 2 * Real.pi = 2 * (3 * (Real.pi / 3)) by ring,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  have hlo : 1 - 3 / Real.pi ≤ Real.log (Real.pi / 3) := by
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos Real.pi_pos (by norm_num))
  have hhi : Real.log (Real.pi / 3) ≤ Real.pi / 3 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos Real.pi_pos (by norm_num))
  have h3_div : 3 / Real.pi < 3 / (3.1415 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4
  rw [hsplit]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.pi_lt_d4]⟩

private theorem log_two_pi_mul_ten_pow_bounds (k : ℕ) :
    18367 / 10000 + (k : ℝ) * (230257 / 100000) < Real.log (2 * Real.pi * ((10 ^ k : ℕ) : ℝ)) ∧
      Real.log (2 * Real.pi * ((10 ^ k : ℕ) : ℝ)) <
        1839 / 1000 + (k : ℝ) * (230259 / 100000) := by
  have hpow_pos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
  rw [Real.log_mul (by positivity) hpow_pos.ne', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Real.log_ten_eq]
  obtain ⟨h2pi_lo, h2pi_hi⟩ := log_two_pi_bounds
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h10_lo : (230257 / 100000 : ℝ) < Real.log 2 + Real.log 5 := by
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have h10_hi : Real.log 2 + Real.log 5 < 230259 / 100000 := by
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sigmaSeq_scaledFactorialRoot_ten_pow_aux {k m : ℕ} (hm : 1 ≤ m)
    (huU1 : (1839 / 1000 + (k : ℝ) * (230259 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ)) +
        1 / (12 * ((10 ^ k : ℕ) : ℝ) ^ 2) ≤ 1)
    (hlo : (m : ℝ) - 1 ≤
        ((10 ^ k : ℕ) : ℝ) *
          ((18367 / 10000 + (k : ℝ) * (230257 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ)) +
            ((18367 / 10000 + (k : ℝ) * (230257 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ))) ^ 2 / 2))
    (hhi : ((10 ^ k : ℕ) : ℝ) *
          (((1839 / 1000 + (k : ℝ) * (230259 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ)) +
              1 / (12 * ((10 ^ k : ℕ) : ℝ) ^ 2)) +
            ((1839 / 1000 + (k : ℝ) * (230259 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ)) +
              1 / (12 * ((10 ^ k : ℕ) : ℝ) ^ 2)) ^ 2 / 2 +
            (2 / 9) * ((1839 / 1000 + (k : ℝ) * (230259 / 100000)) / (2 * ((10 ^ k : ℕ) : ℝ)) +
              1 / (12 * ((10 ^ k : ℕ) : ℝ) ^ 2)) ^ 3) ≤ (m : ℝ)) :
    sigmaSeq scaledFactorialRoot (10 ^ k) = m := by
  set n : ℕ := 10 ^ k
  have hn1 : 1 ≤ n := Nat.one_le_pow k 10 (by decide)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_pi_mul_ten_pow_bounds k
  obtain ⟨hT_lo, hT_hi⟩ := scaledFactorialRoot_exp_bounds hn1
  set uL : ℝ := (18367 / 10000 + (k : ℝ) * (230257 / 100000)) / (2 * (n : ℝ))
  set uU : ℝ :=
    (1839 / 1000 + (k : ℝ) * (230259 / 100000)) / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2)
  have huL_le : uL ≤ Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) +
      1 / ((12 * (n : ℝ) + 1) * (n : ℝ)) := by
    have h1 := div_lt_div_of_pos_right hlog_lo (by positivity : (0 : ℝ) < 2 * (n : ℝ))
    linarith [show (0 : ℝ) < 1 / ((12 * (n : ℝ) + 1) * (n : ℝ)) by positivity]
  have huU_ge :
      Real.log (2 * Real.pi * (n : ℝ)) / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2) ≤ uU := by
    linarith [div_lt_div_of_pos_right hlog_hi (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have hlower : (n : ℝ) + (m : ℝ) - 1 < scaledFactorialRoot n := by
    have hexp := (exp_quadratic_lower (by positivity : 0 ≤ uL)).trans (Real.exp_le_exp.mpr huL_le)
    linarith [(mul_le_mul_of_nonneg_left hexp hn_pos.le).trans_lt hT_lo]
  have hupper : scaledFactorialRoot n < (n : ℝ) + (m : ℝ) := by
    have hexp :=
      (Real.exp_le_exp.mpr huU_ge).trans (exp_cubic_upper (by positivity : 0 ≤ uU) huU1)
    linarith [hT_hi.trans_le (mul_le_mul_of_nonneg_left hexp hn_pos.le)]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (sigmaSeq_eq_iff (by linarith)).mpr ⟨hm, hlower.le, hupper⟩

/-- Exact values of $\sigma_{10^k}$ for the sequence $T_n = e \sqrt[n]{n!}$ and $1 \le k \le 12$:
$(3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15)$. -/
theorem sigmaSeq_scaledFactorialRoot_ten_pow :
    sigmaSeq scaledFactorialRoot (10 ^ 1) = 3 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 2) = 4 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 3) = 5 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 4) = 6 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 5) = 7 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 6) = 8 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 7) = 9 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 8) = 11 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 9) = 12 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 10) = 13 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 11) = 14 ∧
      sigmaSeq scaledFactorialRoot (10 ^ 12) = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact sigmaSeq_scaledFactorialRoot_ten_pow_aux (by decide) (by norm_num) (by norm_num)
      (by norm_num)

private theorem scaledFactorialRoot_near_ten_pow_twelve {m : ℕ}
    (hm_lo : 10 ^ 12 - 15 ≤ m) (hm_hi : m ≤ 10 ^ 12) :
    (m : ℝ) + 147 / 10 < scaledFactorialRoot m ∧ scaledFactorialRoot m < (m : ℝ) + 148 / 10 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge : (10 ^ 12 - 15 : ℝ) ≤ (m : ℝ) := by
    have h : ((10 ^ 12 - 15 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    norm_num at h ⊢; linarith
  have hm_le : (m : ℝ) ≤ (10 ^ 12 : ℝ) := by exact_mod_cast hm_hi
  obtain ⟨h12_lo, h12_hi⟩ := log_two_pi_mul_ten_pow_bounds 12
  have h12_lo' : (29467 / 1000 : ℝ) < Real.log (2 * Real.pi * (10 ^ 12 : ℝ)) := by
    norm_num at h12_lo ⊢; linarith
  have h12_hi' : Real.log (2 * Real.pi * (10 ^ 12 : ℝ)) < 29471 / 1000 := by
    norm_num at h12_hi ⊢; linarith
  have hlog_hi : Real.log (2 * Real.pi * (m : ℝ)) < 29471 / 1000 :=
    (Real.log_le_log (by positivity) (by nlinarith [Real.pi_pos])).trans_lt h12_hi'
  have hlog_lo : (29466 / 1000 : ℝ) < Real.log (2 * Real.pi * (m : ℝ)) := by
    rw [show 2 * Real.pi * (m : ℝ) = (2 * Real.pi * (10 ^ 12 : ℝ)) * ((m : ℝ) / (10 ^ 12 : ℝ))
      by ring, Real.log_mul (by positivity) (by positivity)]
    have hratio : 1 - (10 ^ 12 : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (10 ^ 12 : ℝ)) := by
      simpa [inv_div] using Real.one_sub_inv_le_log_of_pos
        (div_pos hm_pos (by positivity : (0 : ℝ) < 10 ^ 12))
    have hdiv : (10 ^ 12 : ℝ) / (m : ℝ) < 1 + 1 / 1000 := (div_lt_iff₀ hm_pos).mpr (by linarith)
    linarith
  obtain ⟨hT_lo, hT_hi⟩ := scaledFactorialRoot_exp_bounds hm1
  constructor
  · set u : ℝ := Real.log (2 * Real.pi * (m : ℝ)) / (2 * (m : ℝ)) +
        1 / ((12 * (m : ℝ) + 1) * (m : ℝ))
    have hu_gt : (29466 / 1000 : ℝ) / (2 * (m : ℝ)) < u := by
      have h1 := div_lt_div_of_pos_right hlog_lo (by positivity : (0 : ℝ) < 2 * (m : ℝ))
      linarith [show (0 : ℝ) < 1 / ((12 * (m : ℝ) + 1) * (m : ℝ)) by positivity]
    have hlt : 1 + (29466 / 1000 : ℝ) / (2 * (m : ℝ)) < Real.exp u := by
      linarith [Real.add_one_le_exp u]
    have hsimp : (m : ℝ) * (1 + (29466 / 1000 : ℝ) / (2 * (m : ℝ))) = (m : ℝ) + 14733 / 1000 := by
      field_simp [hm_pos.ne']; ring
    linarith [(mul_lt_mul_of_pos_left hlt hm_pos).trans hT_lo]
  · set u : ℝ := Real.log (2 * Real.pi * (m : ℝ)) / (2 * (m : ℝ)) + 1 / (12 * (m : ℝ) ^ 2)
    have hu0 : 0 ≤ u := by
      have h1 : 0 < Real.log (2 * Real.pi * (m : ℝ)) / (2 * (m : ℝ)) :=
        div_pos (by linarith) (by positivity)
      linarith [show (0 : ℝ) < 1 / (12 * (m : ℝ) ^ 2) by positivity]
    have hinv_le : 1 / (12 * (m : ℝ) ^ 2) ≤ (1 / 1000 : ℝ) / (2 * (m : ℝ)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    have hu_lt : u < (29472 / 1000 : ℝ) / (2 * (m : ℝ)) := by
      have h1 := div_lt_div_of_pos_right hlog_hi (by positivity : (0 : ℝ) < 2 * (m : ℝ))
      have hsum : (29471 / 1000 : ℝ) / (2 * (m : ℝ)) + (1 / 1000 : ℝ) / (2 * (m : ℝ)) =
          (29472 / 1000 : ℝ) / (2 * (m : ℝ)) := by ring
      linarith
    have hu_small : u < 1 / 1000 :=
      hu_lt.trans ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
    have hmu_lt : (m : ℝ) * u < 14736 / 1000 := by
      have h := mul_lt_mul_of_pos_left hu_lt hm_pos
      have hsimp : (m : ℝ) * ((29472 / 1000 : ℝ) / (2 * (m : ℝ))) = 14736 / 1000 := by
        field_simp [hm_pos.ne']; ring
      linarith
    have hpoly : Real.exp u ≤ 1 + u + u ^ 2 := by
      have hexp := exp_cubic_upper hu0 (by linarith)
      nlinarith
    have hmu2 : (m : ℝ) * u ^ 2 < 15 / 1000 := by
      rw [show (m : ℝ) * u ^ 2 = ((m : ℝ) * u) * u by ring]; nlinarith
    linarith [hT_hi.trans_le (mul_le_mul_of_nonneg_left hpoly hm_pos.le)]

/-- Concrete large-$n$ bounds at $n = 10^{12}$: $n + 14 < T_n < n + 15$, $\sigma_n = 15$,
$T_{n - 15} < n < T_{n - 14} < n + 1 < T_{n - 13}$, and for every $a \in (n / e, (n + 1) / e]$,
$n_a \in \{n - 14, n - 13\}$ with $|n_a - n| / n \le 14 / 10^{12}$. -/
theorem scaledFactorialRoot_ten_pow_twelve_bounds :
    ((10 ^ 12 : ℝ) + 14 < scaledFactorialRoot (10 ^ 12) ∧
        scaledFactorialRoot (10 ^ 12) < (10 ^ 12 : ℝ) + 15) ∧
      sigmaSeq scaledFactorialRoot (10 ^ 12) = 15 ∧
      (scaledFactorialRoot (10 ^ 12 - 15) < (10 ^ 12 : ℝ) ∧
        (10 ^ 12 : ℝ) < scaledFactorialRoot (10 ^ 12 - 14) ∧
        scaledFactorialRoot (10 ^ 12 - 14) < (10 ^ 12 : ℝ) + 1 ∧
        (10 ^ 12 : ℝ) + 1 < scaledFactorialRoot (10 ^ 12 - 13)) ∧
      (∀ a : ℝ, (10 ^ 12 : ℝ) / Real.exp 1 < a → a ≤ ((10 ^ 12 : ℝ) + 1) / Real.exp 1 →
        (minFactGePow a = 10 ^ 12 - 14 ∨ minFactGePow a = 10 ^ 12 - 13) ∧
          |(minFactGePow a : ℝ) - (10 ^ 12 : ℝ)| / (10 ^ 12 : ℝ) ≤ 14 / 10 ^ 12) := by
  have h0 := scaledFactorialRoot_near_ten_pow_twelve (m := 10 ^ 12) (by decide) le_rfl
  have h15 := scaledFactorialRoot_near_ten_pow_twelve (m := 10 ^ 12 - 15) le_rfl (by decide)
  have h14 := scaledFactorialRoot_near_ten_pow_twelve (m := 10 ^ 12 - 14) (by decide) (by decide)
  have h13 := scaledFactorialRoot_near_ten_pow_twelve (m := 10 ^ 12 - 13) (by decide) (by decide)
  rw [show ((10 ^ 12 : ℕ) : ℝ) = (10 ^ 12 : ℝ) by norm_num] at h0
  rw [show ((10 ^ 12 - 15 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 15 by norm_num] at h15
  rw [show ((10 ^ 12 - 14 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 14 by norm_num] at h14
  rw [show ((10 ^ 12 - 13 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 13 by norm_num] at h13
  have hchain : scaledFactorialRoot (10 ^ 12 - 15) < (10 ^ 12 : ℝ) ∧
      (10 ^ 12 : ℝ) < scaledFactorialRoot (10 ^ 12 - 14) ∧
      scaledFactorialRoot (10 ^ 12 - 14) < (10 ^ 12 : ℝ) + 1 ∧
      (10 ^ 12 : ℝ) + 1 < scaledFactorialRoot (10 ^ 12 - 13) :=
    ⟨h15.2.trans (by norm_num),
      (by norm_num : (10 ^ 12 : ℝ) < (10 ^ 12 : ℝ) - 14 + 147 / 10).trans h14.1,
      h14.2.trans (by norm_num),
      (by norm_num : (10 ^ 12 : ℝ) + 1 < (10 ^ 12 : ℝ) - 13 + 147 / 10).trans h13.1⟩
  refine ⟨⟨(by norm_num : (10 ^ 12 : ℝ) + 14 < (10 ^ 12 : ℝ) + 147 / 10).trans h0.1,
      h0.2.trans (by norm_num)⟩,
    sigmaSeq_scaledFactorialRoot_ten_pow.2.2.2.2.2.2.2.2.2.2.2, hchain, fun a ha_lo ha_hi ↦ ?_⟩
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ha1 : 1 < a := by
    have hgt : 1 < (10 ^ 12 : ℝ) / Real.exp 1 :=
      (one_lt_div hexp_pos).mpr (Real.exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 10 ^ 12))
    linarith
  have ht15 : factorialRoot (10 ^ 12 - 15) < a := by
    have h := hchain.1; rw [scaledFactorialRoot_def] at h
    exact ((lt_div_iff₀' hexp_pos).mpr h).trans ha_lo
  have ht13 : a < factorialRoot (10 ^ 12 - 13) := by
    have h := hchain.2.2.2; rw [scaledFactorialRoot_def] at h
    exact ha_hi.trans_lt ((div_lt_iff₀' hexp_pos).mpr h)
  have hcases : minFactGePow a = 10 ^ 12 - 14 ∨ minFactGePow a = 10 ^ 12 - 13 := by
    by_cases h14a : a ≤ factorialRoot (10 ^ 12 - 14)
    · exact Or.inl ((minFactGePow_eq_iff ha1).mpr ⟨by decide, by simpa using ht15, h14a⟩)
    · push Not at h14a
      exact Or.inr ((minFactGePow_eq_iff ha1).mpr ⟨by decide, by simpa using h14a, ht13.le⟩)
  refine ⟨hcases, ?_⟩
  rcases hcases with h | h <;> rw [h] <;> norm_num

end Papers.arxiv_2106_02002
