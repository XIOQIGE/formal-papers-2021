module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result, revisited", arXiv:2106.02109, https://arxiv.org/abs/2106.02109. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02109.BasicSeq

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Lattice.Nat
import Papers.arxiv_2106_02109.ExplicitValues
import Papers.arxiv_2106_02109.LogEnvelopes

/-!
# Factorials Dominating Powers and the Minimal Exponent Formula

This module formalizes the existence of positive integers $n$ satisfying $a^n < n!$ and
$a^\ell \le \ell!$ for any real base $a > 1$, the minimal exponent $n_a$ (`minFactorialPow a`),
the half-open interval partition $(n / e, (n + 1) / e]$ for $n \ge 2$, the three-value formula
$n_a = n - \sigma_n + r$ with $r \in \{1, 2, 3\}$ from the Abstract and Introduction of David E.
Radford's *Factorials and powers, a minimality result, revisited* (`arXiv:2106.02109`), and
explicit rational witnesses demonstrating that all three shifts $r \in \{1, 2, 3\}$ are attained,
proved unconditionally under standard Lean axioms.

## Main declarations

* `pow_le_factorial_iff_le_radfordT`, `pow_lt_factorial_iff_lt_radfordT`,
  `factorial_lt_pow_iff_radfordT_lt`: equivalence between power-factorial comparisons on $a > 0$
  and comparisons of $e \cdot a$ with $T_\ell = e \sqrt[\ell]{\ell!}$.
* `exists_pow_lt_factorial`, `exists_pow_le_factorial`: for every $a > 1$, existence of positive
  integers $n \ge 1$ with $a^n < n!$ and $\ell \ge 1$ with $a^\ell \le \ell!$.
* `minFactorialPow`, `minFactorialPow_def`, `isLeast_minFactorialPow`, `one_le_minFactorialPow`,
  `two_le_minFactorialPow`, `pow_minFactorialPow_le_factorial`,
  `factorial_lt_pow_of_lt_minFactorialPow`, `minFactorialPow_eq_iff`, `minFactorialPow_mono`:
  the minimal positive integer $n_a$ with $a^{n_a} \le n_a!$ and its order characterization.
* `existsUnique_nat_div_exp_lt_le`, `exists_nat_div_exp_lt_le`,
  `nat_div_exp_lt_le_iff_eq_ceil_sub_one`: unique interval index $n \ge 2$ satisfying
  $n / e < a \le (n + 1) / e$ for any $a > 1$.
* `three_mul_sigma_le_two_mul_add_nine`, `sigma_le_natCast`: linear upper bounds
  $3 \sigma_n \le 2n + 9$ and $\sigma_n \le n$ for all integers $n \ge 2$.
* `minFactorialPow_bounds_sub_sigma`, `minFactorialPow_eq_sub_sigma_add`,
  `exists_nat_minFactorialPow_eq_sub_sigma_add`: unconditional proof that
  $n_a = n - \sigma_n + r$ for some $r \in \{1, 2, 3\}$ whenever $a > 1$, $n \ge 2$, and
  $n / e < a \le (n + 1) / e$.
* `minFactorialPow_shift_one_witness`, `minFactorialPow_shift_two_witness`,
  `minFactorialPow_shift_three_witness`, `exists_minFactorialPow_eq_sub_sigma_add_of_mem`:
  intended-domain witnesses at $(a, n) = (6/5, 3)$, $(11/10, 2)$, and $(183/100, 4)$ realizing
  $r = 1$, $r = 2$, and $r = 3$ respectively.

## Source correspondence

* `main.tex`, Abstract (line 40): existence of $n \ge 1$ with
  $a^n < n!$ for $a > 1$.
* `main.tex`, Section 0 (Introduction, line 49): existence of
  $\ell \ge 1$ with $a^\ell \le \ell!$, definition of $n_a$, interval index $n \ge 2$ with
  $n / e < a \le (n + 1) / e$, and three-value formula $n_a = n - \sigma_n + r$ with
  $r \in \{1, 2, 3\}$.
-/

public section

open Set
open scoped Nat

namespace Papers.arxiv_2106_02109

/-! ### Power-factorial comparisons via $T_\ell$ and existence for $a > 1$ -/

private theorem rpow_inv_nat_cancel {x : ℝ} (hx : 0 ≤ x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (x ^ ℓ) ^ (1 / (ℓ : ℝ)) = x ∧ (x ^ (1 / (ℓ : ℝ))) ^ ℓ = x := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast x ℓ, ← Real.rpow_mul hx, mul_one_div_cancel hℓ0, Real.rpow_one]
  · rw [← Real.rpow_natCast _ ℓ, ← Real.rpow_mul hx, one_div_mul_cancel hℓ0, Real.rpow_one]

/-- For every real $a > 0$ and integer $\ell \ge 1$, $a^\ell \le \ell!$ holds if and only if
$e \cdot a \le T_\ell$, where $T_\ell = e \sqrt[\ell]{\ell!}$. -/
theorem pow_le_factorial_iff_le_radfordT {a : ℝ} {ℓ : ℕ} (ha : 0 < a) (hℓ : 1 ≤ ℓ) :
    a ^ ℓ ≤ (ℓ.factorial : ℝ) ↔ Real.exp 1 * a ≤ radfordT ℓ := by
  have hfac : (0 : ℝ) ≤ ℓ.factorial := Nat.cast_nonneg _
  rw [radfordT_def, mul_le_mul_iff_right₀ (Real.exp_pos 1)]
  constructor
  · intro h
    have hr := Real.rpow_le_rpow (pow_nonneg ha.le ℓ) h (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
    rwa [(rpow_inv_nat_cancel ha.le hℓ).1] at hr
  · intro h
    have hp := pow_le_pow_left₀ ha.le h ℓ
    rwa [(rpow_inv_nat_cancel hfac hℓ).2] at hp

/-- For every real $a > 0$ and integer $\ell \ge 1$, $\ell! < a^\ell$ holds if and only if
$T_\ell < e \cdot a$. -/
theorem factorial_lt_pow_iff_radfordT_lt {a : ℝ} {ℓ : ℕ} (ha : 0 < a) (hℓ : 1 ≤ ℓ) :
    (ℓ.factorial : ℝ) < a ^ ℓ ↔ radfordT ℓ < Real.exp 1 * a := by
  rw [← not_le, pow_le_factorial_iff_le_radfordT ha hℓ, not_le]

/-- For every real $a > 0$ and integer $\ell \ge 1$, $a^\ell < \ell!$ holds if and only if
$e \cdot a < T_\ell$. -/
theorem pow_lt_factorial_iff_lt_radfordT {a : ℝ} {ℓ : ℕ} (ha : 0 < a) (hℓ : 1 ≤ ℓ) :
    a ^ ℓ < (ℓ.factorial : ℝ) ↔ Real.exp 1 * a < radfordT ℓ := by
  have hfac : (0 : ℝ) ≤ ℓ.factorial := Nat.cast_nonneg _
  have hℓ_pos : (0 : ℝ) < 1 / (ℓ : ℝ) := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity
  rw [radfordT_def, mul_lt_mul_iff_right₀ (Real.exp_pos 1)]
  constructor
  · intro h
    have hr := Real.rpow_lt_rpow (pow_nonneg ha.le ℓ) h hℓ_pos
    rwa [(rpow_inv_nat_cancel ha.le hℓ).1] at hr
  · intro h
    have hp := pow_lt_pow_left₀ h ha.le (by omega : ℓ ≠ 0)
    rwa [(rpow_inv_nat_cancel hfac hℓ).2] at hp

/-- For every real number $a > 1$, there exists a positive integer $n \ge 1$ such that
$a^n < n!$. -/
theorem exists_pow_lt_factorial {a : ℝ} (ha : 1 < a) :
    ∃ n : ℕ, 1 ≤ n ∧ a ^ n < (n.factorial : ℝ) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let n : ℕ := ⌊Real.exp 1 * a⌋₊ + 1
  have hn1 : 1 ≤ n := by omega
  refine ⟨n, hn1, (pow_lt_factorial_iff_lt_radfordT ha_pos hn1).mpr ?_⟩
  have hlt : Real.exp 1 * a < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one (Real.exp 1 * a)
  have hsig : (2 : ℝ) ≤ (sigma n : ℝ) := by exact_mod_cast two_le_sigma hn1
  have hT := (radfordT_bounds_sigma n).1
  linarith

/-- For every real number $a > 1$, there exists a positive integer $\ell \ge 1$ such that
$a^\ell \le \ell!$. -/
theorem exists_pow_le_factorial {a : ℝ} (ha : 1 < a) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ a ^ ℓ ≤ (ℓ.factorial : ℝ) := by
  obtain ⟨n, hn1, hlt⟩ := exists_pow_lt_factorial ha
  exact ⟨n, hn1, hlt.le⟩

/-! ### The minimal exponent $n_a$ (`minFactorialPow`) and interval index $n \ge 2$ -/

/-- For $a \in \mathbb{R}$, `minFactorialPow a` ($n_a$) is the smallest positive integer $\ell$
satisfying $a^\ell \le \ell!$, defined via the natural-number infimum. -/
noncomputable def minFactorialPow (a : ℝ) : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ a ^ ℓ ≤ (ℓ.factorial : ℝ)}

/-- Definitional unfolding of `minFactorialPow`. -/
theorem minFactorialPow_def (a : ℝ) :
    minFactorialPow a = sInf {ℓ : ℕ | 1 ≤ ℓ ∧ a ^ ℓ ≤ (ℓ.factorial : ℝ)} := by rfl

/-- For every $a > 1$, `minFactorialPow a` is the least element of
$\{\ell \in \mathbb{N} \mid 1 \le \ell \text{ and } a^\ell \le \ell!\}$. -/
theorem isLeast_minFactorialPow {a : ℝ} (ha : 1 < a) :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ a ^ ℓ ≤ (ℓ.factorial : ℝ)} (minFactorialPow a) := by
  rw [minFactorialPow_def]
  exact ⟨Nat.sInf_mem (exists_pow_le_factorial ha), fun _ h ↦ Nat.sInf_le h⟩

/-- For every $a > 1$, $1 \le \mathrm{minFactorialPow}(a)$. -/
theorem one_le_minFactorialPow {a : ℝ} (ha : 1 < a) : 1 ≤ minFactorialPow a :=
  (isLeast_minFactorialPow ha).1.1

/-- For every $a > 1$, $a^{\mathrm{minFactorialPow}(a)} \le (\mathrm{minFactorialPow}(a))!$. -/
theorem pow_minFactorialPow_le_factorial {a : ℝ} (ha : 1 < a) :
    a ^ minFactorialPow a ≤ ((minFactorialPow a).factorial : ℝ) :=
  (isLeast_minFactorialPow ha).1.2

/-- If $1 \le \ell$ and $a^\ell \le \ell!$, then $\mathrm{minFactorialPow}(a) \le \ell$. -/
theorem minFactorialPow_le_of_pow_le_factorial {a : ℝ} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : a ^ ℓ ≤ (ℓ.factorial : ℝ)) : minFactorialPow a ≤ ℓ := by
  rw [minFactorialPow_def]
  exact Nat.sInf_le ⟨hℓ1, hℓ⟩

/-- For every $a \in \mathbb{R}$ and positive integer $\ell < \mathrm{minFactorialPow}(a)$,
$\ell! < a^\ell$. -/
theorem factorial_lt_pow_of_lt_minFactorialPow {a : ℝ} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ < minFactorialPow a) : (ℓ.factorial : ℝ) < a ^ ℓ := by
  by_contra hge
  push Not at hge
  exact (minFactorialPow_le_of_pow_le_factorial hℓ1 hge).not_gt hℓ

/-- For every $a > 1$, $2 \le \mathrm{minFactorialPow}(a)$ since $a^1 = a > 1 = 1!$. -/
theorem two_le_minFactorialPow {a : ℝ} (ha : 1 < a) : 2 ≤ minFactorialPow a := by
  have h1 : 1 ≤ minFactorialPow a := one_le_minFactorialPow ha
  by_contra hlt
  have heq : minFactorialPow a = 1 := by omega
  have hle := pow_minFactorialPow_le_factorial ha
  rw [heq, pow_one, Nat.factorial_one, Nat.cast_one] at hle
  linarith

/-- Order characterization of `minFactorialPow a` for $a > 1$: $\mathrm{minFactorialPow}(a) = m$
if and only if $1 \le m$, $a^m \le m!$, and $\ell! < a^\ell$ for all $1 \le \ell < m$. -/
theorem minFactorialPow_eq_iff {a : ℝ} {m : ℕ} (ha : 1 < a) :
    minFactorialPow a = m ↔
      (1 ≤ m ∧ a ^ m ≤ (m.factorial : ℝ)) ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < m → (ℓ.factorial : ℝ) < a ^ ℓ := by
  constructor
  · rintro rfl
    exact ⟨⟨one_le_minFactorialPow ha, pow_minFactorialPow_le_factorial ha⟩,
      fun _ hℓ1 hℓ ↦ factorial_lt_pow_of_lt_minFactorialPow hℓ1 hℓ⟩
  · rintro ⟨⟨hm1, hle⟩, hlt⟩
    have hmin_le : minFactorialPow a ≤ m := minFactorialPow_le_of_pow_le_factorial hm1 hle
    rcases eq_or_lt_of_le hmin_le with heq | hmin_lt
    · exact heq
    · exfalso
      exact (pow_minFactorialPow_le_factorial ha).not_gt
        (hlt (minFactorialPow a) (one_le_minFactorialPow ha) hmin_lt)

/-- Monotonicity of `minFactorialPow` on $(1, \infty)$: if $1 < a \le b$, then
$\mathrm{minFactorialPow}(a) \le \mathrm{minFactorialPow}(b)$. -/
theorem minFactorialPow_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    minFactorialPow a ≤ minFactorialPow b := by
  have hb : 1 < b := ha.trans_le hab
  refine minFactorialPow_le_of_pow_le_factorial (one_le_minFactorialPow hb) ?_
  exact (pow_le_pow_left₀ (zero_lt_one.trans ha).le hab _).trans
    (pow_minFactorialPow_le_factorial hb)

/-- For every real number $a > 1$, there exists a unique integer $n \ge 2$ such that
$\frac{n}{e} < a \le \frac{n + 1}{e}$. -/
theorem existsUnique_nat_div_exp_lt_le {a : ℝ} (ha : 1 < a) :
    ∃! n : ℕ, 2 ≤ n ∧ (n : ℝ) / Real.exp 1 < a ∧ a ≤ ((n : ℝ) + 1) / Real.exp 1 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hea_gt2 : (2 : ℝ) < Real.exp 1 * a := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith
  let m : ℕ := ⌈Real.exp 1 * a⌉₊
  have hm_gt2 : 2 < m := Nat.lt_ceil.mpr hea_gt2
  refine ⟨m - 1, ⟨by omega, ?_, ?_⟩, fun k ⟨_, hk_lo, hk_hi⟩ ↦ ?_⟩
  · rw [div_lt_iff₀ he_pos]
    by_contra hle
    push Not at hle
    have hceil : m ≤ m - 1 := Nat.ceil_le.mpr (by simpa [mul_comm] using hle)
    omega
  · rw [le_div_iff₀ he_pos]
    have hceil : Real.exp 1 * a ≤ (m : ℝ) := Nat.le_ceil (Real.exp 1 * a)
    have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast (show m - 1 + 1 = m by omega)
    linarith
  · have hk1 : (k : ℝ) < Real.exp 1 * a := by
      have h := (div_lt_iff₀ he_pos).mp hk_lo
      linarith
    have hk2 : Real.exp 1 * a ≤ (k : ℝ) + 1 := by
      have h := (le_div_iff₀ he_pos).mp hk_hi
      linarith
    have hm1 : ((m - 1 : ℕ) : ℝ) < Real.exp 1 * a := by
      by_contra hle
      push Not at hle
      have hceil : m ≤ m - 1 := Nat.ceil_le.mpr hle
      omega
    have hm2 : Real.exp 1 * a ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
      have hceil : Real.exp 1 * a ≤ (m : ℝ) := Nat.le_ceil (Real.exp 1 * a)
      have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast (show m - 1 + 1 = m by omega)
      linarith
    have hlt1 : k < (m - 1) + 1 := by exact_mod_cast (by linarith : (k : ℝ) < ((m - 1 : ℕ) : ℝ) + 1)
    have hlt2 : m - 1 < k + 1 := by exact_mod_cast (by linarith : ((m - 1 : ℕ) : ℝ) < (k : ℝ) + 1)
    omega

/-- For every real number $a > 1$, there exists an integer $n \ge 2$ such that
$\frac{n}{e} < a \le \frac{n + 1}{e}$. -/
theorem exists_nat_div_exp_lt_le {a : ℝ} (ha : 1 < a) :
    ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) / Real.exp 1 < a ∧ a ≤ ((n : ℝ) + 1) / Real.exp 1 :=
  (existsUnique_nat_div_exp_lt_le ha).exists

/-- Explicit ceiling formula for the unique interval index of $a > 1$: an integer $n \in \mathbb{N}$
satisfies $2 \le n$ and $\frac{n}{e} < a \le \frac{n + 1}{e}$ if and only if
$n = \lceil e \cdot a \rceil_+ - 1$. -/
theorem nat_div_exp_lt_le_iff_eq_ceil_sub_one {a : ℝ} {n : ℕ} (ha : 1 < a) :
    (2 ≤ n ∧ (n : ℝ) / Real.exp 1 < a ∧ a ≤ ((n : ℝ) + 1) / Real.exp 1) ↔
      n = ⌈Real.exp 1 * a⌉₊ - 1 := by
  obtain ⟨m, hm, huniq⟩ := existsUnique_nat_div_exp_lt_le ha
  have hm_eq : m = ⌈Real.exp 1 * a⌉₊ - 1 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlo : (m : ℝ) < Real.exp 1 * a := by linarith [(div_lt_iff₀ he_pos).mp hm.2.1]
    have hhi : Real.exp 1 * a ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(le_div_iff₀ he_pos).mp hm.2.2]
    have hc1 : m + 1 ≤ ⌈Real.exp 1 * a⌉₊ := Nat.lt_ceil.mpr hlo
    have hc2 : ⌈Real.exp 1 * a⌉₊ ≤ m + 1 := Nat.ceil_le.mpr hhi
    omega
  rw [← hm_eq]
  exact ⟨fun hn ↦ huniq n hn, fun h ↦ h ▸ hm⟩

/-! ### Linear upper bounds on $\sigma_n$ and the three-value minimality theorem -/

/-- Linear upper bound $3 \sigma_n \le 2n + 9$ for every integer $n \ge 2$. -/
theorem three_mul_sigma_le_two_mul_add_nine {n : ℕ} (hn : 2 ≤ n) :
    3 * sigma n ≤ 2 * (n : ℤ) + 9 := by
  set x : ℝ := (n : ℝ)
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx_half : 1 / 2 < x := by linarith
  have hlog_lt : Real.log (2 * x) < (x + 1) / 2 := by
    have hsplit : 2 * x = (2 : ℝ) ^ 2 * (x / 2) := by ring
    have hx_div_pos : 0 < x / 2 := by linarith
    rw [hsplit, Real.log_mul (by norm_num) hx_div_pos.ne', Real.log_pow]
    push_cast
    have hl2 : Real.log 2 < 3 / 4 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlx : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos hx_div_pos
    linarith
  have hsub_pos : 0 < 2 * x - Real.log (2 * x) := by linarith
  have hqr_lt : Real.log (2 * x) * radfordQR x < (2 * x + 6) / 3 := by
    rw [log_mul_radfordQR_eq hx_half, div_lt_div_iff₀ hsub_pos (by norm_num)]
    have hmul : (5 * x + 6) * Real.log (2 * x) < (5 * x + 6) * ((x + 1) / 2) :=
      mul_lt_mul_of_pos_left hlog_lt (by linarith)
    nlinarith
  have hsig_lt : (sigma n : ℝ) < (2 * x + 9) / 3 := by
    linarith [sigma_lt_log_mul_radfordQR_add_one hn]
  have h3 : ((3 * sigma n : ℤ) : ℝ) < ((2 * (n : ℤ) + 9 : ℤ) : ℝ) := by
    push_cast
    dsimp [x] at hsig_lt
    linarith
  have h3_int : 3 * sigma n < 2 * (n : ℤ) + 9 := by exact_mod_cast h3
  omega

/-- For every integer $n \ge 2$, $\sigma_n \le n$. -/
theorem sigma_le_natCast {n : ℕ} (hn : 2 ≤ n) : sigma n ≤ (n : ℤ) := by
  by_cases hn3 : n ≤ 3
  · have h2 := sigma_eq_two_of_le_three (by omega) hn3
    omega
  · by_cases hn54 : n ≤ 54
    · have h3 := sigma_eq_three_of_le_54 (by omega) hn54
      omega
    · have hlin := three_mul_sigma_le_two_mul_add_nine hn
      omega

private theorem radfordT_add_lt_radfordT {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) :
    radfordT ℓ + (d : ℝ) < radfordT (ℓ + d) := by
  induction hd with
  | refl =>
      have h1 := one_lt_radfordS hℓ
      rw [radfordS_def] at h1
      push_cast
      linarith
  | @step k hk ih =>
      have hs := one_lt_radfordS (n := ℓ + k) (by omega)
      rw [radfordS_def] at hs
      rw [show ℓ + (k + 1) = ℓ + k + 1 by omega]
      push_cast
      linarith

private theorem radfordT_sub_le_mul_one_add_half_div {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    radfordT (m + d) - radfordT m ≤ (d : ℝ) * (1 + (1 / 2 : ℝ) / m) := by
  induction d with
  | zero => simp
  | succ s ih =>
      have hs := radfordS_lt_one_add_half_div (n := m + s) (by omega)
      rw [radfordS_def] at hs
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hms_le : (1 / 2 : ℝ) / ((m + s : ℕ) : ℝ) ≤ (1 / 2 : ℝ) / m := by
        refine div_le_div_of_nonneg_left (by norm_num) hm_pos ?_
        exact_mod_cast Nat.le_add_right m s
      rw [show m + (s + 1) = m + s + 1 by omega]
      push_cast
      linarith

/-- Explicit integer enclosure $n - \sigma_n + 1 \le n_a \le n - \sigma_n + 3$ whenever $a > 1$,
$n \ge 2$, and $\frac{n}{e} < a \le \frac{n + 1}{e}$. -/
theorem minFactorialPow_bounds_sub_sigma {a : ℝ} {n : ℕ} (ha : 1 < a) (hn : 2 ≤ n)
    (hna_lo : (n : ℝ) / Real.exp 1 < a) (hna_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1) :
    (n : ℤ) - sigma n + 1 ≤ (minFactorialPow a : ℤ) ∧
      (minFactorialPow a : ℤ) ≤ (n : ℤ) - sigma n + 3 := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hea_gt : (n : ℝ) < Real.exp 1 * a := by linarith [(div_lt_iff₀ he_pos).mp hna_lo]
  have hea_le : Real.exp 1 * a ≤ (n : ℝ) + 1 := by linarith [(le_div_iff₀ he_pos).mp hna_hi]
  have hsig_ge2 : 2 ≤ sigma n := two_le_sigma (by omega)
  have hsig_le_n : sigma n ≤ (n : ℤ) := sigma_le_natCast hn
  refine ⟨?_, ?_⟩
  · set ℓ : ℕ := minFactorialPow a
    have hℓ1 : 1 ≤ ℓ := one_le_minFactorialPow ha
    have hTℓ_ge : Real.exp 1 * a ≤ radfordT ℓ :=
      (pow_le_factorial_iff_le_radfordT ha_pos hℓ1).mp (pow_minFactorialPow_le_factorial ha)
    by_contra hlt
    push Not at hlt
    have hℓ_le_sub : (ℓ : ℤ) ≤ (n : ℤ) - sigma n := by omega
    have hℓ_lt_n : ℓ < n := by omega
    have hstep := radfordT_add_lt_radfordT hℓ1 (d := n - ℓ) (by omega)
    rw [show ℓ + (n - ℓ) = n by omega, Nat.cast_sub hℓ_lt_n.le] at hstep
    have hTn_lt := (radfordT_bounds_sigma n).2
    have hsub_real : (ℓ : ℝ) + (sigma n : ℝ) ≤ (n : ℝ) := by
      have : ((ℓ + sigma n : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (ℓ : ℤ) + sigma n ≤ n)
      simpa using this
    linarith
  · let k : ℕ := (sigma n).toNat
    have hk_cast : (k : ℤ) = sigma n := Int.toNat_of_nonneg (by omega)
    have hk_ge2 : 2 ≤ k := by omega
    have hk_le_n : k ≤ n := by omega
    let m : ℕ := n - k + 3
    have hm1 : 1 ≤ m := by omega
    have hm_int : (m : ℤ) = (n : ℤ) - sigma n + 3 := by
      dsimp [m]
      omega
    suffices hTm : (n : ℝ) + 1 ≤ radfordT m by
      have hpow : a ^ m ≤ (m.factorial : ℝ) :=
        (pow_le_factorial_iff_le_radfordT ha_pos hm1).mpr (hea_le.trans hTm)
      have hle : minFactorialPow a ≤ m := minFactorialPow_le_of_pow_le_factorial hm1 hpow
      have hle_int : (minFactorialPow a : ℤ) ≤ (m : ℤ) := by exact_mod_cast hle
      omega
    rcases eq_or_lt_of_le hk_ge2 with hk2 | hk3
    · have hm_eq : m = n + 1 := by dsimp [m]; omega
      have hsig_eq2 : (sigma n : ℝ) = 2 := by
        have : sigma n = 2 := by omega
        exact_mod_cast this
      have hTn := (radfordT_bounds_sigma n).1
      have hSn := one_lt_radfordS (n := n) (by omega)
      rw [radfordS_def] at hSn
      rw [hm_eq]
      linarith
    · have hk_ge3 : 3 ≤ k := by omega
      have hsum := radfordT_sub_le_mul_one_add_half_div hm1 (k - 3)
      have hmd : m + (k - 3) = n := by dsimp [m]; omega
      rw [hmd] at hsum
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hk3_cast : ((k - 3 : ℕ) : ℝ) = (sigma n : ℝ) - 3 := by
        rw [Nat.cast_sub hk_ge3]
        push_cast
        have : (k : ℝ) = (sigma n : ℝ) := by exact_mod_cast hk_cast
        linarith
      have hm_cast : (m : ℝ) = (n : ℝ) - (sigma n : ℝ) + 3 := by
        have : ((m : ℤ) : ℝ) = (((n : ℤ) - sigma n + 3 : ℤ) : ℝ) := by exact_mod_cast hm_int
        push_cast at this
        exact this
      have hlin_real : 3 * (sigma n : ℝ) ≤ 2 * (n : ℝ) + 9 := by
        have := three_mul_sigma_le_two_mul_add_nine hn
        exact_mod_cast this
      have hdiv_le_one : ((sigma n : ℝ) - 3) * ((1 / 2 : ℝ) / m) ≤ 1 := by
        rw [show ((sigma n : ℝ) - 3) * ((1 / 2 : ℝ) / m) =
            ((sigma n : ℝ) - 3) / (2 * (m : ℝ)) by ring,
          div_le_one (by positivity)]
        linarith
      have hdiff_le : radfordT n - radfordT m ≤ (sigma n : ℝ) - 2 := by
        rw [hk3_cast, mul_add, mul_one] at hsum
        linarith
      have hTn := (radfordT_bounds_sigma n).1
      linarith

/-- For every real $a > 1$ and integer $n \ge 2$ satisfying $\frac{n}{e} < a \le \frac{n + 1}{e}$,
the minimal positive integer $n_a = \mathrm{minFactorialPow}(a)$ with $a^{n_a} \le n_a!$ satisfies
$n_a = n - \sigma_n + r$ for some $r \in \{1, 2, 3\}$. -/
theorem minFactorialPow_eq_sub_sigma_add {a : ℝ} {n : ℕ} (ha : 1 < a) (hn : 2 ≤ n)
    (hna_lo : (n : ℝ) / Real.exp 1 < a) (hna_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1) :
    ∃ r ∈ ({1, 2, 3} : Set ℤ), (minFactorialPow a : ℤ) = (n : ℤ) - sigma n + r := by
  obtain ⟨hlo, hhi⟩ := minFactorialPow_bounds_sub_sigma ha hn hna_lo hna_hi
  refine ⟨(minFactorialPow a : ℤ) - ((n : ℤ) - sigma n), ?_, by omega⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

/-- Unconditional combined form of the minimal exponent formula: for every real $a > 1$, there
exist an integer $n \ge 2$ with $\frac{n}{e} < a \le \frac{n + 1}{e}$ and a shift
$r \in \{1, 2, 3\}$ such that $\mathrm{minFactorialPow}(a) = n - \sigma_n + r$. -/
theorem exists_nat_minFactorialPow_eq_sub_sigma_add {a : ℝ} (ha : 1 < a) :
    ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) / Real.exp 1 < a ∧ a ≤ ((n : ℝ) + 1) / Real.exp 1 ∧
      ∃ r ∈ ({1, 2, 3} : Set ℤ), (minFactorialPow a : ℤ) = (n : ℤ) - sigma n + r := by
  obtain ⟨n, hn2, hlo, hhi⟩ := exists_nat_div_exp_lt_le ha
  exact ⟨n, hn2, hlo, hhi, minFactorialPow_eq_sub_sigma_add ha hn2 hlo hhi⟩

/-! ### Explicit evaluations and sharpness witnesses for all three shifts $r \in \{1, 2, 3\}$ -/

/-- Explicit evaluation $\mathrm{minFactorialPow}(6/5) = 2$. -/
theorem minFactorialPow_six_fifths : minFactorialPow (6 / 5) = 2 := by
  rw [minFactorialPow_eq_iff (by norm_num)]
  refine ⟨⟨by decide, by norm_num⟩, fun ℓ hℓ1 hℓ2 ↦ ?_⟩
  have hℓ : ℓ = 1 := by omega
  subst hℓ
  norm_num

/-- Explicit evaluation $\mathrm{minFactorialPow}(11/10) = 2$. -/
theorem minFactorialPow_eleven_tenths : minFactorialPow (11 / 10) = 2 := by
  rw [minFactorialPow_eq_iff (by norm_num)]
  refine ⟨⟨by decide, by norm_num⟩, fun ℓ hℓ1 hℓ2 ↦ ?_⟩
  have hℓ : ℓ = 1 := by omega
  subst hℓ
  norm_num

/-- Explicit evaluation $\mathrm{minFactorialPow}(183/100) = 4$. -/
theorem minFactorialPow_183_hundredths : minFactorialPow (183 / 100) = 4 := by
  rw [minFactorialPow_eq_iff (by norm_num)]
  refine ⟨⟨by decide, by norm_num⟩, fun ℓ hℓ1 hℓ4 ↦ ?_⟩
  have hcases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num

/-- Intended-domain witness at $a = 6 / 5$, $n = 3$ realizing the shift $r = 1$ in
$\mathrm{minFactorialPow}(a) = n - \sigma_n + r$. -/
theorem minFactorialPow_shift_one_witness :
    1 < (6 / 5 : ℝ) ∧ 2 ≤ 3 ∧ (3 : ℝ) / Real.exp 1 < 6 / 5 ∧
      (6 / 5 : ℝ) ≤ (3 + 1 : ℝ) / Real.exp 1 ∧ minFactorialPow (6 / 5) = 2 ∧
      (minFactorialPow (6 / 5) : ℤ) = 3 - sigma 3 + 1 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨by norm_num, by decide, ?_, ?_, minFactorialPow_six_fifths, ?_⟩
  · rw [div_lt_iff₀ he_pos]
    linarith [Real.exp_one_gt_d9]
  · rw [le_div_iff₀ he_pos]
    linarith [Real.exp_one_lt_d9]
  · rw [minFactorialPow_six_fifths, sigma_three]
    norm_num

/-- Intended-domain witness at $a = 11 / 10$, $n = 2$ realizing the shift $r = 2$ in
$\mathrm{minFactorialPow}(a) = n - \sigma_n + r$. -/
theorem minFactorialPow_shift_two_witness :
    1 < (11 / 10 : ℝ) ∧ 2 ≤ 2 ∧ (2 : ℝ) / Real.exp 1 < 11 / 10 ∧
      (11 / 10 : ℝ) ≤ (2 + 1 : ℝ) / Real.exp 1 ∧ minFactorialPow (11 / 10) = 2 ∧
      (minFactorialPow (11 / 10) : ℤ) = 2 - sigma 2 + 2 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨by norm_num, by decide, ?_, ?_, minFactorialPow_eleven_tenths, ?_⟩
  · rw [div_lt_iff₀ he_pos]
    linarith [Real.exp_one_gt_d9]
  · rw [le_div_iff₀ he_pos]
    linarith [Real.exp_one_lt_d9]
  · rw [minFactorialPow_eleven_tenths, sigma_two]
    norm_num

/-- Intended-domain witness at $a = 183 / 100$, $n = 4$ realizing the shift $r = 3$ in
$\mathrm{minFactorialPow}(a) = n - \sigma_n + r$. -/
theorem minFactorialPow_shift_three_witness :
    1 < (183 / 100 : ℝ) ∧ 2 ≤ 4 ∧ (4 : ℝ) / Real.exp 1 < 183 / 100 ∧
      (183 / 100 : ℝ) ≤ (4 + 1 : ℝ) / Real.exp 1 ∧ minFactorialPow (183 / 100) = 4 ∧
      (minFactorialPow (183 / 100) : ℤ) = 4 - sigma 4 + 3 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨by norm_num, by decide, ?_, ?_, minFactorialPow_183_hundredths, ?_⟩
  · rw [div_lt_iff₀ he_pos]
    linarith [Real.exp_one_gt_d9]
  · rw [le_div_iff₀ he_pos]
    linarith [Real.exp_one_lt_d9]
  · rw [minFactorialPow_183_hundredths, sigma_four]
    norm_num

/-- Sharpness of the shift set $\{1, 2, 3\}$: every shift $r \in \{1, 2, 3\}$ is attained by some
real $a > 1$ and integer $n \ge 2$ satisfying $\frac{n}{e} < a \le \frac{n + 1}{e}$ and
$\mathrm{minFactorialPow}(a) = n - \sigma_n + r$. -/
theorem exists_minFactorialPow_eq_sub_sigma_add_of_mem {r : ℤ}
    (hr : r ∈ ({1, 2, 3} : Set ℤ)) :
    ∃ (a : ℝ) (n : ℕ), 1 < a ∧ 2 ≤ n ∧ (n : ℝ) / Real.exp 1 < a ∧
      a ≤ ((n : ℝ) + 1) / Real.exp 1 ∧ (minFactorialPow a : ℤ) = (n : ℤ) - sigma n + r := by
  simp only [mem_insert_iff, mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨h1, h2, h3, h4, _, h6⟩ := minFactorialPow_shift_one_witness
    exact ⟨6 / 5, 3, h1, h2, by simpa using h3, by simpa using h4, by simpa using h6⟩
  · obtain ⟨h1, h2, h3, h4, _, h6⟩ := minFactorialPow_shift_two_witness
    exact ⟨11 / 10, 2, h1, h2, by simpa using h3, by simpa using h4, by simpa using h6⟩
  · obtain ⟨h1, h2, h3, h4, _, h6⟩ := minFactorialPow_shift_three_witness
    exact ⟨183 / 100, 4, h1, h2, by simpa using h3, by simpa using h4, by simpa using h6⟩

end Papers.arxiv_2106_02109
