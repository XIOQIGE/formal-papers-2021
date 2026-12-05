module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Base-10 Digit Concatenation and Reduction to the Associate Pell Equation

This module formalizes Section 1 of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`).

## Main declarations

- `Papers.«arxiv-2103.05306».delta`: the base-10 floor logarithm
  $\delta(x) = \lfloor \log_{10} x \rfloor$.
- `Papers.«arxiv-2103.05306».concat`: base-10 concatenation $a \circ b = 10^{s+1} a + b$ of positive
  natural numbers $a, b$, proved equal to `Nat.ofDigits 10 (Nat.digits 10 b ++ Nat.digits 10 a)`.
- `Papers.«arxiv-2103.05306».concat_ratio_iff`, `Papers.«arxiv-2103.05306».factorial_ratio_eq`,
  `Papers.«arxiv-2103.05306».factorial_concat_ratio_iff`: Section 1 factorial simplification and
  Lemma 1 (`\label{t=1}`), showing that for integers $x > y \ge 1$,
  $x!\,(y + 1)! / (y!\,(x + 1)!) = (y + 1) / (x + 1) = (x \circ (y + 1)) / (y \circ (x + 1))$
  holds if and only if $x(x + 1) = 10y(y + 1)$ and $\delta(x + 1) = \delta(y + 1) + 1$.
- `Papers.«arxiv-2103.05306».solSet`, `Papers.«arxiv-2103.05306».concatSolSet`, and
  `Papers.«arxiv-2103.05306».solSeq`: the Pell-type solution set $\mathcal{S}$, the concatenating
  solution set $\mathcal{C}$, and the recursive sequence $(x_n, y_n)_{n \ge 1}$.

## Source correspondence

- `main.tex`, Section 1 (`\label{original}`, `\label{t=1}`,
  `\label{main}`), lines 75–217.
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

/-- The base-10 floor logarithm $\delta(x) = \lfloor \log_{10} x \rfloor$, so that
$\delta(x) + 1$ counts the base-10 digits of $\lfloor x \rfloor$ for $x \ge 1$. -/
noncomputable def delta (x : ℝ) : ℤ := ⌊Real.logb 10 x⌋

/-- Definitional unfolding of `delta`. -/
lemma delta_def (x : ℝ) : delta x = ⌊Real.logb 10 x⌋ := rfl

/-- Base-10 string concatenation $a \circ b = 10^{s+1} a + b$ of two natural numbers, where
$s + 1 = (\mathrm{Nat.digits}\ 10\ b).\mathrm{length}$ is the base-10 digit length of $b$. -/
def concat (a b : ℕ) : ℕ := a * 10 ^ (Nat.digits 10 b).length + b

/-- Definitional unfolding of `concat`. -/
lemma concat_def (a b : ℕ) : concat a b = a * 10 ^ (Nat.digits 10 b).length + b := rfl

/-- Concatenating base-10 digit lists corresponds to `concat`. -/
theorem ofDigits_digits_append_digits (a b : ℕ) :
    Nat.ofDigits 10 (Nat.digits 10 b ++ Nat.digits 10 a) = concat a b := by
  rw [Nat.digits_append_digits (by decide : 0 < 10),
    Nat.ofDigits_digits, concat_def, add_comm, mul_comm]

/-- For positive $b \ge 1$, `concat a b` equals $10^{\mathrm{Nat.log}\ 10\ b + 1} a + b$. -/
theorem concat_eq_mul_ten_pow_log_succ (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    concat a b = 10 ^ (Nat.log 10 b + 1) * a + b := by
  rw [concat_def, Nat.length_digits 10 b (by decide) (by omega), mul_comm]

/-- Exact characterization of `delta x = k` for $x > 0$ and $k \in \mathbb{Z}$. -/
theorem delta_eq_iff {x : ℝ} (hx : 0 < x) (k : ℤ) :
    delta x = k ↔ (10 : ℝ) ^ k ≤ x ∧ x < (10 : ℝ) ^ (k + 1) := by
  rw [delta_def, Int.floor_eq_iff, Real.le_logb_iff_rpow_le (by norm_num) hx,
    Real.logb_lt_iff_lt_rpow (by norm_num) hx]
  norm_cast

/-- Base-10 digit length of a positive natural number $n \ge 1$ in terms of `delta`. -/
theorem delta_natCast_eq_log {n : ℕ} (hn : 1 ≤ n) :
    delta (n : ℝ) = (Nat.log 10 n : ℤ) := by
  rw [delta_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · exact_mod_cast Nat.pow_log_le_self 10 (by omega)
  · exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n

/-- Monotonicity of `delta` on positive real numbers. -/
theorem delta_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : delta x ≤ delta y :=
  Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

/-- For $n \ge 1$, `delta n` equals `((Nat.digits 10 n).length : ℤ) - 1`. -/
theorem delta_natCast_add_one_eq_length_digits {n : ℕ} (hn : 1 ≤ n) :
    delta (n : ℝ) + 1 = ((Nat.digits 10 n).length : ℤ) := by
  rw [delta_natCast_eq_log hn, Nat.length_digits 10 n (by decide) (by omega)]
  push_cast
  ring

/-- The motivating concatenation example $783 \circ 56 = 78356$ from Section 1. -/
example : concat 783 56 = 78356 := by decide

/-- The seven concatenated-integer identities from the motivating WhatsApp message
(`\label{WA}`, `main.tex` lines 92–98). -/
theorem whatsapp_message_identities :
    ((6 + 1 : ℚ) / (20 + 1) = (concat 20 (6 + 1) : ℚ) / (concat 6 (20 + 1)) ∧
      (concat 20 (6 + 1) : ℚ) / (concat 6 (20 + 1)) = 1 / 3) ∧
    ((55 + 1 : ℚ) / (175 + 1) = (concat 175 (55 + 1) : ℚ) / (concat 55 (175 + 1)) ∧
      (concat 175 (55 + 1) : ℚ) / (concat 55 (175 + 1)) = 7 / 22) ∧
    ((474 + 1 : ℚ) / (1500 + 1) = (concat 1500 (474 + 1) : ℚ) / (concat 474 (1500 + 1)) ∧
      (concat 1500 (474 + 1) : ℚ) / (concat 474 (1500 + 1)) = 25 / 79) ∧
    ((9360 + 1 : ℚ) / (29600 + 1) = (concat 29600 (9360 + 1) : ℚ) / (concat 9360 (29600 + 1)) ∧
      (concat 29600 (9360 + 1) : ℚ) / (concat 9360 (29600 + 1)) = 37 / 117) ∧
    ((80029 + 1 : ℚ) / (253075 + 1) =
        (concat 253075 (80029 + 1) : ℚ) / (concat 80029 (253075 + 1)) ∧
      (concat 253075 (80029 + 1) : ℚ) / (concat 80029 (253075 + 1)) = 265 / 838) ∧
    ((355452 + 1 : ℚ) / (1124039 + 1) =
        (concat 1124039 (355452 + 1) : ℚ) / (concat 355452 (1124039 + 1)) ∧
      (concat 1124039 (355452 + 1) : ℚ) / (concat 355452 (1124039 + 1)) = 721 / 2280) ∧
    ((684228 + 1 : ℚ) / (2163720 + 1) =
        (concat 2163720 (684228 + 1) : ℚ) / (concat 684228 (2163720 + 1)) ∧
      (concat 2163720 (684228 + 1) : ℚ) / (concat 684228 (2163720 + 1)) = 949 / 3001) := by
  have h1 : concat 20 7 = 207 ∧ concat 6 21 = 621 := by decide
  have h2 : concat 175 56 = 17556 ∧ concat 55 176 = 55176 := by decide
  have h3 : concat 1500 475 = 1500475 ∧ concat 474 1501 = 4741501 := by decide
  have h4 : concat 29600 9361 = 296009361 ∧ concat 9360 29601 = 936029601 := by decide
  have h5 : concat 253075 80030 = 25307580030 ∧ concat 80029 253076 = 80029253076 := by decide
  have h6 : concat 1124039 355453 = 1124039355453 ∧
      concat 355452 1124040 = 3554521124040 := by decide
  have h7 : concat 2163720 684229 = 2163720684229 ∧
      concat 684228 2163721 = 6842282163721 := by decide
  norm_num [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

/-- Boundary case $y = 0$ (`main.tex` lines 132–137):
$\frac{1}{x + 1} = \frac{x \circ 1}{0 \circ (x + 1)}$ holds if and only if $x = 0$. -/
theorem concat_ratio_zero_right_iff (x : ℕ) :
    ((1 : ℚ) / (x + 1) = (concat x 1 : ℚ) / (concat 0 (x + 1))) ↔ x = 0 := by
  have hc0 : concat 0 (x + 1) = x + 1 := by simp [concat_def]
  have hc1 : concat x 1 = 10 * x + 1 := by
    rw [concat_def, show Nat.digits 10 1 = [1] by decide]
    simp [mul_comm]
  rw [hc0, hc1]
  push_cast
  have hden : (x : ℚ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden]
  constructor
  · intro h
    have h1 : (1 : ℚ) = 10 * (x : ℚ) + 1 := mul_right_cancel₀ hden h
    have hx : (x : ℚ) = 0 := by linarith
    exact_mod_cast hx
  · rintro rfl
    norm_num

/-- Diagonal boundary case $x = y$ (`main.tex` line 137): Equation (1) is a tautology with
ratio $1$. -/
theorem concat_ratio_self (x : ℕ) :
    ((x + 1 : ℚ) / (x + 1) = (concat x (x + 1) : ℚ) / (concat x (x + 1))) ∧
      (x + 1 : ℚ) / (x + 1) = 1 := by
  have hden : (x + 1 : ℚ) ≠ 0 := by positivity
  have hcden : (concat x (x + 1) : ℚ) ≠ 0 := by
    rw [concat_eq_mul_ten_pow_log_succ x (by omega)]
    positivity
  exact ⟨(div_self hden).trans (div_self hcden).symm, div_self hden⟩

private lemma mul_succ_lt_ten_pow_two_mul_add_two {r : ℕ} {x : ℕ} (hx : x + 1 < 10 ^ (r + 1)) :
    x * (x + 1) < 10 ^ (2 * r + 2) := by
  have hpow : 10 ^ (2 * r + 2) = 10 ^ (r + 1) * 10 ^ (r + 1) := by
    rw [← pow_add]; ring_nf
  rw [hpow]
  exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hx

private lemma mul_succ_ge_ten_pow_two_mul {r : ℕ} {x : ℕ} (hx : 10 ^ r + 1 ≤ x + 1) :
    10 ^ (2 * r) ≤ x * (x + 1) := by
  have hpow : 10 ^ (2 * r) = 10 ^ r * 10 ^ r := by
    rw [← pow_add, two_mul]
  rw [hpow]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **Lemma 1** (`\label{t=1}`, `\label{main}`): For integers $x > y \ge 1$,
$$\frac{y+1}{x+1} = \frac{x \circ (y+1)}{y \circ (x+1)}$$
if and only if $x(x + 1) = 10y(y + 1)$ and $\delta(x + 1) = \delta(y + 1) + 1$. -/
theorem concat_ratio_iff {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x) :
    ((y + 1 : ℚ) / (x + 1) =
        (concat x (y + 1) : ℚ) / (concat y (x + 1))) ↔
      (x * (x + 1) = 10 * y * (y + 1) ∧
        delta ((x + 1 : ℕ) : ℝ) = delta ((y + 1 : ℕ) : ℝ) + 1) := by
  set r := Nat.log 10 (x + 1)
  set s := Nat.log 10 (y + 1)
  have hδx : delta ((x + 1 : ℕ) : ℝ) = (r : ℤ) := delta_natCast_eq_log (by omega)
  have hδy : delta ((y + 1 : ℕ) : ℝ) = (s : ℤ) := delta_natCast_eq_log (by omega)
  have hcx : concat x (y + 1) = 10 ^ (s + 1) * x + (y + 1) :=
    concat_eq_mul_ten_pow_log_succ x (by omega)
  have hcy : concat y (x + 1) = 10 ^ (r + 1) * y + (x + 1) :=
    concat_eq_mul_ten_pow_log_succ y (by omega)
  have hx1_pos : (0 : ℚ) < (x + 1 : ℕ) := by positivity
  have hcy_pos : (0 : ℚ) < (concat y (x + 1) : ℕ) := by
    rw [hcy]; positivity
  have hcross : ((y + 1 : ℚ) / (x + 1) =
      (concat x (y + 1) : ℚ) / (concat y (x + 1))) ↔
      10 ^ (r + 1) * y * (y + 1) = 10 ^ (s + 1) * x * (x + 1) := by
    have hq : ((y + 1 : ℚ) / (x + 1) =
        (concat x (y + 1) : ℚ) / (concat y (x + 1))) ↔
        ((y + 1 : ℕ) : ℚ) * (concat y (x + 1) : ℕ) =
          ((x + 1 : ℕ) : ℚ) * (concat x (y + 1) : ℕ) := by
      rw [div_eq_div_iff (by positivity) hcy_pos.ne']
      norm_cast
      rw [mul_comm (concat x (y + 1))]
    rw [hq]
    exact_mod_cast (show (y + 1) * concat y (x + 1) = (x + 1) * concat x (y + 1) ↔
        10 ^ (r + 1) * y * (y + 1) = 10 ^ (s + 1) * x * (x + 1) by
      rw [hcx, hcy]
      constructor <;> intro h <;> linarith)
  rw [hcross, hδx, hδy]
  constructor
  · intro heq
    have hrs : s < r := by
      by_contra! hle
      have hpow_le : 10 ^ (r + 1) ≤ 10 ^ (s + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hprod_lt : y * (y + 1) < x * (x + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hxy (by omega)
      have hstrict : 10 ^ (r + 1) * (y * (y + 1)) < 10 ^ (s + 1) * (x * (x + 1)) :=
        Nat.mul_lt_mul_of_le_of_lt' hpow_le hprod_lt (by positivity)
      linarith
    have hpow_split : 10 ^ (r + 1) = 10 ^ (s + 1) * 10 ^ (r - s) := by
      rw [← pow_add]; congr 1; omega
    have hdioph : x * (x + 1) = 10 ^ (r - s) * y * (y + 1) := by
      have hcancel : 10 ^ (s + 1) * (10 ^ (r - s) * y * (y + 1)) =
          10 ^ (s + 1) * (x * (x + 1)) := by
        calc 10 ^ (s + 1) * (10 ^ (r - s) * y * (y + 1))
            = (10 ^ (s + 1) * 10 ^ (r - s)) * y * (y + 1) := by ring
          _ = 10 ^ (r + 1) * y * (y + 1) := by rw [← hpow_split]
          _ = 10 ^ (s + 1) * x * (x + 1) := heq
          _ = 10 ^ (s + 1) * (x * (x + 1)) := by ring
      exact (Nat.mul_right_inj (Nat.pow_pos (by decide)).ne').mp hcancel.symm
    have hrx1 : 10 ^ r ≤ x + 1 ∧ x + 1 < 10 ^ (r + 1) :=
      ⟨Nat.pow_log_le_self 10 (by omega), Nat.lt_pow_succ_log_self (by decide) (x + 1)⟩
    have hsy1 : 10 ^ s ≤ y + 1 ∧ y + 1 < 10 ^ (s + 1) :=
      ⟨Nat.pow_log_le_self 10 (by omega), Nat.lt_pow_succ_log_self (by decide) (y + 1)⟩
    have hrs_eq : r = s + 1 := by
      by_cases hx_pow : x + 1 = 10 ^ r
      · have hx_val : x = 10 ^ r - 1 := by omega
        have hstep : (10 ^ r - 1) * 10 ^ s = y * (y + 1) := by
          have hcancel : 10 ^ (r - s) * ((10 ^ r - 1) * 10 ^ s) =
              10 ^ (r - s) * (y * (y + 1)) := by
            calc 10 ^ (r - s) * ((10 ^ r - 1) * 10 ^ s)
                = (10 ^ r - 1) * (10 ^ (r - s) * 10 ^ s) := by ring
              _ = (10 ^ r - 1) * 10 ^ r := by
                  rw [← pow_add, show r - s + s = r by omega]
              _ = x * (x + 1) := by rw [hx_pow, hx_val]
              _ = 10 ^ (r - s) * y * (y + 1) := hdioph
              _ = 10 ^ (r - s) * (y * (y + 1)) := by ring
          exact (Nat.mul_right_inj (Nat.pow_pos (by decide)).ne').mp hcancel
        have hy_lt : y * (y + 1) < (10 ^ (s + 1) - 1) * 10 ^ (s + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (by omega) hsy1.2
        have h10s_pos : 0 < 10 ^ s := Nat.pow_pos (by decide)
        have h10s1 : 10 ^ (s + 1) = (10 ^ (s + 1) - 1 + 1) := by
          have : 1 ≤ 10 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        have hbound : (10 ^ r - 1) * 10 ^ s < (10 ^ (s + 2) - 10) * 10 ^ s := by
          have h10 : 10 ^ (s + 1) = 10 * 10 ^ s := by rw [pow_succ']
          have h10_2 : 10 ^ (s + 2) = 100 * 10 ^ s := by
            rw [show s + 2 = 2 + s by omega, pow_add]; norm_num
          have h1s : 1 ≤ 10 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
          have h2s : 10 ≤ 10 ^ (s + 2) := by omega
          zify [h1s, h2s] at hy_lt ⊢
          nlinarith
        have hlt_pow : 10 ^ r - 1 < 10 ^ (s + 2) - 10 :=
          (Nat.mul_lt_mul_right h10s_pos).mp hbound
        have hr_lt : r < s + 2 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (by omega)
        omega
      · have hlow : 10 ^ (2 * r) ≤ x * (x + 1) :=
          mul_succ_ge_ten_pow_two_mul (by omega)
        have hy_prod : y * (y + 1) < 10 ^ (2 * s + 2) :=
          mul_succ_lt_ten_pow_two_mul_add_two hsy1.2
        have hhigh : x * (x + 1) < 10 ^ (r + s + 2) := by
          rw [hdioph]
          calc 10 ^ (r - s) * y * (y + 1)
              = 10 ^ (r - s) * (y * (y + 1)) := by ring
            _ < 10 ^ (r - s) * 10 ^ (2 * s + 2) :=
                Nat.mul_lt_mul_of_pos_left hy_prod (Nat.pow_pos (by decide))
            _ = 10 ^ (r + s + 2) := by
                rw [← pow_add]; congr 1; omega
        have hexp : 2 * r < r + s + 2 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (lt_of_le_of_lt hlow hhigh)
        omega
    refine ⟨?_, by exact_mod_cast hrs_eq⟩
    rw [hdioph, hrs_eq, show s + 1 - s = 1 by omega, pow_one]
  · rintro ⟨hdioph, hrs⟩
    have hrs_nat : r = s + 1 := by exact_mod_cast hrs
    rw [hrs_nat]
    calc 10 ^ (s + 1 + 1) * y * (y + 1)
        = 10 ^ (s + 1) * (10 * y * (y + 1)) := by rw [pow_succ]; ring
      _ = 10 ^ (s + 1) * (x * (x + 1)) := by rw [hdioph]
      _ = 10 ^ (s + 1) * x * (x + 1) := by ring

/-- Simplification of the motivating WhatsApp factorial ratio (`main.tex`, lines 112–120):
$\frac{x!\,(y + 1)!}{y!\,(x + 1)!} = \frac{y + 1}{x + 1}$. -/
theorem factorial_ratio_eq (x y : ℕ) :
    ((Nat.factorial x * Nat.factorial (y + 1) : ℕ) : ℚ) /
        ((Nat.factorial y * Nat.factorial (x + 1) : ℕ) : ℚ) =
      (y + 1 : ℚ) / (x + 1) := by
  have hden1 : ((Nat.factorial y * Nat.factorial (x + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero y) (Nat.factorial_ne_zero (x + 1)))
  have hden2 : (x + 1 : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2, Nat.factorial_succ y, Nat.factorial_succ x]
  push_cast
  ring

/-- Factorial form of **Lemma 1** (`\label{t=1}`, `main.tex`, lines 112–168): for integers
$x > y \ge 1$, $\frac{x!\,(y + 1)!}{y!\,(x + 1)!} = \frac{x \circ (y + 1)}{y \circ (x + 1)}$
if and only if $x(x + 1) = 10y(y + 1)$ and $\delta(x + 1) = \delta(y + 1) + 1$. -/
theorem factorial_concat_ratio_iff {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x) :
    (((Nat.factorial x * Nat.factorial (y + 1) : ℕ) : ℚ) /
        ((Nat.factorial y * Nat.factorial (x + 1) : ℕ) : ℚ) =
      (concat x (y + 1) : ℚ) / (concat y (x + 1))) ↔
      (x * (x + 1) = 10 * y * (y + 1) ∧
        delta ((x + 1 : ℕ) : ℝ) = delta ((y + 1 : ℕ) : ℝ) + 1) := by
  rw [factorial_ratio_eq, concat_ratio_iff hy hxy]

/-- The set $\mathcal{S} = \{(x, y) \in \mathbb{Z}^2 : x > y \ge 1,\ x(x + 1) = 10y(y + 1)\}$
of integer solutions to the Pell-type equation. -/
def solSet : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) = 10 * p.2 * (p.2 + 1)}

/-- Membership characterization for `solSet`. -/
@[simp, grind =]
lemma mem_solSet_iff {p : ℤ × ℤ} :
    p ∈ solSet ↔ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) = 10 * p.2 * (p.2 + 1) :=
  Iff.rfl

/-- The set $\mathcal{C} = \{(x, y) \in \mathcal{S} : \delta(x + 1) = \delta(y + 1) + 1\}$
of solutions to the base-10 concatenation ratio problem. -/
def concatSolSet : Set (ℤ × ℤ) :=
  {p ∈ solSet | delta (p.1 + 1) = delta (p.2 + 1) + 1}

/-- Membership characterization for `concatSolSet`. -/
@[simp, grind =]
lemma mem_concatSolSet_iff_solSet {p : ℤ × ℤ} :
    p ∈ concatSolSet ↔ p ∈ solSet ∧ delta (p.1 + 1) = delta (p.2 + 1) + 1 :=
  Iff.rfl

/-- The $n$-th term $(x_n, y_n)$ ($n \ge 1$; index $0$ is unused and set to $(0, 0)$) of the
linearly recurrent solution sequence in Proposition 2 (`\label{recurrence}`):
$(x_1, y_1) = (4, 1)$, $(x_2, y_2) = (20, 6)$, $(x_3, y_3) = (39, 12)$, and
$(x_{n+3}, y_{n+3}) = (19x_n + 60y_n + 39, 6x_n + 19y_n + 12)$. -/
def solSeq : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (4, 1)
  | 2 => (20, 6)
  | 3 => (39, 12)
  | n + 4 =>
      let prev := solSeq (n + 1)
      (19 * prev.1 + 60 * prev.2 + 39, 6 * prev.1 + 19 * prev.2 + 12)

/-- First component $x_n$ of `solSeq n`. -/
def solX (n : ℕ) : ℤ := (solSeq n).1

/-- Second component $y_n$ of `solSeq n`. -/
def solY (n : ℕ) : ℤ := (solSeq n).2

/-- Definitional unfolding of `solX`. -/
lemma solX_def (n : ℕ) : solX n = (solSeq n).1 := rfl

/-- Definitional unfolding of `solY`. -/
lemma solY_def (n : ℕ) : solY n = (solSeq n).2 := rfl

@[simp, grind =] lemma solX_one : solX 1 = 4 := rfl
@[simp, grind =] lemma solY_one : solY 1 = 1 := rfl
@[simp, grind =] lemma solX_two : solX 2 = 20 := rfl
@[simp, grind =] lemma solY_two : solY 2 = 6 := rfl
@[simp, grind =] lemma solX_three : solX 3 = 39 := rfl
@[simp, grind =] lemma solY_three : solY 3 = 12 := rfl

/-- Step-3 recurrence for `solSeq` at all indices $n \ge 1$. -/
theorem solSeq_add_three {n : ℕ} (hn : 1 ≤ n) :
    solSeq (n + 3) =
      (19 * (solSeq n).1 + 60 * (solSeq n).2 + 39,
       6 * (solSeq n).1 + 19 * (solSeq n).2 + 12) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  rfl

/-- Step-3 recurrence for `solX` at all indices $n \ge 1$. -/
theorem solX_add_three {n : ℕ} (hn : 1 ≤ n) :
    solX (n + 3) = 19 * solX n + 60 * solY n + 39 :=
  congr_arg Prod.fst (solSeq_add_three hn)

/-- Step-3 recurrence for `solY` at all indices $n \ge 1$. -/
theorem solY_add_three {n : ℕ} (hn : 1 ≤ n) :
    solY (n + 3) = 6 * solX n + 19 * solY n + 12 :=
  congr_arg Prod.snd (solSeq_add_three hn)

end Papers.arxiv_2103_05306
