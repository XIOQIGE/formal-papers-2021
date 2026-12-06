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

public import PaperLib.NumberTheory.LehmerSequence.UnitLucas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basic Definitions and Analytic Preliminaries for the Shorey–Tijdeman Lucas Equation

This module sets up the core Diophantine equations, coefficient-height bounds, quotient-growth
inequalities, and logarithmic exponent estimates used in the formalization of Ddamulira, Luca, and
Tichy (`arXiv:2105.01569v2`), *On the Shorey-Tijdeman Diophantine equation involving terms of Lucas
sequences*.

## Main declarations

* `Papers.arxiv_2105_01569.coeffMax`: maximum absolute coefficient
  $X = \max\{|A|, |B|, |C|, |D|\}$.
* `Papers.arxiv_2105_01569.LucasPillaiEquation`: the four-term Lucas equation
  $A U_n + B U_m = C U_{n_1} + D U_{m_1}$ with $n > m \ge 0$, $n_1 > m_1 \ge 0$, and
  $A U_n \ne C U_{n_1}$.
* `Papers.arxiv_2105_01569.SortedFourTermLucasEq`: the normalized sorted four-term equation
  $A_1 U_{n_1} + A_2 U_{n_2} + A_3 U_{n_3} + A_4 U_{n_4} = 0$ with $n_1 > n_2 \ge n_3 \ge n_4$ and
  $A_1 A_2 A_3 \ne 0$.
* `Papers.arxiv_2105_01569.lucasCharRootPos_lt_div_lucasSeqInt`: strict lower bound
  $\alpha_r < U_{k d}(r) / U_d(r)$ for $r \ge 1$ and $d, k \ge 2$.
* `Papers.arxiv_2105_01569.le_log_div_log_goldenRatio_of_pow_le` and
  `Papers.arxiv_2105_01569.le_log_div_log_goldenRatio_of_zpow_le`: conversion of
  $\alpha_r^k \le B$ into $k \le \log B / \log \varphi$.

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`):
  * Eq. (7) (line 129): `LucasPillaiEquation`, `lucasPillaiEquation_iff`,
    `lucasPillaiEquation_swap_sides`.
  * Theorem 2 definition of $X$ (line 134): `coeffMax`, `coeffMax_def`, and bound lemmas.
  * Lines 138–156 (quotient lower bound $\alpha_r < U_{k d}/U_d$ and divisor bound $2 d \le n$):
    `lucasCharRootPos_lt_div_lucasSeqInt`, `two_mul_le_of_dvd_of_lt`.
  * Eq. (9) (line 172): `SortedFourTermLucasEq`, `sortedFourTermLucasEq_iff`.
  * Logarithmic bounds throughout Sections 1–2: `le_log_div_log_goldenRatio_of_pow_le`,
    `lt_log_div_log_goldenRatio_of_pow_lt`, `le_log_div_log_goldenRatio_of_zpow_le`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for
Theorem 2 and Theorem 3 statement notes formalized in `ParameterBound.lean` and
`Classification.lean`.
-/

public section

namespace Papers.arxiv_2105_01569

open LehmerSequence

section CoefficientHeight

/-- Maximum absolute value $X := \max\{|A|, |B|, |C|, |D|\}$ of four integer coefficients. -/
@[expose] def coeffMax (A B C D : ℤ) : ℤ :=
  max (max |A| |B|) (max |C| |D|)

/-- Definitional unfolding of `coeffMax`. -/
lemma coeffMax_def (A B C D : ℤ) :
    coeffMax A B C D = max (max |A| |B|) (max |C| |D|) := rfl

/-- Nonnegativity $0 \le \mathrm{coeffMax}(A, B, C, D)$. -/
theorem coeffMax_nonneg (A B C D : ℤ) : 0 ≤ coeffMax A B C D := by
  rw [coeffMax_def]
  exact le_trans (abs_nonneg A) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- First coefficient bound $|A| \le \mathrm{coeffMax}(A, B, C, D)$. -/
theorem abs_first_le_coeffMax (A B C D : ℤ) : |A| ≤ coeffMax A B C D :=
  le_trans (le_max_left _ _) (le_max_left _ _)

/-- Second coefficient bound $|B| \le \mathrm{coeffMax}(A, B, C, D)$. -/
theorem abs_second_le_coeffMax (A B C D : ℤ) : |B| ≤ coeffMax A B C D :=
  le_trans (le_max_right _ _) (le_max_left _ _)

/-- Third coefficient bound $|C| \le \mathrm{coeffMax}(A, B, C, D)$. -/
theorem abs_third_le_coeffMax (A B C D : ℤ) : |C| ≤ coeffMax A B C D :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Fourth coefficient bound $|D| \le \mathrm{coeffMax}(A, B, C, D)$. -/
theorem abs_fourth_le_coeffMax (A B C D : ℤ) : |D| ≤ coeffMax A B C D :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Positivity $1 \le \mathrm{coeffMax}(A, B, C, D)$ when $A \ne 0$. -/
theorem one_le_coeffMax_of_first_ne_zero {A : ℤ} (B C D : ℤ) (hA : A ≠ 0) :
    1 ≤ coeffMax A B C D :=
  le_trans (Int.one_le_abs hA) (abs_first_le_coeffMax A B C D)

/-- Positivity $1 \le \mathrm{coeffMax}(A, B, C, D)$ when $B \ne 0$. -/
theorem one_le_coeffMax_of_second_ne_zero (A : ℤ) {B : ℤ} (C D : ℤ) (hB : B ≠ 0) :
    1 ≤ coeffMax A B C D :=
  le_trans (Int.one_le_abs hB) (abs_second_le_coeffMax A B C D)

/-- Symmetry of `coeffMax` under swapping the left and right coefficient pairs. -/
theorem coeffMax_swap_pairs (A B C D : ℤ) :
    coeffMax C D A B = coeffMax A B C D := by
  simp only [coeffMax_def, max_comm]

/-- Difference bound $|A - C| \le 2 X$ for $X = \mathrm{coeffMax}(A, B, C, D)$. -/
theorem abs_sub_le_two_mul_coeffMax (A B C D : ℤ) :
    |A - C| ≤ 2 * coeffMax A B C D := by
  have hA := abs_first_le_coeffMax A B C D
  have hC := abs_third_le_coeffMax A B C D
  calc |A - C| ≤ |A| + |C| := abs_sub A C
    _ ≤ 2 * coeffMax A B C D := by linarith

/-- Coefficient height of $(A - C, B, D, 0)$ is at most $2 X$. -/
theorem coeffMax_sub_first_third_le_two_mul (A B C D : ℤ) :
    coeffMax (A - C) B D 0 ≤ 2 * coeffMax A B C D := by
  have hX := coeffMax_nonneg A B C D
  have h1 := abs_sub_le_two_mul_coeffMax A B C D
  have h2 := abs_second_le_coeffMax A B C D
  have h3 := abs_fourth_le_coeffMax A B C D
  rw [coeffMax_def, abs_zero]
  exact max_le (max_le h1 (by linarith)) (max_le (by linarith) (by linarith))

/-- Coefficient height of $(A, B, D, 0)$ is at most $2 X$. -/
theorem coeffMax_drop_third_le_two_mul (A B C D : ℤ) :
    coeffMax A B D 0 ≤ 2 * coeffMax A B C D := by
  have hX := coeffMax_nonneg A B C D
  have h1 := abs_first_le_coeffMax A B C D
  have h2 := abs_second_le_coeffMax A B C D
  have h3 := abs_fourth_le_coeffMax A B C D
  rw [coeffMax_def, abs_zero]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

/-- Coefficient height of $(A, B, C, 0)$ is at most $2 X$. -/
theorem coeffMax_drop_fourth_le_two_mul (A B C D : ℤ) :
    coeffMax A B C 0 ≤ 2 * coeffMax A B C D := by
  have hX := coeffMax_nonneg A B C D
  have h1 := abs_first_le_coeffMax A B C D
  have h2 := abs_second_le_coeffMax A B C D
  have h3 := abs_third_le_coeffMax A B C D
  rw [coeffMax_def, abs_zero]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

end CoefficientHeight

section Equations

/-- The four-term Shorey–Tijdeman Diophantine equation Eq. (7):
$A U_n(r) + B U_m(r) = C U_{n_1}(r) + D U_{m_1}(r)$ with $n > m \ge 0$, $n_1 > m_1 \ge 0$, and
$A U_n(r) \ne C U_{n_1}(r)$. -/
@[expose] def LucasPillaiEquation (r : ℤ) (A B C D : ℤ) (n m n₁ m₁ : ℕ) : Prop :=
  m < n ∧ m₁ < n₁ ∧
    A * lucasSeqInt r (-1) n ≠ C * lucasSeqInt r (-1) n₁ ∧
    A * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m =
      C * lucasSeqInt r (-1) n₁ + D * lucasSeqInt r (-1) m₁

/-- Definitional characterization of `LucasPillaiEquation`. -/
theorem lucasPillaiEquation_iff (r : ℤ) (A B C D : ℤ) (n m n₁ m₁ : ℕ) :
    LucasPillaiEquation r A B C D n m n₁ m₁ ↔
      m < n ∧ m₁ < n₁ ∧
        A * lucasSeqInt r (-1) n ≠ C * lucasSeqInt r (-1) n₁ ∧
        A * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m =
          C * lucasSeqInt r (-1) n₁ + D * lucasSeqInt r (-1) m₁ :=
  Iff.rfl

/-- Symmetry of `LucasPillaiEquation` under swapping left and right sides. -/
theorem lucasPillaiEquation_swap_sides {r A B C D : ℤ} {n m n₁ m₁ : ℕ}
    (h : LucasPillaiEquation r A B C D n m n₁ m₁) :
    LucasPillaiEquation r C D A B n₁ m₁ n m :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Normalized four-term homogeneous Lucas equation
$A_1 U_{n_1}(r) + A_2 U_{n_2}(r) + A_3 U_{n_3}(r) + A_4 U_{n_4}(r) = 0$ with
$n_1 > n_2 \ge n_3 \ge n_4 \ge 0$ and $A_1, A_2, A_3 \ne 0$. -/
@[expose] def SortedFourTermLucasEq (r : ℤ) (A₁ A₂ A₃ A₄ : ℤ) (n₁ n₂ n₃ n₄ : ℕ) : Prop :=
  n₄ ≤ n₃ ∧ n₃ ≤ n₂ ∧ n₂ < n₁ ∧
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
    A₁ * lucasSeqInt r (-1) n₁ + A₂ * lucasSeqInt r (-1) n₂ +
      A₃ * lucasSeqInt r (-1) n₃ + A₄ * lucasSeqInt r (-1) n₄ = 0

/-- Definitional characterization of `SortedFourTermLucasEq`. -/
theorem sortedFourTermLucasEq_iff (r : ℤ) (A₁ A₂ A₃ A₄ : ℤ) (n₁ n₂ n₃ n₄ : ℕ) :
    SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄ ↔
      n₄ ≤ n₃ ∧ n₃ ≤ n₂ ∧ n₂ < n₁ ∧
        A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
        A₁ * lucasSeqInt r (-1) n₁ + A₂ * lucasSeqInt r (-1) n₂ +
          A₃ * lucasSeqInt r (-1) n₃ + A₄ * lucasSeqInt r (-1) n₄ = 0 :=
  Iff.rfl

/-- Active input indices `(n, m, n₁, m₁)` of `LucasPillaiEquation r A B C D n m n₁ m₁` are
contained in a normalized index quadruple `(k₁, k₂, k₃, k₄)` with leading index
`k₁ = max n (if C = 0 then 0 else n₁)`. -/
@[expose] def CoversActiveIndices (C D : ℤ) (n m n₁ m₁ k₁ k₂ k₃ k₄ : ℕ) : Prop :=
  k₁ = max n (if C = 0 then 0 else n₁) ∧
    (n = k₁ ∨ n = k₂ ∨ n = k₃ ∨ n = k₄) ∧
    (m = k₁ ∨ m = k₂ ∨ m = k₃ ∨ m = k₄) ∧
    ((if C = 0 then 0 else n₁) = k₁ ∨ (if C = 0 then 0 else n₁) = k₂ ∨
      (if C = 0 then 0 else n₁) = k₃ ∨ (if C = 0 then 0 else n₁) = k₄) ∧
    ((if D = 0 then 0 else m₁) = k₁ ∨ (if D = 0 then 0 else m₁) = k₂ ∨
      (if D = 0 then 0 else m₁) = k₃ ∨ (if D = 0 then 0 else m₁) = k₄)

/-- Definitional characterization of `CoversActiveIndices`. -/
theorem coversActiveIndices_iff (C D : ℤ) (n m n₁ m₁ k₁ k₂ k₃ k₄ : ℕ) :
    CoversActiveIndices C D n m n₁ m₁ k₁ k₂ k₃ k₄ ↔
      k₁ = max n (if C = 0 then 0 else n₁) ∧
        (n = k₁ ∨ n = k₂ ∨ n = k₃ ∨ n = k₄) ∧
        (m = k₁ ∨ m = k₂ ∨ m = k₃ ∨ m = k₄) ∧
        ((if C = 0 then 0 else n₁) = k₁ ∨ (if C = 0 then 0 else n₁) = k₂ ∨
          (if C = 0 then 0 else n₁) = k₃ ∨ (if C = 0 then 0 else n₁) = k₄) ∧
        ((if D = 0 then 0 else m₁) = k₁ ∨ (if D = 0 then 0 else m₁) = k₂ ∨
          (if D = 0 then 0 else m₁) = k₃ ∨ (if D = 0 then 0 else m₁) = k₄) :=
  Iff.rfl

end Equations

section GrowthAndLogs

/-- Golden-ratio inequality $2 < \varphi^3 (\varphi - 1)$ used in the $d \ge 2$ quotient bound. -/
theorem two_lt_goldenRatio_pow_three_mul_sub_one :
    (2 : ℝ) < Real.goldenRatio ^ 3 * (Real.goldenRatio - 1) := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  calc (2 : ℝ) < Real.goldenRatio + 1 := by linarith
    _ = Real.goldenRatio ^ 2 := hsq.symm
    _ = Real.goldenRatio ^ 2 * 1 := by ring
    _ = Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2 - Real.goldenRatio) := by
        congr 1; linarith
    _ = Real.goldenRatio ^ 3 * (Real.goldenRatio - 1) := by ring

/-- Strict quotient lower bound $\alpha_r < U_{k d}(r) / U_d(r)$ for $r \ge 1$, $d \ge 2$, and
$k \ge 2$. -/
theorem lucasCharRootPos_lt_div_lucasSeqInt {r : ℤ} {d k : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    (hk : 2 ≤ k) :
    lucasCharRootPos r <
      (lucasSeqInt r (-1) (k * d) : ℝ) / (lucasSeqInt r (-1) d : ℝ) := by
  set α := lucasCharRootPos r
  set β := lucasCharRootNeg r
  have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hα0 : 0 < α := lucasCharRootPos_pos r
  have hφ : Real.goldenRatio ≤ α := goldenRatio_le_lucasCharRootPos hr
  have hdiff_pos : 0 < α - β := by
    change 0 < lucasCharRootPos r - lucasCharRootNeg r
    rw [lucasCharRootPos_sub_neg]; positivity
  have hUd_pos : (0 : ℝ) < (lucasSeqInt r (-1) d : ℝ) := by
    exact_mod_cast lucasSeqInt_neg_one_pos hr (by omega : 1 ≤ d)
  rw [lt_div_iff₀ hUd_pos, ← mul_lt_mul_iff_of_pos_left hdiff_pos]
  have hb_kd : (α - β) * (lucasSeqInt r (-1) (k * d) : ℝ) = α ^ (k * d) - β ^ (k * d) :=
    sub_mul_cast_lucasSeqInt_neg_one_real r (k * d)
  have hb_d : (α - β) * (lucasSeqInt r (-1) d : ℝ) = α ^ d - β ^ d :=
    sub_mul_cast_lucasSeqInt_neg_one_real r d
  have hα_kd : α ^ (2 * d) ≤ α ^ (k * d) :=
    pow_le_pow_right₀ hα1.le (Nat.mul_le_mul_right d hk)
  have hβ_abs : |β| = α⁻¹ := abs_lucasCharRootNeg r
  have hβ_lt1 : |β| < 1 := abs_lucasCharRootNeg_lt_one hr
  have hαβd : |α * β ^ d| < 1 := by
    rw [abs_mul, abs_of_pos hα0, abs_pow, hβ_abs, inv_pow]
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hd1, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hα1 (by omega))
  have hβkd : |β ^ (k * d)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hβ_lt1 (by positivity)
  have hpow_mono : α ^ 3 * (α - 1) ≤ α ^ (d + 1) * (α ^ (d - 1) - 1) := by
    have h1 : α ^ 3 ≤ α ^ (d + 1) := pow_le_pow_right₀ hα1.le (by omega)
    have h2 : α - 1 ≤ α ^ (d - 1) - 1 := by
      linarith [pow_le_pow_right₀ hα1.le (by omega : 1 ≤ d - 1)]
    exact mul_le_mul h1 h2 (by linarith) (by positivity)
  have hφ_mono : Real.goldenRatio ^ 3 * (Real.goldenRatio - 1) ≤ α ^ 3 * (α - 1) := by
    have h1 : Real.goldenRatio ^ 3 ≤ α ^ 3 :=
      pow_le_pow_left₀ Real.goldenRatio_pos.le hφ 3
    have h2 : Real.goldenRatio - 1 ≤ α - 1 := by linarith
    exact mul_le_mul h1 h2 (by linarith [Real.one_lt_goldenRatio]) (by positivity)
  have h2_lt : (2 : ℝ) < α ^ (2 * d) - α ^ (d + 1) := by
    have hexp : α ^ (2 * d) - α ^ (d + 1) = α ^ (d + 1) * (α ^ (d - 1) - 1) := by
      have h2d : 2 * d = (d + 1) + (d - 1) := by omega
      conv_lhs => rw [h2d, pow_add]
      ring
    linarith [two_lt_goldenRatio_pow_three_mul_sub_one]
  have hlin : α * (α ^ d - β ^ d) = α ^ (d + 1) - α * β ^ d := by
    rw [mul_sub, ← pow_succ']
  have hstep1 : α * (α ^ d - β ^ d) < α ^ (k * d) - β ^ (k * d) := by
    linarith [(abs_lt.mp hαβd).1, (abs_lt.mp hβkd).2]
  calc (α - β) * (α * (lucasSeqInt r (-1) d : ℝ))
      = α * ((α - β) * (lucasSeqInt r (-1) d : ℝ)) := by ring
    _ = α * (α ^ d - β ^ d) := by rw [hb_d]
    _ < α ^ (k * d) - β ^ (k * d) := hstep1
    _ = (α - β) * (lucasSeqInt r (-1) (k * d) : ℝ) := hb_kd.symm

/-- A proper divisor $d < n$ of $n$ satisfies $2 d \le n$. -/
theorem two_mul_le_of_dvd_of_lt {d n : ℕ} (hd : d ∣ n) (hlt : d < n) : 2 * d ≤ n := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hlt
    · simp at hlt
    · omega
  nlinarith

/-- Non-strict logarithmic exponent bound: if $r \ge 1$ and $\alpha_r^k \le B$, then
$k \le \log B / \log \varphi$. -/
theorem le_log_div_log_goldenRatio_of_pow_le {r : ℤ} {k : ℕ} {B : ℝ} (hr : 1 ≤ r)
    (h : lucasCharRootPos r ^ k ≤ B) :
    (k : ℝ) ≤ Real.log B / Real.log Real.goldenRatio := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  have hφ_pow : Real.goldenRatio ^ k ≤ B :=
    (pow_le_pow_left₀ Real.goldenRatio_pos.le (goldenRatio_le_lucasCharRootPos hr) k).trans h
  have hlog : Real.log (Real.goldenRatio ^ k) ≤ Real.log B :=
    Real.log_le_log (pow_pos Real.goldenRatio_pos k) hφ_pow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlogφ_pos).mpr hlog

/-- Strict logarithmic exponent bound: if $r \ge 1$ and $\alpha_r^k < B$, then
$k < \log B / \log \varphi$. -/
theorem lt_log_div_log_goldenRatio_of_pow_lt {r : ℤ} {k : ℕ} {B : ℝ} (hr : 1 ≤ r)
    (h : lucasCharRootPos r ^ k < B) :
    (k : ℝ) < Real.log B / Real.log Real.goldenRatio := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  have hφ_pow : Real.goldenRatio ^ k < B :=
    (pow_le_pow_left₀ Real.goldenRatio_pos.le (goldenRatio_le_lucasCharRootPos hr) k).trans_lt h
  have hlog : Real.log (Real.goldenRatio ^ k) < Real.log B :=
    Real.log_lt_log (pow_pos Real.goldenRatio_pos k) hφ_pow
  rw [Real.log_pow] at hlog
  exact (lt_div_iff₀ hlogφ_pos).mpr hlog

/-- Integer-exponent logarithmic bound: if $r \ge 1$, $1 \le B$, $z : \mathbb{Z}$, and
$\alpha_r^z \le B$, then $(z : ℝ) \le \log B / \log \varphi$. -/
theorem le_log_div_log_goldenRatio_of_zpow_le {r : ℤ} {z : ℤ} {B : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B)
    (h : lucasCharRootPos r ^ z ≤ B) :
    (z : ℝ) ≤ Real.log B / Real.log Real.goldenRatio := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  rw [le_div_iff₀ hlogφ_pos]
  rcases le_or_gt 0 z with hz | hz
  · have hlog_le : Real.log Real.goldenRatio ≤ Real.log (lucasCharRootPos r) :=
      Real.log_le_log Real.goldenRatio_pos (goldenRatio_le_lucasCharRootPos hr)
    have hlog : Real.log (lucasCharRootPos r ^ z) ≤ Real.log B :=
      Real.log_le_log (zpow_pos (lucasCharRootPos_pos r) z) h
    rw [Real.log_zpow] at hlog
    have hz_nonneg : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact (mul_le_mul_of_nonneg_left hlog_le hz_nonneg).trans hlog
  · have hz_neg : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hz
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
    nlinarith

end GrowthAndLogs

end Papers.arxiv_2105_01569
