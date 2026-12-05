module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Kumar Patel, Prashant Tiwari,
   "Diophantine Equation with Balancing-like Sequences Associated to the Pillai-Tijdeman-type
   Problem", arXiv:2105.15127, https://arxiv.org/abs/2105.15127. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15127.Defs

/-!
# Numerical Example for `arXiv:2105.15127` (Section 3)

This module formalizes the numerical example in Section 3 of Patel and Tiwari (`arXiv:2105.15127`),
treating unit coefficients $A_1, \dots, A_6 \in \{0, \pm 1\}$ ($X = 1$) under standard Lean axioms.
We verify the explicit sporadic logarithmic and integer upper bounds $m_6 < 3$, $m_5 < 8$,
$m_4 < 13$, $m_3 < 18$, $m_2 < 24$, and $m_1 < 27$; prove the sharp step-growth and parameter
bound $m_1 \le m_2 + 2$ and $A \le 5$ (establishing nonexistence of unit-coefficient solutions for
all $A \ge 6$); prove full signed uniqueness at $A = 5$ of the featured identity
$x_2(5) = |x_1(5) + x_1(5) + x_1(5) + x_1(5) + x_1(5)|$; and record explicit unit-coefficient
solutions at the smaller parameters $A = 3$ and $A = 4$ (noting that Section 3 reports uniqueness
specifically at $A = 5$, while $A \in \{3, 4\}$ also admit unit-coefficient solutions).

## Main declarations

* `Papers.arxiv_2105_15127.numerical_sporadic_log_bounds`: verifies the six logarithmic upper
  bounds $\log(12)/\log\psi < 3$, $\log(1000)/\log\psi < 8$, $\log(123000)/\log\psi < 13$,
  $\log(17700000)/\log\psi < 18$, $\log(4530000000)/\log\psi < 24$, and
  $\log(99660000000)/\log\psi < 27$ at $X = 1$.
* `Papers.arxiv_2105_15127.numerical_sporadic_nat_bounds`: converts `IsSporadicSolution 1` into
  the integer inequalities $m_6 < 3$, $m_5 < 8$, $m_4 < 13$, $m_3 < 18$, $m_2 < 24$, and
  $m_1 < 27$.
* `Papers.arxiv_2105_15127.unitCoeff_abs_gap_le_two_and_param_le_five`: shows that for $A \ge 3$
  and $\alpha_2, \dots, \alpha_6 \in \{-1, 0, 1\}$, any solution of
  $x_{m_1}(A) = |\sum_{r=2}^6 \alpha_r x_{m_r}(A)|$ with $m_1 > m_2 \ge \dots \ge m_6 \ge 0$
  satisfies $m_1 \le m_2 + 2$ and $A \le 5$ (so no solution exists for $A \ge 6$).
* `Papers.arxiv_2105_15127.unitCoeff_gap_le_two_and_param_lt_seven`: signed-sum specialization
  yielding $m_1 \le m_2 + 2$ and $A \le 6$.
* `Papers.arxiv_2105_15127.numerical_example_five_identity`: verifies
  $x_2(5) = x_1(5) + x_1(5) + x_1(5) + x_1(5) + x_1(5) = 5$.
* `Papers.arxiv_2105_15127.numerical_example_five_abs_unique`: proves that at $A = 5$,
  $m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$, and $|\alpha_2|, \dots, |\alpha_6| \le 1$,
  the equation $x_{m_1}(5) = |\sum_{r=2}^6 \alpha_r x_{m_r}(5)|$ holds if and only if $m_1 = 2$,
  $m_2 = \dots = m_6 = 1$, and either all $\alpha_r = 1$ or all $\alpha_r = -1$.
* `Papers.arxiv_2105_15127.numerical_example_five_unique`: unsigned specialization of
  `numerical_example_five_abs_unique` for $\alpha_2 = \dots = \alpha_6 = 1$.
* `Papers.arxiv_2105_15127.numerical_example_three_and_four_solutions`: verifies explicit
  unit-coefficient solutions at $A = 3$ and $A = 4$.

## Source correspondence

* `main.tex` (`arXiv:2105.15127`), Section 3 (lines 448–464).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15127

open Int Real PaperLib.Int PaperLib.Real

private lemma minBalancingRoot_gt_26_div_10 : (26 / 10 : ℝ) < minBalancingRoot := by
  have h5 : (22 / 10 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [minBalancingRoot_def]
  linarith

private lemma log_div_log_minBalancingRoot_lt_of_lt_pow {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : n ≠ 0)
    (hpow : B < (26 / 10 : ℝ) ^ n) :
    Real.log B / Real.log minBalancingRoot < (n : ℝ) := by
  have hlogψ : 0 < Real.log minBalancingRoot := log_minBalancingRoot_pos
  have hB_lt : B < minBalancingRoot ^ n :=
    hpow.trans (pow_lt_pow_left₀ minBalancingRoot_gt_26_div_10 (by norm_num) hn)
  rw [div_lt_iff₀ hlogψ, ← Real.log_pow]
  exact Real.log_lt_log hB hB_lt

/-- Explicit logarithmic sporadic bounds for $X = 1$:
$m_6 < 3$, $m_5 < 8$, $m_4 < 13$, $m_3 < 18$, $m_2 < 24$, and $m_1 < 27$. -/
theorem numerical_sporadic_log_bounds :
    Real.log 12 / Real.log minBalancingRoot < 3 ∧
      Real.log 1000 / Real.log minBalancingRoot < 8 ∧
      Real.log 123000 / Real.log minBalancingRoot < 13 ∧
      Real.log 17700000 / Real.log minBalancingRoot < 18 ∧
      Real.log 4530000000 / Real.log minBalancingRoot < 24 ∧
      Real.log 99660000000 / Real.log minBalancingRoot < 27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 3) (by omega) (by norm_num)
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 8) (by omega) (by norm_num)
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 13) (by omega) (by norm_num)
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 18) (by omega) (by norm_num)
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 24) (by omega) (by norm_num)
  · exact_mod_cast
      log_div_log_minBalancingRoot_lt_of_lt_pow (by norm_num) (n := 27) (by omega) (by norm_num)

/-- Explicit natural-number sporadic index bounds for $X = 1$: any tuple satisfying
`IsSporadicSolution 1 m₁ m₂ m₃ m₄ m₅ m₆` satisfies $m_6 < 3$, $m_5 < 8$, $m_4 < 13$, $m_3 < 18$,
$m_2 < 24$, and $m_1 < 27$. -/
theorem numerical_sporadic_nat_bounds {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (h : IsSporadicSolution 1 m₁ m₂ m₃ m₄ m₅ m₆) :
    m₆ < 3 ∧ m₅ < 8 ∧ m₄ < 13 ∧ m₃ < 18 ∧ m₂ < 24 ∧ m₁ < 27 := by
  simp only [isSporadicSolution_iff, Int.cast_one, one_pow, mul_one] at h
  obtain ⟨_, _, _, _, _, _, hm6, hm5, hm4, hm3, hm2, hm1⟩ := h
  obtain ⟨hb6, hb5, hb4, hb3, hb2, hb1⟩ := numerical_sporadic_log_bounds
  exact ⟨by exact_mod_cast hm6.trans_lt hb6, by exact_mod_cast hm5.trans_lt hb5,
    by exact_mod_cast hm4.trans_lt hb4, by exact_mod_cast hm3.trans_lt hb3,
    by exact_mod_cast hm2.trans_lt hb2, by exact_mod_cast hm1.trans_lt hb1⟩

private lemma balancingLikeSeq_step_pow_le {A : ℤ} (hA : 3 ≤ A) (m k : ℕ) :
    (A - 1) ^ k * balancingLikeSeq A m ≤ balancingLikeSeq A (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne (m + k) 0 with h0 | hpos
    · have hm0 : m = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hm0 hk0
      simp
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hpos)
      have hstep : (A - 1) * balancingLikeSeq A (r + 1) < balancingLikeSeq A (r + 2) :=
        sub_one_mul_balancingLikeSeq_lt (by omega) r
      have hA1 : 0 ≤ A - 1 := by omega
      have hmk1 : m + (k + 1) = r + 2 := by omega
      have hmk : m + k = r + 1 := by omega
      rw [hmk1, pow_succ']
      calc (A - 1) * (A - 1) ^ k * balancingLikeSeq A m
          = (A - 1) * ((A - 1) ^ k * balancingLikeSeq A m) := by ring
        _ ≤ (A - 1) * balancingLikeSeq A (m + k) := mul_le_mul_of_nonneg_left ih hA1
        _ = (A - 1) * balancingLikeSeq A (r + 1) := by rw [hmk]
        _ ≤ balancingLikeSeq A (r + 2) := hstep.le

private lemma abs_unitSum_le_five_mul {A α₂ α₃ α₄ α₅ α₆ : ℤ} (hA : 3 ≤ A)
    (hα₂ : |α₂| ≤ 1) (hα₃ : |α₃| ≤ 1) (hα₄ : |α₄| ≤ 1) (hα₅ : |α₅| ≤ 1) (hα₆ : |α₆| ≤ 1)
    {m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) :
    |α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ +
        α₄ * balancingLikeSeq A m₄ + α₅ * balancingLikeSeq A m₅ +
        α₆ * balancingLikeSeq A m₆| ≤
      5 * balancingLikeSeq A m₂ := by
  have hmono : Monotone (balancingLikeSeq A) := (strictMono_balancingLikeSeq (by omega)).monotone
  have hnonneg : ∀ n, 0 ≤ balancingLikeSeq A n := balancingLikeSeq_nonneg (by omega)
  have hterm (α : ℤ) (hα : |α| ≤ 1) (r : ℕ) (hr : r ≤ m₂) :
      |α * balancingLikeSeq A r| ≤ balancingLikeSeq A m₂ := by
    rw [abs_mul, abs_of_nonneg (hnonneg r)]
    calc |α| * balancingLikeSeq A r
        ≤ 1 * balancingLikeSeq A r := mul_le_mul_of_nonneg_right hα (hnonneg r)
      _ = balancingLikeSeq A r := one_mul _
      _ ≤ balancingLikeSeq A m₂ := hmono hr
  have h2 := hterm α₂ hα₂ m₂ le_rfl
  have h3 := hterm α₃ hα₃ m₃ hm32
  have h4 := hterm α₄ hα₄ m₄ (hm43.trans hm32)
  have h5 := hterm α₅ hα₅ m₅ (hm54.trans (hm43.trans hm32))
  have h6 := hterm α₆ hα₆ m₆ (hm65.trans (hm54.trans (hm43.trans hm32)))
  have htri1 := abs_add_le
    (α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ +
      α₄ * balancingLikeSeq A m₄ + α₅ * balancingLikeSeq A m₅)
    (α₆ * balancingLikeSeq A m₆)
  have htri2 := abs_add_le
    (α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ + α₄ * balancingLikeSeq A m₄)
    (α₅ * balancingLikeSeq A m₅)
  have htri3 := abs_add_le
    (α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃)
    (α₄ * balancingLikeSeq A m₄)
  have htri4 := abs_add_le (α₂ * balancingLikeSeq A m₂) (α₃ * balancingLikeSeq A m₃)
  linarith

/-- For $A \ge 3$ and unit coefficients $\alpha_2, \dots, \alpha_6 \in \{-1, 0, 1\}$, any solution
of $x_{m_1}(A) = |\alpha_2 x_{m_2}(A) + \dots + \alpha_6 x_{m_6}(A)|$ with
$m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$ satisfies $m_1 \le m_2 + 2$ and $A \le 5$
(in particular, no unit-coefficient solution exists for any $A \ge 6$). -/
theorem unitCoeff_abs_gap_le_two_and_param_le_five {A α₂ α₃ α₄ α₅ α₆ : ℤ} (hA : 3 ≤ A)
    (hα₂ : |α₂| ≤ 1) (hα₃ : |α₃| ≤ 1) (hα₄ : |α₄| ≤ 1) (hα₅ : |α₅| ≤ 1) (hα₆ : |α₆| ≤ 1)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ < m₁)
    (heq : balancingLikeSeq A m₁ =
      |α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ +
        α₄ * balancingLikeSeq A m₄ + α₅ * balancingLikeSeq A m₅ +
        α₆ * balancingLikeSeq A m₆|) :
    m₁ ≤ m₂ + 2 ∧ A ≤ 5 := by
  have hmono : Monotone (balancingLikeSeq A) := (strictMono_balancingLikeSeq (by omega)).monotone
  have hrhs_le : balancingLikeSeq A m₁ ≤ 5 * balancingLikeSeq A m₂ := by
    rw [heq]
    exact abs_unitSum_le_five_mul hA hα₂ hα₃ hα₄ hα₅ hα₆ hm65 hm54 hm43 hm32
  have hm2_pos : 1 ≤ m₂ := by
    by_contra! hm20
    have hm2_eq : m₂ = 0 := by omega
    rw [hm2_eq, balancingLikeSeq_zero, mul_zero] at hrhs_le
    have hx1_pos : 0 < balancingLikeSeq A m₁ := balancingLikeSeq_pos (by omega) (by omega)
    omega
  have hx2_pos : 0 < balancingLikeSeq A m₂ := balancingLikeSeq_pos (by omega) hm2_pos
  refine ⟨?_, ?_⟩
  · by_contra! hgt
    have hstep3 := balancingLikeSeq_step_pow_le hA m₂ 3
    have hmono3 : balancingLikeSeq A (m₂ + 3) ≤ balancingLikeSeq A m₁ := hmono (by omega)
    have hA_pow : (8 : ℤ) ≤ (A - 1) ^ 3 := by
      have hpow3 : (2 : ℤ) ^ 3 ≤ (A - 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by omega) 3
      linarith
    nlinarith
  · by_contra! hA6
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm2_pos
    have hstep : (A - 1) * balancingLikeSeq A (r + 1) < balancingLikeSeq A (r + 2) :=
      sub_one_mul_balancingLikeSeq_lt (by omega) r
    have hmono1 : balancingLikeSeq A (r + 2) ≤ balancingLikeSeq A m₁ := hmono (by omega)
    rw [← hr] at hstep
    nlinarith

/-- For $A \ge 3$ and unit coefficients $\alpha_2, \dots, \alpha_6 \in \{-1, 0, 1\}$, any solution
of $x_{m_1}(A) = \alpha_2 x_{m_2}(A) + \dots + \alpha_6 x_{m_6}(A)$ with
$m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$ satisfies $m_1 \le m_2 + 2$ and $A \le 6$. -/
theorem unitCoeff_gap_le_two_and_param_lt_seven {A α₂ α₃ α₄ α₅ α₆ : ℤ} (hA : 3 ≤ A)
    (hα₂ : |α₂| ≤ 1) (hα₃ : |α₃| ≤ 1) (hα₄ : |α₄| ≤ 1) (hα₅ : |α₅| ≤ 1) (hα₆ : |α₆| ≤ 1)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ < m₁)
    (heq : balancingLikeSeq A m₁ =
      α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ +
        α₄ * balancingLikeSeq A m₄ + α₅ * balancingLikeSeq A m₅ +
        α₆ * balancingLikeSeq A m₆) :
    m₁ ≤ m₂ + 2 ∧ A ≤ 6 := by
  have hnonneg : 0 ≤ balancingLikeSeq A m₁ := balancingLikeSeq_nonneg (by omega) m₁
  have habs :
      balancingLikeSeq A m₁ =
        |α₂ * balancingLikeSeq A m₂ + α₃ * balancingLikeSeq A m₃ +
          α₄ * balancingLikeSeq A m₄ + α₅ * balancingLikeSeq A m₅ +
          α₆ * balancingLikeSeq A m₆| := by
    rw [← heq, abs_of_nonneg hnonneg]
  have ⟨hgap, hA5⟩ := unitCoeff_abs_gap_le_two_and_param_le_five hA hα₂ hα₃ hα₄ hα₅ hα₆
    hm65 hm54 hm43 hm32 hm21 habs
  exact ⟨hgap, by omega⟩

/-- Verification of the featured numerical example at $A = 5$:
$x_2(5) = x_1(5) + x_1(5) + x_1(5) + x_1(5) + x_1(5) = 5$. -/
theorem numerical_example_five_identity :
    balancingLikeSeq 5 2 =
      balancingLikeSeq 5 1 + balancingLikeSeq 5 1 + balancingLikeSeq 5 1 +
        balancingLikeSeq 5 1 + balancingLikeSeq 5 1 := by
  simp

private lemma balancingLikeSeq_five_succ_ne_unitSum {r m₃ m₄ m₅ m₆ : ℕ}
    (hm3 : m₃ ≤ r + 2) (hm4 : m₄ ≤ r + 2) (hm5 : m₅ ≤ r + 2) (hm6 : m₆ ≤ r + 2)
    {β₂ β₃ β₄ β₅ β₆ : ℤ}
    (hβ₂ : |β₂| ≤ 1) (hβ₃ : |β₃| ≤ 1) (hβ₄ : |β₄| ≤ 1) (hβ₅ : |β₅| ≤ 1) (hβ₆ : |β₆| ≤ 1) :
    balancingLikeSeq 5 (r + 3) ≠
      β₂ * balancingLikeSeq 5 (r + 2) + β₃ * balancingLikeSeq 5 m₃ +
        β₄ * balancingLikeSeq 5 m₄ + β₅ * balancingLikeSeq 5 m₅ +
        β₆ * balancingLikeSeq 5 m₆ := by
  have hstrict := strictMono_balancingLikeSeq (by omega : 2 ≤ (5 : ℤ))
  have hmono := hstrict.monotone
  have hnonneg := balancingLikeSeq_nonneg (by omega : 2 ≤ (5 : ℤ))
  have hpos_r1 : 0 < balancingLikeSeq 5 (r + 1) := balancingLikeSeq_pos (by omega) (by omega)
  have hrec1 :
      balancingLikeSeq 5 (r + 3) =
        5 * balancingLikeSeq 5 (r + 2) - balancingLikeSeq 5 (r + 1) :=
    balancingLikeSeq_add_two 5 (r + 1)
  have hrec0 :
      balancingLikeSeq 5 (r + 2) = 5 * balancingLikeSeq 5 (r + 1) - balancingLikeSeq 5 r :=
    balancingLikeSeq_add_two 5 r
  have hlt_r : balancingLikeSeq 5 r < balancingLikeSeq 5 (r + 1) := hstrict (by omega)
  have hterm (β : ℤ) (hβ : |β| ≤ 1) (m : ℕ) (hm : m ≤ r + 2) :
      β * balancingLikeSeq 5 m ≤ balancingLikeSeq 5 (r + 2) ∧
        (β * balancingLikeSeq 5 m = balancingLikeSeq 5 (r + 2) ∨
          β * balancingLikeSeq 5 m ≤ balancingLikeSeq 5 (r + 1)) := by
    have hβ_le : β ≤ 1 := (le_abs_self β).trans hβ
    have hle_top : β * balancingLikeSeq 5 m ≤ balancingLikeSeq 5 (r + 2) := by
      calc β * balancingLikeSeq 5 m
          ≤ 1 * balancingLikeSeq 5 m := mul_le_mul_of_nonneg_right hβ_le (hnonneg m)
        _ = balancingLikeSeq 5 m := one_mul _
        _ ≤ balancingLikeSeq 5 (r + 2) := hmono hm
    refine ⟨hle_top, ?_⟩
    by_cases h1 : β = 1 ∧ m = r + 2
    · left
      rw [h1.1, h1.2, one_mul]
    · right
      by_cases hβ1 : β = 1
      · have hm1 : m ≤ r + 1 := by omega
        rw [hβ1, one_mul]
        exact hmono hm1
      · have hβ0 : β ≤ 0 := by omega
        have hmul0 : β * balancingLikeSeq 5 m ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hβ0 (hnonneg m)
        linarith
  have ⟨h2_le, h2_or⟩ := hterm β₂ hβ₂ (r + 2) le_rfl
  have ⟨h3_le, h3_or⟩ := hterm β₃ hβ₃ m₃ hm3
  have ⟨h4_le, h4_or⟩ := hterm β₄ hβ₄ m₄ hm4
  have ⟨h5_le, h5_or⟩ := hterm β₅ hβ₅ m₅ hm5
  have ⟨h6_le, h6_or⟩ := hterm β₆ hβ₆ m₆ hm6
  intro heq
  rcases h2_or with h2 | h2 <;> [skip; linarith]
  rcases h3_or with h3 | h3 <;> [skip; linarith]
  rcases h4_or with h4 | h4 <;> [skip; linarith]
  rcases h5_or with h5 | h5 <;> [skip; linarith]
  rcases h6_or with h6 | h6 <;> linarith

private lemma unitCoeff_term_le_one_of_idx_le_one {α : ℤ} (hα : |α| ≤ 1) {m : ℕ} (hm : m ≤ 1) :
    -1 ≤ α * balancingLikeSeq 5 m ∧ α * balancingLikeSeq 5 m ≤ 1 := by
  have hα' := abs_le.mp hα
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · simp
  · rw [balancingLikeSeq_one, mul_one]
    exact hα'

private lemma unitCoeff_eq_one_of_idx_le_one {α : ℤ} {m : ℕ} (hm : m ≤ 1)
    (h : α * balancingLikeSeq 5 m = 1) : m = 1 ∧ α = 1 := by
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · simp at h
  · rw [balancingLikeSeq_one, mul_one] at h
    exact ⟨rfl, h⟩

private lemma unitCoeff_eq_neg_one_of_idx_le_one {α : ℤ} {m : ℕ} (hm : m ≤ 1)
    (h : α * balancingLikeSeq 5 m = -1) : m = 1 ∧ α = -1 := by
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · simp at h
  · rw [balancingLikeSeq_one, mul_one] at h
    exact ⟨rfl, h⟩

/-- Full signed uniqueness at $A = 5$: for $m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$ and
$|\alpha_2|, \dots, |\alpha_6| \le 1$, the equation
$x_{m_1}(5) = |\alpha_2 x_{m_2}(5) + \dots + \alpha_6 x_{m_6}(5)|$ holds if and only if
$m_1 = 2$, $m_2 = m_3 = m_4 = m_5 = m_6 = 1$, and either all $\alpha_r = 1$ or all
$\alpha_r = -1$. -/
theorem numerical_example_five_abs_unique {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ < m₁)
    {α₂ α₃ α₄ α₅ α₆ : ℤ}
    (hα₂ : |α₂| ≤ 1) (hα₃ : |α₃| ≤ 1) (hα₄ : |α₄| ≤ 1) (hα₅ : |α₅| ≤ 1) (hα₆ : |α₆| ≤ 1) :
    balancingLikeSeq 5 m₁ =
      |α₂ * balancingLikeSeq 5 m₂ + α₃ * balancingLikeSeq 5 m₃ +
        α₄ * balancingLikeSeq 5 m₄ + α₅ * balancingLikeSeq 5 m₅ +
        α₆ * balancingLikeSeq 5 m₆| ↔
      m₁ = 2 ∧ m₂ = 1 ∧ m₃ = 1 ∧ m₄ = 1 ∧ m₅ = 1 ∧ m₆ = 1 ∧
        ((α₂ = 1 ∧ α₃ = 1 ∧ α₄ = 1 ∧ α₅ = 1 ∧ α₆ = 1) ∨
          (α₂ = -1 ∧ α₃ = -1 ∧ α₄ = -1 ∧ α₅ = -1 ∧ α₆ = -1)) := by
  constructor
  · intro heq
    have ⟨hgap, _⟩ := unitCoeff_abs_gap_le_two_and_param_le_five (by omega : 3 ≤ (5 : ℤ))
      hα₂ hα₃ hα₄ hα₅ hα₆ hm65 hm54 hm43 hm32 hm21 heq
    have hrhs_le : balancingLikeSeq 5 m₁ ≤ 5 * balancingLikeSeq 5 m₂ := by
      rw [heq]
      exact abs_unitSum_le_five_mul (by omega) hα₂ hα₃ hα₄ hα₅ hα₆ hm65 hm54 hm43 hm32
    have hm2_pos : 1 ≤ m₂ := by
      by_contra! hm20
      have hm2_eq : m₂ = 0 := by omega
      rw [hm2_eq, balancingLikeSeq_zero, mul_zero] at hrhs_le
      have hx1_pos : 0 < balancingLikeSeq 5 m₁ := balancingLikeSeq_pos (by omega) (by omega)
      omega
    by_cases hm2_gt1 : 2 ≤ m₂
    · exfalso
      have hx2_pos : 0 < balancingLikeSeq 5 m₂ := balancingLikeSeq_pos (by omega) hm2_pos
      have hm1_cases : m₁ = m₂ + 1 ∨ m₁ = m₂ + 2 := by omega
      rcases hm1_cases with rfl | rfl
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm2_gt1
        have hm3 : m₃ ≤ r + 2 := hm32
        have hm4 : m₄ ≤ r + 2 := hm43.trans hm32
        have hm5 : m₅ ≤ r + 2 := hm54.trans (hm43.trans hm32)
        have hm6 : m₆ ≤ r + 2 := hm65.trans (hm54.trans (hm43.trans hm32))
        rcases le_or_gt 0
          (α₂ * balancingLikeSeq 5 (r + 2) + α₃ * balancingLikeSeq 5 m₃ +
            α₄ * balancingLikeSeq 5 m₄ + α₅ * balancingLikeSeq 5 m₅ +
            α₆ * balancingLikeSeq 5 m₆) with hS | hS
        · rw [abs_of_nonneg hS] at heq
          exact balancingLikeSeq_five_succ_ne_unitSum hm3 hm4 hm5 hm6
            hα₂ hα₃ hα₄ hα₅ hα₆ heq
        · rw [abs_of_neg hS] at heq
          have heq' :
              balancingLikeSeq 5 (r + 3) =
                (-α₂) * balancingLikeSeq 5 (r + 2) + (-α₃) * balancingLikeSeq 5 m₃ +
                  (-α₄) * balancingLikeSeq 5 m₄ + (-α₅) * balancingLikeSeq 5 m₅ +
                  (-α₆) * balancingLikeSeq 5 m₆ := by
            linarith
          exact balancingLikeSeq_five_succ_ne_unitSum hm3 hm4 hm5 hm6
            (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
            (by rwa [abs_neg]) (by rwa [abs_neg]) heq'
      · have hstep2 := balancingLikeSeq_step_pow_le (by omega : 3 ≤ (5 : ℤ)) m₂ 2
        nlinarith
    · have hm2_eq1 : m₂ = 1 := by omega
      have hm3_le : m₃ ≤ 1 := by omega
      have hm4_le : m₄ ≤ 1 := by omega
      have hm5_le : m₅ ≤ 1 := by omega
      have hm6_le : m₆ ≤ 1 := by omega
      have hm1_cases : m₁ = 2 ∨ m₁ = 3 := by omega
      rcases hm1_cases with rfl | rfl
      · have h2 := unitCoeff_term_le_one_of_idx_le_one hα₂ (by omega : m₂ ≤ 1)
        have h3 := unitCoeff_term_le_one_of_idx_le_one hα₃ hm3_le
        have h4 := unitCoeff_term_le_one_of_idx_le_one hα₄ hm4_le
        have h5 := unitCoeff_term_le_one_of_idx_le_one hα₅ hm5_le
        have h6 := unitCoeff_term_le_one_of_idx_le_one hα₆ hm6_le
        have h5_eq : balancingLikeSeq 5 2 = 5 := by simp
        rw [h5_eq] at heq
        rcases eq_or_eq_neg_of_abs_eq heq.symm with hpos | hneg
        · have ht2 : α₂ * balancingLikeSeq 5 m₂ = 1 := by omega
          have ht3 : α₃ * balancingLikeSeq 5 m₃ = 1 := by omega
          have ht4 : α₄ * balancingLikeSeq 5 m₄ = 1 := by omega
          have ht5 : α₅ * balancingLikeSeq 5 m₅ = 1 := by omega
          have ht6 : α₆ * balancingLikeSeq 5 m₆ = 1 := by omega
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_one_of_idx_le_one (by omega) ht2
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_one_of_idx_le_one hm3_le ht3
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_one_of_idx_le_one hm4_le ht4
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_one_of_idx_le_one hm5_le ht5
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_one_of_idx_le_one hm6_le ht6
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        · have ht2 : α₂ * balancingLikeSeq 5 m₂ = -1 := by omega
          have ht3 : α₃ * balancingLikeSeq 5 m₃ = -1 := by omega
          have ht4 : α₄ * balancingLikeSeq 5 m₄ = -1 := by omega
          have ht5 : α₅ * balancingLikeSeq 5 m₅ = -1 := by omega
          have ht6 : α₆ * balancingLikeSeq 5 m₆ = -1 := by omega
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_neg_one_of_idx_le_one (by omega) ht2
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_neg_one_of_idx_le_one hm3_le ht3
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_neg_one_of_idx_le_one hm4_le ht4
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_neg_one_of_idx_le_one hm5_le ht5
          obtain ⟨rfl, rfl⟩ := unitCoeff_eq_neg_one_of_idx_le_one hm6_le ht6
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · rw [hm2_eq1] at hrhs_le
        simp at hrhs_le
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ <;>
      simp

/-- At $A = 5$ and $m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$, the five-term sum
$x_{m_1}(5) = x_{m_2}(5) + x_{m_3}(5) + x_{m_4}(5) + x_{m_5}(5) + x_{m_6}(5)$ holds if and only if
$m_1 = 2$ and $m_2 = m_3 = m_4 = m_5 = m_6 = 1$. -/
theorem numerical_example_five_unique {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ < m₁) :
    balancingLikeSeq 5 m₁ =
      balancingLikeSeq 5 m₂ + balancingLikeSeq 5 m₃ + balancingLikeSeq 5 m₄ +
        balancingLikeSeq 5 m₅ + balancingLikeSeq 5 m₆ ↔
      m₁ = 2 ∧ m₂ = 1 ∧ m₃ = 1 ∧ m₄ = 1 ∧ m₅ = 1 ∧ m₆ = 1 := by
  have hnonneg :
      0 ≤ balancingLikeSeq 5 m₂ + balancingLikeSeq 5 m₃ + balancingLikeSeq 5 m₄ +
        balancingLikeSeq 5 m₅ + balancingLikeSeq 5 m₆ := by
    have h := balancingLikeSeq_nonneg (by omega : 2 ≤ (5 : ℤ))
    linarith [h m₂, h m₃, h m₄, h m₅, h m₆]
  have habs := numerical_example_five_abs_unique hm65 hm54 hm43 hm32 hm21
    (α₂ := 1) (α₃ := 1) (α₄ := 1) (α₅ := 1) (α₆ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [one_mul, abs_of_nonneg hnonneg] using habs

/-- Explicit unit-coefficient solutions at the smaller parameters $A = 3$ and $A = 4$:
$x_4(3) = 2 x_3(3) + x_2(3) + 2 x_1(3) = 21$, $x_2(3) = 3 x_1(3) = 3$, and
$x_2(4) = 4 x_1(4) = 4$. -/
theorem numerical_example_three_and_four_solutions :
    balancingLikeSeq 3 4 =
        balancingLikeSeq 3 3 + balancingLikeSeq 3 3 + balancingLikeSeq 3 2 +
          balancingLikeSeq 3 1 + balancingLikeSeq 3 1 ∧
      balancingLikeSeq 3 2 =
        balancingLikeSeq 3 1 + balancingLikeSeq 3 1 + balancingLikeSeq 3 1 ∧
      balancingLikeSeq 4 2 =
        balancingLikeSeq 4 1 + balancingLikeSeq 4 1 + balancingLikeSeq 4 1 +
          balancingLikeSeq 4 1 := by
  have h33 : balancingLikeSeq 3 3 = 8 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, balancingLikeSeq_add_two]
    simp
  have h34 : balancingLikeSeq 3 4 = 21 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, balancingLikeSeq_add_two, h33]
    simp
  refine ⟨?_, by simp, by simp⟩
  rw [h34, h33]
  simp

end Papers.arxiv_2105_15127
