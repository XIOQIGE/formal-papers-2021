module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li and Lu Yan,
"The reciprocals of tails of the alternating Riemann zeta function",
arXiv:2106.10001v1, https://arxiv.org/abs/2106.10001. Original paper copyright
(c) 2021 Zhonghua Li and Lu Yan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2106_10001.Defs
public import Papers.arxiv_2106_10001.PolyBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Rational Polynomial Inequalities for Alternating Zeta Tails ($1 \le s \le 4$)

Formalization of the telescoping rational polynomial inequalities and unified existence theorems
from Section 2 ("Several inequalities", ``, lines 203–396) of Zhonghua Li and
Lu Yan, *The reciprocals of tails of the alternating Riemann zeta function*
(`arXiv:2106.10001v1`, `main.tex`), under standard Lean axioms.

Building on the rational bounding polynomials $f_s, g_s \in \mathbb{Q}[X]$ from
`Papers.arxiv_2106_10001.Defs` and their divergence and denominator sign guards from
`Papers.arxiv_2106_10001.PolyBounds`, we establish:

- **Lemma 2.1 (``, ``, ``, lines 211–234)**:
  `evenBoundPoly1_telescoping_bounds`, `oddBoundPoly1_telescoping_bounds`,
  `boundPoly1_telescoping_bounds`, `evenBoundPoly1_telescoping_bounds_pow_one`, and
  `oddBoundPoly1_telescoping_bounds_pow_one`.
- **Lemma 2.2 (``, ``, ``, lines 236–272)**:
  `evenBoundPoly2_telescoping_bounds`, `oddBoundPoly2_telescoping_bounds`, and
  `boundPoly2_telescoping_bounds`.
- **Lemma 2.3 (``, ``, lines 275–305)**:
  `evenBoundPoly3_telescoping_bounds` and threshold sharpness witness
  `not_evenBoundPoly3_telescoping_bounds_ten`.
- **Lemma 2.4 (``, ``, lines 308–339)**:
  `oddBoundPoly3_telescoping_bounds` and threshold sharpness witness
  `not_oddBoundPoly3_telescoping_bounds_three`.
- **Lemma 2.5 (``, ``, lines 342–367)**:
  `evenBoundPoly4_telescoping_bounds` and threshold sharpness witness
  `not_evenBoundPoly4_telescoping_bounds_four`.
- **Lemma 2.6 (``, ``, lines 370–395)**:
  `oddBoundPoly4_telescoping_bounds` and threshold sharpness witness
  `not_oddBoundPoly4_telescoping_bounds_five`.
- **Section 2 introductory existence statements (`lines 205–209`)**:
  `exists_bound_polys_of_le_four` (unsigned divergence $|f(k)|, |g(k)| \to \infty$) and
  `exists_bound_polys_of_le_four_signed` (signed divergence $f(k) \to -\infty$, $g(k) \to +\infty$).

## Formalization Notes

None.
-/

public section

open Filter Polynomial
open scoped Polynomial

namespace Papers.arxiv_2106_10001

/-! ### Private algebraic helpers -/

private lemma exists_nonneg_sub_of_le {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∃ u : ℝ, 0 ≤ u ∧ (k : ℝ) = u + (k₀ : ℝ) :=
  ⟨(k : ℝ) - (k₀ : ℝ), sub_nonneg.2 (Nat.cast_le.2 hk), (sub_add_cancel _ _).symm⟩

private lemma one_div_sub_lt_iff {a b c d : ℝ} (hab : 0 < a * b) (hcd : 0 < c * d) :
    1 / a - 1 / b < 1 / c - 1 / d ↔ 0 < (d - c) * (a * b) - (b - a) * (c * d) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne'
  have hc : c ≠ 0 := left_ne_zero_of_mul hcd.ne'
  have hd : d ≠ 0 := right_ne_zero_of_mul hcd.ne'
  have habcd : 0 < a * b * (c * d) := mul_pos hab hcd
  rw [← sub_pos]
  have h_eq : 1 / c - 1 / d - (1 / a - 1 / b) =
      ((d - c) * (a * b) - (b - a) * (c * d)) / (a * b * (c * d)) := by
    field_simp
  rw [h_eq]
  exact div_pos_iff_of_pos_right habcd

private lemma even_double_ineq_of_num_pos {f₀ f₁ c d : ℝ}
    (hf₀ : f₀ < -1) (hf₁ : f₁ < -1) (hc : 0 < c) (hd : 0 < d)
    (hL : 0 < (d - c) * ((f₀ + 1) * (f₁ + 1)) - (f₁ - f₀) * (c * d))
    (hR : 0 < (f₁ - f₀) * (c * d) - (d - c) * (f₀ * f₁)) :
    1 / (f₀ + 1) - 1 / (f₁ + 1) < -1 / d + 1 / c ∧
      -1 / d + 1 / c < 1 / f₀ - 1 / f₁ := by
  have hmid : -1 / d + 1 / c = 1 / c - 1 / d := by ring
  have hL' : 0 < (d - c) * ((f₀ + 1) * (f₁ + 1)) - (f₁ + 1 - (f₀ + 1)) * (c * d) := by
    convert hL using 1; ring
  rw [hmid]
  exact ⟨(one_div_sub_lt_iff (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_pos hc hd)).2 hL',
    (one_div_sub_lt_iff (mul_pos hc hd)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hR⟩

private lemma odd_double_ineq_of_num_pos {g₀ g₁ c d : ℝ}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hc : 0 < c) (hd : 0 < d)
    (hL : 0 < (d - c) * ((g₀ + 1) * (g₁ + 1)) - (g₁ - g₀) * (c * d))
    (hR : 0 < (g₁ - g₀) * (c * d) - (d - c) * (g₀ * g₁)) :
    1 / (g₀ + 1) - 1 / (g₁ + 1) < 1 / c - 1 / d ∧
      1 / c - 1 / d < 1 / g₀ - 1 / g₁ := by
  have hL' : 0 < (d - c) * ((g₀ + 1) * (g₁ + 1)) - (g₁ + 1 - (g₀ + 1)) * (c * d) := by
    convert hL using 1; ring
  exact ⟨(one_div_sub_lt_iff (mul_pos (by linarith) (by linarith)) (mul_pos hc hd)).2 hL',
    (one_div_sub_lt_iff (mul_pos hc hd) (mul_pos hg₀ hg₁)).2 hR⟩

/-! ### Telescoping double inequalities ($s = 1, 2, 3, 4$) and threshold sharpness -/

/-- For every positive integer $k \ge 1$, the paired even term $-\frac{1}{2k} + \frac{1}{2k+1}$
lies strictly between $\frac{1}{f_1(k)+1} - \frac{1}{f_1(k+1)+1}$ and
$\frac{1}{f_1(k)} - \frac{1}{f_1(k+1)}$, where $f_1(k) = -4k$. -/
theorem evenBoundPoly1_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) + 1) ∧
    -1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) + 1) <
      1 / (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine even_double_ineq_of_num_pos (evenBoundPoly1_lt_neg_one hk)
    (evenBoundPoly1_lt_neg_one (by omega)) (by linarith) (by linarith) ?_ ?_
  · have h_eq : (2 * (k : ℝ) - (2 * (k : ℝ) + 1)) *
        (((↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ))) = 3 := by
      simp only [evenBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ))) -
        (2 * (k : ℝ) - (2 * (k : ℝ) + 1)) *
          ((↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) *
            (↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) = 8 * u + 8 := by
      simp only [evenBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- For every positive integer $k \ge 1$, the paired odd term $\frac{1}{2k-1} - \frac{1}{2k}$
lies strictly between $\frac{1}{g_1(k)+1} - \frac{1}{g_1(k+1)+1}$ and
$\frac{1}{g_1(k)} - \frac{1}{g_1(k+1)}$, where $g_1(k) = 4k - 3$. -/
theorem oddBoundPoly1_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ)) ∧
    1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ)) <
      1 / (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine odd_double_ineq_of_num_pos (oddBoundPoly1_pos hk)
    (oddBoundPoly1_pos (by omega)) (by linarith) (by linarith) ?_ ?_
  · have h_eq : (2 * (k : ℝ) - (2 * (k : ℝ) - 1)) *
        (((↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) * (2 * (k : ℝ))) = 8 * u + 4 := by
      simp only [oddBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) * (2 * (k : ℝ))) -
        (2 * (k : ℝ) - (2 * (k : ℝ) - 1)) *
          ((↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) *
            (↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) = 3 := by
      simp only [oddBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Combined telescoping double inequalities for both $f_1(k) = -4k$ and $g_1(k) = 4k - 3$ for
every positive integer $k \ge 1$. -/
theorem boundPoly1_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 / ((↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) + 1) ∧
    -1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) + 1) <
      1 / (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    (1 / ((↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ)) ∧
    1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ)) <
      1 / (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :=
  ⟨evenBoundPoly1_telescoping_bounds hk, oddBoundPoly1_telescoping_bounds hk⟩

/-- Uniform exponent-$1$ form of `evenBoundPoly1_telescoping_bounds` with $(2k)^1$ and $(2k+1)^1$,
matching the general exponent-$s$ template at $s = 1$. -/
theorem evenBoundPoly1_telescoping_bounds_pow_one {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) ^ 1 + 1 / (2 * (k : ℝ) + 1) ^ 1 ∧
    -1 / (2 * (k : ℝ)) ^ 1 + 1 / (2 * (k : ℝ) + 1) ^ 1 <
      1 / (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  simpa only [pow_one] using evenBoundPoly1_telescoping_bounds hk

/-- Uniform exponent-$1$ form of `oddBoundPoly1_telescoping_bounds` with $(2k-1)^1$ and $(2k)^1$,
matching the general exponent-$s$ template at $s = 1$. -/
theorem oddBoundPoly1_telescoping_bounds_pow_one {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) ^ 1 - 1 / (2 * (k : ℝ)) ^ 1 ∧
    1 / (2 * (k : ℝ) - 1) ^ 1 - 1 / (2 * (k : ℝ)) ^ 1 <
      1 / (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly1.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  simpa only [pow_one] using oddBoundPoly1_telescoping_bounds hk

/-- For every positive integer $k \ge 1$, the paired even term
$-\frac{1}{(2k)^2} + \frac{1}{(2k+1)^2}$ lies strictly between
$\frac{1}{f_2(k)+1} - \frac{1}{f_2(k+1)+1}$ and $\frac{1}{f_2(k)} - \frac{1}{f_2(k+1)}$, where
$f_2(k) = -2(2k - \tfrac{1}{2})^2 - \tfrac{3}{2}$. -/
theorem evenBoundPoly2_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) ^ 2 + 1 / (2 * (k : ℝ) + 1) ^ 2 ∧
    -1 / (2 * (k : ℝ)) ^ 2 + 1 / (2 * (k : ℝ) + 1) ^ 2 <
      1 / (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine even_double_ineq_of_num_pos (evenBoundPoly2_lt_neg_one hk)
    (evenBoundPoly2_lt_neg_one (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 2 - (2 * (k : ℝ) + 1) ^ 2) *
        (((↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2) =
        64 * u ^ 3 + 240 * u ^ 2 + 276 * u + 95 := by
      simp only [evenBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2) -
        ((2 * (k : ℝ)) ^ 2 - (2 * (k : ℝ) + 1) ^ 2) *
          ((↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) *
            (↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) = 48 * u + 60 := by
      simp only [evenBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- For every positive integer $k \ge 1$, the paired odd term
$\frac{1}{(2k-1)^2} - \frac{1}{(2k)^2}$ lies strictly between
$\frac{1}{g_2(k)+1} - \frac{1}{g_2(k+1)+1}$ and $\frac{1}{g_2(k)} - \frac{1}{g_2(k+1)}$, where
$g_2(k) = 2(2k - \tfrac{3}{2})^2 + \tfrac{1}{2}$. -/
theorem oddBoundPoly2_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / ((↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) ^ 2 - 1 / (2 * (k : ℝ)) ^ 2 ∧
    1 / (2 * (k : ℝ) - 1) ^ 2 - 1 / (2 * (k : ℝ)) ^ 2 <
      1 / (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine odd_double_ineq_of_num_pos (oddBoundPoly2_pos hk)
    (oddBoundPoly2_pos (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 2 - (2 * (k : ℝ) - 1) ^ 2) *
        (((↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ)) ^ 2) = 48 * u + 36 := by
      simp only [oddBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ)) ^ 2) -
        ((2 * (k : ℝ)) ^ 2 - (2 * (k : ℝ) - 1) ^ 2) *
          ((↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) *
            (↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) =
        64 * u ^ 3 + 144 * u ^ 2 + 84 * u + 9 := by
      simp only [oddBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Combined telescoping double inequalities for both
$f_2(k) = -2(2k - \tfrac{1}{2})^2 - \tfrac{3}{2}$ and
$g_2(k) = 2(2k - \tfrac{3}{2})^2 + \tfrac{1}{2}$ for every positive integer $k \ge 1$. -/
theorem boundPoly2_telescoping_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 / ((↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) ^ 2 + 1 / (2 * (k : ℝ) + 1) ^ 2 ∧
    -1 / (2 * (k : ℝ)) ^ 2 + 1 / (2 * (k : ℝ) + 1) ^ 2 <
      1 / (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    (1 / ((↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) ^ 2 - 1 / (2 * (k : ℝ)) ^ 2 ∧
    1 / (2 * (k : ℝ) - 1) ^ 2 - 1 / (2 * (k : ℝ)) ^ 2 <
      1 / (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly2.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :=
  ⟨evenBoundPoly2_telescoping_bounds hk, oddBoundPoly2_telescoping_bounds hk⟩

/-- For every integer $k \ge 11$, the paired even term $-\frac{1}{(2k)^3} + \frac{1}{(2k+1)^3}$
lies strictly between $\frac{1}{f_3(k)+1} - \frac{1}{f_3(k+1)+1}$ and
$\frac{1}{f_3(k)} - \frac{1}{f_3(k+1)}$, where $f_3(k) = -16k^3 + 12k^2 - 9k + 1$. -/
theorem evenBoundPoly3_telescoping_bounds {k : ℕ} (hk : 11 ≤ k) :
    1 / ((↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 ∧
    -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 <
      1 / (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hc : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine even_double_ineq_of_num_pos (evenBoundPoly3_lt_neg_one hk)
    (evenBoundPoly3_lt_neg_one (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 3 - (2 * (k : ℝ) + 1) ^ 3) *
        (((↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 3 * (2 * (k : ℝ)) ^ 3) =
        96 * u ^ 5 + 4308 * u ^ 4 + 72470 * u ^ 3 + 541635 * u ^ 2 + 1517571 * u + 506 := by
      simp only [evenBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 3 * (2 * (k : ℝ)) ^ 3) -
        ((2 * (k : ℝ)) ^ 3 - (2 * (k : ℝ) + 1) ^ 3) *
          ((↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) *
            (↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) =
        288 * u ^ 5 + 17292 * u ^ 4 + 413970 * u ^ 3 + 4940721 * u ^ 2 +
          29404323 * u + 69824886 := by
      simp only [evenBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Sharpness of the threshold $k \ge 11$ for $f_3$: at $k = 10$, the lower telescoping inequality
for $-\frac{1}{(2k)^3} + \frac{1}{(2k+1)^3}$ fails. -/
theorem not_evenBoundPoly3_telescoping_bounds_ten :
    ¬ (1 / ((↑(evenBoundPoly3.eval ((10 : ℕ) : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly3.eval ((10 + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * ((10 : ℕ) : ℝ)) ^ 3 + 1 / (2 * ((10 : ℕ) : ℝ) + 1) ^ 3 ∧
    -1 / (2 * ((10 : ℕ) : ℝ)) ^ 3 + 1 / (2 * ((10 : ℕ) : ℝ) + 1) ^ 3 <
      1 / (↑(evenBoundPoly3.eval ((10 : ℕ) : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly3.eval ((10 + 1 : ℕ) : ℚ)) : ℝ)) := by
  norm_num [evenBoundPoly3_eval]

/-- For every integer $k \ge 4$, the paired odd term $\frac{1}{(2k-1)^3} - \frac{1}{(2k)^3}$ lies
strictly between $\frac{1}{g_3(k)+1} - \frac{1}{g_3(k+1)+1}$ and
$\frac{1}{g_3(k)} - \frac{1}{g_3(k+1)}$, where $g_3(k) = 16k^3 - 36k^2 + 33k - 12$. -/
theorem oddBoundPoly3_telescoping_bounds {k : ℕ} (hk : 4 ≤ k) :
    1 / ((↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 ∧
    1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 <
      1 / (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hc : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine odd_double_ineq_of_num_pos (oddBoundPoly3_pos (by omega))
    (oddBoundPoly3_pos (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 3 - (2 * (k : ℝ) - 1) ^ 3) *
        (((↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 3 * (2 * (k : ℝ)) ^ 3) =
        96 * u ^ 5 + 2892 * u ^ 4 + 29990 * u ^ 3 + 143715 * u ^ 2 + 327771 * u + 288934 := by
      simp only [oddBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 3 * (2 * (k : ℝ)) ^ 3) -
        ((2 * (k : ℝ)) ^ 3 - (2 * (k : ℝ) - 1) ^ 3) *
          ((↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) *
            (↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) =
        288 * u ^ 5 + 4308 * u ^ 4 + 24450 * u ^ 3 + 63729 * u ^ 2 + 70443 * u + 18984 := by
      simp only [oddBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Sharpness of the threshold $k \ge 4$ for $g_3$: at $k = 3$, the upper telescoping inequality
for $\frac{1}{(2k-1)^3} - \frac{1}{(2k)^3}$ fails. -/
theorem not_oddBoundPoly3_telescoping_bounds_three :
    ¬ (1 / ((↑(oddBoundPoly3.eval ((3 : ℕ) : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly3.eval ((3 + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * ((3 : ℕ) : ℝ) - 1) ^ 3 - 1 / (2 * ((3 : ℕ) : ℝ)) ^ 3 ∧
    1 / (2 * ((3 : ℕ) : ℝ) - 1) ^ 3 - 1 / (2 * ((3 : ℕ) : ℝ)) ^ 3 <
      1 / (↑(oddBoundPoly3.eval ((3 : ℕ) : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly3.eval ((3 + 1 : ℕ) : ℚ)) : ℝ)) := by
  norm_num [oddBoundPoly3_eval]

/-- For every integer $k \ge 5$, the paired even term $-\frac{1}{(2k)^4} + \frac{1}{(2k+1)^4}$
lies strictly between $\frac{1}{f_4(k)+1} - \frac{1}{f_4(k+1)+1}$ and
$\frac{1}{f_4(k)} - \frac{1}{f_4(k+1)}$, where $f_4(k) = -32k^4 + 32k^3 - 32k^2 + 12k + 7$. -/
theorem evenBoundPoly4_telescoping_bounds {k : ℕ} (hk : 5 ≤ k) :
    1 / ((↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * (k : ℝ)) ^ 4 + 1 / (2 * (k : ℝ) + 1) ^ 4 ∧
    -1 / (2 * (k : ℝ)) ^ 4 + 1 / (2 * (k : ℝ) + 1) ^ 4 <
      1 / (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hc : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine even_double_ineq_of_num_pos (evenBoundPoly4_lt_neg_one hk)
    (evenBoundPoly4_lt_neg_one (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 4 - (2 * (k : ℝ) + 1) ^ 4) *
        (((↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 4 * (2 * (k : ℝ)) ^ 4) =
        52480 * u ^ 5 + 1377600 * u ^ 4 + 14467840 * u ^ 3 + 75988080 * u ^ 2 +
          199594384 * u + 209750016 := by
      simp only [evenBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) + 1) ^ 4 * (2 * (k : ℝ)) ^ 4) -
        ((2 * (k : ℝ)) ^ 4 - (2 * (k : ℝ) + 1) ^ 4) *
          ((↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) *
            (↑(evenBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) =
        2048 * u ^ 7 + 75264 * u ^ 6 + 1137408 * u ^ 5 + 9112320 * u ^ 4 +
          41221792 * u ^ 3 + 102029256 * u ^ 2 + 117616688 * u + 33275949 := by
      simp only [evenBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Sharpness of the threshold $k \ge 5$ for $f_4$: at $k = 4$, the upper telescoping inequality
for $-\frac{1}{(2k)^4} + \frac{1}{(2k+1)^4}$ fails. -/
theorem not_evenBoundPoly4_telescoping_bounds_four :
    ¬ (1 / ((↑(evenBoundPoly4.eval ((4 : ℕ) : ℚ)) : ℝ) + 1) -
        1 / ((↑(evenBoundPoly4.eval ((4 + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      -1 / (2 * ((4 : ℕ) : ℝ)) ^ 4 + 1 / (2 * ((4 : ℕ) : ℝ) + 1) ^ 4 ∧
    -1 / (2 * ((4 : ℕ) : ℝ)) ^ 4 + 1 / (2 * ((4 : ℕ) : ℝ) + 1) ^ 4 <
      1 / (↑(evenBoundPoly4.eval ((4 : ℕ) : ℚ)) : ℝ) -
        1 / (↑(evenBoundPoly4.eval ((4 + 1 : ℕ) : ℚ)) : ℝ)) := by
  norm_num [evenBoundPoly4_eval]

/-- For every integer $k \ge 6$, the paired odd term $\frac{1}{(2k-1)^4} - \frac{1}{(2k)^4}$ lies
strictly between $\frac{1}{g_4(k)+1} - \frac{1}{g_4(k+1)+1}$ and
$\frac{1}{g_4(k)} - \frac{1}{g_4(k+1)}$, where $g_4(k) = 32k^4 - 96k^3 + 128k^2 - 84k + 12$. -/
theorem oddBoundPoly4_telescoping_bounds {k : ℕ} (hk : 6 ≤ k) :
    1 / ((↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * (k : ℝ) - 1) ^ 4 - 1 / (2 * (k : ℝ)) ^ 4 ∧
    1 / (2 * (k : ℝ) - 1) ^ 4 - 1 / (2 * (k : ℝ)) ^ 4 <
      1 / (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hc : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hd : 0 < 2 * (k : ℝ) := by linarith
  refine odd_double_ineq_of_num_pos (oddBoundPoly4_pos hk)
    (oddBoundPoly4_pos (by omega)) (by positivity) (by positivity) ?_ ?_
  · have h_eq : ((2 * (k : ℝ)) ^ 4 - (2 * (k : ℝ) - 1) ^ 4) *
        (((↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) + 1) *
          ((↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1)) -
        ((↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 4 * (2 * (k : ℝ)) ^ 4) =
        2048 * u ^ 7 + 82432 * u ^ 6 + 1373952 * u ^ 5 + 12247040 * u ^ 4 +
          62482592 * u ^ 3 + 179024088 * u ^ 2 + 255488224 * u + 123350587 := by
      simp only [oddBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  · have h_eq : ((↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ) -
          (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ)) *
          ((2 * (k : ℝ) - 1) ^ 4 * (2 * (k : ℝ)) ^ 4) -
        ((2 * (k : ℝ)) ^ 4 - (2 * (k : ℝ) - 1) ^ 4) *
          ((↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) *
            (↑(oddBoundPoly4.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) =
        52480 * u ^ 5 + 1508800 * u ^ 4 + 17354240 * u ^ 3 + 99821840 * u ^ 2 +
          287138544 * u + 330440448 := by
      simp only [oddBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity

/-- Sharpness of the threshold $k \ge 6$ for $g_4$: at $k = 5$, the lower telescoping inequality
for $\frac{1}{(2k-1)^4} - \frac{1}{(2k)^4}$ fails. -/
theorem not_oddBoundPoly4_telescoping_bounds_five :
    ¬ (1 / ((↑(oddBoundPoly4.eval ((5 : ℕ) : ℚ)) : ℝ) + 1) -
        1 / ((↑(oddBoundPoly4.eval ((5 + 1 : ℕ) : ℚ)) : ℝ) + 1) <
      1 / (2 * ((5 : ℕ) : ℝ) - 1) ^ 4 - 1 / (2 * ((5 : ℕ) : ℝ)) ^ 4 ∧
    1 / (2 * ((5 : ℕ) : ℝ) - 1) ^ 4 - 1 / (2 * ((5 : ℕ) : ℝ)) ^ 4 <
      1 / (↑(oddBoundPoly4.eval ((5 : ℕ) : ℚ)) : ℝ) -
        1 / (↑(oddBoundPoly4.eval ((5 + 1 : ℕ) : ℚ)) : ℝ)) := by
  norm_num [oddBoundPoly4_eval]

/-! ### Unified existence of bounding polynomials for $1 \le s \le 4$ -/

/-- For every integer $s$ with $1 \le s \le 4$, there exist rational polynomials
$f, g \in \mathbb{Q}[X]$ and positive integer thresholds $k_{\mathrm{even}}, k_{\mathrm{odd}} \ge 1$
such that $|f(k)| \to \infty$ and $|g(k)| \to \infty$ as $k \to \infty$, the even-pair telescoping
bounds hold for all $k \ge k_{\mathrm{even}}$, and the odd-pair telescoping bounds hold for all
$k \ge k_{\mathrm{odd}}$. -/
theorem exists_bound_polys_of_le_four {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    ∃ (f g : ℚ[X]) (k_even k_odd : ℕ),
      1 ≤ k_even ∧ 1 ≤ k_odd ∧
      Tendsto (fun k : ℕ ↦ |(↑(f.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
      Tendsto (fun k : ℕ ↦ |(↑(g.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
      (∀ k : ℕ, k_even ≤ k →
        1 / ((↑(f.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(f.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
          1 / (↑(f.eval (k : ℚ)) : ℝ) -
            1 / (↑(f.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
      (∀ k : ℕ, k_odd ≤ k →
        1 / ((↑(g.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(g.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
          1 / (↑(g.eval (k : ℚ)) : ℝ) -
            1 / (↑(g.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) := by
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl
  · exact ⟨evenBoundPoly1, oddBoundPoly1, 1, 1, le_rfl, le_rfl,
      tendsto_abs_evenBoundPoly1_atTop, tendsto_abs_oddBoundPoly1_atTop,
      fun _ hk ↦ evenBoundPoly1_telescoping_bounds_pow_one hk,
      fun _ hk ↦ oddBoundPoly1_telescoping_bounds_pow_one hk⟩
  · exact ⟨evenBoundPoly2, oddBoundPoly2, 1, 1, le_rfl, le_rfl,
      tendsto_abs_evenBoundPoly2_atTop, tendsto_abs_oddBoundPoly2_atTop,
      fun _ hk ↦ evenBoundPoly2_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly2_telescoping_bounds hk⟩
  · exact ⟨evenBoundPoly3, oddBoundPoly3, 11, 4, by decide, by decide,
      tendsto_abs_evenBoundPoly3_atTop, tendsto_abs_oddBoundPoly3_atTop,
      fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk⟩
  · exact ⟨evenBoundPoly4, oddBoundPoly4, 5, 6, by decide, by decide,
      tendsto_abs_evenBoundPoly4_atTop, tendsto_abs_oddBoundPoly4_atTop,
      fun _ hk ↦ evenBoundPoly4_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly4_telescoping_bounds hk⟩

/-- Signed variant of `exists_bound_polys_of_le_four`: for every integer $s$ with $1 \le s \le 4$,
there exist rational polynomials $f, g \in \mathbb{Q}[X]$ and thresholds
$k_{\mathrm{even}}, k_{\mathrm{odd}} \ge 1$ such that $f(k) \to -\infty$ and $g(k) \to +\infty$
as $k \to \infty$, together with the even- and odd-pair telescoping double inequalities. -/
theorem exists_bound_polys_of_le_four_signed {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    ∃ (f g : ℚ[X]) (k_even k_odd : ℕ),
      1 ≤ k_even ∧ 1 ≤ k_odd ∧
      Tendsto (fun k : ℕ ↦ (↑(f.eval (k : ℚ)) : ℝ)) atTop atBot ∧
      Tendsto (fun k : ℕ ↦ (↑(g.eval (k : ℚ)) : ℝ)) atTop atTop ∧
      (∀ k : ℕ, k_even ≤ k →
        1 / ((↑(f.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(f.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
          1 / (↑(f.eval (k : ℚ)) : ℝ) -
            1 / (↑(f.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
      (∀ k : ℕ, k_odd ≤ k →
        1 / ((↑(g.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(g.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
          1 / (↑(g.eval (k : ℚ)) : ℝ) -
            1 / (↑(g.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) := by
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl
  · exact ⟨evenBoundPoly1, oddBoundPoly1, 1, 1, le_rfl, le_rfl,
      tendsto_evenBoundPoly1_atBot, tendsto_oddBoundPoly1_atTop,
      fun _ hk ↦ evenBoundPoly1_telescoping_bounds_pow_one hk,
      fun _ hk ↦ oddBoundPoly1_telescoping_bounds_pow_one hk⟩
  · exact ⟨evenBoundPoly2, oddBoundPoly2, 1, 1, le_rfl, le_rfl,
      tendsto_evenBoundPoly2_atBot, tendsto_oddBoundPoly2_atTop,
      fun _ hk ↦ evenBoundPoly2_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly2_telescoping_bounds hk⟩
  · exact ⟨evenBoundPoly3, oddBoundPoly3, 11, 4, by decide, by decide,
      tendsto_evenBoundPoly3_atBot, tendsto_oddBoundPoly3_atTop,
      fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk⟩
  · exact ⟨evenBoundPoly4, oddBoundPoly4, 5, 6, by decide, by decide,
      tendsto_evenBoundPoly4_atBot, tendsto_oddBoundPoly4_atTop,
      fun _ hk ↦ evenBoundPoly4_telescoping_bounds hk,
      fun _ hk ↦ oddBoundPoly4_telescoping_bounds hk⟩

end Papers.arxiv_2106_10001
