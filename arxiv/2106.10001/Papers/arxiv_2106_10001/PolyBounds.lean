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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2106_10001.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergence and Denominator Sign Guards for Bounding Polynomials ($1 \le s \le 4$)

Asymptotic divergence as $k \to \infty$ and strict denominator sign bounds on $\mathbb{R}$ for the
eight rational bounding polynomials $f_s, g_s \in \mathbb{Q}[X]$ ($s \in \{1, 2, 3, 4\}$) of
Section 2 (``, lines 211–395) in Zhonghua Li and Lu Yan,
*The reciprocals of tails of the alternating Riemann zeta function* (`arXiv:2106.10001v1`), under
standard Lean axioms.

## Main declarations

- **Divergence as $k \to \infty$**:
  - `Papers.arxiv_2106_10001.tendsto_evenBoundPoly1_atBot`,
    `Papers.arxiv_2106_10001.tendsto_abs_evenBoundPoly1_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_oddBoundPoly1_atTop`,
    `Papers.arxiv_2106_10001.tendsto_abs_oddBoundPoly1_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_evenBoundPoly2_atBot`,
    `Papers.arxiv_2106_10001.tendsto_abs_evenBoundPoly2_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_oddBoundPoly2_atTop`,
    `Papers.arxiv_2106_10001.tendsto_abs_oddBoundPoly2_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_evenBoundPoly3_atBot`,
    `Papers.arxiv_2106_10001.tendsto_abs_evenBoundPoly3_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_oddBoundPoly3_atTop`,
    `Papers.arxiv_2106_10001.tendsto_abs_oddBoundPoly3_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_evenBoundPoly4_atBot`,
    `Papers.arxiv_2106_10001.tendsto_abs_evenBoundPoly4_atTop`,
  - `Papers.arxiv_2106_10001.tendsto_oddBoundPoly4_atTop`,
    `Papers.arxiv_2106_10001.tendsto_abs_oddBoundPoly4_atTop`.
- **Denominator sign guards on $\mathbb{R}$**:
  - `Papers.arxiv_2106_10001.evenBoundPoly1_lt_neg_one`,
    `Papers.arxiv_2106_10001.oddBoundPoly1_pos`,
  - `Papers.arxiv_2106_10001.evenBoundPoly2_lt_neg_one`,
    `Papers.arxiv_2106_10001.oddBoundPoly2_pos`,
  - `Papers.arxiv_2106_10001.evenBoundPoly3_lt_neg_one`,
    `Papers.arxiv_2106_10001.oddBoundPoly3_pos`,
  - `Papers.arxiv_2106_10001.evenBoundPoly4_lt_neg_one`,
    `Papers.arxiv_2106_10001.oddBoundPoly4_pos`.
-/

public section

open Filter Polynomial
open scoped Polynomial

namespace Papers.arxiv_2106_10001

/-! ### Private algebraic and filter helpers -/

private lemma exists_nonneg_sub_of_le {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∃ u : ℝ, 0 ≤ u ∧ (k : ℝ) = u + (k₀ : ℝ) :=
  ⟨(k : ℝ) - (k₀ : ℝ), sub_nonneg.2 (Nat.cast_le.2 hk), (sub_add_cancel _ _).symm⟩

private lemma tendsto_atBot_of_le_neg_natCast {F : ℕ → ℝ} {N : ℕ}
    (hF : ∀ k : ℕ, N ≤ k → F k ≤ -(k : ℝ)) :
    Tendsto F atTop atBot := by
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop N] with k hk using hF k hk

private lemma tendsto_atTop_of_natCast_le {F : ℕ → ℝ} {N : ℕ}
    (hF : ∀ k : ℕ, N ≤ k → (k : ℝ) ≤ F k) :
    Tendsto F atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N] with k hk using hF k hk

private lemma tendsto_abs_atTop_of_atBot {F : ℕ → ℝ} (hF : Tendsto F atTop atBot) :
    Tendsto (fun k ↦ |F k|) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ neg_le_abs (F k)) (tendsto_neg_atBot_atTop.comp hF)

private lemma tendsto_abs_atTop_of_atTop {F : ℕ → ℝ} (hF : Tendsto F atTop atTop) :
    Tendsto (fun k ↦ |F k|) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ le_abs_self (F k)) hF

/-! ### Divergence to infinity as $k \to \infty$ -/

/-- As $k \to \infty$ in $\mathbb{N}$, $f_1(k) = -4k$ tends to $-\infty$ in $\mathbb{R}$. -/
theorem tendsto_evenBoundPoly1_atBot :
    Tendsto (fun k : ℕ ↦ (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ)) atTop atBot := by
  refine tendsto_atBot_of_le_neg_natCast (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ -(k : ℝ) - (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) := by
    have h_eq : -(k : ℝ) - (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) = 3 * u + 6 := by
      simp only [evenBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|f_1(k)| = |-4k|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_evenBoundPoly1_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly1.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atBot tendsto_evenBoundPoly1_atBot

/-- As $k \to \infty$ in $\mathbb{N}$, $g_1(k) = 4k - 3$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_oddBoundPoly1_atTop :
    Tendsto (fun k : ℕ ↦ (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_of_natCast_le (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) - (k : ℝ) := by
    have h_eq : (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) - (k : ℝ) = 3 * u + 3 := by
      simp only [oddBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|g_1(k)| = |4k - 3|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_oddBoundPoly1_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly1.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atTop tendsto_oddBoundPoly1_atTop

/-- As $k \to \infty$ in $\mathbb{N}$, $f_2(k) = -2(2k - \tfrac{1}{2})^2 - \tfrac{3}{2}$ tends to
$-\infty$ in $\mathbb{R}$. -/
theorem tendsto_evenBoundPoly2_atBot :
    Tendsto (fun k : ℕ ↦ (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ)) atTop atBot := by
  refine tendsto_atBot_of_le_neg_natCast (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ -(k : ℝ) - (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) := by
    have h_eq : -(k : ℝ) - (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) = 8 * u ^ 2 + 27 * u + 24 := by
      simp only [evenBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|f_2(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_evenBoundPoly2_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly2.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atBot tendsto_evenBoundPoly2_atBot

/-- As $k \to \infty$ in $\mathbb{N}$, $g_2(k) = 2(2k - \tfrac{3}{2})^2 + \tfrac{1}{2}$ tends to
$+\infty$ in $\mathbb{R}$. -/
theorem tendsto_oddBoundPoly2_atTop :
    Tendsto (fun k : ℕ ↦ (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_of_natCast_le (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) - (k : ℝ) := by
    have h_eq : (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) - (k : ℝ) = 8 * u ^ 2 + 19 * u + 11 := by
      simp only [oddBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|g_2(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_oddBoundPoly2_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly2.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atTop tendsto_oddBoundPoly2_atTop

/-- As $k \to \infty$ in $\mathbb{N}$, $f_3(k) = -16k^3 + 12k^2 - 9k + 1$ tends to $-\infty$ in
$\mathbb{R}$. -/
theorem tendsto_evenBoundPoly3_atBot :
    Tendsto (fun k : ℕ ↦ (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)) atTop atBot := by
  refine tendsto_atBot_of_le_neg_natCast (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ -(k : ℝ) - (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) := by
    have h_eq : -(k : ℝ) - (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) =
        16 * u ^ 3 + 84 * u ^ 2 + 152 * u + 95 := by
      simp only [evenBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|f_3(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_evenBoundPoly3_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atBot tendsto_evenBoundPoly3_atBot

/-- As $k \to \infty$ in $\mathbb{N}$, $g_3(k) = 16k^3 - 36k^2 + 33k - 12$ tends to $+\infty$ in
$\mathbb{R}$. -/
theorem tendsto_oddBoundPoly3_atTop :
    Tendsto (fun k : ℕ ↦ (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_of_natCast_le (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) - (k : ℝ) := by
    have h_eq : (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) - (k : ℝ) =
        16 * u ^ 3 + 60 * u ^ 2 + 80 * u + 36 := by
      simp only [oddBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|g_3(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_oddBoundPoly3_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atTop tendsto_oddBoundPoly3_atTop

/-- As $k \to \infty$ in $\mathbb{N}$, $f_4(k) = -32k^4 + 32k^3 - 32k^2 + 12k + 7$ tends to
$-\infty$ in $\mathbb{R}$. -/
theorem tendsto_evenBoundPoly4_atBot :
    Tendsto (fun k : ℕ ↦ (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ)) atTop atBot := by
  refine tendsto_atBot_of_le_neg_natCast (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ -(k : ℝ) - (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) := by
    have h_eq : -(k : ℝ) - (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) =
        32 * u ^ 4 + 224 * u ^ 3 + 608 * u ^ 2 + 755 * u + 351 := by
      simp only [evenBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|f_4(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_evenBoundPoly4_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly4.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atBot tendsto_evenBoundPoly4_atBot

/-- As $k \to \infty$ in $\mathbb{N}$, $g_4(k) = 32k^4 - 96k^3 + 128k^2 - 84k + 12$ tends to
$+\infty$ in $\mathbb{R}$. -/
theorem tendsto_oddBoundPoly4_atTop :
    Tendsto (fun k : ℕ ↦ (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_of_natCast_le (N := 2) fun k hk ↦ ?_
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hdiff : 0 ≤ (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) - (k : ℝ) := by
    have h_eq : (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) - (k : ℝ) =
        32 * u ^ 4 + 160 * u ^ 3 + 320 * u ^ 2 + 299 * u + 98 := by
      simp only [oddBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- As $k \to \infty$ in $\mathbb{N}$, $|g_4(k)|$ tends to $+\infty$ in $\mathbb{R}$. -/
theorem tendsto_abs_oddBoundPoly4_atTop :
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly4.eval (k : ℚ)) : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_of_atTop tendsto_oddBoundPoly4_atTop

/-! ### Denominator sign guards on $\mathbb{R}$ -/

/-- For every integer $k \ge 1$, $f_1(k) < -1$, ensuring both $f_1(k)$ and $f_1(k) + 1$ are
strictly negative. -/
theorem evenBoundPoly1_lt_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) < -1 := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hpos : 0 < -1 - (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) := by
    have h_eq : -1 - (↑(evenBoundPoly1.eval (k : ℚ)) : ℝ) = 4 * u + 3 := by
      simp only [evenBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- For every integer $k \ge 1$, $g_1(k) > 0$, ensuring both $g_1(k)$ and $g_1(k) + 1$ are
strictly positive. -/
theorem oddBoundPoly1_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have h_eq : (↑(oddBoundPoly1.eval (k : ℚ)) : ℝ) = 4 * u + 1 := by
    simp only [oddBoundPoly1_eval]; push_cast; rw [hku]; push_cast; ring
  rw [h_eq]; positivity

/-- For every integer $k \ge 1$, $f_2(k) < -1$, ensuring both $f_2(k)$ and $f_2(k) + 1$ are
strictly negative. -/
theorem evenBoundPoly2_lt_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) < -1 := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hpos : 0 < -1 - (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) := by
    have h_eq : -1 - (↑(evenBoundPoly2.eval (k : ℚ)) : ℝ) = 8 * u ^ 2 + 12 * u + 5 := by
      simp only [evenBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- For every integer $k \ge 1$, $g_2(k) > 0$, ensuring both $g_2(k)$ and $g_2(k) + 1$ are
strictly positive. -/
theorem oddBoundPoly2_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have h_eq : (↑(oddBoundPoly2.eval (k : ℚ)) : ℝ) = 8 * u ^ 2 + 4 * u + 1 := by
    simp only [oddBoundPoly2_eval]; push_cast; rw [hku]; push_cast; ring
  rw [h_eq]; positivity

/-- For every integer $k \ge 11$, $f_3(k) < -1$, ensuring both $f_3(k)$ and $f_3(k) + 1$ are
strictly negative. -/
theorem evenBoundPoly3_lt_neg_one {k : ℕ} (hk : 11 ≤ k) :
    (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) < -1 := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hpos : 0 < -1 - (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) := by
    have h_eq : -1 - (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) =
        16 * u ^ 3 + 516 * u ^ 2 + 5553 * u + 19941 := by
      simp only [evenBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- For every integer $k \ge 1$, $g_3(k) > 0$, ensuring both $g_3(k)$ and $g_3(k) + 1$ are
strictly positive (in particular for all $k \ge 4$). -/
theorem oddBoundPoly3_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have h_eq : (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) =
      16 * u ^ 3 + 12 * u ^ 2 + 9 * u + 1 := by
    simp only [oddBoundPoly3_eval]; push_cast; rw [hku]; push_cast; ring
  rw [h_eq]; positivity

/-- For every integer $k \ge 5$, $f_4(k) < -1$, ensuring both $f_4(k)$ and $f_4(k) + 1$ are
strictly negative. -/
theorem evenBoundPoly4_lt_neg_one {k : ℕ} (hk : 5 ≤ k) :
    (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) < -1 := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have hpos : 0 < -1 - (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) := by
    have h_eq : -1 - (↑(evenBoundPoly4.eval (k : ℚ)) : ℝ) =
        32 * u ^ 4 + 608 * u ^ 3 + 4352 * u ^ 2 + 13908 * u + 16732 := by
      simp only [evenBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
    rw [h_eq]; positivity
  linarith

/-- For every integer $k \ge 6$, $g_4(k) > 0$, ensuring both $g_4(k)$ and $g_4(k) + 1$ are
strictly positive. -/
theorem oddBoundPoly4_pos {k : ℕ} (hk : 6 ≤ k) :
    0 < (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) := by
  rcases exists_nonneg_sub_of_le hk with ⟨u, hu, hku⟩
  have h_eq : (↑(oddBoundPoly4.eval (k : ℚ)) : ℝ) =
      32 * u ^ 4 + 672 * u ^ 3 + 5312 * u ^ 2 + 18732 * u + 24852 := by
    simp only [oddBoundPoly4_eval]; push_cast; rw [hku]; push_cast; ring
  rw [h_eq]; positivity

end Papers.arxiv_2106_10001
