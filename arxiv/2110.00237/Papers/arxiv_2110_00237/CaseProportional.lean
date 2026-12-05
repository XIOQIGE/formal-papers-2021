module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

/-!
# Sums of Divisors on Proportional Arithmetic Progressions

This module formalizes the proportional case $a d = b c$ for arbitrary real exponents
$s \in \mathbb{R}$ from Prapanpong Pongsriiam, "Sums of divisors on arithmetic progressions"
(`arXiv:2110.00237v1`, `main.tex`, 2021-10-01). When $a, b, c, d \in \mathbb{N}$ satisfy
$a, c > 0$ and $a d = b c$, positive integer scalings $r_1, r_2$ with $r_1(a, b) = r_2(c, d)$
exist and yield uniform positive lower and upper bounds on
$\sigma_s(a n + b) / \sigma_s(c n + d)$ for all $n \ge 1$ and $s \in \mathbb{R}$, along with
strict comparison examples when $0 < a < c$ and $a \mid c$.

## Main declarations

* `Papers.arxiv_2110_00237.exists_pos_scaling_of_mul_eq`: existence of positive scalings
  $r_1, r_2 \in \mathbb{N}$ with $r_1 a = r_2 c$ and $r_1 b = r_2 d$ whenever $a, c > 0$ and
  $a d = b c$.
* `Papers.arxiv_2110_00237.sigmaReal_div_bounds_of_mul_eq`: explicit two-sided bounds
  $r_2^s / \sigma_s(r_1) \le \sigma_s(a n + b) / \sigma_s(c n + d) \le \sigma_s(r_2) / r_1^s$
  for all $n \ge 1$ and $s \in \mathbb{R}$.
* `Papers.arxiv_2110_00237.exists_bounds_sigmaReal_div_of_mul_eq`: existence of positive real
  constants $R, M > 0$ with $R \le \sigma_s(a n + b) / \sigma_s(c n + d) \le M$ for all $n \ge 1$.
* `Papers.arxiv_2110_00237.sigmaReal_mul_lt_of_dvd_of_lt`: strict inequality
  $\sigma_s(a n) < \sigma_s(c n)$ for all $n \ge 1$ and $s \in \mathbb{R}$ when $0 < a < c$ and
  $a \mid c$.
* `Papers.arxiv_2110_00237.sigmaReal_two_mul_lt_four_mul`: specialization
  $\sigma_s(2 n) < \sigma_s(4 n)$ for all $n \ge 1$ and $s \in \mathbb{R}$.

## Source correspondence

`main.tex` (case $a d = b c$ and $s \in \mathbb{R}$,
lines 111–134):
* Remark preceding the proportional case (line 111):
  `Papers.arxiv_2110_00237.exists_pos_scaling_of_mul_eq`.
* Theorem 2.1:
  `Papers.arxiv_2110_00237.sigmaReal_div_bounds_of_mul_eq`,
  `Papers.arxiv_2110_00237.exists_bounds_sigmaReal_div_of_mul_eq`.
* Example 2.2:
  `Papers.arxiv_2110_00237.sigmaReal_mul_lt_of_dvd_of_lt`,
  `Papers.arxiv_2110_00237.sigmaReal_two_mul_lt_four_mul`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

/-- For natural numbers `a, b, c, d : ℕ` with `0 < a`, `0 < c`, and `a * d = b * c`, there
exist positive integers `r₁, r₂ : ℕ` satisfying `r₁ * a = r₂ * c` and `r₁ * b = r₂ * d`. -/
theorem exists_pos_scaling_of_mul_eq {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (had : a * d = b * c) :
    ∃ r₁ r₂ : ℕ, 0 < r₁ ∧ 0 < r₂ ∧ r₁ * a = r₂ * c ∧ r₁ * b = r₂ * d :=
  ⟨c, a, hc, ha, mul_comm c a, by rw [mul_comm c b, had]⟩

/-- For any `s : ℝ`, natural numbers `a, b, c, d, r₁, r₂ : ℕ` with `0 < a`, `0 < c`,
`a * d = b * c`, `0 < r₁`, `0 < r₂`, `r₁ * a = r₂ * c`, and `r₁ * b = r₂ * d`, and every
`n : ℕ` with `1 ≤ n`, we have
`(r₂ : ℝ) ^ s / sigmaReal s r₁ ≤ sigmaReal s (a * n + b) / sigmaReal s (c * n + d)` and
`sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤ sigmaReal s r₂ / (r₁ : ℝ) ^ s`. -/
theorem sigmaReal_div_bounds_of_mul_eq (s : ℝ) {a b c d r₁ r₂ : ℕ} (ha : 0 < a) (hc : 0 < c)
    (had : a * d = b * c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : r₁ * a = r₂ * c ∧ r₁ * b = r₂ * d) {n : ℕ} (hn : 1 ≤ n) :
    (r₂ : ℝ) ^ s / sigmaReal s r₁ ≤ sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ∧
      sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤ sigmaReal s r₂ / (r₁ : ℝ) ^ s := by
  have hu_ne : a * n + b ≠ 0 := by nlinarith
  have hv_ne : c * n + d ≠ 0 := by nlinarith
  have hprod : r₁ * (a * n + b) = r₂ * (c * n + d) := by
    refine Nat.eq_of_mul_eq_mul_right hc ?_
    calc r₁ * (a * n + b) * c
        = (r₁ * a) * (c * n) + r₁ * (b * c) := by ring
      _ = (r₂ * c) * (c * n) + r₁ * (a * d) := by rw [heq.1, had]
      _ = r₂ * c * (c * n) + (r₁ * a) * d := by ring
      _ = r₂ * c * (c * n) + r₂ * c * d := by rw [heq.1]
      _ = r₂ * (c * n + d) * c := by ring
  have hsub₁ : sigmaReal s (r₁ * (a * n + b)) ≤ sigmaReal s r₁ * sigmaReal s (a * n + b) :=
    sigmaReal_mul_le_mul s r₁ (a * n + b)
  have hpow₁ : (r₁ : ℝ) ^ s * sigmaReal s (a * n + b) ≤ sigmaReal s (r₁ * (a * n + b)) :=
    rpow_mul_sigmaReal_le_sigmaReal_mul s hr₁.ne' hu_ne
  have hsub₂ : sigmaReal s (r₂ * (c * n + d)) ≤ sigmaReal s r₂ * sigmaReal s (c * n + d) :=
    sigmaReal_mul_le_mul s r₂ (c * n + d)
  have hpow₂ : (r₂ : ℝ) ^ s * sigmaReal s (c * n + d) ≤ sigmaReal s (r₂ * (c * n + d)) :=
    rpow_mul_sigmaReal_le_sigmaReal_mul s hr₂.ne' hv_ne
  have hmid : sigmaReal s (r₁ * (a * n + b)) = sigmaReal s (r₂ * (c * n + d)) := by
    rw [hprod]
  have hlow_mul : (r₂ : ℝ) ^ s * sigmaReal s (c * n + d) ≤
      sigmaReal s (a * n + b) * sigmaReal s r₁ := by
    linarith [hpow₂, hmid, hsub₁]
  have hhigh_mul : sigmaReal s (a * n + b) * (r₁ : ℝ) ^ s ≤
      sigmaReal s r₂ * sigmaReal s (c * n + d) := by
    linarith [hpow₁, hmid, hsub₂]
  have hσr₁ : 0 < sigmaReal s r₁ := sigmaReal_pos s hr₁.ne'
  have hσv : 0 < sigmaReal s (c * n + d) := sigmaReal_pos s hv_ne
  have hr₁_pow : (0 : ℝ) < (r₁ : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₁) s
  exact ⟨(div_le_div_iff₀ hσr₁ hσv).mpr hlow_mul,
    (div_le_div_iff₀ hσv hr₁_pow).mpr hhigh_mul⟩

/-- For any `s : ℝ` and natural numbers `a, b, c, d : ℕ` with `0 < a`, `0 < c`, and
`a * d = b * c`, there exist positive real numbers `R` and `M` such that
`R ≤ sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤ M` for all `n : ℕ` with `1 ≤ n`. -/
theorem exists_bounds_sigmaReal_div_of_mul_eq (s : ℝ) {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (had : a * d = b * c) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
      R ≤ sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ∧
        sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤ M := by
  obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := exists_pos_scaling_of_mul_eq ha hc had
  refine ⟨(r₂ : ℝ) ^ s / sigmaReal s r₁, sigmaReal s r₂ / (r₁ : ℝ) ^ s, ?_, ?_, ?_⟩
  · exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₂) s) (sigmaReal_pos s hr₁.ne')
  · exact div_pos (sigmaReal_pos s hr₂.ne') (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₁) s)
  · intro n hn
    exact sigmaReal_div_bounds_of_mul_eq s ha hc had hr₁ hr₂ heq hn

/-- For any `s : ℝ` and natural numbers `a, c : ℕ` with `0 < a`, `a < c`, and `a ∣ c`,
`sigmaReal s (a * n) < sigmaReal s (c * n)` holds for all `n : ℕ` with `1 ≤ n`. -/
theorem sigmaReal_mul_lt_of_dvd_of_lt (s : ℝ) {a c : ℕ} (ha : 0 < a) (hac : a < c)
    (hdvd : a ∣ c) {n : ℕ} (hn : 1 ≤ n) :
    sigmaReal s (a * n) < sigmaReal s (c * n) := by
  have han_pos : 0 < a * n := Nat.mul_pos ha hn
  have hcn_pos : 0 < c * n := Nat.mul_pos (ha.trans hac) hn
  have hlt_mul : a * n < c * n := Nat.mul_lt_mul_of_pos_right hac hn
  have hsub : (a * n).divisors ⊆ (c * n).divisors :=
    Nat.divisors_subset_of_dvd hcn_pos.ne' (mul_dvd_mul_right hdvd n)
  have hmem : c * n ∈ (c * n).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hcn_pos.ne'⟩
  have hnotMem : c * n ∉ (a * n).divisors := by
    intro hmem_an
    have hdvd_an : c * n ∣ a * n := Nat.dvd_of_mem_divisors hmem_an
    exact absurd (Nat.le_of_dvd han_pos hdvd_an) hlt_mul.not_ge
  rw [sigmaReal_def, sigmaReal_def]
  exact Finset.sum_lt_sum_of_subset hsub hmem hnotMem
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hcn_pos) s)
    (fun d _ _ ↦ by positivity)

/-- For every `s : ℝ` and `n : ℕ` with `1 ≤ n`, `sigmaReal s (2 * n) < sigmaReal s (4 * n)`. -/
theorem sigmaReal_two_mul_lt_four_mul (s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sigmaReal s (2 * n) < sigmaReal s (4 * n) :=
  sigmaReal_mul_lt_of_dvd_of_lt s (by decide) (by decide) (by decide) hn

end Papers.arxiv_2110_00237
