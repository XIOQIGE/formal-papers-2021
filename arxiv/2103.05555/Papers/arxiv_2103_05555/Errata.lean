module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Papers.arxiv_2103_05555.OscillatoryIntegrals

/-!
# Counterexamples for Unrepaired Asymptotic Statements (`arXiv:2103.05555v1`)

This module records explicit counterexamples showing that the unrepaired quadratic Fresnel
asymptotic statement in `arXiv:2103.05555v1` does not hold as printed, and points to the
repaired statement proved in `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`.

## Main declarations

- `Papers.arxiv_2103_05555.not_lemma4_unrepaired_at_one_ten`: disproof of the unrepaired
  asymptotic
  statement at $(A, X) = (1, 10)$.
- `Papers.arxiv_2103_05555.not_lemma4_unrepaired`: disproof of the universally quantified
  unrepaired
  statement for all $A, X > 0$.

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`, Lemma 4, `main.tex:224-229`):
  - Counterexamples to the unrepaired printed statement:
    `Papers.arxiv_2103_05555.not_lemma4_unrepaired_at_one_ten`,
    `Papers.arxiv_2103_05555.not_lemma4_unrepaired`.
  - Repaired statement: `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`.

## Formalization Notes

- In Lemma 4 (`main.tex:224-229`, `arXiv:2103.05555v1`), the main term of
  $\int_{-X}^X e(A\gamma^2)\,d\gamma$ is stated as $1/(2\sqrt{A})$ instead of
  $(1+i)/(2\sqrt{A})$: doubling the integral over $[0, Y]$ adds two copies of $e(1/8)$ rather
  than $e(1/8) + e(-1/8)$. At $(A, X) = (1, 10)$, comparing the printed formula against
  `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq` yields $|i/2| = 1/2 \le 7/60$, a
  contradiction.
-/

public section

namespace Papers.arxiv_2103_05555

/-- Disproof of the unrepaired quadratic Fresnel asymptotic formula with main term
$1/(2\sqrt{A})$ and error bound $7/(12 A X)$ at $(A, X) = (1, 10)$. -/
theorem not_lemma4_unrepaired_at_one_ten :
    ¬ ∃ lam : ℂ, ‖lam‖ ≤ 7 / 12 ∧
      ∫ γ in (-10 : ℝ)..10, CircleMethod.stdExp (1 * γ ^ 2) =
        1 / (2 * (Real.sqrt 1 : ℂ)) + lam / ((1 : ℂ) * (10 : ℂ)) := by
  rintro ⟨lam, hlam, heq⟩
  obtain ⟨lam₁, hlam₁, heq₁⟩ :=
    integral_stdExp_mul_sq_eq (A := 1) (X := 10) zero_lt_one (by norm_num)
  have hcmpeq :
      (1 + Complex.I) / (2 * (Real.sqrt 1 : ℂ)) + lam₁ / ((1 : ℂ) * (10 : ℂ)) =
        1 / (2 * (Real.sqrt 1 : ℂ)) + lam / ((1 : ℂ) * (10 : ℂ)) :=
    heq₁.symm.trans heq
  rw [Real.sqrt_one, Complex.ofReal_one] at hcmpeq
  have hdiff : Complex.I / 2 = (lam - lam₁) / 10 := by
    linear_combination hcmpeq
  have hnorm_lhs : ‖Complex.I / 2‖ = 1 / 2 := by
    norm_num [norm_div, Complex.norm_I]
  have hnorm_rhs : ‖(lam - lam₁) / 10‖ ≤ 7 / 60 := by
    rw [norm_div, show ‖(10 : ℂ)‖ = 10 by norm_num]
    have hsub : ‖lam - lam₁‖ ≤ ‖lam‖ + ‖lam₁‖ := norm_sub_le lam lam₁
    linarith
  rw [hdiff] at hnorm_lhs
  linarith

/-- Disproof of the universally quantified unrepaired quadratic Fresnel asymptotic formula with
main term $1/(2\sqrt{A})$ and error bound $7/(12 A X)$ for all $A, X > 0$. -/
theorem not_lemma4_unrepaired :
    ¬ (∀ {A X : ℝ}, 0 < A → 0 < X →
      ∃ lam : ℂ, ‖lam‖ ≤ 7 / 12 ∧
        ∫ γ in (-X)..X, CircleMethod.stdExp (A * γ ^ 2) =
          1 / (2 * (Real.sqrt A : ℂ)) + lam / ((A : ℂ) * (X : ℂ))) :=
  fun h ↦ not_lemma4_unrepaired_at_one_ten (h (A := 1) (X := 10) zero_lt_one (by norm_num))

end Papers.arxiv_2103_05555
