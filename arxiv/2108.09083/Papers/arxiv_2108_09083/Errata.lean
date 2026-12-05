module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha S. Kulkarni, "A Theoretical Analysis
   of the Stationarity of an Unrestricted Autoregression Process", arXiv:2108.09083,
   https://arxiv.org/abs/2108.09083. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09083.Defs
public import Papers.arxiv_2108_09083.MatrixDecomp
public import Papers.arxiv_2108_09083.SpectralBounds
public import Papers.arxiv_2108_09083.Stationarity

/-!
# Counterexamples for Compiled Statement Discrepancies

This module formalizes explicit counterexamples on the genuine autoregressive carriers of
Varsha S. Kulkarni, *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression
Process* (`arXiv:2108.09083`, Section 3) demonstrating why three over-broad claims require the
sharpened formulations proved in `Stationarity.lean`:

1. `counterexample_theorem_necessity` (`paper.tex:346-352`, Theorem necessity direction):
   at `k = 3`, `δ = 1 / 2`, and `β = 1 / 2`, the process is Schur-stationary
   (`IsARStationary 3 (1 / 2) (1 / 2)`), yet `β = 1 / 2` exceeds `1 / (κ_3(1 / 2) + 1)`.
2. `counterexample_corollary1_coeff_sum` (`paper.tex:395-411`, Corollary 1):
   at `k = 2`, `δ = 1 / 2`, and `β = 3 / 4`, the process satisfies
   `0 < β < 1 / (κ_2(1 / 2) + 1) = 1` and is Schur-stationary, yet the sum of lag coefficient
   magnitudes equals `3 / 2 ≥ 1`.
3. `counterexample_corollary2_unconditional` (`paper.tex:413-422`, Corollary 2):
   at `k = 3`, `β = 9 / 10`, and `δ = 1 / 100`, the process is Schur-stationary, yet `δ` is
   strictly smaller than `(1 + (1 / √2) ((β - 1) / β)) ^ (1 / (k - 2))`.

## Main declarations

- `Papers.arxiv_2108_09083.counterexample_theorem_necessity`
- `Papers.arxiv_2108_09083.counterexample_corollary1_coeff_sum`
- `Papers.arxiv_2108_09083.counterexample_corollary2_unconditional`

## Source correspondence

- `paper.tex`, Section 3: Theorem (lines 346–352), Corollary 1
  (lines 395–411), and Corollary 2 (lines 413–422).
  See `README.md#formalization-notes` for context.
-/

namespace Papers.arxiv_2108_09083

public section

/-- Counterexample to the necessity direction of the Theorem (`paper.tex:346-352`):
for `k = 3`, `δ = 1 / 2`, and `β = 1 / 2`, all standing hypotheses hold and the AR(`3`) process
is Schur-stationary (`IsARStationary 3 (1 / 2) (1 / 2)`), yet
`¬ ((1 / 2 : ℝ) < 1 / (perturbationRadius 3 (1 / 2) + 1))`. -/
theorem counterexample_theorem_necessity :
    1 < (3 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      IsARStationary 3 (1 / 2) (1 / 2) ∧
      ¬ ((1 / 2 : ℝ) < 1 / (perturbationRadius 3 (1 / 2) + 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact arCharPoly_isSchurStable_of_lt_one (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hKsq : (frobeniusRadius 3 (1 / 2)) ^ 2 = 3 / 2 := by
      rw [frobeniusRadius_sq_eq_sum (by omega)]
      norm_num
    have hK_gt : (1 : ℝ) < frobeniusRadius 3 (1 / 2) := by
      nlinarith [frobeniusRadius_nonneg 3 (1 / 2)]
    have hB_ge : (1 : ℝ) ≤ eigenvectorCondFactor 3 :=
      one_le_eigenvectorCondFactor (by omega)
    have hκ_gt : (1 : ℝ) < perturbationRadius 3 (1 / 2) := by
      rw [perturbationRadius_def]
      nlinarith
    have hdenom_pos : 0 < perturbationRadius 3 (1 / 2) + 1 := by linarith
    intro hlt
    have hmul := (lt_div_iff₀ hdenom_pos).mp hlt
    linarith

/-- Counterexample to the unconditional statement of Corollary 1 (`paper.tex:395-411`):
for `k = 2`, `δ = 1 / 2`, and `β = 3 / 4`, we have `0 < β < 1 / (perturbationRadius 2 (1 / 2) + 1)`
and `IsARStationary 2 (3 / 4) (1 / 2)`, yet the sum of lag coefficient magnitudes equals
`3 / 2 ≥ 1`. -/
theorem counterexample_corollary1_coeff_sum :
    1 < (2 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 / (perturbationRadius 2 (1 / 2) + 1) ∧
      IsARStationary 2 (3 / 4) (1 / 2) ∧
      (1 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 2, |arCoeff (3 / 4) (1 / 2) i| := by
  have hκ0 : perturbationRadius 2 (1 / 2) = 0 := by
    rw [perturbationRadius_def, frobeniusRadius_two, zero_mul]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hκ0]
    norm_num
  · exact arCharPoly_isSchurStable_of_lt_one (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hsum : ∑ i ∈ Finset.Icc 1 2, |arCoeff (3 / 4) (1 / 2) i| = 3 / 2 := by
      have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [arCoeff_one, arCoeff_two, abs_neg]
      norm_num
    linarith

/-- Counterexample to Corollary 2 (`paper.tex:413-422`) under stationarity alone:
for `k = 3`, `β = 9 / 10`, and `δ = 1 / 100`, the AR(`3`) process is Schur-stationary, yet
`δ = 1 / 100` is strictly smaller than `(1 + (1 / √2) ((β - 1) / β)) ^ (1 / (3 - 2))`. -/
theorem counterexample_corollary2_unconditional :
    2 < (3 : ℕ) ∧ (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) < 1 ∧
      IsARStationary 3 (9 / 10) (1 / 100) ∧
      (1 / 100 : ℝ) <
        (1 + (1 / Real.sqrt 2) * (((9 / 10 : ℝ) - 1) / (9 / 10))) ^
          ((1 : ℝ) / ((3 : ℝ) - 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact arCharPoly_isSchurStable_of_lt_one (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hexp : ((1 : ℝ) / ((3 : ℝ) - 2)) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < 9 * Real.sqrt 2 := by linarith
    have hfrac : (1 : ℝ) / (9 * Real.sqrt 2) < 1 / 9 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    have hident :
        1 + (1 / Real.sqrt 2) * (((9 / 10 : ℝ) - 1) / (9 / 10)) =
          1 - 1 / (9 * Real.sqrt 2) := by
      have hsq_ne : Real.sqrt 2 ≠ 0 := by linarith
      field_simp [hsq_ne]
      ring
    rw [hident]
    linarith

end

end Papers.arxiv_2108_09083
