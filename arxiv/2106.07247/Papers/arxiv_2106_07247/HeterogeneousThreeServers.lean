module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import «Papers».arxiv_2106_07247.HeterogeneousTwoServers
import Mathlib.Tactic

/-!
# Heterogeneous Single-Source Networks with Three Servers

This module formalizes Example 3 (Equations (51)-(62)) from Section IV-D of Alireza Javani,
Marwen Zorgui, and Zhiying Wang, *Age of Information for Multiple-Source Multiple-Server Networks*
(`arXiv:2106.07247v1`), establishing the 6 permutation stationary probabilities, the 24-equation
SHS linear system directly on `Fin 6 → Fin 4 → ℝ`, the decoupled `2 \times 2` third-rank
subsystems, the `6 \times 6` reduced matrix `T_0`, its forward-elimination matrices
`T_1'', T_1, R_1, T_2'', T_2, R_2` and grouped-sum variables, uniqueness and strict positivity of
the 24-component solution, the average AoI identity, and a concrete unit-rate counterexample to the
literal diagonal entries printed in Equation (58), under standard Lean axioms.
The explicit bijections and submatrix/trajectory bridges to the general `n`-server framework are in
`Papers.arxiv_2106_07247.HeterogeneousThreeServerBridges`.

## Main declarations

* `Papers.arxiv_2106_07247.heteroThreeServerPi1`..`heteroThreeServerPi6`,
  `heteroThreeServerPi_pos`, `heteroThreeServerPi_sum_eq_one`, and `heteroThreeServerPi_balance`.
* `Papers.arxiv_2106_07247.IsHeteroThreeServerSHSSolution`,
  `heteroThreeServerMatrixRank3_13`, `heteroThreeServerMatrixT0`, `heteroThreeServerMatrixT1pp`,
  `heteroThreeServerMatrixT1`, `heteroThreeServerMatrixR1`, `heteroThreeServerMatrixT2pp`,
  `heteroThreeServerScalarT2`, `heteroThreeServerMatrixR2`, `heteroThreeServerV1New`,
  `heteroThreeServerV1Old`, `heteroThreeServerV2New`, `heteroThreeServerV2Old`,
  `heteroThreeServerT0_elim_iff`, `heteroThreeServerT1_elim_iff`,
  `heteroThreeServerMatrixT2ppLiteral`, `heteroThreeServerMatrixR2Literal`,
  `heteroThreeServerMatrixT2ppLiteral_ne`, and `heteroThreeServerLiteralE3_counterexample`.
* `Papers.arxiv_2106_07247.heteroThreeServerExplicitState`,
  `heteroThreeServerExplicitState_rank2`, `heteroThreeServerExplicitState_pos`,
  `isHeteroThreeServerSHSSolution_explicit`, `isHeteroThreeServerSHSSolution_unique`, and
  `heteroThreeServer_average_aoi_eq`.

## Source correspondence

* Section IV-D, Example 3, Equations (51)-(62) (`\label{e_2_again}`, lines 1709-1960 of `main.tex`).

## Formalization Notes

* Section IV-D, Example 3, Equation (58) (`\label{e_3}`, lines 1934-1944 of `arXiv:2106.07247v1`):
  in the second forward-elimination step on `T_1`, subtracting column `1` (`(1,2,3)`) from columns
  `2` (`(2,1,3)`) and `3` (`(3,1,2)`) yields diagonal entries
  `(\lambda_1 + \lambda_3 + \sum_{i=1}^3 \mu_i) - (-\lambda_2) = \sum_{i=1}^3 \lambda_i +
  \sum_{i=1}^3 \mu_i` in positions `(2,2)` and `(3,3)` of `T_2''` (and hence in the `2 \times 2`
  diagonal matrix `R_2`), whereas Equation (58) and line 1944 print `\sum_{i=1}^3 \mu_i` in those
  two positions (omitting `\sum_{i=1}^3 \lambda_i`). `heteroThreeServerMatrixT2ppLiteral_ne` shows
  that the literal printed matrices differ whenever `\lambda_1 + \lambda_2 + \lambda_3 \ne 0`, and
  `heteroThreeServerLiteralE3_counterexample` proves at unit positive rates
  `\lambda_1 = \lambda_2 = \lambda_3 = \mu_1 = \mu_2 = \mu_3 = 1` that backward substitution with
  the literal `\label{e_3}` matrix yields negative grouped and ungrouped components
  (`v^{(1)}_{(1,2,3)} = -26 / 81 < 0` and `v_{(1,2,3), 0} = -221 / 405 < 0`) and fails `T_1`,
  `T_0`, and `IsHeteroThreeServerSHSSolution`. `heteroThreeServerMatrixT2pp` and
  `heteroThreeServerMatrixR2` formalize the repaired matrices matching `heteroMatrixTjDoublePrime`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_07247

private theorem vec4_eval {α : Type*} (a₀ a₁ a₂ a₃ : α) :
    (![a₀, a₁, a₂, a₃] : Fin 4 → α) 0 = a₀ ∧ (![a₀, a₁, a₂, a₃] : Fin 4 → α) 1 = a₁ ∧
    (![a₀, a₁, a₂, a₃] : Fin 4 → α) 2 = a₂ ∧ (![a₀, a₁, a₂, a₃] : Fin 4 → α) 3 = a₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem vec6_eval {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 0 = a₀ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 1 = a₁ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 2 = a₂ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 3 = a₃ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 4 = a₄ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 5 = a₅ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Stationary Probabilities and 24-Variable SHS Linear System (`n = 3`) -/

/-- Stationary probability `\pi_1` of permutation state `1 = (1, 2, 3)`. -/
noncomputable def heteroThreeServerPi1 (a b c : ℝ) : ℝ := (a / (a + b + c)) * (b / (b + c))
theorem heteroThreeServerPi1_def (a b c : ℝ) :
    heteroThreeServerPi1 a b c = (a / (a + b + c)) * (b / (b + c)) := by rfl

/-- Stationary probability `\pi_2` of permutation state `2 = (1, 3, 2)`. -/
noncomputable def heteroThreeServerPi2 (a b c : ℝ) : ℝ := (a / (a + b + c)) * (c / (b + c))
theorem heteroThreeServerPi2_def (a b c : ℝ) :
    heteroThreeServerPi2 a b c = (a / (a + b + c)) * (c / (b + c)) := by rfl

/-- Stationary probability `\pi_3` of permutation state `3 = (2, 1, 3)`. -/
noncomputable def heteroThreeServerPi3 (a b c : ℝ) : ℝ := (b / (a + b + c)) * (a / (a + c))
theorem heteroThreeServerPi3_def (a b c : ℝ) :
    heteroThreeServerPi3 a b c = (b / (a + b + c)) * (a / (a + c)) := by rfl

/-- Stationary probability `\pi_4` of permutation state `4 = (2, 3, 1)`. -/
noncomputable def heteroThreeServerPi4 (a b c : ℝ) : ℝ := (b / (a + b + c)) * (c / (a + c))
theorem heteroThreeServerPi4_def (a b c : ℝ) :
    heteroThreeServerPi4 a b c = (b / (a + b + c)) * (c / (a + c)) := by rfl

/-- Stationary probability `\pi_5` of permutation state `5 = (3, 1, 2)`. -/
noncomputable def heteroThreeServerPi5 (a b c : ℝ) : ℝ := (c / (a + b + c)) * (a / (a + b))
theorem heteroThreeServerPi5_def (a b c : ℝ) :
    heteroThreeServerPi5 a b c = (c / (a + b + c)) * (a / (a + b)) := by rfl

/-- Stationary probability `\pi_6` of permutation state `6 = (3, 2, 1)`. -/
noncomputable def heteroThreeServerPi6 (a b c : ℝ) : ℝ := (c / (a + b + c)) * (b / (a + b))
theorem heteroThreeServerPi6_def (a b c : ℝ) :
    heteroThreeServerPi6 a b c = (c / (a + b + c)) * (b / (a + b)) := by rfl

/-- Strict positivity of all 6 stationary probabilities for `n = 3` heterogeneous servers. -/
theorem heteroThreeServerPi_pos {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) :
    0 < heteroThreeServerPi1 lam₁ lam₂ lam₃ ∧ 0 < heteroThreeServerPi2 lam₁ lam₂ lam₃ ∧
    0 < heteroThreeServerPi3 lam₁ lam₂ lam₃ ∧ 0 < heteroThreeServerPi4 lam₁ lam₂ lam₃ ∧
    0 < heteroThreeServerPi5 lam₁ lam₂ lam₃ ∧ 0 < heteroThreeServerPi6 lam₁ lam₂ lam₃ := by
  rw [heteroThreeServerPi1_def, heteroThreeServerPi2_def, heteroThreeServerPi3_def,
    heteroThreeServerPi4_def, heteroThreeServerPi5_def, heteroThreeServerPi6_def]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- The 6 permutation stationary probabilities sum to `1`: `\sum_{k=1}^6 \pi_k = 1`. -/
theorem heteroThreeServerPi_sum_eq_one {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) :
    heteroThreeServerPi1 lam₁ lam₂ lam₃ + heteroThreeServerPi2 lam₁ lam₂ lam₃ +
      heteroThreeServerPi3 lam₁ lam₂ lam₃ + heteroThreeServerPi4 lam₁ lam₂ lam₃ +
      heteroThreeServerPi5 lam₁ lam₂ lam₃ + heteroThreeServerPi6 lam₁ lam₂ lam₃ = 1 := by
  rw [heteroThreeServerPi1_def, heteroThreeServerPi2_def, heteroThreeServerPi3_def,
    heteroThreeServerPi4_def, heteroThreeServerPi5_def, heteroThreeServerPi6_def]
  have h : lam₁ + lam₂ ≠ 0 ∧ lam₁ + lam₃ ≠ 0 ∧ lam₂ + lam₃ ≠ 0 ∧ lam₁ + lam₂ + lam₃ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases h with ⟨_, _, _, _⟩; field_simp; ring

/-- Global balance equations for `\pi_1, \dots, \pi_6` on the `n = 3` permutation Markov chain. -/
theorem heteroThreeServerPi_balance {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) :
    let π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃; let π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃
    let π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃; let π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃
    let π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃; let π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
    π₁ * (lam₂ + lam₃) = lam₁ * (π₃ + π₄) ∧ π₂ * (lam₂ + lam₃) = lam₁ * (π₅ + π₆) ∧
    π₃ * (lam₁ + lam₃) = lam₂ * (π₁ + π₂) ∧ π₄ * (lam₁ + lam₃) = lam₂ * (π₅ + π₆) ∧
    π₅ * (lam₁ + lam₂) = lam₃ * (π₁ + π₂) ∧ π₆ * (lam₁ + lam₂) = lam₃ * (π₃ + π₄) := by
  dsimp only; rw [heteroThreeServerPi1_def, heteroThreeServerPi2_def, heteroThreeServerPi3_def,
    heteroThreeServerPi4_def, heteroThreeServerPi5_def, heteroThreeServerPi6_def]
  have h : lam₁ + lam₂ ≠ 0 ∧ lam₁ + lam₃ ≠ 0 ∧ lam₂ + lam₃ ≠ 0 ∧ lam₁ + lam₂ + lam₃ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases h with ⟨_, _, _, _⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The 24-equation SHS linear system `T \mathbf{v} = \boldsymbol{\pi}` for `n = 3` heterogeneous
servers on `s : Fin 6 → Fin 4 → ℝ`, where row index `k : Fin 6` ranges over permutations
`(1,2,3), (1,3,2), (2,1,3), (2,3,1), (3,1,2), (3,2,1)` and column index `i : Fin 4` ranges over
`(0, q_1, q_2, q_3)`. -/
def IsHeteroThreeServerSHSSolution
    (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) (s : Fin 6 → Fin 4 → ℝ) : Prop :=
  let π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃; let π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃
  let π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃; let π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃
  let π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃; let π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
  let Λ := lam₁ + lam₂ + lam₃; let M := μ₁ + μ₂ + μ₃
  (lam₂ + lam₃ + M) * s 0 0 - μ₁ * s 0 1 - μ₂ * s 0 2 - μ₃ * s 0 3 - lam₁ * s 2 0 -
      lam₁ * s 3 0 = π₁ ∧ Λ * s 0 1 = π₁ ∧
  -μ₁ * s 0 1 + (lam₂ + lam₃ + μ₁) * s 0 2 - lam₁ * s 2 1 - lam₁ * s 3 1 = π₁ ∧
  -μ₁ * s 0 1 - μ₂ * s 0 2 + (lam₂ + lam₃ + μ₁ + μ₂) * s 0 3 - lam₁ * s 2 3 - lam₁ * s 3 2 = π₁ ∧
  (lam₂ + lam₃ + M) * s 1 0 - μ₁ * s 1 1 - μ₃ * s 1 2 - μ₂ * s 1 3 - lam₁ * s 4 0 -
      lam₁ * s 5 0 = π₂ ∧ Λ * s 1 1 = π₂ ∧
  -μ₁ * s 1 1 + (lam₂ + lam₃ + μ₁) * s 1 2 - lam₁ * s 4 1 - lam₁ * s 5 1 = π₂ ∧
  -μ₁ * s 1 1 - μ₃ * s 1 2 + (lam₂ + lam₃ + μ₁ + μ₃) * s 1 3 - lam₁ * s 4 3 - lam₁ * s 5 2 = π₂ ∧
  (lam₁ + lam₃ + M) * s 2 0 - μ₂ * s 2 1 - μ₁ * s 2 2 - μ₃ * s 2 3 - lam₂ * s 0 0 -
      lam₂ * s 1 0 = π₃ ∧ Λ * s 2 1 = π₃ ∧
  -μ₂ * s 2 1 + (lam₁ + lam₃ + μ₂) * s 2 2 - lam₂ * s 0 1 - lam₂ * s 1 1 = π₃ ∧
  -μ₂ * s 2 1 - μ₁ * s 2 2 + (lam₁ + lam₃ + μ₁ + μ₂) * s 2 3 - lam₂ * s 0 3 - lam₂ * s 1 2 = π₃ ∧
  (lam₁ + lam₃ + M) * s 3 0 - μ₂ * s 3 1 - μ₃ * s 3 2 - μ₁ * s 3 3 - lam₂ * s 4 0 -
      lam₂ * s 5 0 = π₄ ∧ Λ * s 3 1 = π₄ ∧
  -μ₂ * s 3 1 + (lam₁ + lam₃ + μ₂) * s 3 2 - lam₂ * s 4 1 - lam₂ * s 5 1 = π₄ ∧
  -μ₂ * s 3 1 - μ₃ * s 3 2 + (lam₁ + lam₃ + μ₂ + μ₃) * s 3 3 - lam₂ * s 4 2 - lam₂ * s 5 3 = π₄ ∧
  (lam₁ + lam₂ + M) * s 4 0 - μ₃ * s 4 1 - μ₁ * s 4 2 - μ₂ * s 4 3 - lam₃ * s 0 0 -
      lam₃ * s 1 0 = π₅ ∧ Λ * s 4 1 = π₅ ∧
  -μ₃ * s 4 1 + (lam₁ + lam₂ + μ₃) * s 4 2 - lam₃ * s 0 1 - lam₃ * s 1 1 = π₅ ∧
  -μ₃ * s 4 1 - μ₁ * s 4 2 + (lam₁ + lam₂ + μ₁ + μ₃) * s 4 3 - lam₃ * s 0 2 - lam₃ * s 1 3 = π₅ ∧
  (lam₁ + lam₂ + M) * s 5 0 - μ₃ * s 5 1 - μ₂ * s 5 2 - μ₁ * s 5 3 - lam₃ * s 2 0 -
      lam₃ * s 3 0 = π₆ ∧ Λ * s 5 1 = π₆ ∧
  -μ₃ * s 5 1 + (lam₁ + lam₂ + μ₃) * s 5 2 - lam₃ * s 2 1 - lam₃ * s 3 1 = π₆ ∧
  -μ₃ * s 5 1 - μ₂ * s 5 2 + (lam₁ + lam₂ + μ₂ + μ₃) * s 5 3 - lam₃ * s 2 2 - lam₃ * s 3 3 = π₆

theorem isHeteroThreeServerSHSSolution_def
    (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) (s : Fin 6 → Fin 4 → ℝ) :
    IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ s ↔
      let π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃; let π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃
      let π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃; let π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃
      let π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃; let π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
      let Λ := lam₁ + lam₂ + lam₃; let M := μ₁ + μ₂ + μ₃
      (lam₂ + lam₃ + M) * s 0 0 - μ₁ * s 0 1 - μ₂ * s 0 2 - μ₃ * s 0 3 - lam₁ * s 2 0 -
          lam₁ * s 3 0 = π₁ ∧ Λ * s 0 1 = π₁ ∧
      -μ₁ * s 0 1 + (lam₂ + lam₃ + μ₁) * s 0 2 - lam₁ * s 2 1 - lam₁ * s 3 1 = π₁ ∧
      -μ₁ * s 0 1 - μ₂ * s 0 2 + (lam₂ + lam₃ + μ₁ + μ₂) * s 0 3 - lam₁ * s 2 3 -
          lam₁ * s 3 2 = π₁ ∧
      (lam₂ + lam₃ + M) * s 1 0 - μ₁ * s 1 1 - μ₃ * s 1 2 - μ₂ * s 1 3 - lam₁ * s 4 0 -
          lam₁ * s 5 0 = π₂ ∧ Λ * s 1 1 = π₂ ∧
      -μ₁ * s 1 1 + (lam₂ + lam₃ + μ₁) * s 1 2 - lam₁ * s 4 1 - lam₁ * s 5 1 = π₂ ∧
      -μ₁ * s 1 1 - μ₃ * s 1 2 + (lam₂ + lam₃ + μ₁ + μ₃) * s 1 3 - lam₁ * s 4 3 -
          lam₁ * s 5 2 = π₂ ∧
      (lam₁ + lam₃ + M) * s 2 0 - μ₂ * s 2 1 - μ₁ * s 2 2 - μ₃ * s 2 3 - lam₂ * s 0 0 -
          lam₂ * s 1 0 = π₃ ∧ Λ * s 2 1 = π₃ ∧
      -μ₂ * s 2 1 + (lam₁ + lam₃ + μ₂) * s 2 2 - lam₂ * s 0 1 - lam₂ * s 1 1 = π₃ ∧
      -μ₂ * s 2 1 - μ₁ * s 2 2 + (lam₁ + lam₃ + μ₁ + μ₂) * s 2 3 - lam₂ * s 0 3 -
          lam₂ * s 1 2 = π₃ ∧
      (lam₁ + lam₃ + M) * s 3 0 - μ₂ * s 3 1 - μ₃ * s 3 2 - μ₁ * s 3 3 - lam₂ * s 4 0 -
          lam₂ * s 5 0 = π₄ ∧ Λ * s 3 1 = π₄ ∧
      -μ₂ * s 3 1 + (lam₁ + lam₃ + μ₂) * s 3 2 - lam₂ * s 4 1 - lam₂ * s 5 1 = π₄ ∧
      -μ₂ * s 3 1 - μ₃ * s 3 2 + (lam₁ + lam₃ + μ₂ + μ₃) * s 3 3 - lam₂ * s 4 2 -
          lam₂ * s 5 3 = π₄ ∧
      (lam₁ + lam₂ + M) * s 4 0 - μ₃ * s 4 1 - μ₁ * s 4 2 - μ₂ * s 4 3 - lam₃ * s 0 0 -
          lam₃ * s 1 0 = π₅ ∧ Λ * s 4 1 = π₅ ∧
      -μ₃ * s 4 1 + (lam₁ + lam₂ + μ₃) * s 4 2 - lam₃ * s 0 1 - lam₃ * s 1 1 = π₅ ∧
      -μ₃ * s 4 1 - μ₁ * s 4 2 + (lam₁ + lam₂ + μ₁ + μ₃) * s 4 3 - lam₃ * s 0 2 -
          lam₃ * s 1 3 = π₅ ∧
      (lam₁ + lam₂ + M) * s 5 0 - μ₃ * s 5 1 - μ₂ * s 5 2 - μ₁ * s 5 3 - lam₃ * s 2 0 -
          lam₃ * s 3 0 = π₆ ∧ Λ * s 5 1 = π₆ ∧
      -μ₃ * s 5 1 + (lam₁ + lam₂ + μ₃) * s 5 2 - lam₃ * s 2 1 - lam₃ * s 3 1 = π₆ ∧
      -μ₃ * s 5 1 - μ₂ * s 5 2 + (lam₁ + lam₂ + μ₂ + μ₃) * s 5 3 - lam₃ * s 2 2 -
          lam₃ * s 3 3 = π₆ := Iff.rfl

/-! ### Elimination Matrices (`T_0`, `T_1''`, `T_1`, `R_1`, `T_2''`, `T_2`, `R_2`) & Grouped Sums -/

/-- Decoupled `2 \times 2` coefficient matrix for `(v_{(1,2,3),3}, v_{(2,1,3),3})` fixing `q_3 = 3`.
-/
def heteroThreeServerMatrixRank3_13 (lam₁ lam₂ lam₃ μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lam₂ + lam₃ + μ₁ + μ₂, -lam₁], ![-lam₂, lam₁ + lam₃ + μ₁ + μ₂]]
theorem heteroThreeServerMatrixRank3_13_def (lam₁ lam₂ lam₃ μ₁ μ₂ : ℝ) :
    heteroThreeServerMatrixRank3_13 lam₁ lam₂ lam₃ μ₁ μ₂ =
      Matrix.of ![![lam₂ + lam₃ + μ₁ + μ₂, -lam₁], ![-lam₂, lam₁ + lam₃ + μ₁ + μ₂]] := by rfl

/-- `heteroThreeServerMatrixRank3_13` equals `heteroTwoServerMatrixT0` under
`\mu_2 \mapsto \lambda_3 + \mu_2`. -/
theorem heteroThreeServerMatrixRank3_13_eq_twoServerT0 (lam₁ lam₂ lam₃ μ₁ μ₂ : ℝ) :
    heteroThreeServerMatrixRank3_13 lam₁ lam₂ lam₃ μ₁ μ₂ =
      heteroTwoServerMatrixT0 lam₁ lam₂ μ₁ (lam₃ + μ₂) := by
  rw [heteroThreeServerMatrixRank3_13_def, heteroTwoServerMatrixT0_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The `6 \times 6` reduced matrix `T_0` for `v_{q,0}` in `n = 3` heterogeneous servers. -/
def heteroThreeServerMatrixT0 (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let M := μ₁ + μ₂ + μ₃
  Matrix.of ![![lam₂ + lam₃ + M, 0, -lam₁, -lam₁, 0, 0],
    ![0, lam₂ + lam₃ + M, 0, 0, -lam₁, -lam₁], ![-lam₂, -lam₂, lam₁ + lam₃ + M, 0, 0, 0],
    ![0, 0, 0, lam₁ + lam₃ + M, -lam₂, -lam₂], ![-lam₃, -lam₃, 0, 0, lam₁ + lam₂ + M, 0],
    ![0, 0, -lam₃, -lam₃, 0, lam₁ + lam₂ + M]]
theorem heteroThreeServerMatrixT0_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT0 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ = let M := μ₁ + μ₂ + μ₃
      Matrix.of ![![lam₂ + lam₃ + M, 0, -lam₁, -lam₁, 0, 0],
        ![0, lam₂ + lam₃ + M, 0, 0, -lam₁, -lam₁], ![-lam₂, -lam₂, lam₁ + lam₃ + M, 0, 0, 0],
        ![0, 0, 0, lam₁ + lam₃ + M, -lam₂, -lam₂], ![-lam₃, -lam₃, 0, 0, lam₁ + lam₂ + M, 0],
        ![0, 0, -lam₃, -lam₃, 0, lam₁ + lam₂ + M]] := by rfl

/-- The `6 \times 6` matrix `T_1''` after the first forward elimination step on `T_0`. -/
def heteroThreeServerMatrixT1pp (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let M := μ₁ + μ₂ + μ₃
  Matrix.of ![![lam₂ + lam₃ + M, 0, -lam₁, 0, -lam₁, 0],
    ![0, lam₂ + lam₃ + M, 0, 0, -lam₁, 0], ![-lam₂, 0, lam₁ + lam₃ + M, 0, -lam₂, 0],
    ![0, 0, 0, lam₁ + lam₃ + M, -lam₂, 0], ![-lam₃, 0, -lam₃, 0, lam₁ + lam₂ + M, 0],
    ![0, 0, -lam₃, 0, 0, lam₁ + lam₂ + M]]
theorem heteroThreeServerMatrixT1pp_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT1pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ = let M := μ₁ + μ₂ + μ₃
      Matrix.of ![![lam₂ + lam₃ + M, 0, -lam₁, 0, -lam₁, 0],
        ![0, lam₂ + lam₃ + M, 0, 0, -lam₁, 0], ![-lam₂, 0, lam₁ + lam₃ + M, 0, -lam₂, 0],
        ![0, 0, 0, lam₁ + lam₃ + M, -lam₂, 0], ![-lam₃, 0, -lam₃, 0, lam₁ + lam₂ + M, 0],
        ![0, 0, -lam₃, 0, 0, lam₁ + lam₂ + M]] := by rfl

/-- Row-and-column elimination identity transforming `heteroThreeServerMatrixT0` into
`heteroThreeServerMatrixT1pp`. -/
theorem heteroThreeServerMatrixT0_row_col_elim (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    Matrix.of ![![(1 : ℝ), 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0],
        ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1]] *
      heteroThreeServerMatrixT0 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ *
      Matrix.of ![![(1 : ℝ), -1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0],
        ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, -1], ![0, 0, 0, 0, 0, 1]] =
      heteroThreeServerMatrixT1pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heteroThreeServerMatrixT0, heteroThreeServerMatrixT1pp, Matrix.mul_apply,
      Fin.sum_univ_six] <;> ring

/-- The `3 \times 3` submatrix `T_1` acting on the odd (`2`-increasing) permutation sums. -/
def heteroThreeServerMatrixT1 (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := μ₁ + μ₂ + μ₃
  Matrix.of ![![lam₂ + lam₃ + M, -lam₁, -lam₁],
    ![-lam₂, lam₁ + lam₃ + M, -lam₂], ![-lam₃, -lam₃, lam₁ + lam₂ + M]]
theorem heteroThreeServerMatrixT1_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ = let M := μ₁ + μ₂ + μ₃
      Matrix.of ![![lam₂ + lam₃ + M, -lam₁, -lam₁],
        ![-lam₂, lam₁ + lam₃ + M, -lam₂], ![-lam₃, -lam₃, lam₁ + lam₂ + M]] := by rfl

/-- The `3 \times 3` diagonal submatrix `R_1` acting on the even permutation variables. -/
def heteroThreeServerMatrixR1 (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := μ₁ + μ₂ + μ₃
  Matrix.of ![![lam₂ + lam₃ + M, 0, 0], ![0, lam₁ + lam₃ + M, 0], ![0, 0, lam₁ + lam₂ + M]]
theorem heteroThreeServerMatrixR1_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixR1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ = let M := μ₁ + μ₂ + μ₃
      Matrix.of ![![lam₂ + lam₃ + M, 0, 0], ![0, lam₁ + lam₃ + M, 0],
        ![0, 0, lam₁ + lam₂ + M]] := by rfl

/-- The `3 \times 3` matrix `T_2''` obtained from `T_1` by subtracting column `0` from columns
`1` and `2` and summing all three rows into row `0`, with diagonal entries `\sum_{i=1}^3 \mu_i` at
`(0, 0)` and `\sum_{i=1}^3 \lambda_i + \sum_{i=1}^3 \mu_i` at `(1, 1)` and `(2, 2)`. -/
def heteroThreeServerMatrixT2pp (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := μ₁ + μ₂ + μ₃; let ΛM := lam₁ + lam₂ + lam₃ + M
  Matrix.of ![![M, 0, 0], ![-lam₂, ΛM, 0], ![-lam₃, 0, ΛM]]
theorem heteroThreeServerMatrixT2pp_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT2pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      let M := μ₁ + μ₂ + μ₃; let ΛM := lam₁ + lam₂ + lam₃ + M
      Matrix.of ![![M, 0, 0], ![-lam₂, ΛM, 0], ![-lam₃, 0, ΛM]] := by rfl

/-- Row-and-column elimination identity transforming `heteroThreeServerMatrixT1` into
`heteroThreeServerMatrixT2pp`. -/
theorem heteroThreeServerMatrixT1_row_col_elim (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    Matrix.of ![![(1 : ℝ), 1, 1], ![0, 1, 0], ![0, 0, 1]] *
      heteroThreeServerMatrixT1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ *
      Matrix.of ![![(1 : ℝ), -1, -1], ![0, 1, 0], ![0, 0, 1]] =
      heteroThreeServerMatrixT2pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heteroThreeServerMatrixT1, heteroThreeServerMatrixT2pp, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Scalar coefficient `T_2 = \mu_1 + \mu_2 + \mu_3` after the second forward elimination step. -/
def heteroThreeServerScalarT2 (μ₁ μ₂ μ₃ : ℝ) : ℝ := μ₁ + μ₂ + μ₃
theorem heteroThreeServerScalarT2_def (μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerScalarT2 μ₁ μ₂ μ₃ = μ₁ + μ₂ + μ₃ := by rfl

/-- The `2 \times 2` diagonal submatrix `R_2` after the second forward elimination step, with
diagonal entries `(\lambda_1 + \lambda_2 + \lambda_3) + (\mu_1 + \mu_2 + \mu_3)`. -/
def heteroThreeServerMatrixR2 (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ΛM := lam₁ + lam₂ + lam₃ + (μ₁ + μ₂ + μ₃)
  Matrix.of ![![ΛM, 0], ![0, ΛM]]
theorem heteroThreeServerMatrixR2_def (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixR2 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      let ΛM := lam₁ + lam₂ + lam₃ + (μ₁ + μ₂ + μ₃)
      Matrix.of ![![ΛM, 0], ![0, ΛM]] := by rfl

/-- Literal `3 \times 3` matrix with diagonal `\mu_1 + \mu_2 + \mu_3` in all three positions
(omitting `\lambda_1 + \lambda_2 + \lambda_3` from `(1, 1)` and `(2, 2)`). -/
def heteroThreeServerMatrixT2ppLiteral (lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := μ₁ + μ₂ + μ₃
  Matrix.of ![![M, 0, 0], ![-lam₂, M, 0], ![-lam₃, 0, M]]
theorem heteroThreeServerMatrixT2ppLiteral_def (lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT2ppLiteral lam₂ lam₃ μ₁ μ₂ μ₃ =
      let M := μ₁ + μ₂ + μ₃
      Matrix.of ![![M, 0, 0], ![-lam₂, M, 0], ![-lam₃, 0, M]] := by rfl

/-- Literal `2 \times 2` diagonal matrix with diagonal entries `\mu_1 + \mu_2 + \mu_3`. -/
def heteroThreeServerMatrixR2Literal (μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M := μ₁ + μ₂ + μ₃; Matrix.of ![![M, 0], ![0, M]]
theorem heteroThreeServerMatrixR2Literal_def (μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixR2Literal μ₁ μ₂ μ₃ =
      let M := μ₁ + μ₂ + μ₃; Matrix.of ![![M, 0], ![0, M]] := by rfl

/-- Whenever `\lambda_1 + \lambda_2 + \lambda_3 \ne 0`, both `heteroThreeServerMatrixT2ppLiteral`
and `heteroThreeServerMatrixR2Literal` differ from the true eliminated matrices `T_2''` and `R_2`.
-/
theorem heteroThreeServerMatrixT2ppLiteral_ne {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hΛ : lam₁ + lam₂ + lam₃ ≠ 0) :
    heteroThreeServerMatrixT2ppLiteral lam₂ lam₃ μ₁ μ₂ μ₃ ≠
      heteroThreeServerMatrixT2pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ ∧
    heteroThreeServerMatrixR2Literal μ₁ μ₂ μ₃ ≠
      heteroThreeServerMatrixR2 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ := by
  refine ⟨fun h ↦ hΛ ?_, fun h ↦ hΛ ?_⟩
  · have h11 := congr_fun (congr_fun h 1) 1
    simp [heteroThreeServerMatrixT2ppLiteral, heteroThreeServerMatrixT2pp] at h11; linarith
  · have h00 := congr_fun (congr_fun h 0) 0
    simp [heteroThreeServerMatrixR2Literal, heteroThreeServerMatrixR2] at h00; linarith

/-- First-stage grouped monitor-age variables
`(v_{(1,2,3),0} + v_{(1,3,2),0},\ v_{(2,1,3),0} + v_{(2,3,1),0},\ v_{(3,1,2),0} + v_{(3,2,1),0})`
corresponding to `T_1`. -/
def heteroThreeServerV1New (v0 : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![v0 0 + v0 1, v0 2 + v0 3, v0 4 + v0 5]
theorem heteroThreeServerV1New_def (v0 : Fin 6 → ℝ) :
    heteroThreeServerV1New v0 = ![v0 0 + v0 1, v0 2 + v0 3, v0 4 + v0 5] := by rfl

/-- First-stage unchanged even-permutation monitor-age variables
`(v_{(1,3,2),0},\ v_{(2,3,1),0},\ v_{(3,2,1),0})` corresponding to `R_1`. -/
def heteroThreeServerV1Old (v0 : Fin 6 → ℝ) : Fin 3 → ℝ := ![v0 1, v0 3, v0 5]
theorem heteroThreeServerV1Old_def (v0 : Fin 6 → ℝ) :
    heteroThreeServerV1Old v0 = ![v0 1, v0 3, v0 5] := by rfl

/-- Second-stage total monitor-age sum `\sum_{k=0}^5 v_{q_k, 0}` corresponding to `T_2`. -/
def heteroThreeServerV2New (v0 : Fin 6 → ℝ) : ℝ :=
  v0 0 + v0 1 + v0 2 + v0 3 + v0 4 + v0 5
theorem heteroThreeServerV2New_def (v0 : Fin 6 → ℝ) :
    heteroThreeServerV2New v0 = v0 0 + v0 1 + v0 2 + v0 3 + v0 4 + v0 5 := by rfl

/-- Second-stage unchanged grouped variables `(v_{(2,1,3),0} + v_{(2,3,1),0},\ v_{(3,1,2),0} +
v_{(3,2,1),0})` corresponding to `R_2`. -/
def heteroThreeServerV2Old (v0 : Fin 6 → ℝ) : Fin 2 → ℝ := ![v0 2 + v0 3, v0 4 + v0 5]
theorem heteroThreeServerV2Old_def (v0 : Fin 6 → ℝ) :
    heteroThreeServerV2Old v0 = ![v0 2 + v0 3, v0 4 + v0 5] := by rfl

/-- Equivalence between `T_0 v_0 = c_0` and the decoupled stage-1 `(T_1, R_1)` equations on
`heteroThreeServerV1New v0` and `heteroThreeServerV1Old v0`. -/
theorem heteroThreeServerT0_elim_iff (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) (v0 c0 : Fin 6 → ℝ) :
    Matrix.mulVec (heteroThreeServerMatrixT0 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) v0 = c0 ↔
      Matrix.mulVec (heteroThreeServerMatrixT1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃)
        (heteroThreeServerV1New v0) = heteroThreeServerV1New c0 ∧
      Matrix.mulVec (heteroThreeServerMatrixR1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃)
        (heteroThreeServerV1Old v0) =
        ![c0 1 + lam₁ * heteroThreeServerV1New v0 2,
          c0 3 + lam₂ * heteroThreeServerV1New v0 2,
          c0 5 + lam₃ * heteroThreeServerV1New v0 1] := by
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  constructor
  · intro h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
    have h3 := congr_fun h 3; have h4 := congr_fun h 4; have h5 := congr_fun h 5
    simp [heteroThreeServerMatrixT0, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      at h0 h1 h2 h3 h4 h5
    refine ⟨?_, ?_⟩ <;> { ext r; fin_cases r <;>
      simp [heteroThreeServerMatrixT1, heteroThreeServerMatrixR1, heteroThreeServerV1New,
        heteroThreeServerV1Old, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc2] <;> linarith }
  · rintro ⟨ht, hr⟩
    have ht0 := congr_fun ht 0; have ht1 := congr_fun ht 1; have ht2 := congr_fun ht 2
    have hr0 := congr_fun hr 0; have hr1 := congr_fun hr 1; have hr2 := congr_fun hr 2
    simp [heteroThreeServerMatrixT1, heteroThreeServerV1New, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, hc2] at ht0 ht1 ht2
    simp [heteroThreeServerMatrixR1, heteroThreeServerV1New, heteroThreeServerV1Old, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, hc2] at hr0 hr1 hr2
    ext k; fin_cases k <;>
      simp [heteroThreeServerMatrixT0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith

/-- Equivalence between `T_1 v_1 = c_1` and the stage-2 eliminated system `T_2''` on
`(v_1(0) + v_1(1) + v_1(2), v_1(1), v_1(2))`, together with its `(T_2, R_2)` block split. -/
theorem heteroThreeServerT1_elim_iff (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) (v1 c1 : Fin 3 → ℝ) :
    Matrix.mulVec (heteroThreeServerMatrixT1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) v1 = c1 ↔
      Matrix.mulVec (heteroThreeServerMatrixT2pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃)
        ![v1 0 + v1 1 + v1 2, v1 1, v1 2] = ![c1 0 + c1 1 + c1 2, c1 1, c1 2] ∧
      heteroThreeServerScalarT2 μ₁ μ₂ μ₃ * (v1 0 + v1 1 + v1 2) = c1 0 + c1 1 + c1 2 ∧
      Matrix.mulVec (heteroThreeServerMatrixR2 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) ![v1 1, v1 2] =
        ![c1 1 + lam₂ * (v1 0 + v1 1 + v1 2), c1 2 + lam₃ * (v1 0 + v1 1 + v1 2)] := by
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  constructor
  · intro h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
    simp [heteroThreeServerMatrixT1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc2] at h0 h1 h2
    refine ⟨?_, by simp [heteroThreeServerScalarT2]; linarith, ?_⟩
    · ext r; fin_cases r <;> simp [heteroThreeServerMatrixT2pp, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hc2] <;> linarith
    · ext r; fin_cases r <;> simp [heteroThreeServerMatrixR2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> linarith
  · rintro ⟨ht2, _, _⟩
    have h0 := congr_fun ht2 0; have h1 := congr_fun ht2 1; have h2 := congr_fun ht2 2
    simp [heteroThreeServerMatrixT2pp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc2]
      at h0 h1 h2
    ext r; fin_cases r <;>
      simp [heteroThreeServerMatrixT1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc2] <;>
      linarith

/-! ### Explicit 24-Component Solution, Uniqueness, Positivity, and Average AoI (`n = 3`) -/

private noncomputable def rank3Fst (a b d c₁ c₂ : ℝ) : ℝ :=
  (c₁ + a * ((c₁ + c₂) / d)) / (a + b + d)
private noncomputable def rank3Snd (a b d c₁ c₂ : ℝ) : ℝ :=
  (c₂ + b * ((c₁ + c₂) / d)) / (a + b + d)

private theorem rank3_eqs {a b d c₁ c₂ : ℝ} (hd : d ≠ 0) (habd : a + b + d ≠ 0) :
    (b + d) * rank3Fst a b d c₁ c₂ - a * rank3Snd a b d c₁ c₂ = c₁ ∧
    (a + d) * rank3Snd a b d c₁ c₂ - b * rank3Fst a b d c₁ c₂ = c₂ := by
  dsimp [rank3Fst, rank3Snd]; constructor <;> { field_simp; ring }

private noncomputable def rank0Val (a b ΛM D M cSelf cPair1 cPair2 cAll : ℝ) : ℝ :=
  (cSelf + a * ((cPair1 + cPair2 + b * (cAll / M)) / ΛM)) / D

private theorem rank0Val_eqs {lam₁ lam₂ lam₃ M c10 c20 c30 c40 c50 c60 : ℝ}
    (hM : M ≠ 0) (hΛM : lam₁ + lam₂ + lam₃ + M ≠ 0)
    (h1 : lam₂ + lam₃ + M ≠ 0) (h2 : lam₁ + lam₃ + M ≠ 0) (h3 : lam₁ + lam₂ + M ≠ 0) :
    let ΛM := lam₁ + lam₂ + lam₃ + M; let cAll := c10 + c20 + c30 + c40 + c50 + c60
    let D1 := lam₂ + lam₃ + M; let D2 := lam₁ + lam₃ + M; let D3 := lam₁ + lam₂ + M
    let v10 := rank0Val lam₁ lam₂ ΛM D1 M c10 c30 c40 cAll
    let v20 := rank0Val lam₁ lam₃ ΛM D1 M c20 c50 c60 cAll
    let v30 := rank0Val lam₂ lam₁ ΛM D2 M c30 c10 c20 cAll
    let v40 := rank0Val lam₂ lam₃ ΛM D2 M c40 c50 c60 cAll
    let v50 := rank0Val lam₃ lam₁ ΛM D3 M c50 c10 c20 cAll
    let v60 := rank0Val lam₃ lam₂ ΛM D3 M c60 c30 c40 cAll
    D1 * v10 - lam₁ * v30 - lam₁ * v40 = c10 ∧ D1 * v20 - lam₁ * v50 - lam₁ * v60 = c20 ∧
    D2 * v30 - lam₂ * v10 - lam₂ * v20 = c30 ∧ D2 * v40 - lam₂ * v50 - lam₂ * v60 = c40 ∧
    D3 * v50 - lam₃ * v10 - lam₃ * v20 = c50 ∧ D3 * v60 - lam₃ * v30 - lam₃ * v40 = c60 := by
  dsimp [rank0Val]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> { field_simp; ring }

/-- Explicit closed-form solution `s : Fin 6 → Fin 4 → ℝ` for the 24-component SHS system of `n = 3`
heterogeneous servers. -/
noncomputable def heteroThreeServerExplicitState
    (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) : Fin 6 → Fin 4 → ℝ :=
  let Λ := lam₁ + lam₂ + lam₃; let M := μ₁ + μ₂ + μ₃
  let π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃; let π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃
  let π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃; let π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃
  let π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃; let π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
  let v11 := π₁ / Λ; let v21 := π₂ / Λ; let v32 := π₃ / Λ
  let v42 := π₄ / Λ; let v53 := π₅ / Λ; let v63 := π₆ / Λ
  let v12 := (π₁ + μ₁ * v11 + lam₁ * (v32 + v42)) / (lam₂ + lam₃ + μ₁)
  let v23 := (π₂ + μ₁ * v21 + lam₁ * (v53 + v63)) / (lam₂ + lam₃ + μ₁)
  let v31 := (π₃ + μ₂ * v32 + lam₂ * (v11 + v21)) / (lam₁ + lam₃ + μ₂)
  let v43 := (π₄ + μ₂ * v42 + lam₂ * (v53 + v63)) / (lam₁ + lam₃ + μ₂)
  let v51 := (π₅ + μ₃ * v53 + lam₃ * (v11 + v21)) / (lam₁ + lam₂ + μ₃)
  let v62 := (π₆ + μ₃ * v63 + lam₃ * (v32 + v42)) / (lam₁ + lam₂ + μ₃)
  let c13 := π₁ + μ₁ * v11 + μ₂ * v12 + lam₁ * v43; let c33 := π₃ + μ₂ * v32 + μ₁ * v31 + lam₂ * v23
  let v13 := rank3Fst lam₁ lam₂ (lam₃ + μ₁ + μ₂) c13 c33
  let v33 := rank3Snd lam₁ lam₂ (lam₃ + μ₁ + μ₂) c13 c33
  let c22 := π₂ + μ₁ * v21 + μ₃ * v23 + lam₁ * v62; let c52 := π₅ + μ₃ * v53 + μ₁ * v51 + lam₃ * v12
  let v22 := rank3Fst lam₁ lam₃ (lam₂ + μ₁ + μ₃) c22 c52
  let v52 := rank3Snd lam₁ lam₃ (lam₂ + μ₁ + μ₃) c22 c52
  let c41 := π₄ + μ₂ * v42 + μ₃ * v43 + lam₂ * v51; let c61 := π₆ + μ₃ * v63 + μ₂ * v62 + lam₃ * v31
  let v41 := rank3Fst lam₂ lam₃ (lam₁ + μ₂ + μ₃) c41 c61
  let v61 := rank3Snd lam₂ lam₃ (lam₁ + μ₂ + μ₃) c41 c61
  let c10 := π₁ + μ₁ * v11 + μ₂ * v12 + μ₃ * v13; let c20 := π₂ + μ₁ * v21 + μ₂ * v22 + μ₃ * v23
  let c30 := π₃ + μ₁ * v31 + μ₂ * v32 + μ₃ * v33; let c40 := π₄ + μ₁ * v41 + μ₂ * v42 + μ₃ * v43
  let c50 := π₅ + μ₁ * v51 + μ₂ * v52 + μ₃ * v53; let c60 := π₆ + μ₁ * v61 + μ₂ * v62 + μ₃ * v63
  let cAll := c10 + c20 + c30 + c40 + c50 + c60
  ![![rank0Val lam₁ lam₂ (Λ + M) (lam₂ + lam₃ + M) M c10 c30 c40 cAll, v11, v12, v13],
    ![rank0Val lam₁ lam₃ (Λ + M) (lam₂ + lam₃ + M) M c20 c50 c60 cAll, v21, v23, v22],
    ![rank0Val lam₂ lam₁ (Λ + M) (lam₁ + lam₃ + M) M c30 c10 c20 cAll, v32, v31, v33],
    ![rank0Val lam₂ lam₃ (Λ + M) (lam₁ + lam₃ + M) M c40 c50 c60 cAll, v42, v43, v41],
    ![rank0Val lam₃ lam₁ (Λ + M) (lam₁ + lam₂ + M) M c50 c10 c20 cAll, v53, v51, v52],
    ![rank0Val lam₃ lam₂ (Λ + M) (lam₁ + lam₂ + M) M c60 c30 c40 cAll, v63, v62, v61]]

/-- Closed-form expression for the second-rank variables `v_{q, q_2}`. -/
theorem heteroThreeServerExplicitState_rank2 {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    let s := heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃; let Λ := lam₁ + lam₂ + lam₃
    s 0 2 = heteroThreeServerPi1 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₂ + lam₃ + μ₁)) ∧
    s 1 2 = heteroThreeServerPi2 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₂ + lam₃ + μ₁)) ∧
    s 2 2 = heteroThreeServerPi3 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₁ + lam₃ + μ₂)) ∧
    s 3 2 = heteroThreeServerPi4 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₁ + lam₃ + μ₂)) ∧
    s 4 2 = heteroThreeServerPi5 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₁ + lam₂ + μ₃)) ∧
    s 5 2 = heteroThreeServerPi6 lam₁ lam₂ lam₃ * (1 / Λ + 1 / (lam₁ + lam₂ + μ₃)) := by
  dsimp only [heteroThreeServerExplicitState]
  simp only [(vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1, (vec6_eval _ _ _ _ _ _).2.2.1,
    (vec6_eval _ _ _ _ _ _).2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.1,
    (vec6_eval _ _ _ _ _ _).2.2.2.2.2, (vec4_eval _ _ _ _).2.2.1]
  rcases heteroThreeServerPi_balance hlam₁ hlam₂ hlam₃ with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  have ⟨_, _, _, _⟩ : lam₁ + lam₂ + lam₃ ≠ 0 ∧ lam₂ + lam₃ + μ₁ ≠ 0 ∧
      lam₁ + lam₃ + μ₂ ≠ 0 ∧ lam₁ + lam₂ + μ₃ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> { field_simp; linarith }

private theorem rank3_pos {a b d c₁ c₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : 0 < rank3Fst a b d c₁ c₂ ∧ 0 < rank3Snd a b d c₁ c₂ := by
  unfold rank3Fst rank3Snd; exact ⟨by positivity, by positivity⟩

/-- Every component of `heteroThreeServerExplicitState` is strictly positive for positive rates. -/
theorem heteroThreeServerExplicitState_pos {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) (k : Fin 6) (i : Fin 4) :
    0 < heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k i := by
  suffices h : ∀ k : Fin 6, ∀ i : Fin 4,
      0 < heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k i from h k i
  rcases heteroThreeServerPi_pos hlam₁ hlam₂ hlam₃ with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  dsimp only [heteroThreeServerExplicitState]
  set Λ := lam₁ + lam₂ + lam₃; set π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃
  set π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃; set π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃
  set π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃; set π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃
  set π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
  have ⟨hv12, hv23, hv31, hv43, hv51, hv62⟩ :
      0 < (π₁ + μ₁ * (π₁ / Λ) + lam₁ * (π₃ / Λ + π₄ / Λ)) / (lam₂ + lam₃ + μ₁) ∧
      0 < (π₂ + μ₁ * (π₂ / Λ) + lam₁ * (π₅ / Λ + π₆ / Λ)) / (lam₂ + lam₃ + μ₁) ∧
      0 < (π₃ + μ₂ * (π₃ / Λ) + lam₂ * (π₁ / Λ + π₂ / Λ)) / (lam₁ + lam₃ + μ₂) ∧
      0 < (π₄ + μ₂ * (π₄ / Λ) + lam₂ * (π₅ / Λ + π₆ / Λ)) / (lam₁ + lam₃ + μ₂) ∧
      0 < (π₅ + μ₃ * (π₅ / Λ) + lam₃ * (π₁ / Λ + π₂ / Λ)) / (lam₁ + lam₂ + μ₃) ∧
      0 < (π₆ + μ₃ * (π₆ / Λ) + lam₃ * (π₃ / Λ + π₄ / Λ)) / (lam₁ + lam₂ + μ₃) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  generalize (π₁ + μ₁ * (π₁ / Λ) + lam₁ * (π₃ / Λ + π₄ / Λ)) / _ = v12 at hv12 ⊢
  generalize (π₂ + μ₁ * (π₂ / Λ) + lam₁ * (π₅ / Λ + π₆ / Λ)) / _ = v23 at hv23 ⊢
  generalize (π₃ + μ₂ * (π₃ / Λ) + lam₂ * (π₁ / Λ + π₂ / Λ)) / _ = v31 at hv31 ⊢
  generalize (π₄ + μ₂ * (π₄ / Λ) + lam₂ * (π₅ / Λ + π₆ / Λ)) / _ = v43 at hv43 ⊢
  generalize (π₅ + μ₃ * (π₅ / Λ) + lam₃ * (π₁ / Λ + π₂ / Λ)) / _ = v51 at hv51 ⊢
  generalize (π₆ + μ₃ * (π₆ / Λ) + lam₃ * (π₃ / Λ + π₄ / Λ)) / _ = v62 at hv62 ⊢
  have ⟨hv13, hv33⟩ := rank3_pos hlam₁ hlam₂ (d := lam₃ + μ₁ + μ₂)
    (c₁ := π₁ + μ₁ * (π₁ / Λ) + μ₂ * v12 + lam₁ * v43)
    (c₂ := π₃ + μ₂ * (π₃ / Λ) + μ₁ * v31 + lam₂ * v23) (by positivity) (by positivity)
    (by positivity)
  have ⟨hv22, hv52⟩ := rank3_pos hlam₁ hlam₃ (d := lam₂ + μ₁ + μ₃)
    (c₁ := π₂ + μ₁ * (π₂ / Λ) + μ₃ * v23 + lam₁ * v62)
    (c₂ := π₅ + μ₃ * (π₅ / Λ) + μ₁ * v51 + lam₃ * v12) (by positivity) (by positivity)
    (by positivity)
  have ⟨hv41, hv61⟩ := rank3_pos hlam₂ hlam₃ (d := lam₁ + μ₂ + μ₃)
    (c₁ := π₄ + μ₂ * (π₄ / Λ) + μ₃ * v43 + lam₂ * v51)
    (c₂ := π₆ + μ₃ * (π₆ / Λ) + μ₂ * v62 + lam₃ * v31) (by positivity) (by positivity)
    (by positivity)
  generalize rank3Fst _ _ _ _ _ = v13 at hv13 ⊢; generalize rank3Snd _ _ _ _ _ = v33 at hv33 ⊢
  generalize rank3Fst _ _ _ _ _ = v22 at hv22 ⊢; generalize rank3Snd _ _ _ _ _ = v52 at hv52 ⊢
  generalize rank3Fst _ _ _ _ _ = v41 at hv41 ⊢; generalize rank3Snd _ _ _ _ _ = v61 at hv61 ⊢
  have h6 : ∀ P : Fin 6 → Prop, (∀ k : Fin 6, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
    fun _ ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
      fun ⟨a, b, c, d, e, f⟩ k ↦ by fin_cases k <;> assumption⟩
  have h4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
    fun _ ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ i ↦ by fin_cases i <;> assumption⟩
  simp only [h6, h4, (vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
    (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
    (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
    (vec4_eval _ _ _ _).1, (vec4_eval _ _ _ _).2.1, (vec4_eval _ _ _ _).2.2.1,
    (vec4_eval _ _ _ _).2.2.2, rank0Val]
  refine ⟨⟨by positivity, by positivity, hv12, hv13⟩, ⟨by positivity, by positivity, hv23, hv22⟩,
    ⟨by positivity, by positivity, hv31, hv33⟩, ⟨by positivity, by positivity, hv43, hv41⟩,
    ⟨by positivity, by positivity, hv51, hv52⟩, ⟨by positivity, by positivity, hv62, hv61⟩⟩

private theorem solve_rank2_explicit {a b c d d₁ d₂ π : ℝ} (h : a ≠ 0) :
    -b * c + a * ((π + b * c + d * (d₁ + d₂)) / a) - d * d₁ - d * d₂ = π := by
  have hmul := mul_div_cancel₀ (π + b * c + d * (d₁ + d₂)) h; linarith

/-- `heteroThreeServerExplicitState` satisfies all 24 equations of `IsHeteroThreeServerSHSSolution`.
-/
theorem isHeteroThreeServerSHSSolution_explicit {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
      (heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) := by
  dsimp only [IsHeteroThreeServerSHSSolution, heteroThreeServerExplicitState]
  simp only [(vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1, (vec6_eval _ _ _ _ _ _).2.2.1,
    (vec6_eval _ _ _ _ _ _).2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.1,
    (vec6_eval _ _ _ _ _ _).2.2.2.2.2, (vec4_eval _ _ _ _).1, (vec4_eval _ _ _ _).2.1,
    (vec4_eval _ _ _ _).2.2.1, (vec4_eval _ _ _ _).2.2.2]
  have ⟨hΛ, hM, hΛM, hr2_1, hr2_2, hr2_3⟩ : lam₁ + lam₂ + lam₃ ≠ 0 ∧ μ₁ + μ₂ + μ₃ ≠ 0 ∧
      lam₁ + lam₂ + lam₃ + (μ₁ + μ₂ + μ₃) ≠ 0 ∧ lam₂ + lam₃ + μ₁ ≠ 0 ∧
      lam₁ + lam₃ + μ₂ ≠ 0 ∧ lam₁ + lam₂ + μ₃ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  set π₁ := heteroThreeServerPi1 lam₁ lam₂ lam₃; set π₂ := heteroThreeServerPi2 lam₁ lam₂ lam₃
  set π₃ := heteroThreeServerPi3 lam₁ lam₂ lam₃; set π₄ := heteroThreeServerPi4 lam₁ lam₂ lam₃
  set π₅ := heteroThreeServerPi5 lam₁ lam₂ lam₃; set π₆ := heteroThreeServerPi6 lam₁ lam₂ lam₃
  have h11 := mul_div_cancel₀ π₁ hΛ; have h21 := mul_div_cancel₀ π₂ hΛ
  have h32 := mul_div_cancel₀ π₃ hΛ; have h42 := mul_div_cancel₀ π₄ hΛ
  have h53 := mul_div_cancel₀ π₅ hΛ; have h63 := mul_div_cancel₀ π₆ hΛ
  set Λ := lam₁ + lam₂ + lam₃
  generalize π₁ / Λ = v11 at h11 ⊢; generalize π₂ / Λ = v21 at h21 ⊢
  generalize π₃ / Λ = v32 at h32 ⊢; generalize π₄ / Λ = v42 at h42 ⊢
  generalize π₅ / Λ = v53 at h53 ⊢; generalize π₆ / Λ = v63 at h63 ⊢
  have sr2 := @solve_rank2_explicit
  have h12 := sr2 (b := μ₁) (c := v11) (d := lam₁) (d₁ := v32) (d₂ := v42) (π := π₁) hr2_1
  have h23 := sr2 (b := μ₁) (c := v21) (d := lam₁) (d₁ := v53) (d₂ := v63) (π := π₂) hr2_1
  have h31 := sr2 (b := μ₂) (c := v32) (d := lam₂) (d₁ := v11) (d₂ := v21) (π := π₃) hr2_2
  have h43 := sr2 (b := μ₂) (c := v42) (d := lam₂) (d₁ := v53) (d₂ := v63) (π := π₄) hr2_2
  have h51 := sr2 (b := μ₃) (c := v53) (d := lam₃) (d₁ := v11) (d₂ := v21) (π := π₅) hr2_3
  have h62 := sr2 (b := μ₃) (c := v63) (d := lam₃) (d₁ := v32) (d₂ := v42) (π := π₆) hr2_3
  generalize (π₁ + μ₁ * v11 + lam₁ * (v32 + v42)) / _ = v12 at h12 ⊢
  generalize (π₂ + μ₁ * v21 + lam₁ * (v53 + v63)) / _ = v23 at h23 ⊢
  generalize (π₃ + μ₂ * v32 + lam₂ * (v11 + v21)) / _ = v31 at h31 ⊢
  generalize (π₄ + μ₂ * v42 + lam₂ * (v53 + v63)) / _ = v43 at h43 ⊢
  generalize (π₅ + μ₃ * v53 + lam₃ * (v11 + v21)) / _ = v51 at h51 ⊢
  generalize (π₆ + μ₃ * v63 + lam₃ * (v32 + v42)) / _ = v62 at h62 ⊢
  have ⟨hr13, hr33⟩ := rank3_eqs (a := lam₁) (b := lam₂) (d := lam₃ + μ₁ + μ₂)
    (c₁ := π₁ + μ₁ * v11 + μ₂ * v12 + lam₁ * v43)
    (c₂ := π₃ + μ₂ * v32 + μ₁ * v31 + lam₂ * v23) (by linarith) (by linarith)
  have ⟨hr22, hr52⟩ := rank3_eqs (a := lam₁) (b := lam₃) (d := lam₂ + μ₁ + μ₃)
    (c₁ := π₂ + μ₁ * v21 + μ₃ * v23 + lam₁ * v62)
    (c₂ := π₅ + μ₃ * v53 + μ₁ * v51 + lam₃ * v12) (by linarith) (by linarith)
  have ⟨hr41, hr61⟩ := rank3_eqs (a := lam₂) (b := lam₃) (d := lam₁ + μ₂ + μ₃)
    (c₁ := π₄ + μ₂ * v42 + μ₃ * v43 + lam₂ * v51)
    (c₂ := π₆ + μ₃ * v63 + μ₂ * v62 + lam₃ * v31) (by linarith) (by linarith)
  generalize rank3Fst _ _ _ _ _ = v13 at hr13 hr33 ⊢
  generalize rank3Snd _ _ _ _ _ = v33 at hr13 hr33 ⊢
  generalize rank3Fst _ _ _ _ _ = v22 at hr22 hr52 ⊢
  generalize rank3Snd _ _ _ _ _ = v52 at hr22 hr52 ⊢
  generalize rank3Fst _ _ _ _ _ = v41 at hr41 hr61 ⊢
  generalize rank3Snd _ _ _ _ _ = v61 at hr41 hr61 ⊢
  have ⟨hr10, hr20, hr30, hr40, hr50, hr60⟩ := rank0Val_eqs
    (c10 := π₁ + μ₁ * v11 + μ₂ * v12 + μ₃ * v13) (c20 := π₂ + μ₁ * v21 + μ₂ * v22 + μ₃ * v23)
    (c30 := π₃ + μ₁ * v31 + μ₂ * v32 + μ₃ * v33) (c40 := π₄ + μ₁ * v41 + μ₂ * v42 + μ₃ * v43)
    (c50 := π₅ + μ₁ * v51 + μ₂ * v52 + μ₃ * v53) (c60 := π₆ + μ₁ * v61 + μ₂ * v62 + μ₃ * v63)
    hM hΛM (by linarith) (by linarith) (by linarith)
  refine ⟨by linarith, h11, h12, by linarith, by linarith, h21, h23, by linarith,
    by linarith, h32, h31, by linarith, by linarith, h42, h43, by linarith,
    by linarith, h53, h51, by linarith, by linarith, h63, h62, by linarith⟩

private theorem cancel_pos_sub {a x y : ℝ} (ha : 0 < a) (h : a * (x - y) = 0) : x = y := by
  rcases mul_eq_zero.mp h with ha0 | hxy <;> linarith

private theorem solve_two_diff {a b d x₁ x₂ y₁ y₂ : ℝ} (hd : 0 < d) (habd : 0 < a + b + d)
    (h1 : (b + d) * (x₁ - y₁) - a * (x₂ - y₂) = 0)
    (h2 : (a + d) * (x₂ - y₂) - b * (x₁ - y₁) = 0) : x₁ = y₁ ∧ x₂ = y₂ := by
  have hsum0 : (x₁ - y₁) + (x₂ - y₂) = 0 := by
    have := cancel_pos_sub (x := x₁ + x₂) (y := y₁ + y₂) hd (by linarith); linarith
  have hmul : a * ((x₁ - y₁) + (x₂ - y₂)) = 0 := by rw [hsum0, mul_zero]
  exact ⟨cancel_pos_sub habd (by linarith : (a + b + d) * (x₁ - y₁) = 0),
    by have := cancel_pos_sub habd (by linarith : (a + b + d) * (x₁ - y₁) = 0); linarith⟩

private theorem solve_rank0_diff {a₁ a₂ a₃ d x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℝ}
    (hd : 0 < d) (habd : 0 < a₁ + a₂ + a₃ + d)
    (h1 : 0 < a₂ + a₃ + d) (h2 : 0 < a₁ + a₃ + d) (h3 : 0 < a₁ + a₂ + d)
    (hd1 : (a₂ + a₃ + d) * (x1 - y1) - a₁ * (x3 - y3) - a₁ * (x4 - y4) = 0)
    (hd2 : (a₂ + a₃ + d) * (x2 - y2) - a₁ * (x5 - y5) - a₁ * (x6 - y6) = 0)
    (hd3 : (a₁ + a₃ + d) * (x3 - y3) - a₂ * (x1 - y1) - a₂ * (x2 - y2) = 0)
    (hd4 : (a₁ + a₃ + d) * (x4 - y4) - a₂ * (x5 - y5) - a₂ * (x6 - y6) = 0)
    (hd5 : (a₁ + a₂ + d) * (x5 - y5) - a₃ * (x1 - y1) - a₃ * (x2 - y2) = 0)
    (hd6 : (a₁ + a₂ + d) * (x6 - y6) - a₃ * (x3 - y3) - a₃ * (x4 - y4) = 0) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 := by
  let sx := x1 + x2 + x3 + x4 + x5 + x6; let sy := y1 + y2 + y3 + y4 + y5 + y6
  have hall := cancel_pos_sub (x := sx) (y := sy) hd (by dsimp [sx, sy]; linarith)
  have hm1 : a₁ * (sx - sy) = 0 := by rw [hall, sub_self, mul_zero]
  have hm2 : a₂ * (sx - sy) = 0 := by rw [hall, sub_self, mul_zero]
  have hs12 := cancel_pos_sub (x := x1 + x2) (y := y1 + y2) habd (by linarith)
  have hs34 := cancel_pos_sub (x := x3 + x4) (y := y3 + y4) habd (by linarith)
  have hm34_1 : a₁ * ((x3 + x4) - (y3 + y4)) = 0 := by rw [hs34, sub_self, mul_zero]
  have hm12_2 : a₂ * ((x1 + x2) - (y1 + y2)) = 0 := by rw [hs12, sub_self, mul_zero]
  have hm12_3 : a₃ * ((x1 + x2) - (y1 + y2)) = 0 := by rw [hs12, sub_self, mul_zero]
  have ⟨hx1, hx3, hx5⟩ : x1 = y1 ∧ x3 = y3 ∧ x5 = y5 :=
    ⟨cancel_pos_sub h1 (by linarith), cancel_pos_sub h2 (by linarith),
     cancel_pos_sub h3 (by linarith)⟩
  exact ⟨hx1, by linarith, hx3, by linarith, hx5, by dsimp [sx, sy] at hall; linarith⟩

/-- Uniqueness of the 24-variable SHS solution on `Fin 6 → Fin 4 → ℝ` for `n = 3` servers. -/
theorem isHeteroThreeServerSHSSolution_unique {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    {s : Fin 6 → Fin 4 → ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hsol : IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ s) :
    s = heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ := by
  set e := heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  rcases hsol with ⟨hs10, hs11, hs12, hs13, hs20, hs21, hs23, hs22, hs30, hs32, hs31, hs33,
    hs40, hs42, hs43, hs41, hs50, hs53, hs51, hs52, hs60, hs63, hs62, hs61⟩
  rcases isHeteroThreeServerSHSSolution_explicit hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃ with
    ⟨he10, he11, he12, he13, he20, he21, he23, he22, he30, he32, he31, he33,
     he40, he42, he43, he41, he50, he53, he51, he52, he60, he63, he62, he61⟩
  have ⟨hΛ, hr2_1, hr2_2, hr2_3⟩ : 0 < lam₁ + lam₂ + lam₃ ∧ 0 < lam₂ + lam₃ + μ₁ ∧
      0 < lam₁ + lam₃ + μ₂ ∧ 0 < lam₁ + lam₂ + μ₃ :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  let cp := @cancel_pos_sub
  have ⟨hv11, hv21, hv32, hv42, hv53, hv63⟩ : s 0 1 = e 0 1 ∧ s 1 1 = e 1 1 ∧ s 2 1 = e 2 1 ∧
      s 3 1 = e 3 1 ∧ s 4 1 = e 4 1 ∧ s 5 1 = e 5 1 :=
    ⟨cp hΛ (by linarith only [hs11, he11]), cp hΛ (by linarith only [hs21, he21]),
     cp hΛ (by linarith only [hs32, he32]), cp hΛ (by linarith only [hs42, he42]),
     cp hΛ (by linarith only [hs53, he53]), cp hΛ (by linarith only [hs63, he63])⟩
  rw [hv11, hv32, hv42] at hs12; rw [hv21, hv53, hv63] at hs23; rw [hv32, hv11, hv21] at hs31
  rw [hv42, hv53, hv63] at hs43; rw [hv53, hv11, hv21] at hs51; rw [hv63, hv32, hv42] at hs62
  have ⟨hv12, hv23, hv31, hv43, hv51, hv62⟩ : s 0 2 = e 0 2 ∧ s 1 2 = e 1 2 ∧ s 2 2 = e 2 2 ∧
      s 3 2 = e 3 2 ∧ s 4 2 = e 4 2 ∧ s 5 2 = e 5 2 :=
    ⟨cp hr2_1 (by linarith only [hs12, he12]), cp hr2_1 (by linarith only [hs23, he23]),
     cp hr2_2 (by linarith only [hs31, he31]), cp hr2_2 (by linarith only [hs43, he43]),
     cp hr2_3 (by linarith only [hs51, he51]), cp hr2_3 (by linarith only [hs62, he62])⟩
  rw [hv11, hv12, hv43] at hs13; rw [hv21, hv23, hv62] at hs22; rw [hv32, hv31, hv23] at hs33
  rw [hv42, hv43, hv51] at hs41; rw [hv53, hv51, hv12] at hs52; rw [hv63, hv62, hv31] at hs61
  have ⟨hv13, hv33⟩ : s 0 3 = e 0 3 ∧ s 2 3 = e 2 3 :=
    solve_two_diff (a := lam₁) (b := lam₂) (d := lam₃ + μ₁ + μ₂) (by positivity) (by positivity)
      (by linarith only [hs13, he13]) (by linarith only [hs33, he33])
  have ⟨hv22, hv52⟩ : s 1 3 = e 1 3 ∧ s 4 3 = e 4 3 :=
    solve_two_diff (a := lam₁) (b := lam₃) (d := lam₂ + μ₁ + μ₃) (by positivity) (by positivity)
      (by linarith only [hs22, he22]) (by linarith only [hs52, he52])
  have ⟨hv41, hv61⟩ : s 3 3 = e 3 3 ∧ s 5 3 = e 5 3 :=
    solve_two_diff (a := lam₂) (b := lam₃) (d := lam₁ + μ₂ + μ₃) (by positivity) (by positivity)
      (by linarith only [hs41, he41]) (by linarith only [hs61, he61])
  rw [hv11, hv12, hv13] at hs10; rw [hv21, hv23, hv22] at hs20; rw [hv32, hv31, hv33] at hs30
  rw [hv42, hv43, hv41] at hs40; rw [hv53, hv51, hv52] at hs50; rw [hv63, hv62, hv61] at hs60
  have ⟨hv10, hv20, hv30, hv40, hv50, hv60⟩ : s 0 0 = e 0 0 ∧ s 1 0 = e 1 0 ∧
      s 2 0 = e 2 0 ∧ s 3 0 = e 3 0 ∧ s 4 0 = e 4 0 ∧ s 5 0 = e 5 0 :=
    solve_rank0_diff (a₁ := lam₁) (a₂ := lam₂) (a₃ := lam₃) (d := μ₁ + μ₂ + μ₃)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith only [hs10, he10]) (by linarith only [hs20, he20])
      (by linarith only [hs30, he30]) (by linarith only [hs40, he40])
      (by linarith only [hs50, he50]) (by linarith only [hs60, he60])
  ext k i; fin_cases k <;> fin_cases i <;> assumption

/-- Average AoI identity for `n = 3` heterogeneous servers expressing `\sum_{k=0}^5 v_{q_k, 0}` in
terms of the physical server-age sums weighted by `\mu_1, \mu_2, \mu_3`. -/
theorem heteroThreeServer_average_aoi_eq {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    {s : Fin 6 → Fin 4 → ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hsol : IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ s) :
    ∑ k : Fin 6, s k 0 = 1 / (μ₁ + μ₂ + μ₃) +
      (μ₁ * (s 0 1 + s 1 1 + s 2 2 + s 3 3 + s 4 2 + s 5 3) +
       μ₂ * (s 0 2 + s 1 3 + s 2 1 + s 3 1 + s 4 3 + s 5 2) +
       μ₃ * (s 0 3 + s 1 2 + s 2 3 + s 3 2 + s 4 1 + s 5 1)) / (μ₁ + μ₂ + μ₃) := by
  rcases hsol with ⟨h10, _, _, _, h20, _, _, _, h30, _, _, _, h40, _, _, _, h50, _, _, _, h60, _⟩
  have hpi := heteroThreeServerPi_sum_eq_one hlam₁ hlam₂ hlam₃
  rw [Fin.sum_univ_six, ← add_div, eq_div_iff (by linarith : μ₁ + μ₂ + μ₃ ≠ 0)]; linarith

/-- Unit-rate counterexample (`\lambda_1 = \lambda_2 = \lambda_3 = \mu_1 = \mu_2 = \mu_3 = 1`)
showing that solving the second-stage system with `heteroThreeServerMatrixT2ppLiteral` produces
negative components `v_1(0) = -26 / 81 < 0` and `v_0(0) = -221 / 405 < 0` and fails `T_1`, `T_0`,
and `IsHeteroThreeServerSHSSolution 1 1 1 1 1 1`. -/
theorem heteroThreeServerLiteralE3_counterexample :
    let e := heteroThreeServerExplicitState 1 1 1 1 1 1
    let c0 := Matrix.mulVec (heteroThreeServerMatrixT0 1 1 1 1 1 1) (fun k ↦ e k 0)
    let c1 := heteroThreeServerV1New c0
    let v1Lit : Fin 3 → ℝ := ![-26 / 81, 52 / 81, 52 / 81]
    let v0Lit : Fin 6 → ℝ := ![-221 / 405, 91 / 405, 169 / 405, 91 / 405, 169 / 405, 91 / 405]
    Matrix.mulVec (heteroThreeServerMatrixT2ppLiteral 1 1 1 1 1)
      ![v1Lit 0 + v1Lit 1 + v1Lit 2, v1Lit 1, v1Lit 2] = ![c1 0 + c1 1 + c1 2, c1 1, c1 2] ∧
    heteroThreeServerV1New v0Lit = v1Lit ∧
    Matrix.mulVec (heteroThreeServerMatrixR1 1 1 1 1 1 1) (heteroThreeServerV1Old v0Lit) =
      ![c0 1 + v1Lit 2, c0 3 + v1Lit 2, c0 5 + v1Lit 1] ∧
    v1Lit 0 < 0 ∧ v0Lit 0 < 0 ∧
    Matrix.mulVec (heteroThreeServerMatrixT1 1 1 1 1 1 1) v1Lit ≠ c1 ∧
    Matrix.mulVec (heteroThreeServerMatrixT0 1 1 1 1 1 1) v0Lit ≠ c0 ∧
    ¬ IsHeteroThreeServerSHSSolution 1 1 1 1 1 1
        (fun k i ↦ if i = 0 then v0Lit k else e k i) := by
  intro e c0 c1 v1Lit v0Lit
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  have hunit : IsHeteroThreeServerSHSSolution 1 1 1 1 1 1
      (fun _ ↦ ![13 / 81, 1 / 18, 1 / 9, 4 / 27]) := by
    norm_num [IsHeteroThreeServerSHSSolution, heteroThreeServerPi1, heteroThreeServerPi2,
      heteroThreeServerPi3, heteroThreeServerPi4, heteroThreeServerPi5, heteroThreeServerPi6,
      (vec4_eval _ _ _ _).2.2.1, (vec4_eval _ _ _ _).2.2.2]
  have he_eq := (isHeteroThreeServerSHSSolution_unique zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one hunit).symm
  have he0 : ∀ k : Fin 6, e k 0 = 13 / 81 := fun k ↦ by simpa using congr_fun (congr_fun he_eq k) 0
  have hc0 : ∀ k : Fin 6, c0 k = 13 / 27 := fun k ↦ by
    fin_cases k <;> simp [c0, heteroThreeServerMatrixT0, dotProduct, Fin.sum_univ_six, he0] <;>
      norm_num
  have hc1 : ∀ r : Fin 3, c1 r = 26 / 27 := fun r ↦ by
    fin_cases r <;> simp [c1, heteroThreeServerV1New, hc0, hc2] <;> norm_num
  refine ⟨?_, ?_, ?_, by norm_num [v1Lit], by norm_num [v0Lit], ?_, ?_, ?_⟩
  · ext r; fin_cases r <;> simp [heteroThreeServerMatrixT2ppLiteral, v1Lit, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, hc1, hc2] <;> norm_num
  · ext r; fin_cases r <;> simp [heteroThreeServerV1New, v0Lit, v1Lit, hc2,
      (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
      (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2] <;> norm_num
  · ext r; fin_cases r <;> simp [heteroThreeServerMatrixR1, heteroThreeServerV1Old, v0Lit, v1Lit,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hc2,
      (vec6_eval _ _ _ _ _ _).2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2] <;> norm_num
  · intro h; have h0 := congr_fun h 0
    simp [heteroThreeServerMatrixT1, v1Lit, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc1,
      hc2] at h0; norm_num at h0
  · intro h; have h0 := congr_fun h 0
    simp [heteroThreeServerMatrixT0, v0Lit, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hc0,
      (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
      (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2] at h0; norm_num at h0
  · intro hsol; have heq := isHeteroThreeServerSHSSolution_unique zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hsol
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [v0Lit, ↓reduceIte, Matrix.cons_val_zero] at h00
    dsimp only [e] at he0; rw [he0 0] at h00; norm_num at h00

end Papers.arxiv_2106_07247
end
