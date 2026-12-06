module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326v1, https://arxiv.org/abs/2106.05326v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2106_05326.MatrixVoronin

/-!
# Source Discrepancy Counterexamples for `arXiv:2106.05326`

This module formalizes concrete counterexamples on genuine complex scalars and `2 × 2` matrices
satisfying all standing assumptions of Sections 4.5 and 4.6 of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326v1`), demonstrating the three
algebraic sign/parameter discrepancies documented in `README.md` (`## Formalization Notes`) and
connecting each to its sharp repaired theorem in `MatrixVoronin`.

## Main declarations
- `erratum_voronin_matrix_lambda_ne_one`: counterexample for `λ = 0` showing that the general-`λ`
  matrix equation requires the diagonal-normalization remainder `voroninVecLambdaShift l f0 a b ξ`
  (`voronin_matrix_eq_general`).
- `erratum_voronin_coupled_sign`: counterexample showing that the coupled scalar equations in
  Section 4.6 require `+` rather than `-` in front of `(1 - k̂₋)⁻¹ φ̂₁₋` and `(1 - k̂₊)⁻¹ φ̂₂₊`
  (`voroninStep1_eq`, `voroninStep2_eq`).
- `erratum_voronin_c2_sign`: counterexample showing that the second half-step auxiliary variable
  in Section 4.6 requires `ĉ₂ = (k̂₊ / (1 - k̂₊)) (ĝ₀ + φ̂₁₊)` (`voroninStep2C`) rather than
  `ĝ₀ - φ̂₁₊`.

## Source correspondence
- Section 4.5 (`sec:Voronin`): Eqs. `(4.25)`--`(4.26)` (`erratum_voronin_matrix_lambda_ne_one`).
- Section 4.6 (`sec:iterative_Voronin`): Eqs. `(4.30)`--`(4.31)` (`erratum_voronin_coupled_sign`)
  and Eq. `(4.36)` (`erratum_voronin_c2_sign`).

## Formalization notes
Formalizes the three algebraic discrepancies in Sections 4.5 and 4.6 of `arXiv:2106.05326v1`.
-/

@[expose] public section

open Complex Matrix

namespace Papers.arxiv_2106_05326

/-- Counterexample for Section 4.5, Eqs. `(4.25)`--`(4.26)` (`arXiv:2106.05326v1`): when `λ = 0`
(first-kind equation) with `a = 0, b = 1, ξ = 0`, `k̂₋ = 1/4`, `k̂₊ = 1/4`, `f̂₀ = 2`, `φ̂₁₊ = 1`,
`φ̂₁₋ = 1/2`, `φ̂₂₊ = 1/2`, `φ̂₂₋ = 1`, and `ĝ₀ = 0`, all defining relations `f̂₀ - φ̂₁₊ - φ̂₂₋
= ĝ₀`,
`φ̂₁₊ + φ̂₁₋ = (k̂₋ + (1 - λ)/2) f̂₀`, and `φ̂₂₊ + φ̂₂₋ = (k̂₊ + (1 - λ)/2) f̂₀` hold, yet
`M̂_{r-}⁻¹ φ̂₊ + M̂_{r+} φ̂₋ ≠ ĝ` because the `((1 - λ)/2) f̂₀` shift term is omitted. -/
theorem erratum_voronin_matrix_lambda_ne_one :
    let l : ℂ := 0
    let k_minus : ℂ := 1 / 4
    let k_plus : ℂ := 1 / 4
    let f0 : ℂ := 2
    let g0 : ℂ := 0
    let phi1_plus : ℂ := 1
    let phi1_minus : ℂ := 1 / 2
    let phi2_plus : ℂ := 1 / 2
    let phi2_minus : ℂ := 1
    (1 - k_minus ≠ 0) ∧
    (f0 - phi1_plus - phi2_minus = g0) ∧
    (phi1_plus + phi1_minus = (k_minus + (1 - l) / 2) * f0) ∧
    (phi2_plus + phi2_minus = (k_plus + (1 - l) / 2) * f0) ∧
    ((voroninMrMinusInv k_minus k_plus 0 1 0).mulVec (voroninPhiPlus phi1_plus phi2_plus 0 1 0) +
      (voroninMrPlus k_minus k_plus 0 1 0).mulVec (voroninPhiMinus phi1_minus phi2_minus 0 1 0) ≠
      voroninVecG k_minus k_plus g0 0 1 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    voroninMrMinusInv_apply, voroninMrPlus_apply, voroninPhiPlus_apply,
    voroninPhiMinus_apply, voroninVecG_apply, ↓reduceIte, one_ne_zero] at h0
  norm_num at h0

/-- Counterexample for Section 4.6, Eqs. `(4.30)`--`(4.31)` (`arXiv:2106.05326v1`): for `λ = 1`,
`k̂₋ = 1/4`, `k̂₊ = 1/4`, `f̂₀ = 4`, `φ̂₁₊ = 0`, `φ̂₁₋ = 1`, `φ̂₂₊ = 1`, `φ̂₂₋ = 0`, and `ĝ₀ = 4`,
the true equations `f̂₀ - φ̂₁₊ - φ̂₂₋ = ĝ₀`, `φ̂₁₊ + φ̂₁₋ = k̂₋ f̂₀`, and `φ̂₂₊ + φ̂₂₋ = k̂₊ f̂₀`
hold, whereas placing a minus sign before `(1 - k̂₋)⁻¹ φ̂₁₋` or `(1 - k̂₊)⁻¹ φ̂₂₊` fails. -/
theorem erratum_voronin_coupled_sign :
    let k_minus : ℂ := 1 / 4
    let k_plus : ℂ := 1 / 4
    let f0 : ℂ := 4
    let g0 : ℂ := 4
    let phi1_plus : ℂ := 0
    let phi1_minus : ℂ := 1
    let phi2_plus : ℂ := 1
    let phi2_minus : ℂ := 0
    (1 - k_minus ≠ 0) ∧ (1 - k_plus ≠ 0) ∧
    (f0 - phi1_plus - phi2_minus = g0) ∧
    (phi1_plus + phi1_minus = k_minus * f0) ∧
    (phi2_plus + phi2_minus = k_plus * f0) ∧
    (phi1_plus - (1 / (1 - k_minus)) * phi1_minus - (k_minus / (1 - k_minus)) * phi2_minus ≠
      (k_minus / (1 - k_minus)) * g0) ∧
    (phi2_minus - (1 / (1 - k_plus)) * phi2_plus - (k_plus / (1 - k_plus)) * phi1_plus ≠
      (k_plus / (1 - k_plus)) * g0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

/-- Counterexample for Section 4.6, Eq. `(4.36)` (`arXiv:2106.05326v1`): for `λ = 1`,
`k̂₋ = 1/4`, `k̂₊ = 1/4`, `f̂₀ = 4`, `φ̂₁₊ = 1`, `φ̂₁₋ = 0`, `φ̂₂₊ = 1`, `φ̂₂₋ = 0`, and `ĝ₀ = 3`,
the decomposition `ĉ₂ = φ̂₂₋ + (1 - k̂₊)⁻¹ φ̂₂₊` equals `(k̂₊ / (1 - k̂₊)) (ĝ₀ + φ̂₁₊)` (`= 4/3`)
and disagrees with `(k̂₊ / (1 - k̂₊)) (ĝ₀ - φ̂₁₊)` (`= 2/3`). -/
theorem erratum_voronin_c2_sign :
    let k_minus : ℂ := 1 / 4
    let k_plus : ℂ := 1 / 4
    let f0 : ℂ := 4
    let g0 : ℂ := 3
    let phi1_plus : ℂ := 1
    let phi1_minus : ℂ := 0
    let phi2_plus : ℂ := 1
    let phi2_minus : ℂ := 0
    (1 - k_plus ≠ 0) ∧
    (f0 - phi1_plus - phi2_minus = g0) ∧
    (phi1_plus + phi1_minus = k_minus * f0) ∧
    (phi2_plus + phi2_minus = k_plus * f0) ∧
    (phi2_minus + (1 / (1 - k_plus)) * phi2_plus = (k_plus / (1 - k_plus)) * (g0 + phi1_plus)) ∧
    (phi2_minus + (1 / (1 - k_plus)) * phi2_plus ≠ (k_plus / (1 - k_plus)) * (g0 - phi1_plus)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2106_05326
