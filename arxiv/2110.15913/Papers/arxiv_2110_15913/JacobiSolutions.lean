module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2110_15913.HypergeometricConnection

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Jacobi Frobenius Solutions near `x = -1` and `x = +1`

This module formalizes the Jacobi Frobenius fundamental systems in Appendix A (`(A.13)`–`(A.15)`
and `(A.22)`–`(A.24)`) of Gesztesy, Piorkowski, and Stanfill (`arXiv:2110.15913v1`) under standard
Lean axioms, building on the hypergeometric Frobenius solutions and differential operators in
`Papers.«arxiv-2110.15913».HypergeometricConnection`.

## Main declarations

* **Jacobi Frobenius solutions near `x = -1`**:
  `jacobiY1Neg`, `jacobiY2ZeroNeg`, `jacobiY2Neg`, together with `_def`, `_apply`, `_zero`,
  `_of_ne_zero`, `jacobiY2Neg_eq_two_cpow_mul_hgW20`, and the digamma series expansion
  `jacobiY2ZeroNeg_eq_tsum_digamma`.
* **Jacobi Frobenius solutions near `x = +1` and endpoint reflections**:
  `jacobiY1Pos`, `jacobiY2ZeroPos`, `jacobiY2Pos`, together with `_def`, `_apply`, `_zero`,
  `_of_ne_zero`, reflection identities `jacobiY1Pos_eq_jacobiY1Neg`,
  `jacobiY2ZeroPos_eq_jacobiY2ZeroNeg`, `jacobiY2Pos_eq_jacobiY2Neg`, and
  `jacobiY2ZeroPos_eq_tsum_digamma`.
* **Smoothness, differential equations, Wronskians, and linear independence on `(-1, 1)`**:
  `contDiffOn_jacobiY1Neg`, `contDiffOn_jacobiY2ZeroNeg`, `contDiffOn_jacobiY2Neg`,
  `contDiffOn_jacobiY1Pos`, `contDiffOn_jacobiY2ZeroPos`, `contDiffOn_jacobiY2Pos`,
  `jacobiDiffExpr_jacobiY1Neg`, `jacobiDiffExpr_jacobiY2ZeroNeg`, `jacobiDiffExpr_jacobiY2Neg`,
  `jacobiDiffExpr_jacobiY1Pos`, `jacobiDiffExpr_jacobiY2ZeroPos`, `jacobiDiffExpr_jacobiY2Pos`,
  `wronskian_jacobiY1Neg_jacobiY2Neg`, `wronskian_jacobiY1Neg_jacobiY2ZeroNeg`,
  `wronskian_jacobiY1Pos_jacobiY2Pos`, `wronskian_jacobiY1Pos_jacobiY2ZeroPos`,
  `linearIndependent_jacobiY1Neg_jacobiY2Neg`, `linearIndependent_jacobiY1Neg_jacobiY2ZeroNeg`,
  `linearIndependent_jacobiY1Neg_jacobiY2Neg_of_zero_or_not_int`,
  `linearIndependent_jacobiY1Pos_jacobiY2Pos`, `linearIndependent_jacobiY1Pos_jacobiY2ZeroPos`,
  `linearIndependent_jacobiY1Pos_jacobiY2Pos_of_zero_or_not_int`.

## Source correspondence

* `main.tex`, Appendix A (`\lb{sA}`, lines 1421–1487):
  - `(A.13)`–`(A.15)`, `(1442)`–`(1444)`: `jacobiY1Neg`, `jacobiY2ZeroNeg`, `jacobiY2Neg`,
    `jacobiY2ZeroNeg_eq_tsum_digamma`, smoothness, Jacobi ODE satisfaction, Abel Wronskians, and
    linear independence on `Set.Ioo (-1) 1`.
  - `(A.22)`–`(A.24)`, `(1484)`: `jacobiY1Pos`, `jacobiY2ZeroPos`, `jacobiY2Pos`,
    `jacobiY2ZeroPos_eq_tsum_digamma`, endpoint reflection identities, smoothness, Jacobi ODE
    satisfaction, Abel Wronskians, and linear independence on `Set.Ioo (-1) 1`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Jacobi Frobenius Solutions near `x = -1` and `x = +1` -/

/-- First Jacobi Frobenius solution near `x = -1`:
`y_{1,α,β,-1}(z, x) = ₂F₁(a_{α,β,σ}, a_{α,β,-σ}; 1 + β; (1 + x) / 2)`. -/
def jacobiY1Neg (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  hgW10 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
    (1 + (β : ℂ)) ((1 + x) / 2)

/-- Definitional expansion of `jacobiY1Neg`. -/
theorem jacobiY1Neg_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY1Neg α β z x =
      ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))
        (((1 + x) / 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem jacobiY1Neg_apply (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY1Neg α β z x =
      ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))
        (((1 + x) / 2 : ℝ) : ℂ) := rfl

/-- Logarithmic second Jacobi Frobenius solution near `x = -1` for `β = 0`:
`y_{2,α,0,-1}(z, x) = w_{2,0}^{ln}(a_{α,0,σ}, a_{α,0,-σ}; (1 + x) / 2)`. -/
def jacobiY2ZeroNeg (α : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z)) (jacobiParamA α 0 (-jacobiSigma α 0 z))
    ((1 + x) / 2)

/-- Definitional expansion of `jacobiY2ZeroNeg`. -/
theorem jacobiY2ZeroNeg_def (α : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2ZeroNeg α z x =
      hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z)) (jacobiParamA α 0 (-jacobiSigma α 0 z))
        ((1 + x) / 2) := rfl

@[simp, grind =]
theorem jacobiY2ZeroNeg_apply (α : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2ZeroNeg α z x =
      hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z)) (jacobiParamA α 0 (-jacobiSigma α 0 z))
        ((1 + x) / 2) := rfl

/-- Second Jacobi Frobenius solution near `x = -1` (power-series branch for `β ≠ 0`, unified at
`β = 0` with the logarithmic Frobenius solution `jacobiY2ZeroNeg`). -/
def jacobiY2Neg (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if β = 0 then jacobiY2ZeroNeg α z x
  else ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
    ordinaryHypergeometric (jacobiParamA α (-β) (jacobiSigma α β z))
      (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ)) (((1 + x) / 2 : ℝ) : ℂ)

/-- Definitional expansion of `jacobiY2Neg`. -/
theorem jacobiY2Neg_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Neg α β z x =
      if β = 0 then jacobiY2ZeroNeg α z x
      else ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        ordinaryHypergeometric (jacobiParamA α (-β) (jacobiSigma α β z))
          (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ))
          (((1 + x) / 2 : ℝ) : ℂ) := rfl

/-- At `β = 0`, `jacobiY2Neg α 0 z x` equals `jacobiY2ZeroNeg α z x`. -/
@[simp, grind =]
theorem jacobiY2Neg_zero (α : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Neg α 0 z x = jacobiY2ZeroNeg α z x :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Pointwise evaluation of `jacobiY2Neg` when `β ≠ 0`. -/
@[simp]
theorem jacobiY2Neg_of_ne_zero {α β : ℝ} (hβ : β ≠ 0) (z : ℂ) (x : ℝ) :
    jacobiY2Neg α β z x =
      ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        ordinaryHypergeometric (jacobiParamA α (-β) (jacobiSigma α β z))
          (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ))
          (((1 + x) / 2 : ℝ) : ℂ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hβ

/-- Relation `(1 + x)^{-β} ₂F₁(...) = 2^{-β} w_{2,0}((1 + x) / 2)` for `β ≠ 0` and `-1 < x`. -/
theorem jacobiY2Neg_eq_two_cpow_mul_hgW20 {α β : ℝ} (hβ : β ≠ 0) (z : ℂ) {x : ℝ} (hx : -1 < x) :
    jacobiY2Neg α β z x =
      (2 : ℂ) ^ (-(β : ℂ)) *
        hgW20 (jacobiParamA α β (jacobiSigma α β z))
          (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2) := by
  rw [jacobiY2Neg_of_ne_zero hβ, hgW20_apply]
  have hpow : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
      (2 : ℂ) ^ (-(β : ℂ)) * (((1 + x) / 2 : ℝ) : ℂ) ^ (-(β : ℂ)) := by
    have hsplit : (1 + x : ℝ) = 2 * ((1 + x) / 2) := by ring
    conv_lhs => rw [hsplit, ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by linarith)]
    norm_num
  have ha1 : jacobiParamA α β (jacobiSigma α β z) - (1 + (β : ℂ)) + 1 =
      jacobiParamA α (-β) (jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  have ha2 : jacobiParamA α β (-jacobiSigma α β z) - (1 + (β : ℂ)) + 1 =
      jacobiParamA α (-β) (-jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  have hc : (2 : ℂ) - (1 + (β : ℂ)) = 1 - (β : ℂ) := by ring
  have h1c : (1 : ℂ) - (1 + (β : ℂ)) = -(β : ℂ) := by ring
  rw [hpow, h1c, hc, ha1, ha2]; ring

/-- First Jacobi Frobenius solution near `x = +1`:
`y_{1,α,β,+1}(z, x) = ₂F₁(a_{α,β,σ}, a_{α,β,-σ}; 1 + α; (1 - x) / 2)`. -/
def jacobiY1Pos (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  hgW10 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
    (1 + (α : ℂ)) ((1 - x) / 2)

/-- Definitional expansion of `jacobiY1Pos`. -/
theorem jacobiY1Pos_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY1Pos α β z x =
      ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (α : ℂ))
        (((1 - x) / 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem jacobiY1Pos_apply (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY1Pos α β z x =
      ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (α : ℂ))
        (((1 - x) / 2 : ℝ) : ℂ) := rfl

/-- Logarithmic second Jacobi Frobenius solution near `x = +1` for `α = 0`:
`y_{2,0,β,+1}(z, x) = w_{2,0}^{ln}(a_{0,β,σ}, a_{0,β,-σ}; (1 - x) / 2)`. -/
def jacobiY2ZeroPos (β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  hgW20Ln (jacobiParamA 0 β (jacobiSigma 0 β z)) (jacobiParamA 0 β (-jacobiSigma 0 β z))
    ((1 - x) / 2)

/-- Definitional expansion of `jacobiY2ZeroPos`. -/
theorem jacobiY2ZeroPos_def (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2ZeroPos β z x =
      hgW20Ln (jacobiParamA 0 β (jacobiSigma 0 β z)) (jacobiParamA 0 β (-jacobiSigma 0 β z))
        ((1 - x) / 2) := rfl

@[simp, grind =]
theorem jacobiY2ZeroPos_apply (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2ZeroPos β z x =
      hgW20Ln (jacobiParamA 0 β (jacobiSigma 0 β z)) (jacobiParamA 0 β (-jacobiSigma 0 β z))
        ((1 - x) / 2) := rfl

/-- Second Jacobi Frobenius solution near `x = +1` (power-series branch for `α ≠ 0`, unified at
`α = 0` with the logarithmic Frobenius solution `jacobiY2ZeroPos`). -/
def jacobiY2Pos (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if α = 0 then jacobiY2ZeroPos β z x
  else ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
    ordinaryHypergeometric (jacobiParamA (-α) β (jacobiSigma α β z))
      (jacobiParamA (-α) β (-jacobiSigma α β z)) (1 - (α : ℂ)) (((1 - x) / 2 : ℝ) : ℂ)

/-- Definitional expansion of `jacobiY2Pos`. -/
theorem jacobiY2Pos_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Pos α β z x =
      if α = 0 then jacobiY2ZeroPos β z x
      else ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ordinaryHypergeometric (jacobiParamA (-α) β (jacobiSigma α β z))
          (jacobiParamA (-α) β (-jacobiSigma α β z)) (1 - (α : ℂ))
          (((1 - x) / 2 : ℝ) : ℂ) := rfl

/-- At `α = 0`, `jacobiY2Pos 0 β z x` equals `jacobiY2ZeroPos β z x`. -/
@[simp, grind =]
theorem jacobiY2Pos_zero (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Pos 0 β z x = jacobiY2ZeroPos β z x :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Pointwise evaluation of `jacobiY2Pos` when `α ≠ 0`. -/
@[simp]
theorem jacobiY2Pos_of_ne_zero {α β : ℝ} (hα : α ≠ 0) (z : ℂ) (x : ℝ) :
    jacobiY2Pos α β z x =
      ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ordinaryHypergeometric (jacobiParamA (-α) β (jacobiSigma α β z))
          (jacobiParamA (-α) β (-jacobiSigma α β z)) (1 - (α : ℂ))
          (((1 - x) / 2 : ℝ) : ℂ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Endpoint reflection `y_{1,α,β,+1}(z, x) = y_{1,β,α,-1}(z, -x)`. -/
theorem jacobiY1Pos_eq_jacobiY1Neg (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY1Pos α β z x = jacobiY1Neg β α z (-x) := by
  simp only [jacobiY1Pos_apply, jacobiY1Neg_apply, jacobiParamA_apply, jacobiSigma_apply]
  rw [show (1 + β + α : ℝ) = 1 + α + β by ring, show (1 - x : ℝ) = 1 + (-x) by ring]
  congr 2 <;> push_cast <;> ring

/-- Endpoint reflection `y_{2,0,β,+1}(z, x) = y_{2,β,0,-1}(z, -x)`. -/
theorem jacobiY2ZeroPos_eq_jacobiY2ZeroNeg (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2ZeroPos β z x = jacobiY2ZeroNeg β z (-x) := by
  simp only [jacobiY2ZeroPos_apply, jacobiY2ZeroNeg_apply, jacobiParamA_apply, jacobiSigma_apply]
  rw [show (1 + 0 + β : ℝ) = 1 + β + 0 by ring, show (1 - x : ℝ) = 1 + (-x) by ring]
  congr 2 <;> push_cast <;> ring

/-- Endpoint reflection `y_{2,α,β,+1}(z, x) = y_{2,β,α,-1}(z, -x)`. -/
theorem jacobiY2Pos_eq_jacobiY2Neg (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Pos α β z x = jacobiY2Neg β α z (-x) := by
  by_cases hα : α = 0
  · subst hα
    rw [jacobiY2Pos_zero, jacobiY2Neg_zero, jacobiY2ZeroPos_eq_jacobiY2ZeroNeg]
  · rw [jacobiY2Pos_of_ne_zero hα, jacobiY2Neg_of_ne_zero hα]
    simp only [jacobiParamA_apply, jacobiSigma_apply]
    rw [show (1 + α + β : ℝ) = 1 + β + α by ring, show (1 - x : ℝ) = 1 + (-x) by ring]
    congr 3 <;> push_cast <;> ring

/-- Digamma series expansion of `jacobiY2ZeroNeg α z x` when neither `a_{α,0,σ}` nor
`a_{α,0,-σ}` is a nonpositive integer. -/
theorem jacobiY2ZeroNeg_eq_tsum_digamma {α : ℝ} {z : ℂ}
    (hp : ∀ m : ℕ, jacobiParamA α 0 (jacobiSigma α 0 z) ≠ -(m : ℂ))
    (hm : ∀ m : ℕ, jacobiParamA α 0 (-jacobiSigma α 0 z) ≠ -(m : ℂ)) (x : ℝ) :
    jacobiY2ZeroNeg α z x =
      ordinaryHypergeometric (jacobiParamA α 0 (jacobiSigma α 0 z))
          (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1 (((1 + x) / 2 : ℝ) : ℂ) *
          Real.log ((1 + x) / 2) +
        ∑' n : ℕ,
          (ascPochhammer ℂ (n + 1)).eval (jacobiParamA α 0 (jacobiSigma α 0 z)) *
            (ascPochhammer ℂ (n + 1)).eval (jacobiParamA α 0 (-jacobiSigma α 0 z)) /
            ((2 : ℂ) ^ (n + 1) * (((n + 1)! : ℂ) ^ 2)) * ((1 + x : ℝ) : ℂ) ^ (n + 1) *
            (Complex.digamma (jacobiParamA α 0 (jacobiSigma α 0 z) + (n + 1 : ℕ)) -
              Complex.digamma (jacobiParamA α 0 (jacobiSigma α 0 z)) +
              Complex.digamma (jacobiParamA α 0 (-jacobiSigma α 0 z) + (n + 1 : ℕ)) -
              Complex.digamma (jacobiParamA α 0 (-jacobiSigma α 0 z)) -
              2 * Complex.digamma ((n + 1 : ℕ) + 1) -
              2 * (Real.eulerMascheroniConstant : ℂ)) := by
  rw [jacobiY2ZeroNeg_apply, hgW20Ln_eq_tsum_digamma hp hm]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hpow : (((1 + x) / 2 : ℝ) : ℂ) ^ (n + 1) =
      ((1 + x : ℝ) : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1) := by
    push_cast; rw [div_pow]
  rw [hpow]; ring

/-- Digamma series expansion of `jacobiY2ZeroPos β z x` when neither `a_{0,β,σ}` nor
`a_{0,β,-σ}` is a nonpositive integer. -/
theorem jacobiY2ZeroPos_eq_tsum_digamma {β : ℝ} {z : ℂ}
    (hp : ∀ m : ℕ, jacobiParamA 0 β (jacobiSigma 0 β z) ≠ -(m : ℂ))
    (hm : ∀ m : ℕ, jacobiParamA 0 β (-jacobiSigma 0 β z) ≠ -(m : ℂ)) (x : ℝ) :
    jacobiY2ZeroPos β z x =
      ordinaryHypergeometric (jacobiParamA 0 β (jacobiSigma 0 β z))
          (jacobiParamA 0 β (-jacobiSigma 0 β z)) 1 (((1 - x) / 2 : ℝ) : ℂ) *
          Real.log ((1 - x) / 2) +
        ∑' n : ℕ,
          (ascPochhammer ℂ (n + 1)).eval (jacobiParamA 0 β (jacobiSigma 0 β z)) *
            (ascPochhammer ℂ (n + 1)).eval (jacobiParamA 0 β (-jacobiSigma 0 β z)) /
            ((2 : ℂ) ^ (n + 1) * (((n + 1)! : ℂ) ^ 2)) * ((1 - x : ℝ) : ℂ) ^ (n + 1) *
            (Complex.digamma (jacobiParamA 0 β (jacobiSigma 0 β z) + (n + 1 : ℕ)) -
              Complex.digamma (jacobiParamA 0 β (jacobiSigma 0 β z)) +
              Complex.digamma (jacobiParamA 0 β (-jacobiSigma 0 β z) + (n + 1 : ℕ)) -
              Complex.digamma (jacobiParamA 0 β (-jacobiSigma 0 β z)) -
              2 * Complex.digamma ((n + 1 : ℕ) + 1) -
              2 * (Real.eulerMascheroniConstant : ℂ)) := by
  have hp' : ∀ m : ℕ, jacobiParamA β 0 (jacobiSigma β 0 z) ≠ -(m : ℂ) := fun m ↦ by
    simpa [jacobiParamA_apply, jacobiSigma_apply, add_comm] using hp m
  have hm' : ∀ m : ℕ, jacobiParamA β 0 (-jacobiSigma β 0 z) ≠ -(m : ℂ) := fun m ↦ by
    simpa [jacobiParamA_apply, jacobiSigma_apply, add_comm] using hm m
  rw [jacobiY2ZeroPos_eq_jacobiY2ZeroNeg, jacobiY2ZeroNeg_eq_tsum_digamma hp' hm' (-x)]
  have h1x : (1 + -x : ℝ) = 1 - x := by ring
  have hsig : jacobiSigma β 0 z = jacobiSigma 0 β z := by
    simp only [jacobiSigma_apply]; rw [show (1 + β + 0 : ℝ) = 1 + 0 + β by ring]
  have ha_p : jacobiParamA β 0 (jacobiSigma β 0 z) = jacobiParamA 0 β (jacobiSigma 0 β z) := by
    simp only [jacobiParamA_apply, hsig]; ring
  have ha_m : jacobiParamA β 0 (-jacobiSigma β 0 z) =
      jacobiParamA 0 β (-jacobiSigma 0 β z) := by
    simp only [jacobiParamA_apply, hsig]; ring
  simp only [h1x, ha_p, ha_m]

/-- The affine map `x ↦ (1 + x) / 2` sends `(-1, 1)` into `(0, 1)`. -/
lemma mapsTo_half_one_add :
    MapsTo (fun x : ℝ ↦ (1 + x) / 2) (Set.Ioo (-1) 1) (Set.Ioo 0 1) :=
  fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Negation `x ↦ -x` preserves the open interval `(-1, 1)`. -/
lemma mapsTo_neg_Ioo :
    MapsTo (fun x : ℝ ↦ -x) (Set.Ioo (-1 : ℝ) 1) (Set.Ioo (-1) 1) :=
  fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Reflection identity `τ_{α,β}(y(-·))(x) = τ_{β,α}(y)(-x)` for `jacobiDiffExpr`. -/
lemma jacobiDiffExpr_comp_neg (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ y (-t)) x = jacobiDiffExpr β α y (-x) := by
  have hd1 : deriv (fun t : ℝ ↦ y (-t)) = fun t ↦ -deriv y (-t) :=
    funext fun t ↦ deriv_comp_neg y t
  have hd2 : deriv (deriv (fun t : ℝ ↦ y (-t))) x = deriv (deriv y) (-x) := by
    rw [hd1, show (fun t : ℝ ↦ -deriv y (-t)) = -fun t ↦ deriv y (-t) from rfl, deriv.neg,
      deriv_comp_neg (deriv y) x, neg_neg]
  rw [jacobiDiffExpr_apply, jacobiDiffExpr_apply, hd2, congrFun hd1 x]
  push_cast; ring

/-- `jacobiY1Neg α β z` is `C^∞` on `(-1, 1)` for all `α, β : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY1Neg (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY1Neg α β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_hgW10 _ _ _).comp (((contDiff_const.add contDiff_id).div_const 2).contDiffOn)
    mapsTo_half_one_add

/-- `jacobiY2ZeroNeg α z` is `C^∞` on `(-1, 1)` for all `α : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY2ZeroNeg α z) (Set.Ioo (-1) 1) :=
  (contDiffOn_hgW20Ln _ _).comp (((contDiff_const.add contDiff_id).div_const 2).contDiffOn)
    mapsTo_half_one_add

/-- `jacobiY2Neg α β z` is `C^∞` on `(-1, 1)` for all `α, β : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY2Neg (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY2Neg α β z) (Set.Ioo (-1) 1) := by
  by_cases hβ : β = 0
  · subst hβ
    simpa [funext (jacobiY2Neg_zero α z)] using contDiffOn_jacobiY2ZeroNeg α z
  · have hcon : EqOn (jacobiY2Neg α β z) (fun x ↦ (2 : ℂ) ^ (-(β : ℂ)) *
        hgW20 (jacobiParamA α β (jacobiSigma α β z))
          (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2))
        (Set.Ioo (-1) 1) := fun _ hx ↦ jacobiY2Neg_eq_two_cpow_mul_hgW20 hβ z hx.1
    exact (contDiffOn_const.mul ((contDiffOn_hgW20 _ _ _).comp
      (((contDiff_const.add contDiff_id).div_const 2).contDiffOn) mapsTo_half_one_add)).congr
      hcon

/-- `jacobiY1Pos α β z` is `C^∞` on `(-1, 1)` for all `α, β : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY1Pos (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY1Pos α β z) (Set.Ioo (-1) 1) := by
  rw [funext (jacobiY1Pos_eq_jacobiY1Neg α β z)]
  exact (contDiffOn_jacobiY1Neg β α z).comp contDiff_neg.contDiffOn mapsTo_neg_Ioo

/-- `jacobiY2ZeroPos β z` is `C^∞` on `(-1, 1)` for all `β : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY2ZeroPos β z) (Set.Ioo (-1) 1) := by
  rw [funext (jacobiY2ZeroPos_eq_jacobiY2ZeroNeg β z)]
  exact (contDiffOn_jacobiY2ZeroNeg β z).comp contDiff_neg.contDiffOn mapsTo_neg_Ioo

/-- `jacobiY2Pos α β z` is `C^∞` on `(-1, 1)` for all `α, β : ℝ` and `z : ℂ`. -/
theorem contDiffOn_jacobiY2Pos (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiY2Pos α β z) (Set.Ioo (-1) 1) := by
  rw [funext (jacobiY2Pos_eq_jacobiY2Neg α β z)]
  exact (contDiffOn_jacobiY2Neg β α z).comp contDiff_neg.contDiffOn mapsTo_neg_Ioo

/-- `jacobiY1Neg α β z` solves `τ_{α,β} y = z y` on `(-1, 1)` whenever `1 + β + n ≠ 0`
for all `n : ℕ`. -/
theorem jacobiDiffExpr_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : ∀ n : ℕ, (1 + β : ℝ) + n ≠ 0)
    (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiY1Neg α β z) x = z * jacobiY1Neg α β z x := by
  have hfun : jacobiY1Neg α β z = fun t ↦ hgW10 (jacobiParamA α β (jacobiSigma α β z))
      (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + t) / 2) := rfl
  rw [hfun, jacobiDiffExpr_eq_mul_iff_hypergeomDiffOp]
  refine hypergeomDiffOp_hgW10 _ _ (fun n ↦ ?_) (mapsTo_half_one_add hx)
  exact_mod_cast hβ n

/-- `jacobiY2ZeroNeg α z` solves `τ_{α,0} y = z y` on `(-1, 1)` for all `α : ℝ` and `z : ℂ`. -/
theorem jacobiDiffExpr_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α 0 (jacobiY2ZeroNeg α z) x = z * jacobiY2ZeroNeg α z x := by
  have hfun : jacobiY2ZeroNeg α z = fun t ↦ hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z)) ((1 + t) / 2) := rfl
  rw [hfun, jacobiDiffExpr_eq_mul_iff_hypergeomDiffOp]
  simpa using hypergeomDiffOp_hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
    (jacobiParamA α 0 (-jacobiSigma α 0 z)) (mapsTo_half_one_add hx)

/-- `jacobiY2Neg α β z` solves `τ_{α,β} y = z y` on `(-1, 1)` whenever `β = 0` or `1 - β + n ≠ 0`
for all `n : ℕ`. -/
theorem jacobiDiffExpr_jacobiY2Neg (α : ℝ) {β : ℝ}
    (hβ : β = 0 ∨ ∀ n : ℕ, (1 - β : ℝ) + n ≠ 0) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiY2Neg α β z) x = z * jacobiY2Neg α β z x := by
  rcases hβ with rfl | hβn
  · simpa [funext (jacobiY2Neg_zero α z)] using jacobiDiffExpr_jacobiY2ZeroNeg α z hx
  · by_cases hne : β = 0
    · subst hne
      simpa [funext (jacobiY2Neg_zero α z)] using jacobiDiffExpr_jacobiY2ZeroNeg α z hx
    · have hev : jacobiY2Neg α β z =ᶠ[𝓝 x] fun t ↦ (2 : ℂ) ^ (-(β : ℂ)) *
          hgW20 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + t) / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using
          jacobiY2Neg_eq_two_cpow_mul_hgW20 hne z ht.1
      have hd1 : deriv (jacobiY2Neg α β z) =ᶠ[𝓝 x] fun t ↦ (2 : ℂ) ^ (-(β : ℂ)) *
          deriv (fun s ↦ hgW20 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + s) / 2)) t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        have hev_t : jacobiY2Neg α β z =ᶠ[𝓝 t] fun s ↦ (2 : ℂ) ^ (-(β : ℂ)) *
            hgW20 (jacobiParamA α β (jacobiSigma α β z))
              (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + s) / 2) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using
            jacobiY2Neg_eq_two_cpow_mul_hgW20 hne z hs.1
        rw [hev_t.deriv_eq, deriv_const_mul_field]
      rw [jacobiDiffExpr_apply, hd1.deriv_eq, deriv_const_mul_field, hev.deriv_eq,
        deriv_const_mul_field, jacobiY2Neg_eq_two_cpow_mul_hgW20 hne z hx.1]
      have hode : jacobiDiffExpr α β
          (fun s ↦ hgW20 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + s) / 2)) x =
          z * hgW20 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2) := by
        rw [jacobiDiffExpr_eq_mul_iff_hypergeomDiffOp]
        refine hypergeomDiffOp_hgW20 (jacobiParamA α β (jacobiSigma α β z))
          (jacobiParamA α β (-jacobiSigma α β z)) (c := 1 + (β : ℂ)) (fun n ↦ ?_)
          (mapsTo_half_one_add hx)
        have hcast : (2 : ℂ) - (1 + (β : ℂ)) + n = (((1 - β : ℝ) + n : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast]
        exact_mod_cast hβn n
      rw [jacobiDiffExpr_apply] at hode
      linear_combination (2 : ℂ) ^ (-(β : ℂ)) * hode

/-- `jacobiY1Pos α β z` solves `τ_{α,β} y = z y` on `(-1, 1)` whenever `1 + α + n ≠ 0`
for all `n : ℕ`. -/
theorem jacobiDiffExpr_jacobiY1Pos {α : ℝ} (hα : ∀ n : ℕ, (1 + α : ℝ) + n ≠ 0) (β : ℝ)
    (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiY1Pos α β z) x = z * jacobiY1Pos α β z x := by
  rw [funext (jacobiY1Pos_eq_jacobiY1Neg α β z), jacobiDiffExpr_comp_neg]
  exact jacobiDiffExpr_jacobiY1Neg β hα z (mapsTo_neg_Ioo hx)

/-- `jacobiY2ZeroPos β z` solves `τ_{0,β} y = z y` on `(-1, 1)` for all `β : ℝ` and `z : ℂ`. -/
theorem jacobiDiffExpr_jacobiY2ZeroPos (β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr 0 β (jacobiY2ZeroPos β z) x = z * jacobiY2ZeroPos β z x := by
  rw [funext (jacobiY2ZeroPos_eq_jacobiY2ZeroNeg β z), jacobiDiffExpr_comp_neg]
  exact jacobiDiffExpr_jacobiY2ZeroNeg β z (mapsTo_neg_Ioo hx)

/-- `jacobiY2Pos α β z` solves `τ_{α,β} y = z y` on `(-1, 1)` whenever `α = 0` or `1 - α + n ≠ 0`
for all `n : ℕ`. -/
theorem jacobiDiffExpr_jacobiY2Pos {α : ℝ}
    (hα : α = 0 ∨ ∀ n : ℕ, (1 - α : ℝ) + n ≠ 0) (β : ℝ) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiY2Pos α β z) x = z * jacobiY2Pos α β z x := by
  rw [funext (jacobiY2Pos_eq_jacobiY2Neg α β z), jacobiDiffExpr_comp_neg]
  exact jacobiDiffExpr_jacobiY2Neg β hα z (mapsTo_neg_Ioo hx)

private lemma deriv_comp_half_one_add (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t : ℝ ↦ f ((1 + t) / 2)) x = (1 / 2 : ℂ) * deriv f ((1 + x) / 2) := by
  have hrew : (fun t : ℝ ↦ f ((1 + t) / 2)) = fun t ↦ f ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)) := by
    ext t; congr 1; ring
  rw [hrew]
  by_cases hf : DifferentiableAt ℝ f ((1 / 2 : ℝ) * x + (1 / 2 : ℝ))
  · have hd : HasDerivAt (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)))
        ((1 / 2 : ℝ) • deriv f ((1 / 2 : ℝ) * x + (1 / 2 : ℝ))) x :=
      hf.hasDerivAt.scomp x (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).add_const (1 / 2)
        |>.congr_deriv (by ring))
    rw [Complex.real_smul] at hd
    rw [hd.deriv]; push_cast; congr 2; ring
  · have hnf : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t + (1 / 2 : ℝ))) x :=
      fun hg ↦ by
        have hg' : DifferentiableAt ℝ (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)))
            (2 * ((1 / 2 : ℝ) * x + 1 / 2) - 1) := by
          rwa [show 2 * ((1 / 2 : ℝ) * x + 1 / 2) - 1 = x by ring]
        have hcomp : DifferentiableAt ℝ f ((1 / 2 : ℝ) * x + 1 / 2) :=
          (hg'.comp ((1 / 2 : ℝ) * x + 1 / 2)
            ((differentiableAt_id.const_mul 2).sub_const 1)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by
              dsimp only [Function.comp_apply, id_eq]; congr 1; ring)
        exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hnf,
      show (1 + x) / 2 = (1 / 2 : ℝ) * x + 1 / 2 by ring,
      deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Closed-form weighted Wronskian of `jacobiY1Neg α β z` and `jacobiY2Neg α β z` on `(-1, 1)`
when `β ≠ 0`, `1 + β + n ≠ 0`, and `1 - β + n ≠ 0` for all `n : ℕ`. -/
theorem wronskian_jacobiY1Neg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ1 : ∀ n : ℕ, (1 + β : ℝ) + n ≠ 0) (hβ2 : ∀ n : ℕ, (1 - β : ℝ) + n ≠ 0) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
      (jacobiY1Neg α β z x * deriv (jacobiY2Neg α β z) x -
        deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x) =
      -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) := by
  have hc1 : ∀ n : ℕ, 1 + (β : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hβ1 n
  have hc2 : ∀ n : ℕ, 2 - (1 + (β : ℂ)) + n ≠ 0 := fun n ↦ by
    have hcast : (2 : ℂ) - (1 + (β : ℂ)) + n = (((1 - β : ℝ) + n : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]; exact_mod_cast hβ2 n
  have hW := wronskian_hgW10_hgW20 (jacobiParamA α β (jacobiSigma α β z))
    (jacobiParamA α β (-jacobiSigma α β z)) hc1 hc2 (mapsTo_half_one_add hx)
  have hev : jacobiY2Neg α β z =ᶠ[𝓝 x] fun t ↦ (2 : ℂ) ^ (-(β : ℂ)) *
      hgW20 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
        (1 + (β : ℂ)) ((1 + t) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using
      jacobiY2Neg_eq_two_cpow_mul_hgW20 hβ0 z ht.1
  have hd2 : deriv (jacobiY2Neg α β z) x = (2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
      deriv (hgW20 (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2) := by
    rw [hev.deriv_eq, deriv_const_mul_field, deriv_comp_half_one_add]; ring
  have hd1 : deriv (jacobiY1Neg α β z) x = (1 / 2 : ℂ) *
      deriv (hgW10 (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2) :=
    deriv_comp_half_one_add _ x
  have hy2 : jacobiY2Neg α β z x = (2 : ℂ) ^ (-(β : ℂ)) *
      hgW20 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
        (1 + (β : ℂ)) ((1 + x) / 2) := hev.self_of_nhds
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  have hpow1 : (((1 - (1 + x) / 2 : ℝ) : ℂ) ^ (jacobiParamA α β (jacobiSigma α β z) +
      jacobiParamA α β (-jacobiSigma α β z) - (1 + (β : ℂ)) + 1)) =
      (2 : ℂ) ^ (-((α : ℂ) + 1)) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) := by
    rw [jacobiParamA_add_neg, show (1 + (α : ℂ) + (β : ℂ) - (1 + (β : ℂ)) + 1 : ℂ) =
        (α : ℂ) + 1 by ring,
      show (1 - (1 + x) / 2 : ℝ) = 2⁻¹ * (1 - x) by ring, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) h1x, ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (by norm_num), ← Complex.cpow_neg]
    push_cast; rfl
  have hpow2 : (((1 + x) / 2 : ℝ) : ℂ) ^ (1 + (β : ℂ)) =
      (2 : ℂ) ^ (-((β : ℂ) + 1)) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [show (1 + x) / 2 = 2⁻¹ * (1 + x) by ring, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) hx1, ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (by norm_num), ← Complex.cpow_neg, add_comm (1 : ℂ)]
    push_cast; rfl
  have h2α : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have h2β : (2 : ℂ) ^ ((β : ℂ) + 1) * (2 : ℂ) ^ (-((β : ℂ) + 1)) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have h2nβ : (2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ ((β : ℂ) + 1) = 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, show -(β : ℂ) + ((β : ℂ) + 1) = 1 by ring,
      Complex.cpow_one]
  rw [hpow1, hpow2] at hW
  rw [hd2, hd1, hy2, jacobiY1Neg_def]
  have hsub : (1 : ℂ) - (1 + (β : ℂ)) = -(β : ℂ) := by ring
  rw [hsub] at hW
  set D := hgW10 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ)) ((1 + x) / 2) *
    deriv (hgW20 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ))) ((1 + x) / 2) -
    deriv (hgW10 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ))) ((1 + x) / 2) *
    hgW20 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ)) ((1 + x) / 2)
  have hD : (2 : ℂ) ^ (-((β : ℂ) + 1)) * (2 : ℂ) ^ (-((α : ℂ) + 1)) *
      (((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D) =
      -(β : ℂ) := by
    linear_combination hW
  have hD_mul : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ ((β : ℂ) + 1) *
      ((2 : ℂ) ^ (-((β : ℂ) + 1)) * (2 : ℂ) ^ (-((α : ℂ) + 1))) = 1 := by
    calc _ = ((2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1))) *
          ((2 : ℂ) ^ ((β : ℂ) + 1) * (2 : ℂ) ^ (-((β : ℂ) + 1))) := by ring
      _ = 1 * 1 := by rw [h2α, h2β]
      _ = 1 := one_mul 1
  have hD2 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D =
      (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ ((β : ℂ) + 1) * (-(β : ℂ)) := by
    calc _ = (((2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ ((β : ℂ) + 1)) *
            ((2 : ℂ) ^ (-((β : ℂ) + 1)) * (2 : ℂ) ^ (-((α : ℂ) + 1)))) *
          (((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D) := by
          rw [hD_mul, one_mul]
      _ = (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ ((β : ℂ) + 1) *
            ((2 : ℂ) ^ (-((β : ℂ) + 1)) * (2 : ℂ) ^ (-((α : ℂ) + 1)) *
              (((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D)) := by
          ring
      _ = _ := by rw [hD]
  have hLHS : ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
      (hgW10 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
          (1 + (β : ℂ)) ((1 + x) / 2) *
        ((2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
          deriv (hgW20 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2)) -
        (1 / 2 : ℂ) *
          deriv (hgW10 (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2) *
          ((2 : ℂ) ^ (-(β : ℂ)) *
            hgW20 (jacobiParamA α β (jacobiSigma α β z))
              (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2))) =
      (2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
        (((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D) := by
    dsimp only [D]; ring
  calc ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
        (ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
            (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) (((1 + x) / 2 : ℝ) : ℂ) *
          ((2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
            deriv (hgW20 (jacobiParamA α β (jacobiSigma α β z))
              (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2)) -
          (1 / 2 : ℂ) *
            deriv (hgW10 (jacobiParamA α β (jacobiSigma α β z))
              (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) ((1 + x) / 2) *
            ((2 : ℂ) ^ (-(β : ℂ)) *
              hgW20 (jacobiParamA α β (jacobiSigma α β z))
                (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2)))
      = (2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
          (((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D) := by
          simpa only [hgW10_apply] using hLHS
    _ = (2 : ℂ) ^ (-(β : ℂ)) * (1 / 2 : ℂ) *
          ((2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ ((β : ℂ) + 1) * (-(β : ℂ))) := by rw [hD2]
    _ = ((2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ ((β : ℂ) + 1)) * (1 / 2 : ℂ) *
          ((-(β : ℂ)) * (2 : ℂ) ^ ((α : ℂ) + 1)) := by ring
    _ = 2 * (1 / 2 : ℂ) * (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) := by rw [h2nβ]
    _ = -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) := by ring

/-- Closed-form weighted Wronskian of `jacobiY1Neg α 0 z` and `jacobiY2ZeroNeg α z` on `(-1, 1)`. -/
theorem wronskian_jacobiY1Neg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) *
      (jacobiY1Neg α 0 z x * deriv (jacobiY2ZeroNeg α z) x -
        deriv (jacobiY1Neg α 0 z) x * jacobiY2ZeroNeg α z x) = (2 : ℂ) ^ ((α : ℂ) + 1) := by
  have hW := wronskian_hgW10_hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
    (jacobiParamA α 0 (-jacobiSigma α 0 z)) (mapsTo_half_one_add hx)
  have hd2 : deriv (jacobiY2ZeroNeg α z) x = (1 / 2 : ℂ) *
      deriv (hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
        (jacobiParamA α 0 (-jacobiSigma α 0 z))) ((1 + x) / 2) :=
    deriv_comp_half_one_add _ x
  have hd1 : deriv (jacobiY1Neg α 0 z) x = (1 / 2 : ℂ) *
      deriv (hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
        (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1) ((1 + x) / 2) := by
    have hfun : jacobiY1Neg α 0 z = fun t ↦ hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
        (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1 ((1 + t) / 2) := by
      ext t; simp [jacobiY1Neg_apply, hgW10_apply]
    rw [hfun, deriv_comp_half_one_add]
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hpow : (((1 - (1 + x) / 2 : ℝ) : ℂ) ^ (jacobiParamA α 0 (jacobiSigma α 0 z) +
      jacobiParamA α 0 (-jacobiSigma α 0 z))) =
      (2 : ℂ) ^ (-((α : ℂ) + 1)) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) := by
    rw [jacobiParamA_add_neg, show (1 + (α : ℂ) + 0 : ℂ) = (α : ℂ) + 1 by ring,
      show (1 - (1 + x) / 2 : ℝ) = 2⁻¹ * (1 - x) by ring, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) h1x, ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (by norm_num), ← Complex.cpow_neg]
    push_cast; rfl
  have h2α : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  rw [hpow] at hW
  rw [hd2, hd1]
  simp only [jacobiY1Neg_def, jacobiY2ZeroNeg_apply, ofReal_zero, add_zero, ← hgW10_apply]
  set D := hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1 ((1 + x) / 2) *
    deriv (hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z))) ((1 + x) / 2) -
    deriv (hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1) ((1 + x) / 2) *
    hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z)) ((1 + x) / 2)
  have hW' : (1 / 2 : ℂ) * (2 : ℂ) ^ (-((α : ℂ) + 1)) *
      (((1 + x : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D) = 1 := by
    have hD_eq : (((1 + x) / 2 : ℝ) : ℂ) *
        ((2 : ℂ) ^ (-((α : ℂ) + 1)) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1)) * D = 1 := hW
    push_cast at hD_eq ⊢
    linear_combination hD_eq
  calc ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) *
        (hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1 ((1 + x) / 2) *
          ((1 / 2 : ℂ) * deriv (hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z))) ((1 + x) / 2)) -
          (1 / 2 : ℂ) * deriv (hgW10 (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1) ((1 + x) / 2) *
          hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z)) ((1 + x) / 2))
      = (2 : ℂ) ^ ((α : ℂ) + 1) * ((1 / 2 : ℂ) * (2 : ℂ) ^ (-((α : ℂ) + 1)) *
          (((1 + x : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D)) := by
          calc _ = ((2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1))) *
                ((1 / 2 : ℂ) * (((1 + x : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * D)) := by
                rw [h2α, one_mul]; dsimp only [D]; ring
            _ = _ := by ring
    _ = (2 : ℂ) ^ ((α : ℂ) + 1) := by rw [hW', mul_one]

/-- Closed-form weighted Wronskian of `jacobiY1Pos α β z` and `jacobiY2Pos α β z` on `(-1, 1)`
when `α ≠ 0`, `1 + α + n ≠ 0`, and `1 - α + n ≠ 0` for all `n : ℕ`. -/
theorem wronskian_jacobiY1Pos_jacobiY2Pos {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : ∀ n : ℕ, (1 + α : ℝ) + n ≠ 0) (hα2 : ∀ n : ℕ, (1 - α : ℝ) + n ≠ 0) (β : ℝ) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
      (jacobiY1Pos α β z x * deriv (jacobiY2Pos α β z) x -
        deriv (jacobiY1Pos α β z) x * jacobiY2Pos α β z x) =
      (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) := by
  have hW := wronskian_jacobiY1Neg_jacobiY2Neg β hα0 hα1 hα2 z (mapsTo_neg_Ioo hx)
  have h1 : jacobiY1Pos α β z = fun t ↦ jacobiY1Neg β α z (-t) :=
    funext (jacobiY1Pos_eq_jacobiY1Neg α β z)
  have h2 : jacobiY2Pos α β z = fun t ↦ jacobiY2Neg β α z (-t) :=
    funext (jacobiY2Pos_eq_jacobiY2Neg α β z)
  rw [h1, h2, deriv_comp_neg, deriv_comp_neg]
  rw [show (1 - -x : ℝ) = 1 + x by ring, show (1 + -x : ℝ) = 1 - x by ring] at hW
  linear_combination -hW

/-- Closed-form weighted Wronskian of `jacobiY1Pos 0 β z` and `jacobiY2ZeroPos β z` on `(-1, 1)`. -/
theorem wronskian_jacobiY1Pos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
      (jacobiY1Pos 0 β z x * deriv (jacobiY2ZeroPos β z) x -
        deriv (jacobiY1Pos 0 β z) x * jacobiY2ZeroPos β z x) = -((2 : ℂ) ^ ((β : ℂ) + 1)) := by
  have hW := wronskian_jacobiY1Neg_jacobiY2ZeroNeg β z (mapsTo_neg_Ioo hx)
  have h1 : jacobiY1Pos 0 β z = fun t ↦ jacobiY1Neg β 0 z (-t) :=
    funext (jacobiY1Pos_eq_jacobiY1Neg 0 β z)
  have h2 : jacobiY2ZeroPos β z = fun t ↦ jacobiY2ZeroNeg β z (-t) :=
    funext (jacobiY2ZeroPos_eq_jacobiY2ZeroNeg β z)
  rw [h1, h2, deriv_comp_neg, deriv_comp_neg]
  rw [show (1 - -x : ℝ) = 1 + x by ring, show (1 + -x : ℝ) = 1 - x by ring] at hW
  linear_combination -hW

/-- Linear independence of `jacobiY1Neg α β z` and `jacobiY2Neg α β z` on `(-1, 1)` when `β ∉ ℤ`. -/
theorem linearIndependent_jacobiY1Neg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : ∀ k : ℤ, β ≠ k)
    (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Neg α β z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2Neg α β z x] := by
  have hli := linearIndependent_hgW10_hgW20 (jacobiParamA α β (jacobiSigma α β z))
    (jacobiParamA α β (-jacobiSigma α β z)) (c := 1 + (β : ℂ))
    (fun k hk ↦ hβ (k - 1) (by
      have hcast : (β : ℂ) = ((k - 1 : ℤ) : ℂ) := by push_cast; linear_combination hk
      exact_mod_cast hcast))
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ 0 (by exact_mod_cast h0)
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hres := hli ![c 0, (2 : ℂ) ^ (-(β : ℂ)) * c 1] (funext fun ⟨ξ, hξ⟩ ↦ ?_)
  · intro i; fin_cases i
    · simpa using hres 0
    · have h1 : (2 : ℂ) ^ (-(β : ℂ)) * c 1 = 0 := hres 1
      exact (mul_eq_zero.mp h1).resolve_left (by simp [Complex.cpow_eq_zero_iff])
  · have h := congrFun hc ⟨2 * ξ - 1, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩⟩
    have h2ξ : (1 + (2 * ξ - 1)) / 2 = ξ := by ring
    have hy2 := jacobiY2Neg_eq_two_cpow_mul_hgW20 (α := α) hβ0 z (x := 2 * ξ - 1)
      (by linarith [hξ.1])
    rw [h2ξ] at hy2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, smul_eq_mul, jacobiY1Neg_apply, hgW10_apply, h2ξ, hy2] at h ⊢
    linear_combination h

/-- Linear independence of `jacobiY1Neg α 0 z` and `jacobiY2ZeroNeg α z` on `(-1, 1)`. -/
theorem linearIndependent_jacobiY1Neg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Neg α 0 z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2ZeroNeg α z x] := by
  have hli := linearIndependent_hgW10_hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
    (jacobiParamA α 0 (-jacobiSigma α 0 z))
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c (funext fun ⟨ξ, hξ⟩ ↦ ?_)
  have h := congrFun hc ⟨2 * ξ - 1, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩⟩
  have h2ξ : (1 + (2 * ξ - 1)) / 2 = ξ := by ring
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, Pi.zero_apply, smul_eq_mul, jacobiY1Neg_apply, jacobiY2ZeroNeg_apply,
    hgW10_apply, ofReal_zero, add_zero, h2ξ] using h

/-- Unified linear independence of `jacobiY1Neg α β z` and `jacobiY2Neg α β z` on `(-1, 1)` when
`β = 0 ∨ β ∉ ℤ`. -/
theorem linearIndependent_jacobiY1Neg_jacobiY2Neg_of_zero_or_not_int (α : ℝ) {β : ℝ}
    (hβ : β = 0 ∨ ∀ k : ℤ, β ≠ k) (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Neg α β z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2Neg α β z x] := by
  rcases hβ with rfl | hβ'
  · simpa [funext (jacobiY2Neg_zero α z)] using linearIndependent_jacobiY1Neg_jacobiY2ZeroNeg α z
  · exact linearIndependent_jacobiY1Neg_jacobiY2Neg α hβ' z

/-- Linear independence of `jacobiY1Pos α β z` and `jacobiY2Pos α β z` on `(-1, 1)` when `α ∉ ℤ`. -/
theorem linearIndependent_jacobiY1Pos_jacobiY2Pos {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (β : ℝ)
    (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Pos α β z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2Pos α β z x] := by
  have hli := linearIndependent_jacobiY1Neg_jacobiY2Neg β hα z
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c (funext fun ⟨t, ht⟩ ↦ ?_)
  have h := congrFun hc ⟨-t, mapsTo_neg_Ioo ht⟩
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, Pi.zero_apply, jacobiY1Pos_eq_jacobiY1Neg, jacobiY2Pos_eq_jacobiY2Neg,
    neg_neg] using h

/-- Linear independence of `jacobiY1Pos 0 β z` and `jacobiY2ZeroPos β z` on `(-1, 1)`. -/
theorem linearIndependent_jacobiY1Pos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Pos 0 β z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2ZeroPos β z x] := by
  have hli := linearIndependent_jacobiY1Neg_jacobiY2ZeroNeg β z
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c (funext fun ⟨t, ht⟩ ↦ ?_)
  have h := congrFun hc ⟨-t, mapsTo_neg_Ioo ht⟩
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, Pi.zero_apply, jacobiY1Pos_eq_jacobiY1Neg,
    jacobiY2ZeroPos_eq_jacobiY2ZeroNeg, neg_neg] using h

/-- Unified linear independence of `jacobiY1Pos α β z` and `jacobiY2Pos α β z` on `(-1, 1)` when
`α = 0 ∨ α ∉ ℤ`. -/
theorem linearIndependent_jacobiY1Pos_jacobiY2Pos_of_zero_or_not_int {α : ℝ}
    (hα : α = 0 ∨ ∀ k : ℤ, α ≠ k) (β : ℝ) (z : ℂ) :
    LinearIndependent ℂ ![fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY1Pos α β z x,
      fun x : Set.Ioo (-1 : ℝ) 1 ↦ jacobiY2Pos α β z x] := by
  rcases hα with rfl | hα'
  · simpa [funext (jacobiY2Pos_zero β z)] using linearIndependent_jacobiY1Pos_jacobiY2ZeroPos β z
  · exact linearIndependent_jacobiY1Pos_jacobiY2Pos hα' β z

end Papers.arxiv_2110_15913

end
