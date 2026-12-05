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

public import Papers.arxiv_2110_15913.JacobiRightConnections

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Papers.arxiv_2110_15913.JacobiFrobeniusLogBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Right-Endpoint Generalized Boundary Values of Left Frobenius Solutions

This module formalizes under standard Lean axioms the right-endpoint generalized boundary values
at `x = +1` of the left-endpoint Jacobi Frobenius solutions `jacobiY1Neg`, `jacobiY2Neg`, and
`jacobiY2ZeroNeg` in both removable-singularity-guarded (`digammaPairDivGamma`) and literal
`Complex.digamma` forms.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Appendix C (`\lb{sC}`,
  lines 1698–1753, `(C.14)`–`(C.16)`).

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 2. Right-Endpoint Generalized Boundary Values `(C.14)`–`(C.16)` -/

private lemma two_cpow_add_mul_left (α β : ℝ) :
    (2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) = (2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) := by
  rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring

private lemma two_cpow_sub_mul_add_one (α β : ℝ) :
    (2 : ℂ) ^ (-(β : ℂ)) * ((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1)) =
      (2 : ℂ) ^ ((α : ℂ) + 1) := by
  rw [← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
  congr 1; ring

/-- Right-endpoint generalized boundary limit for `jacobiY1Neg α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY1Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos α β (jacobiY1Neg α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
            (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z)))
        else
          -(2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
              Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z))))) := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have heq : EqOn (jacobiY1Neg 0 β z) (fun x ↦
        (-Complex.Gamma (1 + (β : ℂ)) *
          digammaPairDivGamma (jacobiParamA 0 β (jacobiSigma 0 β z))
            (jacobiParamA 0 β (-jacobiSigma 0 β z))) * jacobiY1Pos 0 β z x +
        (-(Complex.Gamma (1 + (β : ℂ)) /
          (Complex.Gamma (jacobiParamA 0 β (jacobiSigma 0 β z)) *
            Complex.Gamma (jacobiParamA 0 β (-jacobiSigma 0 β z))))) *
          jacobiY2ZeroPos β z x) (Set.Ioo (-1) 1) := fun x hx ↦ by
      rw [y1Neg_connection_alpha_zero hβ z hx]; ring
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 β z)
      (differentiableOn_jacobiY2ZeroPos_Ioo β z) heq
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos β z)
    convert hlim using 2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), Complex.ofReal_zero,
      show (1 + (0 : ℂ) + (β : ℂ)) = (β : ℂ) + 1 by ring,
      show Complex.Gamma (1 + (0 : ℂ)) = 1 by rw [add_zero, Complex.Gamma_one]]
    ring
  · have heq : EqOn (jacobiY1Neg α β z) (fun x ↦
        (Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
        ((2 : ℂ) ^ (α : ℂ) * Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (α : ℂ) /
          (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))) * jacobiY2Pos α β z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y1Neg_connection_alpha_ne_zero hα hα0 hβ z hx
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α β z)
      (differentiableOn_jacobiY2Pos_Ioo α β z) heq
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY2Pos hα β z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, hα0, mul_zero, zero_add]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      calc -(2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
              Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))
          = -((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1)) *
              ((α : ℂ) * Complex.Gamma (α : ℂ)) * Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z))) := by
            rw [two_cpow_add_mul_left, hG]
        _ = _ := by ring

/-- Right-endpoint generalized boundary value of `jacobiY1Neg α β z` at `x = +1`. -/
theorem jacobiWronskTildePos_jacobiY1Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiY1Neg α β z) =
      if α < 0 then
        Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z)))
      else
        -(2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
            Complex.Gamma (1 + (β : ℂ)) /
          (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z))) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY1Neg hα hβ z)

/-- Right-endpoint generalized derivative limit for `jacobiY1Neg α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiY1Neg α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          (2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
              Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))
        else if α = 0 then
          -Complex.Gamma (1 + (β : ℂ)) *
            digammaPairDivGamma (jacobiParamA 0 β (jacobiSigma 0 β z))
              (jacobiParamA 0 β (-jacobiSigma 0 β z))
        else
          Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
            (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z))))) := by
  by_cases hα0 : α = 0
  · subst hα0
    simp only [lt_irrefl, ↓reduceIte]
    have heq : EqOn (jacobiY1Neg 0 β z) (fun x ↦
        (-Complex.Gamma (1 + (β : ℂ)) *
          digammaPairDivGamma (jacobiParamA 0 β (jacobiSigma 0 β z))
            (jacobiParamA 0 β (-jacobiSigma 0 β z))) * jacobiY1Pos 0 β z x +
        (-(Complex.Gamma (1 + (β : ℂ)) /
          (Complex.Gamma (jacobiParamA 0 β (jacobiSigma 0 β z)) *
            Complex.Gamma (jacobiParamA 0 β (-jacobiSigma 0 β z))))) *
          jacobiY2ZeroPos β z x) (Set.Ioo (-1) 1) := fun x hx ↦ by
      rw [y1Neg_connection_alpha_zero hβ z hx]; ring
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 β z)
      (differentiableOn_jacobiY2ZeroPos_Ioo β z) heq
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroPos β z)
    convert hlim using 2; simp
  · have heq : EqOn (jacobiY1Neg α β z) (fun x ↦
        (Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
        ((2 : ℂ) ^ (α : ℂ) * Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (α : ℂ) /
          (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))) * jacobiY2Pos α β z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y1Neg_connection_alpha_ne_zero hα hα0 hβ z hx
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α β z)
      (differentiableOn_jacobiY2Pos_Ioo α β z) heq
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Pos hα β z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp only [hlt, ↓reduceIte]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      calc (2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
              Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))
          = ((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1)) *
              ((α : ℂ) * Complex.Gamma (α : ℂ)) * Complex.Gamma (1 + (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z))) := by
            rw [two_cpow_add_mul_left, hG]
        _ = _ := by ring
    · simp [hlt, hα0]

/-- Right-endpoint generalized derivative of `jacobiY1Neg α β z` at `x = +1`. -/
theorem jacobiWronskTildePrimePos_jacobiY1Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiY1Neg α β z) =
      if α < 0 then
        (2 : ℂ) ^ (1 + (α : ℂ) + (β : ℂ)) * Complex.Gamma (1 + (α : ℂ)) *
            Complex.Gamma (1 + (β : ℂ)) /
          (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))
      else if α = 0 then
        -Complex.Gamma (1 + (β : ℂ)) *
          digammaPairDivGamma (jacobiParamA 0 β (jacobiSigma 0 β z))
            (jacobiParamA 0 β (-jacobiSigma 0 β z))
      else
        Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z))) :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Neg hα hβ z)

/-- Literal `Complex.digamma` right-endpoint derivative for `jacobiY1Neg` at `α = 0`. -/
theorem jacobiWronskTildePrimePos_jacobiY1Neg_zero_eq_digamma {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    {z : ℂ} (hp : ∀ m : ℕ, jacobiParamA 0 β (jacobiSigma 0 β z) ≠ -(m : ℂ))
    (hm : ∀ m : ℕ, jacobiParamA 0 β (-jacobiSigma 0 β z) ≠ -(m : ℂ)) :
    jacobiWronskTildePrimePos 0 β (jacobiY1Neg 0 β z) =
      -(Complex.Gamma (1 + (β : ℂ)) /
        (Complex.Gamma (jacobiParamA 0 β (jacobiSigma 0 β z)) *
          Complex.Gamma (jacobiParamA 0 β (-jacobiSigma 0 β z)))) *
        (2 * (Real.eulerMascheroniConstant : ℂ) +
          Complex.digamma (jacobiParamA 0 β (jacobiSigma 0 β z)) +
          Complex.digamma (jacobiParamA 0 β (-jacobiSigma 0 β z))) := by
  rw [jacobiWronskTildePrimePos_jacobiY1Neg (by constructor <;> norm_num) hβ z,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, digammaPairDivGamma_eq_digamma hp hm]
  ring


/-- Right-endpoint generalized boundary limit for `jacobiY2Neg α β z` at `x = +1` (`β ≠ 0`). -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY2Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos α β (jacobiY2Neg α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          (2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
            (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))
        else
          -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z))))) := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 β z)
      (differentiableOn_cpow_y2ZeroPos β z) (y2Neg_zero_alpha_eq hβ hβ0 z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskIntegrandPos_cpow_y2ZeroPos β z)
    convert hlim using 2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), Complex.ofReal_zero, zero_add,
      add_zero, Complex.cpow_one, Complex.Gamma_one, mul_one, mul_zero, zero_add]
    ring
  · have heq : EqOn (jacobiY2Neg α β z) (fun x ↦
        ((2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
        ((2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (α : ℂ) /
          (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))) * jacobiY2Pos α β z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y2Neg_connection_alpha_ne_zero hα hα0 hβ hβ0 z hx
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α β z)
      (differentiableOn_jacobiY2Pos_Ioo α β z) heq
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY2Pos hα β z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, hα0, mul_zero, zero_add]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      rw [show (2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) = (2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ (α : ℂ) by
          rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring]
      calc -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))
          = -((2 : ℂ) ^ (-(β : ℂ)) * ((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1))) *
              ((α : ℂ) * Complex.Gamma (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z))) := by
            rw [two_cpow_sub_mul_add_one, hG]
        _ = _ := by ring

/-- Right-endpoint generalized boundary value of `jacobiY2Neg α β z` at `x = +1` (`β ≠ 0`). -/
theorem jacobiWronskTildePos_jacobiY2Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiY2Neg α β z) =
      if α < 0 then
        (2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))
      else
        -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
          (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z))) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY2Neg hα hβ hβ0 z)

/-- Right-endpoint generalized derivative limit for `jacobiY2Neg α β z` at `x = +1` (`β ≠ 0`). -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiY2Neg α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))
        else if α = 0 then
          -(2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) *
            digammaPairDivGamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z))
              (jacobiParamA 0 (-β) (-jacobiSigma 0 β z))
        else
          (2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
            (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z))))) := by
  by_cases hα0 : α = 0
  · subst hα0
    simp only [lt_irrefl, ↓reduceIte]
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 β z)
      (differentiableOn_cpow_y2ZeroPos β z) (y2Neg_zero_alpha_eq hβ hβ0 z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskPrimeIntegrandPos_cpow_y2ZeroPos β z)
    convert hlim using 2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), mul_one, mul_zero, add_zero]
    ring
  · have heq : EqOn (jacobiY2Neg α β z) (fun x ↦
        ((2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
        ((2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (α : ℂ) /
          (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))) * jacobiY2Pos α β z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y2Neg_connection_alpha_ne_zero hα hα0 hβ hβ0 z hx
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α β z)
      (differentiableOn_jacobiY2Pos_Ioo α β z) heq
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα β z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Pos hα β z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp only [hlt, ↓reduceIte, mul_zero, zero_add]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      rw [show (2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) = (2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ (α : ℂ) by
          rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring]
      calc (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))
          = ((2 : ℂ) ^ (-(β : ℂ)) * ((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1))) *
              ((α : ℂ) * Complex.Gamma (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
            (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
              Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z))) := by
            rw [two_cpow_sub_mul_add_one, hG]
        _ = _ := by ring
    · simp [hlt, hα0]

/-- Right-endpoint generalized derivative of `jacobiY2Neg α β z` at `x = +1` (`β ≠ 0`). -/
theorem jacobiWronskTildePrimePos_jacobiY2Neg {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiY2Neg α β z) =
      if α < 0 then
        (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
          (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))
      else if α = 0 then
        -(2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) *
          digammaPairDivGamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z))
            (jacobiParamA 0 (-β) (-jacobiSigma 0 β z))
      else
        (2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z))) :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Neg hα hβ hβ0 z)

/-- Literal `Complex.digamma` form for `jacobiWronskTildePrimePos` of `jacobiY2Neg` at `α = 0`. -/
theorem jacobiWronskTildePrimePos_jacobiY2Neg_zero_eq_digamma {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (hβ0 : β ≠ 0) {z : ℂ}
    (hp : ∀ m : ℕ, jacobiParamA 0 (-β) (jacobiSigma 0 β z) ≠ -(m : ℂ))
    (hm : ∀ m : ℕ, jacobiParamA 0 (-β) (-jacobiSigma 0 β z) ≠ -(m : ℂ)) :
    jacobiWronskTildePrimePos 0 β (jacobiY2Neg 0 β z) =
      -((2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) /
        (Complex.Gamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z)) *
          Complex.Gamma (jacobiParamA 0 (-β) (-jacobiSigma 0 β z)))) *
        (2 * (Real.eulerMascheroniConstant : ℂ) +
          Complex.digamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z)) +
          Complex.digamma (jacobiParamA 0 (-β) (-jacobiSigma 0 β z))) := by
  rw [jacobiWronskTildePrimePos_jacobiY2Neg (by constructor <;> norm_num) hβ hβ0 z,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, digammaPairDivGamma_eq_digamma hp hm]
  ring

/-- Right-endpoint generalized boundary limit for `jacobiY2ZeroNeg α z` at `x = +1`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroNeg {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos α 0 (jacobiY2ZeroNeg α z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          -Complex.Gamma (-(α : ℂ)) *
            digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
              (jacobiParamA (-α) 0 (-jacobiSigma α 0 z))
        else
          (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
            digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
              (jacobiParamA α 0 (-jacobiSigma α 0 z)))) := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have heq : EqOn (jacobiY2ZeroNeg 0 z) (fun x ↦
        legendreConnCoeff (jacobiParamA 0 0 (jacobiSigma 0 0 z)) * jacobiY1Pos 0 0 z x +
        digammaPairDivGamma (jacobiParamA 0 0 (jacobiSigma 0 0 z))
          (jacobiParamA 0 0 (-jacobiSigma 0 0 z)) * jacobiY2ZeroPos 0 z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y2ZeroNeg_connection_legendre z hx
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 0 z)
      (differentiableOn_jacobiY2ZeroPos_Ioo 0 z) heq
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα 0 z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos 0 z)
    convert hlim using 2
    simp only [lt_irrefl, ↓reduceIte, Complex.ofReal_zero, zero_add, add_zero, Complex.cpow_one,
      Complex.Gamma_one, mul_zero]
    ring
  · have heq : EqOn (jacobiY2ZeroNeg α z) (fun x ↦
        (-Complex.Gamma (-(α : ℂ)) *
          digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
            (jacobiParamA (-α) 0 (-jacobiSigma α 0 z))) * jacobiY1Pos α 0 z x +
        (-(2 : ℂ) ^ (α : ℂ) * Complex.Gamma (α : ℂ) *
          digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z))) * jacobiY2Pos α 0 z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ by
      rw [y2ZeroNeg_connection_alpha_ne_zero hα hα0 z hx]; ring
    have hlim := jacobiWronskIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α 0 z)
      (differentiableOn_jacobiY2Pos_Ioo α 0 z) heq
      (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα 0 z)
      (tendsto_jacobiWronskIntegrandPos_jacobiY2Pos hα 0 z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, hα0, mul_zero, zero_add]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      have h2p : (2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((0 : ℂ) + 1) = (2 : ℂ) ^ ((α : ℂ) + 1) := by
        rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
      rw [Complex.ofReal_zero]
      calc (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
                (jacobiParamA α 0 (-jacobiSigma α 0 z))
          = ((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((0 : ℂ) + 1)) * ((α : ℂ) * Complex.Gamma (α : ℂ)) *
              digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
                (jacobiParamA α 0 (-jacobiSigma α 0 z)) := by rw [h2p, hG]
        _ = _ := by ring

/-- Right-endpoint generalized boundary value of `jacobiY2ZeroNeg α z` at `x = +1`. -/
theorem jacobiWronskTildePos_jacobiY2ZeroNeg {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePos α 0 (jacobiY2ZeroNeg α z) =
      if α < 0 then
        -Complex.Gamma (-(α : ℂ)) *
          digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
            (jacobiParamA (-α) 0 (-jacobiSigma α 0 z))
      else
        (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
          digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z)) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroNeg hα z)

/-- Right-endpoint generalized derivative limit for `jacobiY2ZeroNeg α z` at `x = +1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroNeg {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos α 0 (jacobiY2ZeroNeg α z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if α < 0 then
          -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
            digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
              (jacobiParamA α 0 (-jacobiSigma α 0 z))
        else if α = 0 then
          legendreConnCoeff (jacobiParamA 0 0 (jacobiSigma 0 0 z))
        else
          -Complex.Gamma (-(α : ℂ)) *
            digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
              (jacobiParamA (-α) 0 (-jacobiSigma α 0 z)))) := by
  by_cases hα0 : α = 0
  · subst hα0
    simp only [lt_irrefl, ↓reduceIte]
    have heq : EqOn (jacobiY2ZeroNeg 0 z) (fun x ↦
        legendreConnCoeff (jacobiParamA 0 0 (jacobiSigma 0 0 z)) * jacobiY1Pos 0 0 z x +
        digammaPairDivGamma (jacobiParamA 0 0 (jacobiSigma 0 0 z))
          (jacobiParamA 0 0 (-jacobiSigma 0 0 z)) * jacobiY2ZeroPos 0 z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ y2ZeroNeg_connection_legendre z hx
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo 0 0 z)
      (differentiableOn_jacobiY2ZeroPos_Ioo 0 z) heq
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα 0 z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroPos 0 z)
    convert hlim using 2; simp
  · have heq : EqOn (jacobiY2ZeroNeg α z) (fun x ↦
        (-Complex.Gamma (-(α : ℂ)) *
          digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
            (jacobiParamA (-α) 0 (-jacobiSigma α 0 z))) * jacobiY1Pos α 0 z x +
        (-(2 : ℂ) ^ (α : ℂ) * Complex.Gamma (α : ℂ) *
          digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z))) * jacobiY2Pos α 0 z x)
        (Set.Ioo (-1) 1) := fun x hx ↦ by
      rw [y2ZeroNeg_connection_alpha_ne_zero hα hα0 z hx]; ring
    have hlim := jacobiWronskPrimeIntegrandPos_linear (differentiableOn_jacobiY1Pos_Ioo α 0 z)
      (differentiableOn_jacobiY2Pos_Ioo α 0 z) heq
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα 0 z)
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Pos hα 0 z)
    convert hlim using 2
    by_cases hlt : α < 0
    · simp only [hlt, ↓reduceIte]
      have hG : (α : ℂ) * Complex.Gamma (α : ℂ) = Complex.Gamma (1 + (α : ℂ)) := by
        rw [add_comm, Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hα0)]
      have h2p : (2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((0 : ℂ) + 1) = (2 : ℂ) ^ ((α : ℂ) + 1) := by
        rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
      rw [Complex.ofReal_zero]
      calc -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
                (jacobiParamA α 0 (-jacobiSigma α 0 z))
          = -((2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ ((0 : ℂ) + 1)) * ((α : ℂ) * Complex.Gamma (α : ℂ)) *
              digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
                (jacobiParamA α 0 (-jacobiSigma α 0 z)) := by rw [h2p, hG]
        _ = _ := by ring
    · simp [hlt, hα0]

/-- Right-endpoint generalized derivative of `jacobiY2ZeroNeg α z` at `x = +1`. -/
theorem jacobiWronskTildePrimePos_jacobiY2ZeroNeg {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimePos α 0 (jacobiY2ZeroNeg α z) =
      if α < 0 then
        -(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
          digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z))
      else if α = 0 then
        legendreConnCoeff (jacobiParamA 0 0 (jacobiSigma 0 0 z))
      else
        -Complex.Gamma (-(α : ℂ)) *
          digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
            (jacobiParamA (-α) 0 (-jacobiSigma α 0 z)) :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroNeg hα z)

/-- Literal `Complex.digamma` form for `jacobiWronskTildePos` of `jacobiY2ZeroNeg` when
`α ∈ (-1, 1)`. -/
theorem jacobiWronskTildePos_jacobiY2ZeroNeg_eq_digamma {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) {z : ℂ}
    (hp : ∀ m : ℕ, jacobiParamA α 0 (jacobiSigma α 0 z) ≠ -(m : ℂ))
    (hm : ∀ m : ℕ, jacobiParamA α 0 (-jacobiSigma α 0 z) ≠ -(m : ℂ))
    (hmp : ∀ m : ℕ, jacobiParamA (-α) 0 (jacobiSigma α 0 z) ≠ -(m : ℂ))
    (hmm : ∀ m : ℕ, jacobiParamA (-α) 0 (-jacobiSigma α 0 z) ≠ -(m : ℂ)) :
    jacobiWronskTildePos α 0 (jacobiY2ZeroNeg α z) =
      if α < 0 then
        -(2 * (Real.eulerMascheroniConstant : ℂ) +
            Complex.digamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z)) +
            Complex.digamma (jacobiParamA (-α) 0 (-jacobiSigma α 0 z))) *
          Complex.Gamma (-(α : ℂ)) /
          (Complex.Gamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z)) *
            Complex.Gamma (jacobiParamA (-α) 0 (-jacobiSigma α 0 z)))
      else
        (2 * (Real.eulerMascheroniConstant : ℂ) +
            Complex.digamma (jacobiParamA α 0 (jacobiSigma α 0 z)) +
            Complex.digamma (jacobiParamA α 0 (-jacobiSigma α 0 z))) *
          Complex.Gamma (1 + (α : ℂ)) /
          ((2 : ℂ) ^ (-((α : ℂ) + 1)) *
            Complex.Gamma (jacobiParamA α 0 (jacobiSigma α 0 z)) *
            Complex.Gamma (jacobiParamA α 0 (-jacobiSigma α 0 z))) := by
  rw [jacobiWronskTildePos_jacobiY2ZeroNeg hα z]
  by_cases hlt : α < 0
  · simp only [hlt, ↓reduceIte, digammaPairDivGamma_eq_digamma hmp hmm]; ring
  · simp only [hlt, ↓reduceIte, digammaPairDivGamma_eq_digamma hp hm]
    have h2 : (2 : ℂ) ^ ((α : ℂ) + 1) = ((2 : ℂ) ^ (-((α : ℂ) + 1)))⁻¹ := by
      rw [Complex.cpow_neg, inv_inv]
    rw [h2]; ring

/-- Literal `Complex.digamma` form for `jacobiWronskTildePrimePos` of `jacobiY2ZeroNeg` when
`α = 0` and `a_{0,0,σ} ∉ ℤ`. -/
theorem jacobiWronskTildePrimePos_jacobiY2ZeroNeg_zero_eq_digamma {z : ℂ}
    (ha : ∀ k : ℤ, jacobiParamA 0 0 (jacobiSigma 0 0 z) ≠ k) :
    jacobiWronskTildePrimePos 0 0 (jacobiY2ZeroNeg 0 z) =
      -Complex.Gamma (jacobiParamA 0 0 (jacobiSigma 0 0 z)) *
          Complex.Gamma (jacobiParamA 0 0 (-jacobiSigma 0 0 z)) +
        (2 * (Real.eulerMascheroniConstant : ℂ) +
            Complex.digamma (jacobiParamA 0 0 (jacobiSigma 0 0 z)) +
            Complex.digamma (jacobiParamA 0 0 (-jacobiSigma 0 0 z))) ^ 2 /
          (Complex.Gamma (jacobiParamA 0 0 (jacobiSigma 0 0 z)) *
            Complex.Gamma (jacobiParamA 0 0 (-jacobiSigma 0 0 z))) := by
  rw [jacobiWronskTildePrimePos_jacobiY2ZeroNeg (by constructor <;> norm_num) z,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, legendreConnCoeff_eq_digamma ha,
    show 1 - jacobiParamA 0 0 (jacobiSigma 0 0 z) = jacobiParamA 0 0 (-jacobiSigma 0 0 z) by
      simp only [jacobiParamA_apply]; ring]
  ring


end Papers.arxiv_2110_15913

end
