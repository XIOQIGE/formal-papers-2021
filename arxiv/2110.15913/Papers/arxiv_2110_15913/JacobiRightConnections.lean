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

public import Papers.arxiv_2110_15913.JacobiEndpointLimits

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Jacobi Connection Formulas Between Left and Right Frobenius Solutions

This module formalizes under standard Lean axioms the connection formulas expressing left-endpoint
Jacobi Frobenius solutions `jacobiY1Neg`, `jacobiY2Neg`, `jacobiY2ZeroNeg` as linear combinations of
right-endpoint Frobenius solutions, including the entire analytic continuation `legendreConnCoeff`
across integer spectral parameters.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Appendix B–C (`\lb{sC}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Connection Expansions of Left Frobenius Solutions in Right Frobenius Solutions -/

/-- Points approaching `1` from the left eventually lie in `(-1, 1)`. -/
theorem eventually_Ioo_nhdsWithin_one :
    ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1), x ∈ Set.Ioo (-1) 1 := by
  have h1 : Set.Ioi (-1 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1] with x hx1 hx2 using ⟨hx2, hx1⟩

private lemma differentiableOn_jacobiY1Neg_Ioo (α β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY1Neg α β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY1Neg α β z).differentiableOn (by simp)

private lemma differentiableOn_jacobiY2ZeroNeg_Ioo (α : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY2ZeroNeg α z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY2ZeroNeg α z).differentiableOn (by simp)

private lemma differentiableOn_jacobiY2Neg_Ioo (α β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY2Neg α β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY2Neg α β z).differentiableOn (by simp)

/-- `jacobiY1Pos α β z` is real-differentiable on `(-1, 1)`. -/
theorem differentiableOn_jacobiY1Pos_Ioo (α β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY1Pos α β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY1Pos α β z).differentiableOn (by simp)

/-- `jacobiY2ZeroPos β z` is real-differentiable on `(-1, 1)`. -/
theorem differentiableOn_jacobiY2ZeroPos_Ioo (β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY2ZeroPos β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY2ZeroPos β z).differentiableOn (by simp)

/-- `jacobiY2Pos α β z` is real-differentiable on `(-1, 1)`. -/
theorem differentiableOn_jacobiY2Pos_Ioo (α β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (jacobiY2Pos α β z) (Set.Ioo (-1) 1) :=
  (contDiffOn_jacobiY2Pos α β z).differentiableOn (by simp)

private lemma jacobiWronskIntegrandPos_congr_Ioo {α β : ℝ} {f g : ℝ → ℂ}
    (hfg : EqOn f g (Set.Ioo (-1) 1)) :
    (jacobiWronskIntegrandPos α β f) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (jacobiWronskIntegrandPos α β g) := by
  filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
  have hev : f =ᶠ[𝓝 x] g := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hfg
  rw [jacobiWronskIntegrandPos_apply, jacobiWronskIntegrandPos_apply, hfg hx, hev.deriv_eq]

private lemma jacobiWronskPrimeIntegrandPos_congr_Ioo {α β : ℝ} {f g : ℝ → ℂ}
    (hfg : EqOn f g (Set.Ioo (-1) 1)) :
    (jacobiWronskPrimeIntegrandPos α β f) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (jacobiWronskPrimeIntegrandPos α β g) := by
  filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
  have hev : f =ᶠ[𝓝 x] g := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hfg
  rw [jacobiWronskPrimeIntegrandPos_apply, jacobiWronskPrimeIntegrandPos_apply, hfg hx,
    hev.deriv_eq]

/-- Linearity of right-endpoint generalized boundary limits on `(-1, 1)`. -/
theorem jacobiWronskIntegrandPos_linear {α β : ℝ} {f y₁ y₂ : ℝ → ℂ} {c₁ c₂ L₁ L₂ : ℂ}
    (hy₁ : DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1))
    (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1))
    (heq : EqOn f (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) (Set.Ioo (-1) 1))
    (hL₁ : Tendsto (jacobiWronskIntegrandPos α β y₁) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L₁))
    (hL₂ : Tendsto (jacobiWronskIntegrandPos α β y₂) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L₂)) :
    Tendsto (jacobiWronskIntegrandPos α β f) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (c₁ * L₁ + c₂ * L₂)) := by
  have hlin := (hL₁.const_mul c₁).add (hL₂.const_mul c₂)
  refine hlin.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one,
    jacobiWronskIntegrandPos_congr_Ioo (α := α) (β := β) heq] with x hx hfg
  rw [hfg, jacobiWronskIntegrandPos_add_smul α β c₁ c₂ hy₁ hy₂ hx]

/-- Linearity of right-endpoint generalized derivative limits on `(-1, 1)`. -/
theorem jacobiWronskPrimeIntegrandPos_linear {α β : ℝ} {f y₁ y₂ : ℝ → ℂ} {c₁ c₂ L₁ L₂ : ℂ}
    (hy₁ : DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1))
    (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1))
    (heq : EqOn f (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) (Set.Ioo (-1) 1))
    (hL₁ : Tendsto (jacobiWronskPrimeIntegrandPos α β y₁) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L₁))
    (hL₂ : Tendsto (jacobiWronskPrimeIntegrandPos α β y₂) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L₂)) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β f) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (c₁ * L₁ + c₂ * L₂)) := by
  have hlin := (hL₁.const_mul c₁).add (hL₂.const_mul c₂)
  refine hlin.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one,
    jacobiWronskPrimeIntegrandPos_congr_Ioo (α := α) (β := β) heq] with x hx hfg
  rw [hfg, jacobiWronskPrimeIntegrandPos_add_smul α β c₁ c₂ hy₁ hy₂ hx]

private lemma one_sub_half_one_add (x : ℝ) : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring

private lemma two_cpow_mul_neg (q : ℝ) : (2 : ℂ) ^ (q : ℂ) * (2 : ℂ) ^ (-(q : ℂ)) = 1 := by
  rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]

private lemma two_cpow_add_eq (a b : ℝ) :
    (2 : ℂ) ^ ((a : ℂ) + (b : ℂ)) = (2 : ℂ) ^ (a : ℂ) * (2 : ℂ) ^ (b : ℂ) :=
  Complex.cpow_add _ _ two_ne_zero

private lemma half_one_sub_cpow_eq (α : ℝ) {x : ℝ} (hx : x < 1) :
    (((1 - (1 + x) / 2 : ℝ) : ℂ) ^ (-(α : ℂ))) =
      (2 : ℂ) ^ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.le
  rw [one_sub_half_one_add, show (1 - x) / 2 = 2⁻¹ * (1 - x) by ring, ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num) h1x, ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (by norm_num), ← Complex.cpow_neg]
  push_cast; simp

private lemma hgW11_jacobi_eq_y1Pos (α β : ℝ) (z : ℂ) (x : ℝ) :
    hgW11 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ)) ((1 + x) / 2) = jacobiY1Pos α β z x := by
  rw [hgW11_apply, jacobiY1Pos_apply, one_sub_half_one_add,
    show jacobiParamA (α : ℂ) (β : ℂ) (jacobiSigma α β z) +
        jacobiParamA (α : ℂ) (β : ℂ) (-jacobiSigma α β z) - (1 + (β : ℂ)) + 1 =
      1 + (α : ℂ) by rw [jacobiParamA_add_neg]; ring]

private lemma hgW21_jacobi_eq_y2Pos {α : ℝ} (hα : α ≠ 0) (β : ℝ) (z : ℂ) {x : ℝ} (hx : x < 1) :
    hgW21 (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ)) ((1 + x) / 2) = (2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α β z x := by
  rw [hgW21_apply, jacobiY2Pos_of_ne_zero hα,
    show (1 + (β : ℂ)) - jacobiParamA (α : ℂ) (β : ℂ) (jacobiSigma α β z) -
        jacobiParamA (α : ℂ) (β : ℂ) (-jacobiSigma α β z) = -(α : ℂ) by
      rw [sub_sub, jacobiParamA_add_neg]; ring,
    half_one_sub_cpow_eq α hx, one_sub_half_one_add,
    show (1 + (β : ℂ)) - jacobiParamA (α : ℂ) (β : ℂ) (jacobiSigma α β z) =
      jacobiParamA (-α) β (-jacobiSigma α β z) by simp only [jacobiParamA_apply]; ring,
    show (1 + (β : ℂ)) - jacobiParamA (α : ℂ) (β : ℂ) (-jacobiSigma α β z) =
      jacobiParamA (-α) β (jacobiSigma α β z) by simp only [jacobiParamA_apply]; ring,
    ordinaryHypergeometric_symm (jacobiParamA (-α) β (-jacobiSigma α β z)),
    show -(α : ℂ) + 1 = 1 - (α : ℂ) by ring]
  ring

private lemma hgW21Ln_jacobi_eq_y2ZeroPos (β : ℝ) (z : ℂ) (x : ℝ) :
    hgW21Ln (jacobiParamA 0 β (jacobiSigma 0 β z)) (jacobiParamA 0 β (-jacobiSigma 0 β z))
      ((1 + x) / 2) = jacobiY2ZeroPos β z x := by
  rw [hgW21Ln_apply, jacobiY2ZeroPos_apply, hgW20Ln_apply, one_sub_half_one_add]

private lemma Ioo_neg_one_one_not_int {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1) 1) (hγ0 : γ ≠ 0) :
    ∀ k : ℤ, (γ : ℂ) ≠ k := fun k hk ↦ by
  have hr : γ = (k : ℝ) := by exact_mod_cast hk
  rcases Int.lt_trichotomy k 0 with hk0 | rfl | hk0
  · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hk0
    have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    linarith [hγ.1]
  · exact hγ0 (by simpa using hr)
  · have hk1 : (1 : ℤ) ≤ k := hk0
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith [hγ.2]

/-- `1 + γ + n ≠ 0` in `ℂ` when `-1 < γ`. -/
theorem add_one_add_nat_ne_zero {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    (1 + (γ : ℂ) + n : ℂ) ≠ 0 := fun h ↦ by
  have hr : 1 + γ + (n : ℝ) = 0 := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Connection formula expressing `jacobiY1Neg` in right Frobenius solutions for `α ≠ 0`. -/
theorem y1Neg_connection_alpha_ne_zero {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hα0 : α ≠ 0)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY1Neg α β z x =
      (Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
        (Complex.Gamma (jacobiParamA (-α) β (jacobiSigma α β z)) *
          Complex.Gamma (jacobiParamA (-α) β (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
      ((2 : ℂ) ^ (α : ℂ) * Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (α : ℂ) /
        (Complex.Gamma (jacobiParamA α β (jacobiSigma α β z)) *
          Complex.Gamma (jacobiParamA α β (-jacobiSigma α β z)))) * jacobiY2Pos α β z x := by
  have hc := add_one_add_nat_ne_zero hβ.1
  have hcab : ∀ k : ℤ,
      1 + (β : ℂ) - jacobiParamA α β (jacobiSigma α β z) -
        jacobiParamA α β (-jacobiSigma α β z) ≠ k := fun k h ↦ by
    rw [sub_sub, jacobiParamA_add_neg] at h
    exact Ioo_neg_one_one_not_int hα hα0 (-k) (by push_cast; linear_combination -h)
  have hconn := hgW10_connection (a := jacobiParamA α β (jacobiSigma α β z))
    (b := jacobiParamA α β (-jacobiSigma α β z)) (c := 1 + (β : ℂ)) hc hcab
    (mapsTo_half_one_add hx)
  rw [jacobiY1Neg_def, ← hgW10_apply, hconn, hgW11_jacobi_eq_y1Pos,
    hgW21_jacobi_eq_y2Pos hα0 β z hx.2, sub_sub, jacobiParamA_add_neg,
    show 1 + (β : ℂ) - (1 + (α : ℂ) + (β : ℂ)) = -(α : ℂ) by ring,
    show (1 + (β : ℂ)) - jacobiParamA α β (jacobiSigma α β z) =
      jacobiParamA (-α) β (-jacobiSigma α β z) by simp only [jacobiParamA_apply]; ring,
    show (1 + (β : ℂ)) - jacobiParamA α β (-jacobiSigma α β z) =
      jacobiParamA (-α) β (jacobiSigma α β z) by simp only [jacobiParamA_apply]; ring,
    show (1 + (α : ℂ) + (β : ℂ)) - (1 + (β : ℂ)) = (α : ℂ) by ring]
  ring

/-- Connection formula expressing `jacobiY1Neg` in right Frobenius solutions for `α = 0`. -/
theorem y1Neg_connection_alpha_zero {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY1Neg 0 β z x =
      -Complex.Gamma (1 + (β : ℂ)) *
          digammaPairDivGamma (jacobiParamA 0 β (jacobiSigma 0 β z))
            (jacobiParamA 0 β (-jacobiSigma 0 β z)) * jacobiY1Pos 0 β z x -
        (Complex.Gamma (1 + (β : ℂ)) /
          (Complex.Gamma (jacobiParamA 0 β (jacobiSigma 0 β z)) *
            Complex.Gamma (jacobiParamA 0 β (-jacobiSigma 0 β z)))) *
          jacobiY2ZeroPos β z x := by
  have hab : ∀ n : ℕ,
      jacobiParamA 0 β (jacobiSigma 0 β z) + jacobiParamA 0 β (-jacobiSigma 0 β z) + n ≠ 0 :=
    fun n h ↦ by
      rw [jacobiParamA_add_neg, add_zero] at h
      exact add_one_add_nat_ne_zero hβ.1 n h
  have hconn := hgW10_add_connection_entire hab (mapsTo_half_one_add hx)
  rw [jacobiParamA_add_neg, add_zero] at hconn
  rw [jacobiY1Neg_def, ofReal_zero, ← hgW10_apply, hconn,
    show hgW11 (jacobiParamA 0 β (jacobiSigma 0 β z)) (jacobiParamA 0 β (-jacobiSigma 0 β z))
      (1 + (β : ℂ)) ((1 + x) / 2) = jacobiY1Pos 0 β z x by
      simpa only [ofReal_zero] using hgW11_jacobi_eq_y1Pos 0 β z x,
    hgW21Ln_jacobi_eq_y2ZeroPos]

/-- Relation between `jacobiY2Neg` and shifted `jacobiY1Neg`. -/
theorem y2Neg_connection_of_y1Neg (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0) (z : ℂ) (x : ℝ) :
    jacobiY2Neg α β z x =
      ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY1Neg α (-β) (z + ((1 + α) * β : ℝ)) x :=
  jacobiY2Neg_eq_cpow_mul_jacobiY1Neg α hβ0 z x

/-- Connection formula expressing `jacobiY2ZeroNeg` in right Frobenius solutions for `α ≠ 0`. -/
theorem y2ZeroNeg_connection_alpha_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hα0 : α ≠ 0)
    (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY2ZeroNeg α z x =
      -Complex.Gamma (-(α : ℂ)) *
          digammaPairDivGamma (jacobiParamA (-α) 0 (jacobiSigma α 0 z))
            (jacobiParamA (-α) 0 (-jacobiSigma α 0 z)) * jacobiY1Pos α 0 z x -
        (2 : ℂ) ^ (α : ℂ) * Complex.Gamma (α : ℂ) *
          digammaPairDivGamma (jacobiParamA α 0 (jacobiSigma α 0 z))
            (jacobiParamA α 0 (-jacobiSigma α 0 z)) * jacobiY2Pos α 0 z x := by
  have hab : ∀ k : ℤ,
      jacobiParamA α 0 (jacobiSigma α 0 z) + jacobiParamA α 0 (-jacobiSigma α 0 z) ≠ k :=
    fun k h ↦ by
      rw [jacobiParamA_add_neg, add_zero] at h
      exact Ioo_neg_one_one_not_int hα hα0 (k - 1) (by push_cast; linear_combination h)
  have hconn := hgW20Ln_connection_entire hab (mapsTo_half_one_add hx)
  rw [jacobiY2ZeroNeg_apply, hconn,
    show jacobiParamA α 0 (jacobiSigma α 0 z) + jacobiParamA α 0 (-jacobiSigma α 0 z) =
      1 + (α : ℂ) by rw [jacobiParamA_add_neg, add_zero],
    show 1 - jacobiParamA α 0 (jacobiSigma α 0 z) - jacobiParamA α 0 (-jacobiSigma α 0 z) =
      -(α : ℂ) by rw [sub_sub, jacobiParamA_add_neg]; ring,
    show 1 + (α : ℂ) - 1 = (α : ℂ) by ring,
    show 1 - jacobiParamA α 0 (jacobiSigma α 0 z) =
      jacobiParamA (-α) 0 (-jacobiSigma α 0 z) by simp only [jacobiParamA_apply]; ring,
    show 1 - jacobiParamA α 0 (-jacobiSigma α 0 z) =
      jacobiParamA (-α) 0 (jacobiSigma α 0 z) by simp only [jacobiParamA_apply]; ring,
    digammaPairDivGamma_symm (jacobiParamA (-α) 0 (-jacobiSigma α 0 z)),
    show hgW11 (jacobiParamA α 0 (jacobiSigma α 0 z)) (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1
      ((1 + x) / 2) = jacobiY1Pos α 0 z x by
      simpa only [ofReal_zero, add_zero] using hgW11_jacobi_eq_y1Pos α 0 z x,
    show hgW21 (jacobiParamA α 0 (jacobiSigma α 0 z)) (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1
      ((1 + x) / 2) = (2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α 0 z x by
      simpa only [ofReal_zero, add_zero] using hgW21_jacobi_eq_y2Pos hα0 0 z hx.2]
  ring

private lemma inv_Gamma_mul_Gamma_one_sub' (a : ℂ) :
    (Complex.Gamma a)⁻¹ * (Complex.Gamma (1 - a))⁻¹ =
      (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) := by
  by_cases ha : ∀ k : ℤ, a ≠ k
  · rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub a, inv_div]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · push Not at ha
    obtain ⟨k, rfl⟩ := ha
    rw [show (Real.pi : ℂ) * (k : ℂ) = ((k : ℤ) : ℂ) * (Real.pi : ℂ) by ring,
      Complex.sin_int_mul_pi, mul_zero, eq_comm]
    rcases le_or_gt k 0 with hk0 | hk_pos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [hm, Int.cast_neg, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero m, inv_zero, zero_mul]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 - k = -(m : ℤ) := ⟨(k - 1).toNat, by omega⟩
      have hc : 1 - (k : ℂ) = -(m : ℂ) := by exact_mod_cast hm
      rw [hc, Complex.Gamma_neg_nat_eq_zero m, inv_zero, mul_zero]

private lemma sin_pi_mul_eq_zero_iff (a : ℂ) :
    (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) = 0 ↔ ∃ k : ℤ, a = k := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_eq_zero, or_iff_right (inv_ne_zero hpi), Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, mul_left_cancel₀ hpi (by linear_combination hk)⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

private lemma deriv_inv_pi_sin_pi_mul (a : ℂ) :
    deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) a =
      Complex.cos (Real.pi * a) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w))
      ((Real.pi : ℂ)⁻¹ * (Complex.cos (Real.pi * a) * (Real.pi : ℂ))) a := by
    simpa only [mul_one] using
      (((hasDerivAt_id' a).const_mul (Real.pi : ℂ)).csin).const_mul (Real.pi : ℂ)⁻¹
  rw [hd.deriv]
  field_simp [hpi]

private lemma cos_pi_mul_int_eq (k : ℤ) : Complex.cos (Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show (Real.pi : ℂ) * (k : ℂ) = (k : ℝ) * (Real.pi : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  push_cast; rfl

private lemma digammaPairDivGamma_int_one_sub_sq (k : ℤ) :
    digammaPairDivGamma (k : ℂ) (1 - k) ^ 2 = 1 := by
  let g : ℂ → ℂ := fun w ↦ (Complex.Gamma w)⁻¹
  let s : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)
  have hgs : s = fun w ↦ g w * g (1 - w) := funext fun w ↦ (inv_Gamma_mul_Gamma_one_sub' w).symm
  have hg : Differentiable ℂ g := Complex.differentiable_one_div_Gamma
  have h1 : HasDerivAt (fun w ↦ g (1 - w)) (-deriv g (1 - (k : ℂ))) k := by
    have := (hg (1 - (k : ℂ))).hasDerivAt.comp (k : ℂ)
      ((hasDerivAt_const (k : ℂ) (1 : ℂ)).sub (hasDerivAt_id' (k : ℂ)))
    exact this.congr_deriv (by ring)
  have hds : HasDerivAt s (deriv g k * g (1 - k) - g k * deriv g (1 - k)) k := by
    rw [hgs]
    exact ((hg (k : ℂ)).hasDerivAt.fun_mul h1).congr_deriv (by ring)
  have hs_val : deriv s k = (-1 : ℂ) ^ k := by
    rw [show deriv s k = deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) k by rfl,
      deriv_inv_pi_sin_pi_mul, cos_pi_mul_int_eq]
  have hs_eq : deriv g k * g (1 - k) - g k * deriv g (1 - k) = (-1 : ℂ) ^ k :=
    hds.deriv.symm.trans hs_val
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; simp
  rcases le_or_gt k 0 with hk0 | hk_pos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have hgk : g k = 0 := by
      dsimp only [g]
      rw [hm, Int.cast_neg, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero, inv_zero]
    rw [hgk, zero_mul, sub_zero] at hs_eq
    have hD : digammaPairDivGamma (k : ℂ) (1 - k) = -(-1 : ℂ) ^ k := by
      rw [digammaPairDivGamma_apply]
      change 2 * (Real.eulerMascheroniConstant : ℂ) * g k * g (1 - k) -
        deriv g k * g (1 - k) - g k * deriv g (1 - k) = _
      simp [hgk, hs_eq]
    rw [hD, neg_sq, hsq]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 - k = -(m : ℤ) := ⟨(k - 1).toNat, by omega⟩
    have hg1k : g (1 - k) = 0 := by
      dsimp only [g]
      rw [show 1 - (k : ℂ) = -(m : ℂ) by exact_mod_cast hm, Complex.Gamma_neg_nat_eq_zero, inv_zero]
    rw [hg1k, mul_zero, zero_sub] at hs_eq
    have hD : digammaPairDivGamma (k : ℂ) (1 - k) = (-1 : ℂ) ^ k := by
      rw [digammaPairDivGamma_apply]
      change 2 * (Real.eulerMascheroniConstant : ℂ) * g k * g (1 - k) -
        deriv g k * g (1 - k) - g k * deriv g (1 - k) = _
      simp [hg1k, hs_eq]
    rw [hD, hsq]

/-- Entire continuation of `(digammaPairDivGamma a (1 - a) ^ 2 - 1) / (π⁻¹ * sin (π * a))` across
integer points `a ∈ ℤ`. -/
@[expose] def legendreConnCoeff (a : ℂ) : ℂ :=
  if (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) = 0 then
    deriv (fun w : ℂ ↦ digammaPairDivGamma w (1 - w) ^ 2 - 1) a /
      deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) a
  else
    (digammaPairDivGamma a (1 - a) ^ 2 - 1) * (Complex.Gamma a * Complex.Gamma (1 - a))

/-- Definitional unfolding of `legendreConnCoeff`. -/
theorem legendreConnCoeff_def (a : ℂ) :
    legendreConnCoeff a =
      if (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) = 0 then
        deriv (fun w : ℂ ↦ digammaPairDivGamma w (1 - w) ^ 2 - 1) a /
          deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) a
      else
        (digammaPairDivGamma a (1 - a) ^ 2 - 1) * (Complex.Gamma a * Complex.Gamma (1 - a)) := rfl

/-- Evaluation of `legendreConnCoeff` away from integers `a ∉ ℤ`. -/
theorem legendreConnCoeff_of_nonint {a : ℂ} (ha : ∀ k : ℤ, a ≠ k) :
    legendreConnCoeff a =
      (digammaPairDivGamma a (1 - a) ^ 2 - 1) * (Complex.Gamma a * Complex.Gamma (1 - a)) := by
  have hs : (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff a).mp h; exact ha k hk
  rw [legendreConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]

/-- Digamma evaluation of `legendreConnCoeff` away from integers `a ∉ ℤ`. -/
theorem legendreConnCoeff_eq_digamma {a : ℂ} (ha : ∀ k : ℤ, a ≠ k) :
    legendreConnCoeff a =
      -Complex.Gamma a * Complex.Gamma (1 - a) +
        (Complex.digamma a + Complex.digamma (1 - a) + 2 * (Real.eulerMascheroniConstant : ℂ)) ^ 2 /
          (Complex.Gamma a * Complex.Gamma (1 - a)) := by
  have ha_np : ∀ m : ℕ, a ≠ -(m : ℂ) := fun m h ↦ ha (-(m : ℤ)) (by push_cast; exact h)
  have h1a_np : ∀ m : ℕ, 1 - a ≠ -(m : ℂ) := fun m h ↦
    ha (1 + (m : ℤ)) (by push_cast; linear_combination -h)
  have hGa : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero ha_np
  have hG1a : Complex.Gamma (1 - a) ≠ 0 := Complex.Gamma_ne_zero h1a_np
  rw [legendreConnCoeff_of_nonint ha, digammaPairDivGamma_eq_digamma ha_np h1a_np]
  field_simp [hGa, hG1a]; ring

private lemma differentiable_digammaPairDivGamma_legendre :
    Differentiable ℂ (fun w : ℂ ↦ digammaPairDivGamma w (1 - w)) := by
  have hq : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma
  have hqd : Differentiable ℂ (deriv fun z : ℂ ↦ (Complex.Gamma z)⁻¹) := fun z ↦
    ((hq.differentiableOn.analyticOnNhd isOpen_univ).deriv z (Set.mem_univ z)).differentiableAt
  have h1 : Differentiable ℂ (fun w : ℂ ↦ (1 : ℂ) - w) :=
    (differentiable_const 1).sub differentiable_id
  have hfun : (fun w : ℂ ↦ digammaPairDivGamma w (1 - w)) = fun w ↦
      2 * (Real.eulerMascheroniConstant : ℂ) * (Complex.Gamma w)⁻¹ * (Complex.Gamma (1 - w))⁻¹ -
        deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) w * (Complex.Gamma (1 - w))⁻¹ -
        (Complex.Gamma w)⁻¹ * deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) (1 - w) :=
    funext fun _ ↦ digammaPairDivGamma_apply _ _
  rw [hfun]
  exact (((((hq.const_mul _).fun_mul (hq.comp h1)).fun_sub
    (hqd.fun_mul (hq.comp h1))).fun_sub (hq.fun_mul (hqd.comp h1))))

private lemma continuousAt_legendreConnCoeff (a : ℂ) : ContinuousAt legendreConnCoeff a := by
  let f : ℂ → ℂ := fun w ↦ digammaPairDivGamma w (1 - w) ^ 2 - 1
  let s : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_digammaPairDivGamma_legendre.pow 2).sub (differentiable_const 1)
  have hs_diff : Differentiable ℂ s :=
    (Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))).const_mul _
  have hratio : ∀ w : ℂ, s w ≠ 0 → legendreConnCoeff w = f w / s w := fun w hw ↦ by
    have hs' : (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w) ≠ 0 := hw
    rw [legendreConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs']
    change f w * (Complex.Gamma w * Complex.Gamma (1 - w)) = f w / s w
    rw [div_eq_mul_inv]; congr 1
    have hinv : (Complex.Gamma w * Complex.Gamma (1 - w))⁻¹ = s w := by
      dsimp only [s]; rw [mul_inv, inv_Gamma_mul_Gamma_one_sub' w]
    rw [← hinv, inv_inv]
  by_cases hsa : s a = 0
  · obtain ⟨k, rfl⟩ := (sin_pi_mul_eq_zero_iff a).mp hsa
    have hfk : f (k : ℂ) = 0 := by
      dsimp only [f]; rw [digammaPairDivGamma_int_one_sub_sq k, sub_self]
    have hds_ne : deriv s (k : ℂ) ≠ 0 := by
      change deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) k ≠ 0
      rw [deriv_inv_pi_sin_pi_mul, cos_pi_mul_int_eq]; exact zpow_ne_zero k (by norm_num)
    have hten_f : Tendsto (fun w : ℂ ↦ (w - (k : ℂ))⁻¹ * (f w - f (k : ℂ)))
        (nhdsWithin (k : ℂ) {(k : ℂ)}ᶜ) (𝓝 (deriv f (k : ℂ))) :=
      (hasDerivAt_iff_tendsto_slope.mp (hf_diff (k : ℂ)).hasDerivAt).congr fun w ↦ by
        rw [slope_def_field, div_eq_inv_mul]
    have hten_s : Tendsto (fun w : ℂ ↦ (w - (k : ℂ))⁻¹ * (s w - s (k : ℂ)))
        (nhdsWithin (k : ℂ) {(k : ℂ)}ᶜ) (𝓝 (deriv s (k : ℂ))) :=
      (hasDerivAt_iff_tendsto_slope.mp (hs_diff (k : ℂ)).hasDerivAt).congr fun w ↦ by
        rw [slope_def_field, div_eq_inv_mul]
    have hdiv := hten_f.div hten_s hds_ne
    have hcompl : Tendsto legendreConnCoeff (nhdsWithin (k : ℂ) {(k : ℂ)}ᶜ)
        (𝓝 (legendreConnCoeff (k : ℂ))) := by
      have hval : deriv f (k : ℂ) / deriv s (k : ℂ) = legendreConnCoeff (k : ℂ) := by
        rw [legendreConnCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hsa h]
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      have hball : Metric.ball (k : ℂ) (1 / 2) ∈ 𝓝 (k : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [inter_mem (nhdsWithin_le_nhds hball) self_mem_nhdsWithin]
        with w ⟨hw_ball, hw_ne⟩
      have hw_nint : ∀ m : ℤ, w ≠ m := fun m hm ↦ by
        subst hm
        rcases eq_or_ne m k with rfl | hmk
        · exact hw_ne rfl
        · have hdist : (1 : ℝ) ≤ ‖(m : ℂ) - (k : ℂ)‖ := by
            rw [← Int.cast_sub, Complex.norm_intCast]
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmk)
          rw [Metric.mem_ball, dist_eq_norm] at hw_ball
          linarith
      have hsw : s w ≠ 0 := fun h ↦ by
        obtain ⟨m, hm⟩ := (sin_pi_mul_eq_zero_iff w).mp h; exact hw_nint m hm
      have hwk : w - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hw_ne
      dsimp only [Pi.div_apply]
      rw [hratio w hsw, hfk, hsa, sub_zero, sub_zero]
      field_simp [hwk, hsw]
    have hsup : 𝓝 (k : ℂ) = nhdsWithin (k : ℂ) {(k : ℂ)}ᶜ ⊔ pure (k : ℂ) := by
      rw [← nhdsWithin_univ, ← Set.compl_union_self {(k : ℂ)}, nhdsWithin_union,
        nhdsWithin_singleton]
    rw [ContinuousAt, hsup, tendsto_sup]
    exact ⟨hcompl, tendsto_pure_nhds _ _⟩
  · have hopen : IsOpen {w : ℂ | s w ≠ 0} := isOpen_ne.preimage hs_diff.continuous
    have hev : legendreConnCoeff =ᶠ[𝓝 a] fun w ↦ f w / s w := by
      filter_upwards [hopen.mem_nhds hsa] with w hw using hratio w hw
    exact ((hf_diff.continuous.continuousAt.div
      hs_diff.continuous.continuousAt hsa)).congr_of_eventuallyEq hev

/-- Evaluation of complex ascending Pochhammer polynomial at a real cast. -/
theorem ascPochhammer_eval_ofReal_eq' (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval r) := by
  induction n with | zero => simp | succ n ih => simp [ascPochhammer_succ_eval, ih]

/-- Norm bound for `ascPochhammer` on a disk of radius `R`. -/
theorem norm_ascPochhammer_eval_le (n : ℕ) {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(ascPochhammer ℂ n).eval z‖ ≤ (ascPochhammer ℝ n).eval R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖z + (n : ℂ)‖ ≤ R + (n : ℝ) := by
      have := norm_add_le z (n : ℂ); rw [Complex.norm_natCast] at this; linarith
    exact mul_le_mul ih h1 (norm_nonneg _) (ascPochhammer_pos n R hR |>.le)

/-- Norm bound for the derivative of `ascPochhammer` on a disk of radius `R ≥ 1`. -/
theorem norm_ascPochhammer_deriv_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(ascPochhammer ℂ n).derivative.eval z‖ ≤ (n : ℝ) * (ascPochhammer ℝ n).eval R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, derivative_mul, derivative_add, derivative_X, derivative_natCast,
      add_zero, eval_add, eval_mul, eval_mul, eval_one, mul_one, eval_add, eval_X, eval_natCast,
      ascPochhammer_succ_eval]
    have hRpos : 0 < R := by linarith
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval R := (ascPochhammer_pos n R hRpos).le
    have h1 : ‖z + (n : ℂ)‖ ≤ R + (n : ℝ) := by
      have := norm_add_le z (n : ℂ); rw [Complex.norm_natCast] at this; linarith
    have h2 := norm_ascPochhammer_eval_le n hRpos hz
    have hmul : (ascPochhammer ℝ n).eval R ≤ (ascPochhammer ℝ n).eval R * (R + (n : ℝ)) :=
      le_mul_of_one_le_right hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖(ascPochhammer ℂ n).derivative.eval z * (z + (n : ℂ)) + (ascPochhammer ℂ n).eval z‖
        ≤ ‖(ascPochhammer ℂ n).derivative.eval z‖ * ‖z + (n : ℂ)‖ +
            ‖(ascPochhammer ℂ n).eval z‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ((n : ℝ) * (ascPochhammer ℝ n).eval R) * (R + (n : ℝ)) +
            (ascPochhammer ℝ n).eval R := by gcongr
      _ ≤ (n : ℝ) * ((ascPochhammer ℝ n).eval R * (R + (n : ℝ))) +
            (ascPochhammer ℝ n).eval R * (R + (n : ℝ)) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ((ascPochhammer ℝ n).eval R * (R + (n : ℝ))) := by
            push_cast; ring

private lemma differentiable_ordinaryHypergeometric_legendre {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Differentiable ℂ (fun a : ℂ ↦ ordinaryHypergeometric a (1 - a) 1 (ξ : ℂ)) := fun a₀ ↦ by
  have hnorm : ‖(ξ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hξ.1.le]; exact hξ.2
  have hfun : (fun a : ℂ ↦ ordinaryHypergeometric a (1 - a) 1 (ξ : ℂ)) =
      fun a ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a (1 - a) 1 n * (ξ : ℂ) ^ n :=
    funext fun a ↦ (hasSum_ordinaryHypergeometric a (1 - a) 1 hnorm).tsum_eq.symm
  let R : ℝ := ‖a₀‖ + 2
  have hRpos : 0 < R := by positivity
  have hsum_f : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient R R (1 : ℝ) n * ‖(ξ : ℂ)‖ ^ n) := by
    have hs := (hasSum_ordinaryHypergeometric (R : ℂ) (R : ℂ) 1 hnorm).summable.norm
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
    have hpos1 : 0 ≤ (ascPochhammer ℝ n).eval R := (ascPochhammer_pos n R hRpos).le
    have hpos2 : 0 ≤ (ascPochhammer ℝ n).eval 1 := (ascPochhammer_pos n 1 zero_lt_one).le
    have hcast : (n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (R : ℂ) *
        (ascPochhammer ℂ n).eval (R : ℂ) * ((ascPochhammer ℂ n).eval 1)⁻¹ =
        (((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R *
          ((ascPochhammer ℝ n).eval 1)⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.ofReal_one, ascPochhammer_eval_ofReal_eq']
      rw [ascPochhammer_eval_ofReal_eq']; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd_f : DifferentiableOn ℂ (fun a ↦
      ∑' n : ℕ, ordinaryHypergeometricCoefficient a (1 - a) 1 n * (ξ : ℂ) ^ n)
      (Metric.ball a₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_f (fun n ↦ ?_) Metric.isOpen_ball
      (fun n a ha ↦ ?_)
    · have hfn : (fun a : ℂ ↦ ordinaryHypergeometricCoefficient a (1 - a) 1 n * (ξ : ℂ) ^ n) =
          fun a ↦ ((n ! : ℂ)⁻¹ * ((ascPochhammer ℂ n).eval 1)⁻¹ * (ξ : ℂ) ^ n) *
            ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a)) := funext fun a ↦ by
        simp only [ordinaryHypergeometricCoefficient]; ring
      rw [hfn]
      exact (((ascPochhammer ℂ n).differentiable.fun_mul
        ((ascPochhammer ℂ n).differentiable.comp
          ((differentiable_const 1).sub differentiable_id))).const_mul _).differentiableOn
    · rw [Metric.mem_ball, dist_eq_norm] at ha
      have ha_small : ‖a‖ ≤ ‖a₀‖ + 1 := by
        have := norm_add_le (a - a₀) a₀; rw [sub_add_cancel] at this; linarith
      have ha_le : ‖a‖ ≤ R := ha_small.trans (by dsimp only [R]; linarith)
      have h1a_le : ‖1 - a‖ ≤ R := by
        have := norm_sub_le (1 : ℂ) a; rw [norm_one] at this; dsimp only [R]; linarith
      rw [norm_mul, norm_pow, ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
      have h_eq : ‖(n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a) *
          ((ascPochhammer ℂ n).eval 1)⁻¹‖ ≤
          (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R *
            ((ascPochhammer ℝ n).eval 1)⁻¹ := by
        rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast,
          ascPochhammer_eval_one, ascPochhammer_eval_one, Complex.norm_natCast]
        have ha_n := norm_ascPochhammer_eval_le n hRpos ha_le
        have h1a_n := norm_ascPochhammer_eval_le n hRpos h1a_le
        have hposR : 0 ≤ (ascPochhammer ℝ n).eval R := (ascPochhammer_pos n R hRpos).le
        gcongr
      gcongr
  rw [hfun]
  exact hd_f.differentiableAt (Metric.ball_mem_nhds a₀ zero_lt_one)

private lemma differentiable_hgW20Ln_legendre {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Differentiable ℂ (fun a : ℂ ↦ hgW20Ln a (1 - a) ξ) := by
  have hf := differentiable_ordinaryHypergeometric_legendre hξ
  have hg : Differentiable ℂ (fun a : ℂ ↦
      ∑' n : ℕ, frobeniusLogCoeff a (1 - a) n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n) := fun a₀ ↦ by
    have hnorm : ‖(ξ : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hξ.1.le]; exact hξ.2
    let R : ℝ := ‖a₀‖ + 2
    have hR : 1 ≤ R := by linarith [norm_nonneg a₀]
    have hRpos : 0 < R := by linarith
    have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
      (fun z hz ↦ hasSum_ordinaryHypergeometric (R : ℂ) (R : ℂ) 1 hz)
      (z := ((‖(ξ : ℂ)‖ : ℝ) : ℂ))
      (by simpa [Complex.norm_real] using hnorm)).summable.norm.mul_left 4
    have hsum_g : Summable (fun n : ℕ ↦
        4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 / (n ! : ℝ) ^ 2 * ‖(ξ : ℂ)‖ ^ n) := by
      refine heul.congr fun n ↦ ?_
      have hpos : 0 ≤ ordinaryHypergeometricCoefficient R R (1 : ℝ) n := by
        simp only [ordinaryHypergeometricCoefficient]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (ascPochhammer_pos n R hRpos).le)
          (ascPochhammer_pos n R hRpos).le)
          (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
      have hcast : ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n =
          ((ordinaryHypergeometricCoefficient R R (1 : ℝ) n : ℝ) : ℂ) := by
        rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
        conv_lhs => rw [← Complex.ofReal_one, ascPochhammer_eval_ofReal_eq']
        rw [ascPochhammer_eval_ofReal_eq']; push_cast; rfl
      rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpos) (by positivity))]
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
      have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hn]
    have hd_g : DifferentiableOn ℂ (fun a ↦
        ∑' n : ℕ, frobeniusLogCoeff a (1 - a) n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n)
        (Metric.ball a₀ 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum_g (fun n ↦ ?_) Metric.isOpen_ball
        (fun n a ha ↦ ?_)
      · have hfn : (fun a : ℂ ↦ frobeniusLogCoeff a (1 - a) n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n) =
            fun a ↦ (((n ! : ℂ) ^ 2)⁻¹ * (ξ : ℂ) ^ n) *
              ((ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval (1 - a) +
                (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval (1 - a) -
                2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
                  (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a)) :=
            funext fun a ↦ by
          rw [frobeniusLogCoeff_eq_poly_deriv]; ring
        rw [hfn]
        have hsub : Differentiable ℂ (fun a : ℂ ↦ (1 : ℂ) - a) :=
          (differentiable_const 1).sub differentiable_id
        exact (((((ascPochhammer ℂ n).derivative.differentiable.fun_mul
          ((ascPochhammer ℂ n).differentiable.comp hsub)).fun_add
          ((ascPochhammer ℂ n).differentiable.fun_mul
            ((ascPochhammer ℂ n).derivative.differentiable.comp hsub))).fun_sub
          (((ascPochhammer ℂ n).differentiable.const_mul _).fun_mul
            ((ascPochhammer ℂ n).differentiable.comp hsub))).const_mul _).differentiableOn
      · rw [Metric.mem_ball, dist_eq_norm] at ha
        have ha_small : ‖a‖ ≤ ‖a₀‖ + 1 := by
          have := norm_add_le (a - a₀) a₀; rw [sub_add_cancel] at this; linarith
        have ha_le : ‖a‖ ≤ R := ha_small.trans (by dsimp only [R]; linarith)
        have h1a_le : ‖1 - a‖ ≤ R := by
          have := norm_sub_le (1 : ℂ) a; rw [norm_one] at this; dsimp only [R]; linarith
        have hpa := norm_ascPochhammer_eval_le n hRpos ha_le
        have hpb := norm_ascPochhammer_eval_le n hRpos h1a_le
        have hdpa := norm_ascPochhammer_deriv_le n hR ha_le
        have hdpb := norm_ascPochhammer_deriv_le n hR h1a_le
        have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
            (by simp : ∑ _j ∈ Finset.range n, (1 : ℝ) = n))
          rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl,
            Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
        have hposR := (ascPochhammer_pos n R hRpos).le
        have hfrob : ‖frobeniusLogCoeff a (1 - a) n‖ ≤
            4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 := by
          rw [frobeniusLogCoeff_eq_poly_deriv, sq]
          have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval (1 - a)‖ ≤
              (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
            rw [norm_mul, ← mul_assoc]; exact mul_le_mul hdpa hpb (norm_nonneg _) (by positivity)
          have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval (1 - a)‖ ≤
              (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
            rw [norm_mul]; exact (mul_le_mul hpa hdpb (norm_nonneg _) hposR).trans_eq (by ring)
          have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
              (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a)‖ ≤
              2 * (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
            exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
              hpa (norm_nonneg _) (by positivity)) hpb (norm_nonneg _)
              (by positivity)).trans_eq (by ring)
          exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
            (by linarith)
        rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        gcongr
    exact hd_g.differentiableAt (Metric.ball_mem_nhds a₀ zero_lt_one)
  have hfun : (fun a : ℂ ↦ hgW20Ln a (1 - a) ξ) =
      fun a ↦ ordinaryHypergeometric a (1 - a) 1 (ξ : ℂ) * (Real.log ξ : ℂ) +
        ∑' n : ℕ, frobeniusLogCoeff a (1 - a) n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n :=
    funext fun _ ↦ hgW20Ln_apply _ _ _
  rw [hfun]
  exact (hf.mul_const _).fun_add hg

/-- Entire connection formula for `jacobiY2ZeroNeg 0 z` across `a ∈ ℤ`. -/
theorem y2ZeroNeg_connection_legendre (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY2ZeroNeg 0 z x =
      legendreConnCoeff (jacobiParamA 0 0 (jacobiSigma 0 0 z)) * jacobiY1Pos 0 0 z x +
        digammaPairDivGamma (jacobiParamA 0 0 (jacobiSigma 0 0 z))
          (jacobiParamA 0 0 (-jacobiSigma 0 0 z)) * jacobiY2ZeroPos 0 z x := by
  let a : ℂ := jacobiParamA 0 0 (jacobiSigma 0 0 z)
  have h1a : 1 - a = jacobiParamA 0 0 (-jacobiSigma 0 0 z) := by
    simp only [a, jacobiParamA_apply]; ring
  rw [← h1a, jacobiY2ZeroNeg_apply, h1a, jacobiY1Pos_apply, jacobiY2ZeroPos_apply,
    ofReal_zero, add_zero, ← h1a]
  have hξ : (1 + x) / 2 ∈ Set.Ioo (0 : ℝ) 1 := mapsTo_half_one_add hx
  have hξ' : (1 - x) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnonint : ∀ w : ℂ, (∀ k : ℤ, w ≠ k) →
      hgW20Ln w (1 - w) ((1 + x) / 2) =
        legendreConnCoeff w * ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ) +
          digammaPairDivGamma w (1 - w) * hgW20Ln w (1 - w) ((1 - x) / 2) := by
    intro w hw
    have hleg := sin_mul_hgW21Ln_legendre_connection_entire w hξ'
    rw [hgW21Ln_legendre_eq_hgW20Ln_one_sub] at hleg
    have h11 : hgW10 w (1 - w) 1 ((1 - x) / 2) =
        ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ) := by
      rw [hgW10_apply]
    have h20 : hgW20Ln w (1 - w) (1 - (1 - x) / 2) = hgW20Ln w (1 - w) ((1 + x) / 2) := by
      congr 1; ring
    rw [h11, h20] at hleg
    have hs_ne : (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w) ≠ 0 := fun h ↦ by
      obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff w).mp h; exact hw k hk
    have hcoeff : (digammaPairDivGamma w (1 - w) ^ 2 - 1) *
        ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w))⁻¹ = legendreConnCoeff w := by
      rw [legendreConnCoeff_of_nonint hw, ← inv_Gamma_mul_Gamma_one_sub' w, mul_inv, inv_inv,
        inv_inv]
    apply mul_left_cancel₀ hs_ne
    calc ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) * hgW20Ln w (1 - w) ((1 + x) / 2)
        = (digammaPairDivGamma w (1 - w) ^ 2 - 1) *
            ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ) +
            digammaPairDivGamma w (1 - w) * ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) *
              hgW20Ln w (1 - w) ((1 - x) / 2) := hleg
      _ = ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * w)) *
            (legendreConnCoeff w * ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ) +
              digammaPairDivGamma w (1 - w) * hgW20Ln w (1 - w) ((1 - x) / 2)) := by
          rw [mul_add, ← mul_assoc, ← hcoeff]
          linear_combination -((digammaPairDivGamma w (1 - w) ^ 2 - 1) *
            ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ)) *
            (mul_inv_cancel₀ hs_ne)
  by_cases ha : ∀ k : ℤ, a ≠ k
  · exact hnonint a ha
  · push Not at ha
    obtain ⟨k, hk⟩ := ha
    let L : ℂ → ℂ := fun w ↦ hgW20Ln w (1 - w) ((1 + x) / 2)
    let R : ℂ → ℂ := fun w ↦ legendreConnCoeff w *
        ordinaryHypergeometric w (1 - w) 1 (((1 - x) / 2 : ℝ) : ℂ) +
        digammaPairDivGamma w (1 - w) * hgW20Ln w (1 - w) ((1 - x) / 2)
    have hL_cont : ContinuousAt L a := (differentiable_hgW20Ln_legendre hξ).continuous.continuousAt
    have hR_cont : ContinuousAt R a :=
      ((continuousAt_legendreConnCoeff a).mul
        (differentiable_ordinaryHypergeometric_legendre hξ').continuous.continuousAt).add
        ((differentiable_digammaPairDivGamma_legendre.continuous.continuousAt).mul
          ((differentiable_hgW20Ln_legendre hξ').continuous.continuousAt))
    have hev : L =ᶠ[nhdsWithin a {a}ᶜ] R := by
      have hball : Metric.ball a (1 / 2) ∈ 𝓝 a := Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [inter_mem (nhdsWithin_le_nhds hball) self_mem_nhdsWithin]
        with w ⟨hw_ball, hw_ne⟩
      refine hnonint w fun m hm ↦ ?_
      subst hm
      rcases eq_or_ne m k with rfl | hmk
      · exact hw_ne hk.symm
      · have hdist : (1 : ℝ) ≤ ‖(m : ℂ) - (k : ℂ)‖ := by
          rw [← Int.cast_sub, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmk)
        rw [Metric.mem_ball, dist_eq_norm, hk] at hw_ball
        linarith
    exact tendsto_nhds_unique (hL_cont.continuousWithinAt)
      (hR_cont.continuousWithinAt.congr' hev.symm)


end Papers.arxiv_2110_15913

end
