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
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2110_15913.JacobiRightConnections
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Frobenius Logarithmic Series Bounds and Euler Connection Identities

This module formalizes under standard Lean axioms asymptotic bounds for logarithmic Frobenius
solutions near `ξ = 0`, Euler transformation identities for negative `β`, and right-endpoint
Wronskian limits of `(1 + x)^{-β} y_{2,0,-β,+1}` used in the `α = 0, β ≠ 0` connection limit.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Appendix C
  (`\lb{sC}`, `(C.15)`).

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

private lemma cpow_neg_mul_half_one_add (β : ℝ) {x : ℝ} (hx : -1 < x) :
    ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * (1 - (((1 - x) / 2 : ℝ) : ℂ)) ^ (β : ℂ) =
      (2 : ℂ) ^ (-(β : ℂ)) := by
  have h1x : 0 < 1 + x := by linarith
  have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1x.ne'
  have hsub : 1 - (((1 - x) / 2 : ℝ) : ℂ) = (((1 + x) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, show (1 + x) / 2 = 2⁻¹ * (1 + x) by ring, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num) h1x.le, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (by norm_num), ← Complex.cpow_neg]
  calc ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        ((2 : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (β : ℂ))
      = (2 : ℂ) ^ (-(β : ℂ)) * (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          ((1 + x : ℝ) : ℂ) ^ (β : ℂ)) := by ring
    _ = (2 : ℂ) ^ (-(β : ℂ)) * 1 := by
        rw [← Complex.cpow_add _ _ hx1_ne, neg_add_cancel, Complex.cpow_zero]
    _ = (2 : ℂ) ^ (-(β : ℂ)) := mul_one _

/-- Euler transformation identity for `(1 + x)^{-β} * jacobiY1Pos α (-β)`. -/
theorem cpow_mul_jacobiY1Pos_neg_beta {α : ℝ} (hα : -1 < α) (β : ℝ) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY1Pos α (-β) (z + ((1 + α) * β : ℝ)) x =
      (2 : ℂ) ^ (-(β : ℂ)) * jacobiY1Pos α β z x := by
  have hc := add_one_add_nat_ne_zero hα
  have hnorm : ‖(((1 - x) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
  have hsig : jacobiSigma α (-β) (z + ((1 + α) * β : ℝ)) = jacobiSigma α β z :=
    (jacobiSigma_neg_right α β z).symm
  rw [jacobiY1Pos_apply, jacobiY1Pos_apply, hsig]
  simp only [Complex.ofReal_neg] at *
  have heul := Complex.ordinaryHypergeometric_euler_transform
    (jacobiParamA α (-(β : ℂ)) (jacobiSigma α β z))
    (jacobiParamA α (-(β : ℂ)) (-jacobiSigma α β z)) hc hnorm
  have hc_ab : 1 + (α : ℂ) - jacobiParamA α (-(β : ℂ)) (jacobiSigma α β z) -
      jacobiParamA α (-(β : ℂ)) (-jacobiSigma α β z) = (β : ℂ) := by
    rw [sub_sub, jacobiParamA_add_neg]; ring
  have hca : 1 + (α : ℂ) - jacobiParamA α (-(β : ℂ)) (jacobiSigma α β z) =
      jacobiParamA α β (-jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  have hcb : 1 + (α : ℂ) - jacobiParamA α (-(β : ℂ)) (-jacobiSigma α β z) =
      jacobiParamA α β (jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  rw [heul, hc_ab, hca, hcb, ordinaryHypergeometric_symm (jacobiParamA α β (-jacobiSigma α β z)),
    ← mul_assoc, cpow_neg_mul_half_one_add β hx.1]

private lemma cpow_mul_jacobiY2Pos_neg_beta {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hα0 : α ≠ 0)
    (β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY2Pos α (-β) (z + ((1 + α) * β : ℝ)) x =
      (2 : ℂ) ^ (-(β : ℂ)) * jacobiY2Pos α β z x := by
  have hc : ∀ n : ℕ, 1 - (α : ℂ) + n ≠ 0 := fun n h ↦ by
    have hr : 1 - α + (n : ℝ) = 0 := by exact_mod_cast h
    linarith [hα.2, Nat.cast_nonneg (α := ℝ) n]
  have hnorm : ‖(((1 - x) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
  have hsig : jacobiSigma α (-β) (z + ((1 + α) * β : ℝ)) = jacobiSigma α β z :=
    (jacobiSigma_neg_right α β z).symm
  rw [jacobiY2Pos_of_ne_zero hα0, jacobiY2Pos_of_ne_zero hα0, hsig]
  simp only [Complex.ofReal_neg] at *
  have heul := Complex.ordinaryHypergeometric_euler_transform
    (jacobiParamA (-α) (-(β : ℂ)) (jacobiSigma α β z))
    (jacobiParamA (-α) (-(β : ℂ)) (-jacobiSigma α β z)) hc hnorm
  have hc_ab : 1 - (α : ℂ) - jacobiParamA (-α) (-(β : ℂ)) (jacobiSigma α β z) -
      jacobiParamA (-α) (-(β : ℂ)) (-jacobiSigma α β z) = (β : ℂ) := by
    rw [sub_sub, jacobiParamA_add_neg]; ring
  have hca : 1 - (α : ℂ) - jacobiParamA (-α) (-(β : ℂ)) (jacobiSigma α β z) =
      jacobiParamA (-α) β (-jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  have hcb : 1 - (α : ℂ) - jacobiParamA (-α) (-(β : ℂ)) (-jacobiSigma α β z) =
      jacobiParamA (-α) β (jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  rw [heul, hc_ab, hca, hcb,
    ordinaryHypergeometric_symm (jacobiParamA (-α) β (-jacobiSigma α β z))]
  have hc0 := cpow_neg_mul_half_one_add β hx.1
  linear_combination (((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
    ordinaryHypergeometric (jacobiParamA (-α) β (jacobiSigma α β z))
      (jacobiParamA (-α) β (-jacobiSigma α β z)) (1 - (α : ℂ)) (((1 - x) / 2 : ℝ) : ℂ)) * hc0

/-- Connection formula expressing `jacobiY2Neg` in right Frobenius solutions (`α, β ≠ 0`). -/
theorem y2Neg_connection_alpha_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hα0 : α ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY2Neg α β z x =
      ((2 : ℂ) ^ (-(β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
        (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
          Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))) * jacobiY1Pos α β z x +
      ((2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (α : ℂ) /
        (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
          Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))) * jacobiY2Pos α β z x := by
  have hmβ : -β ∈ Set.Ioo (-1) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hsig : jacobiSigma α (-β) (z + ((1 + α) * β : ℝ)) = jacobiSigma α β z :=
    (jacobiSigma_neg_right α β z).symm
  rw [y2Neg_connection_of_y1Neg α hβ0,
    y1Neg_connection_alpha_ne_zero hα hα0 hmβ (z + ((1 + α) * β : ℝ)) hx, hsig]
  have h1 := cpow_mul_jacobiY1Pos_neg_beta hα.1 β z hx
  have h2 := cpow_mul_jacobiY2Pos_neg_beta hα hα0 β z hx
  have h2pow : (2 : ℂ) ^ ((α : ℂ) - (β : ℂ)) = (2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  simp only [Complex.ofReal_neg, ← sub_eq_add_neg]
  rw [h2pow]
  linear_combination
    (Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (-(α : ℂ)) /
      (Complex.Gamma (jacobiParamA (-α) (-β) (jacobiSigma α β z)) *
        Complex.Gamma (jacobiParamA (-α) (-β) (-jacobiSigma α β z)))) * h1 +
    ((2 : ℂ) ^ (α : ℂ) * Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (α : ℂ) /
      (Complex.Gamma (jacobiParamA α (-β) (jacobiSigma α β z)) *
        Complex.Gamma (jacobiParamA α (-β) (-jacobiSigma α β z)))) * h2

private lemma isBigO_frobeniusLogSeries_zero (a b : ℂ) :
    (fun ξ : ℝ ↦ ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ξ : ℝ ↦ ξ) := by
  let R : ℝ := ‖a‖ + ‖b‖ + 2
  have hR : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg a, norm_nonneg b]
  have hRpos : 0 < R := by linarith
  have haR : ‖a‖ ≤ R := by dsimp only [R]; linarith [norm_nonneg b]
  have hbR : ‖b‖ ≤ R := by dsimp only [R]; linarith [norm_nonneg a]
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
  have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
    (fun z hz ↦ hasSum_ordinaryHypergeometric (R : ℂ) (R : ℂ) 1 hz)
    (z := ((1 / 2 : ℝ) : ℂ)) hhalf).summable.norm.mul_left 4
  have hsum_bd : Summable (fun n : ℕ ↦
      4 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R ^ 2 /
        (((n + 1)! : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n) := by
    have hsum0 : Summable (fun n : ℕ ↦
        4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 / (n ! : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by
      refine heul.congr fun n ↦ ?_
      have hpos : 0 ≤ ordinaryHypergeometricCoefficient R R (1 : ℝ) n := by
        simp only [ordinaryHypergeometricCoefficient]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (ascPochhammer_pos n R hRpos).le) (ascPochhammer_pos n R hRpos).le)
          (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
      have hcast : ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n =
          ((ordinaryHypergeometricCoefficient R R (1 : ℝ) n : ℝ) : ℂ) := by
        rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
        conv_lhs => rw [← Complex.ofReal_one, ascPochhammer_eval_ofReal_eq']
        rw [ascPochhammer_eval_ofReal_eq']; push_cast; rfl
      rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
      have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hn]
    refine (((summable_nat_add_iff 1).mpr hsum0).mul_left 2).congr fun n ↦ ?_
    rw [pow_succ]; ring
  set C : ℝ := ∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R ^ 2 /
      (((n + 1)! : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n
  refine IsBigO.of_bound C ?_
  have hlt : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt] with ξ hξ0 hξ12
  have hξ_pos : 0 < ξ := mem_Ioi.mp hξ0
  have hξ_le : ξ ≤ 1 / 2 := (mem_Iio.mp hξ12).le
  have hfrob : ∀ n : ℕ, ‖frobeniusLogCoeff a b n‖ ≤
      4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 := fun n ↦ by
    have hpa := norm_ascPochhammer_eval_le n hRpos haR
    have hpb := norm_ascPochhammer_eval_le n hRpos hbR
    have hdpa := norm_ascPochhammer_deriv_le n hR haR
    have hdpb := norm_ascPochhammer_deriv_le n hR hbR
    have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by simp : ∑ _j ∈ Finset.range n, (1 : ℝ) = n))
      rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
    have hposR := (ascPochhammer_pos n R hRpos).le
    rw [frobeniusLogCoeff_eq_poly_deriv, sq]
    have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul, ← mul_assoc]; exact mul_le_mul hdpa hpb (norm_nonneg _) (by positivity)
    have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul]; exact (mul_le_mul hpa hdpb (norm_nonneg _) hposR).trans_eq (by ring)
    have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤
        2 * (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
        hpa (norm_nonneg _) (by positivity)) hpb (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
  have hbd : ∀ n : ℕ, ‖frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) *
      (ξ : ℂ) ^ (n + 1)‖ ≤
      ξ * (4 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R ^ 2 /
        (((n + 1)! : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hξ_pos.le, pow_succ]
    have h1 := hfrob (n + 1)
    have h2 : ξ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hξ_pos.le hξ_le n
    have hposR : 0 ≤ (ascPochhammer ℝ (n + 1)).eval R := (ascPochhammer_pos _ R hRpos).le
    calc ‖frobeniusLogCoeff a b (n + 1)‖ / ((n + 1)! : ℝ) ^ 2 * (ξ ^ n * ξ)
        ≤ (4 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R ^ 2) /
            ((n + 1)! : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n * ξ) := by gcongr
      _ = _ := by ring
  have hsum_tail : Summable (fun n : ℕ ↦
      ‖frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1)‖) :=
    (hsum_bd.mul_left ξ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hsum_all : Summable (fun n : ℕ ↦
      frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n) :=
    (summable_nat_add_iff 1).mp hsum_tail.of_norm
  have hsplit : (∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n) =
      ∑' n : ℕ, frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) := by
    rw [← hsum_all.sum_add_tsum_nat_add 1, Finset.sum_range_one, frobeniusLogCoeff_zero,
      zero_div, zero_mul, zero_add]
  rw [hsplit, Real.norm_of_nonneg hξ_pos.le]
  calc ‖∑' n : ℕ, frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) *
          (ξ : ℂ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum_tail
    _ ≤ ∑' n : ℕ, ξ * (4 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R ^ 2 /
          (((n + 1)! : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n) :=
        hsum_tail.tsum_mono (hsum_bd.mul_left ξ) hbd
    _ = C * ξ := by rw [tsum_mul_left, mul_comm]

private lemma tendsto_log_mul_rpow_nhdsGT_zero' {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ Real.log t * t ^ q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ -(Real.log (t⁻¹) / (t⁻¹) ^ q)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using
      ((isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero).neg
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.log_inv, Real.inv_rpow ht.le, div_inv_eq_mul, neg_mul, neg_neg]

private lemma tendsto_log_sq_mul_id_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t ^ 2 * t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h0 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).pow
    (by norm_num : 0 < 2)).tendsto_div_nhds_zero
  refine (h0.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_apply]
  rw [Real.log_inv, neg_sq, ← Real.rpow_natCast (t⁻¹ ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (inv_nonneg.mpr ht.le), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one, div_inv_eq_mul]

private lemma tendsto_hgW20Ln_sub_log_zero (a b : ℂ) :
    Tendsto (fun ξ : ℝ ↦ hgW20Ln a b ξ - (Real.log ξ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hana : AnalyticAt ℂ (ordinaryHypergeometric (𝔸 := ℂ) a b 1) 0 :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b 1 0 (by simp)
  have h0 : ordinaryHypergeometric (𝔸 := ℂ) a b 1 0 = 1 := by simp
  have h0_tend : Tendsto (fun ξ : ℝ ↦ (ξ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0)
  have hbo : (fun ξ : ℝ ↦ ordinaryHypergeometric a b 1 (ξ : ℂ) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ξ : ℝ ↦ ξ) := by
    have hO := (hana.differentiableAt.isBigO_sub).comp_tendsto h0_tend
    simp only [h0, sub_zero, Function.comp_def] at hO
    have hcast : (fun ξ : ℝ ↦ (ξ : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ξ : ℝ ↦ ξ) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun ξ ↦ by rw [one_mul, Complex.norm_real])
    exact hO.trans hcast
  have hlog : Tendsto (fun ξ : ℝ ↦ Real.log ξ * ξ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero' one_pos).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ξ _; rw [Real.rpow_one])
  have hfirst : Tendsto (fun ξ : ℝ ↦ (ordinaryHypergeometric a b 1 (ξ : ℂ) - 1) * (Real.log ξ : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hlog_bd : (fun ξ : ℝ ↦ (Real.log ξ : ℂ))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ξ : ℝ ↦ Real.log ξ) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun ξ ↦ by rw [one_mul, Complex.norm_real])
    exact (hbo.mul hlog_bd).trans_tendsto (hlog.congr fun ξ ↦ mul_comm _ _)
  have hsecond : Tendsto (fun ξ : ℝ ↦ ∑' n : ℕ,
      frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (isBigO_frobeniusLogSeries_zero a b).trans_tendsto
      ((continuous_id.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0))
  simpa only [add_zero] using (hfirst.add hsecond).congr fun ξ ↦ by
    rw [hgW20Ln_apply]; ring

private lemma tendsto_half_one_sub_nhdsWithin_one :
    Tendsto (fun x : ℝ ↦ (1 - x) / 2) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 - x) / 2) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (1 - x) / 2) :=
      (continuous_const.sub continuous_id).div_const 2
    simpa only [sub_self, zero_div] using
      (hc.tendsto 1).mono_left (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ 𝓝 1)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (by linarith [mem_Iio.mp hx])

private lemma tendsto_one_sub_nhdsWithin_one :
    Tendsto (fun x : ℝ ↦ (1 - x : ℝ)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ ↦ (1 - x : ℝ)) := continuous_const.sub continuous_id
  simpa only [sub_self] using
    (hc.tendsto 1).mono_left (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ 𝓝 1)

private lemma tendsto_one_sub_mul_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * jacobiY2ZeroPos β z x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
  let a := jacobiParamA 0 β (jacobiSigma 0 β z)
  let b := jacobiParamA 0 β (-jacobiSigma 0 β z)
  have hsub := (tendsto_hgW20Ln_sub_log_zero a b).comp tendsto_half_one_sub_nhdsWithin_one
  have h1x : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_sub_nhdsWithin_one
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun x ↦ rfl
  have hlog : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * (Real.log ((1 - x) / 2) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hr := ((tendsto_log_mul_rpow_nhdsGT_zero' one_pos).comp
      tendsto_half_one_sub_nhdsWithin_one).const_mul (2 : ℝ)
    rw [mul_zero] at hr
    have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
    rw [Complex.ofReal_zero] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one]
    push_cast; ring
  have htot := (h1x.mul hsub).add hlog
  rw [mul_zero, add_zero] at htot
  exact htot.congr fun x ↦ by
    dsimp only [Function.comp_apply]; rw [jacobiY2ZeroPos_apply]; ring

private lemma hasDerivAt_one_add_cpow (q : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (q : ℂ))
      ((q : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((q : ℂ) - 1)) x := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (q : ℂ))
      ((q : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((q : ℂ) - 1)) (1 + x) :=
    (Complex.hasStrictDerivAt_cpow_const (c := (q : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr (by linarith))).hasDerivAt.comp_ofReal
  have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  simpa only [Function.comp_def, one_smul] using h0.scomp x hid

/-- Right-endpoint boundary limit of `(1 + x)^{-β} * jacobiY2ZeroPos (-β)` at `α = 0`. -/
theorem tendsto_jacobiWronskIntegrandPos_cpow_y2ZeroPos (β : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos 0 β (fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiY2ZeroPos (-β) (z + (β : ℝ)) x)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 2) := by
  let w : ℝ → ℂ := fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY2ZeroPos (-β) (z + (β : ℝ)) x
  have hc_pos : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (β : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((2 : ℂ) ^ (β : ℂ))) := by
    have hbase : Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin 1 (Set.Iio 1)) (𝓝 (2 : ℝ)) := by
      have hc : Continuous (fun x : ℝ ↦ (1 + x : ℝ)) := continuous_const.add continuous_id
      simpa only [one_add_one_eq_two] using
        (hc.tendsto 1).mono_left (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ 𝓝 1)
    have hr := hbase.rpow (tendsto_const_nhds (x := β)) (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
    have hc := (Complex.continuous_ofReal.tendsto ((2 : ℝ) ^ β)).comp hr
    rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_cpow (by linarith [hx.1])]
  have h1 : Tendsto (fun x : ℝ ↦ (β : ℂ) * ((1 - x : ℝ) : ℂ) *
      jacobiY2ZeroPos (-β) (z + (β : ℝ)) x) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      tendsto_const_nhds.mul (tendsto_one_sub_mul_jacobiY2ZeroPos (-β) (z + (β : ℝ)))
  have h2 := hc_pos.mul (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos (-β) (z + (β : ℝ)))
  have h2val : (2 : ℂ) ^ (β : ℂ) * (2 : ℂ) ^ (((-β : ℝ) : ℂ) + 1) = 2 := by
    rw [Complex.ofReal_neg, ← Complex.cpow_add _ _ two_ne_zero,
      show (β : ℂ) + (-(β : ℂ) + 1) = 1 by ring, Complex.cpow_one]
  rw [h2val] at h2
  have htot := h1.add h2; rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
  have hx1_pos : 0 < 1 + x := by linarith [hx.1]
  have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1_pos.ne'
  have hp_diff : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)))
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) x := by
    simpa only [Complex.ofReal_neg] using hasDerivAt_one_add_cpow (-β) hx.1
  have hy2_diff : HasDerivAt (jacobiY2ZeroPos (-β) (z + (β : ℝ)))
      (deriv (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x) x :=
    ((differentiableOn_jacobiY2ZeroPos_Ioo (-β) (z + (β : ℝ)) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hdw : deriv w x =
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) * jacobiY2ZeroPos (-β) (z + (β : ℝ)) x +
        ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * deriv (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x :=
    (hp_diff.mul hy2_diff).deriv
  have hP0β : (jacobiP 0 β x : ℂ) = ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [jacobiP_apply, zero_add, Real.rpow_one, Complex.ofReal_mul,
      Complex.ofReal_cpow hx1_pos.le]; push_cast; rfl
  have hP0mβ : (jacobiP 0 (-β) x : ℂ) =
      ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) + 1) := by
    rw [jacobiP_apply, zero_add, Real.rpow_one, Complex.ofReal_mul,
      Complex.ofReal_cpow hx1_pos.le]; push_cast; rfl
  have hc1 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hx1_ne, show (β : ℂ) + 1 + (-(β : ℂ) - 1) = 0 by ring,
      Complex.cpow_zero]
  have hc2 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
      ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) + 1) := by
    rw [← Complex.cpow_add _ _ hx1_ne, ← Complex.cpow_add _ _ hx1_ne]; congr 1; ring
  rw [jacobiWronskIntegrandPos_apply, jacobiWronskIntegrandPos_apply]
  simp only [jacobiPrincipalPos_apply, jacobiPrincipalPosQuasi_apply, lt_irrefl, ↓reduceIte,
    Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_sub]
  rw [hdw, hP0β, hP0mβ]
  linear_combination
    (-(β : ℂ) * ((1 - x : ℝ) : ℂ) * jacobiY2ZeroPos (-β) (z + (β : ℝ)) x) * hc1 +
    (((1 - x : ℝ) : ℂ) * deriv (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x) * hc2

/-- Right-endpoint derivative limit of `(1 + x)^{-β} * jacobiY2ZeroPos (-β)` at `α = 0`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_cpow_y2ZeroPos (β : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos 0 β (fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiY2ZeroPos (-β) (z + (β : ℝ)) x)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
  let w : ℝ → ℂ := fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY2ZeroPos (-β) (z + (β : ℝ)) x
  let A : ℝ → ℂ := fun x ↦ (jacobiP 0 (-β) x : ℂ) * deriv (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x
  let Y : ℝ → ℂ := jacobiY2ZeroPos (-β) (z + (β : ℝ))
  have hA : Tendsto A (nhdsWithin 1 (Set.Iio 1)) (𝓝 (-((2 : ℂ) ^ (-(β : ℂ) + 1)))) := by
    have ht := (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos (-β) (z + (β : ℝ))).neg
    rw [Complex.ofReal_neg] at ht
    refine ht.congr fun x ↦ ?_
    simp only [A, jacobiWronskIntegrandPos_apply, jacobiPrincipalPos_apply,
      jacobiPrincipalPosQuasi_apply, lt_irrefl, ↓reduceIte, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, one_mul, zero_sub, neg_neg]
  have h0mβ : Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (-(β : ℂ)) *
      jacobiWronskPrimeIntegrandPos 0 (-β) (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroPos (-β)
        (z + (β : ℝ)))
  have hdiff_log : ∀ γ : ℝ, Tendsto (fun x : ℝ ↦ (jacobiY2ZeroPos γ 0 x).re -
      Real.log ((1 - x) / 2)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := fun γ ↦ by
    have hre := (Complex.continuous_re.tendsto 0).comp
      ((tendsto_hgW20Ln_sub_log_zero (jacobiParamA 0 γ (jacobiSigma 0 γ 0))
        (jacobiParamA 0 γ (-jacobiSigma 0 γ 0))).comp tendsto_half_one_sub_nhdsWithin_one)
    rw [Complex.zero_re] at hre
    exact hre.congr fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.sub_re, Complex.ofReal_re, jacobiY2ZeroPos_apply]
  have hre_diff : Tendsto (fun x : ℝ ↦ (((jacobiY2ZeroPos β 0 x).re -
      (jacobiY2ZeroPos (-β) 0 x).re : ℝ) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hr := (hdiff_log β).sub (hdiff_log (-β))
    rw [sub_self] at hr
    have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun x ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  have hpow_O : ∀ q : ℝ, (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (q : ℂ) - (2 : ℂ) ^ (q : ℂ))
      =O[nhdsWithin 1 (Set.Iio 1)] (fun x : ℝ ↦ 1 - x) := fun q ↦ by
    have hd : DifferentiableAt ℝ (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (q : ℂ)) 1 :=
      (hasDerivAt_one_add_cpow q (by norm_num)).differentiableAt
    have hO := hd.isBigO_sub.mono (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ 𝓝 1)
    have h2q : ((1 + (1 : ℝ) : ℝ) : ℂ) ^ (q : ℂ) = (2 : ℂ) ^ (q : ℂ) := by norm_num
    rw [h2q] at hO
    exact hO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]))
  have hlog_sub1 : Tendsto (fun x : ℝ ↦ (1 - x : ℝ) * Real.log ((1 - x) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hr := ((tendsto_log_mul_rpow_nhdsGT_zero' one_pos).comp
      tendsto_half_one_sub_nhdsWithin_one).const_mul (2 : ℝ)
    rw [mul_zero] at hr
    exact hr.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [Real.rpow_one]; ring
  have hlog_sq_sub1 : Tendsto (fun x : ℝ ↦ (1 - x : ℝ) * Real.log ((1 - x) / 2) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hr := (tendsto_log_sq_mul_id_nhdsGT_zero.comp
      tendsto_half_one_sub_nhdsWithin_one).const_mul (2 : ℝ)
    rw [mul_zero] at hr
    exact hr.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
  have hY_sub : Tendsto (fun x : ℝ ↦ Y x - (Real.log ((1 - x) / 2) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) :=
    (tendsto_hgW20Ln_sub_log_zero _ _).comp tendsto_half_one_sub_nhdsWithin_one
  have h1x_Y : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * Y x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) :=
    tendsto_one_sub_mul_jacobiY2ZeroPos (-β) (z + (β : ℝ))
  have h1x_Y_log : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * (Y x *
      ((jacobiY2ZeroPos β 0 x).re : ℂ))) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hlog1 : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * (Real.log ((1 - x) / 2) : ℂ) ^ 2)
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hlog_sq_sub1
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun x ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
    have hre_div : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * Y x *
        (((jacobiY2ZeroPos β 0 x).re - Real.log ((1 - x) / 2) : ℝ) : ℂ))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hdiff_log β)
      rw [Complex.ofReal_zero] at hc
      have hm := h1x_Y.mul hc
      rw [mul_zero] at hm
      exact hm.congr fun x ↦ rfl
    have hY_re : Tendsto (fun x : ℝ ↦ (Y x - (Real.log ((1 - x) / 2) : ℂ)) *
        (((1 - x : ℝ) : ℂ) * (Real.log ((1 - x) / 2) : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have hl : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * (Real.log ((1 - x) / 2) : ℂ))
          (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hlog_sub1
        rw [Complex.ofReal_zero] at hc
        exact hc.congr fun x ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
      simpa only [mul_zero] using hY_sub.mul hl
    have htot := (hre_div.add hY_re).add hlog1
    rw [zero_add, zero_add] at htot
    exact htot.congr fun x ↦ by push_cast; ring
  have hterm1 : Tendsto (fun x : ℝ ↦ ((((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) -
      (2 : ℂ) ^ (-(β : ℂ))) * Y x)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hO := (hpow_O (-β)).congr' (Eventually.of_forall fun x ↦ by
      rw [Complex.ofReal_neg]) (Eventually.of_forall fun _ ↦ rfl)
    have ht1 : Tendsto (fun x : ℝ ↦ (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) - (2 : ℂ) ^ (-(β : ℂ))) *
        (Y x - (Real.log ((1 - x) / 2) : ℂ))) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      simpa only [mul_zero] using (hO.trans_tendsto tendsto_one_sub_nhdsWithin_one).mul hY_sub
    have ht2 : Tendsto (fun x : ℝ ↦ (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) - (2 : ℂ) ^ (-(β : ℂ))) *
        (Real.log ((1 - x) / 2) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) :=
      (hO.mul (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, one_mul]))).trans_tendsto hlog_sub1
    simpa only [add_zero] using (ht1.add ht2).congr fun x ↦ by ring
  have hterm2 : Tendsto (fun x : ℝ ↦ ((1 / 2 : ℂ) * (((jacobiY2ZeroPos β 0 x).re -
      (jacobiY2ZeroPos (-β) 0 x).re : ℝ) : ℂ) * A x)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hre_diff).mul hA
  have hterm3 : Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (-(β : ℂ) - 1) *
      (((1 + x : ℝ) : ℂ) ^ (β : ℂ) - (2 : ℂ) ^ (β : ℂ)) *
      ((jacobiY2ZeroPos β 0 x).re : ℂ) * A x) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hpre : Tendsto (fun x : ℝ ↦ ((((1 + x : ℝ) : ℂ) ^ (β : ℂ) - (2 : ℂ) ^ (β : ℂ)) *
        ((jacobiY2ZeroPos β 0 x).re : ℂ))) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (((1 + x : ℝ) : ℂ) ^ (β : ℂ) - (2 : ℂ) ^ (β : ℂ)) *
          (((jacobiY2ZeroPos β 0 x).re - Real.log ((1 - x) / 2) : ℝ) : ℂ))
          (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hdiff_log β)
        rw [Complex.ofReal_zero] at hc
        have hm := ((hpow_O β).trans_tendsto tendsto_one_sub_nhdsWithin_one).mul hc
        rw [mul_zero] at hm
        exact hm.congr fun x ↦ rfl
      have h2 : Tendsto (fun x : ℝ ↦ (((1 + x : ℝ) : ℂ) ^ (β : ℂ) - (2 : ℂ) ^ (β : ℂ)) *
          (Real.log ((1 - x) / 2) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) :=
        ((hpow_O β).mul (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, one_mul]))).trans_tendsto hlog_sub1
      simpa only [add_zero] using (h1.add h2).congr fun x ↦ by push_cast; ring
    have hprod := (tendsto_const_nhds (x := (2 : ℂ) ^ (-(β : ℂ) - 1)).mul hpre).mul hA
    rw [mul_zero, zero_mul] at hprod
    exact hprod.congr fun x ↦ by ring
  have hterm4 : Tendsto (fun x : ℝ ↦ -((2 : ℂ) ^ (-(β : ℂ) - 1) * (β : ℂ) *
      ((1 - x : ℝ) : ℂ) * Y x * ((jacobiY2ZeroPos β 0 x).re : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := (2 : ℂ) ^ (-(β : ℂ) - 1) * (β : ℂ)).mul h1x_Y_log).neg
    rw [mul_zero, neg_zero] at hm
    exact hm.congr fun x ↦ by ring
  have htot := (((h0mβ.add hterm1).add hterm2).add hterm3).add hterm4
  simp only [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
  have hx1_pos : 0 < 1 + x := by linarith [hx.1]
  have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1_pos.ne'
  have hmx : -x ∈ Set.Ioo (-1) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnp_val : ∀ γ : ℝ, (jacobiNonprincipalPos 0 γ x : ℂ) =
      (2 : ℂ) ^ (-(γ : ℂ) - 1) * ((jacobiY2ZeroPos γ 0 x).re : ℂ) := fun γ ↦ by
    rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
      jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, jacobiY2ZeroPos_eq_jacobiY2ZeroNeg,
      Complex.ofReal_neg]
    push_cast
    rw [Complex.ofReal_cpow two_pos.le]; push_cast; ring
  have hnpq_val : ∀ γ : ℝ, (jacobiNonprincipalPosQuasi 0 γ x : ℂ) = -1 := fun γ ↦ by
    rw [jacobiNonprincipalPosQuasi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
      jacobiNonprincipalNegQuasi_eq_neg_one γ le_rfl hmx, Complex.ofReal_neg, Complex.ofReal_one]
  have hp_diff : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)))
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) x := by
    simpa only [Complex.ofReal_neg] using hasDerivAt_one_add_cpow (-β) hx.1
  have hy2_diff : HasDerivAt Y (deriv Y x) x :=
    ((differentiableOn_jacobiY2ZeroPos_Ioo (-β) (z + (β : ℝ)) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hdw : deriv w x =
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) * Y x +
        ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * deriv Y x :=
    (hp_diff.mul hy2_diff).deriv
  have hP0β : (jacobiP 0 β x : ℂ) = ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [jacobiP_apply, zero_add, Real.rpow_one, Complex.ofReal_mul,
      Complex.ofReal_cpow hx1_pos.le]; push_cast; rfl
  have hP0mβ : (jacobiP 0 (-β) x : ℂ) =
      ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) + 1) := by
    rw [jacobiP_apply, zero_add, Real.rpow_one, Complex.ofReal_mul,
      Complex.ofReal_cpow hx1_pos.le]; push_cast; rfl
  have hc1 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hx1_ne, show (β : ℂ) + 1 + (-(β : ℂ) - 1) = 0 by ring,
      Complex.cpow_zero]
  have hc2 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
      ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) + 1) := by
    rw [← Complex.cpow_add _ _ hx1_ne, ← Complex.cpow_add _ _ hx1_ne]; congr 1; ring
  have h2pow1 : (2 : ℂ) ^ (-(β : ℂ) - 1) * (2 : ℂ) ^ (β : ℂ) = 1 / 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, show -(β : ℂ) - 1 + (β : ℂ) = -1 by ring,
      Complex.cpow_neg_one]; norm_num
  have h2pow2 : (2 : ℂ) ^ (-(β : ℂ)) * (2 : ℂ) ^ (-((-β : ℝ) : ℂ) - 1) = 1 / 2 := by
    rw [Complex.ofReal_neg, neg_neg, ← Complex.cpow_add _ _ two_ne_zero,
      show -(β : ℂ) + ((β : ℂ) - 1) = -1 by ring, Complex.cpow_neg_one]; norm_num
  rw [jacobiWronskPrimeIntegrandPos_apply, jacobiWronskPrimeIntegrandPos_apply,
    hnp_val β, hnp_val (-β), hnpq_val β, hnpq_val (-β), hdw, hP0β]
  dsimp only [A, Y, w]
  have hAw : ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
      ((-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) * Y x +
        ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * deriv Y x) =
      -(β : ℂ) * ((1 - x : ℝ) : ℂ) * Y x + ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * A x := by
    dsimp only [A]; rw [hP0mβ]
    linear_combination (-(β : ℂ) * ((1 - x : ℝ) : ℂ) * Y x) * hc1 +
      (((1 - x : ℝ) : ℂ) * deriv Y x) * hc2
  rw [hAw, Complex.ofReal_sub]
  linear_combination
    (((jacobiY2ZeroPos (-β) 0 x).re : ℂ) * A x) * h2pow2 -
    (((jacobiY2ZeroPos β 0 x).re : ℂ) * A x) * h2pow1

/-- Real-differentiability of `(1 + x)^{-β} * jacobiY2ZeroPos (-β)` on `(-1, 1)`. -/
theorem differentiableOn_cpow_y2ZeroPos (β : ℝ) (z : ℂ) :
    DifferentiableOn ℝ (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
      jacobiY2ZeroPos (-β) (z + (β : ℝ)) x) (Set.Ioo (-1) 1) := fun x hx ↦ by
  have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ))) x := by
    simpa only [Complex.ofReal_neg] using (hasDerivAt_one_add_cpow (-β) hx.1).differentiableAt
  have hd2 : DifferentiableAt ℝ (jacobiY2ZeroPos (-β) (z + (β : ℝ))) x :=
    (differentiableOn_jacobiY2ZeroPos_Ioo (-β) (z + (β : ℝ)) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  exact (hd1.mul hd2).differentiableWithinAt

/-- Connection formula for `jacobiY2Neg 0 β z` via `jacobiY1Pos` and `jacobiY2ZeroPos`. -/
theorem y2Neg_zero_alpha_eq {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) (z : ℂ) :
    EqOn (jacobiY2Neg 0 β z) (fun x ↦
      (-Complex.Gamma (1 - (β : ℂ)) *
        digammaPairDivGamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z))
          (jacobiParamA 0 (-β) (-jacobiSigma 0 β z)) * (2 : ℂ) ^ (-(β : ℂ))) *
        jacobiY1Pos 0 β z x +
      (-(Complex.Gamma (1 - (β : ℂ)) /
        (Complex.Gamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z)) *
          Complex.Gamma (jacobiParamA 0 (-β) (-jacobiSigma 0 β z))))) *
        (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiY2ZeroPos (-β) (z + (β : ℝ)) x))
      (Set.Ioo (-1) 1) := fun x hx ↦ by
  have hmβ : -β ∈ Set.Ioo (-1) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hsig : jacobiSigma 0 (-β) (z + (β : ℝ)) = jacobiSigma 0 β z := by
    simpa only [add_zero, one_mul] using (jacobiSigma_neg_right 0 β z).symm
  rw [y2Neg_connection_of_y1Neg 0 hβ0,
    show ((1 + (0 : ℝ)) * β : ℝ) = β by ring,
    y1Neg_connection_alpha_zero hmβ (z + (β : ℝ)) hx, Complex.ofReal_neg,
    ← sub_eq_add_neg, hsig, mul_sub]
  have hc := cpow_mul_jacobiY1Pos_neg_beta (by norm_num : (-1 : ℝ) < 0) β z hx
  rw [show ((1 + (0 : ℝ)) * β : ℝ) = β by ring] at hc
  linear_combination (-Complex.Gamma (1 - (β : ℂ)) *
    digammaPairDivGamma (jacobiParamA 0 (-β) (jacobiSigma 0 β z))
      (jacobiParamA 0 (-β) (-jacobiSigma 0 β z))) * hc

end Papers.arxiv_2110_15913

end
