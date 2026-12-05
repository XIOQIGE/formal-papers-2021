module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.Defs
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Group Testing: Saddle-Point Binomial and Monomial Integral Bounds

Non-asymptotic Stirling bounds, saddle-point binomial coefficient estimates, and local Bernoulli
monomial integral lower bounds near the mode `j / d`.

## Main declarations

- **Stirling and binomial saddle bounds**: `stirling_factorial_bounds`, `binomial_saddle_bounds`.
- **Bernoulli monomial integrals**: `integral_monomial_right_ge`, `integral_monomial_left_ge`,
  `integral_monomial_Icc_ge`.

## Source correspondence

In `arXiv:2102.10256`:
- `\eqref{StirlingApprox}`, `\label{lem:stirling}` (`lem_stirling.tex`):
  `stirling_factorial_bounds`, `binomial_saddle_bounds`.
- `\label{lem:int_j_alpha}`, `\eqref{eq:lem3_1}`, `\eqref{eq:lem3_2}` (`lem_j_alpha.tex`):
  `integral_monomial_right_ge`, `integral_monomial_left_ge`.
- `\label{lem:int_U_L}` (`lem_U_L.tex`): `integral_monomial_Icc_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2102_10256

/-! ### Stirling and binomial saddle-point bounds -/

private lemma rpow_add_half_mul_exp_neg {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) =
      Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp (-(n : ℝ)) = ((Real.exp 1) ^ n)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one]
  rw [Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, hexp, div_pow, div_eq_mul_inv]
  ring

/-- Non-asymptotic two-sided Stirling bounds for `n!` when `1 ≤ n`. -/
theorem stirling_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) ≤
        (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤
        Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  have hrew : (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) =
      Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := rpow_add_half_mul_exp_neg hn
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, hrew, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact Stirling.le_factorial_stirling n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hant : Stirling.stirlingSeq (m + 1) ≤ Real.exp 1 / Real.sqrt 2 := by
      simpa [Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    have hden : 0 <
        Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      positivity
    rw [Stirling.stirlingSeq, div_le_iff₀ hden] at hant
    rw [mul_assoc, hrew]
    refine hant.trans_eq ?_
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [Real.sqrt_mul (by positivity)]
    field_simp [hsq2]

/-- Two-sided saddle-point bounds for `C(d, j) * (j/d)^j * ((d - j)/d)^(d - j)`. -/
theorem binomial_saddle_bounds {d j : ℕ} (hj0 : 1 ≤ j) (hjd : j ≤ d - 1) :
    Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
        Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ))) ≤
      (d.choose j : ℝ) * ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) ∧
    (d.choose j : ℝ) * ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) ≤
      Real.exp 1 / Real.pi * Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hkj1 : 1 ≤ d - j := by omega
  have hjd_le : j ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose : (d.choose j : ℝ) =
      (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
    rw [Nat.cast_choose (K := ℝ) hjd_le]
  have hpow_id : ((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
      (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
        (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
          Real.exp (-((d - j : ℕ) : ℝ)))) *
      (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) =
      Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ))) := by
    rw [rpow_add_half_mul_exp_neg hd1, rpow_add_half_mul_exp_neg hj0,
      rpow_add_half_mul_exp_neg hkj1]
    have hpow_eq : ((j : ℝ) / Real.exp 1) ^ j * (((d - j : ℕ) : ℝ) / Real.exp 1) ^ (d - j) *
        (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))⁻¹ =
        ((d : ℝ) / Real.exp 1) ^ d := by
      have hsum : j + (d - j) = d := Nat.add_sub_of_le hjd_le
      have hne : (j : ℝ) ^ j * ((d - j : ℕ) : ℝ) ^ (d - j) * (Real.exp 1) ^ j *
          (Real.exp 1) ^ (d - j) * (d : ℝ) ^ j * (d : ℝ) ^ (d - j) ≠ 0 := by positivity
      calc ((j : ℝ) / Real.exp 1) ^ j * (((d - j : ℕ) : ℝ) / Real.exp 1) ^ (d - j) *
            (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))⁻¹
          = ((d : ℝ) / Real.exp 1) ^ (j + (d - j)) := by
              rw [div_pow, div_pow, div_pow, div_pow, div_pow, pow_add (d : ℝ),
                pow_add (Real.exp 1)]
              field_simp [hne]
        _ = ((d : ℝ) / Real.exp 1) ^ d := by rw [hsum]
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hj_pos.le]
    have hsq : Real.sqrt (j : ℝ) * Real.sqrt ((d - j : ℕ) : ℝ) ≠ 0 := by positivity
    have hdp : ((d : ℝ) / Real.exp 1) ^ d ≠ 0 := by positivity
    calc (Real.sqrt (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d) /
          (Real.sqrt (j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j *
            (Real.sqrt ((d - j : ℕ) : ℝ) * (((d - j : ℕ) : ℝ) / Real.exp 1) ^ (d - j))) *
          (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))
        = (Real.sqrt (d : ℝ) / (Real.sqrt (j : ℝ) * Real.sqrt ((d - j : ℕ) : ℝ))) *
            (((d : ℝ) / Real.exp 1) ^ d /
              (((j : ℝ) / Real.exp 1) ^ j * (((d - j : ℕ) : ℝ) / Real.exp 1) ^ (d - j) *
                (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))⁻¹)) := by
          have : (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) ≠ 0 := by positivity
          field_simp [this, hsq, hdp]
      _ = Real.sqrt (d : ℝ) / (Real.sqrt (j : ℝ) * Real.sqrt ((d - j : ℕ) : ℝ)) := by
          rw [hpow_eq, div_self hdp, mul_one]
  obtain ⟨hd_lo, hd_hi⟩ := stirling_factorial_bounds hd1
  obtain ⟨hj_lo, hj_hi⟩ := stirling_factorial_bounds hj0
  obtain ⟨hk_lo, hk_hi⟩ := stirling_factorial_bounds hkj1
  have hfac_pos : 0 < (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by positivity
  have hw_nonneg : 0 ≤ ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hchoose]
    have hnum : Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
        (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
          (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
            (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
              Real.exp (-((d - j : ℕ) : ℝ))))) ≤
        (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
      calc Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
            (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
              (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                  Real.exp (-((d - j : ℕ) : ℝ)))))
          = (Real.sqrt (2 * Real.pi) * (d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
              ((Real.exp 1 * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                (Real.exp 1 * ((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                  Real.exp (-((d - j : ℕ) : ℝ)))) := by ring
        _ ≤ (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) :=
            div_le_div₀ (by positivity) hd_lo hfac_pos (mul_le_mul hj_hi hk_hi (by positivity)
              (by positivity))
    calc Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
          Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ)))
        = Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
            (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
              (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                  Real.exp (-((d - j : ℕ) : ℝ))))) *
            (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) := by
          rw [mul_assoc, hpow_id]
      _ ≤ (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
            (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) :=
          mul_le_mul_of_nonneg_right hnum hw_nonneg
      _ = (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
            ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) := by ring
  · rw [hchoose]
    have hden_pos : 0 < (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) *
        Real.exp (-(j : ℝ))) *
        (Real.sqrt (2 * Real.pi) * ((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
          Real.exp (-((d - j : ℕ) : ℝ))) := by positivity
    have hnum : (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) ≤
        Real.exp 1 / (2 * Real.pi) *
          (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
            (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
              (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                Real.exp (-((d - j : ℕ) : ℝ))))) := by
      refine (div_le_div₀ (by positivity) hd_hi hden_pos
        (mul_le_mul hj_lo hk_lo (by positivity) (by positivity))).trans_eq ?_
      have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      calc (Real.exp 1 * (d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
            ((Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
              (Real.sqrt (2 * Real.pi) * ((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                Real.exp (-((d - j : ℕ) : ℝ))))
          = (Real.exp 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
              (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
                (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                  (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                    Real.exp (-((d - j : ℕ) : ℝ))))) := by ring
        _ = Real.exp 1 / (2 * Real.pi) *
              (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
                (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                  (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                    Real.exp (-((d - j : ℕ) : ℝ))))) := by rw [hsq2pi]
    calc (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
          ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)
        = (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
            (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) := by ring
      _ ≤ Real.exp 1 / (2 * Real.pi) *
            (((d : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.exp (-(d : ℝ))) /
              (((j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
                (((d - j : ℕ) : ℝ) ^ (((d - j : ℕ) : ℝ) + 1 / 2) *
                  Real.exp (-((d - j : ℕ) : ℝ))))) *
            (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) :=
          mul_le_mul_of_nonneg_right hnum hw_nonneg
      _ = Real.exp 1 / (2 * Real.pi) *
            Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ))) := by
          rw [mul_assoc, hpow_id]
      _ ≤ Real.exp 1 / Real.pi *
            Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact div_le_div_of_nonneg_left (Real.exp_nonneg 1) Real.pi_pos
            (by linarith [Real.pi_pos])

/-! ### Bernoulli monomial integrals near the saddle point -/

private def saddleLog (d j : ℕ) (x : ℝ) : ℝ :=
  (j : ℝ) * Real.log ((j : ℝ) + x * d) +
    ((d - j : ℕ) : ℝ) * Real.log (((d - j : ℕ) : ℝ) - x * d)

private lemma hasDerivAt_saddleLog {d j : ℕ} {i x : ℝ} (hi0 : 0 < i) (hij : i < j)
    (hjd : (j : ℝ) + i < d) (hx : x ∈ Set.Icc (-i / d) (i / d)) :
    HasDerivAt (saddleLog d j)
      (-(x * (d : ℝ) ^ 3) / (((j : ℝ) + x * d) * (((d - j : ℕ) : ℝ) - x * d))) x := by
  have hd_pos : (0 : ℝ) < d := by linarith
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j :=
    Nat.cast_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ d))
  have hxd_lo : -i ≤ x * d := by have := (div_le_iff₀ hd_pos).mp hx.1; linarith
  have hxd_hi : x * d ≤ i := (le_div_iff₀ hd_pos).mp hx.2
  have h1 : 0 < (j : ℝ) + x * d := by linarith
  have h2 : 0 < ((d - j : ℕ) : ℝ) - x * d := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ (j : ℝ) + t * d) d x := by
    simpa using ((hasDerivAt_id x).mul_const (d : ℝ)).const_add (j : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((d - j : ℕ) : ℝ) - t * d) (-d) x := by
    simpa using ((hasDerivAt_id x).mul_const (d : ℝ)).const_sub ((d - j : ℕ) : ℝ)
  have hd_full : HasDerivAt (saddleLog d j)
      ((j : ℝ) * (d / ((j : ℝ) + x * d)) +
        ((d - j : ℕ) : ℝ) * (-d / (((d - j : ℕ) : ℝ) - x * d))) x :=
    ((hd1.log h1.ne').const_mul (j : ℝ)).add ((hd2.log h2.ne').const_mul ((d - j : ℕ) : ℝ))
  refine hd_full.congr_deriv ?_
  have h2' : 0 < (d : ℝ) - j - x * d := by linarith
  rw [hk_eq]
  calc (j : ℝ) * (d / ((j : ℝ) + x * d)) + ((d : ℝ) - j) * (-d / ((d : ℝ) - j - x * d))
      = ((j : ℝ) * d * ((d : ℝ) - j - x * d) + ((d : ℝ) - j) * (-d) * ((j : ℝ) + x * d)) /
          (((j : ℝ) + x * d) * ((d : ℝ) - j - x * d)) := by
        rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ h1.ne' h2'.ne']
        congr 1; ring
    _ = -(x * (d : ℝ) ^ 3) / (((j : ℝ) + x * d) * ((d : ℝ) - j - x * d)) := by
        congr 1; ring

private lemma exp_saddleLog_sub_zero {d j : ℕ} {i t : ℝ} (hi0 : 0 < i) (hij : i < j)
    (hjd : (j : ℝ) + i < d) (ht : t ∈ Set.Icc (-i / d) (i / d)) :
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) *
        Real.exp (saddleLog d j t - saddleLog d j 0) =
      ((t + (j : ℝ) / d) ^ j) * ((1 - (t + (j : ℝ) / d)) ^ (d - j)) := by
  have hd_pos : (0 : ℝ) < d := by linarith
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j :=
    Nat.cast_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ d))
  have htd_lo : -i ≤ t * d := by have := (div_le_iff₀ hd_pos).mp ht.1; linarith
  have htd_hi : t * d ≤ i := (le_div_iff₀ hd_pos).mp ht.2
  have hj_pos : (0 : ℝ) < j := by linarith
  have hk_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := by linarith
  have h1 : 0 < (j : ℝ) + t * d := by linarith
  have h2 : 0 < ((d - j : ℕ) : ℝ) - t * d := by linarith
  have hdiff : saddleLog d j t - saddleLog d j 0 =
      (j : ℝ) * Real.log (((j : ℝ) + t * d) / j) +
        ((d - j : ℕ) : ℝ) * Real.log ((((d - j : ℕ) : ℝ) - t * d) / ((d - j : ℕ) : ℝ)) := by
    simp only [saddleLog, zero_mul, add_zero, sub_zero]
    rw [Real.log_div h1.ne' hj_pos.ne', Real.log_div h2.ne' hk_pos.ne']
    ring
  have ht1 : t + (j : ℝ) / d = ((j : ℝ) + t * d) / d := by field_simp [hd_pos.ne']; ring
  have ht2 : 1 - (t + (j : ℝ) / d) = (((d - j : ℕ) : ℝ) - t * d) / d := by
    rw [hk_eq]; field_simp [hd_pos.ne']; ring
  rw [ht2, ht1, hdiff, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (div_pos h1 hj_pos), Real.exp_log (div_pos h2 hk_pos),
    div_pow, div_pow, div_pow, div_pow, div_pow, div_pow]
  have hne : (j : ℝ) ^ j * ((d - j : ℕ) : ℝ) ^ (d - j) * (d : ℝ) ^ j * (d : ℝ) ^ (d - j) ≠ 0 := by
    positivity
  field_simp [hne]

/-- Right-side Bernoulli monomial integral lower bound around the saddle `j / d`. -/
theorem integral_monomial_right_ge {d j : ℕ} {i : ℝ} (hi0 : 0 < i) (hij : i < j)
    (hjd : (j : ℝ) + i < d) :
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) *
        ((j : ℝ) * (((d - j : ℕ) : ℝ) - i) / (i * (d : ℝ) ^ 2)) *
          (1 - Real.exp (-(i ^ 2 * d) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i)))) ≤
      ∫ q in ((j : ℝ) / d)..(((j : ℝ) + i) / d), q ^ j * (1 - q) ^ (d - j) := by
  have hd_pos : (0 : ℝ) < d := by linarith
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j :=
    Nat.cast_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ d))
  have hj_pos : (0 : ℝ) < j := by linarith
  have hk_sub_pos : 0 < ((d - j : ℕ) : ℝ) - i := by linarith
  have hden0_pos : 0 < (j : ℝ) * (((d - j : ℕ) : ℝ) - i) := mul_pos hj_pos hk_sub_pos
  let c : ℝ := -(i * (d : ℝ) ^ 2) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i))
  have hc_ne : c ≠ 0 := by
    dsimp [c]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hden0_pos.ne'
  have hshift : ∫ q in ((j : ℝ) / d)..(((j : ℝ) + i) / d), q ^ j * (1 - q) ^ (d - j) =
      ∫ t in (0 : ℝ)..(i / d),
        ((t + (j : ℝ) / d) ^ j) * ((1 - (t + (j : ℝ) / d)) ^ (d - j)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun q : ℝ ↦ q ^ j * (1 - q) ^ (d - j)) ((j : ℝ) / d) (a := 0) (b := i / d)
    rw [zero_add, show i / d + (j : ℝ) / d = ((j : ℝ) + i) / d by ring] at hcomp
    exact hcomp.symm
  have hlog_bound : ∀ t ∈ Set.Icc (0 : ℝ) (i / d),
      c * t ≤ saddleLog d j t - saddleLog d j 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · have hsub : Set.Icc 0 t ⊆ Set.Icc (-i / d) (i / d) := fun x hx ↦
        ⟨by linarith [hx.1, div_pos hi0 hd_pos, neg_div (d : ℝ) i], hx.2.trans ht.2⟩
      have hderiv : ∀ x ∈ Set.Ioo 0 t,
          HasDerivAt (saddleLog d j)
            (-(x * (d : ℝ) ^ 3) / (((j : ℝ) + x * d) * (((d - j : ℕ) : ℝ) - x * d))) x :=
        fun x hx ↦ hasDerivAt_saddleLog hi0 hij hjd (hsub (Ioo_subset_Icc_self hx))
      have hcont : ContinuousOn (saddleLog d j) (Set.Icc 0 t) := fun x hx ↦
        (hasDerivAt_saddleLog hi0 hij hjd (hsub hx)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (saddleLog d j) _ ht0 hcont hderiv
      have hξ_nonneg : 0 ≤ ξ := hξ.1.le
      have hξ_le : ξ ≤ i / d := hξ.2.le.trans ht.2
      have hξd : ξ * d ≤ i := (le_div_iff₀ hd_pos).mp hξ_le
      have hden_le : (j : ℝ) * (((d - j : ℕ) : ℝ) - i) ≤
          ((j : ℝ) + ξ * d) * (((d - j : ℕ) : ℝ) - ξ * d) :=
        mul_le_mul (by linarith [mul_nonneg hξ_nonneg hd_pos.le]) (by linarith) hk_sub_pos.le
          (by linarith [mul_nonneg hξ_nonneg hd_pos.le])
      have hbound1 : -(ξ * (d : ℝ) ^ 3) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i)) ≤
          -(ξ * (d : ℝ) ^ 3) / (((j : ℝ) + ξ * d) * (((d - j : ℕ) : ℝ) - ξ * d)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden0_pos hden_le
      have hbound2 : c ≤ -(ξ * (d : ℝ) ^ 3) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i)) := by
        dsimp [c]; rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ hden0_pos.le
        calc ξ * (d : ℝ) ^ 3 = (ξ * d) * (d : ℝ) ^ 2 := by ring
          _ ≤ i * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hξd (sq_nonneg _)
      rw [eq_div_iff (sub_pos.mpr ht0).ne', sub_zero] at hslope
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right (hbound2.trans hbound1) ht0.le
  have hint_mono :
      ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) *
          (∫ t in (0 : ℝ)..(i / d), Real.exp (c * t)) ≤
        ∫ t in (0 : ℝ)..(i / d),
          ((t + (j : ℝ) / d) ^ j) * ((1 - (t + (j : ℝ) / d)) ^ (d - j)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (div_nonneg hi0.le hd_pos.le)
      (Continuous.intervalIntegrable (by fun_prop) 0 (i / d))
      (Continuous.intervalIntegrable (by fun_prop) 0 (i / d))
      fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (-i / d) (i / d) :=
      ⟨by linarith [ht.1, div_pos hi0 hd_pos, neg_div (d : ℝ) i], ht.2⟩
    rw [← exp_saddleLog_sub_zero hi0 hij hjd ht']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hlog_bound t ht)) (by positivity)
  rw [hshift]
  refine le_trans ?_ hint_mono
  rw [TauCeti.integral_exp_mul hc_ne, mul_zero, Real.exp_zero]
  have hc_arg : c * (i / d) = -(i ^ 2 * d) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i)) := by
    dsimp [c]; field_simp [hd_pos.ne']
  have hc_inv : (Real.exp (c * (i / d)) - 1) / c =
      ((j : ℝ) * (((d - j : ℕ) : ℝ) - i) / (i * (d : ℝ) ^ 2)) *
        (1 - Real.exp (-(i ^ 2 * d) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - i)))) := by
    rw [hc_arg]; dsimp [c]
    have hden2 : i * (d : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hden0_pos.ne', hden2]; ring
  rw [hc_inv, mul_assoc]

/-- Left-side Bernoulli monomial integral lower bound around the saddle `j / d`. -/
theorem integral_monomial_left_ge {d j : ℕ} {i : ℝ} (hi0 : 0 < i) (hij : i < j)
    (hjd : (j : ℝ) + i < d) :
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) *
        (((j : ℝ) - i) * ((d - j : ℕ) : ℝ) / (i * (d : ℝ) ^ 2)) *
          (1 - Real.exp (-(i ^ 2 * d) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ)))) ≤
      ∫ q in (((j : ℝ) - i) / d)..((j : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
  have hd_pos : (0 : ℝ) < d := by linarith
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j :=
    Nat.cast_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ d))
  have hk_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := by linarith
  have hj_sub_pos : 0 < (j : ℝ) - i := by linarith
  have hden0_pos : 0 < ((j : ℝ) - i) * ((d - j : ℕ) : ℝ) := mul_pos hj_sub_pos hk_pos
  let c : ℝ := (i * (d : ℝ) ^ 2) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ))
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have hshift : ∫ q in (((j : ℝ) - i) / d)..((j : ℝ) / d), q ^ j * (1 - q) ^ (d - j) =
      ∫ t in (-i / d)..(0 : ℝ),
        ((t + (j : ℝ) / d) ^ j) * ((1 - (t + (j : ℝ) / d)) ^ (d - j)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun q : ℝ ↦ q ^ j * (1 - q) ^ (d - j)) ((j : ℝ) / d) (a := -i / d) (b := 0)
    rw [zero_add, show -i / d + (j : ℝ) / d = ((j : ℝ) - i) / d by ring] at hcomp
    exact hcomp.symm
  have hlog_bound : ∀ t ∈ Set.Icc (-i / d) (0 : ℝ),
      c * t ≤ saddleLog d j t - saddleLog d j 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht0
    · simp
    · have hsub : Set.Icc t 0 ⊆ Set.Icc (-i / d) (i / d) := fun x hx ↦
        ⟨ht.1.trans hx.1, hx.2.trans (div_nonneg hi0.le hd_pos.le)⟩
      have hderiv : ∀ x ∈ Set.Ioo t 0,
          HasDerivAt (saddleLog d j)
            (-(x * (d : ℝ) ^ 3) / (((j : ℝ) + x * d) * (((d - j : ℕ) : ℝ) - x * d))) x :=
        fun x hx ↦ hasDerivAt_saddleLog hi0 hij hjd (hsub (Ioo_subset_Icc_self hx))
      have hcont : ContinuousOn (saddleLog d j) (Set.Icc t 0) := fun x hx ↦
        (hasDerivAt_saddleLog hi0 hij hjd (hsub hx)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (saddleLog d j) _ ht0 hcont hderiv
      have hξ_ge : -i / d ≤ ξ := ht.1.trans hξ.1.le
      have hξd : -i ≤ ξ * d := by have := (div_le_iff₀ hd_pos).mp hξ_ge; linarith
      have hξ_nonpos : ξ * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ.2.le hd_pos.le
      have hden_le : ((j : ℝ) - i) * ((d - j : ℕ) : ℝ) ≤
          ((j : ℝ) + ξ * d) * (((d - j : ℕ) : ℝ) - ξ * d) :=
        mul_le_mul (by linarith) (by linarith) hk_pos.le (by linarith)
      have hbound1 : -(ξ * (d : ℝ) ^ 3) / (((j : ℝ) + ξ * d) * (((d - j : ℕ) : ℝ) - ξ * d)) ≤
          -(ξ * (d : ℝ) ^ 3) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by nlinarith [sq_nonneg (d : ℝ)]) hden0_pos hden_le
      have hbound2 : -(ξ * (d : ℝ) ^ 3) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ)) ≤ c := by
        dsimp [c]
        refine div_le_div_of_nonneg_right ?_ hden0_pos.le
        calc -(ξ * (d : ℝ) ^ 3) = (-ξ * d) * (d : ℝ) ^ 2 := by ring
          _ ≤ i * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [eq_div_iff (sub_pos.mpr ht0).ne', zero_sub] at hslope
      have hslope_le : (saddleLog d j 0 - saddleLog d j t) ≤ c * (-t) := by
        rw [← hslope]; exact mul_le_mul_of_nonneg_right (hbound1.trans hbound2) (by linarith)
      linarith
  have hint_mono :
      ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) *
          (∫ t in (-i / d)..(0 : ℝ), Real.exp (c * t)) ≤
        ∫ t in (-i / d)..(0 : ℝ),
          ((t + (j : ℝ) / d) ^ j) * ((1 - (t + (j : ℝ) / d)) ^ (d - j)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on
      (by linarith [div_pos hi0 hd_pos, neg_div (d : ℝ) i])
      (Continuous.intervalIntegrable (by fun_prop) (-i / d) 0)
      (Continuous.intervalIntegrable (by fun_prop) (-i / d) 0)
      fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (-i / d) (i / d) :=
      ⟨ht.1, ht.2.trans (div_nonneg hi0.le hd_pos.le)⟩
    rw [← exp_saddleLog_sub_zero hi0 hij hjd ht']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hlog_bound t ht)) (by positivity)
  rw [hshift]
  refine le_trans ?_ hint_mono
  rw [TauCeti.integral_exp_mul hc_ne, mul_zero, Real.exp_zero]
  have hc_arg : c * (-i / d) = -(i ^ 2 * d) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ)) := by
    dsimp [c]; field_simp [hd_pos.ne']
  have hc_inv : (1 - Real.exp (c * (-i / d))) / c =
      (((j : ℝ) - i) * ((d - j : ℕ) : ℝ) / (i * (d : ℝ) ^ 2)) *
        (1 - Real.exp (-(i ^ 2 * d) / (((j : ℝ) - i) * ((d - j : ℕ) : ℝ)))) := by
    rw [hc_arg]; dsimp [c]
    have hden2 : i * (d : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hden0_pos.ne', hden2]
  rw [hc_inv, mul_assoc]

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * x * (2 - x) ≤ 1 - Real.exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hg_antitone : Antitone g := by
    refine antitone_of_deriv_nonpos (differentiable_id.neg.exp.sub (by fun_prop)) fun t ↦ ?_
    have hd : HasDerivAt g (-Real.exp (-t) + 1 - t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        exact hlin.add hp
      convert h1.sub h2 using 1; ring
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hg0 : g x ≤ g 0 := hg_antitone hx
  dsimp [g] at hg0; simp at hg0; linarith

private lemma integral_monomial_subinterval_le {d j : ℕ} {a b c e : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (he : e ≤ 1) :
    ∫ q in b..c, q ^ j * (1 - q) ^ (d - j) ≤ ∫ q in a..e, q ^ j * (1 - q) ^ (d - j) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun q : ℝ ↦ q ^ j * (1 - q) ^ (d - j)) volume u v :=
    fun u v ↦ Continuous.intervalIntegrable (by fun_prop) u v
  have hnonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q ^ j * (1 - q) ^ (d - j) := fun q hq ↦
    mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b e),
    ← intervalIntegral.integral_add_adjacent_intervals (hint b c) (hint c e)]
  have h1 : 0 ≤ ∫ q in a..b, q ^ j * (1 - q) ^ (d - j) :=
    intervalIntegral.integral_nonneg hab fun q hq ↦
      hnonneg q ⟨ha.trans hq.1, hq.2.trans (hbc.trans (hce.trans he))⟩
  have h2 : 0 ≤ ∫ q in c..e, q ^ j * (1 - q) ^ (d - j) :=
    intervalIntegral.integral_nonneg hce fun q hq ↦
      hnonneg q ⟨ha.trans (hab.trans (hbc.trans hq.1)), hq.2.trans he⟩
  linarith

private lemma two_mul_sqrt_sub_two_le {d : ℕ} (hd : 3 ≤ d) :
    2 * Real.sqrt ((d : ℝ) - 2) ≤ (d : ℝ) := by
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc 2 * Real.sqrt ((d : ℝ) - 2) = Real.sqrt (4 * ((d : ℝ) - 2)) := by
        rw [h4, ← Real.sqrt_mul (by norm_num)]
    _ ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hd_real])
    _ = (d : ℝ) := Real.sqrt_sq (by linarith only [hd_real])

private lemma integral_monomial_Icc_ge_left_half {d L' U' j : ℕ} {α : ℝ} (hd : 3 ≤ d) (hL : 1 ≤ L')
    (hLU : L' < U') (hUd : U' ≤ d - 1) (hjL : L' ≤ j) (hjU : j ≤ U')
    (hα_pos : 0 < α) (hα_half_UL : α ≤ ((U' : ℝ) - L') / 2)
    (hα_half_L : α ≤ Real.sqrt L' / 2) (hα_half_U : α ≤ Real.sqrt ((d : ℝ) - U') / 2)
    (hmid : (j : ℝ) ≤ ((U' : ℝ) + L') / 2) :
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d)) ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL
  have hL_pos : (0 : ℝ) < L' := by linarith only [hL1]
  have hUd_real : (U' : ℝ) ≤ (d : ℝ) - 1 := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hU_sub_pos : (0 : ℝ) < (d : ℝ) - U' := by linarith only [hUd_real]
  have hL_le_d2 : (L' : ℝ) ≤ (d : ℝ) - 2 := by
    have h1 : ((L' + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hsqrtL_le : Real.sqrt L' ≤ Real.sqrt ((d : ℝ) - 2) := Real.sqrt_le_sqrt hL_le_d2
  have hα_lt_L : α < (L' : ℝ) := by
    have hsq : Real.sqrt L' ≤ (L' : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hL_pos.le, by nlinarith only [hL1]⟩
    linarith only [hα_pos, hα_half_L, hsq]
  have hα_lt_dU : α < (d : ℝ) - U' := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) - U' := by linarith only [hUd_real]
    have hsq : Real.sqrt ((d : ℝ) - U') ≤ (d : ℝ) - U' := by
      rw [Real.sqrt_le_iff]; exact ⟨hU_sub_pos.le, by nlinarith only [h1]⟩
    linarith only [hα_pos, hα_half_U, hsq]
  have hj_real : (j : ℝ) ≤ U' := Nat.cast_le.mpr hjU
  have hLj_real : (L' : ℝ) ≤ j := Nat.cast_le.mpr hjL
  have hj_pos : (0 : ℝ) < j := by linarith only [hL_pos, hLj_real]
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j := Nat.cast_sub (by omega)
  have hα_lt_j : α < (j : ℝ) := by linarith only [hα_lt_L, hLj_real]
  have hjα_lt_d : (j : ℝ) + α < d := by linarith only [hj_real, hα_lt_dU]
  have hw_nonneg : 0 ≤ ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) := by positivity
  have hja_le_U : (j : ℝ) + α ≤ U' := by linarith only [hmid, hα_half_UL]
  have hint1 : ∫ q in ((j : ℝ) / d)..(((j : ℝ) + α) / d), q ^ j * (1 - q) ^ (d - j) ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) :=
    integral_monomial_subinterval_le (div_nonneg (Nat.cast_nonneg _) hd_pos.le)
      (div_le_div_of_nonneg_right hLj_real hd_pos.le)
      (div_le_div_of_nonneg_right (by linarith only [hα_pos]) hd_pos.le)
      (div_le_div_of_nonneg_right hja_le_U hd_pos.le)
      ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : U' ≤ d)))
  have hsub_pos : 0 < ((d - j : ℕ) : ℝ) - α := by linarith only [hk_eq, hj_real, hα_lt_dU]
  have hden_pos : 0 < (j : ℝ) * (((d - j : ℕ) : ℝ) - α) := mul_pos hj_pos hsub_pos
  let x : ℝ := α ^ 2 * d / ((j : ℝ) * (((d - j : ℕ) : ℝ) - α))
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hx_le_one : x ≤ 1 := by
    dsimp [x]; rw [div_le_one hden_pos]
    by_cases hj_half : (j : ℝ) < (d : ℝ) / 2
    · have h2sq := two_mul_sqrt_sub_two_le hd
      have hα_sq : α ^ 2 ≤ (L' : ℝ) / 4 := by
        have hsq := Real.sq_sqrt hL_pos.le
        nlinarith only [hα_pos, hα_half_L, hsq]
      have h1 : (d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2 ≤ ((d - j : ℕ) : ℝ) - α := by
        linarith only [hk_eq, hj_half, hα_half_L, hsqrtL_le]
      have h2 : 0 < (d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2 := by linarith only [h2sq, hd_pos]
      have h3 : (L' : ℝ) * ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) ≤
          (j : ℝ) * (((d - j : ℕ) : ℝ) - α) :=
        mul_le_mul hLj_real h1 h2.le hj_pos.le
      have h4 : (L' : ℝ) * ((d : ℝ) / 4) ≤ (L' : ℝ) * ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2sq]) hL_pos.le
      calc α ^ 2 * d ≤ ((L' : ℝ) / 4) * d := mul_le_mul_of_nonneg_right hα_sq hd_pos.le
        _ = (L' : ℝ) * ((d : ℝ) / 4) := by ring
        _ ≤ (L' : ℝ) * ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) := h4
        _ ≤ (j : ℝ) * (((d - j : ℕ) : ℝ) - α) := h3
    · push Not at hj_half
      have hα_sq : α ^ 2 ≤ ((d : ℝ) - U') / 4 := by
        have hsq := Real.sq_sqrt hU_sub_pos.le
        nlinarith only [hα_pos, hα_half_U, hsq]
      have h1 : (d : ℝ) - U' ≤ ((d - j : ℕ) : ℝ) - α := by linarith only [hk_eq, hja_le_U]
      have h2 : ((d : ℝ) / 2) * ((d : ℝ) - U') ≤ (j : ℝ) * (((d - j : ℕ) : ℝ) - α) :=
        mul_le_mul hj_half h1 hU_sub_pos.le hj_pos.le
      calc α ^ 2 * d ≤ (((d : ℝ) - U') / 4) * d := mul_le_mul_of_nonneg_right hα_sq hd_pos.le
        _ ≤ ((d : ℝ) / 2) * ((d : ℝ) - U') := by nlinarith only [hd_pos, hU_sub_pos]
        _ ≤ (j : ℝ) * (((d - j : ℕ) : ℝ) - α) := h2
  have hstep := (integral_monomial_right_ge hα_pos hα_lt_j hjα_lt_d).trans hint1
  refine le_trans ?_ hstep
  rw [mul_assoc (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))]
  refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
  have hexp := one_sub_exp_neg_ge hx_nonneg
  calc α / (2 * d) = (α / (2 * d)) * 1 := by ring
    _ ≤ (α / (2 * d)) * (2 - x) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx_le_one]) (by positivity)
    _ = ((j : ℝ) * (((d - j : ℕ) : ℝ) - α) / (α * (d : ℝ) ^ 2)) *
          ((1 / 2 : ℝ) * x * (2 - x)) := by
        dsimp [x]; field_simp [hα_pos.ne', hd_pos.ne', hden_pos.ne']
    _ ≤ ((j : ℝ) * (((d - j : ℕ) : ℝ) - α) / (α * (d : ℝ) ^ 2)) *
          (1 - Real.exp (-(α ^ 2 * d) / ((j : ℝ) * (((d - j : ℕ) : ℝ) - α)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [x, neg_div] using hexp

private lemma integral_monomial_Icc_ge_right_half {d L' U' j : ℕ} {α : ℝ} (hd : 3 ≤ d) (hL : 1 ≤ L')
    (hLU : L' < U') (hUd : U' ≤ d - 1) (hjL : L' ≤ j) (hjU : j ≤ U')
    (hα_pos : 0 < α) (hα_half_UL : α ≤ ((U' : ℝ) - L') / 2)
    (hα_half_L : α ≤ Real.sqrt L' / 2) (hα_half_U : α ≤ Real.sqrt ((d : ℝ) - U') / 2)
    (hmid : ((U' : ℝ) + L') / 2 < (j : ℝ)) :
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d)) ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL
  have hL_pos : (0 : ℝ) < L' := by linarith only [hL1]
  have hUd_real : (U' : ℝ) ≤ (d : ℝ) - 1 := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hU_sub_pos : (0 : ℝ) < (d : ℝ) - U' := by linarith only [hUd_real]
  have hLU1 : (L' : ℝ) + 1 ≤ U' := by
    have h1 : ((L' + 1 : ℕ) : ℝ) ≤ (U' : ℝ) := Nat.cast_le.mpr hLU
    push_cast at h1; exact h1
  have hsqrtU_le : Real.sqrt ((d : ℝ) - U') ≤ Real.sqrt ((d : ℝ) - 2) :=
    Real.sqrt_le_sqrt (by linarith only [hL1, hLU1])
  have hα_lt_L : α < (L' : ℝ) := by
    have hsq : Real.sqrt L' ≤ (L' : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hL_pos.le, by nlinarith only [hL1]⟩
    linarith only [hα_pos, hα_half_L, hsq]
  have hα_lt_dU : α < (d : ℝ) - U' := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) - U' := by linarith only [hUd_real]
    have hsq : Real.sqrt ((d : ℝ) - U') ≤ (d : ℝ) - U' := by
      rw [Real.sqrt_le_iff]; exact ⟨hU_sub_pos.le, by nlinarith only [h1]⟩
    linarith only [hα_pos, hα_half_U, hsq]
  have hj_real : (j : ℝ) ≤ U' := Nat.cast_le.mpr hjU
  have hLj_real : (L' : ℝ) ≤ j := Nat.cast_le.mpr hjL
  have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j := Nat.cast_sub (by omega)
  have hk_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := by linarith only [hk_eq, hU_sub_pos, hj_real]
  have hα_lt_j : α < (j : ℝ) := by linarith only [hα_lt_L, hLj_real]
  have hjα_lt_d : (j : ℝ) + α < d := by linarith only [hj_real, hα_lt_dU]
  have hw_nonneg : 0 ≤ ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) := by positivity
  have hL_le_ja : (L' : ℝ) ≤ (j : ℝ) - α := by linarith only [hmid, hα_half_UL]
  have hint1 : ∫ q in (((j : ℝ) - α) / d)..((j : ℝ) / d), q ^ j * (1 - q) ^ (d - j) ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) :=
    integral_monomial_subinterval_le (div_nonneg (Nat.cast_nonneg _) hd_pos.le)
      (div_le_div_of_nonneg_right hL_le_ja hd_pos.le)
      (div_le_div_of_nonneg_right (by linarith only [hα_pos]) hd_pos.le)
      (div_le_div_of_nonneg_right hj_real hd_pos.le)
      ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : U' ≤ d)))
  have hsub_pos : 0 < (j : ℝ) - α := by linarith only [hL_pos, hL_le_ja]
  have hden_pos : 0 < ((j : ℝ) - α) * ((d - j : ℕ) : ℝ) := mul_pos hsub_pos hk_pos
  let x : ℝ := α ^ 2 * d / (((j : ℝ) - α) * ((d - j : ℕ) : ℝ))
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hx_le_one : x ≤ 1 := by
    dsimp [x]; rw [div_le_one hden_pos]
    by_cases hj_half : (j : ℝ) < (d : ℝ) / 2
    · have hα_sq : α ^ 2 ≤ (L' : ℝ) / 4 := by
        have hsq := Real.sq_sqrt hL_pos.le
        nlinarith only [hα_pos, hα_half_L, hsq]
      have h1 : (d : ℝ) / 2 ≤ ((d - j : ℕ) : ℝ) := by linarith only [hk_eq, hj_half]
      have h2 : (L' : ℝ) * ((d : ℝ) / 2) ≤ ((j : ℝ) - α) * ((d - j : ℕ) : ℝ) :=
        mul_le_mul hL_le_ja h1 (by positivity) hsub_pos.le
      calc α ^ 2 * d ≤ ((L' : ℝ) / 4) * d := mul_le_mul_of_nonneg_right hα_sq hd_pos.le
        _ ≤ (L' : ℝ) * ((d : ℝ) / 2) := by nlinarith only [hL_pos, hd_pos]
        _ ≤ ((j : ℝ) - α) * ((d - j : ℕ) : ℝ) := h2
    · push Not at hj_half
      have h2sq := two_mul_sqrt_sub_two_le hd
      have hα_sq : α ^ 2 ≤ ((d : ℝ) - U') / 4 := by
        have hsq := Real.sq_sqrt hU_sub_pos.le
        nlinarith only [hα_pos, hα_half_U, hsq]
      have h1 : (d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2 ≤ (j : ℝ) - α := by
        linarith only [hj_half, hα_half_U, hsqrtU_le]
      have h2 : 0 < (d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2 := by linarith only [h2sq, hd_pos]
      have h3 : ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) * ((d : ℝ) - U') ≤
          ((j : ℝ) - α) * ((d - j : ℕ) : ℝ) :=
        mul_le_mul h1 (by linarith only [hk_eq, hj_real]) hU_sub_pos.le hsub_pos.le
      have h4 : ((d : ℝ) / 4) * ((d : ℝ) - U') ≤
          ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) * ((d : ℝ) - U') :=
        mul_le_mul_of_nonneg_right (by linarith only [h2sq]) hU_sub_pos.le
      calc α ^ 2 * d ≤ (((d : ℝ) - U') / 4) * d := mul_le_mul_of_nonneg_right hα_sq hd_pos.le
        _ = ((d : ℝ) / 4) * ((d : ℝ) - U') := by ring
        _ ≤ ((d : ℝ) / 2 - Real.sqrt ((d : ℝ) - 2) / 2) * ((d : ℝ) - U') := h4
        _ ≤ ((j : ℝ) - α) * ((d - j : ℕ) : ℝ) := h3
  have hstep := (integral_monomial_left_ge hα_pos hα_lt_j hjα_lt_d).trans hint1
  refine le_trans ?_ hstep
  rw [mul_assoc (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j))]
  refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
  have hexp := one_sub_exp_neg_ge hx_nonneg
  calc α / (2 * d) = (α / (2 * d)) * 1 := by ring
    _ ≤ (α / (2 * d)) * (2 - x) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx_le_one]) (by positivity)
    _ = (((j : ℝ) - α) * ((d - j : ℕ) : ℝ) / (α * (d : ℝ) ^ 2)) *
          ((1 / 2 : ℝ) * x * (2 - x)) := by
        dsimp [x]; field_simp [hα_pos.ne', hd_pos.ne', hden_pos.ne']
    _ ≤ (((j : ℝ) - α) * ((d - j : ℕ) : ℝ) / (α * (d : ℝ) ^ 2)) *
          (1 - Real.exp (-(α ^ 2 * d) / (((j : ℝ) - α) * ((d - j : ℕ) : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [x, neg_div] using hexp

/-- Uniform Bernoulli monomial integral lower bound over `[L'/d, U'/d]` for `j ∈ [L', U']`. -/
theorem integral_monomial_Icc_ge {d L' U' j : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L') (hLU : L' < U')
    (hUd : U' ≤ d - 1) (hj : j ∈ Finset.Icc L' U') :
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d)) ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
  intro α
  obtain ⟨hjL, hjU⟩ := Finset.mem_Icc.mp hj
  have hL_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr (by omega)
  have hU_sub_pos : (0 : ℝ) < (d : ℝ) - U' := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hLU_sub_pos : (0 : ℝ) < (U' : ℝ) - L' := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hα_pos : 0 < α := mul_pos (by norm_num) (lt_min hLU_sub_pos
    (lt_min (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hU_sub_pos)))
  have hα_UL : α ≤ ((U' : ℝ) - L') / 2 := by
    have := min_le_left ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    dsimp [α]; linarith only [this]
  have hα_L : α ≤ Real.sqrt L' / 2 := by
    have := (min_le_right ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))).trans
      (min_le_left (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    dsimp [α]; linarith only [this]
  have hα_U : α ≤ Real.sqrt ((d : ℝ) - U') / 2 := by
    have := (min_le_right ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))).trans
      (min_le_right (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    dsimp [α]; linarith only [this]
  by_cases hmid : (j : ℝ) ≤ ((U' : ℝ) + L') / 2
  · exact integral_monomial_Icc_ge_left_half hd hL hLU hUd hjL hjU hα_pos hα_UL hα_L hα_U hmid
  · push Not at hmid
    exact integral_monomial_Icc_ge_right_half hd hL hLU hUd hjL hjU hα_pos hα_UL hα_L hα_U hmid

end Papers.arxiv_2102_10256
