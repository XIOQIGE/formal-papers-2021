module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.CircleDefs
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Epstein–Dirichlet Circle Zeta Function and Beta–Gamma Mellin Inversion

Constructs the primitive odd quadratic character $\chi_{-4}$ (`negFourChar`), the circle
Epstein zeta function $Z(s) = 4 \zeta(s) L(s, \chi_{-4}) = \sum_{m=1}^{\infty} r_2(m) m^{-s}$
(`circleZeta`), its functional equation, pole/value properties at $s = 0, 1$, and vertical-strip
bounds, together with the Beta–Gamma Mellin inversion identity and truncated contour tail estimate
for the Riesz weight $\upphi_w(t) = (1 - t)^w \mathbf{1}_{(0,1]}(t)$ (`circleWeightKernel`).

## Main declarations

* `Papers.arxiv_2110_10796.negFourChar`, `negFourChar_isPrimitive`, `negFourChar_ne_one`,
  `negFourChar_odd`, `negFourChar_apply_natCast`, `negFourChar_LFunction_one`,
  `negFourChar_rootNumber`: primitive odd character modulo $4$, $L(1, \chi_{-4}) = \pi / 4$, and
  root number $1$.
* `Papers.arxiv_2110_10796.circleZeta`, `circleZeta_eq_LSeries`, `completedCircleZeta`,
  `circleZeta_functional_eq`, `circleZeta_one_sub_eq`, `circleZeta_zero`,
  `tendsto_sub_one_mul_circleZeta`, `circleZeta_differentiableAt`,
  `exists_norm_circleZeta_le_on_strip`: $Z(s)$ Dirichlet series, functional equation (`eq:2.5`),
  $Z(0) = -1$, residue $\pi$ at $s = 1$, and vertical-strip growth.
* `Papers.arxiv_2110_10796.circleWeightKernel`, `mellin_circleWeightKernel`,
  `verticalIntegrable_mellin_circleWeightKernel`, `mellinInv_mellin_circleWeightKernel`,
  `tsum_sumTwoSquares_mul_circleWeightKernel_eq_integral`, `circleWeightKernel_mellin_tail_bound`:
  Mellin transform, inversion, contour-sum identity (`eq:2.3`), and oscillatory tail estimate.

## Source correspondence

Formalizes Section 2 (``, ``, ``) analytic components
from `main.tex` (`arXiv:2110.10796v1`, lines 357–395).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped LSeries.notation Real Topology

namespace Papers.arxiv_2110_10796

/-! ### Section 1: The primitive odd quadratic character $\chi_{-4}$ -/

/-- The primitive odd quadratic Dirichlet character $\chi_{-4}$ modulo $4$, realized over
$\mathbb{C}$ from fundamental discriminant $-4$. -/
noncomputable def negFourChar : DirichletCharacter ℂ 4 :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4)
    TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr

/-- Definitional unfolding of `negFourChar`. -/
theorem negFourChar_def :
    negFourChar = TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4)
      TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr := by rfl

/-- `negFourChar` is a primitive Dirichlet character modulo $4$. -/
theorem negFourChar_isPrimitive : negFourChar.IsPrimitive :=
  TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast _

/-- `negFourChar` is nonprincipal. -/
theorem negFourChar_ne_one : negFourChar ≠ 1 := by
  intro h1
  have := (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ)
    TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr).mp h1
  norm_num at this

/-- `negFourChar` agrees with `ZMod.χ₄` on `ZMod 4`. -/
theorem negFourChar_apply_zmod (a : ZMod 4) : negFourChar a = (ZMod.χ₄ a : ℂ) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  rw [negFourChar_def, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four]

/-- `negFourChar` is odd: $\chi_{-4}(-1) = -1$. -/
theorem negFourChar_odd : negFourChar.Odd := by
  rw [DirichletCharacter.Odd, negFourChar_apply_zmod]
  exact_mod_cast (by decide : ZMod.χ₄ (-1) = -1)

/-- `negFourChar` is quadratic, hence equals its own inverse. -/
theorem negFourChar_inv : negFourChar⁻¹ = negFourChar := by
  ext a
  rw [MulChar.inv_apply_eq_inv', negFourChar_apply_zmod]
  have ha : ∀ x : ZMod 4, ZMod.χ₄ x = 0 ∨ ZMod.χ₄ x = 1 ∨ ZMod.χ₄ x = -1 := by decide
  rcases ha a with h | h | h <;> simp [h]

/-- Evaluation of `negFourChar` at a natural number via the Kronecker symbol `(-4 / n)`. -/
theorem negFourChar_apply_natCast (n : ℕ) :
    negFourChar n = (TauCeti.kroneckerSym (-4) n : ℂ) := by
  rw [negFourChar_def, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  have hcast : ((n : ℕ) : ZMod (-4 : ℤ).natAbs) = (((n : ℤ) : ZMod (-4 : ℤ).natAbs)) := by
    push_cast
    rfl
  rw [hcast, TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]

/-- Special value $L(1, \chi_{-4}) = \pi / 4$ via the cotangent formula on `ZMod 4`. -/
theorem negFourChar_LFunction_one : negFourChar.LFunction 1 = (Real.pi : ℂ) / 4 := by
  have hsum := negFourChar.two_mul_LFunction_one_eq_sum_mul_cot negFourChar_odd
  rw [← (ZMod.finEquiv 4).toEquiv.sum_comp, Fin.sum_univ_four] at hsum
  have hc0 : negFourChar 0 = 0 := by
    rw [negFourChar_apply_zmod]; exact_mod_cast (by decide : ZMod.χ₄ 0 = 0)
  have hc1 : negFourChar 1 = 1 := by
    rw [negFourChar_apply_zmod]; exact_mod_cast (by decide : ZMod.χ₄ 1 = 1)
  have hc2 : negFourChar 2 = 0 := by
    rw [negFourChar_apply_zmod]; exact_mod_cast (by decide : ZMod.χ₄ 2 = 0)
  have hc3 : negFourChar 3 = -1 := by
    rw [negFourChar_apply_zmod]; exact_mod_cast (by decide : ZMod.χ₄ 3 = -1)
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hden1 : I * (1 - I) = 1 + I := by rw [mul_sub, mul_one, Complex.I_mul_I]; ring
  have hden3 : I * (1 - -I) = -(1 - I) := by rw [mul_sub, mul_one, mul_neg, Complex.I_mul_I]; ring
  have hcot1 : Complex.cot ((Real.pi : ℂ) * ((1 : ℂ) / (4 : ℂ))) = 1 := by
    rw [show (Real.pi : ℂ) * ((1 : ℂ) / 4) = (Real.pi : ℂ) * (1 / 4 : ℂ) by ring,
      Complex.cot_pi_eq_exp_ratio,
      show 2 * (Real.pi : ℂ) * I * (1 / 4 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      hpi2, hden1, add_comm I 1,
      div_self fun h ↦ by have := congrArg Complex.re h; simp at this]
  have hcot3 : Complex.cot ((Real.pi : ℂ) * ((3 : ℂ) / (4 : ℂ))) = -1 := by
    rw [show (Real.pi : ℂ) * ((3 : ℂ) / 4) = (Real.pi : ℂ) * (3 / 4 : ℂ) by ring,
      Complex.cot_pi_eq_exp_ratio,
      show 2 * (Real.pi : ℂ) * I * (3 / 4 : ℂ) =
        (Real.pi : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, hpi2, show (-1 : ℂ) * I = -I by ring, hden3,
      add_comm (-I) 1, show (1 : ℂ) + -I = 1 - I by ring, div_neg,
      div_self fun h ↦ by have := congrArg Complex.re h; simp at this]
  have hz0 : ZMod.finEquiv 4 (0 : Fin 4) = 0 := rfl
  have hz1 : ZMod.finEquiv 4 (1 : Fin 4) = 1 := rfl
  have hz2 : ZMod.finEquiv 4 (2 : Fin 4) = 2 := rfl
  have hz3 : ZMod.finEquiv 4 (3 : Fin 4) = 3 := rfl
  have hv0 : ((0 : ZMod 4).val : ℂ) = 0 := by rw [show (0 : ZMod 4).val = 0 by decide]; norm_num
  have hv1 : ((1 : ZMod 4).val : ℂ) = 1 := by rw [show (1 : ZMod 4).val = 1 by decide]; norm_num
  have hv2 : ((2 : ZMod 4).val : ℂ) = 2 := by rw [show (2 : ZMod 4).val = 2 by decide]; norm_num
  have hv3 : ((3 : ZMod 4).val : ℂ) = 3 := by rw [show (3 : ZMod 4).val = 3 by decide]; norm_num
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv] at hsum
  rw [hz0, hz1, hz2, hz3, hv0, hv1, hv2, hv3, hc0, hc1, hc2, hc3] at hsum
  simp only [Nat.cast_ofNat, zero_div, zero_mul, zero_add, add_zero] at hsum
  rw [hcot1, hcot3] at hsum
  linear_combination hsum / 2

/-- Root number of `negFourChar` is `1`. -/
theorem negFourChar_rootNumber : negFourChar.rootNumber = 1 := by
  rw [DirichletCharacter.rootNumber]
  split_ifs with h
  · exact absurd h (DirichletCharacter.Odd.not_even _ negFourChar_odd)
  · rw [pow_one]
    have hg : gaussSum negFourChar ZMod.stdAddChar = 2 * I := by
      rw [gaussSum, ← (ZMod.finEquiv 4).toEquiv.sum_comp, Fin.sum_univ_four]
      have h0 : negFourChar (ZMod.finEquiv 4 (0 : Fin 4)) = 0 := by
        rw [show ZMod.finEquiv 4 (0 : Fin 4) = 0 from rfl, negFourChar_apply_zmod]
        exact_mod_cast (by decide : ZMod.χ₄ 0 = 0)
      have h1 : negFourChar (ZMod.finEquiv 4 (1 : Fin 4)) = 1 := by
        rw [show ZMod.finEquiv 4 (1 : Fin 4) = 1 from rfl, negFourChar_apply_zmod]
        exact_mod_cast (by decide : ZMod.χ₄ 1 = 1)
      have h2 : negFourChar (ZMod.finEquiv 4 (2 : Fin 4)) = 0 := by
        rw [show ZMod.finEquiv 4 (2 : Fin 4) = 2 from rfl, negFourChar_apply_zmod]
        exact_mod_cast (by decide : ZMod.χ₄ 2 = 0)
      have h3 : negFourChar (ZMod.finEquiv 4 (3 : Fin 4)) = -1 := by
        rw [show ZMod.finEquiv 4 (3 : Fin 4) = 3 from rfl, negFourChar_apply_zmod]
        exact_mod_cast (by decide : ZMod.χ₄ 3 = -1)
      have hs1 : ZMod.stdAddChar (ZMod.finEquiv 4 (1 : Fin 4)) = I := by
        rw [show ZMod.finEquiv 4 (1 : Fin 4) = ((1 : ℤ) : ZMod 4) from rfl, ZMod.stdAddChar_coe,
          show 2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) = (Real.pi : ℂ) / 2 * I by
            push_cast; ring]
        exact Complex.exp_pi_div_two_mul_I
      have hs3 : ZMod.stdAddChar (ZMod.finEquiv 4 (3 : Fin 4)) = -I := by
        rw [show ZMod.finEquiv 4 (3 : Fin 4) = (3 : ZMod 4) from rfl,
          show (3 : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl, ZMod.stdAddChar_coe,
          show 2 * (Real.pi : ℂ) * I * ((3 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
            (Real.pi : ℂ) * I + (Real.pi : ℂ) / 2 * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
        ring
      simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
      rw [h0, h1, h2, h3, hs1, hs3]
      ring
    have h4 : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num),
        show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      norm_num
    rw [hg, h4]
    field_simp

/-! ### Section 2: Circle Epstein zeta function $Z(s) = 4 \zeta(s) L(s, \chi_{-4})$ -/

/-- The circle Epstein zeta function $Z(s) = 4 \zeta(s) L(s, \chi_{-4})$. -/
noncomputable def circleZeta (s : ℂ) : ℂ :=
  4 * riemannZeta s * negFourChar.LFunction s

/-- Definitional unfolding of `circleZeta`. -/
theorem circleZeta_def (s : ℂ) :
    circleZeta s = 4 * riemannZeta s * negFourChar.LFunction s := by rfl

/-- Absolute summability of $\sum_{m=1}^{\infty} r_2(m) m^{-s}$ on $\mathrm{Re}(s) > 1$. -/
theorem summable_sumTwoSquares_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  have h1 : LSeriesSummable (fun _ : ℕ ↦ (1 : ℂ)) s := LSeriesSummable_one_iff.mpr hs
  have hconv : LSeriesSummable ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ (fun _ : ℕ ↦ (1 : ℂ))) s :=
    h1.convolution h1
  have hdiv_sum : Summable fun m : ℕ ↦
      4 * ‖LSeries.term ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ (fun _ : ℕ ↦ (1 : ℂ))) s (m + 1)‖ :=
    ((summable_nat_add_iff 1).mpr hconv.norm).mul_left 4
  refine Summable.of_norm_bounded hdiv_sum fun m ↦ ?_
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hr2 : (sumTwoSquares (m + 1) : ℝ) ≤ 4 * ((m + 1).divisors.card : ℝ) := by
    have hz : (sumTwoSquares (m + 1) : ℤ) =
        4 * ∑ d ∈ (m + 1).divisors, TauCeti.kroneckerSym (-4) d :=
      sumTwoSquares_eq_four_mul_sum_kronecker hm1
    have hk_le : ∀ d : ℕ, (TauCeti.kroneckerSym (-4) d : ℝ) ≤ 1 := fun d ↦ by
      have hnorm : ‖(TauCeti.kroneckerSym (-4) d : ℂ)‖ ≤ 1 := by
        rw [← negFourChar_apply_natCast]
        exact negFourChar.norm_le_one _
      rw [Complex.norm_intCast] at hnorm
      exact (le_abs_self _).trans (by exact_mod_cast hnorm)
    calc (sumTwoSquares (m + 1) : ℝ)
        = 4 * ∑ d ∈ (m + 1).divisors, (TauCeti.kroneckerSym (-4) d : ℝ) := by
            exact_mod_cast hz
      _ ≤ 4 * ∑ _d ∈ (m + 1).divisors, (1 : ℝ) := by
            gcongr
            exact hk_le _
      _ = 4 * ((m + 1).divisors.card : ℝ) := by simp
  have hconv_val : ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ (fun _ : ℕ ↦ (1 : ℂ))) (m + 1) =
      ((m + 1).divisors.card : ℂ) := by
    rw [LSeries.convolution_def]
    dsimp only
    simp only [mul_one]
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℂ))]
    simp
  rw [norm_mul, Complex.norm_natCast, Complex.cpow_neg, norm_inv,
    Complex.norm_natCast_cpow_of_pos (by positivity), LSeries.term_of_ne_zero (by omega),
    hconv_val, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (by positivity),
    ← div_eq_mul_inv]
  calc (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ s.re
      ≤ (4 * ((m + 1).divisors.card : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right hr2 (Real.rpow_nonneg (by positivity) _)
    _ = 4 * (((m + 1).divisors.card : ℝ) / ((m + 1 : ℕ) : ℝ) ^ s.re) := mul_div_assoc _ _ _

/-- Real-valued summability of $\sum_{m=1}^{\infty} r_2(m) m^{-\sigma}$ for $\sigma > 1$. -/
theorem summable_sumTwoSquares_mul_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
  have hs := (summable_sumTwoSquares_mul_cpow (s := (σ : ℂ)) (by simpa using hσ)).norm
  refine hs.congr fun m ↦ ?_
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hm]
  simp

/-- Dirichlet series representation $Z(s) = \sum_{m=1}^{\infty} r_2(m) m^{-s}$ for
$\mathrm{Re}(s) > 1$. -/
theorem circleZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    circleZeta s = ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  have hζ : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hχ : LSeriesSummable (fun n : ℕ ↦ negFourChar n) s :=
    negFourChar.LSeriesSummable_of_one_lt_re hs
  have hconv : LSeries ((1 : ℕ → ℂ) ⍟ (fun n : ℕ ↦ negFourChar n)) s =
      LSeries (1 : ℕ → ℂ) s * LSeries (fun n : ℕ ↦ negFourChar n) s :=
    LSeries_convolution' hζ hχ
  have hprod : circleZeta s =
      4 * LSeries ((1 : ℕ → ℂ) ⍟ (fun n : ℕ ↦ negFourChar n)) s := by
    rw [circleZeta_def, hconv, LSeries_one_eq_riemannZeta hs, negFourChar.LFunction_eq_LSeries hs]
    ring
  rw [hprod, LSeries, ← tsum_mul_left]
  have hsumm : Summable fun n : ℕ ↦
      4 * LSeries.term ((1 : ℕ → ℂ) ⍟ (fun k : ℕ ↦ negFourChar k)) s n :=
    (hζ.convolution hχ).mul_left 4
  rw [hsumm.tsum_eq_zero_add]
  simp only [LSeries.term_zero, mul_zero, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  rw [LSeries.term_of_ne_zero (by omega), LSeries.convolution_def]
  dsimp only
  simp only [Pi.one_apply, one_mul]
  rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ negFourChar d)]
  have hr2 : (sumTwoSquares (m + 1) : ℂ) = 4 * ∑ d ∈ (m + 1).divisors, negFourChar d := by
    have hz := sumTwoSquares_eq_four_mul_sum_kronecker hm1
    have hc : (sumTwoSquares (m + 1) : ℂ) =
        4 * ∑ d ∈ (m + 1).divisors, (TauCeti.kroneckerSym (-4) d : ℂ) := by
      exact_mod_cast hz
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ (negFourChar_apply_natCast d).symm
  rw [hr2, Complex.cpow_neg, div_eq_mul_inv]
  ring

/-- The completed circle zeta function
$\Lambda_Z(s) = 2^{s + 1} \Lambda(s) \Lambda(s, \chi_{-4})$, extending $\pi^{-s}\Gamma(s) Z(s)$
across removable singularities at negative integers and satisfying $\Lambda_Z(1 - s) = \Lambda_Z(s)$
everywhere on $\mathbb{C}$. -/
noncomputable def completedCircleZeta (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (s + 1) * completedRiemannZeta s * negFourChar.completedLFunction s

/-- Definitional unfolding of `completedCircleZeta`. -/
theorem completedCircleZeta_def (s : ℂ) :
    completedCircleZeta s =
      (2 : ℂ) ^ (s + 1) * completedRiemannZeta s * negFourChar.completedLFunction s := by rfl

/-- Symmetry $\Lambda_Z(1 - s) = \Lambda_Z(s)$ for all $s \in \mathbb{C}$. -/
theorem completedCircleZeta_one_sub (s : ℂ) :
    completedCircleZeta (1 - s) = completedCircleZeta s := by
  rw [completedCircleZeta_def, completedCircleZeta_def, completedRiemannZeta_one_sub,
    negFourChar_isPrimitive.completedLFunction_one_sub s, negFourChar_rootNumber,
    negFourChar_inv, mul_one]
  have h4eq : ((4 : ℕ) : ℂ) ^ (s - 1 / 2) = (2 : ℂ) ^ (2 * (s - 1 / 2)) := by
    rw [Nat.cast_ofNat, Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.cpow_def_of_ne_zero (by norm_num),
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    congr 1; push_cast; ring
  have hpow : (2 : ℂ) ^ ((1 - s) + 1) * ((4 : ℕ) : ℂ) ^ (s - 1 / 2) = (2 : ℂ) ^ (s + 1) := by
    rw [h4eq, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  calc (2 : ℂ) ^ (1 - s + 1) * completedRiemannZeta s *
        (((4 : ℕ) : ℂ) ^ (s - 1 / 2) * negFourChar.completedLFunction s)
      = ((2 : ℂ) ^ ((1 - s) + 1) * ((4 : ℕ) : ℂ) ^ (s - 1 / 2)) *
          completedRiemannZeta s * negFourChar.completedLFunction s := by ring
    _ = (2 : ℂ) ^ (s + 1) * completedRiemannZeta s * negFourChar.completedLFunction s := by
          rw [hpow]

/-- Off the nonpositive integers, `completedCircleZeta s` coincides with $\pi^{-s}\Gamma(s)Z(s)$. -/
theorem completedCircleZeta_eq_of_not_neg_nat {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    completedCircleZeta s = (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hΓR₁ : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs (2 * n) (by simpa [mul_comm] using hn)
  have hΓR₂ : Complex.Gammaℝ (s + 1) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs (2 * n + 1) (by push_cast; linear_combination hn)
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hζ : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
    riemannZeta_def_of_ne_zero hs0
  have hL : negFourChar.LFunction s =
      negFourChar.completedLFunction s / Complex.Gammaℝ (s + 1) := by
    rw [negFourChar.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),
      negFourChar_odd.gammaFactor_def]
  have hdel : Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := by
    rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℂ_def]
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) by norm_num,
      Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le]
    norm_num
  have h2pow : (2 : ℂ) ^ (s + 1) * (2 : ℂ) ^ (-s) = 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero]
    simp
  rw [completedCircleZeta_def, circleZeta_def, hζ, hL]
  have hdiv : 4 * (completedRiemannZeta s / Complex.Gammaℝ s) *
      (negFourChar.completedLFunction s / Complex.Gammaℝ (s + 1)) =
      4 * completedRiemannZeta s * negFourChar.completedLFunction s /
        (Complex.Gammaℝ s * Complex.Gammaℝ (s + 1)) := by ring
  rw [hdiv, hdel, h2pi]
  have hne : (2 : ℂ) * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))) hΓ
  symm
  rw [mul_div_assoc', div_eq_iff hne]
  calc (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        (4 * completedRiemannZeta s * negFourChar.completedLFunction s)
      = 2 * (2 : ℂ) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          completedRiemannZeta s * negFourChar.completedLFunction s := by ring
    _ = 2 * ((2 : ℂ) ^ (s + 1) * (2 : ℂ) ^ (-s)) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          completedRiemannZeta s * negFourChar.completedLFunction s := by rw [h2pow]
    _ = (2 : ℂ) ^ (s + 1) * completedRiemannZeta s * negFourChar.completedLFunction s *
          (2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s) := by ring

/-- Functional equation (``) away from integer poles of `Gamma`:
$\pi^{-s} \Gamma(s) Z(s) = \pi^{-(1-s)} \Gamma(1 - s) Z(1 - s)$. -/
theorem circleZeta_functional_eq {s : ℂ} (hs : ∀ n : ℤ, s ≠ (n : ℂ)) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) * circleZeta (1 - s) := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ hs (-(n : ℤ)) (by simpa using h)
  have h1s_nat : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n h ↦
    hs ((n : ℤ) + 1) (by push_cast; linear_combination -h)
  rw [← completedCircleZeta_eq_of_not_neg_nat hs_nat,
    ← completedCircleZeta_eq_of_not_neg_nat h1s_nat, completedCircleZeta_one_sub]

/-- Functional equation (``) inside the open critical strip
$0 < \mathrm{Re}(s) < 1$. -/
theorem circleZeta_functional_eq_of_re_mem_Ioo {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) * circleZeta (1 - s) := by
  refine circleZeta_functional_eq fun n hn ↦ ?_
  have hre := congrArg Complex.re hn
  simp only [intCast_re] at hre
  rcases le_or_gt n 0 with hn0 | hn1
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith

/-- Asymmetric functional equation for `circleZeta`:
$Z(1 - s) = \pi^{-2s} \Gamma(s)^2 \sin(\pi s) Z(s)$ whenever $s \notin \mathbb{Z}_{\le 0}$ and
$s \ne 1$. -/
theorem circleZeta_one_sub_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (hs1 : s ≠ 1) :
    circleZeta (1 - s) =
      (Real.pi : ℂ) ^ (-2 * s) * Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) *
        circleZeta s := by
  by_cases h1s : ∃ m : ℕ, 1 - s = -(m : ℂ)
  · obtain ⟨m, hm⟩ := h1s
    have hsm : s = (m : ℂ) + 1 := by linear_combination -hm
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (by simpa using hsm) hs1
      · exact Nat.one_le_iff_ne_zero.mpr hm0
    have hsin : Complex.sin ((Real.pi : ℂ) * s) = 0 := by
      rw [hsm, mul_add, mul_one, Complex.sin_add_pi,
        show (Real.pi : ℂ) * (m : ℂ) = ((m : ℤ) : ℂ) * Real.pi by push_cast; ring,
        Complex.sin_int_mul_pi, neg_zero]
    have hZ0 : circleZeta (1 - s) = 0 := by
      rw [hm, circleZeta_def]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hmk : -((m : ℂ)) = -2 * ((j : ℂ) + 1) := by
          have : m = 2 * (j + 1) := by omega
          rw [this]; push_cast; ring
        rw [hmk, riemannZeta_neg_two_mul_nat_add_one j, mul_zero, zero_mul]
      · have hmk : -((m : ℂ)) = -(2 * (k : ℂ)) - 1 := by rw [hk]; push_cast; ring
        rw [hmk, negFourChar_odd.LFunction_neg_two_mul_nat_sub_one k, mul_zero]
    rw [hZ0, hsin, mul_zero, zero_mul]
  · push Not at h1s
    have hfe : (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s =
        (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) * circleZeta (1 - s) := by
      rw [← completedCircleZeta_eq_of_not_neg_nat hs,
        ← completedCircleZeta_eq_of_not_neg_nat h1s, completedCircleZeta_one_sub]
    have hΓ1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s
    have hnepi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi1s : (Real.pi : ℂ) ^ (-(1 - s)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnepi)
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hrefl
      exact mul_ne_zero (Complex.Gamma_ne_zero hs) hΓ1s hrefl
    have hfrac : Complex.Gamma s / Complex.Gamma (1 - s) =
        Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ) := by
      have h1 : Complex.Gamma s * Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s) =
          (Real.pi : ℂ) := by rw [hrefl, div_mul_cancel₀ _ hsin_ne]
      rw [div_eq_div_iff hΓ1s hnepi]
      calc Complex.Gamma s * (Real.pi : ℂ)
          = Complex.Gamma s *
              (Complex.Gamma s * Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s)) := by
            rw [h1]
        _ = Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma (1 - s) := by
            ring
    have hpipow : (Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹ * (Real.pi : ℂ)⁻¹ =
        (Real.pi : ℂ) ^ (-2 * s) := by
      rw [← Complex.cpow_neg (Real.pi : ℂ) (-(1 - s)), ← Complex.cpow_add _ _ hnepi,
        ← Complex.cpow_neg_one (Real.pi : ℂ), ← Complex.cpow_add _ _ hnepi]
      congr 1; ring
    have hsol : circleZeta (1 - s) = (Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹ *
        (Complex.Gamma s / Complex.Gamma (1 - s)) * circleZeta s := by
      have hmul := mul_ne_zero hpi1s hΓ1s
      rw [mul_assoc ((Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹),
        mul_comm ((Real.pi : ℂ) ^ (-s) * _)]
      apply mul_left_cancel₀ hmul
      calc ((Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s)) * circleZeta (1 - s)
          = (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s := hfe.symm
        _ = (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
              (Complex.Gamma s / Complex.Gamma (1 - s) * circleZeta s *
                ((Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹)) := by
            field_simp
    rw [hsol, hfrac]
    calc (Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹ *
          (Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * circleZeta s
        = ((Real.pi : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(1 - s)))⁻¹ * (Real.pi : ℂ)⁻¹) *
            Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) * circleZeta s := by ring
      _ = (Real.pi : ℂ) ^ (-2 * s) * Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s) *
            circleZeta s := by rw [hpipow]

/-- Value at $s = 0$: $Z(0) = -1$. -/
theorem circleZeta_zero : circleZeta 0 = -1 := by
  have hfe := DirichletCharacter.LFunction_one_sub_eq_of_odd
    negFourChar_isPrimitive negFourChar_ne_one negFourChar_odd (s := 1) (by simp)
  rw [sub_self, negFourChar_rootNumber, negFourChar_inv, negFourChar_LFunction_one,
    Complex.Gammaℂ_one, mul_one, mul_div_assoc', Complex.sin_pi_div_two, mul_one] at hfe
  have h4 : ((4 : ℕ) : ℂ) ^ ((1 : ℂ) - 1 / 2) = 2 := by
    rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    norm_num
  have hL0 : negFourChar.LFunction 0 = 1 / 2 := by
    rw [hfe, h4]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    norm_num
  rw [circleZeta_def, riemannZeta_zero, hL0]
  norm_num

/-- Simple pole residue of $Z(s)$ at $s = 1$: $\lim_{s \to 1} (s - 1) Z(s) = \pi$. -/
theorem tendsto_sub_one_mul_circleZeta :
    Tendsto (fun s : ℂ ↦ (s - 1) * circleZeta s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
  have hL : Tendsto (fun s : ℂ ↦ 4 * negFourChar.LFunction s) (𝓝[≠] 1)
      (𝓝 (4 * negFourChar.LFunction 1)) :=
    ((DirichletCharacter.differentiable_LFunction negFourChar_ne_one 1).continuousAt.const_mul
      4).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := riemannZeta_residue_one.mul hL
  rw [negFourChar_LFunction_one, show 1 * (4 * ((Real.pi : ℂ) / 4)) = (Real.pi : ℂ) by ring] at hmul
  refine hmul.congr fun s ↦ ?_
  rw [circleZeta_def]
  ring

/-- `circleZeta` is complex-differentiable at every $s \ne 1$. -/
theorem circleZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ circleZeta s := by
  change DifferentiableAt ℂ (fun z : ℂ ↦ 4 * riemannZeta z * negFourChar.LFunction z) s
  exact ((differentiableAt_riemannZeta hs).const_mul 4).mul
    (DirichletCharacter.differentiable_LFunction negFourChar_ne_one s)

/-- `circleZeta` is complex-analytic at every $s \ne 1$. -/
theorem circleZeta_analyticAt {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ circleZeta s :=
  (analyticAt_const.mul
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton s hs)).mul
    ((DirichletCharacter.differentiable_LFunction negFourChar_ne_one).analyticAt s)

/-- Clearing the simple pole at $s = 1$ makes
`Function.update (fun s ↦ (s - 1) * circleZeta s) 1 π` entire. -/
theorem differentiable_update_sub_one_mul_circleZeta :
    Differentiable ℂ (Function.update (fun s : ℂ ↦ (s - 1) * circleZeta s) 1 (Real.pi : ℂ)) := by
  intro z
  rcases eq_or_ne z 1 with rfl | hz
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_update_same.mpr tendsto_sub_one_mul_circleZeta)).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    have heq : (fun u : ℂ ↦ (u - 1) * circleZeta u) =ᶠ[𝓝 w]
        Function.update (fun u : ℂ ↦ (u - 1) * circleZeta u) 1 (Real.pi : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      simp [Function.update_of_ne hu]
    exact (((differentiableAt_id.sub_const 1).mul
      (circleZeta_differentiableAt hw))).congr_of_eventuallyEq heq.symm
  · have heq : (fun u : ℂ ↦ (u - 1) * circleZeta u) =ᶠ[𝓝 z]
        Function.update (fun u : ℂ ↦ (u - 1) * circleZeta u) 1 (Real.pi : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu
      simp [Function.update_of_ne hu]
    exact (((differentiableAt_id.sub_const 1).mul
      (circleZeta_differentiableAt hz))).congr_of_eventuallyEq heq.symm

/-- Polynomial vertical-strip bound (`` ingredient) for `circleZeta` on any strip
$a \le \mathrm{Re}(s) \le b$ at height $1 \le |\mathrm{Im}(s)|$. -/
theorem exists_norm_circleZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖circleZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hζ⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip a b
  obtain ⟨C₂, A₂, B₂, hC₂, hA₂, hB₂, hL⟩ := DirichletCharacter.exists_norm_LFunction_le_on_strip a b
  refine ⟨4 * C₁ * (C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂), A₁ + B₂, by positivity, by positivity,
    fun s hsa hsb him ↦ ?_⟩
  have hζs := hζ s hsa hsb him
  have hLs := hL negFourChar negFourChar_isPrimitive negFourChar_ne_one s hsa hsb
  have him4 : |s.im| + 4 ≤ 4 * (1 + |s.im|) := by linarith
  have hLs' : ‖negFourChar.LFunction s‖ ≤
      C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂ * (1 + |s.im|) ^ B₂ := by
    refine hLs.trans ?_
    have hpow : (|s.im| + 4) ^ B₂ ≤ (4 * (1 + |s.im|)) ^ B₂ :=
      Real.rpow_le_rpow (by positivity) him4 (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    calc C₂ * ((4 : ℕ) : ℝ) ^ A₂ * (|s.im| + 4) ^ B₂
        ≤ C₂ * (4 : ℝ) ^ A₂ * ((4 : ℝ) ^ B₂ * (1 + |s.im|) ^ B₂) := by
            gcongr; norm_num
      _ = C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂ * (1 + |s.im|) ^ B₂ := by ring
  rw [circleZeta_def, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 4 * ‖riemannZeta s‖ * ‖negFourChar.LFunction s‖
      ≤ 4 * (C₁ * (1 + |s.im|) ^ A₁) *
          (C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂ * (1 + |s.im|) ^ B₂) := by gcongr
    _ = 4 * C₁ * (C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂) *
          ((1 + |s.im|) ^ A₁ * (1 + |s.im|) ^ B₂) := by ring
    _ = 4 * C₁ * (C₂ * (4 : ℝ) ^ A₂ * (4 : ℝ) ^ B₂) * (1 + |s.im|) ^ (A₁ + B₂) := by
          rw [← Real.rpow_add (by positivity)]

/-! ### Section 3: Beta–Gamma weight kernel, Mellin inversion, and tail estimate -/

/-- The Riesz circle weight kernel $\upphi_w(t) = (1 - t)^w$ for $t \in (0, 1]$ and $0$
otherwise. -/
noncomputable def circleWeightKernel (w : ℝ) (t : ℝ) : ℂ :=
  if 0 < t ∧ t ≤ 1 then (((1 - t) ^ w : ℝ) : ℂ) else 0

/-- Definitional unfolding of `circleWeightKernel`. -/
theorem circleWeightKernel_def (w t : ℝ) :
    circleWeightKernel w t = if 0 < t ∧ t ≤ 1 then (((1 - t) ^ w : ℝ) : ℂ) else 0 := by rfl

/-- For $w > 0$, `circleWeightKernel w` is continuous at every $t > 0$ (including $t = 1$). -/
theorem continuousAt_circleWeightKernel {w : ℝ} (hw : 0 < w) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (circleWeightKernel w) t := by
  have heq : circleWeightKernel w =ᶠ[𝓝 t] fun x : ℝ ↦ ((max 0 (1 - x) ^ w : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [circleWeightKernel_def]
    by_cases hx1 : x ≤ 1
    · simp only [hx, hx1, and_self, ↓reduceIte, max_eq_right (sub_nonneg.mpr hx1)]
    · have hlt : 1 - x < 0 := by linarith
      simp only [hx, hx1, and_false, ↓reduceIte, max_eq_left hlt.le, Real.zero_rpow hw.ne',
        Complex.ofReal_zero]
  refine ContinuousAt.congr ?_ heq.symm
  exact Complex.continuous_ofReal.continuousAt.comp
    ((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
      (fun _ ↦ Or.inr hw.le) |>.continuousAt)

private lemma circleWeightKernel_mellin_eqOn (w : ℝ) (s : ℂ) :
    Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • circleWeightKernel w t)
      ((Set.Ioc 0 1).indicator fun t : ℝ ↦
        (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ (((w : ℂ) + 1) - 1))
      (Set.Ioi 0) := by
  intro t ht
  dsimp only
  rw [circleWeightKernel_def]
  split_ifs with h
  · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨h.1, h.2⟩
    rw [Set.indicator_of_mem hmem, smul_eq_mul, add_sub_cancel_right,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (sub_nonneg.mpr h.2)]
  · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun hm ↦ h ⟨hm.1, hm.2⟩
    rw [Set.indicator_of_notMem hnot, smul_zero]

/-- Mellin convergence of `circleWeightKernel w` for $w > -1$ and $\mathrm{Re}(s) > 0$. -/
theorem mellinConvergent_circleWeightKernel {w : ℝ} (hw : -1 < w) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (circleWeightKernel w) s := by
  have hbeta := Complex.betaIntegral_convergent hs (by simp; linarith : 0 < ((w : ℂ) + 1).re)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbeta
  rw [MellinConvergent,
    integrableOn_congr_fun (circleWeightKernel_mellin_eqOn w s) measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi, Set.indicator_indicator,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, integrable_indicator_iff measurableSet_Ioc]
  exact hbeta

/-- Exact Beta–Gamma formula for the Mellin transform of `circleWeightKernel`:
$\int_0^1 t^{s-1}(1-t)^w\,dt = \frac{\Gamma(s)\Gamma(w+1)}{\Gamma(s+w+1)}$ for $w > -1$,
$\mathrm{Re}(s) > 0$. -/
theorem mellin_circleWeightKernel {w : ℝ} (hw : -1 < w) {s : ℂ} (hs : 0 < s.re) :
    mellin (circleWeightKernel w) s =
      Complex.Gamma s * Complex.Gamma ((w : ℂ) + 1) / Complex.Gamma (s + (w : ℂ) + 1) := by
  have hm_eq : mellin (circleWeightKernel w) s = Complex.betaIntegral s ((w : ℂ) + 1) := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi (circleWeightKernel_mellin_eqOn w s),
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one, Complex.betaIntegral]
  have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hs
    (by simp; linarith : 0 < ((w : ℂ) + 1).re)
  have hΓne : Complex.Gamma (s + ((w : ℂ) + 1)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [hm_eq, eq_div_iff (by simpa [add_assoc] using hΓne), add_assoc s (w : ℂ) 1]
  linear_combination hbg.symm

private lemma continuous_gamma_add_mul_I {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((c : ℂ) + (t : ℂ) * I) :=
    Complex.differentiableAt_Gamma _ fun n hm ↦ by
      have := congrArg Complex.re hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hd.continuousAt.comp (g := Complex.Gamma) (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
    ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt)

/-- Vertical $L^1$-integrability of `mellin (circleWeightKernel w)` along
$\mathrm{Re}(s) = \sigma$ for $w > 0$ and $\sigma > 0$. -/
theorem verticalIntegrable_mellin_circleWeightKernel {w : ℝ} (hw : 0 < w) {σ : ℝ}
    (hσ : 0 < σ) :
    Complex.VerticalIntegrable (mellin (circleWeightKernel w)) σ := by
  have hw1 : -1 < w := by linarith
  have heq : (fun t : ℝ ↦ mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
        Complex.Gamma (((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.Gamma ((w : ℂ) + 1) := by
    funext t
    rw [mellin_circleWeightKernel hw1 (by simp [hσ]),
      show (σ : ℂ) + (t : ℂ) * I + (w : ℂ) + 1 = ((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I by
        push_cast; ring]
    ring
  rw [Complex.VerticalIntegrable, heq]
  refine Integrable.mul_const ?_ _
  obtain ⟨_, c₂, _, hc₂, hdiv⟩ := Complex.exists_vertical_Gamma_div_bounds σ (σ + w + 1)
  have hcont : Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
      Complex.Gamma (((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I) :=
    (continuous_gamma_add_mul_I hσ).div (continuous_gamma_add_mul_I (by linarith))
      fun t ↦ Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h_mid : IntegrableOn
      (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
        Complex.Gamma (((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Icc (-1 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have h_right : IntegrableOn
      (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
        Complex.Gamma (((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(w + 1) < -1) zero_lt_one).const_mul
      c₂).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    have h1 := (hdiv t (by rw [abs_of_pos (zero_lt_one.trans ht)]; exact ht.le)).2
    rwa [abs_of_pos (zero_lt_one.trans ht), show σ - (σ + w + 1) = -(w + 1) by ring] at h1
  have h_left : IntegrableOn
      (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
        Complex.Gamma (((σ + w + 1 : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Iio (-1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ c₂ * (-t) ^ (-(w + 1))) (Set.Iio (-1 : ℝ)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (1 : ℝ))
        (f := fun t : ℝ ↦ c₂ * t ^ (-(w + 1)))
      have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hpre] at hmp
      exact hmp.mpr
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -(w + 1) < -1) zero_lt_one).const_mul c₂)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [Set.mem_Iio] at ht
    have hneg : 1 ≤ |t| := by rw [abs_of_neg (ht.trans (by norm_num))]; linarith
    have h1 := (hdiv t hneg).2
    rwa [abs_of_neg (ht.trans (by norm_num)), show σ - (σ + w + 1) = -(w + 1) by ring] at h1
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (h_left.union h_mid).union h_right

/-- Pointwise Mellin inversion for `circleWeightKernel w` when $w > 0$, $\sigma > 0$,
and $t > 0$. -/
theorem mellinInv_mellin_circleWeightKernel {w : ℝ} (hw : 0 < w) {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) :
    mellinInv σ (mellin (circleWeightKernel w)) t = circleWeightKernel w t :=
  mellinInv_mellin_eq σ (circleWeightKernel w) ht
    (mellinConvergent_circleWeightKernel (by linarith) (by simp [hσ]))
    (verticalIntegrable_mellin_circleWeightKernel hw hσ)
    (continuousAt_circleWeightKernel hw ht)

private lemma cpow_div_eq_mul_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a : ℂ) / (b : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ (-s) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  rw [← Complex.ofReal_div, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0, ← Complex.exp_add,
    ← Complex.ofReal_log (div_pos ha hb).le, Real.log_div ha.ne' hb.ne',
    ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
  congr 1; push_cast; ring

private lemma summable_norm_circleZeta_term_mellin {w σ Y : ℝ} (hσ : 1 < σ) (hY : 0 < Y) :
    Summable fun m : ℕ ↦
      ∫ t : ℝ, ‖(sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ := by
  have hr := (summable_sumTwoSquares_mul_rpow hσ).mul_right
    (Y ^ σ * ∫ t : ℝ, ‖mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I)‖)
  refine hr.congr fun m ↦ ?_
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hnorm_eq : (fun t : ℝ ↦
      ‖(sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖) =
      fun t : ℝ ↦ ((sumTwoSquares (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-σ) * Y ^ σ) *
        ‖mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I)‖ := by
    funext t
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hY]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    ring
  rw [hnorm_eq, integral_const_mul]
  ring

private lemma integrable_circleZeta_term_mellin {w σ Y : ℝ} (hw : 0 < w) (hσ : 0 < σ)
    (hY : 0 < Y) (m : ℕ) :
    Integrable fun t : ℝ ↦
      (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hvert := verticalIntegrable_mellin_circleWeightKernel hw hσ
  have heq : (fun t : ℝ ↦
      (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ ((sumTwoSquares (m + 1) : ℂ) * (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
        ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) := by
    funext t; ring
  rw [heq]
  have hline : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (sumTwoSquares (m + 1) : ℂ) * (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
        ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) volume :=
    ((continuous_const.mul (Continuous.const_cpow hline
      (Or.inl (ofReal_ne_zero.mpr hY.ne')))).mul
      (Continuous.const_cpow hline.neg
        (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).aestronglyMeasurable
  refine hvert.bdd_mul (c := (sumTwoSquares (m + 1) : ℝ) * Y ^ σ * ((m + 1 : ℕ) : ℝ) ^ (-σ))
    hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hY,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
  simp

/-- Finite sum representation of $\sum_{0 \le m \le Y} r_2(m) (1 - m / Y)^w$ as
$1 + \sum_{m=1}^\infty r_2(m) \upphi_w(m / Y)$ for $Y > 0$. -/
theorem tsum_sumTwoSquares_mul_circleWeightKernel_eq_sum {w : ℝ} {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℂ) * ((1 - (m : ℝ) / Y) ^ w : ℝ)) =
      1 + ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) * circleWeightKernel w (((m + 1 : ℕ) : ℝ) / Y) := by
  have hfin : ∀ m ∉ Finset.range ⌊Y⌋₊,
      (sumTwoSquares (m + 1) : ℂ) * circleWeightKernel w (((m + 1 : ℕ) : ℝ) / Y) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hgt : 1 < ((m + 1 : ℕ) : ℝ) / Y :=
      (one_lt_div hY).mpr (Nat.lt_of_floor_lt (by omega : ⌊Y⌋₊ < m + 1))
    rw [circleWeightKernel_def]
    split_ifs with h
    · linarith [h.2]
    · simp
  rw [tsum_eq_sum hfin, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)]
  have hterm0 : (sumTwoSquares 0 : ℂ) * ((1 - ((0 : ℕ) : ℝ) / Y) ^ w : ℝ) = 1 := by
    simp [sumTwoSquares_zero]
  rw [hterm0]
  congr 1
  have herase : (Finset.Icc 0 ⌊Y⌋₊).erase 0 = Finset.Icc 1 ⌊Y⌋₊ := by
    ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]
  rcases eq_or_ne ⌊Y⌋₊ 0 with hfl0 | _
  · simp [hfl0]
  · have hIcc : Finset.Icc 1 ⌊Y⌋₊ = (Finset.range ⌊Y⌋₊).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨m - 1, by omega, by omega⟩,
        fun ⟨k, hk, hkm⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ Y :=
      (Nat.le_floor_iff hY.le).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
    rw [circleWeightKernel_def]
    split_ifs with h
    · rfl
    · exact absurd ⟨by positivity, (div_le_one hY).mpr hm_le⟩ h

/-- Integrability of $t \mapsto Z(\sigma + i t) \check{\upphi}_w(\sigma + i t) Y^{\sigma + i t}$ on
$\mathbb{R}$ for $w > 0$, $\sigma > 1$, $Y > 0$. -/
theorem integrable_circleZeta_mul_mellin_circleWeightKernel {w : ℝ} (hw : 0 < w) {σ Y : ℝ}
    (hσ : 1 < σ) (hY : 0 < Y) :
    Integrable fun t : ℝ ↦
      circleZeta ((σ : ℂ) + (t : ℂ) * I) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
  have hvert := verticalIntegrable_mellin_circleWeightKernel hw (by linarith : 0 < σ)
  have hline : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hZ_cont : Continuous fun t : ℝ ↦ circleZeta ((σ : ℂ) + (t : ℂ) * I) :=
    continuous_iff_continuousAt.mpr fun t ↦ (circleZeta_differentiableAt fun h ↦ by
      have := congrArg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, one_re] at this
      linarith).continuousAt.comp (g := circleZeta) (f := fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * I)
      hline.continuousAt
  let M : ℝ := ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-σ)
  have heq : (fun t : ℝ ↦ circleZeta ((σ : ℂ) + (t : ℂ) * I) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ (circleZeta ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) := by
    funext t; ring
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      circleZeta ((σ : ℂ) + (t : ℂ) * I) * (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) volume :=
    (hZ_cont.mul
      (Continuous.const_cpow hline (Or.inl (ofReal_ne_zero.mpr hY.ne')))).aestronglyMeasurable
  refine hvert.bdd_mul (c := M * Y ^ σ) hmeas (Eventually.of_forall fun t ↦ ?_)
  have hZ_le : ‖circleZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    rw [circleZeta_eq_LSeries (by simp [hσ] : 1 < ((σ : ℂ) + (t : ℂ) * I).re)]
    refine (norm_tsum_le_tsum_norm
      (summable_sumTwoSquares_mul_cpow (by simp [hσ])).norm).trans_eq ?_
    refine tsum_congr fun m ↦ ?_
    rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact mul_le_mul_of_nonneg_right hZ_le (Real.rpow_nonneg hY.le _)

/-- Mellin inversion contour identity (``): for $w > 0$, $\sigma > 1$, $Y > 0$,
$\sum_{m=1}^{\infty} r_2(m) \upphi_w(m / Y) = \frac{1}{2\pi} \int_{-\infty}^{\infty}
Z(\sigma + i t) \check{\upphi}_w(\sigma + i t) Y^{\sigma + i t}\,dt$. -/
theorem tsum_sumTwoSquares_mul_circleWeightKernel_eq_integral {w : ℝ} (hw : 0 < w) {σ Y : ℝ}
    (hσ : 1 < σ) (hY : 0 < Y) :
    ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) * circleWeightKernel w (((m + 1 : ℕ) : ℝ) / Y) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, circleZeta ((σ : ℂ) + (t : ℂ) * I) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
      mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
      (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (integrable_circleZeta_term_mellin hw (by linarith) hY)
    (summable_norm_circleZeta_term_mellin hσ hY)
  have hZ : ∀ t : ℝ, (∑' m : ℕ, F m t) =
      circleZeta ((σ : ℂ) + (t : ℂ) * I) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := fun t ↦ by
    dsimp only [F]
    rw [circleZeta_eq_LSeries (by simp [hσ] : 1 < ((σ : ℂ) + (t : ℂ) * I).re),
      ← tsum_mul_right, ← tsum_mul_right]
  have hterm : ∀ m : ℕ,
      (sumTwoSquares (m + 1) : ℂ) * circleWeightKernel w (((m + 1 : ℕ) : ℝ) / Y) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F m t := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hinv := mellinInv_mellin_circleWeightKernel hw (by linarith : 0 < σ) (div_pos hm_pos hY)
    rw [← hinv, mellinInv]
    simp only [Complex.real_smul, smul_eq_mul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]
    have hpow : (((((m + 1 : ℕ) : ℝ) / Y : ℝ) : ℂ)) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
        ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) * (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
      rw [Complex.ofReal_div, cpow_div_eq_mul_neg hm_pos hY, Complex.ofReal_natCast, neg_neg]
    rw [hpow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, hswap]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hZ)

private lemma integral_set_circleZeta_mul_mellin_eq_tsum {w : ℝ} (hw : 0 < w) {σ Y : ℝ}
    (hσ : 1 < σ) (hY : 0 < Y) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ t in S,
        circleZeta ((σ : ℂ) + (t : ℂ) * I) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) *
        ∫ t in S,
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
            ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) := by
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (sumTwoSquares (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
      mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
      (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict S) := fun m ↦
    (integrable_circleZeta_term_mellin hw (by linarith) hY m).integrableOn
  have hF_sum : Summable fun m : ℕ ↦ ∫ t in S, ‖F m t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _)
      (fun m ↦ setIntegral_le_integral
        (integrable_circleZeta_term_mellin hw (by linarith) hY m).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _))
      (summable_norm_circleZeta_term_mellin hσ hY)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hZ : ∀ t : ℝ, (∑' m : ℕ, F m t) =
      circleZeta ((σ : ℂ) + (t : ℂ) * I) *
        mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := fun t ↦ by
    dsimp only [F]
    rw [circleZeta_eq_LSeries (by simp [hσ] : 1 < ((σ : ℂ) + (t : ℂ) * I).re),
      ← tsum_mul_right, ← tsum_mul_right]
  rw [← integral_congr_ae (Eventually.of_forall hZ), ← hswap]
  refine tsum_congr fun m ↦ ?_
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hS fun t _ ↦ ?_
  dsimp only [F]
  have hpow : ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) =
      (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * ((m + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) := by
    rw [← Complex.ofReal_natCast (m + 1)]
    exact cpow_div_eq_mul_neg hY hm_pos _
  rw [hpow]
  ring

/-- Term-by-term integral interchange on `Set.Ioi T` (`eq:2.3` tail split). -/
theorem integral_Ioi_circleZeta_mul_mellin_eq_tsum {w : ℝ} (hw : 0 < w) {σ Y : ℝ}
    (hσ : 1 < σ) (hY : 0 < Y) (T : ℝ) :
    ∫ t in Set.Ioi T,
        circleZeta ((σ : ℂ) + (t : ℂ) * I) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) *
        ∫ t in Set.Ioi T,
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
            ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) :=
  integral_set_circleZeta_mul_mellin_eq_tsum hw hσ hY measurableSet_Ioi

/-- Term-by-term integral interchange on `Set.Iio (-T)` (`eq:2.3` tail split). -/
theorem integral_Iio_circleZeta_mul_mellin_eq_tsum {w : ℝ} (hw : 0 < w) {σ Y : ℝ}
    (hσ : 1 < σ) (hY : 0 < Y) (T : ℝ) :
    ∫ t in Set.Iio (-T),
        circleZeta ((σ : ℂ) + (t : ℂ) * I) *
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) *
        ∫ t in Set.Iio (-T),
          mellin (circleWeightKernel w) ((σ : ℂ) + (t : ℂ) * I) *
            ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) :=
  integral_set_circleZeta_mul_mellin_eq_tsum hw hσ hY measurableSet_Iio

private lemma norm_digamma_sub_digamma_add_three_halves_le {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) :
    ‖Complex.digamma ((σ : ℂ) + (t : ℂ) * I) -
        Complex.digamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)‖ ≤ (23 / 2 : ℝ) / |t| := by
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hdig : ∀ w : ℂ, 0 < w.re → |t| ≤ ‖w‖ → ‖Complex.digamma w - Complex.log w‖ ≤ 5 / |t| :=
    fun w hw hnw ↦ by
      have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
        rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.arg_of_re_nonneg hw.le]
        exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hd := Complex.norm_digamma_sub_log_le_of_abs_arg_le
        (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
      rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hd
      norm_num at hd
      exact hd.trans (div_le_div_of_nonneg_left (by norm_num) ht_pos hnw)
  have hd1 := hdig z (by simp [z, hσ]) (by simpa [z] using Complex.abs_im_le_norm z)
  have hd2 := hdig (z + 3 / 2) (by simp [z]; linarith)
    (by simpa [z] using Complex.abs_im_le_norm (z + 3 / 2))
  have hlog : ‖Complex.log (z + 3 / 2) - Complex.log z‖ ≤ (3 / 2 : ℝ) / |t| := by
    let g : ℝ → ℂ := fun u ↦ Complex.log (z + (u : ℂ))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u ↦ (z + (u : ℂ))⁻¹) (C := |t|⁻¹)
      (fun u hu ↦ by
        have hslit : z + (u : ℂ) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by
            simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero]
            linarith [(Set.mem_Icc.mp hu).1]))
        have hd : HasDerivAt (fun y : ℝ ↦ Complex.log (z + (y : ℂ))) ((z + (u : ℂ))⁻¹) u := by
          simpa using (((Complex.hasDerivAt_log hslit).comp (u : ℂ)
            ((hasDerivAt_id (u : ℂ)).const_add z)).comp_ofReal)
        exact hd.hasDerivWithinAt)
      (fun u _ ↦ by
        rw [norm_inv]
        exact inv_anti₀ ht_pos (by simpa [z] using Complex.abs_im_le_norm (z + (u : ℂ))))
      (convex_Icc 0 (3 / 2)) (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num))
    simp only [g, Complex.ofReal_zero, add_zero, Real.norm_eq_abs, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hmv
    rw [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num] at hmv
    simpa [div_eq_mul_inv, mul_comm] using hmv
  have hsplit : Complex.digamma z - Complex.digamma (z + 3 / 2) =
      (Complex.digamma z - Complex.log z) + (Complex.log z - Complex.log (z + 3 / 2)) -
        (Complex.digamma (z + 3 / 2) - Complex.log (z + 3 / 2)) := by ring
  rw [hsplit]
  calc ‖(Complex.digamma z - Complex.log z) + (Complex.log z - Complex.log (z + 3 / 2)) -
          (Complex.digamma (z + 3 / 2) - Complex.log (z + 3 / 2))‖
      ≤ ‖(Complex.digamma z - Complex.log z) + (Complex.log z - Complex.log (z + 3 / 2))‖ +
          ‖Complex.digamma (z + 3 / 2) - Complex.log (z + 3 / 2)‖ := norm_sub_le _ _
    _ ≤ (‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z - Complex.log (z + 3 / 2)‖) +
          ‖Complex.digamma (z + 3 / 2) - Complex.log (z + 3 / 2)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (5 / |t| + (3 / 2 : ℝ) / |t|) + 5 / |t| := by
        rw [norm_sub_rev (Complex.log z) (Complex.log (z + 3 / 2))]
        gcongr
    _ = (23 / 2 : ℝ) / |t| := by ring

private lemma hasDerivAt_gamma_ratio {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.Gamma ((σ : ℂ) + (x : ℂ) * I) /
        Complex.Gamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2))
      ((Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) / Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)) *
        (I * (Complex.digamma ((σ : ℂ) + (t : ℂ) * I) -
          Complex.digamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)))) t := by
  have hslit : ∀ (c : ℝ), 0 < σ + c → ∀ x : ℝ, (σ : ℂ) + (x : ℂ) * I + (c : ℂ) ∈ slitPlane :=
    fun c hc x ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hline : HasDerivAt (fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * I) I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (σ : ℂ)
  have hl : ∀ (c : ℝ) (hc : 0 < σ + c),
      HasDerivAt (fun x : ℝ ↦ TauCeti.logGamma ((σ : ℂ) + (x : ℂ) * I + (c : ℂ)))
        (Complex.digamma ((σ : ℂ) + (t : ℂ) * I + (c : ℂ)) * I) t := fun c hc ↦ by
    have hlog := (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds (hslit c hc t))).hasDerivAt
    rw [TauCeti.deriv_logGamma (hslit c hc t)] at hlog
    exact hlog.comp t (by simpa using hline.add_const (c : ℂ))
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by norm_num
  have hl₁ : HasDerivAt (fun x : ℝ ↦ TauCeti.logGamma ((σ : ℂ) + (x : ℂ) * I))
      (Complex.digamma ((σ : ℂ) + (t : ℂ) * I) * I) t := by
    simpa using hl 0 (by linarith)
  have hl₂ : HasDerivAt (fun x : ℝ ↦ TauCeti.logGamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2))
      (Complex.digamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) * I) t := by
    simpa [h32] using hl (3 / 2) (by linarith)
  have heq_pt : ∀ x : ℝ, Complex.Gamma ((σ : ℂ) + (x : ℂ) * I) /
      Complex.Gamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2) =
      Complex.exp (TauCeti.logGamma ((σ : ℂ) + (x : ℂ) * I) -
        TauCeti.logGamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2)) := fun x ↦ by
    have hs1 : (σ : ℂ) + (x : ℂ) * I ∈ slitPlane := by
      simpa using hslit 0 (by linarith) x
    have hs2 : (σ : ℂ) + (x : ℂ) * I + 3 / 2 ∈ slitPlane := by
      simpa [h32] using hslit (3 / 2) (by linarith) x
    rw [Complex.exp_sub, TauCeti.exp_logGamma hs1, TauCeti.exp_logGamma hs2]
  have hexp := ((hl₁.sub hl₂).cexp).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ heq_pt x)
  convert hexp using 1
  dsimp only [Pi.sub_apply]
  rw [← heq_pt t]
  ring

private lemma continuous_digamma_add_mul_I {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ ↦ Complex.digamma ((c : ℂ) + (t : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  set z : ℂ := (c : ℂ) + (t : ℂ) * I
  have hz : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z, hc]))
  have hder : ContinuousAt (deriv TauCeti.logGamma) z :=
    (TauCeti.analyticOnNhd_logGamma z hz).deriv.continuousAt
  have heq : Complex.digamma =ᶠ[𝓝 z] deriv TauCeti.logGamma := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact (TauCeti.deriv_logGamma hw).symm
  exact (hder.congr heq.symm).comp (g := Complex.digamma)
    (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
    (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt

private lemma norm_integral_Ioi_gamma_ratio_mul_exp_le {c₂ σ T α : ℝ} (hc₂ : 0 < c₂) (hσ : 0 < σ)
    (hT : 1 ≤ T)
    (hq : ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)‖ ≤ c₂ * |t| ^ (-(3 / 2 : ℝ))) :
    ‖∫ t in Set.Ioi T,
        (Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)) *
          Complex.exp (((α * t : ℝ) : ℂ) * I)‖ ≤
      (20 * c₂) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by
  let q : ℝ → ℂ := fun t ↦
    Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) / Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)
  have h32eq : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I + 3 / 2 =
      (((σ + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := fun t ↦ by
    rw [ofReal_add, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num]; ring
  have hq_cont : Continuous q := by
    have hden : Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) := by
      simp_rw [h32eq]
      exact continuous_gamma_add_mul_I (by linarith)
    exact (continuous_gamma_add_mul_I hσ).div hden
      fun t ↦ Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hq_on : ∀ t ∈ Set.Ioi T, ‖q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖ ≤
      c₂ * t ^ (-(3 / 2 : ℝ)) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans (by linarith) ht
    have h1 : 1 ≤ |t| := by rw [abs_of_pos ht_pos]; exact hT.trans ht.le
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hq t h1).trans (by rw [abs_of_pos ht_pos])
  have hq_int : IntegrableOn (fun t : ℝ ↦ q t * Complex.exp (((α * t : ℝ) : ℂ) * I))
      (Set.Ioi T) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
        (by linarith : 0 < T)).const_mul c₂).mono'
      ((hq_cont.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hq_on t ht
  rcases le_or_gt (T * |α|) 1 with hsmall | hlarge
  · have hnorm_le :
        ‖∫ t in Set.Ioi T, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖ ≤
          2 * c₂ * T ^ (-(1 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntegrableOn (fun t : ℝ ↦ c₂ * t ^ (-(3 / 2 : ℝ))) (Set.Ioi T) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
          (by linarith : 0 < T)).const_mul c₂
      refine (setIntegral_mono_on hq_int.norm hdom measurableSet_Ioi hq_on).trans_eq ?_
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
        (by linarith : 0 < T), show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      ring
    have hT_split : T ^ (-(1 / 2 : ℝ)) = T ^ (-(3 / 2 : ℝ)) * T := by
      rw [show -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one]
    have hfrac : T ≤ 2 * (T / (1 + T * |α|)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    calc ‖∫ t in Set.Ioi T, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖
        ≤ 2 * c₂ * T ^ (-(1 / 2 : ℝ)) := hnorm_le
      _ = 2 * c₂ * T ^ (-(3 / 2 : ℝ)) * T := by rw [hT_split]; ring
      _ ≤ 2 * c₂ * T ^ (-(3 / 2 : ℝ)) * (2 * (T / (1 + T * |α|))) := by gcongr
      _ = (4 * c₂) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by ring
      _ ≤ (20 * c₂) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by gcongr; linarith
  · have hα_pos : 0 < |α| := by
      by_contra h0
      have hα0 : |α| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [hα0, mul_zero] at hlarge
      linarith
    have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
    let q' : ℝ → ℂ := fun t ↦
      q t * (I * (Complex.digamma ((σ : ℂ) + (t : ℂ) * I) -
        Complex.digamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)))
    have hq'_cont : Continuous q' := by
      have hd2 : Continuous fun t : ℝ ↦ Complex.digamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) := by
        simp_rw [h32eq]
        exact continuous_digamma_add_mul_I (by linarith)
      exact hq_cont.mul (continuous_const.mul ((continuous_digamma_add_mul_I hσ).sub hd2))
    have hR_bound : ∀ R : ℝ, T ≤ R →
        ‖∫ t in T..R, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖ ≤
          (29 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| := by
      intro R hTR
      let v : ℝ → ℂ := fun t ↦ Complex.exp (((α * t : ℝ) : ℂ) * I) / (I * (α : ℂ))
      have hv_deriv : ∀ t : ℝ, HasDerivAt v (Complex.exp (((α * t : ℝ) : ℂ) * I)) t := fun t ↦ by
        have hinner : HasDerivAt (fun x : ℝ ↦ ((α * x : ℝ) : ℂ) * I) ((α : ℂ) * I) t := by
          simpa using (((hasDerivAt_id t).const_mul α).ofReal_comp.mul_const I)
        have hne : I * (α : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hα_ne)
        convert hinner.cexp.div_const (I * (α : ℂ)) using 1
        rw [mul_div_assoc, mul_comm (α : ℂ) I, div_self hne, mul_one]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := T) (b := R)
        (u := q) (u' := q') (v := v) (v' := fun t ↦ Complex.exp (((α * t : ℝ) : ℂ) * I))
        (fun x _ ↦ hasDerivAt_gamma_ratio hσ x) (fun x _ ↦ hv_deriv x)
        (hq'_cont.intervalIntegrable T R)
        ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (((α * t : ℝ) : ℂ) * I)).intervalIntegrable T R)
      have hv_norm : ∀ x : ℝ, ‖v x‖ = |α|⁻¹ := fun x ↦ by
        rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, one_div]
      have hqR : ‖q R‖ ≤ c₂ * T ^ (-(3 / 2 : ℝ)) := by
        have hR1 : 1 ≤ |R| := by rw [abs_of_pos (by linarith)]; linarith
        refine (hq R hR1).trans ?_
        rw [abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hTR (by norm_num)) hc₂.le
      have hqT : ‖q T‖ ≤ c₂ * T ^ (-(3 / 2 : ℝ)) := by
        have hT1 : 1 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
        have hbd := hq T hT1
        rwa [abs_of_pos (by linarith)] at hbd
      have hint_bound : ‖∫ x in T..R, q' x * v x‖ ≤
          (23 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| := by
        have hnorm_on : ∀ x ∈ Set.Ioc T R,
            ‖q' x * v x‖ ≤ (23 / 2 * c₂ / |α|) * x ^ (-(5 / 2 : ℝ)) := fun x hx ↦ by
          have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.1.le
          have hqx := hq x (by rw [abs_of_pos hx_pos]; linarith [hx.1])
          rw [abs_of_pos hx_pos] at hqx
          have hdx := norm_digamma_sub_digamma_add_three_halves_le hσ hx_pos.ne'
          rw [abs_of_pos hx_pos] at hdx
          rw [norm_mul, hv_norm, show q' x = q x * (I * (Complex.digamma ((σ : ℂ) + (x : ℂ) * I) -
              Complex.digamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2))) by rfl,
            norm_mul, norm_mul, norm_I, one_mul]
          calc ‖q x‖ * ‖Complex.digamma ((σ : ℂ) + (x : ℂ) * I) -
                  Complex.digamma ((σ : ℂ) + (x : ℂ) * I + 3 / 2)‖ * |α|⁻¹
              ≤ (c₂ * x ^ (-(3 / 2 : ℝ))) * ((23 / 2 : ℝ) / x) * |α|⁻¹ := by gcongr
            _ = (23 / 2 * c₂ / |α|) * (x ^ (-(3 / 2 : ℝ)) * x ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; ring
            _ = (23 / 2 * c₂ / |α|) * x ^ (-(5 / 2 : ℝ)) := by
                rw [← Real.rpow_add hx_pos, show -(3 / 2 : ℝ) + (-1 : ℝ) = -(5 / 2 : ℝ) by norm_num]
        have hdom_int : IntervalIntegrable (fun x : ℝ ↦ (23 / 2 * c₂ / |α|) * x ^ (-(5 / 2 : ℝ)))
            volume T R := ContinuousOn.intervalIntegrable fun x hx ↦ by
          rw [Set.uIcc_of_le hTR] at hx
          exact (ContinuousAt.const_mul (Real.continuousAt_rpow_const x _
            (Or.inl (by linarith [hx.1]))) _).continuousWithinAt
        have h0_mem : (0 : ℝ) ∉ Set.uIcc T R := by
          rw [Set.uIcc_of_le hTR]; exact fun h ↦ by linarith [h.1]
        have hrpow_eval : ∫ x in T..R, x ^ (-(5 / 2 : ℝ)) =
            2 / 3 * (T ^ (-(3 / 2 : ℝ)) - R ^ (-(3 / 2 : ℝ))) := by
          have hr := integral_rpow (a := T) (b := R) (r := -(5 / 2 : ℝ))
            (Or.inr ⟨by norm_num, h0_mem⟩)
          rw [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] at hr
          rw [hr]; ring
        have hrpow_le : ∫ x in T..R, x ^ (-(5 / 2 : ℝ)) ≤ 2 / 3 * T ^ (-(3 / 2 : ℝ)) := by
          rw [hrpow_eval]
          linarith [Real.rpow_nonneg (by linarith : 0 ≤ R) (-(3 / 2 : ℝ))]
        refine (intervalIntegral.norm_integral_le_of_norm_le hTR
          (Eventually.of_forall hnorm_on) hdom_int).trans ?_
        rw [intervalIntegral.integral_const_mul]
        calc (23 / 2 * c₂ / |α|) * ∫ x in T..R, x ^ (-(5 / 2 : ℝ))
            ≤ (23 / 2 * c₂ / |α|) * (2 / 3 * T ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (23 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| := by ring
      rw [hibp]
      calc ‖q R * v R - q T * v T - ∫ x in T..R, q' x * v x‖
          ≤ ‖q R * v R - q T * v T‖ + ‖∫ x in T..R, q' x * v x‖ := norm_sub_le _ _
        _ ≤ (‖q R * v R‖ + ‖q T * v T‖) + ‖∫ x in T..R, q' x * v x‖ := by
            gcongr
            exact norm_sub_le _ _
        _ = ‖q R‖ * |α|⁻¹ + ‖q T‖ * |α|⁻¹ + ‖∫ x in T..R, q' x * v x‖ := by
            rw [norm_mul, norm_mul, hv_norm, hv_norm]
        _ ≤ (c₂ * T ^ (-(3 / 2 : ℝ))) * |α|⁻¹ + (c₂ * T ^ (-(3 / 2 : ℝ))) * |α|⁻¹ +
              (23 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| := by gcongr
        _ = (29 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| := by ring
    have htend : Tendsto (fun R : ℝ ↦ ‖∫ t in T..R, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖)
        atTop (𝓝 ‖∫ t in Set.Ioi T, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖) :=
      (intervalIntegral_tendsto_integral_Ioi T hq_int tendsto_id).norm
    have hIoi_le : ‖∫ t in Set.Ioi T, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖ ≤
        (29 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) / |α| :=
      le_of_tendsto htend (eventually_ge_atTop T |>.mono hR_bound)
    have hfrac : |α|⁻¹ ≤ 2 * (T / (1 + T * |α|)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), inv_mul_le_iff₀ hα_pos]
      nlinarith
    calc ‖∫ t in Set.Ioi T, q t * Complex.exp (((α * t : ℝ) : ℂ) * I)‖
        ≤ (29 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) * |α|⁻¹ := by rwa [← div_eq_mul_inv]
      _ ≤ (29 / 3 * c₂) * T ^ (-(3 / 2 : ℝ)) * (2 * (T / (1 + T * |α|))) := by gcongr
      _ = ((58 / 3 : ℝ) * c₂) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by ring
      _ ≤ (20 * c₂) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by gcongr; linarith

/-- Uniform truncated Mellin tail bound (`` line 363) for $w = 1/2$ along any
vertical segment $\mathrm{Re}(s) = \sigma \in [a, b]$ ($a > 0$), for all $m \ge 1$,
$Y > 0$, and $T \ge 1$:
$$\left\|\int_{|t| > T} \frac{\Gamma(\sigma+it)\Gamma(3/2)}{\Gamma(\sigma+3/2+it)}
  \left(\frac{Y}{m}\right)^{\sigma+it}\,dt\right\| \le
  C \left(\frac{Y}{m}\right)^\sigma T^{-3/2} \frac{T}{1 + T|\log(Y/m)|}.$$ -/
theorem circleWeightKernel_mellin_tail_bound {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, a ≤ σ → σ ≤ b → ∀ {m : ℕ}, 1 ≤ m → ∀ {Y T : ℝ},
      0 < Y → 1 ≤ T →
      ‖∫ t in Set.Ioi T,
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) *
          (T / (1 + T * |Real.log (Y / (m : ℝ))|)) ∧
      ‖∫ t in Set.Iio (-T),
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) *
          (T / (1 + T * |Real.log (Y / (m : ℝ))|)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds a (b + 3 / 2)
  let C : ℝ := 20 * (c₂ / c₁) * (‖Complex.Gamma (3 / 2 : ℂ)‖ + 1)
  refine ⟨C, by positivity, fun {σ} hσa hσb {m} hm {Y T} hY hT ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ_pos : 0 < σ := lt_of_lt_of_le ha hσa
  have hq : ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)‖ ≤ (c₂ / c₁) * |t| ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have h1 := (hstrip σ ⟨hσa, by linarith⟩ t ht).2
    have h2 := (hstrip (σ + 3 / 2) ⟨by linarith, by linarith⟩ t ht).1
    have ht_pos : 0 < |t| := by linarith
    have hsplit : ((σ : ℂ) + (t : ℂ) * I + 3 / 2) =
        (((σ + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
      rw [ofReal_add, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num]; ring
    rw [hsplit, norm_div]
    calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ /
          ‖Complex.Gamma (((σ + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ (c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
            (c₁ * |t| ^ (σ + 3 / 2 - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = (c₂ / c₁) * (|t| ^ (σ - 1 / 2) / |t| ^ (σ + 3 / 2 - 1 / 2)) := by
          have hexp : Real.exp (-Real.pi * |t| / 2) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
      _ = (c₂ / c₁) * |t| ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_sub ht_pos]; congr 2; ring
  let α : ℝ := Real.log (Y / (m : ℝ))
  let κ : ℂ := ((Y / (m : ℝ) : ℝ) : ℂ) ^ (σ : ℂ) * Complex.Gamma (3 / 2 : ℂ)
  have hκ_norm : ‖κ‖ = (Y / (m : ℝ)) ^ σ * ‖Complex.Gamma (3 / 2 : ℂ)‖ := by
    dsimp only [κ]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hY hm_pos), ofReal_re]
  have hrew : ∀ t : ℝ,
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
          ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) =
        κ * ((Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)) *
          Complex.exp (((α * t : ℝ) : ℂ) * I)) := fun t ↦ by
    have hym_pos : 0 < Y / (m : ℝ) := div_pos hY hm_pos
    have hym_ne : ((Y / (m : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hym_pos.ne'
    have hym_eq : (Y : ℂ) / (m : ℂ) = ((Y / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hpow : ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) =
        ((Y / (m : ℝ) : ℝ) : ℂ) ^ (σ : ℂ) * Complex.exp (((α * t : ℝ) : ℂ) * I) := by
      rw [hym_eq, Complex.cpow_add _ _ hym_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hym_ne, ← Complex.ofReal_log hym_pos.le]
      congr 1
      simp only [α, ofReal_mul]
      ring
    rw [hpow]
    dsimp only [κ]
    ring
  have hmain := norm_integral_Ioi_gamma_ratio_mul_exp_le (α := α) (div_pos hc₂ hc₁) hσ_pos hT hq
  have hbound : ‖∫ t in Set.Ioi T,
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
        ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by
    simp_rw [hrew]
    rw [integral_const_mul, norm_mul, hκ_norm]
    calc (Y / (m : ℝ)) ^ σ * ‖Complex.Gamma (3 / 2 : ℂ)‖ *
          ‖∫ t in Set.Ioi T,
            (Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) /
              Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2)) *
            Complex.exp (((α * t : ℝ) : ℂ) * I)‖
        ≤ (Y / (m : ℝ)) ^ σ * (‖Complex.Gamma (3 / 2 : ℂ)‖ + 1) *
            ((20 * (c₂ / c₁)) * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|))) := by
          gcongr
          linarith
      _ = C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) * (T / (1 + T * |α|)) := by
          dsimp only [C]; ring
  have hconj_eq :
      ‖∫ t in Set.Iio (-T),
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ =
      ‖∫ t in Set.Ioi T,
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ := by
    let G : ℝ → ℂ := fun t ↦
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
        ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)
    have hconj_pt : ∀ t : ℝ, G (-t) = (starRingEnd ℂ) (G t) := fun t ↦ by
      dsimp only [G]
      have hz : (σ : ℂ) + ((-t : ℝ) : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
        apply Complex.ext <;> simp
      have hz3 : (σ : ℂ) + ((-t : ℝ) : ℂ) * I + 3 / 2 =
          (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I + 3 / 2) := by
        rw [hz]
        nth_rw 1 [show (3 / 2 : ℂ) = (starRingEnd ℂ) (3 / 2 : ℂ) by simp [map_div₀, map_ofNat]]
        rw [← map_add]
      have hG32 : Complex.Gamma (3 / 2 : ℂ) = (starRingEnd ℂ) (Complex.Gamma (3 / 2 : ℂ)) := by
        rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
          Complex.conj_ofReal]
      have hym_pos : 0 < Y / (m : ℝ) := div_pos hY hm_pos
      have hcp : ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) =
          (starRingEnd ℂ) (((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
        rw [hz, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.cpow_conj _ _ (by
            rw [Complex.arg_ofReal_of_nonneg hym_pos.le]; exact Real.pi_ne_zero.symm),
          Complex.conj_ofReal]
      rw [hcp, hz3, hz, Complex.Gamma_conj, Complex.Gamma_conj]; nth_rw 1 [hG32]
      simp [map_mul, map_div₀]
    have hset : ∫ t in Set.Iio (-T), G t = ∫ t in Set.Ioi T, G (-t) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self]
      congr 1; ext t; by_cases ht : T < t
      · simp [ht, show -t < -T by linarith]
      · simp [ht, show ¬ (-t < -T) by linarith]
    change ‖∫ t in Set.Iio (-T), G t‖ = ‖∫ t in Set.Ioi T, G t‖
    rw [hset]; simp_rw [hconj_pt]; rw [integral_conj, Complex.norm_conj]
  exact ⟨hbound, hconj_eq.symm ▸ hbound⟩

/-- Corollary of `circleWeightKernel_mellin_tail_bound` in the $\min\{T, |\log(Y/m)|^{-1}\}$ form
when $Y \ne m$. -/
theorem circleWeightKernel_mellin_tail_bound_min {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, a ≤ σ → σ ≤ b → ∀ {m : ℕ}, 1 ≤ m → ∀ {Y T : ℝ},
      0 < Y → 1 ≤ T → Y ≠ (m : ℝ) →
      ‖∫ t in Set.Ioi T,
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) * min T |Real.log (Y / (m : ℝ))|⁻¹ ∧
      ‖∫ t in Set.Iio (-T),
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) *
            ((Y : ℂ) / (m : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) * min T |Real.log (Y / (m : ℝ))|⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := circleWeightKernel_mellin_tail_bound (b := b) ha
  refine ⟨C, hC, fun {σ} hσa hσb {m} hm {Y T} hY hT hne ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα_ne : Real.log (Y / (m : ℝ)) ≠ 0 := Real.log_ne_zero.mpr
    ⟨(div_pos hY hm_pos).ne', (div_eq_one_iff_eq hm_pos.ne').not.mpr hne,
      ne_of_gt (lt_trans (by norm_num) (div_pos hY hm_pos))⟩
  have hα_pos : 0 < |Real.log (Y / (m : ℝ))| := abs_pos.mpr hα_ne
  have hmin : T / (1 + T * |Real.log (Y / (m : ℝ))|) ≤ min T |Real.log (Y / (m : ℝ))|⁻¹ :=
    le_min (div_le_self (by linarith) (by linarith [mul_nonneg (by linarith : 0 ≤ T) hα_pos.le]))
      ((div_le_iff₀ (by positivity)).mpr <| by
        nlinarith [mul_inv_cancel_right₀ hα_pos.ne' T, inv_nonneg.mpr hα_pos.le])
  have ⟨h1, h2⟩ := hbd hσa hσb hm hY hT
  have hfac_nn : 0 ≤ C * (Y / (m : ℝ)) ^ σ * T ^ (-(3 / 2 : ℝ)) := by positivity
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hmin hfac_nn),
    h2.trans (mul_le_mul_of_nonneg_left hmin hfac_nn)⟩

end Papers.arxiv_2110_10796
