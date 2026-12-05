module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.BinomialCoeffs
public import Papers.arxiv_2102_08676.HyperbolicSeries
public import Papers.arxiv_2102_08676.LambertSeries
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Papers.arxiv_2102_08676.GammaBernoulli
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernoulli Polynomial, Polygamma, Stirling, and Harmonic Identities

This module formalizes, under standard Lean axioms, the derivative and Gamma-ratio
characterizations of the linearity coefficients $c_i^{(m)}$ and $d_i^{(m)}$, their higher-order
Bernoulli polynomial formulas and the Lambert-series expansion of $S_{2m+2}(\phi)$, the Faà di
Bruno polygamma and signed-Stirling ordinary-Bernoulli expansions, the vanishing
Stirling--Bernoulli sums, the reductions of $B_{2n}^{(2m+2)}(m+1)$ and $B_{2n}^{(2m+1)}(m)$ to
ordinary Bernoulli polynomials, and the generalized-harmonic closed forms from M. Buzzegoli,
*Functional relations for hyperbolic cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`).

## Main declarations

* `Papers.«arxiv-2102.08676».binomLinCoeffC_eq_iterated_derivative_eval_zero`,
  `binomLinCoeffD_eq_iterated_derivative_eval_zero`, `tendsto_iteratedDeriv_gamma_ratio_odd`,
  `tendsto_iteratedDeriv_gamma_ratio_even`: derivative and punctured Gamma-ratio limit formulas.
* `Papers.«arxiv-2102.08676».binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli`,
  `binomLinCoeffD_two_mul_eq_higherOrderBernoulli`,
  `hyperbolicSeries_eq_sum_higherOrderBernoulli_lambertSeries`: generalized Bernoulli formulas for
  $c_{2k+1}^{(m)}$, $d_{2k}^{(m)}$, and $S_{2m+2}(\phi)$.
* `Papers.«arxiv-2102.08676».iteratedDeriv_gamma_eq_sum_incompleteBellPoly`,
  `iteratedDeriv_inv_gamma_eq_sum_incompleteBellPoly`, `tendsto_bell_polygamma_binomLinCoeffC`,
  `tendsto_bell_polygamma_binomLinCoeffD`: Faà di Bruno polygamma and Bell--polygamma limits.
* `Papers.«arxiv-2102.08676».descPochhammer_eq_sum_signedStirlingFirst_bernoulli`,
  `binomLinCoeffC_eq_sum_stirling_bernoulli`, `binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli`,
  `binomLinCoeffD_eq_sum_stirling_bernoulli_symm`: falling-Pochhammer and Stirling--Bernoulli sums.
* `Papers.«arxiv-2102.08676».sum_stirling_bernoulli_even_eq_zero`,
  `sum_stirling_bernoulli_odd_symm_eq_zero`, `higherOrderBernoulli_even_order_eq_sum_stirling`,
  `higherOrderBernoulli_odd_order_eq_sum_stirling`: vanishing sums and Bernoulli reductions.
* `Papers.«arxiv-2102.08676».binomLinCoeffC_one` .. `binomLinCoeffC_seven`,
  `binomLinCoeffD_two` .. `binomLinCoeffD_six`, `higherOrderBernoulli_even_order_top_eval` ..
  `higherOrderBernoulli_odd_order_sub_six_eval`: generalized harmonic closed forms.

## Source correspondence

* `prop:LambertRel_Intro` / `eq:LambertRel_0`:
  `hyperbolicSeries_eq_sum_higherOrderBernoulli_lambertSeries`.
* `eq:CoeffCDDervGamma`: `binomLinCoeffC_eq_iterated_derivative_eval_zero`,
  `binomLinCoeffD_eq_iterated_derivative_eval_zero`, `tendsto_iteratedDeriv_gamma_ratio_odd`,
  `tendsto_iteratedDeriv_gamma_ratio_even`.
* `prop:relCBernGen` / `eq:relBernGen`: `binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli`,
  `binomLinCoeffD_two_mul_eq_higherOrderBernoulli`.
* `lemma:relCBernGen` / `eq:CoeffCBell`, `eq:CoeffCBern`, `eq:FaaGamma`, `eq:FaaInvGamma`:
  `iteratedDeriv_gamma_eq_sum_incompleteBellPoly`,
  `iteratedDeriv_inv_gamma_eq_sum_incompleteBellPoly`, `tendsto_bell_polygamma_binomLinCoeffC`,
  `tendsto_bell_polygamma_binomLinCoeffD`, `descPochhammer_eq_sum_signedStirlingFirst_bernoulli`,
  `binomLinCoeffC_eq_sum_stirling_bernoulli`, `binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli`,
  `binomLinCoeffD_eq_sum_stirling_bernoulli_symm`.
* `cor:VanishingBernSum` / `eq:VanishingBernSum`: `sum_stirling_bernoulli_even_eq_zero`,
  `sum_stirling_bernoulli_odd_symm_eq_zero`.
* `Prop:GenOrdBernIdent` / `eq:GenOrdBernIdent`: `higherOrderBernoulli_even_order_eq_sum_stirling`,
  `higherOrderBernoulli_odd_order_eq_sum_stirling`,
  `higherOrderBernoulli_odd_order_diag_eq_sum_stirling`.
* `Prop:BernHarmonicIdent` / `eq:BernEvenHarmonic`, `eq:BernOddHarmonic`, `coeffcH`:
  `binomLinCoeffC_one` .. `higherOrderBernoulli_odd_order_sub_six_eval`.

## Formalization notes

* `lemma:relCBernGen` (`eq:CoeffCBell`, `arXiv:2102.08676v1`): starting the inner Bell sums at
  $s = 1, j = 1$ omits $s = 0$ and $j = 0$ ($Y_{0,0} = 1$), the second LHS writes $d_{2k+1}^{(m)}$
  for $d_i^{(m)}$, and the poles at $-m, 1 - m$ require the $z \to 0$ punctured limit
  (`bell_polygamma_inner_pos_sum_eq_zero_counterexample`).
* `lemma:relCBernGen` (`eq:CoeffCBern`): $4m\,B_{j+1-i}(m)$ holds for even $i = 2k \ge 2$
  (`binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli`), while general $i \ge 1$ requires
  $2m\,(B_{j+1-i}(m) + B_{j+1-i}(m-1))$ (`binomLinCoeffD_eq_sum_stirling_bernoulli_symm`,
  `binomLinCoeffD_printed_odd_counterexample`).
* `cor:VanishingBernSum` (`eq:VanishingBernSum`) and `Prop:GenOrdBernIdent` (`eq:GenOrdBernIdent`):
  the $0$-th derivative boundary cases ($i = 0$ and $n = m \ge 1$) retain $-B_{j+1}$
  (`sum_stirling_bernoulli_even_zero_counterexample`,
  `higherOrderBernoulli_odd_order_eq_sum_stirling_diag_counterexample`).
* `Prop:BernHarmonicIdent` (`eq:BernOddHarmonic`): $B_{2m-6}^{(2m+1)}(m)$ ($m \ge 3$) requires
  $H_{m-1}^{(2)}, H_{m-1}^{(4)}$ (`higherOrderBernoulli_odd_order_sub_six_eval`,
  `higherOrderBernoulli_odd_six_printed_counterexample`), and $d_6^{(m)}$ has no prefactor $2$
  (`binomLinCoeffD_six`, `binomLinCoeffD_six_printed_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open Filter Topology
open scoped BigOperators Nat Polynomial

/-! ### 1. Iterated derivatives and punctured Gamma-ratio limits -/

private lemma iterate_derivative_eval_zero (p : ℚ[X]) (i : ℕ) :
    (Polynomial.derivative^[i] p).eval 0 = (i.factorial : ℚ) * p.coeff i := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- Iterated polynomial derivative formula for $c_i^{(m)}$ at $0$:
$c_i^{(m)} = \frac{(2m+1)!}{i!} \left(\frac{\mathrm{d}^i}{\mathrm{d}X^i}
P_{\mathrm{odd}}^{(m)}\right)(0)$. -/
theorem binomLinCoeffC_eq_iterated_derivative_eval_zero (m i : ℕ) :
    binomLinCoeffC m i =
      ((2 * m + 1).factorial : ℚ) / (i.factorial : ℚ) *
        (Polynomial.derivative^[i] (oddBinomPoly m)).eval 0 := by
  have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [binomLinCoeffC_def, iterate_derivative_eval_zero]; field_simp

/-- Iterated polynomial derivative formula for $d_i^{(m)}$ at $0$:
$d_i^{(m)} = \frac{(2m)!}{i!} \left(\frac{\mathrm{d}^i}{\mathrm{d}X^i}
P_{\mathrm{even}}^{(m)}\right)(0)$. -/
theorem binomLinCoeffD_eq_iterated_derivative_eval_zero (m i : ℕ) :
    binomLinCoeffD m i =
      ((2 * m).factorial : ℚ) / (i.factorial : ℚ) *
        (Polynomial.derivative^[i] (evenBinomPoly m)).eval 0 := by
  have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [binomLinCoeffD_def, iterate_derivative_eval_zero]; field_simp

private lemma factorial_mul_aeval_oddBinomPoly (m : ℕ) (w : ℂ) :
    ((2 * m + 1).factorial : ℂ) * Polynomial.aeval w (oddBinomPoly m) =
      ∏ j ∈ Finset.range (2 * m + 1), (w - (m : ℂ) + (j : ℂ)) := by
  have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [oddBinomPoly_def, map_smul, Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    ← mul_assoc, mul_inv_cancel₀ hfac, one_mul, map_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
    show 2 * m + 1 - 1 - j = 2 * m - j by omega]
  rw [Nat.cast_sub hj_le]; push_cast; ring

private lemma factorial_mul_aeval_evenBinomPoly (m : ℕ) (w : ℂ) :
    ((2 * m).factorial : ℂ) * Polynomial.aeval w (evenBinomPoly m) =
      (∏ j ∈ Finset.range (2 * m), (w - (m : ℂ) + (j : ℂ))) +
        (∏ j ∈ Finset.range (2 * m), (w - (m : ℂ) + 1 + (j : ℂ))) := by
  have hfac : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [evenBinomPoly_def, map_smul, Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    ← mul_assoc, mul_inv_cancel₀ hfac, one_mul, map_add, map_prod, map_prod]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · nth_rw 1 [← Finset.prod_range_reflect]
    nth_rw 2 [← Finset.prod_range_reflect]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 * m := Finset.mem_range.mp hj
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
      rw [show ((2 * m - 1 - j : ℕ) : ℤ) = 2 * (m : ℤ) - 1 - (j : ℤ) by omega]; push_cast; ring
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 * m := Finset.mem_range.mp hj
      have hj_le : j ≤ 2 * m - 1 := by omega
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
      rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring

private lemma not_intCast_of_mem_punctured_unitBall {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0}) (k : ℤ) : w ≠ (k : ℂ) := by
  rintro rfl
  rcases hw with ⟨hball, hne⟩
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_intCast] at hball
  have hk0 : k ≠ 0 := fun h ↦ hne (by simp [h])
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  linarith

private lemma tendsto_div_factorial_iteratedDeriv_of_eqOn_punctured_ball (f : ℂ → ℂ) (P : ℚ[X])
    (N i : ℕ)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0}, f w = (N.factorial : ℂ) * Polynomial.aeval w P) :
    Tendsto (fun z : ℂ ↦ (1 / (i.factorial : ℂ)) * iteratedDeriv i f z) (𝓝[≠] 0)
      (𝓝 (((N.factorial : ℚ) * P.coeff i : ℚ) : ℂ)) := by
  let S : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hS_open : IsOpen S := Metric.isOpen_ball.sdiff isClosed_singleton
  have hS_mem : S ∈ 𝓝[≠] (0 : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) self_mem_nhdsWithin
  let Q : ℂ[X] := (N.factorial : ℂ[X]) * P.map (algebraMap ℚ ℂ)
  have hQ_eval (w : ℂ) : Q.eval w = (N.factorial : ℂ) * Polynomial.aeval w P := by
    simp [Q, Polynomial.aeval_def, Polynomial.eval_map]
  have hiter_eq : Set.EqOn (iteratedDeriv i f)
      (fun z ↦ (Polynomial.derivative^[i] Q).eval z) S := fun z hz ↦ by
    have h1 := Set.EqOn.iteratedDeriv_of_isOpen
      (fun w hw ↦ (heq w hw).trans (hQ_eval w).symm) hS_open i hz
    rwa [Polynomial.iteratedDeriv] at h1
  have hcont : Continuous fun z : ℂ ↦
      (1 / (i.factorial : ℂ)) * (Polynomial.derivative^[i] Q).eval z :=
    continuous_const.mul (Polynomial.derivative^[i] Q).continuous
  have hval0 : (1 / (i.factorial : ℂ)) * (Polynomial.derivative^[i] Q).eval 0 =
      (((N.factorial : ℚ) * P.coeff i : ℚ) : ℂ) := by
    have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
    have hQc : Q.coeff i = (N.factorial : ℂ) * (P.coeff i : ℂ) := by
      simp [Q, Polynomial.coeff_natCast_mul, Polynomial.coeff_map, eq_ratCast]
    rw [hQc]; push_cast; field_simp
  rw [← hval0]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hS_mem] with z hz using by rw [hiter_eq hz]

/-- Punctured-neighborhood limit at $0$ expressing $c_i^{(m)}$ as
$\lim_{z \to 0,\, z \neq 0} \frac{1}{i!} \frac{\mathrm{d}^i}{\mathrm{d}z^i}
\frac{\Gamma(z + m + 1)}{\Gamma(z - m)}$. -/
theorem tendsto_iteratedDeriv_gamma_ratio_odd (m i : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        (1 / (i.factorial : ℂ)) *
          iteratedDeriv i
            (fun w : ℂ ↦ Complex.Gamma (w + (m : ℂ) + 1) / Complex.Gamma (w - (m : ℂ))) z)
      (𝓝[≠] 0) (𝓝 (binomLinCoeffC m i : ℂ)) := by
  rw [binomLinCoeffC_def]
  refine tendsto_div_factorial_iteratedDeriv_of_eqOn_punctured_ball _ (oddBinomPoly m)
    (2 * m + 1) i fun w hw ↦ ?_
  have hw_int := not_intCast_of_mem_punctured_unitBall hw
  rw [gamma_add_succ_div_gamma_sub_eq_sum m fun n h ↦
      hw_int ((m : ℤ) - (n : ℤ)) (by push_cast; linear_combination h),
    ← prod_sub_eq_sum_odd_higherOrderBernoulli, factorial_mul_aeval_oddBinomPoly]

/-- Punctured-neighborhood limit at $0$ expressing $d_i^{(m)}$ as
$\lim_{z \to 0,\, z \neq 0} \frac{1}{i!} \frac{\mathrm{d}^i}{\mathrm{d}z^i}
\left[\frac{\Gamma(z + m)}{\Gamma(z - m)} + \frac{\Gamma(z + m + 1)}{\Gamma(z - m + 1)}\right]$. -/
theorem tendsto_iteratedDeriv_gamma_ratio_even (m i : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        (1 / (i.factorial : ℂ)) *
          iteratedDeriv i
            (fun w : ℂ ↦
              Complex.Gamma (w + (m : ℂ)) / Complex.Gamma (w - (m : ℂ)) +
                Complex.Gamma (w + (m : ℂ) + 1) / Complex.Gamma (w - (m : ℂ) + 1)) z)
      (𝓝[≠] 0) (𝓝 (binomLinCoeffD m i : ℂ)) := by
  rw [binomLinCoeffD_def]
  refine tendsto_div_factorial_iteratedDeriv_of_eqOn_punctured_ball _ (evenBinomPoly m)
    (2 * m) i fun w hw ↦ ?_
  have hw_int := not_intCast_of_mem_punctured_unitBall hw
  rw [gamma_ratio_even_combination_eq_sum m fun n h ↦
      hw_int ((m : ℤ) - (n : ℤ)) (by push_cast; linear_combination h),
    ← prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli,
    factorial_mul_aeval_evenBinomPoly]

/-! ### 2. Higher-order Bernoulli formulas for $c_{2k+1}^{(m)}$, $d_{2k}^{(m)}$, and $S_{2m+2}$ -/

private lemma aeval_ratCast_complex (p : ℚ[X]) (q : ℚ) :
    Polynomial.aeval (q : ℂ) p = ((p.eval q : ℚ) : ℂ) := by
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := (eq_ratCast (algebraMap ℚ ℂ) q).symm
  rw [hq, Polynomial.aeval_algebraMap_apply, eq_ratCast]
  exact congrArg Rat.cast (by rw [Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id])

private lemma eq_of_sum_pow_eval_eq {m k : ℕ} (hk : k ≤ m) (d : ℕ → ℕ) (hd : Function.Injective d)
    (a b : ℕ → ℚ)
    (h : ∀ q : ℚ,
      ∑ i ∈ Finset.range (m + 1), a i * q ^ d i = ∑ i ∈ Finset.range (m + 1), b i * q ^ d i) :
    a k = b k := by
  let P : ℚ[X] := ∑ i ∈ Finset.range (m + 1), Polynomial.C (a i) * Polynomial.X ^ d i
  let Q : ℚ[X] := ∑ i ∈ Finset.range (m + 1), Polynomial.C (b i) * Polynomial.X ^ d i
  have hPQ : P = Q := Polynomial.funext fun q ↦ by
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using h q
  have hc := congrArg (fun R : ℚ[X] ↦ R.coeff (d k)) hPQ
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hc
  have hsingle (f : ℕ → ℚ) :
      (∑ i ∈ Finset.range (m + 1), if d k = d i then f i else 0) = f k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; exact ite_eq_right_iff.mpr fun heq ↦ absurd (hd heq).symm hik
    · intro hk_not; exact absurd (Finset.mem_range.mpr (by omega)) hk_not
  rwa [hsingle a, hsingle b] at hc

/-- Expression of the odd linearity coefficient $c_{2k+1}^{(m)}$ ($k \le m$) in terms of the
generalized Bernoulli polynomial $B_{2m-2k}^{(2m+2)}(m+1)$. -/
theorem binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli {m k : ℕ} (hk : k ≤ m) :
    binomLinCoeffC m (2 * k + 1) =
      ((2 * m + 1).factorial : ℚ) /
          (((2 * k + 1).factorial : ℚ) * ((2 * m - 2 * k).factorial : ℚ)) *
        (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * k)).eval ((m + 1 : ℕ) : ℚ) := by
  refine eq_of_sum_pow_eval_eq hk (fun i ↦ 2 * i + 1) (fun i j h ↦ by dsimp at h; omega)
    (fun i ↦ binomLinCoeffC m (2 * i + 1))
    (fun i ↦ ((2 * m + 1).factorial : ℚ) /
        (((2 * i + 1).factorial : ℚ) * ((2 * m - 2 * i).factorial : ℚ)) *
      (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval ((m + 1 : ℕ) : ℚ))
    fun q ↦ ?_
  apply Rat.cast_injective (α := ℂ)
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : ∑ i ∈ Finset.range (m + 1), binomLinCoeffC m (2 * i + 1) * q ^ (2 * i + 1) =
      ((2 * m + 1).factorial : ℚ) * (oddBinomPoly m).eval q := by
    rw [oddBinomPoly_eval_eq_sum m q, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  rw [hL, Rat.cast_mul, Rat.cast_natCast, ← aeval_ratCast_complex,
    factorial_mul_aeval_oddBinomPoly, prod_sub_eq_sum_odd_higherOrderBernoulli, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl

/-- Expression of the even linearity coefficient $d_{2k}^{(m)}$ ($k \le m$) in terms of the
generalized Bernoulli polynomial $B_{2m-2k}^{(2m+1)}(m)$. -/
theorem binomLinCoeffD_two_mul_eq_higherOrderBernoulli {m k : ℕ} (hk : k ≤ m) :
    binomLinCoeffD m (2 * k) =
      2 * ((2 * m).factorial : ℚ) /
          (((2 * k).factorial : ℚ) * ((2 * m - 2 * k).factorial : ℚ)) *
        (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2 * k)).eval (m : ℚ) := by
  refine eq_of_sum_pow_eval_eq hk (fun i ↦ 2 * i) (fun i j h ↦ by dsimp at h; omega)
    (fun i ↦ binomLinCoeffD m (2 * i))
    (fun i ↦ 2 * ((2 * m).factorial : ℚ) /
        (((2 * i).factorial : ℚ) * ((2 * m - 2 * i).factorial : ℚ)) *
      (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2 * i)).eval (m : ℚ))
    fun q ↦ ?_
  apply Rat.cast_injective (α := ℂ)
  have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : ∑ i ∈ Finset.range (m + 1), binomLinCoeffD m (2 * i) * q ^ (2 * i) =
      ((2 * m).factorial : ℚ) * (evenBinomPoly m).eval q := by
    rw [evenBinomPoly_eval_eq_sum m q, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  rw [hL, Rat.cast_mul, Rat.cast_natCast, ← aeval_ratCast_complex,
    factorial_mul_aeval_evenBinomPoly,
    prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl

/-- Representation of $S_{2m+2}(\phi)$ for $\mathrm{Re}(\phi) \neq 0$ as a finite linear
combination of odd-argument Lambert series $\mathcal{L}_{e^{-\sigma\phi}}(2i+1)$ weighted by
generalized Bernoulli values $B_{2m-2i}^{(2m+2)}(m+1)$. -/
theorem hyperbolicSeries_eq_sum_higherOrderBernoulli_lambertSeries (m : ℕ) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ =
      (2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
        ∑ i ∈ Finset.range (m + 1),
          (((2 * m + 1).factorial : ℂ) /
              (((2 * i + 1).factorial : ℂ) * ((2 * m - 2 * i).factorial : ℂ)) *
            (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
              ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ)) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1) := by
  rw [hyperbolicSeries_eq_sum_lambertSeries m hϕ]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli him]
  push_cast; rfl

/-! ### 3. Faà di Bruno polygamma derivatives and Bell--polygamma limits -/

private lemma analyticOnNhd_gamma_nonpole :
    AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | ∀ r : ℕ, z + (r : ℂ) ≠ 0} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Complex.isOpen_forall_add_natCast_ne_zero
  exact (Complex.differentiableAt_Gamma z fun r hr ↦ hz r (by linear_combination hr))
    |>.differentiableWithinAt

private lemma deriv_gamma_eq_digamma_mul {z : ℂ} (hz : ∀ r : ℕ, z + (r : ℂ) ≠ 0) :
    deriv Complex.Gamma z = Complex.digamma z * Complex.Gamma z := by
  have hne : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero fun r hr ↦ hz r (by linear_combination hr)
  have hdig : Complex.digamma z = deriv Complex.Gamma z / Complex.Gamma z := by
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hdig, div_mul_cancel₀ _ hne]

private lemma deriv_inv_gamma_eq_neg_digamma_mul {z : ℂ} (hz : ∀ r : ℕ, z + (r : ℂ) ≠ 0) :
    deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z = (-Complex.digamma z) * (Complex.Gamma z)⁻¹ := by
  have hne : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero fun r hr ↦ hz r (by linear_combination hr)
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma z) z :=
    (Complex.differentiableAt_Gamma z fun r hr ↦ hz r (by linear_combination hr)).hasDerivAt
  have hinv : HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹)
      (-deriv Complex.Gamma z / Complex.Gamma z ^ 2) z := hd.inv hne
  rw [hinv.deriv, deriv_gamma_eq_digamma_mul hz]
  field_simp

private lemma iteratedDeriv_eq_mul_completeBellPoly (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (han_f : AnalyticOnNhd ℂ f U) (han_g : AnalyticOnNhd ℂ g U)
    (hderiv : ∀ z ∈ U, deriv f z = g z * f z) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv n f z =
      f z * Combinatorics.completeBellPoly n (fun r ↦ iteratedDeriv (r - 1) g z) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind N ih =>
    cases N with
    | zero => simp
    | succ m =>
      have hev : deriv f =ᶠ[𝓝 z] g * f := by
        filter_upwards [hU.mem_nhds hz] with w hw using hderiv w hw
      have hcd_g := (han_g z hz).contDiffAt.of_le (le_top : (m : WithTop ℕ∞) ≤ _)
      have hcd_f := (han_f z hz).contDiffAt.of_le (le_top : (m : WithTop ℕ∞) ≤ _)
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, iteratedDeriv_mul hcd_g hcd_f,
        Combinatorics.completeBellPoly_succ_eq_sum_choose, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih (m - j) (by omega) hz]; simp only [Nat.add_sub_cancel]; ring

private lemma analyticOnNhd_digamma_nonpole :
    AnalyticOnNhd ℂ Complex.digamma {z : ℂ | ∀ r : ℕ, z + (r : ℂ) ≠ 0} := fun z hz ↦ by
  have h0 := Complex.analyticAt_polygamma 0 hz
  rwa [funext Complex.polygamma_zero] at h0

/-- Faà di Bruno expansion of the $n$-th derivative of $\Gamma(z)$ off the nonpositive integers in
terms of incomplete Bell polynomials of polygamma values $\psi^{(r-1)}(z)$. -/
theorem iteratedDeriv_gamma_eq_sum_incompleteBellPoly (n : ℕ) {z : ℂ}
    (hz : ∀ r : ℕ, z + (r : ℂ) ≠ 0) :
    iteratedDeriv n Complex.Gamma z =
      Complex.Gamma z *
        ∑ s ∈ Finset.range (n + 1),
          Combinatorics.incompleteBellPoly n s (fun r ↦ Complex.polygamma (r - 1) z) := by
  rw [← Combinatorics.completeBellPoly_def,
    iteratedDeriv_eq_mul_completeBellPoly Complex.Gamma Complex.digamma _
      Complex.isOpen_forall_add_natCast_ne_zero analyticOnNhd_gamma_nonpole
      analyticOnNhd_digamma_nonpole (fun _ hw ↦ deriv_gamma_eq_digamma_mul hw) n hz]
  simp only [Complex.polygamma_def]

/-- Faà di Bruno expansion of the $n$-th derivative of $\Gamma(z)^{-1}$ off the nonpositive
integers in terms of alternating incomplete Bell polynomials of $\psi^{(r-1)}(z)$. -/
theorem iteratedDeriv_inv_gamma_eq_sum_incompleteBellPoly (n : ℕ) {z : ℂ}
    (hz : ∀ r : ℕ, z + (r : ℂ) ≠ 0) :
    iteratedDeriv n (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z =
      (Complex.Gamma z)⁻¹ *
        ∑ s ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ s *
            Combinatorics.incompleteBellPoly n s (fun r ↦ Complex.polygamma (r - 1) z) := by
  have han_inv : AnalyticOnNhd ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹)
      {w : ℂ | ∀ r : ℕ, w + (r : ℂ) ≠ 0} := fun w hw ↦
    (analyticOnNhd_gamma_nonpole w hw).inv
      (Complex.Gamma_ne_zero fun r hr ↦ hw r (by linear_combination hr))
  rw [iteratedDeriv_eq_mul_completeBellPoly (fun w ↦ (Complex.Gamma w)⁻¹)
      (fun w ↦ -Complex.digamma w) _ Complex.isOpen_forall_add_natCast_ne_zero han_inv
      (fun w hw ↦ (analyticOnNhd_digamma_nonpole w hw).neg)
      (fun _ hw ↦ deriv_inv_gamma_eq_neg_digamma_mul hw) n hz,
    Combinatorics.completeBellPoly_def]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa [iteratedDeriv_fun_neg, ← Complex.polygamma_def, neg_one_mul] using
    Combinatorics.incompleteBellPoly_smul n s (-1 : ℂ) (fun r ↦ Complex.polygamma (r - 1) z)

private lemma analyticAt_gamma_add (c : ℂ) {z : ℂ} (h : ∀ r : ℕ, z + c + (r : ℂ) ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + c)) z :=
  AnalyticAt.comp (g := Complex.Gamma) (f := fun w : ℂ ↦ w + c)
    (analyticOnNhd_gamma_nonpole (z + c) h) (analyticAt_id.add analyticAt_const)

private lemma analyticAt_gamma_sub (c : ℂ) {z : ℂ} (h : ∀ r : ℕ, z - c + (r : ℂ) ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w - c)) z :=
  AnalyticAt.comp (g := Complex.Gamma) (f := fun w : ℂ ↦ w - c)
    (analyticOnNhd_gamma_nonpole (z - c) h) (analyticAt_id.sub analyticAt_const)

private lemma iteratedDeriv_gamma_shift_div_eq_bell_sum (i : ℕ) (α β : ℂ) {z : ℂ}
    (hα : ∀ r : ℕ, z + α + (r : ℂ) ≠ 0) (hβ : ∀ r : ℕ, z - β + (r : ℂ) ≠ 0) :
    (1 / (i.factorial : ℂ)) *
        iteratedDeriv i (fun w : ℂ ↦ Complex.Gamma (w + α) / Complex.Gamma (w - β)) z =
      Complex.Gamma (z + α) / (Complex.Gamma (z - β) * (i.factorial : ℂ)) *
        ∑ l ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (i - l + 1), ∑ j ∈ Finset.range (l + 1),
          (-1 : ℂ) ^ j * (i.choose l : ℂ) *
            Combinatorics.incompleteBellPoly (i - l) s
              (fun r ↦ Complex.polygamma (r - 1) (z + α)) *
            Combinatorics.incompleteBellPoly l j
              (fun r ↦ Complex.polygamma (r - 1) (z - β)) := by
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + α)) z := analyticAt_gamma_add α hα
  have han2 : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w - β))⁻¹) z :=
    (analyticAt_gamma_sub β hβ).inv
      (Complex.Gamma_ne_zero fun r hr ↦ hβ r (by linear_combination hr))
  have hmul := iteratedDeriv_mul
    (han1.contDiffAt.of_le (le_top : (i : WithTop ℕ∞) ≤ _))
    (han2.contDiffAt.of_le (le_top : (i : WithTop ℕ∞) ≤ _))
  rw [show (fun w : ℂ ↦ Complex.Gamma (w + α) / Complex.Gamma (w - β)) =
      (fun w : ℂ ↦ Complex.Gamma (w + α)) * (fun w : ℂ ↦ (Complex.Gamma (w - β))⁻¹) by
    ext w; exact div_eq_mul_inv _ _, hmul, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero, div_eq_mul_inv, mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.choose_symm hli, Nat.sub_sub_self hli,
    congrFun (iteratedDeriv_comp_add_const (i - l) Complex.Gamma α) z,
    congrFun (iteratedDeriv_comp_sub_const l (fun u ↦ (Complex.Gamma u)⁻¹) β) z,
    iteratedDeriv_gamma_eq_sum_incompleteBellPoly (i - l) hα,
    iteratedDeriv_inv_gamma_eq_sum_incompleteBellPoly l hβ]
  have hpull :
      (1 : ℂ) * ((i.factorial : ℂ))⁻¹ *
          ((i.choose l : ℂ) *
            (Complex.Gamma (z + α) *
              ∑ s ∈ Finset.range (i - l + 1),
                Combinatorics.incompleteBellPoly (i - l) s
                  (fun r ↦ Complex.polygamma (r - 1) (z + α))) *
            ((Complex.Gamma (z - β))⁻¹ *
              ∑ j ∈ Finset.range (l + 1),
                (-1 : ℂ) ^ j *
                  Combinatorics.incompleteBellPoly l j
                    (fun r ↦ Complex.polygamma (r - 1) (z - β)))) =
        (∑ s ∈ Finset.range (i - l + 1),
            ((Complex.Gamma (z + α) * ((i.factorial : ℂ)⁻¹ * (Complex.Gamma (z - β))⁻¹) *
                (i.choose l : ℂ)) *
              Combinatorics.incompleteBellPoly (i - l) s
                (fun r ↦ Complex.polygamma (r - 1) (z + α)))) *
          ∑ j ∈ Finset.range (l + 1),
            (-1 : ℂ) ^ j *
              Combinatorics.incompleteBellPoly l j
                (fun r ↦ Complex.polygamma (r - 1) (z - β)) := by
    rw [← Finset.mul_sum]; ring
  rw [hpull, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Repaired Bell--polygamma punctured-neighborhood limit formula for $c_i^{(m)}$, including the
$s = 0$ and $j = 0$ incomplete Bell terms and taking $z \to 0$ along $\mathcal{N}_{\neq}(0)$ to
resolve the poles at $-m$. -/
theorem tendsto_bell_polygamma_binomLinCoeffC (m i : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        Complex.Gamma (z + (m : ℂ) + 1) / (Complex.Gamma (z - (m : ℂ)) * (i.factorial : ℂ)) *
          ∑ l ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (i - l + 1), ∑ j ∈ Finset.range (l + 1),
            (-1 : ℂ) ^ j * (i.choose l : ℂ) *
              Combinatorics.incompleteBellPoly (i - l) s
                (fun r ↦ Complex.polygamma (r - 1) (z + (m : ℂ) + 1)) *
              Combinatorics.incompleteBellPoly l j
                (fun r ↦ Complex.polygamma (r - 1) (z - (m : ℂ))))
      (𝓝[≠] 0) (𝓝 (binomLinCoeffC m i : ℂ)) := by
  refine (tendsto_iteratedDeriv_gamma_ratio_odd m i).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with z hz_ball hz_ne
  have hz_int := not_intCast_of_mem_punctured_unitBall ⟨hz_ball, hz_ne⟩
  simpa only [← add_assoc] using
    iteratedDeriv_gamma_shift_div_eq_bell_sum i ((m : ℂ) + 1) (m : ℂ) (z := z)
      (fun r hr ↦ hz_int (-((m : ℤ) + 1 + (r : ℤ))) (by push_cast; linear_combination hr))
      (fun r hr ↦ hz_int ((m : ℤ) - (r : ℤ)) (by push_cast; linear_combination hr))

/-- Repaired Bell--polygamma punctured-neighborhood limit formula for $d_i^{(m)}$, restoring the
LHS index $d_i^{(m)}$, including $s = 0$ and $j = 0$, and taking $z \to 0$ along
$\mathcal{N}_{\neq}(0)$ to resolve the poles at $-m$ and $1 - m$. -/
theorem tendsto_bell_polygamma_binomLinCoeffD (m i : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        ∑ l ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (i - l + 1), ∑ j ∈ Finset.range (l + 1),
          (-1 : ℂ) ^ j / (i.factorial : ℂ) * (i.choose l : ℂ) *
            (Complex.Gamma (z + (m : ℂ)) / Complex.Gamma (z - (m : ℂ)) *
                Combinatorics.incompleteBellPoly (i - l) s
                  (fun r ↦ Complex.polygamma (r - 1) (z + (m : ℂ))) *
                Combinatorics.incompleteBellPoly l j
                  (fun r ↦ Complex.polygamma (r - 1) (z - (m : ℂ))) +
              Complex.Gamma (z + (m : ℂ) + 1) / Complex.Gamma (z - (m : ℂ) + 1) *
                Combinatorics.incompleteBellPoly (i - l) s
                  (fun r ↦ Complex.polygamma (r - 1) (z + (m : ℂ) + 1)) *
                Combinatorics.incompleteBellPoly l j
                  (fun r ↦ Complex.polygamma (r - 1) (z - (m : ℂ) + 1))))
      (𝓝[≠] 0) (𝓝 (binomLinCoeffD m i : ℂ)) := by
  refine (tendsto_iteratedDeriv_gamma_ratio_even m i).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with z hz_ball hz_ne
  have hz_int := not_intCast_of_mem_punctured_unitBall ⟨hz_ball, hz_ne⟩
  have hα1 (r : ℕ) : z + (m : ℂ) + (r : ℂ) ≠ 0 :=
    fun hr ↦ hz_int (-((m : ℤ) + (r : ℤ))) (by push_cast; linear_combination hr)
  have hβ1 (r : ℕ) : z - (m : ℂ) + (r : ℂ) ≠ 0 :=
    fun hr ↦ hz_int ((m : ℤ) - (r : ℤ)) (by push_cast; linear_combination hr)
  have hα2 (r : ℕ) : z + ((m : ℂ) + 1) + (r : ℂ) ≠ 0 :=
    fun hr ↦ hz_int (-((m : ℤ) + 1 + (r : ℤ))) (by push_cast; linear_combination hr)
  have hβ2 (r : ℕ) : z - ((m : ℂ) - 1) + (r : ℂ) ≠ 0 :=
    fun hr ↦ hz_int ((m : ℤ) - 1 - (r : ℤ)) (by push_cast; linear_combination hr)
  have hanA := (analyticAt_gamma_add (m : ℂ) hα1).fun_div (analyticAt_gamma_sub (m : ℂ) hβ1)
    (Complex.Gamma_ne_zero fun r hr ↦ hβ1 r (by linear_combination hr))
  have hanB : AnalyticAt ℂ
      (fun w : ℂ ↦ Complex.Gamma (w + (m : ℂ) + 1) / Complex.Gamma (w - (m : ℂ) + 1)) z := by
    refine ((analyticAt_gamma_add ((m : ℂ) + 1) hα2).fun_div
      (analyticAt_gamma_sub ((m : ℂ) - 1) hβ2)
      (Complex.Gamma_ne_zero fun r hr ↦ hβ2 r (by linear_combination hr))).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp; congr 1 <;> (congr 1; ring)
  rw [iteratedDeriv_fun_add (hanA.contDiffAt.of_le (le_top : (i : WithTop ℕ∞) ≤ _))
      (hanB.contDiffAt.of_le (le_top : (i : WithTop ℕ∞) ≤ _)),
    mul_add, iteratedDeriv_gamma_shift_div_eq_bell_sum i (m : ℂ) (m : ℂ) hα1 hβ1]
  have h2 := iteratedDeriv_gamma_shift_div_eq_bell_sum i ((m : ℂ) + 1) ((m : ℂ) - 1) hα2 hβ2
  simp only [← add_assoc, show ∀ u : ℂ, u - ((m : ℂ) - 1) = u - (m : ℂ) + 1 by intro; ring] at h2
  rw [h2]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun j _ ↦ by simp [div_eq_mul_inv]; ring

/-- Counterexample at $m = 0, i = 1$ showing that starting the inner Bell--polygamma sums at
$s = 1$ and $j = 1$ makes the triple sum vanish identically for every $z \in \mathbb{C}$, whereas
$c_1^{(0)} = 1$. -/
theorem bell_polygamma_inner_pos_sum_eq_zero_counterexample :
    binomLinCoeffC 0 1 = 1 ∧
      ∀ z : ℂ,
        Complex.Gamma (z + 1) / (Complex.Gamma z * ((1 : ℕ).factorial : ℂ)) *
          (∑ l ∈ Finset.range 2, ∑ s ∈ Finset.Icc 1 (1 - l), ∑ j ∈ Finset.Icc 1 l,
            (-1 : ℂ) ^ j * ((1 : ℕ).choose l : ℂ) *
              Combinatorics.incompleteBellPoly (1 - l) s
                (fun r ↦ Complex.polygamma (r - 1) (z + 1)) *
              Combinatorics.incompleteBellPoly l j
                (fun r ↦ Complex.polygamma (r - 1) z)) = 0 ∧
        (binomLinCoeffC 0 1 : ℂ) ≠
          Complex.Gamma (z + 1) / (Complex.Gamma z * ((1 : ℕ).factorial : ℂ)) *
            (∑ l ∈ Finset.range 2, ∑ s ∈ Finset.Icc 1 (1 - l), ∑ j ∈ Finset.Icc 1 l,
              (-1 : ℂ) ^ j * ((1 : ℕ).choose l : ℂ) *
                Combinatorics.incompleteBellPoly (1 - l) s
                  (fun r ↦ Complex.polygamma (r - 1) (z + 1)) *
                Combinatorics.incompleteBellPoly l j
                  (fun r ↦ Complex.polygamma (r - 1) z)) := by
  have hc01 : binomLinCoeffC 0 1 = 1 := by simp
  refine ⟨hc01, fun z ↦ ?_⟩
  rw [hc01, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-! ### 4. Signed-Stirling / ordinary-Bernoulli formulas -/

private lemma eq_zero_of_comp_X_add_one_eq_and_eval_zero {D : ℚ[X]}
    (hstep : D.comp (Polynomial.X + 1) = D) (h0 : D.eval 0 = 0) : D = 0 := by
  have hnat (k : ℕ) : D.eval (k : ℚ) = 0 := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk : (D.comp (Polynomial.X + 1)).eval (k : ℚ) = D.eval ((k : ℚ) + 1) := by
        simp [Polynomial.eval_comp]
      rw [Nat.cast_succ, ← hk, hstep, ih]
  by_contra hD
  have hsub : (Finset.range (D.natDegree + 1)).val.map (fun k : ℕ ↦ (k : ℚ)) ≤ D.roots :=
    (Multiset.le_iff_subset ((Finset.range (D.natDegree + 1)).nodup.map Nat.cast_injective)).mpr
      fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
        exact (Polynomial.mem_roots hD).mpr (hnat k)
  exact not_le_of_gt (Nat.lt_succ_of_le (Polynomial.card_roots' D))
    (by simpa using Multiset.card_le_card hsub)

/-- Expansion of the falling Pochhammer polynomial $X^{\underline{n}}$ ($n \ge 1$) in
$\mathbb{Q}[X]$ as a linear combination of $B_{j+1}(X) - B_{j+1}$ weighted by signed Stirling
numbers of the first kind $s(n-1, j)$. -/
theorem descPochhammer_eq_sum_signedStirlingFirst_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    descPochhammer ℚ n =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((n : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (n - 1) j : ℚ)) *
          (Polynomial.bernoulli (j + 1) - Polynomial.C (_root_.bernoulli (j + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set L : ℚ[X] := descPochhammer ℚ (m + 1)
  set R : ℚ[X] :=
    ∑ j ∈ Finset.range (m + 1),
      Polynomial.C
          (((m + 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst m j : ℚ)) *
        (Polynomial.bernoulli (j + 1) - Polynomial.C (_root_.bernoulli (j + 1)))
  suffices hD : L - R = 0 from sub_eq_zero.mp hD
  apply eq_zero_of_comp_X_add_one_eq_and_eval_zero
  · have hL : L.comp (Polynomial.X + 1) - L =
        Polynomial.C ((m + 1 : ℕ) : ℚ) * descPochhammer ℚ m := by
      have h1 : L.comp (Polynomial.X + 1) = (Polynomial.X + 1) * descPochhammer ℚ m := by
        simp [L, descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.comp_assoc]
      have h2 : L = descPochhammer ℚ m * (Polynomial.X - Polynomial.C (m : ℚ)) := by
        simpa [L, Polynomial.C_eq_natCast] using descPochhammer_succ_right (R := ℚ) m
      rw [h1, h2]; push_cast; rw [Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]; ring
    have hR : R.comp (Polynomial.X + 1) - R =
        Polynomial.C ((m + 1 : ℕ) : ℚ) * descPochhammer ℚ m := by
      rw [descPochhammer_eq_sum_C_signedStirlingFirst ℚ m, Finset.mul_sum]
      simp only [R, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hb : (Polynomial.bernoulli (j + 1)).comp (Polynomial.X + 1) =
          Polynomial.bernoulli (j + 1) + ((j + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ j := by
        simpa [add_comm, nsmul_eq_mul] using Polynomial.bernoulli_comp_one_add_X (j + 1)
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.C_comp, hb,
        ← Polynomial.C_eq_natCast, ← mul_sub]
      have hsub : Polynomial.bernoulli (j + 1) + Polynomial.C ((j + 1 : ℕ) : ℚ) * Polynomial.X ^ j -
          Polynomial.C (_root_.bernoulli (j + 1)) -
          (Polynomial.bernoulli (j + 1) - Polynomial.C (_root_.bernoulli (j + 1))) =
          Polynomial.C ((j + 1 : ℕ) : ℚ) * Polynomial.X ^ j := by ring
      rw [hsub, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul]
      congr 2; field_simp
    rw [Polynomial.sub_comp]; linear_combination hL - hR
  · simp [L, R, Polynomial.eval_finsetSum, Polynomial.bernoulli_eval_zero]

private lemma descPochhammer_eq_prod_range (n : ℕ) :
    descPochhammer ℚ n = ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, Polynomial.C_eq_natCast]

private lemma iterate_derivative_comp_X_add_C (p : ℚ[X]) (c : ℚ) (i : ℕ) :
    Polynomial.derivative^[i] (p.comp (Polynomial.X + Polynomial.C c)) =
      (Polynomial.derivative^[i] p).comp (Polynomial.X + Polynomial.C c) := by
  induction i generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      one_mul, ih]

private lemma iterate_derivative_add (i : ℕ) (P Q : ℚ[X]) :
    Polynomial.derivative^[i] (P + Q) =
      Polynomial.derivative^[i] P + Polynomial.derivative^[i] Q := by
  induction i with
  | zero => simp
  | succ k ih => simp_rw [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_derivative_sum (i : ℕ) (s : Finset ℕ) (f : ℕ → ℚ[X]) :
    Polynomial.derivative^[i] (∑ j ∈ s, f j) = ∑ j ∈ s, Polynomial.derivative^[i] (f j) := by
  induction i with
  | zero => simp
  | succ k ih => simp_rw [Function.iterate_succ_apply', ih, map_sum]

private lemma iterate_derivative_C_mul (i : ℕ) (a : ℚ) (P : ℚ[X]) :
    Polynomial.derivative^[i] (Polynomial.C a * P) =
      Polynomial.C a * Polynomial.derivative^[i] P := by
  induction i with
  | zero => simp
  | succ k ih => simp_rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

private lemma iterate_derivative_bernoulli (n i : ℕ) :
    Polynomial.derivative^[i] (Polynomial.bernoulli n) =
      if i ≤ n then
        Polynomial.C ((ascPochhammer ℚ i).eval (((n + 1 - i : ℕ) : ℚ))) *
          Polynomial.bernoulli (n - i)
      else 0 := by
  induction i generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih n]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hlt) h,
        Polynomial.derivative_C_mul, Polynomial.derivative_bernoulli, ← mul_assoc,
        ← Polynomial.C_eq_natCast, ← Polynomial.C_mul]
      congr 1; congr 1
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hn1 : (((n + 1 - (k + 1) : ℕ) : ℚ)) + 1 = (((n + 1 - k : ℕ) : ℚ)) := by
        rw [show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega]; push_cast; ring
      rw [hn1, show (((n + 1 - (k + 1) : ℕ) : ℚ)) = ((n - k : ℕ) : ℚ) by congr 1; omega]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.sub_self,
        Polynomial.bernoulli_zero, mul_one, Polynomial.derivative_C]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Polynomial.derivative_zero]

private lemma iterate_derivative_comp_descPochhammer_eval_zero {n i : ℕ} (hn : 1 ≤ n)
    (hi : 1 ≤ i) (c : ℚ) :
    (Polynomial.derivative^[i] ((descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C c))).eval 0 =
      ∑ j ∈ Finset.Icc (i - 1) (n - 1),
        (n : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (n - 1) j : ℚ) *
          (ascPochhammer ℚ i).eval (((j + 2 - i : ℕ) : ℚ)) *
          (Polynomial.bernoulli (j + 1 - i)).eval c := by
  rw [iterate_derivative_comp_X_add_C, descPochhammer_eq_sum_signedStirlingFirst_bernoulli hn,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    iterate_derivative_sum, Polynomial.eval_finsetSum]
  have hterm (j : ℕ) :
      (Polynomial.derivative^[i]
        (Polynomial.C ((n : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (n - 1) j : ℚ)) *
          (Polynomial.bernoulli (j + 1) - Polynomial.C (_root_.bernoulli (j + 1))))).eval c =
      if i ≤ j + 1 then
        (n : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (n - 1) j : ℚ) *
          (ascPochhammer ℚ i).eval (((j + 2 - i : ℕ) : ℚ)) *
          (Polynomial.bernoulli (j + 1 - i)).eval c
      else 0 := by
    rw [iterate_derivative_C_mul, Polynomial.iterate_derivative_sub,
      Polynomial.iterate_derivative_C (by omega : 0 < i), sub_zero, Polynomial.eval_mul,
      Polynomial.eval_C, iterate_derivative_bernoulli]
    split_ifs <;> simp [mul_assoc]
  simp_rw [hterm]
  by_cases hin : i - 1 ≤ n - 1
  · rw [← Finset.sum_subset (s₁ := Finset.Icc (i - 1) (n - 1))
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun hji ↦
        absurd (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ‹_›; omega⟩) hj)]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (by have := (Finset.mem_Icc.mp hj).1; omega) h
  · rw [Finset.Icc_eq_empty hin, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun hji ↦ absurd (by have := Finset.mem_range.mp hj; omega) hin

private lemma comp_X_sub_C_X_add_C (a b : ℚ) :
    (Polynomial.X - Polynomial.C b).comp (Polynomial.X + Polynomial.C a) =
      Polynomial.X + Polynomial.C (a - b) := by
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]; ring

private lemma oddBinomPoly_smul_eq_comp_descPochhammer (m : ℕ) :
    ((2 * m + 1).factorial : ℚ) • oddBinomPoly m =
      (descPochhammer ℚ (2 * m + 1)).comp (Polynomial.X + Polynomial.C (m : ℚ)) := by
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [oddBinomPoly_def, smul_smul, mul_inv_cancel₀ hfac, one_smul,
    descPochhammer_eq_prod_range, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun j _ ↦ (comp_X_sub_C_X_add_C (m : ℚ) (j : ℚ)).symm

private lemma evenBinomPoly_smul_eq_comp_descPochhammer (m : ℕ) :
    ((2 * m).factorial : ℚ) • evenBinomPoly m =
      (descPochhammer ℚ (2 * m)).comp (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) +
        (descPochhammer ℚ (2 * m)).comp (Polynomial.X + Polynomial.C (m : ℚ)) := by
  have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [evenBinomPoly_def, smul_smul, mul_inv_cancel₀ hfac, one_smul,
    descPochhammer_eq_prod_range, Polynomial.prod_comp, Polynomial.prod_comp]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [comp_X_sub_C_X_add_C]; congr 2; push_cast; ring
  · exact Finset.prod_congr rfl fun j _ ↦ (comp_X_sub_C_X_add_C (m : ℚ) (j : ℚ)).symm

/-- Representation of $c_i^{(m)}$ ($i \ge 1$) via signed Stirling numbers of the first kind
$s(2m, j)$, rising Pochhammer values $(j + 2 - i)_i$, and ordinary Bernoulli polynomial values
$B_{j + 1 - i}(m)$. -/
theorem binomLinCoeffC_eq_sum_stirling_bernoulli (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    binomLinCoeffC m i =
      (1 / (i.factorial : ℚ)) *
        ∑ j ∈ Finset.Icc (i - 1) (2 * m),
          ((2 * m + 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) *
            (Nat.signedStirlingFirst (2 * m) j : ℚ) *
            (ascPochhammer ℚ i).eval (((j + 2 - i : ℕ) : ℚ)) *
            (Polynomial.bernoulli (j + 1 - i)).eval (m : ℚ) := by
  have hsmul :
      Polynomial.derivative^[i] (((2 * m + 1).factorial : ℚ) • oddBinomPoly m) =
        ((2 * m + 1).factorial : ℚ) • Polynomial.derivative^[i] (oddBinomPoly m) := by
    simp [Algebra.smul_def, Polynomial.algebraMap_eq]
  have hev := congrArg (fun P : ℚ[X] ↦ P.eval 0) hsmul
  rw [Polynomial.eval_smul, smul_eq_mul, oddBinomPoly_smul_eq_comp_descPochhammer,
    iterate_derivative_comp_descPochhammer_eval_zero (by omega : 1 ≤ 2 * m + 1) hi,
    Nat.add_sub_cancel] at hev
  rw [binomLinCoeffC_eq_iterated_derivative_eval_zero,
    ← one_div_mul_eq_div (a := ((i.factorial : ℚ))), mul_assoc, ← hev]

/-- Symmetrized signed-Stirling / ordinary-Bernoulli representation of $d_i^{(m)}$, valid for all
$m \ge 1$ and all $i \ge 1$ (both even and odd). -/
theorem binomLinCoeffD_eq_sum_stirling_bernoulli_symm {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    binomLinCoeffD m i =
      (1 / (i.factorial : ℚ)) *
        ∑ j ∈ Finset.Icc (i - 1) (2 * m - 1),
          ((2 * m : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) *
            (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
            (ascPochhammer ℚ i).eval (((j + 2 - i : ℕ) : ℚ)) *
            ((Polynomial.bernoulli (j + 1 - i)).eval (m : ℚ) +
              (Polynomial.bernoulli (j + 1 - i)).eval ((m : ℚ) - 1)) := by
  have hsmul :
      Polynomial.derivative^[i] (((2 * m).factorial : ℚ) • evenBinomPoly m) =
        ((2 * m).factorial : ℚ) • Polynomial.derivative^[i] (evenBinomPoly m) := by
    simp [Algebra.smul_def, Polynomial.algebraMap_eq]
  have hev := congrArg (fun P : ℚ[X] ↦ P.eval 0) hsmul
  rw [Polynomial.eval_smul, smul_eq_mul, evenBinomPoly_smul_eq_comp_descPochhammer,
    iterate_derivative_add, Polynomial.eval_add,
    iterate_derivative_comp_descPochhammer_eval_zero (by omega : 1 ≤ 2 * m) hi,
    iterate_derivative_comp_descPochhammer_eval_zero (by omega : 1 ≤ 2 * m) hi,
    ← Finset.sum_add_distrib] at hev
  rw [binomLinCoeffD_eq_iterated_derivative_eval_zero,
    ← one_div_mul_eq_div (a := ((i.factorial : ℚ))), mul_assoc, ← hev]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma neg_X_pow_eq (r : ℕ) :
    (-Polynomial.X : ℚ[X]) ^ r = Polynomial.C ((-1 : ℚ) ^ r) * Polynomial.X ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]; ring

/-- Representation of the even linearity coefficient $d_{2k}^{(m)}$ ($m \ge 1, k \ge 1$) via
signed Stirling numbers $s(2m - 1, j)$ and ordinary Bernoulli values $B_{j + 1 - 2k}(m)$. -/
theorem binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    binomLinCoeffD m (2 * k) =
      (1 / ((2 * k).factorial : ℚ)) *
        ∑ j ∈ Finset.Icc (2 * k - 1) (2 * m - 1),
          ((4 * m : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) *
            (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
            (ascPochhammer ℚ (2 * k)).eval (((j + 2 - 2 * k : ℕ) : ℚ)) *
            (Polynomial.bernoulli (j + 1 - 2 * k)).eval (m : ℚ) := by
  let P : ℚ[X] := (descPochhammer ℚ (2 * m)).comp (Polynomial.X + Polynomial.C (m : ℚ))
  let Q : ℚ[X] := (descPochhammer ℚ (2 * m)).comp (Polynomial.X + Polynomial.C ((m : ℚ) - 1))
  have hQP : Q = P.comp (-Polynomial.X) := by
    simp only [P, Q, descPochhammer_eq_prod_range, Polynomial.prod_comp, Polynomial.sub_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    conv_rhs => rw [← Finset.prod_range_reflect]
    have hneg : ∀ j ∈ Finset.range (2 * m),
        (-Polynomial.X + Polynomial.C (m : ℚ) - Polynomial.C ((2 * m - 1 - j : ℕ) : ℚ)) =
          (-1 : ℚ[X]) * (Polynomial.X + Polynomial.C ((m : ℚ) - 1) - Polynomial.C (j : ℚ)) := by
      intro j hj
      have hj_le : j ≤ 2 * m - 1 := by have := Finset.mem_range.mp hj; omega
      rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast; simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat, Polynomial.C_1]
      ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      pow_mul, neg_one_sq, one_pow, one_mul]
  have hcoeff_neg : (P.comp (-Polynomial.X)).coeff (2 * k) = P.coeff (2 * k) := by
    rw [P.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, neg_X_pow_eq,
      Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hrk
    · subst hrk; simp [pow_mul]
    · simp
  have hd : binomLinCoeffD m (2 * k) = 2 * P.coeff (2 * k) := by
    have h :=
      congrArg (fun R : ℚ[X] ↦ R.coeff (2 * k)) (evenBinomPoly_smul_eq_comp_descPochhammer m)
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_add] at h
    rw [binomLinCoeffD_def, h, show (descPochhammer ℚ (2 * m)).comp
        (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) = Q from rfl,
      show (descPochhammer ℚ (2 * m)).comp (Polynomial.X + Polynomial.C (m : ℚ)) = P from rfl,
      hQP, hcoeff_neg]; ring
  have hP_deriv := iterate_derivative_comp_descPochhammer_eval_zero
    (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ 2 * k) (m : ℚ)
  rw [iterate_derivative_eval_zero] at hP_deriv
  change ((2 * k).factorial : ℚ) * P.coeff (2 * k) = _ at hP_deriv
  have hfac : (((2 * k).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hPc : P.coeff (2 * k) = (1 / ((2 * k).factorial : ℚ)) *
      (((2 * k).factorial : ℚ) * P.coeff (2 * k)) := by field_simp
  rw [hd, hPc, hP_deriv, ← mul_assoc, mul_comm (2 : ℚ), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring

/-- Counterexample at $m = 1, i = 1$ showing that the unsymmetrized $4m\, B_{j + 1 - i}(m)$ formula
fails for odd $i$: $d_1^{(1)} = 0$, whereas the unsymmetrized sum evaluates to $2 \neq 0$. -/
theorem binomLinCoeffD_printed_odd_counterexample :
    binomLinCoeffD 1 1 = 0 ∧
      (1 / ((1 : ℕ).factorial : ℚ)) *
          ∑ j ∈ Finset.Icc (1 - 1) (2 * 1 - 1),
            ((4 * 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) *
              (Nat.signedStirlingFirst (2 * 1 - 1) j : ℚ) *
              (ascPochhammer ℚ 1).eval (((j + 2 - 1 : ℕ) : ℚ)) *
              (Polynomial.bernoulli (j + 1 - 1)).eval (1 : ℚ) = 2 ∧
      binomLinCoeffD 1 1 ≠
        (1 / ((1 : ℕ).factorial : ℚ)) *
          ∑ j ∈ Finset.Icc (1 - 1) (2 * 1 - 1),
            ((4 * 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) *
              (Nat.signedStirlingFirst (2 * 1 - 1) j : ℚ) *
              (ascPochhammer ℚ 1).eval (((j + 2 - 1 : ℕ) : ℚ)) *
              (Polynomial.bernoulli (j + 1 - 1)).eval (1 : ℚ) := by
  have hd : binomLinCoeffD 1 1 = 0 := binomLinCoeffD_two_mul_add_one 1 0
  refine (fun hrhs ↦ ⟨hd, hrhs, by rw [hd, hrhs]; norm_num⟩) ?_
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  have hb1 : (Polynomial.bernoulli 1).eval (1 : ℚ) = 1 / 2 := by
    rw [Polynomial.bernoulli_def]; simp [Finset.sum_range_succ, _root_.bernoulli_one]; norm_num
  simp only [Nat.sub_self, Nat.mul_one, show 2 - 1 = 1 from rfl, hIcc,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rw [hb1]; simp; norm_num

/-! ### 5. Vanishing Stirling--Bernoulli sums and reductions of generalized Bernoulli values -/

/-- Vanishing signed-Stirling / ordinary-Bernoulli sum for $1 \le i$, deduced from
$c_{2i}^{(m)} = 0$. -/
theorem sum_stirling_bernoulli_even_eq_zero (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Finset.Icc (2 * i - 1) (2 * m),
      (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
        (ascPochhammer ℚ (2 * i)).eval (((j + 2 - 2 * i : ℕ) : ℚ)) *
        (Polynomial.bernoulli (j + 1 - 2 * i)).eval (m : ℚ) = 0 := by
  have hc := binomLinCoeffC_eq_sum_stirling_bernoulli m (i := 2 * i) (by omega)
  rw [binomLinCoeffC_two_mul] at hc
  have hfac : (1 / ((2 * i).factorial : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hm1 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum0 := (mul_eq_zero.mp hc.symm).resolve_left hfac
  rw [← mul_eq_zero_iff_left hm1, Finset.mul_sum, ← hsum0]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Repaired $i = 0$ Stirling--Bernoulli vanishing sum valid for all $m \ge 0$ once the constant
term $B_{j+1}$ is subtracted. -/
theorem sum_stirling_bernoulli_even_zero_repaired (m : ℕ) :
    ∑ j ∈ Finset.Icc 0 (2 * m),
      (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
        ((Polynomial.bernoulli (j + 1)).eval (m : ℚ) - _root_.bernoulli (j + 1)) = 0 := by
  have hev := congrArg (fun P : ℚ[X] ↦ P.eval 0) (oddBinomPoly_smul_eq_comp_descPochhammer m)
  have hc0 : binomLinCoeffC m 0 = 0 := by simpa using binomLinCoeffC_two_mul m 0
  rw [Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coeff_zero_eq_eval_zero,
    ← binomLinCoeffC_def, hc0, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add,
    descPochhammer_eq_sum_signedStirlingFirst_bernoulli (by omega : 1 ≤ 2 * m + 1),
    Nat.add_sub_cancel, Polynomial.eval_finsetSum] at hev
  have hrange : Finset.range (2 * m + 1) = Finset.Icc 0 (2 * m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]; omega
  rw [hrange] at hev
  have hm1 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hm1, Finset.mul_sum, hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]; ring

/-- Boundary counterexample at $m = 0, i = 0$ showing that omitting $-B_{j+1}$ in the $i = 0$ case
of the even Stirling--Bernoulli sum yields $-1/2 \neq 0$, whereas subtracting $B_{j+1}$ vanishes
for every $m \in \mathbb{N}$. -/
theorem sum_stirling_bernoulli_even_zero_counterexample :
    (∑ j ∈ Finset.Icc 0 0,
        (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst 0 j : ℚ) *
          (ascPochhammer ℚ 0).eval (((j + 2 : ℕ) : ℚ)) *
          (Polynomial.bernoulli (j + 1)).eval (0 : ℚ)) = -1 / 2 ∧
      (∑ j ∈ Finset.Icc 0 0,
          (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst 0 j : ℚ) *
            (ascPochhammer ℚ 0).eval (((j + 2 : ℕ) : ℚ)) *
            (Polynomial.bernoulli (j + 1)).eval (0 : ℚ)) ≠ 0 ∧
      ∀ m : ℕ,
        ∑ j ∈ Finset.Icc 0 (2 * m),
          (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
            ((Polynomial.bernoulli (j + 1)).eval (m : ℚ) - _root_.bernoulli (j + 1)) = 0 := by
  refine (fun hval ↦ ⟨hval, by rw [hval]; norm_num, sum_stirling_bernoulli_even_zero_repaired⟩) ?_
  simp [Polynomial.bernoulli_eval_zero, _root_.bernoulli_one]

/-- Vanishing symmetrized signed-Stirling / ordinary-Bernoulli sum for $1 \le m$, deduced from
$d_{2i+1}^{(m)} = 0$. -/
theorem sum_stirling_bernoulli_odd_symm_eq_zero {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ∑ j ∈ Finset.Icc (2 * i) (2 * m - 1),
      (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
        (ascPochhammer ℚ (2 * i + 1)).eval (((j + 1 - 2 * i : ℕ) : ℚ)) *
        ((Polynomial.bernoulli (j - 2 * i)).eval (m : ℚ) +
          (Polynomial.bernoulli (j - 2 * i)).eval ((m : ℚ) - 1)) = 0 := by
  have hd := binomLinCoeffD_eq_sum_stirling_bernoulli_symm hm (i := 2 * i + 1) (by omega)
  rw [binomLinCoeffD_two_mul_add_one] at hd
  have hfac : (1 / ((2 * i + 1).factorial : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hm0 : ((2 * m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hsum0 := (mul_eq_zero.mp hd.symm).resolve_left hfac
  simp only [Nat.add_sub_cancel] at hsum0
  rw [← mul_eq_zero_iff_left hm0, Finset.mul_sum, ← hsum0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show j + 2 - (2 * i + 1) = j + 1 - 2 * i by omega,
    show j + 1 - (2 * i + 1) = j - 2 * i by omega]; ring

/-- Expression of the even-order generalized Bernoulli polynomial value $B_{2n}^{(2m+2)}(m+1)$
($n \le m$) in terms of signed Stirling numbers $s(2m, j)$ and ordinary Bernoulli values
$B_{j + 2n - 2m}(m)$. -/
theorem higherOrderBernoulli_even_order_eq_sum_stirling {m n : ℕ} (hnm : n ≤ m) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * n)).eval ((m + 1 : ℕ) : ℚ) =
      ((2 * n).factorial : ℚ) / ((2 * m).factorial : ℚ) *
        ∑ j ∈ Finset.Icc (2 * m - 2 * n) (2 * m),
          (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
            (ascPochhammer ℚ (2 * m - 2 * n + 1)).eval (((j + 2 * n - 2 * m + 1 : ℕ) : ℚ)) *
            (Polynomial.bernoulli (j + 2 * n - 2 * m)).eval (m : ℚ) := by
  have h1 := binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli (m := m) (k := m - n) (by omega)
  have h2 := binomLinCoeffC_eq_sum_stirling_bernoulli m (i := 2 * (m - n) + 1) (by omega)
  rw [show 2 * m - 2 * (m - n) = 2 * n by omega,
    show 2 * (m - n) + 1 = 2 * m - 2 * n + 1 by omega] at h1
  rw [show 2 * (m - n) + 1 = 2 * m - 2 * n + 1 by omega, Nat.add_sub_cancel] at h2
  have heq := h1.symm.trans h2
  have hfac1 : ((2 * m + 1).factorial : ℚ) =
      ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).factorial : ℚ) := by exact_mod_cast Nat.factorial_succ _
  have hne_2m : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_2n : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_k : ((2 * m - 2 * n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_odd : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  set S : ℚ := ∑ j ∈ Finset.Icc (2 * m - 2 * n) (2 * m),
    (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
      (ascPochhammer ℚ (2 * m - 2 * n + 1)).eval (((j + 2 * n - 2 * m + 1 : ℕ) : ℚ)) *
      (Polynomial.bernoulli (j + 2 * n - 2 * m)).eval (m : ℚ)
  have hS :
      (∑ j ∈ Finset.Icc (2 * m - 2 * n) (2 * m),
        ((2 * m + 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (2 * m) j : ℚ) *
          (ascPochhammer ℚ (2 * m - 2 * n + 1)).eval (((j + 2 - (2 * m - 2 * n + 1) : ℕ) : ℚ)) *
          (Polynomial.bernoulli (j + 1 - (2 * m - 2 * n + 1))).eval (m : ℚ)) =
      ((2 * m + 1 : ℕ) : ℚ) * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ge : 2 * m - 2 * n ≤ j := (Finset.mem_Icc.mp hj).1
    rw [show j + 2 - (2 * m - 2 * n + 1) = j + 2 * n - 2 * m + 1 by omega,
      show j + 1 - (2 * m - 2 * n + 1) = j + 2 * n - 2 * m by omega]; ring
  rw [hfac1, hS] at heq
  field_simp at heq ⊢; exact heq

/-- Expression of the odd-order generalized Bernoulli polynomial value $B_{2n}^{(2m+1)}(m)$ for
$n < m$ in terms of signed Stirling numbers $s(2m - 1, j)$ and ordinary Bernoulli values
$B_{j + 2n + 1 - 2m}(m)$. -/
theorem higherOrderBernoulli_odd_order_eq_sum_stirling {m n : ℕ} (hnm : n < m) :
    (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * n)).eval (m : ℚ) =
      ((2 * n).factorial : ℚ) / ((2 * m - 1).factorial : ℚ) *
        ∑ j ∈ Finset.Icc (2 * m - 1 - 2 * n) (2 * m - 1),
          (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
            (ascPochhammer ℚ (2 * m - 2 * n)).eval (((j + 2 * n + 2 - 2 * m : ℕ) : ℚ)) *
            (Polynomial.bernoulli (j + 2 * n + 1 - 2 * m)).eval (m : ℚ) := by
  have hm1 : 1 ≤ m := by omega
  have h1 := binomLinCoeffD_two_mul_eq_higherOrderBernoulli (m := m) (k := m - n) (by omega)
  have h2 := binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli hm1 (k := m - n) (by omega)
  rw [show 2 * m - 2 * (m - n) = 2 * n by omega, show 2 * (m - n) = 2 * m - 2 * n by omega] at h1
  rw [show 2 * (m - n) = 2 * m - 2 * n by omega,
    show 2 * m - 2 * n - 1 = 2 * m - 1 - 2 * n by omega] at h2
  have heq := h1.symm.trans h2
  have hfac_2m : ((2 * m).factorial : ℚ) = (2 * (m : ℚ)) * ((2 * m - 1).factorial : ℚ) := by
    have hsucc : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    rw [← hsucc]; push_cast; ring
  have hne_2m1 : ((2 * m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_2n : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_k : ((2 * m - 2 * n).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_m : (m : ℚ) ≠ 0 := by positivity
  set S : ℚ := ∑ j ∈ Finset.Icc (2 * m - 1 - 2 * n) (2 * m - 1),
    (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
      (ascPochhammer ℚ (2 * m - 2 * n)).eval (((j + 2 * n + 2 - 2 * m : ℕ) : ℚ)) *
      (Polynomial.bernoulli (j + 2 * n + 1 - 2 * m)).eval (m : ℚ)
  have hS :
      (∑ j ∈ Finset.Icc (2 * m - 1 - 2 * n) (2 * m - 1),
        ((4 * m : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
          (ascPochhammer ℚ (2 * m - 2 * n)).eval (((j + 2 - (2 * m - 2 * n) : ℕ) : ℚ)) *
          (Polynomial.bernoulli (j + 1 - (2 * m - 2 * n))).eval (m : ℚ)) =
      (4 * (m : ℚ)) * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ge : 2 * m - 1 - 2 * n ≤ j := (Finset.mem_Icc.mp hj).1
    rw [show j + 2 - (2 * m - 2 * n) = j + 2 * n + 2 - 2 * m by omega,
      show j + 1 - (2 * m - 2 * n) = j + 2 * n + 1 - 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hfac_2m, hS] at heq
  field_simp at heq ⊢; linear_combination heq / 4

/-- Repaired diagonal ($n = m \ge 1$) odd-order generalized Bernoulli identity, where subtracting
the constant $B_{j+1}$ restores equality with $B_{2m}^{(2m+1)}(m) = 0$. -/
theorem higherOrderBernoulli_odd_order_diag_eq_sum_stirling {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m)).eval (m : ℚ) =
      ((2 * m).factorial : ℚ) / ((2 * m - 1).factorial : ℚ) *
        ∑ j ∈ Finset.Icc 0 (2 * m - 1),
          (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
            ((Polynomial.bernoulli (j + 1)).eval (m : ℚ) - _root_.bernoulli (j + 1)) := by
  rw [higherOrderBernoulli_two_mul_add_one_eval_zero hm]
  have hprod0 : (descPochhammer ℚ (2 * m)).eval (m : ℚ) = 0 := by
    rw [descPochhammer_eq_prod_range, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < 2 * m)) (by simp)
  rw [descPochhammer_eq_sum_signedStirlingFirst_bernoulli (by omega : 1 ≤ 2 * m),
    Polynomial.eval_finsetSum] at hprod0
  have hrange : Finset.range (2 * m) = Finset.Icc 0 (2 * m - 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]; omega
  rw [hrange] at hprod0
  have hm0 : ((2 * m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  suffices h0 :
      (∑ j ∈ Finset.Icc 0 (2 * m - 1),
        (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst (2 * m - 1) j : ℚ) *
          ((Polynomial.bernoulli (j + 1)).eval (m : ℚ) - _root_.bernoulli (j + 1))) = 0 by
    rw [h0, mul_zero]
  rw [← mul_eq_zero_iff_left hm0, Finset.mul_sum, ← hprod0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]; ring

/-- Diagonal boundary counterexample at $m = 1, n = 1$ showing that omitting $-B_{j+1}$ in the
$n = m$ case of the odd-order Bernoulli--Stirling sum yields $1/6 \neq 0 = B_2^{(3)}(1)$. -/
theorem higherOrderBernoulli_odd_order_eq_sum_stirling_diag_counterexample :
    (Polynomial.higherOrderBernoulli 3 2).eval (1 : ℚ) = 0 ∧
      ((2 : ℕ).factorial : ℚ) / ((1 : ℕ).factorial : ℚ) *
          ∑ j ∈ Finset.Icc 0 1,
            (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst 1 j : ℚ) *
              (ascPochhammer ℚ 0).eval (((j + 2 : ℕ) : ℚ)) *
              (Polynomial.bernoulli (j + 1)).eval (1 : ℚ) = 1 / 6 ∧
      (Polynomial.higherOrderBernoulli 3 2).eval (1 : ℚ) ≠
        ((2 : ℕ).factorial : ℚ) / ((1 : ℕ).factorial : ℚ) *
          ∑ j ∈ Finset.Icc 0 1,
            (1 / ((j + 1 : ℕ) : ℚ)) * (Nat.signedStirlingFirst 1 j : ℚ) *
              (ascPochhammer ℚ 0).eval (((j + 2 : ℕ) : ℚ)) *
              (Polynomial.bernoulli (j + 1)).eval (1 : ℚ) := by
  have hlhs : (Polynomial.higherOrderBernoulli 3 2).eval (1 : ℚ) = 0 :=
    higherOrderBernoulli_two_mul_add_one_eval_zero (m := 1) le_rfl
  refine (fun hrhs ↦ ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩) ?_
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  have hb2 : (Polynomial.bernoulli 2).eval (1 : ℚ) = 1 / 6 := by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
      Polynomial.eval_monomial]
    rw [_root_.bernoulli_one]; norm_num
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hb2]
  simp only [Nat.signedStirlingFirst_succ_zero, Nat.signedStirlingFirst_self, ascPochhammer_zero,
    Polynomial.eval_one]
  norm_num

/-! ### 6. Generalized harmonic closed forms -/

private lemma oddBinomPoly_smul_succ (m : ℕ) :
    ((2 * (m + 1) + 1).factorial : ℚ) • oddBinomPoly (m + 1) =
      (Polynomial.X ^ 2 - Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2)) *
        (((2 * m + 1).factorial : ℚ) • oddBinomPoly m) := by
  have h1 : ((2 * (m + 1) + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [oddBinomPoly_def, oddBinomPoly_def, smul_smul, smul_smul, mul_inv_cancel₀ h1,
    mul_inv_cancel₀ h2, one_smul, one_smul, show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
    Finset.prod_range_succ', Finset.prod_range_succ]
  have hmid :
      (∏ k ∈ Finset.range (2 * m + 1),
        (Polynomial.X + Polynomial.C ((((m + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ))))) =
      ∏ k ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (k : ℚ))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2; push_cast; ring
  have ha : (((m + 1 : ℕ) : ℚ) - ((2 * m + 1 + 1 : ℕ) : ℚ)) = -(((m + 1 : ℕ) : ℚ)) := by
    push_cast; ring
  have hb : (((m + 1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hmid, ha, hb, Polynomial.C_neg, Polynomial.C_pow]; ring

private lemma binomLinCoeffC_succ_one (m : ℕ) :
    binomLinCoeffC (m + 1) 1 = -(((m + 1 : ℕ) : ℚ) ^ 2) * binomLinCoeffC m 1 := by
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 1) (oddBinomPoly_smul_succ m)
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
  have hx2 : (Polynomial.X ^ 2 * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff 1 = 0 := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx2, zero_sub,
    ← binomLinCoeffC_def] at hc
  linarith

private lemma binomLinCoeffC_succ_two_mul_add_three (m i : ℕ) :
    binomLinCoeffC (m + 1) (2 * i + 3) =
      binomLinCoeffC m (2 * i + 1) - (((m + 1 : ℕ) : ℚ) ^ 2) * binomLinCoeffC m (2 * i + 3) := by
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * i + 3)) (oddBinomPoly_smul_succ m)
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
  have hx2 :
      (Polynomial.X ^ 2 * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff (2 * i + 3) =
        (((2 * m + 1).factorial : ℚ) • oddBinomPoly m).coeff (2 * i + 1) := by
    rw [mul_comm, show 2 * i + 3 = (2 * i + 1) + 2 by omega, Polynomial.coeff_mul_X_pow]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx2, ← binomLinCoeffC_def] at hc
  exact hc

private lemma genHarmonic_succ_even (m k : ℕ) :
    Harmonic.genHarmonic (m + 1) (2 * k : ℕ) =
      Harmonic.genHarmonic m (2 * k : ℕ) + ((((m + 1 : ℕ) : ℝ) ^ (2 * k))⁻¹) := by
  rw [Harmonic.genHarmonic_succ, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]

/-- Closed form $c_1^{(m)} = (-1)^m (m!)^2$. -/
theorem binomLinCoeffC_one (m : ℕ) :
    binomLinCoeffC m 1 = (-1 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [binomLinCoeffC_succ_one, ih, Nat.factorial_succ]; push_cast; ring

/-- Generalized harmonic closed form $c_3^{(m)} = (-1)^{m+1} (m!)^2 H_m^{(2)}$. -/
theorem binomLinCoeffC_three (m : ℕ) :
    (binomLinCoeffC m 3 : ℝ) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) ^ 2 * Harmonic.genHarmonic m 2 := by
  induction m with
  | zero => simp [binomLinCoeffC_eq_zero_of_gt (m := 0) (i := 3) (by omega)]
  | succ k ih =>
    have hrec := congrArg (Rat.cast (K := ℝ)) (binomLinCoeffC_succ_two_mul_add_three k 0)
    have h2 : (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) := by norm_num
    have ha : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hrec
    rw [ih, binomLinCoeffC_one] at hrec; push_cast at hrec
    rw [hrec, h2, genHarmonic_succ_even, Nat.factorial_succ]; push_cast; field_simp; ring

/-- Generalized harmonic closed form
$c_5^{(m)} = \frac{(-1)^m}{2} (m!)^2 \bigl((H_m^{(2)})^2 - H_m^{(4)}\bigr)$. -/
theorem binomLinCoeffC_five (m : ℕ) :
    (binomLinCoeffC m 5 : ℝ) =
      (-1 : ℝ) ^ m / 2 * (m.factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic m 2 ^ 2 - Harmonic.genHarmonic m 4) := by
  induction m with
  | zero => simp [binomLinCoeffC_eq_zero_of_gt (m := 0) (i := 5) (by omega)]
  | succ k ih =>
    have hrec := congrArg (Rat.cast (K := ℝ)) (binomLinCoeffC_succ_two_mul_add_three k 1)
    have h2 : (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) := by norm_num
    have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
    have ha : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hrec
    rw [ih, binomLinCoeffC_three] at hrec
    rw [hrec, h2, h4, genHarmonic_succ_even, genHarmonic_succ_even, Nat.factorial_succ]
    push_cast; field_simp; ring

/-- Generalized harmonic closed form
$c_7^{(m)} = \frac{(-1)^{m+1}}{6} (m!)^2 \bigl((H_m^{(2)})^3 - 3 H_m^{(2)} H_m^{(4)} +
2 H_m^{(6)}\bigr)$. -/
theorem binomLinCoeffC_seven (m : ℕ) :
    (binomLinCoeffC m 7 : ℝ) =
      (-1 : ℝ) ^ (m + 1) / 6 * (m.factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic m 2 ^ 3 -
          3 * Harmonic.genHarmonic m 2 * Harmonic.genHarmonic m 4 +
          2 * Harmonic.genHarmonic m 6) := by
  induction m with
  | zero => simp [binomLinCoeffC_eq_zero_of_gt (m := 0) (i := 7) (by omega)]
  | succ k ih =>
    have hrec := congrArg (Rat.cast (K := ℝ)) (binomLinCoeffC_succ_two_mul_add_three k 2)
    have h2 : (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) := by norm_num
    have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
    have h6 : (6 : ℝ) = ((2 * 3 : ℕ) : ℝ) := by norm_num
    have ha : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hrec
    rw [ih, binomLinCoeffC_five] at hrec
    rw [hrec, h2, h4, h6, genHarmonic_succ_even, genHarmonic_succ_even, genHarmonic_succ_even,
      Nat.factorial_succ]; push_cast; field_simp; ring

/-- Closed form $B_{2m}^{(2m+2)}(m+1) = (-1)^m \frac{(m!)^2}{2m+1}$. -/
theorem higherOrderBernoulli_even_order_top_eval (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m)).eval ((m + 1 : ℕ) : ℚ) =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 / ((2 * m + 1 : ℕ) : ℚ) := by
  have h := binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli (m := m) (k := 0) (by omega)
  simp only [mul_zero, zero_add, Nat.sub_zero, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [binomLinCoeffC_one, show ((2 * m + 1).factorial : ℚ) =
    ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).factorial : ℚ) by exact_mod_cast Nat.factorial_succ (2 * m)]
    at h
  have h1 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp at h ⊢; linear_combination -h

/-- Generalized harmonic formula for $B_{2m-2}^{(2m+2)}(m+1)$ ($m \ge 1$). -/
theorem higherOrderBernoulli_even_order_sub_two_eval {m : ℕ} (hm : 1 ≤ m) :
    (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2)).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (m + 1) * ((2 * m - 2).factorial : ℝ) / ((2 * m + 1).factorial : ℝ) *
        (m.factorial : ℝ) ^ 2 * 6 * Harmonic.genHarmonic m 2 := by
  have h := congrArg (Rat.cast (K := ℝ))
    (binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli (m := m) (k := 1) hm)
  simp only [Nat.mul_one, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at h
  rw [binomLinCoeffC_three, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at h
  have h1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp at h ⊢; linear_combination -h

/-- Generalized harmonic formula for $B_{2m-4}^{(2m+2)}(m+1)$ ($m \ge 2$). -/
theorem higherOrderBernoulli_even_order_sub_four_eval {m : ℕ} (hm : 2 ≤ m) :
    (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 4)).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ m * ((5 : ℕ).factorial : ℝ) * ((2 * m - 4).factorial : ℝ) /
          (2 * ((2 * m + 1).factorial : ℝ)) *
        (m.factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic m 2 ^ 2 - Harmonic.genHarmonic m 4) := by
  have h := congrArg (Rat.cast (K := ℝ))
    (binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli (m := m) (k := 2) hm)
  simp only [show 2 * 2 + 1 = 5 from rfl, show 2 * 2 = 4 from rfl, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast] at h
  rw [binomLinCoeffC_five] at h
  have h1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 4).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : ((5 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢; linear_combination -h

/-- Generalized harmonic formula for $B_{2m-6}^{(2m+2)}(m+1)$ ($m \ge 3$). -/
theorem higherOrderBernoulli_even_order_sub_six_eval {m : ℕ} (hm : 3 ≤ m) :
    (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 6)).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (m + 1) * ((7 : ℕ).factorial : ℝ) * ((2 * m - 6).factorial : ℝ) /
          (6 * ((2 * m + 1).factorial : ℝ)) *
        (m.factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic m 2 ^ 3 -
          3 * Harmonic.genHarmonic m 2 * Harmonic.genHarmonic m 4 +
          2 * Harmonic.genHarmonic m 6) := by
  have h := congrArg (Rat.cast (K := ℝ))
    (binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli (m := m) (k := 3) hm)
  simp only [show 2 * 3 + 1 = 7 from rfl, show 2 * 3 = 6 from rfl, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast] at h
  rw [binomLinCoeffC_seven] at h
  have h1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 6).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h7 : ((7 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢; linear_combination -h

private lemma binomLinCoeffD_succ_two_mul_add_two (m r : ℕ) :
    binomLinCoeffD (m + 1) (2 * r + 2) = 2 * binomLinCoeffC m (2 * r + 1) := by
  have hpoly :
      ((2 * (m + 1)).factorial : ℚ) • evenBinomPoly (m + 1) =
        2 • (Polynomial.X * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)) := by
    have h1 : ((2 * (m + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [evenBinomPoly_def, oddBinomPoly_def, smul_smul, smul_smul, mul_inv_cancel₀ h1,
      mul_inv_cancel₀ h2, one_smul, one_smul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    nth_rw 1 [Finset.prod_range_succ]
    nth_rw 2 [Finset.prod_range_succ']
    have hm1 :
        (∏ j ∈ Finset.range (2 * m + 1),
          (Polynomial.X + Polynomial.C ((((m + 1 : ℕ) : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))) =
        ∏ j ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 2; push_cast; ring
    have hm2 :
        (∏ j ∈ Finset.range (2 * m + 1),
          (Polynomial.X + Polynomial.C (((m + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)))) =
        ∏ j ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 2; push_cast; ring
    have hc : ((((m + 1 : ℕ) : ℤ) - 1 - ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
        -(((m + 1 : ℕ) : ℚ)) := by push_cast; ring
    rw [hm1, hm2, hc, Polynomial.C_neg, Nat.cast_zero, sub_zero, two_smul]; ring
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * r + 2)) hpoly
  have hx :
      (Polynomial.X * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff (2 * r + 2) =
        (((2 * m + 1).factorial : ℚ) • oddBinomPoly m).coeff (2 * r + 1) := by
    rw [mul_comm, Polynomial.coeff_mul_X]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx, ← binomLinCoeffD_def,
    ← binomLinCoeffC_def] at hc
  exact_mod_cast hc

/-- Closed form $d_2^{(m)} = (-1)^{m+1} \cdot 2\,((m-1)!)^2$ ($m \ge 1$). -/
theorem binomLinCoeffD_two {m : ℕ} (hm : 1 ≤ m) :
    binomLinCoeffD m 2 = (-1 : ℚ) ^ (m + 1) * 2 * ((m - 1).factorial : ℚ) ^ 2 := by
  cases m with
  | zero => omega
  | succ k =>
    have h := binomLinCoeffD_succ_two_mul_add_two k 0
    simp only [mul_zero, zero_add] at h; rw [h, binomLinCoeffC_one, Nat.add_sub_cancel]; ring

/-- Generalized harmonic closed form $d_4^{(m)} = (-1)^m \cdot 2\,((m-1)!)^2 H_{m-1}^{(2)}$
($m \ge 1$). -/
theorem binomLinCoeffD_four {m : ℕ} (hm : 1 ≤ m) :
    (binomLinCoeffD m 4 : ℝ) =
      (-1 : ℝ) ^ m * 2 * ((m - 1).factorial : ℝ) ^ 2 * Harmonic.genHarmonic (m - 1) 2 := by
  cases m with
  | zero => omega
  | succ k =>
    have h := congrArg (Rat.cast (K := ℝ)) (binomLinCoeffD_succ_two_mul_add_two k 1)
    push_cast at h; rw [h, binomLinCoeffC_three, Nat.add_sub_cancel]; ring

/-- Repaired generalized harmonic closed form
$d_6^{(m)} = (-1)^{m+1} ((m-1)!)^2 \bigl((H_{m-1}^{(2)})^2 - H_{m-1}^{(4)}\bigr)$ ($m \ge 1$),
cancelling the factor of $2$ from $2\,c_5^{(m-1)}$. -/
theorem binomLinCoeffD_six {m : ℕ} (hm : 1 ≤ m) :
    (binomLinCoeffD m 6 : ℝ) =
      (-1 : ℝ) ^ (m + 1) * ((m - 1).factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic (m - 1) 2 ^ 2 - Harmonic.genHarmonic (m - 1) 4) := by
  cases m with
  | zero => omega
  | succ k =>
    have h := congrArg (Rat.cast (K := ℝ)) (binomLinCoeffD_succ_two_mul_add_two k 2)
    push_cast at h; rw [h, binomLinCoeffC_five, Nat.add_sub_cancel]; ring

/-- Base evaluation $B_0^{(1)}(0) = 1$. -/
theorem higherOrderBernoulli_odd_order_zero_zero_eval :
    (Polynomial.higherOrderBernoulli 1 0).eval (0 : ℚ) = 1 := by simp

/-- Top odd-order evaluation $B_{2m}^{(2m+1)}(m) = 0$ for $m \ge 1$. -/
theorem higherOrderBernoulli_odd_order_top_eval {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m)).eval (m : ℚ) = 0 :=
  higherOrderBernoulli_two_mul_add_one_eval_zero hm

/-- Closed form $B_{2m-2}^{(2m+1)}(m) = (-1)^{m+1} \frac{2\,(2m-2)!}{(2m)!} ((m-1)!)^2$
($m \ge 1$). -/
theorem higherOrderBernoulli_odd_order_sub_two_eval {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2)).eval (m : ℚ) =
      (-1 : ℚ) ^ (m + 1) * 2 * ((2 * m - 2).factorial : ℚ) / ((2 * m).factorial : ℚ) *
        ((m - 1).factorial : ℚ) ^ 2 := by
  have h := binomLinCoeffD_two_mul_eq_higherOrderBernoulli (m := m) (k := 1) hm
  simp only [Nat.mul_one, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at h
  rw [binomLinCoeffD_two hm] at h
  have h1 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp at h ⊢; linear_combination -h

/-- Generalized harmonic formula for $B_{2m-4}^{(2m+1)}(m)$ ($m \ge 2$). -/
theorem higherOrderBernoulli_odd_order_sub_four_eval {m : ℕ} (hm : 2 ≤ m) :
    (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 4)).eval (m : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ m * ((4 : ℕ).factorial : ℝ) * ((2 * m - 4).factorial : ℝ) /
          ((2 * m).factorial : ℝ) *
        ((m - 1).factorial : ℝ) ^ 2 * Harmonic.genHarmonic (m - 1) 2 := by
  have h := congrArg (Rat.cast (K := ℝ))
    (binomLinCoeffD_two_mul_eq_higherOrderBernoulli (m := m) (k := 2) hm)
  simp only [show 2 * 2 = 4 from rfl, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat] at h
  rw [binomLinCoeffD_four (by omega)] at h
  have h1 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 4).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((4 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢; exact h.symm

/-- Repaired generalized harmonic formula for $B_{2m-6}^{(2m+1)}(m)$ ($m \ge 3$) using
$H_{m-1}^{(2)}$ and $H_{m-1}^{(4)}$. -/
theorem higherOrderBernoulli_odd_order_sub_six_eval {m : ℕ} (hm : 3 ≤ m) :
    (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 6)).eval (m : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (m + 1) * ((6 : ℕ).factorial : ℝ) * ((2 * m - 6).factorial : ℝ) /
          (2 * ((2 * m).factorial : ℝ)) *
        ((m - 1).factorial : ℝ) ^ 2 *
        (Harmonic.genHarmonic (m - 1) 2 ^ 2 - Harmonic.genHarmonic (m - 1) 4) := by
  have h := congrArg (Rat.cast (K := ℝ))
    (binomLinCoeffD_two_mul_eq_higherOrderBernoulli (m := m) (k := 3) hm)
  simp only [show 2 * 3 = 6 from rfl, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat] at h
  rw [binomLinCoeffD_six (by omega)] at h
  have h1 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m - 6).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6 : ((6 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢; linear_combination -h

private lemma genHarmonic_three_two_and_four :
    Harmonic.genHarmonic 3 2 = 49 / 36 ∧ Harmonic.genHarmonic 3 4 = 1393 / 1296 := by
  have h2 : (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) := by norm_num
  have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
  constructor
  · rw [h2, genHarmonic_succ_even, genHarmonic_succ_even, genHarmonic_succ_even,
      Harmonic.genHarmonic_zero_left]; norm_num
  · rw [h4, genHarmonic_succ_even, genHarmonic_succ_even, genHarmonic_succ_even,
      Harmonic.genHarmonic_zero_left]; norm_num

/-- Counterexample at $m = 3$ showing that $B_0^{(7)}(3) = 1$, whereas replacing $H_{m-1}^{(2)}$
and $H_{m-1}^{(4)}$ by $H_m^{(2)}$ and $H_m^{(4)}$ yields $14/9 \neq 1$. -/
theorem higherOrderBernoulli_odd_six_printed_counterexample :
    (((Polynomial.higherOrderBernoulli 7 0).eval (3 : ℚ) : ℚ) : ℝ) = 1 ∧
      (-1 : ℝ) ^ (3 + 1) * ((6 : ℕ).factorial : ℝ) * ((2 * 3 - 6).factorial : ℝ) /
          (2 * ((2 * 3).factorial : ℝ)) * (((3 - 1 : ℕ).factorial : ℝ) ^ 2) *
          (Harmonic.genHarmonic 3 2 ^ 2 - Harmonic.genHarmonic 3 4) = 14 / 9 ∧
      (((Polynomial.higherOrderBernoulli 7 0).eval (3 : ℚ) : ℚ) : ℝ) ≠
        (-1 : ℝ) ^ (3 + 1) * ((6 : ℕ).factorial : ℝ) * ((2 * 3 - 6).factorial : ℝ) /
          (2 * ((2 * 3).factorial : ℝ)) * (((3 - 1 : ℕ).factorial : ℝ) ^ 2) *
          (Harmonic.genHarmonic 3 2 ^ 2 - Harmonic.genHarmonic 3 4) := by
  have hlhs : (((Polynomial.higherOrderBernoulli 7 0).eval (3 : ℚ) : ℚ) : ℝ) = 1 := by simp
  rcases genHarmonic_three_two_and_four with ⟨hH2, hH4⟩
  refine (fun hrhs ↦ ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩) ?_
  rw [hH2, hH4]
  simp only [Nat.sub_self, Nat.factorial_zero, show 2 * 3 = 6 from rfl,
    show 3 - 1 = 2 from rfl, show (2 : ℕ).factorial = 2 from rfl]; norm_num

/-- Counterexample at $m = 3$ showing that $d_6^{(3)} = 2$, whereas the intermediate display
$(-1)^{m+1} \cdot 2\,((m-1)!)^2 ((H_m^{(2)})^2 - H_m^{(4)})$ evaluates to $56/9 \neq 2$. -/
theorem binomLinCoeffD_six_printed_counterexample :
    (binomLinCoeffD 3 6 : ℝ) = 2 ∧
      (-1 : ℝ) ^ (3 + 1) * 2 * (((3 - 1 : ℕ).factorial : ℝ) ^ 2) *
          (Harmonic.genHarmonic 3 2 ^ 2 - Harmonic.genHarmonic 3 4) = 56 / 9 ∧
      (binomLinCoeffD 3 6 : ℝ) ≠
        (-1 : ℝ) ^ (3 + 1) * 2 * (((3 - 1 : ℕ).factorial : ℝ) ^ 2) *
          (Harmonic.genHarmonic 3 2 ^ 2 - Harmonic.genHarmonic 3 4) := by
  have hlhs : (binomLinCoeffD 3 6 : ℝ) = 2 := by
    rw [binomLinCoeffD_succ_two_mul_add_two 2 2, binomLinCoeffC_top 2]; norm_num
  rcases genHarmonic_three_two_and_four with ⟨hH2, hH4⟩
  refine (fun hrhs ↦ ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩) ?_
  rw [hH2, hH4]; simp only [show 3 - 1 = 2 from rfl, show (2 : ℕ).factorial = 2 from rfl]; norm_num

end Papers.arxiv_2102_08676
