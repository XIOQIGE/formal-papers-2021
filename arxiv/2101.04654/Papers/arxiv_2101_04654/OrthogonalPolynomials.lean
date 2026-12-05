module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.ImprovementA
public import Papers.arxiv_2101_04654.ImprovementB
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Orthogonal Polynomial Specializations for $g(n) = n$

Formalization of Section 3.3 (and the corresponding Introduction equations) of Heim and Neuhauser
(`arXiv:2101.04654`), identifying $P_n^{\mathrm{id}}(x)$ and $Q_n^{\mathrm{id}}(x)$ with
generalized Laguerre polynomials `Polynomial.genLaguerre K 1 (n - 1)` ($L_{n-1}^{(1)}(-x)$) and
Chebyshev polynomials of the second kind $U_{n-1}(x/2 + 1)$, evaluating $G_1(T)$, $G_2(T)$, and
Table 3 for $g = \mathrm{id}$, and deriving zero-free regions, real sign laws, and growth
inequalities for $L_n^{(1)}(x)$.

## Main declarations

* `eval_genLaguerre`: pointwise evaluation formula for `Polynomial.genLaguerre` (reusing the
  canonical carrier and bridges `Polynomial.genLaguerre_zero_param` and
  `Polynomial.genLaguerre_natCast_eq_laguerrePolynomial` from
  `PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`).
* `chebyshevU_eval_cos`, `chebyshevU_eq_of_eval_cos`, `chebyshevU_powerSeries_mul`,
  `chebyshevU_hasSum_of_real_lt_one`, `chebyshevU_real_hasSum_of_abs_lt_one`,
  `chebyshevU_tsum_complex_counterexample`: trigonometric characterization, formal generating
  series, analytic convergence for real $|x| < 1$ and $|q| < 1$, and complex edge-case failure.
* `pPoly_idSeq`, `eval_pPoly_idSeq`, `pPoly_idSeq_intro_counterexample`, `qPoly_idSeq`,
  `eval_qPoly_idSeq`: explicit orthogonal-polynomial formulas for $P_n^{\mathrm{id}}$ and
  $Q_n^{\mathrm{id}}$.
* `gOneSeries_idSeq`, `gOneRadius_idSeq`, `gTwoSeries_idSeq`, `gTwoRadius_idSeq`,
  `idSeq_table3_values`: growth series evaluations, convergence radii, and Table 3 constants for
  $g(n) = n$.
* `eval_genLaguerre_one_ne_zero`, `eval_genLaguerre_one_real_sign`,
  `eval_genLaguerre_one_real_pos_of_nonpos`, `eval_genLaguerre_one_real_pos`,
  `norm_eval_genLaguerre_one_bounds`, `norm_eval_genLaguerre_one_bounds'`,
  `genLaguerre_one_printed_bounds_counterexample`: applications of Improvement B to
  $L_n^{(1)}(x)$ and disproof of the printed $|x + 2n|$ bounds.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Introduction (L257, L261): `pPoly_idSeq_intro_counterexample`, `qPoly_idSeq`.
  * Section 3.3 (L773–793): `eval_genLaguerre`, `chebyshevU_eval_cos`,
    `chebyshevU_eq_of_eval_cos`, `chebyshevU_powerSeries_mul`, `chebyshevU_hasSum_of_real_lt_one`,
    `chebyshevU_tsum_complex_counterexample`.
  * Section 3.3, Eq (`eq:tschebyscheff`) and L784–806: `pPoly_idSeq`, `eval_pPoly_idSeq`,
    `qPoly_idSeq`, `eval_qPoly_idSeq`.
  * Section 3.3, Table 3 and L808–836: `gOneSeries_idSeq`, `gOneRadius_idSeq`,
    `gTwoSeries_idSeq`, `gTwoRadius_idSeq`, `idSeq_table3_values`.
  * Section 3.3 (L842–847): `eval_genLaguerre_one_ne_zero`,
    `eval_genLaguerre_one_real_sign`, `eval_genLaguerre_one_real_pos`,
    `norm_eval_genLaguerre_one_bounds`, `norm_eval_genLaguerre_one_bounds'`,
    `genLaguerre_one_printed_bounds_counterexample`.

## Formalization notes

* Introduction (L257) writes $P_n^{\mathrm{id}}(x) = x L_{n-1}^{(1)}(-x)$, omitting the $1/n$
  factor included in Section 3.3 (L786); witnessed at $n = 2, x = 1$ by
  `pPoly_idSeq_intro_counterexample`.
* Section 3.3 (L792) states $\sum_{n=0}^\infty U_n(x) q^n = (1 - 2xq + q^2)^{-1}$ for
  $|x|, |q| < 1$ without specifying $x \in \mathbb{R}$; over $\mathbb{C}$,
  `chebyshevU_tsum_complex_counterexample` exhibits $x = -3i/4$ and $q = i/2$ with
  $\|x\|, \|q\| < 1$ where the denominator vanishes and the series diverges.
* Section 3.3 (L843–847) prints $|x + 2n|$ instead of $|x - 2n|$ in the two-sided estimates for
  $n |L_n^{(1)}(x)|$ when $|x| > (20/3)n$; disproved at $n = 1, x = \pm 10$ by
  `genLaguerre_one_printed_bounds_counterexample` and repaired in
  `norm_eval_genLaguerre_one_bounds`.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

section AssocLaguerre

/-- Evaluation formula for `Polynomial.genLaguerre K α n` (Section 3.3, L774):
$L_n^{(\alpha)}(x) = \sum_{k=0}^n \binom{n+\alpha}{n-k} \frac{(-x)^k}{k!}$. -/
theorem eval_genLaguerre {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) (x : K) :
    (Polynomial.genLaguerre K α n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose ((n : K) + α) (n - k) * (-x) ^ k / (k.factorial : K) := by
  rw [Polynomial.genLaguerre_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, add_comm α (n : K)]
  rw [div_mul_eq_mul_div, mul_comm ((-1 : K) ^ k), mul_assoc, ← mul_pow, neg_one_mul]

end AssocLaguerre

section ChebyshevU

/-- Trigonometric formula for Chebyshev polynomials of the second kind on `(0, π)`:
`U_n(cos t) = sin((n + 1)t) / sin t`. -/
theorem chebyshevU_eval_cos {n : ℕ} {t : ℝ} (ht₀ : 0 < t) (htπ : t < Real.pi) :
    (Polynomial.Chebyshev.U ℝ n).eval (Real.cos t) =
      Real.sin ((n + 1 : ℕ) * t) / Real.sin t := by
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht₀ htπ).ne'
  have h := Polynomial.Chebyshev.U_real_cos (θ := t) (n := (n : ℤ))
  push_cast at h
  exact eq_div_of_mul_eq hsin (by simp [Nat.cast_add, Nat.cast_one, h])

/-- Unique characterization of `Polynomial.Chebyshev.U ℝ n` by its values on `cos '' (0, π)`. -/
theorem chebyshevU_eq_of_eval_cos {n : ℕ} {P : ℝ[X]}
    (hP : ∀ t ∈ Set.Ioo 0 Real.pi,
      P.eval (Real.cos t) = Real.sin ((n + 1 : ℕ) * t) / Real.sin t) :
    P = Polynomial.Chebyshev.U ℝ n := by
  refine Polynomial.eq_of_infinite_eval_eq P (Polynomial.Chebyshev.U ℝ n) ?_
  have hinf : (Real.cos '' Set.Ioo 0 Real.pi).Infinite :=
    (Set.Ioo_infinite Real.pi_pos).image
      (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)
  refine hinf.mono ?_
  rintro x ⟨t, ht, rfl⟩
  change P.eval (Real.cos t) = (Polynomial.Chebyshev.U ℝ n).eval (Real.cos t)
  rw [hP t ht, chebyshevU_eval_cos ht.1 ht.2]

/-- Formal generating series of Chebyshev polynomials of the second kind over any commutative
ring `R`: `(\sum_{n=0}^\infty U_n(x) q^n)(1 - 2 x q + q^2) = 1`. -/
theorem chebyshevU_powerSeries_mul (R : Type*) [CommRing R] (x : R) :
    (PowerSeries.mk fun n ↦ (Polynomial.Chebyshev.U R n).eval x) *
        (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) =
      1 := by
  let U_ser : PowerSeries R := PowerSeries.mk fun n ↦ (Polynomial.Chebyshev.U R n).eval x
  have hdecomp :
      U_ser * (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) =
        U_ser - PowerSeries.C (2 * x) * (PowerSeries.X * U_ser) + PowerSeries.X ^ 2 * U_ser := by
    ring
  change U_ser * (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) = 1
  rw [hdecomp]
  ext n
  match n with
  | 0 =>
    simp [U_ser, pow_two]
  | 1 =>
    simp [U_ser, pow_two, mul_assoc, Polynomial.Chebyshev.U_one]
  | m + 2 =>
    have hrec :
        (Polynomial.Chebyshev.U R ((m + 2 : ℕ) : ℤ)).eval x =
          2 * x * (Polynomial.Chebyshev.U R ((m + 1 : ℕ) : ℤ)).eval x -
            (Polynomial.Chebyshev.U R (m : ℤ)).eval x := by
      have hU := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R (m : ℤ))
      have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have h2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
      rw [h1, h2, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X] at hU
      exact hU
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      pow_two, mul_assoc, PowerSeries.coeff_one, ite_eq_right (by omega : m + 2 ≠ 0)]
    simp only [U_ser, PowerSeries.coeff_mk]
    rw [hrec]
    ring

/-- Analytic generating series for Chebyshev polynomials of the second kind for real `|x| < 1`
and complex `‖q‖ < 1`: `1 - 2 x q + q^2 ≠ 0` and
`\sum_{n=0}^\infty U_n(x) q^n = (1 - 2 x q + q^2)^{-1}`. -/
theorem chebyshevU_hasSum_of_real_lt_one {x : ℝ} (hx : |x| < 1) {q : ℂ} (hq : ‖q‖ < 1) :
    1 - 2 * (x : ℂ) * q + q ^ 2 ≠ 0 ∧
      HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval x : ℝ) : ℂ) * q ^ n)
        (1 / (1 - 2 * (x : ℂ) * q + q ^ 2)) := by
  have hx1 : -1 < x := (abs_lt.mp hx).1
  have hx2 : x < 1 := (abs_lt.mp hx).2
  set t : ℝ := Real.arccos x
  have ht₀ : 0 < t := Real.arccos_pos.mpr hx2
  have htπ : t < Real.pi := Real.arccos_lt_pi.mpr hx1
  have hcos : Real.cos t = x := Real.cos_arccos hx1.le hx2.le
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht₀ htπ
  let w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let wInv : ℂ := Complex.exp ((-(t : ℝ) : ℂ) * Complex.I)
  have hww : w * wInv = 1 := by
    dsimp [w, wInv]
    rw [← Complex.exp_add]
    simp
  have hw_add : w + wInv = 2 * (x : ℂ) := by
    dsimp [w, wInv]
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, hcos]
    ring
  have hw_sub : w - wInv = 2 * Complex.I * (Real.sin t : ℂ) := by
    dsimp [w, wInv]
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  have hw_sub_ne : w - wInv ≠ 0 := by
    rw [hw_sub]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  have hden_fac : 1 - 2 * (x : ℂ) * q + q ^ 2 = (1 - w * q) * (1 - wInv * q) := by
    linear_combination q * hw_add - q ^ 2 * hww
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    exact Complex.norm_exp_ofReal_mul_I t
  have hwInv_norm : ‖wInv‖ = 1 := by
    dsimp [wInv]
    simpa using Complex.norm_exp_ofReal_mul_I (-t)
  have hnorm1 : ‖w * q‖ < 1 := by
    rw [norm_mul, hw_norm, one_mul]
    exact hq
  have hnorm2 : ‖wInv * q‖ < 1 := by
    rw [norm_mul, hwInv_norm, one_mul]
    exact hq
  have h1wq : 1 - w * q ≠ 0 := by
    intro h0
    have h1 : w * q = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm1
    exact lt_irrefl _ hnorm1
  have h1wIq : 1 - wInv * q ≠ 0 := by
    intro h0
    have h1 : wInv * q = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm2
    exact lt_irrefl _ hnorm2
  have hden_ne : 1 - 2 * (x : ℂ) * q + q ^ 2 ≠ 0 := by
    rw [hden_fac]
    exact mul_ne_zero h1wq h1wIq
  refine ⟨hden_ne, ?_⟩
  have hs1 := (hasSum_geometric_of_norm_lt_one hnorm1).mul_left w
  have hs2 := (hasSum_geometric_of_norm_lt_one hnorm2).mul_left wInv
  have hs_diff := (hs1.sub hs2).mul_left (w - wInv)⁻¹
  have hterm :
      (fun n : ℕ ↦ (w - wInv)⁻¹ * (w * (w * q) ^ n - wInv * (wInv * q) ^ n)) =
        fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval x : ℝ) : ℂ) * q ^ n := by
    ext n
    have hpow_w : w ^ (n + 1) = Complex.exp ((((n + 1 : ℕ) * t : ℝ) : ℂ) * Complex.I) := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpow_wInv :
        wInv ^ (n + 1) = Complex.exp (((-((n + 1 : ℕ) * t) : ℝ) : ℂ) * Complex.I) := by
      dsimp [wInv]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hnum_pow : w ^ (n + 1) - wInv ^ (n + 1) =
        2 * Complex.I * (Real.sin ((n + 1 : ℕ) * t) : ℂ) := by
      rw [hpow_w, hpow_wInv, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
      ring
    have hU : (((Polynomial.Chebyshev.U ℝ n).eval x : ℝ) : ℂ) =
        (Real.sin ((n + 1 : ℕ) * t) : ℂ) / (Real.sin t : ℂ) := by
      rw [← hcos, chebyshevU_eval_cos ht₀ htπ]
      push_cast
      rfl
    rw [hU]
    calc
      (w - wInv)⁻¹ * (w * (w * q) ^ n - wInv * (wInv * q) ^ n)
          = ((w ^ (n + 1) - wInv ^ (n + 1)) / (w - wInv)) * q ^ n := by
        rw [mul_pow, mul_pow]
        ring
      _ = ((2 * Complex.I * (Real.sin ((n + 1 : ℕ) * t) : ℂ)) /
            (2 * Complex.I * (Real.sin t : ℂ))) * q ^ n := by
        rw [hnum_pow, hw_sub]
      _ = ((Real.sin ((n + 1 : ℕ) * t) : ℂ) / (Real.sin t : ℂ)) * q ^ n := by
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        rw [mul_div_mul_left _ _ h2I]
  have hlimit :
      (w - wInv)⁻¹ * (w * (1 - w * q)⁻¹ - wInv * (1 - wInv * q)⁻¹) =
        1 / (1 - 2 * (x : ℂ) * q + q ^ 2) := by
    have hnum : w * (1 - wInv * q) - wInv * (1 - w * q) = w - wInv := by ring
    have hdiff_lim :
        w * (1 - w * q)⁻¹ - wInv * (1 - wInv * q)⁻¹ =
          (w - wInv) / (1 - 2 * (x : ℂ) * q + q ^ 2) := by
      rw [← one_div, ← one_div, mul_one_div, mul_one_div, div_sub_div _ _ h1wq h1wIq,
        mul_comm (1 - w * q) wInv, hnum, hden_fac]
    rw [hdiff_lim, inv_mul_eq_div, div_div, mul_comm (1 - 2 * (x : ℂ) * q + q ^ 2), ← div_div,
      div_self hw_sub_ne]
  rwa [hterm, hlimit] at hs_diff

/-- Real specialization of `chebyshevU_hasSum_of_real_lt_one` for `|x| < 1` and `|q| < 1`. -/
theorem chebyshevU_real_hasSum_of_abs_lt_one {x q : ℝ} (hx : |x| < 1) (hq : |q| < 1) :
    1 - 2 * x * q + q ^ 2 ≠ 0 ∧
      HasSum (fun n : ℕ ↦ (Polynomial.Chebyshev.U ℝ n).eval x * q ^ n)
        (1 / (1 - 2 * x * q + q ^ 2)) := by
  have hqℂ : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  obtain ⟨hdenℂ, hsumℂ⟩ := chebyshevU_hasSum_of_real_lt_one hx hqℂ
  refine ⟨?_, ?_⟩
  · intro h0
    apply hdenℂ
    exact_mod_cast h0
  · have hsum_re := Complex.reCLM.hasSum hsumℂ
    simp only [Complex.reCLM_apply] at hsum_re
    have hfun :
        (fun n : ℕ ↦ ((((Polynomial.Chebyshev.U ℝ n).eval x : ℝ) : ℂ) * (q : ℂ) ^ n).re) =
          fun n : ℕ ↦ (Polynomial.Chebyshev.U ℝ n).eval x * q ^ n := by
      ext n
      norm_cast
    have hlim : (1 / (1 - 2 * (x : ℂ) * (q : ℂ) + (q : ℂ) ^ 2)).re =
        1 / (1 - 2 * x * q + q ^ 2) := by
      norm_cast
    rwa [hfun, hlim] at hsum_re

private lemma chebyshevU_complex_counterexample_term (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ n).eval (-(3 / 4 : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * Complex.I) ^ n =
      (4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, eval_one, pow_zero, mul_one]
      norm_num
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, pow_one]
      calc
        2 * (-(3 / 4 : ℂ) * Complex.I) * ((1 / 2 : ℂ) * Complex.I)
            = -(3 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
        _ = 3 / 4 := by rw [Complex.I_mul_I]; norm_num
        _ = (4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) := by norm_num
    | m + 2 =>
      let x : ℂ := -(3 / 4 : ℂ) * Complex.I
      let q : ℂ := (1 / 2 : ℂ) * Complex.I
      have hrec :
          (Polynomial.Chebyshev.U ℂ (m + 2 : ℕ)).eval x =
            2 * x * (Polynomial.Chebyshev.U ℂ (m + 1 : ℕ)).eval x -
              (Polynomial.Chebyshev.U ℂ m).eval x := by
        have hU := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℂ (m : ℤ))
        have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
        have h2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
        rw [h1, h2, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X] at hU
        exact hU
      have h2xq : 2 * x * q = (3 / 4 : ℂ) := by
        dsimp [x, q]
        calc
          2 * (-(3 / 4 : ℂ) * Complex.I) * ((1 / 2 : ℂ) * Complex.I)
              = -(3 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
          _ = 3 / 4 := by rw [Complex.I_mul_I]; norm_num
      have hq2 : q ^ 2 = -(1 / 4 : ℂ) := by
        dsimp [q]
        calc
          ((1 / 2 : ℂ) * Complex.I) ^ 2 = (1 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; norm_num
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      change (Polynomial.Chebyshev.U ℂ (m + 2 : ℕ)).eval x * q ^ (m + 2) =
        (4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) ^ (m + 2)
      calc
        (Polynomial.Chebyshev.U ℂ (m + 2 : ℕ)).eval x * q ^ (m + 2)
            = (2 * x * q) * ((Polynomial.Chebyshev.U ℂ (m + 1 : ℕ)).eval x * q ^ (m + 1)) -
                q ^ 2 * ((Polynomial.Chebyshev.U ℂ m).eval x * q ^ m) := by
          rw [hrec]
          ring
        _ = (3 / 4 : ℂ) * ((4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) ^ (m + 1)) -
              (-(1 / 4 : ℂ)) * ((4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) ^ m) := by
          rw [h2xq, hq2, ih1, ih0]
        _ = (4 / 5 : ℂ) + (1 / 5 : ℂ) * (-1 / 4 : ℂ) ^ (m + 2) := by
          rw [pow_succ, pow_succ]
          ring

/-- Complex edge-case counterexample showing that L792 (`|x|, |q| < 1`) fails over `ℂ` without the
real restriction `x ∈ ℝ`: at `x = -(3 / 4) * I` and `q = (1 / 2) * I`, both norms are `< 1`, yet
`1 - 2 x q + q^2 = 0` and the Chebyshev series diverges (its terms converge to `4 / 5 ≠ 0`). -/
theorem chebyshevU_tsum_complex_counterexample :
    ‖-(3 / 4 : ℂ) * Complex.I‖ < 1 ∧
      ‖(1 / 2 : ℂ) * Complex.I‖ < 1 ∧
      1 - 2 * (-(3 / 4 : ℂ) * Complex.I) * ((1 / 2 : ℂ) * Complex.I) +
          ((1 / 2 : ℂ) * Complex.I) ^ 2 = 0 ∧
      ¬ Summable fun n : ℕ ↦
        (Polynomial.Chebyshev.U ℂ n).eval (-(3 / 4 : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) * Complex.I) ^ n := by
  have hx : ‖-(3 / 4 : ℂ) * Complex.I‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    norm_num
  have hq : ‖(1 / 2 : ℂ) * Complex.I‖ < 1 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  refine ⟨hx, hq, ?_, ?_⟩
  · calc
      1 - 2 * (-(3 / 4 : ℂ) * Complex.I) * ((1 / 2 : ℂ) * Complex.I) +
            ((1 / 2 : ℂ) * Complex.I) ^ 2
          = 1 + (Complex.I * Complex.I) := by ring
      _ = 1 + (-1) := by rw [Complex.I_mul_I]
      _ = 0 := by ring
  · intro hs
    have ht0 := hs.tendsto_atTop_zero
    have hnorm : ‖(-1 / 4 : ℂ)‖ < 1 := by norm_num
    have ht_pow : Filter.Tendsto (fun n : ℕ ↦ (-1 / 4 : ℂ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have ht_lim :
        Filter.Tendsto
          (fun n : ℕ ↦ (Polynomial.Chebyshev.U ℂ n).eval (-(3 / 4 : ℂ) * Complex.I) *
            ((1 / 2 : ℂ) * Complex.I) ^ n)
          Filter.atTop (nhds (4 / 5 : ℂ)) := by
      simp_rw [chebyshevU_complex_counterexample_term]
      simpa using (tendsto_const_nhds.add (ht_pow.const_mul (1 / 5 : ℂ)))
    have heq := tendsto_nhds_unique ht_lim ht0
    norm_num at heq

end ChebyshevU

section ExplicitFormulas

private lemma one_sub_X_mul_mk_one {K : Type*} [CommRing K] :
    (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : K)) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

private lemma X_mul_mk_one_sq {K : Type*} [CommRing K] :
    PowerSeries.X * (PowerSeries.mk (fun _ ↦ (1 : K))) ^ 2 =
      PowerSeries.mk fun n ↦ if n = 0 then (0 : K) else (n : K) := by
  let S : PowerSeries K := PowerSeries.mk fun _ ↦ (1 : K)
  change PowerSeries.X * S ^ 2 = PowerSeries.mk fun n ↦ if n = 0 then (0 : K) else (n : K)
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ S.coeff i * S.coeff j)]
    simp [S, PowerSeries.coeff_mk, Finset.sum_const, Finset.card_range]

private lemma one_sub_X_sq_mul_mk_nat {R : Type*} [CommRing R] :
    (1 - PowerSeries.X) ^ 2 * PowerSeries.mk (fun n : ℕ ↦ if n = 0 then (0 : R) else (n : R)) =
      PowerSeries.X := by
  let G : PowerSeries R := PowerSeries.mk fun n : ℕ ↦ if n = 0 then (0 : R) else (n : R)
  have hsq : (1 - PowerSeries.X) ^ 2 * G =
      G - 2 * (PowerSeries.X * G) + PowerSeries.X ^ 2 * G := by
    ring
  change (1 - PowerSeries.X) ^ 2 * G = PowerSeries.X
  rw [hsq]
  ext n
  match n with
  | 0 => simp [G, pow_two]
  | 1 => simp [G, pow_two, mul_assoc]
  | m + 2 =>
    simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      pow_two, mul_assoc, PowerSeries.coeff_mk, G, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, one_ne_zero, PowerSeries.coeff_X,
      ite_eq_right (by omega : m + 2 ≠ 1)]
    by_cases hm : m = 0
    · subst hm
      norm_num
    · simp only [hm, ↓reduceIte]
      push_cast
      ring

/-- Explicit associated Laguerre formula for $P_n^{\mathrm{id}}$ (`n ≥ 1`):
$P_n^{\mathrm{id}}(X) = \frac{1}{n} X L_{n-1}^{(1)}(-X)$. -/
theorem pPoly_idSeq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    pPoly (idSeq K) n =
      C (n : K)⁻¹ * X * (Polynomial.genLaguerre K (1 : K) (n - 1)).comp (-X) := by
  have h_eval : ∀ z : K,
      (pPoly (idSeq K) n).eval z =
        (C (n : K)⁻¹ * X * (Polynomial.genLaguerre K (1 : K) (n - 1)).comp (-X)).eval z := by
    intro z
    let a : ℕ → K := fun m ↦
      if m = 0 then 1 else (m : K)⁻¹ * z * (Polynomial.genLaguerre K (1 : K) (m - 1)).eval (-z)
    let F : PowerSeries K := PowerSeries.mk a
    have ha_mul : ∀ m : ℕ,
        (m : K) * a m =
          ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℕ) : K) * z ^ (k + 1) / (k.factorial : K) := by
      intro m
      cases m with
      | zero => simp [a]
      | succ r =>
        have hr1 : (r + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_genLaguerre,
          neg_neg, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr1, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : r - k ≤ r + 1 := (Nat.sub_le r k).trans (Nat.le_succ r)
        have hk_lt : k < r + 1 := Finset.mem_range.mp hk
        have hsub : r + 1 - (r - k) = k + 1 := by omega
        have hcast : ((r : K) + 1) = ((r + 1 : ℕ) : K) := by push_cast; ring
        rw [hcast, Ring.choose_natCast, ← Nat.choose_symm hk_le, hsub]
        ring
    have ha_mul_range : ∀ m N : ℕ, m ≤ N →
        (m : K) * a m =
          ∑ k ∈ Finset.range N, ((m.choose (k + 1) : ℕ) : K) * z ^ (k + 1) / (k.factorial : K) := by
      intro m N hmN
      rw [ha_mul m, ← Finset.sum_subset (Finset.range_mono hmN)]
      intro k _ hkm
      have hk_ge : m ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hkm)
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hode_1mX : (1 - PowerSeries.X) ^ 2 * PowerSeries.derivative F = PowerSeries.C z * F := by
      have hsq :
          (1 - PowerSeries.X) ^ 2 * PowerSeries.derivative F =
            PowerSeries.derivative F - 2 * (PowerSeries.X * PowerSeries.derivative F) +
              PowerSeries.X ^ 2 * PowerSeries.derivative F := by
        ring
      rw [hsq]
      ext m
      cases m with
      | zero =>
        simp only [map_add, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul,
          pow_two, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, F]
        simp [a]
      | succ r =>
        simp only [map_add, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_ofNat_mul,
          PowerSeries.coeff_succ_X_mul, pow_two, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, F]
        have h0' : PowerSeries.coeff r (PowerSeries.X * PowerSeries.derivative F) =
            (r : K) * a r := by
          cases r with
          | zero => simp
          | succ r' =>
            rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
            simp only [PowerSeries.coeff_mk, F]
            push_cast
            ring
        rw [h0']
        have h_term1 : a (r + 1 + 1) * (((r + 1 : ℕ) : K) + 1) = ((r + 2 : ℕ) : K) * a (r + 2) := by
          rw [mul_comm, show r + 1 + 1 = r + 2 by rfl]
          push_cast
          ring
        have h_term2 : a (r + 1) * ((r : K) + 1) = ((r + 1 : ℕ) : K) * a (r + 1) := by
          rw [mul_comm]
          push_cast
          ring
        rw [h_term1, h_term2, ha_mul_range (r + 2) (r + 2) le_rfl,
          ha_mul_range (r + 1) (r + 2) (by omega), ha_mul_range r (r + 2) (by omega)]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          Finset.sum_range_succ']
        have hk0 :
            (((r + 2).choose 1 : ℕ) : K) * z ^ (0 + 1) / ((0).factorial : K) -
                2 * ((((r + 1).choose 1 : ℕ) : K) * z ^ (0 + 1) / ((0).factorial : K)) +
              ((r.choose 1 : ℕ) : K) * z ^ (0 + 1) / ((0).factorial : K) = 0 := by
          simp only [Nat.choose_one_right, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
            pow_one]
          push_cast
          ring
        rw [hk0, add_zero]
        have hz_a : z * a (r + 1) =
            ∑ k ∈ Finset.range (r + 1),
              ((r.choose k : ℕ) : K) * z ^ (k + 2) / (((k + 1).factorial : ℕ) : K) := by
          have hr1 : (r + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
          have h_sum := ha_mul (r + 1)
          have hz_eq : z * a (r + 1) =
              (z / ((r + 1 : ℕ) : K)) * (((r + 1 : ℕ) : K) * a (r + 1)) := by
            field_simp [hr1]
          rw [hz_eq, h_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hchoose : ((r + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) =
              ((r + 1 : ℕ) : K) * (r.choose k : K) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq r k).symm
          rw [Nat.factorial_succ, Nat.cast_mul, pow_add, pow_succ]
          have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp [hr1, hkf, hk1]
          linear_combination z ^ (k + 1 + 1) * hchoose
        rw [hz_a]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpas1 : ((r + 2).choose (k + 2) : K) =
            ((r + 1).choose (k + 1) : K) + ((r + 1).choose (k + 2) : K) := by
          exact_mod_cast Nat.choose_succ_succ (r + 1) (k + 1)
        have hpas2 : ((r + 1).choose (k + 2) : K) =
            (r.choose (k + 1) : K) + (r.choose (k + 2) : K) := by
          exact_mod_cast Nat.choose_succ_succ r (k + 1)
        have hpas3 : ((r + 1).choose (k + 1) : K) =
            (r.choose k : K) + (r.choose (k + 1) : K) := by
          exact_mod_cast Nat.choose_succ_succ r k
        have hcomb : ((r + 2).choose (k + 2) : K) - 2 * ((r + 1).choose (k + 2) : K) +
            (r.choose (k + 2) : K) = (r.choose k : K) := by
          linear_combination hpas1 - hpas2 + hpas3
        have hmul_div :
            (((r + 2).choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K)) -
                2 * (((r + 1).choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K)) +
              ((r.choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K)) =
            (r.choose k : K) * z ^ (k + 2) / ((k + 1).factorial : K) := by
          calc
            (((r + 2).choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K)) -
                2 * (((r + 1).choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K)) +
              ((r.choose (k + 2) : K) * z ^ (k + 2) / ((k + 1).factorial : K))
                = ((((r + 2).choose (k + 2) : K) - 2 * ((r + 1).choose (k + 2) : K) +
                    (r.choose (k + 2) : K)) * z ^ (k + 2)) / ((k + 1).factorial : K) := by ring
            _ = (r.choose k : K) * z ^ (k + 2) / ((k + 1).factorial : K) := by rw [hcomb]
        simpa [add_assoc] using hmul_div
    let S : PowerSeries K := PowerSeries.mk fun _ ↦ (1 : K)
    have hode :
        PowerSeries.X * PowerSeries.derivative F =
          (PowerSeries.C z * PowerSeries.mk fun m ↦ if m = 0 then 0 else idSeq K m) * F := by
      have hmul := congrArg (PowerSeries.X * S ^ 2 * ·) hode_1mX
      have hlhs :
          (PowerSeries.X * S ^ 2) * ((1 - PowerSeries.X) ^ 2 * PowerSeries.derivative F) =
            PowerSeries.X * PowerSeries.derivative F := by
        calc
          (PowerSeries.X * S ^ 2) * ((1 - PowerSeries.X) ^ 2 * PowerSeries.derivative F)
              = PowerSeries.X * (((1 - PowerSeries.X) * S) ^ 2 * PowerSeries.derivative F) := by
            ring
          _ = PowerSeries.X * (1 ^ 2 * PowerSeries.derivative F) := by
            rw [one_sub_X_mul_mk_one]
          _ = PowerSeries.X * PowerSeries.derivative F := by ring
      have hrhs :
          (PowerSeries.X * S ^ 2) * (PowerSeries.C z * F) =
            (PowerSeries.C z * PowerSeries.mk fun m ↦ if m = 0 then 0 else idSeq K m) * F := by
        calc
          (PowerSeries.X * S ^ 2) * (PowerSeries.C z * F)
              = (PowerSeries.C z * (PowerSeries.X * S ^ 2)) * F := by ring
          _ = (PowerSeries.C z * PowerSeries.mk fun m ↦ if m = 0 then 0 else idSeq K m) * F := by
            rw [X_mul_mk_one_sq]
            simp [idSeq_apply]
      rw [← hlhs, ← hrhs]
      exact hmul
    have hFc : PowerSeries.constantCoeff F = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [F, a]
    have hcoeff := coeff_eq_eval_pPoly_of_X_mul_derivative (idSeq K) z hFc hode n
    have hn0 : n ≠ 0 := by omega
    simp only [F, PowerSeries.coeff_mk, a, hn0, ↓reduceIte] at hcoeff
    simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg, hcoeff.symm]
  exact Polynomial.funext h_eval

/-- Evaluation form of `pPoly_idSeq`: for `1 ≤ n`,
`(pPoly (idSeq K) n).eval x = (x / n) * (Polynomial.genLaguerre K 1 (n - 1)).eval (-x)`. -/
theorem eval_pPoly_idSeq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (pPoly (idSeq K) n).eval x =
      (x / n) * (Polynomial.genLaguerre K (1 : K) (n - 1)).eval (-x) := by
  rw [pPoly_idSeq hn]
  simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg, div_eq_mul_inv]
  ring

/-- Counterexample to the missing `1 / n` factor in the Introduction (L257) formula
$P_n^{\mathrm{id}}(x) = x L_{n-1}^{(1)}(-x)$: at `n = 2` and `x = 1`, `P_2^{\mathrm{id}}(1) = 3 / 2`
whereas `1 * L_1^{(1)}(-1) = 3`. -/
theorem pPoly_idSeq_intro_counterexample :
    (pPoly (idSeq ℚ) 2).eval 1 ≠ 1 * (Polynomial.genLaguerre ℚ (1 : ℚ) 1).eval (-1) := by
  have hlhs : (pPoly (idSeq ℚ) 2).eval 1 = 3 / 2 := by
    rw [eval_pPoly_idSeq (by decide : 1 ≤ 2)]
    simp [Polynomial.genLaguerre_one]
    norm_num
  have hrhs : (1 : ℚ) * (Polynomial.genLaguerre ℚ (1 : ℚ) 1).eval (-1) = 3 := by
    rw [Polynomial.genLaguerre_one]
    simp
    norm_num
  rw [hlhs, hrhs]
  norm_num

private lemma map_chebyshevU_C {K : Type*} [CommRing K] (n : ℕ) :
    (Polynomial.Chebyshev.U K (n : ℤ)).map C = Polynomial.Chebyshev.U (K[X]) (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [Polynomial.Chebyshev.U_one]
    | m + 2 =>
      have hrec1 := Polynomial.Chebyshev.U_add_two K (m : ℤ)
      have hrec2 := Polynomial.Chebyshev.U_add_two (K[X]) (m : ℤ)
      have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have h2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
      rw [h1, h2] at hrec1 hrec2
      rw [hrec1, hrec2]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Explicit Chebyshev formula for $Q_n^{\mathrm{id}}$ (`n ≥ 1`) over any field `K` with
`2 ≠ 0`: $Q_n^{\mathrm{id}}(X) = X U_{n-1}(X / 2 + 1)$. -/
theorem qPoly_idSeq {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 1 ≤ n) :
    qPoly (idSeq K) n =
      X * (Polynomial.Chebyshev.U K (n - 1)).comp (C (2 : K)⁻¹ * X + 1) := by
  let Q_ser : PowerSeries (K[X]) := PowerSeries.mk fun m ↦ qPoly (idSeq K) m
  let G : PowerSeries (K[X]) := PowerSeries.mk fun m ↦ if m = 0 then (0 : K[X]) else (m : K[X])
  have hQG : Q_ser * (1 - PowerSeries.C X * G) = 1 := by
    ext m
    cases m with
    | zero => simp [Q_ser, G, PowerSeries.coeff_mul]
    | succ r =>
      have hmul : Q_ser * (1 - PowerSeries.C X * G) =
          Q_ser - PowerSeries.C X * (G * Q_ser) := by ring
      rw [hmul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ G.coeff i * Q_ser.coeff j),
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
      have hG0 : G.coeff 0 = 0 := by simp [G]
      rw [hG0, zero_mul, zero_add]
      have hico : Finset.Ico 1 (r + 2) = Finset.Icc 1 (r + 1) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hico]
      have hsum :
          X * ∑ k ∈ Finset.Icc 1 (r + 1), G.coeff k * Q_ser.coeff (r + 1 - k) =
            Q_ser.coeff (r + 1) := by
        calc
          X * ∑ k ∈ Finset.Icc 1 (r + 1), G.coeff k * Q_ser.coeff (r + 1 - k)
              = X * ∑ k ∈ Finset.Icc 1 (r + 1),
                  C (idSeq K k) * qPoly (idSeq K) (r + 1 - k) := by
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by
              have := (Finset.mem_Icc.mp hk).1
              omega
            simp [Q_ser, G, hk0, idSeq_apply]
          _ = qPoly (idSeq K) (r + 1) := (qPoly_succ (idSeq K) r).symm
          _ = Q_ser.coeff (r + 1) := by simp [Q_ser]
      rw [hsum, sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero r)]
  let xPoly : K[X] := C (2 : K)⁻¹ * X + 1
  have h2x : 2 * xPoly = X + 2 := by
    have h2K : (2 : K) ≠ 0 := NeZero.ne 2
    dsimp [xPoly]
    calc
      2 * (C (2 : K)⁻¹ * X + 1) = C (2 * (2 : K)⁻¹) * X + 2 := by
        rw [C_mul, C_ofNat]
        ring
      _ = X + 2 := by
        rw [mul_inv_cancel₀ h2K, map_one, one_mul]
  let D : PowerSeries (K[X]) :=
    1 - PowerSeries.C (2 * xPoly) * PowerSeries.X + PowerSeries.X ^ 2
  let U_ser : PowerSeries (K[X]) :=
    PowerSeries.mk fun m ↦ (Polynomial.Chebyshev.U (K[X]) m).eval xPoly
  have hUD : U_ser * D = 1 := chebyshevU_powerSeries_mul (K[X]) xPoly
  have h1D : (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.C X * G) = D := by
    calc
      (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.C X * G)
          = (1 - PowerSeries.X) ^ 2 - PowerSeries.C X * ((1 - PowerSeries.X) ^ 2 * G) := by
        ring
      _ = (1 - PowerSeries.X) ^ 2 - PowerSeries.C X * PowerSeries.X := by
        rw [one_sub_X_sq_mul_mk_nat]
      _ = 1 - PowerSeries.C (X + 2) * PowerSeries.X + PowerSeries.X ^ 2 := by
        rw [map_add, map_ofNat]
        ring
      _ = D := by rw [← h2x]
  have hQD : Q_ser * D = (1 - PowerSeries.X) ^ 2 := by
    calc
      Q_ser * D = (Q_ser * (1 - PowerSeries.C X * G)) * (1 - PowerSeries.X) ^ 2 := by
        rw [← h1D]
        ring
      _ = (1 - PowerSeries.X) ^ 2 := by rw [hQG, one_mul]
  have hQ_eq : Q_ser = 1 + PowerSeries.C X * PowerSeries.X * U_ser := by
    have h1_sub : (1 - PowerSeries.X) ^ 2 = D + PowerSeries.C X * PowerSeries.X := by
      dsimp [D]
      rw [h2x, map_add, map_ofNat]
      ring
    calc
      Q_ser = Q_ser * (D * U_ser) := by rw [mul_comm D U_ser, hUD, mul_one]
      _ = (Q_ser * D) * U_ser := by ring
      _ = (1 - PowerSeries.X) ^ 2 * U_ser := by rw [hQD]
      _ = (D + PowerSeries.C X * PowerSeries.X) * U_ser := by rw [h1_sub]
      _ = U_ser * D + PowerSeries.C X * PowerSeries.X * U_ser := by ring
      _ = 1 + PowerSeries.C X * PowerSeries.X * U_ser := by rw [hUD]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hQ_eq
  simp only [Q_ser, U_ser, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero m), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [hcoeff, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, ← map_chebyshevU_C m,
    ← Polynomial.eval₂_eq_eval_map]
  rfl

/-- Evaluation form of `qPoly_idSeq`: for `1 ≤ n` and `2 ≠ 0` in `K`,
`(qPoly (idSeq K) n).eval x = x * (Polynomial.Chebyshev.U K (n - 1)).eval (x / 2 + 1)`. -/
theorem eval_qPoly_idSeq {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (qPoly (idSeq K) n).eval x = x * (Polynomial.Chebyshev.U K (n - 1)).eval (x / 2 + 1) := by
  rw [qPoly_idSeq hn]
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_C, eval_one, div_eq_mul_inv,
    mul_comm (2 : K)⁻¹ x]

end ExplicitFormulas

section GrowthSeriesId

private lemma natCast_hasSum_geom {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * T ^ n) (1 / (1 - T) ^ 2) := by
  have hnorm : ‖T‖ < 1 := by rwa [Real.norm_of_nonneg hT₀]
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
  simpa [Nat.choose_one_right, pow_succ] using hsum

/-- Exact evaluation of $G_1(T)$ for $g = \mathrm{id}$ and `0 ≤ T < 1`:
$G_1(T) = (1 - T)^{-2} - 1$. -/
theorem gOneSeries_idSeq {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gOneSeries (idSeq ℂ) T = 1 / (1 - T) ^ 2 - 1 := by
  have hsum := natCast_hasSum_geom hT₀ hT₁
  have htsum := hsum.tsum_eq
  rw [hsum.summable.tsum_eq_zero_add] at htsum
  simp only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one] at htsum
  have hshift :
      (∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) * T ^ (k + 1)) = gOneSeries (idSeq ℂ) T := by
    rw [gOneSeries_eq_tsum_succ]
    refine tsum_congr fun k ↦ ?_
    have hnorm : ‖idSeq ℂ (k + 2)‖ = ((k + 2 : ℕ) : ℝ) := by
      rw [idSeq_apply, Complex.norm_natCast]
    rw [hnorm, show k + 1 + 1 = k + 2 by omega]
  rw [hshift] at htsum
  linarith

private lemma summable_gOneTerm_idSeq {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    Summable (gOneTerm (idSeq ℂ) T) := by
  rw [← summable_nat_add_iff 1]
  have hs := ((natCast_hasSum_geom hT₀ hT₁).summable).comp_injective Nat.succ_injective
  have hfun : (fun k : ℕ ↦ gOneTerm (idSeq ℂ) T (k + 1)) =
      fun k : ℕ ↦ ((k + 1 + 1 : ℕ) : ℝ) * T ^ (k + 1) := by
    ext k
    rw [gOneTerm_of_one_le _ _ (by omega : 1 ≤ k + 1)]
    have hnorm : ‖idSeq ℂ (k + 2)‖ = ((k + 2 : ℕ) : ℝ) := by
      rw [idSeq_apply, Complex.norm_natCast]
    rw [hnorm, show k + 1 + 1 = k + 2 by omega]
  rwa [hfun]

/-- The convergence radius of $G_1(T)$ for $g = \mathrm{id}$ is `1`. -/
theorem gOneRadius_idSeq : gOneRadius (idSeq ℂ) = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hlt : ENNReal.ofReal 1 < gOneRadius (idSeq ℂ) := by
      simpa using not_le.mp hgt
    have hs := summable_gOneTerm_of_lt_radius (g := idSeq ℂ) zero_le_one hlt
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ gOneTerm (idSeq ℂ) 1 k := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [gOneTerm_of_one_le _ _ hk, idSeq_apply, Complex.norm_natCast, one_pow, mul_one]
      exact_mod_cast (by omega : 1 ≤ k + 1)
    have h1 := ge_of_tendsto ht hge
    norm_num at h1
  · by_contra hlt
    have hlt' : gOneRadius (idSeq ℂ) < 1 := lt_of_not_ge hlt
    have hne_top : gOneRadius (idSeq ℂ) ≠ ⊤ := hlt'.ne_top
    have htoReal : (gOneRadius (idSeq ℂ)).toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt'
    let T : ℝ := ((gOneRadius (idSeq ℂ)).toReal + 1) / 2
    have hT₀ : 0 ≤ T := by
      have : 0 ≤ (gOneRadius (idSeq ℂ)).toReal := ENNReal.toReal_nonneg
      dsimp [T]
      linarith
    have hT₁ : T < 1 := by
      dsimp [T]
      linarith
    have hle_R : ENNReal.ofReal T ≤ gOneRadius (idSeq ℂ) :=
      le_gOneRadius_of_summable hT₀ (summable_gOneTerm_idSeq hT₀ hT₁)
    have hR_lt_T : gOneRadius (idSeq ℂ) < ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_lt_ofReal_iff (by
        have : 0 ≤ (gOneRadius (idSeq ℂ)).toReal := ENNReal.toReal_nonneg
        dsimp [T]
        linarith)]
      dsimp [T]
      linarith
    exact (lt_of_lt_of_le hR_lt_T hle_R).false

private lemma idSeq_gTwoTerm_hasSum {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2)) (T ^ 2 / (1 - T) ^ 2) := by
  have hgeom := (natCast_hasSum_geom hT₀ hT₁).mul_left (T ^ 2)
  have hfun : (fun m : ℕ ↦ T ^ 2 * (((m + 1 : ℕ) : ℝ) * T ^ m)) =
      fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2) := by
    ext m
    rw [gTwoTerm_of_two_le (idSeq ℂ) T (by omega)]
    have hnorm_c : ‖idSeq ℂ (m + 3) - idSeq ℂ 2 * idSeq ℂ (m + 2)‖ = (m : ℝ) + 1 := by
      simp only [idSeq_apply]
      have heq : ((m + 3 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) =
          -(((m + 1 : ℕ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_natCast]
      push_cast
      ring
    rw [hnorm_c]
    push_cast
    ring
  rw [hfun, mul_one_div] at hgeom
  exact hgeom

/-- Exact evaluation of $G_2(T)$ for $g = \mathrm{id}$ and `0 ≤ T < 1`:
$G_2(T) = T^2 / (1 - T)^2$. -/
theorem gTwoSeries_idSeq {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gTwoSeries (idSeq ℂ) T = T ^ 2 / (1 - T) ^ 2 := by
  rw [gTwoSeries_eq_tsum_add_two]
  have hcongr :
      (fun m : ℕ ↦ ‖idSeq ℂ (m + 3) - idSeq ℂ 2 * idSeq ℂ (m + 2)‖ * T ^ (m + 2)) =
        fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2) := by
    ext m
    rw [gTwoTerm_of_two_le (idSeq ℂ) T (by omega)]
  rw [hcongr]
  exact (idSeq_gTwoTerm_hasSum hT₀ hT₁).tsum_eq

/-- The convergence radius of $G_2(T)$ for $g = \mathrm{id}$ is `1`. -/
theorem gTwoRadius_idSeq : gTwoRadius (idSeq ℂ) = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hlt : ENNReal.ofReal 1 < gTwoRadius (idSeq ℂ) := by
      simpa using not_le.mp hgt
    have hs := summable_gTwoTerm_of_lt_radius (g := idSeq ℂ) zero_le_one hlt
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ gTwoTerm (idSeq ℂ) 1 k := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      rw [gTwoTerm_of_two_le _ _ hk, one_pow, mul_one]
      simp only [idSeq_apply]
      have heq : ((k + 1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) * (k : ℂ) =
          -(((k - 1 : ℕ) : ℝ) : ℂ) := by
        have h1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h2 : (((k - 1 : ℕ) : ℝ) : ℂ) = ((k : ℂ) - 1) := by
          rw [← h1]
          push_cast
          ring
        rw [h2]
        push_cast
        ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ k - 1)
    have h1 := ge_of_tendsto ht hge
    norm_num at h1
  · by_contra hlt
    have hlt' : gTwoRadius (idSeq ℂ) < 1 := lt_of_not_ge hlt
    have hne_top : gTwoRadius (idSeq ℂ) ≠ ⊤ := hlt'.ne_top
    have htoReal : (gTwoRadius (idSeq ℂ)).toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt'
    let T : ℝ := ((gTwoRadius (idSeq ℂ)).toReal + 1) / 2
    have hT₀ : 0 ≤ T := by
      have : 0 ≤ (gTwoRadius (idSeq ℂ)).toReal := ENNReal.toReal_nonneg
      dsimp [T]
      linarith
    have hT₁ : T < 1 := by
      dsimp [T]
      linarith
    have hs_add : Summable (fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2)) :=
      (idSeq_gTwoTerm_hasSum hT₀ hT₁).summable
    have hs : Summable (gTwoTerm (idSeq ℂ) T) := (summable_nat_add_iff 2).mp hs_add
    have hle_R : ENNReal.ofReal T ≤ gTwoRadius (idSeq ℂ) :=
      le_gTwoRadius_of_summable hT₀ hs
    have hR_lt_T : gTwoRadius (idSeq ℂ) < ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_lt_ofReal_iff (by
        have : 0 ≤ (gTwoRadius (idSeq ℂ)).toReal := ENNReal.toReal_nonneg
        dsimp [T]
        linarith)]
      dsimp [T]
      linarith
    exact (lt_of_lt_of_le hR_lt_T hle_R).false

/-- Verification of Section 3.3 Table 3 values and the Improvement A specialization at
`ε₁ = 1 / 2` (L836) for `g = idSeq ℂ`. -/
theorem idSeq_table3_values :
    gOneSeries (idSeq ℂ) (1 / 6) = 11 / 25 ∧
      kappaA (11 / 25) (1 / 6) = 75 / 7 ∧
      gTwoSeries (idSeq ℂ) (1 / 3) = 1 / 4 ∧
      kappaB (idSeq ℂ) (1 / 4) (1 / 3) = 20 / 3 ∧
      gOneSeries (idSeq ℂ) (2 / 11) = 40 / 81 ∧
      gOneSeries (idSeq ℂ) (2 / 11) ≤ 1 / 2 ∧
      kappaA (1 / 2) (2 / 11) = 11 := by
  have hg1_a : gOneSeries (idSeq ℂ) (1 / 6) = 11 / 25 := by
    rw [gOneSeries_idSeq (by norm_num) (by norm_num)]
    norm_num
  have hk1_a : kappaA (11 / 25) (1 / 6) = 75 / 7 := by
    rw [kappaA_def]
    norm_num
  have hg2 : gTwoSeries (idSeq ℂ) (1 / 3) = 1 / 4 := by
    rw [gTwoSeries_idSeq (by norm_num) (by norm_num)]
    norm_num
  have hk2 : kappaB (idSeq ℂ) (1 / 4) (1 / 3) = 20 / 3 := by
    rw [kappaB_def, idSeq_apply, Complex.norm_natCast]
    norm_num
  have hg1_b : gOneSeries (idSeq ℂ) (2 / 11) = 40 / 81 := by
    rw [gOneSeries_idSeq (by norm_num) (by norm_num)]
    norm_num
  have hg1_le : gOneSeries (idSeq ℂ) (2 / 11) ≤ 1 / 2 := by
    rw [hg1_b]
    norm_num
  have hk1_b : kappaA (1 / 2) (2 / 11) = 11 := by
    rw [kappaA_def]
    norm_num
  exact ⟨hg1_a, hk1_a, hg2, hk2, hg1_b, hg1_le, hk1_b⟩

end GrowthSeriesId

section LaguerreApplications

private lemma idSeq_gTwo_admissible :
    idSeq ℂ 1 = 1 ∧
      idSeq ℝ 0 = 0 ∧
      (∀ k, 1 ≤ k → 0 < idSeq ℝ k) ∧
      (∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1)) ∧
      ENNReal.ofReal (1 / 3) < gTwoRadius (idSeq ℂ) ∧
      gTwoSeries (idSeq ℂ) (1 / 3) ≤ 1 / 4 ∧
      kappaB (idSeq ℂ) (1 / 4) (1 / 3) = 20 / 3 := by
  have hnv := idSeq_table3_nonvacuity
  exact ⟨hnv.1, hnv.2.2.1, hnv.2.2.2.1, hnv.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma idSeq_cast_complex : (fun k : ℕ ↦ (idSeq ℝ k : ℂ)) = idSeq ℂ := by
  ext k
  simp [idSeq_apply]

/-- Zero-free region for $L_n^{(1)}(x)$ (Section 3.3, L842):
`(Polynomial.genLaguerre ℂ 1 n).eval x ≠ 0` whenever `(20 / 3 : ℝ) * n < ‖x‖`. -/
theorem eval_genLaguerre_one_ne_zero {n : ℕ} {x : ℂ} (hx : (20 / 3 : ℝ) * n < ‖x‖) :
    (Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x ≠ 0 := by
  have hadm := idSeq_gTwo_admissible
  have hκ : kappaB (idSeq ℂ) (1 / 4) (1 / 3) * idSeq ℝ ((n + 1) - 1) < ‖-x‖ := by
    rw [hadm.2.2.2.2.2.2, Nat.add_sub_cancel, idSeq_apply, norm_neg]
    exact hx
  have hp_ne : (pPoly (idSeq ℂ) (n + 1)).eval (-x) ≠ 0 := by
    have hne := eval_attachedPoly_ne_zero_B hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      (by norm_num) (by norm_num) (by norm_num) hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hκ
    rwa [idSeq_cast_complex, ← pPoly_def] at hne
  rw [eval_pPoly_idSeq (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, neg_neg] at hp_ne
  exact right_ne_zero_of_mul hp_ne

/-- Alternating sign property for $L_n^{(1)}(x)$ on the positive real ray `x > (20 / 3) * n`:
`0 < (-1 : ℝ) ^ n * (Polynomial.genLaguerre ℝ 1 n).eval x`. -/
theorem eval_genLaguerre_one_real_sign {n : ℕ} {x : ℝ} (hx : (20 / 3 : ℝ) * n < x) :
    0 < (-1 : ℝ) ^ n * (Polynomial.genLaguerre ℝ (1 : ℝ) n).eval x := by
  have hadm := idSeq_gTwo_admissible
  have hg1 : idSeq ℝ 1 = 1 := by simp [idSeq_apply]
  have hR : ENNReal.ofReal (1 / 3) < gTwoRadius (fun k : ℕ ↦ (idSeq ℝ k : ℂ)) := by
    rw [idSeq_cast_complex]
    exact hadm.2.2.2.2.1
  have hG : gTwoSeries (fun k : ℕ ↦ (idSeq ℝ k : ℂ)) (1 / 3) ≤ 1 / 4 := by
    rw [idSeq_cast_complex]
    exact hadm.2.2.2.2.2.1
  have hκ :
      -x < -(kappaB (fun k : ℕ ↦ (idSeq ℝ k : ℂ)) (1 / 4) (1 / 3)) * idSeq ℝ ((n + 1) - 1) := by
    rw [idSeq_cast_complex, hadm.2.2.2.2.2.2, Nat.add_sub_cancel, idSeq_apply]
    linarith
  have hsign : 0 < (-1 : ℝ) ^ (n + 1) * (pPoly (idSeq ℝ) (n + 1)).eval (-x) := by
    have hs := eval_attachedPoly_real_sign_B hg1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      (by norm_num) (by norm_num) (by norm_num) hR hG hκ
    rwa [← pPoly_def] at hs
  rw [eval_pPoly_idSeq (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, neg_neg] at hsign
  have hx_pos : 0 < x := by
    have hnn : (0 : ℝ) ≤ (20 / 3 : ℝ) * n := by positivity
    linarith
  have hcoeff_pos : 0 < x / ((n + 1 : ℕ) : ℝ) := by positivity
  have heq :
      (-1 : ℝ) ^ (n + 1) *
          (-x / ((n + 1 : ℕ) : ℝ) * (Polynomial.genLaguerre ℝ (1 : ℝ) n).eval x) =
        (x / ((n + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ n * (Polynomial.genLaguerre ℝ (1 : ℝ) n).eval x) := by
    rw [pow_succ]
    ring
  rw [heq] at hsign
  exact pos_of_mul_pos_right hsign hcoeff_pos.le

/-- Positivity of $L_n^{(1)}(x)$ for all `x ≤ 0`. -/
theorem eval_genLaguerre_one_real_pos_of_nonpos {n : ℕ} {x : ℝ} (hx : x ≤ 0) :
    0 < (Polynomial.genLaguerre ℝ (1 : ℝ) n).eval x := by
  rw [eval_genLaguerre]
  have hterm_nonneg : ∀ k ∈ Finset.range (n + 1),
      0 ≤ Ring.choose ((n : ℝ) + 1) (n - k) * (-x) ^ k / (k.factorial : ℝ) := by
    intro k _
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Ring.choose_natCast]
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    positivity
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h0_pos : 0 < Ring.choose ((n : ℝ) + 1) (n - 0) * (-x) ^ 0 / ((0 : ℕ).factorial : ℝ) := by
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Nat.sub_zero, hcast, Ring.choose_natCast, Nat.choose_succ_self_right, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact_mod_cast Nat.succ_pos n
  exact Finset.sum_pos' hterm_nonneg ⟨0, h0_mem, h0_pos⟩

/-- Positivity of $L_n^{(1)}(x)$ on the negative real ray `x < -(20 / 3) * n`. -/
theorem eval_genLaguerre_one_real_pos {n : ℕ} {x : ℝ} (hx : x < -(20 / 3 : ℝ) * n) :
    0 < (Polynomial.genLaguerre ℝ (1 : ℝ) n).eval x := by
  have hx0 : x ≤ 0 := by
    have hnn : (0 : ℝ) ≤ (20 / 3 : ℝ) * n := by positivity
    linarith
  exact eval_genLaguerre_one_real_pos_of_nonpos hx0

/-- Repaired Section 3.3 (L843–847) two-sided bounds without outer absolute value: for `1 ≤ n` and
`(20 / 3 : ℝ) * n < ‖x‖`,
`(‖x - 2n‖ - 1/4 ‖x‖) ‖L_{n-1}^{(1)}(x)‖ < n ‖L_n^{(1)}(x)‖` and
`n ‖L_n^{(1)}(x)‖ < (‖x - 2n‖ + 1/4 ‖x‖) ‖L_{n-1}^{(1)}(x)‖`. -/
theorem norm_eval_genLaguerre_one_bounds' {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : (20 / 3 : ℝ) * n < ‖x‖) :
    (‖x - 2 * (n : ℂ)‖ - (1 / 4 : ℝ) * ‖x‖) *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ <
        (n : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ ∧
      (n : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ <
        (‖x - 2 * (n : ℂ)‖ + (1 / 4 : ℝ) * ‖x‖) *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ := by
  have hadm := idSeq_gTwo_admissible
  have hκ : kappaB (idSeq ℂ) (1 / 4) (1 / 3) * idSeq ℝ ((n + 1) - 1) < ‖-x‖ := by
    rw [hadm.2.2.2.2.2.2, Nat.add_sub_cancel, idSeq_apply, norm_neg]
    exact hx
  have hb := norm_eval_attachedPoly_bounds_B hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
    (by norm_num) (by norm_num) (by norm_num) hadm.2.2.2.2.1 hadm.2.2.2.2.2.1
    (n := n + 1) (Nat.succ_pos n) hκ
  simp only [Nat.add_sub_cancel] at hb
  have hnorm_shift : ‖-x + idSeq ℂ 2 * (idSeq ℝ n : ℂ)‖ = ‖x - 2 * (n : ℂ)‖ := by
    have heq : -x + idSeq ℂ 2 * (idSeq ℝ n : ℂ) = -(x - 2 * (n : ℂ)) := by
      simp [idSeq_apply]
      ring
    rw [heq, norm_neg]
  have hp_n1 :
      ‖(attachedPoly (idSeq ℂ) (fun k ↦ (idSeq ℝ k : ℂ)) (n + 1)).eval (-x)‖ =
        (‖x‖ / ((n + 1 : ℕ) : ℝ)) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ := by
    have hp := congrArg norm (eval_pPoly_idSeq (K := ℂ) (by omega : 1 ≤ n + 1) (-x))
    rw [pPoly_def, Nat.add_sub_cancel, neg_neg] at hp
    rw [idSeq_cast_complex, hp, norm_mul, norm_div, norm_neg, Complex.norm_natCast]
  have hp_n :
      ‖(attachedPoly (idSeq ℂ) (fun k ↦ (idSeq ℝ k : ℂ)) n).eval (-x)‖ =
        (‖x‖ / (n : ℝ)) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ := by
    have hp := congrArg norm (eval_pPoly_idSeq (K := ℂ) hn (-x))
    rw [pPoly_def, neg_neg] at hp
    rw [idSeq_cast_complex, hp, norm_mul, norm_div, norm_neg, Complex.norm_natCast]
  rw [hnorm_shift, norm_neg, hp_n1, hp_n] at hb
  simp only [idSeq_apply] at hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < ‖x‖ := by
    have hnn : (0 : ℝ) ≤ (20 / 3 : ℝ) * n := by positivity
    linarith
  have hscale_pos : 0 < ((n + 1 : ℕ) : ℝ) * (n : ℝ) / ‖x‖ := by positivity
  have hlow := mul_lt_mul_of_pos_left hb.1 hscale_pos
  have hhigh := mul_lt_mul_of_pos_left hb.2 hscale_pos
  have hlhs_eq :
      (((n + 1 : ℕ) : ℝ) * (n : ℝ) / ‖x‖) *
          (((‖x - 2 * (n : ℂ)‖ - (1 / 4 : ℝ) * ‖x‖) / ((n + 1 : ℕ) : ℝ)) *
            ((‖x‖ / (n : ℝ)) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖)) =
        (‖x - 2 * (n : ℂ)‖ - (1 / 4 : ℝ) * ‖x‖) *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ := by
    field_simp [hn_pos.ne', hn1_pos.ne', hx_pos.ne']
  have hmid_eq :
      (((n + 1 : ℕ) : ℝ) * (n : ℝ) / ‖x‖) *
          ((‖x‖ / ((n + 1 : ℕ) : ℝ)) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖) =
        (n : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ := by
    field_simp [hn1_pos.ne', hx_pos.ne']
  have hrhs_eq :
      (((n + 1 : ℕ) : ℝ) * (n : ℝ) / ‖x‖) *
          (((‖x - 2 * (n : ℂ)‖ + (1 / 4 : ℝ) * ‖x‖) / ((n + 1 : ℕ) : ℝ)) *
            ((‖x‖ / (n : ℝ)) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖)) =
        (‖x - 2 * (n : ℂ)‖ + (1 / 4 : ℝ) * ‖x‖) *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ := by
    field_simp [hn_pos.ne', hn1_pos.ne', hx_pos.ne']
  rw [hlhs_eq, hmid_eq] at hlow
  rw [hmid_eq, hrhs_eq] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Repaired Section 3.3 (L843–847) two-sided bounds (with outer `|·|` matching the displayed form
in `main.tex`, replacing `|x + 2n|` by `|x - 2n|`): for `1 ≤ n` and `(20 / 3 : ℝ) * n < ‖x‖`,
`|‖x - 2n‖ - 1/4 ‖x‖| ‖L_{n-1}^{(1)}(x)‖ < n ‖L_n^{(1)}(x)‖` and
`n ‖L_n^{(1)}(x)‖ < |‖x - 2n‖ + 1/4 ‖x‖| ‖L_{n-1}^{(1)}(x)‖`. -/
theorem norm_eval_genLaguerre_one_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : (20 / 3 : ℝ) * n < ‖x‖) :
    |‖x - 2 * (n : ℂ)‖ - (1 / 4 : ℝ) * ‖x‖| *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ <
        (n : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ ∧
      (n : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) n).eval x‖ <
        |‖x - 2 * (n : ℂ)‖ + (1 / 4 : ℝ) * ‖x‖| *
          ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (n - 1)).eval x‖ := by
  have hb := norm_eval_genLaguerre_one_bounds' hn hx
  have hsub_pos : 0 < ‖x - 2 * (n : ℂ)‖ - (1 / 4 : ℝ) * ‖x‖ := by
    have htri := norm_add_le (x - 2 * (n : ℂ)) (2 * (n : ℂ))
    rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at htri
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at htri
    linarith
  have hadd_nonneg : 0 ≤ ‖x - 2 * (n : ℂ)‖ + (1 / 4 : ℝ) * ‖x‖ := by positivity
  rwa [abs_of_pos hsub_pos, abs_of_nonneg hadd_nonneg]

/-- Disproof of the printed Section 3.3 (L843–847) estimates with `‖x + 2n‖`:
for `n = 1`, both `x = 10` (`‖10‖ > 20/3`) and `x = -10` (`‖-10‖ > 20/3`) fail the printed
inequalities (`9.5 ≮ 8` at `x = 10` and `12 ≮ 10.5` at `x = -10`). -/
theorem genLaguerre_one_printed_bounds_counterexample :
    (20 / 3 : ℝ) * (1 : ℕ) < ‖(10 : ℂ)‖ ∧
      ¬ (|‖(10 : ℂ) + 2 * (1 : ℂ)‖ - (1 / 4 : ℝ) * ‖(10 : ℂ)‖| *
            ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (1 - 1)).eval (10 : ℂ)‖ <
          (1 : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 1).eval (10 : ℂ)‖) ∧
      (20 / 3 : ℝ) * (1 : ℕ) < ‖(-10 : ℂ)‖ ∧
      ¬ ((1 : ℝ) * ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 1).eval (-10 : ℂ)‖ <
          |‖(-10 : ℂ) + 2 * (1 : ℂ)‖ + (1 / 4 : ℝ) * ‖(-10 : ℂ)‖| *
            ‖(Polynomial.genLaguerre ℂ (1 : ℂ) (1 - 1)).eval (-10 : ℂ)‖) := by
  have h0_10 : ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 0).eval (10 : ℂ)‖ = 1 := by simp
  have h1_10 : ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 1).eval (10 : ℂ)‖ = 8 := by
    rw [Polynomial.genLaguerre_one]
    simp only [eval_sub, eval_C, eval_X]
    have heq : (1 + (1 : ℂ)) - 10 = (-8 : ℝ) := by norm_num
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h0_n10 : ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 0).eval (-10 : ℂ)‖ = 1 := by simp
  have h1_n10 : ‖(Polynomial.genLaguerre ℂ (1 : ℂ) 1).eval (-10 : ℂ)‖ = 12 := by
    rw [Polynomial.genLaguerre_one]
    simp only [eval_sub, eval_C, eval_X]
    have heq : (1 + (1 : ℂ)) - (-10) = (12 : ℝ) := by norm_num
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · have h1 : ‖(10 : ℂ) + 2 * (1 : ℂ)‖ = 12 := by
      have heq : (10 : ℂ) + 2 * (1 : ℂ) = (12 : ℝ) := by norm_num
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have h2 : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [h1, h2]
    simp only [Nat.sub_self, h0_10, h1_10, mul_one]
    norm_num
  · norm_num
  · have h1 : ‖(-10 : ℂ) + 2 * (1 : ℂ)‖ = 8 := by
      have heq : (-10 : ℂ) + 2 * (1 : ℂ) = (-8 : ℝ) := by norm_num
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have h2 : ‖(-10 : ℂ)‖ = 10 := by norm_num
    rw [h1, h2]
    simp only [Nat.sub_self, h0_n10, h1_n10, one_mul, mul_one]
    norm_num

end LaguerreApplications

end Papers.arxiv_2101_04654
