module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial sums of Horadam
   sequences: sum-free representations via generating functions", arXiv:2112.02533v2 (2021-12-22),
   https://arxiv.org/abs/2112.02533. Original paper copyright (c) 2021 Helmut Prodinger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02533.HoradamBasis
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Horadam Generating Functions and Sum-Free Sums (`arXiv:2112.02533`, Section 2)

This module formalizes Section 2 (Generating functions) of Helmut Prodinger,
*Partial sums of Horadam sequences: sum-free representations via generating functions*
(`main.tex`, `arXiv:2112.02533v2`, 2021-12-22).

We formalize:
* the denominator and numerator polynomials `horadamDenomPoly` and `horadamNumPoly`, their
  identification with `(orderTwo p (-q)).denomPoly` and `(orderTwo p (-q)).numeratorPoly`, and the
  formal power series `W(z)`, `F(z)`, `L(z)` in `R⟦X⟧` with Binet-root forms;
* the partial-sum identity `(1 - X) * mk (∑ k ≤ n, u k) = mk u`, its specialization to
  `horadamPartialSum`, and two-term and three-term partial-fraction decompositions of `S(z)`;
* exponential growth bounds (`norm_horadam_le`, `abs_horadam_le`, `norm_horadamPartialSum_le`,
  `abs_horadamPartialSum_le`) and absolute convergence (`Summable`, `HasSum`, `tsum`) for `W(z)`,
  `F(z)`, `L(z)`, `S(z)`, and its partial fractions over `ℂ` and `ℝ`;
* sum-free closed forms for `S_n` and `S_{n+m} - S_{n-1}` / `horadamWindowSum` (division-free,
  field-valued, `ℝ`/`ℂ`/`ℚ`, Binet-root, and bilateral `n = 0` extension);
* Fibonacci, Lucas, Pell, parabolic, and elliptic specializations and a sharpness witness at
  `(a, b, p, q) = (1, 2, 3, -2)`.

## Main declarations

* `horadamDenomPoly`, `horadamDenomPoly_eq_denomPoly`,
  `Papers.arxiv_2112_02533.isUnit_coe_horadamDenomPoly`, `Papers.arxiv_2112_02533.horadamNumPoly`,
  `Papers.arxiv_2112_02533.horadamNumPoly_eq_numeratorPoly`
* `coe_horadamDenomPoly_mul_mk_horadam`, `mk_horadam_eq`,
  `coe_horadamDenomPoly_mul_mk_horadamFib`, `mk_horadamFib_eq`,
  `Papers.arxiv_2112_02533.mk_horadamFib_eq_binet_of_vieta`,
  `Papers.arxiv_2112_02533.coe_horadamDenomPoly_mul_mk_horadamLucas`,
  `Papers.arxiv_2112_02533.mk_horadamLucas_eq`,
  `Papers.arxiv_2112_02533.mk_horadamLucas_eq_mk_add_pow_of_vieta`,
  `Papers.arxiv_2112_02533.mk_horadamLucas_eq_add_mk_pow_of_vieta`
* `Papers.arxiv_2112_02533.one_sub_X_mul_mk_partialSum`,
  `Papers.arxiv_2112_02533.mk_partialSum_eq_invOneSubPow_mul`,
  `Papers.arxiv_2112_02533.one_sub_X_mul_horadamDenomPoly_mul_mk_horadamPartialSum`,
  `Papers.arxiv_2112_02533.mk_horadamPartialSum_eq`,
  `Papers.arxiv_2112_02533.C_one_sub_mul_mk_horadamPartialSum_eq`,
  `Papers.arxiv_2112_02533.mk_horadamPartialSum_eq_partialFraction`,
  `Papers.arxiv_2112_02533.two_mul_one_sub_C_mul_mk_horadamPartialSum_eq`,
  `Papers.arxiv_2112_02533.mk_horadamPartialSum_eq_basis`
* `Papers.arxiv_2112_02533.norm_horadam_le`, `Papers.arxiv_2112_02533.abs_horadam_le`,
  `Papers.arxiv_2112_02533.norm_horadamPartialSum_le`,
  `Papers.arxiv_2112_02533.abs_horadamPartialSum_le`,
  `hasSum_horadam_mul_pow`, `hasSum_horadamFib_mul_pow`,
  `Papers.arxiv_2112_02533.hasSum_horadamLucas_mul_pow`,
  `Papers.arxiv_2112_02533.hasSum_horadamPartialSum_mul_pow`,
  `Papers.arxiv_2112_02533.hasSum_horadamPartialSum_mul_pow_partialFraction`,
  `Papers.arxiv_2112_02533.hasSum_horadamPartialSum_mul_pow_basis`
* `two_mul_one_sub_mul_horadamPartialSum`, `horadamPartialSum_eq`,
  `Papers.arxiv_2112_02533.horadamPartialSum_eq_binet_of_vieta`,
  `two_mul_one_sub_mul_horadamWindowSum`, `horadamWindowSum_eq`,
  `Papers.arxiv_2112_02533.horadamPartialSum_sub_eq`,
  `Papers.arxiv_2112_02533.horadamWindowSum_eq_binet_of_vieta`,
  `Papers.arxiv_2112_02533.horadamWindowSum_zero_left_eq_bilateral`
* `horadamPartialSum_fib_eq`, `horadamPartialSum_lucas_eq`,
  `Papers.arxiv_2112_02533.two_mul_horadamPartialSum_pell_eq`,
  `Papers.arxiv_2112_02533.horadamPartialSum_parabolic_eq`,
  `Papers.arxiv_2112_02533.horadamPartialSum_elliptic_complex_eq`,
  `Papers.arxiv_2112_02533.sharpness_one_sub_sub_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2112.02533v2`, Section 2, lines 107–134):
  * Line 110 (`W(z)`): `coe_horadamDenomPoly_mul_mk_horadam`, `mk_horadam_eq`,
    `hasSum_horadam_mul_pow`.
  * Lines 114–115 (`F(z)`, `L(z)`): `coe_horadamDenomPoly_mul_mk_horadamFib`, `mk_horadamFib_eq`,
    `coe_horadamDenomPoly_mul_mk_horadamLucas`, `mk_horadamLucas_eq`,
    `hasSum_horadamFib_mul_pow`, `hasSum_horadamLucas_mul_pow`.
  * Line 119 (`S(z)`): `one_sub_X_mul_mk_partialSum`, `mk_horadamPartialSum_eq`,
    `hasSum_horadamPartialSum_mul_pow`.
  * Line 120: `C_one_sub_mul_mk_horadamPartialSum_eq`, `mk_horadamPartialSum_eq_partialFraction`,
    `hasSum_horadamPartialSum_mul_pow_partialFraction`.
  * Lines 121–123: `two_mul_one_sub_C_mul_mk_horadamPartialSum_eq`,
    `mk_horadamPartialSum_eq_basis`, `hasSum_horadamPartialSum_mul_pow_basis`.
  * Line 127 (`S_n`): `two_mul_one_sub_mul_horadamPartialSum`, `horadamPartialSum_eq`,
    `horadamPartialSum_eq_binet_of_vieta`.
  * Line 131 (`S_{n+m} - S_{n-1}`): `two_mul_one_sub_mul_horadamWindowSum`,
    `horadamWindowSum_eq`, `horadamPartialSum_sub_eq`,
    `horadamWindowSum_zero_left_eq_bilateral`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

open LinearRecurrence

namespace Papers.arxiv_2112_02533

/-! ### Generating function building blocks in `R[X]` and `R⟦X⟧` -/

section PolynomialAndPowerSeries

variable {R : Type*} [CommRing R]

/-- The Horadam denominator polynomial `1 - C p * X - C q * X ^ 2` over a commutative ring `R`. -/
noncomputable def horadamDenomPoly (p q : R) : R[X] :=
  1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2

/-- Definitional formula for `horadamDenomPoly`. -/
theorem horadamDenomPoly_def (p q : R) :
    horadamDenomPoly p q = 1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 :=
  rfl

/-- Constant coefficient of `horadamDenomPoly p q`. -/
@[simp, grind =]
theorem horadamDenomPoly_coeff_zero (p q : R) : (horadamDenomPoly p q).coeff 0 = 1 := by
  rw [horadamDenomPoly_def]; simp

/-- Degree-`1` coefficient of `horadamDenomPoly p q`. -/
@[simp, grind =]
theorem horadamDenomPoly_coeff_one (p q : R) : (horadamDenomPoly p q).coeff 1 = -p := by
  rw [horadamDenomPoly_def]; simp [Polynomial.coeff_one]

/-- Degree-`2` coefficient of `horadamDenomPoly p q`. -/
@[simp, grind =]
theorem horadamDenomPoly_coeff_two (p q : R) : (horadamDenomPoly p q).coeff 2 = -q := by
  rw [horadamDenomPoly_def]; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- Pointwise evaluation of `horadamDenomPoly p q` at `x : R`. -/
@[simp, grind =]
theorem horadamDenomPoly_eval (p q x : R) :
    (horadamDenomPoly p q).eval x = 1 - p * x - q * x ^ 2 := by
  rw [horadamDenomPoly_def]; simp

/-- Identification `horadamDenomPoly p q = (orderTwo p (-q)).denomPoly`. -/
theorem horadamDenomPoly_eq_denomPoly (p q : R) :
    horadamDenomPoly p q = (orderTwo p (-q)).denomPoly := by
  rw [horadamDenomPoly_def, denomPoly_def, orderTwo_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_neg, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]; ring

/-- Coercion formula for `horadamDenomPoly p q` into `R⟦X⟧`. -/
theorem coe_horadamDenomPoly (p q : R) :
    (horadamDenomPoly p q : R⟦X⟧) =
      1 - PowerSeries.C p * PowerSeries.X - PowerSeries.C q * PowerSeries.X ^ 2 := by
  rw [horadamDenomPoly_def]; simp

/-- Coerced to `R⟦X⟧`, `horadamDenomPoly p q` is a unit. -/
theorem isUnit_coe_horadamDenomPoly (p q : R) : IsUnit (horadamDenomPoly p q : R⟦X⟧) := by
  rw [horadamDenomPoly_eq_denomPoly]; exact (orderTwo p (-q)).isUnit_coe_denomPoly

private lemma coe_horadamDenomPoly_mul_inv (p q : R) :
    (horadamDenomPoly p q : R⟦X⟧) * (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) = 1 := by
  have h := Units.mul_inv (isUnit_coe_horadamDenomPoly p q).unit
  rwa [IsUnit.unit_spec] at h

/-- The Horadam numerator polynomial `C a + C (b - p * a) * X`. -/
noncomputable def horadamNumPoly (a b p _q : R) : R[X] :=
  Polynomial.C a + Polynomial.C (b - p * a) * Polynomial.X

/-- Definitional formula for `horadamNumPoly`. -/
theorem horadamNumPoly_def (a b p q : R) :
    horadamNumPoly a b p q = Polynomial.C a + Polynomial.C (b - p * a) * Polynomial.X := rfl

/-- Constant coefficient of `horadamNumPoly a b p q`. -/
@[simp, grind =]
theorem horadamNumPoly_coeff_zero (a b p q : R) : (horadamNumPoly a b p q).coeff 0 = a := by
  rw [horadamNumPoly_def]; simp

/-- Degree-`1` coefficient of `horadamNumPoly a b p q`. -/
@[simp, grind =]
theorem horadamNumPoly_coeff_one (a b p q : R) :
    (horadamNumPoly a b p q).coeff 1 = b - p * a := by
  rw [horadamNumPoly_def]; simp

/-- Pointwise evaluation of `horadamNumPoly a b p q` at `x : R`. -/
@[simp, grind =]
theorem horadamNumPoly_eval (a b p q x : R) :
    (horadamNumPoly a b p q).eval x = a + (b - p * a) * x := by
  rw [horadamNumPoly_def]; simp

/-- Coercion formula for `horadamNumPoly a b p q` into `R⟦X⟧`. -/
theorem coe_horadamNumPoly (a b p q : R) :
    (horadamNumPoly a b p q : R⟦X⟧) =
      PowerSeries.C a + PowerSeries.C (b - p * a) * PowerSeries.X := by
  rw [horadamNumPoly_def]; simp

/-- Identification `horadamNumPoly a b p q = (orderTwo p (-q)).numeratorPoly (horadam a b p q)`. -/
theorem horadamNumPoly_eq_numeratorPoly (a b p q : R) :
    horadamNumPoly a b p q = (orderTwo p (-q)).numeratorPoly (horadam a b p q) := by
  have hcoe := ((orderTwo p (-q)).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (horadam a b p q)).mp (isSolution_orderTwo_horadam a b p q)
  ext m; rcases m with _ | _ | m
  · have h0 := congrArg (PowerSeries.coeff 0) hcoe
    rw [Polynomial.coeff_coe, ← horadamDenomPoly_eq_denomPoly, coe_horadamDenomPoly] at h0
    have hx2 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * PowerSeries.mk (horadam a b p q)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']; simp
    simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, hx2, mul_zero, sub_zero, horadam_zero] at h0
    rw [horadamNumPoly_coeff_zero]; exact h0
  · have h1 := congrArg (PowerSeries.coeff 1) hcoe
    rw [Polynomial.coeff_coe, ← horadamDenomPoly_eq_denomPoly, coe_horadamDenomPoly] at h1
    have hx2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk (horadam a b p q)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']; simp
    simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, hx2, mul_zero, sub_zero, horadam_one, horadam_zero] at h1
    rw [horadamNumPoly_coeff_one]; exact h1
  · have hm : (orderTwo p (-q)).order ≤ m + 2 := by rw [orderTwo_order]; omega
    rw [coeff_numeratorPoly_of_le _ _ hm, horadamNumPoly_def]; simp

/-- **Denominator-cleared generating function for `W(z)`.** -/
theorem coe_horadamDenomPoly_mul_mk_horadam (a b p q : R) :
    (horadamDenomPoly p q : R⟦X⟧) * PowerSeries.mk (horadam a b p q) =
      (horadamNumPoly a b p q : R⟦X⟧) := by
  rw [horadamDenomPoly_eq_denomPoly, horadamNumPoly_eq_numeratorPoly]
  exact ((orderTwo p (-q)).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (horadam a b p q)).mp (isSolution_orderTwo_horadam a b p q)

/-- **Rational generating function for `W(z)`.** -/
theorem mk_horadam_eq (a b p q : R) :
    PowerSeries.mk (horadam a b p q) =
      (horadamNumPoly a b p q : R⟦X⟧) * (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by
  rw [← coe_horadamDenomPoly_mul_mk_horadam a b p q, mul_right_comm,
    coe_horadamDenomPoly_mul_inv, one_mul]

/-- **Denominator-cleared generating function for `F(z)`.** -/
theorem coe_horadamDenomPoly_mul_mk_horadamFib (p q : R) :
    (horadamDenomPoly p q : R⟦X⟧) * PowerSeries.mk (horadamFib p q) = PowerSeries.X := by
  rw [horadamFib_def, coe_horadamDenomPoly_mul_mk_horadam, coe_horadamNumPoly]; simp

/-- **Rational generating function for `F(z)`.** -/
theorem mk_horadamFib_eq (p q : R) :
    PowerSeries.mk (horadamFib p q) =
      PowerSeries.X * (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by
  rw [← coe_horadamDenomPoly_mul_mk_horadamFib p q, mul_right_comm,
    coe_horadamDenomPoly_mul_inv, one_mul]

/-- **Denominator-cleared generating function for `L(z)`.** -/
theorem coe_horadamDenomPoly_mul_mk_horadamLucas (p q : R) :
    (horadamDenomPoly p q : R⟦X⟧) * PowerSeries.mk (horadamLucas p q) =
      2 - PowerSeries.C p * PowerSeries.X := by
  rw [horadamLucas_def, coe_horadamDenomPoly_mul_mk_horadam, coe_horadamNumPoly]
  have h1 : (p - p * (2 : R)) = -p := by ring
  rw [h1, map_neg, neg_mul, ← sub_eq_add_neg, map_ofNat]

/-- **Rational generating function for `L(z)`.** -/
theorem mk_horadamLucas_eq (p q : R) :
    PowerSeries.mk (horadamLucas p q) =
      (2 - PowerSeries.C p * PowerSeries.X) *
        (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by
  rw [← coe_horadamDenomPoly_mul_mk_horadamLucas p q, mul_right_comm,
    coe_horadamDenomPoly_mul_inv, one_mul]

/-- Vieta factorization of `(horadamDenomPoly p q : R⟦X⟧)`. -/
theorem coe_horadamDenomPoly_eq_mul_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    (horadamDenomPoly p q : R⟦X⟧) =
      (1 - PowerSeries.C lam * PowerSeries.X) * (1 - PowerSeries.C mu * PowerSeries.X) := by
  have hq : q = -(lam * mu) := by rw [← neg_neg q, ← hmul]
  rw [coe_horadamDenomPoly, ← hsum, hq]; simp only [map_add, map_mul, map_neg]; ring

/-- Division-free Binet form of `F(z)` over any commutative ring `R`. -/
theorem sub_C_mul_mk_horadamFib_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    PowerSeries.C (lam - mu) * PowerSeries.mk (horadamFib p q) =
      PowerSeries.mk (fun n ↦ lam ^ n) - PowerSeries.mk (fun n ↦ mu ^ n) := by
  ext n; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  exact sub_mul_horadamFib_eq hsum hmul n

/-- Binet-root form of `L(z)` over any commutative ring `R`. -/
theorem mk_horadamLucas_eq_mk_add_pow_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    PowerSeries.mk (horadamLucas p q) = PowerSeries.mk (fun n ↦ lam ^ n + mu ^ n) := by
  congr 1; funext n; exact horadamLucas_eq_add_pow_of_vieta hsum hmul n

/-- Split Binet-root form of `L(z)` as a sum of two geometric power series. -/
theorem mk_horadamLucas_eq_add_mk_pow_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    PowerSeries.mk (horadamLucas p q) =
      PowerSeries.mk (fun n ↦ lam ^ n) + PowerSeries.mk (fun n ↦ mu ^ n) := by
  ext n; simp only [PowerSeries.coeff_mk, map_add]
  exact horadamLucas_eq_add_pow_of_vieta hsum hmul n

end PolynomialAndPowerSeries

section BinetPowerSeries

/-- Distinct-root Binet form of `PowerSeries.mk (horadamFib p q)` over a field `K`. -/
theorem mk_horadamFib_eq_binet_of_vieta {K : Type*} [Field K] {p q lam mu : K}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) (hne : lam ≠ mu) :
    PowerSeries.mk (horadamFib p q) =
      PowerSeries.C (lam - mu)⁻¹ *
        (PowerSeries.mk (fun n ↦ lam ^ n) - PowerSeries.mk (fun n ↦ mu ^ n)) := by
  ext n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub]
  rw [horadamFib_eq_div_of_vieta hsum hmul hne n, div_eq_inv_mul]

/-- Real hyperbolic Binet form of `PowerSeries.mk (horadamFib p q)`. -/
theorem mk_horadamFib_real_eq_binet {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) :
    PowerSeries.mk (horadamFib p q) =
      PowerSeries.C (horadamRootPlus p q - horadamRootMinus p q)⁻¹ *
        (PowerSeries.mk (fun n ↦ horadamRootPlus p q ^ n) -
          PowerSeries.mk (fun n ↦ horadamRootMinus p q ^ n)) :=
  mk_horadamFib_eq_binet_of_vieta (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ.le) (horadamRootPlus_ne_horadamRootMinus hΔ)

/-- Complex distinct-root Binet form of `PowerSeries.mk (horadamFib p q)`. -/
theorem mk_horadamFib_complex_eq_binet {p q : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0) :
    PowerSeries.mk (horadamFib p q) =
      PowerSeries.C (horadamComplexRootPlus p q - horadamComplexRootMinus p q)⁻¹ *
        (PowerSeries.mk (fun n ↦ horadamComplexRootPlus p q ^ n) -
          PowerSeries.mk (fun n ↦ horadamComplexRootMinus p q ^ n)) :=
  mk_horadamFib_eq_binet_of_vieta (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_ne_horadamComplexRootMinus hΔ)

/-- Real Binet-root form of `PowerSeries.mk (horadamLucas p q)`. -/
theorem mk_horadamLucas_real_eq_add_mk_pow {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    PowerSeries.mk (horadamLucas p q) =
      PowerSeries.mk (fun n ↦ horadamRootPlus p q ^ n) +
        PowerSeries.mk (fun n ↦ horadamRootMinus p q ^ n) :=
  mk_horadamLucas_eq_add_mk_pow_of_vieta (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ)

/-- Complex Binet-root form of `PowerSeries.mk (horadamLucas p q)`. -/
theorem mk_horadamLucas_complex_eq_add_mk_pow (p q : ℂ) :
    PowerSeries.mk (horadamLucas p q) =
      PowerSeries.mk (fun n ↦ horadamComplexRootPlus p q ^ n) +
        PowerSeries.mk (fun n ↦ horadamComplexRootMinus p q ^ n) :=
  mk_horadamLucas_eq_add_mk_pow_of_vieta (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)

end BinetPowerSeries

/-! ### Partial-sum generating function and partial fractions -/

section PartialSumsPowerSeries

variable {R : Type*} [CommRing R]

private lemma invOneSubPow_one_mul_one_sub_X :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
  have h := (PowerSeries.invOneSubPow R 1).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

private lemma coeff_invOneSubPow_one (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = 1 := by
  change PowerSeries.coeff n (PowerSeries.invOneSubPow R (0 + 1)).val = 1
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]; simp

/-- **General partial-sum generating function identity.** -/
theorem one_sub_X_mul_mk_partialSum (u : ℕ → R) :
    (1 - PowerSeries.X : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) = PowerSeries.mk u := by
  ext n; cases n with
  | zero => simp [sub_mul]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      Finset.sum_range_succ, add_sub_cancel_left]

/-- **Partial-sum generating function via `PowerSeries.invOneSubPow R 1`.** -/
theorem mk_partialSum_eq_invOneSubPow_mul (u : ℕ → R) :
    PowerSeries.mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * PowerSeries.mk u := by
  rw [← one_sub_X_mul_mk_partialSum u, ← mul_assoc, invOneSubPow_one_mul_one_sub_X, one_mul]

/-- Specialization of `one_sub_X_mul_mk_partialSum` to `horadamPartialSum a b p q`. -/
theorem one_sub_X_mul_mk_horadamPartialSum (a b p q : R) :
    (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.mk (horadam a b p q) := by
  have hfn : horadamPartialSum a b p q = fun n ↦ ∑ k ∈ Finset.range (n + 1), horadam a b p q k :=
    funext (horadamPartialSum_eq_sum_range a b p q)
  rw [hfn]; exact one_sub_X_mul_mk_partialSum (horadam a b p q)

/-- **Denominator-cleared generating function for `S(z)`.** -/
theorem one_sub_X_mul_horadamDenomPoly_mul_mk_horadamPartialSum (a b p q : R) :
    ((1 - PowerSeries.X) * (horadamDenomPoly p q : R⟦X⟧)) *
        PowerSeries.mk (horadamPartialSum a b p q) = (horadamNumPoly a b p q : R⟦X⟧) := by
  calc ((1 - PowerSeries.X) * (horadamDenomPoly p q : R⟦X⟧)) *
          PowerSeries.mk (horadamPartialSum a b p q)
      = (horadamDenomPoly p q : R⟦X⟧) *
          ((1 - PowerSeries.X) * PowerSeries.mk (horadamPartialSum a b p q)) := by ring
    _ = (horadamDenomPoly p q : R⟦X⟧) * PowerSeries.mk (horadam a b p q) := by
        rw [one_sub_X_mul_mk_horadamPartialSum]
    _ = (horadamNumPoly a b p q : R⟦X⟧) := coe_horadamDenomPoly_mul_mk_horadam a b p q

/-- **Rational generating function for `S(z)`.** -/
theorem mk_horadamPartialSum_eq (a b p q : R) :
    PowerSeries.mk (horadamPartialSum a b p q) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
        ((horadamNumPoly a b p q : R⟦X⟧) *
          (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧)) := by
  rw [← mk_horadam_eq a b p q, ← one_sub_X_mul_mk_horadamPartialSum a b p q, ← mul_assoc,
    invOneSubPow_one_mul_one_sub_X, one_mul]

/-- Polynomial identity underlying the two-term partial-fraction decomposition of `S(z)`. -/
theorem C_one_sub_mul_horadamNumPoly_eq (a b p q : R) :
    Polynomial.C (1 - p - q) * horadamNumPoly a b p q =
      Polynomial.C (a - p * a + b) * horadamDenomPoly p q +
        (Polynomial.C (-b - q * a) + Polynomial.C (q * (p * a - a - b)) * Polynomial.X) *
          (1 - Polynomial.X) := by
  rw [horadamNumPoly_def, horadamDenomPoly_def]
  simp only [map_sub, map_add, map_mul, map_one, map_neg]; ring

/-- **Division-free two-term partial-fraction decomposition of `S(z)`.** -/
theorem C_one_sub_mul_mk_horadamPartialSum_eq (a b p q : R) :
    PowerSeries.C (1 - p - q) * PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C (a - p * a + b) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) +
        (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) *
          (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by
  have hpoly :
      (PowerSeries.C (1 - p - q) : R⟦X⟧) * (horadamNumPoly a b p q : R⟦X⟧) =
        PowerSeries.C (a - p * a + b) * (horadamDenomPoly p q : R⟦X⟧) +
          (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) *
            (1 - PowerSeries.X) := by
    have h := congrArg (fun P : R[X] ↦ (P : R⟦X⟧)) (C_one_sub_mul_horadamNumPoly_eq a b p q)
    simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X] using h
  calc PowerSeries.C (1 - p - q) * PowerSeries.mk (horadamPartialSum a b p q)
      = (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
          ((PowerSeries.C (1 - p - q) * (horadamNumPoly a b p q : R⟦X⟧)) *
            (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧)) := by
        rw [mk_horadamPartialSum_eq]; ring
    _ = PowerSeries.C (a - p * a + b) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
            ((horadamDenomPoly p q : R⟦X⟧) *
              (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧)) +
          (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) *
            ((PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X)) *
            (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by rw [hpoly]; ring
    _ = PowerSeries.C (a - p * a + b) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) +
          (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) *
            (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧) := by
        rw [coe_horadamDenomPoly_mul_inv, invOneSubPow_one_mul_one_sub_X, mul_one, mul_one]

/-- **Division-free three-term basis decomposition of `S(z)` (rational-denominator form).** -/
theorem two_mul_one_sub_C_mul_mk_horadamPartialSum_eq_inv (a b p q : R) :
    PowerSeries.C (2 * (1 - p - q)) * PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C (2 * (a - p * a + b)) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) -
        PowerSeries.C (2 * q * a - p * q * a + 2 * q * b + p * b) *
          (PowerSeries.X * (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧)) -
        PowerSeries.C (q * a + b) *
          ((2 - PowerSeries.C p * PowerSeries.X) *
            (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : R⟦X⟧)) := by
  have h2 : PowerSeries.C (2 * (1 - p - q)) * PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C 2 *
        (PowerSeries.C (1 - p - q) * PowerSeries.mk (horadamPartialSum a b p q)) := by
    rw [← mul_assoc, ← map_mul]
  rw [h2, C_one_sub_mul_mk_horadamPartialSum_eq]
  have hsplit :
      PowerSeries.C 2 *
          (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) =
        -(PowerSeries.C (2 * q * a - p * q * a + 2 * q * b + p * b) * PowerSeries.X +
          PowerSeries.C (q * a + b) * (2 - PowerSeries.C p * PowerSeries.X)) := by
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat]; ring
  rw [mul_add, ← mul_assoc (PowerSeries.C 2), ← map_mul, ← mul_assoc (PowerSeries.C 2), hsplit]
  ring

/-- **Division-free three-term basis decomposition of `S(z)`.** -/
theorem two_mul_one_sub_C_mul_mk_horadamPartialSum_eq (a b p q : R) :
    PowerSeries.C (2 * (1 - p - q)) * PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C (2 * (a - p * a + b)) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) -
        PowerSeries.C (2 * q * a - p * q * a + 2 * q * b + p * b) *
          PowerSeries.mk (horadamFib p q) -
        PowerSeries.C (q * a + b) * PowerSeries.mk (horadamLucas p q) := by
  rw [mk_horadamFib_eq, mk_horadamLucas_eq]
  exact two_mul_one_sub_C_mul_mk_horadamPartialSum_eq_inv a b p q

end PartialSumsPowerSeries

section PartialSumsFieldPowerSeries

variable {K : Type*} [Field K]

/-- **Two-term partial-fraction decomposition of `S(z)` over a field `K`.** -/
theorem mk_horadamPartialSum_eq_partialFraction {p q : K} (hpq : 1 - p - q ≠ 0) (a b : K) :
    PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C ((a - p * a + b) / (1 - p - q)) * (PowerSeries.invOneSubPow K 1 : K⟦X⟧) +
        (PowerSeries.C (-b - q * a) + PowerSeries.C (q * (p * a - a - b)) * PowerSeries.X) *
          PowerSeries.C (1 - p - q)⁻¹ *
          (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : K⟦X⟧) := by
  have hmul : PowerSeries.C (1 - p - q)⁻¹ * PowerSeries.C (1 - p - q) = (1 : K⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hpq, map_one]
  have h := congrArg (PowerSeries.C (1 - p - q)⁻¹ * ·)
    (C_one_sub_mul_mk_horadamPartialSum_eq a b p q)
  rw [← mul_assoc, hmul, one_mul, mul_add] at h
  rw [h, div_eq_inv_mul]; simp only [map_mul, map_add, map_sub, map_neg]; ring

/-- **Three-term basis decomposition of `S(z)` over a field `K` (rational-denominator form).** -/
theorem mk_horadamPartialSum_eq_basis_inv {p q : K} (h2 : (2 : K) ≠ 0) (hpq : 1 - p - q ≠ 0)
    (a b : K) :
    PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C ((a - p * a + b) / (1 - p - q)) * (PowerSeries.invOneSubPow K 1 : K⟦X⟧) -
        PowerSeries.C ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (PowerSeries.X * (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : K⟦X⟧)) -
        PowerSeries.C ((q * a + b) / (2 * (1 - p - q))) *
          ((2 - PowerSeries.C p * PowerSeries.X) *
            (↑((isUnit_coe_horadamDenomPoly p q).unit⁻¹) : K⟦X⟧)) := by
  have hmul :
      PowerSeries.C (2 * (1 - p - q))⁻¹ * PowerSeries.C (2 * (1 - p - q)) = (1 : K⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero h2 hpq), map_one]
  have h := congrArg (PowerSeries.C (2 * (1 - p - q))⁻¹ * ·)
    (two_mul_one_sub_C_mul_mk_horadamPartialSum_eq_inv a b p q)
  rw [← mul_assoc, hmul, one_mul] at h
  have hc1 : (PowerSeries.C (2 * (1 - p - q))⁻¹ : K⟦X⟧) * PowerSeries.C (2 * (a - p * a + b)) =
      PowerSeries.C ((a - p * a + b) / (1 - p - q)) := by
    rw [← map_mul]; congr 1; field_simp [h2, hpq]
  have hc2 (c : K) : (PowerSeries.C (2 * (1 - p - q))⁻¹ : K⟦X⟧) * PowerSeries.C c =
      PowerSeries.C (c / (2 * (1 - p - q))) := by rw [← map_mul, div_eq_inv_mul]
  rw [h, mul_sub, mul_sub]
  congr 1
  · congr 1
    · rw [← mul_assoc, hc1]
    · rw [← mul_assoc, hc2]
  · rw [← mul_assoc, hc2]

/-- **Three-term basis decomposition of `S(z)` over a field `K`.** -/
theorem mk_horadamPartialSum_eq_basis {p q : K} (h2 : (2 : K) ≠ 0) (hpq : 1 - p - q ≠ 0)
    (a b : K) :
    PowerSeries.mk (horadamPartialSum a b p q) =
      PowerSeries.C ((a - p * a + b) / (1 - p - q)) * (PowerSeries.invOneSubPow K 1 : K⟦X⟧) -
        PowerSeries.C ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          PowerSeries.mk (horadamFib p q) -
        PowerSeries.C ((q * a + b) / (2 * (1 - p - q))) * PowerSeries.mk (horadamLucas p q) := by
  rw [mk_horadamFib_eq, mk_horadamLucas_eq]
  exact mk_horadamPartialSum_eq_basis_inv h2 hpq a b

end PartialSumsFieldPowerSeries

/-! ### Growth bounds and analytic convergent generating functions over `ℝ` and `ℂ` -/

section GrowthBounds

/-- Exponential growth bound `‖horadam a b p q n‖ ≤ max ‖a‖ ‖b‖ * (1 + ‖p‖ + ‖q‖) ^ n`. -/
theorem norm_horadam_le {E : Type*} [NormedRing E] (a b p q : E) (n : ℕ) :
    ‖horadam a b p q n‖ ≤ max ‖a‖ ‖b‖ * (1 + ‖p‖ + ‖q‖) ^ n := by
  set M : ℝ := max ‖a‖ ‖b‖
  set R : ℝ := 1 + ‖p‖ + ‖q‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg a)
  have hR : 1 ≤ R := by linarith [norm_nonneg p, norm_nonneg q]
  induction n using Nat.twoStepInduction with
  | zero => simp [M]
  | one =>
    simp only [horadam_one, pow_one]
    calc ‖b‖ ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * R := mul_le_mul_of_nonneg_left hR hM
  | more n ih0 ih1 =>
    rw [horadam_add_two]
    have hpow : R ^ n ≤ R ^ (n + 1) := pow_le_pow_right₀ hR (Nat.le_succ n)
    have hstep : ‖p * horadam a b p q (n + 1) + q * horadam a b p q n‖ ≤
        ‖p‖ * (M * R ^ (n + 1)) + ‖q‖ * (M * R ^ n) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih1 (norm_nonneg p)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih0 (norm_nonneg q))))
    calc ‖p * horadam a b p q (n + 1) + q * horadam a b p q n‖
        ≤ ‖p‖ * (M * R ^ (n + 1)) + ‖q‖ * (M * R ^ n) := hstep
      _ ≤ ‖p‖ * (M * R ^ (n + 1)) + ‖q‖ * (M * R ^ (n + 1)) := by gcongr
      _ = (‖p‖ + ‖q‖) * (M * R ^ (n + 1)) := by ring
      _ ≤ R * (M * R ^ (n + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M * R ^ (n + 2) := by rw [pow_succ]; ring

/-- Exponential growth bound `‖horadamPartialSum a b p q n‖ ≤ max ‖a‖ ‖b‖ * (2 * R) ^ n`. -/
theorem norm_horadamPartialSum_le {E : Type*} [NormedRing E] (a b p q : E) (n : ℕ) :
    ‖horadamPartialSum a b p q n‖ ≤ max ‖a‖ ‖b‖ * (2 * (1 + ‖p‖ + ‖q‖)) ^ n := by
  set M : ℝ := max ‖a‖ ‖b‖
  set R : ℝ := 1 + ‖p‖ + ‖q‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg a)
  have hR : 1 ≤ R := by linarith [norm_nonneg p, norm_nonneg q]
  have hsum_le : ‖horadamPartialSum a b p q n‖ ≤ ∑ k ∈ Finset.range (n + 1), M * R ^ k := by
    rw [horadamPartialSum_eq_sum_range]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_horadam_le a b p q k)
  have hterm_le :
      ∑ k ∈ Finset.range (n + 1), M * R ^ k ≤ ∑ _k ∈ Finset.range (n + 1), M * R ^ n :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hM
  have hnat : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
  calc ‖horadamPartialSum a b p q n‖
      ≤ ∑ _k ∈ Finset.range (n + 1), M * R ^ n := hsum_le.trans hterm_le
    _ = ((n + 1 : ℕ) : ℝ) * (M * R ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * (M * R ^ n) := by gcongr
    _ = M * (2 * R) ^ n := by rw [mul_pow]; ring

/-- Real absolute-value growth bound for `horadam a b p q n`. -/
theorem abs_horadam_le (a b p q : ℝ) (n : ℕ) :
    |horadam a b p q n| ≤ max |a| |b| * (1 + |p| + |q|) ^ n := by
  simpa only [Real.norm_eq_abs] using norm_horadam_le a b p q n

/-- Real absolute-value growth bound for `horadamPartialSum a b p q n`. -/
theorem abs_horadamPartialSum_le (a b p q : ℝ) (n : ℕ) :
    |horadamPartialSum a b p q n| ≤ max |a| |b| * (2 * (1 + |p| + |q|)) ^ n := by
  simpa only [Real.norm_eq_abs] using norm_horadamPartialSum_le a b p q n

end GrowthBounds

section AnalyticGeneratingFunctions

/-- Nonvanishing of `1 - p * z - q * z ^ 2` inside `‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹`. -/
theorem horadamDenom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {p q z : 𝕜}
    (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) : 1 - p * z - q * z ^ 2 ≠ 0 := by
  set R : ℝ := 1 + ‖p‖ + ‖q‖
  have hR1 : 1 ≤ R := by linarith [norm_nonneg p, norm_nonneg q]
  have hRpos : 0 < R := by linarith
  have hRz : R * ‖z‖ < 1 := by rw [mul_comm, ← lt_div_iff₀ hRpos, one_div]; exact hz
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  have hzsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have hbound : ‖p * z + q * z ^ 2‖ < 1 := by
    calc ‖p * z + q * z ^ 2‖ ≤ ‖p * z‖ + ‖q * z ^ 2‖ := norm_add_le _ _
      _ = ‖p‖ * ‖z‖ + ‖q‖ * ‖z‖ ^ 2 := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖p‖ * ‖z‖ + ‖q‖ * ‖z‖ := by gcongr
      _ = (‖p‖ + ‖q‖) * ‖z‖ := by ring
      _ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      _ < 1 := hRz
  intro h0; have heq : p * z + q * z ^ 2 = 1 := by linear_combination -h0
  rw [heq, norm_one] at hbound; exact lt_irrefl 1 hbound

private lemma norm_lt_inv_of_norm_lt_two_mul_inv {𝕜 : Type*} [NormedField 𝕜] {p q z : 𝕜}
    (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹ :=
  hz.trans_le (inv_anti₀ (by positivity) (by linarith [norm_nonneg p, norm_nonneg q]))

private lemma one_sub_ne_zero_of_norm_lt_two_mul_inv {𝕜 : Type*} [NormedField 𝕜] {p q z : 𝕜}
    (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) : 1 - z ≠ 0 := by
  have hinv : (2 * (1 + ‖p‖ + ‖q‖))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith [norm_nonneg p, norm_nonneg q]
  have hz1 : ‖z‖ < 1 := hz.trans hinv
  intro h0; have heq : z = 1 := by linear_combination -h0
  rw [heq, norm_one] at hz1; exact lt_irrefl 1 hz1

private lemma summable_mul_pow_of_norm_le {𝕜 : Type*} [NormedField 𝕜] {u : ℕ → 𝕜} {M R : ℝ}
    (hR : 0 < R) (hu : ∀ k, ‖u k‖ ≤ M * R ^ k) {z : 𝕜} (hz : ‖z‖ < R⁻¹) :
    Summable fun k : ℕ ↦ ‖u k * z ^ k‖ := by
  have hRz_lt : R * ‖z‖ < 1 := by rw [mul_comm, ← lt_div_iff₀ hR, one_div]; exact hz
  have hgeom : Summable fun k : ℕ ↦ M * (R * ‖z‖) ^ k :=
    (summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg z)) hRz_lt).mul_left M
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖u k‖ * ‖z‖ ^ k ≤ (M * R ^ k) * ‖z‖ ^ k :=
      mul_le_mul_of_nonneg_right (hu k) (by positivity)
    _ = M * (R ^ k * ‖z‖ ^ k) := by ring

private lemma partialFraction_alg {𝕜 : Type*} [Field 𝕜] {a b p q z : 𝕜}
    (h1z : 1 - z ≠ 0) (hden : 1 - p * z - q * z ^ 2 ≠ 0) (hpq : 1 - p - q ≠ 0) :
    (1 / (1 - z)) * ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2)) =
      ((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) +
        ((-b - q * a + q * z * (p * a - a - b)) / (1 - p - q)) *
          (1 / (1 - p * z - q * z ^ 2)) := by
  have hden' : 1 - z * p - z ^ 2 * q ≠ 0 := fun h ↦ hden (by linear_combination h)
  field_simp [h1z, hden, hden', hpq]; ring

section CompleteField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- **Absolute summability of `W(z)`.** -/
theorem summable_horadam_mul_pow (a b p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    Summable fun k : ℕ ↦ horadam a b p q k * z ^ k :=
  (summable_mul_pow_of_norm_le (by positivity) (norm_horadam_le a b p q) hz).of_norm

/-- **Convergent generating function for `W(z)` (`HasSum`).** -/
theorem hasSum_horadam_mul_pow (a b p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    HasSum (fun k : ℕ ↦ horadam a b p q k * z ^ k)
      ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2)) := by
  have hs0 := summable_horadam_mul_pow a b p q hz
  have hs1 := (summable_nat_add_iff 1).mpr hs0
  have hs2 := (summable_nat_add_iff 2).mpr hs0
  set W := ∑' k : ℕ, horadam a b p q k * z ^ k
  have h1 : W = a + b * z + ∑' k : ℕ, horadam a b p q (k + 2) * z ^ (k + 2) := by
    change (∑' k : ℕ, horadam a b p q k * z ^ k) = _
    rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp only [horadam_zero, pow_zero, mul_one, horadam_one, zero_add, pow_one]; ring
  have hp : p * z * W = p * a * z + ∑' k : ℕ, p * horadam a b p q (k + 1) * z ^ (k + 2) := by
    change p * z * (∑' k : ℕ, horadam a b p q k * z ^ k) = _
    rw [hs0.tsum_eq_zero_add, horadam_zero, pow_zero, mul_one, mul_add, ← hs1.tsum_mul_left]
    congr 1; · ring
    · exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  have hq : q * z ^ 2 * W = ∑' k : ℕ, q * horadam a b p q k * z ^ (k + 2) := by
    change q * z ^ 2 * (∑' k : ℕ, horadam a b p q k * z ^ k) = _
    rw [← hs0.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring
  have hsp : Summable fun k : ℕ ↦ p * horadam a b p q (k + 1) * z ^ (k + 2) :=
    (hs1.mul_left (p * z)).congr fun k ↦ by rw [pow_succ']; ring
  have hsq : Summable fun k : ℕ ↦ q * horadam a b p q k * z ^ (k + 2) :=
    (hs0.mul_left (q * z ^ 2)).congr fun k ↦ by rw [pow_add]; ring
  have hrec : (∑' k : ℕ, horadam a b p q (k + 2) * z ^ (k + 2)) -
      (∑' k : ℕ, p * horadam a b p q (k + 1) * z ^ (k + 2)) -
      (∑' k : ℕ, q * horadam a b p q k * z ^ (k + 2)) = 0 := by
    rw [← hs2.tsum_sub hsp, ← (hs2.sub hsp).tsum_sub hsq]
    have hz0 : (fun k : ℕ ↦ horadam a b p q (k + 2) * z ^ (k + 2) -
        p * horadam a b p q (k + 1) * z ^ (k + 2) - q * horadam a b p q k * z ^ (k + 2)) =
        fun _ ↦ 0 := by funext k; rw [horadam_add_two]; ring
    rw [hz0, tsum_zero]
  have hmul : (1 - p * z - q * z ^ 2) * W = a + z * (b - p * a) := by
    calc (1 - p * z - q * z ^ 2) * W = W - p * z * W - q * z ^ 2 * W := by ring
      _ = (a + b * z - p * a * z) + ((∑' k : ℕ, horadam a b p q (k + 2) * z ^ (k + 2)) -
            (∑' k : ℕ, p * horadam a b p q (k + 1) * z ^ (k + 2)) -
            (∑' k : ℕ, q * horadam a b p q k * z ^ (k + 2))) := by
          nth_rw 1 [h1]; rw [hp, hq]; ring
      _ = a + z * (b - p * a) := by rw [hrec]; ring
  have htsum : W = (a + z * (b - p * a)) / (1 - p * z - q * z ^ 2) :=
    (eq_div_iff (horadamDenom_ne_zero hz)).mpr (by rw [mul_comm]; exact hmul)
  exact htsum ▸ hs0.hasSum

/-- **Convergent generating function for `W(z)` (`tsum` form).** -/
theorem tsum_horadam_mul_pow (a b p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    (∑' k : ℕ, horadam a b p q k * z ^ k) = (a + z * (b - p * a)) / (1 - p * z - q * z ^ 2) :=
  (hasSum_horadam_mul_pow a b p q hz).tsum_eq

/-- **Absolute summability of `F(z)`.** -/
theorem summable_horadamFib_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    Summable fun k : ℕ ↦ horadamFib p q k * z ^ k := by
  simpa only [horadamFib_apply] using summable_horadam_mul_pow 0 1 p q hz

/-- **Convergent generating function for `F(z)` (`HasSum`).** -/
theorem hasSum_horadamFib_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    HasSum (fun k : ℕ ↦ horadamFib p q k * z ^ k) (z / (1 - p * z - q * z ^ 2)) := by
  simpa only [horadamFib_apply, zero_add, mul_zero, sub_zero, mul_one] using
    hasSum_horadam_mul_pow 0 1 p q hz

/-- **Convergent generating function for `F(z)` (`tsum` form).** -/
theorem tsum_horadamFib_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    (∑' k : ℕ, horadamFib p q k * z ^ k) = z / (1 - p * z - q * z ^ 2) :=
  (hasSum_horadamFib_mul_pow p q hz).tsum_eq

/-- **Absolute summability of `L(z)`.** -/
theorem summable_horadamLucas_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    Summable fun k : ℕ ↦ horadamLucas p q k * z ^ k := by
  simpa only [horadamLucas_apply] using summable_horadam_mul_pow 2 p p q hz

/-- **Convergent generating function for `L(z)` (`HasSum`).** -/
theorem hasSum_horadamLucas_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    HasSum (fun k : ℕ ↦ horadamLucas p q k * z ^ k) ((2 - p * z) / (1 - p * z - q * z ^ 2)) := by
  have h := hasSum_horadam_mul_pow 2 p p q hz
  have hnum : (2 : 𝕜) + z * (p - p * 2) = 2 - p * z := by ring
  simpa only [horadamLucas_apply, hnum] using h

/-- **Convergent generating function for `L(z)` (`tsum` form).** -/
theorem tsum_horadamLucas_mul_pow (p q : 𝕜) {z : 𝕜} (hz : ‖z‖ < (1 + ‖p‖ + ‖q‖)⁻¹) :
    (∑' k : ℕ, horadamLucas p q k * z ^ k) = (2 - p * z) / (1 - p * z - q * z ^ 2) :=
  (hasSum_horadamLucas_mul_pow p q hz).tsum_eq

/-- **Absolute summability of `S(z)`.** -/
theorem summable_horadamPartialSum_mul_pow (a b p q : 𝕜) {z : 𝕜}
    (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    Summable fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k :=
  (summable_mul_pow_of_norm_le (by positivity) (norm_horadamPartialSum_le a b p q) hz).of_norm

/-- **Convergent generating function for `S(z)` (`HasSum`).** -/
theorem hasSum_horadamPartialSum_mul_pow (a b p q : 𝕜) {z : 𝕜}
    (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      ((1 / (1 - z)) * ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2))) := by
  have hz' := norm_lt_inv_of_norm_lt_two_mul_inv hz
  have hs0 := summable_horadamPartialSum_mul_pow a b p q hz
  have hs1 := (summable_nat_add_iff 1).mpr hs0
  have hw0 := summable_horadam_mul_pow a b p q hz'
  set S := ∑' k : ℕ, horadamPartialSum a b p q k * z ^ k
  have hS : S = a + ∑' k : ℕ, horadamPartialSum a b p q (k + 1) * z ^ (k + 1) := by
    change (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) = _
    rw [hs0.tsum_eq_zero_add, horadamPartialSum_zero, pow_zero, mul_one]
  have hzS : z * S = ∑' k : ℕ, horadamPartialSum a b p q k * z ^ (k + 1) := by
    change z * (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) = _
    rw [← hs0.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  have hzS_sum : Summable fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ (k + 1) :=
    (hs0.mul_left z).congr fun k ↦ by rw [pow_succ']; ring
  have hdiff : (∑' k : ℕ, horadamPartialSum a b p q (k + 1) * z ^ (k + 1)) -
      (∑' k : ℕ, horadamPartialSum a b p q k * z ^ (k + 1)) =
      ∑' k : ℕ, horadam a b p q (k + 1) * z ^ (k + 1) := by
    rw [← hs1.tsum_sub hzS_sum]; exact tsum_congr fun k ↦ by rw [horadamPartialSum_succ]; ring
  have hstep : (1 - z) * S = ∑' k : ℕ, horadam a b p q k * z ^ k := by
    calc (1 - z) * S = S - z * S := by ring
      _ = a + ((∑' k : ℕ, horadamPartialSum a b p q (k + 1) * z ^ (k + 1)) -
            (∑' k : ℕ, horadamPartialSum a b p q k * z ^ (k + 1))) := by
          nth_rw 1 [hS]; rw [hzS, add_sub_assoc]
      _ = a + ∑' k : ℕ, horadam a b p q (k + 1) * z ^ (k + 1) := by rw [hdiff]
      _ = ∑' k : ℕ, horadam a b p q k * z ^ k := by
          rw [hw0.tsum_eq_zero_add, horadam_zero, pow_zero, mul_one]
  have h1z := one_sub_ne_zero_of_norm_lt_two_mul_inv hz
  have htsum : S = (1 / (1 - z)) * ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2)) := by
    apply mul_left_cancel₀ h1z
    rw [hstep, tsum_horadam_mul_pow a b p q hz', ← mul_assoc, mul_one_div_cancel h1z, one_mul]
  exact htsum ▸ hs0.hasSum

/-- **Convergent generating function for `S(z)` (`tsum` form).** -/
theorem tsum_horadamPartialSum_mul_pow (a b p q : 𝕜) {z : 𝕜}
    (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) =
      (1 / (1 - z)) * ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2)) :=
  (hasSum_horadamPartialSum_mul_pow a b p q hz).tsum_eq

/-- **Convergent two-term partial-fraction expansion for `S(z)` (`HasSum`).** -/
theorem hasSum_horadamPartialSum_mul_pow_partialFraction (a b : 𝕜) {p q : 𝕜}
    (hpq : 1 - p - q ≠ 0) {z : 𝕜} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      (((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) +
        ((-b - q * a + q * z * (p * a - a - b)) / (1 - p - q)) *
          (1 / (1 - p * z - q * z ^ 2))) := by
  rw [← partialFraction_alg (one_sub_ne_zero_of_norm_lt_two_mul_inv hz)
    (horadamDenom_ne_zero (norm_lt_inv_of_norm_lt_two_mul_inv hz)) hpq]
  exact hasSum_horadamPartialSum_mul_pow a b p q hz

/-- **Convergent two-term partial-fraction expansion for `S(z)` (`tsum` form).** -/
theorem tsum_horadamPartialSum_mul_pow_partialFraction (a b : 𝕜) {p q : 𝕜}
    (hpq : 1 - p - q ≠ 0) {z : 𝕜} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) =
      ((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) +
        ((-b - q * a + q * z * (p * a - a - b)) / (1 - p - q)) *
          (1 / (1 - p * z - q * z ^ 2)) :=
  (hasSum_horadamPartialSum_mul_pow_partialFraction a b hpq hz).tsum_eq

/-- **Convergent three-term `F(z)`/`L(z)` decomposition for `S(z)` (`HasSum`).** -/
theorem hasSum_horadamPartialSum_mul_pow_basis (h2 : (2 : 𝕜) ≠ 0) (a b : 𝕜) {p q : 𝕜}
    (hpq : 1 - p - q ≠ 0) {z : 𝕜} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      (((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (z / (1 - p * z - q * z ^ 2)) -
        ((q * a + b) / (2 * (1 - p - q))) * ((2 - p * z) / (1 - p * z - q * z ^ 2))) := by
  have hpart : (-b - q * a + q * z * (p * a - a - b)) / (1 - p - q) =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * z -
        ((q * a + b) / (2 * (1 - p - q))) * (2 - p * z) := by
    field_simp [h2, hpq]; ring
  have heq : ((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) +
        ((-b - q * a + q * z * (p * a - a - b)) / (1 - p - q)) *
          (1 / (1 - p * z - q * z ^ 2)) =
      ((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (z / (1 - p * z - q * z ^ 2)) -
        ((q * a + b) / (2 * (1 - p - q))) * ((2 - p * z) / (1 - p * z - q * z ^ 2)) := by
    rw [hpart]; ring
  rw [← heq]; exact hasSum_horadamPartialSum_mul_pow_partialFraction a b hpq hz

/-- **Convergent three-term `F(z)`/`L(z)` decomposition for `S(z)` (`tsum` form).** -/
theorem tsum_horadamPartialSum_mul_pow_basis (h2 : (2 : 𝕜) ≠ 0) (a b : 𝕜) {p q : 𝕜}
    (hpq : 1 - p - q ≠ 0) {z : 𝕜} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) =
      ((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (z / (1 - p * z - q * z ^ 2)) -
        ((q * a + b) / (2 * (1 - p - q))) * ((2 - p * z) / (1 - p * z - q * z ^ 2)) :=
  (hasSum_horadamPartialSum_mul_pow_basis h2 a b hpq hz).tsum_eq

/-- **Convergent `tsum` relation between `S(z)`, `(1 - z)⁻¹`, `F(z)`, and `L(z)`.** -/
theorem tsum_horadamPartialSum_eq_tsum_basis (h2 : (2 : 𝕜) ≠ 0) (a b : 𝕜) {p q : 𝕜}
    (hpq : 1 - p - q ≠ 0) {z : 𝕜} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    (∑' k : ℕ, horadamPartialSum a b p q k * z ^ k) =
      ((a - p * a + b) / (1 - p - q)) * (∑' k : ℕ, z ^ k) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (∑' k : ℕ, horadamFib p q k * z ^ k) -
        ((q * a + b) / (2 * (1 - p - q))) * (∑' k : ℕ, horadamLucas p q k * z ^ k) := by
  have hz' := norm_lt_inv_of_norm_lt_two_mul_inv hz
  have h1 : ‖z‖ < 1 :=
    hz'.trans_le (inv_le_one_of_one_le₀ (by linarith [norm_nonneg p, norm_nonneg q]))
  rw [tsum_geometric_of_norm_lt_one h1, ← one_div, tsum_horadamFib_mul_pow p q hz',
    tsum_horadamLucas_mul_pow p q hz']
  exact tsum_horadamPartialSum_mul_pow_basis h2 a b hpq hz

end CompleteField

/-- Real `HasSum` specialization of `hasSum_horadam_mul_pow` using `|·|`. -/
theorem hasSum_horadam_mul_pow_real (a b p q : ℝ) {z : ℝ} (hz : |z| < (1 + |p| + |q|)⁻¹) :
    HasSum (fun k : ℕ ↦ horadam a b p q k * z ^ k)
      ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2)) :=
  hasSum_horadam_mul_pow a b p q (by simpa only [Real.norm_eq_abs] using hz)

/-- Real `HasSum` specialization of `hasSum_horadamFib_mul_pow` using `|·|`. -/
theorem hasSum_horadamFib_mul_pow_real (p q : ℝ) {z : ℝ} (hz : |z| < (1 + |p| + |q|)⁻¹) :
    HasSum (fun k : ℕ ↦ horadamFib p q k * z ^ k) (z / (1 - p * z - q * z ^ 2)) :=
  hasSum_horadamFib_mul_pow p q (by simpa only [Real.norm_eq_abs] using hz)

/-- Real `HasSum` specialization of `hasSum_horadamLucas_mul_pow` using `|·|`. -/
theorem hasSum_horadamLucas_mul_pow_real (p q : ℝ) {z : ℝ} (hz : |z| < (1 + |p| + |q|)⁻¹) :
    HasSum (fun k : ℕ ↦ horadamLucas p q k * z ^ k) ((2 - p * z) / (1 - p * z - q * z ^ 2)) :=
  hasSum_horadamLucas_mul_pow p q (by simpa only [Real.norm_eq_abs] using hz)

/-- Real `HasSum` specialization of `hasSum_horadamPartialSum_mul_pow` using `|·|`. -/
theorem hasSum_horadamPartialSum_mul_pow_real (a b p q : ℝ) {z : ℝ}
    (hz : |z| < (2 * (1 + |p| + |q|))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      ((1 / (1 - z)) * ((a + z * (b - p * a)) / (1 - p * z - q * z ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow a b p q (by simpa only [Real.norm_eq_abs] using hz)

/-- Real `HasSum` specialization of `hasSum_horadamPartialSum_mul_pow_partialFraction`. -/
theorem hasSum_horadamPartialSum_mul_pow_partialFraction_real (a b : ℝ) {p q : ℝ}
    (hpq : 1 - p - q ≠ 0) {z : ℝ} (hz : |z| < (2 * (1 + |p| + |q|))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      (((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) +
        ((-b - q * a + q * z * (p * a - a - b)) / (1 - p - q)) *
          (1 / (1 - p * z - q * z ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow_partialFraction a b hpq
    (by simpa only [Real.norm_eq_abs] using hz)

/-- Real `HasSum` specialization of `hasSum_horadamPartialSum_mul_pow_basis`. -/
theorem hasSum_horadamPartialSum_mul_pow_basis_real (a b : ℝ) {p q : ℝ} (hpq : 1 - p - q ≠ 0)
    {z : ℝ} (hz : |z| < (2 * (1 + |p| + |q|))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      (((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (z / (1 - p * z - q * z ^ 2)) -
        ((q * a + b) / (2 * (1 - p - q))) * ((2 - p * z) / (1 - p * z - q * z ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow_basis two_ne_zero a b hpq
    (by simpa only [Real.norm_eq_abs] using hz)

/-- Complex `HasSum` specialization of `hasSum_horadamPartialSum_mul_pow_basis`. -/
theorem hasSum_horadamPartialSum_mul_pow_basis_complex (a b : ℂ) {p q : ℂ} (hpq : 1 - p - q ≠ 0)
    {z : ℂ} (hz : ‖z‖ < (2 * (1 + ‖p‖ + ‖q‖))⁻¹) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b p q k * z ^ k)
      (((a - p * a + b) / (1 - p - q)) * (1 / (1 - z)) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (z / (1 - p * z - q * z ^ 2)) -
        ((q * a + b) / (2 * (1 - p - q))) * ((2 - p * z) / (1 - p * z - q * z ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow_basis two_ne_zero a b hpq hz

end AnalyticGeneratingFunctions

/-! ### Sum-free closed-form representations for `S_n` and `S_{n+m} - S_{n-1}` -/

section SumFreeCommRing

variable {R : Type*} [CommRing R]

/-- **Division-free sum-free closed form for `S_n`.** -/
theorem two_mul_one_sub_mul_horadamPartialSum (a b p q : R) (n : ℕ) :
    2 * (1 - p - q) * horadamPartialSum a b p q n =
      2 * (a - p * a + b) -
        (2 * q * a - p * q * a + 2 * q * b + p * b) * horadamFib p q n -
        (q * a + b) * horadamLucas p q n := by
  have h := congrArg (PowerSeries.coeff n)
    (two_mul_one_sub_C_mul_mk_horadamPartialSum_eq a b p q)
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, coeff_invOneSubPow_one,
    mul_one] at h; exact h

/-- **Unconditional shifted division-free sum-free closed form for `horadamWindowSum`.** -/
theorem two_mul_one_sub_mul_horadamWindowSum_succ (a b p q : R) (n m : ℕ) :
    2 * (1 - p - q) * horadamWindowSum a b p q (n + 1) m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) *
          (horadamFib p q (n + 1 + m) - horadamFib p q n)) -
        (q * a + b) * (horadamLucas p q (n + 1 + m) - horadamLucas p q n) := by
  rw [horadamWindowSum_succ_left, mul_sub, two_mul_one_sub_mul_horadamPartialSum,
    two_mul_one_sub_mul_horadamPartialSum]; ring

/-- **Division-free sum-free closed form for `horadamWindowSum` (`1 ≤ n`).** -/
theorem two_mul_one_sub_mul_horadamWindowSum (a b p q : R) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    2 * (1 - p - q) * horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1))) -
        (q * a + b) * (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa using two_mul_one_sub_mul_horadamWindowSum_succ a b p q k m

/-- **Division-free sum-free closed form for `S_{n + m} - S_{n - 1}` (`1 ≤ n`).** -/
theorem two_mul_one_sub_mul_horadamPartialSum_sub (a b p q : R) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    2 * (1 - p - q) *
        (horadamPartialSum a b p q (n + m) - horadamPartialSum a b p q (n - 1)) =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1))) -
        (q * a + b) * (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) := by
  rw [← horadamWindowSum_eq_sub a b p q hn m]
  exact two_mul_one_sub_mul_horadamWindowSum a b p q hn m

end SumFreeCommRing

section SumFreeField

variable {K : Type*} [Field K]

/-- **Sum-free closed form for `S_n` over a field `K`.** -/
theorem horadamPartialSum_eq (h2 : (2 : K) ≠ 0) {p q : K} (hpq : 1 - p - q ≠ 0) (a b : K)
    (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * horadamFib p q n -
        ((q * a + b) / (2 * (1 - p - q))) * horadamLucas p q n := by
  have h := congrArg (PowerSeries.coeff n) (mk_horadamPartialSum_eq_basis h2 hpq a b)
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, coeff_invOneSubPow_one,
    mul_one] at h; exact h

/-- **Binet-root sum-free closed form for `S_n` over a field `K`.** -/
theorem horadamPartialSum_eq_binet_of_vieta (h2 : (2 : K) ≠ 0) (a b : K) {p q lam mu : K}
    (hpq : 1 - p - q ≠ 0) (hsum : lam + mu = p) (hmul : lam * mu = -q) (hne : lam ≠ mu)
    (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((lam ^ n - mu ^ n) / (lam - mu)) -
        ((q * a + b) / (2 * (1 - p - q))) * (lam ^ n + mu ^ n) := by
  rw [horadamPartialSum_eq h2 hpq a b n, horadamFib_eq_div_of_vieta hsum hmul hne n,
    horadamLucas_eq_add_pow_of_vieta hsum hmul n]

/-- **Sum-free closed form for `horadamWindowSum` over a field `K` (`1 ≤ n`).** -/
theorem horadamWindowSum_eq (h2 : (2 : K) ≠ 0) {p q : K} (hpq : 1 - p - q ≠ 0) (a b : K)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) := by
  rw [horadamWindowSum_eq_sub a b p q hn m, horadamPartialSum_eq h2 hpq a b (n + m),
    horadamPartialSum_eq h2 hpq a b (n - 1)]; ring

/-- **Sum-free closed form for `S_{n + m} - S_{n - 1}` over a field `K` (`1 ≤ n`).** -/
theorem horadamPartialSum_sub_eq (h2 : (2 : K) ≠ 0) {p q : K} (hpq : 1 - p - q ≠ 0) (a b : K)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamPartialSum a b p q (n + m) - horadamPartialSum a b p q (n - 1) =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) := by
  rw [← horadamWindowSum_eq_sub a b p q hn m]; exact horadamWindowSum_eq h2 hpq a b hn m

/-- **Binet-root sum-free closed form for `horadamWindowSum` over a field `K` (`1 ≤ n`).** -/
theorem horadamWindowSum_eq_binet_of_vieta (h2 : (2 : K) ≠ 0) (a b : K) {p q lam mu : K}
    (hpq : 1 - p - q ≠ 0) (hsum : lam + mu = p) (hmul : lam * mu = -q) (hne : lam ≠ mu)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((lam ^ (n + m) - mu ^ (n + m)) / (lam - mu) -
            (lam ^ (n - 1) - mu ^ (n - 1)) / (lam - mu)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          ((lam ^ (n + m) + mu ^ (n + m)) - (lam ^ (n - 1) + mu ^ (n - 1))) := by
  rw [horadamWindowSum_eq h2 hpq a b hn m, horadamFib_eq_div_of_vieta hsum hmul hne (n + m),
    horadamFib_eq_div_of_vieta hsum hmul hne (n - 1),
    horadamLucas_eq_add_pow_of_vieta hsum hmul (n + m),
    horadamLucas_eq_add_pow_of_vieta hsum hmul (n - 1)]

/-- **Bilateral `n = 0` extension of the window-sum formula** using `F_{-1} = 1 / q` and
`L_{-1} = -p / q`. -/
theorem horadamWindowSum_zero_left_eq_bilateral (h2 : (2 : K) ≠ 0) {p q : K}
    (hpq : 1 - p - q ≠ 0) (hq : q ≠ 0) (a b : K) (m : ℕ) :
    horadamWindowSum a b p q 0 m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q m - 1 / q) -
        ((q * a + b) / (2 * (1 - p - q))) * (horadamLucas p q m - (-p / q)) := by
  rw [horadamWindowSum_zero_left, horadamPartialSum_eq h2 hpq a b m]
  have hc : (a - p * a + b) / (1 - p - q) =
      ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * (1 / q) +
        ((q * a + b) / (2 * (1 - p - q))) * (-p / q) := by
    field_simp [h2, hpq, hq]; ring
  rw [hc]; ring

end SumFreeField

section SumFreeSpecializations

/-- Real sum-free closed form for `horadamPartialSum a b p q n`. -/
theorem horadamPartialSum_real_eq (a b : ℝ) {p q : ℝ} (hpq : 1 - p - q ≠ 0) (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * horadamFib p q n -
        ((q * a + b) / (2 * (1 - p - q))) * horadamLucas p q n :=
  horadamPartialSum_eq two_ne_zero hpq a b n

/-- Complex sum-free closed form for `horadamPartialSum a b p q n`. -/
theorem horadamPartialSum_complex_eq (a b : ℂ) {p q : ℂ} (hpq : 1 - p - q ≠ 0) (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * horadamFib p q n -
        ((q * a + b) / (2 * (1 - p - q))) * horadamLucas p q n :=
  horadamPartialSum_eq two_ne_zero hpq a b n

/-- Rational sum-free closed form for `horadamPartialSum a b p q n`. -/
theorem horadamPartialSum_rat_eq (a b : ℚ) {p q : ℚ} (hpq : 1 - p - q ≠ 0) (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) * horadamFib p q n -
        ((q * a + b) / (2 * (1 - p - q))) * horadamLucas p q n :=
  horadamPartialSum_eq two_ne_zero hpq a b n

/-- Real hyperbolic Binet-root closed form for `horadamPartialSum a b p q n`. -/
theorem horadamPartialSum_real_eq_binet (a b : ℝ) {p q : ℝ} (hpq : 1 - p - q ≠ 0)
    (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((horadamRootPlus p q ^ n - horadamRootMinus p q ^ n) /
            (horadamRootPlus p q - horadamRootMinus p q)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamRootPlus p q ^ n + horadamRootMinus p q ^ n) :=
  horadamPartialSum_eq_binet_of_vieta two_ne_zero a b hpq
    (horadamRootPlus_add_horadamRootMinus p q) (horadamRootPlus_mul_horadamRootMinus hΔ.le)
    (horadamRootPlus_ne_horadamRootMinus hΔ) n

/-- Complex distinct-root Binet-root closed form for `horadamPartialSum a b p q n`. -/
theorem horadamPartialSum_complex_eq_binet (a b : ℂ) {p q : ℂ} (hpq : 1 - p - q ≠ 0)
    (hΔ : p ^ 2 + 4 * q ≠ 0) (n : ℕ) :
    horadamPartialSum a b p q n =
      (a - p * a + b) / (1 - p - q) -
        ((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((horadamComplexRootPlus p q ^ n - horadamComplexRootMinus p q ^ n) /
            (horadamComplexRootPlus p q - horadamComplexRootMinus p q)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamComplexRootPlus p q ^ n + horadamComplexRootMinus p q ^ n) :=
  horadamPartialSum_eq_binet_of_vieta two_ne_zero a b hpq
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_ne_horadamComplexRootMinus hΔ) n

/-- Real sum-free closed form for `horadamWindowSum a b p q n m` (`1 ≤ n`). -/
theorem horadamWindowSum_real_eq (a b : ℝ) {p q : ℝ} (hpq : 1 - p - q ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) :=
  horadamWindowSum_eq two_ne_zero hpq a b hn m

/-- Complex sum-free closed form for `horadamWindowSum a b p q n m` (`1 ≤ n`). -/
theorem horadamWindowSum_complex_eq (a b : ℂ) {p q : ℂ} (hpq : 1 - p - q ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) :=
  horadamWindowSum_eq two_ne_zero hpq a b hn m

/-- Rational sum-free closed form for `horadamWindowSum a b p q n m` (`1 ≤ n`). -/
theorem horadamWindowSum_rat_eq (a b : ℚ) {p q : ℚ} (hpq : 1 - p - q ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          (horadamFib p q (n + m) - horadamFib p q (n - 1)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          (horadamLucas p q (n + m) - horadamLucas p q (n - 1)) :=
  horadamWindowSum_eq two_ne_zero hpq a b hn m

/-- Real hyperbolic Binet-root closed form for `horadamWindowSum a b p q n m` (`1 ≤ n`). -/
theorem horadamWindowSum_real_eq_binet (a b : ℝ) {p q : ℝ} (hpq : 1 - p - q ≠ 0)
    (hΔ : 0 < p ^ 2 + 4 * q) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((horadamRootPlus p q ^ (n + m) - horadamRootMinus p q ^ (n + m)) /
              (horadamRootPlus p q - horadamRootMinus p q) -
            (horadamRootPlus p q ^ (n - 1) - horadamRootMinus p q ^ (n - 1)) /
              (horadamRootPlus p q - horadamRootMinus p q)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          ((horadamRootPlus p q ^ (n + m) + horadamRootMinus p q ^ (n + m)) -
            (horadamRootPlus p q ^ (n - 1) + horadamRootMinus p q ^ (n - 1))) :=
  horadamWindowSum_eq_binet_of_vieta two_ne_zero a b hpq
    (horadamRootPlus_add_horadamRootMinus p q) (horadamRootPlus_mul_horadamRootMinus hΔ.le)
    (horadamRootPlus_ne_horadamRootMinus hΔ) hn m

/-- Complex distinct-root Binet-root closed form for `horadamWindowSum a b p q n m` (`1 ≤ n`). -/
theorem horadamWindowSum_complex_eq_binet (a b : ℂ) {p q : ℂ} (hpq : 1 - p - q ≠ 0)
    (hΔ : p ^ 2 + 4 * q ≠ 0) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      -((2 * q * a - p * q * a + 2 * q * b + p * b) / (2 * (1 - p - q))) *
          ((horadamComplexRootPlus p q ^ (n + m) - horadamComplexRootMinus p q ^ (n + m)) /
              (horadamComplexRootPlus p q - horadamComplexRootMinus p q) -
            (horadamComplexRootPlus p q ^ (n - 1) - horadamComplexRootMinus p q ^ (n - 1)) /
              (horadamComplexRootPlus p q - horadamComplexRootMinus p q)) -
        ((q * a + b) / (2 * (1 - p - q))) *
          ((horadamComplexRootPlus p q ^ (n + m) + horadamComplexRootMinus p q ^ (n + m)) -
            (horadamComplexRootPlus p q ^ (n - 1) + horadamComplexRootMinus p q ^ (n - 1))) :=
  horadamWindowSum_eq_binet_of_vieta two_ne_zero a b hpq
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_ne_horadamComplexRootMinus hΔ) hn m

end SumFreeSpecializations

/-! ### Classical specializations, non-vacuity, and sharpness -/

section SpecializationsAndSharpness

/-- **Classical Fibonacci partial sum.** -/
theorem horadamPartialSum_fib_eq (n : ℕ) :
    horadamPartialSum (0 : ℤ) 1 1 1 n = (Nat.fib (n + 2) : ℤ) - 1 := by
  have h := two_mul_one_sub_mul_horadamPartialSum (0 : ℤ) 1 1 1 n
  have hrel := two_mul_lucasU_succ (1 : ℤ) (-1) n
  have hfib := lucasU_add_two (1 : ℤ) (-1) n
  simp only [horadamFib_eq_lucasU, horadamLucas_eq_lucasV, lucasU_one_neg_one_eq_fib]
    at h hrel hfib
  linarith

/-- **Classical Lucas partial sum.** -/
theorem horadamPartialSum_lucas_eq (n : ℕ) :
    horadamPartialSum (2 : ℤ) 1 1 1 n = horadamLucas (1 : ℤ) 1 (n + 2) - 1 := by
  have h := two_mul_one_sub_mul_horadamPartialSum (2 : ℤ) 1 1 1 n
  have hU := two_mul_lucasU_succ (1 : ℤ) (-1) n
  have hV := lucasV_succ_eq (1 : ℤ) (-1) n
  have hL := lucasV_add_two (1 : ℤ) (-1) n
  simp only [horadamFib_eq_lucasU, horadamLucas_eq_lucasV] at h ⊢
  linarith

/-- **Pell partial sum (`p = 2, q = 1`).** -/
theorem two_mul_horadamPartialSum_pell_eq (n : ℕ) :
    2 * horadamPartialSum (0 : ℤ) 1 2 1 n =
      horadamFib (2 : ℤ) 1 (n + 1) + horadamFib (2 : ℤ) 1 n - 1 := by
  have h := two_mul_one_sub_mul_horadamPartialSum (0 : ℤ) 1 2 1 n
  have hU := two_mul_lucasU_succ (2 : ℤ) (-1) n
  simp only [horadamFib_eq_lucasU, horadamLucas_eq_lucasV] at h ⊢
  linarith

/-- **Parabolic partial sum (`p = 4, q = -4`).** -/
theorem horadamPartialSum_parabolic_eq (n : ℕ) :
    horadamPartialSum (0 : ℝ) 1 4 (-4) n = 1 + ((n : ℝ) - 1) * 2 ^ n := by
  have h := horadamPartialSum_real_eq (0 : ℝ) 1 (p := 4) (q := -4) (by norm_num) n
  have hL : horadamLucas (4 : ℝ) (-4) n = 2 ^ (n + 1) := by
    have hL' := horadamLucas_real_eq_add_pow (p := (4 : ℝ)) (q := -4) (by norm_num) n
    have hrp : horadamRootPlus 4 (-4) = 2 := by rw [horadamRootPlus_def]; norm_num
    have hrm : horadamRootMinus 4 (-4) = 2 := by rw [horadamRootMinus_def]; norm_num
    rw [hL', hrp, hrm]; ring
  cases n with
  | zero => simp
  | succ m =>
    have hF : horadamFib (4 : ℝ) (-4) (m + 1) = ((m + 1 : ℕ) : ℝ) * 2 ^ m := by
      rw [horadamFib_apply]
      have hpar := horadam_real_parabolic_zero_one_succ (s := (4 : ℝ)) (t := -4) (by norm_num) m
      norm_num at hpar; push_cast; exact hpar
    rw [h, hF, hL]; push_cast; ring

/-- **Elliptic partial sum (`p = 1, q = -1`).** -/
theorem horadamPartialSum_elliptic_complex_eq (n : ℕ) :
    horadamPartialSum (0 : ℂ) 1 1 (-1) n =
      1 + (1 / 2 : ℂ) * horadamFib 1 (-1) n - (1 / 2 : ℂ) * horadamLucas 1 (-1) n := by
  have h := horadamPartialSum_complex_eq (0 : ℂ) 1 (p := 1) (q := -1) (by norm_num) n
  norm_num at h; linear_combination h

/-- **Sharpness witness at `(a, b, p, q) = (1, 2, 3, -2)` (`1 - p - q = 0`).** -/
theorem sharpness_one_sub_sub_eq_zero :
    (1 - (3 : ℚ) - (-2) = 0) ∧
      (∀ n,
        2 * (1 - (3 : ℚ) - (-2)) * horadamPartialSum (1 : ℚ) 2 3 (-2) n = 0 ∧
          2 * ((1 : ℚ) - 3 * 1 + 2) -
              (2 * (-2) * 1 - 3 * (-2) * 1 + 2 * (-2) * 2 + 3 * 2) *
                horadamFib (3 : ℚ) (-2) n -
              ((-2) * 1 + 2) * horadamLucas (3 : ℚ) (-2) n = 0) ∧
      horadamPartialSum (1 : ℚ) 2 3 (-2) 0 ≠
        ((1 : ℚ) - 3 * 1 + 2) / (1 - 3 - (-2)) -
          ((2 * (-2) * 1 - 3 * (-2) * 1 + 2 * (-2) * 2 + 3 * 2) / (2 * (1 - 3 - (-2)))) *
            horadamFib (3 : ℚ) (-2) 0 -
          (((-2) * 1 + 2) / (2 * (1 - 3 - (-2)))) * horadamLucas (3 : ℚ) (-2) 0 := by
  refine ⟨by norm_num, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · have h := two_mul_one_sub_mul_horadamPartialSum (1 : ℚ) 2 3 (-2) n; norm_num at h ⊢
  · norm_num
  · norm_num

/-- Convergent analytic generating-function witness for Pell partial sums at `z = 1 / 10`. -/
example :
    HasSum (fun k : ℕ ↦ horadamPartialSum (0 : ℝ) 1 2 1 k * (1 / 10 : ℝ) ^ k)
      ((1 / (1 - (1 / 10 : ℝ))) *
        ((0 + (1 / 10 : ℝ) * (1 - 2 * 0)) / (1 - 2 * (1 / 10 : ℝ) - 1 * (1 / 10 : ℝ) ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow_real 0 1 2 1 (by norm_num)

/-- Convergent analytic generating-function witness for complex elliptic partial sums at `p = 1`,
`q = -1`, `z = 1 / 10`. -/
example (a b : ℂ) :
    HasSum (fun k : ℕ ↦ horadamPartialSum a b 1 (-1) k * (1 / 10 : ℂ) ^ k)
      (((a - 1 * a + b) / (1 - 1 - (-1))) * (1 / (1 - (1 / 10 : ℂ))) -
        ((2 * (-1) * a - 1 * (-1) * a + 2 * (-1) * b + 1 * b) / (2 * (1 - 1 - (-1)))) *
          ((1 / 10 : ℂ) / (1 - 1 * (1 / 10 : ℂ) - (-1) * (1 / 10 : ℂ) ^ 2)) -
        (((-1) * a + b) / (2 * (1 - 1 - (-1)))) *
          ((2 - 1 * (1 / 10 : ℂ)) / (1 - 1 * (1 / 10 : ℂ) - (-1) * (1 / 10 : ℂ) ^ 2))) :=
  hasSum_horadamPartialSum_mul_pow_basis_complex a b (p := 1) (q := -1) (by norm_num)
    (by norm_num)

end SpecializationsAndSharpness

end Papers.arxiv_2112_02533
