module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1,
   https://arxiv.org/abs/2103.08015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Papers.arxiv_2103_08015.Preliminaries

import PaperLib.Algebra.LinearRecurrence.Lucas

/-!
# Ordinary Generating Functions and Polynomial Identities

This module formalizes Sections 2 (ordinary generating functions) and 3 (polynomial relations via
ordinary generating functions, balancing and Lucas-balancing corollaries, and counterexamples to
two source printing discrepancies) of Robert Frontczak and Taras Goy, *Chebyshev-Fibonacci
polynomial relations using generating functions* (`arXiv:2103.08015v1`).

## Main declarations

* OGFs (`_def` and `coeff_*` APIs): `ChebyshevFibonacci.chebyshevTOGF`,
  `ChebyshevFibonacci.chebyshevTOddOGF`, `ChebyshevFibonacci.chebyshevTEvenOGF`,
  `ChebyshevFibonacci.chebyshevUOGF`, `ChebyshevFibonacci.chebyshevUOddOGF`,
  `ChebyshevFibonacci.chebyshevUEvenOGF`, `ChebyshevFibonacci.fibonacciPolyOGF`,
  `ChebyshevFibonacci.fibonacciPolyOddOGF`, `ChebyshevFibonacci.fibonacciPolyEvenOGF`.
* Denominator invertibility and rational generating function identities:
  `ChebyshevFibonacci.isUnit_chebyshevOGFDenom`,
  `ChebyshevFibonacci.isUnit_chebyshevParityOGFDenom`,
  `ChebyshevFibonacci.isUnit_fibonacciPolyOGFDenom`,
  `ChebyshevFibonacci.isUnit_fibonacciPolyParityOGFDenom`, and for each OGF the
  cleared-denominator identity `denom_mul_*` and unit-inverse identity `*_eq_mul_inv`.
* OGF functional equations: `ChebyshevFibonacci.ogf_rel_chebyshevTOGF_fibonacciPolyOGF` through
  `ChebyshevFibonacci.ogf_rel_chebyshevUOGF_fibonacciPolyEvenOGF` (18 relations pairing each
  Chebyshev OGF with each compatible Fibonacci OGF).
* Polynomial identities: `ChebyshevFibonacci.fibonacciPoly_eq_chebyshevT_sub_sum`,
  `ChebyshevFibonacci.fibonacciPoly_add_X_mul_eq_chebyshevU_sub_sum`,
  `ChebyshevFibonacci.X_mul_fibonacciPoly_two_mul_add_one_sub`,
  `ChebyshevFibonacci.two_mul_X_mul_fibonacciPoly_two_mul_add_one`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_sub_mul`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add`,
  `ChebyshevFibonacci.X_mul_fibonacciPoly_add_eq_chebyshevT_odd`,
  `ChebyshevFibonacci.two_mul_X_mul_fibonacciPoly_add_eq_chebyshevU_odd`,
  `ChebyshevFibonacci.fibonacciPoly_add_eq_chebyshevT_even`,
  `ChebyshevFibonacci.fibonacciPoly_add_eq_chebyshevU_even`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add_one_sub_eq_chebyshevT`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add_one_add_eq_chebyshevU`,
  `ChebyshevFibonacci.X_sq_mul_fibonacciPoly_two_mul_sub_one`,
  `ChebyshevFibonacci.two_mul_X_mul_fibonacciPoly_two_mul`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add_one_sub_X_mul`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add_one_eq_chebyshevU_sub`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_sub_X_mul`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_eq_X_mul_chebyshevU`.
* Balancing / Lucas-balancing specializations and errata counterexamples:
  `ChebyshevFibonacci.fibonacciPoly_comp_three_mul_X_eq_lucasBalancing`,
  `ChebyshevFibonacci.fibonacciPoly_comp_three_mul_X_add_eq_balancing`,
  `ChebyshevFibonacci.nine_mul_X_sq_mul_fibonacciPoly_two_mul_comp`,
  `ChebyshevFibonacci.six_mul_X_mul_fibonacciPoly_two_mul_add_one_comp`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_comp_add_eq_balancing`,
  `ChebyshevFibonacci.nine_mul_X_sq_mul_fibonacciPoly_two_mul_sub_one_comp`,
  `ChebyshevFibonacci.six_mul_X_mul_fibonacciPoly_two_mul_comp`,
  `ChebyshevFibonacci.erratum_cor4_eq3_counterexample`,
  `ChebyshevFibonacci.erratum_cor4_eq7_counterexample`.

## Source correspondence

* `main.tex` Section 2 (``..``,
  ``..``): OGF definitions and rational generating function identities.
* Section 3 `` (``, ``):
  `ChebyshevFibonacci.fibonacciPoly_eq_chebyshevT_sub_sum`,
  `ChebyshevFibonacci.fibonacciPoly_add_X_mul_eq_chebyshevU_sub_sum`.
* Section 3 `` (lines 214–225):
  `ChebyshevFibonacci.X_mul_fibonacciPoly_two_mul_add_one_sub`,
  `ChebyshevFibonacci.two_mul_X_mul_fibonacciPoly_two_mul_add_one`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_sub_mul`,
  `ChebyshevFibonacci.fibonacciPoly_two_mul_add`.
* Section 3 `` (lines 228–252, including ``):
  `ChebyshevFibonacci.X_mul_fibonacciPoly_add_eq_chebyshevT_odd` through
  `ChebyshevFibonacci.fibonacciPoly_two_mul_eq_X_mul_chebyshevU`.
* Section 3 (lines 271–283):
  `ChebyshevFibonacci.fibonacciPoly_comp_three_mul_X_eq_lucasBalancing` through
  `ChebyshevFibonacci.six_mul_X_mul_fibonacciPoly_two_mul_comp`, and the errata counterexamples.

## Formalization Notes

1. In Section 3, line 275, the printed lower summation bound `k = 1` omits the `k = 0` term
   `(27 * X ^ 2 - 4) * lucasBalancingPoly R (2 * n - 1)`. Refuted in
   `ChebyshevFibonacci.erratum_cor4_eq3_counterexample` (`27 ≠ 96` at `n = 1`, `X = 1`) and
   repaired with `Finset.range n` in
   `ChebyshevFibonacci.nine_mul_X_sq_mul_fibonacciPoly_two_mul_comp`.
2. In Section 3, line 281, the printed leading RHS term `X * B_{2n}(X)` omits the factor `3`.
   Refuted in `ChebyshevFibonacci.erratum_cor4_eq7_counterexample` (`18 ≠ 6` at `n = 1`, `X = 1`)
   and repaired to `3 * X * balancingPoly R (2 * n)` in
   `ChebyshevFibonacci.six_mul_X_mul_fibonacciPoly_two_mul_comp`.
-/

@[expose] public section

namespace Papers.arxiv_2103_08015

namespace ChebyshevFibonacci

open _root_.Polynomial Polynomial

section Helpers

private lemma coe_denomPoly_orderTwo {R : Type*} [CommRing R] (p q : R[X]) :
    ((LinearRecurrence.orderTwo p q).denomPoly : PowerSeries R[X]) =
      1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
  rw [LinearRecurrence.denomPoly_def, LinearRecurrence.orderTwo_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, tsub_zero, Matrix.cons_val_zero, Fin.val_one, Nat.reduceSub,
    Matrix.cons_val_one, pow_one, ← Polynomial.C_mul_X_pow_eq_monomial, map_neg,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_add, Polynomial.coe_neg,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  ring

private lemma coe_numeratorPoly_orderTwo {R : Type*} [CommRing R] (p q : R[X]) (u : ℕ → R[X]) :
    ((LinearRecurrence.orderTwo p q).numeratorPoly u : PowerSeries R[X]) =
      PowerSeries.C (u 0) + PowerSeries.C (u 1 - p * u 0) * PowerSeries.X := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [Polynomial.coeff_coe]
  rcases m with _ | _ | k
  · have hlt : (0 : ℕ) < (LinearRecurrence.orderTwo p q).order := by
      rw [LinearRecurrence.orderTwo_order]; omega
    rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ hlt, coe_denomPoly_orderTwo]
    simp [add_mul, sub_mul, mul_assoc]
  · have hlt : (1 : ℕ) < (LinearRecurrence.orderTwo p q).order := by
      rw [LinearRecurrence.orderTwo_order]; omega
    rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ hlt, coe_denomPoly_orderTwo]
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_succ_C,
      PowerSeries.coeff_one_X, mul_one, zero_add]
    have hsq : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk u) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    rw [hsq, mul_zero, add_zero]
  · have hle : (LinearRecurrence.orderTwo p q).order ≤ k + 2 := by
      rw [LinearRecurrence.orderTwo_order]; omega
    rw [LinearRecurrence.coeff_numeratorPoly_of_le _ _ hle]
    simp [PowerSeries.coeff_succ_C]

private lemma orderTwo_ogf_pair {R : Type*} [CommRing R] (p q : R[X]) (u : ℕ → R[X])
    (num denom : PowerSeries R[X])
    (hrec : ∀ n, u (n + 2) = p * u (n + 1) - q * u n)
    (hdenom : 1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 = denom)
    (hnum : PowerSeries.C (u 0) + PowerSeries.C (u 1 - p * u 0) * PowerSeries.X = num)
    (hu : IsUnit denom) :
    denom * PowerSeries.mk u = num ∧
      PowerSeries.mk u = num * (↑(hu.unit⁻¹) : PowerSeries R[X]) := by
  have hsol : (LinearRecurrence.orderTwo p q).IsSolution u :=
    (LinearRecurrence.isSolution_orderTwo_iff p q).mpr hrec
  have hgf :=
    ((LinearRecurrence.orderTwo p q).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp
      hsol
  rw [coe_denomPoly_orderTwo, coe_numeratorPoly_orderTwo, hdenom, hnum] at hgf
  have hinv := (LinearRecurrence.orderTwo p q).mk_eq_coe_numeratorPoly_mul_inv hsol
  rw [coe_numeratorPoly_orderTwo, hnum] at hinv
  have hunit : (LinearRecurrence.orderTwo p q).isUnit_coe_denomPoly.unit = hu.unit := by
    apply Units.ext
    rw [IsUnit.unit_spec, IsUnit.unit_spec, coe_denomPoly_orderTwo, hdenom]
  rw [hunit] at hinv
  exact ⟨hgf, hinv⟩

private lemma isUnit_denom_of_eq {R : Type*} [CommRing R] (p q : R[X]) (denom : PowerSeries R[X])
    (hdenom : 1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 = denom) :
    IsUnit denom := by
  have h := (LinearRecurrence.orderTwo p q).isUnit_coe_denomPoly
  rwa [coe_denomPoly_orderTwo, hdenom] at h

private lemma chebyshevT_three {R : Type*} [CommRing R] :
    Chebyshev.T R 3 = 4 * X ^ 3 - 3 * X := by
  have h := Chebyshev.T_add_two R 1
  rw [show (1 + 2 : ℤ) = 3 from rfl, show (1 + 1 : ℤ) = 2 from rfl, Chebyshev.T_two,
    Chebyshev.T_one] at h
  linear_combination h

private lemma chebyshevU_three {R : Type*} [CommRing R] :
    Chebyshev.U R 3 = 8 * X ^ 3 - 4 * X := by
  have h := Chebyshev.U_add_two R 1
  rw [show (1 + 2 : ℤ) = 3 from rfl, show (1 + 1 : ℤ) = 2 from rfl, Chebyshev.U_two,
    Chebyshev.U_one] at h
  linear_combination h

end Helpers

section GenFun

variable (R : Type*) [CommRing R]

/-! ### Ordinary generating functions -/

/-- Ordinary generating function `∑ n ≥ 0, T_n(X) z^n` of Chebyshev polynomials of the first kind.
-/
noncomputable def chebyshevTOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.T R (n : ℤ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevTOGF`. -/
theorem chebyshevTOGF_def :
    chebyshevTOGF R = PowerSeries.mk fun n ↦ Chebyshev.T R (n : ℤ) := rfl

@[simp, grind =]
theorem coeff_chebyshevTOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevTOGF R) = Chebyshev.T R (n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, T_{2n+1}(X) z^n` of odd-index Chebyshev polynomials of
the first kind. -/
noncomputable def chebyshevTOddOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.T R (2 * n + 1 : ℕ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevTOddOGF`. -/
theorem chebyshevTOddOGF_def :
    chebyshevTOddOGF R = PowerSeries.mk fun n ↦ Chebyshev.T R (2 * n + 1 : ℕ) := rfl

@[simp, grind =]
theorem coeff_chebyshevTOddOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevTOddOGF R) = Chebyshev.T R (2 * n + 1 : ℕ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, T_{2n}(X) z^n` of even-index Chebyshev polynomials of
the first kind. -/
noncomputable def chebyshevTEvenOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.T R (2 * n : ℕ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevTEvenOGF`. -/
theorem chebyshevTEvenOGF_def :
    chebyshevTEvenOGF R = PowerSeries.mk fun n ↦ Chebyshev.T R (2 * n : ℕ) := rfl

@[simp, grind =]
theorem coeff_chebyshevTEvenOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevTEvenOGF R) = Chebyshev.T R (2 * n : ℕ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, U_n(X) z^n` of Chebyshev polynomials of the second kind.
-/
noncomputable def chebyshevUOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.U R (n : ℤ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevUOGF`. -/
theorem chebyshevUOGF_def :
    chebyshevUOGF R = PowerSeries.mk fun n ↦ Chebyshev.U R (n : ℤ) := rfl

@[simp, grind =]
theorem coeff_chebyshevUOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevUOGF R) = Chebyshev.U R (n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, U_{2n+1}(X) z^n` of odd-index Chebyshev polynomials of
the second kind. -/
noncomputable def chebyshevUOddOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.U R (2 * n + 1 : ℕ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevUOddOGF`. -/
theorem chebyshevUOddOGF_def :
    chebyshevUOddOGF R = PowerSeries.mk fun n ↦ Chebyshev.U R (2 * n + 1 : ℕ) := rfl

@[simp, grind =]
theorem coeff_chebyshevUOddOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevUOddOGF R) = Chebyshev.U R (2 * n + 1 : ℕ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, U_{2n}(X) z^n` of even-index Chebyshev polynomials of
the second kind. -/
noncomputable def chebyshevUEvenOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ Chebyshev.U R (2 * n : ℕ)

/-- Unfolding lemma for `ChebyshevFibonacci.chebyshevUEvenOGF`. -/
theorem chebyshevUEvenOGF_def :
    chebyshevUEvenOGF R = PowerSeries.mk fun n ↦ Chebyshev.U R (2 * n : ℕ) := rfl

@[simp, grind =]
theorem coeff_chebyshevUEvenOGF (n : ℕ) :
    PowerSeries.coeff n (chebyshevUEvenOGF R) = Chebyshev.U R (2 * n : ℕ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, F_n(X) z^n` of Fibonacci polynomials. -/
noncomputable def fibonacciPolyOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ fibonacciPoly R n

/-- Unfolding lemma for `ChebyshevFibonacci.fibonacciPolyOGF`. -/
theorem fibonacciPolyOGF_def :
    fibonacciPolyOGF R = PowerSeries.mk fun n ↦ fibonacciPoly R n := rfl

@[simp, grind =]
theorem coeff_fibonacciPolyOGF (n : ℕ) :
    PowerSeries.coeff n (fibonacciPolyOGF R) = fibonacciPoly R n :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, F_{2n+1}(X) z^n` of odd-index Fibonacci polynomials.
-/
noncomputable def fibonacciPolyOddOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ fibonacciPoly R (2 * n + 1)

/-- Unfolding lemma for `ChebyshevFibonacci.fibonacciPolyOddOGF`. -/
theorem fibonacciPolyOddOGF_def :
    fibonacciPolyOddOGF R = PowerSeries.mk fun n ↦ fibonacciPoly R (2 * n + 1) := rfl

@[simp, grind =]
theorem coeff_fibonacciPolyOddOGF (n : ℕ) :
    PowerSeries.coeff n (fibonacciPolyOddOGF R) = fibonacciPoly R (2 * n + 1) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `∑ n ≥ 0, F_{2n}(X) z^n` of even-index Fibonacci polynomials. -/
noncomputable def fibonacciPolyEvenOGF : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ fibonacciPoly R (2 * n)

/-- Unfolding lemma for `ChebyshevFibonacci.fibonacciPolyEvenOGF`. -/
theorem fibonacciPolyEvenOGF_def :
    fibonacciPolyEvenOGF R = PowerSeries.mk fun n ↦ fibonacciPoly R (2 * n) := rfl

@[simp, grind =]
theorem coeff_fibonacciPolyEvenOGF (n : ℕ) :
    PowerSeries.coeff n (fibonacciPolyEvenOGF R) = fibonacciPoly R (2 * n) :=
  PowerSeries.coeff_mk n _

/-! ### Rational generating function identities -/

/-- The Chebyshev denominator `1 - (2 * X) * z + z ^ 2` is a unit in `PowerSeries R[X]`. -/
theorem isUnit_chebyshevOGFDenom :
    IsUnit (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries R[X]) :=
  isUnit_denom_of_eq (2 * X) 1 _ (by simp)

/-- The parity-indexed Chebyshev denominator `1 - (4 * X ^ 2 - 2) * z + z ^ 2` is a unit in
`PowerSeries R[X]`. -/
theorem isUnit_chebyshevParityOGFDenom :
    IsUnit (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2 :
      PowerSeries R[X]) :=
  isUnit_denom_of_eq (4 * X ^ 2 - 2) 1 _ (by simp)

/-- The Fibonacci polynomial denominator `1 - X * z - z ^ 2` is a unit in `PowerSeries R[X]`. -/
theorem isUnit_fibonacciPolyOGFDenom :
    IsUnit (1 - PowerSeries.C X * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R[X]) :=
  isUnit_denom_of_eq X (-1) _ (by simp [sub_eq_add_neg])

/-- The parity-indexed Fibonacci polynomial denominator `1 - (X ^ 2 + 2) * z + z ^ 2` is a unit
in `PowerSeries R[X]`. -/
theorem isUnit_fibonacciPolyParityOGFDenom :
    IsUnit (1 - PowerSeries.C (X ^ 2 + 2) * PowerSeries.X + PowerSeries.X ^ 2 :
      PowerSeries R[X]) :=
  isUnit_denom_of_eq (X ^ 2 + 2) 1 _ (by simp)

private lemma chebyshevTOGF_pair :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevTOGF R =
        1 - PowerSeries.C X * PowerSeries.X ∧
      chebyshevTOGF R =
        (1 - PowerSeries.C X * PowerSeries.X) *
          (↑((isUnit_chebyshevOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevTOGF_def]
  exact orderTwo_ogf_pair (2 * X) 1 (fun n ↦ Chebyshev.T R (n : ℤ)) _ _
    (fun n ↦ by simp [Nat.cast_add]) (by simp) (by simp [map_ofNat]; ring)
    (isUnit_chebyshevOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (2 * X) * z + z ^ 2) * t(z, X) = 1 - X * z`. -/
theorem denom_mul_chebyshevTOGF :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevTOGF R =
      1 - PowerSeries.C X * PowerSeries.X := (chebyshevTOGF_pair R).1

/-- Unit-inverse OGF identity `t(z, X) = (1 - X * z) * (1 - (2 * X) * z + z ^ 2)⁻¹`. -/
theorem chebyshevTOGF_eq_mul_inv :
    chebyshevTOGF R =
      (1 - PowerSeries.C X * PowerSeries.X) *
        (↑((isUnit_chebyshevOGFDenom R).unit⁻¹) : PowerSeries R[X]) := (chebyshevTOGF_pair R).2

private lemma chebyshevTOddOGF_pair :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          chebyshevTOddOGF R = PowerSeries.C X * (1 - PowerSeries.X) ∧
      chebyshevTOddOGF R = PowerSeries.C X * (1 - PowerSeries.X) *
        (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevTOddOGF_def]
  exact orderTwo_ogf_pair (4 * X ^ 2 - 2) 1 (fun n ↦ Chebyshev.T R (2 * n + 1 : ℕ)) _ _
    (fun n ↦ by simpa only [one_mul] using chebyshevT_two_mul_add_five R n) (by simp)
    (by simp [show (2 * 1 + 1 : ℕ) = 3 from rfl, chebyshevT_three, map_ofNat, map_pow]; ring)
    (isUnit_chebyshevParityOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (4 * X ^ 2 - 2) * z + z ^ 2) * t₁(z, X) = X * (1 - z)`.
-/
theorem denom_mul_chebyshevTOddOGF :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        chebyshevTOddOGF R = PowerSeries.C X * (1 - PowerSeries.X) := (chebyshevTOddOGF_pair R).1

/-- Unit-inverse OGF identity `t₁(z, X) = X * (1 - z) * (1 - (4 * X ^ 2 - 2) * z + z ^ 2)⁻¹`. -/
theorem chebyshevTOddOGF_eq_mul_inv :
    chebyshevTOddOGF R = PowerSeries.C X * (1 - PowerSeries.X) *
      (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (chebyshevTOddOGF_pair R).2

private lemma chebyshevTEvenOGF_pair :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          chebyshevTEvenOGF R = 1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X ∧
      chebyshevTEvenOGF R = (1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X) *
        (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevTEvenOGF_def]
  exact orderTwo_ogf_pair (4 * X ^ 2 - 2) 1 (fun n ↦ Chebyshev.T R (2 * n : ℕ)) _ _
    (fun n ↦ by simpa only [one_mul] using chebyshevT_two_mul_add_four R n) (by simp)
    (by simp [show (2 * 1 : ℕ) = 2 from rfl, Chebyshev.T_two, map_ofNat, map_pow]; ring)
    (isUnit_chebyshevParityOGFDenom R)

/-- Cleared-denominator OGF identity
`(1 - (4 * X ^ 2 - 2) * z + z ^ 2) * t₂(z, X) = 1 - (2 * X ^ 2 - 1) * z`. -/
theorem denom_mul_chebyshevTEvenOGF :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        chebyshevTEvenOGF R =
      1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X := (chebyshevTEvenOGF_pair R).1

/-- Unit-inverse OGF identity
`t₂(z, X) = (1 - (2 * X ^ 2 - 1) * z) * (1 - (4 * X ^ 2 - 2) * z + z ^ 2)⁻¹`. -/
theorem chebyshevTEvenOGF_eq_mul_inv :
    chebyshevTEvenOGF R = (1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X) *
      (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (chebyshevTEvenOGF_pair R).2

private lemma chebyshevUOGF_pair :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevUOGF R = 1 ∧
      chebyshevUOGF R = (↑((isUnit_chebyshevOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevUOGF_def]
  simpa only [one_mul] using
    orderTwo_ogf_pair (2 * X) 1 (fun n ↦ Chebyshev.U R (n : ℤ)) (1 : PowerSeries R[X]) _
      (fun n ↦ by simp [Nat.cast_add]) (by simp) (by simp) (isUnit_chebyshevOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (2 * X) * z + z ^ 2) * u(z, X) = 1`. -/
theorem denom_mul_chebyshevUOGF :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevUOGF R = 1 :=
  (chebyshevUOGF_pair R).1

/-- Unit-inverse OGF identity `u(z, X) = (1 - (2 * X) * z + z ^ 2)⁻¹`. -/
theorem chebyshevUOGF_eq_mul_inv :
    chebyshevUOGF R = (↑((isUnit_chebyshevOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (chebyshevUOGF_pair R).2

private lemma chebyshevUOddOGF_pair :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          chebyshevUOddOGF R = PowerSeries.C (2 * X) ∧
      chebyshevUOddOGF R = PowerSeries.C (2 * X) *
        (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevUOddOGF_def]
  exact orderTwo_ogf_pair (4 * X ^ 2 - 2) 1 (fun n ↦ Chebyshev.U R (2 * n + 1 : ℕ)) _ _
    (fun n ↦ by simpa only [one_mul] using chebyshevU_two_mul_add_five R n) (by simp)
    (by simp [show (2 * 1 + 1 : ℕ) = 3 from rfl, chebyshevU_three, map_ofNat, map_pow]; ring)
    (isUnit_chebyshevParityOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (4 * X ^ 2 - 2) * z + z ^ 2) * u₁(z, X) = 2 * X`. -/
theorem denom_mul_chebyshevUOddOGF :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        chebyshevUOddOGF R = PowerSeries.C (2 * X) := (chebyshevUOddOGF_pair R).1

/-- Unit-inverse OGF identity `u₁(z, X) = 2 * X * (1 - (4 * X ^ 2 - 2) * z + z ^ 2)⁻¹`. -/
theorem chebyshevUOddOGF_eq_mul_inv :
    chebyshevUOddOGF R = PowerSeries.C (2 * X) *
      (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (chebyshevUOddOGF_pair R).2

private lemma chebyshevUEvenOGF_pair :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          chebyshevUEvenOGF R = 1 + PowerSeries.X ∧
      chebyshevUEvenOGF R = (1 + PowerSeries.X) *
        (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [chebyshevUEvenOGF_def]
  exact orderTwo_ogf_pair (4 * X ^ 2 - 2) 1 (fun n ↦ Chebyshev.U R (2 * n : ℕ)) _ _
    (fun n ↦ by simpa only [one_mul] using chebyshevU_two_mul_add_four R n) (by simp)
    (by simp [show (2 * 1 : ℕ) = 2 from rfl, Chebyshev.U_two, map_ofNat]; ring)
    (isUnit_chebyshevParityOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (4 * X ^ 2 - 2) * z + z ^ 2) * u₂(z, X) = 1 + z`. -/
theorem denom_mul_chebyshevUEvenOGF :
    (1 - PowerSeries.C (4 * X ^ 2 - 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        chebyshevUEvenOGF R = 1 + PowerSeries.X := (chebyshevUEvenOGF_pair R).1

/-- Unit-inverse OGF identity `u₂(z, X) = (1 + z) * (1 - (4 * X ^ 2 - 2) * z + z ^ 2)⁻¹`. -/
theorem chebyshevUEvenOGF_eq_mul_inv :
    chebyshevUEvenOGF R = (1 + PowerSeries.X) *
      (↑((isUnit_chebyshevParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (chebyshevUEvenOGF_pair R).2

private lemma fibonacciPolyOGF_pair :
    (1 - PowerSeries.C X * PowerSeries.X - PowerSeries.X ^ 2) * fibonacciPolyOGF R =
        PowerSeries.X ∧
      fibonacciPolyOGF R =
        PowerSeries.X * (↑((isUnit_fibonacciPolyOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [fibonacciPolyOGF_def]
  exact orderTwo_ogf_pair X (-1) (fun n ↦ fibonacciPoly R n) _ _
    (fun n ↦ by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg]) (by simp)
    (isUnit_fibonacciPolyOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - X * z - z ^ 2) * f(z, X) = z`. -/
theorem denom_mul_fibonacciPolyOGF :
    (1 - PowerSeries.C X * PowerSeries.X - PowerSeries.X ^ 2) * fibonacciPolyOGF R =
      PowerSeries.X := (fibonacciPolyOGF_pair R).1

/-- Unit-inverse OGF identity `f(z, X) = z * (1 - X * z - z ^ 2)⁻¹`. -/
theorem fibonacciPolyOGF_eq_mul_inv :
    fibonacciPolyOGF R =
      PowerSeries.X * (↑((isUnit_fibonacciPolyOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (fibonacciPolyOGF_pair R).2

private lemma fibonacciPolyOddOGF_pair :
    (1 - PowerSeries.C (X ^ 2 + 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          fibonacciPolyOddOGF R = 1 - PowerSeries.X ∧
      fibonacciPolyOddOGF R = (1 - PowerSeries.X) *
        (↑((isUnit_fibonacciPolyParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [fibonacciPolyOddOGF_def]
  exact orderTwo_ogf_pair (X ^ 2 + 2) 1 (fun n ↦ fibonacciPoly R (2 * n + 1)) _ _
    (fun n ↦ by simpa only [one_mul] using fibonacciPoly_two_mul_add_five R n) (by simp)
    (by simp [show (2 * 1 + 1 : ℕ) = 3 from rfl, map_ofNat, map_pow]; ring)
    (isUnit_fibonacciPolyParityOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (X ^ 2 + 2) * z + z ^ 2) * f₁(z, X) = 1 - z`. -/
theorem denom_mul_fibonacciPolyOddOGF :
    (1 - PowerSeries.C (X ^ 2 + 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        fibonacciPolyOddOGF R = 1 - PowerSeries.X := (fibonacciPolyOddOGF_pair R).1

/-- Unit-inverse OGF identity `f₁(z, X) = (1 - z) * (1 - (X ^ 2 + 2) * z + z ^ 2)⁻¹`. -/
theorem fibonacciPolyOddOGF_eq_mul_inv :
    fibonacciPolyOddOGF R = (1 - PowerSeries.X) *
      (↑((isUnit_fibonacciPolyParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (fibonacciPolyOddOGF_pair R).2

private lemma fibonacciPolyEvenOGF_pair :
    (1 - PowerSeries.C (X ^ 2 + 2) * PowerSeries.X + PowerSeries.X ^ 2) *
          fibonacciPolyEvenOGF R = PowerSeries.C X * PowerSeries.X ∧
      fibonacciPolyEvenOGF R = PowerSeries.C X * PowerSeries.X *
        (↑((isUnit_fibonacciPolyParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) := by
  rw [fibonacciPolyEvenOGF_def]
  exact orderTwo_ogf_pair (X ^ 2 + 2) 1 (fun n ↦ fibonacciPoly R (2 * n)) _ _
    (fun n ↦ by simpa only [one_mul] using fibonacciPoly_two_mul_add_four R n) (by simp)
    (by simp [show (2 * 1 : ℕ) = 2 from rfl]) (isUnit_fibonacciPolyParityOGFDenom R)

/-- Cleared-denominator OGF identity `(1 - (X ^ 2 + 2) * z + z ^ 2) * f₂(z, X) = X * z`. -/
theorem denom_mul_fibonacciPolyEvenOGF :
    (1 - PowerSeries.C (X ^ 2 + 2) * PowerSeries.X + PowerSeries.X ^ 2) *
        fibonacciPolyEvenOGF R = PowerSeries.C X * PowerSeries.X := (fibonacciPolyEvenOGF_pair R).1

/-- Unit-inverse OGF identity `f₂(z, X) = X * z * (1 - (X ^ 2 + 2) * z + z ^ 2)⁻¹`. -/
theorem fibonacciPolyEvenOGF_eq_mul_inv :
    fibonacciPolyEvenOGF R = PowerSeries.C X * PowerSeries.X *
      (↑((isUnit_fibonacciPolyParityOGFDenom R).unit⁻¹) : PowerSeries R[X]) :=
  (fibonacciPolyEvenOGF_pair R).2

end GenFun

section Identities

variable (R : Type*) [CommRing R]

/-! ### Ordinary generating function functional equations -/

private lemma ogf_rel_of_denom_mul {A : Type*} [CommRing A] {dG dH nG nH G H diff : A}
    (hG : dG * G = nG) (hH : dH * H = nH) (hdiff : dG - dH = diff) :
    nG * H - nH * G = diff * G * H := by
  rw [← hG, ← hH, ← hdiff]
  ring

/-- Functional equation linking `chebyshevTOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevTOGF_fibonacciPolyOGF :
    (1 - PowerSeries.C X * PowerSeries.X) * fibonacciPolyOGF R -
        PowerSeries.X * chebyshevTOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C X * PowerSeries.X) *
        chebyshevTOGF R * fibonacciPolyOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOGF R) (denom_mul_fibonacciPolyOGF R)
    (by simp [map_ofNat]; ring)

/-- Functional equation linking `chebyshevUOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevUOGF_fibonacciPolyOGF :
    fibonacciPolyOGF R - PowerSeries.X * chebyshevUOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C X * PowerSeries.X) *
        chebyshevUOGF R * fibonacciPolyOGF R := by
  simpa only [one_mul] using
    ogf_rel_of_denom_mul (denom_mul_chebyshevUOGF R) (denom_mul_fibonacciPolyOGF R)
      (by simp [map_ofNat]; ring)

/-- Functional equation linking `chebyshevTOddOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevTOddOGF_fibonacciPolyOddOGF :
    PowerSeries.C X * (1 - PowerSeries.X) * fibonacciPolyOddOGF R -
        (1 - PowerSeries.X) * chebyshevTOddOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevTOddOGF R * fibonacciPolyOddOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOddOGF R) (denom_mul_fibonacciPolyOddOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUOddOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevUOddOGF_fibonacciPolyOddOGF :
    PowerSeries.C (2 * X) * fibonacciPolyOddOGF R -
        (1 - PowerSeries.X) * chebyshevUOddOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevUOddOGF R * fibonacciPolyOddOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUOddOGF R) (denom_mul_fibonacciPolyOddOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTEvenOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevTEvenOGF_fibonacciPolyEvenOGF :
    (1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X) * fibonacciPolyEvenOGF R -
        PowerSeries.C X * PowerSeries.X * chebyshevTEvenOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevTEvenOGF R * fibonacciPolyEvenOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTEvenOGF R) (denom_mul_fibonacciPolyEvenOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUEvenOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevUEvenOGF_fibonacciPolyEvenOGF :
    (1 + PowerSeries.X) * fibonacciPolyEvenOGF R -
        PowerSeries.C X * PowerSeries.X * chebyshevUEvenOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevUEvenOGF R * fibonacciPolyEvenOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUEvenOGF R) (denom_mul_fibonacciPolyEvenOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTOddOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevTOddOGF_fibonacciPolyOGF :
    PowerSeries.C X * (1 - PowerSeries.X) * fibonacciPolyOGF R -
        PowerSeries.X * chebyshevTOddOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C (4 * X ^ 2 - X - 2) * PowerSeries.X) *
        chebyshevTOddOGF R * fibonacciPolyOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOddOGF R) (denom_mul_fibonacciPolyOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUOddOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevUOddOGF_fibonacciPolyOGF :
    PowerSeries.C (2 * X) * fibonacciPolyOGF R - PowerSeries.X * chebyshevUOddOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C (4 * X ^ 2 - X - 2) * PowerSeries.X) *
        chebyshevUOddOGF R * fibonacciPolyOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUOddOGF R) (denom_mul_fibonacciPolyOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTEvenOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevTEvenOGF_fibonacciPolyOGF :
    (1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X) * fibonacciPolyOGF R -
        PowerSeries.X * chebyshevTEvenOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C (4 * X ^ 2 - X - 2) * PowerSeries.X) *
        chebyshevTEvenOGF R * fibonacciPolyOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTEvenOGF R) (denom_mul_fibonacciPolyOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUEvenOGF` and `fibonacciPolyOGF`. -/
theorem ogf_rel_chebyshevUEvenOGF_fibonacciPolyOGF :
    (1 + PowerSeries.X) * fibonacciPolyOGF R - PowerSeries.X * chebyshevUEvenOGF R =
      (2 * PowerSeries.X ^ 2 - PowerSeries.C (4 * X ^ 2 - X - 2) * PowerSeries.X) *
        chebyshevUEvenOGF R * fibonacciPolyOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUEvenOGF R) (denom_mul_fibonacciPolyOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTEvenOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevTEvenOGF_fibonacciPolyOddOGF :
    (1 - PowerSeries.C (2 * X ^ 2 - 1) * PowerSeries.X) * fibonacciPolyOddOGF R -
        (1 - PowerSeries.X) * chebyshevTEvenOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevTEvenOGF R * fibonacciPolyOddOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTEvenOGF R) (denom_mul_fibonacciPolyOddOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUEvenOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevUEvenOGF_fibonacciPolyOddOGF :
    (1 + PowerSeries.X) * fibonacciPolyOddOGF R -
        (1 - PowerSeries.X) * chebyshevUEvenOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevUEvenOGF R * fibonacciPolyOddOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUEvenOGF R) (denom_mul_fibonacciPolyOddOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTOddOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevTOddOGF_fibonacciPolyEvenOGF :
    PowerSeries.C X * (1 - PowerSeries.X) * fibonacciPolyEvenOGF R -
        PowerSeries.C X * PowerSeries.X * chebyshevTOddOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevTOddOGF R * fibonacciPolyEvenOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOddOGF R) (denom_mul_fibonacciPolyEvenOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUOddOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevUOddOGF_fibonacciPolyEvenOGF :
    PowerSeries.C (2 * X) * fibonacciPolyEvenOGF R -
        PowerSeries.C X * PowerSeries.X * chebyshevUOddOGF R =
      -(PowerSeries.C (3 * X ^ 2 - 4) * PowerSeries.X) *
        chebyshevUOddOGF R * fibonacciPolyEvenOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevUOddOGF R) (denom_mul_fibonacciPolyEvenOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevTOGF_fibonacciPolyOddOGF :
    (1 - PowerSeries.C X * PowerSeries.X) * fibonacciPolyOddOGF R -
        (1 - PowerSeries.X) * chebyshevTOGF R =
      PowerSeries.C (X ^ 2 - 2 * X + 2) * PowerSeries.X *
        chebyshevTOGF R * fibonacciPolyOddOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOGF R) (denom_mul_fibonacciPolyOddOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUOGF` and `fibonacciPolyOddOGF`. -/
theorem ogf_rel_chebyshevUOGF_fibonacciPolyOddOGF :
    fibonacciPolyOddOGF R - (1 - PowerSeries.X) * chebyshevUOGF R =
      PowerSeries.C (X ^ 2 - 2 * X + 2) * PowerSeries.X *
        chebyshevUOGF R * fibonacciPolyOddOGF R := by
  simpa only [one_mul] using
    ogf_rel_of_denom_mul (denom_mul_chebyshevUOGF R) (denom_mul_fibonacciPolyOddOGF R)
      (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevTOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevTOGF_fibonacciPolyEvenOGF :
    (1 - PowerSeries.C X * PowerSeries.X) * fibonacciPolyEvenOGF R -
        PowerSeries.C X * PowerSeries.X * chebyshevTOGF R =
      PowerSeries.C (X ^ 2 - 2 * X + 2) * PowerSeries.X *
        chebyshevTOGF R * fibonacciPolyEvenOGF R :=
  ogf_rel_of_denom_mul (denom_mul_chebyshevTOGF R) (denom_mul_fibonacciPolyEvenOGF R)
    (by simp [map_ofNat, map_pow]; ring)

/-- Functional equation linking `chebyshevUOGF` and `fibonacciPolyEvenOGF`. -/
theorem ogf_rel_chebyshevUOGF_fibonacciPolyEvenOGF :
    fibonacciPolyEvenOGF R - PowerSeries.C X * PowerSeries.X * chebyshevUOGF R =
      PowerSeries.C (X ^ 2 - 2 * X + 2) * PowerSeries.X *
        chebyshevUOGF R * fibonacciPolyEvenOGF R := by
  simpa only [one_mul] using
    ogf_rel_of_denom_mul (denom_mul_chebyshevUOGF R) (denom_mul_fibonacciPolyEvenOGF R)
      (by simp [map_ofNat, map_pow]; ring)

/-! ### Coefficient extraction helpers -/

private lemma coeff_mul_eq_sum_range_swap {A : Type*} [CommRing A] (G H : PowerSeries A)
    (m : ℕ) :
    PowerSeries.coeff m (G * H) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff (m - k) G * PowerSeries.coeff k H := by
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i H * PowerSeries.coeff j G)]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma coeff_X_mul_of_pos {A : Type*} [Semiring A] (F : PowerSeries A) {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.X * F) = PowerSeries.coeff (n - 1) F := by
  cases n with
  | zero => omega
  | succ m => simp

private lemma coeff_linear_mul {A : Type*} [CommRing A] (a₀ a₁ : A) (F : PowerSeries A) {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.coeff n ((PowerSeries.C a₀ + PowerSeries.C a₁ * PowerSeries.X) * F) =
      a₀ * PowerSeries.coeff n F + a₁ * PowerSeries.coeff (n - 1) F := by
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    coeff_X_mul_of_pos F hn]

private lemma sum_range_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.Icc 1 (n - 1), f k := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

private lemma sum_Icc_one_sub_one {A : Type*} [CommRing A] {f : ℕ → A} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f k = ∑ k ∈ Finset.Icc 1 (n - 2), f k + f (n - 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [hf0]
  · have hset : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot, add_comm]

private lemma coeff_X_sq_mul_eq {A : Type*} [CommRing A] {G H : PowerSeries A}
    (hH0 : PowerSeries.coeff 0 H = 0) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * (G * H)) =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        PowerSeries.coeff (n - 2 - k) G * PowerSeries.coeff k H := by
  rcases n with _ | _ | m
  · omega
  · simp [sq, mul_assoc]
  · rw [show (m + 1 + 1 : ℕ) = m + 2 from rfl, PowerSeries.coeff_X_pow_mul,
      coeff_mul_eq_sum_range_swap]
    exact sum_range_eq_sum_Icc_one (by simp [hH0]) (Nat.succ_pos m)

private lemma extract_coeff_range {A : Type*} [CommRing A] (G H : PowerSeries A)
    {nG nH diff : PowerSeries A} (heq : nG * H - nH * G = diff * G * H)
    {g₀ g₁ h₀ h₁ c₁ : A}
    (hnG : nG = PowerSeries.C g₀ + PowerSeries.C g₁ * PowerSeries.X)
    (hnH : nH = PowerSeries.C h₀ + PowerSeries.C h₁ * PowerSeries.X)
    (hdiff : diff = PowerSeries.C c₁ * PowerSeries.X)
    {n : ℕ} (hn : 1 ≤ n) :
    g₀ * PowerSeries.coeff n H + g₁ * PowerSeries.coeff (n - 1) H =
      h₀ * PowerSeries.coeff n G + h₁ * PowerSeries.coeff (n - 1) G +
        c₁ * ∑ k ∈ Finset.range n,
          PowerSeries.coeff (n - 1 - k) G * PowerSeries.coeff k H := by
  rw [hnG, hnH, hdiff] at heq
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  rw [map_sub, coeff_linear_mul g₀ g₁ H hn, coeff_linear_mul h₀ h₁ G hn,
    mul_assoc (PowerSeries.C c₁ * PowerSeries.X) G H,
    mul_assoc (PowerSeries.C c₁) PowerSeries.X (G * H), PowerSeries.coeff_C_mul,
    coeff_X_mul_of_pos (G * H) hn, coeff_mul_eq_sum_range_swap, Nat.sub_add_cancel hn] at hcoeff
  linear_combination hcoeff

private lemma extract_coeff_Icc_sub_one {A : Type*} [CommRing A] (G H : PowerSeries A)
    {nG nH diff : PowerSeries A} (heq : nG * H - nH * G = diff * G * H)
    {g₀ g₁ h₀ h₁ c₁ : A}
    (hnG : nG = PowerSeries.C g₀ + PowerSeries.C g₁ * PowerSeries.X)
    (hnH : nH = PowerSeries.C h₀ + PowerSeries.C h₁ * PowerSeries.X)
    (hdiff : diff = PowerSeries.C c₁ * PowerSeries.X)
    (hH0 : PowerSeries.coeff 0 H = 0) {n : ℕ} (hn : 1 ≤ n) :
    g₀ * PowerSeries.coeff n H + g₁ * PowerSeries.coeff (n - 1) H =
      h₀ * PowerSeries.coeff n G + h₁ * PowerSeries.coeff (n - 1) G +
        c₁ * ∑ k ∈ Finset.Icc 1 (n - 1),
          PowerSeries.coeff (n - 1 - k) G * PowerSeries.coeff k H := by
  have h := extract_coeff_range G H heq hnG hnH hdiff hn
  rwa [sum_range_eq_sum_Icc_one (by simp [hH0]) hn] at h

private lemma extract_coeff_Icc_sub_two {A : Type*} [CommRing A] (G H : PowerSeries A)
    {nG nH diff : PowerSeries A} (heq : nG * H - nH * G = diff * G * H)
    {g₀ g₁ h₀ h₁ d₁ : A}
    (hnG : nG = PowerSeries.C g₀ + PowerSeries.C g₁ * PowerSeries.X)
    (hnH : nH = PowerSeries.C h₀ + PowerSeries.C h₁ * PowerSeries.X)
    (hdiff : diff = 2 * PowerSeries.X ^ 2 - PowerSeries.C d₁ * PowerSeries.X)
    (hH0 : PowerSeries.coeff 0 H = 0) {n : ℕ} (hn : 1 ≤ n) :
    g₀ * PowerSeries.coeff n H + g₁ * PowerSeries.coeff (n - 1) H +
        d₁ * PowerSeries.coeff 0 G * PowerSeries.coeff (n - 1) H =
      h₀ * PowerSeries.coeff n G + h₁ * PowerSeries.coeff (n - 1) G -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (d₁ * PowerSeries.coeff (n - 1 - k) G - 2 * PowerSeries.coeff (n - 2 - k) G) *
            PowerSeries.coeff k H := by
  rw [hnG, hnH, hdiff] at heq
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  have hrhs :
      PowerSeries.coeff n
          ((2 * PowerSeries.X ^ 2 - PowerSeries.C d₁ * PowerSeries.X) * G * H) =
        2 * ∑ k ∈ Finset.Icc 1 (n - 2),
            PowerSeries.coeff (n - 2 - k) G * PowerSeries.coeff k H -
          d₁ * (∑ k ∈ Finset.Icc 1 (n - 2),
              PowerSeries.coeff (n - 1 - k) G * PowerSeries.coeff k H +
            PowerSeries.coeff 0 G * PowerSeries.coeff (n - 1) H) := by
    rw [sub_mul, sub_mul, map_sub, mul_assoc (2 : PowerSeries A),
      mul_assoc (2 : PowerSeries A), mul_assoc (PowerSeries.X ^ 2) G H,
      PowerSeries.coeff_ofNat_mul, coeff_X_sq_mul_eq hH0 hn,
      mul_assoc (PowerSeries.C d₁), mul_assoc (PowerSeries.C d₁),
      mul_assoc PowerSeries.X G H, PowerSeries.coeff_C_mul,
      coeff_X_mul_of_pos (G * H) hn, coeff_mul_eq_sum_range_swap,
      Nat.sub_add_cancel hn, sum_range_eq_sum_Icc_one (by simp [hH0]) hn,
      sum_Icc_one_sub_one hn (by simp [hH0])]
    simp
  rw [map_sub, coeff_linear_mul g₀ g₁ H hn, coeff_linear_mul h₀ h₁ G hn, hrhs] at hcoeff
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 2),
          (d₁ * PowerSeries.coeff (n - 1 - k) G - 2 * PowerSeries.coeff (n - 2 - k) G) *
            PowerSeries.coeff k H =
        d₁ * ∑ k ∈ Finset.Icc 1 (n - 2),
            PowerSeries.coeff (n - 1 - k) G * PowerSeries.coeff k H -
          2 * ∑ k ∈ Finset.Icc 1 (n - 2),
            PowerSeries.coeff (n - 2 - k) G * PowerSeries.coeff k H := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linear_combination hcoeff + hsum

private lemma sum_range_two_mul_sub_one {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, f (2 * (n - 1 - k) + 1 : ℕ) * g k =
      ∑ k ∈ Finset.range n, g k * f (2 * (n - k) - 1 : ℕ) :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [mul_comm, show 2 * (n - 1 - k) + 1 = 2 * (n - k) - 1 from by omega]

private lemma sum_Icc_two_mul_sub_two {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f (2 * (n - 1 - k) : ℕ) * g k =
      ∑ k ∈ Finset.Icc 1 (n - 1), g k * f (2 * (n - k - 1) : ℕ) :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [mul_comm, show 2 * (n - 1 - k) = 2 * (n - k - 1) from by omega]

private lemma sum_Icc_two_mul_odd_diff {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (c : A) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 2),
        (c * f (2 * (n - 1 - k) + 1 : ℕ) - 2 * f (2 * (n - 2 - k) + 1 : ℕ)) * g k =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        (c * f (2 * (n - k) - 1 : ℕ) - 2 * f (2 * (n - k) - 3 : ℕ)) * g k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (n - 1 - k) + 1 = 2 * (n - k) - 1 from by omega,
      show 2 * (n - 2 - k) + 1 = 2 * (n - k) - 3 from by omega]

private lemma sum_Icc_two_mul_even_diff {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (c : A) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 2),
        (c * f (2 * (n - 1 - k) : ℕ) - 2 * f (2 * (n - 2 - k) : ℕ)) * g k =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        (c * f (2 * (n - k - 1) : ℕ) - 2 * f (2 * (n - k - 2) : ℕ)) * g k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (n - 1 - k) = 2 * (n - k - 1) from by omega,
      show 2 * (n - 2 - k) = 2 * (n - k - 2) from by omega]

private lemma sum_range_two_mul_sub_one_eq {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, f (2 * (n - 1 - k) : ℕ) * g k =
      ∑ k ∈ Finset.range n, f (2 * (n - k - 1) : ℕ) * g k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [show 2 * (n - 1 - k) = 2 * (n - k - 1) from by omega]

private lemma sum_Icc_two_mul_sub_one_eq {A : Type*} [CommRing A] (f : ℤ → A) (g : ℕ → A)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f (2 * (n - 1 - k) + 1 : ℕ) * g k =
      ∑ k ∈ Finset.Icc 1 (n - 1), f (2 * (n - k) - 1 : ℕ) * g k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (n - 1 - k) + 1 = 2 * (n - k) - 1 from by omega]

/-! ### Polynomial identities via ordinary generating functions -/

/-- Mixed Chebyshev–Fibonacci identity of the first kind:
`F_n(X) = T_{n-1}(X) - ∑_{k=1}^{n-2} (X T_{n-1-k}(X) - 2 T_{n-2-k}(X)) F_k(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_eq_chebyshevT_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n =
      Chebyshev.T R (n - 1 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (X * Chebyshev.T R (n - 1 - k : ℕ) - 2 * Chebyshev.T R (n - 2 - k : ℕ)) *
            fibonacciPoly R k := by
  have h := extract_coeff_Icc_sub_two (chebyshevTOGF R) (fibonacciPolyOGF R)
    (ogf_rel_chebyshevTOGF_fibonacciPolyOGF R) (g₀ := 1) (g₁ := -X) (h₀ := 0) (h₁ := 1)
    (d₁ := X) (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevTOGF, coeff_fibonacciPolyOGF, Nat.cast_zero, Chebyshev.T_zero,
    one_mul, zero_mul, zero_add, mul_one] at h
  linear_combination h

/-- Mixed Chebyshev–Fibonacci identity of the second kind:
`F_n(X) + X F_{n-1}(X) = U_{n-1}(X) - ∑_{k=1}^{n-2} (X U_{n-1-k}(X) - 2 U_{n-2-k}(X)) F_k(X)`
for `n ≥ 1`. -/
theorem fibonacciPoly_add_X_mul_eq_chebyshevU_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n + X * fibonacciPoly R (n - 1) =
      Chebyshev.U R (n - 1 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (X * Chebyshev.U R (n - 1 - k : ℕ) - 2 * Chebyshev.U R (n - 2 - k : ℕ)) *
            fibonacciPoly R k := by
  have hrel := ogf_rel_chebyshevUOGF_fibonacciPolyOGF R
  nth_rw 1 [← one_mul (fibonacciPolyOGF R)] at hrel
  have h := extract_coeff_Icc_sub_two (chebyshevUOGF R) (fibonacciPolyOGF R) hrel
    (g₀ := 1) (g₁ := 0) (h₀ := 0) (h₁ := 1) (d₁ := X)
    (by simp) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevUOGF, coeff_fibonacciPolyOGF, Nat.cast_zero, Chebyshev.U_zero,
    one_mul, zero_mul, zero_add, add_zero, mul_one] at h
  exact h

/-- Odd-index Chebyshev–Fibonacci identity of the first kind:
`X (F_{2n+1}(X) - F_{2n-1}(X)) = T_{2n+1}(X) - T_{2n-1}(X) -`
`(3 X^2 - 4) ∑_{k=0}^{n-1} F_{2k+1}(X) T_{2(n-k)-1}(X)` for `n ≥ 1`. -/
theorem X_mul_fibonacciPoly_two_mul_add_one_sub {n : ℕ} (hn : 1 ≤ n) :
    X * (fibonacciPoly R (2 * n + 1) - fibonacciPoly R (2 * n - 1)) =
      Chebyshev.T R (2 * n + 1 : ℕ) - Chebyshev.T R (2 * n - 1 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            fibonacciPoly R (2 * k + 1) * Chebyshev.T R (2 * (n - k) - 1 : ℕ) := by
  have h := extract_coeff_range (chebyshevTOddOGF R) (fibonacciPolyOddOGF R)
    (ogf_rel_chebyshevTOddOGF_fibonacciPolyOddOGF R) (g₀ := X) (g₁ := -X) (h₀ := 1) (h₁ := -1)
    (c₁ := -(3 * X ^ 2 - 4))
    (by simp; ring) (by simp [sub_eq_add_neg]) (by simp [map_ofNat, map_pow]; ring) hn
  simp only [coeff_chebyshevTOddOGF, coeff_fibonacciPolyOddOGF, one_mul, neg_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega, sum_range_two_mul_sub_one] at h
  linear_combination h

/-- Odd-index Chebyshev–Fibonacci identity of the second kind:
`2 X F_{2n+1}(X) = U_{2n+1}(X) - U_{2n-1}(X) -`
`(3 X^2 - 4) ∑_{k=0}^{n-1} F_{2k+1}(X) U_{2(n-k)-1}(X)` for `n ≥ 1`. -/
theorem two_mul_X_mul_fibonacciPoly_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * X * fibonacciPoly R (2 * n + 1) =
      Chebyshev.U R (2 * n + 1 : ℕ) - Chebyshev.U R (2 * n - 1 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            fibonacciPoly R (2 * k + 1) * Chebyshev.U R (2 * (n - k) - 1 : ℕ) := by
  have h := extract_coeff_range (chebyshevUOddOGF R) (fibonacciPolyOddOGF R)
    (ogf_rel_chebyshevUOddOGF_fibonacciPolyOddOGF R) (g₀ := 2 * X) (g₁ := 0) (h₀ := 1)
    (h₁ := -1) (c₁ := -(3 * X ^ 2 - 4))
    (by simp) (by simp [sub_eq_add_neg]) (by simp [map_ofNat, map_pow]; ring) hn
  simp only [coeff_chebyshevUOddOGF, coeff_fibonacciPolyOddOGF, zero_mul, add_zero, one_mul,
    neg_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega, sum_range_two_mul_sub_one] at h
  linear_combination h

/-- Even-index Chebyshev–Fibonacci identity of the first kind:
`F_{2n}(X) - (2 X^2 - 1) F_{2n-2}(X) = X T_{2n-2}(X) -`
`(3 X^2 - 4) ∑_{k=1}^{n-1} F_{2k}(X) T_{2(n-k-1)}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_sub_mul {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n) - (2 * X ^ 2 - 1) * fibonacciPoly R (2 * n - 2) =
      X * Chebyshev.T R (2 * n - 2 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            fibonacciPoly R (2 * k) * Chebyshev.T R (2 * (n - k - 1) : ℕ) := by
  have h := extract_coeff_Icc_sub_one (chebyshevTEvenOGF R) (fibonacciPolyEvenOGF R)
    (ogf_rel_chebyshevTEvenOGF_fibonacciPolyEvenOGF R) (g₀ := 1) (g₁ := -(2 * X ^ 2 - 1))
    (h₀ := 0) (h₁ := X) (c₁ := -(3 * X ^ 2 - 4))
    (by simp [map_ofNat, map_pow]; ring) (by simp) (by simp [map_ofNat, map_pow]; ring)
    (by simp) hn
  simp only [coeff_chebyshevTEvenOGF, coeff_fibonacciPolyEvenOGF, one_mul, neg_mul, zero_mul,
    zero_add] at h
  rw [show 2 * (n - 1) = 2 * n - 2 from by omega, sum_Icc_two_mul_sub_two] at h
  linear_combination h

/-- Even-index Chebyshev–Fibonacci identity of the second kind:
`F_{2n}(X) + F_{2n-2}(X) = X U_{2n-2}(X) -`
`(3 X^2 - 4) ∑_{k=1}^{n-1} F_{2k}(X) U_{2(n-k-1)}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_add {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n) + fibonacciPoly R (2 * n - 2) =
      X * Chebyshev.U R (2 * n - 2 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            fibonacciPoly R (2 * k) * Chebyshev.U R (2 * (n - k - 1) : ℕ) := by
  have h := extract_coeff_Icc_sub_one (chebyshevUEvenOGF R) (fibonacciPolyEvenOGF R)
    (ogf_rel_chebyshevUEvenOGF_fibonacciPolyEvenOGF R) (g₀ := 1) (g₁ := 1) (h₀ := 0) (h₁ := X)
    (c₁ := -(3 * X ^ 2 - 4))
    (by simp) (by simp) (by simp [map_ofNat, map_pow]; ring) (by simp) hn
  simp only [coeff_chebyshevUEvenOGF, coeff_fibonacciPolyEvenOGF, one_mul, zero_mul, zero_add]
    at h
  rw [show 2 * (n - 1) = 2 * n - 2 from by omega, sum_Icc_two_mul_sub_two] at h
  linear_combination h

/-- Mixed-index identity:
`X F_n(X) + (4 X^3 - X^2 - 3 X) F_{n-1}(X) = T_{2n-1}(X) -`
`∑_{k=1}^{n-2} ((4 X^2 - X - 2) T_{2(n-k)-1}(X) - 2 T_{2(n-k)-3}(X)) F_k(X)` for `n ≥ 1`. -/
theorem X_mul_fibonacciPoly_add_eq_chebyshevT_odd {n : ℕ} (hn : 1 ≤ n) :
    X * fibonacciPoly R n + (4 * X ^ 3 - X ^ 2 - 3 * X) * fibonacciPoly R (n - 1) =
      Chebyshev.T R (2 * n - 1 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((4 * X ^ 2 - X - 2) * Chebyshev.T R (2 * (n - k) - 1 : ℕ) -
              2 * Chebyshev.T R (2 * (n - k) - 3 : ℕ)) *
            fibonacciPoly R k := by
  have h := extract_coeff_Icc_sub_two (chebyshevTOddOGF R) (fibonacciPolyOGF R)
    (ogf_rel_chebyshevTOddOGF_fibonacciPolyOGF R) (g₀ := X) (g₁ := -X) (h₀ := 0) (h₁ := 1)
    (d₁ := 4 * X ^ 2 - X - 2) (by simp; ring) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevTOddOGF, coeff_fibonacciPolyOGF, mul_zero, zero_add, Nat.cast_one,
    Chebyshev.T_one, zero_mul, one_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega, sum_Icc_two_mul_odd_diff] at h
  linear_combination h

/-- Mixed-index identity:
`2 X F_n(X) + (8 X^3 - 2 X^2 - 4 X) F_{n-1}(X) = U_{2n-1}(X) -`
`∑_{k=1}^{n-2} ((4 X^2 - X - 2) U_{2(n-k)-1}(X) - 2 U_{2(n-k)-3}(X)) F_k(X)` for `n ≥ 1`. -/
theorem two_mul_X_mul_fibonacciPoly_add_eq_chebyshevU_odd {n : ℕ} (hn : 1 ≤ n) :
    2 * X * fibonacciPoly R n + (8 * X ^ 3 - 2 * X ^ 2 - 4 * X) * fibonacciPoly R (n - 1) =
      Chebyshev.U R (2 * n - 1 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((4 * X ^ 2 - X - 2) * Chebyshev.U R (2 * (n - k) - 1 : ℕ) -
              2 * Chebyshev.U R (2 * (n - k) - 3 : ℕ)) *
            fibonacciPoly R k := by
  have h := extract_coeff_Icc_sub_two (chebyshevUOddOGF R) (fibonacciPolyOGF R)
    (ogf_rel_chebyshevUOddOGF_fibonacciPolyOGF R) (g₀ := 2 * X) (g₁ := 0) (h₀ := 0) (h₁ := 1)
    (d₁ := 4 * X ^ 2 - X - 2) (by simp) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevUOddOGF, coeff_fibonacciPolyOGF, mul_zero, zero_add, add_zero,
    Nat.cast_one, Chebyshev.U_one, zero_mul, one_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega, sum_Icc_two_mul_odd_diff] at h
  linear_combination h

/-- Mixed-index identity:
`F_n(X) + (2 X^2 - X - 1) F_{n-1}(X) = T_{2n-2}(X) -`
`∑_{k=1}^{n-2} ((4 X^2 - X - 2) T_{2(n-k-1)}(X) - 2 T_{2(n-k-2)}(X)) F_k(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_add_eq_chebyshevT_even {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n + (2 * X ^ 2 - X - 1) * fibonacciPoly R (n - 1) =
      Chebyshev.T R (2 * n - 2 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((4 * X ^ 2 - X - 2) * Chebyshev.T R (2 * (n - k - 1) : ℕ) -
              2 * Chebyshev.T R (2 * (n - k - 2) : ℕ)) *
            fibonacciPoly R k := by
  have h := extract_coeff_Icc_sub_two (chebyshevTEvenOGF R) (fibonacciPolyOGF R)
    (ogf_rel_chebyshevTEvenOGF_fibonacciPolyOGF R) (g₀ := 1) (g₁ := -(2 * X ^ 2 - 1))
    (h₀ := 0) (h₁ := 1) (d₁ := 4 * X ^ 2 - X - 2)
    (by simp [map_ofNat, map_pow]; ring) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevTEvenOGF, coeff_fibonacciPolyOGF, one_mul, mul_zero, Nat.cast_zero,
    Chebyshev.T_zero, zero_mul, zero_add] at h
  rw [show 2 * (n - 1) = 2 * n - 2 from by omega, sum_Icc_two_mul_even_diff] at h
  linear_combination h

/-- Mixed-index identity:
`F_n(X) + (4 X^2 - X - 1) F_{n-1}(X) = U_{2n-2}(X) -`
`∑_{k=1}^{n-2} ((4 X^2 - X - 2) U_{2(n-k-1)}(X) - 2 U_{2(n-k-2)}(X)) F_k(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_add_eq_chebyshevU_even {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n + (4 * X ^ 2 - X - 1) * fibonacciPoly R (n - 1) =
      Chebyshev.U R (2 * n - 2 : ℕ) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((4 * X ^ 2 - X - 2) * Chebyshev.U R (2 * (n - k - 1) : ℕ) -
              2 * Chebyshev.U R (2 * (n - k - 2) : ℕ)) *
            fibonacciPoly R k := by
  have h := extract_coeff_Icc_sub_two (chebyshevUEvenOGF R) (fibonacciPolyOGF R)
    (ogf_rel_chebyshevUEvenOGF_fibonacciPolyOGF R) (g₀ := 1) (g₁ := 1) (h₀ := 0) (h₁ := 1)
    (d₁ := 4 * X ^ 2 - X - 2) (by simp) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevUEvenOGF, coeff_fibonacciPolyOGF, one_mul, mul_zero, Nat.cast_zero,
    Chebyshev.U_zero, zero_mul, zero_add] at h
  rw [show 2 * (n - 1) = 2 * n - 2 from by omega, sum_Icc_two_mul_even_diff] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n+1}(X) - (2 X^2 - 1) F_{2n-1}(X) = T_{2n}(X) - T_{2n-2}(X) -`
`(3 X^2 - 4) ∑_{k=0}^{n-1} T_{2(n-k-1)}(X) F_{2k+1}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_add_one_sub_eq_chebyshevT {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n + 1) - (2 * X ^ 2 - 1) * fibonacciPoly R (2 * n - 1) =
      Chebyshev.T R (2 * n : ℕ) - Chebyshev.T R (2 * n - 2 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            Chebyshev.T R (2 * (n - k - 1) : ℕ) * fibonacciPoly R (2 * k + 1) := by
  have h := extract_coeff_range (chebyshevTEvenOGF R) (fibonacciPolyOddOGF R)
    (ogf_rel_chebyshevTEvenOGF_fibonacciPolyOddOGF R) (g₀ := 1) (g₁ := -(2 * X ^ 2 - 1))
    (h₀ := 1) (h₁ := -1) (c₁ := -(3 * X ^ 2 - 4))
    (by simp [map_ofNat, map_pow]; ring) (by simp [sub_eq_add_neg])
    (by simp [map_ofNat, map_pow]; ring) hn
  simp only [coeff_chebyshevTEvenOGF, coeff_fibonacciPolyOddOGF, one_mul, neg_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega,
    show 2 * (n - 1) = 2 * n - 2 from by omega, sum_range_two_mul_sub_one_eq] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n+1}(X) + F_{2n-1}(X) = U_{2n}(X) - U_{2n-2}(X) -`
`(3 X^2 - 4) ∑_{k=0}^{n-1} U_{2(n-k-1)}(X) F_{2k+1}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_add_one_add_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n + 1) + fibonacciPoly R (2 * n - 1) =
      Chebyshev.U R (2 * n : ℕ) - Chebyshev.U R (2 * n - 2 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            Chebyshev.U R (2 * (n - k - 1) : ℕ) * fibonacciPoly R (2 * k + 1) := by
  have h := extract_coeff_range (chebyshevUEvenOGF R) (fibonacciPolyOddOGF R)
    (ogf_rel_chebyshevUEvenOGF_fibonacciPolyOddOGF R) (g₀ := 1) (g₁ := 1) (h₀ := 1) (h₁ := -1)
    (c₁ := -(3 * X ^ 2 - 4))
    (by simp) (by simp [sub_eq_add_neg]) (by simp [map_ofNat, map_pow]; ring) hn
  simp only [coeff_chebyshevUEvenOGF, coeff_fibonacciPolyOddOGF, one_mul, neg_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega,
    show 2 * (n - 1) = 2 * n - 2 from by omega, sum_range_two_mul_sub_one_eq] at h
  linear_combination h

/-- Mixed-index identity:
`X^2 F_{2n-1}(X) = X T_{2n-1}(X) - (3 X^2 - 4) ∑_{k=1}^{n-1} T_{2(n-k)-1}(X) F_{2k}(X)`
for `n ≥ 1`. -/
theorem X_sq_mul_fibonacciPoly_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    X ^ 2 * fibonacciPoly R (2 * n - 1) =
      X * Chebyshev.T R (2 * n - 1 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Chebyshev.T R (2 * (n - k) - 1 : ℕ) * fibonacciPoly R (2 * k) := by
  have h := extract_coeff_Icc_sub_one (chebyshevTOddOGF R) (fibonacciPolyEvenOGF R)
    (ogf_rel_chebyshevTOddOGF_fibonacciPolyEvenOGF R) (g₀ := X) (g₁ := -X) (h₀ := 0) (h₁ := X)
    (c₁ := -(3 * X ^ 2 - 4))
    (by simp; ring) (by simp) (by simp [map_ofNat, map_pow]; ring) (by simp) hn
  simp only [coeff_chebyshevTOddOGF, coeff_fibonacciPolyEvenOGF, neg_mul, zero_mul, zero_add] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega,
    show 2 * (n - 1) = 2 * n - 2 from by omega, sum_Icc_two_mul_sub_one_eq] at h
  have hfib : fibonacciPoly R (2 * n) - fibonacciPoly R (2 * n - 2) =
      X * fibonacciPoly R (2 * n - 1) := by
    have hrec := fibonacciPoly_add_two R (2 * n - 2)
    rw [show 2 * n - 2 + 2 = 2 * n from by omega,
      show 2 * n - 2 + 1 = 2 * n - 1 from by omega] at hrec
    linear_combination hrec
  linear_combination h - X * hfib

/-- Mixed-index identity:
`2 X F_{2n}(X) = X U_{2n-1}(X) - (3 X^2 - 4) ∑_{k=1}^{n-1} U_{2(n-k)-1}(X) F_{2k}(X)`
for `n ≥ 1`. -/
theorem two_mul_X_mul_fibonacciPoly_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 * X * fibonacciPoly R (2 * n) =
      X * Chebyshev.U R (2 * n - 1 : ℕ) -
        (3 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Chebyshev.U R (2 * (n - k) - 1 : ℕ) * fibonacciPoly R (2 * k) := by
  have h := extract_coeff_Icc_sub_one (chebyshevUOddOGF R) (fibonacciPolyEvenOGF R)
    (ogf_rel_chebyshevUOddOGF_fibonacciPolyEvenOGF R) (g₀ := 2 * X) (g₁ := 0) (h₀ := 0)
    (h₁ := X) (c₁ := -(3 * X ^ 2 - 4))
    (by simp) (by simp) (by simp [map_ofNat, map_pow]; ring) (by simp) hn
  simp only [coeff_chebyshevUOddOGF, coeff_fibonacciPolyEvenOGF, zero_mul, add_zero, zero_add]
    at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega, sum_Icc_two_mul_sub_one_eq] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n+1}(X) - X F_{2n-1}(X) = T_n(X) - T_{n-1}(X) +`
`(X^2 - 2 X + 2) ∑_{k=0}^{n-1} T_{n-1-k}(X) F_{2k+1}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_add_one_sub_X_mul {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n + 1) - X * fibonacciPoly R (2 * n - 1) =
      Chebyshev.T R (n : ℕ) - Chebyshev.T R (n - 1 : ℕ) +
        (X ^ 2 - 2 * X + 2) *
          ∑ k ∈ Finset.range n,
            Chebyshev.T R (n - 1 - k : ℕ) * fibonacciPoly R (2 * k + 1) := by
  have h := extract_coeff_range (chebyshevTOGF R) (fibonacciPolyOddOGF R)
    (ogf_rel_chebyshevTOGF_fibonacciPolyOddOGF R) (g₀ := 1) (g₁ := -X) (h₀ := 1) (h₁ := -1)
    (c₁ := X ^ 2 - 2 * X + 2) (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg]) (by simp) hn
  simp only [coeff_chebyshevTOGF, coeff_fibonacciPolyOddOGF, one_mul, neg_mul] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 from by omega] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n+1}(X) = U_n(X) - U_{n-1}(X) +`
`(X^2 - 2 X + 2) ∑_{k=0}^{n-1} U_{n-1-k}(X) F_{2k+1}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_add_one_eq_chebyshevU_sub {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n + 1) =
      Chebyshev.U R (n : ℕ) - Chebyshev.U R (n - 1 : ℕ) +
        (X ^ 2 - 2 * X + 2) *
          ∑ k ∈ Finset.range n,
            Chebyshev.U R (n - 1 - k : ℕ) * fibonacciPoly R (2 * k + 1) := by
  have hrel := ogf_rel_chebyshevUOGF_fibonacciPolyOddOGF R
  nth_rw 1 [← one_mul (fibonacciPolyOddOGF R)] at hrel
  have h := extract_coeff_range (chebyshevUOGF R) (fibonacciPolyOddOGF R) hrel
    (g₀ := 1) (g₁ := 0) (h₀ := 1) (h₁ := -1) (c₁ := X ^ 2 - 2 * X + 2)
    (by simp) (by simp [sub_eq_add_neg]) (by simp) hn
  simp only [coeff_chebyshevUOGF, coeff_fibonacciPolyOddOGF, one_mul, zero_mul, add_zero,
    neg_mul] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n}(X) - X F_{2n-2}(X) = X T_{n-1}(X) +`
`(X^2 - 2 X + 2) ∑_{k=1}^{n-1} T_{n-1-k}(X) F_{2k}(X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_sub_X_mul {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n) - X * fibonacciPoly R (2 * n - 2) =
      X * Chebyshev.T R (n - 1 : ℕ) +
        (X ^ 2 - 2 * X + 2) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Chebyshev.T R (n - 1 - k : ℕ) * fibonacciPoly R (2 * k) := by
  have h := extract_coeff_Icc_sub_one (chebyshevTOGF R) (fibonacciPolyEvenOGF R)
    (ogf_rel_chebyshevTOGF_fibonacciPolyEvenOGF R) (g₀ := 1) (g₁ := -X) (h₀ := 0) (h₁ := X)
    (c₁ := X ^ 2 - 2 * X + 2)
    (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevTOGF, coeff_fibonacciPolyEvenOGF, one_mul, neg_mul, zero_mul,
    zero_add] at h
  rw [show 2 * (n - 1) = 2 * n - 2 from by omega] at h
  linear_combination h

/-- Mixed-index identity:
`F_{2n}(X) = X U_{n-1}(X) + (X^2 - 2 X + 2) ∑_{k=1}^{n-1} U_{n-1-k}(X) F_{2k}(X)` for `n ≥ 1`.
-/
theorem fibonacciPoly_two_mul_eq_X_mul_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R (2 * n) =
      X * Chebyshev.U R (n - 1 : ℕ) +
        (X ^ 2 - 2 * X + 2) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Chebyshev.U R (n - 1 - k : ℕ) * fibonacciPoly R (2 * k) := by
  have hrel := ogf_rel_chebyshevUOGF_fibonacciPolyEvenOGF R
  nth_rw 1 [← one_mul (fibonacciPolyEvenOGF R)] at hrel
  have h := extract_coeff_Icc_sub_one (chebyshevUOGF R) (fibonacciPolyEvenOGF R) hrel
    (g₀ := 1) (g₁ := 0) (h₀ := 0) (h₁ := X) (c₁ := X ^ 2 - 2 * X + 2)
    (by simp) (by simp) (by simp) (by simp) hn
  simp only [coeff_chebyshevUOGF, coeff_fibonacciPolyEvenOGF, one_mul, zero_mul, add_zero,
    zero_add] at h
  exact h

/-! ### Balancing and Lucas-balancing polynomial corollaries -/

private lemma comp_three_mul_X_simp_step (a b : R[X]) (h : a = b) :
    a.comp (3 * X) = b.comp (3 * X) :=
  congrArg (fun p ↦ p.comp (3 * X)) h

/-- Balancing / Lucas-balancing identity:
`F_n(3 X) = C_{n-1}(X) - ∑_{k=1}^{n-2} (3 X C_{n-k-1}(X) - 2 C_{n-k-2}(X)) F_k(3 X)` for
`n ≥ 1`. -/
theorem fibonacciPoly_comp_three_mul_X_eq_lucasBalancing {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly R n).comp (3 * X) =
      lucasBalancingPoly R (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (3 * X * lucasBalancingPoly R (n - k - 1) - 2 * lucasBalancingPoly R (n - k - 2)) *
            (fibonacciPoly R k).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (fibonacciPoly_eq_chebyshevT_sub_sum R hn)
  simp only [sub_comp, mul_comp, sum_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← lucasBalancingPoly_eq_chebyshevT_comp] at h
  simpa only [show ∀ k, n - 1 - k = n - k - 1 from fun _ ↦ by omega,
    show ∀ k, n - 2 - k = n - k - 2 from fun _ ↦ by omega] using h

/-- Balancing / Lucas-balancing identity:
`F_n(3 X) + 3 X F_{n-1}(3 X) = B_n(X) - ∑_{k=1}^{n-2} (3 X B_{n-k}(X) - 2 B_{n-k-1}(X)) F_k(3 X)`
for `n ≥ 1`. -/
theorem fibonacciPoly_comp_three_mul_X_add_eq_balancing {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly R n).comp (3 * X) + 3 * X * (fibonacciPoly R (n - 1)).comp (3 * X) =
      balancingPoly R n -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (3 * X * balancingPoly R (n - k) - 2 * balancingPoly R (n - k - 1)) *
            (fibonacciPoly R k).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (fibonacciPoly_add_X_mul_eq_chebyshevU_sub_sum R hn)
  simp only [add_comp, sub_comp, mul_comp, sum_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← balancingPoly_succ_eq_chebyshevU_comp, Nat.sub_add_cancel hn] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 2),
          (3 * X * balancingPoly R (n - 1 - k + 1) - 2 * balancingPoly R (n - 2 - k + 1)) *
            (fibonacciPoly R k).comp (3 * X) =
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (3 * X * balancingPoly R (n - k) - 2 * balancingPoly R (n - k - 1)) *
            (fibonacciPoly R k).comp (3 * X) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show n - 1 - k + 1 = n - k from by omega,
        show n - 2 - k + 1 = n - k - 1 from by omega]
  rwa [hsum] at h

/-- Repaired balancing / Lucas-balancing identity (summing `k = 0..n - 1`):
`9 X^2 F_{2n}(3 X) = C_{2n+1}(X) - C_{2n-1}(X) -`
`(27 X^2 - 4) ∑_{k=0}^{n-1} C_{2(n-k)-1}(X) F_{2k+1}(3 X)` for `n ≥ 1`. -/
theorem nine_mul_X_sq_mul_fibonacciPoly_two_mul_comp {n : ℕ} (hn : 1 ≤ n) :
    9 * X ^ 2 * (fibonacciPoly R (2 * n)).comp (3 * X) =
      lucasBalancingPoly R (2 * n + 1) - lucasBalancingPoly R (2 * n - 1) -
        (27 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            lucasBalancingPoly R (2 * (n - k) - 1) *
              (fibonacciPoly R (2 * k + 1)).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (X_mul_fibonacciPoly_two_mul_add_one_sub R hn)
  simp only [sub_comp, mul_comp, sum_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← lucasBalancingPoly_eq_chebyshevT_comp] at h
  have hfib : fibonacciPoly R (2 * n + 1) - fibonacciPoly R (2 * n - 1) =
      X * fibonacciPoly R (2 * n) := by
    have hrec := fibonacciPoly_add_two R (2 * n - 1)
    rw [show 2 * n - 1 + 2 = 2 * n + 1 from by omega,
      show 2 * n - 1 + 1 = 2 * n from by omega] at hrec
    linear_combination hrec
  have hfc := congrArg (fun p : R[X] ↦ p.comp (3 * X)) hfib
  simp only [sub_comp, mul_comp, X_comp] at hfc
  rw [hfc, show ∑ k ∈ Finset.range n,
      (fibonacciPoly R (2 * k + 1)).comp (3 * X) * lucasBalancingPoly R (2 * (n - k) - 1) =
      ∑ k ∈ Finset.range n,
        lucasBalancingPoly R (2 * (n - k) - 1) * (fibonacciPoly R (2 * k + 1)).comp (3 * X)
    from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at h
  linear_combination h

/-- Balancing / Lucas-balancing identity:
`6 X F_{2n+1}(3 X) = B_{2(n+1)}(X) - B_{2n}(X) -`
`(27 X^2 - 4) ∑_{k=0}^{n-1} B_{2(n-k)}(X) F_{2k+1}(3 X)` for `n ≥ 1`. -/
theorem six_mul_X_mul_fibonacciPoly_two_mul_add_one_comp {n : ℕ} (hn : 1 ≤ n) :
    6 * X * (fibonacciPoly R (2 * n + 1)).comp (3 * X) =
      balancingPoly R (2 * (n + 1)) - balancingPoly R (2 * n) -
        (27 * X ^ 2 - 4) *
          ∑ k ∈ Finset.range n,
            balancingPoly R (2 * (n - k)) * (fibonacciPoly R (2 * k + 1)).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (two_mul_X_mul_fibonacciPoly_two_mul_add_one R hn)
  simp only [sub_comp, mul_comp, sum_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← balancingPoly_succ_eq_chebyshevU_comp] at h
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) from by omega,
    show 2 * n - 1 + 1 = 2 * n from by omega] at h
  have hsum :
      ∑ k ∈ Finset.range n,
          (fibonacciPoly R (2 * k + 1)).comp (3 * X) * balancingPoly R (2 * (n - k) - 1 + 1) =
        ∑ k ∈ Finset.range n,
          balancingPoly R (2 * (n - k)) * (fibonacciPoly R (2 * k + 1)).comp (3 * X) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [mul_comm, show 2 * (n - k) - 1 + 1 = 2 * (n - k) from by omega]
  rw [hsum] at h
  linear_combination h

/-- Balancing / Lucas-balancing identity:
`F_{2n}(3 X) + F_{2n-2}(3 X) = 3 X B_{2n-1}(X) -`
`(27 X^2 - 4) ∑_{k=1}^{n-1} B_{2(n-k)-1}(X) F_{2k}(3 X)` for `n ≥ 1`. -/
theorem fibonacciPoly_two_mul_comp_add_eq_balancing {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly R (2 * n)).comp (3 * X) + (fibonacciPoly R (2 * n - 2)).comp (3 * X) =
      3 * X * balancingPoly R (2 * n - 1) -
        (27 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            balancingPoly R (2 * (n - k) - 1) * (fibonacciPoly R (2 * k)).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (fibonacciPoly_two_mul_add R hn)
  simp only [add_comp, sub_comp, mul_comp, sum_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← balancingPoly_succ_eq_chebyshevU_comp] at h
  rw [show 2 * n - 2 + 1 = 2 * n - 1 from by omega] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (fibonacciPoly R (2 * k)).comp (3 * X) * balancingPoly R (2 * (n - k - 1) + 1) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          balancingPoly R (2 * (n - k) - 1) * (fibonacciPoly R (2 * k)).comp (3 * X) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [mul_comm, show 2 * (n - k - 1) + 1 = 2 * (n - k) - 1 from by omega]
  rw [hsum] at h
  linear_combination h

/-- Balancing / Lucas-balancing identity:
`9 X^2 F_{2n-1}(3 X) = 3 X C_{2n-1}(X) -`
`(27 X^2 - 4) ∑_{k=1}^{n-1} C_{2(n-k)-1}(X) F_{2k}(3 X)` for `n ≥ 1`. -/
theorem nine_mul_X_sq_mul_fibonacciPoly_two_mul_sub_one_comp {n : ℕ} (hn : 1 ≤ n) :
    9 * X ^ 2 * (fibonacciPoly R (2 * n - 1)).comp (3 * X) =
      3 * X * lucasBalancingPoly R (2 * n - 1) -
        (27 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            lucasBalancingPoly R (2 * (n - k) - 1) * (fibonacciPoly R (2 * k)).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (X_sq_mul_fibonacciPoly_two_mul_sub_one R hn)
  simp only [sub_comp, mul_comp, sum_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← lucasBalancingPoly_eq_chebyshevT_comp] at h
  linear_combination h

/-- Repaired balancing / Lucas-balancing identity (with leading term `3 * X * B_{2n}(X)`):
`6 X F_{2n}(3 X) = 3 X B_{2n}(X) - (27 X^2 - 4) ∑_{k=1}^{n-1} B_{2(n-k)}(X) F_{2k}(3 X)` for
`n ≥ 1`. -/
theorem six_mul_X_mul_fibonacciPoly_two_mul_comp {n : ℕ} (hn : 1 ≤ n) :
    6 * X * (fibonacciPoly R (2 * n)).comp (3 * X) =
      3 * X * balancingPoly R (2 * n) -
        (27 * X ^ 2 - 4) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            balancingPoly R (2 * (n - k)) * (fibonacciPoly R (2 * k)).comp (3 * X) := by
  have h := comp_three_mul_X_simp_step R _ _ (two_mul_X_mul_fibonacciPoly_two_mul R hn)
  simp only [sub_comp, mul_comp, sum_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    ← balancingPoly_succ_eq_chebyshevU_comp] at h
  rw [show 2 * n - 1 + 1 = 2 * n from by omega] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          balancingPoly R (2 * (n - k) - 1 + 1) * (fibonacciPoly R (2 * k)).comp (3 * X) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          balancingPoly R (2 * (n - k)) * (fibonacciPoly R (2 * k)).comp (3 * X) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show 2 * (n - k) - 1 + 1 = 2 * (n - k) from by omega]
  rw [hsum] at h
  linear_combination h

end Identities

/-! ### Source discrepancy counterexamples -/

/-- Counterexample in `ℤ[X]` refuting the printed lower summation bound `k = 1` in the third
Lucas-balancing identity: at `n = 1`, evaluating at `X = 1` gives `27 = 96`. -/
theorem erratum_cor4_eq3_counterexample :
    ¬ ∀ n : ℕ, 1 ≤ n →
      9 * X ^ 2 * (fibonacciPoly ℤ (2 * n)).comp (3 * X) =
        lucasBalancingPoly ℤ (2 * n + 1) - lucasBalancingPoly ℤ (2 * n - 1) -
          (27 * X ^ 2 - 4) * ∑ k ∈ Finset.Icc 1 (n - 1),
            lucasBalancingPoly ℤ (2 * (n - k) - 1) *
              (fibonacciPoly ℤ (2 * k + 1)).comp (3 * X) := by
  intro h
  have h1 := congrArg (Polynomial.eval (1 : ℤ)) (h 1 le_rfl)
  simp only [mul_one, Nat.sub_self, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_comp,
    fibonacciPoly_two] at h1
  have hC3 : (lucasBalancingPoly ℤ 3).eval (1 : ℤ) = 99 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, lucasBalancingPoly_add_two, lucasBalancingPoly_two,
      lucasBalancingPoly_one]
    simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]
    norm_num
  rw [show (2 * 1 + 1 : ℕ) = 3 from rfl, show (2 * 1 - 1 : ℕ) = 1 from rfl, hC3,
    lucasBalancingPoly_one] at h1
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, eval_mul, eval_ofNat,
    eval_X] at h1
  norm_num at h1

/-- Counterexample in `ℤ[X]` refuting the printed leading right-hand term `X * B_{2n}(X)` in the
seventh balancing identity: at `n = 1`, evaluating at `X = 1` gives `18 = 6`. -/
theorem erratum_cor4_eq7_counterexample :
    ¬ ∀ n : ℕ, 1 ≤ n →
      6 * X * (fibonacciPoly ℤ (2 * n)).comp (3 * X) =
        X * balancingPoly ℤ (2 * n) -
          (27 * X ^ 2 - 4) * ∑ k ∈ Finset.Icc 1 (n - 1),
            balancingPoly ℤ (2 * (n - k)) * (fibonacciPoly ℤ (2 * k)).comp (3 * X) := by
  intro h
  have h1 := congrArg (Polynomial.eval (1 : ℤ)) (h 1 le_rfl)
  simp only [mul_one, Nat.sub_self, eval_mul, eval_ofNat, eval_X, eval_comp, fibonacciPoly_two,
    balancingPoly_two, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    mul_zero, sub_zero] at h1
  norm_num at h1

end ChebyshevFibonacci

end Papers.arxiv_2103_08015
