module

public import Papers.arxiv_2104_09726.StirlingExpressions
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Poly-Cauchy Numbers with Level $2$ and the Inverse Hyperbolic Sine Series

This module formalizes the level-$2$ polylogarithm factorial series, inverse hyperbolic sine
generating series, explicit level-$2$ Stirling formula, and analytic convergence for
poly-Cauchy numbers with level $2$ from Sections 3 and 4 of Takao Komatsu, *Stirling numbers with
level $2$ and poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`).

## Main declarations

- `lif2Series`: formal polylogarithm factorial series
  $\mathrm{Lif}_{2, k}(X) = \sum_{m=0}^{\infty} \frac{X^{2m}}{(2m)! (2m + 1)^k}$.
- `arcsinhSeries`, `sinh_subst_arcsinhSeries`,
  `arcsinhSeries_subst_sinh`: formal power series $\mathrm{arcsinh}(X)$ defined as
  the compositional inverse of `PowerSeries.sinh`.
- `polyCauchyLevel2`, `polyCauchyLevel2_zero_right`, `polyCauchyLevel2_two_mul_add_one`,
  `polyCauchyLevel2_two_mul`: poly-Cauchy numbers with level $2$, $\mathfrak{C}_n^{(k)}$,
  $\mathfrak{C}_0^{(k)} = 1$, odd-index vanishing, and the explicit level-$2$ Stirling expression
  $\mathfrak{C}_{2n}^{(k)} = \sum_{m=0}^n \genfrac{[}{]}{0pt}{}{n}{m}_2
  \frac{(-4)^{n - m}}{(2m + 1)^k}$.
- `lif2`, `hasSum_lif2`, `hasSum_polyCauchyLevel2_div_factorial`:
  real-analytic convergence on $\mathbb{R}$ and on $|x| < 1$.
- `exists_polyCauchyLevel2_witness`: concrete non-vacuity and nontriviality witness.

## Source correspondence

- `main.tex`, Section 3 (lines 297–305): definition of
  $\mathrm{Lif}_{2,k}(z)$ and the generating series of $\mathfrak{C}_n^{(k)}$.
- `main.tex`, Section 4 (lines 393–396): explicit expression for
  $\mathfrak{C}_{2n}^{(k)}$ in terms of $\genfrac{[}{]}{0pt}{}{n}{m}_2$.

## Formalization Notes

None in the statements formalized in this module.
-/

@[expose] public section

open Finset PowerSeries
open scoped Topology PowerSeries

namespace Papers.arxiv_2104_09726

/-! ### Formal polylogarithm factorial, inverse hyperbolic sine, and poly-Cauchy numbers -/

section PolyCauchySeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal polylogarithm factorial series with level $2$,
$\mathrm{Lif}_{2, k}(X) = \sum_{m=0}^{\infty} \frac{X^{2m}}{(2m)! (2m + 1)^k}
\in R\llbracket X \rrbracket$, for $k \in \mathbb{Z}$. -/
def lif2Series (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n % 2 = 0 then
      algebraMap ℚ R (((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k))⁻¹)
    else 0

/-- Unfolding identity for `lif2Series`. -/
theorem lif2Series_def (k : ℤ) :
    lif2Series R k =
      PowerSeries.mk fun n ↦
        if n % 2 = 0 then
          algebraMap ℚ R (((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k))⁻¹)
        else 0 :=
  rfl

@[simp, grind =]
theorem coeff_lif2Series (k : ℤ) (n : ℕ) :
    coeff n (lif2Series R k) =
      if n % 2 = 0 then
        algebraMap ℚ R (((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k))⁻¹)
      else 0 :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_lif2Series (k : ℤ) : constantCoeff (lif2Series R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lif2Series]
  simp

@[simp]
theorem map_lif2Series {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    PowerSeries.map f (lif2Series R k) = lif2Series S k := by
  ext n
  rw [coeff_map, coeff_lif2Series, coeff_lif2Series]
  split_ifs <;> simp

/-- Formal power series for $\mathrm{arcsinh}(X) \in R\llbracket X \rrbracket$, defined as the
compositional inverse of `PowerSeries.sinh R`. -/
noncomputable def arcsinhSeries : R⟦X⟧ :=
  (PowerSeries.sinh R).substInvOfIsUnit (by
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, PowerSeries.coeff_sinh_two_mul_add_one]
    simp)

/-- Unfolding identity for `arcsinhSeries`. -/
theorem arcsinhSeries_def :
    arcsinhSeries R = (PowerSeries.sinh R).substInvOfIsUnit (by
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, PowerSeries.coeff_sinh_two_mul_add_one]
      simp) :=
  rfl

@[simp]
theorem constantCoeff_arcsinhSeries : constantCoeff (arcsinhSeries R) = 0 :=
  constantCoeff_substInvOfIsUnit _ _

/-- `arcsinhSeries R` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_arcsinhSeries : HasSubst (arcsinhSeries R) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_arcsinhSeries R)

/-- Right compositional inverse identity $\sinh(\mathrm{arcsinh}(X)) = X$. -/
@[simp]
theorem sinh_subst_arcsinhSeries :
    (PowerSeries.sinh R).subst (arcsinhSeries R) = (PowerSeries.X : R⟦X⟧) :=
  subst_substInvOfIsUnit_right (PowerSeries.sinh R) (constantCoeff_sinh R) _

/-- Left compositional inverse identity $\mathrm{arcsinh}(\sinh(X)) = X$. -/
@[simp]
theorem arcsinhSeries_subst_sinh :
    (arcsinhSeries R).subst (PowerSeries.sinh R) = (PowerSeries.X : R⟦X⟧) :=
  subst_substInvOfIsUnit_left (PowerSeries.sinh R) (constantCoeff_sinh R) _

private lemma derivative_sinh : d⁄dX (PowerSeries.sinh R) = PowerSeries.cosh R := by
  ext n
  rw [coeff_derivative, coeff_sinh, coeff_cosh]
  rcases Nat.even_or_odd n with heven | hodd
  · have hodd' : Odd (n + 1) := heven.add_one
    rw [ite_eq_left hodd', ite_eq_left heven, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    simp only [one_div]
    rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n,
      ← map_add (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
    congr 1
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn, hfac]
  · have heven' : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hodd.add_one
    have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    rw [ite_eq_right heven', ite_eq_right hnot_even, zero_mul]

private lemma derivative_cosh : d⁄dX (PowerSeries.cosh R) = PowerSeries.sinh R := by
  ext n
  rw [coeff_derivative, coeff_cosh, coeff_sinh]
  rcases Nat.even_or_odd n with heven | hodd
  · have hnot_even : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr heven.add_one
    have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    rw [ite_eq_right hnot_even, ite_eq_right hnot_odd, zero_mul]
  · have heven' : Even (n + 1) := hodd.add_one
    rw [ite_eq_left heven', ite_eq_left hodd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    simp only [one_div]
    rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n,
      ← map_add (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
    congr 1
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn, hfac]

private lemma cosh_sq_sub_sinh_sq :
    (PowerSeries.cosh R) ^ 2 - (PowerSeries.sinh R) ^ 2 = 1 := by
  suffices hQ : (PowerSeries.cosh ℚ) ^ 2 - (PowerSeries.sinh ℚ) ^ 2 = 1 by
    simpa only [map_sub, map_pow, map_cosh, map_sinh, map_one] using
      congrArg (PowerSeries.map (algebraMap ℚ R)) hQ
  apply derivative.ext
  · rw [map_sub, derivative_pow, derivative_pow, show 2 - 1 = 1 by rfl, pow_one, pow_one,
      derivative_cosh, derivative_sinh, derivative_one]
    push_cast
    ring
  · simp [map_sub, map_pow]

private lemma one_add_X_sq_mul_deriv_arcsinh_sq :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * (d⁄dX (arcsinhSeries R)) ^ 2 = 1 := by
  have ha := hasSubst_arcsinhSeries R
  have hd := congrArg d⁄dX (sinh_subst_arcsinhSeries R)
  rw [derivative_subst ha, derivative_sinh, derivative_X] at hd
  have hsq :
      ((PowerSeries.cosh R).subst (arcsinhSeries R)) ^ 2 -
          ((PowerSeries.sinh R).subst (arcsinhSeries R)) ^ 2 = 1 := by
    rw [← subst_pow ha, ← subst_pow ha, ← subst_sub ha, cosh_sq_sub_sinh_sq]
    rw [← coe_substAlgHom ha, map_one]
  rw [sinh_subst_arcsinhSeries] at hsq
  have hsq' : ((PowerSeries.cosh R).subst (arcsinhSeries R)) ^ 2 =
      1 + (PowerSeries.X : R⟦X⟧) ^ 2 :=
    eq_add_of_sub_eq hsq
  calc (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * (d⁄dX (arcsinhSeries R)) ^ 2
      = (((PowerSeries.cosh R).subst (arcsinhSeries R)) * d⁄dX (arcsinhSeries R)) ^ 2 := by
        rw [mul_pow, ← hsq']
    _ = 1 := by rw [hd, one_pow]

private lemma isUnit_deriv_arcsinh : IsUnit (d⁄dX (arcsinhSeries R)) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  have h1 : coeff 1 (arcsinhSeries R) = 1 := by
    rw [arcsinhSeries_def, coeff_one_substInvOfIsUnit]
    rw [show (IsUnit.unit _ : Rˣ) = 1 from Units.ext (by
      rw [Units.val_one, IsUnit.unit_spec, show (1 : ℕ) = 2 * 0 + 1 by rfl,
        coeff_sinh_two_mul_add_one]
      simp), inv_one, Units.val_one]
  rw [h1]
  simp

private lemma one_add_X_sq_mul_deriv2_arcsinh :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX (d⁄dX (arcsinhSeries R)) +
      (PowerSeries.X : R⟦X⟧) * d⁄dX (arcsinhSeries R) = 0 := by
  have hd := congrArg d⁄dX (one_add_X_sq_mul_deriv_arcsinh_sq R)
  rw [Derivation.leibniz, derivative_one, map_add, derivative_one, zero_add,
    derivative_pow, show 2 - 1 = 1 by rfl, pow_one,
    derivative_pow, show 2 - 1 = 1 by rfl, pow_one,
    derivative_X, mul_one, smul_eq_mul, smul_eq_mul] at hd
  have h2_unit : IsUnit (2 : R⟦X⟧) := by
    have hq : IsUnit (2 : ℚ) := by norm_num
    simpa [PowerSeries.C_eq_algebraMap, map_ofNat] using
      hq.map (PowerSeries.C.comp (algebraMap ℚ R))
  have h2u : IsUnit (2 * d⁄dX (arcsinhSeries R)) :=
    h2_unit.mul (isUnit_deriv_arcsinh R)
  have hprod :
      (2 * d⁄dX (arcsinhSeries R)) *
          ((1 + (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX (d⁄dX (arcsinhSeries R)) +
            (PowerSeries.X : R⟦X⟧) * d⁄dX (arcsinhSeries R)) = 0 := by
    calc (2 * d⁄dX (arcsinhSeries R)) *
            ((1 + (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX (d⁄dX (arcsinhSeries R)) +
              (PowerSeries.X : R⟦X⟧) * d⁄dX (arcsinhSeries R))
        = (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * (↑2 * d⁄dX (arcsinhSeries R) *
            d⁄dX (d⁄dX (arcsinhSeries R))) + d⁄dX (arcsinhSeries R) ^ 2 * (↑2 * PowerSeries.X) := by
          ring
      _ = 0 := hd
  exact h2u.mul_right_eq_zero.mp hprod

end PolyCauchySeries

private lemma arcsinh_ode_uniq {D : ℚ⟦X⟧}
    (h0 : PowerSeries.coeff 0 D = 0) (h1 : PowerSeries.coeff 1 D = 0)
    (hode : (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * d⁄dX (d⁄dX D) +
      (PowerSeries.X : ℚ⟦X⟧) * d⁄dX D = 0) :
    D = 0 := by
  have hcoeff : ∀ r : ℕ, PowerSeries.coeff r D = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | n
      · exact h0
      · exact h1
      · have hn := congrArg (PowerSeries.coeff n) hode
        rw [map_add, add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul',
          ← pow_one (PowerSeries.X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul'] at hn
        rcases n with _ | _ | k
        · simp only [Nat.reduceLeDiff, ↓reduceIte, add_zero, map_zero] at hn
          norm_num at hn
          exact hn
        · simp only [show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte, add_zero,
            show (1 : ℕ) ≤ 1 by decide, Nat.sub_self, PowerSeries.coeff_derivative, h1,
            zero_mul, map_zero] at hn
          norm_num at hn
          exact hn
        · simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show 1 ≤ k + 2 by omega,
            show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega,
            PowerSeries.coeff_derivative, map_zero] at hn
          have hk : PowerSeries.coeff (k + 2) D = 0 := ih (k + 2) (by omega)
          rw [show k + 1 + 1 = k + 2 by omega, hk] at hn
          have hfac : ((k + 3 : ℚ) * (k + 4 : ℚ)) ≠ 0 := by positivity
          push_cast at hn
          exact mul_right_cancel₀ hfac (by linarith)
  ext r
  simp [hcoeff r]

private lemma arcsinhSeries_pow_two_mul_rat (m : ℕ) :
    ((1 / ((2 * m).factorial : ℚ)) • (arcsinhSeries ℚ) ^ (2 * m)) =
      PowerSeries.mk fun r ↦
        if r % 2 = 0 ∧ 2 * m ≤ r then
          (-4 : ℚ) ^ (r / 2 - m) * (stirlingFirstLevel 2 (r / 2) m : ℚ) / (r.factorial : ℚ)
        else 0 := by
  induction m with
  | zero =>
    ext r
    cases r with
    | zero => simp
    | succ r =>
      simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_zero,
        coeff_one, Nat.succ_ne_zero, ↓reduceIte, coeff_mk]
      split_ifs with h
      · have heven : ∃ n, r + 1 = 2 * n := ⟨(r + 1) / 2, by omega⟩
        obtain ⟨n, hn⟩ := heven
        have hn1 : 1 ≤ n := by omega
        rw [hn, show 2 * n / 2 = n by omega, Nat.sub_zero,
          show n = (n - 1) + 1 by omega, stirlingFirstLevel_succ_zero, Nat.cast_zero,
          mul_zero, zero_div]
      · rfl
  | succ m ih =>
    let E : ℚ⟦X⟧ := (1 / ((2 * (m + 1)).factorial : ℚ)) • (arcsinhSeries ℚ) ^ (2 * (m + 1))
    let F : ℚ⟦X⟧ := PowerSeries.mk fun r ↦
      if r % 2 = 0 ∧ 2 * (m + 1) ≤ r then
        (-4 : ℚ) ^ (r / 2 - (m + 1)) * (stirlingFirstLevel 2 (r / 2) (m + 1) : ℚ) /
          (r.factorial : ℚ)
      else 0
    have hE_ode :
        (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * d⁄dX (d⁄dX E) + (PowerSeries.X : ℚ⟦X⟧) * d⁄dX E =
          ((1 / ((2 * m).factorial : ℚ)) • (arcsinhSeries ℚ) ^ (2 * m)) := by
      let A := arcsinhSeries ℚ
      have hderiv1 : d⁄dX E =
          (1 / ((2 * m + 1).factorial : ℚ)) • (A ^ (2 * m + 1) * d⁄dX A) := by
        dsimp only [E, A]
        rw [Derivation.map_smul, derivative_pow, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
        simp only [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
        push_cast
        have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2m : ((2 * m + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hc :
            PowerSeries.C (1 / ((2 * (m : ℚ) + 1 + 1) * ((2 * m + 1).factorial : ℚ))) *
              PowerSeries.C (2 * (m : ℚ) + 1 + 1) =
              PowerSeries.C (1 / ((2 * m + 1).factorial : ℚ)) := by
          rw [← map_mul]
          congr 1
          push_cast at h2m
          field_simp [hfac, h2m]
        calc PowerSeries.C (1 / ((2 * (m : ℚ) + 1 + 1) * ((2 * m + 1).factorial : ℚ))) *
                ((2 * PowerSeries.C (m : ℚ) + 1 + 1) * A ^ (2 * m + 1) * d⁄dX A)
            = PowerSeries.C (1 / ((2 * (m : ℚ) + 1 + 1) * ((2 * m + 1).factorial : ℚ))) *
                PowerSeries.C (2 * (m : ℚ) + 1 + 1) * (A ^ (2 * m + 1) * d⁄dX A) := by
              simp only [map_add, map_mul, map_ofNat, map_one]; ring
          _ = PowerSeries.C (1 / ((2 * m + 1).factorial : ℚ)) * (A ^ (2 * m + 1) * d⁄dX A) := by
              rw [hc]
      have hderiv2 : d⁄dX (d⁄dX E) =
          ((1 / ((2 * m).factorial : ℚ)) • (A ^ (2 * m) * (d⁄dX A) ^ 2)) +
          ((1 / ((2 * m + 1).factorial : ℚ)) • (A ^ (2 * m + 1) * d⁄dX (d⁄dX A))) := by
        rw [hderiv1, Derivation.map_smul, Derivation.leibniz, derivative_pow,
          show 2 * m + 1 - 1 = 2 * m by omega, Nat.factorial_succ (2 * m)]
        simp only [smul_eq_mul, Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
        push_cast
        have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2m1 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hc :
            PowerSeries.C (1 / ((2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ))) *
              PowerSeries.C (2 * (m : ℚ) + 1) =
              PowerSeries.C (1 / ((2 * m).factorial : ℚ)) := by
          rw [← map_mul]
          congr 1
          push_cast at h2m1
          field_simp [hfac, h2m1]
        calc PowerSeries.C (1 / ((2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ))) *
                (A ^ (2 * m + 1) * d⁄dX (d⁄dX A) +
                  d⁄dX A * ((2 * PowerSeries.C (m : ℚ) + 1) * A ^ (2 * m) * d⁄dX A))
            = (PowerSeries.C (1 / ((2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ))) *
                PowerSeries.C (2 * (m : ℚ) + 1)) * (A ^ (2 * m) * (d⁄dX A) ^ 2) +
              PowerSeries.C (1 / ((2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ))) *
                (A ^ (2 * m + 1) * d⁄dX (d⁄dX A)) := by
              simp only [map_add, map_mul, map_ofNat, map_one]; ring
          _ = PowerSeries.C (1 / ((2 * m).factorial : ℚ)) * (A ^ (2 * m) * (d⁄dX A) ^ 2) +
              PowerSeries.C (1 / ((2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ))) *
                (A ^ (2 * m + 1) * d⁄dX (d⁄dX A)) := by
              rw [hc]
      rw [hderiv2, hderiv1]
      have h1 := one_add_X_sq_mul_deriv_arcsinh_sq ℚ
      have h2 := one_add_X_sq_mul_deriv2_arcsinh ℚ
      dsimp only [A] at h1 h2 ⊢
      calc (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (((1 / ((2 * m).factorial : ℚ)) • (A ^ (2 * m) * (d⁄dX A) ^ 2)) +
                ((1 / ((2 * m + 1).factorial : ℚ)) • (A ^ (2 * m + 1) * d⁄dX (d⁄dX A)))) +
            (PowerSeries.X : ℚ⟦X⟧) *
              ((1 / ((2 * m + 1).factorial : ℚ)) • (A ^ (2 * m + 1) * d⁄dX A))
          = (1 / ((2 * m).factorial : ℚ)) •
              (A ^ (2 * m) * ((1 + PowerSeries.X ^ 2) * (d⁄dX A) ^ 2)) +
            (1 / ((2 * m + 1).factorial : ℚ)) • (A ^ (2 * m + 1) *
              ((1 + PowerSeries.X ^ 2) * d⁄dX (d⁄dX A) + PowerSeries.X * d⁄dX A)) := by
            simp only [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]; ring
        _ = (1 / ((2 * m).factorial : ℚ)) • A ^ (2 * m) := by
            rw [h1, h2, mul_one, mul_zero, smul_zero, add_zero]
    have hF_ode :
        (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * d⁄dX (d⁄dX F) + (PowerSeries.X : ℚ⟦X⟧) * d⁄dX F =
          ((1 / ((2 * m).factorial : ℚ)) • (arcsinhSeries ℚ) ^ (2 * m)) := by
      rw [ih]
      ext r
      rw [map_add, add_mul, one_mul, map_add, coeff_derivative, coeff_derivative,
        coeff_X_pow_mul', ← pow_one (PowerSeries.X : ℚ⟦X⟧), coeff_X_pow_mul', coeff_mk]
      rcases r with _ | _ | k
      · simp only [Nat.zero_add, Nat.reduceLeDiff, ↓reduceIte, add_zero, coeff_mk,
          Nat.zero_mod, true_and]
        by_cases hm0 : m = 0
        · subst hm0
          norm_num [Nat.factorial]
        · have h2m : ¬ (2 * (m + 1) ≤ 2) := by omega
          have hm0' : ¬ (2 * m ≤ 0) := by omega
          rw [ite_eq_right h2m, ite_eq_right hm0']
          ring
      · simp only [Nat.reduceAdd, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte, add_zero,
          show (1 : ℕ) ≤ 1 by decide, Nat.sub_self, coeff_derivative, coeff_mk, F]
        simp
      · rw [ite_eq_left (by omega : 2 ≤ k + 2), ite_eq_left (by omega : 1 ≤ k + 2),
          show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega,
          coeff_derivative, coeff_derivative]
        simp only [F, coeff_mk]
        rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · have hev1 : (n + n + 2 + 2) % 2 = 0 := by omega
          have hev2 : (n + n + 2) % 2 = 0 := by omega
          have hdiv1 : (n + n + 2 + 2) / 2 = n + 2 := by omega
          have hdiv2 : (n + n + 2) / 2 = n + 1 := by omega
          rw [show n + n + 2 + 1 + 1 = n + n + 2 + 2 by omega,
            show n + n + 1 + 1 = n + n + 2 by omega]
          by_cases hmn : m ≤ n
          · have h_lhs1 : (n + n + 2 + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ n + n + 2 + 2 :=
              ⟨hev1, by omega⟩
            have h_lhs2 : (n + n + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ n + n + 2 := ⟨hev2, by omega⟩
            have h_rhs : (n + n + 2) % 2 = 0 ∧ 2 * m ≤ n + n + 2 := ⟨hev2, by omega⟩
            rw [ite_eq_left h_lhs1, ite_eq_left h_lhs2, ite_eq_left h_rhs, hdiv1, hdiv2]
            have hfac2n2 : ((n + n + 4).factorial : ℚ) =
                ((n + n + 4 : ℕ) : ℚ) * ((n + n + 3 : ℕ) : ℚ) *
                  ((n + n + 2).factorial : ℚ) := by
              rw [show n + n + 4 = (n + n + 3) + 1 by omega,
                Nat.factorial_succ (n + n + 3), Nat.factorial_succ (n + n + 2),
                Nat.cast_mul, Nat.cast_mul]
              ring
            have hst : stirlingFirstLevel 2 (n + 2) (m + 1) =
                stirlingFirstLevel 2 (n + 1) m +
                  (n + 1) ^ 2 * stirlingFirstLevel 2 (n + 1) (m + 1) := by
              rw [show n + 2 = (n + 1) + 1 by omega, stirlingFirstLevel_succ_succ]
            have hpow : (-4 : ℚ) ^ (n + 2 - (m + 1)) = -4 * (-4 : ℚ) ^ (n + 1 - (m + 1)) := by
              rw [show n + 2 - (m + 1) = (n + 1 - (m + 1)) + 1 by omega, pow_succ']
            have hsub : n + 2 - (m + 1) = n + 1 - m := by omega
            have hfac0 : ((n + n + 2).factorial : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hne1 : ((n + n + 4 : ℕ) : ℚ) ≠ 0 := by positivity
            have hne2 : ((n + n + 3 : ℕ) : ℚ) ≠ 0 := by positivity
            rw [show n + n + 2 + 2 = n + n + 4 by omega, hfac2n2, hst, ← hsub, hpow]
            push_cast
            field_simp [hfac0, hne1, hne2]
            ring
          · have hlt : n < m := by omega
            by_cases hmeq : m = n + 1
            · subst hmeq
              have h_lhs1 : (n + n + 2 + 2) % 2 = 0 ∧ 2 * (n + 1 + 1) ≤ n + n + 2 + 2 :=
                ⟨hev1, by omega⟩
              have h_lhs2 : ¬ ((n + n + 2) % 2 = 0 ∧ 2 * (n + 1 + 1) ≤ n + n + 2) := by omega
              have h_rhs : (n + n + 2) % 2 = 0 ∧ 2 * (n + 1) ≤ n + n + 2 := ⟨hev2, by omega⟩
              rw [ite_eq_left h_lhs1, ite_eq_right h_lhs2, ite_eq_left h_rhs, hdiv1, hdiv2,
                show n + 2 - (n + 1 + 1) = 0 by omega, show n + 1 - (n + 1) = 0 by omega,
                stirlingFirstLevel_self, stirlingFirstLevel_self]
              have hfac2n2 : ((n + n + 2 + 2).factorial : ℚ) =
                  ((n + n + 4 : ℕ) : ℚ) * ((n + n + 3 : ℕ) : ℚ) *
                    ((n + n + 2).factorial : ℚ) := by
                rw [show n + n + 2 + 2 = (n + n + 3) + 1 by omega,
                  Nat.factorial_succ (n + n + 3), Nat.factorial_succ (n + n + 2),
                  Nat.cast_mul, Nat.cast_mul]
                ring
              have hfac0 : ((n + n + 2).factorial : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hne1 : ((n + n + 4 : ℕ) : ℚ) ≠ 0 := by positivity
              have hne2 : ((n + n + 3 : ℕ) : ℚ) ≠ 0 := by positivity
              rw [hfac2n2]
              push_cast
              field_simp [hfac0, hne1, hne2]
              ring
            · have hlt2 : n + 1 < m := by omega
              have h1 : ¬ ((n + n + 2 + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ n + n + 2 + 2) := by omega
              have h2' : ¬ ((n + n + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ n + n + 2) := by omega
              have h3' : ¬ ((n + n + 2) % 2 = 0 ∧ 2 * m ≤ n + n + 2) := by omega
              rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3']
              ring
        · have h1 : ¬ ((2 * n + 1 + 2 + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ 2 * n + 1 + 2 + 2) := by omega
          have h2' : ¬ ((2 * n + 1 + 2) % 2 = 0 ∧ 2 * (m + 1) ≤ 2 * n + 1 + 2) := by omega
          have h3' : ¬ ((2 * n + 1 + 2) % 2 = 0 ∧ 2 * m ≤ 2 * n + 1 + 2) := by omega
          rw [show 2 * n + 1 + 2 + 1 + 1 = 2 * n + 1 + 2 + 2 by omega,
            show 2 * n + 1 + 1 + 1 = 2 * n + 1 + 2 by omega,
            ite_eq_right h1, ite_eq_right h2', ite_eq_right h3']
          ring
    have hdiff0 : coeff 0 (E - F) = 0 := by
      simp only [map_sub, E, F, coeff_smul, coeff_mk, smul_eq_mul]
      have h0c : coeff 0 ((arcsinhSeries ℚ) ^ (2 * (m + 1))) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_arcsinhSeries,
          zero_pow (by omega : 2 * (m + 1) ≠ 0)]
      rw [h0c, mul_zero, ite_eq_right (by omega), sub_zero]
    have hdiff1 : coeff 1 (E - F) = 0 := by
      simp only [map_sub, E, F, coeff_smul, coeff_mk, smul_eq_mul]
      have h1c : coeff 1 ((arcsinhSeries ℚ) ^ (2 * (m + 1))) = 0 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, coeff_one_mul]
        have hcc0 : constantCoeff ((arcsinhSeries ℚ) ^ (2 * m + 1)) = 0 := by
          rw [map_pow, constantCoeff_arcsinhSeries, zero_pow (by omega : 2 * m + 1 ≠ 0)]
        rw [hcc0, constantCoeff_arcsinhSeries, mul_zero, mul_zero, add_zero]
      rw [h1c, mul_zero, ite_eq_right (by omega), sub_zero]
    have hdiff_ode :
        (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * d⁄dX (d⁄dX (E - F)) +
          (PowerSeries.X : ℚ⟦X⟧) * d⁄dX (E - F) = 0 := by
      simp only [map_sub]
      linear_combination hE_ode - hF_ode
    exact sub_eq_zero.mp (arcsinh_ode_uniq hdiff0 hdiff1 hdiff_ode)

/-- Poly-Cauchy numbers with level $2$, $\mathfrak{C}_n^{(k)} \in \mathbb{Q}$, defined by the
generating function $\mathrm{Lif}_{2, k}(\mathrm{arcsinh}\, X) = \sum_{n=0}^{\infty}
\mathfrak{C}_n^{(k)} \frac{X^n}{n!}$ (Section 3, line 299). -/
noncomputable def polyCauchyLevel2 (k : ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n ((lif2Series ℚ k).subst (arcsinhSeries ℚ))

/-- Unfolding identity for `polyCauchyLevel2`. -/
theorem polyCauchyLevel2_def (k : ℤ) (n : ℕ) :
    polyCauchyLevel2 k n =
      (n.factorial : ℚ) *
        PowerSeries.coeff n ((lif2Series ℚ k).subst (arcsinhSeries ℚ)) :=
  rfl

/-- Odd-indexed poly-Cauchy numbers with level $2$ vanish: $\mathfrak{C}_{2n + 1}^{(k)} = 0$. -/
@[simp]
theorem polyCauchyLevel2_two_mul_add_one (k : ℤ) (n : ℕ) :
    polyCauchyLevel2 k (2 * n + 1) = 0 := by
  rw [polyCauchyLevel2_def, PowerSeries.coeff_subst' (hasSubst_arcsinhSeries ℚ)]
  have h0 : ∀ d : ℕ, PowerSeries.coeff d (lif2Series ℚ k) •
      PowerSeries.coeff (2 * n + 1) ((arcsinhSeries ℚ) ^ d) = 0 := by
    intro d
    rw [coeff_lif2Series]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := Nat.even_iff.mpr hd
      rw [← two_mul]
      have hm := congrArg (PowerSeries.coeff (2 * n + 1))
        (arcsinhSeries_pow_two_mul_rat m)
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, ite_eq_right (by omega),
        smul_eq_mul, one_div] at hm
      have hfac0 : ((2 * m).factorial : ℚ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hcoef : PowerSeries.coeff (2 * n + 1) ((arcsinhSeries ℚ) ^ (2 * m)) = 0 :=
        mul_left_cancel₀ hfac0 (by simpa using hm)
      rw [hcoef, smul_zero]
    · rw [zero_smul]
  rw [finsum_eq_zero_of_forall_eq_zero h0, mul_zero]

/-- Explicit level-$2$ Stirling expression for $\mathfrak{C}_{2n}^{(k)}$ (Section 4, line 395):
$\mathfrak{C}_{2n}^{(k)} = \sum_{m=0}^n \genfrac{[}{]}{0pt}{}{n}{m}_2
\frac{(-4)^{n - m}}{(2m + 1)^k}$. -/
theorem polyCauchyLevel2_two_mul (k : ℤ) (n : ℕ) :
    polyCauchyLevel2 k (2 * n) =
      ∑ m ∈ Finset.range (n + 1),
        (stirlingFirstLevel 2 n m : ℚ) * (-4 : ℚ) ^ (n - m) / ((2 * m + 1 : ℚ) ^ k) := by
  rw [polyCauchyLevel2_def, PowerSeries.coeff_subst' (hasSubst_arcsinhSeries ℚ)]
  have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (lif2Series ℚ k) •
      PowerSeries.coeff (2 * n) ((arcsinhSeries ℚ) ^ d)) =
      fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
        (stirlingFirstLevel 2 n (d / 2) : ℚ) * (-4 : ℚ) ^ (n - d / 2) /
          (((2 * n).factorial : ℚ) * ((d + 1 : ℚ) ^ k))
      else 0 := by
    ext d
    rw [coeff_lif2Series]
    by_cases hd1 : d % 2 = 0
    · rw [ite_eq_left hd1]
      by_cases hd2 : ∃ m ∈ Finset.range (n + 1), d = 2 * m
      · rw [ite_eq_left hd2]
        obtain ⟨m, hm, rfl⟩ := hd2
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hpow := congrArg (PowerSeries.coeff (2 * n))
          (arcsinhSeries_pow_two_mul_rat m)
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, one_div,
          ite_eq_left (⟨by omega, by omega⟩ : (2 * n) % 2 = 0 ∧ 2 * m ≤ 2 * n),
          show (2 * n) / 2 = n by omega] at hpow
        have hfac0 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hcoeff :
            PowerSeries.coeff (2 * n) ((arcsinhSeries ℚ) ^ (2 * m)) =
              ((2 * m).factorial : ℚ) * ((-4 : ℚ) ^ (n - m) *
                (stirlingFirstLevel 2 n m : ℚ) / ((2 * n).factorial : ℚ)) := by
          calc PowerSeries.coeff (2 * n) ((arcsinhSeries ℚ) ^ (2 * m))
              = ((2 * m).factorial : ℚ) *
                  (((2 * m).factorial : ℚ)⁻¹ *
                    PowerSeries.coeff (2 * n) ((arcsinhSeries ℚ) ^ (2 * m))) := by
                  field_simp [hfac0]
            _ = _ := by rw [hpow]
        rw [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, hcoeff,
          show (2 * m) / 2 = m by omega]
        push_cast
        field_simp [hfac0]
      · rw [ite_eq_right hd2]
        have hd_ev : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
        obtain ⟨m, rfl⟩ := hd_ev
        have hlt : n < m := by
          by_contra hle
          exact hd2 ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
        have hpow := congrArg (PowerSeries.coeff (2 * n))
          (arcsinhSeries_pow_two_mul_rat m)
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul,
          ite_eq_right (by omega : ¬ ((2 * n) % 2 = 0 ∧ 2 * m ≤ 2 * n))] at hpow
        have hfac0 : (1 / ((2 * m).factorial : ℚ)) ≠ 0 :=
          one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hcoef : PowerSeries.coeff (2 * n) ((arcsinhSeries ℚ) ^ (2 * m)) = 0 :=
          mul_left_cancel₀ hfac0 (by simpa using hpow)
        rw [hcoef, smul_zero]
    · rw [ite_eq_right hd1, zero_smul]
      symm
      rw [ite_eq_right]
      intro ⟨m, _, hdm⟩
      omega
  have hsupp :
      Function.support (fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
        (stirlingFirstLevel 2 n (d / 2) : ℚ) * (-4 : ℚ) ^ (n - d / 2) /
          (((2 * n).factorial : ℚ) * ((d + 1 : ℚ) ^ k))
      else 0) ⊆ (Finset.range (n + 1)).image (2 * ·) := by
    intro d hd
    rw [Function.mem_support] at hd
    by_contra hnot
    apply hd
    rw [ite_eq_right]
    intro ⟨m, hm, hdm⟩
    exact hnot (Finset.mem_image.mpr ⟨m, hm, hdm.symm⟩)
  rw [hfin, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [ite_eq_left ⟨m, hm, rfl⟩, show (2 * m) / 2 = m by omega]
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hfac0]

/-- Zeroth poly-Cauchy number with level $2$: $\mathfrak{C}_0^{(k)} = 1$. -/
@[simp]
theorem polyCauchyLevel2_zero_right (k : ℤ) : polyCauchyLevel2 k 0 = 1 := by
  rw [show (0 : ℕ) = 2 * 0 by rfl, polyCauchyLevel2_two_mul]
  simp

private lemma sum_stirlingFirstLevel_two_mul_four_pow_le (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), 4 ^ (n - m) * stirlingFirstLevel 2 n m ≤ (2 * n).factorial := by
  have hQ : (∑ m ∈ Finset.range (n + 1),
      (4 : ℚ) ^ (n - m) * (stirlingFirstLevel 2 n m : ℚ)) =
      ∏ j ∈ Finset.range n, (1 + 4 * (j : ℚ) ^ 2) := by
    have hev := eval_risingLevelPoly_eq_sum_stirlingFirstLevel (by decide : 1 ≤ 2)
      (R := ℚ) n (1 / 4 : ℚ)
    have hmul := congrArg ((4 : ℚ) ^ n * ·) hev
    have hlhs : (4 : ℚ) ^ n * ∏ j ∈ Finset.range n, (1 / 4 + ((j ^ 2 : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range n, (1 + 4 * (j : ℚ) ^ 2) := by
      rw [show (4 : ℚ) ^ n = ∏ _j ∈ Finset.range n, (4 : ℚ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hrhs : (4 : ℚ) ^ n * ∑ m ∈ Finset.range (n + 1),
        (stirlingFirstLevel 2 n m : ℚ) * (1 / 4 : ℚ) ^ m =
        ∑ m ∈ Finset.range (n + 1), (4 : ℚ) ^ (n - m) * (stirlingFirstLevel 2 n m : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h4pow : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - m) * (4 : ℚ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
      rw [h4pow, one_div_pow]
      field_simp
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  have hN : ∑ m ∈ Finset.range (n + 1), 4 ^ (n - m) * stirlingFirstLevel 2 n m =
      ∏ j ∈ Finset.range n, (1 + 4 * j ^ 2) := by
    exact_mod_cast hQ
  rw [hN]
  have hfac : ∀ r : ℕ, ∏ j ∈ Finset.range r, (2 * j + 1) * (2 * j + 2) = (2 * r).factorial := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
        Nat.factorial_succ (2 * r + 1), Nat.factorial_succ (2 * r)]
      ring
  rw [← hfac n]
  exact Finset.prod_le_prod fun j _ ↦ by nlinarith

private lemma summable_two_mul_add_one_pow_mul_half_pow (K : ℕ) :
    Summable (fun m : ℕ ↦ (2 * (m : ℝ) + 1) ^ K * (1 / 2 : ℝ) ^ (2 * m)) := by
  have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ K * (1 / 4 : ℝ) ^ m) := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one K
      (r := (1 / 4 : ℝ)) (by norm_num)).comp_injective Nat.succ_injective
    have h4 : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ K * (1 / 4 : ℝ) ^ m) =
        fun m : ℕ ↦ 4 * (((m + 1 : ℕ) : ℝ) ^ K * (1 / 4 : ℝ) ^ (m + 1)) := by
      ext m; rw [pow_succ']; ring
    rw [h4]
    exact hs.mul_left 4
  refine (hbase.mul_left ((2 : ℝ) ^ K)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hle : 2 * (m : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow : (2 * (m : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * ((m + 1 : ℕ) : ℝ) ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle K
  have hhalf : (1 / 2 : ℝ) ^ (2 * m) = (1 / 4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  rw [hhalf]
  calc (2 * (m : ℝ) + 1) ^ K * (1 / 4 : ℝ) ^ m
      ≤ ((2 : ℝ) ^ K * ((m + 1 : ℕ) : ℝ) ^ K) * (1 / 4 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (by norm_num) m)
    _ = (2 : ℝ) ^ K * (((m + 1 : ℕ) : ℝ) ^ K * (1 / 4 : ℝ) ^ m) := by ring

/-- Real polylogarithm factorial function with level $2$:
$\mathrm{Lif}_{2, k}(z) = \sum_{m=0}^{\infty} \frac{z^{2m}}{(2m)! (2m + 1)^k}$
(Section 3, line 304). -/
noncomputable def lif2 (k : ℤ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, z ^ (2 * m) / (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k))

/-- Unfolding identity for `lif2`. -/
theorem lif2_def (k : ℤ) (z : ℝ) :
    lif2 k z = ∑' m : ℕ, z ^ (2 * m) / (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k)) :=
  rfl

/-- Evaluation of `lif2` at $0$: $\mathrm{Lif}_{2, k}(0) = 1$. -/
@[simp]
theorem lif2_zero (k : ℤ) : lif2 k 0 = 1 := by
  rw [lif2_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

/-- Convergence of the defining series of `lif2 k z` for every $k \in \mathbb{Z}$ and
$z \in \mathbb{R}$. -/
theorem hasSum_lif2 (k : ℤ) (z : ℝ) :
    HasSum (fun m : ℕ ↦ z ^ (2 * m) / (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k)))
      (lif2 k z) := by
  refine Summable.hasSum ?_
  have hbound : Summable (fun m : ℕ ↦
      Real.exp (2 * |z|) * ((2 * (m : ℝ) + 1) ^ k.natAbs * (1 / 2 : ℝ) ^ (2 * m))) :=
    (summable_two_mul_add_one_pow_mul_half_pow k.natAbs).mul_left (Real.exp (2 * |z|))
  refine hbound.of_norm_bounded fun m ↦ ?_
  have hexp_le : (2 * |z|) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp (2 * |z|) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial (2 * |z|)).le_tsum (2 * m) (fun _ _ ↦ by positivity)
  have hpow_le : (2 * (m : ℝ) + 1) ^ (-k) ≤ (2 * (m : ℝ) + 1) ^ k.natAbs := by
    by_cases hk0 : 0 ≤ -k
    · have hk_eq : -k = (k.natAbs : ℤ) := by omega
      rw [hk_eq, zpow_natCast]
    · exact (zpow_le_one_of_nonpos₀ (by linarith) (by omega)).trans (one_le_pow₀ (by linarith))
  have hpos_m : 0 < (2 * (m : ℝ) + 1) ^ k := zpow_pos (by positivity) k
  have hfac_abs : |((2 * m).factorial : ℝ)| = ((2 * m).factorial : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, hfac_abs, abs_of_pos hpos_m,
    div_eq_mul_inv, mul_inv, ← zpow_neg]
  have hsplit : |z| ^ (2 * m) * (((2 * m).factorial : ℝ)⁻¹ * (2 * (m : ℝ) + 1) ^ (-k)) =
      ((2 * |z|) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ((2 * (m : ℝ) + 1) ^ (-k) * (1 / 2 : ℝ) ^ (2 * m)) := by
    rw [mul_pow, one_div_pow]
    field_simp
  rw [hsplit]
  exact mul_le_mul hexp_le
    (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (by norm_num) _))
    (by positivity) (Real.exp_pos _).le

private noncomputable def arsinhCoeff (r n : ℕ) : ℝ :=
  if r ≤ n then
    (-4 : ℝ) ^ (n - r) * (stirlingFirstLevel 2 n r : ℝ) / ((2 * n).factorial : ℝ)
  else 0

private lemma abs_arsinhCoeff_le_one (r n : ℕ) : |arsinhCoeff r n| ≤ 1 := by
  dsimp only [arsinhCoeff]
  split_ifs with hrn
  · have hle : 4 ^ (n - r) * stirlingFirstLevel 2 n r ≤ (2 * n).factorial := by
      have hsingle : 4 ^ (n - r) * stirlingFirstLevel 2 n r ≤
          ∑ j ∈ Finset.range (n + 1), 4 ^ (n - j) * stirlingFirstLevel 2 n j :=
        Finset.single_le_sum (f := fun j ↦ 4 ^ (n - j) * stirlingFirstLevel 2 n j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrn))
      exact hsingle.trans (sum_stirlingFirstLevel_two_mul_four_pow_le n)
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), div_le_one (by positivity)]
    exact_mod_cast hle
  · norm_num

private lemma summable_arsinhCoeff (r : ℕ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ ↦ arsinhCoeff r n * y ^ (2 * n)) := by
  have hy2 : ‖|y| ^ 2‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |y|)] using
      pow_lt_one₀ (abs_nonneg y) hy two_ne_zero
  refine ((summable_geometric_of_lt_one (sq_nonneg |y|)
    (by simpa [Real.norm_eq_abs] using hy2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  exact mul_le_of_le_one_left (by positivity) (abs_arsinhCoeff_le_one r n)

private lemma exists_radius_sq_lt_one {y : ℝ} (hy : |y| < 1) :
    ∃ R : ℝ, |y| < R ∧ 0 < R ∧ ‖R ^ 2‖ < 1 := by
  obtain ⟨R, hyR, hR1⟩ := exists_between hy
  have hR0 : 0 < R := (abs_nonneg y).trans_lt hyR
  exact ⟨R, hyR, hR0, by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)] using
      pow_lt_one₀ hR0.le hR1 two_ne_zero⟩

private lemma summable_deriv1_arsinhCoeff (r : ℕ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ ↦ (2 * (n : ℝ)) * arsinhCoeff r n * y ^ (2 * n - 1)) := by
  obtain ⟨R, hyR, hR0, hR2⟩ := exists_radius_sq_lt_one hy
  have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (R ^ 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hR2
  refine ((hpow.mul_left (2 / R)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_).of_norm
  cases n with
  | zero => simp
  | succ n =>
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    have h1 : |arsinhCoeff r (n + 1)| * |y| ^ (2 * (n + 1) - 1) ≤ 1 * R ^ (2 * (n + 1) - 1) :=
      mul_le_mul (abs_arsinhCoeff_le_one r (n + 1)) (pow_le_pow_left₀ (abs_nonneg y) hyR.le _)
        (by positivity) zero_le_one
    have h2 : 2 * ((n + 1 : ℕ) : ℝ) * (1 * R ^ (2 * (n + 1) - 1)) =
        2 / R * (((n + 1 : ℕ) : ℝ) ^ 1 * (R ^ 2) ^ (n + 1)) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ (R ^ 2), ← pow_mul, mul_comm 2 n]
      simp only [pow_succ]
      field_simp [hR0.ne']
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))]

private lemma summable_deriv2_arsinhCoeff (r : ℕ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ ↦
      (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff r n * y ^ (2 * n - 2)) := by
  obtain ⟨R, hyR, hR0, hR2⟩ := exists_radius_sq_lt_one hy
  have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (R ^ 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hR2
  refine ((hpow.mul_left (4 / R ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_).of_norm
  cases n with
  | zero => simp
  | succ n =>
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ)),
      abs_of_nonneg (by push_cast; linarith : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) - 1), abs_pow]
    have h1 : |arsinhCoeff r (n + 1)| * |y| ^ (2 * (n + 1) - 2) ≤ 1 * R ^ (2 * (n + 1) - 2) :=
      mul_le_mul (abs_arsinhCoeff_le_one r (n + 1)) (pow_le_pow_left₀ (abs_nonneg y) hyR.le _)
        (by positivity) zero_le_one
    have hle2 : 2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) ≤
        (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    have h2 : (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 * R ^ (2 * (n + 1) - 2)) =
        4 / R ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2) ^ (n + 1)) := by
      rw [show 2 * (n + 1) - 2 = 2 * n by omega, ← pow_mul, mul_comm 2 n,
        show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      field_simp [hR0.ne']
      ring
    calc 2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * |arsinhCoeff r (n + 1)| *
          |y| ^ (2 * (n + 1) - 2)
        = 2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
            (|arsinhCoeff r (n + 1)| * |y| ^ (2 * (n + 1) - 2)) := by ring
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 * R ^ (2 * (n + 1) - 2)) :=
          mul_le_mul hle2 h1 (by positivity) (by positivity)
      _ = 4 / R ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2) ^ (n + 1)) := h2

private lemma hasDerivAt_arsinhSeries_tsum (r : ℕ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (fun t ↦ ∑' n : ℕ, arsinhCoeff r n * t ^ (2 * n))
      (∑' n : ℕ, (2 * (n : ℝ)) * arsinhCoeff r n * y ^ (2 * n - 1)) y ∧
    HasDerivAt (fun t ↦ ∑' n : ℕ, (2 * (n : ℝ)) * arsinhCoeff r n * t ^ (2 * n - 1))
      (∑' n : ℕ, (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff r n * y ^ (2 * n - 2)) y := by
  obtain ⟨R, hyR, hR0, hR2⟩ := exists_radius_sq_lt_one hy
  have hy_mem : y ∈ Metric.ball (0 : ℝ) R := by simpa [Real.dist_eq] using hyR
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := by simpa using hR0
  have ht_open : IsOpen (Metric.ball (0 : ℝ) R) := Metric.isOpen_ball
  have ht_conn : IsPreconnected (Metric.ball (0 : ℝ) R) := (convex_ball (0 : ℝ) R).isPreconnected
  have hS1 : Summable (fun n : ℕ ↦ 2 * (n : ℝ) * R ^ (2 * n - 1)) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 hR2
    refine (hpow.mul_left (2 / R)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ, ← pow_mul, mul_comm 2 n,
        show 2 * (n + 1) = 2 * n + 2 by omega, pow_succ, pow_succ]
      field_simp [hR0.ne']
      ring_nf; rfl
  have hS2 : Summable (fun n : ℕ ↦ (2 * (n : ℝ)) ^ 2 * R ^ (2 * n - 2)) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one 2 hR2
    refine (hpow.mul_left (4 / R ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) - 2 = 2 * n by omega, ← pow_mul, mul_comm 2 n,
        show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      field_simp [hR0.ne']
      ring_nf; rfl
  have h0_lt : |(0 : ℝ)| < 1 := by norm_num
  refine ⟨?_, ?_⟩
  · refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (t : ℝ) ↦ arsinhCoeff r n * t ^ (2 * n))
      (g' := fun (n : ℕ) (t : ℝ) ↦ (2 * (n : ℝ)) * arsinhCoeff r n * t ^ (2 * n - 1))
      hS1 ht_open ht_conn (fun n z _ ↦ ?_) (fun n z hz ↦ ?_)
      h0_mem (summable_arsinhCoeff r h0_lt) hy_mem
    · cases n with
      | zero => simpa using hasDerivAt_const z (arsinhCoeff r 0)
      | succ n =>
        convert (hasDerivAt_pow (2 * (n + 1)) z).const_mul (arsinhCoeff r (n + 1)) using 1
        push_cast; ring
    · cases n with
      | zero => simp
      | succ n =>
        have hzr : |z| < R := by simpa [Real.dist_eq] using hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        have h1 : |arsinhCoeff r (n + 1)| * |z| ^ (2 * (n + 1) - 1) ≤
            1 * R ^ (2 * (n + 1) - 1) :=
          mul_le_mul (abs_arsinhCoeff_le_one r (n + 1)) (pow_le_pow_left₀ (abs_nonneg z) hzr.le _)
            (by positivity) zero_le_one
        nlinarith
  · refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (t : ℝ) ↦ (2 * (n : ℝ)) * arsinhCoeff r n * t ^ (2 * n - 1))
      (g' := fun (n : ℕ) (t : ℝ) ↦
        (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff r n * t ^ (2 * n - 2))
      hS2 ht_open ht_conn (fun n z _ ↦ ?_) (fun n z hz ↦ ?_)
      h0_mem (summable_deriv1_arsinhCoeff r h0_lt) hy_mem
    · cases n with
      | zero => simpa using hasDerivAt_const z (0 : ℝ)
      | succ n =>
        have hd := (hasDerivAt_pow (2 * (n + 1) - 1) z).const_mul
          ((2 * ((n + 1 : ℕ) : ℝ)) * arsinhCoeff r (n + 1))
        convert hd using 1
        rw [show 2 * (n + 1) - 1 - 1 = 2 * n by omega,
          show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
          show 2 * (n + 1) - 2 = 2 * n by omega]
        push_cast
        ring
    · cases n with
      | zero => simp
      | succ n =>
        have hzr : |z| < R := by simpa [Real.dist_eq] using hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ)),
          abs_of_nonneg (by push_cast; linarith : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) - 1), abs_pow]
        have h1 : |arsinhCoeff r (n + 1)| * |z| ^ (2 * (n + 1) - 2) ≤
            1 * R ^ (2 * (n + 1) - 2) :=
          mul_le_mul (abs_arsinhCoeff_le_one r (n + 1)) (pow_le_pow_left₀ (abs_nonneg z) hzr.le _)
            (by positivity) zero_le_one
        have hle2 : 2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) ≤
            (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
        rw [mul_assoc (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1))]
        exact mul_le_mul hle2 (by simpa only [one_mul] using h1) (by positivity) (by positivity)

private lemma arsinhSeries_tsum_ode (r : ℕ) {y : ℝ} (hy : |y| < 1) :
    (1 + y ^ 2) *
        (∑' n : ℕ, (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff (r + 1) n * y ^ (2 * n - 2)) +
      y * (∑' n : ℕ, (2 * (n : ℝ)) * arsinhCoeff (r + 1) n * y ^ (2 * n - 1)) =
      ∑' n : ℕ, arsinhCoeff r n * y ^ (2 * n) := by
  have ha := summable_deriv2_arsinhCoeff (r + 1) hy
  have hb := ha.mul_left (y ^ 2)
  have hd := (summable_deriv1_arsinhCoeff (r + 1) hy).mul_left y
  have ha_shift :
      (∑' n : ℕ, (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff (r + 1) n * y ^ (2 * n - 2)) =
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
          arsinhCoeff (r + 1) (n + 1) * y ^ (2 * n) := by
    rw [ha.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * (n + 1) - 2 = 2 * n by omega]
  have ha_shift_summ : Summable (fun n : ℕ ↦
      (2 * ((n + 1 : ℕ) : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
        arsinhCoeff (r + 1) (n + 1) * y ^ (2 * n)) := by
    rw [← summable_nat_add_iff 1] at ha
    refine ha.congr fun n ↦ ?_
    rw [show 2 * (n + 1) - 2 = 2 * n by omega]
  rw [add_mul, one_mul, ← tsum_mul_left, ← tsum_mul_left, ha_shift,
    ← ha_shift_summ.tsum_add hb, ← (ha_shift_summ.add hb).tsum_add hd]
  refine tsum_congr fun n ↦ ?_
  have hcoeff_eq :
      (2 * ((n + 1 : ℕ) : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * arsinhCoeff (r + 1) (n + 1) +
        (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff (r + 1) n +
        (2 * (n : ℝ)) * arsinhCoeff (r + 1) n = arsinhCoeff r n := by
    dsimp only [arsinhCoeff]
    by_cases hn_lt : n < r
    · have h1 : ¬ r + 1 ≤ n + 1 := by omega
      have h2 : ¬ r + 1 ≤ n := by omega
      have h3 : ¬ r ≤ n := by omega
      simp [h1, h2, h3]
    · by_cases hnr : n = r
      · subst hnr
        rw [ite_eq_left (le_refl _), ite_eq_right (by omega : ¬ n + 1 ≤ n),
          ite_eq_left (le_refl _), Nat.sub_self, Nat.sub_self, pow_zero, one_mul,
          stirlingFirstLevel_self, stirlingFirstLevel_self, Nat.cast_one, mul_one,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]
        push_cast
        have hfac0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac0]
        ring
      · have hle : r + 1 ≤ n := by omega
        rw [ite_eq_left (by omega : r + 1 ≤ n + 1), ite_eq_left hle,
          ite_eq_left (by omega : r ≤ n), stirlingFirstLevel_succ_succ]
        have hfac2n2 : ((2 * (n + 1)).factorial : ℝ) =
            (2 * ((n + 1 : ℕ) : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * ((2 * n).factorial : ℝ) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]
          push_cast
          ring
        have hpow : (-4 : ℝ) ^ (n + 1 - (r + 1)) = -4 * (-4 : ℝ) ^ (n - (r + 1)) := by
          rw [show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega, pow_succ']
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have hfac0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne1 : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have h1n2_ne : (1 + (n : ℝ) * 2) ≠ 0 := by positivity
        rw [hfac2n2, ← hsub, hpow]
        push_cast
        rw [show 2 * ((n : ℝ) + 1) - 1 = 1 + (n : ℝ) * 2 by ring]
        field_simp [hfac0, hne1, h1n2_ne]
        ring
  have hpow1 :
      y ^ 2 * ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff (r + 1) n * y ^ (2 * n - 2)) =
        (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * arsinhCoeff (r + 1) n * y ^ (2 * n) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) - 2 = 2 * n by omega, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      ring
  have hpow2 : y * ((2 * (n : ℝ)) * arsinhCoeff (r + 1) n * y ^ (2 * n - 1)) =
      (2 * (n : ℝ)) * arsinhCoeff (r + 1) n * y ^ (2 * n) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ']
      ring
  rw [hpow1, hpow2]
  linear_combination y ^ (2 * n) * hcoeff_eq

private lemma hasSum_arsinh_pow_two_mul {x : ℝ} (hx : |x| < 1) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        if m ≤ n then
          (-4 : ℝ) ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * x ^ (2 * n) /
            ((2 * n).factorial : ℝ)
        else 0)
      ((Real.arsinh x) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
  let G (r : ℕ) (y : ℝ) : ℝ := ∑' n : ℕ, arsinhCoeff r n * y ^ (2 * n)
  have hG_eq : ∀ r : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) 1,
      G r y = (Real.arsinh y) ^ (2 * r) / ((2 * r).factorial : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro y hy
      have hy1 : |y| < 1 := by simpa [Real.dist_eq] using hy
      have h0 := (summable_arsinhCoeff 0 hy1).hasSum.unique (by
        refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
        cases n with
        | zero => simp [arsinhCoeff]
        | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, arsinhCoeff, Nat.zero_le, Nat.sub_zero]
          rw [stirlingFirstLevel_succ_zero, Nat.cast_zero, mul_zero, zero_div, zero_mul])
      simpa using h0
    | succ r ih =>
      let f (y : ℝ) : ℝ := (Real.arsinh y) ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ)
      let f' (y : ℝ) : ℝ :=
        (Real.arsinh y) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) * (√(1 + y ^ 2))⁻¹
      let D (y : ℝ) : ℝ := G (r + 1) y - f y
      let D' (y : ℝ) : ℝ :=
        (∑' n : ℕ, (2 * (n : ℝ)) * arsinhCoeff (r + 1) n * y ^ (2 * n - 1)) - f' y
      have hsqrt_deriv : ∀ y : ℝ,
          HasDerivAt (fun t ↦ √(1 + t ^ 2)) (y / √(1 + y ^ 2)) y := fun y ↦ by
        have hpos : 1 + y ^ 2 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
          convert (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y) using 1
          ring
        convert h1.sqrt hpos using 1
        ring
      have hinv_sqrt_deriv : ∀ y : ℝ,
          HasDerivAt (fun t ↦ (√(1 + t ^ 2))⁻¹) (-y / ((1 + y ^ 2) * √(1 + y ^ 2))) y :=
        fun y ↦ by
          have hpos : 0 < 1 + y ^ 2 := by positivity
          have hsq : √(1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          convert (hsqrt_deriv y).inv hsq using 1
          field_simp [hpos.ne', hsq]
          rw [Real.sq_sqrt hpos.le]
      have hf_deriv : ∀ y : ℝ, HasDerivAt f (f' y) y := fun y ↦ by
        dsimp only [f, f']
        have hp : HasDerivAt (fun t ↦ (Real.arsinh t) ^ (2 * (r + 1)))
            ((2 * (r + 1) : ℕ) * (Real.arsinh y) ^ (2 * r + 1) * (√(1 + y ^ 2))⁻¹) y := by
          simpa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] using
            (Real.hasDerivAt_arsinh y).fun_pow (2 * (r + 1))
        convert hp.div_const ((2 * (r + 1)).factorial : ℝ) using 1
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ (2 * r + 1)]
        have hfac : ((2 * r + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2r : ((2 * r + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hfac, h2r]
      have hf'_deriv : ∀ y ∈ Metric.ball (0 : ℝ) 1,
          HasDerivAt f' ((G r y - y * f' y) / (1 + y ^ 2)) y := fun y hy ↦ by
        dsimp only [f']
        have hp1 : HasDerivAt (fun t ↦ (Real.arsinh t) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ))
            ((Real.arsinh y) ^ (2 * r) / ((2 * r).factorial : ℝ) * (√(1 + y ^ 2))⁻¹) y := by
          have hp := (Real.hasDerivAt_arsinh y).fun_pow (2 * r + 1)
          convert hp.div_const ((2 * r + 1).factorial : ℝ) using 1
          rw [Nat.factorial_succ (2 * r)]
          have hfac : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2r : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hfac, h2r]
        have hmul := hp1.mul (hinv_sqrt_deriv y)
        convert hmul using 1
        have hpos : 0 < 1 + y ^ 2 := by positivity
        rw [ih y hy]
        field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
        rw [show √(1 + y ^ 2) *
              (Real.arsinh y ^ (2 * r) * ((2 * r + 1).factorial : ℝ) * √(1 + y ^ 2) -
                ((2 * r).factorial : ℝ) * y * Real.arsinh y ^ (2 * r + 1)) =
            Real.arsinh y ^ (2 * r) * ((2 * r + 1).factorial : ℝ) *
              (√(1 + y ^ 2) * √(1 + y ^ 2)) -
              ((2 * r).factorial : ℝ) * y * Real.arsinh y ^ (2 * r + 1) * √(1 + y ^ 2) by ring,
          Real.mul_self_sqrt hpos.le]
        ring
      have hD_deriv : ∀ y ∈ Metric.ball (0 : ℝ) 1, HasDerivAt D (D' y) y := fun y hy ↦ by
        have hy1 : |y| < 1 := by simpa [Real.dist_eq] using hy
        exact (hasDerivAt_arsinhSeries_tsum (r + 1) hy1).1.sub (hf_deriv y)
      have hD'_deriv : ∀ y ∈ Metric.ball (0 : ℝ) 1,
          HasDerivAt (fun t ↦ √(1 + t ^ 2) * D' t) 0 y := fun y hy ↦ by
        have hy1 : |y| < 1 := by simpa [Real.dist_eq] using hy
        have hG2 := (hasDerivAt_arsinhSeries_tsum (r + 1) hy1).2
        have hD2 := hG2.sub (hf'_deriv y hy)
        have hprod := (hsqrt_deriv y).mul hD2
        convert hprod using 1
        have hpos : 0 < 1 + y ^ 2 := by positivity
        have hsq_pos : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr hpos
        have hode_y := arsinhSeries_tsum_ode r hy1
        field_simp [hpos.ne', hsq_pos.ne']
        rw [Real.sq_sqrt hpos.le]
        simp only [Pi.sub_apply]
        dsimp only [G, D', f'] at hode_y ⊢
        linear_combination -(1 + y ^ 2) * hode_y
      have hD'_zero : ∀ y ∈ Metric.ball (0 : ℝ) 1, D' y = 0 := fun y hy ↦ by
        have hconst : √(1 + y ^ 2) * D' y = √(1 + (0 : ℝ) ^ 2) * D' 0 :=
          IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
            (convex_ball (0 : ℝ) 1).isPreconnected
            (fun z hz ↦ (hD'_deriv z hz).differentiableAt.differentiableWithinAt)
            (fun z hz ↦ (hD'_deriv z hz).deriv) hy (Metric.mem_ball_self zero_lt_one)
        have hD'0 : D' 0 = 0 := by
          have hz : ∀ n : ℕ, (2 * (n : ℝ)) * arsinhCoeff (r + 1) n * (0 : ℝ) ^ (2 * n - 1) = 0 := by
            intro n
            cases n with
            | zero => simp
            | succ n =>
              rw [show 2 * (n + 1) - 1 = (2 * n) + 1 by omega, zero_pow (by omega), mul_zero]
          simp [D', f', hz]
        rw [hD'0, mul_zero] at hconst
        exact (mul_eq_zero.mp hconst).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
      intro y hy
      have hconst : D y = D 0 :=
        IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
          (convex_ball (0 : ℝ) 1).isPreconnected
          (fun z hz ↦ (hD_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ (hD_deriv z hz).deriv.trans (hD'_zero z hz))
          hy (Metric.mem_ball_self zero_lt_one)
      have hD0 : D 0 = 0 := by
        have hsum0 : G (r + 1) 0 = 0 := by
          dsimp only [G]
          have hz : ∀ n : ℕ, arsinhCoeff (r + 1) n * (0 : ℝ) ^ (2 * n) = 0 := by
            intro n
            cases n with
            | zero => simp [arsinhCoeff]
            | succ n => rw [zero_pow (by omega), mul_zero]
          simp [hz]
        simp [D, f, hsum0]
      rw [hD0] at hconst
      exact sub_eq_zero.mp hconst
  have hx_mem : x ∈ Metric.ball (0 : ℝ) 1 := by simpa [Real.dist_eq] using hx
  rw [← hG_eq m x hx_mem]
  refine (summable_arsinhCoeff m hx).hasSum.congr_fun fun n ↦ ?_
  dsimp only [arsinhCoeff]
  split_ifs <;> simp [div_mul_eq_mul_div]

/-- Analytic generating series for poly-Cauchy numbers with level $2$ (Section 3, line 299):
for every $k \in \mathbb{Z}$ and $|x| < 1$,
$\sum_{n=0}^{\infty} \mathfrak{C}_n^{(k)} \frac{x^n}{n!} =
\mathrm{Lif}_{2, k}(\mathrm{arcsinh}\, x)$. -/
theorem hasSum_polyCauchyLevel2_div_factorial (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (polyCauchyLevel2 k n : ℝ) * x ^ n / (n.factorial : ℝ))
      (lif2 k (Real.arsinh x)) := by
  let g (n m : ℕ) : ℝ :=
    if m ≤ n then
      (-4 : ℝ) ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * x ^ (2 * n) /
        (((2 * n).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k))
    else 0
  have hsum_prod : Summable (Function.uncurry g) := by
    have hnorm_row : ∀ n : ℕ,
        (∑ m ∈ Finset.range (n + 1), ‖g n m‖) ≤
          ((2 * n + 1 : ℝ) ^ k.natAbs) * |x| ^ (2 * n) := by
      intro n
      have h1 : ∀ m ∈ Finset.range (n + 1),
          ‖g n m‖ ≤
            (2 * n + 1 : ℝ) ^ k.natAbs *
              (4 ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * |x| ^ (2 * n) /
                ((2 * n).factorial : ℝ)) := by
        intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hpos_m : 0 < (2 * (m : ℝ) + 1) ^ k := zpow_pos (by positivity) k
        have hfac_abs : |((2 * n).factorial : ℝ)| = ((2 * n).factorial : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        dsimp only [g]
        rw [ite_eq_left hmn, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (Nat.cast_nonneg (stirlingFirstLevel 2 n m)), abs_pow,
          abs_mul, hfac_abs, abs_of_pos hpos_m]
        have hk_le : ((2 * m + 1 : ℝ) ^ k)⁻¹ ≤ (2 * n + 1 : ℝ) ^ k.natAbs := by
          rw [← zpow_neg]
          have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          by_cases hk0 : 0 ≤ -k
          · have hk_eq : -k = (k.natAbs : ℤ) := by omega
            rw [hk_eq, zpow_natCast]
            exact pow_le_pow_left₀ (by positivity) (by linarith) _
          · exact (zpow_le_one_of_nonpos₀ (by linarith) (by omega)).trans
              (one_le_pow₀ (by linarith))
        have hrew :
            4 ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * |x| ^ (2 * n) /
                (((2 * n).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k)) =
              ((2 * m + 1 : ℝ) ^ k)⁻¹ *
                (4 ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * |x| ^ (2 * n) /
                  ((2 * n).factorial : ℝ)) := by
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hk_le (by positivity)
      calc ∑ m ∈ Finset.range (n + 1), ‖g n m‖
          ≤ ∑ m ∈ Finset.range (n + 1),
              (2 * n + 1 : ℝ) ^ k.natAbs *
                (4 ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ) * |x| ^ (2 * n) /
                  ((2 * n).factorial : ℝ)) := Finset.sum_le_sum h1
        _ = (2 * n + 1 : ℝ) ^ k.natAbs * (|x| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              (∑ m ∈ Finset.range (n + 1), 4 ^ (n - m) * (stirlingFirstLevel 2 n m : ℝ)) := by
            rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
        _ ≤ (2 * n + 1 : ℝ) ^ k.natAbs * (|x| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              ((2 * n).factorial : ℝ) := by
            gcongr
            exact_mod_cast sum_stirlingFirstLevel_two_mul_four_pow_le n
        _ = (2 * n + 1 : ℝ) ^ k.natAbs * |x| ^ (2 * n) := by
            have hfac : ((2 * n).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hfac]
    have houter : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ k.natAbs * |x| ^ (2 * n)) := by
      have hpow : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k.natAbs * (|x| ^ 2) ^ n) := by
        by_cases hx0 : x = 0
        · subst hx0
          refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
          have hn0 : n ≠ 0 := by simpa using hn
          simp [hn0]
        · have hr : ‖|x| ^ 2‖ < 1 := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |x|)] using
              pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
          have hs := ((summable_pow_mul_geometric_of_norm_lt_one k.natAbs hr).comp_injective
            Nat.succ_injective).div_const (|x| ^ 2)
          refine hs.congr fun n ↦ ?_
          dsimp only [Function.comp_def]
          rw [pow_succ]
          field_simp [hx0]
      refine (hpow.mul_left ((2 : ℝ) ^ k.natAbs)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hle : 2 * (n : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hp : (2 * (n : ℝ) + 1) ^ k.natAbs ≤
          (2 : ℝ) ^ k.natAbs * ((n + 1 : ℕ) : ℝ) ^ k.natAbs := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle k.natAbs
      calc (2 * (n : ℝ) + 1) ^ k.natAbs * |x| ^ (2 * n)
          ≤ ((2 : ℝ) ^ k.natAbs * ((n + 1 : ℕ) : ℝ) ^ k.natAbs) * (|x| ^ 2) ^ n := by
            rw [← pow_mul, mul_comm 2 n]
            exact mul_le_mul_of_nonneg_right hp (pow_nonneg (abs_nonneg x) (n * 2))
        _ = (2 : ℝ) ^ k.natAbs * (((n + 1 : ℕ) : ℝ) ^ k.natAbs * (|x| ^ 2) ^ n) := by ring
    have hrow_summ : ∀ n : ℕ, Summable (fun m : ℕ ↦ ‖g n m‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m hm ↦ by
        have hnm : ¬ m ≤ n := by rw [Finset.mem_range] at hm; omega
        simp [g, hnm]
    have htsum_row_le : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖g n m‖) := by
      refine houter.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
        have hnm : ¬ m ≤ n := by rw [Finset.mem_range] at hm; omega
        simp [g, hnm]]
      exact hnorm_row n
    exact (summable_prod_of_nonneg (f := fun p ↦ ‖Function.uncurry g p‖)
      (fun _ ↦ norm_nonneg _) |>.mpr ⟨hrow_summ, htsum_row_le⟩).of_norm
  have hcol : ∀ m : ℕ,
      HasSum (fun n : ℕ ↦ g n m)
        ((Real.arsinh x) ^ (2 * m) / (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k))) := by
    intro m
    have h := (hasSum_arsinh_pow_two_mul hx m).div_const ((2 * (m : ℝ) + 1) ^ k)
    rw [div_div] at h
    refine h.congr_fun fun n ↦ ?_
    dsimp only [g]
    split_ifs <;> simp [div_div]
  have hrow : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ g n m)
        ((polyCauchyLevel2 k (2 * n) : ℝ) * x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    intro n
    have hfin : ∑ m ∈ Finset.range (n + 1), g n m =
        (polyCauchyLevel2 k (2 * n) : ℝ) * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      rw [polyCauchyLevel2_two_mul, Rat.cast_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [g]
      rw [ite_eq_left hmn]
      push_cast
      ring
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      have hnm : ¬ m ≤ n := by rw [Finset.mem_range] at hm; omega
      simp [g, hnm]
  have htsum_eq :
      ∑' n : ℕ, (polyCauchyLevel2 k (2 * n) : ℝ) * x ^ (2 * n) / ((2 * n).factorial : ℝ) =
        lif2 k (Real.arsinh x) := by
    calc ∑' n : ℕ, (polyCauchyLevel2 k (2 * n) : ℝ) * x ^ (2 * n) / ((2 * n).factorial : ℝ)
        = ∑' n : ℕ, ∑' m : ℕ, g n m := tsum_congr fun n ↦ (hrow n).tsum_eq.symm
      _ = ∑' m : ℕ, ∑' n : ℕ, g n m := hsum_prod.tsum_comm.symm
      _ = ∑' m : ℕ, (Real.arsinh x) ^ (2 * m) /
            (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℝ) ^ k)) :=
          tsum_congr fun m ↦ (hcol m).tsum_eq
      _ = lif2 k (Real.arsinh x) := (hasSum_lif2 k (Real.arsinh x)).tsum_eq
  have hsum_even :
      HasSum (fun n : ℕ ↦ (polyCauchyLevel2 k (2 * n) : ℝ) * x ^ (2 * n) / ((2 * n).factorial : ℝ))
        (lif2 k (Real.arsinh x)) := by
    rw [← htsum_eq]
    exact (hsum_prod.prod.congr fun n ↦ (hrow n).tsum_eq).hasSum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp only at hab; omega
  rw [← hinj.hasSum_iff fun r hr ↦ ?_]
  · exact hsum_even
  · rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hr; refine ⟨m, ?_⟩; dsimp only; omega
    · rw [polyCauchyLevel2_two_mul_add_one, Rat.cast_zero, zero_mul, zero_div]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for poly-Cauchy numbers with level $2$ and their explicit Stirling
formula. -/
theorem exists_polyCauchyLevel2_witness :
    Nontrivial ℚ ∧
      polyCauchyLevel2 1 0 = 1 ∧
      polyCauchyLevel2 1 1 = 0 ∧
      polyCauchyLevel2 1 2 = (1 : ℚ) / 3 := by
  refine ⟨inferInstance, polyCauchyLevel2_zero_right 1, polyCauchyLevel2_two_mul_add_one 1 0, ?_⟩
  rw [show (2 : ℕ) = 2 * 1 by rfl, polyCauchyLevel2_two_mul, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [stirlingFirstLevel_succ_zero, stirlingFirstLevel_self]
  norm_num

end Papers.arxiv_2104_09726
