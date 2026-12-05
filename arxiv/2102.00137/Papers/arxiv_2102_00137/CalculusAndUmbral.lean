module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, "Unified Bernoulli-Euler polynomials of
Apostol type", arXiv:2102.00137 (v1), https://arxiv.org/abs/2102.00137. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_00137.BasicAndGenerating

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Calculus Representations and Umbral Identities (Sections 6 and 7)

This module formalizes Sections 6 and 7 of Belbachir, Djemmada, and Hadj-Brahim,
*Unified Bernoulli-Euler polynomials of Apostol type* (`arXiv:2102.00137v1`), inside
`namespace Papers.arxiv_2102_00137`, using standard Lean axioms:

* formal and real-analytic derivative, iterated-derivative (`\eqref{EGP7}`), and interval-integral
  (`\eqref{EGP8}`) formulas for `unifiedApostol` and `unifiedApostolFun`, together with classical
  Bernoulli specializations at $\lambda = 1, \mu = 2$ and the repaired shifted interval-integral
  corollary (`\eqref{Int1}`);
* the differential-generating recurrence (`\eqref{EGP11}`) for
  $\mathfrak{V}_{n+1}(x; \lambda; \mu) - x \mathfrak{V}_n(x; \lambda; \mu)$;
* Section 7 umbral evaluation representations via `Polynomial.umbralEval`, the unit-shift
  identity (`\eqref{EGP2}`), and the symmetric two-variable umbral identity.

## Main declarations

- `Papers.arxiv_2102_00137.derivative_unifiedApostol_zero`,
  `Papers.arxiv_2102_00137.derivative_unifiedApostol_add_one`,
  `Papers.arxiv_2102_00137.iterate_derivative_unifiedApostol`,
  `Papers.arxiv_2102_00137.iteratedDeriv_unifiedApostolFun`,
  `Papers.arxiv_2102_00137.integral_unifiedApostolFun`:
  formal and real-analytic derivatives and interval integrals (``, `\eqref{EGP7}`,
  `\eqref{EGP8}`)
- `Papers.arxiv_2102_00137.iteratedDeriv_bernoulliFun`,
  `Papers.arxiv_2102_00137.integral_bernoulliFun`:
  classical Bernoulli specializations at $\lambda = 1, \mu = 2$
- `Papers.arxiv_2102_00137.integral_unifiedApostolFun_add`:
  repaired Section 6 shifted interval-integral corollary (``)
- `Papers.arxiv_2102_00137.unifiedApostol_succ_sub_mul_eq`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_succ_sub_mul_eq`:
  differential-generating recurrence (``, `\eqref{EGP11}`)
- `Papers.arxiv_2102_00137.umbralEval_unifiedApostol`,
  `Papers.arxiv_2102_00137.unifiedApostol_add_one`,
  `Papers.arxiv_2102_00137.sum_choose_pow_mul_unifiedApostol_eq`,
  `Papers.arxiv_2102_00137.umbralEval_unifiedApostolFun`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_add_one`,
  `Papers.arxiv_2102_00137.sum_choose_pow_mul_unifiedApostolFun_eq`:
  Section 7 umbral representations, unit-shift identities (`\eqref{EGP2}`), and symmetric identities

## Source correspondence

All references are to `ijpa_12_Sep_2020.tex`:
- Section 6 (``, ``, ``, lines 306–319):
  `derivative_unifiedApostol_zero`, `derivative_unifiedApostol_add_one`,
  `iterate_derivative_unifiedApostol`, `iteratedDeriv_unifiedApostolFun`,
  `integral_unifiedApostolFun`
- Section 6 Remark ($\lambda = 1, \mu = 2$, lines 320–322):
  `iteratedDeriv_bernoulliFun`, `integral_bernoulliFun`
- Section 6 Corollary (``, lines 324–334):
  `integral_unifiedApostolFun_add`
- Section 6 (``, ``, lines 336–353):
  `unifiedApostol_succ_sub_mul_eq`, `unifiedApostolFun_succ_sub_mul_eq`
- Section 7 umbral representation and `` (lines 356–382):
  `umbralEval_unifiedApostol`, `umbralEval_unifiedApostolFun`,
  `unifiedApostol_add_one`, `unifiedApostolFun_add_one`
- Section 7 symmetric umbral identity (lines 385–413):
  `sum_choose_pow_mul_unifiedApostol_eq`, `sum_choose_pow_mul_unifiedApostolFun_eq`

## Formalization Notes

In the Section 6 Corollary (``, line 328), $\binom{n}{k}$ and $y^{n - (k - 1)}$
appear in place of $\binom{n + 1}{k}$ and $y^{n + 1 - k}$ from expanding
$\mathfrak{V}_{n+1}(x + y; \lambda; \mu) - \mathfrak{V}_{n+1}(x; \lambda; \mu)$;
`integral_unifiedApostolFun_add` states the repaired sum. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma choose_eq_fac_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) = (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

end Helpers

/-! ### Section 6: Derivative and Integral Representations (``, ``) -/

section DerivativeAndIntegral

section PolyDerivative

variable {K : Type*} [Field K] [CharZero K]

/-- Formal derivative of `unifiedApostol lam mu 0` is zero. -/
@[simp, grind =]
theorem derivative_unifiedApostol_zero (lam mu : K) :
    Polynomial.derivative (unifiedApostol lam mu 0) = 0 := by
  rw [unifiedApostol_def, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    Polynomial.derivative_monomial, Nat.cast_zero, mul_zero, map_zero]

/-- Formal derivative identity for `unifiedApostol`:
$\frac{\mathrm{d}}{\mathrm{d}X} \mathfrak{V}_{n+1}(X; \lambda; \mu) =
(n + 1) \mathfrak{V}_n(X; \lambda; \mu)$. -/
theorem derivative_unifiedApostol_add_one (lam mu : K) (n : ℕ) :
    Polynomial.derivative (unifiedApostol lam mu (n + 1)) =
      ((n + 1 : ℕ) : K[X]) * unifiedApostol lam mu n := by
  rw [unifiedApostol_def, derivative_sum, range_add_one, sum_insert notMem_range_self,
    tsub_self, derivative_monomial, Nat.cast_zero, mul_zero, map_zero, zero_add,
    unifiedApostol_def, mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [derivative_monomial, hsub, ← C_eq_natCast, C_mul_monomial]
  congr 1
  have hch_nat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
    rw [← Nat.choose_mul_succ_eq n k, mul_comm]
  have hch : ((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose k : K) := by
    exact_mod_cast hch_nat
  calc
    ((n + 1).choose k : K) * unifiedApostolNumber lam mu k * ((n + 1 - k : ℕ) : K)
        = (((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K)) * unifiedApostolNumber lam mu k := by
          ring
    _ = ((n + 1 : ℕ) : K) * ((n.choose k : K) * unifiedApostolNumber lam mu k) := by
          rw [hch]; ring

/-- Iterated formal derivative identity (`` at polynomial level) for
`unifiedApostol`:
$\frac{\mathrm{d}^l}{\mathrm{d}X^l} \mathfrak{V}_n(X; \lambda; \mu) =
(n)_l \mathfrak{V}_{n-l}(X; \lambda; \mu)$, where $(n)_l = \mathrm{descFactorial}\,n\,l$. -/
theorem iterate_derivative_unifiedApostol (lam mu : K) (l n : ℕ) :
    Polynomial.derivative^[l] (unifiedApostol lam mu n) =
      (n.descFactorial l : K[X]) * unifiedApostol lam mu (n - l) := by
  induction l with
  | zero =>
    simp [Nat.descFactorial_zero]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hln : n ≤ l
    · have hsub0 : n - l = 0 := Nat.sub_eq_zero_of_le hln
      have hdesc0 : n.descFactorial (l + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hsub0, ← C_eq_natCast, derivative_C_mul, derivative_unifiedApostol_zero,
        mul_zero, hdesc0, Nat.cast_zero, zero_mul]
    · have hsucc_sub : n - l = (n - (l + 1)) + 1 := by omega
      rw [hsucc_sub, ← C_eq_natCast, derivative_C_mul,
        derivative_unifiedApostol_add_one, C_eq_natCast, ← mul_assoc,
        ← Nat.cast_mul, ← hsucc_sub, mul_comm (n.descFactorial l), ← Nat.descFactorial_succ]

end PolyDerivative

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) (l : ℕ) :
    iteratedDeriv l (fun z : ℝ ↦ P.eval z) = fun z : ℝ ↦ (Polynomial.derivative^[l] P).eval z := by
  induction l with
  | zero =>
    ext z; simp
  | succ l ih =>
    ext z
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact ((Polynomial.derivative^[l] P).hasDerivAt z).deriv

/-- Real analytic iterated-derivative representation (``, ``) for
`unifiedApostolFun`:
$\frac{\mathrm{d}^l}{\mathrm{d}x^l} \mathfrak{V}_n(x; \lambda; \mu) =
(n)_l \mathfrak{V}_{n-l}(x; \lambda; \mu)$. -/
theorem iteratedDeriv_unifiedApostolFun (l n : ℕ) (x lam mu : ℝ) :
    iteratedDeriv l (fun z : ℝ ↦ unifiedApostolFun n z lam mu) x =
      (n.descFactorial l : ℝ) * unifiedApostolFun (n - l) x lam mu := by
  have hfun : (fun z : ℝ ↦ unifiedApostolFun n z lam mu) =
      fun z : ℝ ↦ (unifiedApostol lam mu n).eval z := by
    funext z; exact unifiedApostolFun_def n z lam mu
  rw [hfun, congr_fun (iteratedDeriv_eval_poly (unifiedApostol lam mu n) l) x,
    iterate_derivative_unifiedApostol, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← unifiedApostolFun_def]

/-- Definite interval-integral representation (``, ``) for
`unifiedApostolFun`:
$\int_x^y \mathfrak{V}_n(z; \lambda; \mu)\,\mathrm{d}z =
\frac{1}{n + 1}\bigl(\mathfrak{V}_{n+1}(y; \lambda; \mu) -
\mathfrak{V}_{n+1}(x; \lambda; \mu)\bigr)$. -/
theorem integral_unifiedApostolFun (n : ℕ) (x y lam mu : ℝ) :
    ∫ z in x..y, unifiedApostolFun n z lam mu =
      (1 / ((n : ℝ) + 1)) *
        (unifiedApostolFun (n + 1) y lam mu - unifiedApostolFun (n + 1) x lam mu) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ z ∈ Set.uIcc x y,
      HasDerivAt
        (fun w : ℝ ↦ (1 / ((n : ℝ) + 1)) * unifiedApostolFun (n + 1) w lam mu)
        (unifiedApostolFun n z lam mu) z := fun z _ ↦ by
    have hp := ((unifiedApostol lam mu (n + 1)).hasDerivAt z).const_mul (1 / ((n : ℝ) + 1))
    rw [derivative_unifiedApostol_add_one, Polynomial.eval_mul, Polynomial.eval_natCast,
      Nat.cast_add, Nat.cast_one, ← unifiedApostolFun_def] at hp
    exact (hp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by rw [unifiedApostolFun_def])).congr_deriv
      (by field_simp [hn1])
  have hfn : (fun z : ℝ ↦ unifiedApostolFun n z lam mu) =
      fun z : ℝ ↦ (unifiedApostol lam mu n).eval z := by
    funext z; exact unifiedApostolFun_def n z lam mu
  have hint : IntervalIntegrable (fun z : ℝ ↦ unifiedApostolFun n z lam mu)
      MeasureTheory.volume x y := by
    rw [hfn]
    exact (unifiedApostol lam mu n).continuous.intervalIntegrable x y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub]

/-- Classical Bernoulli specialization of `\eqref{EGP7}` (Section 6 Remark, $\lambda = 1, \mu = 2$):
$\frac{\mathrm{d}^l}{\mathrm{d}x^l} B_n(x) = (n)_l B_{n-l}(x)$. -/
theorem iteratedDeriv_bernoulliFun (l n : ℕ) (x : ℝ) :
    iteratedDeriv l (bernoulliFun n) x =
      (n.descFactorial l : ℝ) * bernoulliFun (n - l) x := by
  have hfun : bernoulliFun n = fun z : ℝ ↦ unifiedApostolFun n z 1 2 := by
    ext z; exact (unifiedApostolFun_one_two n z).symm
  rw [hfun, iteratedDeriv_unifiedApostolFun, unifiedApostolFun_one_two]

/-- Classical Bernoulli specialization of `\eqref{EGP8}` (Section 6 Remark, $\lambda = 1, \mu = 2$):
$\int_x^y B_n(z)\,\mathrm{d}z = \frac{1}{n + 1}\bigl(B_{n+1}(y) - B_{n+1}(x)\bigr)$. -/
theorem integral_bernoulliFun (n : ℕ) (x y : ℝ) :
    ∫ z in x..y, bernoulliFun n z =
      (1 / ((n : ℝ) + 1)) * (bernoulliFun (n + 1) y - bernoulliFun (n + 1) x) := by
  have hcongr : (∫ z in x..y, bernoulliFun n z) =
      ∫ z in x..y, unifiedApostolFun n z 1 2 :=
    intervalIntegral.integral_congr fun z _ ↦ (unifiedApostolFun_one_two n z).symm
  rw [hcongr, integral_unifiedApostolFun, unifiedApostolFun_one_two, unifiedApostolFun_one_two]

/-- Repaired Section 6 shifted interval-integral corollary (``):
$\int_x^{x + y} \mathfrak{V}_n(z; \lambda; \mu)\,\mathrm{d}z =
\frac{1}{n + 1} \sum_{k=0}^n \binom{n + 1}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n + 1 - k}$. -/
theorem integral_unifiedApostolFun_add (n : ℕ) (x y lam mu : ℝ) :
    ∫ z in x..(x + y), unifiedApostolFun n z lam mu =
      (1 / ((n : ℝ) + 1)) *
        ∑ k ∈ range (n + 1),
          ((n + 1).choose k : ℝ) * unifiedApostolFun k x lam mu * y ^ (n + 1 - k) := by
  rw [integral_unifiedApostolFun, unifiedApostolFun_add (n + 1) x y lam mu, Finset.sum_range_succ,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]

end DerivativeAndIntegral

/-! ### Section 6: Differential-Generating Recurrence (``, ``) -/

section DifferentialRecurrence

private lemma one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (r : R) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun j ↦ r ^ j) = 1 := by
  ext m
  cases m with
  | zero =>
    simp
  | succ d =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero d)),
      pow_succ' r d, sub_self]

section FieldRecurrence

variable {K : Type*} [Field K] [CharZero K]

private lemma derivative_rescale_exp (x : K) :
    PowerSeries.derivative (PowerSeries.rescale x (PowerSeries.exp K)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp K) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp_rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, one_div]
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsucc : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    push_cast [Nat.factorial_succ]
    ring
  rw [hsucc, pow_succ' x n]
  field_simp [hn1, hfac]

private lemma mul_derivative_unifiedApostolPoly_sub {lam mu : K} (hlam : lam ≠ mu - 1) (x : K) :
    (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
        (PowerSeries.derivative (unifiedApostolPoly lam mu x) -
          PowerSeries.C x * unifiedApostolPoly lam mu x) =
      PowerSeries.C (mu / 2) * unifiedApostolPoly lam mu x -
        PowerSeries.C lam * unifiedApostolNumberSeries lam mu *
          unifiedApostolPoly lam mu (x + 1) := by
  set D : PowerSeries K := PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)
  set A : PowerSeries K := PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X
  set E : PowerSeries K := PowerSeries.rescale x (PowerSeries.exp K)
  set V : PowerSeries K := unifiedApostolPoly lam mu x
  set V0 : PowerSeries K := unifiedApostolNumberSeries lam mu
  have hD_ne : D ≠ 0 := by
    intro hz
    have h0 := congr_arg PowerSeries.constantCoeff hz
    simp only [D, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_zero] at h0
    exact hlam (by linear_combination h0)
  have hDV : D * V = A * E := mul_unifiedApostolPoly (Or.inl hlam) x
  have hDV0 : D * V0 = A := mul_unifiedApostolNumberSeries (Or.inl hlam)
  have hV1 : PowerSeries.exp K * V = unifiedApostolPoly lam mu (x + 1) := by
    rw [unifiedApostolPoly_eq_numberSeries_mul_rescale_exp lam mu (x + 1),
      ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
    dsimp [V]
    rw [unifiedApostolPoly_eq_numberSeries_mul_rescale_exp]
    ring
  have hdD : PowerSeries.derivative D = PowerSeries.C lam * PowerSeries.exp K := by
    dsimp [D]
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_exp,
      PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_C, add_zero]
  have hdA : PowerSeries.derivative A = PowerSeries.C (mu / 2) := by
    dsimp [A]
    rw [map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_X, mul_one, PowerSeries.derivative_C, mul_zero, add_zero]
  have hd_eq := congr_arg PowerSeries.derivative hDV
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hdD, hdA, derivative_rescale_exp] at hd_eq
  have hstep : D * PowerSeries.derivative V - D * (PowerSeries.C x * V) =
      PowerSeries.C (mu / 2) * E - PowerSeries.C lam * PowerSeries.exp K * V := by
    calc
      D * PowerSeries.derivative V - D * (PowerSeries.C x * V)
          = (D * PowerSeries.derivative V + V * (PowerSeries.C lam * PowerSeries.exp K)) -
              PowerSeries.C x * (D * V) - PowerSeries.C lam * PowerSeries.exp K * V := by
            ring
      _ = (A * (PowerSeries.C x * E) + E * PowerSeries.C (mu / 2)) -
            PowerSeries.C x * (A * E) - PowerSeries.C lam * PowerSeries.exp K * V := by
            rw [hd_eq, hDV]
      _ = PowerSeries.C (mu / 2) * E - PowerSeries.C lam * PowerSeries.exp K * V := by ring
  apply mul_left_cancel₀ hD_ne
  calc
    D * (A * (PowerSeries.derivative V - PowerSeries.C x * V))
        = A * (D * PowerSeries.derivative V - D * (PowerSeries.C x * V)) := by ring
    _ = A * (PowerSeries.C (mu / 2) * E - PowerSeries.C lam * PowerSeries.exp K * V) := by
          rw [hstep]
    _ = PowerSeries.C (mu / 2) * (A * E) - PowerSeries.C lam * A * (PowerSeries.exp K * V) := by
          ring
    _ = PowerSeries.C (mu / 2) * (D * V) -
          PowerSeries.C lam * (D * V0) * unifiedApostolPoly lam mu (x + 1) := by
          rw [← hDV, ← hDV0, hV1]
    _ = D * (PowerSeries.C (mu / 2) * V -
          PowerSeries.C lam * V0 * unifiedApostolPoly lam mu (x + 1)) := by
          ring

private lemma coeff_numberSeries_mul_poly (lam mu z : K) (i : ℕ) :
    PowerSeries.coeff i
        (unifiedApostolNumberSeries lam mu * unifiedApostolPoly lam mu z) =
      (i.factorial : K)⁻¹ *
        ∑ k ∈ range (i + 1),
          (i.choose k : K) * unifiedApostolNumber lam mu k *
            (unifiedApostol lam mu (i - k)).eval z := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hik_ne : ((i - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - k))
  have hi_ne : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hc0 : PowerSeries.coeff k (unifiedApostolNumberSeries lam mu) =
      (k.factorial : K)⁻¹ * unifiedApostolNumber lam mu k := by
    rw [unifiedApostolNumber_def, inv_mul_cancel_left₀ hk_ne]
  rw [hc0, coeff_unifiedApostolPoly, choose_eq_fac_div (K := K) hk]
  field_simp [hi_ne, hk_ne, hik_ne]

/-- Differential-generating recurrence (``, ``) over any characteristic-zero
field $K$ for $\mu \ne 2$ and $\lambda \ne \mu - 1$:
$\mathfrak{V}_{n+1}(x; \lambda; \mu) - x \mathfrak{V}_n(x; \lambda; \mu) =
\frac{1}{2 - \mu} \sum_{i=0}^n \binom{n}{i} (n - i)! (\frac{\mu}{2(\mu - 2)})^{n-i}
\bigl(\frac{\mu}{2} \mathfrak{V}_i(x; \lambda; \mu) -
\lambda \sum_{k=0}^i \binom{i}{k} \mathfrak{V}_k(\lambda; \mu)
\mathfrak{V}_{i-k}(x + 1; \lambda; \mu)\bigr)$. -/
theorem unifiedApostol_succ_sub_mul_eq {lam mu : K} (hmu2 : mu ≠ 2) (hlam : lam ≠ mu - 1)
    (n : ℕ) (x : K) :
    (unifiedApostol lam mu (n + 1)).eval x -
        x * (unifiedApostol lam mu n).eval x =
      (1 / (2 - mu)) *
        ∑ i ∈ range (n + 1),
          (n.choose i : K) * ((n - i).factorial : K) * (mu / (2 * (mu - 2))) ^ (n - i) *
            ((mu / 2) * (unifiedApostol lam mu i).eval x -
              lam * ∑ k ∈ range (i + 1),
                (i.choose k : K) * unifiedApostolNumber lam mu k *
                  (unifiedApostol lam mu (i - k)).eval (x + 1)) := by
  have h2mu : 2 - mu ≠ 0 := sub_ne_zero.mpr hmu2.symm
  have hmu2_sub : mu - 2 ≠ 0 := sub_ne_zero.mpr hmu2
  set r : K := mu / (2 * (mu - 2))
  set G : PowerSeries K := PowerSeries.mk fun j ↦ r ^ j
  set W : PowerSeries K :=
    PowerSeries.C (mu / 2) * unifiedApostolPoly lam mu x -
      PowerSeries.C lam * unifiedApostolNumberSeries lam mu *
        unifiedApostolPoly lam mu (x + 1)
  have hA_fac : PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X =
      PowerSeries.C (2 - mu) * (1 - PowerSeries.C r * PowerSeries.X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
    have hr : (2 - mu) * r = -(mu / 2) := by dsimp [r]; field_simp [hmu2_sub]; ring
    rw [hr, map_neg, neg_mul, sub_neg_eq_add]
  have hinv : (PowerSeries.C (1 / (2 - mu)) * G) *
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) = 1 := by
    rw [hA_fac]
    calc
      _ = (PowerSeries.C (1 / (2 - mu)) * PowerSeries.C (2 - mu)) *
            ((1 - PowerSeries.C r * PowerSeries.X) * G) := by ring
      _ = 1 := by
            rw [← map_mul, one_div_mul_cancel h2mu, map_one, one_mul, one_sub_C_mul_X_mul_geom]
  have hps : PowerSeries.derivative (unifiedApostolPoly lam mu x) -
      PowerSeries.C x * unifiedApostolPoly lam mu x =
      PowerSeries.C (1 / (2 - mu)) * (W * G) := by
    have hmul := congr_arg (fun S : PowerSeries K ↦ (PowerSeries.C (1 / (2 - mu)) * G) * S)
      (mul_derivative_unifiedApostolPoly_sub hlam x)
    rw [← mul_assoc, hinv, one_mul] at hmul
    rw [hmul]; dsimp [W]; ring
  have hc := congr_arg (fun S : PowerSeries K ↦ (n.factorial : K) * PowerSeries.coeff n S) hps
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hsucc_n : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    push_cast [Nat.factorial_succ]; ring
  have hlhs : (n.factorial : K) *
      PowerSeries.coeff n
        (PowerSeries.derivative (unifiedApostolPoly lam mu x) -
          PowerSeries.C x * unifiedApostolPoly lam mu x) =
      (unifiedApostol lam mu (n + 1)).eval x -
        x * (unifiedApostol lam mu n).eval x := by
    rw [map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
      coeff_unifiedApostolPoly, coeff_unifiedApostolPoly, hsucc_n]
    field_simp [hn_ne, hn1_ne]
  rw [hlhs, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc, ← mul_left_comm (1 / (2 - mu)), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range_succ_iff] at hi
  have hi_ne : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hcW : PowerSeries.coeff i W =
      (i.factorial : K)⁻¹ *
        ((mu / 2) * (unifiedApostol lam mu i).eval x -
          lam * ∑ k ∈ range (i + 1),
            (i.choose k : K) * unifiedApostolNumber lam mu k *
              (unifiedApostol lam mu (i - k)).eval (x + 1)) := by
    dsimp [W]
    rw [map_sub, PowerSeries.coeff_C_mul, coeff_unifiedApostolPoly,
      mul_assoc (PowerSeries.C lam), PowerSeries.coeff_C_mul, coeff_numberSeries_mul_poly]
    ring
  have hfac_eq : (n.factorial : K) * (i.factorial : K)⁻¹ =
      (n.choose i : K) * ((n - i).factorial : K) := by
    rw [choose_eq_fac_div (K := K) hi]
    have hni_ne : ((n - i).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hi_ne, hni_ne]
  rw [hcW, PowerSeries.coeff_mk]
  linear_combination
    r ^ (n - i) *
      ((mu / 2) * (unifiedApostol lam mu i).eval x -
        lam * ∑ k ∈ range (i + 1),
          (i.choose k : K) * unifiedApostolNumber lam mu k *
            (unifiedApostol lam mu (i - k)).eval (x + 1)) * hfac_eq

end FieldRecurrence

/-- Real differential-generating recurrence (``, ``) for `unifiedApostolFun`
when $\mu \ne 2$ and $\lambda \ne \mu - 1$. -/
theorem unifiedApostolFun_succ_sub_mul_eq {lam mu : ℝ} (hmu2 : mu ≠ 2) (hlam : lam ≠ mu - 1)
    (n : ℕ) (x : ℝ) :
    unifiedApostolFun (n + 1) x lam mu - x * unifiedApostolFun n x lam mu =
      (1 / (2 - mu)) *
        ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) * ((n - i).factorial : ℝ) * (mu / (2 * (mu - 2))) ^ (n - i) *
            ((mu / 2) * unifiedApostolFun i x lam mu -
              lam * ∑ k ∈ range (i + 1),
                (i.choose k : ℝ) * unifiedApostolNumber lam mu k *
                  unifiedApostolFun (i - k) (x + 1) lam mu) := by
  simp_rw [unifiedApostolFun_def]
  exact unifiedApostol_succ_sub_mul_eq hmu2 hlam n x

end DifferentialRecurrence

/-! ### Section 7: Umbral Calculus Representations and Symmetric Identities -/

section UmbralIdentities

section FieldUmbral

variable {K : Type*} [Field K] [CharZero K]

/-- Section 7 umbral evaluation representation of `unifiedApostol` via
`Polynomial.umbralEval` at `unifiedApostolNumber lam mu`:
$\mathcal{L}_{\mathfrak{V}(\lambda; \mu)}((X + x)^n) = \mathfrak{V}_n(x; \lambda; \mu)$. -/
theorem umbralEval_unifiedApostol (lam mu x : K) (n : ℕ) :
    Polynomial.umbralEval (unifiedApostolNumber lam mu) ((Polynomial.X + Polynomial.C x) ^ n) =
      (unifiedApostol lam mu n).eval x := by
  rw [Polynomial.umbralEval_X_add_C_pow, eval_unifiedApostol]

/-- Section 7 unit-shift identity (``) over any characteristic-zero field $K$, proved
via `Polynomial.umbralEval` on $((X + x) + 1)^n$:
$\mathfrak{V}_n(x + 1; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu)$. -/
theorem unifiedApostol_add_one (lam mu x : K) (n : ℕ) :
    (unifiedApostol lam mu n).eval (x + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (unifiedApostol lam mu k).eval x := by
  rw [← umbralEval_unifiedApostol]
  have hsplit : (Polynomial.X + Polynomial.C (x + 1) : K[X]) =
      (Polynomial.X + Polynomial.C x) + 1 := by
    rw [map_add, map_one, add_assoc]
  rw [hsplit, add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (Polynomial.X + Polynomial.C x : K[X]) ^ k * 1 ^ (n - k) * (n.choose k : K[X]) =
      (n.choose k : K) • (Polynomial.X + Polynomial.C x : K[X]) ^ k := by
    rw [one_pow, mul_one, Algebra.smul_def, Polynomial.algebraMap_eq, C_eq_natCast, mul_comm]
  rw [hterm, LinearMap.map_smul, umbralEval_unifiedApostol, smul_eq_mul]

private lemma umbralEval_add_C_pow_mul_pow (lam mu u v : K) (a b : ℕ) :
    Polynomial.umbralEval (unifiedApostolNumber lam mu)
        (((Polynomial.X + Polynomial.C u) + Polynomial.C v) ^ a *
          (Polynomial.X + Polynomial.C u) ^ b) =
      ∑ k ∈ range (a + 1),
        (a.choose k : K) * v ^ (a - k) *
          (unifiedApostol lam mu (b + k)).eval u := by
  rw [add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (Polynomial.X + Polynomial.C u : K[X]) ^ k *
        Polynomial.C v ^ (a - k) * (a.choose k : K[X]) *
        (Polynomial.X + Polynomial.C u : K[X]) ^ b =
      ((a.choose k : K) * v ^ (a - k)) • (Polynomial.X + Polynomial.C u : K[X]) ^ (b + k) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_natCast, map_pow, pow_add]
    ring
  rw [hterm, LinearMap.map_smul, umbralEval_unifiedApostol, smul_eq_mul]

/-- Section 7 symmetric two-variable umbral identity over any characteristic-zero field $K$:
$\sum_{k=0}^n \binom{n}{k} y^{n-k} \mathfrak{V}_{m+k}(x; \lambda; \mu) =
\sum_{k=0}^m \binom{m}{k} (-y)^{m-k} \mathfrak{V}_{n+k}(x + y; \lambda; \mu)$. -/
theorem sum_choose_pow_mul_unifiedApostol_eq (lam mu : K) (n m : ℕ) (x y : K) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * y ^ (n - k) * (unifiedApostol lam mu (m + k)).eval x =
      ∑ k ∈ range (m + 1),
        (m.choose k : K) * (-y) ^ (m - k) *
          (unifiedApostol lam mu (n + k)).eval (x + y) := by
  rw [← umbralEval_add_C_pow_mul_pow lam mu x y n m,
    ← umbralEval_add_C_pow_mul_pow lam mu (x + y) (-y) m n]
  congr 1
  have hxy : (Polynomial.X + Polynomial.C x) + Polynomial.C y =
      Polynomial.X + Polynomial.C (x + y) := by
    rw [map_add, add_assoc]
  have hx : (Polynomial.X + Polynomial.C (x + y)) + Polynomial.C (-y) =
      Polynomial.X + Polynomial.C x := by
    rw [add_assoc, ← map_add, add_neg_cancel_right]
  rw [hxy, hx, mul_comm]

end FieldUmbral

/-- Real umbral evaluation representation of `unifiedApostolFun` via `Polynomial.umbralEval` at
`unifiedApostolNumber lam mu`. -/
theorem umbralEval_unifiedApostolFun (n : ℕ) (x lam mu : ℝ) :
    Polynomial.umbralEval (unifiedApostolNumber lam mu) ((Polynomial.X + Polynomial.C x) ^ n) =
      unifiedApostolFun n x lam mu := by
  rw [umbralEval_unifiedApostol, unifiedApostolFun_def]

/-- Real Section 7 unit-shift identity (``) for `unifiedApostolFun`:
$\mathfrak{V}_n(x + 1; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu)$. -/
theorem unifiedApostolFun_add_one (n : ℕ) (x lam mu : ℝ) :
    unifiedApostolFun n (x + 1) lam mu =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * unifiedApostolFun k x lam mu := by
  simp_rw [unifiedApostolFun_def]
  exact unifiedApostol_add_one lam mu x n

/-- Real Section 7 symmetric two-variable umbral identity for `unifiedApostolFun`:
$\sum_{k=0}^n \binom{n}{k} y^{n-k} \mathfrak{V}_{m+k}(x; \lambda; \mu) =
\sum_{k=0}^m \binom{m}{k} (-y)^{m-k} \mathfrak{V}_{n+k}(x + y; \lambda; \mu)$. -/
theorem sum_choose_pow_mul_unifiedApostolFun_eq (n m : ℕ) (x y lam mu : ℝ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * y ^ (n - k) * unifiedApostolFun (m + k) x lam mu =
      ∑ k ∈ range (m + 1),
        (m.choose k : ℝ) * (-y) ^ (m - k) * unifiedApostolFun (n + k) (x + y) lam mu := by
  simp_rw [unifiedApostolFun_def]
  exact sum_choose_pow_mul_unifiedApostol_eq lam mu n m x y

end UmbralIdentities

end Papers.arxiv_2102_00137
