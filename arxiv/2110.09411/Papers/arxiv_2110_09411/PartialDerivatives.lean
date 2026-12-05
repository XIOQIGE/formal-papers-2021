module

/- Source paper attribution (adapted work):
   Adapted from: Zeynep Özat, Bayram Çekim, Can Kızılateş, and Feng Qi,
   "Parametric kinds of generalized Apostol--Bernoulli polynomials and their
   properties", arXiv:2110.09411 (2021-10-11), https://arxiv.org/abs/2110.09411.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original authors is implied.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2110_09411.ApostolBernoulli

/-!
# Apostol--Genocchi Polynomials and Partial Derivative Identities

Formalizes Section 4 (equations (4.1)--(4.3) and first-order / Cauchy--Riemann relations) of
Z. Özat, B. Çekim, C. Kızılateş, and F. Qi, *Parametric kinds of generalized Apostol--Bernoulli
polynomials and their properties*, arXiv:2110.09411v2, together with Apostol--Genocchi
convolution extensions.

## Main declarations

* `ApostolBernoulli.apostolGenocchiKernel`, `ApostolBernoulli.apostolGenocchiPoly`,
  `ApostolBernoulli.apostolGenocchi`, `ApostolBernoulli.apostolGenocchi_one_one_one_eq_genocchi`,
  `ApostolBernoulli.egf_apostolGenocchi`, `ApostolBernoulli.egf_apostolGenocchi_mu_one`,
  `ApostolBernoulli.apostolGenocchi_eq_two_pow_mul_apostolBernoulli`: generalized Apostol--Genocchi
  polynomials and classical Genocchi bridge.
* `ApostolBernoulli.paramApostolBernoulliCosZPoly`,
  `ApostolBernoulli.paramApostolBernoulliSinZPoly`,
  `ApostolBernoulli.hasDerivAt_paramApostolBernoulliCos_x`,
  `ApostolBernoulli.hasDerivAt_paramApostolBernoulliSin_x`,
  `ApostolBernoulli.hasDerivAt_paramApostolBernoulliCos_z`,
  `ApostolBernoulli.hasDerivAt_paramApostolBernoulliSin_z`,
  `ApostolBernoulli.cauchyRiemann_paramApostolBernoulli_cos_x`,
  `ApostolBernoulli.cauchyRiemann_paramApostolBernoulli_sin_x`: equations (4.1)--(4.4) and
  Cauchy--Riemann relations.
* `ApostolBernoulli.iterate_derivative_comp_paramApostolBernoulliSinPoly_add`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliSin_add`: equation (4.5).
* `ApostolBernoulli.apostolKernel_eq_neg_inv_smul`,
  `ApostolBernoulli.iterate_derivative_paramApostolBernoulliCosPoly_split`,
  `ApostolBernoulli.iterate_derivative_paramApostolBernoulliSinPoly_split`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliCos_split`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliSin_split`: repaired equations (4.6)--(4.7).
* `ApostolBernoulli.iterate_derivative_comp_paramApostolBernoulliCosPoly_add`,
  `ApostolBernoulli.iterate_derivative_comp_paramApostolBernoulliSinPoly_add_genocchi`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliCos_add_genocchi`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliSin_add_genocchi`: repaired (4.8)--(4.9).
* `ApostolBernoulli.counterexample_eq4_6_missing_factorial` through
  `ApostolBernoulli.counterexample_eq4_9_unbound_u`: counterexamples to literal (4.6)--(4.9).

## Source correspondence

* First-order partial derivatives & Cauchy--Riemann (unnumbered in Section 4):
  `derivative_paramApostolBernoulliCosPoly`,
  `derivative_paramApostolBernoulliSinPoly`, `derivative_paramApostolBernoulliCosZPoly`,
  `derivative_paramApostolBernoulliSinZPoly`, `deriv_paramApostolBernoulliCos_x`,
  `deriv_paramApostolBernoulliSin_x`, `deriv_paramApostolBernoulliCos_z`,
  `deriv_paramApostolBernoulliSin_z`, `cauchyRiemann_paramApostolBernoulli_cos_x`,
  `cauchyRiemann_paramApostolBernoulli_sin_x`.
* Equation (4.1) (Theorem 4.1): `iterate_derivative_comp_paramApostolBernoulliSinPoly_add`,
  `iteratedDeriv_paramApostolBernoulliSin_add`.
* Equations (4.2)--(4.3) (Theorem 4.2): `iterate_derivative_paramApostolBernoulliCosPoly_split`,
  `iterate_derivative_paramApostolBernoulliSinPoly_split`,
  `iteratedDeriv_paramApostolBernoulliCos_split`, `iteratedDeriv_paramApostolBernoulliSin_split`.
* Apostol--Genocchi extensions: `apostolGenocchi`, `egf_apostolGenocchi`,
  `egf_apostolGenocchi_mu_one`, `apostolGenocchi_one_one_one_eq_genocchi`,
  `iterate_derivative_comp_paramApostolBernoulliCosPoly_add`,
  `iterate_derivative_comp_paramApostolBernoulliSinPoly_add_genocchi`,
  `iteratedDeriv_paramApostolBernoulliCos_add_genocchi`,
  `iteratedDeriv_paramApostolBernoulliSin_add_genocchi`.

## Formalization notes

* In (4.2)--(4.3), $\delta$ is unquantified (requiring $\delta \le v$ so that $v - \delta$ does
  not truncate in $\mathbb{N}$; `mu = -1` recovers the paper).
* The Apostol--Genocchi convolution identities (`iteratedDeriv_paramApostolBernoulli*_add_genocchi`)
  are extensions beyond `arXiv:2110.09411v2`.
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace ApostolBernoulli

section ApostolGenocchi

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal Apostol--Genocchi generating kernel `2 * apostolKernel R lam mu` in `R⟦X⟧`. -/
noncomputable def apostolGenocchiKernel (lam mu : R) : R⟦X⟧ :=
  2 * apostolKernel R lam mu

variable {R}

/-- Definitional expansion of `ApostolBernoulli.apostolGenocchiKernel`. -/
theorem apostolGenocchiKernel_def (lam mu : R) :
    apostolGenocchiKernel R lam mu = 2 * apostolKernel R lam mu :=
  rfl

/-- The constant coefficient of `ApostolBernoulli.apostolGenocchiKernel`. -/
@[simp, grind =]
theorem constantCoeff_apostolGenocchiKernel (lam mu : R) :
    PowerSeries.constantCoeff (apostolGenocchiKernel R lam mu) =
      @ite _ (lam + mu = 0) (Classical.propDecidable _) (2 * Ring.inverse lam) 0 := by
  rw [apostolGenocchiKernel_def, map_mul, map_ofNat, constantCoeff_apostolKernel]
  by_cases h : lam + mu = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Ring-homomorphism compatibility for `ApostolBernoulli.apostolGenocchiKernel`. -/
theorem map_apostolGenocchiKernel {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {lam mu : R} (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    PowerSeries.map f (apostolGenocchiKernel R lam mu) =
      apostolGenocchiKernel S (f lam) (f mu) := by
  rw [apostolGenocchiKernel_def, map_mul, map_ofNat, map_apostolKernel f h,
    apostolGenocchiKernel_def]

/-- Denominator cancellation: `apostolGenocchiKernel R lam mu * (C lam * exp R + C mu) = 2 * X`. -/
theorem apostolGenocchiKernel_mul_denom {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    apostolGenocchiKernel R lam mu * (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) =
      2 * PowerSeries.X := by
  rw [apostolGenocchiKernel_def, mul_assoc, apostolKernel_mul_denom h]

/-- At `lam = 1, mu = 1`, `apostolGenocchiKernel R 1 1` equals `PowerSeries.genocchi R`. -/
@[simp, grind =]
theorem apostolGenocchiKernel_one_one :
    apostolGenocchiKernel R 1 1 = PowerSeries.genocchi R := by
  have h2 : IsUnit ((1 : R) + 1) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr two_ne_zero
    simpa [map_ofNat, ← one_add_one_eq_two] using hq.map (algebraMap ℚ R)
  have hD : IsUnit (PowerSeries.C (1 : R) * PowerSeries.exp R + PowerSeries.C 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using h2)
  refine hD.mul_left_cancel ?_
  rw [mul_comm _ (apostolGenocchiKernel R 1 1), apostolGenocchiKernel_mul_denom (Or.inl h2)]
  have hexp : PowerSeries.C (1 : R) * PowerSeries.exp R + PowerSeries.C 1 =
      PowerSeries.exp R + 1 := by simp
  rw [hexp, PowerSeries.exp_add_one_mul_genocchi, two_smul, two_mul]

/-- The generalized Apostol--Genocchi polynomial `G_{n, μ}^{(v)}(X; λ)` in `R[X]`. -/
noncomputable def apostolGenocchiPoly (lam mu : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction (apostolGenocchiKernel R lam mu ^ v) (Polynomial.X ^ n)

/-- Scalar evaluation `G_{n, μ}^{(v)}(x; λ)` of the generalized Apostol--Genocchi polynomial. -/
noncomputable def apostolGenocchi (lam mu : R) (v n : ℕ) (x : R) : R :=
  (apostolGenocchiPoly lam mu v n).eval x

/-- Definitional expansion of `ApostolBernoulli.apostolGenocchiPoly`. -/
theorem apostolGenocchiPoly_def (lam mu : R) (v n : ℕ) :
    apostolGenocchiPoly lam mu v n =
      PowerSeries.derivAction (apostolGenocchiKernel R lam mu ^ v) (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolGenocchi`. -/
theorem apostolGenocchi_def (lam mu : R) (v n : ℕ) (x : R) :
    apostolGenocchi lam mu v n x = (apostolGenocchiPoly lam mu v n).eval x :=
  rfl

omit [Algebra ℚ R] in
private theorem derivAction_one_eq_C (F : R⟦X⟧) :
    PowerSeries.derivAction F (1 : R[X]) = Polynomial.C (PowerSeries.constantCoeff F) := by
  rw [PowerSeries.derivAction_apply]; simp [Polynomial.smul_eq_C_mul]

@[simp, grind =]
theorem apostolGenocchiPoly_zero_order (lam mu : R) (n : ℕ) :
    apostolGenocchiPoly lam mu 0 n = Polynomial.X ^ n := by
  simp [apostolGenocchiPoly_def]

@[simp, grind =]
theorem apostolGenocchi_zero_order (lam mu : R) (n : ℕ) (x : R) :
    apostolGenocchi lam mu 0 n x = x ^ n := by
  simp [apostolGenocchi_def]

@[simp, grind =]
theorem apostolGenocchiPoly_zero (lam mu : R) (v : ℕ) :
    apostolGenocchiPoly lam mu v 0 =
      Polynomial.C (PowerSeries.constantCoeff (apostolGenocchiKernel R lam mu) ^ v) := by
  rw [apostolGenocchiPoly_def, pow_zero, derivAction_one_eq_C, map_pow]

@[simp, grind =]
theorem apostolGenocchi_zero (lam mu : R) (v : ℕ) (x : R) :
    apostolGenocchi lam mu v 0 x =
      PowerSeries.constantCoeff (apostolGenocchiKernel R lam mu) ^ v := by
  simp [apostolGenocchi_def]

/-- Bridge: `apostolGenocchiPoly lam mu v n = (2 ^ v : R) • apostolBernoulliPoly lam mu v n`. -/
theorem apostolGenocchiPoly_eq_two_pow_mul_apostolBernoulliPoly (lam mu : R) (v n : ℕ) :
    apostolGenocchiPoly lam mu v n = (2 ^ v : R) • apostolBernoulliPoly lam mu v n := by
  have hker : apostolGenocchiKernel R lam mu ^ v =
      PowerSeries.C (2 ^ v : R) * apostolKernel R lam mu ^ v := by
    rw [apostolGenocchiKernel_def, mul_pow, map_pow, map_ofNat]
  rw [apostolGenocchiPoly_def, hker, PowerSeries.derivAction_mul, PowerSeries.derivAction_C,
    apostolBernoulliPoly_def]

/-- Scalar bridge: `apostolGenocchi lam mu v n x = 2 ^ v * apostolBernoulli lam mu v n x`. -/
theorem apostolGenocchi_eq_two_pow_mul_apostolBernoulli (lam mu : R) (v n : ℕ) (x : R) :
    apostolGenocchi lam mu v n x = 2 ^ v * apostolBernoulli lam mu v n x := by
  rw [apostolGenocchi_def, apostolGenocchiPoly_eq_two_pow_mul_apostolBernoulliPoly,
    Polynomial.eval_smul, smul_eq_mul, apostolBernoulli_def]

/-- Classical Genocchi specialization: `apostolGenocchiPoly 1 1 1 n` equals
`(Polynomial.genocchi n).map (algebraMap ℚ R)`. -/
theorem apostolGenocchiPoly_one_one_one_eq_genocchi (n : ℕ) :
    apostolGenocchiPoly (1 : R) 1 1 n = (Polynomial.genocchi n).map (algebraMap ℚ R) := by
  rw [apostolGenocchiPoly_def, pow_one, apostolGenocchiKernel_one_one,
    PowerSeries.derivAction_X_pow, Polynomial.genocchi_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    PowerSeries.coeff_genocchi]
  have hfac : (k ! : ℚ) * (genocchiNumber k / (k ! : ℚ)) = genocchiNumber k := by
    have hne : (k ! : ℚ) ≠ 0 := by positivity
    field_simp
  rw [← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul, ← map_mul, hfac]

/-- Scalar classical Genocchi specialization: `apostolGenocchi 1 1 1 n x = G_n(x)`. -/
@[simp, grind =]
theorem apostolGenocchi_one_one_one_eq_genocchi (n : ℕ) (x : R) :
    apostolGenocchi (1 : R) 1 1 n x = Polynomial.aeval x (Polynomial.genocchi n) := by
  rw [apostolGenocchi_def, apostolGenocchiPoly_one_one_one_eq_genocchi,
    Polynomial.eval_map_algebraMap]

/-- Change of coefficients preserves `ApostolBernoulli.apostolGenocchiPoly`. -/
theorem map_apostolGenocchiPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) :
    (apostolGenocchiPoly lam mu v n).map f = apostolGenocchiPoly (f lam) (f mu) v n := by
  rw [apostolGenocchiPoly_def, PowerSeries.derivAction_map, map_pow, map_apostolGenocchiKernel f h,
    Polynomial.map_pow, Polynomial.map_X, apostolGenocchiPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.apostolGenocchi`. -/
theorem map_apostolGenocchi {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x : R) :
    f (apostolGenocchi lam mu v n x) = apostolGenocchi (f lam) (f mu) v n (f x) := by
  rw [apostolGenocchi_def, apostolGenocchi_def, ← map_apostolGenocchiPoly f h,
    Polynomial.eval_map_apply]

/-- Formal exponential generating function for `ApostolBernoulli.apostolGenocchi`. -/
theorem egf_apostolGenocchi (lam mu : R) (v : ℕ) (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * apostolGenocchi lam mu v n x) =
      apostolGenocchiKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_mk, apostolGenocchi_def, apostolGenocchiPoly_def,
    PowerSeries.eval_derivAction_X_pow, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity),
    map_one, one_mul, mul_comm]

/-- Generating function identity at `mu = 1`:
`(C lam * exp R + 1)^v * ∑ G_n^{(v)}(x; lam) t^n/n! = (2 X)^v exp(x t)`. -/
theorem egf_apostolGenocchi_mu_one {lam : R}
    (h : IsUnit (lam + 1) ∨ (lam + 1 = 0 ∧ IsUnit lam)) (v : ℕ) (x : R) :
    (PowerSeries.C lam * PowerSeries.exp R + 1) ^ v *
        PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * apostolGenocchi lam 1 v n x) =
      (2 * PowerSeries.X) ^ v * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [egf_apostolGenocchi, ← mul_assoc, ← mul_pow, mul_comm (PowerSeries.C lam * _ + 1)]
  have hden := apostolGenocchiKernel_mul_denom h
  rw [map_one] at hden
  rw [hden]

end ApostolGenocchi

section Helpers

section CommRingHelpers

variable {R : Type*} [CommRing R]

private lemma derivAction_X_pow_mul (G : R⟦X⟧) (m k : ℕ) :
    PowerSeries.derivAction (PowerSeries.X ^ m * G) (Polynomial.X ^ k) =
      PowerSeries.derivAction G (Polynomial.derivative^[m] (Polynomial.X ^ k)) := by
  rw [mul_comm, PowerSeries.derivAction_mul, PowerSeries.derivAction_pow]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, PowerSeries.derivAction_X]

private lemma iterate_derivative_derivAction_X_pow (F : R⟦X⟧) (m n : ℕ) :
    Polynomial.derivative^[m] (PowerSeries.derivAction F (Polynomial.X ^ n)) =
      (n.descFactorial m : R) • PowerSeries.derivAction F (Polynomial.X ^ (n - m)) := by
  have hcomm : ∀ k : ℕ, Polynomial.derivative^[k] (PowerSeries.derivAction F (Polynomial.X ^ n)) =
      PowerSeries.derivAction F (Polynomial.derivative^[k] (Polynomial.X ^ n)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        PowerSeries.derivAction_derivative]
  rw [hcomm m, Polynomial.iterate_derivative_X_pow_eq_smul, map_smul, Nat.cast_smul_eq_nsmul]

private lemma eval_z_sum_eq (F G : R⟦X⟧) (n : ℕ) (z : R) :
    (∑ k ∈ Finset.range (n + 1),
        ((n ! : R) * PowerSeries.coeff (n - k) F * PowerSeries.coeff k G) •
          (Polynomial.X ^ k : R[X])).eval z =
      (n ! : R) * PowerSeries.coeff n (F * PowerSeries.rescale z G) := by
  rw [Polynomial.eval_finsetSum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine (Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun r hr ↦ ⟨n - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega),
      by rw [Finset.mem_range] at hr; omega⟩)
    fun k hk ↦ ?_).symm
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    PowerSeries.coeff_rescale, Nat.sub_sub_self hk_le]
  ring

private lemma derivative_z_sum_eq (F G : R⟦X⟧) (n : ℕ) :
    Polynomial.derivative
        (∑ k ∈ Finset.range (n + 1),
          ((n ! : R) * PowerSeries.coeff (n - k) F * PowerSeries.coeff k G) •
            (Polynomial.X ^ k : R[X])) =
      (n : R) •
        ∑ k ∈ Finset.range ((n - 1) + 1),
          (((n - 1)! : R) * PowerSeries.coeff (n - 1 - k) F *
            PowerSeries.coeff k (d⁄dX G)) • (Polynomial.X ^ k : R[X]) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [map_sum, Finset.sum_range_succ']
    simp only [Nat.cast_add_one, Polynomial.derivative_smul, Polynomial.derivative_X_pow,
      pow_zero, Polynomial.derivative_one, smul_zero, add_zero, Nat.add_one_sub_one,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [← Polynomial.smul_eq_C_mul, smul_smul, smul_smul, PowerSeries.coeff_derivative,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, hsub]
    congr 1
    ring

private lemma derivAction_X_pow_mul_X_pow (G : R⟦X⟧) (m r : ℕ) :
    PowerSeries.derivAction (PowerSeries.X ^ m * G) (Polynomial.X ^ r) =
      ((m ! : R) * (r.choose m : R)) • PowerSeries.derivAction G (Polynomial.X ^ (r - m)) := by
  rw [derivAction_X_pow_mul, Polynomial.iterate_derivative_X_pow_eq_smul, map_smul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

end CommRingHelpers

section QAlgHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma derivAction_rescale_exp (a : R) (p : R[X]) :
    PowerSeries.derivAction (PowerSeries.rescale a (PowerSeries.exp R)) p =
      p.comp (Polynomial.X + Polynomial.C a) := by
  have hXpow : ∀ k : ℕ,
      PowerSeries.derivAction (PowerSeries.rescale a (PowerSeries.exp R)) (Polynomial.X ^ k) =
        (Polynomial.X + Polynomial.C a) ^ k := fun k ↦ by
    rw [PowerSeries.derivAction_X_pow, add_comm Polynomial.X, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : algebraMap ℚ R (j ! : ℚ) * (a ^ j * algebraMap ℚ R (1 / (j ! : ℚ))) = a ^ j := by
      rw [one_div, mul_left_comm, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, mul_one]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hinv, ← Polynomial.C_pow,
      Polynomial.smul_eq_C_mul, Polynomial.C_mul, ← Polynomial.C_eq_natCast]
    ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.add_comp]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, hXpow k]
    simp [Polynomial.smul_comp, Polynomial.pow_comp]

private lemma iterate_derivative_comp_X_add_C_derivAction_X_pow (F : R⟦X⟧) (a : R) (m n : ℕ) :
    Polynomial.derivative^[m]
        ((PowerSeries.derivAction F (Polynomial.X ^ n)).comp (Polynomial.X + Polynomial.C a)) =
      PowerSeries.derivAction
        (PowerSeries.X ^ m * PowerSeries.rescale a (PowerSeries.exp R) * F) (Polynomial.X ^ n) := by
  rw [← derivAction_rescale_exp, ← PowerSeries.derivAction_mul,
    iterate_derivative_derivAction_X_pow, mul_assoc (PowerSeries.X ^ m), derivAction_X_pow_mul,
    Polynomial.iterate_derivative_X_pow_eq_smul, map_smul, Nat.cast_smul_eq_nsmul]

private lemma derivAction_mul_X_pow_eq_sum_reflect (A B : R⟦X⟧) (n : ℕ) :
    PowerSeries.derivAction (A * B) (Polynomial.X ^ n) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r B)) •
          PowerSeries.derivAction A (Polynomial.X ^ (n - r)) := by
  rw [PowerSeries.derivAction_mul, PowerSeries.derivAction_X_pow B n, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _

private lemma derivAction_mul_X_pow_eq_sum (A B : R⟦X⟧) (n : ℕ) :
    PowerSeries.derivAction (A * B) (Polynomial.X ^ n) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (algebraMap ℚ R ((n - r)! : ℚ) * PowerSeries.coeff (n - r) B)) •
          PowerSeries.derivAction A (Polynomial.X ^ r) := by
  rw [derivAction_mul_X_pow_eq_sum_reflect]
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun r hr ↦ ⟨n - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega),
      by rw [Finset.mem_range] at hr; omega⟩)
    fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle]

end QAlgHelpers

end Helpers

section FirstOrderAndCauchyRiemann

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Algebraic `x`-derivative of `paramApostolBernoulliCosPoly` (equation (4.1)). -/
theorem derivative_paramApostolBernoulliCosPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    Polynomial.derivative (paramApostolBernoulliCosPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliCosPoly U lam mu z v (n - 1) := by
  rw [← khanRazaDerivOp_def, khanRazaDerivOp_paramApostolBernoulliCosPoly]

/-- Algebraic `x`-derivative of `paramApostolBernoulliSinPoly` (equation (4.2)). -/
theorem derivative_paramApostolBernoulliSinPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    Polynomial.derivative (paramApostolBernoulliSinPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliSinPoly U lam mu z v (n - 1) := by
  rw [← khanRazaDerivOp_def, khanRazaDerivOp_paramApostolBernoulliSinPoly]

/-- Iterated `x`-derivative of `paramApostolBernoulliCosPoly` in `R[X]`. -/
theorem iterate_derivative_paramApostolBernoulliCosPoly (U : R⟦X⟧) (lam mu z : R) (v m n : ℕ) :
    Polynomial.derivative^[m] (paramApostolBernoulliCosPoly U lam mu z v n) =
      (n.descFactorial m : R) • paramApostolBernoulliCosPoly U lam mu z v (n - m) := by
  simpa only [paramApostolBernoulliCosPoly_def] using
    iterate_derivative_derivAction_X_pow
      (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) m n

/-- Iterated `x`-derivative of `paramApostolBernoulliSinPoly` in `R[X]`. -/
theorem iterate_derivative_paramApostolBernoulliSinPoly (U : R⟦X⟧) (lam mu z : R) (v m n : ℕ) :
    Polynomial.derivative^[m] (paramApostolBernoulliSinPoly U lam mu z v n) =
      (n.descFactorial m : R) • paramApostolBernoulliSinPoly U lam mu z v (n - m) := by
  simpa only [paramApostolBernoulliSinPoly_def] using
    iterate_derivative_derivAction_X_pow
      (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R)) m n

/-- `paramApostolBernoulliCos` viewed as a univariate polynomial in `z`. -/
noncomputable def paramApostolBernoulliCosZPoly (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    ((n ! : R) * PowerSeries.coeff (n - k)
        (apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U) *
      PowerSeries.coeff k (PowerSeries.cos R)) • Polynomial.X ^ k

/-- `paramApostolBernoulliSin` viewed as a univariate polynomial in `z`. -/
noncomputable def paramApostolBernoulliSinZPoly (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    ((n ! : R) * PowerSeries.coeff (n - k)
        (apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U) *
      PowerSeries.coeff k (PowerSeries.sin R)) • Polynomial.X ^ k

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliCosZPoly`. -/
theorem paramApostolBernoulliCosZPoly_def (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) :
    paramApostolBernoulliCosZPoly U lam mu x v n =
      ∑ k ∈ Finset.range (n + 1),
        ((n ! : R) * PowerSeries.coeff (n - k)
            (apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U) *
          PowerSeries.coeff k (PowerSeries.cos R)) • Polynomial.X ^ k :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliSinZPoly`. -/
theorem paramApostolBernoulliSinZPoly_def (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) :
    paramApostolBernoulliSinZPoly U lam mu x v n =
      ∑ k ∈ Finset.range (n + 1),
        ((n ! : R) * PowerSeries.coeff (n - k)
            (apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U) *
          PowerSeries.coeff k (PowerSeries.sin R)) • Polynomial.X ^ k :=
  rfl

/-- Evaluating `paramApostolBernoulliCosZPoly` at `z` recovers `paramApostolBernoulliCos`. -/
theorem eval_paramApostolBernoulliCosZPoly (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) :
    (paramApostolBernoulliCosZPoly (U y) lam mu x v n).eval z =
      paramApostolBernoulliCos U lam mu v n x y z := by
  rw [paramApostolBernoulliCosZPoly_def, eval_z_sum_eq]
  have h := congrArg (PowerSeries.coeff n) (egf_paramApostolBernoulliCos U lam mu v x y z)
  rw [PowerSeries.coeff_mk] at h
  rw [← h, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (n !), ← map_mul,
    mul_inv_cancel₀ (by positivity), map_one, one_mul]

/-- Evaluating `paramApostolBernoulliSinZPoly` at `z` recovers `paramApostolBernoulliSin`. -/
theorem eval_paramApostolBernoulliSinZPoly (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) :
    (paramApostolBernoulliSinZPoly (U y) lam mu x v n).eval z =
      paramApostolBernoulliSin U lam mu v n x y z := by
  rw [paramApostolBernoulliSinZPoly_def, eval_z_sum_eq]
  have h := congrArg (PowerSeries.coeff n) (egf_paramApostolBernoulliSin U lam mu v x y z)
  rw [PowerSeries.coeff_mk] at h
  rw [← h, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (n !), ← map_mul,
    mul_inv_cancel₀ (by positivity), map_one, one_mul]

/-- Algebraic `z`-derivative of `paramApostolBernoulliCosZPoly` (equation (4.3)). -/
theorem derivative_paramApostolBernoulliCosZPoly (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) :
    Polynomial.derivative (paramApostolBernoulliCosZPoly U lam mu x v n) =
      -((n : R) • paramApostolBernoulliSinZPoly U lam mu x v (n - 1)) := by
  rw [paramApostolBernoulliCosZPoly_def, derivative_z_sum_eq, PowerSeries.derivative_cos,
    paramApostolBernoulliSinZPoly_def]
  simp only [map_neg, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- Algebraic `z`-derivative of `paramApostolBernoulliSinZPoly` (equation (4.4)). -/
theorem derivative_paramApostolBernoulliSinZPoly (U : R⟦X⟧) (lam mu x : R) (v n : ℕ) :
    Polynomial.derivative (paramApostolBernoulliSinZPoly U lam mu x v n) =
      (n : R) • paramApostolBernoulliCosZPoly U lam mu x v (n - 1) := by
  rw [paramApostolBernoulliSinZPoly_def, derivative_z_sum_eq, PowerSeries.derivative_sin,
    paramApostolBernoulliCosZPoly_def]

end Algebraic

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]

/-- Analytic `x`-derivative (`HasDerivAt`) for `paramApostolBernoulliCos` (equation (4.1)). -/
theorem hasDerivAt_paramApostolBernoulliCos_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    HasDerivAt (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z)
      ((n : 𝕜) * paramApostolBernoulliCos U lam mu v (n - 1) x y z) x := by
  have hfun : (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z) =
      fun t ↦ (paramApostolBernoulliCosPoly (U y) lam mu z v n).eval t := by
    ext t; exact paramApostolBernoulliCos_def U lam mu v n t y z
  rw [hfun]
  have h := (paramApostolBernoulliCosPoly (U y) lam mu z v n).hasDerivAt x
  rwa [derivative_paramApostolBernoulliCosPoly, Polynomial.eval_smul, smul_eq_mul,
    ← paramApostolBernoulliCos_def] at h

/-- Analytic `x`-derivative (`HasDerivAt`) for `paramApostolBernoulliSin` (equation (4.2)). -/
theorem hasDerivAt_paramApostolBernoulliSin_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    HasDerivAt (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z)
      ((n : 𝕜) * paramApostolBernoulliSin U lam mu v (n - 1) x y z) x := by
  have hfun : (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z) =
      fun t ↦ (paramApostolBernoulliSinPoly (U y) lam mu z v n).eval t := by
    ext t; exact paramApostolBernoulliSin_def U lam mu v n t y z
  rw [hfun]
  have h := (paramApostolBernoulliSinPoly (U y) lam mu z v n).hasDerivAt x
  rwa [derivative_paramApostolBernoulliSinPoly, Polynomial.eval_smul, smul_eq_mul,
    ← paramApostolBernoulliSin_def] at h

/-- Analytic `z`-derivative (`HasDerivAt`) for `paramApostolBernoulliCos` (equation (4.3)). -/
theorem hasDerivAt_paramApostolBernoulliCos_z (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    HasDerivAt (fun w ↦ paramApostolBernoulliCos U lam mu v n x y w)
      (-(n : 𝕜) * paramApostolBernoulliSin U lam mu v (n - 1) x y z) z := by
  have hfun : (fun w ↦ paramApostolBernoulliCos U lam mu v n x y w) =
      fun w ↦ (paramApostolBernoulliCosZPoly (U y) lam mu x v n).eval w := by
    ext w; exact (eval_paramApostolBernoulliCosZPoly U lam mu v n x y w).symm
  rw [hfun]
  have h := (paramApostolBernoulliCosZPoly (U y) lam mu x v n).hasDerivAt z
  rwa [derivative_paramApostolBernoulliCosZPoly, Polynomial.eval_neg, Polynomial.eval_smul,
    smul_eq_mul, eval_paramApostolBernoulliSinZPoly, ← neg_mul] at h

/-- Analytic `z`-derivative (`HasDerivAt`) for `paramApostolBernoulliSin` (equation (4.4)). -/
theorem hasDerivAt_paramApostolBernoulliSin_z (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    HasDerivAt (fun w ↦ paramApostolBernoulliSin U lam mu v n x y w)
      ((n : 𝕜) * paramApostolBernoulliCos U lam mu v (n - 1) x y z) z := by
  have hfun : (fun w ↦ paramApostolBernoulliSin U lam mu v n x y w) =
      fun w ↦ (paramApostolBernoulliSinZPoly (U y) lam mu x v n).eval w := by
    ext w; exact (eval_paramApostolBernoulliSinZPoly U lam mu v n x y w).symm
  rw [hfun]
  have h := (paramApostolBernoulliSinZPoly (U y) lam mu x v n).hasDerivAt z
  rwa [derivative_paramApostolBernoulliSinZPoly, Polynomial.eval_smul, smul_eq_mul,
    eval_paramApostolBernoulliCosZPoly] at h

/-- Pointwise `x`-derivative (`deriv`) for `paramApostolBernoulliCos` (equation (4.1)). -/
theorem deriv_paramApostolBernoulliCos_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ) (x y z : 𝕜) :
    deriv (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z) x =
      (n : 𝕜) * paramApostolBernoulliCos U lam mu v (n - 1) x y z :=
  (hasDerivAt_paramApostolBernoulliCos_x U lam mu v n x y z).deriv

/-- Pointwise `x`-derivative (`deriv`) for `paramApostolBernoulliSin` (equation (4.2)). -/
theorem deriv_paramApostolBernoulliSin_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ) (x y z : 𝕜) :
    deriv (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z) x =
      (n : 𝕜) * paramApostolBernoulliSin U lam mu v (n - 1) x y z :=
  (hasDerivAt_paramApostolBernoulliSin_x U lam mu v n x y z).deriv

/-- Pointwise `z`-derivative (`deriv`) for `paramApostolBernoulliCos` (equation (4.3)). -/
theorem deriv_paramApostolBernoulliCos_z (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ) (x y z : 𝕜) :
    deriv (fun w ↦ paramApostolBernoulliCos U lam mu v n x y w) z =
      -(n : 𝕜) * paramApostolBernoulliSin U lam mu v (n - 1) x y z :=
  (hasDerivAt_paramApostolBernoulliCos_z U lam mu v n x y z).deriv

/-- Pointwise `z`-derivative (`deriv`) for `paramApostolBernoulliSin` (equation (4.4)). -/
theorem deriv_paramApostolBernoulliSin_z (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ) (x y z : 𝕜) :
    deriv (fun w ↦ paramApostolBernoulliSin U lam mu v n x y w) z =
      (n : 𝕜) * paramApostolBernoulliCos U lam mu v (n - 1) x y z :=
  (hasDerivAt_paramApostolBernoulliSin_z U lam mu v n x y z).deriv

/-- First Cauchy--Riemann equation: `∂_x C = ∂_z S`. -/
theorem cauchyRiemann_paramApostolBernoulli_cos_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    deriv (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z) x =
      deriv (fun w ↦ paramApostolBernoulliSin U lam mu v n x y w) z := by
  rw [deriv_paramApostolBernoulliCos_x, deriv_paramApostolBernoulliSin_z]

/-- Second Cauchy--Riemann equation: `∂_x S = -∂_z C`. -/
theorem cauchyRiemann_paramApostolBernoulli_sin_x (U : 𝕜 → 𝕜⟦X⟧) (lam mu : 𝕜) (v n : ℕ)
    (x y z : 𝕜) :
    deriv (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z) x =
      -deriv (fun w ↦ paramApostolBernoulliCos U lam mu v n x y w) z := by
  rw [deriv_paramApostolBernoulliSin_x, deriv_paramApostolBernoulliCos_z]
  ring

end Analytic

end FirstOrderAndCauchyRiemann

section HigherOrderTheorems

private lemma iteratedDeriv_eval_polynomial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) (m : ℕ) (x : 𝕜) :
    iteratedDeriv m (fun t ↦ p.eval t) x = (Polynomial.derivative^[m] p).eval x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hfun : iteratedDeriv m (fun t ↦ p.eval t) =
        fun t ↦ (Polynomial.derivative^[m] p).eval t := by
      ext t; exact ih t
    rw [iteratedDeriv_succ, hfun, Polynomial.deriv, Function.iterate_succ_apply']

private lemma iteratedDeriv_eval_add_polynomial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) (a : 𝕜) (m : ℕ) (x : 𝕜) :
    iteratedDeriv m (fun t ↦ p.eval (t + a)) x =
      (Polynomial.derivative^[m] (p.comp (Polynomial.X + Polynomial.C a))).eval x := by
  have hfun : (fun t ↦ p.eval (t + a)) =
      fun t ↦ (p.comp (Polynomial.X + Polynomial.C a)).eval t := by
    ext t; simp [Polynomial.eval_comp]
  rw [hfun, iteratedDeriv_eval_polynomial]

section ShiftAdditionEq45

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Algebraic `R[X]` form of equation (4.5): shift addition formula for
`paramApostolBernoulliSinPoly`. -/
theorem iterate_derivative_comp_paramApostolBernoulliSinPoly_add (U : R⟦X⟧)
    (lam mu a b z : R) (v m n : ℕ) :
    Polynomial.derivative^[m]
        ((paramApostolBernoulliSinPoly U lam mu (z + b) v n).comp
          (Polynomial.X + Polynomial.C a)) =
      ∑ r ∈ Finset.range (n + 1),
        ((m ! : R) * (n.choose r : R) * (r.choose m : R)) •
          (cosPowerTrig (n - r) a b • paramApostolBernoulliSinPoly U lam mu z v (r - m) +
            sinPowerTrig (n - r) a b • paramApostolBernoulliCosPoly U lam mu z v (r - m)) := by
  set KU := apostolKernel R lam mu ^ v * U
  have hF : PowerSeries.X ^ m * PowerSeries.rescale a (PowerSeries.exp R) *
        (KU * PowerSeries.rescale (z + b) (PowerSeries.sin R)) =
      (PowerSeries.X ^ m * (KU * PowerSeries.rescale z (PowerSeries.sin R))) *
          (PowerSeries.rescale a (PowerSeries.exp R) *
            PowerSeries.rescale b (PowerSeries.cos R)) +
        (PowerSeries.X ^ m * (KU * PowerSeries.rescale z (PowerSeries.cos R))) *
          (PowerSeries.rescale a (PowerSeries.exp R) *
            PowerSeries.rescale b (PowerSeries.sin R)) := by
    rw [PowerSeries.rescale_sin_add z b]; ring
  rw [paramApostolBernoulliSinPoly_def, iterate_derivative_comp_X_add_C_derivAction_X_pow, hF,
    map_add, LinearMap.add_apply, derivAction_mul_X_pow_eq_sum, derivAction_mul_X_pow_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcos : algebraMap ℚ R ((n - r)! : ℚ) *
      PowerSeries.coeff (n - r)
        (PowerSeries.rescale a (PowerSeries.exp R) * PowerSeries.rescale b (PowerSeries.cos R)) =
      cosPowerTrig (n - r) a b := by
    have he := congrArg (PowerSeries.coeff (n - r)) (egf_cosPowerTrig a b)
    rw [PowerSeries.coeff_mk] at he
    rw [← he, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]
  have hsin : algebraMap ℚ R ((n - r)! : ℚ) *
      PowerSeries.coeff (n - r)
        (PowerSeries.rescale a (PowerSeries.exp R) * PowerSeries.rescale b (PowerSeries.sin R)) =
      sinPowerTrig (n - r) a b := by
    have he := congrArg (PowerSeries.coeff (n - r)) (egf_sinPowerTrig a b)
    rw [PowerSeries.coeff_mk] at he
    rw [← he, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]
  rw [hcos, hsin, derivAction_X_pow_mul_X_pow, derivAction_X_pow_mul_X_pow,
    ← paramApostolBernoulliSinPoly_def, ← paramApostolBernoulliCosPoly_def]
  simp only [smul_add, smul_smul]
  congr 2 <;> ring

/-- Analytic iterated `x`-derivative for `paramApostolBernoulliSin` (equation (4.5)). -/
theorem iteratedDeriv_paramApostolBernoulliSin_add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (U : 𝕜 → 𝕜⟦X⟧) (lam mu a b x y z : 𝕜) (v m n : ℕ) :
    iteratedDeriv m (fun t ↦ paramApostolBernoulliSin U lam mu v n (t + a) y (z + b)) x =
      ∑ r ∈ Finset.range (n + 1),
        (m ! : 𝕜) * (n.choose r : 𝕜) * (r.choose m : 𝕜) *
          (paramApostolBernoulliSin U lam mu v (r - m) x y z * cosPowerTrig (n - r) a b +
            paramApostolBernoulliCos U lam mu v (r - m) x y z * sinPowerTrig (n - r) a b) := by
  have hfun : (fun t ↦ paramApostolBernoulliSin U lam mu v n (t + a) y (z + b)) =
      fun t ↦ (paramApostolBernoulliSinPoly (U y) lam mu (z + b) v n).eval (t + a) := by
    ext t; exact paramApostolBernoulliSin_def U lam mu v n (t + a) y (z + b)
  rw [hfun, iteratedDeriv_eval_add_polynomial,
    iterate_derivative_comp_paramApostolBernoulliSinPoly_add, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul,
    ← paramApostolBernoulliSin_def, ← paramApostolBernoulliCos_def]
  ring

end ShiftAdditionEq45

section KernelSplitEq46Eq47

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma ringInverse_mul_of_isUnit_left {A : Type*} [CommRing A] {u d : A}
    (hu : IsUnit u) : Ring.inverse (u * d) = Ring.inverse u * Ring.inverse d := by
  by_cases hd : IsUnit d
  · have hud : IsUnit (u * d) := hu.mul hd
    refine hud.mul_left_cancel ?_
    calc
      (u * d) * Ring.inverse (u * d) = 1 := Ring.mul_inverse_cancel _ hud
      _ = (u * Ring.inverse u) * (d * Ring.inverse d) := by
          rw [Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hd, one_mul]
      _ = (u * d) * (Ring.inverse u * Ring.inverse d) := by ring
  · have hnd : ¬ IsUnit (u * d) := fun hud ↦ hd (by
      have h := hu.ringInverse.mul hud
      simpa [← mul_assoc, Ring.inverse_mul_cancel _ hu] using h)
    rw [Ring.inverse_non_unit _ hnd, Ring.inverse_non_unit _ hd, mul_zero]

/-- Rescaling identity for `ApostolBernoulli.apostolKernel` when `mu` is a unit:
`apostolKernel R lam mu = (-Ring.inverse mu) • apostolKernel R (-lam * Ring.inverse mu) (-1)`. -/
theorem apostolKernel_eq_neg_inv_smul (lam : R) {mu : R} (hmu : IsUnit mu) :
    apostolKernel R lam mu =
      (-Ring.inverse mu) • apostolKernel R (-lam * Ring.inverse mu) (-1) := by
  set invMu := Ring.inverse mu
  have hmul : mu * invMu = 1 := Ring.mul_inverse_cancel mu hmu
  have hiff : -lam * invMu + (-1) = 0 ↔ lam + mu = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hid : (-lam * invMu + -1) * (-mu) = lam * (mu * invMu) + mu := by ring
      rw [h, zero_mul, hmul, mul_one] at hid
      exact hid.symm
    · have hlam : lam = -mu := add_eq_zero_iff_eq_neg.mp h
      rw [hlam, neg_neg, hmul, add_neg_cancel]
  rw [PowerSeries.smul_eq_C_mul]
  by_cases h0 : lam + mu = 0
  · have h0' : -lam * invMu + (-1) = 0 := hiff.mpr h0
    have hlam : lam = -mu := add_eq_zero_iff_eq_neg.mp h0
    have hlam_unit : IsUnit lam := hlam ▸ hmu.neg
    have hinv_lam : Ring.inverse lam = -invMu := by
      refine hlam_unit.mul_left_cancel ?_
      rw [Ring.mul_inverse_cancel _ hlam_unit, hlam, neg_mul_neg, hmul]
    have hlam' : -lam * invMu = 1 := by rw [hlam, neg_neg, hmul]
    rw [apostolKernel_of_add_eq_zero h0, apostolKernel_of_add_eq_zero h0', hlam',
      Ring.inverse_one, map_one, one_mul, hinv_lam]
  · have h0' : -lam * invMu + (-1) ≠ 0 := mt hiff.mp h0
    rw [apostolKernel_of_add_ne_zero h0, apostolKernel_of_add_ne_zero h0']
    set u : R⟦X⟧ := PowerSeries.C (-mu)
    have hu : IsUnit u := hmu.neg.map PowerSeries.C
    have hinv_u : Ring.inverse u = PowerSeries.C (-invMu) := by
      refine hu.mul_left_cancel ?_
      rw [Ring.mul_inverse_cancel _ hu]
      simp only [u, ← map_mul, neg_mul_neg, hmul, map_one]
    have hden : PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu =
        u * (PowerSeries.C (-lam * invMu) * PowerSeries.exp R + PowerSeries.C (-1)) := by
      simp only [u, mul_add, ← mul_assoc, ← map_mul]
      have hcoeff : -mu * -lam * invMu = lam := by
        calc
          -mu * -lam * invMu = lam * (mu * invMu) := by ring
          _ = lam := by rw [hmul, mul_one]
      rw [hcoeff, neg_mul_neg, mul_one]
    rw [hden, ringInverse_mul_of_isUnit_left hu, hinv_u]
    ring

private lemma iterate_derivative_split_aux (U T : R⟦X⟧) (lam : R) {mu : R} (hmu : IsUnit mu)
    {d v : ℕ} (hd : d ≤ v) (m n : ℕ) :
    Polynomial.derivative^[m]
        (PowerSeries.derivAction (apostolKernel R lam mu ^ v * U * T) (Polynomial.X ^ n)) =
      (-Ring.inverse mu) ^ d •
        ∑ r ∈ Finset.range (n + 1),
          ((m ! : R) * (n.choose r : R) * ((n - r).choose m : R) *
            apostolBernoulli (-lam * Ring.inverse mu) (-1) d r 0) •
            PowerSeries.derivAction (apostolKernel R lam mu ^ (v - d) * U * T)
              (Polynomial.X ^ (n - r - m)) := by
  have hpow : apostolKernel R lam mu ^ v =
      PowerSeries.C ((-Ring.inverse mu) ^ d) *
        (apostolKernel R lam mu ^ (v - d) *
          apostolKernel R (-lam * Ring.inverse mu) (-1) ^ d) := by
    have hv : v = (v - d) + d := (Nat.sub_add_cancel hd).symm
    conv_lhs =>
      rw [hv, pow_add]
      arg 2
      rw [apostolKernel_eq_neg_inv_smul lam hmu, PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow]
    ring
  rw [hpow, mul_assoc (PowerSeries.C _), mul_assoc (PowerSeries.C _), PowerSeries.derivAction_mul,
    PowerSeries.derivAction_C, Polynomial.iterate_derivative_smul,
    iterate_derivative_derivAction_X_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    ← derivAction_X_pow_mul_X_pow]
  rw [show PowerSeries.X ^ m * (apostolKernel R lam mu ^ (v - d) *
        apostolKernel R (-lam * Ring.inverse mu) (-1) ^ d * U * T) =
      (PowerSeries.X ^ m * (apostolKernel R lam mu ^ (v - d) * U * T)) *
        apostolKernel R (-lam * Ring.inverse mu) (-1) ^ d by ring]
  rw [derivAction_mul_X_pow_eq_sum_reflect]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hB : algebraMap ℚ R (r ! : ℚ) *
      PowerSeries.coeff r (apostolKernel R (-lam * Ring.inverse mu) (-1) ^ d) =
      apostolBernoulli (-lam * Ring.inverse mu) (-1) d r 0 := by
    have he := congrArg (PowerSeries.coeff r)
      (egf_apostolBernoulli (-lam * Ring.inverse mu) (-1) d (0 : R))
    rw [PowerSeries.coeff_mk, PowerSeries.rescale_zero, RingHom.comp_apply,
      PowerSeries.constantCoeff_exp, map_one, mul_one] at he
    rw [← he, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]
  rw [hB, derivAction_X_pow_mul_X_pow, smul_smul]
  congr 1
  ring

/-- Algebraic `R[X]` form of repaired equation (4.6). -/
theorem iterate_derivative_paramApostolBernoulliCosPoly_split (U : R⟦X⟧) (lam : R) {mu : R}
    (hmu : IsUnit mu) (z : R) {d v : ℕ} (hd : d ≤ v) (m n : ℕ) :
    Polynomial.derivative^[m] (paramApostolBernoulliCosPoly U lam mu z v n) =
      (-Ring.inverse mu) ^ d •
        ∑ r ∈ Finset.range (n + 1),
          ((m ! : R) * (n.choose r : R) * ((n - r).choose m : R) *
            apostolBernoulli (-lam * Ring.inverse mu) (-1) d r 0) •
            paramApostolBernoulliCosPoly U lam mu z (v - d) (n - r - m) := by
  simpa only [paramApostolBernoulliCosPoly_def] using
    iterate_derivative_split_aux U (PowerSeries.rescale z (PowerSeries.cos R)) lam hmu hd m n

/-- Algebraic `R[X]` form of repaired equation (4.7). -/
theorem iterate_derivative_paramApostolBernoulliSinPoly_split (U : R⟦X⟧) (lam : R) {mu : R}
    (hmu : IsUnit mu) (z : R) {d v : ℕ} (hd : d ≤ v) (m n : ℕ) :
    Polynomial.derivative^[m] (paramApostolBernoulliSinPoly U lam mu z v n) =
      (-Ring.inverse mu) ^ d •
        ∑ r ∈ Finset.range (n + 1),
          ((m ! : R) * (n.choose r : R) * ((n - r).choose m : R) *
            apostolBernoulli (-lam * Ring.inverse mu) (-1) d r 0) •
            paramApostolBernoulliSinPoly U lam mu z (v - d) (n - r - m) := by
  simpa only [paramApostolBernoulliSinPoly_def] using
    iterate_derivative_split_aux U (PowerSeries.rescale z (PowerSeries.sin R)) lam hmu hd m n

/-- Analytic iterated `x`-derivative for `paramApostolBernoulliCos` (repaired equation (4.6)). -/
theorem iteratedDeriv_paramApostolBernoulliCos_split {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (U : 𝕜 → 𝕜⟦X⟧) (lam : 𝕜) {mu : 𝕜} (hmu : mu ≠ 0) {d v : ℕ} (hd : d ≤ v)
    (m n : ℕ) (x y z : 𝕜) :
    iteratedDeriv m (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z) x =
      (-mu)⁻¹ ^ d *
        ∑ r ∈ Finset.range (n + 1),
          (m ! : 𝕜) * (n.choose r : 𝕜) * ((n - r).choose m : 𝕜) *
            apostolBernoulli (-lam / mu) (-1) d r 0 *
            paramApostolBernoulliCos U lam mu (v - d) (n - r - m) x y z := by
  have hfun : (fun t ↦ paramApostolBernoulliCos U lam mu v n t y z) =
      fun t ↦ (paramApostolBernoulliCosPoly (U y) lam mu z v n).eval t := by
    ext t; exact paramApostolBernoulliCos_def U lam mu v n t y z
  rw [hfun, iteratedDeriv_eval_polynomial,
    iterate_derivative_paramApostolBernoulliCosPoly_split _ _ (isUnit_iff_ne_zero.mpr hmu) _ hd]
  simp only [Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul,
    ← paramApostolBernoulliCos_def, Ring.inverse_eq_inv, inv_neg, ← div_eq_mul_inv]

/-- Analytic iterated `x`-derivative for `paramApostolBernoulliSin` (repaired equation (4.7)). -/
theorem iteratedDeriv_paramApostolBernoulliSin_split {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (U : 𝕜 → 𝕜⟦X⟧) (lam : 𝕜) {mu : 𝕜} (hmu : mu ≠ 0) {d v : ℕ} (hd : d ≤ v)
    (m n : ℕ) (x y z : 𝕜) :
    iteratedDeriv m (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z) x =
      (-mu)⁻¹ ^ d *
        ∑ r ∈ Finset.range (n + 1),
          (m ! : 𝕜) * (n.choose r : 𝕜) * ((n - r).choose m : 𝕜) *
            apostolBernoulli (-lam / mu) (-1) d r 0 *
            paramApostolBernoulliSin U lam mu (v - d) (n - r - m) x y z := by
  have hfun : (fun t ↦ paramApostolBernoulliSin U lam mu v n t y z) =
      fun t ↦ (paramApostolBernoulliSinPoly (U y) lam mu z v n).eval t := by
    ext t; exact paramApostolBernoulliSin_def U lam mu v n t y z
  rw [hfun, iteratedDeriv_eval_polynomial,
    iterate_derivative_paramApostolBernoulliSinPoly_split _ _ (isUnit_iff_ne_zero.mpr hmu) _ hd]
  simp only [Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul,
    ← paramApostolBernoulliSin_def, Ring.inverse_eq_inv, inv_neg, ← div_eq_mul_inv]

end KernelSplitEq46Eq47

section GenocchiConvolutionEq48Eq49

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma iterate_derivative_comp_genocchi_aux (U T : R⟦X⟧) (lam mu x : R)
    (v a m n : ℕ) :
    Polynomial.derivative^[m]
        ((PowerSeries.derivAction (apostolKernel R lam mu ^ (v + a) * U * T)
            (Polynomial.X ^ n)).comp (Polynomial.X + Polynomial.C x)) =
      algebraMap ℚ R ((m ! : ℚ) / 2 ^ v) •
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : R) * (r.choose m : R) * apostolGenocchi lam mu v (r - m) x) •
            PowerSeries.derivAction (apostolKernel R lam mu ^ a * U * T)
              (Polynomial.X ^ (n - r)) := by
  have h2pow : apostolKernel R lam mu ^ v =
      algebraMap ℚ R ((2 ^ v : ℚ)⁻¹) • apostolGenocchiKernel R lam mu ^ v := by
    rw [apostolGenocchiKernel_def, mul_pow, PowerSeries.smul_eq_C_mul, ← mul_assoc]
    have h2inv : algebraMap ℚ R ((2 ^ v : ℚ)⁻¹) * ((2 : R) ^ v) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul,
        inv_mul_cancel₀ (by positivity), map_one]
    have hC : PowerSeries.C (algebraMap ℚ R ((2 ^ v : ℚ)⁻¹)) * (2 : R⟦X⟧) ^ v = 1 := by
      have h2eq : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
      rw [h2eq, ← map_pow, ← map_mul, h2inv, map_one]
    rw [hC, one_mul]
  have hF : PowerSeries.X ^ m * PowerSeries.rescale x (PowerSeries.exp R) *
        (apostolKernel R lam mu ^ (v + a) * U * T) =
      algebraMap ℚ R ((2 ^ v : ℚ)⁻¹) •
        ((apostolKernel R lam mu ^ a * U * T) *
          (PowerSeries.X ^ m * PowerSeries.rescale x (PowerSeries.exp R) *
            apostolGenocchiKernel R lam mu ^ v)) := by
    rw [pow_add, h2pow, PowerSeries.smul_eq_C_mul]
    simp only [PowerSeries.smul_eq_C_mul]
    ring
  rw [iterate_derivative_comp_X_add_C_derivAction_X_pow, hF, map_smul, LinearMap.smul_apply,
    derivAction_mul_X_pow_eq_sum_reflect, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hG : algebraMap ℚ R (r ! : ℚ) *
      PowerSeries.coeff r (PowerSeries.X ^ m * PowerSeries.rescale x (PowerSeries.exp R) *
        apostolGenocchiKernel R lam mu ^ v) =
      (m ! : R) * (r.choose m : R) * apostolGenocchi lam mu v (r - m) x := by
    have he := PowerSeries.eval_derivAction_X_pow
      (PowerSeries.X ^ m * apostolGenocchiKernel R lam mu ^ v) r x
    rw [show PowerSeries.rescale x (PowerSeries.exp R) *
        (PowerSeries.X ^ m * apostolGenocchiKernel R lam mu ^ v) =
        PowerSeries.X ^ m * PowerSeries.rescale x (PowerSeries.exp R) *
          apostolGenocchiKernel R lam mu ^ v by ring] at he
    rw [← he, derivAction_X_pow_mul_X_pow, Polynomial.eval_smul, smul_eq_mul,
      apostolGenocchi_def, apostolGenocchiPoly_def]
  rw [hG, smul_smul, smul_smul]
  congr 1
  have hrat : algebraMap ℚ R ((m ! : ℚ) / 2 ^ v) =
      algebraMap ℚ R ((2 ^ v : ℚ)⁻¹) * (m ! : R) := by
    rw [div_eq_inv_mul, map_mul, map_natCast]
  rw [hrat]
  ring

/-- Algebraic `R[X]` form of repaired equation (4.8). -/
theorem iterate_derivative_comp_paramApostolBernoulliCosPoly_add (U : R⟦X⟧)
    (lam mu x z : R) (v a m n : ℕ) :
    Polynomial.derivative^[m]
        ((paramApostolBernoulliCosPoly U lam mu z (v + a) n).comp
          (Polynomial.X + Polynomial.C x)) =
      algebraMap ℚ R ((m ! : ℚ) / 2 ^ v) •
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : R) * (r.choose m : R) * apostolGenocchi lam mu v (r - m) x) •
            paramApostolBernoulliCosPoly U lam mu z a (n - r) := by
  simpa only [paramApostolBernoulliCosPoly_def] using
    iterate_derivative_comp_genocchi_aux U (PowerSeries.rescale z (PowerSeries.cos R))
      lam mu x v a m n

/-- Algebraic `R[X]` form of repaired equation (4.9). -/
theorem iterate_derivative_comp_paramApostolBernoulliSinPoly_add_genocchi (U : R⟦X⟧)
    (lam mu x z : R) (v a m n : ℕ) :
    Polynomial.derivative^[m]
        ((paramApostolBernoulliSinPoly U lam mu z (v + a) n).comp
          (Polynomial.X + Polynomial.C x)) =
      algebraMap ℚ R ((m ! : ℚ) / 2 ^ v) •
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : R) * (r.choose m : R) * apostolGenocchi lam mu v (r - m) x) •
            paramApostolBernoulliSinPoly U lam mu z a (n - r) := by
  simpa only [paramApostolBernoulliSinPoly_def] using
    iterate_derivative_comp_genocchi_aux U (PowerSeries.rescale z (PowerSeries.sin R))
      lam mu x v a m n

/-- Analytic iterated `k`-derivative for `paramApostolBernoulliCos` (repaired equation (4.8)). -/
theorem iteratedDeriv_paramApostolBernoulliCos_add_genocchi {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜] (U : 𝕜 → 𝕜⟦X⟧) (lam mu x k y z : 𝕜)
    (v a m n : ℕ) :
    iteratedDeriv m (fun t ↦ paramApostolBernoulliCos U lam mu (v + a) n (x + t) y z) k =
      (m ! : 𝕜) / 2 ^ v *
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : 𝕜) * (r.choose m : 𝕜) * apostolGenocchi lam mu v (r - m) x *
            paramApostolBernoulliCos U lam mu a (n - r) k y z := by
  have hfun : (fun t ↦ paramApostolBernoulliCos U lam mu (v + a) n (x + t) y z) =
      fun t ↦ (paramApostolBernoulliCosPoly (U y) lam mu z (v + a) n).eval (t + x) := by
    ext t; rw [add_comm x t, paramApostolBernoulliCos_def]
  rw [hfun, iteratedDeriv_eval_add_polynomial,
    iterate_derivative_comp_paramApostolBernoulliCosPoly_add, Polynomial.eval_smul,
    Polynomial.eval_finsetSum, smul_eq_mul, map_div₀, map_natCast, map_pow, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, ← paramApostolBernoulliCos_def]

/-- Analytic iterated `k`-derivative for `paramApostolBernoulliSin` (repaired equation (4.9)). -/
theorem iteratedDeriv_paramApostolBernoulliSin_add_genocchi {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜] (U : 𝕜 → 𝕜⟦X⟧) (lam mu x k y z : 𝕜)
    (v a m n : ℕ) :
    iteratedDeriv m (fun t ↦ paramApostolBernoulliSin U lam mu (v + a) n (x + t) y z) k =
      (m ! : 𝕜) / 2 ^ v *
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : 𝕜) * (r.choose m : 𝕜) * apostolGenocchi lam mu v (r - m) x *
            paramApostolBernoulliSin U lam mu a (n - r) k y z := by
  have hfun : (fun t ↦ paramApostolBernoulliSin U lam mu (v + a) n (x + t) y z) =
      fun t ↦ (paramApostolBernoulliSinPoly (U y) lam mu z (v + a) n).eval (t + x) := by
    ext t; rw [add_comm x t, paramApostolBernoulliSin_def]
  rw [hfun, iteratedDeriv_eval_add_polynomial,
    iterate_derivative_comp_paramApostolBernoulliSinPoly_add_genocchi, Polynomial.eval_smul,
    Polynomial.eval_finsetSum, smul_eq_mul, map_div₀, map_natCast, map_pow, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, ← paramApostolBernoulliSin_def]

end GenocchiConvolutionEq48Eq49

end HigherOrderTheorems

section Counterexamples

private lemma apostolBernoulli_one_rat_zero {lam mu : ℚ} (h : lam + mu ≠ 0) (x : ℚ) :
    apostolBernoulli lam mu 1 1 x = 1 / (lam + mu) := by
  have h0 : PowerSeries.coeff 0 (apostolKernel ℚ lam mu) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_apostolKernel_of_add_ne_zero h]
  have h1 : PowerSeries.coeff 1 (apostolKernel ℚ lam mu) = 1 / (lam + mu) := by
    have hKD := congrArg (PowerSeries.coeff 1)
      (apostolKernel_mul_denom (R := ℚ) (lam := lam) (mu := mu) (Or.inl (isUnit_iff_ne_zero.mpr h)))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hKD
    simp only [Nat.sub_zero, Nat.sub_self, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
      PowerSeries.coeff_C, ite_true, ite_false, one_ne_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, add_zero, PowerSeries.coeff_X, h0, zero_mul, Algebra.algebraMap_self,
      RingHom.id_apply, mul_one, zero_add] at hKD
    exact eq_one_div_of_mul_eq_one_left hKD
  have he := congrArg (PowerSeries.coeff 1) (egf_apostolBernoulli lam mu 1 x)
  rw [PowerSeries.coeff_mk, pow_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at he
  simp only [Nat.sub_zero, Nat.sub_self, h0, zero_mul, h1, PowerSeries.coeff_rescale, pow_zero,
    PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one, zero_add,
    Nat.factorial_one, inv_one, Algebra.algebraMap_self, one_mul] at he
  exact he

private lemma eval_split_cos_rat (m n : ℕ) :
    (Polynomial.derivative^[m]
        (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 1 n)).eval 0 =
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range (n + 1),
          (m ! : ℚ) * (n.choose r : ℚ) * ((n - r).choose m : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) (-1) 1 r 0 *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (n - r - m) 0 0 0 := by
  have h := iteratedDeriv_paramApostolBernoulliCos_split (𝕜 := ℚ) (fun _ ↦ 1) 1
    (by norm_num : (2 : ℚ) ≠ 0) (by decide : 1 ≤ 1) m n 0 0 0
  have hfun : (fun t : ℚ ↦ paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 1 n t 0 0) =
      fun t ↦ (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 1 n).eval t := by
    ext t; exact paramApostolBernoulliCos_def _ _ _ _ _ _ _ _
  rw [hfun, iteratedDeriv_eval_polynomial] at h
  exact h

private lemma eval_split_sin_rat (m n : ℕ) :
    (Polynomial.derivative^[m]
        (paramApostolBernoulliSinPoly (1 : ℚ⟦X⟧) 1 2 1 1 n)).eval 0 =
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range (n + 1),
          (m ! : ℚ) * (n.choose r : ℚ) * ((n - r).choose m : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) (-1) 1 r 0 *
            paramApostolBernoulliSin (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (n - r - m) 0 0 1 := by
  have h := iteratedDeriv_paramApostolBernoulliSin_split (𝕜 := ℚ) (fun _ ↦ 1) 1
    (by norm_num : (2 : ℚ) ≠ 0) (by decide : 1 ≤ 1) m n 0 0 1
  have hfun : (fun t : ℚ ↦ paramApostolBernoulliSin (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 1 n t 0 1) =
      fun t ↦ (paramApostolBernoulliSinPoly (1 : ℚ⟦X⟧) 1 2 1 1 n).eval t := by
    ext t; exact paramApostolBernoulliSin_def _ _ _ _ _ _ _ _
  rw [hfun, iteratedDeriv_eval_polynomial] at h
  exact h

/-- Counterexample to literal equation (4.6) showing the omitted `m!` factor at
`m = 2, n = 3, v = 1, δ = 1, λ = 1, μ = 2`: LHS equals `2` while RHS without `m!` equals `1`. -/
theorem counterexample_eq4_6_missing_factorial :
    (Polynomial.derivative^[2]
        (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 1 3)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 4,
          ((3 : ℕ).choose r : ℚ) * ((3 - r).choose 2 : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) (-1) 1 r 0 *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (3 - r - 2) 0 0 0 := by
  rw [eval_split_cos_rat 2 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_succ,
    apostolBernoulli_zero,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    pow_one, mul_zero, zero_mul, paramApostolBernoulliCos_zero, zero_add, add_zero]
  rw [show Nat.choose 3 2 = 3 from rfl, show Nat.choose 1 2 = 0 from rfl,
    apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0)]
  norm_num

/-- Counterexample to literal equation (4.6) showing the subscript `μ` discrepancy when `-λ/μ`
is placed in the `λ`-slot at `m = 1, n = 2, v = 1, δ = 1, λ = 1, μ = 2`. -/
theorem counterexample_eq4_6_subscript_mu :
    (Polynomial.derivative^[1]
        (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 1 2)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 3,
          ((2 : ℕ).choose r : ℚ) * ((2 - r).choose 1 : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) 2 1 r 0 *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (2 - r - 1) 0 0 0 := by
  rw [eval_split_cos_rat 1 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, apostolBernoulli_zero,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + 2 ≠ 0),
    pow_one, mul_zero, zero_mul, zero_add, add_zero, paramApostolBernoulliCos_zero]
  rw [apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + 2 ≠ 0)]
  norm_num

/-- Counterexample to literal equation (4.6) when `-λ/μ` is read as the `x`-argument at
`m = 1, n = 2, v = 1, δ = 1, λ = 1, μ = 2`. -/
theorem counterexample_eq4_6_x_arg :
    (Polynomial.derivative^[1]
        (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 1 2)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 3,
          ((2 : ℕ).choose r : ℚ) * ((2 - r).choose 1 : ℚ) *
            apostolBernoulli (1 : ℚ) 2 1 r (-1 / 2) *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (2 - r - 1) 0 0 0 := by
  rw [eval_split_cos_rat 1 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, apostolBernoulli_zero,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : (1 : ℚ) + 2 ≠ 0),
    pow_one, mul_zero, zero_mul, zero_add, add_zero, paramApostolBernoulliCos_zero]
  rw [apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    apostolBernoulli_one_rat_zero (by norm_num : (1 : ℚ) + 2 ≠ 0)]
  norm_num

/-- Counterexample showing `δ ≤ v` is required in (4.6) with `ℕ`-order subtraction at
`v = 0, δ = 1, m = 1, n = 1, λ = 1, μ = 2`. -/
theorem counterexample_eq4_6_order_gt :
    (Polynomial.derivative^[1]
        (paramApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 2 0 0 1)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 2,
          ((1 : ℕ).choose r : ℚ) * ((1 - r).choose 1 : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) (-1) 1 r 0 *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 (0 - 1) (1 - r - 1) 0 0 0 := by
  rw [iterate_derivative_paramApostolBernoulliCosPoly]
  simp [Finset.sum_range_succ,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0)]

/-- Counterexample to literal equation (4.7) showing the omitted `m!` factor at
`m = 2, n = 4, v = 1, δ = 1, λ = 1, μ = 2, z = 1`: LHS equals `8` while RHS equals `4`. -/
theorem counterexample_eq4_7_missing_factorial :
    (Polynomial.derivative^[2]
        (paramApostolBernoulliSinPoly (1 : ℚ⟦X⟧) 1 2 1 1 4)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 5,
          ((4 : ℕ).choose r : ℚ) * ((4 - r).choose 2 : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) (-1) 1 r 0 *
            paramApostolBernoulliSin (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (4 - r - 2) 0 0 1 := by
  rw [eval_split_sin_rat 2 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_succ,
    apostolBernoulli_zero,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    pow_one, mul_zero, zero_mul, paramApostolBernoulliSin_one, apostolBernoulliSin_zero_order,
    sinPowerTrig_one, zero_add, add_zero]
  rw [show Nat.choose 3 2 = 3 from rfl, show Nat.choose 4 2 = 6 from rfl,
    show Nat.choose 4 3 = 4 from rfl, show Nat.choose 1 2 = 0 from rfl,
    apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0)]
  norm_num

/-- Counterexample to literal equation (4.7) showing the subscript `μ` discrepancy at
`m = 1, n = 3, v = 1, δ = 1, λ = 1, μ = 2, z = 1`. -/
theorem counterexample_eq4_7_subscript_mu :
    (Polynomial.derivative^[1]
        (paramApostolBernoulliSinPoly (1 : ℚ⟦X⟧) 1 2 1 1 3)).eval 0 ≠
      (-(2 : ℚ))⁻¹ ^ 1 *
        ∑ r ∈ Finset.range 4,
          ((3 : ℕ).choose r : ℚ) * ((3 - r).choose 1 : ℚ) *
            apostolBernoulli (-(1 : ℚ) / 2) 2 1 r 0 *
            paramApostolBernoulliSin (fun _ ↦ (1 : ℚ⟦X⟧)) 1 2 0 (3 - r - 1) 0 0 1 := by
  rw [eval_split_sin_rat 1 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, apostolBernoulli_zero,
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    constantCoeff_apostolKernel_of_add_ne_zero (by norm_num : -(1 : ℚ) / 2 + 2 ≠ 0),
    pow_one, mul_zero, zero_mul, paramApostolBernoulliSin_one, apostolBernoulliSin_zero_order,
    sinPowerTrig_one, zero_add, add_zero]
  rw [show Nat.choose 3 2 = 3 from rfl,
    apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + -1 ≠ 0),
    apostolBernoulli_one_rat_zero (by norm_num : -(1 : ℚ) / 2 + 2 ≠ 0)]
  norm_num

/-- Counterexample to literal equation (4.8) with unbound `u ≠ k` at
`v = 0, α = 0, m = 1, n = 2, x = 0, k = 1, u = 0, z = 0`. -/
theorem counterexample_eq4_8_unbound_u :
    iteratedDeriv 1 (fun t : ℝ ↦ paramApostolBernoulliCos (fun _ ↦ (1 : ℝ⟦X⟧)) 1 1 0 2 (0 + t) 0 0)
        1 ≠
      ((1 ! : ℝ) / 2 ^ 0) *
        ∑ r ∈ Finset.range 3,
          ((2 : ℕ).choose r : ℝ) * (r.choose 1 : ℝ) * apostolGenocchi 1 1 0 (r - 1) 0 *
            paramApostolBernoulliCos (fun _ ↦ (1 : ℝ⟦X⟧)) 1 1 0 (2 - r) 0 0 0 := by
  have h := iteratedDeriv_paramApostolBernoulliCos_add_genocchi (𝕜 := ℝ) (fun _ ↦ 1) 1 1 0 1 0 0
    0 0 1 2
  rw [h]
  simp [Finset.sum_range_succ, khanRaza_def, khanRazaPoly_def]

/-- Counterexample to literal equation (4.9) with unbound `u ≠ k` at
`v = 0, α = 0, m = 1, n = 3, x = 0, k = 1, u = 0, z = 1`. -/
theorem counterexample_eq4_9_unbound_u :
    iteratedDeriv 1 (fun t : ℝ ↦ paramApostolBernoulliSin (fun _ ↦ (1 : ℝ⟦X⟧)) 1 1 0 3 (0 + t) 0 1)
        1 ≠
      ((1 ! : ℝ) / 2 ^ 0) *
        ∑ r ∈ Finset.range 4,
          ((3 : ℕ).choose r : ℝ) * (r.choose 1 : ℝ) * apostolGenocchi 1 1 0 (r - 1) 0 *
            paramApostolBernoulliSin (fun _ ↦ (1 : ℝ⟦X⟧)) 1 1 0 (3 - r) 0 0 1 := by
  have h := iteratedDeriv_paramApostolBernoulliSin_add_genocchi (𝕜 := ℝ) (fun _ ↦ 1) 1 1 0 1 0 1
    0 0 1 3
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.factorial_one, Nat.cast_one,
    pow_zero, div_one, apostolGenocchi_zero_order, zero_pow (by decide : 1 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add,
    paramApostolBernoulliSin_one, apostolBernoulliSin_zero_order]
  have hS2 : ∀ t : ℝ, sinPowerTrig 2 t 1 = 2 * t := fun t ↦ by
    rw [sinPowerTrig_eq_sum]
    simp
  rw [hS2 1, hS2 0]
  norm_num

end Counterexamples

end ApostolBernoulli

end Papers.arxiv_2110_09411
