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

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Papers.arxiv_2110_09411.ApostolBernoulli

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Operators, Differential Equations, and Analytic Convergence of Apostol--Bernoulli Polynomials

This module develops the multiplicative and differential operators, operator counterexamples,
complex and real `HasSum` generating-function identities, and convergence-disk counterexamples
for the generalized and parametric Apostol--Bernoulli polynomials defined in
`ApostolBernoulli`.

## Main declarations

* `ApostolBernoulli.paramApostolBernoulliCosMulOp`: multiplicative raising operator for the
  parametric cosine Apostol--Bernoulli polynomials on the removable-singularity locus
  `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)`.
* `ApostolBernoulli.not_exists_linearMap_mulOp_cos`,
  `ApostolBernoulli.not_exists_linearMap_mulOp_sin`,
  `ApostolBernoulli.sinTrigPoly_two_cot_antideriv_ne`: counterexamples showing why no linear
  raising operator exists outside the regular cosine locus or for the sine family.
* `ApostolBernoulli.paramApostolBernoulliCosDiffOp`,
  `ApostolBernoulli.paramApostolBernoulliSinDiffOp`: unit-free operational differential equations
  for the parametric cosine and sine Apostol--Bernoulli polynomials.
* `ApostolBernoulli.apostolGenKernel`, `ApostolBernoulli.apostolRadius`,
  `ApostolBernoulli.lam_exp_add_mu_ne_zero_of_enorm_lt_apostolRadius`: analytic generating
  kernel and sharp open disk of convergence `apostolRadius lam mu`.
* `ApostolBernoulli.hasSum_apostolKernel`, `ApostolBernoulli.summable_norm_apostolKernel`,
  `ApostolBernoulli.hasSum_apostolBernoulli`, `ApostolBernoulli.hasSum_apostolBernoulliCos`,
  `ApostolBernoulli.hasSum_apostolBernoulliSin`,
  `ApostolBernoulli.hasSum_paramApostolBernoulli`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliCos`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliSin`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliCos_real`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliSin_real`: analytic `HasSum` exponential
  generating series over `ℂ` and `ℝ`.
* `ApostolBernoulli.exists_pole_within_paper_disk`,
  `ApostolBernoulli.not_summable_apostolKernel_within_paper_disk`: sharp counterexamples for the
  disk `|t + ln(lam / mu)| < 2π`.

## Source correspondence

Formalizes the analytic generating functions in Section 1 (equations (1.1), (1.4)--(1.5)) and
Section 2 (equations (2.1)--(2.3), (2.5), (2.8)--(2.9)) of Z. Özat, B. Çekim, C. Kızılateş,
and F. Qi, *Parametric kinds of generalized Apostol--Bernoulli polynomials and their properties*,
arXiv:2110.09411v2:
* Equations (1.1), (1.4)--(1.5): `ApostolBernoulli.hasSum_apostolBernoulli`,
  `ApostolBernoulli.hasSum_apostolBernoulliCos`, `ApostolBernoulli.hasSum_apostolBernoulliSin`.
* Equations (2.1)--(2.2): `ApostolBernoulli.hasSum_paramApostolBernoulliCos`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliSin`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliCos_real`,
  `ApostolBernoulli.hasSum_paramApostolBernoulliSin_real`.
* Equations (2.3), (2.5): `ApostolBernoulli.paramApostolBernoulliCosMulOp_apply_eq_succ`,
  `ApostolBernoulli.not_exists_linearMap_mulOp_cos`,
  `ApostolBernoulli.not_exists_linearMap_mulOp_sin`,
  `ApostolBernoulli.sinTrigPoly_two_cot_antideriv_ne`.
* Equations (2.8)--(2.9): `ApostolBernoulli.paramApostolBernoulliCosDiffOp_apply`,
  `ApostolBernoulli.paramApostolBernoulliSinDiffOp_apply`.

## Formalization notes

* In equation (1.1) the paper states $|t + \ln \lambda| < 2\pi$ (and in Theorem 2.1,
  $|t| < 2\pi$ when $\lambda = 1$ or $|t| < |\log \lambda|$ when $\lambda \ne 1$, without
  convergence hypotheses on $\mathcal{U}(y,t)$). In the generalized $(\lambda, \mu)$ formulation
  ($\lambda e^t + \mu$, with $\mu = -1$ recovering the paper), the denominator vanishes at
  $t = \ln(-\mu/\lambda)$ when $\lambda + \mu \ne 0$, so the true radius around $0$ is
  `apostolRadius lam mu` (e.g. for $\lambda = \mu = 1$, $t = i\pi$ is a pole with
  $|t + \ln 1| = \pi < 2\pi$, and the series diverges at $t = 4$).
* In equation (2.3), the multiplicative operator requires $v = 0$ or $\lambda + \mu = 0$ (with
  $\lambda$ a unit); when $v \ge 1$ and $\lambda + \mu$ is a unit, $P_0 = 0$ while $P_v \ne 0$,
  so no linear raising operator exists.
* In equation (2.5), the term $z \cot(z D_x)$ has a pole $1/D_x$ at $D_x = 0$, and $P_0 = 0$
  while $P_1 \ne 0$ even at $v = 0, \mathcal{U} = 1, z \ne 0$, so no linear raising operator
  exists; even substituting the zero-constant-term antiderivative fails at $n = 2$.
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace ApostolBernoulli

section OperatorsAndDiffEq

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Multiplicative raising operator for `ApostolBernoulli.paramApostolBernoulliCosPoly` on the
regular locus `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
noncomputable def paramApostolBernoulliCosMulOp (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X +
    PowerSeries.derivAction
      (d⁄dX U * Ring.inverse U +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliCosMulOp`. -/
theorem paramApostolBernoulliCosMulOp_def (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    paramApostolBernoulliCosMulOp U lam mu z v =
      LinearMap.mulLeft R Polynomial.X +
        PowerSeries.derivAction
          (d⁄dX U * Ring.inverse U +
            d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
            PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R)) :=
  rfl

omit [Algebra ℚ R] in
private theorem constantCoeff_rescale_eq (a : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem derivative_cosKernel_mul_inv {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) :
    d⁄dX (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) *
        Ring.inverse (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) =
      d⁄dX U * Ring.inverse U +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R) := by
  set K := apostolKernel R lam mu ^ v
  set C_z := PowerSeries.rescale z (PowerSeries.cos R)
  have hK : IsUnit K :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_apostolKernel_pow hv)
  have hUu : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr hU
  have hCz : IsUnit C_z := PowerSeries.isUnit_cos.map (PowerSeries.rescale z)
  have hF : IsUnit (K * U * C_z) := (hK.mul hUu).mul hCz
  refine hF.mul_right_cancel ?_
  rw [mul_assoc, Ring.inverse_mul_cancel _ hF, mul_one, Derivation.leibniz, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hcos : d⁄dX C_z = -(PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R) *
      C_z) := by
    dsimp [C_z]
    rw [PowerSeries.derivative_rescale_cos, ← PowerSeries.rescale_cos_mul_rescale_tanSeries z]
    ring
  rw [hcos]
  have h1 : (d⁄dX U * Ring.inverse U) * (K * U * C_z) = K * d⁄dX U * C_z := by
    calc
      (d⁄dX U * Ring.inverse U) * (K * U * C_z)
        = K * (d⁄dX U * (Ring.inverse U * U)) * C_z := by ring
      _ = K * d⁄dX U * C_z := by rw [Ring.inverse_mul_cancel _ hUu, mul_one]
  have h2 : (d⁄dX K * Ring.inverse K) * (K * U * C_z) = d⁄dX K * U * C_z := by
    calc
      (d⁄dX K * Ring.inverse K) * (K * U * C_z)
        = (d⁄dX K * (Ring.inverse K * K)) * U * C_z := by ring
      _ = d⁄dX K * U * C_z := by rw [Ring.inverse_mul_cancel _ hK, mul_one]
  rw [sub_mul, add_mul, h1, h2]
  ring

/-- Multiplicative quasi-monomiality for `ApostolBernoulli.paramApostolBernoulliCosPoly` under
`IsUnit (constantCoeff U)` and `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
theorem paramApostolBernoulliCosMulOp_apply_eq_succ {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (n : ℕ) :
    paramApostolBernoulliCosMulOp U lam mu z v (paramApostolBernoulliCosPoly U lam mu z v n) =
      paramApostolBernoulliCosPoly U lam mu z v (n + 1) := by
  have hFc : IsUnit (PowerSeries.constantCoeff
      (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R))) := by
    rw [map_mul, map_mul, constantCoeff_rescale_eq, PowerSeries.constantCoeff_cos, mul_one]
    exact (isUnit_constantCoeff_apostolKernel_pow hv).mul hU
  rw [paramApostolBernoulliCosMulOp_def, LinearMap.add_apply, LinearMap.mulLeft_apply,
    ← derivative_cosKernel_mul_inv hU hv z, paramApostolBernoulliCosPoly_def,
    PowerSeries.derivAction_mulOp_X_pow hFc n, ← paramApostolBernoulliCosPoly_def]

/-- Monomiality eigenvalue relation `\hat{M}(\hat{P}(P_n)) = n • P_n` for
`paramApostolBernoulliCosPoly` on the regular locus. -/
theorem paramApostolBernoulliCosMulOp_khanRazaDerivOp_apply {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (n : ℕ) :
    paramApostolBernoulliCosMulOp U lam mu z v
        (khanRazaDerivOp R (paramApostolBernoulliCosPoly U lam mu z v n)) =
      (n : R) • paramApostolBernoulliCosPoly U lam mu z v n := by
  rw [khanRazaDerivOp_paramApostolBernoulliCosPoly]
  cases n with
  | zero => simp
  | succ m =>
    rw [map_smul, Nat.add_one_sub_one, paramApostolBernoulliCosMulOp_apply_eq_succ hU hv z m]

omit [Algebra ℚ R] in
private theorem derivAction_X_pow_mul (G : R⟦X⟧) (v k : ℕ) :
    PowerSeries.derivAction (PowerSeries.X ^ v * G) (Polynomial.X ^ k) =
      PowerSeries.derivAction G (Polynomial.derivative^[v] (Polynomial.X ^ k)) := by
  rw [mul_comm, PowerSeries.derivAction_mul, PowerSeries.derivAction_pow]
  congr 1
  induction v with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, PowerSeries.derivAction_X]

/-- When `lam + mu ≠ 0` and `k < v`, `paramApostolBernoulliCosPoly U lam mu z v k = 0`. -/
theorem paramApostolBernoulliCosPoly_eq_zero_of_lt (U : R⟦X⟧) {lam mu : R}
    (h : lam + mu ≠ 0) (z : R) {v k : ℕ} (hk : k < v) :
    paramApostolBernoulliCosPoly U lam mu z v k = 0 := by
  set G :=
    Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) ^ v * U *
      PowerSeries.rescale z (PowerSeries.cos R)
  have hF : apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R) =
      PowerSeries.X ^ v * G := by
    rw [apostolKernel_of_add_ne_zero h, mul_pow]
    dsimp [G]
    ring
  rw [paramApostolBernoulliCosPoly_def, hF, derivAction_X_pow_mul]
  rw [Polynomial.iterate_derivative_eq_zero ((Polynomial.natDegree_X_pow_le k).trans_lt hk),
    map_zero]

/-- Explicit value at `lam = 1, mu = 1, U = 1, v = 1, n = 1`:
`paramApostolBernoulliCosPoly 1 1 1 z 1 1 = Polynomial.C (algebraMap ℚ R (1 / 2))`. -/
theorem paramApostolBernoulliCosPoly_one_one_one (z : R) :
    paramApostolBernoulliCosPoly (1 : R⟦X⟧) 1 1 z 1 1 =
      Polynomial.C (algebraMap ℚ R (1 / 2)) := by
  have h2 : IsUnit ((1 : R) + 1) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr two_ne_zero
    simpa [map_ofNat, ← one_add_one_eq_two] using hq.map (algebraMap ℚ R)
  by_cases hne : (1 : R) + 1 = 0
  · have hsub : Subsingleton R := by
      rcases h2 with ⟨u, hu⟩
      refine subsingleton_of_zero_eq_one ?_
      calc
        (0 : R) = (u⁻¹ : Rˣ) * 0 := (mul_zero _).symm
        _ = (u⁻¹ : Rˣ) * (u : R) := by rw [hne] at hu; rw [hu]
        _ = 1 := by simp
    exact Subsingleton.elim _ _
  · have hD : IsUnit (PowerSeries.C (1 : R) * PowerSeries.exp R + PowerSeries.C 1) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using h2)
    have hinv : PowerSeries.constantCoeff
        (Ring.inverse (PowerSeries.C (1 : R) * PowerSeries.exp R + PowerSeries.C 1)) =
        algebraMap ℚ R (1 / 2) := by
      have hmul := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hD)
      simp only [map_mul, map_add, PowerSeries.constantCoeff_exp, mul_one, map_one] at hmul
      have hhalf : algebraMap ℚ R (1 / 2) * (1 + 1 : R) = 1 := by
        have h12 : (1 + 1 : R) = algebraMap ℚ R (2 : ℚ) := by simp [← one_add_one_eq_two]
        rw [h12, ← map_mul]
        norm_num
      have h2mul := congrArg (algebraMap ℚ R (1 / 2) * ·) hmul
      rwa [← mul_assoc, hhalf, one_mul, mul_one] at h2mul
    have hF : apostolKernel R 1 1 ^ 1 * 1 * PowerSeries.rescale z (PowerSeries.cos R) =
        PowerSeries.X ^ 1 *
          (Ring.inverse (PowerSeries.C (1 : R) * PowerSeries.exp R + PowerSeries.C 1) *
            PowerSeries.rescale z (PowerSeries.cos R)) := by
      rw [pow_one, pow_one, mul_one, apostolKernel_of_add_ne_zero hne, mul_assoc]
    rw [paramApostolBernoulliCosPoly_def, hF, derivAction_X_pow_mul, pow_one,
      Function.iterate_one, Polynomial.derivative_X, PowerSeries.derivAction_apply]
    simp only [Polynomial.natDegree_one, zero_add, Finset.sum_range_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_rescale_eq,
      PowerSeries.constantCoeff_cos, mul_one, Polynomial.smul_eq_C_mul,
      Function.iterate_zero, id_eq, hinv]

/-- Counterexample to the cosine multiplicative operator when `IsUnit (lam + mu)` and `1 ≤ v`:
over any nontrivial `ℚ`-algebra `R`, no linear operator `M : R[X] →ₗ[R] R[X]` can satisfy
`M (P_n) = P_{n+1}` for all `n`. -/
theorem not_exists_linearMap_mulOp_cos [Nontrivial R] (U : R⟦X⟧)
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R} (hadd : IsUnit (lam + mu))
    (z : R) {v : ℕ} (hv : 1 ≤ v) :
    ¬ ∃ M : R[X] →ₗ[R] R[X],
      ∀ n : ℕ, M (paramApostolBernoulliCosPoly U lam mu z v n) =
        paramApostolBernoulliCosPoly U lam mu z v (n + 1) := by
  have hne : lam + mu ≠ 0 := hadd.ne_zero
  have hP0 : paramApostolBernoulliCosPoly U lam mu z v 0 = 0 :=
    paramApostolBernoulliCosPoly_eq_zero_of_lt U hne z hv
  set G :=
    Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) ^ v * U *
      PowerSeries.rescale z (PowerSeries.cos R)
  have hF : apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R) =
      PowerSeries.X ^ v * G := by
    rw [apostolKernel_of_add_ne_zero hne, mul_pow]
    dsimp [G]
    ring
  have hderiv_self : Polynomial.derivative^[v] (Polynomial.X ^ v : R[X]) =
      Polynomial.C (v ! : R) := by
    rw [Polynomial.iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self, Nat.sub_self,
      pow_zero, Polynomial.smul_eq_C_mul, mul_one, Polynomial.C_eq_natCast]
  have hPv : paramApostolBernoulliCosPoly U lam mu z v v =
      Polynomial.C (PowerSeries.constantCoeff G * (v ! : R)) := by
    rw [paramApostolBernoulliCosPoly_def, hF, derivAction_X_pow_mul, hderiv_self,
      ← mul_one (Polynomial.C _), ← Polynomial.smul_eq_C_mul, map_smul,
      PowerSeries.derivAction_apply]
    simp only [Polynomial.natDegree_one, zero_add, Finset.sum_range_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.smul_eq_C_mul,
      Function.iterate_zero, id_eq, one_mul, Polynomial.C_mul, mul_comm]
  have hD : IsUnit (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hadd)
  have hGunit : IsUnit (PowerSeries.constantCoeff G) := by
    have hinv := hD.ringInverse.map PowerSeries.constantCoeff
    rw [map_mul, map_mul, map_pow, constantCoeff_rescale_eq, PowerSeries.constantCoeff_cos,
      mul_one]
    exact (hinv.pow v).mul hU
  have hfacUnit : IsUnit (v ! : R) := by
    have hq : IsUnit (v ! : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa using hq.map (algebraMap ℚ R)
  have hPv_ne : paramApostolBernoulliCosPoly U lam mu z v v ≠ 0 := by
    rw [hPv]
    intro h0
    have hc : PowerSeries.constantCoeff G * (v ! : R) = 0 := by
      simpa using congrArg (fun p : R[X] ↦ p.coeff 0) h0
    exact (hGunit.mul hfacUnit).ne_zero hc
  rintro ⟨M, hM⟩
  have hiter : ∀ k : ℕ, M^[k] (paramApostolBernoulliCosPoly U lam mu z v 0) =
      paramApostolBernoulliCosPoly U lam mu z v k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hM m]
  have hzero : ∀ k : ℕ, M^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  exact hPv_ne (by rw [← hiter v, hP0, hzero v])

/-- Counterexample to the sine multiplicative operator even at `v = 0, U = 1, z = 1`:
`P_0 = 0` while `P_1 = 1 ≠ 0`, so no linear operator `M : R[X] →ₗ[R] R[X]` can satisfy
`M (P_0) = P_1`. -/
theorem not_exists_linearMap_mulOp_sin [Nontrivial R] (lam mu : R) :
    ¬ ∃ M : R[X] →ₗ[R] R[X],
      M (paramApostolBernoulliSinPoly (1 : R⟦X⟧) lam mu 1 0 0) =
        paramApostolBernoulliSinPoly (1 : R⟦X⟧) lam mu 1 0 1 := by
  rintro ⟨M, hM⟩
  have h0 : paramApostolBernoulliSinPoly (1 : R⟦X⟧) lam mu 1 0 0 = 0 := by simp
  have h1 : paramApostolBernoulliSinPoly (1 : R⟦X⟧) lam mu 1 0 1 = 1 := by
    rw [paramApostolBernoulliSinPoly_one, apostolBernoulliSinPoly_zero_order, sinTrigPoly_one,
      Polynomial.C_1]
  rw [h0, h1, map_zero] at hM
  exact zero_ne_one hM

private theorem coeff_zCotMulSeries_rat_two :
    PowerSeries.coeff 0 (PowerSeries.zCotMulSeries ℚ 1) = 1 ∧
      PowerSeries.coeff 1 (PowerSeries.zCotMulSeries ℚ 1) = 0 ∧
      PowerSeries.coeff 2 (PowerSeries.zCotMulSeries ℚ 1) = -1 / 3 := by
  set c := PowerSeries.zCotMulSeries ℚ 1
  have hmul : PowerSeries.rescale (1 : ℚ) (PowerSeries.sincSeries ℚ) * c =
      PowerSeries.rescale (1 : ℚ) (PowerSeries.cos ℚ) := by
    dsimp [c]
    rw [PowerSeries.zCotMulSeries_def, mul_left_comm,
      Ring.mul_inverse_cancel _ (PowerSeries.isUnit_sincSeries.map _), mul_one]
  simp only [PowerSeries.rescale_one, RingHom.id_apply] at hmul
  have hc0 : PowerSeries.coeff 0 c = 1 := by
    simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff 0) hmul
  have hc1 : PowerSeries.coeff 1 c = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    simpa [PowerSeries.coeff_sincSeries, PowerSeries.coeff_cos, hc0] using h1
  have hc2 : PowerSeries.coeff 2 c = -1 / 3 := by
    have h2 := congrArg (PowerSeries.coeff 2) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at h2
    simp only [Nat.reduceSub, PowerSeries.coeff_sincSeries, Even.zero, Nat.reduceDiv, zero_add,
      Nat.even_iff, Nat.reduceMod, pow_one, PowerSeries.coeff_cos, Algebra.algebraMap_self,
      RingHom.id_apply] at h2
    norm_num [hc0] at h2
    linarith
  exact ⟨hc0, hc1, hc2⟩

/-- Explicit failure of the naive cotangent operator on `sinTrigPoly 2 1` over `ℚ` when `1/D_x`
is interpreted as the zero-constant-term antiderivative `q` (`q' = S_2(X, 1)`, `q(0) = 0`):
the left-hand side evaluates at `0` to `-2/3` whereas `S_3(X, 1)` evaluates at `0` to `-1`. -/
theorem sinTrigPoly_two_cot_antideriv_ne (q : ℚ[X])
    (hq_deriv : Polynomial.derivative q = sinTrigPoly 2 1) (hq_zero : q.eval 0 = 0) :
    Polynomial.X * sinTrigPoly 2 1 +
        PowerSeries.derivAction (PowerSeries.zCotMulSeries ℚ 1) q ≠
      sinTrigPoly 3 1 := by
  have hS2 : sinTrigPoly 2 (1 : ℚ) = 2 * Polynomial.X := by
    have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree + 1 ≤ 3 :=
      Nat.add_le_add_right (Polynomial.natDegree_X_pow_le 2) 1
    rw [sinTrigPoly_def, PowerSeries.derivAction_eq_sum_range _ _ hdeg, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [PowerSeries.coeff_sin]
    ring
  have hS3 : sinTrigPoly 3 (1 : ℚ) = 3 * Polynomial.X ^ 2 - 1 := by
    have hdeg : (Polynomial.X ^ 3 : ℚ[X]).natDegree + 1 ≤ 4 :=
      Nat.add_le_add_right (Polynomial.natDegree_X_pow_le 3) 1
    rw [sinTrigPoly_def, PowerSeries.derivAction_eq_sum_range _ _ hdeg, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.coeff_sin, Even.zero,
      ↓reduceIte, Function.iterate_zero, id_eq, zero_smul, Nat.not_even_one,
      Algebra.algebraMap_self, Nat.reduceDiv, pow_zero, Nat.factorial_one, Nat.cast_one, ne_eq,
      one_ne_zero, not_false_eq_true, div_self, eq_ratCast, Rat.cast_one,
      Polynomial.derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one, one_smul, zero_add,
      even_two, Function.iterate_succ, Function.comp_apply, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_one, add_zero, zero_mul, pow_one, map_div₀,
      Rat.cast_neg, map_natCast, Polynomial.derivative_X, mul_one, ite_smul,
      Polynomial.smul_eq_C_mul]
    rw [ite_eq_right (by decide : ¬Even 3)]
    norm_num [Nat.factorial_succ]
    have hrat : Polynomial.C (1 / 6 : ℚ) * 6 = 1 := by
      rw [← Polynomial.C_ofNat, ← map_mul]
      norm_num
    rw [Polynomial.C_ofNat]
    linear_combination -hrat
  have hq_eq : q = Polynomial.X ^ 2 := by
    have hdiff : Polynomial.derivative (q - Polynomial.X ^ 2) = 0 := by
      rw [Polynomial.derivative_sub, hq_deriv, hS2, Polynomial.derivative_X_pow]
      simp [← Polynomial.C_ofNat]
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hdiff)
    have hev : (q - Polynomial.X ^ 2).eval 0 = 0 := by simp [hq_zero]
    rw [hC, Polynomial.eval_C] at hev
    rw [hev, Polynomial.C_0] at hC
    exact sub_eq_zero.mp hC
  intro heq
  have hev := congrArg (Polynomial.eval (0 : ℚ)) heq
  have hdeg2 : (Polynomial.X ^ 2 : ℚ[X]).natDegree + 1 ≤ 3 :=
    Nat.add_le_add_right (Polynomial.natDegree_X_pow_le 2) 1
  rw [hq_eq, hS2, hS3, PowerSeries.derivAction_eq_sum_range _ _ hdeg2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hev
  rcases coeff_zCotMulSeries_rat_two with ⟨hc0, hc1, hc2⟩
  simp [hc0, hc1, hc2] at hev
  norm_num at hev

/-- Differential operator for `ApostolBernoulli.paramApostolBernoulliCosPoly` (no `1/D_x`
singularity). -/
noncomputable def paramApostolBernoulliCosDiffOp (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (d⁄dX U * Ring.inverse U * PowerSeries.X +
        v • apostolLogDerivSeries R lam mu -
        PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliCosDiffOp`. -/
theorem paramApostolBernoulliCosDiffOp_def (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    paramApostolBernoulliCosDiffOp U lam mu z v =
      LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
        PowerSeries.derivAction
          (d⁄dX U * Ring.inverse U * PowerSeries.X +
            v • apostolLogDerivSeries R lam mu -
            PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R)) :=
  rfl

/-- Differential operator for `ApostolBernoulli.paramApostolBernoulliSinPoly` (valid for all `z`,
`v`, and regular `lam, mu`). -/
noncomputable def paramApostolBernoulliSinDiffOp (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (d⁄dX U * Ring.inverse U * PowerSeries.X +
        v • apostolLogDerivSeries R lam mu +
        PowerSeries.zCotMulSeries R z)

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliSinDiffOp`. -/
theorem paramApostolBernoulliSinDiffOp_def (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    paramApostolBernoulliSinDiffOp U lam mu z v =
      LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
        PowerSeries.derivAction
          (d⁄dX U * Ring.inverse U * PowerSeries.X +
            v • apostolLogDerivSeries R lam mu +
            PowerSeries.zCotMulSeries R z) :=
  rfl

private theorem X_mul_derivative_apostol_prod {U T Q_T : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v : ℕ)
    (hT : PowerSeries.X * d⁄dX T = Q_T * T) :
    PowerSeries.X * d⁄dX (apostolKernel R lam mu ^ v * U * T) =
      (d⁄dX U * Ring.inverse U * PowerSeries.X + v • apostolLogDerivSeries R lam mu + Q_T) *
        (apostolKernel R lam mu ^ v * U * T) := by
  have hUu : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr hU
  set K := apostolKernel R lam mu ^ v
  have hderiv : d⁄dX (K * U * T) =
      (d⁄dX K * U * T) + (K * d⁄dX U * T) + (K * U * d⁄dX T) := by
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hderiv, mul_add, mul_add]
  have h1 : PowerSeries.X * (d⁄dX K * U * T) =
      (v • apostolLogDerivSeries R lam mu) * (K * U * T) := by
    calc
      PowerSeries.X * (d⁄dX K * U * T) = (PowerSeries.X * d⁄dX K) * U * T := by ring
      _ = (v • apostolLogDerivSeries R lam mu) * (K * U * T) := by
          rw [X_mul_derivative_apostolKernel_pow hlam v]; ring
  have h2 : PowerSeries.X * (K * d⁄dX U * T) =
      (d⁄dX U * Ring.inverse U * PowerSeries.X) * (K * U * T) := by
    calc
      PowerSeries.X * (K * d⁄dX U * T)
        = PowerSeries.X * K * (d⁄dX U * (Ring.inverse U * U)) * T := by
          rw [Ring.inverse_mul_cancel _ hUu, mul_one]; ring
      _ = (d⁄dX U * Ring.inverse U * PowerSeries.X) * (K * U * T) := by ring
  have h3 : PowerSeries.X * (K * U * d⁄dX T) = Q_T * (K * U * T) := by
    calc
      PowerSeries.X * (K * U * d⁄dX T) = K * U * (PowerSeries.X * d⁄dX T) := by ring
      _ = Q_T * (K * U * T) := by rw [hT]; ring
  rw [h1, h2, h3]
  ring

/-- Operational differential equation for `ApostolBernoulli.paramApostolBernoulliCosPoly`, valid
for all `v : ℕ`, `z : R`, `IsUnit (constantCoeff U)`, and
`IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
theorem paramApostolBernoulliCosDiffOp_apply {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    paramApostolBernoulliCosDiffOp U lam mu z v (paramApostolBernoulliCosPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliCosPoly U lam mu z v n := by
  have hQ := X_mul_derivative_apostol_prod hU hlam v (PowerSeries.X_mul_derivative_rescale_cos z)
  have hQ' : PowerSeries.X *
        d⁄dX (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) =
      (d⁄dX U * Ring.inverse U * PowerSeries.X + v • apostolLogDerivSeries R lam mu -
          PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R)) *
        (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) := by
    simpa [sub_eq_add_neg] using hQ
  have hde := PowerSeries.derivAction_diffEq_X_pow hQ' n
  rw [paramApostolBernoulliCosDiffOp_def, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, paramApostolBernoulliCosPoly_def]
  exact sub_eq_zero.mp hde

/-- Operational differential equation for `ApostolBernoulli.paramApostolBernoulliSinPoly`, valid
for all `v : ℕ`, `z : R`, `IsUnit (constantCoeff U)`, and
`IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
theorem paramApostolBernoulliSinDiffOp_apply {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    paramApostolBernoulliSinDiffOp U lam mu z v (paramApostolBernoulliSinPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliSinPoly U lam mu z v n := by
  have hQ := X_mul_derivative_apostol_prod hU hlam v (PowerSeries.X_mul_derivative_rescale_sin z)
  have hde := PowerSeries.derivAction_diffEq_X_pow hQ n
  rw [paramApostolBernoulliSinDiffOp_def, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, paramApostolBernoulliSinPoly_def]
  exact sub_eq_zero.mp hde

end OperatorsAndDiffEq

section AnalyticConvergence

open Complex Real Topology
open scoped NNReal

/-- Analytic generating kernel `t / (lam * exp t + mu)` over `ℂ`, extended by
`lam⁻¹ * Bernoulli.bernoulliGenKernel 0 t` when `lam + mu = 0 ∧ lam ≠ 0`. -/
noncomputable def apostolGenKernel (lam mu t : ℂ) : ℂ :=
  if lam + mu = 0 ∧ lam ≠ 0 then
    lam⁻¹ * Bernoulli.bernoulliGenKernel 0 t
  else
    t / (lam * Complex.exp t + mu)

/-- Definitional expansion of `ApostolBernoulli.apostolGenKernel`. -/
theorem apostolGenKernel_def (lam mu t : ℂ) :
    apostolGenKernel lam mu t =
      if lam + mu = 0 ∧ lam ≠ 0 then
        lam⁻¹ * Bernoulli.bernoulliGenKernel 0 t
      else
        t / (lam * Complex.exp t + mu) :=
  rfl

/-- Value of `ApostolBernoulli.apostolGenKernel` at `t = 0`. -/
@[simp, grind =]
theorem apostolGenKernel_zero (lam mu : ℂ) :
    apostolGenKernel lam mu 0 = if lam + mu = 0 ∧ lam ≠ 0 then lam⁻¹ else 0 := by
  by_cases h : lam + mu = 0 ∧ lam ≠ 0
  · simp [apostolGenKernel_def, h]
  · simp [apostolGenKernel_def, h]

/-- Explicit branch of `ApostolBernoulli.apostolGenKernel` when `lam + mu = 0` and `lam ≠ 0`. -/
theorem apostolGenKernel_of_add_eq_zero {lam mu : ℂ} (h0 : lam + mu = 0) (hlam : lam ≠ 0) (t : ℂ) :
    apostolGenKernel lam mu t = lam⁻¹ * Bernoulli.bernoulliGenKernel 0 t := by
  simp [apostolGenKernel_def, h0, hlam]

/-- Explicit branch of `ApostolBernoulli.apostolGenKernel` when `lam + mu ≠ 0`. -/
theorem apostolGenKernel_of_add_ne_zero {lam mu : ℂ} (h : lam + mu ≠ 0) (t : ℂ) :
    apostolGenKernel lam mu t = t / (lam * Complex.exp t + mu) := by
  simp [apostolGenKernel_def, h]

/-- Exact open radius of convergence around `0` for `apostolKernel ℂ lam mu`. -/
noncomputable def apostolRadius (lam mu : ℂ) : ENNReal :=
  if lam = 0 ∨ mu = 0 then ⊤
  else if lam + mu = 0 then ENNReal.ofReal (2 * Real.pi)
  else ENNReal.ofReal ‖Complex.log (-mu / lam)‖

/-- Definitional expansion of `ApostolBernoulli.apostolRadius`. -/
theorem apostolRadius_def (lam mu : ℂ) :
    apostolRadius lam mu =
      if lam = 0 ∨ mu = 0 then ⊤
      else if lam + mu = 0 then ENNReal.ofReal (2 * Real.pi)
      else ENNReal.ofReal ‖Complex.log (-mu / lam)‖ :=
  rfl

/-- `ApostolBernoulli.apostolRadius` is strictly positive for all `lam, mu : ℂ`. -/
theorem apostolRadius_pos (lam mu : ℂ) : 0 < apostolRadius lam mu := by
  rw [apostolRadius_def]
  split_ifs with h0 hsum
  · simp
  · exact ENNReal.ofReal_pos.mpr Real.two_pi_pos
  · push Not at h0
    refine ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ?_)
    intro hlog
    have hw : -mu / lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0.2) h0.1
    have hexp := congrArg Complex.exp hlog
    rw [Complex.exp_log hw, Complex.exp_zero] at hexp
    have hmul : -mu = lam := (div_eq_one_iff_eq h0.1).mp hexp
    exact hsum (by rw [← hmul, neg_add_cancel])

private theorem norm_log_le_norm_log_add_two_pi_mul_I (w : ℂ) (k : ℤ) :
    ‖Complex.log w‖ ≤ ‖Complex.log w + (k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
  have him_lt : -Real.pi < (Complex.log w).im := by
    rw [Complex.log_im]
    exact Complex.neg_pi_lt_arg w
  have him_le : (Complex.log w).im ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.arg_le_pi w
  have him_abs : |(Complex.log w).im| ≤ Real.pi := abs_le.mpr ⟨him_lt.le, him_le⟩
  have hre_eq : (Complex.log w + (k : ℂ) * (2 * Real.pi * Complex.I)).re = (Complex.log w).re := by
    simp
  have him_eq : (Complex.log w + (k : ℂ) * (2 * Real.pi * Complex.I)).im =
      (Complex.log w).im + (k : ℝ) * (2 * Real.pi) := by
    simp
  have him_sq : (Complex.log w).im ^ 2 ≤
      ((Complex.log w).im + (k : ℝ) * (2 * Real.pi)) ^ 2 := by
    rw [← sq_abs (Complex.log w).im, ← sq_abs ((Complex.log w).im + (k : ℝ) * (2 * Real.pi))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have hle : (Complex.log w).im + (k : ℝ) * (2 * Real.pi) ≤ -Real.pi := by
        nlinarith [Real.pi_pos]
      have hneg : Real.pi ≤ -((Complex.log w).im + (k : ℝ) * (2 * Real.pi)) := by linarith
      exact him_abs.trans (hneg.trans (neg_le_abs _))
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
      have hge : Real.pi ≤ (Complex.log w).im + (k : ℝ) * (2 * Real.pi) := by
        nlinarith [Real.pi_pos]
      exact him_abs.trans (hge.trans (le_abs_self _))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, hre_eq, him_eq]
  nlinarith [him_sq]

/-- When `lam + mu ≠ 0`, `lam * Complex.exp t + mu` never vanishes on the open disk
`‖t‖ₑ < apostolRadius lam mu`. -/
theorem lam_exp_add_mu_ne_zero_of_enorm_lt_apostolRadius {lam mu t : ℂ}
    (hsum : lam + mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) :
    lam * Complex.exp t + mu ≠ 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using hsum
  · by_cases hmu : mu = 0
    · subst hmu; simpa using mul_ne_zero hlam (Complex.exp_ne_zero t)
    · have hrad : apostolRadius lam mu = ENNReal.ofReal ‖Complex.log (-mu / lam)‖ := by
        simp [apostolRadius_def, hlam, hmu, hsum]
      have hlog_pos : 0 < ‖Complex.log (-mu / lam)‖ := by
        refine norm_pos_iff.mpr fun hlog ↦ ?_
        have hw : -mu / lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hmu) hlam
        have hexp := congrArg Complex.exp hlog
        rw [Complex.exp_log hw, Complex.exp_zero] at hexp
        have hmul : -mu = lam := (div_eq_one_iff_eq hlam).mp hexp
        exact hsum (by rw [← hmul, neg_add_cancel])
      rw [hrad] at ht
      have ht_real : ‖t‖ < ‖Complex.log (-mu / lam)‖ := by
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff hlog_pos] at ht
        exact ht
      intro hz
      have hw_eq : Complex.exp t = -mu / lam := by
        rw [eq_div_iff hlam]
        linear_combination hz
      have hw_ne : -mu / lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hmu) hlam
      rw [← Complex.exp_log hw_ne, Complex.exp_eq_exp_iff_exists_int] at hw_eq
      rcases hw_eq with ⟨k, rfl⟩
      exact not_le_of_gt ht_real (norm_log_le_norm_log_add_two_pi_mul_I (-mu / lam) k)

private theorem iteratedDeriv_lam_exp_add_mu_zero (lam mu : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ lam * Complex.exp z + mu) 0 =
      (m ! : ℂ) *
        PowerSeries.coeff m (PowerSeries.C lam * PowerSeries.exp ℂ + PowerSeries.C mu) := by
  cases m with
  | zero => simp
  | succ k =>
    have hd : deriv (fun z : ℂ ↦ lam * Complex.exp z + mu) = fun z : ℂ ↦ lam * Complex.exp z := by
      ext z
      exact (((Complex.hasDerivAt_exp z).const_mul lam).add_const mu).deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Complex.iter_deriv_exp, Complex.exp_zero, mul_one, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_exp, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), add_zero]
    have hfac : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    field_simp

private theorem iteratedDeriv_apostolGenKernel_eq_coeff {lam mu : ℂ} (hsum : lam + mu ≠ 0)
    (n : ℕ) :
    iteratedDeriv n (apostolGenKernel lam mu) 0 / (n ! : ℂ) =
      PowerSeries.coeff n (apostolKernel ℂ lam mu) := by
  set f := apostolGenKernel lam mu
  set g : ℂ → ℂ := fun z ↦ lam * Complex.exp z + mu
  have hmem : {z : ℂ | ‖z‖ₑ < apostolRadius lam mu} ∈ 𝓝 (0 : ℂ) :=
    IsOpen.mem_nhds (isOpen_lt continuous_eNorm continuous_const)
      (by rw [Set.mem_ofPred_eq, eNorm_zero]; exact apostolRadius_pos lam mu)
  have hf_eq : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z / g z :=
    Filter.eventually_of_mem hmem fun z _ ↦ apostolGenKernel_of_add_ne_zero hsum z
  have hg_an : AnalyticAt ℂ g 0 :=
    ((Complex.differentiable_exp.const_mul lam).add_const
      mu).differentiableOn.analyticOnNhd isOpen_univ 0 trivial
  have hf_an : AnalyticAt ℂ f 0 :=
    (analyticAt_id.div hg_an (by simpa [g] using hsum)).congr hf_eq.symm
  have hmul_ev : f * g =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [hmem] with z hz
    change apostolGenKernel lam mu z * g z = z
    rw [apostolGenKernel_of_add_ne_zero hsum z]
    exact div_mul_cancel₀ z (lam_exp_add_mu_ne_zero_of_enorm_lt_apostolRadius hsum hz)
  have hKD : apostolKernel ℂ lam mu * (PowerSeries.C lam * PowerSeries.exp ℂ + PowerSeries.C mu) =
      PowerSeries.X := apostolKernel_mul_denom (Or.inl (isUnit_iff_ne_zero.mpr hsum))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hider := hmul_ev.iteratedDeriv_eq n
    rw [iteratedDeriv_mul (hf_an.contDiffAt.of_le le_top) (hg_an.contDiffAt.of_le le_top),
      iteratedDeriv_id] at hider
    have hLHS_id : (if n = 0 then (0 : ℂ) else if n = 1 then 1 else 0) =
        (n ! : ℂ) * PowerSeries.coeff n (PowerSeries.X : ℂ⟦X⟧) := by
      rcases n with _ | _ | k <;> simp [PowerSeries.coeff_X]
    rw [hLHS_id] at hider
    have hK_mul := congrArg (PowerSeries.coeff n) hKD
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hK_mul
    have hsum_eq : (∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i f 0 / (i ! : ℂ)) *
          PowerSeries.coeff (n - i) (PowerSeries.C lam * PowerSeries.exp ℂ + PowerSeries.C mu)) =
        PowerSeries.coeff n (PowerSeries.X : ℂ⟦X⟧) := by
      have hfac_n : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hdiv := congrArg (· / (n ! : ℂ)) hider
      rw [mul_div_cancel_left₀ _ hfac_n, Finset.sum_div] at hdiv
      rw [← hdiv]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedDeriv_lam_exp_add_mu_zero]
      have hchoose : (n.choose i : ℂ) * (i ! : ℂ) * ((n - i)! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
      have hfi : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfni : ((n - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      field_simp
      rw [← hchoose]
      ring
    rw [← hK_mul, Finset.sum_range_succ, Finset.sum_range_succ] at hsum_eq
    have hprev : (∑ i ∈ Finset.range n,
        (iteratedDeriv i f 0 / (i ! : ℂ)) *
          PowerSeries.coeff (n - i) (PowerSeries.C lam * PowerSeries.exp ℂ + PowerSeries.C mu)) =
        ∑ i ∈ Finset.range n,
          PowerSeries.coeff i (apostolKernel ℂ lam mu) *
            PowerSeries.coeff (n - i)
              (PowerSeries.C lam * PowerSeries.exp ℂ + PowerSeries.C mu) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hprev] at hsum_eq
    have htail := add_left_cancel hsum_eq
    simp only [Nat.sub_self, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
      PowerSeries.coeff_C, ite_true, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
      mul_one] at htail
    exact mul_right_cancel₀ hsum htail

private theorem hasSum_and_summable_norm_apostolKernel {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) :
    HasSum (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n)
        (apostolGenKernel lam mu t) ∧
      Summable (fun n ↦ ‖PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n‖) := by
  by_cases hsum : lam + mu = 0
  · have hlam0 : lam ≠ 0 := fun h0 ↦ hlam.elim (· h0) (fun hm ↦ hm (by simpa [h0] using hsum))
    have hmu0 : mu ≠ 0 := fun h0 ↦ hlam0 (by simpa [h0] using hsum)
    have hrad : apostolRadius lam mu = ENNReal.ofReal (2 * Real.pi) := by
      simp [apostolRadius_def, hlam0, hmu0, hsum]
    rw [hrad] at ht
    have ht_real : ‖t‖ < 2 * Real.pi := by
      rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff Real.two_pi_pos] at ht
    have hterm : ∀ n : ℕ, PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n =
        lam⁻¹ * (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) * t ^ n / (n ! : ℂ)) := by
      intro n
      rw [apostolKernel_of_add_eq_zero hsum, PowerSeries.coeff_C_mul, Ring.inverse_eq_inv,
        _root_.bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast,
        Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.bernoulli_eval_zero, eq_ratCast]
      push_cast; ring
    constructor
    · rw [apostolGenKernel_of_add_eq_zero hsum hlam0]
      exact ((Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 ht_real).mul_left
        lam⁻¹).congr_fun fun n ↦ hterm n
    · have hs := (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 ht_real).mul_left
        ‖lam⁻¹‖
      refine hs.congr fun n ↦ ?_
      rw [hterm n, norm_mul]
  · obtain ⟨Rnn, htR, hR_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    have hR0 : (0 : ℝ) < Rnn := by
      have h0 : (0 : ENNReal) < Rnn := lt_of_le_of_lt (by simp) htR
      exact_mod_cast h0
    set R : ℝ := (Rnn : ℝ)
    have hd : DifferentiableOn ℂ (apostolGenKernel lam mu) (Metric.closedBall (0 : ℂ) R) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hz_lt : ‖z‖ₑ < apostolRadius lam mu := by
        have hz_le : ‖z‖ₑ ≤ (Rnn : ENNReal) := by
          rw [eNorm_eq_nnNorm]; exact_mod_cast hz
        exact lt_of_le_of_lt hz_le hR_lt
      have hev : apostolGenKernel lam mu =ᶠ[𝓝 z] fun w ↦ w / (lam * Complex.exp w + mu) :=
        Filter.eventually_of_mem
          ((isOpen_lt continuous_eNorm continuous_const).mem_nhds hz_lt)
          fun w _ ↦ apostolGenKernel_of_add_ne_zero hsum w
      have hdiv : DifferentiableAt ℂ (fun w ↦ w / (lam * Complex.exp w + mu)) z :=
        differentiableAt_id.div ((Complex.differentiableAt_exp.const_mul lam).add_const mu)
          (lam_exp_add_mu_ne_zero_of_enorm_lt_apostolRadius hsum hz_lt)
      exact (hdiv.congr_of_eventuallyEq hev).differentiableWithinAt
    have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR0
    have hp := hd.hasFPowerSeriesOnBall hRnn
    have hcoeff_eq : ∀ n : ℕ,
        cauchyPowerSeries (apostolGenKernel lam mu) 0 R n (fun _ ↦ t) =
          PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n := by
      intro n
      have hfac := hp.factorial_smul 1 n
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
        nsmul_eq_mul] at hfac
      have hfn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hone : cauchyPowerSeries (apostolGenKernel lam mu) 0 R n (fun _ ↦ (1 : ℂ)) =
          iteratedDeriv n (apostolGenKernel lam mu) 0 / (n ! : ℂ) := by
        rw [eq_div_iff hfn, mul_comm]; exact hfac
      have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℂ) := by ext; simp
      conv_lhs => rw [hfun, (cauchyPowerSeries (apostolGenKernel lam mu) 0 R n).map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hone, iteratedDeriv_apostolGenKernel_eq_coeff hsum n, mul_comm]
    have hmem : t ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      exact htR
    have hsum_fps := hp.hasSum hmem
    rw [zero_add] at hsum_fps
    have hnorm_fps :=
      (cauchyPowerSeries (apostolGenKernel lam mu) 0 R).summable_norm_apply
        (by rw [Metric.mem_eball, edist_zero_right]; exact lt_of_lt_of_le htR hp.r_le)
    exact ⟨hsum_fps.congr_fun fun n ↦ (hcoeff_eq n).symm,
      hnorm_fps.congr fun n ↦ by rw [hcoeff_eq n]⟩

/-- Analytic `HasSum` expansion of `apostolKernel ℂ lam mu` on the open disk
`‖t‖ₑ < apostolRadius lam mu`. -/
theorem hasSum_apostolKernel {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) :
    HasSum (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n)
      (apostolGenKernel lam mu t) :=
  (hasSum_and_summable_norm_apostolKernel hlam ht).1

/-- Absolute summability of `apostolKernel ℂ lam mu` on the open disk
`‖t‖ₑ < apostolRadius lam mu`. -/
theorem summable_norm_apostolKernel {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (apostolKernel ℂ lam mu) * t ^ n‖) :=
  (hasSum_and_summable_norm_apostolKernel hlam ht).2

private theorem hasSum_and_summable_norm_mul {F G : ℂ⟦X⟧} {valF valG t : ℂ}
    (hF : HasSum (fun n ↦ PowerSeries.coeff n F * t ^ n) valF)
    (hFnorm : Summable (fun n ↦ ‖PowerSeries.coeff n F * t ^ n‖))
    (hG : HasSum (fun n ↦ PowerSeries.coeff n G * t ^ n) valG)
    (hGnorm : Summable (fun n ↦ ‖PowerSeries.coeff n G * t ^ n‖)) :
    HasSum (fun n ↦ PowerSeries.coeff n (F * G) * t ^ n) (valF * valG) ∧
      Summable (fun n ↦ ‖PowerSeries.coeff n (F * G) * t ^ n‖) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm hFnorm hGnorm
  rw [hF.tsum_eq, hG.tsum_eq] at hprod
  have hcoeff : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k F * t ^ k) * (PowerSeries.coeff (n - k) G * t ^ (n - k))) =
        PowerSeries.coeff n (F * G) * t ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
    calc
      (PowerSeries.coeff k F * t ^ k) * (PowerSeries.coeff (n - k) G * t ^ (n - k))
        = (PowerSeries.coeff k F * PowerSeries.coeff (n - k) G) * (t ^ k * t ^ (n - k)) := by ring
      _ = PowerSeries.coeff k F * PowerSeries.coeff (n - k) G * t ^ n := by rw [hpow]
  have hsum : HasSum (fun n ↦ PowerSeries.coeff n (F * G) * t ^ n) (valF * valG) :=
    hprod.congr_fun fun n ↦ (hcoeff n).symm
  have hnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (F * G) * t ^ n‖) :=
    (summable_norm_sum_mul_range_of_summable_norm hFnorm hGnorm).congr fun n ↦ by rw [hcoeff n]
  exact ⟨hsum, hnorm⟩

private theorem hasSum_and_summable_norm_apostolKernel_pow {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ lam mu ^ v) * t ^ n)
        (apostolGenKernel lam mu t ^ v) ∧
      Summable (fun n ↦ ‖PowerSeries.coeff n (apostolKernel ℂ lam mu ^ v) * t ^ n‖) := by
  induction v with
  | zero =>
    have h0 : HasSum (fun n ↦ PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 1 := by
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
      cases n with
      | zero => simp
      | succ k => simp
    have h0norm : Summable (fun n ↦ ‖PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n‖) := by
      refine ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_).summable
      cases n with
      | zero => simp
      | succ k => simp
    simpa using And.intro h0 h0norm
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact hasSum_and_summable_norm_mul ih.1 ih.2
      (hasSum_apostolKernel hlam ht) (summable_norm_apostolKernel hlam ht)

/-- Analytic `HasSum` expansion of `apostolKernel ℂ lam mu ^ v` on `‖t‖ₑ < apostolRadius lam mu`. -/
theorem hasSum_apostolKernel_pow {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ lam mu ^ v) * t ^ n)
      (apostolGenKernel lam mu t ^ v) :=
  (hasSum_and_summable_norm_apostolKernel_pow hlam ht v).1

/-- Absolute summability of `apostolKernel ℂ lam mu ^ v` on `‖t‖ₑ < apostolRadius lam mu`. -/
theorem summable_norm_apostolKernel_pow {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (apostolKernel ℂ lam mu ^ v) * t ^ n‖) :=
  (hasSum_and_summable_norm_apostolKernel_pow hlam ht v).2

private theorem summable_norm_rescale_exp (x t : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ n‖ := by
  refine ((Real.summable_pow_div_factorial ‖x * t‖)).congr fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
  simp only [norm_mul, norm_pow, Rat.cast_inv, Rat.cast_natCast, one_div, norm_inv,
    Complex.norm_natCast, mul_pow]
  ring

private theorem hasSum_rescale_exp (x t : ℂ) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ n)
      (Complex.exp (x * t)) := by
  refine (PowerSeries.hasSum_coeff_exp_mul_pow (x * t)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring

private theorem summable_norm_rescale_cos (z t : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.rescale z (PowerSeries.cos ℂ)) * t ^ n‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖z * t‖)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_cos]
  split_ifs
  · simp [norm_pow, div_eq_inv_mul, mul_pow]
    ring_nf; rfl
  · simp only [mul_zero, zero_mul, norm_zero]
    positivity

private theorem hasSum_rescale_cos (z t : ℂ) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.rescale z (PowerSeries.cos ℂ)) * t ^ n)
      (Complex.cos (z * t)) := by
  refine (PowerSeries.hasSum_coeff_cos_mul_pow (z * t)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring

private theorem summable_norm_rescale_sin (z t : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.rescale z (PowerSeries.sin ℂ)) * t ^ n‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖z * t‖)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_sin]
  split_ifs
  · simp only [mul_zero, zero_mul, norm_zero]
    positivity
  · simp [norm_pow, div_eq_inv_mul, mul_pow]
    ring_nf; rfl

private theorem hasSum_rescale_sin (z t : ℂ) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.rescale z (PowerSeries.sin ℂ)) * t ^ n)
      (Complex.sin (z * t)) := by
  refine (PowerSeries.hasSum_coeff_sin_mul_pow (z * t)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.apostolBernoulli` over `ℂ`. -/
theorem hasSum_apostolBernoulli {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x : ℂ) :
    HasSum (fun n ↦ apostolBernoulli lam mu v n x * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t)) := by
  have hprod := (hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)).1
  refine hprod.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_apostolBernoulli lam mu v x)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.apostolBernoulliCos` over
`ℂ`. -/
theorem hasSum_apostolBernoulliCos {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ apostolBernoulliCos lam mu v n x z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * Complex.cos (z * t)) := by
  have h1 := hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)
  have h2 := (hasSum_and_summable_norm_mul h1.1 h1.2
    (hasSum_rescale_cos z t) (summable_norm_rescale_cos z t)).1
  refine h2.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_apostolBernoulliCos lam mu v x z)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.apostolBernoulliSin` over
`ℂ`. -/
theorem hasSum_apostolBernoulliSin {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ apostolBernoulliSin lam mu v n x z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * Complex.sin (z * t)) := by
  have h1 := hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)
  have h2 := (hasSum_and_summable_norm_mul h1.1 h1.2
    (hasSum_rescale_sin z t) (summable_norm_rescale_sin z t)).1
  refine h2.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_apostolBernoulliSin lam mu v x z)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.paramApostolBernoulli` over
`ℂ`. -/
theorem hasSum_paramApostolBernoulli (U : ℂ → ℂ⟦X⟧) {lam mu t u : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y : ℂ)
    (hU : HasSum (fun n ↦ PowerSeries.coeff n (U y) * t ^ n) u)
    (hUnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (U y) * t ^ n‖)) :
    HasSum (fun n ↦ paramApostolBernoulli U lam mu v n x y * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * u) := by
  have h1 := hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)
  have h2 := (hasSum_and_summable_norm_mul h1.1 h1.2 hU hUnorm).1
  refine h2.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_paramApostolBernoulli U lam mu v x y)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.paramApostolBernoulliCos`
over `ℂ`. -/
theorem hasSum_paramApostolBernoulliCos (U : ℂ → ℂ⟦X⟧) {lam mu t u : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ)
    (hU : HasSum (fun n ↦ PowerSeries.coeff n (U y) * t ^ n) u)
    (hUnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (U y) * t ^ n‖)) :
    HasSum (fun n ↦ paramApostolBernoulliCos U lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * u * Complex.cos (z * t)) := by
  have h1 := hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)
  have h2 := hasSum_and_summable_norm_mul h1.1 h1.2 hU hUnorm
  have h3 := (hasSum_and_summable_norm_mul h2.1 h2.2
    (hasSum_rescale_cos z t) (summable_norm_rescale_cos z t)).1
  refine h3.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_paramApostolBernoulliCos U lam mu v x y z)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Analytic exponential generating function for `ApostolBernoulli.paramApostolBernoulliSin`
over `ℂ`. -/
theorem hasSum_paramApostolBernoulliSin (U : ℂ → ℂ⟦X⟧) {lam mu t u : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ)
    (hU : HasSum (fun n ↦ PowerSeries.coeff n (U y) * t ^ n) u)
    (hUnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (U y) * t ^ n‖)) :
    HasSum (fun n ↦ paramApostolBernoulliSin U lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * u * Complex.sin (z * t)) := by
  have h1 := hasSum_and_summable_norm_mul
    (hasSum_apostolKernel_pow hlam ht v) (summable_norm_apostolKernel_pow hlam ht v)
    (hasSum_rescale_exp x t) (summable_norm_rescale_exp x t)
  have h2 := hasSum_and_summable_norm_mul h1.1 h1.2 hU hUnorm
  have h3 := (hasSum_and_summable_norm_mul h2.1 h2.2
    (hasSum_rescale_sin z t) (summable_norm_rescale_sin z t)).1
  refine h3.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (egf_paramApostolBernoulliSin U lam mu v x y z)
  rw [PowerSeries.coeff_mk, eq_ratCast] at hcoeff
  rw [← hcoeff]
  push_cast
  ring

/-- Real analytic generating kernel `t / (lam * exp t + mu)` over `ℝ`, extended by
`lam⁻¹ * (if t = 0 then 1 else t / (exp t - 1))` when `lam + mu = 0 ∧ lam ≠ 0`. -/
noncomputable def apostolGenKernelReal (lam mu t : ℝ) : ℝ :=
  if lam + mu = 0 ∧ lam ≠ 0 then
    lam⁻¹ * (if t = 0 then 1 else t / (Real.exp t - 1))
  else
    t / (lam * Real.exp t + mu)

/-- Definitional expansion of `ApostolBernoulli.apostolGenKernelReal`. -/
theorem apostolGenKernelReal_def (lam mu t : ℝ) :
    apostolGenKernelReal lam mu t =
      if lam + mu = 0 ∧ lam ≠ 0 then
        lam⁻¹ * (if t = 0 then 1 else t / (Real.exp t - 1))
      else
        t / (lam * Real.exp t + mu) :=
  rfl

/-- Complexification of `ApostolBernoulli.apostolGenKernelReal` recovers
`ApostolBernoulli.apostolGenKernel`. -/
theorem ofReal_apostolGenKernelReal (lam mu t : ℝ) :
    (apostolGenKernelReal lam mu t : ℂ) = apostolGenKernel (lam : ℂ) (mu : ℂ) (t : ℂ) := by
  rw [apostolGenKernelReal_def, apostolGenKernel_def]
  have hiff : (lam + mu = 0 ∧ lam ≠ 0) ↔ ((lam : ℂ) + (mu : ℂ) = 0 ∧ (lam : ℂ) ≠ 0) := by
    norm_cast
  by_cases h : lam + mu = 0 ∧ lam ≠ 0
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    by_cases ht : t = 0
    · simp [ht]
    · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [ite_eq_right ht, Bernoulli.bernoulliGenKernel_of_ne_zero 0 htC]
      simp [Complex.ofReal_exp]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    simp [Complex.ofReal_exp]

private theorem regular_of_ne_zero_or_real {lam mu : ℝ} (hlam : lam ≠ 0 ∨ mu ≠ 0) :
    IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam) := by
  by_cases hsum : lam + mu = 0
  · refine Or.inr ⟨hsum, isUnit_iff_ne_zero.mpr ?_⟩
    intro h0
    exact hlam.elim (· h0) (fun hm ↦ hm (by simpa [h0] using hsum))
  · exact Or.inl (isUnit_iff_ne_zero.mpr hsum)

/-- Analytic exponential generating function for `ApostolBernoulli.paramApostolBernoulliCos`
over `ℝ`. -/
theorem hasSum_paramApostolBernoulliCos_real (U : ℝ → ℝ⟦X⟧) {lam mu t u : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ)) (v : ℕ) (x y z : ℝ)
    (hU : HasSum (fun n ↦ PowerSeries.coeff n (U y) * t ^ n) u)
    (hUnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (U y) * t ^ n‖)) :
    HasSum (fun n ↦ paramApostolBernoulliCos U lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * u * Real.cos (z * t)) := by
  rw [← Complex.hasSum_ofReal]
  have hlamC : (lam : ℂ) ≠ 0 ∨ (mu : ℂ) ≠ 0 := by
    rcases hlam with h1 | h2
    · exact Or.inl (Complex.ofReal_ne_zero.mpr h1)
    · exact Or.inr (Complex.ofReal_ne_zero.mpr h2)
  have hU_C : HasSum (fun n ↦
      PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n) (u : ℂ) := by
    have hc := Complex.hasSum_ofReal.mpr hU
    simpa [PowerSeries.coeff_map] using hc
  have hUnorm_C : Summable (fun n ↦
      ‖PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n‖) := by
    refine hUnorm.congr fun n ↦ ?_
    have heq : PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n =
        ((PowerSeries.coeff n (U y) * t ^ n : ℝ) : ℂ) := by
      simp [PowerSeries.coeff_map]
    rw [heq, Complex.norm_real]
  have hC := hasSum_paramApostolBernoulliCos (fun r ↦ PowerSeries.map Complex.ofRealHom (U (r.re)))
    hlamC ht v (x : ℂ) (y : ℂ) (z : ℂ) (by simpa using hU_C) (by simpa using hUnorm_C)
  have hreg := regular_of_ne_zero_or_real hlam
  have hmap : ∀ n : ℕ, ((paramApostolBernoulliCos U lam mu v n x y z : ℝ) : ℂ) =
      paramApostolBernoulliCos (fun r ↦ PowerSeries.map Complex.ofRealHom (U r.re))
        (lam : ℂ) (mu : ℂ) v n (x : ℂ) (y : ℂ) (z : ℂ) := by
    intro n
    have hm := map_paramApostolBernoulliCos Complex.ofRealHom U hreg v n x y z
    simpa [paramApostolBernoulliCos_def] using hm
  simpa [hmap, ofReal_apostolGenKernelReal, Complex.ofReal_exp, Complex.ofReal_cos] using hC

/-- Analytic exponential generating function for `ApostolBernoulli.paramApostolBernoulliSin`
over `ℝ`. -/
theorem hasSum_paramApostolBernoulliSin_real (U : ℝ → ℝ⟦X⟧) {lam mu t u : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ)) (v : ℕ) (x y z : ℝ)
    (hU : HasSum (fun n ↦ PowerSeries.coeff n (U y) * t ^ n) u)
    (hUnorm : Summable (fun n ↦ ‖PowerSeries.coeff n (U y) * t ^ n‖)) :
    HasSum (fun n ↦ paramApostolBernoulliSin U lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * u * Real.sin (z * t)) := by
  rw [← Complex.hasSum_ofReal]
  have hlamC : (lam : ℂ) ≠ 0 ∨ (mu : ℂ) ≠ 0 := by
    rcases hlam with h1 | h2
    · exact Or.inl (Complex.ofReal_ne_zero.mpr h1)
    · exact Or.inr (Complex.ofReal_ne_zero.mpr h2)
  have hU_C : HasSum (fun n ↦
      PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n) (u : ℂ) := by
    have hc := Complex.hasSum_ofReal.mpr hU
    simpa [PowerSeries.coeff_map] using hc
  have hUnorm_C : Summable (fun n ↦
      ‖PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n‖) := by
    refine hUnorm.congr fun n ↦ ?_
    have heq : PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom (U y)) * (t : ℂ) ^ n =
        ((PowerSeries.coeff n (U y) * t ^ n : ℝ) : ℂ) := by
      simp [PowerSeries.coeff_map]
    rw [heq, Complex.norm_real]
  have hC := hasSum_paramApostolBernoulliSin (fun r ↦ PowerSeries.map Complex.ofRealHom (U (r.re)))
    hlamC ht v (x : ℂ) (y : ℂ) (z : ℂ) (by simpa using hU_C) (by simpa using hUnorm_C)
  have hreg := regular_of_ne_zero_or_real hlam
  have hmap : ∀ n : ℕ, ((paramApostolBernoulliSin U lam mu v n x y z : ℝ) : ℂ) =
      paramApostolBernoulliSin (fun r ↦ PowerSeries.map Complex.ofRealHom (U r.re))
        (lam : ℂ) (mu : ℂ) v n (x : ℂ) (y : ℂ) (z : ℂ) := by
    intro n
    have hm := map_paramApostolBernoulliSin Complex.ofRealHom U hreg v n x y z
    simpa [paramApostolBernoulliSin_def] using hm
  simpa [hmap, ofReal_apostolGenKernelReal, Complex.ofReal_exp, Complex.ofReal_sin] using hC

/-- Convergence-disk pole counterexample: for `lam = 1, mu = 1`, `t = π i` satisfies
`‖t + Complex.log (lam / mu)‖ < 2π`, yet `lam * Complex.exp t + mu = 0`. -/
theorem exists_pole_within_paper_disk :
    ∃ t : ℂ,
      ‖t + Complex.log ((1 : ℂ) / 1)‖ < 2 * Real.pi ∧
        (1 : ℂ) * Complex.exp t + 1 = 0 := by
  refine ⟨Real.pi * Complex.I, ?_, ?_⟩
  · simp only [div_self one_ne_zero, Complex.log_one, add_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    linarith [Real.pi_pos]
  · rw [one_mul, Complex.exp_pi_mul_I, neg_add_cancel]

/-- Convergence-disk divergence counterexample: for `lam = 1, mu = 1` and `t = 4`,
`‖t + Complex.log (lam / mu)‖ < 2π`, yet `coeff n (apostolKernel ℂ 1 1) * 4 ^ n` is not
summable. -/
theorem not_summable_apostolKernel_within_paper_disk :
    ‖(4 : ℂ) + Complex.log ((1 : ℂ) / 1)‖ < 2 * Real.pi ∧
      ¬ Summable (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ 1 1) * (4 : ℂ) ^ n) := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · simp only [div_self one_ne_zero, Complex.log_one, add_zero, Complex.norm_ofNat]
    linarith [Real.pi_gt_three]
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp hs.tendsto_atTop_zero 1 zero_lt_one)
    set M : ℝ :=
      1 + ∑ k ∈ Finset.range N, ‖PowerSeries.coeff k (apostolKernel ℂ 1 1) * (4 : ℂ) ^ k‖
    have hM_bound : ∀ n : ℕ, ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * (4 : ℂ) ^ n‖ ≤ M := by
      intro n
      by_cases hn : n < N
      · have hle : ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * (4 : ℂ) ^ n‖ ≤
            ∑ k ∈ Finset.range N, ‖PowerSeries.coeff k (apostolKernel ℂ 1 1) * (4 : ℂ) ^ k‖ :=
          Finset.single_le_sum
            (fun k _ ↦ norm_nonneg (PowerSeries.coeff k (apostolKernel ℂ 1 1) * (4 : ℂ) ^ k))
            (Finset.mem_range.mpr hn)
        linarith
      · have hlt := hN n (not_lt.mp hn)
        rw [dist_zero_right] at hlt
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N,
            ‖PowerSeries.coeff k (apostolKernel ℂ 1 1) * (4 : ℂ) ^ k‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
    set z : ℂ := Real.pi * Complex.I
    have hz_norm : ‖z‖ = Real.pi := by
      simp [z, Complex.norm_real, abs_of_pos Real.pi_pos]
    have h4_norm : ‖(4 : ℂ)‖ = 4 := Complex.norm_ofNat 4
    have hle_geom : ∀ n : ℕ,
        ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * z ^ n‖ ≤ M * (Real.pi / 4) ^ n := by
      intro n
      have hterm : ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * z ^ n‖ =
          ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * (4 : ℂ) ^ n‖ * (Real.pi / 4) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hz_norm, h4_norm, div_pow]
        field_simp
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hM_bound n) (by positivity)
    have hgeom : Summable fun n : ℕ ↦ M * (Real.pi / 4) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (by linarith [Real.pi_lt_four])).mul_left M
    have hznorm : Summable fun n ↦ ‖PowerSeries.coeff n (apostolKernel ℂ 1 1) * z ^ n‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_geom hgeom
    have hzsum : HasSum (fun n ↦ PowerSeries.coeff n (apostolKernel ℂ 1 1) * z ^ n)
        (∑' n, PowerSeries.coeff n (apostolKernel ℂ 1 1) * z ^ n) :=
      hznorm.of_norm.hasSum
    set D : ℂ⟦X⟧ := PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ + PowerSeries.C 1
    have hDsum : HasSum (fun n ↦ PowerSeries.coeff n D * z ^ n) ((1 : ℂ) * Complex.exp z + 1) := by
      have h1 : HasSum (fun n ↦ PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n) 1 := by
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
        cases n <;> simp
      have hexp := PowerSeries.hasSum_coeff_exp_mul_pow z
      simpa [D, map_add, one_mul, add_mul] using hexp.add h1
    have hDnorm : Summable fun n ↦ ‖PowerSeries.coeff n D * z ^ n‖ := by
      have h1 : Summable fun n ↦ ‖PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n‖ := by
        refine ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_).summable
        cases n <;> simp
      have hexp : Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.exp ℂ) * z ^ n‖ := by
        refine (summable_norm_rescale_exp 1 z).congr fun n ↦ ?_
        simp
      have hadd := hexp.add h1
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hadd
      simp only [D, map_add, PowerSeries.coeff_C_mul, one_mul, add_mul]
      exact norm_add_le _ _
    have hprod := (hasSum_and_summable_norm_mul hzsum hznorm hDsum hDnorm).1
    have h2 : IsUnit ((1 : ℂ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
    rw [apostolKernel_mul_denom (Or.inl h2)] at hprod
    have hX : HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : ℂ⟦X⟧) * z ^ n) z := by
      refine (hasSum_ite_eq (1 : ℕ) z).congr_fun fun n ↦ ?_
      rcases n with _ | _ | k <;> simp [PowerSeries.coeff_X]
    have heq := hprod.unique hX
    have hzero : (1 : ℂ) * Complex.exp z + 1 = 0 := by
      rw [one_mul, Complex.exp_pi_mul_I, neg_add_cancel]
    rw [hzero, mul_zero] at heq
    have hz_ne : z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    exact hz_ne heq.symm

end AnalyticConvergence

end ApostolBernoulli

end Papers.arxiv_2110_09411
