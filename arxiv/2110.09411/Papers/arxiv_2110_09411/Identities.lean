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

public import Papers.arxiv_2110_09411.ApostolBernoulli

/-!
# Identities and Summation Relations for Parametric Apostol--Bernoulli Polynomials

This module formalizes the binomial convolution identities, polynomial shift formulas,
order-addition formulas, complex Euler decomposition, double-angle identities, and statement
errata witnesses for Section 3 of Özat, Çekim, Kızılateş, and Qi (`arXiv:2110.09411`).

## Main declarations

* `ApostolBernoulli.factorial_mul_coeff_mul`, `ApostolBernoulli.egf_mul_coeff_left`,
  `ApostolBernoulli.egf_mul_coeff_right`, `ApostolBernoulli.derivAction_mul_X_pow_eq_sum_left`,
  `ApostolBernoulli.derivAction_mul_X_pow_eq_sum_right`,
  `ApostolBernoulli.derivAction_rescale_exp_eq_comp`,
  `ApostolBernoulli.sum_choose_mul_sum_choose_eq_add_choose`: binomial Cauchy-product and
  operational polynomial-shift infrastructure.
* `ApostolBernoulli.paramApostolBernoulliCos_eq_sum_khanRaza`,
  `ApostolBernoulli.paramApostolBernoulliSin_eq_sum_khanRaza`,
  `ApostolBernoulli.paramApostolBernoulliCos_eq_sum_apostolBernoulliCos`,
  `ApostolBernoulli.paramApostolBernoulliSin_eq_sum_apostolBernoulliSin`: expansions of
  parametric cosine and sine Apostol--Bernoulli polynomials in terms of `khanRaza` and
  `apostolBernoulliCos`/`apostolBernoulliSin`.
* `ApostolBernoulli.paramApostolBernoulliCos_add`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_self`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_one`,
  `ApostolBernoulli.paramApostolBernoulliSin_add`,
  `ApostolBernoulli.paramApostolBernoulliSin_add_appell`: argument-addition and Appell
  shift formulas.
* `ApostolBernoulli.paramApostolBernoulliCos_add_index_eq_double_sum`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_index_add_eq_double_sum`: repaired bivariate
  double-sum shift formulas.
* `ApostolBernoulli.paramApostolBernoulliCos_add_order`,
  `ApostolBernoulli.paramApostolBernoulliSin_add_order`: order-addition formulas.
* `ApostolBernoulli.paramApostolBernoulli_add_mul_eq_cos_add_mul_sin`,
  `ApostolBernoulli.paramApostolBernoulli_add_mul_I`: complex Euler decomposition.
* `ApostolBernoulli.sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_two_mul`:
  repaired double-angle binomial convolution identity.
* `ApostolBernoulli.paramApostolBernoulliCos_add_ne_add_self_typo`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_ne_add_one_typo`,
  `ApostolBernoulli.paramApostolBernoulliCos_eq_double_sum_counterexample`,
  `ApostolBernoulli.sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_paper_ne`:
  counterexamples witnessing literal statement discrepancies in Section 3.

## Source correspondence

Formalizes Section 3 (Theorems 3.1--3.8, equations (3.1)--(3.13), and remarks) of Z. Özat,
B. Çekim, C. Kızılateş, and F. Qi, *Parametric kinds of generalized Apostol--Bernoulli
polynomials and their properties*, `arXiv:2110.09411v2`:
* Equations (3.1)--(3.2): `ApostolBernoulli.paramApostolBernoulliCos_eq_sum_khanRaza`,
  `ApostolBernoulli.paramApostolBernoulliSin_eq_sum_khanRaza` (and polynomial versions).
* Equations (3.3)--(3.4): `ApostolBernoulli.paramApostolBernoulliCos_eq_sum_apostolBernoulliCos`,
  `ApostolBernoulli.paramApostolBernoulliSin_eq_sum_apostolBernoulliSin` (and polynomial versions).
* Equation (3.5) and remarks: `ApostolBernoulli.paramApostolBernoulliCos_add`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_self`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_one`.
* Sine argument-shift theorem (Theorem 3.4): `ApostolBernoulli.paramApostolBernoulliSin_add`,
  `ApostolBernoulli.paramApostolBernoulliSin_add_appell`.
* Equation (3.6) and remark (Theorem 3.5):
  `ApostolBernoulli.paramApostolBernoulliCos_add_index_eq_double_sum`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_index_add_eq_double_sum`.
* Equations (3.10)--(3.11) (Theorem 3.6): `ApostolBernoulli.paramApostolBernoulliCos_add_order`,
  `ApostolBernoulli.paramApostolBernoulliSin_add_order`.
* Equation (3.12) (Theorem 3.7):
  `ApostolBernoulli.paramApostolBernoulli_add_mul_eq_cos_add_mul_sin`,
  `ApostolBernoulli.paramApostolBernoulli_add_mul_I`.
* Equation (3.13) (Theorem 3.8):
  `ApostolBernoulli.sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_two_mul`.

## Formalization notes

* In the proof of equation (3.1), the intermediate sum prints `B_n^{(c,v)}(0,z;\lambda)`
  instead of `B_{n-r}^{(c,v)}(0,z;\lambda)` (the theorem statement (3.1) is correct).
* In equation (3.6) and the following remark, the left-hand side carries index `n` instead of
  `n + r` while `r` appears free on the right-hand side; the remark also retains `0` on the
  left-hand side while omitting it on the right-hand side.
* In equation (3.12), the parameter `; \lambda` is omitted on the left-hand side.
* In equation (3.13), the right-hand side prints `{}_T B_r^{(c,\beta)}(x,y,z;\lambda)`
  instead of `{}_T B_{n-r}^{(c,\beta)}(x,y,z;\lambda)`.
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace ApostolBernoulli

section ConvolutionHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Binomial Cauchy-product formula for `n! * coeff n (F * G)` in `R⟦X⟧`. -/
theorem factorial_mul_coeff_mul (F G : R⟦X⟧) (n : ℕ) :
    algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n (F * G) =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r F) *
          (algebraMap ℚ R ((n - r)! : ℚ) * PowerSeries.coeff (n - r) G) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hchoose : (n ! : ℚ) = (n.choose r : ℚ) * (r ! : ℚ) * ((n - r)! : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hr_le)
    push_cast at h
    exact h.symm
  have hcast : algebraMap ℚ R (n ! : ℚ) =
      (n.choose r : R) * algebraMap ℚ R (r ! : ℚ) * algebraMap ℚ R ((n - r)! : ℚ) := by
    rw [hchoose, map_mul, map_mul, map_natCast]
  rw [hcast]
  ring

private theorem factorial_mul_coeff_mk (a : ℕ → R) (n : ℕ) :
    algebraMap ℚ R (n ! : ℚ) *
        PowerSeries.coeff n (PowerSeries.mk fun k ↦ algebraMap ℚ R (k ! : ℚ)⁻¹ * a k) = a n := by
  rw [PowerSeries.coeff_mk, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one,
    one_mul]

/-- Binomial convolution extracted from a product of exponential generating series
(summation index `r` on the first factor and `n - r` on the second). -/
theorem egf_mul_coeff_left {a b c : ℕ → R}
    (h : PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * c n) =
      PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * a n) *
        PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * b n))
    (n : ℕ) :
    c n = ∑ r ∈ Finset.range (n + 1), (n.choose r : R) * a r * b (n - r) := by
  have hcoeff := congrArg (fun p ↦ algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n p) h
  rw [factorial_mul_coeff_mk, factorial_mul_coeff_mul] at hcoeff
  refine hcoeff.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [factorial_mul_coeff_mk, factorial_mul_coeff_mk]

/-- Symmetric binomial convolution extracted from a product of exponential generating series
(summation index `n - r` on the first factor and `r` on the second). -/
theorem egf_mul_coeff_right {a b c : ℕ → R}
    (h : PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * c n) =
      PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * a n) *
        PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * b n))
    (n : ℕ) :
    c n = ∑ r ∈ Finset.range (n + 1), (n.choose r : R) * a (n - r) * b r := by
  rw [mul_comm] at h
  refine (egf_mul_coeff_left h n).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

private theorem rescale_zero_exp : PowerSeries.rescale (0 : R) (PowerSeries.exp R) = 1 := by
  simp [PowerSeries.rescale_zero]

private theorem eval_zero_derivAction_X_pow (F : R⟦X⟧) (n : ℕ) :
    (PowerSeries.derivAction F (Polynomial.X ^ n)).eval 0 =
      algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n F := by
  rw [PowerSeries.eval_derivAction_X_pow, rescale_zero_exp, one_mul]

/-- Evaluation of `khanRaza U r 0 y` equals the Taylor coefficient `r! * coeff r (U y)`. -/
theorem khanRaza_zero_eq_factorial_mul_coeff (U : R → R⟦X⟧) (r : ℕ) (y : R) :
    khanRaza U r 0 y = algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r (U y) := by
  rw [khanRaza_def, khanRazaPoly_def, eval_zero_derivAction_X_pow]

/-- Binomial expansion of `PowerSeries.derivAction (F * G) (Polynomial.X ^ n)` with index `r`
on the Taylor coefficient `r! * coeff r F` and `n - r` on `derivAction G`. -/
theorem derivAction_mul_X_pow_eq_sum_left (F G : R⟦X⟧) (n : ℕ) :
    PowerSeries.derivAction (F * G) (Polynomial.X ^ n) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r F)) •
          PowerSeries.derivAction G (Polynomial.X ^ (n - r)) := by
  rw [mul_comm F G, PowerSeries.derivAction_mul, PowerSeries.derivAction_X_pow, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul]

/-- Symmetric binomial expansion of `PowerSeries.derivAction (F * G) (Polynomial.X ^ n)` with
index `n - r` on `(derivAction F (X ^ (n - r))).eval 0` and `r` on `derivAction G (X ^ r)`. -/
theorem derivAction_mul_X_pow_eq_sum_right (F G : R⟦X⟧) (n : ℕ) :
    PowerSeries.derivAction (F * G) (Polynomial.X ^ n) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (PowerSeries.derivAction F (Polynomial.X ^ (n - r))).eval 0) •
          PowerSeries.derivAction G (Polynomial.X ^ r) := by
  rw [derivAction_mul_X_pow_eq_sum_left, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.add_succ_sub_one, add_zero, Nat.choose_symm hr_le, Nat.sub_sub_self hr_le,
    eval_zero_derivAction_X_pow]

/-- Shift action of `exp (k D_x)` on polynomials:
`PowerSeries.derivAction (PowerSeries.rescale k (PowerSeries.exp R)) p = p.comp (X + C k)`. -/
theorem derivAction_rescale_exp_eq_comp (k : R) (p : R[X]) :
    PowerSeries.derivAction (PowerSeries.rescale k (PowerSeries.exp R)) p =
      p.comp (Polynomial.X + Polynomial.C k) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.add_comp, hp, hq]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
      Polynomial.smul_comp]
    congr 1
    rw [PowerSeries.derivAction_X_pow, Polynomial.X_pow_comp, add_comm Polynomial.X, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
    have hfac : algebraMap ℚ R (r ! : ℚ) * (k ^ r * algebraMap ℚ R (r ! : ℚ)⁻¹) = k ^ r := by
      rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, mul_one]
    rw [hfac, Polynomial.smul_eq_C_mul, map_mul, map_natCast, map_pow, ← Polynomial.C_pow]
    ring

end ConvolutionHelpers

section BinomialReindexing

variable {R : Type*} [CommSemiring R]

/-- Chu--Vandermonde reindexing for double binomial sums. -/
theorem sum_choose_mul_sum_choose_eq_add_choose (n r : ℕ) (f : ℕ → R) :
    (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (r + 1),
      (n.choose l : R) * (r.choose m : R) * f (l + m)) =
    ∑ k ∈ Finset.range (n + r + 1), ((n + r).choose k : R) * f k := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range (n + 1) ×ˢ Finset.range (r + 1),
      p.1 + p.2 ∈ Finset.range (n + r + 1) := fun p hp ↦ by
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ p.1 + p.2 = k),
      (n.choose p.1 : R) * (r.choose p.2 : R) * f (p.1 + p.2)) =
      (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ p.1 + p.2 = k),
        (n.choose p.1 : R) * (r.choose p.2 : R)) * f k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hsub : (Finset.range (n + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ p.1 + p.2 = k) ⊆
      Finset.antidiagonal k := fun _ hp ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  have hsum : (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ p.1 + p.2 = k),
      (n.choose p.1 : R) * (r.choose p.2 : R)) =
      ∑ p ∈ Finset.antidiagonal k, (n.choose p.1 : R) * (r.choose p.2 : R) := by
    refine Finset.sum_subset hsub fun p hp hnp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnp
    by_cases h1 : p.1 < n + 1
    · have h2 : r < p.2 := by
        by_contra hle
        exact hnp ⟨h1, by omega⟩ hp
      rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [hterm, hsum, Nat.add_choose_eq, Nat.cast_sum]
  exact congrArg (· * f k) (Finset.sum_congr rfl fun p _ ↦ (Nat.cast_mul _ _).symm)

end BinomialReindexing

section KhanRazaAndApostolExpansions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Polynomial Khan--Raza expansion for `paramApostolBernoulliCosPoly`. -/
theorem paramApostolBernoulliCosPoly_eq_sum_khanRaza (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z v n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * apostolBernoulliCos lam mu v (n - r) 0 z) • khanRazaPoly U r := by
  rw [paramApostolBernoulliCosPoly_def,
    show apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R) =
      (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R)) * U by ring,
    derivAction_mul_X_pow_eq_sum_right]
  rfl

/-- Expansion of parametric cosine Apostol--Bernoulli polynomials in terms of Khan--Raza
polynomials `T_r(x, y)` (equation (3.1)). -/
theorem paramApostolBernoulliCos_eq_sum_khanRaza (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) :
    paramApostolBernoulliCos U lam mu v n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulliCos lam mu v (n - r) 0 z * khanRaza U r x y := by
  rw [paramApostolBernoulliCos_def, paramApostolBernoulliCosPoly_eq_sum_khanRaza,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, khanRaza_def]

/-- Polynomial Khan--Raza expansion for `paramApostolBernoulliSinPoly`. -/
theorem paramApostolBernoulliSinPoly_eq_sum_khanRaza (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z v n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * apostolBernoulliSin lam mu v (n - r) 0 z) • khanRazaPoly U r := by
  rw [paramApostolBernoulliSinPoly_def,
    show apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R) =
      (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R)) * U by ring,
    derivAction_mul_X_pow_eq_sum_right]
  rfl

/-- Expansion of parametric sine Apostol--Bernoulli polynomials in terms of Khan--Raza
polynomials `T_r(x, y)` (equation (3.2)). -/
theorem paramApostolBernoulliSin_eq_sum_khanRaza (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) :
    paramApostolBernoulliSin U lam mu v n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulliSin lam mu v (n - r) 0 z * khanRaza U r x y := by
  rw [paramApostolBernoulliSin_def, paramApostolBernoulliSinPoly_eq_sum_khanRaza,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, khanRaza_def]

/-- Polynomial expansion of `paramApostolBernoulliCosPoly` in terms of `apostolBernoulliCosPoly`
and Taylor coefficients `r! * coeff r U`. -/
theorem paramApostolBernoulliCosPoly_eq_sum_apostolBernoulliCos (U : R⟦X⟧) (lam mu z : R)
    (v n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z v n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r U)) •
          apostolBernoulliCosPoly lam mu z v (n - r) := by
  rw [paramApostolBernoulliCosPoly_def,
    show apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R) =
      U * (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R)) by ring,
    derivAction_mul_X_pow_eq_sum_left]
  rfl

/-- Expansion of parametric cosine Apostol--Bernoulli polynomials in terms of
`apostolBernoulliCos` and Taylor coefficients `U_r(y) = r! * coeff r (U y)` (equation (3.3)). -/
theorem paramApostolBernoulliCos_eq_sum_apostolBernoulliCos (U : R → R⟦X⟧) (lam mu : R)
    (v n : ℕ) (x y z : R) :
    paramApostolBernoulliCos U lam mu v n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r (U y)) *
          apostolBernoulliCos lam mu v (n - r) x z := by
  rw [paramApostolBernoulliCos_def, paramApostolBernoulliCosPoly_eq_sum_apostolBernoulliCos,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, apostolBernoulliCos_def]

/-- Polynomial expansion of `paramApostolBernoulliSinPoly` in terms of `apostolBernoulliSinPoly`
and Taylor coefficients `r! * coeff r U`. -/
theorem paramApostolBernoulliSinPoly_eq_sum_apostolBernoulliSin (U : R⟦X⟧) (lam mu z : R)
    (v n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z v n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r U)) •
          apostolBernoulliSinPoly lam mu z v (n - r) := by
  rw [paramApostolBernoulliSinPoly_def,
    show apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R) =
      U * (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R)) by ring,
    derivAction_mul_X_pow_eq_sum_left]
  rfl

/-- Expansion of parametric sine Apostol--Bernoulli polynomials in terms of
`apostolBernoulliSin` and Taylor coefficients `U_r(y) = r! * coeff r (U y)` (equation (3.4)). -/
theorem paramApostolBernoulliSin_eq_sum_apostolBernoulliSin (U : R → R⟦X⟧) (lam mu : R)
    (v n : ℕ) (x y z : R) :
    paramApostolBernoulliSin U lam mu v n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (algebraMap ℚ R (r ! : ℚ) * PowerSeries.coeff r (U y)) *
          apostolBernoulliSin lam mu v (n - r) x z := by
  rw [paramApostolBernoulliSin_def, paramApostolBernoulliSinPoly_eq_sum_apostolBernoulliSin,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, apostolBernoulliSin_def]

end KhanRazaAndApostolExpansions

section ArgumentShifts

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem derivAction_comp_add (F : R⟦X⟧) (k : R) (n : ℕ) :
    (PowerSeries.derivAction F (Polynomial.X ^ n)).comp (Polynomial.X + Polynomial.C k) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * k ^ r) • PowerSeries.derivAction F (Polynomial.X ^ (n - r)) := by
  rw [← derivAction_rescale_exp_eq_comp, ← PowerSeries.derivAction_mul,
    derivAction_mul_X_pow_eq_sum_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
  have hfac : algebraMap ℚ R (r ! : ℚ) * (k ^ r * algebraMap ℚ R (r ! : ℚ)⁻¹) = k ^ r := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, mul_one]
  rw [hfac]

/-- Polynomial shift identity for `paramApostolBernoulliCosPoly`. -/
theorem paramApostolBernoulliCosPoly_comp_add (U : R⟦X⟧) (lam mu z k : R) (v n : ℕ) :
    (paramApostolBernoulliCosPoly U lam mu z v n).comp (Polynomial.X + Polynomial.C k) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * k ^ r) • paramApostolBernoulliCosPoly U lam mu z v (n - r) :=
  derivAction_comp_add _ k n

/-- Implicit summation / argument-addition formula for `paramApostolBernoulliCos`
(equation (3.5)). -/
theorem paramApostolBernoulliCos_add (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x k y z : R) :
    paramApostolBernoulliCos U lam mu v n (x + k) y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * paramApostolBernoulliCos U lam mu v (n - r) x y z * k ^ r := by
  rw [paramApostolBernoulliCos_def]
  have heval := congrArg (Polynomial.eval x)
    (paramApostolBernoulliCosPoly_comp_add (U y) lam mu z k v n)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    ← paramApostolBernoulliCos_def] at heval
  refine heval.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Doubling specialization (`k = x`) of the implicit summation formula (repaired first remark
after equation (3.5)). -/
theorem paramApostolBernoulliCos_add_self (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliCos U lam mu v n (x + x) y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * paramApostolBernoulliCos U lam mu v (n - r) x y z * x ^ r :=
  paramApostolBernoulliCos_add U lam mu v n x x y z

/-- Unit-shift specialization (`k = 1`) of the implicit summation formula (repaired second remark
after equation (3.5)). -/
theorem paramApostolBernoulliCos_add_one (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliCos U lam mu v n (x + 1) y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * paramApostolBernoulliCos U lam mu v (n - r) x y z := by
  simpa using paramApostolBernoulliCos_add U lam mu v n x 1 y z

/-- Polynomial Appell shift identity for `paramApostolBernoulliSinPoly`. -/
theorem paramApostolBernoulliSinPoly_comp_add (U : R⟦X⟧) (lam mu z k : R) (v n : ℕ) :
    (paramApostolBernoulliSinPoly U lam mu z v n).comp (Polynomial.X + Polynomial.C k) =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * k ^ r) • paramApostolBernoulliSinPoly U lam mu z v (n - r) :=
  derivAction_comp_add _ k n

/-- Appell shift formula for `paramApostolBernoulliSin`. -/
theorem paramApostolBernoulliSin_add_appell (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x k y z : R) :
    paramApostolBernoulliSin U lam mu v n (x + k) y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * paramApostolBernoulliSin U lam mu v (n - r) x y z * k ^ r := by
  rw [paramApostolBernoulliSin_def]
  have heval := congrArg (Polynomial.eval x)
    (paramApostolBernoulliSinPoly_comp_add (U y) lam mu z k v n)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    ← paramApostolBernoulliSin_def] at heval
  refine heval.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Argument-addition identity for `paramApostolBernoulliSin` in terms of `apostolBernoulliSin`
and Khan--Raza polynomials `T_r(k, y)`. -/
theorem paramApostolBernoulliSin_add (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x k y z : R) :
    paramApostolBernoulliSin U lam mu v n (x + k) y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulliSin lam mu v (n - r) x z * khanRaza U r k y := by
  refine egf_mul_coeff_right
    (a := fun m ↦ apostolBernoulliSin lam mu v m x z)
    (b := fun m ↦ khanRaza U m k y)
    (c := fun m ↦ paramApostolBernoulliSin U lam mu v m (x + k) y z) ?_ n
  rw [egf_paramApostolBernoulliSin, egf_apostolBernoulliSin, khanRaza_coeff_series,
    ← PowerSeries.exp_mul_exp_eq_exp_add]
  ring

/-- Bivariate double-sum shift identity for `paramApostolBernoulliCos` (repaired equation
(3.7), with degree `n + r` on the left-hand side). -/
theorem paramApostolBernoulliCos_add_index_eq_double_sum (U : R → R⟦X⟧) (lam mu : R)
    (v n r : ℕ) (w x y z : R) :
    paramApostolBernoulliCos U lam mu v (n + r) w y z =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (r + 1),
        (n.choose l : R) * (r.choose m : R) * (w - x) ^ (l + m) *
          paramApostolBernoulliCos U lam mu v (n + r - l - m) x y z := by
  have hadd := paramApostolBernoulliCos_add U lam mu v (n + r) x (w - x) y z
  rw [add_sub_cancel] at hadd
  rw [hadd]
  simp_rw [mul_assoc]
  rw [← sum_choose_mul_sum_choose_eq_add_choose n r
    (fun k ↦ paramApostolBernoulliCos U lam mu v (n + r - k) x y z * (w - x) ^ k)]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.sub_sub]
  ring

/-- Specialization (`z = 0`, `w ↦ w + x`) of the bivariate double-sum shift identity (repaired
remark following equation (3.7)). -/
theorem paramApostolBernoulliCos_add_index_add_eq_double_sum (U : R → R⟦X⟧) (lam mu : R)
    (v n r : ℕ) (w x y : R) :
    paramApostolBernoulli U lam mu v (n + r) (w + x) y =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (r + 1),
        (n.choose l : R) * (r.choose m : R) * w ^ (l + m) *
          paramApostolBernoulli U lam mu v (n + r - l - m) x y := by
  have h := paramApostolBernoulliCos_add_index_eq_double_sum U lam mu v n r (w + x) x y 0
  simpa [paramApostolBernoulliCos_zero_param, add_sub_cancel_right] using h

end ArgumentShifts

section OrderAndDoubleAngle

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Polynomial order-addition formula for `paramApostolBernoulliCosPoly`. -/
theorem paramApostolBernoulliCosPoly_add_order (U : R⟦X⟧) (lam mu z : R) (v a n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z (v + a) n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * apostolBernoulli lam mu v r 0) •
          paramApostolBernoulliCosPoly U lam mu z a (n - r) := by
  have hker : apostolKernel R lam mu ^ (v + a) * U * PowerSeries.rescale z (PowerSeries.cos R) =
      apostolKernel R lam mu ^ v *
        (apostolKernel R lam mu ^ a * U * PowerSeries.rescale z (PowerSeries.cos R)) := by
    rw [pow_add]; ring
  rw [paramApostolBernoulliCosPoly_def, hker, derivAction_mul_X_pow_eq_sum_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [apostolBernoulli_def, apostolBernoulliPoly_def, eval_zero_derivAction_X_pow,
    paramApostolBernoulliCosPoly_def]

/-- Order-addition formula for `paramApostolBernoulliCos` (equation (3.12)). -/
theorem paramApostolBernoulliCos_add_order (U : R → R⟦X⟧) (lam mu : R) (v a n : ℕ)
    (x y z : R) :
    paramApostolBernoulliCos U lam mu (v + a) n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulli lam mu v r 0 *
          paramApostolBernoulliCos U lam mu a (n - r) x y z := by
  rw [paramApostolBernoulliCos_def, paramApostolBernoulliCosPoly_add_order,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, paramApostolBernoulliCos_def]

/-- Polynomial order-addition formula for `paramApostolBernoulliSinPoly`. -/
theorem paramApostolBernoulliSinPoly_add_order (U : R⟦X⟧) (lam mu z : R) (v a n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z (v + a) n =
      ∑ r ∈ Finset.range (n + 1),
        ((n.choose r : R) * apostolBernoulli lam mu v r 0) •
          paramApostolBernoulliSinPoly U lam mu z a (n - r) := by
  have hker : apostolKernel R lam mu ^ (v + a) * U * PowerSeries.rescale z (PowerSeries.sin R) =
      apostolKernel R lam mu ^ v *
        (apostolKernel R lam mu ^ a * U * PowerSeries.rescale z (PowerSeries.sin R)) := by
    rw [pow_add]; ring
  rw [paramApostolBernoulliSinPoly_def, hker, derivAction_mul_X_pow_eq_sum_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [apostolBernoulli_def, apostolBernoulliPoly_def, eval_zero_derivAction_X_pow,
    paramApostolBernoulliSinPoly_def]

/-- Order-addition formula for `paramApostolBernoulliSin` (equation (3.13)). -/
theorem paramApostolBernoulliSin_add_order (U : R → R⟦X⟧) (lam mu : R) (v a n : ℕ)
    (x y z : R) :
    paramApostolBernoulliSin U lam mu (v + a) n x y z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulli lam mu v r 0 *
          paramApostolBernoulliSin U lam mu a (n - r) x y z := by
  rw [paramApostolBernoulliSin_def, paramApostolBernoulliSinPoly_add_order,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, paramApostolBernoulliSin_def]

/-- Euler decomposition for `paramApostolBernoulli` over any commutative `ℚ`-algebra with
`i ^ 2 = -1` (equation (3.14)). -/
theorem paramApostolBernoulli_add_mul_eq_cos_add_mul_sin {i : R} (hi : i ^ 2 = -1)
    (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulli U lam mu v n (x + i * z) y =
      paramApostolBernoulliCos U lam mu v n x y z +
        i * paramApostolBernoulliSin U lam mu v n x y z := by
  rw [paramApostolBernoulli_def, paramApostolBernoulliPoly_def, PowerSeries.eval_derivAction_X_pow,
    PowerSeries.rescale_add_mul_exp hi x z]
  have hexp :
      PowerSeries.rescale x (PowerSeries.exp R) *
          (PowerSeries.rescale z (PowerSeries.cos R) +
            PowerSeries.C i * PowerSeries.rescale z (PowerSeries.sin R)) *
          (apostolKernel R lam mu ^ v * U y) =
        PowerSeries.rescale x (PowerSeries.exp R) *
            (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.cos R)) +
          PowerSeries.C i * (PowerSeries.rescale x (PowerSeries.exp R) *
            (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.sin R))) := by
    ring
  rw [hexp, map_add, PowerSeries.coeff_C_mul, mul_add, mul_left_comm _ i,
    ← PowerSeries.eval_derivAction_X_pow, ← PowerSeries.eval_derivAction_X_pow,
    ← paramApostolBernoulliCosPoly_def, ← paramApostolBernoulliSinPoly_def,
    ← paramApostolBernoulliCos_def, ← paramApostolBernoulliSin_def]

/-- Complex specialization of the Euler decomposition (equation (3.14)). -/
theorem paramApostolBernoulli_add_mul_I (U : ℂ → ℂ⟦X⟧) (lam mu : ℂ) (v n : ℕ) (x y z : ℂ) :
    paramApostolBernoulli U lam mu v n (x + Complex.I * z) y =
      paramApostolBernoulliCos U lam mu v n x y z +
        Complex.I * paramApostolBernoulliSin U lam mu v n x y z :=
  paramApostolBernoulli_add_mul_eq_cos_add_mul_sin Complex.I_sq U lam mu v n x y z

private theorem egf_mul_eval_right {a b : ℕ → R} (F G : R⟦X⟧)
    (hF : F = PowerSeries.mk fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * a n)
    (hG : G = PowerSeries.mk fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * b n)
    (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : R) * a (n - r) * b r) =
      algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n (F * G) := by
  rw [mul_comm F G, factorial_mul_coeff_mul, hF, hG]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [factorial_mul_coeff_mk, factorial_mul_coeff_mk]
  ring

private theorem egf_mul_eval_left {a b : ℕ → R} (F G : R⟦X⟧)
    (hF : F = PowerSeries.mk fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * a n)
    (hG : G = PowerSeries.mk fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * b n)
    (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : R) * a r * b (n - r)) =
      algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n (F * G) := by
  rw [factorial_mul_coeff_mul, hF, hG]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [factorial_mul_coeff_mk, factorial_mul_coeff_mk]

/-- Double-angle binomial convolution identity (repaired equation (3.15), with indices `r` and
`n - r` on the right-hand side). -/
theorem sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_two_mul (U : R → R⟦X⟧)
    (lam mu : R) (v b n : ℕ) (x y z : R) :
    ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulli lam mu v (n - r) x *
          paramApostolBernoulliSin U lam mu b r x y (2 * z) =
      2 * ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * apostolBernoulliSin lam mu v r x z *
          paramApostolBernoulliCos U lam mu b (n - r) x y z := by
  let F₁ := apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R)
  let G₁ := apostolKernel R lam mu ^ b * PowerSeries.rescale x (PowerSeries.exp R) * U y *
    PowerSeries.rescale (2 * z) (PowerSeries.sin R)
  let F₂ := apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
    PowerSeries.rescale z (PowerSeries.sin R)
  let G₂ := apostolKernel R lam mu ^ b * PowerSeries.rescale x (PowerSeries.exp R) * U y *
    PowerSeries.rescale z (PowerSeries.cos R)
  have hL : (∑ r ∈ Finset.range (n + 1),
      (n.choose r : R) * apostolBernoulli lam mu v (n - r) x *
        paramApostolBernoulliSin U lam mu b r x y (2 * z)) =
      algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n (F₁ * G₁) :=
    egf_mul_eval_right F₁ G₁ (egf_apostolBernoulli lam mu v x).symm
      (egf_paramApostolBernoulliSin U lam mu b x y (2 * z)).symm n
  have hR : (∑ r ∈ Finset.range (n + 1),
      (n.choose r : R) * apostolBernoulliSin lam mu v r x z *
        paramApostolBernoulliCos U lam mu b (n - r) x y z) =
      algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n (F₂ * G₂) :=
    egf_mul_eval_left F₂ G₂ (egf_apostolBernoulliSin lam mu v x z).symm
      (egf_paramApostolBernoulliCos U lam mu b x y z).symm n
  have hser : F₁ * G₁ = 2 * (F₂ * G₂) := by
    dsimp only [F₁, G₁, F₂, G₂]
    rw [PowerSeries.rescale_two_mul_sin]
    ring
  rw [hL, hR, hser, two_mul, map_add, mul_add, two_mul]

end OrderAndDoubleAngle

section ErrataCounterexamples

private lemma apostolBernoulli_one_neg_one_one_eval (n : ℕ) (x : ℚ) :
    apostolBernoulli (1 : ℚ) (-1) 1 n x = (Polynomial.bernoulli n).eval x := by
  rw [apostolBernoulli_one_neg_one_one, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]

private lemma bernoulli_two_val : _root_.bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]

private lemma bernoulli_coeff_mul_factorial (r : ℕ) :
    algebraMap ℚ ℚ (r ! : ℚ) * PowerSeries.coeff r (_root_.bernoulliPowerSeries ℚ) =
      _root_.bernoulli r := by
  rw [_root_.bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp only [eq_ratCast, Rat.cast_id]
  have hne : (r ! : ℚ) ≠ 0 := by positivity
  field_simp

private lemma cos_coeff_mul_factorial (k : ℕ) (z : ℚ) :
    algebraMap ℚ ℚ (k ! : ℚ) * PowerSeries.coeff k (PowerSeries.rescale z (PowerSeries.cos ℚ)) =
      if Even k then (-1 : ℚ) ^ (k / 2) * z ^ k else 0 := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_cos]
  simp only [eq_ratCast, Rat.cast_id]
  by_cases h : Even k
  · rw [ite_eq_left h, ite_eq_left h]
    have hne : (k ! : ℚ) ≠ 0 := by positivity
    field_simp
  · simp [h]

private lemma sin_coeff_mul_factorial (k : ℕ) (z : ℚ) :
    algebraMap ℚ ℚ (k ! : ℚ) * PowerSeries.coeff k (PowerSeries.rescale z (PowerSeries.sin ℚ)) =
      if Even k then 0 else (-1 : ℚ) ^ (k / 2) * z ^ k := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_sin]
  simp only [eq_ratCast, Rat.cast_id]
  by_cases h : Even k
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hne : (k ! : ℚ) ≠ 0 := by positivity
    field_simp

private lemma apostolBernoulliCos_one_neg_one_zero (n : ℕ) (z : ℚ) :
    apostolBernoulliCos (1 : ℚ) (-1) 1 n 0 z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℚ) * _root_.bernoulli r *
          (if Even (n - r) then (-1 : ℚ) ^ ((n - r) / 2) * z ^ (n - r) else 0) := by
  rw [apostolBernoulliCos_def, apostolBernoulliCosPoly_def, pow_one, apostolKernel_one_neg_one,
    eval_zero_derivAction_X_pow, factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bernoulli_coeff_mul_factorial, cos_coeff_mul_factorial]

private lemma apostolBernoulliSin_one_neg_one_zero (n : ℕ) (z : ℚ) :
    apostolBernoulliSin (1 : ℚ) (-1) 1 n 0 z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℚ) * _root_.bernoulli r *
          (if Even (n - r) then 0 else (-1 : ℚ) ^ ((n - r) / 2) * z ^ (n - r)) := by
  rw [apostolBernoulliSin_def, apostolBernoulliSinPoly_def, pow_one, apostolKernel_one_neg_one,
    eval_zero_derivAction_X_pow, factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bernoulli_coeff_mul_factorial, sin_coeff_mul_factorial]

/-- Counterexample refuting the literal left-hand side `x + k` in the `k = x` remark after
equation (3.5) (`n = 1, x = 0, k = 1, y = 0, z = 0, v = 1, λ = 1, μ = -1, U = 1`). -/
theorem paramApostolBernoulliCos_add_ne_add_self_typo :
    paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 1 (0 + 1) 0 0 ≠
      ∑ r ∈ Finset.range 2,
        (Nat.choose 1 r : ℚ) *
          paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 (1 - r) 0 0 0 *
          (0 : ℚ) ^ r := by
  simp only [paramApostolBernoulliCos_one, apostolBernoulliCos_zero_param,
    apostolBernoulli_one_neg_one_one_eval, Finset.sum_range_succ, Finset.sum_range_zero,
    Polynomial.bernoulli_one]
  norm_num

/-- Counterexample refuting the literal left-hand side `x + k` in the `k = 1` remark after
equation (3.5) (`n = 1, x = 0, k = 2, y = 0, z = 0, v = 1, λ = 1, μ = -1, U = 1`). -/
theorem paramApostolBernoulliCos_add_ne_add_one_typo :
    paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 1 (0 + 2) 0 0 ≠
      ∑ r ∈ Finset.range 2,
        (Nat.choose 1 r : ℚ) *
          paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 (1 - r) 0 0 0 := by
  simp only [paramApostolBernoulliCos_one, apostolBernoulliCos_zero_param,
    apostolBernoulli_one_neg_one_one_eval, Finset.sum_range_succ, Finset.sum_range_zero,
    Polynomial.bernoulli_one]
  norm_num

/-- Counterexample refuting literal equation (3.7) (which carries index `n` instead of `n + r`
on the left-hand side) on `ℚ` with `U = 1, λ = 1, μ = -1, v = 1, n = 0, r = 1, x = 0, w = 1,
z = 0`. -/
theorem paramApostolBernoulliCos_eq_double_sum_counterexample :
    paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 0 1 0 0 ≠
      ∑ l ∈ Finset.range 1, ∑ m ∈ Finset.range 2,
        (Nat.choose 0 l : ℚ) * (Nat.choose 1 m : ℚ) * ((1 : ℚ) - 0) ^ (l + m) *
          paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 (0 + 1 - l - m) 0 0 0 := by
  simp only [paramApostolBernoulliCos_one, apostolBernoulliCos_zero_param,
    apostolBernoulli_one_neg_one_one_eval, Finset.sum_range_succ, Finset.sum_range_zero,
    Polynomial.bernoulli_zero]
  norm_num

/-- Counterexample refuting the `z`-retention in the remark following equation (3.7) (`z = 1`
kept on the left-hand side while omitted on the right-hand side, at `n = 2, r = 0, w = 0, x = 0,
v = 1, λ = 1, μ = -1, U = 1`). -/
theorem paramApostolBernoulliCos_remark_z_ne_zero_counterexample :
    paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 2 (0 + 0) 0 1 ≠
      ∑ l ∈ Finset.range 3, ∑ m ∈ Finset.range 1,
        (Nat.choose 2 l : ℚ) * (Nat.choose 0 m : ℚ) * (0 : ℚ) ^ (l + m) *
          paramApostolBernoulli (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 (2 + 0 - l - m) 0 0 := by
  simp only [paramApostolBernoulliCos_one, paramApostolBernoulli_one, add_zero,
    apostolBernoulliCos_one_neg_one_zero, apostolBernoulli_one_neg_one_one_eval,
    Polynomial.bernoulli_eval_zero, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [bernoulli_two_val]

/-- Counterexample refuting literal equation (3.15) (which prints both right-hand side indices
as `r` instead of `r` and `n - r`) on `ℚ` with `U = 1, λ = 1, μ = -1, v = 1, b = 1, n = 2,
x = 0, y = 0, z = 1`. -/
theorem sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_paper_ne :
    ∑ r ∈ Finset.range 3,
        (Nat.choose 2 r : ℚ) * apostolBernoulli (1 : ℚ) (-1) 1 (2 - r) 0 *
          paramApostolBernoulliSin (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 r 0 0 (2 * 1) ≠
      2 * ∑ r ∈ Finset.range 3,
        (Nat.choose 2 r : ℚ) * apostolBernoulliSin (1 : ℚ) (-1) 1 r 0 1 *
          paramApostolBernoulliCos (fun _ ↦ (1 : ℚ⟦X⟧)) 1 (-1) 1 r 0 0 1 := by
  simp only [paramApostolBernoulliSin_one, paramApostolBernoulliCos_one,
    apostolBernoulli_one_neg_one_one_eval, Polynomial.bernoulli_eval_zero,
    apostolBernoulliSin_one_neg_one_zero, apostolBernoulliCos_one_neg_one_zero,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [bernoulli_two_val]

end ErrataCounterexamples

end ApostolBernoulli

end Papers.arxiv_2110_09411
