module

/- Source paper attribution (adapted work):
   Adapted from: N. Uday Kiran, "An Algebraic Approach to q-Partial Fractions and
   Sylvester Denumerants", arXiv:2104.10989, https://arxiv.org/abs/2104.10989
   (The Ramanujan Journal, DOI: 10.1007/s11139-022-00595-z). Copyright (c) 2021-2022
   N. Uday Kiran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source work; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring

/-!
# Divided Difference Operator, Finite Fourier Series, and Binomial Identities

Formalizes the divided-difference operator `D_b`, its `1 - X ^ b` Taylor expansion, discrete
Fourier inversion on complex roots of unity, generating power series for periodic numerators,
the floor trigonometric sum, the binomial backward-difference identity, and source discrepancies.

## Main declarations

- **Divided-difference operator and `1 - X ^ b` Taylor expansion**:
  `divDiffOp`, `divDiffOp_def`, `divDiffOp_X_pow`, `divDiffOp_C`, `divDiffOp_one_eq_derivative`,
  `mod_one_sub_X_pow_X_pow`, `taylor_divDiffOp`, `eval_mod_one_sub_X_pow_of_pow_eq_one`,
  `eval_mod_one_sub_X_pow_divDiffOp`.
- **Complex roots of unity and discrete Fourier inversion**:
  `rootOfUnity`, `rootOfUnity_def`, `isPrimitiveRoot_rootOfUnity`, `sum_rootOfUnity_pow_zpow`,
  `dft_inversion_of_periodic`, `finiteFourier_eval_quotient_counterexample`,
  `finiteFourier_eval_repaired`.
- **Power series for periodic and repeated-root denominators**:
  `mk_periodic_mul_one_sub_X_pow`, `mk_choose_mul_coeff_mul_one_sub_X_pow_pow`,
  `coeff_inv_one_sub_X_pow_pow`, `gen_hij_repaired`, `gen_hij_nat_choose_counterexample`,
  `gen_hij_int_choose_counterexample`.
- **Floor trigonometric sum**:
  `mod_div_eq_trig_sum`, `floor_div_eq_trig_sum`, `floor_div_trig_sum_sign_counterexample`.
- **Binomial backward-difference identity**:
  `sum_choose_neg_one_pow_mul_sub_pow_eq_zero`,
  `sum_choose_neg_one_pow_mul_sub_pow_eq_factorial`.

## Source correspondence

From `main.tex`: Section 3.2 (`\label{subsec_dft}`,
lines 766–851: discrete Fourier inversion, `\ref{finite_FS}`, `D_b`, `Theorem \ref{taylor_Dm}`,
`X ^ k rem (1 - X ^ b)`, line 839, `\ref{gen_hij}`, `\ref{zero_term}`); Sections 5.1 & 7.2
(lines 982, 1362, 1366–1369); and Section 7.3 (`\ref{bionomial_id}`, line 1442).

## Formalization Notes

1. `\ref{finite_FS}` (line 781) replaces `h(\xi_b^j)` by `f(\xi_b^j)/g(\xi_b^j)` at `j = 0`,
   whereas `\Psi_b(1) = b ≠ 0` (`finiteFourier_eval_quotient_counterexample`,
   `finiteFourier_eval_repaired`).
2. `\ref{gen_hij}` and `\ref{zero_term}` (lines 845–850) omit `b ∣ n'` and invert the signs in
   the binomial parameters of `(1 - x^b)^{-l}` (`coeff_inv_one_sub_X_pow_pow`,
   `gen_hij_nat_choose_counterexample`, `gen_hij_int_choose_counterexample`, `gen_hij_repaired`).
3. Line 1367 writes `+ 1/2` in place of `- 1/2` (`floor_div_trig_sum_sign_counterexample`,
   `floor_div_eq_trig_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2104_10989

open scoped BigOperators

section DivDiff

open Polynomial

/-- The divided-difference linear operator `D_b` on `K[X]`, mapping `X ^ k` to
`(k / b : K) • X ^ (k - b)` when `b ≤ k` and `0` otherwise. -/
noncomputable def divDiffOp (K : Type*) [Field K] (b : ℕ) : K[X] →ₗ[K] K[X] :=
  lsum fun k ↦ monomial (k - b) ∘ₗ DistribSMul.toLinearMap K K (if b ≤ k then k / b else 0)

theorem divDiffOp_def (K : Type*) [Field K] (b : ℕ) :
    divDiffOp K b = lsum fun k ↦
      monomial (k - b) ∘ₗ DistribSMul.toLinearMap K K (if b ≤ k then k / b else 0) := rfl

@[simp, grind =]
theorem divDiffOp_X_pow (K : Type*) [Field K] (b k : ℕ) :
    divDiffOp K b (X ^ k) = if b ≤ k then ((k / b : ℕ) : K) • X ^ (k - b) else 0 := by
  have hsum := sum_monomial_index (n := k) (a := (1 : K)) (f := fun n r ↦
    (monomial (n - b) ∘ₗ DistribSMul.toLinearMap K K (if b ≤ n then n / b else 0)) r) (by simp)
  rw [divDiffOp_def, ← monomial_one_right_eq_X_pow, lsum_apply, hsum]
  simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
  split_ifs with h <;> simp [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]

@[simp]
theorem divDiffOp_C (K : Type*) [Field K] (b : ℕ) (a : K) : divDiffOp K b (C a) = 0 := by
  rw [← mul_one (C a), ← pow_zero (X : K[X]), ← smul_eq_C_mul, map_smul, divDiffOp_X_pow]; simp

/-- When `b = 1`, `divDiffOp K 1` agrees with standard polynomial differentiation. -/
theorem divDiffOp_one_eq_derivative (K : Type*) [Field K] :
    divDiffOp K 1 = Polynomial.derivative := by
  apply LinearMap.ext; intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, divDiffOp_X_pow,
      derivative_X_pow]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.div_one,
        Nat.add_one_sub_one, smul_eq_C_mul, Nat.cast_add, Nat.cast_one]

/-- The remainder of `X ^ k` modulo `1 - X ^ b` is `X ^ (k % b)` for `1 ≤ b`. -/
theorem mod_one_sub_X_pow_X_pow {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    (X ^ k : K[X]) % (1 - X ^ b) = X ^ (k % b) := by
  have hne : (1 - X ^ b : K[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff b) h
    have hb0 : b ≠ 0 := by omega
    rw [coeff_sub, coeff_one, coeff_X_pow] at hc; simp [hb0] at hc
  have hdeg_b : (1 - X ^ b : K[X]).degree = b := by
    rw [sub_eq_add_neg, add_comm, degree_add_eq_left_of_degree_lt (by
      rw [degree_neg, degree_X_pow, degree_one]; exact WithBot.coe_lt_coe.mpr hb),
      degree_neg, degree_X_pow]
  have hdvd : (1 - X ^ b : K[X]) ∣ X ^ k - X ^ (k % b) := by
    nth_rw 1 [(Nat.div_add_mod k b).symm]; rw [pow_add, pow_mul, ← sub_one_mul]
    have hd := sub_dvd_pow_sub_pow (X ^ b : K[X]) 1 (k / b); rw [one_pow] at hd
    exact dvd_mul_of_dvd_left (neg_dvd.mp (by simpa [neg_sub] using hd)) (X ^ (k % b))
  rw [mod_eq_of_dvd_sub hdvd, mod_eq_self_iff hne, degree_X_pow, hdeg_b]
  exact WithBot.coe_lt_coe.mpr (Nat.mod_lt k hb)

private theorem smul_mod_eq {K : Type*} [Field K] (c : K) (p q : K[X]) :
    (c • p) % q = c • (p % q) := by
  by_cases hq : q = 0
  · simp [hq]
  have hdvd : q ∣ c • p - c • (p % q) := by
    rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right
      ⟨p / q, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p q)).symm⟩ (C c)
  rw [mod_eq_of_dvd_sub hdvd, mod_eq_self_iff hq]
  exact (degree_smul_le c _).trans_lt (degree_mod_lt p hq)

private theorem divDiffOp_pow_X_pow {K : Type*} [Field K] {b c : ℕ}
    (hb : 1 ≤ b) (hc : c < b) (a j : ℕ) :
    (divDiffOp K b ^ j) (X ^ (a * b + c)) = (a.descFactorial j : K) • X ^ ((a - j) * b + c) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, divDiffOp_X_pow]
    cases a with
    | zero => simp [not_le.mpr hc]
    | succ a =>
      have hle : b ≤ (a + 1) * b + c := by nlinarith
      have hdiv : ((a + 1) * b + c) / b = a + 1 := by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]
      split_ifs
      rw [hdiv, show (a + 1) * b + c - b = a * b + c by rw [Nat.succ_mul]; omega, map_smul, ih a,
        smul_smul, ← Nat.cast_mul, Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]

private theorem taylor_divDiffOp_X_pow {K : Type*} [Field K] [CharZero K]
    {b r : ℕ} (hb : 1 ≤ b) {k : ℕ} (hk : k < r * b) :
    (X ^ k : K[X]) = ∑ j ∈ Finset.range r, C (((-1 : K) ^ j) / (j.factorial : K)) *
      (((divDiffOp K b ^ j) (X ^ k)) % (1 - X ^ b)) * (1 - X ^ b) ^ j := by
  set a := k / b; set c := k % b
  have hc : c < b := Nat.mod_lt k hb
  have ha : a < r := (Nat.div_lt_iff_lt_mul hb).mpr hk
  have hk_eq : k = a * b + c := by rw [mul_comm]; exact (Nat.div_add_mod k b).symm
  have hterm : ∀ j ∈ Finset.range r, C (((-1 : K) ^ j) / (j.factorial : K)) *
      (((divDiffOp K b ^ j) (X ^ k)) % (1 - X ^ b)) * (1 - X ^ b) ^ j =
      (X ^ c : K[X]) * (C (((-1 : K) ^ j) * (a.choose j : K)) * (1 - X ^ b) ^ j) := fun j _ ↦ by
    rw [hk_eq, divDiffOp_pow_X_pow hb hc a j, smul_mod_eq, mod_one_sub_X_pow_X_pow hb,
      mul_comm (a - j) b, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, smul_eq_C_mul,
      ← mul_assoc (C _), ← C.map_mul]
    have hfac : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hdesc : (a.descFactorial j : K) = (j.factorial : K) * (a.choose j : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a j
    rw [show ((-1 : K) ^ j / (j.factorial : K)) * (a.descFactorial j : K) =
      (-1 : K) ^ j * (a.choose j : K) by rw [hdesc]; field_simp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ha)) fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [Nat.choose_eq_zero_of_lt hj]]
  have hbinom : (1 - (1 - X ^ b : K[X])) ^ a = ∑ j ∈ Finset.range (a + 1),
      C (((-1 : K) ^ j) * (a.choose j : K)) * (1 - X ^ b : K[X]) ^ j := by
    nth_rw 1 [sub_eq_neg_add]; rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, C.map_mul, C.map_pow, C_neg, C_1, C_eq_natCast]; ring
  rw [← hbinom, sub_sub_cancel, ← pow_mul, mul_comm b a, ← pow_add, add_comm, ← hk_eq]

/-- `1 - X ^ b` Taylor expansion for polynomials of degree strictly less than `r * b`:
every polynomial `h` with `h.degree < r * b` expands as
`∑ j ∈ range r, ((-1)^j / j!) * ((D_b^j h) % (1 - X^b)) * (1 - X^b)^j`. -/
theorem taylor_divDiffOp {K : Type*} [Field K] [CharZero K] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 1 ≤ r) (h : K[X]) (hh : h.degree < ((r * b : ℕ) : WithBot ℕ)) :
    h = ∑ j ∈ Finset.range r, C (((-1 : K) ^ j) / (j.factorial : K)) *
      (((divDiffOp K b ^ j) h) % (1 - X ^ b)) * (1 - X ^ b) ^ j := by
  have hnat : h.natDegree < r * b := by
    by_cases h0 : h = 0
    · simp [h0, Nat.mul_pos hr hb]
    · exact (natDegree_lt_iff_degree_lt h0).mpr hh
  have hdecomp : h = ∑ k ∈ Finset.range (r * b), h.coeff k • (X ^ k : K[X]) := by
    conv_lhs => rw [as_sum_range' h (r * b) hnat]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  have hmod_sum : ∀ (s : Finset ℕ) (f : ℕ → K[X]) (q : K[X]),
      (∑ i ∈ s, f i) % q = ∑ i ∈ s, (f i % q) := by
    classical
    intro s f q; induction s using Finset.induction_on with
    | empty => simp [EuclideanDomain.zero_mod]
    | insert a s ha ih => rw [Finset.sum_insert ha, add_mod, ih, Finset.sum_insert ha]
  conv_lhs => rw [hdecomp]
  conv_rhs => arg 2; ext j; rw [hdecomp, map_sum, hmod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hinner : ∀ j ∈ Finset.range r, C (((-1 : K) ^ j) / (j.factorial : K)) *
      (((divDiffOp K b ^ j) (h.coeff k • (X ^ k : K[X]))) % (1 - X ^ b)) * (1 - X ^ b) ^ j =
      h.coeff k • (C (((-1 : K) ^ j) / (j.factorial : K)) *
        (((divDiffOp K b ^ j) (X ^ k)) % (1 - X ^ b)) * (1 - X ^ b) ^ j) := fun j _ ↦ by
    rw [map_smul, smul_mod_eq, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum,
    ← taylor_divDiffOp_X_pow hb (Finset.mem_range.mp hk)]

/-- Reducing modulo `1 - X ^ b` preserves evaluation at any `b`-th root of unity. -/
theorem eval_mod_one_sub_X_pow_of_pow_eq_one {K : Type*} [Field K] (p : K[X])
    {b : ℕ} {ζ : K} (hζ : ζ ^ b = 1) : (p % (1 - X ^ b)).eval ζ = p.eval ζ :=
  eval_mod_eq_self_of_root (by simp [hζ])

/-- Evaluation of `(D_b^j h) % (1 - X ^ b)` at any `b`-th root of unity `ζ` equals
`(D_b^j h).eval ζ`. -/
theorem eval_mod_one_sub_X_pow_divDiffOp {K : Type*} [Field K] (h : K[X]) (b j : ℕ)
    {ζ : K} (hζ : ζ ^ b = 1) :
    (((divDiffOp K b ^ j) h) % (1 - X ^ b)).eval ζ = ((divDiffOp K b ^ j) h).eval ζ :=
  eval_mod_one_sub_X_pow_of_pow_eq_one ((divDiffOp K b ^ j) h) hζ

end DivDiff

section ComplexPart

open Complex Polynomial

/-- The standard `b`-th primitive complex root of unity `exp (2 * π * I / b)`. -/
noncomputable def rootOfUnity (b : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / b)

theorem rootOfUnity_def (b : ℕ) :
    rootOfUnity b = Complex.exp (2 * Real.pi * Complex.I / b) := rfl

@[simp]
theorem rootOfUnity_one : rootOfUnity 1 = 1 := by
  rw [rootOfUnity_def, Nat.cast_one, div_one, Complex.exp_two_pi_mul_I]

@[simp]
theorem rootOfUnity_two : rootOfUnity 2 = -1 := by
  rw [rootOfUnity_def, show (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]

@[simp]
theorem rootOfUnity_ne_zero (b : ℕ) : rootOfUnity b ≠ 0 := Complex.exp_ne_zero _

/-- For `1 ≤ b`, `rootOfUnity b` is a primitive `b`-th root of unity. -/
theorem isPrimitiveRoot_rootOfUnity {b : ℕ} (hb : 1 ≤ b) :
    IsPrimitiveRoot (rootOfUnity b) b := Complex.isPrimitiveRoot_exp b (Nat.ne_of_gt hb)

theorem rootOfUnity_pow {b : ℕ} (hb : 1 ≤ b) : rootOfUnity b ^ b = 1 :=
  (isPrimitiveRoot_rootOfUnity hb).pow_eq_one

/-- Root-of-unity orthogonality: for `1 ≤ b` and `k : ℤ`, summing `(rootOfUnity b) ^ (k * j)`
over `0 ≤ j < b` gives `b` when `(b : ℤ) ∣ k` and `0` otherwise. -/
theorem sum_rootOfUnity_pow_zpow {b : ℕ} (hb : 1 ≤ b) (k : ℤ) :
    ∑ j ∈ Finset.range b, (rootOfUnity b) ^ (k * (j : ℤ)) =
      if (b : ℤ) ∣ k then (b : ℂ) else 0 := by
  have hζ := isPrimitiveRoot_rootOfUnity hb; set z : ℂ := rootOfUnity b ^ k
  simp_rw [fun j : ℕ ↦ show (rootOfUnity b) ^ (k * (j : ℤ)) = z ^ j by rw [zpow_mul, zpow_natCast]]
  split_ifs with hdvd
  · have hz1 : z = 1 := (hζ.zpow_eq_one_iff_dvd k).mpr hdvd; simp [hz1]
  · have hz1 : z ≠ 1 := fun h ↦ hdvd ((hζ.zpow_eq_one_iff_dvd k).mp h)
    have hzb : z ^ b = 1 := by
      change (rootOfUnity b ^ k) ^ (b : ℕ) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    exact (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hzb, sub_self] :
      (z - 1) * ∑ j ∈ Finset.range b, z ^ j = 0)).resolve_left (sub_ne_zero.mpr hz1)

private theorem periodic_add_mul {b : ℕ} (a : ℤ → ℂ) (ha : ∀ t : ℤ, a (t + b) = a t)
    (m t : ℤ) : a (t + m * b) = a t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show t + ((k : ℤ) + 1) * b = (t + (k : ℤ) * b) + b by ring, ha, ih]
  | pred k ih =>
    rw [← ha (t + (-(k : ℤ) - 1) * b),
      show t + (-(k : ℤ) - 1) * b + b = t + -(k : ℤ) * b by ring, ih]

/-- Discrete Fourier inversion for a `b`-periodic sequence `a : ℤ → ℂ` with generating
numerator `h = ∑ j ∈ range b, C (a j) * X ^ j`. -/
theorem dft_inversion_of_periodic {b : ℕ} (hb : 1 ≤ b) (a : ℤ → ℂ)
    (ha : ∀ t : ℤ, a (t + b) = a t) (h : ℂ[X])
    (hh : h = ∑ j ∈ Finset.range b, C (a j) * X ^ j) (n : ℤ) :
    a n = (b : ℂ)⁻¹ *
      ∑ j ∈ Finset.range b, h.eval (rootOfUnity b ^ j) * rootOfUnity b ^ (-n * (j : ℤ)) := by
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have heval : ∀ j : ℕ, h.eval (rootOfUnity b ^ j) * rootOfUnity b ^ (-n * (j : ℤ)) =
      ∑ k ∈ Finset.range b, a k * rootOfUnity b ^ (((k : ℤ) - n) * (j : ℤ)) := fun j ↦ by
    rw [hh, eval_finsetSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_assoc]; congr 1
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ (rootOfUnity_ne_zero b)]; congr 1; push_cast; ring
  simp_rw [heval]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_rootOfUnity_pow_zpow hb]
  have hbZ : (0 : ℤ) < b := Int.natCast_pos.mpr hb
  set k₀ : ℕ := (n % (b : ℤ)).toNat
  have hk₀_cast : (k₀ : ℤ) = n % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (Int.ne_of_gt hbZ))
  have hk₀_mem : k₀ ∈ Finset.range b :=
    Finset.mem_range.mpr (Int.ofNat_lt.mp (hk₀_cast ▸ Int.emod_lt_of_pos n hbZ))
  have hdvd_iff : ∀ k ∈ Finset.range b, (b : ℤ) ∣ ((k : ℤ) - n) ↔ k = k₀ := fun k hk ↦ by
    have hk_lt : (k : ℤ) < b := Int.ofNat_lt.mpr (Finset.mem_range.mp hk)
    refine ⟨fun hdvd ↦ Int.ofNat.inj ?_, fun heq ↦ heq ▸ ⟨-(n / b),
      by linarith [Int.emod_add_mul_ediv n b]⟩⟩
    have hk_mod : (k : ℤ) % b = n % b := by
      rw [show (k : ℤ) = ((k : ℤ) - n) + n by ring, Int.add_emod,
        Int.emod_eq_zero_of_dvd hdvd, zero_add, Int.emod_emod]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg k) hk_lt).symm.trans (hk_mod.trans hk₀_cast.symm)
  have hsingle : (∑ k ∈ Finset.range b, a k * if (b : ℤ) ∣ ((k : ℤ) - n) then (b : ℂ) else 0) =
      a k₀ * (b : ℂ) := by
    rw [Finset.sum_eq_single k₀]
    · simp [(hdvd_iff k₀ hk₀_mem).mpr rfl]
    · intro k hk hne; simp [mt (hdvd_iff k hk).mp hne]
    · intro hk₀_not; exact absurd hk₀_mem hk₀_not
  rw [hsingle, mul_comm (a k₀) (b : ℂ), ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  nth_rw 1 [show n = (k₀ : ℤ) + (n / b) * b by linarith [Int.emod_add_mul_ediv n b]]
  exact periodic_add_mul a ha (n / b) k₀

/-- Counterexample showing that evaluating `h = f % (1 + X)` at `j = 0` (`ξ_b^0 = 1`) differs
in general from `f(1) / g(1)` because `1` is not a root of `\Psi_b(x)` (for `f = X, g = 1, b = 2,
n = 0`). -/
theorem finiteFourier_eval_quotient_counterexample :
    let f : ℂ[X] := X; let g : ℂ[X] := 1; let h : ℂ[X] := f % (1 + X)
    (2 : ℂ)⁻¹ *
        ∑ j ∈ Finset.range 2, h.eval (rootOfUnity 2 ^ j) * rootOfUnity 2 ^ (-(0 : ℤ) * j) ≠
      (2 : ℂ)⁻¹ *
        ∑ j ∈ Finset.range 2,
          (f.eval (rootOfUnity 2 ^ j) / g.eval (rootOfUnity 2 ^ j)) *
            rootOfUnity 2 ^ (-(0 : ℤ) * j) := by
  intro f g h
  have h1X : (1 + X : ℂ[X]) ≠ 0 := fun hz ↦ by
    have := congrArg (eval 0) hz; simp at this
  have hdeg : (-1 : ℂ[X]).degree < (1 + X : ℂ[X]).degree := by
    rw [degree_neg, degree_one, show (1 + X : ℂ[X]).degree = 1 from by
      rw [add_comm]; exact degree_X_add_C 1]; exact zero_lt_one
  have hh : h = (-1 : ℂ[X]) := by
    change (X : ℂ[X]) % (1 + X) = -1
    rw [mod_eq_of_dvd_sub (q := 1 + X) (p₂ := -1) ⟨1, by ring⟩, (mod_eq_self_iff h1X).mpr hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, rootOfUnity_two, hh, f, g, eval_neg, eval_one, eval_X]; norm_num

/-- Repaired finite Fourier inversion formula for `h = (f * α) % Ψ_b(X)` with
`α * g + β * Ψ_b(X) = 1`, keeping `h.eval 1` at `j = 0` and `(f.eval / g.eval)(ξ_b^j)` for
`1 ≤ j < b`. -/
theorem finiteFourier_eval_repaired {b : ℕ} (hb : 1 ≤ b) (f g h α β : ℂ[X])
    (hαβ : α * g + β * (∑ i ∈ Finset.range b, X ^ i) = 1)
    (hh : h = (f * α) % (∑ i ∈ Finset.range b, X ^ i)) (n : ℤ) :
    (b : ℂ)⁻¹ *
        ∑ j ∈ Finset.range b, h.eval (rootOfUnity b ^ j) * rootOfUnity b ^ (-n * (j : ℤ)) =
      (b : ℂ)⁻¹ * (h.eval 1 +
        ∑ j ∈ Finset.Ico 1 b,
          (f.eval (rootOfUnity b ^ j) / g.eval (rootOfUnity b ^ j)) *
            rootOfUnity b ^ (-n * (j : ℤ))) := by
  have hb_pos : 0 < b := hb; congr 1
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb_pos (fun j ↦
    h.eval (rootOfUnity b ^ j) * rootOfUnity b ^ (-n * (j : ℤ)))]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, mul_one]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
  have hζ := isPrimitiveRoot_rootOfUnity hb
  have hne1 : rootOfUnity b ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2
  have hpowb : (rootOfUnity b ^ j) ^ b = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hpsi : (∑ i ∈ Finset.range b, X ^ i : ℂ[X]).eval (rootOfUnity b ^ j) = 0 := by
    simp only [eval_finsetSum, eval_pow, eval_X]
    exact (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hpowb, sub_self] :
      (rootOfUnity b ^ j - 1) * ∑ i ∈ Finset.range b, (rootOfUnity b ^ j) ^ i = 0)).resolve_left
      (sub_ne_zero.mpr hne1)
  have hbez := congrArg (eval (rootOfUnity b ^ j)) hαβ
  simp only [eval_add, eval_mul, hpsi, mul_zero, add_zero, eval_one] at hbez
  have hmod : h.eval (rootOfUnity b ^ j) = (f * α).eval (rootOfUnity b ^ j) := by
    rw [hh]; exact eval_mod_eq_self_of_root hpsi
  have hg0 : g.eval (rootOfUnity b ^ j) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hbez; exact one_ne_zero hbez.symm
  congr 1; rw [hmod, eval_mul, eq_div_iff hg0]
  linear_combination f.eval (rootOfUnity b ^ j) * hbez

end ComplexPart

section PowerSeriesPart

open PowerSeries
open scoped Polynomial

private theorem mk_periodic_mul_one_sub_X_pow_ring {R : Type*} [CommRing R] {b : ℕ}
    (hb : 1 ≤ b) (a : ℤ → R) (ha : ∀ t : ℤ, a (t + b) = a t) (h : R[X])
    (hh : h = ∑ j ∈ Finset.range b, Polynomial.C (a j) * Polynomial.X ^ j) :
    (PowerSeries.mk fun n : ℕ ↦ a n) * (1 - X ^ b : PowerSeries R) = (h : PowerSeries R) := by
  have hdeg : h.natDegree < b := by
    by_cases h0 : h = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hb
    refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_; rw [hh]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (WithBot.bot_lt_coe b)).mpr fun j hj ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
  ext m; rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', Polynomial.coeff_coe]
  by_cases hm : b ≤ m
  · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hm)
    simp only [hm, ↓reduceIte, coeff_mk, hzero]
    nth_rw 1 [show (m : ℤ) = ((m - b : ℕ) : ℤ) + b by omega]
    rw [ha ((m - b : ℕ) : ℤ), sub_self]
  · have hlt : m < b := Nat.lt_of_not_ge hm
    simp only [hm, ↓reduceIte, sub_zero, hh, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range b, (Polynomial.C (a j) * Polynomial.X ^ j).coeff m =
        if j = m then a j else 0 := fun j _ ↦ by
      rw [Polynomial.coeff_C_mul_X_pow]; by_cases hmj : m = j <;> simp [hmj, eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_range, hlt]

/-- Generating function identity for a `b`-periodic sequence `a : ℤ → ℂ` with polynomial
numerator `h = ∑ j ∈ range b, C (a j) * X ^ j`. -/
theorem mk_periodic_mul_one_sub_X_pow {b : ℕ} (hb : 1 ≤ b) (a : ℤ → ℂ)
    (ha : ∀ t : ℤ, a (t + b) = a t) (h : ℂ[X])
    (hh : h = ∑ j ∈ Finset.range b, Polynomial.C (a j) * Polynomial.X ^ j) :
    (PowerSeries.mk fun n : ℕ ↦ a n) * (1 - X ^ b : PowerSeries ℂ) = (h : PowerSeries ℂ) :=
  mk_periodic_mul_one_sub_X_pow_ring hb a ha h hh

private theorem mk_choose_mul_coeff_ring {R : Type*} [CommRing R] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 1 ≤ r) (h : R[X]) (hh : h.natDegree < b) :
    (PowerSeries.mk fun t : ℕ ↦
        (Nat.choose (t / b + r - 1) (r - 1) : R) * h.coeff (t % b)) *
      (1 - X ^ b : PowerSeries R) ^ r = (h : PowerSeries R) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  induction r' with
  | zero =>
    simp only [pow_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    let a : ℤ → R := fun t ↦ h.coeff (t % (b : ℤ)).toNat
    have ha : ∀ t : ℤ, a (t + b) = a t := fun t ↦ by simp [a]
    have hh_sum : h = ∑ j ∈ Finset.range b, Polynomial.C (a j) * Polynomial.X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range' h b hh]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; congr 2
      simp [a, Int.emod_eq_of_lt (Int.natCast_nonneg j) (Int.ofNat_lt.mpr (Finset.mem_range.mp hj))]
    have hmk : (PowerSeries.mk fun t : ℕ ↦ h.coeff (t % b)) = PowerSeries.mk fun n : ℕ ↦ a n := by
      ext t; have ht : ((t : ℤ) % (b : ℤ)).toNat = t % b := by omega
      simp [a, ht]
    rw [hmk]; exact mk_periodic_mul_one_sub_X_pow_ring hb a ha h hh_sum
  | succ k ih =>
    have h1 : (fun t : ℕ ↦ (Nat.choose (t / b + (k + 1).succ - 1) ((k + 1).succ - 1) : R) *
        h.coeff (t % b)) = fun t : ℕ ↦ (Nat.choose (t / b + (k + 1)) (k + 1) : R) *
        h.coeff (t % b) := by
      funext t; simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel]
    have h2 : (fun t : ℕ ↦ (Nat.choose (t / b + k.succ - 1) (k.succ - 1) : R) *
        h.coeff (t % b)) = fun t : ℕ ↦ (Nat.choose (t / b + k) k : R) * h.coeff (t % b) := by
      funext t; simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel]
    have hstep : (PowerSeries.mk fun t : ℕ ↦ (Nat.choose (t / b + (k + 1)) (k + 1) : R) *
          h.coeff (t % b)) * (1 - X ^ b : PowerSeries R) =
        PowerSeries.mk fun t : ℕ ↦ (Nat.choose (t / b + k) k : R) * h.coeff (t % b) := by
      ext t; rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_mk, coeff_mk]
      split_ifs with ht
      · have ht_div : t / b = (t - b) / b + 1 := by
          rw [← Nat.sub_add_cancel ht, Nat.add_div_right _ hb]; simp [Nat.sub_add_cancel ht]
        have ht_mod : (t - b) % b = t % b := by
          rw [← Nat.sub_add_cancel ht, Nat.add_mod_right]; simp [Nat.sub_add_cancel ht]
        have hch : (t / b + (k + 1)).choose (k + 1) =
            ((t - b) / b + (k + 1)).choose k + ((t - b) / b + (k + 1)).choose (k + 1) := by
          rw [ht_div, Nat.add_right_comm ((t - b) / b) 1 (k + 1)]
          exact Nat.choose_succ_succ ((t - b) / b + (k + 1)) k
        rw [ht_mod, hch, Nat.cast_add, ht_div, Nat.add_right_comm ((t - b) / b) 1 k,
          ← Nat.add_assoc]; ring
      · simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge ht)]
    rw [h1, pow_succ', ← mul_assoc, hstep, ← h2]; exact ih (Nat.succ_pos k)

/-- Power series expansion of `h(X) / (1 - X ^ b) ^ r` for `1 ≤ b`, `1 ≤ r`, and
`h.natDegree < b`. -/
theorem mk_choose_mul_coeff_mul_one_sub_X_pow_pow {b r : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r)
    (h : ℂ[X]) (hh : h.natDegree < b) :
    (PowerSeries.mk fun t : ℕ ↦
        (Nat.choose (t / b + r - 1) (r - 1) : ℂ) * h.coeff (t % b)) *
      ((1 - Polynomial.X ^ b) ^ r : ℂ[X]) = (h : PowerSeries ℂ) := by
  have hcoe : (((1 - Polynomial.X ^ b) ^ r : ℂ[X]) : PowerSeries ℂ) =
      (1 - X ^ b : PowerSeries ℂ) ^ r := by
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcoe]; exact mk_choose_mul_coeff_ring hb hr h hh

/-- Exact coefficient formula for `(1 - X ^ b) ^ (-l)` as a formal power series over any field:
the `n'`-th coefficient is `Nat.choose (n' / b + l - 1) (l - 1)` when `b ∣ n'` and `0`
otherwise. -/
theorem coeff_inv_one_sub_X_pow_pow {K : Type*} [Field K] {b l : ℕ}
    (hb : 1 ≤ b) (hl : 1 ≤ l) (n' : ℕ) :
    (((1 - X ^ b : PowerSeries K) ^ l)⁻¹).coeff n' =
      if b ∣ n' then (Nat.choose (n' / b + l - 1) (l - 1) : K) else 0 := by
  have hbase := mk_choose_mul_coeff_ring (R := K) hb hl (1 : K[X])
    (by rw [Polynomial.natDegree_one]; exact hb)
  have hmk : (PowerSeries.mk fun t : ℕ ↦
        (Nat.choose (t / b + l - 1) (l - 1) : K) * (1 : K[X]).coeff (t % b)) =
      PowerSeries.mk fun t : ℕ ↦
        if b ∣ t then (Nat.choose (t / b + l - 1) (l - 1) : K) else 0 := by
    ext t; simp only [coeff_mk, Polynomial.coeff_one, ← Nat.dvd_iff_mod_eq_zero]; split_ifs <;> simp
  rw [hmk, Polynomial.coe_one] at hbase
  have hb0 : (0 : ℕ) ≠ b := by omega
  have hcc : constantCoeff ((1 - X ^ b : PowerSeries K) ^ l) ≠ 0 := by
    rw [map_pow, map_sub, constantCoeff_one, ← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
    simp [hb0]
  have hinv_eq : ((1 - X ^ b : PowerSeries K) ^ l)⁻¹ = PowerSeries.mk fun t : ℕ ↦
      if b ∣ t then (Nat.choose (t / b + l - 1) (l - 1) : K) else 0 := by
    nth_rw 1 [← one_mul ((1 - X ^ b : PowerSeries K) ^ l)⁻¹, ← hbase]
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one]
  rw [hinv_eq, coeff_mk]

/-- Repaired power-series Cauchy product for `((-1)^j / j!) * h^{(j)}(x) / (1 - x^b)^{r - j}`
when `j + 1 < r`. -/
theorem gen_hij_repaired {b r j : ℕ} (hb : 1 ≤ b) (hjr : j + 1 < r) (h : ℂ[X]) :
    let h_j : ℂ[X] := ((divDiffOp ℂ b ^ j) h) % ((1 : ℂ[X]) - Polynomial.X ^ b)
    let a₁ : ℕ → ℂ := fun n' ↦
      if b ∣ n' then (Nat.choose (n' / b + (r - j - 1) - 1) ((r - j - 1) - 1) : ℂ) else 0
    let a₂ : ℕ → ℂ := fun m ↦ (b : ℂ)⁻¹ * ∑ k ∈ Finset.range b,
      h_j.eval (rootOfUnity b ^ k) * rootOfUnity b ^ (-(m : ℤ) * k)
    (PowerSeries.mk fun n : ℕ ↦ (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) *
        ∑ n' ∈ Finset.range (n + 1), a₁ n' * a₂ (n - n')) *
      (((1 : ℂ[X]) - Polynomial.X ^ b) ^ (r - j) : ℂ[X]) =
      PowerSeries.C (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) * (h_j : PowerSeries ℂ) := by
  intro h_j a₁ a₂
  have h1 : (PowerSeries.mk a₁) * (1 - X ^ b : PowerSeries ℂ) ^ (r - j - 1) = 1 := by
    have hinv := coeff_inv_one_sub_X_pow_pow (K := ℂ) hb (by omega : 1 ≤ r - j - 1)
    rw [show PowerSeries.mk a₁ = ((1 - X ^ b : PowerSeries ℂ) ^ (r - j - 1))⁻¹ by
      ext n'; rw [coeff_mk, hinv n'], PowerSeries.inv_mul_cancel]
    simp [map_pow, map_sub, Nat.ne_of_gt hb]
  have hdeg_b : ((1 : ℂ[X]) - Polynomial.X ^ b).natDegree = b := by
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hb), Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hdeg : h_j.natDegree < b :=
    (Polynomial.natDegree_mod_lt _ (fun h0 ↦ by rw [h0] at hdeg_b; omega)).trans_eq hdeg_b
  let b_seq : ℤ → ℂ := fun t ↦ h_j.coeff (t % (b : ℤ)).toNat
  have hb_per : ∀ t : ℤ, b_seq (t + b) = b_seq t := fun t ↦ by simp [b_seq]
  have hh_sum : h_j = ∑ k ∈ Finset.range b, Polynomial.C (b_seq k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' h_j b hdeg]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; congr 2
    simp [b_seq, Int.emod_eq_of_lt (Int.natCast_nonneg k)
      (Int.ofNat_lt.mpr (Finset.mem_range.mp hk))]
  have ha₂_eq : ∀ m : ℕ, a₂ m = b_seq m :=
    fun m ↦ (dft_inversion_of_periodic hb b_seq hb_per h_j hh_sum m).symm
  have h2 : PowerSeries.mk a₂ * (1 - X ^ b : PowerSeries ℂ) = (h_j : PowerSeries ℂ) := by
    rw [show PowerSeries.mk a₂ = PowerSeries.mk fun n : ℕ ↦ b_seq n by ext m; simp [ha₂_eq]]
    exact mk_periodic_mul_one_sub_X_pow hb b_seq hb_per h_j hh_sum
  have hscalar : PowerSeries.mk (fun n : ℕ ↦ (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) *
        ∑ n' ∈ Finset.range (n + 1), a₁ n' * a₂ (n - n')) =
      PowerSeries.C (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) *
        (PowerSeries.mk a₁ * PowerSeries.mk a₂) := by
    ext n; rw [coeff_mk, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ (mk a₁).coeff x * (mk a₂).coeff y)]
    simp [coeff_mk]
  have hpow : ((((1 : ℂ[X]) - Polynomial.X ^ b) ^ (r - j) : ℂ[X]) : PowerSeries ℂ) =
      ((1 - X ^ b : PowerSeries ℂ) ^ (r - j - 1) * (1 - X ^ b : PowerSeries ℂ)) := by
    conv_lhs => rw [show r - j = (r - j - 1) + 1 by omega, Polynomial.coe_pow, pow_succ]
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hscalar, hpow, show PowerSeries.C (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) *
        (PowerSeries.mk a₁ * PowerSeries.mk a₂) *
        ((1 - X ^ b : PowerSeries ℂ) ^ (r - j - 1) * (1 - X ^ b : PowerSeries ℂ)) =
      PowerSeries.C (((-1 : ℂ) ^ j) / (j.factorial : ℂ)) *
        ((PowerSeries.mk a₁ * (1 - X ^ b : PowerSeries ℂ) ^ (r - j - 1)) *
          (PowerSeries.mk a₂ * (1 - X ^ b : PowerSeries ℂ))) by ring, h1, h2, one_mul]

/-- Counterexample for `r = 2, j = 0, b = 2`: the literal `Nat.choose` expression fails at
`n' = 18` without subtraction underflow (`Nat.choose (18 / 2 - 2 - 0 - 2) (2 + 0 + 2) = 5 ≠ 1`),
and the unguarded positive-sign `Nat.choose` fails at `n' = 1` (`1 ≠ 0`) for `(1 - X ^ 2)⁻¹`. -/
theorem gen_hij_nat_choose_counterexample :
    ((Nat.choose (18 / 2 - 2 - 0 - 2) (2 + 0 + 2) : ℕ) : ℂ) ≠
        ((1 - X ^ 2 : PowerSeries ℂ)⁻¹).coeff 18 ∧
      ((Nat.choose (1 / 2 + (2 - 0 - 1) - 1) ((2 - 0 - 1) - 1) : ℕ) : ℂ) ≠
        ((1 - X ^ 2 : PowerSeries ℂ)⁻¹).coeff 1 := by
  have hc18 := coeff_inv_one_sub_X_pow_pow (K := ℂ) (b := 2) (l := 1) (by omega) le_rfl 18
  have hc1 := coeff_inv_one_sub_X_pow_pow (K := ℂ) (b := 2) (l := 1) (by omega) le_rfl 1
  simp only [pow_one] at hc18 hc1; rw [hc18, hc1]; norm_num

/-- Counterexample for `r = 2, j = 0, b = 2`: even under generalized integer binomial
coefficients (`Ring.choose`), `\binom{\lfloor n'/b \rfloor - r - j - 2}{r + j + 2}` evaluates to
`35` at both `n' = 0` and `n' = 1`, disagreeing with `(1 - X ^ 2)⁻¹`. -/
theorem gen_hij_int_choose_counterexample :
    ((Ring.choose ((0 / 2 : ℤ) - 2 - 0 - 2) (2 + 0 + 2) : ℤ) : ℂ) ≠
        ((1 - X ^ 2 : PowerSeries ℂ)⁻¹).coeff 0 ∧
      ((Ring.choose ((1 / 2 : ℤ) - 2 - 0 - 2) (2 + 0 + 2) : ℤ) : ℂ) ≠
        ((1 - X ^ 2 : PowerSeries ℂ)⁻¹).coeff 1 := by
  have hc0 := coeff_inv_one_sub_X_pow_pow (K := ℂ) (b := 2) (l := 1) (by omega) le_rfl 0
  have hc1 := coeff_inv_one_sub_X_pow_pow (K := ℂ) (b := 2) (l := 1) (by omega) le_rfl 1
  simp only [pow_one] at hc0 hc1
  have hval : Ring.choose (-4 : ℤ) 4 = 35 := by decide
  rw [hc0, hc1, show (0 / 2 : ℤ) - 2 - 0 - 2 = -4 by norm_num,
    show (1 / 2 : ℤ) - 2 - 0 - 2 = -4 by norm_num, show (2 + 0 + 2 : ℕ) = 4 by norm_num, hval]
  norm_num

end PowerSeriesPart

section ComplexTrigPart

open Complex Polynomial

private theorem sum_Ico_one_sub_rootOfUnity_inv {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, (1 - rootOfUnity n ^ j)⁻¹ = (n - 1 : ℂ) / 2 := by
  have hζ := isPrimitiveRoot_rootOfUnity hn
  have hpair : ∀ j ∈ Finset.Ico 1 n,
      (1 - rootOfUnity n ^ j)⁻¹ + (1 - rootOfUnity n ^ (n - j))⁻¹ = 1 := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    have hj1 : rootOfUnity n ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2
    have hnj1 : rootOfUnity n ^ (n - j) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hinv : rootOfUnity n ^ (n - j) = (rootOfUnity n ^ j)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hj.2.le, hζ.pow_eq_one])
    have hne : rootOfUnity n ^ j ≠ 0 := pow_ne_zero j (rootOfUnity_ne_zero n)
    have hs1 : 1 - rootOfUnity n ^ j ≠ 0 := sub_ne_zero.mpr hj1.symm
    have hs2 : 1 - (rootOfUnity n ^ j)⁻¹ ≠ 0 := sub_ne_zero.mpr (by rw [← hinv]; exact hnj1.symm)
    rw [hinv]; field_simp; ring
  have hrefl : ∑ j ∈ Finset.Ico 1 n, (1 - rootOfUnity n ^ (n - j))⁻¹ =
      ∑ j ∈ Finset.Ico 1 n, (1 - rootOfUnity n ^ j)⁻¹ :=
    Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun b hb ↦ by
        rw [Finset.mem_Ico] at hb; exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have htwo : 2 * ∑ j ∈ Finset.Ico 1 n, (1 - rootOfUnity n ^ j)⁻¹ = (n - 1 : ℂ) := by
    rw [two_mul]; nth_rw 2 [← hrefl]; rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair]
    simp [Nat.card_Ico, Nat.cast_sub hn]
  exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact htwo)

/-- Trigonometric identity for the normalized remainder `(t % n) / n` with `1 ≤ n`. -/
theorem mod_div_eq_trig_sum {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ((t % n : ℕ) : ℂ) / n = (n - 1 : ℂ) / (2 * n) - (n : ℂ)⁻¹ *
      ∑ j ∈ Finset.Ico 1 n, (rootOfUnity n ^ (-(j : ℤ) * t)) / (1 - rootOfUnity n ^ j) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hζ := isPrimitiveRoot_rootOfUnity hn
  have hred : ∀ j : ℕ,
      rootOfUnity n ^ (-(j : ℤ) * t) = rootOfUnity n ^ (-(j : ℤ) * (t % n : ℕ)) := fun j ↦ by
    have hsplit : (t : ℤ) = (t / n : ℕ) * (n : ℤ) + (t % n : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' t n).symm
    have hper : rootOfUnity n ^ ((-(j : ℤ) * (t / n : ℕ)) * (n : ℤ)) = 1 := by
      rw [mul_comm (-(j : ℤ) * (t / n : ℕ)) n, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [show -(j : ℤ) * (t : ℤ) = -(j : ℤ) * (t % n : ℕ) + (-(j : ℤ) * (t / n : ℕ)) * n by
      rw [hsplit]; ring, zpow_add₀ (rootOfUnity_ne_zero n), hper, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hred j]]
  suffices hrem : ∀ r : ℕ, r < n → (r : ℂ) / n = (n - 1 : ℂ) / (2 * n) - (n : ℂ)⁻¹ *
      ∑ j ∈ Finset.Ico 1 n, (rootOfUnity n ^ (-(j : ℤ) * r)) / (1 - rootOfUnity n ^ j) from
    hrem (t % n) (Nat.mod_lt t hn)
  intro r hr; induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_div, mul_zero, zpow_zero]
    rw [Finset.sum_congr rfl fun _ _ ↦ one_div _, sum_Ico_one_sub_rootOfUnity_inv hn]
    field_simp; ring
  | succ r ih =>
    have ih_r := ih (Nat.lt_of_succ_lt hr)
    set S_r := ∑ j ∈ Finset.Ico 1 n, (rootOfUnity n ^ (-(j : ℤ) * r)) / (1 - rootOfUnity n ^ j)
    set S_next := ∑ j ∈ Finset.Ico 1 n,
      (rootOfUnity n ^ (-(j : ℤ) * ((r + 1 : ℕ) : ℤ))) / (1 - rootOfUnity n ^ j)
    have hdiff : S_r - S_next = 1 := by
      have hterm : ∀ j ∈ Finset.Ico 1 n,
          (rootOfUnity n ^ (-(j : ℤ) * r)) / (1 - rootOfUnity n ^ j) -
            (rootOfUnity n ^ (-(j : ℤ) * ((r + 1 : ℕ) : ℤ))) / (1 - rootOfUnity n ^ j) =
            -(rootOfUnity n ^ (-((r + 1 : ℕ) : ℤ) * (j : ℤ))) := fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hden : 1 - rootOfUnity n ^ j ≠ 0 :=
          sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2).symm
        rw [show -(j : ℤ) * (r : ℤ) = -(j : ℤ) * ((r + 1 : ℕ) : ℤ) + (j : ℤ) by push_cast; ring,
          zpow_add₀ (rootOfUnity_ne_zero n), zpow_natCast,
          show -(j : ℤ) * ((r + 1 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) * (j : ℤ) by ring]
        field_simp; ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      have hfull := sum_rootOfUnity_pow_zpow hn (-((r + 1 : ℕ) : ℤ))
      have hndvd : ¬ (n : ℤ) ∣ -((r + 1 : ℕ) : ℤ) := by
        rw [Int.dvd_neg]; intro hd
        have hle := Nat.le_of_dvd (Nat.succ_pos r) (Int.natCast_dvd_natCast.mp hd); omega
      rw [ite_eq_right (fun h ↦ absurd h hndvd), Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hfull
      simp only [Nat.cast_zero, mul_zero, zpow_zero] at hfull; linear_combination -hfull
    have hsucc_eq : ((r + 1 : ℕ) : ℂ) / n = (r : ℂ) / n + (n : ℂ)⁻¹ := by push_cast; field_simp
    change ((r + 1 : ℕ) : ℂ) / n = (n - 1 : ℂ) / (2 * n) - (n : ℂ)⁻¹ * S_next
    rw [hsucc_eq, ih_r, show S_next = S_r - 1 by linear_combination -hdiff]; ring

/-- Repaired floor trigonometric sum for `⌊t / n⌋`: for `1 ≤ n` and `t : ℕ`,
`t / n = t / n + 1 / (2n) - 1 / 2 + n⁻¹ * ∑ j ∈ Ico 1 n, ξ_n^(-jt) / (1 - ξ_n^j)`. -/
theorem floor_div_eq_trig_sum {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ((t / n : ℕ) : ℂ) = (t : ℂ) / n + 1 / (2 * n) - 1 / 2 + (n : ℂ)⁻¹ *
      ∑ j ∈ Finset.Ico 1 n, (rootOfUnity n ^ (-(j : ℤ) * t)) / (1 - rootOfUnity n ^ j) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsplit : (t : ℂ) = ((t / n : ℕ) : ℂ) * n + ((t % n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod' t n).symm
  have hdiv : ((t / n : ℕ) : ℂ) = (t : ℂ) / n - ((t % n : ℕ) : ℂ) / n := by
    rw [hsplit]; field_simp; ring
  rw [hdiv, mod_div_eq_trig_sum hn t]; field_simp; ring

/-- Counterexample showing that the `+ 1 / 2` sign in the source floor trigonometric formula
fails at `t = 0, n = 2` (evaluating the source right-hand side to `1 ≠ 0`). -/
theorem floor_div_trig_sum_sign_counterexample :
    ((0 / 2 : ℕ) : ℂ) ≠ (0 : ℂ) / 2 + 1 / (2 * 2) + 1 / 2 + (2 : ℂ)⁻¹ *
      ∑ j ∈ Finset.Ico 1 2, (rootOfUnity 2 ^ (-(j : ℤ) * (0 : ℕ))) / (1 - rootOfUnity 2 ^ j) := by
  have hsum : ∑ j ∈ Finset.Ico 1 2,
      (rootOfUnity 2 ^ (-(j : ℤ) * (0 : ℕ))) / (1 - rootOfUnity 2 ^ j) =
      (rootOfUnity 2 ^ (-(1 : ℤ) * (0 : ℕ))) / (1 - rootOfUnity 2 ^ 1) :=
    Finset.sum_eq_single 1 (fun j hj hne ↦ by rw [Finset.mem_Ico] at hj; omega)
      (fun h1 ↦ by simp at h1)
  rw [hsum]; simp [rootOfUnity_two]; norm_num

end ComplexTrigPart

section BackwardDiffPart

open Finset

private noncomputable def bwdDiff {R : Type*} [CommRing R] (N : R) :
    Polynomial R →ₗ[R] Polynomial R where
  toFun p := p - p.comp (Polynomial.X - Polynomial.C N)
  map_add' p q := by simp only [Polynomial.add_comp]; ring
  map_smul' c p := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, RingHom.id_apply]
    ring

private theorem bwdDiff_pow_eval {R : Type*} [CommRing R] (m : ℕ) (p : Polynomial R) (t N : R) :
    ((bwdDiff N ^ m) p).eval t =
      ∑ q ∈ range (m + 1), (m.choose q : R) * (-1 : R) ^ q * p.eval (t - (q : R) * N) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : (bwdDiff N ((bwdDiff N ^ m) p)).eval t =
        ((bwdDiff N ^ m) p).eval t - ((bwdDiff N ^ m) p).eval (t - N) := by
      simp [bwdDiff, Polynomial.eval_sub, Polynomial.eval_comp]
    rw [hstep, ih t, ih (t - N), sum_range_succ', sum_range_succ, sum_congr rfl fun x _ ↦
      show (m.choose x : R) * (-1 : R) ^ x * p.eval (t - N - x * N) = (m.choose x : R) *
        (-1 : R) ^ x * p.eval (t - ((x + 1 : ℕ) : R) * N) by congr 2; push_cast; ring,
      sum_range_succ]; conv_rhs => lhs; rw [sum_range_succ']
    have hmid : (∑ x ∈ range m, ((m + 1).choose (x + 1) : R) * (-1 : R) ^ (x + 1) *
          p.eval (t - ((x + 1 : ℕ) : R) * N)) =
        (∑ x ∈ range m, (m.choose (x + 1) : R) * (-1 : R) ^ (x + 1) *
          p.eval (t - ((x + 1 : ℕ) : R) * N)) - ∑ x ∈ range m,
            (m.choose x : R) * (-1 : R) ^ x * p.eval (t - ((x + 1 : ℕ) : R) * N) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ by rw [Nat.choose_succ_succ m x, Nat.cast_add, pow_succ]; ring
    have hlast : (m.choose m : R) * (-1 : R) ^ m * p.eval (t - N - (m : R) * N) =
        -((m + 1).choose (m + 1) : R) * (-1 : R) ^ (m + 1) *
          p.eval (t - ((m + 1 : ℕ) : R) * N) := by
      rw [Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul, neg_one_mul, pow_succ,
        show t - N - (m : R) * N = t - ((m + 1 : ℕ) : R) * N by push_cast; ring]; ring
    rw [hmid]; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, zero_mul,
      sub_zero, one_mul]; rw [hlast]; ring

private theorem bwdDiff_X_pow {R : Type*} [CommRing R] (N : R) (s : ℕ) :
    bwdDiff N (Polynomial.X ^ s : Polynomial R) =
      -∑ k ∈ range s, Polynomial.C ((s.choose k : R) * (-N) ^ (s - k)) * Polynomial.X ^ k := by
  change (Polynomial.X ^ s : Polynomial R) -
      (Polynomial.X ^ s : Polynomial R).comp (Polynomial.X - Polynomial.C N) = _
  rw [Polynomial.X_pow_comp, sub_eq_add_neg Polynomial.X (Polynomial.C N), add_pow, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
  rw [add_comm, sub_add_cancel_left]; congr 1
  exact sum_congr rfl fun k _ ↦ by
    simp only [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    rw [mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ k)]; congr 1
    simp [Polynomial.C_mul]; ring

private theorem bwdDiff_pow_X_pow_eq_zero {R : Type*} [CommRing R] (N : R) :
    ∀ m s : ℕ, s < m → (bwdDiff N ^ m) (Polynomial.X ^ s : Polynomial R) = 0 := by
  intro m; induction m with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs; rw [pow_succ, mul_apply_eq_comp, bwdDiff_X_pow, map_neg, map_sum,
      sum_eq_zero fun k hk ↦ by
        rw [← Polynomial.smul_eq_C_mul, map_smul, ih k (by have := mem_range.mp hk; omega),
          smul_zero], neg_zero]

private theorem bwdDiff_pow_X_pow_self {R : Type*} [CommRing R] (N : R) (m : ℕ) :
    (bwdDiff N ^ m) (Polynomial.X ^ m : Polynomial R) =
      Polynomial.C ((m.factorial : R) * N ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, bwdDiff_X_pow, sum_range_succ, neg_add, map_add,
      map_neg, map_neg, map_sum]
    rw [sum_eq_zero fun k hk ↦ by
        rw [← Polynomial.smul_eq_C_mul, map_smul,
          bwdDiff_pow_X_pow_eq_zero N m k (mem_range.mp hk), smul_zero],
      neg_zero, zero_add, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
      ← Polynomial.smul_eq_C_mul, map_smul, ih, Polynomial.smul_eq_C_mul, ← Polynomial.C_mul,
      Nat.factorial_succ, pow_succ, ← Polynomial.C_neg]
    congr 1; push_cast; ring

/-- Backward-difference vanishing identity: for `1 ≤ r` and `s < r - 1`,
`∑ q ∈ range r, ((r - 1).choose q) * (-1)^q * (t - q * N)^s = 0` in any commutative ring. -/
theorem sum_choose_neg_one_pow_mul_sub_pow_eq_zero {R : Type*} [CommRing R] {r s : ℕ}
    (hr : 1 ≤ r) (hs : s < r - 1) (t N : R) :
    ∑ q ∈ range r, ((r - 1).choose q : R) * (-1 : R) ^ q * (t - (q : R) * N) ^ s = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  subst hm; simp only [Nat.add_sub_cancel] at hs ⊢
  have heval := bwdDiff_pow_eval m (Polynomial.X ^ s : Polynomial R) t N
  rw [bwdDiff_pow_X_pow_eq_zero N m s hs, Polynomial.eval_zero] at heval
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using heval.symm

/-- Backward-difference leading-order identity: for `1 ≤ r` and `s = r - 1`,
`∑ q ∈ range r, ((r - 1).choose q) * (-1)^q * (t - q * N)^s = (r - 1)! * N^(r - 1)`. -/
theorem sum_choose_neg_one_pow_mul_sub_pow_eq_factorial {R : Type*} [CommRing R] {r s : ℕ}
    (hr : 1 ≤ r) (hs : s = r - 1) (t N : R) :
    ∑ q ∈ range r, ((r - 1).choose q : R) * (-1 : R) ^ q * (t - (q : R) * N) ^ s =
      ((r - 1).factorial : R) * N ^ (r - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  subst hm; simp only [Nat.add_sub_cancel] at hs ⊢; rw [hs]
  have heval := bwdDiff_pow_eval m (Polynomial.X ^ m : Polynomial R) t N
  rw [bwdDiff_pow_X_pow_self N m, Polynomial.eval_C] at heval
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using heval.symm

end BackwardDiffPart

end Papers.arxiv_2104_10989
