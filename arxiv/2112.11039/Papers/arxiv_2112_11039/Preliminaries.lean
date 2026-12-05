module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim and Dae San Kim, "A finite sum involving generalized falling
   factorial polynomials and degenerate Eulerian polynomials", arXiv:2112.11039 (v1),
   https://arxiv.org/abs/2112.11039 (DOI: 10.1142/S0218348X22401910).
   Copyright (c) 2021 Taekyun Kim, Dae San Kim. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (see CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors
   is implied.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Topology.Algebra.Polynomial

/-!
# Preliminaries on Degenerate Factorials, Stirling Numbers, and Generating Polynomials

Algebraic, formal power-series, and real-analytic preliminaries for Taekyun Kim and Dae San Kim,
*A finite sum involving generalized falling factorial polynomials and degenerate Eulerian
polynomials* (`arXiv:2112.11039v1`).

Building on `PaperLib.Combinatorics.Enumerative.DegenerateStirling`, this module develops rising
degenerate factorials and Pochhammer polynomials, coordinate uniqueness for monic degree-graded
polynomial bases over arbitrary commutative rings, transition degenerate Stirling numbers of the
first and second kinds, degenerate $\lambda$-binomial coefficients, degenerate Bernoulli numbers
and polynomials, and degenerate Frobenius--Euler numbers and polynomials.

## Main declarations

- `degenerateAscFactorial`, `degenerateAscFactorial_add`, `degenerateAscFactorial_add'`,
  `degenerateAscFactorial_eq_degenerateDescFactorial_neg`, `degenerateDescFactorial_neg_right`,
  `degenerateAscFactorial_succ_left`: rising degenerate factorials
  $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$, reflection bridges,
  left-shift recurrence, and Chu--Vandermonde identities.
- `degenerateAscPochhammer`, `eval_degenerateAscPochhammer`, `monic_degenerateAscPochhammer`,
  `natDegree_degenerateAscPochhammer`, `eq_of_sum_C_mul_eq_of_monic`,
  `eq_of_sum_degenerateAscPochhammer_eq`, `eq_of_sum_degenerateDescPochhammer_eq`,
  `eq_of_sum_descPochhammer_eq`, `eq_of_sum_ascPochhammer_eq`: rising degenerate Pochhammer
  polynomials and coordinate uniqueness for monic degree-graded bases over any commutative ring.
- `degStirlingFirst`, `unsignedDegStirlingFirst`, `degStirlingSecond`,
  `descPochhammer_eq_sum_degStirlingFirst`, `ascPochhammer_eq_sum_unsignedDegStirlingFirst`,
  `unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst`,
  `degenerateDescPochhammer_eq_sum_degStirlingSecond`,
  `PowerSeries.degExp_sub_one_pow_eq_degStirlingSecondSeries`, `degStirlingSecond_eq_sum`:
  transition degenerate Stirling numbers, Pochhammer basis expansions, exponential generating
  series, and explicit binomial-difference formula.
- `degBinom`, `natCast_choose_eq_sum_degStirlingFirst`: degenerate $\lambda$-binomial coefficients
  and degenerate Stirling expansion of ordinary binomial coefficients.
- `PowerSeries.degExpSlope`, `PowerSeries.degBernoulliSeries`, `degBernoulliEval`,
  `degBernoulliNumber`, `degBernoulliPoly`, `PowerSeries.degExp_sub_one_mul_degBernoulliSeries`,
  `degBernoulliEval_eq_sum`, `degBernoulliPoly_zero_left_rat`, `tendsto_degBernoulliEval_zero`,
  `degBernoulliEval_one_sub`, `degBernoulliEval_add_one_sub`: degenerate Bernoulli generating
  series, numbers, and polynomials, $\lambda = 0$ specialization and $\lambda \to 0$ limit,
  reflection symmetry, and forward-difference identity.
- `PowerSeries.degFrobeniusEulerSeries`, `degFrobeniusEulerEval`, `degFrobeniusEulerNumber`,
  `degFrobeniusEulerPoly`, `PowerSeries.degExp_sub_C_mul_degFrobeniusEulerSeries`,
  `degFrobeniusEulerEval_eq_sum`, `PowerSeries.degFrobeniusEulerSeries_zero_left`,
  `tendsto_degFrobeniusEulerEval_zero`, `degFrobeniusEulerEval_add_one_sub`: degenerate
  Frobenius--Euler generating series, numbers, and polynomials, $\lambda = 0$ specialization and
  $\lambda \to 0$ limit, and weighted difference identity.

## Source correspondence

Source file: `main.tex`:

- `\eqref{1}`--`\eqref{2}` (degenerate exponentials and generalized falling factorials):
  re-exported from `PaperLib.Combinatorics.Enumerative.DegenerateStirling`, extended with
  `PowerSeries.degExp_pow` and `PowerSeries.degExp_one_pow`.
- `\eqref{3}` and `\eqref{5}` (ordinary and degenerate Stirling numbers of the first kind):
  `degStirlingFirst`, `degStirlingFirst_zero_left`, `descPochhammer_eq_sum_degStirlingFirst`,
  `descPochhammer_eval_eq_sum_degStirlingFirst`.
- `\eqref{4}` and `\eqref{13}` (ordinary and degenerate Stirling numbers of the second kind):
  `degStirlingSecond`, `degStirlingSecond_zero_left`,
  `degenerateDescPochhammer_eq_sum_degStirlingSecond`,
  `degenerateDescFactorial_eq_sum_degStirlingSecond`.
- `\eqref{6}` (unsigned degenerate Stirling numbers of the first kind and rising degenerate
  factorials): `degenerateAscFactorial`, `degenerateAscPochhammer`, `unsignedDegStirlingFirst`,
  `unsignedDegStirlingFirst_zero_left`, `ascPochhammer_eq_sum_unsignedDegStirlingFirst`,
  `ascPochhammer_eval_eq_sum_unsignedDegStirlingFirst`.
- `\eqref{7}` (sign relation between unsigned and signed degenerate Stirling numbers):
  `unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst`.
- `\eqref{12}` and Section 1 lines 138--149 (degenerate Bernoulli polynomials and numbers):
  `PowerSeries.degExpSlope`, `PowerSeries.degBernoulliSeries`, `degBernoulliEval`,
  `degBernoulliNumber`, `degBernoulliPoly`, `PowerSeries.degExp_sub_one_mul_degBernoulliSeries`,
  `degBernoulliEval_eq_sum`, `eval_degBernoulliPoly`, `degBernoulliPoly_zero_left_rat`,
  `tendsto_degBernoulliEval_zero`.
- `\eqref{14}`--`\eqref{15}` (exponential generating series and explicit sum for
  $S_{2, \lambda}(n, k)$): `PowerSeries.degExp_sub_one_pow_eq_degStirlingSecondSeries`,
  `factorial_mul_degStirlingSecond_eq_sum`, `degStirlingSecond_eq_sum`.
- `\eqref{16}` and Section 1 lines 162--171 (degenerate Frobenius--Euler polynomials and numbers):
  `PowerSeries.degFrobeniusEulerSeries`, `degFrobeniusEulerEval`, `degFrobeniusEulerNumber`,
  `degFrobeniusEulerPoly`, `PowerSeries.degExp_sub_C_mul_degFrobeniusEulerSeries`,
  `PowerSeries.degFrobeniusEulerSeries_zero_left`, `tendsto_degFrobeniusEulerEval_zero`.
- `\eqref{22}` and `\eqref{24}` (degenerate $\lambda$-binomial coefficients and binomial expansion):
  `degBinom`, `factorial_smul_degBinom`, `natCast_choose_eq_sum_degStirlingFirst`.
- `\eqref{26}` (triangular recurrence for $S_{2, \lambda}$):
  `degStirlingSecond_succ_succ`, `degStirlingSecond_succ_of_pos`.
- `\eqref{27}` and Section 2 lines 250--257 (reflection symmetry of degenerate Bernoulli
  polynomials): `PowerSeries.degBernoulliSeries_one_sub`, `degBernoulliEval_one_sub`.
- `\eqref{33}` (binomial expansion of degenerate Frobenius--Euler polynomials):
  `degFrobeniusEulerEval_eq_sum`, `eval_degFrobeniusEulerPoly`.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2112_11039

/-! ### Rising degenerate factorials, Pochhammer polynomials, and monic basis uniqueness -/

section DegenerateAscFactorial

variable {R : Type*} [CommRing R]

/-- The rising degenerate factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $R$. -/
def degenerateAscFactorial (lam x : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (x + (k : R) * lam)

/-- Unfolding identity for `degenerateAscFactorial`. -/
theorem degenerateAscFactorial_def (lam x : R) (n : ℕ) :
    degenerateAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : R) * lam) := rfl
@[simp, grind =] theorem degenerateAscFactorial_zero (lam x : R) :
    degenerateAscFactorial lam x 0 = 1 := by simp [degenerateAscFactorial_def]
/-- Right successor recurrence $\langle x \rangle_{n + 1, \lambda} =
\langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degenerateAscFactorial_succ (lam x : R) (n : ℕ) :
    degenerateAscFactorial lam x (n + 1) =
      degenerateAscFactorial lam x n * (x + (n : R) * lam) := by
  simp [degenerateAscFactorial_def, Finset.prod_range_succ]
@[simp, grind =] theorem degenerateAscFactorial_one (lam x : R) :
    degenerateAscFactorial lam x 1 = x := by simp [degenerateAscFactorial_succ]
/-- Degree-2 evaluation $\langle x \rangle_{2, \lambda} = x(x + \lambda)$. -/
theorem degenerateAscFactorial_two (lam x : R) :
    degenerateAscFactorial lam x 2 = x * (x + lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateAscFactorial_succ]; simp
@[simp, grind =] theorem degenerateAscFactorial_zero_arg_succ (lam : R) (n : ℕ) :
    degenerateAscFactorial lam 0 (n + 1) = 0 := by
  rw [degenerateAscFactorial_def, Finset.prod_range_succ']; simp
@[simp, grind =] theorem degenerateAscFactorial_zero_left (x : R) (n : ℕ) :
    degenerateAscFactorial (0 : R) x n = x ^ n := by simp [degenerateAscFactorial_def]
@[simp, grind =] theorem degenerateAscFactorial_one_left (x : R) (n : ℕ) :
    degenerateAscFactorial (1 : R) x n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Ring homomorphisms preserve rising degenerate factorials. -/
theorem RingHom.map_degenerateAscFactorial {S : Type*} [CommRing S] (f : R →+* S)
    (lam x : R) (n : ℕ) :
    f (degenerateAscFactorial lam x n) = degenerateAscFactorial (f lam) (f x) n := by
  simp [degenerateAscFactorial_def, map_prod]

/-- Parameter-negation bridge $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$. -/
theorem degenerateAscFactorial_eq_degenerateDescFactorial_neg (lam x : R) (n : ℕ) :
    degenerateAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degenerateAscFactorial_succ, degenerateDescFactorial_succ, ih]; ring

/-- Reverse parameter-negation bridge $(x)_{n, -\lambda} = \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_left (lam x : R) (n : ℕ) :
    degenerateDescFactorial (-lam) x n = degenerateAscFactorial lam x n :=
  (degenerateAscFactorial_eq_degenerateDescFactorial_neg lam x n).symm

/-- Argument-negation bridge $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_right (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1 : R) ^ n * degenerateAscFactorial lam x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degenerateDescFactorial_succ, degenerateAscFactorial_succ, pow_succ, ih]; ring

/-- Rising argument-negation bridge $\langle -x \rangle_{n, \lambda} = (-1)^n (x)_{n, \lambda}$. -/
theorem degenerateAscFactorial_neg_right (lam x : R) (n : ℕ) :
    degenerateAscFactorial lam (-x) n = (-1 : R) ^ n * degenerateDescFactorial lam x n := by
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg, degenerateDescFactorial_neg_right,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_neg]

/-- Left-shift recurrence $\langle x \rangle_{k + 1, \lambda} =
x \langle x + \lambda \rangle_{k, \lambda}$. -/
theorem degenerateAscFactorial_succ_left (lam x : R) (k : ℕ) :
    degenerateAscFactorial lam x (k + 1) = x * degenerateAscFactorial lam (x + lam) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateAscFactorial_succ lam x (k + 1), ih,
      degenerateAscFactorial_succ lam (x + lam) k]
    push_cast; ring

/-- Chu--Vandermonde addition identity $\langle x + y \rangle_{n, \lambda} =
\sum_{j=0}^{n} \binom{n}{j} \langle x \rangle_{n - j, \lambda} \langle y \rangle_{j, \lambda}$. -/
theorem degenerateAscFactorial_add (lam x y : R) (n : ℕ) :
    degenerateAscFactorial lam (x + y) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degenerateAscFactorial lam x (n - j) *
          degenerateAscFactorial lam y j := by
  simp_rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  rw [add_comm x y, degenerateDescFactorial_add (-lam) y x n]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetric Chu--Vandermonde addition identity $\langle x + y \rangle_{n, \lambda} =
\sum_{j=0}^{n} \binom{n}{j} \langle x \rangle_{j, \lambda} \langle y \rangle_{n - j, \lambda}$. -/
theorem degenerateAscFactorial_add' (lam x y : R) (n : ℕ) :
    degenerateAscFactorial lam (x + y) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degenerateAscFactorial lam x j *
          degenerateAscFactorial lam y (n - j) := by
  simp_rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_add (-lam) x y n

end DegenerateAscFactorial

section DegenerateAscPochhammer

variable (R : Type*) [CommRing R]

/-- The rising degenerate Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in R[X]$. -/
noncomputable def degenerateAscPochhammer (lam : R) (n : ℕ) : R[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : R) * lam))

/-- Unfolding identity for `degenerateAscPochhammer`. -/
theorem degenerateAscPochhammer_def (lam : R) (n : ℕ) :
    degenerateAscPochhammer R lam n = ∏ k ∈ Finset.range n, (X + C ((k : R) * lam)) := rfl
@[simp, grind =] theorem degenerateAscPochhammer_zero_left (n : ℕ) :
    degenerateAscPochhammer R 0 n = X ^ n := by simp [degenerateAscPochhammer_def]
@[simp, grind =] theorem degenerateAscPochhammer_one_left (n : ℕ) :
    degenerateAscPochhammer R 1 n = ascPochhammer R n := by
  induction n with
  | zero => simp [degenerateAscPochhammer_def]
  | succ n ih =>
    rw [degenerateAscPochhammer_def, Finset.prod_range_succ, ← degenerateAscPochhammer_def, ih,
      ascPochhammer_succ_right, mul_one, map_natCast]

variable {R}

@[simp, grind =] theorem degenerateAscPochhammer_zero (lam : R) :
    degenerateAscPochhammer R lam 0 = 1 := by simp [degenerateAscPochhammer_def]
/-- Successor recurrence $\langle X \rangle_{n + 1, \lambda} =
\langle X \rangle_{n, \lambda} (X + n\lambda)$ in $R[X]$. -/
theorem degenerateAscPochhammer_succ (lam : R) (n : ℕ) :
    degenerateAscPochhammer R lam (n + 1) =
      degenerateAscPochhammer R lam n * (X + C ((n : R) * lam)) := by
  simp [degenerateAscPochhammer_def, Finset.prod_range_succ]
@[simp, grind =] theorem degenerateAscPochhammer_one (lam : R) :
    degenerateAscPochhammer R lam 1 = X := by simp [degenerateAscPochhammer_succ]
/-- Degree-2 evaluation $\langle X \rangle_{2, \lambda} = X(X + \lambda)$ in $R[X]$. -/
theorem degenerateAscPochhammer_two (lam : R) :
    degenerateAscPochhammer R lam 2 = X * (X + C lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateAscPochhammer_succ]; simp
/-- Parameter-negation bridge $\langle X \rangle_{n, \lambda} = (X)_{n, -\lambda}$ in $R[X]$. -/
theorem degenerateAscPochhammer_eq_degenerateDescPochhammer_neg (lam : R) (n : ℕ) :
    degenerateAscPochhammer R lam n = degenerateDescPochhammer R (-lam) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscPochhammer_succ, degenerateDescPochhammer_succ, ih, mul_neg, map_neg,
      sub_neg_eq_add]
@[simp, grind =] theorem eval_degenerateAscPochhammer (lam x : R) (n : ℕ) :
    (degenerateAscPochhammer R lam n).eval x = degenerateAscFactorial lam x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, Polynomial.eval_prod]
@[simp] theorem aeval_degenerateAscPochhammer {S : Type*} [CommRing S] [Algebra R S]
    (lam : R) (x : S) (n : ℕ) :
    Polynomial.aeval x (degenerateAscPochhammer R lam n) =
      degenerateAscFactorial (algebraMap R S lam) x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, map_prod]
@[simp] theorem map_degenerateAscPochhammer {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (degenerateAscPochhammer R lam n).map f = degenerateAscPochhammer S (f lam) n := by
  simp [degenerateAscPochhammer_def, Polynomial.map_prod]

/-- Every rising degenerate Pochhammer polynomial $\langle X \rangle_{n, \lambda} \in R[X]$ is
monic. -/
theorem monic_degenerateAscPochhammer (lam : R) (n : ℕ) :
    (degenerateAscPochhammer R lam n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
@[simp] theorem natDegree_degenerateAscPochhammer [Nontrivial R] (lam : R) (n : ℕ) :
    (degenerateAscPochhammer R lam n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscPochhammer_succ,
      (monic_degenerateAscPochhammer lam n).natDegree_mul (Polynomial.monic_X_add_C _),
      ih, Polynomial.natDegree_X_add_C]

/-- Coordinate uniqueness for any monic degree-graded polynomial family $p_0, \dots, p_m \in R[X]$
over an arbitrary commutative ring $R$. -/
theorem eq_of_sum_C_mul_eq_of_monic {p : ℕ → R[X]} {m : ℕ}
    (hmonic : ∀ k ≤ m, (p k).Monic) (hdeg : ∀ [Nontrivial R], ∀ k ≤ m, (p k).natDegree = k)
    {a b : ℕ → R} (hsum : ∑ k ∈ Finset.range (m + 1), C (a k) * p k =
      ∑ k ∈ Finset.range (m + 1), C (b k) * p k) :
    ∀ k ≤ m, a k = b k := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact fun k _ ↦ Subsingleton.elim (a k) (b k)
  · induction m with
    | zero =>
      intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk
      have hc := congrArg (fun q : R[X] ↦ q.coeff 0) hsum
      have hp0 : (p 0).coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg 0 le_rfl] using (hmonic 0 le_rfl).leadingCoeff
      simpa [hp0] using hc
    | succ m ih =>
      have htop : a (m + 1) = b (m + 1) := by
        have hc := congrArg (fun q : R[X] ↦ q.coeff (m + 1)) hsum
        rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), coeff_add,
          coeff_add, finsetSum_coeff, finsetSum_coeff] at hc
        have hlow : ∀ c : ℕ → R,
            ∑ k ∈ Finset.range (m + 1), (C (c k) * p k).coeff (m + 1) = 0 := fun c ↦
          Finset.sum_eq_zero fun k hk ↦ by
            have hkm : k < m + 1 := Finset.mem_range.mp hk
            rw [coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [hdeg k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp hkm))]; exact hkm), mul_zero]
        have hlead : (p (m + 1)).coeff (m + 1) = 1 := by
          simpa [Polynomial.leadingCoeff, hdeg (m + 1) le_rfl] using
            (hmonic (m + 1) le_rfl).leadingCoeff
        rw [hlow a, hlow b, zero_add, zero_add, coeff_C_mul, coeff_C_mul, hlead, mul_one,
          mul_one] at hc
        exact hc
      intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
      · exact htop
      · rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), htop] at hsum
        exact ih (fun j hj ↦ hmonic j (Nat.le_succ_of_le hj))
          (fun j hj ↦ hdeg j (Nat.le_succ_of_le hj)) (add_right_cancel hsum) k
          (Nat.lt_succ_iff.mp hlt)

/-- Coordinate uniqueness in the rising degenerate Pochhammer basis. -/
theorem eq_of_sum_degenerateAscPochhammer_eq (lam : R) {m : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (m + 1), C (a k) * degenerateAscPochhammer R lam k =
      ∑ k ∈ Finset.range (m + 1), C (b k) * degenerateAscPochhammer R lam k) :
    ∀ k ≤ m, a k = b k :=
  eq_of_sum_C_mul_eq_of_monic (fun k _ ↦ monic_degenerateAscPochhammer lam k)
    (fun k _ ↦ natDegree_degenerateAscPochhammer lam k) h

/-- Coordinate uniqueness in the falling degenerate Pochhammer basis. -/
theorem eq_of_sum_degenerateDescPochhammer_eq (lam : R) {m : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (m + 1), C (a k) * degenerateDescPochhammer R lam k =
      ∑ k ∈ Finset.range (m + 1), C (b k) * degenerateDescPochhammer R lam k) :
    ∀ k ≤ m, a k = b k :=
  eq_of_sum_C_mul_eq_of_monic (fun k _ ↦ monic_degenerateDescPochhammer lam k)
    (fun k _ ↦ natDegree_degenerateDescPochhammer lam k) h

/-- Coordinate uniqueness in the ordinary falling Pochhammer basis. -/
theorem eq_of_sum_descPochhammer_eq {m : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (m + 1), C (a k) * descPochhammer R k =
      ∑ k ∈ Finset.range (m + 1), C (b k) * descPochhammer R k) :
    ∀ k ≤ m, a k = b k := by
  simp_rw [← degenerateDescPochhammer_one_left R] at h
  exact eq_of_sum_degenerateDescPochhammer_eq (1 : R) h

/-- Coordinate uniqueness in the ordinary rising Pochhammer basis. -/
theorem eq_of_sum_ascPochhammer_eq {m : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (m + 1), C (a k) * ascPochhammer R k =
      ∑ k ∈ Finset.range (m + 1), C (b k) * ascPochhammer R k) :
    ∀ k ≤ m, a k = b k := by
  simp_rw [← degenerateAscPochhammer_one_left R] at h
  exact eq_of_sum_degenerateAscPochhammer_eq (1 : R) h

end DegenerateAscPochhammer

/-! ### Transition degenerate Stirling numbers of the first and second kinds -/

section DegStirlingNumbers

variable {R : Type*} [CommRing R]

private lemma sum_C_mul_eq_of_triangular_rec (P Q L : ℕ → R[X]) (c T : ℕ → ℕ → R)
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1) (hT00 : T 0 0 = 1)
    (hT_succ_zero : ∀ n, T (n + 1) 0 = 0) (hT_top : ∀ n, T n (n + 1) = 0) (hc00 : c 0 0 = 0)
    (hT_rec : ∀ n k, T (n + 1) (k + 1) = T n k + c n (k + 1) * T n (k + 1))
    (hP_succ : ∀ n, P (n + 1) = P n * L n)
    (hQ_step : ∀ n l, Q l * L n = Q (l + 1) + C (c n l) * Q l) (n : ℕ) :
    P n = ∑ l ∈ Finset.range (n + 1), C (T n l) * Q l := by
  induction n with
  | zero => simp [hP0, hQ0, hT00]
  | succ n ih =>
    have hshift : ∑ l ∈ Finset.range (n + 1), C (c n l * T n l) * Q l =
        ∑ l ∈ Finset.range (n + 1), C (c n (l + 1) * T n (l + 1)) * Q (l + 1) := by
      have htop : C (c n (n + 1) * T n (n + 1)) * Q (n + 1) = 0 := by simp [hT_top]
      have hbot : c n 0 * T n 0 = 0 := by cases n <;> simp [hc00, hT_succ_zero]
      rw [← add_zero (∑ l ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ (fun l ↦ C (c n l * T n l) * Q l) (n + 1),
        Finset.sum_range_succ', hbot, map_zero, zero_mul, add_zero]
    have hcomm : ∀ l, C (T n l * c n l) * Q l = C (c n l * T n l) * Q l := fun l ↦ by
      rw [mul_comm (T n l)]
    rw [hP_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hQ_step, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← C_mul, hcomm]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [hT_succ_zero, map_zero, zero_mul, add_zero, hT_rec, map_add, add_mul,
      Finset.sum_add_distrib]

/-- The transition degenerate Stirling number of the first kind $S_{1, \lambda}(n, k) \in R$,
connecting $(X)_n = \sum_{l=0}^n S_{1, \lambda}(n, l) (X)_{l, \lambda}$. -/
def degStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      degStirlingFirst lam n k +
        (((k + 1 : ℕ) : R) * lam - (n : R)) * degStirlingFirst lam n (k + 1)

/-- Pattern-matching characterization of `degStirlingFirst`. -/
theorem degStirlingFirst_def (lam : R) (n k : ℕ) :
    degStirlingFirst lam n k =
      match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          degStirlingFirst lam n k +
            (((k + 1 : ℕ) : R) * lam - (n : R)) * degStirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl
/-- Base value $S_{1, \lambda}(0, 0) = 1$. -/
theorem degStirlingFirst_zero_zero (lam : R) : degStirlingFirst lam 0 0 = 1 := rfl
@[simp, grind =] theorem degStirlingFirst_zero_succ (lam : R) (k : ℕ) :
    degStirlingFirst lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem degStirlingFirst_succ_zero (lam : R) (n : ℕ) :
    degStirlingFirst lam (n + 1) 0 = 0 := rfl
/-- Triangular recurrence $S_{1, \lambda}(n + 1, k + 1) =
S_{1, \lambda}(n, k) + ((k + 1)\lambda - n) S_{1, \lambda}(n, k + 1)$. -/
theorem degStirlingFirst_succ_succ (lam : R) (n k : ℕ) :
    degStirlingFirst lam (n + 1) (k + 1) =
      degStirlingFirst lam n k +
        (((k + 1 : ℕ) : R) * lam - (n : R)) * degStirlingFirst lam n (k + 1) := rfl

/-- Transition degenerate Stirling numbers of the first kind vanish for $n < k$. -/
theorem degStirlingFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    degStirlingFirst lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [degStirlingFirst_succ_succ, ih (Nat.lt_of_succ_lt_succ h), ih (Nat.lt_of_succ_lt h)]; simp
@[simp, grind =] theorem degStirlingFirst_self (lam : R) (n : ℕ) :
    degStirlingFirst lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingFirst_succ_succ, ih, degStirlingFirst_eq_zero_of_lt lam n.lt_succ_self]; ring
/-- Classical specialization $S_{1, 0}(n, k) = S_1(n, k)$. -/
@[simp, grind =] theorem degStirlingFirst_zero_left (n k : ℕ) :
    degStirlingFirst (0 : R) n k = (Nat.signedStirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingFirst_succ_succ, ih, ih, Nat.signedStirlingFirst_succ_succ]; push_cast; ring
@[simp, grind =] theorem degStirlingFirst_one_left (n k : ℕ) :
    degStirlingFirst (1 : R) n k = if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_ne n k with rfl | hne
      · simp
      · rw [degStirlingFirst_succ_succ, ih k, ih (k + 1), ite_eq_right hne,
          ite_eq_right (Nat.succ_ne_succ_iff.mpr hne), zero_add]
        rcases eq_or_ne n (k + 1) with rfl | hne2 <;> simp [*]

/-- Ring homomorphisms preserve `degStirlingFirst`. -/
theorem RingHom.map_degStirlingFirst {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (degStirlingFirst lam n k) = degStirlingFirst (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [degStirlingFirst_succ_succ, ih]

/-- Falling Pochhammer expansion $(X)_n = \sum_{l=0}^n S_{1, \lambda}(n, l) (X)_{l, \lambda}$. -/
theorem descPochhammer_eq_sum_degStirlingFirst (lam : R) (n : ℕ) :
    descPochhammer R n =
      ∑ l ∈ Finset.range (n + 1),
        C (degStirlingFirst lam n l) * degenerateDescPochhammer R lam l :=
  sum_C_mul_eq_of_triangular_rec (descPochhammer R) (degenerateDescPochhammer R lam)
    (fun m ↦ X - (m : R[X])) (fun m l ↦ (l : R) * lam - (m : R)) (degStirlingFirst lam)
    (by simp) (by simp) rfl (degStirlingFirst_succ_zero lam)
    (fun m ↦ degStirlingFirst_eq_zero_of_lt lam m.lt_succ_self) (by simp)
    (degStirlingFirst_succ_succ lam) (descPochhammer_succ_right R)
    (fun m l ↦ by rw [degenerateDescPochhammer_succ, map_sub, ← C_eq_natCast]; ring) n

/-- Evaluation expansion $(x)_n = \sum_{l=0}^n S_{1, \lambda}(n, l) (x)_{l, \lambda}$. -/
theorem descPochhammer_eval_eq_sum_degStirlingFirst (lam x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ l ∈ Finset.range (n + 1),
        degStirlingFirst lam n l * degenerateDescFactorial lam x l := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_degStirlingFirst lam n)

/-- The unsigned transition degenerate Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k}_\lambda \in R$. -/
def unsignedDegStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      unsignedDegStirlingFirst lam n k +
        ((n : R) - ((k + 1 : ℕ) : R) * lam) * unsignedDegStirlingFirst lam n (k + 1)

/-- Pattern-matching characterization of `unsignedDegStirlingFirst`. -/
theorem unsignedDegStirlingFirst_def (lam : R) (n k : ℕ) :
    unsignedDegStirlingFirst lam n k =
      match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          unsignedDegStirlingFirst lam n k +
            ((n : R) - ((k + 1 : ℕ) : R) * lam) * unsignedDegStirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl
/-- Base value $\genfrac{[}{]}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem unsignedDegStirlingFirst_zero_zero (lam : R) :
    unsignedDegStirlingFirst lam 0 0 = 1 := rfl
@[simp, grind =] theorem unsignedDegStirlingFirst_zero_succ (lam : R) (k : ℕ) :
    unsignedDegStirlingFirst lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem unsignedDegStirlingFirst_succ_zero (lam : R) (n : ℕ) :
    unsignedDegStirlingFirst lam (n + 1) 0 = 0 := rfl
/-- Triangular recurrence $\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}_\lambda =
\genfrac{[}{]}{0pt}{}{n}{k}_\lambda + (n - (k + 1)\lambda)
\genfrac{[}{]}{0pt}{}{n}{k + 1}_\lambda$. -/
theorem unsignedDegStirlingFirst_succ_succ (lam : R) (n k : ℕ) :
    unsignedDegStirlingFirst lam (n + 1) (k + 1) =
      unsignedDegStirlingFirst lam n k +
        ((n : R) - ((k + 1 : ℕ) : R) * lam) * unsignedDegStirlingFirst lam n (k + 1) := rfl

/-- Sign relation $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$. -/
theorem unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst (lam : R) (n k : ℕ) :
    unsignedDegStirlingFirst lam n k = (-1 : R) ^ (n - k) * degStirlingFirst lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [unsignedDegStirlingFirst_zero_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [unsignedDegStirlingFirst_succ_succ, degStirlingFirst_succ_succ, ih, ih,
        Nat.succ_sub_succ_eq_sub]
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · simp [degStirlingFirst_eq_zero_of_lt lam hlt,
          degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_of_lt hlt)]
      · simp [degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_self _)]
      · have hpow : (-1 : R) ^ (n - k) = -((-1 : R) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        rw [hpow]; ring

/-- Unsigned transition degenerate Stirling numbers vanish for $n < k$. -/
theorem unsignedDegStirlingFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    unsignedDegStirlingFirst lam n k = 0 := by
  rw [unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst,
    degStirlingFirst_eq_zero_of_lt lam h, mul_zero]
@[simp, grind =] theorem unsignedDegStirlingFirst_self (lam : R) (n : ℕ) :
    unsignedDegStirlingFirst lam n n = 1 := by
  simp [unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst]
/-- Classical specialization $\genfrac{[}{]}{0pt}{}{n}{k}_0 = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
@[simp, grind =] theorem unsignedDegStirlingFirst_zero_left (n k : ℕ) :
    unsignedDegStirlingFirst (0 : R) n k = (Nat.stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [unsignedDegStirlingFirst_succ_succ, ih, ih, Nat.stirlingFirst_succ_succ]; push_cast; ring
@[simp, grind =] theorem unsignedDegStirlingFirst_one_left (n k : ℕ) :
    unsignedDegStirlingFirst (1 : R) n k = if n = k then 1 else 0 := by
  rw [unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst, degStirlingFirst_one_left]
  split_ifs with h <;> simp [h]

/-- Ring homomorphisms preserve `unsignedDegStirlingFirst`. -/
theorem RingHom.map_unsignedDegStirlingFirst {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (unsignedDegStirlingFirst lam n k) = unsignedDegStirlingFirst (f lam) n k := by
  simp [unsignedDegStirlingFirst_eq_neg_one_pow_mul_degStirlingFirst, RingHom.map_degStirlingFirst]

/-- Rising Pochhammer expansion
$\langle X \rangle_n = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l}_\lambda
\langle X \rangle_{l, \lambda}$. -/
theorem ascPochhammer_eq_sum_unsignedDegStirlingFirst (lam : R) (n : ℕ) :
    ascPochhammer R n =
      ∑ l ∈ Finset.range (n + 1),
        C (unsignedDegStirlingFirst lam n l) * degenerateAscPochhammer R lam l :=
  sum_C_mul_eq_of_triangular_rec (ascPochhammer R) (degenerateAscPochhammer R lam)
    (fun m ↦ X + (m : R[X])) (fun m l ↦ (m : R) - (l : R) * lam)
    (unsignedDegStirlingFirst lam) (by simp) (by simp) rfl
    (unsignedDegStirlingFirst_succ_zero lam)
    (fun m ↦ unsignedDegStirlingFirst_eq_zero_of_lt lam m.lt_succ_self) (by simp)
    (unsignedDegStirlingFirst_succ_succ lam) (ascPochhammer_succ_right R)
    (fun m l ↦ by rw [degenerateAscPochhammer_succ, map_sub, ← C_eq_natCast]; ring) n

/-- Evaluation expansion
$\langle x \rangle_n = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l}_\lambda
\langle x \rangle_{l, \lambda}$. -/
theorem ascPochhammer_eval_eq_sum_unsignedDegStirlingFirst (lam x : R) (n : ℕ) :
    (ascPochhammer R n).eval x =
      ∑ l ∈ Finset.range (n + 1),
        unsignedDegStirlingFirst lam n l * degenerateAscFactorial lam x l := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (ascPochhammer_eq_sum_unsignedDegStirlingFirst lam n)

/-- The degenerate Stirling number of the second kind $S_{2, \lambda}(n, k) \in R$, connecting
$(X)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (X)_k$. -/
def degStirlingSecond (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      degStirlingSecond lam n k +
        (((k + 1 : ℕ) : R) - (n : R) * lam) * degStirlingSecond lam n (k + 1)

/-- Pattern-matching characterization of `degStirlingSecond`. -/
theorem degStirlingSecond_def (lam : R) (n k : ℕ) :
    degStirlingSecond lam n k =
      match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          degStirlingSecond lam n k +
            (((k + 1 : ℕ) : R) - (n : R) * lam) * degStirlingSecond lam n (k + 1) := by
  cases n <;> cases k <;> rfl
/-- Base value $S_{2, \lambda}(0, 0) = 1$. -/
theorem degStirlingSecond_zero_zero (lam : R) : degStirlingSecond lam 0 0 = 1 := rfl
@[simp, grind =] theorem degStirlingSecond_zero_succ (lam : R) (k : ℕ) :
    degStirlingSecond lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem degStirlingSecond_succ_zero (lam : R) (n : ℕ) :
    degStirlingSecond lam (n + 1) 0 = 0 := rfl
/-- Triangular recurrence $S_{2, \lambda}(n + 1, k + 1) =
S_{2, \lambda}(n, k) + (k + 1 - n\lambda) S_{2, \lambda}(n, k + 1)$. -/
theorem degStirlingSecond_succ_succ (lam : R) (n k : ℕ) :
    degStirlingSecond lam (n + 1) (k + 1) =
      degStirlingSecond lam n k +
        (((k + 1 : ℕ) : R) - (n : R) * lam) * degStirlingSecond lam n (k + 1) := rfl

/-- Shifted-column recurrence
$S_{2, \lambda}(n + 1, k) = S_{2, \lambda}(n, k - 1) + (k - n\lambda) S_{2, \lambda}(n, k)$ for
$k \ge 1$. -/
theorem degStirlingSecond_succ_of_pos (lam : R) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    degStirlingSecond lam (n + 1) k =
      degStirlingSecond lam n (k - 1) +
        ((k : R) - (n : R) * lam) * degStirlingSecond lam n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using degStirlingSecond_succ_succ lam n j

/-- Degenerate Stirling numbers of the second kind vanish for $n < k$. -/
theorem degStirlingSecond_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    degStirlingSecond lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [degStirlingSecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h), ih (Nat.lt_of_succ_lt h)]
      simp
@[simp, grind =] theorem degStirlingSecond_self (lam : R) (n : ℕ) :
    degStirlingSecond lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingSecond_succ_succ, ih, degStirlingSecond_eq_zero_of_lt lam n.lt_succ_self]; ring
/-- Classical specialization $S_{2, 0}(n, k) = S_2(n, k)$. -/
@[simp, grind =] theorem degStirlingSecond_zero_left (n k : ℕ) :
    degStirlingSecond (0 : R) n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, ih, ih, Nat.stirlingSecond_succ_succ]; push_cast; ring
@[simp, grind =] theorem degStirlingSecond_one_left (n k : ℕ) :
    degStirlingSecond (1 : R) n k = if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_ne n k with rfl | hne
      · simp
      · rw [degStirlingSecond_succ_succ, ih k, ih (k + 1), ite_eq_right hne,
          ite_eq_right (Nat.succ_ne_succ_iff.mpr hne), zero_add]
        rcases eq_or_ne n (k + 1) with rfl | hne2 <;> simp [*]

/-- Ring homomorphisms preserve `degStirlingSecond`. -/
theorem RingHom.map_degStirlingSecond {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (degStirlingSecond lam n k) = degStirlingSecond (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [degStirlingSecond_succ_succ, ih]

/-- Falling Pochhammer basis expansion
$(X)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (X)_k$. -/
theorem degenerateDescPochhammer_eq_sum_degStirlingSecond (lam : R) (n : ℕ) :
    degenerateDescPochhammer R lam n =
      ∑ k ∈ Finset.range (n + 1), C (degStirlingSecond lam n k) * descPochhammer R k :=
  sum_C_mul_eq_of_triangular_rec (degenerateDescPochhammer R lam) (descPochhammer R)
    (fun m ↦ X - C ((m : R) * lam)) (fun m l ↦ (l : R) - (m : R) * lam)
    (degStirlingSecond lam) (by simp) (by simp) rfl (degStirlingSecond_succ_zero lam)
    (fun m ↦ degStirlingSecond_eq_zero_of_lt lam m.lt_succ_self) (by simp)
    (degStirlingSecond_succ_succ lam) (degenerateDescPochhammer_succ lam)
    (fun m l ↦ by rw [descPochhammer_succ_right, map_sub, ← C_eq_natCast]; ring) n

/-- Evaluation expansion $(x)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (x)_k$. -/
theorem degenerateDescFactorial_eq_sum_degStirlingSecond (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (descPochhammer R k).eval x := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateDescPochhammer_eq_sum_degStirlingSecond lam n)

private lemma descPochhammer_eval_natCast (m k : ℕ) :
    (descPochhammer R k).eval (m : R) = (k.factorial : R) * (m.choose k : R) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

private lemma sum_neg_one_pow_mul_choose_mul_choose (k j : ℕ) :
    ∑ l ∈ Finset.range (k + 1), (k.choose l : R) * (-1 : R) ^ (k - l) * (l.choose j : R) =
      if k = j then 1 else 0 := by
  suffices hZ :
      ∑ l ∈ Finset.range (k + 1), (k.choose l : ℤ) * (-1 : ℤ) ^ (k - l) * (l.choose j : ℤ) =
        if k = j then 1 else 0 by
    simpa [apply_ite (Int.castRingHom R)] using congrArg (Int.castRingHom R) hZ
  have hpoly : (X : ℤ[X]) ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (X + 1 : ℤ[X]) ^ l * (-1 : ℤ[X]) ^ (k - l) * (k.choose l : ℤ[X]) := by
    conv_lhs => rw [show (X : ℤ[X]) = (X + 1) + (-1) by ring]
    exact add_pow (X + 1 : ℤ[X]) (-1 : ℤ[X]) k
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff j) hpoly
  simp_rw [coeff_X_pow, @eq_comm _ j k, finsetSum_coeff] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (X + 1 : ℤ[X]) ^ l * (-1 : ℤ[X]) ^ (k - l) * (k.choose l : ℤ[X]) =
      C ((k.choose l : ℤ) * (-1 : ℤ) ^ (k - l)) * (X + 1 : ℤ[X]) ^ l := by
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  rw [hterm, coeff_C_mul, Polynomial.coeff_X_add_one_pow]

/-- Characteristic-free finite-difference identity
$k!\, S_{2, \lambda}(n, k) = \sum_{l=0}^k \binom{k}{l} (-1)^{k - l} (l)_{n, \lambda}$. -/
theorem factorial_mul_degStirlingSecond_eq_sum (lam : R) (n k : ℕ) :
    (k.factorial : R) * degStirlingSecond lam n k =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam (l : R) n := by
  symm
  calc
    ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam (l : R) n
        = ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
            ((j.factorial : R) * degStirlingSecond lam n j) *
              ((k.choose l : R) * (-1 : R) ^ (k - l) * (l.choose j : R)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [degenerateDescFactorial_eq_sum_degStirlingSecond, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [descPochhammer_eval_natCast]; ring
    _ = ∑ j ∈ Finset.range (n + 1), ((j.factorial : R) * degStirlingSecond lam n j) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ (k - l) * (l.choose j : R) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.range (n + 1),
          ((j.factorial : R) * degStirlingSecond lam n j) * (if k = j then 1 else 0) := by
      simp_rw [sum_neg_one_pow_mul_choose_mul_choose]
    _ = (k.factorial : R) * degStirlingSecond lam n k := by
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · rw [degStirlingSecond_eq_zero_of_lt lam (by omega), mul_zero]

end DegStirlingNumbers

private lemma factorial_mul_inv_factorial_mul_inv {F : Type*} [Field F] [CharZero F]
    {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : F) * (k.factorial : F)⁻¹ * ((n - k).factorial : F)⁻¹ = (n.choose k : F) := by
  have hc : (n.choose k : F) * (k.factorial : F) * ((n - k).factorial : F) =
      (n.factorial : F) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hc]; field_simp [hk0, hnk0]

section DegStirlingGenerating

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Power law $(e_\lambda^x(X))^k = e_\lambda^{kx}(X)$ in $R\llbracket X \rrbracket$. -/
@[simp] theorem PowerSeries.degExp_pow (lam x : R) (k : ℕ) :
    PowerSeries.degExp lam x ^ k = PowerSeries.degExp lam ((k : R) * x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← PowerSeries.degExp_add]; congr 1; push_cast; ring
/-- Integer-exponent power law $(e_\lambda(X))^k = e_\lambda^k(X)$ in $R\llbracket X \rrbracket$. -/
theorem PowerSeries.degExp_one_pow (lam : R) (k : ℕ) :
    PowerSeries.degExp lam (1 : R) ^ k = PowerSeries.degExp lam (k : R) := by
  rw [PowerSeries.degExp_pow, mul_one]

/-- Explicit binomial-difference formula
$S_{2, \lambda}(n, k) = \frac{1}{k!} \sum_{l=0}^k \binom{k}{l} (-1)^{k - l} (l)_{n, \lambda}$. -/
theorem degStirlingSecond_eq_sum (lam : R) (n k : ℕ) :
    degStirlingSecond lam n k =
      (k.factorial : ℚ)⁻¹ •
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam (l : R) n := by
  rw [← factorial_mul_degStirlingSecond_eq_sum, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

/-- Exponential generating series identity
$\frac{1}{k!} (e_\lambda(X) - 1)^k = \sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!}$. -/
theorem PowerSeries.degExp_sub_one_pow_eq_degStirlingSecondSeries (lam : R) (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • (PowerSeries.degExp lam 1 - 1) ^ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degStirlingSecond lam n k := by
  have hexp : (PowerSeries.degExp lam 1 - 1) ^ k =
      ∑ l ∈ Finset.range (k + 1),
        PowerSeries.C ((k.choose l : R) * (-1 : R) ^ (k - l)) * PowerSeries.degExp lam (l : R) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PowerSeries.degExp_one_pow, map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, hexp, map_sum, degStirlingSecond_eq_sum]
  simp only [Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, Algebra.smul_def]; ring

end DegStirlingGenerating

/-! ### Degenerate $\lambda$-binomial coefficients -/

section DegBinom

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The degenerate $\lambda$-binomial coefficient
$\binom{x}{n}_\lambda = \frac{(x)_{n, \lambda}}{n!} \in R$. -/
def degBinom (lam x : R) (n : ℕ) : R :=
  (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x n

/-- Unfolding identity for `degBinom`. -/
theorem degBinom_def (lam x : R) (n : ℕ) :
    degBinom lam x n = (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x n := rfl
@[simp, grind =] theorem degBinom_zero (lam x : R) : degBinom lam x 0 = 1 := by simp [degBinom_def]
@[simp, grind =] theorem degBinom_one (lam x : R) : degBinom lam x 1 = x := by simp [degBinom_def]
@[simp, grind =] theorem degBinom_zero_arg_succ (lam : R) (n : ℕ) :
    degBinom lam 0 (n + 1) = 0 := by simp [degBinom_def]

/-- Factorial clearing identity $n! \binom{x}{n}_\lambda = (x)_{n, \lambda}$. -/
theorem factorial_smul_degBinom (lam x : R) (n : ℕ) :
    (n.factorial : R) * degBinom lam x n = degenerateDescFactorial lam x n := by
  rw [degBinom_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degBinom`. -/
theorem RingHom.map_degBinom {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) (n : ℕ) :
    f (degBinom lam x n) = degBinom (f lam) (f x) n := by
  simp [degBinom_def, Algebra.smul_def, RingHom.map_rat_algebraMap,
    RingHom.map_degenerateDescFactorial]

/-- Degenerate Stirling expansion of ordinary binomial coefficients:
$\binom{n}{m} = \frac{1}{m!} \sum_{k=0}^m S_{1, \lambda}(m, k) (n)_{k, \lambda}$. -/
theorem natCast_choose_eq_sum_degStirlingFirst (lam : R) (n m : ℕ) :
    ((n.choose m : ℕ) : R) =
      (m.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (m + 1),
          degStirlingFirst lam m k * degenerateDescFactorial lam (n : R) k := by
  rw [← descPochhammer_eval_eq_sum_degStirlingFirst, descPochhammer_eval_natCast,
    Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul]

end DegBinom

/-! ### Degenerate Bernoulli polynomials and numbers -/

section DegBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal divided-difference series
$\frac{e_\lambda(X) - 1}{X} = \sum_{k=0}^{\infty} \frac{(1)_{k + 1, \lambda}}{(k + 1)!} X^k
\in R\llbracket X \rrbracket$. -/
def PowerSeries.degExpSlope (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ((k + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (k + 1)

/-- Unfolding identity for `PowerSeries.degExpSlope`. -/
theorem PowerSeries.degExpSlope_def (lam : R) :
    PowerSeries.degExpSlope lam =
      PowerSeries.mk fun k ↦ ((k + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (k + 1) :=
  rfl
@[simp, grind =] theorem PowerSeries.coeff_degExpSlope (lam : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.degExpSlope lam) =
      ((k + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (k + 1) :=
  PowerSeries.coeff_mk _ _
@[simp] theorem PowerSeries.constantCoeff_degExpSlope (lam : R) :
    PowerSeries.constantCoeff (PowerSeries.degExpSlope lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_degExpSlope]; simp
/-- Factorization $X \cdot \mathrm{degExpSlope}(\lambda) = e_\lambda(X) - 1$. -/
theorem PowerSeries.X_mul_degExpSlope (lam : R) :
    PowerSeries.X * PowerSeries.degExpSlope lam = PowerSeries.degExp lam 1 - 1 := by
  ext n; cases n <;> simp [PowerSeries.coeff_succ_X_mul]
@[simp] theorem PowerSeries.map_degExpSlope {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (PowerSeries.degExpSlope lam) = PowerSeries.degExpSlope (f lam) := by
  ext k
  simp [Algebra.smul_def, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- The formal exponential generating series $\frac{X}{e_\lambda(X) - 1} e_\lambda^x(X)$ of the
degenerate Bernoulli polynomials in $R\llbracket X \rrbracket$. -/
noncomputable def PowerSeries.degBernoulliSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (PowerSeries.degExpSlope lam) 1 * PowerSeries.degExp lam x

/-- Unfolding identity for `PowerSeries.degBernoulliSeries`. -/
theorem PowerSeries.degBernoulliSeries_def (lam x : R) :
    PowerSeries.degBernoulliSeries lam x =
      PowerSeries.invOfUnit (PowerSeries.degExpSlope lam) 1 * PowerSeries.degExp lam x := rfl
@[simp] theorem PowerSeries.constantCoeff_degBernoulliSeries (lam x : R) :
    PowerSeries.constantCoeff (PowerSeries.degBernoulliSeries lam x) = 1 := by
  simp [PowerSeries.degBernoulliSeries_def]
/-- Factorization $\mathrm{degBernoulliSeries}(\lambda, x) =
\mathrm{degBernoulliSeries}(\lambda, 0) \cdot e_\lambda^x(X)$. -/
theorem PowerSeries.degBernoulliSeries_eq_mul_degExp (lam x : R) :
    PowerSeries.degBernoulliSeries lam x =
      PowerSeries.degBernoulliSeries lam 0 * PowerSeries.degExp lam x := by
  simp [PowerSeries.degBernoulliSeries_def]
/-- Slope-cleared identity
$\mathrm{degExpSlope}(\lambda) \cdot \mathrm{degBernoulliSeries}(\lambda, x) = e_\lambda^x(X)$. -/
theorem PowerSeries.degExpSlope_mul_degBernoulliSeries (lam x : R) :
    PowerSeries.degExpSlope lam * PowerSeries.degBernoulliSeries lam x =
      PowerSeries.degExp lam x := by
  rw [PowerSeries.degBernoulliSeries_def, ← mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (PowerSeries.constantCoeff_degExpSlope lam), one_mul]
/-- Defining formal generating relation
$(e_\lambda(X) - 1) \cdot \mathrm{degBernoulliSeries}(\lambda, x) = X \cdot e_\lambda^x(X)$. -/
theorem PowerSeries.degExp_sub_one_mul_degBernoulliSeries (lam x : R) :
    (PowerSeries.degExp lam 1 - 1) * PowerSeries.degBernoulliSeries lam x =
      PowerSeries.X * PowerSeries.degExp lam x := by
  rw [← PowerSeries.X_mul_degExpSlope, mul_assoc, PowerSeries.degExpSlope_mul_degBernoulliSeries]

private lemma PowerSeries.eq_of_degExp_sub_one_mul_eq (lam : R) {F G : R⟦X⟧}
    (h : (PowerSeries.degExp lam 1 - 1) * F = (PowerSeries.degExp lam 1 - 1) * G) : F = G := by
  have hX : PowerSeries.X * F = PowerSeries.X * G := by
    have h1 : PowerSeries.degExpSlope lam * (PowerSeries.X * F) =
        PowerSeries.degExpSlope lam * (PowerSeries.X * G) := by
      simpa [← PowerSeries.X_mul_degExpSlope, mul_assoc, mul_left_comm] using h
    have h2 := congrArg (PowerSeries.invOfUnit (PowerSeries.degExpSlope lam) 1 * ·) h1
    simpa [← mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 (PowerSeries.constantCoeff_degExpSlope lam)] using h2
  ext n; simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

@[simp] theorem PowerSeries.map_degBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) :
    PowerSeries.map f (PowerSeries.degBernoulliSeries lam x) =
      PowerSeries.degBernoulliSeries (f lam) (f x) := by
  apply PowerSeries.eq_of_degExp_sub_one_mul_eq (f lam)
  rw [PowerSeries.degExp_sub_one_mul_degBernoulliSeries]
  have h := congrArg (PowerSeries.map f) (PowerSeries.degExp_sub_one_mul_degBernoulliSeries lam x)
  simpa only [map_mul, map_sub, map_one, PowerSeries.map_degExp, PowerSeries.map_X] using h

/-- Generating-series forward-difference identity
$\mathrm{degBernoulliSeries}(\lambda, x + 1) - \mathrm{degBernoulliSeries}(\lambda, x) =
X \cdot e_\lambda^x(X)$. -/
theorem PowerSeries.degBernoulliSeries_add_one_sub (lam x : R) :
    PowerSeries.degBernoulliSeries lam (x + 1) - PowerSeries.degBernoulliSeries lam x =
      PowerSeries.X * PowerSeries.degExp lam x := by
  calc
    PowerSeries.degBernoulliSeries lam (x + 1) - PowerSeries.degBernoulliSeries lam x
        = PowerSeries.invOfUnit (PowerSeries.degExpSlope lam) 1 *
            (PowerSeries.degExp lam 1 - 1) * PowerSeries.degExp lam x := by
      rw [PowerSeries.degBernoulliSeries_def, PowerSeries.degBernoulliSeries_def,
        PowerSeries.degExp_add]; ring
    _ = PowerSeries.X * PowerSeries.degExp lam x := by
      rw [← PowerSeries.X_mul_degExpSlope, mul_comm PowerSeries.X, ← mul_assoc,
        PowerSeries.invOfUnit_mul _ 1 (PowerSeries.constantCoeff_degExpSlope lam), one_mul]

/-- Generating-series reflection identity
$\mathrm{degBernoulliSeries}(\lambda, 1 - x) = \mathrm{degBernoulliSeries}(-\lambda, x)(-X)$. -/
theorem PowerSeries.degBernoulliSeries_one_sub (lam x : R) :
    PowerSeries.degBernoulliSeries lam (1 - x) =
      PowerSeries.rescale (-1 : R) (PowerSeries.degBernoulliSeries (-lam) x) := by
  have hresc : ∀ y : R,
      PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) y) = PowerSeries.degExp lam (-y) := by
    intro y; ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      Algebra.smul_def, Algebra.smul_def, mul_left_comm, pow_mul_degenerateDescFactorial]; simp
  apply PowerSeries.eq_of_degExp_sub_one_mul_eq lam
  rw [PowerSeries.degExp_sub_one_mul_degBernoulliSeries]
  have hneg := congrArg (PowerSeries.rescale (-1 : R))
    (PowerSeries.degExp_sub_one_mul_degBernoulliSeries (-lam) x)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, hresc] at hneg
  have hmul := congrArg ((-PowerSeries.degExp lam 1) * ·) hneg
  have hlhs : (-PowerSeries.degExp lam 1) * (PowerSeries.degExp lam (-1) - 1) =
      PowerSeries.degExp lam 1 - 1 := by
    rw [neg_mul, mul_sub, PowerSeries.degExp_mul_neg, mul_one]; ring
  have hrhs : (-PowerSeries.degExp lam 1) *
      (PowerSeries.C (-1 : R) * PowerSeries.X * PowerSeries.degExp lam (-x)) =
      PowerSeries.X * PowerSeries.degExp lam (1 - x) := by
    rw [sub_eq_add_neg, PowerSeries.degExp_add, map_neg, map_one]; ring
  rw [← mul_assoc, hlhs, hrhs] at hmul; exact hmul.symm

/-- Evaluation $\beta_{n, \lambda}(x)$ of the $n$-th degenerate Bernoulli polynomial at $x$. -/
noncomputable def degBernoulliEval (lam : R) (n : ℕ) (x : R) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.degBernoulliSeries lam x)

/-- Unfolding identity for `degBernoulliEval`. -/
theorem degBernoulliEval_def (lam : R) (n : ℕ) (x : R) :
    degBernoulliEval lam n x =
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.degBernoulliSeries lam x) := rfl

/-- The $n$-th degenerate Bernoulli number $\beta_{n, \lambda} = \beta_{n, \lambda}(0) \in R$. -/
noncomputable def degBernoulliNumber (lam : R) (n : ℕ) : R := degBernoulliEval lam n 0
/-- Unfolding identity for `degBernoulliNumber`. -/
theorem degBernoulliNumber_def (lam : R) (n : ℕ) :
    degBernoulliNumber lam n = degBernoulliEval lam n 0 := rfl

/-- The $n$-th degenerate Bernoulli polynomial
$\beta_{n, \lambda}(X) = \sum_{l=0}^n \binom{n}{l} \beta_{l, \lambda} (X)_{n - l, \lambda}$. -/
noncomputable def degBernoulliPoly (lam : R) (n : ℕ) : R[X] :=
  ∑ l ∈ Finset.range (n + 1),
    C ((n.choose l : R) * degBernoulliNumber lam l) * degenerateDescPochhammer R lam (n - l)
/-- Unfolding identity for `degBernoulliPoly`. -/
theorem degBernoulliPoly_def (lam : R) (n : ℕ) :
    degBernoulliPoly lam n =
      ∑ l ∈ Finset.range (n + 1),
        C ((n.choose l : R) * degBernoulliNumber lam l) *
          degenerateDescPochhammer R lam (n - l) := rfl

@[simp, grind =] theorem degBernoulliEval_zero (lam x : R) : degBernoulliEval lam 0 x = 1 := by
  rw [degBernoulliEval_def, PowerSeries.coeff_zero_eq_constantCoeff]; simp
@[simp, grind =] theorem degBernoulliNumber_zero (lam : R) : degBernoulliNumber lam 0 = 1 := by
  rw [degBernoulliNumber_def, degBernoulliEval_zero]
@[simp, grind =] theorem degBernoulliPoly_zero (lam : R) : degBernoulliPoly lam 0 = 1 := by
  simp [degBernoulliPoly_def]
@[simp, grind =] theorem PowerSeries.coeff_degBernoulliSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.degBernoulliSeries lam x) =
      (n.factorial : ℚ)⁻¹ • degBernoulliEval lam n x := by
  rw [degBernoulliEval_def, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
/-- Explicit coefficient-series representation of `PowerSeries.degBernoulliSeries`. -/
theorem PowerSeries.degBernoulliSeries_eq_mk (lam x : R) :
    PowerSeries.degBernoulliSeries lam x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degBernoulliEval lam n x := by
  ext n; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degBernoulliEval`. -/
theorem RingHom.map_degBernoulliEval {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (n : ℕ) (x : R) :
    f (degBernoulliEval lam n x) = degBernoulliEval (f lam) n (f x) := by
  have hq : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.map_degBernoulliSeries f lam x)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_degBernoulliSeries,
    PowerSeries.coeff_degBernoulliSeries] at h
  simp only [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap] at h
  have hmul := congrArg ((n.factorial : S) * ·) h
  rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ S) n.factorial, ← map_mul,
    mul_inv_cancel₀ hq, map_one, one_mul, one_mul] at hmul
  exact hmul

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degBernoulliNumber`. -/
theorem RingHom.map_degBernoulliNumber {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    f (degBernoulliNumber lam n) = degBernoulliNumber (f lam) n := by
  simpa [degBernoulliNumber_def] using RingHom.map_degBernoulliEval f lam n 0

@[simp] theorem map_degBernoulliPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (degBernoulliPoly lam n).map f = degBernoulliPoly (f lam) n := by
  rw [degBernoulliPoly_def, degBernoulliPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast, RingHom.map_degBernoulliNumber,
    map_degenerateDescPochhammer]

/-- Binomial falling-factorial expansion
$\beta_{n, \lambda}(x) = \sum_{l=0}^n \binom{n}{l} \beta_{l, \lambda} (x)_{n - l, \lambda}$. -/
theorem degBernoulliEval_eq_sum (lam : R) (n : ℕ) (x : R) :
    degBernoulliEval lam n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * degBernoulliNumber lam l * degenerateDescFactorial lam x (n - l) := by
  have h := congrArg (fun F : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n F)
    (PowerSeries.degBernoulliSeries_eq_mul_degExp lam x)
  rw [← degBernoulliEval_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun l hl ↦ ?_)
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [PowerSeries.coeff_degBernoulliSeries, PowerSeries.coeff_degExp, ← degBernoulliNumber_def,
    Algebra.smul_def, Algebra.smul_def]
  have hR : (n.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
      algebraMap ℚ R ((n - l).factorial : ℚ)⁻¹ = (n.choose l : R) := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul,
      factorial_mul_inv_factorial_mul_inv hln, map_natCast]
  linear_combination degBernoulliNumber lam l * degenerateDescFactorial lam x (n - l) * hR

@[simp, grind =] theorem eval_degBernoulliPoly (lam : R) (n : ℕ) (x : R) :
    (degBernoulliPoly lam n).eval x = degBernoulliEval lam n x := by
  rw [degBernoulliPoly_def, degBernoulliEval_eq_sum, Polynomial.eval_finsetSum]; simp [mul_assoc]
/-- Evaluation of `degBernoulliPoly` at $0$ recovers `degBernoulliNumber`. -/
theorem eval_zero_degBernoulliPoly (lam : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval 0 = degBernoulliNumber lam n := by
  rw [eval_degBernoulliPoly, degBernoulliNumber_def]

/-- Reflection symmetry $\beta_{n, \lambda}(1 - x) = (-1)^n \beta_{n, -\lambda}(x)$. -/
theorem degBernoulliEval_one_sub (lam : R) (n : ℕ) (x : R) :
    degBernoulliEval lam n (1 - x) = (-1 : R) ^ n * degBernoulliEval (-lam) n x := by
  have h := congrArg (fun F : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n F)
    (PowerSeries.degBernoulliSeries_one_sub lam x)
  rw [← degBernoulliEval_def, PowerSeries.coeff_rescale, ← mul_assoc,
    mul_comm (n.factorial : R) ((-1 : R) ^ n), mul_assoc, ← degBernoulliEval_def] at h
  exact h

/-- Forward-difference identity
$\beta_{n + 1, \lambda}(x + 1) - \beta_{n + 1, \lambda}(x) = (n + 1) (x)_{n, \lambda}$. -/
theorem degBernoulliEval_add_one_sub (lam : R) (n : ℕ) (x : R) :
    degBernoulliEval lam (n + 1) (x + 1) - degBernoulliEval lam (n + 1) x =
      ((n + 1 : ℕ) : R) * degenerateDescFactorial lam x n := by
  have h := congrArg (fun F : R⟦X⟧ ↦ ((n + 1).factorial : R) * PowerSeries.coeff (n + 1) F)
    (PowerSeries.degBernoulliSeries_add_one_sub lam x)
  rw [map_sub, mul_sub, ← degBernoulliEval_def, ← degBernoulliEval_def,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp, Algebra.smul_def, Nat.factorial_succ,
    Nat.cast_mul, mul_assoc ((n + 1 : ℕ) : R), ← mul_assoc (n.factorial : R),
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul] at h
  exact h

/-- Classical $\lambda = 0$ specialization of `PowerSeries.degBernoulliSeries`. -/
theorem PowerSeries.degBernoulliSeries_zero_left (x : R) :
    PowerSeries.degBernoulliSeries (0 : R) x =
      PowerSeries.mk fun n ↦
        Polynomial.aeval x ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
  apply PowerSeries.eq_of_degExp_sub_one_mul_eq (0 : R)
  rw [PowerSeries.degExp_sub_one_mul_degBernoulliSeries, PowerSeries.degExp_zero_left,
    PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply,
    mul_comm (PowerSeries.exp R - 1)]
  exact (Polynomial.bernoulli_generating_function x).symm

/-- Classical $\lambda = 0$ specialization $\beta_{n, 0}(x) = B_n(x)$ of `degBernoulliEval`. -/
@[simp, grind =] theorem degBernoulliEval_zero_left (n : ℕ) (x : R) :
    degBernoulliEval (0 : R) n x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [degBernoulliEval_def, PowerSeries.degBernoulliSeries_zero_left, PowerSeries.coeff_mk,
    map_smul, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial,
    ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one,
    one_mul]
/-- Classical $\lambda = 0$ specialization $\beta_{n, 0} = B_n$ of `degBernoulliNumber`. -/
@[simp, grind =] theorem degBernoulliNumber_zero_left (n : ℕ) :
    degBernoulliNumber (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [degBernoulliNumber_def, degBernoulliEval_zero_left, Polynomial.aeval_def,
    Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_zero]
/-- Classical $\lambda = 0$ specialization $\beta_{n, 0}(X) = B_n(X)$ of `degBernoulliPoly`. -/
theorem degBernoulliPoly_zero_left (n : ℕ) :
    degBernoulliPoly (0 : R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [degBernoulliPoly_def, Polynomial.bernoulli, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degBernoulliNumber_zero_left, degenerateDescPochhammer_zero_left, Polynomial.map_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2; simp [mul_comm]
/-- Classical $\lambda = 0$ specialization $\beta_{n, 0}(X) = B_n(X)$ in $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem degBernoulliPoly_zero_left_rat (n : ℕ) :
    degBernoulliPoly (0 : ℚ) n = Polynomial.bernoulli n := by simp [degBernoulliPoly_zero_left]

/-- Continuity of $\lambda \mapsto \beta_{n, \lambda}(x)$ on $\mathbb{R}$. -/
theorem continuous_degBernoulliEval_left (n : ℕ) (x : ℝ) :
    Continuous (fun lam : ℝ ↦ degBernoulliEval lam n x) := by
  let P : ℝ[X] := degBernoulliEval (X : ℝ[X]) n (C x)
  have hP : (fun lam : ℝ ↦ degBernoulliEval lam n x) = fun lam : ℝ ↦ P.eval lam := by
    funext lam
    simpa [P] using
      (RingHom.map_degBernoulliEval (Polynomial.evalRingHom lam) (X : ℝ[X]) n (C x)).symm
  rw [hP]; exact P.continuous

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n, \lambda}(x) = B_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_degBernoulliEval_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ degBernoulliEval lam n x) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) := by
  simpa [degBernoulliEval_zero_left] using (continuous_degBernoulliEval_left n x).tendsto 0

end DegBernoulli

/-! ### Degenerate Frobenius--Euler polynomials and numbers -/

section DegFrobeniusEuler

variable {K : Type*} [Field K] [CharZero K]

/-- The formal exponential generating series $\frac{1 - u}{e_\lambda(X) - u} e_\lambda^x(X)$ of the
degenerate Frobenius--Euler polynomials over a characteristic-zero field $K$. -/
noncomputable def PowerSeries.degFrobeniusEulerSeries (lam u x : K) : K⟦X⟧ :=
  PowerSeries.C (1 - u) * (PowerSeries.degExp lam 1 - PowerSeries.C u)⁻¹ * PowerSeries.degExp lam x

/-- Unfolding identity for `PowerSeries.degFrobeniusEulerSeries`. -/
theorem PowerSeries.degFrobeniusEulerSeries_def (lam u x : K) :
    PowerSeries.degFrobeniusEulerSeries lam u x =
      PowerSeries.C (1 - u) * (PowerSeries.degExp lam 1 - PowerSeries.C u)⁻¹ *
        PowerSeries.degExp lam x := rfl
/-- Factorization $\mathrm{degFrobeniusEulerSeries}(\lambda, u, x) =
\mathrm{degFrobeniusEulerSeries}(\lambda, u, 0) \cdot e_\lambda^x(X)$. -/
theorem PowerSeries.degFrobeniusEulerSeries_eq_mul_degExp (lam u x : K) :
    PowerSeries.degFrobeniusEulerSeries lam u x =
      PowerSeries.degFrobeniusEulerSeries lam u 0 * PowerSeries.degExp lam x := by
  simp [PowerSeries.degFrobeniusEulerSeries_def]
@[simp] theorem PowerSeries.degFrobeniusEulerSeries_one_second (lam x : K) :
    PowerSeries.degFrobeniusEulerSeries lam 1 x = 0 := by
  simp [PowerSeries.degFrobeniusEulerSeries_def]
/-- Constant-term evaluation of `PowerSeries.degFrobeniusEulerSeries` for $u \neq 1$. -/
theorem PowerSeries.constantCoeff_degFrobeniusEulerSeries {u : K} (hu : u ≠ 1) (lam x : K) :
    PowerSeries.constantCoeff (PowerSeries.degFrobeniusEulerSeries lam u x) = 1 := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  simp [PowerSeries.degFrobeniusEulerSeries_def, mul_inv_cancel₀ h1u]

/-- Defining formal generating relation
$(e_\lambda(X) - u) \cdot \mathrm{degFrobeniusEulerSeries}(\lambda, u, x) =
(1 - u) e_\lambda^x(X)$ for $u \neq 1$. -/
theorem PowerSeries.degExp_sub_C_mul_degFrobeniusEulerSeries {u : K} (hu : u ≠ 1) (lam x : K) :
    (PowerSeries.degExp lam 1 - PowerSeries.C u) * PowerSeries.degFrobeniusEulerSeries lam u x =
      PowerSeries.C (1 - u) * PowerSeries.degExp lam x := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 - PowerSeries.C u) ≠ 0 := by
    simp [sub_ne_zero.mpr hu.symm]
  calc
    (PowerSeries.degExp lam 1 - PowerSeries.C u) * PowerSeries.degFrobeniusEulerSeries lam u x
        = PowerSeries.C (1 - u) *
            ((PowerSeries.degExp lam 1 - PowerSeries.C u) *
              (PowerSeries.degExp lam 1 - PowerSeries.C u)⁻¹) *
            PowerSeries.degExp lam x := by rw [PowerSeries.degFrobeniusEulerSeries_def]; ring
    _ = PowerSeries.C (1 - u) * PowerSeries.degExp lam x := by
      rw [PowerSeries.mul_inv_cancel _ hconst, mul_one]

/-- Classical $\lambda = 0$ specialization of `PowerSeries.degFrobeniusEulerSeries`. -/
@[simp] theorem PowerSeries.degFrobeniusEulerSeries_zero_left (u x : K) :
    PowerSeries.degFrobeniusEulerSeries (0 : K) u x =
      PowerSeries.C (1 - u) * (PowerSeries.exp K - PowerSeries.C u)⁻¹ *
        PowerSeries.rescale x (PowerSeries.exp K) := by
  simp [PowerSeries.degFrobeniusEulerSeries_def]

/-- Generating-series weighted difference identity
$\mathrm{degFrobeniusEulerSeries}(\lambda, u, x + 1) -
u \cdot \mathrm{degFrobeniusEulerSeries}(\lambda, u, x) = (1 - u) e_\lambda^x(X)$ for
$u \neq 1$. -/
theorem PowerSeries.degFrobeniusEulerSeries_add_one_sub {u : K} (hu : u ≠ 1) (lam x : K) :
    PowerSeries.degFrobeniusEulerSeries lam u (x + 1) -
        PowerSeries.C u * PowerSeries.degFrobeniusEulerSeries lam u x =
      PowerSeries.C (1 - u) * PowerSeries.degExp lam x := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 - PowerSeries.C u) ≠ 0 := by
    simp [sub_ne_zero.mpr hu.symm]
  calc
    PowerSeries.degFrobeniusEulerSeries lam u (x + 1) -
        PowerSeries.C u * PowerSeries.degFrobeniusEulerSeries lam u x
        = PowerSeries.C (1 - u) *
            ((PowerSeries.degExp lam 1 - PowerSeries.C u)⁻¹ *
              (PowerSeries.degExp lam 1 - PowerSeries.C u)) *
            PowerSeries.degExp lam x := by
      rw [PowerSeries.degFrobeniusEulerSeries_def, PowerSeries.degFrobeniusEulerSeries_def,
        PowerSeries.degExp_add]; ring
    _ = PowerSeries.C (1 - u) * PowerSeries.degExp lam x := by
      rw [PowerSeries.inv_mul_cancel _ hconst, mul_one]

/-- Evaluation $H_{n, \lambda}(x \mid u) \in K$ of the $n$-th degenerate Frobenius--Euler
polynomial at $x$. -/
noncomputable def degFrobeniusEulerEval (lam u : K) (n : ℕ) (x : K) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.degFrobeniusEulerSeries lam u x)
/-- Unfolding identity for `degFrobeniusEulerEval`. -/
theorem degFrobeniusEulerEval_def (lam u : K) (n : ℕ) (x : K) :
    degFrobeniusEulerEval lam u n x =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.degFrobeniusEulerSeries lam u x) := rfl

/-- The $n$-th degenerate Frobenius--Euler number
$H_{n, \lambda}(u) = H_{n, \lambda}(0 \mid u) \in K$. -/
noncomputable def degFrobeniusEulerNumber (lam u : K) (n : ℕ) : K := degFrobeniusEulerEval lam u n 0
/-- Unfolding identity for `degFrobeniusEulerNumber`. -/
theorem degFrobeniusEulerNumber_def (lam u : K) (n : ℕ) :
    degFrobeniusEulerNumber lam u n = degFrobeniusEulerEval lam u n 0 := rfl

/-- The $n$-th degenerate Frobenius--Euler polynomial
$H_{n, \lambda}(X \mid u) =
\sum_{k=0}^n \binom{n}{k} H_{k, \lambda}(u) (X)_{n - k, \lambda} \in K[X]$. -/
noncomputable def degFrobeniusEulerPoly (lam u : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : K) * degFrobeniusEulerNumber lam u k) *
      degenerateDescPochhammer K lam (n - k)
/-- Unfolding identity for `degFrobeniusEulerPoly`. -/
theorem degFrobeniusEulerPoly_def (lam u : K) (n : ℕ) :
    degFrobeniusEulerPoly lam u n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : K) * degFrobeniusEulerNumber lam u k) *
          degenerateDescPochhammer K lam (n - k) := rfl

@[simp, grind =] theorem PowerSeries.coeff_degFrobeniusEulerSeries (lam u x : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.degFrobeniusEulerSeries lam u x) =
      (n.factorial : K)⁻¹ * degFrobeniusEulerEval lam u n x := by
  rw [degFrobeniusEulerEval_def,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
/-- Explicit coefficient-series representation of `PowerSeries.degFrobeniusEulerSeries`. -/
theorem PowerSeries.degFrobeniusEulerSeries_eq_mk (lam u x : K) :
    PowerSeries.degFrobeniusEulerSeries lam u x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * degFrobeniusEulerEval lam u n x := by
  ext n; simp
/-- Degree-$0$ evaluation $H_{0, \lambda}(x \mid u) = 1$ for $u \neq 1$. -/
theorem degFrobeniusEulerEval_zero {u : K} (hu : u ≠ 1) (lam x : K) :
    degFrobeniusEulerEval lam u 0 x = 1 := by
  rw [degFrobeniusEulerEval_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_degFrobeniusEulerSeries hu]; simp
/-- Degree-$0$ number $H_{0, \lambda}(u) = 1$ for $u \neq 1$. -/
theorem degFrobeniusEulerNumber_zero {u : K} (hu : u ≠ 1) (lam : K) :
    degFrobeniusEulerNumber lam u 0 = 1 := degFrobeniusEulerEval_zero hu lam 0
@[simp] theorem degFrobeniusEulerEval_one_second (lam : K) (n : ℕ) (x : K) :
    degFrobeniusEulerEval lam 1 n x = 0 := by
  rw [degFrobeniusEulerEval_def, PowerSeries.degFrobeniusEulerSeries_one_second]; simp

/-- Binomial falling-factorial expansion
$H_{n, \lambda}(x \mid u) = \sum_{k=0}^n \binom{n}{k} H_{k, \lambda}(u) (x)_{n - k, \lambda}$. -/
theorem degFrobeniusEulerEval_eq_sum (lam u : K) (n : ℕ) (x : K) :
    degFrobeniusEulerEval lam u n x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * degFrobeniusEulerNumber lam u k *
          degenerateDescFactorial lam x (n - k) := by
  have h := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * PowerSeries.coeff n F)
    (PowerSeries.degFrobeniusEulerSeries_eq_mul_degExp lam u x)
  rw [← degFrobeniusEulerEval_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_degFrobeniusEulerSeries, PowerSeries.coeff_degExp,
    ← degFrobeniusEulerNumber_def, Algebra.smul_def, map_inv₀, map_natCast]
  linear_combination degFrobeniusEulerNumber lam u k * degenerateDescFactorial lam x (n - k) *
    factorial_mul_inv_factorial_mul_inv (F := K) hkn

@[simp, grind =] theorem eval_degFrobeniusEulerPoly (lam u : K) (n : ℕ) (x : K) :
    (degFrobeniusEulerPoly lam u n).eval x = degFrobeniusEulerEval lam u n x := by
  rw [degFrobeniusEulerPoly_def, degFrobeniusEulerEval_eq_sum, Polynomial.eval_finsetSum]
  simp [mul_assoc]
/-- Evaluation of `degFrobeniusEulerPoly` at $0$ recovers `degFrobeniusEulerNumber`. -/
theorem eval_zero_degFrobeniusEulerPoly (lam u : K) (n : ℕ) :
    (degFrobeniusEulerPoly lam u n).eval 0 = degFrobeniusEulerNumber lam u n := by
  rw [eval_degFrobeniusEulerPoly, degFrobeniusEulerNumber_def]

/-- Weighted difference identity
$H_{n, \lambda}(x + 1 \mid u) - u\, H_{n, \lambda}(x \mid u) = (1 - u) (x)_{n, \lambda}$ for
$u \neq 1$. -/
theorem degFrobeniusEulerEval_add_one_sub {u : K} (hu : u ≠ 1) (lam : K) (n : ℕ) (x : K) :
    degFrobeniusEulerEval lam u n (x + 1) - u * degFrobeniusEulerEval lam u n x =
      (1 - u) * degenerateDescFactorial lam x n := by
  have h := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * PowerSeries.coeff n F)
    (PowerSeries.degFrobeniusEulerSeries_add_one_sub hu lam x)
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp,
    mul_sub, ← degFrobeniusEulerEval_def, mul_left_comm (n.factorial : K) u,
    ← degFrobeniusEulerEval_def, Algebra.smul_def, map_inv₀, map_natCast,
    mul_left_comm (n.factorial : K) (1 - u), ← mul_assoc (n.factorial : K),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul] at h
  exact h

end DegFrobeniusEuler

section DegFrobeniusEulerLimit

/-- Continuity of $\lambda \mapsto H_{n, \lambda}(x \mid u)$ on $\mathbb{R}$. -/
theorem continuous_degFrobeniusEulerEval_left (u : ℝ) (n : ℕ) (x : ℝ) :
    Continuous (fun lam : ℝ ↦ degFrobeniusEulerEval lam u n x) := by
  by_cases hu : u = 1
  · subst hu; simpa using continuous_const
  · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    let v : ℝ[X]ˣ := (Units.mk0 (1 - u) h1u).map Polynomial.C.toMonoidHom
    let Φ : (ℝ[X])⟦X⟧ := PowerSeries.degExp (X : ℝ[X]) 1 - PowerSeries.C (C u)
    have hΦ0 : PowerSeries.constantCoeff Φ = v := by simp [Φ, v, map_sub]
    let S : (ℝ[X])⟦X⟧ :=
      PowerSeries.C (C (1 - u)) * PowerSeries.invOfUnit Φ v *
        PowerSeries.degExp (X : ℝ[X]) (C x)
    let P : ℝ[X] := (n.factorial : ℝ[X]) * PowerSeries.coeff n S
    have hP : (fun lam : ℝ ↦ degFrobeniusEulerEval lam u n x) = fun lam : ℝ ↦ P.eval lam := by
      funext lam
      have hmap : PowerSeries.map (Polynomial.evalRingHom lam) S =
          PowerSeries.degFrobeniusEulerSeries lam u x := by
        have hconst : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 - PowerSeries.C u) ≠ 0 :=
          by simp [h1u]
        have hinv : PowerSeries.map (Polynomial.evalRingHom lam) (PowerSeries.invOfUnit Φ v) =
            (PowerSeries.degExp lam 1 - PowerSeries.C u)⁻¹ := by
          rw [PowerSeries.eq_inv_iff_mul_eq_one hconst]
          have hm := congrArg (PowerSeries.map (Polynomial.evalRingHom lam))
            (PowerSeries.invOfUnit_mul Φ v hΦ0)
          simpa [Φ] using hm
        simp [S, PowerSeries.degFrobeniusEulerSeries_def, hinv]
      have hc := congrArg (PowerSeries.coeff n) hmap
      rw [degFrobeniusEulerEval_def, ← hc]; simp [P]
    rw [hP]; exact P.continuous

/-- Classical limit $\lim_{\lambda \to 0} H_{n, \lambda}(x \mid u) = H_{n, 0}(x \mid u)$ on
$\mathbb{R}$. -/
theorem tendsto_degFrobeniusEulerEval_zero (u : ℝ) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ degFrobeniusEulerEval lam u n x) (𝓝 0)
      (𝓝 (degFrobeniusEulerEval 0 u n x)) :=
  (continuous_degFrobeniusEulerEval_left u n x).tendsto 0

end DegFrobeniusEulerLimit

end Papers.arxiv_2112_11039
