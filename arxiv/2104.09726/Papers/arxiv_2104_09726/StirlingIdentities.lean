module

public import Papers.arxiv_2104_09726.HigherLevelStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling

/-!
# Higher-Level Stirling Polynomial Identities, Orthogonality, and Central Factorials

This module formalizes the polynomial generating identities, signed higher-level Stirling numbers,
two-sided orthogonality relations, and level-$2$ specializations to central factorial numbers from
Takao Komatsu, *Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$*
(`arXiv:2104.09726`, Sections 1 and 5).

## Main declarations

- `risingLevelPoly`, `risingLevelPoly_eq_sum_stirlingFirstLevel`,
  `eval_risingLevelPoly_eq_sum_stirlingFirstLevel`: rising level-$s$ factorial
  polynomials $x(x + 1^s)\cdots(x + (n - 1)^s) = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k}_s x^k$.
- `fallingLevelPoly`, `X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly`,
  `pow_eq_sum_stirlingSecondLevel_eval_fallingLevelPoly`: falling level-$s$ factorial
  polynomials and the monomial expansion
  $x^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_s x(x - 1^s)\cdots(x - (k - 1)^s)$.
- `signedStirlingFirstLevel`, `fallingLevelPoly_eq_sum_signedStirlingFirstLevel`,
  `sum_stirlingFirstLevel_mul_stirlingSecondLevel_eq_ite`,
  `sum_stirlingSecondLevel_mul_stirlingFirstLevel_eq_ite`: signed level-$s$ Stirling numbers
  and two-sided orthogonality relations.
- `centralFactorialPoly`,
  `X_pow_eq_sum_centralFactorialSecond_centralFactorialPoly`,
  `stirlingSecondLevel_two_eq_centralFactorialSecond`, `centralFactorialFirst`,
  `centralFactorialPoly_eq_sum_centralFactorialFirst`,
  `centralFactorialFirst_two_mul_eq`, `natAbs_centralFactorialFirst_two_mul`: central factorial
  polynomial basis expansions $x^n = \sum_{k=0}^n T(n, k) x^{[k]}$ and
  $x^{[n]} = \sum_{k=0}^n t(n, k) x^k$, plus exact level-$2$ identifications
  $T(2n, 2k) = \genfrac{\{}{\}}{0pt}{}{n}{k}_2$ and
  $|t(2n, 2k)| = \genfrac{[}{]}{0pt}{}{n}{k}_2$.

## Source correspondence

- `main.tex`, Section 1 (lines 86–96, 125–139): polynomial expansions
  for $\genfrac{[}{]}{0pt}{}{n}{k}_s$ and $\genfrac{\{}{\}}{0pt}{}{n}{k}_s$, central factorial
  polynomials and level-$2$ identifications.
- `main.tex`, Section 5 (lines 508–516, 541–549): two-sided
  orthogonality relations for level-$s$ Stirling numbers.

## Formalization Notes

- Section 1 (line 96) states $\genfrac{[}{]}{0pt}{}{n}{k}_2 = t(2n, 2k)$ without absolute value or
  sign factor, whereas the standard central factorial numbers of the first kind $t(n, k)$ satisfy
  $t(2n, 2k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_2$ (e.g. $t(4, 2) = -1$). Both the signed
  identity, $|t(2n, 2k)| = \genfrac{[}{]}{0pt}{}{n}{k}_2$, and the counterexample
  `centralFactorialFirst_four_two_ne_stirlingFirstLevel` are formalized here.
-/

@[expose] public section

open Finset
open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2104_09726

/-! ### Rising and falling level-s factorial polynomials -/


section RisingPoly

variable (s : ℕ) (R : Type*) [Semiring R]

/-- The rising level-`s` factorial polynomial $x(x + 1^s)\cdots(x + (n - 1)^s) \in R[X]$,
defined recursively by $1$ at $n = 0$ and multiplication by $(X + n^s)$ at $n \mapsto n + 1$. -/
noncomputable def risingLevelPoly : ℕ → R[X]
  | 0 => 1
  | n + 1 => risingLevelPoly n * (X + C ((n ^ s : ℕ) : R))

/-- Unfolding identity for `risingLevelPoly`. -/
theorem risingLevelPoly_def (n : ℕ) :
    risingLevelPoly s R n =
      match n with
      | 0 => 1
      | n + 1 => risingLevelPoly s R n * (X + C ((n ^ s : ℕ) : R)) := by
  cases n <;> rfl

@[simp, grind =]
theorem risingLevelPoly_zero : risingLevelPoly s R 0 = 1 := rfl

@[simp, grind =]
theorem risingLevelPoly_succ (n : ℕ) :
    risingLevelPoly s R (n + 1) = risingLevelPoly s R n * (X + C ((n ^ s : ℕ) : R)) := rfl

variable {R}

/-- Ring homomorphisms preserve `risingLevelPoly`. -/
@[simp]
theorem map_risingLevelPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (risingLevelPoly s R n).map f = risingLevelPoly s S n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Evaluation of `risingLevelPoly` at `x : R` equals
$\prod_{j=0}^{n - 1} (x + j^s)$ over any commutative semiring $R$. -/
theorem eval_risingLevelPoly {S : Type*} [CommSemiring S] (n : ℕ) (x : S) :
    (risingLevelPoly s S n).eval x = ∏ j ∈ Finset.range n, (x + ((j ^ s : ℕ) : S)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, ih]

/-- Product representation `risingLevelPoly s S n = ∏ j ∈ range n, (X + C (j^s))` over any
commutative semiring $S$. -/
theorem risingLevelPoly_eq_prod {S : Type*} [CommSemiring S] (n : ℕ) :
    risingLevelPoly s S n = ∏ j ∈ Finset.range n, (X + C ((j ^ s : ℕ) : S)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, ih]

end RisingPoly

section FallingPoly

variable (s : ℕ) (R : Type*) [Ring R]

/-- The falling level-`s` factorial polynomial $x(x - 1^s)\cdots(x - (n - 1)^s) \in R[X]$,
defined recursively by $1$ at $n = 0$ and multiplication by $(X - n^s)$ at $n \mapsto n + 1$. -/
noncomputable def fallingLevelPoly : ℕ → R[X]
  | 0 => 1
  | n + 1 => fallingLevelPoly n * (X - C ((n ^ s : ℕ) : R))

/-- Unfolding identity for `fallingLevelPoly`. -/
theorem fallingLevelPoly_def (n : ℕ) :
    fallingLevelPoly s R n =
      match n with
      | 0 => 1
      | n + 1 => fallingLevelPoly s R n * (X - C ((n ^ s : ℕ) : R)) := by
  cases n <;> rfl

@[simp, grind =]
theorem fallingLevelPoly_zero : fallingLevelPoly s R 0 = 1 := rfl

@[simp, grind =]
theorem fallingLevelPoly_succ (n : ℕ) :
    fallingLevelPoly s R (n + 1) = fallingLevelPoly s R n * (X - C ((n ^ s : ℕ) : R)) := rfl

variable {R}

/-- Ring homomorphisms preserve `fallingLevelPoly`. -/
@[simp]
theorem map_fallingLevelPoly {S : Type*} [Ring S] (f : R →+* S) (n : ℕ) :
    (fallingLevelPoly s R n).map f = fallingLevelPoly s S n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Evaluation of `fallingLevelPoly` at `x : S` equals
$\prod_{j=0}^{n - 1} (x - j^s)$ over any commutative ring $S$. -/
theorem eval_fallingLevelPoly {S : Type*} [CommRing S] (n : ℕ) (x : S) :
    (fallingLevelPoly s S n).eval x = ∏ j ∈ Finset.range n, (x - ((j ^ s : ℕ) : S)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, ih]

/-- Product representation `fallingLevelPoly s S n = ∏ j ∈ range n, (X - C (j^s))` over any
commutative ring $S$. -/
theorem fallingLevelPoly_eq_prod {S : Type*} [CommRing S] (n : ℕ) :
    fallingLevelPoly s S n = ∏ j ∈ Finset.range n, (X - C ((j ^ s : ℕ) : S)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, ih]

/-- Every `fallingLevelPoly s R n` is monic. -/
theorem monic_fallingLevelPoly (n : ℕ) : (fallingLevelPoly s R n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact ih.mul (monic_X_sub_C _)

/-- Over a nontrivial ring $R$, `fallingLevelPoly s R n` has degree `n`. -/
@[simp]
theorem natDegree_fallingLevelPoly [Nontrivial R] (n : ℕ) :
    (fallingLevelPoly s R n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingLevelPoly_succ,
      (monic_fallingLevelPoly s n).natDegree_mul (monic_X_sub_C _), ih, natDegree_X_sub_C]

end FallingPoly

private lemma risingLevelPoly_nat_eq_sum_stirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    risingLevelPoly s ℕ n =
      ∑ k ∈ Finset.range (n + 1), C (stirlingFirstLevel s n k) * (X : ℕ[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            C (n ^ s * stirlingFirstLevel s n k) * (X : ℕ[X]) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            C (n ^ s * stirlingFirstLevel s n (k + 1)) * (X : ℕ[X]) ^ (k + 1) := by
      have htop :
          C (n ^ s * stirlingFirstLevel s n (n + 1)) * (X : ℕ[X]) ^ (n + 1) = 0 := by
        simp [stirlingFirstLevel_eq_zero_of_lt n.lt_succ_self]
      have hbot : n ^ s * stirlingFirstLevel s n 0 = 0 := by
        cases n with
        | zero => simp [Nat.zero_pow (by omega : 0 < s)]
        | succ n => simp
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp [hbot]
    rw [risingLevelPoly_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ, Nat.cast_id]
    have hmul :
        ∑ k ∈ Finset.range (n + 1),
            C (stirlingFirstLevel s n k) * ((X : ℕ[X]) ^ k * C (n ^ s)) =
          ∑ k ∈ Finset.range (n + 1),
            C (n ^ s * stirlingFirstLevel s n k) * (X : ℕ[X]) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm ((X : ℕ[X]) ^ k), ← mul_assoc, ← C_mul,
        mul_comm (stirlingFirstLevel s n k)]
    rw [hmul, hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [stirlingFirstLevel_succ_zero, map_zero, zero_mul, add_zero,
      stirlingFirstLevel_succ_succ, map_add, add_mul, Finset.sum_add_distrib]

/-- Polynomial expansion $x(x + 1^s)\cdots(x + (n - 1)^s) = \sum_{k=0}^n
\genfrac{[}{]}{0pt}{}{n}{k}_s x^k$ in $R[X]$ over any semiring $R$ for $s \ge 1$. -/
theorem risingLevelPoly_eq_sum_stirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) (R : Type*) [Semiring R]
    (n : ℕ) :
    risingLevelPoly s R n =
      ∑ k ∈ Finset.range (n + 1), C (stirlingFirstLevel s n k : R) * (X : R[X]) ^ k := by
  rw [← map_risingLevelPoly s (Nat.castRingHom R) n,
    risingLevelPoly_nat_eq_sum_stirlingFirstLevel hs, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Pointwise evaluation of `risingLevelPoly_eq_sum_stirlingFirstLevel` over any commutative
semiring $R$ for $s \ge 1$. -/
theorem eval_risingLevelPoly_eq_sum_stirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) {R : Type*}
    [CommSemiring R] (n : ℕ) (x : R) :
    ∏ j ∈ Finset.range n, (x + ((j ^ s : ℕ) : R)) =
      ∑ k ∈ Finset.range (n + 1), (stirlingFirstLevel s n k : R) * x ^ k := by
  rw [← eval_risingLevelPoly, risingLevelPoly_eq_sum_stirlingFirstLevel hs, eval_finsetSum]
  simp

/-- Coefficient of $X^k$ in `risingLevelPoly s R n` for $s \ge 1$. -/
@[simp, grind =]
theorem coeff_risingLevelPoly {s : ℕ} (hs : 1 ≤ s) (R : Type*) [Semiring R] (n k : ℕ) :
    (risingLevelPoly s R n).coeff k = (stirlingFirstLevel s n k : R) := by
  rw [risingLevelPoly_eq_sum_stirlingFirstLevel hs, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [stirlingFirstLevel_eq_zero_of_lt (by omega : n < k)]

private lemma X_pow_int_eq_sum_stirlingSecondLevel_fallingLevelPoly {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (stirlingSecondLevel s n k : ℤ) • fallingLevelPoly s ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        fallingLevelPoly s ℤ k * X =
          fallingLevelPoly s ℤ (k + 1) + ((k ^ s : ℕ) : ℤ) • fallingLevelPoly s ℤ k := by
      intro k
      rw [fallingLevelPoly_succ, zsmul_eq_mul, Int.cast_natCast, C_eq_natCast]
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((stirlingSecondLevel s n k : ℤ) * ((k ^ s : ℕ) : ℤ)) •
              fallingLevelPoly s ℤ k =
          ∑ k ∈ Finset.range (n + 1),
            (((k + 1) ^ s * stirlingSecondLevel s n (k + 1) : ℕ) : ℤ) •
              fallingLevelPoly s ℤ (k + 1) := by
      have htop :
          ((stirlingSecondLevel s n (n + 1) : ℤ) * (((n + 1) ^ s : ℕ) : ℤ)) •
            fallingLevelPoly s ℤ (n + 1) = 0 := by
        rw [stirlingSecondLevel_eq_zero_of_lt n.lt_succ_self, Nat.cast_zero, zero_mul,
          zero_smul]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      rw [Nat.zero_pow (by omega : 0 < s), Nat.cast_zero, mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, Nat.cast_mul]
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [smul_mul_assoc, hstep, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [stirlingSecondLevel_succ_zero, Nat.cast_zero, zero_smul, add_zero,
      stirlingSecondLevel_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]

/-- Monomial expansion for $s \ge 1$:
$X^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_s X(X - 1^s)\cdots(X - (k - 1)^s)$ in $R[X]$
over any ring $R$. -/
theorem X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly {s : ℕ} (hs : 1 ≤ s) (R : Type*)
    [Ring R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C (stirlingSecondLevel s n k : R) * fallingLevelPoly s R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (X_pow_int_eq_sum_stirlingSecondLevel_fallingLevelPoly hs n)
  simp only [Polynomial.coe_mapRingHom, map_pow, map_X, map_sum, map_zsmul,
    map_fallingLevelPoly] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_natCast, smul_eq_C_mul]

/-- Pointwise evaluation of `X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly` over any
commutative ring $R$ for $s \ge 1$:
$x^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_s \prod_{j=0}^{k-1} (x - j^s)$. -/
theorem pow_eq_sum_stirlingSecondLevel_eval_fallingLevelPoly {s : ℕ} (hs : 1 ≤ s) {R : Type*}
    [CommRing R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (stirlingSecondLevel s n k : R) *
          ∏ j ∈ Finset.range k, (x - ((j ^ s : ℕ) : R)) := by
  have h := congrArg (Polynomial.eval x)
    (X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly hs R n)
  simpa [eval_finsetSum, eval_fallingLevelPoly] using h


/-! ### Signed higher-level Stirling numbers and two-sided orthogonality -/


/-- Signed Stirling number of the first kind with level `s`:
$s_s(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_s \in \mathbb{Z}$. -/
def signedStirlingFirstLevel (s n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (stirlingFirstLevel s n k : ℤ)

/-- Definitional unfolding of `signedStirlingFirstLevel`. -/
theorem signedStirlingFirstLevel_def (s n k : ℕ) :
    signedStirlingFirstLevel s n k =
      (-1 : ℤ) ^ (n - k) * (stirlingFirstLevel s n k : ℤ) :=
  rfl

/-- Base value $s_s(0, 0) = 1$. -/
theorem signedStirlingFirstLevel_zero_zero (s : ℕ) : signedStirlingFirstLevel s 0 0 = 1 := by
  simp [signedStirlingFirstLevel_def]

@[simp, grind =]
theorem signedStirlingFirstLevel_zero_succ (s k : ℕ) :
    signedStirlingFirstLevel s 0 (k + 1) = 0 := by
  simp [signedStirlingFirstLevel_def]

@[simp, grind =]
theorem signedStirlingFirstLevel_succ_zero (s n : ℕ) :
    signedStirlingFirstLevel s (n + 1) 0 = 0 := by
  simp [signedStirlingFirstLevel_def]

/-- Vanishing above the main diagonal: `signedStirlingFirstLevel s n k = 0` for `n < k`. -/
theorem signedStirlingFirstLevel_eq_zero_of_lt {s n k : ℕ} (h : n < k) :
    signedStirlingFirstLevel s n k = 0 := by
  simp [signedStirlingFirstLevel_def, stirlingFirstLevel_eq_zero_of_lt h]

@[simp, grind =]
theorem signedStirlingFirstLevel_self (s n : ℕ) : signedStirlingFirstLevel s n n = 1 := by
  simp [signedStirlingFirstLevel_def]

/-- Signed triangular recurrence
$s_s(n + 1, k + 1) = s_s(n, k) - n^s\, s_s(n, k + 1)$. -/
theorem signedStirlingFirstLevel_succ_succ (s n k : ℕ) :
    signedStirlingFirstLevel s (n + 1) (k + 1) =
      signedStirlingFirstLevel s n k -
        ((n ^ s : ℕ) : ℤ) * signedStirlingFirstLevel s n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [signedStirlingFirstLevel_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      signedStirlingFirstLevel_eq_zero_of_lt hlt,
      signedStirlingFirstLevel_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
    ring
  · rw [signedStirlingFirstLevel_self, signedStirlingFirstLevel_self,
      signedStirlingFirstLevel_eq_zero_of_lt n.lt_succ_self]
    ring
  · simp only [signedStirlingFirstLevel_def, Nat.succ_sub_succ_eq_sub,
      stirlingFirstLevel_succ_succ, Nat.cast_add, Nat.cast_mul]
    have hpow : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpow]
    ring



private lemma fallingLevelPoly_int_comp_neg_X (s n : ℕ) :
    (fallingLevelPoly s ℤ n).comp (-X) = (-1 : ℤ) ^ n • risingLevelPoly s ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingLevelPoly_succ, mul_comp, sub_comp, X_comp, C_comp, ih,
      risingLevelPoly_succ, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

private lemma risingLevelPoly_int_comp_neg_X (s n : ℕ) :
    (risingLevelPoly s ℤ n).comp (-X) = (-1 : ℤ) ^ n • fallingLevelPoly s ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingLevelPoly_succ, mul_comp, add_comp, X_comp, C_comp, ih,
      fallingLevelPoly_succ, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

/-- Monomial expansion for $s \ge 1$:
$X(X - 1^s)\cdots(X - (n - 1)^s) = \sum_{k=0}^n (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_s X^k$
in $R[X]$ over any ring $R$. -/
theorem fallingLevelPoly_eq_sum_signedStirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) (R : Type*)
    [Ring R] (n : ℕ) :
    fallingLevelPoly s R n =
      ∑ k ∈ Finset.range (n + 1), C (signedStirlingFirstLevel s n k : R) * (X : R[X]) ^ k := by
  have hint : fallingLevelPoly s ℤ n =
      ∑ k ∈ Finset.range (n + 1),
        C (signedStirlingFirstLevel s n k) * (X : ℤ[X]) ^ k := by
    have h := congrArg (fun p : ℤ[X] ↦ (-1 : ℤ) ^ n • p.comp (-X))
      (risingLevelPoly_eq_sum_stirlingFirstLevel hs ℤ n)
    have hzcomp : ∀ (c : ℤ) (p : ℤ[X]), (c • p).comp (-X) = c • p.comp (-X) := fun c p ↦ by
      simp [zsmul_eq_mul, mul_comp]
    simp only [risingLevelPoly_int_comp_neg_X, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp,
      Finset.smul_sum] at h
    refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, signedStirlingFirstLevel_def]
    have hneg : (-X : ℤ[X]) ^ k = C ((-1 : ℤ) ^ k) * (X : ℤ[X]) ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [hneg, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (n - k) := by
      have hn : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hn, mul_assoc, ← mul_pow]; simp
    calc (-1 : ℤ) ^ n * (stirlingFirstLevel s n k : ℤ) * (-1 : ℤ) ^ k
        = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ k) * (stirlingFirstLevel s n k : ℤ) := by ring
      _ = (-1 : ℤ) ^ (n - k) * (stirlingFirstLevel s n k : ℤ) := by rw [hpow]
  have hmap := congrArg (Polynomial.mapRingHom (Int.castRingHom R)) hint
  rw [Polynomial.coe_mapRingHom, map_fallingLevelPoly, Polynomial.map_sum] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp

/-- Over any ring $R$, for $s \ge 1$ the $k$-th coefficient of `fallingLevelPoly s R n` is
`signedStirlingFirstLevel s n k`. -/
@[simp, grind =]
theorem coeff_fallingLevelPoly {s : ℕ} (hs : 1 ≤ s) (R : Type*) [Ring R] (n k : ℕ) :
    (fallingLevelPoly s R n).coeff k = (signedStirlingFirstLevel s n k : R) := by
  rw [fallingLevelPoly_eq_sum_signedStirlingFirstLevel hs, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [signedStirlingFirstLevel_eq_zero_of_lt (by omega : n < k)]



private lemma eq_of_sum_C_fallingLevelPoly_eq {s : ℕ} (hs : 1 ≤ s) :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, Polynomial.C (a j) * fallingLevelPoly s ℤ j =
        ∑ j ∈ Finset.range N, Polynomial.C (b j) * fallingLevelPoly s ℤ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, coeff_fallingLevelPoly hs, signedStirlingFirstLevel_self,
      Int.cast_id, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → ℤ,
        ∑ j ∈ Finset.range N, c j * signedStirlingFirstLevel s j N = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [signedStirlingFirstLevel_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_fallingLevelPoly_eq hs N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- First level-$s$ Stirling orthogonality identity for $s \ge 1$:
$\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_s s_s(k, m) = \delta_{n, m}$. -/
theorem sum_stirlingSecondLevel_mul_signedStirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (stirlingSecondLevel s n k : ℤ) * signedStirlingFirstLevel s k m =
      if n = m then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff m)
    (X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly hs ℤ n)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, coeff_fallingLevelPoly hs,
    eq_comm] using h.symm

/-- Second level-$s$ Stirling orthogonality identity for $s \ge 1$:
$\sum_{k=0}^n s_s(n, k) \genfrac{\{}{\}}{0pt}{}{k}{m}_s = \delta_{n, m}$. -/
theorem sum_signedStirlingFirstLevel_mul_stirlingSecondLevel {s : ℕ} (hs : 1 ≤ s) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        signedStirlingFirstLevel s n k * (stirlingSecondLevel s k m : ℤ) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1),
            Polynomial.C (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstLevel s n k * (stirlingSecondLevel s k r : ℤ)) *
              fallingLevelPoly s ℤ r =
          ∑ r ∈ Finset.range (n + 1),
            Polynomial.C (if n = r then (1 : ℤ) else 0) * fallingLevelPoly s ℤ r := by
      calc
        ∑ r ∈ Finset.range (n + 1),
            Polynomial.C (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstLevel s n k * (stirlingSecondLevel s k r : ℤ)) *
              fallingLevelPoly s ℤ r
            = ∑ k ∈ Finset.range (n + 1),
                Polynomial.C (signedStirlingFirstLevel s n k) *
                  ∑ r ∈ Finset.range (n + 1),
                    Polynomial.C (stirlingSecondLevel s k r : ℤ) *
                      fallingLevelPoly s ℤ r := by
          simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              Polynomial.C (signedStirlingFirstLevel s n k) * (Polynomial.X : ℤ[X]) ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦
            congrArg (Polynomial.C (signedStirlingFirstLevel s n k) * ·) ?_
          rw [X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly hs ℤ k]
          refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun r _ hr ↦ ?_).symm
          have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [stirlingSecondLevel_eq_zero_of_lt hkr]
        _ = fallingLevelPoly s ℤ n :=
          (fallingLevelPoly_eq_sum_signedStirlingFirstLevel hs ℤ n).symm
        _ = ∑ r ∈ Finset.range (n + 1),
              Polynomial.C (if n = r then (1 : ℤ) else 0) *
                fallingLevelPoly s ℤ r := by
          simp [Finset.sum_ite_eq]
    exact eq_of_sum_C_fallingLevelPoly_eq hs (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := by omega
    rw [ite_eq_right hnm.ne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [stirlingSecondLevel_eq_zero_of_lt hkm]

/-- Section 5 orthogonality relation for $s \ge 1$:
$\sum_{l=j}^m (-1)^{l - j} \genfrac{[}{]}{0pt}{}{m}{l}_s \genfrac{\{}{\}}{0pt}{}{l}{j}_s =
\delta_{m, j}$. -/
theorem sum_stirlingFirstLevel_mul_stirlingSecondLevel_eq_ite {s : ℕ} (hs : 1 ≤ s) (m j : ℕ) :
    ∑ l ∈ Finset.Icc j m,
        (-1 : ℤ) ^ (l - j) * (stirlingFirstLevel s m l : ℤ) * (stirlingSecondLevel s l j : ℤ) =
      if m = j then 1 else 0 := by
  by_cases hjm : j ≤ m
  · have hsum :
        ∑ l ∈ Finset.Icc j m,
            (-1 : ℤ) ^ (l - j) * (stirlingFirstLevel s m l : ℤ) *
              (stirlingSecondLevel s l j : ℤ) =
          (-1 : ℤ) ^ (m - j) *
            ∑ l ∈ Finset.range (m + 1),
              signedStirlingFirstLevel s m l * (stirlingSecondLevel s l j : ℤ) := by
      have hsubset :
          ∑ l ∈ Finset.range (m + 1),
              signedStirlingFirstLevel s m l * (stirlingSecondLevel s l j : ℤ) =
            ∑ l ∈ Finset.Icc j m,
              signedStirlingFirstLevel s m l * (stirlingSecondLevel s l j : ℤ) := by
        refine (Finset.sum_subset (fun l hl ↦ by
          rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)) fun l hl hnl ↦ ?_).symm
        have hlj : l < j := by
          rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hnl; omega
        simp [stirlingSecondLevel_eq_zero_of_lt hlj]
      rw [hsubset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [signedStirlingFirstLevel_def]
      have hsign : (-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ (m - l) = (-1 : ℤ) ^ (l - j) := by
        have h1 : (m - j) + (m - l) = (l - j) + 2 * (m - l) := by omega
        rw [← pow_add, h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc (-1 : ℤ) ^ (l - j) * (stirlingFirstLevel s m l : ℤ) * (stirlingSecondLevel s l j : ℤ)
          = ((-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ (m - l)) *
              ((stirlingFirstLevel s m l : ℤ) * (stirlingSecondLevel s l j : ℤ)) := by
            rw [hsign]; ring
        _ = (-1 : ℤ) ^ (m - j) *
              ((-1 : ℤ) ^ (m - l) * (stirlingFirstLevel s m l : ℤ) *
                (stirlingSecondLevel s l j : ℤ)) := by ring
    rw [hsum, sum_signedStirlingFirstLevel_mul_stirlingSecondLevel hs]
    split_ifs with h
    · subst h; simp
    · simp
  · have hmj : m < j := by omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_right hmj.ne]

/-- Section 5 dual orthogonality relation for $s \ge 1$:
$\sum_{l=j}^m (-1)^{l - j} \genfrac{\{}{\}}{0pt}{}{m}{l}_s \genfrac{[}{]}{0pt}{}{l}{j}_s =
\delta_{m, j}$. -/
theorem sum_stirlingSecondLevel_mul_stirlingFirstLevel_eq_ite {s : ℕ} (hs : 1 ≤ s) (m j : ℕ) :
    ∑ l ∈ Finset.Icc j m,
        (-1 : ℤ) ^ (l - j) * (stirlingSecondLevel s m l : ℤ) * (stirlingFirstLevel s l j : ℤ) =
      if m = j then 1 else 0 := by
  by_cases hjm : j ≤ m
  · have hsub : Finset.Icc j m ⊆ Finset.range (m + 1) := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
    have hsubset :
        ∑ l ∈ Finset.range (m + 1),
            (stirlingSecondLevel s m l : ℤ) * signedStirlingFirstLevel s l j =
          ∑ l ∈ Finset.Icc j m,
            (-1 : ℤ) ^ (l - j) * (stirlingSecondLevel s m l : ℤ) *
              (stirlingFirstLevel s l j : ℤ) := by
      rw [← Finset.sum_subset hsub fun l hl hnl ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [signedStirlingFirstLevel_def]; ring
      · have hlj : l < j := by
          rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hnl; omega
        simp [signedStirlingFirstLevel_eq_zero_of_lt hlj]
    rw [← hsubset, sum_stirlingSecondLevel_mul_signedStirlingFirstLevel hs]
  · have hmj : m < j := by omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_right hmj.ne]


/-! ### Central factorial polynomials and level-2 identifications -/


section CentralFactorialPoly

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The central factorial polynomial
$x^{[k]} = x \bigl(x + \frac{k}{2} - 1\bigr)\bigl(x + \frac{k}{2} - 2\bigr)\cdots
\bigl(x - \frac{k}{2} + 1\bigr) \in R[X]$ (with $x^{[0]} = 1$). -/
noncomputable def centralFactorialPoly : ℕ → R[X]
  | 0 => 1
  | k + 1 => X * ∏ j ∈ Finset.Icc 1 k, (X + C (algebraMap ℚ R (((k + 1 : ℚ) / 2) - (j : ℚ))))

/-- Unfolding identity for `centralFactorialPoly`. -/
theorem centralFactorialPoly_def (k : ℕ) :
    centralFactorialPoly R k =
      match k with
      | 0 => 1
      | k + 1 =>
        X * ∏ j ∈ Finset.Icc 1 k, (X + C (algebraMap ℚ R (((k + 1 : ℚ) / 2) - (j : ℚ)))) := by
  cases k <;> rfl

@[simp, grind =]
theorem centralFactorialPoly_zero : centralFactorialPoly R 0 = 1 := rfl

@[simp, grind =]
theorem centralFactorialPoly_one : centralFactorialPoly R 1 = X := by
  rw [centralFactorialPoly_def]
  dsimp only
  rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, mul_one]

/-- Even-index specialization:
$x^{[2m]} = x^2 (x^2 - 1^2) \cdots (x^2 - (m - 1)^2) = \text{fallingLevelPoly } 2\, m\, (X^2)$. -/
theorem centralFactorialPoly_two_mul (m : ℕ) :
    centralFactorialPoly R (2 * m) = (fallingLevelPoly 2 R m).comp (X ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fallingLevelPoly_succ, mul_comp, sub_comp, X_comp, C_comp, ← ih]
    cases m with
    | zero =>
      rw [Nat.zero_add, mul_one, show (2 : ℕ) = 1 + 1 by rfl, centralFactorialPoly_def]
      dsimp only
      rw [Finset.Icc_self, Finset.prod_singleton]
      have h0 : (((1 : ℕ) : ℚ) + 1) / 2 - ((1 : ℕ) : ℚ) = 0 := by norm_num
      rw [h0, map_zero, map_zero, add_zero, Nat.mul_zero, centralFactorialPoly_zero, one_mul,
        Nat.zero_pow (by decide : 0 < 2), Nat.cast_zero, map_zero, sub_zero, sq]
    | succ m =>
      have hsucc : 2 * (m + 2) = (2 * m + 3) + 1 := by omega
      have hprev : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsucc, centralFactorialPoly_def, hprev, centralFactorialPoly_def]
      dsimp only
      have hsplit_lhs :
          ∏ j ∈ Finset.Icc 1 (2 * m + 3),
              (X + C (algebraMap ℚ R ((((2 * m + 3 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) =
            ((X + C (algebraMap ℚ R ((m + 1 : ℚ)))) *
              (X + C (algebraMap ℚ R (-((m + 1 : ℚ)))))) *
              ∏ j ∈ Finset.Icc 1 (2 * m + 1),
                (X + C (algebraMap ℚ R ((((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) := by
        have hIcc : Finset.Icc 1 (2 * m + 3) =
            insert 1 (insert (2 * m + 3) (Finset.Icc 2 (2 * m + 2))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        have hshift :
            ∏ j ∈ Finset.Icc 2 (2 * m + 2),
                (X + C (algebraMap ℚ R ((((2 * m + 3 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) =
              ∏ j ∈ Finset.Icc 1 (2 * m + 1),
                (X + C (algebraMap ℚ R ((((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) := by
          refine Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
            (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
            (fun j hj ↦ ?_)
          · rw [Finset.mem_Icc] at hj ⊢; omega
          · rw [Finset.mem_Icc] at ha hb; omega
          · rw [Finset.mem_Icc] at hj
            have hq : (((2 * m + 3 : ℕ) : ℚ) + 1) / 2 - (j : ℚ) =
                (((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - ((j - 1 : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hq]
        rw [hshift]
        have hc1 : (((2 * m + 3 : ℕ) : ℚ) + 1) / 2 - ((1 : ℕ) : ℚ) = (m + 1 : ℚ) := by
          push_cast; ring
        have hc2 : (((2 * m + 3 : ℕ) : ℚ) + 1) / 2 - ((2 * m + 3 : ℕ) : ℚ) = -((m + 1 : ℚ)) := by
          push_cast; ring
        rw [hc1, hc2, mul_assoc]
      rw [hsplit_lhs]
      have hdiffsq :
          (X + C (algebraMap ℚ R (m + 1 : ℚ))) * (X + C (algebraMap ℚ R (-(m + 1 : ℚ)))) =
            X ^ 2 - C ((((m + 1) ^ 2 : ℕ) : R)) := by
        simp only [map_neg, map_add, map_natCast, map_one]
        push_cast
        ring
      calc X * ((X + C (algebraMap ℚ R (m + 1 : ℚ))) *
              (X + C (algebraMap ℚ R (-(m + 1 : ℚ)))) *
              ∏ j ∈ Finset.Icc 1 (2 * m + 1),
                (X + C (algebraMap ℚ R ((((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))))
          = (X * ∏ j ∈ Finset.Icc 1 (2 * m + 1),
                (X + C (algebraMap ℚ R ((((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - (j : ℚ))))) *
              ((X + C (algebraMap ℚ R (m + 1 : ℚ))) *
                (X + C (algebraMap ℚ R (-(m + 1 : ℚ))))) := by ring
        _ = (X * ∏ j ∈ Finset.Icc 1 (2 * m + 1),
                (X + C (algebraMap ℚ R ((((2 * m + 1 : ℕ) : ℚ) + 1) / 2 - (j : ℚ))))) *
              (X ^ 2 - C ((((m + 1) ^ 2 : ℕ) : R))) := by rw [hdiffsq]

/-- Odd-index product representation:
$x^{[2m + 1]} = x \prod_{i=0}^{m - 1} \bigl(x^2 - (i + \tfrac{1}{2})^2\bigr)$. -/
theorem centralFactorialPoly_two_mul_add_one (m : ℕ) :
    centralFactorialPoly R (2 * m + 1) =
      X * ∏ i ∈ Finset.range m, (X ^ 2 - C (algebraMap ℚ R (((i : ℚ) + 1 / 2) ^ 2))) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add, centralFactorialPoly_def]
    dsimp only
    rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, Finset.range_zero, Finset.prod_empty]
  | succ m ih =>
    have hsucc : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have hprev : 2 * m + 1 = (2 * m) + 1 := by omega
    rw [hsucc, centralFactorialPoly_def, Finset.prod_range_succ, ← mul_assoc, ← ih,
      hprev, centralFactorialPoly_def]
    dsimp only
    have hIcc : Finset.Icc 1 (2 * m + 2) =
        insert 1 (insert (2 * m + 2) (Finset.Icc 2 (2 * m + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hshift :
        ∏ j ∈ Finset.Icc 2 (2 * m + 1),
            (X + C (algebraMap ℚ R ((((2 * m + 2 : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) =
          ∏ j ∈ Finset.Icc 1 (2 * m),
            (X + C (algebraMap ℚ R ((((2 * m : ℕ) : ℚ) + 1) / 2 - (j : ℚ)))) := by
      refine Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
        (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_Icc] at hj
        have hq : (((2 * m + 2 : ℕ) : ℚ) + 1) / 2 - (j : ℚ) =
            (((2 * m : ℕ) : ℚ) + 1) / 2 - ((j - 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hq]
    rw [hshift]
    have hc1 : (((2 * m + 2 : ℕ) : ℚ) + 1) / 2 - ((1 : ℕ) : ℚ) = (m : ℚ) + 1 / 2 := by
      push_cast; ring
    have hc2 : (((2 * m + 2 : ℕ) : ℚ) + 1) / 2 - ((2 * m + 2 : ℕ) : ℚ) = -((m : ℚ) + 1 / 2) := by
      push_cast; ring
    rw [hc1, hc2]
    have hdiffsq :
        (X + C (algebraMap ℚ R ((m : ℚ) + 1 / 2))) *
            (X + C (algebraMap ℚ R (-((m : ℚ) + 1 / 2)))) =
          X ^ 2 - C (algebraMap ℚ R (((m : ℚ) + 1 / 2) ^ 2)) := by
      simp only [map_neg, map_pow]
      ring
    calc X * ((X + C (algebraMap ℚ R ((m : ℚ) + 1 / 2))) *
            ((X + C (algebraMap ℚ R (-((m : ℚ) + 1 / 2)))) *
              ∏ j ∈ Finset.Icc 1 (2 * m),
                (X + C (algebraMap ℚ R ((((2 * m : ℕ) : ℚ) + 1) / 2 - (j : ℚ))))))
        = (X * ∏ j ∈ Finset.Icc 1 (2 * m),
              (X + C (algebraMap ℚ R ((((2 * m : ℕ) : ℚ) + 1) / 2 - (j : ℚ))))) *
            ((X + C (algebraMap ℚ R ((m : ℚ) + 1 / 2))) *
              (X + C (algebraMap ℚ R (-((m : ℚ) + 1 / 2))))) := by ring
      _ = (X * ∏ j ∈ Finset.Icc 1 (2 * m),
              (X + C (algebraMap ℚ R ((((2 * m : ℕ) : ℚ) + 1) / 2 - (j : ℚ))))) *
            (X ^ 2 - C (algebraMap ℚ R (((m : ℚ) + 1 / 2) ^ 2))) := by rw [hdiffsq]

/-- Every `centralFactorialPoly R k` is monic. -/
theorem monic_centralFactorialPoly (k : ℕ) : (centralFactorialPoly R k).Monic := by
  cases k with
  | zero => exact monic_one
  | succ k =>
    rw [centralFactorialPoly_def]
    exact monic_X.mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)

/-- Over a nontrivial ring $R$, `centralFactorialPoly R k` has degree `k`. -/
@[simp]
theorem natDegree_centralFactorialPoly [Nontrivial R] (k : ℕ) :
    (centralFactorialPoly R k).natDegree = k := by
  cases k with
  | zero => simp
  | succ k =>
    have hprod_deg : ∀ (s : Finset ℕ) (f : ℕ → R),
        (∏ j ∈ s, (X + C (f j))).Monic ∧ (∏ j ∈ s, (X + C (f j))).natDegree = #s := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨monic_one, natDegree_one⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine ⟨(monic_X_add_C _).mul ih.1, ?_⟩
        rw [(monic_X_add_C _).natDegree_mul ih.1, natDegree_X_add_C, ih.2, add_comm]
    have hp := hprod_deg (Finset.Icc 1 k)
      (fun j ↦ algebraMap ℚ R (((k + 1 : ℚ) / 2) - (j : ℚ)))
    rw [centralFactorialPoly_def]
    dsimp only
    rw [monic_X.natDegree_mul hp.1, natDegree_X, hp.2, Nat.card_Icc]
    omega

/-- Ring homomorphisms of commutative $\mathbb{Q}$-algebras preserve `centralFactorialPoly`. -/
@[simp]
theorem map_centralFactorialPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    (centralFactorialPoly R k).map f = centralFactorialPoly S k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [centralFactorialPoly_def, centralFactorialPoly_def]
    dsimp only
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, RingHom.map_rat_algebraMap]

end CentralFactorialPoly

private lemma centralFactorialPoly_two_mul_eq_prod (m : ℕ) :
    centralFactorialPoly ℚ (2 * (m + 1)) =
      X ^ 2 * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, mul_one, show (2 : ℕ) = 2 * 1 by rfl, centralFactorialPoly_two_mul,
      fallingLevelPoly_succ, fallingLevelPoly_zero, one_mul,
      Nat.zero_pow (by decide : 0 < 2), Nat.cast_zero, map_zero, sub_zero, X_comp,
      Finset.Icc_eq_empty (by decide), Finset.prod_empty, mul_one]
  | succ m ih =>
    rw [centralFactorialPoly_two_mul, fallingLevelPoly_succ, mul_comp, sub_comp, X_comp, C_comp,
      ← centralFactorialPoly_two_mul, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring

private lemma prod_evenInt_comp_shift (m : ℕ) (s : ℚ) (hs : s = 1 / 2 ∨ s = -1 / 2) :
    ((X + C s) ^ 2 * ∏ i ∈ Finset.Icc 1 m, ((X + C s) ^ 2 - C ((i : ℚ) ^ 2))) =
      ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1 / 2)))) *
        ∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)) := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, Finset.range_zero, Finset.prod_empty]
    rcases hs with rfl | rfl <;> exact Polynomial.funext fun x ↦ by simp; ring
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← mul_assoc, ih, Finset.prod_range_succ]
    have hfac :
        (X + C (2 * s * ((m : ℚ) + 1 / 2))) * ((X + C s) ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2)) =
          (X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1 / 2))) *
            (X ^ 2 - C (((m : ℚ) + 1 / 2) ^ 2)) := by
      rcases hs with rfl | rfl <;> exact Polynomial.funext fun x ↦ by simp; ring
    calc ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1 / 2))) *
            ∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2))) *
          ((X + C s) ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2))
        = (X + C s) * ((X + C (2 * s * ((m : ℚ) + 1 / 2))) *
            ((X + C s) ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2))) *
            ∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)) := by ring
      _ = (X + C s) * ((X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1 / 2))) *
            (X ^ 2 - C (((m : ℚ) + 1 / 2) ^ 2))) *
            ∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)) := by rw [hfac]
      _ = ((X + C s) * (X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1 / 2)))) *
            ((∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2))) *
              (X ^ 2 - C (((m : ℚ) + 1 / 2) ^ 2))) := by ring

private lemma prod_oddHalf_comp_shift (m : ℕ) (s : ℚ) (hs : s = 1 / 2 ∨ s = -1 / 2) :
    ((X + C s) * ∏ j ∈ Finset.range (m + 1), ((X + C s) ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2))) =
      ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1)))) *
        (X * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2))) := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton, Finset.Icc_eq_empty (by decide),
      Finset.prod_empty]
    rcases hs with rfl | rfl <;> exact Polynomial.funext fun x ↦ by simp; ring
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hfac :
        (X + C (2 * s * ((m : ℚ) + 1))) *
            ((X + C s) ^ 2 - C ((((m + 1 : ℕ) : ℚ) + 1 / 2) ^ 2)) =
          (X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1))) *
            (X ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2)) := by
      rcases hs with rfl | rfl <;> exact Polynomial.funext fun x ↦ by simp; ring
    calc ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1))) *
            (X * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2)))) *
          ((X + C s) ^ 2 - C ((((m + 1 : ℕ) : ℚ) + 1 / 2) ^ 2))
        = (X + C s) * ((X + C (2 * s * ((m : ℚ) + 1))) *
            ((X + C s) ^ 2 - C ((((m + 1 : ℕ) : ℚ) + 1 / 2) ^ 2))) *
            (X * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2))) := by ring
      _ = (X + C s) * ((X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1))) *
            (X ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2))) *
            (X * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2))) := by rw [hfac]
      _ = ((X + C s) * (X + C (2 * s * (((m + 1 : ℕ) : ℚ) + 1)))) *
            (X * ((∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2))) *
              (X ^ 2 - C (((m + 1 : ℕ) : ℚ) ^ 2)))) := by ring

private lemma centralFactorialPoly_comp_add_sub_comp_sub {k : ℕ} (hk : 1 ≤ k) :
    (centralFactorialPoly ℚ k).comp (X + C (1 / 2 : ℚ)) -
        (centralFactorialPoly ℚ k).comp (X - C (1 / 2 : ℚ)) =
      C (k : ℚ) * centralFactorialPoly ℚ (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m
    · omega
    · rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      have hshift (s : ℚ) (hs : s = 1 / 2 ∨ s = -1 / 2) :
          (centralFactorialPoly ℚ (2 * (m + 1))).comp (X + C s) =
            ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1 / 2)))) *
              ∏ j ∈ Finset.range m, (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)) := by
        rw [centralFactorialPoly_two_mul_eq_prod, mul_comp, pow_comp, X_comp,
          Polynomial.prod_comp]
        have hterm :
            ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2)).comp (X + C s) =
              ∏ i ∈ Finset.Icc 1 m, ((X + C s) ^ 2 - C ((i : ℚ) ^ 2)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [sub_comp, pow_comp, X_comp, C_comp]
        rw [hterm]
        exact prod_evenInt_comp_shift m s hs
      have hplus := hshift (1 / 2) (Or.inl rfl)
      have hminus := hshift (-1 / 2) (Or.inr rfl)
      have hsub_eq : X + C (-1 / 2 : ℚ) = X - C (1 / 2 : ℚ) := Polynomial.funext fun x ↦ by
        simp; ring
      rw [hsub_eq] at hminus
      rw [hplus, hminus, ← sub_mul, centralFactorialPoly_two_mul_add_one]
      have hcoeff :
          (X + C (1 / 2 : ℚ)) * (X + C (2 * (1 / 2 : ℚ) * ((m : ℚ) + 1 / 2))) -
            (X - C (1 / 2 : ℚ)) * (X + C (2 * (-1 / 2 : ℚ) * ((m : ℚ) + 1 / 2))) =
            C ((2 * (m + 1) : ℕ) : ℚ) * X := Polynomial.funext fun x ↦ by
        simp; ring
      rw [hcoeff]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
  · rcases m with _ | m
    · exact Polynomial.funext fun x ↦ by
        simp [centralFactorialPoly_one, centralFactorialPoly_zero]; ring
    · rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega]
      have hshift (s : ℚ) (hs : s = 1 / 2 ∨ s = -1 / 2) :
          (centralFactorialPoly ℚ (2 * (m + 1) + 1)).comp (X + C s) =
            ((X + C s) * (X + C (2 * s * ((m : ℚ) + 1)))) *
              (X * ∏ i ∈ Finset.Icc 1 m, (X ^ 2 - C ((i : ℚ) ^ 2))) := by
        rw [centralFactorialPoly_two_mul_add_one, mul_comp, X_comp, Polynomial.prod_comp]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        have hterm :
            ∏ j ∈ Finset.range (m + 1),
                (X ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)).comp (X + C s) =
              ∏ j ∈ Finset.range (m + 1), ((X + C s) ^ 2 - C (((j : ℚ) + 1 / 2) ^ 2)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [sub_comp, pow_comp, X_comp, C_comp]
        rw [hterm]
        exact prod_oddHalf_comp_shift m s hs
      have hplus := hshift (1 / 2) (Or.inl rfl)
      have hminus := hshift (-1 / 2) (Or.inr rfl)
      have hsub_eq : X + C (-1 / 2 : ℚ) = X - C (1 / 2 : ℚ) := Polynomial.funext fun x ↦ by
        simp; ring
      rw [hsub_eq] at hminus
      rw [hplus, hminus, ← sub_mul, centralFactorialPoly_two_mul_eq_prod]
      have hcoeff :
          (X + C (1 / 2 : ℚ)) * (X + C (2 * (1 / 2 : ℚ) * ((m : ℚ) + 1))) -
            (X - C (1 / 2 : ℚ)) * (X + C (2 * (-1 / 2 : ℚ) * ((m : ℚ) + 1))) =
            C ((2 * (m + 1) + 1 : ℕ) : ℚ) * X := Polynomial.funext fun x ↦ by
        simp; ring
      rw [hcoeff]
      ring

private noncomputable def centralDiff : ℕ → ℚ[X] → ℚ[X]
  | 0, f => f
  | r + 1, f => centralDiff r (f.comp (X + C (1 / 2 : ℚ)) - f.comp (X - C (1 / 2 : ℚ)))

private lemma centralDiff_add (r : ℕ) (f g : ℚ[X]) :
    centralDiff r (f + g) = centralDiff r f + centralDiff r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    simp only [centralDiff, add_comp]
    rw [show f.comp (X + C (1 / 2)) + g.comp (X + C (1 / 2)) -
        (f.comp (X - C (1 / 2)) + g.comp (X - C (1 / 2))) =
        (f.comp (X + C (1 / 2)) - f.comp (X - C (1 / 2))) +
        (g.comp (X + C (1 / 2)) - g.comp (X - C (1 / 2))) by ring, ih]

private lemma centralDiff_C_mul (r : ℕ) (c : ℚ) (f : ℚ[X]) :
    centralDiff r (C c * f) = C c * centralDiff r f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [centralDiff, mul_comp, C_comp, ← mul_sub, ih]

private lemma centralDiff_zero_poly (r : ℕ) : centralDiff r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [centralDiff, ih]

private lemma centralDiff_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → ℚ[X]) :
    centralDiff r (∑ i ∈ s, f i) = ∑ i ∈ s, centralDiff r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centralDiff_zero_poly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, centralDiff_add, ih]

private lemma eval_zero_centralDiff (r : ℕ) (f : ℚ[X]) :
    (centralDiff r f).eval 0 =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * f.eval ((j : ℚ) - (r : ℚ) / 2) := by
  induction r generalizing f with
  | zero => simp [centralDiff]
  | succ r ih =>
    rw [centralDiff, ih]
    simp only [eval_sub, eval_comp, eval_add, eval_sub, eval_X, eval_C]
    have hsplit :
        ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) *
              (f.eval ((j : ℚ) - (r : ℚ) / 2 + 1 / 2) -
                f.eval ((j : ℚ) - (r : ℚ) / 2 - 1 / 2)) =
          (∑ j ∈ Finset.range (r + 1),
              (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) *
                f.eval ((j : ℚ) - (r : ℚ) / 2 + 1 / 2)) -
            ∑ j ∈ Finset.range (r + 1),
              (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) *
                f.eval ((j : ℚ) - (r : ℚ) / 2 - 1 / 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have hfirst :
        ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * f.eval ((j : ℚ) - (r : ℚ) / 2 + 1 / 2) =
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose j : ℚ) *
              f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_add_right]
      congr 2
      push_cast
      ring
    have hsecond :
        ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * f.eval ((j : ℚ) - (r : ℚ) / 2 - 1 / 2) =
          -∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ ((r + 1) - j) * (r.choose j : ℚ) *
              f.eval ((j : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : r + 1 - j = (r - j) + 1 := by omega
      rw [hsub, pow_succ]
      have harg : (j : ℚ) - (r : ℚ) / 2 - 1 / 2 = (j : ℚ) - ((r + 1 : ℕ) : ℚ) / 2 := by
        push_cast; ring
      rw [harg]
      ring
    rw [hfirst, hsecond, sub_neg_eq_add]
    have hlhs :
        (∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose j : ℚ) *
              f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2)) +
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ ((r + 1) - j) * (r.choose j : ℚ) *
              f.eval ((j : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) =
          (∑ j ∈ Finset.range r,
              (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose j : ℚ) *
                f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2)) +
            (r.choose r : ℚ) * f.eval (((r + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) +
            ((-1 : ℚ) ^ (r + 1) * f.eval (0 - ((r + 1 : ℕ) : ℚ) / 2) +
              ∑ j ∈ Finset.range r,
                (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose (j + 1) : ℚ) *
                  f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2)) := by
      rw [Finset.sum_range_succ _ r, Nat.sub_self, pow_zero, one_mul,
        Finset.sum_range_succ' _ r, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.cast_zero]
      ring
    have hrhs :
        ∑ j ∈ Finset.range (r + 2),
            (-1 : ℚ) ^ (r + 1 - j) * ((r + 1).choose j : ℚ) *
              f.eval ((j : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) =
          (∑ j ∈ Finset.range r,
              (-1 : ℚ) ^ (r + 1 - (j + 1)) * ((r + 1).choose (j + 1) : ℚ) *
                f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2)) +
            ((r + 1).choose (r + 1) : ℚ) * f.eval (((r + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) +
            (-1 : ℚ) ^ (r + 1) * f.eval (0 - ((r + 1 : ℕ) : ℚ) / 2) := by
      rw [Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ' _ r, Nat.sub_self, pow_zero,
        one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
      ring
    rw [hlhs, hrhs]
    have hmid :
        (∑ j ∈ Finset.range r,
            (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose j : ℚ) *
              f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2)) +
          ∑ j ∈ Finset.range r,
            (-1 : ℚ) ^ ((r + 1) - (j + 1)) * (r.choose (j + 1) : ℚ) *
              f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) =
          ∑ j ∈ Finset.range r,
            (-1 : ℚ) ^ (r + 1 - (j + 1)) * ((r + 1).choose (j + 1) : ℚ) *
              f.eval (((j + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, add_comm j 1]
      push_cast
      ring
    rw [Nat.choose_self, Nat.choose_self]
    linarith

private lemma centralDiff_centralFactorialPoly (r k : ℕ) :
    centralDiff r (centralFactorialPoly ℚ k) =
      if r ≤ k then
        C ((Nat.descFactorial k r : ℕ) : ℚ) * centralFactorialPoly ℚ (k - r)
      else 0 := by
  induction r generalizing k with
  | zero => simp [centralDiff]
  | succ r ih =>
    rw [centralDiff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [centralFactorialPoly_zero, one_comp, one_comp, sub_self,
        ite_eq_right (by omega : ¬ r + 1 ≤ 0)]
      clear ih
      induction r with
      | zero => rfl
      | succ r ih => simp [centralDiff, ih]
    · rw [centralFactorialPoly_comp_add_sub_comp_sub hk, centralDiff_C_mul, ih (k - 1)]
      split_ifs with h1 h2 h2
      · cases k with
        | zero => omega
        | succ k' =>
          rw [Nat.add_sub_cancel, ← mul_assoc, ← C_mul, ← Nat.cast_mul,
            Nat.succ_sub_succ_eq_sub, ← Nat.succ_descFactorial_succ k' r]
      · omega
      · omega
      · simp

private lemma eval_zero_centralFactorialPoly (m : ℕ) :
    (centralFactorialPoly ℚ m).eval 0 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [centralFactorialPoly_def]
    dsimp only
    simp

private lemma exists_centralFactorialPoly_expansion' (p : ℚ[X]) :
    ∀ n : ℕ, p.natDegree ≤ n →
      ∃ c : ℕ → ℚ, p = ∑ k ∈ Finset.range (n + 1), C (c k) * centralFactorialPoly ℚ k := by
  intro n
  induction n generalizing p with
  | zero =>
    intro hdeg
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, centralFactorialPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hdeg
  | succ n ih =>
    intro hdeg
    let a := p.coeff (n + 1)
    let q := p - C a * centralFactorialPoly ℚ (n + 1)
    have hq_deg : q.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rcases eq_or_ne m (n + 1) with rfl | hne
      · have hlead : (centralFactorialPoly ℚ (n + 1)).coeff (n + 1) = 1 := by
          have hlc := (monic_centralFactorialPoly ℚ (n + 1)).leadingCoeff
          rwa [leadingCoeff, natDegree_centralFactorialPoly] at hlc
        simp [q, a, hlead]
      · have hmgt : n + 1 < m := by omega
        have hp0 : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hmgt)
        have hcf0 : (centralFactorialPoly ℚ (n + 1)).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_centralFactorialPoly]; exact hmgt)
        simp [q, hp0, hcf0]
    obtain ⟨c, hqc⟩ := ih q hq_deg
    refine ⟨fun k ↦ if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
            C (if k = n + 1 then a else c k) * centralFactorialPoly ℚ k =
          ∑ k ∈ Finset.range (n + 1), C (c k) * centralFactorialPoly ℚ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]
    rw [hsum, ← hqc]
    simp [q]

/-- Monomial expansion in the central factorial polynomial basis over any commutative
$\mathbb{Q}$-algebra $R$:
$X^n = \sum_{k=0}^n T(n, k)\, X(X + \frac{k}{2} - 1)\cdots(X - \frac{k}{2} + 1)$. -/
theorem X_pow_eq_sum_centralFactorialSecond_centralFactorialPoly (R : Type*) [CommRing R]
    [Algebra ℚ R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C (algebraMap ℚ R (centralFactorialSecond n k)) * centralFactorialPoly R k := by
  have hQ : (X : ℚ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), C (centralFactorialSecond n k) * centralFactorialPoly ℚ k := by
    obtain ⟨c, hc⟩ := exists_centralFactorialPoly_expansion' (X ^ n : ℚ[X]) n (by simp)
    have hcoeff : ∀ r ∈ Finset.range (n + 1), c r = centralFactorialSecond n r := by
      intro r hr
      have hdiff := congrArg (fun p ↦ (centralDiff r p).eval 0) hc
      rw [eval_zero_centralDiff, centralDiff_sum, eval_finsetSum] at hdiff
      simp_rw [centralDiff_C_mul, centralDiff_centralFactorialPoly] at hdiff
      have hrhs :
          (∑ k ∈ Finset.range (n + 1),
              (C (c k) *
                (if r ≤ k then C ((Nat.descFactorial k r : ℕ) : ℚ) * centralFactorialPoly ℚ (k - r)
                  else 0)).eval 0) =
            (r.factorial : ℚ) * c r := by
        rw [Finset.sum_eq_single r]
        · simp [Nat.descFactorial_self, mul_comm]
        · intro k _ hkr
          split_ifs with hrk
          · have hne0 : k - r ≠ 0 := by omega
            simp [eval_zero_centralFactorialPoly, hne0]
          · simp
        · intro hnr; exact absurd hr hnr
      rw [hrhs] at hdiff
      have hlhs :
          (∑ j ∈ Finset.range (r + 1),
              (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * (X ^ n : ℚ[X]).eval ((j : ℚ) - (r : ℚ) / 2)) =
            (r.factorial : ℚ) * centralFactorialSecond n r := by
        rw [centralFactorialSecond_def]
        have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [hlhs] at hdiff
      have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      exact mul_left_cancel₀ hr0 hdiff.symm
    rw [hc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff k hk]
  have hmap := congrArg (Polynomial.mapRingHom (algebraMap ℚ R)) hQ
  rw [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, map_centralFactorialPoly]

/-- Pointwise evaluation of `X_pow_eq_sum_centralFactorialSecond_centralFactorialPoly` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem pow_eq_sum_centralFactorialSecond_eval_centralFactorialPoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (centralFactorialSecond n k) * (centralFactorialPoly R k).eval x := by
  have h := congrArg (Polynomial.eval x)
    (X_pow_eq_sum_centralFactorialSecond_centralFactorialPoly R n)
  rw [eval_pow, eval_X, eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [eval_mul, eval_C]

private lemma eq_of_sum_C_fallingLevelPoly_rat_eq {s : ℕ} (hs : 1 ≤ s) :
    ∀ (N : ℕ) (a b : ℕ → ℚ),
      ∑ j ∈ Finset.range N, C (a j) * fallingLevelPoly s ℚ j =
        ∑ j ∈ Finset.range N, C (b j) * fallingLevelPoly s ℚ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_fallingLevelPoly hs, signedStirlingFirstLevel_self, Int.cast_one,
      mul_one] at hcoeff
    have hlow : ∀ c : ℕ → ℚ,
        ∑ j ∈ Finset.range N, c j * (signedStirlingFirstLevel s j N : ℚ) = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [signedStirlingFirstLevel_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero,
        mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_fallingLevelPoly_rat_eq hs N a b (add_right_cancel h) m hlt
    · exact hcoeff

private lemma comp_X_sq_injective : Function.Injective (fun p : ℚ[X] ↦ p.comp (X ^ 2)) := by
  intro p q h
  dsimp only at h
  ext m
  have hcoeff : ∀ (r : ℚ[X]) (i : ℕ), (r.comp (X ^ 2)).coeff (2 * i) = r.coeff i := by
    intro r i
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [add_comp, hp₁, hp₂]
    | monomial k a =>
      simp only [monomial_comp, C_mul_X_pow_eq_monomial, ← pow_mul, coeff_monomial]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : 2 * k ≠ 2 * i := by omega
        simp [hki, hne]
  rw [← hcoeff p m, ← hcoeff q m, h]



/-- Section 1 level-$2$ identification:
$\genfrac{\{}{\}}{0pt}{}{n}{k}_2 = T(2n, 2k)$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecondLevel_two_eq_centralFactorialSecond (n k : ℕ) :
    (stirlingSecondLevel 2 n k : ℚ) = centralFactorialSecond (2 * n) (2 * k) := by
  by_cases hkn : k ≤ n
  · have hexp := X_pow_eq_sum_centralFactorialSecond_centralFactorialPoly ℚ (2 * n)
    have hsplit :
        ∑ r ∈ Finset.range (2 * n + 1),
            Polynomial.C (centralFactorialSecond (2 * n) r) *
              centralFactorialPoly ℚ r =
          ∑ m ∈ Finset.range (n + 1),
            Polynomial.C (centralFactorialSecond (2 * n) (2 * m)) *
              (fallingLevelPoly 2 ℚ m).comp (Polynomial.X ^ 2) := by
      have hsub :
          ∑ r ∈ Finset.range (2 * n + 2),
              Polynomial.C (centralFactorialSecond (2 * n) r) *
                centralFactorialPoly ℚ r =
            ∑ r ∈ Finset.range (2 * n + 1),
              Polynomial.C (centralFactorialSecond (2 * n) r) *
                centralFactorialPoly ℚ r := by
        rw [Finset.sum_range_succ,
          centralFactorialSecond_eq_zero_of_lt (by omega : 2 * n < 2 * n + 1),
          map_zero, zero_mul, add_zero]
      rw [← hsub, show 2 * n + 2 = 2 * (n + 1) by omega]
      have hpair : ∀ (M : ℕ) (g : ℕ → ℚ[X]),
          (∀ m, g (2 * m + 1) = 0) →
          ∑ r ∈ Finset.range (2 * M), g r = ∑ m ∈ Finset.range M, g (2 * m) := by
        intro M g hg
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ _ (2 * M + 1),
            Finset.sum_range_succ _ (2 * M), hg M, add_zero, ih, Finset.sum_range_succ]
      rw [hpair (n + 1) _ fun m ↦ by
        rw [centralFactorialSecond_eq_zero_of_odd_add ⟨n + m, by omega⟩, map_zero, zero_mul]]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [centralFactorialPoly_two_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hexp
    rw [hsplit] at hexp
    have hcomp_lhs :
        (Polynomial.X : ℚ[X]) ^ (2 * n) = ((Polynomial.X : ℚ[X]) ^ n).comp (Polynomial.X ^ 2) := by
      rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2 n]
    have hcomp_rhs :
        ∑ m ∈ Finset.range (n + 1),
            Polynomial.C (centralFactorialSecond (2 * n) (2 * m)) *
              (fallingLevelPoly 2 ℚ m).comp (Polynomial.X ^ 2) =
          (∑ m ∈ Finset.range (n + 1),
            Polynomial.C (centralFactorialSecond (2 * n) (2 * m)) *
              fallingLevelPoly 2 ℚ m).comp (Polynomial.X ^ 2) := by
      simp [Polynomial.sum_comp, Polynomial.mul_comp]
    rw [hcomp_lhs, hcomp_rhs] at hexp
    have hpoly := comp_X_sq_injective hexp
    rw [X_pow_eq_sum_stirlingSecondLevel_fallingLevelPoly (by decide : 1 ≤ 2) ℚ n]
      at hpoly
    exact eq_of_sum_C_fallingLevelPoly_rat_eq (by decide : 1 ≤ 2) (n + 1) _ _ hpoly k
      (Nat.lt_succ_of_le hkn)
  · have hnk : n < k := by omega
    rw [stirlingSecondLevel_eq_zero_of_lt hnk, Nat.cast_zero,
      centralFactorialSecond_eq_zero_of_lt (by omega : 2 * n < 2 * k)]


/-- Central factorial numbers of the first kind $t(n, k) \in \mathbb{Q}$, defined as the
coefficients of $X^k$ in the central factorial polynomial $x^{[n]} = \sum_{k=0}^n t(n, k) x^k$. -/
noncomputable def centralFactorialFirst (n k : ℕ) : ℚ :=
  (centralFactorialPoly ℚ n).coeff k

/-- Unfolding identity for `centralFactorialFirst`. -/
theorem centralFactorialFirst_def (n k : ℕ) :
    centralFactorialFirst n k = (centralFactorialPoly ℚ n).coeff k :=
  rfl

/-- Coefficient of $X^k$ in `centralFactorialPoly R n` over any commutative
$\mathbb{Q}$-algebra $R$. -/
@[simp, grind =]
theorem coeff_centralFactorialPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    (centralFactorialPoly R n).coeff k = algebraMap ℚ R (centralFactorialFirst n k) := by
  rw [← map_centralFactorialPoly ℚ (algebraMap ℚ R) n, Polynomial.coeff_map,
    centralFactorialFirst_def]

/-- Polynomial expansion $x^{[n]} = \sum_{k=0}^n t(n, k) x^k$ in $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem centralFactorialPoly_eq_sum_centralFactorialFirst (R : Type*) [CommRing R]
    [Algebra ℚ R] (n : ℕ) :
    centralFactorialPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        C (algebraMap ℚ R (centralFactorialFirst n k)) * (X : R[X]) ^ k := by
  have hQ : centralFactorialPoly ℚ n =
      ∑ k ∈ Finset.range (n + 1), C (centralFactorialFirst n k) * (X : ℚ[X]) ^ k := by
    rw [Polynomial.as_sum_range' (centralFactorialPoly ℚ n) (n + 1)
      (by rw [natDegree_centralFactorialPoly ℚ n]; exact Nat.lt_succ_self n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [centralFactorialFirst_def, C_mul_X_pow_eq_monomial]
  have hmap := congrArg (Polynomial.mapRingHom (algebraMap ℚ R)) hQ
  rw [Polynomial.coe_mapRingHom, map_centralFactorialPoly ℚ, Polynomial.map_sum] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- Pointwise evaluation of `centralFactorialPoly_eq_sum_centralFactorialFirst` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_centralFactorialPoly_eq_sum_centralFactorialFirst {R : Type*} [CommRing R]
    [Algebra ℚ R] (n : ℕ) (x : R) :
    (centralFactorialPoly R n).eval x =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (centralFactorialFirst n k) * x ^ k := by
  rw [centralFactorialPoly_eq_sum_centralFactorialFirst, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Concrete evaluation witness $t(4, 2) = -1$. -/
theorem centralFactorialFirst_four_two : centralFactorialFirst 4 2 = -1 := by
  rw [centralFactorialFirst_def, show (4 : ℕ) = 2 * 2 by rfl,
    centralFactorialPoly_two_mul, fallingLevelPoly_succ,
    fallingLevelPoly_succ, fallingLevelPoly_zero, one_mul,
    Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  norm_num
  rw [mul_sub, mul_one, ← pow_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow]
  norm_num

/-- Exact signed relation between central factorial numbers of the first kind and level-$2$
Stirling numbers of the first kind:
$t(2n, 2k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_2$. -/
theorem centralFactorialFirst_two_mul_eq (n k : ℕ) :
    centralFactorialFirst (2 * n) (2 * k) =
      (-1 : ℚ) ^ (n - k) * (stirlingFirstLevel 2 n k : ℚ) := by
  rw [centralFactorialFirst_def, centralFactorialPoly_two_mul,
    fallingLevelPoly_eq_sum_signedStirlingFirstLevel (by decide : 1 ≤ 2),
    Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (signedStirlingFirstLevel 2 n r : ℚ) * (if 2 * k = 2 * r then (1 : ℚ) else 0) =
        if r = k then (signedStirlingFirstLevel 2 n k : ℚ) else 0 := fun r _ ↦ by
    by_cases hrk : r = k
    · subst hrk; simp
    · rw [ite_eq_right (by omega), mul_zero, ite_eq_right hrk]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hkn
  · simp [signedStirlingFirstLevel_def]
  · have hnk : n < k := by omega
    rw [stirlingFirstLevel_eq_zero_of_lt hnk, Nat.cast_zero, mul_zero]

/-- Unsigned level-$2$ identification $|t(2n, 2k)| = \genfrac{[}{]}{0pt}{}{n}{k}_2$. -/
theorem natAbs_centralFactorialFirst_two_mul (n k : ℕ) :
    |centralFactorialFirst (2 * n) (2 * k)| = (stirlingFirstLevel 2 n k : ℚ) := by
  rw [centralFactorialFirst_two_mul_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]

/-- Counterexample showing Section 1 (line 96) omits a $(-1)^{n - k}$ sign (or absolute value) in
$t(2n, 2k)$ vs $\genfrac{[}{]}{0pt}{}{n}{k}_2$: at $n = 2, k = 1$,
$t(4, 2) = -1 \ne 1 = \genfrac{[}{]}{0pt}{}{2}{1}_2$. -/
theorem centralFactorialFirst_four_two_ne_stirlingFirstLevel :
    centralFactorialFirst (2 * 2) (2 * 1) ≠ (stirlingFirstLevel 2 2 1 : ℚ) := by
  have hlhs : centralFactorialFirst (2 * 2) (2 * 1) = -1 := centralFactorialFirst_four_two
  have hrhs : (stirlingFirstLevel 2 2 1 : ℚ) = 1 := by simp [stirlingFirstLevel_succ_succ]
  rw [hlhs, hrhs]
  norm_num

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for Section 1 polynomial expansions, orthogonality, and level-$2$
central factorial identifications. -/
theorem exists_stirlingIdentities_witness :
    Nontrivial ℚ[X] ∧
      (stirlingSecondLevel 2 3 2 : ℚ) = centralFactorialSecond 6 4 ∧
      centralFactorialSecond 6 4 = 5 ∧
      |centralFactorialFirst 4 2| = (stirlingFirstLevel 2 2 1 : ℚ) ∧
      centralFactorialFirst 4 2 = -1 ∧
      ∑ l ∈ Finset.Icc 1 3,
          (-1 : ℤ) ^ (l - 1) * (stirlingFirstLevel 2 3 l : ℤ) *
            (stirlingSecondLevel 2 l 1 : ℤ) = 0 := by
  refine ⟨inferInstance, stirlingSecondLevel_two_eq_centralFactorialSecond 3 2, ?_,
    natAbs_centralFactorialFirst_two_mul 2 1, centralFactorialFirst_four_two,
    sum_stirlingFirstLevel_mul_stirlingSecondLevel_eq_ite (by decide) 3 1⟩
  rw [← stirlingSecondLevel_two_eq_centralFactorialSecond 3 2]
  simp

end Papers.arxiv_2104_09726
