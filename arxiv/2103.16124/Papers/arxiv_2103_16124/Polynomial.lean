module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Takao Komatsu,
   "Generalized hypergeometric Bernoulli numbers", arXiv:2103.16124,
   https://arxiv.org/abs/2103.16124, DOI: https://doi.org/10.1007/s13398-021-01042-2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2103_16124.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Fundamental Properties of Generalized Hypergeometric Bernoulli Polynomials

This module formalizes Section 3 of Chakraborty and Komatsu, *Generalized hypergeometric Bernoulli
numbers* (`main.tex`, `arXiv:2103.16124`) under standard Lean
axioms:

1. **Shift, Appell addition, and binomial expansions**: multiplicative shift law for
   `hypergeomBernoulliSeries`, Appell addition identities for polynomial evaluation and
   composition, binomial expansion of $B_{N, n, \chi}(X)$ in terms of $B_{N, k, \chi}$, and the
   $N = 1$ reduction to classical generalized Bernoulli numbers
   `DirichletCharacter.generalizedBernoulli`.
2. **Appell derivative identities**: formal polynomial derivative and analytic `HasDerivAt` /
   `deriv` laws $\frac{\mathrm{d}}{\mathrm{d}x} B_{N, n, \chi}(x) = n B_{N, n - 1, \chi}(x)$, both
   under the explicit $1 \le n$ condition and extended to all $n \in \mathbb{N}$.
3. **Modulus-one trivial-character polynomials and piecewise formulas**: shift identification
   $B_{N, n, \mathbf{1}}(X) = B_{N, n}(X + 1)$ for the primitive conductor-$1$ trivial character,
   separating counterexamples at $N = 1, n = 1, x = 0$, piecewise formulas for $1 \le N$, and the
   $N = 1$ specialization.
4. **Stirling–falling-factorial expansions**: representation of $B_{N, n, \chi}(X)$ and its
   evaluations via Stirling numbers of the second kind `Nat.stirlingSecond` and falling Pochhammer
   polynomials `descPochhammer`.

## Main declarations

- `Papers.arxiv_2103_16124.hypergeomBernoulliSeries_add`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliSeries_eq_zero_mul_exp`,
  `Papers.arxiv_2103_16124.eval_add_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.comp_add_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.comp_X_add_C_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_choose`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_sum_choose`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_left`
- `Papers.arxiv_2103_16124.derivative_hypergeomBernoulliPoly_of_one_le`,
  `Papers.arxiv_2103_16124.derivative_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.hasDerivAt_eval_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.deriv_eval_hypergeomBernoulliPoly_of_one_le`,
  `Papers.arxiv_2103_16124.deriv_eval_hypergeomBernoulliPoly`
- `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_modOne_eq_comp_add_one`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_modOne`,
  `Papers.arxiv_2103_16124.isPrimitive_one_modOne`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_modOne_ne_eval`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_modOne_ne_bernoulliHypergeom`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_modOne_piecewise`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_modOne_piecewise`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_one_modOne`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_one_modOne`
- `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_sum_stirlingSecond`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_stirlingSecond`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`):
  - Section 3, $N = 1$ reduction (`main.tex:249`): `hypergeomBernoulliPoly_one_left`
  - Section 3, trivial-character remark (`main.tex:250`) and Proposition 3 (`main.tex:254–271`):
    `hypergeomBernoulliPoly_one_modOne_eq_comp_add_one`, `eval_hypergeomBernoulliPoly_one_modOne`,
    `isPrimitive_one_modOne`, `eval_hypergeomBernoulliPoly_one_modOne_ne_eval`,
    `hypergeomBernoulliPoly_one_modOne_ne_bernoulliHypergeom`,
    `eval_hypergeomBernoulliPoly_one_modOne_piecewise`,
    `hypergeomBernoulliPoly_one_modOne_piecewise`,
    `eval_hypergeomBernoulliPoly_one_one_modOne`, `hypergeomBernoulliPoly_one_one_modOne`
  - Section 3, Proposition 4 (`main.tex:286–292`) and Corollary 2 (`main.tex:305–311`):
    `hypergeomBernoulliSeries_add`, `hypergeomBernoulliSeries_eq_zero_mul_exp`,
    `eval_add_hypergeomBernoulliPoly`, `comp_add_hypergeomBernoulliPoly`,
    `comp_X_add_C_hypergeomBernoulliPoly`, `eval_hypergeomBernoulliPoly_eq_sum_choose`,
    `hypergeomBernoulliPoly_eq_sum_choose`
  - Section 3, Proposition 5 (`main.tex:319–326`):
    `hypergeomBernoulliPoly_eq_sum_stirlingSecond`,
    `eval_hypergeomBernoulliPoly_eq_sum_stirlingSecond`
  - Section 3, Proposition 6 (`main.tex:339–345`):
    `derivative_hypergeomBernoulliPoly_of_one_le`, `derivative_hypergeomBernoulliPoly`,
    `hasDerivAt_eval_hypergeomBernoulliPoly`, `deriv_eval_hypergeomBernoulliPoly_of_one_le`,
    `deriv_eval_hypergeomBernoulliPoly`

## Formalization notes

- Section 3 (`main.tex:250`) states that when $\chi = \mathbf{1}$, $B_{N, n, \mathbf{1}}(x)$
  coincides with the hypergeometric Bernoulli polynomial $B_{N, n}(x)$. Because Eq. (3.1)
  sums $a$ from $1$ to $f$, at modulus $f = 1$ the numerator exponential is $e^{(x + 1) t}$ rather
  than $e^{x t}$, so $B_{N, n, \mathbf{1}}(X) = B_{N, n}(X + 1)$
  (`hypergeomBernoulliPoly_one_modOne_eq_comp_add_one`), matching the proof of Proposition 3 at
  `main.tex:275`. On the primitive conductor-$1$ character `1 : DirichletCharacter ℚ 1`
  (`isPrimitive_one_modOne`), $B_{1, 1, \mathbf{1}}(0) = 1 / 2 \ne -1 / 2 = B_{1, 1}(0)$
  (`eval_hypergeomBernoulliPoly_one_modOne_ne_eval`,
  `hypergeomBernoulliPoly_one_modOne_ne_bernoulliHypergeom`).
- The derivative identities (`derivative_hypergeomBernoulliPoly`,
  `deriv_eval_hypergeomBernoulliPoly`) also hold at $n = 0$ alongside the explicit $1 \le n$
  forms, and the Appell addition, binomial, and Stirling expansions hold for all $N \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section Helpers

private lemma factorial_choose_inv_cast (R : Type*) [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : R) *
        (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : R) := by
  have hnat : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hrat :
      (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹) =
        (n.choose k : ℚ) := by
    rw [← hnat]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]
  simpa only [map_mul, map_natCast] using congr_arg (algebraMap ℚ R) hrat

end Helpers

section AppellAndBinomial

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Multiplicative shift identity for the formal generating series `hypergeomBernoulliSeries`:
multiplying `hypergeomBernoulliSeries χ N x` by `exp(y X)` shifts `x` to `x + y`. -/
theorem hypergeomBernoulliSeries_add [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) (x y : R) :
    hypergeomBernoulliSeries χ N (x + y) =
      hypergeomBernoulliSeries χ N x * PowerSeries.rescale y (PowerSeries.exp R) := by
  rw [hypergeomBernoulliSeries_def, hypergeomBernoulliSeries_def, smul_mul_assoc, mul_right_comm]
  congr 2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add, add_right_comm x y (a : R)]

/-- Exponential factorization of `hypergeomBernoulliSeries χ N x` as the `x = 0` series multiplied
by `exp(x X)`. -/
theorem hypergeomBernoulliSeries_eq_zero_mul_exp [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) (x : R) :
    hypergeomBernoulliSeries χ N x =
      hypergeomBernoulliSeries χ N 0 * PowerSeries.rescale x (PowerSeries.exp R) := by
  simpa only [zero_add] using hypergeomBernoulliSeries_add χ N 0 x

/-- Appell addition law for evaluations of `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(x + y) = \sum_{k=0}^n \binom{n}{k} B_{N, k, \chi}(x) y^{n - k}$. -/
theorem eval_add_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) (x y : R) :
    (hypergeomBernoulliPoly χ N n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (hypergeomBernoulliPoly χ N k).eval x * y ^ (n - k) := by
  have hc := congr_arg (fun p : PowerSeries R ↦ (n.factorial : R) * PowerSeries.coeff n p)
    (hypergeomBernoulliSeries_add χ N x y)
  rw [← eval_hypergeomBernoulliPoly, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only
  rw [coeff_hypergeomBernoulliSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp_rw [one_div]
  linear_combination ((hypergeomBernoulliPoly χ N k).eval x * y ^ (n - k)) *
    factorial_choose_inv_cast R hkn

/-- Appell addition law in `Polynomial R` under composition with `p + q`:
`B_{N, n, χ}.comp (p + q) = ∑ k ≤ n, choose n k • (B_{N, k, χ}.comp p * q ^ (n - k))`. -/
theorem comp_add_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) (p q : Polynomial R) :
    (hypergeomBernoulliPoly χ N n).comp (p + q) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) • ((hypergeomBernoulliPoly χ N k).comp p * q ^ (n - k)) := by
  have h := eval_add_hypergeomBernoulliPoly (χ.ringHomComp Polynomial.C) N n p q
  simp_rw [← map_hypergeomBernoulliPoly χ Polynomial.C N, Polynomial.eval_map] at h
  change (hypergeomBernoulliPoly χ N n).comp (p + q) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : Polynomial R) * (hypergeomBernoulliPoly χ N k).comp p * q ^ (n - k) at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast, mul_assoc]

/-- Appell translation formula in `Polynomial R`:
`B_{N, n, χ}(X + y) = ∑ k ≤ n, C (choose n k * y ^ (n - k)) * B_{N, k, χ}(X)`. -/
theorem comp_X_add_C_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) (y : R) :
    (hypergeomBernoulliPoly χ N n).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * y ^ (n - k)) * hypergeomBernoulliPoly χ N k := by
  rw [comp_add_hypergeomBernoulliPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.comp_X, Polynomial.smul_eq_C_mul, ← Polynomial.C_pow, map_mul]
  ring

/-- Binomial expansion of `hypergeomBernoulliPoly χ N n` evaluated at `x` in terms of
`hypergeomBernoulli χ N k`:
$B_{N, n, \chi}(x) = \sum_{k=0}^n \binom{n}{k} B_{N, k, \chi} x^{n - k}$. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_choose [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * hypergeomBernoulli χ N k * x ^ (n - k) := by
  simpa only [zero_add, eval_zero_hypergeomBernoulliPoly] using
    eval_add_hypergeomBernoulliPoly χ N n 0 x

/-- Binomial expansion of `hypergeomBernoulliPoly χ N n` in `Polynomial R` in terms of
`hypergeomBernoulli χ N k`:
`B_{N, n, χ}(X) = ∑ k ≤ n, C (choose n k * B_{N, k, χ}) * X ^ (n - k)`. -/
theorem hypergeomBernoulliPoly_eq_sum_choose [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * hypergeomBernoulli χ N k) * Polynomial.X ^ (n - k) := by
  have h := eval_hypergeomBernoulliPoly_eq_sum_choose (χ.ringHomComp Polynomial.C) N n Polynomial.X
  rw [← map_hypergeomBernoulliPoly χ Polynomial.C N n, Polynomial.eval_map,
    Polynomial.eval₂_C_X] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_hypergeomBernoulli χ Polynomial.C N k, ← Polynomial.C_eq_natCast, ← map_mul]

/-- At $N = 1$, `hypergeomBernoulliPoly χ 1 n` expands as the classical generalized Bernoulli
polynomial with coefficients `DirichletCharacter.generalizedBernoulli`. -/
theorem hypergeomBernoulliPoly_one_left [NeZero f] (χ : DirichletCharacter R f) (n : ℕ) :
    hypergeomBernoulliPoly χ 1 n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * χ.generalizedBernoulli k) * Polynomial.X ^ (n - k) := by
  rw [hypergeomBernoulliPoly_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hypergeomBernoulli_one_left]

end AppellAndBinomial

section AppellDerivatives

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Appell formal derivative identity in `Polynomial R` for `1 ≤ n`:
`derivative (B_{N, n, χ}(X)) = n • B_{N, n - 1, χ}(X)`. -/
theorem derivative_hypergeomBernoulliPoly_of_one_le [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (hypergeomBernoulliPoly χ N n) =
      (n : R) • hypergeomBernoulliPoly χ N (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hypergeomBernoulliPoly_eq_sum_choose, hypergeomBernoulliPoly_eq_sum_choose,
    Nat.add_sub_cancel, Polynomial.derivative_sum, Finset.sum_range_succ _ (m + 1),
    Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, show m + 1 - k - 1 = m - k by omega,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  congr 2
  have hch : (((m + 1).choose k : ℕ) : R) * ((m + 1 - k : ℕ) : R) =
      ((m + 1 : ℕ) : R) * ((m.choose k : ℕ) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq, mul_comm]
  linear_combination hypergeomBernoulli χ N k * hch

/-- Appell formal derivative identity in `Polynomial R` for all `n : ℕ`:
`derivative (B_{N, n, χ}(X)) = n • B_{N, n - 1, χ}(X)`. -/
theorem derivative_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    Polynomial.derivative (hypergeomBernoulliPoly χ N n) =
      (n : R) • hypergeomBernoulliPoly χ N (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [hypergeomBernoulliPoly_zero_right, Polynomial.derivative_C, Nat.cast_zero, zero_smul]
  · exact derivative_hypergeomBernoulliPoly_of_one_le χ N (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Appell analytic `HasDerivAt` identity over any nontrivially normed `ℚ`-algebra field `K`:
`HasDerivAt (fun t ↦ B_{N, n, χ}(t)) (n * B_{N, n - 1, χ}(x)) x`. -/
theorem hasDerivAt_eval_hypergeomBernoulliPoly {K : Type*} [NontriviallyNormedField K]
    [Algebra ℚ K] {f : ℕ} [NeZero f] (χ : DirichletCharacter K f) (N n : ℕ) (x : K) :
    HasDerivAt (fun t : K ↦ (hypergeomBernoulliPoly χ N n).eval t)
      ((n : K) * (hypergeomBernoulliPoly χ N (n - 1)).eval x) x := by
  refine (hypergeomBernoulliPoly χ N n).hasDerivAt x |>.congr_deriv ?_
  rw [derivative_hypergeomBernoulliPoly, Polynomial.eval_smul, smul_eq_mul]

/-- Appell analytic `deriv` identity over any nontrivially normed `ℚ`-algebra field `K` for
`1 ≤ n`: `deriv (fun t ↦ B_{N, n, χ}(t)) x = n * B_{N, n - 1, χ}(x)`. -/
theorem deriv_eval_hypergeomBernoulliPoly_of_one_le {K : Type*} [NontriviallyNormedField K]
    [Algebra ℚ K] {f : ℕ} [NeZero f] (χ : DirichletCharacter K f) (N : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : K) :
    deriv (fun t : K ↦ (hypergeomBernoulliPoly χ N n).eval t) x =
      ((n : K) * (hypergeomBernoulliPoly χ N (n - 1)).eval x) := by
  refine ((hypergeomBernoulliPoly χ N n).hasDerivAt x |>.congr_deriv ?_).deriv
  rw [derivative_hypergeomBernoulliPoly_of_one_le χ N hn, Polynomial.eval_smul, smul_eq_mul]

/-- Appell analytic `deriv` identity over any nontrivially normed `ℚ`-algebra field `K` for all
`n : ℕ`: `deriv (fun t ↦ B_{N, n, χ}(t)) x = n * B_{N, n - 1, χ}(x)`. -/
theorem deriv_eval_hypergeomBernoulliPoly {K : Type*} [NontriviallyNormedField K] [Algebra ℚ K]
    {f : ℕ} [NeZero f] (χ : DirichletCharacter K f) (N n : ℕ) (x : K) :
    deriv (fun t : K ↦ (hypergeomBernoulliPoly χ N n).eval t) x =
      (n : K) * (hypergeomBernoulliPoly χ N (n - 1)).eval x :=
  (hasDerivAt_eval_hypergeomBernoulliPoly χ N n x).deriv

end AppellDerivatives

section ModOnePolynomial

variable {R : Type*} [CommRing R]

private lemma ringHomComp_one_modOne {S : Type*} [CommRing S] (φ : R →+* S) :
    (1 : DirichletCharacter R 1).ringHomComp φ = (1 : DirichletCharacter S 1) := by
  ext a
  rw [MulChar.ringHomComp_apply, Subsingleton.elim a 1, Units.val_one, map_one, map_one, map_one]

variable [Algebra ℚ R]

private lemma algebraMap_poly_eq_C_comp (p : Polynomial ℚ) (q : Polynomial R) :
    Polynomial.aeval q p = (p.map (algebraMap ℚ R)).comp q := by
  rw [Polynomial.aeval_def, Polynomial.comp, Polynomial.eval₂_map]
  rfl

private lemma aeval_X_eq_map (p : Polynomial ℚ) :
    Polynomial.aeval (Polynomial.X : Polynomial R) p = p.map (algebraMap ℚ R) := by
  have hr : algebraMap ℚ (Polynomial R) = Polynomial.C.comp (algebraMap ℚ R) := rfl
  rw [Polynomial.aeval_def, hr, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]

/-- Shift identification at modulus `f = 1`: for the trivial character `1 : DirichletCharacter R 1`,
`hypergeomBernoulliPoly 1 N n` equals `Polynomial.bernoulliHypergeom N n` composed with `X + 1`. -/
theorem hypergeomBernoulliPoly_one_modOne_eq_comp_add_one (N n : ℕ) :
    hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n =
      ((Polynomial.bernoulliHypergeom N n).map (algebraMap ℚ R)).comp (Polynomial.X + 1) := by
  have h := eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom
    (1 : DirichletCharacter (Polynomial R) 1) N n Polynomial.X
  rw [← ringHomComp_one_modOne (Polynomial.C : R →+* Polynomial R),
    ← map_hypergeomBernoulliPoly, Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  rw [h]
  simp only [Nat.cast_one, one_zpow, inv_one, map_one, one_mul, Finset.Icc_self,
    Finset.sum_singleton, algebraMap_poly_eq_C_comp]

/-- Evaluation form of the modulus-one shift identification:
$B_{N, n, \mathbf{1}}(x) = B_{N, n}(x + 1)$. -/
theorem eval_hypergeomBernoulliPoly_one_modOne (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n).eval x =
      Polynomial.aeval (x + 1) (Polynomial.bernoulliHypergeom N n) := by
  rw [hypergeomBernoulliPoly_one_modOne_eq_comp_add_one, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_map_algebraMap]

/-- The trivial Dirichlet character `1 : DirichletCharacter ℚ 1` is primitive and has conductor
equal to `1`. -/
theorem isPrimitive_one_modOne :
    (1 : DirichletCharacter ℚ 1).IsPrimitive ∧ (1 : DirichletCharacter ℚ 1).conductor = 1 :=
  ⟨DirichletCharacter.isPrimitive_one_level_one, DirichletCharacter.conductor_one⟩

/-- Separating witness over `ℚ` showing that `B_{1, 1, 1}(0) = 1 / 2 ≠ -1 / 2 = B_{1, 1}(0)`. -/
theorem eval_hypergeomBernoulliPoly_one_modOne_ne_eval :
    (hypergeomBernoulliPoly (1 : DirichletCharacter ℚ 1) 1 1).eval 0 ≠
      (Polynomial.bernoulliHypergeom 1 1).eval 0 := by
  rw [eval_zero_hypergeomBernoulliPoly, hypergeomBernoulli_one_one_modOne,
    Polynomial.eval_zero_bernoulliHypergeom, Bernoulli.bernoulliHypergeom_one_right]
  norm_num

/-- Separating witness in `ℚ[X]` showing that `B_{1, 1, 1}(X) ≠ B_{1, 1}(X)`. -/
theorem hypergeomBernoulliPoly_one_modOne_ne_bernoulliHypergeom :
    hypergeomBernoulliPoly (1 : DirichletCharacter ℚ 1) 1 1 ≠
      Polynomial.bernoulliHypergeom 1 1 := fun h ↦
  eval_hypergeomBernoulliPoly_one_modOne_ne_eval (congr_arg (Polynomial.eval 0) h)

/-- Piecewise evaluation formula for `hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n`
when `1 ≤ N`, splitting into `n ≤ N - 1` and `N ≤ n`. -/
theorem eval_hypergeomBernoulliPoly_one_modOne_piecewise {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (x : R) :
    (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n).eval x =
      if n ≤ N - 1 then
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : R) * Polynomial.aeval x (Polynomial.bernoulliHypergeom N (n - i))
      else
        (n.choose N : R) * x ^ (n - N) +
          ∑ i ∈ Finset.range N,
            (n.choose i : R) * Polynomial.aeval x (Polynomial.bernoulliHypergeom N (n - i)) := by
  rw [eval_hypergeomBernoulliPoly_one_modOne, Polynomial.aeval_bernoulliHypergeom_add_one hN n x]
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rw [Nat.min_eq_left (by omega : N - 1 ≤ n), show N - 1 + 1 = N by omega]
  · rw [Nat.min_eq_right h2, zero_add]
  · exfalso; omega

/-- Piecewise formula in `Polynomial R` for
`hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n` when `1 ≤ N`. -/
theorem hypergeomBernoulliPoly_one_modOne_piecewise {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    hypergeomBernoulliPoly (1 : DirichletCharacter R 1) N n =
      if n ≤ N - 1 then
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : R) • (Polynomial.bernoulliHypergeom N (n - i)).map (algebraMap ℚ R)
      else
        (n.choose N : R) • Polynomial.X ^ (n - N) +
          ∑ i ∈ Finset.range N,
            (n.choose i : R) • (Polynomial.bernoulliHypergeom N (n - i)).map (algebraMap ℚ R) := by
  have h := eval_hypergeomBernoulliPoly_one_modOne_piecewise (R := Polynomial R) hN n Polynomial.X
  rw [← ringHomComp_one_modOne (Polynomial.C : R →+* Polynomial R),
    ← map_hypergeomBernoulliPoly, Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  rw [h]
  split_ifs
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_X_eq_map, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
  · congr 1
    · rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [aeval_X_eq_map, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]

/-- Specialization at `N = 1` and modulus `f = 1` for evaluations:
$B_{1, 0, \mathbf{1}}(x) = 1$ and $B_{1, n, \mathbf{1}}(x) = n x^{n - 1} + B_n(x)$ for $1 \le n$. -/
theorem eval_hypergeomBernoulliPoly_one_one_modOne (n : ℕ) (x : R) :
    (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) 1 n).eval x =
      if n = 0 then 1
      else (n : R) * x ^ (n - 1) + Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [eval_hypergeomBernoulliPoly_one_modOne_piecewise le_rfl n x]
  split_ifs with h1 h2 h2
  · obtain rfl : n = 0 := by omega
    simp
  · exfalso; omega
  · exfalso; omega
  · simp [Nat.choose_one_right, Polynomial.bernoulliHypergeom_one]

/-- Specialization in `Polynomial R` at `N = 1` and modulus `f = 1`:
`B_{1, 0, 1}(X) = 1` and `B_{1, n, 1}(X) = n • X ^ (n - 1) + B_n(X)` for `1 ≤ n`. -/
theorem hypergeomBernoulliPoly_one_one_modOne (n : ℕ) :
    hypergeomBernoulliPoly (1 : DirichletCharacter R 1) 1 n =
      if n = 0 then 1
      else (n : R) • Polynomial.X ^ (n - 1) + (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [hypergeomBernoulliPoly_one_modOne_piecewise le_rfl n]
  split_ifs with h1 h2 h2
  · obtain rfl : n = 0 := by omega
    simp
  · exfalso; omega
  · exfalso; omega
  · simp [Nat.choose_one_right, Polynomial.bernoulliHypergeom_one]

end ModOnePolynomial

section StirlingExpansion

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Stirling–falling-factorial expansion of `hypergeomBernoulliPoly χ N n` in `Polynomial R`:
`B_{N, n, χ}(X) = ∑ k ≤ n, ∑ l ≤ k, C (choose n k * S(k, l) * B_{N, n - k, χ}) * (X)_l`. -/
theorem hypergeomBernoulliPoly_eq_sum_stirlingSecond [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        Polynomial.C ((n.choose k : R) * (Nat.stirlingSecond k l : R) *
          hypergeomBernoulli χ N (n - k)) * descPochhammer R l := by
  rw [hypergeomBernoulliPoly_eq_sum_choose,
    ← Finset.sum_range_reflect (fun k ↦
      Polynomial.C ((n.choose k : R) * hypergeomBernoulli χ N k) * Polynomial.X ^ (n - k)) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hkn, Nat.choose_symm hkn, X_pow_eq_sum_stirlingSecond_descPochhammer R k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- Evaluation of the Stirling–falling-factorial expansion of `hypergeomBernoulliPoly χ N n`:
$B_{N, n, \chi}(x) = \sum_{k=0}^n \sum_{l=0}^k \binom{n}{k} S(k, l) (x)_l B_{N, n - k, \chi}$. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_stirlingSecond [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : R) * (Nat.stirlingSecond k l : R) * (descPochhammer R l).eval x *
          hypergeomBernoulli χ N (n - k) := by
  rw [hypergeomBernoulliPoly_eq_sum_stirlingSecond, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  ring

end StirlingExpansion

end Papers.arxiv_2103_16124
