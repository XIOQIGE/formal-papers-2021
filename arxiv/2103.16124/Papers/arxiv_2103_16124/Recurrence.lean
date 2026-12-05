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

public import Papers.arxiv_2103_16124.Polynomial

/-!
# Recurrence Relations for Generalized Hypergeometric Bernoulli Numbers and Polynomials

This module formalizes Section 4 of Chakraborty and Komatsu, *Generalized hypergeometric Bernoulli
numbers* (`main.tex`, `arXiv:2103.16124`) under standard Lean
axioms:

1. **General binomial recurrences**: cleared-denominator and inverse-binomial recurrences relating
   `hypergeomBernoulli` and `hypergeomBernoulliPoly` to the character power sums `powerSum` ($S_n$)
   and `powerSumPoly` ($S_n(X)$), proved directly from the cleared-denominator formal generating
   series identity `exp_sub_sum_mul_hypergeomBernoulliSeries`.
2. **Shortened $N = 1$ recurrences**: Agoh-form recurrences at $N = 1$ for
   `hypergeomBernoulliPoly`, `hypergeomBernoulli`, and `DirichletCharacter.generalizedBernoulli`.
3. **Modulus-one repairs, classical Bernoulli identities, and counterexamples**: triangular
   vanishing for Howard's `Bernoulli.bernoulliHypergeom` ($1 \le n$), exact modulus-one identities
   for `1 : DirichletCharacter R 1`, classical shortened recurrences for `Polynomial.bernoulli` and
   `bernoulli`, and concrete separating counterexamples in $\mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2103_16124.eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow`,
  `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulliPoly_mul_pow`,
  `Papers.arxiv_2103_16124.inv_choose_mul_sum_eval_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.inv_choose_mul_sum_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulli_mul_pow`,
  `Papers.arxiv_2103_16124.inv_choose_mul_sum_hypergeomBernoulli`
- `Papers.arxiv_2103_16124.sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulliPoly_one_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulli_one_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_generalizedBernoulli_add_div`
- `Papers.arxiv_2103_16124.sum_choose_add_algebraMap_bernoulliHypergeom_eq_zero`,
  `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulli_one_modOne`,
  `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulli_one_modOne_ne_zero`,
  `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulli_one_modOne_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulli_one_modOne_ne_zero`,
  `Papers.arxiv_2103_16124.sum_choose_mul_aeval_bernoulli_add_div`,
  `Papers.arxiv_2103_16124.sum_choose_mul_bernoulli_add_div`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`):
  - Section 4, Proposition 7 (Eqs. (4.1)–(4.2), `main.tex:365–374`, proof `main.tex:394–416`):
    `eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow`,
    `sum_choose_add_hypergeomBernoulliPoly_mul_pow`,
    `inv_choose_mul_sum_eval_hypergeomBernoulliPoly`,
    `inv_choose_mul_sum_hypergeomBernoulliPoly`,
    `sum_choose_add_hypergeomBernoulli_mul_pow`,
    `inv_choose_mul_sum_hypergeomBernoulli`
  - Section 4, Remark (`N = 1`, Agoh `(1.12),(1.13)`, `main.tex:378–383`):
    `sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div`,
    `sum_choose_mul_hypergeomBernoulliPoly_one_add_div`,
    `sum_choose_mul_hypergeomBernoulli_one_add_div`,
    `sum_choose_mul_generalizedBernoulli_add_div`
  - Section 4, Remark ($N = f = 1$ and $\chi = \mathbf{1}$, `[AK1, Proposition 1 (3)]`,
    `main.tex:383–392`):
    `sum_choose_add_algebraMap_bernoulliHypergeom_eq_zero`,
    `sum_choose_add_hypergeomBernoulli_one_modOne`,
    `sum_choose_add_hypergeomBernoulli_one_modOne_ne_zero`,
    `sum_choose_mul_hypergeomBernoulli_one_modOne_add_div`,
    `sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div`,
    `sum_choose_mul_hypergeomBernoulli_one_modOne_ne_zero`,
    `sum_choose_mul_aeval_bernoulli_add_div`,
    `sum_choose_mul_bernoulli_add_div`

## Formalization notes

- In the Remark after Proposition 7 (`main.tex:383–392`), the two displayed $N = f = 1$ identities
  with right-hand sides $0$ (`1 ≤ n`) and $x^n$ hold for the classical Bernoulli numbers and
  polynomials (`bernoulli` and `Polynomial.bernoulli` under $B_1 = -1 / 2$), whereas substituting
  the modulus-one trivial-character quantities $B_{1, k, \mathbf{1}}$ and
  $B_{1, k, \mathbf{1}}(x) = B_k(x + 1)$ into Proposition 7 yields right-hand sides $S_n = 1$ and
  $S_n(x) = (x + 1)^n$ (`sum_choose_mul_hypergeomBernoulli_one_modOne_add_div`,
  `sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div`, refuted for `0` at $N = n = 1$
  by `sum_choose_mul_hypergeomBernoulli_one_modOne_ne_zero`). Likewise, `[AK1, Proposition 1 (3)]`
  holds for Howard's `Bernoulli.bernoulliHypergeom` (`1 ≤ n`,
  `sum_choose_add_algebraMap_bernoulliHypergeom_eq_zero`), while Eq. (4.1) at $f = 1$ gives
  $\sum_{i=0}^n \binom{N + n}{i} B_{N, i, \mathbf{1}} = \binom{N + n}{n}$
  (`sum_choose_add_hypergeomBernoulli_one_modOne`, refuted for `0` at $N = n = 1$ by
  `sum_choose_add_hypergeomBernoulli_one_modOne_ne_zero`).
- Proposition 7 and the $N = 1$ Agoh recurrences hold for every $n \in \mathbb{N}$ (including
  $n = 0$), strictly generalizing $1 \le n$.
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section Helpers

private lemma factorial_mul_inv_inv_eq_choose (R : Type*) [CommRing R] [Algebra ℚ R]
    {m k : ℕ} (hkm : k ≤ m) :
    (m.factorial : R) *
        (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) =
      (m.choose k : R) := by
  have hnat : ((m.choose k * k.factorial * (m - k).factorial : ℕ) : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hrat :
      (m.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * ((m - k).factorial : ℚ)⁻¹) =
        (m.choose k : ℚ) := by
    rw [← hnat]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero]
  simpa only [map_mul, map_natCast] using congr_arg (algebraMap ℚ R) hrat

private lemma coeff_exp_sub_sum {R : Type*} [CommRing R] [Algebra ℚ R] (f N m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.rescale (f : R) (PowerSeries.exp R) -
          ∑ k ∈ Finset.range N,
            PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
              PowerSeries.X ^ k) =
      if N ≤ m then (f : R) ^ m * algebraMap ℚ R (m.factorial : ℚ)⁻¹ else 0 := by
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_sum]
  split_ifs with hNm
  · have hsum :
        ∑ k ∈ Finset.range N,
            PowerSeries.coeff m
              (PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
                PowerSeries.X ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : m ≠ k := by
        have hkN : k < N := Finset.mem_range.mp hk
        omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
    rw [hsum, sub_zero]
  · have hmN : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hsum :
        ∑ k ∈ Finset.range N,
            PowerSeries.coeff m
              (PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
                PowerSeries.X ^ k) =
          (f : R) ^ m * algebraMap ℚ R (m.factorial : ℚ)⁻¹ := by
      rw [Finset.sum_eq_single m]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
          div_eq_mul_inv, map_mul, map_pow, map_natCast]
      · intro k _ hkm
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hkm.symm, mul_zero]
      · intro hm_not
        exact absurd hmN hm_not
    rw [hsum, sub_self]

private lemma rat_inv_mul_choose_add_one (n j : ℕ) :
    ((n + 1 : ℕ) : ℚ)⁻¹ * ((1 + n).choose (j + 1) : ℚ) =
      (n.choose j : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹ := by
  have h1 : (1 + n).choose (j + 1) = (n + 1).choose (j + 1) := by rw [Nat.add_comm 1 n]
  have hnat : ((n + 1 : ℕ) : ℚ) * (n.choose j : ℚ) =
      ((n + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [h1]
  field_simp [hn1, hj1]
  push_cast at hnat ⊢
  linear_combination -hnat

end Helpers

section Section4Recurrences

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Cleared-denominator binomial recurrence for evaluations of `hypergeomBernoulliPoly`:
$\sum_{i=0}^n \binom{N + n}{i} B_{N, i, \chi}(x) f^{N + n - i} = \binom{N + n}{n} S_n(x)$. -/
theorem eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
          (f : R) ^ (N + n - i) =
      ((N + n).choose n : R) * (powerSumPoly χ n).eval x := by
  have hser := congr_arg
    (fun p : PowerSeries R ↦ ((N + n).factorial : R) * PowerSeries.coeff (N + n) p)
    (exp_sub_sum_mul_hypergeomBernoulliSeries χ N x)
  have hlhs :
      ((N + n).factorial : R) *
          PowerSeries.coeff (N + n)
            ((PowerSeries.rescale (f : R) (PowerSeries.exp R) -
                ∑ k ∈ Finset.range N,
                  PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
                    PowerSeries.X ^ k) *
              hypergeomBernoulliSeries χ N x) =
        ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
            (f : R) ^ (N + n - i) := by
    rw [mul_comm _ (hypergeomBernoulliSeries χ N x), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub : Finset.range (n + 1) ⊆ Finset.range (N + n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hNi : N ≤ N + n - i := by omega
      have hiNn : i ≤ N + n := by omega
      dsimp only
      rw [coeff_hypergeomBernoulliSeries, coeff_exp_sub_sum]
      simp only [hNi, ↓reduceIte]
      linear_combination
        ((hypergeomBernoulliPoly χ N i).eval x * (f : R) ^ (N + n - i)) *
          factorial_mul_inv_inv_eq_choose R hiNn
    · intro i hi hni
      have hnNi : ¬ N ≤ N + n - i := by
        have hi1 : i < N + n + 1 := Finset.mem_range.mp hi
        have hi2 : ¬ i < n + 1 := Finset.mem_range.not.mp hni
        omega
      dsimp only
      rw [coeff_exp_sub_sum]
      simp only [hnNi, ↓reduceIte, mul_zero]
  have hrhs :
      ((N + n).factorial : R) *
          PowerSeries.coeff (N + n)
            ((algebraMap ℚ R ((N.factorial : ℚ)⁻¹) • (PowerSeries.X : PowerSeries R) ^ N) *
              ∑ a ∈ Finset.Icc 1 f,
                χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R)) =
        ((N + n).choose n : R) * (powerSumPoly χ n).eval x := by
    rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul,
      show N + n = n + N by rw [Nat.add_comm], PowerSeries.coeff_X_pow_mul,
      show n + N = N + n by rw [Nat.add_comm], map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, one_div]
    have hsum :
        (∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) * ((x + (a : R)) ^ n * algebraMap ℚ R (n.factorial : ℚ)⁻¹)) =
          algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (powerSumPoly χ n).eval x := by
      rw [eval_powerSumPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hsum]
    have hnNn : n ≤ N + n := Nat.le_add_left n N
    have hch := factorial_mul_inv_inv_eq_choose R hnNn
    rw [Nat.add_sub_cancel_right] at hch
    linear_combination (powerSumPoly χ n).eval x * hch
  rwa [hlhs, hrhs] at hser

/-- Cleared-denominator binomial recurrence in `Polynomial R` for `hypergeomBernoulliPoly`:
`∑ i ≤ n, choose (N + n) i • f ^ (N + n - i) • B_{N, i, χ}(X) = choose (N + n) n • S_n(X)`. -/
theorem sum_choose_add_hypergeomBernoulliPoly_mul_pow [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) • (f : R) ^ (N + n - i) • hypergeomBernoulliPoly χ N i =
      ((N + n).choose n : R) • powerSumPoly χ n := by
  have h := eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow
    (χ.ringHomComp Polynomial.C) N n Polynomial.X
  simp_rw [← map_hypergeomBernoulliPoly χ Polynomial.C, ← map_powerSumPoly χ Polynomial.C,
    Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  calc
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) • (f : R) ^ (N + n - i) • hypergeomBernoulliPoly χ N i
        = ∑ i ∈ Finset.range (n + 1),
            ((N + n).choose i : Polynomial R) * hypergeomBernoulliPoly χ N i *
              (f : Polynomial R) ^ (N + n - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast, map_pow]
          ring
    _ = ((N + n).choose n : Polynomial R) * powerSumPoly χ n := h
    _ = ((N + n).choose n : R) • powerSumPoly χ n := by
          simp only [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]

/-- Inverse-binomial recurrence for evaluations of `hypergeomBernoulliPoly`:
$\binom{N + n}{n}^{-1} \sum_{i=0}^n \binom{N + n}{i} B_{N, i, \chi}(x) f^{N + n - i} = S_n(x)$. -/
theorem inv_choose_mul_sum_eval_hypergeomBernoulliPoly [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
            (f : R) ^ (N + n - i) =
      (powerSumPoly χ n).eval x := by
  have hpos : ((N + n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne'
  rw [eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) ((N + n).choose n), ← map_mul, inv_mul_cancel₀ hpos, map_one,
    one_mul]

/-- Inverse-binomial recurrence in `Polynomial R` for `hypergeomBernoulliPoly`:
`choose (N + n) n⁻¹ • ∑ i ≤ n, choose (N + n) i • f ^ (N + n - i) • B_{N, i, χ}(X) = S_n(X)`. -/
theorem inv_choose_mul_sum_hypergeomBernoulliPoly [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ •
        ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) • (f : R) ^ (N + n - i) • hypergeomBernoulliPoly χ N i =
      powerSumPoly χ n := by
  have hpos : ((N + n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne'
  rw [sum_choose_add_hypergeomBernoulliPoly_mul_pow, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, inv_mul_cancel₀ hpos, map_one, one_smul]

/-- Cleared-denominator binomial recurrence for `hypergeomBernoulli`:
$\sum_{i=0}^n \binom{N + n}{i} B_{N, i, \chi} f^{N + n - i} = \binom{N + n}{n} S_n$. -/
theorem sum_choose_add_hypergeomBernoulli_mul_pow [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) * hypergeomBernoulli χ N i * (f : R) ^ (N + n - i) =
      ((N + n).choose n : R) * powerSum χ n := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    eval_sum_choose_add_hypergeomBernoulliPoly_mul_pow χ N n 0

/-- Inverse-binomial recurrence for `hypergeomBernoulli`:
$\binom{N + n}{n}^{-1} \sum_{i=0}^n \binom{N + n}{i} B_{N, i, \chi} f^{N + n - i} = S_n$. -/
theorem inv_choose_mul_sum_hypergeomBernoulli [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) * hypergeomBernoulli χ N i * (f : R) ^ (N + n - i) =
      powerSum χ n := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    inv_choose_mul_sum_eval_hypergeomBernoulliPoly χ N n 0

end Section4Recurrences

section AgohRecurrences

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shortened $N = 1$ recurrence for evaluations of `hypergeomBernoulliPoly`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{1, i + 1, \chi}(x)}{i + 1} f^{n - i} +
\frac{B_{1, 0, \chi}(x)}{n + 1} f^{n + 1} = S_n(x)$. -/
theorem sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div [NeZero f]
    (χ : DirichletCharacter R f) (n : ℕ) (x : R) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          (hypergeomBernoulliPoly χ 1 (i + 1)).eval x) * (f : R) ^ (n - i) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * (hypergeomBernoulliPoly χ 1 0).eval x *
          (f : R) ^ (n + 1) =
      (powerSumPoly χ n).eval x := by
  have hrec := inv_choose_mul_sum_eval_hypergeomBernoulliPoly χ 1 n x
  have hch : (1 + n).choose n = n + 1 := by rw [Nat.add_comm 1 n, Nat.choose_succ_self_right]
  rw [hch, Finset.sum_range_succ', mul_add, Finset.mul_sum] at hrec
  rw [← hrec]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * ((1 + n).choose (i + 1) : R) =
        (n.choose i : R) * algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ := by
      simpa only [map_mul, map_natCast] using congr_arg (algebraMap ℚ R)
        (rat_inv_mul_choose_add_one n i)
    rw [show 1 + n - (i + 1) = n - i by omega]
    calc
      (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
            (hypergeomBernoulliPoly χ 1 (i + 1)).eval x) * (f : R) ^ (n - i)
          = ((n.choose i : R) * algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹) *
              (hypergeomBernoulliPoly χ 1 (i + 1)).eval x * (f : R) ^ (n - i) := by ring
      _ = (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * ((1 + n).choose (i + 1) : R)) *
            (hypergeomBernoulliPoly χ 1 (i + 1)).eval x * (f : R) ^ (n - i) := by rw [hmap]
      _ = algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ *
            (((1 + n).choose (i + 1) : R) * (hypergeomBernoulliPoly χ 1 (i + 1)).eval x *
              (f : R) ^ (n - i)) := by ring
  · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_comm 1 n, mul_assoc]

/-- Shortened $N = 1$ recurrence in `Polynomial R` for `hypergeomBernoulliPoly`. -/
theorem sum_choose_mul_hypergeomBernoulliPoly_one_add_div [NeZero f]
    (χ : DirichletCharacter R f) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) • (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ •
          ((f : R) ^ (n - i) • hypergeomBernoulliPoly χ 1 (i + 1))) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ •
          ((f : R) ^ (n + 1) • hypergeomBernoulliPoly χ 1 0) =
      powerSumPoly χ n := by
  have h := sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div
    (χ.ringHomComp Polynomial.C) n Polynomial.X
  simp_rw [← map_hypergeomBernoulliPoly χ Polynomial.C, ← map_powerSumPoly χ Polynomial.C,
    Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  rw [← h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.smul_eq_C_mul, map_pow, Polynomial.C_eq_natCast,
      ← RingHom.map_rat_algebraMap (Polynomial.C : R →+* Polynomial R)]
    ring
  · simp only [Polynomial.smul_eq_C_mul, map_pow, Polynomial.C_eq_natCast,
      ← RingHom.map_rat_algebraMap (Polynomial.C : R →+* Polynomial R)]
    ring

/-- Shortened $N = 1$ recurrence for `hypergeomBernoulli`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{1, i + 1, \chi}}{i + 1} f^{n - i} +
\frac{B_{1, 0, \chi}}{n + 1} f^{n + 1} = S_n$. -/
theorem sum_choose_mul_hypergeomBernoulli_one_add_div [NeZero f]
    (χ : DirichletCharacter R f) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          hypergeomBernoulli χ 1 (i + 1)) * (f : R) ^ (n - i) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * hypergeomBernoulli χ 1 0 * (f : R) ^ (n + 1) =
      powerSum χ n := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div χ n 0

/-- Shortened recurrence for classical generalized Bernoulli numbers
`DirichletCharacter.generalizedBernoulli`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{i + 1, \chi}}{i + 1} f^{n - i} +
\frac{B_{0, \chi}}{n + 1} f^{n + 1} = S_n$. -/
theorem sum_choose_mul_generalizedBernoulli_add_div [NeZero f]
    (χ : DirichletCharacter R f) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          χ.generalizedBernoulli (i + 1)) * (f : R) ^ (n - i) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * χ.generalizedBernoulli 0 * (f : R) ^ (n + 1) =
      powerSum χ n := by
  simpa only [hypergeomBernoulli_one_left] using
    sum_choose_mul_hypergeomBernoulli_one_add_div χ n

end AgohRecurrences

section ModOneRepairs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Triangular vanishing identity for Howard's `Bernoulli.bernoulliHypergeom` over any commutative
`ℚ`-algebra when `1 ≤ n`: $\sum_{i=0}^n \binom{N + n}{i} B_{N, i} = 0$. -/
theorem sum_choose_add_algebraMap_bernoulliHypergeom_eq_zero (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N i) = 0 := by
  simpa only [map_sum, map_mul, map_natCast, map_zero] using
    congr_arg (algebraMap ℚ R) (Bernoulli.sum_choose_add_bernoulliHypergeom_eq_zero (N := N) hn)

/-- Exact modulus-one binomial recurrence for the trivial character `1 : DirichletCharacter R 1`:
$\sum_{i=0}^n \binom{N + n}{i} B_{N, i, \mathbf{1}} = \binom{N + n}{n}$. -/
theorem sum_choose_add_hypergeomBernoulli_one_modOne (N n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) * hypergeomBernoulli (1 : DirichletCharacter R 1) N i =
      ((N + n).choose n : R) := by
  simpa only [Nat.cast_one, one_pow, mul_one, powerSum_modOne] using
    sum_choose_add_hypergeomBernoulli_mul_pow (1 : DirichletCharacter R 1) N n

/-- Counterexample in `ℚ` at `N = 1, n = 1` showing that
`∑ i ≤ 1, choose 2 i * B_{1, i, 1} = 2 ≠ 0`. -/
theorem sum_choose_add_hypergeomBernoulli_one_modOne_ne_zero :
    ∑ i ∈ Finset.range 2,
        ((1 + 1).choose i : ℚ) * hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 i ≠ 0 := by
  rw [sum_choose_add_hypergeomBernoulli_one_modOne]
  norm_num

/-- Exact `N = f = 1` specialization of the shortened recurrence for `B_{1, k, 1}`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{1, i + 1, \mathbf{1}}}{i + 1} + \frac{1}{n + 1} = 1$. -/
theorem sum_choose_mul_hypergeomBernoulli_one_modOne_add_div (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          hypergeomBernoulli (1 : DirichletCharacter R 1) 1 (i + 1)) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ = 1 := by
  have h := sum_choose_mul_hypergeomBernoulli_one_add_div (1 : DirichletCharacter R 1) n
  have h0 : hypergeomBernoulli (1 : DirichletCharacter R 1) 1 0 = 1 := by
    simp [hypergeomBernoulli_one_one_modOne, bernoulli_zero]
  simpa only [Nat.cast_one, one_pow, mul_one, h0, powerSum_modOne] using h

/-- Exact `N = f = 1` specialization of the shortened polynomial recurrence for `B_{1, k, 1}(x)`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{1, i + 1, \mathbf{1}}(x)}{i + 1} + \frac{1}{n + 1} =
(x + 1)^n$. -/
theorem sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div (n : ℕ) (x : R) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) 1 (i + 1)).eval x) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ =
      (x + 1) ^ n := by
  have h := sum_choose_mul_eval_hypergeomBernoulliPoly_one_add_div
    (1 : DirichletCharacter R 1) n x
  have h0 : (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) 1 0).eval x = 1 := by
    simp [eval_hypergeomBernoulliPoly_one_one_modOne]
  simpa only [Nat.cast_one, one_pow, mul_one, h0, eval_powerSumPoly, powerSumPoly_modOne,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

/-- Counterexample in `ℚ` at `N = 1, f = 1, n = 1` showing that substituting `B_{1, i + 1, 1}`
into the shortened recurrence yields `1 ≠ 0`. -/
theorem sum_choose_mul_hypergeomBernoulli_one_modOne_ne_zero :
    ∑ i ∈ Finset.range 1,
        ((1 : ℕ).choose i : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ *
          hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 (i + 1) +
      ((1 + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := by
  have h := sum_choose_mul_hypergeomBernoulli_one_modOne_add_div (R := ℚ) 1
  simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, zero_add,
    Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
  linarith

/-- Classical shortened recurrence for Bernoulli polynomials `Polynomial.bernoulli`:
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{i + 1}(x)}{i + 1} + \frac{1}{n + 1} = x^n$. -/
theorem sum_choose_mul_aeval_bernoulli_add_div (n : ℕ) (x : R) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          Polynomial.aeval x (Polynomial.bernoulli (i + 1))) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ =
      x ^ n := by
  have h := sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div n (x - 1)
  have hb : ∀ i,
      (hypergeomBernoulliPoly (1 : DirichletCharacter R 1) 1 (i + 1)).eval (x - 1) =
        Polynomial.aeval x (Polynomial.bernoulli (i + 1)) := by
    intro i
    rw [eval_hypergeomBernoulliPoly_one_modOne, sub_add_cancel, Polynomial.bernoulliHypergeom_one]
  simpa only [hb, sub_add_cancel] using h

/-- Classical shortened recurrence for Bernoulli numbers `bernoulli` when `1 ≤ n` (under the
$B_1 = -1 / 2$ convention):
$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{i + 1}}{i + 1} + \frac{1}{n + 1} = 0$. -/
theorem sum_choose_mul_bernoulli_add_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n,
        (n.choose i : R) * (algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ *
          algebraMap ℚ R (bernoulli (i + 1))) +
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ = 0 := by
  have hq := sum_choose_mul_aeval_bernoulli_add_div (R := ℚ) n 0
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_def,
    Polynomial.eval₂_id, Polynomial.bernoulli_eval_zero, zero_pow (by omega : n ≠ 0)] at hq
  simpa only [map_add, map_sum, map_mul, map_natCast, map_zero] using
    congr_arg (algebraMap ℚ R) hq

end ModOneRepairs

end Papers.arxiv_2103_16124
