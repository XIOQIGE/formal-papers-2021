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

public import Papers.arxiv_2103_16124.Determinant
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix Closed-Form Evaluations and Intended-Domain Character Witnesses

This module formalizes the Appendix of Chakraborty and Komatsu, *Generalized hypergeometric
Bernoulli numbers* (`main.tex`, `arXiv:2103.16124`, lines 739–774),
together with intended-domain character witnesses on the odd primitive quadratic Dirichlet character
modulo $3$:

1. **Factored binomial power-sum expressions**: expressions of $B_{N, n, \chi}$ and
   $B_{N, n, \chi}(x)$ as $\sum_{k=0}^n \binom{n}{k} B_{N, k} f^{k - N} S_{n - k}$ and
   $\sum_{k=0}^n \binom{n}{k} B_{N, k} f^{k - N} S_{n - k}(x)$.
2. **Closed-form formulas for $B_{N, n, \chi}$ ($1 \le n \le 4$)**: explicit expressions in terms
   of $S_0, \dots, S_4$ valid for every $N \in \mathbb{N}$ via integer powers $f^{k - N}$.
3. **Nontrivial-character specializations at $N = 1$ ($1 \le n \le 4$)**: simplified formulas for
   $B_{1, n, \chi}$ when $\chi \ne \mathbf{1}$ over an integral domain.
4. **Intended-domain non-vacuity witnesses (`quadCharMod3`)**: the quadratic character modulo $3$,
   its nontriviality, conductor $3$, primitivity, odd parity, concrete rational values and
   $2 \times 2$ / $3 \times 3$ Glaisher determinant identities, and complex analytic exponential
   generating function convergence at $N = 2, f = 3, t = 1$ ($\|1\| < 2\pi / 3$).

## Main declarations

- `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sum_choose_mul_powerSum`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_choose_mul_powerSum`
- `Papers.arxiv_2103_16124.hypergeomBernoulli_one_right`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_two_right`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_three_right`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_four_right`
- `Papers.arxiv_2103_16124.hypergeomBernoulli_one_one_of_ne_one`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_two_of_ne_one`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_three_of_ne_one`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_four_of_ne_one`
- `Papers.arxiv_2103_16124.quadCharMod3`, `Papers.arxiv_2103_16124.quadCharMod3_ne_one`,
  `Papers.arxiv_2103_16124.quadCharMod3_conductor`,
  `Papers.arxiv_2103_16124.quadCharMod3_isPrimitive`,
  `Papers.arxiv_2103_16124.quadCharMod3_odd`,
  `Papers.arxiv_2103_16124.quadCharMod3_hypergeomBernoulli_witness`,
  `Papers.arxiv_2103_16124.hasSum_quadCharMod3_hypergeomBernoulli_one`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`), Appendix (`main.tex:739–773`):
  - Factored binomial power-sum identity (`main.tex:761`, matching Corollary 1):
    `hypergeomBernoulli_eq_sum_choose_mul_powerSum`,
    `eval_hypergeomBernoulliPoly_eq_sum_choose_mul_powerSum`
  - Explicit closed-form formulas for $B_{N, 1, \chi}, \dots, B_{N, 4, \chi}$ (`main.tex:744–748`;
    $n = 0$ is `hypergeomBernoulli_zero_right` in `Papers/arxiv_2103_16124/Defs.lean`):
    `hypergeomBernoulli_one_right`, `hypergeomBernoulli_two_right`,
    `hypergeomBernoulli_three_right`, `hypergeomBernoulli_four_right`
  - Explicit formulas at $N = 1$ for nontrivial $\chi \ne \mathbf{1}$ (`main.tex:768–771`;
    $n = 0$ is `hypergeomBernoulli_zero_right_of_ne_one` in `Papers/arxiv_2103_16124/Defs.lean`):
    `hypergeomBernoulli_one_one_of_ne_one`, `hypergeomBernoulli_one_two_of_ne_one`,
    `hypergeomBernoulli_one_three_of_ne_one`, `hypergeomBernoulli_one_four_of_ne_one`

## Formalization notes

None (writing $f^{k - N}$ via integer powers `(f : ℚ) ^ ((k : ℤ) - N)` ensures the closed-form
identities for $1 \le n \le 4$ hold uniformly for all $N \in \mathbb{N}$).
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section AppendixFormulas

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factored binomial expression for `hypergeomBernoulli` in terms of `powerSum`:
$B_{N, n, \chi} = \sum_{k=0}^n \binom{n}{k} B_{N, k} f^{k - N} S_{n - k}$. -/
theorem hypergeomBernoulli_eq_sum_choose_mul_powerSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) *
          algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) * powerSum χ (n - k) := by
  rw [hypergeomBernoulli_eq_sum_choose_bernoulliHypergeom]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [powerSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Factored binomial expression for evaluations of `hypergeomBernoulliPoly` in terms of
`powerSumPoly`:
$B_{N, n, \chi}(x) = \sum_{k=0}^n \binom{n}{k} B_{N, k} f^{k - N} S_{n - k}(x)$. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_choose_mul_powerSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) *
          algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) * (powerSumPoly χ (n - k)).eval x := by
  rw [eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom, Finset.mul_sum]
  have ha (a : ℕ) :
      algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
          (χ (a : ZMod f) *
            Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
              (Polynomial.bernoulliHypergeom N n)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) *
            algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) *
            (χ (a : ZMod f) * (x + (a : R)) ^ (n - k)) := by
    rw [Polynomial.aeval_bernoulliHypergeom_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hpow :
        algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) * (algebraMap ℚ R (f : ℚ)⁻¹) ^ (n - k) =
          algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) := by
      rw [← map_pow, ← map_mul]
      congr 1
      rw [inv_pow, ← zpow_natCast (f : ℚ) (n - k), ← zpow_neg, ← zpow_add₀ hf0]
      congr 1
      omega
    rw [mul_pow]
    linear_combination
      ((n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) *
        (χ (a : ZMod f) * (x + (a : R)) ^ (n - k))) * hpow
  simp_rw [ha]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_powerSumPoly, Finset.mul_sum]

private lemma term_zero_powerSum_coeff (n N : ℕ) :
    (n.choose 0 : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N 0) *
        algebraMap ℚ R ((f : ℚ) ^ (((0 : ℕ) : ℤ) - N)) =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) := by
  rw [Nat.choose_zero_right, Nat.cast_one, Bernoulli.bernoulliHypergeom_zero_right, map_one,
    one_mul, one_mul, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, inv_pow]

private lemma term_succ_powerSum_coeff {c : ℕ} {B q : ℚ} (h : (c : ℚ) * B = q) (k N : ℕ) :
    (c : R) * algebraMap ℚ R B * algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) =
      algebraMap ℚ R (q * (f : ℚ) ^ ((k : ℤ) - N)) := by
  rw [← map_natCast (algebraMap ℚ R) c, ← map_mul, ← map_mul, h]

/-- Closed form for $B_{N, 1, \chi}$ in terms of $S_0$ and $S_1$:
$B_{N, 1, \chi} = -\frac{f^{1 - N}}{N + 1} S_0 + f^{-N} S_1$. -/
theorem hypergeomBernoulli_one_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulli χ N 1 =
      -algebraMap ℚ R (((N : ℚ) + 1)⁻¹ * (f : ℚ) ^ ((1 : ℤ) - N)) * powerSum χ 0 +
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 1 := by
  rw [hypergeomBernoulli_eq_sum_choose_mul_powerSum, Finset.sum_range_succ, Finset.sum_range_one,
    term_zero_powerSum_coeff, term_succ_powerSum_coeff (f := f) (R := R)
      (q := -((N : ℚ) + 1)⁻¹)
      (by simp [Bernoulli.bernoulliHypergeom_one_right, neg_div, one_div]) 1 N]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, map_neg, neg_mul]
  ring

/-- Closed form for $B_{N, 2, \chi}$ in terms of $S_0$, $S_1$, and $S_2$:
$B_{N, 2, \chi} = \frac{2 f^{2 - N}}{(N + 1)^2 (N + 2)} S_0 - \frac{2 f^{1 - N}}{N + 1} S_1 +
f^{-N} S_2$. -/
theorem hypergeomBernoulli_two_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulli χ N 2 =
      algebraMap ℚ R
          ((2 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)) * (f : ℚ) ^ ((2 : ℤ) - N)) *
          powerSum χ 0 -
        algebraMap ℚ R ((2 : ℚ) / ((N : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - N)) * powerSum χ 1 +
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 2 := by
  rw [hypergeomBernoulli_eq_sum_choose_mul_powerSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, term_zero_powerSum_coeff,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := -((2 : ℚ) / ((N : ℚ) + 1)))
      (by rw [Nat.choose_one_right, Bernoulli.bernoulliHypergeom_one_right]; push_cast; ring) 1 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (2 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)))
      (by simp [Bernoulli.bernoulliHypergeom_two_right]) 2 N]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_neg, neg_mul]
  ring

/-- Closed form for $B_{N, 3, \chi}$ in terms of $S_0$, $S_1$, $S_2$, and $S_3$:
$B_{N, 3, \chi} = \frac{6 (N - 1) f^{3 - N}}{(N + 1)^3 (N + 2)(N + 3)} S_0 +
\frac{6 f^{2 - N}}{(N + 1)^2 (N + 2)} S_1 - \frac{3 f^{1 - N}}{N + 1} S_2 + f^{-N} S_3$. -/
theorem hypergeomBernoulli_three_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulli χ N 3 =
      algebraMap ℚ R
          ((6 : ℚ) * ((N : ℚ) - 1) /
              (((N : ℚ) + 1) ^ 3 * ((N : ℚ) + 2) * ((N : ℚ) + 3)) *
            (f : ℚ) ^ ((3 : ℤ) - N)) *
          powerSum χ 0 +
        algebraMap ℚ R
            ((6 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)) * (f : ℚ) ^ ((2 : ℤ) - N)) *
          powerSum χ 1 -
        algebraMap ℚ R ((3 : ℚ) / ((N : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - N)) * powerSum χ 2 +
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 3 := by
  rw [hypergeomBernoulli_eq_sum_choose_mul_powerSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, term_zero_powerSum_coeff,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := -((3 : ℚ) / ((N : ℚ) + 1)))
      (by rw [Nat.choose_one_right, Bernoulli.bernoulliHypergeom_one_right]; push_cast; ring) 1 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (6 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)))
      (by rw [show (3 : ℕ).choose 2 = 3 by decide];
          simp [Bernoulli.bernoulliHypergeom_two_right]; ring) 2 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (6 : ℚ) * ((N : ℚ) - 1) / (((N : ℚ) + 1) ^ 3 * ((N : ℚ) + 2) * ((N : ℚ) + 3)))
      (by simp [Bernoulli.bernoulliHypergeom_three_right]) 3 N]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_neg, neg_mul]
  ring

/-- Closed form for $B_{N, 4, \chi}$ in terms of $S_0$, $S_1$, $S_2$, $S_3$, and $S_4$. -/
theorem hypergeomBernoulli_four_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulli χ N 4 =
      algebraMap ℚ R
          ((24 : ℚ) * ((N : ℚ) ^ 3 - (N : ℚ) ^ 2 - 6 * (N : ℚ) + 2) /
              (((N : ℚ) + 1) ^ 4 * ((N : ℚ) + 2) ^ 2 * ((N : ℚ) + 3) * ((N : ℚ) + 4)) *
            (f : ℚ) ^ ((4 : ℤ) - N)) *
          powerSum χ 0 +
        algebraMap ℚ R
            ((24 : ℚ) * ((N : ℚ) - 1) /
                (((N : ℚ) + 1) ^ 3 * ((N : ℚ) + 2) * ((N : ℚ) + 3)) *
              (f : ℚ) ^ ((3 : ℤ) - N)) *
          powerSum χ 1 +
        algebraMap ℚ R
            ((12 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)) * (f : ℚ) ^ ((2 : ℤ) - N)) *
          powerSum χ 2 -
        algebraMap ℚ R ((4 : ℚ) / ((N : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - N)) * powerSum χ 3 +
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 4 := by
  rw [hypergeomBernoulli_eq_sum_choose_mul_powerSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, term_zero_powerSum_coeff,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := -((4 : ℚ) / ((N : ℚ) + 1)))
      (by rw [Nat.choose_one_right, Bernoulli.bernoulliHypergeom_one_right]; push_cast; ring) 1 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (12 : ℚ) / (((N : ℚ) + 1) ^ 2 * ((N : ℚ) + 2)))
      (by rw [show (4 : ℕ).choose 2 = 6 by decide];
          simp [Bernoulli.bernoulliHypergeom_two_right]; ring) 2 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (24 : ℚ) * ((N : ℚ) - 1) / (((N : ℚ) + 1) ^ 3 * ((N : ℚ) + 2) * ((N : ℚ) + 3)))
      (by rw [show (4 : ℕ).choose 3 = 4 by decide];
          simp [Bernoulli.bernoulliHypergeom_three_right]; ring) 3 N,
    term_succ_powerSum_coeff (f := f) (R := R)
      (q := (24 : ℚ) * ((N : ℚ) ^ 3 - (N : ℚ) ^ 2 - 6 * (N : ℚ) + 2) /
        (((N : ℚ) + 1) ^ 4 * ((N : ℚ) + 2) ^ 2 * ((N : ℚ) + 3) * ((N : ℚ) + 4)))
      (by simp [Bernoulli.bernoulliHypergeom_four_right]) 4 N]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_neg, neg_mul]
  ring

/-- For a nontrivial character `χ ≠ 1` over an integral domain, $B_{1, 1, \chi} = S_1 / f$. -/
theorem hypergeomBernoulli_one_one_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) :
    hypergeomBernoulli χ 1 1 = algebraMap ℚ R (f : ℚ)⁻¹ * powerSum χ 1 := by
  rw [hypergeomBernoulli_one_right, powerSum_zero_of_ne_one hχ, mul_zero, zero_add, pow_one]

/-- For a nontrivial character `χ ≠ 1` over an integral domain,
$B_{1, 2, \chi} = -S_1 + S_2 / f$. -/
theorem hypergeomBernoulli_one_two_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) :
    hypergeomBernoulli χ 1 2 = -powerSum χ 1 + algebraMap ℚ R (f : ℚ)⁻¹ * powerSum χ 2 := by
  have hc : (2 : ℚ) / (((1 : ℕ) : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - (1 : ℕ)) = 1 := by
    simp only [Nat.cast_one, sub_self, zpow_zero]
    norm_num
  rw [hypergeomBernoulli_two_right, powerSum_zero_of_ne_one hχ, mul_zero, zero_sub, hc, map_one,
    one_mul, pow_one]

/-- For a nontrivial character `χ ≠ 1` over an integral domain,
$B_{1, 3, \chi} = \frac{f}{2} S_1 - \frac{3}{2} S_2 + \frac{S_3}{f}$. -/
theorem hypergeomBernoulli_one_three_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) :
    hypergeomBernoulli χ 1 3 =
      algebraMap ℚ R ((f : ℚ) / 2) * powerSum χ 1 -
        algebraMap ℚ R (3 / 2 : ℚ) * powerSum χ 2 +
        algebraMap ℚ R (f : ℚ)⁻¹ * powerSum χ 3 := by
  have h1 : (6 : ℚ) / ((((1 : ℕ) : ℚ) + 1) ^ 2 * (((1 : ℕ) : ℚ) + 2)) *
      (f : ℚ) ^ ((2 : ℤ) - (1 : ℕ)) = (f : ℚ) / 2 := by
    simp only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by decide, zpow_one]
    ring
  have h2 : (3 : ℚ) / (((1 : ℕ) : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - (1 : ℕ)) = 3 / 2 := by
    simp only [Nat.cast_one, sub_self, zpow_zero]
    norm_num
  rw [hypergeomBernoulli_three_right, powerSum_zero_of_ne_one hχ, mul_zero, zero_add, h1, h2,
    pow_one]

/-- For a nontrivial character `χ ≠ 1` over an integral domain,
$B_{1, 4, \chi} = f S_2 - 2 S_3 + \frac{S_4}{f}$. -/
theorem hypergeomBernoulli_one_four_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) :
    hypergeomBernoulli χ 1 4 =
      (f : R) * powerSum χ 2 - (2 : R) * powerSum χ 3 +
        algebraMap ℚ R (f : ℚ)⁻¹ * powerSum χ 4 := by
  have h1 : (24 : ℚ) * (((1 : ℕ) : ℚ) - 1) /
      ((((1 : ℕ) : ℚ) + 1) ^ 3 * (((1 : ℕ) : ℚ) + 2) * (((1 : ℕ) : ℚ) + 3)) *
      (f : ℚ) ^ ((3 : ℤ) - (1 : ℕ)) = 0 := by
    simp
  have h2 : (12 : ℚ) / ((((1 : ℕ) : ℚ) + 1) ^ 2 * (((1 : ℕ) : ℚ) + 2)) *
      (f : ℚ) ^ ((2 : ℤ) - (1 : ℕ)) = (f : ℚ) := by
    simp only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by decide, zpow_one]
    ring
  have h3 : (4 : ℚ) / (((1 : ℕ) : ℚ) + 1) * (f : ℚ) ^ ((1 : ℤ) - (1 : ℕ)) = 2 := by
    simp only [Nat.cast_one, sub_self, zpow_zero]
    norm_num
  rw [hypergeomBernoulli_four_right, powerSum_zero_of_ne_one hχ, mul_zero, zero_add, h1, map_zero,
    zero_mul, zero_add, h2, map_natCast, h3, map_ofNat, pow_one]

end AppendixFormulas

section NonVacuityWitnesses

/-- The quadratic Dirichlet character modulo `3` with values in a commutative ring `R`. -/
def quadCharMod3 (R : Type*) [CommRing R] : DirichletCharacter R 3 :=
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom R)

/-- Definitional formula for `quadCharMod3`. -/
theorem quadCharMod3_def (R : Type*) [CommRing R] :
    quadCharMod3 R =
      have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom R) := by
  rfl

/-- For any nontrivial commutative ring `R` with `ringChar R ≠ 2`, the quadratic character modulo
`3` is nontrivial. -/
theorem quadCharMod3_ne_one (R : Type*) [CommRing R] [Nontrivial R] (hR : ringChar R ≠ 2) :
    quadCharMod3 R ≠ 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [quadCharMod3_def]
  exact DirichletCharacter.quadraticChar_ringHomComp_ne_one (p := 3) hR (by decide)

/-- For any nontrivial commutative ring `R` with `ringChar R ≠ 2`, the conductor of `quadCharMod3 R`
equals `3`. -/
theorem quadCharMod3_conductor (R : Type*) [CommRing R] [Nontrivial R] (hR : ringChar R ≠ 2) :
    (quadCharMod3 R).conductor = 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := DirichletCharacter.conductor_changeLevel_quadraticChar (R := R) (p := 3) hR
    (by decide) (N := 3) dvd_rfl
  rwa [DirichletCharacter.changeLevel_self, ← quadCharMod3_def] at h

/-- For any nontrivial commutative ring `R` with `ringChar R ≠ 2`, `quadCharMod3 R` is a primitive
Dirichlet character modulo `3`. -/
theorem quadCharMod3_isPrimitive (R : Type*) [CommRing R] [Nontrivial R] (hR : ringChar R ≠ 2) :
    (quadCharMod3 R).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, quadCharMod3_conductor R hR]

private lemma quadCharMod3_evals (R : Type*) [CommRing R] :
    quadCharMod3 R (1 : ZMod 3) = 1 ∧ quadCharMod3 R (2 : ZMod 3) = -1 ∧
      quadCharMod3 R (3 : ZMod 3) = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 : quadraticChar (ZMod 3) 1 = 1 := map_one _
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by
    rw [show (2 : ZMod 3) = -1 from rfl, quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨x, hx⟩
    fin_cases x <;> cases hx
  have h3 : quadraticChar (ZMod 3) 3 = 0 := by
    rw [show (3 : ZMod 3) = 0 from rfl]
    exact quadraticChar_zero
  simp [quadCharMod3_def, h1, h2, h3]

/-- The quadratic Dirichlet character modulo `3` is an odd character (`χ (-1) = -1`). -/
theorem quadCharMod3_odd (R : Type*) [CommRing R] :
    (quadCharMod3 R).Odd := by
  change quadCharMod3 R (-1) = -1
  rw [show (-1 : ZMod 3) = (2 : ZMod 3) from rfl]
  exact (quadCharMod3_evals R).2.1

private lemma quadCharMod3_powerSums (R : Type*) [CommRing R] :
    powerSum (quadCharMod3 R) 0 = 0 ∧ powerSum (quadCharMod3 R) 1 = -1 ∧
      powerSum (quadCharMod3 R) 2 = -3 := by
  obtain ⟨h1, h2, h3⟩ := quadCharMod3_evals R
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [powerSum_def, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      push_cast
      rw [h1, h2, h3]
      ring

/-- Concrete non-vacuity witness over `ℚ` for the odd primitive quadratic character modulo `3`:
verifies $B_{1, 0, \chi_3} = 0$, $B_{1, 1, \chi_3} = -1 / 3$, $B_{2, 2, \chi_3} = -1 / 9$, and the
$2 \times 2$ and $3 \times 3$ Glaisher determinant identities. -/
theorem quadCharMod3_hypergeomBernoulli_witness :
    hypergeomBernoulli (quadCharMod3 ℚ) 1 0 = 0 ∧
      hypergeomBernoulli (quadCharMod3 ℚ) 1 1 = -1 / 3 ∧
      hypergeomBernoulli (quadCharMod3 ℚ) 2 2 = -1 / 9 ∧
      hypergeomBernoulli (quadCharMod3 ℚ) 1 2 =
        (-1 : ℚ) ^ 2 * ((2 : ℕ).factorial : ℚ) *
          (hypergeomBernoulliDetMatrix (quadCharMod3 ℚ) 1 2).det ∧
      hypergeomBernoulli (quadCharMod3 ℚ) 2 3 =
        (-1 : ℚ) ^ 3 * ((3 : ℕ).factorial : ℚ) *
          (hypergeomBernoulliDetMatrix (quadCharMod3 ℚ) 2 3).det := by
  obtain ⟨hS0, hS1, hS2⟩ := quadCharMod3_powerSums ℚ
  have hne : quadCharMod3 ℚ ≠ 1 := quadCharMod3_ne_one ℚ (by norm_num)
  refine ⟨hypergeomBernoulli_zero_right_of_ne_one hne 1, ?_, ?_,
    hypergeomBernoulli_eq_det (quadCharMod3 ℚ) 1 (by decide),
    hypergeomBernoulli_eq_det (quadCharMod3 ℚ) 2 (by decide)⟩
  · rw [hypergeomBernoulli_one_one_of_ne_one hne, hS1]
    norm_num
  · rw [hypergeomBernoulli_two_right, hS0, hS1, hS2]
    norm_num

/-- Complex analytic exponential generating function witness for the odd primitive quadratic
character modulo `3` at `N = 2` and `t = 1` (`‖(1 : ℂ)‖ < 2 * π / 3`). -/
theorem hasSum_quadCharMod3_hypergeomBernoulli_one :
    HasSum (fun n : ℕ ↦ hypergeomBernoulli (quadCharMod3 ℂ) 2 n / (n.factorial : ℂ))
      (∑ a ∈ Finset.Icc (1 : ℕ) 3,
        quadCharMod3 ℂ (a : ZMod 3) * (Complex.exp (a : ℂ) / ((2 : ℕ).factorial : ℂ)) /
          (Complex.exp 3 - ∑ k ∈ Finset.range 2, (3 : ℂ) ^ k / (k.factorial : ℂ))) := by
  have ht : ‖(1 : ℂ)‖ < 2 * Real.pi / (3 : ℕ) := by
    rw [norm_one]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    norm_num
    linarith
  simpa using hasSum_hypergeomBernoulli_div_complex (by decide : 1 ≤ 2) (quadCharMod3 ℂ)
    one_ne_zero ht

end NonVacuityWitnesses

end Papers.arxiv_2103_16124
