module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Papers.arxiv_2101_06818.ChebyshevSeries

/-!
# Chebyshev Polynomial Expansions of Monomials

This module formalizes the monomial Chebyshev expansion, Appendix A trigonometric derivation, and
minimax degree-`(n - 1)` polynomial approximation from Section 2 ("Chebyshev polynomials") and
Appendix A ("Derivation of the monomial expansion") of Arvind K. Saibaba,
*"Approximating monomials using Chebyshev polynomials"* (`arXiv:2101.06818v1`), building on
`Papers.arxiv_2101_06818.ChebyshevSeries` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We establish:
- the closed-form monomial Chebyshev coefficients `monomialChebyshevCoeff n j` together with the
  Euler--binomial and odd/even cosine-power derivations;
- the exact polynomial expansion of `X ^ n` in `ℝ[X]` and pointwise expansion of `x ^ n` in terms
  of `T ℝ j`, identification of `monomialChebyshevCoeff n j` with
  `chebyshevCosCoeff (fun x ↦ x ^ n) j` via Chebyshev orthogonality, and the explicit cubic case
  `n = 3`;
- the minimax degree-`(n - 1)` polynomial approximation `q^*_{n - 1}(x) = x^n - 2^{1 - n} T_n(x)`
  on `[-1, 1]`, its exact minimax error `2^{1 - n}`, uniqueness in `Polynomial.degreeLE ℝ (n - 1)`,
  and the `n` Chebyshev zero nodes `cos ((2 j + 1) π / (2 n))` of `T_n`.

## Main declarations

* `Papers.arxiv_2101_06818.monomialChebyshevCoeff`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_def`,
  `Papers.arxiv_2101_06818.two_zpow_one_sub_eq_one_div_pow`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_of_gt`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_of_even`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_of_even_of_one_le`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_of_not_even`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_nonneg`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_self`
* `Papers.arxiv_2101_06818.cos_pow_eq_sum_exp`,
  `Papers.arxiv_2101_06818.cos_pow_odd_eq_sum`,
  `Papers.arxiv_2101_06818.cos_pow_odd_eq_sum_even_sub`,
  `Papers.arxiv_2101_06818.cos_pow_even_eq_sum`,
  `Papers.arxiv_2101_06818.cos_pow_even_eq_sum_of_one_le`,
  `Papers.arxiv_2101_06818.cos_pow_eq_sum_monomialChebyshevCoeff`
* `Papers.arxiv_2101_06818.X_pow_eq_sum_monomialChebyshevCoeff`,
  `Papers.arxiv_2101_06818.pow_eq_sum_monomialChebyshevCoeff`,
  `Papers.arxiv_2101_06818.monomialChebyshevCoeff_eq_chebyshevCosCoeff`,
  `Papers.arxiv_2101_06818.cos_pow_three_eq`,
  `Papers.arxiv_2101_06818.X_pow_three_eq_chebyshev`
* `Papers.arxiv_2101_06818.monomialMinimaxApprox`,
  `Papers.arxiv_2101_06818.monomialMinimaxApprox_def`,
  `Papers.arxiv_2101_06818.monomialMinimaxApprox_eq`,
  `Papers.arxiv_2101_06818.monomialMinimaxApprox_eq_sum_monomialChebyshevCoeff`,
  `Papers.arxiv_2101_06818.monomialMinimaxApprox_mem_degreeLE`,
  `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialMinimaxApprox`,
  `Papers.arxiv_2101_06818.bestUniformError_X_pow_pred`,
  `Papers.arxiv_2101_06818.eq_monomialMinimaxApprox_iff`,
  `Papers.arxiv_2101_06818.chebyshevZeroNode_pred_eq`,
  `Papers.arxiv_2101_06818.eval_T_cos_root_eq_zero`

## Source correspondence

* `sec:cheby` (Section 2, Chebyshev polynomials):
  - `eqn:cj`: `monomialChebyshevCoeff` and evaluation/sign lemmas.
  - `eqn:xncheby`: `X_pow_eq_sum_monomialChebyshevCoeff`, `pow_eq_sum_monomialChebyshevCoeff`,
    `monomialChebyshevCoeff_eq_chebyshevCosCoeff`, `cos_pow_three_eq`, `X_pow_three_eq_chebyshev`.
  - `eqn:minmax` and roots of `T_n`: `monomialMinimaxApprox`, `monomialMinimaxApprox_eq`,
    `monomialMinimaxApprox_mem_degreeLE`, `norm_X_pow_sub_monomialMinimaxApprox`,
    `bestUniformError_X_pow_pred`, `eq_monomialMinimaxApprox_iff`, `chebyshevZeroNode_pred_eq`,
    `eval_T_cos_root_eq_zero`.
* `app:der` (Appendix A, Derivation of the monomial expansion):
  - Euler--binomial and odd/even derivations: `cos_pow_eq_sum_exp`, `cos_pow_odd_eq_sum`,
    `cos_pow_odd_eq_sum_even_sub`, `cos_pow_even_eq_sum`, `cos_pow_even_eq_sum_of_one_le`,
    `cos_pow_eq_sum_monomialChebyshevCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06818

open AddCircle Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology
open scoped Polynomial Real NNReal

/-! ### Monomial Chebyshev expansion coefficients -/

/-- The `j`-th Chebyshev expansion coefficient of the monomial `x ^ n`:
`c_j = 2 ^ (1 - n) * C(n, (n - j) / 2)` when `j ≤ n` and `n - j` is even, and `0` otherwise. -/
noncomputable def monomialChebyshevCoeff (n j : ℕ) : ℝ :=
  if j ≤ n ∧ Even (n - j) then (2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose ((n - j) / 2) : ℝ) else 0

/-- Definitional equation for `Papers.arxiv_2101_06818.monomialChebyshevCoeff`. -/
theorem monomialChebyshevCoeff_def (n j : ℕ) :
    monomialChebyshevCoeff n j =
      if j ≤ n ∧ Even (n - j) then (2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose ((n - j) / 2) : ℝ)
      else 0 := by rfl

/-- For `1 ≤ n`, `(2 : ℝ) ^ (1 - (n : ℤ))` equals `1 / (2 : ℝ) ^ (n - 1)`. -/
theorem two_zpow_one_sub_eq_one_div_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (1 - (n : ℤ)) = 1 / (2 : ℝ) ^ (n - 1) := by
  rw [show (1 - (n : ℤ)) = -(((n - 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast, one_div]

@[simp, grind =]
theorem monomialChebyshevCoeff_of_gt {n j : ℕ} (h : n < j) :
    monomialChebyshevCoeff n j = 0 := by
  rw [monomialChebyshevCoeff_def, ite_eq_right_iff]; intro hle; omega

/-- When `j ≤ n` and `n - j` is even, `monomialChebyshevCoeff n j` equals
`2 ^ (1 - n) * C(n, (n - j) / 2)`. -/
theorem monomialChebyshevCoeff_of_even {n j : ℕ} (hle : j ≤ n) (heven : Even (n - j)) :
    monomialChebyshevCoeff n j = (2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose ((n - j) / 2) : ℝ) := by
  simp [monomialChebyshevCoeff_def, hle, heven]

/-- For `1 ≤ n`, `j ≤ n`, and `Even (n - j)`, `monomialChebyshevCoeff n j` equals
`(1 / 2 ^ (n - 1)) * C(n, (n - j) / 2)`. -/
theorem monomialChebyshevCoeff_of_even_of_one_le {n j : ℕ} (hn : 1 ≤ n) (hle : j ≤ n)
    (heven : Even (n - j)) :
    monomialChebyshevCoeff n j = (1 / (2 : ℝ) ^ (n - 1)) * (n.choose ((n - j) / 2) : ℝ) := by
  rw [monomialChebyshevCoeff_of_even hle heven, two_zpow_one_sub_eq_one_div_pow hn]

/-- When `n - j` is odd (`¬ Even (n - j)`), `monomialChebyshevCoeff n j = 0`. -/
theorem monomialChebyshevCoeff_of_not_even {n j : ℕ} (h : ¬Even (n - j)) :
    monomialChebyshevCoeff n j = 0 := by
  simp [monomialChebyshevCoeff_def, h]

/-- Every monomial Chebyshev coefficient `monomialChebyshevCoeff n j` is nonnegative. -/
theorem monomialChebyshevCoeff_nonneg (n j : ℕ) : 0 ≤ monomialChebyshevCoeff n j := by
  rw [monomialChebyshevCoeff_def]; split_ifs <;> positivity

@[simp, grind =]
theorem monomialChebyshevCoeff_self (n : ℕ) :
    monomialChebyshevCoeff n n = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  simp [monomialChebyshevCoeff_def]

/-! ### Trigonometric derivations of cosine powers (Appendix A) -/

/-- **Euler--binomial expansion of `(cos θ) ^ n`**:
`((cos θ : ℂ)) ^ n = (1 / 2 ^ n) * ∑_{j = 0}^n C(n, j) exp (i (2 j - n) θ)`. -/
theorem cos_pow_eq_sum_exp (n : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℂ)) ^ n =
      (1 / (2 : ℂ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) *
            Complex.exp (Complex.I * ((2 * (j : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ)) := by
  rw [Complex.ofReal_cos, Complex.cos, div_pow, div_eq_inv_mul, one_div]; congr 1
  rw [add_pow]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_comm _ (n.choose j : ℂ)]; congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
  rw [Nat.cast_sub hj_le]; push_cast; ring

private lemma exp_sub_pair_eq_two_mul_cos {n j : ℕ} (h : 2 * j ≤ n) (θ : ℝ) :
    (n.choose j : ℂ) * Complex.exp (Complex.I * ((2 * (j : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ)) +
      (n.choose (n - j) : ℂ) *
        Complex.exp (Complex.I * ((2 * ((n - j : ℕ) : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ)) =
      2 * (((n.choose j : ℝ) * Real.cos (((n - 2 * j : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
  have hj_le : j ≤ n := by omega
  rw [Nat.choose_symm hj_le, ← mul_add]
  let ψ : ℂ := ((((n - 2 * j : ℕ) : ℝ) * θ : ℝ) : ℂ)
  have he1 : Complex.I * ((2 * (j : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) = -ψ * Complex.I := by
    dsimp only [ψ]; rw [Nat.cast_sub h]; push_cast; ring
  have he2 : Complex.I * ((2 * ((n - j : ℕ) : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) = ψ * Complex.I := by
    dsimp only [ψ]; rw [Nat.cast_sub hj_le, Nat.cast_sub h]; push_cast; ring
  rw [he1, he2, show Complex.exp (-ψ * Complex.I) + Complex.exp (ψ * Complex.I) =
    2 * Complex.cos ψ by rw [Complex.cos]; ring,
    show ψ = ((((n - 2 * j : ℕ) : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos]
  push_cast; ring

/-- **Odd cosine-power trigonometric expansion**: for odd `n`,
`(cos θ) ^ n = (1 / 2 ^ (n - 1)) * ∑_{j = 0}^{(n - 1) / 2} C(n, j) cos ((n - 2 j) θ)`. -/
theorem cos_pow_odd_eq_sum {n : ℕ} (hn : Odd n) (θ : ℝ) :
    (Real.cos θ) ^ n =
      (1 / (2 : ℝ) ^ (n - 1)) *
        ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          (n.choose j : ℝ) * Real.cos (((n - 2 * j : ℕ) : ℝ) * θ) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, cos_pow_eq_sum_exp (2 * m + 1) θ,
    show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun k ↦
      ((2 * m + 1).choose (m + 1 + k) : ℂ) *
        Complex.exp (Complex.I * ((2 * ((m + 1 + k : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ)) : ℂ) *
          (θ : ℂ))) (m + 1),
    Nat.add_sub_cancel, ← Finset.sum_add_distrib]
  have hpair : ∀ j ∈ Finset.range (m + 1),
      ((2 * m + 1).choose j : ℂ) *
          Complex.exp (Complex.I * ((2 * (j : ℤ) - ((2 * m + 1 : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) +
        ((2 * m + 1).choose (m + 1 + (m - j)) : ℂ) *
          Complex.exp (Complex.I * ((2 * ((m + 1 + (m - j) : ℕ) : ℤ) -
            ((2 * m + 1 : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) =
        2 * ((((2 * m + 1).choose j : ℝ) *
          Real.cos (((2 * m + 1 - 2 * j : ℕ) : ℝ) * θ) : ℝ) : ℂ) := fun j hj ↦ by
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 + (m - j) = 2 * m + 1 - j by omega]
    exact exp_sub_pair_eq_two_mul_cos (by omega) θ
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
  set S : ℂ := ((∑ j ∈ Finset.range (m + 1),
    ((2 * m + 1).choose j : ℝ) * Real.cos (((2 * m + 1 - 2 * j : ℕ) : ℝ) * θ) : ℝ) : ℂ)
  rw [pow_succ]
  have h2ne : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [h2ne, (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- **Odd cosine-power expansion in `monomialChebyshevCoeff` form**: for odd `n`,
`(cos θ) ^ n = ∑_{j = 0}^n c_j cos (j θ)`. -/
theorem cos_pow_odd_eq_sum_even_sub {n : ℕ} (hn : Odd n) (θ : ℝ) :
    (Real.cos θ) ^ n =
      ∑ j ∈ Finset.range (n + 1), monomialChebyshevCoeff n j * Real.cos ((j : ℝ) * θ) := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  rw [cos_pow_odd_eq_sum hn θ, Finset.mul_sum]
  let S_even := (Finset.range (n + 1)).filter (fun j ↦ Even (n - j))
  have hrhs : ∑ j ∈ Finset.range (n + 1), monomialChebyshevCoeff n j * Real.cos ((j : ℝ) * θ) =
      ∑ j ∈ S_even, monomialChebyshevCoeff n j * Real.cos ((j : ℝ) * θ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hev
    · rfl
    · rw [monomialChebyshevCoeff_of_not_even hev, zero_mul]
  rw [hrhs]
  refine Finset.sum_bij' (fun k _ ↦ n - 2 * k) (fun j _ ↦ (n - j) / 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ := hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩
  · intro j hj
    obtain ⟨hj_lt, k, hk⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt ⊢
    obtain ⟨m, rfl⟩ := hn; omega
  · intro k hk
    rw [Finset.mem_range] at hk; obtain ⟨m, rfl⟩ := hn; omega
  · intro j hj
    obtain ⟨hj_lt, k, hk⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ := hn
    rw [monomialChebyshevCoeff_of_even_of_one_le hn1 (by omega) ⟨k, by omega⟩,
      show (2 * m + 1 - (2 * m + 1 - 2 * k)) / 2 = k by omega]
    ring

/-- **Even cosine-power trigonometric expansion**: for even `n`,
`(cos θ) ^ n = (1 / 2 ^ n) C(n, n / 2) +
  2 ^ (1 - n) ∑_{j = 0}^{n / 2 - 1} C(n, j) cos ((n - 2 j) θ)`. -/
theorem cos_pow_even_eq_sum {n : ℕ} (hn : Even n) (θ : ℝ) :
    (Real.cos θ) ^ n =
      (1 / (2 : ℝ) ^ n) * (n.choose (n / 2) : ℝ) +
        (2 : ℝ) ^ (1 - (n : ℤ)) *
          ∑ j ∈ Finset.range (n / 2),
            (n.choose j : ℝ) * Real.cos (((n - 2 * j : ℕ) : ℝ) * θ) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show m + m = 2 * m by ring, show 2 * m / 2 = m by omega]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, cos_pow_eq_sum_exp (2 * m) θ]
  have hsplit : ∑ j ∈ Finset.range (2 * m + 1),
      ((2 * m).choose j : ℂ) *
        Complex.exp (Complex.I * ((2 * (j : ℤ) - ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) =
      ((2 * m).choose m : ℂ) +
        ∑ j ∈ Finset.range m,
          (((2 * m).choose j : ℂ) *
              Complex.exp (Complex.I * ((2 * (j : ℤ) - ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) +
            ((2 * m).choose (m + 1 + (m - 1 - j)) : ℂ) *
              Complex.exp (Complex.I * ((2 * ((m + 1 + (m - 1 - j) : ℕ) : ℤ) -
                ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ))) := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ,
      ← Finset.sum_range_reflect (fun k ↦
        ((2 * m).choose (m + 1 + k) : ℂ) *
          Complex.exp (Complex.I * ((2 * ((m + 1 + k : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) : ℂ) *
            (θ : ℂ))) m]
    have hmid : Complex.I * ((2 * (m : ℤ) - ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ) = 0 := by
      push_cast; ring
    rw [hmid, Complex.exp_zero, mul_one,
      show ∀ u v w : ℂ, u + v + w = v + (u + w) from fun u v w ↦ by ring,
      ← Finset.sum_add_distrib]
  rw [hsplit]
  have hpair : ∀ j ∈ Finset.range m,
      ((2 * m).choose j : ℂ) *
          Complex.exp (Complex.I * ((2 * (j : ℤ) - ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) +
        ((2 * m).choose (m + 1 + (m - 1 - j)) : ℂ) *
          Complex.exp (Complex.I * ((2 * ((m + 1 + (m - 1 - j) : ℕ) : ℤ) -
            ((2 * m : ℕ) : ℤ)) : ℂ) * (θ : ℂ)) =
        2 * ((((2 * m).choose j : ℝ) * Real.cos (((2 * m - 2 * j : ℕ) : ℝ) * θ) : ℝ) : ℂ) :=
    fun j hj ↦ by
      have hj_lt : j < m := Finset.mem_range.mp hj
      rw [show m + 1 + (m - 1 - j) = 2 * m - j by omega]
      exact exp_sub_pair_eq_two_mul_cos (by omega) θ
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← Complex.ofReal_sum, mul_add]
  set S : ℂ := ((∑ j ∈ Finset.range m,
    ((2 * m).choose j : ℝ) * Real.cos (((2 * m - 2 * j : ℕ) : ℝ) * θ) : ℝ) : ℂ)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  have hzpow : (2 : ℂ) ^ (1 - ((2 * m : ℕ) : ℤ)) = (1 / (2 : ℂ) ^ (2 * m)) * 2 := by
    rw [zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast]; ring
  rw [hzpow]; ring

/-- Specialization of `cos_pow_even_eq_sum` for positive even `n` (`1 ≤ n`), writing the prefactor
as `1 / 2 ^ (n - 1)`. -/
theorem cos_pow_even_eq_sum_of_one_le {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) (θ : ℝ) :
    (Real.cos θ) ^ n =
      (1 / (2 : ℝ) ^ n) * (n.choose (n / 2) : ℝ) +
        (1 / (2 : ℝ) ^ (n - 1)) *
          ∑ j ∈ Finset.range (n / 2),
            (n.choose j : ℝ) * Real.cos (((n - 2 * j : ℕ) : ℝ) * θ) := by
  rw [cos_pow_even_eq_sum hn θ, two_zpow_one_sub_eq_one_div_pow hn1]

/-- **Unified cosine-power expansion**: for every `n : ℕ` and `θ : ℝ`,
`(cos θ) ^ n = ∑'_{j = 0}^n c_j cos (j θ)` where the `j = 0` term is halved. -/
theorem cos_pow_eq_sum_monomialChebyshevCoeff (n : ℕ) (θ : ℝ) :
    (Real.cos θ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j *
          Real.cos ((j : ℝ) * θ) := by
  rcases n.even_or_odd with hev | hodd
  · rw [cos_pow_even_eq_sum hev θ]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    rw [monomialChebyshevCoeff_of_even (Nat.zero_le n) (by simpa using hev), Nat.sub_zero]
    have h0 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose (n / 2) : ℝ)) =
        (1 / (2 : ℝ) ^ n) * (n.choose (n / 2) : ℝ) := by
      rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]; ring
    rw [h0]
    congr 1
    rw [Finset.mul_sum]
    let S_pos := (Finset.Icc 1 n).filter (fun j ↦ Even (n - j))
    have hpos_eq : ∑ j ∈ Finset.Icc 1 n,
        (if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j *
          Real.cos ((j : ℝ) * θ) =
        ∑ j ∈ S_pos, monomialChebyshevCoeff n j * Real.cos ((j : ℝ) * θ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
      simp only [hj0, ↓reduceIte, one_mul]
      split_ifs with hev_j
      · rfl
      · rw [monomialChebyshevCoeff_of_not_even hev_j, zero_mul]
    rw [hpos_eq]
    refine Finset.sum_bij' (fun k _ ↦ n - 2 * k) (fun j _ ↦ (n - j) / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk; obtain ⟨m, rfl⟩ := hev
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro j hj
      obtain ⟨hj_icc, k, hk⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_Icc] at hj_icc; rw [Finset.mem_range]; obtain ⟨m, rfl⟩ := hev; omega
    · intro k hk
      rw [Finset.mem_range] at hk; obtain ⟨m, rfl⟩ := hev; omega
    · intro j hj
      obtain ⟨hj_icc, k, hk⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_Icc] at hj_icc; omega
    · intro k hk
      rw [Finset.mem_range] at hk; obtain ⟨m, rfl⟩ := hev
      rw [monomialChebyshevCoeff_of_even (by omega) ⟨k, by omega⟩,
        show (m + m - (m + m - 2 * k)) / 2 = k by omega]
      ring
  · rw [cos_pow_odd_eq_sum_even_sub hodd θ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · have hnot_ev : ¬Even (n - 0) := by rw [Nat.sub_zero, Nat.not_even_iff_odd]; exact hodd
      rw [monomialChebyshevCoeff_of_not_even hnot_ev]; ring
    · simp [hj0]

/-! ### Exact polynomial and pointwise Chebyshev expansions of monomials -/

/-- **Exact Chebyshev polynomial expansion of `X ^ n` in `ℝ[X]`**:
`X ^ n = ∑'_{j = 0}^n c_j T_j` where the `j = 0` summand is halved. -/
theorem X_pow_eq_sum_monomialChebyshevCoeff (n : ℕ) :
    (Polynomial.X : ℝ[X]) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j) * T ℝ j := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  let θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, cos_pow_eq_sum_monomialChebyshevCoeff n θ]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [T_real_cos, Int.cast_natCast]

/-- **Pointwise Chebyshev expansion of `x ^ n`** valid for every `x : ℝ`. -/
theorem pow_eq_sum_monomialChebyshevCoeff (n : ℕ) (x : ℝ) :
    x ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j * (T ℝ j).eval x := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (X_pow_eq_sum_monomialChebyshevCoeff n)

/-- **Orthogonality identification of `monomialChebyshevCoeff`**: for all `n, j : ℕ`,
`monomialChebyshevCoeff n j` equals `chebyshevCosCoeff (fun x ↦ x ^ n) j`. -/
theorem monomialChebyshevCoeff_eq_chebyshevCosCoeff (n j : ℕ) :
    monomialChebyshevCoeff n j = chebyshevCosCoeff (fun x ↦ x ^ n) j := by
  rw [chebyshevCosCoeff_eq_integral_measureT]
  have hfun : (fun x : ℝ ↦ x ^ n * (T ℝ j).eval x) =
      fun x : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          ((if k = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n k) *
            ((T ℝ k).eval x * (T ℝ j).eval x) := by
    ext x; rw [pow_eq_sum_monomialChebyshevCoeff n x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum _ fun k _ ↦
    (integrable_measureT (by fun_prop)).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  rcases lt_or_ge n j with hgt | hle
  · rw [monomialChebyshevCoeff_of_gt hgt]
    have hzero : ∀ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n k *
          ∫ x, (T ℝ k).eval x * (T ℝ j).eval x ∂measureT = 0 := by
      intro k hk; have hkj : k ≠ j := by rw [Finset.mem_range] at hk; omega
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkj, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · rw [Finset.sum_eq_single j]
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
      · simp only [hj0, ↓reduceIte, one_mul, integral_T_real_mul_self_measureT_of_ne_zero hj0]
        field_simp [Real.pi_ne_zero]
    · intro k _ hkj; rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkj, mul_zero]
    · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hj_not

/-- Explicit cubic cosine-power identity:
`(cos θ) ^ 3 = (3 / 4) cos θ + (1 / 4) cos (3 θ)`. -/
theorem cos_pow_three_eq (θ : ℝ) :
    Real.cos θ ^ 3 = (3 / 4 : ℝ) * Real.cos θ + (1 / 4 : ℝ) * Real.cos (3 * θ) := by
  have h := cos_pow_odd_eq_sum (n := 3) ⟨1, rfl⟩ θ
  rw [show (3 - 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h; linarith

/-- Explicit cubic Chebyshev polynomial identity in `ℝ[X]`:
`X ^ 3 = 2 ^ (-2) C(3, 1) T_1 + 2 ^ (-2) C(3, 0) T_3`. -/
theorem X_pow_three_eq_chebyshev :
    (Polynomial.X : ℝ[X]) ^ 3 =
      Polynomial.C ((2 : ℝ)⁻¹ ^ 2 * (Nat.choose 3 1 : ℝ)) * T ℝ 1 +
        Polynomial.C ((2 : ℝ)⁻¹ ^ 2 * (Nat.choose 3 0 : ℝ)) * T ℝ 3 := by
  rw [X_pow_eq_sum_monomialChebyshevCoeff 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : monomialChebyshevCoeff 3 0 = 0 := monomialChebyshevCoeff_of_not_even (by decide)
  have hc1 : monomialChebyshevCoeff 3 1 = (2 : ℝ)⁻¹ ^ 2 * (Nat.choose 3 1 : ℝ) := by
    rw [monomialChebyshevCoeff_of_even_of_one_le (by omega) (by omega) ⟨1, rfl⟩]; norm_num
  have hc2 : monomialChebyshevCoeff 3 2 = 0 := monomialChebyshevCoeff_of_not_even (by decide)
  have hc3 : monomialChebyshevCoeff 3 3 = (2 : ℝ)⁻¹ ^ 2 * (Nat.choose 3 0 : ℝ) := by
    rw [monomialChebyshevCoeff_self]; norm_num
  rw [hc0, hc1, hc2, hc3]; norm_num

/-! ### Minimax monomial approximation and Chebyshev zero nodes -/

/-- The minimax degree-`(n - 1)` polynomial approximation to `X ^ n` on `[-1, 1]`, defined by
`q^*_{n - 1}(X) = X ^ n - monicChebyshevT n` (`= X ^ n - 2 ^ (1 - n) T_n(X)` for `1 ≤ n`). -/
noncomputable def monomialMinimaxApprox (n : ℕ) : ℝ[X] :=
  Polynomial.X ^ n - Polynomial.monicChebyshevT n

/-- Definitional equation for `Papers.arxiv_2101_06818.monomialMinimaxApprox`. -/
theorem monomialMinimaxApprox_def (n : ℕ) :
    monomialMinimaxApprox n = Polynomial.X ^ n - Polynomial.monicChebyshevT n := by rfl

/-- Explicit Chebyshev form of `monomialMinimaxApprox n` for `1 ≤ n`:
`monomialMinimaxApprox n = X ^ n - C (2 ^ (1 - n)) * T ℝ n`. -/
theorem monomialMinimaxApprox_eq {n : ℕ} (hn : 1 ≤ n) :
    monomialMinimaxApprox n =
      Polynomial.X ^ n - Polynomial.C ((2 : ℝ) ^ (1 - (n : ℤ))) * T ℝ n := by
  rw [monomialMinimaxApprox_def, Polynomial.monicChebyshevT_def,
    two_zpow_one_sub_eq_one_div_pow hn, one_div, inv_pow]

/-- For `1 ≤ n`, `monomialMinimaxApprox n` coincides with the degree-`(n - 1)` truncated Chebyshev
series of `X ^ n`. -/
theorem monomialMinimaxApprox_eq_sum_monomialChebyshevCoeff {n : ℕ} (hn : 1 ≤ n) :
    monomialMinimaxApprox n =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j) * T ℝ j := by
  rw [monomialMinimaxApprox_eq hn]; conv_lhs => rw [X_pow_eq_sum_monomialChebyshevCoeff n]
  have hn0 : n ≠ 0 := by omega
  rw [Finset.sum_range_succ]
  simp only [hn0, ↓reduceIte, one_mul, monomialChebyshevCoeff_self, add_sub_cancel_right]

/-- For `1 ≤ n`, `monomialMinimaxApprox n` has degree at most `n - 1`. -/
theorem monomialMinimaxApprox_mem_degreeLE {n : ℕ} (hn : 1 ≤ n) :
    monomialMinimaxApprox n ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [monomialMinimaxApprox_eq_sum_monomialChebyshevCoeff hn]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]; refine Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
  have hj_lt := Finset.mem_range.mp hj; exact Nat.cast_le.mpr (by omega)

/-- For `1 ≤ n`, the supremum-norm approximation error of `monomialMinimaxApprox n` to `X ^ n` on
`[-1, 1]` equals `2 ^ (1 - n)`. -/
theorem norm_X_pow_sub_monomialMinimaxApprox {n : ℕ} (hn : 1 ≤ n) :
    ‖(Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
        (monomialMinimaxApprox n).toContinuousMapOn (Set.Icc (-1) 1)‖ =
      (2 : ℝ) ^ (1 - (n : ℤ)) := by
  have hsub : (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (monomialMinimaxApprox n).toContinuousMapOn (Set.Icc (-1) 1) =
      (Polynomial.monicChebyshevT n).toContinuousMapOn (Set.Icc (-1) 1) := by
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1) 1) (Polynomial.X ^ n) -
      Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1) 1) (monomialMinimaxApprox n) = _
    rw [← map_sub, monomialMinimaxApprox_def, sub_sub_cancel]; rfl
  rw [hsub, Polynomial.norm_monicChebyshevT_Icc, two_zpow_one_sub_eq_one_div_pow hn,
    one_div, inv_pow]

/-- **Minimax monomial approximation theorem**: for `1 ≤ n`, the best degree-`(n - 1)` uniform
polynomial approximation error to `x ↦ x ^ n` on `[-1, 1]` equals `2 ^ (1 - n)`. -/
theorem bestUniformError_X_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.bestUniformError (-1) 1 (n - 1)
      ((Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) := by
  let f := (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  refine le_antisymm ?_ ?_
  · calc Polynomial.bestUniformError (-1) 1 (n - 1) f
        ≤ ‖f - (monomialMinimaxApprox n).toContinuousMapOn (Set.Icc (-1) 1)‖ :=
          Polynomial.bestUniformError_le_of_mem_degreeLE f (monomialMinimaxApprox_mem_degreeLE hn)
      _ = (2 : ℝ) ^ (1 - (n : ℤ)) := norm_X_pow_sub_monomialMinimaxApprox hn
  · obtain ⟨q, hq_deg, hq_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (n - 1) f
    let r : ℝ[X] := Polynomial.X ^ n - q
    have hq_lt : q.degree < (Polynomial.X ^ n : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.mem_degreeLE.mp hq_deg).trans_lt (Nat.cast_lt.mpr (by omega))
    have hr_monic : r.Monic := (Polynomial.monic_X_pow n).sub_of_left hq_lt
    have hr_deg : r.natDegree = n := by
      have hd : r.degree = (n : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hq_lt, Polynomial.degree_X_pow]
      rwa [Polynomial.degree_eq_natDegree hr_monic.ne_zero, Nat.cast_inj] at hd
    have hr_map : r.toContinuousMapOn (Set.Icc (-1) 1) =
        f - q.toContinuousMapOn (Set.Icc (-1) 1) := by
      change Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1) 1) (Polynomial.X ^ n - q) = _
      rw [map_sub]; rfl
    calc (2 : ℝ) ^ (1 - (n : ℤ))
        = (2 : ℝ)⁻¹ ^ (n - 1) := by rw [two_zpow_one_sub_eq_one_div_pow hn, one_div, inv_pow]
      _ = ‖(Polynomial.monicChebyshevT n).toContinuousMapOn (Set.Icc (-1) 1)‖ :=
            (Polynomial.norm_monicChebyshevT_Icc n).symm
      _ ≤ ‖r.toContinuousMapOn (Set.Icc (-1) 1)‖ :=
            Polynomial.norm_monicChebyshevT_le_of_monic hn hr_monic hr_deg
      _ = Polynomial.bestUniformError (-1) 1 (n - 1) f := by rw [hr_map, hq_err]

/-- **Uniqueness of the minimax monomial approximant**: for `1 ≤ n`, a polynomial
`q ∈ Polynomial.degreeLE ℝ (n - 1)` achieves uniform error `2 ^ (1 - n)` to `X ^ n` on `[-1, 1]`
if and only if `q = monomialMinimaxApprox n`. -/
theorem eq_monomialMinimaxApprox_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ)) :
    ‖(Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
        q.toContinuousMapOn (Set.Icc (-1) 1)‖ =
      (2 : ℝ) ^ (1 - (n : ℤ)) ↔ q = monomialMinimaxApprox n := by
  refine ⟨fun hnorm ↦ ?_, fun hq_eq ↦ hq_eq ▸ norm_X_pow_sub_monomialMinimaxApprox hn⟩
  have herr := (bestUniformError_X_pow_pred hn).symm
  exact Polynomial.eq_of_norm_sub_eq_bestUniformError (by norm_num : (-1 : ℝ) < 1) hq
    (monomialMinimaxApprox_mem_degreeLE hn) (hnorm.trans herr)
    ((norm_X_pow_sub_monomialMinimaxApprox hn).trans herr)

/-- Bridge identifying the `j`-th root `cos ((2 j + 1) π / (2 n))` (`j : Fin n`, `1 ≤ n`) with
`Polynomial.Chebyshev.chebyshevZeroNode (n - 1)`. -/
theorem chebyshevZeroNode_pred_eq {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    chebyshevZeroNode (n - 1) (j.cast (by omega)) =
      Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
  rw [chebyshevZeroNode_def, Fin.val_cast,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]

/-- At each of the `n` Chebyshev zero nodes `x_j = cos ((2 j + 1) π / (2 n))` (`j < n`, `1 ≤ n`),
the `n`-th Chebyshev polynomial `T ℝ n` vanishes. -/
theorem eval_T_cos_root_eq_zero {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    (T ℝ n).eval (Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) = 0 := by
  have hnode := chebyshevZeroNode_pred_eq hn ⟨j, hj⟩
  rw [← hnode, show (n : ℤ) = (((n - 1 : ℕ) : ℤ) + 1) by omega]
  exact eval_T_chebyshevZeroNode (n - 1) ⟨j, by omega⟩

end Papers.arxiv_2101_06818

end
