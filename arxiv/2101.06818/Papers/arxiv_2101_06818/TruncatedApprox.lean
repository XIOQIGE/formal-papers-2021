module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_06818.ChebyshevExpansion
public import Papers.arxiv_2101_06818.ProbabilisticBounds
public import Papers.arxiv_2101_06818.ConcentrationBounds

import Papers.arxiv_2101_06818.FejerBounds

/-!
# Truncated Chebyshev Monomial Approximation and Near-Optimality

This module formalizes Section 1 (best uniform polynomial error $E_{n,k}$, unique best approximant
$\pi_k^*$, the Newman--Rivlin two-sided estimate, and the tolerance corollary) and Section 3 (the
truncated Chebyshev approximation $\phi_k$, Theorem 1 establishing $\|x^n - \phi_k\|_\infty =
p_{n,k}$, optimality at $k = n - 1$, and $4e$-near-optimality of $\phi_k$) of Arvind K. Saibaba,
*"Approximating monomials using Chebyshev polynomials"* (`arXiv:2101.06818v1`).

## Main declarations

* `Papers.arxiv_2101_06818.monomialBestError`,
  `Papers.arxiv_2101_06818.monomialBestError_def`,
  `Papers.arxiv_2101_06818.monomialBestError_of_le`,
  `Papers.arxiv_2101_06818.monomialBestError_nonneg`,
  `Papers.arxiv_2101_06818.monomialBestError_anti`: degree-`k` best uniform polynomial
  approximation error $E_{n,k}$ to $x^n$ on $[-1, 1]$.
* `Papers.arxiv_2101_06818.existsUnique_monomialBestApprox`,
  `Papers.arxiv_2101_06818.monomialBestApprox`,
  `Papers.arxiv_2101_06818.monomialBestApprox_def`,
  `Papers.arxiv_2101_06818.monomialBestApprox_mem_degreeLE`,
  `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox`,
  `Papers.arxiv_2101_06818.eq_monomialBestApprox_iff`: unique best degree-`k` uniform approximant
  $\pi_k^*$ to $x^n$ on $[-1, 1]$.
* `Papers.arxiv_2101_06818.truncatedChebyshevMonomial`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_def`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_mem_degreeLE`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_of_ge`,
  `Papers.arxiv_2101_06818.X_pow_sub_truncatedChebyshevMonomial`: truncated Chebyshev expansion
  $\phi_k$ of $x^n$ and its remainder formula.
* `Papers.arxiv_2101_06818.sum_choose_even_sub_eq_sum_choose_Icc`,
  `Papers.arxiv_2101_06818.sum_monomialChebyshevCoeff_Icc_eq_monomialApproxBound`:
  binomial reindexing identities identifying the discarded Chebyshev coefficients with
  $p_{n,k}$.
* `Papers.arxiv_2101_06818.norm_X_pow_sub_truncatedChebyshevMonomial`,
  `Papers.arxiv_2101_06818.eval_one_X_pow_sub_truncatedChebyshevMonomial`: exact supremum-norm
  error $\|x^n - \phi_k\|_\infty = p_{n,k}$ and attainment at $x = 1$.
* `Papers.arxiv_2101_06818.X_pow_sub_truncatedChebyshevMonomial_pred`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_pred_eq_minimax`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_pred_eq_bestApprox`: optimality of
  $\phi_{n-1} = q_{n-1}^* = \pi_{n-1}^*$ for $1 \le n$.
* `Papers.arxiv_2101_06818.div_four_mul_exp_one_le_monomialBestError`,
  `Papers.arxiv_2101_06818.monomialBestError_le_monomialApproxBound`,
  `Papers.arxiv_2101_06818.monomialBestError_bounds`,
  `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox_bounds`,
  `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_suboptimality`: Newman--Rivlin two-sided
  bounds $p_{n,k} / (4e) \le E_{n,k} \le p_{n,k}$ and $4e$-near-optimality of $\phi_k$.
* `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox_le_of_sqrt_le`,
  `Papers.arxiv_2101_06818.norm_X_pow_sub_truncatedChebyshevMonomial_le_of_sqrt_le`:
  $\varepsilon$-tolerance degree bounds for $\pi_k^*$ and $\phi_k$ when
  $k \ge \sqrt{2n\log(2/\varepsilon)}$.

## Source correspondence

* `main.tex`, Section 1 (``, lines 42--48, 50--52):
  - Best approximation problem and unique minimizer $\pi_k^*$:
    `Papers.arxiv_2101_06818.monomialBestError`,
    `Papers.arxiv_2101_06818.monomialBestApprox`,
    `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox`,
    `Papers.arxiv_2101_06818.eq_monomialBestApprox_iff`.
  - ``:
    `Papers.arxiv_2101_06818.div_four_mul_exp_one_le_monomialBestError`,
    `Papers.arxiv_2101_06818.monomialBestError_le_monomialApproxBound`,
    `Papers.arxiv_2101_06818.monomialBestError_bounds`,
    `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox_bounds`.
  - Tolerance corollary ($k \ge \sqrt{2n\log(2/\varepsilon)}$):
    `Papers.arxiv_2101_06818.norm_X_pow_sub_monomialBestApprox_le_of_sqrt_le`,
    `Papers.arxiv_2101_06818.norm_X_pow_sub_truncatedChebyshevMonomial_le_of_sqrt_le`.
* `main.tex`, Section 3 (``, lines 88--110):
  - Definition of $\phi_k$: `Papers.arxiv_2101_06818.truncatedChebyshevMonomial`.
  - Remainder formula: `Papers.arxiv_2101_06818.X_pow_sub_truncatedChebyshevMonomial`.
  - Binomial reindexing in the proof of Theorem 1:
    `Papers.arxiv_2101_06818.sum_choose_even_sub_eq_sum_choose_Icc`,
    `Papers.arxiv_2101_06818.sum_monomialChebyshevCoeff_Icc_eq_monomialApproxBound`.
  - Theorem 1 (``) and attainment at $x = 1$:
    `Papers.arxiv_2101_06818.norm_X_pow_sub_truncatedChebyshevMonomial`,
    `Papers.arxiv_2101_06818.eval_one_X_pow_sub_truncatedChebyshevMonomial`.
  - Special case $k = n - 1$ optimality:
    `Papers.arxiv_2101_06818.X_pow_sub_truncatedChebyshevMonomial_pred`,
    `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_pred_eq_minimax`,
    `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_pred_eq_bestApprox`.
  - Suboptimality by at most $4e$:
    `Papers.arxiv_2101_06818.truncatedChebyshevMonomial_suboptimality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06818

open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set
open scoped Polynomial Real

/-! ### Best Uniform Polynomial Error and Unique Best Approximant -/

/-- The degree-`k` best uniform polynomial approximation error $E_{n,k}$ to the monomial $x^n$
over $[-1, 1]$. -/
noncomputable def monomialBestError (n k : ℕ) : ℝ :=
  bestUniformError (-1) 1 k ((X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1))

/-- Definitional unfolding of `Papers.arxiv_2101_06818.monomialBestError`. -/
theorem monomialBestError_def (n k : ℕ) :
    monomialBestError n k =
      bestUniformError (-1) 1 k ((X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1)) := by
  rfl

/-- Whenever `n ≤ k`, the monomial `x^n` lies in `Polynomial.degreeLE ℝ k`, so
`monomialBestError n k = 0`. -/
@[simp, grind =]
theorem monomialBestError_of_le {n k : ℕ} (h : n ≤ k) : monomialBestError n k = 0 := by
  rw [monomialBestError_def, bestUniformError_eq_zero_iff]
  refine ⟨X ^ n, ?_, rfl⟩
  rw [mem_degreeLE, degree_X_pow]
  exact Nat.cast_le.mpr h

/-- The best uniform approximation error `monomialBestError n k` is nonnegative. -/
theorem monomialBestError_nonneg (n k : ℕ) : 0 ≤ monomialBestError n k := by
  rw [monomialBestError_def]
  exact bestUniformError_nonneg (-1) 1 k _

/-- For fixed `n : ℕ`, `k ↦ monomialBestError n k` is antitone. -/
theorem monomialBestError_anti (n : ℕ) : Antitone (monomialBestError n) := fun _ _ hk ↦ by
  rw [monomialBestError_def, monomialBestError_def]
  exact bestUniformError_anti (-1) 1 hk _

/-- For every `n, k : ℕ`, there exists a unique polynomial in `Polynomial.degreeLE ℝ k` attaining
`Papers.arxiv_2101_06818.monomialBestError n k` in the supremum norm on `Icc (-1 : ℝ) 1`. -/
theorem existsUnique_monomialBestApprox (n k : ℕ) :
    ∃! p : degreeLE ℝ k,
      ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          p.1.toContinuousMapOn (Icc (-1) 1)‖ =
        monomialBestError n k := by
  simpa [monomialBestError_def] using
    existsUnique_bestUniformApproximant (by norm_num : (-1 : ℝ) < 1) k
      ((X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1))

/-- The unique best uniform degree-`k` polynomial approximant $\pi_k^*$ to $x^n$ on $[-1, 1]$. -/
noncomputable def monomialBestApprox (n k : ℕ) : ℝ[X] :=
  (existsUnique_monomialBestApprox n k).choose.1

/-- Definitional characterization of `Papers.arxiv_2101_06818.monomialBestApprox` via unique
existence. -/
theorem monomialBestApprox_def (n k : ℕ) :
    monomialBestApprox n k = (existsUnique_monomialBestApprox n k).choose.1 := by
  rfl

/-- The best uniform approximant `monomialBestApprox n k` has degree at most `k`. -/
theorem monomialBestApprox_mem_degreeLE (n k : ℕ) :
    monomialBestApprox n k ∈ degreeLE ℝ k := by
  rw [monomialBestApprox_def]
  exact (existsUnique_monomialBestApprox n k).choose.2

/-- The best uniform approximant `monomialBestApprox n k` attains `monomialBestError n k` in the
supremum norm on `[-1, 1]`. -/
theorem norm_X_pow_sub_monomialBestApprox (n k : ℕ) :
    ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
        (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ =
      monomialBestError n k := by
  rw [monomialBestApprox_def]
  exact (existsUnique_monomialBestApprox n k).choose_spec.1

/-- Uniqueness characterization of `Papers.arxiv_2101_06818.monomialBestApprox`: a polynomial `p`
equals `monomialBestApprox n k` if and only if `p ∈ degreeLE ℝ k` and
`‖x^n - p‖_∞ = monomialBestError n k`. -/
theorem eq_monomialBestApprox_iff (n k : ℕ) {p : ℝ[X]} :
    (p ∈ degreeLE ℝ k ∧
      ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          p.toContinuousMapOn (Icc (-1) 1)‖ =
        monomialBestError n k) ↔
      p = monomialBestApprox n k := by
  constructor
  · rintro ⟨hp, herr⟩
    have hu := (existsUnique_monomialBestApprox n k).choose_spec.2 ⟨p, hp⟩ herr
    exact congrArg Subtype.val hu
  · rintro rfl
    exact ⟨monomialBestApprox_mem_degreeLE n k, norm_X_pow_sub_monomialBestApprox n k⟩

/-! ### Truncated Chebyshev Monomial Approximation and Theorem 1 -/

/-- The degree-`k` truncated Chebyshev polynomial approximation
$\phi_k(x) = \sum_{j=0}^k{}' c_j T_j(x)$
to $x^n$, where the $j = 0$ term is halved. -/
noncomputable def truncatedChebyshevMonomial (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    C ((if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j) * T ℝ j

/-- Definitional unfolding of `Papers.arxiv_2101_06818.truncatedChebyshevMonomial`. -/
theorem truncatedChebyshevMonomial_def (n k : ℕ) :
    truncatedChebyshevMonomial n k =
      ∑ j ∈ Finset.range (k + 1),
        C ((if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j) * T ℝ j := by
  rfl

/-- The truncated Chebyshev approximation `truncatedChebyshevMonomial n k` has degree at most
`k`. -/
theorem truncatedChebyshevMonomial_mem_degreeLE (n k : ℕ) :
    truncatedChebyshevMonomial n k ∈ degreeLE ℝ k := by
  rw [truncatedChebyshevMonomial_def]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_degreeLE, degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Whenever `n ≤ k`, truncating at degree `k` retains all nonzero Chebyshev terms of `X ^ n`, so
`truncatedChebyshevMonomial n k = X ^ n`. -/
@[simp, grind =]
theorem truncatedChebyshevMonomial_of_ge {n k : ℕ} (h : n ≤ k) :
    truncatedChebyshevMonomial n k = (X : ℝ[X]) ^ n := by
  rw [truncatedChebyshevMonomial_def, X_pow_eq_sum_monomialChebyshevCoeff n]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (Nat.succ_le_succ h)
  refine (Finset.sum_subset hsub fun j hj1 hj2 ↦ ?_).symm
  have hgt : n < j := by
    simp only [Finset.mem_range] at hj1 hj2
    omega
  rw [monomialChebyshevCoeff_of_gt hgt, mul_zero, C_0, zero_mul]

/-- Exact Chebyshev remainder formula for `X ^ n - truncatedChebyshevMonomial n k` valid for all
`n, k : ℕ`. -/
theorem X_pow_sub_truncatedChebyshevMonomial (n k : ℕ) :
    (X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k =
      ∑ j ∈ Finset.Icc (k + 1) n, C (monomialChebyshevCoeff n j) * T ℝ j := by
  by_cases hnk : n ≤ k
  · rw [truncatedChebyshevMonomial_of_ge hnk, sub_self,
      Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
  · push Not at hnk
    rw [X_pow_eq_sum_monomialChebyshevCoeff n, truncatedChebyshevMonomial_def]
    have hsplit : Finset.range (n + 1) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) n := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) n) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Icc] at hj2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      rw [Finset.mem_Icc] at hj
      omega
    simp [hj0]

/-- Binomial reindexing identity in the proof of Theorem 1:
`∑_{j = k + 1, n - j even}^n C(n, (n - j) / 2) = ∑_{j = ⌊(n + k) / 2⌋ + 1}^n C(n, j)`. -/
theorem sum_choose_even_sub_eq_sum_choose_Icc (n k : ℕ) :
    (∑ j ∈ (Finset.Icc (k + 1) n).filter (fun j ↦ Even (n - j)), n.choose ((n - j) / 2)) =
      ∑ j ∈ Finset.Icc ((n + k) / 2 + 1) n, n.choose j := by
  have h1 :
      (∑ j ∈ (Finset.Icc (k + 1) n).filter (fun j ↦ Even (n - j)), n.choose ((n - j) / 2)) =
        ∑ j ∈ (Finset.Icc (k + 1) n).filter (fun j ↦ Even (n + j)), n.choose ((n + j) / 2) := by
    refine Finset.sum_congr ?_ fun j hj ↦ ?_
    · ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun hbounds ↦ ?_
      have hpar : Even (n - j) ↔ Even (n + j) := by
        obtain ⟨h1, h2⟩ := hbounds
        rw [Nat.even_sub h2]
        simp [Nat.even_add]
      exact hpar
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hsum_add : (n - j) / 2 + (n + j) / 2 = n := by
        obtain ⟨m, hm⟩ := hj.2
        have hle : j ≤ n := hj.1.2
        omega
      rw [← Nat.choose_symm (by omega : (n + j) / 2 ≤ n)]
      congr 1
      omega
  rw [h1]
  refine Finset.sum_bij (fun j _ ↦ (n + j) / 2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    obtain ⟨m, hm⟩ := hj.2
    omega
  · intro i hi j hj hij
    rw [Finset.mem_filter, Finset.mem_Icc] at hi hj
    obtain ⟨m₁, hm₁⟩ := hi.2
    obtain ⟨m₂, hm₂⟩ := hj.2
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ⟨2 * i - n, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩

/-- Sum of discarded Chebyshev coefficients `c_j` for `k + 1 ≤ j ≤ n` equals
`Papers.arxiv_2101_06818.monomialApproxBound n k`. -/
theorem sum_monomialChebyshevCoeff_Icc_eq_monomialApproxBound (n k : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) n, monomialChebyshevCoeff n j =
      monomialApproxBound n k := by
  let S := (Finset.Icc (k + 1) n).filter (fun j ↦ Even (n - j))
  have hfilt : ∑ j ∈ Finset.Icc (k + 1) n, monomialChebyshevCoeff n j =
      ∑ j ∈ S, monomialChebyshevCoeff n j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hev
    · rfl
    · exact monomialChebyshevCoeff_of_not_even hev
  rw [hfilt]
  have hrewrite : ∑ j ∈ S, monomialChebyshevCoeff n j =
      (2 : ℝ) ^ (1 - (n : ℤ)) * ∑ j ∈ S, (n.choose ((n - j) / 2) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
    exact monomialChebyshevCoeff_of_even hj.1.2 hj.2
  rw [hrewrite, monomialApproxBound_def]
  congr 1
  exact_mod_cast sum_choose_even_sub_eq_sum_choose_Icc n k

/-- Evaluation at `x = 1` of the approximation error `x^n - φ_k(x)` equals `p_{n,k}`. -/
theorem eval_one_X_pow_sub_truncatedChebyshevMonomial (n k : ℕ) :
    (1 : ℝ) ^ n - (truncatedChebyshevMonomial n k).eval 1 =
      monomialApproxBound n k := by
  have hsub := congrArg (eval (1 : ℝ)) (X_pow_sub_truncatedChebyshevMonomial n k)
  simp only [eval_sub, eval_pow, eval_X,
    eval_finsetSum, eval_mul, eval_C,
    T_eval_one, mul_one] at hsub
  rw [hsub]
  exact sum_monomialChebyshevCoeff_Icc_eq_monomialApproxBound n k

/-- **Theorem 1** (``): for all `n, k : ℕ`, the uniform approximation error of the
truncated Chebyshev expansion $\phi_k$ to $x^n$ on $[-1, 1]$ equals $p_{n,k}$:
$\|x^n - \phi_k\|_\infty = p_{n,k}$. -/
theorem norm_X_pow_sub_truncatedChebyshevMonomial (n k : ℕ) :
    ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
        (truncatedChebyshevMonomial n k).toContinuousMapOn (Icc (-1) 1)‖ =
      monomialApproxBound n k := by
  have hmap :
      (X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          (truncatedChebyshevMonomial n k).toContinuousMapOn (Icc (-1) 1) =
        ((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).toContinuousMapOn
          (Icc (-1) 1) := by
    change toContinuousMapOnAlgHom (Icc (-1) 1) (X ^ n) -
        toContinuousMapOnAlgHom (Icc (-1) 1) (truncatedChebyshevMonomial n k) = _
    rw [← map_sub]; rfl
  rw [hmap]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (monomialApproxBound_nonneg n k)).mpr fun x ↦ ?_
    have heval :
        (((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).toContinuousMapOn
            (Icc (-1) 1)) x =
          ∑ j ∈ Finset.Icc (k + 1) n, monomialChebyshevCoeff n j * (T ℝ j).eval x.1 := by
      change ((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).eval x.1 = _
      rw [X_pow_sub_truncatedChebyshevMonomial n k, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C]
    rw [Real.norm_eq_abs, heval]
    calc |∑ j ∈ Finset.Icc (k + 1) n, monomialChebyshevCoeff n j * (T ℝ j).eval x.1|
        ≤ ∑ j ∈ Finset.Icc (k + 1) n,
            |monomialChebyshevCoeff n j * (T ℝ j).eval x.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (k + 1) n, monomialChebyshevCoeff n j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (monomialChebyshevCoeff_nonneg n j)]
          refine mul_le_of_le_one_right (monomialChebyshevCoeff_nonneg n j) ?_
          rw [eval_T_eq_cos_mul_arccos x.2 j]
          exact Real.abs_cos_le_one _
      _ = monomialApproxBound n k :=
          sum_monomialChebyshevCoeff_Icc_eq_monomialApproxBound n k
  · have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hcoe := ContinuousMap.norm_coe_le_norm
      (((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).toContinuousMapOn
        (Icc (-1) 1)) ⟨1, h1⟩
    have heval1 :
        (((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).toContinuousMapOn
            (Icc (-1) 1)) ⟨1, h1⟩ =
          monomialApproxBound n k := by
      change ((X : ℝ[X]) ^ n - truncatedChebyshevMonomial n k).eval 1 = _
      rw [eval_sub, eval_pow, eval_X]
      exact eval_one_X_pow_sub_truncatedChebyshevMonomial n k
    rw [heval1, Real.norm_eq_abs, abs_of_nonneg (monomialApproxBound_nonneg n k)] at hcoe
    exact hcoe

/-! ### Optimality in the Special Case `k = n - 1` -/

/-- For `1 ≤ n`, `X ^ n - truncatedChebyshevMonomial n (n - 1) = C (2 ^ (1 - n)) * T ℝ n`. -/
theorem X_pow_sub_truncatedChebyshevMonomial_pred {n : ℕ} (hn : 1 ≤ n) :
    (X : ℝ[X]) ^ n - truncatedChebyshevMonomial n (n - 1) =
      C ((2 : ℝ) ^ (1 - (n : ℤ))) * T ℝ n := by
  rw [X_pow_sub_truncatedChebyshevMonomial, show n - 1 + 1 = n by omega,
    Finset.Icc_self, Finset.sum_singleton, monomialChebyshevCoeff_self]

/-- For `1 ≤ n`, the truncated Chebyshev approximation `φ_{n - 1}` coincides with the minimax
approximant `monomialMinimaxApprox n` (`q^*_{n - 1}`). -/
theorem truncatedChebyshevMonomial_pred_eq_minimax {n : ℕ} (hn : 1 ≤ n) :
    truncatedChebyshevMonomial n (n - 1) = monomialMinimaxApprox n := by
  have h1 := X_pow_sub_truncatedChebyshevMonomial_pred hn
  have h2 := monomialMinimaxApprox_eq hn
  linear_combination -h1 - h2

/-- For `1 ≤ n`, the truncated Chebyshev approximation `φ_{n - 1}` is the unique best uniform
degree-`(n - 1)` polynomial approximant `monomialBestApprox n (n - 1)`. -/
theorem truncatedChebyshevMonomial_pred_eq_bestApprox {n : ℕ} (hn : 1 ≤ n) :
    truncatedChebyshevMonomial n (n - 1) = monomialBestApprox n (n - 1) := by
  have hmem : truncatedChebyshevMonomial n (n - 1) ∈
      degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) :=
    truncatedChebyshevMonomial_mem_degreeLE n (n - 1)
  have hnorm :
      ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          (truncatedChebyshevMonomial n (n - 1)).toContinuousMapOn (Icc (-1) 1)‖ =
        monomialBestError n (n - 1) := by
    rw [norm_X_pow_sub_truncatedChebyshevMonomial, monomialApproxBound_pred_self hn,
      monomialBestError_def, bestUniformError_X_pow_pred hn]
  exact (eq_monomialBestApprox_iff n (n - 1)).mp ⟨hmem, hnorm⟩

/-! ### Newman--Rivlin Two-Sided Estimate (``) -/

private lemma sum_monomialChebyshevCoeff_fejer_le_bestError {n k A M : ℕ}
    (hM : 0 < M) (hAM : k + M ≤ A) {s : Finset ℕ} (hs : s ⊆ Finset.Icc (k + 1) n) :
    ∑ j ∈ s, (1 / 2 : ℝ) * max 0 (1 - |(j : ℝ) - A| / M) * monomialChebyshevCoeff n j ≤
      monomialBestError n k := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← norm_X_pow_sub_monomialBestApprox n k]
  let p := monomialBestApprox n k
  have hp : p ∈ degreeLE ℝ k := monomialBestApprox_mem_degreeLE n k
  let f : ℝ[X] := X ^ n
  let c : ℕ → ℝ := fun j ↦
    (if j = 0 then (1 / 2 : ℝ) else 1) * monomialChebyshevCoeff n j
  have hf : f = ∑ j ∈ Finset.range (n + 1), C (c j) * T ℝ j :=
    X_pow_eq_sum_monomialChebyshevCoeff n
  have hx_mem : ∀ u : AddCircle (1 : ℝ), (fourier (1 : ℤ) u).re ∈ Icc (-1 : ℝ) 1 := by
    intro u
    refine abs_le.mp ?_
    calc |(fourier (1 : ℤ) u).re|
        ≤ ‖fourier (1 : ℤ) u‖ := Complex.abs_re_le_norm _
      _ = 1 := Circle.norm_coe _
  have hnorm_bound :
      (∫ u : AddCircle (1 : ℝ),
          (((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u ∂AddCircle.haarAddCircle).re ≤
        ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
            p.toContinuousMapOn (Icc (-1) 1)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    have hint_fp : Integrable
        (fun u : AddCircle (1 : ℝ) ↦
          (((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u)
        AddCircle.haarAddCircle :=
      ((Complex.continuous_ofReal.comp ((f - p).continuous.comp
        (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous))).mul
        (continuous_fejerCosTest A M)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hnorm_le :
        ∀ u : AddCircle (1 : ℝ),
          ‖(((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
              fejerCosTest A M u‖ ≤
            ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
                p.toContinuousMapOn (Icc (-1) 1)‖ *
              ‖fejerCosTest A M u‖ := by
      intro u
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hpt :
          |(f - p).eval ((fourier (1 : ℤ) u).re)| =
            ‖((X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
                p.toContinuousMapOn (Icc (-1) 1))
              ⟨(fourier (1 : ℤ) u).re, hx_mem u⟩‖ := by
        rw [Real.norm_eq_abs]
        congr 1
        change (f - p).eval _ = (X ^ n : ℝ[X]).eval _ - p.eval _
        rw [eval_sub]
      rw [hpt]
      exact ContinuousMap.norm_coe_le_norm _ _
    have hint_bd : Integrable
        (fun u : AddCircle (1 : ℝ) ↦
          ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
              p.toContinuousMapOn (Icc (-1) 1)‖ *
            ‖fejerCosTest A M u‖)
        AddCircle.haarAddCircle :=
      ((continuous_const.mul (continuous_fejerCosTest A M).norm)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    calc ‖∫ u : AddCircle (1 : ℝ),
            (((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
              fejerCosTest A M u ∂AddCircle.haarAddCircle‖
        ≤ ∫ u : AddCircle (1 : ℝ),
            ‖(((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
              fejerCosTest A M u‖ ∂AddCircle.haarAddCircle :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u : AddCircle (1 : ℝ),
            ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
                p.toContinuousMapOn (Icc (-1) 1)‖ *
              ‖fejerCosTest A M u‖ ∂AddCircle.haarAddCircle :=
          MeasureTheory.integral_mono hint_fp.norm hint_bd hnorm_le
      _ = ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
              p.toContinuousMapOn (Icc (-1) 1)‖ *
            ∫ u : AddCircle (1 : ℝ), ‖fejerCosTest A M u‖ ∂AddCircle.haarAddCircle :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
              p.toContinuousMapOn (Icc (-1) 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left (integral_norm_fejerCosTest_le A hM) (norm_nonneg _)
      _ = ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
              p.toContinuousMapOn (Icc (-1) 1)‖ :=
          mul_one _
  have hint_f : Integrable
      (fun u : AddCircle (1 : ℝ) ↦
        ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) * fejerCosTest A M u)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (f.continuous.comp
      (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous))).mul
      (continuous_fejerCosTest A M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_p : Integrable
      (fun u : AddCircle (1 : ℝ) ↦
        ((p.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) * fejerCosTest A M u)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (p.continuous.comp
      (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous))).mul
      (continuous_fejerCosTest A M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit :
      ∫ u : AddCircle (1 : ℝ),
          (((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u ∂AddCircle.haarAddCircle =
        ∫ u : AddCircle (1 : ℝ),
          ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u ∂AddCircle.haarAddCircle := by
    have hsub_fn :
        (fun u : AddCircle (1 : ℝ) ↦
          (((f - p).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u) =
        (fun u : AddCircle (1 : ℝ) ↦
          ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) * fejerCosTest A M u -
          ((p.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) * fejerCosTest A M u) := by
      ext u; simp only [eval_sub, Complex.ofReal_sub]; ring
    rw [hsub_fn, MeasureTheory.integral_sub hint_f hint_p,
      integral_poly_mul_fejerCosTest_eq_zero hM hAM hp, sub_zero]
  have hf_eval :
      ∫ u : AddCircle (1 : ℝ),
          ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u ∂AddCircle.haarAddCircle =
        ∑ j ∈ Finset.range (n + 1),
          (c j : ℂ) *
            (((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2 : ℝ) : ℂ) := by
    have heq_f :
        (fun u : AddCircle (1 : ℝ) ↦
          ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u) =
        fun u : AddCircle (1 : ℝ) ↦
          ∑ j ∈ Finset.range (n + 1),
            (c j : ℂ) *
              ((((T ℝ j).eval
                  ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
                fejerCosTest A M u) := by
      ext u
      rw [hf, eval_finsetSum]
      simp_rw [eval_mul, eval_C]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]
      ring
    have hint_j : ∀ j ∈ Finset.range (n + 1), Integrable
        (fun u : AddCircle (1 : ℝ) ↦
          (c j : ℂ) *
            ((((T ℝ j).eval
                ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
              fejerCosTest A M u))
        AddCircle.haarAddCircle := fun j _ ↦
      ((continuous_const.mul ((Complex.continuous_ofReal.comp
        ((T ℝ j).continuous.comp
          (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous))).mul
        (continuous_fejerCosTest A M)))).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [heq_f, MeasureTheory.integral_finsetSum _ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_T_mul_fejerCosTest j A hM]
  have hre_f :
      (∫ u : AddCircle (1 : ℝ),
          ((f.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u ∂AddCircle.haarAddCircle).re =
        ∑ j ∈ Finset.Icc (k + 1) n,
          c j * ((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2) := by
    rw [hf_eval, Complex.re_sum]
    have hrange_split :
        Finset.range (n + 1) =
          Finset.filter (fun j ↦ j ≤ k) (Finset.range (n + 1)) ∪ Finset.Icc (k + 1) n := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.filter (fun j ↦ j ≤ k) (Finset.range (n + 1)))
        (Finset.Icc (k + 1) n) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_range] at hj1
      simp only [Finset.mem_Icc] at hj2
      omega
    rw [hrange_split, Finset.sum_union hdisj]
    have hlow0 :
        ∑ j ∈ Finset.filter (fun j ↦ j ≤ k) (Finset.range (n + 1)),
          ((c j : ℂ) *
            (((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2 : ℝ) :
              ℂ)).re = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hm1, hm2⟩ := max_sub_eq_zero_of_le hM (Finset.mem_filter.mp hj).2 hAM
      simp [hm1, hm2]
    rw [hlow0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsplit, hre_f] at hnorm_bound
  have hsub_le :
      ∑ j ∈ s, (1 / 2 : ℝ) * max 0 (1 - |(j : ℝ) - A| / M) * monomialChebyshevCoeff n j ≤
        ∑ j ∈ Finset.Icc (k + 1) n,
          c j * ((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2) := by
    calc ∑ j ∈ s, (1 / 2 : ℝ) * max 0 (1 - |(j : ℝ) - A| / M) *
            monomialChebyshevCoeff n j
        ≤ ∑ j ∈ s,
            c j * ((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_icc := hs hj
          have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj_icc; omega
          have hcj_eq : c j = monomialChebyshevCoeff n j := by simp [c, hj0]
          have hcj : 0 ≤ monomialChebyshevCoeff n j :=
            monomialChebyshevCoeff_nonneg n j
          have hmax_pos : 0 ≤ max (0 : ℝ) (1 - |(j : ℝ) + A| / M) := le_max_left _ _
          rw [hcj_eq]
          nlinarith
      _ ≤ ∑ j ∈ Finset.Icc (k + 1) n,
            c j * ((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ ↦ ?_
          have hcj : 0 ≤ c j := by
            dsimp only [c]
            refine mul_nonneg ?_ (monomialChebyshevCoeff_nonneg n j)
            split_ifs <;> norm_num
          have hm1 : 0 ≤ max (0 : ℝ) (1 - |(j : ℝ) - A| / M) := le_max_left _ _
          have hm2 : 0 ≤ max (0 : ℝ) (1 - |(j : ℝ) + A| / M) := le_max_left _ _
          positivity
  exact hsub_le.trans hnorm_bound

/-- **Newman--Rivlin lower bound** (``): for all `n, k : ℕ`,
`monomialApproxBound n k / (4 * Real.exp 1) ≤ monomialBestError n k`. -/
theorem div_four_mul_exp_one_le_monomialBestError (n k : ℕ) :
    monomialApproxBound n k / (4 * Real.exp 1) ≤ monomialBestError n k := by
  by_cases hnk : n ≤ k
  · rw [monomialApproxBound_of_le hnk, monomialBestError_of_le hnk, zero_div]
  push Not at hnk
  let l₀ : ℕ := (n + k) / 2 + 1
  let m₀ : ℕ := 2 * l₀ - n
  have hl₀_le : l₀ ≤ n := by omega
  have hm₀_ge : k + 1 ≤ m₀ := by omega
  have hm₀_sum : n + m₀ = 2 * l₀ := by omega
  let N : ℕ := n - l₀ + 1
  have hN_pos : 0 < N := by omega
  let a : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose (l₀ + r) : ℝ)
  have ha_pos : ∀ r < N, 0 < a r := fun r hr ↦ by
    refine mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have ha_zero : ∀ r ≥ N, a r = 0 := fun r hr ↦ by
    simp [a, Nat.choose_eq_zero_of_lt (by omega : n < l₀ + r)]
  have ha_lc : ∀ m, 1 ≤ m → a (m - 1) * a (m + 1) ≤ (a m) ^ 2 := fun m hm ↦ by
    dsimp only [a]
    have hch : n.choose (l₀ + m - 1) * n.choose (l₀ + m + 1) ≤ (n.choose (l₀ + m)) ^ 2 :=
      nat_choose_sq_ge (by omega)
    have hchR : (n.choose (l₀ + (m - 1)) : ℝ) * (n.choose (l₀ + (m + 1)) : ℝ) ≤
        (n.choose (l₀ + m) : ℝ) ^ 2 := by
      have hsub1 : l₀ + m - 1 = l₀ + (m - 1) := by omega
      have hadd1 : l₀ + m + 1 = l₀ + (m + 1) := by omega
      rw [hsub1, hadd1] at hch
      exact_mod_cast hch
    calc ((2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose (l₀ + (m - 1)) : ℝ)) *
            ((2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose (l₀ + (m + 1)) : ℝ))
        = ((2 : ℝ) ^ (1 - (n : ℤ))) ^ 2 *
            ((n.choose (l₀ + (m - 1)) : ℝ) * (n.choose (l₀ + (m + 1)) : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ (1 - (n : ℤ))) ^ 2 * (n.choose (l₀ + m) : ℝ) ^ 2 := by
          gcongr
      _ = ((2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose (l₀ + m) : ℝ)) ^ 2 := by ring
  obtain ⟨L, hLN, hL_exp⟩ := sum_range_log_concave_le hN_pos a ha_pos ha_zero ha_lc
  have hp_eq : monomialApproxBound n k = ∑ r ∈ Finset.range N, a r := by
    rw [monomialApproxBound_def, Finset.mul_sum]
    change ∑ j ∈ Finset.Icc l₀ n, (2 : ℝ) ^ (1 - (n : ℤ)) * (n.choose j : ℝ) =
      ∑ r ∈ Finset.range N, a r
    refine (Finset.sum_bij (fun r _ ↦ l₀ + r) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro r hr
      simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - l₀, Finset.mem_range.mpr (by omega), by omega⟩
  have hfejer_L : ((L : ℝ) + 1) / 4 * a L ≤ monomialBestError n k := by
    let M : ℕ := 2 * L + 1
    let A : ℕ := m₀ + 2 * L
    have hM_pos : 0 < M := by omega
    have hAM : k + M ≤ A := by omega
    let s : Finset ℕ := (Finset.range (L + 1)).image (fun r ↦ m₀ + 2 * r)
    have hs_sub : s ⊆ Finset.Icc (k + 1) n := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    have hs_inj : Set.InjOn (fun r ↦ m₀ + 2 * r) (Finset.range (L + 1) : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp only at h; omega
    have hfejer := sum_monomialChebyshevCoeff_fejer_le_bestError hM_pos hAM hs_sub
    have hsum_s :
        ∑ j ∈ s, (1 / 2 : ℝ) * max 0 (1 - |(j : ℝ) - A| / M) *
            monomialChebyshevCoeff n j =
          ∑ r ∈ Finset.range (L + 1),
            (1 / 2 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1)) * a r := by
      rw [Finset.sum_image hs_inj]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hrL : r ≤ L := Nat.lt_succ_iff.mp hr
      have hle_n : m₀ + 2 * r ≤ n := by omega
      have hev : Even (n - (m₀ + 2 * r)) := ⟨l₀ - m₀ - r, by omega⟩
      have hdiv : (n - (m₀ + 2 * r)) / 2 = l₀ - m₀ - r := by omega
      have hcoeff : monomialChebyshevCoeff n (m₀ + 2 * r) = a r := by
        rw [monomialChebyshevCoeff_of_even hle_n hev, hdiv]
        have hsymm : n.choose (l₀ - m₀ - r) = n.choose (l₀ + r) := by
          rw [← Nat.choose_symm (by omega : l₀ + r ≤ n)]
          congr 1
          omega
        rw [hsymm]
      have hmax : max 0 (1 - |((m₀ + 2 * r : ℕ) : ℝ) - (A : ℝ)| / (M : ℝ)) =
          (2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1) := by
        have hdiff_le : ((m₀ + 2 * r : ℕ) : ℝ) ≤ (A : ℝ) := by
          exact_mod_cast (by omega : m₀ + 2 * r ≤ A)
        rw [abs_of_nonpos (sub_nonpos.mpr hdiff_le), neg_sub]
        have hA_eq : (A : ℝ) - ((m₀ + 2 * r : ℕ) : ℝ) = 2 * (L : ℝ) - 2 * (r : ℝ) := by
          have : A - (m₀ + 2 * r) = 2 * L - 2 * r := by omega
          have h1 : ((m₀ + 2 * r : ℕ) : ℝ) ≤ (A : ℝ) := hdiff_le
          have h2 : (2 * (r : ℝ)) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ 2 * L)
          push_cast [A]
          ring
        have hM_eq : (M : ℝ) = 2 * (L : ℝ) + 1 := by push_cast [M]; ring
        rw [hA_eq, hM_eq]
        have h1sub : 1 - (2 * (L : ℝ) - 2 * (r : ℝ)) / (2 * (L : ℝ) + 1) =
            (2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1) := by
          have hden : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]
          ring
        rw [h1sub, max_eq_right (by positivity)]
      rw [hcoeff, hmax]
    have ha_antitone : ∀ r ∈ Finset.range (L + 1), a L ≤ a r := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      dsimp only [a]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast nat_choose_antitone (by omega) (by omega : l₀ + r ≤ l₀ + L)
    have hsum_tri :
        ∑ r ∈ Finset.range (L + 1), (2 * (r : ℝ) + 1) = ((L : ℝ) + 1) ^ 2 := by
      clear * -
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hlow_sum :
        ((L : ℝ) + 1) / 4 * a L ≤
          ∑ r ∈ Finset.range (L + 1),
            (1 / 2 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1)) * a r := by
      have haL_nn : 0 ≤ a L := (ha_pos L hLN).le
      calc ((L : ℝ) + 1) / 4 * a L
          = ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / (4 * (2 * (L : ℝ) + 1)) * a L := by
            have hden : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hden]
        _ ≤ ((L : ℝ) + 1) ^ 2 / (2 * (2 * (L : ℝ) + 1)) * a L := by
            refine mul_le_mul_of_nonneg_right ?_ haL_nn
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = (∑ r ∈ Finset.range (L + 1),
              (1 / 2 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1))) * a L := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_tri]
            have hden : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hden]
        _ = ∑ r ∈ Finset.range (L + 1),
              (1 / 2 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1)) * a L :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ r ∈ Finset.range (L + 1),
              (1 / 2 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (L : ℝ) + 1)) * a r := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            exact mul_le_mul_of_nonneg_left (ha_antitone r hr) (by positivity)
    exact (hlow_sum.trans hsum_s.symm.le).trans hfejer
  have hcomb : monomialApproxBound n k ≤ 4 * Real.exp 1 * monomialBestError n k := by
    calc monomialApproxBound n k
        = ∑ r ∈ Finset.range N, a r := hp_eq
      _ ≤ Real.exp 1 * (((L : ℝ) + 1) * a L) := hL_exp
      _ = 4 * Real.exp 1 * (((L : ℝ) + 1) / 4 * a L) := by ring
      _ ≤ 4 * Real.exp 1 * monomialBestError n k :=
          mul_le_mul_of_nonneg_left hfejer_L (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Newman--Rivlin upper bound** (``): for all `n, k : ℕ`,
`monomialBestError n k ≤ monomialApproxBound n k`. -/
theorem monomialBestError_le_monomialApproxBound (n k : ℕ) :
    monomialBestError n k ≤ monomialApproxBound n k := by
  rw [monomialBestError_def, ← norm_X_pow_sub_truncatedChebyshevMonomial n k]
  exact bestUniformError_le_of_mem_degreeLE _
    (truncatedChebyshevMonomial_mem_degreeLE n k)

/-- **Newman--Rivlin two-sided inequality** (``): for all `n, k : ℕ`,
`p_{n,k} / (4e) ≤ E_{n,k} ≤ p_{n,k}`. -/
theorem monomialBestError_bounds (n k : ℕ) :
    monomialApproxBound n k / (4 * Real.exp 1) ≤ monomialBestError n k ∧
      monomialBestError n k ≤ monomialApproxBound n k :=
  ⟨div_four_mul_exp_one_le_monomialBestError n k,
    monomialBestError_le_monomialApproxBound n k⟩

/-- **Newman--Rivlin two-sided inequality** expressed directly in terms of the unique best
approximant `monomialBestApprox n k` (`π_k^*`). -/
theorem norm_X_pow_sub_monomialBestApprox_bounds (n k : ℕ) :
    monomialApproxBound n k / (4 * Real.exp 1) ≤
        ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
            (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ ∧
      ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ ≤
        monomialApproxBound n k := by
  rw [norm_X_pow_sub_monomialBestApprox]
  exact monomialBestError_bounds n k

/-- **Tolerance corollary for `π_k^*`** (Section 1): if `1 ≤ n`, `0 < ε`, and
`√(2 n log (2 / ε)) ≤ k`, then `‖x^n - π_k^*(x)‖_∞ ≤ ε`. -/
theorem norm_X_pow_sub_monomialBestApprox_le_of_sqrt_le {n k : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hk : Real.sqrt (2 * (n : ℝ) * Real.log (2 / ε)) ≤ (k : ℝ)) :
    ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
        (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ ≤ ε :=
  (norm_X_pow_sub_monomialBestApprox_bounds n k).2.trans
    (monomialApproxBound_le_of_sqrt_le hn hε hk)

/-- **Near-optimality of the truncated Chebyshev approximation** (Section 3): for all `n, k : ℕ`,
the error `‖x^n - φ_k‖_∞` is within a factor of `4e` of the optimal error `‖x^n - π_k^*‖_∞`:
`‖x^n - φ_k‖_∞ / (4e) ≤ ‖x^n - π_k^*‖_∞ ≤ ‖x^n - φ_k‖_∞`. -/
theorem truncatedChebyshevMonomial_suboptimality (n k : ℕ) :
    ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          (truncatedChebyshevMonomial n k).toContinuousMapOn (Icc (-1) 1)‖ /
        (4 * Real.exp 1) ≤
        ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
            (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ ∧
      ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
          (monomialBestApprox n k).toContinuousMapOn (Icc (-1) 1)‖ ≤
        ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
            (truncatedChebyshevMonomial n k).toContinuousMapOn (Icc (-1) 1)‖ := by
  rw [norm_X_pow_sub_truncatedChebyshevMonomial]
  exact norm_X_pow_sub_monomialBestApprox_bounds n k

/-- **Tolerance corollary for `φ_k`**: if `1 ≤ n`, `0 < ε`, and `√(2 n log (2 / ε)) ≤ k`, then
`‖x^n - φ_k(x)‖_∞ ≤ ε`. -/
theorem norm_X_pow_sub_truncatedChebyshevMonomial_le_of_sqrt_le {n k : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hk : Real.sqrt (2 * (n : ℝ) * Real.log (2 / ε)) ≤ (k : ℝ)) :
    ‖(X ^ n : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
        (truncatedChebyshevMonomial n k).toContinuousMapOn (Icc (-1) 1)‖ ≤ ε :=
  (norm_X_pow_sub_truncatedChebyshevMonomial n k).symm ▸
    monomialApproxBound_le_of_sqrt_le hn hε hk

end Papers.arxiv_2101_06818
