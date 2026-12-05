module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "A matrix with sums of
   Catalan numbers -- LU-decomposition and determinant", arXiv:2104.03921,
   https://arxiv.org/abs/2104.03921. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring

/-!
# Definitions for the Catalan-Sum Matrix and Its LU Factors

This module defines the Catalan-sum matrices, the polynomial families `g` and `F`, and the
explicit lower and upper triangular matrices `L` and `U` introduced in `arXiv:2104.03921`.

## Main declarations

* `catalanSumMatrix`: the `n × n` matrix with `(i, j)` entry `C_{t+i+j} + C_{t+i+j+1}`.
* `catalanParamMatrix`: the `n × n` parametrized matrix with `(i, j)` entry
  `C_{i+j} + x * C_{i+j+1}` (corresponding to `t = 0` with parameter `x`).
* `fibRecipPoly`, `fibRecipVal`: the reciprocal Fibonacci polynomial
  `∑ r ≤ ⌊m / 2⌋, choose (m - r) r * x^r`.
* `gPoly`, `gVal`: the diagonal polynomial `g(k) = ∑ r ≤ k, choose (2k - r) r * x^r`.
* `FCoeffInt`, `FPoly`, `FVal`: the explicit entry numerator function `F(k, i)` for `k, i ≥ 1`.
* `LMatrix`, `UMatrix`: the explicit lower and upper triangular matrices `L[i, k] = F(k, i) / g(k)`
  and `U[k, j] = F(k, j) / g(k - 1)` in 0-based `Fin n` indexing (`(i.1 + 1, j.1 + 1)`).
* `xOfU`: the auxiliary rational parameterization `x = -u / (1 + u)^2`.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 1 (shifted matrix,
  parametrized matrix, Theorem defining `F(k, i)`, `g(k)`, `L[i, k]`, `U[k, j]`) and Section 2
  (auxiliary substitution `x = -u / (1 + u)^2` and automatic vanishing of `L[i, k]` for `i < k`
  and `U[k, j]` for `k > j`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset Polynomial

section Matrices

/-- The `n × n` matrix whose `(i, j)` entry (0-indexed) is the sum `C_{t+i+j} + C_{t+i+j+1}` of
two consecutive Catalan numbers. -/
def catalanSumMatrix (t n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ catalan (t + i.1 + j.1) + catalan (t + i.1 + j.1 + 1)

theorem catalanSumMatrix_def (t n : ℕ) :
    catalanSumMatrix t n =
      Matrix.of fun i j ↦ catalan (t + i.1 + j.1) + catalan (t + i.1 + j.1 + 1) := by
  rfl

@[simp]
theorem catalanSumMatrix_apply (t n : ℕ) (i j : Fin n) :
    catalanSumMatrix t n i j = catalan (t + i.1 + j.1) + catalan (t + i.1 + j.1 + 1) := by
  rfl

/-- The `n × n` parametrized Catalan-sum matrix over a semiring `R`, with `(i, j)` entry
`C_{i+j} + x * C_{i+j+1}` in 0-based `Fin n` indexing. -/
def catalanParamMatrix {R : Type*} [Semiring R] (n : ℕ) (x : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (catalan (i.1 + j.1) : R) + x * (catalan (i.1 + j.1 + 1) : R)

theorem catalanParamMatrix_def {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    catalanParamMatrix n x =
      Matrix.of fun i j ↦ (catalan (i.1 + j.1) : R) + x * (catalan (i.1 + j.1 + 1) : R) := by
  rfl

@[simp]
theorem catalanParamMatrix_apply {R : Type*} [Semiring R] (n : ℕ) (x : R) (i j : Fin n) :
    catalanParamMatrix n x i j = (catalan (i.1 + j.1) : R) + x * (catalan (i.1 + j.1 + 1) : R) := by
  rfl

/-- At `t = 0`, casting `catalanSumMatrix 0 n` entrywise to any semiring `R` recovers
`catalanParamMatrix n 1`. -/
theorem catalanSumMatrix_zero_map_eq_catalanParamMatrix_one {R : Type*} [Semiring R] (n : ℕ) :
    (catalanSumMatrix 0 n).map (Nat.cast : ℕ → R) = catalanParamMatrix n (1 : R) := by
  ext i j
  simp

end Matrices

section Polynomials

/-- The reciprocal Fibonacci polynomial `h_m(X) = ∑ r ≤ ⌊m / 2⌋, choose (m - r) r * X^r` in
`ℚ[X]`. -/
noncomputable def fibRecipPoly (m : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (m / 2 + 1), C (((m - r).choose r : ℕ) : ℚ) * X ^ r

theorem fibRecipPoly_def (m : ℕ) :
    fibRecipPoly m = ∑ r ∈ Finset.range (m / 2 + 1), C (((m - r).choose r : ℕ) : ℚ) * X ^ r := by
  rfl

/-- Evaluation of the reciprocal Fibonacci sum `∑ r ≤ ⌊m / 2⌋, choose (m - r) r * x^r` in any
semiring `R`. -/
def fibRecipVal {R : Type*} [Semiring R] (m : ℕ) (x : R) : R :=
  ∑ r ∈ Finset.range (m / 2 + 1), ((m - r).choose r : R) * x ^ r

theorem fibRecipVal_def {R : Type*} [Semiring R] (m : ℕ) (x : R) :
    fibRecipVal m x = ∑ r ∈ Finset.range (m / 2 + 1), ((m - r).choose r : R) * x ^ r := by
  rfl

@[simp]
theorem fibRecipVal_zero {R : Type*} [Semiring R] (x : R) : fibRecipVal 0 x = 1 := by
  simp [fibRecipVal]

@[simp]
theorem fibRecipVal_one {R : Type*} [Semiring R] (x : R) : fibRecipVal 1 x = 1 := by
  simp [fibRecipVal]

theorem fibRecipVal_aeval {R : Type*} [CommSemiring R] [Algebra ℚ R] (m : ℕ) (x : R) :
    aeval x (fibRecipPoly m) = fibRecipVal m x := by
  simp [fibRecipPoly, fibRecipVal, map_sum]

theorem fibRecipVal_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) (x : R) :
    f (fibRecipVal m x) = fibRecipVal m (f x) := by
  simp [fibRecipVal, map_sum]

/-- The polynomial `g(k) = ∑_{0 ≤ r ≤ k} choose (2k - r) r * X^r` in `ℚ[X]`. -/
noncomputable def gPoly (k : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (k + 1), C (((2 * k - r).choose r : ℕ) : ℚ) * X ^ r

theorem gPoly_def (k : ℕ) :
    gPoly k = ∑ r ∈ Finset.range (k + 1), C (((2 * k - r).choose r : ℕ) : ℚ) * X ^ r := by
  rfl

/-- The diagonal function `g(k) = ∑_{0 ≤ r ≤ k} choose (2k - r) r * x^r` in any semiring `R`. -/
def gVal {R : Type*} [Semiring R] (k : ℕ) (x : R) : R :=
  ∑ r ∈ Finset.range (k + 1), ((2 * k - r).choose r : R) * x ^ r

theorem gVal_def {R : Type*} [Semiring R] (k : ℕ) (x : R) :
    gVal k x = ∑ r ∈ Finset.range (k + 1), ((2 * k - r).choose r : R) * x ^ r := by
  rfl

theorem gPoly_eq_fibRecipPoly (k : ℕ) : gPoly k = fibRecipPoly (2 * k) := by
  simp [gPoly, fibRecipPoly]

theorem gVal_eq_fibRecipVal {R : Type*} [Semiring R] (k : ℕ) (x : R) :
    gVal k x = fibRecipVal (2 * k) x := by
  simp [gVal, fibRecipVal]

theorem gVal_aeval {R : Type*} [CommSemiring R] [Algebra ℚ R] (k : ℕ) (x : R) :
    aeval x (gPoly k) = gVal k x := by
  rw [gPoly_eq_fibRecipPoly, gVal_eq_fibRecipVal, fibRecipVal_aeval]

theorem gVal_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) (x : R) :
    f (gVal k x) = gVal k (f x) := by
  simp [gVal, map_sum]

@[simp]
theorem gVal_zero {R : Type*} [Semiring R] (x : R) : gVal 0 x = 1 := by
  simp [gVal]

theorem gVal_one {R : Type*} [Semiring R] (x : R) : gVal 1 x = 1 + x := by
  simp [gVal, Finset.sum_range_succ]

theorem gVal_two {R : Type*} [CommSemiring R] (x : R) :
    gVal 2 x = 1 + 3 * x + x ^ 2 := by
  simp [gVal, Finset.sum_range_succ]

/-- For non-negative `x` in an ordered semiring, `gVal k x ≥ 1` and hence `gVal k x ≠ 0`. -/
theorem one_le_gVal_of_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (k : ℕ) {x : R} (hx : 0 ≤ x) : (1 : R) ≤ gVal k x := by
  rw [gVal_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  refine le_add_of_nonneg_of_le ?_ le_rfl
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

theorem gVal_ne_zero_of_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (k : ℕ) {x : R} (hx : 0 ≤ x) : gVal k x ≠ 0 := by
  have h : (0 : R) < gVal k x := lt_of_lt_of_le zero_lt_one (one_le_gVal_of_nonneg k hx)
  exact h.ne'

/-- Integer linear combination `r*i + 2*i*k^2 - i*k - 2*r*k^2 + 2*k^3 - k^2` appearing in
the `r`-th term of `F(k, i)`. -/
def FCoeffInt (k i r : ℕ) : ℤ :=
  (r : ℤ) * i + 2 * i * k ^ 2 - i * k - 2 * r * k ^ 2 + 2 * k ^ 3 - k ^ 2

theorem FCoeffInt_def (k i r : ℕ) :
    FCoeffInt k i r =
      (r : ℤ) * i + 2 * i * k ^ 2 - i * k - 2 * r * k ^ 2 + 2 * k ^ 3 - k ^ 2 := by
  rfl

/-- The polynomial `F(k, i)` in `ℚ[X]` for `k, i ≥ 1`, taking `choose (2i) (i - k) = 0` when
`i < k`. -/
noncomputable def FPoly (k i : ℕ) : ℚ[X] :=
  if k ≤ i then
    C ((((2 * i).choose (i - k) : ℕ) : ℚ) / ((i : ℚ) * (2 * (i : ℚ) - 1))) *
      ∑ r ∈ Finset.range (k + 1),
        C ((((2 * k - r).choose r : ℕ) : ℚ) * (FCoeffInt k i r : ℚ) /
          (2 * (k : ℚ) - r)) * X ^ r
  else 0

theorem FPoly_def (k i : ℕ) :
    FPoly k i =
      if k ≤ i then
        C ((((2 * i).choose (i - k) : ℕ) : ℚ) / ((i : ℚ) * (2 * (i : ℚ) - 1))) *
          ∑ r ∈ Finset.range (k + 1),
            C ((((2 * k - r).choose r : ℕ) : ℚ) * (FCoeffInt k i r : ℚ) /
              (2 * (k : ℚ) - r)) * X ^ r
      else 0 := by
  rfl

/-- The entry numerator `F(k, i)` evaluated at `x` in any field `K`, vanishing automatically when
`i < k` since the binomial coefficient `choose (2i) (i - k)` is `0` for `i - k < 0`. -/
def FVal {K : Type*} [Field K] (k i : ℕ) (x : K) : K :=
  (if k ≤ i then ((2 * i).choose (i - k) : K) else 0) / ((i : K) * (2 * (i : K) - 1)) *
    ∑ r ∈ Finset.range (k + 1),
      ((2 * k - r).choose r : K) / (2 * (k : K) - r) * (FCoeffInt k i r : K) * x ^ r

theorem FVal_def {K : Type*} [Field K] (k i : ℕ) (x : K) :
    FVal k i x =
      (if k ≤ i then ((2 * i).choose (i - k) : K) else 0) / ((i : K) * (2 * (i : K) - 1)) *
        ∑ r ∈ Finset.range (k + 1),
          ((2 * k - r).choose r : K) / (2 * (k : K) - r) * (FCoeffInt k i r : K) * x ^ r := by
  rfl

theorem FVal_eq_zero_of_lt {K : Type*} [Field K] {k i : ℕ} (h : i < k) (x : K) :
    FVal k i x = 0 := by
  simp [FVal, Nat.not_le_of_gt h]

theorem FPoly_eq_zero_of_lt {k i : ℕ} (h : i < k) : FPoly k i = 0 := by
  simp [FPoly, Nat.not_le_of_gt h]

theorem FVal_aeval {K : Type*} [Field K] [Algebra ℚ K] (k i : ℕ) (x : K) :
    aeval x (FPoly k i) = FVal k i x := by
  by_cases hki : k ≤ i
  · simp only [FPoly, FVal, hki, ↓reduceIte, map_mul, aeval_C, map_sum, map_pow, aeval_X,
      map_div₀, map_natCast, map_intCast, map_sub, map_ofNat, map_one]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  · simp [FPoly, FVal, hki]

end Polynomials

section LUFactors

/-- The explicit lower factor `L[i, k] = F(k, i) / g(k)` (in 0-based `Fin n` indexing). -/
def LMatrix {K : Type*} [Field K] (n : ℕ) (x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i k ↦ FVal (k.1 + 1) (i.1 + 1) x / gVal (k.1 + 1) x

theorem LMatrix_def {K : Type*} [Field K] (n : ℕ) (x : K) :
    LMatrix n x = Matrix.of fun i k ↦ FVal (k.1 + 1) (i.1 + 1) x / gVal (k.1 + 1) x := by
  rfl

@[simp]
theorem LMatrix_apply {K : Type*} [Field K] (n : ℕ) (x : K) (i k : Fin n) :
    LMatrix n x i k = FVal (k.1 + 1) (i.1 + 1) x / gVal (k.1 + 1) x := by
  rfl

/-- The explicit upper factor `U[k, j] = F(k, j) / g(k - 1)` (in 0-based `Fin n` indexing). -/
def UMatrix {K : Type*} [Field K] (n : ℕ) (x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j ↦ FVal (k.1 + 1) (j.1 + 1) x / gVal k.1 x

theorem UMatrix_def {K : Type*} [Field K] (n : ℕ) (x : K) :
    UMatrix n x = Matrix.of fun k j ↦ FVal (k.1 + 1) (j.1 + 1) x / gVal k.1 x := by
  rfl

@[simp]
theorem UMatrix_apply {K : Type*} [Field K] (n : ℕ) (x : K) (k j : Fin n) :
    UMatrix n x k j = FVal (k.1 + 1) (j.1 + 1) x / gVal k.1 x := by
  rfl

theorem LMatrix_eq_zero_of_lt {K : Type*} [Field K] (n : ℕ) (x : K) {i k : Fin n} (hik : i < k) :
    LMatrix n x i k = 0 := by
  rw [LMatrix_apply, FVal_eq_zero_of_lt (Nat.succ_lt_succ hik), zero_div]

theorem LMatrix_isLowerTriangular {K : Type*} [Field K] (n : ℕ) (x : K) :
    (LMatrix n x).IsLowerTriangular := fun _ _ hik ↦
  LMatrix_eq_zero_of_lt n x (OrderDual.toDual_lt_toDual.mp hik)

theorem UMatrix_eq_zero_of_lt {K : Type*} [Field K] (n : ℕ) (x : K) {k j : Fin n} (hjk : j < k) :
    UMatrix n x k j = 0 := by
  rw [UMatrix_apply, FVal_eq_zero_of_lt (Nat.succ_lt_succ hjk), zero_div]

theorem UMatrix_isUpperTriangular {K : Type*} [Field K] (n : ℕ) (x : K) :
    (UMatrix n x).IsUpperTriangular := fun _ _ hjk ↦
  UMatrix_eq_zero_of_lt n x hjk

/-- Entrywise expansion of `(LMatrix n x * UMatrix n x) i j` as a truncated sum up to
`min i.1 j.1`. -/
theorem LMatrix_mul_UMatrix_apply {K : Type*} [Field K] (n : ℕ) (x : K) (i j : Fin n) :
    (LMatrix n x * UMatrix n x) i j =
      ∑ k ∈ Finset.range (min i.1 j.1 + 1),
        (FVal (k + 1) (i.1 + 1) x * FVal (k + 1) (j.1 + 1) x) /
          (gVal (k + 1) x * gVal k x) := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ k : Fin n, LMatrix n x i k * UMatrix n x k j) =
        ∑ k : Fin n,
          if k.1 < min i.1 j.1 + 1 then
            (FVal (k.1 + 1) (i.1 + 1) x * FVal (k.1 + 1) (j.1 + 1) x) /
              (gVal (k.1 + 1) x * gVal k.1 x)
          else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [LMatrix_apply, UMatrix_apply]
      ring
    · have hlt : i.1 < k.1 ∨ j.1 < k.1 := by lia
      rcases hlt with hik | hjk
      · rw [LMatrix_eq_zero_of_lt n x hik, zero_mul]
      · rw [UMatrix_eq_zero_of_lt n x hjk, mul_zero]
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext h) ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr hk
  · intro m hm
    have hm' := Finset.mem_range.mp hm
    have hmn : m < n :=
      lt_of_lt_of_le hm' (Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) i.isLt))
    refine ⟨⟨m, hmn⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm'
  · intro k _
    rfl

end LUFactors

section AuxiliaryVar

/-- The auxiliary rational parameterization `x = -u / (1 + u)^2`. -/
def xOfU {K : Type*} [Field K] (u : K) : K :=
  -u / (1 + u) ^ 2

theorem xOfU_def {K : Type*} [Field K] (u : K) : xOfU u = -u / (1 + u) ^ 2 := by
  rfl

@[simp]
theorem xOfU_zero {K : Type*} [Field K] : xOfU (0 : K) = 0 := by
  simp [xOfU]

end AuxiliaryVar

end Papers.arxiv_2104_03921
