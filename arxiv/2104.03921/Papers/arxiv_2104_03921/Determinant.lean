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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2104_03921.LUDecomposition

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant of the Catalan-Sum Matrix and Fibonacci Specialization

This module derives the determinant `det(M(x)) = g(n, x)` from the LU-decomposition proved in
`LUDecomposition.lean`, lifts the determinant identity unconditionally to every commutative ring,
and evaluates the `x = 1` specialization via the golden-ratio substitution `u = -φ^2` and Binet's
formula to confirm `det(M_{t=0, n}) = F_{2n + 1}` (Section 3 of `arXiv:2104.03921`). All results
are proved under standard Lean axioms.

## Main declarations

* `prod_UMatrix_diag`, `det_LMatrix`, `det_UMatrix`: telescoping product
  `∏ k : Fin n, U[k, k] = g(n) / g(0) = g(n)` and determinants of `L` and `U`.
* `det_catalanParamMatrix_of_field`: `det (catalanParamMatrix n x) = gVal n x` via `L * U = M(x)`.
* `det_catalanParamMatrix`: unconditional identity `(catalanParamMatrix n x).det = gVal n x` over
  any commutative ring `R`.
* `xOfU_neg_goldenRatio_sq`, `gVal_one_real_eq_goldenRatio`,
  `gVal_one_real_eq_goldenRatio_simplified`, `gVal_one_real_eq_binet`, `gVal_one_real_eq_fib`,
  `gVal_one_eq_fib`: the `x = 1` specialization `u = -(3 + √5) / 2 = -φ^2` and Fibonacci identity
  `g(n, 1) = F_{2n + 1}`.
* `det_catalanParamMatrix_one`, `det_catalanSumMatrix_zero`: the determinant
  `det (catalanSumMatrix 0 n) = F_{2n + 1}` over any commutative ring.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 3 (main diagonal product
  `∏_{k=1}^n U[k, k] = g(n) / g(0) = g(n)`, `x = 1` specialization `u = -α^2`, golden-ratio
  simplification, and `det = F_{2n + 1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset Polynomial

section DeterminantFromLU

/-- Telescoping product of the diagonal entries of `UMatrix n x`:
`∏ k : Fin n, U[k, k] = g(n, x) / g(0, x) = g(n, x)`. -/
theorem prod_UMatrix_diag {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K)
    (hg : ∀ k : Fin n, gVal k.1 x ≠ 0) :
    ∏ k : Fin n, UMatrix n x k k = gVal n x := by
  have hdiag : ∏ k : Fin n, UMatrix n x k k = ∏ k : Fin n, (gVal (k.1 + 1) x / gVal k.1 x) :=
    Finset.prod_congr rfl fun k _ ↦ UMatrix_diag n x k
  rw [hdiag, Fin.prod_univ_eq_prod_range (fun k ↦ gVal (k + 1) x / gVal k x)]
  clear hdiag
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih fun k ↦ hg ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩]
    have hgm : gVal m x ≠ 0 := hg ⟨m, Nat.lt_succ_self m⟩
    exact mul_div_cancel₀ _ hgm

/-- The unit lower triangular factor `LMatrix n x` has determinant `1`. -/
theorem det_LMatrix {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K)
    (hg : ∀ k : Fin n, gVal (k.1 + 1) x ≠ 0) :
    (LMatrix n x).det = 1 :=
  (LMatrix_blockUnitriangular n x hg).det_eq_one

/-- The upper triangular factor `UMatrix n x` has determinant `gVal n x`. -/
theorem det_UMatrix {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K)
    (hg : ∀ k : Fin n, gVal k.1 x ≠ 0) :
    (UMatrix n x).det = gVal n x := by
  rw [Matrix.det_of_isUpperTriangular (UMatrix_isUpperTriangular n x), prod_UMatrix_diag n x hg]

/-- Determinant of `catalanParamMatrix n x` derived directly from its LU-decomposition over a
characteristic-zero field whenever `g(1, x), …, g(n, x)` are nonzero. -/
theorem det_catalanParamMatrix_of_field {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K)
    (hg : ∀ k : Fin n, gVal (k.1 + 1) x ≠ 0) :
    (catalanParamMatrix n x).det = gVal n x := by
  have hg_prev : ∀ k : Fin n, gVal k.1 x ≠ 0 := by
    intro k
    cases h : k.1 with
    | zero => simp
    | succ m =>
      have hm : m < n := by
        have hk := k.isLt
        omega
      exact hg ⟨m, hm⟩
  rw [← LMatrix_mul_UMatrix_eq_catalanParamMatrix n x hg, Matrix.det_mul,
    det_LMatrix n x hg, det_UMatrix n x hg_prev, one_mul]

private theorem catalanParamMatrix_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (x : R) :
    (catalanParamMatrix n x).map f = catalanParamMatrix n (f x) := by
  ext i j
  simp [catalanParamMatrix_apply]

private theorem det_catalanParamMatrix_ratPoly (n : ℕ) :
    (catalanParamMatrix n (X : ℚ[X])).det = gVal n (X : ℚ[X]) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  refine hinf.mono ?_
  rintro x ⟨m, rfl⟩
  change Polynomial.eval (m : ℚ) (catalanParamMatrix n (X : ℚ[X])).det =
    Polynomial.eval (m : ℚ) (gVal n (X : ℚ[X]))
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, gVal_map]
  have hmap : (Polynomial.evalRingHom (m : ℚ)).mapMatrix (catalanParamMatrix n (X : ℚ[X])) =
      catalanParamMatrix n (m : ℚ) := by
    change (catalanParamMatrix n (X : ℚ[X])).map (Polynomial.evalRingHom (m : ℚ)) = _
    rw [catalanParamMatrix_map]
    simp
  rw [hmap]
  have hX : Polynomial.evalRingHom (m : ℚ) (X : ℚ[X]) = (m : ℚ) := by simp
  rw [hX]
  exact det_catalanParamMatrix_of_field n (m : ℚ)
    fun k ↦ gVal_ne_zero_of_nonneg (k.1 + 1) (Nat.cast_nonneg m)

private theorem det_catalanParamMatrix_intPoly (n : ℕ) :
    (catalanParamMatrix n (X : ℤ[X])).det = gVal n (X : ℤ[X]) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change Polynomial.mapRingHom (Int.castRingHom ℚ) (catalanParamMatrix n (X : ℤ[X])).det =
    Polynomial.mapRingHom (Int.castRingHom ℚ) (gVal n (X : ℤ[X]))
  rw [RingHom.map_det, gVal_map]
  have hmap : (Polynomial.mapRingHom (Int.castRingHom ℚ)).mapMatrix
      (catalanParamMatrix n (X : ℤ[X])) = catalanParamMatrix n (X : ℚ[X]) := by
    change (catalanParamMatrix n (X : ℤ[X])).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = _
    rw [catalanParamMatrix_map]
    simp
  rw [hmap]
  have hX : Polynomial.mapRingHom (Int.castRingHom ℚ) (X : ℤ[X]) = (X : ℚ[X]) := by simp
  rw [hX]
  exact det_catalanParamMatrix_ratPoly n

/-- Unconditional determinant formula `(catalanParamMatrix n x).det = gVal n x` valid over every
commutative ring `R` and every parameter `x : R`. -/
theorem det_catalanParamMatrix {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (catalanParamMatrix n x).det = gVal n x := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) x)
    (det_catalanParamMatrix_intPoly n)
  rw [RingHom.map_det, gVal_map] at h
  have hmap : (Polynomial.eval₂RingHom (Int.castRingHom R) x).mapMatrix
      (catalanParamMatrix n (X : ℤ[X])) = catalanParamMatrix n x := by
    change (catalanParamMatrix n (X : ℤ[X])).map
      (Polynomial.eval₂RingHom (Int.castRingHom R) x) = _
    rw [catalanParamMatrix_map]
    simp
  have hX : Polynomial.eval₂RingHom (Int.castRingHom R) x (X : ℤ[X]) = x := by simp
  rw [hmap, hX] at h
  exact h

end DeterminantFromLU

section GoldenRatioAndFibonacci

/-- The specialization `u = -φ^2 = -(3 + √5) / 2` maps under `xOfU` to `x = 1`. -/
theorem xOfU_neg_goldenRatio_sq : xOfU (-Real.goldenRatio ^ 2) = 1 := by
  rw [xOfU_def]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1 : 1 + -Real.goldenRatio ^ 2 = -Real.goldenRatio := by linarith
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  rw [h1]
  field_simp [hne]

/-- Explicit golden-ratio form of `g(n, 1)` obtained by setting `u = -φ^2` in `gVal_xOfU`:
`g(n, 1) = (1 + φ^(4n + 2)) / ((1 - φ^2)^(2n) * (1 + φ^2))`. -/
theorem gVal_one_real_eq_goldenRatio (n : ℕ) :
    gVal n (1 : ℝ) =
      (1 + Real.goldenRatio ^ (4 * n + 2)) /
        ((1 - Real.goldenRatio ^ 2) ^ (2 * n) * (1 + Real.goldenRatio ^ 2)) := by
  have hu1 : 1 - (-Real.goldenRatio ^ 2) ≠ 0 := by
    have hnn : 0 ≤ Real.goldenRatio ^ 2 := sq_nonneg _
    linarith
  have hu2 : 1 + (-Real.goldenRatio ^ 2) ≠ 0 := by
    have hsq := Real.goldenRatio_sq
    have hpos := Real.goldenRatio_pos
    linarith
  conv_lhs => rw [← xOfU_neg_goldenRatio_sq]
  rw [gVal_xOfU n hu1 hu2]
  have hpow : (-Real.goldenRatio ^ 2) ^ (2 * n + 1) = -Real.goldenRatio ^ (4 * n + 2) := by
    rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, ← pow_mul]
    ring_nf
  rw [hpow]
  ring

/-- Simplification of the denominator `(1 - φ^2)^(2n) * (1 + φ^2) = φ^(2n) * √5 * φ`. -/
theorem gVal_one_real_eq_goldenRatio_simplified (n : ℕ) :
    (1 + Real.goldenRatio ^ (4 * n + 2)) /
        ((1 - Real.goldenRatio ^ 2) ^ (2 * n) * (1 + Real.goldenRatio ^ 2)) =
      (1 + Real.goldenRatio ^ (4 * n + 2)) /
        (Real.goldenRatio ^ (2 * n) * Real.sqrt 5 * Real.goldenRatio) := by
  have h1 : 1 - Real.goldenRatio ^ 2 = -Real.goldenRatio := by
    linarith [Real.goldenRatio_sq]
  have h2 : (1 - Real.goldenRatio ^ 2) ^ (2 * n) = Real.goldenRatio ^ (2 * n) := by
    rw [h1, neg_pow, Even.neg_one_pow ⟨n, by omega⟩, one_mul]
  have h3 : 1 + Real.goldenRatio ^ 2 = Real.sqrt 5 * Real.goldenRatio := by
    have hsub : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 :=
      Real.goldenRatio_sub_goldenConj
    have hmul : Real.goldenRatio * Real.goldenConj = -1 :=
      Real.goldenRatio_mul_goldenConj
    nlinarith
  rw [h2, h3]
  ring

/-- Reduction of the golden-ratio expression for `g(n, 1)` to Binet's formula
`(φ^(2n + 1) - ψ^(2n + 1)) / √5`. -/
theorem gVal_one_real_eq_binet (n : ℕ) :
    (1 + Real.goldenRatio ^ (4 * n + 2)) /
        (Real.goldenRatio ^ (2 * n) * Real.sqrt 5 * Real.goldenRatio) =
      (Real.goldenRatio ^ (2 * n + 1) - Real.goldenConj ^ (2 * n + 1)) / Real.sqrt 5 := by
  have hphi_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  have hprod : (Real.goldenRatio * Real.goldenConj) ^ (2 * n + 1) = -1 := by
    rw [Real.goldenRatio_mul_goldenConj, Odd.neg_one_pow ⟨n, rfl⟩]
  have hpow4 : Real.goldenRatio ^ (4 * n + 2) =
      Real.goldenRatio ^ (2 * n + 1) * Real.goldenRatio ^ (2 * n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : Real.goldenRatio ^ (2 * n) * Real.goldenRatio =
      Real.goldenRatio ^ (2 * n + 1) := by
    rw [pow_succ]
  have hden_ne : Real.goldenRatio ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hphi_ne
  rw [show Real.goldenRatio ^ (2 * n) * Real.sqrt 5 * Real.goldenRatio =
    Real.goldenRatio ^ (2 * n + 1) * Real.sqrt 5 by rw [← hpow2]; ring]
  rw [div_eq_div_iff (mul_ne_zero hden_ne hsqrt_ne) hsqrt_ne]
  have hmul_pow :
      Real.goldenRatio ^ (2 * n + 1) * Real.goldenConj ^ (2 * n + 1) = -1 := by
    rw [← mul_pow, hprod]
  have hone : (1 : ℝ) = -(Real.goldenRatio ^ (2 * n + 1) * Real.goldenConj ^ (2 * n + 1)) := by
    rw [hmul_pow, neg_neg]
  rw [hpow4, hone]
  ring

/-- Evaluating `g(n, 1)` over `ℝ` yields the odd-indexed Fibonacci number `F_{2n + 1}`. -/
theorem gVal_one_real_eq_fib (n : ℕ) : gVal n (1 : ℝ) = (Nat.fib (2 * n + 1) : ℝ) := by
  rw [gVal_one_real_eq_goldenRatio, gVal_one_real_eq_goldenRatio_simplified,
    gVal_one_real_eq_binet, Real.coe_fib_eq]

/-- Evaluating `g(n, 1)` in any semiring `R` yields the odd-indexed Fibonacci number
`(Nat.fib (2 * n + 1) : R)`. -/
theorem gVal_one_eq_fib {R : Type*} [Semiring R] (n : ℕ) :
    gVal n (1 : R) = (Nat.fib (2 * n + 1) : R) := by
  have hnat : gVal n (1 : ℕ) = Nat.fib (2 * n + 1) := by
    have hreal : ((gVal n (1 : ℕ) : ℕ) : ℝ) = (Nat.fib (2 * n + 1) : ℝ) := by
      rw [← gVal_one_real_eq_fib n]
      simpa using gVal_map (Nat.castRingHom ℝ) n (1 : ℕ)
    exact Nat.cast_injective hreal
  have hcast := gVal_map (Nat.castRingHom R) n (1 : ℕ)
  rw [hnat] at hcast
  simpa using hcast.symm

/-- At `x = 1`, the determinant of `catalanParamMatrix n 1` equals `F_{2n + 1}` in every
commutative ring `R`. -/
theorem det_catalanParamMatrix_one {R : Type*} [CommRing R] (n : ℕ) :
    (catalanParamMatrix n (1 : R)).det = (Nat.fib (2 * n + 1) : R) := by
  rw [det_catalanParamMatrix, gVal_one_eq_fib]

/-- Main determinant corollary for `t = 0`: the `n × n` matrix of consecutive Catalan-number sums
`C_{i+j} + C_{i+j+1}` has determinant `F_{2n + 1}` over every commutative ring `R`. -/
theorem det_catalanSumMatrix_zero {R : Type*} [CommRing R] (n : ℕ) :
    ((catalanSumMatrix 0 n).map (Nat.cast : ℕ → R)).det = (Nat.fib (2 * n + 1) : R) := by
  rw [catalanSumMatrix_zero_map_eq_catalanParamMatrix_one, det_catalanParamMatrix_one]

/-- Concrete determinant check for `n = 2` and `n = 3` over `ℤ`: `det M_2 = F_5 = 5` and
`det M_3 = F_7 = 13`. -/
theorem det_catalanSumMatrix_zero_examples :
    ((catalanSumMatrix 0 2).map (Nat.cast : ℕ → ℤ)).det = 5 ∧
      ((catalanSumMatrix 0 3).map (Nat.cast : ℕ → ℤ)).det = 13 := by
  rw [det_catalanSumMatrix_zero, det_catalanSumMatrix_zero]
  decide

end GoldenRatioAndFibonacci

end Papers.arxiv_2104_03921
