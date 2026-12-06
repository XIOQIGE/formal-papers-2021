module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "Faster Stochastic Trace
   Estimation with a Chebyshev Product Identity", arXiv:2101.00325,
   https://arxiv.org/abs/2101.00325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Symmetric Matrix Quadratic-Form and Chebyshev Product Identities

Foundational algebraic identities for two-sided evaluation of quadratic forms
$z^{\mathsf{T}} p(A) z$ with a symmetric matrix $A$:

1. **Symmetric polynomial matrix evaluation**: symmetry of powers $A^k$ and polynomial evaluations
   $p(A)$, together with quadratic-form adjointness
   $z \cdot (p(A) q(A) z) = (p(A) z) \cdot (q(A) z)$.
2. **Standard monomial folding**: $z \cdot (A^{2j} z) = (A^j z) \cdot (A^j z)$,
   $z \cdot (A^{2j+1} z) = (A^j z) \cdot (A^{j+1} z)$, and the unified floor-half folding formula
   for $z \cdot (A^n z)$.
3. **Chebyshev product and double-index identities**:
   $2 T_j(X) T_k(X) = T_{j+k}(X) + T_{|k-j|}(X)$,
   $T_j(X) T_k(X) = \frac{1}{2}(T_{j+k}(X) + T_{|k-j|}(X))$, $T_{2j}(X) = 2 T_j(X)^2 - 1$, and
   $T_{2j+1}(X) = 2 T_j(X) T_{j+1}(X) - X$.
4. **Symmetric matrix Chebyshev quadratic-form identities**:
   $z \cdot (T_{2j}(A) z) = 2 (T_j(A) z) \cdot (T_j(A) z) - z \cdot z$ and
   $z \cdot (T_{2j+1}(A) z) = 2 (T_j(A) z) \cdot (T_{j+1}(A) z) - z \cdot (A z)$.

## Main declarations

* `Papers.arxiv_2101_00325.isSymm_aeval`: symmetry of `Polynomial.aeval A p` for symmetric `A`.
* `Papers.arxiv_2101_00325.dotProduct_aeval_mulVec_comm`: adjointness of `Polynomial.aeval A p`
  with respect to `dotProduct` for symmetric `A`.
* `Papers.arxiv_2101_00325.dotProduct_pow_two_mul_mulVec`: even monomial quadratic-form folding.
* `Papers.arxiv_2101_00325.dotProduct_pow_two_mul_add_one_mulVec`: odd monomial quadratic-form
  folding.
* `Papers.arxiv_2101_00325.dotProduct_pow_mulVec_eq_floorHalf`: unified
  Dudley–Saibaba–Alexanderian monomial quadratic-form folding via
  $z_{\lfloor n/2 \rfloor} = A^{\lfloor n/2 \rfloor} z$.
* `Papers.arxiv_2101_00325.two_mul_chebyshevT_mul_chebyshevT`: natural-index Chebyshev product
  identity $2 T_j T_k = T_{j+k} + T_{|k-j|}$.
* `Papers.arxiv_2101_00325.chebyshevT_mul_chebyshevT`: literal half-scaled Chebyshev product
  identity $T_j T_k = \frac{1}{2} (T_{j+k} + T_{|k-j|})$ when $2$ is invertible.
* `Papers.arxiv_2101_00325.chebyshevT_two_mul`: double-index Chebyshev identity
  $T_{2j} = 2 T_j^2 - 1$.
* `Papers.arxiv_2101_00325.chebyshevT_two_mul_add_one`: odd double-index Chebyshev identity
  $T_{2j+1} = 2 T_j T_{j+1} - X$.
* `Papers.arxiv_2101_00325.dotProduct_chebyshevT_two_mul_mulVec`: even Chebyshev quadratic-form
  identity on symmetric matrices.
* `Papers.arxiv_2101_00325.dotProduct_chebyshevT_two_mul_add_one_mulVec`: odd Chebyshev
  quadratic-form identity on symmetric matrices.

## Source correspondence

* `ex_article.tex` (`arXiv:2101.00325`): Section 2 (monomial
  folding), Section 3 (Equation (3.1), Chebyshev product identity, and quadratic-form
  Chebyshev identities).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_00325

open Matrix Polynomial Polynomial.Chebyshev

/-! ### 1. Symmetric polynomial evaluation and quadratic-form adjointness -/

section SymmetricMatrix

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- Evaluating a univariate polynomial at a symmetric matrix yields a symmetric matrix. -/
theorem isSymm_aeval {A : Matrix d d R} (hA : A.IsSymm) (p : R[X]) :
    (Polynomial.aeval A p).IsSymm := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hA.pow k).apply i j]

/-- For a symmetric matrix `A` and any polynomial `p`, `p(A)` is self-adjoint with respect to
`dotProduct`. -/
theorem dotProduct_aeval_mulVec_comm {A : Matrix d d R} (hA : A.IsSymm) (p : R[X])
    (x y : d → R) :
    x ⬝ᵥ ((Polynomial.aeval A p) *ᵥ y) = ((Polynomial.aeval A p) *ᵥ x) ⬝ᵥ y := by
  rw [(isSymm_aeval hA p).dotProduct_mulVec_comm, dotProduct_comm]

/-- Adjointness of `p(A)` and `q(A)` inside a quadratic form for a symmetric matrix `A`. -/
theorem dotProduct_aeval_mul_aeval_mulVec {A : Matrix d d R} (hA : A.IsSymm) (p q : R[X])
    (z : d → R) :
    z ⬝ᵥ ((Polynomial.aeval A (p * q)) *ᵥ z) =
      ((Polynomial.aeval A p) *ᵥ z) ⬝ᵥ ((Polynomial.aeval A q) *ᵥ z) := by
  rw [map_mul, ← Matrix.mulVec_mulVec]
  exact dotProduct_aeval_mulVec_comm hA p z ((Polynomial.aeval A q) *ᵥ z)

/-- Even monomial quadratic-form identity: $z \cdot (A^{2j} z) = (A^j z) \cdot (A^j z)$ for a
symmetric matrix `A`. -/
theorem dotProduct_pow_two_mul_mulVec {A : Matrix d d R} (hA : A.IsSymm) (j : ℕ) (z : d → R) :
    z ⬝ᵥ ((A ^ (2 * j)) *ᵥ z) = ((A ^ j) *ᵥ z) ⬝ᵥ ((A ^ j) *ᵥ z) := by
  rw [two_mul, pow_add, ← Matrix.mulVec_mulVec, (hA.pow j).dotProduct_mulVec_comm, dotProduct_comm]

/-- Odd monomial quadratic-form identity: $z \cdot (A^{2j+1} z) = (A^j z) \cdot (A^{j+1} z)$ for
a symmetric matrix `A`. -/
theorem dotProduct_pow_two_mul_add_one_mulVec {A : Matrix d d R} (hA : A.IsSymm) (j : ℕ)
    (z : d → R) :
    z ⬝ᵥ ((A ^ (2 * j + 1)) *ᵥ z) = ((A ^ j) *ᵥ z) ⬝ᵥ ((A ^ (j + 1)) *ᵥ z) := by
  rw [two_mul, add_assoc, pow_add, ← Matrix.mulVec_mulVec, (hA.pow j).dotProduct_mulVec_comm,
    dotProduct_comm]

/-- Unified Dudley–Saibaba–Alexanderian monomial quadratic-form folding formula: for a symmetric
matrix `A` and `n : ℕ`, letting `zHalf := (A ^ (n / 2)) *ᵥ z`, we have
$z \cdot (A^n z) = z_{\lfloor n/2 \rfloor} \cdot z_{\lfloor n/2 \rfloor}$ when `n` is even and
$z \cdot (A^n z) = z_{\lfloor n/2 \rfloor} \cdot (A z_{\lfloor n/2 \rfloor})$ when `n` is odd. -/
theorem dotProduct_pow_mulVec_eq_floorHalf {A : Matrix d d R} (hA : A.IsSymm) (n : ℕ)
    (z : d → R) :
    z ⬝ᵥ ((A ^ n) *ᵥ z) =
      let zHalf := (A ^ (n / 2)) *ᵥ z
      if Even n then zHalf ⬝ᵥ zHalf else zHalf ⬝ᵥ (A *ᵥ zHalf) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Even.add_self k) h, hdiv, ← two_mul]
    exact dotProduct_pow_two_mul_mulVec hA k z
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one k), hdiv,
      dotProduct_pow_two_mul_add_one_mulVec hA k z, pow_succ', ← Matrix.mulVec_mulVec]

end SymmetricMatrix

/-! ### 2. Chebyshev polynomial product and double-index identities -/

section ChebyshevAlgebra

variable {R : Type*} [CommRing R]

/-- Product identity for Chebyshev polynomials of the first kind indexed by natural numbers:
$2 T_j(X) T_k(X) = T_{j+k}(X) + T_{|k-j|}(X)$. -/
theorem two_mul_chebyshevT_mul_chebyshevT (j k : ℕ) :
    2 * T R (j : ℤ) * T R (k : ℤ) =
      T R ((j + k : ℕ) : ℤ) + T R (((k - j : ℤ).natAbs : ℕ) : ℤ) := by
  have h := T_mul_T R (j : ℤ) (k : ℤ)
  have habs : T R (((k - j : ℤ).natAbs : ℕ) : ℤ) = T R ((j : ℤ) - (k : ℤ)) := by
    rw [T_natAbs, ← T_neg, neg_sub]
  rw [Nat.cast_add, habs]
  exact h

/-- Literal half-scaled Chebyshev product identity for natural-number indices:
$T_j(X) T_k(X) = \frac{1}{2} (T_{j+k}(X) + T_{|k-j|}(X))$ whenever $2$ is invertible in `R`. -/
theorem chebyshevT_mul_chebyshevT [Invertible (2 : R)] (j k : ℕ) :
    T R (j : ℤ) * T R (k : ℤ) =
      ⅟(2 : R) • (T R ((j + k : ℕ) : ℤ) + T R (((k - j : ℤ).natAbs : ℕ) : ℤ)) := by
  rw [← two_mul_chebyshevT_mul_chebyshevT (R := R) j k, mul_assoc, two_mul, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

/-- Double-index Chebyshev identity: $T_{2j}(X) = 2 T_j(X)^2 - 1$ for all $j \in \mathbb{N}$. -/
theorem chebyshevT_two_mul (j : ℕ) :
    T R ((2 * j : ℕ) : ℤ) = 2 * T R (j : ℤ) ^ 2 - 1 := by
  have h := two_mul_chebyshevT_mul_chebyshevT (R := R) j j
  have hsub : ((j : ℤ) - (j : ℤ)).natAbs = 0 := by simp
  rw [hsub, Nat.cast_zero, T_zero, ← two_mul, mul_assoc, ← sq] at h
  exact eq_sub_of_add_eq h.symm

/-- Odd double-index Chebyshev identity: $T_{2j+1}(X) = 2 T_j(X) T_{j+1}(X) - X$ for all
$j \in \mathbb{N}$. -/
theorem chebyshevT_two_mul_add_one (j : ℕ) :
    T R ((2 * j + 1 : ℕ) : ℤ) = 2 * T R (j : ℤ) * T R ((j + 1 : ℕ) : ℤ) - X := by
  have h := two_mul_chebyshevT_mul_chebyshevT (R := R) j (j + 1)
  have hsum : j + (j + 1) = 2 * j + 1 := by omega
  have hsub : (((j + 1 : ℕ) : ℤ) - (j : ℤ)).natAbs = 1 := by
    push_cast
    have : (j : ℤ) + 1 - (j : ℤ) = 1 := by ring
    rw [this]
    rfl
  rw [hsum, hsub, Nat.cast_one, T_one] at h
  exact eq_sub_of_add_eq h.symm

end ChebyshevAlgebra

/-! ### 3. Symmetric matrix Chebyshev quadratic-form identities -/

section MatrixChebyshev

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- Even Chebyshev quadratic-form identity for a symmetric matrix `A`:
$z \cdot (T_{2j}(A) z) = 2 (T_j(A) z) \cdot (T_j(A) z) - z \cdot z$. -/
theorem dotProduct_chebyshevT_two_mul_mulVec {A : Matrix d d R} (hA : A.IsSymm) (j : ℕ)
    (z : d → R) :
    z ⬝ᵥ ((Polynomial.aeval A (T R ((2 * j : ℕ) : ℤ))) *ᵥ z) =
      2 * (((Polynomial.aeval A (T R (j : ℤ))) *ᵥ z) ⬝ᵥ
        ((Polynomial.aeval A (T R (j : ℤ))) *ᵥ z)) - z ⬝ᵥ z := by
  rw [chebyshevT_two_mul, map_sub, map_mul, map_ofNat, map_one, sq,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, two_mul,
    Matrix.add_mulVec, dotProduct_add, ← two_mul,
    dotProduct_aeval_mul_aeval_mulVec hA]

/-- Odd Chebyshev quadratic-form identity for a symmetric matrix `A`:
$z \cdot (T_{2j+1}(A) z) = 2 (T_j(A) z) \cdot (T_{j+1}(A) z) - z \cdot (A z)$. -/
theorem dotProduct_chebyshevT_two_mul_add_one_mulVec {A : Matrix d d R} (hA : A.IsSymm) (j : ℕ)
    (z : d → R) :
    z ⬝ᵥ ((Polynomial.aeval A (T R ((2 * j + 1 : ℕ) : ℤ))) *ᵥ z) =
      2 * (((Polynomial.aeval A (T R (j : ℤ))) *ᵥ z) ⬝ᵥ
        ((Polynomial.aeval A (T R ((j + 1 : ℕ) : ℤ))) *ᵥ z)) - z ⬝ᵥ (A *ᵥ z) := by
  rw [chebyshevT_two_mul_add_one, map_sub, mul_assoc, map_mul, map_ofNat, aeval_X,
    Matrix.sub_mulVec, dotProduct_sub, two_mul, Matrix.add_mulVec,
    dotProduct_add, ← two_mul, dotProduct_aeval_mul_aeval_mulVec hA]

end MatrixChebyshev

end Papers.arxiv_2101_00325
