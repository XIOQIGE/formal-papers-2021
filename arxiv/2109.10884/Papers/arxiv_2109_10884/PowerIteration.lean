module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congzhou M Sha, Nikolay V Dokholyan,
   "Simple exponential acceleration of the power iteration algorithm", arXiv:2109.10884 (v1),
   https://arxiv.org/abs/2109.10884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power Iteration, Spectral Expansion, and Repeated Matrix Squaring

This module formalizes similarity diagonalization of square matrices, spectral expansions of
matrix-vector powers, the Rayleigh quotient, normalized power iteration under the entrywise
supremum norm, and matrix exponentiation by repeated squaring under standard Lean axioms.

Given a diagonalizable matrix $A = U \mathrm{diag}(d) U^{-1}$, its $k$-th power satisfies
$A^k = U \mathrm{diag}(d^k) U^{-1}$ and $A^k U = U \Lambda^k$, so each column $U^{\mathsf{T}} i$
of $U$ is a nonzero eigenvector with eigenvalue $d_i$.
When a nonzero eigenvalue $d_{i_0}$ strictly dominates all other eigenvalues in modulus, scaling
$A^k x$ by $d_{i_0}^{-k}$ suppresses every subdominant mode at a geometric rate controlled by
$\max_{i \neq i_0} \|d_i / d_{i_0}\| < 1$. Consequently, for any initial vector $x_0$ with nonzero
dominant spectral coordinate $(U^{-1} x_0)_{i_0} \neq 0$, the Rayleigh quotient of the normalized
power-iteration sequence converges unconditionally to $d_{i_0}$ over both $\mathbb{R}$ and
$\mathbb{C}$, and the eigenpair residual converges to zero. When $d_{i_0}$ is a positive real
scalar, the normalized iterates themselves converge to a unit dominant eigenvector and the
consecutive-iterate difference norm $\|x_{k+1} - x_k\|$ converges to zero.

## Main declarations

* `Papers.arxiv_2109_10884.pow_eq_mul_diagonal_pow_mul_inv` and
  `Papers.arxiv_2109_10884.pow_eq_mul_diagonal_pow`: matrix powers under similarity
  diagonalization $A = U \mathrm{diag}(d) U^{-1}$.
* `Papers.arxiv_2109_10884.pow_mul_eq_mul_diagonal_pow`,
  `Papers.arxiv_2109_10884.mulVec_col_unit_eq_smul`,
  `Papers.arxiv_2109_10884.unit_mulVec_inv_mulVec`, and
  `Papers.arxiv_2109_10884.inv_unit_mulVec_mulVec`: right-multiplied eigenbasis identity
  $A^k U = U \mathrm{diag}(d)^k$, column eigenvector equations, and matrix-unit vector inversions.
* `Papers.arxiv_2109_10884.pow_mulVec_eq_dominant_smul_sum`,
  `Papers.arxiv_2109_10884.norm_inv_pow_smul_pow_mulVec_sub_le`, and
  `Papers.arxiv_2109_10884.tendsto_inv_pow_smul_pow_mulVec`: factored spectral expansion of
  $A^k (U y)$, quantitative geometric error bound, and subdominant mode suppression.
* `Papers.arxiv_2109_10884.rayleighQuotient`: Hermitian Rayleigh quotient
  $(x^* A x) / (x^* x)$ with scale-invariance and eigenvector evaluation lemmas.
* `Papers.arxiv_2109_10884.powerIterStep` and `Papers.arxiv_2109_10884.powerIterVec`:
  $\ell_\infty$-normalized power iteration step and sequence, telescoping closed form
  `powerIterVec_eq_inv_norm_smul_pow`, unconditional Rayleigh and eigenpair-residual convergence
  (`tendsto_rayleighQuotient_powerIterVec`, `tendsto_mulVec_sub_rayleigh_smul_powerIterVec`),
  and iterate/stopping-criterion convergence for positive real dominant eigenvalues
  (`tendsto_powerIterVec_of_pos`, `exists_powerIterVec_stop_of_pos`).
* `Papers.arxiv_2109_10884.negDomMatrix` and
  `Papers.arxiv_2109_10884.norm_sub_powerIterVec_negDomMatrix_eq_two`: symmetric $2 \times 2$
  witness $\mathrm{diag}(-2, 1)$ where Rayleigh quotients converge to $-2$ while consecutive
  normalized iterates satisfy $\|x_{k+1} - x_k\| = 2$ for every $k \in \mathbb{N}$.
* `Papers.arxiv_2109_10884.repeatedSquare` and
  `Papers.arxiv_2109_10884.repeatedSquare_eq_pow`: repeated matrix squaring $A_{i+1} = A_i A_i$
  satisfying $A_j = A^{2^j}$, together with `repeatedSquare_offByOne_counterexample`.

## Source correspondence

* Section 1, Equation `` and Equation `` (`sd_xxx21.tex`, lines 37–43):
  `pow_eq_mul_diagonal_pow_mul_inv`, `pow_eq_mul_diagonal_pow`, `mulVec_col_unit_eq_smul`,
  `pow_mulVec_col_unit_eq_smul`, `col_unit_ne_zero`.
* Section 1, unlabelled equation $A^k U = U \Lambda^k$ (`sd_xxx21.tex`, lines 44–46):
  `pow_mul_eq_mul_diagonal_pow`, `pow_mul_eq_mul_diagonal_pow_fun`.
* Section 1, unlabelled spectral expansion of $A^k x$ (`sd_xxx21.tex`, lines 47–51):
  `pow_mulVec_eq_mul_diagonal_pow`, `pow_mulVec_eq_dominant_smul_sum`,
  `inv_pow_smul_pow_mulVec_eq_add_erase`, `norm_div_dominant_lt_one`,
  `tendsto_div_dominant_pow_zero`, `norm_inv_pow_smul_pow_mulVec_sub_le`,
  `tendsto_inv_pow_smul_pow_mulVec`.
* Section 1, Algorithm 1 (``, `sd_xxx21.tex`, lines 53–68) and Section 2.2 max-norm
  normalization (`sd_xxx21.tex`, line 134): `rayleighQuotient`, `powerIterStep`, `powerIterVec`,
  `powerIterVec_eq_inv_norm_smul_pow`, `tendsto_rayleighQuotient_powerIterVec`,
  `tendsto_mulVec_sub_dominant_smul_powerIterVec`, `tendsto_mulVec_sub_rayleigh_smul_powerIterVec`,
  `tendsto_powerIterVec_of_pos`, `tendsto_norm_sub_powerIterVec_of_pos`,
  `exists_powerIterVec_stop_of_pos`.
* Section 1, Algorithm 2 (``, `sd_xxx21.tex`, lines 69–84): `repeatedSquare`,
  `repeatedSquare_eq_pow`, `repeatedSquare_succ_eq_sq_pow`.

## Formalization Notes

* In `arXiv:2109.10884v1`, Section 1, Algorithm 1 (``, lines 62–64), the loop
  termination condition tests $|x_{k+1} - x_k| > \mathrm{tol}$ on iterates normalized by a positive
  norm $|A x_k|$. When the unique dominant eigenvalue is strictly negative (for example on the
  real symmetric matrix `negDomMatrix = diag(-2, 1)` with initial vector `negDomInit = [1, 1]`),
  the normalized iterates alternate in sign and satisfy $\|x_{k+1} - x_k\| = 2$ for all $k$
  (`norm_sub_powerIterVec_negDomMatrix_eq_two`), so $\|x_{k+1} - x_k\| \le \mathrm{tol}$ never
  holds for $\mathrm{tol} < 2$, whereas the Rayleigh quotient converges to $-2$
  (`tendsto_rayleighQuotient_negDomMatrix`) and the sign-invariant residual
  $\min(\|x_{k+1} - x_k\|, \|x_{k+1} + x_k\|)$ converges to $0$
  (`tendsto_min_norm_sub_add_powerIterVec_negDomMatrix`). For positive real dominant eigenvalues,
  $\|x_{k+1} - x_k\| \to 0$ holds directly (`tendsto_norm_sub_powerIterVec_of_pos`).
* In `arXiv:2109.10884v1`, Section 1, Algorithm 2 (``, lines 76–83), starting from
  $A_0 = A$ and $i = 0$, the `do ... while i <= j` loop executes for $i = 0, 1, \dots, j$ and
  terminates at $f = j + 1$, returning $A_{j+1} = A^{2^{j+1}} = (A^k)^2$ rather than $A^k = A^{2^j}$
  (`repeatedSquare_succ_eq_sq_pow`, `repeatedSquare_offByOne_counterexample`). Performing $j$
  squarings (`i < j`, terminating at $i = j$) yields `repeatedSquare A j = A ^ (2 ^ j)`.
-/

public section

namespace Papers.arxiv_2109_10884

open scoped Matrix

/-! ### Similarity diagonalization and matrix powers -/

section MulVecSumCol

variable {n R : Type*} [Fintype n] [CommRing R]

/-- Matrix-vector multiplication expands a coordinate vector $y$ as a linear combination of the
columns $M^{\mathsf{T}} i$ of $M$. -/
theorem mulVec_eq_sum_smul_col (M : Matrix n n R) (y : n → R) :
    M *ᵥ y = ∑ i : n, y i • Mᵀ i := by
  ext r
  simp [Matrix.mulVec, dotProduct, mul_comm]

end MulVecSumCol

section Diagonalization

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- If $A = U \mathrm{diag}(d) U^{-1}$ for an invertible matrix $U$, then every natural power of
$A$ satisfies $A^k = U \mathrm{diag}(d)^k U^{-1}$. -/
theorem pow_eq_mul_diagonal_pow_mul_inv {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (k : ℕ) :
    A ^ k = (U : Matrix n n R) * Matrix.diagonal d ^ k * (↑U⁻¹ : Matrix n n R) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      A ^ (k + 1) = A ^ k * A := pow_succ A k
      _ = ((U : Matrix n n R) * Matrix.diagonal d ^ k * (↑U⁻¹ : Matrix n n R)) *
            ((U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) := by
          rw [ih, ← hA]
      _ = (U : Matrix n n R) * Matrix.diagonal d ^ k *
            ((↑U⁻¹ : Matrix n n R) * ↑U) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R) := by
          simp only [mul_assoc]
      _ = (U : Matrix n n R) * Matrix.diagonal d ^ (k + 1) * (↑U⁻¹ : Matrix n n R) := by
          rw [Units.inv_mul, mul_one, mul_assoc (U : Matrix n n R), ← pow_succ]

/-- Under similarity diagonalization $A = U \mathrm{diag}(d) U^{-1}$, the $k$-th matrix power is
$U \mathrm{diag}(d^k) U^{-1}$. -/
theorem pow_eq_mul_diagonal_pow {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (k : ℕ) :
    A ^ k = (U : Matrix n n R) * Matrix.diagonal (d ^ k) * (↑U⁻¹ : Matrix n n R) := by
  rw [pow_eq_mul_diagonal_pow_mul_inv hA k, Matrix.diagonal_pow]

/-- Multiplying the similarity power identity $A^k = U \mathrm{diag}(d)^k U^{-1}$ on the right by
$U$ yields $A^k U = U \mathrm{diag}(d)^k$. -/
theorem pow_mul_eq_mul_diagonal_pow {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (k : ℕ) :
    A ^ k * (U : Matrix n n R) = (U : Matrix n n R) * Matrix.diagonal d ^ k := by
  rw [pow_eq_mul_diagonal_pow_mul_inv hA k, mul_assoc, Units.inv_mul, mul_one]

/-- Multiplying $A^k = U \mathrm{diag}(d^k) U^{-1}$ on the right by $U$ yields
$A^k U = U \mathrm{diag}(d^k)$. -/
theorem pow_mul_eq_mul_diagonal_pow_fun {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (k : ℕ) :
    A ^ k * (U : Matrix n n R) = (U : Matrix n n R) * Matrix.diagonal (d ^ k) := by
  rw [pow_mul_eq_mul_diagonal_pow hA k, Matrix.diagonal_pow]

/-- Each column $U^{\mathsf{T}} i$ of the diagonalizing matrix $U$ in
$A = U \mathrm{diag}(d) U^{-1}$ satisfies $A (U^{\mathsf{T}} i) = d_i (U^{\mathsf{T}} i)$. -/
theorem mulVec_col_unit_eq_smul {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (i : n) :
    A *ᵥ (U : Matrix n n R)ᵀ i = d i • (U : Matrix n n R)ᵀ i := by
  have hAU : A * (U : Matrix n n R) = (U : Matrix n n R) * Matrix.diagonal d := by
    simpa using pow_mul_eq_mul_diagonal_pow hA 1
  ext r
  have hri := congr_fun (congr_fun hAU r) i
  rw [Matrix.mul_diagonal] at hri
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hri

/-- Under $A = U \mathrm{diag}(d) U^{-1}$, the $k$-th power of $A$ acts on the $i$-th column of
$U$ by scalar multiplication with $d_i^k$. -/
theorem pow_mulVec_col_unit_eq_smul {A : Matrix n n R} {U : (Matrix n n R)ˣ} {d : n → R}
    (hA : A = (U : Matrix n n R) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n R)) (k : ℕ) (i : n) :
    (A ^ k) *ᵥ (U : Matrix n n R)ᵀ i = (d i ^ k) • (U : Matrix n n R)ᵀ i := by
  ext r
  have hri := congr_fun (congr_fun (pow_mul_eq_mul_diagonal_pow_fun hA k) r) i
  rw [Matrix.mul_diagonal] at hri
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hri

/-- Over a nontrivial commutative ring, every column of an invertible matrix unit is nonzero. -/
theorem col_unit_ne_zero [Nontrivial R] (U : (Matrix n n R)ˣ) (i : n) :
    (U : Matrix n n R)ᵀ i ≠ 0 := by
  intro hcol
  let e : n → R := Pi.single i 1
  have hmul : (U : Matrix n n R) *ᵥ e = 0 := by
    have he : (U : Matrix n n R) *ᵥ e = (U : Matrix n n R)ᵀ i := by
      ext r
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [he, hcol]
  have hsingle : e = 0 := by
    calc
      e = ((↑U⁻¹ : Matrix n n R) * ↑U) *ᵥ e := by
        rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (↑U⁻¹ : Matrix n n R) *ᵥ ((U : Matrix n n R) *ᵥ e) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [e] using congr_fun hsingle i)

/-- Applying an invertible matrix $U$ after $U^{-1}$ recovers any vector $x$. -/
@[grind =]
theorem unit_mulVec_inv_mulVec (U : (Matrix n n R)ˣ) (x : n → R) :
    (U : Matrix n n R) *ᵥ ((↑U⁻¹ : Matrix n n R) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- Applying $U^{-1}$ after an invertible matrix $U$ recovers any vector $x$. -/
@[grind =]
theorem inv_unit_mulVec_mulVec (U : (Matrix n n R)ˣ) (x : n → R) :
    (↑U⁻¹ : Matrix n n R) *ᵥ ((U : Matrix n n R) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Every vector $x$ expands in the column eigenbasis of an invertible matrix $U$ with coordinates
$U^{-1} x$. -/
theorem eq_sum_inv_mulVec_smul_col (U : (Matrix n n R)ˣ) (x : n → R) :
    x = ∑ i : n, ((↑U⁻¹ : Matrix n n R) *ᵥ x) i • (U : Matrix n n R)ᵀ i := by
  conv_lhs => rw [← unit_mulVec_inv_mulVec U x]
  exact mulVec_eq_sum_smul_col (U : Matrix n n R) ((↑U⁻¹ : Matrix n n R) *ᵥ x)

end Diagonalization

/-! ### Spectral expansion of matrix-vector powers and subdominant mode suppression -/

section SpectralField

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Under $A = U \mathrm{diag}(d) U^{-1}$, applying $A^k$ to $U y$ equals
$(U \mathrm{diag}(d)^k) y$. -/
theorem pow_mulVec_eq_mul_diagonal_pow {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K}
    (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    (y : n → K) (k : ℕ) :
    (A ^ k) *ᵥ ((U : Matrix n n K) *ᵥ y) =
      ((U : Matrix n n K) * (Matrix.diagonal d) ^ k) *ᵥ y := by
  rw [Matrix.mulVec_mulVec, pow_mul_eq_mul_diagonal_pow hA k]

/-- Spectral expansion of $A^k (U y)$ in the column basis of $U$. -/
theorem pow_mulVec_eq_sum_pow_smul_col {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K}
    (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    (y : n → K) (k : ℕ) :
    (A ^ k) *ᵥ ((U : Matrix n n K) *ᵥ y) =
      ∑ i : n, (d i ^ k * y i) • (U : Matrix n n K)ᵀ i := by
  rw [pow_mulVec_eq_mul_diagonal_pow hA y k, Matrix.diagonal_pow, ← Matrix.mulVec_mulVec,
    mulVec_eq_sum_smul_col]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec_diagonal]

/-- Factoring out a nonzero eigenvalue power $d_{i_0}^k$ expresses $A^k (U y)$ in terms of the
eigenvalue ratios $(d_i / d_{i_0})^k$. -/
theorem pow_mulVec_eq_dominant_smul_sum {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K}
    {i₀ : n} (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    (y : n → K) (k : ℕ) (hd₀ : d i₀ ≠ 0) :
    (A ^ k) *ᵥ ((U : Matrix n n K) *ᵥ y) =
      (d i₀ ^ k) • ∑ i : n, ((d i / d i₀) ^ k * y i) • (U : Matrix n n K)ᵀ i := by
  rw [pow_mulVec_eq_sum_pow_smul_col hA y k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hd₀)]

/-- Scaling $A^k (U y)$ by $(d_{i_0}^k)^{-1}$ isolates the $i_0$-th eigenvector component from the
sum of subdominant ratio terms over $i \neq i_0$. -/
theorem inv_pow_smul_pow_mulVec_eq_add_erase {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K}
    {i₀ : n} (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    (y : n → K) (k : ℕ) (hd₀ : d i₀ ≠ 0) :
    (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ ((U : Matrix n n K) *ᵥ y)) =
      y i₀ • (U : Matrix n n K)ᵀ i₀ +
        ∑ i ∈ Finset.univ.erase i₀, ((d i / d i₀) ^ k * y i) • (U : Matrix n n K)ᵀ i := by
  rw [pow_mulVec_eq_dominant_smul_sum hA y k hd₀, inv_smul_smul₀ (pow_ne_zero k hd₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), div_self hd₀, one_pow, one_mul]

/-- If both $d_{i_0} \neq 0$ and $y_{i_0} \neq 0$, then $A^k (U y)$ is nonzero for every $k$. -/
theorem pow_mulVec_ne_zero {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K} {i₀ : n}
    (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    {y : n → K} (hd₀ : d i₀ ≠ 0) (hy₀ : y i₀ ≠ 0) (k : ℕ) :
    (A ^ k) *ᵥ ((U : Matrix n n K) *ᵥ y) ≠ 0 := by
  intro hzero
  have hdiag : Matrix.diagonal (d ^ k) *ᵥ y = 0 := by
    have hmul : (U : Matrix n n K) *ᵥ (Matrix.diagonal (d ^ k) *ᵥ y) = 0 := by
      rwa [pow_mulVec_eq_mul_diagonal_pow hA y k, Matrix.diagonal_pow, ← Matrix.mulVec_mulVec]
        at hzero
    calc
      Matrix.diagonal (d ^ k) *ᵥ y =
          (↑U⁻¹ : Matrix n n K) *ᵥ ((U : Matrix n n K) *ᵥ (Matrix.diagonal (d ^ k) *ᵥ y)) := by
        rw [inv_unit_mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hcoord : d i₀ ^ k * y i₀ = 0 := by
    simpa [Matrix.mulVec_diagonal] using congr_fun hdiag i₀
  exact mul_ne_zero (pow_ne_zero k hd₀) hy₀ hcoord

/-- If $d_{i_0} \neq 0$ and the $i_0$-th spectral coordinate $(U^{-1} x)_{i_0}$ is nonzero, then
$A^k x \neq 0$ for every $k \in \mathbb{N}$. -/
theorem pow_mulVec_ne_zero_of_coord {A : Matrix n n K} {U : (Matrix n n K)ˣ} {d : n → K} {i₀ : n}
    (hA : A = (U : Matrix n n K) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n K))
    {x : n → K} (hd₀ : d i₀ ≠ 0) (hx₀ : ((↑U⁻¹ : Matrix n n K) *ᵥ x) i₀ ≠ 0) (k : ℕ) :
    (A ^ k) *ᵥ x ≠ 0 := by
  rw [← unit_mulVec_inv_mulVec U x]
  exact pow_mulVec_ne_zero hA hd₀ hx₀ k

end SpectralField

section SpectralRatios

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- When $d_{i_0}$ strictly dominates every other eigenvalue in modulus, each subdominant ratio
satisfies $\|d_i / d_{i_0}\| < 1$. -/
theorem norm_div_dominant_lt_one {d : n → 𝕜} {i₀ : n} (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {i : n} (hi : i ≠ i₀) :
    ‖d i / d i₀‖ < 1 := by
  have hpos : 0 < ‖d i₀‖ := (norm_nonneg (d i)).trans_lt (hd_dom i hi)
  rw [norm_div, div_lt_one hpos]
  exact hd_dom i hi

/-- Every subdominant eigenvalue ratio power $(d_i / d_{i_0})^k$ converges to $0$ as
$k \to \infty$. -/
theorem tendsto_div_dominant_pow_zero {d : n → 𝕜} {i₀ : n} (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {i : n} (hi : i ≠ i₀) :
    Filter.Tendsto (fun k : ℕ ↦ (d i / d i₀) ^ k) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_div_dominant_lt_one hd_dom hi)

/-- On a finite index type, strict eigenvalue dominance yields a uniform non-negative geometric
contraction ratio $\rho < 1$ bounding $\|d_i / d_{i_0}\|$ for all $i \neq i_0$. -/
theorem exists_subdominant_ratio_lt_one [Finite n] {d : n → 𝕜} {i₀ : n}
    (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i ≠ i₀, ‖d i / d i₀‖ ≤ ρ := by
  classical
  let _ := Fintype.ofFinite n
  rcases (Finset.univ.erase i₀).eq_empty_or_nonempty with hempty | hne
  · refine ⟨0, le_rfl, zero_lt_one, fun i hi ↦ ?_⟩
    have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [hempty] at hmem
    exact False.elim (Finset.notMem_empty i hmem)
  · have ⟨i₁, hi₁⟩ := hne
    refine ⟨(Finset.univ.erase i₀).sup' hne fun i ↦ ‖d i / d i₀‖,
      (norm_nonneg (d i₁ / d i₀)).trans (Finset.le_sup' (fun i ↦ ‖d i / d i₀‖) hi₁),
      (Finset.sup'_lt_iff hne).mpr fun i hi ↦
        norm_div_dominant_lt_one hd_dom (Finset.ne_of_mem_erase hi),
      fun i hi ↦ Finset.le_sup' (fun j ↦ ‖d j / d i₀‖)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)⟩

end SpectralRatios

section SpectralNormed

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Quantitative geometric bound on the subdominant remainder of $(d_{i_0}^k)^{-1} A^k (U y)$
whenever $\|d_i / d_{i_0}\| \le \rho$ for all $i \neq i_0$. -/
theorem norm_inv_pow_smul_pow_mulVec_sub_le {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖d i / d i₀‖ ≤ ρ) (y : n → 𝕜) (k : ℕ) :
    ‖(d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ ((U : Matrix n n 𝕜) *ᵥ y)) -
        y i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖ ≤
      (∑ i ∈ Finset.univ.erase i₀, ‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖) * ρ ^ k := by
  rw [inv_pow_smul_pow_mulVec_eq_add_erase hA y k hd₀, add_sub_cancel_left, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  rw [norm_smul, norm_mul, norm_pow]
  calc
    ‖d i / d i₀‖ ^ k * ‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖
      = (‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖) * ‖d i / d i₀‖ ^ k := by ring
    _ ≤ (‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖) * ρ ^ k := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ i hne) k)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Rescaled matrix-vector powers $(d_{i_0}^k)^{-1} A^k (U y)$ converge to the dominant eigenvector
projection $y_{i_0} (U^{\mathsf{T}} i_0)$ as $k \to \infty$. -/
theorem tendsto_inv_pow_smul_pow_mulVec {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) (y : n → 𝕜) :
    Filter.Tendsto (fun k : ℕ ↦ (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ ((U : Matrix n n 𝕜) *ᵥ y)))
      Filter.atTop (nhds (y i₀ • (U : Matrix n n 𝕜)ᵀ i₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_subdominant_ratio_lt_one hd_dom
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ norm_inv_pow_smul_pow_mulVec_sub_le hA hd₀ hρ y k) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul
      (∑ i ∈ Finset.univ.erase i₀, ‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖)

/-- Rescaled matrix-vector powers $(d_{i_0}^k)^{-1} A^k x$ of an arbitrary vector $x$ converge to
$(U^{-1} x)_{i_0} (U^{\mathsf{T}} i_0)$. -/
theorem tendsto_inv_pow_smul_pow_mulVec_of_coord {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ}
    {d : n → 𝕜} {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) (x : n → 𝕜) :
    Filter.Tendsto (fun k : ℕ ↦ (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ x))
      Filter.atTop (nhds (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x) i₀ • (U : Matrix n n 𝕜)ᵀ i₀)) := by
  simpa only [unit_mulVec_inv_mulVec] using
    tendsto_inv_pow_smul_pow_mulVec hA hd₀ hd_dom ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x)

end SpectralNormed

/-! ### Rayleigh quotient and normalized power iteration -/

section RayleighField

variable {n 𝕜 : Type*} [Fintype n] [Field 𝕜] [StarRing 𝕜]

/-- The Hermitian Rayleigh quotient $(x^* A x) / (x^* x)$ of a square matrix $A$ at a vector $x$. -/
noncomputable def rayleighQuotient (A : Matrix n n 𝕜) (x : n → 𝕜) : 𝕜 :=
  dotProduct (star x) (A *ᵥ x) / dotProduct (star x) x

/-- Definitional unfolding of `rayleighQuotient`. -/
theorem rayleighQuotient_def (A : Matrix n n 𝕜) (x : n → 𝕜) :
    rayleighQuotient A x = dotProduct (star x) (A *ᵥ x) / dotProduct (star x) x := by
  rfl

/-- The Rayleigh quotient of the zero matrix vanishes at every vector. -/
@[simp, grind =]
theorem rayleighQuotient_zero_left (x : n → 𝕜) :
    rayleighQuotient (0 : Matrix n n 𝕜) x = 0 := by
  simp [rayleighQuotient]

/-- The Rayleigh quotient vanishes at the zero vector under totalized division. -/
@[simp, grind =]
theorem rayleighQuotient_zero_right (A : Matrix n n 𝕜) :
    rayleighQuotient A (0 : n → 𝕜) = 0 := by
  simp [rayleighQuotient]

/-- Scaling $x$ by any nonzero scalar $c \in \mathbb{K}$ leaves `rayleighQuotient A x` unchanged. -/
theorem rayleighQuotient_smul (A : Matrix n n 𝕜) {c : 𝕜} (hc : c ≠ 0) (x : n → 𝕜) :
    rayleighQuotient A (c • x) = rayleighQuotient A x := by
  have hstar_smul : star (c • x) = star c • star x := by
    ext i
    simp [Pi.smul_apply, star_mul']
  have hsc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  rw [rayleighQuotient_def, rayleighQuotient_def, hstar_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hsc]

end RayleighField

section RayleighRCLike

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Scaling $x$ by any nonzero real scalar leaves `rayleighQuotient A x` unchanged. -/
theorem rayleighQuotient_real_smul (A : Matrix n n 𝕜) {r : ℝ} (hr : r ≠ 0) (x : n → 𝕜) :
    rayleighQuotient A (r • x) = rayleighQuotient A x := by
  rw [← algebraMap_smul 𝕜 r x]
  exact rayleighQuotient_smul A (RCLike.ofReal_ne_zero.mpr hr) x

/-- Over $\mathbb{R}$ or $\mathbb{C}$, the Hermitian inner product $x^* x$ vanishes if and only if
$x = 0$. -/
theorem dotProduct_star_self_eq_zero_iff {x : n → 𝕜} :
    dotProduct (star x) x = 0 ↔ x = 0 := by
  have hsum : dotProduct (star x) x = ((∑ i : n, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
    simp [dotProduct, RCLike.star_def, RCLike.conj_mul]
  rw [hsum, RCLike.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i‖]
  simp [funext_iff]

/-- Over $\mathbb{R}$ or $\mathbb{C}$, every nonzero vector $x$ satisfies $x^* x \neq 0$. -/
theorem dotProduct_star_self_ne_zero {x : n → 𝕜} (hx : x ≠ 0) :
    dotProduct (star x) x ≠ 0 :=
  mt dotProduct_star_self_eq_zero_iff.mp hx

/-- At any nonzero eigenvector $x$ with $A x = \mu x$, the Rayleigh quotient equals $\mu$. -/
theorem rayleighQuotient_of_mulVec_eq_smul {A : Matrix n n 𝕜} {x : n → 𝕜} {μ : 𝕜}
    (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    rayleighQuotient A x = μ := by
  rw [rayleighQuotient_def, hAx, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (dotProduct_star_self_ne_zero hx)]

/-- One step of normalized power iteration: multiply $x$ by $A$ and normalize by the entrywise
supremum norm $\|A x\|$. -/
noncomputable def powerIterStep (A : Matrix n n 𝕜) (x : n → 𝕜) : n → 𝕜 :=
  (‖A *ᵥ x‖⁻¹ : ℝ) • (A *ᵥ x)

/-- Definitional unfolding of `powerIterStep`. -/
theorem powerIterStep_def (A : Matrix n n 𝕜) (x : n → 𝕜) :
    powerIterStep A x = (‖A *ᵥ x‖⁻¹ : ℝ) • (A *ᵥ x) := by
  rfl

/-- Applying `powerIterStep` to the zero matrix yields the zero vector. -/
@[simp, grind =]
theorem powerIterStep_zero_left (x : n → 𝕜) :
    powerIterStep (0 : Matrix n n 𝕜) x = 0 := by
  simp [powerIterStep]

/-- Applying `powerIterStep` to the zero vector yields the zero vector. -/
@[simp, grind =]
theorem powerIterStep_zero_right (A : Matrix n n 𝕜) :
    powerIterStep A (0 : n → 𝕜) = 0 := by
  simp [powerIterStep]

/-- Normalized power-iteration sequence starting at $x_0$ and iterating `powerIterStep A`. -/
noncomputable def powerIterVec (A : Matrix n n 𝕜) (x₀ : n → 𝕜) : ℕ → (n → 𝕜)
  | 0 => x₀
  | k + 1 => powerIterStep A (powerIterVec A x₀ k)

/-- Definitional recursion formula for `powerIterVec`. -/
theorem powerIterVec_def (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (k : ℕ) :
    powerIterVec A x₀ k =
      match k with
      | 0 => x₀
      | k + 1 => powerIterStep A (powerIterVec A x₀ k) := by
  cases k <;> rfl

/-- Initial iterate of `powerIterVec`. -/
@[simp, grind =]
theorem powerIterVec_zero (A : Matrix n n 𝕜) (x₀ : n → 𝕜) :
    powerIterVec A x₀ 0 = x₀ := by
  rfl

/-- Successor step of `powerIterVec`. -/
@[simp, grind =]
theorem powerIterVec_succ (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (k : ℕ) :
    powerIterVec A x₀ (k + 1) = powerIterStep A (powerIterVec A x₀ k) := by
  rfl

private theorem mulVec_real_smul (A : Matrix n n 𝕜) (r : ℝ) (x : n → 𝕜) :
    A *ᵥ (r • x) = r • (A *ᵥ x) := by
  rw [← algebraMap_smul 𝕜 r x, Matrix.mulVec_smul, algebraMap_smul]

private theorem tendsto_sum_finset {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_mulVec_of_tendsto {α : Type*} {l : Filter α} (A : Matrix n n 𝕜)
    {z : α → n → 𝕜} {v : n → 𝕜} (hz : Filter.Tendsto z l (nhds v)) :
    Filter.Tendsto (fun k ↦ A *ᵥ z k) l (nhds (A *ᵥ v)) := by
  rw [tendsto_pi_nhds] at hz ⊢
  intro r
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_sum_finset _ fun j _ ↦ tendsto_const_nhds.mul (hz j)

private theorem tendsto_dotProduct_star_of_tendsto {α : Type*} {l : Filter α}
    {z w : α → n → 𝕜} {v u : n → 𝕜}
    (hz : Filter.Tendsto z l (nhds v)) (hw : Filter.Tendsto w l (nhds u)) :
    Filter.Tendsto (fun k ↦ dotProduct (star (z k)) (w k)) l (nhds (dotProduct (star v) u)) := by
  rw [tendsto_pi_nhds] at hz hw
  simp only [dotProduct, Pi.star_apply]
  exact tendsto_sum_finset _ fun j _ ↦ ((continuous_star.tendsto (v j)).comp (hz j)).mul (hw j)

end RayleighRCLike

section PowerIterProperties

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Telescoping closed form for normalized power iteration: for every $k \ge 1$, the $k$-th iterate
equals $\|A^k x_0\|^{-1} (A^k x_0)$. -/
theorem powerIterVec_eq_inv_norm_smul_pow (A : Matrix n n 𝕜) (x₀ : n → 𝕜) {k : ℕ} (hk : 1 ≤ k) :
    powerIterVec A x₀ k = (‖(A ^ k) *ᵥ x₀‖⁻¹ : ℝ) • ((A ^ k) *ᵥ x₀) := by
  induction k with
  | zero =>
    omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [powerIterStep]
    · rw [powerIterVec_succ, ih hm, powerIterStep_def, mulVec_real_smul, Matrix.mulVec_mulVec,
        ← pow_succ']
      by_cases hw : (A ^ m) *ᵥ x₀ = 0
      · have hu : (A ^ (m + 1)) *ᵥ x₀ = 0 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
        simp [hw, hu]
      · have hpos : 0 < ‖(A ^ m) *ᵥ x₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
        rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_inv, smul_smul,
          mul_comm _ ‖(A ^ m) *ᵥ x₀‖⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Whenever $A^k x_0 \neq 0$, the $k$-th normalized power-iteration vector is nonzero. -/
theorem powerIterVec_ne_zero {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ}
    (hk : (A ^ k) *ᵥ x₀ ≠ 0) :
    powerIterVec A x₀ k ≠ 0 := by
  rcases k.eq_zero_or_pos with rfl | hpos
  · simpa using hk
  · rw [powerIterVec_eq_inv_norm_smul_pow A x₀ hpos]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk

/-- For every $k \ge 1$ with $A^k x_0 \neq 0$, the normalized iterate `powerIterVec A x₀ k` has
unit norm. -/
theorem norm_powerIterVec_eq_one {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ} (hk1 : 1 ≤ k)
    (hk0 : (A ^ k) *ᵥ x₀ ≠ 0) :
    ‖powerIterVec A x₀ k‖ = 1 := by
  rw [powerIterVec_eq_inv_norm_smul_pow A x₀ hk1, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk0)]

/-- Scale invariance equates the Rayleigh quotient of `powerIterVec A x₀ k` with that of the
unnormalized matrix-vector power $A^k x_0$ whenever $A^k x_0 \neq 0$. -/
theorem rayleighQuotient_powerIterVec {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ}
    (hk0 : (A ^ k) *ᵥ x₀ ≠ 0) :
    rayleighQuotient A (powerIterVec A x₀ k) = rayleighQuotient A ((A ^ k) *ᵥ x₀) := by
  rcases k.eq_zero_or_pos with rfl | hpos
  · simp
  · rw [powerIterVec_eq_inv_norm_smul_pow A x₀ hpos]
    exact rayleighQuotient_real_smul A (inv_ne_zero (norm_ne_zero_iff.mpr hk0)) ((A ^ k) *ᵥ x₀)

/-! ### Convergence of normalized power iteration -/

/-- Unconditional Rayleigh quotient convergence for unnormalized matrix powers: if $d_{i_0} \neq 0$
strictly dominates all other eigenvalues in modulus and $y_{i_0} \neq 0$, then
`rayleighQuotient A ((A ^ k) *ᵥ (U *ᵥ y))` converges to $d_{i_0}$. -/
theorem tendsto_rayleighQuotient_pow_mulVec {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {y : n → 𝕜} (hy₀ : y i₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ rayleighQuotient A ((A ^ k) *ᵥ ((U : Matrix n n 𝕜) *ᵥ y)))
      Filter.atTop (nhds (d i₀)) := by
  let z : ℕ → n → 𝕜 := fun k ↦ (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ ((U : Matrix n n 𝕜) *ᵥ y))
  let v : n → 𝕜 := y i₀ • (U : Matrix n n 𝕜)ᵀ i₀
  have hz : Filter.Tendsto z Filter.atTop (nhds v) :=
    tendsto_inv_pow_smul_pow_mulVec hA hd₀ hd_dom y
  have hv_ne : v ≠ 0 := smul_ne_zero hy₀ (col_unit_ne_zero U i₀)
  have hAv : A *ᵥ v = d i₀ • v := by
    change A *ᵥ (y i₀ • (U : Matrix n n 𝕜)ᵀ i₀) = d i₀ • (y i₀ • (U : Matrix n n 𝕜)ᵀ i₀)
    rw [Matrix.mulVec_smul, mulVec_col_unit_eq_smul hA i₀, smul_comm]
  have hnum : Filter.Tendsto (fun k ↦ dotProduct (star (z k)) (A *ᵥ z k))
      Filter.atTop (nhds (dotProduct (star v) (A *ᵥ v))) :=
    tendsto_dotProduct_star_of_tendsto hz (tendsto_mulVec_of_tendsto A hz)
  have hden : Filter.Tendsto (fun k ↦ dotProduct (star (z k)) (z k))
      Filter.atTop (nhds (dotProduct (star v) v)) :=
    tendsto_dotProduct_star_of_tendsto hz hz
  have hrq_z : Filter.Tendsto (fun k ↦ rayleighQuotient A (z k)) Filter.atTop (nhds (d i₀)) := by
    rw [← rayleighQuotient_of_mulVec_eq_smul hAv hv_ne]
    exact hnum.div hden (dotProduct_star_self_ne_zero hv_ne)
  refine hrq_z.congr fun k ↦ ?_
  exact rayleighQuotient_smul A (inv_ne_zero (pow_ne_zero k hd₀)) _

/-- Unconditional Rayleigh quotient convergence for normalized power iteration: for every nonzero
dominant eigenvalue $d_{i_0}$ (real or complex) and any $x_0$ with $(U^{-1} x_0)_{i_0} \neq 0$,
`rayleighQuotient A (powerIterVec A x₀ k)` converges to $d_{i_0}$. -/
theorem tendsto_rayleighQuotient_powerIterVec {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ rayleighQuotient A (powerIterVec A x₀ k))
      Filter.atTop (nhds (d i₀)) := by
  have hpow := tendsto_rayleighQuotient_pow_mulVec hA hd₀ hd_dom hx₀
  rw [unit_mulVec_inv_mulVec] at hpow
  refine hpow.congr fun k ↦ ?_
  exact (rayleighQuotient_powerIterVec (pow_mulVec_ne_zero_of_coord hA hd₀ hx₀ k)).symm

/-- Asymptotic eigenvector alignment of normalized power iteration: for any nonzero dominant
eigenvalue $d_{i_0}$ and $(U^{-1} x_0)_{i_0} \neq 0$, the residual $A x_k - d_{i_0} x_k$ converges
to $0$ as $k \to \infty$. -/
theorem tendsto_mulVec_sub_dominant_smul_powerIterVec {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ}
    {d : n → 𝕜} {i₀ : n}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ A *ᵥ powerIterVec A x₀ k - d i₀ • powerIterVec A x₀ k)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let z : ℕ → n → 𝕜 := fun k ↦ (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ x₀)
  let v : n → 𝕜 := ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀
  have hz : Filter.Tendsto z Filter.atTop (nhds v) :=
    tendsto_inv_pow_smul_pow_mulVec_of_coord hA hd₀ hd_dom x₀
  have hv_ne : v ≠ 0 := smul_ne_zero hx₀ (col_unit_ne_zero U i₀)
  have hAv_sub : A *ᵥ v - d i₀ • v = 0 := by
    change A *ᵥ (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀) -
        d i₀ • (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀) = 0
    rw [Matrix.mulVec_smul, mulVec_col_unit_eq_smul hA i₀, smul_comm, sub_self]
  have hres_z : Filter.Tendsto (fun k ↦ ‖A *ᵥ z k - d i₀ • z k‖) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k ↦ A *ᵥ z k - d i₀ • z k) Filter.atTop (nhds 0) := by
      rw [← hAv_sub]
      exact (tendsto_mulVec_of_tendsto A hz).sub (hz.const_smul (d i₀))
    simpa only [norm_zero] using hsub.norm
  have hquot : Filter.Tendsto (fun k ↦ ‖A *ᵥ z k - d i₀ • z k‖ / ‖z k‖)
      Filter.atTop (nhds (0 / ‖v‖)) :=
    Filter.Tendsto.div hres_z hz.norm (norm_ne_zero_iff.mpr hv_ne)
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hc_ne : ‖(d i₀ ^ k)⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero (pow_ne_zero k hd₀))
  have hz_res : A *ᵥ z k - d i₀ • z k =
      (d i₀ ^ k)⁻¹ • (A *ᵥ ((A ^ k) *ᵥ x₀) - d i₀ • ((A ^ k) *ᵥ x₀)) := by
    simp only [z, Matrix.mulVec_smul, smul_comm (d i₀) (d i₀ ^ k)⁻¹, smul_sub]
  rw [hz_res, norm_smul, norm_smul, mul_div_mul_left _ _ hc_ne,
    powerIterVec_eq_inv_norm_smul_pow A x₀ hk, mulVec_real_smul,
    smul_comm (d i₀) (‖(A ^ k) *ᵥ x₀‖⁻¹ : ℝ), ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]

/-- Eigenpair residual convergence for normalized power iteration: the empirical residual
$A x_k - \mathrm{rayleighQuotient}(A, x_k) \cdot x_k$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_mulVec_sub_rayleigh_smul_powerIterVec {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ}
    {d : n → 𝕜} {i₀ : n}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦
        A *ᵥ powerIterVec A x₀ k - rayleighQuotient A (powerIterVec A x₀ k) • powerIterVec A x₀ k)
      Filter.atTop (nhds 0) := by
  have hdom := tendsto_mulVec_sub_dominant_smul_powerIterVec hA hd₀ hd_dom hx₀
  have hrq := tendsto_rayleighQuotient_powerIterVec hA hd₀ hd_dom hx₀
  have hdiff_norm : Filter.Tendsto
      (fun k : ℕ ↦ ‖(d i₀ - rayleighQuotient A (powerIterVec A x₀ k)) • powerIterVec A x₀ k‖)
      Filter.atTop (nhds 0) := by
    have hsc : Filter.Tendsto (fun k : ℕ ↦ ‖d i₀ - rayleighQuotient A (powerIterVec A x₀ k)‖)
        Filter.atTop (nhds ‖d i₀ - d i₀‖) :=
      ((tendsto_const_nhds (x := d i₀)).sub hrq).norm
    rw [sub_self, norm_zero] at hsc
    refine hsc.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [norm_smul, norm_powerIterVec_eq_one hk (pow_mulVec_ne_zero_of_coord hA hd₀ hx₀ k), mul_one]
  have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
  have hsum := hdom.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [sub_smul, sub_add_sub_cancel]

/-! ### Iterate convergence and stopping-test termination for positive real dominant eigenvalues -/

/-- The normalized dominant projection
$\|(U^{-1} x_0)_{i_0} (U^{\mathsf{T}} i_0)\|^{-1} ((U^{-1} x_0)_{i_0} (U^{\mathsf{T}} i_0))$ has
unit norm whenever $(U^{-1} x_0)_{i_0} \neq 0$. -/
theorem norm_dominant_unit_eigenvector_eq_one (U : (Matrix n n 𝕜)ˣ) {i₀ : n} {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    ‖(‖((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀)‖ = 1 := by
  have hv_ne : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀ ≠ 0 :=
    smul_ne_zero hx₀ (col_unit_ne_zero U i₀)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- The normalized dominant projection is an eigenvector of $A$ with eigenvalue $d_{i_0}$. -/
theorem mulVec_dominant_unit_eigenvector {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (x₀ : n → 𝕜) :
    A *ᵥ ((‖((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀)) =
      d i₀ • ((‖((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀)) := by
  rw [mulVec_real_smul, Matrix.mulVec_smul, mulVec_col_unit_eq_smul hA i₀,
    smul_comm (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀) (d i₀), smul_comm _ (d i₀)]

/-- When the strictly dominant eigenvalue $d_{i_0}$ is a positive real scalar
$\mathrm{algebraMap}(\mathbb{R}, \mathbb{K})(\mu)$ with $\mu > 0$, the normalized power-iteration
sequence converges to a unit dominant eigenvector of $A$. -/
theorem tendsto_powerIterVec_of_pos {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} {μ : ℝ} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : 0 < μ) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {x₀ : n → 𝕜} (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (powerIterVec A x₀) Filter.atTop
      (nhds ((‖((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀))) := by
  have hd₀ : d i₀ ≠ 0 := by
    rw [hd_eq]
    exact RCLike.ofReal_ne_zero.mpr hμ.ne'
  let z : ℕ → n → 𝕜 := fun k ↦ (d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ x₀)
  let v : n → 𝕜 := ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀
  have hz : Filter.Tendsto z Filter.atTop (nhds v) :=
    tendsto_inv_pow_smul_pow_mulVec_of_coord hA hd₀ hd_dom x₀
  have hv_ne : v ≠ 0 := smul_ne_zero hx₀ (col_unit_ne_zero U i₀)
  have hnorm_inv : Filter.Tendsto (fun k ↦ (‖z k‖⁻¹ : ℝ)) Filter.atTop (nhds (‖v‖⁻¹ : ℝ)) :=
    hz.norm.inv₀ (norm_ne_zero_iff.mpr hv_ne)
  have hlim : Filter.Tendsto (fun k ↦ (‖z k‖⁻¹ : ℝ) • z k) Filter.atTop
      (nhds ((‖v‖⁻¹ : ℝ) • v)) := by
    rw [tendsto_pi_nhds]
    intro r
    have hmul : Filter.Tendsto (fun k ↦ RCLike.ofReal (‖z k‖⁻¹) * z k r)
        Filter.atTop (nhds (RCLike.ofReal (‖v‖⁻¹) * v r)) :=
      ((RCLike.continuous_ofReal.tendsto (‖v‖⁻¹)).comp hnorm_inv).mul
        (tendsto_pi_nhds.mp hz r)
    have hgoal_v : RCLike.ofReal (‖v‖⁻¹) * v r = ((‖v‖⁻¹ : ℝ) • v) r := by
      rw [Pi.smul_apply, ← algebraMap_smul 𝕜, smul_eq_mul]
    rw [hgoal_v] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [Pi.smul_apply, ← algebraMap_smul 𝕜, smul_eq_mul]
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hμk_pos : 0 < μ ^ k := pow_pos hμ k
  have hwk : (μ ^ k : ℝ) • z k = (A ^ k) *ᵥ x₀ := by
    change (μ ^ k : ℝ) • ((d i₀ ^ k)⁻¹ • ((A ^ k) *ᵥ x₀)) = (A ^ k) *ᵥ x₀
    rw [← algebraMap_smul 𝕜 (μ ^ k), smul_smul, map_pow, ← hd_eq,
      mul_inv_cancel₀ (pow_ne_zero k hd₀), one_smul]
  calc
    (‖z k‖⁻¹ : ℝ) • z k
      = ((μ ^ k * ‖z k‖)⁻¹ * μ ^ k : ℝ) • z k := by
        rw [mul_inv, mul_comm (μ ^ k)⁻¹, mul_assoc, inv_mul_cancel₀ hμk_pos.ne', mul_one]
    _ = (‖(μ ^ k : ℝ) • z k‖⁻¹ : ℝ) • ((μ ^ k : ℝ) • z k) := by
        rw [norm_smul (μ ^ k : ℝ) (z k), Real.norm_of_nonneg hμk_pos.le, smul_smul]
    _ = (‖(A ^ k) *ᵥ x₀‖⁻¹ : ℝ) • ((A ^ k) *ᵥ x₀) := by rw [hwk]
    _ = powerIterVec A x₀ k := (powerIterVec_eq_inv_norm_smul_pow A x₀ hk).symm

/-- When the strictly dominant eigenvalue $d_{i_0}$ is a positive real scalar, the consecutive
iterate difference norm $\|x_{k+1} - x_k\|$ converges to $0$. -/
theorem tendsto_norm_sub_powerIterVec_of_pos {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} {μ : ℝ} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : 0 < μ) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {x₀ : n → 𝕜} (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖powerIterVec A x₀ (k + 1) - powerIterVec A x₀ k‖)
      Filter.atTop (nhds 0) := by
  have hu := tendsto_powerIterVec_of_pos hA hd_eq hμ hd_dom hx₀
  have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hu
  simpa only [sub_self, norm_zero] using (hshift.sub hu).norm

/-- When the strictly dominant eigenvalue $d_{i_0}$ is a positive real scalar, for every positive
tolerance `tol > 0` some iterate index $f$ satisfies $\|x_{f+1} - x_f\| \le \mathrm{tol}$. -/
theorem exists_powerIterVec_stop_of_pos {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} {μ : ℝ} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : 0 < μ) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {x₀ : n → 𝕜} (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) {tol : ℝ} (htol : 0 < tol) :
    ∃ f : ℕ, ‖powerIterVec A x₀ (f + 1) - powerIterVec A x₀ f‖ ≤ tol := by
  have htend := tendsto_norm_sub_powerIterVec_of_pos hA hd_eq hμ hd_dom hx₀
  exact (htend.eventually (Iic_mem_nhds htol)).exists

end PowerIterProperties

section PowerIterRealPos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real specialization of `tendsto_powerIterVec_of_pos` when $d_{i_0} > 0$. -/
theorem tendsto_powerIterVec_real_of_pos {A : Matrix n n ℝ} {U : (Matrix n n ℝ)ˣ} {d : n → ℝ}
    {i₀ : n} (hA : A = (U : Matrix n n ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n ℝ))
    (hd_pos : 0 < d i₀) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → ℝ}
    (hx₀ : ((↑U⁻¹ : Matrix n n ℝ) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (powerIterVec A x₀) Filter.atTop
      (nhds ((‖((↑U⁻¹ : Matrix n n ℝ) *ᵥ x₀) i₀ • (U : Matrix n n ℝ)ᵀ i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n ℝ) *ᵥ x₀) i₀ • (U : Matrix n n ℝ)ᵀ i₀))) :=
  tendsto_powerIterVec_of_pos hA rfl hd_pos hd_dom hx₀

/-- Real specialization of `tendsto_norm_sub_powerIterVec_of_pos` when $d_{i_0} > 0$. -/
theorem tendsto_norm_sub_powerIterVec_real_of_pos {A : Matrix n n ℝ} {U : (Matrix n n ℝ)ˣ}
    {d : n → ℝ} {i₀ : n}
    (hA : A = (U : Matrix n n ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n ℝ))
    (hd_pos : 0 < d i₀) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → ℝ}
    (hx₀ : ((↑U⁻¹ : Matrix n n ℝ) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖powerIterVec A x₀ (k + 1) - powerIterVec A x₀ k‖)
      Filter.atTop (nhds 0) :=
  tendsto_norm_sub_powerIterVec_of_pos hA rfl hd_pos hd_dom hx₀

/-- Real specialization of `exists_powerIterVec_stop_of_pos` when $d_{i_0} > 0$. -/
theorem exists_powerIterVec_stop_real_of_pos {A : Matrix n n ℝ} {U : (Matrix n n ℝ)ˣ} {d : n → ℝ}
    {i₀ : n} (hA : A = (U : Matrix n n ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n ℝ))
    (hd_pos : 0 < d i₀) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → ℝ}
    (hx₀ : ((↑U⁻¹ : Matrix n n ℝ) *ᵥ x₀) i₀ ≠ 0) {tol : ℝ} (htol : 0 < tol) :
    ∃ f : ℕ, ‖powerIterVec A x₀ (f + 1) - powerIterVec A x₀ f‖ ≤ tol :=
  exists_powerIterVec_stop_of_pos hA rfl hd_pos hd_dom hx₀ htol

end PowerIterRealPos

/-! ### Negative dominant eigenvalue sign-alternation witness -/

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Concrete $2 \times 2$ real symmetric matrix $\mathrm{diag}(-2, 1)$ with strictly dominant
negative eigenvalue $-2$. -/
def negDomMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-2, 1]

/-- Definitional unfolding of `negDomMatrix`. -/
theorem negDomMatrix_def : negDomMatrix = Matrix.diagonal ![-2, 1] := by
  rfl

/-- Evaluation of `negDomMatrix` at diagonal entry $(0, 0)$. -/
@[simp, grind =]
theorem negDomMatrix_zero_zero : negDomMatrix 0 0 = -2 := by
  rfl

/-- Evaluation of `negDomMatrix` at diagonal entry $(1, 1)$. -/
@[simp, grind =]
theorem negDomMatrix_one_one : negDomMatrix 1 1 = 1 := by
  rfl

/-- Initial vector $[1, 1]^{\mathsf{T}} \in \mathbb{R}^2$ with nonzero coordinate along both
eigenvectors of `negDomMatrix`. -/
def negDomInit : Fin 2 → ℝ :=
  ![1, 1]

/-- Definitional unfolding of `negDomInit`. -/
theorem negDomInit_def : negDomInit = ![1, 1] := by
  rfl

/-- First coordinate of `negDomInit`. -/
@[simp, grind =]
theorem negDomInit_zero : negDomInit 0 = 1 := by
  rfl

/-- Second coordinate of `negDomInit`. -/
@[simp, grind =]
theorem negDomInit_one : negDomInit 1 = 1 := by
  rfl

/-- `negDomMatrix` is symmetric. -/
theorem negDomMatrix_isSymm : negDomMatrix.IsSymm :=
  Matrix.isSymm_diagonal ![-2, 1]

/-- `negDomMatrix` is Hermitian. -/
theorem negDomMatrix_isHermitian : negDomMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr negDomMatrix_isSymm

/-- The eigenvalue $-2$ at index $0$ of `negDomMatrix` strictly dominates all other eigenvalues in
modulus. -/
theorem negDomMatrix_dominant_gap :
    ∀ i ≠ (0 : Fin 2), ‖![(-2 : ℝ), 1] i‖ < ‖![(-2 : ℝ), 1] 0‖ :=
  forall_fin_two (fun h ↦ False.elim (h rfl)) (fun _ ↦ by norm_num)

/-- On `negDomMatrix` from `negDomInit`, the Rayleigh quotient of normalized power iteration
converges to the dominant eigenvalue $-2$. -/
theorem tendsto_rayleighQuotient_negDomMatrix :
    Filter.Tendsto
      (fun k : ℕ ↦ rayleighQuotient negDomMatrix (powerIterVec negDomMatrix negDomInit k))
      Filter.atTop (nhds (-2 : ℝ)) := by
  let U₁ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
  have hdiag : negDomMatrix =
      (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![-2, 1] *
        (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [U₁, negDomMatrix_def]
  have hd₀ : ![-2, (1 : ℝ)] 0 ≠ 0 := by norm_num
  have hx₀ : ((↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ negDomInit) 0 ≠ 0 := by
    simp [U₁]
  simpa using tendsto_rayleighQuotient_powerIterVec hdiag hd₀ negDomMatrix_dominant_gap hx₀

/-- Exact closed form of every normalized power-iteration vector for `negDomMatrix` starting at
`negDomInit`: $x_k = [(-1)^k, 2^{-k}]^{\mathsf{T}}$. -/
theorem powerIterVec_negDomMatrix_eq (k : ℕ) :
    powerIterVec negDomMatrix negDomInit k = ![(-1 : ℝ) ^ k, (2 : ℝ)⁻¹ ^ k] := by
  rcases k.eq_zero_or_pos with rfl | hk
  · refine funext (forall_fin_two ?_ ?_) <;> simp [negDomInit_def]
  · have hpow_vec : (negDomMatrix ^ k) *ᵥ negDomInit = ![(-2 : ℝ) ^ k, 1] := by
      refine funext (forall_fin_two ?_ ?_) <;>
        simp [negDomMatrix_def, negDomInit_def, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
    have hnorm : ‖(negDomMatrix ^ k) *ᵥ negDomInit‖ = (2 : ℝ) ^ k := by
      rw [hpow_vec]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (forall_fin_two ?_ ?_)
        · simp
        · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · have h0 := norm_le_pi_norm ![(-2 : ℝ) ^ k, 1] 0
        simpa using h0
    rw [powerIterVec_eq_inv_norm_smul_pow negDomMatrix negDomInit hk, hnorm, hpow_vec]
    refine funext (forall_fin_two ?_ ?_)
    · simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, ← inv_pow, ← mul_pow]
      norm_num
    · simp [← inv_pow]

/-- On `negDomMatrix` from `negDomInit`, consecutive normalized iterates maintain constant
$\ell_\infty$ distance $\|x_{k+1} - x_k\| = 2$ for every $k \in \mathbb{N}$ (and in particular for
every $k \ge 1$). -/
theorem norm_sub_powerIterVec_negDomMatrix_eq_two (k : ℕ) :
    ‖powerIterVec negDomMatrix negDomInit (k + 1) -
      powerIterVec negDomMatrix negDomInit k‖ = 2 := by
  rw [powerIterVec_negDomMatrix_eq (k + 1), powerIterVec_negDomMatrix_eq k]
  have h0_norm : ‖((-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k)‖ = 2 := by
    have h0_eq : (-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k = (-1 : ℝ) ^ k * (-2) := by
      rw [pow_succ]
      ring
    rw [h0_eq, norm_mul, norm_pow]
    norm_num
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr (forall_fin_two ?_ ?_)
    · simpa using h0_norm.le
    · simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hle1 : ‖(2 : ℝ)⁻¹ ^ (k + 1)‖ ≤ 1 := by
        rw [norm_pow, Real.norm_of_nonneg (by norm_num)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hle2 : ‖(2 : ℝ)⁻¹ ^ k‖ ≤ 1 := by
        rw [norm_pow, Real.norm_of_nonneg (by norm_num)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith [norm_sub_le ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)]
  · have h0 := norm_le_pi_norm
      (![(-1 : ℝ) ^ (k + 1), (2 : ℝ)⁻¹ ^ (k + 1)] - ![(-1 : ℝ) ^ k, (2 : ℝ)⁻¹ ^ k]) 0
    simpa [h0_norm] using h0

/-- For every tolerance `tol < 2` and every iteration $k \in \mathbb{N}$, the difference norm
$\|x_{k+1} - x_k\|$ on `negDomMatrix` strictly exceeds `tol`, so the stopping test
$\|x_{k+1} - x_k\| \le \mathrm{tol}$ never holds. -/
theorem lt_norm_sub_powerIterVec_negDomMatrix {tol : ℝ} (htol : tol < 2) (k : ℕ) :
    tol < ‖powerIterVec negDomMatrix negDomInit (k + 1) -
      powerIterVec negDomMatrix negDomInit k‖ := by
  rwa [norm_sub_powerIterVec_negDomMatrix_eq_two k]

/-- No iteration index $f \in \mathbb{N}$ satisfies $\|x_{f+1} - x_f\| \le \mathrm{tol}$ on
`negDomMatrix` when $\mathrm{tol} < 2$. -/
theorem not_exists_powerIterVec_stop_negDomMatrix {tol : ℝ} (htol : tol < 2) :
    ¬ ∃ f : ℕ,
      ‖powerIterVec negDomMatrix negDomInit (f + 1) -
        powerIterVec negDomMatrix negDomInit f‖ ≤ tol := by
  rintro ⟨f, hf⟩
  exact (lt_norm_sub_powerIterVec_negDomMatrix htol f).not_ge hf

/-- Although $\|x_{k+1} - x_k\| = 2$ for all $k$, the sign-invariant consecutive residual
$\min(\|x_{k+1} - x_k\|, \|x_{k+1} + x_k\|)$ on `negDomMatrix` converges to $0$. -/
theorem tendsto_min_norm_sub_add_powerIterVec_negDomMatrix :
    Filter.Tendsto
      (fun k : ℕ ↦
        min ‖powerIterVec negDomMatrix negDomInit (k + 1) -
              powerIterVec negDomMatrix negDomInit k‖
            ‖powerIterVec negDomMatrix negDomInit (k + 1) +
              powerIterVec negDomMatrix negDomInit k‖)
      Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto
      (fun k : ℕ ↦
        powerIterVec negDomMatrix negDomInit (k + 1) +
          powerIterVec negDomMatrix negDomInit k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    refine forall_fin_two ?_ ?_
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [powerIterVec_negDomMatrix_eq (k + 1), powerIterVec_negDomMatrix_eq k, pow_succ]
      simp only [Pi.zero_apply, Pi.add_apply, Matrix.cons_val_zero]
      ring
    · have hhalf : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hadd : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ k)
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using ((Filter.tendsto_add_atTop_iff_nat 1).mpr hhalf).add hhalf
      refine hadd.congr fun k ↦ ?_
      rw [powerIterVec_negDomMatrix_eq (k + 1), powerIterVec_negDomMatrix_eq k]
      simp
  have hsum_norm : Filter.Tendsto
      (fun k : ℕ ↦
        ‖powerIterVec negDomMatrix negDomInit (k + 1) +
          powerIterVec negDomMatrix negDomInit k‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hsum.norm
  exact squeeze_zero (fun k ↦ le_min (norm_nonneg _) (norm_nonneg _))
    (fun k ↦ min_le_right _ _) hsum_norm

/-! ### Matrix exponentiation through repeated squaring -/

section RepeatedSquaring

variable {n R : Type*} [Fintype n] [Semiring R]

/-- Iterated matrix squaring sequence starting at $A_0 = A$ with recurrence
$A_{i+1} = A_i \cdot A_i$. -/
def repeatedSquare (A : Matrix n n R) : ℕ → Matrix n n R
  | 0 => A
  | i + 1 => repeatedSquare A i * repeatedSquare A i

/-- Definitional recursion formula for `repeatedSquare`. -/
theorem repeatedSquare_def (A : Matrix n n R) (i : ℕ) :
    repeatedSquare A i =
      match i with
      | 0 => A
      | i + 1 => repeatedSquare A i * repeatedSquare A i := by
  cases i <;> rfl

/-- Zero-th iterate of `repeatedSquare`. -/
@[simp, grind =]
theorem repeatedSquare_zero (A : Matrix n n R) :
    repeatedSquare A 0 = A := by
  rfl

/-- Successor squaring step of `repeatedSquare`. -/
@[simp, grind =]
theorem repeatedSquare_succ (A : Matrix n n R) (i : ℕ) :
    repeatedSquare A (i + 1) = repeatedSquare A i * repeatedSquare A i := by
  rfl

/-- After $j$ squaring steps from $A_0 = A$, `repeatedSquare A j` equals $A^{2^j}$. -/
theorem repeatedSquare_eq_pow [DecidableEq n] (A : Matrix n n R) (j : ℕ) :
    repeatedSquare A j = A ^ (2 ^ j) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [repeatedSquare_succ, ih, ← pow_add, pow_succ, mul_two]

/-- Executing $j + 1$ squaring steps from $A_0 = A$ produces $(A^{2^j})^2 = A^{2^{j+1}}$ rather
than $A^{2^j}$. -/
theorem repeatedSquare_succ_eq_sq_pow [DecidableEq n] (A : Matrix n n R) (j : ℕ) :
    repeatedSquare A (j + 1) = (A ^ (2 ^ j)) ^ 2 := by
  rw [repeatedSquare_succ, repeatedSquare_eq_pow, sq]

end RepeatedSquaring

/-- Concrete $2 \times 2$ witness $A = \mathrm{diag}(2, 1)$ at $j = 1$ ($k = 2^1 = 2$) showing that
$j$ squaring steps compute $A^2$, whereas executing an extra step at $i = j$ produces
$A_2 = A^4 \neq A^2$. -/
theorem repeatedSquare_offByOne_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
    repeatedSquare A 1 = A ^ 2 ∧ repeatedSquare A (1 + 1) ≠ A ^ (2 ^ 1) := by
  refine ⟨by simpa using repeatedSquare_eq_pow (Matrix.diagonal ![(2 : ℝ), 1]) 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [repeatedSquare_eq_pow] at h00
  simp [Matrix.diagonal_pow] at h00

end Papers.arxiv_2109_10884
