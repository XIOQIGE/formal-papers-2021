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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2109_10884.HermitianDeflation
public import Papers.arxiv_2109_10884.PowerIteration

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponentially Accelerated Power Iteration and Norm Independence

This module formalizes normalized repeated-squaring power iteration, proves its exact equivalence
with $2^j$-step standard power iteration and the norm independence of Rayleigh quotient eigenvalue
estimates for both matrix-squaring and standard vector power iteration, and establishes
double-exponential $O(\rho^{2^j})$ spectral convergence and stopping-test behavior across real and
complex spectra, all under standard Lean axioms.

Given a square matrix $A \in \mathbb{K}^{n \times n}$ equipped with any vector-space matrix norm,
normalized repeated squaring starts at $A_0 = A$ and iterates
$A_{j+1} = \|A_j A_j\|^{-1} (A_j A_j)$. Telescoping the scalar normalizations yields the exact
identity $A_j = \|A^{2^j}\|^{-1} A^{2^j}$ for every $j \ge 1$. Projecting an initial vector $x_0$
via $x_f = A_j x_0$ produces a vector positively collinear with the $2^j$-th standard
power-iteration vector, so the resulting Rayleigh quotient estimate
$(x_f^\dagger A x_f)/(x_f^\dagger x_f)$ is independent of the chosen matrix norm and converges at
the double-exponential rate $O(\rho^{2^j})$ for any nonzero strictly dominant eigenvalue over
$\mathbb{R}$ or $\mathbb{C}$. Likewise, normalizing standard power iteration
$x_{k+1} = \|A x_k\|^{-1} (A x_k)$ by any vector-space norm on $\mathbb{K}^n$ yields the exact same
Rayleigh quotient estimate whenever $A^k x_0 \ne 0$. Whenever the strictly dominant eigenvalue is a
nonzero real scalar $\mu \in \mathbb{R} \setminus \{0\}$ (positive or negative), evenness of $2^j$
for $j \ge 1$ makes $\mu^{2^j} > 0$, so $A_j$ converges to the normalized rank-one spectral
projector and satisfies $\|A_{j+1} - A_j\| \to 0$.

## Main declarations

* `Papers.arxiv_2109_10884.IsMatrixNorm`, `Papers.arxiv_2109_10884.normSquareStep`,
  `Papers.arxiv_2109_10884.normSquareMat`, `Papers.arxiv_2109_10884.expPowerIterVec`, and
  `Papers.arxiv_2109_10884.expPowerIterRayleigh`: vector-space matrix norm mixin (instantiated on
  the entrywise supremum, Frobenius, and $L^\infty$ operator norms), normalized repeated-squaring
  step, matrix sequence, projected eigenvector, and Rayleigh quotient, together with entrywise
  max-norm specializations `maxNormSquareStep`, `maxNormSquareMat`, `maxExpPowerIterVec`, and
  `maxExpPowerIterRayleigh`.
* `Papers.arxiv_2109_10884.normSquareMat_eq_inv_norm_smul_pow`,
  `Papers.arxiv_2109_10884.normSquareMat_eq_inv_norm_smul_repeatedSquare`,
  `Papers.arxiv_2109_10884.powerIterVec_two_pow_eq_smul_expPowerIterVec`,
  `Papers.arxiv_2109_10884.unitNormalize_expPowerIterVec_eq_powerIterVec`,
  `Papers.arxiv_2109_10884.expPowerIterRayleigh_eq_rayleighQuotient_pow`, and
  `Papers.arxiv_2109_10884.expPowerIterRayleigh_norm_indep`: telescoping closed forms, direction
  collinearity with $2^j$-step power iteration, and exact matrix-norm independence of the Rayleigh
  quotient.
* `Papers.arxiv_2109_10884.norm_inv_pow_two_pow_smul_sub_le`,
  `Papers.arxiv_2109_10884.tendsto_expPowerIterRayleigh`,
  `Papers.arxiv_2109_10884.tendsto_mulVec_sub_dominant_smul_unitNormalize_expPowerIterVec`, and
  `Papers.arxiv_2109_10884.tendsto_mulVec_sub_rayleigh_smul_unitNormalize_expPowerIterVec`:
  quantitative double-exponential $O(\rho^{2^j})$ subdominant suppression and unconditional
  eigenvalue and eigenpair-residual convergence over $\mathbb{R}$ and $\mathbb{C}$.
* `Papers.arxiv_2109_10884.spectralProjector`,
  `Papers.arxiv_2109_10884.inv_pow_smul_pow_tendsto_spectralProjector`,
  `Papers.arxiv_2109_10884.tendsto_normSquareMat_of_real_ne_zero`,
  `Papers.arxiv_2109_10884.exists_normSquareMat_stop_of_real_ne_zero`, and
  `Papers.arxiv_2109_10884.tendsto_maxNormSquareMat_negDomMatrix`: rank-one spectral projector,
  matrix convergence, and stopping-criterion termination for all nonzero real dominant eigenvalues
  (including negative dominant eigenvalues such as `negDomMatrix = diag(-2, 1)`).
* `Papers.arxiv_2109_10884.complexPhaseOmega`, `Papers.arxiv_2109_10884.complexPhaseMatrix`,
  `Papers.arxiv_2109_10884.tendsto_maxExpPowerIterRayleigh_complexPhaseMatrix`, and
  `Papers.arxiv_2109_10884.norm_sub_maxNormSquareMat_complexPhaseMatrix_eq_sqrt_three`: complex
  diagonal witness $\mathrm{diag}(2\omega, 1)$ where the Rayleigh quotient converges to $2\omega$
  while $\|A_{j+1} - A_j\| = \sqrt{3}$ for all $j \ge 1$.
* `Papers.arxiv_2109_10884.IsVectorNorm`, `Papers.arxiv_2109_10884.euclideanVecNorm`,
  `Papers.arxiv_2109_10884.normPowerIterStep`, `Papers.arxiv_2109_10884.normPowerIterVec`,
  `Papers.arxiv_2109_10884.normPowerIterVec_eq_inv_norm_smul_pow`,
  `Papers.arxiv_2109_10884.rayleighQuotient_normPowerIterVec_eq_pow`, and
  `Papers.arxiv_2109_10884.rayleighQuotient_normPowerIterVec_norm_indep`: vector-space norm mixin
  (instantiated on the entrywise supremum `Pi` norm and the Euclidean $L^2$ norm) and exact
  vector-norm independence of the Rayleigh quotient in standard power iteration.

## Source correspondence

* `arXiv:2109.10884v1`, Section 2.1, Algorithm 3 (``, `sd_xxx21.tex` lines 87–104)
  and Section 2.2 (`sd_xxx21.tex` line 134, arbitrary normalization in Algorithm 1 line 4 and
  Algorithm 3 line 6 vs. entrywise max norm): `IsMatrixNorm`, `normSquareStep`, `normSquareMat`,
  `expPowerIterVec`, `expPowerIterRayleigh`, `maxNormSquareMat`, `maxExpPowerIterVec`,
  `maxExpPowerIterRayleigh`, `normSquareMat_eq_inv_norm_smul_pow`,
  `normSquareMat_eq_inv_norm_smul_repeatedSquare`, `expPowerIterRayleigh_eq_rayleighQuotient_pow`,
  `expPowerIterRayleigh_norm_indep`, `maxExpPowerIterRayleigh_eq_frobenius_and_linftyOp`,
  `IsVectorNorm`, `euclideanVecNorm`, `normPowerIterStep`, `normPowerIterVec`,
  `normPowerIterVec_eq_inv_norm_smul_pow`, `rayleighQuotient_normPowerIterVec_eq_pow`,
  `rayleighQuotient_normPowerIterVec_norm_indep`, and
  `rayleighQuotient_euclideanVecNorm_eq_powerIterVec`.
* `arXiv:2109.10884v1`, Section 1 (`sd_xxx21.tex` line 51), Section 2.1 (`sd_xxx21.tex` lines
  97–103), and Section 4 (`sd_xxx21.tex` line 194, double-exponential accuracy and convergence):
  `norm_inv_pow_two_pow_smul_sub_le`, `tendsto_expPowerIterRayleigh`, `spectralProjector`,
  `inv_pow_smul_pow_tendsto_spectralProjector`, `tendsto_normSquareMat_of_real_ne_zero`,
  `tendsto_norm_sub_normSquareMat_of_real_ne_zero`, `exists_normSquareMat_stop_of_real_ne_zero`,
  and `tendsto_expPowerIterVec_of_real_ne_zero`.

## Formalization Notes

* In `arXiv:2109.10884v1`, Section 2.1, Algorithm 3 (``, line 98) uses the matrix
  stopping condition $|A_{i+1} - A_i| > \mathrm{tol}$, and Section 3, Table 2 (`sd_xxx21.tex` lines
  169–190) benchmarks Algorithm 3 on complex matrices. When the unique strictly dominant eigenvalue
  of $A \in \mathbb{C}^{n \times n}$ has non-real phase — for example on
  `complexPhaseMatrix = diag(2ω, 1)` where $\omega = (-1 + i\sqrt{3})/2$ is a primitive cube root
  of unity — the Rayleigh quotient estimate converges unconditionally to $2\omega$
  (`tendsto_maxExpPowerIterRayleigh_complexPhaseMatrix`), whereas
  $(2\omega)^{2^j} / |(2\omega)^{2^j}| = \omega^{2^j}$ alternates between $\omega$ and $\omega^2$,
  giving $\|A_{j+1} - A_j\| = \sqrt{3}$ for every $j \ge 1$
  (`norm_sub_maxNormSquareMat_complexPhaseMatrix_eq_sqrt_three`) and preventing termination whenever
  $\mathrm{tol} < \sqrt{3}$ (`not_exists_maxNormSquareMat_stop_complexPhaseMatrix`). Whenever the
  strictly dominant eigenvalue is a nonzero real scalar (as holds automatically for every nonzero
  dominant eigenvalue of a Hermitian matrix), $\mu^{2^j} > 0$ for all $j \ge 1$ and
  $\|A_{j+1} - A_j\| \to 0$ holds unconditionally
  (`tendsto_norm_sub_normSquareMat_of_real_ne_zero`).
-/

public section

namespace Papers.arxiv_2109_10884

open scoped Matrix ComplexConjugate

/-! ### Vector-space matrix norms and normalized repeated-squaring power iteration -/

/-- Mixin characterizing a vector-space norm on `Matrix n n 𝕜` compatible with canonical entrywise
matrix addition and $\mathbb{R}$-scalar multiplication. -/
class IsMatrixNorm (n 𝕜 : Type*) [AddCommGroup (Matrix n n 𝕜)] [Module ℝ (Matrix n n 𝕜)]
    [Norm (Matrix n n 𝕜)] : Prop extends NormSMulClass ℝ (Matrix n n 𝕜) where
  norm_nonneg : ∀ M : Matrix n n 𝕜, 0 ≤ ‖M‖
  norm_eq_zero_iff : ∀ M : Matrix n n 𝕜, ‖M‖ = 0 ↔ M = 0
  norm_add_le : ∀ M N : Matrix n n 𝕜, ‖M + N‖ ≤ ‖M‖ + ‖N‖

section MatrixNormInstances

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

open scoped Matrix.Norms.Elementwise in
/-- The entrywise supremum norm on `Matrix n n 𝕜` satisfies `IsMatrixNorm`. -/
instance isMatrixNorm_elementwise : IsMatrixNorm n 𝕜 where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm on `Matrix n n 𝕜` satisfies `IsMatrixNorm`. -/
instance isMatrixNorm_frobenius : IsMatrixNorm n 𝕜 where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le

open scoped Matrix.Norms.Operator in
/-- The $L^\infty$ operator norm on `Matrix n n 𝕜` satisfies `IsMatrixNorm`. -/
instance isMatrixNorm_linftyOp : IsMatrixNorm n 𝕜 where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le

end MatrixNormInstances

section ArbitraryMatrixNormDefs

variable {n 𝕜 : Type*} [Fintype n]

/-- One step of normalized matrix squaring $A \mapsto \|A A\|^{-1} (A A)$ with respect to a matrix
norm on `Matrix n n 𝕜`. -/
noncomputable def normSquareStep [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (‖A * A‖⁻¹ : ℝ) • (A * A)

/-- Definitional unfolding of `normSquareStep`. -/
theorem normSquareStep_def [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)] (A : Matrix n n 𝕜) :
    normSquareStep A = (‖A * A‖⁻¹ : ℝ) • (A * A) := by rfl

@[simp, grind =]
theorem normSquareStep_zero [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)] :
    normSquareStep (0 : Matrix n n 𝕜) = 0 := by simp [normSquareStep_def]

/-- Sequence of normalized repeated-squaring matrices starting at $A_0 = A$ with recurrence
$A_{j+1} = \mathrm{normSquareStep}(A_j) = \|A_j A_j\|^{-1} (A_j A_j)$. -/
noncomputable def normSquareMat [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) : ℕ → Matrix n n 𝕜
  | 0 => A
  | j + 1 => normSquareStep (normSquareMat A j)

/-- Definitional recursion formula for `normSquareMat`. -/
theorem normSquareMat_def [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (j : ℕ) :
    normSquareMat A j =
      match j with | 0 => A | j + 1 => normSquareStep (normSquareMat A j) := by
  cases j <;> rfl

@[simp, grind =]
theorem normSquareMat_zero [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)] (A : Matrix n n 𝕜) :
    normSquareMat A 0 = A := by rfl

@[simp, grind =]
theorem normSquareMat_succ [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (j : ℕ) :
    normSquareMat A (j + 1) = normSquareStep (normSquareMat A j) := by rfl

@[simp, grind =]
theorem normSquareMat_zero_left [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)] (j : ℕ) :
    normSquareMat (0 : Matrix n n 𝕜) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [normSquareMat_succ, ih, normSquareStep_zero]

/-- Projected eigenvector estimate $x_f = A_j x_0$ after $j$ normalized matrix-squaring steps. -/
noncomputable def expPowerIterVec [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) : n → 𝕜 :=
  normSquareMat A j *ᵥ x₀

/-- Definitional unfolding of `expPowerIterVec`. -/
theorem expPowerIterVec_def [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) :
    expPowerIterVec A x₀ j = normSquareMat A j *ᵥ x₀ := by rfl

@[simp, grind =]
theorem expPowerIterVec_zero [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) :
    expPowerIterVec A x₀ 0 = A *ᵥ x₀ := by rfl

@[simp, grind =]
theorem expPowerIterVec_zero_left [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (x₀ : n → 𝕜) (j : ℕ) : expPowerIterVec (0 : Matrix n n 𝕜) x₀ j = 0 := by
  rw [expPowerIterVec_def, normSquareMat_zero_left, Matrix.zero_mulVec]

@[simp, grind =]
theorem expPowerIterVec_zero_right [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (j : ℕ) : expPowerIterVec A 0 j = 0 := by
  rw [expPowerIterVec_def, Matrix.mulVec_zero]

/-- Rayleigh quotient eigenvalue estimate $(x_f^\dagger A x_f) / (x_f^\dagger x_f)$ evaluated at
$x_f = \mathrm{expPowerIterVec}(A, x_0, j)$. -/
noncomputable def expPowerIterRayleigh [Field 𝕜] [StarRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) : 𝕜 :=
  rayleighQuotient A (expPowerIterVec A x₀ j)

/-- Definitional unfolding of `expPowerIterRayleigh`. -/
theorem expPowerIterRayleigh_def [Field 𝕜] [StarRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) :
    expPowerIterRayleigh A x₀ j = rayleighQuotient A (expPowerIterVec A x₀ j) := by rfl

@[simp, grind =]
theorem expPowerIterRayleigh_zero_left [Field 𝕜] [StarRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (x₀ : n → 𝕜) (j : ℕ) : expPowerIterRayleigh (0 : Matrix n n 𝕜) x₀ j = 0 := by
  rw [expPowerIterRayleigh_def, rayleighQuotient_zero_left]

@[simp, grind =]
theorem expPowerIterRayleigh_zero_right [Field 𝕜] [StarRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    (A : Matrix n n 𝕜) (j : ℕ) : expPowerIterRayleigh A 0 j = 0 := by
  rw [expPowerIterRayleigh_def, expPowerIterVec_zero_right, rayleighQuotient_zero_right]

end ArbitraryMatrixNormDefs

/-! ### Telescoping closed forms, direction collinearity, and matrix-norm independence -/

section ArbitraryMatrixNormTheory

private lemma isMatrixNorm_pos {n 𝕜 : Type*} [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] {M : Matrix n n 𝕜} (hM : M ≠ 0) : 0 < ‖M‖ :=
  (IsMatrixNorm.norm_nonneg M).lt_of_ne' (mt (IsMatrixNorm.norm_eq_zero_iff M).mp hM)

private lemma isMatrixNorm_ne_zero {n 𝕜 : Type*} [CommRing 𝕜] [Module ℝ 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] {M : Matrix n n 𝕜} (hM : M ≠ 0) : ‖M‖ ≠ 0 :=
  (isMatrixNorm_pos hM).ne'

variable {n 𝕜 : Type*} [Fintype n]

/-- Exact telescoping identity for normalized repeated squaring: for every $j \ge 1$ and any
vector-space norm on `Matrix n n 𝕜`, the $j$-th iterate equals $\|A^{2^j}\|^{-1} A^{2^j}$
unconditionally (including nilpotent or zero powers). -/
theorem normSquareMat_eq_inv_norm_smul_pow [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] (A : Matrix n n 𝕜) {j : ℕ} (hj : 1 ≤ j) :
    normSquareMat A j = (‖A ^ (2 ^ j)‖⁻¹ : ℝ) • (A ^ (2 ^ j)) := by
  induction j with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [normSquareMat_succ, normSquareMat_zero, normSquareStep_def, pow_one, sq]
    · have hpow_add : A ^ (2 ^ m) * A ^ (2 ^ m) = A ^ (2 ^ (m + 1)) := by
        rw [← pow_add, pow_succ, mul_two]
      rw [normSquareMat_succ, ih hm, normSquareStep_def, smul_mul_smul_comm, hpow_add]
      by_cases hzero : A ^ (2 ^ m) = 0
      · have hnext : A ^ (2 ^ (m + 1)) = 0 := by rw [← hpow_add, hzero, mul_zero]
        rw [hnext, smul_zero, smul_zero]
      · have hpos : 0 < ‖A ^ (2 ^ m)‖⁻¹ := inv_pos.mpr (isMatrixNorm_pos hzero)
        have hsq_pos : 0 < ‖A ^ (2 ^ m)‖⁻¹ * ‖A ^ (2 ^ m)‖⁻¹ := mul_pos hpos hpos
        rw [norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_inv, smul_smul,
          mul_comm _ ‖A ^ (2 ^ (m + 1))‖⁻¹, mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one]

/-- Normalized repeated squaring differs from unnormalized `repeatedSquare A j` by the inverse
matrix norm $\|\mathrm{repeatedSquare}(A, j)\|^{-1}$ for every $j \ge 1$. -/
theorem normSquareMat_eq_inv_norm_smul_repeatedSquare [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] (A : Matrix n n 𝕜) {j : ℕ} (hj : 1 ≤ j) :
    normSquareMat A j = (‖repeatedSquare A j‖⁻¹ : ℝ) • repeatedSquare A j := by
  classical
  rw [repeatedSquare_eq_pow, normSquareMat_eq_inv_norm_smul_pow A hj]

/-- Whenever $j \ge 1$ and $A^{2^j} \ne 0$, `normSquareMat A j` has unit matrix norm. -/
theorem norm_normSquareMat_eq_one [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {j : ℕ} (hj : 1 ≤ j)
    (hA : A ^ (2 ^ j) ≠ 0) : ‖normSquareMat A j‖ = 1 := by
  rw [normSquareMat_eq_inv_norm_smul_pow A hj, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (IsMatrixNorm.norm_nonneg _)),
    inv_mul_cancel₀ (isMatrixNorm_ne_zero hA)]

/-- Closed-form representation of `expPowerIterVec A x₀ j` for $j \ge 1$ as
$\|A^{2^j}\|^{-1} (A^{2^j} x_0)$. -/
theorem expPowerIterVec_eq_inv_norm_smul_pow_mulVec [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] (A : Matrix n n 𝕜) (x₀ : n → 𝕜) {j : ℕ}
    (hj : 1 ≤ j) :
    expPowerIterVec A x₀ j = (‖A ^ (2 ^ j)‖⁻¹ : ℝ) • ((A ^ (2 ^ j)) *ᵥ x₀) := by
  rw [expPowerIterVec_def, normSquareMat_eq_inv_norm_smul_pow A hj, ← algebraMap_smul 𝕜,
    Matrix.smul_mulVec, algebraMap_smul]

/-- Whenever $(A^{2^j}) x_0 \ne 0$, the matrix power $A^{2^j}$ is nonzero. -/
theorem pow_two_pow_ne_zero_of_mulVec_ne_zero [DecidableEq n] [CommRing 𝕜] {A : Matrix n n 𝕜}
    {x₀ : n → 𝕜} {j : ℕ} (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) : A ^ (2 ^ j) ≠ 0 := by
  intro hzero; apply hx; rw [hzero, Matrix.zero_mulVec]

/-- Whenever $(A^{2^j}) x_0 \ne 0$, `expPowerIterVec A x₀ j` is nonzero. -/
theorem expPowerIterVec_ne_zero [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ}
    (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) : expPowerIterVec A x₀ j ≠ 0 := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa [expPowerIterVec_zero] using hx
  · rw [expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj]
    exact smul_ne_zero (inv_ne_zero (isMatrixNorm_ne_zero
      (pow_two_pow_ne_zero_of_mulVec_ne_zero hx))) hx

/-- Direction collinearity between $2^j$-step normalized power iteration and $j$-step normalized
repeated squaring: for $j \ge 1$ and $(A^{2^j}) x_0 \ne 0$, `powerIterVec A x₀ (2 ^ j)` equals
$(\|A^{2^j}\| / \|A^{2^j} x_0\|) \cdot \mathrm{expPowerIterVec}(A, x_0, j)$. -/
theorem powerIterVec_two_pow_eq_smul_expPowerIterVec [DecidableEq n] [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ} (hj : 1 ≤ j)
    (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) :
    powerIterVec A x₀ (2 ^ j) =
      (‖A ^ (2 ^ j)‖ / ‖(A ^ (2 ^ j)) *ᵥ x₀‖ : ℝ) • expPowerIterVec A x₀ j := by
  have hk : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hmat : A ^ (2 ^ j) ≠ 0 := pow_two_pow_ne_zero_of_mulVec_ne_zero hx
  rw [powerIterVec_eq_inv_norm_smul_pow A x₀ hk,
    expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj, smul_smul, div_eq_mul_inv,
    mul_comm ‖A ^ (2 ^ j)‖ _, mul_assoc, mul_inv_cancel₀ (isMatrixNorm_ne_zero hmat), mul_one]

/-- Euclidean unit normalization is invariant under scaling by any positive real scalar. -/
theorem unitNormalize_pos_real_smul [RCLike 𝕜] {r : ℝ} (hr : 0 < r) (v : n → 𝕜) :
    unitNormalize (r • v) = unitNormalize v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hstar : star (r • v) = r • star v := by
      ext i; simp [RCLike.real_smul_eq_coe_mul, ← starRingEnd_apply]
    have hdot : RCLike.re (dotProduct (star (r • v)) (r • v)) =
        r ^ 2 * RCLike.re (dotProduct (star v) v) := by
      rw [hstar]
      simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_dotProduct, dotProduct_smul,
        smul_eq_mul, ← mul_assoc]
      have hmul : ((r : 𝕜) * (r : 𝕜)) * dotProduct (star v) v =
          ((r ^ 2 : ℝ) : 𝕜) * dotProduct (star v) v := by push_cast; ring
      rw [hmul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
    have hsc : ((r * Real.sqrt (RCLike.re (dotProduct (star v) v)))⁻¹ : ℝ) * r =
        (Real.sqrt (RCLike.re (dotProduct (star v) v)))⁻¹ := by
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
    rw [unitNormalize_def, unitNormalize_def, hdot, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr.le, smul_smul, hsc]

/-- For every step $j \in \mathbb{N}$ (without any nonvanishing hypothesis), the Euclidean unit
normalization of `expPowerIterVec A x₀ j` coincides identically with that of
`powerIterVec A x₀ (2 ^ j)`. -/
theorem unitNormalize_expPowerIterVec_eq_powerIterVec [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) :
    unitNormalize (expPowerIterVec A x₀ j) = unitNormalize (powerIterVec A x₀ (2 ^ j)) := by
  classical
  rw [powerIterVec_eq_inv_norm_smul_pow A x₀ Nat.one_le_two_pow]
  by_cases hx : (A ^ (2 ^ j)) *ᵥ x₀ = 0
  · rcases j.eq_zero_or_pos with rfl | hj
    · rw [pow_zero, pow_one] at hx
      simp [expPowerIterVec_zero, hx]
    · simp [expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj, hx]
  · rw [unitNormalize_pos_real_smul (inv_pos.mpr (norm_pos_iff.mpr hx))]
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [expPowerIterVec_zero, pow_zero, pow_one]
    · rw [expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj,
        unitNormalize_pos_real_smul (inv_pos.mpr (isMatrixNorm_pos
          (pow_two_pow_ne_zero_of_mulVec_ne_zero hx)))]

/-- Exact agreement of `expPowerIterRayleigh A x₀ j` with the Rayleigh quotient of $(A^{2^j}) x_0$
whenever $(A^{2^j}) x_0 \ne 0$. -/
theorem expPowerIterRayleigh_eq_rayleighQuotient_pow [DecidableEq n] [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ}
    (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) :
    expPowerIterRayleigh A x₀ j = rayleighQuotient A ((A ^ (2 ^ j)) *ᵥ x₀) := by
  rw [expPowerIterRayleigh_def]
  rcases j.eq_zero_or_pos with rfl | hj
  · rw [expPowerIterVec_zero, pow_zero, pow_one]
  · rw [expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj]
    exact rayleighQuotient_real_smul A
      (inv_ne_zero (isMatrixNorm_ne_zero (pow_two_pow_ne_zero_of_mulVec_ne_zero hx))) _

/-- Exact agreement of `expPowerIterRayleigh A x₀ j` with
`rayleighQuotient A (powerIterVec A x₀ (2 ^ j))` whenever $(A^{2^j}) x_0 \ne 0$. -/
theorem expPowerIterRayleigh_eq_rayleighQuotient_powerIterVec [DecidableEq n] [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ}
    (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) :
    expPowerIterRayleigh A x₀ j = rayleighQuotient A (powerIterVec A x₀ (2 ^ j)) := by
  rw [expPowerIterRayleigh_eq_rayleighQuotient_pow hx, rayleighQuotient_powerIterVec hx]

/-- Matrix-norm independence of the Rayleigh quotient in normalized repeated squaring: any two
vector-space norms on `Matrix n n 𝕜` yield the exact same eigenvalue estimate
`expPowerIterRayleigh` whenever $(A^{2^j}) x_0 \ne 0$. -/
theorem expPowerIterRayleigh_norm_indep [DecidableEq n] [RCLike 𝕜]
    (N₁ : Norm (Matrix n n 𝕜)) (hN₁ : @IsMatrixNorm n 𝕜 _ _ N₁)
    (N₂ : Norm (Matrix n n 𝕜)) (hN₂ : @IsMatrixNorm n 𝕜 _ _ N₂)
    {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ} (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) :
    @expPowerIterRayleigh n 𝕜 _ _ _ _ N₁ A x₀ j =
      @expPowerIterRayleigh n 𝕜 _ _ _ _ N₂ A x₀ j := by
  rw [@expPowerIterRayleigh_eq_rayleighQuotient_pow n 𝕜 _ _ _ N₁ hN₁ A x₀ j hx,
    @expPowerIterRayleigh_eq_rayleighQuotient_pow n 𝕜 _ _ _ N₂ hN₂ A x₀ j hx]

end ArbitraryMatrixNormTheory

/-! ### Double-exponential convergence and rank-one spectral projector under any matrix norm -/

section ArbitraryMatrixNormConvergence

private lemma tendsto_two_pow_atTop :
    Filter.Tendsto (fun j : ℕ ↦ (2 ^ j : ℕ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun j ↦ j.lt_two_pow_self.le) Filter.tendsto_id

private lemma isMatrixNorm_zero {n 𝕜 : Type*} [RCLike 𝕜] [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] :
    ‖(0 : Matrix n n 𝕜)‖ = 0 :=
  (IsMatrixNorm.norm_eq_zero_iff 0).mpr rfl

private lemma isMatrixNorm_neg {n 𝕜 : Type*} [RCLike 𝕜] [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜]
    (M : Matrix n n 𝕜) : ‖-M‖ = ‖M‖ := by
  have hneg : -M = (-1 : ℝ) • M := by rw [neg_one_smul]
  rw [hneg, norm_smul, norm_neg, norm_one, one_mul]

private lemma isMatrixNorm_sum_le {n 𝕜 ι : Type*} [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] (s : Finset ι) (g : ι → Matrix n n 𝕜) :
    ‖∑ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isMatrixNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [IsMatrixNorm.norm_add_le (g a) (∑ i ∈ s, g i), ih]

private lemma isMatrixNorm_ks_smul_le {n 𝕜 : Type*} [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] (c : 𝕜) (M : Matrix n n 𝕜) :
    ‖c • M‖ ≤ ‖c‖ * (‖M‖ + ‖(RCLike.I : 𝕜) • M‖) := by
  have hc : c • M = (RCLike.re c : ℝ) • M + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • M) := by
    conv_lhs => rw [← RCLike.re_add_im c]
    rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
  rw [hc]
  refine (IsMatrixNorm.norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |RCLike.re c| * ‖M‖ + |RCLike.im c| * ‖(RCLike.I : 𝕜) • M‖
      ≤ ‖c‖ * ‖M‖ + ‖c‖ * ‖(RCLike.I : 𝕜) • M‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (RCLike.abs_re_le_norm c) (IsMatrixNorm.norm_nonneg _))
        (mul_le_mul_of_nonneg_right (RCLike.abs_im_le_norm c) (IsMatrixNorm.norm_nonneg _))
    _ = ‖c‖ * (‖M‖ + ‖(RCLike.I : 𝕜) • M‖) := by ring

private lemma tendsto_sum_finset_zero {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_norm_of_tendsto_matrix {n 𝕜 α : Type*} [Finite n] {l : Filter α} [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {F : α → Matrix n n 𝕜} {M : Matrix n n 𝕜}
    (hF : Filter.Tendsto F l (nhds M)) :
    Filter.Tendsto (fun k ↦ ‖F k‖) l (nhds ‖M‖) := by
  classical
  let _ := Fintype.ofFinite n
  let w : n → n → ℝ := fun r c ↦
    ‖Matrix.single r c (1 : 𝕜)‖ + ‖(RCLike.I : 𝕜) • Matrix.single r c (1 : 𝕜)‖
  have hbound : ∀ D : Matrix n n 𝕜, ‖D‖ ≤ ∑ r : n, ∑ c : n, ‖D r c‖ * w r c := fun D ↦ by
    have hD : D = ∑ r : n, ∑ c : n, D r c • Matrix.single r c (1 : 𝕜) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    conv_lhs => rw [hD]
    refine (isMatrixNorm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (isMatrixNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    exact isMatrixNorm_ks_smul_le (D r c) (Matrix.single r c (1 : 𝕜))
  have hsub_zero : Filter.Tendsto (fun k ↦ ‖F k - M‖) l (nhds 0) := by
    have hentry : ∀ r c : n, Filter.Tendsto (fun k ↦ ‖(F k - M) r c‖ * w r c) l (nhds 0) :=
      fun r c ↦ by
        have hrc : Filter.Tendsto (fun k ↦ F k r c) l (nhds (M r c)) :=
          ((continuous_id.matrix_elem r c).tendsto M).comp hF
        have hn : Filter.Tendsto (fun k ↦ ‖F k r c - M r c‖) l (nhds 0) := by
          simpa using (hrc.sub (tendsto_const_nhds (x := M r c))).norm
        simpa using hn.mul_const (w r c)
    exact squeeze_zero (fun _ ↦ IsMatrixNorm.norm_nonneg _) (fun k ↦ hbound (F k - M))
      (tendsto_sum_finset_zero Finset.univ fun r _ ↦
        tendsto_sum_finset_zero Finset.univ fun c _ ↦ hentry r c)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsub_zero
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := IsMatrixNorm.norm_add_le (F k - M) M
    rw [sub_add_cancel] at h1; linarith
  · have h2 := IsMatrixNorm.norm_add_le (-(F k - M)) (F k)
    have heq : -(F k - M) + F k = M := by abel
    rw [heq, isMatrixNorm_neg] at h2; linarith

variable {n 𝕜 : Type*} [Fintype n]

private lemma norm_unitNormalize_smul_sub_le [RCLike 𝕜] (A : Matrix n n 𝕜) (μ : 𝕜)
    {w : n → 𝕜} (hw1 : ‖w‖ = 1) :
    ‖A *ᵥ unitNormalize w - μ • unitNormalize w‖ ≤ ‖A *ᵥ w - μ • w‖ := by
  have hsum_eq : RCLike.re (dotProduct (star w) w) = ∑ i : n, ‖w i‖ ^ 2 := by
    have hdot : dotProduct (star w) w = (algebraMap ℝ 𝕜) (∑ i : n, ‖w i‖ ^ 2) := by
      rw [dotProduct, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, ← starRingEnd_apply, RCLike.conj_mul, RCLike.algebraMap_eq_ofReal,
        RCLike.ofReal_pow]
    rw [hdot, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  have hle_sqrt : 1 ≤ Real.sqrt (RCLike.re (dotProduct (star w) w)) := by
    have h_sup : ‖w‖ ≤ Real.sqrt (∑ i : n, ‖w i‖ ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg (w i))]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖w r‖) (Finset.mem_univ i))
    rwa [hw1, ← hsum_eq] at h_sup
  have hinv_le : (Real.sqrt (RCLike.re (dotProduct (star w) w)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hle_sqrt
  have hinv_nonneg : 0 ≤ (Real.sqrt (RCLike.re (dotProduct (star w) w)))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hres : A *ᵥ unitNormalize w - μ • unitNormalize w =
      ((Real.sqrt (RCLike.re (dotProduct (star w) w)))⁻¹ : ℝ) • (A *ᵥ w - μ • w) := by
    rw [unitNormalize_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.mulVec_smul,
      smul_comm μ, ← smul_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hres, norm_smul, Real.norm_of_nonneg hinv_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) hinv_le

variable [DecidableEq n]

/-- Quantitative double-exponential bound on the subdominant remainder of
$(d_{i_0}^{2^j})^{-1} A^{2^j} (U y)$ whenever $\|d_i / d_{i_0}\| \le \rho$ for all $i \ne i_0$. -/
theorem norm_inv_pow_two_pow_smul_sub_le [RCLike 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ}
    {d : n → 𝕜} {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖d i / d i₀‖ ≤ ρ) (y : n → 𝕜) (j : ℕ) :
    ‖(d i₀ ^ (2 ^ j))⁻¹ • ((A ^ (2 ^ j)) *ᵥ ((U : Matrix n n 𝕜) *ᵥ y)) -
        y i₀ • (U : Matrix n n 𝕜)ᵀ i₀‖ ≤
      (∑ i ∈ Finset.univ.erase i₀, ‖y i‖ * ‖(U : Matrix n n 𝕜)ᵀ i‖) * ρ ^ (2 ^ j) :=
  norm_inv_pow_smul_pow_mulVec_sub_le hA hd₀ hρ y (2 ^ j)

/-- Unconditional double-exponential Rayleigh quotient convergence for normalized repeated squaring
under any vector-space norm on `Matrix n n 𝕜` over $\mathbb{R}$ or $\mathbb{C}$. -/
theorem tendsto_expPowerIterRayleigh [RCLike 𝕜] [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜]
    {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun j : ℕ ↦ expPowerIterRayleigh A x₀ j) Filter.atTop (nhds (d i₀)) := by
  refine ((tendsto_rayleighQuotient_powerIterVec hA hd₀ hd_dom hx₀).comp
    tendsto_two_pow_atTop).congr fun j ↦ ?_
  exact (expPowerIterRayleigh_eq_rayleighQuotient_powerIterVec
    (pow_mulVec_ne_zero_of_coord hA hd₀ hx₀ (2 ^ j))).symm

/-- Convergence of the Euclidean-normalized eigenvector residual
$A \hat{x}_j - d_{i_0} \hat{x}_j \to 0$ for
$\hat{x}_j = \mathrm{unitNormalize}(\mathrm{expPowerIterVec}(A, x_0, j))$. -/
theorem tendsto_mulVec_sub_dominant_smul_unitNormalize_expPowerIterVec [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto
      (fun j : ℕ ↦
        A *ᵥ unitNormalize (expPowerIterVec A x₀ j) -
          d i₀ • unitNormalize (expPowerIterVec A x₀ j))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow := ((tendsto_mulVec_sub_dominant_smul_powerIterVec hA hd₀ hd_dom hx₀).comp
    tendsto_two_pow_atTop).norm
  rw [norm_zero] at hpow
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hpow
  rw [unitNormalize_expPowerIterVec_eq_powerIterVec]
  exact norm_unitNormalize_smul_sub_le A (d i₀)
    (norm_powerIterVec_eq_one Nat.one_le_two_pow (pow_mulVec_ne_zero_of_coord hA hd₀ hx₀ (2 ^ j)))

/-- Convergence of the empirical eigenpair residual
$A \hat{x}_j - \mathrm{expPowerIterRayleigh}(A, x_0, j) \cdot \hat{x}_j \to 0$ for
$\hat{x}_j = \mathrm{unitNormalize}(\mathrm{expPowerIterVec}(A, x_0, j))$. -/
theorem tendsto_mulVec_sub_rayleigh_smul_unitNormalize_expPowerIterVec [RCLike 𝕜]
    [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto
      (fun j : ℕ ↦
        A *ᵥ unitNormalize (expPowerIterVec A x₀ j) -
          expPowerIterRayleigh A x₀ j • unitNormalize (expPowerIterVec A x₀ j))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow := ((tendsto_mulVec_sub_rayleigh_smul_powerIterVec hA hd₀ hd_dom hx₀).comp
    tendsto_two_pow_atTop).norm
  rw [norm_zero] at hpow
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hpow
  have hnz := pow_mulVec_ne_zero_of_coord hA hd₀ hx₀ (2 ^ j)
  rw [unitNormalize_expPowerIterVec_eq_powerIterVec,
    expPowerIterRayleigh_eq_rayleighQuotient_powerIterVec hnz]
  exact norm_unitNormalize_smul_sub_le A _ (norm_powerIterVec_eq_one Nat.one_le_two_pow hnz)

/-- Rank-one spectral projector $U E_{i_0, i_0} U^{-1}$ onto the $i_0$-th eigenspace column of an
invertible diagonalizing matrix $U$. -/
def spectralProjector [CommRing 𝕜] (U : (Matrix n n 𝕜)ˣ) (i₀ : n) : Matrix n n 𝕜 :=
  (U : Matrix n n 𝕜) * Matrix.single i₀ i₀ 1 * (↑U⁻¹ : Matrix n n 𝕜)

/-- Definitional unfolding of `spectralProjector`. -/
theorem spectralProjector_def [CommRing 𝕜] (U : (Matrix n n 𝕜)ˣ) (i₀ : n) :
    spectralProjector U i₀ =
      (U : Matrix n n 𝕜) * Matrix.single i₀ i₀ 1 * (↑U⁻¹ : Matrix n n 𝕜) := by rfl

/-- Idempotence $P^2 = P$ of `spectralProjector`. -/
@[simp, grind =]
theorem spectralProjector_sq [CommRing 𝕜] (U : (Matrix n n 𝕜)ˣ) (i₀ : n) :
    spectralProjector U i₀ * spectralProjector U i₀ = spectralProjector U i₀ := by
  calc
    spectralProjector U i₀ * spectralProjector U i₀
      = (U : Matrix n n 𝕜) * Matrix.single i₀ i₀ 1 *
          ((↑U⁻¹ : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) *
          Matrix.single i₀ i₀ 1 * (↑U⁻¹ : Matrix n n 𝕜) := by
        simp only [spectralProjector_def, mul_assoc]
    _ = (U : Matrix n n 𝕜) * (Matrix.single i₀ i₀ 1 * Matrix.single i₀ i₀ 1) *
          (↑U⁻¹ : Matrix n n 𝕜) := by rw [Units.inv_mul, mul_one, mul_assoc (U : Matrix n n 𝕜)]
    _ = spectralProjector U i₀ := by
        rw [Matrix.single_mul_single_same, mul_one, spectralProjector_def]

/-- Over a nontrivial commutative ring, every rank-one `spectralProjector` is nonzero. -/
theorem spectralProjector_ne_zero [CommRing 𝕜] [Nontrivial 𝕜] (U : (Matrix n n 𝕜)ˣ) (i₀ : n) :
    spectralProjector U i₀ ≠ 0 := by
  intro hzero
  have hsingle : Matrix.single i₀ i₀ (1 : 𝕜) = 0 := by
    calc
      Matrix.single i₀ i₀ (1 : 𝕜)
        = ((↑U⁻¹ : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) * Matrix.single i₀ i₀ 1 *
            ((↑U⁻¹ : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) := by rw [Units.inv_mul, one_mul, mul_one]
      _ = (↑U⁻¹ : Matrix n n 𝕜) * spectralProjector U i₀ * (U : Matrix n n 𝕜) := by
          simp only [spectralProjector_def, mul_assoc]
      _ = 0 := by rw [hzero, mul_zero, zero_mul]
  have h10 := congr_fun (congr_fun hsingle i₀) i₀
  simp at h10

/-- Action of `spectralProjector U i₀` on a vector $x$: it extracts the $i_0$-th coordinate of
$U^{-1} x$ along the eigenvector column $U^{\mathsf{T}} i_0$. -/
@[simp, grind =]
theorem spectralProjector_mulVec [CommRing 𝕜] (U : (Matrix n n 𝕜)ˣ) (i₀ : n) (x : n → 𝕜) :
    spectralProjector U i₀ *ᵥ x = ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x) i₀ • (U : Matrix n n 𝕜)ᵀ i₀ := by
  rw [spectralProjector_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsingle : Matrix.single i₀ i₀ (1 : 𝕜) *ᵥ ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x) =
      ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x) i₀ • Pi.single i₀ 1 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
    · by_cases hri : i₀ = r
      · subst hri; simp
      · have hne : r ≠ i₀ := Ne.symm hri
        simp [hri, hne]
    · intro b _ hbi; simp [hbi.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [hsingle, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl

/-- Left multiplication of `spectralProjector U i₀` by $A = U \mathrm{diag}(d) U^{-1}$ scales by
the eigenvalue $d_{i_0}$. -/
theorem mul_spectralProjector [CommRing 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜)) (i₀ : n) :
    A * spectralProjector U i₀ = d i₀ • spectralProjector U i₀ := by
  have hdiag : Matrix.diagonal d * Matrix.single i₀ i₀ (1 : 𝕜) =
      d i₀ • Matrix.single i₀ i₀ (1 : 𝕜) := by
    ext r c
    simp only [Matrix.diagonal_mul, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h.1]
    · simp
  calc
    A * spectralProjector U i₀
      = (U : Matrix n n 𝕜) * Matrix.diagonal d * ((↑U⁻¹ : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) *
          Matrix.single i₀ i₀ 1 * (↑U⁻¹ : Matrix n n 𝕜) := by
        rw [hA, spectralProjector_def]; simp only [mul_assoc]
    _ = (U : Matrix n n 𝕜) * (Matrix.diagonal d * Matrix.single i₀ i₀ 1) *
          (↑U⁻¹ : Matrix n n 𝕜) := by rw [Units.inv_mul, mul_one, mul_assoc (U : Matrix n n 𝕜)]
    _ = d i₀ • spectralProjector U i₀ := by
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, spectralProjector_def]

private lemma inv_pow_smul_pow_eq_add_erase_spectralProjector [Field 𝕜] {A : Matrix n n 𝕜}
    {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (k : ℕ) :
    (d i₀ ^ k)⁻¹ • A ^ k =
      spectralProjector U i₀ +
        ∑ i ∈ Finset.univ.erase i₀, ((d i / d i₀) ^ k) • spectralProjector U i := by
  have hdiag_sum : (d i₀ ^ k)⁻¹ • Matrix.diagonal (d ^ k) =
      ∑ i : n, ((d i / d i₀) ^ k) • Matrix.single i i (1 : 𝕜) := by
    ext r c
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.sum_apply]
    simp only [Pi.pow_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, Finset.sum_eq_single r]
      · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one, div_pow, div_eq_mul_inv, mul_comm]
      · intro b _ hbr; simp [hbr]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · rw [ite_eq_right hrc, mul_zero, Finset.sum_eq_zero]
      intro b _
      have hnot : ¬ (b = r ∧ b = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
      rw [ite_eq_right hnot, mul_zero]
  calc
    (d i₀ ^ k)⁻¹ • A ^ k
      = (U : Matrix n n 𝕜) * ((d i₀ ^ k)⁻¹ • Matrix.diagonal (d ^ k)) *
          (↑U⁻¹ : Matrix n n 𝕜) := by rw [pow_eq_mul_diagonal_pow hA k, Matrix.mul_smul,
            Matrix.smul_mul]
    _ = ∑ i : n, ((d i / d i₀) ^ k) • spectralProjector U i := by
        rw [hdiag_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, spectralProjector_def]
    _ = spectralProjector U i₀ +
          ∑ i ∈ Finset.univ.erase i₀, ((d i / d i₀) ^ k) • spectralProjector U i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), div_self hd₀, one_pow, one_smul]

/-- Rescaled matrix powers $(d_{i_0}^k)^{-1} A^k$ converge to `spectralProjector U i₀` whenever
$d_{i_0} \ne 0$ strictly dominates all other eigenvalues in modulus. -/
theorem inv_pow_smul_pow_tendsto_spectralProjector [RCLike 𝕜] {A : Matrix n n 𝕜}
    {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) :
    Filter.Tendsto (fun k : ℕ ↦ (d i₀ ^ k)⁻¹ • A ^ k) Filter.atTop
      (nhds (spectralProjector U i₀)) := by
  have hsum : Filter.Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.univ.erase i₀, ((d i / d i₀) ^ k) • spectralProjector U i)
      Filter.atTop (nhds 0) :=
    tendsto_sum_finset_zero (Finset.univ.erase i₀) fun i hi ↦ by
      simpa using (tendsto_div_dominant_pow_zero hd_dom
        (Finset.ne_of_mem_erase hi)).smul_const (spectralProjector U i)
  have hadd := (tendsto_const_nhds (x := spectralProjector U i₀)).add hsum
  rw [add_zero] at hadd
  exact hadd.congr fun k ↦ (inv_pow_smul_pow_eq_add_erase_spectralProjector hA hd₀ k).symm

/-- Whenever the strictly dominant eigenvalue $d_{i_0}$ is a nonzero real scalar
$\mu \in \mathbb{R} \setminus \{0\}$ (either $\mu > 0$ or $\mu < 0$), evenness of $2^j$ for
$j \ge 1$ ensures $\mu^{2^j} > 0$, so `normSquareMat A` converges under any vector-space matrix
norm to $\|\mathrm{spectralProjector}(U, i_0)\|^{-1} \mathrm{spectralProjector}(U, i_0)$. -/
theorem tendsto_normSquareMat_of_real_ne_zero [RCLike 𝕜] [Norm (Matrix n n 𝕜)] [IsMatrixNorm n 𝕜]
    {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n} {μ : ℝ}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : μ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) :
    Filter.Tendsto (normSquareMat A) Filter.atTop
      (nhds ((‖spectralProjector U i₀‖⁻¹ : ℝ) • spectralProjector U i₀)) := by
  have hd₀ : d i₀ ≠ 0 := by rw [hd_eq]; exact RCLike.ofReal_ne_zero.mpr hμ
  let Z : ℕ → Matrix n n 𝕜 := fun j ↦ (d i₀ ^ (2 ^ j))⁻¹ • A ^ (2 ^ j)
  let P : Matrix n n 𝕜 := spectralProjector U i₀
  have hZ : Filter.Tendsto Z Filter.atTop (nhds P) :=
    (inv_pow_smul_pow_tendsto_spectralProjector hA hd₀ hd_dom).comp tendsto_two_pow_atTop
  have hnorm_inv : Filter.Tendsto (fun j ↦ (‖Z j‖⁻¹ : ℝ)) Filter.atTop (nhds (‖P‖⁻¹ : ℝ)) :=
    (tendsto_norm_of_tendsto_matrix hZ).inv₀ (isMatrixNorm_ne_zero (spectralProjector_ne_zero U i₀))
  refine (hnorm_inv.smul hZ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hμ_even_pos : 0 < μ ^ (2 ^ (m + 1)) := by
    rw [pow_succ, pow_mul']; exact pow_pos (sq_pos_of_ne_zero hμ) (2 ^ m)
  have hscale : (μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1) = A ^ (2 ^ (m + 1)) := by
    change (μ ^ (2 ^ (m + 1)) : ℝ) • ((d i₀ ^ (2 ^ (m + 1)))⁻¹ • A ^ (2 ^ (m + 1))) =
      A ^ (2 ^ (m + 1))
    rw [← algebraMap_smul 𝕜 (μ ^ (2 ^ (m + 1))), smul_smul, map_pow, ← hd_eq,
      mul_inv_cancel₀ (pow_ne_zero _ hd₀), one_smul]
  calc
    (‖Z (m + 1)‖⁻¹ : ℝ) • Z (m + 1)
      = ((μ ^ (2 ^ (m + 1)) * ‖Z (m + 1)‖)⁻¹ * μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1) := by
        rw [mul_inv, mul_comm (μ ^ (2 ^ (m + 1)))⁻¹, mul_assoc,
          inv_mul_cancel₀ hμ_even_pos.ne', mul_one]
    _ = (‖(μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1)‖⁻¹ : ℝ) •
          ((μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1)) := by
        rw [norm_smul (μ ^ (2 ^ (m + 1)) : ℝ) (Z (m + 1)), Real.norm_of_nonneg hμ_even_pos.le,
          smul_smul]
    _ = (‖A ^ (2 ^ (m + 1))‖⁻¹ : ℝ) • A ^ (2 ^ (m + 1)) := by rw [hscale]
    _ = normSquareMat A (m + 1) := (normSquareMat_eq_inv_norm_smul_pow A hj).symm

/-- For every nonzero real dominant eigenvalue ($\mu > 0$ or $\mu < 0$), consecutive normalized
squared matrices satisfy $\|A_{j+1} - A_j\| \to 0$. -/
theorem tendsto_norm_sub_normSquareMat_of_real_ne_zero [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n} {μ : ℝ}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : μ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) :
    Filter.Tendsto (fun j : ℕ ↦ ‖normSquareMat A (j + 1) - normSquareMat A j‖)
      Filter.atTop (nhds 0) := by
  have hu := tendsto_normSquareMat_of_real_ne_zero hA hd_eq hμ hd_dom
  have hdiff := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hu).sub hu
  rw [sub_self] at hdiff
  simpa only [isMatrixNorm_zero] using tendsto_norm_of_tendsto_matrix hdiff

/-- Stopping-criterion termination for normalized repeated squaring: whenever the strictly dominant
eigenvalue is a nonzero real scalar $\mu \ne 0$, for every tolerance $\mathrm{tol} > 0$ there exists
$f \in \mathbb{N}$ with $\|A_{f+1} - A_f\| \le \mathrm{tol}$. -/
theorem exists_normSquareMat_stop_of_real_ne_zero [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n} {μ : ℝ}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : μ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ f : ℕ, ‖normSquareMat A (f + 1) - normSquareMat A f‖ ≤ tol :=
  ((tendsto_norm_sub_normSquareMat_of_real_ne_zero hA hd_eq hμ hd_dom).eventually
    (Iic_mem_nhds htol)).exists

/-- When the strictly dominant eigenvalue is a nonzero real scalar $\mu \ne 0$, the projected
vector sequence `expPowerIterVec A x₀` converges to
$\|\mathrm{spectralProjector}(U, i_0)\|^{-1} ((U^{-1} x_0)_{i_0} (U^{\mathsf{T}} i_0))$. -/
theorem tendsto_expPowerIterVec_of_real_ne_zero [RCLike 𝕜] [Norm (Matrix n n 𝕜)]
    [IsMatrixNorm n 𝕜] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ} {d : n → 𝕜} {i₀ : n} {μ : ℝ}
    (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd_eq : d i₀ = algebraMap ℝ 𝕜 μ) (hμ : μ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖)
    (x₀ : n → 𝕜) :
    Filter.Tendsto (expPowerIterVec A x₀) Filter.atTop
      (nhds ((‖spectralProjector U i₀‖⁻¹ : ℝ) •
        (((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ • (U : Matrix n n 𝕜)ᵀ i₀))) := by
  have hd₀ : d i₀ ≠ 0 := by rw [hd_eq]; exact RCLike.ofReal_ne_zero.mpr hμ
  let Z : ℕ → Matrix n n 𝕜 := fun j ↦ (d i₀ ^ (2 ^ j))⁻¹ • A ^ (2 ^ j)
  let P : Matrix n n 𝕜 := spectralProjector U i₀
  have hZ : Filter.Tendsto Z Filter.atTop (nhds P) :=
    (inv_pow_smul_pow_tendsto_spectralProjector hA hd₀ hd_dom).comp tendsto_two_pow_atTop
  have hnorm_inv : Filter.Tendsto (fun j ↦ (‖Z j‖⁻¹ : ℝ)) Filter.atTop (nhds (‖P‖⁻¹ : ℝ)) :=
    (tendsto_norm_of_tendsto_matrix hZ).inv₀ (isMatrixNorm_ne_zero (spectralProjector_ne_zero U i₀))
  let z_vec : ℕ → n → 𝕜 := fun j ↦ (d i₀ ^ (2 ^ j))⁻¹ • ((A ^ (2 ^ j)) *ᵥ x₀)
  have hz_vec := (tendsto_inv_pow_smul_pow_mulVec_of_coord hA hd₀ hd_dom x₀).comp
    tendsto_two_pow_atTop
  refine (hnorm_inv.smul hz_vec).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hμ_even_pos : 0 < μ ^ (2 ^ (m + 1)) := by
    rw [pow_succ, pow_mul']; exact pow_pos (sq_pos_of_ne_zero hμ) (2 ^ m)
  have hscale_mat : (μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1) = A ^ (2 ^ (m + 1)) := by
    change (μ ^ (2 ^ (m + 1)) : ℝ) • ((d i₀ ^ (2 ^ (m + 1)))⁻¹ • A ^ (2 ^ (m + 1))) =
      A ^ (2 ^ (m + 1))
    rw [← algebraMap_smul 𝕜 (μ ^ (2 ^ (m + 1))), smul_smul, map_pow, ← hd_eq,
      mul_inv_cancel₀ (pow_ne_zero _ hd₀), one_smul]
  have hscale_vec : (μ ^ (2 ^ (m + 1)) : ℝ) • z_vec (m + 1) = (A ^ (2 ^ (m + 1))) *ᵥ x₀ := by
    change (μ ^ (2 ^ (m + 1)) : ℝ) • ((d i₀ ^ (2 ^ (m + 1)))⁻¹ • ((A ^ (2 ^ (m + 1))) *ᵥ x₀)) =
      (A ^ (2 ^ (m + 1))) *ᵥ x₀
    rw [← algebraMap_smul 𝕜 (μ ^ (2 ^ (m + 1))), smul_smul, map_pow, ← hd_eq,
      mul_inv_cancel₀ (pow_ne_zero _ hd₀), one_smul]
  calc
    (‖Z (m + 1)‖⁻¹ : ℝ) • z_vec (m + 1)
      = ((μ ^ (2 ^ (m + 1)) * ‖Z (m + 1)‖)⁻¹ * μ ^ (2 ^ (m + 1)) : ℝ) • z_vec (m + 1) := by
        rw [mul_inv, mul_comm (μ ^ (2 ^ (m + 1)))⁻¹, mul_assoc,
          inv_mul_cancel₀ hμ_even_pos.ne', mul_one]
    _ = (‖(μ ^ (2 ^ (m + 1)) : ℝ) • Z (m + 1)‖⁻¹ : ℝ) •
          ((μ ^ (2 ^ (m + 1)) : ℝ) • z_vec (m + 1)) := by
        rw [norm_smul (μ ^ (2 ^ (m + 1)) : ℝ) (Z (m + 1)), Real.norm_of_nonneg hμ_even_pos.le,
          smul_smul]
    _ = (‖A ^ (2 ^ (m + 1))‖⁻¹ : ℝ) • ((A ^ (2 ^ (m + 1))) *ᵥ x₀) := by rw [hscale_mat, hscale_vec]
    _ = expPowerIterVec A x₀ (m + 1) :=
        (expPowerIterVec_eq_inv_norm_smul_pow_mulVec A x₀ hj).symm

end ArbitraryMatrixNormConvergence

/-! ### Entrywise max-norm specializations and real vs. complex spectral witnesses -/

section ElementwiseMaxNorm

open scoped Matrix.Norms.Elementwise

section MaxNormDefs

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Single step of normalized matrix squaring under the entrywise supremum norm
$\|M\| = \max_{r, c} \|M_{r, c}\|$. -/
noncomputable def maxNormSquareStep (A : Matrix n n 𝕜) : Matrix n n 𝕜 := normSquareStep A

/-- Definitional unfolding of `maxNormSquareStep`. -/
theorem maxNormSquareStep_def (A : Matrix n n 𝕜) :
    maxNormSquareStep A = (‖A * A‖⁻¹ : ℝ) • (A * A) := by rfl

@[simp, grind =]
theorem maxNormSquareStep_zero : maxNormSquareStep (0 : Matrix n n 𝕜) = 0 := by
  exact normSquareStep_zero

/-- Normalized repeated-squaring matrix sequence under the entrywise supremum norm. -/
noncomputable def maxNormSquareMat (A : Matrix n n 𝕜) : ℕ → Matrix n n 𝕜 := normSquareMat A

/-- Definitional identification of `maxNormSquareMat` with `normSquareMat` under the entrywise
supremum norm. -/
theorem maxNormSquareMat_def (A : Matrix n n 𝕜) (j : ℕ) :
    maxNormSquareMat A j = normSquareMat A j := by rfl

@[simp, grind =]
theorem maxNormSquareMat_zero (A : Matrix n n 𝕜) : maxNormSquareMat A 0 = A := by rfl

@[simp, grind =]
theorem maxNormSquareMat_succ (A : Matrix n n 𝕜) (j : ℕ) :
    maxNormSquareMat A (j + 1) = maxNormSquareStep (maxNormSquareMat A j) := by rfl

@[simp, grind =]
theorem maxNormSquareMat_zero_left (j : ℕ) : maxNormSquareMat (0 : Matrix n n 𝕜) j = 0 := by
  exact normSquareMat_zero_left j

/-- Projected eigenvector estimate $A_j x_0$ under the entrywise supremum matrix norm. -/
noncomputable def maxExpPowerIterVec (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) : n → 𝕜 :=
  expPowerIterVec A x₀ j

/-- Definitional unfolding of `maxExpPowerIterVec`. -/
theorem maxExpPowerIterVec_def (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) :
    maxExpPowerIterVec A x₀ j = maxNormSquareMat A j *ᵥ x₀ := by rfl

@[simp, grind =]
theorem maxExpPowerIterVec_zero (A : Matrix n n 𝕜) (x₀ : n → 𝕜) :
    maxExpPowerIterVec A x₀ 0 = A *ᵥ x₀ := by rfl

@[simp, grind =]
theorem maxExpPowerIterVec_zero_left (x₀ : n → 𝕜) (j : ℕ) :
    maxExpPowerIterVec (0 : Matrix n n 𝕜) x₀ j = 0 := by
  exact expPowerIterVec_zero_left x₀ j

@[simp, grind =]
theorem maxExpPowerIterVec_zero_right (A : Matrix n n 𝕜) (j : ℕ) :
    maxExpPowerIterVec A 0 j = 0 := by
  exact expPowerIterVec_zero_right A j

/-- Rayleigh quotient eigenvalue estimate under the entrywise supremum matrix norm. -/
noncomputable def maxExpPowerIterRayleigh (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) : 𝕜 :=
  expPowerIterRayleigh A x₀ j

/-- Definitional unfolding of `maxExpPowerIterRayleigh`. -/
theorem maxExpPowerIterRayleigh_def (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (j : ℕ) :
    maxExpPowerIterRayleigh A x₀ j = rayleighQuotient A (maxExpPowerIterVec A x₀ j) := by rfl

@[simp, grind =]
theorem maxExpPowerIterRayleigh_zero_left (x₀ : n → 𝕜) (j : ℕ) :
    maxExpPowerIterRayleigh (0 : Matrix n n 𝕜) x₀ j = 0 := by
  exact expPowerIterRayleigh_zero_left x₀ j

@[simp, grind =]
theorem maxExpPowerIterRayleigh_zero_right (A : Matrix n n 𝕜) (j : ℕ) :
    maxExpPowerIterRayleigh A 0 j = 0 := by
  exact expPowerIterRayleigh_zero_right A j

/-- Entrywise max-norm specialization of `tendsto_expPowerIterRayleigh`. -/
theorem tendsto_maxExpPowerIterRayleigh [DecidableEq n] {A : Matrix n n 𝕜} {U : (Matrix n n 𝕜)ˣ}
    {d : n → 𝕜} {i₀ : n} (hA : A = (U : Matrix n n 𝕜) * Matrix.diagonal d * (↑U⁻¹ : Matrix n n 𝕜))
    (hd₀ : d i₀ ≠ 0) (hd_dom : ∀ i ≠ i₀, ‖d i‖ < ‖d i₀‖) {x₀ : n → 𝕜}
    (hx₀ : ((↑U⁻¹ : Matrix n n 𝕜) *ᵥ x₀) i₀ ≠ 0) :
    Filter.Tendsto (fun j : ℕ ↦ maxExpPowerIterRayleigh A x₀ j) Filter.atTop (nhds (d i₀)) := by
  exact tendsto_expPowerIterRayleigh hA hd₀ hd_dom hx₀

/-- Concrete cross-norm agreement: the entrywise supremum, Frobenius, and $L^\infty$ operator
matrix norms produce the exact same Rayleigh quotient estimate whenever $(A^{2^j}) x_0 \ne 0$. -/
theorem maxExpPowerIterRayleigh_eq_frobenius_and_linftyOp [DecidableEq n]
    {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {j : ℕ} (hx : (A ^ (2 ^ j)) *ᵥ x₀ ≠ 0) :
    maxExpPowerIterRayleigh A x₀ j =
        @expPowerIterRayleigh n 𝕜 _ _ _ _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A x₀ j ∧
      maxExpPowerIterRayleigh A x₀ j =
        @expPowerIterRayleigh n 𝕜 _ _ _ _ Matrix.linftyOpSeminormedAddCommGroup.toNorm A x₀ j := by
  exact ⟨expPowerIterRayleigh_norm_indep _ isMatrixNorm_elementwise _ isMatrixNorm_frobenius hx,
    expPowerIterRayleigh_norm_indep _ isMatrixNorm_elementwise _ isMatrixNorm_linftyOp hx⟩

end MaxNormDefs

/-! #### Resolution of negative-dominant sign alternation via repeated squaring -/

/-- On `negDomMatrix = diag(-2, 1)` (where consecutive standard power-iteration vectors maintain
constant distance $2$), `maxNormSquareMat negDomMatrix` converges to $E_{0,0}$ because
$(-2)^{2^j} > 0$ for all $j \ge 1$. -/
theorem tendsto_maxNormSquareMat_negDomMatrix :
    Filter.Tendsto (maxNormSquareMat negDomMatrix) Filter.atTop
      (nhds (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ))) := by
  let U₁ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
  have hdiag : negDomMatrix =
      (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![-2, 1] *
        (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by simp [U₁, negDomMatrix_def]
  have hproj : spectralProjector U₁ (0 : Fin 2) = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) :=
    by simp [spectralProjector_def, U₁]
  have hnorm : ‖Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    have hdiag_e : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) =
        Matrix.diagonal ![(1 : ℝ), 0] := by ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hdiag_e, Matrix.norm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm ![(1 : ℝ), 0] 0)
  have htend := tendsto_normSquareMat_of_real_ne_zero hdiag (μ := -2) rfl (by norm_num)
    negDomMatrix_dominant_gap
  rwa [hproj, hnorm, inv_one, one_smul] at htend

/-- Unlike standard power iteration (`not_exists_powerIterVec_stop_negDomMatrix`), normalized
repeated squaring on `negDomMatrix` satisfies $\|A_{f+1} - A_f\| \le \mathrm{tol}$ for every
positive tolerance $\mathrm{tol} > 0$. -/
theorem exists_maxNormSquareMat_stop_negDomMatrix {tol : ℝ} (htol : 0 < tol) :
    ∃ f : ℕ, ‖maxNormSquareMat negDomMatrix (f + 1) - maxNormSquareMat negDomMatrix f‖ ≤ tol := by
  let U₁ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
  have hdiag : negDomMatrix =
      (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![-2, 1] *
        (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by simp [U₁, negDomMatrix_def]
  exact exists_normSquareMat_stop_of_real_ne_zero hdiag (μ := -2) rfl (by norm_num)
    negDomMatrix_dominant_gap htol

/-! #### Complex non-real dominant eigenvalue phase-oscillation counterexample -/

/-- Primitive cube root of unity $\omega = (-1 + i\sqrt{3}) / 2 \in \mathbb{C}$ used to witness
persistent phase oscillation under matrix squaring. -/
noncomputable def complexPhaseOmega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

/-- Definitional unfolding of `complexPhaseOmega`. -/
theorem complexPhaseOmega_def : complexPhaseOmega = (-1 + Complex.I * Real.sqrt 3) / 2 := by rfl

/-- Concrete $2 \times 2$ diagonal complex matrix $\mathrm{diag}(2\omega, 1)$ with strictly
dominant non-real eigenvalue $2\omega$. -/
noncomputable def complexPhaseMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![2 * complexPhaseOmega, 1]

/-- Definitional unfolding of `complexPhaseMatrix`. -/
theorem complexPhaseMatrix_def :
    complexPhaseMatrix = Matrix.diagonal ![2 * complexPhaseOmega, 1] := by rfl

@[simp, grind =]
theorem complexPhaseMatrix_apply (r c : Fin 2) :
    complexPhaseMatrix r c = if r = c then ![2 * complexPhaseOmega, 1] r else 0 := by
  rw [complexPhaseMatrix_def, Matrix.diagonal_apply]

/-- Initial vector $[1, 1]^{\mathsf{T}} \in \mathbb{C}^2$ for `complexPhaseMatrix`. -/
def complexPhaseInit : Fin 2 → ℂ := ![1, 1]

/-- Definitional unfolding of `complexPhaseInit`. -/
theorem complexPhaseInit_def : complexPhaseInit = ![1, 1] := by rfl

@[simp, grind =]
theorem complexPhaseInit_zero : complexPhaseInit 0 = 1 := by rfl

@[simp, grind =]
theorem complexPhaseInit_one : complexPhaseInit 1 = 1 := by rfl

private lemma complexPhaseOmega_sq :
    complexPhaseOmega ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  rw [complexPhaseOmega_def]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
      = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by
        ring
    _ = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by rw [Complex.I_sq, h3]; ring

/-- `complexPhaseOmega` is a cube root of unity: $\omega^3 = 1$. -/
theorem complexPhaseOmega_cube : complexPhaseOmega ^ 3 = 1 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    complexPhaseOmega ^ 3 = complexPhaseOmega ^ 2 * complexPhaseOmega := by ring
    _ = ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) := by
        rw [complexPhaseOmega_sq, complexPhaseOmega_def]
    _ = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = 1 := by rw [Complex.I_sq, h3]; norm_num

/-- `complexPhaseOmega` has unit modulus $\|\omega\| = 1$. -/
@[simp, grind =]
theorem norm_complexPhaseOmega : ‖complexPhaseOmega‖ = 1 := by
  have hpow : ‖complexPhaseOmega‖ ^ 3 = 1 := by
    rw [← norm_pow, complexPhaseOmega_cube, norm_one]
  nlinarith [norm_nonneg complexPhaseOmega, sq_nonneg (‖complexPhaseOmega‖ - 1)]

/-- The distance between $\omega^2$ and $\omega$ in $\mathbb{C}$ equals $\sqrt{3}$. -/
theorem norm_complexPhaseOmega_sq_sub :
    ‖complexPhaseOmega ^ 2 - complexPhaseOmega‖ = Real.sqrt 3 := by
  have hdiff : complexPhaseOmega ^ 2 - complexPhaseOmega = -(Complex.I * Real.sqrt 3) := by
    rw [complexPhaseOmega_sq, complexPhaseOmega_def]; ring
  rw [hdiff, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]

private lemma complexPhaseOmega_pow_two_pow (j : ℕ) :
    complexPhaseOmega ^ (2 ^ j) =
      if j % 2 = 0 then complexPhaseOmega else complexPhaseOmega ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : complexPhaseOmega ^ (2 ^ (j + 1)) = (complexPhaseOmega ^ (2 ^ j)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, ih]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left heven, ite_eq_right hodd]
    · have heven' : (j + 1) % 2 = 0 := by omega
      rw [ite_eq_right heven, ite_eq_left heven']
      calc
        (complexPhaseOmega ^ 2) ^ 2 = complexPhaseOmega ^ 3 * complexPhaseOmega := by ring
        _ = complexPhaseOmega := by rw [complexPhaseOmega_cube, one_mul]

private lemma norm_sub_complexPhaseOmega_pow_two_pow (j : ℕ) :
    ‖complexPhaseOmega ^ (2 ^ (j + 1)) - complexPhaseOmega ^ (2 ^ j)‖ = Real.sqrt 3 := by
  rw [complexPhaseOmega_pow_two_pow (j + 1), complexPhaseOmega_pow_two_pow j]
  by_cases heven : j % 2 = 0
  · have hodd : (j + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left heven, ite_eq_right hodd, norm_complexPhaseOmega_sq_sub]
  · have heven' : (j + 1) % 2 = 0 := by omega
    rw [ite_eq_right heven, ite_eq_left heven', norm_sub_rev, norm_complexPhaseOmega_sq_sub]

/-- Strict modulus dominance $\|1\| < \|2\omega\|$ of the eigenvalue $2\omega$ at index $0$ of
`complexPhaseMatrix`. -/
theorem complexPhaseMatrix_dominant_gap :
    ∀ i ≠ (0 : Fin 2),
      ‖![2 * complexPhaseOmega, (1 : ℂ)] i‖ < ‖![2 * complexPhaseOmega, (1 : ℂ)] 0‖ := by
  intro i hi; fin_cases i
  · exact False.elim (hi rfl)
  · simp [norm_complexPhaseOmega]

/-- On `complexPhaseMatrix` from `complexPhaseInit`, `maxExpPowerIterRayleigh` converges to the
strictly dominant non-real eigenvalue $2\omega$. -/
theorem tendsto_maxExpPowerIterRayleigh_complexPhaseMatrix :
    Filter.Tendsto (fun j : ℕ ↦ maxExpPowerIterRayleigh complexPhaseMatrix complexPhaseInit j)
      Filter.atTop (nhds (2 * complexPhaseOmega)) := by
  let U₁ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
  have hdiag : complexPhaseMatrix =
      (U₁ : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![2 * complexPhaseOmega, 1] *
        (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by simp [U₁, complexPhaseMatrix_def]
  have hd₀ : ![2 * complexPhaseOmega, (1 : ℂ)] 0 ≠ 0 := by
    intro h; have hn := congrArg Norm.norm h; simp [norm_complexPhaseOmega] at hn
  have hx₀ : ((↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ complexPhaseInit) 0 ≠ 0 := by simp [U₁]
  simpa using tendsto_maxExpPowerIterRayleigh hdiag hd₀ complexPhaseMatrix_dominant_gap hx₀

/-- Exact closed form of `maxNormSquareMat complexPhaseMatrix j` for all $j \ge 1$:
$\mathrm{diag}(\omega^{2^j}, 2^{-2^j})$. -/
theorem maxNormSquareMat_complexPhaseMatrix_eq {j : ℕ} (hj : 1 ≤ j) :
    maxNormSquareMat complexPhaseMatrix j =
      Matrix.diagonal ![complexPhaseOmega ^ (2 ^ j), ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)] := by
  have hpow : complexPhaseMatrix ^ (2 ^ j) =
      Matrix.diagonal ![(2 : ℂ) ^ (2 ^ j) * complexPhaseOmega ^ (2 ^ j), 1] := by
    rw [complexPhaseMatrix_def, Matrix.diagonal_pow]
    congr 1; ext i; fin_cases i <;> simp [mul_pow]
  have hnorm : ‖complexPhaseMatrix ^ (2 ^ j)‖ = (2 : ℝ) ^ (2 ^ j) := by
    rw [hpow, Matrix.norm_diagonal]
    have h0 : ‖(2 : ℂ) ^ (2 ^ j) * complexPhaseOmega ^ (2 ^ j)‖ = (2 : ℝ) ^ (2 ^ j) := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_two, norm_complexPhaseOmega, one_pow, mul_one]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      · exact h0.le
      · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · have hle0 := norm_le_pi_norm ![(2 : ℂ) ^ (2 ^ j) * complexPhaseOmega ^ (2 ^ j), 1] 0
      rwa [Matrix.cons_val_zero, h0] at hle0
  rw [maxNormSquareMat_def, normSquareMat_eq_inv_norm_smul_pow complexPhaseMatrix hj, hnorm, hpow]
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero,
      RCLike.real_smul_eq_coe_mul]
    push_cast; rw [← inv_pow, ← mul_assoc, ← mul_pow]; norm_num
  · simp
  · simp
  · simp [RCLike.real_smul_eq_coe_mul, ← inv_pow]

/-- Persistent phase jump under normalized repeated squaring: for every $j \ge 1$, consecutive
normalized squared matrices of `complexPhaseMatrix` maintain entrywise supremum distance
$\|A_{j+1} - A_j\| = \sqrt{3}$. -/
theorem norm_sub_maxNormSquareMat_complexPhaseMatrix_eq_sqrt_three {j : ℕ} (hj : 1 ≤ j) :
    ‖maxNormSquareMat complexPhaseMatrix (j + 1) - maxNormSquareMat complexPhaseMatrix j‖ =
      Real.sqrt 3 := by
  have hsub_diag :
      Matrix.diagonal ![complexPhaseOmega ^ (2 ^ (j + 1)), ((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ)] -
        Matrix.diagonal ![complexPhaseOmega ^ (2 ^ j), ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)] =
      Matrix.diagonal
        (![complexPhaseOmega ^ (2 ^ (j + 1)), ((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ)] -
          ![complexPhaseOmega ^ (2 ^ j), ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)]) := by
    ext r c; simp only [Matrix.sub_apply, Matrix.diagonal_apply, Pi.sub_apply]; split_ifs <;> simp
  rw [maxNormSquareMat_complexPhaseMatrix_eq (Nat.le_add_right_of_le hj),
    maxNormSquareMat_complexPhaseMatrix_eq hj, hsub_diag, Matrix.norm_diagonal]
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 3)).mpr fun i ↦ ?_
    fin_cases i
    · simpa using (norm_sub_complexPhaseOmega_pow_two_pow j).le
    · change ‖((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ) - ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)‖ ≤ Real.sqrt 3
      have h1 : ‖((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow).trans
          (by norm_num)
      have h2 : ‖((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow).trans
          (by norm_num)
      linarith [norm_sub_le ((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ) ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)]
  · have h0 := norm_le_pi_norm
      (![complexPhaseOmega ^ (2 ^ (j + 1)), ((2 : ℝ)⁻¹ ^ (2 ^ (j + 1)) : ℂ)] -
        ![complexPhaseOmega ^ (2 ^ j), ((2 : ℝ)⁻¹ ^ (2 ^ j) : ℂ)]) 0
    simpa [norm_sub_complexPhaseOmega_pow_two_pow j] using h0

/-- For every tolerance $\mathrm{tol} < \sqrt{3}$, no iteration index $f \in \mathbb{N}$ satisfies
$\|A_{f+1} - A_f\| \le \mathrm{tol}$ on `complexPhaseMatrix`. -/
theorem not_exists_maxNormSquareMat_stop_complexPhaseMatrix {tol : ℝ} (htol : tol < Real.sqrt 3) :
    ¬ ∃ f : ℕ,
      ‖maxNormSquareMat complexPhaseMatrix (f + 1) -
        maxNormSquareMat complexPhaseMatrix f‖ ≤ tol := by
  rintro ⟨f, hf⟩
  rcases f.eq_zero_or_pos with rfl | hf_pos
  · have h0_entry :
        (maxNormSquareMat complexPhaseMatrix 1 - maxNormSquareMat complexPhaseMatrix 0) 0 0 =
          (1 - 3 * Complex.I * Real.sqrt 3) / 2 := by
      rw [maxNormSquareMat_complexPhaseMatrix_eq (le_rfl : 1 ≤ 1), maxNormSquareMat_zero,
        complexPhaseMatrix_def, pow_one]
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      rw [complexPhaseOmega_sq, complexPhaseOmega_def]; ring
    have h0_norm_sq : ‖(1 - 3 * Complex.I * (Real.sqrt 3 : ℂ)) / 2‖ ^ 2 = 7 := by
      have h_eq : (1 - 3 * Complex.I * (Real.sqrt 3 : ℂ)) / 2 =
          ((1 / 2 : ℝ) : ℂ) + ((-3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h_eq, Complex.sq_norm, Complex.normSq_add_mul_I]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h0_ge : Real.sqrt 3 ≤
        ‖(maxNormSquareMat complexPhaseMatrix 1 - maxNormSquareMat complexPhaseMatrix 0) 0 0‖ := by
      rw [h0_entry, ← Real.sqrt_sq (norm_nonneg _), h0_norm_sq]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith [h0_ge.trans (Matrix.norm_apply_le_norm _ (i := 0) (j := 0))]
  · rw [norm_sub_maxNormSquareMat_complexPhaseMatrix_eq_sqrt_three hf_pos] at hf; linarith

end ElementwiseMaxNorm

/-! ### Vector-norm independence of standard power iteration -/

/-- Mixin characterizing a vector-space norm on `n → 𝕜` compatible with canonical entrywise vector
addition and $\mathbb{R}$-scalar multiplication. -/
class IsVectorNorm (n 𝕜 : Type*) [AddCommGroup (n → 𝕜)] [Module ℝ (n → 𝕜)]
    [Norm (n → 𝕜)] : Prop extends NormSMulClass ℝ (n → 𝕜) where
  norm_nonneg : ∀ x : n → 𝕜, 0 ≤ ‖x‖
  norm_eq_zero_iff : ∀ x : n → 𝕜, ‖x‖ = 0 ↔ x = 0
  norm_add_le : ∀ x y : n → 𝕜, ‖x + y‖ ≤ ‖x‖ + ‖y‖

/-- Euclidean $L^2$ norm structure on `n → 𝕜` transported from `EuclideanSpace 𝕜 n`. -/
@[instance_reducible]
noncomputable def euclideanVecNorm {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] : Norm (n → 𝕜) where
  norm x := ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖

/-- Definitional unfolding of `euclideanVecNorm` on a vector `x : n → 𝕜`. -/
theorem euclideanVecNorm_norm_def {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (x : n → 𝕜) :
    @Norm.norm (n → 𝕜) euclideanVecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ := by rfl

namespace EuclideanVecNorm

attribute [scoped instance 2000] euclideanVecNorm

end EuclideanVecNorm

section VectorNormInstances

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The canonical entrywise supremum `Pi` norm on `n → 𝕜` satisfies `IsVectorNorm`. -/
instance isVectorNorm_pi : IsVectorNorm n 𝕜 where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le

open scoped EuclideanVecNorm in
/-- The Euclidean $L^2$ norm `euclideanVecNorm` on `n → 𝕜` satisfies `IsVectorNorm`. -/
instance isVectorNorm_euclidean : IsVectorNorm n 𝕜 where
  norm_smul r x := by
    change ‖(WithLp.toLp 2 (r • x) : EuclideanSpace 𝕜 n)‖ =
      ‖r‖ * ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖
    rw [WithLp.toLp_smul, norm_smul]
  norm_nonneg x := norm_nonneg (WithLp.toLp 2 x : EuclideanSpace 𝕜 n)
  norm_eq_zero_iff x := by
    change ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ = 0 ↔ x = 0
    rw [norm_eq_zero, WithLp.toLp_eq_zero]
  norm_add_le x y := by
    change ‖(WithLp.toLp 2 (x + y) : EuclideanSpace 𝕜 n)‖ ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ + ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 n)‖
    rw [WithLp.toLp_add]
    exact norm_add_le _ _

end VectorNormInstances

section ArbitraryVectorNormPowerIter

private lemma isVectorNorm_pos {n 𝕜 : Type*} [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    [IsVectorNorm n 𝕜] {x : n → 𝕜} (hx : x ≠ 0) : 0 < ‖x‖ :=
  (IsVectorNorm.norm_nonneg x).lt_of_ne' (mt (IsVectorNorm.norm_eq_zero_iff x).mp hx)

private lemma isVectorNorm_ne_zero {n 𝕜 : Type*} [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    [IsVectorNorm n 𝕜] {x : n → 𝕜} (hx : x ≠ 0) : ‖x‖ ≠ 0 :=
  (isVectorNorm_pos hx).ne'

variable {n 𝕜 : Type*} [Fintype n]

/-- One step of normalized vector power iteration $x \mapsto \|A x\|^{-1} (A x)$ with respect to a
vector norm on `n → 𝕜`. -/
noncomputable def normPowerIterStep [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x : n → 𝕜) : n → 𝕜 :=
  (‖A *ᵥ x‖⁻¹ : ℝ) • (A *ᵥ x)

/-- Definitional unfolding of `normPowerIterStep`. -/
theorem normPowerIterStep_def [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x : n → 𝕜) :
    normPowerIterStep A x = (‖A *ᵥ x‖⁻¹ : ℝ) • (A *ᵥ x) := by rfl

@[simp, grind =]
theorem normPowerIterStep_zero_left [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)] (x : n → 𝕜) :
    normPowerIterStep (0 : Matrix n n 𝕜) x = 0 := by simp [normPowerIterStep_def]

@[simp, grind =]
theorem normPowerIterStep_zero_right [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)] (A : Matrix n n 𝕜) :
    normPowerIterStep A (0 : n → 𝕜) = 0 := by simp [normPowerIterStep_def]

/-- Sequence of normalized power-iteration vectors starting at $x_0$ with recurrence
$x_{k+1} = \mathrm{normPowerIterStep}(A, x_k) = \|A x_k\|^{-1} (A x_k)$ under a vector norm on
`n → 𝕜`. -/
noncomputable def normPowerIterVec [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) : ℕ → n → 𝕜
  | 0 => x₀
  | k + 1 => normPowerIterStep A (normPowerIterVec A x₀ k)

/-- Definitional recursion formula for `normPowerIterVec`. -/
theorem normPowerIterVec_def [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (k : ℕ) :
    normPowerIterVec A x₀ k =
      match k with | 0 => x₀ | k + 1 => normPowerIterStep A (normPowerIterVec A x₀ k) := by
  cases k <;> rfl

@[simp, grind =]
theorem normPowerIterVec_zero [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) :
    normPowerIterVec A x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem normPowerIterVec_succ [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (k : ℕ) :
    normPowerIterVec A x₀ (k + 1) = normPowerIterStep A (normPowerIterVec A x₀ k) := by rfl

@[simp, grind =]
theorem normPowerIterVec_zero_right [CommRing 𝕜] [Module ℝ 𝕜] [Norm (n → 𝕜)]
    (A : Matrix n n 𝕜) (k : ℕ) :
    normPowerIterVec A (0 : n → 𝕜) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [normPowerIterVec_succ, ih, normPowerIterStep_zero_right]

/-- Under the canonical entrywise supremum `Pi` norm on `n → 𝕜`, `normPowerIterVec` coincides with
`powerIterVec`. -/
theorem normPowerIterVec_pi_eq [RCLike 𝕜] (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (k : ℕ) :
    normPowerIterVec A x₀ k = powerIterVec A x₀ k := by
  induction k with
  | zero => rw [normPowerIterVec_zero, powerIterVec_zero]
  | succ k ih =>
    rw [normPowerIterVec_succ, powerIterVec_succ, ih, normPowerIterStep_def, powerIterStep_def]

/-- Telescoping closed form for normalized power iteration under any vector-space norm on `n → 𝕜`:
for every $k \ge 1$, the $k$-th iterate equals $\|A^k x_0\|^{-1} (A^k x_0)$ unconditionally
(including nilpotent or zero matrix-vector powers). -/
theorem normPowerIterVec_eq_inv_norm_smul_pow [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (n → 𝕜)] [IsVectorNorm n 𝕜] (A : Matrix n n 𝕜) (x₀ : n → 𝕜) {k : ℕ} (hk : 1 ≤ k) :
    normPowerIterVec A x₀ k = (‖(A ^ k) *ᵥ x₀‖⁻¹ : ℝ) • ((A ^ k) *ᵥ x₀) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [normPowerIterVec_succ, normPowerIterVec_zero, normPowerIterStep_def, pow_one]
    · have hmul : A *ᵥ ((‖(A ^ m) *ᵥ x₀‖⁻¹ : ℝ) • ((A ^ m) *ᵥ x₀)) =
          (‖(A ^ m) *ᵥ x₀‖⁻¹ : ℝ) • ((A ^ (m + 1)) *ᵥ x₀) := by
        rw [← algebraMap_smul 𝕜, Matrix.mulVec_smul, algebraMap_smul, Matrix.mulVec_mulVec,
          ← pow_succ']
      rw [normPowerIterVec_succ, ih hm, normPowerIterStep_def, hmul]
      by_cases hw : (A ^ m) *ᵥ x₀ = 0
      · have hnext : (A ^ (m + 1)) *ᵥ x₀ = 0 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
        rw [hnext, smul_zero, smul_zero]
      · have hpos : 0 < ‖(A ^ m) *ᵥ x₀‖⁻¹ := inv_pos.mpr (isVectorNorm_pos hw)
        rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_inv, smul_smul,
          mul_comm _ ‖(A ^ m) *ᵥ x₀‖⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Whenever $k \ge 1$ and $(A^k) x_0 \ne 0$, `normPowerIterVec A x₀ k` has unit vector norm. -/
theorem norm_normPowerIterVec_eq_one [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    [Norm (n → 𝕜)] [IsVectorNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hx : (A ^ k) *ᵥ x₀ ≠ 0) : ‖normPowerIterVec A x₀ k‖ = 1 := by
  rw [normPowerIterVec_eq_inv_norm_smul_pow A x₀ hk, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (IsVectorNorm.norm_nonneg _)),
    inv_mul_cancel₀ (isVectorNorm_ne_zero hx)]

/-- Exact agreement of `rayleighQuotient A (normPowerIterVec A x₀ k)` with the Rayleigh quotient of
$(A^k) x_0$ under any vector-space norm whenever $(A^k) x_0 \ne 0$. -/
theorem rayleighQuotient_normPowerIterVec_eq_pow [DecidableEq n] [RCLike 𝕜]
    [Norm (n → 𝕜)] [IsVectorNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ}
    (hx : (A ^ k) *ᵥ x₀ ≠ 0) :
    rayleighQuotient A (normPowerIterVec A x₀ k) = rayleighQuotient A ((A ^ k) *ᵥ x₀) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [normPowerIterVec_zero, pow_zero, Matrix.one_mulVec]
  · rw [normPowerIterVec_eq_inv_norm_smul_pow A x₀ hk]
    exact rayleighQuotient_real_smul A (inv_ne_zero (isVectorNorm_ne_zero hx)) ((A ^ k) *ᵥ x₀)

/-- Exact agreement of `rayleighQuotient A (normPowerIterVec A x₀ k)` with
`rayleighQuotient A (powerIterVec A x₀ k)` whenever $(A^k) x_0 \ne 0$. -/
theorem rayleighQuotient_normPowerIterVec_eq_powerIterVec [DecidableEq n] [RCLike 𝕜]
    [Norm (n → 𝕜)] [IsVectorNorm n 𝕜] {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ}
    (hx : (A ^ k) *ᵥ x₀ ≠ 0) :
    rayleighQuotient A (normPowerIterVec A x₀ k) = rayleighQuotient A (powerIterVec A x₀ k) := by
  rw [rayleighQuotient_normPowerIterVec_eq_pow hx, rayleighQuotient_powerIterVec hx]

/-- Vector-norm independence of the Rayleigh quotient in normalized power iteration: any two
vector-space norms on `n → 𝕜` yield the exact same eigenvalue estimate
`rayleighQuotient A (normPowerIterVec A x₀ k)` (and agree with
`rayleighQuotient A (powerIterVec A x₀ k)`) whenever $(A^k) x_0 \ne 0$. -/
theorem rayleighQuotient_normPowerIterVec_norm_indep [DecidableEq n] [RCLike 𝕜]
    (N₁ : Norm (n → 𝕜)) (hN₁ : @IsVectorNorm n 𝕜 _ _ N₁)
    (N₂ : Norm (n → 𝕜)) (hN₂ : @IsVectorNorm n 𝕜 _ _ N₂)
    {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ} (hx : (A ^ k) *ᵥ x₀ ≠ 0) :
    rayleighQuotient A (@normPowerIterVec n 𝕜 _ _ _ N₁ A x₀ k) =
        rayleighQuotient A (@normPowerIterVec n 𝕜 _ _ _ N₂ A x₀ k) ∧
      rayleighQuotient A (@normPowerIterVec n 𝕜 _ _ _ N₁ A x₀ k) =
        rayleighQuotient A (powerIterVec A x₀ k) := by
  refine ⟨?_, @rayleighQuotient_normPowerIterVec_eq_powerIterVec n 𝕜 _ _ _ N₁ hN₁ A x₀ k hx⟩
  rw [@rayleighQuotient_normPowerIterVec_eq_pow n 𝕜 _ _ _ N₁ hN₁ A x₀ k hx,
    @rayleighQuotient_normPowerIterVec_eq_pow n 𝕜 _ _ _ N₂ hN₂ A x₀ k hx]

/-- Concrete cross-norm agreement: Euclidean $L^2$-normalized and $\ell_\infty$-normalized
power-iteration vectors produce the exact same Rayleigh quotient estimate whenever
$(A^k) x_0 \ne 0$. -/
theorem rayleighQuotient_euclideanVecNorm_eq_powerIterVec [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {x₀ : n → 𝕜} {k : ℕ} (hx : (A ^ k) *ᵥ x₀ ≠ 0) :
    rayleighQuotient A (@normPowerIterVec n 𝕜 _ _ _ euclideanVecNorm A x₀ k) =
      rayleighQuotient A (powerIterVec A x₀ k) :=
  (rayleighQuotient_normPowerIterVec_norm_indep euclideanVecNorm isVectorNorm_euclidean
    inferInstance isVectorNorm_pi hx).2

end ArbitraryVectorNormPowerIter

end Papers.arxiv_2109_10884
