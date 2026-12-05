module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# All-at-Once Systems, Preconditioners, Functional Calculus, and Block Fourier Elimination

Core matrix constructions and algebraic identities for block $\alpha$-circulant preconditioned
parallel-in-time iterative solvers applied to linear evolutionary systems
$y' + A y = g$ (`arXiv:2102.04646`, staged `2021-02-08` source):

1. **Right-half-plane spectra and diagonalizable functional calculus**:
   `IsRightHalfPlaneSpectrum`, exact eigenvalue membership `mem_spectrum_iff_of_diagonalized`,
   polynomial/rational functional calculus on `A = P D_A P⁻¹`, and the Runge–Kutta Kronecker
   stability operator `rkStabilityMatrix` matching the stage-elimination formula.
2. **All-at-once systems and $\alpha$-circulant preconditioners**:
   `oneStepAllAtOnce` ($\mathcal{K}$), `oneStepPrecond` ($\mathcal{P}_\alpha$),
   `precondIterStep` / `precondIter`, `multistepAllAtOnce`, and `multistepPrecond`
   (including the $\Delta t$ step-size factor omitted in ``).
3. **Block Fourier diagonalization and two-stage Runge–Kutta elimination**:
   `blockFourierMatrix`, `blockFourierMatrixInv`, `blockFourierEigenvalues`,
   `oneStepPrecond_blockFourier_diagonalization`, `oneStepPrecond_solve_iff_blockFourier`,
   `twoStageElimMatrix`, `twoStageRKElimination_iff`, `twoStageRKElimination_diagonalized`,
   and `twoStageRK_stepB_eq_quadratic`.

## Main declarations

- `Papers.arxiv_2102_04646.IsRightHalfPlaneSpectrum`,
  `Papers.arxiv_2102_04646.mem_spectrum_iff_of_diagonalized`,
  `Papers.arxiv_2102_04646.aeval_eq_conj_diagonal`,
  `Papers.arxiv_2102_04646.aeval_mul_inv_aeval_eq_conj_diagonal`,
  `Papers.arxiv_2102_04646.rkStabilityMatrix`,
  `Papers.arxiv_2102_04646.rkStabilityMatrix_eq_conj_diagonal`.
- `Papers.arxiv_2102_04646.oneStepAllAtOnce`, `Papers.arxiv_2102_04646.oneStepPrecond`,
  `Papers.arxiv_2102_04646.precondIterStep`, `Papers.arxiv_2102_04646.precondIter`,
  `Papers.arxiv_2102_04646.precondIter_sub_eq_one_sub_inv_mul`,
  `Papers.arxiv_2102_04646.multistepAllAtOnce`, `Papers.arxiv_2102_04646.multistepPrecond`.
- `Papers.arxiv_2102_04646.blockFourierMatrix`,
  `Papers.arxiv_2102_04646.blockFourierMatrixInv`,
  `Papers.arxiv_2102_04646.blockFourierEigenvalues`,
  `Papers.arxiv_2102_04646.oneStepPrecond_blockFourier_diagonalization`,
  `Papers.arxiv_2102_04646.oneStepPrecond_solve_iff_blockFourier`,
  `Papers.arxiv_2102_04646.twoStageElimMatrix`, `Papers.arxiv_2102_04646.blockVecTwo`,
  `Papers.arxiv_2102_04646.twoStageRKElimination_iff`,
  `Papers.arxiv_2102_04646.twoStageRKElimination_diagonalized`,
  `Papers.arxiv_2102_04646.twoStageRK_stepB_eq_quadratic`,
  `Papers.arxiv_2102_04646.twoStageRKElimination_diagonalized_witness`.

## Source correspondence

- `manuscript.tex`:
  - Section 1 (``, ``–``):
    `IsRightHalfPlaneSpectrum`, `oneStepAllAtOnce`, `oneStepPrecond`, `precondIterStep`,
    `precondIter`.
  - Section 3 (``, ``):
    `multistepAllAtOnce`, `multistepPrecond`.
  - Section 4 (``–``):
    `rkStabilityMatrix`, `blockFourierMatrix`, `oneStepPrecond_blockFourier_diagonalization`,
    `oneStepPrecond_solve_iff_blockFourier`, `twoStageElimMatrix`, `twoStageRKElimination_iff`,
    `twoStageRKElimination_diagonalized`, `twoStageRK_stepB_eq_quadratic`.

## Formalization Notes

- Equation `` in Section 3 omits the $\Delta t$ scalar factor before
  $C_2(\alpha) \otimes A$ present in `` and in the proof equation
  $P_\alpha(z) = C_1(\alpha) + z C_2(\alpha)$ ($z = \Delta t \lambda$); `multistepPrecond` includes
  the factor $\Delta t$.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker Matrix.Norms.Operator
open Polynomial

/-! ### Section 1: Right-half-plane spectrum and diagonalizable functional calculus -/

section SpectralAndFunctionalCalculus

/-- A square complex matrix `A` has right-half-plane spectrum (`σ(A) ⊆ ℂ⁺`) when every spectral
value `μ ∈ spectrum ℂ A` satisfies `0 ≤ μ.re`. -/
def IsRightHalfPlaneSpectrum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, 0 ≤ μ.re

/-- Definitional unfolding of `IsRightHalfPlaneSpectrum`. -/
lemma isRightHalfPlaneSpectrum_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    IsRightHalfPlaneSpectrum A = (∀ μ ∈ spectrum ℂ A, 0 ≤ μ.re) := rfl

/-- Characterization of `IsRightHalfPlaneSpectrum` via real parts of elements of `spectrum ℂ A`. -/
@[simp, grind =] lemma isRightHalfPlaneSpectrum_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    IsRightHalfPlaneSpectrum A ↔ ∀ μ ∈ spectrum ℂ A, 0 ≤ μ.re := Iff.rfl

/-- Conjugation by a unit `P` preserves `IsUnit`. -/
theorem isUnit_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P M : Matrix ι ι ℂ} (hP : IsUnit P) :
    IsUnit (P * M * P⁻¹) ↔ IsUnit M := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : IsUnit P⁻¹ := (Matrix.isUnit_iff_isUnit_det P⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]; exact hPdet.ringInverse)
  refine ⟨fun h ↦ ?_, fun h ↦ (hP.mul h).mul hPinv⟩
  have h1 := (hPinv.mul h).mul hP
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul] at h1

private lemma conj_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsUnit P) :
    P * (1 : Matrix ι ι ℂ) * P⁻¹ = 1 := by
  rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

private lemma inv_mul_conj_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P M : Matrix ι ι ℂ} (hP : IsUnit P) :
    P⁻¹ * (P * M * P⁻¹) * P = M := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc P⁻¹ * (P * M * P⁻¹) * P
      = (P⁻¹ * P) * M * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul, Matrix.mul_one]

/-- The spectrum of a diagonalized complex matrix `A = P * diagonal eig * P⁻¹` coincides with
`Set.range eig`. -/
theorem mem_spectrum_iff_of_diagonalized {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℂ}
    {eig : Fin m → ℂ} (hP : IsUnit P) (hA : A = P * Matrix.diagonal eig * P⁻¹) {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ ∃ j : Fin m, μ = eig j := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hA]
  have hsub : μ • (1 : Matrix (Fin m) (Fin m) ℂ) - P * Matrix.diagonal eig * P⁻¹ =
      P * Matrix.diagonal (fun j ↦ μ - eig j) * P⁻¹ := by
    calc μ • (1 : Matrix (Fin m) (Fin m) ℂ) - P * Matrix.diagonal eig * P⁻¹
        = μ • (P * (1 : Matrix (Fin m) (Fin m) ℂ) * P⁻¹) - P * Matrix.diagonal eig * P⁻¹ := by
          rw [conj_one_eq_one hP]
      _ = P * (μ • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig) * P⁻¹ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = P * Matrix.diagonal (fun j ↦ μ - eig j) * P⁻¹ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, isUnit_conj_iff hP, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  push Not
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, sub_eq_zero.mp hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, by simp [hj]⟩⟩

/-- Right-half-plane spectrum characterization for diagonalized matrices. -/
theorem isRightHalfPlaneSpectrum_iff_forall_re_nonneg {m : ℕ}
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹) :
    IsRightHalfPlaneSpectrum A ↔ ∀ j : Fin m, 0 ≤ (eig j).re := by
  simp only [isRightHalfPlaneSpectrum_iff, mem_spectrum_iff_of_diagonalized hP hA]
  exact ⟨fun h j ↦ h (eig j) ⟨j, rfl⟩, fun h _ ⟨j, hj⟩ ↦ hj ▸ h j⟩

private lemma conj_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P D : Matrix ι ι ℂ} (hP : IsUnit P) (k : ℕ) :
    (P * D * P⁻¹) ^ k = P * D ^ k * P⁻¹ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  induction k with
  | zero => rw [pow_zero, pow_zero, conj_one_eq_one hP]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (P * D ^ k * P⁻¹) * (P * D * P⁻¹)
        = P * D ^ k * (P⁻¹ * P) * D * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D ^ k * D) * P⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Polynomial functional calculus on diagonalized matrices:
`aeval A p = P * diagonal (fun j ↦ p.eval (eig j)) * P⁻¹`. -/
theorem aeval_eq_conj_diagonal {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ}
    (hP : IsUnit P) (hA : A = P * Matrix.diagonal eig * P⁻¹) (p : ℂ[X]) :
    aeval A p = P * Matrix.diagonal (fun j ↦ p.eval (eig j)) * P⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, eval_add, ihp, ihq]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, eval_monomial]
    rw [smul_mul_assoc, Matrix.one_mul, hA, conj_pow_eq hP, Matrix.diagonal_pow,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl

/-- Invertibility of `aeval A q` in terms of nonvanishing of `q` on `eig`. -/
theorem isUnit_aeval_iff_forall_ne_zero {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℂ}
    {eig : Fin m → ℂ} (hP : IsUnit P) (hA : A = P * Matrix.diagonal eig * P⁻¹) (q : ℂ[X]) :
    IsUnit (aeval A q) ↔ ∀ j : Fin m, q.eval (eig j) ≠ 0 := by
  rw [aeval_eq_conj_diagonal hP hA q, isUnit_conj_iff hP, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- Rational functional calculus on diagonalized matrices:
`aeval A p * (aeval A q)⁻¹ = P * diagonal (fun j ↦ p.eval (eig j) / q.eval (eig j)) * P⁻¹`. -/
theorem aeval_mul_inv_aeval_eq_conj_diagonal {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℂ}
    {eig : Fin m → ℂ} (hP : IsUnit P) (hA : A = P * Matrix.diagonal eig * P⁻¹) (p q : ℂ[X])
    (hq : ∀ j : Fin m, q.eval (eig j) ≠ 0) :
    aeval A p * (aeval A q)⁻¹ =
      P * Matrix.diagonal (fun j ↦ p.eval (eig j) / q.eval (eig j)) * P⁻¹ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQunit : IsUnit (Matrix.diagonal (fun j : Fin m ↦ q.eval (eig j))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun j _ ↦ hq j
  have hQinv : (P * Matrix.diagonal (fun j ↦ q.eval (eig j)) * P⁻¹)⁻¹ =
      P * Matrix.diagonal (fun j ↦ (q.eval (eig j))⁻¹) * P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (P * Matrix.diagonal (fun j ↦ q.eval (eig j)) * P⁻¹) *
          (P * Matrix.diagonal (fun j ↦ (q.eval (eig j))⁻¹) * P⁻¹)
        = P * (Matrix.diagonal (fun j ↦ q.eval (eig j)) *
            Matrix.diagonal (fun j ↦ (q.eval (eig j))⁻¹)) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
      _ = P * (1 : Matrix (Fin m) (Fin m) ℂ) * P⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij, hq, Matrix.one_apply]
      _ = 1 := conj_one_eq_one hP
  rw [aeval_eq_conj_diagonal hP hA p, aeval_eq_conj_diagonal hP hA q, hQinv]
  calc (P * Matrix.diagonal (fun j ↦ p.eval (eig j)) * P⁻¹) *
        (P * Matrix.diagonal (fun j ↦ (q.eval (eig j))⁻¹) * P⁻¹)
      = P * (Matrix.diagonal (fun j ↦ p.eval (eig j)) *
          Matrix.diagonal (fun j ↦ (q.eval (eig j))⁻¹)) * P⁻¹ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
    _ = P * Matrix.diagonal (fun j ↦ p.eval (eig j) / q.eval (eig j)) * P⁻¹ := by
        rw [Matrix.diagonal_mul_diagonal]; simp_rw [div_eq_mul_inv]

/-- Row matrix `bᵀ ∈ ℂ^{1 × s}` of a Runge–Kutta Butcher tableau's quadrature weights. -/
def rkWeightsRow {s : ℕ} (T : ButcherTableau s) : Matrix Unit (Fin s) ℂ :=
  Matrix.of fun _ j ↦ (T.weights j : ℂ)

/-- Definitional unfolding of `rkWeightsRow`. -/
lemma rkWeightsRow_def {s : ℕ} (T : ButcherTableau s) :
    rkWeightsRow T = Matrix.of fun _ j ↦ (T.weights j : ℂ) := rfl

/-- Entrywise evaluation of `rkWeightsRow`. -/
@[simp, grind =] lemma rkWeightsRow_apply {s : ℕ} (T : ButcherTableau s) (u : Unit) (j : Fin s) :
    rkWeightsRow T u j = (T.weights j : ℂ) := rfl

/-- All-ones column vector `1_s ∈ ℂ^{s × 1}`. -/
def rkOnesCol (s : ℕ) : Matrix (Fin s) Unit ℂ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `rkOnesCol`. -/
lemma rkOnesCol_def (s : ℕ) : rkOnesCol s = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `rkOnesCol`. -/
@[simp, grind =] lemma rkOnesCol_apply (s : ℕ) (i : Fin s) (u : Unit) :
    rkOnesCol s i u = 1 := rfl

/-- Runge–Kutta stability matrix
`R(Δt A) = I_x - (bᵀ ⊗ (Δt A)) (I_s ⊗ I_x + Θ ⊗ (Δt A))⁻¹ (1_s ⊗ I_x)`
associated to an `s`-stage Butcher tableau `T` for the system `y' + A y = g`. -/
noncomputable def rkStabilityMatrix {s m : ℕ} (T : ButcherTableau s) (Δt : ℝ)
    (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  let Z : Matrix (Fin m) (Fin m) ℂ := (Δt : ℂ) • A
  1 - (((rkWeightsRow T ⊗ₖ Z) * (1 + T.complexMatrix ⊗ₖ Z)⁻¹ *
    (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).reindex
      (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit))

/-- Definitional unfolding of `rkStabilityMatrix`. -/
lemma rkStabilityMatrix_def {s m : ℕ} (T : ButcherTableau s) (Δt : ℝ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    rkStabilityMatrix T Δt A =
      let Z : Matrix (Fin m) (Fin m) ℂ := (Δt : ℂ) • A
      1 - (((rkWeightsRow T ⊗ₖ Z) * (1 + T.complexMatrix ⊗ₖ Z)⁻¹ *
        (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).reindex
          (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit)) := rfl

/-- Diagonalization bridge for `rkStabilityMatrix`: when `A = P * diagonal eig * P⁻¹` and every
stage pencil `T.stabilityPencil (-(Δt : ℂ) * eig j)` is nonsingular, the Kronecker stage matrix
`1 + T.complexMatrix ⊗ₖ ((Δt : ℂ) • A)` is invertible and `rkStabilityMatrix T Δt A =`
`P * diagonal (fun j ↦ T.stabilityFunction (-(Δt : ℂ) * eig j)) * P⁻¹`. -/
theorem rkStabilityMatrix_eq_conj_diagonal {s m : ℕ} (T : ButcherTableau s) (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (hdet : ∀ j : Fin m, (T.stabilityPencil (-(Δt : ℂ) * eig j)).det ≠ 0) :
    IsUnit (1 + T.complexMatrix ⊗ₖ ((Δt : ℂ) • A)) ∧
      rkStabilityMatrix T Δt A =
        P * Matrix.diagonal (fun j ↦ T.stabilityFunction (-(Δt : ℂ) * eig j)) * P⁻¹ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Z : Matrix (Fin m) (Fin m) ℂ := (Δt : ℂ) • A
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun j ↦ (Δt : ℂ) * eig j)
  have hZD : Z = P * D * P⁻¹ := by
    rw [show Z = (Δt : ℂ) • (P * Matrix.diagonal eig * P⁻¹) from hA ▸ rfl,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  let Q1 : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ := 1 ⊗ₖ P
  let Q1inv : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ := 1 ⊗ₖ P⁻¹
  let Kc1 : Matrix (Fin m × Fin s) (Fin s × Fin m) ℂ := Matrix.kroneckerComm ℂ (Fin m) (Fin s)
  let Kc2 : Matrix (Fin s × Fin m) (Fin m × Fin s) ℂ := Matrix.kroneckerComm ℂ (Fin s) (Fin m)
  let B : Fin m → Matrix (Fin s) (Fin s) ℂ := fun j ↦ T.stabilityPencil (-(Δt : ℂ) * eig j)
  have hQ1_lr : Q1 * Q1inv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1_rl : Q1inv * Q1 = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hK12 : Kc1 * Kc2 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hK21 : Kc2 * Kc1 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hconj : Kc1 * (Q1inv * (1 + T.complexMatrix ⊗ₖ Z) * Q1) * Kc2 = Matrix.blockDiagLeft B := by
    have hmid : Q1inv * (1 + T.complexMatrix ⊗ₖ Z) * Q1 = 1 + T.complexMatrix ⊗ₖ D := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ1_rl, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hZD,
        inv_mul_conj_mul_eq hP]
    rw [hmid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hK12,
      Matrix.kroneckerComm_mul_kronecker_mul]
    ext ⟨j, i⟩ ⟨j', i'⟩
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.kronecker_apply, D, Matrix.diagonal_apply,
      Matrix.blockDiagLeft_apply, B, ButcherTableau.stabilityPencil_apply, Prod.mk.injEq]
    by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [hj, hi]
  have hBunit : ∀ j : Fin m, IsUnit (B j) :=
    fun j ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet j))
  have hMain_eq : 1 + T.complexMatrix ⊗ₖ Z =
      (Q1 * Kc2) * Matrix.blockDiagLeft B * (Kc1 * Q1inv) := by
    symm
    rw [← hconj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kc2 Kc1, hK21, Matrix.one_mul,
      ← Matrix.mul_assoc Kc2 Kc1, hK21, Matrix.one_mul,
      ← Matrix.mul_assoc Q1 Q1inv, hQ1_lr, Matrix.one_mul, Matrix.mul_one]
  have hLR : (Q1 * Kc2) * (Kc1 * Q1inv) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kc2 Kc1, hK21, Matrix.one_mul, hQ1_lr]
  have hRL : (Kc1 * Q1inv) * (Q1 * Kc2) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q1inv Q1, hQ1_rl, Matrix.one_mul, hK12]
  have hMulInv : (1 + T.complexMatrix ⊗ₖ Z) *
      ((Q1 * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) * (Kc1 * Q1inv)) = 1 := by
    rw [hMain_eq]
    have hB_inv : Matrix.blockDiagLeft B * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) = 1 := by
      rw [Matrix.blockDiagLeft_mul, ← Matrix.blockDiagLeft_one]
      congr 1; funext j
      exact Matrix.mul_nonsing_inv (B j) ((Matrix.isUnit_iff_isUnit_det _).mp (hBunit j))
    calc ((Q1 * Kc2) * Matrix.blockDiagLeft B * (Kc1 * Q1inv)) *
          ((Q1 * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) * (Kc1 * Q1inv))
        = (Q1 * Kc2) * (Matrix.blockDiagLeft B * ((Kc1 * Q1inv) * (Q1 * Kc2)) *
            Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹)) * (Kc1 * Q1inv) := by
          simp only [Matrix.mul_assoc]
      _ = (Q1 * Kc2) * (Matrix.blockDiagLeft B * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹)) *
            (Kc1 * Q1inv) := by
          rw [hRL, Matrix.mul_one]
      _ = (Q1 * Kc2) * (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℂ) * (Kc1 * Q1inv) := by
          rw [hB_inv]
      _ = 1 := by rw [Matrix.mul_one, hLR]
  have hFullUnit : IsUnit (1 + T.complexMatrix ⊗ₖ Z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hdet1 := congr_arg Matrix.det hMulInv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1
      exact zero_ne_one hdet1)
  have hInv : (1 + T.complexMatrix ⊗ₖ Z)⁻¹ =
      (Q1 * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) * (Kc1 * Q1inv) :=
    Matrix.inv_eq_right_inv hMulInv
  refine ⟨hFullUnit, ?_⟩
  rw [rkStabilityMatrix_def]
  dsimp only
  change 1 - (((rkWeightsRow T ⊗ₖ Z) * (1 + T.complexMatrix ⊗ₖ Z)⁻¹ *
    (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).reindex _ _) = _
  have hMid : ((rkWeightsRow T ⊗ₖ Z) * (1 + T.complexMatrix ⊗ₖ Z)⁻¹ *
      (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).reindex
      (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit) =
      P * Matrix.diagonal (fun j ↦
        (Δt : ℂ) * eig j * dotProduct T.complexWeights ((B j)⁻¹ *ᵥ 1)) * P⁻¹ := by
    rw [hInv]
    have hL : (rkWeightsRow T ⊗ₖ Z) * (Q1 * Kc2) =
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * ((rkWeightsRow T ⊗ₖ D) * Kc2) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      calc (rkWeightsRow T ⊗ₖ Z) * Q1
          = (rkWeightsRow T ⊗ₖ (P * D * P⁻¹)) * (1 ⊗ₖ P) := by rw [hZD]
        _ = (rkWeightsRow T * 1) ⊗ₖ (P * D * P⁻¹ * P) := (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = ((1 : Matrix Unit Unit ℂ) * rkWeightsRow T) ⊗ₖ (P * D) := by
            rw [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc _ P⁻¹,
              Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
        _ = ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * (rkWeightsRow T ⊗ₖ D) :=
            Matrix.mul_kronecker_mul _ _ _ _
    have hR : (Kc1 * Q1inv) * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
        (Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ P⁻¹) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      calc Q1inv * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
          = (1 * rkOnesCol s) ⊗ₖ (P⁻¹ * 1) := (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = (rkOnesCol s * (1 : Matrix Unit Unit ℂ)) ⊗ₖ (1 * P⁻¹) := by
            rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
        _ = (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ P⁻¹) :=
            Matrix.mul_kronecker_mul _ _ _ _
    have hLeftMat : (rkWeightsRow T ⊗ₖ D) * Kc2 = Matrix.of fun (uj : Unit × Fin m)
        (js : Fin m × Fin s) ↦ if uj.2 = js.1 then (T.weights js.2 : ℂ) * ((Δt : ℂ) * eig uj.2)
          else 0 := by
      ext ⟨u, j⟩ ⟨a, b⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
      · simp [Kc2, D, Matrix.kroneckerComm_apply, rkWeightsRow_apply, Matrix.diagonal_apply]
      · intro x _ hx
        have hne : x.swap ≠ (a, b) :=
          fun h ↦ hx (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp [Kc2, Matrix.kroneckerComm_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hRightMat : Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = Matrix.of fun
        (js : Fin m × Fin s) (uj : Unit × Fin m) ↦ if js.1 = uj.2 then (1 : ℂ) else 0 := by
      ext ⟨a, b⟩ ⟨u, j'⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
      · simp [Kc1, Matrix.kroneckerComm_apply, rkOnesCol_apply, Matrix.one_apply]
      · intro x _ hx
        simp [Kc1, Matrix.kroneckerComm_apply, hx.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hInner : ((rkWeightsRow T ⊗ₖ D) * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) *
        (Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ Matrix.diagonal (fun j ↦
          (Δt : ℂ) * eig j * dotProduct T.complexWeights ((B j)⁻¹ *ᵥ 1)) := by
      rw [hLeftMat, hRightMat]
      ext ⟨u, j⟩ ⟨u', j'⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.blockDiagLeft_apply,
        Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, ite_true, one_mul,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j']
      · simp only [ite_true, mul_one]
        by_cases hj : j = j'
        · subst hj
          simp only [ite_true]
          have hcollapse : ∀ b : Fin s,
              (∑ a' : Fin m, ∑ b' : Fin s,
                (if j = a' then (T.weights b' : ℂ) * ((Δt : ℂ) * eig j) else 0) *
                  if a' = j then (B a')⁻¹ b' b else 0) =
              ∑ b' : Fin s, (T.weights b' : ℂ) * ((Δt : ℂ) * eig j) * (B j)⁻¹ b' b := by
            intro b
            rw [Finset.sum_eq_single j]
            · simp only [ite_true]
            · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          simp_rw [hcollapse]
          simp only [dotProduct, ButcherTableau.complexWeights_apply, Matrix.mulVec, Pi.one_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [hj, ite_false]
          exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a' _ ↦
            Finset.sum_eq_zero fun b' _ ↦ by
              by_cases hja : j = a'
              · subst hja; simp [hj]
              · simp [hja]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc ((rkWeightsRow T ⊗ₖ Z) *
            ((Q1 * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) * (Kc1 * Q1inv)) *
            (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).reindex
            (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit)
        = ((((1 : Matrix Unit Unit ℂ) ⊗ₖ P) *
            (((rkWeightsRow T ⊗ₖ D) * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) *
              (Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)))) *
            ((1 : Matrix Unit Unit ℂ) ⊗ₖ P⁻¹))).reindex
            (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit) := by
          congr 1
          calc (rkWeightsRow T ⊗ₖ Z) *
                ((Q1 * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) * (Kc1 * Q1inv)) *
                (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
              = ((rkWeightsRow T ⊗ₖ Z) * (Q1 * Kc2)) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) *
                  ((Kc1 * Q1inv) * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
                simp only [Matrix.mul_assoc]
            _ = (((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * ((rkWeightsRow T ⊗ₖ D) * Kc2)) *
                  Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) *
                  ((Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) *
                    ((1 : Matrix Unit Unit ℂ) ⊗ₖ P⁻¹)) := by
                rw [hL, hR]
            _ = ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) *
                  (((rkWeightsRow T ⊗ₖ D) * Kc2) * Matrix.blockDiagLeft (fun j ↦ (B j)⁻¹) *
                    (Kc1 * (rkOnesCol s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)))) *
                  ((1 : Matrix Unit Unit ℂ) ⊗ₖ P⁻¹) := by
                simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Unit Unit ℂ) ⊗ₖ (P * Matrix.diagonal (fun j ↦
            (Δt : ℂ) * eig j * dotProduct T.complexWeights ((B j)⁻¹ *ᵥ 1)) * P⁻¹)).reindex
            (Equiv.uniqueProd (Fin m) Unit) (Equiv.uniqueProd (Fin m) Unit) := by
          rw [hInner, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.one_mul]
      _ = P * Matrix.diagonal (fun j ↦
            (Δt : ℂ) * eig j * dotProduct T.complexWeights ((B j)⁻¹ *ᵥ 1)) * P⁻¹ := by
          ext i j; simp [Equiv.uniqueProd_symm_apply]
  rw [hMid, ← conj_one_eq_one hP, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      T.stabilityFunction_of_det_ne_zero (hdet i)]
    change 1 - (Δt : ℂ) * eig i * dotProduct T.complexWeights ((B i)⁻¹ *ᵥ 1) =
      1 + (-(Δt : ℂ) * eig i) * dotProduct T.complexWeights ((B i)⁻¹ *ᵥ 1)
    ring
  · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hij]

end SpectralAndFunctionalCalculus

/-! ### Section 2: All-at-once matrices, preconditioners, and preconditioned iteration -/

section AllAtOnceMatrices

/-- One-step all-at-once space-time matrix `K = I_t ⊗ I_x + B ⊗ R_mat`. -/
def oneStepAllAtOnce (N_t : ℕ) {m : ℕ} (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
  (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ 1 +
    (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ R_mat

/-- Definitional unfolding of `oneStepAllAtOnce`. -/
lemma oneStepAllAtOnce_def (N_t : ℕ) {m : ℕ} (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    oneStepAllAtOnce N_t R_mat = (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ 1 +
      (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ R_mat := rfl

/-- Entrywise evaluation of `oneStepAllAtOnce`. -/
@[simp, grind =] lemma oneStepAllAtOnce_apply (N_t : ℕ) {m : ℕ}
    (R_mat : Matrix (Fin m) (Fin m) ℂ) (p q : Fin N_t × Fin m) :
    oneStepAllAtOnce N_t R_mat p q =
      (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if (p.1 : ℕ) = (q.1 : ℕ) + 1 then R_mat p.2 q.2 else 0) := by
  simp [oneStepAllAtOnce, Matrix.one_apply, Matrix.subdiagShift_apply, Prod.ext_iff]

/-- Block `α`-circulant preconditioner `P_α = I_t ⊗ I_x + C(α) ⊗ R_mat`. -/
def oneStepPrecond (N_t : ℕ) {m : ℕ} (α : ℂ) (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
  (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ 1 + Matrix.twistedShift N_t α ⊗ₖ R_mat

/-- Definitional unfolding of `oneStepPrecond`. -/
lemma oneStepPrecond_def (N_t : ℕ) {m : ℕ} (α : ℂ) (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    oneStepPrecond N_t α R_mat =
      (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ 1 + Matrix.twistedShift N_t α ⊗ₖ R_mat := rfl

/-- Entrywise evaluation of `oneStepPrecond`. -/
@[simp, grind =] lemma oneStepPrecond_apply (N_t : ℕ) {m : ℕ} (α : ℂ)
    (R_mat : Matrix (Fin m) (Fin m) ℂ) (p q : Fin N_t × Fin m) :
    oneStepPrecond N_t α R_mat p q =
      (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if (p.1 : ℕ) = (q.1 : ℕ) + 1 then R_mat p.2 q.2
          else if (p.1 : ℕ) = 0 ∧ (q.1 : ℕ) + 1 = N_t then α * R_mat p.2 q.2 else 0) := by
  simp [oneStepPrecond, Matrix.one_apply, Matrix.twistedShift_apply, Prod.ext_iff]

/-- Similarity decoupling of `oneStepAllAtOnce` by `(1 ⊗ P⁻¹)` and `(1 ⊗ P)`. -/
theorem conj_one_kronecker_oneStepAllAtOnce {N_t m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsUnit P) (d : Fin m → ℂ) :
    ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *
        oneStepAllAtOnce N_t (P * Matrix.diagonal d * P⁻¹) *
        ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P) =
      oneStepAllAtOnce N_t (Matrix.diagonal d) := by
  rw [oneStepAllAtOnce_def, oneStepAllAtOnce_def, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, inv_mul_conj_mul_eq hP,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

/-- Similarity decoupling of `oneStepPrecond` by `(1 ⊗ P⁻¹)` and `(1 ⊗ P)`. -/
theorem conj_one_kronecker_oneStepPrecond {N_t m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsUnit P) (α : ℂ) (d : Fin m → ℂ) :
    ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *
        oneStepPrecond N_t α (P * Matrix.diagonal d * P⁻¹) *
        ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P) =
      oneStepPrecond N_t α (Matrix.diagonal d) := by
  rw [oneStepPrecond_def, oneStepPrecond_def, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, inv_mul_conj_mul_eq hP,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

/-- One step of the preconditioned Richardson iteration `u ↦ u + P_α⁻¹ (b - K u)`. -/
noncomputable def precondIterStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u : ι → ℂ) : ι → ℂ :=
  u + P_α⁻¹ *ᵥ (b - K *ᵥ u)

/-- Definitional unfolding of `precondIterStep`. -/
lemma precondIterStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u : ι → ℂ) :
    precondIterStep K P_α b u = u + P_α⁻¹ *ᵥ (b - K *ᵥ u) := rfl

/-- Evaluation formula for `precondIterStep`. -/
@[simp, grind =] lemma precondIterStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u : ι → ℂ) (i : ι) :
    precondIterStep K P_α b u i = u i + (P_α⁻¹ *ᵥ (b - K *ᵥ u)) i := rfl

/-- Preconditioned iterate sequence `u^{k}` starting from `u₀`. -/
noncomputable def precondIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u₀ : ι → ℂ) (k : ℕ) : ι → ℂ :=
  (precondIterStep K P_α b)^[k] u₀

/-- Definitional unfolding of `precondIter`. -/
lemma precondIter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u₀ : ι → ℂ) (k : ℕ) :
    precondIter K P_α b u₀ k = (precondIterStep K P_α b)^[k] u₀ := rfl

/-- Base case `precondIter ... 0 = u₀`. -/
@[simp, grind =] lemma precondIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u₀ : ι → ℂ) :
    precondIter K P_α b u₀ 0 = u₀ := rfl

/-- Step recurrence `precondIter ... (k + 1) = precondIterStep ... (precondIter ... k)`. -/
@[simp, grind =] lemma precondIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) (b u₀ : ι → ℂ) (k : ℕ) :
    precondIter K P_α b u₀ (k + 1) = precondIterStep K P_α b (precondIter K P_α b u₀ k) :=
  Function.iterate_succ_apply' _ k u₀

/-- Error propagation identity `err^{k+1} = (1 - P_α⁻¹ * K) *ᵥ err^k` whenever `K *ᵥ uExact = b`. -/
theorem precondIter_sub_eq_one_sub_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K P_α : Matrix ι ι ℂ) {b uExact : ι → ℂ} (hb : K *ᵥ uExact = b) (u₀ : ι → ℂ) (k : ℕ) :
    precondIter K P_α b u₀ (k + 1) - uExact =
      (1 - P_α⁻¹ * K) *ᵥ (precondIter K P_α b u₀ k - uExact) := by
  have hsub : b - K *ᵥ precondIter K P_α b u₀ k =
      -(K *ᵥ (precondIter K P_α b u₀ k - uExact)) := by
    rw [← hb, ← Matrix.mulVec_sub, ← neg_sub, Matrix.mulVec_neg]
  rw [precondIter_succ, precondIterStep_def, hsub, Matrix.mulVec_neg, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Geometric error decay and linear convergence to `0` from any uniform step contraction in
an invertible norm transformation `Q`. -/
theorem precondIter_err_norm_le_pow_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (hQ : IsUnit Q) {K P_α : Matrix ι ι ℂ} {b uExact : ι → ℂ}
    (u₀ : ι → ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hstep : ∀ k : ℕ, ‖Q *ᵥ (precondIter K P_α b u₀ (k + 1) - uExact)‖ ≤
      ρ * ‖Q *ᵥ (precondIter K P_α b u₀ k - uExact)‖) :
    (∀ k : ℕ, ‖Q *ᵥ (precondIter K P_α b u₀ k - uExact)‖ ≤
        ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖) ∧
      (∀ k : ℕ, ‖precondIter K P_α b u₀ k - uExact‖ ≤
        ‖Q⁻¹‖ * ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖) ∧
      (ρ < 1 → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter K P_α b u₀ k - uExact‖)
        Filter.atTop (nhds 0)) := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hpow : ∀ k : ℕ, ‖Q *ᵥ (precondIter K P_α b u₀ k - uExact)‖ ≤
      ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc ‖Q *ᵥ (precondIter K P_α b u₀ (k + 1) - uExact)‖
          ≤ ρ * ‖Q *ᵥ (precondIter K P_α b u₀ k - uExact)‖ := hstep k
        _ ≤ ρ * (ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * ‖Q *ᵥ (u₀ - uExact)‖ := by rw [pow_succ']; ring
  have herr : ∀ k : ℕ, ‖precondIter K P_α b u₀ k - uExact‖ ≤
      ‖Q⁻¹‖ * ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖ := fun k ↦ by
    have heq : precondIter K P_α b u₀ k - uExact =
        Q⁻¹ *ᵥ (Q *ᵥ (precondIter K P_α b u₀ k - uExact)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
    rw [heq]
    calc ‖Q⁻¹ *ᵥ (Q *ᵥ (precondIter K P_α b u₀ k - uExact))‖
        ≤ ‖Q⁻¹‖ * ‖Q *ᵥ (precondIter K P_α b u₀ k - uExact)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖Q⁻¹‖ * (ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖) :=
          mul_le_mul_of_nonneg_left (hpow k) (norm_nonneg _)
      _ = ‖Q⁻¹‖ * ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖ := by ring
  refine ⟨hpow, herr, fun hρ1 ↦ ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) herr ?_
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖Q⁻¹‖ * ρ ^ k * ‖Q *ᵥ (u₀ - uExact)‖)
      Filter.atTop (nhds (‖Q⁻¹‖ * 0 * ‖Q *ᵥ (u₀ - uExact)‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul _).mul_const _
  simpa using hlim

/-- Multistep coefficient extension `j ↦ coeff ⟨j, h⟩` for `j < r + 1` and `0` otherwise. -/
def coeffExtend {r : ℕ} (c : Fin (r + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < r + 1 then c ⟨j, h⟩ else 0

/-- Definitional unfolding of `coeffExtend`. -/
lemma coeffExtend_def {r : ℕ} (c : Fin (r + 1) → ℝ) (j : ℕ) :
    coeffExtend c j = if h : j < r + 1 then c ⟨j, h⟩ else 0 := rfl

/-- Entrywise evaluation of `coeffExtend` within `Fin (r + 1)`. -/
@[simp, grind =] lemma coeffExtend_of_lt {r : ℕ} (c : Fin (r + 1) → ℝ) {j : ℕ}
    (hj : j < r + 1) : coeffExtend c j = c ⟨j, hj⟩ := by
  simp [coeffExtend, hj]

/-- Multistep all-at-once matrix `K = B₁ ⊗ I_x + Δt (B₂ ⊗ A)` over `Fin M × Fin m`. -/
def multistepAllAtOnce (M r : ℕ) (a b : Fin (r + 1) → ℝ) (Δt : ℝ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  (Matrix.lowerToeplitzPoly M r (coeffExtend a)).map Complex.ofReal ⊗ₖ 1 +
    (Δt : ℂ) • ((Matrix.lowerToeplitzPoly M r (coeffExtend b)).map Complex.ofReal ⊗ₖ A)

/-- Definitional unfolding of `multistepAllAtOnce`. -/
lemma multistepAllAtOnce_def (M r : ℕ) (a b : Fin (r + 1) → ℝ) (Δt : ℝ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    multistepAllAtOnce M r a b Δt A =
      (Matrix.lowerToeplitzPoly M r (coeffExtend a)).map Complex.ofReal ⊗ₖ 1 +
        (Δt : ℂ) • ((Matrix.lowerToeplitzPoly M r (coeffExtend b)).map Complex.ofReal ⊗ₖ A) := rfl

/-- Block `α`-circulant multistep preconditioner `P_α = C₁(α) ⊗ I_x + Δt (C₂(α) ⊗ A)`. -/
def multistepPrecond (M r : ℕ) (a b : Fin (r + 1) → ℝ) (α Δt : ℝ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  (Matrix.twistedCirculantPoly M r (coeffExtend a) α).map Complex.ofReal ⊗ₖ 1 +
    (Δt : ℂ) • ((Matrix.twistedCirculantPoly M r (coeffExtend b) α).map Complex.ofReal ⊗ₖ A)

/-- Definitional unfolding of `multistepPrecond`. -/
lemma multistepPrecond_def (M r : ℕ) (a b : Fin (r + 1) → ℝ) (α Δt : ℝ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    multistepPrecond M r a b α Δt A =
      (Matrix.twistedCirculantPoly M r (coeffExtend a) α).map Complex.ofReal ⊗ₖ 1 +
        (Δt : ℂ) • ((Matrix.twistedCirculantPoly M r (coeffExtend b) α).map Complex.ofReal ⊗ₖ A) :=
  rfl

/-- Similarity decoupling of `multistepAllAtOnce` by `(1 ⊗ P⁻¹)` and `(1 ⊗ P)`. -/
theorem conj_one_kronecker_multistepAllAtOnce {M r m : ℕ} (a b : Fin (r + 1) → ℝ) (Δt : ℝ)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) (eig : Fin m → ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *
        multistepAllAtOnce M r a b Δt (P * Matrix.diagonal eig * P⁻¹) *
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P) =
      multistepAllAtOnce M r a b Δt (Matrix.diagonal eig) := by
  rw [multistepAllAtOnce_def, multistepAllAtOnce_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, inv_mul_conj_mul_eq hP,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

/-- Similarity decoupling of `multistepPrecond` by `(1 ⊗ P⁻¹)` and `(1 ⊗ P)`. -/
theorem conj_one_kronecker_multistepPrecond {M r m : ℕ} (a b : Fin (r + 1) → ℝ) (α Δt : ℝ)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) (eig : Fin m → ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *
        multistepPrecond M r a b α Δt (P * Matrix.diagonal eig * P⁻¹) *
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P) =
      multistepPrecond M r a b α Δt (Matrix.diagonal eig) := by
  rw [multistepPrecond_def, multistepPrecond_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, inv_mul_conj_mul_eq hP,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

end AllAtOnceMatrices

/-! ### Section 4: Block Fourier diagonalization and two-stage RK elimination -/

section BlockFourierAndElimination

/-- Eigenvector matrix `V = (F_{N_t} D_α)⁻¹ = D_α⁻¹ F_{N_t}ᴴ` of `C(α)`. -/
noncomputable def blockFourierMatrix (N_t : ℕ) (α : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  (Matrix.twistedScaleDiag N_t α)⁻¹ * (Matrix.posDFTMatrix N_t)ᴴ

/-- Definitional unfolding of `blockFourierMatrix`. -/
lemma blockFourierMatrix_def (N_t : ℕ) (α : ℝ) :
    blockFourierMatrix N_t α = (Matrix.twistedScaleDiag N_t α)⁻¹ * (Matrix.posDFTMatrix N_t)ᴴ := rfl

/-- Inverse eigenvector matrix `V⁻¹ = F_{N_t} D_α` of `C(α)`. -/
noncomputable def blockFourierMatrixInv (N_t : ℕ) (α : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  Matrix.posDFTMatrix N_t * Matrix.twistedScaleDiag N_t α

/-- Definitional unfolding of `blockFourierMatrixInv`. -/
lemma blockFourierMatrixInv_def (N_t : ℕ) (α : ℝ) :
    blockFourierMatrixInv N_t α = Matrix.posDFTMatrix N_t * Matrix.twistedScaleDiag N_t α := rfl

/-- Eigenvalues `λ_n = α^{1 / N_t} e^{2π i n / N_t}` of `C(α)`. -/
noncomputable def blockFourierEigenvalues (N_t : ℕ) (α : ℝ) (n : Fin N_t) : ℂ :=
  Matrix.twistedEigenvalues N_t 1 (fun j ↦ if j = 1 then 1 else 0) α n

/-- Definitional unfolding of `blockFourierEigenvalues`. -/
lemma blockFourierEigenvalues_def (N_t : ℕ) (α : ℝ) (n : Fin N_t) :
    blockFourierEigenvalues N_t α n =
      Matrix.twistedEigenvalues N_t 1 (fun j ↦ if j = 1 then 1 else 0) α n := rfl

/-- Explicit formula for `blockFourierEigenvalues`. -/
@[simp, grind =] lemma blockFourierEigenvalues_apply (N_t : ℕ) (α : ℝ) (n : Fin N_t) :
    blockFourierEigenvalues N_t α n =
      Complex.ofReal (α ^ (1 / (N_t : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N_t : ℂ)) := by
  rw [blockFourierEigenvalues, Matrix.twistedEigenvalues_def, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, show (0 : ℕ) ≠ 1 from by decide, ite_false, Nat.cast_one, one_div]
  simp only [ite_true, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
    mul_one]

private lemma blockFourier_mul_inv {N_t : ℕ} [NeZero N_t] {α : ℝ} (hα : 0 < α) :
    blockFourierMatrix N_t α * blockFourierMatrixInv N_t α = 1 := by
  rw [blockFourierMatrix_def, blockFourierMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.posDFTMatrix N_t)ᴴ, Matrix.posDFTMatrix_conjTranspose_mul_self,
    Matrix.one_mul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hα))]

private lemma blockFourier_inv_mul {N_t : ℕ} [NeZero N_t] {α : ℝ} (hα : 0 < α) :
    blockFourierMatrixInv N_t α * blockFourierMatrix N_t α = 1 := by
  rw [blockFourierMatrixInv_def, blockFourierMatrix_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.twistedScaleDiag N_t α),
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hα)),
    Matrix.one_mul, Matrix.posDFTMatrix_mul_conjTranspose_self]

/-- **Block Fourier diagonalization** of `oneStepPrecond` (`0 < α`, `N_t ≠ 0`):
`P_α = (V ⊗ I_x) * blockDiagLeft (fun n ↦ I_x + λ_n R_mat) * (V⁻¹ ⊗ I_x)`. -/
theorem oneStepPrecond_blockFourier_diagonalization {N_t m : ℕ} [NeZero N_t] {α : ℝ}
    (hα : 0 < α) (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    oneStepPrecond N_t (α : ℂ) R_mat =
      (blockFourierMatrix N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        Matrix.blockDiagLeft (fun n ↦ 1 + blockFourierEigenvalues N_t α n • R_mat) *
        (blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hshift : Matrix.twistedShift N_t (α : ℂ) =
      blockFourierMatrix N_t α * Matrix.diagonal (blockFourierEigenvalues N_t α) *
        blockFourierMatrixInv N_t α := by
    have h1 := Matrix.twistedShift_diagonalization (N := N_t) hα
    rw [show (Matrix.twistedShift N_t α).map Complex.ofReal = Matrix.twistedShift N_t (α : ℂ) from
      Matrix.map_twistedShift Complex.ofRealHom N_t α] at h1
    have hd : (fun k : Fin N_t ↦ Complex.ofReal (α ^ (1 / (N_t : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N_t : ℂ))) =
        blockFourierEigenvalues N_t α :=
      funext fun k ↦ (blockFourierEigenvalues_apply N_t α k).symm
    rw [h1, hd, blockFourierMatrix_def, blockFourierMatrixInv_def]
    simp only [Matrix.mul_assoc]
  rw [oneStepPrecond_def, Matrix.blockDiagLeft_add, ← Matrix.one_kronecker_eq_blockDiagLeft,
    ← Matrix.diagonal_kronecker_eq_blockDiagLeft, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [blockFourier_mul_inv hα, Matrix.one_kronecker_one, hshift]

/-- Blockwise invertibility equivalence for `oneStepPrecond`. -/
theorem isUnit_oneStepPrecond_iff_forall_block {N_t m : ℕ} [NeZero N_t] {α : ℝ} (hα : 0 < α)
    (R_mat : Matrix (Fin m) (Fin m) ℂ) :
    IsUnit (oneStepPrecond N_t (α : ℂ) R_mat) ↔
      ∀ n : Fin N_t, IsUnit (1 + blockFourierEigenvalues N_t α n • R_mat) := by
  let VL : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
    blockFourierMatrix N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let VR : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
    blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hLR : VL * VR = 1 := by
    rw [← Matrix.mul_kronecker_mul, blockFourier_mul_inv hα, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hRL : VR * VL = 1 := by
    rw [← Matrix.mul_kronecker_mul, blockFourier_inv_mul hα, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hVL : IsUnit VL := ⟨⟨VL, VR, hLR, hRL⟩, rfl⟩
  have hVR : IsUnit VR := ⟨⟨VR, VL, hRL, hLR⟩, rfl⟩
  rw [oneStepPrecond_blockFourier_diagonalization hα R_mat]
  let D := Matrix.blockDiagLeft (fun n ↦ 1 + blockFourierEigenvalues N_t α n • R_mat)
  change IsUnit (VL * D * VR) ↔ _
  rw [← Matrix.isUnit_blockDiagLeft_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (hVL.mul h).mul hVR⟩
  have h_eq : VR * (VL * D * VR) * VL = D := by
    simp only [Matrix.mul_assoc]
    rw [hRL, Matrix.mul_one, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
  change IsUnit D
  rw [← h_eq]
  exact (hVR.mul h).mul hVL

/-- Equivalence between `P_α Δu = r` and the three parallel-in-time block Fourier steps
Step-(a), Step-(b), and Step-(c). -/
theorem oneStepPrecond_solve_iff_blockFourier {N_t m : ℕ} [NeZero N_t] {α : ℝ} (hα : 0 < α)
    (R_mat : Matrix (Fin m) (Fin m) ℂ) (Δu r : Fin N_t × Fin m → ℂ) :
    oneStepPrecond N_t (α : ℂ) R_mat *ᵥ Δu = r ↔
      let p : Fin N_t × Fin m → ℂ :=
        (blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ r
      ∃ q : Fin N_t × Fin m → ℂ,
        (∀ n : Fin N_t, (1 + blockFourierEigenvalues N_t α n • R_mat) *ᵥ (fun j ↦ q (n, j)) =
          fun j ↦ p (n, j)) ∧
        Δu = (blockFourierMatrix N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ q := by
  let VL : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
    blockFourierMatrix N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let VR : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
    blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hLR : VL * VR = 1 := by
    rw [← Matrix.mul_kronecker_mul, blockFourier_mul_inv hα, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hRL : VR * VL = 1 := by
    rw [← Matrix.mul_kronecker_mul, blockFourier_inv_mul hα, Matrix.one_mul,
      Matrix.one_kronecker_one]
  let B : Fin N_t → Matrix (Fin m) (Fin m) ℂ :=
    fun n ↦ 1 + blockFourierEigenvalues N_t α n • R_mat
  have hdiag : oneStepPrecond N_t (α : ℂ) R_mat = VL * Matrix.blockDiagLeft B * VR :=
    oneStepPrecond_blockFourier_diagonalization hα R_mat
  have hblock_mul (q : Fin N_t × Fin m → ℂ) (n : Fin N_t) (j : Fin m) :
      (Matrix.blockDiagLeft B *ᵥ q) (n, j) = (B n *ᵥ fun j' ↦ q (n, j')) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagLeft_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro h
    refine ⟨VR *ᵥ Δu, fun n ↦ funext fun j ↦ ?_, by
      rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]⟩
    have hmul := congr_arg (VR *ᵥ ·) h
    rw [hdiag, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc VR (VL * Matrix.blockDiagLeft B) VR,
      ← Matrix.mul_assoc VR VL, hRL, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    rw [← hblock_mul (VR *ᵥ Δu) n j, congr_fun hmul (n, j)]
  · rintro ⟨q, hq, rfl⟩
    rw [hdiag, Matrix.mulVec_mulVec]
    change (VL * Matrix.blockDiagLeft B * VR * VL) *ᵥ q = r
    rw [Matrix.mul_assoc _ VR VL, hRL, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hB : Matrix.blockDiagLeft B *ᵥ q = VR *ᵥ r := by
      ext ⟨n, j⟩; rw [hblock_mul q n j]; exact congr_fun (hq n) j
    rw [hB, Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]

/-- Two-stage auxiliary elimination matrix
`W_s = !![a₁ - μ, μ; a₁ - μ - a₀ * a₂ / μ, μ]`. -/
noncomputable def twoStageElimMatrix (μ a₀ a₁ a₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a₁ - μ
    | 0, 1 => μ
    | 1, 0 => a₁ - μ - a₀ * a₂ / μ
    | _, _ => μ

/-- Definitional unfolding of `twoStageElimMatrix`. -/
lemma twoStageElimMatrix_def (μ a₀ a₁ a₂ : ℂ) :
    twoStageElimMatrix μ a₀ a₁ a₂ = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => a₁ - μ
      | 0, 1 => μ
      | 1, 0 => a₁ - μ - a₀ * a₂ / μ
      | _, _ => μ := rfl

@[simp, grind =] lemma twoStageElimMatrix_00 (μ a₀ a₁ a₂ : ℂ) :
    twoStageElimMatrix μ a₀ a₁ a₂ 0 0 = a₁ - μ := rfl
@[simp, grind =] lemma twoStageElimMatrix_01 (μ a₀ a₁ a₂ : ℂ) :
    twoStageElimMatrix μ a₀ a₁ a₂ 0 1 = μ := rfl
@[simp, grind =] lemma twoStageElimMatrix_10 (μ a₀ a₁ a₂ : ℂ) :
    twoStageElimMatrix μ a₀ a₁ a₂ 1 0 = a₁ - μ - a₀ * a₂ / μ := rfl
@[simp, grind =] lemma twoStageElimMatrix_11 (μ a₀ a₁ a₂ : ℂ) :
    twoStageElimMatrix μ a₀ a₁ a₂ 1 1 = μ := rfl

/-- Two-block stacked vector `[u₀; u₁] : Fin 2 × Fin m → ℂ`. -/
def blockVecTwo {m : ℕ} (u₀ u₁ : Fin m → ℂ) : Fin 2 × Fin m → ℂ :=
  fun ij ↦ if ij.1 = 0 then u₀ ij.2 else u₁ ij.2

/-- Definitional unfolding of `blockVecTwo`. -/
lemma blockVecTwo_def {m : ℕ} (u₀ u₁ : Fin m → ℂ) :
    blockVecTwo u₀ u₁ = fun ij ↦ if ij.1 = 0 then u₀ ij.2 else u₁ ij.2 := rfl

/-- Top block of `blockVecTwo`. -/
@[simp, grind =] lemma blockVecTwo_zero {m : ℕ} (u₀ u₁ : Fin m → ℂ) (j : Fin m) :
    blockVecTwo u₀ u₁ (0, j) = u₀ j := rfl

/-- Bottom block of `blockVecTwo`. -/
@[simp, grind =] lemma blockVecTwo_one {m : ℕ} (u₀ u₁ : Fin m → ℂ) (j : Fin m) :
    blockVecTwo u₀ u₁ (1, j) = u₁ j := rfl

private lemma blockVecTwo_eq_iff {m : ℕ} (u₀ u₁ v₀ v₁ : Fin m → ℂ) :
    blockVecTwo u₀ u₁ = blockVecTwo v₀ v₁ ↔ u₀ = v₀ ∧ u₁ = v₁ := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ by subst h0; subst h1; rfl⟩
  · simpa using congr_fun h (0, j)
  · simpa using congr_fun h (1, j)

private lemma mulVec_kronecker_blockVecTwo {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (u₀ u₁ : Fin m → ℂ) :
    (W ⊗ₖ Z) *ᵥ blockVecTwo u₀ u₁ =
      blockVecTwo
        (W 0 0 • (Z *ᵥ u₀) + W 0 1 • (Z *ᵥ u₁))
        (W 1 0 • (Z *ᵥ u₀) + W 1 1 • (Z *ᵥ u₁)) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  fin_cases i
  · change (∑ x : Fin m, (W 0 0 * Z j x) * u₀ x + ∑ x : Fin m, (W 0 1 * Z j x) * u₁ x) =
      W 0 0 * (∑ x : Fin m, Z j x * u₀ x) + W 0 1 * (∑ x : Fin m, Z j x * u₁ x)
    simp only [Finset.mul_sum, mul_assoc]
  · change (∑ x : Fin m, (W 1 0 * Z j x) * u₀ x + ∑ x : Fin m, (W 1 1 * Z j x) * u₁ x) =
      W 1 0 * (∑ x : Fin m, Z j x * u₀ x) + W 1 1 * (∑ x : Fin m, Z j x * u₁ x)
    simp only [Finset.mul_sum, mul_assoc]

/-- **Two-stage elimination equivalence** (`eq4.2`–`eq4.3`): for `a₀ ≠ 0` and `μ ≠ 0`,
`(a₀ I + a₁ Z + a₂ Z²) p = q` iff there exists `p_†` solving
`(a₀ (I₂ ⊗ I) + W_s ⊗ Z) [p; p_†] = [q; q]`. -/
theorem twoStageRKElimination_iff {m : ℕ} {μ a₀ a₁ a₂ : ℂ} (hμ : μ ≠ 0) (ha₀ : a₀ ≠ 0)
    (Z : Matrix (Fin m) (Fin m) ℂ) (p q : Fin m → ℂ) :
    (a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + a₁ • Z + a₂ • Z ^ 2) *ᵥ p = q ↔
      ∃ pDag : Fin m → ℂ,
        (a₀ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) +
            twoStageElimMatrix μ a₀ a₁ a₂ ⊗ₖ Z) *ᵥ blockVecTwo p pDag =
          blockVecTwo q q := by
  have hSystem (pDag : Fin m → ℂ) :
      (a₀ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) +
          twoStageElimMatrix μ a₀ a₁ a₂ ⊗ₖ Z) *ᵥ blockVecTwo p pDag =
        blockVecTwo
          (a₀ • p + (a₁ - μ) • (Z *ᵥ p) + μ • (Z *ᵥ pDag))
          (a₀ • pDag + (a₁ - μ - a₀ * a₂ / μ) • (Z *ᵥ p) + μ • (Z *ᵥ pDag)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_kronecker_one, Matrix.one_mulVec,
      mulVec_kronecker_blockVecTwo]
    ext ⟨i, j⟩; fin_cases i <;> (simp [blockVecTwo]; ring)
  have hLHS : (a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + a₁ • Z + a₂ • Z ^ 2) *ᵥ p =
      a₀ • p + a₁ • (Z *ᵥ p) + a₂ • (Z *ᵥ (Z *ᵥ p)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, pow_two,
      Matrix.mulVec_mulVec]
  constructor
  · intro hp
    refine ⟨p + (a₂ / μ) • (Z *ᵥ p), ?_⟩
    rw [hSystem, blockVecTwo_eq_iff]
    rw [hLHS] at hp
    have hZ : Z *ᵥ (p + (a₂ / μ) • (Z *ᵥ p)) = Z *ᵥ p + (a₂ / μ) • (Z *ᵥ (Z *ᵥ p)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    refine ⟨?_, ?_⟩
    · rw [hZ, ← hp]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hμ]; ring
    · rw [hZ, ← hp]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hμ]; ring
  · rintro ⟨pDag, hsys⟩
    rw [hSystem, blockVecTwo_eq_iff] at hsys
    have hdiff := congr_arg₂ (· - ·) hsys.1 hsys.2
    rw [sub_self] at hdiff
    have hpDag : pDag = p + (a₂ / μ) • (Z *ᵥ p) := by
      ext j
      have hj := congr_fun hdiff j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
      have hj' : a₀ * (p j - pDag j + (a₂ / μ) * (Z *ᵥ p) j) = 0 := by
        rw [← hj]; field_simp [hμ]; ring
      have hj0 := (mul_eq_zero.mp hj').resolve_left ha₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hj0
    have h1 := hsys.1
    rw [hpDag, Matrix.mulVec_add, Matrix.mulVec_smul] at h1
    rw [hLHS, ← h1]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hμ]; ring

/-- Diagonalization decoupling of the `2m × 2m` auxiliary system (`eq4.4`) when
`W_s = V_s * diagonal d_s * V_s⁻¹` has nonzero eigenvalues `d_s 0, d_s 1`. -/
theorem twoStageRKElimination_diagonalized {m : ℕ} {a₀ : ℂ}
    {W_s V_s : Matrix (Fin 2) (Fin 2) ℂ} {d_s : Fin 2 → ℂ} (hVs : IsUnit V_s)
    (hWs : W_s = V_s * Matrix.diagonal d_s * V_s⁻¹) (hd : ∀ i : Fin 2, d_s i ≠ 0)
    (Z : Matrix (Fin m) (Fin m) ℂ) (u b : Fin 2 × Fin m → ℂ) :
    (a₀ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) + W_s ⊗ₖ Z) *ᵥ u = b ↔
      ∀ i : Fin 2,
        ((a₀ / d_s i) • (1 : Matrix (Fin m) (Fin m) ℂ) + Z) *ᵥ
            (fun j ↦ ((V_s⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ u) (i, j)) =
          (d_s i)⁻¹ • (fun j ↦ ((V_s⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ b) (i, j)) := by
  have hVsdet : IsUnit V_s.det := (Matrix.isUnit_iff_isUnit_det V_s).mp hVs
  let VL : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
    V_s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let VR : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
    V_s⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hLR : VL * VR = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hVsdet, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hRL : VR * VL = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hVsdet, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hconj : VR * (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z) * VL =
      Matrix.blockDiagLeft (fun i ↦ a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s i • Z) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_kronecker_one,
      Matrix.mul_one, hRL, hWs, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, inv_mul_conj_mul_eq hVs, Matrix.blockDiagLeft_add,
      Matrix.blockDiagLeft_smul, Matrix.blockDiagLeft_one,
      ← Matrix.diagonal_kronecker_eq_blockDiagLeft]
  have hblock (v : Fin 2 × Fin m → ℂ) (i : Fin 2) (j : Fin m) :
      (Matrix.blockDiagLeft (fun k ↦ a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s k • Z) *ᵥ v)
          (i, j) =
        ((a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s i • Z) *ᵥ fun j' ↦ v (i, j')) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagLeft_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases i <;> simp
  have hEq : (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z) *ᵥ u = b ↔
      Matrix.blockDiagLeft (fun i ↦ a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s i • Z) *ᵥ
        (VR *ᵥ u) = VR *ᵥ b := by
    constructor
    · intro h
      have h1 := congr_arg (VR *ᵥ ·) h
      have h_eq : VR * (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z) =
          Matrix.blockDiagLeft (fun i ↦ a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s i • Z) * VR := by
        calc VR * (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z)
            = VR * (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z) * (VL * VR) := by rw [hLR, Matrix.mul_one]
          _ = (VR * (a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z) * VL) * VR := by simp only [Matrix.mul_assoc]
          _ = Matrix.blockDiagLeft (fun i ↦ a₀ • 1 + d_s i • Z) * VR := by rw [hconj]
      rwa [Matrix.mulVec_mulVec, h_eq, ← Matrix.mulVec_mulVec] at h1
    · intro h
      have h1 := congr_arg (VL *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
      have hL : VL * Matrix.blockDiagLeft (fun i ↦ a₀ • 1 + d_s i • Z) * VR =
          a₀ • (1 ⊗ₖ 1) + W_s ⊗ₖ Z := by
        rw [← hconj]
        simp only [Matrix.mul_assoc]
        rw [hLR, Matrix.mul_one, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
      rw [hL, Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec] at h1
      exact h1
  rw [hEq, funext_iff]
  change (∀ p : Fin 2 × Fin m, _) ↔ _
  rw [Prod.forall]
  refine ⟨fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · have hi : (a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + d_s i • Z) *ᵥ
        (fun j' ↦ (VR *ᵥ u) (i, j')) = fun j' ↦ (VR *ᵥ b) (i, j') :=
      funext fun j ↦ (hblock (VR *ᵥ u) i j).symm.trans (h i j)
    have hsmul := congr_arg ((d_s i)⁻¹ • ·) hi
    rw [← Matrix.smul_mulVec, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ (hd i), one_smul] at hsmul
    simpa only [div_eq_inv_mul] using hsmul
  · have hi := congr_fun (congr_arg (d_s i • ·) (h i)) j
    rw [← Matrix.smul_mulVec, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ (hd i), mul_inv_cancel₀ (hd i), one_smul] at hi
    exact (hblock (VR *ᵥ u) i j).trans hi

/-- Denominator polynomial `det(I₂ + z Θ_ℂ)` for a 2-stage Runge–Kutta Butcher tableau. -/
noncomputable def twoStageRKDenomPoly (T : ButcherTableau 2) : ℂ[X] :=
  C 1 + C ((T.matrix 0 0 + T.matrix 1 1 : ℝ) : ℂ) * X +
    C ((T.matrix 0 0 * T.matrix 1 1 - T.matrix 0 1 * T.matrix 1 0 : ℝ) : ℂ) * X ^ 2

/-- Definitional unfolding of `twoStageRKDenomPoly`. -/
lemma twoStageRKDenomPoly_def (T : ButcherTableau 2) :
    twoStageRKDenomPoly T = C 1 + C ((T.matrix 0 0 + T.matrix 1 1 : ℝ) : ℂ) * X +
      C ((T.matrix 0 0 * T.matrix 1 1 - T.matrix 0 1 * T.matrix 1 0 : ℝ) : ℂ) * X ^ 2 := rfl

/-- Numerator polynomial `det(I₂ + z Θ_ℂ - z 1 b_ℂᵀ)` for a 2-stage Runge–Kutta tableau. -/
noncomputable def twoStageRKNumPoly (T : ButcherTableau 2) : ℂ[X] :=
  C 1 + C ((T.matrix 0 0 + T.matrix 1 1 - T.weights 0 - T.weights 1 : ℝ) : ℂ) * X +
    C (((T.matrix 0 0 - T.weights 0) * (T.matrix 1 1 - T.weights 1) -
      (T.matrix 0 1 - T.weights 1) * (T.matrix 1 0 - T.weights 0) : ℝ) : ℂ) * X ^ 2

/-- Definitional unfolding of `twoStageRKNumPoly`. -/
lemma twoStageRKNumPoly_def (T : ButcherTableau 2) :
    twoStageRKNumPoly T =
      C 1 + C ((T.matrix 0 0 + T.matrix 1 1 - T.weights 0 - T.weights 1 : ℝ) : ℂ) * X +
        C (((T.matrix 0 0 - T.weights 0) * (T.matrix 1 1 - T.weights 1) -
          (T.matrix 0 1 - T.weights 1) * (T.matrix 1 0 - T.weights 0) : ℝ) : ℂ) * X ^ 2 := rfl

/-- Evaluation of `twoStageRKDenomPoly T` at `z` equals `(T.stabilityPencil (-z)).det`. -/
@[simp, grind =] lemma eval_twoStageRKDenomPoly (T : ButcherTableau 2) (z : ℂ) :
    (twoStageRKDenomPoly T).eval z = (T.stabilityPencil (-z)).det := by
  rw [twoStageRKDenomPoly, Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply]
  ring

/-- Evaluation of `twoStageRKNumPoly T` at `z` equals
`det(T.stabilityPencil (-z) + (-z) • vecMulVec 1 T.complexWeights)`. -/
@[simp, grind =] lemma eval_twoStageRKNumPoly (T : ButcherTableau 2) (z : ℂ) :
    (twoStageRKNumPoly T).eval z =
      (T.stabilityPencil (-z) + (-z) • Matrix.vecMulVec 1 T.complexWeights).det := by
  rw [twoStageRKNumPoly, Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply]
  ring

/-- Step-(b) reduction for an arbitrary 2-stage Runge–Kutta tableau (`eq4.2`):
`(I_x + λ_n R_T(Δt A)) q = p` is equivalent to `(a₀ I_x + a₁ (Δt A) + a₂ (Δt A)²) q = D(Δt A) p`. -/
theorem twoStageRK_stepB_eq_quadratic {m : ℕ} (T : ButcherTableau 2) (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (hdet : ∀ j : Fin m, (T.stabilityPencil (-(Δt : ℂ) * eig j)).det ≠ 0)
    (lam : ℂ) (q p : Fin m → ℂ) :
    let Z := (Δt : ℂ) • A
    let a₀ : ℂ := 1 + lam
    let a₁ : ℂ := (T.matrix 0 0 + T.matrix 1 1 : ℂ) +
      lam * ((T.matrix 0 0 + T.matrix 1 1 - T.weights 0 - T.weights 1 : ℝ) : ℂ)
    let a₂ : ℂ := ((T.matrix 0 0 * T.matrix 1 1 - T.matrix 0 1 * T.matrix 1 0 : ℝ) : ℂ) +
      lam * (((T.matrix 0 0 - T.weights 0) * (T.matrix 1 1 - T.weights 1) -
        (T.matrix 0 1 - T.weights 1) * (T.matrix 1 0 - T.weights 0) : ℝ) : ℂ)
    (1 + lam • rkStabilityMatrix T Δt A) *ᵥ q = p ↔
      (a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + a₁ • Z + a₂ • Z ^ 2) *ᵥ q =
        aeval Z (twoStageRKDenomPoly T) *ᵥ p := by
  intro Z a₀ a₁ a₂
  have hZ : Z = P * Matrix.diagonal (fun j ↦ (Δt : ℂ) * eig j) * P⁻¹ := by
    rw [show Z = (Δt : ℂ) • A from rfl, hA, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    rfl
  have hD_eval : ∀ j : Fin m, (twoStageRKDenomPoly T).eval ((Δt : ℂ) * eig j) ≠ 0 := fun j ↦ by
    simpa [eval_twoStageRKDenomPoly, neg_mul] using hdet j
  have hD_unit : IsUnit (aeval Z (twoStageRKDenomPoly T)) :=
    (isUnit_aeval_iff_forall_ne_zero hP hZ _).mpr hD_eval
  have hD_mulVec : Function.Injective (aeval Z (twoStageRKDenomPoly T)).mulVec := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
    intro v₁ v₂ hv
    have hv' := congr_arg ((aeval Z (twoStageRKDenomPoly T))⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd,
      Matrix.one_mulVec, Matrix.one_mulVec] at hv'
  have hMat : aeval Z (twoStageRKDenomPoly T) * (1 + lam • rkStabilityMatrix T Δt A) =
      a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + a₁ • Z + a₂ • Z ^ 2 := by
    have hR := (rkStabilityMatrix_eq_conj_diagonal T Δt hP hA hdet).2
    have hD := aeval_eq_conj_diagonal hP hZ (twoStageRKDenomPoly T)
    have hPolyEq : twoStageRKDenomPoly T + C lam * twoStageRKNumPoly T =
        C a₀ + C a₁ * X + C a₂ * X ^ 2 := by
      simp only [twoStageRKDenomPoly, twoStageRKNumPoly, a₀, a₁, a₂]
      push_cast
      simp only [map_add, map_sub, map_mul, map_one]
      ring
    have hPoly : a₀ • (1 : Matrix (Fin m) (Fin m) ℂ) + a₁ • Z + a₂ • Z ^ 2 =
        aeval Z (twoStageRKDenomPoly T + C lam * twoStageRKNumPoly T) := by
      rw [hPolyEq]
      simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, Matrix.one_mul]
    rw [hPoly, hD, aeval_eq_conj_diagonal hP hZ, hR, ← conj_one_eq_one hP, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    let D₁ : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun j ↦ (twoStageRKDenomPoly T).eval ((Δt : ℂ) * eig j)
    let D₂ : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun j ↦ T.stabilityFunction (-(Δt : ℂ) * eig j)
    let D₃ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j ↦
      (twoStageRKDenomPoly T + C lam * twoStageRKNumPoly T).eval ((Δt : ℂ) * eig j)
    have hdiag_mul : D₁ * (1 + lam • D₂) = D₃ := by
      ext i j
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [D₁, D₃, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          smul_eq_mul, eval_add, eval_mul, eval_C, eval_twoStageRKDenomPoly, eval_twoStageRKNumPoly,
          T.stabilityFunction_eq_det_div (by simpa [neg_mul] using hdet i), neg_mul]
        have hne' : (T.stabilityPencil (-((Δt : ℂ) * eig i))).det ≠ 0 := by
          rw [← neg_mul]; exact hdet i
        rw [mul_div_cancel₀ _ hne']
      · simp [D₁, D₃, hij]
    calc (P * D₁ * P⁻¹) * (P * (1 + lam • D₂) * P⁻¹)
        = P * (D₁ * (P⁻¹ * P) * (1 + lam • D₂)) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D₁ * (1 + lam • D₂)) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
      _ = P * D₃ * P⁻¹ := by rw [hdiag_mul]
  rw [← hD_mulVec.eq_iff, Matrix.mulVec_mulVec, hMat]

/-- Non-degenerate intended-domain witness verifying that the Section 4 elimination matrix
`twoStageElimMatrix` in `` admits an invertible eigenvector matrix `V_s` and nonzero
eigenvalues `d_s`, satisfying all hypotheses of `twoStageRKElimination_iff` and
`twoStageRKElimination_diagonalized` simultaneously. -/
theorem twoStageRKElimination_diagonalized_witness :
    let μ : ℂ := 1
    let a₀ : ℂ := 1
    let a₁ : ℂ := 3
    let a₂ : ℂ := 2
    let W_s := twoStageElimMatrix μ a₀ a₁ a₂
    let V_s : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]
    let d_s : Fin 2 → ℂ := ![2, 1]
    μ ≠ 0 ∧ a₀ ≠ 0 ∧ IsUnit V_s ∧ W_s = V_s * Matrix.diagonal d_s * V_s⁻¹ ∧
      ∀ i : Fin 2, d_s i ≠ 0 := by
  dsimp only
  have hdet : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two]
  have hV : IsUnit (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  have hVinv : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, 1; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨one_ne_zero, one_ne_zero, hV, ?_, ?_⟩
  · rw [hVinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num
  · intro i
    fin_cases i <;> norm_num

end BlockFourierAndElimination

end Papers.arxiv_2102_04646
