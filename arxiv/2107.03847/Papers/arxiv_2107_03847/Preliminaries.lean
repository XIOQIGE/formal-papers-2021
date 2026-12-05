module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Section 1 Preliminaries: QBSH Dynamics, Hurwitz Stability, and Lyapunov Theory

This module formalizes the foundational definitions and Section 1 lemmas of Bo Yu, Ning Dong,
and Qiong Tang, *"Existence of The Solution to The Quadratic Bilinear Equation Arising from A
Class of Quadratic Dynamical Systems"* (`arXiv:2107.03847v1`), all isolated inside
`Papers.arxiv_2107_03847`:

1. **Kronecker-to-Hadamard system and Gramian bridge**: `hadamardKroneckerMatrix` realizing
   $H(x \otimes y) = (G x) \odot (F y)$ and
   $H(X \otimes Y) H^\top = (G X G^\top) \odot (F Y F^\top)$, continuous-time QBSH state drift
   `qbshDrift`, output map `qbshOutput`, trajectory predicates `IsQBSHTrajectoryOn` and
   `IsQBSHTrajectory`, and QBEH residual `qbehResidual`.
2. **Spectral stability and semi-stability**: complex-spectrum characterizations of
   `Matrix.IsHurwitzStable` and `IsHurwitzSemistable`, transpose invariance, and a `2 × 2`
   skew-symmetric imaginary-axis separation witness.
3. **Continuous Lyapunov operator and improper integral**: `continuousLyapunovMap`,
   `infiniteLyapunovIntegral`, linear and continuous-linear equivalences `continuousLyapunovEquiv`
   and `continuousLyapunovCLE`, unique solvability of `A * X + X * Aᵀ = B`, and Loewner-order
   inverse positivity.

## Main declarations

- `Papers.arxiv_2107_03847.hadamardKroneckerMatrix`,
  `Papers.arxiv_2107_03847.hadamardKroneckerMatrix_mulVec`,
  `Papers.arxiv_2107_03847.hadamardKroneckerMatrix_mul_kronecker_mul_transpose`.
- `Papers.arxiv_2107_03847.qbshDrift`, `Papers.arxiv_2107_03847.qbshOutput`,
  `Papers.arxiv_2107_03847.IsQBSHTrajectoryOn`, `Papers.arxiv_2107_03847.IsQBSHTrajectory`,
  `Papers.arxiv_2107_03847.qbehResidual`, `Papers.arxiv_2107_03847.qbehResidual_eq_kronecker`.
- `Papers.arxiv_2107_03847.isHurwitzStable_iff_spectrum`,
  `Papers.arxiv_2107_03847.IsHurwitzSemistable`,
  `Papers.arxiv_2107_03847.isHurwitzSemistable_iff_spectrum`,
  `Papers.arxiv_2107_03847.exists_isHurwitzSemistable_not_isHurwitzStable_fin_two`.
- `Papers.arxiv_2107_03847.continuousLyapunovMap`,
  `Papers.arxiv_2107_03847.infiniteLyapunovIntegral`,
  `Papers.arxiv_2107_03847.mul_infiniteLyapunovIntegral_add_mul_transpose`,
  `Papers.arxiv_2107_03847.continuousLyapunovEquiv`,
  `Papers.arxiv_2107_03847.continuousLyapunovCLE`,
  `Papers.arxiv_2107_03847.existsUnique_isSymm_continuousLyapunov`,
  `Papers.arxiv_2107_03847.nonneg_of_continuousLyapunov_nonpos`.

## Source correspondence

- Section 1, ``, ``, ``, and Section 2, ``
  (lines 102–150, 268): `hadamardKroneckerMatrix`, `qbshDrift`, `qbshOutput`,
  `IsQBSHTrajectoryOn`, `IsQBSHTrajectory`, `qbehResidual`, `qbehResidual_eq_kronecker`.
- Section 1, Definition 1.1 (lines 165–167): `isHurwitzStable_iff_spectrum`,
  `IsHurwitzSemistable`, `isHurwitzSemistable_iff_spectrum`.
- Section 1, Lemma 1.2 (``, lines 169–182):
  `mul_infiniteControllabilityGramian_add_eq_zero`,
  `mul_infiniteControllabilityGramian_replicateCol_add_vecMulVec_eq_zero`,
  `mul_infiniteLyapunovIntegral_vecMulVec_add_eq_zero`.
- Section 1, Lemma 1.3 (``, lines 184–191) and Section 3 (lines 319–322):
  `continuousLyapunovMap`, `infiniteLyapunovIntegral`, `continuousLyapunovEquiv`,
  `continuousLyapunovCLE`, `existsUnique_continuousLyapunov`,
  `existsUnique_isSymm_continuousLyapunov`, `posSemidef_of_continuousLyapunov_neg_posSemidef`,
  `nonneg_of_continuousLyapunov_nonpos`.

## Formalization notes

- None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix MeasureTheory Polynomial Topology
open scoped Kronecker Matrix

/-! ### 1. Kronecker-to-Hadamard System and Gramian Bridge -/

section KroneckerHadamardBridge

/-- The `m × (n × n)` matrix whose `(r, (i, j))` entry is `G r i * F r j`, realizing the row-wise
Hadamard product `(G *ᵥ x) * (F *ᵥ y)` as a matrix-vector product against `x ⊗ y`. -/
@[expose] def hadamardKroneckerMatrix {R m n : Type*} [Mul R] (G F : Matrix m n R) :
    Matrix m (n × n) R :=
  Matrix.of fun r ij ↦ G r ij.1 * F r ij.2

@[grind =] theorem hadamardKroneckerMatrix_apply {R m n : Type*} [Mul R]
    (G F : Matrix m n R) (r : m) (ij : n × n) :
    hadamardKroneckerMatrix G F r ij = G r ij.1 * F r ij.2 := rfl

/-- Acting by `hadamardKroneckerMatrix G F` on the pure tensor `(i, j) ↦ x i * y j`
produces the entrywise product `(G *ᵥ x) * (F *ᵥ y)`. -/
theorem hadamardKroneckerMatrix_mulVec {R m n : Type*} [CommSemiring R] [Fintype n]
    (G F : Matrix m n R) (x y : n → R) :
    hadamardKroneckerMatrix G F *ᵥ (fun ij : n × n ↦ x ij.1 * y ij.2) =
      (G *ᵥ x) * (F *ᵥ y) := by
  ext r
  simp only [mulVec, dotProduct, hadamardKroneckerMatrix_apply, Pi.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    mul_mul_mul_comm (G r i) (F r j) (x i) (y j)

/-- Conjugating `X ⊗ₖ Y` by `hadamardKroneckerMatrix G F` yields the Hadamard product
`(G * X * Gᵀ) ⊙ (F * Y * Fᵀ)`. -/
theorem hadamardKroneckerMatrix_mul_kronecker_mul_transpose {R m n : Type*} [CommSemiring R]
    [Fintype n] (G F : Matrix m n R) (X Y : Matrix n n R) :
    hadamardKroneckerMatrix G F * (X ⊗ₖ Y) * (hadamardKroneckerMatrix G F)ᵀ =
      (G * X * Gᵀ) ⊙ (F * Y * Fᵀ) := by
  ext r s
  simp only [Matrix.mul_apply, transpose_apply, hadamardKroneckerMatrix_apply, kroneckerMap_apply,
    hadamard_apply, Fintype.sum_prod_type]
  calc
    ∑ k : n, ∑ l : n,
        (∑ i : n, ∑ j : n, G r i * F r j * (X i k * Y j l)) * (G s k * F s l)
      = ∑ k : n, ∑ l : n,
          (((∑ i : n, G r i * X i k) * G s k) * ((∑ j : n, F r j * Y j l) * F s l)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hinner :
            (∑ i : n, ∑ j : n, G r i * F r j * (X i k * Y j l)) =
              (∑ i : n, G r i * X i k) * ∑ j : n, F r j * Y j l := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            mul_mul_mul_comm (G r i) (F r j) (X i k) (Y j l)
        rw [hinner]
        exact mul_mul_mul_comm _ _ (G s k) (F s l)
    _ = (∑ k : n, (∑ i : n, G r i * X i k) * G s k) *
          ∑ l : n, (∑ j : n, F r j * Y j l) * F s l :=
        (Finset.sum_mul_sum _ _ _ _).symm

end KroneckerHadamardBridge

section QBSHSystem

variable {p n : Type*} [Fintype n]

/-- State drift vector `A *ᵥ x + (G *ᵥ x) * (F *ᵥ x) + u • (M *ᵥ x) + u • b` of a continuous-time
single-input quadratic bilinear system with Hadamard product (QBSH). -/
@[expose] def qbshDrift (A G F M : Matrix n n ℝ) (b x : n → ℝ) (u : ℝ) : n → ℝ :=
  A *ᵥ x + (G *ᵥ x) * (F *ᵥ x) + u • (M *ᵥ x) + u • b

/-- Defining formula for `qbshDrift`. -/
theorem qbshDrift_def (A G F M : Matrix n n ℝ) (b x : n → ℝ) (u : ℝ) :
    qbshDrift A G F M b x u = A *ᵥ x + (G *ᵥ x) * (F *ᵥ x) + u • (M *ᵥ x) + u • b := rfl

@[grind =] theorem qbshDrift_apply (A G F M : Matrix n n ℝ) (b x : n → ℝ) (u : ℝ) (i : n) :
    qbshDrift A G F M b x u i =
      (A *ᵥ x) i + (G *ᵥ x) i * (F *ᵥ x) i + u * (M *ᵥ x) i + u * b i := rfl

/-- At zero state and zero control input, `qbshDrift` vanishes. -/
@[simp] theorem qbshDrift_zero_zero (A G F M : Matrix n n ℝ) (b : n → ℝ) :
    qbshDrift A G F M b 0 0 = 0 := by ext i; simp [qbshDrift_apply]

/-- Equivalence between the Kronecker-product quadratic bilinear drift with
`H = hadamardKroneckerMatrix G F` and the Hadamard-product drift `qbshDrift`. -/
theorem qbshDrift_eq_kronecker (A G F M : Matrix n n ℝ) (b x : n → ℝ) (u : ℝ) :
    qbshDrift A G F M b x u =
      A *ᵥ x + hadamardKroneckerMatrix G F *ᵥ (fun ij : n × n ↦ x ij.1 * x ij.2) +
        u • (M *ᵥ x) + u • b := by
  rw [hadamardKroneckerMatrix_mulVec, qbshDrift_def]

/-- Linear output map `C *ᵥ x` of a quadratic bilinear system. -/
@[expose] def qbshOutput (C : Matrix p n ℝ) (x : n → ℝ) : p → ℝ := C *ᵥ x

@[grind =] theorem qbshOutput_apply (C : Matrix p n ℝ) (x : n → ℝ) (i : p) :
    qbshOutput C x i = (C *ᵥ x) i := rfl

/-- A state curve `x : ℝ → n → ℝ` is a trajectory of the QBSH on `s ⊆ ℝ` with zero initial state
if `x 0 = 0` and `HasDerivWithinAt x (qbshDrift A G F M b (x t) (u t)) s t` for all `t ∈ s`. -/
@[expose] def IsQBSHTrajectoryOn (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (s : Set ℝ) : Prop :=
  x 0 = 0 ∧ ∀ t ∈ s, HasDerivWithinAt x (qbshDrift A G F M b (x t) (u t)) s t

@[grind =] theorem isQBSHTrajectoryOn_iff {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {s : Set ℝ} :
    IsQBSHTrajectoryOn A G F M b u x s ↔
      x 0 = 0 ∧ ∀ t ∈ s, HasDerivWithinAt x (qbshDrift A G F M b (x t) (u t)) s t := Iff.rfl

/-- A state curve `x : ℝ → n → ℝ` is a global trajectory of the QBSH with zero initial state if
`x 0 = 0` and `HasDerivAt x (qbshDrift A G F M b (x t) (u t)) t` for all `t : ℝ`. -/
@[expose] def IsQBSHTrajectory (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ t : ℝ, HasDerivAt x (qbshDrift A G F M b (x t) (u t)) t

@[grind =] theorem isQBSHTrajectory_iff {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} :
    IsQBSHTrajectory A G F M b u x ↔
      x 0 = 0 ∧ ∀ t : ℝ, HasDerivAt x (qbshDrift A G F M b (x t) (u t)) t := Iff.rfl

/-- Every global QBSH trajectory restricts to a trajectory on any subset `s : Set ℝ`. -/
theorem IsQBSHTrajectory.isQBSHTrajectoryOn {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} (hx : IsQBSHTrajectory A G F M b u x) (s : Set ℝ) :
    IsQBSHTrajectoryOn A G F M b u x s :=
  ⟨hx.1, fun t _ ↦ (hx.2 t).hasDerivWithinAt⟩

/-- Residual operator
`Q(X) = A * X + X * Aᵀ + D + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)`
of the quadratic bilinear equation with Hadamard product (QBEH). -/
@[expose] def qbehResidual (A G F M D X : Matrix n n ℝ) : Matrix n n ℝ :=
  A * X + X * Aᵀ + D + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)

/-- Defining formula for `qbehResidual`. -/
theorem qbehResidual_def (A G F M D X : Matrix n n ℝ) :
    qbehResidual A G F M D X =
      A * X + X * Aᵀ + D + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ) := rfl

/-- Evaluating `qbehResidual` at `X = 0` returns `D`. -/
@[simp, grind =]
theorem qbehResidual_zero (A G F M D : Matrix n n ℝ) :
    qbehResidual A G F M D 0 = D := by
  ext i j
  simp [qbehResidual_def]

/-- Equivalence between the Kronecker-product quadratic bilinear algebraic residual with
`H = hadamardKroneckerMatrix G F` and `qbehResidual`. -/
theorem qbehResidual_eq_kronecker (A G F M D X : Matrix n n ℝ) :
    qbehResidual A G F M D X =
      A * X + X * Aᵀ +
        hadamardKroneckerMatrix G F * (X ⊗ₖ X) * (hadamardKroneckerMatrix G F)ᵀ +
        M * X * Mᵀ + D := by
  rw [hadamardKroneckerMatrix_mul_kronecker_mul_transpose, qbehResidual_def]
  abel

/-- Transposing `qbehResidual A G F M D X` transposes `D` and `X`. -/
theorem transpose_qbehResidual (A G F M D X : Matrix n n ℝ) :
    (qbehResidual A G F M D X)ᵀ = qbehResidual A G F M Dᵀ Xᵀ := by
  have hconj (K : Matrix n n ℝ) : (K * X * Kᵀ)ᵀ = K * Xᵀ * Kᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [qbehResidual_def, qbehResidual_def]
  simp only [transpose_add, transpose_hadamard, hconj]
  rw [transpose_mul, transpose_mul, transpose_transpose, add_comm (Xᵀ * Aᵀ) (A * Xᵀ)]

/-- When `D` and `X` are symmetric, `qbehResidual A G F M D X` is symmetric. -/
theorem isSymm_qbehResidual (A G F M : Matrix n n ℝ) {D X : Matrix n n ℝ}
    (hD : D.IsSymm) (hX : X.IsSymm) :
    (qbehResidual A G F M D X).IsSymm := by
  rw [IsSymm, transpose_qbehResidual, hD.eq, hX.eq]

/-- If `X` is symmetric and `qbehResidual A G F M D X` is Hermitian (equivalently symmetric over
`ℝ`), then the constant term `D` is symmetric. -/
theorem isSymm_of_isHermitian_qbehResidual {A G F M D X : Matrix n n ℝ}
    (hX : X.IsSymm) (hQ : (qbehResidual A G F M D X).IsHermitian) :
    D.IsSymm := by
  have hQsymm : (qbehResidual A G F M D X).IsSymm := isHermitian_iff_isSymm.mp hQ
  have htr : qbehResidual A G F M Dᵀ X = qbehResidual A G F M D X := by
    simpa only [transpose_qbehResidual, hX.eq] using hQsymm.eq
  refine IsSymm.ext_iff.mpr fun i j ↦ ?_
  have hij := congr_fun₂ htr i j
  simp only [qbehResidual_def, Matrix.add_apply, transpose_apply] at hij
  linarith

open scoped MatrixOrder in
/-- If `0 ≤ X` and `0 ≤ qbehResidual A G F M D X` in the Loewner order, then `D` is symmetric. -/
theorem isSymm_of_qbehResidual_nonneg {A G F M D X : Matrix n n ℝ}
    (hX : 0 ≤ X) (hQ : 0 ≤ qbehResidual A G F M D X) :
    D.IsSymm :=
  isSymm_of_isHermitian_qbehResidual
    (isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hX).isHermitian)
    (Matrix.nonneg_iff_posSemidef.mp hQ).isHermitian

open scoped MatrixOrder in
/-- If `0 ≤ X` and `qbehResidual A G F M D X ≤ 0` in the Loewner order, then `D` is symmetric. -/
theorem isSymm_of_qbehResidual_nonpos {A G F M D X : Matrix n n ℝ}
    (hX : 0 ≤ X) (hQ : qbehResidual A G F M D X ≤ 0) :
    D.IsSymm := by
  have hneg : (-qbehResidual A G F M D X).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp hQ
  have hneg_symm : (-qbehResidual A G F M D X).IsSymm :=
    isHermitian_iff_isSymm.mp hneg.isHermitian
  have hQ_symm : (qbehResidual A G F M D X).IsSymm :=
    neg_inj.mp (by simpa only [transpose_neg] using hneg_symm.eq)
  exact isSymm_of_isHermitian_qbehResidual
    (isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hX).isHermitian)
    (isHermitian_iff_isSymm.mpr hQ_symm)

end QBSHSystem

/-! ### 2. Spectral Stability and Semi-stability -/

section HurwitzSemistability

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_spectrum_map_ofRealHom_iff {A : Matrix n n ℝ} {z : ℂ} :
    z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔ aeval z A.charpoly = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def]
  have hmap : A.map Complex.ofRealHom = A.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, charpoly_map, Polynomial.eval_map_algebraMap]

/-- Complex-spectrum characterization of `Matrix.IsHurwitzStable`: `A` is Hurwitz stable if and
only if every element of `spectrum ℂ (A.map Complex.ofRealHom)` has strictly negative real part. -/
theorem isHurwitzStable_iff_spectrum {A : Matrix n n ℝ} :
    A.IsHurwitzStable ↔ ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re < 0 := by
  rw [isHurwitzStable_iff]
  exact forall_congr' fun z ↦ imp_congr_left mem_spectrum_map_ofRealHom_iff.symm

/-- A real square matrix `A` is **Hurwitz semi-stable** if every complex root of its characteristic
polynomial lies in the closed left half-plane `{z : ℂ | z.re ≤ 0}`. -/
@[expose] def IsHurwitzSemistable (A : Matrix n n ℝ) : Prop :=
  ∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≤ 0

@[grind =]
theorem isHurwitzSemistable_iff {A : Matrix n n ℝ} :
    IsHurwitzSemistable A ↔ ∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≤ 0 := Iff.rfl

/-- Complex-spectrum characterization of `IsHurwitzSemistable`: `A` is Hurwitz semi-stable if and
only if every element of `spectrum ℂ (A.map Complex.ofRealHom)` has nonpositive real part. -/
theorem isHurwitzSemistable_iff_spectrum {A : Matrix n n ℝ} :
    IsHurwitzSemistable A ↔ ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re ≤ 0 := by
  rw [isHurwitzSemistable_iff]
  exact forall_congr' fun z ↦ imp_congr_left mem_spectrum_map_ofRealHom_iff.symm

/-- Every Hurwitz-stable real matrix is Hurwitz semi-stable. -/
theorem isHurwitzSemistable_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    IsHurwitzSemistable A :=
  fun z hz ↦ (isHurwitzStable_iff.mp hA z hz).le

/-- Transposing a real matrix preserves Hurwitz semi-stability. -/
@[simp, grind =]
theorem isHurwitzSemistable_transpose_iff (A : Matrix n n ℝ) :
    IsHurwitzSemistable Aᵀ ↔ IsHurwitzSemistable A := by
  simp only [isHurwitzSemistable_iff, charpoly_transpose]

/-- If `A` is Hurwitz semi-stable, so is `Aᵀ`. -/
theorem isHurwitzSemistable_transpose {A : Matrix n n ℝ} (hA : IsHurwitzSemistable A) :
    IsHurwitzSemistable Aᵀ :=
  (isHurwitzSemistable_transpose_iff A).mpr hA

/-- Strict separation of `IsHurwitzSemistable` and `Matrix.IsHurwitzStable` on `Fin 2`:
the skew-symmetric rotation generator `[[0, -1], [1, 0]]` has purely imaginary eigenvalues `±i`, so
it is Hurwitz semi-stable without being Hurwitz stable. -/
theorem exists_isHurwitzSemistable_not_isHurwitzStable_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsHurwitzSemistable A ∧ ¬ A.IsHurwitzStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    have hchar : A.charpoly = X ^ 2 + 1 := by
      rw [charpoly_fin_two]
      simp [A, trace, Fin.sum_univ_two, det_fin_two]
    rw [hchar, map_add, map_pow, aeval_X, map_one] at hz
    have hsq : z * z = -1 := by linear_combination hz
    have him : (z * z).im = 0 := by rw [hsq]; simp
    have hre : (z * z).re = -1 := by rw [hsq]; simp
    rw [Complex.mul_im] at him
    rw [Complex.mul_re] at hre
    rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hzr | hzi
    · exact hzr.le
    · exfalso
      rw [hzi] at hre
      nlinarith [sq_nonneg z.re]
  · rw [isHurwitzStable_fin_two_iff]
    rintro ⟨htr, -⟩
    simp [A, trace, Fin.sum_univ_two] at htr

end HurwitzSemistability

/-! ### 3. Continuous Lyapunov Operator, Improper Integral, and Unique Solvability -/

section ContinuousLyapunovMap

/-- The continuous-time Lyapunov linear operator `X ↦ A * X + X * Aᵀ` on `Matrix n n R`, realized
as `Matrix.sylvesterMap A (-Aᵀ)`. -/
@[expose] def continuousLyapunovMap {R n : Type*} [CommRing R] [Fintype n] (A : Matrix n n R) :
    Matrix n n R →ₗ[R] Matrix n n R :=
  sylvesterMap A (-Aᵀ)

private lemma continuousLyapunovMap_def {R n : Type*} [CommRing R] [Fintype n] (A : Matrix n n R) :
    continuousLyapunovMap A = sylvesterMap A (-Aᵀ) := rfl

@[grind =]
theorem continuousLyapunovMap_apply {R n : Type*} [CommRing R] [Fintype n]
    (A X : Matrix n n R) :
    continuousLyapunovMap A X = A * X + X * Aᵀ := by
  rw [continuousLyapunovMap_def, sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add]

/-- Transposing `continuousLyapunovMap A X` yields `continuousLyapunovMap A Xᵀ`. -/
theorem transpose_continuousLyapunovMap {R n : Type*} [CommRing R] [Fintype n]
    (A X : Matrix n n R) :
    (continuousLyapunovMap A X)ᵀ = continuousLyapunovMap A Xᵀ := by
  rw [continuousLyapunovMap_apply, continuousLyapunovMap_apply, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, add_comm]

/-- The continuous Lyapunov operator preserves matrix symmetry. -/
theorem isSymm_continuousLyapunovMap {R n : Type*} [CommRing R] [Fintype n]
    {X : Matrix n n R} (hX : X.IsSymm) (A : Matrix n n R) :
    (continuousLyapunovMap A X).IsSymm := by
  rw [IsSymm, transpose_continuousLyapunovMap, hX.eq]

end ContinuousLyapunovMap

section InfiniteLyapunovIntegral

variable {n m : Type*} [Fintype n] [DecidableEq n]

section LyapunovBochner

open scoped Matrix.Norms.L2Operator

/-- The improper continuous-time Lyapunov integral
`∫ v in Set.Ici 0, exp (v • A) * Q * exp (v • Aᵀ)` on `Matrix n n ℝ`. -/
noncomputable def infiniteLyapunovIntegral (A Q : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ)

/-- Defining Bochner-integral formula for `infiniteLyapunovIntegral`. -/
theorem infiniteLyapunovIntegral_def (A Q : Matrix n n ℝ) :
    infiniteLyapunovIntegral A Q =
      ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ) := by
  unfold infiniteLyapunovIntegral
  rfl

/-- At `Q = 0`, `infiniteLyapunovIntegral A 0` vanishes. -/
@[simp]
theorem infiniteLyapunovIntegral_zero (A : Matrix n n ℝ) :
    infiniteLyapunovIntegral A 0 = 0 := by
  simp [infiniteLyapunovIntegral_def]

/-- Scalar multiplication commutes with `infiniteLyapunovIntegral`. -/
@[simp]
theorem infiniteLyapunovIntegral_smul (c : ℝ) (A Q : Matrix n n ℝ) :
    infiniteLyapunovIntegral A (c • Q) = c • infiniteLyapunovIntegral A Q := by
  rw [infiniteLyapunovIntegral_def, infiniteLyapunovIntegral_def, ← MeasureTheory.integral_smul]
  refine setIntegral_congr_fun measurableSet_Ici fun v _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Negating `Q` negates `infiniteLyapunovIntegral A Q`. -/
@[simp]
theorem infiniteLyapunovIntegral_neg (A Q : Matrix n n ℝ) :
    infiniteLyapunovIntegral A (-Q) = -infiniteLyapunovIntegral A Q := by
  simpa only [neg_one_smul] using infiniteLyapunovIntegral_smul (-1 : ℝ) A Q

/-- On outer products `Q = B * Bᵀ`, `infiniteLyapunovIntegral` coincides with
`Matrix.infiniteControllabilityGramian`. -/
theorem infiniteLyapunovIntegral_mul_transpose_eq [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    infiniteLyapunovIntegral A (B * Bᵀ) = infiniteControllabilityGramian A B := by
  rw [infiniteLyapunovIntegral_def, infiniteControllabilityGramian_def]

/-- Single-input specialization connecting `infiniteControllabilityGramian A (replicateCol Unit b)`
with `infiniteLyapunovIntegral A (vecMulVec b b)`. -/
theorem infiniteControllabilityGramian_replicateCol_eq (A : Matrix n n ℝ) (b : n → ℝ) :
    infiniteControllabilityGramian A (replicateCol Unit b) =
      infiniteLyapunovIntegral A (vecMulVec b b) := by
  rw [← infiniteLyapunovIntegral_mul_transpose_eq, transpose_replicateCol, ← vecMulVec_eq Unit]

private noncomputable def transposeMatrixCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

private lemma transpose_exp_conj (A Q : Matrix n n ℝ) (v : ℝ) :
    (NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ))ᵀ =
      NormedSpace.exp (v • A) * Qᵀ * NormedSpace.exp (v • Aᵀ) := by
  rw [transpose_mul, transpose_mul, ← exp_transpose, ← exp_transpose, transpose_smul,
    transpose_smul, transpose_transpose, ← Matrix.mul_assoc]

/-- Transposing `infiniteLyapunovIntegral A Q` yields `infiniteLyapunovIntegral A Qᵀ`. -/
theorem transpose_infiniteLyapunovIntegral (A Q : Matrix n n ℝ) :
    (infiniteLyapunovIntegral A Q)ᵀ = infiniteLyapunovIntegral A Qᵀ := by
  let f : Matrix n n ℝ → ℝ → Matrix n n ℝ :=
    fun M v ↦ NormedSpace.exp (v • A) * M * NormedSpace.exp (v • Aᵀ)
  by_cases hf : IntegrableOn (f Q) (Set.Ici (0 : ℝ))
  · rw [infiniteLyapunovIntegral_def, infiniteLyapunovIntegral_def]
    have hcomm := (transposeMatrixCLM (n := n)).integral_comp_comm hf
    change transposeMatrixCLM (∫ v in Set.Ici (0 : ℝ), f Q v) = ∫ v in Set.Ici (0 : ℝ), f Qᵀ v
    rw [← hcomm]
    exact setIntegral_congr_fun measurableSet_Ici fun v _ ↦ transpose_exp_conj A Q v
  · have hfT : ¬ IntegrableOn (f Qᵀ) (Set.Ici (0 : ℝ)) := fun hT ↦ hf <| by
      have hcomp := (transposeMatrixCLM (n := n)).integrable_comp hT
      refine hcomp.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      change (f Qᵀ v)ᵀ = f Q v
      rw [transpose_exp_conj, transpose_transpose]
    rw [infiniteLyapunovIntegral_def, infiniteLyapunovIntegral_def, integral_undef hf,
      integral_undef hfT, transpose_zero]

/-- If `Q` is symmetric, then `infiniteLyapunovIntegral A Q` is symmetric. -/
theorem isSymm_infiniteLyapunovIntegral {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (A : Matrix n n ℝ) :
    (infiniteLyapunovIntegral A Q).IsSymm := by
  rw [IsSymm, transpose_infiniteLyapunovIntegral, hQ.eq]

/-- If `Q` is positive semidefinite, then `infiniteLyapunovIntegral A Q` is positive semidefinite.
-/
theorem posSemidef_infiniteLyapunovIntegral {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (A : Matrix n n ℝ) :
    (infiniteLyapunovIntegral A Q).PosSemidef := by
  open scoped MatrixOrder in
  let R : Matrix n n ℝ := CFC.sqrt Q
  open scoped MatrixOrder in
  have hR_symm : R.IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  open scoped MatrixOrder in
  have hQ_eq : Q = R * Rᵀ := by
    rw [hR_symm.eq]
    exact (CFC.sqrt_mul_sqrt_self Q hQ.nonneg).symm
  rw [hQ_eq, infiniteLyapunovIntegral_mul_transpose_eq]
  exact posSemidef_infiniteControllabilityGramian A R

/-- Under Hurwitz stability of `A`, `infiniteLyapunovIntegral A` preserves matrix addition. -/
theorem infiniteLyapunovIntegral_add {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (Q₁ Q₂ : Matrix n n ℝ) :
    infiniteLyapunovIntegral A (Q₁ + Q₂) =
      infiniteLyapunovIntegral A Q₁ + infiniteLyapunovIntegral A Q₂ := by
  have h₁ := hA.integrableOn_exp_smul_mul_exp_smul_transpose Q₁
  have h₂ := hA.integrableOn_exp_smul_mul_exp_smul_transpose Q₂
  rw [infiniteLyapunovIntegral_def, infiniteLyapunovIntegral_def, infiniteLyapunovIntegral_def,
    ← MeasureTheory.integral_add h₁ h₂]
  exact setIntegral_congr_fun measurableSet_Ici fun v _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]

/-- Under Hurwitz stability of `A`, `infiniteLyapunovIntegral A` commutes with finite sums. -/
theorem infiniteLyapunovIntegral_sum {ι : Type*} {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (s : Finset ι) (f : ι → Matrix n n ℝ) :
    infiniteLyapunovIntegral A (∑ i ∈ s, f i) = ∑ i ∈ s, infiniteLyapunovIntegral A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, infiniteLyapunovIntegral_add hA, ih, Finset.sum_insert ha]

private lemma continuous_exp_conj_matrix (A Q : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hexp (M : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact ((hexp A).mul continuous_const).mul (hexp Aᵀ)

/-- **Continuous Lyapunov identity for the improper Lyapunov integral**: if `A` is Hurwitz stable,
then `A * infiniteLyapunovIntegral A Q + infiniteLyapunovIntegral A Q * Aᵀ = -Q` for every matrix
`Q : Matrix n n ℝ`. -/
theorem mul_infiniteLyapunovIntegral_add_mul_transpose {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (Q : Matrix n n ℝ) :
    A * infiniteLyapunovIntegral A Q + infiniteLyapunovIntegral A Q * Aᵀ = -Q := by
  let f : ℝ → Matrix n n ℝ :=
    fun v ↦ NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ)
  let G : ℝ → Matrix n n ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, f v
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ A * X + X * Aᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
      cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }
  have hf_cont : Continuous f := continuous_exp_conj_matrix A Q
  have hftc_eq (t : ℝ) : L (G t) = f t - Q := by
    have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable 0 t
    have hcomm := L.intervalIntegral_comp_comm hf_int
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (L (f s)) s :=
      fun s _ ↦ hasDerivAt_exp_smul_mul_exp_smul_transpose A Q s
    have hint : IntervalIntegrable (fun s ↦ L (f s)) volume 0 t :=
      (L.continuous.comp hf_cont).intervalIntegrable 0 t
    rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [f]
  have hint_ioi : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp (hA.integrableOn_exp_smul_mul_exp_smul_transpose Q)
  have hG_lim : Tendsto G atTop (𝓝 (infiniteLyapunovIntegral A Q)) := by
    rw [infiniteLyapunovIntegral_def, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id
  have hlhs : Tendsto (fun t ↦ L (G t)) atTop (𝓝 (L (infiniteLyapunovIntegral A Q))) :=
    (L.continuous.tendsto _).comp hG_lim
  have hrhs : Tendsto (fun t ↦ f t - Q) atTop (𝓝 (-Q)) := by
    have hprod : Tendsto f atTop (𝓝 (0 * Q * 0)) :=
      ((hA.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        hA.transpose.tendsto_exp_smul_atTop_zero)
    simpa only [Matrix.zero_mul, Matrix.mul_zero, zero_sub] using hprod.sub tendsto_const_nhds
  rw [funext hftc_eq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Homogeneous rearrangement `A * G_∞ + G_∞ * Aᵀ + B * Bᵀ = 0` for the infinite-horizon
controllability Gramian of a Hurwitz-stable linear system. -/
theorem mul_infiniteControllabilityGramian_add_eq_zero [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    A * infiniteControllabilityGramian A B + infiniteControllabilityGramian A B * Aᵀ +
      B * Bᵀ = 0 := by
  rw [hA.mul_infiniteControllabilityGramian_add_mul_transpose, neg_add_cancel]

/-- Single-input vector specialization of the controllability Gramian Lyapunov equation for
`b : n → ℝ` with `D = vecMulVec b b`. -/
theorem mul_infiniteControllabilityGramian_replicateCol_add_vecMulVec_eq_zero
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (b : n → ℝ) :
    A * infiniteControllabilityGramian A (replicateCol Unit b) +
      infiniteControllabilityGramian A (replicateCol Unit b) * Aᵀ + vecMulVec b b = 0 := by
  have h := mul_infiniteControllabilityGramian_add_eq_zero hA (replicateCol Unit b)
  rwa [transpose_replicateCol, ← vecMulVec_eq Unit] at h

/-- Single-input vector specialization of the improper Lyapunov integral equation for `b : n → ℝ`
with `D = vecMulVec b b`. -/
theorem mul_infiniteLyapunovIntegral_vecMulVec_add_eq_zero
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (b : n → ℝ) :
    A * infiniteLyapunovIntegral A (vecMulVec b b) +
      infiniteLyapunovIntegral A (vecMulVec b b) * Aᵀ + vecMulVec b b = 0 := by
  rw [mul_infiniteLyapunovIntegral_add_mul_transpose hA, neg_add_cancel]

end LyapunovBochner

/-- For a Hurwitz-stable matrix `A`, `X ↦ A * X + X * Aᵀ` bundled as an `ℝ`-linear equivalence
`Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ` with integral inverse `B ↦ -infiniteLyapunovIntegral A B`. -/
noncomputable def continuousLyapunovEquiv {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ :=
  LinearEquiv.ofLinearMap (continuousLyapunovMap A)
    { toFun := fun B ↦ -infiniteLyapunovIntegral A B
      map_add' := fun B₁ B₂ ↦ by rw [infiniteLyapunovIntegral_add hA, neg_add]
      map_smul' := fun c B ↦ by rw [infiniteLyapunovIntegral_smul, RingHom.id_apply, smul_neg] }
    (LinearMap.ext fun B ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_neg, continuousLyapunovMap_apply,
        mul_infiniteLyapunovIntegral_add_mul_transpose hA, neg_neg])
    (LinearMap.ext fun X ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        continuousLyapunovMap_apply]
      refine hA.eq_of_mul_add_mul_transpose_eq ?_
      rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add,
        mul_infiniteLyapunovIntegral_add_mul_transpose hA, neg_neg])

@[simp, grind =] theorem continuousLyapunovEquiv_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (X : Matrix n n ℝ) :
    continuousLyapunovEquiv hA X = A * X + X * Aᵀ :=
  continuousLyapunovMap_apply A X

@[simp, grind =] theorem continuousLyapunovEquiv_symm_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n n ℝ) :
    (continuousLyapunovEquiv hA).symm B = -infiniteLyapunovIntegral A B := by
  unfold continuousLyapunovEquiv
  rfl

/-- The inverse continuous Lyapunov operator preserves matrix symmetry. -/
theorem isSymm_continuousLyapunovEquiv_symm {A B : Matrix n n ℝ} (hB : B.IsSymm)
    (hA : A.IsHurwitzStable) :
    ((continuousLyapunovEquiv hA).symm B).IsSymm := by
  rw [continuousLyapunovEquiv_symm_apply]
  exact (isSymm_infiniteLyapunovIntegral hB A).neg

open scoped MatrixOrder in
/-- Inverse positivity of the continuous Lyapunov operator in the Loewner order: if `A` is Hurwitz
stable and `B ≤ 0`, then `0 ≤ (continuousLyapunovEquiv hA).symm B`. -/
theorem nonneg_continuousLyapunovEquiv_symm_of_nonpos {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hB : B ≤ 0) :
    0 ≤ (continuousLyapunovEquiv hA).symm B := by
  have hnegB : (-B).PosSemidef := by simpa only [zero_sub] using Matrix.le_iff.mp hB
  rw [continuousLyapunovEquiv_symm_apply, ← infiniteLyapunovIntegral_neg,
    Matrix.nonneg_iff_posSemidef]
  exact posSemidef_infiniteLyapunovIntegral hnegB A

/-- Continuous linear equivalence `Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ` induced by the continuous
Lyapunov operator of a Hurwitz-stable matrix `A`. -/
noncomputable def continuousLyapunovCLE {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
  (continuousLyapunovEquiv hA).toContinuousLinearEquiv

@[simp, grind =] theorem continuousLyapunovCLE_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (X : Matrix n n ℝ) :
    continuousLyapunovCLE hA X = A * X + X * Aᵀ :=
  continuousLyapunovEquiv_apply hA X

@[simp, grind =] theorem continuousLyapunovCLE_symm_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n n ℝ) :
    (continuousLyapunovCLE hA).symm B = -infiniteLyapunovIntegral A B := by
  unfold continuousLyapunovCLE
  exact continuousLyapunovEquiv_symm_apply hA B

/-- For Hurwitz-stable `A` and any right-hand side `B : Matrix n n ℝ`, the continuous Lyapunov
equation `A * X + X * Aᵀ = B` admits a unique solution `X`. -/
theorem existsUnique_continuousLyapunov {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n n ℝ) :
    ∃! X : Matrix n n ℝ, A * X + X * Aᵀ = B := by
  simpa only [← continuousLyapunovEquiv_apply hA] using
    (continuousLyapunovEquiv hA).bijective.existsUnique B

/-- For Hurwitz-stable `A` and symmetric `B`, the continuous Lyapunov equation `A * X + X * Aᵀ = B`
admits a unique symmetric solution `X`. -/
theorem existsUnique_isSymm_continuousLyapunov {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hB : B.IsSymm) :
    ∃! X : Matrix n n ℝ, X.IsSymm ∧ A * X + X * Aᵀ = B := by
  refine ⟨(continuousLyapunovEquiv hA).symm B,
    ⟨isSymm_continuousLyapunovEquiv_symm hB hA, ?_⟩, ?_⟩
  · simpa only [continuousLyapunovEquiv_apply hA] using
      (continuousLyapunovEquiv hA).apply_symm_apply B
  · rintro X ⟨-, hX⟩
    exact (continuousLyapunovEquiv hA).eq_symm_apply.mpr
      (by rw [continuousLyapunovEquiv_apply hA]; exact hX)

/-- If `A` is Hurwitz stable, `A * X + X * Aᵀ = B`, and `-B` is positive semidefinite, then `X` is
positive semidefinite. -/
theorem posSemidef_of_continuousLyapunov_neg_posSemidef {A B X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hEq : A * X + X * Aᵀ = B) (hB : (-B).PosSemidef) :
    X.PosSemidef := by
  have hX : X = (continuousLyapunovEquiv hA).symm B :=
    (continuousLyapunovEquiv hA).eq_symm_apply.mpr
      (by rw [continuousLyapunovEquiv_apply hA]; exact hEq)
  rw [hX, continuousLyapunovEquiv_symm_apply, ← infiniteLyapunovIntegral_neg]
  exact posSemidef_infiniteLyapunovIntegral hB A

open scoped MatrixOrder in
/-- Loewner-order inverse positivity for the continuous Lyapunov equation: if `A` is Hurwitz
stable, `A * X + X * Aᵀ = B`, and `B ≤ 0`, then `0 ≤ X`. -/
theorem nonneg_of_continuousLyapunov_nonpos {A B X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hEq : A * X + X * Aᵀ = B) (hB : B ≤ 0) :
    0 ≤ X := by
  have hnegB : (-B).PosSemidef := by simpa only [zero_sub] using Matrix.le_iff.mp hB
  exact Matrix.nonneg_iff_posSemidef.mpr
    (posSemidef_of_continuousLyapunov_neg_posSemidef hA hEq hnegB)

end InfiniteLyapunovIntegral

end Papers.arxiv_2107_03847
