module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_11536.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Temporal Accuracy of the Explicit Generalized-$\alpha$ Method

This module formalizes the temporal accuracy analysis of the fourth-order ($k = 2$) explicit
generalized-$\alpha$ method (`Explicitrev4.tex`, Section 3.1, Theorem 1), establishing:

1. The $6 \times 6$ system matrices $A$ and $B$ and the upper-block triangular amplification
   matrix $G = A^{-1}B = \begin{bmatrix} \Lambda_1 & \Xi \\ 0 & \Lambda_2 \end{bmatrix}$ with
   explicit $3 \times 3$ diagonal blocks $\Lambda_1, \Lambda_2$ and characteristic polynomial
   factorization $\det(\mu I - G) = \det(\mu I - \Lambda_1)\det(\mu I - \Lambda_2)$.
2. The 3-step Cayley–Hamilton characteristic recurrence $G_0 y_{n+1} - G_1 y_n + G_2 y_{n-1} -
   G_3 y_{n-2} = 0$ and the exact $O(\tau^3)$ truncation residual cancellation on $\Lambda_1$
   (iff $\gamma_1 = \alpha_1 - \frac{1}{2}$, i.e., $\alpha_{f1} = 1$) and $\Lambda_2$ (iff
   $\gamma_2 = \alpha_2 + \frac{1}{2}$, i.e., $\alpha_{f2} = 0$).
3. Theorem 1: fourth-order local truncation error $O(\tau^5)$ for
   `fourthOrderStep` on $C^6$ solutions of `SemiDiscreteSystem` via Taylor's theorem, as well as
   coupled 2-block modal residual cancellation through the off-diagonal block $\Xi$.

## Main declarations

- `fourthOrderBlock1`, `fourthOrderBlock2`, `fourthOrderOffDiagXi`, `fourthOrderMatA`,
  `fourthOrderMatB`, `fourthOrderAmpMatrix`
- `fourthOrderMatA_det`, `fourthOrderMatA_isUnit`, `fourthOrderMatA_mul_ampMatrix`,
  `fourthOrderAmpMatrix_charpoly`, `fourthOrderAmpMatrix_det_sub_smul`
- `mat3Trace`, `mat3PrincipalMinorSum`, `charRecurrenceResidual`, `taylor4PointEval`
- `fourthOrderBlock1_charRecurrence_taylor`, `fourthOrderBlock1_charRecurrence_cancel_iff`,
  `fourthOrderBlock2_charRecurrence_taylor`, `fourthOrderBlock2_charRecurrence_cancel_iff`,
  `FourthOrderParams.isFourthOrder_at_one_zero`
- `exactFourthOrderState`, `fourthOrderDisplPred`, `fourthOrderVelPred`, `norm_sub_taylorSum_le`,
  `modalScaledState4`, `fourthOrderAmpMatrix_modal_truncation`, `fourthOrderInitState_eq_exact`,
  `fourthOrderStep_local_truncation_error`, `exists_not_fourthOrderStep_literal_order5`,
  `exists_fourthOrder_truncation_witness`, `fourthOrderModalScaledVec`,
  `fourthOrderStep_modal_matA_eq_matB`, `exists_not_fourthOrderBlock1_cancel_of_alphaF1_ne_one`

## Source correspondence

- `Explicitrev4.tex` (Eqs. (14)–(16)):
  `fourthOrderBlock1`, `fourthOrderBlock2`, `fourthOrderOffDiagXi`, `fourthOrderMatA`,
  `fourthOrderMatB`, `fourthOrderAmpMatrix`, `fourthOrderMatA_mul_ampMatrix`,
  `fourthOrderAmpMatrix_charpoly`, `fourthOrderAmpMatrix_det_sub_smul`,
  `fourthOrderModalScaledVec`, `fourthOrderStep_modal_matA_eq_matB`.
- `Explicitrev4.tex` (Eqs. (17)–(18)): `charRecurrenceResidual`,
  `taylor4PointEval`, `fourthOrderBlock1_charRecurrence_taylor`,
  `fourthOrderBlock2_charRecurrence_taylor`.
- `Explicitrev4.tex` (Theorem 1, Eq. (11), Eq. (19), Eq. (7)):
  `fourthOrderDisplPred`, `fourthOrderVelPred`, `fourthOrderAmpMatrix_modal_truncation`,
  `fourthOrderInitState_eq_exact`, `fourthOrderStep_local_truncation_error`,
  `exists_not_fourthOrderStep_literal_order5`, `exists_fourthOrder_truncation_witness`.

## Formalization Notes

1. In `Explicitrev4.tex`, Eq. (13) prints $\beta_1$ in row 2 of matrix $B$ where $\gamma_1$ appears
   in the corresponding row of $\Lambda_1$ (Eq. (16)); `fourthOrderMatB` uses the consistent
   $\gamma_1$ entries so that $A \cdot G = B$ holds identically.
2. In `Explicitrev4.tex` (Eq. (7), Theorem 1), evaluating the first-stage load
   literally at the unshifted state $\mathbf{F}(t + \alpha_{f1}\tau) = \mathbf{F}(t + \tau)$ without
   including the predictor stiffness/damping increments $-\mathbf{K}(\widetilde{U}_{n+1} - U_n) -
   \mathbf{C}(\widetilde{V}_{n+1} - V_n)$ (as in row 3 of $B$, Eq. (13)) reduces the single-step
   order to $O(\tau^3)$ when $\mathbf{K} \ne 0$ or $\mathbf{C} \ne 0$; this is witnessed by
   `exists_not_fourthOrderStep_literal_order5`, whereas `fourthOrderStep_local_truncation_error`
   establishes $O(\tau^5)$ displacement and velocity local truncation error using the discrete
   state Taylor predictors `fourthOrderDisplPred` and `fourthOrderVelPred`.
-/

@[expose] public section

namespace Papers.arxiv_2102_11536

open scoped Matrix

/-! ### 1. Amplification Matrix and Upper-Block Triangular Factorization -/

/-- First $3 \times 3$ diagonal amplification block $\Lambda_1$ for the fourth-order explicit
generalized-$\alpha$ method (Eq. (16)), parameterized by $(\alpha_1, \beta_1, \gamma_1)$
and $\Theta = \tau^2 \lambda$. -/
def fourthOrderBlock1 {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    Matrix (Fin 3) (Fin 3) R :=
  alpha1⁻¹ • !![alpha1 - beta1 * theta, alpha1 - beta1 * theta,
      (alpha1 - beta1 * (theta + 2)) / 2;
    -(gamma1 * theta), alpha1 - gamma1 * theta, alpha1 - gamma1 / 2 * (theta + 2);
    -theta, -theta, alpha1 - 1 - theta / 2]

/-- Definitional unfolding of `fourthOrderBlock1`. -/
theorem fourthOrderBlock1_def {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    fourthOrderBlock1 alpha1 beta1 gamma1 theta =
      alpha1⁻¹ • !![alpha1 - beta1 * theta, alpha1 - beta1 * theta,
          (alpha1 - beta1 * (theta + 2)) / 2;
        -(gamma1 * theta), alpha1 - gamma1 * theta, alpha1 - gamma1 / 2 * (theta + 2);
        -theta, -theta, alpha1 - 1 - theta / 2] :=
  rfl

/-- Second $3 \times 3$ diagonal amplification block $\Lambda_2$ for the fourth-order explicit
generalized-$\alpha$ method (Eq. (16)), parameterized by $(\alpha_2, \beta_2, \gamma_2)$
and $\Theta = \tau^2 \lambda$. -/
def fourthOrderBlock2 {R : Type*} [Field R] (alpha2 beta2 gamma2 theta : R) :
    Matrix (Fin 3) (Fin 3) R :=
  alpha2⁻¹ • !![alpha2 - beta2 * theta, alpha2, alpha2 / 2 - beta2;
    -(gamma2 * theta), alpha2, alpha2 - gamma2;
    -theta, 0, alpha2 - 1]

/-- Definitional unfolding of `fourthOrderBlock2`. -/
theorem fourthOrderBlock2_def {R : Type*} [Field R] (alpha2 beta2 gamma2 theta : R) :
    fourthOrderBlock2 alpha2 beta2 gamma2 theta =
      alpha2⁻¹ • !![alpha2 - beta2 * theta, alpha2, alpha2 / 2 - beta2;
        -(gamma2 * theta), alpha2, alpha2 - gamma2;
        -theta, 0, alpha2 - 1] :=
  rfl

/-- Upper off-diagonal $3 \times 3$ coupling block $\Xi = A_1^{-1} B_{12}$ in the $6 \times 6$
amplification matrix $G = \begin{bmatrix} \Lambda_1 & \Xi \\ 0 & \Lambda_2 \end{bmatrix}$
(Eq. (15)). -/
def fourthOrderOffDiagXi {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    Matrix (Fin 3) (Fin 3) R :=
  alpha1⁻¹ •
    !![alpha1 * (1 / 6 - beta1) + beta1 * (alpha1 - 1 - theta / 6),
        alpha1 * (1 / 24 - beta1 / 2) + beta1 * ((alpha1 - 1) / 2),
        alpha1 * (1 / 120 - beta1 / 6) + beta1 * ((alpha1 - 1) / 6);
      alpha1 * (1 / 2 - gamma1) + gamma1 * (alpha1 - 1 - theta / 6),
        alpha1 * (1 / 6 - gamma1 / 2) + gamma1 * ((alpha1 - 1) / 2),
        alpha1 * (1 / 24 - gamma1 / 6) + gamma1 * ((alpha1 - 1) / 6);
      alpha1 - 1 - theta / 6, (alpha1 - 1) / 2, (alpha1 - 1) / 6]

/-- Definitional unfolding of `fourthOrderOffDiagXi`. -/
theorem fourthOrderOffDiagXi_def {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    fourthOrderOffDiagXi alpha1 beta1 gamma1 theta =
      alpha1⁻¹ •
        !![alpha1 * (1 / 6 - beta1) + beta1 * (alpha1 - 1 - theta / 6),
            alpha1 * (1 / 24 - beta1 / 2) + beta1 * ((alpha1 - 1) / 2),
            alpha1 * (1 / 120 - beta1 / 6) + beta1 * ((alpha1 - 1) / 6);
          alpha1 * (1 / 2 - gamma1) + gamma1 * (alpha1 - 1 - theta / 6),
            alpha1 * (1 / 6 - gamma1 / 2) + gamma1 * ((alpha1 - 1) / 2),
            alpha1 * (1 / 24 - gamma1 / 6) + gamma1 * ((alpha1 - 1) / 6);
          alpha1 - 1 - theta / 6, (alpha1 - 1) / 2, (alpha1 - 1) / 6] :=
  rfl

/-- Left-hand $6 \times 6$ system matrix $A$ in $A \mathbf{U}_{n+1} = B \mathbf{U}_n +
\mathbf{F}_{n+\alpha_f}$. -/
def fourthOrderMatA {R : Type*} [CommRing R] (alpha1 alpha2 beta1 beta2 gamma1 gamma2 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, -beta1, 0, 0, 0;
     0, 1, -gamma1, 0, 0, 0;
     0, 0, alpha1, 0, 0, 0;
     0, 0, 0, 1, 0, -beta2;
     0, 0, 0, 0, 1, -gamma2;
     0, 0, 0, 0, 0, alpha2]

/-- Definitional unfolding of `fourthOrderMatA`. -/
theorem fourthOrderMatA_def {R : Type*} [CommRing R] (alpha1 alpha2 beta1 beta2 gamma1 gamma2 : R) :
    fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2 =
      !![1, 0, -beta1, 0, 0, 0;
         0, 1, -gamma1, 0, 0, 0;
         0, 0, alpha1, 0, 0, 0;
         0, 0, 0, 1, 0, -beta2;
         0, 0, 0, 0, 1, -gamma2;
         0, 0, 0, 0, 0, alpha2] :=
  rfl

/-- Right-hand $6 \times 6$ system matrix $B$ in $A \mathbf{U}_{n+1} = B \mathbf{U}_n +
\mathbf{F}_{n+\alpha_f}$. -/
def fourthOrderMatB {R : Type*} [Field R] (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![1, 1, 1 / 2 - beta1, 1 / 6 - beta1, 1 / 24 - beta1 / 2, 1 / 120 - beta1 / 6;
     0, 1, 1 - gamma1, 1 / 2 - gamma1, 1 / 6 - gamma1 / 2, 1 / 24 - gamma1 / 6;
     -theta, -theta, alpha1 - 1 - theta / 2, alpha1 - 1 - theta / 6,
       (alpha1 - 1) / 2, (alpha1 - 1) / 6;
     0, 0, 0, 1, 1, 1 / 2 - beta2;
     0, 0, 0, 0, 1, 1 - gamma2;
     0, 0, 0, -theta, 0, alpha2 - 1]

/-- Definitional unfolding of `fourthOrderMatB`. -/
theorem fourthOrderMatB_def {R : Type*} [Field R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    fourthOrderMatB alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta =
      !![1, 1, 1 / 2 - beta1, 1 / 6 - beta1, 1 / 24 - beta1 / 2, 1 / 120 - beta1 / 6;
         0, 1, 1 - gamma1, 1 / 2 - gamma1, 1 / 6 - gamma1 / 2, 1 / 24 - gamma1 / 6;
         -theta, -theta, alpha1 - 1 - theta / 2, alpha1 - 1 - theta / 6,
           (alpha1 - 1) / 2, (alpha1 - 1) / 6;
         0, 0, 0, 1, 1, 1 / 2 - beta2;
         0, 0, 0, 0, 1, 1 - gamma2;
         0, 0, 0, -theta, 0, alpha2 - 1] :=
  rfl

/-- Upper-block triangular $6 \times 6$ amplification matrix
$G = \begin{bmatrix} \Lambda_1 & \Xi \\ 0 & \Lambda_2 \end{bmatrix}$ (Eqs. (14)–(15)). -/
def fourthOrderAmpMatrix {R : Type*} [Field R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (fourthOrderBlock1 alpha1 beta1 gamma1 theta)
      (fourthOrderOffDiagXi alpha1 beta1 gamma1 theta) 0
      (fourthOrderBlock2 alpha2 beta2 gamma2 theta))

/-- Definitional unfolding of `fourthOrderAmpMatrix`. -/
theorem fourthOrderAmpMatrix_def {R : Type*} [Field R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (fourthOrderBlock1 alpha1 beta1 gamma1 theta)
          (fourthOrderOffDiagXi alpha1 beta1 gamma1 theta) 0
          (fourthOrderBlock2 alpha2 beta2 gamma2 theta)) :=
  rfl

/-- Determinant of the $6 \times 6$ system matrix $A$: $\det(A) = \alpha_1 \alpha_2$. -/
theorem fourthOrderMatA_det {R : Type*} [CommRing R] (alpha1 alpha2 beta1 beta2 gamma1 gamma2 : R) :
    (fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2).det = alpha1 * alpha2 := by
  have htri : (fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fourthOrderMatA_def]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_six]
  simp [fourthOrderMatA_def]

/-- Invertibility of $A$ whenever $\alpha_1 \ne 0$ and $\alpha_2 \ne 0$. -/
theorem fourthOrderMatA_isUnit {R : Type*} [Field R] {alpha1 alpha2 : R}
    (ha1 : alpha1 ≠ 0) (ha2 : alpha2 ≠ 0) (beta1 beta2 gamma1 gamma2 : R) :
    IsUnit (fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2) := by
  rw [Matrix.isUnit_iff_isUnit_det, fourthOrderMatA_det]
  exact (mul_ne_zero ha1 ha2).isUnit

/-- Helper: top-left $3 \times 3$ block identity $A_1 \Lambda_1 = B_{11}$. -/
private lemma blockA1_mul_block1 {R : Type*} [Field R] [CharZero R] {alpha1 : R} (ha1 : alpha1 ≠ 0)
    (beta1 gamma1 theta : R) :
    !![(1 : R), 0, -beta1; 0, 1, -gamma1; 0, 0, alpha1] *
        fourthOrderBlock1 alpha1 beta1 gamma1 theta =
      !![1, 1, 1 / 2 - beta1;
         0, 1, 1 - gamma1;
         -theta, -theta, alpha1 - 1 - theta / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourthOrderBlock1_def] <;>
    field_simp [ha1] <;> ring

/-- Helper: top-right $3 \times 3$ block identity $A_1 \Xi = B_{12}$. -/
private lemma blockA1_mul_xi {R : Type*} [Field R] [CharZero R] {alpha1 : R} (ha1 : alpha1 ≠ 0)
    (beta1 gamma1 theta : R) :
    !![(1 : R), 0, -beta1; 0, 1, -gamma1; 0, 0, alpha1] *
        fourthOrderOffDiagXi alpha1 beta1 gamma1 theta =
      !![1 / 6 - beta1, 1 / 24 - beta1 / 2, 1 / 120 - beta1 / 6;
         1 / 2 - gamma1, 1 / 6 - gamma1 / 2, 1 / 24 - gamma1 / 6;
         alpha1 - 1 - theta / 6, (alpha1 - 1) / 2, (alpha1 - 1) / 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourthOrderOffDiagXi_def] <;>
    field_simp [ha1] <;> ring

/-- Helper: bottom-right $3 \times 3$ block identity $A_2 \Lambda_2 = B_{22}$. -/
private lemma blockA2_mul_block2 {R : Type*} [Field R] [CharZero R] {alpha2 : R} (ha2 : alpha2 ≠ 0)
    (beta2 gamma2 theta : R) :
    !![(1 : R), 0, -beta2; 0, 1, -gamma2; 0, 0, alpha2] *
        fourthOrderBlock2 alpha2 beta2 gamma2 theta =
      !![1, 1, 1 / 2 - beta2;
         0, 1, 1 - gamma2;
         -theta, 0, alpha2 - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourthOrderBlock2_def] <;>
    field_simp [ha2] <;> ring

/-- Helper: reindexing commutes with square matrix multiplication. -/
private lemma reindex_mul_self {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring R]
    (e : m ≃ n) (A B : Matrix m m R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

/-- Exact matrix factorization $A \cdot G = B$ (Eq. (14)) when $\alpha_1 \ne 0$ and
$\alpha_2 \ne 0$. -/
theorem fourthOrderMatA_mul_ampMatrix {R : Type*} [Field R] [CharZero R] {alpha1 alpha2 : R}
    (ha1 : alpha1 ≠ 0) (ha2 : alpha2 ≠ 0) (beta1 beta2 gamma1 gamma2 theta : R) :
    fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2 *
        fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta =
      fourthOrderMatB alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta := by
  let A1 : Matrix (Fin 3) (Fin 3) R := !![1, 0, -beta1; 0, 1, -gamma1; 0, 0, alpha1]
  let A2 : Matrix (Fin 3) (Fin 3) R := !![1, 0, -beta2; 0, 1, -gamma2; 0, 0, alpha2]
  let B11 : Matrix (Fin 3) (Fin 3) R :=
    !![1, 1, 1 / 2 - beta1; 0, 1, 1 - gamma1; -theta, -theta, alpha1 - 1 - theta / 2]
  let B12 : Matrix (Fin 3) (Fin 3) R :=
    !![1 / 6 - beta1, 1 / 24 - beta1 / 2, 1 / 120 - beta1 / 6;
       1 / 2 - gamma1, 1 / 6 - gamma1 / 2, 1 / 24 - gamma1 / 6;
       alpha1 - 1 - theta / 6, (alpha1 - 1) / 2, (alpha1 - 1) / 6]
  let B22 : Matrix (Fin 3) (Fin 3) R :=
    !![1, 1, 1 / 2 - beta2; 0, 1, 1 - gamma2; -theta, 0, alpha2 - 1]
  have hA : fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A1 0 0 A2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : fourthOrderMatB alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B11 B12 0 B22) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA, hB, fourthOrderAmpMatrix_def, reindex_mul_self, Matrix.fromBlocks_multiply]
  dsimp only [A1, A2, B11, B12, B22]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    blockA1_mul_block1 ha1, blockA1_mul_xi ha1, blockA2_mul_block2 ha2]

/-- Characteristic polynomial of the upper-block triangular amplification matrix $G$ factors as the
product of the characteristic polynomials of $\Lambda_1$ and $\Lambda_2$. -/
theorem fourthOrderAmpMatrix_charpoly {R : Type*} [Field R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    (fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta).charpoly =
      (fourthOrderBlock1 alpha1 beta1 gamma1 theta).charpoly *
        (fourthOrderBlock2 alpha2 beta2 gamma2 theta).charpoly := by
  rw [fourthOrderAmpMatrix_def, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Characteristic determinant identity
$\det(\mu I - G) = \det(\mu I - \Lambda_1)\det(\mu I - \Lambda_2)$. -/
theorem fourthOrderAmpMatrix_det_sub_smul {R : Type*} [Field R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta mu : R) :
    Matrix.det (mu • 1 - fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta) =
      Matrix.det (mu • 1 - fourthOrderBlock1 alpha1 beta1 gamma1 theta) *
        Matrix.det (mu • 1 - fourthOrderBlock2 alpha2 beta2 gamma2 theta) := by
  have h1 := congrArg (Polynomial.eval mu)
    (fourthOrderAmpMatrix_charpoly alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta)
  simpa [Polynomial.eval_mul, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] using h1

/-! ### 2. Characteristic Recurrence and Taylor Truncation Cancellation -/

/-- Trace invariant $G_1 = \mathrm{tr}(M)$ of a $3 \times 3$ matrix. -/
def mat3Trace {R : Type*} [AddCommMonoid R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 + M 1 1 + M 2 2

/-- Sum of principal $2 \times 2$ minors $G_2$ of a $3 \times 3$ matrix. -/
def mat3PrincipalMinorSum {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)

/-- Cayley–Hamilton 3-step characteristic recurrence residual
$G_0 y_{n+1} - G_1 y_n + G_2 y_{n-1} - G_3 y_{n-2}$ (Eq. (17)). -/
def charRecurrenceResidual {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (y_next y_curr y_prev y_prev2 : R) : R :=
  y_next - mat3Trace M * y_curr + mat3PrincipalMinorSum M * y_prev - Matrix.det M * y_prev2

/-- Definitional unfolding of `charRecurrenceResidual`. -/
theorem charRecurrenceResidual_def {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (y_next y_curr y_prev y_prev2 : R) :
    charRecurrenceResidual M y_next y_curr y_prev y_prev2 =
      y_next - mat3Trace M * y_curr + mat3PrincipalMinorSum M * y_prev - Matrix.det M * y_prev2 :=
  rfl

/-- Closed-form characteristic polynomial invariants $(G_1, G_2, G_3)$ of $\Lambda_1$. -/
theorem fourthOrderBlock1_invariants {R : Type*} [Field R] [CharZero R] {alpha1 : R}
    (ha1 : alpha1 ≠ 0) (beta1 gamma1 theta : R) :
    mat3Trace (fourthOrderBlock1 alpha1 beta1 gamma1 theta) =
      3 - 1 / alpha1 - (beta1 + gamma1 + 1 / 2) * theta / alpha1 ∧
    mat3PrincipalMinorSum (fourthOrderBlock1 alpha1 beta1 gamma1 theta) =
      3 - 2 / alpha1 + (1 / 2 - 2 * beta1 - gamma1) * theta / alpha1 ∧
    Matrix.det (fourthOrderBlock1 alpha1 beta1 gamma1 theta) =
      1 - 1 / alpha1 - beta1 * theta / alpha1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mat3Trace, fourthOrderBlock1_def]
    field_simp [ha1]; ring
  · simp [mat3PrincipalMinorSum, fourthOrderBlock1_def]
    field_simp [ha1]; ring
  · rw [Matrix.det_fin_three]
    simp [fourthOrderBlock1_def]
    field_simp [ha1]; ring

/-- Closed-form characteristic polynomial invariants $(G_1, G_2, G_3)$ of $\Lambda_2$. -/
theorem fourthOrderBlock2_invariants {R : Type*} [Field R] [CharZero R] {alpha2 : R}
    (ha2 : alpha2 ≠ 0) (beta2 gamma2 theta : R) :
    mat3Trace (fourthOrderBlock2 alpha2 beta2 gamma2 theta) =
      3 - 1 / alpha2 - beta2 * theta / alpha2 ∧
    mat3PrincipalMinorSum (fourthOrderBlock2 alpha2 beta2 gamma2 theta) =
      3 - 2 / alpha2 + (2 * gamma2 - 4 * beta2 + 1) * theta / (2 * alpha2) ∧
    Matrix.det (fourthOrderBlock2 alpha2 beta2 gamma2 theta) =
      1 - 1 / alpha2 + (gamma2 - beta2 - 1 / 2) * theta / alpha2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mat3Trace, fourthOrderBlock2_def]
    field_simp [ha2]; ring
  · simp [mat3PrincipalMinorSum, fourthOrderBlock2_def]
    field_simp [ha2]; ring
  · rw [Matrix.det_fin_three]
    simp [fourthOrderBlock2_def]
    field_simp [ha2]; ring

/-- Four-point truncated Taylor series evaluation $(y_{n+1}, y_n, y_{n-1}, y_{n-2})$ around $t_n$
up to $O(\tau^3)$ (Eq. (18)). -/
def taylor4PointEval {R : Type*} [Field R] (y y1 y2 y3 tau : R) : R × R × R × R :=
  (y + tau * y1 + tau ^ 2 / 2 * y2 + tau ^ 3 / 6 * y3,
   y,
   y - tau * y1 + tau ^ 2 / 2 * y2 - tau ^ 3 / 6 * y3,
   y - 2 * tau * y1 + 2 * tau ^ 2 * y2 - 4 * tau ^ 3 / 3 * y3)

/-- Exact $O(\tau^3)$ characteristic recurrence expansion for $\Lambda_1$ on a modal trajectory
satisfying $\ddot{y} = -\lambda y$, $\dddot{y} = -\lambda \dot{y}$ ($\Theta = \tau^2 \lambda$):
the $O(1), O(\tau), O(\tau^2)$ terms cancel identically, leaving
$\frac{\gamma_1 - (\alpha_1 - 1/2)}{\alpha_1} \tau^3 \lambda \dot{y}$. -/
theorem fourthOrderBlock1_charRecurrence_taylor {R : Type*} [Field R] [CharZero R] {alpha1 : R}
    (ha1 : alpha1 ≠ 0) (beta1 gamma1 lambda tau y y1 : R) :
    let pts := taylor4PointEval y y1 (-(lambda * y)) (-(lambda * y1)) tau
    charRecurrenceResidual (fourthOrderBlock1 alpha1 beta1 gamma1 (tau ^ 2 * lambda))
        pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
      ((gamma1 - (alpha1 - 1 / 2)) / alpha1) * tau ^ 3 * lambda * y1 +
        ((2 * gamma1 - 4 * beta1 - 1) / (4 * alpha1)) * tau ^ 4 * lambda ^ 2 * y +
        ((12 * beta1 - 2 * gamma1 + 1) / (12 * alpha1)) * tau ^ 5 * lambda ^ 2 * y1 := by
  obtain ⟨htr, hpm, hdet⟩ := fourthOrderBlock1_invariants ha1 beta1 gamma1 (tau ^ 2 * lambda)
  dsimp only [taylor4PointEval]
  rw [charRecurrenceResidual_def, htr, hpm, hdet]
  field_simp [ha1]; ring

/-- Necessary and sufficient condition for $O(\tau^3)$ truncation error cancellation on $\Lambda_1$:
the $O(\tau^3)$ coefficient in `fourthOrderBlock1_charRecurrence_taylor` vanishes iff
$\gamma_1 = \alpha_1 - \frac{1}{2}$ (i.e., $\gamma_1 = \frac{1}{2} - \alpha_{f1} + \alpha_1$ at
$\alpha_{f1} = 1$). -/
theorem fourthOrderBlock1_charRecurrence_cancel_iff {R : Type*} [Field R]
    {alpha1 tau lambda y1 : R} (ha1 : alpha1 ≠ 0) (htau : tau ≠ 0) (hlam : lambda ≠ 0)
    (hy1 : y1 ≠ 0) (gamma1 : R) :
    ((gamma1 - (alpha1 - 1 / 2)) / alpha1) * tau ^ 3 * lambda * y1 = 0 ↔
      gamma1 = alpha1 - 1 / 2 := by
  have hne : tau ^ 3 * (lambda * y1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 htau) (mul_ne_zero hlam hy1)
  rw [mul_assoc, mul_assoc, mul_eq_zero, or_iff_left hne, div_eq_zero_iff, or_iff_left ha1,
    sub_eq_zero]

/-- Exact characteristic recurrence expansion for $\Lambda_2$ on a 4-point Taylor expansion of a
modal trajectory satisfying $\ddot{y} = -\lambda y$, $\dddot{y} = -\lambda \dot{y}$
($\Theta = \tau^2 \lambda$): the $O(1), O(\tau), O(\tau^2)$ terms cancel identically, and the
$O(\tau^3)$ coefficient is $\frac{\gamma_2 - (\alpha_2 + 1/2)}{\alpha_2} \tau^3 \lambda \dot{y}$,
leaving only $O(\tau^4)$ truncation terms when $\gamma_2 = \alpha_2 + \frac{1}{2}$. -/
theorem fourthOrderBlock2_charRecurrence_taylor {R : Type*} [Field R] [CharZero R] {alpha2 : R}
    (ha2 : alpha2 ≠ 0) (beta2 gamma2 lambda tau y y1 : R) :
    let pts := taylor4PointEval y y1 (-(lambda * y)) (-(lambda * y1)) tau
    charRecurrenceResidual (fourthOrderBlock2 alpha2 beta2 gamma2 (tau ^ 2 * lambda))
        pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
      ((gamma2 - (alpha2 + 1 / 2)) / alpha2) * tau ^ 3 * lambda * y1 +
        ((6 * gamma2 - 4 * beta2 - 5) / (4 * alpha2)) * tau ^ 4 * lambda ^ 2 * y +
        ((12 * beta2 - 14 * gamma2 + 9) / (12 * alpha2)) * tau ^ 5 * lambda ^ 2 * y1 := by
  obtain ⟨htr, hpm, hdet⟩ := fourthOrderBlock2_invariants ha2 beta2 gamma2 (tau ^ 2 * lambda)
  dsimp only [taylor4PointEval]
  rw [charRecurrenceResidual_def, htr, hpm, hdet]
  field_simp [ha2]; ring

/-- Necessary and sufficient condition for $O(\tau^3)$ truncation error cancellation on $\Lambda_2$:
the $O(\tau^3)$ coefficient in `fourthOrderBlock2_charRecurrence_taylor` vanishes iff
$\gamma_2 = \alpha_2 + \frac{1}{2}$ (i.e., $\gamma_2 = \frac{1}{2} - \alpha_{f2} + \alpha_2$ at
$\alpha_{f2} = 0$). -/
theorem fourthOrderBlock2_charRecurrence_cancel_iff {R : Type*} [Field R]
    {alpha2 tau lambda y1 : R} (ha2 : alpha2 ≠ 0) (htau : tau ≠ 0) (hlam : lambda ≠ 0)
    (hy1 : y1 ≠ 0) (gamma2 : R) :
    ((gamma2 - (alpha2 + 1 / 2)) / alpha2) * tau ^ 3 * lambda * y1 = 0 ↔
      gamma2 = alpha2 + 1 / 2 := by
  have hne : tau ^ 3 * (lambda * y1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 htau) (mul_ne_zero hlam hy1)
  rw [mul_assoc, mul_assoc, mul_eq_zero, or_iff_left hne, div_eq_zero_iff, or_iff_left ha2,
    sub_eq_zero]

/-- Specialization of `FourthOrderParams.IsFourthOrder` at $(\alpha_{f1}, \alpha_{f2}) = (1, 0)$
recovers $\gamma_1 = \alpha_1 - \frac{1}{2}$ and $\gamma_2 = \alpha_2 + \frac{1}{2}$. -/
theorem FourthOrderParams.isFourthOrder_at_one_zero {R : Type*} [Field R] [CharZero R]
    {p : FourthOrderParams R} (hf1 : p.alphaF1 = 1) (hf2 : p.alphaF2 = 0) :
    p.IsFourthOrder ↔ p.gamma1 = p.alpha1 - 1 / 2 ∧ p.gamma2 = p.alpha2 + 1 / 2 := by
  rw [FourthOrderParams.isFourthOrder_iff, hf1, hf2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-! ### 3. Theorem 1: Fourth-Order Temporal Local Truncation Error -/

/-- Exact continuous state snapshot
$(U(t), \dot{U}(t), U^{(2)}(t), U^{(3)}(t), U^{(4)}(t), U^{(5)}(t))$ for the fourth-order
scheme. -/
noncomputable def exactFourthOrderState {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ)
    (t : ℝ) : FourthOrderState ι ℝ where
  u := U t
  v := iteratedDeriv 1 U t
  a := iteratedDeriv 2 U t
  l1 := iteratedDeriv 3 U t
  l2 := iteratedDeriv 4 U t
  l3 := iteratedDeriv 5 U t

@[simp] lemma exactFourthOrderState_u {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).u = U t := rfl

@[simp] lemma exactFourthOrderState_v {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).v = iteratedDeriv 1 U t := rfl

@[simp] lemma exactFourthOrderState_a {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).a = iteratedDeriv 2 U t := rfl

@[simp] lemma exactFourthOrderState_l1 {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).l1 = iteratedDeriv 3 U t := rfl

@[simp] lemma exactFourthOrderState_l2 {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).l2 = iteratedDeriv 4 U t := rfl

@[simp] lemma exactFourthOrderState_l3 {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactFourthOrderState U t).l3 = iteratedDeriv 5 U t := rfl

/-- Discrete fifth-order state Taylor displacement predictor
$\widetilde{U}_{n+1} = U_n + \tau V_n + \frac{\tau^2}{2} A_n + \frac{\tau^3}{6}\mathcal{L}^1(A_n) +
\frac{\tau^4}{24}\mathcal{L}^2(A_n) + \frac{\tau^5}{120}\mathcal{L}^3(A_n)$
computed solely from `tau` and `st : FourthOrderState ι R`. -/
def fourthOrderDisplPred {ι R : Type*} [Field R] (tau : R) (st : FourthOrderState ι R) : ι → R :=
  st.u + tau • st.v + (tau ^ 2 / 2) • st.a + (tau ^ 3 / 6) • st.l1 +
    (tau ^ 4 / 24) • st.l2 + (tau ^ 5 / 120) • st.l3

/-- Definitional unfolding of `fourthOrderDisplPred`. -/
theorem fourthOrderDisplPred_def {ι R : Type*} [Field R] (tau : R)
    (st : FourthOrderState ι R) :
    fourthOrderDisplPred tau st =
      st.u + tau • st.v + (tau ^ 2 / 2) • st.a + (tau ^ 3 / 6) • st.l1 +
        (tau ^ 4 / 24) • st.l2 + (tau ^ 5 / 120) • st.l3 :=
  rfl

/-- Discrete fourth-order state Taylor velocity predictor
$\widetilde{V}_{n+1} = V_n + \tau A_n + \frac{\tau^2}{2}\mathcal{L}^1(A_n) +
\frac{\tau^3}{6}\mathcal{L}^2(A_n) + \frac{\tau^4}{24}\mathcal{L}^3(A_n)$
computed solely from `tau` and `st : FourthOrderState ι R`. -/
def fourthOrderVelPred {ι R : Type*} [Field R] (tau : R) (st : FourthOrderState ι R) : ι → R :=
  st.v + tau • st.a + (tau ^ 2 / 2) • st.l1 + (tau ^ 3 / 6) • st.l2 + (tau ^ 4 / 24) • st.l3

/-- Definitional unfolding of `fourthOrderVelPred`. -/
theorem fourthOrderVelPred_def {ι R : Type*} [Field R] (tau : R)
    (st : FourthOrderState ι R) :
    fourthOrderVelPred tau st =
      st.v + tau • st.a + (tau ^ 2 / 2) • st.l1 + (tau ^ 3 / 6) • st.l2 + (tau ^ 4 / 24) • st.l3 :=
  rfl

/-- Helper: right-sided Taylor remainder bound on `[t, t + tau0]` in terms of `iteratedDeriv`. -/
private lemma norm_sub_taylorSum_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : ℝ → E} (hU : ContDiff ℝ (n + 1) U) (t : ℝ) {tau0 : ℝ} (htau0 : 0 < tau0) :
    ∃ C ≥ 0, ∀ tau : ℝ, 0 ≤ tau → tau ≤ tau0 →
      ‖U (t + tau) -
          ∑ r ∈ Finset.range (n + 1), (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t‖ ≤
        C * tau ^ (n + 1) := by
  have hab : t < t + tau0 := by linarith
  obtain ⟨C, hC⟩ :=
    exists_taylor_mean_remainder_bound (hU.contDiffOn (s := Set.Icc t (t + tau0)))
  refine ⟨max C 0, le_max_right _ _, fun tau h0 h1 ↦ ?_⟩
  have hx : t + tau ∈ Set.Icc t (t + tau0) := ⟨by linarith, by linarith⟩
  have htw : taylorWithinEval U n (Set.Icc t (t + tau0)) t (t + tau) =
      ∑ r ∈ Finset.range (n + 1), (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcont : ContDiffAt ℝ r U t :=
      (hU.of_le (by exact_mod_cast (Nat.lt_succ_of_le hrn).le)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcont
      (Set.left_mem_Icc.2 hab.le), add_sub_cancel_left, div_eq_inv_mul]
  calc ‖U (t + tau) -
          ∑ r ∈ Finset.range (n + 1), (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t‖
      = ‖U (t + tau) - taylorWithinEval U n (Set.Icc t (t + tau0)) t (t + tau)‖ := by rw [htw]
    _ ≤ C * (t + tau - t) ^ (n + 1) := hC (t + tau) hx
    _ = C * tau ^ (n + 1) := by ring
    _ ≤ max C 0 * tau ^ (n + 1) := by gcongr; exact le_max_left _ _

/-- Helper:
`iteratedDeriv r (fun s ↦ U (2 * t - s)) x = (-1 : ℝ) ^ r • iteratedDeriv r U (2 * t - x)`. -/
private lemma iteratedDeriv_reflect_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → E) (t : ℝ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun s ↦ U (2 * t - s)) x = ((-1 : ℝ) ^ r) • iteratedDeriv r U (2 * t - x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun s ↦ U (2 * t - s)) =
        ((-1 : ℝ) ^ r) • (fun y ↦ iteratedDeriv r U (2 * t - y)) := by
      ext y; simp [ih y]
    rw [hfun, deriv_const_smul_field]
    have h1 : HasDerivAt (fun y ↦ 2 * t - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (2 * t)
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv r U) (2 * t - x)
    · have hc : deriv (fun y ↦ iteratedDeriv r U (2 * t - y)) x =
          (-1 : ℝ) • deriv (iteratedDeriv r U) (2 * t - x) :=
        (HasDerivAt.scomp x hd.hasDerivAt h1).deriv
      rw [hc, ← smul_assoc, smul_eq_mul, ← pow_succ]
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ iteratedDeriv r U (2 * t - y)) x := by
        intro hcomp
        have h2 : HasDerivAt (fun y ↦ 2 * t - y) (-1) (2 * t - x) := by
          simpa using (hasDerivAt_id (2 * t - x)).const_sub (2 * t)
        have hcomp' : DifferentiableAt ℝ (fun y ↦ iteratedDeriv r U (2 * t - y))
            (2 * t - (2 * t - x)) := by
          simpa using hcomp
        have h3 := hcomp'.comp (2 * t - x) h2.differentiableAt
        have heq : ((fun y ↦ iteratedDeriv r U (2 * t - y)) ∘ fun y ↦ 2 * t - y) =
            iteratedDeriv r U := by
          ext y; simp [Function.comp_apply]
        rw [heq] at h3
        exact hd h3
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd,
        smul_zero, smul_zero]

/-- Two-sided Taylor remainder bound for a $C^{n+1}$ curve $U : \mathbb{R} \to E$: for every
$t \in \mathbb{R}$ and $\tau_0 > 0$, there exists $C \ge 0$ such that
$\|U(t + \tau) - \sum_{r=0}^n \frac{\tau^r}{r!} U^{(r)}(t)\| \le C |\tau|^{n+1}$ whenever
$|\tau| \le \tau_0$. -/
theorem norm_sub_taylorSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : ℝ → E} (hU : ContDiff ℝ (n + 1) U) (t : ℝ) {tau0 : ℝ} (htau0 : 0 < tau0) :
    ∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖U (t + tau) -
          ∑ r ∈ Finset.range (n + 1), (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t‖ ≤
        C * |tau| ^ (n + 1) := by
  obtain ⟨Cr, hCr0, hCr⟩ := norm_sub_taylorSum_right hU t htau0
  have href : ContDiff ℝ (n + 1) (fun s : ℝ ↦ 2 * t - s) := contDiff_const.sub contDiff_id
  have hUref : ContDiff ℝ (n + 1) (fun s ↦ U (2 * t - s)) := hU.comp href
  obtain ⟨Cl, hCl0, hCl⟩ := norm_sub_taylorSum_right hUref t htau0
  refine ⟨max Cr Cl, le_trans hCr0 (le_max_left _ _), fun tau htau ↦ ?_⟩
  rcases le_or_gt 0 tau with hpos | hneg
  · rw [abs_of_nonneg hpos] at htau ⊢
    exact (hCr tau hpos htau).trans (by gcongr; exact le_max_left _ _)
  · have hpos' : 0 ≤ -tau := by linarith
    have htau' : -tau ≤ tau0 := by rwa [abs_of_neg hneg] at htau
    rw [abs_of_neg hneg]
    have hsum : ∑ r ∈ Finset.range (n + 1),
          ((-tau) ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (fun s ↦ U (2 * t - s)) t =
        ∑ r ∈ Finset.range (n + 1), (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_reflect_all, show 2 * t - t = t by ring, smul_smul]
      congr 1
      have hneg1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← mul_pow]
        norm_num
      rw [neg_pow, div_mul_eq_mul_div, mul_right_comm ((-1 : ℝ) ^ r), hneg1, one_mul]
    have hpt : 2 * t - (t + -tau) = t + tau := by ring
    have hbound := hCl (-tau) hpos' htau'
    rw [hpt, hsum] at hbound
    exact hbound.trans (by gcongr; exact le_max_right _ _)

/-- Exact scaled modal state vector
$\mathbf{U}_{\mathrm{ex}}(t) = [y(t), \tau \dot{y}(t), \tau^2 \ddot{y}(t),
\tau^3 y^{(3)}(t), \tau^4 y^{(4)}(t), \tau^5 y^{(5)}(t)]^T$. -/
noncomputable def modalScaledState4 (y : ℝ → ℝ) (t tau : ℝ) : Fin 6 → ℝ :=
  ![y t, tau * iteratedDeriv 1 y t, tau ^ 2 * iteratedDeriv 2 y t,
    tau ^ 3 * iteratedDeriv 3 y t, tau ^ 4 * iteratedDeriv 4 y t,
    tau ^ 5 * iteratedDeriv 5 y t]

/-- Helper: higher derivatives of a modal solution $\ddot{y} + \lambda y = 0$. -/
private lemma modal_iteratedDeriv_eq {y : ℝ → ℝ} {lambda : ℝ}
    (hy : ContDiff ℝ 6 y) (hode : ∀ s : ℝ, iteratedDeriv 2 y s + lambda * y s = 0) (t : ℝ) :
    iteratedDeriv 2 y t = -lambda * y t ∧
    iteratedDeriv 3 y t = -lambda * iteratedDeriv 1 y t ∧
    iteratedDeriv 4 y t = lambda ^ 2 * y t ∧
    iteratedDeriv 5 y t = lambda ^ 2 * iteratedDeriv 1 y t := by
  have h2 : iteratedDeriv 2 y = fun s ↦ (-lambda) * y s := by
    ext s; linarith [hode s]
  have hd1 : Differentiable ℝ y := hy.differentiable_iteratedDeriv 0 (by norm_num)
  have hd2 : Differentiable ℝ (iteratedDeriv 1 y) := hy.differentiable_iteratedDeriv 1 (by norm_num)
  have h3 : iteratedDeriv 3 y = fun s ↦ (-lambda) * iteratedDeriv 1 y s := by
    ext s
    rw [iteratedDeriv_succ, h2, deriv_const_mul _ hd1.differentiableAt, iteratedDeriv_one]
  have h4 : iteratedDeriv 4 y = fun s ↦ lambda ^ 2 * y s := by
    ext s
    rw [iteratedDeriv_succ, h3, deriv_const_mul _ hd2.differentiableAt,
      ← iteratedDeriv_succ, show (1 : ℕ) + 1 = 2 from rfl, h2]
    ring
  have h5 : iteratedDeriv 5 y = fun s ↦ lambda ^ 2 * iteratedDeriv 1 y s := by
    ext s
    rw [iteratedDeriv_succ, h4, deriv_const_mul _ hd1.differentiableAt, iteratedDeriv_one]
  exact ⟨congrFun h2 t, congrFun h3 t, congrFun h4 t, congrFun h5 t⟩

/-- **Coupled 2-block modal residual cancellation (Eq. (19))**: for any $C^6$ solution $y$
of $\ddot{y} + \lambda y = 0$ ($\Theta = \tau^2 \lambda$), propagating $\mathbf{U}_{\mathrm{ex}}(t)$
by the coupled $6 \times 6$ amplification matrix $G = \begin{bmatrix} \Lambda_1 & \Xi \\ 0 &
\Lambda_2 \end{bmatrix}$ eliminates all terms through $O(\tau^5)$ in displacement $U_{n+1}$,
yielding $\|(G \mathbf{U}_{\mathrm{ex}}(t))_0 - y(t + \tau)\| \le C |\tau|^5$. -/
theorem fourthOrderAmpMatrix_modal_truncation {y : ℝ → ℝ} {lambda alpha1 alpha2 : ℝ}
    (hy : ContDiff ℝ 6 y) (hode : ∀ s : ℝ, iteratedDeriv 2 y s + lambda * y s = 0)
    (ha1 : alpha1 ≠ 0) (beta1 beta2 gamma1 gamma2 t : ℝ)
    {tau0 : ℝ} (htau0 : 0 < tau0) :
    ∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖(fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 (tau ^ 2 * lambda) *ᵥ
            modalScaledState4 y t tau) 0 - y (t + tau)‖ ≤
        C * |tau| ^ 5 := by
  obtain ⟨C5, hC5_nonneg, hC5⟩ := norm_sub_taylorSum_le (n := 5) hy t htau0
  obtain ⟨hd2, hd3, hd4, hd5⟩ := modal_iteratedDeriv_eq hy hode t
  refine ⟨C5 * tau0, mul_nonneg hC5_nonneg htau0.le, fun tau htau ↦ ?_⟩
  have hrow0 :
      (fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 (tau ^ 2 * lambda) *ᵥ
        modalScaledState4 y t tau) 0 =
      ∑ r ∈ Finset.range 6, (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r y t := by
    have hs0 : finSumFinEquiv.symm (0 : Fin (3 + 3)) = Sum.inl 0 :=
      finSumFinEquiv.injective (by decide)
    have hs1 : finSumFinEquiv.symm (1 : Fin (3 + 3)) = Sum.inl 1 :=
      finSumFinEquiv.injective (by decide)
    have hs2 : finSumFinEquiv.symm (2 : Fin (3 + 3)) = Sum.inl 2 :=
      finSumFinEquiv.injective (by decide)
    have hs3 : finSumFinEquiv.symm (3 : Fin (3 + 3)) = Sum.inr 0 :=
      finSumFinEquiv.injective (by decide)
    have hs4 : finSumFinEquiv.symm (4 : Fin (3 + 3)) = Sum.inr 1 :=
      finSumFinEquiv.injective (by decide)
    have hs5 : finSumFinEquiv.symm (5 : Fin (3 + 3)) = Sum.inr 2 :=
      finSumFinEquiv.injective (by decide)
    have hm0 : modalScaledState4 y t tau 0 = y t := rfl
    have hm1 : modalScaledState4 y t tau 1 = tau * iteratedDeriv 1 y t := rfl
    have hm2 : modalScaledState4 y t tau 2 = tau ^ 2 * iteratedDeriv 2 y t := rfl
    have hm3 : modalScaledState4 y t tau 3 = tau ^ 3 * iteratedDeriv 3 y t := rfl
    have hm4 : modalScaledState4 y t tau 4 = tau ^ 4 * iteratedDeriv 4 y t := rfl
    have hm5 : modalScaledState4 y t tau 5 = tau ^ 5 * iteratedDeriv 5 y t := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      smul_eq_mul, hm0, hm1, hm2, hm3, hm4, hm5, fourthOrderAmpMatrix_def,
      fourthOrderBlock1_def, fourthOrderOffDiagXi_def, fourthOrderBlock2_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.reindex_apply,
      Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4, hs5,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, zero_add]
    rw [hd2, hd3, hd4, hd5]
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    field_simp [ha1]; ring
  rw [hrow0, norm_sub_rev]
  have h6 : |tau| ^ 6 = |tau| * |tau| ^ 5 := by ring
  calc ‖y (t + tau) -
          ∑ r ∈ Finset.range 6, (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r y t‖
      ≤ C5 * |tau| ^ 6 := hC5 tau htau
    _ = C5 * |tau| * |tau| ^ 5 := by rw [h6]; ring
    _ ≤ C5 * tau0 * |tau| ^ 5 := by gcongr

/-- Helper: shifting derivative order
`iteratedDeriv r (iteratedDeriv m U) = iteratedDeriv (m + r) U`. -/
lemma iteratedDeriv_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → E) (m r : ℕ) :
    iteratedDeriv r (iteratedDeriv m U) = iteratedDeriv (m + r) U := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.add_assoc]

/-- Helper: if `U` is $C^{m+k}$, then `iteratedDeriv m U` is $C^k$. -/
lemma contDiff_iteratedDeriv_of_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {U : ℝ → E} (hU : ContDiff ℝ (m + k) U) :
    ContDiff ℝ k (iteratedDeriv m U) := by
  refine contDiff_iff_iteratedDeriv.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [iteratedDeriv_iteratedDeriv_eq]
    refine hU.continuous_iteratedDeriv (m + r) ?_
    have hr' : r ≤ k := Nat.cast_le.mp (by simpa using hr : (r : ℕ∞) ≤ k)
    exact_mod_cast (by omega : m + r ≤ m + k)
  · rw [iteratedDeriv_iteratedDeriv_eq]
    refine hU.differentiable_iteratedDeriv (m + r) ?_
    have hr' : r < k := Nat.cast_lt.mp (by simpa using hr : (r : ℕ∞) < k)
    exact_mod_cast (by omega : m + r < m + k)

/-- Helper: $r$-th derivative of $\mathbf{M} W_2 + \mathbf{C} W_1 + \mathbf{K} W_0$ for $C^r$
curves $W_2, W_1, W_0 : \mathbb{R} \to (\iota \to \mathbb{R})$. -/
private lemma iteratedDeriv_ode_rhs {ι : Type*} [Fintype ι]
    (M C K : Matrix ι ι ℝ) {r : ℕ} {W2 W1 W0 : ℝ → ι → ℝ}
    (h2 : ContDiff ℝ r W2) (h1 : ContDiff ℝ r W1) (h0 : ContDiff ℝ r W0) (t : ℝ) :
    iteratedDeriv r (fun s ↦ M *ᵥ W2 s + C *ᵥ W1 s + K *ᵥ W0 s) t =
      M *ᵥ iteratedDeriv r W2 t + C *ᵥ iteratedDeriv r W1 t + K *ᵥ iteratedDeriv r W0 t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun s ↦ M *ᵥ W2 s + C *ᵥ W1 s + K *ᵥ W0 s) =
        fun s ↦ M *ᵥ iteratedDeriv r W2 s + C *ᵥ iteratedDeriv r W1 s +
          K *ᵥ iteratedDeriv r W0 s :=
      funext fun s ↦ ih (h2.of_le (by exact_mod_cast Nat.le_succ r))
        (h1.of_le (by exact_mod_cast Nat.le_succ r))
        (h0.of_le (by exact_mod_cast Nat.le_succ r)) s
    have hd2 : DifferentiableAt ℝ (iteratedDeriv r W2) t :=
      (h2.differentiable_iteratedDeriv r (by exact_mod_cast Nat.lt_succ_self r)).differentiableAt
    have hd1 : DifferentiableAt ℝ (iteratedDeriv r W1) t :=
      (h1.differentiable_iteratedDeriv r (by exact_mod_cast Nat.lt_succ_self r)).differentiableAt
    have hd0 : DifferentiableAt ℝ (iteratedDeriv r W0) t :=
      (h0.differentiable_iteratedDeriv r (by exact_mod_cast Nat.lt_succ_self r)).differentiableAt
    have hmv : ∀ (A : Matrix ι ι ℝ) (V : ℝ → ι → ℝ), DifferentiableAt ℝ V t →
        HasDerivAt (fun s ↦ A *ᵥ V s) (A *ᵥ deriv V t) t := by
      intro A V hdV
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hsum_i := HasDerivAt.sum (u := Finset.univ) fun j _ ↦
        ((hasDerivAt_pi.mp hdV.hasDerivAt) j).const_mul (A i j)
      convert hsum_i using 1
      · ext s
        simp [Matrix.mulVec, dotProduct]
      · rfl
    have hsum : deriv (fun s ↦ M *ᵥ iteratedDeriv r W2 s + C *ᵥ iteratedDeriv r W1 s +
        K *ᵥ iteratedDeriv r W0 s) t =
        M *ᵥ deriv (iteratedDeriv r W2) t + C *ᵥ deriv (iteratedDeriv r W1) t +
          K *ᵥ deriv (iteratedDeriv r W0) t :=
      (((hmv M _ hd2).add (hmv C _ hd1)).add (hmv K _ hd0)).deriv
    rw [hfun, hsum]

/-- **Consistent initialization (`Explicitrev4.tex`, Eq. (10))**: when
$M_{\mathrm{inv}} M = I$ and $U$ is a $C^5$ solution of `SemiDiscreteSystem` on $\mathbb{R}$,
`fourthOrderInitState` recovers the exact continuous state snapshot `exactFourthOrderState U 0`. -/
theorem fourthOrderInitState_eq_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ} (hU : ContDiff ℝ 5 U)
    (hsol : IsSemiDiscreteSolution sys Set.univ U)
    {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1) :
    fourthOrderInitState M_inv sys.C sys.K (U 0) (deriv U 0)
        (sys.F 0) (iteratedDeriv 1 sys.F 0) (iteratedDeriv 2 sys.F 0)
        (iteratedDeriv 3 sys.F 0) =
      exactFourthOrderState U 0 := by
  have hFeq : sys.F = fun s ↦
      sys.M *ᵥ iteratedDeriv 2 U s + sys.C *ᵥ iteratedDeriv 1 U s + sys.K *ᵥ U s :=
    funext fun s ↦ by
      rw [iteratedDeriv_one]
      exact (hsol.1 s (Set.mem_univ s)).symm
  have hU0 : ContDiff ℝ 3 U := hU.of_le (by norm_num)
  have hU1 : ContDiff ℝ 3 (iteratedDeriv 1 U) :=
    (contDiff_iteratedDeriv_of_add (m := 1) (k := 4) hU).of_le (by norm_num)
  have hU2 : ContDiff ℝ 3 (iteratedDeriv 2 U) :=
    contDiff_iteratedDeriv_of_add (m := 2) (k := 3) hU
  have hFr : ∀ r ≤ 3, iteratedDeriv r sys.F 0 =
      sys.M *ᵥ iteratedDeriv (2 + r) U 0 +
        sys.C *ᵥ iteratedDeriv (1 + r) U 0 +
        sys.K *ᵥ iteratedDeriv r U 0 := by
    intro r hr
    have hr' : (r : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hr
    rw [hFeq,
      iteratedDeriv_ode_rhs sys.M sys.C sys.K (hU2.of_le hr') (hU1.of_le hr') (hU0.of_le hr'),
      iteratedDeriv_iteratedDeriv_eq, iteratedDeriv_iteratedDeriv_eq]
  have hsolve : ∀ r ≤ 3, M_inv *ᵥ (iteratedDeriv r sys.F 0 -
      sys.K *ᵥ iteratedDeriv r U 0 - sys.C *ᵥ iteratedDeriv (1 + r) U 0) =
      iteratedDeriv (2 + r) U 0 := fun r hr ↦ by
    rw [hFr r hr, add_sub_cancel_right, add_sub_cancel_right, Matrix.mulVec_mulVec, hMinv,
      Matrix.one_mulVec]
  have ha0 : M_inv *ᵥ (sys.F 0 - sys.K *ᵥ U 0 - sys.C *ᵥ deriv U 0) = iteratedDeriv 2 U 0 := by
    simpa only [Nat.add_zero, iteratedDeriv_zero, iteratedDeriv_one] using hsolve 0 (by decide)
  have hl1 : M_inv *ᵥ
      (iteratedDeriv 1 sys.F 0 - sys.K *ᵥ deriv U 0 - sys.C *ᵥ iteratedDeriv 2 U 0) =
      iteratedDeriv 3 U 0 := by
    simpa only [iteratedDeriv_one] using hsolve 1 (by decide)
  have hl2 : M_inv *ᵥ
      (iteratedDeriv 2 sys.F 0 - sys.K *ᵥ iteratedDeriv 2 U 0 -
        sys.C *ᵥ iteratedDeriv 3 U 0) =
      iteratedDeriv 4 U 0 :=
    hsolve 2 (by decide)
  have hl3 : M_inv *ᵥ
      (iteratedDeriv 3 sys.F 0 - sys.K *ᵥ iteratedDeriv 3 U 0 -
        sys.C *ᵥ iteratedDeriv 4 U 0) =
      iteratedDeriv 5 U 0 :=
    hsolve 3 (by decide)
  dsimp only [fourthOrderInitState_def]
  rw [ha0, hl1, hl2, hl3, exactFourthOrderState, iteratedDeriv_one]

/-- Helper: boundedness of matrix-vector multiplication on finite index spaces `ι → ℝ`. -/
private lemma mulVec_norm_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ C_A ≥ 0, ∀ x : ι → ℝ, ‖A *ᵥ x‖ ≤ C_A * ‖x‖ := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  exact ⟨‖L‖, norm_nonneg L, fun x ↦ L.le_opNorm x⟩

/-- Helper: using the discrete state Taylor predictors `fourthOrderDisplPred` and
`fourthOrderVelPred` in the first-stage forcing at $\alpha_{f1} = 1$, the stage residual $P_n$
satisfies $\|P_n\| \le C_p |\tau|^4$ for arbitrary `sys.M`, `sys.C`, `sys.K`. -/
private lemma fourthOrderResidualP_predictor_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ} (hU : ContDiff ℝ 6 U)
    (hsol : IsSemiDiscreteSolution sys Set.univ U) (p : FourthOrderParams ℝ)
    (hf1 : p.alphaF1 = 1) {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1)
    (f3_alpha2 : ℝ → ι → ℝ) (t : ℝ) {tau0 : ℝ} (htau0 : 0 < tau0) :
    let st := exactFourthOrderState U t
    let f_alpha1 : ℝ → ι → ℝ := fun tau ↦
      sys.F (t + p.alphaF1 * tau) -
        sys.C *ᵥ (fourthOrderVelPred tau st - st.v) -
        sys.K *ᵥ (fourthOrderDisplPred tau st - st.u)
    ∃ C_p ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖fourthOrderResidualP tau st
          ((fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
            st (f_alpha1 tau) (f3_alpha2 tau)).a)‖ ≤
        C_p * |tau| ^ 4 := by
  intro st f_alpha1
  have hU1 : ContDiff ℝ (4 + 1) (iteratedDeriv 1 U) :=
    contDiff_iteratedDeriv_of_add (m := 1) (k := 5) hU
  have hU2 : ContDiff ℝ (3 + 1) (iteratedDeriv 2 U) :=
    contDiff_iteratedDeriv_of_add (m := 2) (k := 4) hU
  obtain ⟨Cu, hCu0, hCu⟩ := norm_sub_taylorSum_le (n := 5) hU t htau0
  obtain ⟨Cv, hCv0, hCv⟩ := norm_sub_taylorSum_le (n := 4) hU1 t htau0
  obtain ⟨Ca, hCa0, hCa⟩ := norm_sub_taylorSum_le (n := 3) hU2 t htau0
  obtain ⟨CC, hCC0, hCC⟩ := mulVec_norm_le sys.C
  obtain ⟨CK, hCK0, hCK⟩ := mulVec_norm_le sys.K
  obtain ⟨CMinv, hCMinv0, hCMinv⟩ := mulVec_norm_le M_inv
  refine ⟨|p.alpha1⁻¹| * (Ca + CMinv * (CC * Cv * tau0 + CK * Cu * tau0 ^ 2)),
    by positivity, fun tau htau ↦ ?_⟩
  let u_pred := fourthOrderDisplPred tau st
  let v_pred := fourthOrderVelPred tau st
  let a_pred := st.a + tau • st.l1 + (tau ^ 2 / 2) • st.l2 + (tau ^ 3 / 6) • st.l3
  have hu_pred_eq : u_pred =
      ∑ r ∈ Finset.range 6, (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t := by
    simp only [u_pred, st, fourthOrderDisplPred_def, exactFourthOrderState_u,
      exactFourthOrderState_v, exactFourthOrderState_a, exactFourthOrderState_l1,
      exactFourthOrderState_l2, exactFourthOrderState_l3, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      iteratedDeriv_zero, iteratedDeriv_one, zero_add]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv_pred_eq : v_pred =
      ∑ r ∈ Finset.range 5,
        (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 1 U) t := by
    simp only [v_pred, st, fourthOrderVelPred_def, exactFourthOrderState_v, exactFourthOrderState_a,
      exactFourthOrderState_l1, exactFourthOrderState_l2, exactFourthOrderState_l3,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, iteratedDeriv_iteratedDeriv_eq, zero_add]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ha_pred_eq : a_pred =
      ∑ r ∈ Finset.range 4,
        (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 2 U) t := by
    simp only [a_pred, st, exactFourthOrderState_a, exactFourthOrderState_l1,
      exactFourthOrderState_l2, exactFourthOrderState_l3, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      iteratedDeriv_iteratedDeriv_eq, zero_add]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hres_eq :
      fourthOrderResidualP tau st
        ((fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K st
          (f_alpha1 tau) (f3_alpha2 tau)).a) =
      p.alpha1⁻¹ •
        ((iteratedDeriv 2 U (t + tau) - a_pred) +
          M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred))) := by
    have hode_tau := hsol.1 (t + tau) (Set.mem_univ (t + tau))
    have hsub : f_alpha1 tau - sys.M *ᵥ a_pred - sys.C *ᵥ st.v - sys.K *ᵥ st.u =
        sys.M *ᵥ (iteratedDeriv 2 U (t + tau) - a_pred) +
          (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred)) := by
      dsimp only [f_alpha1, v_pred, u_pred]
      rw [hf1, one_mul, ← hode_tau]
      simp only [Matrix.mulVec_sub]; abel
    have hMinv_cancel :
        M_inv *ᵥ (sys.M *ᵥ (iteratedDeriv 2 U (t + tau) - a_pred) +
          (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred))) =
        (iteratedDeriv 2 U (t + tau) - a_pred) +
          M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    simp only [fourthOrderResidualP_def, fourthOrderStep_def, a_pred, hsub, hMinv_cancel]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have htermA : ‖iteratedDeriv 2 U (t + tau) - a_pred‖ ≤ Ca * |tau| ^ 4 := by
    rw [ha_pred_eq]
    exact hCa tau htau
  have htermC : ‖sys.C *ᵥ (deriv U (t + tau) - v_pred)‖ ≤ CC * Cv * tau0 * |tau| ^ 4 := by
    rw [hv_pred_eq, ← iteratedDeriv_one]
    have h5 : |tau| ^ 5 = |tau| * |tau| ^ 4 := by ring
    calc ‖sys.C *ᵥ _‖ ≤ CC * (Cv * |tau| ^ 5) := (hCC _).trans (by gcongr; exact hCv tau htau)
      _ = CC * Cv * |tau| * |tau| ^ 4 := by rw [h5]; ring
      _ ≤ CC * Cv * tau0 * |tau| ^ 4 := by gcongr
  have htermK : ‖sys.K *ᵥ (U (t + tau) - u_pred)‖ ≤ CK * Cu * tau0 ^ 2 * |tau| ^ 4 := by
    rw [hu_pred_eq]
    have h6 : |tau| ^ 6 = |tau| ^ 2 * |tau| ^ 4 := by ring
    calc ‖sys.K *ᵥ _‖ ≤ CK * (Cu * |tau| ^ 6) := (hCK _).trans (by gcongr; exact hCu tau htau)
      _ = CK * Cu * |tau| ^ 2 * |tau| ^ 4 := by rw [h6]; ring
      _ ≤ CK * Cu * tau0 ^ 2 * |tau| ^ 4 := by gcongr
  rw [hres_eq, norm_smul, Real.norm_eq_abs]
  have hsum :
      ‖(iteratedDeriv 2 U (t + tau) - a_pred) +
          M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred))‖ ≤
        (Ca + CMinv * (CC * Cv * tau0 + CK * Cu * tau0 ^ 2)) * |tau| ^ 4 := by
    calc ‖(iteratedDeriv 2 U (t + tau) - a_pred) +
            M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred))‖
        ≤ ‖iteratedDeriv 2 U (t + tau) - a_pred‖ +
            ‖M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) +
              sys.K *ᵥ (U (t + tau) - u_pred))‖ := norm_add_le _ _
      _ ≤ ‖iteratedDeriv 2 U (t + tau) - a_pred‖ +
            CMinv * ‖sys.C *ᵥ (deriv U (t + tau) - v_pred) +
              sys.K *ᵥ (U (t + tau) - u_pred)‖ := by gcongr; exact hCMinv _
      _ ≤ ‖iteratedDeriv 2 U (t + tau) - a_pred‖ +
            CMinv * (‖sys.C *ᵥ (deriv U (t + tau) - v_pred)‖ +
              ‖sys.K *ᵥ (U (t + tau) - u_pred)‖) := by gcongr; exact norm_add_le _ _
      _ ≤ Ca * |tau| ^ 4 +
            CMinv * (CC * Cv * tau0 * |tau| ^ 4 + CK * Cu * tau0 ^ 2 * |tau| ^ 4) := by gcongr
      _ = (Ca + CMinv * (CC * Cv * tau0 + CK * Cu * tau0 ^ 2)) * |tau| ^ 4 := by ring
  calc |p.alpha1⁻¹| *
        ‖(iteratedDeriv 2 U (t + tau) - a_pred) +
          M_inv *ᵥ (sys.C *ᵥ (deriv U (t + tau) - v_pred) + sys.K *ᵥ (U (t + tau) - u_pred))‖
      ≤ |p.alpha1⁻¹| * ((Ca + CMinv * (CC * Cv * tau0 + CK * Cu * tau0 ^ 2)) * |tau| ^ 4) := by
          gcongr
    _ = |p.alpha1⁻¹| * (Ca + CMinv * (CC * Cv * tau0 + CK * Cu * tau0 ^ 2)) * |tau| ^ 4 := by ring

/-- **Theorem 1 (Eq. (11), Eq. (7))**: on any $C^6$ solution $U$
of `SemiDiscreteSystem` (Eq. (2)) with $M_{\mathrm{inv}} \mathbf{M} = \mathbf{I}$, when
`p.IsFourthOrder` holds at $(\alpha_{f1}, \alpha_{f2}) = (1, 0)$ ($\alpha_1, \alpha_2 \ne 0$) and
the first-stage forcing uses the discrete state Taylor predictors `fourthOrderDisplPred` and
`fourthOrderVelPred` (with zero $U(t + \tau)$ oracle):
1. `fourthOrderStep` advances displacement with $O(\tau^5)$ local truncation error
   $\|U_{n+1} - U(t + \tau)\| \le C |\tau|^5$;
2. `fourthOrderStep` advances velocity with $O(\tau^5)$ local truncation error
   $\|V_{n+1} - \dot{U}(t + \tau)\| \le C_v |\tau|^5$;
3. Both 3-step Cayley–Hamilton characteristic recurrences on $\Lambda_1$ and $\Lambda_2$ cancel the
   $O(\tau^3)$ truncation term identically, leaving only $O(\tau^4)$ terms. -/
theorem fourthOrderStep_local_truncation_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ} (hU : ContDiff ℝ 6 U)
    (hsol : IsSemiDiscreteSolution sys Set.univ U) (p : FourthOrderParams ℝ)
    (hp : p.IsFourthOrder) (ha1 : p.alpha1 ≠ 0) (ha2 : p.alpha2 ≠ 0)
    (hf1 : p.alphaF1 = 1) (hf2 : p.alphaF2 = 0)
    {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1) (f3_alpha2 : ℝ → ι → ℝ) (t : ℝ)
    {tau0 : ℝ} (htau0 : 0 < tau0) :
    let st := exactFourthOrderState U t
    let f_alpha1 : ℝ → ι → ℝ := fun tau ↦
      sys.F (t + p.alphaF1 * tau) -
        sys.C *ᵥ (fourthOrderVelPred tau st - st.v) -
        sys.K *ᵥ (fourthOrderDisplPred tau st - st.u)
    (∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖(fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
            st (f_alpha1 tau) (f3_alpha2 tau)).u - U (t + tau)‖ ≤
        C * |tau| ^ 5) ∧
    (∃ Cv ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖(fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
            st (f_alpha1 tau) (f3_alpha2 tau)).v - deriv U (t + tau)‖ ≤
        Cv * |tau| ^ 5) ∧
    (∀ lambda tau y y1 : ℝ,
      let pts := taylor4PointEval y y1 (-(lambda * y)) (-(lambda * y1)) tau
      charRecurrenceResidual (fourthOrderBlock1 p.alpha1 p.beta1 p.gamma1 (tau ^ 2 * lambda))
          pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
        ((2 * p.gamma1 - 4 * p.beta1 - 1) / (4 * p.alpha1)) * tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta1 - 2 * p.gamma1 + 1) / (12 * p.alpha1)) * tau ^ 5 * lambda ^ 2 * y1 ∧
      charRecurrenceResidual (fourthOrderBlock2 p.alpha2 p.beta2 p.gamma2 (tau ^ 2 * lambda))
          pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
        ((6 * p.gamma2 - 4 * p.beta2 - 5) / (4 * p.alpha2)) * tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta2 - 14 * p.gamma2 + 9) / (12 * p.alpha2)) * tau ^ 5 * lambda ^ 2 * y1) := by
  intro st f_alpha1
  have hU1 : ContDiff ℝ (4 + 1) (iteratedDeriv 1 U) :=
    contDiff_iteratedDeriv_of_add (m := 1) (k := 5) hU
  obtain ⟨Cu, hCu0, hCu⟩ := norm_sub_taylorSum_le (n := 5) hU t htau0
  obtain ⟨Cv0, hCv0_nonneg, hCv0⟩ := norm_sub_taylorSum_le (n := 4) hU1 t htau0
  obtain ⟨Cp, hCp0, hCp⟩ :=
    fourthOrderResidualP_predictor_le hU hsol p hf1 hMinv f3_alpha2 t htau0
  obtain ⟨hg1, hg2⟩ := (p.isFourthOrder_at_one_zero hf1 hf2).mp hp
  refine ⟨⟨Cu * tau0 + |p.beta1| * Cp * tau0, by positivity, fun tau htau ↦ ?_⟩,
    ⟨Cv0 + |p.gamma1| * Cp, by positivity, fun tau htau ↦ ?_⟩, fun lambda tau y y1 ↦ ?_⟩
  · let step := fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
      st (f_alpha1 tau) (f3_alpha2 tau)
    let tsum5 := ∑ r ∈ Finset.range 6, (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t
    have hu_eq : step.u = tsum5 + (p.beta1 * tau ^ 2) • fourthOrderResidualP tau st step.a := by
      simp only [step, st, tsum5, fourthOrderStep_def, exactFourthOrderState_u,
        exactFourthOrderState_v, exactFourthOrderState_a, exactFourthOrderState_l1,
        exactFourthOrderState_l2, exactFourthOrderState_l3, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        iteratedDeriv_zero, iteratedDeriv_one, zero_add]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [show step.u - U (t + tau) =
      (tsum5 - U (t + tau)) + (p.beta1 * tau ^ 2) • fourthOrderResidualP tau st step.a by
      rw [hu_eq, add_sub_right_comm]]
    have h6 : |tau| ^ 6 = |tau| * |tau| ^ 5 := by ring
    have hterm1 : ‖tsum5 - U (t + tau)‖ ≤ Cu * tau0 * |tau| ^ 5 := by
      rw [norm_sub_rev]
      calc ‖U (t + tau) - tsum5‖ ≤ Cu * |tau| ^ 6 := hCu tau htau
        _ = Cu * |tau| * |tau| ^ 5 := by rw [h6]; ring
        _ ≤ Cu * tau0 * |tau| ^ 5 := by gcongr
    have hterm2 : ‖(p.beta1 * tau ^ 2) • fourthOrderResidualP tau st step.a‖ ≤
        |p.beta1| * Cp * tau0 * |tau| ^ 5 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      have h24 : |tau| ^ 2 * |tau| ^ 4 = |tau| * |tau| ^ 5 := by ring
      calc |p.beta1| * |tau| ^ 2 * ‖fourthOrderResidualP tau st step.a‖
          ≤ |p.beta1| * |tau| ^ 2 * (Cp * |tau| ^ 4) := by gcongr; exact hCp tau htau
        _ = |p.beta1| * Cp * (|tau| ^ 2 * |tau| ^ 4) := by ring
        _ = |p.beta1| * Cp * |tau| * |tau| ^ 5 := by rw [h24]; ring
        _ ≤ |p.beta1| * Cp * tau0 * |tau| ^ 5 := by gcongr
    calc ‖(tsum5 - U (t + tau)) + (p.beta1 * tau ^ 2) • fourthOrderResidualP tau st step.a‖
        ≤ ‖tsum5 - U (t + tau)‖ +
            ‖(p.beta1 * tau ^ 2) • fourthOrderResidualP tau st step.a‖ := norm_add_le _ _
      _ ≤ Cu * tau0 * |tau| ^ 5 + |p.beta1| * Cp * tau0 * |tau| ^ 5 := add_le_add hterm1 hterm2
      _ = (Cu * tau0 + |p.beta1| * Cp * tau0) * |tau| ^ 5 := by ring
  · let step := fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
      st (f_alpha1 tau) (f3_alpha2 tau)
    let tsum4 := ∑ r ∈ Finset.range 5,
      (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 1 U) t
    have hv_eq : step.v = tsum4 + (p.gamma1 * tau) • fourthOrderResidualP tau st step.a := by
      simp only [step, st, tsum4, fourthOrderStep_def, exactFourthOrderState_v,
        exactFourthOrderState_a, exactFourthOrderState_l1, exactFourthOrderState_l2,
        exactFourthOrderState_l3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial, Nat.cast_one, Nat.cast_mul, iteratedDeriv_iteratedDeriv_eq, zero_add]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [show step.v - deriv U (t + tau) =
      (tsum4 - deriv U (t + tau)) + (p.gamma1 * tau) • fourthOrderResidualP tau st step.a by
      rw [hv_eq, add_sub_right_comm]]
    have hterm1 : ‖tsum4 - deriv U (t + tau)‖ ≤ Cv0 * |tau| ^ 5 := by
      rw [norm_sub_rev, ← iteratedDeriv_one]; exact hCv0 tau htau
    have hterm2 : ‖(p.gamma1 * tau) • fourthOrderResidualP tau st step.a‖ ≤
        |p.gamma1| * Cp * |tau| ^ 5 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |p.gamma1| * |tau| * ‖fourthOrderResidualP tau st step.a‖
          ≤ |p.gamma1| * |tau| * (Cp * |tau| ^ 4) := by gcongr; exact hCp tau htau
        _ = |p.gamma1| * Cp * |tau| ^ 5 := by ring
    calc ‖(tsum4 - deriv U (t + tau)) + (p.gamma1 * tau) • fourthOrderResidualP tau st step.a‖
        ≤ ‖tsum4 - deriv U (t + tau)‖ +
            ‖(p.gamma1 * tau) • fourthOrderResidualP tau st step.a‖ := norm_add_le _ _
      _ ≤ Cv0 * |tau| ^ 5 + |p.gamma1| * Cp * |tau| ^ 5 := add_le_add hterm1 hterm2
      _ = (Cv0 + |p.gamma1| * Cp) * |tau| ^ 5 := by ring
  · exact ⟨by rw [fourthOrderBlock1_charRecurrence_taylor ha1, hg1]; ring,
      by rw [fourthOrderBlock2_charRecurrence_taylor ha2, hg2]; ring⟩

/-- Helper: first five iterated derivatives of `Real.cos`. -/
private lemma iteratedDeriv_cos_one_to_five :
    iteratedDeriv 1 Real.cos = (fun x ↦ -Real.sin x) ∧
    iteratedDeriv 2 Real.cos = (fun x ↦ -Real.cos x) ∧
    iteratedDeriv 3 Real.cos = Real.sin ∧
    iteratedDeriv 4 Real.cos = Real.cos ∧
    iteratedDeriv 5 Real.cos = (fun x ↦ -Real.sin x) := by
  have hd1 : iteratedDeriv 1 Real.cos = fun x ↦ -Real.sin x := by
    ext x; rw [iteratedDeriv_one]; exact (Real.hasDerivAt_cos x).deriv
  have hd2 : iteratedDeriv 2 Real.cos = fun x ↦ -Real.cos x := by
    ext x; rw [iteratedDeriv_succ, hd1]; exact (Real.hasDerivAt_sin x).neg.deriv
  have hd3 : iteratedDeriv 3 Real.cos = Real.sin := by
    ext x; rw [iteratedDeriv_succ, hd2]; exact (Real.hasDerivAt_cos x).neg.deriv.trans (neg_neg _)
  have hd4 : iteratedDeriv 4 Real.cos = Real.cos := by
    ext x; rw [iteratedDeriv_succ, hd3]; exact (Real.hasDerivAt_sin x).deriv
  have hd5 : iteratedDeriv 5 Real.cos = fun x ↦ -Real.sin x := by
    ext x; rw [iteratedDeriv_succ, hd4]; exact (Real.hasDerivAt_cos x).deriv
  exact ⟨hd1, hd2, hd3, hd4, hd5⟩

/-- Helper: degree-5 Taylor polynomial of `Real.sin` at `0`. -/
private lemma sin_taylorSum5_zero (tau : ℝ) :
    ∑ r ∈ Finset.range 6, (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r Real.sin 0 =
      tau - tau ^ 3 / 6 + tau ^ 5 / 120 := by
  have hs1 : iteratedDeriv 1 Real.sin = Real.cos := by
    ext x; rw [iteratedDeriv_one]; exact (Real.hasDerivAt_sin x).deriv
  have hs2 : iteratedDeriv 2 Real.sin = fun x ↦ -Real.sin x := by
    ext x; rw [iteratedDeriv_succ, hs1]; exact (Real.hasDerivAt_cos x).deriv
  have hs3 : iteratedDeriv 3 Real.sin = fun x ↦ -Real.cos x := by
    ext x; rw [iteratedDeriv_succ, hs2]; exact (Real.hasDerivAt_sin x).neg.deriv
  have hs4 : iteratedDeriv 4 Real.sin = Real.sin := by
    ext x; rw [iteratedDeriv_succ, hs3]; exact (Real.hasDerivAt_cos x).neg.deriv.trans (neg_neg _)
  have hs5 : iteratedDeriv 5 Real.sin = Real.cos := by
    ext x; rw [iteratedDeriv_succ, hs4]; exact (Real.hasDerivAt_sin x).deriv
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, smul_eq_mul, iteratedDeriv_zero, hs1, hs2, hs3, hs4, hs5,
    Real.sin_zero, Real.cos_zero]
  ring

/-- Helper: iterated derivatives of `fun s (_ : Fin 1) ↦ Real.cos s`. -/
private lemma iteratedDeriv_const_cos (r : ℕ) :
    iteratedDeriv r (fun s (_ : Fin 1) ↦ Real.cos s) =
      fun s (_ : Fin 1) ↦ iteratedDeriv r Real.cos s := by
  induction r with
  | zero => simp
  | succ r ih =>
    ext s i
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hr : (r : WithTop ℕ∞) < (r + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self r
    have hd : DifferentiableAt ℝ (iteratedDeriv r Real.cos) s :=
      (Real.contDiff_cos.differentiable_iteratedDeriv r hr).differentiableAt
    have hpi : HasDerivAt (fun x (_ : Fin 1) ↦ iteratedDeriv r Real.cos x)
        (fun _ : Fin 1 ↦ deriv (iteratedDeriv r Real.cos) s) s :=
      hasDerivAt_pi.mpr fun _ ↦ hd.hasDerivAt
    exact congrFun hpi.deriv i

/-- Counterexample showing that evaluating the literal first-stage load
$\mathbf{F}(t + \alpha_{f1} \tau) = \mathbf{F}(t + \tau)$ in Eq. (7) without predictor
stiffness/damping increments does not achieve $O(\tau^5)$ single-step displacement truncation error
when $\mathbf{K} \ne 0$: on the 1-DOF undamped harmonic oscillator $\ddot{u} + u = 0$ with
$u(s) = \cos s$ at $t = \pi/2$ and fourth-order parameters ($\beta_1 = 1$, $\alpha_1 = 1$,
$\alpha_{f1} = 1$, $\gamma_1 = 1/2$), the literal single-step error has a nonzero $\tau^3$ term
$\tau^3 + O(\tau^6)$. -/
theorem exists_not_fourthOrderStep_literal_order5 :
    let sys : SemiDiscreteSystem (Fin 1) ℝ :=
      { M := 1, C := 0, K := 1, F := fun _ _ ↦ 0, u0 := fun _ ↦ 1, v0 := fun _ ↦ 0 }
    let U : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.cos s
    let p : FourthOrderParams ℝ :=
      { alpha1 := 1, alpha2 := 1, alphaF1 := 1, alphaF2 := 0,
        beta1 := 1, beta2 := 1 / 4, gamma1 := 1 / 2, gamma2 := 3 / 2, tau := 1 }
    p.IsFourthOrder ∧ p.alpha1 ≠ 0 ∧ p.alpha2 ≠ 0 ∧ p.alphaF1 = 1 ∧ p.alphaF2 = 0 ∧
      IsSemiDiscreteSolution sys Set.univ U ∧ sys.K ≠ 0 ∧
      ¬ ∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ 1 →
        ‖(fourthOrderStep { p with tau := tau } sys.M 1 sys.C sys.K
              (exactFourthOrderState U (Real.pi / 2))
              (sys.F (Real.pi / 2 + p.alphaF1 * tau)) 0).u -
            U (Real.pi / 2 + tau)‖ ≤
          C * |tau| ^ 5 := by
  intro sys U p
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := iteratedDeriv_cos_one_to_five
  have hsol : IsSemiDiscreteSolution sys Set.univ U :=
    ⟨fun s _ ↦ by ext i; simp [sys, U, iteratedDeriv_const_cos 2, hd2],
     by ext i; simp [sys, U],
     by ext i; rw [← iteratedDeriv_one, iteratedDeriv_const_cos 1, hd1]; simp [sys]⟩
  refine ⟨⟨by norm_num [p], by norm_num [p]⟩, by norm_num [p], by norm_num [p], rfl, rfl,
    hsol, one_ne_zero, ?_⟩
  rintro ⟨C, hC0, hC⟩
  obtain ⟨Cs, hCs0, hCs⟩ :=
    norm_sub_taylorSum_le (n := 5) (Real.contDiff_sin : ContDiff ℝ (5 + 1) Real.sin) 0 zero_lt_one
  have hstep_val : ∀ tau : ℝ,
      (fourthOrderStep { p with tau := tau } sys.M 1 sys.C sys.K
          (exactFourthOrderState U (Real.pi / 2))
          (sys.F (Real.pi / 2 + p.alphaF1 * tau)) 0).u 0 -
        U (Real.pi / 2 + tau) 0 =
      -tau ^ 3 + tau ^ 5 / 6 + (Real.sin tau - (tau - tau ^ 3 / 6 + tau ^ 5 / 120)) := by
    intro tau
    have hcos_shift : U (Real.pi / 2 + tau) 0 = -Real.sin tau := by
      dsimp only [U]; rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hu0 : (exactFourthOrderState U (Real.pi / 2)).u 0 = 0 := by
      rw [exactFourthOrderState_u]; exact Real.cos_pi_div_two
    have hv0 : (exactFourthOrderState U (Real.pi / 2)).v 0 = -1 := by
      rw [exactFourthOrderState_v, iteratedDeriv_const_cos 1, hd1]; simp [Real.sin_pi_div_two]
    have ha0 : (exactFourthOrderState U (Real.pi / 2)).a 0 = 0 := by
      rw [exactFourthOrderState_a, iteratedDeriv_const_cos 2, hd2]; simp [Real.cos_pi_div_two]
    have hl10 : (exactFourthOrderState U (Real.pi / 2)).l1 0 = 1 := by
      rw [exactFourthOrderState_l1, iteratedDeriv_const_cos 3, hd3]; exact Real.sin_pi_div_two
    have hl20 : (exactFourthOrderState U (Real.pi / 2)).l2 0 = 0 := by
      rw [exactFourthOrderState_l2, iteratedDeriv_const_cos 4, hd4]; exact Real.cos_pi_div_two
    have hl30 : (exactFourthOrderState U (Real.pi / 2)).l3 0 = -1 := by
      rw [exactFourthOrderState_l3, iteratedDeriv_const_cos 5, hd5]; simp [Real.sin_pi_div_two]
    simp only [fourthOrderStep_def, fourthOrderResidualP_def,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, sys, p, Matrix.one_apply, ↓reduceIte, Matrix.zero_apply,
      hu0, hv0, ha0, hl10, hl20, hl30, hcos_shift]
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + Cs + 1))
  let tau : ℝ := 1 / ((N : ℝ) + 2)
  have htau_pos : 0 < tau := by positivity
  have htau_le1 : tau ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have htau_abs : |tau| ≤ 1 := by rwa [abs_of_pos htau_pos]
  have hcomp0 : ‖(fourthOrderStep { p with tau := tau } sys.M 1 sys.C sys.K
        (exactFourthOrderState U (Real.pi / 2))
        (sys.F (Real.pi / 2 + p.alphaF1 * tau)) 0).u 0 -
      U (Real.pi / 2 + tau) 0‖ ≤ C * |tau| ^ 5 :=
    (norm_le_pi_norm _ 0).trans (hC tau htau_abs)
  rw [hstep_val tau, Real.norm_eq_abs, abs_of_pos htau_pos] at hcomp0
  have hrem := hCs tau htau_abs
  rw [zero_add, sin_taylorSum5_zero tau, Real.norm_eq_abs, abs_of_pos htau_pos] at hrem
  have hrem_hi : Real.sin tau - (tau - tau ^ 3 / 6 + tau ^ 5 / 120) ≤ Cs * tau ^ 6 :=
    (abs_le.mp hrem).2
  have hval_low : tau ^ 3 - tau ^ 5 / 6 - Cs * tau ^ 6 ≤
      |-tau ^ 3 + tau ^ 5 / 6 + (Real.sin tau - (tau - tau ^ 3 / 6 + tau ^ 5 / 120))| :=
    le_trans (by linarith) (neg_le_abs _)
  have hpos3 : 0 < tau ^ 3 := pow_pos htau_pos 3
  have htau2_le1 : tau ^ 2 ≤ 1 := by nlinarith
  have htau5_le3 : tau ^ 5 ≤ tau ^ 3 := by nlinarith [show tau ^ 5 = tau ^ 3 * tau ^ 2 by ring]
  have htau6_le5 : tau ^ 6 ≤ tau ^ 5 := by nlinarith [show tau ^ 6 = tau * tau ^ 5 by ring]
  have hineq : 5 / 6 * tau ^ 3 ≤ (C + Cs) * tau ^ 5 := by nlinarith
  have hineq' : 5 / 6 ≤ (C + Cs) * tau ^ 2 := by
    nlinarith [show tau ^ 5 = tau ^ 3 * tau ^ 2 by ring]
  have htau2_le : tau ^ 2 ≤ tau := by nlinarith
  have hineq'' : 5 / 6 ≤ (C + Cs) * tau := by nlinarith
  have hmul : (N : ℝ) + 2 ≤ 2 * (C + Cs) := by
    have hposN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    calc (N : ℝ) + 2 ≤ (2 * (5 / 6)) * ((N : ℝ) + 2) := by nlinarith
      _ ≤ (2 * ((C + Cs) * tau)) * ((N : ℝ) + 2) := by gcongr
      _ = 2 * (C + Cs) := by dsimp [tau]; field_simp
  linarith

/-- Non-vacuity witness for `fourthOrderStep_local_truncation_error`: on the 1-DOF undamped
harmonic oscillator $\ddot{u} + u = 0$ with $u(t) = \cos t$ and fourth-order parameters
($\alpha_{f1} = 1$, $\alpha_{f2} = 0$, $\gamma_1 = \alpha_1 - \frac{1}{2}$,
$\gamma_2 = \alpha_2 + \frac{1}{2}$), `fourthOrderStep` with discrete state Taylor predictors
`fourthOrderDisplPred` and `fourthOrderVelPred` achieves $O(\tau^5)$ displacement and velocity
local truncation error. -/
theorem exists_fourthOrder_truncation_witness :
    ∃ (sys : SemiDiscreteSystem (Fin 1) ℝ) (M_inv : Matrix (Fin 1) (Fin 1) ℝ)
      (U : ℝ → Fin 1 → ℝ) (p : FourthOrderParams ℝ),
      sys.M ≠ 0 ∧ sys.K ≠ 0 ∧ M_inv * sys.M = 1 ∧
      IsSemiDiscreteSolution sys Set.univ U ∧ U 0 ≠ 0 ∧
      p.IsFourthOrder ∧ p.alpha1 ≠ 0 ∧ p.alpha2 ≠ 0 ∧ p.alphaF1 = 1 ∧ p.alphaF2 = 0 ∧
      ∀ (f3_alpha2 : ℝ → Fin 1 → ℝ) (t : ℝ) {tau0 : ℝ}, 0 < tau0 →
        let st := exactFourthOrderState U t
        let f_alpha1 : ℝ → Fin 1 → ℝ := fun tau ↦
          sys.F (t + p.alphaF1 * tau) -
            sys.C *ᵥ (fourthOrderVelPred tau st - st.v) -
            sys.K *ᵥ (fourthOrderDisplPred tau st - st.u)
        (∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
          ‖(fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
                st (f_alpha1 tau) (f3_alpha2 tau)).u - U (t + tau)‖ ≤
            C * |tau| ^ 5) ∧
        (∃ Cv ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
          ‖(fourthOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
                st (f_alpha1 tau) (f3_alpha2 tau)).v - deriv U (t + tau)‖ ≤
            Cv * |tau| ^ 5) := by
  let sys : SemiDiscreteSystem (Fin 1) ℝ :=
    { M := 1, C := 0, K := 1, F := fun _ _ ↦ 0, u0 := fun _ ↦ 1, v0 := fun _ ↦ 0 }
  let U : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.cos s
  let p : FourthOrderParams ℝ :=
    { alpha1 := 1, alpha2 := 1, alphaF1 := 1, alphaF2 := 0,
      beta1 := 1 / 4, beta2 := 1 / 4, gamma1 := 1 / 2, gamma2 := 3 / 2, tau := 1 / 10 }
  have hU : ContDiff ℝ 6 U := contDiff_pi.mpr fun _ ↦ Real.contDiff_cos
  obtain ⟨hd1, hd2, _, _, _⟩ := iteratedDeriv_cos_one_to_five
  have hsol : IsSemiDiscreteSolution sys Set.univ U :=
    ⟨fun s _ ↦ by ext i; simp [sys, U, iteratedDeriv_const_cos 2, hd2],
     by ext i; simp [sys, U],
     by ext i; rw [← iteratedDeriv_one, iteratedDeriv_const_cos 1, hd1]; simp [sys]⟩
  have hp4 : p.IsFourthOrder := ⟨by norm_num [p], by norm_num [p]⟩
  refine ⟨sys, 1, U, p, one_ne_zero, one_ne_zero, mul_one 1, hsol, ?_, hp4,
    by norm_num [p], by norm_num [p], rfl, rfl, ?_⟩
  · intro h0
    have hval : U 0 0 = (0 : Fin 1 → ℝ) 0 := congrFun h0 0
    simp [U] at hval
  · intro f3_alpha2 t tau0 htau0
    have hmain := fourthOrderStep_local_truncation_error hU hsol p hp4
      (by norm_num [p]) (by norm_num [p]) rfl rfl (mul_one 1) f3_alpha2 t htau0
    exact ⟨hmain.1, hmain.2.1⟩

/-- Scaled 1-DOF state vector
$\mathbf{U}_n = [U_n, \tau V_n, \tau^2 A_n, \tau^3 \mathcal{L}^1(A_n), \tau^4 \mathcal{L}^2(A_n),
\tau^5 \mathcal{L}^3(A_n)]^T$ (`Explicitrev4.tex`, Eq. (12)). -/
def fourthOrderModalScaledVec {R : Type*} [Ring R] (tau : R)
    (st : FourthOrderState (Fin 1) R) : Fin 6 → R :=
  ![st.u 0, tau * st.v 0, tau ^ 2 * st.a 0, tau ^ 3 * st.l1 0, tau ^ 4 * st.l2 0, tau ^ 5 * st.l3 0]

/-- **Modal matrix identity (`Explicitrev4.tex`, Eq. (12))**: on a 1-DOF undamped system with
$M = 1$, $M_{\mathrm{inv}} = 1$, $C = 0$, $K = [\![\lambda]\!]$, and predictor-consistent
homogeneous stiffness evaluation $f_{\alpha_1} = -K(\tau V_n + \frac{\tau^2}{2} A_n +
\frac{\tau^3}{6}\mathcal{L}^1(A_n))$ and $f^{(3)}_{\alpha_2} = 0$, one step of `fourthOrderStep`
satisfies $A \mathbf{U}_{n+1} = B(\tau^2 \lambda) \mathbf{U}_n$. -/
theorem fourthOrderStep_modal_matA_eq_matB {R : Type*} [Field R] [CharZero R]
    (p : FourthOrderParams R) (ha1 : p.alpha1 ≠ 0) (ha2 : p.alpha2 ≠ 0)
    (lambda : R) (st : FourthOrderState (Fin 1) R) :
    let K : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ lambda
    let f_alpha1 : Fin 1 → R :=
      -K *ᵥ (p.tau • st.v + (p.tau ^ 2 / 2) • st.a + (p.tau ^ 3 / 6) • st.l1)
    fourthOrderMatA p.alpha1 p.alpha2 p.beta1 p.beta2 p.gamma1 p.gamma2 *ᵥ
        fourthOrderModalScaledVec p.tau (fourthOrderStep p 1 1 0 K st f_alpha1 0) =
      fourthOrderMatB p.alpha1 p.alpha2 p.beta1 p.beta2 p.gamma1 p.gamma2
          (p.tau ^ 2 * lambda) *ᵥ
        fourthOrderModalScaledVec p.tau st := by
  intro K f_alpha1
  ext i
  fin_cases i <;>
    simp [fourthOrderModalScaledVec, fourthOrderStep_def, fourthOrderResidualP_def,
      fourthOrderMatA_def, fourthOrderMatB_def, K, f_alpha1,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
    field_simp [ha1, ha2] <;>
    ring

/-- Concrete rational counterexample showing that when $\alpha_{f1} \ne 1$ (here
$\alpha_{f1} = 1/2$, $\alpha_1 = 1$, $\gamma_1 = 1/2 - \alpha_{f1} + \alpha_1 = 1$), the
$O(\tau^3)$ characteristic recurrence coefficient of $\Lambda_1$ is nonzero ($1/2 \ne 0$). -/
theorem exists_not_fourthOrderBlock1_cancel_of_alphaF1_ne_one :
    ∃ (alpha1 alphaF1 gamma1 tau lambda y1 : ℚ),
      alpha1 ≠ 0 ∧ alphaF1 ≠ 1 ∧ gamma1 = 1 / 2 - alphaF1 + alpha1 ∧
        ((gamma1 - (alpha1 - 1 / 2)) / alpha1) * tau ^ 3 * lambda * y1 ≠ 0 := by
  refine ⟨1, 1 / 2, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2102_11536
