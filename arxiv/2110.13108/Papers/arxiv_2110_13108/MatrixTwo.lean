module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.Amplification

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# $2 \times 2$ Operator-Matrix Von Neumann Algebras and Positivity Inequalities

This module builds $2 \times 2$ block-operator infrastructure on top of the canonical carriers
`VonNeumannAlgebra.Hn K 2`, `VonNeumannAlgebra.matrixOp`, `VonNeumannAlgebra.matrixVNA M 2`,
`VonNeumannAlgebra.diagVNA M 2`, and `PiLp.diagStarAlgHom ℂ K (Fin 2)`, together with the
pivotal projections $P_0, P_1$, matrix units $E_{01}, E_{10}$, center and generation criteria for
$M_2(\mathcal{M})$, and $2 \times 2$ block Loewner positivity inequalities.

## Main declarations

- `mkMatrixTwo`: $2 \times 2$ block operator constructor on `Hn K 2`, wrapping `matrixOp`.
- `pivotalProjZero`, `pivotalProjOne`, `matrixUnit01`, `matrixUnit10`,
  `diagTwoHom`: canonical pivotal projections, matrix units, and diagonal amplification
  `PiLp.diagStarAlgHom ℂ K (Fin 2)`.
- `center_matrixVNA`, `matrixVNA_adjoin_le`, `matrixTwoStarAlgEquiv`: center of $M_2(M)$,
  von Neumann generation criterion, and unital `⋆`-algebra equivalence with
  `Matrix (Fin 2) (Fin 2) (K →L[ℂ] K)`.
- `nonneg_piLpEntry_diag_of_nonneg`, `piLpEntry_01_eq_zero_of_nonneg_of_diag_eq_zero`,
  `piLpEntry_01_eq_zero_of_nonneg_of_diag_11_eq_zero`,
  `offDiag_eq_of_mkMatrixTwo_le_of_diag_eq`,
  `star_mul_self_le_diag_mul_of_mkMatrixTwo_nonneg`, `mkMatrixTwo_sq_nonneg`:
  $2 \times 2$ operator-matrix Loewner positivity criteria.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Sections 1–3 $M_2(\mathcal{M})$
  infrastructure):
  * Section 1 (Theorems 1.1, 1.2): $2 \times 2$ block operators, diagonal amplification
    $x \otimes I_2$, pivotal projections $P_0, P_1$, and `mkMatrixTwo_sq_nonneg`.
  * Section 2 (Theorem 2.1): $M_2(\mathcal{M}_0)$ and its generation criterion
    (`matrixVNA_adjoin_le`).
  * Section 3 (proof of Theorem 1.3): center $Z(M_2(\mathcal{M}_0))$ (`center_matrixVNA`) and
    $2 \times 2$ block positivity bounds (`nonneg_piLpEntry_diag_of_nonneg`,
    `piLpEntry_01_eq_zero_of_nonneg_of_diag_eq_zero`,
    `offDiag_eq_of_mkMatrixTwo_le_of_diag_eq`,
    `star_mul_self_le_diag_mul_of_mkMatrixTwo_nonneg`).

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace InnerProduct Matrix Pointwise

namespace Papers.arxiv_2110_13108

open ContinuousLinearMap VonNeumannAlgebra

section PiLpEntryAlgebraic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Every block of the zero operator on `Hn K 2` is `0`. -/
@[scoped simp] theorem piLpEntry_zero (i j : Fin 2) :
    (0 : Hn K 2 →L[ℂ] Hn K 2).piLpEntry i j = 0 := by ext ξ; simp

/-- `piLpEntry` is additive in the operator. -/
@[scoped simp] theorem piLpEntry_add (T S : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (T + S).piLpEntry i j = T.piLpEntry i j + S.piLpEntry i j := by ext ξ; simp

/-- `piLpEntry` preserves subtraction. -/
@[scoped simp] theorem piLpEntry_sub (T S : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (T - S).piLpEntry i j = T.piLpEntry i j - S.piLpEntry i j := by ext ξ; simp

/-- `piLpEntry` commutes with negation. -/
@[scoped simp] theorem piLpEntry_neg (T : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (-T).piLpEntry i j = -T.piLpEntry i j := by ext ξ; simp

/-- `piLpEntry` commutes with scalar multiplication. -/
@[scoped simp] theorem piLpEntry_smul {R : Type*} [NormedField R] [NormedSpace R K]
    [SMulCommClass ℂ R K] (c : R) (T : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (c • T).piLpEntry i j = c • T.piLpEntry i j := by ext ξ; simp

/-- The `(i, j)` block of a product of $2 \times 2$ operators is the matrix row-by-column sum. -/
@[scoped simp] theorem piLpEntry_mul_two (T S : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (T * S).piLpEntry i j =
      T.piLpEntry i 0 * S.piLpEntry 0 j + T.piLpEntry i 1 * S.piLpEntry 1 j := by
  ext ξ; rw [piLpEntry_apply, mul_apply_eq_comp, T.apply_eq_sum_piLpEntry, Fin.sum_univ_two]
  simp [mul_apply_eq_comp]

end PiLpEntryAlgebraic

section PiLpEntryHilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The `(i, j)` block of the identity on `Hn K 2` is Kronecker delta. -/
@[scoped simp] theorem piLpEntry_one (i j : Fin 2) :
    (1 : Hn K 2 →L[ℂ] Hn K 2).piLpEntry i j = if i = j then 1 else 0 := by
  simp

/-- The `(i, j)` block of `star T` is `star (T.piLpEntry j i)`. -/
@[scoped simp] theorem piLpEntry_star (T : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (star T).piLpEntry i j = star (T.piLpEntry j i) := by
  simp

end PiLpEntryHilbert

open scoped Papers.arxiv_2110_13108

section MatrixTwoAlgebraic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Construct a bounded $2 \times 2$ block operator
$\begin{bmatrix} x_{00} & x_{01} \\ x_{10} & x_{11} \end{bmatrix}$ on `Hn K 2`,
wrapping canonical `VonNeumannAlgebra.matrixOp`. -/
noncomputable def mkMatrixTwo (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) : Hn K 2 →L[ℂ] Hn K 2 :=
  matrixOp ![ ![x₀₀, x₀₁], ![x₁₀, x₁₁] ]

/-- Definitional unfolding of `mkMatrixTwo`. -/
theorem mkMatrixTwo_def (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) :
    mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁ = matrixOp ![ ![x₀₀, x₀₁], ![x₁₀, x₁₁] ] := by rfl

/-- Zeroth coordinate of `mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁ w`. -/
@[simp, grind =] theorem mkMatrixTwo_apply_zero (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) (w : Hn K 2) :
    mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁ w 0 = x₀₀ (w 0) + x₀₁ (w 1) := by
  simp [mkMatrixTwo_def, Fin.sum_univ_two]

/-- First coordinate of `mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁ w`. -/
@[simp, grind =] theorem mkMatrixTwo_apply_one (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) (w : Hn K 2) :
    mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁ w 1 = x₁₀ (w 0) + x₁₁ (w 1) := by
  simp [mkMatrixTwo_def, Fin.sum_univ_two]

/-- `(0, 0)` block of `mkMatrixTwo`. -/
@[simp, grind =] theorem piLpEntry_mkMatrixTwo_00 (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) :
    (mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁).piLpEntry 0 0 = x₀₀ := by simp [mkMatrixTwo_def]

/-- `(0, 1)` block of `mkMatrixTwo`. -/
@[simp, grind =] theorem piLpEntry_mkMatrixTwo_01 (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) :
    (mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁).piLpEntry 0 1 = x₀₁ := by simp [mkMatrixTwo_def]

/-- `(1, 0)` block of `mkMatrixTwo`. -/
@[simp, grind =] theorem piLpEntry_mkMatrixTwo_10 (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) :
    (mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁).piLpEntry 1 0 = x₁₀ := by simp [mkMatrixTwo_def]

/-- `(1, 1)` block of `mkMatrixTwo`. -/
@[simp, grind =] theorem piLpEntry_mkMatrixTwo_11 (x₀₀ x₀₁ x₁₀ x₁₁ : K →L[ℂ] K) :
    (mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁).piLpEntry 1 1 = x₁₁ := by simp [mkMatrixTwo_def]

/-- Every bounded operator on `Hn K 2` is reconstructed from its four `piLpEntry` blocks. -/
theorem eq_mkMatrixTwo_piLpEntry (T : Hn K 2 →L[ℂ] Hn K 2) :
    T = mkMatrixTwo (T.piLpEntry 0 0) (T.piLpEntry 0 1) (T.piLpEntry 1 0) (T.piLpEntry 1 1) := by
  ext w i; rw [T.apply_eq_sum_piLpEntry w i, Fin.sum_univ_two]; fin_cases i <;> simp

/-- Extensionality for bounded operators on `Hn K 2` via their four $2 \times 2$ blocks. -/
theorem ext_piLpEntry_two {T S : Hn K 2 →L[ℂ] Hn K 2}
    (h00 : T.piLpEntry 0 0 = S.piLpEntry 0 0) (h01 : T.piLpEntry 0 1 = S.piLpEntry 0 1)
    (h10 : T.piLpEntry 1 0 = S.piLpEntry 1 0) (h11 : T.piLpEntry 1 1 = S.piLpEntry 1 1) :
    T = S := by
  rw [eq_mkMatrixTwo_piLpEntry T, eq_mkMatrixTwo_piLpEntry S, h00, h01, h10, h11]

/-- Two $2 \times 2$ block operators are equal iff all four entries agree. -/
@[simp] theorem mkMatrixTwo_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K →L[ℂ] K} :
    mkMatrixTwo a₁ b₁ c₁ d₁ = mkMatrixTwo a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun T ↦ T.piLpEntry 0 0) h,
      by simpa using congrArg (fun T ↦ T.piLpEntry 0 1) h,
      by simpa using congrArg (fun T ↦ T.piLpEntry 1 0) h,
      by simpa using congrArg (fun T ↦ T.piLpEntry 1 1) h⟩,
    fun ⟨ha, hb, hc, hd⟩ ↦ by rw [ha, hb, hc, hd]⟩

/-- The all-zero `mkMatrixTwo` operator is `0`. -/
@[simp] theorem mkMatrixTwo_zero : mkMatrixTwo (0 : K →L[ℂ] K) 0 0 0 = 0 := by
  ext w i; fin_cases i <;> simp

/-- The identity `mkMatrixTwo 1 0 0 1` is `1`. -/
@[simp] theorem mkMatrixTwo_one : mkMatrixTwo (1 : K →L[ℂ] K) 0 0 1 = 1 := by
  ext w i; fin_cases i <;> simp

/-- Entrywise addition of $2 \times 2$ block operators. -/
@[simp] theorem mkMatrixTwo_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K →L[ℂ] K) :
    mkMatrixTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) =
      mkMatrixTwo a₁ b₁ c₁ d₁ + mkMatrixTwo a₂ b₂ c₂ d₂ := by
  ext w i; fin_cases i <;> simp <;> abel

/-- Entrywise subtraction of $2 \times 2$ block operators. -/
@[simp] theorem mkMatrixTwo_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K →L[ℂ] K) :
    mkMatrixTwo (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) =
      mkMatrixTwo a₁ b₁ c₁ d₁ - mkMatrixTwo a₂ b₂ c₂ d₂ := by
  ext w i; fin_cases i <;> simp <;> abel

/-- Entrywise negation of a $2 \times 2$ block operator. -/
@[simp] theorem mkMatrixTwo_neg (a b c d : K →L[ℂ] K) :
    mkMatrixTwo (-a) (-b) (-c) (-d) = -mkMatrixTwo a b c d := by
  ext w i; fin_cases i <;> simp <;> abel

/-- Entrywise scalar multiplication of a $2 \times 2$ block operator. -/
@[simp] theorem mkMatrixTwo_smul {R : Type*} [NormedField R] [NormedSpace R K] [SMulCommClass ℂ R K]
    (r : R) (a b c d : K →L[ℂ] K) :
    mkMatrixTwo (r • a) (r • b) (r • c) (r • d) = r • mkMatrixTwo a b c d := by
  ext w i; fin_cases i <;> simp [smul_add]

/-- Block-matrix multiplication of $2 \times 2$ operators. -/
@[simp] theorem mkMatrixTwo_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K →L[ℂ] K) :
    mkMatrixTwo a₁ b₁ c₁ d₁ * mkMatrixTwo a₂ b₂ c₂ d₂ =
      mkMatrixTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext w i; fin_cases i <;> simp [mul_apply_eq_comp]

/-- The pivotal projection $P_0 = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$ on `Hn K 2`. -/
noncomputable def pivotalProjZero : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 0 0 0 1

/-- Definitional unfolding of `pivotalProjZero`. -/
theorem pivotalProjZero_def : pivotalProjZero (K := K) = mkMatrixTwo 0 0 0 1 := by rfl

/-- The complementary pivotal projection $P_1 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$. -/
noncomputable def pivotalProjOne : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 1 0 0 0

/-- Definitional unfolding of `pivotalProjOne`. -/
theorem pivotalProjOne_def : pivotalProjOne (K := K) = mkMatrixTwo 1 0 0 0 := by rfl

/-- The upper-right matrix unit $E_{01} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
noncomputable def matrixUnit01 : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 0 1 0 0

/-- Definitional unfolding of `matrixUnit01`. -/
theorem matrixUnit01_def : matrixUnit01 (K := K) = mkMatrixTwo 0 1 0 0 := by rfl

/-- The lower-left matrix unit $E_{10} = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$. -/
noncomputable def matrixUnit10 : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 0 0 1 0

/-- Definitional unfolding of `matrixUnit10`. -/
theorem matrixUnit10_def : matrixUnit10 (K := K) = mkMatrixTwo 0 0 1 0 := by rfl

/-- `pivotalProjOne` is the complement `1 - pivotalProjZero`. -/
theorem pivotalProjOne_eq_one_sub : pivotalProjOne (K := K) = 1 - pivotalProjZero := by
  rw [pivotalProjOne_def, pivotalProjZero_def, ← mkMatrixTwo_one, ← mkMatrixTwo_sub]; simp

/-- The two pivotal projections sum to the identity on `Hn K 2`. -/
@[simp] theorem pivotalProjZero_add_pivotalProjOne :
    pivotalProjZero (K := K) + pivotalProjOne = 1 := by
  rw [pivotalProjOne_eq_one_sub, add_sub_cancel]

end MatrixTwoAlgebraic

section MatrixTwoHilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Adjoint of a $2 \times 2$ block operator on `Hn K 2`. -/
@[simp] theorem mkMatrixTwo_star (a b c d : K →L[ℂ] K) :
    star (mkMatrixTwo a b c d) = mkMatrixTwo (star a) (star c) (star b) (star d) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, mkMatrixTwo_apply_zero,
    mkMatrixTwo_apply_one, inner_add_left, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]; ring

/-- `pivotalProjZero` is an orthogonal (`⋆`-)projection. -/
theorem isStarProjection_pivotalProjZero : IsStarProjection (pivotalProjZero (K := K)) :=
  ⟨by change pivotalProjZero * pivotalProjZero = pivotalProjZero; simp [pivotalProjZero_def],
   by change star pivotalProjZero = pivotalProjZero; simp [pivotalProjZero_def]⟩

/-- `pivotalProjOne` is an orthogonal (`⋆`-)projection. -/
theorem isStarProjection_pivotalProjOne : IsStarProjection (pivotalProjOne (K := K)) :=
  ⟨by change pivotalProjOne * pivotalProjOne = pivotalProjOne; simp [pivotalProjOne_def],
   by change star pivotalProjOne = pivotalProjOne; simp [pivotalProjOne_def]⟩

/-- The adjoint of `matrixUnit01` is `matrixUnit10`. -/
@[simp] theorem star_matrixUnit01 : star (matrixUnit01 (K := K)) = matrixUnit10 := by
  simp [matrixUnit01_def, matrixUnit10_def]

/-- The adjoint of `matrixUnit10` is `matrixUnit01`. -/
@[simp] theorem star_matrixUnit10 : star (matrixUnit10 (K := K)) = matrixUnit01 := by
  simp [matrixUnit01_def, matrixUnit10_def]

/-- Diagonal $2 \times 2$ operator amplification $x \mapsto x \otimes I_2$ on `Hn K 2`,
wrapping `PiLp.diagStarAlgHom ℂ K (Fin 2)`. -/
noncomputable def diagTwoHom (x : K →L[ℂ] K) : Hn K 2 →L[ℂ] Hn K 2 :=
  PiLp.diagStarAlgHom ℂ K (Fin 2) x

/-- Definitional unfolding of `diagTwoHom`. -/
theorem diagTwoHom_def (x : K →L[ℂ] K) : diagTwoHom x = PiLp.diagStarAlgHom ℂ K (Fin 2) x := by
  rfl

/-- Coordinatewise action of `diagTwoHom x`. -/
@[simp, grind =] theorem diagTwoHom_apply (x : K →L[ℂ] K) (w : Hn K 2) (i : Fin 2) :
    diagTwoHom x w i = x (w i) := PiLp.diagStarAlgHom_apply x w i

/-- `diagTwoHom x` is the diagonal $2 \times 2$ block matrix `mkMatrixTwo x 0 0 x`. -/
theorem diagTwoHom_eq_mkMatrixTwo (x : K →L[ℂ] K) : diagTwoHom x = mkMatrixTwo x 0 0 x := by
  ext w i; fin_cases i <;> simp

/-- `diagTwoHom` maps `0` to `0`. -/
@[simp] theorem diagTwoHom_zero : diagTwoHom (0 : K →L[ℂ] K) = 0 :=
  map_zero (PiLp.diagStarAlgHom ℂ K (Fin 2))

/-- `diagTwoHom` maps `1` to `1`. -/
@[simp] theorem diagTwoHom_one : diagTwoHom (1 : K →L[ℂ] K) = 1 :=
  map_one (PiLp.diagStarAlgHom ℂ K (Fin 2))

/-- `diagTwoHom` preserves addition. -/
@[simp] theorem diagTwoHom_add (x y : K →L[ℂ] K) :
    diagTwoHom (x + y) = diagTwoHom x + diagTwoHom y :=
  map_add (PiLp.diagStarAlgHom ℂ K (Fin 2)) x y

/-- `diagTwoHom` preserves subtraction. -/
@[simp] theorem diagTwoHom_sub (x y : K →L[ℂ] K) :
    diagTwoHom (x - y) = diagTwoHom x - diagTwoHom y :=
  map_sub (PiLp.diagStarAlgHom ℂ K (Fin 2)) x y

/-- `diagTwoHom` commutes with negation. -/
@[simp] theorem diagTwoHom_neg (x : K →L[ℂ] K) : diagTwoHom (-x) = -diagTwoHom x :=
  map_neg (PiLp.diagStarAlgHom ℂ K (Fin 2)) x

/-- `diagTwoHom` preserves multiplication. -/
@[simp] theorem diagTwoHom_mul (x y : K →L[ℂ] K) :
    diagTwoHom (x * y) = diagTwoHom x * diagTwoHom y :=
  map_mul (PiLp.diagStarAlgHom ℂ K (Fin 2)) x y

/-- `diagTwoHom` commutes with `star`. -/
@[simp] theorem diagTwoHom_star (x : K →L[ℂ] K) :
    diagTwoHom (star x) = star (diagTwoHom x) :=
  map_star (PiLp.diagStarAlgHom ℂ K (Fin 2)) x

/-- `diagTwoHom` commutes with scalar multiplication. -/
@[simp] theorem diagTwoHom_smul {R : Type*} [NormedField R] [NormedSpace R K] [SMulCommClass ℂ R K]
    (r : R) (x : K →L[ℂ] K) : diagTwoHom (r • x) = r • diagTwoHom x := by ext w i; simp

/-- `diagTwoHom x` commutes with `mkMatrixTwo a b c d` whenever `x` commutes with each of
the four blocks `a, b, c, d`. -/
theorem commute_diagTwoHom_mkMatrixTwo {x a b c d : K →L[ℂ] K}
    (ha : Commute x a) (hb : Commute x b) (hc : Commute x c) (hd : Commute x d) :
    Commute (diagTwoHom x) (mkMatrixTwo a b c d) := by
  rw [commute_iff_eq, diagTwoHom_eq_mkMatrixTwo]; simp [ha.eq, hb.eq, hc.eq, hd.eq]

/-- `diagTwoHom x` is self-adjoint iff `x` is self-adjoint. -/
@[simp] theorem isSelfAdjoint_diagTwoHom_iff {x : K →L[ℂ] K} :
    IsSelfAdjoint (diagTwoHom x) ↔ IsSelfAdjoint x := by
  simp [IsSelfAdjoint, diagTwoHom_eq_mkMatrixTwo]

/-- `diagTwoHom x` is positive in the Loewner order iff `x` is positive. -/
@[simp, grind =] theorem diagTwoHom_nonneg_iff {x : K →L[ℂ] K} : 0 ≤ diagTwoHom x ↔ 0 ≤ x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def', ContinuousLinearMap.isPositive_def',
    isSelfAdjoint_diagTwoHom_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ξ ↦ ?_, fun h w ↦ ?_⟩
  · simpa [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two] using
      h (PiLp.single 2 (0 : Fin 2) ξ)
  · simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
      diagTwoHom_apply, map_add]
    exact add_nonneg (h (w 0)) (h (w 1))

private lemma continuous_diagTwoHom : Continuous (diagTwoHom (K := K)) := by
  refine AddMonoidHomClass.continuous_of_bound (PiLp.diagStarAlgHom ℂ K (Fin 2)) 1 fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
    mul_add, PiLp.diagStarAlgHom_apply, PiLp.diagStarAlgHom_apply]
  have hsq : ∀ v : K, ‖x v‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (x.le_opNorm v)
  exact add_le_add (hsq (w 0)) (hsq (w 1))

private lemma spectrum_diagTwoHom_eq (x : K →L[ℂ] K) :
    spectrum ℝ (diagTwoHom x) = spectrum ℝ x := by
  refine Set.Subset.antisymm
    (AlgHom.spectrum_apply_subset ((PiLp.diagStarAlgHom ℂ K (Fin 2)).restrictScalars ℝ).toAlgHom x)
    fun r hr ↦ ?_
  rw [spectrum.mem_iff] at hr ⊢; intro ⟨u, hu_eq⟩; apply hr
  let invOp : Hn K 2 →L[ℂ] Hn K 2 := ↑u⁻¹
  have halg : (algebraMap ℝ (Hn K 2 →L[ℂ] Hn K 2) r - diagTwoHom x) =
      diagTwoHom (algebraMap ℝ (K →L[ℂ] K) r - x) := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨⟨algebraMap ℝ (K →L[ℂ] K) r - x, invOp.piLpEntry 0 0, ?_, ?_⟩, rfl⟩
  · have hmul := congrArg (fun T ↦ T.piLpEntry 0 0) u.val_inv
    rw [hu_eq, halg, diagTwoHom_eq_mkMatrixTwo] at hmul; simpa [invOp] using hmul
  · have hmul := congrArg (fun T ↦ T.piLpEntry 0 0) u.inv_val
    rw [hu_eq, halg, diagTwoHom_eq_mkMatrixTwo] at hmul; simpa [invOp] using hmul

/-- Diagonal amplification `diagTwoHom` commutes with the real continuous functional calculus. -/
theorem cfc_diagTwoHom (f : ℝ → ℝ) (x : K →L[ℂ] K) :
    cfc f (diagTwoHom x) = diagTwoHom (cfc f x) := by
  by_cases hx : IsSelfAdjoint x
  · by_cases hf : ContinuousOn f (spectrum ℝ x)
    · exact (((PiLp.diagStarAlgHom ℂ K (Fin 2)).restrictScalars ℝ).map_cfc f x hf
        continuous_diagTwoHom hx (isSelfAdjoint_diagTwoHom_iff.mpr hx)).symm
    · have hf' : ¬ ContinuousOn f (spectrum ℝ (diagTwoHom x)) := by rwa [spectrum_diagTwoHom_eq]
      rw [cfc_apply_of_not_continuousOn _ hf', cfc_apply_of_not_continuousOn _ hf, diagTwoHom_zero]
  · have hx' : ¬ IsSelfAdjoint (diagTwoHom x) := mt isSelfAdjoint_diagTwoHom_iff.mp hx
    rw [cfc_apply_of_not_predicate _ hx', cfc_apply_of_not_predicate _ hx, diagTwoHom_zero]

/-- Diagonal amplification commutes with the operator modulus `CFC.abs`. -/
@[simp] theorem abs_diagTwoHom (x : K →L[ℂ] K) :
    CFC.abs (diagTwoHom x) = diagTwoHom (CFC.abs x) := by
  have hsq : diagTwoHom (CFC.abs x) * diagTwoHom (CFC.abs x) =
      star (diagTwoHom x) * diagTwoHom x := by
    rw [← diagTwoHom_mul, ← diagTwoHom_star, ← diagTwoHom_mul, CFC.abs_mul_abs]
  rw [CFC.abs, CFC.sqrt_unique hsq (diagTwoHom_nonneg_iff.mpr (CFC.abs_nonneg x))]

/-! ### Matrix Algebra `matrixVNA M 2`, Center, Generation, and Block Positivity -/

/-- A $2 \times 2$ block operator `mkMatrixTwo a b c d` belongs to `M.matrixVNA 2` iff all
four blocks `a, b, c, d` belong to `M`. -/
@[simp, grind =] theorem mkMatrixTwo_mem_matrixVNA_iff {M : VonNeumannAlgebra K}
    {a b c d : K →L[ℂ] K} :
    mkMatrixTwo a b c d ∈ M.matrixVNA 2 ↔ a ∈ M ∧ b ∈ M ∧ c ∈ M ∧ d ∈ M := by
  rw [mem_matrixVNA_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 0, by simpa using h 0 1,
    by simpa using h 1 0, by simpa using h 1 1⟩, fun ⟨ha, hb, hc, hd⟩ i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- Diagonal amplification `diagTwoHom x` belongs to `M.matrixVNA 2` iff `x ∈ M`. -/
@[simp, grind =] theorem diagTwoHom_mem_matrixVNA_iff {M : VonNeumannAlgebra K} {x : K →L[ℂ] K} :
    diagTwoHom x ∈ M.matrixVNA 2 ↔ x ∈ M := by
  rw [diagTwoHom_eq_mkMatrixTwo, mkMatrixTwo_mem_matrixVNA_iff]; simp [zero_mem M]

/-- `pivotalProjZero` belongs to `M.matrixVNA 2`. -/
@[simp] theorem pivotalProjZero_mem_matrixVNA (M : VonNeumannAlgebra K) :
    pivotalProjZero ∈ M.matrixVNA 2 := by
  rw [pivotalProjZero_def, mkMatrixTwo_mem_matrixVNA_iff]
  exact ⟨zero_mem M, zero_mem M, zero_mem M, one_mem M⟩

/-- `pivotalProjOne` belongs to `M.matrixVNA 2`. -/
@[simp] theorem pivotalProjOne_mem_matrixVNA (M : VonNeumannAlgebra K) :
    pivotalProjOne ∈ M.matrixVNA 2 := by
  rw [pivotalProjOne_def, mkMatrixTwo_mem_matrixVNA_iff]
  exact ⟨one_mem M, zero_mem M, zero_mem M, zero_mem M⟩

/-- `matrixUnit01` belongs to `M.matrixVNA 2`. -/
@[simp] theorem matrixUnit01_mem_matrixVNA (M : VonNeumannAlgebra K) :
    matrixUnit01 ∈ M.matrixVNA 2 := by
  rw [matrixUnit01_def, mkMatrixTwo_mem_matrixVNA_iff]
  exact ⟨zero_mem M, one_mem M, zero_mem M, zero_mem M⟩

/-- `matrixUnit10` belongs to `M.matrixVNA 2`. -/
@[simp] theorem matrixUnit10_mem_matrixVNA (M : VonNeumannAlgebra K) :
    matrixUnit10 ∈ M.matrixVNA 2 := by
  rw [matrixUnit10_def, mkMatrixTwo_mem_matrixVNA_iff]
  exact ⟨zero_mem M, zero_mem M, one_mem M, zero_mem M⟩

/-- The center of `M.matrixVNA 2` consists precisely of the diagonal amplifications
`diagTwoHom z` for `z ∈ M.center`. -/
theorem center_matrixVNA (M : VonNeumannAlgebra K) :
    ((M.matrixVNA 2).center : Set (Hn K 2 →L[ℂ] Hn K 2)) =
      diagTwoHom '' (M.center : Set (K →L[ℂ] K)) := by
  ext T; simp only [SetLike.mem_coe, Set.mem_image, mem_center_iff]
  refine ⟨fun ⟨hTM, hTc⟩ ↦ ?_, fun ⟨z, ⟨hzM, hzc⟩, hTz⟩ ↦ ?_⟩
  · have hTc' : T ∈ M.commutant.diagVNA 2 := by rwa [← commutant_matrixVNA M 2]
    obtain ⟨z, hz, rfl⟩ := mem_diagVNA_iff.mp hTc'
    exact ⟨z, ⟨diagTwoHom_mem_matrixVNA_iff.mp hTM, hz⟩, rfl⟩
  · subst hTz; refine ⟨diagTwoHom_mem_matrixVNA_iff.mpr hzM, ?_⟩
    rw [commutant_matrixVNA M 2, mem_diagVNA_iff]
    exact ⟨z, hzc, rfl⟩

private lemma eq_diagTwoHom_of_commute_units {S : Hn K 2 →L[ℂ] Hn K 2}
    (hp1 : pivotalProjOne * S = S * pivotalProjOne)
    (he01 : matrixUnit01 * S = S * matrixUnit01) : S = diagTwoHom (S.piLpEntry 0 0) := by
  have h01 : S.piLpEntry 0 1 = 0 := by
    simpa [pivotalProjOne_def] using congrArg (fun T ↦ T.piLpEntry 0 1) hp1
  have h10 : S.piLpEntry 1 0 = 0 := by
    simpa [pivotalProjOne_def] using (congrArg (fun T ↦ T.piLpEntry 1 0) hp1).symm
  have h11 : S.piLpEntry 1 1 = S.piLpEntry 0 0 := by
    simpa [matrixUnit01_def] using congrArg (fun T ↦ T.piLpEntry 0 1) he01
  rw [diagTwoHom_eq_mkMatrixTwo]
  exact (eq_mkMatrixTwo_piLpEntry S).trans (by rw [h01, h10, h11])

/-- **Generation criterion for `matrixVNA M 2`.** If a concrete von Neumann algebra `N` on
`Hn K 2` contains `matrixUnit01` and contains `mkMatrixTwo s 0 0 0` for every `s ∈ S`, then
`(VonNeumannAlgebra.adjoin S).matrixVNA 2 ≤ N`. -/
theorem matrixVNA_adjoin_le {N : VonNeumannAlgebra (Hn K 2)} {S : Set (K →L[ℂ] K)}
    (h01 : matrixUnit01 ∈ N) (hS : ∀ s ∈ S, mkMatrixTwo s 0 0 0 ∈ N) :
    (adjoin S).matrixVNA 2 ≤ N := by
  rw [← commutant_le_commutant_iff]; intro Y hY
  have h10 : matrixUnit10 ∈ N := by rw [← star_matrixUnit01]; exact star_mem h01
  have hp1 : pivotalProjOne ∈ N := by
    have h : matrixUnit01 * matrixUnit10 = pivotalProjOne (K := K) := by
      simp [matrixUnit01_def, matrixUnit10_def, pivotalProjOne_def]
    rw [← h]; exact mul_mem h01 h10
  have hY_eq := eq_diagTwoHom_of_commute_units
    (mem_commutant_iff.mp hY _ hp1) (mem_commutant_iff.mp hY _ h01)
  have hdiag_mem : ∀ s ∈ S ∪ star S, diagTwoHom s ∈ N := fun s hs ↦ by
    have hs00 : mkMatrixTwo s 0 0 0 ∈ N := by
      rcases hs with hsS | hsStar
      · exact hS s hsS
      · rw [Set.mem_star] at hsStar
        have hst : star (mkMatrixTwo (star s) 0 0 0) = mkMatrixTwo s 0 0 0 := by simp
        rw [← hst]; exact star_mem (hS (star s) hsStar)
    have hs11 : mkMatrixTwo 0 0 0 s ∈ N := by
      have h : matrixUnit10 * mkMatrixTwo s 0 0 0 * matrixUnit01 = mkMatrixTwo 0 0 0 s := by
        simp [matrixUnit10_def, matrixUnit01_def]
      rw [← h]; exact mul_mem (mul_mem h10 hs00) h01
    have hd : diagTwoHom s = mkMatrixTwo s 0 0 0 + mkMatrixTwo 0 0 0 s := by
      rw [diagTwoHom_eq_mkMatrixTwo, ← mkMatrixTwo_add]; simp
    rw [hd]; exact add_mem hs00 hs11
  rw [commutant_matrixVNA, mem_diagVNA_iff]
  refine ⟨Y.piLpEntry 0 0, ?_, hY_eq⟩
  rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]; intro s hs
  have hc := mem_commutant_iff.mp hY (diagTwoHom s) (hdiag_mem s hs)
  rw [hY_eq, ← diagTwoHom_mul, ← diagTwoHom_mul, diagTwoHom_eq_mkMatrixTwo,
    diagTwoHom_eq_mkMatrixTwo, mkMatrixTwo_inj] at hc
  exact hc.1

/-- Unital `⋆`-algebra equivalence
`(Hn K 2 →L[ℂ] Hn K 2) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) (K →L[ℂ] K)`. -/
noncomputable def matrixTwoStarAlgEquiv :
    (Hn K 2 →L[ℂ] Hn K 2) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) (K →L[ℂ] K) where
  toFun T := Matrix.of fun i j ↦ T.piLpEntry i j
  invFun A := mkMatrixTwo (A 0 0) (A 0 1) (A 1 0) (A 1 1)
  left_inv T := (eq_mkMatrixTwo_piLpEntry T).symm
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' T S := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' T S := by ext i j; simp
  map_smul' c T := by ext i j; simp
  map_star' T := by ext i j; simp [Matrix.star_apply]

/-- Entry evaluation of `matrixTwoStarAlgEquiv`. -/
@[simp, grind =] theorem matrixTwoStarAlgEquiv_apply (T : Hn K 2 →L[ℂ] Hn K 2) (i j : Fin 2) :
    (matrixTwoStarAlgEquiv (K := K)) T i j = T.piLpEntry i j := by rfl

/-- Inverse evaluation of `matrixTwoStarAlgEquiv`. -/
@[simp, grind =] theorem matrixTwoStarAlgEquiv_symm_apply (A : Matrix (Fin 2) (Fin 2) (K →L[ℂ] K)) :
    (matrixTwoStarAlgEquiv (K := K)).symm A = mkMatrixTwo (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by rfl

/-! ### $2 \times 2$ Block Positivity Lemmas -/

/-- If a bounded operator `T` on `Hn K 2` is positive, then both diagonal blocks
`T.piLpEntry 0 0` and `T.piLpEntry 1 1` are positive. -/
theorem nonneg_piLpEntry_diag_of_nonneg {T : Hn K 2 →L[ℂ] Hn K 2} (hT : 0 ≤ T) :
    0 ≤ T.piLpEntry 0 0 ∧ 0 ≤ T.piLpEntry 1 1 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hT
  have hsa : ∀ i : Fin 2, IsSelfAdjoint (T.piLpEntry i i) := fun i ↦ by
    rw [IsSelfAdjoint, ← piLpEntry_star, hT.1.star_eq]
  refine ⟨?_, ?_⟩ <;>
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  · exact ⟨hsa 0, fun ξ ↦ by
      simpa [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two] using
        hT.2 (PiLp.single 2 (0 : Fin 2) ξ)⟩
  · exact ⟨hsa 1, fun ξ ↦ by
      simpa [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two] using
        hT.2 (PiLp.single 2 (1 : Fin 2) ξ)⟩

/-- If `0 ≤ mkMatrixTwo a b c d`, then `0 ≤ a` and `0 ≤ d`. -/
theorem nonneg_diag_of_mkMatrixTwo_nonneg {a b c d : K →L[ℂ] K}
    (h : 0 ≤ mkMatrixTwo a b c d) : 0 ≤ a ∧ 0 ≤ d := by
  simpa using nonneg_piLpEntry_diag_of_nonneg h

/-- If a positive $2 \times 2$ block operator has vanishing `(0, 0)` block, then its off-diagonal
block vanishes: `0 ≤ mkMatrixTwo 0 b (star b) d → b = 0`. -/
theorem piLpEntry_01_eq_zero_of_nonneg_of_diag_eq_zero {b d : K →L[ℂ] K}
    (h : 0 ≤ mkMatrixTwo 0 b (star b) d) : b = 0 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at h
  ext ξ
  have hre : ∀ (η : K) (t : ℝ),
      0 ≤ 2 * t * RCLike.re ⟪b ξ, η⟫_ℂ + RCLike.re ⟪d ξ, ξ⟫_ℂ := fun η t ↦ by
    let w : Hn K 2 := WithLp.toLp 2 ![(t : ℂ) • η, ξ]
    have hw := h.2 w
    have hsymm : RCLike.re ⟪(star b) η, ξ⟫_ℂ = RCLike.re ⟪b ξ, η⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm, RCLike.conj_re]
    have hw_exp : (mkMatrixTwo 0 b (star b) d).reApplyInnerSelf w =
        t * RCLike.re ⟪b ξ, η⟫_ℂ +
          (t * RCLike.re ⟪(star b) η, ξ⟫_ℂ + RCLike.re ⟪d ξ, ξ⟫_ℂ) := by
      simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.isValue, mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, zero_apply,
        map_add, map_smul, inner_add_left, inner_smul_left, inner_smul_right, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.conj_ofReal, inner_zero_left]
      simp
    rw [hw_exp, hsymm] at hw; linarith
  have hzero : RCLike.re ⟪b ξ, b ξ⟫_ℂ = 0 := by
    by_contra hne
    let α := RCLike.re ⟪b ξ, b ξ⟫_ℂ
    let β := RCLike.re ⟪d ξ, ξ⟫_ℂ
    have h1 := hre (b ξ) (-(|β| + 1) / (2 * α))
    have hcancel : 2 * (-(|β| + 1) / (2 * α)) * α = -(|β| + 1) := by
      calc 2 * (-(|β| + 1) / (2 * α)) * α
          = (-(|β| + 1) / (2 * α)) * (2 * α) := by ring
        _ = -(|β| + 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne)
    change 0 ≤ 2 * (-(|β| + 1) / (2 * α)) * α + β at h1
    rw [hcancel] at h1; linarith [le_abs_self β]
  rw [inner_self_eq_norm_sq] at hzero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- If a positive $2 \times 2$ block operator has vanishing `(1, 1)` block, then its off-diagonal
block vanishes: `0 ≤ mkMatrixTwo a b (star b) 0 → b = 0`. -/
theorem piLpEntry_01_eq_zero_of_nonneg_of_diag_11_eq_zero {a b : K →L[ℂ] K}
    (h : 0 ≤ mkMatrixTwo a b (star b) 0) : b = 0 := by
  let J : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 0 1 1 0
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp h).conj_adjoint J
  have hJ : J ∘L mkMatrixTwo a b (star b) 0 ∘L J.adjoint = mkMatrixTwo 0 (star b) b a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def]; simp [J]
  rw [hJ, ← ContinuousLinearMap.nonneg_iff_isPositive] at hpos
  have hpos' : 0 ≤ mkMatrixTwo 0 (star b) (star (star b)) a := by simpa using hpos
  simpa using congrArg star (piLpEntry_01_eq_zero_of_nonneg_of_diag_eq_zero hpos')

/-- If `mkMatrixTwo a₁ b₁ (star b₁) d₁ ≤ mkMatrixTwo a₂ b₂ (star b₂) d₂` and `a₁ = a₂`, then
`b₁ = b₂`. -/
theorem offDiag_eq_of_mkMatrixTwo_le_of_diag_eq {a₁ b₁ d₁ a₂ b₂ d₂ : K →L[ℂ] K}
    (hle : mkMatrixTwo a₁ b₁ (star b₁) d₁ ≤ mkMatrixTwo a₂ b₂ (star b₂) d₂)
    (ha : a₁ = a₂) : b₁ = b₂ := by
  have hsub : 0 ≤ mkMatrixTwo 0 (b₂ - b₁) (star (b₂ - b₁)) (d₂ - d₁) := by
    have h0 := sub_nonneg.mpr hle
    rwa [← mkMatrixTwo_sub, ha, sub_self, ← star_sub] at h0
  exact (sub_eq_zero.mp (piLpEntry_01_eq_zero_of_nonneg_of_diag_eq_zero hsub)).symm

/-- **Schur-complement positivity bound for commuting $2 \times 2$ blocks.** If
`0 ≤ mkMatrixTwo a b (star b) d` and `a` commutes with `b`, `star b`, and `d`, then
`star b * b ≤ a * d`. -/
theorem star_mul_self_le_diag_mul_of_mkMatrixTwo_nonneg {a b d : K →L[ℂ] K}
    (h : 0 ≤ mkMatrixTwo a b (star b) d)
    (hab : Commute a b) (hasb : Commute a (star b)) (had : Commute a d) :
    star b * b ≤ a * d := by
  obtain ⟨ha, hd⟩ := nonneg_diag_of_mkMatrixTwo_nonneg h
  have ha_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).isSelfAdjoint
  have hd_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hd).isSelfAdjoint
  have had_sa : IsSelfAdjoint (a * d - star b * b) :=
    IsSelfAdjoint.sub (by rw [IsSelfAdjoint, star_mul, hd_sa.star_eq, ha_sa.star_eq, had.eq])
      (.star_mul_self b)
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨had_sa, fun η ↦ ?_⟩
  have hε : ∀ ε : ℝ, 0 < ε →
      0 ≤ RCLike.re ⟪(a * d - star b * b) η, η⟫_ℂ + ε * RCLike.re ⟪d η, η⟫_ℂ := fun ε hε_pos ↦ by
    let f : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0 + ε)
    let g : ℝ → ℝ := fun t ↦ (Real.sqrt (max t 0 + ε))⁻¹
    have hf_cont : Continuous f := Real.continuous_sqrt.comp
      ((continuous_id.max continuous_const).add continuous_const)
    have hg_cont : Continuous g := Continuous.inv₀ hf_cont fun t ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
    let s : K →L[ℂ] K := cfc f a
    let r : K →L[ℂ] K := cfc g a
    have hsr : s * r = 1 := by
      change cfc f a * cfc g a = 1
      rw [← cfc_mul f g a hf_cont.continuousOn hg_cont.continuousOn,
        cfc_congr (g := fun _ ↦ (1 : ℝ)) fun t _ ↦
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
        cfc_const_one (R := ℝ) (a := a) ha_sa]
    have hrs : r * s = 1 := (cfc_commute_cfc f g a).symm.eq.trans hsr
    have hss : s * s = a + algebraMap ℝ (K →L[ℂ] K) ε := by
      change cfc f a * cfc f a = _
      have hspec_nn : ∀ t ∈ spectrum ℝ a, 0 ≤ t := spectrum_nonneg_of_nonneg ha
      rw [← cfc_mul f f a hf_cont.continuousOn hf_cont.continuousOn,
        cfc_congr (g := fun t ↦ id t + ε) fun t ht ↦ by
          have ht0 : 0 ≤ t := hspec_nn t ht
          simp [f, max_eq_left ht0, Real.mul_self_sqrt (by positivity : 0 ≤ t + ε)],
        cfc_add_const ε (id : ℝ → ℝ) a continuousOn_id ha_sa, cfc_id ℝ (a := a) ha_sa]
    have hs_sa : IsSelfAdjoint s := cfc_predicate f a
    have hr_sa : IsSelfAdjoint r := cfc_predicate g a
    have hsb_comm : Commute s b := hab.cfc_real f
    have hrb_comm : Commute r b := hab.cfc_real g
    have hrsb_comm : Commute r (star b) := hasb.cfc_real g
    have hsd_comm : Commute s d := had.cfc_real f
    let aε : K →L[ℂ] K := a + algebraMap ℝ (K →L[ℂ] K) ε
    have haε_eq : aε = s * s := hss.symm
    have hTε : 0 ≤ mkMatrixTwo aε b (star b) d := by
      let e : K →L[ℂ] K := (Real.sqrt ε : ℂ) • 1
      have he : star (mkMatrixTwo e 0 0 0) * mkMatrixTwo e 0 0 0 =
          mkMatrixTwo (algebraMap ℝ (K →L[ℂ] K) ε) 0 0 0 := by
        simp [e, star_smul, smul_smul, -Complex.ofReal_mul,
          Real.mul_self_sqrt hε_pos.le, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      have hsum := add_nonneg h (he ▸ star_mul_self_nonneg _)
      rwa [← mkMatrixTwo_add, add_zero, add_zero, add_zero] at hsum
    let w : Hn K 2 := WithLp.toLp 2 ![-(b (r η)), s η]
    have hw0 : mkMatrixTwo aε b (star b) d w 0 = 0 := by
      simp only [mkMatrixTwo_apply_zero, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
      have hmul : aε * b * r = b * s := calc
        aε * b * r = s * (s * b) * r := by rw [haε_eq, mul_assoc s s b]
        _ = s * (b * s) * r := by rw [hsb_comm.eq]
        _ = (s * b) * (s * r) := by simp only [mul_assoc]
        _ = b * s := by rw [hsr, mul_one, hsb_comm.eq]
      have h1 : aε (b (r η)) = b (s η) := congr($hmul η)
      rw [h1, neg_add_cancel]
    have hw1 : ⟪mkMatrixTwo aε b (star b) d w 1, w 1⟫_ℂ = ⟪(aε * d - star b * b) η, η⟫_ℂ := by
      simp only [mkMatrixTwo_apply_one, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
      have hterm1 : -(star b) (b (r η)) + d (s η) = -(r ((star b * b) η)) + d (s η) := by
        congr 2; change (star b * b * r) η = (r * (star b * b)) η
        rw [mul_assoc (star b) b r, ← hrb_comm.eq, ← mul_assoc (star b) r b,
          ← hrsb_comm.eq, mul_assoc]
      rw [hterm1, inner_add_left]
      have hp1 : ⟪-(r ((star b * b) η)), s η⟫_ℂ = -⟪(star b * b) η, η⟫_ℂ := by
        rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hr_sa.star_eq]
        have hrs' : r (s η) = η := congr($hrs η)
        rw [hrs']
      have hp2 : ⟪d (s η), s η⟫_ℂ = ⟪(aε * d) η, η⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hs_sa.star_eq]
        have hsd' : s (d (s η)) = (aε * d) η := by
          change (s * d * s) η = (aε * d) η
          rw [mul_assoc, ← hsd_comm.eq, ← mul_assoc, ← haε_eq]
        rw [hsd']
      rw [hp1, hp2, sub_apply, inner_sub_left]; ring
    have hw_pos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hTε).re_inner_nonneg_left w
    rw [PiLp.inner_apply, Fin.sum_univ_two, hw0, inner_zero_left, zero_add, hw1] at hw_pos
    have hexp : (aε * d - star b * b) η = (a * d - star b * b) η + (ε : ℂ) • d η := by
      simp only [aε, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Complex.coe_smul, sub_apply, add_apply, smul_apply]; abel
    have hre_smul : RCLike.re ((ε : ℂ) * ⟪d η, η⟫_ℂ) = ε * RCLike.re ⟪d η, η⟫_ℂ := by simp
    rw [hexp, inner_add_left, inner_smul_left, Complex.conj_ofReal, map_add, hre_smul] at hw_pos
    exact hw_pos
  change 0 ≤ RCLike.re ⟪(a * d - star b * b) η, η⟫_ℂ
  by_contra hneg; push Not at hneg
  let A₀ := RCLike.re ⟪(a * d - star b * b) η, η⟫_ℂ
  let C := RCLike.re ⟪d η, η⟫_ℂ
  have hC_nn : 0 ≤ C := (ContinuousLinearMap.nonneg_iff_isPositive.mp hd).re_inner_nonneg_left η
  let δ := -A₀
  have hδ : 0 < δ := neg_pos.mpr hneg
  let ε₀ := δ / (2 * (C + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hbound : 0 ≤ A₀ + ε₀ * C := hε ε₀ hε₀_pos
  have hmul : ε₀ * C ≤ δ / 2 := calc
    ε₀ * C ≤ ε₀ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hε₀_pos.le
    _ = δ / 2 := by dsimp [ε₀]; field_simp [show C + 1 ≠ 0 by positivity]
  have hA₀ : A₀ = -δ := by simp [δ]
  linarith

/-- **Converse $2 \times 2$ block square positivity.** For commuting positive operators `a, b` on
`K`, the $2 \times 2$ operator matrix `mkMatrixTwo (a ^ 2) (a * b) (a * b) (b ^ 2)` is positive. -/
theorem mkMatrixTwo_sq_nonneg {a b : K →L[ℂ] K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Commute a b) :
    0 ≤ mkMatrixTwo (a ^ 2) (a * b) (a * b) (b ^ 2) := by
  have ha_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).isSelfAdjoint.star_eq
  have hb_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hb).isSelfAdjoint.star_eq
  have hsq : star (mkMatrixTwo a b 0 0) * mkMatrixTwo a b 0 0 =
      mkMatrixTwo (a ^ 2) (a * b) (a * b) (b ^ 2) := by simp [sq, ha_sa, hb_sa, hab.symm.eq]
  rw [← hsq]; exact star_mul_self_nonneg (mkMatrixTwo a b 0 0)

end MatrixTwoHilbert

end Papers.arxiv_2110_13108
