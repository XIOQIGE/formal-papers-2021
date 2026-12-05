module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.SparsityGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# NIMFA Epidemic Vector Field, Basic Reproduction Number, and Trajectory Well-Posedness

This module formalizes the core vector/matrix primitives, the $N$-Intertwined Mean-Field
Approximation (NIMFA) differential equations, the basic reproduction number $R_0$, trajectory
well-posedness on $[0, 1]^N$ (Section 1), and the node-partition carrier `NodePartition` (Section 2)
from Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks:
a geometric approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Vector and matrix primitives on $\mathbb{R}^N$**: the all-ones vector $u = (1, \dots, 1)^T$
   (`allOnesVec`), entrywise multiplication $\mathrm{diag}(x) y$ (`diagVecMul`) with algebraic,
   inner-product, and Euclidean-norm identities, the diagonal curing rate matrix
   $S = \mathrm{diag}(\delta_1, \dots, \delta_N)$ (`curingMatrix`) together with its inverse
   formula, and row-regular infection rate matrices (`IsRegularMatrix`).
2. **NIMFA vector fields, basic reproduction number, and trajectories**:
   - Heterogeneous and homogeneous NIMFA vector fields (`nimfaField`, `homogeneousNimfaField`),
     local Lipschitz bounds, basic reproduction number $R_0 = \rho(S^{-1} B)$
     (`nimfaBasicReproductionNumber`), and trajectory predicates (`IsNimfaSolutionOn`,
     `IsNimfaSolution`).
   - Uniqueness of NIMFA trajectories via Grönwall's inequality (`eq_of_isNimfaSolution_Ioo`,
     `eqOn_of_isNimfaSolutionOn_Ici`), forward invariance of the physical state cube $[0, 1]^N$
     (`mem_Icc_of_isNimfaSolution_Ioo`), and global existence and uniqueness on compact intervals
     $[a, b]$ (`exists_nimfa_trajectory_Icc`) and rays $[a, \infty)$
     (`exists_nimfa_trajectory_Ici`).
3. **Node partition carrier**:
   - Partitions $\pi = \{\mathcal{N}_1, \dots, \mathcal{N}_r\}$ of `{1, ..., N}` (`NodePartition`,
     wrapping `PaperLib`'s `Matrix.IsNodePartition`), cell-membership map `cellOf`,
     canonical representatives `rep`, and finite-sum partition decompositions.

## Main declarations

* `Papers.«arxiv-2102.13151».allOnesVec`, `Papers.«arxiv-2102.13151».diagVecMul`,
  `Papers.«arxiv-2102.13151».curingMatrix`, `Papers.«arxiv-2102.13151».IsRegularMatrix`
* `Papers.«arxiv-2102.13151».nimfaField`, `Papers.«arxiv-2102.13151».homogeneousNimfaField`,
  `Papers.«arxiv-2102.13151».nimfaBasicReproductionNumber`
* `Papers.«arxiv-2102.13151».IsNimfaSolutionOn`, `Papers.«arxiv-2102.13151».IsNimfaSolution`
* `Papers.«arxiv-2102.13151».eq_of_isNimfaSolution_Ioo`,
  `Papers.«arxiv-2102.13151».mem_Icc_of_isNimfaSolution_Ioo`,
  `Papers.«arxiv-2102.13151».exists_nimfa_trajectory_Icc`,
  `Papers.«arxiv-2102.13151».exists_nimfa_trajectory_Ici`
* `Papers.«arxiv-2102.13151».NodePartition`

## Source correspondence

* `\label{NIMFA_continuous}`, `\label{NIMFA_stacked}` (`main.tex:59-73`):
  `nimfaField`, `nimfaField_apply`, `nimfaField_eq_sub_diagVecMul`, `IsNimfaSolutionOn`,
  `IsNimfaSolution`, `mem_Icc_of_isNimfaSolution_Ioo`, `exists_nimfa_trajectory_Icc`,
  `exists_nimfa_trajectory_Ici`
* `\label{NIMFA_continuous_homogeneous}` (`main.tex:74-77`): `homogeneousNimfaField`,
  `homogeneousNimfaField_apply`, `homogeneousNimfaField_eq`
* `\label{R_0_NIMFA_def}` (`main.tex:80-83`): `nimfaBasicReproductionNumber`,
  `nimfaBasicReproductionNumber_nonneg`
* `\label{asdafsdfseddasss}` (`main.tex:482-486`): `IsRegularMatrix`
* Section 2 (`main.tex:175-181`): `NodePartition`

## Formalization notes

None in the definitions and results of this module.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix Filter
open scoped RealInnerProductSpace Topology NNReal

/-! ### Vector and matrix helpers on `EuclideanSpace ℝ (Fin N)` -/

/-- The all-ones vector $u = (1, \dots, 1)^T \in \mathbb{R}^N$. -/
def allOnesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))

theorem allOnesVec_def (N : ℕ) :
    allOnesVec N = WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem allOnesVec_apply (N : ℕ) (i : Fin N) : allOnesVec N i = 1 := by rfl

/-- The squared Euclidean norm of the all-ones vector in $\mathbb{R}^N$ equals $N$. -/
theorem norm_allOnesVec_sq (N : ℕ) : ‖allOnesVec N‖ ^ 2 = (N : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp

/-- Entrywise multiplication $\mathrm{diag}(x) y$ of two vectors in $\mathbb{R}^N$. -/
def diagVecMul {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

theorem diagVecMul_def {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x y = WithLp.toLp 2 (fun i ↦ x i * y i) := by rfl

@[simp, grind =]
theorem diagVecMul_apply {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    diagVecMul x y i = x i * y i := by rfl

/-- Entrywise vector multiplication is commutative: $\mathrm{diag}(x) y = \mathrm{diag}(y) x$. -/
theorem diagVecMul_comm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x y = diagVecMul y x := by ext i; simp [mul_comm]

/-- Entrywise vector multiplication is associative. -/
theorem diagVecMul_assoc {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    diagVecMul (diagVecMul x y) z = diagVecMul x (diagVecMul y z) := by ext i; simp [mul_assoc]

/-- Entrywise vector multiplication distributes over addition in the right argument. -/
theorem diagVecMul_add {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x (y + z) = diagVecMul x y + diagVecMul x z := by ext i; simp [mul_add]

/-- Entrywise vector multiplication distributes over addition in the left argument. -/
theorem add_diagVecMul {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    diagVecMul (x + y) z = diagVecMul x z + diagVecMul y z := by ext i; simp [add_mul]

/-- Entrywise vector multiplication distributes over subtraction in the right argument. -/
theorem diagVecMul_sub {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x (y - z) = diagVecMul x y - diagVecMul x z := by ext i; simp [mul_sub]

/-- Entrywise vector multiplication distributes over subtraction in the left argument. -/
theorem sub_diagVecMul {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    diagVecMul (x - y) z = diagVecMul x z - diagVecMul y z := by ext i; simp [sub_mul]

/-- Entrywise vector multiplication is compatible with scalar multiplication on the right. -/
theorem diagVecMul_smul {N : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x (c • y) = c • diagVecMul x y := by ext i; simp [mul_left_comm]

/-- Entrywise vector multiplication is compatible with scalar multiplication on the left. -/
theorem smul_diagVecMul {N : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    diagVecMul (c • x) y = c • diagVecMul x y := by ext i; simp [mul_assoc]

@[simp]
theorem diagVecMul_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x 0 = 0 := by ext i; simp

@[simp]
theorem zero_diagVecMul {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    diagVecMul 0 x = 0 := by ext i; simp

@[simp]
theorem diagVecMul_allOnesVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    diagVecMul x (allOnesVec N) = x := by ext i; simp

@[simp]
theorem allOnesVec_diagVecMul {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    diagVecMul (allOnesVec N) x = x := by ext i; simp

/-- Entrywise multiplication is self-adjoint with respect to the Euclidean inner product. -/
theorem inner_diagVecMul_left {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    ⟪diagVecMul x y, z⟫ = ⟪y, diagVecMul x z⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagVecMul_apply]
  congr 1
  ext i
  ring

/-- Symmetry of `diagVecMul` in the second slot of the Euclidean inner product. -/
theorem inner_diagVecMul_right {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    ⟪x, diagVecMul y z⟫ = ⟪diagVecMul y x, z⟫ :=
  (inner_diagVecMul_left y x z).symm

/-- Submultiplicativity of entrywise multiplication in the Euclidean norm:
$\|\mathrm{diag}(x) y\|_2 \le \|x\|_2 \|y\|_2$. -/
theorem norm_diagVecMul_le {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ‖diagVecMul x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq (diagVecMul x y), EuclideanSpace.real_norm_sq_eq y,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [diagVecMul_apply, mul_pow]
  have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (norm_nonneg x)).mpr hle
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Action of a diagonal matrix on `EuclideanSpace ℝ (Fin N)` agrees with `diagVecMul`. -/
theorem toEuclideanLin_diagonal {N : ℕ} (d : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    (Matrix.diagonal d).toEuclideanLin v = diagVecMul (WithLp.toLp 2 d) v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Componentwise evaluation of `B.toEuclideanLin v`. -/
private theorem toEuclideanLin_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    B.toEuclideanLin v i = ∑ j : Fin N, B i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Self-adjointness of a symmetric real matrix with respect to the Euclidean inner product. -/
theorem inner_toEuclideanLin_left_of_isSymm {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪B.toEuclideanLin u, v⟫ = ⟪u, B.toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : B j i = B i j := congr_fun (congr_fun hB i) j
  rw [hji]
  ring

/-- The diagonal curing rate matrix $S = \mathrm{diag}(\delta_1, \dots, \delta_N)$. -/
def curingMatrix {N : ℕ} (δ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal δ

theorem curingMatrix_def {N : ℕ} (δ : Fin N → ℝ) :
    curingMatrix δ = Matrix.diagonal δ := by rfl

@[simp, grind =]
theorem curingMatrix_apply {N : ℕ} (δ : Fin N → ℝ) (i j : Fin N) :
    curingMatrix δ i j = if i = j then δ i else 0 := by
  rw [curingMatrix_def, Matrix.diagonal_apply]

/-- Diagonal entries of the curing rate matrix $S = \mathrm{diag}(\delta)$ equal $\delta_i$. -/
theorem curingMatrix_apply_same {N : ℕ} (δ : Fin N → ℝ) (i : Fin N) :
    curingMatrix δ i i = δ i := Matrix.diagonal_apply_eq δ i

/-- Off-diagonal entries of the curing rate matrix $S = \mathrm{diag}(\delta)$ vanish. -/
theorem curingMatrix_apply_ne {N : ℕ} (δ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    curingMatrix δ i j = 0 := Matrix.diagonal_apply_ne δ h

/-- The curing rate matrix $S = \mathrm{diag}(\delta)$ is symmetric. -/
theorem isSymm_curingMatrix {N : ℕ} (δ : Fin N → ℝ) :
    (curingMatrix δ).IsSymm := Matrix.isSymm_diagonal δ

/-- Componentwise evaluation of `(curingMatrix δ).toEuclideanLin v`. -/
theorem toEuclideanLin_curingMatrix_apply {N : ℕ} (δ : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (curingMatrix δ).toEuclideanLin v i = δ i * v i := by
  rw [curingMatrix_def, toEuclideanLin_diagonal, diagVecMul_apply]

/-- Inverse of the diagonal curing rate matrix $S = \mathrm{diag}(\delta)$ when all
$\delta_i \ne 0$: $S^{-1} = \mathrm{diag}(\delta_1^{-1}, \dots, \delta_N^{-1})$. -/
theorem inv_curingMatrix {N : ℕ} {δ : Fin N → ℝ} (hδ : ∀ i, δ i ≠ 0) :
    (curingMatrix δ)⁻¹ = Matrix.diagonal (fun i ↦ (δ i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [curingMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hδ i)

/-- Row-regularity of an $N \times N$ infection rate matrix $B$: all rows have equal sum
$\sum_{k=1}^N \beta_{ik} = \sum_{k=1}^N \beta_{jk}$. -/
def IsRegularMatrix {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, ∑ k : Fin N, B i k = ∑ k : Fin N, B j k

theorem isRegularMatrix_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    IsRegularMatrix B = ∀ i j : Fin N, ∑ k : Fin N, B i k = ∑ k : Fin N, B j k := by rfl

@[simp, grind =]
theorem isRegularMatrix_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    IsRegularMatrix B ↔ ∀ i j : Fin N, ∑ k : Fin N, B i k = ∑ k : Fin N, B j k := by rfl

/-! ### Section 1: NIMFA epidemic model, basic reproduction number, and trajectories -/

/-- The $N$-Intertwined Mean-Field Approximation (NIMFA) vector field
$f_{\mathrm{NIMFA}}(v) = -S v + \mathrm{diag}(u - v) B v$ on $\mathbb{R}^N$. -/
noncomputable def nimfaField {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -(curingMatrix δ).toEuclideanLin v + diagVecMul (allOnesVec N - v) (B.toEuclideanLin v)

theorem nimfaField_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    nimfaField δ B v =
      -(curingMatrix δ).toEuclideanLin v + diagVecMul (allOnesVec N - v) (B.toEuclideanLin v) := by
  rfl

/-- Componentwise formula for the NIMFA vector field:
$(f_{\mathrm{NIMFA}}(v))_i = -\delta_i v_i + (1 - v_i) \sum_{j=1}^N \beta_{ij} v_j$. -/
@[simp, grind =]
theorem nimfaField_apply {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    nimfaField δ B v i = -δ i * v i + (1 - v i) * ∑ j : Fin N, B i j * v j := by
  rw [nimfaField_def, PiLp.add_apply, PiLp.neg_apply, toEuclideanLin_curingMatrix_apply,
    diagVecMul_apply, PiLp.sub_apply, allOnesVec_apply, toEuclideanLin_apply, neg_mul]

/-- The all-healthy state $v = 0$ is an equilibrium of NIMFA. -/
@[simp]
theorem nimfaField_zero {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    nimfaField δ B 0 = 0 := by ext i; simp

/-- Decomposition of the NIMFA vector field into linear and quadratic parts:
$f_{\mathrm{NIMFA}}(v) = (B - S) v - \mathrm{diag}(v) B v$. -/
theorem nimfaField_eq_sub_diagVecMul {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    nimfaField δ B v =
      B.toEuclideanLin v - (curingMatrix δ).toEuclideanLin v -
        diagVecMul v (B.toEuclideanLin v) := by
  rw [nimfaField_def, sub_diagVecMul, allOnesVec_diagVecMul]; abel

/-- Local Lipschitz bound on the NIMFA vector field on any Euclidean ball of radius $R \ge 0$. -/
theorem norm_nimfaField_sub_le {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    {R : ℝ} (hR : 0 ≤ R) {u w : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R) :
    let B_CLM := B.toEuclideanLin.toContinuousLinearMap
    let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
    ‖nimfaField δ B u - nimfaField δ B w‖ ≤
      (‖B_CLM‖ + ‖S_CLM‖ + 2 * R * ‖B_CLM‖) * ‖u - w‖ := by
  intro B_CLM S_CLM
  have hquad : diagVecMul u (B.toEuclideanLin u) - diagVecMul w (B.toEuclideanLin w) =
      diagVecMul (u - w) (B.toEuclideanLin u) + diagVecMul w (B.toEuclideanLin (u - w)) := by
    rw [sub_diagVecMul, map_sub, diagVecMul_sub]; abel
  have hdiff : nimfaField δ B u - nimfaField δ B w =
      B_CLM (u - w) - S_CLM (u - w) -
        (diagVecMul (u - w) (B_CLM u) + diagVecMul w (B_CLM (u - w))) := by
    simp only [B_CLM, S_CLM, LinearMap.coe_toContinuousLinearMap', nimfaField_eq_sub_diagVecMul]
    rw [← hquad, map_sub, map_sub]; abel
  rw [hdiff]
  have h1 : ‖B_CLM (u - w)‖ ≤ ‖B_CLM‖ * ‖u - w‖ := B_CLM.le_opNorm (u - w)
  have h2 : ‖S_CLM (u - w)‖ ≤ ‖S_CLM‖ * ‖u - w‖ := S_CLM.le_opNorm (u - w)
  have h3 : ‖diagVecMul (u - w) (B_CLM u)‖ ≤ R * ‖B_CLM‖ * ‖u - w‖ := by
    calc ‖diagVecMul (u - w) (B_CLM u)‖
      _ ≤ ‖u - w‖ * ‖B_CLM u‖ := norm_diagVecMul_le (u - w) (B_CLM u)
      _ ≤ ‖u - w‖ * (‖B_CLM‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (B_CLM.le_opNorm u) (norm_nonneg _)
      _ ≤ ‖u - w‖ * (‖B_CLM‖ * R) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (norm_nonneg _)
      _ = R * ‖B_CLM‖ * ‖u - w‖ := by ring
  have h4 : ‖diagVecMul w (B_CLM (u - w))‖ ≤ R * ‖B_CLM‖ * ‖u - w‖ := by
    calc ‖diagVecMul w (B_CLM (u - w))‖
      _ ≤ ‖w‖ * ‖B_CLM (u - w)‖ := norm_diagVecMul_le w (B_CLM (u - w))
      _ ≤ R * (‖B_CLM‖ * ‖u - w‖) :=
          mul_le_mul hw (B_CLM.le_opNorm (u - w)) (norm_nonneg _) hR
      _ = R * ‖B_CLM‖ * ‖u - w‖ := by ring
  have htri1 := norm_sub_le (B_CLM (u - w) - S_CLM (u - w))
    (diagVecMul (u - w) (B_CLM u) + diagVecMul w (B_CLM (u - w)))
  have htri2 := norm_sub_le (B_CLM (u - w)) (S_CLM (u - w))
  have htri3 := norm_add_le (diagVecMul (u - w) (B_CLM u)) (diagVecMul w (B_CLM (u - w)))
  linarith

/-- The homogeneous NIMFA vector field with uniform curing rate $\delta$, infection rate $\beta$,
and adjacency matrix $A$: $f(v) = -\delta v + \beta \mathrm{diag}(u - v) A v$. -/
noncomputable def homogeneousNimfaField {N : ℕ} (δ β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  nimfaField (fun _ ↦ δ) (β • A) v

theorem homogeneousNimfaField_def {N : ℕ} (δ β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    homogeneousNimfaField δ β A v = nimfaField (fun _ ↦ δ) (β • A) v := by rfl

@[simp, grind =]
theorem homogeneousNimfaField_apply {N : ℕ} (δ β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    homogeneousNimfaField δ β A v i =
      -δ * v i + β * (1 - v i) * ∑ j : Fin N, A i j * v j := by
  simp only [homogeneousNimfaField_def, nimfaField_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Matrix-vector form of the homogeneous NIMFA vector field:
$f(v) = -\delta v + \beta \mathrm{diag}(u - v) A v$. -/
theorem homogeneousNimfaField_eq {N : ℕ} (δ β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    homogeneousNimfaField δ β A v =
      -δ • v + β • diagVecMul (allOnesVec N - v) (A.toEuclideanLin v) := by
  ext i
  simp only [homogeneousNimfaField_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    diagVecMul_apply, PiLp.sub_apply, allOnesVec_apply, toEuclideanLin_apply]
  ring

/-- The basic reproduction number $R_0 = \rho(S^{-1} B)$ of NIMFA, defined as the real-valued
spectral radius of $S^{-1} B$ over $\mathbb{C}$. -/
noncomputable def nimfaBasicReproductionNumber {N : ℕ} (δ : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (spectralRadius ℂ (((curingMatrix δ)⁻¹ * B).map Complex.ofReal)).toReal

theorem nimfaBasicReproductionNumber_def {N : ℕ} (δ : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    nimfaBasicReproductionNumber δ B =
      (spectralRadius ℂ (((curingMatrix δ)⁻¹ * B).map Complex.ofReal)).toReal := by rfl

/-- The basic reproduction number $R_0 = \rho(S^{-1} B)$ is always nonnegative. -/
theorem nimfaBasicReproductionNumber_nonneg {N : ℕ} (δ : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ nimfaBasicReproductionNumber δ B := by
  rw [nimfaBasicReproductionNumber_def]; exact ENNReal.toReal_nonneg

/-- A trajectory $v : \mathbb{R} \to \mathbb{R}^N$ is a solution of NIMFA on a time domain $s$ if
it has derivative $f_{\mathrm{NIMFA}}(v(t))$ within $s$ at every $t \in s$. -/
def IsNimfaSolutionOn {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt v (nimfaField δ B (v t)) s t

theorem isNimfaSolutionOn_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) (s : Set ℝ) :
    IsNimfaSolutionOn δ B v s = ∀ t ∈ s, HasDerivWithinAt v (nimfaField δ B (v t)) s t := by rfl

@[simp, grind =]
theorem isNimfaSolutionOn_iff {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) (s : Set ℝ) :
    IsNimfaSolutionOn δ B v s ↔ ∀ t ∈ s, HasDerivWithinAt v (nimfaField δ B (v t)) s t := by rfl

/-- Any NIMFA solution on $s$ is continuous on $s$. -/
theorem IsNimfaSolutionOn.continuousOn {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ} (hv : IsNimfaSolutionOn δ B v s) :
    ContinuousOn v s := fun t ht ↦ (hv t ht).continuousWithinAt

/-- Restriction of a NIMFA solution on $s$ to a subset $s' \subseteq s$. -/
theorem IsNimfaSolutionOn.mono {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {s s' : Set ℝ} (hv : IsNimfaSolutionOn δ B v s)
    (hss' : s' ⊆ s) : IsNimfaSolutionOn δ B v s' := fun t ht ↦ (hv t (hss' ht)).mono hss'

/-- A NIMFA solution on $[a, b]$ has two-sided derivative $f_{\mathrm{NIMFA}}(v(t))$ on $(a, b)$. -/
theorem IsNimfaSolutionOn.hasDerivAt_Ioo {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hv : IsNimfaSolutionOn δ B v (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt v (nimfaField δ B (v t)) t :=
  (hv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A NIMFA solution on $[a, \infty)$ has two-sided derivative $f_{\mathrm{NIMFA}}(v(t))$ on
$(a, \infty)$. -/
theorem IsNimfaSolutionOn.hasDerivAt_Ioi {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ} (hv : IsNimfaSolutionOn δ B v (Ici a))
    {t : ℝ} (ht : t ∈ Ioi a) :
    HasDerivAt v (nimfaField δ B (v t)) t :=
  (hv t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)

/-- A trajectory $v : \mathbb{R} \to \mathbb{R}^N$ is a global solution of NIMFA if it satisfies
$\frac{dv(t)}{dt} = f_{\mathrm{NIMFA}}(v(t))$ for all $t \in \mathbb{R}$. -/
def IsNimfaSolution {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ t, HasDerivAt v (nimfaField δ B (v t)) t

theorem isNimfaSolution_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsNimfaSolution δ B v = ∀ t, HasDerivAt v (nimfaField δ B (v t)) t := by rfl

@[simp, grind =]
theorem isNimfaSolution_iff {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsNimfaSolution δ B v ↔ ∀ t, HasDerivAt v (nimfaField δ B (v t)) t := by rfl

/-- A global NIMFA solution restricts to a NIMFA solution on any subset $s \subseteq \mathbb{R}$. -/
theorem IsNimfaSolution.isNimfaSolutionOn {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolution δ B v) (s : Set ℝ) :
    IsNimfaSolutionOn δ B v s := fun t _ ↦ (hv t).hasDerivWithinAt

/-- Any global NIMFA solution is continuous on $\mathbb{R}$. -/
theorem IsNimfaSolution.continuous {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolution δ B v) :
    Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt

/-! ### Uniqueness, $[0, 1]^N$ forward invariance, and global existence of NIMFA solutions -/

/-- The smooth positive-part square $s \mapsto (\max(s, 0))^2$ has derivative $2 \max(s, 0)$ at
every $s \in \mathbb{R}$. -/
theorem hasDerivAt_max_zero_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hnhds : (fun x : ℝ ↦ max x 0 ^ 2) =ᶠ[𝓝 s] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      simp [max_eq_right hx.le]
    rw [max_eq_right hs.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hnhds
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _))
          (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hnhds : (fun x : ℝ ↦ max x 0 ^ 2) =ᶠ[𝓝 s] (fun x : ℝ ↦ x ^ 2) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      simp [max_eq_left hx.le]
    rw [max_eq_left hs.le]
    exact (by convert hasDerivAt_pow 2 s using 1; ring :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s).congr_of_eventuallyEq hnhds

private theorem projIcc_zero_one_eq (x : ℝ) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) =
      if x < 0 then 0 else if x ≤ 1 then x else 1 := by
  rw [Set.coe_projIcc]
  split_ifs with hx0 hx1
  · rw [min_eq_right (by linarith), max_eq_left hx0.le]
  · rw [min_eq_right hx1, max_eq_right (not_lt.mp hx0)]
  · rw [min_eq_left (not_le.mp hx1).le, max_eq_right zero_le_one]

private theorem hasDerivAt_dist_Icc_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) ^ 2)
      (2 * (s - (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ))) s := by
  have heq : (fun x : ℝ ↦ (x - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) ^ 2) =
      fun x : ℝ ↦ max (-x) 0 ^ 2 + max (x - 1) 0 ^ 2 := by
    ext x
    rw [projIcc_zero_one_eq]
    split_ifs with hx0 hx1
    · rw [max_eq_left (by linarith : 0 ≤ -x), max_eq_right (by linarith : x - 1 ≤ 0)]; ring
    · rw [max_eq_right (by linarith : -x ≤ 0), max_eq_right (by linarith : x - 1 ≤ 0)]; ring
    · rw [max_eq_right (by linarith : -x ≤ 0), max_eq_left (by linarith : 0 ≤ x - 1)]; ring
  have hd1 : HasDerivAt (fun x : ℝ ↦ max (-x) 0 ^ 2) (2 * max (-s) 0 * -1) s := by
    change HasDerivAt ((fun y : ℝ ↦ max y 0 ^ 2) ∘ fun x : ℝ ↦ -x) (2 * max (-s) 0 * -1) s
    exact (hasDerivAt_max_zero_sq (-s)).comp s (hasDerivAt_id' s).neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ max (x - 1) 0 ^ 2) (2 * max (s - 1) 0 * 1) s := by
    change HasDerivAt ((fun y : ℝ ↦ max y 0 ^ 2) ∘ fun x : ℝ ↦ x - 1) (2 * max (s - 1) 0 * 1) s
    exact (hasDerivAt_max_zero_sq (s - 1)).comp s ((hasDerivAt_id' s).sub_const 1)
  have hval : 2 * max (-s) 0 * -1 + 2 * max (s - 1) 0 * 1 =
      2 * (s - (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) := by
    rw [projIcc_zero_one_eq]
    split_ifs with hs0 hs1
    · rw [max_eq_left (by linarith : 0 ≤ -s), max_eq_right (by linarith : s - 1 ≤ 0)]; ring
    · rw [max_eq_right (by linarith : -s ≤ 0), max_eq_right (by linarith : s - 1 ≤ 0)]; ring
    · rw [max_eq_right (by linarith : -s ≤ 0), max_eq_left (by linarith : 0 ≤ s - 1)]; ring
  rw [heq, ← hval]
  exact hd1.add hd2

private theorem norm_clampCube_le_sqrt {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖ODE.clampCube zero_le_one x‖ ≤ Real.sqrt N := by
  have hmem := (ODE.mem_boxCube_iff).mp (ODE.clampCube_mem_boxCube zero_le_one x)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc (∑ i : Fin N, (ODE.clampCube zero_le_one x i) ^ 2)
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [(hmem i).1, (hmem i).2]
    _ = N := by simp

private theorem hasDerivAt_clamp_dist_sq {N : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin N)}
    {v' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ ‖v s - ODE.clampCube zero_le_one (v s)‖ ^ 2)
      (2 * ⟪v t - ODE.clampCube zero_le_one (v t), v'⟫) t := by
  have hE_eq (s : ℝ) : ‖v s - ODE.clampCube zero_le_one (v s)‖ ^ 2 =
      ∑ i : Fin N, (v s i - (Set.projIcc (0 : ℝ) 1 zero_le_one (v s i) : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, ODE.clampCube_apply]
  have hsum : HasDerivAt (fun s ↦ ‖v s - ODE.clampCube zero_le_one (v s)‖ ^ 2)
      (∑ i : Fin N, 2 * (v t i - (Set.projIcc (0 : ℝ) 1 zero_le_one (v t i) : ℝ)) * v' i) t := by
    rw [funext hE_eq]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hvi : HasDerivAt (fun s ↦ v s i) (v' i) t := by
      change HasDerivAt (EuclideanSpace.proj i ∘ v) (EuclideanSpace.proj i v') t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hv
    exact (hasDerivAt_dist_Icc_sq (v t i)).comp t hvi
  refine hsum.congr_deriv ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ODE.clampCube_apply]; ring

private theorem inner_sub_clamp_nimfaField_clamp_nonpos {N : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x - ODE.clampCube zero_le_one x, nimfaField δ B (ODE.clampCube zero_le_one x)⟫ ≤ 0 := by
  let y := ODE.clampCube zero_le_one x
  have hy_mem : ∀ j, 0 ≤ y j ∧ y j ≤ 1 :=
    (ODE.mem_boxCube_iff (x := y)).mp (ODE.clampCube_mem_boxCube zero_le_one x)
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  have hyi_def : y i = if x i < 0 then 0 else if x i ≤ 1 then x i else 1 := by
    rw [ODE.clampCube_apply zero_le_one x i, projIcc_zero_one_eq]
  split_ifs at hyi_def with hlt hle1
  · have hfy : 0 ≤ nimfaField δ B y i := by
      rw [nimfaField_apply, hyi_def]
      have hsum : 0 ≤ ∑ j : Fin N, B i j * y j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hy_mem j).1
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hfy (by linarith)
  · rw [hyi_def, sub_self, mul_zero]
  · have hfy : nimfaField δ B y i ≤ 0 := by
      rw [nimfaField_apply, hyi_def]
      linarith [hδ i]
    exact mul_nonpos_of_nonpos_of_nonneg hfy (by linarith)

/-- Uniqueness of NIMFA trajectories on $[a, b]$: two continuous curves with the same initial state
at $a$ solving NIMFA on $(a, b)$ coincide throughout $[a, b]$. -/
theorem eq_of_isNimfaSolution_Ioo {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v w : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t)) t)
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (nimfaField δ B (w t)) t)
    (hinit : v a = w a) :
    EqOn v w (Icc a b) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  let R : ℝ := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hvR (t : ℝ) (ht : t ∈ Icc a b) : ‖v t‖ ≤ R :=
    (hR₁ t ht).trans ((le_max_left R₁ R₂).trans (le_max_left _ _))
  have hwR (t : ℝ) (ht : t ∈ Icc a b) : ‖w t‖ ≤ R :=
    (hR₂ t ht).trans ((le_max_right R₁ R₂).trans (le_max_left _ _))
  let B_CLM := B.toEuclideanLin.toContinuousLinearMap
  let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
  let L : ℝ := ‖B_CLM‖ + ‖S_CLM‖ + 2 * R * ‖B_CLM‖
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun t ↦ v t - w t)
    (f' := fun t ↦ nimfaField δ B (v t) - nimfaField δ B (w t))
    (a := a) (b := b) (t₀ := a) (δ := 0) (K := L) (ε := 0)
    ⟨le_rfl, hab⟩ (hv_cont.sub hw_cont)
    (fun t ht ↦ (hv_deriv t ht).sub (hw_deriv t ht))
    (by simp [hinit])
    (fun t ht ↦ by
      rw [add_zero]
      exact norm_nimfaField_sub_le δ B hR (hvR t (Ioo_subset_Icc_self ht))
        (hwR t (Ioo_subset_Icc_self ht)))
  intro t ht
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  simpa only [gronwallBound_ε0_δ0] using hgron t ht

/-- Uniqueness of NIMFA trajectories on $[a, \infty)$: two NIMFA solutions on $[a, \infty)$ with
the same initial state at $a$ coincide for all $t \ge a$. -/
theorem eqOn_of_isNimfaSolutionOn_Ici {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v w : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv : IsNimfaSolutionOn δ B v (Ici a)) (hw : IsNimfaSolutionOn δ B w (Ici a))
    (hinit : v a = w a) :
    EqOn v w (Ici a) := by
  intro t ht
  exact eq_of_isNimfaSolution_Ioo ht (hv.continuousOn.mono Icc_subset_Ici_self)
    (hw.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hv.hasDerivAt_Ioi hs.1) (fun s hs ↦ hw.hasDerivAt_Ioi hs.1) hinit ⟨ht, le_rfl⟩

/-- Forward invariance of $[0, 1]^N$ for NIMFA trajectories when $\delta_i \ge 0$ and
$\beta_{ij} \ge 0$: if $v(a) \in [0, 1]^N$, then $v(t) \in [0, 1]^N$ for all $t \in [a, b]$. -/
theorem mem_Icc_of_isNimfaSolution_Ioo {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hv_cont : ContinuousOn v (Icc a b))
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t)) t)
    (hva : ∀ i, v a i ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc a b, ∀ i, v t i ∈ Icc (0 : ℝ) 1 := by
  let E : ℝ → ℝ := fun t ↦ ‖v t - ODE.clampCube zero_le_one (v t)‖ ^ 2
  have hE_cont : ContinuousOn E (Icc a b) :=
    (continuous_norm.pow 2).comp_continuousOn
      (hv_cont.sub ((ODE.continuous_clampCube zero_le_one).comp_continuousOn hv_cont))
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (2 * ⟪v t - ODE.clampCube zero_le_one (v t), nimfaField δ B (v t)⟫) t :=
    fun t ht ↦ hasDerivAt_clamp_dist_sq (hv_deriv t ht)
  have hE_a : E a = 0 := by
    have hmem : v a ∈ ODE.boxCube (Fin N) 0 1 := (ODE.mem_boxCube_iff).mpr fun i ↦ hva i
    simp [E, ODE.clampCube_eq_self zero_le_one hmem]
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let R : ℝ := max (max R₀ (Real.sqrt N)) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hvR (t : ℝ) (ht : t ∈ Icc a b) : ‖v t‖ ≤ R :=
    (hR₀ t ht).trans ((le_max_left R₀ (Real.sqrt N)).trans (le_max_left _ _))
  have hyR (x : EuclideanSpace ℝ (Fin N)) : ‖ODE.clampCube zero_le_one x‖ ≤ R :=
    (norm_clampCube_le_sqrt x).trans ((le_max_right R₀ (Real.sqrt N)).trans (le_max_left _ _))
  let B_CLM := B.toEuclideanLin.toContinuousLinearMap
  let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
  let L : ℝ := ‖B_CLM‖ + ‖S_CLM‖ + 2 * R * ‖B_CLM‖
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * L) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let y := ODE.clampCube zero_le_one (v t)
    have hinw := inner_sub_clamp_nimfaField_clamp_nonpos hδ hB (v t)
    have hsplit : ⟪v t - y, nimfaField δ B (v t)⟫ =
        ⟪v t - y, nimfaField δ B (v t) - nimfaField δ B y⟫ + ⟪v t - y, nimfaField δ B y⟫ := by
      rw [← inner_add_right, sub_add_cancel]
    have hcs : ⟪v t - y, nimfaField δ B (v t) - nimfaField δ B y⟫ ≤ L * E t := by
      calc ⟪v t - y, nimfaField δ B (v t) - nimfaField δ B y⟫
        _ ≤ ‖v t - y‖ * ‖nimfaField δ B (v t) - nimfaField δ B y‖ := real_inner_le_norm _ _
        _ ≤ ‖v t - y‖ * (L * ‖v t - y‖) := mul_le_mul_of_nonneg_left
            (norm_nimfaField_sub_le δ B hR (hvR t (Ioo_subset_Icc_self ht)) (hyR (v t)))
            (norm_nonneg _)
        _ = L * E t := by ring
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a (fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht
  have heq : v t = ODE.clampCube zero_le_one (v t) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hE_zero ht)))
  rw [heq]
  exact (ODE.mem_boxCube_iff).mp (ODE.clampCube_mem_boxCube zero_le_one (v t))

/-- Global existence of a NIMFA trajectory in $[0, 1]^N$ on any compact interval $[a, b]$
($a \le b$) from any initial viral state $v_0 \in [0, 1]^N$ when $\delta_i \ge 0$ and
$\beta_{ij} \ge 0$. -/
theorem exists_nimfa_trajectory_Icc {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    {a b : ℝ} (hab : a ≤ b) {v₀ : EuclideanSpace ℝ (Fin N)}
    (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin N),
      v a = v₀ ∧ IsNimfaSolutionOn δ B v (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ i, v t i ∈ Icc (0 : ℝ) 1 := by
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ nimfaField δ B (ODE.clampCube zero_le_one x)
  let R : ℝ := Real.sqrt N
  have hR : 0 ≤ R := Real.sqrt_nonneg N
  let B_CLM := B.toEuclideanLin.toContinuousLinearMap
  let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
  let L : ℝ≥0 := ⟨‖B_CLM‖ + ‖S_CLM‖ + 2 * R * ‖B_CLM‖, by positivity⟩
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm, g]
    calc ‖nimfaField δ B (ODE.clampCube zero_le_one x) -
            nimfaField δ B (ODE.clampCube zero_le_one y)‖
      _ ≤ (L : ℝ) * ‖ODE.clampCube zero_le_one x - ODE.clampCube zero_le_one y‖ :=
          norm_nimfaField_sub_le δ B hR (norm_clampCube_le_sqrt x) (norm_clampCube_le_sqrt y)
      _ ≤ (L : ℝ) * ‖x - y‖ := by
          gcongr
          simpa [dist_eq_norm] using
            (ODE.lipschitzWith_one_clampCube (ι := Fin N) zero_le_one).dist_le_mul x y
  obtain ⟨v, hv_cont, hva, hv_within, hv_oo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ x ↦ g x) hab
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hg_lip) v₀
  have hv_box : ∀ t ∈ Icc a b, v t ∈ ODE.boxCube (Fin N) 0 1 := by
    let E : ℝ → ℝ := fun t ↦ ‖v t - ODE.clampCube zero_le_one (v t)‖ ^ 2
    have hE_cont : ContinuousOn E (Icc a b) :=
      (continuous_norm.pow 2).comp_continuousOn
        (hv_cont.sub ((ODE.continuous_clampCube zero_le_one).comp_continuousOn hv_cont))
    have hE_deriv : ∀ t ∈ Ioo a b,
        HasDerivAt E (2 * ⟪v t - ODE.clampCube zero_le_one (v t), g (v t)⟫) t :=
      fun t ht ↦ hasDerivAt_clamp_dist_sq (hv_oo t ht)
    have hE_a : E a = 0 := by
      have hmem : v a ∈ ODE.boxCube (Fin N) 0 1 := hva ▸ (ODE.mem_boxCube_iff).mpr hv₀
      simp [E, ODE.clampCube_eq_self zero_le_one hmem]
    have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ 0 * E t := by
      intro t ht
      rw [(hE_deriv t ht).deriv, zero_mul]
      linarith [inner_sub_clamp_nimfaField_clamp_nonpos hδ hB (v t)]
    have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a (fun _ _ ↦ sq_nonneg _) hE_ineq
    intro t ht
    have heq : v t = ODE.clampCube zero_le_one (v t) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hE_zero ht)))
    rw [heq]
    exact ODE.clampCube_mem_boxCube zero_le_one (v t)
  refine ⟨v, hva, fun t ht ↦ ?_, fun t ht i ↦ (ODE.mem_boxCube_iff.mp (hv_box t ht)) i⟩
  have hgv : g (v t) = nimfaField δ B (v t) := by
    simp only [g, ODE.clampCube_eq_self zero_le_one (hv_box t ht)]
  exact hgv ▸ hv_within t ht

/-- Global existence of a NIMFA trajectory in $[0, 1]^N$ on $[a, \infty)$ from any initial viral
state $v_0 \in [0, 1]^N$ when $\delta_i \ge 0$ and $\beta_{ij} \ge 0$. -/
theorem exists_nimfa_trajectory_Ici {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    (a : ℝ) {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin N),
      v a = v₀ ∧ IsNimfaSolutionOn δ B v (Ici a) ∧
        ∀ t ∈ Ici a, ∀ i, v t i ∈ Icc (0 : ℝ) 1 := by
  have hex (n : ℕ) :=
    exists_nimfa_trajectory_Icc hδ hB (by linarith : a ≤ a + (n + 1 : ℝ)) hv₀
  choose vn hvn_a hvn_sol hvn_mem using hex
  have hagree {m n : ℕ} (hmn : m ≤ n) : EqOn (vn m) (vn n) (Icc a (a + (m + 1 : ℝ))) := by
    have hmn_cast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hsub : Icc a (a + (m + 1 : ℝ)) ⊆ Icc a (a + (n + 1 : ℝ)) :=
      Icc_subset_Icc_right (by linarith)
    exact eq_of_isNimfaSolution_Ioo (by linarith) (hvn_sol m).continuousOn
      ((hvn_sol n).continuousOn.mono hsub)
      (fun t ht ↦ (hvn_sol m).hasDerivAt_Ioo ht)
      (fun t ht ↦ ((hvn_sol n).mono hsub).hasDerivAt_Ioo ht)
      ((hvn_a m).trans (hvn_a n).symm)
  let v : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ vn ⌊t - a⌋₊ t
  have hv_eq_on (n : ℕ) : EqOn v (vn n) (Icc a (a + (n + 1 : ℝ))) := by
    intro t ht
    by_cases hlt : t < a + (n + 1 : ℝ)
    · have hfloor_lt : ⌊t - a⌋₊ < n + 1 :=
        (Nat.floor_lt (sub_nonneg.mpr ht.1)).mpr (by push_cast; linarith)
      have hfloor_le : ⌊t - a⌋₊ ≤ n := Nat.lt_succ_iff.mp hfloor_lt
      have ht_m : t ∈ Icc a (a + (⌊t - a⌋₊ + 1 : ℝ)) :=
        ⟨ht.1, by linarith [Nat.lt_floor_add_one (t - a)]⟩
      exact hagree hfloor_le ht_m
    · have hteq : t = a + (n + 1 : ℝ) := le_antisymm ht.2 (not_lt.mp hlt)
      subst hteq
      have hfloor : ⌊a + (n + 1 : ℝ) - a⌋₊ = n + 1 := by
        rw [add_sub_cancel_left]; exact_mod_cast Nat.floor_natCast (n + 1)
      change vn ⌊a + (n + 1 : ℝ) - a⌋₊ (a + (n + 1 : ℝ)) = vn n (a + (n + 1 : ℝ))
      rw [hfloor]; exact (hagree (Nat.le_succ n) ⟨by linarith, le_rfl⟩).symm
  refine ⟨v, ?_, ?_, ?_⟩
  · have ha0 : a ∈ Icc a (a + ((0 : ℕ) + 1 : ℝ)) := ⟨le_rfl, by norm_num⟩
    rw [hv_eq_on 0 ha0, hvn_a 0]
  · intro t (ht : a ≤ t)
    let n : ℕ := ⌊t - a⌋₊ + 1
    have ht_lt : t < a + (n + 1 : ℝ) := by
      dsimp [n]; push_cast; linarith [Nat.lt_floor_add_one (t - a)]
    have ht_mem : t ∈ Icc a (a + (n + 1 : ℝ)) := ⟨ht, ht_lt.le⟩
    have hd_within : HasDerivWithinAt (vn n) (nimfaField δ B (vn n t))
        (Icc a (a + (n + 1 : ℝ))) t := hvn_sol n t ht_mem
    have hnhds : Icc a (a + (n + 1 : ℝ)) ∈ 𝓝[Ici a] t :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (a + (n + 1 : ℝ)), Iio_mem_nhds ht_lt, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
    have hd_v : HasDerivWithinAt v (nimfaField δ B (v t)) (Icc a (a + (n + 1 : ℝ))) t := by
      rw [hv_eq_on n ht_mem]; exact hd_within.congr (hv_eq_on n) (hv_eq_on n ht_mem)
    exact hd_v.mono_of_mem_nhdsWithin hnhds
  · intro t (ht : a ≤ t) i
    let n : ℕ := ⌊t - a⌋₊
    have ht_mem : t ∈ Icc a (a + (n + 1 : ℝ)) := ⟨ht, by linarith [Nat.lt_floor_add_one (t - a)]⟩
    rw [hv_eq_on n ht_mem]; exact hvn_mem n t ht_mem i

/-! ### Partitions of the node set -/

/-- A partition $\pi = \{\mathcal{N}_1, \dots, \mathcal{N}_r\}$ of the node set
$\mathcal{N} = \{1, \dots, N\}$ into $r$ nonempty pairwise disjoint cells covering all nodes,
wrapping `PaperLib`'s `Matrix.IsNodePartition`. -/
@[ext]
structure NodePartition (N r : ℕ) where
  /-- The $l$-th cell $\mathcal{N}_l \subseteq \{1, \dots, N\}$ of the partition. -/
  cell : Fin r → Finset (Fin N)
  /-- Witness that `cell` satisfies `Matrix.IsNodePartition`. -/
  isNodePartition : Matrix.IsNodePartition cell

namespace NodePartition

variable {N r : ℕ}

/-- Construct a `NodePartition N r` from nonempty pairwise disjoint cells covering every node. -/
def ofCover (cell : Fin r → Finset (Fin N))
    (cell_nonempty : ∀ l : Fin r, (cell l).Nonempty)
    (pairwiseDisjoint : (Set.univ : Set (Fin r)).PairwiseDisjoint cell)
    (cover : ∀ i : Fin N, ∃ l : Fin r, i ∈ cell l) : NodePartition N r where
  cell := cell
  isNodePartition :=
    ⟨cell_nonempty, fun _ _ hne ↦ pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _) hne,
      by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact cover i⟩

@[simp]
theorem ofCover_cell (cell : Fin r → Finset (Fin N))
    (h1 : ∀ l : Fin r, (cell l).Nonempty)
    (h2 : (Set.univ : Set (Fin r)).PairwiseDisjoint cell)
    (h3 : ∀ i : Fin N, ∃ l : Fin r, i ∈ cell l) :
    (ofCover cell h1 h2 h3).cell = cell := by
  rfl

/-- Every cell $\mathcal{N}_l$ is nonempty. -/
theorem cell_nonempty (π : NodePartition N r) (l : Fin r) : (π.cell l).Nonempty :=
  π.isNodePartition.nonempty l

/-- Distinct cells $\mathcal{N}_l$ and $\mathcal{N}_p$ ($l \ne p$) are disjoint. -/
theorem pairwiseDisjoint (π : NodePartition N r) :
    (Set.univ : Set (Fin r)).PairwiseDisjoint π.cell :=
  fun _ _ _ _ hne ↦ π.isNodePartition.pairwise_disjoint hne

/-- Every node $i \in \{1, \dots, N\}$ belongs to some cell $\mathcal{N}_l$. -/
theorem cover (π : NodePartition N r) (i : Fin N) : ∃ l : Fin r, i ∈ π.cell l := by
  obtain ⟨l, hl, _⟩ := π.isNodePartition.exists_unique_mem i
  exact ⟨l, hl⟩

/-- The unique cell index $l \in \{1, \dots, r\}$ such that node $i$ belongs to $\mathcal{N}_l$. -/
noncomputable def cellOf (π : NodePartition N r) (i : Fin N) : Fin r :=
  (π.cover i).choose

theorem cellOf_def (π : NodePartition N r) (i : Fin N) :
    π.cellOf i = (π.cover i).choose := by
  rfl

/-- Every node $i$ belongs to its assigned cell $\mathcal{N}_{\mathrm{cellOf}(i)}$. -/
theorem cellOf_mem (π : NodePartition N r) (i : Fin N) :
    i ∈ π.cell (π.cellOf i) := by
  rw [cellOf_def]
  exact (π.cover i).choose_spec

/-- If a node $i$ belongs to both $\mathcal{N}_l$ and $\mathcal{N}_p$, then $l = p$. -/
theorem eq_of_mem_cell_of_mem_cell (π : NodePartition N r) {l p : Fin r} {i : Fin N}
    (hl : i ∈ π.cell l) (hp : i ∈ π.cell p) : l = p := by
  by_contra hne
  exact Finset.disjoint_left.mp (π.isNodePartition.pairwise_disjoint hne) hl hp

/-- If $i \in \mathcal{N}_l$, then the cell index of $i$ is $l$. -/
theorem cellOf_eq_of_mem (π : NodePartition N r) {l : Fin r} {i : Fin N}
    (hi : i ∈ π.cell l) : π.cellOf i = l :=
  π.eq_of_mem_cell_of_mem_cell (π.cellOf_mem i) hi

@[simp, grind =]
theorem mem_cell_iff_cellOf_eq (π : NodePartition N r) (l : Fin r) (i : Fin N) :
    i ∈ π.cell l ↔ π.cellOf i = l :=
  ⟨π.cellOf_eq_of_mem, fun h ↦ h ▸ π.cellOf_mem i⟩

/-- Filtering all nodes by `π.cellOf k = l` recovers cell `π.cell l`. -/
theorem filter_cellOf_eq (π : NodePartition N r) (l : Fin r) :
    Finset.univ.filter (fun k : Fin N ↦ π.cellOf k = l) = π.cell l := by
  ext k
  simp

/-- Every cell $\mathcal{N}_l$ has positive cardinality $|\mathcal{N}_l| > 0$. -/
theorem card_cell_pos (π : NodePartition N r) (l : Fin r) :
    0 < (π.cell l).card :=
  (π.cell_nonempty l).card_pos

/-- Canonical representative node $i_l \in \mathcal{N}_l$ of the $l$-th cell. -/
noncomputable def rep (π : NodePartition N r) (l : Fin r) : Fin N :=
  (π.cell_nonempty l).choose

theorem rep_def (π : NodePartition N r) (l : Fin r) :
    π.rep l = (π.cell_nonempty l).choose := by
  rfl

/-- The representative node $i_l$ belongs to cell $\mathcal{N}_l$. -/
theorem rep_mem_cell (π : NodePartition N r) (l : Fin r) :
    π.rep l ∈ π.cell l := by
  rw [rep_def]
  exact (π.cell_nonempty l).choose_spec

@[simp, grind =]
theorem cellOf_rep (π : NodePartition N r) (l : Fin r) :
    π.cellOf (π.rep l) = l :=
  π.cellOf_eq_of_mem (π.rep_mem_cell l)

/-- The cell-assignment map `π.cellOf : Fin N → Fin r` is surjective since every cell is
nonempty. -/
theorem cellOf_surjective (π : NodePartition N r) : Function.Surjective π.cellOf :=
  fun l ↦ ⟨π.rep l, π.cellOf_rep l⟩

/-- Summing a function over all nodes decomposes into summing over the cells of the partition. -/
theorem sum_biUnion_cell {M : Type*} [AddCommMonoid M] (π : NodePartition N r) (f : Fin N → M) :
    (∑ l : Fin r, ∑ i ∈ π.cell l, f i) = ∑ i : Fin N, f i :=
  π.isNodePartition.sum_eq_sum_univ f

/-- The sum of cell cardinalities of a partition $\pi$ equals $N$. -/
theorem sum_card_cell (π : NodePartition N r) :
    (∑ l : Fin r, (π.cell l).card) = N :=
  π.isNodePartition.sum_card

end NodePartition

end Papers.arxiv_2102_13151
