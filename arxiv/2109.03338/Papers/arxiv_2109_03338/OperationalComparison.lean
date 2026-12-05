module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2109_03338.MPCFormulation
public import Papers.arxiv_2109_03338.SparseBasisAndCholesky

import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Operational Comparison of Classical and Projected Normal-Equation IPM Solvers

This module formalizes Section 7 (``, lines 572–629) and Figure 1
(``, lines 575–618) of Kai Pfeiffer and Ludovic Righetti
(`arXiv:2109.03338`), comparing the operation counts and structural sparsity of NIPM-MPC
(projected normal equations) and FORCES / FORCESPRO (classical normal equations):

1. **Bound-constraint scaling, full rank, and literal $\Lambda_i \ne 0$ discrepancy**:
   exact diagonal representation `mpcBoundIneqMat_transpose_mul_scaling_mul` for two-sided box
   bounds `mpcBoundIneqMat`, positivity/invertibility/full-rank theorems
   `posDef_bound_ineq_scaling`, `isUnit_bound_ineq_scaling`, `rank_bound_ineq_scaling_eq_card`,
   `rank_bound_ineq_scaling_mpcVarIdx`, exact active-multiplier characterization
   `posDef_bound_ineq_scaling_iff`, and the erratum witness
   `erratum_bound_ineq_nonzero_lam_not_full_rank` showing literal $\Lambda_i \ne 0$ does not
   ensure full rank.
2. **Structural density of $(A_i N)^\top W_i^{-1} \Lambda_i (A_i N)$ under bound constraints**:
   exact inter-stage coupling formula
   `sparseNullBasis_transpose_mul_diagonal_mul_sparseNullBasis_offBlock`, specialization
   `bound_ineq_projected_offBlock`, and concrete witness `bound_ineq_projected_dense_witness` on
   `sampleSparseMPCProblem` showing nonzero intra-stage and inter-stage off-diagonal entries while
   $A_i^\top W_i^{-1} \Lambda_i A_i$ remains strictly diagonal and full rank.
3. **Exact operation counts, invariance, asymptotics, and regime dominance**:
   offline, per-solve, and per-iteration counts (`nipmOfflineQRCase1Ops`–`nipmOfflineProjOps`,
   `nipmOnlineInitAndDualOpsCase1`–`Case3`, `nipmOnlineIterOps`, `forcesOnlineIterOpsDiagonal`,
   `forcesOnlineIterOpsDense`, `denseQPCholeskyOps`), strict monotonicity in $n_u$ for FORCES vs.
   $n_u$-invariance for NIPM-MPC, `Asymptotics.IsBigO` / `IsLittleO` horizon and state-dimension
   bounds, exact algebraic cost differences, break-even regime theorems, and concrete witnesses.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- Bound-constraint scaling & rank: `mpcBoundIneqMat`, `mpcBoundIneqMat_transpose_mul_scaling_mul`,
  `isDiag_bound_ineq_scaling`, `phiMatrix_bound_ineq_diagonal`, `posDef_bound_ineq_scaling`,
  `isUnit_bound_ineq_scaling`, `rank_bound_ineq_scaling_eq_card`,
  `rank_bound_ineq_scaling_mpcVarIdx`, `rank_bound_ineq_scaling_eq_card_active`,
  `posDef_bound_ineq_scaling_iff`, `erratum_bound_ineq_nonzero_lam_not_full_rank`.
- Projected bound-constraint density:
  `sparseNullBasis_transpose_mul_diagonal_mul_sparseNullBasis_offBlock`,
  `bound_ineq_projected_offBlock`, `bound_ineq_projected_dense_witness`.
- Operation counts & complexity: `nipmOfflineQRCase1Ops`, `nipmOfflineQRCase2Ops`,
  `nipmOfflineQRCase2BothQROps`, `nipmOfflineQRCase3Ops`, `nipmOfflineProjOps`,
  `nipmOnlineInitAndDualOpsCase1`, `nipmOnlineInitAndDualOpsCase2`,
  `nipmOnlineInitAndDualOpsCase3`, `nipmOnlineIterOps`, `forcesOnlineIterOpsDiagonal`,
  `forcesOnlineIterOpsDense`, `denseQPCholeskyOps`, `nipmOnlineIterOps_eq_sum_steps`,
  `forcesOnlineIterOpsDiagonal_eq_sum_steps`, `forcesOnlineIterOpsDiagonal_strictMono_nu`,
  `forcesOnlineIterOpsDense_strictMono_nu`, `nipmOnlineIterOps_isBigO_horizon`,
  `forcesOnlineIterOpsDiagonal_isBigO_horizon`, `forcesOnlineIterOpsDense_isBigO_horizon`,
  `nipmOnlineIterOps_isBigO_nx_cube`, `nipmOfflineQRCase3Ops_isBigO_horizon`,
  `nipmOnlineIterOps_isLittleO_denseQPCholeskyOps`,
  `forcesOnlineIterOpsDiagonal_sub_nipmOnlineIterOps`,
  `nipmOnlineIterOps_lt_forcesOnlineIterOpsDiagonal`,
  `forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps`,
  `forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps_of_large_mi`,
  `forcesOnlineIterOpsDense_sub_diagonal`, `forcesOnlineIterOpsDense_sub_nipmOnlineIterOps`,
  `nipmOnlineIterOps_lt_forcesOnlineIterOpsDense`, `opComparison_regime_witness`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 7
(``, lines 572–629) and Figure 1 (``, lines 575–618),
together with the $n_u$-invariance and dense-cost comparisons in Sections 9.1 and 9.3 (lines 698,
750):
- Figure 1 (``, lines 578–614): `nipmOfflineQRCase1Ops`,
  `nipmOfflineQRCase2Ops` (with `nipmOfflineQRCase2BothQROps` reflecting the two $n_x \times n_x$
  QR factorizations of $B_{\hat{u},e}$ and $A_{x,e}$ stated at line 552), `nipmOfflineQRCase3Ops`,
  `nipmOfflineProjOps`, `nipmOnlineInitAndDualOpsCase1`–`Case3`, `nipmOnlineIterOps`,
  `forcesOnlineIterOpsDiagonal`, `forcesOnlineIterOpsDense`.
- Line 622 (density of $(A_i N)^\top W_i^{-1} \Lambda_i (A_i N)$ under pure bound constraints):
  `bound_ineq_projected_offBlock`, `bound_ineq_projected_dense_witness`.
- Lines 624–628, 698, 750 (scaling, $n_u$-invariance, break-even regimes, full-rank bound
  constraints): `forcesOnlineIterOpsDiagonal_strictMono_nu`, `nipmOnlineIterOps_isBigO_horizon`,
  `nipmOnlineIterOps_isLittleO_denseQPCholeskyOps`,
  `nipmOnlineIterOps_lt_forcesOnlineIterOpsDiagonal`,
  `forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps`,
  `nipmOnlineIterOps_lt_forcesOnlineIterOpsDense`, `posDef_bound_ineq_scaling`,
  `rank_bound_ineq_scaling_mpcVarIdx`.

## Formalization Notes

In `mpcIntPt.tex` (`arXiv:2109.03338`), Section 7 (line 628) states
that under bound constraints on states and controls, $A_i^\top W_i^{-1} \Lambda_i A_i$ has full
rank $n$ "(assuming that $\Lambda_i \ne 0$)". Literally, $\Lambda_i \ne 0$ only requires at least
one nonzero dual multiplier coordinate, allowing inactive bounds ($\lambda_{i,j} = 0$) on other
variables and hence rank strictly less than $n$ (`erratum_bound_ineq_nonzero_lam_not_full_rank`
gives a rank-$1 < 2$ counterexample on `MPCVarIdx 1 1 1`). Full rank $n$ holds if and only if each
variable has at least one strictly positive bound multiplier (`posDef_bound_ineq_scaling`,
`posDef_bound_ineq_scaling_iff`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Bound-Constraint Scaling, Full Rank, and Literal `Λ_i ≠ 0` Discrepancy -/

section BoundConstraints

/-- Two-sided bound-constraint matrix `[I; -I]` representing box bounds `y ≥ l` and `-y ≥ -u` on
an index type `ι`. -/
def mpcBoundIneqMat (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℝ :=
  Matrix.fromRows (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `mpcBoundIneqMat`. -/
theorem mpcBoundIneqMat_def (ι : Type*) [DecidableEq ι] :
    mpcBoundIneqMat ι = Matrix.fromRows (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
theorem mpcBoundIneqMat_apply_inl (ι : Type*) [DecidableEq ι] (i j : ι) :
    mpcBoundIneqMat ι (Sum.inl i) j = if i = j then (1 : ℝ) else 0 := by
  simp [mpcBoundIneqMat_def, Matrix.one_apply]

@[simp, grind =]
theorem mpcBoundIneqMat_apply_inr (ι : Type*) [DecidableEq ι] (i j : ι) :
    mpcBoundIneqMat ι (Sum.inr i) j = if i = j then (-1 : ℝ) else 0 := by
  simp [mpcBoundIneqMat_def, Matrix.one_apply]
  split_ifs <;> ring

/-- Exact diagonal form of `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι`.
-/
theorem mpcBoundIneqMat_transpose_mul_scaling_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wI lamI : ι ⊕ ι → ℝ) :
    (mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
        mpcBoundIneqMat ι =
      Matrix.diagonal fun i ↦
        lamI (Sum.inl i) / wI (Sum.inl i) + lamI (Sum.inr i) / wI (Sum.inr i) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  simp_rw [Matrix.transpose_apply, Optimization.InteriorPoint.ipmScalingInvDiag_def,
    Matrix.diagonal_mul, mpcBoundIneqMat_apply_inl, mpcBoundIneqMat_apply_inr]
  have hl :
      (∑ k : ι,
          (if k = i then (1 : ℝ) else 0) *
            ((lamI (Sum.inl k) / wI (Sum.inl k)) * (if k = j then (1 : ℝ) else 0))) =
        if i = j then lamI (Sum.inl i) / wI (Sum.inl i) else 0 := by
    have hsplit : ∀ k : ι,
        (if k = i then (1 : ℝ) else 0) *
          ((lamI (Sum.inl k) / wI (Sum.inl k)) * (if k = j then (1 : ℝ) else 0)) =
        if k = i then
          (lamI (Sum.inl k) / wI (Sum.inl k)) * (if k = j then (1 : ℝ) else 0)
        else 0 := fun k ↦ by split_ifs <;> simp
    simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp
  have hr :
      (∑ k : ι,
          (if k = i then (-1 : ℝ) else 0) *
            ((lamI (Sum.inr k) / wI (Sum.inr k)) * (if k = j then (-1 : ℝ) else 0))) =
        if i = j then lamI (Sum.inr i) / wI (Sum.inr i) else 0 := by
    have hsplit : ∀ k : ι,
        (if k = i then (-1 : ℝ) else 0) *
          ((lamI (Sum.inr k) / wI (Sum.inr k)) * (if k = j then (-1 : ℝ) else 0)) =
        if k = i then
          -(lamI (Sum.inr k) / wI (Sum.inr k) * (if k = j then (-1 : ℝ) else 0))
        else 0 := fun k ↦ by split_ifs <;> simp
    simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  rw [hl, hr]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [hij, Matrix.diagonal_apply_ne]

/-- `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι` is symmetric. -/
theorem isSymm_bound_ineq_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wI lamI : ι ⊕ ι → ℝ) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι).IsSymm := by
  rw [mpcBoundIneqMat_transpose_mul_scaling_mul]
  exact Matrix.isSymm_diagonal _

/-- Off-diagonal entries of `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι`
vanish identically. -/
theorem isDiag_bound_ineq_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wI lamI : ι ⊕ ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι) i j = 0 := by
  rw [mpcBoundIneqMat_transpose_mul_scaling_mul, Matrix.diagonal_apply_ne _ hij]

/-- When `H` is diagonal and `A_i = mpcBoundIneqMat ι`, the barrier matrix
`phiMatrix H A_i wI lamI` is also diagonal. -/
theorem phiMatrix_bound_ineq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (wI lamI : ι ⊕ ι → ℝ) :
    phiMatrix (Matrix.diagonal h) (mpcBoundIneqMat ι) wI lamI =
      Matrix.diagonal fun i ↦
        h i + (lamI (Sum.inl i) / wI (Sum.inl i) + lamI (Sum.inr i) / wI (Sum.inr i)) := by
  rw [phiMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc,
    mpcBoundIneqMat_transpose_mul_scaling_mul, Matrix.diagonal_add]

/-- Positive definiteness of
`(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι` when slacks are positive
and every variable has nonnegative multipliers with at least one active multiplier. -/
theorem posDef_bound_ineq_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wI lamI : ι ⊕ ι → ℝ} (hw : ∀ j, 0 < wI j)
    (hlam : ∀ i, (0 < lamI (Sum.inl i) ∧ 0 ≤ lamI (Sum.inr i)) ∨
      (0 ≤ lamI (Sum.inl i) ∧ 0 < lamI (Sum.inr i))) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι).PosDef := by
  rw [mpcBoundIneqMat_transpose_mul_scaling_mul, Matrix.posDef_diagonal_iff]
  intro i
  rcases hlam i with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact add_pos_of_pos_of_nonneg (div_pos hl (hw (Sum.inl i)))
      (div_nonneg hr (hw (Sum.inr i)).le)
  · exact add_pos_of_nonneg_of_pos (div_nonneg hl (hw (Sum.inl i)).le)
      (div_pos hr (hw (Sum.inr i)))

/-- Exact positive-definiteness characterization for bound-constraint scaling when `wI > 0` and
`lamI ≥ 0`. -/
theorem posDef_bound_ineq_scaling_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wI lamI : ι ⊕ ι → ℝ} (hw : ∀ j, 0 < wI j) (hlam : ∀ j, 0 ≤ lamI j) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
        mpcBoundIneqMat ι).PosDef ↔
      ∀ i, 0 < lamI (Sum.inl i) ∨ 0 < lamI (Sum.inr i) := by
  rw [mpcBoundIneqMat_transpose_mul_scaling_mul, Matrix.posDef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  have h1 : 0 ≤ lamI (Sum.inl i) / wI (Sum.inl i) :=
    div_nonneg (hlam (Sum.inl i)) (hw (Sum.inl i)).le
  have h2 : 0 ≤ lamI (Sum.inr i) / wI (Sum.inr i) :=
    div_nonneg (hlam (Sum.inr i)) (hw (Sum.inr i)).le
  constructor
  · intro hsum
    by_contra hnone
    rw [not_or] at hnone
    have hl0 : lamI (Sum.inl i) = 0 := le_antisymm (not_lt.mp hnone.1) (hlam (Sum.inl i))
    have hr0 : lamI (Sum.inr i) = 0 := le_antisymm (not_lt.mp hnone.2) (hlam (Sum.inr i))
    simp [hl0, hr0] at hsum
  · rintro (hl | hr)
    · exact add_pos_of_pos_of_nonneg (div_pos hl (hw (Sum.inl i))) h2
    · exact add_pos_of_nonneg_of_pos h1 (div_pos hr (hw (Sum.inr i)))

/-- Invertibility of `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι` under
per-variable active multipliers. -/
theorem isUnit_bound_ineq_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wI lamI : ι ⊕ ι → ℝ} (hw : ∀ j, 0 < wI j)
    (hlam : ∀ i, (0 < lamI (Sum.inl i) ∧ 0 ≤ lamI (Sum.inr i)) ∨
      (0 ≤ lamI (Sum.inl i) ∧ 0 < lamI (Sum.inr i))) :
    IsUnit ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι) :=
  (posDef_bound_ineq_scaling hw hlam).isUnit

/-- Full rank `Fintype.card ι` for `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI *
mpcBoundIneqMat ι` under per-variable active multipliers. -/
theorem rank_bound_ineq_scaling_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wI lamI : ι ⊕ ι → ℝ} (hw : ∀ j, 0 < wI j)
    (hlam : ∀ i, (0 < lamI (Sum.inl i) ∧ 0 ≤ lamI (Sum.inr i)) ∨
      (0 ≤ lamI (Sum.inl i) ∧ 0 < lamI (Sum.inr i))) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι).rank = Fintype.card ι :=
  Matrix.rank_of_isUnit _ (isUnit_bound_ineq_scaling hw hlam)

/-- Full rank `T * (nu + nx)` for bound constraints on `MPCVarIdx T nu nx`. -/
theorem rank_bound_ineq_scaling_mpcVarIdx {T nu nx : ℕ}
    {wI lamI : MPCVarIdx T nu nx ⊕ MPCVarIdx T nu nx → ℝ} (hw : ∀ j, 0 < wI j)
    (hlam : ∀ i, (0 < lamI (Sum.inl i) ∧ 0 ≤ lamI (Sum.inr i)) ∨
      (0 ≤ lamI (Sum.inl i) ∧ 0 < lamI (Sum.inr i))) :
    ((mpcBoundIneqMat (MPCVarIdx T nu nx))ᵀ *
        Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
        mpcBoundIneqMat (MPCVarIdx T nu nx)).rank = T * (nu + nx) := by
  rw [rank_bound_ineq_scaling_eq_card hw hlam, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- Exact rank of `(mpcBoundIneqMat ι)ᵀ * ipmScalingInvDiag wI lamI * mpcBoundIneqMat ι` equals
the number of variables with at least one strictly positive multiplier. -/
theorem rank_bound_ineq_scaling_eq_card_active {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wI lamI : ι ⊕ ι → ℝ} (hw : ∀ j, 0 < wI j) (hlam : ∀ j, 0 ≤ lamI j) :
    ((mpcBoundIneqMat ι)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat ι).rank =
      Fintype.card {i : ι // 0 < lamI (Sum.inl i) ∨ 0 < lamI (Sum.inr i)} := by
  classical
  rw [mpcBoundIneqMat_transpose_mul_scaling_mul, Matrix.rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  have h1 : 0 ≤ lamI (Sum.inl i) / wI (Sum.inl i) :=
    div_nonneg (hlam (Sum.inl i)) (hw (Sum.inl i)).le
  have h2 : 0 ≤ lamI (Sum.inr i) / wI (Sum.inr i) :=
    div_nonneg (hlam (Sum.inr i)) (hw (Sum.inr i)).le
  constructor
  · intro hne
    by_contra hnone
    rw [not_or] at hnone
    have hl0 : lamI (Sum.inl i) = 0 := le_antisymm (not_lt.mp hnone.1) (hlam (Sum.inl i))
    have hr0 : lamI (Sum.inr i) = 0 := le_antisymm (not_lt.mp hnone.2) (hlam (Sum.inr i))
    exact hne (by simp [hl0, hr0])
  · rintro (hl | hr)
    · exact (add_pos_of_pos_of_nonneg (div_pos hl (hw (Sum.inl i))) h2).ne'
    · exact (add_pos_of_nonneg_of_pos h1 (div_pos hr (hw (Sum.inr i)))).ne'

/-- Counterexample witnessing that literal `Λ_i ≠ 0` (`Matrix.diagonal lamI ≠ 0`) is insufficient
for full rank of `A_iᵀ W_i⁻¹ Λ_i A_i` under bound constraints: on `MPCVarIdx 1 1 1` (dimension 2),
activating only a single control bound gives `lamI ≠ 0` and `Matrix.diagonal lamI ≠ 0` while the
scaling matrix has rank `1 < 2`, is singular, and is not positive definite. -/
theorem erratum_bound_ineq_nonzero_lam_not_full_rank :
    ∃ (wI lamI : MPCVarIdx 1 1 1 ⊕ MPCVarIdx 1 1 1 → ℝ),
      (∀ j, 0 < wI j) ∧ (∀ j, 0 ≤ lamI j) ∧
      Matrix.diagonal lamI ≠ 0 ∧ lamI ≠ 0 ∧
      let M := (mpcBoundIneqMat (MPCVarIdx 1 1 1))ᵀ *
        Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
        mpcBoundIneqMat (MPCVarIdx 1 1 1)
      M.rank = 1 ∧ Fintype.card (MPCVarIdx 1 1 1) = 2 ∧
        M.rank < Fintype.card (MPCVarIdx 1 1 1) ∧ ¬ IsUnit M ∧ ¬ M.PosDef := by
  let wI : MPCVarIdx 1 1 1 ⊕ MPCVarIdx 1 1 1 → ℝ := fun _ ↦ 1
  let j0 : MPCVarIdx 1 1 1 ⊕ MPCVarIdx 1 1 1 := Sum.inl (0, Sum.inl 0)
  let lamI : MPCVarIdx 1 1 1 ⊕ MPCVarIdx 1 1 1 → ℝ := fun j ↦ if j = j0 then 1 else 0
  have hw : ∀ j, 0 < wI j := fun _ ↦ zero_lt_one
  have hlam : ∀ j, 0 ≤ lamI j := fun j ↦ by dsimp [lamI]; split_ifs <;> norm_num
  have hlam_ne : lamI ≠ 0 := fun h ↦ by
    have h0 := congrFun h j0
    simp [lamI] at h0
  have hdiag_ne : Matrix.diagonal lamI ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun A ↦ A j0 j0) h
    simp [lamI] at h0
  let M := (mpcBoundIneqMat (MPCVarIdx 1 1 1))ᵀ *
    Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
    mpcBoundIneqMat (MPCVarIdx 1 1 1)
  have hcard2 : Fintype.card (MPCVarIdx 1 1 1) = 2 := by
    simp [Fintype.card_prod, Fintype.card_sum]
  have hrank : M.rank = 1 := by
    rw [show M = (mpcBoundIneqMat (MPCVarIdx 1 1 1))ᵀ *
      Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
      mpcBoundIneqMat (MPCVarIdx 1 1 1) from rfl]
    rw [rank_bound_ineq_scaling_eq_card_active hw hlam]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨(0, Sum.inl 0), Or.inl (by simp [lamI, j0])⟩, ?_⟩
    rintro ⟨⟨k, sk⟩, hact⟩
    apply Subtype.ext
    apply Prod.ext
    · fin_cases k; rfl
    · fin_cases k
      rcases sk with a | a
      · fin_cases a; rfl
      · fin_cases a
        exfalso
        rcases hact with h1 | h2
        · simp [lamI, j0] at h1
        · simp [lamI, j0] at h2
  have hnot_unit : ¬ IsUnit M := fun hu ↦ by
    have hfull := Matrix.rank_of_isUnit M hu
    rw [hrank, hcard2] at hfull
    omega
  have hnot_pd : ¬ M.PosDef := fun hpd ↦ hnot_unit hpd.isUnit
  have hlt : M.rank < Fintype.card (MPCVarIdx 1 1 1) := by
    rw [hrank, hcard2]
    omega
  exact ⟨wI, lamI, hw, hlam, hdiag_ne, hlam_ne, hrank, hcard2, hlt, hnot_unit, hnot_pd⟩

end BoundConstraints

/-! ### 2. Structural Density of `(A_i N)ᵀ W_i⁻¹ Λ_i (A_i N)` Under Pure Bound Constraints -/

section ProjectedDensity

/-- Exact inter-stage block-off-diagonal entry of `Nᵀ * Matrix.diagonal d * N` coupling stage
`k.castSucc` and stage `k.succ`: it equals `C b a * d (k.succ, Sum.inl b)`. -/
theorem sparseNullBasis_transpose_mul_diagonal_mul_sparseNullBasis_offBlock
    {m nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (d : MPCVarIdx (m + 1) nu nx → ℝ) (k : Fin m) (a b : Fin nu) :
    ((sparseNullBasis (T := m + 1) bUe C)ᵀ * Matrix.diagonal d *
        sparseNullBasis (T := m + 1) bUe C) (k.castSucc, a) (k.succ, b) =
      C b a * d (k.succ, Sum.inl b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.diagonal_mul,
    sparseNullBasis_inl, sparseNullBasis_inr]
  have hinr :
      (∑ l : Fin (m + 1), ∑ c : Fin nx,
          (if l = k.castSucc then bUe c a else 0) *
            (d (l, Sum.inr c) * (if l = k.succ then bUe c b else 0))) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : l = k.castSucc
    · subst h1
      have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
      simp [hne]
    · simp [h1]
  have hinl :
      (∑ l : Fin (m + 1), ∑ c : Fin nu,
          (if l = k.castSucc then (if c = a then (1 : ℝ) else 0)
            else if k.castSucc.1 + 1 = l.1 then C c a else 0) *
            (d (l, Sum.inl c) *
              (if l = k.succ then (if c = b then (1 : ℝ) else 0)
                else if k.succ.1 + 1 = l.1 then C c b else 0))) =
        C b a * d (k.succ, Sum.inl b) := by
    rw [Finset.sum_eq_single k.succ]
    · have hne : k.succ ≠ k.castSucc := by simp [Fin.ext_iff]
      have hstep : k.castSucc.1 + 1 = k.succ.1 := by simp
      simp only [hne, ↓reduceIte, hstep]
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro l _ hl
      have hl_val : (k : ℕ) + 1 ≠ l.1 := fun h ↦
        hl (Fin.ext (by simpa [Fin.val_succ] using h.symm))
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [hl, hl_val, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      by_cases hlc : l = k.castSucc
      · subst hlc
        have hns : (k : ℕ) + 1 + 1 ≠ (k : ℕ) := by omega
        simp [hns]
      · simp [hlc]
    · intro hk; exact (hk (Finset.mem_univ k.succ)).elim
  rw [Finset.sum_add_distrib, hinr, add_zero, hinl]

/-- Exact inter-stage block-off-diagonal entry of `(A_i * N)ᵀ * ipmScalingInvDiag wI lamI *
(A_i * N)` for pure bound constraints `A_i = mpcBoundIneqMat (MPCVarIdx (m + 1) nu nx)` and
`N = sparseNullBasis bUe C`. -/
theorem bound_ineq_projected_offBlock
    {m nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCVarIdx (m + 1) nu nx ⊕ MPCVarIdx (m + 1) nu nx → ℝ)
    (k : Fin m) (a b : Fin nu) :
    let A_i := mpcBoundIneqMat (MPCVarIdx (m + 1) nu nx)
    let N := sparseNullBasis (T := m + 1) bUe C
    ((A_i * N)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * (A_i * N))
        (k.castSucc, a) (k.succ, b) =
      C b a *
        (lamI (Sum.inl (k.succ, Sum.inl b)) / wI (Sum.inl (k.succ, Sum.inl b)) +
          lamI (Sum.inr (k.succ, Sum.inl b)) / wI (Sum.inr (k.succ, Sum.inl b))) := by
  intro A_i N
  have hfac : (A_i * N)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * (A_i * N) =
      Nᵀ * (A_iᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * A_i) * N := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfac, mpcBoundIneqMat_transpose_mul_scaling_mul,
    sparseNullBasis_transpose_mul_diagonal_mul_sparseNullBasis_offBlock]

/-- Concrete `T = 2, nx = 2, nu = 2` witness on `sampleSparseMPCProblem` showing that even under
pure two-sided bound constraints `A_i = mpcBoundIneqMat _` with strictly positive slacks and
multipliers — where `A_iᵀ * ipmScalingInvDiag wI lamI * A_i` is strictly diagonal and of full rank
`8` — the projected scaling matrix `(A_i * N)ᵀ * ipmScalingInvDiag wI lamI * (A_i * N)` has both
a nonzero inter-stage block-off-diagonal entry coupling stage `0` and stage `1` and a nonzero
intra-stage off-diagonal entry. -/
theorem bound_ineq_projected_dense_witness :
    let P := sampleSparseMPCProblem
    let C := nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹
    let N := sparseNullBasis (T := 2) P.bUe C
    let A_i := mpcBoundIneqMat (MPCVarIdx 2 2 2)
    let wI : MPCVarIdx 2 2 2 ⊕ MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1
    let lamI : MPCVarIdx 2 2 2 ⊕ MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1
    let D := A_iᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * A_i
    let Pmat := (A_i * N)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * (A_i * N)
    mpcEqMat P * N = 0 ∧
      LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin ∧
      (∀ j, 0 < wI j ∧ 0 < lamI j) ∧
      (∀ p q, p ≠ q → D p q = 0) ∧
      D.PosDef ∧ D.rank = 8 ∧
      Pmat ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = -4 ∧
      Pmat ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) ≠ 0 ∧
      Pmat ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) = 6 ∧
      Pmat ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) ≠ 0 := by
  intro P C N A_i wI lamI D Pmat
  have haXe : P.aXe = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := rfl
  have hbUe : P.bUe = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] := rfl
  have hbUnit : IsUnit P.bUe := by
    rw [hbUe, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp
  have hbInv : P.bUe⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hbUe]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hC : C = Matrix.of ![![(-2 : ℝ), -1], ![1, 0]] := by
    dsimp only [C]
    rw [nullSpaceCoupling_def, hbInv, haXe, hbUe]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hD_diag : D = Matrix.diagonal fun _ : MPCVarIdx 2 2 2 ↦ (2 : ℝ) := by
    dsimp [D, A_i]
    rw [mpcBoundIneqMat_transpose_mul_scaling_mul]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [wI, lamI]; norm_num
    · simp [hpq]
  have hD_pd : D.PosDef := by
    rw [hD_diag, Matrix.posDef_diagonal_iff]; intro _; norm_num
  have hD_rank : D.rank = 8 := by
    have hcard : Fintype.card (MPCVarIdx 2 2 2) = 8 := by
      simp [Fintype.card_prod, Fintype.card_sum]
    rw [Matrix.rank_of_isUnit D hD_pd.isUnit, hcard]
  have hPmat_eq : Pmat = Nᵀ * D * N := by
    dsimp [Pmat, D]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hoff_inter : Pmat ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = -4 :=
    (bound_ineq_projected_offBlock (m := 1) P.bUe C wI lamI 0 0 0).trans (by
      rw [hC]
      simp [wI, lamI]
      norm_num)
  have hoff_intra : Pmat ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) = 6 := by
    rw [hPmat_eq, hD_diag, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [N]
    simp only [Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.diagonal_mul,
      Fin.sum_univ_two, Fin.isValue, sparseNullBasis_inl, sparseNullBasis_inr]
    rw [hbUe, hC]
    norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨mpcEqMat_mul_sparseNullBasis_eq_zero_of_isUnit P hbUnit,
    ker_mpcEqMat_eq_range_sparseNullBasis_of_isUnit P hbUnit,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩,
    fun p q hpq ↦ isDiag_bound_ineq_scaling wI lamI hpq,
    hD_pd, hD_rank, hoff_inter, by rw [hoff_inter]; norm_num,
    hoff_intra, by rw [hoff_intra]; norm_num⟩

end ProjectedDensity

/-! ### 3. Operation Counts, Control-Dimension Invariance, Asymptotics, and Regimes -/

section OperationCounts

/-- Offline sparse QR operation count for Case 1 (`P_1`): `(4 / 3) * nx ^ 3`. -/
noncomputable def nipmOfflineQRCase1Ops (nx : ℕ) : ℝ := 4 / 3 * (nx : ℝ) ^ 3

/-- Definitional unfolding of `nipmOfflineQRCase1Ops`. -/
theorem nipmOfflineQRCase1Ops_def (nx : ℕ) :
    nipmOfflineQRCase1Ops nx = 4 / 3 * (nx : ℝ) ^ 3 := by rfl

/-- Single-matrix offline sparse QR operation count for Case 2 (`P_2`): `(4 / 3) * nx ^ 3`. -/
noncomputable def nipmOfflineQRCase2Ops (nx : ℕ) : ℝ := 4 / 3 * (nx : ℝ) ^ 3

/-- Definitional unfolding of `nipmOfflineQRCase2Ops`. -/
theorem nipmOfflineQRCase2Ops_def (nx : ℕ) :
    nipmOfflineQRCase2Ops nx = 4 / 3 * (nx : ℝ) ^ 3 := by rfl

/-- Total offline QR operation count for Case 2 (`P_2`) when counting both `nx × nx` QR
factorizations of `B_{\hat{u},e}` and `A_{x,e}`: `(8 / 3) * nx ^ 3`. -/
noncomputable def nipmOfflineQRCase2BothQROps (nx : ℕ) : ℝ := 8 / 3 * (nx : ℝ) ^ 3

/-- Definitional unfolding of `nipmOfflineQRCase2BothQROps`. -/
theorem nipmOfflineQRCase2BothQROps_def (nx : ℕ) :
    nipmOfflineQRCase2BothQROps nx = 8 / 3 * (nx : ℝ) ^ 3 := by rfl

/-- Combined cost of the two `nx × nx` QR factorizations in Case 2 equals `(8 / 3) * nx ^ 3`. -/
theorem nipmOfflineQRCase2BothQROps_eq (nx : ℕ) :
    nipmOfflineQRCase1Ops nx + nipmOfflineQRCase2Ops nx = nipmOfflineQRCase2BothQROps nx := by
  rw [nipmOfflineQRCase1Ops_def, nipmOfflineQRCase2Ops_def, nipmOfflineQRCase2BothQROps_def]
  ring

/-- Offline sparse QR operation count for Case 3 (`P_3`): `T * 8 * nx ^ 3 * 4 / 3`. -/
noncomputable def nipmOfflineQRCase3Ops (T nx : ℕ) : ℝ := (T : ℝ) * 8 * (nx : ℝ) ^ 3 * 4 / 3

/-- Definitional unfolding of `nipmOfflineQRCase3Ops`. -/
theorem nipmOfflineQRCase3Ops_def (T nx : ℕ) :
    nipmOfflineQRCase3Ops T nx = (T : ℝ) * 8 * (nx : ℝ) ^ 3 * 4 / 3 := by rfl

/-- Offline null-space projection operation count for `A_i * N` and `Nᵀ * H * N`:
`T * (mi * (2 * nx) ^ 2 + 6 * nx ^ 3)`. -/
noncomputable def nipmOfflineProjOps (T nx mi : ℕ) : ℝ :=
  (T : ℝ) * ((mi : ℝ) * (2 * (nx : ℝ)) ^ 2 + 6 * (nx : ℝ) ^ 3)

/-- Definitional unfolding of `nipmOfflineProjOps`. -/
theorem nipmOfflineProjOps_def (T nx mi : ℕ) :
    nipmOfflineProjOps T nx mi =
      (T : ℝ) * ((mi : ℝ) * (2 * (nx : ℝ)) ^ 2 + 6 * (nx : ℝ) ^ 3) := by rfl

/-- Online per-solve equality initialization and dual recovery operation count for Case 1 (`P_1`):
`2 * T * (2 * nx ^ 2)`. -/
noncomputable def nipmOnlineInitAndDualOpsCase1 (T nx : ℕ) : ℝ :=
  2 * (T : ℝ) * (2 * (nx : ℝ) ^ 2)

/-- Definitional unfolding of `nipmOnlineInitAndDualOpsCase1`. -/
theorem nipmOnlineInitAndDualOpsCase1_def (T nx : ℕ) :
    nipmOnlineInitAndDualOpsCase1 T nx = 2 * (T : ℝ) * (2 * (nx : ℝ) ^ 2) := by rfl

/-- Online per-solve equality initialization and dual recovery operation count for Case 2 (`P_2`):
`2 * T * (3 * nx ^ 2)`. -/
noncomputable def nipmOnlineInitAndDualOpsCase2 (T nx : ℕ) : ℝ :=
  2 * (T : ℝ) * (3 * (nx : ℝ) ^ 2)

/-- Definitional unfolding of `nipmOnlineInitAndDualOpsCase2`. -/
theorem nipmOnlineInitAndDualOpsCase2_def (T nx : ℕ) :
    nipmOnlineInitAndDualOpsCase2 T nx = 2 * (T : ℝ) * (3 * (nx : ℝ) ^ 2) := by rfl

/-- Online per-solve equality initialization and dual recovery operation count for Case 3 (`P_3`):
`2 * T * (6 * nx ^ 2)`. -/
noncomputable def nipmOnlineInitAndDualOpsCase3 (T nx : ℕ) : ℝ :=
  2 * (T : ℝ) * (6 * (nx : ℝ) ^ 2)

/-- Definitional unfolding of `nipmOnlineInitAndDualOpsCase3`. -/
theorem nipmOnlineInitAndDualOpsCase3_def (T nx : ℕ) :
    nipmOnlineInitAndDualOpsCase3 T nx = 2 * (T : ℝ) * (6 * (nx : ℝ) ^ 2) := by rfl

/-- Online per-Newton-iteration operation count for NIPM-MPC (projected normal equations):
`T * ((8 + mi) * nx ^ 2 + (4 / 3) * nx ^ 3)`. -/
noncomputable def nipmOnlineIterOps (T nx mi : ℕ) : ℝ :=
  (T : ℝ) * ((8 + (mi : ℝ)) * (nx : ℝ) ^ 2 + 4 / 3 * (nx : ℝ) ^ 3)

/-- Definitional unfolding of `nipmOnlineIterOps`. -/
theorem nipmOnlineIterOps_def (T nx mi : ℕ) :
    nipmOnlineIterOps T nx mi =
      (T : ℝ) * ((8 + (mi : ℝ)) * (nx : ℝ) ^ 2 + 4 / 3 * (nx : ℝ) ^ 3) := by rfl

/-- Online per-Newton-iteration operation count for classical normal equations (FORCES Case B,
diagonal `H` and negligible bound-constraint updates):
`T * (4 * (nx + nu) * nx ^ 2 + 4 * (nx ^ 2 + (nx + nu) ^ 2) + (4 / 3) * nx ^ 3)`. -/
noncomputable def forcesOnlineIterOpsDiagonal (T nx nu : ℕ) : ℝ :=
  (T : ℝ) *
    (4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
      4 * ((nx : ℝ) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 2) +
      4 / 3 * (nx : ℝ) ^ 3)

/-- Definitional unfolding of `forcesOnlineIterOpsDiagonal`. -/
theorem forcesOnlineIterOpsDiagonal_def (T nx nu : ℕ) :
    forcesOnlineIterOpsDiagonal T nx nu =
      (T : ℝ) *
        (4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
          4 * ((nx : ℝ) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 2) +
          4 / 3 * (nx : ℝ) ^ 3) := by rfl

/-- Online per-Newton-iteration operation count for classical normal equations when the
inequality scaling product `A_iᵀ W_i⁻¹ Λ_i A_i` and Cholesky factorization of `Φ` are counted
explicitly (dense `H` or full-rank `A_iᵀ W_i⁻¹ Λ_i A_i`):
`forcesOnlineIterOpsDiagonal T nx nu + T * (mi * (nx + nu) ^ 2 + (nx + nu) ^ 3 / 3)`. -/
noncomputable def forcesOnlineIterOpsDense (T nx nu mi : ℕ) : ℝ :=
  forcesOnlineIterOpsDiagonal T nx nu +
    (T : ℝ) * ((mi : ℝ) * ((nx : ℝ) + (nu : ℝ)) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3)

/-- Definitional unfolding of `forcesOnlineIterOpsDense`. -/
theorem forcesOnlineIterOpsDense_def (T nx nu mi : ℕ) :
    forcesOnlineIterOpsDense T nx nu mi =
      forcesOnlineIterOpsDiagonal T nx nu +
        (T : ℝ) * ((mi : ℝ) * ((nx : ℝ) + (nu : ℝ)) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3) := by
  rfl

/-- Dense-QP Cholesky factorization operation count `((T * (nx + nu)) ^ 3) / 3`. -/
noncomputable def denseQPCholeskyOps (T nx nu : ℕ) : ℝ :=
  ((T : ℝ) * ((nx : ℝ) + (nu : ℝ))) ^ 3 / 3

/-- Definitional unfolding of `denseQPCholeskyOps`. -/
theorem denseQPCholeskyOps_def (T nx nu : ℕ) :
    denseQPCholeskyOps T nx nu = ((T : ℝ) * ((nx : ℝ) + (nu : ℝ))) ^ 3 / 3 := by rfl

/-- Exact decomposition of `nipmOnlineIterOps` into the three online Newton-iteration steps:
forming `(A_i N)ᵀ W_i⁻¹ Λ_i (A_i N)`, block Cholesky of `Nᵀ Φ N`, and `2×` Mehrotra solves and
back-projections. -/
theorem nipmOnlineIterOps_eq_sum_steps (T nx mi : ℕ) :
    (T : ℝ) * (mi : ℝ) * (nx : ℝ) ^ 2 + (T : ℝ) * (nx : ℝ) ^ 3 * 4 / 3 +
        2 * ((T : ℝ) * 2 * (nx : ℝ) ^ 2 + (T : ℝ) * 2 * (nx : ℝ) ^ 2) =
      nipmOnlineIterOps T nx mi := by
  rw [nipmOnlineIterOps_def]
  ring

/-- Exact decomposition of `forcesOnlineIterOpsDiagonal` into the three Case-B classical
normal-equation steps: forming `A_e Φ⁻¹ A_eᵀ`, block Cholesky of `A_e Φ⁻¹ A_eᵀ`, and `2×`
Mehrotra dual and primal solves. -/
theorem forcesOnlineIterOpsDiagonal_eq_sum_steps (T nx nu : ℕ) :
    (T : ℝ) * 4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 + (T : ℝ) * (nx : ℝ) ^ 3 * 4 / 3 +
        2 * ((T : ℝ) * 2 * (nx : ℝ) ^ 2 + (T : ℝ) * 2 * ((nx : ℝ) + (nu : ℝ)) ^ 2) =
      forcesOnlineIterOpsDiagonal T nx nu := by
  rw [forcesOnlineIterOpsDiagonal_def]
  ring

/-- Monotonicity of one-time equality-solve and dual-recovery counts across permutations `P_1`,
`P_2`, and `P_3`. -/
theorem nipmOnlineInitAndDualOps_mono (T nx : ℕ) :
    nipmOnlineInitAndDualOpsCase1 T nx ≤ nipmOnlineInitAndDualOpsCase2 T nx ∧
      nipmOnlineInitAndDualOpsCase2 T nx ≤ nipmOnlineInitAndDualOpsCase3 T nx := by
  rw [nipmOnlineInitAndDualOpsCase1_def, nipmOnlineInitAndDualOpsCase2_def,
    nipmOnlineInitAndDualOpsCase3_def]
  constructor <;> gcongr <;> norm_num

/-- Offline sparse QR count for `P_1` is at most that for `P_3` whenever `0 < T`. -/
theorem nipmOfflineQR_case1_le_case3 {T : ℕ} (hT : 0 < T) (nx : ℕ) :
    nipmOfflineQRCase1Ops nx ≤ nipmOfflineQRCase3Ops T nx := by
  rw [nipmOfflineQRCase1Ops_def, nipmOfflineQRCase3Ops_def]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hnx : 0 ≤ (nx : ℝ) ^ 3 := by positivity
  nlinarith

/-- FORCES Case-B per-iteration cost is strictly increasing in the control dimension `nu` for any
positive horizon `T > 0` (while `nipmOnlineIterOps T nx mi` is invariant in `nu`). -/
theorem forcesOnlineIterOpsDiagonal_strictMono_nu {T nx nu₁ nu₂ : ℕ}
    (hT : 0 < T) (hnu : nu₁ < nu₂) :
    forcesOnlineIterOpsDiagonal T nx nu₁ < forcesOnlineIterOpsDiagonal T nx nu₂ := by
  rw [forcesOnlineIterOpsDiagonal_def, forcesOnlineIterOpsDiagonal_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnu_lt : (nu₁ : ℝ) < (nu₂ : ℝ) := Nat.cast_lt.mpr hnu
  have hsum_nn : 0 ≤ (nx : ℝ) + (nu₁ : ℝ) := by positivity
  have hsum_lt : (nx : ℝ) + (nu₁ : ℝ) < (nx : ℝ) + (nu₂ : ℝ) := by linarith
  have hsq_lt : ((nx : ℝ) + (nu₁ : ℝ)) ^ 2 < ((nx : ℝ) + (nu₂ : ℝ)) ^ 2 := by
    nlinarith
  have hlin_le : 4 * ((nx : ℝ) + (nu₁ : ℝ)) * (nx : ℝ) ^ 2 ≤
      4 * ((nx : ℝ) + (nu₂ : ℝ)) * (nx : ℝ) ^ 2 := by
    have hnx2 : 0 ≤ (nx : ℝ) ^ 2 := by positivity
    nlinarith
  refine mul_lt_mul_of_pos_left ?_ hT_pos
  linarith

/-- Dense-cost FORCES per-iteration cost is strictly increasing in the control dimension `nu` for
any positive horizon `T > 0`. -/
theorem forcesOnlineIterOpsDense_strictMono_nu {T nx nu₁ nu₂ mi : ℕ}
    (hT : 0 < T) (hnu : nu₁ < nu₂) :
    forcesOnlineIterOpsDense T nx nu₁ mi < forcesOnlineIterOpsDense T nx nu₂ mi := by
  rw [forcesOnlineIterOpsDense_def, forcesOnlineIterOpsDense_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnu_lt : (nu₁ : ℝ) < (nu₂ : ℝ) := Nat.cast_lt.mpr hnu
  have hsum_nn : 0 ≤ (nx : ℝ) + (nu₁ : ℝ) := by positivity
  have hsum_lt : (nx : ℝ) + (nu₁ : ℝ) < (nx : ℝ) + (nu₂ : ℝ) := by linarith
  have hsq_le : ((nx : ℝ) + (nu₁ : ℝ)) ^ 2 ≤ ((nx : ℝ) + (nu₂ : ℝ)) ^ 2 := by nlinarith
  have hcube_lt : ((nx : ℝ) + (nu₁ : ℝ)) ^ 3 < ((nx : ℝ) + (nu₂ : ℝ)) ^ 3 := by
    have hsq_lt : ((nx : ℝ) + (nu₁ : ℝ)) ^ 2 < ((nx : ℝ) + (nu₂ : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hdiag : forcesOnlineIterOpsDiagonal T nx nu₁ <
      forcesOnlineIterOpsDiagonal T nx nu₂ :=
    forcesOnlineIterOpsDiagonal_strictMono_nu hT hnu
  have hextra : (T : ℝ) * ((mi : ℝ) * ((nx : ℝ) + (nu₁ : ℝ)) ^ 2 +
      ((nx : ℝ) + (nu₁ : ℝ)) ^ 3 / 3) <
      (T : ℝ) * ((mi : ℝ) * ((nx : ℝ) + (nu₂ : ℝ)) ^ 2 +
      ((nx : ℝ) + (nu₂ : ℝ)) ^ 3 / 3) := by
    refine mul_lt_mul_of_pos_left ?_ hT_pos
    have hmi_nn : (0 : ℝ) ≤ (mi : ℝ) := Nat.cast_nonneg mi
    nlinarith
  linarith

/-- Linear horizon scaling `O(T)` of `nipmOnlineIterOps`. -/
theorem nipmOnlineIterOps_isBigO_horizon (nx mi : ℕ) :
    (fun T : ℕ ↦ nipmOnlineIterOps T nx mi) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  have heq : (fun T : ℕ ↦ nipmOnlineIterOps T nx mi) =
      fun T : ℕ ↦ ((8 + (mi : ℝ)) * (nx : ℝ) ^ 2 + 4 / 3 * (nx : ℝ) ^ 3) * (T : ℝ) := by
    funext T
    rw [nipmOnlineIterOps_def, mul_comm]
  rw [heq]
  exact Asymptotics.isBigO_const_mul_self _ _ Filter.atTop

/-- Linear horizon scaling `O(T)` of `forcesOnlineIterOpsDiagonal`. -/
theorem forcesOnlineIterOpsDiagonal_isBigO_horizon (nx nu : ℕ) :
    (fun T : ℕ ↦ forcesOnlineIterOpsDiagonal T nx nu) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ)) := by
  have heq : (fun T : ℕ ↦ forcesOnlineIterOpsDiagonal T nx nu) =
      fun T : ℕ ↦
        (4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
          4 * ((nx : ℝ) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 2) +
          4 / 3 * (nx : ℝ) ^ 3) * (T : ℝ) := by
    funext T
    rw [forcesOnlineIterOpsDiagonal_def, mul_comm]
  rw [heq]
  exact Asymptotics.isBigO_const_mul_self _ _ Filter.atTop

/-- Linear horizon scaling `O(T)` of `forcesOnlineIterOpsDense`. -/
theorem forcesOnlineIterOpsDense_isBigO_horizon (nx nu mi : ℕ) :
    (fun T : ℕ ↦ forcesOnlineIterOpsDense T nx nu mi) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ)) := by
  have heq : (fun T : ℕ ↦ forcesOnlineIterOpsDense T nx nu mi) =
      fun T : ℕ ↦
        (4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
          4 * ((nx : ℝ) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 2) +
          4 / 3 * (nx : ℝ) ^ 3 +
          ((mi : ℝ) * ((nx : ℝ) + (nu : ℝ)) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3)) *
          (T : ℝ) := by
    funext T
    rw [forcesOnlineIterOpsDense_def, forcesOnlineIterOpsDiagonal_def]
    ring
  rw [heq]
  exact Asymptotics.isBigO_const_mul_self _ _ Filter.atTop

/-- Linear horizon scaling `O(T)` of offline Case-3 QR `nipmOfflineQRCase3Ops`. -/
theorem nipmOfflineQRCase3Ops_isBigO_horizon (nx : ℕ) :
    (fun T : ℕ ↦ nipmOfflineQRCase3Ops T nx) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  have heq : (fun T : ℕ ↦ nipmOfflineQRCase3Ops T nx) =
      fun T : ℕ ↦ (8 * (nx : ℝ) ^ 3 * 4 / 3) * (T : ℝ) := by
    funext T
    rw [nipmOfflineQRCase3Ops_def]
    ring
  rw [heq]
  exact Asymptotics.isBigO_const_mul_self _ _ Filter.atTop

/-- Cubic state-dimension scaling `O(nx ^ 3)` of `nipmOnlineIterOps`. -/
theorem nipmOnlineIterOps_isBigO_nx_cube (T mi : ℕ) :
    (fun nx : ℕ ↦ nipmOnlineIterOps T nx mi) =O[Filter.atTop] (fun nx : ℕ ↦ (nx : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound ((T : ℝ) * ((8 + (mi : ℝ)) + 4 / 3)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun nx hnx ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnx
  have hnx_nn : (0 : ℝ) ≤ (nx : ℝ) := by linarith
  have hnx2_le_3 : (nx : ℝ) ^ 2 ≤ (nx : ℝ) ^ 3 := by nlinarith
  have hnonneg : 0 ≤ nipmOnlineIterOps T nx mi := by
    rw [nipmOnlineIterOps_def]
    positivity
  have hcube_nn : 0 ≤ (nx : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hcube_nn, nipmOnlineIterOps_def]
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hmi_nn : (0 : ℝ) ≤ 8 + (mi : ℝ) := by positivity
  have hmul1 : (8 + (mi : ℝ)) * (nx : ℝ) ^ 2 ≤ (8 + (mi : ℝ)) * (nx : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left hnx2_le_3 hmi_nn
  calc
    (T : ℝ) * ((8 + (mi : ℝ)) * (nx : ℝ) ^ 2 + 4 / 3 * (nx : ℝ) ^ 3)
        ≤ (T : ℝ) * ((8 + (mi : ℝ)) * (nx : ℝ) ^ 3 + 4 / 3 * (nx : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hT_nn
    _ = (T : ℝ) * ((8 + (mi : ℝ)) + 4 / 3) * (nx : ℝ) ^ 3 := by ring

/-- Strict asymptotic superiority `o(denseQPCholeskyOps)` in the horizon `T` whenever
`0 < nx + nu`: sparse NIPM-MPC scales linearly `O(T)` whereas dense QP factorization scales
cubically `Θ(T ^ 3)`. -/
theorem nipmOnlineIterOps_isLittleO_denseQPCholeskyOps {nx nu mi : ℕ} (hdim : 0 < nx + nu) :
    (fun T : ℕ ↦ nipmOnlineIterOps T nx mi) =o[Filter.atTop]
      (fun T : ℕ ↦ denseQPCholeskyOps T nx nu) := by
  have hpow : (fun T : ℕ ↦ (T : ℝ)) =o[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ 3) := by
    have h0 : (fun x : ℝ ↦ x ^ 1) =o[Filter.atTop] (fun x : ℝ ↦ x ^ 3) :=
      Asymptotics.isLittleO_pow_pow_atTop_of_lt (by norm_num)
    simp only [pow_one] at h0
    exact h0.comp_tendsto tendsto_natCast_atTop_atTop
  have hc_pos : (0 : ℝ) < ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3 := by
    have hpos : (0 : ℝ) < (nx : ℝ) + (nu : ℝ) := by exact_mod_cast hdim
    positivity
  have hc_ne : (((nx : ℝ) + (nu : ℝ)) ^ 3 / 3) ≠ 0 := hc_pos.ne'
  have heq : (fun T : ℕ ↦ denseQPCholeskyOps T nx nu) =
      fun T : ℕ ↦ (((nx : ℝ) + (nu : ℝ)) ^ 3 / 3) * (T : ℝ) ^ 3 := by
    funext T
    rw [denseQPCholeskyOps_def]
    ring
  rw [heq]
  exact ((nipmOnlineIterOps_isBigO_horizon nx mi).trans_isLittleO hpow).const_mul_right hc_ne

/-- Exact algebraic cost gap `forcesOnlineIterOpsDiagonal - nipmOnlineIterOps`. -/
theorem forcesOnlineIterOpsDiagonal_sub_nipmOnlineIterOps (T nx nu mi : ℕ) :
    forcesOnlineIterOpsDiagonal T nx nu - nipmOnlineIterOps T nx mi =
      (T : ℝ) *
        ((4 * (nx : ℝ) + 4 * (nu : ℝ) - (mi : ℝ)) * (nx : ℝ) ^ 2 +
          8 * (nx : ℝ) * (nu : ℝ) + 4 * (nu : ℝ) ^ 2) := by
  rw [forcesOnlineIterOpsDiagonal_def, nipmOnlineIterOps_def]
  ring

/-- Low-inequality / high-control regime: whenever `0 < T`, `0 < nx`, and `mi < 4 * nx + 4 * nu`,
NIPM-MPC requires strictly fewer operations per Newton iteration than FORCES Case B. -/
theorem nipmOnlineIterOps_lt_forcesOnlineIterOpsDiagonal {T nx nu mi : ℕ}
    (hT : 0 < T) (hnx : 0 < nx) (hmi : mi < 4 * nx + 4 * nu) :
    nipmOnlineIterOps T nx mi < forcesOnlineIterOpsDiagonal T nx nu := by
  have hgap := forcesOnlineIterOpsDiagonal_sub_nipmOnlineIterOps T nx nu mi
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnx_pos : (0 : ℝ) < (nx : ℝ) := Nat.cast_pos.mpr hnx
  have hnu_nn : (0 : ℝ) ≤ (nu : ℝ) := Nat.cast_nonneg nu
  have hmi_lt : (mi : ℝ) < 4 * (nx : ℝ) + 4 * (nu : ℝ) := by exact_mod_cast hmi
  have hcoef : 0 < 4 * (nx : ℝ) + 4 * (nu : ℝ) - (mi : ℝ) := by linarith
  have hinner :
      0 < (4 * (nx : ℝ) + 4 * (nu : ℝ) - (mi : ℝ)) * (nx : ℝ) ^ 2 +
        8 * (nx : ℝ) * (nu : ℝ) + 4 * (nu : ℝ) ^ 2 := by
    positivity
  have hdiff : 0 < forcesOnlineIterOpsDiagonal T nx nu - nipmOnlineIterOps T nx mi := by
    rw [hgap]
    exact mul_pos hT_pos hinner
  linarith

/-- High-inequality / low-control regime: FORCES Case B requires strictly fewer operations per
Newton iteration than NIPM-MPC whenever `0 < T` and the FORCES non-Cholesky terms lie strictly
below `(8 + mi) * nx ^ 2`. -/
theorem forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps {T nx nu mi : ℕ}
    (hT : 0 < T)
    (hcond : 4 * (nx + nu) * nx ^ 2 + 4 * (nx + nu) ^ 2 + 4 * nx ^ 2 < (8 + mi) * nx ^ 2) :
    forcesOnlineIterOpsDiagonal T nx nu < nipmOnlineIterOps T nx mi := by
  rw [forcesOnlineIterOpsDiagonal_def, nipmOnlineIterOps_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcondR :
      4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
          4 * ((nx : ℝ) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 2) <
        (8 + (mi : ℝ)) * (nx : ℝ) ^ 2 := by
    have hcast :
        ((4 * (nx + nu) * nx ^ 2 + 4 * (nx + nu) ^ 2 + 4 * nx ^ 2 : ℕ) : ℝ) <
          (((8 + mi) * nx ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hcond
    push_cast at hcast
    linarith
  refine mul_lt_mul_of_pos_left ?_ hT_pos
  linarith

/-- Explicit `mi` threshold favoring FORCES Case B when `0 < T`, `0 < nx`, and
`4 * nx + 12 * nu + 4 * nu ^ 2 < mi`. -/
theorem forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps_of_large_mi {T nx nu mi : ℕ}
    (hT : 0 < T) (hnx : 0 < nx) (hmi : 4 * nx + 12 * nu + 4 * nu ^ 2 < mi) :
    forcesOnlineIterOpsDiagonal T nx nu < nipmOnlineIterOps T nx mi := by
  have hnx_le_sq : nx ≤ nx ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ nx ^ 2 := by nlinarith
  have hnx2_pos : 0 < nx ^ 2 := Nat.pos_of_ne_zero (by omega)
  have hquad1 : 8 * nx * nu ≤ 8 * nu * nx ^ 2 := by
    calc
      8 * nx * nu = 8 * nu * nx := by ring
      _ ≤ 8 * nu * nx ^ 2 := Nat.mul_le_mul_left (8 * nu) hnx_le_sq
  have hquad2 : 4 * nu ^ 2 ≤ 4 * nu ^ 2 * nx ^ 2 := by
    simpa using Nat.mul_le_mul_left (4 * nu ^ 2) h1_le_sq
  have hcond : 4 * (nx + nu) * nx ^ 2 + 4 * (nx + nu) ^ 2 + 4 * nx ^ 2 < (8 + mi) * nx ^ 2 := by
    calc
      4 * (nx + nu) * nx ^ 2 + 4 * (nx + nu) ^ 2 + 4 * nx ^ 2
          = (8 + 4 * nx + 4 * nu) * nx ^ 2 + 8 * nx * nu + 4 * nu ^ 2 := by ring
      _ ≤ (8 + 4 * nx + 4 * nu) * nx ^ 2 + 8 * nu * nx ^ 2 + 4 * nu ^ 2 * nx ^ 2 := by omega
      _ = (8 + 4 * nx + 12 * nu + 4 * nu ^ 2) * nx ^ 2 := by ring
      _ < (8 + mi) * nx ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hnx2_pos
  exact forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps hT hcond

/-- Extra per-iteration cost in FORCES when `H` is dense or `A_iᵀ W_i⁻¹ Λ_i A_i` has full rank
and requires Cholesky factorization of `Φ`. -/
theorem forcesOnlineIterOpsDense_sub_diagonal (T nx nu mi : ℕ) :
    forcesOnlineIterOpsDense T nx nu mi - forcesOnlineIterOpsDiagonal T nx nu =
      (T : ℝ) * ((mi : ℝ) * ((nx : ℝ) + (nu : ℝ)) ^ 2 + ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3) := by
  rw [forcesOnlineIterOpsDense_def]
  ring

/-- Exact algebraic cost gap `forcesOnlineIterOpsDense - nipmOnlineIterOps`. -/
theorem forcesOnlineIterOpsDense_sub_nipmOnlineIterOps (T nx nu mi : ℕ) :
    forcesOnlineIterOpsDense T nx nu mi - nipmOnlineIterOps T nx mi =
      (T : ℝ) *
        (4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
          8 * (nx : ℝ) * (nu : ℝ) + 4 * (nu : ℝ) ^ 2 +
          (mi : ℝ) * (2 * (nx : ℝ) * (nu : ℝ) + (nu : ℝ) ^ 2) +
          ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3) := by
  rw [forcesOnlineIterOpsDense_def, forcesOnlineIterOpsDiagonal_def, nipmOnlineIterOps_def]
  ring

/-- Whenever FORCES requires forming `A_iᵀ W_i⁻¹ Λ_i A_i` and factorizing `Φ` (for instance with
dense `H` or full-rank bound constraints on states and controls), NIPM-MPC is strictly cheaper per
Newton iteration for every `mi : ℕ`, `nu : ℕ`, `0 < T`, and `0 < nx + nu`. -/
theorem nipmOnlineIterOps_lt_forcesOnlineIterOpsDense {T nx nu mi : ℕ}
    (hT : 0 < T) (hdim : 0 < nx + nu) :
    nipmOnlineIterOps T nx mi < forcesOnlineIterOpsDense T nx nu mi := by
  have hgap := forcesOnlineIterOpsDense_sub_nipmOnlineIterOps T nx nu mi
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdim_pos : (0 : ℝ) < (nx : ℝ) + (nu : ℝ) := by exact_mod_cast hdim
  have hinner :
      0 < 4 * ((nx : ℝ) + (nu : ℝ)) * (nx : ℝ) ^ 2 +
        8 * (nx : ℝ) * (nu : ℝ) + 4 * (nu : ℝ) ^ 2 +
        (mi : ℝ) * (2 * (nx : ℝ) * (nu : ℝ) + (nu : ℝ) ^ 2) +
        ((nx : ℝ) + (nu : ℝ)) ^ 3 / 3 := by
    positivity
  have hdiff : 0 < forcesOnlineIterOpsDense T nx nu mi - nipmOnlineIterOps T nx mi := by
    rw [hgap]
    exact mul_pos hT_pos hinner
  linarith

/-- Concrete non-vacuity and regime-separation witness covering the paper's low-`m_i` NIPM-MPC
advantage, high-`m_i` FORCES Case-B advantage, and unconditional dense-`Φ` NIPM-MPC advantage. -/
theorem opComparison_regime_witness :
    nipmOnlineIterOps 2 2 4 < forcesOnlineIterOpsDiagonal 2 2 2 ∧
      nipmOnlineIterOps 1 60 216 < forcesOnlineIterOpsDiagonal 1 60 48 ∧
      forcesOnlineIterOpsDiagonal 1 1 1 < nipmOnlineIterOps 1 1 25 ∧
      nipmOnlineIterOps 30 12 0 < forcesOnlineIterOpsDense 30 12 3 0 ∧
      nipmOnlineIterOps 30 12 30 < forcesOnlineIterOpsDense 30 12 3 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact nipmOnlineIterOps_lt_forcesOnlineIterOpsDiagonal
      (by norm_num) (by norm_num) (by norm_num)
  · exact nipmOnlineIterOps_lt_forcesOnlineIterOpsDiagonal
      (by norm_num) (by norm_num) (by norm_num)
  · exact forcesOnlineIterOpsDiagonal_lt_nipmOnlineIterOps (by norm_num) (by norm_num)
  · exact nipmOnlineIterOps_lt_forcesOnlineIterOpsDense (by norm_num) (by norm_num)
  · exact nipmOnlineIterOps_lt_forcesOnlineIterOpsDense (by norm_num) (by norm_num)

end OperationCounts

end Papers.arxiv_2109_03338
