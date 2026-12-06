module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Snyder and Zhuoyuan Song,
   "Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
   arXiv:2110.08442v1 (2021-10-15), https://arxiv.org/abs/2110.08442v1.
   Original paper copyright (c) 2021 Gregory Snyder and Zhuoyuan Song, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Dynamic Mode Decomposition (DMD): Snapshots, Optimality, Reduced Operator, and Reconstruction

This module formalizes the Dynamic Mode Decomposition (DMD) algorithm and its mathematical
foundations: snapshot matrix assembly, the exact Moore–Penrose DMD operator `A_dmd = X' * X⁺`
and its Frobenius least-squares and minimum-norm optimality, compact and tolerance-truncated SVD
reduction to the projected operator `A_tilde = Uᴴ * X' * V * Σ⁻¹`, the Tu et al. exact DMD
eigenpair theorem, and continuous-time modal trajectory reconstruction.

## Main declarations

- `Papers.arxiv_2110_08442.snapshotMatrix`, `Papers.arxiv_2110_08442.shiftedSnapshotMatrix`: state
  snapshot matrix `X` and time-shifted snapshot matrix `X'`, with exact linear propagation
  `shiftedSnapshotMatrix_eq_mul_of_linear`.
- `Papers.arxiv_2110_08442.dmdOperator`: exact DMD operator `X' * X⁺`, Frobenius Pythagorean
  residual splitting `frobenius_norm_sub_mul_sq_eq_dmdOperator`, Frobenius optimality
  `frobenius_norm_sub_dmdOperator_le`, minimum-norm Pythagorean decomposition and uniqueness
  `frobenius_norm_sq_eq_dmdOperator_add_sub`, `existsUnique_dmdOperator_frobenius_min`, and
  full-row-rank recovery `dmdOperator_eq_of_mul_of_vecMul_injective`.
- `Papers.arxiv_2110_08442.pinv_eq_of_compact_svd`,
  `Papers.arxiv_2110_08442.dmdOperator_eq_of_compact_svd`,
  `Papers.arxiv_2110_08442.dmdOperator_truncSvdTol_eq_of_svd`: compact and tolerance-truncated
  orthonormal SVD formulas for `X⁺` and `A_dmd`.
- `Papers.arxiv_2110_08442.dmdReduced`: reduced-order DMD operator `Uᴴ * X' * V * Σ⁻¹`, Galerkin
  projection identity `dmdReduced_eq_conj`, and reduced-order state evolution
  `conjTranspose_mulVec_dmdOperator_eq_dmdReduced` and
  `mulVec_dmdReduced_eq_dmdOperator_of_range`.
- `Papers.arxiv_2110_08442.dmdModes`: exact DMD mode matrix `X' * V * Σ⁻¹ * W`, Tu et al. matrix
  and columnwise eigenpair theorems (`dmdOperator_mul_dmdModes_eq`,
  `dmdOperator_mulVec_dmdMode_eq`, `conjTranspose_mulVec_dmdMode_eq`, `dmdMode_ne_zero`), and
  projected-mode relation `dmdModes_eq_mul_diagonal_of_range`.
- `Papers.arxiv_2110_08442.dmdFreq`, `Papers.arxiv_2110_08442.dmdReconstruct`: continuous-time modal
  frequencies `ω_j = log(λ_j) / Δt` and trajectory reconstruction `Φ exp(Ω t) b`, with modal
  sum expansion `dmdReconstruct_eq_sum`, initial value `dmdReconstruct_zero`, discrete sample
  interpolation `dmdReconstruct_nat_mul_dt`, exact agreement with `A ^ k *ᵥ (Φ *ᵥ b)` in
  `dmdReconstruct_nat_mul_dt_eq_pow_mulVec` and `dmdReconstruct_dmdModes_nat_mul_dt`, and ODE
  derivative `hasDerivAt_dmdReconstruct`.

## Source correspondence

Corresponds to Section II-B and Section II-E of Gregory Snyder and Zhuoyuan Song,
"Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
`arXiv:2110.08442v1` (`2021-10-15`):

- Eqs. (11)–(14): `snapshotMatrix`, `shiftedSnapshotMatrix`,
  `shiftedSnapshotMatrix_eq_mul_of_linear`.
- Eqs. (15) and (26): `dmdOperator`, `frobenius_norm_sub_mul_sq_eq_dmdOperator`,
  `frobenius_norm_sub_dmdOperator_le`, `frobenius_norm_sub_mul_eq_iff`,
  `frobenius_norm_sq_eq_dmdOperator_add_sub`, `frobenius_norm_dmdOperator_le`,
  `frobenius_norm_eq_dmdOperator_iff`, `existsUnique_dmdOperator_frobenius_min`,
  `dmdOperator_eq_of_mul_of_vecMul_injective`.
- Eqs. (16)–(18): `pinv_eq_of_compact_svd`, `dmdOperator_eq_of_compact_svd`,
  `dmdOperator_truncSvdTol_eq_of_svd`, `dmdReduced`, `dmdReduced_eq_conj`,
  `conjTranspose_mulVec_dmdOperator_eq_dmdReduced`, `mulVec_dmdReduced_eq_dmdOperator_of_range`.
- Eqs. (21)–(22) and (31)–(32): `dmdModes`, `dmdOperator_mul_dmdModes_eq`,
  `dmdOperator_mulVec_dmdMode_eq`, `conjTranspose_mulVec_dmdMode_eq`, `dmdMode_ne_zero`,
  `dmdModes_eq_mul_diagonal_of_range`.
- Eqs. (23) and (32): `dmdFreq`, `dmdReconstruct`, `dmdReconstruct_eq_sum`,
  `dmdReconstruct_zero`, `dmdReconstruct_nat_mul_dt`,
  `dmdReconstruct_nat_mul_dt_eq_pow_mulVec`, `dmdReconstruct_dmdModes_nat_mul_dt`,
  `hasDerivAt_dmdReconstruct`.
-/

public section

open Matrix
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2110_08442

/-! ### 1. Snapshot matrices and linear propagation -/

section Snapshots

variable {𝕜 n : Type*}

/-- State snapshot matrix `X : Matrix n (Fin m) 𝕜` whose `j`-th column is the trajectory state
`x j.1 : n → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def snapshotMatrix (x : ℕ → n → 𝕜) (m : ℕ) : Matrix n (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ x j.1 i

/-- Definitional formula for `snapshotMatrix`. -/
theorem snapshotMatrix_def (x : ℕ → n → 𝕜) (m : ℕ) :
    snapshotMatrix x m = Matrix.of fun i j ↦ x j.1 i := rfl

/-- Entrywise evaluation of `snapshotMatrix`. -/
@[simp, grind =]
theorem snapshotMatrix_apply (x : ℕ → n → 𝕜) (m : ℕ) (i : n) (j : Fin m) :
    snapshotMatrix x m i j = x j.1 i := rfl

/-- Time-shifted snapshot matrix `X' : Matrix n (Fin m) 𝕜` whose `j`-th column is the next-step
trajectory state `x (j.1 + 1) : n → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def shiftedSnapshotMatrix (x : ℕ → n → 𝕜) (m : ℕ) : Matrix n (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ x (j.1 + 1) i

/-- Definitional formula for `shiftedSnapshotMatrix`. -/
theorem shiftedSnapshotMatrix_def (x : ℕ → n → 𝕜) (m : ℕ) :
    shiftedSnapshotMatrix x m = Matrix.of fun i j ↦ x (j.1 + 1) i := rfl

/-- Entrywise evaluation of `shiftedSnapshotMatrix`. -/
@[simp, grind =]
theorem shiftedSnapshotMatrix_apply (x : ℕ → n → 𝕜) (m : ℕ) (i : n) (j : Fin m) :
    shiftedSnapshotMatrix x m i j = x (j.1 + 1) i := rfl

/-- Exact linear propagation of snapshot matrices: if a trajectory satisfies `x (k + 1) = A *ᵥ x k`
for every `k : ℕ`, then `shiftedSnapshotMatrix x m = A * snapshotMatrix x m`. -/
theorem shiftedSnapshotMatrix_eq_mul_of_linear [Semiring 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} {x : ℕ → n → 𝕜} (hlin : ∀ k, x (k + 1) = A *ᵥ x k) (m : ℕ) :
    shiftedSnapshotMatrix x m = A * snapshotMatrix x m := by
  ext i j
  rw [shiftedSnapshotMatrix_apply, hlin j.1, Matrix.mul_apply]
  rfl

end Snapshots

/-! ### 2. Exact DMD operator and Frobenius least-squares optimality -/

section ExactDMD

variable {𝕜 n s : Type*} [RCLike 𝕜] [Fintype n] [Fintype s]

/-- The exact DMD operator `A_dmd = X' * X⁺ : Matrix n n 𝕜` mapping snapshots `X` to shifted
snapshots `X'` via the Moore–Penrose pseudoinverse `X.pinv`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdOperator (X X' : Matrix n s 𝕜) : Matrix n n 𝕜 :=
  X' * X.pinv

/-- Definitional formula for `dmdOperator`. -/
theorem dmdOperator_def (X X' : Matrix n s 𝕜) :
    dmdOperator X X' = X' * X.pinv := rfl

/-- The DMD operator for a zero shifted snapshot matrix is zero. -/
@[simp, grind =]
theorem dmdOperator_zero_right (X : Matrix n s 𝕜) :
    dmdOperator X 0 = 0 := by
  rw [dmdOperator_def, Matrix.zero_mul]

/-- The DMD operator for a zero snapshot matrix is zero. -/
@[simp, grind =]
theorem dmdOperator_zero_left (X' : Matrix n s 𝕜) :
    dmdOperator (0 : Matrix n s 𝕜) X' = 0 := by
  rw [dmdOperator_def, Matrix.pinv_zero, Matrix.mul_zero]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_col_sq {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β 𝕜) :
    ‖B‖ ^ 2 = ∑ j : β, ‖WithLp.toLp 2 (fun i : α ↦ B i j)‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : α, ∑ j : β, ‖B i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖B‖ ^ 2
      = ((∑ i : α, ∑ j : β, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [frobenius_norm_def]
          simp_rw [Real.rpow_two]
    _ = ∑ i : α, ∑ j : β, ‖B i j‖ ^ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
    _ = ∑ j : β, ∑ i : α, ‖B i j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : β, ‖WithLp.toLp 2 (fun i : α ↦ B i j)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]

private lemma toEuclideanLin_col_eq {α β γ : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β 𝕜) (B : Matrix β γ 𝕜) (j : γ) :
    A.toEuclideanLin (WithLp.toLp 2 (fun k : β ↦ B k j)) =
      WithLp.toLp 2 (fun i : α ↦ (A * B) i j) := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, Matrix.mul_apply,
    dotProduct]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius residual splitting for exact DMD.** For any snapshot pair
`X X' : Matrix n s 𝕜` and candidate operator `M : Matrix n n 𝕜`, the squared Frobenius residual
splits orthogonally around `dmdOperator X X' = X' * X⁺`:
`‖X' - M * X‖ ^ 2 = ‖X' - dmdOperator X X' * X‖ ^ 2 + ‖(M - dmdOperator X X') * X‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq_dmdOperator (X X' : Matrix n s 𝕜) (M : Matrix n n 𝕜) :
    ‖X' - M * X‖ ^ 2 =
      ‖X' - dmdOperator X X' * X‖ ^ 2 + ‖(M - dmdOperator X X') * X‖ ^ 2 := by
  classical
  have h1 : ‖X' - M * X‖ ^ 2 = ‖Xᴴ * Mᴴ - X'ᴴ‖ ^ 2 := by
    rw [← frobenius_norm_conjTranspose (X' - M * X), conjTranspose_sub, conjTranspose_mul,
      ← norm_neg, neg_sub]
  have h2 : ‖X' - dmdOperator X X' * X‖ ^ 2 =
      ‖((1 : Matrix s s 𝕜) - Xᴴ * Xᴴ.pinv) * X'ᴴ‖ ^ 2 := by
    rw [← frobenius_norm_conjTranspose (X' - dmdOperator X X' * X), dmdOperator_def,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ← Matrix.pinv_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have h3 : ‖(M - dmdOperator X X') * X‖ ^ 2 = ‖Xᴴ * (Mᴴ - Xᴴ.pinv * X'ᴴ)‖ ^ 2 := by
    rw [← frobenius_norm_conjTranspose ((M - dmdOperator X X') * X), dmdOperator_def,
      conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, ← Matrix.pinv_conjTranspose]
  rw [h1, h2, h3, frobenius_norm_sq_eq_sum_col_sq, frobenius_norm_sq_eq_sum_col_sq,
    frobenius_norm_sq_eq_sum_col_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let b : EuclideanSpace 𝕜 s := WithLp.toLp 2 (fun i : s ↦ X'ᴴ i j)
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun i : n ↦ Mᴴ i j)
  have hrow := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv Xᴴ b x
  have hL : Xᴴ.toEuclideanLin x - b = WithLp.toLp 2 (fun i : s ↦ (Xᴴ * Mᴴ - X'ᴴ) i j) := by
    rw [toEuclideanLin_col_eq Xᴴ Mᴴ j]
    rfl
  have hR1 : Xᴴ.toEuclideanLin (x - Xᴴ.pinv.toEuclideanLin b) =
      WithLp.toLp 2 (fun i : s ↦ (Xᴴ * (Mᴴ - Xᴴ.pinv * X'ᴴ)) i j) := by
    rw [toEuclideanLin_col_eq Xᴴ.pinv X'ᴴ j]
    have hdiff : x - WithLp.toLp 2 (fun k : n ↦ (Xᴴ.pinv * X'ᴴ) k j) =
        WithLp.toLp 2 (fun k : n ↦ (Mᴴ - Xᴴ.pinv * X'ᴴ) k j) := rfl
    rw [hdiff, toEuclideanLin_col_eq]
  have hR2 : ((1 : Matrix s s 𝕜) - Xᴴ * Xᴴ.pinv).toEuclideanLin b =
      WithLp.toLp 2 (fun i : s ↦ (((1 : Matrix s s 𝕜) - Xᴴ * Xᴴ.pinv) * X'ᴴ) i j) :=
    toEuclideanLin_col_eq ((1 : Matrix s s 𝕜) - Xᴴ * Xᴴ.pinv) X'ᴴ j
  rw [hL, hR1, hR2, add_comm] at hrow
  exact hrow

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius least-squares optimality of exact DMD.** For every `M : Matrix n n 𝕜`,
`‖X' - dmdOperator X X' * X‖ ≤ ‖X' - M * X‖` in the Frobenius norm. -/
theorem frobenius_norm_sub_dmdOperator_le (X X' : Matrix n s 𝕜) (M : Matrix n n 𝕜) :
    ‖X' - dmdOperator X X' * X‖ ≤ ‖X' - M * X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_mul_sq_eq_dmdOperator X X' M]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Characterization of Frobenius least-squares minimizers for `M * X ≈ X'`: a matrix
`M : Matrix n n 𝕜` achieves the minimal Frobenius residual if and only if
`M * X = dmdOperator X X' * X`. -/
theorem frobenius_norm_sub_mul_eq_iff (X X' : Matrix n s 𝕜) (M : Matrix n n 𝕜) :
    (∀ N : Matrix n n 𝕜, ‖X' - M * X‖ ≤ ‖X' - N * X‖) ↔ M * X = dmdOperator X X' * X := by
  refine ⟨fun hmin ↦ ?_, fun hEq N ↦ by rw [hEq]; exact frobenius_norm_sub_dmdOperator_le X X' N⟩
  have hle : ‖X' - M * X‖ ^ 2 ≤ ‖X' - dmdOperator X X' * X‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin (dmdOperator X X'))
  rw [frobenius_norm_sub_mul_sq_eq_dmdOperator X X' M] at hle
  have hzero : ‖(M - dmdOperator X X') * X‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg ((M - dmdOperator X X') * X)]) (norm_nonneg _)
  have hsub : (M - dmdOperator X X') * X = 0 := norm_eq_zero.mp hzero
  rw [Matrix.sub_mul, sub_eq_zero] at hsub
  exact hsub

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean minimum-Frobenius-norm decomposition.** For every `M : Matrix n n 𝕜` satisfying
`M * X = dmdOperator X X' * X`, one has
`‖M‖ ^ 2 = ‖dmdOperator X X'‖ ^ 2 + ‖M - dmdOperator X X'‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_dmdOperator_add_sub {X X' : Matrix n s 𝕜} {M : Matrix n n 𝕜}
    (hMX : M * X = dmdOperator X X' * X) :
    ‖M‖ ^ 2 = ‖dmdOperator X X'‖ ^ 2 + ‖M - dmdOperator X X'‖ ^ 2 := by
  classical
  have h1 : ‖M‖ ^ 2 = ‖Mᴴ‖ ^ 2 := by rw [frobenius_norm_conjTranspose]
  have h2 : ‖dmdOperator X X'‖ ^ 2 = ‖Xᴴ.pinv * X'ᴴ‖ ^ 2 := by
    rw [← frobenius_norm_conjTranspose, dmdOperator_def, conjTranspose_mul,
      ← Matrix.pinv_conjTranspose]
  have h3 : ‖M - dmdOperator X X'‖ ^ 2 = ‖Mᴴ - Xᴴ.pinv * X'ᴴ‖ ^ 2 := by
    rw [← frobenius_norm_conjTranspose, dmdOperator_def, conjTranspose_sub, conjTranspose_mul,
      ← Matrix.pinv_conjTranspose]
  have hconj : Xᴴ * Mᴴ = (Xᴴ * Xᴴ.pinv) * X'ᴴ := by
    have h := congrArg conjTranspose hMX
    simp only [dmdOperator_def, conjTranspose_mul, ← Matrix.pinv_conjTranspose] at h
    simpa only [Matrix.mul_assoc] using h
  rw [h1, h2, h3, frobenius_norm_sq_eq_sum_col_sq, frobenius_norm_sq_eq_sum_col_sq,
    frobenius_norm_sq_eq_sum_col_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let b : EuclideanSpace 𝕜 s := WithLp.toLp 2 (fun i : s ↦ X'ᴴ i j)
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun i : n ↦ Mᴴ i j)
  have hls : Xᴴ.IsLeastSquaresSol b x := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, toEuclideanLin_col_eq,
      toEuclideanLin_col_eq, hconj]
  have hrow := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hls
  have hpinv : Xᴴ.pinv.toEuclideanLin b = WithLp.toLp 2 (fun i : n ↦ (Xᴴ.pinv * X'ᴴ) i j) :=
    toEuclideanLin_col_eq Xᴴ.pinv X'ᴴ j
  have hsub : x - WithLp.toLp 2 (fun i : n ↦ (Xᴴ.pinv * X'ᴴ) i j) =
      WithLp.toLp 2 (fun i : n ↦ (Mᴴ - Xᴴ.pinv * X'ᴴ) i j) := rfl
  rw [hpinv, hsub] at hrow
  exact hrow

open scoped Matrix.Norms.Frobenius in
/-- `dmdOperator X X'` has minimal Frobenius norm among all `M : Matrix n n 𝕜` with
`M * X = dmdOperator X X' * X`. -/
theorem frobenius_norm_dmdOperator_le {X X' : Matrix n s 𝕜} {M : Matrix n n 𝕜}
    (hMX : M * X = dmdOperator X X' * X) :
    ‖dmdOperator X X'‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_dmdOperator_add_sub hMX]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Among all `M : Matrix n n 𝕜` with `M * X = dmdOperator X X' * X`, equality
`‖M‖ = ‖dmdOperator X X'‖` holds if and only if `M = dmdOperator X X'`. -/
theorem frobenius_norm_eq_dmdOperator_iff {X X' : Matrix n s 𝕜} {M : Matrix n n 𝕜}
    (hMX : M * X = dmdOperator X X' * X) :
    ‖M‖ = ‖dmdOperator X X'‖ ↔ M = dmdOperator X X' := by
  refine ⟨fun hnorm ↦ ?_, fun hEq ↦ congrArg norm hEq⟩
  have hsq := frobenius_norm_sq_eq_dmdOperator_add_sub hMX
  rw [hnorm] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

open scoped Matrix.Norms.Frobenius in
/-- **Unique minimum-Frobenius-norm characterization of the exact DMD operator.**
`dmdOperator X X' = X' * X⁺` is the unique matrix minimizing `‖X' - M * X‖` in the Frobenius norm
that has minimal Frobenius norm among all minimizers. -/
theorem existsUnique_dmdOperator_frobenius_min (X X' : Matrix n s 𝕜) :
    ∃! M : Matrix n n 𝕜,
      (∀ N : Matrix n n 𝕜, ‖X' - M * X‖ ≤ ‖X' - N * X‖) ∧
        ∀ N : Matrix n n 𝕜, (∀ K : Matrix n n 𝕜, ‖X' - N * X‖ ≤ ‖X' - K * X‖) → ‖M‖ ≤ ‖N‖ := by
  refine ⟨dmdOperator X X',
    ⟨frobenius_norm_sub_dmdOperator_le X X', fun N hN ↦
      frobenius_norm_dmdOperator_le ((frobenius_norm_sub_mul_eq_iff X X' N).mp hN)⟩, ?_⟩
  rintro M ⟨hM, hmin⟩
  have hMX : M * X = dmdOperator X X' * X := (frobenius_norm_sub_mul_eq_iff X X' M).mp hM
  have hle₁ : ‖M‖ ≤ ‖dmdOperator X X'‖ := hmin _ (frobenius_norm_sub_dmdOperator_le X X')
  have hle₂ : ‖dmdOperator X X'‖ ≤ ‖M‖ := frobenius_norm_dmdOperator_le hMX
  exact (frobenius_norm_eq_dmdOperator_iff hMX).mp (le_antisymm hle₁ hle₂)

/-- **Exact operator recovery under full row rank.** If `X' = A * X` and `X` has full row rank
(`Function.Injective X.vecMul`), then `dmdOperator X X' = A`. -/
theorem dmdOperator_eq_of_mul_of_vecMul_injective {X X' : Matrix n s 𝕜} {A : Matrix n n 𝕜}
    (hX' : X' = A * X) (hX : Function.Injective X.vecMul) :
    dmdOperator X X' = A := by
  classical
  have hunit : IsUnit (X * Xᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr
      hX)
  rw [dmdOperator_def, hX', Matrix.pinv_eq_of_vecMul_injective hX, Matrix.mul_assoc,
    ← Matrix.mul_assoc X Xᴴ (X * Xᴴ)⁻¹, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

end ExactDMD

/-! ### 3. Compact SVD pseudoinverse and reduced DMD operator -/

section DMDModesDefs

variable {𝕜 n s r : Type*} [RCLike 𝕜] [Fintype s] [Fintype r] [DecidableEq r]

/-- The exact DMD mode matrix `Φ = X' * V * Σ⁻¹ * W : Matrix n r 𝕜` associated with a matrix `W`
of eigenvectors of the reduced operator `dmdReduced X' U V σ`. -/
@[expose, nolint defsWithUnderscore]
def dmdModes (X' : Matrix n s 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) (W : Matrix r r 𝕜) :
    Matrix n r 𝕜 :=
  X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W

/-- Definitional formula for `dmdModes`. -/
theorem dmdModes_def (X' : Matrix n s 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) (W : Matrix r r 𝕜) :
    dmdModes X' V σ W = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W := rfl

/-- When the eigenvector matrix `W` is zero, the exact DMD mode matrix is zero. -/
@[simp, grind =]
theorem dmdModes_zero_right (X' : Matrix n s 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) :
    dmdModes X' V σ 0 = 0 := by
  rw [dmdModes_def, Matrix.mul_zero]

/-- When the shifted snapshot matrix `X'` is zero, the exact DMD mode matrix is zero. -/
@[simp, grind =]
theorem dmdModes_zero_left (V : Matrix s r 𝕜) (σ : r → ℝ) (W : Matrix r r 𝕜) :
    dmdModes (0 : Matrix n s 𝕜) V σ W = 0 := by
  rw [dmdModes_def, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

end DMDModesDefs

section ReducedDMD

variable {𝕜 n s r : Type*} [RCLike 𝕜] [Fintype n] [Fintype s] [Fintype r] [DecidableEq r]

private lemma diagonal_ofReal_mul_inv {σ : r → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i : r ↦ (σ i : 𝕜)) * diagonal (fun i : r ↦ ((σ i)⁻¹ : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hne : (σ i : 𝕜) ≠ 0 := by exact_mod_cast (hσ i).ne'
  exact mul_inv_cancel₀ hne

private lemma diagonal_inv_mul_ofReal {σ : r → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i : r ↦ ((σ i)⁻¹ : 𝕜)) * diagonal (fun i : r ↦ (σ i : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hne : (σ i : 𝕜) ≠ 0 := by exact_mod_cast (hσ i).ne'
  exact inv_mul_cancel₀ hne

/-- **Compact SVD pseudoinverse formula.** Given a compact orthonormal SVD
`X = U * diagonal σ * Vᴴ` with `Uᴴ * U = 1`, `Vᴴ * V = 1`, and strictly positive singular values
`∀ i, 0 < σ i`, the Moore–Penrose pseudoinverse is `X.pinv = V * diagonal σ⁻¹ * Uᴴ`. -/
theorem pinv_eq_of_compact_svd {X : Matrix n s 𝕜} {U : Matrix n r 𝕜} {V : Matrix s r 𝕜}
    {σ : r → ℝ} (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i) :
    X.pinv = V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ := by
  let S : Matrix r r 𝕜 := diagonal (fun i ↦ (σ i : 𝕜))
  let Sinv : Matrix r r 𝕜 := diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))
  have hSSinv : S * Sinv = 1 := diagonal_ofReal_mul_inv hσ
  have hSinvS : Sinv * S = 1 := diagonal_inv_mul_ofReal hσ
  have hXG : (U * S * Vᴴ) * (V * Sinv * Uᴴ) = U * Uᴴ := by
    calc (U * S * Vᴴ) * (V * Sinv * Uᴴ)
        = U * (S * ((Vᴴ * V) * Sinv)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hV, Matrix.one_mul, hSSinv, Matrix.mul_one]
  have hGX : (V * Sinv * Uᴴ) * (U * S * Vᴴ) = V * Vᴴ := by
    calc (V * Sinv * Uᴴ) * (U * S * Vᴴ)
        = V * (Sinv * ((Uᴴ * U) * S)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU, Matrix.one_mul, hSinvS, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, show X = U * S * Vᴴ from hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * S * Vᴴ) * (V * Sinv * Uᴴ) * (U * S * Vᴴ)
        = U * (Uᴴ * U) * S * Vᴴ := by rw [hXG]; simp only [Matrix.mul_assoc]
      _ = U * S * Vᴴ := by rw [hU, Matrix.mul_one]
  · calc (V * Sinv * Uᴴ) * (U * S * Vᴴ) * (V * Sinv * Uᴴ)
        = V * (Vᴴ * V) * Sinv * Uᴴ := by rw [hGX]; simp only [Matrix.mul_assoc]
      _ = V * Sinv * Uᴴ := by rw [hV, Matrix.mul_one]
  · rw [hXG]
    exact isHermitian_mul_conjTranspose_self U
  · rw [hGX]
    exact isHermitian_mul_conjTranspose_self V

/-- **Compact SVD representation of the exact DMD operator.** Given a compact orthonormal SVD
`X = U * diagonal σ * Vᴴ` with `Uᴴ * U = 1`, `Vᴴ * V = 1`, and strictly positive singular values
`∀ i, 0 < σ i`, one has `dmdOperator X X' = X' * V * diagonal σ⁻¹ * Uᴴ`. -/
theorem dmdOperator_eq_of_compact_svd {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i) :
    dmdOperator X X' = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ := by
  rw [dmdOperator_def, pinv_eq_of_compact_svd hX hU hV hσ]
  simp only [Matrix.mul_assoc]

/-- **Tolerance-truncated SVD representation of the DMD operator.** Given any compact orthonormal
SVD `X = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`) and truncation threshold
`tol : ℝ`, the exact DMD operator on the tolerance-truncated snapshot matrix `X.truncSvdTol tol`
equals `X' * V * diagonal (fun i ↦ if 0 < σ i ∧ tol ≤ σ i then (σ i)⁻¹ else 0) * Uᴴ`. -/
theorem dmdOperator_truncSvdTol_eq_of_svd [DecidableEq s] {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (tol : ℝ) :
    dmdOperator (X.truncSvdTol tol) X' =
      X' * V * diagonal (fun i ↦ if 0 < σ i ∧ tol ≤ σ i then ((σ i)⁻¹ : 𝕜) else 0) * Uᴴ := by
  rw [dmdOperator_def, ← Matrix.truncSvdPinv_eq_pinv_truncSvdTol,
    Matrix.truncSvdPinv_eq_of_svd hX hU hV hσ tol]
  simp only [Matrix.mul_assoc]

/-- The reduced-order DMD matrix `A_tilde = Uᴴ * X' * V * Σ⁻¹ : Matrix r r 𝕜` obtained by
projecting onto the left singular subspace spanned by the columns of `U`. -/
@[expose, nolint defsWithUnderscore]
def dmdReduced (X' : Matrix n s 𝕜) (U : Matrix n r 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) :
    Matrix r r 𝕜 :=
  Uᴴ * X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))

/-- Definitional formula for `dmdReduced`. -/
theorem dmdReduced_def (X' : Matrix n s 𝕜) (U : Matrix n r 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) :
    dmdReduced X' U V σ = Uᴴ * X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) := rfl

/-- The reduced DMD operator is zero when the shifted snapshot matrix `X'` is zero. -/
@[simp, grind =]
theorem dmdReduced_zero (U : Matrix n r 𝕜) (V : Matrix s r 𝕜) (σ : r → ℝ) :
    dmdReduced (0 : Matrix n s 𝕜) U V σ = 0 := by
  rw [dmdReduced_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- **POD / Galerkin projection identity for the reduced DMD operator.** Under a compact
orthonormal SVD `X = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 < σ`), the reduced
operator equals the orthogonal projection `Uᴴ * dmdOperator X X' * U`. -/
theorem dmdReduced_eq_conj {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i) :
    dmdReduced X' U V σ = Uᴴ * dmdOperator X X' * U := by
  rw [dmdOperator_eq_of_compact_svd X' hX hU hV hσ, dmdReduced_def]
  calc Uᴴ * X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))
      = Uᴴ * X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * (Uᴴ * U) := by
          rw [hU, Matrix.mul_one]
    _ = Uᴴ * (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ) * U := by
          simp only [Matrix.mul_assoc]

/-- **Reduced-order state evolution (projected dynamics).** If `x_k = U *ᵥ x_tilde_k` and
`x_{k+1} = dmdOperator X X' *ᵥ x_k`, then the projected state satisfies
`Uᴴ *ᵥ x_{k+1} = dmdReduced X' U V σ *ᵥ x_tilde_k`. -/
theorem conjTranspose_mulVec_dmdOperator_eq_dmdReduced {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i)
    (x_tilde : r → 𝕜) :
    Uᴴ *ᵥ (dmdOperator X X' *ᵥ (U *ᵥ x_tilde)) = dmdReduced X' U V σ *ᵥ x_tilde := by
  rw [dmdReduced_eq_conj X' hX hU hV hσ, mulVec_mulVec, mulVec_mulVec]

/-- **Exact lifted state evolution on the POD subspace.** If the shifted snapshots lie in the
column space of `U` (`U * Uᴴ * X' = X'`), then evolving in reduced coordinates and lifting via `U`
agrees identically with applying `dmdOperator X X'`:
`U *ᵥ (dmdReduced X' U V σ *ᵥ x_tilde) = dmdOperator X X' *ᵥ (U *ᵥ x_tilde)`. -/
theorem mulVec_dmdReduced_eq_dmdOperator_of_range {X : Matrix n s 𝕜} {X' : Matrix n s 𝕜}
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hRange : U * Uᴴ * X' = X') (x_tilde : r → 𝕜) :
    U *ᵥ (dmdReduced X' U V σ *ᵥ x_tilde) = dmdOperator X X' *ᵥ (U *ᵥ x_tilde) := by
  rw [dmdOperator_eq_of_compact_svd X' hX hU hV hσ, dmdReduced_def, mulVec_mulVec, mulVec_mulVec]
  congr 1
  calc U * (Uᴴ * X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)))
      = (U * Uᴴ * X') * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) := by simp only [Matrix.mul_assoc]
    _ = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * (Uᴴ * U) := by
          rw [hRange, hU, Matrix.mul_one]
    _ = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ * U := by simp only [Matrix.mul_assoc]

/-! ### 4. Exact DMD modes and the Tu et al. eigenpair theorem -/

/-- **Tu et al. Exact DMD Eigenpair Theorem (matrix form).** Given a compact orthonormal SVD
`X = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 < σ`), if the reduced operator satisfies
`dmdReduced X' U V σ * W = W * diagonal lam`, then the exact DMD modes `Φ = dmdModes X' V σ W`
satisfy `dmdOperator X X' * Φ = Φ * diagonal lam`. -/
theorem dmdOperator_mul_dmdModes_eq {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ} {W : Matrix r r 𝕜} {lam : r → 𝕜}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i)
    (heig : dmdReduced X' U V σ * W = W * diagonal lam) :
    dmdOperator X X' * dmdModes X' V σ W = dmdModes X' V σ W * diagonal lam := by
  rw [dmdOperator_eq_of_compact_svd X' hX hU hV hσ, dmdModes_def]
  calc (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ) *
        (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W)
      = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * (dmdReduced X' U V σ * W) := by
          rw [dmdReduced_def]
          simp only [Matrix.mul_assoc]
    _ = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * (W * diagonal lam) := by rw [heig]
    _ = X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W * diagonal lam := by
          simp only [Matrix.mul_assoc]

/-- **Tu et al. Exact DMD Eigenpair Theorem (vector / columnwise form).** For any eigenpair
`dmdReduced X' U V σ *ᵥ w = μ • w`, the exact DMD mode `φ = (X' * V * Σ⁻¹) *ᵥ w` satisfies
`dmdOperator X X' *ᵥ φ = μ • φ`. -/
theorem dmdOperator_mulVec_dmdMode_eq {X : Matrix n s 𝕜} (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ} {w : r → 𝕜} {μ : 𝕜}
    (hX : X = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i)
    (heig : dmdReduced X' U V σ *ᵥ w = μ • w) :
    let φ := (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))) *ᵥ w
    dmdOperator X X' *ᵥ φ = μ • φ := by
  intro φ
  dsimp only [φ]
  rw [dmdOperator_eq_of_compact_svd X' hX hU hV hσ, mulVec_mulVec]
  have hassoc : (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ) *
      (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))) =
      (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))) * dmdReduced X' U V σ := by
    rw [dmdReduced_def]
    simp only [Matrix.mul_assoc]
  rw [hassoc, ← mulVec_mulVec, heig, mulVec_smul]

/-- **Projection of an exact DMD mode onto the POD basis.** For any eigenpair
`dmdReduced X' U V σ *ᵥ w = μ • w`, the exact DMD mode `φ = (X' * V * Σ⁻¹) *ᵥ w` satisfies
`Uᴴ *ᵥ φ = μ • w`. -/
theorem conjTranspose_mulVec_dmdMode_eq (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ} {w : r → 𝕜} {μ : 𝕜}
    (heig : dmdReduced X' U V σ *ᵥ w = μ • w) :
    Uᴴ *ᵥ ((X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))) *ᵥ w) = μ • w := by
  rw [mulVec_mulVec]
  simpa only [dmdReduced_def, Matrix.mul_assoc] using heig

/-- **Nontriviality of exact DMD modes for nonzero eigenvalues.** If
`dmdReduced X' U V σ *ᵥ w = μ • w` with `μ ≠ 0` and `w ≠ 0`, then the exact DMD mode
`φ = (X' * V * Σ⁻¹) *ᵥ w` is nonzero. -/
theorem dmdMode_ne_zero (X' : Matrix n s 𝕜)
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ} {w : r → 𝕜} {μ : 𝕜}
    (heig : dmdReduced X' U V σ *ᵥ w = μ • w) (hμ : μ ≠ 0) (hw : w ≠ 0) :
    (X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))) *ᵥ w ≠ 0 := by
  intro hzero
  have hproj := conjTranspose_mulVec_dmdMode_eq X' heig
  rw [hzero, mulVec_zero] at hproj
  exact (smul_ne_zero hμ hw) hproj.symm

/-- **Exact vs. projected DMD modes when `range X' ⊆ range U`.** If `U * Uᴴ * X' = X'` and
`dmdReduced X' U V σ * W = W * diagonal lam`, then the exact DMD mode matrix coincides with the
scaled projected mode matrix `U * W * diagonal lam`. -/
theorem dmdModes_eq_mul_diagonal_of_range {X' : Matrix n s 𝕜}
    {U : Matrix n r 𝕜} {V : Matrix s r 𝕜} {σ : r → ℝ} {W : Matrix r r 𝕜} {lam : r → 𝕜}
    (hRange : U * Uᴴ * X' = X')
    (heig : dmdReduced X' U V σ * W = W * diagonal lam) :
    dmdModes X' V σ W = U * W * diagonal lam := by
  rw [dmdModes_def]
  calc X' * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W
      = (U * Uᴴ * X') * V * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * W := by rw [hRange]
    _ = U * (dmdReduced X' U V σ * W) := by
          rw [dmdReduced_def]
          simp only [Matrix.mul_assoc]
    _ = U * W * diagonal lam := by rw [heig, Matrix.mul_assoc]

end ReducedDMD

/-! ### 5. Continuous-time modal reconstruction and ODE dynamics -/

section Reconstruction

variable {n r : Type*}

/-- Continuous-time DMD frequency `ω_j = log(λ_j) / Δt` associated with discrete-time eigenvalue
`lam j : ℂ` and sampling interval `Δt : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdFreq (Δt : ℝ) (lam : r → ℂ) (j : r) : ℂ :=
  Complex.log (lam j) / (Δt : ℂ)

/-- Definitional formula for `dmdFreq`. -/
theorem dmdFreq_def (Δt : ℝ) (lam : r → ℂ) (j : r) :
    dmdFreq Δt lam j = Complex.log (lam j) / (Δt : ℂ) := rfl

/-- Evaluation of `dmdFreq` at mode index `j`. -/
@[simp, grind =]
theorem dmdFreq_apply (Δt : ℝ) (lam : r → ℂ) (j : r) :
    dmdFreq Δt lam j = Complex.log (lam j) / (Δt : ℂ) := rfl

/-- Continuous-time DMD modal trajectory reconstruction
`x(t) = Φ *ᵥ (diagonal (fun j ↦ exp (ω j * t)) *ᵥ b)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdReconstruct [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) (ω : r → ℂ) (b : r → ℂ) (t : ℝ) : n → ℂ :=
  Φ *ᵥ (diagonal (fun j ↦ Complex.exp (ω j * (t : ℂ))) *ᵥ b)

/-- Definitional formula for `dmdReconstruct`. -/
theorem dmdReconstruct_def [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) (ω : r → ℂ) (b : r → ℂ) (t : ℝ) :
    dmdReconstruct Φ ω b t = Φ *ᵥ (diagonal (fun j ↦ Complex.exp (ω j * (t : ℂ))) *ᵥ b) := rfl

/-- **Modal sum expansion of continuous-time DMD reconstruction.**
`dmdReconstruct Φ ω b t = ∑ j, (exp (ω j * t) * b j) • Φ_j`, where `Φ_j = fun i ↦ Φ i j` is the
`j`-th DMD mode column. -/
theorem dmdReconstruct_eq_sum [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) (ω : r → ℂ) (b : r → ℂ) (t : ℝ) :
    dmdReconstruct Φ ω b t =
      ∑ j : r, (Complex.exp (ω j * (t : ℂ)) * b j) • (fun i ↦ Φ i j) := by
  ext i
  rw [dmdReconstruct_def, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Initial condition of continuous-time DMD reconstruction.** At `t = 0`,
`dmdReconstruct Φ ω b 0 = Φ *ᵥ b`. -/
@[simp, grind =]
theorem dmdReconstruct_zero [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) (ω : r → ℂ) (b : r → ℂ) :
    dmdReconstruct Φ ω b 0 = Φ *ᵥ b := by
  rw [dmdReconstruct_def]
  congr 1
  ext j
  simp

/-- **Exact discrete-time sample interpolation.** When all discrete eigenvalues `lam j` are
nonzero and `Δt ≠ 0`, evaluating the continuous-time DMD reconstruction at `t = k * Δt` (`k : ℕ`)
recovers `Φ *ᵥ (diagonal (fun j ↦ lam j ^ k) *ᵥ b)`. -/
theorem dmdReconstruct_nat_mul_dt [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) {Δt : ℝ} {lam : r → ℂ} (hlam : ∀ j, lam j ≠ 0) (hdt : Δt ≠ 0)
    (b : r → ℂ) (k : ℕ) :
    dmdReconstruct Φ (dmdFreq Δt lam) b ((k : ℝ) * Δt) =
      Φ *ᵥ (diagonal (fun j ↦ lam j ^ k) *ᵥ b) := by
  rw [dmdReconstruct_def]
  congr 1
  ext j
  have hdtC : (Δt : ℂ) ≠ 0 := by exact_mod_cast hdt
  have harg : dmdFreq Δt lam j * (((k : ℝ) * Δt : ℝ) : ℂ) = (k : ℂ) * Complex.log (lam j) := by
    rw [dmdFreq_apply, Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hdtC]
  have hexp : Complex.exp (dmdFreq Δt lam j * (((k : ℝ) * Δt : ℝ) : ℂ)) = lam j ^ k := by
    rw [harg, Complex.exp_nat_mul, Complex.exp_log (hlam j)]
  simp only [mulVec_diagonal, hexp]

private lemma pow_mul_eq_mul_diagonal_pow [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℂ} {Φ : Matrix n r ℂ} {lam : r → ℂ}
    (heig : A * Φ = Φ * diagonal lam) (k : ℕ) :
    A ^ k * Φ = Φ * diagonal (fun j ↦ lam j ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, diagonal_one, Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, heig, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    congr 2
    funext j
    rw [pow_succ']

/-- **Exact bridge between continuous-time modal reconstruction and discrete linear evolution.**
If `A * Φ = Φ * diagonal lam` with `∀ j, lam j ≠ 0` and `Δt ≠ 0`, then at every sample time
`t = k * Δt` (`k : ℕ`), the continuous-time DMD reconstruction agrees identically with the
discrete iterate `(A ^ k) *ᵥ (Φ *ᵥ b)`. -/
theorem dmdReconstruct_nat_mul_dt_eq_pow_mulVec [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℂ} {Φ : Matrix n r ℂ} {Δt : ℝ} {lam : r → ℂ}
    (heig : A * Φ = Φ * diagonal lam) (hlam : ∀ j, lam j ≠ 0) (hdt : Δt ≠ 0)
    (b : r → ℂ) (k : ℕ) :
    dmdReconstruct Φ (dmdFreq Δt lam) b ((k : ℝ) * Δt) = (A ^ k) *ᵥ (Φ *ᵥ b) := by
  rw [dmdReconstruct_nat_mul_dt Φ hlam hdt b k, mulVec_mulVec,
    ← pow_mul_eq_mul_diagonal_pow heig k, ← mulVec_mulVec]

/-- **End-to-end SVD-to-reconstruction DMD interpolation.** Given a compact orthonormal SVD
`X = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 < σ`) and reduced eigendecomposition
`dmdReduced X' U V σ * W = W * diagonal lam` with `∀ j, lam j ≠ 0` and `Δt ≠ 0`, the
continuous-time reconstruction from the exact DMD modes `Φ = dmdModes X' V σ W` agrees at every
sample time `t = k * Δt` (`k : ℕ`) with the `k`-step exact DMD iterate
`(dmdOperator X X' ^ k) *ᵥ (Φ *ᵥ b)`. -/
theorem dmdReconstruct_dmdModes_nat_mul_dt {s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [Fintype r] [DecidableEq r]
    {X : Matrix n s ℂ} (X' : Matrix n s ℂ)
    {U : Matrix n r ℂ} {V : Matrix s r ℂ} {σ : r → ℝ} {W : Matrix r r ℂ}
    {Δt : ℝ} {lam : r → ℂ}
    (hX : X = U * diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i)
    (heig : dmdReduced X' U V σ * W = W * diagonal lam)
    (hlam : ∀ j, lam j ≠ 0) (hdt : Δt ≠ 0) (b : r → ℂ) (k : ℕ) :
    dmdReconstruct (dmdModes X' V σ W) (dmdFreq Δt lam) b ((k : ℝ) * Δt) =
      (dmdOperator X X' ^ k) *ᵥ (dmdModes X' V σ W *ᵥ b) :=
  dmdReconstruct_nat_mul_dt_eq_pow_mulVec
    (dmdOperator_mul_dmdModes_eq X' hX hU hV hσ heig) hlam hdt b k

/-- **Continuous-time ODE derivative of DMD reconstruction.** For any mode matrix `Φ`,
frequencies `ω`, initial amplitudes `b`, and time `t : ℝ`,
`d/dt (dmdReconstruct Φ ω b t) = Φ *ᵥ (diagonal (fun j ↦ ω j * exp (ω j * t)) *ᵥ b)`. -/
theorem hasDerivAt_dmdReconstruct [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℂ) (ω : r → ℂ) (b : r → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ dmdReconstruct Φ ω b s)
      (Φ *ᵥ (diagonal (fun j ↦ ω j * Complex.exp (ω j * (t : ℂ))) *ᵥ b)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hfun : (fun s : ℝ ↦ dmdReconstruct Φ ω b s i) =
      fun s : ℝ ↦ ∑ j : r, Φ i j * (Complex.exp (ω j * (s : ℂ)) * b j) := by
    funext s
    rw [dmdReconstruct_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_diagonal]
  have hval : (Φ *ᵥ (diagonal (fun j ↦ ω j * Complex.exp (ω j * (t : ℂ))) *ᵥ b)) i =
      ∑ j : r, Φ i j * (ω j * Complex.exp (ω j * (t : ℂ)) * b j) := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_diagonal]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hC : HasDerivAt (fun z : ℂ ↦ Φ i j * (Complex.exp (ω j * z) * b j))
      (Φ i j * (ω j * Complex.exp (ω j * (t : ℂ)) * b j)) (t : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ ω j * z) (ω j) (t : ℂ) := by
      simpa only [mul_one] using (hasDerivAt_id' (t : ℂ)).const_mul (ω j)
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (ω j * z))
        (Complex.exp (ω j * (t : ℂ)) * ω j) (t : ℂ) :=
      (Complex.hasDerivAt_exp (ω j * (t : ℂ))).comp (t : ℂ) hmul
    simpa only [mul_comm (Complex.exp (ω j * (t : ℂ))) (ω j)] using
      (hexp.mul_const (b j)).const_mul (Φ i j)
  exact hC.comp_ofReal

end Reconstruction

end Papers.arxiv_2110_08442
