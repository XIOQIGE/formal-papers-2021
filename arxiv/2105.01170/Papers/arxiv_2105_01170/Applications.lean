/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha E. Kilmer, Arvind K. Saibaba,
   "Structured Matrix Approximations via Tensor Decompositions", arXiv:2105.01170v1,
   https://arxiv.org/abs/2105.01170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01170.BlockFactorization
public import Papers.arxiv_2105_01170.KroneckerApprox

import PaperLib.LinearAlgebra.TensorProduct.TensorTrain

/-!
# Applications and Numerical Experiments

Formalizes Section 6 (`\label{sec:apps}`, Subsections 6.1 `\label{ssec:ssid}`, 6.2
`\label{ssec:spacetime}`, and 6.3 `\label{ssec:blocktrid}`, `bHank2.tex` lines 807–960) of Kilmer
and Saibaba, *Structured Matrix Approximations via Tensor Decompositions* (`arXiv:2105.01170v1`),
inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* Section 6.1 (Subspace system identification / ERA, TuckerRandERA, and TERA):
  `markovParam`, `eraObsMat`, `eraCtrlMat`, `eraHankelMat`,
  `eraHankelMat_eq_obs_mul_ctrl`, `rank_eraHankelMat_eq`, `eraObsFront`,
  `eraObsBack`, `eraObsFront_mul_eq_eraObsBack`,
  `pinv_eraObsFront_mul_eraObsBack`, `exists_isUnit_of_eraHankelMat_eq_mul`,
  `era_similarity_recovery_of_eq`, `era_similarity_recovery`,
  `hankelAntiDiagPairs`, `card_hankelAntiDiagPairs`, `hankelPattern`,
  `isFrobOrthonormal_hankelPattern`, `isSymm_hankelPattern`,
  `eraHankelMat_eq_structWeighted`, `lateralSlice3_matToTensor_eraHankelMat`,
  `tensorToMat_tucker3Eval_hankelPattern`,
  `frobenius_norm_eraHankelMat_sub_tensorToMat`,
  `frobenius_norm_tensorToMat_tucker3Eval_hankelPattern`, `teraUnweightedTensor`,
  `teraCore`, `lateralSlice3_tucker3Eval_teraCore`,
  `structWeighted_tucker3Eval_teraCore`, `tensorToMat_eraHankelMat_tucker3Core_one`.
* Section 6.2 (Space-time covariance matrices):
  `spaceTimeCovBlock`, `spaceTimeCovMat`,
  `spaceTimeCovMat_eq_patternKronSum`, `symmTwoSidedApprox_spaceTimeCovMat`,
  `posSemidef_symmTwoSidedApprox_spaceTimeCovMat`,
  `posDef_symmTwoSidedApprox_spaceTimeCovMat_add_nugget`, `trace_spaceTimeCovMat`,
  `trace_spaceTimeCovMat_of_diag_one`, `trace_symmTwoSidedApprox_spaceTimeCovMat`,
  `trace_symmTwoSidedApprox_nonneg_and_le`,
  `trace_symmTwoSidedApprox_spaceTimeCovMat_le`, `gaussianSpaceTimeKernel`.
* Section 6.3 (Block-tridiagonal SuiteSparse mode-2 compression):
  `mode2Approx`, `mode2Approx_eq_sum_kronecker`,
  `isBanded_mode2Approx_outer_tridiagPattern`,
  `isBanded_mode2Approx_inner_of_eq_patternKronSum`,
  `isBanded_mode2Approx_tridiagPattern`, `frobenius_norm_sub_mode2Approx`,
  `frobenius_norm_sq_sub_mode2Approx_of_isOrthonormalCols`.
* Concrete witnesses and sharpness counterexamples:
  `era_recovery_and_rank_erratum_witness`,
  `hankelAntiDiagPairs_last_erratum_witness`,
  `hankelPattern_unrepaired_scale_erratum_witness`, `spaceTimeCov_fin_two_witness`,
  `mode2Approx_tridiag_fin_two_witness`, `mode2Approx_tridiag_fin_three_witness`.

## Source correspondence

* Section 6.1 (`\label{ssec:ssid}`, lines 810–891): `markovParam` (lines 817–822),
  `eraObsMat`, `eraCtrlMat`, `eraHankelMat` (lines 825–835),
  `eraHankelMat_eq_obs_mul_ctrl`, `rank_eraHankelMat_eq` (lines 834–836),
  `eraObsFront`, `eraObsBack`, `eraObsFront_mul_eq_eraObsBack`,
  `pinv_eraObsFront_mul_eraObsBack` (lines 837–839),
  `era_similarity_recovery` (lines 840–843), `hankelAntiDiagPairs`,
  `hankelPattern`, `lateralSlice3_matToTensor_eraHankelMat` (lines 848–852),
  `tensorToMat_tucker3Eval_hankelPattern`,
  `frobenius_norm_eraHankelMat_sub_tensorToMat`,
  `frobenius_norm_tensorToMat_tucker3Eval_hankelPattern` (lines 857–871),
  `teraUnweightedTensor`, `teraCore`, `lateralSlice3_tucker3Eval_teraCore`,
  `structWeighted_tucker3Eval_teraCore`, and
  `tensorToMat_eraHankelMat_tucker3Core_one` (lines 883–890).
* Section 6.2 (`\label{ssec:spacetime}`, lines 894–928): `spaceTimeCovBlock`,
  `spaceTimeCovMat`, `spaceTimeCovMat_eq_patternKronSum` (lines 901–908),
  `symmTwoSidedApprox_spaceTimeCovMat` (line 912),
  `posSemidef_symmTwoSidedApprox_spaceTimeCovMat` (line 905),
  `gaussianSpaceTimeKernel` (line 923), `trace_spaceTimeCovMat`,
  `trace_spaceTimeCovMat_of_diag_one`, `trace_symmTwoSidedApprox_spaceTimeCovMat`,
  `trace_symmTwoSidedApprox_spaceTimeCovMat_le` (lines 925–926), and
  `posDef_symmTwoSidedApprox_spaceTimeCovMat_add_nugget` (line 928).
* Section 6.3 (`\label{ssec:blocktrid}`, lines 930–959): `mode2Approx`,
  `mode2Approx_eq_sum_kronecker` (lines 931–932, 952–953),
  `isBanded_mode2Approx_outer_tridiagPattern`,
  `isBanded_mode2Approx_inner_of_eq_patternKronSum`,
  `isBanded_mode2Approx_tridiagPattern` (line 954), and
  `frobenius_norm_sub_mode2Approx` (line 957).

## Formalization notes

1. **Section 6.1 (`bHank2.tex` line 836)**: States that the observability matrix
   $\mathbf{O}_s \in \mathbb{R}^{(sm)\times d}$ and controllability matrix
   $\mathbf{C}_s \in \mathbb{R}^{d\times (sn)}$ "both have rank $n$" (using the input dimension
   $n$ instead of the state dimension $d$, right after stating $\mathrm{rank}(\mathbf{H}_s)=d$ on
   line 834); the rank-$d$ statement is formalized in `rank_eraHankelMat_eq` (sharpness witness:
   `era_recovery_and_rank_erratum_witness`, with `d = 2, m = 1, n = 1, s = 2` and
   `rank(O_2) = 2 = rank(C_2) ≠ 1 = n`).
2. **Section 6.1 (`bHank2.tex` line 849)**: Writes the second branch for $\eta_k$ with strict right
   inequality $s < k < 2s - 1$, omitting $k = 2s - 1$ (where $\eta_{2s-1} = 1$); the uniform
   formula for all `k : Fin (2 * s - 1)` is formalized in `card_hankelAntiDiagPairs` (endpoint
   witness: `hankelAntiDiagPairs_last_erratum_witness`).
3. **Section 6.1 (`bHank2.tex` line 850)**: States each Hankel pattern matrix $\mathbf{E}_k$ takes
   value $\sqrt{\eta_k}$ on $i + j - 1 = k$ instead of $1/\sqrt{\eta_k}$, which breaks unit
   Frobenius norm $\|\mathbf{E}_k\|_F = 1$ and $\mathcal{M}_{\mathcal{E}}[\mathcal{T}_{\mathcal{E}}[
   \mathbf{H}_s]] = \mathbf{H}_s$ whenever $\eta_k > 1$; the normalized family is formalized in
   `hankelPattern` using `Matrix.normIndicator` (sharpness witness:
   `hankelPattern_unrepaired_scale_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Subspace System Identification, ERA, TuckerRandERA, and TERA -/

section SubspaceSystemID

section MarkovAndHankel

/-- The `k`-th Markov parameter `h_k` of a discrete LTI system `(A, B, C, D)`: equals `D` when
`k = 0` and `C * A ^ (k - 1) * B` when `k > 0`. -/
def markovParam {d m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (D : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    Matrix (Fin m) (Fin n) R :=
  if k = 0 then D else C * A ^ (k - 1) * B
/-- Definitional expansion of `markovParam`. -/
theorem markovParam_def {d m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (D : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    markovParam A B C D k = if k = 0 then D else C * A ^ (k - 1) * B := rfl
@[simp, grind =] theorem markovParam_zero {d m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (D : Matrix (Fin m) (Fin n) R) :
    markovParam A B C D 0 = D := rfl
@[simp, grind =] theorem markovParam_succ {d m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (D : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    markovParam A B C D (k + 1) = C * A ^ k * B := rfl

/-- The `s`-block observability matrix `O_s` with `i`-th `m × d` block row `C * A ^ i.1`. -/
def eraObsMat {d m : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (C : Matrix (Fin m) (Fin d) R) :
    Matrix (Fin s × Fin m) (Fin d) R :=
  Matrix.of fun iu r ↦ (C * A ^ iu.1.1) iu.2 r
/-- Definitional expansion of `eraObsMat`. -/
theorem eraObsMat_def {d m : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (C : Matrix (Fin m) (Fin d) R) :
    eraObsMat s A C = Matrix.of fun iu r ↦ (C * A ^ iu.1.1) iu.2 r := rfl
@[simp, grind =] theorem eraObsMat_apply {d m : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (C : Matrix (Fin m) (Fin d) R)
    (iu : Fin s × Fin m) (r : Fin d) :
    eraObsMat s A C iu r = (C * A ^ iu.1.1) iu.2 r := rfl

/-- The `s`-block controllability matrix `C_s` with `j`-th `d × n` block column `A ^ j.1 * B`. -/
def eraCtrlMat {d n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R) :
    Matrix (Fin d) (Fin s × Fin n) R :=
  Matrix.of fun r jv ↦ (A ^ jv.1.1 * B) r jv.2
/-- Definitional expansion of `eraCtrlMat`. -/
theorem eraCtrlMat_def {d n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R) :
    eraCtrlMat s A B = Matrix.of fun r jv ↦ (A ^ jv.1.1 * B) r jv.2 := rfl
@[simp, grind =] theorem eraCtrlMat_apply {d n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (r : Fin d) (jv : Fin s × Fin n) :
    eraCtrlMat s A B r jv = (A ^ jv.1.1 * B) r jv.2 := rfl

/-- The `s × s` block-Hankel matrix `H_s` with `(i, j)` block `C * A ^ (i.1 + j.1) * B`. -/
def eraHankelMat {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) :
    Matrix (Fin s × Fin m) (Fin s × Fin n) R :=
  Matrix.of fun iu jv ↦ (C * A ^ (iu.1.1 + jv.1.1) * B) iu.2 jv.2
/-- Definitional expansion of `eraHankelMat`. -/
theorem eraHankelMat_def {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) :
    eraHankelMat s A B C = Matrix.of fun iu jv ↦ (C * A ^ (iu.1.1 + jv.1.1) * B) iu.2 jv.2 := rfl
@[simp, grind =] theorem eraHankelMat_apply {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (iu : Fin s × Fin m) (jv : Fin s × Fin n) :
    eraHankelMat s A B C iu jv = (C * A ^ (iu.1.1 + jv.1.1) * B) iu.2 jv.2 := rfl

/-- Exact factorization of the ERA block-Hankel matrix into observability and controllability
factors: `eraHankelMat s A B C = eraObsMat s A C * eraCtrlMat s A B`. -/
theorem eraHankelMat_eq_obs_mul_ctrl {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) :
    eraHankelMat s A B C = eraObsMat s A C * eraCtrlMat s A B := by
  ext iu jv
  rw [eraHankelMat_apply, Matrix.mul_apply (M := eraObsMat s A C)]
  simp only [eraObsMat_apply, eraCtrlMat_apply]
  rw [← Matrix.mul_apply (M := C * A ^ iu.1.1) (N := A ^ jv.1.1 * B), pow_add]
  simp only [Matrix.mul_assoc]

/-- ERA rank theorem: if both `eraObsMat s A C` and `eraCtrlMat s A B` have full rank equal to
the state dimension `d`, then `eraHankelMat s A B C` also has rank `d`. -/
theorem rank_eraHankelMat_eq {d m n : ℕ} {K : Type*} [Field K] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) K) (B : Matrix (Fin d) (Fin n) K)
    (C : Matrix (Fin m) (Fin d) K)
    (hO : (eraObsMat s A C).rank = d) (hC : (eraCtrlMat s A B).rank = d) :
    (eraHankelMat s A B C).rank = d := by
  rw [eraHankelMat_eq_obs_mul_ctrl]
  have hsyl := rank_add_rank_le_card_add_rank_mul (eraObsMat s A C) (eraCtrlMat s A B)
  rw [hO, hC, Fintype.card_fin] at hsyl
  have hle := rank_mul_le_left (eraObsMat s A C) (eraCtrlMat s A B)
  omega

end MarkovAndHankel

section ShiftAndRecovery

/-- Leading `s` block rows of an `(s + 1)`-block tall matrix `Θ`. -/
def eraObsFront {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) : Matrix (Fin s × Fin m) (Fin d) R :=
  Matrix.of fun iu r ↦ Θ (iu.1.castSucc, iu.2) r
/-- Definitional expansion of `eraObsFront`. -/
theorem eraObsFront_def {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) :
    eraObsFront Θ = Matrix.of fun iu r ↦ Θ (iu.1.castSucc, iu.2) r := rfl
@[simp, grind =] theorem eraObsFront_apply {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) (iu : Fin s × Fin m) (r : Fin d) :
    eraObsFront Θ iu r = Θ (iu.1.castSucc, iu.2) r := rfl

/-- Trailing `s` block rows of an `(s + 1)`-block tall matrix `Θ`. -/
def eraObsBack {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) : Matrix (Fin s × Fin m) (Fin d) R :=
  Matrix.of fun iu r ↦ Θ (iu.1.succ, iu.2) r
/-- Definitional expansion of `eraObsBack`. -/
theorem eraObsBack_def {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) :
    eraObsBack Θ = Matrix.of fun iu r ↦ Θ (iu.1.succ, iu.2) r := rfl
@[simp, grind =] theorem eraObsBack_apply {s m d : ℕ} {R : Type*}
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) (iu : Fin s × Fin m) (r : Fin d) :
    eraObsBack Θ iu r = Θ (iu.1.succ, iu.2) r := rfl

/-- Right matrix multiplication commutes with `eraObsFront`. -/
theorem eraObsFront_mul_right {s m d k : ℕ} {R : Type*} [Semiring R]
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) (S : Matrix (Fin d) (Fin k) R) :
    eraObsFront (Θ * S) = eraObsFront Θ * S := by
  ext iu r; simp [Matrix.mul_apply]

/-- Right matrix multiplication commutes with `eraObsBack`. -/
theorem eraObsBack_mul_right {s m d k : ℕ} {R : Type*} [Semiring R]
    (Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) R) (S : Matrix (Fin d) (Fin k) R) :
    eraObsBack (Θ * S) = eraObsBack Θ * S := by
  ext iu r; simp [Matrix.mul_apply]

/-- Shift identity for the observability matrix: `O_{s+1}^{(f)} * A = O_{s+1}^{(b)}`. -/
theorem eraObsFront_mul_eq_eraObsBack {s d m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (C : Matrix (Fin m) (Fin d) R) :
    eraObsFront (eraObsMat (s + 1) A C) * A = eraObsBack (eraObsMat (s + 1) A C) := by
  ext iu r
  rw [Matrix.mul_apply, eraObsBack_apply, eraObsMat_apply]
  have hmul : ∑ k : Fin d, eraObsFront (eraObsMat (s + 1) A C) iu k * A k r =
      ((C * A ^ iu.1.1) * A) iu.2 r := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hmul, Matrix.mul_assoc, ← pow_succ, Fin.val_succ]

private lemma pinv_mul_self_eq_one_of_rank_eq {ι : Type*} [Fintype ι] {d : ℕ}
    {M : Matrix ι (Fin d) ℝ} (hM : M.rank = d) : M.pinv * M = 1 := by
  have hcard : M.rank = Fintype.card (Fin d) := by simpa using hM
  have hU : IsUnit (Mᴴ * M) := (isUnit_conjTranspose_mul_self_iff_rank_eq_card M).mpr hcard
  have hinj : Function.Injective M.mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mp hU
  rw [pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU)

private lemma mul_pinv_self_eq_one_of_rank_eq {ι : Type*} [Fintype ι] {d : ℕ}
    {M : Matrix (Fin d) ι ℝ} (hM : M.rank = d) : M * M.pinv = 1 := by
  have hcard : M.rank = Fintype.card (Fin d) := by simpa using hM
  have hU : IsUnit (M * Mᴴ) := (isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hcard
  have hinj : Function.Injective M.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp hU
  rw [pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU)

/-- Exact pseudoinverse recovery of `A` from the observability shift equation when the leading
observability submatrix has full column rank `d`. -/
theorem pinv_eraObsFront_mul_eraObsBack {s d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
    (hOf : (eraObsFront (eraObsMat (s + 1) A C)).rank = d) :
    (eraObsFront (eraObsMat (s + 1) A C)).pinv * eraObsBack (eraObsMat (s + 1) A C) = A := by
  rw [← eraObsFront_mul_eq_eraObsBack, ← Matrix.mul_assoc,
    pinv_mul_self_eq_one_of_rank_eq hOf, Matrix.one_mul]

/-- Any rank-`d` factorization `eraHankelMat (s + 1) A B C = Θ * Γᵀ` differs from the exact
observability-controllability factorization by an invertible `d × d` similarity matrix `S`. -/
theorem exists_isUnit_of_eraHankelMat_eq_mul {s d m n : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin d) ℝ}
    {Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) ℝ}
    {Γ : Matrix (Fin (s + 1) × Fin n) (Fin d) ℝ}
    (hfact : eraHankelMat (s + 1) A B C = Θ * Γᵀ)
    (hO : (eraObsMat (s + 1) A C).rank = d)
    (hK : (eraCtrlMat (s + 1) A B).rank = d) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, IsUnit S ∧
      Θ = eraObsMat (s + 1) A C * S ∧ Γᵀ = S⁻¹ * eraCtrlMat (s + 1) A B := by
  let O := eraObsMat (s + 1) A C
  let K := eraCtrlMat (s + 1) A B
  have hOK : O * K = Θ * Γᵀ := by rw [← eraHankelMat_eq_obs_mul_ctrl, hfact]
  have hOO : O.pinv * O = 1 := pinv_mul_self_eq_one_of_rank_eq hO
  have hKK : K * K.pinv = 1 := mul_pinv_self_eq_one_of_rank_eq hK
  let S : Matrix (Fin d) (Fin d) ℝ := O.pinv * Θ
  let R : Matrix (Fin d) (Fin d) ℝ := Γᵀ * K.pinv
  have hK_eq : K = S * Γᵀ := by
    calc K = (O.pinv * O) * K := by rw [hOO, Matrix.one_mul]
      _ = O.pinv * (Θ * Γᵀ) := by rw [Matrix.mul_assoc, hOK]
      _ = S * Γᵀ := by rw [← Matrix.mul_assoc]
  have hSR : S * R = 1 := by
    calc S * R = (S * Γᵀ) * K.pinv := by simp only [R, Matrix.mul_assoc]
      _ = 1 := by rw [← hK_eq, hKK]
  have hdet_S : IsUnit S.det :=
    isUnit_iff_exists_inv.mpr ⟨R.det, by rw [← det_mul, hSR, det_one]⟩
  have hS_inv_eq : S⁻¹ = R := by
    calc S⁻¹ = S⁻¹ * (S * R) := by rw [hSR, Matrix.mul_one]
      _ = R := by rw [← Matrix.mul_assoc S⁻¹ S R, Matrix.nonsing_inv_mul S hdet_S, Matrix.one_mul]
  have hRS : R * S = 1 := by rw [← hS_inv_eq, Matrix.nonsing_inv_mul S hdet_S]
  have hO_eq : O = Θ * R := by
    calc O = (O * K) * K.pinv := by rw [Matrix.mul_assoc, hKK, Matrix.mul_one]
      _ = Θ * R := by rw [hOK, Matrix.mul_assoc]
  refine ⟨S, ⟨⟨S, R, hSR, hRS⟩, rfl⟩, ?_, ?_⟩
  · calc Θ = (Θ * R) * S := by rw [Matrix.mul_assoc Θ R S, hRS, Matrix.mul_one]
      _ = O * S := by rw [← hO_eq]
  · calc Γᵀ = R * (S * Γᵀ) := by rw [← Matrix.mul_assoc, hRS, Matrix.one_mul]
      _ = S⁻¹ * K := by rw [← hK_eq, hS_inv_eq]

private lemma inv_mul_pow_mul {d : ℕ} {R : Type*} [CommRing R] {S : Matrix (Fin d) (Fin d) R}
    (hS : IsUnit S) (A : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    (S⁻¹ * A * S) ^ k = S⁻¹ * A ^ k * S := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hS'S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  induction k with
  | zero => simp [hS'S]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (S⁻¹ * A ^ k * S) * (S⁻¹ * A * S)
        = S⁻¹ * A ^ k * (S * S⁻¹) * A * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (A ^ k * A) * S := by rw [hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Given a similarity relation `Θ = eraObsMat (s + 1) A C * S` and
`Γᵀ = S⁻¹ * eraCtrlMat (s + 1) A B` with invertible `S`, ERA recovers `S⁻¹ * A * S`, `C * S`,
`S⁻¹ * B`, and all Markov parameters identically. -/
theorem era_similarity_recovery_of_eq {s d m n : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin d) ℝ}
    {Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) ℝ}
    {Γ : Matrix (Fin (s + 1) × Fin n) (Fin d) ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S)
    (hΘ : Θ = eraObsMat (s + 1) A C * S)
    (hΓ : Γᵀ = S⁻¹ * eraCtrlMat (s + 1) A B)
    (hOf : (eraObsFront (eraObsMat (s + 1) A C)).rank = d) :
    let C_hat : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun u r ↦ Θ (0, u) r
    let B_hat : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r v ↦ Γᵀ r (0, v)
    eraObsFront Θ * (S⁻¹ * A * S) = eraObsBack Θ ∧
      (eraObsFront Θ).pinv * eraObsBack Θ = S⁻¹ * A * S ∧
      C_hat = C * S ∧ B_hat = S⁻¹ * B ∧
      ∀ k : ℕ, C_hat * (S⁻¹ * A * S) ^ k * B_hat = C * A ^ k * B := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hshift : eraObsFront Θ * (S⁻¹ * A * S) = eraObsBack Θ := by
    rw [hΘ, eraObsFront_mul_right, eraObsBack_mul_right]
    calc (eraObsFront (eraObsMat (s + 1) A C) * S) * (S⁻¹ * A * S)
        = eraObsFront (eraObsMat (s + 1) A C) * (S * S⁻¹) * A * S := by
          simp only [Matrix.mul_assoc]
      _ = eraObsBack (eraObsMat (s + 1) A C) * S := by
          rw [hSS, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc _ A S,
            eraObsFront_mul_eq_eraObsBack]
  have hrank : (eraObsFront Θ).rank = d := by
    rw [hΘ, eraObsFront_mul_right, rank_mul_eq_left_of_isUnit_det _ _ hdet, hOf]
  have hpinv : (eraObsFront Θ).pinv * eraObsBack Θ = S⁻¹ * A * S := by
    rw [← hshift, ← Matrix.mul_assoc, pinv_mul_self_eq_one_of_rank_eq hrank, Matrix.one_mul]
  have hC : Matrix.of (fun u r ↦ Θ (0, u) r) = C * S := by
    ext u r; rw [of_apply, hΘ, Matrix.mul_apply]
    simp only [eraObsMat_apply, Fin.val_zero, pow_zero, Matrix.mul_one, ← Matrix.mul_apply]
  have hB : Matrix.of (fun r v ↦ Γᵀ r (0, v)) = S⁻¹ * B := by
    ext r v; rw [of_apply, hΓ, Matrix.mul_apply]
    simp only [eraCtrlMat_apply, Fin.val_zero, pow_zero, Matrix.one_mul, ← Matrix.mul_apply]
  refine ⟨hshift, hpinv, hC, hB, fun k ↦ ?_⟩
  rw [hC, hB, inv_mul_pow_mul hS A k]
  calc (C * S) * (S⁻¹ * A ^ k * S) * (S⁻¹ * B)
      = C * (S * S⁻¹) * A ^ k * (S * S⁻¹) * B := by simp only [Matrix.mul_assoc]
    _ = C * A ^ k * B := by rw [hSS, Matrix.mul_one, Matrix.mul_one]

/-- Full ERA similarity-recovery theorem from any rank-`d` factorization
`eraHankelMat (s + 1) A B C = Θ * Γᵀ`. -/
theorem era_similarity_recovery {s d m n : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin d) ℝ}
    {Θ : Matrix (Fin (s + 1) × Fin m) (Fin d) ℝ}
    {Γ : Matrix (Fin (s + 1) × Fin n) (Fin d) ℝ}
    (hfact : eraHankelMat (s + 1) A B C = Θ * Γᵀ)
    (hO : (eraObsMat (s + 1) A C).rank = d) (hK : (eraCtrlMat (s + 1) A B).rank = d)
    (hOf : (eraObsFront (eraObsMat (s + 1) A C)).rank = d) :
    let C_hat : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun u r ↦ Θ (0, u) r
    let B_hat : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r v ↦ Γᵀ r (0, v)
    ∃ S : Matrix (Fin d) (Fin d) ℝ, IsUnit S ∧
      Θ = eraObsMat (s + 1) A C * S ∧ Γᵀ = S⁻¹ * eraCtrlMat (s + 1) A B ∧
      eraObsFront Θ * (S⁻¹ * A * S) = eraObsBack Θ ∧
      (eraObsFront Θ).pinv * eraObsBack Θ = S⁻¹ * A * S ∧
      C_hat = C * S ∧ B_hat = S⁻¹ * B ∧
      ∀ k : ℕ, C_hat * (S⁻¹ * A * S) ^ k * B_hat = C * A ^ k * B := by
  obtain ⟨S, hS, hΘ, hΓ⟩ := exists_isUnit_of_eraHankelMat_eq_mul hfact hO hK
  exact ⟨S, hS, hΘ, hΓ, era_similarity_recovery_of_eq hS hΘ hΓ hOf⟩

end ShiftAndRecovery

section HankelPatternAndTucker

/-- Anti-diagonal index pairs `(i, j)` in `Fin s × Fin s` with `i.1 + j.1 = k.1`. -/
def hankelAntiDiagPairs (s : ℕ) (k : Fin (2 * s - 1)) : Finset (Fin s × Fin s) :=
  Finset.univ.filter fun ij ↦ (ij.1 : ℕ) + (ij.2 : ℕ) = k.1
/-- Definitional expansion of `hankelAntiDiagPairs`. -/
theorem hankelAntiDiagPairs_def (s : ℕ) (k : Fin (2 * s - 1)) :
    hankelAntiDiagPairs s k = Finset.univ.filter fun ij ↦ (ij.1 : ℕ) + (ij.2 : ℕ) = k.1 := rfl
@[simp, grind =] theorem mem_hankelAntiDiagPairs_iff {s : ℕ} {k : Fin (2 * s - 1)}
    {ij : Fin s × Fin s} :
    ij ∈ hankelAntiDiagPairs s k ↔ (ij.1 : ℕ) + (ij.2 : ℕ) = k.1 := by
  simp [hankelAntiDiagPairs_def]

/-- Exact cardinality `η_k` of the `k`-th anti-diagonal of an `s × s` block-Hankel matrix,
valid uniformly for all `k : Fin (2 * s - 1)` (including the final singleton `k = 2s - 2`). -/
theorem card_hankelAntiDiagPairs (s : ℕ) (k : Fin (2 * s - 1)) :
    (hankelAntiDiagPairs s k).card = if k.1 < s then k.1 + 1 else 2 * s - 1 - k.1 := by
  have hk := k.2
  split_ifs with hlt
  · let f : Fin (k.1 + 1) → Fin s × Fin s := fun t ↦ (⟨t.1, by omega⟩, ⟨k.1 - t.1, by omega⟩)
    have himg : Finset.univ.image f = hankelAntiDiagPairs s k := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_hankelAntiDiagPairs_iff, f]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hij ↦ ⟨⟨i.1, by omega⟩, Prod.ext rfl (Fin.ext ?_)⟩⟩
      · have h1 := Fin.mk.inj (Prod.mk.inj ht).1
        have h2 := Fin.mk.inj (Prod.mk.inj ht).2; omega
      · dsimp only; omega
    rw [← himg, Finset.card_image_of_injective _ fun a b hab ↦
      Fin.ext (Fin.mk.inj (Prod.mk.inj hab).1), Finset.card_univ, Fintype.card_fin]
  · let f : Fin (2 * s - 1 - k.1) → Fin s × Fin s :=
      fun t ↦ (⟨k.1 - (s - 1) + t.1, by omega⟩, ⟨s - 1 - t.1, by omega⟩)
    have himg : Finset.univ.image f = hankelAntiDiagPairs s k := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_hankelAntiDiagPairs_iff, f]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_,
        fun hij ↦ ⟨⟨i.1 - (k.1 - (s - 1)), by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩⟩
      · have h1 := Fin.mk.inj (Prod.mk.inj ht).1
        have h2 := Fin.mk.inj (Prod.mk.inj ht).2; omega
      · dsimp only; omega
      · dsimp only; omega
    rw [← himg, Finset.card_image_of_injective _ fun a b hab ↦
      Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hab).1; omega),
      Finset.card_univ, Fintype.card_fin]

/-- For `0 < s`, the final anti-diagonal `k = 2 * s - 2` has cardinality `1`. -/
theorem card_hankelAntiDiagPairs_last {s : ℕ} (hs : 0 < s) :
    (hankelAntiDiagPairs s ⟨2 * s - 2, by omega⟩).card = 1 := by
  rw [card_hankelAntiDiagPairs]; dsimp only; split_ifs <;> omega
/-- Every anti-diagonal set `hankelAntiDiagPairs s k` is nonempty. -/
theorem hankelAntiDiagPairs_nonempty (s : ℕ) (k : Fin (2 * s - 1)) :
    (hankelAntiDiagPairs s k).Nonempty := by
  rw [← Finset.card_pos, card_hankelAntiDiagPairs]; have hk := k.2; split_ifs <;> omega
/-- Distinct anti-diagonal indices correspond to disjoint subsets of `Fin s × Fin s`. -/
theorem pairwise_disjoint_hankelAntiDiagPairs (s : ℕ) :
    Pairwise (Function.onFun Disjoint (hankelAntiDiagPairs s)) := fun j k hjk ↦ by
  refine Finset.disjoint_left.mpr fun ij hj hk ↦ hjk (Fin.ext ?_)
  rw [mem_hankelAntiDiagPairs_iff] at hj hk; exact hj.symm.trans hk

/-- Unit-Frobenius-norm Hankel pattern matrix family on `Fin (2 * s - 1)`: takes value
`(Real.sqrt ((hankelAntiDiagPairs s k).card : ℝ))⁻¹` on `i.1 + j.1 = k.1` and `0` elsewhere. -/
noncomputable def hankelPattern (s : ℕ) (k : Fin (2 * s - 1)) : Matrix (Fin s) (Fin s) ℝ :=
  normIndicator (hankelAntiDiagPairs s k)
/-- Definitional expansion of `hankelPattern`. -/
theorem hankelPattern_def (s : ℕ) (k : Fin (2 * s - 1)) :
    hankelPattern s k = normIndicator (hankelAntiDiagPairs s k) := rfl
@[simp, grind =] theorem hankelPattern_apply (s : ℕ) (k : Fin (2 * s - 1)) (i j : Fin s) :
    hankelPattern s k i j =
      if (i : ℕ) + (j : ℕ) = k.1 then
        (Real.sqrt ((hankelAntiDiagPairs s k).card : ℝ))⁻¹ else 0 := by
  simp only [hankelPattern_def, normIndicator_apply, mem_hankelAntiDiagPairs_iff]
/-- `hankelPattern s` is Frobenius-orthonormal for all `s : ℕ`. -/
theorem isFrobOrthonormal_hankelPattern (s : ℕ) : IsFrobOrthonormal (hankelPattern s) := by
  rw [show hankelPattern s = fun k ↦ normIndicator (hankelAntiDiagPairs s k) from
    funext (hankelPattern_def s)]
  exact isFrobOrthonormal_normIndicator (hankelAntiDiagPairs_nonempty s)
    (pairwise_disjoint_hankelAntiDiagPairs s)
/-- Every matrix in `hankelPattern s` is symmetric. -/
theorem isSymm_hankelPattern (s : ℕ) (k : Fin (2 * s - 1)) : (hankelPattern s k).IsSymm := by
  rw [IsSymm]; ext i j; simp only [transpose_apply, hankelPattern_apply, add_comm]

/-- Decomposition of `eraHankelMat s A B C` as `structWeighted` over
`hankelAntiDiagPairs s` and the shifted Markov parameters `markovParam A B C D (k.1 + 1)`. -/
theorem eraHankelMat_eq_structWeighted {d m n : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    eraHankelMat s A B C =
      structWeighted (hankelAntiDiagPairs s) (fun k ↦ markovParam A B C D (k.1 + 1)) := by
  symm
  refine structWeighted_eq_of_blocks (pairwise_disjoint_hankelAntiDiagPairs s) ?_ ?_
  · intro k ij hij u v; rw [mem_hankelAntiDiagPairs_iff] at hij
    rw [eraHankelMat_apply, markovParam_succ, hij]
  · intro ⟨i, j⟩ hnone u v; exfalso
    have hlt : i.1 + j.1 < 2 * s - 1 := by omega
    exact hnone ⟨i.1 + j.1, hlt⟩ (mem_hankelAntiDiagPairs_iff.mpr rfl)
/-- Decomposition of `eraHankelMat s A B C` as `Matrix.patternKronSum (hankelPattern s)`
with frequency-weighted Markov parameter blocks. -/
theorem eraHankelMat_eq_patternKronSum {d m n : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ) :
    eraHankelMat s A B C =
      patternKronSum (hankelPattern s)
        (fun k ↦ Real.sqrt ((hankelAntiDiagPairs s k).card : ℝ) • (C * A ^ k.1 * B)) := by
  rw [eraHankelMat_eq_structWeighted s A B C (0 : Matrix (Fin m) (Fin n) ℝ), structWeighted_def,
    show (fun k ↦ normIndicator (hankelAntiDiagPairs s k)) = hankelPattern s from
      funext fun k ↦ (hankelPattern_def s k).symm]
  simp_rw [markovParam_succ]
/-- Lateral slices of `matToTensor (hankelPattern s) (eraHankelMat s A B C)` equal
`Real.sqrt ((hankelAntiDiagPairs s k).card : ℝ) • (C * A ^ k.1 * B)`. -/
theorem lateralSlice3_matToTensor_eraHankelMat {d m n : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ) (k : Fin (2 * s - 1)) :
    lateralSlice3 (matToTensor (hankelPattern s) (eraHankelMat s A B C)) k =
      Real.sqrt ((hankelAntiDiagPairs s k).card : ℝ) • (C * A ^ k.1 * B) := by
  rw [eraHankelMat_eq_structWeighted s A B C (0 : Matrix (Fin m) (Fin n) ℝ),
    show hankelPattern s = fun j ↦ normIndicator (hankelAntiDiagPairs s j) from
      funext (hankelPattern_def s),
    lateralSlice3_matToTensor_structWeighted (hankelAntiDiagPairs_nonempty s)
      (pairwise_disjoint_hankelAntiDiagPairs s) _ k,
    markovParam_succ]
/-- Block-structured TuckerRandERA factorization for `hankelPattern s`. -/
theorem tensorToMat_tucker3Eval_hankelPattern {s m n r₁ r₂ r₃ : ℕ}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (V : Matrix (Fin (2 * s - 1)) (Fin r₂) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    tensorToMat (hankelPattern s) (tucker3Eval G U V W) =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ U) *
        patternKronSum (hankelPattern s) (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j) *
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Wᵀ) :=
  tensorToMat_tucker3Eval_block (hankelPattern s) G U V W
/-- Frobenius-norm error bridge for any tensor approximation of `eraHankelMat s A B C`. -/
theorem frobenius_norm_eraHankelMat_sub_tensorToMat {d m n : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ)
    (T : ((d' : Fin 3) → Fin (![m, 2 * s - 1, n] d')) → ℝ) :
    ‖eraHankelMat s A B C - tensorToMat (hankelPattern s) T‖ =
      frobeniusNorm (matToTensor (hankelPattern s) (eraHankelMat s A B C) - T) :=
  frobenius_norm_sub_tensorToMat (isFrobOrthonormal_hankelPattern s)
    ⟨_, eraHankelMat_eq_patternKronSum s A B C⟩ T
/-- Frobenius-norm error identity for TuckerRandERA approximation of `eraHankelMat s A B C`. -/
theorem frobenius_norm_eraHankelMat_sub_tucker3Eval {d m n r₁ r₂ r₃ : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ)
    (G : ((d' : Fin 3) → Fin (![r₁, r₂, r₃] d')) → ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (V : Matrix (Fin (2 * s - 1)) (Fin r₂) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    ‖eraHankelMat s A B C -
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ U) *
          patternKronSum (hankelPattern s) (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j) *
          ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Wᵀ)‖ =
      frobeniusNorm
        (matToTensor (hankelPattern s) (eraHankelMat s A B C) - tucker3Eval G U V W) := by
  rw [← tensorToMat_tucker3Eval_hankelPattern]
  exact frobenius_norm_eraHankelMat_sub_tensorToMat s A B C (tucker3Eval G U V W)
/-- When `U` and `W` have orthonormal columns, the Frobenius norm of the TuckerRandERA matrix
approximation equals that of its inner block-Hankel core matrix. -/
theorem frobenius_norm_tensorToMat_tucker3Eval_hankelPattern {s m n r₁ r₂ r₃ : ℕ}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    {U : Matrix (Fin m) (Fin r₁) ℝ} (V : Matrix (Fin (2 * s - 1)) (Fin r₂) ℝ)
    {W : Matrix (Fin n) (Fin r₃) ℝ}
    (hU : U.IsOrthonormalCols) (hW : W.IsOrthonormalCols) :
    ‖tensorToMat (hankelPattern s) (tucker3Eval G U V W)‖ =
      ‖patternKronSum (hankelPattern s) (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j)‖ := by
  let M : Matrix (Fin s × Fin r₁) (Fin s × Fin r₃) ℝ :=
    patternKronSum (hankelPattern s) (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j)
  rw [tensorToMat_tucker3Eval_hankelPattern]
  change ‖((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ U) * M * ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Wᵀ)‖ =
    ‖M‖
  have h1U : ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ U).IsOrthonormalCols := hU.one_kronecker
  have h1W : ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ W).IsOrthonormalCols := hW.one_kronecker
  rw [Matrix.mul_assoc, h1U.frobenius_norm_mul_left, ← frobenius_norm_transpose, transpose_mul,
    transpose_kronecker, transpose_one, transpose_transpose, h1W.frobenius_norm_mul_left,
    frobenius_norm_transpose]

/-- Unweighted Markov-parameter tensor for TERA: `k`-th lateral slice is `C * A ^ k.1 * B`. -/
def teraUnweightedTensor {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) : ((d' : Fin 3) → Fin (![m, 2 * s - 1, n] d')) → R :=
  sliceTensor3 (fun k : Fin (2 * s - 1) ↦ C * A ^ k.1 * B)
/-- Definitional expansion of `teraUnweightedTensor`. -/
theorem teraUnweightedTensor_def {d m n : ℕ} {R : Type*} [Semiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) :
    teraUnweightedTensor s A B C = sliceTensor3 (fun k : Fin (2 * s - 1) ↦ C * A ^ k.1 * B) := rfl
@[simp, grind =] theorem lateralSlice3_teraUnweightedTensor {d m n : ℕ} {R : Type*} [Semiring R]
    (s : ℕ) (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (k : Fin (2 * s - 1)) :
    lateralSlice3 (teraUnweightedTensor s A B C) k = C * A ^ k.1 * B := rfl

/-- Tucker-2 core tensor for TERA: `teraUnweightedTensor s A B C ×₁ Uᵀ ×₂ 1 ×₃ Wᵀ`. -/
def teraCore {d m n r₁ r₃ : ℕ} {R : Type*} [CommSemiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (U : Matrix (Fin m) (Fin r₁) R)
    (W : Matrix (Fin n) (Fin r₃) R) : ((d' : Fin 3) → Fin (![r₁, 2 * s - 1, r₃] d')) → R :=
  tucker3Core (teraUnweightedTensor s A B C) U
    (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) R) W
/-- Definitional expansion of `teraCore`. -/
theorem teraCore_def {d m n r₁ r₃ : ℕ} {R : Type*} [CommSemiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R) (U : Matrix (Fin m) (Fin r₁) R)
    (W : Matrix (Fin n) (Fin r₃) R) :
    teraCore s A B C U W = tucker3Core (teraUnweightedTensor s A B C) U
      (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) R) W := rfl

/-- Lateral slice of the Tucker-2 TERA reconstruction equals
`U * (Uᵀ * (C * A ^ k.1 * B) * W) * Wᵀ`. -/
theorem lateralSlice3_tucker3Eval_teraCore {d m n r₁ r₃ : ℕ} {R : Type*} [CommSemiring R] (s : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin n) R)
    (C : Matrix (Fin m) (Fin d) R)
    (U : Matrix (Fin m) (Fin r₁) R) (W : Matrix (Fin n) (Fin r₃) R) (k : Fin (2 * s - 1)) :
    lateralSlice3 (tucker3Eval (teraCore s A B C U W) U
        (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) R) W) k =
      U * (Uᵀ * (C * A ^ k.1 * B) * W) * Wᵀ := by
  rw [lateralSlice3_tucker3Eval]
  have hsum : (∑ j : Fin (2 * s - 1),
      (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) R) k j •
        lateralSlice3 (teraCore s A B C U W) j) = lateralSlice3 (teraCore s A B C U W) k := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Matrix.one_apply_ne (Ne.symm hjk)])
      (fun h ↦ absurd (Finset.mem_univ k) h), Matrix.one_apply_eq, one_smul]
  rw [hsum, teraCore_def, lateralSlice3_tucker3Core_one, lateralSlice3_teraUnweightedTensor]

/-- Unweighted block-Hankel synthesis of the Tucker-2 TERA tensor recovers the TERA factorization
`(1 ⊗ₖ U) * structWeighted (hankelAntiDiagPairs s) (fun k ↦ Uᵀ * (C * A ^ k.1 * B) * W) *
(1 ⊗ₖ Wᵀ)`. -/
theorem structWeighted_tucker3Eval_teraCore {d m n r₁ r₃ : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ) (U : Matrix (Fin m) (Fin r₁) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    structWeighted (hankelAntiDiagPairs s)
        (fun k ↦ lateralSlice3 (tucker3Eval (teraCore s A B C U W) U
          (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) ℝ) W) k) =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ U) *
        structWeighted (hankelAntiDiagPairs s) (fun k ↦ Uᵀ * (C * A ^ k.1 * B) * W) *
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Wᵀ) := by
  simp_rw [structWeighted_def, one_kronecker_mul_patternKronSum_mul_one_kronecker]
  congr 1; funext k; rw [lateralSlice3_tucker3Eval_teraCore, Matrix.mul_smul, Matrix.smul_mul]

/-- General two-sided (`V = 1`) Tucker compression equals `(1 ⊗ₖ (U * Uᵀ)) * A * (1 ⊗ₖ (W * Wᵀ))`
on the pattern subspace of any Frobenius-orthonormal pattern family `E`. -/
theorem tensorToMat_tucker3Eval_twoSided_eq_proj {p ℓ q m n r₁ r₃ : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin m) (Fin n) ℝ, A = patternKronSum E B)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (W : Matrix (Fin n) (Fin r₃) ℝ) :
    tensorToMat E (tucker3Eval
      (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) W)
      U (1 : Matrix (Fin p) (Fin p) ℝ) W) =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * A *
        ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (W * Wᵀ)) := by
  obtain ⟨B, hAB⟩ := hA
  rw [tensorToMat_tucker3Eval_block]
  have hmid : (fun k ↦ ∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) k j •
      lateralSlice3 (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) W) j) =
      fun k ↦ Uᵀ * B k * W := by
    funext k
    have hsum : (∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) k j •
        lateralSlice3 (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) W) j) =
        lateralSlice3 (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) W) k := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Matrix.one_apply_ne (Ne.symm hjk)])
        (fun h ↦ absurd (Finset.mem_univ k) h), Matrix.one_apply_eq, one_smul]
    rw [hsum, lateralSlice3_tucker3Core_one, lateralSlice3_matToTensor, hAB,
      hE.kroneckerRightContract_patternKronSum B k]
  rw [hmid, one_kronecker_mul_patternKronSum_mul_one_kronecker]
  calc patternKronSum E (fun k ↦ U * (Uᵀ * B k * W) * Wᵀ)
      = patternKronSum E (fun k ↦ (U * Uᵀ) * B k * (W * Wᵀ)) := by
        congr 1; funext k; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * A *
          ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (W * Wᵀ)) := by
        rw [← one_kronecker_mul_patternKronSum_mul_one_kronecker (U * Uᵀ) E B (W * Wᵀ), hAB]

/-- In the weighted Hankel framework with `V = 1`, Tucker compression of `eraHankelMat s A B C`
reconstructs `(1 ⊗ₖ (U * Uᵀ)) * eraHankelMat s A B C * (1 ⊗ₖ (W * Wᵀ))`. -/
theorem tensorToMat_eraHankelMat_tucker3Core_one {d m n r₁ r₃ : ℕ} (s : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (W : Matrix (Fin n) (Fin r₃) ℝ) :
    tensorToMat (hankelPattern s)
      (tucker3Eval
        (tucker3Core (matToTensor (hankelPattern s) (eraHankelMat s A B C)) U
          (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) ℝ) W)
        U (1 : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) ℝ) W) =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (U * Uᵀ)) * eraHankelMat s A B C *
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (W * Wᵀ)) :=
  tensorToMat_tucker3Eval_twoSided_eq_proj (isFrobOrthonormal_hankelPattern s)
    ⟨_, eraHankelMat_eq_patternKronSum s A B C⟩ U W

end HankelPatternAndTucker

end SubspaceSystemID

/-! ### 2. Space-time covariance matrices -/

section SpaceTimeCovariance

private lemma natCast_mul_sqrt_inv {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
      = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) := by
        rw [← mul_assoc, Real.mul_self_sqrt hpos.le]
    _ = Real.sqrt (n : ℝ) := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), mul_one]

section SpaceTimeDefs
variable {α : Type*} [PseudoMetricSpace α] {T N : ℕ}

/-- Spatial covariance block `C_a` at lag `a.1 * Δt`: entry `(j, k)` is
`φ (dist (x j) (x k)) (a.1 * Δt)`. -/
def spaceTimeCovBlock (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (Δt : ℝ) (a : Fin T) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ φ (dist (x j) (x k)) ((a.1 : ℝ) * Δt)
/-- Definitional expansion of `spaceTimeCovBlock`. -/
theorem spaceTimeCovBlock_def (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (Δt : ℝ) (a : Fin T) :
    spaceTimeCovBlock φ x Δt a =
      Matrix.of fun j k ↦ φ (dist (x j) (x k)) ((a.1 : ℝ) * Δt) := rfl
@[simp, grind =] theorem spaceTimeCovBlock_apply (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (Δt : ℝ)
    (a : Fin T) (j k : Fin N) :
    spaceTimeCovBlock φ x Δt a j k = φ (dist (x j) (x k)) ((a.1 : ℝ) * Δt) := rfl

/-- Every spatial block `spaceTimeCovBlock φ x Δt a` is symmetric. -/
theorem isSymm_spaceTimeCovBlock (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (Δt : ℝ) (a : Fin T) :
    (spaceTimeCovBlock φ x Δt a).IsSymm := by
  rw [IsSymm]; ext j k; simp only [transpose_apply, spaceTimeCovBlock_apply, dist_comm]

/-- Stationary isotropic space-time covariance matrix `C` on `T` equidistant times `t₀ + i.1 * Δt`
and spatial points `x`. -/
def spaceTimeCovMat (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (t₀ Δt : ℝ) :
    Matrix (Fin T × Fin N) (Fin T × Fin N) ℝ :=
  Matrix.of fun p q ↦
    φ (dist (x p.2) (x q.2)) |(t₀ + (p.1.1 : ℝ) * Δt) - (t₀ + (q.1.1 : ℝ) * Δt)|
/-- Definitional expansion of `spaceTimeCovMat`. -/
theorem spaceTimeCovMat_def (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (t₀ Δt : ℝ) :
    spaceTimeCovMat T φ x t₀ Δt =
      Matrix.of fun p q ↦
        φ (dist (x p.2) (x q.2)) |(t₀ + (p.1.1 : ℝ) * Δt) - (t₀ + (q.1.1 : ℝ) * Δt)| := rfl
@[simp, grind =] theorem spaceTimeCovMat_apply (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α)
    (t₀ Δt : ℝ) (p q : Fin T × Fin N) :
    spaceTimeCovMat T φ x t₀ Δt p q =
      φ (dist (x p.2) (x q.2)) |(t₀ + (p.1.1 : ℝ) * Δt) - (t₀ + (q.1.1 : ℝ) * Δt)| := rfl

/-- Every stationary isotropic space-time covariance matrix `spaceTimeCovMat` is
symmetric. -/
theorem isSymm_spaceTimeCovMat (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (t₀ Δt : ℝ) :
    (spaceTimeCovMat T φ x t₀ Δt).IsSymm := by
  rw [IsSymm]; ext p q; simp only [transpose_apply, spaceTimeCovMat_apply, dist_comm, abs_sub_comm]

/-- Exact block-Toeplitz representation of `spaceTimeCovMat` under
`symmToeplitzPattern` when `0 ≤ Δt`. -/
theorem spaceTimeCovMat_eq_patternKronSum (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (t₀ : ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    spaceTimeCovMat T φ x t₀ Δt =
      patternKronSum (symmToeplitzPattern T)
        (fun a ↦ Real.sqrt (if a.1 = 0 then (T : ℝ) else ((2 * (T - a.1) : ℕ) : ℝ)) •
          spaceTimeCovBlock φ x Δt a) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [spaceTimeCovMat_apply, patternKronSum_apply]
  let a₀ : Fin T := ⟨Int.natAbs ((j : ℤ) - (i : ℤ)), by omega⟩
  have ha_eq : a₀.1 = Int.natAbs ((j : ℤ) - (i : ℤ)) := rfl
  have hsum : (∑ a : Fin T, symmToeplitzPattern T a i j *
      (Real.sqrt (if a.1 = 0 then (T : ℝ) else ((2 * (T - a.1) : ℕ) : ℝ)) •
        spaceTimeCovBlock φ x Δt a) u v) =
      symmToeplitzPattern T a₀ i j *
        (Real.sqrt (if a₀.1 = 0 then (T : ℝ) else ((2 * (T - a₀.1) : ℕ) : ℝ)) •
          spaceTimeCovBlock φ x Δt a₀) u v := by
    refine Finset.sum_eq_single a₀ ?_ (fun h ↦ absurd (Finset.mem_univ a₀) h)
    intro a _ ha
    have ha_ne : a.1 ≠ a₀.1 := fun heq ↦ ha (Fin.ext heq)
    rw [symmToeplitzPattern_apply]
    by_cases ha0 : a.1 = 0
    · have hij : i ≠ j := fun h ↦ ha_ne (by simp [ha_eq, h, ha0])
      simp [ha0, hij]
    · have hij1 : (j : ℕ) + a.1 ≠ (i : ℕ) := fun h ↦ ha_ne (by rw [ha_eq]; omega)
      have hij2 : (i : ℕ) + a.1 ≠ (j : ℕ) := fun h ↦ ha_ne (by rw [ha_eq]; omega)
      simp [ha0, hij1, hij2]
  rw [hsum, Matrix.smul_apply, smul_eq_mul, symmToeplitzPattern_apply, spaceTimeCovBlock_apply]
  have hlag : |(t₀ + (i.1 : ℝ) * Δt) - (t₀ + (j.1 : ℝ) * Δt)| = (a₀.1 : ℝ) * Δt := by
    have hsub : (t₀ + (i.1 : ℝ) * Δt) - (t₀ + (j.1 : ℝ) * Δt) =
        (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Δt := by push_cast; ring
    have hsub_abs : Int.natAbs ((i : ℤ) - (j : ℤ)) = a₀.1 := by
      rw [ha_eq, ← Int.natAbs_neg, neg_sub]
    have hnat : ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) = (a₀.1 : ℝ) := by
      rw [hsub_abs, Int.cast_natCast]
    rw [hsub, abs_mul, abs_of_nonneg hΔt, ← Int.cast_abs, Int.abs_eq_natAbs, hnat]
  rw [hlag]
  by_cases ha0 : a₀.1 = 0
  · have hij : i = j := Fin.ext (by rw [ha_eq] at ha0; omega)
    have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
    simp [ha0, hij, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hT)]
  · have hpos : (0 : ℝ) < ((2 * (T - a₀.1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := a₀.2; omega)
    have hinv : (Real.sqrt ((2 * (T - a₀.1) : ℕ) : ℝ))⁻¹ *
        Real.sqrt ((2 * (T - a₀.1) : ℕ) : ℝ) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)
    have hone : (if (j : ℕ) + a₀.1 = (i : ℕ) then (1 : ℝ) else 0) +
        (if (i : ℕ) + a₀.1 = (j : ℕ) then 1 else 0) = 1 := by
      by_cases hji : (j : ℕ) + a₀.1 = (i : ℕ)
      · have hij : (i : ℕ) + a₀.1 ≠ (j : ℕ) := by omega
        simp [hji, hij]
      · have hij : (i : ℕ) + a₀.1 = (j : ℕ) := by rw [ha_eq] at ha0 ⊢; omega
        simp [hji, hij]
    dsimp only; simp only [ha0, ↓reduceIte, hone, mul_one]; rw [← mul_assoc, hinv, one_mul]

/-- Block-structured symmetric two-sided Tucker approximation of `spaceTimeCovMat`. -/
theorem symmTwoSidedApprox_spaceTimeCovMat {r : ℕ} (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α)
    (t₀ : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (U : Matrix (Fin N) (Fin r) ℝ) :
    symmTwoSidedApprox (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt) U =
      ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ U) *
        patternKronSum (symmToeplitzPattern T)
          (fun a ↦ Real.sqrt (if a.1 = 0 then (T : ℝ) else ((2 * (T - a.1) : ℕ) : ℝ)) •
            (Uᵀ * spaceTimeCovBlock φ x Δt a * U)) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Uᵀ) := by
  rw [symmTwoSidedApprox_eq_block_factor (isFrobOrthonormal_symmToeplitzPattern T)
    (spaceTimeCovMat_eq_patternKronSum T φ x t₀ hΔt) U]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul]
/-- Two-sided symmetric compression preserves positive semidefiniteness of `spaceTimeCovMat`. -/
theorem posSemidef_symmTwoSidedApprox_spaceTimeCovMat {r : ℕ} (T : ℕ) (φ : ℝ → ℝ → ℝ)
    (x : Fin N → α) (t₀ : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (U : Matrix (Fin N) (Fin r) ℝ)
    (hC : (spaceTimeCovMat T φ x t₀ Δt).PosSemidef) :
    (symmTwoSidedApprox (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt) U).PosSemidef :=
  posSemidef_symmTwoSidedApprox (isFrobOrthonormal_symmToeplitzPattern T)
    ⟨_, spaceTimeCovMat_eq_patternKronSum T φ x t₀ hΔt⟩ hC U
private lemma posDef_add_smul_one_of_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (M + δ • (1 : Matrix ι ι ℝ)).PosDef := by
  let _ := Fintype.ofFinite ι
  refine PosDef.of_dotProduct_mulVec_pos
    (hM.isHermitian.add (isHermitian_one.smul (star_trivial δ))) fun v hv ↦ ?_
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
  have h2 : 0 < star v ⬝ᵥ v := by
    simpa only [one_mulVec] using (PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hv
  nlinarith
/-- Adding a positive nugget `δ • 1` to the SPSD space-time approximation yields a strictly
positive-definite matrix. -/
theorem posDef_symmTwoSidedApprox_spaceTimeCovMat_add_nugget {r : ℕ} (T : ℕ) (φ : ℝ → ℝ → ℝ)
    (x : Fin N → α) (t₀ : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (U : Matrix (Fin N) (Fin r) ℝ)
    (hC : (spaceTimeCovMat T φ x t₀ Δt).PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (symmTwoSidedApprox (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt) U +
      δ • 1).PosDef :=
  posDef_add_smul_one_of_posSemidef
    (posSemidef_symmTwoSidedApprox_spaceTimeCovMat T φ x t₀ hΔt U hC) hδ
/-- Exact trace formula: `(spaceTimeCovMat T φ x t₀ Δt).trace = T * N * φ 0 0`. -/
theorem trace_spaceTimeCovMat (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α) (t₀ Δt : ℝ) :
    (spaceTimeCovMat T φ x t₀ Δt).trace = (T : ℝ) * (N : ℝ) * φ 0 0 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [diag_apply, spaceTimeCovMat_apply, dist_self, sub_self, abs_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
/-- When `φ 0 0 = 1`, `(spaceTimeCovMat T φ x t₀ Δt).trace = (N : ℝ) * (T : ℝ)`. -/
theorem trace_spaceTimeCovMat_of_diag_one (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α)
    (t₀ Δt : ℝ) (hφ : φ 0 0 = 1) :
    (spaceTimeCovMat T φ x t₀ Δt).trace = (N : ℝ) * (T : ℝ) := by
  rw [trace_spaceTimeCovMat, hφ, mul_one, mul_comm]

/-- Exact trace of the two-sided approximation `C_hat` when `U` has orthonormal columns and `0 < T`:
`C_hat.trace = (T : ℝ) * (Uᵀ * C_0 * U).trace`. -/
theorem trace_symmTwoSidedApprox_spaceTimeCovMat {r : ℕ} (T : ℕ) (φ : ℝ → ℝ → ℝ) (x : Fin N → α)
    (t₀ Δt : ℝ) {U : Matrix (Fin N) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hT : 0 < T) :
    (symmTwoSidedApprox (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt) U).trace =
      (T : ℝ) * (Uᵀ * spaceTimeCovBlock φ x Δt ⟨0, hT⟩ * U).trace := by
  rw [symmTwoSidedApprox_def, tensorToMat_def, patternKronSum_def, Matrix.trace_sum]
  have hterm : ∀ a : Fin T,
      (symmToeplitzPattern T a ⊗ₖ
        lateralSlice3 (tucker3Eval
          (tucker3Core (matToTensor (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt))
            U (1 : Matrix (Fin T) (Fin T) ℝ) U)
          U (1 : Matrix (Fin T) (Fin T) ℝ) U) a).trace =
        if a.1 = 0 then (T : ℝ) * (Uᵀ * spaceTimeCovBlock φ x Δt ⟨0, hT⟩ * U).trace else 0 := by
    intro a
    rw [Matrix.trace_kronecker]
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = ⟨0, hT⟩ := Fin.ext ha0
      subst ha_eq
      have htrE : (symmToeplitzPattern T ⟨0, hT⟩).trace = Real.sqrt (T : ℝ) := by
        rw [Matrix.trace]
        simp only [diag_apply, symmToeplitzPattern_apply, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact natCast_mul_sqrt_inv hT
      have hlat0 : kroneckerRightContract (symmToeplitzPattern T ⟨0, hT⟩)
          (spaceTimeCovMat T φ x t₀ Δt) =
          Real.sqrt (T : ℝ) • spaceTimeCovBlock φ x Δt ⟨0, hT⟩ := by
        ext j k; rw [kroneckerRightContract_apply]
        have hrow : ∀ i₁ : Fin T,
            (∑ i₂ : Fin T, star (symmToeplitzPattern T ⟨0, hT⟩ i₁ i₂) *
              spaceTimeCovMat T φ x t₀ Δt (i₁, j) (i₂, k)) =
              (Real.sqrt (T : ℝ))⁻¹ * φ (dist (x j) (x k)) 0 := fun i₁ ↦ by
          rw [Finset.sum_eq_single i₁ (fun _ _ hi ↦ by simp [Ne.symm hi])
            (fun h ↦ absurd (Finset.mem_univ i₁) h)]
          simp [star_trivial]
        simp_rw [hrow]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Matrix.smul_apply, smul_eq_mul, spaceTimeCovBlock_apply, Nat.cast_zero, zero_mul]
        rw [← mul_assoc, natCast_mul_sqrt_inv hT]
      have htrB : (lateralSlice3 (tucker3Eval
          (tucker3Core (matToTensor (symmToeplitzPattern T) (spaceTimeCovMat T φ x t₀ Δt))
            U (1 : Matrix (Fin T) (Fin T) ℝ) U)
          U (1 : Matrix (Fin T) (Fin T) ℝ) U) ⟨0, hT⟩).trace =
          Real.sqrt (T : ℝ) * (Uᵀ * spaceTimeCovBlock φ x Δt ⟨0, hT⟩ * U).trace := by
        rw [lateralSlice3_tucker3Eval]
        have hsum : (∑ j : Fin T, (1 : Matrix (Fin T) (Fin T) ℝ) ⟨0, hT⟩ j •
            lateralSlice3 (tucker3Core (matToTensor (symmToeplitzPattern T)
              (spaceTimeCovMat T φ x t₀ Δt)) U (1 : Matrix (Fin T) (Fin T) ℝ) U) j) =
            lateralSlice3 (tucker3Core (matToTensor (symmToeplitzPattern T)
              (spaceTimeCovMat T φ x t₀ Δt)) U (1 : Matrix (Fin T) (Fin T) ℝ) U) ⟨0, hT⟩ := by
          rw [Finset.sum_eq_single ⟨0, hT⟩
            (fun j _ hjk ↦ by simp [Matrix.one_apply_ne (Ne.symm hjk)])
            (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, one_smul]
        rw [hsum, lateralSlice3_tucker3Core_one, lateralSlice3_matToTensor, hlat0,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc Uᵀ,
          isOrthonormalCols_iff.mp hU, Matrix.one_mul]
      rw [htrE, htrB, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg T), ite_eq_left rfl]
    · have htrE : (symmToeplitzPattern T a).trace = 0 := by
        rw [Matrix.trace]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [symmToeplitzPattern_apply, ha0]
      rw [htrE, zero_mul, ite_eq_right ha0]
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨0, hT⟩]
  · simp
  · intro a _ ha; rw [ite_eq_right]; exact fun h0 ↦ ha (Fin.ext h0)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma trace_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [dotProduct, mulVec, Pi.single_apply, star_trivial] using
    hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

/-- For any Frobenius-orthonormal pattern `E`, any `A.PosSemidef` in its span, and any
orthonormal-column factor `U`, `0 ≤ (symmTwoSidedApprox E A U).trace ≤ A.trace`. -/
theorem trace_symmTwoSidedApprox_nonneg_and_le {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    (hA_psd : A.PosSemidef) {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    0 ≤ (symmTwoSidedApprox E A U).trace ∧ (symmTwoSidedApprox E A U).trace ≤ A.trace := by
  refine ⟨trace_nonneg_of_posSemidef (posSemidef_symmTwoSidedApprox hE hA hA_psd U), ?_⟩
  obtain ⟨-, -, hPsymm, hPidem⟩ := proj_and_one_kronecker_proj hU (ℓ := ℓ)
  obtain ⟨-, -, hQsymm, hQidem, hsum⟩ := one_sub_proj_and_one_kronecker hU (ℓ := ℓ)
  set P := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)
  set Q := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)
  have hPA : (symmTwoSidedApprox E A U).trace = (P * A).trace := by
    rw [symmTwoSidedApprox_eq_proj hE hA U, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPidem]
  have hQA : (Q * A * Q).trace = (Q * A).trace := by
    rw [Matrix.trace_mul_comm (Q * A) Q, ← Matrix.mul_assoc, hQidem]
  have hdiff : A.trace - (symmTwoSidedApprox E A U).trace = (Q * A * Q).trace := by
    rw [hPA, hQA]; nth_rw 1 [← Matrix.one_mul A]; rw [← hsum, Matrix.add_mul, Matrix.trace_add]
    ring
  have hQ_psd : (Q * A * Q).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hQsymm.eq] using
      hA_psd.mul_mul_conjTranspose_same Q
  linarith [trace_nonneg_of_posSemidef hQ_psd]

/-- Trace bounds and exact relative-error simplification for `symmTwoSidedApprox` on an SPSD
space-time covariance matrix. -/
theorem trace_symmTwoSidedApprox_spaceTimeCovMat_le {r : ℕ} (T : ℕ) (φ : ℝ → ℝ → ℝ)
    (x : Fin N → α) (t₀ : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hC : (spaceTimeCovMat T φ x t₀ Δt).PosSemidef) :
    let C := spaceTimeCovMat T φ x t₀ Δt
    let C_hat := symmTwoSidedApprox (symmToeplitzPattern T) C U
    0 ≤ C_hat.trace ∧ C_hat.trace ≤ C.trace ∧
      (0 < C.trace → |C.trace - C_hat.trace| / C.trace = (C.trace - C_hat.trace) / C.trace) := by
  obtain ⟨h0, hle⟩ := trace_symmTwoSidedApprox_nonneg_and_le
    (isFrobOrthonormal_symmToeplitzPattern T)
    ⟨_, spaceTimeCovMat_eq_patternKronSum T φ x t₀ hΔt⟩ hC hU
  refine ⟨h0, hle, fun _ ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]

end SpaceTimeDefs

/-- Gaussian space-time covariance kernel `exp(-((r / σ_r)^2 + (τ / σ_t)^2))`. -/
noncomputable def gaussianSpaceTimeKernel (σr σt r τ : ℝ) : ℝ :=
  Real.exp (-((r / σr) ^ 2 + (τ / σt) ^ 2))
/-- Definitional expansion of `gaussianSpaceTimeKernel`. -/
theorem gaussianSpaceTimeKernel_def (σr σt r τ : ℝ) :
    gaussianSpaceTimeKernel σr σt r τ = Real.exp (-((r / σr) ^ 2 + (τ / σt) ^ 2)) := rfl
@[simp, grind =] theorem gaussianSpaceTimeKernel_zero (σr σt : ℝ) :
    gaussianSpaceTimeKernel σr σt 0 0 = 1 := by simp [gaussianSpaceTimeKernel_def]
/-- Strict positivity of `gaussianSpaceTimeKernel`. -/
theorem gaussianSpaceTimeKernel_pos (σr σt r τ : ℝ) :
    0 < gaussianSpaceTimeKernel σr σt r τ := Real.exp_pos _

end SpaceTimeCovariance

/-! ### 3. Block-tridiagonal SuiteSparse mode-2 compression -/

section Mode2Compression

/-- Mode-2 Tucker compression of a structured block matrix `A`: compresses `matToTensor E A`
along mode `2` using `V` while keeping identity factors `1` on modes `1` and `3`. -/
noncomputable def mode2Approx {p ℓ q m n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ)
    (V : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ :=
  tensorToMat E (tucker3Eval (tucker3Core (matToTensor E A) (1 : Matrix (Fin m) (Fin m) ℝ) V
    (1 : Matrix (Fin n) (Fin n) ℝ)) (1 : Matrix (Fin m) (Fin m) ℝ) V
    (1 : Matrix (Fin n) (Fin n) ℝ))
/-- Definitional expansion of `mode2Approx`. -/
theorem mode2Approx_def {p ℓ q m n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ)
    (V : Matrix (Fin p) (Fin r) ℝ) :
    mode2Approx E A V = tensorToMat E (tucker3Eval (tucker3Core (matToTensor E A)
      (1 : Matrix (Fin m) (Fin m) ℝ) V (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 : Matrix (Fin m) (Fin m) ℝ) V (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Kronecker-sum representation of `mode2Approx`:
`mode2Approx E A V = ∑ j : Fin r, C_j ⊗ₖ D_j`, where `C_j = patternScalarSum E (fun k ↦ V k j)`
and `D_j = lateralSlice3 (tucker3Core (matToTensor E A) 1 V 1) j`. -/
theorem mode2Approx_eq_sum_kronecker {p ℓ q m n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ)
    (V : Matrix (Fin p) (Fin r) ℝ) :
    mode2Approx E A V =
      ∑ j : Fin r, patternScalarSum E (fun k ↦ V k j) ⊗ₖ
        lateralSlice3
          (tucker3Core (matToTensor E A) (1 : Matrix (Fin m) (Fin m) ℝ) V
            (1 : Matrix (Fin n) (Fin n) ℝ)) j := by
  rw [mode2Approx_def, tensorToMat_tucker3Eval]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]
/-- Every outer Kronecker factor `C_j = patternScalarSum (tridiagPattern ℓ) (fun k ↦ V k j)`
produced by `mode2Approx` on `tridiagPattern ℓ` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_mode2Approx_outer_tridiagPattern {ℓ r : ℕ}
    (V : Matrix (Fin (bandedBlockPairs ℓ 1).card) (Fin r) ℝ) (j : Fin r) :
    (patternScalarSum (tridiagPattern ℓ) (fun k ↦ V k j)).IsBanded 1 1 :=
  isBanded_patternScalarSum_tridiagPattern ℓ (fun k ↦ V k j)
/-- Banded structure inheritance for the inner slices `D_j` of `mode2Approx`: for any
Frobenius-orthonormal pattern `E` and `A = patternKronSum E B` with `(B k).IsBanded l u`, every
lateral slice `lateralSlice3 (tucker3Core (matToTensor E A) 1 V 1) j` is `(l, u)`-banded. -/
theorem isBanded_mode2Approx_inner_of_eq_patternKronSum {p ℓ q n r l u : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin q × Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hA : A = patternKronSum E B) (hB : ∀ k : Fin p, (B k).IsBanded l u)
    (V : Matrix (Fin p) (Fin r) ℝ) (j : Fin r) :
    (lateralSlice3
      (tucker3Core (matToTensor E A) (1 : Matrix (Fin n) (Fin n) ℝ) V
        (1 : Matrix (Fin n) (Fin n) ℝ)) j).IsBanded l u := by
  rw [lateralSlice3_tucker3Core, transpose_one, Matrix.one_mul, Matrix.mul_one]
  simp_rw [lateralSlice3_matToTensor, hA, hE.kroneckerRightContract_patternKronSum]
  refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.IsBanded l u)
    (fun _ _ ha hb ↦ ha.add hb) (IsBanded.zero n l u) fun k _ ↦ (hB k).smul (V k j)
/-- Combined block-tridiagonal and inner-tridiagonal structure inheritance for `mode2Approx`
on `tridiagPattern ℓ`: both outer factors `C_j` and inner slices `D_j` satisfy
`IsBanded 1 1`, and entries outside block bandwidth `1` or inner bandwidth `1` vanish. -/
theorem isBanded_mode2Approx_tridiagPattern {ℓ n r : ℕ}
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    {B : Fin (bandedBlockPairs ℓ 1).card → Matrix (Fin n) (Fin n) ℝ}
    (hA : A = patternKronSum (tridiagPattern ℓ) B) (hB : ∀ k, (B k).IsBanded 1 1)
    (V : Matrix (Fin (bandedBlockPairs ℓ 1).card) (Fin r) ℝ) :
    (∀ j : Fin r, (patternScalarSum (tridiagPattern ℓ) (fun k ↦ V k j)).IsBanded 1 1) ∧
    (∀ j : Fin r, (lateralSlice3
      (tucker3Core (matToTensor (tridiagPattern ℓ) A) (1 : Matrix (Fin n) (Fin n) ℝ) V
        (1 : Matrix (Fin n) (Fin n) ℝ)) j).IsBanded 1 1) ∧
    (∀ i₁ i₂ : Fin ℓ, ∀ j₁ j₂ : Fin n,
      ((1 : ℤ) < |(i₁ : ℤ) - (i₂ : ℤ)| ∨ (1 : ℤ) < |(j₁ : ℤ) - (j₂ : ℤ)|) →
      mode2Approx (tridiagPattern ℓ) A V (i₁, j₁) (i₂, j₂) = 0) := by
  have hC := isBanded_mode2Approx_outer_tridiagPattern V
  have hD := isBanded_mode2Approx_inner_of_eq_patternKronSum
    (isFrobOrthonormal_tridiagPattern ℓ) hA hB V
  refine ⟨hC, hD, fun i₁ i₂ j₁ j₂ hgt ↦ ?_⟩
  rw [mode2Approx_eq_sum_kronecker, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [kronecker_apply]
  rcases hgt with hi | hj
  · rw [(isBanded_def _ 1 1).mp (hC j) i₁ i₂ (by rw [lt_abs] at hi; omega), zero_mul]
  · rw [(isBanded_def _ 1 1).mp (hD j) j₁ j₂ (by rw [lt_abs] at hj; omega), mul_zero]
/-- Frobenius approximation error identity for `mode2Approx E A V` on the pattern subspace
of a Frobenius-orthonormal pattern family `E`. -/
theorem frobenius_norm_sub_mode2Approx {p ℓ q m n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin m) (Fin n) ℝ, A = patternKronSum E B)
    (V : Matrix (Fin p) (Fin r) ℝ) :
    ‖A - mode2Approx E A V‖ =
      frobeniusNorm (matToTensor E A -
        tucker3Eval (tucker3Core (matToTensor E A) (1 : Matrix (Fin m) (Fin m) ℝ) V
          (1 : Matrix (Fin n) (Fin n) ℝ)) (1 : Matrix (Fin m) (Fin m) ℝ) V
          (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  frobenius_norm_sub_tensorToMat hE hA _
private lemma frobenius_norm_mode2Unfold3 {m p n : ℕ}
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖mode2Unfold3 X‖ = frobeniusNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_frobeniusNorm,
    frobeniusInner_def]
  let e : ((d : Fin 3) → Fin (![m, p, n] d)) ≃ Fin p × Fin n × Fin m :=
    { toFun := fun θ ↦ (θ 1, θ 2, θ 0)
      invFun := fun x d ↦ match d with | ⟨0, _⟩ => x.2.2 | ⟨1, _⟩ => x.1 | ⟨2, _⟩ => x.2.1
      left_inv := fun θ ↦ funext fun d ↦ by fin_cases d <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  symm
  refine (Fintype.sum_equiv e _
    (fun x ↦ mode2Unfold3 X x.1 x.2 * mode2Unfold3 X x.1 x.2)
    (fun θ ↦ congrArg (fun z ↦ z * z)
      (congrArg X (funext fun d ↦ by fin_cases d <;> rfl)))).trans ?_
  rw [Fintype.sum_prod_type]
/-- Pythagorean Frobenius error identity for `mode2Approx E A V` when `V` has orthonormal
columns. -/
theorem frobenius_norm_sq_sub_mode2Approx_of_isOrthonormalCols {p ℓ q m n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin m) (Fin n) ℝ, A = patternKronSum E B)
    {V : Matrix (Fin p) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    ‖A - mode2Approx E A V‖ ^ 2 =
      ‖A‖ ^ 2 - ‖Vᵀ * mode2Unfold3 (matToTensor E A)‖ ^ 2 := by
  obtain ⟨B, hAB⟩ := hA
  have hA_norm : ‖A‖ = frobeniusNorm (matToTensor E A) := by
    conv_lhs => rw [← tensorToMat_matToTensor_of_eq_patternKronSum hE hAB]
    exact frobenius_norm_tensorToMat hE _
  let X := matToTensor E A
  have hUnfold : mode2Unfold3 (tucker3Eval (tucker3Core X (1 : Matrix (Fin m) (Fin m) ℝ) V
      (1 : Matrix (Fin n) (Fin n) ℝ)) (1 : Matrix (Fin m) (Fin m) ℝ) V
      (1 : Matrix (Fin n) (Fin n) ℝ)) = V * (Vᵀ * mode2Unfold3 X) := by
    rw [mode2Unfold3_tucker3Eval, tucker3Core_def, mode2Unfold3_tucker3Eval]
    simp only [transpose_one, one_kronecker_one, Matrix.mul_one]
  rw [frobenius_norm_sub_mode2Approx hE ⟨B, hAB⟩ V, ← frobenius_norm_mode2Unfold3]
  have hsub : mode2Unfold3 (X - tucker3Eval (tucker3Core X (1 : Matrix (Fin m) (Fin m) ℝ) V
      (1 : Matrix (Fin n) (Fin n) ℝ)) (1 : Matrix (Fin m) (Fin m) ℝ) V
      (1 : Matrix (Fin n) (Fin n) ℝ)) = mode2Unfold3 X - V * (Vᵀ * mode2Unfold3 X) := by
    rw [← hUnfold]; ext j ki; simp [mode2Unfold3_apply]
  rw [hsub, hV.frobenius_norm_sq_sub_mul, sub_self, norm_zero, sq, mul_zero, zero_add,
    frobenius_norm_mode2Unfold3, hA_norm]

end Mode2Compression

/-! ### 4. Concrete `Fin 2` witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete `d = 2, m = 1, n = 1` witness verifying `eraHankelMat = eraObsMat * eraCtrlMat`,
exact ERA recovery via `eraObsFront (eraObsMat 3 A C)`, and showing that for `s = 2`,
`rank(O_2) = rank(C_2) = 2 ≠ 1 = n`. -/
theorem era_recovery_and_rank_erratum_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ),
      eraHankelMat 2 A B C = eraObsMat 2 A C * eraCtrlMat 2 A B ∧ (eraObsMat 2 A C).rank = 2 ∧
      (eraCtrlMat 2 A B).rank = 2 ∧ (eraHankelMat 2 A B C).rank = 2 ∧
      (eraObsMat 2 A C).rank ≠ 1 ∧ (eraCtrlMat 2 A B).rank ≠ 1 ∧
      (eraObsFront (eraObsMat 3 A C)).rank = 2 ∧
      (eraObsFront (eraObsMat 3 A C)).pinv * eraObsBack (eraObsMat 3 A C) = A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hO_gram : (eraObsMat 2 A C)ᵀ * eraObsMat 2 A C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, A, C]
  have hO_rank : (eraObsMat 2 A C).rank = 2 :=
    (isOrthonormalCols_iff.mpr hO_gram).rank_eq_card.trans (Fintype.card_fin 2)
  have hC_gram : (eraCtrlMat 2 A B)ᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, transpose_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, A, B]
  have hC_rank : (eraCtrlMat 2 A B).rank = 2 := by
    rw [← rank_transpose]; exact hC_gram.rank_eq_card.trans (Fintype.card_fin 2)
  have hH_rank : (eraHankelMat 2 A B C).rank = 2 :=
    rank_eraHankelMat_eq 2 A B C hO_rank hC_rank
  have hOf_eq : eraObsFront (eraObsMat 3 A C) = eraObsMat 2 A C := by
    ext ⟨i, u⟩ r; simp [eraObsFront_apply, eraObsMat_apply]
  have hOf_rank : (eraObsFront (eraObsMat 3 A C)).rank = 2 := by rw [hOf_eq, hO_rank]
  refine ⟨A, B, C, eraHankelMat_eq_obs_mul_ctrl 2 A B C, hO_rank, hC_rank, hH_rank,
    by omega, by omega, hOf_rank, pinv_eraObsFront_mul_eraObsBack A C hOf_rank⟩

/-- Concrete `s = 2` endpoint witness verifying `(hankelAntiDiagPairs 2 ⟨2, _⟩).card = 1` at
`0`-based index `2` (corresponding to the `1`-based endpoint `k = 2s - 1`). -/
theorem hankelAntiDiagPairs_last_erratum_witness :
    (hankelAntiDiagPairs 2 ⟨2, by decide⟩).card = 1 ∧
      (hankelAntiDiagPairs 2 ⟨1, by decide⟩).card = 2 := by
  refine ⟨card_hankelAntiDiagPairs_last (by decide : 0 < 2), ?_⟩
  rw [card_hankelAntiDiagPairs]; decide

/-- Concrete `s = 2` counterexample showing that replacing `1 / √η_k` by `√η_k` in the Hankel
pattern breaks `Matrix.IsFrobOrthonormal` (`‖E_1‖_F^2 = 4 ≠ 1`) and breaks the reconstruction
identity `tensorToMat E (matToTensor E H) = H`. -/
theorem hankelPattern_unrepaired_scale_erratum_witness :
    let E_bad : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.of fun i j ↦
        if (i, j) ∈ hankelAntiDiagPairs 2 k then
          Real.sqrt ((hankelAntiDiagPairs 2 k).card : ℝ)
        else 0
    let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      eraHankelMat 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.of fun i _ ↦ if i = 0 then 1 else 0)
        (Matrix.of fun _ j ↦ if j = 0 then 1 else 0)
    ‖E_bad ⟨1, by decide⟩‖ ^ 2 = 4 ∧ ¬ IsFrobOrthonormal E_bad ∧
      tensorToMat E_bad (matToTensor E_bad H) ≠ H := by
  intro E_bad H
  have hcard1 : (hankelAntiDiagPairs 2 ⟨1, by decide⟩).card = 2 := by
    rw [card_hankelAntiDiagPairs]; decide
  have hnorm_sq : ‖E_bad ⟨1, by decide⟩‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [E_bad, of_apply, mem_hankelAntiDiagPairs_iff, hcard1, Nat.cast_ofNat,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    norm_num [hsq]
  refine ⟨hnorm_sq, fun hE ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := hE.norm_sq_eq_one ⟨1, by decide⟩
    rw [hnorm_sq] at h1; norm_num at h1
  · have h01 := congr_fun (congr_fun heq (0, 0)) (1, 0)
    have hH : ∀ i j : Fin 2, H (i, 0) (j, 0) = 1 := fun i j ↦ by
      simp [H, eraHankelMat_apply, Matrix.mul_apply]
    rw [tensorToMat_apply, Fin.sum_univ_three] at h01
    simp only [lateralSlice3_matToTensor, kroneckerRightContract_apply, star_trivial,
      Fin.sum_univ_two, hH, mul_one, E_bad, of_apply, mem_hankelAntiDiagPairs_iff,
      Fin.val_zero, Fin.val_one] at h01
    have hcard_eq : (hankelAntiDiagPairs 2 1).card = 2 := hcard1
    rw [hcard_eq] at h01
    have hsq : Real.sqrt 2 * (Real.sqrt 2 + Real.sqrt 2) = 4 := by
      calc Real.sqrt 2 * (Real.sqrt 2 + Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 4 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    norm_num [hsq] at h01

/-- Concrete `N = 2, T = 2` witness on `ℝ` with `gaussianSpaceTimeKernel 90 0.5`, verifying
`C.trace = 4`, `C_hat.trace = 2 * (Uᵀ * C_0 * U).trace`, `C_hat.PosSemidef`, and strict positive
definiteness of `C_hat + (1/10 : ℝ) • 1`. -/
theorem spaceTimeCov_fin_two_witness :
    let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 90
    let C := spaceTimeCovMat 2 (gaussianSpaceTimeKernel 90 0.5) x 0 (1 / 2)
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
    let C_hat := symmTwoSidedApprox (symmToeplitzPattern 2) C U
    C.PosSemidef ∧ C.trace = 4 ∧
      C_hat.trace = 2 *
        (Uᵀ * spaceTimeCovBlock (gaussianSpaceTimeKernel 90 0.5) x (1 / 2) (0 : Fin 2) * U).trace ∧
      C_hat.PosSemidef ∧ (C_hat + (1 / 10 : ℝ) • 1).PosDef ∧
      0 ≤ C_hat.trace ∧ C_hat.trace ≤ C.trace := by
  intro x C U C_hat
  let c : ℝ := Real.exp (-1)
  have hc_lt : c < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc_pos : 0 < c := Real.exp_pos (-1)
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then c else s)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else c
  have hLM : L * Lᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, L, M, of_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · norm_num
    · norm_num
    · norm_num
    · linarith [show c * c + s * s = c ^ 2 + s ^ 2 by ring, hs_sq]
  have hC_kron : C = M ⊗ₖ M := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [C, spaceTimeCovMat_apply, kronecker_apply, M, of_apply,
      gaussianSpaceTimeKernel_def, x]
    have hexp2 : Real.exp (-2) = c * c := by
      dsimp only [c]; rw [← Real.exp_add]; ring_nf
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [Real.dist_eq, c, hexp2]
  have hC_fac : C = (L ⊗ₖ L) * (L ⊗ₖ L)ᴴ := by
    rw [hC_kron, ← hLM, conjTranspose_eq_transpose_of_trivial, transpose_kronecker,
      ← mul_kronecker_mul]
  have hC_psd : C.PosSemidef := by
    rw [hC_fac]
    simpa only [Matrix.mul_one] using
      (PosSemidef.one (n := Fin 2 × Fin 2) (R := ℝ)).mul_mul_conjTranspose_same (L ⊗ₖ L)
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htrC : C.trace = 4 := by
    rw [trace_spaceTimeCovMat_of_diag_one 2 _ x 0 (1 / 2) (gaussianSpaceTimeKernel_zero 90 0.5)]
    norm_num
  have htrChat : C_hat.trace = 2 * (Uᵀ *
      spaceTimeCovBlock (gaussianSpaceTimeKernel 90 0.5) x (1 / 2) (0 : Fin 2) * U).trace := by
    have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    simpa only [Nat.cast_ofNat, h0] using
      trace_symmTwoSidedApprox_spaceTimeCovMat 2 (gaussianSpaceTimeKernel 90 0.5) x 0 (1 / 2)
        hU (by decide : 0 < 2)
  have hChat_psd : C_hat.PosSemidef :=
    posSemidef_symmTwoSidedApprox_spaceTimeCovMat 2 (gaussianSpaceTimeKernel 90 0.5) x 0
      (by norm_num) U hC_psd
  have hChat_pd : (C_hat + (1 / 10 : ℝ) • 1).PosDef :=
    posDef_symmTwoSidedApprox_spaceTimeCovMat_add_nugget 2 (gaussianSpaceTimeKernel 90 0.5) x 0
      (by norm_num) U hC_psd (by norm_num)
  obtain ⟨h0, hle, -⟩ :=
    trace_symmTwoSidedApprox_spaceTimeCovMat_le 2 (gaussianSpaceTimeKernel 90 0.5) x 0
      (by norm_num) hU hC_psd
  exact ⟨hC_psd, htrC, htrChat, hChat_psd, hChat_pd, h0, hle⟩

/-- Concrete `ℓ = 2, n = 2` witness verifying `mode2Approx` on `tridiagPattern 2`: outer factors
`C_j` and inner slices `D_j` satisfy `IsBanded 1 1`, and `mode2Approx ≠ 0`. -/
theorem mode2Approx_tridiag_fin_two_witness :
    let B : Fin (bandedBlockPairs 2 1).card → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 1 else 2
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := patternKronSum (tridiagPattern 2) B
    let V : Matrix (Fin (bandedBlockPairs 2 1).card) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    (∀ k, (B k).IsBanded 1 1) ∧
      (∀ j : Fin 1, (patternScalarSum (tridiagPattern 2) (fun k ↦ V k j)).IsBanded 1 1) ∧
      (∀ j : Fin 1, (lateralSlice3 (tucker3Core (matToTensor (tridiagPattern 2) A)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) V (1 : Matrix (Fin 2) (Fin 2) ℝ)) j).IsBanded 1 1) ∧
      mode2Approx (tridiagPattern 2) A V ≠ 0 := by
  intro B A V
  have hB : ∀ k, (B k).IsBanded 1 1 := fun _ i j hgt ↦ by
    exfalso; rcases hgt with h | h <;> omega
  obtain ⟨hC, hD, -⟩ := isBanded_mode2Approx_tridiagPattern (rfl : A = _) hB V
  refine ⟨hB, hC, hD, fun h0 ↦ ?_⟩
  have h00 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  rw [mode2Approx_eq_sum_kronecker, Matrix.sum_apply, Fin.sum_univ_one, kronecker_apply,
    lateralSlice3_tucker3Core, transpose_one, Matrix.one_mul, Matrix.mul_one] at h00
  simp_rw [lateralSlice3_matToTensor, A,
    (isFrobOrthonormal_tridiagPattern 2).kroneckerRightContract_patternKronSum] at h00
  have houter : patternScalarSum (tridiagPattern 2) (fun k ↦ V k 0) 0 0 = 1 := by
    rw [patternScalarSum_apply]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (bandedBlockPairs 2 1).card,
        ((bandedBlockPairs 2 1).equivFin.symm k₀).1 = (0, 0) :=
      ⟨(bandedBlockPairs 2 1).equivFin ⟨(0, 0), by simp⟩, by simp⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
      have hne : ((0 : Fin 2), (0 : Fin 2)) ≠ ((bandedBlockPairs 2 1).equivFin.symm k).1 :=
        fun heq ↦ hk
          ((bandedBlockPairs 2 1).equivFin.symm.injective (Subtype.ext (hk₀.trans heq).symm))
      simp [tridiagPattern_apply, hne]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp [V, tridiagPattern_apply, hk₀]
  have hinner : (∑ k : Fin (bandedBlockPairs 2 1).card, V k 0 • B k) 0 0 =
      ((bandedBlockPairs 2 1).card : ℝ) := by simp [V, B, Finset.sum_const, nsmul_eq_mul]
  rw [houter, one_mul, hinner, Matrix.zero_apply] at h00
  have hpos : (0 : ℝ) < ((bandedBlockPairs 2 1).card : ℝ) := by
    rw [card_bandedBlockPairs_one (by decide : 1 ≤ 2)]; norm_num
  exact hpos.ne' h00

/-- Concrete `ℓ = 3, n = 3` witness verifying non-vacuous tridiagonal sparsity (`IsBanded 1 1`
at off-band index `(0, 2)`) for both outer and inner factors of `mode2Approx`. -/
theorem mode2Approx_tridiag_fin_three_witness :
    let B : Fin (bandedBlockPairs 3 1).card → Matrix (Fin 3) (Fin 3) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if |(i : ℤ) - (j : ℤ)| ≤ 1 then 1 else 0
    let A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := patternKronSum (tridiagPattern 3) B
    let V : Matrix (Fin (bandedBlockPairs 3 1).card) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    (∀ j : Fin 1, (patternScalarSum (tridiagPattern 3) (fun k ↦ V k j)).IsBanded 1 1) ∧
      (∀ j : Fin 1, (lateralSlice3 (tucker3Core (matToTensor (tridiagPattern 3) A)
        (1 : Matrix (Fin 3) (Fin 3) ℝ) V (1 : Matrix (Fin 3) (Fin 3) ℝ)) j).IsBanded 1 1) ∧
      mode2Approx (tridiagPattern 3) A V (0, 0) (2, 0) = 0 ∧
      mode2Approx (tridiagPattern 3) A V (0, 0) (0, 2) = 0 := by
  intro B A V
  have hB : ∀ k, (B k).IsBanded 1 1 := fun _ i j hgt ↦ by
    simp only [B, of_apply, ite_eq_right_iff]; intro hle; rw [abs_le] at hle; omega
  obtain ⟨hC, hD, hzero⟩ := isBanded_mode2Approx_tridiagPattern (rfl : A = _) hB V
  exact ⟨hC, hD, hzero 0 2 0 0 (Or.inl (by decide)), hzero 0 0 0 2 (Or.inr (by decide))⟩

end Witnesses

end Papers.arxiv_2105_01170
