module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2101_03314.SystemModel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Proposed Two-Phase Channel Estimation (2PCE) Protocol: Phase I and Case $M \ge N$

This module formalizes Sections III-A, III-B (general formulation and Lemma 1), and III-B1
($M \ge N$ regime) of Yi Wei, Ming-Min Zhao, Min-Jian Zhao, and Yunlong Cai, *"Channel
Estimation for IRS-aided Multiuser Communications with Reduced Error Propagation"*
(`arXiv:2101.03314v1`).

## Main declarations

* `Papers.«arxiv-2101.03314».dftMatrixUnnorm`: unnormalized $n \times n$ DFT matrix
  $\sqrt{n}\,\mathbf{F}_n$, proved unitary up to scale $n$ and invertible for $n \ge 1$.
* `Papers.«arxiv-2101.03314».phaseIDFTMatrix`, `Papers.«arxiv-2101.03314».phaseIReflection`,
  `Papers.«arxiv-2101.03314».phaseIReceivedMatrix`, `Papers.«arxiv-2101.03314».phaseIEstimator`,
  and `Papers.«arxiv-2101.03314».phaseIEstimator_noiseless`: Phase I joint estimation of
  $\mathbf{h}_{d,1}$ and $\mathbf{H}_1$ over $\tau_1 = N + 1$ time slots.
* `Papers.«arxiv-2101.03314».IsScaledReflectedChannel`,
  `Papers.«arxiv-2101.03314».phaseIIMatrix`, `Papers.«arxiv-2101.03314».phaseIIReceivedVec_eq`,
  and `Papers.«arxiv-2101.03314».existsUnique_mulVec_of_mem_range_iff`: Phase II linear system
  and Lemma 1 (`\label{linearLemma}`).
* `Papers.«arxiv-2101.03314».phaseIIAuxMatrixCaseA`,
  `Papers.«arxiv-2101.03314».phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA`,
  `Papers.«arxiv-2101.03314».phaseIIMatrixCaseA_rank`, and
  `Papers.«arxiv-2101.03314».phaseIIEstimatorCaseA_noiseless`: Case $M \ge N$ orthogonal pilot
  decoupling and exact recovery over $\tau_2 = 2(K - 1)$ time slots.

## Source correspondence

* Section III-A (`\eqref{eq3}`, `\eqref{eq44}`, `\eqref{eq50}`, lines 456–487 of
  `IRS_chaEst9_2.tex`, `arXiv:2101.03314v1`): `phaseIDFTMatrix`, `phaseIReflection`,
  `phaseIPilot`, `phaseICompositeChannel`, `phaseIReceivedMatrix_eq`, `phaseIEstimator`,
  `phaseIEstimator_eq_add_noise`, `phaseIEstimator_noiseless`.
* Section III-B (`\eqref{A-14}`–`\eqref{A17}`, Lemma `\label{linearLemma}`, lines 488–555):
  `IsScaledReflectedChannel`, `channelScalingVec`, `phaseIIUnknownVec`, `phaseIIMatrix`,
  `phaseIIReceivedVec_eq`, `existsUnique_mulVec_of_mem_range_iff`,
  `existsUnique_mulVec_eq_self_iff`, `existsUnique_mulVec_forall_iff`.
* Section III-B1 (`\eqref{A14}`–`\eqref{B-1}`, lines 561–608): `phaseIIPilotCaseA`,
  `phaseIIReflectionCaseA`, `phaseIIBlockMat`, `phaseIIAuxMatrixCaseA`, `phaseIIMatrixCaseA`,
  `phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA`, `phaseIIEstimatorCaseA_noiseless`.

## Formalization notes

* In `arXiv:2101.03314v1` (`IRS_chaEst9_2.tex`, Section III-B, Lemma 1 `\label{linearLemma}`,
  lines 550–552), the statement quantifies *"for any vector $\mathbf{y} \in \mathbb{C}^{d_1 \times
  1}$"*, whereas when $d_1 > d_2$ right-hand sides outside $\mathrm{range}(\mathbf{W})$ have no
  solution (`not_forall_existsUnique_mulVec_tall`; see also `existsUnique_mulVec_forall_iff`).
  Restricting $\mathbf{y}$ to consistent observations $\mathbf{y} \in \mathrm{range}(\mathbf{W})$
  (`existsUnique_mulVec_of_mem_range_iff`) matches the noiseless measurement system
  $\mathbf{y}^{\mathrm{II}} = \sqrt{p}\mathbf{W}^{\mathrm{II}}\mathbf{x}^{\mathrm{II}}$ in the
  proof and later subsections.
* In `arXiv:2101.03314v1` (`IRS_chaEst9_2.tex`, Section III-B1, `\eqref{SIGMA}`, line 581), the
  ambient dimension of $\boldsymbol{\Sigma}_k$ is printed as $\mathbb{C}^{2M \times (N+M)(K-1)}$
  instead of $\mathbb{C}^{2M \times 2(K-1)M}$ matching its $2 \times 2(K-1)$ block structure of
  $M \times M$ blocks (`phaseIIAuxMatrixCaseA`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2101_03314

/-! ### Unnormalized DFT Matrices -/

section UnnormDFT

/-- Unnormalized $n \times n$ discrete Fourier transform (DFT) matrix
$[\mathbf{D}_n]_{i,j} = \exp(-2\pi \mathrm{i} \cdot i \cdot j / n)$. -/
def dftMatrixUnnorm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt n : ℂ) • Matrix.dftMatrix n

/-- Unfolding lemma for `dftMatrixUnnorm`. -/
theorem dftMatrixUnnorm_def (n : ℕ) :
    dftMatrixUnnorm n = (Real.sqrt n : ℂ) • Matrix.dftMatrix n :=
  rfl

/-- Entrywise evaluation of `dftMatrixUnnorm`. -/
@[simp, grind =]
theorem dftMatrixUnnorm_apply (n : ℕ) (i j : Fin n) :
    dftMatrixUnnorm n i j =
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 i
  · have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    simp only [dftMatrixUnnorm_def, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

/-- `dftMatrixUnnorm n` is symmetric: `(dftMatrixUnnorm n)ᵀ = dftMatrixUnnorm n`. -/
theorem dftMatrixUnnorm_transpose (n : ℕ) :
    (dftMatrixUnnorm n)ᵀ = dftMatrixUnnorm n := by
  ext i j
  simp only [Matrix.transpose_apply, dftMatrixUnnorm_apply]
  congr 1
  ring

/-- The zeroth row of `dftMatrixUnnorm n` consists of all ones. -/
theorem dftMatrixUnnorm_zero_row (n : ℕ) [NeZero n] (j : Fin n) :
    dftMatrixUnnorm n 0 j = 1 := by
  simp [dftMatrixUnnorm_apply]

/-- Every entry of `dftMatrixUnnorm n` has unit modulus. -/
theorem norm_dftMatrixUnnorm (n : ℕ) (i j : Fin n) :
    ‖dftMatrixUnnorm n i j‖ = 1 := by
  rw [dftMatrixUnnorm_apply]
  have hcast :
      -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ) =
        ((-2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp_ofReal_mul_I]

/-- Columns of `dftMatrixUnnorm n` are mutually orthogonal with squared norm `n` for `n ≠ 0`. -/
theorem dftMatrixUnnorm_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (dftMatrixUnnorm n)ᴴ * dftMatrixUnnorm n = (n : ℂ) • 1 := by
  rw [dftMatrixUnnorm_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.dftMatrix_conjTranspose_mul_self n]
  congr 1
  rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Rows of `dftMatrixUnnorm n` are mutually orthogonal with squared norm `n` for `n ≠ 0`. -/
theorem dftMatrixUnnorm_mul_conjTranspose (n : ℕ) [NeZero n] :
    dftMatrixUnnorm n * (dftMatrixUnnorm n)ᴴ = (n : ℂ) • 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : (((n : ℂ)⁻¹ • (dftMatrixUnnorm n)ᴴ) * dftMatrixUnnorm n) = 1 := by
    rw [Matrix.smul_mul, dftMatrixUnnorm_conjTranspose_mul_self, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  have h2 : dftMatrixUnnorm n * ((n : ℂ)⁻¹ • (dftMatrixUnnorm n)ᴴ) = 1 :=
    mul_eq_one_comm.mpr h1
  rw [Matrix.mul_smul] at h2
  calc
    dftMatrixUnnorm n * (dftMatrixUnnorm n)ᴴ
        = (n : ℂ) • ((n : ℂ)⁻¹ • (dftMatrixUnnorm n * (dftMatrixUnnorm n)ᴴ)) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = (n : ℂ) • 1 := by rw [h2]

/-- `dftMatrixUnnorm n` is invertible over `ℂ` whenever `n ≠ 0`. -/
theorem isUnit_dftMatrixUnnorm (n : ℕ) [NeZero n] :
    IsUnit (dftMatrixUnnorm n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : dftMatrixUnnorm n * ((n : ℂ)⁻¹ • (dftMatrixUnnorm n)ᴴ) = 1 := by
    rw [Matrix.mul_smul, dftMatrixUnnorm_mul_conjTranspose, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have h2 : ((n : ℂ)⁻¹ • (dftMatrixUnnorm n)ᴴ) * dftMatrixUnnorm n = 1 :=
    mul_eq_one_comm.mp h1
  exact ⟨⟨dftMatrixUnnorm n, (n : ℂ)⁻¹ • (dftMatrixUnnorm n)ᴴ, h1, h2⟩, rfl⟩

/-- Explicit matrix inverse `(dftMatrixUnnorm n)⁻¹ = n⁻¹ • (dftMatrixUnnorm n)ᴴ`. -/
theorem inv_dftMatrixUnnorm (n : ℕ) [NeZero n] :
    (dftMatrixUnnorm n)⁻¹ = ((n : ℂ)⁻¹) • (dftMatrixUnnorm n)ᴴ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, dftMatrixUnnorm_mul_conjTranspose, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- The Moore–Penrose pseudoinverse of `dftMatrixUnnorm n` equals its inverse for `n ≠ 0`. -/
theorem pinv_dftMatrixUnnorm (n : ℕ) [NeZero n] :
    (dftMatrixUnnorm n).pinv = (dftMatrixUnnorm n)⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv (isUnit_dftMatrixUnnorm n)

/-- Column inner product identity for `dftMatrixUnnorm n`. -/
theorem dftMatrixUnnorm_col_inner (n : ℕ) [NeZero n] (u u' : Fin n) :
    ∑ s : Fin n, star (dftMatrixUnnorm n s u) * dftMatrixUnnorm n s u' =
      if u = u' then (n : ℂ) else 0 := by
  have h := congrFun (congrFun (dftMatrixUnnorm_conjTranspose_mul_self n) u) u'
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

end UnnormDFT

/-! ### Phase I: Joint Direct and Reflected Channel Estimation for Typical User -/

section PhaseI

/-- Phase I $(N + 1) \times (N + 1)$ unnormalized DFT reflection matrix
$\mathbf{V}^{\mathrm{I}}$. -/
def phaseIDFTMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  dftMatrixUnnorm (N + 1)

/-- Unfolding lemma for `phaseIDFTMatrix`. -/
theorem phaseIDFTMatrix_def (N : ℕ) :
    phaseIDFTMatrix N = dftMatrixUnnorm (N + 1) :=
  rfl

/-- IRS reflection vector $\boldsymbol{\theta}_i \in \mathbb{C}^N$ in Phase I time slot
$i \in \mathrm{Fin}(N + 1)$, extracted from rows $1, \dots, N$ of column $i$ of
$\mathbf{V}^{\mathrm{I}}$. -/
def phaseIReflection (N : ℕ) (i : Fin (N + 1)) : Fin N → ℂ :=
  fun n ↦ phaseIDFTMatrix N n.succ i

/-- Unfolding lemma for `phaseIReflection`. -/
theorem phaseIReflection_def (N : ℕ) (i : Fin (N + 1)) :
    phaseIReflection N i = fun n ↦ phaseIDFTMatrix N n.succ i :=
  rfl

/-- Entrywise evaluation of `phaseIReflection`. -/
@[simp, grind =]
theorem phaseIReflection_apply (N : ℕ) (i : Fin (N + 1)) (n : Fin N) :
    phaseIReflection N i n = phaseIDFTMatrix N n.succ i :=
  rfl

/-- Every Phase I IRS reflection vector switches all $N$ reflecting elements on with unit
modulus. -/
theorem isFullOnReflection_phaseIReflection (N : ℕ) (i : Fin (N + 1)) :
    IsFullOnReflection (phaseIReflection N i) :=
  fun n ↦ norm_dftMatrixUnnorm (N + 1) n.succ i

/-- Phase I user pilot vector: only the typical user `0` transmits `1`, and all other users are
silent (`0`). -/
def phaseIPilot (K : ℕ) [NeZero K] : Fin K → ℂ :=
  Pi.single 0 1

/-- Unfolding lemma for `phaseIPilot`. -/
theorem phaseIPilot_def (K : ℕ) [NeZero K] :
    phaseIPilot K = Pi.single 0 1 :=
  rfl

/-- Every entry of `phaseIPilot` satisfies the valid pilot symbol constraint. -/
theorem isValidPilotSymbol_phaseIPilot (K : ℕ) [NeZero K] (k : Fin K) :
    IsValidPilotSymbol (phaseIPilot K k) := by
  by_cases hk : k = 0
  · subst hk
    simp [phaseIPilot_def]
  · simp [phaseIPilot_def, Pi.single_eq_of_ne hk]

/-- Composite channel matrix $\mathbf{X}^{\mathrm{I}} = [\mathbf{h}_{d,1}, \mathbf{H}_1] \in
\mathbb{C}^{M \times (N + 1)}$ associated with the typical user. -/
def phaseICompositeChannel {M N : ℕ} (h_d0 : Fin M → ℂ) (H0 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin (N + 1)) ℂ :=
  Matrix.of fun m j ↦ Fin.cases (h_d0 m) (fun n ↦ H0 m n) j

/-- Unfolding lemma for `phaseICompositeChannel`. -/
theorem phaseICompositeChannel_def {M N : ℕ} (h_d0 : Fin M → ℂ)
    (H0 : Matrix (Fin M) (Fin N) ℂ) :
    phaseICompositeChannel h_d0 H0 =
      Matrix.of fun m j ↦ Fin.cases (h_d0 m) (fun n ↦ H0 m n) j :=
  rfl

/-- Column `0` of `phaseICompositeChannel` is `h_d0`. -/
@[simp]
theorem phaseICompositeChannel_apply_zero {M N : ℕ} (h_d0 : Fin M → ℂ)
    (H0 : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) :
    phaseICompositeChannel h_d0 H0 m 0 = h_d0 m :=
  rfl

/-- Column `n.succ` of `phaseICompositeChannel` is column `n` of `H0`. -/
@[simp]
theorem phaseICompositeChannel_apply_succ {M N : ℕ} (h_d0 : Fin M → ℂ)
    (H0 : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (n : Fin N) :
    phaseICompositeChannel h_d0 H0 m n.succ = H0 m n :=
  rfl

/-- Matrix-product expansion of `phaseICompositeChannel h_d0 H0 * phaseIDFTMatrix N` at entry
`(m, i)`. -/
theorem phaseICompositeChannel_mul_phaseIDFTMatrix_apply {M N : ℕ} (h_d0 : Fin M → ℂ)
    (H0 : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (i : Fin (N + 1)) :
    (phaseICompositeChannel h_d0 H0 * phaseIDFTMatrix N) m i =
      h_d0 m + (H0 *ᵥ phaseIReflection N i) m := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [phaseIDFTMatrix_def, Matrix.mulVec, dotProduct]

/-- Overall Phase I received signal matrix $\mathbf{Y}^{\mathrm{I}} \in
\mathbb{C}^{M \times (N + 1)}$ across the $\tau_1 = N + 1$ time slots. -/
def phaseIReceivedMatrix {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) : Matrix (Fin M) (Fin (N + 1)) ℂ :=
  Matrix.of fun m i ↦
    receivedSignalCompact h_d H p (phaseIPilot K) (phaseIReflection N i) (N_mat.col i) m

/-- Unfolding lemma for `phaseIReceivedMatrix`. -/
theorem phaseIReceivedMatrix_def {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIReceivedMatrix h_d H p N_mat =
      Matrix.of fun m i ↦
        receivedSignalCompact h_d H p (phaseIPilot K) (phaseIReflection N i) (N_mat.col i) m :=
  rfl

/-- Matrix form of the Phase I received signal:
$\mathbf{Y}^{\mathrm{I}} = \sqrt{p}\,\mathbf{X}^{\mathrm{I}}\mathbf{V}^{\mathrm{I}} +
\mathbf{N}^{\mathrm{I}}$. -/
theorem phaseIReceivedMatrix_eq {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIReceivedMatrix h_d H p N_mat =
      (Real.sqrt p : ℂ) • (phaseICompositeChannel (h_d 0) (H 0) * phaseIDFTMatrix N) + N_mat := by
  ext m i
  rw [phaseIReceivedMatrix_def, Matrix.of_apply, receivedSignalCompact_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, phaseICompositeChannel_mul_phaseIDFTMatrix_apply]
  have hsum :
      (∑ k : Fin K, ((Real.sqrt p : ℂ) * phaseIPilot K k) *
          (h_d k m + (H k *ᵥ phaseIReflection N i) m)) =
        (Real.sqrt p : ℂ) * (h_d 0 m + (H 0 *ᵥ phaseIReflection N i) m) := by
    rw [Finset.sum_eq_single 0]
    · simp [phaseIPilot_def]
    · intro k _ hk
      simp [phaseIPilot_def, Pi.single_eq_of_ne hk]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [hsum, Matrix.col_apply]

/-- Phase I least-squares estimator $\hat{\mathbf{X}}^{\mathrm{I}} =
\frac{\mathbf{Y}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N + 1)}$. -/
def phaseIEstimator {M N : ℕ} (p : ℝ) (Y_I : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin (N + 1)) ℂ :=
  (((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) • (Y_I * (phaseIDFTMatrix N)ᴴ)

/-- Unfolding lemma for `phaseIEstimator`. -/
theorem phaseIEstimator_def {M N : ℕ} (p : ℝ) (Y_I : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIEstimator p Y_I =
      (((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) • (Y_I * (phaseIDFTMatrix N)ᴴ) :=
  rfl

/-- Estimated direct channel $\hat{\mathbf{h}}_{d,1}$ extracted from column `0` of
`phaseIEstimator`. -/
def phaseIDirectEst {M N : ℕ} (p : ℝ) (Y_I : Matrix (Fin M) (Fin (N + 1)) ℂ) : Fin M → ℂ :=
  (phaseIEstimator p Y_I).col 0

/-- Estimated reflected channel $\hat{\mathbf{H}}_1$ extracted from columns `1, ..., N` of
`phaseIEstimator`. -/
def phaseIReflectedEst {M N : ℕ} (p : ℝ) (Y_I : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ phaseIEstimator p Y_I m n.succ

/-- Exact signal-plus-noise decomposition of `phaseIEstimator`:
$\hat{\mathbf{X}}^{\mathrm{I}} = \mathbf{X}^{\mathrm{I}} +
\frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N + 1)}$. -/
theorem phaseIEstimator_eq_add_noise {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) {p : ℝ} (hp : 0 < p)
    (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIEstimator p (phaseIReceivedMatrix h_d H p N_mat) =
      phaseICompositeChannel (h_d 0) (H 0) +
        (((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) • (N_mat * (phaseIDFTMatrix N)ᴴ) := by
  have hp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hN_ne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [phaseIEstimator_def, phaseIReceivedMatrix_eq, Matrix.add_mul, smul_add, Matrix.smul_mul,
    Matrix.mul_assoc, phaseIDFTMatrix_def, dftMatrixUnnorm_mul_conjTranspose, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  have hcoef :
      ((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹ * (Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ) =
        1 := by
    field_simp [hp_ne, hN_ne]
  rw [hcoef, one_smul]

/-- In the noiseless case (`N_mat = 0`), `phaseIEstimator` recovers
$\mathbf{X}^{\mathrm{I}} = [\mathbf{h}_{d,1}, \mathbf{H}_1]$ exactly for any `p > 0`. -/
theorem phaseIEstimator_noiseless {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) {p : ℝ} (hp : 0 < p) :
    phaseIEstimator p (phaseIReceivedMatrix h_d H p 0) =
      phaseICompositeChannel (h_d 0) (H 0) := by
  rw [phaseIEstimator_eq_add_noise h_d H hp 0]
  simp

/-- In the noiseless case, `phaseIDirectEst` recovers $\mathbf{h}_{d,1}$ exactly. -/
theorem phaseIDirectEst_noiseless {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) {p : ℝ} (hp : 0 < p) :
    phaseIDirectEst p (phaseIReceivedMatrix h_d H p 0) = h_d 0 := by
  ext m
  simp [phaseIDirectEst, phaseIEstimator_noiseless h_d H hp]

/-- In the noiseless case, `phaseIReflectedEst` recovers $\mathbf{H}_1$ exactly. -/
theorem phaseIReflectedEst_noiseless {K M N : ℕ} [NeZero K] (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) {p : ℝ} (hp : 0 < p) :
    phaseIReflectedEst p (phaseIReceivedMatrix h_d H p 0) = H 0 := by
  ext m n
  simp [phaseIReflectedEst, phaseIEstimator_noiseless h_d H hp]

end PhaseI

/-! ### Phase II General Formulation and Lemma 1 -/

section PhaseIIGeneral

/-- Scaling relation $\mathbf{H}_k = \mathbf{H}_1 \mathrm{diag}(\boldsymbol{\mu}_k)$ between
the reflected channel of user $k$ and that of the typical user. -/
def IsScaledReflectedChannel {M N : ℕ} (H1 Hk : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin N → ℂ) : Prop :=
  Hk = H1 * Matrix.diagonal μ

/-- Unfolding lemma for `IsScaledReflectedChannel`. -/
theorem isScaledReflectedChannel_def {M N : ℕ} (H1 Hk : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin N → ℂ) :
    IsScaledReflectedChannel H1 Hk μ ↔ Hk = H1 * Matrix.diagonal μ :=
  Iff.rfl

/-- Element-wise scaling vector $\boldsymbol{\mu}_k$ with entries
$\mu_{k,n} = [\mathbf{h}_{r,k}]_n / [\mathbf{h}_{r,1}]_n$. -/
def channelScalingVec {N : ℕ} (h_r1 h_rk : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ h_rk n / h_r1 n

/-- Unfolding lemma for `channelScalingVec`. -/
theorem channelScalingVec_def {N : ℕ} (h_r1 h_rk : Fin N → ℂ) :
    channelScalingVec h_r1 h_rk = fun n ↦ h_rk n / h_r1 n :=
  rfl

/-- Cascaded reflected channels satisfy `IsScaledReflectedChannel` with `channelScalingVec`
whenever the typical user's user-IRS channel has nonvanishing entries. -/
theorem isScaledReflectedChannel_cascaded {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    {h_r1 : Fin N → ℂ} (hnz : ∀ n, h_r1 n ≠ 0) (h_rk : Fin N → ℂ) :
    IsScaledReflectedChannel (cascadedReflectedChannel G h_r1)
      (cascadedReflectedChannel G h_rk) (channelScalingVec h_r1 h_rk) := by
  ext m n
  simp [cascadedReflectedChannel_apply, Matrix.mul_diagonal, channelScalingVec_def,
    mul_div_cancel₀ _ (hnz n), mul_assoc]

/-- Action of a scaled reflected channel `(H1 * Matrix.diagonal μ)` on a reflection vector `θ`. -/
theorem mul_diagonal_mulVec_comm {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (μ θ : Fin N → ℂ) :
    (H1 * Matrix.diagonal μ) *ᵥ θ = (H1 * Matrix.diagonal θ) *ᵥ μ := by
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Embeds a pilot vector `a : Fin (K - 1) → ℂ` for the $K - 1$ non-typical users into
`Fin K → ℂ` with `0` at the typical user `0`. -/
def phaseIIPilotFull {K : ℕ} (hK : 1 ≤ K) (a : Fin (K - 1) → ℂ) : Fin K → ℂ :=
  fun k ↦ if hk : k.1 = 0 then 0 else a ⟨k.1 - 1, by omega⟩

/-- At index `⟨0, hK⟩`, `phaseIIPilotFull` vanishes. -/
@[simp]
theorem phaseIIPilotFull_zero {K : ℕ} (hK : 1 ≤ K) (a : Fin (K - 1) → ℂ) :
    phaseIIPilotFull hK a ⟨0, hK⟩ = 0 := by
  simp [phaseIIPilotFull]

/-- At index `⟨u.1 + 1, _⟩`, `phaseIIPilotFull` evaluates to `a u`. -/
@[simp]
theorem phaseIIPilotFull_succ {K : ℕ} (hK : 1 ≤ K) (a : Fin (K - 1) → ℂ)
    (u : Fin (K - 1)) :
    phaseIIPilotFull hK a ⟨u.1 + 1, by omega⟩ = a u := by
  simp [phaseIIPilotFull]

/-- Stacked Phase II unknown vector $\mathbf{x}^{\mathrm{II}} =
[\boldsymbol{\mu}_2; \dots; \boldsymbol{\mu}_K; \mathbf{h}_{d,2}; \dots; \mathbf{h}_{d,K}]$
of dimension $(K - 1)(N + M)$. -/
def phaseIIUnknownVec {K M N : ℕ} (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin (K - 1) → Fin M → ℂ) :
    ((Fin (K - 1) × Fin N) ⊕ (Fin (K - 1) × Fin M)) → ℂ :=
  Sum.elim (Function.uncurry μ) (Function.uncurry h_d)

/-- Phase II system matrix $\mathbf{W}^{\mathrm{II}}$ of size
$(\tau_2 M) \times (K - 1)(N + M)$. -/
def phaseIIMatrix {K M N : ℕ} {τ₂ : Type*} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (a : Fin (K - 1) → τ₂ → ℂ) (θ : τ₂ → Fin N → ℂ) :
    Matrix (τ₂ × Fin M) ((Fin (K - 1) × Fin N) ⊕ (Fin (K - 1) × Fin M)) ℂ :=
  Matrix.of fun (tm : τ₂ × Fin M)
      (j : (Fin (K - 1) × Fin N) ⊕ (Fin (K - 1) × Fin M)) ↦
    match j with
    | Sum.inl un => a un.1 tm.1 * (H1 * Matrix.diagonal (θ tm.1)) tm.2 un.2
    | Sum.inr um => a um.1 tm.1 * (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 um.2

/-- Stacked Phase II received signal vector $\mathbf{y}^{\mathrm{II}}$ across $\tau_2$ time
slots. -/
def phaseIIReceivedVec {K M N : ℕ} {τ₂ : Type*} (hK : 1 ≤ K) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (a : Fin (K - 1) → τ₂ → ℂ) (θ : τ₂ → Fin N → ℂ)
    (n_II : τ₂ → Fin M → ℂ) : (τ₂ × Fin M) → ℂ :=
  fun tm ↦
    receivedSignalCompact h_d H p (phaseIIPilotFull hK (fun u ↦ a u tm.1)) (θ tm.1)
      (n_II tm.1) tm.2

/-- Unfolding lemma for `phaseIIReceivedVec`. -/
theorem phaseIIReceivedVec_def {K M N : ℕ} {τ₂ : Type*} (hK : 1 ≤ K)
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (a : Fin (K - 1) → τ₂ → ℂ) (θ : τ₂ → Fin N → ℂ)
    (n_II : τ₂ → Fin M → ℂ) :
    phaseIIReceivedVec hK h_d H p a θ n_II =
      fun tm ↦ receivedSignalCompact h_d H p (phaseIIPilotFull hK (fun u ↦ a u tm.1))
        (θ tm.1) (n_II tm.1) tm.2 :=
  rfl

/-- Entrywise evaluation of `phaseIIReceivedVec`. -/
@[simp, grind =]
theorem phaseIIReceivedVec_apply {K M N : ℕ} {τ₂ : Type*} (hK : 1 ≤ K)
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (a : Fin (K - 1) → τ₂ → ℂ) (θ : τ₂ → Fin N → ℂ)
    (n_II : τ₂ → Fin M → ℂ) (tm : τ₂ × Fin M) :
    phaseIIReceivedVec hK h_d H p a θ n_II tm =
      receivedSignalCompact h_d H p (phaseIIPilotFull hK (fun u ↦ a u tm.1))
        (θ tm.1) (n_II tm.1) tm.2 :=
  rfl

/-- Compact matrix-vector form of the stacked Phase II received signal:
$\mathbf{y}^{\mathrm{II}} = \sqrt{p}\,\mathbf{W}^{\mathrm{II}}
\mathbf{x}^{\mathrm{II}} + \mathbf{n}^{\mathrm{II}}$. -/
theorem phaseIIReceivedVec_eq {K M N : ℕ} {τ₂ : Type*} (hK : 1 ≤ K)
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ)
    (h_scaled : ∀ u : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u.1 + 1, by omega⟩) (μ u))
    (p : ℝ) (a : Fin (K - 1) → τ₂ → ℂ) (θ : τ₂ → Fin N → ℂ)
    (n_II : τ₂ → Fin M → ℂ) :
    phaseIIReceivedVec hK h_d H p a θ n_II =
      (Real.sqrt p : ℂ) •
        (phaseIIMatrix (H ⟨0, hK⟩) a θ *ᵥ
          phaseIIUnknownVec μ (fun u ↦ h_d ⟨u.1 + 1, by omega⟩)) +
        Function.uncurry n_II := by
  ext ⟨t, m⟩
  simp only [phaseIIReceivedVec, receivedSignalCompact_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.uncurry_apply_pair]
  have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
  have hsum_users :
      (∑ k : Fin K, ((Real.sqrt p : ℂ) * phaseIIPilotFull hK (fun u ↦ a u t) k) *
          (h_d k m + (H k *ᵥ θ t) m)) =
        (Real.sqrt p : ℂ) * ∑ u : Fin (K - 1),
          a u t * (h_d ⟨u.1 + 1, by omega⟩ m +
            ((H ⟨0, hK⟩ * Matrix.diagonal (θ t)) *ᵥ μ u) m) := by
    let e : Fin ((K - 1) + 1) ≃ Fin K := finCongr hK_eq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he0 : e 0 = ⟨0, hK⟩ := Fin.ext rfl
    have hesucc : ∀ u : Fin (K - 1), e u.succ = ⟨u.1 + 1, by omega⟩ := fun u ↦ Fin.ext rfl
    simp only [he0, phaseIIPilotFull_zero, mul_zero, zero_mul, zero_add, hesucc,
      phaseIIPilotFull_succ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hH : H ⟨u.1 + 1, by omega⟩ = H ⟨0, hK⟩ * Matrix.diagonal (μ u) := h_scaled u
    rw [hH, mul_diagonal_mulVec_comm]
    ring
  rw [hsum_users]
  congr 2
  rw [phaseIIMatrix, phaseIIUnknownVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hdiag :
      (∑ m' : Fin M, a u t * (1 : Matrix (Fin M) (Fin M) ℂ) m m' *
          h_d ⟨u.1 + 1, by omega⟩ m') =
        a u t * h_d ⟨u.1 + 1, by omega⟩ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [hm'.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hdiag, mul_add]
  congr 1
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Rank characterization for consistent linear systems $\mathbf{W}\mathbf{x} =
\mathbf{y}$ ($\mathbf{y} \in \mathrm{range}(\mathbf{W})$): a unique solution exists for every
right-hand side in the column space of $\mathbf{W}$ if and only if $d_2 \le d_1$ and
$\mathrm{rank}(\mathbf{W}) = d_2$. -/
theorem existsUnique_mulVec_of_mem_range_iff {d₁ d₂ : ℕ} (W : Matrix (Fin d₁) (Fin d₂) ℂ) :
    (∀ y ∈ Set.range W.mulVec, ∃! x : Fin d₂ → ℂ, W *ᵥ x = y) ↔
      d₂ ≤ d₁ ∧ W.rank = d₂ := by
  constructor
  · intro h
    have hinj : Function.Injective W.mulVec := by
      intro x₁ x₂ hxeq
      obtain ⟨x_u, _, huniq⟩ := h (W *ᵥ x₂) ⟨x₂, rfl⟩
      exact (huniq x₁ hxeq).trans (huniq x₂ rfl).symm
    have hrank : W.rank = d₂ := by
      simpa using (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hinj
    have hle : d₂ ≤ d₁ := by
      simpa [hrank] using W.rank_le_card_height
    exact ⟨hle, hrank⟩
  · rintro ⟨_, hrank⟩ y ⟨x₀, rfl⟩
    have hinj : Function.Injective W.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective W).mp (by simpa using hrank)
    exact ⟨x₀, rfl, fun x hx ↦ hinj hx⟩

/-- Self-image form of the rank characterization: $\mathbf{W}\mathbf{x} =
\mathbf{W}\mathbf{x}_0$ has a unique solution for every $\mathbf{x}_0$ iff $d_2 \le d_1$ and
$\mathrm{rank}(\mathbf{W}) = d_2$. -/
theorem existsUnique_mulVec_eq_self_iff {d₁ d₂ : ℕ} (W : Matrix (Fin d₁) (Fin d₂) ℂ) :
    (∀ x₀ : Fin d₂ → ℂ, ∃! x : Fin d₂ → ℂ, W *ᵥ x = W *ᵥ x₀) ↔
      d₂ ≤ d₁ ∧ W.rank = d₂ := by
  rw [← existsUnique_mulVec_of_mem_range_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Square-system rank characterization: $\mathbf{W}\mathbf{x} = \mathbf{y}$ has a unique solution
for *every* $\mathbf{y} \in \mathbb{C}^{d_1}$ if and only if $d_1 = d_2$ and
$\mathrm{rank}(\mathbf{W}) = d_2$. -/
theorem existsUnique_mulVec_forall_iff {d₁ d₂ : ℕ} (W : Matrix (Fin d₁) (Fin d₂) ℂ) :
    (∀ y : Fin d₁ → ℂ, ∃! x : Fin d₂ → ℂ, W *ᵥ x = y) ↔
      d₁ = d₂ ∧ W.rank = d₂ := by
  constructor
  · intro h
    have hbij : Function.Bijective W.mulVec :=
      ⟨fun x₁ x₂ hxeq ↦ (h (W *ᵥ x₂)).unique hxeq rfl, fun y ↦ (h y).exists⟩
    have hrank : W.rank = d₂ := by
      simpa using (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hbij.injective
    have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective W.mulVecLin hbij)
    simp only [Module.finrank_pi, Fintype.card_fin] at hfin
    exact ⟨hfin.symm, hrank⟩
  · rintro ⟨rfl, hrank⟩
    have hinj : Function.Injective W.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective W).mp (by simpa using hrank)
    have hunit : IsUnit W := Matrix.mulVec_injective_iff_isUnit.mp hinj
    intro y
    refine ⟨W⁻¹ *ᵥ y, ?_, fun x hx ↦ ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hunit),
        Matrix.one_mulVec]
    · dsimp only at hx
      rw [← hx, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det W).mp hunit),
        Matrix.one_mulVec]

/-- Overdetermined counterexample to the literal `∀ y ∈ ℂ^{d₁}` phrasing of Lemma 1: for
$d_1 = 2 > d_2 = 1$ and $\mathbf{W} = [1, 0]^T$, we have $d_2 \le d_1$ and
$\mathrm{rank}(\mathbf{W}) = 1 = d_2$, yet $\mathbf{W}\mathbf{x} = [0, 1]^T$ has no solution. -/
theorem not_forall_existsUnique_mulVec_tall :
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    (1 ≤ 2 ∧ W.rank = 1) ∧ ¬ ∀ y : Fin 2 → ℂ, ∃! x : Fin 1 → ℂ, W *ᵥ x = y := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  have hinj : Function.Injective W.mulVec := by
    intro x₁ x₂ hx
    ext j
    fin_cases j
    have h0 := congrFun hx 0
    simpa [W, Matrix.mulVec, dotProduct] using h0
  have hrank : W.rank = 1 := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hinj
  refine ⟨⟨by omega, hrank⟩, fun h ↦ ?_⟩
  rcases (h ![0, 1]).exists with ⟨x, hx⟩
  have h1 := congrFun hx 1
  simp [Matrix.mulVec, dotProduct] at h1

/-- When $\mathrm{rank}(\mathbf{W}) = d_2$, the Moore–Penrose pseudoinverse recovers `x₀` from
`W *ᵥ x₀`. -/
theorem pinv_mulVec_of_rank_eq {d₁ d₂ : ℕ} {W : Matrix (Fin d₁) (Fin d₂) ℂ}
    (hW : W.rank = d₂) (x₀ : Fin d₂ → ℂ) :
    W.pinv *ᵥ (W *ᵥ x₀) = x₀ := by
  have hinj : Function.Injective W.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective W).mp (by simpa using hW)
  have hpinv : W.pinv * W = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hinj))]
  rw [Matrix.mulVec_mulVec, hpinv, Matrix.one_mulVec]

end PhaseIIGeneral

/-! ### Phase II Case M ≥ N: Orthogonal Pilot Decoupling -/

section CaseA

/-- Phase II pilot sequence matrix $\mathbf{A}^{\mathrm{II}} = [\mathbf{D}_{K-1};
\mathbf{D}_{K-1}]$ in the $M \ge N$ regime, indexed by user `u : Fin (K - 1)`
and time slot `(b, s) : Fin 2 × Fin (K - 1)`. -/
def phaseIIPilotCaseA (K : ℕ) (u : Fin (K - 1)) (bs : Fin 2 × Fin (K - 1)) : ℂ :=
  dftMatrixUnnorm (K - 1) bs.2 u

/-- Unfolding lemma for `phaseIIPilotCaseA`. -/
theorem phaseIIPilotCaseA_def (K : ℕ) (u : Fin (K - 1)) (bs : Fin 2 × Fin (K - 1)) :
    phaseIIPilotCaseA K u bs = dftMatrixUnnorm (K - 1) bs.2 u :=
  rfl

/-- Every Phase II pilot symbol in `phaseIIPilotCaseA` has unit modulus and is valid. -/
theorem isValidPilotSymbol_phaseIIPilotCaseA (K : ℕ) (u : Fin (K - 1))
    (bs : Fin 2 × Fin (K - 1)) :
    IsValidPilotSymbol (phaseIIPilotCaseA K u bs) :=
  isValidPilotSymbol_of_norm_eq_one (norm_dftMatrixUnnorm (K - 1) bs.2 u)

/-- Phase II IRS reflection pattern in the $M \ge N$ regime: $+\mathbf{1}_N$ in
the first $K - 1$ time slots (`b = 0`) and $-\mathbf{1}_N$ in the last $K - 1$ time slots
(`b = 1`). -/
def phaseIIReflectionCaseA (K N : ℕ) (bs : Fin 2 × Fin (K - 1)) : Fin N → ℂ :=
  if bs.1 = 0 then fun _ ↦ 1 else fun _ ↦ -1

/-- Every Phase II reflection pattern in `phaseIIReflectionCaseA` is full-on. -/
theorem isFullOnReflection_phaseIIReflectionCaseA (K N : ℕ) (bs : Fin 2 × Fin (K - 1)) :
    IsFullOnReflection (phaseIIReflectionCaseA K N bs) := by
  intro n
  dsimp only [phaseIIReflectionCaseA]
  split_ifs <;> simp

/-- Block system matrix $\mathbf{V}^{\mathrm{II}} = [\mathbf{H}_1, \mathbf{I}_M;
-\mathbf{H}_1, \mathbf{I}_M] \in \mathbb{C}^{2M \times (N + M)}$. -/
def phaseIIBlockMat {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin 2 × Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.of fun (bm : Fin 2 × Fin M) (j : Fin N ⊕ Fin M) ↦
    match bm.1, j with
    | 0, Sum.inl n => H1 bm.2 n
    | 0, Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) bm.2 m'
    | 1, Sum.inl n => -H1 bm.2 n
    | 1, Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) bm.2 m'

/-- Gram matrix identity $(\mathbf{V}^{\mathrm{II}})^H \mathbf{V}^{\mathrm{II}} =
2\,\mathrm{diag}(\mathbf{H}_1^H \mathbf{H}_1, \mathbf{I}_M)$. -/
theorem phaseIIBlockMat_conjTranspose_mul_self {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    (phaseIIBlockMat H1)ᴴ * phaseIIBlockMat H1 =
      (2 : ℂ) • Matrix.fromBlocks (H1ᴴ * H1) 0 0 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  cases j₁ with
  | inl n₁ =>
    cases j₂ with
    | inl n₂ =>
      simp [phaseIIBlockMat, Matrix.mul_apply, two_mul]
    | inr m₂ =>
      simp [phaseIIBlockMat]
  | inr m₁ =>
    cases j₂ with
    | inl n₂ =>
      simp [phaseIIBlockMat]
    | inr m₂ =>
      simp only [Matrix.conjTranspose_apply, phaseIIBlockMat, Matrix.of_apply, Fin.isValue,
        Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
      rw [Finset.sum_eq_single m₁]
      · simp [two_mul]
      · intro m _ hm
        simp [hm]
      · intro hm
        exact absurd (Finset.mem_univ m₁) hm

/-- When $\mathbf{H}_1$ has linearly independent columns (`Function.Injective H1.mulVec`),
$\mathbf{V}^{\mathrm{II}}$ has full column rank `N + M` (`Function.Injective mulVec`). -/
theorem phaseIIBlockMat_mulVec_injective {M N : ℕ} {H1 : Matrix (Fin M) (Fin N) ℂ}
    (hH1 : Function.Injective H1.mulVec) :
    Function.Injective (phaseIIBlockMat H1).mulVec := by
  change Function.Injective (phaseIIBlockMat H1).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : ∀ m : Fin M, (H1 *ᵥ (x ∘ Sum.inl)) m + x (Sum.inr m) = 0 := by
    intro m
    have hm := congrFun (LinearMap.mem_ker.mp hx) (0, m)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hm
    have hright : (∑ m' : Fin M, (1 : Matrix (Fin M) (Fin M) ℂ) m m' * x (Sum.inr m')) =
        x (Sum.inr m) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [hm'.symm]
      · intro hm'; exact absurd (Finset.mem_univ m) hm'
    simpa [phaseIIBlockMat, Matrix.mulVec, dotProduct, hright] using hm
  have h1 : ∀ m : Fin M, -(H1 *ᵥ (x ∘ Sum.inl)) m + x (Sum.inr m) = 0 := by
    intro m
    have hm := congrFun (LinearMap.mem_ker.mp hx) (1, m)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hm
    have hright : (∑ m' : Fin M, (1 : Matrix (Fin M) (Fin M) ℂ) m m' * x (Sum.inr m')) =
        x (Sum.inr m) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [hm'.symm]
      · intro hm'; exact absurd (Finset.mem_univ m) hm'
    simpa [phaseIIBlockMat, Matrix.mulVec, dotProduct, hright] using hm
  have hinl : x ∘ Sum.inl = 0 := by
    apply hH1
    ext m
    have h0m := h0 m
    have h1m := h1 m
    simp only [Pi.zero_apply, Matrix.mulVec_zero]
    linear_combination (h0m - h1m) / 2
  ext j
  cases j with
  | inl n => exact congrFun hinl n
  | inr m =>
    have h0m := h0 m
    rw [hinl, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h0m
    exact h0m

/-- Auxiliary decoupling matrix $\boldsymbol{\Sigma}_k \in \mathbb{C}^{2M \times 2(K-1)M}$
for non-typical user `u : Fin (K - 1)`. -/
def phaseIIAuxMatrixCaseA (K M : ℕ) (u : Fin (K - 1)) :
    Matrix (Fin 2 × Fin M) ((Fin 2 × Fin (K - 1)) × Fin M) ℂ :=
  Matrix.of fun (bm₁ : Fin 2 × Fin M) (bsm₂ : (Fin 2 × Fin (K - 1)) × Fin M) ↦
    if bm₁.1 = bsm₂.1.1 then
      star (dftMatrixUnnorm (K - 1) bsm₂.1.2 u) *
        (1 : Matrix (Fin M) (Fin M) ℂ) bm₁.2 bsm₂.2
    else 0

/-- Row orthogonality $\boldsymbol{\Sigma}_k \boldsymbol{\Sigma}_k^H = (K - 1)\mathbf{I}_{2M}$
for $K \ge 2$. -/
theorem phaseIIAuxMatrixCaseA_mul_conjTranspose {K : ℕ} (hK : 2 ≤ K) (M : ℕ)
    (u : Fin (K - 1)) :
    phaseIIAuxMatrixCaseA K M u * (phaseIIAuxMatrixCaseA K M u)ᴴ =
      ((K - 1 : ℕ) : ℂ) • 1 := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    have hsum_b :
        (∑ b : Fin 2, ∑ s : Fin (K - 1), ∑ m : Fin M,
            phaseIIAuxMatrixCaseA K M u (b₁, m₁) ((b, s), m) *
              (phaseIIAuxMatrixCaseA K M u)ᴴ ((b, s), m) (b₁, m₂)) =
          ∑ s : Fin (K - 1), ∑ m : Fin M,
            (star (dftMatrixUnnorm (K - 1) s u) * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m) *
              (dftMatrixUnnorm (K - 1) s u * star ((1 : Matrix (Fin M) (Fin M) ℂ) m₂ m)) := by
      rw [Finset.sum_eq_single b₁]
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp [phaseIIAuxMatrixCaseA]
      · intro b _ hne
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        simp [phaseIIAuxMatrixCaseA, hne.symm]
      · intro hm
        exact absurd (Finset.mem_univ b₁) hm
    rw [hsum_b]
    by_cases hm : m₁ = m₂
    · subst hm
      have hsum_m :
          ∀ s : Fin (K - 1),
            (∑ m : Fin M,
              (star (dftMatrixUnnorm (K - 1) s u) * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m) *
                (dftMatrixUnnorm (K - 1) s u * star ((1 : Matrix (Fin M) (Fin M) ℂ) m₁ m))) =
              star (dftMatrixUnnorm (K - 1) s u) * dftMatrixUnnorm (K - 1) s u := by
        intro s
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m _ hne
          rw [Matrix.one_apply_ne (Ne.symm hne)]
          simp
        · intro hm'; exact absurd (Finset.mem_univ m₁) hm'
      simp_rw [hsum_m]
      rw [dftMatrixUnnorm_col_inner]
      simp
    · have hzero :
          (∑ s : Fin (K - 1), ∑ m : Fin M,
            (star (dftMatrixUnnorm (K - 1) s u) * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m) *
              (dftMatrixUnnorm (K - 1) s u * star ((1 : Matrix (Fin M) (Fin M) ℂ) m₂ m))) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm1 : m₁ = m
        · subst hm1
          rw [Matrix.one_apply_ne (Ne.symm hm)]
          simp
        · rw [Matrix.one_apply_ne hm1]
          simp
      rw [hzero]
      simp [hm]
  · have hzero :
        (∑ b : Fin 2, ∑ s : Fin (K - 1), ∑ m : Fin M,
          phaseIIAuxMatrixCaseA K M u (b₁, m₁) ((b, s), m) *
            (phaseIIAuxMatrixCaseA K M u)ᴴ ((b, s), m) (b₂, m₂)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun m _ ↦ ?_
      dsimp only [phaseIIAuxMatrixCaseA]
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hb1 : b₁ = b
      · subst hb1
        simp [Ne.symm hb]
      · simp [hb1]
    rw [hzero]
    simp [hb]

/-- Stacked Phase II system matrix $\mathbf{W}^{\mathrm{II}}$ specialized to Case $M \ge N$. -/
def phaseIIMatrixCaseA {M N : ℕ} (K : ℕ) (H1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix ((Fin 2 × Fin (K - 1)) × Fin M)
      ((Fin (K - 1) × Fin N) ⊕ (Fin (K - 1) × Fin M)) ℂ :=
  phaseIIMatrix H1 (phaseIIPilotCaseA K) (phaseIIReflectionCaseA K N)

/-- Auxiliary projection identity: left-multiplying
$\mathbf{W}^{\mathrm{II}}\mathbf{x}^{\mathrm{II}}$ by $\boldsymbol{\Sigma}_k$ decouples the
multiuser system into $(K - 1)\mathbf{V}^{\mathrm{II}}[\boldsymbol{\mu}_k; \mathbf{h}_{d,k}]$. -/
theorem phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA {K M N : ℕ} (hK : 2 ≤ K)
    (H1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin (K - 1) → Fin M → ℂ) (u : Fin (K - 1)) :
    phaseIIAuxMatrixCaseA K M u *ᵥ
        (phaseIIMatrixCaseA K H1 *ᵥ phaseIIUnknownVec μ h_d) =
      ((K - 1 : ℕ) : ℂ) • (phaseIIBlockMat H1 *ᵥ Sum.elim (μ u) (h_d u)) := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  ext ⟨b, m⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum_b :
      (∑ b' : Fin 2, ∑ s : Fin (K - 1), ∑ m' : Fin M,
          phaseIIAuxMatrixCaseA K M u (b, m) ((b', s), m') *
            (phaseIIMatrixCaseA K H1 *ᵥ phaseIIUnknownVec μ h_d) ((b', s), m')) =
        ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) *
          (phaseIIMatrixCaseA K H1 *ᵥ phaseIIUnknownVec μ h_d) ((b, s), m) := by
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp [phaseIIAuxMatrixCaseA]
      · intro m' _ hm'
        simp [phaseIIAuxMatrixCaseA, hm'.symm]
      · intro hm'; exact absurd (Finset.mem_univ m) hm'
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
      simp [phaseIIAuxMatrixCaseA, hb'.symm]
    · intro hb'
      exact absurd (Finset.mem_univ b) hb'
  rw [hsum_b]
  have hentry :
      ∀ s : Fin (K - 1),
        (phaseIIMatrixCaseA K H1 *ᵥ phaseIIUnknownVec μ h_d) ((b, s), m) =
          ∑ u' : Fin (K - 1), dftMatrixUnnorm (K - 1) s u' *
            (phaseIIBlockMat H1 *ᵥ Sum.elim (μ u') (h_d u')) (b, m) := by
    intro s
    rw [phaseIIMatrixCaseA, phaseIIMatrix, phaseIIUnknownVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, add_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair,
      phaseIIPilotCaseA_def]
    have hdiag_m :
        (∑ m' : Fin M, dftMatrixUnnorm (K - 1) s u' *
            (1 : Matrix (Fin M) (Fin M) ℂ) m m' * h_d u' m') =
          dftMatrixUnnorm (K - 1) s u' * h_d u' m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [hm'.symm]
      · intro hm'; exact absurd (Finset.mem_univ m) hm'
    have hdiag_n :
        (∑ n : Fin N, dftMatrixUnnorm (K - 1) s u' *
            (H1 * Matrix.diagonal (phaseIIReflectionCaseA K N (b, s))) m n * μ u' n) =
          dftMatrixUnnorm (K - 1) s u' *
            ∑ n : Fin N, (if b = 0 then H1 m n else -H1 m n) * μ u' n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [phaseIIReflectionCaseA]
      split_ifs <;> simp [Matrix.mul_diagonal, mul_assoc]
    rw [hdiag_m, hdiag_n, ← mul_add]
    congr 1
    have hrhs :
        (phaseIIBlockMat H1 *ᵥ Sum.elim (μ u') (h_d u')) (b, m) =
          h_d u' m + ∑ n : Fin N, (if b = 0 then H1 m n else -H1 m n) * μ u' n := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
      congr 1
      · rw [Finset.sum_eq_single m]
        · fin_cases b <;> simp [phaseIIBlockMat]
        · intro m' _ hm'
          fin_cases b <;> simp [phaseIIBlockMat, hm'.symm]
        · intro hm'; exact absurd (Finset.mem_univ m) hm'
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        fin_cases b <;> simp [phaseIIBlockMat]
    exact hrhs.symm
  simp_rw [hentry]
  have hswap :
      (∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) *
          ∑ u' : Fin (K - 1), dftMatrixUnnorm (K - 1) s u' *
            (phaseIIBlockMat H1 *ᵥ Sum.elim (μ u') (h_d u')) (b, m)) =
        ∑ u' : Fin (K - 1),
          (∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) * dftMatrixUnnorm (K - 1) s u') *
            (phaseIIBlockMat H1 *ᵥ Sum.elim (μ u') (h_d u')) (b, m) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [dftMatrixUnnorm_col_inner]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu'.symm]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- In the $M \ge N$ regime with $K \ge 2$ and $\mathbf{H}_1$ having full column rank, the full
Phase II system matrix $\mathbf{W}^{\mathrm{II}}$ has full column rank $(K - 1)(N + M)$. -/
theorem phaseIIMatrixCaseA_rank {K M N : ℕ} (hK : 2 ≤ K) {H1 : Matrix (Fin M) (Fin N) ℂ}
    (hH1 : Function.Injective H1.mulVec) :
    (phaseIIMatrixCaseA K H1).rank = (K - 1) * (N + M) := by
  have hK_ne : ((K - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : Function.Injective (phaseIIMatrixCaseA K H1).mulVec := by
    change Function.Injective (phaseIIMatrixCaseA K H1).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx' : phaseIIMatrixCaseA K H1 *ᵥ x = 0 := by
      simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx
    let μ : Fin (K - 1) → Fin N → ℂ := fun u n ↦ x (Sum.inl (u, n))
    let h_d : Fin (K - 1) → Fin M → ℂ := fun u m ↦ x (Sum.inr (u, m))
    have hx_eq : x = phaseIIUnknownVec μ h_d := by
      ext j
      rcases j with ⟨u, n⟩ | ⟨u, m⟩ <;> rfl
    rw [hx_eq] at hx' ⊢
    have hV := phaseIIBlockMat_mulVec_injective hH1
    ext j
    rcases j with ⟨u, n⟩ | ⟨u, m⟩
    · have hu := phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA hK H1 μ h_d u
      rw [hx', Matrix.mulVec_zero, eq_comm, smul_eq_zero] at hu
      have h0 : phaseIIBlockMat H1 *ᵥ Sum.elim (μ u) (h_d u) = 0 := hu.resolve_left hK_ne
      have hsum0 : Sum.elim (μ u) (h_d u) = 0 := by
        apply hV
        simpa using h0
      exact congrFun hsum0 (Sum.inl n)
    · have hu := phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA hK H1 μ h_d u
      rw [hx', Matrix.mulVec_zero, eq_comm, smul_eq_zero] at hu
      have h0 : phaseIIBlockMat H1 *ᵥ Sum.elim (μ u) (h_d u) = 0 := hu.resolve_left hK_ne
      have hsum0 : Sum.elim (μ u) (h_d u) = 0 := by
        apply hV
        simpa using h0
      exact congrFun hsum0 (Sum.inr m)
  have hcard := (Matrix.rank_eq_card_iff_mulVec_injective (phaseIIMatrixCaseA K H1)).mpr hinj
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_add] using hcard

/-- Phase II least-squares estimator in the $M \ge N$ regime:
$[\hat{\boldsymbol{\mu}}_k; \hat{\mathbf{h}}_{d,k}] =
\frac{1}{\sqrt{p}(K-1)} (\hat{\mathbf{V}}^{\mathrm{II}})^\dagger \boldsymbol{\Sigma}_k
\mathbf{y}^{\mathrm{II}}$. -/
def phaseIIEstimatorCaseA {M N : ℕ} (K : ℕ) (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (y_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ) (u : Fin (K - 1)) :
    (Fin N ⊕ Fin M) → ℂ :=
  (((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹) •
    ((phaseIIBlockMat H1_hat).pinv *ᵥ (phaseIIAuxMatrixCaseA K M u *ᵥ y_II))

/-- Error matrix $\Delta\mathbf{S} = [\Delta\mathbf{H}_1; -\Delta\mathbf{H}_1] \in
\mathbb{C}^{2M \times N}$. -/
def phaseIIErrorMatCaseA {M N : ℕ} (ΔH1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin 2 × Fin M) (Fin N) ℂ :=
  Matrix.of fun (bm : Fin 2 × Fin M) (n : Fin N) ↦
    if bm.1 = 0 then ΔH1 bm.2 n else -ΔH1 bm.2 n

/-- Signal-plus-error decomposition of `phaseIIEstimatorCaseA` when
$\mathbf{H}_1 = \hat{\mathbf{H}}_1 + \Delta\mathbf{H}_1$. -/
theorem phaseIIEstimatorCaseA_eq_add_error {K M N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1_hat : Function.Injective H1_hat.mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin (K - 1) → Fin M → ℂ)
    (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ) (u : Fin (K - 1)) :
    let y_II := (Real.sqrt p : ℂ) •
      (phaseIIMatrixCaseA K (H1_hat + ΔH1) *ᵥ phaseIIUnknownVec μ h_d) + n_II
    phaseIIEstimatorCaseA K p H1_hat y_II u =
      Sum.elim (μ u) (h_d u) +
        (phaseIIBlockMat H1_hat).pinv *ᵥ (phaseIIErrorMatCaseA ΔH1 *ᵥ μ u) +
        (((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹) •
          ((phaseIIBlockMat H1_hat).pinv *ᵥ (phaseIIAuxMatrixCaseA K M u *ᵥ n_II)) := by
  dsimp only
  have hp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hK_ne : ((K - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV_inj := phaseIIBlockMat_mulVec_injective hH1_hat
  have hV_pinv : (phaseIIBlockMat H1_hat).pinv * phaseIIBlockMat H1_hat = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hV_inj, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hV_inj))]
  have hsplit :
      phaseIIBlockMat (H1_hat + ΔH1) *ᵥ Sum.elim (μ u) (h_d u) =
        phaseIIBlockMat H1_hat *ᵥ Sum.elim (μ u) (h_d u) +
          phaseIIErrorMatCaseA ΔH1 *ᵥ μ u := by
    ext ⟨b, m⟩
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
    fin_cases b
    · simp only [Fin.zero_eta, phaseIIBlockMat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.add_apply, add_mul, Finset.sum_add_distrib, phaseIIErrorMatCaseA, ↓reduceIte]
      ring
    · simp only [Fin.mk_one, phaseIIBlockMat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.add_apply, neg_add, add_mul, Finset.sum_add_distrib, phaseIIErrorMatCaseA,
        one_ne_zero, ↓reduceIte]
      ring
  rw [phaseIIEstimatorCaseA, Matrix.mulVec_add, Matrix.mulVec_smul,
    phaseIIAuxMatrixCaseA_mulVec_phaseIIMatrixCaseA hK (H1_hat + ΔH1) μ h_d u,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hsplit, Matrix.mulVec_add,
    smul_add, smul_smul, smul_smul]
  have hcoef :
      ((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹ * (Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ) =
        1 := by
    field_simp [hp_ne, hK_ne]
  rw [hcoef, one_smul, Matrix.mulVec_mulVec, hV_pinv, Matrix.one_mulVec]

/-- In the noiseless case (`ΔH1 = 0`, `n_II = 0`), `phaseIIEstimatorCaseA` recovers `μ u` and
`h_d u` exactly for every non-typical user `u : Fin (K - 1)`. -/
theorem phaseIIEstimatorCaseA_noiseless {K M N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    {H1 : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1.mulVec)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin (K - 1) → Fin M → ℂ) (u : Fin (K - 1)) :
    phaseIIEstimatorCaseA K p H1
        ((Real.sqrt p : ℂ) • (phaseIIMatrixCaseA K H1 *ᵥ phaseIIUnknownVec μ h_d)) u =
      Sum.elim (μ u) (h_d u) := by
  have h := phaseIIEstimatorCaseA_eq_add_error hK hp hH1 0 μ h_d 0 u
  dsimp only at h
  have hΔ : phaseIIErrorMatCaseA (0 : Matrix (Fin M) (Fin N) ℂ) = 0 := by
    ext ⟨b, m⟩ n
    simp [phaseIIErrorMatCaseA]
  simpa [hΔ] using h

end CaseA

end Papers.arxiv_2101_03314
