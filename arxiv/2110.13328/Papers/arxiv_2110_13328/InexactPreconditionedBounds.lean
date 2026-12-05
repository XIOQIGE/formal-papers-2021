module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13328.UnpreconditionedBounds
public import Papers.arxiv_2110_13328.PreconditionedInertia

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Inexact Block-Diagonal Preconditioner Eigenvalue Bounds

Eigenvalue bounds for `approxPrecondM` (`M̃ = diag(Ã, S̃₁, S̃₂)`) and `approxSplitPrecondK`
(`M̃^{-1/2} * K * M̃^{-1/2}`) (`arXiv:2110.13328`, Sec. 4): `etaD`, `etaE`, `lem_blockBounds`,
`thm_inexact_precon_bounds`, and `cor_inexact_precon_bounds_{d0,e0,de0}`. Formalization note:
`bg22_tech_report.tex:992` (`\label{cor:inexact_precon_bounds_de0}`, `D = 0, E ≠ 0`) omits
tildes on `\mathcal{M}^{-1/2}\mathcal{K}\mathcal{M}^{-1/2}`; context fixes `approxPrecondM`.
-/

public section

open Matrix Polynomial
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2110_13328

/-! ### 1. Normalized Inexact Preconditioner, `etaD`, `etaE`, and Spectral Bridges -/

/-- `spectrum ℝ (M⁻¹ * N) = spectrum ℝ (M^{-1/2} * N * M^{-1/2})` for SPD `M`. -/
theorem spectrum_inv_mul_eq_invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (N : Matrix ι ι ℝ) :
    spectrum ℝ (M⁻¹ * N) = spectrum ℝ (hM.invSqrt * N * hM.invSqrt) := by
  ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_mul_comm _ hM.invSqrt, ← Matrix.mul_assoc, hM.invSqrt_mul_invSqrt]

section InexactSetup

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
  {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} {Atilde : Matrix ι₁ ι₁ ℝ}
  {S1tilde : Matrix ι₂ ι₂ ℝ} {S2tilde : Matrix ι₃ ι₃ ℝ}

/-- Approximate split-preconditioned matrix `M̃^{-1/2} * K * M̃^{-1/2}` (`\eqref{eqn:ptildek}`). -/
noncomputable def approxSplitPrecondK (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) (D : Matrix ι₂ ι₂ ℝ) (E : Matrix ι₃ ι₃ ℝ) {Atilde : Matrix ι₁ ι₁ ℝ}
    {S1tilde : Matrix ι₂ ι₂ ℝ} {S2tilde : Matrix ι₃ ι₃ ℝ} (hAtilde : Atilde.PosDef)
    (hS₁tilde : S1tilde.PosDef) (hS₂tilde : S2tilde.PosDef) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).invSqrt * saddleK A B C D E *
    (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).invSqrt

/-- Definitional unfolding of `approxSplitPrecondK`. -/
theorem approxSplitPrecondK_def (hAtilde : Atilde.PosDef) (hS₁tilde : S1tilde.PosDef)
    (hS₂tilde : S2tilde.PosDef) : approxSplitPrecondK A B C D E hAtilde hS₁tilde hS₂tilde =
      (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).invSqrt * saddleK A B C D E *
        (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).invSqrt := by rfl

/-- The inverse square root of `approxPrecondM` is `diag(Ã^{-1/2}, S̃₁^{-1/2}, S̃₂^{-1/2})`. -/
theorem approxPrecondM_invSqrt (hAtilde : Atilde.PosDef) (hS₁tilde : S1tilde.PosDef)
    (hS₂tilde : S2tilde.PosDef) : (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).invSqrt =
      fromBlocks3 hAtilde.invSqrt 0 0 0 hS₁tilde.invSqrt 0 0 0 hS₂tilde.invSqrt := by
  have hsqrt : CFC.sqrt (approxPrecondM Atilde S1tilde S2tilde) =
      fromBlocks3 (CFC.sqrt Atilde) 0 0 0 (CFC.sqrt S1tilde) 0 0 0 (CFC.sqrt S2tilde) := by
    rw [CFC.sqrt_eq_iff _ _ (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde).posSemidef.nonneg
      (by rw [fromBlocks3_def, fromRows_zero, fromCols_zero, Matrix.nonneg_iff_posSemidef,
            PosSemidef.fromBlocks_diagonal_iff, PosSemidef.fromBlocks_diagonal_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)),
      approxPrecondM_def, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self _ hAtilde.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hS₁tilde.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hS₂tilde.posSemidef.nonneg]
  rw [PosDef.invSqrt_def, hsqrt, fromBlocks3_diagonal_inv
    (hAtilde.isStrictlyPositive.isUnit_cfcSqrt _) (hS₁tilde.isStrictlyPositive.isUnit_cfcSqrt _)
    (hS₂tilde.isStrictlyPositive.isUnit_cfcSqrt _), ← hAtilde.invSqrt_def,
    ← hS₁tilde.invSqrt_def, ← hS₂tilde.invSqrt_def]

/-- Explicit `3 × 3` block form of `approxSplitPrecondK` (`\eqref{eqn:ptildek}`). -/
theorem approxSplitPrecondK_eq_fromBlocks3 (hAtilde : Atilde.PosDef) (hS₁tilde : S1tilde.PosDef)
    (hS₂tilde : S2tilde.PosDef) : approxSplitPrecondK A B C D E hAtilde hS₁tilde hS₂tilde =
      fromBlocks3 (hAtilde.invSqrt * A * hAtilde.invSqrt)
        (hS₁tilde.invSqrt * B * hAtilde.invSqrt)ᵀ 0 (hS₁tilde.invSqrt * B * hAtilde.invSqrt)
        (-(hS₁tilde.invSqrt * D * hS₁tilde.invSqrt)) (hS₂tilde.invSqrt * C * hS₁tilde.invSqrt)ᵀ
        0 (hS₂tilde.invSqrt * C * hS₁tilde.invSqrt) (hS₂tilde.invSqrt * E * hS₂tilde.invSqrt) := by
  rw [approxSplitPrecondK_def, approxPrecondM_invSqrt hAtilde hS₁tilde hS₂tilde, saddleK_def,
    fromBlocks3_mul, fromBlocks3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, neg_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, transpose_mul, hAtilde.isSymm_invSqrt.eq, hS₁tilde.isSymm_invSqrt.eq,
    hS₂tilde.isSymm_invSqrt.eq, Matrix.mul_assoc]

/-- `M̃⁻¹ * K` and `approxSplitPrecondK` have the same real spectrum. -/
theorem spectrum_inv_approxPrecondM_mul_saddleK (hAtilde : Atilde.PosDef)
    (hS₁tilde : S1tilde.PosDef) (hS₂tilde : S2tilde.PosDef) :
    spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK A B C D E) =
      spectrum ℝ (approxSplitPrecondK A B C D E hAtilde hS₁tilde hS₂tilde) :=
  spectrum_inv_mul_eq_invSqrt (posDef_approxPrecondM hAtilde hS₁tilde hS₂tilde) _

end InexactSetup

section EtaParameters

private lemma invSqrt_psd_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) : (hM.invSqrt * N * hM.invSqrt).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hM.isSymm_invSqrt.eq] using
    hN.mul_mul_conjTranspose_same hM.invSqrt

private lemma psd_symm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : M.IsSymm :=
  isHermitian_iff_isSymm.mp hM.isHermitian

private lemma isGreatest_spectrum_maxEig_invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.IsSymm) :
    IsGreatest (spectrum ℝ (M⁻¹ * N)) (maxEig (hM.isSymm_invSqrt_mul_mul_invSqrt hN)) := by
  have hS := isHermitian_iff_isSymm.mpr (hM.isSymm_invSqrt_mul_mul_invSqrt hN)
  rw [spectrum_inv_mul_eq_invSqrt hM N, hS.spectrum_real_eq_range_eigenvalues, maxEig_def]
  exact hS.isGreatest_range_eigenvalues_maxEigenvalue

private lemma maxEig_invSqrt_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosSemidef) :
    0 ≤ maxEig (hM.isSymm_invSqrt_mul_mul_invSqrt (psd_symm hN)) :=
  (minEig_nonneg_of_posSemidef (invSqrt_psd_conj hM hN)).trans (minEig_le_maxEig _)

private lemma maxEig_invSqrt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (h0 : (0 : Matrix ι ι ℝ).IsSymm := isSymm_zero) :
    maxEig (hM.isSymm_invSqrt_mul_mul_invSqrt h0) = 0 :=
  (by congr 1; simp : maxEig _ = maxEig isSymm_zero).trans maxEig_zero

section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}

/-- Spectral ratio `η_D`: maximal eigenvalue of `(B * A⁻¹ * Bᵀ)⁻¹ * D` via symmetrization. -/
noncomputable def etaD (hA : A.PosDef) (hB : B.HasFullRowRank) (hD : D.PosSemidef) : ℝ :=
  maxEig ((hB.posDef_mul_inv_mul_transpose hA).isSymm_invSqrt_mul_mul_invSqrt
    (isHermitian_iff_isSymm.mp hD.isHermitian))

/-- Definitional unfolding of `etaD`. -/
theorem etaD_def (hA : A.PosDef) (hB : B.HasFullRowRank) (hD : D.PosSemidef) :
    etaD hA hB hD = maxEig ((hB.posDef_mul_inv_mul_transpose hA).isSymm_invSqrt_mul_mul_invSqrt
      (isHermitian_iff_isSymm.mp hD.isHermitian)) := by rfl

/-- `etaD` is the greatest eigenvalue of `(B * A⁻¹ * Bᵀ)⁻¹ * D`. -/
theorem isGreatest_spectrum_etaD (hA : A.PosDef) (hB : B.HasFullRowRank) (hD : D.PosSemidef) :
    IsGreatest (spectrum ℝ ((B * A⁻¹ * Bᵀ)⁻¹ * D)) (etaD hA hB hD) :=
  isGreatest_spectrum_maxEig_invSqrt _ (psd_symm hD)

/-- `0 ≤ etaD` whenever `D` is positive semidefinite. -/
theorem etaD_nonneg (hA : A.PosDef) (hB : B.HasFullRowRank) (hD : D.PosSemidef) :
    0 ≤ etaD hA hB hD := maxEig_invSqrt_mul_nonneg _ hD

/-- When `D = 0`, `etaD = 0`. -/
@[simp] theorem etaD_zero_of_D_zero (hA : A.PosDef) (hB : B.HasFullRowRank) :
    etaD hA hB (PosSemidef.zero : (0 : Matrix ι₂ ι₂ ℝ).PosSemidef) = 0 := maxEig_invSqrt_zero _
end

section
variable {ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
  {S₁ : Matrix ι₂ ι₂ ℝ} {C : Matrix ι₃ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}

/-- Spectral ratio `η_E`: maximal eigenvalue of `(C * S₁⁻¹ * Cᵀ)⁻¹ * E` via symmetrization. -/
noncomputable def etaE (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) (hE : E.PosSemidef) : ℝ :=
  maxEig ((hC.posDef_mul_inv_mul_transpose hS₁).isSymm_invSqrt_mul_mul_invSqrt
    (isHermitian_iff_isSymm.mp hE.isHermitian))

/-- Definitional unfolding of `etaE`. -/
theorem etaE_def (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) (hE : E.PosSemidef) :
    etaE hS₁ hC hE = maxEig ((hC.posDef_mul_inv_mul_transpose hS₁).isSymm_invSqrt_mul_mul_invSqrt
      (isHermitian_iff_isSymm.mp hE.isHermitian)) := by rfl

/-- `etaE` is the greatest eigenvalue of `(C * S₁⁻¹ * Cᵀ)⁻¹ * E`. -/
theorem isGreatest_spectrum_etaE (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) (hE : E.PosSemidef) :
    IsGreatest (spectrum ℝ ((C * S₁⁻¹ * Cᵀ)⁻¹ * E)) (etaE hS₁ hC hE) :=
  isGreatest_spectrum_maxEig_invSqrt _ (psd_symm hE)

/-- `0 ≤ etaE` whenever `E` is positive semidefinite. -/
theorem etaE_nonneg (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) (hE : E.PosSemidef) :
    0 ≤ etaE hS₁ hC hE := maxEig_invSqrt_mul_nonneg _ hE

/-- When `E = 0`, `etaE = 0`. -/
@[simp] theorem etaE_zero_of_E_zero (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) :
    etaE hS₁ hC (PosSemidef.zero : (0 : Matrix ι₃ ι₃ ℝ).PosSemidef) = 0 := maxEig_invSqrt_zero _
end

/-- Spectra of `(B * A⁻¹ * Bᵀ)⁻¹ * D` and `(C * S₁⁻¹ * Cᵀ)⁻¹ * E` equal their symmetrizations. -/
theorem spectrum_inv_schur_mul_eq {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] {A : Matrix ι₁ ι₁ ℝ}
    {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let hM₁ := hB.posDef_mul_inv_mul_transpose hA
    let hM₂ := hC.posDef_mul_inv_mul_transpose (posDef_schur1_of_hasFullRowRank hA hD hB)
    spectrum ℝ ((B * A⁻¹ * Bᵀ)⁻¹ * D) = spectrum ℝ (hM₁.invSqrt * D * hM₁.invSqrt) ∧
      spectrum ℝ ((C * (schur1 A B D)⁻¹ * Cᵀ)⁻¹ * E) =
        spectrum ℝ (hM₂.invSqrt * E * hM₂.invSqrt) :=
  ⟨spectrum_inv_mul_eq_invSqrt _ D, spectrum_inv_mul_eq_invSqrt _ E⟩

end EtaParameters

/-! ### 2. Loewner Order Equivalences and Lemma 3 (`\label{lem:blockBounds}`) -/

section LoewnerAndBlockBounds

section
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
  {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} {Atilde : Matrix ι₁ ι₁ ℝ}
  {S1tilde : Matrix ι₂ ι₂ ℝ} {S2tilde : Matrix ι₃ ι₃ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}

/-- Extract `Atilde.PosDef` from `HasSpectralEquiv`. -/
theorem hasSpectralEquiv_posDef_atilde
    (h : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) : Atilde.PosDef :=
  ((hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.1

/-- Extract `S1tilde.PosDef` from `HasSpectralEquiv`. -/
theorem hasSpectralEquiv_posDef_s1tilde
    (h : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) : S1tilde.PosDef :=
  ((hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.1

/-- Extract `S2tilde.PosDef` from `HasSpectralEquiv`. -/
theorem hasSpectralEquiv_posDef_s2tilde
    (h : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) : S2tilde.PosDef :=
  ((hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.1
end

private lemma loewner_conj_le {m n : Type*} [Fintype m] [Finite n] {M N : Matrix m m ℝ}
    (hMN : M ≤ N) (P : Matrix m n ℝ) : Pᵀ * M * P ≤ Pᵀ * N * P := by
  have := Fintype.ofFinite n; rw [Matrix.le_iff] at hMN ⊢
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] using
    hMN.conjTranspose_mul_mul_same P

private lemma posDef_smul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_left_inv; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul, nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]

private lemma loewner_conj_cfcSqrt_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {M A B : Matrix n n ℝ} (hM : M.PosDef)
    (h1 : hM.invSqrt * A * hM.invSqrt ≤ hM.invSqrt * B * hM.invSqrt) : A ≤ B := by
  have hs : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have h2 := loewner_conj_le h1 (CFC.sqrt M)
  simp only [hs, Matrix.mul_assoc, hM.invSqrt_mul_sqrt, Matrix.mul_one] at h2
  simpa only [← Matrix.mul_assoc, hM.sqrt_mul_invSqrt, Matrix.one_mul] using h2

private lemma loewner_invSqrt_conj_le_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M A : Matrix n n ℝ} (hM : M.PosDef) {c : ℝ} (h : A ≤ c • M) :
    hM.invSqrt * A * hM.invSqrt ≤ c • (1 : Matrix n n ℝ) := by
  simpa only [hM.isSymm_invSqrt.eq, Matrix.mul_smul, Matrix.smul_mul,
    hM.invSqrt_mul_self_mul_invSqrt] using loewner_conj_le h hM.invSqrt

private lemma loewner_of_quad_le {n : Type*} [Fintype n] {M N : Matrix n n ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (h : ∀ x : n → ℝ, x ⬝ᵥ M *ᵥ x ≤ x ⬝ᵥ N *ᵥ x) : M ≤ N := by
  rw [Matrix.le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
    (by rw [Matrix.IsSymm, transpose_sub, hM.eq, hN.eq])) fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub]; linarith [h x]

private lemma ofLp_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma maxEig_le_of_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {β : ℝ} (h : S ≤ β • (1 : Matrix ι ι ℝ)) :
    maxEig hS ≤ β := by
  have hSh := isHermitian_iff_isSymm.mpr hS
  obtain ⟨i, hi⟩ := hSh.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hv1 : (⇑(hSh.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ ⇑(hSh.eigenvectorBasis i) = 1 := by
    simpa [hSh.eigenvectorBasis.orthonormal.1 i] using
      ofLp_dotProduct_self_eq_norm_sq (hSh.eigenvectorBasis i)
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (hSh.eigenvectorBasis i)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hv1, mul_one, hSh.mulVec_eigenvectorBasis i, hi] at hq
  rw [← maxEig_def hS] at hq; linarith

private lemma loewner_invSqrt_le_smul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.IsSymm) {β : ℝ}
    (h : maxEig (hM.isSymm_invSqrt_mul_mul_invSqrt hN) ≤ β) : N ≤ β • M := by
  have hS := hM.isSymm_invSqrt_mul_mul_invSqrt hN; refine loewner_conj_cfcSqrt_invSqrt hM ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM.invSqrt_mul_self_mul_invSqrt]
  refine loewner_of_quad_le hS (isSymm_one.smul β) fun x ↦ ?_
  simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
    (dotProduct_le_maxEig_mul hS x).trans
      (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _ : 0 ≤ x ⬝ᵥ x))

/-- From `spectrum ℝ (M⁻¹ * N) ⊆ Set.Icc α β` with `M.PosDef` and `N.IsSymm`, deduce both
eigenvalue bounds on `M^{-1/2} * N * M^{-1/2}` and `α • M ≤ N ≤ β • M`. -/
theorem loewner_bounds_of_spectrum_inv_mul {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M N : Matrix n n ℝ} (hM : M.PosDef) (hN : N.IsSymm) {α β : ℝ}
    (hspec : spectrum ℝ (M⁻¹ * N) ⊆ Set.Icc α β) :
    let S := hM.invSqrt * N * hM.invSqrt; let hS := hM.isSymm_invSqrt_mul_mul_invSqrt hN
    spectrum ℝ S ⊆ Set.Icc α β ∧ α ≤ minEig hS ∧ maxEig hS ≤ β ∧ α • M ≤ N ∧ N ≤ β • M := by
  intro S hS; have hSh := isHermitian_iff_isSymm.mpr hS
  have hspecS : spectrum ℝ S ⊆ Set.Icc α β := spectrum_inv_mul_eq_invSqrt hM N ▸ hspec
  have hmin : α ≤ minEig hS := (hspecS (hSh.spectrum_real_eq_range_eigenvalues ▸
    ((minEig_def hS).symm ▸ hSh.isLeast_range_eigenvalues_minEigenvalue.1))).1
  have hmax : maxEig hS ≤ β := (hspecS (hSh.spectrum_real_eq_range_eigenvalues ▸
    ((maxEig_def hS).symm ▸ hSh.isGreatest_range_eigenvalues_maxEigenvalue.1))).2
  refine ⟨hspecS, hmin, hmax, loewner_conj_cfcSqrt_invSqrt hM ?_,
    loewner_invSqrt_le_smul hM hN hmax⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, hM.invSqrt_mul_self_mul_invSqrt]
  refine loewner_of_quad_le (isSymm_one.smul α) hS fun x ↦ ?_
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hmin (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans
    (minEig_mul_dotProduct_le hS x)

/-- From `α • M ≤ N ≤ β • M` with `M.PosDef` and `0 < α, 0 < β`, `Matrix.PosDef.inv_le_inv`
yields `α • N⁻¹ ≤ M⁻¹ ≤ β • N⁻¹`. -/
theorem loewner_inv_bounds_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (hM : M.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlo : α • M ≤ N) (hhi : N ≤ β • M) : α • N⁻¹ ≤ M⁻¹ ∧ M⁻¹ ≤ β • N⁻¹ := by
  have hN : N.PosDef := by
    simpa only [add_sub_cancel] using (hM.smul hα).add_posSemidef (Matrix.le_iff.mp hlo)
  have hinv_lo := (hM.smul hα).inv_le_inv hlo; have hinv_hi := hN.inv_le_inv hhi
  rw [posDef_smul_inv hM hα.ne'] at hinv_lo; rw [posDef_smul_inv hM hβ.ne'] at hinv_hi
  refine ⟨?_, ?_⟩ <;> [simpa only [smul_smul, mul_inv_cancel₀ hα.ne', one_smul] using
    smul_le_smul_of_nonneg_left hinv_lo hα.le; simpa only [smul_smul, mul_inv_cancel₀ hβ.ne',
    one_smul] using smul_le_smul_of_nonneg_left hinv_hi hβ.le]

/-- Loewner bound `D ≤ η_D • (B * A⁻¹ * Bᵀ)`. -/
theorem le_etaD_smul_schurComplement1 {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (hD : D.PosSemidef) :
    D ≤ etaD hA hB hD • (B * A⁻¹ * Bᵀ) :=
  loewner_invSqrt_le_smul (hB.posDef_mul_inv_mul_transpose hA) (psd_symm hD) le_rfl

/-- Loewner bound `E ≤ η_E • (C * S₁⁻¹ * Cᵀ)`. -/
theorem le_etaE_smul_schurComplement2 {ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]
    [DecidableEq ι₃] [Nonempty ι₃] {S₁ : Matrix ι₂ ι₂ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {E : Matrix ι₃ ι₃ ℝ} (hS₁ : S₁.PosDef) (hC : C.HasFullRowRank) (hE : E.PosSemidef) :
    E ≤ etaE hS₁ hC hE • (C * S₁⁻¹ * Cᵀ) :=
  loewner_invSqrt_le_smul (hC.posDef_mul_inv_mul_transpose hS₁) (psd_symm hE) le_rfl

private lemma inner_transpose_toEuclideanLin_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ⟪Mᵀ.toEuclideanLin y, Mᵀ.toEuclideanLin y⟫_ℝ = y.ofLp ⬝ᵥ (M * Mᵀ) *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]; simp only [toLpLin_apply]

private lemma minSing_ge_sqrt_of_smul_one_le {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] {M : Matrix m n ℝ} {c : ℝ}
    (hle : c • (1 : Matrix m m ℝ) ≤ M * Mᵀ) : Real.sqrt c ≤ minSing M := by
  let T := M.toEuclideanLin; have hTs := T.isSymmetric_self_comp_adjoint
  let j : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u := hTs.eigenvectorBasis finrank_euclideanSpace j
  have hu1 : ‖u‖ = 1 := (hTs.eigenvectorBasis finrank_euclideanSpace).norm_eq_one j
  have hinner : u.ofLp ⬝ᵥ (M * Mᵀ) *ᵥ u.ofLp = minSing M ^ 2 := by
    rw [← inner_transpose_toEuclideanLin_self, ← conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply, hTs.apply_eigenvectorBasis finrank_euclideanSpace j,
      RCLike.ofReal_real_eq_id, id_eq, inner_smul_right, real_inner_self_eq_norm_sq, hu1,
      one_pow, mul_one, minSing_def, singularValue_def,
      ← LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint T finrank_euclideanSpace j.2]
  have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u.ofLp
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hinner, ofLp_dotProduct_self_eq_norm_sq, hu1, one_pow, mul_one, sub_nonneg] at hq
  exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (minSing_nonneg M))

private lemma maxSing_le_sqrt_of_le_smul_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix m n ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hle : M * Mᵀ ≤ d • (1 : Matrix m m ℝ)) : maxSing M ≤ Real.sqrt d := by
  rw [maxSing_def, ← singularValue_transpose M, singularValue_zero_eq_spectralNorm,
    spectralNorm_le_iff (Real.sqrt_nonneg d)]
  intro y; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg y.ofLp
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ofLp_dotProduct_self_eq_norm_sq] at hq
  rw [mul_pow, Real.sq_sqrt hd, ← real_inner_self_eq_norm_sq,
    inner_transpose_toEuclideanLin_self]; linarith

private lemma normalized_coupling_sing_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] {M₁ P₁ : Matrix ι₁ ι₁ ℝ}
    {M₂ P₂ : Matrix ι₂ ι₂ ℝ} (X : Matrix ι₂ ι₁ ℝ) (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    {α₁ β₁ α₂ β₂ η : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hη : 0 ≤ η)
    (hM₁_lo : α₁ • P₁⁻¹ ≤ M₁⁻¹) (hM₁_hi : M₁⁻¹ ≤ β₁ • P₁⁻¹) (hP₂_lo : α₂ • M₂ ≤ P₂)
    (hP₂_hi : P₂ ≤ β₂ • M₂) (hG_le : X * P₁⁻¹ * Xᵀ ≤ P₂)
    (hP₂_le : P₂ ≤ (1 + η) • (X * P₁⁻¹ * Xᵀ)) :
    let Xtilde := hM₂.invSqrt * X * hM₁.invSqrt
    Real.sqrt (α₁ * α₂ / (1 + η)) ≤ minSing Xtilde ∧ maxSing Xtilde ≤ Real.sqrt (β₁ * β₂) := by
  intro Xtilde
  have hG_eq : Xtilde * Xtildeᵀ = (Xᵀ * hM₂.invSqrt)ᵀ * M₁⁻¹ * (Xᵀ * hM₂.invSqrt) := by
    simp only [Xtilde, transpose_mul, transpose_transpose, hM₁.isSymm_invSqrt.eq,
      hM₂.isSymm_invSqrt.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc hM₁.invSqrt, hM₁.invSqrt_mul_invSqrt]
  have hconj : (Xᵀ * hM₂.invSqrt)ᵀ * P₁⁻¹ * (Xᵀ * hM₂.invSqrt) =
      hM₂.invSqrt * (X * P₁⁻¹ * Xᵀ) * hM₂.invSqrt := by
    simp only [transpose_mul, transpose_transpose, hM₂.isSymm_invSqrt.eq, Matrix.mul_assoc]
  have hmid_hi := loewner_conj_le hM₁_hi (Xᵀ * hM₂.invSqrt)
  have hmid_lo := loewner_conj_le hM₁_lo (Xᵀ * hM₂.invSqrt)
  rw [Matrix.mul_smul, Matrix.smul_mul, hconj, ← hG_eq] at hmid_hi hmid_lo
  have hη_pos : 0 < 1 + η := by linarith
  have h1 := loewner_conj_le (show (α₂ / (1 + η)) • M₂ ≤ X * P₁⁻¹ * Xᵀ by
    simpa only [smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, ← div_eq_inv_mul] using
      smul_le_smul_of_nonneg_left (hP₂_lo.trans hP₂_le) (inv_nonneg.mpr hη_pos.le)) hM₂.invSqrt
  rw [hM₂.isSymm_invSqrt.eq, Matrix.mul_smul, Matrix.smul_mul,
    hM₂.invSqrt_mul_self_mul_invSqrt] at h1
  exact ⟨minSing_ge_sqrt_of_smul_one_le (by simpa only [smul_smul, mul_div_assoc'] using
      (smul_le_smul_of_nonneg_left h1 hα₁.le).trans hmid_lo),
    maxSing_le_sqrt_of_le_smul_one (mul_nonneg hβ₁.le hβ₂.le) (hmid_hi.trans (by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left
        (loewner_invSqrt_conj_le_smul hM₂ (hG_le.trans hP₂_hi)) hβ₁.le))⟩

private lemma le_add_mul_inv_conj {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    {M : Matrix m m ℝ} (hM : M.PosDef) (X : Matrix n m ℝ) (Y : Matrix n n ℝ) :
    Y ≤ Y + X * M⁻¹ * Xᵀ := by
  have := Fintype.ofFinite n; rw [Matrix.le_iff, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hM.inv.posSemidef.mul_mul_conjTranspose_same X

/-- **Lemma 3 (`\label{lem:blockBounds}`, `bg22_tech_report.tex:916-945`)**:
Bounds on the normalized blocks `Q̃₀, B̃, C̃, D̃, Ẽ` of `approxSplitPrecondK`. -/
theorem lem_blockBounds {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    {E : Matrix ι₃ ι₃ ℝ} {Atilde : Matrix ι₁ ι₁ ℝ} {S1tilde : Matrix ι₂ ι₂ ℝ}
    {S2tilde : Matrix ι₃ ι₃ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ} (hA : A.PosDef) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) :
    let hAtilde := hasSpectralEquiv_posDef_atilde hEq
    let hS₁tilde := hasSpectralEquiv_posDef_s1tilde hEq
    let hS₂tilde := hasSpectralEquiv_posDef_s2tilde hEq
    let Btilde := hS₁tilde.invSqrt * B * hAtilde.invSqrt
    let Ctilde := hS₂tilde.invSqrt * C * hS₁tilde.invSqrt
    let hQ0s := hAtilde.isSymm_invSqrt_mul_mul_invSqrt (isHermitian_iff_isSymm.mp hA.isHermitian)
    let hDs := hS₁tilde.isSymm_invSqrt_mul_mul_invSqrt (isHermitian_iff_isSymm.mp hD.isHermitian)
    let hEs := hS₂tilde.isSymm_invSqrt_mul_mul_invSqrt (isHermitian_iff_isSymm.mp hE.isHermitian)
    spectrum ℝ (hAtilde.invSqrt * A * hAtilde.invSqrt) ⊆ Set.Icc α₀ β₀ ∧
      α₀ ≤ minEig hQ0s ∧ maxEig hQ0s ≤ β₀ ∧
      Real.sqrt (α₀ * α₁ / (1 + etaD hA hB hD)) ≤ minSing Btilde ∧
      maxSing Btilde ≤ Real.sqrt (β₀ * β₁) ∧
      Real.sqrt (α₁ * α₂ / (1 + etaE (posDef_schur1_of_hasFullRowRank hA hD hB) hC hE)) ≤
        minSing Ctilde ∧ maxSing Ctilde ≤ Real.sqrt (β₁ * β₂) ∧
      0 ≤ minEig hDs ∧ maxEig hDs ≤ β₁ ∧ 0 ≤ minEig hEs ∧ maxEig hEs ≤ β₂ := by
  intro hAtilde hS₁tilde hS₂tilde _ _ _ _ _
  rcases (hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hEq with
    ⟨hα₀, _, hβ₀, hα₁, _, hβ₁, hα₂, _, hβ₂, _, _, _, hsp0, hsp1, hsp2⟩
  have hβ₀p := zero_lt_one.trans_le hβ₀; have hβ₁p := zero_lt_one.trans_le hβ₁
  have hβ₂p := zero_lt_one.trans_le hβ₂; have hS₁ := posDef_schur1_of_hasFullRowRank hA hD hB
  obtain ⟨hQ0_spec, hQ0_min, hQ0_max, hA_lo, hA_hi⟩ :=
    loewner_bounds_of_spectrum_inv_mul hAtilde (psd_symm hA.posSemidef) hsp0
  obtain ⟨_, _, _, hS1_lo, hS1_hi⟩ := loewner_bounds_of_spectrum_inv_mul hS₁tilde
    (isSymm_schur1 (psd_symm hA.posSemidef) (psd_symm hD) B) hsp1
  obtain ⟨_, _, _, hS2_lo, hS2_hi⟩ := loewner_bounds_of_spectrum_inv_mul hS₂tilde
    (isSymm_schur2 (psd_symm hA.posSemidef) (psd_symm hD) (psd_symm hE) B C) hsp2
  obtain ⟨hAi_lo, hAi_hi⟩ := loewner_inv_bounds_of_le hAtilde hα₀ hβ₀p hA_lo hA_hi
  obtain ⟨hS1i_lo, hS1i_hi⟩ := loewner_inv_bounds_of_le hS₁tilde hα₁ hβ₁p hS1_lo hS1_hi
  obtain ⟨hB_lo, hB_hi⟩ := normalized_coupling_sing_bounds B hAtilde hS₁tilde hα₀ hβ₀p hβ₁p
    (etaD_nonneg hA hB hD) hAi_lo hAi_hi hS1_lo hS1_hi
    (by rw [schur1_def, Matrix.le_iff, add_sub_cancel_right]; exact hD) (by
      rw [schur1_def, add_smul, one_smul, add_comm]
      exact add_le_add le_rfl (le_etaD_smul_schurComplement1 hA hB hD))
  obtain ⟨hC_lo, hC_hi⟩ := normalized_coupling_sing_bounds C hS₁tilde hS₂tilde hα₁ hβ₁p hβ₂p
    (etaE_nonneg hS₁ hC hE) hS1i_lo hS1i_hi hS2_lo hS2_hi
    (by rw [schur2_def, Matrix.le_iff, add_sub_cancel_right]; exact hE) (by
      rw [schur2_def, add_smul, one_smul, add_comm]
      exact add_le_add le_rfl (le_etaE_smul_schurComplement2 hS₁ hC hE))
  exact ⟨hQ0_spec, hQ0_min, hQ0_max, hB_lo, hB_hi, hC_lo, hC_hi,
    minEig_nonneg_of_posSemidef (invSqrt_psd_conj hS₁tilde hD), maxEig_le_of_le_smul_one _
      (loewner_invSqrt_conj_le_smul hS₁tilde
        (le_trans (by rw [schur1_def]; exact le_add_mul_inv_conj hA B D) hS1_hi)),
    minEig_nonneg_of_posSemidef (invSqrt_psd_conj hS₂tilde hE), maxEig_le_of_le_smul_one _
      (loewner_invSqrt_conj_le_smul hS₂tilde
        (le_trans (by rw [schur2_def]; exact le_add_mul_inv_conj hS₁ C E) hS2_hi))⟩

end LoewnerAndBlockBounds

/-! ### 3. Inexact Cubic Roots, Theorem 6, and Corollary 3 -/

section InexactBounds

private lemma cubic_inexact_roots_sign {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (he : 0 ≤ e) : cubicNegRoot a b c d e < 0 ∧ 0 < cubicMidRoot a b c d e ∧
      cubicMidRoot a b c d e ≤ cubicMaxRoot a b c d e ∧
      (cubicPoly a b c d e).IsRoot (cubicNegRoot a b c d e) ∧
      (cubicPoly a b c d e).IsRoot (cubicMidRoot a b c d e) ∧
      (cubicPoly a b c d e).IsRoot (cubicMaxRoot a b c d e) :=
  cor1_cubicPoly_roots ha (by positivity) (by positivity)

/-- All three Section 4 polynomials `inexactPolyU`, `inexactPolyV`, and `inexactPolyW` satisfy
Corollary 1 (`cor1_cubicPoly_roots`): one negative root and two positive roots. -/
theorem inexactPoly_roots_pos_neg {α₀ β₀ α₁ β₁ α₂ ηE β₂ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hηE : 0 ≤ ηE) :
    let b := Real.sqrt (β₀ * β₁); let cU := Real.sqrt (α₁ * α₂ / (1 + ηE))
    let cVW := Real.sqrt (β₁ * β₂)
    (cubicNegRoot α₀ b cU β₁ 0 < 0 ∧ 0 < cubicMidRoot α₀ b cU β₁ 0 ∧
      cubicMidRoot α₀ b cU β₁ 0 ≤ cubicMaxRoot α₀ b cU β₁ 0 ∧
      (inexactPolyU α₀ β₀ α₁ β₁ α₂ ηE).IsRoot (cubicNegRoot α₀ b cU β₁ 0) ∧
      (inexactPolyU α₀ β₀ α₁ β₁ α₂ ηE).IsRoot (cubicMidRoot α₀ b cU β₁ 0) ∧
      (inexactPolyU α₀ β₀ α₁ β₁ α₂ ηE).IsRoot (cubicMaxRoot α₀ b cU β₁ 0)) ∧
    (cubicNegRoot β₀ b cVW 0 β₂ < 0 ∧ 0 < cubicMidRoot β₀ b cVW 0 β₂ ∧
      cubicMidRoot β₀ b cVW 0 β₂ ≤ cubicMaxRoot β₀ b cVW 0 β₂ ∧
      (inexactPolyV β₀ β₁ β₂).IsRoot (cubicNegRoot β₀ b cVW 0 β₂) ∧
      (inexactPolyV β₀ β₁ β₂).IsRoot (cubicMidRoot β₀ b cVW 0 β₂) ∧
      (inexactPolyV β₀ β₁ β₂).IsRoot (cubicMaxRoot β₀ b cVW 0 β₂)) ∧
    (cubicNegRoot α₀ b cVW β₁ 0 < 0 ∧ 0 < cubicMidRoot α₀ b cVW β₁ 0 ∧
      cubicMidRoot α₀ b cVW β₁ 0 ≤ cubicMaxRoot α₀ b cVW β₁ 0 ∧
      (inexactPolyW α₀ β₀ β₁ β₂).IsRoot (cubicNegRoot α₀ b cVW β₁ 0) ∧
      (inexactPolyW α₀ β₀ β₁ β₂).IsRoot (cubicMidRoot α₀ b cVW β₁ 0) ∧
      (inexactPolyW α₀ β₀ β₁ β₂).IsRoot (cubicMaxRoot α₀ b cVW β₁ 0)) := by
  have hb := Real.sqrt_pos.mpr (mul_pos hβ₀ hβ₁); have hcVW := Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)
  have hcU := Real.sqrt_pos.mpr (div_pos (mul_pos hα₁ hα₂) (by linarith : 0 < 1 + ηE))
  simp only [inexactPolyU_def, inexactPolyV_def, inexactPolyW_def]
  exact ⟨cubic_inexact_roots_sign hα₀ hb hcU hβ₁.le le_rfl,
    cubic_inexact_roots_sign hβ₀ hb hcVW le_rfl hβ₂.le,
    cubic_inexact_roots_sign hα₀ hb hcVW hβ₁.le le_rfl⟩

private lemma tripleMat_fin3_quad (a b c d e : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ tripleMat a b c d e *ᵥ v =
      a * v 0 ^ 2 - d * v 1 ^ 2 + e * v 2 ^ 2 + 2 * b * (v 0 * v 1) + 2 * c * (v 1 * v 2) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, tripleMat_apply, Fin.isValue]; ring

private lemma tripleMat_abs_dotProduct_prep (v : Fin 3 → ℝ) (hv0 : v ≠ 0) (s : ℝ)
    (hs : s ^ 2 = 1) : let w : Fin 3 → ℝ := ![|v 0|, s * |v 1|, |v 2|]
    w ≠ 0 ∧ w ⬝ᵥ w = v ⬝ᵥ v := by
  have hww : (![|v 0|, s * |v 1|, |v 2|] : Fin 3 → ℝ) ⬝ᵥ ![|v 0|, s * |v 1|, |v 2|] = v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← sq, mul_pow, hs, one_mul, sq_abs]
  exact ⟨fun hw ↦ hv0 (dotProduct_self_eq_zero.mp (by rw [← hww, hw, zero_dotProduct])), hww⟩

private lemma tripleMat_eigenvec {a b c d e μ : ℝ} (hμ : (cubicPoly a b c d e).IsRoot μ) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ tripleMat a b c d e *ᵥ v = μ • v :=
  mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (by rwa [mem_spectrum_iff_isRoot_charpoly, charpoly_tripleMat])

private lemma cubicNegRoot_mono_bounds {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb₀ : 0 ≤ b₂) (hb : b₂ ≤ b₁) (hc₀ : 0 ≤ c₂) (hc : c₂ ≤ c₁)
    (hd : d₂ ≤ d₁) (he : e₁ ≤ e₂) :
    cubicNegRoot a₁ b₁ c₁ d₁ e₁ ≤ cubicNegRoot a₂ b₂ c₂ d₂ e₂ := by
  obtain ⟨v, hv0, hv⟩ := tripleMat_eigenvec (cubicPoly_eval_cubicNegRoot a₂ b₂ c₂ d₂ e₂)
  obtain ⟨hw0, hww⟩ := tripleMat_abs_dotProduct_prep v hv0 (-1) (by norm_num)
  let w : Fin 3 → ℝ := ![|v 0|, (-1) * |v 1|, |v 2|]
  have hq : w ⬝ᵥ tripleMat a₁ b₁ c₁ d₁ e₁ *ᵥ w ≤ v ⬝ᵥ tripleMat a₂ b₂ c₂ d₂ e₂ *ᵥ v := by
    simp only [tripleMat_fin3_quad, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sq_abs, mul_pow, neg_one_sq, one_mul]
    have h01 := neg_abs_le (v 0 * v 1); have h12 := neg_abs_le (v 1 * v 2)
    rw [abs_mul] at h01 h12
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), sq_nonneg (v 0),
      mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2)), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hlow := (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a₁ b₁ c₁ d₁ e₁))
    |>.eigenvaluesInc_zero_le_rayleighQuotient hw0
  rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3))) = 0 from Fin.ext rfl,
    ← cubicNegRoot_def] at hlow
  exact hlow.trans ((rayleighQuotient_le_iff hw0).mpr (by
    rwa [hv, dotProduct_smul, smul_eq_mul, ← hww] at hq))

private lemma cubicMaxRoot_mono_bounds {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb₀ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (hc₀ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hd : d₂ ≤ d₁) (he : e₁ ≤ e₂) :
    cubicMaxRoot a₁ b₁ c₁ d₁ e₁ ≤ cubicMaxRoot a₂ b₂ c₂ d₂ e₂ := by
  obtain ⟨v, hv0, hv⟩ := tripleMat_eigenvec (cubicPoly_eval_cubicMaxRoot a₁ b₁ c₁ d₁ e₁)
  obtain ⟨hw0, hww⟩ := tripleMat_abs_dotProduct_prep v hv0 1 (one_pow 2)
  let w : Fin 3 → ℝ := ![|v 0|, 1 * |v 1|, |v 2|]
  have hq : v ⬝ᵥ tripleMat a₁ b₁ c₁ d₁ e₁ *ᵥ v ≤ w ⬝ᵥ tripleMat a₂ b₂ c₂ d₂ e₂ *ᵥ w := by
    simp only [tripleMat_fin3_quad, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, sq_abs]
    have h01 := le_abs_self (v 0 * v 1); have h12 := le_abs_self (v 1 * v 2)
    rw [abs_mul] at h01 h12
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), sq_nonneg (v 0),
      mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2)), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hup := (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a₂ b₂ c₂ d₂ e₂))
    |>.rayleighQuotient_le_eigenvaluesInc_last hw0
  rw [show (⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 3))) = 2 from Fin.ext (by simp), ← cubicMaxRoot_def] at hup
  exact ((le_rayleighQuotient_iff hw0).mpr (by
    rwa [hv, dotProduct_smul, smul_eq_mul, ← hww] at hq)).trans hup

private lemma cubicMidRoot_mono_bounds {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ} (ha₀ : 0 < a₁) (ha : a₁ ≤ a₂)
    (hb₀ : 0 < b₂) (hb : b₂ ≤ b₁) (hc₀ : 0 < c₁) (hc : c₁ ≤ c₂) (hd₀ : 0 ≤ d₂) (hd : d₂ ≤ d₁) :
    cubicMidRoot a₁ b₁ c₁ d₁ 0 ≤ cubicMidRoot a₂ b₂ c₂ d₂ 0 := by
  have hd₁ := hd₀.trans hd
  have hstepA : cubicMidRoot a₁ b₂ c₂ d₁ 0 ≤ cubicMidRoot a₂ b₂ c₂ d₂ 0 := by
    simpa only [cubicMidRoot_def] using eigenvaluesInc_le_of_le
      (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a₁ b₂ c₂ d₁ 0))
      (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a₂ b₂ c₂ d₂ 0))
      (loewner_of_quad_le (tripleMat_isSymm _ _ _ _ _) (tripleMat_isSymm _ _ _ _ _) fun v ↦ by
        simp only [tripleMat_fin3_quad]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]) 1
  obtain ⟨hm, hx_pos, -⟩ := cubic_inexact_roots_sign ha₀ hb₀ (hc₀.trans_le hc) hd₁ le_rfl
  obtain ⟨hl, -⟩ := cubic_inexact_roots_sign ha₀ (hb₀.trans_le hb) hc₀ hd₁ le_rfl
  set x := cubicMidRoot a₁ b₂ c₂ d₁ 0
  have hxa : x ≤ a₁ := (cubicPoly_pos_roots_mem_of_nonpos hm.le ha₀ (by
    rw [cubicPoly_eval]; nlinarith [sq_nonneg b₂, ha₀.le])).1
  refine (cubicPoly_pos_roots_mem_of_nonpos hl.le hx_pos ?_).1.trans hstepA
  have hx0 := cubicPoly_eval_cubicMidRoot a₁ b₂ c₂ d₁ 0
  rw [cubicPoly_eval] at hx0 ⊢
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : b₂ ^ 2 - b₁ ^ 2 ≤ 0) hx_pos.le,
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith : c₁ ^ 2 - c₂ ^ 2 ≤ 0) (sub_nonneg.mpr hxa)]

private lemma neg_quad_bound_mono {a₁ a₂ s₁ s₂ : ℝ} (ha : a₁ ≤ a₂) (hs₂ : 0 ≤ s₂) (hs : s₂ ≤ s₁) :
    (a₁ - Real.sqrt (a₁ ^ 2 + s₁)) / 2 ≤ (a₂ - Real.sqrt (a₂ ^ 2 + s₂)) / 2 := by
  have hsq : Real.sqrt (a₂ ^ 2 + s₂) ≤ (a₂ - a₁) + Real.sqrt (a₁ ^ 2 + s₂) := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a₁] :
      a₁ ^ 2 ≤ a₁ ^ 2 + s₂), Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + s₂), sq_nonneg (a₂ - a₁)]⟩
  linarith [sub_le_sub_left (Real.sqrt_le_sqrt (by linarith : a₁ ^ 2 + s₂ ≤ a₁ ^ 2 + s₁)) a₁]

section MainTheorems

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
  {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ}
  {E : Matrix ι₃ ι₃ ℝ} {Atilde : Matrix ι₁ ι₁ ℝ} {S1tilde : Matrix ι₂ ι₂ ℝ}
  {S2tilde : Matrix ι₃ ι₃ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}

private lemma inexact_bounds_of_block_upper {dHi eHi ηD_b ηE_b : ℝ} (hA : A.PosDef)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂)
    {hAtilde : Atilde.PosDef} {hS₁tilde : S1tilde.PosDef} {hS₂tilde : S2tilde.PosDef}
    (hηD_nn : 0 ≤ ηD_b) (hηE_nn : 0 ≤ ηE_b)
    (hd_max : maxEig (hS₁tilde.isSymm_invSqrt_mul_mul_invSqrt (psd_symm hD)) ≤ dHi)
    (he_max : maxEig (hS₂tilde.isSymm_invSqrt_mul_mul_invSqrt (psd_symm hE)) ≤ eHi)
    (hB_lo : Real.sqrt (α₀ * α₁ / (1 + ηD_b)) ≤ minSing (hS₁tilde.invSqrt * B * hAtilde.invSqrt))
    (hC_lo : Real.sqrt (α₁ * α₂ / (1 + ηE_b)) ≤ minSing (hS₂tilde.invSqrt * C * hS₁tilde.invSqrt)) :
    let b := Real.sqrt (β₀ * β₁); let cU := Real.sqrt (α₁ * α₂ / (1 + ηE_b))
    let cVW := Real.sqrt (β₁ * β₂)
    let I := Set.Icc (cubicNegRoot α₀ b cVW dHi 0)
        ((β₀ - Real.sqrt (β₀ ^ 2 + 4 * α₀ * α₁ / (1 + ηD_b))) / 2) ∪
      Set.Icc (cubicMidRoot α₀ b cU dHi 0) (cubicMaxRoot β₀ b cVW 0 eHi)
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C D E hAtilde hS₁tilde hS₂tilde), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK A B C D E), μ ∈ I) ∧
    (cubicPoly α₀ b cVW dHi 0).IsRoot (cubicNegRoot α₀ b cVW dHi 0) ∧
    (cubicPoly α₀ b cU dHi 0).IsRoot (cubicMidRoot α₀ b cU dHi 0) ∧
    (cubicPoly β₀ b cVW 0 eHi).IsRoot (cubicMaxRoot β₀ b cVW 0 eHi) ∧
    cubicNegRoot α₀ b cVW dHi 0 < 0 ∧ 0 < cubicMidRoot α₀ b cU dHi 0 ∧
    0 < cubicMaxRoot β₀ b cVW 0 eHi := by
  intro b cU cVW I
  rcases (hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hEq with
    ⟨hα₀, _, hβ₀, hα₁, _, hβ₁, hα₂, _, hβ₂, _, _, _, _, _, _⟩
  have hβ₀p := zero_lt_one.trans_le hβ₀; have hβ₁p := zero_lt_one.trans_le hβ₁
  have hb_pos := Real.sqrt_pos.mpr (mul_pos hβ₀p hβ₁p)
  have hcU_pos := Real.sqrt_pos.mpr (div_pos (mul_pos hα₁ hα₂) (by linarith : 0 < 1 + ηE_b))
  have hcvw_pos := Real.sqrt_pos.mpr (mul_pos hβ₁p (zero_lt_one.trans_le hβ₂))
  obtain ⟨_, hQ0_min, hQ0_max, _, hB_hi, _, hC_hi, hD_min, _, hE_min, _⟩ :=
    lem_blockBounds hA hD hE hB hC hEq
  have hD_psd := invSqrt_psd_conj hS₁tilde hD; have hE_psd := invSqrt_psd_conj hS₂tilde hE
  have hS₁t := posDef_schur1_of_hasFullRowRank (hAtilde.posDef_invSqrt_mul_mul_invSqrt hA) hD_psd
    ((hB.mul_left_of_isUnit hS₁tilde.isUnit_invSqrt).mul_right_of_isUnit hAtilde.isUnit_invSqrt)
  obtain ⟨hunprec, -⟩ := thm_bounds_unprec (hAtilde.posDef_invSqrt_mul_mul_invSqrt hA) hD_psd hE_psd
    hS₁t (posDef_schur2_of_hasFullRowRank hS₁t hE_psd
      ((hC.mul_left_of_isUnit hS₂tilde.isUnit_invSqrt).mul_right_of_isUnit hS₁tilde.isUnit_invSqrt))
  have hspec_sub : ∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C D E hAtilde hS₁tilde hS₂tilde),
      μ ∈ I := fun μ hμ ↦ by
    rw [approxSplitPrecondK_eq_fromBlocks3, ← saddleK_def] at hμ
    rcases hunprec μ hμ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsq := (Real.sq_sqrt (by positivity : 0 ≤ α₀ * α₁ / (1 + ηD_b))).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB_lo 2)
      exact Or.inl ⟨(cubicNegRoot_mono_bounds hQ0_min (maxSing_nonneg _) hB_hi
        (maxSing_nonneg _) hC_hi hd_max hE_min).trans h1, h2.trans (neg_quad_bound_mono hQ0_max
        (s₂ := 4 * α₀ * α₁ / (1 + ηD_b)) (by positivity) (by
          simpa only [← mul_div_assoc, ← mul_assoc] using
            mul_le_mul_of_nonneg_left hsq (by norm_num)))⟩
    · exact Or.inr ⟨(cubicMidRoot_mono_bounds hα₀ hQ0_min ((Real.sqrt_pos.mpr (div_pos
        (mul_pos hα₀ hα₁) (by linarith : 0 < 1 + ηD_b))).trans_le (hB_lo.trans
        (minSing_le_maxSing _))) hB_hi hcU_pos hC_lo (hD_min.trans (minEig_le_maxEig _))
        hd_max).trans h1, h2.trans (cubicMaxRoot_mono_bounds hQ0_max (maxSing_nonneg _) hB_hi
        (maxSing_nonneg _) hC_hi hD_min he_max)⟩
  have hd_nn := (maxEig_invSqrt_mul_nonneg hS₁tilde hD).trans hd_max
  have hv := cubic_inexact_roots_sign hβ₀p hb_pos hcvw_pos le_rfl
    ((maxEig_invSqrt_mul_nonneg hS₂tilde hE).trans he_max)
  exact ⟨hspec_sub, fun μ hμ ↦ hspec_sub μ (by rwa [← spectrum_inv_approxPrecondM_mul_saddleK]),
    cubicPoly_eval_cubicNegRoot _ _ _ _ _, cubicPoly_eval_cubicMidRoot _ _ _ _ _,
    cubicPoly_eval_cubicMaxRoot _ _ _ _ _,
    (cubic_inexact_roots_sign hα₀ hb_pos hcvw_pos hd_nn le_rfl).1,
    (cubic_inexact_roots_sign hα₀ hb_pos hcU_pos hd_nn le_rfl).2.1, hv.2.1.trans_le hv.2.2.1⟩

/-- **Theorem 6 (`\label{thm:inexact_precon_bounds}`, `bg22_tech_report.tex:958-969`)**:
Eigenvalue interval bounds for `M̃^{-1/2} K M̃^{-1/2}` and `M̃⁻¹ K`. -/
theorem thm_inexact_precon_bounds (hA : A.PosDef) (hD : D.PosSemidef) (hE : E.PosSemidef)
    (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) :
    let ηD := etaD hA hB hD; let ηE := etaE (posDef_schur1_of_hasFullRowRank hA hD hB) hC hE
    let wMinus := cubicNegRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) β₁ 0
    let uPlusMin := cubicMidRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) β₁ 0
    let vPlusMax := cubicMaxRoot β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 β₂
    let I := Set.Icc wMinus ((β₀ - Real.sqrt (β₀ ^ 2 + 4 * α₀ * α₁ / (1 + ηD))) / 2) ∪
      Set.Icc uPlusMin vPlusMax
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C D E (hasSpectralEquiv_posDef_atilde hEq)
      (hasSpectralEquiv_posDef_s1tilde hEq) (hasSpectralEquiv_posDef_s2tilde hEq)), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK A B C D E), μ ∈ I) ∧
    (inexactPolyW α₀ β₀ β₁ β₂).IsRoot wMinus ∧ (inexactPolyU α₀ β₀ α₁ β₁ α₂ ηE).IsRoot uPlusMin ∧
    (inexactPolyV β₀ β₁ β₂).IsRoot vPlusMax ∧ wMinus < 0 ∧ 0 < uPlusMin ∧ 0 < vPlusMax := by
  obtain ⟨_, _, _, hB_lo, _, hC_lo, _, _, hD_hi, _, hE_hi⟩ := lem_blockBounds hA hD hE hB hC hEq
  simpa only [inexactPolyW_def, inexactPolyU_def, inexactPolyV_def] using
    inexact_bounds_of_block_upper hA hD hE hB hC hEq (etaD_nonneg hA hB hD)
      (etaE_nonneg _ hC hE) hD_hi hE_hi hB_lo hC_lo

/-- **Corollary 3, Case `D = 0, E ≠ 0` (`\label{cor:inexact_precon_bounds_de0}`,
`bg22_tech_report.tex:992-996`)**: Note `\label{cor:inexact_precon_bounds_de0}` prints `\sM`
without tildes, referring to `approxPrecondM` (`\tilde{M}^{-1/2} K \tilde{M}^{-1/2}`). -/
theorem cor_inexact_precon_bounds_d0 (hA : A.PosDef) (hE : E.PosSemidef) (hB : B.HasFullRowRank)
    (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C 0 E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) :
    let ηE := etaE (posDef_schur1_of_hasFullRowRank hA PosSemidef.zero hB) hC hE
    let wBarMinus := cubicNegRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0
    let uBarPlusMin := cubicMidRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) 0 0
    let vPlusMax := cubicMaxRoot β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 β₂
    let I := Set.Icc wBarMinus ((β₀ - Real.sqrt (β₀ ^ 2 + 4 * α₀ * α₁)) / 2) ∪
      Set.Icc uBarPlusMin vPlusMax
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C 0 E (hasSpectralEquiv_posDef_atilde hEq)
      (hasSpectralEquiv_posDef_s1tilde hEq) (hasSpectralEquiv_posDef_s2tilde hEq)), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK A B C 0 E), μ ∈ I) ∧
    (inexactPolyWbar α₀ β₀ β₁ β₂).IsRoot wBarMinus ∧
    (inexactPolyUbar α₀ β₀ α₁ β₁ α₂ ηE).IsRoot uBarPlusMin ∧
    (inexactPolyV β₀ β₁ β₂).IsRoot vPlusMax ∧ wBarMinus < 0 ∧ 0 < uBarPlusMin ∧ 0 < vPlusMax := by
  obtain ⟨_, _, _, hB_lo, _, hC_lo, _, _, _, _, hE_hi⟩ :=
    lem_blockBounds hA PosSemidef.zero hE hB hC hEq
  simpa only [add_zero, div_one, inexactPolyWbar_def, inexactPolyUbar_def, inexactPolyV_def] using
    inexact_bounds_of_block_upper hA PosSemidef.zero hE hB hC hEq le_rfl (etaE_nonneg _ hC hE)
      (maxEig_invSqrt_zero _).le hE_hi (by simpa [etaD_zero_of_D_zero] using hB_lo) hC_lo

/-- **Corollary 3, Case `D ≠ 0, E = 0` (`\label{cor:inexact_precon_bounds_de0}`,
`bg22_tech_report.tex:997-1001`)**: Note `\label{cor:inexact_precon_bounds_de0}` refers to
`approxPrecondM` (`\tilde{M}^{-1/2} K \tilde{M}^{-1/2}` rather than `M^{-1/2} K M^{-1/2}`). -/
theorem cor_inexact_precon_bounds_e0 (hA : A.PosDef) (hD : D.PosSemidef) (hB : B.HasFullRowRank)
    (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C D 0 Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) :
    let ηD := etaD hA hB hD
    let wMinus := cubicNegRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) β₁ 0
    let uHatPlusMin := cubicMidRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) β₁ 0
    let vHatPlusMax := cubicMaxRoot β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0
    let I := Set.Icc wMinus ((β₀ - Real.sqrt (β₀ ^ 2 + 4 * α₀ * α₁ / (1 + ηD))) / 2) ∪
      Set.Icc uHatPlusMin vHatPlusMax
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C D 0 (hasSpectralEquiv_posDef_atilde hEq)
      (hasSpectralEquiv_posDef_s1tilde hEq) (hasSpectralEquiv_posDef_s2tilde hEq)), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK A B C D 0), μ ∈ I) ∧
    (inexactPolyW α₀ β₀ β₁ β₂).IsRoot wMinus ∧
    (inexactPolyUhat α₀ β₀ α₁ β₁ α₂).IsRoot uHatPlusMin ∧
    (inexactPolyVhat β₀ β₁ β₂).IsRoot vHatPlusMax ∧
    wMinus < 0 ∧ 0 < uHatPlusMin ∧ 0 < vHatPlusMax := by
  obtain ⟨_, _, _, hB_lo, _, hC_lo, _, _, hD_hi, _, _⟩ :=
    lem_blockBounds hA hD PosSemidef.zero hB hC hEq
  simpa only [add_zero, div_one, inexactPolyW_def, inexactPolyUhat_def, inexactPolyVhat_def] using
    inexact_bounds_of_block_upper hA hD PosSemidef.zero hB hC hEq (etaD_nonneg hA hB hD) le_rfl
      hD_hi (maxEig_invSqrt_zero _).le hB_lo (by simpa [etaE_zero_of_E_zero] using hC_lo)

/-- **Corollary 3, Case `D = 0, E = 0` (`\label{cor:inexact_precon_bounds_de0}`,
`bg22_tech_report.tex:1002-1006`)**: Note `\label{cor:inexact_precon_bounds_de0}` refers to
`approxPrecondM` (`\tilde{M}^{-1/2} K \tilde{M}^{-1/2}` rather than `M^{-1/2} K M^{-1/2}`). -/
theorem cor_inexact_precon_bounds_de0 (hA : A.PosDef) (hB : B.HasFullRowRank)
    (hC : C.HasFullRowRank)
    (hEq : HasSpectralEquiv A B C 0 0 Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂) :
    let wBarMinus := cubicNegRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0
    let uHatBarPlusMin := cubicMidRoot α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) 0 0
    let vHatPlusMax := cubicMaxRoot β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0
    let I := Set.Icc wBarMinus ((β₀ - Real.sqrt (β₀ ^ 2 + 4 * α₀ * α₁)) / 2) ∪
      Set.Icc uHatBarPlusMin vHatPlusMax
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK A B C 0 0 (hasSpectralEquiv_posDef_atilde hEq)
      (hasSpectralEquiv_posDef_s1tilde hEq) (hasSpectralEquiv_posDef_s2tilde hEq)), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((approxPrecondM Atilde S1tilde S2tilde)⁻¹ * saddleK0 A B C), μ ∈ I) ∧
    (inexactPolyWbar α₀ β₀ β₁ β₂).IsRoot wBarMinus ∧
    (inexactPolyUhatBar α₀ β₀ α₁ β₁ α₂).IsRoot uHatBarPlusMin ∧
    (inexactPolyVhat β₀ β₁ β₂).IsRoot vHatPlusMax ∧
    wBarMinus < 0 ∧ 0 < uHatBarPlusMin ∧ 0 < vHatPlusMax := by
  obtain ⟨_, _, _, hB_lo, _, hC_lo, _, _, _, _, _⟩ :=
    lem_blockBounds hA PosSemidef.zero PosSemidef.zero hB hC hEq
  simpa only [saddleK0_def, add_zero, div_one, inexactPolyWbar_def, inexactPolyUhatBar_def,
    inexactPolyVhat_def] using inexact_bounds_of_block_upper hA PosSemidef.zero PosSemidef.zero
    hB hC hEq le_rfl le_rfl (maxEig_invSqrt_zero _).le (maxEig_invSqrt_zero _).le
    (by simpa [etaD_zero_of_D_zero] using hB_lo) (by simpa [etaE_zero_of_E_zero] using hC_lo)

end MainTheorems

/-- Joint non-vacuity witness on `(Fin 2, Fin 1, Fin 1)` showing that the hypotheses of
`lem_blockBounds` and `thm_inexact_precon_bounds` hold for non-exact `Atilde ≠ A`. -/
theorem inexact_precon_bounds_nonempty_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (C₀ D E : Matrix (Fin 1) (Fin 1) ℝ) (Atilde : Matrix (Fin 2) (Fin 2) ℝ)
      (S1tilde S2tilde : Matrix (Fin 1) (Fin 1) ℝ), A.PosDef ∧ D.PosSemidef ∧ E.PosSemidef ∧
      B.HasFullRowRank ∧ C₀.HasFullRowRank ∧ Atilde ≠ A ∧
      HasSpectralEquiv A B C₀ D E Atilde S1tilde S2tilde (1 / 2) 2 1 1 1 1 := by
  have hS1 : schur1 (1 : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0] 0 = 1 := by
    rw [schur1_def, zero_add, inv_one, Matrix.mul_one]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hS2 : schur2 (1 : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0] (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      1 := by rw [schur2_def, hS1]; simp
  refine ⟨1, !![1, 0], 1, 0, 0, (2 : ℝ) • 1, 1, 1, PosDef.one, PosSemidef.zero, PosSemidef.zero,
    hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨![y 0, 0], by
      ext i; fin_cases i; simp [mulVec, dotProduct]⟩,
    hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, one_mulVec y⟩,
    fun h ↦ by simpa using congrFun (congrFun h 0) 0, ?_⟩
  rw [hasSpectralEquiv_def]
  exact ⟨by norm_num, by norm_num, by norm_num, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl,
    le_rfl, PosDef.one.smul (by norm_num), PosDef.one, PosDef.one, fun μ hμ ↦ by
      rw [posDef_smul_inv PosDef.one (by norm_num), inv_one, Matrix.mul_one] at hμ
      obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      rw [smul_mulVec, one_mulVec] at hv; rw [← smul_left_injective ℝ hv0 hv]; norm_num,
    by simp [hS1], by simp [hS2]⟩

end InexactBounds

end Papers.arxiv_2110_13328
