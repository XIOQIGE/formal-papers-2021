module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Papers.arxiv_2107_11708.FSDA

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Tactic.Abel

/-!
# DARE Residual Factorization, Deflated Residual, and Termination Criteria in FSDA

Formalization of the banded-plus-low-rank discrete-time algebraic Riccati equation (DARE) residual
factorization, the repaired deflated residual representation, the banded pre-termination criterion,
and the QR-compressed low-rank termination bound inside `namespace Papers.«arxiv-2107.11708»`.

## Main declarations

* Residual kernels and factored residual decomposition: `resDHG`, `resDHGH`, `resDGHG`,
  `resKHtilde`, `resKAtHG`, `resKAtHGHA`, `resBand`, `resLR`, `resKR`, `resKHtilde_isSymm`,
  `resKR_isSymm`, `res_isUnit_one_add_mul_iff`, `res_isUnit_capacitance_of_posSemidef`,
  `res_mul_inv_one_add_mul`, `dareResidual_eq_resBand_add_resLR`,
  `dareResidual_eq_resBand_add_resLR_of_posSemidef`.
* Repaired deflated residual decomposition: `resLRd`, `resHatI`, `resHatKAtHG`, `resHatKAtHGHA`,
  `resKRd`, `resKRd_isSymm`, `resLR_mul_resKR_eq_deflated`, `dareResidual_eq_resBand_add_resLRd`,
  `fsdaStepOne_dareResidual_deflated`, `fsdaStepOne_dareResidual_deflated_of_posSemidef`.
* Pre-termination and termination relative residuals: `bandRelResDenom`, `bandRelResNorm`,
  `bandRelResDenom_pos`, `l1OpNorm_resBand_le_of_bandRelResNorm_le`, `lrRelResNorm`,
  `lrRelResNorm_le_one`, `frobNorm_mul_kernel_le_of_lrRelResNorm_le`, `frobNorm_orth_conj`,
  `frobNorm_qr_compressed_residual`, `dareResidual_frobNorm_le_of_termination`,
  `dareResidual_frobNorm_le_of_unshifted_termination`.
* Concrete non-degenerate `Fin 4` witness instantiations on `finFourWitnessInit` at `k = 1`,
  `k = 2`, and along the entire sequence `fsdaStateSeq finFourWitnessInit k`.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 5:
* Lines 1113--1174 (`\eqref{krk}`): `resDHG`, `resDHGH`, `resDGHG`, `resKHtilde`, `resKAtHG`,
  `resKAtHGHA`, `resBand`, `resLR`, `resKR`, `dareResidual_eq_resBand_add_resLR`.
* Lines 1175--1178 (`\eqref{bterm}`): `bandRelResDenom`, `bandRelResNorm`.
* Lines 1179--1228 (deflated residual): `resLRd`, `resHatI`, `resHatKAtHG`, `resHatKAtHGHA`,
  `resKRd`, `resLR_mul_resKR_eq_deflated`, `dareResidual_eq_resBand_add_resLRd`.
* Lines 1230--1242 (`\eqref{lrterm}`): `lrRelResNorm`, `frobNorm_qr_compressed_residual`,
  `dareResidual_frobNorm_le_of_termination`, `dareResidual_frobNorm_le_of_unshifted_termination`.

## Formalization notes

* In `HrGH.tex` Section 5 (line 1228), the specification of the lower-right deflated block
  $\widehat{K}^{A^\top HGHA}_k$ writes that all entries outside the leading $m^a \times m^a$
  sub-block coincide with $K_k^H$ (positive sign), whereas the un-deflated kernel $K_k^R$ has
  $-K_k^H$ in its bottom-right block. The mathematically faithful block is
  $-K_k^H + \mathrm{diag}(\widetilde{K}^{A^\top HGHA}_k, 0)$ (agreeing with $-K_k^H$ outside
  $(1:m^a, 1:m^a)$ and $\widetilde{K}^{A^\top HGHA}_k - K_k^H(1:m^a, 1:m^a)$ on $(1:m^a, 1:m^a)$),
  modeled by `resHatKAtHGHA` and `resKRd`.
* Moreover, the column-shift assumption $L_k^H(:, 1:m^a) = L_{20}^A$ (line 1179) holds at step
  $k = 1$ (`fsdaStepOne`), whereas for $k \ge 2$ after deflation and partial truncation and
  compression the leading block of $L_k^{Hdt}$ is $D_0^{A^\top HGH} L_{10}^A$.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. DARE Residual Kernels and Banded-Plus-Low-Rank Factorization -/

section ResidualDecomposition

private theorem res_isSymm_cong {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (L : Matrix (Fin c) (Fin r) ℝ) : (L * M * Lᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private theorem res_isSymm_cong_right {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (R : Matrix (Fin r) (Fin c) ℝ) : (Rᵀ * M * R).IsSymm := by
  simpa only [Matrix.transpose_transpose] using res_isSymm_cong hM Rᵀ

private theorem res_inv_one_add_mul_transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    ((1 + A * B)⁻¹)ᵀ = (1 + Bᵀ * Aᵀ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul]

private theorem res_isSymm_mul_inv_one_add_mul {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hu : IsUnit (1 + A * B)) : (B * (1 + A * B)⁻¹).IsSymm := by
  have hcomm : B * (1 + A * B)⁻¹ = (1 + B * A)⁻¹ * B :=
    (Matrix.one_add_mul_inv_mul_eq ((Matrix.isUnit_one_add_mul_iff A B).mp hu)).symm
  rw [Matrix.IsSymm, Matrix.transpose_mul, res_inv_one_add_mul_transpose, hA.eq, hB.eq, hcomm]

private theorem res_isSymm_inv_one_add_mul_mul {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hu : IsUnit (1 + A * B)) : ((1 + A * B)⁻¹ * A).IsSymm := by
  rw [Matrix.one_add_mul_inv_mul_eq hu]
  exact res_isSymm_mul_inv_one_add_mul hB hA ((Matrix.isUnit_one_add_mul_iff A B).mp hu)

variable {N ma mh : ℕ}

/-- Auxiliary residual kernel $\widetilde{D}^{HG}_k = (I + D^H_k D^G_0)^{-1}$. -/
noncomputable def resDHG (dH dG0 : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 + dH * dG0)⁻¹

/-- Definitional unfolding of `resDHG`. -/
theorem resDHG_def (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDHG dH dG0 = (1 + dH * dG0)⁻¹ := rfl

/-- Evaluation formula for `resDHG`. -/
@[simp, grind =]
theorem resDHG_apply (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDHG dH dG0 = (1 + dH * dG0)⁻¹ := rfl

/-- Auxiliary residual kernel $\widetilde{D}^{HGH}_k = \widetilde{D}^{HG}_k D^H_k$. -/
noncomputable def resDHGH (dH dG0 : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  resDHG dH dG0 * dH

/-- Definitional unfolding of `resDHGH`. -/
theorem resDHGH_def (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDHGH dH dG0 = resDHG dH dG0 * dH := rfl

/-- Evaluation formula for `resDHGH`. -/
@[simp, grind =]
theorem resDHGH_apply (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDHGH dH dG0 = (1 + dH * dG0)⁻¹ * dH := rfl

/-- Auxiliary residual kernel $\widetilde{D}^{GHG}_k = D^G_0 \widetilde{D}^{HG}_k$. -/
noncomputable def resDGHG (dH dG0 : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dG0 * resDHG dH dG0

/-- Definitional unfolding of `resDGHG`. -/
theorem resDGHG_def (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDGHG dH dG0 = dG0 * resDHG dH dG0 := rfl

/-- Evaluation formula for `resDGHG`. -/
@[simp, grind =]
theorem resDGHG_apply (dH dG0 : Matrix (Fin N) (Fin N) ℝ) :
    resDGHG dH dG0 = dG0 * (1 + dH * dG0)⁻¹ := rfl

/-- Low-rank residual capacitance kernel
$\widetilde{K}^H_k = (I + K^H_k (L^H_k)^\top \widetilde{D}^{GHG}_k L^H_k)^{-1} K^H_k$. -/
noncomputable def resKHtilde (dH dG0 : Matrix (Fin N) (Fin N) ℝ) (lH : Matrix (Fin N) (Fin mh) ℝ)
    (kH : Matrix (Fin mh) (Fin mh) ℝ) : Matrix (Fin mh) (Fin mh) ℝ :=
  (1 + kH * (lHᵀ * resDGHG dH dG0 * lH))⁻¹ * kH

/-- Definitional unfolding of `resKHtilde`. -/
theorem resKHtilde_def (dH dG0 : Matrix (Fin N) (Fin N) ℝ) (lH : Matrix (Fin N) (Fin mh) ℝ)
    (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKHtilde dH dG0 lH kH = (1 + kH * (lHᵀ * resDGHG dH dG0 * lH))⁻¹ * kH := rfl

/-- Evaluation formula for `resKHtilde`. -/
@[simp, grind =]
theorem resKHtilde_apply (dH dG0 : Matrix (Fin N) (Fin N) ℝ) (lH : Matrix (Fin N) (Fin mh) ℝ)
    (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKHtilde dH dG0 lH kH = (1 + kH * (lHᵀ * (dG0 * (1 + dH * dG0)⁻¹) * lH))⁻¹ * kH := rfl

/-- Off-diagonal residual kernel
$\widetilde{K}^{A^\top HG}_k = (L^A_{10})^\top \widetilde{D}^{HG}_k L^H_k \widetilde{K}^H_k$. -/
noncomputable def resKAtHG (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    Matrix (Fin ma) (Fin mh) ℝ :=
  init.l10ᵀ * resDHG dH init.dG0 * lH * resKHtilde dH init.dG0 lH kH

/-- Definitional unfolding of `resKAtHG`. -/
theorem resKAtHG_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKAtHG init dH lH kH =
      init.l10ᵀ * resDHG dH init.dG0 * lH * resKHtilde dH init.dG0 lH kH := rfl

/-- Evaluation formula for `resKAtHG`. -/
@[simp, grind =]
theorem resKAtHG_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKAtHG init dH lH kH =
      init.l10ᵀ * (1 + dH * init.dG0)⁻¹ * lH * resKHtilde dH init.dG0 lH kH := rfl

/-- Diagonal residual kernel $\widetilde{K}^{A^\top HGHA}_k =
(L^A_{10})^\top \widetilde{D}^{HGH}_k L^A_{10} +
\widetilde{K}^{A^\top HG}_k ((L^A_{10})^\top \widetilde{D}^{HG}_k L^H_k)^\top$. -/
noncomputable def resKAtHGHA (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    Matrix (Fin ma) (Fin ma) ℝ :=
  init.l10ᵀ * resDHGH dH init.dG0 * init.l10 +
    resKAtHG init dH lH kH * (init.l10ᵀ * resDHG dH init.dG0 * lH)ᵀ

/-- Definitional unfolding of `resKAtHGHA`. -/
theorem resKAtHGHA_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKAtHGHA init dH lH kH =
      init.l10ᵀ * resDHGH dH init.dG0 * init.l10 +
        resKAtHG init dH lH kH * (init.l10ᵀ * resDHG dH init.dG0 * lH)ᵀ := rfl

/-- Evaluation formula for `resKAtHGHA`. -/
@[simp, grind =]
theorem resKAtHGHA_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKAtHGHA init dH lH kH =
      init.l10ᵀ * ((1 + dH * init.dG0)⁻¹ * dH) * init.l10 +
        resKAtHG init dH lH kH * (init.l10ᵀ * (1 + dH * init.dG0)⁻¹ * lH)ᵀ := rfl

/-- Banded DARE residual $D^R_k = D^H_0 - D^H_k + (D^A_0)^\top D^H_k (I + D^G_0 D^H_k)^{-1} D^A_0$.
-/
noncomputable def resBand (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  init.dH0 - dH + init.dA0ᵀ * dH * (1 + init.dG0 * dH)⁻¹ * init.dA0

/-- Definitional unfolding of `resBand`. -/
theorem resBand_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ) :
    resBand init dH = init.dH0 - dH + init.dA0ᵀ * dH * (1 + init.dG0 * dH)⁻¹ * init.dA0 := rfl

/-- Evaluation formula for `resBand`. -/
@[simp, grind =]
theorem resBand_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ) :
    resBand init dH = init.dH0 - dH + init.dA0ᵀ * dH * (1 + init.dG0 * dH)⁻¹ * init.dA0 := rfl

/-- Exact identification of `resBand init dH` with the banded DARE residual
`dareResidual init.dA0 init.dG0 init.dH0 dH`. -/
theorem resBand_eq_dareResidual (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ) :
    resBand init dH = dareResidual init.dA0 init.dG0 init.dH0 dH := by
  rw [resBand_apply, dareResidual_apply]
  abel

/-- Un-deflated low-rank residual factor $L^R_k = [L^A_{20}, (D^A_0)^\top \widetilde{D}^{HGH}_k
L^A_{10}, (D^A_0)^\top \widetilde{D}^{HG}_k L^H_k, L^H_k]$. -/
noncomputable def resLR (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) : Matrix (Fin N) (Fin ((ma + ma) + (mh + mh))) ℝ :=
  finFromCols
    (finFromCols init.l20 (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10))
    (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH)

/-- Definitional unfolding of `resLR`. -/
theorem resLR_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) :
    resLR init dH lH =
      finFromCols
        (finFromCols init.l20 (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10))
        (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH) := rfl

/-- Evaluation formula for `resLR`. -/
@[simp, grind =]
theorem resLR_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) :
    resLR init dH lH =
      finFromCols
        (finFromCols init.l20 (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10))
        (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH) := rfl

/-- Un-deflated `4 × 4` block residual kernel $K^R_k$ partitioned compatibly with `resLR`. -/
noncomputable def resKR (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    Matrix (Fin ((ma + ma) + (mh + mh))) (Fin ((ma + ma) + (mh + mh))) ℝ :=
  finFromBlocks
    (finFromBlocks (resKAtHGHA init dH lH kH) 1 1 0)
    (finFromBlocks (resKAtHG init dH lH kH) 0 0 0)
    (finFromBlocks (resKAtHG init dH lH kH)ᵀ 0 0 0)
    (finFromBlocks (resKHtilde dH init.dG0 lH kH) 0 0 (-kH))

/-- Definitional unfolding of `resKR`. -/
theorem resKR_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKR init dH lH kH =
      finFromBlocks
        (finFromBlocks (resKAtHGHA init dH lH kH) 1 1 0)
        (finFromBlocks (resKAtHG init dH lH kH) 0 0 0)
        (finFromBlocks (resKAtHG init dH lH kH)ᵀ 0 0 0)
        (finFromBlocks (resKHtilde dH init.dG0 lH kH) 0 0 (-kH)) := rfl

/-- Evaluation formula for `resKR`. -/
@[simp, grind =]
theorem resKR_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ) :
    resKR init dH lH kH =
      finFromBlocks
        (finFromBlocks (resKAtHGHA init dH lH kH) 1 1 0)
        (finFromBlocks (resKAtHG init dH lH kH) 0 0 0)
        (finFromBlocks (resKAtHG init dH lH kH)ᵀ 0 0 0)
        (finFromBlocks (resKHtilde dH init.dG0 lH kH) 0 0 (-kH)) := rfl

/-- Symmetry of `resDHGH`. -/
theorem resDHGH_isSymm {dH dG0 : Matrix (Fin N) (Fin N) ℝ} (hdH : dH.IsSymm) (hdG0 : dG0.IsSymm)
    (huDG : IsUnit (1 + dG0 * dH)) : (resDHGH dH dG0).IsSymm := by
  rw [resDHGH_apply]
  exact res_isSymm_inv_one_add_mul_mul hdH hdG0 ((Matrix.isUnit_one_add_mul_iff dG0 dH).mp huDG)

/-- Symmetry of `resDGHG`. -/
theorem resDGHG_isSymm {dH dG0 : Matrix (Fin N) (Fin N) ℝ} (hdH : dH.IsSymm) (hdG0 : dG0.IsSymm)
    (huDG : IsUnit (1 + dG0 * dH)) : (resDGHG dH dG0).IsSymm := by
  rw [resDGHG_apply]
  exact res_isSymm_mul_inv_one_add_mul hdH hdG0 ((Matrix.isUnit_one_add_mul_iff dG0 dH).mp huDG)

/-- Symmetry of `resKHtilde`. -/
theorem resKHtilde_isSymm {dH dG0 : Matrix (Fin N) (Fin N) ℝ} {lH : Matrix (Fin N) (Fin mh) ℝ}
    {kH : Matrix (Fin mh) (Fin mh) ℝ} (hdH : dH.IsSymm) (hdG0 : dG0.IsSymm) (hkH : kH.IsSymm)
    (huDG : IsUnit (1 + dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH dG0 * lH))) :
    (resKHtilde dH dG0 lH kH).IsSymm := by
  rw [resKHtilde_def]
  exact res_isSymm_inv_one_add_mul_mul hkH
    (res_isSymm_cong_right (resDGHG_isSymm hdH hdG0 huDG) lH) huKH

/-- Symmetry of `resKAtHGHA`. -/
theorem resKAtHGHA_isSymm (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin mh) ℝ} {kH : Matrix (Fin mh) (Fin mh) ℝ}
    (hdH : dH.IsSymm) (hkH : kH.IsSymm) (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH))) :
    (resKAtHGHA init dH lH kH).IsSymm := by
  rw [resKAtHGHA_def, resKAtHG_def]
  simp only [Matrix.mul_assoc]
  have h1 := res_isSymm_cong_right (resDHGH_isSymm hdH init.dG0_isSymm huDG) init.l10
  have h2 := res_isSymm_cong (resKHtilde_isSymm hdH init.dG0_isSymm hkH huDG huKH)
    (init.l10ᵀ * resDHG dH init.dG0 * lH)
  simpa only [Matrix.mul_assoc] using h1.add h2

/-- Symmetry of `resKR`. -/
theorem resKR_isSymm (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin mh) ℝ} {kH : Matrix (Fin mh) (Fin mh) ℝ}
    (hdH : dH.IsSymm) (hkH : kH.IsSymm) (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH))) :
    (resKR init dH lH kH).IsSymm := by
  rw [resKR_def]
  have htl : (finFromBlocks (resKAtHGHA init dH lH kH)
      (1 : Matrix (Fin ma) (Fin ma) ℝ) 1 0).IsSymm := by
    have h := finFromBlocks_isSymm (B := (1 : Matrix (Fin ma) (Fin ma) ℝ))
      (resKAtHGHA_isSymm init hdH hkH huDG huKH) Matrix.isSymm_zero
    simpa only [Matrix.transpose_one] using h
  have hbr : (finFromBlocks (resKHtilde dH init.dG0 lH kH)
      (0 : Matrix (Fin mh) (Fin mh) ℝ) 0 (-kH)).IsSymm := by
    have h := finFromBlocks_isSymm (B := (0 : Matrix (Fin mh) (Fin mh) ℝ))
      (resKHtilde_isSymm hdH init.dG0_isSymm hkH huDG huKH) hkH.neg
    simpa only [Matrix.transpose_zero] using h
  have htr : (finFromBlocks (resKAtHG init dH lH kH) (0 : Matrix (Fin ma) (Fin mh) ℝ)
      (0 : Matrix (Fin ma) (Fin mh) ℝ) (0 : Matrix (Fin ma) (Fin mh) ℝ))ᵀ =
      finFromBlocks (resKAtHG init dH lH kH)ᵀ 0 0 0 := by
    rw [finFromBlocks_transpose]
    simp only [Matrix.transpose_zero]
  rw [← htr]
  exact finFromBlocks_isSymm htl hbr

/-- Symmetry of `resBand`. -/
theorem resBand_isSymm (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    (hdH : dH.IsSymm) (huDG : IsUnit (1 + init.dG0 * dH)) :
    (resBand init dH).IsSymm := by
  rw [resBand_apply]
  have hmid : (dH * (1 + init.dG0 * dH)⁻¹).IsSymm :=
    res_isSymm_mul_inv_one_add_mul init.dG0_isSymm hdH huDG
  have hterm : (init.dA0ᵀ * dH * (1 + init.dG0 * dH)⁻¹ * init.dA0).IsSymm := by
    simpa only [Matrix.mul_assoc] using res_isSymm_cong_right hmid init.dA0
  exact (init.dH0_isSymm.sub hdH).add hterm

/-- Bidirectional invertibility equivalence for `1 + dG0 * (dH + lH * kH * lHᵀ)` in terms of the
residual capacitance matrix `1 + kH * (lHᵀ * resDGHG dH dG0 * lH)`. -/
theorem res_isUnit_one_add_mul_iff {dH dG0 : Matrix (Fin N) (Fin N) ℝ}
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ)
    (huDG : IsUnit (1 + dG0 * dH)) :
    IsUnit (1 + dG0 * (dH + lH * kH * lHᵀ)) ↔
      IsUnit (1 + kH * (lHᵀ * resDGHG dH dG0 * lH)) := by
  have huHG : IsUnit (1 + dH * dG0) := (Matrix.isUnit_one_add_mul_iff dG0 dH).mp huDG
  have hresU : IsUnit (resDHG dH dG0) := by
    rw [resDHG_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp huHG).ringInverse
  have hfac : resDHG dH dG0 * (1 + (dH + lH * kH * lHᵀ) * dG0) =
      1 + (resDHG dH dG0 * lH) * (kH * lHᵀ * dG0) := by
    have h1 : resDHG dH dG0 * (1 + dH * dG0) = 1 := by
      rw [resDHG_apply]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huHG)
    calc resDHG dH dG0 * (1 + (dH + lH * kH * lHᵀ) * dG0)
        = resDHG dH dG0 * ((1 + dH * dG0) + lH * kH * lHᵀ * dG0) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = resDHG dH dG0 * (1 + dH * dG0) + (resDHG dH dG0 * lH) * (kH * lHᵀ * dG0) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = 1 + (resDHG dH dG0 * lH) * (kH * lHᵀ * dG0) := by rw [h1]
  have hprod : (kH * lHᵀ * dG0) * (resDHG dH dG0 * lH) = kH * (lHᵀ * resDGHG dH dG0 * lH) := by
    rw [resDGHG_def]; simp only [Matrix.mul_assoc]
  calc IsUnit (1 + dG0 * (dH + lH * kH * lHᵀ))
      ↔ IsUnit (1 + (dH + lH * kH * lHᵀ) * dG0) := Matrix.isUnit_one_add_mul_iff _ _
    _ ↔ IsUnit (resDHG dH dG0 * (1 + (dH + lH * kH * lHᵀ) * dG0)) := by
        rw [IsUnit.mul_iff, and_iff_right hresU]
    _ ↔ IsUnit (1 + (resDHG dH dG0 * lH) * (kH * lHᵀ * dG0)) := by rw [hfac]
    _ ↔ IsUnit (1 + (kH * lHᵀ * dG0) * (resDHG dH dG0 * lH)) :=
        Matrix.isUnit_one_add_mul_iff _ _
    _ ↔ IsUnit (1 + kH * (lHᵀ * resDGHG dH dG0 * lH)) := by rw [hprod]

/-- Automatic invertibility of the residual capacitance matrix and `1 + dG0 * H_k` under PSD
assumptions on `dG0`, `dH`, and `H_k = dH + lH * kH * lHᵀ`. -/
theorem res_isUnit_capacitance_of_posSemidef {dH dG0 : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin mh) ℝ} {kH : Matrix (Fin mh) (Fin mh) ℝ}
    (hdG0 : dG0.PosSemidef) (hdH : dH.PosSemidef)
    (hHk : (dH + lH * kH * lHᵀ).PosSemidef) :
    IsUnit (1 + kH * (lHᵀ * resDGHG dH dG0 * lH)) ∧
      IsUnit (1 + dG0 * dH) ∧
      IsUnit (1 + dG0 * (dH + lH * kH * lHᵀ)) := by
  have huDG := isUnit_one_add_mul_of_posSemidef hdG0 hdH
  have huHk := isUnit_one_add_mul_of_posSemidef hdG0 hHk
  exact ⟨(res_isUnit_one_add_mul_iff lH kH huDG).mp huHk, huDG, huHk⟩

private theorem res_woodbury_eq {N mh : ℕ}
    {dH dG0 D RHG RHGH RGHG : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin mh) ℝ} {kH K : Matrix (Fin mh) (Fin mh) ℝ}
    (h1HG : (1 + dH * dG0) * RHG = 1) (h1HGH : (1 + dH * dG0) * RHGH = dH)
    (hRHG_T : RHGᵀ = D) (hdG0_HGH : dG0 * RHGH = 1 - D) (hGHG : RGHG = dG0 * RHG)
    (hcap : (1 + kH * (lHᵀ * RGHG * lH)) * K = kH) :
    (1 + (dH + lH * kH * lHᵀ) * dG0) * (RHGH + RHG * lH * K * (RHG * lH)ᵀ) =
      dH + lH * kH * lHᵀ := by
  have h1 : (1 + dH * dG0) * (RHGH + RHG * lH * K * (RHG * lH)ᵀ) =
      dH + lH * K * lHᵀ * D := by
    rw [Matrix.mul_add, h1HGH, Matrix.transpose_mul, hRHG_T]
    simp only [← Matrix.mul_assoc]
    rw [h1HG, Matrix.one_mul]
  have h2 : dG0 * (RHGH + RHG * lH * K * (RHG * lH)ᵀ) =
      1 - D + RGHG * lH * K * lHᵀ * D := by
    rw [Matrix.mul_add, hdG0_HGH, Matrix.transpose_mul, hRHG_T, hGHG]
    simp only [Matrix.mul_assoc]
  have hcap' : K + kH * (lHᵀ * RGHG * lH) * K = kH := by
    simpa only [Matrix.add_mul, Matrix.one_mul] using hcap
  have hk_sub : kH * (lHᵀ * RGHG * lH) * K = kH - K := eq_sub_of_add_eq' hcap'
  have h3 : kH * lHᵀ * (dG0 * (RHGH + RHG * lH * K * (RHG * lH)ᵀ)) =
      kH * lHᵀ - K * lHᵀ * D := by
    rw [h2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    have hassoc : kH * lHᵀ * (RGHG * lH * K * lHᵀ * D) =
        (kH * (lHᵀ * RGHG * lH) * K) * (lHᵀ * D) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hk_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    exact sub_add_sub_cancel (kH * lHᵀ) (kH * (lHᵀ * D)) (K * (lHᵀ * D))
  have hsplit : (1 + (dH + lH * kH * lHᵀ) * dG0) * (RHGH + RHG * lH * K * (RHG * lH)ᵀ) =
      (1 + dH * dG0) * (RHGH + RHG * lH * K * (RHG * lH)ᵀ) +
        lH * (kH * lHᵀ * (dG0 * (RHGH + RHG * lH * K * (RHG * lH)ᵀ))) := by
    simp only [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rw [hsplit, h1, h3, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  exact add_add_sub_cancel dH (lH * (kH * lHᵀ)) (lH * (K * (lHᵀ * D)))

/-- Woodbury identity for $H_k (I + D^G_0 H_k)^{-1}$ with $H_k = D^H_k + L^H_k K^H_k (L^H_k)^\top$:
$H_k (I + D^G_0 H_k)^{-1} = \widetilde{D}^{HGH}_k + \widetilde{D}^{HG}_k L^H_k \widetilde{K}^H_k
(\widetilde{D}^{HG}_k L^H_k)^\top$. -/
theorem res_mul_inv_one_add_mul {dH dG0 : Matrix (Fin N) (Fin N) ℝ}
    (lH : Matrix (Fin N) (Fin mh) ℝ) (kH : Matrix (Fin mh) (Fin mh) ℝ)
    (hdH : dH.IsSymm) (hdG0 : dG0.IsSymm)
    (huDG : IsUnit (1 + dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH dG0 * lH))) :
    (dH + lH * kH * lHᵀ) * (1 + dG0 * (dH + lH * kH * lHᵀ))⁻¹ =
      resDHGH dH dG0 +
        resDHG dH dG0 * lH * resKHtilde dH dG0 lH kH * (resDHG dH dG0 * lH)ᵀ := by
  have huHG : IsUnit (1 + dH * dG0) := (Matrix.isUnit_one_add_mul_iff dG0 dH).mp huDG
  have huDGHk : IsUnit (1 + dG0 * (dH + lH * kH * lHᵀ)) :=
    (res_isUnit_one_add_mul_iff lH kH huDG).mpr huKH
  have huHkDG : IsUnit (1 + (dH + lH * kH * lHᵀ) * dG0) :=
    (Matrix.isUnit_one_add_mul_iff dG0 (dH + lH * kH * lHᵀ)).mp huDGHk
  have hdHG_T : (resDHG dH dG0)ᵀ = (1 + dG0 * dH)⁻¹ := by
    rw [resDHG_apply, res_inv_one_add_mul_transpose, hdG0.eq, hdH.eq]
  have h1HG : (1 + dH * dG0) * resDHG dH dG0 = 1 := by
    rw [resDHG_apply]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huHG)
  have h1HGH : (1 + dH * dG0) * resDHGH dH dG0 = dH := by
    rw [resDHGH_def, ← Matrix.mul_assoc, h1HG, Matrix.one_mul]
  have hdG0_HGH : dG0 * resDHGH dH dG0 = 1 - (1 + dG0 * dH)⁻¹ := by
    have hmul : (1 + dG0 * dH) * (dG0 * resDHGH dH dG0) =
        (1 + dG0 * dH) * (1 - (1 + dG0 * dH)⁻¹) := by
      have hcomm : (1 + dG0 * dH) * dG0 = dG0 * (1 + dH * dG0) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      calc (1 + dG0 * dH) * (dG0 * resDHGH dH dG0)
          = ((1 + dG0 * dH) * dG0) * resDHGH dH dG0 := (Matrix.mul_assoc _ _ _).symm
        _ = (dG0 * (1 + dH * dG0)) * resDHGH dH dG0 := by rw [hcomm]
        _ = dG0 * ((1 + dH * dG0) * resDHGH dH dG0) := Matrix.mul_assoc _ _ _
        _ = dG0 * dH := by rw [h1HGH]
        _ = (1 + dG0 * dH) - 1 := (add_sub_cancel_left 1 (dG0 * dH)).symm
        _ = (1 + dG0 * dH) * (1 - (1 + dG0 * dH)⁻¹) := by
            rw [Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huDG)]
    calc dG0 * resDHGH dH dG0
        = (1 + dG0 * dH)⁻¹ * ((1 + dG0 * dH) * (dG0 * resDHGH dH dG0)) :=
          (Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huDG)).symm
      _ = (1 + dG0 * dH)⁻¹ * ((1 + dG0 * dH) * (1 - (1 + dG0 * dH)⁻¹)) := by rw [hmul]
      _ = 1 - (1 + dG0 * dH)⁻¹ :=
          Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huDG)
  have hcap : (1 + kH * (lHᵀ * resDGHG dH dG0 * lH)) * resKHtilde dH dG0 lH kH = kH := by
    rw [resKHtilde_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huKH), Matrix.one_mul]
  have hB_eq := res_woodbury_eq h1HG h1HGH hdHG_T hdG0_HGH (resDGHG_def dH dG0) hcap
  have hcomm : (dH + lH * kH * lHᵀ) * (1 + dG0 * (dH + lH * kH * lHᵀ))⁻¹ =
      (1 + (dH + lH * kH * lHᵀ) * dG0)⁻¹ * (dH + lH * kH * lHᵀ) :=
    (Matrix.one_add_mul_inv_mul_eq huHkDG).symm
  calc (dH + lH * kH * lHᵀ) * (1 + dG0 * (dH + lH * kH * lHᵀ))⁻¹
      = (1 + (dH + lH * kH * lHᵀ) * dG0)⁻¹ * (dH + lH * kH * lHᵀ) := hcomm
    _ = (1 + (dH + lH * kH * lHᵀ) * dG0)⁻¹ *
          ((1 + (dH + lH * kH * lHᵀ) * dG0) *
            (resDHGH dH dG0 +
              resDHG dH dG0 * lH * resKHtilde dH dG0 lH kH * (resDHG dH dG0 * lH)ᵀ)) :=
        congrArg (_ * ·) hB_eq.symm
    _ = resDHGH dH dG0 +
          resDHG dH dG0 * lH * resKHtilde dH dG0 lH kH * (resDHG dH dG0 * lH)ᵀ :=
        Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huHkDG)

/-- **Main DARE residual decomposition theorem**: for `H_k = dH + lH * kH * lHᵀ` with symmetric
`dH`, `kH` and invertible `1 + init.dG0 * dH` and `1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH)`,
the DARE residual splits into the banded residual `resBand init dH` plus the rank-`2(ma + mh)`
symmetric product `resLR * resKR * resLRᵀ`. -/
theorem dareResidual_eq_resBand_add_resLR (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} (lH : Matrix (Fin N) (Fin mh) ℝ)
    {kH : Matrix (Fin mh) (Fin mh) ℝ} (hdH : dH.IsSymm) (hkH : kH.IsSymm)
    (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH))) :
    dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
      resBand init dH + resLR init dH lH * resKR init dH lH kH * (resLR init dH lH)ᵀ := by
  have huHG : IsUnit (1 + dH * init.dG0) := (Matrix.isUnit_one_add_mul_iff init.dG0 dH).mp huDG
  have hcomm_dH : resDHGH dH init.dG0 = dH * (1 + init.dG0 * dH)⁻¹ := by
    rw [resDHGH_apply, Matrix.one_add_mul_inv_mul_eq huHG]
  have hDHGH_symm : (resDHGH dH init.dG0).IsSymm := resDHGH_isSymm hdH init.dG0_isSymm huDG
  have hKH_symm : (resKHtilde dH init.dG0 lH kH).IsSymm :=
    resKHtilde_isSymm hdH init.dG0_isSymm hkH huDG huKH
  have hwood := res_mul_inv_one_add_mul lH kH hdH init.dG0_isSymm huDG huKH
  have hA : dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
      -(dH + lH * kH * lHᵀ) +
        init.toAᵀ * (resDHGH dH init.dG0 +
          resDHG dH init.dG0 * lH * resKHtilde dH init.dG0 lH kH *
            (resDHG dH init.dG0 * lH)ᵀ) * init.toA + init.dH0 := by
    rw [dareResidual_apply, BandedLRInit.toG_apply, BandedLRInit.toH_apply,
      Matrix.mul_assoc init.toAᵀ, hwood]
  have hF2T : (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10)ᵀ =
      init.l10ᵀ * resDHGH dH init.dG0 * init.dA0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hDHGH_symm.eq, Matrix.mul_assoc]
  have hKATT : (resKAtHG init dH lH kH)ᵀ =
      resKHtilde dH init.dG0 lH kH * (init.l10ᵀ * resDHG dH init.dG0 * lH)ᵀ := by
    rw [resKAtHG_def, Matrix.transpose_mul, hKH_symm.eq]
  rw [hA, BandedLRInit.toA_apply, resBand_apply, Matrix.mul_assoc init.dA0ᵀ dH,
    ← hcomm_dH, resLR_def, resKR_def]
  simp only [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
  rw [hF2T, hKATT, resKAtHGHA_def, resKAtHG_def]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Positivity-driven DARE residual factorization theorem: under positive semidefiniteness of
`dH`, `init.dG0`, and `H_k = dH + lH * kH * lHᵀ` (with symmetric `kH`), all capacitance
invertibilities, kernel symmetries, and the factored residual decomposition hold automatically. -/
theorem dareResidual_eq_resBand_add_resLR_of_posSemidef (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} (lH : Matrix (Fin N) (Fin mh) ℝ)
    {kH : Matrix (Fin mh) (Fin mh) ℝ} (hdH : dH.PosSemidef) (hdG0 : init.dG0.PosSemidef)
    (hkH : kH.IsSymm) (hHk : (dH + lH * kH * lHᵀ).PosSemidef) :
    IsUnit (1 + init.dG0 * (dH + lH * kH * lHᵀ)) ∧
      IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH)) ∧
      (resKHtilde dH init.dG0 lH kH).IsSymm ∧
      (resKR init dH lH kH).IsSymm ∧
      dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
        resBand init dH + resLR init dH lH * resKR init dH lH kH * (resLR init dH lH)ᵀ := by
  obtain ⟨huKH, huDG, huHk⟩ := res_isUnit_capacitance_of_posSemidef hdG0 hdH hHk
  refine ⟨huHk, huKH, resKHtilde_isSymm hdH.isHermitian init.dG0_isSymm hkH huDG huKH,
    resKR_isSymm init hdH.isHermitian hkH huDG huKH,
    dareResidual_eq_resBand_add_resLR init lH hdH.isHermitian hkH huDG huKH⟩

/-- Factored residual decomposition specialized to a `BandedLRState` iterate `s`. -/
theorem BandedLRState.dareResidual_eq_resBand_add_resLR_of_posSemidef {ma₁ ma₂ mg mh : ℕ}
    (init : BandedLRInit N ma) (s : BandedLRState N ma₁ ma₂ mg mh)
    (hs : s.IsSymmFactors) (hdH : s.dH.PosSemidef) (hdG0 : init.dG0.PosSemidef)
    (hH : s.toH.PosSemidef) :
    IsUnit (1 + init.dG0 * s.toH) ∧
      IsUnit (1 + s.kH * (s.lHᵀ * resDGHG s.dH init.dG0 * s.lH)) ∧
      (resKHtilde s.dH init.dG0 s.lH s.kH).IsSymm ∧
      (resKR init s.dH s.lH s.kH).IsSymm ∧
      dareResidual init.toA init.toG init.toH s.toH =
        resBand init s.dH +
          resLR init s.dH s.lH * resKR init s.dH s.lH s.kH * (resLR init s.dH s.lH)ᵀ := by
  simpa only [BandedLRState.toH_apply] using
    _root_.Papers.arxiv_2107_11708.dareResidual_eq_resBand_add_resLR_of_posSemidef
      init s.lH hdH hdG0 hs.2.2.2 hH

end ResidualDecomposition

/-! ### 2. Repaired Deflated Residual Factorization -/

section DeflatedResidual

variable {N ma mh tail : ℕ}

/-- Deflated low-rank residual factor $L^{Rd}_k =
[(D^A_0)^\top \widetilde{D}^{HGH}_k L^A_{10}, (D^A_0)^\top \widetilde{D}^{HG}_k L^H_k, L^H_k]$,
obtained by dropping the leading $L^A_{20}$ block when $L^H_k(:, 1:m^a) = L^A_{20}$. -/
noncomputable def resLRd (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) : Matrix (Fin N) (Fin (ma + (mh + mh))) ℝ :=
  finFromCols
    (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10)
    (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH)

/-- Definitional unfolding of `resLRd`. -/
theorem resLRd_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) :
    resLRd init dH lH =
      finFromCols
        (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10)
        (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH) := rfl

/-- Evaluation formula for `resLRd`. -/
@[simp, grind =]
theorem resLRd_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin mh) ℝ) :
    resLRd init dH lH =
      finFromCols
        (init.dA0ᵀ * resDHGH dH init.dG0 * init.l10)
        (finFromCols (init.dA0ᵀ * resDHG dH init.dG0 * lH) lH) := rfl

/-- Zero-padded selector block $\widehat{I}_{m^a} = [I_{m^a}, 0] \in \mathbb{R}^{m^a \times
(m^a + \mathrm{tail})}$. -/
def resHatI (ma tail : ℕ) : Matrix (Fin ma) (Fin (ma + tail)) ℝ :=
  finFromCols (1 : Matrix (Fin ma) (Fin ma) ℝ) 0

/-- Definitional unfolding of `resHatI`. -/
theorem resHatI_def (ma tail : ℕ) :
    resHatI ma tail = finFromCols (1 : Matrix (Fin ma) (Fin ma) ℝ) 0 := rfl

/-- Evaluation formula for `resHatI`. -/
@[simp, grind =]
theorem resHatI_apply (ma tail : ℕ) :
    resHatI ma tail = finFromCols (1 : Matrix (Fin ma) (Fin ma) ℝ) 0 := rfl

/-- Zero-padded coupling block
$\widehat{K}^{A^\top HG}_k = [(\widetilde{K}^{A^\top HG}_k)^\top, 0]$. -/
noncomputable def resHatKAtHG (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ :=
  finFromCols (resKAtHG init dH lH kH)ᵀ (0 : Matrix (Fin (ma + tail)) (Fin tail) ℝ)

/-- Definitional unfolding of `resHatKAtHG`. -/
theorem resHatKAtHG_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resHatKAtHG init dH lH kH =
      finFromCols (resKAtHG init dH lH kH)ᵀ (0 : Matrix (Fin (ma + tail)) (Fin tail) ℝ) := rfl

/-- Evaluation formula for `resHatKAtHG`. -/
@[simp, grind =]
theorem resHatKAtHG_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resHatKAtHG init dH lH kH =
      finFromCols (resKAtHG init dH lH kH)ᵀ (0 : Matrix (Fin (ma + tail)) (Fin tail) ℝ) := rfl

/-- Repaired deflated diagonal block $\widehat{K}^{A^\top HGHA}_k =
-K^H_k + \mathrm{diag}(\widetilde{K}^{A^\top HGHA}_k, 0)$ (using `-K^H_k` rather than `+K^H_k`
outside the leading $m^a \times m^a$ sub-block). -/
noncomputable def resHatKAtHGHA (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ :=
  -kH + finFromBlocks (resKAtHGHA init dH lH kH) (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0

/-- Definitional unfolding of `resHatKAtHGHA`. -/
theorem resHatKAtHGHA_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resHatKAtHGHA init dH lH kH =
      -kH + finFromBlocks (resKAtHGHA init dH lH kH) (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0 := rfl

/-- Evaluation formula for `resHatKAtHGHA`. -/
@[simp, grind =]
theorem resHatKAtHGHA_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resHatKAtHGHA init dH lH kH =
      -kH + finFromBlocks (resKAtHGHA init dH lH kH) (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0 := rfl

/-- Repaired deflated block kernel $K^{Rd}_k$ partitioned compatibly with `resLRd`. -/
noncomputable def resKRd (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    Matrix (Fin (ma + ((ma + tail) + (ma + tail))))
      (Fin (ma + ((ma + tail) + (ma + tail)))) ℝ :=
  finFromBlocks
    (0 : Matrix (Fin ma) (Fin ma) ℝ)
    (finFromCols (0 : Matrix (Fin ma) (Fin (ma + tail)) ℝ) (resHatI ma tail))
    (finFromRows (0 : Matrix (Fin (ma + tail)) (Fin ma) ℝ) (resHatI ma tail)ᵀ)
    (finFromBlocks
      (resKHtilde dH init.dG0 lH kH)
      (resHatKAtHG init dH lH kH)
      (resHatKAtHG init dH lH kH)ᵀ
      (resHatKAtHGHA init dH lH kH))

/-- Definitional unfolding of `resKRd`. -/
theorem resKRd_def (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resKRd init dH lH kH =
      finFromBlocks
        (0 : Matrix (Fin ma) (Fin ma) ℝ)
        (finFromCols (0 : Matrix (Fin ma) (Fin (ma + tail)) ℝ) (resHatI ma tail))
        (finFromRows (0 : Matrix (Fin (ma + tail)) (Fin ma) ℝ) (resHatI ma tail)ᵀ)
        (finFromBlocks
          (resKHtilde dH init.dG0 lH kH)
          (resHatKAtHG init dH lH kH)
          (resHatKAtHG init dH lH kH)ᵀ
          (resHatKAtHGHA init dH lH kH)) := rfl

/-- Evaluation formula for `resKRd`. -/
@[simp, grind =]
theorem resKRd_apply (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    resKRd init dH lH kH =
      finFromBlocks
        (0 : Matrix (Fin ma) (Fin ma) ℝ)
        (finFromCols (0 : Matrix (Fin ma) (Fin (ma + tail)) ℝ) (resHatI ma tail))
        (finFromRows (0 : Matrix (Fin (ma + tail)) (Fin ma) ℝ) (resHatI ma tail)ᵀ)
        (finFromBlocks
          (resKHtilde dH init.dG0 lH kH)
          (resHatKAtHG init dH lH kH)
          (resHatKAtHG init dH lH kH)ᵀ
          (resHatKAtHGHA init dH lH kH)) := rfl

/-- Top-left `ma × ma` block entries of `resHatKAtHGHA` equal
$\widetilde{K}^{A^\top HGHA}_k - K^H_k(1:m^a, 1:m^a)$. -/
theorem resHatKAtHGHA_topLeft (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ)
    (i j : Fin ma) :
    resHatKAtHGHA init dH lH kH (Fin.castAdd tail i) (Fin.castAdd tail j) =
      resKAtHGHA init dH lH kH i j - kH (Fin.castAdd tail i) (Fin.castAdd tail j) := by
  rw [resHatKAtHGHA_def, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : finSumFinEquiv.symm (Fin.castAdd tail i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have h2 : finSumFinEquiv.symm (Fin.castAdd tail j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  rw [h1, h2, Matrix.fromBlocks_apply₁₁]
  ring

/-- Outside the leading `ma × ma` block, every entry of `resHatKAtHGHA` equals `-kH i j`. -/
theorem resHatKAtHGHA_outside (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ) (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ)
    {i j : Fin (ma + tail)} (hij : ¬ ((i : ℕ) < ma ∧ (j : ℕ) < ma)) :
    resHatKAtHGHA init dH lH kH i j = -kH i j := by
  rw [resHatKAtHGHA_def, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have hzero : Matrix.fromBlocks (resKAtHGHA init dH lH kH) (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0 := by
    cases hi : finSumFinEquiv.symm i with
    | inl iL =>
      cases hj : finSumFinEquiv.symm j with
      | inl jL =>
        exfalso
        have hi' : i = finSumFinEquiv (Sum.inl iL) := finSumFinEquiv.symm_apply_eq.mp hi
        have hj' : j = finSumFinEquiv (Sum.inl jL) := finSumFinEquiv.symm_apply_eq.mp hj
        rw [hi', hj'] at hij
        exact hij ⟨iL.isLt, jL.isLt⟩
      | inr jR => rfl
    | inr iR =>
      cases hj : finSumFinEquiv.symm j <;> rfl
  rw [hzero, add_zero]

/-- Symmetry of `resHatKAtHGHA`. -/
theorem resHatKAtHGHA_isSymm (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ} {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ}
    (hdH : dH.IsSymm) (hkH : kH.IsSymm) (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH))) :
    (resHatKAtHGHA init dH lH kH).IsSymm := by
  rw [resHatKAtHGHA_def]
  have hdiag : (finFromBlocks (resKAtHGHA init dH lH kH)
      (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0).IsSymm := by
    have h := finFromBlocks_isSymm (B := (0 : Matrix (Fin ma) (Fin tail) ℝ))
      (resKAtHGHA_isSymm init hdH hkH huDG huKH) Matrix.isSymm_zero
    simpa only [Matrix.transpose_zero] using h
  exact hkH.neg.add hdiag

/-- Symmetry of `resKRd`. -/
theorem resKRd_isSymm (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ} {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ}
    (hdH : dH.IsSymm) (hkH : kH.IsSymm) (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH))) :
    (resKRd init dH lH kH).IsSymm := by
  rw [resKRd_def]
  have hbr : (finFromBlocks (resKHtilde dH init.dG0 lH kH) (resHatKAtHG init dH lH kH)
      (resHatKAtHG init dH lH kH)ᵀ (resHatKAtHGHA init dH lH kH)).IsSymm :=
    finFromBlocks_isSymm (resKHtilde_isSymm hdH init.dG0_isSymm hkH huDG huKH)
      (resHatKAtHGHA_isSymm init hdH hkH huDG huKH)
  have htr : (finFromCols (0 : Matrix (Fin ma) (Fin (ma + tail)) ℝ) (resHatI ma tail))ᵀ =
      finFromRows (0 : Matrix (Fin (ma + tail)) (Fin ma) ℝ) (resHatI ma tail)ᵀ := by
    rw [finFromCols_transpose, Matrix.transpose_zero]
  rw [← htr]
  exact finFromBlocks_isSymm Matrix.isSymm_zero hbr

private theorem finFromCols_eq_of_prefix {N ma tail : ℕ}
    (F₁ : Matrix (Fin N) (Fin ma) ℝ) (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ)
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = F₁ i j) :
    lH = finFromCols F₁ (Matrix.of fun i (j : Fin tail) ↦ lH i (Fin.natAdd ma j)) := by
  ext i c
  rw [finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases hc : finSumFinEquiv.symm c with
  | inl cL =>
    have hc' : c = finSumFinEquiv (Sum.inl cL) := finSumFinEquiv.symm_apply_eq.mp hc
    rw [hc']
    exact hlH i cL
  | inr cR =>
    have hc' : c = finSumFinEquiv (Sum.inr cR) := finSumFinEquiv.symm_apply_eq.mp hc
    rw [hc']
    rfl

/-- Exact equality between un-deflated and deflated low-rank residual products when
`lH = finFromCols init.l20 lHTail`. -/
theorem resLR_mul_resKR_eq_deflated_of_finFromCols (init : BandedLRInit N ma)
    (dH : Matrix (Fin N) (Fin N) ℝ) (lHTail : Matrix (Fin N) (Fin tail) ℝ)
    (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    let lH := finFromCols init.l20 lHTail
    resLR init dH lH * resKR init dH lH kH * (resLR init dH lH)ᵀ =
      resLRd init dH lH * resKRd init dH lH kH * (resLRd init dH lH)ᵀ := by
  intro lH
  have hhatI : resHatI ma tail * lHᵀ = init.l20ᵀ := by
    dsimp only [lH]
    rw [resHatI_def, finFromCols_transpose, finFromCols_mul_finFromRows, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hhatIT : lH * (resHatI ma tail)ᵀ = init.l20 := by
    dsimp only [lH]
    rw [resHatI_def, finFromCols_transpose, finFromCols_mul_finFromRows, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hhatK : resHatKAtHG init dH lH kH * lHᵀ = (resKAtHG init dH lH kH)ᵀ * init.l20ᵀ := by
    dsimp only [lH]
    rw [resHatKAtHG_def, finFromCols_transpose, finFromCols_mul_finFromRows, Matrix.zero_mul,
      add_zero]
  have hhatKT : lH * (resHatKAtHG init dH lH kH)ᵀ = init.l20 * resKAtHG init dH lH kH := by
    dsimp only [lH]
    rw [resHatKAtHG_def, finFromCols_transpose, finFromCols_mul_finFromRows, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.mul_zero, add_zero]
  have hhatAA : lH * resHatKAtHGHA init dH lH kH * lHᵀ =
      -(lH * kH * lHᵀ) + init.l20 * resKAtHGHA init dH lH kH * init.l20ᵀ := by
    rw [resHatKAtHGHA_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    dsimp only [lH]
    rw [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [resLR_def, resKR_def, resLRd_def, resKRd_def]
  simp only [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows,
    Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add]
  simp only [Matrix.mul_assoc, finFromCols_mul_finFromRows, Matrix.zero_mul, zero_add]
  have h1 : lH * (resHatI ma tail)ᵀ = init.l20 := hhatIT
  have h2 : resHatI ma tail * lHᵀ = init.l20ᵀ := hhatI
  have h3 : lH * (resHatKAtHG init dH lH kH)ᵀ = init.l20 * resKAtHG init dH lH kH := hhatKT
  have h4 : resHatKAtHG init dH lH kH * lHᵀ = (resKAtHG init dH lH kH)ᵀ * init.l20ᵀ := hhatK
  have h5 : lH * (resHatKAtHGHA init dH lH kH * lHᵀ) =
      -(lH * (kH * lHᵀ)) + init.l20 * (resKAtHGHA init dH lH kH * init.l20ᵀ) := by
    simpa only [Matrix.mul_assoc] using hhatAA
  rw [← Matrix.mul_assoc lH (resHatI ma tail)ᵀ, h1, h2,
    ← Matrix.mul_assoc lH (resHatKAtHG init dH lH kH)ᵀ, h3, h4, h5]
  simp only [Matrix.mul_assoc]
  abel

/-- Exact equality between un-deflated and deflated low-rank residual products under the column
prefix condition `lH(:, 1:ma) = init.l20`. -/
theorem resLR_mul_resKR_eq_deflated (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ)
    {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ} (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ)
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = init.l20 i j) :
    resLR init dH lH * resKR init dH lH kH * (resLR init dH lH)ᵀ =
      resLRd init dH lH * resKRd init dH lH kH * (resLRd init dH lH)ᵀ := by
  let lHTail : Matrix (Fin N) (Fin tail) ℝ := Matrix.of fun i j ↦ lH i (Fin.natAdd ma j)
  have heq : lH = finFromCols init.l20 lHTail := finFromCols_eq_of_prefix init.l20 lH hlH
  rw [heq]
  exact resLR_mul_resKR_eq_deflated_of_finFromCols init dH lHTail kH

/-- Deflated DARE residual decomposition under general symmetry and invertibility hypotheses. -/
theorem dareResidual_eq_resBand_add_resLRd (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ}
    {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ} (hdH : dH.IsSymm) (hkH : kH.IsSymm)
    (huDG : IsUnit (1 + init.dG0 * dH))
    (huKH : IsUnit (1 + kH * (lHᵀ * resDGHG dH init.dG0 * lH)))
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = init.l20 i j) :
    dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
      resBand init dH + resLRd init dH lH * resKRd init dH lH kH * (resLRd init dH lH)ᵀ := by
  rw [dareResidual_eq_resBand_add_resLR init lH hdH hkH huDG huKH,
    resLR_mul_resKR_eq_deflated init dH kH hlH]

/-- Positivity-driven deflated DARE residual decomposition under `lH(:, 1:ma) = init.l20`. -/
theorem dareResidual_eq_resBand_add_resLRd_of_posSemidef (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ}
    {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ}
    (hdH : dH.PosSemidef) (hdG0 : init.dG0.PosSemidef) (hkH : kH.IsSymm)
    (hHk : (dH + lH * kH * lHᵀ).PosSemidef)
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = init.l20 i j) :
    (resKRd init dH lH kH).IsSymm ∧
      dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
        resBand init dH + resLRd init dH lH * resKRd init dH lH kH * (resLRd init dH lH)ᵀ := by
  obtain ⟨huKH, huDG, _⟩ := res_isUnit_capacitance_of_posSemidef hdG0 hdH hHk
  exact ⟨resKRd_isSymm init hdH.isHermitian hkH huDG huKH,
    dareResidual_eq_resBand_add_resLRd init hdH.isHermitian hkH huDG huKH hlH⟩

/-- Exact deflated residual identity for step `k = 1` (`fsdaStepOne init`), where
`(fsdaStepOne init).lH = finFromCols init.l20 (fsdaDAtHGH ... * init.l10)` holds unconditionally.
-/
theorem fsdaStepOne_dareResidual_deflated (init : BandedLRInit N ma)
    (hu0 : IsUnit (1 + init.dG0 * init.dH0))
    (huDG : IsUnit (1 + init.dG0 * (fsdaStepOne init).dH))
    (huKH : IsUnit (1 + (fsdaStepOne init).kH *
      ((fsdaStepOne init).lHᵀ * resDGHG (fsdaStepOne init).dH init.dG0 * (fsdaStepOne init).lH))) :
    let s1 := fsdaStepOne init
    (resKRd init s1.dH s1.lH s1.kH).IsSymm ∧
      dareResidual init.toA init.toG init.toH s1.toH =
        resBand init s1.dH +
          resLRd init s1.dH s1.lH * resKRd init s1.dH s1.lH s1.kH * (resLRd init s1.dH s1.lH)ᵀ := by
  intro s1
  have hs1 : s1.IsSymmFactors := fsdaStepOne_isSymmFactors init hu0
  have hlH : s1.lH = finFromCols init.l20 (fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10) := rfl
  refine ⟨resKRd_isSymm init hs1.2.1 hs1.2.2.2 huDG huKH, ?_⟩
  rw [BandedLRState.toH_apply, dareResidual_eq_resBand_add_resLR init s1.lH hs1.2.1 hs1.2.2.2
    huDG huKH, hlH]
  exact congrArg (resBand init s1.dH + ·)
    (resLR_mul_resKR_eq_deflated_of_finFromCols init s1.dH _ s1.kH)

/-- Positivity-driven deflated residual decomposition at step `k = 1` (`fsdaStepOne init`). -/
theorem fsdaStepOne_dareResidual_deflated_of_posSemidef (init : BandedLRInit N ma)
    (hdG0 : init.dG0.PosSemidef) (hdH0 : init.dH0.PosSemidef) :
    let s1 := fsdaStepOne init
    IsUnit (1 + init.dG0 * s1.toH) ∧
      (resKRd init s1.dH s1.lH s1.kH).IsSymm ∧
      dareResidual init.toA init.toG init.toH s1.toH =
        resBand init s1.dH +
          resLRd init s1.dH s1.lH * resKRd init s1.dH s1.lH s1.kH * (resLRd init s1.dH s1.lH)ᵀ := by
  intro s1
  have hstep := fsdaStepOne_eq_sdaNext_of_posSemidef hdG0 hdH0
  dsimp only at hstep
  have hs1 : s1.IsSymmFactors := hstep.2.2.2.1
  have hdH1 : s1.dH.PosSemidef := hstep.2.2.2.2.2.1
  have hH1 : s1.toH.PosSemidef := hstep.2.2.2.2.2.2.2
  have hu0 := isUnit_one_add_mul_of_posSemidef hdG0 hdH0
  have hcap := res_isUnit_capacitance_of_posSemidef hdG0 hdH1
    (by simpa only [BandedLRState.toH_apply] using hH1)
  obtain ⟨hSym, hEq⟩ := fsdaStepOne_dareResidual_deflated init hu0 hcap.2.1 hcap.1
  exact ⟨by simpa only [BandedLRState.toH_apply] using hcap.2.2, hSym, hEq⟩

end DeflatedResidual

/-! ### 3. Pre-Termination and Termination Relative Residuals -/

section TerminationCriteria

private theorem l1OpNorm_zero {m n : ℕ} : (0 : Matrix (Fin m) (Fin n) ℝ).l1OpNorm = 0 := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  simp only [Matrix.zero_apply, nnNorm_zero, Finset.sum_const_zero]
  exact NNReal.coe_eq_zero.mpr (le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) bot_le)

private theorem l1OpNorm_pos_iff_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 < M.l1OpNorm ↔ M ≠ 0 := by
  constructor
  · intro hpos hzero
    rw [hzero, l1OpNorm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hij : ∃ i j, M i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext fun i j ↦ h i j)
    rcases hij with ⟨i, j, hij⟩
    have h1 : 0 < |M i j| := abs_pos.mpr hij
    have h2 : |M i j| ≤ M.l1OpNorm := by
      rw [Matrix.l1OpNorm_eq_sup_sum]
      have ha : ‖M i j‖₊ ≤ ∑ i' : Fin m, ‖M i' j‖₊ :=
        Finset.single_le_sum (f := fun i' : Fin m ↦ ‖M i' j‖₊) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      have hb : (∑ i' : Fin m, ‖M i' j‖₊) ≤
          Finset.univ.sup fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊ :=
        Finset.le_sup (f := fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊) (Finset.mem_univ j)
      simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (ha.trans hb)
    exact lt_of_lt_of_le h1 h2

variable {N : ℕ}

/-- Normalization denominator in the banded pre-termination criterion:
$\|D^H_0\|_1 + \|D^H_k\|_1 + \|D^A_0\|_1^2 \|D^H_k\|_1 / \|I + D^H_0 D^H_k\|_1$. -/
noncomputable def bandRelResDenom (dA0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  dH0.l1OpNorm + dH.l1OpNorm + dA0.l1OpNorm ^ 2 * dH.l1OpNorm / (1 + dH0 * dH).l1OpNorm

/-- Definitional unfolding of `bandRelResDenom`. -/
theorem bandRelResDenom_def (dA0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    bandRelResDenom dA0 dH0 dH =
      dH0.l1OpNorm + dH.l1OpNorm +
        dA0.l1OpNorm ^ 2 * dH.l1OpNorm / (1 + dH0 * dH).l1OpNorm := rfl

/-- Evaluation formula for `bandRelResDenom`. -/
@[simp, grind =]
theorem bandRelResDenom_apply (dA0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    bandRelResDenom dA0 dH0 dH =
      dH0.l1OpNorm + dH.l1OpNorm +
        dA0.l1OpNorm ^ 2 * dH.l1OpNorm / (1 + dH0 * dH).l1OpNorm := rfl

/-- Nonnegativity of `bandRelResDenom`. -/
theorem bandRelResDenom_nonneg (dA0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ bandRelResDenom dA0 dH0 dH := by
  rw [bandRelResDenom_apply]
  have h1 := dH0.l1OpNorm_nonneg
  have h2 := dH.l1OpNorm_nonneg
  have h3 := div_nonneg (mul_nonneg (sq_nonneg dA0.l1OpNorm) h2) (1 + dH0 * dH).l1OpNorm_nonneg
  linarith

/-- Strict positivity of `bandRelResDenom` whenever `dH0 ≠ 0` or `dH ≠ 0`. -/
theorem bandRelResDenom_pos (dA0 : Matrix (Fin N) (Fin N) ℝ)
    {dH0 dH : Matrix (Fin N) (Fin N) ℝ} (hne : dH0 ≠ 0 ∨ dH ≠ 0) :
    0 < bandRelResDenom dA0 dH0 dH := by
  rw [bandRelResDenom_apply]
  have h3 : 0 ≤ dA0.l1OpNorm ^ 2 * dH.l1OpNorm / (1 + dH0 * dH).l1OpNorm :=
    div_nonneg (mul_nonneg (sq_nonneg _) dH.l1OpNorm_nonneg) (1 + dH0 * dH).l1OpNorm_nonneg
  rcases hne with h0 | h1
  · have hp : 0 < dH0.l1OpNorm := (l1OpNorm_pos_iff_ne_zero dH0).mpr h0
    linarith [dH.l1OpNorm_nonneg]
  · have hp : 0 < dH.l1OpNorm := (l1OpNorm_pos_iff_ne_zero dH).mpr h1
    linarith [dH0.l1OpNorm_nonneg]

/-- Positivity of both `(1 + dH0 * dH).l1OpNorm` and `bandRelResDenom` when `dH0, dH` are
positive semidefinite and at least one is nonzero. -/
theorem bandRelResDenom_pos_of_posSemidef (dA0 : Matrix (Fin N) (Fin N) ℝ)
    {dH0 dH : Matrix (Fin N) (Fin N) ℝ} (hdH0 : dH0.PosSemidef) (hdH : dH.PosSemidef)
    (hne : dH0 ≠ 0 ∨ dH ≠ 0) :
    0 < (1 + dH0 * dH).l1OpNorm ∧ 0 < bandRelResDenom dA0 dH0 dH := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exfalso
      rcases hne with h0 | h1
      · exact h0 (by ext i; exact Fin.elim0 i)
      · exact h1 (by ext i; exact Fin.elim0 i)
    · exact hpos
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hu : IsUnit (1 + dH0 * dH) := isUnit_one_add_mul_of_posSemidef hdH0 hdH
  have h1ne : 1 + dH0 * dH ≠ 0 := hu.ne_zero
  exact ⟨(l1OpNorm_pos_iff_ne_zero _).mpr h1ne, bandRelResDenom_pos dA0 hne⟩

/-- Banded relative residual $\mathrm{B\_RRes} = \|D^R_k\|_1 / \mathrm{bandRelResDenom}$. -/
noncomputable def bandRelResNorm (dA0 dG0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (dareResidual dA0 dG0 dH0 dH).l1OpNorm / bandRelResDenom dA0 dH0 dH

/-- Definitional unfolding of `bandRelResNorm`. -/
theorem bandRelResNorm_def (dA0 dG0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    bandRelResNorm dA0 dG0 dH0 dH =
      (dareResidual dA0 dG0 dH0 dH).l1OpNorm / bandRelResDenom dA0 dH0 dH := rfl

/-- Evaluation formula for `bandRelResNorm`. -/
@[simp, grind =]
theorem bandRelResNorm_apply (dA0 dG0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    bandRelResNorm dA0 dG0 dH0 dH =
      (dareResidual dA0 dG0 dH0 dH).l1OpNorm / bandRelResDenom dA0 dH0 dH := rfl

/-- On `init : BandedLRInit N ma`, `bandRelResNorm` has numerator `(resBand init dH).l1OpNorm`. -/
theorem bandRelResNorm_init_eq {ma : ℕ} (init : BandedLRInit N ma) (dH : Matrix (Fin N) (Fin N) ℝ) :
    bandRelResNorm init.dA0 init.dG0 init.dH0 dH =
      (resBand init dH).l1OpNorm / bandRelResDenom init.dA0 init.dH0 dH := by
  rw [bandRelResNorm_apply, resBand_eq_dareResidual]

/-- Nonnegativity of `bandRelResNorm`. -/
theorem bandRelResNorm_nonneg (dA0 dG0 dH0 dH : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ bandRelResNorm dA0 dG0 dH0 dH :=
  div_nonneg (dareResidual dA0 dG0 dH0 dH).l1OpNorm_nonneg (bandRelResDenom_nonneg dA0 dH0 dH)

/-- Guarded characterization of the pre-termination inequality `bandRelResNorm ≤ ε`. -/
theorem bandRelResNorm_le_iff (dA0 dG0 : Matrix (Fin N) (Fin N) ℝ)
    {dH0 dH : Matrix (Fin N) (Fin N) ℝ} (hne : dH0 ≠ 0 ∨ dH ≠ 0) (ε : ℝ) :
    bandRelResNorm dA0 dG0 dH0 dH ≤ ε ↔
      (dareResidual dA0 dG0 dH0 dH).l1OpNorm ≤ ε * bandRelResDenom dA0 dH0 dH := by
  rw [bandRelResNorm_apply]
  exact div_le_iff₀ (bandRelResDenom_pos dA0 hne)

/-- Banded residual norm bound implied by `bandRelResNorm dA0 dG0 dH0 dH ≤ ε`. -/
theorem l1OpNorm_resBand_le_of_bandRelResNorm_le (dA0 dG0 : Matrix (Fin N) (Fin N) ℝ)
    {dH0 dH : Matrix (Fin N) (Fin N) ℝ} (hne : dH0 ≠ 0 ∨ dH ≠ 0)
    {ε : ℝ} (hε : bandRelResNorm dA0 dG0 dH0 dH ≤ ε) :
    (dareResidual dA0 dG0 dH0 dH).l1OpNorm ≤ ε * bandRelResDenom dA0 dH0 dH :=
  (bandRelResNorm_le_iff dA0 dG0 hne ε).mp hε

/-- Exact solution sanity check: if `dareResidual dA0 dG0 dH0 dH = 0`, then `bandRelResNorm = 0`.
-/
theorem bandRelResNorm_eq_zero_of_dareResidual_eq_zero {dA0 dG0 dH0 dH : Matrix (Fin N) (Fin N) ℝ}
    (hres : dareResidual dA0 dG0 dH0 dH = 0) :
    bandRelResNorm dA0 dG0 dH0 dH = 0 := by
  rw [bandRelResNorm_apply, hres, l1OpNorm_zero, zero_div]

/-- Initial-iterate sanity check: at `dH = 0` with `dH0 ≠ 0`, `bandRelResNorm dA0 dG0 dH0 0 = 1`.
-/
theorem bandRelResNorm_zero_right (dA0 dG0 : Matrix (Fin N) (Fin N) ℝ)
    {dH0 : Matrix (Fin N) (Fin N) ℝ} (hdH0 : dH0 ≠ 0) :
    bandRelResNorm dA0 dG0 dH0 0 = 1 := by
  have hnum : dareResidual dA0 dG0 dH0 0 = dH0 := by
    rw [dareResidual_apply]
    simp
  have hden : bandRelResDenom dA0 dH0 0 = dH0.l1OpNorm := by
    rw [bandRelResDenom_apply, l1OpNorm_zero]
    simp
  rw [bandRelResNorm_apply, hnum, hden, div_self ((l1OpNorm_pos_iff_ne_zero dH0).mpr hdH0).ne']

section FrobeniusTermination

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm equals the trace `(Aᵀ * A).trace`. -/
theorem frobNorm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsum]
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Orthogonal left-multiplication invariance: if `Qᵀ * Q = 1`, then `‖Q * M‖ = ‖M‖` in the
Frobenius norm. -/
theorem frobNorm_orth_mul {r m : ℕ} {Q : Matrix (Fin N) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin r) (Fin m) ℝ) : ‖Q * M‖ = ‖M‖ := by
  have hsq : ‖Q * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobNorm_sq_eq_trace_transpose_mul, frobNorm_sq_eq_trace_transpose_mul,
      Matrix.transpose_mul]
    have hmul : Mᵀ * Qᵀ * (Q * M) = Mᵀ * M := by
      calc Mᵀ * Qᵀ * (Q * M) = Mᵀ * (Qᵀ * Q) * M := by simp only [Matrix.mul_assoc]
        _ = Mᵀ * M := by rw [hQ, Matrix.mul_one]
    rw [hmul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal right-multiplication invariance: if `Qᵀ * Q = 1`, then `‖M * Qᵀ‖ = ‖M‖` in the
Frobenius norm. -/
theorem frobNorm_mul_orth_transpose {r m : ℕ} {Q : Matrix (Fin N) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin m) (Fin r) ℝ) : ‖M * Qᵀ‖ = ‖M‖ := by
  calc ‖M * Qᵀ‖ = ‖(M * Qᵀ)ᵀ‖ := (Matrix.frobenius_norm_transpose _).symm
    _ = ‖Q * Mᵀ‖ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = ‖Mᵀ‖ := frobNorm_orth_mul hQ Mᵀ
    _ = ‖M‖ := Matrix.frobenius_norm_transpose M

/-- Orthogonal congruence invariance: if `Qᵀ * Q = 1`, then `‖Q * M * Qᵀ‖ = ‖M‖` in the
Frobenius norm. -/
theorem frobNorm_orth_conj {r : ℕ} {Q : Matrix (Fin N) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin r) (Fin r) ℝ) : ‖Q * M * Qᵀ‖ = ‖M‖ := by
  rw [frobNorm_mul_orth_transpose hQ (Q * M), frobNorm_orth_mul hQ M]

/-- Low-rank relative residual $\mathrm{LR\_RRes} =
\|U^R_k K^{Rd}_k (U^R_k)^\top\|_F / (\|U^R_k\|_F^2 \|K^{Rd}_k\|_F)$. -/
noncomputable def lrRelResNorm {r m : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖U * K * Uᵀ‖ / (‖U‖ ^ 2 * ‖K‖)

/-- Definitional unfolding of `lrRelResNorm`. -/
theorem lrRelResNorm_def {r m : ℕ} (U : Matrix (Fin r) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    lrRelResNorm U K = ‖U * K * Uᵀ‖ / (‖U‖ ^ 2 * ‖K‖) := rfl

/-- Evaluation formula for `lrRelResNorm`. -/
@[simp, grind =]
theorem lrRelResNorm_apply {r m : ℕ} (U : Matrix (Fin r) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    lrRelResNorm U K = ‖U * K * Uᵀ‖ / (‖U‖ ^ 2 * ‖K‖) := rfl

/-- Nonnegativity of `lrRelResNorm`. -/
theorem lrRelResNorm_nonneg {r m : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ lrRelResNorm U K :=
  div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))

/-- Universal submultiplicative upper bound `lrRelResNorm U K ≤ 1` in the Frobenius norm. -/
theorem lrRelResNorm_le_one {r m : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) : lrRelResNorm U K ≤ 1 := by
  rw [lrRelResNorm_apply]
  have hmul : ‖U * K * Uᵀ‖ ≤ ‖U‖ ^ 2 * ‖K‖ := by
    calc ‖U * K * Uᵀ‖ ≤ ‖U * K‖ * ‖Uᵀ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖U‖ * ‖K‖) * ‖Uᵀ‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul U K)
          (norm_nonneg _)
      _ = ‖U‖ ^ 2 * ‖K‖ := by rw [Matrix.frobenius_norm_transpose]; ring
  exact div_le_one_of_le₀ hmul (mul_nonneg (sq_nonneg _) (norm_nonneg _))

/-- Guarded denominator positivity for `lrRelResNorm` when `U ≠ 0` and `K ≠ 0`. -/
theorem lrRelResNorm_denom_pos {r m : ℕ} {U : Matrix (Fin r) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hU : U ≠ 0) (hK : K ≠ 0) :
    0 < ‖U‖ ^ 2 * ‖K‖ :=
  mul_pos (pow_pos (norm_pos_iff.mpr hU) 2) (norm_pos_iff.mpr hK)

/-- Guarded characterization of `lrRelResNorm U K ≤ ε` when `U ≠ 0` and `K ≠ 0`. -/
theorem lrRelResNorm_le_iff {r m : ℕ} {U : Matrix (Fin r) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hU : U ≠ 0) (hK : K ≠ 0) (ε : ℝ) :
    lrRelResNorm U K ≤ ε ↔ ‖U * K * Uᵀ‖ ≤ ε * (‖U‖ ^ 2 * ‖K‖) := by
  rw [lrRelResNorm_apply]
  exact div_le_iff₀ (lrRelResNorm_denom_pos hU hK)

/-- Low-rank norm bound implied by `lrRelResNorm U K ≤ ε` (for any `U, K` when `0 ≤ ε`, or
guarded by `U ≠ 0`, `K ≠ 0` for arbitrary `ε`). -/
theorem frobNorm_mul_kernel_le_of_lrRelResNorm_le {r m : ℕ} {U : Matrix (Fin r) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hU : U ≠ 0) (hK : K ≠ 0) {ε : ℝ}
    (hε : lrRelResNorm U K ≤ ε) :
    ‖U * K * Uᵀ‖ ≤ ε * (‖U‖ ^ 2 * ‖K‖) :=
  (lrRelResNorm_le_iff hU hK ε).mp hε

/-- QR compression invariance and truncation bound for $L = Q U + \widetilde{Q} \widetilde{U}$
with orthonormal columns $Q^\top Q = I$, $\widetilde{Q}^\top \widetilde{Q} = I$. -/
theorem frobNorm_qr_compressed_residual {m r rt : ℕ}
    {L : Matrix (Fin N) (Fin m) ℝ} {Q : Matrix (Fin N) (Fin r) ℝ}
    {U : Matrix (Fin r) (Fin m) ℝ} {Qt : Matrix (Fin N) (Fin rt) ℝ}
    {Ut : Matrix (Fin rt) (Fin m) ℝ} (K : Matrix (Fin m) (Fin m) ℝ)
    (hL : L = Q * U + Qt * Ut) (hQ : Qᵀ * Q = 1) (hQt : Qtᵀ * Qt = 1) :
    ‖Q * (U * K * Uᵀ) * Qᵀ‖ = ‖U * K * Uᵀ‖ ∧
      ‖L * K * Lᵀ - Q * (U * K * Uᵀ) * Qᵀ‖ ≤ ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) ∧
      ‖L * K * Lᵀ‖ ≤ ‖U * K * Uᵀ‖ + ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) := by
  have h1 : ‖Q * (U * K * Uᵀ) * Qᵀ‖ = ‖U * K * Uᵀ‖ := frobNorm_orth_conj hQ (U * K * Uᵀ)
  have hL_norm : ‖L‖ ≤ ‖U‖ + ‖Ut‖ := by
    calc ‖L‖ = ‖Q * U + Qt * Ut‖ := by rw [hL]
      _ ≤ ‖Q * U‖ + ‖Qt * Ut‖ := norm_add_le _ _
      _ = ‖U‖ + ‖Ut‖ := by rw [frobNorm_orth_mul hQ U, frobNorm_orth_mul hQt Ut]
  have hdiff : L * K * Lᵀ - Q * (U * K * Uᵀ) * Qᵀ =
      Qt * Ut * K * Lᵀ + Q * U * K * (Qt * Ut)ᵀ := by
    rw [hL, Matrix.transpose_add, Matrix.transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_mul, Matrix.mul_assoc]
    abel
  have ht1 : ‖Qt * Ut * K * Lᵀ‖ ≤ ‖Ut‖ * ‖K‖ * (‖U‖ + ‖Ut‖) := by
    calc ‖Qt * Ut * K * Lᵀ‖ ≤ ‖Qt * (Ut * K)‖ * ‖Lᵀ‖ := by
          rw [Matrix.mul_assoc Qt Ut K]
          exact Matrix.frobenius_norm_mul _ _
      _ = ‖Ut * K‖ * ‖L‖ := by rw [frobNorm_orth_mul hQt (Ut * K), Matrix.frobenius_norm_transpose]
      _ ≤ (‖Ut‖ * ‖K‖) * (‖U‖ + ‖Ut‖) :=
          mul_le_mul (Matrix.frobenius_norm_mul Ut K) hL_norm (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ht2 : ‖Q * U * K * (Qt * Ut)ᵀ‖ ≤ ‖Ut‖ * ‖K‖ * ‖U‖ := by
    calc ‖Q * U * K * (Qt * Ut)ᵀ‖
        ≤ ‖Q * (U * K)‖ * ‖(Qt * Ut)ᵀ‖ := by
          rw [Matrix.mul_assoc Q U K]
          exact Matrix.frobenius_norm_mul _ _
      _ = ‖U * K‖ * ‖Ut‖ := by
          rw [frobNorm_orth_mul hQ (U * K), Matrix.frobenius_norm_transpose,
            frobNorm_orth_mul hQt Ut]
      _ ≤ (‖U‖ * ‖K‖) * ‖Ut‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul U K) (norm_nonneg _)
      _ = ‖Ut‖ * ‖K‖ * ‖U‖ := by ring
  have h2 : ‖L * K * Lᵀ - Q * (U * K * Uᵀ) * Qᵀ‖ ≤ ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) := by
    rw [hdiff]
    calc ‖Qt * Ut * K * Lᵀ + Q * U * K * (Qt * Ut)ᵀ‖
        ≤ ‖Qt * Ut * K * Lᵀ‖ + ‖Q * U * K * (Qt * Ut)ᵀ‖ := norm_add_le _ _
      _ ≤ ‖Ut‖ * ‖K‖ * (‖U‖ + ‖Ut‖) + ‖Ut‖ * ‖K‖ * ‖U‖ := add_le_add ht1 ht2
      _ = ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) := by ring
  have h3 : ‖L * K * Lᵀ‖ ≤ ‖U * K * Uᵀ‖ + ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) := by
    calc ‖L * K * Lᵀ‖
        = ‖Q * (U * K * Uᵀ) * Qᵀ + (L * K * Lᵀ - Q * (U * K * Uᵀ) * Qᵀ)‖ := by
          congr 1; abel
      _ ≤ ‖Q * (U * K * Uᵀ) * Qᵀ‖ + ‖L * K * Lᵀ - Q * (U * K * Uᵀ) * Qᵀ‖ := norm_add_le _ _
      _ ≤ ‖U * K * Uᵀ‖ + ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) := by rw [h1]; exact add_le_add le_rfl h2
  exact ⟨h1, h2, h3⟩

/-- Bridge bound `‖M‖_F ≤ √N * M.l1OpNorm` on `Matrix (Fin N) (Fin N) ℝ`. -/
theorem frobNorm_le_sqrt_mul_l1OpNorm (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖M‖ ≤ Real.sqrt (N : ℝ) * M.l1OpNorm := by
  have hcol_sum : ∀ j : Fin N, ∑ i : Fin N, |M i j| ≤ M.l1OpNorm := fun j ↦ by
    rw [Matrix.l1OpNorm_eq_sup_sum]
    have hs : ∑ i : Fin N, |M i j| = ↑(∑ i : Fin N, ‖M i j‖₊) := by
      simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    rw [hs]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun c : Fin N ↦ ∑ i : Fin N, ‖M i c‖₊) (Finset.mem_univ j))
  have hcol_sq : ∀ j : Fin N, ∑ i : Fin N, (M i j) ^ 2 ≤ M.l1OpNorm ^ 2 := fun j ↦ by
    calc ∑ i : Fin N, (M i j) ^ 2
        = ∑ i : Fin N, |M i j| * |M i j| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
      _ ≤ ∑ i : Fin N, |M i j| * ∑ k : Fin N, |M k j| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k j)) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = (∑ i : Fin N, |M i j|) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ M.l1OpNorm ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hcol_sum j) 2
  have hsum_sq : ‖M‖ ^ 2 ≤ (N : ℝ) * M.l1OpNorm ^ 2 := by
    have hpow : ‖M‖ ^ 2 = ∑ j : Fin N, ∑ i : Fin N, (M i j) ^ 2 := by
      rw [frobNorm_sq_eq_trace_transpose_mul, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    rw [hpow]
    calc ∑ j : Fin N, ∑ i : Fin N, (M i j) ^ 2
        ≤ ∑ _j : Fin N, M.l1OpNorm ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol_sq j
      _ = (N : ℝ) * M.l1OpNorm ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (Real.le_sqrt_of_sq_le hsum_sq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq M.l1OpNorm_nonneg])

private theorem frobNorm_band_add_qr_le {ma m r rt : ℕ} (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} {L : Matrix (Fin N) (Fin m) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin N) (Fin r) ℝ} {U : Matrix (Fin r) (Fin m) ℝ}
    {Qt : Matrix (Fin N) (Fin rt) ℝ} {Ut : Matrix (Fin rt) (Fin m) ℝ}
    (hQR : L = Q * U + Qt * Ut) (hQ : Qᵀ * Q = 1) (hQt : Qtᵀ * Qt = 1)
    (hne : init.dH0 ≠ 0 ∨ dH ≠ 0) (hU : U ≠ 0) (hK : K ≠ 0)
    {εb εl τr : ℝ} (hb : bandRelResNorm init.dA0 init.dG0 init.dH0 dH ≤ εb)
    (hlr : lrRelResNorm U K ≤ εl) (hUt : ‖Ut‖ ≤ τr) :
    ‖resBand init dH + L * K * Lᵀ‖ ≤
      Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
        εl * (‖U‖ ^ 2 * ‖K‖) + τr * ‖K‖ * (2 * ‖U‖ + τr) := by
  have hb_l1 : (resBand init dH).l1OpNorm ≤ εb * bandRelResDenom init.dA0 init.dH0 dH := by
    rw [resBand_eq_dareResidual]; exact (bandRelResNorm_le_iff init.dA0 init.dG0 hne εb).mp hb
  have hb_frob :
      ‖resBand init dH‖ ≤ Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH :=
    (frobNorm_le_sqrt_mul_l1OpNorm _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb_l1 (Real.sqrt_nonneg _))
  have hqr := (frobNorm_qr_compressed_residual K hQR hQ hQt).2.2
  have hlr_le : ‖U * K * Uᵀ‖ ≤ εl * (‖U‖ ^ 2 * ‖K‖) :=
    frobNorm_mul_kernel_le_of_lrRelResNorm_le hU hK hlr
  have hτ_nn : 0 ≤ τr := (norm_nonneg Ut).trans hUt
  have herr_le : ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖) ≤ τr * ‖K‖ * (2 * ‖U‖ + τr) := by gcongr
  calc ‖resBand init dH + L * K * Lᵀ‖ ≤ ‖resBand init dH‖ + ‖L * K * Lᵀ‖ := norm_add_le _ _
    _ ≤ Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
          (‖U * K * Uᵀ‖ + ‖Ut‖ * ‖K‖ * (2 * ‖U‖ + ‖Ut‖)) := add_le_add hb_frob hqr
    _ ≤ Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
          (εl * (‖U‖ ^ 2 * ‖K‖) + τr * ‖K‖ * (2 * ‖U‖ + τr)) :=
        add_le_add le_rfl (add_le_add hlr_le herr_le)
    _ = Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
          εl * (‖U‖ ^ 2 * ‖K‖) + τr * ‖K‖ * (2 * ‖U‖ + τr) := by ring

/-- Combined end-to-end Frobenius residual bound at FSDA termination under banded pre-termination
(`bandRelResNorm ≤ εb`), deflated low-rank QR truncation (`‖Ut‖ ≤ τr`), and low-rank termination
(`lrRelResNorm ≤ εl`). -/
theorem dareResidual_frobNorm_le_of_termination {ma tail r rt : ℕ} (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ}
    {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ}
    (hdH : dH.PosSemidef) (hdG0 : init.dG0.PosSemidef) (hkH : kH.IsSymm)
    (hHk : (dH + lH * kH * lHᵀ).PosSemidef)
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = init.l20 i j)
    {Q : Matrix (Fin N) (Fin r) ℝ} {U : Matrix (Fin r) (Fin (ma + ((ma + tail) + (ma + tail)))) ℝ}
    {Qt : Matrix (Fin N) (Fin rt) ℝ}
    {Ut : Matrix (Fin rt) (Fin (ma + ((ma + tail) + (ma + tail)))) ℝ}
    (hQR : resLRd init dH lH = Q * U + Qt * Ut) (hQ : Qᵀ * Q = 1) (hQt : Qtᵀ * Qt = 1)
    (hne : init.dH0 ≠ 0 ∨ dH ≠ 0) (hU : U ≠ 0) (hK : resKRd init dH lH kH ≠ 0)
    {εb εl τr : ℝ} (hb : bandRelResNorm init.dA0 init.dG0 init.dH0 dH ≤ εb)
    (hlr : lrRelResNorm U (resKRd init dH lH kH) ≤ εl) (hUt : ‖Ut‖ ≤ τr) :
    ‖dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ)‖ ≤
      Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
        εl * (‖U‖ ^ 2 * ‖resKRd init dH lH kH‖) +
        τr * ‖resKRd init dH lH kH‖ * (2 * ‖U‖ + τr) := by
  rw [(dareResidual_eq_resBand_add_resLRd_of_posSemidef init hdH hdG0 hkH hHk hlH).2]
  exact frobNorm_band_add_qr_le init hQR hQ hQt hne hU hK hb hlr hUt

/-- Combined end-to-end Frobenius residual bound at FSDA termination for arbitrary step `k ≥ 1`
(including `k ≥ 2` after deflation and PTC) using QR of the un-shifted factor `resLR` and
kernel `resKR`, requiring zero column-shift prefix hypothesis on `lH`. -/
theorem dareResidual_frobNorm_le_of_unshifted_termination {ma mh r rt : ℕ}
    (init : BandedLRInit N ma) {dH : Matrix (Fin N) (Fin N) ℝ}
    {lH : Matrix (Fin N) (Fin mh) ℝ} {kH : Matrix (Fin mh) (Fin mh) ℝ}
    (hdH : dH.PosSemidef) (hdG0 : init.dG0.PosSemidef) (hkH : kH.IsSymm)
    (hHk : (dH + lH * kH * lHᵀ).PosSemidef)
    {Q : Matrix (Fin N) (Fin r) ℝ} {U : Matrix (Fin r) (Fin ((ma + ma) + (mh + mh))) ℝ}
    {Qt : Matrix (Fin N) (Fin rt) ℝ} {Ut : Matrix (Fin rt) (Fin ((ma + ma) + (mh + mh))) ℝ}
    (hQR : resLR init dH lH = Q * U + Qt * Ut) (hQ : Qᵀ * Q = 1) (hQt : Qtᵀ * Qt = 1)
    (hne : init.dH0 ≠ 0 ∨ dH ≠ 0) (hU : U ≠ 0) (hK : resKR init dH lH kH ≠ 0)
    {εb εl τr : ℝ} (hb : bandRelResNorm init.dA0 init.dG0 init.dH0 dH ≤ εb)
    (hlr : lrRelResNorm U (resKR init dH lH kH) ≤ εl) (hUt : ‖Ut‖ ≤ τr) :
    ‖dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ)‖ ≤
      Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 dH +
        εl * (‖U‖ ^ 2 * ‖resKR init dH lH kH‖) +
        τr * ‖resKR init dH lH kH‖ * (2 * ‖U‖ + τr) := by
  rw [(dareResidual_eq_resBand_add_resLR_of_posSemidef init lH hdH hdG0 hkH hHk).2.2.2.2]
  exact frobNorm_band_add_qr_le init hQR hQ hQt hne hU hK hb hlr hUt

end FrobeniusTermination

end TerminationCriteria

/-! ### 4. Non-Degenerate `Fin 4` Witness Instantiations -/

section WitnessInstantiation

private theorem finFourWitness_psd :
    finFourWitnessInit.dG0.PosSemidef ∧ finFourWitnessInit.dH0.PosSemidef := by
  have hw := finFourWitnessInit_nondegenerate
  exact ⟨by rw [← BandedLRInit.toG_apply]; exact hw.2.1.posSemidef,
    by rw [← BandedLRInit.toH_apply]; exact hw.2.2.1.posSemidef⟩

private theorem finFourWitness_dH0_ne_zero : finFourWitnessInit.dH0 ≠ 0 := by
  intro h0
  have h01 := finFourWitnessInit_nondegenerate.2.2.2.2.1
  apply h01
  rw [BandedLRInit.toH_apply, h0]
  rfl

private theorem finFourWitness_l20_ne_zero : finFourWitnessInit.l20 ≠ 0 := by
  intro hl
  have hne := finFourWitnessInit_nondegenerate.2.2.2.2.2
  apply hne
  rw [BandedLRInit.toA_apply, hl, Matrix.transpose_zero, Matrix.mul_zero, add_zero]

/-- Concrete step-`1` (`k = 1`) residual decomposition, deflated residual verification, kernel
symmetries, and non-degeneracy checks on `finFourWitnessInit`. -/
theorem finFourWitness_stepOne_residual :
    let s1 := fsdaStepOne finFourWitnessInit
    let d := bandRelResDenom finFourWitnessInit.dA0 finFourWitnessInit.dH0 s1.dH
    IsUnit (1 + finFourWitnessInit.dG0 * s1.toH) ∧
      (resKR finFourWitnessInit s1.dH s1.lH s1.kH).IsSymm ∧
      (resKRd finFourWitnessInit s1.dH s1.lH s1.kH).IsSymm ∧
      dareResidual finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH s1.toH =
        resBand finFourWitnessInit s1.dH +
          resLR finFourWitnessInit s1.dH s1.lH * resKR finFourWitnessInit s1.dH s1.lH s1.kH *
            (resLR finFourWitnessInit s1.dH s1.lH)ᵀ ∧
      dareResidual finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH s1.toH =
        resBand finFourWitnessInit s1.dH +
          resLRd finFourWitnessInit s1.dH s1.lH * resKRd finFourWitnessInit s1.dH s1.lH s1.kH *
            (resLRd finFourWitnessInit s1.dH s1.lH)ᵀ ∧
      0 < (1 + finFourWitnessInit.dH0 * s1.dH).l1OpNorm ∧
      0 < d ∧
      resLRd finFourWitnessInit s1.dH s1.lH ≠ 0 ∧
      resKRd finFourWitnessInit s1.dH s1.lH s1.kH ≠ 0 ∧
      lrRelResNorm (resLRd finFourWitnessInit s1.dH s1.lH)
        (resKRd finFourWitnessInit s1.dH s1.lH s1.kH) ≤ 1 := by
  intro s1 d
  rcases finFourWitness_psd with ⟨hdG0, hdH0⟩
  have h1 := fsdaStepOne_eq_sdaNext_of_posSemidef hdG0 hdH0
  dsimp only at h1
  have hs1 : s1.IsSymmFactors := h1.2.2.2.1
  have hdH1 : s1.dH.PosSemidef := h1.2.2.2.2.2.1
  have hH1 : s1.toH.PosSemidef := h1.2.2.2.2.2.2.2
  have hfact := BandedLRState.dareResidual_eq_resBand_add_resLR_of_posSemidef
    finFourWitnessInit s1 hs1 hdH1 hdG0 hH1
  have hdef := fsdaStepOne_dareResidual_deflated_of_posSemidef finFourWitnessInit hdG0 hdH0
  dsimp only at hdef
  have hden := bandRelResDenom_pos_of_posSemidef finFourWitnessInit.dA0 hdH0 hdH1
    (Or.inl finFourWitness_dH0_ne_zero)
  have hLRd_ne : resLRd finFourWitnessInit s1.dH s1.lH ≠ 0 := by
    intro h0
    apply finFourWitness_l20_ne_zero
    ext i j
    let j4 : Fin (2 + 2) := finSumFinEquiv (Sum.inl j)
    let col : Fin (2 + (4 + 4)) := finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j4)))
    have hc := congrFun (congrFun h0 i) col
    dsimp only [col, j4] at hc
    rw [resLRd_def, finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at hc
    simp only [Matrix.fromCols_apply_inr, finFromCols_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply] at hc
    have hlH : s1.lH = finFromCols finFourWitnessInit.l20
        (fsdaDAtHGH finFourWitnessInit.dA0 finFourWitnessInit.dG0 finFourWitnessInit.dH0 *
          finFourWitnessInit.l10) := rfl
    rw [hlH, finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.fromCols_apply_inl] at hc
    exact hc
  have hKRd_ne : resKRd finFourWitnessInit s1.dH s1.lH s1.kH ≠ 0 := by
    intro h0
    let r0 : Fin (2 + (4 + 4)) := finSumFinEquiv (Sum.inl 0)
    let j4 : Fin (2 + 2) := finSumFinEquiv (Sum.inl 0)
    let c0 : Fin (2 + (4 + 4)) := finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j4)))
    have hc := congrFun (congrFun h0 r0) c0
    dsimp only [r0, c0, j4] at hc
    rw [resKRd_def, finFromBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
      finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.fromCols_apply_inr, resHatI_def, finFromCols_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.fromCols_apply_inl, Matrix.one_apply_eq] at hc
    exact one_ne_zero hc
  exact ⟨hfact.1, hfact.2.2.2.1, hdef.2.1, hfact.2.2.2.2, hdef.2.2, hden.1, hden.2,
    hLRd_ne, hKRd_ne, lrRelResNorm_le_one _ _⟩

/-- Concrete step-`2` (`k = 2`) and all-step (`k : ℕ`) residual decomposition verification on
`finFourWitnessInit` along `fsdaStateSeq finFourWitnessInit k`. -/
theorem finFourWitness_fsdaStateSeq_residual (k : ℕ) :
    let sk := fsdaStateSeq finFourWitnessInit k
    IsUnit (1 + finFourWitnessInit.dG0 * sk.toH) ∧
      (resKR finFourWitnessInit sk.dH sk.lH sk.kH).IsSymm ∧
      dareResidual finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH sk.toH =
        resBand finFourWitnessInit sk.dH +
          resLR finFourWitnessInit sk.dH sk.lH * resKR finFourWitnessInit sk.dH sk.lH sk.kH *
            (resLR finFourWitnessInit sk.dH sk.lH)ᵀ ∧
      0 < (1 + finFourWitnessInit.dH0 * sk.dH).l1OpNorm ∧
      0 < bandRelResDenom finFourWitnessInit.dA0 finFourWitnessInit.dH0 sk.dH := by
  intro sk
  rcases finFourWitness_psd with ⟨hdG0, hdH0⟩
  have hk := fsdaStateSeq_eq_sdaSeq_of_posSemidef hdG0 hdH0 k
  dsimp only at hk
  have hS : sk.IsSymmFactors := hk.2.2.2.2.2.2.1
  have hdHk : sk.dH.PosSemidef := hk.2.2.2.2.2.2.2.2.1
  have hHk : sk.toH.PosSemidef := hk.2.2.2.2.2.2.2.2.2.2
  have hfact := BandedLRState.dareResidual_eq_resBand_add_resLR_of_posSemidef
    finFourWitnessInit sk hS hdHk hdG0 hHk
  have hden := bandRelResDenom_pos_of_posSemidef finFourWitnessInit.dA0 hdH0 hdHk
    (Or.inl finFourWitness_dH0_ne_zero)
  exact ⟨hfact.1, hfact.2.2.2.1, hfact.2.2.2.2, hden.1, hden.2⟩

end WitnessInstantiation

end Papers.arxiv_2107_11708

end
