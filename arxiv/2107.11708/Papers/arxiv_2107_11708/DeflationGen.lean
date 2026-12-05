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

public import Papers.arxiv_2107_11708.Deflation

/-!
# General `k ≥ 3` Deflation of Low-Rank Factors and Kernels in FSDA

Repaired general `k ≥ 3` factor and kernel deflation, reconstruction invariance, symmetry
preservation, diagonal and off-diagonal kernel overlay formulas, direct equivalence with
`fsdaStep` and `sdaNextA`/`sdaNextG`/`sdaNextH`, and a non-degenerate `Fin 4` step-`3` witness
using genuine FSDA capacitance kernels inside `namespace Papers.arxiv_2107_11708`.

## Main declarations

* Dimension helpers and slices: `genRawGDim`, `genDefGDim`, `genRawA1Dim`, `genDefA1Dim`,
  `slice1`, `slice2`, `slice3`, `headA`, `tailA`.
* Raw and deflated general-step factors: `rawGenLG`, `rawGenLA1`, `rawGenLH`, `rawGenLA2`,
  `deflateGenLG`, `deflateGenLA1`, `deflateGenLH`, `deflateGenLA2`, `rawGenLG_lGPrev`,
  `deflateGenLG_slice1`.
* Column-merge maps, kernels, invariance, and overlays: `deflateMapGenG`, `deflateMapGenH`,
  `deflateMapGenA1`, `deflateMapGenA2`, `deflateKernelGenG`, `deflateKernelGenH`,
  `deflateKernelGenA`, `mkKernelGenG`, `mkKernelGenH`, `mkKernelGenA`, `mkKernelGenG_zero_other`,
  `deflateKernelGenG_mkKernelGenG_overlay_entry`,
  `deflateKernelGenG_mkKernelGenG_offDiag_overlay_entry`,
  `deflateKernelGenA_mkKernelGenA_col_overlay_entry`,
  `deflateKernelGenA_mkKernelGenA_row_overlay_entry`, and `genDimsAtStep`.
* Block-constructor & FSDA/SDA bridge: `hcat2_eq_finFromCols`, `vcat2_eq_finFromRows`,
  `matrixFromBlocks_eq_finFromBlocks`, `rawGenLG_eq_fsdaStepLG`, `rawGenLH_eq_fsdaStepLH`,
  `rawGenLA1_eq_fsdaStepL1A`, `rawGenLA2_eq_fsdaStepL2A`, `mkKernelGenG_eq_fsdaStepKG`,
  `mkKernelGenH_eq_fsdaStepKH`, `mkKernelGenA_eq_fsdaStepKA`, `gen_deflation_eq_fsdaStep`,
  `gen_deflation_eq_fsdaStep_and_sdaNext`.
* Non-degenerate witness: `finFourStep3Witness`.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 3 and
Appendix B:
* Section 3 `k ≥ 3` (lines 718--786, Fig. 3.3--3.4) and Appendix B (lines 1582--1698):
  `deflateMapGenG`, `deflateMapGenH`, `deflateMapGenA1`, `deflateMapGenA2`, `deflateGenLG`,
  `deflateGenLH`, `deflateGenLA1`, `deflateGenLA2`, `deflateKernelGenG`, `deflateKernelGenH`,
  `deflateKernelGenA`, `mkKernelGenG`, `mkKernelGenH`, `mkKernelGenA`,
  `deflateKernelGenG_mkKernelGenG_overlay_entry`,
  `deflateKernelGenG_mkKernelGenG_offDiag_overlay_entry`,
  `deflateKernelGenA_mkKernelGenA_col_overlay_entry`,
  `deflateKernelGenA_mkKernelGenA_row_overlay_entry`, `gen_deflation_eq_fsdaStep_and_sdaNext`.

## Formalization Notes

* In `HrGH.tex` Section 3 (lines 719--724, 742) and Appendix B (lines 1596, 1653), the Shift 1
  column range for `L_{k-1}^G` and `L_{k-1}^H` is written `(k-1) m^a + 1 : m_{k-1}^g - m^a` with
  count `m_{k-1}^g - k m^a`; since the first part has `(k-2) m^a` columns (`k ≥ 3`), the valid
  range is `(k-2) m^a + 1 : m_{k-1}^g - m^a` of width `m_{k-1}^g - (k-1) m^a`, modeled directly
  by `deflateMapGenG` and `deflateMapGenH`.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. Repaired General `k ≥ 3` Deflation -/

section GeneralDeflation

/-- Un-deflated column dimension of `L_k^G` at step `k ≥ 3`. -/
abbrev genRawGDim (nlinG midG nlinH midH ma : ℕ) : ℕ :=
  ((nlinG + midG + ma) + (midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma))) + (midH + ma)
/-- Deflated column dimension of `L_k^{Gd}` at step `k ≥ 3`. -/
abbrev genDefGDim (nlinG midG nlinH midH ma : ℕ) : ℕ :=
  ((nlinG + ma) + ((midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma)))) + ma
/-- Un-deflated column dimension of `L_{1,k}^A` at step `k ≥ 3`. -/
abbrev genRawA1Dim (nlinG midG nlinH midH ma : ℕ) : ℕ :=
  ((midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma))) + (midG + ma)
/-- Deflated column dimension of `L_{1,k}^{Ad}` at step `k ≥ 3`. -/
abbrev genDefA1Dim (nlinG midG nlinH midH ma : ℕ) : ℕ :=
  ((midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma))) + ma

/-- Leading linear-growth slice `L(:, 0 : nlin)` of `[L(1), L(2), L(3)]`. -/
def slice1 {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    Matrix (Fin N) (Fin nlin) ℝ := L.submatrix id fun j ↦ Fin.castAdd ma (Fin.castAdd mid j)
/-- Definitional unfolding of `slice1`. -/
theorem slice1_def {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    slice1 L = L.submatrix id fun j ↦ Fin.castAdd ma (Fin.castAdd mid j) := rfl
@[simp, grind =] theorem slice1_apply {N nlin mid ma : ℕ}
    (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) (r : Fin N) (j : Fin nlin) :
    slice1 L r j = L r (Fin.castAdd ma (Fin.castAdd mid j)) := rfl

/-- Middle compression slice `L(:, nlin : nlin + mid)` of `[L(1), L(2), L(3)]`. -/
def slice2 {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    Matrix (Fin N) (Fin mid) ℝ := L.submatrix id fun j ↦ Fin.castAdd ma (Fin.natAdd nlin j)
/-- Definitional unfolding of `slice2`. -/
theorem slice2_def {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    slice2 L = L.submatrix id fun j ↦ Fin.castAdd ma (Fin.natAdd nlin j) := rfl
@[simp, grind =] theorem slice2_apply {N nlin mid ma : ℕ}
    (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) (r : Fin N) (j : Fin mid) :
    slice2 L r j = L r (Fin.castAdd ma (Fin.natAdd nlin j)) := rfl

/-- Trailing fixed-width slice `L(:, nlin + mid : nlin + mid + ma)`. -/
def slice3 {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    Matrix (Fin N) (Fin ma) ℝ := L.submatrix id (Fin.natAdd (nlin + mid))
/-- Definitional unfolding of `slice3`. -/
theorem slice3_def {N nlin mid ma : ℕ} (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) :
    slice3 L = L.submatrix id (Fin.natAdd (nlin + mid)) := rfl
@[simp, grind =] theorem slice3_apply {N nlin mid ma : ℕ}
    (L : Matrix (Fin N) (Fin (nlin + mid + ma)) ℝ) (r : Fin N) (j : Fin ma) :
    slice3 L r j = L r (Fin.natAdd (nlin + mid) j) := rfl

/-- Leading slice `L(:, 0 : mid)` of `[L(1), L(2)]`. -/
def headA {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ) :
    Matrix (Fin N) (Fin mid) ℝ := L.submatrix id (Fin.castAdd ma)
/-- Definitional unfolding of `headA`. -/
theorem headA_def {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ) :
    headA L = L.submatrix id (Fin.castAdd ma) := rfl
@[simp, grind =] theorem headA_apply {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ)
    (r : Fin N) (j : Fin mid) : headA L r j = L r (Fin.castAdd ma j) := rfl

/-- Trailing slice `L(:, mid : mid + ma)` of `[L(1), L(2)]`. -/
def tailA {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ) :
    Matrix (Fin N) (Fin ma) ℝ := L.submatrix id (Fin.natAdd mid)
/-- Definitional unfolding of `tailA`. -/
theorem tailA_def {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ) :
    tailA L = L.submatrix id (Fin.natAdd mid) := rfl
@[simp, grind =] theorem tailA_apply {N mid ma : ℕ} (L : Matrix (Fin N) (Fin (mid + ma)) ℝ)
    (r : Fin N) (j : Fin ma) : tailA L r j = L r (Fin.natAdd mid j) := rfl

@[simp] theorem slice1_hcat3 {N a b c : ℕ} (A : Matrix (Fin N) (Fin a) ℝ)
    (B : Matrix (Fin N) (Fin b) ℝ) (C : Matrix (Fin N) (Fin c) ℝ) :
    slice1 (hcat3 A B C) = A := by ext r j; simp [hcat3_def]
@[simp] theorem slice2_hcat3 {N a b c : ℕ} (A : Matrix (Fin N) (Fin a) ℝ)
    (B : Matrix (Fin N) (Fin b) ℝ) (C : Matrix (Fin N) (Fin c) ℝ) :
    slice2 (hcat3 A B C) = B := by ext r j; simp [hcat3_def]
@[simp] theorem slice3_hcat3 {N a b c : ℕ} (A : Matrix (Fin N) (Fin a) ℝ)
    (B : Matrix (Fin N) (Fin b) ℝ) (C : Matrix (Fin N) (Fin c) ℝ) :
    slice3 (hcat3 A B C) = C := by ext r j; simp [hcat3_def]
@[simp] theorem headA_hcat2 {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) : headA (hcat2 A B) = A := by ext r j; simp
@[simp] theorem tailA_hcat2 {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) : tailA (hcat2 A B) = B := by ext r j; simp

/-- Un-deflated general step-`k` factor `L_k^G`. -/
def rawGenLG {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ :=
  hcat4 lGPrev lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev)) (dAGHG * lA2Prev)

/-- Definitional unfolding of `rawGenLG`. -/
theorem rawGenLG_def {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev =
      hcat4 lGPrev lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev)) (dAGHG * lA2Prev) := rfl

/-- Leading `lGPrev` entries of `rawGenLG`. -/
theorem rawGenLG_lGPrev {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ)
    (r : Fin N) (i : Fin (nlinG + midG + ma)) :
    rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev r
      (Fin.castAdd (midH + ma)
        (Fin.castAdd ((nlinG + midG + ma) + (nlinH + midH + ma))
          (Fin.castAdd (midG + ma) i))) = lGPrev r i := by
  simp [rawGenLG, hcat4_def, hcat3_def]

/-- Un-deflated general step-`k` factor `L_{1,k}^A`. -/
def rawGenLA1 {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genRawA1Dim nlinG midG nlinH midH ma)) ℝ :=
  hcat3 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev)) (dAGH * lA1Prev)

/-- Definitional unfolding of `rawGenLA1`. -/
theorem rawGenLA1_def {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ) :
    rawGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev =
      hcat3 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev)) (dAGH * lA1Prev) := rfl

/-- Un-deflated general step-`k` factor `L_k^H`. -/
def rawGenLH {N nlinG midG nlinH midH ma : ℕ} (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genRawGDim nlinH midH nlinG midG ma)) ℝ :=
  rawGenLG dAT_HG dAT_HGH lHPrev lA2Prev lGPrev lA1Prev

/-- Un-deflated general step-`k` factor `L_{2,k}^A`. -/
def rawGenLA2 {N nlinG midG nlinH midH ma : ℕ} (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genRawA1Dim nlinH midH nlinG midG ma)) ℝ :=
  rawGenLA1 dAT_HG dAT_HGH lHPrev lA2Prev lGPrev

/-- Repaired deflated general step-`k` factor `L_k^{Gd}`. -/
def deflateGenLG {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genDefGDim nlinG midG nlinH midH ma)) ℝ :=
  hcat3 (hcat2 (slice1 lGPrev) (slice3 lGPrev))
    (hcat2 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev))) (dAGHG * tailA lA2Prev)

/-- Definitional unfolding of `deflateGenLG`. -/
theorem deflateGenLG_def {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev =
      hcat3 (hcat2 (slice1 lGPrev) (slice3 lGPrev))
        (hcat2 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev))) (dAGHG * tailA lA2Prev) := rfl

/-- Leading `slice1 lGPrev` entries of `deflateGenLG`. -/
theorem deflateGenLG_slice1 {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ)
    (r : Fin N) (i : Fin nlinG) :
    deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev r
      (Fin.castAdd ma
        (Fin.castAdd ((midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma)))
          (Fin.castAdd ma i))) = slice1 lGPrev r i := by
  simp [deflateGenLG, hcat3_def]

/-- Repaired deflated general step-`k` factor `L_{1,k}^{Ad}`. -/
def deflateGenLA1 {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genDefA1Dim nlinG midG nlinH midH ma)) ℝ :=
  hcat2 (hcat2 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev))) (dAGH * tailA lA1Prev)

/-- Definitional unfolding of `deflateGenLA1`. -/
theorem deflateGenLA1_def {N nlinG midG nlinH midH ma : ℕ} (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ) :
    deflateGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev =
      hcat2 (hcat2 lA1Prev (hcat2 (dAGH * lGPrev) (dAGHG * lHPrev))) (dAGH * tailA lA1Prev) := rfl

/-- Repaired deflated general step-`k` factor `L_k^{Hd}`. -/
def deflateGenLH {N nlinG midG nlinH midH ma : ℕ} (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genDefGDim nlinH midH nlinG midG ma)) ℝ :=
  deflateGenLG dAT_HG dAT_HGH lHPrev lA2Prev lGPrev lA1Prev

/-- Repaired deflated general step-`k` factor `L_{2,k}^{Ad}`. -/
def deflateGenLA2 {N nlinG midG nlinH midH ma : ℕ} (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    Matrix (Fin N) (Fin (genDefA1Dim nlinH midH nlinG midG ma)) ℝ :=
  deflateGenLA1 dAT_HG dAT_HGH lHPrev lA2Prev lGPrev

/-- Preservation of the structural invariant `L_{1,k}^{Ad}(1) = L_k^{Gd}(2)`. -/
theorem headA_deflateGenLA1_eq_slice2_deflateGenLG {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    headA (deflateGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev) =
      slice2 (deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev) := by
  simp [deflateGenLA1, deflateGenLG]

/-- Preservation of the structural invariant `L_{2,k}^{Ad}(1) = L_k^{Hd}(2)`. -/
theorem headA_deflateGenLA2_eq_slice2_deflateGenLH {N nlinG midG nlinH midH ma : ℕ}
    (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    (lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ)
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ)
    (lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ) :
    headA (deflateGenLA2 dAT_HG dAT_HGH lGPrev lHPrev lA2Prev) =
      slice2 (deflateGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev) := by
  simp [deflateGenLA2, deflateGenLH, deflateGenLA1, deflateGenLG]

/-- Repaired column-merge index map for general step-`k` `G`-factor deflation. -/
def deflateMapGenG (nlinG midG nlinH midH ma : ℕ) :
    Fin (genRawGDim nlinG midG nlinH midH ma) → Fin (genDefGDim nlinG midG nlinH midH ma) :=
  let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
  let ma1 := midG + ma; let midOut := ma1 + (mg + mh)
  let toG1 : Fin (nlinG + ma) → Fin (genDefGDim nlinG midG nlinH midH ma) :=
    fun x ↦ Fin.castAdd ma (Fin.castAdd midOut x)
  let toG2 : Fin midOut → Fin (genDefGDim nlinG midG nlinH midH ma) :=
    fun x ↦ Fin.castAdd ma (Fin.natAdd (nlinG + ma) x)
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (Fin.addCases
          (Fin.addCases (fun i ↦ toG1 (Fin.castAdd ma i))
            (fun i ↦ toG2 (Fin.castAdd (mg + mh) (Fin.castAdd ma i))))
          (fun i ↦ toG1 (Fin.natAdd nlinG i)))
        (fun i ↦ toG2 (Fin.castAdd (mg + mh) i)))
      (fun i ↦ toG2 (Fin.natAdd ma1 i)))
    (Fin.addCases
      (fun i ↦ toG2 (Fin.natAdd ma1 (Fin.natAdd mg (Fin.castAdd ma (Fin.natAdd nlinH i)))))
      (Fin.natAdd ((nlinG + ma) + midOut)))

/-- Repaired column-merge index map for general step-`k` `H`-factor deflation. -/
def deflateMapGenH (nlinG midG nlinH midH ma : ℕ) :
    Fin (genRawGDim nlinH midH nlinG midG ma) → Fin (genDefGDim nlinH midH nlinG midG ma) :=
  deflateMapGenG nlinH midH nlinG midG ma

/-- Definitional unfolding of `deflateMapGenH`. -/
theorem deflateMapGenH_def (nlinG midG nlinH midH ma : ℕ) :
    deflateMapGenH nlinG midG nlinH midH ma = deflateMapGenG nlinH midH nlinG midG ma := rfl

/-- Column-merge index map for general step-`k` `A₁`-factor deflation. -/
def deflateMapGenA1 (nlinG midG nlinH midH ma : ℕ) :
    Fin (genRawA1Dim nlinG midG nlinH midH ma) → Fin (genDefA1Dim nlinG midG nlinH midH ma) :=
  let mg := nlinG + midG + ma; let mh := nlinH + midH + ma; let ma1 := midG + ma
  Fin.addCases (Fin.castAdd ma)
    (Fin.addCases
      (fun i ↦ Fin.castAdd ma
        (Fin.natAdd ma1 (Fin.castAdd mh (Fin.castAdd ma (Fin.natAdd nlinG i)))))
      (Fin.natAdd (ma1 + (mg + mh))))

/-- Column-merge index map for general step-`k` `A₂`-factor deflation. -/
def deflateMapGenA2 (nlinG midG nlinH midH ma : ℕ) :
    Fin (genRawA1Dim nlinH midH nlinG midG ma) → Fin (genDefA1Dim nlinH midH nlinG midG ma) :=
  deflateMapGenA1 nlinH midH nlinG midG ma

/-- Definitional unfolding of `deflateMapGenA2`. -/
theorem deflateMapGenA2_def (nlinG midG nlinH midH ma : ℕ) :
    deflateMapGenA2 nlinG midG nlinH midH ma = deflateMapGenA1 nlinH midH nlinG midG ma := rfl

/-- Column-merge identity for repaired general `G`-deflation. -/
theorem rawGenLG_eq_deflateGenLG_mul_merge {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ) {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev) :
    rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev =
      deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev *
        (colMergeMatrix (deflateMapGenG nlinG midG nlinH midH ma))ᵀ := by
  rw [eq_mul_colMergeMatrix_transpose_iff]; intro r c
  refine Fin.addCases (fun cL ↦ ?_) (fun cR ↦ ?_) c
  · refine Fin.addCases (fun cLL ↦ ?_) (fun cLR ↦ ?_) cL
    · refine Fin.addCases (fun cG ↦ ?_) (fun cA1 ↦ ?_) cLL
      · refine Fin.addCases (fun cG12 ↦ ?_) (fun cG3 ↦ ?_) cG
        · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) cG12
          · simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG]
          · have hij := congrFun (congrFun hGA r) i
            simp only [headA_apply, slice2_apply] at hij
            simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG, hij]
        · simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG]
      · simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG]
    · simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) cR
    · have hij := congrFun (congrFun (congrArg (dAGHG * ·) hHA) r) i
      simp only [headA, slice2] at hij
      simp only [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG, hcat2_natAdd,
        hcat2_castAdd, Fin.addCases_right, Fin.addCases_left]
      exact hij
    · simp [rawGenLG, deflateGenLG, hcat4_def, hcat3_def, deflateMapGenG, Matrix.mul_apply]

/-- Column-merge identity for repaired general `H`-deflation. -/
theorem rawGenLH_eq_deflateGenLH_mul_merge {N nlinG midG nlinH midH ma : ℕ}
    (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev) :
    rawGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev =
      deflateGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev *
        (colMergeMatrix (deflateMapGenH nlinG midG nlinH midH ma))ᵀ :=
  rawGenLG_eq_deflateGenLG_mul_merge dAT_HG dAT_HGH hHA hGA

/-- Column-merge identity for general `A₁`-deflation. -/
theorem rawGenLA1_eq_deflateGenLA1_mul_merge {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ) {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    (lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ) (hGA : headA lA1Prev = slice2 lGPrev) :
    rawGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev =
      deflateGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev *
        (colMergeMatrix (deflateMapGenA1 nlinG midG nlinH midH ma))ᵀ := by
  rw [eq_mul_colMergeMatrix_transpose_iff]; intro r c
  refine Fin.addCases (fun cL ↦ ?_) (fun cR ↦ ?_) c
  · simp [rawGenLA1, deflateGenLA1, hcat3_def, deflateMapGenA1]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) cR
    · have hij := congrFun (congrFun (congrArg (dAGH * ·) hGA) r) i
      simp only [headA, slice2] at hij
      simp only [rawGenLA1, deflateGenLA1, hcat3_def, deflateMapGenA1, hcat2_natAdd, hcat2_castAdd,
        Fin.addCases_right, Fin.addCases_left]
      exact hij
    · simp [rawGenLA1, deflateGenLA1, hcat3_def, deflateMapGenA1, Matrix.mul_apply]

/-- Column-merge identity for general `A₂`-deflation. -/
theorem rawGenLA2_eq_deflateGenLA2_mul_merge {N nlinG midG nlinH midH ma : ℕ}
    (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ)
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ} (hHA : headA lA2Prev = slice2 lHPrev) :
    rawGenLA2 dAT_HG dAT_HGH lGPrev lHPrev lA2Prev =
      deflateGenLA2 dAT_HG dAT_HGH lGPrev lHPrev lA2Prev *
        (colMergeMatrix (deflateMapGenA2 nlinG midG nlinH midH ma))ᵀ :=
  rawGenLA1_eq_deflateGenLA1_mul_merge dAT_HG dAT_HGH lGPrev hHA

/-- Deflated general step-`k` `G` kernel `K_k^{Gd}`. -/
def deflateKernelGenG (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawGDim nlinG midG nlinH midH ma))
      (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ) :
    Matrix (Fin (genDefGDim nlinG midG nlinH midH ma))
      (Fin (genDefGDim nlinG midG nlinH midH ma)) ℝ :=
  (colMergeMatrix (deflateMapGenG nlinG midG nlinH midH ma))ᵀ * K *
    colMergeMatrix (deflateMapGenG nlinG midG nlinH midH ma)

/-- Definitional unfolding of `deflateKernelGenG`. -/
theorem deflateKernelGenG_def (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawGDim nlinG midG nlinH midH ma))
      (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ) :
    deflateKernelGenG nlinG midG nlinH midH ma K =
      (colMergeMatrix (deflateMapGenG nlinG midG nlinH midH ma))ᵀ * K *
        colMergeMatrix (deflateMapGenG nlinG midG nlinH midH ma) := rfl

/-- Deflated general step-`k` `H` kernel `K_k^{Hd}`. -/
def deflateKernelGenH (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawGDim nlinH midH nlinG midG ma))
      (Fin (genRawGDim nlinH midH nlinG midG ma)) ℝ) :
    Matrix (Fin (genDefGDim nlinH midH nlinG midG ma))
      (Fin (genDefGDim nlinH midH nlinG midG ma)) ℝ := deflateKernelGenG nlinH midH nlinG midG ma K

/-- Definitional unfolding of `deflateKernelGenH`. -/
theorem deflateKernelGenH_def (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawGDim nlinH midH nlinG midG ma))
      (Fin (genRawGDim nlinH midH nlinG midG ma)) ℝ) :
    deflateKernelGenH nlinG midG nlinH midH ma K =
      (colMergeMatrix (deflateMapGenH nlinG midG nlinH midH ma))ᵀ * K *
        colMergeMatrix (deflateMapGenH nlinG midG nlinH midH ma) := rfl

/-- Deflated general step-`k` `A` kernel `K_k^{Ad}`. -/
def deflateKernelGenA (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawA1Dim nlinG midG nlinH midH ma))
      (Fin (genRawA1Dim nlinH midH nlinG midG ma)) ℝ) :
    Matrix (Fin (genDefA1Dim nlinG midG nlinH midH ma))
      (Fin (genDefA1Dim nlinH midH nlinG midG ma)) ℝ :=
  (colMergeMatrix (deflateMapGenA1 nlinG midG nlinH midH ma))ᵀ * K *
    colMergeMatrix (deflateMapGenA2 nlinG midG nlinH midH ma)

/-- Definitional unfolding of `deflateKernelGenA`. -/
theorem deflateKernelGenA_def (nlinG midG nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawA1Dim nlinG midG nlinH midH ma))
      (Fin (genRawA1Dim nlinH midH nlinG midG ma)) ℝ) :
    deflateKernelGenA nlinG midG nlinH midH ma K =
      (colMergeMatrix (deflateMapGenA1 nlinG midG nlinH midH ma))ᵀ * K *
        colMergeMatrix (deflateMapGenA2 nlinG midG nlinH midH ma) := rfl

/-- Exact reconstruction invariance for repaired general `G`-deflation. -/
theorem deflateKernelGenG_reconstruct {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ) {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev)
    (K : Matrix (Fin (genRawGDim nlinG midG nlinH midH ma))
      (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ) :
    rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev * K *
        (rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev)ᵀ =
      deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev *
        deflateKernelGenG nlinG midG nlinH midH ma K *
        (deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev)ᵀ := by
  rw [rawGenLG_eq_deflateGenLG_mul_merge dAGH dAGHG hGA hHA, deflateKernelGenG_def,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Exact reconstruction invariance for repaired general `H`-deflation. -/
theorem deflateKernelGenH_reconstruct {N nlinG midG nlinH midH ma : ℕ}
    (dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev)
    (K : Matrix (Fin (genRawGDim nlinH midH nlinG midG ma))
      (Fin (genRawGDim nlinH midH nlinG midG ma)) ℝ) :
    rawGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev * K *
        (rawGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev)ᵀ =
      deflateGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev *
        deflateKernelGenH nlinG midG nlinH midH ma K *
        (deflateGenLH dAT_HG dAT_HGH lGPrev lA1Prev lHPrev lA2Prev)ᵀ :=
  deflateKernelGenG_reconstruct dAT_HG dAT_HGH hHA hGA K

/-- Exact reconstruction invariance for general `A`-deflation. -/
theorem deflateKernelGenA_reconstruct {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG dAT_HG dAT_HGH : Matrix (Fin N) (Fin N) ℝ)
    {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev)
    (K : Matrix (Fin (genRawA1Dim nlinG midG nlinH midH ma))
      (Fin (genRawA1Dim nlinH midH nlinG midG ma)) ℝ) :
    rawGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev * K *
        (rawGenLA2 dAT_HG dAT_HGH lGPrev lHPrev lA2Prev)ᵀ =
      deflateGenLA1 dAGH dAGHG lGPrev lA1Prev lHPrev *
        deflateKernelGenA nlinG midG nlinH midH ma K *
        (deflateGenLA2 dAT_HG dAT_HGH lGPrev lHPrev lA2Prev)ᵀ := by
  rw [rawGenLA1_eq_deflateGenLA1_mul_merge dAGH dAGHG lHPrev hGA,
    rawGenLA2_eq_deflateGenLA2_mul_merge dAT_HG dAT_HGH lGPrev hHA,
    deflateKernelGenA_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- General step-`k` `G`-deflation preserves kernel symmetry. -/
theorem deflateKernelGenG_isSymm (nlinG midG nlinH midH ma : ℕ)
    {K : Matrix (Fin (genRawGDim nlinG midG nlinH midH ma))
      (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ} (hK : K.IsSymm) :
    (deflateKernelGenG nlinG midG nlinH midH ma K).IsSymm := by
  rw [deflateKernelGenG_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK.eq, Matrix.mul_assoc]

/-- General step-`k` `H`-deflation preserves kernel symmetry. -/
theorem deflateKernelGenH_isSymm (nlinG midG nlinH midH ma : ℕ)
    {K : Matrix (Fin (genRawGDim nlinH midH nlinG midG ma))
      (Fin (genRawGDim nlinH midH nlinG midG ma)) ℝ} (hK : K.IsSymm) :
    (deflateKernelGenH nlinG midG nlinH midH ma K).IsSymm :=
  deflateKernelGenG_isSymm nlinH midH nlinG midG ma hK

/-- Concrete block kernel `K_k^G` assembled from `(K_{k-1}^G, K_{k-1}^{AGHGA^\top},
K_{k-1}^{AGHG}, K_{k-1}^A, K_{k-1}^{GHG})`. -/
def mkKernelGenG {mg mh ma1 ma2 : ℕ}
    (kGPrev : Matrix (Fin mg) (Fin mg) ℝ) (kAGHGAT : Matrix (Fin ma1) (Fin ma1) ℝ)
    (kAGHG : Matrix (Fin ma1) (Fin (mg + mh)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    (kGHG : Matrix (Fin (mg + mh)) (Fin (mg + mh)) ℝ) :
    Matrix (Fin ((mg + ma1 + (mg + mh)) + ma2))
      (Fin ((mg + ma1 + (mg + mh)) + ma2)) ℝ :=
  matrixFromBlocks
    (matrixFromBlocks (matrixFromBlocks kGPrev 0 0 kAGHGAT)
      (vcat2 (0 : Matrix (Fin mg) (Fin (mg + mh)) ℝ) kAGHG)
      (hcat2 (0 : Matrix (Fin (mg + mh)) (Fin mg) ℝ) kAGHGᵀ) (-kGHG))
    (vcat2 (vcat2 (0 : Matrix (Fin mg) (Fin ma2) ℝ) kA) 0)
    (hcat2 (hcat2 (0 : Matrix (Fin ma2) (Fin mg) ℝ) kAᵀ) 0) 0

/-- Definitional unfolding of `mkKernelGenG`. -/
theorem mkKernelGenG_def {mg mh ma1 ma2 : ℕ}
    (kGPrev : Matrix (Fin mg) (Fin mg) ℝ) (kAGHGAT : Matrix (Fin ma1) (Fin ma1) ℝ)
    (kAGHG : Matrix (Fin ma1) (Fin (mg + mh)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    (kGHG : Matrix (Fin (mg + mh)) (Fin (mg + mh)) ℝ) :
    mkKernelGenG kGPrev kAGHGAT kAGHG kA kGHG =
      matrixFromBlocks
        (matrixFromBlocks (matrixFromBlocks kGPrev 0 0 kAGHGAT)
          (vcat2 (0 : Matrix (Fin mg) (Fin (mg + mh)) ℝ) kAGHG)
          (hcat2 (0 : Matrix (Fin (mg + mh)) (Fin mg) ℝ) kAGHGᵀ) (-kGHG))
        (vcat2 (vcat2 (0 : Matrix (Fin mg) (Fin ma2) ℝ) kA) 0)
        (hcat2 (hcat2 (0 : Matrix (Fin ma2) (Fin mg) ℝ) kAᵀ) 0) 0 := rfl

/-- Entrywise formula for `mkKernelGenG` when only `kGPrev` is nonzero. -/
theorem mkKernelGenG_zero_other {mg mh ma1 ma2 : ℕ}
    (kGPrev : Matrix (Fin mg) (Fin mg) ℝ)
    (p q : Fin ((mg + ma1 + (mg + mh)) + ma2)) :
    mkKernelGenG (mh := mh) (ma1 := ma1) (ma2 := ma2) kGPrev 0 0 0 0 p q =
      if hp : (p : ℕ) < mg then
        if hq : (q : ℕ) < mg then kGPrev ⟨p, hp⟩ ⟨q, hq⟩ else 0
      else 0 := by
  rw [mkKernelGenG]
  refine Fin.addCases (fun pL ↦ ?_) (fun pR ↦ ?_) p
  · refine Fin.addCases (fun qL ↦ ?_) (fun qR ↦ ?_) q
    · refine Fin.addCases (fun pLL ↦ ?_) (fun pLR ↦ ?_) pL
      · refine Fin.addCases (fun qLL ↦ ?_) (fun qLR ↦ ?_) qL
        · refine Fin.addCases (fun pG ↦ ?_) (fun pA ↦ ?_) pLL
          · refine Fin.addCases (fun qG ↦ ?_) (fun qA ↦ ?_) qLL
            · simp [pG.isLt, qG.isLt]
            · simp [show ¬ mg + qA.1 < mg by omega]
          · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) qLL <;>
              simp [show ¬ mg + pA.1 < mg by omega]
        · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) pLL <;>
            simp [show ¬ (mg + ma1) + qLR.1 < mg by omega]
      · refine Fin.addCases (fun qLL ↦ ?_) (fun qLR ↦ ?_) qL
        · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) qLL <;>
            simp [show ¬ (mg + ma1) + pLR.1 < mg by omega]
        · simp [show ¬ (mg + ma1) + pLR.1 < mg by omega]
    · refine Fin.addCases (fun pLL ↦ ?_) (fun pLR ↦ ?_) pL
      · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) pLL <;>
          simp [show ¬ (mg + ma1 + (mg + mh)) + qR.1 < mg by omega]
      · simp [show ¬ (mg + ma1 + (mg + mh)) + qR.1 < mg by omega]
  · refine Fin.addCases (fun qL ↦ ?_) (fun qR ↦ ?_) q
    · refine Fin.addCases (fun qLL ↦ ?_) (fun qLR ↦ ?_) qL
      · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) qLL <;>
          simp [show ¬ (mg + ma1 + (mg + mh)) + pR.1 < mg by omega]
      · simp [show ¬ (mg + ma1 + (mg + mh)) + pR.1 < mg by omega]
    · simp [show ¬ (mg + ma1 + (mg + mh)) + pR.1 < mg by omega]

/-- Symmetry of `mkKernelGenG`. -/
theorem mkKernelGenG_isSymm {mg mh ma1 ma2 : ℕ}
    {kGPrev : Matrix (Fin mg) (Fin mg) ℝ} {kAGHGAT : Matrix (Fin ma1) (Fin ma1) ℝ}
    (kAGHG : Matrix (Fin ma1) (Fin (mg + mh)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    {kGHG : Matrix (Fin (mg + mh)) (Fin (mg + mh)) ℝ}
    (hkGPrev : kGPrev.IsSymm) (hkAGHGAT : kAGHGAT.IsSymm) (hkGHG : kGHG.IsSymm) :
    (mkKernelGenG kGPrev kAGHGAT kAGHG kA kGHG).IsSymm := by
  rw [Matrix.IsSymm, mkKernelGenG]; simp [hkGPrev.eq, hkAGHGAT.eq, hkGHG.eq]

/-- Concrete block kernel `K_k^H`. -/
def mkKernelGenH {mg mh ma1 ma2 : ℕ}
    (kHPrev : Matrix (Fin mh) (Fin mh) ℝ) (kAT_HGHA : Matrix (Fin ma2) (Fin ma2) ℝ)
    (kAT_HGH : Matrix (Fin ma2) (Fin (mh + mg)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    (kHGH : Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ) :
    Matrix (Fin ((mh + ma2 + (mh + mg)) + ma1))
      (Fin ((mh + ma2 + (mh + mg)) + ma1)) ℝ := mkKernelGenG kHPrev kAT_HGHA kAT_HGH kAᵀ kHGH

/-- Definitional unfolding of `mkKernelGenH`. -/
theorem mkKernelGenH_def {mg mh ma1 ma2 : ℕ}
    (kHPrev : Matrix (Fin mh) (Fin mh) ℝ) (kAT_HGHA : Matrix (Fin ma2) (Fin ma2) ℝ)
    (kAT_HGH : Matrix (Fin ma2) (Fin (mh + mg)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    (kHGH : Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ) :
    mkKernelGenH kHPrev kAT_HGHA kAT_HGH kA kHGH =
      mkKernelGenG kHPrev kAT_HGHA kAT_HGH kAᵀ kHGH := rfl

/-- Symmetry of `mkKernelGenH`. -/
theorem mkKernelGenH_isSymm {mg mh ma1 ma2 : ℕ}
    {kHPrev : Matrix (Fin mh) (Fin mh) ℝ} {kAT_HGHA : Matrix (Fin ma2) (Fin ma2) ℝ}
    (kAT_HGH : Matrix (Fin ma2) (Fin (mh + mg)) ℝ) (kA : Matrix (Fin ma1) (Fin ma2) ℝ)
    {kHGH : Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ}
    (hkHPrev : kHPrev.IsSymm) (hkAT_HGHA : kAT_HGHA.IsSymm) (hkHGH : kHGH.IsSymm) :
    (mkKernelGenH kHPrev kAT_HGHA kAT_HGH kA kHGH).IsSymm :=
  mkKernelGenG_isSymm kAT_HGH kAᵀ hkHPrev hkAT_HGHA hkHGH

/-- Concrete block kernel `K_k^A`. -/
def mkKernelGenA {mg mh ma1 ma2 : ℕ}
    (kAGHA : Matrix (Fin ma1) (Fin ma2) ℝ) (kAGH : Matrix (Fin ma1) (Fin (mh + mg)) ℝ)
    (kA : Matrix (Fin ma1) (Fin ma2) ℝ) (kAT_GH : Matrix (Fin ma2) (Fin (mg + mh)) ℝ)
    (kGH : Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ) :
    Matrix (Fin ((ma1 + (mg + mh)) + ma1)) (Fin ((ma2 + (mh + mg)) + ma2)) ℝ :=
  matrixFromBlocks (matrixFromBlocks kAGHA kAGH kAT_GHᵀ (-kGH)) (vcat2 kA 0) (hcat2 kA 0) 0

/-- Definitional unfolding of `mkKernelGenA`. -/
theorem mkKernelGenA_def {mg mh ma1 ma2 : ℕ}
    (kAGHA : Matrix (Fin ma1) (Fin ma2) ℝ) (kAGH : Matrix (Fin ma1) (Fin (mh + mg)) ℝ)
    (kA : Matrix (Fin ma1) (Fin ma2) ℝ) (kAT_GH : Matrix (Fin ma2) (Fin (mg + mh)) ℝ)
    (kGH : Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ) :
    mkKernelGenA kAGHA kAGH kA kAT_GH kGH =
      matrixFromBlocks (matrixFromBlocks kAGHA kAGH kAT_GHᵀ (-kGH)) (vcat2 kA 0) (hcat2 kA 0) 0 :=
  rfl

private theorem filter_deflateMapGenG_midG (nlinG midG nlinH midH ma : ℕ) (x : Fin midG) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    (Finset.univ.filter fun p ↦ deflateMapGenG nlinG midG nlinH midH ma p =
        Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.castAdd (mg + mh) (Fin.castAdd ma x)))) =
      { Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.castAdd (midG + ma)
          (Fin.castAdd ma (Fin.natAdd nlinG x)))),
        Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.natAdd mg (Fin.castAdd ma x))) } := by
  intro mg mh; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp; revert hp
    refine Fin.addCases (fun pL ↦ ?_) (fun pR ↦ ?_) p
    · refine Fin.addCases (fun pLL ↦ ?_) (fun pLR ↦ ?_) pL
      · refine Fin.addCases (fun pG ↦ ?_) (fun pA1 ↦ ?_) pLL
        · refine Fin.addCases (fun pG12 ↦ ?_) (fun pG3 ↦ ?_) pG
          · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pG12
            · intro h; exfalso; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.val_castAdd,
                Fin.val_natAdd] at hlt; omega
            · intro h; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
                Fin.val_castAdd, Fin.val_natAdd] at hlt
              have hax : a = x := Fin.ext (by omega); subst hax; exact Or.inl rfl
          · intro h; exfalso; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
        · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pA1
          · intro h; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt
            have hax : a = x := Fin.ext (by omega); subst hax; exact Or.inr rfl
          · intro h; exfalso; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
          Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
    · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pR
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_right, Fin.addCases_left,
          Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_right, Fin.val_castAdd,
          Fin.val_natAdd] at hlt; omega
  · rintro (rfl | rfl)
    · dsimp only [deflateMapGenG, mg, mh]; simp
    · dsimp only [deflateMapGenG, mg, mh]; simp

private theorem filter_deflateMapGenG_tailA1 (nlinG midG nlinH midH ma : ℕ) (y : Fin ma) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    (Finset.univ.filter fun p ↦ deflateMapGenG nlinG midG nlinH midH ma p =
        Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.castAdd (mg + mh) (Fin.natAdd midG y)))) =
      { Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.natAdd mg (Fin.natAdd midG y))) } := by
  intro mg mh; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hp; revert hp
    refine Fin.addCases (fun pL ↦ ?_) (fun pR ↦ ?_) p
    · refine Fin.addCases (fun pLL ↦ ?_) (fun pLR ↦ ?_) pL
      · refine Fin.addCases (fun pG ↦ ?_) (fun pA1 ↦ ?_) pLL
        · refine Fin.addCases (fun pG12 ↦ ?_) (fun pG3 ↦ ?_) pG
          · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pG12
            · intro h; exfalso; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.val_castAdd,
                Fin.val_natAdd] at hlt; omega
            · intro h; exfalso; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
                Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
          · intro h; exfalso; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
        · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pA1
          · intro h; exfalso; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
          · intro h; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt
            have hay : a = y := Fin.ext (by omega); subst hay; rfl
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
          Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
    · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pR
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_right, Fin.addCases_left,
          Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_right, Fin.val_castAdd,
          Fin.val_natAdd] at hlt; omega
  · rintro rfl; dsimp only [deflateMapGenG, mg, mh]; simp

private theorem filter_deflateMapGenG_midH (nlinG midG nlinH midH ma : ℕ) (b : Fin midH) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxH := Fin.natAdd mg (Fin.castAdd ma (Fin.natAdd nlinH b))
    (Finset.univ.filter fun q ↦ deflateMapGenG nlinG midG nlinH midH ma q =
        Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.natAdd (midG + ma) idxH))) =
      { Fin.castAdd (midH + ma) (Fin.natAdd (mg + (midG + ma)) idxH),
        Fin.natAdd ((mg + (midG + ma)) + (mg + mh)) (Fin.castAdd ma b) } := by
  intro mg mh idxH; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hq; revert hq
    refine Fin.addCases (fun qL ↦ ?_) (fun qR ↦ ?_) q
    · refine Fin.addCases (fun qLL ↦ ?_) (fun qLR ↦ ?_) qL
      · refine Fin.addCases (fun qG ↦ ?_) (fun qA1 ↦ ?_) qLL
        · refine Fin.addCases (fun qG12 ↦ ?_) (fun qG3 ↦ ?_) qG
          · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) qG12
            · intro h; exfalso; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.val_castAdd,
                Fin.val_natAdd] at hlt; omega
            · intro h; exfalso; have hlt := congrArg Fin.val h
              simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
                Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
          · intro h; exfalso; have hlt := congrArg Fin.val h
            simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
        · intro h; exfalso; have hlt := congrArg Fin.val h
          simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
            Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
      · intro h; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, Fin.addCases_left, Fin.addCases_right,
          Fin.val_castAdd, Fin.val_natAdd] at hlt
        have hu : qLR = idxH := Fin.ext (by omega); subst hu; exact Or.inl rfl
    · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) qR
      · intro h; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, idxH, Fin.addCases_right, Fin.addCases_left,
          Fin.val_castAdd, Fin.val_natAdd] at hlt
        have hab : a = b := Fin.ext (by omega); subst hab; exact Or.inr rfl
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenG, idxH, Fin.addCases_right, Fin.val_castAdd,
          Fin.val_natAdd] at hlt; omega
  · rintro (rfl | rfl)
    · dsimp only [deflateMapGenG, idxH, mg, mh]; simp
    · dsimp only [deflateMapGenG, idxH, mg, mh]; simp

private theorem filter_deflateMapGenA1_head (nlinG midG nlinH midH ma : ℕ) (i : Fin (midG + ma)) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    (Finset.univ.filter fun p ↦ deflateMapGenA1 nlinG midG nlinH midH ma p =
        Fin.castAdd ma (Fin.castAdd (mg + mh) i)) =
      { Fin.castAdd (midG + ma) (Fin.castAdd (mg + mh) i) } := by
  intro mg mh; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hp; revert hp
    refine Fin.addCases (fun pL ↦ ?_) (fun pR ↦ ?_) p
    · intro h; have hlt := congrArg Fin.val h
      simp only [deflateMapGenA1, Fin.addCases_left, Fin.val_castAdd] at hlt
      have hpL : pL = Fin.castAdd (mg + mh) i := Fin.ext (by simpa using hlt)
      subst hpL; rfl
    · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) pR
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenA1, Fin.addCases_right, Fin.addCases_left,
          Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenA1, Fin.addCases_right, Fin.val_castAdd,
          Fin.val_natAdd] at hlt; omega
  · rintro rfl; dsimp only [deflateMapGenA1, mg, mh]; simp

private theorem filter_deflateMapGenA1_mid (nlinG midG nlinH midH ma : ℕ) (a : Fin midG) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxG := Fin.castAdd mh (Fin.castAdd ma (Fin.natAdd nlinG a))
    (Finset.univ.filter fun p ↦ deflateMapGenA1 nlinG midG nlinH midH ma p =
        Fin.castAdd ma (Fin.natAdd (midG + ma) idxG)) =
      { Fin.castAdd (midG + ma) (Fin.natAdd (midG + ma) idxG),
        Fin.natAdd ((midG + ma) + (mg + mh)) (Fin.castAdd ma a) } := by
  intro mg mh idxG; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp; revert hp
    refine Fin.addCases (fun pL ↦ ?_) (fun pR ↦ ?_) p
    · intro h; have hlt := congrArg Fin.val h
      simp only [deflateMapGenA1, Fin.addCases_left, Fin.val_castAdd] at hlt
      have hpL : pL = Fin.natAdd (midG + ma) idxG := Fin.ext hlt
      subst hpL; exact Or.inl rfl
    · refine Fin.addCases (fun x ↦ ?_) (fun x ↦ ?_) pR
      · intro h; have hlt := congrArg Fin.val h
        simp only [deflateMapGenA1, idxG, Fin.addCases_right, Fin.addCases_left,
          Fin.val_castAdd, Fin.val_natAdd] at hlt
        have hxa : x = a := Fin.ext (by omega); subst hxa; exact Or.inr rfl
      · intro h; exfalso; have hlt := congrArg Fin.val h
        simp only [deflateMapGenA1, idxG, Fin.addCases_right, Fin.val_castAdd,
          Fin.val_natAdd] at hlt; omega
  · rintro (rfl | rfl)
    · dsimp only [deflateMapGenA1, idxG, mg, mh]; simp
    · dsimp only [deflateMapGenA1, idxG, mg, mh]; simp

/-- Overlay identity in the top-left `midG × midG` sub-block of block `(2, 2)` of
`deflateKernelGenG (mkKernelGenG ...)`. -/
theorem deflateKernelGenG_mkKernelGenG_overlay_entry {nlinG midG nlinH midH ma : ℕ}
    (kGPrev : Matrix (Fin (nlinG + midG + ma)) (Fin (nlinG + midG + ma)) ℝ)
    (kAGHGAT : Matrix (Fin (midG + ma)) (Fin (midG + ma)) ℝ)
    (kAGHG : Matrix (Fin (midG + ma)) (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ)
    (kA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kGHG : Matrix (Fin ((nlinG + midG + ma) + (nlinH + midH + ma)))
      (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ) (i j : Fin midG) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxOut : Fin midG → Fin (genDefGDim nlinG midG nlinH midH ma) :=
      fun x ↦ Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.castAdd (mg + mh) (Fin.castAdd ma x)))
    let idxPrev : Fin midG → Fin mg := fun x ↦ Fin.castAdd ma (Fin.natAdd nlinG x)
    deflateKernelGenG nlinG midG nlinH midH ma
        (mkKernelGenG kGPrev kAGHGAT kAGHG kA kGHG) (idxOut i) (idxOut j) =
      kGPrev (idxPrev i) (idxPrev j) + kAGHGAT (Fin.castAdd ma i) (Fin.castAdd ma j) := by
  intro mg mh idxOut idxPrev
  rw [deflateKernelGenG_def, colMergeMatrix_symm_kernel_apply]
  have hne (x : Fin midG) :
      Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.castAdd (midG + ma)
          (Fin.castAdd ma (Fin.natAdd nlinG x)))) ≠
        Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.natAdd mg (Fin.castAdd ma x))) := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [filter_deflateMapGenG_midG nlinG midG nlinH midH ma i, Finset.sum_pair (hne i),
    filter_deflateMapGenG_midG nlinG midG nlinH midH ma j, Finset.sum_pair (hne j),
    Finset.sum_pair (hne j)]
  dsimp only [mkKernelGenG, idxPrev, mg, mh]; simp

/-- Off-diagonal overlay identity in `deflateKernelGenG (mkKernelGenG ...)` adding the leading
`midH` columns of `K^A` onto the `L^H(2)` columns of `K^{AGHG}` across all `midG + ma` rows. -/
theorem deflateKernelGenG_mkKernelGenG_offDiag_overlay_entry {nlinG midG nlinH midH ma : ℕ}
    (kGPrev : Matrix (Fin (nlinG + midG + ma)) (Fin (nlinG + midG + ma)) ℝ)
    (kAGHGAT : Matrix (Fin (midG + ma)) (Fin (midG + ma)) ℝ)
    (kAGHG : Matrix (Fin (midG + ma)) (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ)
    (kA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kGHG : Matrix (Fin ((nlinG + midG + ma) + (nlinH + midH + ma)))
      (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ)
    (i : Fin (midG + ma)) (b : Fin midH) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxRow : Fin (midG + ma) → Fin (genDefGDim nlinG midG nlinH midH ma) :=
      fun x ↦ Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.castAdd (mg + mh) x))
    let idxH : Fin midH → Fin (mg + mh) :=
      fun y ↦ Fin.natAdd mg (Fin.castAdd ma (Fin.natAdd nlinH y))
    let idxCol : Fin midH → Fin (genDefGDim nlinG midG nlinH midH ma) :=
      fun y ↦ Fin.castAdd ma (Fin.natAdd (nlinG + ma) (Fin.natAdd (midG + ma) (idxH y)))
    deflateKernelGenG nlinG midG nlinH midH ma
        (mkKernelGenG kGPrev kAGHGAT kAGHG kA kGHG) (idxRow i) (idxCol b) =
      kAGHG i (idxH b) + kA i (Fin.castAdd ma b) := by
  intro mg mh idxRow idxH idxCol
  rw [deflateKernelGenG_def, colMergeMatrix_symm_kernel_apply]
  have hneCol :
      Fin.castAdd (midH + ma) (Fin.natAdd (mg + (midG + ma)) (idxH b)) ≠
        Fin.natAdd ((mg + (midG + ma)) + (mg + mh)) (Fin.castAdd ma b) := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  refine Fin.addCases (fun x ↦ ?_) (fun y ↦ ?_) i
  · have hneRow :
        Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.castAdd (midG + ma)
            (Fin.castAdd ma (Fin.natAdd nlinG x)))) ≠
          Fin.castAdd (midH + ma) (Fin.castAdd (mg + mh) (Fin.natAdd mg (Fin.castAdd ma x))) := by
      intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    rw [filter_deflateMapGenG_midG nlinG midG nlinH midH ma x, Finset.sum_pair hneRow,
      filter_deflateMapGenG_midH nlinG midG nlinH midH ma b, Finset.sum_pair hneCol,
      Finset.sum_pair hneCol]
    dsimp only [mkKernelGenG, idxH, mg, mh]; simp
  · rw [filter_deflateMapGenG_tailA1 nlinG midG nlinH midH ma y, Finset.sum_singleton,
      filter_deflateMapGenG_midH nlinG midG nlinH midH ma b, Finset.sum_pair hneCol]
    dsimp only [mkKernelGenG, idxH, mg, mh]; simp

/-- Column-overlay identity in `deflateKernelGenA (mkKernelGenA ...)` adding the leading `midH`
columns of `K^A` onto the `L^H(2)` columns of `K^{AGH}` across all `midG + ma` rows. -/
theorem deflateKernelGenA_mkKernelGenA_col_overlay_entry {nlinG midG nlinH midH ma : ℕ}
    (kAGHA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kAGH : Matrix (Fin (midG + ma)) (Fin ((nlinH + midH + ma) + (nlinG + midG + ma))) ℝ)
    (kA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kAT_GH : Matrix (Fin (midH + ma)) (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ)
    (kGH : Matrix (Fin ((nlinG + midG + ma) + (nlinH + midH + ma)))
      (Fin ((nlinH + midH + ma) + (nlinG + midG + ma))) ℝ)
    (i : Fin (midG + ma)) (b : Fin midH) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxRow : Fin (genDefA1Dim nlinG midG nlinH midH ma) :=
      Fin.castAdd ma (Fin.castAdd (mg + mh) i)
    let idxH : Fin (mh + mg) := Fin.castAdd mg (Fin.castAdd ma (Fin.natAdd nlinH b))
    let idxCol : Fin (genDefA1Dim nlinH midH nlinG midG ma) :=
      Fin.castAdd ma (Fin.natAdd (midH + ma) idxH)
    deflateKernelGenA nlinG midG nlinH midH ma
        (mkKernelGenA kAGHA kAGH kA kAT_GH kGH) idxRow idxCol =
      kAGH i idxH + kA i (Fin.castAdd ma b) := by
  intro mg mh idxRow idxH idxCol
  rw [deflateKernelGenA_def, deflateMapGenA2_def, colMergeMatrix_kernel_apply]
  have hneCol :
      Fin.castAdd (midH + ma) (Fin.natAdd (midH + ma) idxH) ≠
        Fin.natAdd ((midH + ma) + (mh + mg)) (Fin.castAdd ma b) := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [filter_deflateMapGenA1_head nlinG midG nlinH midH ma i, Finset.sum_singleton,
    filter_deflateMapGenA1_mid nlinH midH nlinG midG ma b, Finset.sum_pair hneCol]
  dsimp only [mkKernelGenA, idxH, mg, mh]; simp

/-- Row-overlay identity in `deflateKernelGenA (mkKernelGenA ...)` adding the leading `midG`
rows of `K^A` onto the `L^G(2)` rows of `(K^{A^\top GH})ᵀ` across all `midH + ma` columns. -/
theorem deflateKernelGenA_mkKernelGenA_row_overlay_entry {nlinG midG nlinH midH ma : ℕ}
    (kAGHA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kAGH : Matrix (Fin (midG + ma)) (Fin ((nlinH + midH + ma) + (nlinG + midG + ma))) ℝ)
    (kA : Matrix (Fin (midG + ma)) (Fin (midH + ma)) ℝ)
    (kAT_GH : Matrix (Fin (midH + ma)) (Fin ((nlinG + midG + ma) + (nlinH + midH + ma))) ℝ)
    (kGH : Matrix (Fin ((nlinG + midG + ma) + (nlinH + midH + ma)))
      (Fin ((nlinH + midH + ma) + (nlinG + midG + ma))) ℝ)
    (a : Fin midG) (j : Fin (midH + ma)) :
    let mg := nlinG + midG + ma; let mh := nlinH + midH + ma
    let idxG : Fin (mg + mh) := Fin.castAdd mh (Fin.castAdd ma (Fin.natAdd nlinG a))
    let idxRow : Fin (genDefA1Dim nlinG midG nlinH midH ma) :=
      Fin.castAdd ma (Fin.natAdd (midG + ma) idxG)
    let idxCol : Fin (genDefA1Dim nlinH midH nlinG midG ma) :=
      Fin.castAdd ma (Fin.castAdd (mh + mg) j)
    deflateKernelGenA nlinG midG nlinH midH ma
        (mkKernelGenA kAGHA kAGH kA kAT_GH kGH) idxRow idxCol =
      kAT_GHᵀ idxG j + kA (Fin.castAdd ma a) j := by
  intro mg mh idxG idxRow idxCol
  rw [deflateKernelGenA_def, deflateMapGenA2_def, colMergeMatrix_kernel_apply]
  have hneRow :
      Fin.castAdd (midG + ma) (Fin.natAdd (midG + ma) idxG) ≠
        Fin.natAdd ((midG + ma) + (mg + mh)) (Fin.castAdd ma a) := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [filter_deflateMapGenA1_mid nlinG midG nlinH midH ma a, Finset.sum_pair hneRow,
    filter_deflateMapGenA1_head nlinH midH nlinG midG ma j, Finset.sum_singleton,
    Finset.sum_singleton]
  dsimp only [mkKernelGenA, idxG, mg, mh]
  simp only [matrixFromBlocks_castAdd_castAdd, matrixFromBlocks_natAdd_castAdd, hcat2_castAdd]

/-- Dimension compatibility at step `k ≥ 3`. -/
theorem genDimsAtStep {k midG ma : ℕ} (hk : 3 ≤ k) :
    let nlin := (k - 2) * ma
    nlin + midG + ma = midG + (k - 1) * ma ∧ nlin + ma = (k - 1) * ma ∧
      ((k + 1) - 2) * ma = nlin + ma ∧ (0 < ma → nlin < (k - 1) * ma) := by
  intro nlin
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hk2 : k + 1 - 2 = (k - 2) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk1, Nat.add_mul, Nat.one_mul]; omega
  · rw [hk1, Nat.add_mul, Nat.one_mul]
  · rw [hk2, Nat.add_mul, Nat.one_mul]
  · intro hma; rw [hk1, Nat.add_mul, Nat.one_mul]; omega

end GeneralDeflation

/-! ### 2. Direct Bridge to `FSDA` and `SDA` -/

section FSDABridge

/-- Equality of `hcat2` and `finFromCols` on `Fin`-indexed matrices. -/
theorem hcat2_eq_finFromCols {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) : hcat2 A B = finFromCols A B := by
  rw [finFromCols_def]; ext i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · rw [hcat2_castAdd]; simp
  · rw [hcat2_natAdd]; simp

/-- Equality of `vcat2` and `finFromRows` on `Fin`-indexed matrices. -/
theorem vcat2_eq_finFromRows {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) : vcat2 A B = finFromRows A B := by
  rw [← Matrix.transpose_inj, vcat2_transpose, finFromRows_transpose, hcat2_eq_finFromCols]

/-- Equality of `matrixFromBlocks` and `finFromBlocks` on `Fin`-indexed matrices. -/
theorem matrixFromBlocks_eq_finFromBlocks {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ) :
    matrixFromBlocks A B C D = finFromBlocks A B C D := by
  rw [finFromBlocks_def]; ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [matrixFromBlocks_castAdd_castAdd]; simp
    · rw [matrixFromBlocks_castAdd_natAdd]; simp
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [matrixFromBlocks_natAdd_castAdd]; simp
    · rw [matrixFromBlocks_natAdd_natAdd]; simp

/-- Identification of `rawGenLG` with `fsdaStepLG` on a factored FSDA state. -/
theorem rawGenLG_eq_fsdaStepLG {N nlinG midG nlinH midH ma : ℕ}
    (s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)) :
    rawGenLG (fsdaDAGH s.dA s.dG s.dH) (fsdaDAGHG s.dA s.dG s.dH) s.lG s.l1A s.lH s.l2A =
      fsdaStepLG s := by
  rw [rawGenLG_def, hcat4_def, hcat3_def]; simp only [hcat2_eq_finFromCols]; rfl

/-- Identification of `rawGenLH` with `fsdaStepLH` on a factored FSDA state. -/
theorem rawGenLH_eq_fsdaStepLH {N nlinG midG nlinH midH ma : ℕ}
    (s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)) :
    rawGenLH (fsdaDAtHG s.dA s.dG s.dH) (fsdaDAtHGH s.dA s.dG s.dH) s.lG s.l1A s.lH s.l2A =
      fsdaStepLH s := by
  rw [rawGenLH, rawGenLG_def, hcat4_def, hcat3_def]; simp only [hcat2_eq_finFromCols]; rfl

/-- Identification of `rawGenLA1` with `fsdaStepL1A` on a factored FSDA state. -/
theorem rawGenLA1_eq_fsdaStepL1A {N nlinG midG nlinH midH ma : ℕ}
    (s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)) :
    rawGenLA1 (fsdaDAGH s.dA s.dG s.dH) (fsdaDAGHG s.dA s.dG s.dH) s.lG s.l1A s.lH =
      fsdaStepL1A s := by
  rw [rawGenLA1_def, hcat3_def]; simp only [hcat2_eq_finFromCols]; rfl

/-- Identification of `rawGenLA2` with `fsdaStepL2A` on a factored FSDA state. -/
theorem rawGenLA2_eq_fsdaStepL2A {N nlinG midG nlinH midH ma : ℕ}
    (s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)) :
    rawGenLA2 (fsdaDAtHG s.dA s.dG s.dH) (fsdaDAtHGH s.dA s.dG s.dH) s.lG s.lH s.l2A =
      fsdaStepL2A s := by
  rw [rawGenLA2, rawGenLA1_def, hcat3_def]; simp only [hcat2_eq_finFromCols]; rfl

/-- Identification of `mkKernelGenG` on FSDA capacitance kernels with `fsdaStepKG`. -/
theorem mkKernelGenG_eq_fsdaStepKG {N ma₁ ma₂ mg mh : ℕ}
    (s : BandedLRState N ma₁ ma₂ mg mh) :
    mkKernelGenG s.kG (fsdaKAGHGAT s) (fsdaKAGHG s) s.kA (fsdaKGHG s) = fsdaStepKG s := by
  rw [mkKernelGenG_def]
  simp only [matrixFromBlocks_eq_finFromBlocks, vcat2_eq_finFromRows, hcat2_eq_finFromCols]; rfl

/-- Identification of `mkKernelGenH` on FSDA capacitance kernels with `fsdaStepKH`. -/
theorem mkKernelGenH_eq_fsdaStepKH {N ma₁ ma₂ mg mh : ℕ}
    (s : BandedLRState N ma₁ ma₂ mg mh) :
    mkKernelGenH s.kH (fsdaKATHGHA s) (fsdaKATHGH s) s.kA (fsdaKHGH s) = fsdaStepKH s := by
  rw [mkKernelGenH_def, mkKernelGenG_def]
  simp only [matrixFromBlocks_eq_finFromBlocks, vcat2_eq_finFromRows, hcat2_eq_finFromCols,
    Matrix.transpose_transpose]; rfl

/-- Identification of `mkKernelGenA` on FSDA capacitance kernels with `fsdaStepKA`. -/
theorem mkKernelGenA_eq_fsdaStepKA {N ma₁ ma₂ mg mh : ℕ}
    (s : BandedLRState N ma₁ ma₂ mg mh) :
    mkKernelGenA (fsdaKAGHA s) (fsdaKAGH s) s.kA (fsdaKATGH s) (fsdaKGH s) = fsdaStepKA s := by
  rw [mkKernelGenA_def]
  simp only [matrixFromBlocks_eq_finFromBlocks, vcat2_eq_finFromRows, hcat2_eq_finFromCols]; rfl

/-- Exact reconstruction agreement between repaired general-step deflation and `fsdaStep s`
whenever the shared-slice invariants `headA s.l1A = slice2 s.lG` and `headA s.l2A = slice2 s.lH`
hold. -/
theorem gen_deflation_eq_fsdaStep {N nlinG midG nlinH midH ma : ℕ}
    {s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)}
    (hGA : headA s.l1A = slice2 s.lG) (hHA : headA s.l2A = slice2 s.lH) :
    let s' := fsdaStep s
    let dAGH := fsdaDAGH s.dA s.dG s.dH; let dAGHG := fsdaDAGHG s.dA s.dG s.dH
    let dATHG := fsdaDAtHG s.dA s.dG s.dH; let dATHGH := fsdaDAtHGH s.dA s.dG s.dH
    let defLG := deflateGenLG dAGH dAGHG s.lG s.l1A s.lH s.l2A
    let defLH := deflateGenLH dATHG dATHGH s.lG s.l1A s.lH s.l2A
    let defLA1 := deflateGenLA1 dAGH dAGHG s.lG s.l1A s.lH
    let defLA2 := deflateGenLA2 dATHG dATHGH s.lG s.lH s.l2A
    let kGenG := mkKernelGenG s.kG (fsdaKAGHGAT s) (fsdaKAGHG s) s.kA (fsdaKGHG s)
    let kGenH := mkKernelGenH s.kH (fsdaKATHGHA s) (fsdaKATHGH s) s.kA (fsdaKHGH s)
    let kGenA := mkKernelGenA (fsdaKAGHA s) (fsdaKAGH s) s.kA (fsdaKATGH s) (fsdaKGH s)
    s'.dG + defLG * deflateKernelGenG nlinG midG nlinH midH ma kGenG * defLGᵀ = s'.toG ∧
      s'.dH + defLH * deflateKernelGenH nlinG midG nlinH midH ma kGenH * defLHᵀ = s'.toH ∧
      s'.dA + defLA1 * deflateKernelGenA nlinG midG nlinH midH ma kGenA * defLA2ᵀ = s'.toA := by
  intro s' dAGH dAGHG dATHG dATHGH defLG defLH defLA1 defLA2 kGenG kGenH kGenA
  refine ⟨?_, ?_, ?_⟩
  · rw [← deflateKernelGenG_reconstruct dAGH dAGHG hGA hHA kGenG]
    dsimp only [dAGH, dAGHG, kGenG]
    rw [rawGenLG_eq_fsdaStepLG s, mkKernelGenG_eq_fsdaStepKG s, BandedLRState.toG_apply]; rfl
  · rw [← deflateKernelGenH_reconstruct dATHG dATHGH hGA hHA kGenH]
    dsimp only [dATHG, dATHGH, kGenH]
    rw [rawGenLH_eq_fsdaStepLH s, mkKernelGenH_eq_fsdaStepKH s, BandedLRState.toH_apply]; rfl
  · rw [← deflateKernelGenA_reconstruct dAGH dAGHG dATHG dATHGH hGA hHA kGenA]
    dsimp only [dAGH, dAGHG, dATHG, dATHGH, kGenA]
    rw [rawGenLA1_eq_fsdaStepL1A s, rawGenLA2_eq_fsdaStepL2A s,
      mkKernelGenA_eq_fsdaStepKA s, BandedLRState.toA_apply]; rfl

/-- Full general-step bridge connecting deflated low-rank factors and actual FSDA capacitance
kernels to `fsdaStep s` and `sdaNextA`/`sdaNextG`/`sdaNextH` under PSD hypotheses. -/
theorem gen_deflation_eq_fsdaStep_and_sdaNext {N nlinG midG nlinH midH ma : ℕ}
    {s : BandedLRState N (midG + ma) (midH + ma) (nlinG + midG + ma) (nlinH + midH + ma)}
    (hGA : headA s.l1A = slice2 s.lG) (hHA : headA s.l2A = slice2 s.lH)
    (hs : s.IsSymmFactors) (hdG : s.dG.PosSemidef) (hdH : s.dH.PosSemidef)
    (hG : s.toG.PosSemidef) (hH : s.toH.PosSemidef) :
    let s' := fsdaStep s
    let dAGH := fsdaDAGH s.dA s.dG s.dH; let dAGHG := fsdaDAGHG s.dA s.dG s.dH
    let dATHG := fsdaDAtHG s.dA s.dG s.dH; let dATHGH := fsdaDAtHGH s.dA s.dG s.dH
    let defLG := deflateGenLG dAGH dAGHG s.lG s.l1A s.lH s.l2A
    let defLH := deflateGenLH dATHG dATHGH s.lG s.l1A s.lH s.l2A
    let defLA1 := deflateGenLA1 dAGH dAGHG s.lG s.l1A s.lH
    let defLA2 := deflateGenLA2 dATHG dATHGH s.lG s.lH s.l2A
    let kGenG := mkKernelGenG s.kG (fsdaKAGHGAT s) (fsdaKAGHG s) s.kA (fsdaKGHG s)
    let kGenH := mkKernelGenH s.kH (fsdaKATHGHA s) (fsdaKATHGH s) s.kA (fsdaKHGH s)
    let kGenA := mkKernelGenA (fsdaKAGHA s) (fsdaKAGH s) s.kA (fsdaKATGH s) (fsdaKGH s)
    s'.dG + defLG * deflateKernelGenG nlinG midG nlinH midH ma kGenG * defLGᵀ = s'.toG ∧
      s'.dG + defLG * deflateKernelGenG nlinG midG nlinH midH ma kGenG * defLGᵀ =
        sdaNextG s.toA s.toG s.toH ∧
      s'.dH + defLH * deflateKernelGenH nlinG midG nlinH midH ma kGenH * defLHᵀ = s'.toH ∧
      s'.dH + defLH * deflateKernelGenH nlinG midG nlinH midH ma kGenH * defLHᵀ =
        sdaNextH s.toA s.toG s.toH ∧
      s'.dA + defLA1 * deflateKernelGenA nlinG midG nlinH midH ma kGenA * defLA2ᵀ = s'.toA ∧
      s'.dA + defLA1 * deflateKernelGenA nlinG midG nlinH midH ma kGenA * defLA2ᵀ =
        sdaNextA s.toA s.toG s.toH ∧
      (deflateKernelGenG nlinG midG nlinH midH ma kGenG).IsSymm ∧
      (deflateKernelGenH nlinG midG nlinH midH ma kGenH).IsSymm := by
  intro s' dAGH dAGHG dATHG dATHGH defLG defLH defLA1 defLA2 kGenG kGenH kGenA
  rcases gen_deflation_eq_fsdaStep hGA hHA with ⟨hrecG, hrecH, hrecA⟩
  rcases fsdaStep_eq_sdaNext_of_posSemidef hs hdG hdH hG hH with ⟨hsA, hsG, hsH, hsSymm, _⟩
  have hkGs : kGenG.IsSymm := by
    dsimp only [kGenG]; rw [mkKernelGenG_eq_fsdaStepKG s]; exact hsSymm.2.2.1
  have hkHs : kGenH.IsSymm := by
    dsimp only [kGenH]; rw [mkKernelGenH_eq_fsdaStepKH s]; exact hsSymm.2.2.2
  exact ⟨hrecG, hrecG.trans hsG, hrecH, hrecH.trans hsH, hrecA, hrecA.trans hsA,
    deflateKernelGenG_isSymm nlinG midG nlinH midH ma hkGs,
    deflateKernelGenH_isSymm nlinG midG nlinH midH ma hkHs⟩

end FSDABridge

/-! ### 3. Non-Degenerate `Fin 4` Step-`3` Witness -/

section Witnesses

private theorem finFour_l10_ne_zero : finFourWitnessInit.l10 ≠ 0 := by
  intro hl
  have hne := finFourWitnessInit_nondegenerate.2.2.2.2.2
  apply hne; rw [BandedLRInit.toA_apply, hl, Matrix.zero_mul, add_zero]

private theorem mul_transpose_self_posSemidef {N m : ℕ} (L : Matrix (Fin N) (Fin m) ℝ) :
    (L * Lᵀ).PosSemidef := by
  have hHerm : (L * Lᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Lᵀ *ᵥ v) i)

/-- Concrete `k = 3` witness (`N = 4, ma = 2, nlinG = 2, midG = 1, nlinH = 2, midH = 1`) built on
`finFourWitnessInit` and instantiated with the genuine FSDA capacitance kernels of the state `s`. -/
theorem finFourStep3Witness :
    let lG1 := finFourWitnessInit.l10
    let lG2 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i : ℝ) + 1
    let lG3 := finFourWitnessInit.l20; let lGPrev := hcat3 lG1 lG2 lG3
    let lA1Prev := hcat2 lG2 finFourWitnessInit.l10; let lH1 := finFourWitnessInit.l20
    let lH2 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i : ℝ) + 2
    let lH3 := finFourWitnessInit.l10; let lHPrev := hcat3 lH1 lH2 lH3
    let lA2Prev := hcat2 lH2 finFourWitnessInit.l20
    let s : BandedLRState 4 (1 + 2) (1 + 2) (2 + 1 + 2) (2 + 1 + 2) :=
      { dA := finFourWitnessInit.dA0, dG := finFourWitnessInit.dG0, dH := finFourWitnessInit.dH0,
        l1A := lA1Prev, l2A := lA2Prev, lG := lGPrev, lH := lHPrev,
        kA := 1, kG := 1, kH := 1 }
    let s' := fsdaStep s
    let dAGH := fsdaDAGH s.dA s.dG s.dH; let dAGHG := fsdaDAGHG s.dA s.dG s.dH
    let dATHG := fsdaDAtHG s.dA s.dG s.dH; let dATHGH := fsdaDAtHGH s.dA s.dG s.dH
    let rawG := rawGenLG dAGH dAGHG s.lG s.l1A s.lH s.l2A
    let defG := deflateGenLG dAGH dAGHG s.lG s.l1A s.lH s.l2A
    let defH := deflateGenLH dATHG dATHGH s.lG s.l1A s.lH s.l2A
    let rawA1 := rawGenLA1 dAGH dAGHG s.lG s.l1A s.lH
    let defA1 := deflateGenLA1 dAGH dAGHG s.lG s.l1A s.lH
    let rawA2 := rawGenLA2 dATHG dATHGH s.lG s.lH s.l2A
    let defA2 := deflateGenLA2 dATHG dATHGH s.lG s.lH s.l2A
    let kGenG := mkKernelGenG s.kG (fsdaKAGHGAT s) (fsdaKAGHG s) s.kA (fsdaKGHG s)
    let kGenH := mkKernelGenH s.kH (fsdaKATHGHA s) (fsdaKATHGH s) s.kA (fsdaKHGH s)
    let kGenA := mkKernelGenA (fsdaKAGHA s) (fsdaKAGH s) s.kA (fsdaKATGH s) (fsdaKGH s)
    rawG ≠ 0 ∧ defG ≠ 0 ∧ rawA1 ≠ 0 ∧ defA1 ≠ 0 ∧
      genRawGDim 2 1 2 1 2 = 21 ∧ genDefGDim 2 1 2 1 2 = 19 ∧
      genRawA1Dim 2 1 2 1 2 = 16 ∧ genDefA1Dim 2 1 2 1 2 = 15 ∧
      headA s.l1A = slice2 s.lG ∧ headA s.l2A = slice2 s.lH ∧
      headA defA1 = slice2 defG ∧ headA defA2 = slice2 defH ∧
      rawG * kGenG * rawGᵀ = defG * deflateKernelGenG 2 1 2 1 2 kGenG * defGᵀ ∧
      rawA1 * kGenA * rawA2ᵀ = defA1 * deflateKernelGenA 2 1 2 1 2 kGenA * defA2ᵀ ∧
      s'.dG + defG * deflateKernelGenG 2 1 2 1 2 kGenG * defGᵀ = s'.toG ∧
      s'.dG + defG * deflateKernelGenG 2 1 2 1 2 kGenG * defGᵀ = sdaNextG s.toA s.toG s.toH ∧
      s'.dH + defH * deflateKernelGenH 2 1 2 1 2 kGenH * defHᵀ = sdaNextH s.toA s.toG s.toH ∧
      s'.dA + defA1 * deflateKernelGenA 2 1 2 1 2 kGenA * defA2ᵀ = sdaNextA s.toA s.toG s.toH ∧
      (deflateKernelGenG 2 1 2 1 2 kGenG).IsSymm ∧
      (deflateKernelGenH 2 1 2 1 2 kGenH).IsSymm ∧
      deflateKernelGenG 2 1 2 1 2 kGenG
          (Fin.castAdd 2 (Fin.natAdd 4 (Fin.castAdd 10 (Fin.castAdd 2 (0 : Fin 1)))))
          (Fin.castAdd 2 (Fin.natAdd 4 (Fin.castAdd 10 (Fin.castAdd 2 (0 : Fin 1))))) =
        1 + fsdaKAGHGAT s (Fin.castAdd 2 (0 : Fin 1)) (Fin.castAdd 2 (0 : Fin 1)) := by
  intro lG1 lG2 lG3 lGPrev lA1Prev lH1 lH2 lH3 lHPrev lA2Prev s s'
    dAGH dAGHG dATHG dATHGH rawG defG defH rawA1 defA1 rawA2 defA2 kGenG kGenH kGenA
  have hGA : headA s.l1A = slice2 s.lG := by simp [s, lA1Prev, lGPrev]
  have hHA : headA s.l2A = slice2 s.lH := by simp [s, lA2Prev, lHPrev]
  have hdG : s.dG.PosSemidef := by
    change finFourWitnessInit.dG0.PosSemidef
    rw [← BandedLRInit.toG_apply]; exact finFourWitnessInit_nondegenerate.2.1.posSemidef
  have hdH : s.dH.PosSemidef := by
    change finFourWitnessInit.dH0.PosSemidef
    rw [← BandedLRInit.toH_apply]; exact finFourWitnessInit_nondegenerate.2.2.1.posSemidef
  have hkG1 : s.kG = 1 := rfl
  have hkH1 : s.kH = 1 := rfl
  have hG : s.toG.PosSemidef := by
    rw [BandedLRState.toG_apply, hkG1, Matrix.mul_one]
    exact hdG.add (mul_transpose_self_posSemidef s.lG)
  have hH : s.toH.PosSemidef := by
    rw [BandedLRState.toH_apply, hkH1, Matrix.mul_one]
    exact hdH.add (mul_transpose_self_posSemidef s.lH)
  have hs : s.IsSymmFactors :=
    ⟨finFourWitnessInit.dG0_isSymm, finFourWitnessInit.dH0_isSymm,
      Matrix.isSymm_one, Matrix.isSymm_one⟩
  rcases gen_deflation_eq_fsdaStep_and_sdaNext hGA hHA hs hdG hdH hG hH with
    ⟨hGs', hGsda, _, hHsda, _, hAsda, hSymG, hSymH⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGA, hHA, ?_, ?_, ?_, ?_,
    hGs', hGsda, hHsda, hAsda, hSymG, hSymH, ?_⟩
  · intro h0; apply finFour_l10_ne_zero; ext r j
    have hc := congrFun (congrFun h0 r)
      (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 3 (Fin.castAdd 2 (Fin.castAdd 1 j)))))
    simpa [rawG, rawGenLG, hcat4_def, hcat3_def, s, lGPrev, lG1] using hc
  · intro h0; apply finFour_l10_ne_zero; ext r j
    have hc := congrFun (congrFun h0 r) (Fin.castAdd 2 (Fin.castAdd 13 (Fin.castAdd 2 j)))
    simpa [defG, deflateGenLG, hcat3_def, slice1, s, lGPrev, lG1] using hc
  · intro h0
    have hc := congrFun (congrFun h0 0) (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 2 (0 : Fin 1))))
    dsimp only [rawA1, rawGenLA1, s, lA1Prev] at hc
    rw [hcat3_def, hcat2_castAdd, hcat2_castAdd, hcat2_castAdd] at hc; simp [lG2] at hc
  · intro h0
    have hc := congrFun (congrFun h0 0) (Fin.castAdd 2 (Fin.castAdd 10 (Fin.castAdd 2 (0 : Fin 1))))
    dsimp only [defA1, deflateGenLA1, s, lA1Prev] at hc
    rw [hcat2_castAdd, hcat2_castAdd, hcat2_castAdd] at hc; simp [lG2] at hc
  · norm_num [genRawGDim]
  · norm_num [genDefGDim]
  · norm_num [genRawA1Dim]
  · norm_num [genDefA1Dim]
  · exact headA_deflateGenLA1_eq_slice2_deflateGenLG dAGH dAGHG s.lG s.l1A s.lH s.l2A
  · exact headA_deflateGenLA2_eq_slice2_deflateGenLH dATHG dATHGH s.lG s.l1A s.lH s.l2A
  · exact deflateKernelGenG_reconstruct dAGH dAGHG hGA hHA kGenG
  · exact deflateKernelGenA_reconstruct dAGH dAGHG dATHG dATHGH hGA hHA kGenA
  · have hover := deflateKernelGenG_mkKernelGenG_overlay_entry (nlinG := 2) (midG := 1) (nlinH := 2)
      (midH := 1) (ma := 2) s.kG (fsdaKAGHGAT s) (fsdaKAGHG s) s.kA (fsdaKGHG s) 0 0
    dsimp only at hover; rw [hover]; rfl

end Witnesses

end Papers.arxiv_2107_11708

end
