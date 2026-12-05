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

public import Papers.arxiv_2107_11708.PTC

/-!
# Next-Step PTC Deflation Preservation, Drop-Threshold Monitoring, and Witnesses

Continuation of `Papers/arxiv_2107_11708/PTC.lean` covering Section 4 (`HrGH.tex`, lines
912--969) in `namespace Papers.arxiv_2107_11708`: preservation of the three-part / two-part
deflated structure and overlap invariant at step `k + 1` after PTC, drop-threshold monitoring bounds
for discarding negligible tail blocks, and concrete `Fin 4` rank-deficient exact and approximate
PTC witnesses.

## Main declarations

* `ptcNextM2`, `ptcNextMergeGT`, `ptcNextMergeG`, `ptcNextMergeAT`, `ptcNextMergeA`,
  `ptcNextDeflatedFactors`, `ptcNextDeflatedFactorsEq`,
  `ptc_next_deflation_preserves_reconstruction`, `ptc_next_deflation_preserves_symmetry`,
  `ptc_next_deflation_overlap_invariant`: next-step `(k + 1)` deflation preservation after PTC.
* `dropTrailingProj`, `dropTrailingKernel`, `dropTrailingKernel_isSymm`,
  `dropTrailing_reconstruct_eq_zero`, `dropTrailing_l1OpNorm_error_le`, `dropPrefixTailProj`,
  `dropPrefixTailKernel`, `dropPrefixTailKernel_isSymm`, `dropPrefixTail_l1OpNorm_error_le`,
  `dropAdTail_l1OpNorm_error_le`: drop-threshold monitoring projections and error bounds.
* `finFourPtcDf`, `finFourPtcExactWitness`, `finFourPtcApproxWitness`: non-degenerate `Fin 4`
  rank-`1` PTC witnesses compressing `m2 = 2` middle columns to `1` column.
* `ptcNlin`, `bandedProdLeft`, `ptcPrefixBlocks`, `ptc_closedForm_linear_and_trailing`: inductive
  closed-form product formulas for `L^{Gd}_k(1),(3)`, `L^{Hd}_k(1),(3)`, and `L^{Ad}_{1/2,k}(2)`.
* `entryThreshold`, `entryThreshold_isBanded`, `entryThreshold_isSymm`,
  `entryThreshold_sub_l1OpNorm_le`, `ptc_threshold_prefix_tail_l1OpNorm_error_le`: Remark 5.1
  elementwise `tol`-thresholding invariance and error bounds.
* `finZeroAddEquiv`, `fsdaStepOneToAsym`, `fsdaStepOneToAsym_reconstruct`,
  `fsdaStepOneToAsym_eq_sdaNext_of_posSemidef`, `ptcToAsym_toBandedLRState_eq`,
  `ptc_twoStep_asym_cpqr`, `finFourPtcAsymDf`, `finFourPtcAsymTwoStepWitness`, `PtcCompression`,
  `PtcIterState`, `algFsdaStep`, `algFsdaTrajectory`, `algFsdaExactCompression`,
  `algFsdaExactCompression_spec`, `algFsdaExactSeq`,
  `algFsdaExactSeq_closedForm_linear_and_trailing`: step-`1` embedding, asymmetric two-step PTC +
  deflation witness (`rg = 1 ≠ rh = 2`), and zero-callback trajectory closed-form formulas.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 4 and
Remark 5.1:
* Lines 811--843, 895--902 (Eq. (32)--Eq. (35)): `ptcNlin`, `bandedProdLeft`,
  `ptcPrefixBlocks`, `ptc_closedForm_linear_and_trailing`.
* Eq. (26) (lines 912--946): `ptcNextDeflatedFactors`,
  `ptc_next_deflation_preserves_reconstruction`, `ptc_next_deflation_preserves_symmetry`,
  `ptc_next_deflation_overlap_invariant`.
* Lines 966--968: `dropTrailingProj`, `dropTrailingKernel`, `dropTrailing_l1OpNorm_error_le`,
  `dropPrefixTailProj`, `dropPrefixTailKernel`, `dropPrefixTail_l1OpNorm_error_le`,
  `dropAdTail_l1OpNorm_error_le`.
* Remark 5.1 (1), (3) (lines 1289, 1293): `entryThreshold`, `entryThreshold_isBanded`,
  `entryThreshold_isSymm`, `ptc_threshold_prefix_tail_l1OpNorm_error_le`.

## Formalization Notes

* In `HrGH.tex` line 823, the second term of `L^{Hd}_k(1)` prints `D_0^{A^\top GH} L_{10}^A` as a
  misprint for `D_0^{AGH} L_{10}^A` (cf. `ptc_closedForm_linear_and_trailing`), and lines 815, 823,
  831 write `D_i^{A^\top GH}` rather than Section 2's `D_i^{A^\top HG}`.
* In `HrGH.tex` line 915, $D^{AGHG}_{k+1}$ in $L^G_{k+1}$ is a misprint for $D^{AGHG}_k$, and in
  line 941, $Q^G_{k+1}$ in $L^{Hdt}_{k+1}$ is a misprint for $Q^H_{k+1}$.
* In `HrGH.tex` line 967, the second $L^{Gdt}_k$ is a misprint for $L^{Hdt}_k$, and the product
  ranges `k - 2` / `k - 3` in the trailing part correspond to `k - 1` / `k - 2` as written in the
  three-part decomposition on lines 831 and 839.
* In `HrGH.tex` line 1289 (Remark 5.1 (1)), "$D^G_k$, $D^G_k$ and $D^G_k$" is a misprint for
  "$D^G_k$, $D^H_k$ and $D^A_k$".
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

private theorem isSymm_cong {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (L : Matrix (Fin c) (Fin r) ℝ) : (L * M * Lᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-! ### 1. Next-Step `(k + 1)` Deflation Preservation after PTC (Eq. (26)) -/

section NextStepDeflation

/-- Middle block width `m^{g(2)}_{k+1}` (and `m^{h(2)}_{k+1}` with `rg ↔ rh`) after step-`k`
PTC followed by one FSDA step and deflation. -/
abbrev ptcNextM2 (nlin rg rh ma : ℕ) : ℕ :=
  (rg + ma) + ((nlin + rg + ma) + (nlin + rh + ma))

/-- Transpose of the block column-merge matrix `P_G` mapping `fsdaStepLG` (of a PTC-compressed
`AsymDeflatedFactors` state) onto the deflated 3-part factor `L^{Gd}_{k+1}`. -/
def ptcNextMergeGT (nlin rg rh ma : ℕ) :
    Matrix (Fin ((nlin + ma) + ptcNextM2 nlin rg rh ma + ma))
      (Fin ((nlin + rg + ma) + (rg + ma) + ((nlin + rg + ma) + (nlin + rh + ma)) + (rh + ma)))
      ℝ :=
  let mg := nlin + rg + ma; let mh := nlin + rh + ma
  let ma1 := rg + ma; let m2Next := ptcNextM2 nlin rg rh ma
  let c1Top : Matrix (Fin (nlin + ma)) (Fin mg) ℝ :=
    finFromBlocks (finFromCols (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0) 0 0
      (1 : Matrix (Fin ma) (Fin ma) ℝ)
  let c1Mid : Matrix (Fin m2Next) (Fin mg) ℝ :=
    finFromRows
      (finFromCols (finFromBlocks (0 : Matrix (Fin rg) (Fin nlin) ℝ)
        (1 : Matrix (Fin rg) (Fin rg) ℝ) 0 0) 0) 0
  let c1 := finFromRows (finFromRows c1Top c1Mid) (0 : Matrix (Fin ma) (Fin mg) ℝ)
  let c2 := finFromRows (finFromRows (0 : Matrix (Fin (nlin + ma)) (Fin ma1) ℝ)
    (finFromRows (1 : Matrix (Fin ma1) (Fin ma1) ℝ) 0)) (0 : Matrix (Fin ma) (Fin ma1) ℝ)
  let c3 := finFromRows (finFromRows (0 : Matrix (Fin (nlin + ma)) (Fin (mg + mh)) ℝ)
    (finFromRows 0 (1 : Matrix (Fin (mg + mh)) (Fin (mg + mh)) ℝ)))
    (0 : Matrix (Fin ma) (Fin (mg + mh)) ℝ)
  let selH2 : Matrix (Fin mh) (Fin rh) ℝ :=
    finFromRows (finFromRows 0 (1 : Matrix (Fin rh) (Fin rh) ℝ)) 0
  let c4Mid : Matrix (Fin m2Next) (Fin (rh + ma)) ℝ :=
    finFromRows 0 (finFromRows 0 (finFromCols selH2 0))
  let c4Bot : Matrix (Fin ma) (Fin (rh + ma)) ℝ :=
    finFromCols 0 (1 : Matrix (Fin ma) (Fin ma) ℝ)
  let c4 := finFromRows (finFromRows 0 c4Mid) c4Bot
  finFromCols (finFromCols (finFromCols c1 c2) c3) c4

/-- Block column-merge matrix `P_G` for step-`(k+1)` `G`-deflation after PTC. -/
def ptcNextMergeG (nlin rg rh ma : ℕ) :
    Matrix
      (Fin ((nlin + rg + ma) + (rg + ma) + ((nlin + rg + ma) + (nlin + rh + ma)) + (rh + ma)))
      (Fin ((nlin + ma) + ptcNextM2 nlin rg rh ma + ma)) ℝ :=
  (ptcNextMergeGT nlin rg rh ma)ᵀ

/-- Transpose of the block column-merge matrix `P_{A₁}` mapping `fsdaStepL1A` onto the deflated
2-part factor `L^{Ad}_{1,k+1}`. -/
def ptcNextMergeAT (nlin rg rh ma : ℕ) :
    Matrix (Fin (ptcNextM2 nlin rg rh ma + ma))
      (Fin (ptcNextM2 nlin rg rh ma + (rg + ma))) ℝ :=
  let mg := nlin + rg + ma; let m2Next := ptcNextM2 nlin rg rh ma
  let c1A : Matrix (Fin m2Next) (Fin m2Next) ℝ := 1
  let selG2 : Matrix (Fin mg) (Fin rg) ℝ :=
    finFromRows (finFromRows 0 (1 : Matrix (Fin rg) (Fin rg) ℝ)) 0
  let aMid : Matrix (Fin m2Next) (Fin (rg + ma)) ℝ :=
    finFromRows 0 (finFromCols (finFromRows selG2 0) 0)
  let aBot : Matrix (Fin ma) (Fin (rg + ma)) ℝ :=
    finFromCols 0 (1 : Matrix (Fin ma) (Fin ma) ℝ)
  finFromCols (finFromRows c1A 0) (finFromRows aMid aBot)

/-- Block column-merge matrix `P_{A₁}` for step-`(k+1)` `A`-deflation after PTC. -/
def ptcNextMergeA (nlin rg rh ma : ℕ) :
    Matrix (Fin (ptcNextM2 nlin rg rh ma + (rg + ma)))
      (Fin (ptcNextM2 nlin rg rh ma + ma)) ℝ :=
  (ptcNextMergeAT nlin rg rh ma)ᵀ

/-- Deflated step-`(k + 1)` state `ptcNextDeflatedFactors` produced by running one FSDA step on a
PTC-compressed state `df : AsymDeflatedFactors N nlin rg rh ma` and deflating its low-rank
factors. -/
noncomputable def ptcNextDeflatedFactors {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    AsymDeflatedFactors N (nlin + ma) (ptcNextM2 nlin rg rh ma) (ptcNextM2 nlin rh rg ma) ma :=
  let s := df.toBandedLRState dA dG dH
  let dAGH := fsdaDAGH dA dG dH
  let dAGHG := fsdaDAGHG dA dG dH
  let dATHG := fsdaDAtHG dA dG dH
  let dATHGH := fsdaDAtHGH dA dG dH
  { lG1 := finFromCols df.lG1 df.lG3
    lG2 := finFromCols df.toL1Ad (finFromCols (dAGH * df.toLGd) (dAGHG * df.toLHd))
    lG3 := dAGHG * df.lA22
    lH1 := finFromCols df.lH1 df.lH3
    lH2 := finFromCols df.toL2Ad (finFromCols (dATHG * df.toLHd) (dATHGH * df.toLGd))
    lH3 := dATHGH * df.lA12
    lA12 := dAGH * df.lA12
    lA22 := dATHG * df.lA22
    kGd := (ptcNextMergeG nlin rg rh ma)ᵀ * fsdaStepKG s * ptcNextMergeG nlin rg rh ma
    kHd := (ptcNextMergeG nlin rh rg ma)ᵀ * fsdaStepKH s * ptcNextMergeG nlin rh rg ma
    kAd := (ptcNextMergeA nlin rg rh ma)ᵀ * fsdaStepKA s * ptcNextMergeA nlin rh rg ma }

private theorem ptcNext_factor_G_eq {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaStepLG (df.toBandedLRState dA dG dH) =
      (ptcNextDeflatedFactors df dA dG dH).toLGd * (ptcNextMergeG nlin rg rh ma)ᵀ := by
  rw [ptcNextMergeG, Matrix.transpose_transpose]
  change finFromCols (finFromCols (finFromCols df.toLGd df.toL1Ad)
      (finFromCols (fsdaDAGH dA dG dH * df.toLGd) (fsdaDAGHG dA dG dH * df.toLHd)))
      (fsdaDAGHG dA dG dH * df.toL2Ad) = _
  rw [AsymDeflatedFactors.toLGd_apply, AsymDeflatedFactors.toLGd_apply,
    AsymDeflatedFactors.toL1Ad_apply, AsymDeflatedFactors.toL2Ad_apply]
  dsimp only [ptcNextDeflatedFactors, ptcNextMergeGT]
  rw [AsymDeflatedFactors.toL1Ad_apply]
  simp only [mul_finFromCols]
  congr 1
  · congr 1
    · congr 1
      · simp only [finFromCols_mul_finFromRows, finFromCols_mul_finFromBlocks, mul_finFromCols,
          Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
        rw [finFromCols_add, finFromCols_add]; simp
      · simp
    · simp
  · simp only [AsymDeflatedFactors.toLHd_apply, finFromCols_mul_finFromRows, mul_finFromCols,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    rw [finFromCols_add]; simp [Matrix.mul_assoc]

private theorem ptcNext_factor_H_eq {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaStepLH (df.toBandedLRState dA dG dH) =
      (ptcNextDeflatedFactors df dA dG dH).toLHd * (ptcNextMergeG nlin rh rg ma)ᵀ := by
  rw [ptcNextMergeG, Matrix.transpose_transpose]
  change finFromCols (finFromCols (finFromCols df.toLHd df.toL2Ad)
      (finFromCols (fsdaDAtHG dA dG dH * df.toLHd) (fsdaDAtHGH dA dG dH * df.toLGd)))
      (fsdaDAtHGH dA dG dH * df.toL1Ad) = _
  rw [AsymDeflatedFactors.toLHd_apply, AsymDeflatedFactors.toLHd_apply,
    AsymDeflatedFactors.toL2Ad_apply, AsymDeflatedFactors.toL1Ad_apply]
  dsimp only [ptcNextDeflatedFactors, ptcNextMergeGT]
  rw [AsymDeflatedFactors.toL2Ad_apply]
  simp only [mul_finFromCols]
  congr 1
  · congr 1
    · congr 1
      · simp only [finFromCols_mul_finFromRows, finFromCols_mul_finFromBlocks, mul_finFromCols,
          Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
        rw [finFromCols_add, finFromCols_add]; simp
      · simp
    · simp
  · simp only [AsymDeflatedFactors.toLGd_apply, finFromCols_mul_finFromRows, mul_finFromCols,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    rw [finFromCols_add]; simp [Matrix.mul_assoc]

private theorem ptcNext_factor_A1_eq {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaStepL1A (df.toBandedLRState dA dG dH) =
      (ptcNextDeflatedFactors df dA dG dH).toL1Ad * (ptcNextMergeA nlin rg rh ma)ᵀ := by
  rw [ptcNextMergeA, Matrix.transpose_transpose]
  change finFromCols (finFromCols df.toL1Ad
      (finFromCols (fsdaDAGH dA dG dH * df.toLGd) (fsdaDAGHG dA dG dH * df.toLHd)))
      (fsdaDAGH dA dG dH * df.toL1Ad) = _
  rw [AsymDeflatedFactors.toL1Ad_apply, AsymDeflatedFactors.toL1Ad_apply]
  dsimp only [ptcNextDeflatedFactors, ptcNextMergeAT]
  simp only [mul_finFromCols]
  congr 1
  · simp
  · simp only [AsymDeflatedFactors.toLGd_apply, finFromCols_mul_finFromRows, mul_finFromCols,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    rw [finFromCols_add]; simp [Matrix.mul_assoc]

private theorem ptcNext_factor_A2_eq {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaStepL2A (df.toBandedLRState dA dG dH) =
      (ptcNextDeflatedFactors df dA dG dH).toL2Ad * (ptcNextMergeA nlin rh rg ma)ᵀ := by
  rw [ptcNextMergeA, Matrix.transpose_transpose]
  change finFromCols (finFromCols df.toL2Ad
      (finFromCols (fsdaDAtHG dA dG dH * df.toLHd) (fsdaDAtHGH dA dG dH * df.toLGd)))
      (fsdaDAtHG dA dG dH * df.toL2Ad) = _
  rw [AsymDeflatedFactors.toL2Ad_apply, AsymDeflatedFactors.toL2Ad_apply]
  dsimp only [ptcNextDeflatedFactors, ptcNextMergeAT]
  simp only [mul_finFromCols]
  congr 1
  · simp
  · simp only [AsymDeflatedFactors.toLHd_apply, finFromCols_mul_finFromRows, mul_finFromCols,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    rw [finFromCols_add]; simp [Matrix.mul_assoc]

/-- **Next-step `(k + 1)` deflation reconstruction theorem**: deflating one FSDA step after PTC
preserves the `G`, `H`, and `A` low-rank reconstructions identically. -/
theorem ptc_next_deflation_preserves_reconstruction {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    let s := df.toBandedLRState dA dG dH
    let s1 := fsdaStep s
    let df1 := ptcNextDeflatedFactors df dA dG dH
    df1.reconstructG = s1.lG * s1.kG * s1.lGᵀ ∧
      df1.reconstructH = s1.lH * s1.kH * s1.lHᵀ ∧
      df1.reconstructA = s1.l1A * s1.kA * s1.l2Aᵀ := by
  intro s s1 df1
  refine ⟨?_, ?_, ?_⟩
  · rw [AsymDeflatedFactors.reconstructG_apply, fsdaStep_lG, fsdaStep_kG]
    dsimp only [df1, ptcNextDeflatedFactors]
    rw [ptcNext_factor_G_eq df dA dG dH, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]; rfl
  · rw [AsymDeflatedFactors.reconstructH_apply, fsdaStep_lH, fsdaStep_kH]
    dsimp only [df1, ptcNextDeflatedFactors]
    rw [ptcNext_factor_H_eq df dA dG dH, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]; rfl
  · rw [AsymDeflatedFactors.reconstructA_apply, fsdaStep_l1A, fsdaStep_kA, fsdaStep_l2A]
    dsimp only [df1, ptcNextDeflatedFactors]
    rw [ptcNext_factor_A1_eq df dA dG dH, ptcNext_factor_A2_eq df dA dG dH,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]; rfl

/-- **Next-step `(k + 1)` kernel symmetry theorem**: when the PTC state is symmetric and invertible,
the deflated step-`(k + 1)` kernels `kGd` and `kHd` remain symmetric. -/
theorem ptc_next_deflation_preserves_symmetry {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) {dA dG dH : Matrix (Fin N) (Fin N) ℝ}
    (hs : (df.toBandedLRState dA dG dH).IsSymmFactors)
    (huGH : IsUnit (1 + dG * dH))
    (huCap : IsUnit (1 + fsdaThetaBlk (df.toBandedLRState dA dG dH) *
      fsdaKBlk (df.toBandedLRState dA dG dH))) :
    (ptcNextDeflatedFactors df dA dG dH).kGd.IsSymm ∧
      (ptcNextDeflatedFactors df dA dG dH).kHd.IsSymm := by
  have hs' := fsdaStep_isSymmFactors hs huGH huCap
  refine ⟨?_, ?_⟩
  · dsimp only [ptcNextDeflatedFactors]
    rw [ptcNextMergeG, Matrix.transpose_transpose, ← fsdaStep_kG]
    exact isSymm_cong hs'.2.2.1 (ptcNextMergeGT nlin rg rh ma)
  · dsimp only [ptcNextDeflatedFactors]
    rw [ptcNextMergeG, Matrix.transpose_transpose, ← fsdaStep_kH]
    exact isSymm_cong hs'.2.2.2 (ptcNextMergeGT nlin rh rg ma)

/-- **Structural overlap invariant**: for step `k + 1` after PTC,
`L^{Ad}_{1,k+1}(1) = L^{Gd}_{k+1}(2)`, `L^{Ad}_{2,k+1}(1) = L^{Hd}_{k+1}(2)`, and the linear
prefixes grow strictly by `ma` (`nlin ↦ nlin + ma`). -/
theorem ptc_next_deflation_overlap_invariant {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    let df1 := ptcNextDeflatedFactors df dA dG dH
    df1.lG1 = finFromCols df.lG1 df.lG3 ∧
      df1.lH1 = finFromCols df.lH1 df.lH3 ∧
      df1.toL1Ad = finFromCols df1.lG2 df1.lA12 ∧
      df1.toL2Ad = finFromCols df1.lH2 df1.lA22 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- When `rg = rh`, `ptcNextDeflatedFactors` also lands in `DeflatedFactors`. -/
noncomputable def ptcNextDeflatedFactorsEq {N nlin r ma : ℕ}
    (df : AsymDeflatedFactors N nlin r r ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    DeflatedFactors N (nlin + ma) (ptcNextM2 nlin r r ma) ma :=
  ptcNextDeflatedFactors df dA dG dH

end NextStepDeflation

/-! ### 2. Drop-Threshold Monitoring Step (Lines 966--968) -/

section DropThresholdMonitoring

/-- Projection restricting `(m₁ + m₂)` kernel indices to the leading `m₁` block. -/
def dropTrailingProj (m₁ m₂ : ℕ) : Matrix (Fin (m₁ + m₂)) (Fin m₁) ℝ :=
  finFromRows (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (0 : Matrix (Fin m₂) (Fin m₁) ℝ)

/-- Leading `m₁ × m₁` kernel obtained after discarding a trailing `m₂`-column block. -/
def dropTrailingKernel {m₁ m₂ : ℕ} (K : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) :
    Matrix (Fin m₁) (Fin m₁) ℝ :=
  (dropTrailingProj m₁ m₂)ᵀ * K * dropTrailingProj m₁ m₂

/-- Symmetry preservation for `dropTrailingKernel`. -/
theorem dropTrailingKernel_isSymm {m₁ m₂ : ℕ} {K : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ}
    (hK : K.IsSymm) : (dropTrailingKernel K).IsSymm :=
  isSymm_cong hK (dropTrailingProj m₁ m₂)ᵀ

/-- Equivalence between dropping `B` with `dropTrailingKernel K` and zeroing `B` inside `K`. -/
theorem dropTrailing_reconstruct_eq_zero {N m₁ m₂ : ℕ} (L₀ : Matrix (Fin N) (Fin m₁) ℝ)
    (K : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) :
    L₀ * dropTrailingKernel K * L₀ᵀ =
      finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ) * K *
        (finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ))ᵀ := by
  have hL : L₀ * (dropTrailingProj m₁ m₂)ᵀ = finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ) := by
    simp [dropTrailingProj]
  rw [dropTrailingKernel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
  calc finFromCols L₀ 0 * K * dropTrailingProj m₁ m₂ * L₀ᵀ
      = finFromCols L₀ 0 * K * (L₀ * (dropTrailingProj m₁ m₂)ᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = finFromCols L₀ 0 * K * (finFromCols L₀ 0)ᵀ := by rw [hL]

private theorem l1OpNorm_quad_pair_le {N m₁ m₂ n₂ : ℕ}
    {L₁ L₁' : Matrix (Fin N) (Fin m₁) ℝ} {K : Matrix (Fin m₁) (Fin m₂) ℝ}
    {L₂ L₂' : Matrix (Fin N) (Fin m₂) ℝ} {a b : ℝ}
    (ha : (L₁ - L₁').l1OpNorm ≤ a) (hbf : (L₂ - L₂').linftyOpNorm ≤ (n₂ : ℝ) * b) :
    (L₁ * K * L₂ᵀ - L₁' * K * L₂'ᵀ).l1OpNorm ≤
      a * K.l1OpNorm * L₂.linftyOpNorm + b * (n₂ : ℝ) * L₁'.l1OpNorm * K.l1OpNorm := by
  have h1 : (L₁ - L₁').l1OpNorm * K.l1OpNorm * L₂.linftyOpNorm ≤
      a * K.l1OpNorm * L₂.linftyOpNorm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Matrix.l1OpNorm_nonneg _))
      (Matrix.linftyOpNorm_nonneg _)
  have h2 : L₁'.l1OpNorm * K.l1OpNorm * (L₂ - L₂').linftyOpNorm ≤
      L₁'.l1OpNorm * K.l1OpNorm * ((n₂ : ℝ) * b) :=
    mul_le_mul_of_nonneg_left hbf (mul_nonneg (Matrix.l1OpNorm_nonneg _) (Matrix.l1OpNorm_nonneg _))
  exact (l1OpNorm_asym_quad_sub_le L₁ L₁' K L₂ L₂').trans ((add_le_add h1 h2).trans_eq (by ring))

/-- $\ell^1$ error bound on dropping a trailing block `B` with `B.l1OpNorm ≤ τ`. -/
theorem dropTrailing_l1OpNorm_error_le {N m₁ m₂ : ℕ} (L₀ : Matrix (Fin N) (Fin m₁) ℝ)
    (B : Matrix (Fin N) (Fin m₂) ℝ) (K : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ)
    {τ : ℝ} (hτ : B.l1OpNorm ≤ τ) :
    (finFromCols L₀ B * K * (finFromCols L₀ B)ᵀ - L₀ * dropTrailingKernel K * L₀ᵀ).l1OpNorm ≤
      τ * K.l1OpNorm * ((finFromCols L₀ B).linftyOpNorm + (m₂ : ℝ) * L₀.l1OpNorm) := by
  rw [dropTrailing_reconstruct_eq_zero]
  have hsub : finFromCols L₀ B - finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ) =
      finFromCols (0 : Matrix (Fin N) (Fin m₁) ℝ) B := by rw [finFromCols_sub, sub_self, sub_zero]
  have ha : (finFromCols L₀ B - finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ)).l1OpNorm ≤ τ := by
    simpa [hsub] using hτ
  have hbf : (finFromCols L₀ B - finFromCols L₀ (0 : Matrix (Fin N) (Fin m₂) ℝ)).linftyOpNorm ≤
      (m₂ : ℝ) * τ := by
    rw [hsub, linftyOpNorm_finFromCols_zero_left]
    exact (linftyOpNorm_le_mul_l1OpNorm B).trans (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg m₂))
  exact (l1OpNorm_quad_pair_le ha hbf (K := K)).trans_eq
    (by rw [l1OpNorm_finFromCols_zero_right]; ring)

/-- Projection dropping an interior `m₂`-column tail (such as the last `ma` columns of
`L^{Gdt}_k(1)`) from `finFromCols (finFromCols L₁₁ L₁₂) L₂`. -/
def dropPrefixTailProj (m₁ m₂ m₃ : ℕ) : Matrix (Fin (m₁ + m₂ + m₃)) (Fin (m₁ + m₃)) ℝ :=
  finFromBlocks (finFromRows (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (0 : Matrix (Fin m₂) (Fin m₁) ℝ))
    0 0 (1 : Matrix (Fin m₃) (Fin m₃) ℝ)

/-- Compressed kernel after dropping the interior `m₂`-column tail. -/
def dropPrefixTailKernel {m₁ m₂ m₃ : ℕ}
    (K : Matrix (Fin (m₁ + m₂ + m₃)) (Fin (m₁ + m₂ + m₃)) ℝ) :
    Matrix (Fin (m₁ + m₃)) (Fin (m₁ + m₃)) ℝ :=
  (dropPrefixTailProj m₁ m₂ m₃)ᵀ * K * dropPrefixTailProj m₁ m₂ m₃

/-- Symmetry preservation for `dropPrefixTailKernel`. -/
theorem dropPrefixTailKernel_isSymm {m₁ m₂ m₃ : ℕ}
    {K : Matrix (Fin (m₁ + m₂ + m₃)) (Fin (m₁ + m₂ + m₃)) ℝ} (hK : K.IsSymm) :
    (dropPrefixTailKernel K).IsSymm :=
  isSymm_cong hK (dropPrefixTailProj m₁ m₂ m₃)ᵀ

/-- $\ell^1$ error bound on discarding the trailing `m₂` block `L₁₂` of the linear prefix when
`L₁₂.l1OpNorm ≤ τ`. -/
theorem dropPrefixTail_l1OpNorm_error_le {N m₁ m₂ m₃ : ℕ}
    (L₁₁ : Matrix (Fin N) (Fin m₁) ℝ) (L₁₂ : Matrix (Fin N) (Fin m₂) ℝ)
    (L₂ : Matrix (Fin N) (Fin m₃) ℝ) (K : Matrix (Fin (m₁ + m₂ + m₃)) (Fin (m₁ + m₂ + m₃)) ℝ)
    {τ : ℝ} (hτ : L₁₂.l1OpNorm ≤ τ) :
    (finFromCols (finFromCols L₁₁ L₁₂) L₂ * K * (finFromCols (finFromCols L₁₁ L₁₂) L₂)ᵀ -
        finFromCols L₁₁ L₂ * dropPrefixTailKernel K * (finFromCols L₁₁ L₂)ᵀ).l1OpNorm ≤
      τ * K.l1OpNorm *
        ((finFromCols (finFromCols L₁₁ L₁₂) L₂).linftyOpNorm +
          (m₂ : ℝ) * (finFromCols L₁₁ L₂).l1OpNorm) := by
  have hL : finFromCols L₁₁ L₂ * (dropPrefixTailProj m₁ m₂ m₃)ᵀ =
      finFromCols (finFromCols L₁₁ (0 : Matrix (Fin N) (Fin m₂) ℝ)) L₂ := by
    simp [dropPrefixTailProj]
  have hrec : finFromCols L₁₁ L₂ * dropPrefixTailKernel K * (finFromCols L₁₁ L₂)ᵀ =
      finFromCols (finFromCols L₁₁ 0) L₂ * K * (finFromCols (finFromCols L₁₁ 0) L₂)ᵀ := by
    rw [dropPrefixTailKernel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
    calc finFromCols (finFromCols L₁₁ 0) L₂ * K * dropPrefixTailProj m₁ m₂ m₃ *
          (finFromCols L₁₁ L₂)ᵀ
        = finFromCols (finFromCols L₁₁ 0) L₂ * K *
            (finFromCols L₁₁ L₂ * (dropPrefixTailProj m₁ m₂ m₃)ᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = finFromCols (finFromCols L₁₁ 0) L₂ * K * (finFromCols (finFromCols L₁₁ 0) L₂)ᵀ := by
          rw [hL]
  rw [hrec]
  have hsub : finFromCols (finFromCols L₁₁ L₁₂) L₂ -
      finFromCols (finFromCols L₁₁ (0 : Matrix (Fin N) (Fin m₂) ℝ)) L₂ =
      finFromCols (finFromCols (0 : Matrix (Fin N) (Fin m₁) ℝ) L₁₂)
        (0 : Matrix (Fin N) (Fin m₃) ℝ) := by
    rw [finFromCols_sub, finFromCols_sub, sub_self, sub_zero, sub_self]
  have ha : (finFromCols (finFromCols L₁₁ L₁₂) L₂ -
      finFromCols (finFromCols L₁₁ (0 : Matrix (Fin N) (Fin m₂) ℝ)) L₂).l1OpNorm ≤ τ := by
    simpa [hsub] using hτ
  have hbf : (finFromCols (finFromCols L₁₁ L₁₂) L₂ -
      finFromCols (finFromCols L₁₁ (0 : Matrix (Fin N) (Fin m₂) ℝ)) L₂).linftyOpNorm ≤
      (m₂ : ℝ) * τ := by
    rw [hsub, linftyOpNorm_finFromCols_zero_right, linftyOpNorm_finFromCols_zero_left]
    exact (linftyOpNorm_le_mul_l1OpNorm L₁₂).trans
      (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg m₂))
  have hl0 : (finFromCols (finFromCols L₁₁ (0 : Matrix (Fin N) (Fin m₂) ℝ)) L₂).l1OpNorm =
      (finFromCols L₁₁ L₂).l1OpNorm := by
    rw [l1OpNorm_finFromCols_eq, l1OpNorm_finFromCols_zero_right, ← l1OpNorm_finFromCols_eq]
  exact (l1OpNorm_quad_pair_le ha hbf (K := K)).trans_eq (by rw [hl0]; ring)

/-- $\ell^1$ error bound on discarding the trailing `ma` blocks `lA12` (when `≤ τ_g`) and `lA22`
(when `≤ τ_h`) from `ptcL1Adt = [QG, lA12]` and `ptcL2Adt = [QH, lA22]`. -/
theorem dropAdTail_l1OpNorm_error_le {N rg rh ma : ℕ}
    (QG : Matrix (Fin N) (Fin rg) ℝ) (lA12 : Matrix (Fin N) (Fin ma) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (lA22 : Matrix (Fin N) (Fin ma) ℝ)
    (K : Matrix (Fin (rg + ma)) (Fin (rh + ma)) ℝ) {τ_g τ_h : ℝ}
    (hτg : lA12.l1OpNorm ≤ τ_g) (hτh : lA22.l1OpNorm ≤ τ_h) :
    let K0 := (dropTrailingProj rg ma)ᵀ * K * dropTrailingProj rh ma
    (finFromCols QG lA12 * K * (finFromCols QH lA22)ᵀ - QG * K0 * QHᵀ).l1OpNorm ≤
      τ_g * K.l1OpNorm * (finFromCols QH lA22).linftyOpNorm +
        τ_h * (ma : ℝ) * QG.l1OpNorm * K.l1OpNorm := by
  intro K0
  have hG : QG * (dropTrailingProj rg ma)ᵀ = finFromCols QG (0 : Matrix (Fin N) (Fin ma) ℝ) := by
    simp [dropTrailingProj]
  have hH : QH * (dropTrailingProj rh ma)ᵀ = finFromCols QH (0 : Matrix (Fin N) (Fin ma) ℝ) := by
    simp [dropTrailingProj]
  have hrec : QG * K0 * QHᵀ = finFromCols QG 0 * K * (finFromCols QH 0)ᵀ := by
    dsimp only [K0]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG]
    calc finFromCols QG 0 * K * dropTrailingProj rh ma * QHᵀ
        = finFromCols QG 0 * K * (QH * (dropTrailingProj rh ma)ᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = finFromCols QG 0 * K * (finFromCols QH 0)ᵀ := by rw [hH]
  rw [hrec]
  have hs1 : finFromCols QG lA12 - finFromCols QG (0 : Matrix (Fin N) (Fin ma) ℝ) =
      finFromCols 0 lA12 := by rw [finFromCols_sub, sub_self, sub_zero]
  have hs2 : finFromCols QH lA22 - finFromCols QH (0 : Matrix (Fin N) (Fin ma) ℝ) =
      finFromCols 0 lA22 := by rw [finFromCols_sub, sub_self, sub_zero]
  have ha : (finFromCols QG lA12 - finFromCols QG (0 : Matrix (Fin N) (Fin ma) ℝ)).l1OpNorm ≤
      τ_g := by
    simpa [hs1] using hτg
  have hbf : (finFromCols QH lA22 - finFromCols QH (0 : Matrix (Fin N) (Fin ma) ℝ)).linftyOpNorm ≤
      (ma : ℝ) * τ_h := by
    rw [hs2, linftyOpNorm_finFromCols_zero_left]
    exact (linftyOpNorm_le_mul_l1OpNorm lA22).trans
      (mul_le_mul_of_nonneg_left hτh (Nat.cast_nonneg ma))
  simpa [l1OpNorm_finFromCols_zero_right] using l1OpNorm_quad_pair_le ha hbf (K := K)

end DropThresholdMonitoring

/-! ### 3. Non-Degenerate `Fin 4` Rank-Deficient PTC Witnesses -/

section Witnesses

/-- Concrete `4 × 4` deflated factor state (`nlin = 1, m2 = 2, ma = 1`) with rank-`1` middle
blocks `lG2`, `lH2`, symmetric tridiagonal kernels `kGd`, `kHd`, and nonsymmetric `kAd`. -/
noncomputable def finFourPtcDf : DeflatedFactors 4 1 2 1 where
  lG1 := Matrix.of ![![1], ![0], ![1], ![0]]
  lG2 := Matrix.vecMulVec ![1, 2, 0, 1] ![1, 2]
  lG3 := Matrix.of ![![0], ![1], ![1], ![1]]
  lH1 := Matrix.of ![![0], ![1], ![0], ![1]]
  lH2 := Matrix.vecMulVec ![1, -1, 2, 0] ![1, 3]
  lH3 := Matrix.of ![![1], ![1], ![0], ![1]]
  lA12 := Matrix.of ![![1 / 2], ![1], ![0], ![-(1 / 2)]]
  lA22 := Matrix.of ![![1], ![-(1 / 2)], ![1 / 2], ![0]]
  kGd := Matrix.of fun i j : Fin 4 ↦
    if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / 2 else 0
  kHd := Matrix.of fun i j : Fin 4 ↦
    if i = j then 3 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / 4) else 0
  kAd := Matrix.of fun i j : Fin 3 ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2
    else if i = j then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 1 / 2 else 0

/-- Field evaluation for `finFourPtcDf.lG2`. -/
theorem finFourPtcDf_lG2_eq :
    finFourPtcDf.lG2 = Matrix.vecMulVec ![1, 2, 0, 1] ![1, 2] := rfl

/-- Field evaluation for `finFourPtcDf.lH2`. -/
theorem finFourPtcDf_lH2_eq :
    finFourPtcDf.lH2 = Matrix.vecMulVec ![1, -1, 2, 0] ![1, 3] := rfl

/-- Field evaluation for `finFourPtcDf.lA12`. -/
theorem finFourPtcDf_lA12_eq :
    finFourPtcDf.lA12 = Matrix.of ![![1 / 2], ![1], ![0], ![-(1 / 2)]] := rfl

/-- Field evaluation for `finFourPtcDf.lA22`. -/
theorem finFourPtcDf_lA22_eq :
    finFourPtcDf.lA22 = Matrix.of ![![1], ![-(1 / 2)], ![1 / 2], ![0]] := rfl

/-- Field evaluation for `finFourPtcDf.kAd`. -/
theorem finFourPtcDf_kAd_eq :
    finFourPtcDf.kAd = Matrix.of fun i j : Fin 3 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2
      else if i = j then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 1 / 2 else 0 := rfl

private theorem finFourPtcDf_ranks :
    finFourPtcDf.lG2.rank = 1 ∧ finFourPtcDf.lH2.rank = 1 := by
  refine ⟨?_, ?_⟩
  · have hle : finFourPtcDf.lG2.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hne : finFourPtcDf.lG2.rank ≠ 0 := by
      intro hz
      have h0 : (finFourPtcDf.lG2 *ᵥ ![1, 0]) ∈ LinearMap.range finFourPtcDf.lG2.mulVecLin :=
        ⟨![1, 0], rfl⟩
      rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at h0
      have h00 := congrFun h0 0
      simp [finFourPtcDf, Matrix.mulVec, Matrix.vecMulVec] at h00
    omega
  · have hle : finFourPtcDf.lH2.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hne : finFourPtcDf.lH2.rank ≠ 0 := by
      intro hz
      have h0 : (finFourPtcDf.lH2 *ᵥ ![1, 0]) ∈ LinearMap.range finFourPtcDf.lH2.mulVecLin :=
        ⟨![1, 0], rfl⟩
      rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at h0
      have h00 := congrFun h0 0
      simp [finFourPtcDf, Matrix.mulVec, Matrix.vecMulVec] at h00
    omega

/-- Exact zero-error `Fin 4` CPQR compression witness compressing `m2 = 2` middle columns down to
`rank = 1` with unitary columns, symmetry preservation, and `(k + 1)` deflation preservation. -/
theorem finFourPtcExactWitness :
    ∃ (QG : Matrix (Fin 4) (Fin 1) ℝ) (UG : Matrix (Fin 1) (Fin 2) ℝ)
      (QH : Matrix (Fin 4) (Fin 1) ℝ) (UH : Matrix (Fin 1) (Fin 2) ℝ),
      QG.IsUnitaryCols ∧ QH.IsUnitaryCols ∧
      finFourPtcDf.reconstructG ≠ 0 ∧ finFourPtcDf.reconstructH ≠ 0 ∧
      finFourPtcDf.reconstructA ≠ 0 ∧
      ptcLGdt finFourPtcDf QG * ptcKGdt finFourPtcDf UG * (ptcLGdt finFourPtcDf QG)ᵀ =
        finFourPtcDf.reconstructG ∧
      ptcLHdt finFourPtcDf QH * ptcKHdt finFourPtcDf UH * (ptcLHdt finFourPtcDf QH)ᵀ =
        finFourPtcDf.reconstructH ∧
      ptcL1Adt finFourPtcDf QG * ptcKAdt finFourPtcDf UG UH * (ptcL2Adt finFourPtcDf QH)ᵀ =
        finFourPtcDf.reconstructA ∧
      (ptcKGdt finFourPtcDf UG).IsSymm ∧ (ptcKHdt finFourPtcDf UH).IsSymm ∧
      let dfPtc := ptcToAsym finFourPtcDf QG UG QH UH
      let dfNext := ptcNextDeflatedFactors dfPtc finFourWitnessInit.dA0 finFourWitnessInit.dG0
        finFourWitnessInit.dH0
      let s1 := fsdaStep (dfPtc.toBandedLRState finFourWitnessInit.dA0 finFourWitnessInit.dG0
        finFourWitnessInit.dH0)
      dfNext.reconstructG = s1.lG * s1.kG * s1.lGᵀ ∧
        dfNext.reconstructH = s1.lH * s1.kH * s1.lHᵀ ∧
        dfNext.reconstructA = s1.l1A * s1.kA * s1.l2Aᵀ := by
  have hlt : ∀ {r c₁ c₂} (A : Matrix (Fin r) (Fin c₁) ℝ) (B : Matrix (Fin r) (Fin c₂) ℝ)
      (i : Fin r) (j : Fin (c₁ + c₂)) (h : (j : ℕ) < c₁), finFromCols A B i j = A i ⟨j, h⟩ := by
    intro r c₁ c₂ A B i j h
    have hj : finSumFinEquiv.symm j = Sum.inl ⟨j, h⟩ := by rw [Equiv.symm_apply_eq]; ext; simp
    simp [finFromCols_def, hj]
  have hge : ∀ {r c₁ c₂} (A : Matrix (Fin r) (Fin c₁) ℝ) (B : Matrix (Fin r) (Fin c₂) ℝ)
      (i : Fin r) (j : Fin (c₁ + c₂)) (h : c₁ ≤ (j : ℕ)),
      finFromCols A B i j = B i ⟨(j : ℕ) - c₁, by omega⟩ := by
    intro r c₁ c₂ A B i j h
    have hj : finSumFinEquiv.symm j = Sum.inr ⟨(j : ℕ) - c₁, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp [Nat.add_sub_of_le h]
    simp [finFromCols_def, hj]
  obtain ⟨rG, rH⟩ := finFourPtcDf_ranks
  obtain ⟨QG0, UG0, QH0, UH0, hQG, hQH, hG, hH, _, _, _, _, _, _, _⟩ :=
    ptc_exists_exact_cpqr finFourPtcDf
  let eG : Fin finFourPtcDf.lG2.rank ≃ Fin 1 := finCongr rG
  let eH : Fin finFourPtcDf.lH2.rank ≃ Fin 1 := finCongr rH
  let QG : Matrix (Fin 4) (Fin 1) ℝ := QG0.submatrix id eG.symm
  let UG : Matrix (Fin 1) (Fin 2) ℝ := UG0.submatrix eG.symm id
  let QH : Matrix (Fin 4) (Fin 1) ℝ := QH0.submatrix id eH.symm
  let UH : Matrix (Fin 1) (Fin 2) ℝ := UH0.submatrix eH.symm id
  have hG' : finFourPtcDf.lG2 = QG * UG := by
    rw [hG]; ext i j; simp only [Matrix.mul_apply, QG, UG, Matrix.submatrix_apply, id_eq]
    exact (eG.symm.sum_comp (fun x ↦ QG0 i x * UG0 x j)).symm
  have hH' : finFourPtcDf.lH2 = QH * UH := by
    rw [hH]; ext i j; simp only [Matrix.mul_apply, QH, UH, Matrix.submatrix_apply, id_eq]
    exact (eH.symm.sum_comp (fun x ↦ QH0 i x * UH0 x j)).symm
  have hQG' : QG.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff] at hQG ⊢; ext i j
    simpa [QG, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQG (eG.symm i)) (eG.symm j)
  have hQH' : QH.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff] at hQH ⊢; ext i j
    simpa [QH, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQH (eH.symm i)) (eH.symm j)
  have hkGs : finFourPtcDf.kGd.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [finFourPtcDf]
  have hkHs : finFourPtcDf.kHd.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [finFourPtcDf]
  have hrecG0 : finFourPtcDf.reconstructG ≠ 0 := by
    have rowG : ∀ j : Fin 4, finFourPtcDf.toLGd 2 j = ![1, 0, 0, 1] j := fun j ↦ by
      fin_cases j <;> first
        | (rw [AsymDeflatedFactors.toLGd_apply, hlt _ _ _ _ (by decide), hlt _ _ _ _ (by decide)];
            simp [finFourPtcDf])
        | (rw [AsymDeflatedFactors.toLGd_apply, hlt _ _ _ _ (by decide), hge _ _ _ _ (by decide)];
            simp [finFourPtcDf, Matrix.vecMulVec])
        | (rw [AsymDeflatedFactors.toLGd_apply, hge _ _ _ _ (by decide)]; simp [finFourPtcDf])
    intro h0; have h22 := congrFun (congrFun h0 2) 2
    rw [AsymDeflatedFactors.reconstructG_apply] at h22
    simp only [Matrix.mul_apply, rowG, Matrix.transpose_apply] at h22
    simp [Fin.sum_univ_four, finFourPtcDf] at h22
  have hrecH0 : finFourPtcDf.reconstructH ≠ 0 := by
    have rowH : ∀ j : Fin 4, finFourPtcDf.toLHd 2 j = ![0, 2, 6, 0] j := fun j ↦ by
      fin_cases j
      · rw [AsymDeflatedFactors.toLHd_apply, hlt _ _ _ _ (by decide), hlt _ _ _ _ (by decide)]
        simp [finFourPtcDf]
      · rw [AsymDeflatedFactors.toLHd_apply, hlt _ _ _ _ (by decide), hge _ _ _ _ (by decide)]
        simp [finFourPtcDf, Matrix.vecMulVec]
      · rw [AsymDeflatedFactors.toLHd_apply, hlt _ _ _ _ (by decide), hge _ _ _ _ (by decide)]
        simp [finFourPtcDf, Matrix.vecMulVec]; norm_num
      · rw [AsymDeflatedFactors.toLHd_apply, hge _ _ _ _ (by decide)]; simp [finFourPtcDf]
    intro h0; have h22 := congrFun (congrFun h0 2) 2
    rw [AsymDeflatedFactors.reconstructH_apply] at h22
    simp only [Matrix.mul_apply, rowH, Matrix.transpose_apply] at h22
    simp [Fin.sum_univ_four, finFourPtcDf] at h22; norm_num at h22
  have hrecA0 : finFourPtcDf.reconstructA ≠ 0 := by
    have r1 : ∀ j : Fin 3, finFourPtcDf.toL1Ad 0 j = ![1, 2, 1 / 2] j := fun j ↦ by
      fin_cases j <;> first
        | (rw [AsymDeflatedFactors.toL1Ad_apply, hlt _ _ _ _ (by decide)];
            simp [finFourPtcDf, Matrix.vecMulVec])
        | (rw [AsymDeflatedFactors.toL1Ad_apply, hge _ _ _ _ (by decide)]; simp [finFourPtcDf])
    have r2 : ∀ j : Fin 3, finFourPtcDf.toL2Ad 0 j = ![1, 3, 1] j := fun j ↦ by
      fin_cases j <;> first
        | (rw [AsymDeflatedFactors.toL2Ad_apply, hlt _ _ _ _ (by decide)];
            simp [finFourPtcDf, Matrix.vecMulVec])
        | (rw [AsymDeflatedFactors.toL2Ad_apply, hge _ _ _ _ (by decide)]; simp [finFourPtcDf])
    intro h0; have h00 := congrFun (congrFun h0 0) 0
    rw [AsymDeflatedFactors.reconstructA_apply] at h00
    simp only [Matrix.mul_apply, r1, r2, Matrix.transpose_apply] at h00
    simp [Fin.sum_univ_three, finFourPtcDf] at h00; norm_num at h00
  obtain ⟨hE1, hE2, hE3⟩ := ptc_exact_reconstruction finFourPtcDf hG' hH'
  have hNext := ptc_next_deflation_preserves_reconstruction (ptcToAsym finFourPtcDf QG UG QH UH)
    finFourWitnessInit.dA0 finFourWitnessInit.dG0 finFourWitnessInit.dH0
  exact ⟨QG, UG, QH, UH, hQG', hQH', hrecG0, hrecH0, hrecA0, hE1, hE2, hE3,
    ptcKGdt_isSymm finFourPtcDf UG hkGs, ptcKHdt_isSymm finFourPtcDf UH hkHs, hNext⟩

/-- Approximate `Fin 4` PTC truncation witness with nonzero residual `dLG ≠ 0`, unitary-column
`QG`, and explicit `O(τ_g)` error bound. -/
theorem finFourPtcApproxWitness :
    let QG : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1 / 2], ![1 / 2], ![1 / 2]]
    let UG : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 4]]
    let dLG : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 40
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 40 else 0
    let df := { finFourPtcDf with lG2 := QG * UG + dLG }
    QG.IsUnitaryCols ∧ dLG ≠ 0 ∧ dLG.l1OpNorm ≤ 1 / 20 ∧
      (df.reconstructG - ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ).l1OpNorm ≤
        (1 / 20 : ℝ) * df.kGd.l1OpNorm *
          (df.toLGd.linftyOpNorm + 2 * (df.toLGd.l1OpNorm + 1 / 20)) := by
  intro QG UG dLG df
  have htol : dLG.l1OpNorm ≤ 1 / 20 := by
    rw [Matrix.l1OpNorm_eq_sup_sum]
    have hsup : (Finset.univ.sup fun j : Fin 2 ↦ ∑ i : Fin 4, ‖dLG i j‖₊) ≤
        ⟨1 / 20, by norm_num⟩ := by
      refine Finset.sup_le fun j _ ↦ ?_
      change ((∑ i : Fin 4, ‖dLG i j‖₊ : NNReal) : ℝ) ≤ (1 / 20 : ℝ)
      rw [NNReal.coe_sum]
      fin_cases j <;> (simp [Fin.sum_univ_four, dLG, Real.norm_eq_abs]; norm_num)
    exact NNReal.coe_le_coe.mpr hsup
  refine ⟨?_, ?_, htol, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [QG, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [dLG] at h00
  · simpa [df] using ptcG_l1OpNorm_error_le_of_tol df (rfl : df.lG2 = QG * UG + dLG) htol

end Witnesses

/-! ### 4. Closed-Form Linear-Growth and Trailing Product Formulas (Lines 815--840, 898--900) -/

section ClosedFormProducts

/-- Linear prefix width `k * ma` defined recursively so `ptcNlin ma (k + 1) = ptcNlin ma k + ma`
holds definitionally. -/
def ptcNlin (ma : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ptcNlin ma k + ma

@[simp] theorem ptcNlin_zero (ma : ℕ) : ptcNlin ma 0 = 0 := rfl
@[simp] theorem ptcNlin_succ (ma k : ℕ) : ptcNlin ma (k + 1) = ptcNlin ma k + ma := rfl

/-- Linear identity `ptcNlin ma k = k * ma`. -/
theorem ptcNlin_eq_mul (ma k : ℕ) : ptcNlin ma k = k * ma := by
  induction k with
  | zero => simp
  | succ k ih => rw [ptcNlin_succ, ih, Nat.add_mul, Nat.one_mul]

/-- Left-ordered matrix product `M (k - 1) * ... * M 0` (`1` when `k = 0`), corresponding to
`\prod_{i=k-1}^{0} M_i`. -/
def bandedProdLeft {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 => M k * bandedProdLeft M k

@[simp] theorem bandedProdLeft_zero {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) :
    bandedProdLeft M 0 = 1 := rfl
@[simp] theorem bandedProdLeft_succ {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    bandedProdLeft M (k + 1) = M k * bandedProdLeft M k := rfl

/-- Recursive `k`-block horizontal concatenation `[B 0, B 1, ..., B (k - 1)]` matching width
`ptcNlin ma k`. -/
def ptcPrefixBlocks {N ma : ℕ} (B : ℕ → Matrix (Fin N) (Fin ma) ℝ) :
    ∀ k : ℕ, Matrix (Fin N) (Fin (ptcNlin ma k)) ℝ
  | 0 => 0
  | k + 1 => finFromCols (ptcPrefixBlocks B k) (B k)

/-- Index bound `ptcNlin ma j + (c : ℕ) < ptcNlin ma k` whenever `j < k`. -/
theorem ptcNlin_add_lt {ma j k : ℕ} (hj : j < k) (c : Fin ma) :
    ptcNlin ma j + (c : ℕ) < ptcNlin ma k := by
  have hj1 : j + 1 ≤ k := hj
  have hmono : ∀ a b : ℕ, a ≤ b → ptcNlin ma a ≤ ptcNlin ma b := fun a b h ↦ by
    rw [ptcNlin_eq_mul, ptcNlin_eq_mul]; exact Nat.mul_le_mul_right ma h
  have hlt : ptcNlin ma j + (c : ℕ) < ptcNlin ma (j + 1) := by
    rw [ptcNlin_succ]; exact Nat.add_lt_add_left c.isLt _
  exact lt_of_lt_of_le hlt (hmono (j + 1) k hj1)

/-- Extracting block `j < k` from `ptcPrefixBlocks B k` recovers `B j`. -/
theorem ptcPrefixBlocks_extract {N ma : ℕ} (B : ℕ → Matrix (Fin N) (Fin ma) ℝ) :
    ∀ {k j : ℕ} (hj : j < k) (r : Fin N) (c : Fin ma),
      ptcPrefixBlocks B k r ⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hj c⟩ = B j r c := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj r c
    change finFromCols (ptcPrefixBlocks B k) (B k) r
      ⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hj c⟩ = B j r c
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
    · have hcast : (⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hj c⟩ : Fin (ptcNlin ma k + ma)) =
          Fin.castAdd ma ⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hjk c⟩ := rfl
      have hsym : finSumFinEquiv.symm
          (Fin.castAdd ma (⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hjk c⟩ :
            Fin (ptcNlin ma k))) =
          Sum.inl ⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hjk c⟩ :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [hcast, finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, hsym]
      exact ih hjk r c
    · have hnat : (⟨ptcNlin ma j + (c : ℕ), ptcNlin_add_lt hj c⟩ : Fin (ptcNlin ma j + ma)) =
          Fin.natAdd (ptcNlin ma j) c := rfl
      have hsym : finSumFinEquiv.symm (Fin.natAdd (ptcNlin ma j) c) = Sum.inr c :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [hnat, finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, hsym]
      rfl

private theorem ptc_closedForm_linear_and_trailing_aux {N ma : ℕ}
    (dA dG dH : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ)
    (rg rh : ℕ → ℕ)
    (df : ∀ s : ℕ, AsymDeflatedFactors N (ptcNlin ma s) (rg s) (rh s) ma)
    (h0G3 : (df 0).lG3 = fsdaDAGHG (dA 0) (dG 0) (dH 0) * l20)
    (h0H3 : (df 0).lH3 = fsdaDAtHGH (dA 0) (dG 0) (dH 0) * l10)
    (h0A1 : (df 0).lA12 = fsdaDAGH (dA 0) (dG 0) (dH 0) * l10)
    (h0A2 : (df 0).lA22 = fsdaDAtHG (dA 0) (dG 0) (dH 0) * l20)
    (hstepG1 : ∀ s : ℕ, (df (s + 1)).lG1 = finFromCols (df s).lG1 (df s).lG3)
    (hstepH1 : ∀ s : ℕ, (df (s + 1)).lH1 = finFromCols (df s).lH1 (df s).lH3)
    (hstepG3 : ∀ s : ℕ, (df (s + 1)).lG3 =
      fsdaDAGHG (dA (s + 1)) (dG (s + 1)) (dH (s + 1)) * (df s).lA22)
    (hstepH3 : ∀ s : ℕ, (df (s + 1)).lH3 =
      fsdaDAtHGH (dA (s + 1)) (dG (s + 1)) (dH (s + 1)) * (df s).lA12)
    (hstepA1 : ∀ s : ℕ, (df (s + 1)).lA12 =
      fsdaDAGH (dA (s + 1)) (dG (s + 1)) (dH (s + 1)) * (df s).lA12)
    (hstepA2 : ∀ s : ℕ, (df (s + 1)).lA22 =
      fsdaDAtHG (dA (s + 1)) (dG (s + 1)) (dH (s + 1)) * (df s).lA22) :
    let prodAGH := bandedProdLeft (fun i ↦ fsdaDAGH (dA i) (dG i) (dH i))
    let prodATHG := bandedProdLeft (fun i ↦ fsdaDAtHG (dA i) (dG i) (dH i))
    let termG : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAGHG (dA j) (dG j) (dH j) * (prodATHG j * l20)
    let termH : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAtHGH (dA j) (dG j) (dH j) * (prodAGH j * l10)
    ∀ s : ℕ,
      (df s).lA12 = prodAGH (s + 1) * l10 ∧
      (df s).lA22 = prodATHG (s + 1) * l20 ∧
      (df s).lG3 = termG s ∧
      (df s).lH3 = termH s ∧
      (df s).lG1 = ptcPrefixBlocks termG s ∧
      (df s).lH1 = ptcPrefixBlocks termH s := by
  intro prodAGH prodATHG termG termH s
  induction s with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0A1]; simp [prodAGH]
    · rw [h0A2]; simp [prodATHG]
    · rw [h0G3]; simp [termG, prodATHG]
    · rw [h0H3]; simp [termH, prodAGH]
    · ext r c; exact Fin.elim0 c
    · ext r c; exact Fin.elim0 c
  | succ s ih =>
    rcases ih with ⟨ihA1, ihA2, ihG3, ihH3, ihG1, ihH1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstepA1 s, ihA1, ← Matrix.mul_assoc]; rfl
    · rw [hstepA2 s, ihA2, ← Matrix.mul_assoc]; rfl
    · rw [hstepG3 s, ihA2]
    · rw [hstepH3 s, ihA1]
    · rw [hstepG1 s, ihG1, ihG3]; rfl
    · rw [hstepH1 s, ihH1, ihH3]; rfl

/-- Applying `ptcNextDeflatedFactors` satisfies the one-step linear-prefix and trailing-block
recurrence equations. -/
theorem ptcNextDeflatedFactors_step_recurrence {N nlin rg rh ma : ℕ}
    (df : AsymDeflatedFactors N nlin rg rh ma) (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    let df1 := ptcNextDeflatedFactors df dA dG dH
    df1.lG1 = finFromCols df.lG1 df.lG3 ∧
      df1.lH1 = finFromCols df.lH1 df.lH3 ∧
      df1.lG3 = fsdaDAGHG dA dG dH * df.lA22 ∧
      df1.lH3 = fsdaDAtHGH dA dG dH * df.lA12 ∧
      df1.lA12 = fsdaDAGH dA dG dH * df.lA12 ∧
      df1.lA22 = fsdaDAtHG dA dG dH * df.lA22 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ClosedFormProducts

/-! ### 5. Elementwise Thresholding Perturbations (Remark 5.1 (1), (3), Lines 1289, 1293) -/

section ThresholdPerturbation

/-- Elementwise `tol`-thresholding operator zeroing entries with `|M i j| < tol`. -/
noncomputable def entryThreshold {m n : ℕ} (tol : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if |M i j| < tol then 0 else M i j

/-- Definitional unfolding of `entryThreshold`. -/
theorem entryThreshold_def {m n : ℕ} (tol : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    entryThreshold tol M = Matrix.of fun i j ↦ if |M i j| < tol then 0 else M i j := rfl

@[simp, grind =] theorem entryThreshold_apply {m n : ℕ} (tol : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    entryThreshold tol M i j = if |M i j| < tol then 0 else M i j := rfl

/-- Transpose commutes with elementwise thresholding. -/
theorem entryThreshold_transpose {m n : ℕ} (tol : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (entryThreshold tol M)ᵀ = entryThreshold tol Mᵀ := by
  ext i j
  rw [Matrix.transpose_apply, entryThreshold_apply, entryThreshold_apply, Matrix.transpose_apply]

/-- Strict entrywise error bound `|M i j - entryThreshold tol M i j| < tol` for `0 < tol`. -/
theorem entryThreshold_sub_abs_lt {m n : ℕ} {tol : ℝ} (htol : 0 < tol)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j - entryThreshold tol M i j| < tol := by
  rw [entryThreshold_apply]
  split_ifs with h
  · simpa [sub_zero] using h
  · simpa [sub_self, abs_zero] using htol

/-- Weak entrywise error bound `|M i j - entryThreshold tol M i j| ≤ tol` for `0 ≤ tol`. -/
theorem entryThreshold_sub_abs_le {m n : ℕ} {tol : ℝ} (htol : 0 ≤ tol)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j - entryThreshold tol M i j| ≤ tol := by
  rw [entryThreshold_apply]
  split_ifs with h
  · simpa [sub_zero] using h.le
  · simpa [sub_self, abs_zero] using htol

/-- Thresholding preserves matrix symmetry. -/
theorem entryThreshold_isSymm {m : ℕ} {tol : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) : (entryThreshold tol M).IsSymm := by
  rw [Matrix.IsSymm, entryThreshold_transpose, hM.eq]

/-- Thresholding preserves matrix bandwidth. -/
theorem entryThreshold_isBanded {m : ℕ} {tol : ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {l u : ℕ}
    (hM : M.IsBanded l u) : (entryThreshold tol M).IsBanded l u := fun i j hgt ↦ by
  rw [entryThreshold_apply, hM i j hgt, abs_zero]
  split_ifs <;> rfl

/-- Column-norm bound `(M - entryThreshold tol M).l1OpNorm ≤ m * tol`. -/
theorem entryThreshold_sub_l1OpNorm_le {m n : ℕ} {tol : ℝ} (htol : 0 ≤ tol)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (M - entryThreshold tol M).l1OpNorm ≤ (m : ℝ) * tol := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hnn : 0 ≤ (m : ℝ) * tol := mul_nonneg (Nat.cast_nonneg m) htol
  change ((Finset.univ.sup fun j : Fin n ↦
      ∑ i : Fin m, ‖(M - entryThreshold tol M) i j‖₊ : NNReal) : ℝ) ≤
    ((⟨(m : ℝ) * tol, hnn⟩ : NNReal) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.mp ?_)
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, Matrix.sub_apply]
  calc ∑ i : Fin m, |M i j - entryThreshold tol M i j|
      ≤ ∑ _i : Fin m, tol := Finset.sum_le_sum fun i _ ↦ entryThreshold_sub_abs_le htol M i j
    _ = (m : ℝ) * tol := by simp [nsmul_eq_mul]

/-- Row-norm bound `(M - entryThreshold tol M).linftyOpNorm ≤ n * tol`. -/
theorem entryThreshold_sub_linftyOpNorm_le {m n : ℕ} {tol : ℝ} (htol : 0 ≤ tol)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (M - entryThreshold tol M).linftyOpNorm ≤ (n : ℝ) * tol := by
  rw [← Matrix.l1OpNorm_transpose, Matrix.transpose_sub, entryThreshold_transpose]
  exact entryThreshold_sub_l1OpNorm_le htol Mᵀ

/-- Thresholding only the linear prefix `L^{Gd}_k(1)` and trailing part `L^{Gd}_k(3)` by
`tol ≥ 0` (leaving the PTC middle block `L^{Gd}_k(2)` intact) incurs `O(tol)` reconstruction error
governed by `(nlin + ma) * tol` and `N * tol`. -/
theorem ptc_threshold_prefix_tail_l1OpNorm_error_le {N nlin m2G m2H ma : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma) {tol : ℝ} (htol : 0 ≤ tol) :
    let df' : AsymDeflatedFactors N nlin m2G m2H ma :=
      { df with lG1 := entryThreshold tol df.lG1, lG3 := entryThreshold tol df.lG3 }
    (df.toLGd - df'.toLGd).l1OpNorm ≤ (N : ℝ) * tol ∧
      (df.toLGd - df'.toLGd).linftyOpNorm ≤ ((nlin + ma : ℕ) : ℝ) * tol ∧
      (df.reconstructG - df'.reconstructG).l1OpNorm ≤
        ((N : ℝ) * tol) * df.kGd.l1OpNorm * df.toLGd.linftyOpNorm +
          tol * ((nlin + ma : ℕ) : ℝ) * df'.toLGd.l1OpNorm * df.kGd.l1OpNorm := by
  intro df'
  have hsub : df.toLGd - df'.toLGd =
      finFromCols (finFromCols (df.lG1 - entryThreshold tol df.lG1)
        (0 : Matrix (Fin N) (Fin m2G) ℝ)) (df.lG3 - entryThreshold tol df.lG3) := by
    rw [AsymDeflatedFactors.toLGd_apply, AsymDeflatedFactors.toLGd_apply,
      finFromCols_sub, finFromCols_sub]
    dsimp only [df']
    rw [sub_self]
  have hl1 : (df.toLGd - df'.toLGd).l1OpNorm ≤ (N : ℝ) * tol := by
    rw [hsub, l1OpNorm_finFromCols_eq, l1OpNorm_finFromCols_zero_right]
    exact max_le (entryThreshold_sub_l1OpNorm_le htol df.lG1)
      (entryThreshold_sub_l1OpNorm_le htol df.lG3)
  have hlinf : (df.toLGd - df'.toLGd).linftyOpNorm ≤ ((nlin + ma : ℕ) : ℝ) * tol := by
    rw [hsub]
    calc (finFromCols (finFromCols (df.lG1 - entryThreshold tol df.lG1)
            (0 : Matrix (Fin N) (Fin m2G) ℝ)) (df.lG3 - entryThreshold tol df.lG3)).linftyOpNorm
        ≤ (finFromCols (df.lG1 - entryThreshold tol df.lG1)
            (0 : Matrix (Fin N) (Fin m2G) ℝ)).linftyOpNorm +
          (df.lG3 - entryThreshold tol df.lG3).linftyOpNorm := linftyOpNorm_finFromCols_le _ _
      _ = (df.lG1 - entryThreshold tol df.lG1).linftyOpNorm +
            (df.lG3 - entryThreshold tol df.lG3).linftyOpNorm := by
          rw [linftyOpNorm_finFromCols_zero_right]
      _ ≤ (nlin : ℝ) * tol + (ma : ℝ) * tol :=
          add_le_add (entryThreshold_sub_linftyOpNorm_le htol df.lG1)
            (entryThreshold_sub_linftyOpNorm_le htol df.lG3)
      _ = ((nlin + ma : ℕ) : ℝ) * tol := by push_cast; ring
  have hrec : (df.reconstructG - df'.reconstructG).l1OpNorm ≤
      ((N : ℝ) * tol) * df.kGd.l1OpNorm * df.toLGd.linftyOpNorm +
        tol * ((nlin + ma : ℕ) : ℝ) * df'.toLGd.l1OpNorm * df.kGd.l1OpNorm := by
    rw [AsymDeflatedFactors.reconstructG_apply, AsymDeflatedFactors.reconstructG_apply]
    change (df.toLGd * df.kGd * df.toLGdᵀ - df'.toLGd * df.kGd * df'.toLGdᵀ).l1OpNorm ≤ _
    exact l1OpNorm_quad_pair_le hl1 hlinf (K := df.kGd)
  exact ⟨hl1, hlinf, hrec⟩

end ThresholdPerturbation

/-! ### 6. Step-1 Deflated Embedding, Asymmetric Two-Step Witness, and PTC Trajectories -/

section StepOneAsymAndTrajectory

/-- Index equivalence `Fin (0 + m + ma) ≃ Fin (m + ma)` bridging `nlin = 0` three-part blocks
with `2`-block step-`1` factors. -/
def finZeroAddEquiv (m ma : ℕ) : Fin (0 + m + ma) ≃ Fin (m + ma) where
  toFun i := ⟨i.1, by omega⟩
  invFun j := ⟨j.1, by omega⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private theorem finFromCols_zero_left_submatrix {N m ma : ℕ}
    (L1 : Matrix (Fin N) (Fin m) ℝ) (L2 : Matrix (Fin N) (Fin ma) ℝ) :
    finFromCols (finFromCols (0 : Matrix (Fin N) (Fin 0) ℝ) L1) L2 =
      (finFromCols L1 L2).submatrix id (finZeroAddEquiv m ma) := by
  ext r j
  rw [Matrix.submatrix_apply, id_eq]
  rcases Nat.lt_or_ge (j : ℕ) m with hlt | hge
  · have h1 : finSumFinEquiv.symm j = Sum.inl ⟨j.1, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    have h2 : finSumFinEquiv.symm (⟨j.1, by omega⟩ : Fin (0 + m)) = Sum.inr ⟨j.1, hlt⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    have h3 : finSumFinEquiv.symm (finZeroAddEquiv m ma j) = Sum.inl ⟨j.1, hlt⟩ := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    simp [finFromCols_def, h1, h2, h3]
  · have h1 : finSumFinEquiv.symm j = Sum.inr ⟨(j : ℕ) - (0 + m), by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; dsimp; omega
    have h3 : finSumFinEquiv.symm (finZeroAddEquiv m ma j) =
        Sum.inr ⟨(j : ℕ) - m, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; dsimp [finZeroAddEquiv]; omega
    simp [finFromCols_def, h1, h3]

private theorem submatrix_equiv_quad_eq {N a b : ℕ} (e : Fin a ≃ Fin b)
    (L : Matrix (Fin N) (Fin b) ℝ) (K : Matrix (Fin b) (Fin b) ℝ) :
    L.submatrix id e * K.submatrix e e * (L.submatrix id e)ᵀ = L * K * Lᵀ := by
  have hLK : L.submatrix id e * K.submatrix e e = (L * K).submatrix id e := by
    ext r j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp (fun y ↦ L r y * K y (e j))
  rw [hLK]
  ext r c; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  exact e.sum_comp (fun y ↦ (L * K) r y * L c y)

/-- Embedding of the step-`1` (`k = 1`) FSDA low-rank factors `fsdaStepOne init` into a three-part
`AsymDeflatedFactors N 0 ma ma ma` state with empty linear prefix (`nlin = 0`). -/
noncomputable def fsdaStepOneToAsym {N ma : ℕ} (init : BandedLRInit N ma) :
    AsymDeflatedFactors N 0 ma ma ma where
  lG1 := 0
  lG2 := init.l10
  lG3 := fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.l20
  lH1 := 0
  lH2 := init.l20
  lH3 := fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10
  lA12 := fsdaDAGH init.dA0 init.dG0 init.dH0 * init.l10
  lA22 := fsdaDAtHG init.dA0 init.dG0 init.dH0 * init.l20
  kGd := (fsdaK1KG init).submatrix (finZeroAddEquiv ma ma) (finZeroAddEquiv ma ma)
  kHd := (fsdaK1KH init).submatrix (finZeroAddEquiv ma ma) (finZeroAddEquiv ma ma)
  kAd := fsdaK1KA init

/-- Exact reconstruction and kernel-symmetry equivalence between `fsdaStepOneToAsym init` and
`fsdaStepOne init`. -/
theorem fsdaStepOneToAsym_reconstruct {N ma : ℕ} (init : BandedLRInit N ma) :
    let df0 := fsdaStepOneToAsym init
    let s1 := fsdaStepOne init
    df0.reconstructG = s1.lG * s1.kG * s1.lGᵀ ∧
      df0.reconstructH = s1.lH * s1.kH * s1.lHᵀ ∧
      df0.reconstructA = s1.l1A * s1.kA * s1.l2Aᵀ ∧
      (df0.kGd.IsSymm ↔ s1.kG.IsSymm) ∧
      (df0.kHd.IsSymm ↔ s1.kH.IsSymm) := by
  intro df0 s1
  let e := finZeroAddEquiv ma ma
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [AsymDeflatedFactors.reconstructG_apply, AsymDeflatedFactors.toLGd_apply]
    change finFromCols (finFromCols 0 init.l10) (fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.l20) *
      (fsdaK1KG init).submatrix e e *
      (finFromCols (finFromCols 0 init.l10) (fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.l20))ᵀ =
      fsdaK1LG init * fsdaK1KG init * (fsdaK1LG init)ᵀ
    rw [finFromCols_zero_left_submatrix]
    exact submatrix_equiv_quad_eq e (fsdaK1LG init) (fsdaK1KG init)
  · rw [AsymDeflatedFactors.reconstructH_apply, AsymDeflatedFactors.toLHd_apply]
    change finFromCols (finFromCols 0 init.l20) (fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10) *
      (fsdaK1KH init).submatrix e e *
      (finFromCols (finFromCols 0 init.l20) (fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10))ᵀ =
      fsdaK1LH init * fsdaK1KH init * (fsdaK1LH init)ᵀ
    rw [finFromCols_zero_left_submatrix]
    exact submatrix_equiv_quad_eq e (fsdaK1LH init) (fsdaK1KH init)
  · constructor
    · intro h; dsimp only [s1]; rw [fsdaStepOne_kG]; ext i j
      have hij := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa [df0, fsdaStepOneToAsym, Matrix.IsSymm, Matrix.submatrix_apply, e] using hij
    · intro h; dsimp only [s1] at h; rw [fsdaStepOne_kG] at h; ext i j
      have hij := congrFun (congrFun h (e i)) (e j)
      simpa [df0, fsdaStepOneToAsym, Matrix.IsSymm, Matrix.submatrix_apply] using hij
  · constructor
    · intro h; dsimp only [s1]; rw [fsdaStepOne_kH]; ext i j
      have hij := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa [df0, fsdaStepOneToAsym, Matrix.IsSymm, Matrix.submatrix_apply, e] using hij
    · intro h; dsimp only [s1] at h; rw [fsdaStepOne_kH] at h; ext i j
      have hij := congrFun (congrFun h (e i)) (e j)
      simpa [df0, fsdaStepOneToAsym, Matrix.IsSymm, Matrix.submatrix_apply] using hij

/-- When `init.dG0` and `init.dH0` are PSD, `fsdaStepOneToAsym init` reconstructs the first SDA
iterate `(sdaNextA, sdaNextG, sdaNextH)` and preserves factor symmetry and PSD invariants. -/
theorem fsdaStepOneToAsym_eq_sdaNext_of_posSemidef {N ma : ℕ} {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) :
    let s1 := (fsdaStepOneToAsym init).toBandedLRState (fsdaStepOne init).dA
      (fsdaStepOne init).dG (fsdaStepOne init).dH
    s1.toA = sdaNextA init.toA init.toG init.toH ∧
      s1.toG = sdaNextG init.toA init.toG init.toH ∧
      s1.toH = sdaNextH init.toA init.toG init.toH ∧
      s1.IsSymmFactors ∧
      s1.dG.PosSemidef ∧ s1.dH.PosSemidef ∧ s1.toG.PosSemidef ∧ s1.toH.PosSemidef := by
  intro s1
  have h1 := fsdaStepOne_eq_sdaNext_of_posSemidef hdG hdH
  obtain ⟨hrecG, hrecH, hrecA, hsymG, hsymH⟩ := fsdaStepOneToAsym_reconstruct init
  have hA : s1.toA = (fsdaStepOne init).toA := by
    rw [BandedLRState.toA_apply]
    change (fsdaStepOne init).dA + (fsdaStepOneToAsym init).reconstructA = (fsdaStepOne init).toA
    rw [hrecA, BandedLRState.toA_apply]
  have hG : s1.toG = (fsdaStepOne init).toG := by
    rw [BandedLRState.toG_apply]
    change (fsdaStepOne init).dG + (fsdaStepOneToAsym init).reconstructG = (fsdaStepOne init).toG
    rw [hrecG, BandedLRState.toG_apply]
  have hH : s1.toH = (fsdaStepOne init).toH := by
    rw [BandedLRState.toH_apply]
    change (fsdaStepOne init).dH + (fsdaStepOneToAsym init).reconstructH = (fsdaStepOne init).toH
    rw [hrecH, BandedLRState.toH_apply]
  refine ⟨hA.trans h1.1, hG.trans h1.2.1, hH.trans h1.2.2.1, ?_, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    ?_, ?_⟩
  · exact ⟨h1.2.2.2.1.1, h1.2.2.2.1.2.1, hsymG.mpr h1.2.2.2.1.2.2.1, hsymH.mpr h1.2.2.2.1.2.2.2⟩
  · rw [hG]; exact h1.2.2.2.2.2.2.1
  · rw [hH]; exact h1.2.2.2.2.2.2.2

/-- Exact PTC compression preserves the reconstructed matrices `toA`, `toG`, `toH` and symmetry of
a `BandedLRState`. -/
theorem ptcToAsym_toBandedLRState_eq {N nlin m2G m2H ma rg rh : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    (hG : df.lG2 = QG * UG) (hH : df.lH2 = QH * UH)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    let s := df.toBandedLRState dA dG dH
    let sPtc := (ptcToAsym df QG UG QH UH).toBandedLRState dA dG dH
    sPtc.toA = s.toA ∧ sPtc.toG = s.toG ∧ sPtc.toH = s.toH ∧
      (s.IsSymmFactors → sPtc.IsSymmFactors) := by
  intro s sPtc
  obtain ⟨hrecG, hrecH, hrecA⟩ := ptc_exact_reconstruction df hG hH
  refine ⟨?_, ?_, ?_, fun hs ↦ ⟨hs.1, hs.2.1, ptcKGdt_isSymm df UG hs.2.2.1,
    ptcKHdt_isSymm df UH hs.2.2.2⟩⟩
  · rw [BandedLRState.toA_apply, BandedLRState.toA_apply]
    change dA + ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ = dA + df.reconstructA
    rw [hrecA]
  · rw [BandedLRState.toG_apply, BandedLRState.toG_apply]
    change dG + ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ = dG + df.reconstructG
    rw [hrecG]
  · rw [BandedLRState.toH_apply, BandedLRState.toH_apply]
    change dH + ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ = dH + df.reconstructH
    rw [hrecH]

/-- Two-step asymmetric PTC + deflation theorem: starting from any `AsymDeflatedFactors` state
compressed to independent ranks `rg` and `rh` (`rg ≠ rh` allowed), advancing one FSDA step on
the PTC-compressed state, deflating via `ptcNextDeflatedFactors`, and re-compressing via
`ptc_exists_exact_cpqr` preserves exact `A`, `G`, `H` reconstructions and kernel symmetry. -/
theorem ptc_twoStep_asym_cpqr {N nlin m2G m2H ma rg rh : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    (hG : df.lG2 = QG * UG) (hH : df.lH2 = QH * UH)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    let dfPtc := ptcToAsym df QG UG QH UH
    let df1 := ptcNextDeflatedFactors dfPtc dA dG dH
    let s1 := fsdaStep (dfPtc.toBandedLRState dA dG dH)
    ∃ (QG1 : Matrix (Fin N) (Fin df1.lG2.rank) ℝ)
      (UG1 : Matrix (Fin df1.lG2.rank) (Fin (ptcNextM2 nlin rg rh ma)) ℝ)
      (QH1 : Matrix (Fin N) (Fin df1.lH2.rank) ℝ)
      (UH1 : Matrix (Fin df1.lH2.rank) (Fin (ptcNextM2 nlin rh rg ma)) ℝ),
      QG1.IsUnitaryCols ∧ QH1.IsUnitaryCols ∧
      let df2 := ptcToAsym df1 QG1 UG1 QH1 UH1
      df2.reconstructG = s1.lG * s1.kG * s1.lGᵀ ∧
        df2.reconstructH = s1.lH * s1.kH * s1.lHᵀ ∧
        df2.reconstructA = s1.l1A * s1.kA * s1.l2Aᵀ ∧
        ((df.toBandedLRState dA dG dH).IsSymmFactors →
          IsUnit (1 + dG * dH) →
          IsUnit (1 + fsdaThetaBlk (dfPtc.toBandedLRState dA dG dH) *
            fsdaKBlk (dfPtc.toBandedLRState dA dG dH)) →
          df2.kGd.IsSymm ∧ df2.kHd.IsSymm) := by
  intro dfPtc df1 s1
  obtain ⟨QG1, UG1, QH1, UH1, hQG1, hQH1, _, _, _, _, hE1, hE2, hE3, hS1G, hS1H⟩ :=
    ptc_exists_exact_cpqr df1
  obtain ⟨hN1, hN2, hN3⟩ := ptc_next_deflation_preserves_reconstruction dfPtc dA dG dH
  refine ⟨QG1, UG1, QH1, UH1, hQG1, hQH1, ?_, ?_, ?_, fun hs huGH huCap ↦ ?_⟩
  · rw [AsymDeflatedFactors.reconstructG_apply]
    change ptcLGdt df1 QG1 * ptcKGdt df1 UG1 * (ptcLGdt df1 QG1)ᵀ = _
    rw [hE1, hN1]
  · rw [AsymDeflatedFactors.reconstructH_apply]
    change ptcLHdt df1 QH1 * ptcKHdt df1 UH1 * (ptcLHdt df1 QH1)ᵀ = _
    rw [hE2, hN2]
  · rw [AsymDeflatedFactors.reconstructA_apply]
    change ptcL1Adt df1 QG1 * ptcKAdt df1 UG1 UH1 * (ptcL2Adt df1 QH1)ᵀ = _
    rw [hE3, hN3]
  · have hsPtc := (ptcToAsym_toBandedLRState_eq df hG hH dA dG dH).2.2.2 hs
    obtain ⟨hkG1, hkH1⟩ := ptc_next_deflation_preserves_symmetry dfPtc hsPtc huGH huCap
    exact ⟨hS1G hkG1, hS1H hkH1⟩

/-- Concrete asymmetric `Fin 4` deflated state (`m2G = 2 ≠ m2H = 3`) with rank-`1` `lG2` and
rank-`2` `lH2`. -/
noncomputable def finFourPtcAsymDf : AsymDeflatedFactors 4 1 2 3 1 where
  lG1 := finFourPtcDf.lG1
  lG2 := finFourPtcDf.lG2
  lG3 := finFourPtcDf.lG3
  lH1 := finFourPtcDf.lH1
  lH2 := Matrix.of ![![1, 0, 2], ![0, 1, 1], ![1, 1, 3], ![0, 0, 0]]
  lH3 := finFourPtcDf.lH3
  lA12 := finFourPtcDf.lA12
  lA22 := finFourPtcDf.lA22
  kGd := finFourPtcDf.kGd
  kHd := 1
  kAd := finFromCols finFourPtcDf.kAd (0 : Matrix (Fin (2 + 1)) (Fin 1) ℝ)

private theorem finFourPtcAsymDf_ranks :
    finFourPtcAsymDf.lG2.rank = 1 ∧ finFourPtcAsymDf.lH2.rank = 2 := by
  refine ⟨finFourPtcDf_ranks.1, ?_⟩
  let v0 : Fin 4 → ℝ := ![1, 0, 1, 0]
  let v1 : Fin 4 → ℝ := ![0, 1, 1, 0]
  let s : Finset (Fin 4 → ℝ) := {v0, v1}
  have hle : finFourPtcAsymDf.lH2.rank ≤ 2 := by
    have hsub : LinearMap.range finFourPtcAsymDf.lH2.mulVecLin ≤
        Submodule.span ℝ (s : Set (Fin 4 → ℝ)) := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hx : finFourPtcAsymDf.lH2 *ᵥ x = (x 0 + 2 * x 2) • v0 + (x 1 + x 2) • v1 := by
        ext i; fin_cases i
        · simp [finFourPtcAsymDf, v0, v1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        · simp [finFourPtcAsymDf, v0, v1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        · simp [finFourPtcAsymDf, v0, v1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]; ring
        · simp [finFourPtcAsymDf, v0, v1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
    calc finFourPtcAsymDf.lH2.rank
        ≤ Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin 4 → ℝ))) := Submodule.finrank_mono hsub
      _ ≤ (s : Set (Fin 4 → ℝ)).toFinset.card := finrank_span_le_card (s : Set (Fin 4 → ℝ))
      _ = s.card := by simp
      _ ≤ 2 := (Finset.card_insert_le v0 {v1}).trans (by simp)
  have hge : 2 ≤ finFourPtcAsymDf.lH2.rank := by
    have hv0 : v0 ∈ LinearMap.range finFourPtcAsymDf.lH2.mulVecLin := by
      refine ⟨![1, 0, 0], ?_⟩
      ext i; fin_cases i <;> simp [finFourPtcAsymDf, v0, Matrix.mulVec]
    have hv1 : v1 ∈ LinearMap.range finFourPtcAsymDf.lH2.mulVecLin := by
      refine ⟨![0, 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [finFourPtcAsymDf, v1, Matrix.mulVec]
    have hli : LinearIndependent ℝ ![v0, v1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc0 := congrFun hc 0
      have hc1 := congrFun hc 1
      simp [Fin.sum_univ_two, v0, v1] at hc0 hc1
      fin_cases i <;> simp [hc0, hc1]
    have hsp : Submodule.span ℝ (Set.range (![v0, v1] : Fin 2 → Fin 4 → ℝ)) ≤
        LinearMap.range finFourPtcAsymDf.lH2.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hv0
      · exact hv1
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (![v0, v1] : Fin 2 → Fin 4 → ℝ))) :=
          (finrank_span_eq_card hli).symm
      _ ≤ finFourPtcAsymDf.lH2.rank := Submodule.finrank_mono hsp
  omega

/-- Concrete asymmetric two-step PTC + deflation witness on `Fin 4` with distinct compressed ranks
`rg = 1 ≠ rh = 2` (`m2G = 2`, `m2H = 3`). -/
theorem finFourPtcAsymTwoStepWitness :
    ∃ (QG : Matrix (Fin 4) (Fin 1) ℝ) (UG : Matrix (Fin 1) (Fin 2) ℝ)
      (QH : Matrix (Fin 4) (Fin 2) ℝ) (UH : Matrix (Fin 2) (Fin 3) ℝ),
      QG.IsUnitaryCols ∧ QH.IsUnitaryCols ∧
      finFourPtcAsymDf.lG2 = QG * UG ∧ finFourPtcAsymDf.lH2 = QH * UH ∧
      let dfPtc := ptcToAsym finFourPtcAsymDf QG UG QH UH
      let df1 := ptcNextDeflatedFactors dfPtc finFourWitnessInit.dA0 finFourWitnessInit.dG0
        finFourWitnessInit.dH0
      let s1 := fsdaStep (dfPtc.toBandedLRState finFourWitnessInit.dA0
        finFourWitnessInit.dG0 finFourWitnessInit.dH0)
      ∃ (QG1 : Matrix (Fin 4) (Fin df1.lG2.rank) ℝ)
        (UG1 : Matrix (Fin df1.lG2.rank) (Fin (ptcNextM2 1 1 2 1)) ℝ)
        (QH1 : Matrix (Fin 4) (Fin df1.lH2.rank) ℝ)
        (UH1 : Matrix (Fin df1.lH2.rank) (Fin (ptcNextM2 1 2 1 1)) ℝ),
        QG1.IsUnitaryCols ∧ QH1.IsUnitaryCols ∧
        let df2 := ptcToAsym df1 QG1 UG1 QH1 UH1
        df2.reconstructG = s1.lG * s1.kG * s1.lGᵀ ∧
          df2.reconstructH = s1.lH * s1.kH * s1.lHᵀ ∧
          df2.reconstructA = s1.l1A * s1.kA * s1.l2Aᵀ := by
  obtain ⟨rG, rH⟩ := finFourPtcAsymDf_ranks
  obtain ⟨QG0, UG0, QH0, UH0, hQG, hQH, hG, hH, _, _, _, _, _, _, _⟩ :=
    ptc_exists_exact_cpqr finFourPtcAsymDf
  let eG : Fin finFourPtcAsymDf.lG2.rank ≃ Fin 1 := finCongr rG
  let eH : Fin finFourPtcAsymDf.lH2.rank ≃ Fin 2 := finCongr rH
  let QG : Matrix (Fin 4) (Fin 1) ℝ := QG0.submatrix id eG.symm
  let UG : Matrix (Fin 1) (Fin 2) ℝ := UG0.submatrix eG.symm id
  let QH : Matrix (Fin 4) (Fin 2) ℝ := QH0.submatrix id eH.symm
  let UH : Matrix (Fin 2) (Fin 3) ℝ := UH0.submatrix eH.symm id
  have hG' : finFourPtcAsymDf.lG2 = QG * UG := by
    rw [hG]; ext i j; simp only [Matrix.mul_apply, QG, UG, Matrix.submatrix_apply, id_eq]
    exact (eG.symm.sum_comp (fun x ↦ QG0 i x * UG0 x j)).symm
  have hH' : finFourPtcAsymDf.lH2 = QH * UH := by
    rw [hH]; ext i j; simp only [Matrix.mul_apply, QH, UH, Matrix.submatrix_apply, id_eq]
    exact (eH.symm.sum_comp (fun x ↦ QH0 i x * UH0 x j)).symm
  have hQG' : QG.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff] at hQG ⊢; ext i j
    simpa [QG, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQG (eG.symm i)) (eG.symm j)
  have hQH' : QH.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff] at hQH ⊢; ext i j
    simpa [QH, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQH (eH.symm i)) (eH.symm j)
  obtain ⟨QG1, UG1, QH1, UH1, hQG1, hQH1, hR1, hR2, hR3, _⟩ :=
    ptc_twoStep_asym_cpqr finFourPtcAsymDf hG' hH'
      finFourWitnessInit.dA0 finFourWitnessInit.dG0 finFourWitnessInit.dH0
  exact ⟨QG, UG, QH, UH, hQG', hQH', hG', hH', QG1, UG1, QH1, UH1, hQG1, hQH1, hR1, hR2, hR3⟩

/-- Middle-block compression data `(QG, UG, QH, UH)` at one step of PTC-accelerated FSDA. -/
structure PtcCompression (N m2G m2H : ℕ) where
  /-- Compressed rank for the `G` middle factor. -/
  rg : ℕ
  /-- Compressed rank for the `H` middle factor. -/
  rh : ℕ
  /-- Left compressed basis for `L^{Gd}(2)`. -/
  QG : Matrix (Fin N) (Fin rg) ℝ
  /-- Right triangular/factor matrix for `L^{Gd}(2) ≈ QG * UG`. -/
  UG : Matrix (Fin rg) (Fin m2G) ℝ
  /-- Left compressed basis for `L^{Hd}(2)`. -/
  QH : Matrix (Fin N) (Fin rh) ℝ
  /-- Right triangular/factor matrix for `L^{Hd}(2) ≈ QH * UH`. -/
  UH : Matrix (Fin rh) (Fin m2H) ℝ

/-- Bundled post-PTC deflated factor state at step `s` (`k = s + 1`) with existential middle widths
`(m2G, m2H)`. -/
structure PtcIterState (N nlin ma : ℕ) where
  /-- Compressed middle width for `G`. -/
  m2G : ℕ
  /-- Compressed middle width for `H`. -/
  m2H : ℕ
  /-- Three-part deflated factor bundle. -/
  df : AsymDeflatedFactors N nlin m2G m2H ma

/-- Advance one deflated+PTC step from `st : PtcIterState N nlin ma` using banded matrices
`(dA, dG, dH)` and a middle-block compression rule `comp`. -/
noncomputable def algFsdaStep {N nlin ma : ℕ} (st : PtcIterState N nlin ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ)
    (comp : (m2G m2H : ℕ) → PtcCompression N m2G m2H) :
    PtcIterState N (nlin + ma) ma :=
  let dfNext := ptcNextDeflatedFactors st.df dA dG dH
  let c := comp (ptcNextM2 nlin st.m2G st.m2H ma) (ptcNextM2 nlin st.m2H st.m2G ma)
  ⟨c.rg, c.rh, ptcToAsym dfNext c.QG c.UG c.QH c.UH⟩

/-- General PTC-accelerated FSDA trajectory `s ↦ PtcIterState N (ptcNlin ma s) ma` (`k = s + 1`)
starting from `init : BandedLRInit N ma` and driven by a compression schedule `comp`. -/
noncomputable def algFsdaTrajectory {N ma : ℕ} (init : BandedLRInit N ma)
    (comp : ℕ → (m2G m2H : ℕ) → PtcCompression N m2G m2H) :
    ∀ s : ℕ, PtcIterState N (ptcNlin ma s) ma
  | 0 =>
    let df0 := fsdaStepOneToAsym init
    let c0 := comp 0 ma ma
    ⟨c0.rg, c0.rh, ptcToAsym df0 c0.QG c0.UG c0.QH c0.UH⟩
  | s + 1 =>
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 1)
    algFsdaStep (algFsdaTrajectory init comp s) bd.1 bd.2.1 bd.2.2 (comp (s + 1))

/-- Canonical exact rank-revealing CPQR middle-block compression extracted via
`ptc_exists_exact_cpqr`. -/
noncomputable def algFsdaExactCompression {N nlin m2G m2H ma : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma) : PtcCompression N m2G m2H :=
  let h := ptc_exists_exact_cpqr df
  let QG := Classical.choose h
  let h1 := Classical.choose_spec h
  let UG := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let QH := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let UH := Classical.choose h3
  ⟨df.lG2.rank, df.lH2.rank, QG, UG, QH, UH⟩

/-- Unitary, exact-factorization, rank-bound, and symmetry properties of
`algFsdaExactCompression df`. -/
theorem algFsdaExactCompression_spec {N nlin m2G m2H ma : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    let c := algFsdaExactCompression df
    c.QG.IsUnitaryCols ∧ c.QH.IsUnitaryCols ∧
      df.lG2 = c.QG * c.UG ∧ df.lH2 = c.QH * c.UH ∧
      c.rg ≤ m2G ∧ c.rh ≤ m2H ∧
      (df.kGd.IsSymm → (ptcKGdt df c.UG).IsSymm) ∧
      (df.kHd.IsSymm → (ptcKHdt df c.UH).IsSymm) := by
  dsimp only [algFsdaExactCompression]
  generalize h : ptc_exists_exact_cpqr df = ex
  rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec ex))) with
    ⟨hQG, hQH, hG, hH, hrg, hrh, _, _, _, hSG, hSH⟩
  exact ⟨hQG, hQH, hG, hH, hrg, hrh, hSG, hSH⟩

/-- Canonical zero-truncation exact-CPQR Algorithm FSDA trajectory `s ↦ PtcIterState` (`k = s + 1`)
starting from `init : BandedLRInit N ma`. -/
noncomputable def algFsdaExactSeq {N ma : ℕ} (init : BandedLRInit N ma) :
    ∀ s : ℕ, PtcIterState N (ptcNlin ma s) ma
  | 0 =>
    let df0 := fsdaStepOneToAsym init
    let c0 := algFsdaExactCompression df0
    ⟨c0.rg, c0.rh, ptcToAsym df0 c0.QG c0.UG c0.QH c0.UH⟩
  | s + 1 =>
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 1)
    let dfNext := ptcNextDeflatedFactors (algFsdaExactSeq init s).df bd.1 bd.2.1 bd.2.2
    let c := algFsdaExactCompression dfNext
    ⟨c.rg, c.rh, ptcToAsym dfNext c.QG c.UG c.QH c.UH⟩

/-- **Zero-callback closed-form linear-prefix and trailing-product theorem**: along any PTC-FSDA
trajectory `algFsdaTrajectory init comp`, the linear prefixes `L^{Gd}_k(1), L^{Hd}_k(1)` and
trailing products `L^{Gd}_k(3), L^{Hd}_k(3), L^{Ad}_{1,k}(2), L^{Ad}_{2,k}(2)` satisfy their
exact banded product formulas for every `s : ℕ` (`k = s + 1`). -/
theorem ptc_closedForm_linear_and_trailing {N ma : ℕ} (init : BandedLRInit N ma)
    (comp : ℕ → (m2G m2H : ℕ) → PtcCompression N m2G m2H) :
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0
    let prodAGH := bandedProdLeft (fun i ↦ fsdaDAGH (bd i).1 (bd i).2.1 (bd i).2.2)
    let prodATHG := bandedProdLeft (fun i ↦ fsdaDAtHG (bd i).1 (bd i).2.1 (bd i).2.2)
    let termG : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAGHG (bd j).1 (bd j).2.1 (bd j).2.2 * (prodATHG j * init.l20)
    let termH : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAtHGH (bd j).1 (bd j).2.1 (bd j).2.2 * (prodAGH j * init.l10)
    ∀ s : ℕ,
      let df := (algFsdaTrajectory init comp s).df
      df.lA12 = prodAGH (s + 1) * init.l10 ∧
      df.lA22 = prodATHG (s + 1) * init.l20 ∧
      df.lG3 = termG s ∧
      df.lH3 = termH s ∧
      df.lG1 = ptcPrefixBlocks termG s ∧
      df.lH1 = ptcPrefixBlocks termH s := by
  intro bd prodAGH prodATHG termG termH
  exact ptc_closedForm_linear_and_trailing_aux
    (fun i ↦ (bd i).1) (fun i ↦ (bd i).2.1) (fun i ↦ (bd i).2.2)
    init.l10 init.l20
    (fun i ↦ (algFsdaTrajectory init comp i).m2G)
    (fun i ↦ (algFsdaTrajectory init comp i).m2H)
    (fun i ↦ (algFsdaTrajectory init comp i).df)
    rfl rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Closed-form linear-prefix and trailing-product formulas specialized to the canonical exact
CPQR trajectory `algFsdaExactSeq init`. -/
theorem algFsdaExactSeq_closedForm_linear_and_trailing {N ma : ℕ} (init : BandedLRInit N ma) :
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0
    let prodAGH := bandedProdLeft (fun i ↦ fsdaDAGH (bd i).1 (bd i).2.1 (bd i).2.2)
    let prodATHG := bandedProdLeft (fun i ↦ fsdaDAtHG (bd i).1 (bd i).2.1 (bd i).2.2)
    let termG : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAGHG (bd j).1 (bd j).2.1 (bd j).2.2 * (prodATHG j * init.l20)
    let termH : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAtHGH (bd j).1 (bd j).2.1 (bd j).2.2 * (prodAGH j * init.l10)
    ∀ s : ℕ,
      let df := (algFsdaExactSeq init s).df
      df.lA12 = prodAGH (s + 1) * init.l10 ∧
      df.lA22 = prodATHG (s + 1) * init.l20 ∧
      df.lG3 = termG s ∧
      df.lH3 = termH s ∧
      df.lG1 = ptcPrefixBlocks termG s ∧
      df.lH1 = ptcPrefixBlocks termH s := by
  intro bd prodAGH prodATHG termG termH
  exact ptc_closedForm_linear_and_trailing_aux
    (fun i ↦ (bd i).1) (fun i ↦ (bd i).2.1) (fun i ↦ (bd i).2.2)
    init.l10 init.l20
    (fun i ↦ (algFsdaExactSeq init i).m2G)
    (fun i ↦ (algFsdaExactSeq init i).m2H)
    (fun i ↦ (algFsdaExactSeq init i).df)
    rfl rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end StepOneAsymAndTrajectory

end Papers.arxiv_2107_11708

end
