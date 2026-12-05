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

public import Papers.arxiv_2107_11708.DeflationGen
public import Papers.arxiv_2107_11708.ErrataConvergence
public import Papers.arxiv_2107_11708.PTCNext
public import Papers.arxiv_2107_11708.Residual

/-!
# Formalization Notes: Counterexamples and Repaired Theorems for High-Rank FSDA (Sections 3--5,
App. A--B)

Formalizes compiling, non-degenerate counterexamples and repaired theorems for verified
mathematical discrepancies in Sections 3--5 and Appendices A--B of
`HrGH.tex` (`arXiv:2107.11708`), inside
`namespace Papers.arxiv_2107_11708`. Corollary 2.2 and Remark 2.2 errata are formalized in
`Papers/arxiv_2107_11708/ErrataConvergence.lean`.

## Main declarations

* **Shared `Fin 4` witness**: `errataFinFourDA0`, `errataFinFourDG0`, `errataFinFourDH0`,
  `errataFinFourL10`, `errataFinFourL20`, `errataFinFourInit`.
* **Appendix A (`HrGH.tex` lines 1467, 1483, 1498, 1511, 1557, 1572)**: `appAWitnessInit`,
  `appAD0AtGHG`, `appALitDeflateL2G`, `appARepDeflateL2G`, `appALitDeflateL22A`,
  `appendixA_typo_GHG_vs_HGH`, `appendixA_typo_L22A`.
* **Section 3 / Appendix B `k ≥ 3` Shift 1 (`HrGH.tex` lines 719--724, 742, 1596, 1653)**:
  `sec3_shift1_counterexample_underflow`, `sec3LitMapGenG`, `sec3LitMergeMatrix`,
  `sec3LitKernelGenG`, `sec3_shift1_counterexample_nonempty`, `sec3_shift1_repaired`.
* **Section 4 Eq. (27) (`HrGH.tex` line 961)**: `sec4_kdtgha_dim_mismatch`,
  `sec4WitnessDf`, `sec4_kdtgha_lit_counterexample`, `sec4_kdtgha_repaired`.
* **Section 5 Residual Deflation (`HrGH.tex` lines 1179--1228)**: `sec5ResHatKAtHGHALit`,
  `sec5ResKDeflLit`, `sec5_sign_counterexample`, `sec5_colShift_k2_counterexample`,
  `sec5_residual_deflation_repaired`.

## Source correspondence

* `HrGH.tex` lines 1467, 1483, 1498, 1511, 1557, 1572 (Appendix A):
  `appendixA_typo_GHG_vs_HGH`, `appendixA_typo_L22A`.
* `HrGH.tex` lines 719--724, 742, 1596, 1653 (Section 3 & Appendix B Shift 1):
  `sec3_shift1_counterexample_underflow`, `sec3_shift1_counterexample_nonempty`,
  `sec3_shift1_repaired`.
* `HrGH.tex` line 961 (Eq. (27)): `sec4_kdtgha_dim_mismatch`,
  `sec4_kdtgha_lit_counterexample`, `sec4_kdtgha_repaired`.
* `HrGH.tex` lines 1179--1228 (Section 5 residual deflation):
  `sec5_residual_deflation_repaired`, `sec5_sign_counterexample`,
  `sec5_colShift_k2_counterexample`.

## Formalization Notes

All items document literal mathematical discrepancies in `HrGH.tex` (`arXiv:2107.11708`), verified
on non-degenerate matrix instances alongside repaired theorems.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### Shared `Fin 4` Non-Degenerate Witness -/

section Helpers

/-- Exposed tridiagonal banded state matrix `D₀^A` of the `4 × 4` errata witness. -/
noncomputable def errataFinFourDA0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) then 1 / 4
    else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 8)
    else 0

/-- Exposed symmetric tridiagonal positive-definite matrix `D₀^G` of the `4 × 4` errata witness. -/
noncomputable def errataFinFourDG0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then (3 : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / 2
    else 0

/-- Exposed symmetric tridiagonal positive-definite matrix `D₀^H` of the `4 × 4` errata witness. -/
noncomputable def errataFinFourDH0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then (4 : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / 2)
    else 0

/-- Exposed left low-rank factor `L₁₀^A ∈ ℝ^{4 × 2}` of the `4 × 4` errata witness. -/
noncomputable def errataFinFourL10 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 10 : ℝ)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 10
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then 1 / 20
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 1 then -(1 / 20)
    else 0

/-- Exposed right low-rank factor `L₂₀^A ∈ ℝ^{4 × 2}` of the `4 × 4` errata witness. -/
noncomputable def errataFinFourL20 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (1 / 10 : ℝ)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 / 10
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 / 20
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then 1 / 20
    else 0

private theorem errataFinFourDG0_posDef : errataFinFourDG0.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [errataFinFourDG0]
  · have hq : star x ⬝ᵥ (errataFinFourDG0 *ᵥ x) =
        2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
          (1 / 2) * x 0 ^ 2 + (1 / 2) * (x 0 + x 1) ^ 2 + (1 / 2) * (x 1 + x 2) ^ 2 +
          (1 / 2) * (x 2 + x 3) ^ 2 + (1 / 2) * x 3 ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_four,
        errataFinFourDG0, Matrix.of_apply]
      norm_num; ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi <;>
      nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2 + x 3)]

/-- Exposed `4 × 4` nonsymmetric tridiagonal rank-2 witness matching `finFourWitnessInit`,
allowing explicit rational verification of step-1, step-2, and residual counterexamples. -/
noncomputable def errataFinFourInit : BandedLRInit 4 2 where
  dA0 := errataFinFourDA0; l10 := errataFinFourL10; l20 := errataFinFourL20
  dG0 := errataFinFourDG0; dH0 := errataFinFourDH0
  bwA := (1, 1); bwG := (1, 1); bwH := (1, 1)
  dA0_isBanded := fun i j hgt ↦ by
    simp only [errataFinFourDA0, Matrix.of_apply]
    split_ifs <;> first | (rcases hgt with h | h <;> omega) | rfl
  dG0_isBanded := fun i j hgt ↦ by
    simp only [errataFinFourDG0, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases hgt with h | h <;> omega
    · rcases h2 with h2 | h2 <;> rcases hgt with h | h <;> omega
    · rfl
  dH0_isBanded := fun i j hgt ↦ by
    simp only [errataFinFourDH0, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases hgt with h | h <;> omega
    · rcases h2 with h2 | h2 <;> rcases hgt with h | h <;> omega
    · rfl
  dG0_isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [errataFinFourDG0]
  dH0_isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [errataFinFourDH0]

private noncomputable def finFourInvHG : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) = 0 ∨ (i : ℕ) = 3 then (169384 / 2155263 : ℝ) else 173060 / 2155263
    else if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
        ((i : ℕ) = 2 ∧ (j : ℕ) = 3) ∨ ((i : ℕ) = 3 ∧ (j : ℕ) = 2) then -(6928 / 2155263)
    else if ((i : ℕ) = 1 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) then -(7208 / 2155263)
    else if ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 0) ∨
        ((i : ℕ) = 1 ∧ (j : ℕ) = 3) ∨ ((i : ℕ) = 3 ∧ (j : ℕ) = 1) then 3676 / 2155263
    else -(280 / 2155263)

private theorem errataFinFour_invHG_eq :
    (1 + errataFinFourInit.dH0 * errataFinFourInit.dG0)⁻¹ = finFourInvHG := by
  refine Matrix.inv_eq_right_inv ?_
  change (1 + errataFinFourDH0 * errataFinFourDG0) * finFourInvHG = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [errataFinFourDH0, errataFinFourDG0, finFourInvHG, Matrix.mul_apply,
      Fin.sum_univ_four] <;> norm_num

end Helpers

/-! ### 1. Appendix A and Section 3 Shift-1 Deflation Errata -/

section AppendixASec3Errata

/-- Diagonal non-degenerate rank-`1` `2 × 2` test instance with `D₀^G ≠ D₀^H` and
`L_{10}^A ≠ L_{20}^A` used to evaluate two-step FSDA deflation expressions in closed form. -/
noncomputable def appAWitnessInit : BandedLRInit 2 1 where
  dA0 := Matrix.diagonal ![1, 1 / 2]
  l10 := Matrix.of ![![1], ![1]]
  l20 := Matrix.of ![![1], ![-1]]
  dG0 := Matrix.diagonal ![1, 2]
  dH0 := Matrix.diagonal ![3, 4]
  bwA := (0, 0); bwG := (0, 0); bwH := (0, 0)
  dA0_isBanded := fun _ _ hgt ↦ Matrix.diagonal_apply_ne _ (by rcases hgt with h | h <;> omega)
  dG0_isBanded := fun _ _ hgt ↦ Matrix.diagonal_apply_ne _ (by rcases hgt with h | h <;> omega)
  dH0_isBanded := fun _ _ hgt ↦ Matrix.diagonal_apply_ne _ (by rcases hgt with h | h <;> omega)
  dG0_isSymm := Matrix.diagonal_transpose _; dH0_isSymm := Matrix.diagonal_transpose _

/-- Misprinted `D_0^{Aᵀ GHG} = (D_0^A)ᵀ (I + D_0^G D_0^H)⁻¹ D_0^G`. -/
noncomputable def appAD0AtGHG {N ma : ℕ} (init : BandedLRInit N ma) :
    Matrix (Fin N) (Fin N) ℝ :=
  init.dA0ᵀ * ((1 + init.dG0 * init.dH0)⁻¹ * init.dG0)

/-- Literal step-2 deflated factor `L_2^{Gd}` using `D_0^{Aᵀ GHG}` in the sixth block instead of
`D_0^{Aᵀ HGH}`. -/
noncomputable def appALitDeflateL2G {N ma : ℕ} (init : BandedLRInit N ma) :
    Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  let s1 := fsdaBandedStep init.dA0 init.dG0 init.dH0
  deflateL2G (fsdaDAGH init.dA0 init.dG0 init.dH0) (fsdaDAGHG init.dA0 init.dG0 init.dH0)
    (appAD0AtGHG init) (fsdaDAtHG init.dA0 init.dG0 init.dH0)
    (fsdaDAGH s1.1 s1.2.1 s1.2.2) (fsdaDAGHG s1.1 s1.2.1 s1.2.2) init.l10 init.l20

/-- Repaired step-2 deflated factor `L_2^{Gd}` using `D_0^{Aᵀ HGH}` in the sixth block. -/
noncomputable def appARepDeflateL2G {N ma : ℕ} (init : BandedLRInit N ma) :
    Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  let s1 := fsdaBandedStep init.dA0 init.dG0 init.dH0
  deflateL2G (fsdaDAGH init.dA0 init.dG0 init.dH0) (fsdaDAGHG init.dA0 init.dG0 init.dH0)
    (fsdaDAtHGH init.dA0 init.dG0 init.dH0) (fsdaDAtHG init.dA0 init.dG0 init.dH0)
    (fsdaDAGH s1.1 s1.2.1 s1.2.2) (fsdaDAGHG s1.1 s1.2.1 s1.2.2) init.l10 init.l20

/-- Literal step-2 deflated factor `L_{22}^{Ad}` placing `D_1^{AGH} D_0^{AGH} L_{10}^A` in the
trailing block instead of `D_1^{Aᵀ HG} D_0^{Aᵀ HG} L_{20}^A`. -/
noncomputable def appALitDeflateL22A {N ma : ℕ} (init : BandedLRInit N ma) :
    Matrix (Fin N) (Fin (7 * ma)) ℝ :=
  let s1 := fsdaBandedStep init.dA0 init.dG0 init.dH0
  let d0_AGH := fsdaDAGH init.dA0 init.dG0 init.dH0
  let d0_AGHG := fsdaDAGHG init.dA0 init.dG0 init.dH0
  let d0_AT_HG := fsdaDAtHG init.dA0 init.dG0 init.dH0
  let d0_AT_HGH := fsdaDAtHGH init.dA0 init.dG0 init.dH0
  let d1_AT_HG := fsdaDAtHG s1.1 s1.2.1 s1.2.2
  let d1_AT_HGH := fsdaDAtHGH s1.1 s1.2.1 s1.2.2
  blockCols ![init.l20, d0_AT_HG * init.l20, d1_AT_HG * init.l20,
    d1_AT_HG * (d0_AT_HGH * init.l10), d1_AT_HGH * init.l10, d1_AT_HGH * (d0_AGHG * init.l20),
    fsdaDAGH s1.1 s1.2.1 s1.2.2 * (d0_AGH * init.l10)]

private theorem appAWitness_step1_diag :
    (1 + appAWitnessInit.dG0 * appAWitnessInit.dH0)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 9] ∧
      (1 + appAWitnessInit.dH0 * appAWitnessInit.dG0)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 9] ∧
      fsdaBandedStep appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0 =
        (Matrix.diagonal ![1 / 4, 1 / 36], Matrix.diagonal ![5 / 4, 37 / 18],
          Matrix.diagonal ![15 / 4, 37 / 9]) := by
  have hGH : 1 + appAWitnessInit.dG0 * appAWitnessInit.dH0 = Matrix.diagonal ![4, 9] := by
    change 1 + Matrix.diagonal ![1, 2] * Matrix.diagonal ![3, 4] = Matrix.diagonal ![4, 9]
    rw [finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num
  have hHG : 1 + appAWitnessInit.dH0 * appAWitnessInit.dG0 = Matrix.diagonal ![4, 9] := by
    change 1 + Matrix.diagonal ![3, 4] * Matrix.diagonal ![1, 2] = Matrix.diagonal ![4, 9]
    rw [finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num
  have hiGH : (1 + appAWitnessInit.dG0 * appAWitnessInit.dH0)⁻¹ =
      Matrix.diagonal ![1 / 4, 1 / 9] := by
    rw [hGH, finTwo_diag_inv (by norm_num) (by norm_num)]
    rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, show (9 : ℝ)⁻¹ = 1 / 9 by norm_num]
  have hiHG : (1 + appAWitnessInit.dH0 * appAWitnessInit.dG0)⁻¹ =
      Matrix.diagonal ![1 / 4, 1 / 9] := by
    rw [hHG, finTwo_diag_inv (by norm_num) (by norm_num)]
    rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, show (9 : ℝ)⁻¹ = 1 / 9 by norm_num]
  refine ⟨hiGH, hiHG, ?_⟩
  rw [fsdaBandedStep_def, fsdaDAGH_apply, fsdaDAGHG_apply, fsdaDAtHGH_apply, hiGH, hiHG]
  change (Matrix.diagonal ![1, 1 / 2] * Matrix.diagonal ![1 / 4, 1 / 9] *
      Matrix.diagonal ![1, 1 / 2],
    Matrix.diagonal ![1, 2] + Matrix.diagonal ![1, 1 / 2] * (Matrix.diagonal ![1 / 4, 1 / 9] *
      Matrix.diagonal ![1, 2]) * (Matrix.diagonal ![1, 1 / 2])ᵀ,
    Matrix.diagonal ![3, 4] + (Matrix.diagonal ![1, 1 / 2])ᵀ * (Matrix.diagonal ![1 / 4, 1 / 9] *
      Matrix.diagonal ![3, 4]) * Matrix.diagonal ![1, 1 / 2]) = _
  simp only [Matrix.diagonal_transpose, finTwo_diag_mul_diag]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num)

private theorem appAWitness_s1_inv :
    let d1G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 4, 37 / 18]
    let d1H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![15 / 4, 37 / 9]
    (1 + d1G * d1H)⁻¹ = Matrix.diagonal ![16 / 91, (1 + (37 / 18) * (37 / 9))⁻¹] ∧
      (1 + d1H * d1G)⁻¹ = Matrix.diagonal ![16 / 91, (1 + (37 / 18) * (37 / 9))⁻¹] := by
  intro d1G d1H
  have hcomm : d1H * d1G = d1G * d1H := by
    dsimp only [d1G, d1H]; rw [finTwo_diag_mul_diag, finTwo_diag_mul_diag]; ring_nf
  have hsum : 1 + d1G * d1H = Matrix.diagonal ![91 / 16, 1 + (37 / 18) * (37 / 9)] := by
    dsimp only [d1G, d1H]; rw [finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have h1 : (1 + d1G * d1H)⁻¹ = Matrix.diagonal ![16 / 91, (1 + (37 / 18) * (37 / 9))⁻¹] := by
    rw [hsum, finTwo_diag_inv (by norm_num) (by norm_num)]
    rw [show (91 / 16 : ℝ)⁻¹ = 16 / 91 by norm_num]
  exact ⟨h1, by rw [hcomm, h1]⟩

/-- Counterexample showing `D_0^{Aᵀ GHG} ≠ D_0^{Aᵀ HGH}` makes `appALitDeflateL2G` disagree with
`appARepDeflateL2G` on the non-degenerate witness `appAWitnessInit`. -/
theorem appendixA_typo_GHG_vs_HGH :
    appAWitnessInit.dG0.PosDef ∧ appAWitnessInit.dH0.PosDef ∧
      appALitDeflateL2G appAWitnessInit ≠ appARepDeflateL2G appAWitnessInit := by
  refine ⟨posDef_finTwo_diagonal zero_lt_one (by norm_num),
    posDef_finTwo_diagonal (by norm_num) (by norm_num), ?_⟩
  rcases appAWitness_step1_diag with ⟨hiGH, hiHG, hs1⟩
  rcases appAWitness_s1_inv with ⟨hi1, _⟩
  have hd1_eq : fsdaDAGHG (Matrix.diagonal ![1 / 4, 1 / 36]) (Matrix.diagonal ![5 / 4, 37 / 18])
      (Matrix.diagonal ![15 / 4, 37 / 9]) =
      Matrix.diagonal ![(1 / 4) * ((16 / 91) * (5 / 4)),
        (1 / 36) * ((1 + (37 / 18) * (37 / 9))⁻¹ * (37 / 18))] := by
    rw [fsdaDAGHG_apply, hi1, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
  have hGHG_eq : appAD0AtGHG appAWitnessInit = Matrix.diagonal ![1 / 4, 1 / 9] := by
    rw [appAD0AtGHG, hiGH]
    change (Matrix.diagonal ![1, 1 / 2])ᵀ * (Matrix.diagonal ![1 / 4, 1 / 9] *
      Matrix.diagonal ![1, 2]) = _
    rw [Matrix.diagonal_transpose, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hHGH_eq : fsdaDAtHGH appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0 =
      Matrix.diagonal ![3 / 4, 2 / 9] := by
    rw [fsdaDAtHGH_apply, hiHG]
    change (Matrix.diagonal ![1, 1 / 2])ᵀ * (Matrix.diagonal ![1 / 4, 1 / 9] *
      Matrix.diagonal ![3, 4]) = _
    rw [Matrix.diagonal_transpose, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num
  intro heq
  have h6 := congrFun (congrFun heq 0) (finProdFinEquiv (6, 0))
  simp only [appALitDeflateL2G, appARepDeflateL2G, hs1, deflateL2G_def, blockCols_apply,
    hd1_eq, hGHG_eq, hHGH_eq, ← Matrix.mul_assoc, finTwo_diag_mul_diag] at h6
  have h6' : (Matrix.diagonal ![(1 / 4 : ℝ) * ((16 / 91) * (5 / 4)) * (1 / 4),
        (1 / 36) * ((1 + (37 / 18) * (37 / 9))⁻¹ * (37 / 18)) * (1 / 9)] *
        !![(1 : ℝ); 1]) 0 0 =
      (Matrix.diagonal ![(1 / 4 : ℝ) * ((16 / 91) * (5 / 4)) * (3 / 4),
        (1 / 36) * ((1 + (37 / 18) * (37 / 9))⁻¹ * (37 / 18)) * (2 / 9)] *
        !![(1 : ℝ); 1]) 0 0 := h6
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), zero_mul, add_zero,
    Matrix.of_apply, Matrix.cons_val_zero] at h6'
  norm_num at h6'

/-- Counterexample showing the trailing block of `appALitDeflateL22A` disagrees with the true
deflated `L_{22}^{Ad}` on `appAWitnessInit`. -/
theorem appendixA_typo_L22A :
    let s1 := fsdaBandedStep appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0
    appALitDeflateL22A appAWitnessInit ≠
      deflateL22A (fsdaDAGHG appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0)
        (fsdaDAtHGH appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0)
        (fsdaDAtHG appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0)
        (fsdaDAtHG s1.1 s1.2.1 s1.2.2) (fsdaDAtHGH s1.1 s1.2.1 s1.2.2)
        appAWitnessInit.l10 appAWitnessInit.l20 := by
  rcases appAWitness_step1_diag with ⟨hiGH, hiHG, hs1⟩
  rcases appAWitness_s1_inv with ⟨hi1, hi1'⟩
  intro s1 heq
  have h6 := congrFun (congrFun heq 1) (finProdFinEquiv (6, 0))
  simp only [appALitDeflateL22A, deflateL22A_def, deflateL12A_def, s1, hs1,
    blockCols_apply] at h6
  have hd0A : fsdaDAGH appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0 =
      Matrix.diagonal ![1 / 4, 1 / 18] := by
    rw [fsdaDAGH_apply, hiGH]
    change Matrix.diagonal ![1, 1 / 2] * Matrix.diagonal ![1 / 4, 1 / 9] = _
    rw [finTwo_diag_mul_diag]; simp [Matrix.diagonal]; norm_num
  have hd0AT : fsdaDAtHG appAWitnessInit.dA0 appAWitnessInit.dG0 appAWitnessInit.dH0 =
      Matrix.diagonal ![1 / 4, 1 / 18] := by
    rw [fsdaDAtHG_apply, hiHG]
    change (Matrix.diagonal ![1, 1 / 2])ᵀ * Matrix.diagonal ![1 / 4, 1 / 9] = _
    rw [Matrix.diagonal_transpose, finTwo_diag_mul_diag]; simp [Matrix.diagonal]; norm_num
  rw [hd0A, hd0AT, fsdaDAGH_apply, fsdaDAtHG_apply, hi1, hi1', Matrix.diagonal_transpose,
    finTwo_diag_mul_diag] at h6
  have h6' : (Matrix.diagonal (![(1 / 4 : ℝ) * (16 / 91),
        1 / 36 * (1 + 37 / 18 * (37 / 9))⁻¹] : Fin 2 → ℝ) *
      (Matrix.diagonal (![(1 / 4 : ℝ), 1 / 18] : Fin 2 → ℝ) * !![(1 : ℝ); 1])) 1 0 =
      (Matrix.diagonal (![(1 / 4 : ℝ) * (16 / 91),
          1 / 36 * (1 + 37 / 18 * (37 / 9))⁻¹] : Fin 2 → ℝ) *
        (Matrix.diagonal (![(1 / 4 : ℝ), 1 / 18] : Fin 2 → ℝ) * !![(1 : ℝ); -1])) 1 0 := h6
  have hpos : (0 : ℝ) < (1 / 36) * (1 + (37 / 18) * (37 / 9))⁻¹ * (1 / 18) := by positivity
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_mul, zero_add,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h6'
  linarith

/-- Literal Shift-1 width underflow at `k = 3`: for `ma = 2, midG = 1` (`m_2^g = 5`), the formula
`m_{k-1}^g - k * m^a` (`5 - 3 * 2`) strictly underflows `k * m^a > m_2^g`, whereas the repaired
boundary `(k - 1) * m^a ≤ m_2^g` holds. -/
theorem sec3_shift1_counterexample_underflow :
    let k := 3; let ma := 2; let midG := 1
    let mgPrev := (k - 2) * ma + midG + ma
    mgPrev < k * ma ∧ (k - 1) * ma ≤ mgPrev ∧ (k - 2) * ma < (k - 1) * ma := by
  omega

/-- Literal Shift-1 column map at `k = 3` (`nlinG = ma, midG = ma + midG'`): keeps `[0 .. 2*ma-1]`
in part 1 (`toG1`) and shifts only `[2*ma .. 2*ma+midG'-1]` into part 2 (`toG2`), leaving the
middle `m^a` block `[ma .. 2*ma-1]` unmerged with `L_{1,k-1}^A(:, 0..ma-1)`. -/
def sec3LitMapGenG (midG' nlinH midH ma : ℕ) :
    Fin (genRawGDim ma (ma + midG') nlinH midH ma) →
      Fin (genDefGDim ma (ma + midG') nlinH midH ma) :=
  let nlinG := ma; let midG := ma + midG'
  let mg := nlinG + midG + ma; let mh := nlinH + midH + ma; let ma1 := midG + ma
  let midOut := ma1 + (mg + mh)
  let toG1 : Fin (nlinG + ma) → Fin (genDefGDim ma (ma + midG') nlinH midH ma) :=
    fun x ↦ Fin.castAdd ma (Fin.castAdd midOut x)
  let toG2 : Fin midOut → Fin (genDefGDim ma (ma + midG') nlinH midH ma) :=
    fun x ↦ Fin.castAdd ma (Fin.natAdd (nlinG + ma) x)
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (Fin.addCases
          (Fin.addCases (fun i ↦ toG1 (Fin.castAdd ma i))
            (Fin.addCases (fun i ↦ toG1 (Fin.castAdd ma i))
              (fun i ↦ toG2 (Fin.castAdd (mg + mh) (Fin.castAdd ma (Fin.natAdd ma i))))))
          (fun i ↦ toG1 (Fin.natAdd nlinG i)))
        (fun i ↦ toG2 (Fin.castAdd (mg + mh) i)))
      (fun i ↦ toG2 (Fin.natAdd ma1 i)))
    (Fin.addCases
      (fun i ↦ toG2 (Fin.natAdd ma1 (Fin.natAdd mg (Fin.castAdd ma (Fin.natAdd nlinH i)))))
      (Fin.natAdd ((nlinG + ma) + midOut)))

/-- Literal Shift-1 column-merge matrix `P_lit`. -/
def sec3LitMergeMatrix (midG' nlinH midH ma : ℕ) :
    Matrix (Fin (genRawGDim ma (ma + midG') nlinH midH ma))
      (Fin (genDefGDim ma (ma + midG') nlinH midH ma)) ℝ :=
  colMergeMatrix (sec3LitMapGenG midG' nlinH midH ma)

/-- Literal Shift-1 deflated kernel `P_litᵀ * K_k^G * P_lit`. -/
def sec3LitKernelGenG (midG' nlinH midH ma : ℕ)
    (K : Matrix (Fin (genRawGDim ma (ma + midG') nlinH midH ma))
      (Fin (genRawGDim ma (ma + midG') nlinH midH ma)) ℝ) :
    Matrix (Fin (genDefGDim ma (ma + midG') nlinH midH ma))
      (Fin (genDefGDim ma (ma + midG') nlinH midH ma)) ℝ :=
  (sec3LitMergeMatrix midG' nlinH midH ma)ᵀ * K * sec3LitMergeMatrix midG' nlinH midH ma

private theorem sec3_kGenG_entry (kGPrev : Matrix (Fin 7) (Fin 7) ℝ)
    (hk : ∀ i j : Fin 7, kGPrev i j = if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then 2 else 0)
    (p q : Fin (((7 + (3 + 2)) + (7 + 7)) + (3 + 2))) :
    mkKernelGenG (mh := 7) kGPrev 0 0 0 0 p q =
      if (p : ℕ) = 2 ∧ (q : ℕ) = 2 then 2 else 0 := by
  rw [mkKernelGenG_zero_other]
  split_ifs with hp hq h2
  · rw [hk]; simp [h2]
  · rw [hk]; simp [h2]
  · exfalso; omega
  · rfl
  · exfalso; omega
  · rfl

/-- Counterexample when `m_{k-1}^g ≥ k * m^a` (`k = 3, ma = 2, midG = 3, m_2^g = 7 ≥ 6`): literal
Shift-1 deflation breaks the merge factorization `rawG = defG * P_litᵀ` and breaks quadratic
reconstruction on `errataFinFourInit`. -/
theorem sec3_shift1_counterexample_nonempty :
    let ma := 2; let midG' := 1; let midG := ma + midG'; let nlinG := ma
    let nlinH := 2; let midH := 3
    let lG1 := errataFinFourInit.l10
    let lG2a : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let lG2b : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0
    let lGPrev : Matrix (Fin 4) (Fin (nlinG + midG + ma)) ℝ :=
      hcat3 lG1 (hcat2 lG2a lG2b) errataFinFourInit.l20
    let lA1Prev : Matrix (Fin 4) (Fin (midG + ma)) ℝ :=
      hcat2 (hcat2 lG2a lG2b) errataFinFourInit.l10
    let lHPrev : Matrix (Fin 4) (Fin (nlinH + midH + ma)) ℝ :=
      hcat3 errataFinFourInit.l20 (hcat2 lG2a lG2b) errataFinFourInit.l10
    let lA2Prev : Matrix (Fin 4) (Fin (midH + ma)) ℝ :=
      hcat2 (hcat2 lG2a lG2b) errataFinFourInit.l20
    let rawG := rawGenLG errataFinFourInit.dA0 errataFinFourInit.dG0 lGPrev lA1Prev lHPrev lA2Prev
    let defG :=
      deflateGenLG errataFinFourInit.dA0 errataFinFourInit.dG0 lGPrev lA1Prev lHPrev lA2Prev
    let kGPrev : Matrix (Fin 7) (Fin 7) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then 2 else 0
    let kGenG := mkKernelGenG (mh := 7) kGPrev 0 0 0 0
    (7 : ℕ) ≥ 3 * 2 ∧
      defG * (sec3LitMergeMatrix midG' nlinH midH ma)ᵀ ≠ rawG ∧
      defG * sec3LitKernelGenG midG' nlinH midH ma kGenG * defGᵀ ≠ rawG * kGenG * rawGᵀ := by
  intro ma midG' midG nlinG nlinH midH lG1 lG2a lG2b lGPrev lA1Prev lHPrev lA2Prev rawG defG
    kGPrev kGenG
  let x₀ : Fin (genRawGDim ma midG nlinH midH ma) :=
    Fin.castAdd (midH + ma)
      (Fin.castAdd ((nlinG + midG + ma) + (nlinH + midH + ma))
        (Fin.castAdd (midG + ma)
          (Fin.castAdd ma (Fin.natAdd nlinG (Fin.castAdd midG' (0 : Fin ma))))))
  have hR : rawG 0 x₀ = 1 := by
    dsimp only [rawG, lGPrev, x₀]
    rw [rawGenLG_def, hcat4_def, hcat3_def, hcat3_def,
      hcat2_castAdd, hcat2_castAdd, hcat2_castAdd, hcat2_castAdd, hcat2_natAdd, hcat2_castAdd]
    simp [lG2a]
  have hmap : sec3LitMapGenG midG' nlinH midH ma x₀ =
      Fin.castAdd ma (Fin.castAdd ((midG + ma) + ((nlinG + midG + ma) + (nlinH + midH + ma)))
        (Fin.castAdd ma (0 : Fin ma))) := by
    exact Fin.ext rfl
  have hL : (defG * (sec3LitMergeMatrix midG' nlinH midH ma)ᵀ) 0 x₀ = 1 / 10 := by
    rw [sec3LitMergeMatrix, mul_colMergeMatrix_transpose_apply, hmap]
    dsimp only [defG]
    rw [deflateGenLG_def, hcat3_def, hcat2_castAdd, hcat2_castAdd, hcat2_castAdd, slice1_apply]
    simp [hcat3_def, lGPrev, lG1, errataFinFourInit, errataFinFourL10]
  refine ⟨by omega, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrFun (congrFun heq 0) x₀; rw [hL, hR] at hc; norm_num at hc
  · have hx0_val : (x₀ : ℕ) = 2 := rfl
    have hk_only : ∀ p q : Fin (genRawGDim ma midG nlinH midH ma),
        kGenG p q = if p = x₀ ∧ q = x₀ then 2 else 0 := fun p q ↦ by
      rw [show kGenG p q = mkKernelGenG (mh := 7) kGPrev 0 0 0 0 p q from rfl]
      rw [sec3_kGenG_entry kGPrev (fun i j ↦ rfl) p q]
      simp [Fin.ext_iff, hx0_val]
    have hquad : ∀ M : Matrix (Fin 4) (Fin (genRawGDim ma midG nlinH midH ma)) ℝ,
        (M * kGenG * Mᵀ) 0 0 = 2 * (M 0 x₀) ^ 2 := fun M ↦ by
      rw [Matrix.mul_apply]
      have h1 : ∀ y : Fin (genRawGDim ma midG nlinH midH ma),
          (M * kGenG) 0 y * Mᵀ y 0 =
            if y = x₀ then (∑ p, M 0 p * kGenG p x₀) * M 0 x₀ else 0 := fun y ↦ by
        split_ifs with hy
        · subst hy; simp [Matrix.mul_apply, Matrix.transpose_apply]
        · have hz : ∀ p, M 0 p * kGenG p y = 0 := fun p ↦ by simp [hk_only, hy]
          simp [Matrix.mul_apply, hz]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h2 : ∀ p : Fin (genRawGDim ma midG nlinH midH ma),
          M 0 p * kGenG p x₀ = if p = x₀ then M 0 x₀ * 2 else 0 := fun p ↦ by
        simp [hk_only]; split_ifs <;> simp [*]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    have hlhs_00 : (defG * sec3LitKernelGenG midG' nlinH midH ma kGenG * defGᵀ) 0 0 =
        1 / 50 := by
      have hassoc : defG * sec3LitKernelGenG midG' nlinH midH ma kGenG * defGᵀ =
          (defG * (sec3LitMergeMatrix midG' nlinH midH ma)ᵀ) * kGenG *
            (defG * (sec3LitMergeMatrix midG' nlinH midH ma)ᵀ)ᵀ := by
        rw [sec3LitKernelGenG, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [hassoc, hquad, hL]; norm_num
    have hrhs_00 : (rawG * kGenG * rawGᵀ) 0 0 = 2 := by rw [hquad, hR]; norm_num
    have h00 := congrFun (congrFun heq 0) 0
    rw [hlhs_00, hrhs_00] at h00; norm_num at h00

/-- Repaired general `k ≥ 3` Shift-1 theorem: shifting `(k - 2) * m^a + 1 : m_{k-1}^g - m^a`
(`deflateMapGenG`, `deflateKernelGenG`) preserves `L_k^G K_k^G (L_k^G)ᵀ`, kernel symmetry,
exact `(2, 2)` overlay sums, and index bounds for all `k ≥ 3`. -/
theorem sec3_shift1_repaired {N nlinG midG nlinH midH ma : ℕ}
    (dAGH dAGHG : Matrix (Fin N) (Fin N) ℝ)
    {lGPrev : Matrix (Fin N) (Fin (nlinG + midG + ma)) ℝ}
    {lA1Prev : Matrix (Fin N) (Fin (midG + ma)) ℝ}
    {lHPrev : Matrix (Fin N) (Fin (nlinH + midH + ma)) ℝ}
    {lA2Prev : Matrix (Fin N) (Fin (midH + ma)) ℝ}
    (hGA : headA lA1Prev = slice2 lGPrev) (hHA : headA lA2Prev = slice2 lHPrev)
    (kGenG : Matrix (Fin (genRawGDim nlinG midG nlinH midH ma))
      (Fin (genRawGDim nlinG midG nlinH midH ma)) ℝ) (hkSymm : kGenG.IsSymm) :
    rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev * kGenG *
        (rawGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev)ᵀ =
      deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev *
        deflateKernelGenG nlinG midG nlinH midH ma kGenG *
        (deflateGenLG dAGH dAGHG lGPrev lA1Prev lHPrev lA2Prev)ᵀ ∧
      (deflateKernelGenG nlinG midG nlinH midH ma kGenG).IsSymm :=
  ⟨deflateKernelGenG_reconstruct dAGH dAGHG hGA hHA kGenG,
   deflateKernelGenG_isSymm nlinG midG nlinH midH ma hkSymm⟩

end AppendixASec3Errata

/-! ### 2. Section 4 Kernel Compression Errata -/

section Section4Errata

/-- Dimensional mismatch in general-step kernel compression: whenever `nlin > 0`, the right
dimension `m2 + ma` of `\widehat{U}^A_{1,k}` differs strictly from the dimension `nlin + m2 + ma`
of `K_k^{Hd}` (`m2 + ma ≠ nlin + m2 + ma`), demonstrated on `finFourPtcDf` (`3 ≠ 4`). -/
theorem sec4_kdtgha_dim_mismatch :
    (2 + 1 : ℕ) ≠ 1 + 2 + 1 ∧
      ∀ {nlin m2 ma : ℕ}, 0 < nlin → m2 + ma ≠ nlin + m2 + ma :=
  ⟨by decide, fun hn ↦ by omega⟩

/-- Four-by-four `nlin = 0` deflated test witness (`m2 = 2, ma = 1`) where the factor dimensions
`m2 + ma = 0 + m2 + ma = 3` accidentally match, yet `K^{Hd} ≠ K^{Ad}`. -/
noncomputable def sec4WitnessDf : DeflatedFactors 4 0 2 1 where
  lG1 := Matrix.of fun _ j ↦ Fin.elim0 j
  lG2 := finFourPtcDf.lG2; lG3 := finFourPtcDf.lG3
  lH1 := Matrix.of fun _ j ↦ Fin.elim0 j
  lH2 := finFourPtcDf.lH2; lH3 := finFourPtcDf.lH3
  lA12 := finFourPtcDf.lA12; lA22 := finFourPtcDf.lA22
  kGd := 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  kHd := 3 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  kAd := finFourPtcDf.kAd

/-- Even when `nlin = 0` makes `\widehat{U}^A_{1,k} * K_k^{Hd} * (\widehat{U}^A_{2,k})ᵀ`
well-typed, replacing `K^{Ad}` with `K^{Hd}` produces the wrong compressed kernel and breaks
low-rank `A`-reconstruction on `sec4WitnessDf`. -/
theorem sec4_kdtgha_lit_counterexample :
    let QG : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![2], ![0], ![1]]
    let UG : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let QH : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![2], ![0]]
    let UH : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 3]]
    sec4WitnessDf.lG2 = QG * UG ∧ sec4WitnessDf.lH2 = QH * UH ∧
      sec4WitnessDf.reconstructA ≠ 0 ∧
      ptcUA1Hat 1 UG * sec4WitnessDf.kHd * (ptcUA2Hat 1 UH)ᵀ ≠ ptcKAdt sec4WitnessDf UG UH ∧
      ptcL1Adt sec4WitnessDf QG * (ptcUA1Hat 1 UG * sec4WitnessDf.kHd * (ptcUA2Hat 1 UH)ᵀ) *
        (ptcL2Adt sec4WitnessDf QH)ᵀ ≠ sec4WitnessDf.reconstructA := by
  intro QG UG QH UH
  have hG : sec4WitnessDf.lG2 = QG * UG := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sec4WitnessDf, finFourPtcDf_lG2_eq, QG, UG, Matrix.vecMulVec, Matrix.mul_apply]
  have hH : sec4WitnessDf.lH2 = QH * UH := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sec4WitnessDf, finFourPtcDf_lH2_eq, QH, UH, Matrix.vecMulVec, Matrix.mul_apply]
  have hs0 : finSumFinEquiv.symm (0 : Fin (2 + 1)) = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin (2 + 1)) = Sum.inl 1 := by rw [Equiv.symm_apply_eq]; rfl
  have hs2 : finSumFinEquiv.symm (2 : Fin (2 + 1)) = Sum.inr 0 := by rw [Equiv.symm_apply_eq]; rfl
  have hkHd_blk : sec4WitnessDf.kHd =
      finFromBlocks (3 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (3 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [show sec4WitnessDf.kHd = (3 : ℝ) • 1 from (Nat.cast_smul_eq_nsmul ℝ 3 _).symm,
      ← Nat.cast_smul_eq_nsmul ℝ 3 (1 : Matrix (Fin 2) (Fin 2) ℝ),
      ← Nat.cast_smul_eq_nsmul ℝ 3 (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [finFromBlocks_def, hs0, hs1, hs2]
  have hkAd_blk : sec4WitnessDf.kAd =
      finFromBlocks (Matrix.of (![![2, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.of (![![0], ![1 / 2]] : Matrix (Fin 2) (Fin 1) ℝ)) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sec4WitnessDf, finFourPtcDf_kAd_eq, finFromBlocks_def, hs0, hs1, hs2]
  have hklit : ptcUA1Hat 1 UG * sec4WitnessDf.kHd * (ptcUA2Hat 1 UH)ᵀ =
      finFromBlocks (3 • (UG * UHᵀ)) 0 0 (3 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [ptcUA1Hat_apply, ptcUA2Hat_apply, hkHd_blk]
    simp only [finFromBlocks_transpose, finFromBlocks_mul_finFromBlocks, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero]
  have hkrep : ptcKAdt sec4WitnessDf UG UH =
      finFromBlocks (UG * Matrix.of (![![2, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) * UHᵀ)
        (UG * Matrix.of (![![0], ![1 / 2]] : Matrix (Fin 2) (Fin 1) ℝ)) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [ptcKAdt_apply, ptcUA1Hat_apply, ptcUA2Hat_apply, hkAd_blk]
    simp only [finFromBlocks_transpose, finFromBlocks_mul_finFromBlocks, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  have hrec := (ptc_exact_reconstruction sec4WitnessDf hG hH).2.2
  have h00_blk : ∀ (A B C D : Matrix (Fin 1) (Fin 1) ℝ), finFromBlocks A B C D 0 0 = A 0 0 := by
    intro A B C D; rw [finFromBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [show finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 by rw [Equiv.symm_apply_eq]; rfl]
    rfl
  have h00_lit : (ptcUA1Hat 1 UG * sec4WitnessDf.kHd * (ptcUA2Hat 1 UH)ᵀ) 0 0 = 21 := by
    rw [hklit, h00_blk]; simp only [Matrix.smul_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [UG, UH]; norm_num
  have h00_rep : ptcKAdt sec4WitnessDf UG UH 0 0 = 8 := by
    rw [hkrep, h00_blk, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, UG, UH,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hprod_lit : (ptcL1Adt sec4WitnessDf QG *
      (ptcUA1Hat 1 UG * sec4WitnessDf.kHd * (ptcUA2Hat 1 UH)ᵀ) *
      (ptcL2Adt sec4WitnessDf QH)ᵀ) 0 0 = 45 / 2 := by
    rw [ptcL1Adt_apply, ptcL2Adt_apply, hklit, finFromCols_transpose, finFromCols_mul_finFromBlocks,
      finFromCols_mul_finFromRows]
    simp only [Matrix.mul_zero, add_zero, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      QG, QH, sec4WitnessDf, finFourPtcDf_lA12_eq, finFourPtcDf_lA22_eq, UG, UH,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hprod_rep : sec4WitnessDf.reconstructA 0 0 = 19 / 2 := by
    rw [← hrec, ptcL1Adt_apply, ptcL2Adt_apply, hkrep, finFromCols_transpose,
      finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.one_apply_eq, mul_one, QG, QH, sec4WitnessDf,
      finFourPtcDf_lA12_eq, finFourPtcDf_lA22_eq, finFourPtcDf_kAd_eq, UG, UH, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hG, hH, fun h0 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (congrFun h0 0) 0; simp only [Matrix.zero_apply] at this; linarith
  · have := congrFun (congrFun h 0) 0; linarith
  · have := congrFun (congrFun h 0) 0; linarith

/-- Repaired kernel compression theorem: defining `K^{Adt} := \widehat{U}^A_{1,k} K^{Ad}
(\widehat{U}^A_{2,k})ᵀ` makes compressed factors and kernels conformable for every
`(nlin, m2G, m2H, ma)` and preserves exact `G`, `H`, and `A` low-rank reconstruction. -/
theorem sec4_kdtgha_repaired {N nlin m2G m2H ma rg rh : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    (hG : df.lG2 = QG * UG) (hH : df.lH2 = QH * UH) :
    ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ = df.reconstructG ∧
      ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ = df.reconstructH ∧
      ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ = df.reconstructA :=
  ptc_exact_reconstruction df hG hH

end Section4Errata

/-! ### 3. Section 5 Residual Deflation Errata -/

section Section5Errata

/-- Literal lower-right residual block storing `+K^H` outside `(1:m^a, 1:m^a)` and
`\widetilde{K}^{Aᵀ HGHA} - K^H(1:m^a, 1:m^a)` on the leading `m^a × m^a` sub-block. -/
noncomputable def sec5ResHatKAtHGHALit {N ma tail : ℕ} (init : BandedLRInit N ma)
    (dH : Matrix (Fin N) (Fin N) ℝ) (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ)
    (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ :=
  kH + finFromBlocks
    (resKAtHGHA init dH lH kH - 2 • kH.submatrix (Fin.castAdd tail) (Fin.castAdd tail))
    (0 : Matrix (Fin ma) (Fin tail) ℝ) 0 0

/-- Literal deflated residual kernel `K^{Rd}_k` obtained by replacing `resHatKAtHGHA` with
`sec5ResHatKAtHGHALit`. -/
noncomputable def sec5ResKDeflLit {N ma tail : ℕ} (init : BandedLRInit N ma)
    (dH : Matrix (Fin N) (Fin N) ℝ) (lH : Matrix (Fin N) (Fin (ma + tail)) ℝ)
    (kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ) :
    Matrix (Fin (ma + ((ma + tail) + (ma + tail))))
      (Fin (ma + ((ma + tail) + (ma + tail)))) ℝ :=
  finFromBlocks (0 : Matrix (Fin ma) (Fin ma) ℝ)
    (finFromCols (0 : Matrix (Fin ma) (Fin (ma + tail)) ℝ) (resHatI ma tail))
    (finFromRows (0 : Matrix (Fin (ma + tail)) (Fin ma) ℝ) (resHatI ma tail)ᵀ)
    (finFromBlocks (resKHtilde dH init.dG0 lH kH) (resHatKAtHG init dH lH kH)
      (resHatKAtHG init dH lH kH)ᵀ (sec5ResHatKAtHGHALit init dH lH kH))

/-- Counterexample showing the literal `+K^H` sign outside `(1:m^a, 1:m^a)` breaks deflated DARE
residual reconstruction on `errataFinFourInit` with `dH = 6 I_4`, `lH = [L_{20}^A, L_{10}^A]`, and
`kH = I_4`. -/
theorem sec5_sign_counterexample :
    let dH : Matrix (Fin 4) (Fin 4) ℝ := (6 : ℝ) • 1
    let lH : Matrix (Fin 4) (Fin (2 + 2)) ℝ :=
      finFromCols errataFinFourInit.l20 errataFinFourInit.l10
    let kH : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ := 1
    dH.PosDef ∧ errataFinFourInit.dG0.PosDef ∧ (dH + lH * kH * lHᵀ).PosDef ∧
      sec5ResHatKAtHGHALit errataFinFourInit dH lH kH (Fin.natAdd 2 0) (Fin.natAdd 2 0) ≠
        resHatKAtHGHA errataFinFourInit dH lH kH (Fin.natAdd 2 0) (Fin.natAdd 2 0) ∧
      dareResidual errataFinFourInit.toA errataFinFourInit.toG errataFinFourInit.toH
          (dH + lH * kH * lHᵀ) =
        resBand errataFinFourInit dH +
          resLRd errataFinFourInit dH lH * resKRd errataFinFourInit dH lH kH *
            (resLRd errataFinFourInit dH lH)ᵀ ∧
      resBand errataFinFourInit dH +
          resLRd errataFinFourInit dH lH * sec5ResKDeflLit errataFinFourInit dH lH kH *
            (resLRd errataFinFourInit dH lH)ᵀ ≠
        dareResidual errataFinFourInit.toA errataFinFourInit.toG errataFinFourInit.toH
          (dH + lH * kH * lHᵀ) := by
  intro dH lH kH
  have hdHpd : dH.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [dH]) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp only [dH, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct,
      star_trivial, Fin.sum_univ_four]
    fin_cases i <;> dsimp at hi <;> nlinarith [sq_pos_of_ne_zero hi,
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hGpd : errataFinFourInit.dG0.PosDef := errataFinFourDG0_posDef
  have hlH_psd : (lH * kH * lHᵀ).PosSemidef := by
    dsimp only [kH]; rw [Matrix.mul_one]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial, ← Matrix.mulVec_transpose]
      simp only [dotProduct, ← sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHkpd : (dH + lH * kH * lHᵀ).PosDef := hdHpd.add_posSemidef hlH_psd
  have hprefix : ∀ (i : Fin 4) (j : Fin 2), lH i (Fin.castAdd 2 j) = errataFinFourInit.l20 i j := by
    intro i j; dsimp only [lH]; rw [finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [show finSumFinEquiv.symm (Fin.castAdd 2 j) = Sum.inl j by rw [Equiv.symm_apply_eq]; rfl]
    rfl
  have hrep := (dareResidual_eq_resBand_add_resLRd_of_posSemidef errataFinFourInit
    hdHpd.posSemidef hGpd.posSemidef Matrix.isSymm_one hHkpd.posSemidef hprefix).2
  have hdiff_blk : sec5ResHatKAtHGHALit errataFinFourInit dH lH kH -
      resHatKAtHGHA errataFinFourInit dH lH kH =
      finFromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [sec5ResHatKAtHGHALit, resHatKAtHGHA_def]
    ext i j
    have hsL : ∀ a : Fin 2, finSumFinEquiv.symm (Fin.castAdd 2 a) = Sum.inl a := fun a ↦
      finSumFinEquiv.symm_apply_eq.mpr rfl
    have hsR : ∀ a : Fin 2, finSumFinEquiv.symm (Fin.natAdd 2 a) = Sum.inr a := fun a ↦
      finSumFinEquiv.symm_apply_eq.mpr rfl
    refine Fin.addCases (fun iL ↦ Fin.addCases (fun jL ↦ ?_) (fun jR ↦ ?_) j)
      (fun iR ↦ Fin.addCases (fun jL ↦ ?_) (fun jR ↦ ?_) j) i
    · simp only [kH, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, hsL, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castAdd]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      split_ifs <;> ring
    · simp only [kH, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, hsL, hsR, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs with h
      · exfalso; omega
      · ring
    · simp only [kH, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, hsL, hsR, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs with h
      · exfalso; omega
      · ring
    · simp only [kH, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, finFromBlocks_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, hsR, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_natAdd, Nat.add_left_cancel_iff]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      split_ifs <;> ring
  refine ⟨hdHpd, hGpd, hHkpd, ?_, hrep, ?_⟩
  · intro heq; have h22 := congrFun (congrFun hdiff_blk (Fin.natAdd 2 0)) (Fin.natAdd 2 0)
    have hsR0 : finSumFinEquiv.symm (Fin.natAdd 2 (0 : Fin 2)) = Sum.inr 0 :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    rw [Matrix.sub_apply, heq, sub_self, finFromBlocks_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, hsR0, Matrix.fromBlocks_apply₂₂] at h22
    simp only [Matrix.smul_apply, Matrix.one_apply_eq] at h22
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h22
    norm_num at h22
  · intro heq; rw [hrep] at heq
    have hsub : resLRd errataFinFourInit dH lH *
        (sec5ResKDeflLit errataFinFourInit dH lH kH - resKRd errataFinFourInit dH lH kH) *
        (resLRd errataFinFourInit dH lH)ᵀ = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero]
      exact (add_left_cancel_iff (a := resBand errataFinFourInit dH)).mp heq
    rw [sec5ResKDeflLit, resKRd_def, finFromBlocks_sub, sub_self, sub_self, sub_self,
      finFromBlocks_sub, sub_self, sub_self, sub_self, hdiff_blk, resLRd_def, finFromCols_transpose,
      finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows] at hsub
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, finFromCols_transpose,
      finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows, lH, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one] at hsub
    have h00 := congrFun (congrFun hsub 0) 0
    simp [errataFinFourInit, errataFinFourL10, Matrix.mul_apply] at h00

/-- Counterexample to the step-independent column-shift assumption `L_k^H(:, 1:m^a) = L_{20}^A`:
at step `k = 2`, the leading `m^a = 2` columns of `L_2^{Hd}` on `errataFinFourInit` equal
`D_0^{Aᵀ HGH} L_{10}^A ≠ L_{20}^A`. -/
theorem sec5_colShift_k2_counterexample :
    let s1 := fsdaBandedStep errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0
    let lH2d := deflateL2H
      (fsdaDAGH errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0)
      (fsdaDAGHG errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0)
      (fsdaDAtHGH errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0)
      (fsdaDAtHG errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0)
      (fsdaDAtHG s1.1 s1.2.1 s1.2.2) (fsdaDAtHGH s1.1 s1.2.1 s1.2.2)
      errataFinFourInit.l10 errataFinFourInit.l20
    colBlock lH2d 0 =
        fsdaDAtHGH errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0 *
          errataFinFourInit.l10 ∧
      colBlock lH2d 0 ≠ errataFinFourInit.l20 := by
  intro s1 lH2d
  have hcol0 : colBlock lH2d 0 =
      fsdaDAtHGH errataFinFourInit.dA0 errataFinFourInit.dG0 errataFinFourInit.dH0 *
        errataFinFourInit.l10 := by
    simp only [lH2d, deflateL2H_def, deflateL2G_def, colBlock_blockCols]; rfl
  refine ⟨hcol0, fun h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0
  rw [hcol0, fsdaDAtHGH_apply, errataFinFour_invHG_eq] at h00
  change (errataFinFourDA0ᵀ * (finFourInvHG * errataFinFourDH0) *
    errataFinFourL10) 0 0 = errataFinFourL20 0 0 at h00
  simp only [errataFinFourDA0, errataFinFourDH0, finFourInvHG, errataFinFourL10,
    errataFinFourL20, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_four] at h00
  norm_num at h00

/-- Repaired residual deflation theorem: under positive semidefiniteness and the prefix condition
`L_k^H(:, 1:m^a) = L_{20}^A` (valid at `k = 1`), the deflated kernel `resKRd` with `-K^H` outside
`(1:m^a, 1:m^a)` reproduces `dareResidual` identically. -/
theorem sec5_residual_deflation_repaired {N ma tail : ℕ} (init : BandedLRInit N ma)
    {dH : Matrix (Fin N) (Fin N) ℝ} {lH : Matrix (Fin N) (Fin (ma + tail)) ℝ}
    {kH : Matrix (Fin (ma + tail)) (Fin (ma + tail)) ℝ}
    (hdH : dH.PosSemidef) (hdG0 : init.dG0.PosSemidef) (hkH : kH.IsSymm)
    (hHk : (dH + lH * kH * lHᵀ).PosSemidef)
    (hlH : ∀ (i : Fin N) (j : Fin ma), lH i (Fin.castAdd tail j) = init.l20 i j) :
    (∀ {i j : Fin (ma + tail)}, ¬ ((i : ℕ) < ma ∧ (j : ℕ) < ma) →
        resHatKAtHGHA init dH lH kH i j = -kH i j) ∧
      dareResidual init.toA init.toG init.toH (dH + lH * kH * lHᵀ) =
        resBand init dH + resLRd init dH lH * resKRd init dH lH kH * (resLRd init dH lH)ᵀ :=
  ⟨fun hij ↦ resHatKAtHGHA_outside init dH lH kH hij,
   (dareResidual_eq_resBand_add_resLRd_of_posSemidef init hdH hdG0 hkH hHk hlH).2⟩

end Section5Errata

end Papers.arxiv_2107_11708

end
