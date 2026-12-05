module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01647.ClassificationAlgebras
public import Papers.arxiv_2107_01647.ModelOptimalSystems

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Adjoint Representation Tables and Exact 1D Optimal Systems (Cases A–E)

Adjoint representation tables, Table `\label{tabc2}` repair and refutations, inner automorphism
groups, exact one-dimensional optimal systems, and optimal-system redundancy/incompleteness
refutations for Section 4 (Cases A–E) of Paliathanasis and Leach (`arXiv:2107.01647v1`), built on
`ClassificationAlgebras` and `ModelOptimalSystems`.

## Main declarations

- `adExpCaseB`, `adExpCaseD`, `adExpCaseC`, `adExpCaseA`, `adExpCaseE`,
  `adExpCaseA_table`, `adExpCaseA_u0_one`, `adExpCaseB_table`, `adExpCaseD_table`,
  `adExpCaseC_row4`, `adExpCaseC_table`, `adExpCaseE_table`: adjoint tables.
- `adExpCaseC4Printed`, `adExpCaseC4Printed_deriv_ne_neg_ad_X2`, `adExpCaseC4Printed_not_lieHom`:
  refutations of the source-printed Row 4 of Table `\label{tabc2}` (Errata #3).
- `caseBAutGroup`, `caseCAutGroup`, `caseDAutGroup`, `caseAAutGroup`, `caseEAutGroup`,
  `optimalSetCaseB`, `optimalSetCaseC`, `optimalSetCaseD`, `optimalSetCaseA`, `optimalSetCaseE`,
  `isOptimalOneDimSystem_caseB`..`isOptimalOneDimSystem_caseE`: exact 1D optimal systems.
- `caseB_printed_redundancy_X1_add_X4B`, `caseB_printed_redundancy_scaling`,
  `caseC_printed_redundancy_X1_add_X4C`, `caseD_printed_redundancy_X1_add_X4D`,
  `not_isOptimalOneDimSystem_caseA_printed`, `caseE_printed_redundancy_X1_add_X3`:
  Section 4.1–4.5 printed optimal-system refutations (Errata #5b–d).

## Source correspondence

- `main.tex`, Section 4.1 Case A (lines 460–544, Table
  `\label{tab4}`), Case B (lines 545–616, Table `\label{tabb2}`), Case C (lines 617–682, Table
  `\label{tabc2}`), Case D (lines 683–695), and Case E (lines 696–707).

## Formalization Notes

Provides the Table `\label{tabc2}` Row 4 repair and refutations (Errata #3) and the optimal-system
redundancy and incompleteness refutations for Cases A–E (Errata #5b–d); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold

/-! ### 1. Adjoint representation tables, Table `\label{tabc2}` repair, and Errata #3 -/

/-- One-parameter adjoint automorphism `Ad(exp(ε Xᵢ))` on `caseBLieAlg μ u₀` (`Table \ref{tabb2}`).
-/
noncomputable def adExpCaseB (μ u₀ : ℝ) (i : Fin 4) (ε : ℝ) :
    caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ caseBLieAlg μ u₀ :=
  conjAutEquiv (caseBEquivDiagScale μ u₀).symm <|
    match i with
    | 0 => diagAffAut 0 (-3 * ε) 0 (u₀ * ε)
    | 1 => diagAdExp 1 ε | 2 => diagAdExp 2 ε | 3 => diagAdExp 3 ε

/-- One-parameter adjoint automorphism `Ad(exp(ε Xᵢ))` on `caseDLieAlg μ u₀ hμ`
(Section 4.4, matching `Table \ref{tabb2}`). -/
noncomputable def adExpCaseD (μ u₀ : ℝ) (hμ : μ ≠ 0) (i : Fin 4) (ε : ℝ) :
    caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ caseDLieAlg μ u₀ hμ :=
  conjAutEquiv (caseDEquivDiagScale μ u₀ hμ).symm <|
    match i with
    | 0 => diagAffAut 0 (-3 * ε) 0 (u₀ * ε)
    | 1 => diagAdExp 1 ε | 2 => diagAdExp 2 ε | 3 => diagAdExp 3 ε

/-- Repaired one-parameter adjoint automorphism `Ad(exp(ε Xᵢ))` on `caseCLieAlg κ hκ u₀`
(`Table \ref{tabc2}`, with `2κ ε` in Row 4). -/
noncomputable def adExpCaseC (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) (i : Fin 4) (ε : ℝ) :
    caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ caseCLieAlg κ hκ u₀ :=
  conjAutEquiv (caseCEquivDiagScale κ hκ u₀).symm <|
    match i with
    | 0 => diagAffAut 0 (-3 * ε) 0 ((u₀ - 1 / (4 * κ)) * ε)
    | 1 => diagAdExp 1 ε | 2 => diagAdExp 2 ε | 3 => diagAdExp 3 (2 * κ * ε)

/-- One-parameter adjoint automorphism `Ad(exp(ε Xᵢ))` on `caseALieAlg u₀` (`Table \ref{tab4}`). -/
noncomputable def adExpCaseA (u₀ : ℝ) (i : Fin 5) (ε : ℝ) :
    caseALieAlg u₀ ≃ₗ⁅ℝ⁆ caseALieAlg u₀ :=
  conjAutEquiv (caseAEquivDiagScaleProd u₀).symm <|
    match i with
    | 0 => (diagAffAut 0 (-3 * ε) 0 (u₀ * ε)).prodCongr LieEquiv.refl
    | 1 => (diagAdExp 1 ε).prodCongr LieEquiv.refl
    | 2 => (diagAdExp 2 ε).prodCongr LieEquiv.refl
    | 3 => LieEquiv.refl
    | 4 => (diagAdExp 3 ε).prodCongr LieEquiv.refl

/-- Elementary one-parameter adjoint automorphism `Ad(exp(ε Xᵢ))` on `caseELieAlg` (Section 4.5). -/
noncomputable def adExpCaseE (i : Fin 4) (ε : ℝ) : caseELieAlg ≃ₗ⁅ℝ⁆ caseELieAlg :=
  conjAutEquiv caseEEquivHeisenbergProd.symm <|
    match i with
    | 0 => heisProdInnAut 0 (-ε) | 1 => LieEquiv.refl
    | 2 => LieEquiv.refl         | 3 => heisProdInnAut ε 0

/-- Complete `5 × 5` adjoint representation table for `adExpCaseA u₀` (`Table \ref{tab4}`,
general `u₀`). -/
theorem adExpCaseA_table (u₀ ε : ℝ) :
    ((adExpCaseA u₀ 0 ε ⟨sX1, sX1_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseA u₀ 0 ε ⟨sX2, sX2_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseA u₀ 0 ε ⟨sX3, sX3_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseA u₀ 0 ε ⟨sX4A, sX4A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX4A ∧
     (adExpCaseA u₀ 0 ε ⟨sX5A u₀, sX5A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) =
       sX5A u₀ - (3 * ε) • sX1 - (2 * u₀ * ε) • sX3) ∧
    ((adExpCaseA u₀ 1 ε ⟨sX1, sX1_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseA u₀ 1 ε ⟨sX2, sX2_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseA u₀ 1 ε ⟨sX3, sX3_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseA u₀ 1 ε ⟨sX4A, sX4A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX4A ∧
     (adExpCaseA u₀ 1 ε ⟨sX5A u₀, sX5A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) =
       sX5A u₀ - ε • sX2) ∧
    ((adExpCaseA u₀ 2 ε ⟨sX1, sX1_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseA u₀ 2 ε ⟨sX2, sX2_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseA u₀ 2 ε ⟨sX3, sX3_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseA u₀ 2 ε ⟨sX4A, sX4A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX4A ∧
     (adExpCaseA u₀ 2 ε ⟨sX5A u₀, sX5A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) =
       sX5A u₀ - ε • sX3) ∧
    (∀ y : caseALieAlg u₀, adExpCaseA u₀ 3 ε y = y) ∧
    ((adExpCaseA u₀ 4 ε ⟨sX1, sX1_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) =
       Real.exp (3 * ε) • (sX1 + u₀ • sX3) - (u₀ * Real.exp ε) • sX3 ∧
     (adExpCaseA u₀ 4 ε ⟨sX2, sX2_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = Real.exp ε • sX2 ∧
     (adExpCaseA u₀ 4 ε ⟨sX3, sX3_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = Real.exp ε • sX3 ∧
     (adExpCaseA u₀ 4 ε ⟨sX4A, sX4A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX4A ∧
     (adExpCaseA u₀ 4 ε ⟨sX5A u₀, sX5A_mem_caseALieAlg u₀⟩ : SmoothPdeVec3) = sX5A u₀) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun y ↦ by simp [adExpCaseA], ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [adExpCaseA, caseA_symm_apply_val, sub_eq_add_neg] <;> module

/-- Specialization of Row 1 and Row 5 of `adExpCaseA_table` at `u₀ = 1` (`Table \ref{tab4}`). -/
theorem adExpCaseA_u0_one (ε : ℝ) :
    (adExpCaseA 1 0 ε ⟨sX5A 1, sX5A_mem_caseALieAlg 1⟩ : SmoothPdeVec3) =
      sX5A 1 - (3 * ε) • sX1 - (2 * ε) • sX3 ∧
    (adExpCaseA 1 4 ε ⟨sX1, sX1_mem_caseALieAlg 1⟩ : SmoothPdeVec3) =
      Real.exp (3 * ε) • (sX1 + sX3) - Real.exp ε • sX3 := by
  have h := adExpCaseA_table 1 ε
  exact ⟨by simpa using h.1.2.2.2.2, by simpa using h.2.2.2.2.1⟩

/-- Complete `4 × 4` adjoint representation table for `adExpCaseB μ u₀` (`Table \ref{tabb2}`). -/
theorem adExpCaseB_table (μ u₀ ε : ℝ) :
    ((adExpCaseB μ u₀ 0 ε ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseB μ u₀ 0 ε ⟨sX2, sX2_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseB μ u₀ 0 ε ⟨sX3, sX3_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseB μ u₀ 0 ε ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) =
       sX4B μ u₀ - (3 * ε) • sX1 - (2 * u₀ * ε) • sX3) ∧
    ((adExpCaseB μ u₀ 1 ε ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseB μ u₀ 1 ε ⟨sX2, sX2_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseB μ u₀ 1 ε ⟨sX3, sX3_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseB μ u₀ 1 ε ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) =
       sX4B μ u₀ - ε • sX2) ∧
    ((adExpCaseB μ u₀ 2 ε ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseB μ u₀ 2 ε ⟨sX2, sX2_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseB μ u₀ 2 ε ⟨sX3, sX3_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseB μ u₀ 2 ε ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) =
       sX4B μ u₀ - ε • sX3) ∧
    ((adExpCaseB μ u₀ 3 ε ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) =
       Real.exp (3 * ε) • (sX1 + u₀ • sX3) - (u₀ * Real.exp ε) • sX3 ∧
     (adExpCaseB μ u₀ 3 ε ⟨sX2, sX2_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = Real.exp ε • sX2 ∧
     (adExpCaseB μ u₀ 3 ε ⟨sX3, sX3_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = Real.exp ε • sX3 ∧
     (adExpCaseB μ u₀ 3 ε ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ : SmoothPdeVec3) = sX4B μ u₀) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [adExpCaseB, caseB_symm_apply_val, sub_eq_add_neg] <;> module

/-- Complete `4 × 4` adjoint representation table for `adExpCaseD μ u₀ hμ`
(Section 4.4, matching `Table \ref{tabb2}`). -/
theorem adExpCaseD_table (μ u₀ : ℝ) (hμ : μ ≠ 0) (ε : ℝ) :
    ((adExpCaseD μ u₀ hμ 0 ε ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseD μ u₀ hμ 0 ε ⟨sX2, sX2_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseD μ u₀ hμ 0 ε ⟨sX3, sX3_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseD μ u₀ hμ 0 ε ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       sX4D μ u₀ - (3 * ε) • sX1 - (2 * u₀ * ε) • sX3) ∧
    ((adExpCaseD μ u₀ hμ 1 ε ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseD μ u₀ hμ 1 ε ⟨sX2, sX2_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseD μ u₀ hμ 1 ε ⟨sX3, sX3_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseD μ u₀ hμ 1 ε ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       sX4D μ u₀ - ε • sX2) ∧
    ((adExpCaseD μ u₀ hμ 2 ε ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseD μ u₀ hμ 2 ε ⟨sX2, sX2_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseD μ u₀ hμ 2 ε ⟨sX3, sX3_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseD μ u₀ hμ 2 ε ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       sX4D μ u₀ - ε • sX3) ∧
    ((adExpCaseD μ u₀ hμ 3 ε ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       Real.exp (3 * ε) • (sX1 + u₀ • sX3) - (u₀ * Real.exp ε) • sX3 ∧
     (adExpCaseD μ u₀ hμ 3 ε ⟨sX2, sX2_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       Real.exp ε • sX2 ∧
     (adExpCaseD μ u₀ hμ 3 ε ⟨sX3, sX3_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       Real.exp ε • sX3 ∧
     (adExpCaseD μ u₀ hμ 3 ε ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ : SmoothPdeVec3) =
       sX4D μ u₀) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [adExpCaseD, caseD_symm_apply_val, sub_eq_add_neg] <;> module

/-- Repaired Row 4 (`Ad(exp(ε X₄^C))`) formulas on `caseCLieAlg κ hκ u₀` (`Table \ref{tabc2}`). -/
theorem adExpCaseC_row4 (κ : ℝ) (hκ : κ ≠ 0) (u₀ ε : ℝ) :
    (adExpCaseC κ hκ u₀ 3 ε ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
      Real.exp (6 * κ * ε) • (sX1 + (u₀ - 1 / (4 * κ)) • sX3) -
        ((u₀ - 1 / (4 * κ)) * Real.exp (2 * κ * ε)) • sX3 ∧
    (adExpCaseC κ hκ u₀ 3 ε ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
      Real.exp (2 * κ * ε) • sX2 ∧
    (adExpCaseC κ hκ u₀ 3 ε ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
      Real.exp (2 * κ * ε) • sX3 ∧
    (adExpCaseC κ hκ u₀ 3 ε ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
      sX4C κ u₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [adExpCaseC, caseC_symm_apply_val,
      show 3 * (2 * κ * ε) = 6 * κ * ε by ring, sub_eq_add_neg]
    module
  · simp [adExpCaseC, caseC_symm_apply_val]
  · simp [adExpCaseC, caseC_symm_apply_val]
  · have hk : 2 * κ * (κ⁻¹ * 2⁻¹) = 1 := by field_simp [hκ]
    simp [adExpCaseC, caseC_symm_apply_val, smul_smul, hk]

/-- Complete `4 × 4` repaired adjoint representation table for `adExpCaseC κ hκ u₀`
(`Table \ref{tabc2}`). -/
theorem adExpCaseC_table (κ : ℝ) (hκ : κ ≠ 0) (u₀ ε : ℝ) :
    ((adExpCaseC κ hκ u₀ 0 ε ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseC κ hκ u₀ 0 ε ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseC κ hκ u₀ 0 ε ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseC κ hκ u₀ 0 ε ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       sX4C κ u₀ - (6 * κ * ε) • sX1 - ((4 * κ * u₀ - 1) * ε) • sX3) ∧
    ((adExpCaseC κ hκ u₀ 1 ε ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseC κ hκ u₀ 1 ε ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseC κ hκ u₀ 1 ε ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseC κ hκ u₀ 1 ε ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       sX4C κ u₀ - (2 * κ * ε) • sX2) ∧
    ((adExpCaseC κ hκ u₀ 2 ε ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseC κ hκ u₀ 2 ε ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseC κ hκ u₀ 2 ε ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseC κ hκ u₀ 2 ε ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       sX4C κ u₀ - (2 * κ * ε) • sX3) ∧
    ((adExpCaseC κ hκ u₀ 3 ε ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       Real.exp (6 * κ * ε) • (sX1 + (u₀ - 1 / (4 * κ)) • sX3) -
         ((u₀ - 1 / (4 * κ)) * Real.exp (2 * κ * ε)) • sX3 ∧
     (adExpCaseC κ hκ u₀ 3 ε ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       Real.exp (2 * κ * ε) • sX2 ∧
     (adExpCaseC κ hκ u₀ 3 ε ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       Real.exp (2 * κ * ε) • sX3 ∧
     (adExpCaseC κ hκ u₀ 3 ε ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ : SmoothPdeVec3) =
       sX4C κ u₀) := by
  have hk : 2 * κ * (κ⁻¹ * 2⁻¹) = 1 := by field_simp [hκ]
  have h4 : (4 * κ * u₀ - 1) * ε = 4 * κ * (u₀ - 1 / (4 * κ)) * ε := by field_simp [hκ]
  rw [h4]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, adExpCaseC_row4 κ hκ u₀ ε⟩ <;>
    simp [adExpCaseC, caseC_symm_apply_val, smul_smul, hk, sub_eq_add_neg] <;> module

/-- Complete `4 × 4` adjoint representation table for `adExpCaseE` (Section 4.5, matching the
4-dimensional subalgebra of `Table \ref{tab2}`). -/
theorem adExpCaseE_table (ε : ℝ) :
    ((adExpCaseE 0 ε ⟨sX1, sX1_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX1 ∧
     (adExpCaseE 0 ε ⟨sX2, sX2_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseE 0 ε ⟨sX3, sX3_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseE 0 ε ⟨sX4E, sX4E_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX4E - ε • sX3) ∧
    (∀ y : caseELieAlg, adExpCaseE 1 ε y = y) ∧
    (∀ y : caseELieAlg, adExpCaseE 2 ε y = y) ∧
    ((adExpCaseE 3 ε ⟨sX1, sX1_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX1 + ε • sX3 ∧
     (adExpCaseE 3 ε ⟨sX2, sX2_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX2 ∧
     (adExpCaseE 3 ε ⟨sX3, sX3_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX3 ∧
     (adExpCaseE 3 ε ⟨sX4E, sX4E_mem_caseELieAlg⟩ : SmoothPdeVec3) = sX4E) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun y ↦ by simp [adExpCaseE],
    fun y ↦ by simp [adExpCaseE], ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp [adExpCaseE, caseE_symm_apply_val, TauCeti.coe_heisenbergX,
      TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ, sub_eq_add_neg]

/-- Source-printed Row 4 linear map of Table `\label{tabc2}` (lines 672–675), with exponents
`e^{2ε}` on `X₃` inside `Ad(X₁)` and `e^ε` on `X₂, X₃` instead of `e^{2κ ε}`. -/
noncomputable def adExpCaseC4Printed (κ : ℝ) (_hκ : κ ≠ 0) (u₀ ε : ℝ)
    (Y : caseCLieAlg κ _hκ u₀) : SmoothPdeVec3 :=
  let v := (caseCEquivDiagScale κ _hκ u₀ Y).v
  let s := u₀ - 1 / (4 * κ)
  (v 0 * Real.exp (6 * κ * ε)) • (sX1 + s • sX3) +
    ((v 2 + s * v 0) * Real.exp ε - v 0 * s * Real.exp (2 * ε)) • sX3 +
    (v 1 * Real.exp ε) • sX2 + (v 3 * (2 * κ)⁻¹) • sX4C κ u₀

/-- Errata #3 (Part 1): On `X₂`, the printed Row 4 map fails the infinitesimal generator
identity `d/dε|_{ε=0} = -ad(X₄^C)` whenever `κ ≠ 1/2`. -/
theorem adExpCaseC4Printed_deriv_ne_neg_ad_X2 (κ : ℝ) (hκ : κ ≠ 0) (hκ2 : κ ≠ 1 / 2) (u₀ : ℝ) :
    deriv (fun ε ↦ (adExpCaseC4Printed κ hκ u₀ ε
      ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩).val.xi 0 0 1) 0 ≠
      (-⁅sX4C κ u₀, sX2⁆).val.xi 0 0 1 := by
  have hfun : (fun ε ↦ (adExpCaseC4Printed κ hκ u₀ ε
      ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩).val.xi 0 0 1) = Real.exp := by
    funext ε; simp [adExpCaseC4Printed, symX2_def]
  have hrhs : (-⁅sX4C κ u₀, sX2⁆).val.xi 0 0 1 = 2 * κ := by
    rw [← lie_skew, neg_neg, (caseC_brackets κ u₀).2.1]; simp [symX2_def]
  rw [hfun, (Real.hasDerivAt_exp 0).deriv, Real.exp_zero, hrhs]
  intro h; exact hκ2 (by linarith)

/-- Errata #3 (Part 2): The printed Row 4 map fails the Lie homomorphism identity
`[T(X₁), T(X₄^C)] = T([X₁, X₄^C])` whenever `κ ≠ 0` and `4 * κ * u₀ ≠ 1`. -/
theorem adExpCaseC4Printed_not_lieHom (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) (hu : 4 * κ * u₀ ≠ 1) :
    ⁅adExpCaseC4Printed κ hκ u₀ 1 ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩,
      adExpCaseC4Printed κ hκ u₀ 1 ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆ ≠
    adExpCaseC4Printed κ hκ u₀ 1
      ⁅(⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : caseCLieAlg κ hκ u₀),
        ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆ := by
  have hk : 2 * κ * (κ⁻¹ * 2⁻¹) = 1 := by field_simp [hκ]
  have hlie : caseCEquivDiagScale κ hκ u₀
      ⁅(⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : caseCLieAlg κ hκ u₀),
        ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆ =
      ⟨![6 * κ, 0, -2 * κ * (u₀ - 1 / (4 * κ)), 0]⟩ := by
    rw [LieEquiv.map_lie, caseCEquivDiagScale_sX1, caseCEquivDiagScale_sX4C]
    ext i; fin_cases i <;> simp <;> ring
  intro heq
  have hz := congrArg (fun X : SmoothPdeVec3 ↦ X.val.xi 0 0 2) heq
  have hc := caseC_brackets κ u₀
  have hT1 : adExpCaseC4Printed κ hκ u₀ 1 ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ =
      Real.exp (6 * κ) • (sX1 + (u₀ - 1 / (4 * κ)) • sX3) -
        ((u₀ - 1 / (4 * κ)) * Real.exp 2) • sX3 := by
    simp [adExpCaseC4Printed, sub_eq_add_neg]
  have hT4 : adExpCaseC4Printed κ hκ u₀ 1 ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ =
      sX4C κ u₀ := by
    simp [adExpCaseC4Printed, smul_smul, hk]
  have hlhs : ⁅adExpCaseC4Printed κ hκ u₀ 1 ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩,
      adExpCaseC4Printed κ hκ u₀ 1 ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆ =
      Real.exp (6 * κ) • ((6 * κ) • sX1 + (4 * κ * u₀ - 1) • sX3) +
      ((u₀ - 1 / (4 * κ)) * (Real.exp (6 * κ) - Real.exp 2) * (2 * κ)) • sX3 := by
    rw [hT1, hT4]
    simp only [sub_lie, add_lie, smul_lie, hc.1, hc.2.2]
    module
  have hL : (⁅adExpCaseC4Printed κ hκ u₀ 1 ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩,
      adExpCaseC4Printed κ hκ u₀ 1 ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆).val.xi 0 0 2 =
      Real.exp (6 * κ) * (4 * κ * u₀ - 1) +
        (u₀ - 1 / (4 * κ)) * (Real.exp (6 * κ) - Real.exp 2) * (2 * κ) := by
    rw [hlhs]; simp [symX1_def, symX3_def]
  have hR : (adExpCaseC4Printed κ hκ u₀ 1
      ⁅(⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ : caseCLieAlg κ hκ u₀),
        ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩⁆).val.xi 0 0 2 =
      6 * κ * Real.exp (6 * κ) * (u₀ - 1 / (4 * κ)) +
        4 * κ * (u₀ - 1 / (4 * κ)) * Real.exp 1 -
        6 * κ * (u₀ - 1 / (4 * κ)) * Real.exp 2 := by
    simp [adExpCaseC4Printed, hlie, symX1_def, symX3_def]; ring
  rw [hL, hR] at hz
  have hdiff : (4 * κ * u₀ - 1) * (Real.exp 2 - Real.exp 1) = 0 := by
    field_simp [hκ] at hz; linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · exact hu (by linarith)
  · have h12 : (2 : ℝ) = 1 := Real.exp_injective (by linarith)
    norm_num at h12

/-! ### 2. Exact 1D optimal systems and Errata #5b–d refutations -/

/-- Inner automorphism group of `caseBLieAlg μ u₀`. -/
noncomputable def caseBAutGroup (μ u₀ : ℝ) : Set (caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ caseBLieAlg μ u₀) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseB μ u₀ i ε}

theorem caseBAutGroup_def (μ u₀ : ℝ) :
    caseBAutGroup μ u₀ = genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseB μ u₀ i ε} := by
  rfl

/-- Inner automorphism group of `caseCLieAlg κ hκ u₀`. -/
noncomputable def caseCAutGroup (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    Set (caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ caseCLieAlg κ hκ u₀) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseC κ hκ u₀ i ε}

theorem caseCAutGroup_def (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCAutGroup κ hκ u₀ =
      genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseC κ hκ u₀ i ε} := by rfl

/-- Inner automorphism group of `caseDLieAlg μ u₀ hμ`. -/
noncomputable def caseDAutGroup (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    Set (caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ caseDLieAlg μ u₀ hμ) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseD μ u₀ hμ i ε}

theorem caseDAutGroup_def (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDAutGroup μ u₀ hμ =
      genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseD μ u₀ hμ i ε} := by rfl

/-- Inner automorphism group of `caseALieAlg u₀`. -/
noncomputable def caseAAutGroup (u₀ : ℝ) : Set (caseALieAlg u₀ ≃ₗ⁅ℝ⁆ caseALieAlg u₀) :=
  genAutGroup {g | ∃ i : Fin 5, ∃ ε : ℝ, g = adExpCaseA u₀ i ε}

theorem caseAAutGroup_def (u₀ : ℝ) :
    caseAAutGroup u₀ = genAutGroup {g | ∃ i : Fin 5, ∃ ε : ℝ, g = adExpCaseA u₀ i ε} := by rfl

/-- Inner automorphism group of `caseELieAlg`. -/
noncomputable def caseEAutGroup : Set (caseELieAlg ≃ₗ⁅ℝ⁆ caseELieAlg) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseE i ε}

theorem caseEAutGroup_def :
    caseEAutGroup = genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = adExpCaseE i ε} := by rfl

private lemma isAutSubgroup_diagAutGroup : LieSubalgebra.IsAutSubgroup diagAutGroup := by
  rw [diagAutGroup_eq_range_diagAffAut]
  refine ⟨⟨0, 0, 0, 0, diagAffAut_zero.symm⟩, ?_, ?_⟩
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩; exact ⟨_, _, _, _, diagAffAut_symm s t₁ t₂ t₃⟩
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩ _ ⟨s', t₁', t₂', t₃', rfl⟩
    exact ⟨_, _, _, _, diagAffAut_trans s t₁ t₂ t₃ s' t₁' t₂' t₃'⟩

private lemma isAutSubgroup_diagProdAutGroup :
    LieSubalgebra.IsAutSubgroup diagProdAutGroup := by
  rw [diagProdAutGroup_eq]
  refine ⟨⟨0, 0, 0, 0, by rw [diagAffAut_zero]; simp⟩, ?_, ?_⟩
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩
    refine ⟨-s, -Real.exp (-(3 * s)) * t₁, -Real.exp (-s) * t₂, -Real.exp (-s) * t₃, ?_⟩
    refine LieEquiv.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ rfl
    exact congrArg (fun f : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 ↦ f x)
      (diagAffAut_symm s t₁ t₂ t₃)
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩ _ ⟨s', t₁', t₂', t₃', rfl⟩
    refine ⟨s + s', Real.exp (3 * s') * t₁ + t₁', Real.exp s' * t₂ + t₂',
      Real.exp s' * t₃ + t₃', ?_⟩
    refine LieEquiv.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ rfl
    exact congrArg (fun f : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 ↦ f x)
      (diagAffAut_trans s t₁ t₂ t₃ s' t₁' t₂' t₃')

private lemma conjAutSet_diagAutGroup_eq {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ⁅ℝ⁆ DiagScaleLie4) (shift scale : ℝ) (hscale : scale ≠ 0) :
    conjAutSet e.symm diagAutGroup =
      genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = conjAutEquiv e.symm (match i with
        | 0 => diagAffAut 0 (-3 * ε) 0 (shift * ε)
        | 1 => diagAdExp 1 ε | 2 => diagAdExp 2 ε | 3 => diagAdExp 3 (scale * ε))} := by
  let gens : Set (L ≃ₗ⁅ℝ⁆ L) := {g | ∃ i : Fin 4, ∃ ε : ℝ, g = conjAutEquiv e.symm (match i with
    | 0 => diagAffAut 0 (-3 * ε) 0 (shift * ε)
    | 1 => diagAdExp 1 ε | 2 => diagAdExp 2 ε | 3 => diagAdExp 3 (scale * ε))}
  change conjAutSet e.symm diagAutGroup = genAutGroup gens
  symm
  refine genAutGroup_le (isAutSubgroup_conjAutSet e.symm isAutSubgroup_diagAutGroup) ?_ ?_
  · rintro _ ⟨i, ε, rfl⟩
    rw [mem_conjAutSet_iff, diagAutGroup_eq_range_diagAffAut]
    refine ⟨_, ?_, rfl⟩
    fin_cases i
    · exact ⟨0, -3 * ε, 0, shift * ε, rfl⟩
    · exact ⟨0, 0, -ε, 0, diagAdExp_one ε⟩
    · exact ⟨0, 0, 0, -ε, diagAdExp_two ε⟩
    · exact ⟨scale * ε, 0, 0, 0, diagAdExp_three (scale * ε)⟩
  · intro _ hmem
    rw [mem_conjAutSet_iff, diagAutGroup_eq_range_diagAffAut] at hmem
    obtain ⟨_, ⟨s, t₁, t₂, t₃, rfl⟩, rfl⟩ := hmem
    have hsub := isAutSubgroup_genAutGroup gens
    have hg_mem : ∀ i : Fin 4, ∀ ε : ℝ, conjAutEquiv e.symm (diagAdExp i ε) ∈
        genAutGroup gens := by
      intro i ε; fin_cases i
      · have h0 := subset_genAutGroup gens ⟨0, ε, rfl⟩
        have h2 := subset_genAutGroup gens ⟨2, shift * ε, rfl⟩
        change conjAutEquiv e.symm (diagAdExp 0 ε) ∈ genAutGroup gens
        suffices heq : conjAutEquiv e.symm (diagAdExp 0 ε) =
            (conjAutEquiv e.symm (diagAffAut 0 (-3 * ε) 0 (shift * ε))).trans
              (conjAutEquiv e.symm (diagAdExp 2 (shift * ε))) by
          rw [heq]; exact hsub.2.2 _ h0 _ h2
        refine LieEquiv.ext fun y ↦ ?_
        simp only [LieEquiv.trans_apply, conjAutEquiv_apply, LieEquiv.symm_symm,
          LieEquiv.apply_symm_apply]
        congr 1; ext j; fin_cases j <;> simp
      · exact subset_genAutGroup gens ⟨1, ε, rfl⟩
      · exact subset_genAutGroup gens ⟨2, ε, rfl⟩
      · change conjAutEquiv e.symm (diagAdExp 3 ε) ∈ genAutGroup gens
        suffices heq : conjAutEquiv e.symm (diagAdExp 3 ε) =
            conjAutEquiv e.symm (diagAdExp 3 (scale * (ε / scale))) by
          rw [heq]; exact subset_genAutGroup gens ⟨3, ε / scale, rfl⟩
        rw [mul_div_cancel₀ _ hscale]
    suffices heq : conjAutEquiv e.symm (diagAffAut s t₁ t₂ t₃) =
        (conjAutEquiv e.symm (diagAdExp 3 s)).trans
          ((conjAutEquiv e.symm (diagAdExp 0 (-t₁ / 3))).trans
            ((conjAutEquiv e.symm (diagAdExp 1 (-t₂))).trans
              (conjAutEquiv e.symm (diagAdExp 2 (-t₃))))) by
      rw [heq]
      exact hsub.2.2 _ (hg_mem 3 s) _
        (hsub.2.2 _ (hg_mem 0 (-t₁ / 3)) _
          (hsub.2.2 _ (hg_mem 1 (-t₂)) _ (hg_mem 2 (-t₃))))
    refine LieEquiv.ext fun y ↦ ?_
    simp only [LieEquiv.trans_apply, conjAutEquiv_apply, LieEquiv.symm_symm,
      LieEquiv.apply_symm_apply]
    congr 1; ext j; fin_cases j <;> simp; ring

/-- Exact 6-stratum 1D optimal system for Case B (`caseBLieAlg μ u₀`). -/
noncomputable def optimalSetCaseB (μ u₀ : ℝ) : Set (caseBLieAlg μ u₀) :=
  (caseBEquivDiagScale μ u₀).symm '' diagOptimalSet

theorem optimalSetCaseB_def (μ u₀ : ℝ) :
    optimalSetCaseB μ u₀ = (caseBEquivDiagScale μ u₀).symm '' diagOptimalSet := by rfl

/-- Exact 6-stratum 1D optimal system for Case C (`caseCLieAlg κ hκ u₀`). -/
noncomputable def optimalSetCaseC (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) : Set (caseCLieAlg κ hκ u₀) :=
  (caseCEquivDiagScale κ hκ u₀).symm '' diagOptimalSet

theorem optimalSetCaseC_def (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    optimalSetCaseC κ hκ u₀ = (caseCEquivDiagScale κ hκ u₀).symm '' diagOptimalSet := by rfl

/-- Exact 6-stratum 1D optimal system for Case D (`caseDLieAlg μ u₀ hμ`). -/
noncomputable def optimalSetCaseD (μ u₀ : ℝ) (hμ : μ ≠ 0) : Set (caseDLieAlg μ u₀ hμ) :=
  (caseDEquivDiagScale μ u₀ hμ).symm '' diagOptimalSet

theorem optimalSetCaseD_def (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    optimalSetCaseD μ u₀ hμ = (caseDEquivDiagScale μ u₀ hμ).symm '' diagOptimalSet := by rfl

/-- Exact 1D optimal system for Case A (`caseALieAlg u₀`). -/
noncomputable def optimalSetCaseA (u₀ : ℝ) : Set (caseALieAlg u₀) :=
  (caseAEquivDiagScaleProd u₀).symm '' diagProdOptimalSet

theorem optimalSetCaseA_def (u₀ : ℝ) :
    optimalSetCaseA u₀ = (caseAEquivDiagScaleProd u₀).symm '' diagProdOptimalSet := by rfl

/-- Exact 4-stratum 1D optimal system for Case E (`caseELieAlg`):
`{X₁ + α X₂ + β X₄^E} ∪ {X₄^E + α X₂} ∪ {X₂ + α X₃} ∪ {X₃}`. -/
noncomputable def optimalSetCaseE : Set caseELieAlg :=
  caseEEquivHeisenbergProd.symm '' heisProdOptimalSet

theorem optimalSetCaseE_def :
    optimalSetCaseE = caseEEquivHeisenbergProd.symm '' heisProdOptimalSet := by rfl

/-- `optimalSetCaseB μ u₀` is an exact 1D optimal system under `caseBAutGroup μ u₀`. -/
theorem isOptimalOneDimSystem_caseB (μ u₀ : ℝ) :
    LieAlgebra.IsOptimalOneDimSystem (caseBAutGroup μ u₀) (optimalSetCaseB μ u₀) :=
  isOptimalOneDimSystem_map_lieEquiv (caseBEquivDiagScale μ u₀).symm
    (by simpa [caseBAutGroup_def, adExpCaseB] using
      conjAutSet_diagAutGroup_eq (caseBEquivDiagScale μ u₀) u₀ 1 one_ne_zero)
    isOptimalOneDimSystem_diagScale

/-- `optimalSetCaseC κ hκ u₀` is an exact 1D optimal system under `caseCAutGroup κ hκ u₀`. -/
theorem isOptimalOneDimSystem_caseC (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    LieAlgebra.IsOptimalOneDimSystem (caseCAutGroup κ hκ u₀) (optimalSetCaseC κ hκ u₀) :=
  isOptimalOneDimSystem_map_lieEquiv (caseCEquivDiagScale κ hκ u₀).symm
    (by
      simpa [caseCAutGroup_def, adExpCaseC] using
        conjAutSet_diagAutGroup_eq (caseCEquivDiagScale κ hκ u₀) (u₀ - 1 / (4 * κ)) (2 * κ)
          (mul_ne_zero two_ne_zero hκ))
    isOptimalOneDimSystem_diagScale

/-- `optimalSetCaseD μ u₀ hμ` is an exact 1D optimal system under `caseDAutGroup μ u₀ hμ`. -/
theorem isOptimalOneDimSystem_caseD (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (caseDAutGroup μ u₀ hμ) (optimalSetCaseD μ u₀ hμ) :=
  isOptimalOneDimSystem_map_lieEquiv (caseDEquivDiagScale μ u₀ hμ).symm
    (by
      simpa [caseDAutGroup_def, adExpCaseD] using
        conjAutSet_diagAutGroup_eq (caseDEquivDiagScale μ u₀ hμ) u₀ 1 one_ne_zero)
    isOptimalOneDimSystem_diagScale

/-- `optimalSetCaseA u₀` is an exact 1D optimal system under `caseAAutGroup u₀`. -/
theorem isOptimalOneDimSystem_caseA (u₀ : ℝ) :
    LieAlgebra.IsOptimalOneDimSystem (caseAAutGroup u₀) (optimalSetCaseA u₀) := by
  refine isOptimalOneDimSystem_map_lieEquiv (caseAEquivDiagScaleProd u₀).symm ?_
    isOptimalOneDimSystem_diagScaleProd
  rw [caseAAutGroup_def]; symm
  refine genAutGroup_le
    (isAutSubgroup_conjAutSet (caseAEquivDiagScaleProd u₀).symm isAutSubgroup_diagProdAutGroup)
    ?_ ?_
  · rintro _ ⟨i, ε, rfl⟩
    rw [mem_conjAutSet_iff, diagProdAutGroup_eq]
    refine ⟨_, ?_, rfl⟩
    fin_cases i
    · exact ⟨0, -3 * ε, 0, u₀ * ε, rfl⟩
    · exact ⟨0, 0, -ε, 0, by simp⟩
    · exact ⟨0, 0, 0, -ε, by simp⟩
    · exact ⟨0, 0, 0, 0, by rw [diagAffAut_zero]; simp⟩
    · exact ⟨ε, 0, 0, 0, by simp⟩
  · intro _ hmem
    rw [mem_conjAutSet_iff, diagProdAutGroup_eq] at hmem
    obtain ⟨_, ⟨s, t₁, t₂, t₃, rfl⟩, rfl⟩ := hmem
    have hsub := isAutSubgroup_genAutGroup {g | ∃ i : Fin 5, ∃ ε : ℝ, g = adExpCaseA u₀ i ε}
    have hg_mem : ∀ i : Fin 4, ∀ ε : ℝ,
        conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
          ((diagAdExp i ε).prodCongr LieEquiv.refl) ∈ caseAAutGroup u₀ := by
      intro i ε; fin_cases i
      · have h0 : adExpCaseA u₀ 0 ε ∈ caseAAutGroup u₀ := subset_genAutGroup _ ⟨0, ε, rfl⟩
        have h2 : adExpCaseA u₀ 2 (u₀ * ε) ∈ caseAAutGroup u₀ :=
          subset_genAutGroup _ ⟨2, u₀ * ε, rfl⟩
        change conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
          ((diagAdExp 0 ε).prodCongr LieEquiv.refl) ∈ caseAAutGroup u₀
        suffices heq : conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
            ((diagAdExp 0 ε).prodCongr LieEquiv.refl) =
            (adExpCaseA u₀ 0 ε).trans (adExpCaseA u₀ 2 (u₀ * ε)) by
          rw [heq, caseAAutGroup_def]; exact hsub.2.2 _ h0 _ h2
        refine LieEquiv.ext fun y ↦ ?_
        simp only [LieEquiv.trans_apply, adExpCaseA, conjAutEquiv_apply, LieEquiv.symm_symm,
          LieEquiv.apply_symm_apply]
        congr 1; refine Prod.ext ?_ rfl; ext j; fin_cases j <;> simp
      · exact subset_genAutGroup _ ⟨1, ε, rfl⟩
      · exact subset_genAutGroup _ ⟨2, ε, rfl⟩
      · exact subset_genAutGroup _ ⟨4, ε, rfl⟩
    suffices heq : conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
        ((diagAffAut s t₁ t₂ t₃).prodCongr LieEquiv.refl) =
        (conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
          ((diagAdExp 3 s).prodCongr LieEquiv.refl)).trans
          ((conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
            ((diagAdExp 0 (-t₁ / 3)).prodCongr LieEquiv.refl)).trans
            ((conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
              ((diagAdExp 1 (-t₂)).prodCongr LieEquiv.refl)).trans
              (conjAutEquiv (caseAEquivDiagScaleProd u₀).symm
                ((diagAdExp 2 (-t₃)).prodCongr LieEquiv.refl)))) by
      rw [heq, ← caseAAutGroup_def]
      exact hsub.2.2 _ (hg_mem 3 s) _
        (hsub.2.2 _ (hg_mem 0 (-t₁ / 3)) _
          (hsub.2.2 _ (hg_mem 1 (-t₂)) _ (hg_mem 2 (-t₃))))
    refine LieEquiv.ext fun y ↦ ?_
    simp only [LieEquiv.trans_apply, conjAutEquiv_apply, LieEquiv.symm_symm,
      LieEquiv.apply_symm_apply]
    congr 1; refine Prod.ext ?_ rfl; ext j; fin_cases j <;> simp; ring

/-- `optimalSetCaseE` is an exact 1D optimal system for `caseELieAlg` under `caseEAutGroup`,
transported from `isOptimalOneDimSystem_heisProd` in `ModelOptimalSystems`. -/
theorem isOptimalOneDimSystem_caseE :
    LieAlgebra.IsOptimalOneDimSystem caseEAutGroup optimalSetCaseE := by
  have hGeq : conjAutSet caseEEquivHeisenbergProd.symm heisProdAutGroup = caseEAutGroup := by
    rw [caseEAutGroup_def]; symm
    refine genAutGroup_le (isAutSubgroup_conjAutSet _ isAutSubgroup_heisProdAutGroup) ?_ ?_
    · rintro _ ⟨i, ε, rfl⟩
      rw [mem_conjAutSet_iff]
      refine ⟨_, ?_, rfl⟩
      rw [mem_heisProdAutGroup_iff]
      fin_cases i
      · exact ⟨0, -ε, rfl⟩
      · exact ⟨0, 0, heisProdInnAut_zero.symm⟩
      · exact ⟨0, 0, heisProdInnAut_zero.symm⟩
      · exact ⟨ε, 0, rfl⟩
    · intro _ hmem
      obtain ⟨g₁, hg₁, rfl⟩ := (mem_conjAutSet_iff _ _ _).mp hmem
      obtain ⟨a, b, rfl⟩ := (mem_heisProdAutGroup_iff _).mp hg₁
      have h0 : adExpCaseE 0 (-b) ∈ caseEAutGroup := subset_genAutGroup _ ⟨0, -b, rfl⟩
      have h3 : adExpCaseE 3 a ∈ caseEAutGroup := subset_genAutGroup _ ⟨3, a, rfl⟩
      suffices heq : conjAutEquiv caseEEquivHeisenbergProd.symm (heisProdInnAut a b) =
          (adExpCaseE 0 (-b)).trans (adExpCaseE 3 a) by
        rw [heq, ← caseEAutGroup_def]
        exact (isAutSubgroup_genAutGroup _).2.2 _ h0 _ h3
      refine LieEquiv.ext fun y ↦ ?_
      simp only [LieEquiv.trans_apply, adExpCaseE, conjAutEquiv_apply, LieEquiv.symm_symm,
        LieEquiv.apply_symm_apply]
      congr 1
      have ht := congrArg (fun f : (TauCeti.heisenberg ℝ × ℝ) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ) ↦
        f (caseEEquivHeisenbergProd y)) (heisProdInnAut_trans 0 b a 0)
      simpa using ht.symm
  exact isOptimalOneDimSystem_map_lieEquiv caseEEquivHeisenbergProd.symm hGeq
    isOptimalOneDimSystem_heisProd

/-- Errata #5c (Part 1): In Case B, `X₁ + β X₄^B` (`β ≠ 0`) is conjugate under `caseBAutGroup` to
`β • X₄^B`, refuting irredundancy of the printed list (lines 558–565). -/
theorem caseB_printed_redundancy_X1_add_X4B (μ u₀ β : ℝ) (hβ : β ≠ 0) :
    ∃ g ∈ caseBAutGroup μ u₀,
      g (⟨sX1 + β • sX4B μ u₀, add_mem (sX1_mem_caseBLieAlg μ u₀)
        (Submodule.smul_mem _ _ (sX4B_mem_caseBLieAlg μ u₀))⟩ : caseBLieAlg μ u₀) =
      β • ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ := by
  have hmem : adExpCaseB μ u₀ 0 (1 / (3 * β)) ∈ caseBAutGroup μ u₀ :=
    subset_genAutGroup _ ⟨0, 1 / (3 * β), rfl⟩
  have hmem2 : adExpCaseB μ u₀ 2 (-2 * u₀ / (3 * β)) ∈ caseBAutGroup μ u₀ :=
    subset_genAutGroup _ ⟨2, -2 * u₀ / (3 * β), rfl⟩
  refine ⟨(adExpCaseB μ u₀ 0 (1 / (3 * β))).trans (adExpCaseB μ u₀ 2 (-2 * u₀ / (3 * β))),
    (isAutSubgroup_genAutGroup _).2.2 _ hmem _ hmem2, ?_⟩
  apply EquivLike.injective (caseBEquivDiagScale μ u₀)
  have hsum : caseBEquivDiagScale μ u₀
      (⟨sX1 + β • sX4B μ u₀, add_mem (sX1_mem_caseBLieAlg μ u₀)
        (Submodule.smul_mem _ _ (sX4B_mem_caseBLieAlg μ u₀))⟩ : caseBLieAlg μ u₀) =
      ⟨![1, 0, -u₀, β]⟩ := by
    have h := congrArg (caseBEquivDiagScale μ u₀)
      (show (⟨sX1 + β • sX4B μ u₀, _⟩ : caseBLieAlg μ u₀) =
        ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ + β • ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ from rfl)
    rw [h, map_add, map_smul, caseBEquivDiagScale_sX1, caseBEquivDiagScale_sX4B]
    ext i; fin_cases i <;> simp
  simp only [LieEquiv.trans_apply, adExpCaseB, conjAutEquiv_apply, LieEquiv.symm_symm,
    LieEquiv.apply_symm_apply, hsum, map_smul, caseBEquivDiagScale_sX4B]
  ext i; fin_cases i <;> simp <;> field_simp [hβ] <;> ring

/-- Errata #5c (Part 2): For `u₀ = 0`, `Ad(exp((ln 2) X₄^B))(X₁ + 4 X₂) = 8 • (X₁ + X₂)`,
refuting irredundancy of `{X₁ + α X₂ | α ∈ ℝ}` in lines 558–565. -/
theorem caseB_printed_redundancy_scaling (μ : ℝ) :
    adExpCaseB μ 0 3 (Real.log 2)
      (⟨sX1 + (4 : ℝ) • sX2, add_mem (sX1_mem_caseBLieAlg μ 0)
        (Submodule.smul_mem _ _ (sX2_mem_caseBLieAlg μ 0))⟩ : caseBLieAlg μ 0) =
    (8 : ℝ) • ⟨sX1 + sX2, add_mem (sX1_mem_caseBLieAlg μ 0) (sX2_mem_caseBLieAlg μ 0)⟩ := by
  apply EquivLike.injective (caseBEquivDiagScale μ 0)
  have hL : caseBEquivDiagScale μ 0
      (⟨sX1 + (4 : ℝ) • sX2, add_mem (sX1_mem_caseBLieAlg μ 0)
        (Submodule.smul_mem _ _ (sX2_mem_caseBLieAlg μ 0))⟩ : caseBLieAlg μ 0) =
      ⟨![1, 4, 0, 0]⟩ := by
    have h := congrArg (caseBEquivDiagScale μ 0)
      (show (⟨sX1 + (4 : ℝ) • sX2, _⟩ : caseBLieAlg μ 0) =
        ⟨sX1, sX1_mem_caseBLieAlg μ 0⟩ + (4 : ℝ) • ⟨sX2, sX2_mem_caseBLieAlg μ 0⟩ from rfl)
    rw [h, map_add, map_smul, caseBEquivDiagScale_sX1, caseBEquivDiagScale_sX2]
    ext i; fin_cases i <;> simp
  have hR : caseBEquivDiagScale μ 0
      (⟨sX1 + sX2, add_mem (sX1_mem_caseBLieAlg μ 0) (sX2_mem_caseBLieAlg μ 0)⟩ :
        caseBLieAlg μ 0) = ⟨![1, 1, 0, 0]⟩ := by
    have h := congrArg (caseBEquivDiagScale μ 0)
      (show (⟨sX1 + sX2, _⟩ : caseBLieAlg μ 0) =
        ⟨sX1, sX1_mem_caseBLieAlg μ 0⟩ + ⟨sX2, sX2_mem_caseBLieAlg μ 0⟩ from rfl)
    rw [h, map_add, caseBEquivDiagScale_sX1, caseBEquivDiagScale_sX2]
    ext i; fin_cases i <;> simp
  simp only [adExpCaseB, conjAutEquiv_apply, LieEquiv.symm_symm, LieEquiv.apply_symm_apply,
    hL, map_smul, hR]
  have h3 : Real.exp (3 * Real.log 2) = 8 := by
    rw [show 3 * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]; norm_num
  ext i; fin_cases i <;> simp [h3, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Errata #5c (Case C): `X₁ + β X₄^C` (`β ≠ 0`) is conjugate under `caseCAutGroup` to
`β • X₄^C`, refuting irredundancy of the Case B printed list claimed in Section 4.3. -/
theorem caseC_printed_redundancy_X1_add_X4C (κ : ℝ) (hκ : κ ≠ 0) (u₀ β : ℝ) (hβ : β ≠ 0) :
    ∃ g ∈ caseCAutGroup κ hκ u₀,
      g (⟨sX1 + β • sX4C κ u₀, add_mem (sX1_mem_caseCLieAlg κ hκ u₀)
        (Submodule.smul_mem _ _ (sX4C_mem_caseCLieAlg κ hκ u₀))⟩ : caseCLieAlg κ hκ u₀) =
      β • ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ := by
  have hmem : adExpCaseC κ hκ u₀ 0 (1 / (6 * κ * β)) ∈ caseCAutGroup κ hκ u₀ :=
    subset_genAutGroup _ ⟨0, 1 / (6 * κ * β), rfl⟩
  have hmem2 : adExpCaseC κ hκ u₀ 2 (-2 * (u₀ - 1 / (4 * κ)) / (6 * κ * β)) ∈
      caseCAutGroup κ hκ u₀ :=
    subset_genAutGroup _ ⟨2, -2 * (u₀ - 1 / (4 * κ)) / (6 * κ * β), rfl⟩
  refine ⟨(adExpCaseC κ hκ u₀ 0 (1 / (6 * κ * β))).trans
      (adExpCaseC κ hκ u₀ 2 (-2 * (u₀ - 1 / (4 * κ)) / (6 * κ * β))),
    (isAutSubgroup_genAutGroup _).2.2 _ hmem _ hmem2, ?_⟩
  apply EquivLike.injective (caseCEquivDiagScale κ hκ u₀)
  have hsum : caseCEquivDiagScale κ hκ u₀
      (⟨sX1 + β • sX4C κ u₀, add_mem (sX1_mem_caseCLieAlg κ hκ u₀)
        (Submodule.smul_mem _ _ (sX4C_mem_caseCLieAlg κ hκ u₀))⟩ : caseCLieAlg κ hκ u₀) =
      ⟨![1, 0, -(u₀ - 1 / (4 * κ)), 2 * κ * β]⟩ := by
    have h := congrArg (caseCEquivDiagScale κ hκ u₀)
      (show (⟨sX1 + β • sX4C κ u₀, _⟩ : caseCLieAlg κ hκ u₀) =
        ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ +
          β • ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ from rfl)
    rw [h, map_add, map_smul, caseCEquivDiagScale_sX1, caseCEquivDiagScale_sX4C]
    ext i; fin_cases i <;> simp [mul_comm]
  simp only [LieEquiv.trans_apply, adExpCaseC, conjAutEquiv_apply, LieEquiv.symm_symm,
    LieEquiv.apply_symm_apply, hsum, map_smul, caseCEquivDiagScale_sX4C]
  ext i; fin_cases i <;> simp <;> field_simp [hκ, hβ] <;> ring

/-- Errata #5c (Case D): `X₁ + β X₄^D` (`β ≠ 0`) is conjugate under `caseDAutGroup` to
`β • X₄^D`, refuting irredundancy of the Case B printed list claimed in Section 4.4. -/
theorem caseD_printed_redundancy_X1_add_X4D (μ u₀ : ℝ) (hμ : μ ≠ 0) (β : ℝ) (hβ : β ≠ 0) :
    ∃ g ∈ caseDAutGroup μ u₀ hμ,
      g (⟨sX1 + β • sX4D μ u₀, add_mem (sX1_mem_caseDLieAlg μ u₀ hμ)
        (Submodule.smul_mem _ _ (sX4D_mem_caseDLieAlg μ u₀ hμ))⟩ : caseDLieAlg μ u₀ hμ) =
      β • ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ := by
  have hmem : adExpCaseD μ u₀ hμ 0 (1 / (3 * β)) ∈ caseDAutGroup μ u₀ hμ :=
    subset_genAutGroup _ ⟨0, 1 / (3 * β), rfl⟩
  have hmem2 : adExpCaseD μ u₀ hμ 2 (-2 * u₀ / (3 * β)) ∈ caseDAutGroup μ u₀ hμ :=
    subset_genAutGroup _ ⟨2, -2 * u₀ / (3 * β), rfl⟩
  refine ⟨(adExpCaseD μ u₀ hμ 0 (1 / (3 * β))).trans (adExpCaseD μ u₀ hμ 2 (-2 * u₀ / (3 * β))),
    (isAutSubgroup_genAutGroup _).2.2 _ hmem _ hmem2, ?_⟩
  apply EquivLike.injective (caseDEquivDiagScale μ u₀ hμ)
  have hsum : caseDEquivDiagScale μ u₀ hμ
      (⟨sX1 + β • sX4D μ u₀, add_mem (sX1_mem_caseDLieAlg μ u₀ hμ)
        (Submodule.smul_mem _ _ (sX4D_mem_caseDLieAlg μ u₀ hμ))⟩ : caseDLieAlg μ u₀ hμ) =
      ⟨![1, 0, -u₀, β]⟩ := by
    have h := congrArg (caseDEquivDiagScale μ u₀ hμ)
      (show (⟨sX1 + β • sX4D μ u₀, _⟩ : caseDLieAlg μ u₀ hμ) =
        ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ +
          β • ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ from rfl)
    rw [h, map_add, map_smul, caseDEquivDiagScale_sX1, caseDEquivDiagScale_sX4D]
    ext i; fin_cases i <;> simp
  simp only [LieEquiv.trans_apply, adExpCaseD, conjAutEquiv_apply, LieEquiv.symm_symm,
    LieEquiv.apply_symm_apply, hsum, map_smul, caseDEquivDiagScale_sX4D]
  ext i; fin_cases i <;> simp <;> field_simp [hβ] <;> ring

/-- Errata #5b: In Case A, any candidate set `S` whose elements all have either zero `X₅^A`-coord
or zero `X₄^A`-coord (such as the printed list in lines 480–491) fails `IsOptimalOneDimSystem`
because `X₅^A + X₄^A` is invariant in both coordinates up to a common nonzero scalar. -/
theorem not_isOptimalOneDimSystem_caseA_printed (u₀ : ℝ) {S : Set (caseALieAlg u₀)}
    (hS : ∀ y ∈ S, (caseAEquivDiagScaleProd u₀ y).1.v 3 = 0 ∨
      (caseAEquivDiagScaleProd u₀ y).2 = 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (caseAAutGroup u₀) S := by
  intro hopt
  let w : caseALieAlg u₀ :=
    (caseAEquivDiagScaleProd u₀).symm ((SemidirectLie4.e4 : DiagScaleLie4), 1)
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun q : caseALieAlg u₀ ↦ (caseAEquivDiagScaleProd u₀ q).2) h0
    simp [w] at h2
  obtain ⟨y, hyS, g, hg, c, hc, hgw⟩ := hopt.2.1 w hw0
  have hconj : ∃ g' ∈ diagProdAutGroup,
      g = conjAutEquiv (caseAEquivDiagScaleProd u₀).symm g' := by
    have hmem : ∀ g ∈ caseAAutGroup u₀,
        g ∈ conjAutSet (caseAEquivDiagScaleProd u₀).symm diagProdAutGroup := by
      rw [caseAAutGroup_def]
      refine genAutGroup_subset
        (isAutSubgroup_conjAutSet _ isAutSubgroup_diagProdAutGroup) ?_
      rintro _ ⟨i, ε, rfl⟩
      rw [mem_conjAutSet_iff, diagProdAutGroup_eq]
      refine ⟨_, ?_, rfl⟩
      fin_cases i
      · exact ⟨0, -3 * ε, 0, u₀ * ε, rfl⟩
      · exact ⟨0, 0, -ε, 0, by simp⟩
      · exact ⟨0, 0, 0, -ε, by simp⟩
      · exact ⟨0, 0, 0, 0, by rw [diagAffAut_zero]; simp⟩
      · exact ⟨ε, 0, 0, 0, by simp⟩
    obtain ⟨g', hg', hgg'⟩ := (mem_conjAutSet_iff _ _ _).mp (hmem g hg)
    exact ⟨g', hg', hgg'.symm⟩
  obtain ⟨g', hg', rfl⟩ := hconj
  rw [diagProdAutGroup_eq] at hg'
  obtain ⟨s, t₁, t₂, t₃, rfl⟩ := hg'
  have hmap := congrArg (caseAEquivDiagScaleProd u₀) hgw
  simp only [conjAutEquiv_apply, LieEquiv.symm_symm, LieEquiv.apply_symm_apply,
    map_smul, w] at hmap
  have h3 : (1 : ℝ) = c * (caseAEquivDiagScaleProd u₀ y).1.v 3 := by
    simpa using congrFun (congrArg (fun p : DiagScaleLie4 × ℝ ↦ p.1.v) hmap) 3
  have hz : (1 : ℝ) = c * (caseAEquivDiagScaleProd u₀ y).2 := by
    simpa using congrArg Prod.snd hmap
  rcases hS y hyS with h | h <;> simp [h] at h3 hz

/-- Errata #5d: In Case E, `X₁ + α X₃` is conjugate to `X₁` via `Ad(exp(-α X₄^E))`, refuting
irredundancy of any optimal system list containing both `X₁` and `X₁ + α X₃` (`α ≠ 0`). -/
theorem caseE_printed_redundancy_X1_add_X3 (α : ℝ) :
    adExpCaseE 3 (-α) (⟨sX1 + α • sX3, add_mem sX1_mem_caseELieAlg
      (Submodule.smul_mem _ _ sX3_mem_caseELieAlg)⟩ : caseELieAlg) =
    ⟨sX1, sX1_mem_caseELieAlg⟩ := by
  apply EquivLike.injective caseEEquivHeisenbergProd
  have hL : caseEEquivHeisenbergProd (⟨sX1 + α • sX3,
      add_mem sX1_mem_caseELieAlg (Submodule.smul_mem _ _ sX3_mem_caseELieAlg)⟩ : caseELieAlg) =
      (TauCeti.heisenbergX ℝ + α • TauCeti.heisenbergZ ℝ, 0) := by
    have h := congrArg caseEEquivHeisenbergProd
      (show (⟨sX1 + α • sX3, _⟩ : caseELieAlg) =
        ⟨sX1, sX1_mem_caseELieAlg⟩ + α • ⟨sX3, sX3_mem_caseELieAlg⟩ from rfl)
    rw [h, map_add, map_smul, caseEEquivHeisenbergProd_sX1, caseEEquivHeisenbergProd_sX3]
    exact Prod.ext rfl (by simp)
  simp only [adExpCaseE, conjAutEquiv_apply, LieEquiv.symm_symm, LieEquiv.apply_symm_apply,
    hL, caseEEquivHeisenbergProd_sX1, heisProdInnAut_apply]
  refine Prod.ext ?_ rfl
  simp [TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergZ]

end Papers.arxiv_2107_01647
