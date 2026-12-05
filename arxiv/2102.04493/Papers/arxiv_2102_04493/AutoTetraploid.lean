module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel D. Bustamante, Pauline Mellon, M.
   Victoria Velasco, "Determining when an algebra is an evolution algebra", arXiv:2102.04493
   (v1), https://arxiv.org/abs/2102.04493, DOI: https://doi.org/10.3390/math8081349. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2102_04493.Characterization

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auto-Tetraploid Inheritance Algebras and Their Deformations

Formalization of Examples `` and `` from Section 3 of Bustamante,
Mellon, and Velasco (`arXiv:2102.04493v1`), proved under standard Lean axioms.

## Main declarations

- **Gametic algebra for auto-tetraploid inheritance (`T₀`)**:
  `autoTetraploidMStruct`, `autoTetraploidMStruct_isSymm`, `AutoTetraploidAlg`,
  `autoTetraploid_mul_e0_e0`, `autoTetraploid_mul_e1_e1`, `autoTetraploid_mul_e0_e2`,
  `autoTetraploid_mul_e2_e2`, `autoTetraploid_mul_e1_e2`, `autoTetraploid_mul_e0_e1`,
  `autoTetraploid_isBaric`, `autoTetraploid_M1_det`, `autoTetraploid_M1_isUnit_det`,
  `autoTetraploid_M1_inv`, `autoTetraploid_M1_inv_mul_M2`,
  `autoTetraploid_M1_inv_mul_M2_not_isDiagonalizable`,
  `autoTetraploid_M1_inv_mul_M2_hasEigenvalue_iff`,
  `autoTetraploid_M1_inv_mul_M2_eigenspace`,
  `autoTetraploid_M1_inv_mul_M2_finrank_eigenspace`,
  `autoTetraploid_complex_not_isEvolutionAlgebra`,
  `autoTetraploid_real_not_isEvolutionAlgebra`,
  `autoTetraploid_M1_inv_mul_M3`, `autoTetraploid_M1_inv_mul_M2_mul_M3`,
  `autoTetraploid_M1_inv_mul_M3_mul_M2`, `autoTetraploid_commuting_not_evolution`.
- **Deformed auto-tetraploid inheritance (`T_ε`)**:
  `deformedAutoTetraploidMStruct`, `deformedAutoTetraploidMStruct_isSymm`,
  `DeformedAutoTetraploidAlg`, `deformedAutoTetraploidMStruct_at_zero`,
  `deformedAutoTetraploid_mul_e0_e0`, `deformedAutoTetraploid_mul_e1_e1`,
  `deformedAutoTetraploid_mul_e2_e2`, `deformedAutoTetraploid_mul_e0_e2`,
  `deformedAutoTetraploid_mul_e1_e2`, `deformedAutoTetraploid_mul_e0_e1`,
  `deformedAutoTetraploidMStruct_nonneg`, `deformedAutoTetraploid_weight_eq`,
  `deformedAutoTetraploid_isBaric`, `deformedAutoTetraploid_isBaric_real`,
  `deformedAutoTetraploid_M1_det`, `deformedAutoTetraploid_M1_isUnit_det`,
  `deformedAutoTetraploid_M1_inv`, `deformedAutoTetraploid_M1_inv_mul_M2`,
  `deformedAutoTetraploid_M1_inv_mul_M3`, `deformedAutoTetraploid_M1_inv_mul_comm`,
  `autoTetraploidRadical`, `sq_autoTetraploidRadical`, `autoTetraploidRadical_pos`,
  `deformedAutoTetraploidP`, `deformedAutoTetraploidP_det`,
  `deformedAutoTetraploidP_isUnit_det`, `deformedAutoTetraploid_diag_M2`,
  `deformedAutoTetraploid_printed_diag_M2_false`, `deformedAutoTetraploid_diag_M3`,
  `deformedAutoTetraploid_congr_M1`, `deformedAutoTetraploid_congr_M2`,
  `deformedAutoTetraploid_congr_M3`, `deformedAutoTetraploid_real_isEvolutionAlgebra`,
  `deformedAutoTetraploid_complex_isEvolutionAlgebra`,
  `deformedAutoTetraploid_zero_real_not_isEvolutionAlgebra`,
  `deformedAutoTetraploid_zero_complex_not_isEvolutionAlgebra`.

## Source correspondence

- `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex`
  (`arXiv:2102.04493v1`):
  - Example `` (L1142–1267): `autoTetraploidMStruct` through
    `autoTetraploid_commuting_not_evolution`.
  - Example `` (L1269–1430): `deformedAutoTetraploidMStruct` through
    `deformedAutoTetraploid_zero_complex_not_isEvolutionAlgebra`.

## Formalization Notes

- In Example `` (`arXiv_Final_Revised_Version-MB-PM-VV-886888.tex`, L1363,
  `arXiv:2102.04493v1`), the `(3,3)` diagonal entry of `P⁻¹ M₁⁻¹ M₂ P` is printed as
  `2 - 9ε + 3 S_ε` with a missing minus sign; the true eigenvalue is `-2 - 9ε + 3 S_ε`. Both
  the refutation (`deformedAutoTetraploid_printed_diag_M2_false`) and the corrected identity
  (`deformedAutoTetraploid_diag_M2`) are proved below.
-/

public section

namespace Papers.arxiv_2102_04493

open Matrix PaperLib

/-! ### 1. Example ``: Gametic algebra for auto-tetraploid inheritance -/

section AutoTetraploid

/-- The three `3 × 3` multiplication structure matrices `(M₁, M₂, M₃)` of the gametic algebra
`T₀` for auto-tetraploid inheritance (Example ``). -/
def autoTetraploidMStruct (K : Type*) [Field K] : Fin 3 → Matrix (Fin 3) (Fin 3) K
  | ⟨0, _⟩ => !![1, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0]
  | ⟨1, _⟩ => !![0, 1 / 2, 2 / 3; 1 / 2, 2 / 3, 1 / 2; 2 / 3, 1 / 2, 0]
  | ⟨2, _⟩ => !![0, 0, 1 / 6; 0, 1 / 6, 1 / 2; 1 / 6, 1 / 2, 1]

theorem autoTetraploidMStruct_def (K : Type*) [Field K] :
    autoTetraploidMStruct K = fun k ↦
      match k with
      | ⟨0, _⟩ => !![1, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0]
      | ⟨1, _⟩ => !![0, 1 / 2, 2 / 3; 1 / 2, 2 / 3, 1 / 2; 2 / 3, 1 / 2, 0]
      | ⟨2, _⟩ => !![0, 0, 1 / 6; 0, 1 / 6, 1 / 2; 1 / 6, 1 / 2, 1] := (rfl)

@[simp] theorem autoTetraploidMStruct_zero (K : Type*) [Field K] :
    autoTetraploidMStruct K 0 = !![1, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0] := (rfl)

@[simp] theorem autoTetraploidMStruct_one (K : Type*) [Field K] :
    autoTetraploidMStruct K 1 = !![0, 1 / 2, 2 / 3; 1 / 2, 2 / 3, 1 / 2; 2 / 3, 1 / 2, 0] := (rfl)

@[simp] theorem autoTetraploidMStruct_two (K : Type*) [Field K] :
    autoTetraploidMStruct K 2 = !![0, 0, 1 / 6; 0, 1 / 6, 1 / 2; 1 / 6, 1 / 2, 1] := (rfl)

/-- Every m-structure matrix of `T₀` is symmetric. -/
theorem autoTetraploidMStruct_isSymm (K : Type*) [Field K] (k : Fin 3) :
    (autoTetraploidMStruct K k).IsSymm := by
  fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The gametic algebra `T₀` for auto-tetraploid inheritance over a field `K`. -/
abbrev AutoTetraploidAlg (K : Type*) [Field K] :=
  AlgOfSymmMStruct (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)

private lemma stdBasis_mul_toFun {K : Type*} [Field K] {M : Fin 3 → Matrix (Fin 3) (Fin 3) K}
    {hM : ∀ k, (M k).IsSymm} (i j k : Fin 3) :
    (AlgOfSymmMStruct.stdBasis M hM i * AlgOfSymmMStruct.stdBasis M hM j).toFun k = M k i j := by
  have h := congrFun (congrFun (AlgOfSymmMStruct.mStructMatrix_stdBasis (M := M) (hM := hM) k) i) j
  simpa [mStructMatrix_apply, AlgOfSymmMStruct.stdBasis_repr_apply] using h

section AutoTetraploidMulTable

variable {K : Type*} [Field K]

/-- Multiplication relation `e₁² = e₁` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e0_e0 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 0 * e 0 = e 0 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

/-- Multiplication relation `e₃² = e₃` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e2_e2 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 2 * e 2 = e 2 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

/-- Multiplication relation `e₂ e₃ = (1/2)(e₂ + e₃)` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e1_e2 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 1 * e 2 = (1 / 2 : K) • (e 1 + e 2) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

/-- Multiplication relation `e₁ e₂ = (1/2)(e₁ + e₂)` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e0_e1 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 0 * e 1 = (1 / 2 : K) • (e 0 + e 1) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

end AutoTetraploidMulTable

section AutoTetraploidAlgebraic

variable {K : Type*} [Field K] [CharZero K]

/-- Multiplication relation `e₂² = (1/6)(e₁ + 4 e₂ + e₃)` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e1_e1 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 1 * e 1 = (1 / 6 : K) • (e 0 + (4 : K) • e 1 + e 2) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]; norm_num

/-- Multiplication relation `e₁ e₃ = (1/6)(e₁ + 4 e₂ + e₃)` in `T₀` (Example ``). -/
theorem autoTetraploid_mul_e0_e2 :
    let e := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct K) (autoTetraploidMStruct_isSymm K)
    e 0 * e 2 = (1 / 6 : K) • (e 0 + (4 : K) • e 1 + e 2) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]; norm_num

/-- The auto-tetraploid algebra `T₀` is baric, with weight `ξ(e_j) = 1` for `j = 1, 2, 3`. -/
theorem autoTetraploid_isBaric : IsBaric K (AutoTetraploidAlg K) := by
  refine AlgOfSymmMStruct.isBaric_of_weight (fun _ ↦ (1 : K)) ⟨0, one_ne_zero⟩ fun i j ↦ ?_
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Determinant of the first m-structure matrix `M₁` of `T₀`: `det M₁ = -1/216`. -/
theorem autoTetraploid_M1_det : (autoTetraploidMStruct K 0).det = -1 / 216 := by
  rw [Matrix.det_fin_three]
  simp
  norm_num

/-- The first m-structure matrix `M₁` of `T₀` is invertible. -/
theorem autoTetraploid_M1_isUnit_det : IsUnit (autoTetraploidMStruct K 0).det := by
  rw [autoTetraploid_M1_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Explicit inverse `M₁⁻¹` for `T₀` (Example ``). -/
theorem autoTetraploid_M1_inv :
    (autoTetraploidMStruct K 0)⁻¹ = !![0, 0, 6; 0, 6, -18; 6, -18, 18] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit product `M₁⁻¹ M₂` for `T₀` (Example ``). -/
theorem autoTetraploid_M1_inv_mul_M2 :
    (autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1 =
      !![4, 3, 0; -9, -5, 3; 3, 0, -5] := by
  rw [autoTetraploid_M1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit product `M₁⁻¹ M₃` for `T₀` (Example ``). -/
theorem autoTetraploid_M1_inv_mul_M3 :
    (autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 2 =
      !![1, 3, 6; -3, -8, -15; 3, 6, 10] := by
  rw [autoTetraploid_M1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit product `(M₁⁻¹ M₂)(M₁⁻¹ M₃)` for `T₀` (Example ``). -/
theorem autoTetraploid_M1_inv_mul_M2_mul_M3 :
    ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1) *
      ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 2) =
      !![-5, -12, -21; 15, 31, 51; -12, -21, -32] := by
  rw [autoTetraploid_M1_inv_mul_M2, autoTetraploid_M1_inv_mul_M3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit product `(M₁⁻¹ M₃)(M₁⁻¹ M₂)` for `T₀`, matching `(M₁⁻¹ M₂)(M₁⁻¹ M₃)`. -/
theorem autoTetraploid_M1_inv_mul_M3_mul_M2 :
    ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 2) *
      ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1) =
      !![-5, -12, -21; 15, 31, 51; -12, -21, -32] := by
  rw [autoTetraploid_M1_inv_mul_M2, autoTetraploid_M1_inv_mul_M3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The shifted matrix `M₁⁻¹ M₂ + 2 I` is nilpotent of index `3`. -/
private lemma autoTetraploid_shifted_pow_three :
    ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1 + (2 : K) • 1) ^ 3 = 0 := by
  rw [autoTetraploid_M1_inv_mul_M2, pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The shifted matrix `M₁⁻¹ M₂ + 2 I` is nonzero. -/
private lemma autoTetraploid_shifted_ne_zero :
    (autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1 + (2 : K) • 1 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [autoTetraploid_M1_inv_mul_M2] at h00
  simp at h00
  norm_num at h00

/-- `M₁⁻¹ M₂` is not diagonalizable by similarity over any characteristic-zero field `K`
(in particular over `ℂ`). -/
theorem autoTetraploid_M1_inv_mul_M2_not_isDiagonalizable :
    ¬((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1).IsDiagonalizable := by
  intro hdiag
  have hshift : ((autoTetraploidMStruct K 0)⁻¹ * autoTetraploidMStruct K 1 +
      (2 : K) • 1).IsDiagonalizable :=
    (Matrix.isDiagonalizable_add_smul_one_iff _ (2 : K)).mpr hdiag
  exact autoTetraploid_shifted_ne_zero
    (hshift.eq_zero_of_isNilpotent ⟨3, autoTetraploid_shifted_pow_three⟩)

end AutoTetraploidAlgebraic

/-- The complex matrix `M₁⁻¹ M₂` of `T₀` has `-2` as its unique eigenvalue. -/
theorem autoTetraploid_M1_inv_mul_M2_hasEigenvalue_iff (μ : ℂ) :
    Module.End.HasEigenvalue
      ((autoTetraploidMStruct ℂ 0)⁻¹ * autoTetraploidMStruct ℂ 1).mulVecLin μ ↔ μ = -2 := by
  set A : Matrix (Fin 3) (Fin 3) ℂ := (autoTetraploidMStruct ℂ 0)⁻¹ * autoTetraploidMStruct ℂ 1
  set N : Matrix (Fin 3) (Fin 3) ℂ := A + (2 : ℂ) • 1
  constructor
  · intro hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_mem
    have hNv : N *ᵥ v = (μ + 2) • v := by
      simp only [N, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mem, add_smul]
    have hN3 : (N ^ 3) *ᵥ v = (μ + 2) ^ 3 • v := by
      rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNv,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, Matrix.mulVec_smul, hNv, smul_smul, smul_smul]
      ring_nf
    have h0 : (μ + 2) ^ 3 • v = 0 := by
      rw [← hN3, autoTetraploid_shifted_pow_three, Matrix.zero_mulVec]
    have hpow : (μ + 2) ^ 3 = 0 := (smul_eq_zero.mp h0).resolve_right hv_ne
    have hadd : μ + 2 = 0 := by simpa using hpow
    linear_combination hadd
  · rintro rfl
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hv_mem : (![(1 : ℂ), -2, 1]) ∈ Module.End.eigenspace A.mulVecLin (-2) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      ext i
      dsimp only [A]
      rw [autoTetraploid_M1_inv_mul_M2]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    rw [hbot, Submodule.mem_bot] at hv_mem
    have h0 := congrFun hv_mem 0
    simp at h0

/-- The eigenspace of `M₁⁻¹ M₂` for the eigenvalue `-2` is spanned by `(1, -2, 1)ᵀ`. -/
theorem autoTetraploid_M1_inv_mul_M2_eigenspace :
    Module.End.eigenspace
      ((autoTetraploidMStruct ℂ 0)⁻¹ * autoTetraploidMStruct ℂ 1).mulVecLin (-2) =
      Submodule.span ℂ {![(1 : ℂ), -2, 1]} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, ?_⟩
    have h0 := congrFun hv 0
    have h2 := congrFun hv 2
    rw [autoTetraploid_M1_inv_mul_M2] at h0 h2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
    ext i
    fin_cases i
    · simp
    · simp; linear_combination -h0 / 3
    · simp; linear_combination h2 / 3
  · rintro ⟨c, rfl⟩
    ext i
    rw [autoTetraploid_M1_inv_mul_M2]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The eigenspace of `M₁⁻¹ M₂` for `-2` has complex dimension `1`. -/
theorem autoTetraploid_M1_inv_mul_M2_finrank_eigenspace :
    Module.finrank ℂ
      ↥(Module.End.eigenspace
        ((autoTetraploidMStruct ℂ 0)⁻¹ * autoTetraploidMStruct ℂ 1).mulVecLin (-2)) = 1 := by
  rw [autoTetraploid_M1_inv_mul_M2_eigenspace]
  refine finrank_span_singleton ?_
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The complex auto-tetraploid algebra `T₀` is not an evolution algebra
(Example ``, via Corollary ``). -/
theorem autoTetraploid_complex_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ (AutoTetraploidAlg ℂ) := by
  intro hEvol
  let b := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct ℂ) (autoTetraploidMStruct_isSymm ℂ)
  have hdet : IsUnit (mStructMatrix b 0).det := by
    rw [AlgOfSymmMStruct.mStructMatrix_stdBasis]
    exact autoTetraploid_M1_isUnit_det
  have hdiag := ((isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix b hdet).mp hEvol).1 1
  simp only [b, AlgOfSymmMStruct.mStructMatrix_stdBasis] at hdiag
  exact autoTetraploid_M1_inv_mul_M2_not_isDiagonalizable hdiag

private lemma autoTetraploidMStruct_map_ofReal (k : Fin 3) :
    (autoTetraploidMStruct ℝ k).map Complex.ofReal = autoTetraploidMStruct ℂ k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The real auto-tetraploid algebra `T₀` is not an evolution algebra
(Example ``, via Theorem ``). -/
theorem autoTetraploid_real_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℝ (AutoTetraploidAlg ℝ) := by
  intro hReal
  have hComp : EvolutionAlgebra.IsEvolutionAlgebra ℂ (AlgComplexification (AutoTetraploidAlg ℝ)) :=
    isEvolutionAlgebra_complexification_of_real hReal
  let bℝ := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct ℝ) (autoTetraploidMStruct_isSymm ℝ)
  let bℂ := complexifyBasis bℝ
  have hMS : ∀ k, mStructMatrix bℂ k = autoTetraploidMStruct ℂ k := fun k ↦ by
    rw [mStructMatrix_complexifyBasis, AlgOfSymmMStruct.mStructMatrix_stdBasis,
      autoTetraploidMStruct_map_ofReal]
  have hdet : IsUnit (mStructMatrix bℂ 0).det := by
    rw [hMS 0]; exact autoTetraploid_M1_isUnit_det
  have hdiag := ((isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix bℂ hdet).mp hComp).1 1
  rw [hMS 0, hMS 1] at hdiag
  exact autoTetraploid_M1_inv_mul_M2_not_isDiagonalizable hdiag

/-- Witness for Theorem `` (Example ``, L1263–1266): for `T₀` over `ℂ`,
`Ann(T₀) = {0}` and `λ₀ = (1, 0, 0)` gives a full-rank pencil `M(λ₀) = M₁` such that the matrices
`M(λ₀)⁻¹ M_k` pairwise commute, yet `T₀` is not an evolution algebra. -/
theorem autoTetraploid_commuting_not_evolution :
    let b := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct ℂ) (autoTetraploidMStruct_isSymm ℂ)
    let v₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single 0 (1 : ℂ))
    NonAssocAlgebra.annihilator ℂ (AutoTetraploidAlg ℂ) = ⊥ ∧
    ‖v₀‖ = 1 ∧
    IsUnit (Matrix.linearPencil (mStructMatrices b) v₀.ofLp).det ∧
    (∀ j k : Fin 3,
      ((Matrix.linearPencil (mStructMatrices b) v₀.ofLp)⁻¹ * mStructMatrix b j) *
        ((Matrix.linearPencil (mStructMatrices b) v₀.ofLp)⁻¹ * mStructMatrix b k) =
      ((Matrix.linearPencil (mStructMatrices b) v₀.ofLp)⁻¹ * mStructMatrix b k) *
        ((Matrix.linearPencil (mStructMatrices b) v₀.ofLp)⁻¹ * mStructMatrix b j)) ∧
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ (AutoTetraploidAlg ℂ) := by
  intro b v₀
  have hpen : Matrix.linearPencil (mStructMatrices b) v₀.ofLp = autoTetraploidMStruct ℂ 0 := by
    change Matrix.linearPencil (mStructMatrices b) (Pi.single (0 : Fin 3) (1 : ℂ)) = _
    rw [Matrix.linearPencil_single, mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis]
  have hdet0 : IsUnit (mStructMatrix b 0).det := by
    rw [AlgOfSymmMStruct.mStructMatrix_stdBasis]
    exact autoTetraploid_M1_isUnit_det
  have hmul0 : (autoTetraploidMStruct ℂ 0)⁻¹ * autoTetraploidMStruct ℂ 0 = 1 :=
    Matrix.nonsing_inv_mul _ autoTetraploid_M1_isUnit_det
  refine ⟨annihilator_eq_bot_of_isUnit_det_mStructMatrix b hdet0, ?_, ?_, ?_,
    autoTetraploid_complex_not_isEvolutionAlgebra⟩
  · simp [v₀]
  · rw [hpen]; exact autoTetraploid_M1_isUnit_det
  · intro j k
    rw [hpen, AlgOfSymmMStruct.mStructMatrix_stdBasis, AlgOfSymmMStruct.mStructMatrix_stdBasis]
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 2, 0 => rw [hmul0, one_mul, mul_one]
    | 1, 2 | 2, 1 => rw [autoTetraploid_M1_inv_mul_M2_mul_M3, autoTetraploid_M1_inv_mul_M3_mul_M2]

end AutoTetraploid

/-! ### 2. Example ``: Deformed auto-tetraploid inheritance -/

section DeformedAutoTetraploid

/-- The three `3 × 3` m-structure matrices `(M₁(ε), M₂(ε), M₃(ε))` of the deformed auto-tetraploid
algebra `T_ε` (Example ``). -/
def deformedAutoTetraploidMStruct (K : Type*) [Field K] (ε : K) :
    Fin 3 → Matrix (Fin 3) (Fin 3) K
  | ⟨0, _⟩ => !![1 + 2 * ε, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0]
  | ⟨1, _⟩ => !![8 * ε, 1 / 2, 2 / 3; 1 / 2, 2 / 3 - 3 * ε, 1 / 2; 2 / 3, 1 / 2, 0]
  | ⟨2, _⟩ =>
      !![0, 10 * ε, 1 / 6 + 10 * ε;
         10 * ε, 1 / 6 + 13 * ε, 1 / 2 + 10 * ε;
         1 / 6 + 10 * ε, 1 / 2 + 10 * ε, 1 + 10 * ε]

theorem deformedAutoTetraploidMStruct_def (K : Type*) [Field K] (ε : K) :
    deformedAutoTetraploidMStruct K ε = fun k ↦
      match k with
      | ⟨0, _⟩ => !![1 + 2 * ε, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0]
      | ⟨1, _⟩ => !![8 * ε, 1 / 2, 2 / 3; 1 / 2, 2 / 3 - 3 * ε, 1 / 2; 2 / 3, 1 / 2, 0]
      | ⟨2, _⟩ =>
          !![0, 10 * ε, 1 / 6 + 10 * ε;
             10 * ε, 1 / 6 + 13 * ε, 1 / 2 + 10 * ε;
             1 / 6 + 10 * ε, 1 / 2 + 10 * ε, 1 + 10 * ε] := (rfl)

@[simp] theorem deformedAutoTetraploidMStruct_zero (K : Type*) [Field K] (ε : K) :
    deformedAutoTetraploidMStruct K ε 0 =
      !![1 + 2 * ε, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 0; 1 / 6, 0, 0] := (rfl)

@[simp] theorem deformedAutoTetraploidMStruct_one (K : Type*) [Field K] (ε : K) :
    deformedAutoTetraploidMStruct K ε 1 =
      !![8 * ε, 1 / 2, 2 / 3; 1 / 2, 2 / 3 - 3 * ε, 1 / 2; 2 / 3, 1 / 2, 0] := (rfl)

@[simp] theorem deformedAutoTetraploidMStruct_two (K : Type*) [Field K] (ε : K) :
    deformedAutoTetraploidMStruct K ε 2 =
      !![0, 10 * ε, 1 / 6 + 10 * ε;
         10 * ε, 1 / 6 + 13 * ε, 1 / 2 + 10 * ε;
         1 / 6 + 10 * ε, 1 / 2 + 10 * ε, 1 + 10 * ε] := (rfl)

/-- Every m-structure matrix of `T_ε` is symmetric. -/
theorem deformedAutoTetraploidMStruct_isSymm (K : Type*) [Field K] (ε : K) (k : Fin 3) :
    (deformedAutoTetraploidMStruct K ε k).IsSymm := by
  fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The deformed auto-tetraploid algebra `T_ε` over a field `K`. -/
abbrev DeformedAutoTetraploidAlg (K : Type*) [Field K] (ε : K) :=
  AlgOfSymmMStruct (deformedAutoTetraploidMStruct K ε)
    (deformedAutoTetraploidMStruct_isSymm K ε)

/-- At `ε = 0`, the deformed m-structure matrices recover those of `T₀`. -/
theorem deformedAutoTetraploidMStruct_at_zero (K : Type*) [Field K] :
    deformedAutoTetraploidMStruct K 0 = autoTetraploidMStruct K := by
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

section DeformedMulTable

variable {K : Type*} [Field K] (ε : K)

/-- Multiplication relation `e₁² = e₁ + 2ε(e₁ + 4 e₂)` in `T_ε` (Example ``). -/
theorem deformedAutoTetraploid_mul_e0_e0 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 0 * e 0 = e 0 + (2 * ε) • (e 0 + (4 : K) • e 1) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]; ring

/-- Multiplication relation `e₃² = e₃ + 10ε e₃` in `T_ε`. -/
theorem deformedAutoTetraploid_mul_e2_e2 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 2 * e 2 = e 2 + (10 * ε) • e 2 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

/-- Multiplication relation `e₂ e₃ = (1/2)(e₂ + e₃) + 10ε e₃` in `T_ε`. -/
theorem deformedAutoTetraploid_mul_e1_e2 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 1 * e 2 = (1 / 2 : K) • (e 1 + e 2) + (10 * ε) • e 2 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

/-- Multiplication relation `e₁ e₂ = (1/2)(e₁ + e₂) + 10ε e₃` in `T_ε`. -/
theorem deformedAutoTetraploid_mul_e0_e1 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 0 * e 1 = (1 / 2 : K) • (e 0 + e 1) + (10 * ε) • e 2 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]

end DeformedMulTable

section DeformedAlgebraic

variable {K : Type*} [Field K] [CharZero K] (ε : K)

/-- Multiplication relation `e₂² = (1/6)(e₁ + 4 e₂ + e₃) - ε(3 e₂ - 13 e₃)` in `T_ε`. -/
theorem deformedAutoTetraploid_mul_e1_e1 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 1 * e 1 = (1 / 6 : K) • (e 0 + (4 : K) • e 1 + e 2) -
      ε • ((3 : K) • e 1 - (13 : K) • e 2) := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e] <;> ring

/-- Multiplication relation `e₁ e₃ = (1/6)(e₁ + 4 e₂ + e₃) + 10ε e₃` in `T_ε`. -/
theorem deformedAutoTetraploid_mul_e0_e2 :
    let e := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct K ε)
      (deformedAutoTetraploidMStruct_isSymm K ε)
    e 0 * e 2 = (1 / 6 : K) • (e 0 + (4 : K) • e 1 + e 2) + (10 * ε) • e 2 := by
  intro e; ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [e]; norm_num

/-- The weight function `ξ(e_j) = 1 + 10ε` satisfies the multiplicative weight identity for all
`ε`. -/
theorem deformedAutoTetraploid_weight_eq (i j : Fin 3) :
    ∑ k : Fin 3, deformedAutoTetraploidMStruct K ε k i j * (1 + 10 * ε) =
      (1 + 10 * ε) * (1 + 10 * ε) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Whenever `1 + 10ε ≠ 0`, the deformed algebra `T_ε` is baric with weight `ξ(e_j) = 1 + 10ε`. -/
theorem deformedAutoTetraploid_isBaric (hε : 1 + 10 * ε ≠ 0) :
    IsBaric K (DeformedAutoTetraploidAlg K ε) :=
  AlgOfSymmMStruct.isBaric_of_weight (fun _ ↦ 1 + 10 * ε) ⟨0, hε⟩
    (deformedAutoTetraploid_weight_eq ε)

/-- Determinant of `M₁(ε)`: `det M₁(ε) = -1/216` for all `ε`. -/
theorem deformedAutoTetraploid_M1_det : (deformedAutoTetraploidMStruct K ε 0).det = -1 / 216 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- `M₁(ε)` is nonsingular for every parameter `ε`. -/
theorem deformedAutoTetraploid_M1_isUnit_det :
    IsUnit (deformedAutoTetraploidMStruct K ε 0).det := by
  rw [deformedAutoTetraploid_M1_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Explicit inverse `M₁(ε)⁻¹` for all `ε`. -/
theorem deformedAutoTetraploid_M1_inv :
    (deformedAutoTetraploidMStruct K ε 0)⁻¹ =
      !![0, 0, 6; 0, 6, -18; 6, -18, 18 - 72 * ε] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Explicit formula for `M₁(ε)⁻¹ M₂(ε)` (Example ``, L1331–1338). -/
theorem deformedAutoTetraploid_M1_inv_mul_M2 :
    (deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 1 =
      !![4, 3, 0; -9, -5 - 18 * ε, 3; 3, 18 * ε, -5] := by
  rw [deformedAutoTetraploid_M1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Explicit formula for `M₁(ε)⁻¹ M₃(ε)` (Example ``, L1341–1349). -/
theorem deformedAutoTetraploid_M1_inv_mul_M3 :
    (deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 2 =
      !![1 + 60 * ε, 3 + 60 * ε, 6 + 60 * ε;
         -3 * (1 + 40 * ε), -2 * (4 + 51 * ε), -15 * (1 + 8 * ε);
         3 * (1 - 4 * ε - 240 * ε ^ 2), 6 * (1 - 5 * ε - 120 * ε ^ 2),
           2 * (5 - 6 * ε - 360 * ε ^ 2)] := by
  rw [deformedAutoTetraploid_M1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The matrices `M₁(ε)⁻¹ M₂(ε)` and `M₁(ε)⁻¹ M₃(ε)` commute for all `ε` (including `ε = 0`). -/
theorem deformedAutoTetraploid_M1_inv_mul_comm :
    ((deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 1) *
      ((deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 2) =
    ((deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 2) *
      ((deformedAutoTetraploidMStruct K ε 0)⁻¹ * deformedAutoTetraploidMStruct K ε 1) := by
  rw [deformedAutoTetraploid_M1_inv_mul_M2, deformedAutoTetraploid_M1_inv_mul_M3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end DeformedAlgebraic

section DeformedReal

/-- For `0 ≤ ε ≤ 2/9` (in particular the genetic parameter range `0 < ε ≤ 2/9`), every entry of
the m-structure matrices of `T_ε` is nonnegative. -/
theorem deformedAutoTetraploidMStruct_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2 / 9)
    (k i j : Fin 3) : 0 ≤ deformedAutoTetraploidMStruct ℝ ε k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Over `ℝ`, `T_ε` is baric for all `ε ≥ 0` (in particular for `0 < ε ≤ 2/9`). -/
theorem deformedAutoTetraploid_isBaric_real {ε : ℝ} (hε : 0 ≤ ε) :
    IsBaric ℝ (DeformedAutoTetraploidAlg ℝ ε) :=
  deformedAutoTetraploid_isBaric ε (by linarith)

/-- The radical `S_ε = √(3ε(3ε + 4))` governing the eigenbasis of `T_ε` (Example ``,
L1365). -/
noncomputable def autoTetraploidRadical (ε : ℝ) : ℝ :=
  Real.sqrt (3 * ε * (3 * ε + 4))

theorem autoTetraploidRadical_def (ε : ℝ) :
    autoTetraploidRadical ε = Real.sqrt (3 * ε * (3 * ε + 4)) := (rfl)

/-- For `ε ≥ 0`, `S_ε² = 3ε(3ε + 4)`. -/
theorem sq_autoTetraploidRadical {ε : ℝ} (hε : 0 ≤ ε) :
    (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := by
  rw [autoTetraploidRadical_def, Real.sq_sqrt (by nlinarith)]

/-- For `ε > 0`, the radical `S_ε` is strictly positive. -/
theorem autoTetraploidRadical_pos {ε : ℝ} (hε : 0 < ε) : 0 < autoTetraploidRadical ε := by
  rw [autoTetraploidRadical_def]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- The explicit diagonalizing matrix `P(ε)` for `T_ε` (Example ``, L1369–1377). -/
noncomputable def deformedAutoTetraploidP (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let S := autoTetraploidRadical ε
  !![1, 1, 1;
     -2, -2 - 3 * ε - S, -2 - 3 * ε + S;
     1 - 12 * ε, 1 + 3 * ε + S, 1 + 3 * ε - S]

theorem deformedAutoTetraploidP_def (ε : ℝ) :
    deformedAutoTetraploidP ε =
      !![1, 1, 1;
         -2, -2 - 3 * ε - autoTetraploidRadical ε, -2 - 3 * ε + autoTetraploidRadical ε;
         1 - 12 * ε, 1 + 3 * ε + autoTetraploidRadical ε,
           1 + 3 * ε - autoTetraploidRadical ε] := (rfl)

/-- Determinant of `P(ε)`: `det P(ε) = -24 ε S_ε` (Example ``, L1379). -/
theorem deformedAutoTetraploidP_det (ε : ℝ) :
    (deformedAutoTetraploidP ε).det = -24 * ε * autoTetraploidRadical ε := by
  rw [deformedAutoTetraploidP_def, Matrix.det_fin_three]; simp; ring

/-- For `ε > 0`, `P(ε)` is nonsingular. -/
theorem deformedAutoTetraploidP_isUnit_det {ε : ℝ} (hε : 0 < ε) :
    IsUnit (deformedAutoTetraploidP ε).det := by
  rw [deformedAutoTetraploidP_det]
  have hS : 0 < autoTetraploidRadical ε := autoTetraploidRadical_pos hε
  exact isUnit_iff_ne_zero.mpr (by nlinarith)

private lemma deformedAutoTetraploid_mul_P_M2 {ε : ℝ} (hε : 0 ≤ ε) :
    ((deformedAutoTetraploidMStruct ℝ ε 0)⁻¹ * deformedAutoTetraploidMStruct ℝ ε 1) *
      deformedAutoTetraploidP ε =
    deformedAutoTetraploidP ε *
      Matrix.diagonal ![-2, -2 - 9 * ε - 3 * autoTetraploidRadical ε,
        -2 - 9 * ε + 3 * autoTetraploidRadical ε] := by
  have hS2 : (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := sq_autoTetraploidRadical hε
  rw [deformedAutoTetraploid_M1_inv_mul_M2, deformedAutoTetraploidP_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [hS2] <;> ring

/-- Corrected similarity diagonalization of `M₁(ε)⁻¹ M₂(ε)` for `ε > 0`:
the `(3,3)` entry is `-2 - 9ε + 3 S_ε` (correcting the missing minus sign in L1363). -/
theorem deformedAutoTetraploid_diag_M2 {ε : ℝ} (hε : 0 < ε) :
    (deformedAutoTetraploidP ε)⁻¹ *
      ((deformedAutoTetraploidMStruct ℝ ε 0)⁻¹ * deformedAutoTetraploidMStruct ℝ ε 1) *
      deformedAutoTetraploidP ε =
    Matrix.diagonal ![-2, -2 - 9 * ε - 3 * autoTetraploidRadical ε,
      -2 - 9 * ε + 3 * autoTetraploidRadical ε] := by
  rw [Matrix.mul_assoc, deformedAutoTetraploid_mul_P_M2 hε.le, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (deformedAutoTetraploidP_isUnit_det hε), Matrix.one_mul]

/-- Refutation of the printed formula at L1363 of `arXiv:2102.04493v1`: for every `ε > 0`, the
`(3,3)` diagonal entry of `P(ε)⁻¹ M₁(ε)⁻¹ M₂(ε) P(ε)` is `-2 - 9ε + 3 S_ε`, not `2 - 9ε + 3 S_ε`.
-/
theorem deformedAutoTetraploid_printed_diag_M2_false {ε : ℝ} (hε : 0 < ε) :
    (deformedAutoTetraploidP ε)⁻¹ *
      ((deformedAutoTetraploidMStruct ℝ ε 0)⁻¹ * deformedAutoTetraploidMStruct ℝ ε 1) *
      deformedAutoTetraploidP ε ≠
    Matrix.diagonal ![-2, -2 - 9 * ε - 3 * autoTetraploidRadical ε,
      2 - 9 * ε + 3 * autoTetraploidRadical ε] := by
  intro hprinted
  rw [deformedAutoTetraploid_diag_M2 hε] at hprinted
  have h22 := congrFun (congrFun hprinted 2) 2
  simp at h22
  linarith

private lemma deformedAutoTetraploid_mul_P_M3 {ε : ℝ} (hε : 0 ≤ ε) :
    ((deformedAutoTetraploidMStruct ℝ ε 0)⁻¹ * deformedAutoTetraploidMStruct ℝ ε 2) *
      deformedAutoTetraploidP ε =
    deformedAutoTetraploidP ε *
      Matrix.diagonal ![1 - 72 * ε - 720 * ε ^ 2, 1 + 9 * ε + 3 * autoTetraploidRadical ε,
        1 + 9 * ε - 3 * autoTetraploidRadical ε] := by
  have hS2 : (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := sq_autoTetraploidRadical hε
  rw [deformedAutoTetraploid_M1_inv_mul_M3, deformedAutoTetraploidP_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [hS2] <;> ring

/-- Similarity diagonalization of `M₁(ε)⁻¹ M₃(ε)` for `ε > 0` (Example ``,
L1385–1392). -/
theorem deformedAutoTetraploid_diag_M3 {ε : ℝ} (hε : 0 < ε) :
    (deformedAutoTetraploidP ε)⁻¹ *
      ((deformedAutoTetraploidMStruct ℝ ε 0)⁻¹ * deformedAutoTetraploidMStruct ℝ ε 2) *
      deformedAutoTetraploidP ε =
    Matrix.diagonal ![1 - 72 * ε - 720 * ε ^ 2, 1 + 9 * ε + 3 * autoTetraploidRadical ε,
      1 + 9 * ε - 3 * autoTetraploidRadical ε] := by
  rw [Matrix.mul_assoc, deformedAutoTetraploid_mul_P_M3 hε.le, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (deformedAutoTetraploidP_isUnit_det hε), Matrix.one_mul]

/-- Congruence diagonalization of `M₁(ε)` (Example ``, L1398–1405). -/
theorem deformedAutoTetraploid_congr_M1 {ε : ℝ} (hε : 0 ≤ ε) :
    (deformedAutoTetraploidP ε)ᵀ * deformedAutoTetraploidMStruct ℝ ε 0 *
      deformedAutoTetraploidP ε =
    ε • Matrix.diagonal ![-2, 4 + 3 * ε + autoTetraploidRadical ε,
      4 + 3 * ε - autoTetraploidRadical ε] := by
  have hS2 : (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := sq_autoTetraploidRadical hε
  rw [deformedAutoTetraploidP_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [hS2] <;> ring

/-- Congruence diagonalization of `M₂(ε)` (Example ``, L1408–1415). -/
theorem deformedAutoTetraploid_congr_M2 {ε : ℝ} (hε : 0 ≤ ε) :
    (deformedAutoTetraploidP ε)ᵀ * deformedAutoTetraploidMStruct ℝ ε 1 *
      deformedAutoTetraploidP ε =
    (-2 * ε) • Matrix.diagonal ![-2,
      4 + 39 * ε + 27 * ε ^ 2 + (9 * ε + 7) * autoTetraploidRadical ε,
      4 + 39 * ε + 27 * ε ^ 2 - (9 * ε + 7) * autoTetraploidRadical ε] := by
  have hS2 : (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := sq_autoTetraploidRadical hε
  have hM2 : deformedAutoTetraploidMStruct ℝ ε 1 * deformedAutoTetraploidP ε =
      deformedAutoTetraploidMStruct ℝ ε 0 * deformedAutoTetraploidP ε *
        Matrix.diagonal ![-2, -2 - 9 * ε - 3 * autoTetraploidRadical ε,
          -2 - 9 * ε + 3 * autoTetraploidRadical ε] := by
    have h := congrArg (deformedAutoTetraploidMStruct ℝ ε 0 * ·)
      (deformedAutoTetraploid_mul_P_M2 hε)
    simpa only [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (deformedAutoTetraploid_M1_isUnit_det ε), Matrix.one_mul] using h
  rw [Matrix.mul_assoc, hM2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    deformedAutoTetraploid_congr_M1 hε, smul_mul_assoc, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp only [hS2] <;> ring

/-- Congruence diagonalization of `M₃(ε)` (Example ``, L1418–1429). -/
theorem deformedAutoTetraploid_congr_M3 {ε : ℝ} (hε : 0 ≤ ε) :
    (deformedAutoTetraploidP ε)ᵀ * deformedAutoTetraploidMStruct ℝ ε 2 *
      deformedAutoTetraploidP ε =
    ε • Matrix.diagonal ![-2 + 144 * ε + 1440 * ε ^ 2,
      4 + 75 * ε + 54 * ε ^ 2 + (18 * ε + 13) * autoTetraploidRadical ε,
      4 + 75 * ε + 54 * ε ^ 2 - (18 * ε + 13) * autoTetraploidRadical ε] := by
  have hS2 : (autoTetraploidRadical ε) ^ 2 = 3 * ε * (3 * ε + 4) := sq_autoTetraploidRadical hε
  have hM3 : deformedAutoTetraploidMStruct ℝ ε 2 * deformedAutoTetraploidP ε =
      deformedAutoTetraploidMStruct ℝ ε 0 * deformedAutoTetraploidP ε *
        Matrix.diagonal ![1 - 72 * ε - 720 * ε ^ 2, 1 + 9 * ε + 3 * autoTetraploidRadical ε,
          1 + 9 * ε - 3 * autoTetraploidRadical ε] := by
    have h := congrArg (deformedAutoTetraploidMStruct ℝ ε 0 * ·)
      (deformedAutoTetraploid_mul_P_M3 hε)
    simpa only [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (deformedAutoTetraploid_M1_isUnit_det ε), Matrix.one_mul] using h
  rw [Matrix.mul_assoc, hM3, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    deformedAutoTetraploid_congr_M1 hε, smul_mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp only [hS2] <;> ring

/-- For every `ε > 0`, the real deformed auto-tetraploid algebra `T_ε` is an evolution algebra
(Example ``). -/
theorem deformedAutoTetraploid_real_isEvolutionAlgebra {ε : ℝ} (hε : 0 < ε) :
    EvolutionAlgebra.IsEvolutionAlgebra ℝ (DeformedAutoTetraploidAlg ℝ ε) := by
  let b := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct ℝ ε)
    (deformedAutoTetraploidMStruct_isSymm ℝ ε)
  rw [isEvolutionAlgebra_iff_sdc b,
    Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det]
  refine ⟨deformedAutoTetraploidP ε, fun k ↦
    match k with
    | ⟨0, _⟩ => ε • ![-2, 4 + 3 * ε + autoTetraploidRadical ε,
        4 + 3 * ε - autoTetraploidRadical ε]
    | ⟨1, _⟩ => (-2 * ε) • ![-2,
        4 + 39 * ε + 27 * ε ^ 2 + (9 * ε + 7) * autoTetraploidRadical ε,
        4 + 39 * ε + 27 * ε ^ 2 - (9 * ε + 7) * autoTetraploidRadical ε]
    | ⟨2, _⟩ => ε • ![-2 + 144 * ε + 1440 * ε ^ 2,
        4 + 75 * ε + 54 * ε ^ 2 + (18 * ε + 13) * autoTetraploidRadical ε,
        4 + 75 * ε + 54 * ε ^ 2 - (18 * ε + 13) * autoTetraploidRadical ε],
    deformedAutoTetraploidP_isUnit_det hε, fun k ↦ ?_⟩
  rw [mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis]
  fin_cases k
  · rw [Matrix.diagonal_smul]; exact deformedAutoTetraploid_congr_M1 hε.le
  · rw [Matrix.diagonal_smul]; exact deformedAutoTetraploid_congr_M2 hε.le
  · rw [Matrix.diagonal_smul]; exact deformedAutoTetraploid_congr_M3 hε.le

private lemma deformedAutoTetraploidMStruct_map_ofReal (ε : ℝ) (k : Fin 3) :
    (deformedAutoTetraploidMStruct ℝ ε k).map Complex.ofReal =
      deformedAutoTetraploidMStruct ℂ (ε : ℂ) k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- For every `ε > 0`, the complex deformed auto-tetraploid algebra `T_ε` is an evolution algebra
(Example ``). -/
theorem deformedAutoTetraploid_complex_isEvolutionAlgebra {ε : ℝ} (hε : 0 < ε) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (DeformedAutoTetraploidAlg ℂ (ε : ℂ)) := by
  let bℝ := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct ℝ ε)
    (deformedAutoTetraploidMStruct_isSymm ℝ ε)
  let bℂ := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct ℂ (ε : ℂ))
    (deformedAutoTetraploidMStruct_isSymm ℂ (ε : ℂ))
  have hsdcℝ : Matrix.IsSimultaneouslyDiagonalizableByCongruence (mStructMatrices bℝ) :=
    (isEvolutionAlgebra_iff_sdc bℝ).mp (deformedAutoTetraploid_real_isEvolutionAlgebra hε)
  have hsdcℂ : Matrix.IsSimultaneouslyDiagonalizableByCongruence
      (fun k ↦ (mStructMatrices bℝ k).map Complex.ofReal) := hsdcℝ.map Complex.ofRealHom
  have heq : (fun k ↦ (mStructMatrices bℝ k).map Complex.ofReal) = mStructMatrices bℂ :=
    funext fun k ↦ by
      rw [mStructMatrices_apply, mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis,
        AlgOfSymmMStruct.mStructMatrix_stdBasis, deformedAutoTetraploidMStruct_map_ofReal]
  rw [heq] at hsdcℂ
  exact (isEvolutionAlgebra_iff_sdc bℂ).mpr hsdcℂ

/-- At `ε = 0`, the real deformed algebra `T₀` is not an evolution algebra. -/
theorem deformedAutoTetraploid_zero_real_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℝ (DeformedAutoTetraploidAlg ℝ 0) := by
  intro hEvol
  let b₀ := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct ℝ 0)
    (deformedAutoTetraploidMStruct_isSymm ℝ 0)
  let b := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct ℝ) (autoTetraploidMStruct_isSymm ℝ)
  have hsdc : Matrix.IsSimultaneouslyDiagonalizableByCongruence (mStructMatrices b) := by
    have h := (isEvolutionAlgebra_iff_sdc b₀).mp hEvol
    have heq : mStructMatrices b₀ = mStructMatrices b := funext fun k ↦ by
      rw [mStructMatrices_apply, mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis,
        AlgOfSymmMStruct.mStructMatrix_stdBasis, deformedAutoTetraploidMStruct_at_zero]
    rwa [heq] at h
  exact autoTetraploid_real_not_isEvolutionAlgebra ((isEvolutionAlgebra_iff_sdc b).mpr hsdc)

/-- At `ε = 0`, the complex deformed algebra `T₀` is not an evolution algebra. -/
theorem deformedAutoTetraploid_zero_complex_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ (DeformedAutoTetraploidAlg ℂ 0) := by
  intro hEvol
  let b₀ := AlgOfSymmMStruct.stdBasis (deformedAutoTetraploidMStruct ℂ 0)
    (deformedAutoTetraploidMStruct_isSymm ℂ 0)
  let b := AlgOfSymmMStruct.stdBasis (autoTetraploidMStruct ℂ) (autoTetraploidMStruct_isSymm ℂ)
  have hsdc : Matrix.IsSimultaneouslyDiagonalizableByCongruence (mStructMatrices b) := by
    have h := (isEvolutionAlgebra_iff_sdc b₀).mp hEvol
    have heq : mStructMatrices b₀ = mStructMatrices b := funext fun k ↦ by
      rw [mStructMatrices_apply, mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis,
        AlgOfSymmMStruct.mStructMatrix_stdBasis, deformedAutoTetraploidMStruct_at_zero]
    rwa [heq] at h
  exact autoTetraploid_complex_not_isEvolutionAlgebra ((isEvolutionAlgebra_iff_sdc b).mpr hsdc)

end DeformedReal

end DeformedAutoTetraploid

end Papers.arxiv_2102_04493
