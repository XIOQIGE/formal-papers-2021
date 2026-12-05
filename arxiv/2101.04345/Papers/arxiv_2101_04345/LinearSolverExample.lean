module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04345.LinearSolvers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Solvable and Unsolvable LAE Deadbeat Benchmark (`arXiv:2101.04345v1`)

This module formalizes Example 1 of Section VII of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`, lines 1201–1283),
verifying rank `2`, explicit pseudoinverse factor `F₁ = H₁ * (H₁ᵀ * H₁)⁻¹`, candidate nilpotent
gain design `candidateGain`, two-step finite-iteration convergence, affine solution set for the
solvable reference `[1, 3, 4, 2, 2]ᵀ`, and affine least-squares solution set and residual norm
`Real.sqrt 14 / 3` for the unsolvable reference `[1, 2, 1, 1, 2]ᵀ`, under standard Lean axioms.

## Main declarations

- `ex1G`, `ex1H₁`, `ex1F₁`, `ex1Decomp`, `ex1Ktilde`, `ex1Khat`, `ex1K`, `ex1U₀`, `ex1Yd1`,
  `ex1Yd2`.
- `ex1F₁_eq`, `ex1G_rank`, `ex1Khat_eq`, `ex1_closedLoop_eq`.
- `ex1_case_c1`, `ex1_case_c2`.

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`), Section VII, Example 1
  (lines 1201–1283).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_04345

open Matrix

section Example1

/-- Transfer matrix `ex1G : Matrix (Fin 5) (Fin 3) ℝ` with columns `[1, 0, 0, 2, 2]ᵀ`,
`[0, 3, 4, 0, 0]ᵀ`, and `[1, -3, -4, 2, 2]ᵀ`. -/
def ex1G : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 3, -3], ![0, 4, -4], ![2, 0, 2], ![2, 0, 2]]

/-- Selected full-column-rank column-space basis matrix `ex1H₁ : Matrix (Fin 5) (Fin 2) ℝ`. -/
def ex1H₁ : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 3], ![0, 4], ![2, 0], ![2, 0]]

/-- Pseudoinverse factor `ex1F₁ = ex1H₁ * (ex1H₁ᵀ * ex1H₁)⁻¹`. -/
noncomputable def ex1F₁ : Matrix (Fin 5) (Fin 2) ℝ :=
  ex1H₁ * (ex1H₁ᵀ * ex1H₁)⁻¹

private lemma ex1F₁_def : ex1F₁ = ex1H₁ * (ex1H₁ᵀ * ex1H₁)⁻¹ := rfl

private lemma ex1H₁_gram_inv :
    (ex1H₁ᵀ * ex1H₁)⁻¹ = Matrix.of ![![(1 / 9 : ℝ), 0], ![0, 1 / 25]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ex1H₁, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

/-- Explicit rational evaluation of `ex1F₁ = ex1H₁ * (ex1H₁ᵀ * ex1H₁)⁻¹`. -/
theorem ex1F₁_eq :
    ex1F₁ = Matrix.of ![![1 / 9, 0], ![0, 3 / 25], ![0, 4 / 25], ![2 / 9, 0], ![2 / 9, 0]] := by
  rw [ex1F₁_def, ex1H₁_gram_inv]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [ex1H₁] <;> norm_num

private def ex1H₂ : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![-4, 0, 0], ![0, 0, -4], ![0, 0, 3], ![1, 1, 0], ![1, -1, 0]]

private noncomputable def ex1F₂ : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![-2 / 9, 0, 0], ![0, 0, -4 / 25], ![0, 0, 3 / 25],
    ![1 / 18, 1 / 2, 0], ![1 / 18, -1 / 2, 0]]

private lemma ex1F₁_transpose_mul_H₁ : ex1F₁ᵀ * ex1H₁ = 1 := by
  rw [ex1F₁_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ex1H₁] <;> norm_num

private lemma ex1_range_H₁ :
    LinearMap.range ex1H₁.mulVecLin = LinearMap.range ex1G.mulVecLin := by
  have hGH₁ : ex1G = ex1H₁ * Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ex1G, ex1H₁]
  have hH₁G : ex1H₁ = ex1G * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [ex1G, ex1H₁]
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] *ᵥ c, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] *ᵥ u, ?_⟩⟩
  · rw [mulVecLin_apply, mulVec_mulVec, ← hH₁G, ← mulVecLin_apply, hc]
  · rw [mulVecLin_apply, mulVec_mulVec, ← hGH₁, ← mulVecLin_apply, hu]

/-- `ex1G` has rank `2`. -/
theorem ex1G_rank : ex1G.rank = 2 := by
  have hinj : Function.Injective ex1H₁.mulVec := fun x y hxy ↦ by
    have h1 : (ex1F₁ᵀ * ex1H₁) *ᵥ x = (ex1F₁ᵀ * ex1H₁) *ᵥ y := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
    simpa [ex1F₁_transpose_mul_H₁] using h1
  have hH₁_rank : ex1H₁.rank = 2 := by
    simpa using (rank_eq_card_iff_mulVec_injective ex1H₁).mpr hinj
  rw [Matrix.rank, ← ex1_range_H₁, ← Matrix.rank, hH₁_rank]

/-- Column-space decomposition of `ex1G` extending `ex1H₁` and
`ex1F₁ = ex1H₁ * (ex1H₁ᵀ * ex1H₁)⁻¹`. -/
noncomputable def ex1Decomp : ColumnSpaceDecomp ex1G 2 where
  rank_eq := ex1G_rank
  H₁ := ex1H₁
  H₂ := ex1H₂
  F₁ := ex1F₁
  F₂ := ex1F₂
  range_H₁ := ex1_range_H₁
  F₁_transpose_mul_H₁ := ex1F₁_transpose_mul_H₁
  F₁_transpose_mul_H₂ := by
    rw [ex1F₁_eq]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [ex1H₂] <;> norm_num
  F₂_transpose_mul_H₁ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [ex1F₂, ex1H₁] <;> norm_num
  F₂_transpose_mul_H₂ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [ex1F₂, ex1H₂] <;> norm_num
  H₁_F₁_add_H₂_F₂ := by
    rw [ex1F₁_eq]
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [ex1H₁, ex1H₂, ex1F₂] <;> norm_num

/-- Target `2 × 2` nilpotent Jordan block `Matrix.of ![![0, 1], ![0, 0]]`. -/
def ex1Ktilde : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0]]

private lemma ex1Ktilde_def : ex1Ktilde = Matrix.of ![![0, 1], ![0, 0]] := rfl

/-- Candidate deadbeat subsystem gain `ex1Khat = candidateGain ex1Decomp ex1Ktilde`. -/
noncomputable def ex1Khat : Matrix (Fin 3) (Fin 2) ℝ :=
  candidateGain ex1Decomp ex1Ktilde

private lemma ex1Khat_def : ex1Khat = candidateGain ex1Decomp ex1Ktilde := rfl

/-- Full `3 × 5` deadbeat P-type ILC gain `ex1K = ex1Khat * ex1Decomp.F₁ᵀ`. -/
noncomputable def ex1K : Matrix (Fin 3) (Fin 5) ℝ :=
  ex1Khat * ex1Decomp.F₁ᵀ

private lemma ex1K_def : ex1K = ex1Khat * ex1Decomp.F₁ᵀ := rfl

/-- Benchmark initial input `ex1U₀ = ![1, 0, 0]`. -/
def ex1U₀ : Fin 3 → ℝ := ![1, 0, 0]

/-- Trackable desired reference `ex1Yd1 = ![1, 3, 4, 2, 2]`. -/
def ex1Yd1 : Fin 5 → ℝ := ![1, 3, 4, 2, 2]

/-- Untrackable desired reference `ex1Yd2 = ![1, 2, 1, 1, 2]`. -/
def ex1Yd2 : Fin 5 → ℝ := ![1, 2, 1, 1, 2]

private lemma ex1_F₁_transpose_mul_G :
    ex1Decomp.F₁ᵀ * ex1G = Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] := by
  change ex1F₁ᵀ * ex1G = _
  rw [ex1F₁_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ex1G] <;> norm_num

/-- Explicit evaluation of the candidate deadbeat subsystem gain `ex1Khat`. -/
theorem ex1Khat_eq :
    ex1Khat = Matrix.of ![![2 / 3, -1 / 3], ![1 / 3, 1 / 3], ![1 / 3, -2 / 3]] := by
  rw [ex1Khat_def, candidateGain_apply]
  have hGTF₁ : ex1Gᵀ * ex1Decomp.F₁ = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![1, -1]] := by
    change ex1Gᵀ * ex1F₁ = _
    rw [ex1F₁_eq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [ex1G] <;> norm_num
  have hgram : ex1Decomp.F₁ᵀ * ex1G * ex1Gᵀ * ex1Decomp.F₁ =
      Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] := by
    rw [Matrix.mul_assoc (ex1Decomp.F₁ᵀ * ex1G) ex1Gᵀ ex1Decomp.F₁, ex1_F₁_transpose_mul_G, hGTF₁]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinv : (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]])⁻¹ =
      Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hgram, hinv, hGTF₁, ex1Ktilde_def]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Closed-loop nilpotency verification `1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat = ex1Ktilde`,
`ex1Ktilde ^ 2 = 0`, `nilpotencyIndex (1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat) = 2`, and
`HasSubsystemDeadbeatCondition ex1Decomp ex1Khat`. -/
theorem ex1_closedLoop_eq :
    1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat = ex1Ktilde ∧
      ex1Ktilde ^ 2 = 0 ∧
      nilpotencyIndex (1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat) = 2 ∧
      HasSubsystemDeadbeatCondition ex1Decomp ex1Khat := by
  have hcl : 1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat = ex1Ktilde := by
    rw [ex1Khat_def, one_sub_F₁_transpose_mul_G_mul_candidateGain]
  have hsq : ex1Ktilde ^ 2 = 0 := by
    rw [sq]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ex1Ktilde]
  have hne : ex1Ktilde ^ (2 - 1) ≠ 0 := by
    change ex1Ktilde ^ 1 ≠ 0
    rw [pow_one]
    intro h0
    have h01 : (1 : ℝ) = 0 := by simpa [ex1Ktilde] using congr_fun (congr_fun h0 0) 1
    exact one_ne_zero h01
  have hNil : IsNilpotent ex1Ktilde := ⟨2, hsq⟩
  have hidx : nilpotencyIndex ex1Ktilde = 2 :=
    ((eq_nilpotencyIndex_iff (by decide) hNil).mpr ⟨by decide, hne, hsq⟩).symm
  refine ⟨hcl, hsq, hcl ▸ hidx, ?_⟩
  rw [ex1Khat_def, hasSubsystemDeadbeatCondition_candidateGain_iff]
  exact hNil

private lemma ex1_F₁_G_Khat_inv :
    (ex1Decomp.F₁ᵀ * ex1G * ex1Khat)⁻¹ = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := by
  have hFGK : ex1Decomp.F₁ᵀ * ex1G * ex1Khat = Matrix.of ![![(1 : ℝ), -1], ![0, 1]] := by
    rw [ex1_F₁_transpose_mul_G, ex1Khat_eq]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hFGK]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma ex1_proj_kernel_matrix :
    1 - ex1Khat * (ex1Decomp.F₁ᵀ * ex1G * ex1Khat)⁻¹ * ex1Decomp.F₁ᵀ * ex1G =
      Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
        ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] := by
  rw [Matrix.mul_assoc (ex1Khat * (ex1Decomp.F₁ᵀ * ex1G * ex1Khat)⁻¹) ex1Decomp.F₁ᵀ ex1G,
    ex1_F₁_G_Khat_inv, ex1_F₁_transpose_mul_G, ex1Khat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Complete verification for the trackable desired reference `ex1Yd1 = ![1, 3, 4, 2, 2]`:
projection check, exact solution `![4 / 3, 2 / 3, -1 / 3]` at iteration `2` from `ex1U₀`, closed
form of `untrackableInputLimit` for all `U₀`, and affine parameterization of `solutionSet`. -/
theorem ex1_case_c1 :
    (ex1Decomp.H₁ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd1 = ex1Yd1 ∧
      IsTrackable ex1G ex1Yd1 ∧
      ilcInput ex1G ex1K ex1Yd1 ex1U₀ 2 = ![4 / 3, 2 / 3, -1 / 3] ∧
      (∀ U₀ : Fin 3 → ℝ,
        untrackableInputLimit ex1Decomp ex1Khat ex1Yd1 U₀ =
          Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
              ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
            ![1, 1, 0]) ∧
      solutionSet ex1G ex1Yd1 =
        { U | ∃ U₀ : Fin 3 → ℝ,
          U = Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
                ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
              ![1, 1, 0] } := by
  have hF₁Y : ex1Decomp.F₁ᵀ *ᵥ ex1Yd1 = ![(1 : ℝ), 1] := by
    change ex1F₁ᵀ *ᵥ ex1Yd1 = _
    rw [ex1F₁_eq]
    ext i; fin_cases i <;>
      simp [ex1Yd1, mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  have hproj : (ex1Decomp.H₁ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd1 = ex1Yd1 := by
    rw [← mulVec_mulVec, hF₁Y]
    change ex1H₁ *ᵥ ![(1 : ℝ), 1] = ex1Yd1
    ext i; fin_cases i <;>
      simp [ex1H₁, ex1Yd1, mulVec, dotProduct, Fin.sum_univ_two]
  have htrack : IsTrackable ex1G ex1Yd1 :=
    (isTrackable_iff_H₁_mul_F₁_transpose_mulVec ex1Decomp).mpr
      (by rwa [← mulVec_mulVec] at hproj)
  have hconst : (ex1Khat * (ex1Decomp.F₁ᵀ * ex1G * ex1Khat)⁻¹ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd1 =
      ![(1 : ℝ), 1, 0] := by
    rw [← mulVec_mulVec ex1Yd1 _ ex1Decomp.F₁ᵀ, hF₁Y, ex1_F₁_G_Khat_inv, ex1Khat_eq]
    ext i; fin_cases i <;>
      simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hlim : ∀ U₀ : Fin 3 → ℝ,
      untrackableInputLimit ex1Decomp ex1Khat ex1Yd1 U₀ =
        Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
            ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
          ![1, 1, 0] := fun U₀ ↦ by
    rw [untrackableInputLimit_apply, ex1_proj_kernel_matrix, hconst]
  have hdb := ex1_closedLoop_eq
  have hit2 : ilcInput ex1G ex1K ex1Yd1 ex1U₀ 2 = ![4 / 3, 2 / 3, -1 / 3] := by
    have hle : nilpotencyIndex (1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat) ≤ 2 := by rw [hdb.2.2.1]
    rw [ex1K_def,
      (ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hdb.2.2.2 ex1Yd1 ex1U₀ hle).1,
      hlim ex1U₀]
    ext i; fin_cases i <;> simp [ex1U₀] <;> norm_num
  have hsol : solutionSet ex1G ex1Yd1 =
      { U | ∃ U₀ : Fin 3 → ℝ,
        U = Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
              ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
            ![1, 1, 0] } := by
    have hKfull : HasReducedGainCondition ex1Decomp (ex1Khat * ex1Decomp.F₁ᵀ) :=
      (hasReducedGainCondition_mul_F₁_transpose ex1Decomp ex1Khat).mpr
        hdb.2.2.2.hasSubsystemGainCondition
    rw [← learnedInputSet_eq_solutionSet htrack hKfull,
      learnedInputSet_mul_F₁_transpose_eq_untrackableLearnedSet, untrackableLearnedSet_def]
    simp_rw [hlim]
  exact ⟨hproj, htrack, hit2, hlim, hsol⟩

/-- Complete verification for the untrackable desired reference `ex1Yd2 = ![1, 2, 1, 1, 2]`:
untrackability check, exact least-squares solution `![133 / 135, 26 / 135, -28 / 135]` at iteration
`2` from `ex1U₀`, optimal Euclidean residual norm `Real.sqrt 14 / 3`, closed form of
`untrackableInputLimit` for all `U₀`, and affine parameterization of `leastSquaresSet`. -/
theorem ex1_case_c2 :
    (ex1Decomp.H₁ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd2 ≠ ex1Yd2 ∧
      ¬ IsTrackable ex1G ex1Yd2 ∧
      ilcInput ex1G ex1K ex1Yd2 ex1U₀ 2 = ![133 / 135, 26 / 135, -28 / 135] ∧
      euclideanNorm (ex1Yd2 - ex1G *ᵥ ![133 / 135, 26 / 135, -28 / 135]) = Real.sqrt 14 / 3 ∧
      (∀ U₀ : Fin 3 → ℝ,
        untrackableInputLimit ex1Decomp ex1Khat ex1Yd2 U₀ =
          Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
              ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
            ![88 / 135, 71 / 135, 17 / 135]) ∧
      leastSquaresSet ex1G ex1Yd2 =
        { U | ∃ U₀ : Fin 3 → ℝ,
          U = Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
                ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
              ![88 / 135, 71 / 135, 17 / 135] } := by
  have hF₁Y : ex1Decomp.F₁ᵀ *ᵥ ex1Yd2 = ![(7 / 9 : ℝ), 2 / 5] := by
    change ex1F₁ᵀ *ᵥ ex1Yd2 = _
    rw [ex1F₁_eq]
    ext i; fin_cases i <;>
      simp [ex1Yd2, mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  have hproj_ne : (ex1Decomp.H₁ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd2 ≠ ex1Yd2 := by
    intro heq
    rw [← mulVec_mulVec, hF₁Y] at heq
    have h0 := congr_fun heq 0
    simp [ex1Decomp, ex1H₁, ex1Yd2, mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have hnot_track : ¬ IsTrackable ex1G ex1Yd2 := fun hT ↦
    hproj_ne <| by
      rw [← mulVec_mulVec]
      exact (isTrackable_iff_H₁_mul_F₁_transpose_mulVec ex1Decomp).mp hT
  have hconst : (ex1Khat * (ex1Decomp.F₁ᵀ * ex1G * ex1Khat)⁻¹ * ex1Decomp.F₁ᵀ) *ᵥ ex1Yd2 =
      ![(88 / 135 : ℝ), 71 / 135, 17 / 135] := by
    rw [← mulVec_mulVec ex1Yd2 _ ex1Decomp.F₁ᵀ, hF₁Y, ex1_F₁_G_Khat_inv, ex1Khat_eq]
    ext i; fin_cases i <;>
      simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hlim : ∀ U₀ : Fin 3 → ℝ,
      untrackableInputLimit ex1Decomp ex1Khat ex1Yd2 U₀ =
        Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
            ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
          ![88 / 135, 71 / 135, 17 / 135] := fun U₀ ↦ by
    rw [untrackableInputLimit_apply, ex1_proj_kernel_matrix, hconst]
  have hdb := ex1_closedLoop_eq
  have hit2 : ilcInput ex1G ex1K ex1Yd2 ex1U₀ 2 = ![133 / 135, 26 / 135, -28 / 135] := by
    have hle : nilpotencyIndex (1 - ex1Decomp.F₁ᵀ * ex1G * ex1Khat) ≤ 2 := by rw [hdb.2.2.1]
    rw [ex1K_def,
      (ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hdb.2.2.2 ex1Yd2 ex1U₀ hle).1,
      hlim ex1U₀]
    ext i; fin_cases i <;> simp [ex1U₀] <;> norm_num
  have hnorm :
      euclideanNorm (ex1Yd2 - ex1G *ᵥ ![133 / 135, 26 / 135, -28 / 135]) = Real.sqrt 14 / 3 := by
    have hsq : euclideanNorm (ex1Yd2 - ex1G *ᵥ ![(133 / 135 : ℝ), 26 / 135, -28 / 135]) ^ 2 =
        (Real.sqrt 14 / 3) ^ 2 := by
      rw [sq_euclideanNorm_eq_dotProduct, div_pow, Real.sq_sqrt (by norm_num)]
      simp [ex1Yd2, ex1G, dotProduct, Fin.sum_univ_five]
      norm_num
    have hnn1 := euclideanNorm_nonneg (ex1Yd2 - ex1G *ᵥ ![(133 / 135 : ℝ), 26 / 135, -28 / 135])
    have hnn2 : 0 ≤ Real.sqrt 14 / 3 := div_nonneg (Real.sqrt_nonneg 14) (by norm_num)
    nlinarith [sq_eq_sq₀ hnn1 hnn2 |>.mp hsq]
  have hls : leastSquaresSet ex1G ex1Yd2 =
      { U | ∃ U₀ : Fin 3 → ℝ,
        U = Matrix.of ![![(1 / 3 : ℝ), -1 / 3, -1 / 3],
              ![-1 / 3, 1 / 3, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3]] *ᵥ U₀ +
            ![88 / 135, 71 / 135, 17 / 135] } := by
    have horth : ex1Decomp.H₁ᵀ * ex1Decomp.H₂ = 0 :=
      H₁_transpose_mul_H₂_eq_zero_of_F₁_eq ex1Decomp ex1F₁_def
    rw [← (unsolvable_lae_ilc_synthesis hdb.2.2.2.hasSubsystemGainCondition).2.2.mpr horth
      ex1Yd2 hnot_track, untrackableLearnedSet_def]
    simp_rw [hlim]
  exact ⟨hproj_ne, hnot_track, hit2, hnorm, hlim, hls⟩

end Example1

end Papers.arxiv_2101_04345
