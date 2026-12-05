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

public import Papers.arxiv_2101_04345.LeastSquares
public import Papers.arxiv_2101_04345.Synthesis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Statement Boundary Notes and Counterexamples (`arXiv:2101.04345v1`)

This module records self-contained counterexamples on canonical matrix carriers illustrating two
statement boundary conditions in Deyuan Meng and Yuxin Wu, *"From Control to Mathematics--Part I:
Controllability-Based Design for Iterative Methods in Solving Linear Equations"*
(`arXiv:2101.04345v1`, `tilc_s.tex`), proved under standard Lean
axioms:

1. **Completely uncontrollable `G = 0` boundary in ``(2) and ``
   (`\eqref{eq27}`)**:
   Section IV-A (``, line 355 and line 434) explicitly includes `G = 0` as the
   completely uncontrollable regime of the iteration-axis system. On `errataZeroG = 0` (`2 × 2`),
   `IsCompletelyUncontrollable errataZeroG` and
   `realizabilitySubspace errataZeroG = trackabilitySubspace errataZeroG` (`= ⊥`) hold while
   `errataZeroG.rank = 0 ≠ 2`, and `learnedInputSet errataZeroDecomp errataZeroK 0 = Set.univ` is
   not a singleton (`isCompletelyUncontrollable_errataZeroG`,
   `realizabilitySubspace_eq_trackabilitySubspace_errataZeroG_and_rank_ne`,
   `learnedInputSet_errataZeroDecomp_counterexample`). Sharp repairs (`G ≠ 0` and rank criteria)
   are proved in `Papers/arxiv_2101_04345/Basic.lean` and `Papers/arxiv_2101_04345/Synthesis.lean`.
2. **Initial-input quantification vs. matrix nilpotency index in ``
   (`\eqref{e013}`–`\eqref{e14}`)**:
   Section VI `` (lines 834–890) and Appendix C (line 2257) equate the per-trajectory
   exact-step inequalities (`\eqref{e013}`, `\eqref{e014}`) with zero spectral radius and minimal
   matrix nilpotency index (`\eqref{e11}`–`\eqref{e14}`). Using the `5 × 3` rank-2 transfer matrix
   and deadbeat gain from Example 1 (lines 1201–1247), we show:
   - for a fixed non-solution initial input, exact convergence can occur strictly before the
     minimal matrix nilpotency index `ν₁ = 2` (`errataEx1_trackable_early_termination`) and
     likewise in the untrackable least-squares setting before `ν₂ = 2`
     (`errataEx1_untrackable_early_termination`);
   - conversely, exact finite-step convergence along a single trajectory does not imply that the
     reduced closed-loop matrix has spectral radius zero
     (`errataEx1_single_trajectory_not_nilpotent`).
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

/-! ### Completely uncontrollable `G = 0` boundary counterexamples -/

/-- Two-by-two zero transfer matrix representing a completely uncontrollable system with
two-dimensional input and output spaces. -/
def errataZeroG : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Unapplied definitional unfolding of `errataZeroG`. -/
theorem errataZeroG_def : errataZeroG = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Entrywise evaluation of `errataZeroG`. -/
@[simp, grind =]
theorem errataZeroG_apply (i j : Fin 2) : errataZeroG i j = 0 := by rfl

/-- Zero feedback gain on two-dimensional input and output spaces. -/
def errataZeroK : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Unapplied definitional unfolding of `errataZeroK`. -/
theorem errataZeroK_def : errataZeroK = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Entrywise evaluation of `errataZeroK`. -/
@[simp, grind =]
theorem errataZeroK_apply (i j : Fin 2) : errataZeroK i j = 0 := by rfl

/-- Explicit rank-0 column-space decomposition of `errataZeroG`. -/
def errataZeroDecomp : ColumnSpaceDecomp errataZeroG 0 where
  rank_eq := by rw [errataZeroG_def, Matrix.rank_zero]
  H₁ := 0; H₂ := 1; F₁ := 0; F₂ := 1
  range_H₁ := by ext y; simp [errataZeroG_def]
  F₁_transpose_mul_H₁ := Subsingleton.elim _ _
  F₁_transpose_mul_H₂ := by simp
  F₂_transpose_mul_H₁ := by simp
  F₂_transpose_mul_H₂ := by simp
  H₁_F₁_add_H₂_F₂ := by simp

/-- Explicit matrix components `(H₁, H₂, F₁, F₂) = (0, 1, 0, 1)` of `errataZeroDecomp`. -/
theorem errataZeroDecomp_components :
    errataZeroDecomp.H₁ = 0 ∧ errataZeroDecomp.H₂ = 1 ∧
      errataZeroDecomp.F₁ = 0 ∧ errataZeroDecomp.F₂ = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The `2 × 2` zero transfer matrix `errataZeroG` is completely uncontrollable. -/
theorem isCompletelyUncontrollable_errataZeroG : IsCompletelyUncontrollable errataZeroG :=
  isCompletelyUncontrollable_iff_eq_zero.mpr errataZeroG_def

/-- On `errataZeroG`, both `realizabilitySubspace` and `trackabilitySubspace` equal `⊥`, so they
coincide even though `errataZeroG.rank ≠ 2`. -/
theorem realizabilitySubspace_eq_trackabilitySubspace_errataZeroG_and_rank_ne :
    realizabilitySubspace errataZeroG = ⊥ ∧
      trackabilitySubspace errataZeroG = ⊥ ∧
      realizabilitySubspace errataZeroG = trackabilitySubspace errataZeroG ∧
      errataZeroG.rank ≠ 2 := by
  have hT : trackabilitySubspace errataZeroG = ⊥ := by
    rw [trackabilitySubspace_eq_range, Submodule.eq_bot_iff]
    rintro _ ⟨u, rfl⟩; simp [errataZeroG_def]
  have hR : realizabilitySubspace errataZeroG = ⊥ :=
    eq_bot_iff.mpr ((realizabilitySubspace_le_trackabilitySubspace errataZeroG).trans hT.le)
  refine ⟨hR, hT, hR.trans hT.symm, ?_⟩
  rw [errataZeroG_def, Matrix.rank_zero]; decide

/-- The zero gain `errataZeroK` satisfies the reduced spectral-radius gain condition for
`errataZeroDecomp`. -/
theorem hasReducedGainCondition_errataZeroDecomp :
    HasReducedGainCondition errataZeroDecomp errataZeroK := by
  rw [hasReducedGainCondition_iff]
  have h0 : (1 - errataZeroDecomp.F₁ᵀ * errataZeroG * errataZeroK * errataZeroDecomp.H₁).map
      Complex.ofRealHom = 0 := Subsingleton.elim _ _
  rw [h0, spectrum.spectralRadius_zero]; exact zero_lt_one

/-- For `errataZeroG` at the trackable reference `0`, the learned input set equals `Set.univ`. -/
theorem learnedInputSet_errataZeroDecomp_eq_univ :
    learnedInputSet errataZeroDecomp errataZeroK 0 = Set.univ := by
  have h0 : IsTrackable errataZeroG 0 := isTrackable_iff.mpr ⟨0, mulVec_zero errataZeroG⟩
  rw [learnedInputSet_eq_solutionSet h0 hasReducedGainCondition_errataZeroDecomp]
  ext u; simp [errataZeroG_def]

/-- Counterexample at `G = 0`: `HasReducedGainCondition`, `trackabilitySubspace =
realizabilitySubspace`, and `IsTrackable` hold at `Y_d = 0`, yet `learnedInputSet` is `Set.univ`
rather than the singleton `{(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ 0)}`. -/
theorem learnedInputSet_errataZeroDecomp_counterexample :
    HasReducedGainCondition errataZeroDecomp errataZeroK ∧
      trackabilitySubspace errataZeroG = realizabilitySubspace errataZeroG ∧
      IsTrackable errataZeroG 0 ∧
      learnedInputSet errataZeroDecomp errataZeroK 0 ≠
        {(errataZeroGᵀ * errataZeroG)⁻¹ *ᵥ (errataZeroGᵀ *ᵥ 0)} := by
  refine ⟨hasReducedGainCondition_errataZeroDecomp,
    realizabilitySubspace_eq_trackabilitySubspace_errataZeroG_and_rank_ne.2.2.1.symm,
    isTrackable_iff.mpr ⟨0, mulVec_zero errataZeroG⟩, ?_⟩
  rw [learnedInputSet_errataZeroDecomp_eq_univ, mulVec_zero, mulVec_zero]
  intro heq
  have hmem : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ ({0} : Set (Fin 2 → ℝ)) := heq ▸ Set.mem_univ _
  have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (Set.mem_singleton_iff.mp hmem) 0
  exact one_ne_zero h10

/-! ### Rank-2 `5 × 3` transfer matrix and deadbeat iteration-index counterexamples -/

/-- Explicit `5 × 3` transfer matrix of rank `2` with columns `[1, 0, 0, 2, 2]ᵀ`,
`[0, 3, 4, 0, 0]ᵀ`, and `[1, -3, -4, 2, 2]ᵀ`. -/
def errataEx1G : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 3, -3], ![0, 4, -4], ![2, 0, 2], ![2, 0, 2]]

/-- Unapplied definitional unfolding of `errataEx1G`. -/
theorem errataEx1G_def :
    errataEx1G = Matrix.of ![![1, 0, 1], ![0, 3, -3], ![0, 4, -4], ![2, 0, 2], ![2, 0, 2]] := by
  rfl

private def errataEx1H₁ : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 3], ![0, 4], ![2, 0], ![2, 0]]

private def errataEx1H₂ : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![-4, 0, 0], ![0, 0, -4], ![0, 0, 3], ![1, 1, 0], ![1, -1, 0]]

private noncomputable def errataEx1F₁ : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1 / 9, 0], ![0, 3 / 25], ![0, 4 / 25], ![2 / 9, 0], ![2 / 9, 0]]

private noncomputable def errataEx1F₂ : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![-2 / 9, 0, 0], ![0, 0, -4 / 25], ![0, 0, 3 / 25],
    ![1 / 18, 1 / 2, 0], ![1 / 18, -1 / 2, 0]]

private lemma errataEx1F₁_transpose_mul_H₁ : errataEx1F₁ᵀ * errataEx1H₁ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [errataEx1F₁, errataEx1H₁] <;> norm_num

private lemma errataEx1G_eq_H₁_mul :
    errataEx1G = errataEx1H₁ * Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [errataEx1G, errataEx1H₁]

private lemma errataEx1H₁_eq_G_mul :
    errataEx1H₁ = errataEx1G * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [errataEx1G, errataEx1H₁]

private lemma errataEx1_range_H₁ :
    LinearMap.range errataEx1H₁.mulVecLin = LinearMap.range errataEx1G.mulVecLin := by
  ext y; rw [LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] *ᵥ c, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] *ᵥ u, ?_⟩⟩
  · rw [mulVecLin_apply, mulVec_mulVec, ← errataEx1H₁_eq_G_mul, ← mulVecLin_apply, hc]
  · rw [mulVecLin_apply, mulVec_mulVec, ← errataEx1G_eq_H₁_mul, ← mulVecLin_apply, hu]

private lemma errataEx1G_rank : errataEx1G.rank = 2 := by
  have hinj : Function.Injective errataEx1H₁.mulVec := fun x y hxy ↦ by
    have h1 : (errataEx1F₁ᵀ * errataEx1H₁) *ᵥ x = (errataEx1F₁ᵀ * errataEx1H₁) *ᵥ y := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
    simpa [errataEx1F₁_transpose_mul_H₁] using h1
  have hH₁_rank : errataEx1H₁.rank = 2 := by
    simpa using (rank_eq_card_iff_mulVec_injective errataEx1H₁).2 hinj
  rw [Matrix.rank, ← errataEx1_range_H₁, ← Matrix.rank, hH₁_rank]

/-- Explicit rational orthogonal column-space decomposition of `errataEx1G` of rank `2`. -/
noncomputable def errataEx1Decomp : ColumnSpaceDecomp errataEx1G 2 where
  rank_eq := errataEx1G_rank
  H₁ := errataEx1H₁; H₂ := errataEx1H₂; F₁ := errataEx1F₁; F₂ := errataEx1F₂
  range_H₁ := errataEx1_range_H₁
  F₁_transpose_mul_H₁ := errataEx1F₁_transpose_mul_H₁
  F₁_transpose_mul_H₂ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [errataEx1F₁, errataEx1H₂] <;> norm_num
  F₂_transpose_mul_H₁ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [errataEx1F₂, errataEx1H₁] <;> norm_num
  F₂_transpose_mul_H₂ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [errataEx1F₂, errataEx1H₂] <;> norm_num
  H₁_F₁_add_H₂_F₂ := by
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [errataEx1H₁, errataEx1H₂, errataEx1F₁, errataEx1F₂] <;> norm_num

/-- Explicit rational matrix components `(H₁, H₂, F₁, F₂)` of `errataEx1Decomp`. -/
theorem errataEx1Decomp_components :
    errataEx1Decomp.H₁ = Matrix.of ![![1, 0], ![0, 3], ![0, 4], ![2, 0], ![2, 0]] ∧
      errataEx1Decomp.H₂ =
        Matrix.of ![![-4, 0, 0], ![0, 0, -4], ![0, 0, 3], ![1, 1, 0], ![1, -1, 0]] ∧
      errataEx1Decomp.F₁ =
        Matrix.of ![![1 / 9, 0], ![0, 3 / 25], ![0, 4 / 25], ![2 / 9, 0], ![2 / 9, 0]] ∧
      errataEx1Decomp.F₂ =
        Matrix.of ![![-2 / 9, 0, 0], ![0, 0, -4 / 25], ![0, 0, 3 / 25],
          ![1 / 18, 1 / 2, 0], ![1 / 18, -1 / 2, 0]] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Orthogonality relation `errataEx1Decomp.H₁ᵀ * errataEx1Decomp.H₂ = 0`. -/
theorem errataEx1Decomp_H₁_transpose_mul_H₂ :
    errataEx1Decomp.H₁ᵀ * errataEx1Decomp.H₂ = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [errataEx1Decomp, errataEx1H₁, errataEx1H₂] <;> norm_num

/-- Reduced `3 × 2` deadbeat gain yielding the nilpotent closed-loop matrix
`Matrix.of ![![0, 1], ![0, 0]]`. -/
noncomputable def errataEx1Khat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![2 / 3, -1 / 3], ![1 / 3, 1 / 3], ![1 / 3, -2 / 3]]

/-- Unapplied definitional unfolding of `errataEx1Khat`. -/
theorem errataEx1Khat_def :
    errataEx1Khat = Matrix.of ![![2 / 3, -1 / 3], ![1 / 3, 1 / 3], ![1 / 3, -2 / 3]] := by rfl

/-- Full `3 × 5` deadbeat feedback gain `errataEx1Khat * errataEx1Decomp.F₁ᵀ`. -/
noncomputable def errataEx1K : Matrix (Fin 3) (Fin 5) ℝ := errataEx1Khat * errataEx1Decomp.F₁ᵀ

/-- Unapplied definitional unfolding of `errataEx1K`. -/
theorem errataEx1K_def : errataEx1K = errataEx1Khat * errataEx1Decomp.F₁ᵀ := by rfl

/-- Reduced `3 × 2` gain yielding the non-nilpotent closed-loop matrix
`Matrix.of ![![0, 0], ![0, 1 / 2]]`. -/
noncomputable def errataEx1AltKhat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![2 / 3, 1 / 6], ![1 / 3, 1 / 3], ![1 / 3, -1 / 6]]

/-- Unapplied definitional unfolding of `errataEx1AltKhat`. -/
theorem errataEx1AltKhat_def :
    errataEx1AltKhat = Matrix.of ![![2 / 3, 1 / 6], ![1 / 3, 1 / 3], ![1 / 3, -1 / 6]] := by rfl

/-- Full `3 × 5` feedback gain `errataEx1AltKhat * errataEx1Decomp.F₁ᵀ`. -/
noncomputable def errataEx1AltK : Matrix (Fin 3) (Fin 5) ℝ :=
  errataEx1AltKhat * errataEx1Decomp.F₁ᵀ

/-- Unapplied definitional unfolding of `errataEx1AltK`. -/
theorem errataEx1AltK_def : errataEx1AltK = errataEx1AltKhat * errataEx1Decomp.F₁ᵀ := by rfl

/-- Trackable desired output vector `[1, 3, 4, 2, 2]ᵀ` for `errataEx1G`. -/
def errataEx1Yd1 : Fin 5 → ℝ := ![1, 3, 4, 2, 2]

/-- Unapplied definitional unfolding of `errataEx1Yd1`. -/
theorem errataEx1Yd1_def : errataEx1Yd1 = ![1, 3, 4, 2, 2] := by rfl

/-- Initial input `[2, 1, 0]ᵀ` aligned with the kernel of `Matrix.of ![![0, 1], ![0, 0]]`. -/
def errataEx1TrackableU0 : Fin 3 → ℝ := ![2, 1, 0]

/-- Unapplied definitional unfolding of `errataEx1TrackableU0`. -/
theorem errataEx1TrackableU0_def : errataEx1TrackableU0 = ![2, 1, 0] := by rfl

/-- Untrackable desired output vector `[1, 2, 1, 1, 2]ᵀ` for `errataEx1G`. -/
def errataEx1Yd2 : Fin 5 → ℝ := ![1, 2, 1, 1, 2]

/-- Unapplied definitional unfolding of `errataEx1Yd2`. -/
theorem errataEx1Yd2_def : errataEx1Yd2 = ![1, 2, 1, 1, 2] := by rfl

/-- Non-least-squares initial input `[2, 2 / 5, 0]ᵀ` for `errataEx1Yd2`. -/
noncomputable def errataEx1UntrackableU0 : Fin 3 → ℝ := ![2, 2 / 5, 0]

/-- Unapplied definitional unfolding of `errataEx1UntrackableU0`. -/
theorem errataEx1UntrackableU0_def : errataEx1UntrackableU0 = ![2, 2 / 5, 0] := by rfl

private lemma errataEx1_F₁_transpose_mul_G :
    errataEx1Decomp.F₁ᵀ * errataEx1G = Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]] := by
  change errataEx1F₁ᵀ * errataEx1G = Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, -1]]
  rw [errataEx1G_eq_H₁_mul, ← Matrix.mul_assoc, errataEx1F₁_transpose_mul_H₁, Matrix.one_mul]

/-- Closed-loop subsystem matrix `1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat` equals the
strictly upper-triangular Jordan block `Matrix.of ![![0, 1], ![0, 0]]`. -/
theorem one_sub_errataEx1Khat_eq :
    1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat =
      Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
  rw [errataEx1_F₁_transpose_mul_G]
  ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [errataEx1Khat] <;> norm_num

/-- Closed-loop reduced matrix `1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K *
errataEx1Decomp.H₁` equals `Matrix.of ![![0, 1], ![0, 0]]`. -/
theorem one_sub_errataEx1K_eq :
    1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁ =
      Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
  have hmul : errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁ =
      errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat := by
    calc errataEx1Decomp.F₁ᵀ * errataEx1G * (errataEx1Khat * errataEx1Decomp.F₁ᵀ) *
          errataEx1Decomp.H₁
        = errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat *
            (errataEx1Decomp.F₁ᵀ * errataEx1Decomp.H₁) := by simp only [Matrix.mul_assoc]
      _ = errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat := by
          rw [errataEx1Decomp.F₁_transpose_mul_H₁, Matrix.mul_one]
  rw [hmul, one_sub_errataEx1Khat_eq]

private lemma jordanTwo_sq : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) ^ 2 = 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma jordanTwo_nilpotency_index (ν : ℕ) :
    ((Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) ^ (ν - 1) ≠ 0 ∧
      (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) ^ ν = 0) ↔ ν = 2 := by
  refine ⟨fun ⟨hne, hzero⟩ ↦ ?_, fun hν ↦ ?_⟩
  · rcases ν with _ | _ | _ | m
    · have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_fun hzero 0) 0
      exact absurd h10 one_ne_zero
    · have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_fun hzero 0) 1
      exact absurd h10 one_ne_zero
    · rfl
    · refine absurd ?_ hne
      have hm : m + 1 + 1 + 1 - 1 = m + 2 := by omega
      rw [hm, pow_add, jordanTwo_sq, mul_zero]
  · subst hν
    refine ⟨fun h ↦ ?_, jordanTwo_sq⟩
    have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_fun h 0) 1
    exact one_ne_zero h10

private lemma errataEx1G_mulVec_sol : errataEx1G *ᵥ ![(1 : ℝ), 1, 0] = errataEx1Yd1 := by
  ext i; rw [mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [errataEx1G, errataEx1Yd1]

private lemma isTrackable_errataEx1Yd1 : IsTrackable errataEx1G errataEx1Yd1 :=
  isTrackable_iff.mpr ⟨![1, 1, 0], errataEx1G_mulVec_sol⟩

private lemma errataEx1_trackable_init_proj_diff :
    errataEx1Decomp.F₁ᵀ *ᵥ (errataEx1G *ᵥ errataEx1TrackableU0) -
      errataEx1Decomp.F₁ᵀ *ᵥ errataEx1Yd1 = ![(1 : ℝ), 0] := by
  rw [← errataEx1G_mulVec_sol, mulVec_mulVec, mulVec_mulVec, errataEx1_F₁_transpose_mul_G]
  ext i
  rw [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_three, mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [errataEx1TrackableU0]; norm_num

/-- Trackable early-termination counterexample: `errataEx1K` has reduced spectral radius `0` and
unique nilpotency index `ν₁ = 2`, `errataEx1TrackableU0` is not a solution at `k = 0`, yet for all
`k ≥ 1` (in particular at `k = 1 = ν₁ - 1`) both the iterate input and output equal
`learnedInputLimit` and `errataEx1Yd1`. -/
theorem errataEx1_trackable_early_termination :
    IsTrackable errataEx1G errataEx1Yd1 ∧
      errataEx1TrackableU0 ∉ solutionSet errataEx1G errataEx1Yd1 ∧
      spectralRadius ℂ
        ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁).map
          Complex.ofRealHom) = 0 ∧
      (∀ ν : ℕ,
        ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁) ^ (ν - 1) ≠ 0 ∧
          (1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁) ^ ν = 0) ↔
          ν = 2) ∧
      (ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 1 =
          learnedInputLimit errataEx1Decomp errataEx1K errataEx1Yd1 errataEx1TrackableU0 ∧
        ilcOutput errataEx1G
          (ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 1) =
          errataEx1Yd1) ∧
      (∀ k ≥ 1,
        ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 k =
          learnedInputLimit errataEx1Decomp errataEx1K errataEx1Yd1 errataEx1TrackableU0 ∧
        ilcOutput errataEx1G
          (ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 k) =
          errataEx1Yd1) := by
  have hY := isTrackable_errataEx1Yd1
  have hnotSol : errataEx1TrackableU0 ∉ solutionSet errataEx1G errataEx1Yd1 := by
    rw [mem_solutionSet_iff]; intro hsol
    have h0 := congr_fun hsol 0
    rw [mulVec, dotProduct, Fin.sum_univ_three] at h0
    simp [errataEx1G, errataEx1TrackableU0, errataEx1Yd1] at h0
  have hsr : spectralRadius ℂ
      ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁).map
        Complex.ofRealHom) = 0 := by
    rw [one_sub_errataEx1K_eq]
    exact (isNilpotent_iff_spectralRadius_eq_zero _).mp ⟨2, jordanTwo_sq⟩
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ (G := errataEx1G)
    (d := errataEx1Decomp) (K := errataEx1K)
    (hasReducedGainCondition_iff.mpr (by rw [hsr]; exact zero_lt_one))
  have hk_ge : ∀ k ≥ 1,
      ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 k =
        learnedInputLimit errataEx1Decomp errataEx1K errataEx1Yd1 errataEx1TrackableU0 ∧
      ilcOutput errataEx1G
        (ilcInput errataEx1G errataEx1K errataEx1Yd1 errataEx1TrackableU0 k) =
        errataEx1Yd1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hkill1 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) *ᵥ ![(1 : ℝ), 0] = 0 := by
      ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp
    have hkill :
        (1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1K * errataEx1Decomp.H₁) ^ (1 + m) *ᵥ
          (errataEx1Decomp.F₁ᵀ *ᵥ (errataEx1G *ᵥ errataEx1TrackableU0) -
            errataEx1Decomp.F₁ᵀ *ᵥ errataEx1Yd1) = 0 := by
      rw [one_sub_errataEx1K_eq, errataEx1_trackable_init_proj_diff, Nat.add_comm 1 m, pow_add,
        pow_one, ← mulVec_mulVec, hkill1, mulVec_zero]
    exact ⟨sub_eq_zero.mp (by rw [ilcInput_sub_learnedInputLimit_eq hY hM errataEx1TrackableU0
      (1 + m), hkill, mulVec_zero]),
      sub_eq_zero.mp (by rw [ilcOutput_ilcInput_sub_eq_H₁_mul_pow errataEx1K hY
        errataEx1TrackableU0 (1 + m), hkill, mulVec_zero])⟩
  exact ⟨hY, hnotSol, hsr,
    fun ν ↦ by rw [one_sub_errataEx1K_eq]; exact jordanTwo_nilpotency_index ν,
    hk_ge 1 le_rfl, hk_ge⟩

private lemma one_sub_errataEx1AltK_eq :
    1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltK * errataEx1Decomp.H₁ =
      Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]] := by
  have hmul : errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltK * errataEx1Decomp.H₁ =
      errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltKhat := by
    calc errataEx1Decomp.F₁ᵀ * errataEx1G * (errataEx1AltKhat * errataEx1Decomp.F₁ᵀ) *
          errataEx1Decomp.H₁
        = errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltKhat *
            (errataEx1Decomp.F₁ᵀ * errataEx1Decomp.H₁) := by simp only [Matrix.mul_assoc]
      _ = errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltKhat := by
          rw [errataEx1Decomp.F₁_transpose_mul_H₁, Matrix.mul_one]
  rw [hmul, errataEx1_F₁_transpose_mul_G]
  ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [errataEx1AltKhat] <;> norm_num

private lemma diagZeroHalf_pow_succ (k : ℕ) :
    (Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]]) ^ (k + 1) =
      Matrix.of ![![(0 : ℝ), 0], ![0, (1 / 2 : ℝ) ^ (k + 1)]] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pow_succ]

private lemma hasReducedGainCondition_errataEx1AltK :
    HasReducedGainCondition errataEx1Decomp errataEx1AltK := by
  have hss : (Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]]).IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hev : (fun k : ℕ ↦ (Matrix.of ![![(0 : ℝ), 0], ![0, (1 / 2 : ℝ) ^ k]]) i j) =ᶠ[atTop]
        fun k ↦ ((Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]]) ^ k) i j := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm 1 m, diagZeroHalf_pow_succ]
    refine Tendsto.congr' hev ?_
    fin_cases i <;> fin_cases j
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hK : IsKStable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 - Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]]) := by
    simpa [isKStable_iff, sub_sub_cancel] using hss
  rw [hasReducedGainCondition_iff, one_sub_errataEx1AltK_eq]
  simpa [sub_sub_cancel] using isKStable_iff_spectralRadius_lt_one.mp hK

/-- Single-trajectory converse counterexample: under `errataEx1AltK`, the trajectory from
`errataEx1TrackableU0` satisfies the exact finite-step convergence condition with `ν = 1 ≤ 2`,
yet the reduced closed-loop matrix has nonzero spectral radius. -/
theorem errataEx1_single_trajectory_not_nilpotent :
    HasReducedGainCondition errataEx1Decomp errataEx1AltK ∧
      learnedInputLimit errataEx1Decomp errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 ∈
        learnedInputSet errataEx1Decomp errataEx1AltK errataEx1Yd1 ∧
      (∀ k ≤ 1 - 1,
        ilcInput errataEx1G errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 k ≠
          learnedInputLimit errataEx1Decomp errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 ∧
        ilcOutput errataEx1G
          (ilcInput errataEx1G errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 k) ≠
          errataEx1Yd1) ∧
      (∀ k ≥ 1,
        ilcInput errataEx1G errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 k =
          learnedInputLimit errataEx1Decomp errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 ∧
        ilcOutput errataEx1G
          (ilcInput errataEx1G errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 k) =
          errataEx1Yd1) ∧
      spectralRadius ℂ
        ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltK * errataEx1Decomp.H₁).map
          Complex.ofRealHom) ≠ 0 := by
  have hY := isTrackable_errataEx1Yd1
  have hK := hasReducedGainCondition_errataEx1AltK
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK
  have hmem : learnedInputLimit errataEx1Decomp errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 ∈
      learnedInputSet errataEx1Decomp errataEx1AltK errataEx1Yd1 :=
    mem_learnedInputSet_iff.mpr ⟨errataEx1TrackableU0, rfl⟩
  have hsolLim : errataEx1G *ᵥ
      learnedInputLimit errataEx1Decomp errataEx1AltK errataEx1Yd1 errataEx1TrackableU0 =
      errataEx1Yd1 := by
    rw [← mem_solutionSet_iff, ← learnedInputSet_eq_solutionSet hY hK]; exact hmem
  have hY0_ne : errataEx1G *ᵥ errataEx1TrackableU0 ≠ errataEx1Yd1 := by
    intro h0; have hc := congr_fun h0 0
    rw [mulVec, dotProduct, Fin.sum_univ_three] at hc
    simp [errataEx1G, errataEx1TrackableU0, errataEx1Yd1] at hc
  refine ⟨hK, hmem, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    exact ⟨fun hU ↦ hY0_ne (by rw [← hsolLim, ← hU, ilcInput_zero]),
      by simpa [ilcOutput_apply, ilcInput_zero] using hY0_ne⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hkill :
        (1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1AltK * errataEx1Decomp.H₁) ^ (1 + m) *ᵥ
          (errataEx1Decomp.F₁ᵀ *ᵥ (errataEx1G *ᵥ errataEx1TrackableU0) -
            errataEx1Decomp.F₁ᵀ *ᵥ errataEx1Yd1) = 0 := by
      rw [one_sub_errataEx1AltK_eq, Nat.add_comm 1 m, diagZeroHalf_pow_succ,
        errataEx1_trackable_init_proj_diff]
      ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp
    exact ⟨sub_eq_zero.mp (by rw [ilcInput_sub_learnedInputLimit_eq hY hM errataEx1TrackableU0
      (1 + m), hkill, mulVec_zero]),
      sub_eq_zero.mp (by rw [ilcOutput_ilcInput_sub_eq_H₁_mul_pow errataEx1AltK hY
        errataEx1TrackableU0 (1 + m), hkill, mulVec_zero])⟩
  · rw [one_sub_errataEx1AltK_eq]; intro hsr0
    obtain ⟨k, hk⟩ := (isNilpotent_iff_spectralRadius_eq_zero _).mpr hsr0
    rcases k with _ | m
    · have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_fun hk 0) 0
      exact one_ne_zero h10
    · rw [diagZeroHalf_pow_succ] at hk
      have hpow0 : (1 / 2 : ℝ) ^ (m + 1) = 0 := by simpa using congr_fun (congr_fun hk 1) 1
      exact pow_ne_zero (m + 1) (by norm_num) hpow0

private lemma errataEx1_untrackable_init_proj_diff :
    errataEx1Decomp.F₁ᵀ *ᵥ (errataEx1G *ᵥ errataEx1UntrackableU0) -
      errataEx1Decomp.F₁ᵀ *ᵥ errataEx1Yd2 = ![(11 / 9 : ℝ), 0] := by
  rw [mulVec_mulVec, errataEx1_F₁_transpose_mul_G]; ext i
  rw [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_three, mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;>
    simp [errataEx1UntrackableU0, errataEx1Decomp, errataEx1F₁, errataEx1Yd2] <;> norm_num

/-- Untrackable early-termination counterexample: `errataEx1Yd2` is untrackable,
`errataEx1UntrackableU0` is not a least-squares solution at `k = 0`, `1 - F₁ᵀ * G * Khat` has
spectral radius `0` and unique nilpotency index `ν₂ = 2`, yet for all `k ≥ 1` (in particular at
`k = 1 = ν₂ - 1`) both the iterate input and output equal `untrackableInputLimit` and
`(H₁ * F₁ᵀ) *ᵥ Yd2`. -/
theorem errataEx1_untrackable_early_termination :
    ¬ IsTrackable errataEx1G errataEx1Yd2 ∧
      (errataEx1UntrackableU0 ∉ leastSquaresSet errataEx1G errataEx1Yd2 ∧
        ilcOutput errataEx1G errataEx1UntrackableU0 ≠
          (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2) ∧
      spectralRadius ℂ
        ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat).map Complex.ofRealHom) = 0 ∧
      (∀ ν : ℕ,
        ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat) ^ (ν - 1) ≠ 0 ∧
          (1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat) ^ ν = 0) ↔ ν = 2) ∧
      (ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
          errataEx1UntrackableU0 1 =
          untrackableInputLimit errataEx1Decomp errataEx1Khat errataEx1Yd2
            errataEx1UntrackableU0 ∧
        ilcOutput errataEx1G
          (ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
            errataEx1UntrackableU0 1) =
          (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2) ∧
      (∀ k ≥ 1,
        ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
            errataEx1UntrackableU0 k =
          untrackableInputLimit errataEx1Decomp errataEx1Khat errataEx1Yd2
            errataEx1UntrackableU0 ∧
        ilcOutput errataEx1G
            (ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
              errataEx1UntrackableU0 k) =
          (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2) := by
  have hnotY : ¬ IsTrackable errataEx1G errataEx1Yd2 := by
    rw [isTrackable_iff_F₂_transpose_mulVec errataEx1Decomp]; intro h0
    have hc := congr_fun h0 1; rw [mulVec, dotProduct, Fin.sum_univ_five] at hc
    simp [errataEx1Decomp, errataEx1F₂, errataEx1Yd2] at hc; norm_num at hc
  have hsr : spectralRadius ℂ
      ((1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat).map Complex.ofRealHom) = 0 := by
    rw [one_sub_errataEx1Khat_eq]
    exact (isNilpotent_iff_spectralRadius_eq_zero _).mp ⟨2, jordanTwo_sq⟩
  have hKhat : HasSubsystemGainCondition errataEx1Decomp errataEx1Khat :=
    hasSubsystemGainCondition_iff.mpr (by rw [hsr]; exact zero_lt_one)
  have hM := isUnit_F₁_transpose_mul_G_mul_Khat hKhat
  have hY0_ne : ilcOutput errataEx1G errataEx1UntrackableU0 ≠
      (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2 := by
    intro h0
    have hsub : ilcOutput errataEx1G
        (ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
          errataEx1UntrackableU0 0) -
        (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2 = 0 := by
      simpa [ilcInput_zero] using sub_eq_zero.mpr h0
    rw [ilcOutput_ilcInput_mul_F₁_transpose_sub_eq_H₁_mul_pow, pow_zero, one_mulVec,
      errataEx1_untrackable_init_proj_diff] at hsub
    have hinj := errataEx1Decomp.H₁_mulVec_injective (hsub.trans (mulVec_zero _).symm)
    have hc : (11 / 9 : ℝ) = 0 := by simpa using congr_fun hinj 0
    norm_num at hc
  have hnotLS : errataEx1UntrackableU0 ∉ leastSquaresSet errataEx1G errataEx1Yd2 := by
    have heqLS : untrackableLearnedSet errataEx1Decomp errataEx1Khat errataEx1Yd2 =
        leastSquaresSet errataEx1G errataEx1Yd2 := by
      rw [untrackableLearnedSet_eq_leastSquaresSet_iff hKhat errataEx1Yd2,
        errataEx1Decomp_H₁_transpose_mul_H₂, Matrix.zero_mul, zero_mulVec]
    rw [← heqLS, mem_untrackableLearnedSet_iff_mulVec_eq hKhat]
    simpa [ilcOutput_apply] using hY0_ne
  have hk_ge : ∀ k ≥ 1,
      ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
          errataEx1UntrackableU0 k =
        untrackableInputLimit errataEx1Decomp errataEx1Khat errataEx1Yd2
          errataEx1UntrackableU0 ∧
      ilcOutput errataEx1G
          (ilcInput errataEx1G (errataEx1Khat * errataEx1Decomp.F₁ᵀ) errataEx1Yd2
            errataEx1UntrackableU0 k) =
        (errataEx1Decomp.H₁ * errataEx1Decomp.F₁ᵀ) *ᵥ errataEx1Yd2 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hkill1 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) *ᵥ ![(11 / 9 : ℝ), 0] = 0 := by
      ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp
    have hkill :
        (1 - errataEx1Decomp.F₁ᵀ * errataEx1G * errataEx1Khat) ^ (1 + m) *ᵥ
          (errataEx1Decomp.F₁ᵀ *ᵥ (errataEx1G *ᵥ errataEx1UntrackableU0) -
            errataEx1Decomp.F₁ᵀ *ᵥ errataEx1Yd2) = 0 := by
      rw [one_sub_errataEx1Khat_eq, errataEx1_untrackable_init_proj_diff, Nat.add_comm 1 m,
        pow_add, pow_one, ← mulVec_mulVec, hkill1, mulVec_zero]
    exact ⟨sub_eq_zero.mp (by rw [ilcInput_mul_F₁_transpose_sub_untrackableInputLimit_eq hM
      errataEx1Yd2 errataEx1UntrackableU0 (1 + m), hkill, mulVec_zero]),
      sub_eq_zero.mp (by rw [ilcOutput_ilcInput_mul_F₁_transpose_sub_eq_H₁_mul_pow
        errataEx1Decomp errataEx1Khat errataEx1Yd2 errataEx1UntrackableU0 (1 + m), hkill,
        mulVec_zero])⟩
  exact ⟨hnotY, ⟨hnotLS, hY0_ne⟩, hsr,
    fun ν ↦ by rw [one_sub_errataEx1Khat_eq]; exact jordanTwo_nilpotency_index ν,
    hk_ge 1 le_rfl, hk_ge⟩

end Papers.arxiv_2101_04345
