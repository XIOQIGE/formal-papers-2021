module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stage-Structured Marine Metapopulations and Survival-Weighted Reactivity

This module formalizes Section 6 ("Stage structure") of Peter D. Harrington, Mark A. Lewis, and
P. van den Driessche, *A Framework for Studying Transients in Marine Metapopulations*
(`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Block M-matrix and Metzler structure (Eqs. (13)–(14))**:
   entrywise nonnegativity of `stageBirthMatrix`, block characterization of
   `(stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix`, Metzler compatibility of
   `stageMatrix F₁₂ V₁₁ V₂₁ V₂₂`, nonnegativity of `(-V₂₁) * V₁₁⁻¹` and `juvenileSurvivalProb`
   (Eq. (15)), upper bound `juvenileSurvivalProb ≤ 1` under nonnegative juvenile mortality,
   and closed-form unweighted growth rate `stageUnweightedGrowthRate_eq`.
2. **Survival-weighted $\ell_1$ norm and Lemma 6.1 (Section 6.2)**:
   closed-form patch-weighted growth rate `stagePatchWeightedGrowthRate_eq`, survival-weighted norm
   `stageWeightedL1Norm` and its right-hand derivative at $t = 0$, unconditional trajectory
   rescaling $x^*(t) = C x(t)$, similarity conjugation $C A C^{-1} = F^* - V^*$ when $s_i \ne 0$,
   and equality $\tilde{\lambda}_j^* = \tilde{\lambda}_j^p$ (Lemma 6.1).
3. **Generalized reactivity (`gReactivityL1`) equivalence**:
   vanishing juvenile column sums and $\tilde{\lambda}_j^p$ adult column sums of $C A C^{-1}$,
   `BddAbove` of the $g$-reactivity ratio set, exact formula
   `gReactivityL1 (stageMatrix ...) C = max 0 (sup' stagePatchWeightedGrowthRate)`, and positivity
   equivalence `0 < gReactivityL1 ... ↔ 0 < sup' stagePatchWeightedGrowthRate`.

## Formalization Notes

- In Section 6.2 (`gReactivityL1_stageMatrix_eq`), generalized reactivity over all $x_0 \ge 0$ with
  $C x_0 \ne 0$ equals $\max(0, \max_j \tilde{\lambda}_j^p)$ because juvenile columns of
  $C A C^{-1}$ sum to $0$, while reactivity positivity (`0 < gReactivityL1`) still holds iff
  $0 < \max_j \tilde{\lambda}_j^p$.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Matrix NormedSpace Set
open scoped Matrix

/-! ### 1. Section 6.1 — Block M-matrix/Metzler structure and unweighted growth rate -/

section BlockStructure

/-- `stageBirthMatrix F₁₂` is entrywise nonnegative iff `F₁₂` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_stageBirthMatrix_iff {ι : Type*} {F₁₂ : Matrix ι ι ℝ} :
    (stageBirthMatrix F₁₂).IsEntrywiseNonneg ↔ F₁₂.IsEntrywiseNonneg := by
  refine ⟨fun h i j ↦ h (Sum.inl i) (Sum.inr j), ?_⟩
  rintro h (i | i) (j | j) <;> simp [stageBirthMatrix_def, h _ _]

/-- Entrywise nonnegativity of `F₁₂` lifts to `stageBirthMatrix F₁₂`. -/
theorem isEntrywiseNonneg_stageBirthMatrix {ι : Type*} {F₁₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg) : (stageBirthMatrix F₁₂).IsEntrywiseNonneg :=
  isEntrywiseNonneg_stageBirthMatrix_iff.mpr hF

/-- `stageTransferMatrix V₁₁ V₂₁ V₂₂` is a Z-matrix iff `V₁₁` and `V₂₂` are Z-matrices and `-V₂₁`
is entrywise nonnegative. -/
theorem isZMatrix_stageTransferMatrix_iff {ι : Type*} {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} :
    (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsZMatrix ↔
      V₁₁.IsZMatrix ∧ V₂₂.IsZMatrix ∧ (-V₂₁).IsEntrywiseNonneg := by
  refine ⟨fun h ↦ ⟨Matrix.isZMatrix_iff.mpr fun {i j} hij ↦
      h.offDiag_nonpos (fun heq : Sum.inl i = Sum.inl j ↦ hij (Sum.inl.inj heq)),
    Matrix.isZMatrix_iff.mpr fun {i j} hij ↦
      h.offDiag_nonpos (fun heq : Sum.inr i = Sum.inr j ↦ hij (Sum.inr.inj heq)),
    fun i j ↦ ?_⟩, ?_⟩
  · have hle := h.offDiag_nonpos (Sum.inr_ne_inl : (Sum.inr i : ι ⊕ ι) ≠ Sum.inl j)
    simp only [stageTransferMatrix_def, Matrix.fromBlocks_apply₂₁] at hle
    simpa using hle
  · rintro ⟨h₁₁, h₂₂, h₂₁⟩
    refine Matrix.isZMatrix_iff.mpr ?_
    rintro (i | i) (j | j) hij
    · exact h₁₁.offDiag_nonpos fun heq ↦ hij (congrArg Sum.inl heq)
    · simp [stageTransferMatrix_def]
    · have hle := h₂₁ i j
      simp only [Matrix.neg_apply] at hle
      simp only [stageTransferMatrix_def, Matrix.fromBlocks_apply₂₁]
      linarith
    · exact h₂₂.offDiag_nonpos fun heq ↦ hij (congrArg Sum.inr heq)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `stageTransferMatrix V₁₁ V₂₁ V₂₂` is a nonsingular M-matrix iff `V₁₁` and `V₂₂` are nonsingular
M-matrices and `-V₂₁` is entrywise nonnegative. -/
theorem isNonsingularMMatrix_stageTransferMatrix_iff {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} :
    (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix ↔
      V₁₁.IsNonsingularMMatrix ∧ V₂₂.IsNonsingularMMatrix ∧ (-V₂₁).IsEntrywiseNonneg := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isZMatrix_stageTransferMatrix_iff]
  refine ⟨fun ⟨⟨hZ₁₁, hZ₂₂, h₂₁⟩, hP⟩ ↦ ?_, fun ⟨⟨hZ₁₁, hP₁₁⟩, ⟨hZ₂₂, hP₂₂⟩, h₂₁⟩ ↦ ?_⟩
  · have hsub₁ : (stageTransferMatrix V₁₁ V₂₁ V₂₂).submatrix Sum.inl Sum.inl = V₁₁ := by ext; rfl
    have hsub₂ : (stageTransferMatrix V₁₁ V₂₁ V₂₂).submatrix Sum.inr Sum.inr = V₂₂ := by ext; rfl
    exact ⟨⟨hZ₁₁, hsub₁ ▸ hP.submatrix_injective Sum.inl_injective⟩,
      ⟨hZ₂₂, hsub₂ ▸ hP.submatrix_injective Sum.inr_injective⟩, h₂₁⟩
  · refine ⟨⟨hZ₁₁, hZ₂₂, h₂₁⟩, Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_⟩
    let x₁ : ι → ℝ := fun i ↦ x (Sum.inl i)
    let x₂ : ι → ℝ := fun i ↦ x (Sum.inr i)
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun hx₂ ↦ hx <| by
        ext (i | i)
        · exact congrFun hx₁ i
        · exact congrFun hx₂ i
      obtain ⟨i, hi⟩ := hP₂₂.exists_mul_mulVec_pos hx₂
      have hx₁_val : ∀ k, x (Sum.inl k) = 0 := congrFun hx₁
      have hmul : (stageTransferMatrix V₁₁ V₂₁ V₂₂ *ᵥ x) (Sum.inr i) = (V₂₂ *ᵥ x₂) i := by
        simp [stageTransferMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx₁_val, x₂]
      exact ⟨Sum.inr i, hmul ▸ hi⟩
    · obtain ⟨i, hi⟩ := hP₁₁.exists_mul_mulVec_pos hx₁
      have hmul : (stageTransferMatrix V₁₁ V₂₁ V₂₂ *ᵥ x) (Sum.inl i) = (V₁₁ *ᵥ x₁) i := by
        simp [stageTransferMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁]
      exact ⟨Sum.inl i, hmul ▸ hi⟩

/-- Left block projection of `IsNonsingularMMatrix` from `stageTransferMatrix`. -/
theorem isNonsingularMMatrix_of_stageTransferMatrix_left {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) : V₁₁.IsNonsingularMMatrix :=
  (isNonsingularMMatrix_stageTransferMatrix_iff.mp hV).1

/-- Right block projection of `IsNonsingularMMatrix` from `stageTransferMatrix`. -/
theorem isNonsingularMMatrix_of_stageTransferMatrix_right {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) : V₂₂.IsNonsingularMMatrix :=
  (isNonsingularMMatrix_stageTransferMatrix_iff.mp hV).2.1

/-- Nonnegativity of `-V₂₁` from `(stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix`. -/
theorem isEntrywiseNonneg_neg_of_stageTransferMatrix {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) : (-V₂₁).IsEntrywiseNonneg :=
  (isNonsingularMMatrix_stageTransferMatrix_iff.mp hV).2.2

/-- Diagonal-block criterion for `(stageTransferMatrix (diagonal d₁₁) V₂₁ (diagonal d₂₂))`. -/
theorem isNonsingularMMatrix_stageTransferMatrix_diagonal {d₁₁ d₂₂ : ι → ℝ} {V₂₁ : Matrix ι ι ℝ}
    (hd₁₁ : ∀ i, 0 < d₁₁ i) (hV₂₁ : (-V₂₁).IsEntrywiseNonneg) (hd₂₂ : ∀ i, 0 < d₂₂ i) :
    (stageTransferMatrix (Matrix.diagonal d₁₁) V₂₁ (Matrix.diagonal d₂₂)).IsNonsingularMMatrix :=
  isNonsingularMMatrix_stageTransferMatrix_iff.mpr
    ⟨Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
        ⟨Matrix.isZMatrix_diagonal d₁₁, Matrix.isPMatrix_diagonal_iff.mpr hd₁₁⟩,
      Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
        ⟨Matrix.isZMatrix_diagonal d₂₂, Matrix.isPMatrix_diagonal_iff.mpr hd₂₂⟩, hV₂₁⟩

/-- When `F₁₂ ≥ 0` and `stageTransferMatrix` is a nonsingular M-matrix, `stageMatrix` is Metzler. -/
theorem isMetzler_stageMatrix {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) :
    (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler :=
  isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix
    (isEntrywiseNonneg_stageBirthMatrix hF) hV

/-- When `stageTransferMatrix` is a nonsingular M-matrix, `(-V₂₁) * V₁₁⁻¹` is entrywise
nonnegative. -/
theorem isEntrywiseNonneg_juvenileTransitionMatrix {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) :
    ((-V₂₁) * V₁₁⁻¹).IsEntrywiseNonneg :=
  (isEntrywiseNonneg_neg_of_stageTransferMatrix hV).mul
    fun i j ↦ (isNonsingularMMatrix_of_stageTransferMatrix_left hV).inv_nonneg i j

/-- Every juvenile survival probability `juvenileSurvivalProb V₁₁ V₂₁ i` is nonnegative when
`stageTransferMatrix V₁₁ V₂₁ V₂₂` is a nonsingular M-matrix. -/
theorem juvenileSurvivalProb_nonneg {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix) (i : ι) :
    0 ≤ juvenileSurvivalProb V₁₁ V₂₁ i :=
  Finset.sum_nonneg fun k _ ↦ isEntrywiseNonneg_juvenileTransitionMatrix hV k i

/-- Mortality-deficit identity for `1 - juvenileSurvivalProb V₁₁ V₂₁ i` when `V₁₁` is a unit. -/
theorem one_sub_juvenileSurvivalProb_eq {V₁₁ V₂₁ : Matrix ι ι ℝ} (hV₁₁ : IsUnit V₁₁) (i : ι) :
    1 - juvenileSurvivalProb V₁₁ V₂₁ i =
      ∑ l : ι, ((∑ k : ι, V₁₁ k l) + (∑ k : ι, V₂₁ k l)) * V₁₁⁻¹ l i := by
  have hdet : IsUnit V₁₁.det := V₁₁.isUnit_iff_isUnit_det.mp hV₁₁
  have hone : (∑ k : ι, (V₁₁ * V₁₁⁻¹) k i) = 1 := by
    rw [Matrix.mul_nonsing_inv V₁₁ hdet, Finset.sum_eq_single i]
    · exact Matrix.one_apply_eq i
    · intro k _ hki; exact Matrix.one_apply_ne hki
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum₁ : (∑ k : ι, (V₁₁ * V₁₁⁻¹) k i) = ∑ l : ι, (∑ k : ι, V₁₁ k l) * V₁₁⁻¹ l i := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hsum₂ : juvenileSurvivalProb V₁₁ V₂₁ i = -(∑ l : ι, (∑ k : ι, V₂₁ k l) * V₁₁⁻¹ l i) := by
    rw [juvenileSurvivalProb_def]
    simp_rw [Matrix.mul_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← hone, hsum₁, hsum₂, sub_neg_eq_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ (add_mul _ _ _).symm

/-- Upper bound `juvenileSurvivalProb V₁₁ V₂₁ i ≤ 1` under nonnegative juvenile death rates. -/
theorem juvenileSurvivalProb_le_one_of_isNonsingularMMatrix {V₁₁ V₂₁ : Matrix ι ι ℝ}
    (hV₁₁ : V₁₁.IsNonsingularMMatrix)
    (hd : ∀ l : ι, 0 ≤ (∑ k : ι, V₁₁ k l) + (∑ k : ι, V₂₁ k l)) (i : ι) :
    juvenileSurvivalProb V₁₁ V₂₁ i ≤ 1 := by
  have hdiff : 0 ≤ 1 - juvenileSurvivalProb V₁₁ V₂₁ i := by
    rw [one_sub_juvenileSurvivalProb_eq hV₁₁.isUnit i]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd l) (hV₁₁.inv_nonneg l i)
  linarith

/-- Upper bound `juvenileSurvivalProb V₁₁ V₂₁ i ≤ 1` (Eq. (15)) for `stageTransferMatrix`. -/
theorem juvenileSurvivalProb_le_one {V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hd : ∀ l : ι, 0 ≤ (∑ k : ι, V₁₁ k l) + (∑ k : ι, V₂₁ k l)) (i : ι) :
    juvenileSurvivalProb V₁₁ V₂₁ i ≤ 1 :=
  juvenileSurvivalProb_le_one_of_isNonsingularMMatrix
    (isNonsingularMMatrix_of_stageTransferMatrix_left hV) hd i

/-- `stageUnweightedGrowthRate` equals `patchInitialGrowthRate` at `Sum.inr j`. -/
theorem stageUnweightedGrowthRate_eq_patchInitialGrowthRate
    (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stageUnweightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j =
      patchInitialGrowthRate (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Sum.inr j) := by
  rw [patchInitialGrowthRate_def, Fintype.sum_sum_type, stageUnweightedGrowthRate_def]

/-- Closed-form unweighted initial population growth rate $\tilde{\lambda}_j = \sum_i (F_{12})_{ij}
- \sum_i (V_{22})_{ij}$ when starting with one adult on patch `j` (Section 6.1). -/
theorem stageUnweightedGrowthRate_eq (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stageUnweightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j =
      (∑ i : ι, F₁₂ i j) - (∑ i : ι, V₂₂ i j) := by
  rw [stageUnweightedGrowthRate_eq_patchInitialGrowthRate, patchInitialGrowthRate_eq_colSum,
    Fintype.sum_sum_type, stageMatrix_eq_fromBlocks]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

end BlockStructure

/-! ### 2. Section 6.2 — Survival-weighted $\ell_1$ norm and Lemma 6.1 -/

section WeightedNormAndRescaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form survival-weighted initial growth rate
$\tilde{\lambda}_j^p = \sum_i s_i (F_{12})_{ij} - \sum_i (V_{22})_{ij}$ (Section 6.2). -/
theorem stagePatchWeightedGrowthRate_eq (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * F₁₂ i j) - (∑ i : ι, V₂₂ i j) := by
  rw [stagePatchWeightedGrowthRate_def]
  have hinl : ∀ i : ι, deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inl i)) 0 =
        F₁₂ i j := fun i ↦ by
    rw [deriv_metapopSolution_apply_zero, Matrix.mulVec_single_one, stageMatrix_eq_fromBlocks]; rfl
  have hinr : ∀ i : ι, deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inr i)) 0 =
        -V₂₂ i j := fun i ↦ by
    rw [deriv_metapopSolution_apply_zero, Matrix.mulVec_single_one, stageMatrix_eq_fromBlocks]; rfl
  simp [hinl, hinr, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Survival-weighted $\ell_1$ population size $\sum_i s_i |x_{\mathrm{inl}(i)}| +
\sum_i |x_{\mathrm{inr}(i)}|$ on juvenile-adult state space `ι ⊕ ι`. -/
noncomputable def stageWeightedL1Norm (V₁₁ V₂₁ : Matrix ι ι ℝ) (x : ι ⊕ ι → ℝ) : ℝ :=
  (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * |x (Sum.inl i)|) + (∑ i : ι, |x (Sum.inr i)|)

/-- Definitional expansion of `stageWeightedL1Norm`. -/
theorem stageWeightedL1Norm_def (V₁₁ V₂₁ : Matrix ι ι ℝ) (x : ι ⊕ ι → ℝ) :
    stageWeightedL1Norm V₁₁ V₂₁ x =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * |x (Sum.inl i)|) + (∑ i : ι, |x (Sum.inr i)|) :=
  rfl

/-- On coordinatewise nonnegative states, `stageWeightedL1Norm` drops absolute values. -/
theorem stageWeightedL1Norm_of_nonneg (V₁₁ V₂₁ : Matrix ι ι ℝ) {x : ι ⊕ ι → ℝ}
    (hx : ∀ r, 0 ≤ x r) :
    stageWeightedL1Norm V₁₁ V₂₁ x =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x (Sum.inl i)) + (∑ i : ι, x (Sum.inr i)) := by
  rw [stageWeightedL1Norm_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hx (Sum.inl i))]
  · exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx (Sum.inr i))

@[simp]
private lemma stageScalingMatrix_mulVec_inl (V₁₁ V₂₁ : Matrix ι ι ℝ) (x : ι ⊕ ι → ℝ) (i : ι) :
    (stageScalingMatrix V₁₁ V₂₁ *ᵥ x) (Sum.inl i) =
      juvenileSurvivalProb V₁₁ V₂₁ i * x (Sum.inl i) := by
  rw [stageScalingMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Matrix.diagonal_apply_ne _ hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
private lemma stageScalingMatrix_mulVec_inr (V₁₁ V₂₁ : Matrix ι ι ℝ) (x : ι ⊕ ι → ℝ) (i : ι) :
    (stageScalingMatrix V₁₁ V₂₁ *ᵥ x) (Sum.inr i) = x (Sum.inr i) := by
  rw [stageScalingMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Matrix.one_apply_ne hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When `0 ≤ s_i`, `stageWeightedL1Norm` agrees with `l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x)`. -/
theorem stageWeightedL1Norm_eq_l1Norm_stageScalingMatrix {V₁₁ V₂₁ : Matrix ι ι ℝ}
    (hs : ∀ i, 0 ≤ juvenileSurvivalProb V₁₁ V₂₁ i) (x : ι ⊕ ι → ℝ) :
    stageWeightedL1Norm V₁₁ V₂₁ x = l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x) := by
  rw [l1Norm_eq_sum_abs, Fintype.sum_sum_type, stageWeightedL1Norm_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stageScalingMatrix_mulVec_inl, abs_mul, abs_of_nonneg (hs i)]
  · simp_rw [stageScalingMatrix_mulVec_inr]

omit [Fintype ι] in
private lemma single_inr_nonneg (j : ι) (r : ι ⊕ ι) :
    0 ≤ (Pi.single (Sum.inr j) (1 : ℝ) : ι ⊕ ι → ℝ) r := by
  by_cases hr : r = Sum.inr j
  · subst hr; simp
  · simp [Pi.single_eq_of_ne hr]

/-- For a Metzler `stageMatrix`, `HasDerivWithinAt` of `stageWeightedL1Norm` along the adult-seeded
trajectory at `t = 0` on `[0, ∞)` equals `stagePatchWeightedGrowthRate`. -/
theorem hasDerivWithinAt_stageWeightedL1Norm_metapopSolution_zero
    {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} (hA : (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler) (j : ι) :
    HasDerivWithinAt (fun t : ℝ ↦ stageWeightedL1Norm V₁₁ V₂₁
        (metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t))
      (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂)
          (Pi.single (Sum.inr j) 1) t (Sum.inl i)) +
        (∑ i : ι, metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂)
          (Pi.single (Sum.inr j) 1) t (Sum.inr i)))
      (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j) 0 := by
    rw [stagePatchWeightedGrowthRate_def]
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add (HasDerivAt.fun_sum fun i _ ↦ ?_)
    · exact ((hasDerivAt_metapopSolution_apply _ _ 0
        (Sum.inl i)).differentiableAt.hasDerivAt).const_mul (juvenileSurvivalProb V₁₁ V₂₁ i)
    · exact (hasDerivAt_metapopSolution_apply _ _ 0 (Sum.inr i)).differentiableAt.hasDerivAt
  refine hlin.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
  · exact stageWeightedL1Norm_of_nonneg V₁₁ V₂₁
      (metapopSolution_nonneg_of_isMetzler hA ht (single_inr_nonneg j))
  · rw [metapopSolution_zero]
    exact stageWeightedL1Norm_of_nonneg V₁₁ V₂₁ (single_inr_nonneg j)

/-- Right-hand derivative of `stageWeightedL1Norm` at `t = 0` on `Set.Ici 0` for a Metzler
`stageMatrix`. -/
theorem derivWithin_stageWeightedL1Norm_metapopSolution_zero
    {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} (hA : (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler) (j : ι) :
    derivWithin (fun t : ℝ ↦ stageWeightedL1Norm V₁₁ V₂₁
        (metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t))
      (Set.Ici 0) 0 = stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j :=
  (hasDerivWithinAt_stageWeightedL1Norm_metapopSolution_zero hA j).derivWithin
    (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0))

/-- Right-hand derivative of `l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x(t))` at `t = 0` on
`Set.Ici 0` when `stageMatrix` is Metzler and `0 ≤ s_i`. -/
theorem derivWithin_l1Norm_stageScalingMatrix_metapopSolution_zero
    {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ} (hA : (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler)
    (hs : ∀ i, 0 ≤ juvenileSurvivalProb V₁₁ V₂₁ i) (j : ι) :
    derivWithin (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t))
      (Set.Ici 0) 0 = stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j := by
  simp_rw [← stageWeightedL1Norm_eq_l1Norm_stageScalingMatrix hs]
  exact derivWithin_stageWeightedL1Norm_metapopSolution_zero hA j

/-- `stageScalingMatrix` fixes adult unit basis vectors `Pi.single (Sum.inr j) 1`. -/
theorem stageScalingMatrix_mulVec_single_inr (V₁₁ V₂₁ : Matrix ι ι ℝ) (j : ι) :
    stageScalingMatrix V₁₁ V₂₁ *ᵥ Pi.single (Sum.inr j) (1 : ℝ) = Pi.single (Sum.inr j) 1 := by
  ext (i | i)
  · rw [stageScalingMatrix_mulVec_inl]; simp
  · rw [stageScalingMatrix_mulVec_inr]

/-- **Lemma 6.1 (trajectory rescaling, initial condition)**: $x^*(0) = C x(0) = e_{\mathrm{inr}(j)}$
without requiring $s_i \ne 0$. -/
theorem stageScalingMatrix_metapopSolution_zero_single_inr
    (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) 0 =
      Pi.single (Sum.inr j) 1 := by
  rw [metapopSolution_zero, stageScalingMatrix_mulVec_single_inr]

/-- **Lemma 6.1 (trajectory rescaling, initial growth rate)**: unconditionally (without
$s_i \ne 0$), the coordinate-derivative sum of $x^*(t) = C x(t)$ at $t = 0$ equals
`stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j`. -/
theorem sum_deriv_stageScalingMatrix_metapopSolution_zero
    (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    (∑ i : ι, deriv (fun t : ℝ ↦ (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t) (Sum.inl i)) 0) +
      (∑ i : ι, deriv (fun t : ℝ ↦ (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t) (Sum.inr i)) 0) =
      stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j := by
  rw [stagePatchWeightedGrowthRate_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [stageScalingMatrix_mulVec_inl]
    exact deriv_const_mul (juvenileSurvivalProb V₁₁ V₂₁ i)
      (hasDerivAt_metapopSolution_apply _ _ 0 (Sum.inl i)).differentiableAt
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [stageScalingMatrix_mulVec_inr]

private noncomputable def stageScalingInvBlocks (V₁₁ V₂₁ : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹) 0 0 1

private lemma stageScalingMatrix_mul_invBlocks {V₁₁ V₂₁ : Matrix ι ι ℝ}
    (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) :
    stageScalingMatrix V₁₁ V₂₁ * stageScalingInvBlocks V₁₁ V₂₁ = 1 := by
  rw [stageScalingMatrix_def, stageScalingInvBlocks, Matrix.fromBlocks_multiply]
  have hd : Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) *
      Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℝ) with i
    exact mul_inv_cancel₀ (hs i)
  simp [hd]

private lemma invBlocks_mul_stageScalingMatrix {V₁₁ V₂₁ : Matrix ι ι ℝ}
    (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) :
    stageScalingInvBlocks V₁₁ V₂₁ * stageScalingMatrix V₁₁ V₂₁ = 1 := by
  rw [stageScalingMatrix_def, stageScalingInvBlocks, Matrix.fromBlocks_multiply]
  have hd : Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹) *
      Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℝ) with i
    exact inv_mul_cancel₀ (hs i)
  simp [hd]

/-- Explicit block diagonal inverse of `stageScalingMatrix V₁₁ V₂₁` when $s_i \ne 0$ for all $i$. -/
theorem stageScalingMatrix_inv {V₁₁ V₂₁ : Matrix ι ι ℝ}
    (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) :
    (stageScalingMatrix V₁₁ V₂₁)⁻¹ =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹) 0 0 1 :=
  Matrix.inv_eq_right_inv (stageScalingMatrix_mul_invBlocks hs)

/-- **Lemma 6.1 (general matrix conjugation)**: when $s_i \ne 0$ for all $i$, conjugating
`stageMatrix F₁₂ V₁₁ V₂₁ V₂₂` by `stageScalingMatrix V₁₁ V₂₁` yields
`stageMatrix (S * F₁₂) (S * V₁₁ * S⁻¹) (V₂₁ * S⁻¹) V₂₂`. -/
theorem stageScalingMatrix_mul_stageMatrix_mul_inv (F₁₂ : Matrix ι ι ℝ)
    {V₁₁ V₂₁ : Matrix ι ι ℝ} (V₂₂ : Matrix ι ι ℝ)
    (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) :
    stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ * (stageScalingMatrix V₁₁ V₂₁)⁻¹ =
      stageMatrix (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) * F₁₂)
        (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) * V₁₁ *
          Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹))
        (V₂₁ * Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹)) V₂₂ := by
  rw [stageScalingMatrix_inv hs, stageScalingMatrix_def, stageMatrix_eq_fromBlocks,
    stageMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- **Lemma 6.1 (diagonal-$V_{11}$ matrix rescaling, lines 800–818)**: when $V_{11}$ is diagonal
and $s_i \ne 0$ for all $i$, `C * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ * C⁻¹` equals
`stageMatrix (S * F₁₂) V₁₁ (V₂₁ * S⁻¹) V₂₂`. -/
theorem stageScalingMatrix_mul_stageMatrix_mul_inv_of_diagonal (F₁₂ : Matrix ι ι ℝ)
    {V₁₁ V₂₁ : Matrix ι ι ℝ} (V₂₂ : Matrix ι ι ℝ) {d₁₁ : ι → ℝ}
    (hV₁₁ : V₁₁ = Matrix.diagonal d₁₁) (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) :
    stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ * (stageScalingMatrix V₁₁ V₂₁)⁻¹ =
      stageMatrix (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) * F₁₂) V₁₁
        (V₂₁ * Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹)) V₂₂ := by
  rw [stageScalingMatrix_mul_stageMatrix_mul_inv F₁₂ V₂₂ hs]
  have hcomm : Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) * V₁₁ *
      Matrix.diagonal (fun i ↦ (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹) = V₁₁ := by
    subst hV₁₁
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact (mul_right_comm (juvenileSurvivalProb (Matrix.diagonal d₁₁) V₂₁ i) (d₁₁ i) _).trans
      (by rw [mul_inv_cancel₀ (hs i), one_mul])
  rw [hcomm]

/-- **Lemma 6.1 (conjugated ODE trajectory)**: when $s_i \ne 0$ for all $i$, $x^*(t) = C x(t)$
equals `metapopSolution (C * A * C⁻¹) (C *ᵥ x₀) t` for all $t \in \mathbb{R}$. -/
theorem stageScalingMatrix_mulVec_metapopSolution (F₁₂ : Matrix ι ι ℝ)
    {V₁₁ V₂₁ : Matrix ι ι ℝ} (V₂₂ : Matrix ι ι ℝ)
    (hs : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0) (x₀ : ι ⊕ ι → ℝ) (t : ℝ) :
    stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t =
      metapopSolution (stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *
        (stageScalingMatrix V₁₁ V₂₁)⁻¹) (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) t := by
  let u : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ˣ :=
    ⟨stageScalingMatrix V₁₁ V₂₁, stageScalingInvBlocks V₁₁ V₂₁,
      stageScalingMatrix_mul_invBlocks hs, invBlocks_mul_stageScalingMatrix hs⟩
  have hCinv : (stageScalingMatrix V₁₁ V₂₁)⁻¹ = stageScalingInvBlocks V₁₁ V₂₁ :=
    stageScalingMatrix_inv hs
  have hexp : NormedSpace.exp (t • (stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *
      (stageScalingMatrix V₁₁ V₂₁)⁻¹)) =
      stageScalingMatrix V₁₁ V₂₁ * NormedSpace.exp (t • stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) *
        stageScalingInvBlocks V₁₁ V₂₁ := by
    rw [hCinv, ← Matrix.smul_mul, ← Matrix.mul_smul]
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_units_conj u (t • stageMatrix F₁₂ V₁₁ V₂₁ V₂₂)
  rw [metapopSolution_def, metapopSolution_def, hexp]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, invBlocks_mul_stageScalingMatrix hs,
    Matrix.mul_one]

/-- **Lemma 6.1 (growth-rate equality $\tilde{\lambda}_j^* = \tilde{\lambda}_j^p$)**: the
unweighted initial growth rate of `(S * F₁₂, V₁₁', V₂₁', V₂₂)` equals
`stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j`. -/
theorem stageUnweightedGrowthRate_rescaled (F₁₂ V₁₁ V₂₁ V₁₁' V₂₁' V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stageUnweightedGrowthRate (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁) * F₁₂)
        V₁₁' V₂₁' V₂₂ j =
      stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j := by
  rw [stageUnweightedGrowthRate_eq, stagePatchWeightedGrowthRate_eq]
  simp [Matrix.diagonal_mul]

end WeightedNormAndRescaling

/-! ### 3. Section 6.2 — Generalized reactivity (`gReactivityL1`) characterization -/

section GeneralizedReactivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every juvenile column sum of $A^* = C A C^{-1}$ vanishes identically when $s_k \ne 0$. -/
theorem colSum_stageScalingMatrix_conj_inl (F₁₂ : Matrix ι ι ℝ)
    {V₁₁ V₂₁ : Matrix ι ι ℝ} (V₂₂ : Matrix ι ι ℝ)
    (hs : ∀ k, juvenileSurvivalProb V₁₁ V₂₁ k ≠ 0) (i : ι) :
    ∑ r : ι ⊕ ι, (stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *
      (stageScalingMatrix V₁₁ V₂₁)⁻¹) r (Sum.inl i) = 0 := by
  have hdet : IsUnit V₁₁.det := by
    rw [isUnit_iff_ne_zero]
    intro hzero
    have hinv0 : V₁₁⁻¹ = 0 := by simp [Matrix.inv_def, hzero]
    exact hs i (by simp [juvenileSurvivalProb_def, hinv0])
  have hkey : (∑ k : ι, juvenileSurvivalProb V₁₁ V₂₁ k * V₁₁ k i) = ∑ k : ι, -V₂₁ k i := by
    have hmul : ((-V₂₁) * V₁₁⁻¹) * V₁₁ = -V₂₁ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V₁₁ hdet, Matrix.mul_one]
    calc ∑ k : ι, juvenileSurvivalProb V₁₁ V₂₁ k * V₁₁ k i
      _ = ∑ m : ι, ∑ k : ι, ((-V₂₁) * V₁₁⁻¹) m k * V₁₁ k i := by
          simp_rw [juvenileSurvivalProb_def, Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ m : ι, (((-V₂₁) * V₁₁⁻¹) * V₁₁) m i := rfl
      _ = ∑ m : ι, -V₂₁ m i := by rw [hmul]; rfl
  rw [stageScalingMatrix_mul_stageMatrix_mul_inv F₁₂ V₂₂ hs, stageMatrix_eq_fromBlocks,
    Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h₁ : (∑ k : ι, -(juvenileSurvivalProb V₁₁ V₂₁ k * V₁₁ k i *
      (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹)) =
      -(∑ k : ι, juvenileSurvivalProb V₁₁ V₂₁ k * V₁₁ k i) *
        (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹ := by
    rw [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul]
  have h₂ : (∑ k : ι, -(V₂₁ k i * (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹)) =
      (∑ k : ι, -V₂₁ k i) * (juvenileSurvivalProb V₁₁ V₂₁ i)⁻¹ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (neg_mul _ _).symm
  rw [h₁, h₂, hkey]; ring

/-- Every adult column sum of $A^* = C A C^{-1}$ equals `stagePatchWeightedGrowthRate` when
$s_k \ne 0$. -/
theorem colSum_stageScalingMatrix_conj_inr (F₁₂ : Matrix ι ι ℝ)
    {V₁₁ V₂₁ : Matrix ι ι ℝ} (V₂₂ : Matrix ι ι ℝ)
    (hs : ∀ k, juvenileSurvivalProb V₁₁ V₂₁ k ≠ 0) (j : ι) :
    ∑ r : ι ⊕ ι, (stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *
      (stageScalingMatrix V₁₁ V₂₁)⁻¹) r (Sum.inr j) =
      stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j := by
  rw [stageScalingMatrix_mul_stageMatrix_mul_inv F₁₂ V₂₂ hs, stageMatrix_eq_fromBlocks,
    Fintype.sum_sum_type, stagePatchWeightedGrowthRate_eq]
  simp [Matrix.diagonal_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma gReactivityL1_ratio_stageMatrix {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i)
    {x₀ : ι ⊕ ι → ℝ} (hx₀ : ∀ r, 0 ≤ x₀ r) :
    derivWithin (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t)) (Set.Ici 0) 0 /
      l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) =
      (∑ j : ι, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j * x₀ (Sum.inr j)) /
        ((∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x₀ (Sum.inl i)) +
          (∑ j : ι, x₀ (Sum.inr j))) := by
  have hA : (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler := isMetzler_stageMatrix hF hV
  have hs_nn : ∀ i, 0 ≤ juvenileSurvivalProb V₁₁ V₂₁ i := fun i ↦ (hs i).le
  have hs_ne : ∀ i, juvenileSurvivalProb V₁₁ V₂₁ i ≠ 0 := fun i ↦ (hs i).ne'
  have hC_nn : (stageScalingMatrix V₁₁ V₂₁).IsEntrywiseNonneg := by
    rintro (i | i) (j | j)
    · by_cases hij : i = j <;> simp [stageScalingMatrix_def, hij, hs_nn]
    · simp [stageScalingMatrix_def]
    · simp [stageScalingMatrix_def]
    · by_cases hij : i = j <;> simp [stageScalingMatrix_def, hij]
  have hderiv_at : HasDerivAt (fun t : ℝ ↦ ∑ r : ι ⊕ ι,
      (stageScalingMatrix V₁₁ V₂₁ *ᵥ metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t) r)
      (∑ r : ι ⊕ ι, (stageScalingMatrix V₁₁ V₂₁ *ᵥ (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *ᵥ x₀)) r) 0 := by
    simpa [metapopSolution_zero, Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦
          (hasDerivAt_metapopSolution_apply (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ 0 q).const_mul
            (stageScalingMatrix V₁₁ V₂₁ r q)
  have hwithin : HasDerivWithinAt (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t))
      (∑ r : ι ⊕ ι, (stageScalingMatrix V₁₁ V₂₁ *ᵥ (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *ᵥ x₀)) r)
      (Set.Ici 0) 0 := by
    refine hderiv_at.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · exact l1Norm_of_nonneg (hC_nn.mulVec_nonneg (metapopSolution_nonneg_of_isMetzler hA ht hx₀))
    · simpa [metapopSolution_zero] using l1Norm_of_nonneg (hC_nn.mulVec_nonneg hx₀)
  have hnum : (∑ r : ι ⊕ ι, (stageScalingMatrix V₁₁ V₂₁ *ᵥ (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *ᵥ x₀)) r) =
      ∑ j : ι, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j * x₀ (Sum.inr j) := by
    let Astar := stageScalingMatrix V₁₁ V₂₁ * stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *
      (stageScalingMatrix V₁₁ V₂₁)⁻¹
    have hx₀_inv : (stageScalingMatrix V₁₁ V₂₁)⁻¹ *ᵥ (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) = x₀ := by
      rw [Matrix.mulVec_mulVec, stageScalingMatrix_inv hs_ne, ← stageScalingInvBlocks,
        invBlocks_mul_stageScalingMatrix hs_ne, Matrix.one_mulVec]
    have hconj : stageScalingMatrix V₁₁ V₂₁ *ᵥ (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ *ᵥ x₀) =
        Astar *ᵥ (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) := by
      conv_lhs => rw [← hx₀_inv]
      simp only [Astar, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hconj]
    calc ∑ r : ι ⊕ ι, (Astar *ᵥ (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀)) r
      _ = ∑ q : ι ⊕ ι, (∑ r : ι ⊕ ι, Astar r q) * (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) q := by
          change ∑ r : ι ⊕ ι, ∑ q : ι ⊕ ι, Astar r q * (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) q = _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (∑ i : ι, (∑ r : ι ⊕ ι, Astar r (Sum.inl i)) *
              (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) (Sum.inl i)) +
            (∑ j : ι, (∑ r : ι ⊕ ι, Astar r (Sum.inr j)) *
              (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) (Sum.inr j)) := Fintype.sum_sum_type _
      _ = ∑ j : ι, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j * x₀ (Sum.inr j) := by
          simp only [Astar, colSum_stageScalingMatrix_conj_inl F₁₂ V₂₂ hs_ne,
            colSum_stageScalingMatrix_conj_inr F₁₂ V₂₂ hs_ne, stageScalingMatrix_mulVec_inr,
            zero_mul, Finset.sum_const_zero, zero_add]
  have hden : l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x₀ (Sum.inl i)) + (∑ j : ι, x₀ (Sum.inr j)) := by
    rw [← stageWeightedL1Norm_eq_l1Norm_stageScalingMatrix hs_nn,
      stageWeightedL1Norm_of_nonneg V₁₁ V₂₁ hx₀]
  rw [hwithin.derivWithin (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)), hnum, hden]

private lemma gReactivityL1_ratio_le_of_upper {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i) {U : ℝ} (hU₀ : 0 ≤ U)
    (hU : ∀ j, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j ≤ U)
    {x₀ : ι ⊕ ι → ℝ} (hx₀ : ∀ q, 0 ≤ x₀ q) (hCx₀ : stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀ ≠ 0) :
    derivWithin (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t)) (Set.Ici 0) 0 /
      l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) ≤ U := by
  have hpos : 0 < l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) := l1Norm_pos_iff.mpr hCx₀
  have hden : l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x₀ (Sum.inl i)) + (∑ j : ι, x₀ (Sum.inr j)) := by
    rw [← stageWeightedL1Norm_eq_l1Norm_stageScalingMatrix (fun i ↦ (hs i).le),
      stageWeightedL1Norm_of_nonneg V₁₁ V₂₁ hx₀]
  rw [gReactivityL1_ratio_stageMatrix hF hV hs hx₀, ← hden, div_le_iff₀ hpos, hden]
  have hjuv_nn : 0 ≤ ∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x₀ (Sum.inl i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i).le (hx₀ (Sum.inl i))
  calc ∑ j : ι, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j * x₀ (Sum.inr j)
    _ ≤ ∑ j : ι, U * x₀ (Sum.inr j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hU j) (hx₀ (Sum.inr j))
    _ = U * (∑ j : ι, x₀ (Sum.inr j)) := (Finset.mul_sum _ _ _).symm
    _ ≤ U * ((∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * x₀ (Sum.inl i)) +
          (∑ j : ι, x₀ (Sum.inr j))) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hjuv_nn) hU₀

/-- The `gReactivityL1` ratio set for `stageMatrix` and `stageScalingMatrix` is bounded above. -/
theorem bddAbove_gReactivityL1_stageMatrix_set {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i) :
    BddAbove {r : ℝ | ∃ x₀ : ι ⊕ ι → ℝ, (∀ q, 0 ≤ x₀ q) ∧
      stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀ ≠ 0 ∧
      derivWithin (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t)) (Set.Ici 0) 0 /
          l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) = r} := by
  refine ⟨∑ k : ι, |stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ k|, ?_⟩
  rintro r ⟨x₀, hx₀, hCx₀, rfl⟩
  exact gReactivityL1_ratio_le_of_upper hF hV hs (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun j ↦ (le_abs_self _).trans <|
      Finset.single_le_sum (f := fun k : ι ↦ |stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) hx₀ hCx₀

/-- **Generalized reactivity of stage-structured metapopulations (Section 6.2, line 822)**: on a
nonempty patch set with `F₁₂ ≥ 0`, `stageTransferMatrix` a nonsingular M-matrix, and `s_i > 0`,
`gReactivityL1` equals $\max(0, \max_j \tilde{\lambda}_j^p)$. -/
theorem gReactivityL1_stageMatrix_eq [Nonempty ι] {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i) :
    gReactivityL1 (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (stageScalingMatrix V₁₁ V₂₁) =
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂)
  change gReactivityL1 (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (stageScalingMatrix V₁₁ V₂₁) = max 0 M
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsingle_inl_nn : ∀ q : ι ⊕ ι, 0 ≤ (Pi.single (Sum.inl i₀) (1 : ℝ) : ι ⊕ ι → ℝ) q := by
    intro q; by_cases hq : q = Sum.inl i₀
    · subst hq; simp
    · simp [Pi.single_eq_of_ne hq]
  have hsingle_inl_ne : stageScalingMatrix V₁₁ V₂₁ *ᵥ Pi.single (Sum.inl i₀) (1 : ℝ) ≠ 0 := by
    intro h0; have hval := congrFun h0 (Sum.inl i₀); simp [(hs i₀).ne'] at hval
  have hzero_mem : (0 : ℝ) ∈ {r : ℝ | ∃ x₀ : ι ⊕ ι → ℝ, (∀ q, 0 ≤ x₀ q) ∧
      stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀ ≠ 0 ∧
      derivWithin (fun t : ℝ ↦ l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ
        metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) x₀ t)) (Set.Ici 0) 0 /
          l1Norm (stageScalingMatrix V₁₁ V₂₁ *ᵥ x₀) = r} := by
    refine ⟨Pi.single (Sum.inl i₀) 1, hsingle_inl_nn, hsingle_inl_ne, ?_⟩
    rw [gReactivityL1_ratio_stageMatrix hF hV hs hsingle_inl_nn]; simp
  rw [gReactivityL1_def]
  refine le_antisymm (csSup_le ⟨0, hzero_mem⟩ ?_) (max_le ?_ ?_)
  · rintro r ⟨x₀, hx₀, hCx₀, rfl⟩
    exact gReactivityL1_ratio_le_of_upper hF hV hs (le_max_left 0 M)
      (fun j ↦ (Finset.le_sup' (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂)
        (Finset.mem_univ j)).trans (le_max_right 0 M)) hx₀ hCx₀
  · exact le_csSup (bddAbove_gReactivityL1_stageMatrix_set hF hV hs) hzero_mem
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj_ne : stageScalingMatrix V₁₁ V₂₁ *ᵥ Pi.single (Sum.inr j) (1 : ℝ) ≠ 0 := by
      rw [stageScalingMatrix_mulVec_single_inr]
      intro h0; have hval := congrFun h0 (Sum.inr j); simp at hval
    refine le_csSup (bddAbove_gReactivityL1_stageMatrix_set hF hV hs)
      ⟨Pi.single (Sum.inr j) 1, single_inr_nonneg j, hj_ne, ?_⟩
    rw [gReactivityL1_ratio_stageMatrix hF hV hs (single_inr_nonneg j)]
    have hnum_j : (∑ k : ι, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ k *
        (Pi.single (Sum.inr j) (1 : ℝ) : ι ⊕ ι → ℝ) (Sum.inr k)) =
        stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (fun h ↦ hkj (Sum.inr.inj h))]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    have hden_j : (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i *
          (Pi.single (Sum.inr j) (1 : ℝ) : ι ⊕ ι → ℝ) (Sum.inl i)) +
        (∑ k : ι, (Pi.single (Sum.inr j) (1 : ℝ) : ι ⊕ ι → ℝ) (Sum.inr k)) = 1 := by
      rw [show (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i *
          (Pi.single (Sum.inr j) (1 : ℝ) : ι ⊕ ι → ℝ) (Sum.inl i)) = 0 by simp, zero_add,
        Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (fun h ↦ hkj (Sum.inr.inj h))]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    rw [hnum_j, hden_j, div_one]

/-- When $\max_j \tilde{\lambda}_j^p \ge 0$, `gReactivityL1` equals $\max_j \tilde{\lambda}_j^p$. -/
theorem gReactivityL1_stageMatrix_eq_of_nonneg [Nonempty ι] {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i)
    (hmax : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂)) :
    gReactivityL1 (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (stageScalingMatrix V₁₁ V₂₁) =
      Finset.univ.sup' Finset.univ_nonempty (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂) := by
  rw [gReactivityL1_stageMatrix_eq hF hV hs, max_eq_right hmax]

/-- **Positivity characterization of generalized reactivity (Section 6.2, line 822)**:
`0 < gReactivityL1 ... ↔ 0 < sup' stagePatchWeightedGrowthRate`. -/
theorem gReactivityL1_stageMatrix_pos_iff [Nonempty ι] {F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ}
    (hF : F₁₂.IsEntrywiseNonneg)
    (hV : (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix)
    (hs : ∀ i, 0 < juvenileSurvivalProb V₁₁ V₂₁ i) :
    0 < gReactivityL1 (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (stageScalingMatrix V₁₁ V₂₁) ↔
      0 < Finset.univ.sup' Finset.univ_nonempty
        (stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂) := by
  rw [gReactivityL1_stageMatrix_eq hF hV hs, lt_max_iff]; simp

/-- Diagonal-block specialization of `gReactivityL1_stageMatrix_eq` for system (12)–(13). -/
theorem gReactivityL1_stageMatrix_diagonal_eq [Nonempty ι] {F₁₂ V₂₁ : Matrix ι ι ℝ}
    {d₁₁ d₂₂ : ι → ℝ} (hF : F₁₂.IsEntrywiseNonneg) (hV₂₁ : (-V₂₁).IsEntrywiseNonneg)
    (hd₁₁ : ∀ i, 0 < d₁₁ i) (hd₂₂ : ∀ i, 0 < d₂₂ i)
    (hs : ∀ i, 0 < juvenileSurvivalProb (Matrix.diagonal d₁₁) V₂₁ i) :
    gReactivityL1 (stageMatrix F₁₂ (Matrix.diagonal d₁₁) V₂₁ (Matrix.diagonal d₂₂))
        (stageScalingMatrix (Matrix.diagonal d₁₁) V₂₁) =
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (stagePatchWeightedGrowthRate F₁₂ (Matrix.diagonal d₁₁) V₂₁ (Matrix.diagonal d₂₂))) :=
  gReactivityL1_stageMatrix_eq hF (isNonsingularMMatrix_stageTransferMatrix_diagonal hd₁₁ hV₂₁ hd₂₂)
    hs

/-- Diagonal-block specialization of `gReactivityL1_stageMatrix_pos_iff` for system (12)–(13). -/
theorem gReactivityL1_stageMatrix_diagonal_pos_iff [Nonempty ι] {F₁₂ V₂₁ : Matrix ι ι ℝ}
    {d₁₁ d₂₂ : ι → ℝ} (hF : F₁₂.IsEntrywiseNonneg) (hV₂₁ : (-V₂₁).IsEntrywiseNonneg)
    (hd₁₁ : ∀ i, 0 < d₁₁ i) (hd₂₂ : ∀ i, 0 < d₂₂ i)
    (hs : ∀ i, 0 < juvenileSurvivalProb (Matrix.diagonal d₁₁) V₂₁ i) :
    0 < gReactivityL1 (stageMatrix F₁₂ (Matrix.diagonal d₁₁) V₂₁ (Matrix.diagonal d₂₂))
        (stageScalingMatrix (Matrix.diagonal d₁₁) V₂₁) ↔
      0 < Finset.univ.sup' Finset.univ_nonempty
        (stagePatchWeightedGrowthRate F₁₂ (Matrix.diagonal d₁₁) V₂₁ (Matrix.diagonal d₂₂)) :=
  gReactivityL1_stageMatrix_pos_iff hF
    (isNonsingularMMatrix_stageTransferMatrix_diagonal hd₁₁ hV₂₁ hd₂₂) hs

end GeneralizedReactivity

end Papers.arxiv_2103_09747
