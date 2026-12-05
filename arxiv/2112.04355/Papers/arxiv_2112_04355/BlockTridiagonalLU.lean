module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Claudia Soares, Pedro
   Lourenço, Rodrigo Ventura, "COSMIC: fast closed-form identification from large-scale data for
   LTV systems", arXiv:2112.04355 (v1), https://arxiv.org/abs/2112.04355. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04355.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# COSMIC Block-Tridiagonal LU Factorization and Closed-Form Solver

This module formalizes the stepwise objective decomposition, stepwise normal-equation gradient
block-Laplacian structure, auxiliary block-tridiagonal system representation, forward/backward
block $LU$ solver, unconditional leading-pivot positive definiteness, and global optimality for
the COSMIC closed-form linear time-variant (LTV) system identification algorithm in Lean with
standard axioms.

## Main declarations

- **Stepwise objective decomposition and gradients**:
  `costFidelity`, `costSmoothness`, `costFidelity_add_costSmoothness_eq_costWithSum`,
  `costSmoothness_mono_lam`, `costWithSum_mono_lam`, `costSmoothness_eq_zero_iff`,
  `stepGradFidelity`, `gradSmoothness`, `unstackBlocks_costGrad`,
  `costGrad_eq_zero_iff_forall_step`, `unstackBlocks_diff_regWeight_diff_mul_zero`,
  `unstackBlocks_diff_regWeight_diff_mul_interior`,
  `unstackBlocks_diff_regWeight_diff_mul_last`.
- **Auxiliary blocks and bridge to `Matrix.blockTridiag`**:
  `cosmicDiagBlock`, `cosmicDiagBlock_zero`, `cosmicDiagBlock_last`, `cosmicDiagBlock_interior`,
  `cosmicOffDiagBlock`, `posDef_cosmicDiagBlock`, `cosmicBlockEquiv`,
  `systemMat_submatrix_cosmicBlockEquiv`, `reindex_systemMat_eq_blockTridiag`.
- **COSMIC block $LU$ factorization, pivot positivity, and global optimality**:
  `cosmicLambda`, `cosmicOmega`, `cosmicOmega_eq_smul_inv`, `cosmicLambda_eq_blockTridiagSchur`,
  `cosmicY`, `cosmicY_eq_blockTridiagForward`, `cosmicBlock`, `cosmicBlock_eq_blockTridiagBackward`,
  `cosmicAlg`, `cosmicAlg_eq_blockTridiagSolve`, `cosmicLowerMat`, `cosmicUpperMat`,
  `posSemidef_cosmicLambda_sub_smul_one_and_posDef`, `cosmicLowerMat_mul_cosmicUpperMat`,
  `det_systemMat_eq_prod_cosmicLambda`, `isUnit_systemMat_iff_forall_isUnit_cosmicLambda`,
  `posDef_systemMat_iff_forall_posDef_cosmicLambda`, `isUnit_systemMat_iff_posDef_systemMat`,
  `cosmicLowerMat_mul_stackBlocks_cosmicY`, `cosmicUpperMat_mul_cosmicAlg`,
  `cosmicLowerMat_mul_cosmicUpperMat_mul_cosmicAlg`, `systemMat_mul_cosmicAlg`,
  `costGrad_cosmicAlg_eq_zero`, `cosmicAlg_eq_inv_systemMat_mul_stackedRHS`,
  `isMinOn_costWithSum_univ_iff_eq_cosmicAlg`.

## Source correspondence

In `autosam.tex`:
- Remark 1 (lines 259–261) and  (lines 508–514): `costFidelity`,
  `costSmoothness`, `costFidelity_add_costSmoothness_eq_costWithSum`, `costSmoothness_mono_lam`,
  `costWithSum_mono_lam`, `costSmoothness_eq_zero_iff`.
- , , ,
  (lines 516–546): `stepGradFidelity`, `gradSmoothness`, `unstackBlocks_costGrad`,
  `costGrad_eq_zero_iff_forall_step`, `unstackBlocks_diff_regWeight_diff_mul_zero`,
  `unstackBlocks_diff_regWeight_diff_mul_interior`, `unstackBlocks_diff_regWeight_diff_mul_last`.
-  (lines 548–558): `cosmicDiagBlock`, `cosmicDiagBlock_zero`,
  `cosmicDiagBlock_last`, `cosmicDiagBlock_interior`, `cosmicOffDiagBlock`,
  `posDef_cosmicDiagBlock`, `reindex_systemMat_eq_blockTridiag`.
- Forward/backward passes, , , ,
  ,  (lines 559–726): `cosmicLambda`, `cosmicOmega`,
  `cosmicY`, `cosmicBlock`, `cosmicAlg`, `cosmicLowerMat`, `cosmicUpperMat`,
  `posSemidef_cosmicLambda_sub_smul_one_and_posDef`, `cosmicLowerMat_mul_cosmicUpperMat`,
  `systemMat_mul_cosmicAlg`, `costGrad_cosmicAlg_eq_zero`,
  `cosmicAlg_eq_inv_systemMat_mul_stackedRHS`, `isMinOn_costWithSum_univ_iff_eq_cosmicAlg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix PaperLib
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2112_04355

/-! ### 1. Stepwise Objective Decomposition and Stepwise Gradients -/

section StepwiseObjectiveAndGradient

variable {N L p q : ℕ}

/-- Unstacking distributes over matrix addition. -/
@[simp, grind =]
lemma unstackBlocks_add {α β : Type*} (A B : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    unstackBlocks (A + B) k = unstackBlocks A k + unstackBlocks B k := rfl

/-- Unstacking distributes over matrix subtraction. -/
@[simp, grind =]
lemma unstackBlocks_sub {α β : Type*} (A B : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    unstackBlocks (A - B) k = unstackBlocks A k - unstackBlocks B k := rfl

/-- Unstacking commutes with matrix negation. -/
@[simp, grind =]
lemma unstackBlocks_neg {α β : Type*} (A : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    unstackBlocks (-A) k = -unstackBlocks A k := rfl

/-- Unstacking commutes with scalar multiplication. -/
@[simp, grind =]
lemma unstackBlocks_smul {α β : Type*} (c : ℝ) (A : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    unstackBlocks (c • A) k = c • unstackBlocks A k := rfl

private lemma unstackBlocks_eq_zero_iff {α β : Type*} (A : Matrix (Fin N × α) β ℝ) :
    A = 0 ↔ ∀ k : Fin N, unstackBlocks A k = 0 := by
  refine ⟨fun h k ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  ext ⟨k, i⟩ j; simpa using congr_fun (congr_fun (h k) i) j

private lemma unstackBlocks_transpose_blockDataMat_mul {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (M : Matrix (Fin N × Fin L) β ℝ) (k : Fin N) :
    unstackBlocks ((blockDataMat D)ᵀ * M) k = (D k)ᵀ * unstackBlocks M k := by
  ext z j; rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [blockDataMat_apply, Matrix.mul_apply]
  · intro k' _ hk'; simp [blockDataMat_apply, hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Data-fidelity objective `h(C) = (1 / 2) ∑ k, ‖D(k) C(k) - X'(k)ᵀ‖_F^2`. -/
def costFidelity (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N, ‖D k * unstackBlocks C k - (Xnext k)ᵀ‖ ^ 2

/-- Definitional unfolding of `costFidelity`. -/
theorem costFidelity_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costFidelity D Xnext C =
      (1 / 2 : ℝ) * ∑ k : Fin N, ‖D k * unstackBlocks C k - (Xnext k)ᵀ‖ ^ 2 := rfl

/-- Temporal smoothness objective `g(C) = (1 / 2) ∑ r, ‖√(λ_r) (C(r + 1) - C(r))‖_F^2`. -/
def costSmoothness (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin (N - 1),
    ‖Real.sqrt (lam r) •
      (unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩)‖ ^ 2

/-- Definitional unfolding of `costSmoothness`. -/
theorem costSmoothness_def (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costSmoothness lam C = (1 / 2 : ℝ) * ∑ r : Fin (N - 1),
      ‖Real.sqrt (lam r) •
        (unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩)‖ ^ 2 := rfl

/-- Stepwise decomposition equating `costFidelity + costSmoothness` with `costWithSum`. -/
theorem costFidelity_add_costSmoothness_eq_costWithSum
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costFidelity D Xnext C + costSmoothness lam C =
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam C := by
  rw [costFidelity_def, costSmoothness_def, costWithSum_def,
    frobenius_norm_sq_eq_sum_unstackBlocks (blockDataMat D * C - stackedNextState Xnext)]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unstackBlocks_sub, unstackBlocks_blockDataMat_mul, stackedNextState_eq_stackBlocks,
    unstackBlocks_stackBlocks]

private lemma norm_sqrt_smul_sq {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    ‖Real.sqrt c • M‖ ^ 2 = c * ‖M‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc]

/-- Increasing nonnegative regularization weights `λ_r` monotonically increases the temporal
smoothness penalty `costSmoothness`. -/
theorem costSmoothness_mono_lam {lam₁ lam₂ : Fin (N - 1) → ℝ}
    (hnn : ∀ r : Fin (N - 1), 0 ≤ lam₁ r) (hle : ∀ r : Fin (N - 1), lam₁ r ≤ lam₂ r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costSmoothness lam₁ C ≤ costSmoothness lam₂ C := by
  rw [costSmoothness_def, costSmoothness_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by norm_num)
  rw [norm_sqrt_smul_sq (hnn r), norm_sqrt_smul_sq (le_trans (hnn r) (hle r))]
  exact mul_le_mul_of_nonneg_right (hle r) (sq_nonneg _)

/-- Increasing nonnegative regularization weights `λ_r` monotonically increases the total
regularized least-squares objective `costWithSum`. -/
theorem costWithSum_mono_lam (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam₁ lam₂ : Fin (N - 1) → ℝ}
    (hnn : ∀ r : Fin (N - 1), 0 ≤ lam₁ r) (hle : ∀ r : Fin (N - 1), lam₁ r ≤ lam₂ r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costWithSum V X' lam₁ C ≤ costWithSum V X' lam₂ C := by
  change _ + costSmoothness lam₁ C ≤ _ + costSmoothness lam₂ C
  linarith [costSmoothness_mono_lam hnn hle C]

/-- For strictly positive regularization weights `λ_r > 0`, the smoothness penalty vanishes if and
only if the parameter blocks `C(k)` are constant across consecutive steps. -/
theorem costSmoothness_eq_zero_iff {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costSmoothness lam C = 0 ↔
      ∀ r : Fin (N - 1), unstackBlocks C ⟨r.1 + 1, by omega⟩ = unstackBlocks C ⟨r.1, by omega⟩ := by
  rw [costSmoothness_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ by simp [h r]⟩
  have hr := h r (Finset.mem_univ r)
  rw [sq_eq_zero_iff, norm_eq_zero, smul_eq_zero] at hr
  exact sub_eq_zero.mp (hr.resolve_left (Real.sqrt_pos.mpr (hlam r)).ne')

/-- Stepwise data-fidelity gradient block `∇_k h(C) = D(k)ᵀ (D(k) C(k) - X'(k)ᵀ)`. -/
def stepGradFidelity (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (k : Fin N) : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  (D k)ᵀ * (D k * unstackBlocks C k - (Xnext k)ᵀ)

/-- Definitional unfolding of `stepGradFidelity`. -/
theorem stepGradFidelity_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (k : Fin N) :
    stepGradFidelity D Xnext C k = (D k)ᵀ * (D k * unstackBlocks C k - (Xnext k)ᵀ) := rfl

/-- Stacked temporal-smoothness gradient `∇ g(C) = Fᵀ Υ F C`. -/
def gradSmoothness (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
  (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C

/-- Definitional unfolding of `gradSmoothness`. -/
theorem gradSmoothness_def (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    gradSmoothness lam C = (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C := rfl

/-- Stepwise gradient decomposition at time step `k`. -/
theorem unstackBlocks_costGrad (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (k : Fin N) :
    unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) k =
      stepGradFidelity D Xnext C k + unstackBlocks (gradSmoothness lam C) k := by
  rw [costGrad_def, unstackBlocks_add, unstackBlocks_transpose_blockDataMat_mul, unstackBlocks_sub,
    unstackBlocks_blockDataMat_mul, stackedNextState_eq_stackBlocks, unstackBlocks_stackBlocks,
    stepGradFidelity_def, gradSmoothness_def]

/-- First-order stationarity `∇ f(C) = 0` holds iff the stepwise equation holds for all `k`. -/
theorem costGrad_eq_zero_iff_forall_step (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costGrad (blockDataMat D) (stackedNextState Xnext) lam C = 0 ↔
      ∀ k : Fin N, (D k)ᵀ * (D k * unstackBlocks C k - (Xnext k)ᵀ) +
        unstackBlocks ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C) k = 0 := by
  rw [unstackBlocks_eq_zero_iff]; refine forall_congr' fun k ↦ ?_
  rw [unstackBlocks_costGrad, stepGradFidelity_def, gradSmoothness_def]

private lemma diff_regWeight_diff_apply (lam : Fin (N - 1) → ℝ)
    (k₁ k₂ : Fin N) (z₁ z₂ : Fin p ⊕ Fin q) :
    ((diffMat N p q)ᵀ * regWeightMat (p := p) (q := q) lam * diffMat N p q) (k₁, z₁) (k₂, z₂) =
      if z₁ = z₂ then
        if k₁ = k₂ then
          (if hk1 : 0 < k₁.1 then lam ⟨k₁.1 - 1, by omega⟩ else 0) +
            (if hk2 : k₁.1 + 1 < N then lam ⟨k₁.1, by omega⟩ else 0)
        else if hsub : k₂.1 + 1 = k₁.1 then -lam ⟨k₂.1, by have := k₁.isLt; omega⟩
        else if hsup : k₁.1 + 1 = k₂.1 then -lam ⟨k₁.1, by have := k₂.isLt; omega⟩
        else 0
      else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hmul : ∀ r : Fin (N - 1), ∀ z : Fin p ⊕ Fin q,
      (regWeightMat (p := p) (q := q) lam * diffMat N p q) (r, z) (k₂, z₂) =
        lam r * diffMat N p q (r, z) (k₂, z₂) := fun r z ↦ by
    rw [regWeightMat_def, Matrix.diagonal_mul]
  simp_rw [hmul, Matrix.transpose_apply, diffMat_apply]
  have hsum_z : ∀ r : Fin (N - 1),
      (∑ z : Fin p ⊕ Fin q,
        (if z = z₁ then if k₁.1 = r.1 then (-1 : ℝ) else if k₁.1 = r.1 + 1 then 1 else 0 else 0) *
          (lam r * (if z = z₂ then
            if k₂.1 = r.1 then (-1 : ℝ) else if k₂.1 = r.1 + 1 then 1 else 0 else 0))) =
      if z₁ = z₂ then
        lam r * (if k₁.1 = r.1 then (-1 : ℝ) else if k₁.1 = r.1 + 1 then 1 else 0) *
          (if k₂.1 = r.1 then (-1 : ℝ) else if k₂.1 = r.1 + 1 then 1 else 0)
      else 0 := fun r ↦ by
    rw [Finset.sum_eq_single z₁]
    · simp only [↓reduceIte]; split_ifs <;> ring
    · intro z _ hz; simp [hz]
    · intro hz; exact absurd (Finset.mem_univ z₁) hz
  simp_rw [hsum_z]
  by_cases hz : z₁ = z₂
  · simp only [hz, ↓reduceIte]
    have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]
      have hterm : ∀ r : Fin (N - 1),
          lam r * (if k₁.1 = r.1 then (-1 : ℝ) else if k₁.1 = r.1 + 1 then 1 else 0) *
            (if k₁.1 = r.1 then (-1 : ℝ) else if k₁.1 = r.1 + 1 then 1 else 0) =
          (if k₁.1 = r.1 + 1 then lam r else 0) + (if k₁.1 = r.1 then lam r else 0) := fun r ↦ by
        split_ifs <;> first | omega | ring
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      · by_cases hk1 : 0 < k₁.1
        · simp only [hk1, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k₁.1 - 1, by omega⟩]
          · dsimp only; split_ifs <;> first | rfl | omega
          · intro r _ hr; have : r.1 ≠ k₁.1 - 1 := fun h ↦ hr (Fin.ext h)
            split_ifs <;> first | omega | rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hk1, ↓reduceDIte]
          exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | rfl
      · by_cases hk2 : k₁.1 + 1 < N
        · simp only [hk2, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k₁.1, by omega⟩]
          · dsimp only; split_ifs <;> first | rfl | omega
          · intro r _ hr; have : r.1 ≠ k₁.1 := fun h ↦ hr (Fin.ext h)
            split_ifs <;> first | omega | rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hk2, ↓reduceDIte]
          exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | rfl
    · simp only [hk, ↓reduceIte]
      by_cases hsub : k₂.1 + 1 = k₁.1
      · simp only [hsub, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k₂.1, by omega⟩]
        · dsimp only; split_ifs <;> first | omega | ring
        · intro r _ hr; have : r.1 ≠ k₂.1 := fun h ↦ hr (Fin.ext h)
          split_ifs <;> first | omega | ring
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hsub, ↓reduceDIte]
        by_cases hsup : k₁.1 + 1 = k₂.1
        · simp only [hsup, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k₁.1, by omega⟩]
          · dsimp only; split_ifs <;> first | omega | ring
          · intro r _ hr; have : r.1 ≠ k₁.1 := fun h ↦ hr (Fin.ext h)
            split_ifs <;> first | omega | ring
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hsup, ↓reduceDIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have : k₁.1 ≠ k₂.1 := fun h ↦ hk (Fin.ext h)
          split_ifs <;> first | omega | ring
  · simp [hz]

private lemma unstackBlocks_diff_regWeight_diff_mul_apply {β : Type*} (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (k : Fin N) (z : Fin p ⊕ Fin q) (j : β) :
    unstackBlocks ((diffMat N p q)ᵀ * regWeightMat (p := p) (q := q) lam * diffMat N p q * C)
        k z j =
      (if hk1 : 0 < k.1 then
        lam ⟨k.1 - 1, by omega⟩ * (C (k, z) j - C (⟨k.1 - 1, by omega⟩, z) j) else 0) -
      (if hk2 : k.1 + 1 < N then
        lam ⟨k.1, by omega⟩ * (C (⟨k.1 + 1, hk2⟩, z) j - C (k, z) j) else 0) := by
  rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hz : ∀ k' : Fin N, ∑ z' : Fin p ⊕ Fin q,
      ((diffMat N p q)ᵀ * regWeightMat (p := p) (q := q) lam * diffMat N p q) (k, z) (k', z') *
        C (k', z') j =
      ((diffMat N p q)ᵀ * regWeightMat (p := p) (q := q) lam * diffMat N p q) (k, z) (k', z) *
        C (k', z) j := fun k' ↦ by
    rw [Finset.sum_eq_single z]
    · intro z' _ hz'; simp [diff_regWeight_diff_apply, hz'.symm]
    · intro hmem; exact absurd (Finset.mem_univ z) hmem
  simp_rw [hz, diff_regWeight_diff_apply]; simp only [↓reduceIte]
  have hk_lt := k.isLt
  by_cases hk1 : 0 < k.1 <;> by_cases hk2 : k.1 + 1 < N
  · simp only [hk1, hk2, ↓reduceDIte]
    let km : Fin N := ⟨k.1 - 1, by omega⟩
    let kp : Fin N := ⟨k.1 + 1, hk2⟩
    have h1 : km ≠ k := fun h ↦ by have := Fin.mk.inj h; omega
    have h2 : kp ≠ k := fun h ↦ by have := Fin.mk.inj h; omega
    have h12 : km ≠ kp := fun h ↦ by have := Fin.mk.inj h; omega
    rw [← Finset.sum_subset (s₁ := {km, k, kp}) (Finset.subset_univ _),
      Finset.sum_insert (by simp [h1, h12]), Finset.sum_insert (by simp [h2.symm]),
      Finset.sum_singleton]
    · have hkm_sub : km.1 + 1 = k.1 := by dsimp [km]; omega
      have hkp_sub : kp.1 + 1 ≠ k.1 := by dsimp [kp]; omega
      have hkp_sup : k.1 + 1 = kp.1 := rfl
      have heq_lam : (⟨km.1, by omega⟩ : Fin (N - 1)) = ⟨k.1 - 1, by omega⟩ := Fin.ext rfl
      simp only [h1.symm, ↓reduceIte, hkm_sub, ↓reduceDIte, h2.symm, hkp_sub, hkp_sup, heq_lam]
      ring
    · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      split_ifs with h0 h1' h2'
      exacts [absurd h0.symm hl.2.1, absurd (Fin.ext (by dsimp [km]; omega)) hl.1,
        absurd (Fin.ext (by dsimp [kp]; omega)) hl.2.2, zero_mul _]
  · simp only [hk1, hk2, ↓reduceDIte]
    let km : Fin N := ⟨k.1 - 1, by omega⟩
    have h1 : km ≠ k := fun h ↦ by have := Fin.mk.inj h; omega
    rw [← Finset.sum_subset (s₁ := {km, k}) (Finset.subset_univ _), Finset.sum_pair h1]
    · have hkm_sub : km.1 + 1 = k.1 := by dsimp [km]; omega
      have heq_lam : (⟨km.1, by omega⟩ : Fin (N - 1)) = ⟨k.1 - 1, by omega⟩ := Fin.ext rfl
      simp only [h1.symm, ↓reduceIte, hkm_sub, ↓reduceDIte, heq_lam]; ring
    · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      split_ifs with h0 h1' h2'
      exacts [absurd h0.symm hl.2, absurd (Fin.ext (by dsimp [km]; omega)) hl.1,
        by have := l.isLt; omega, zero_mul _]
  · simp only [hk1, hk2, ↓reduceDIte]
    let kp : Fin N := ⟨k.1 + 1, hk2⟩
    have h2 : k ≠ kp := fun h ↦ by have := congr_arg Fin.val h; dsimp [kp] at this; omega
    rw [← Finset.sum_subset (s₁ := {k, kp}) (Finset.subset_univ _), Finset.sum_pair h2]
    · have hkp_sub : kp.1 + 1 ≠ k.1 := by dsimp [kp]; omega
      have hkp_sup : k.1 + 1 = kp.1 := rfl
      simp only [↓reduceIte, h2, hkp_sub, hkp_sup, ↓reduceDIte]; ring
    · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      split_ifs with h0 h1' h2'
      exacts [absurd h0.symm hl.1, by omega, absurd (Fin.ext (by dsimp [kp]; omega)) hl.2,
        zero_mul _]
  · simp only [hk1, hk2, ↓reduceDIte]; rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; split_ifs with h0 h1' h2'
      exacts [absurd h0.symm hl, by omega, by have := l.isLt; omega, zero_mul _]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Boundary block-Laplacian formula at step `0` when `2 ≤ N`. -/
theorem unstackBlocks_diff_regWeight_diff_mul_zero {β : Type*} (hN : 2 ≤ N)
    (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) :
    unstackBlocks ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C) ⟨0, by omega⟩ =
      lam ⟨0, by omega⟩ • unstackBlocks C ⟨0, by omega⟩ -
        lam ⟨0, by omega⟩ • unstackBlocks C ⟨1, by omega⟩ := by
  ext z j; rw [unstackBlocks_diff_regWeight_diff_mul_apply]
  have h1 : ¬ 0 < (⟨0, by omega⟩ : Fin N).1 := by simp
  have h2 : (⟨0, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  simp only [h1, h2, ↓reduceDIte, zero_sub, Matrix.sub_apply, Matrix.smul_apply,
    unstackBlocks_apply, smul_eq_mul]; ring

/-- Interior three-term block-Laplacian formula when `0 < k.1` and `k.1 + 1 < N`. -/
theorem unstackBlocks_diff_regWeight_diff_mul_interior {β : Type*}
    (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ)
    {k : Fin N} (hk0 : 0 < k.1) (hkN : k.1 + 1 < N) :
    unstackBlocks ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C) k =
      -(lam ⟨k.1 - 1, by omega⟩ • unstackBlocks C ⟨k.1 - 1, by omega⟩) +
        (lam ⟨k.1 - 1, by omega⟩ + lam ⟨k.1, by omega⟩) • unstackBlocks C k -
        lam ⟨k.1, by omega⟩ • unstackBlocks C ⟨k.1 + 1, by omega⟩ := by
  ext z j; rw [unstackBlocks_diff_regWeight_diff_mul_apply]
  simp only [hk0, hkN, ↓reduceDIte, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, unstackBlocks_apply, smul_eq_mul]; ring

/-- Terminal boundary block-Laplacian formula at step `N - 1` when `2 ≤ N`. -/
theorem unstackBlocks_diff_regWeight_diff_mul_last {β : Type*} (hN : 2 ≤ N)
    (lam : Fin (N - 1) → ℝ) (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) :
    unstackBlocks ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C) ⟨N - 1, by omega⟩ =
      -(lam ⟨N - 2, by omega⟩ • unstackBlocks C ⟨N - 2, by omega⟩) +
        lam ⟨N - 2, by omega⟩ • unstackBlocks C ⟨N - 1, by omega⟩ := by
  ext z j; rw [unstackBlocks_diff_regWeight_diff_mul_apply]
  have h1 : 0 < (⟨N - 1, by omega⟩ : Fin N).1 := by dsimp; omega
  have h2 : ¬ (⟨N - 1, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  have heq : (⟨(⟨N - 1, by omega⟩ : Fin N).1 - 1, by omega⟩ : Fin (N - 1)) =
      ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have heq' : (⟨(⟨N - 1, by omega⟩ : Fin N).1 - 1, by omega⟩ : Fin N) =
      ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [h1, h2, ↓reduceDIte, sub_zero, heq, heq', Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, unstackBlocks_apply, smul_eq_mul]; ring

end StepwiseObjectiveAndGradient

/-! ### 2. Auxiliary Block-Tridiagonal Blocks and Bridge to `Matrix.blockTridiag` -/

section AuxiliaryBlocksAndBridge

variable {N L p q : ℕ}

/-- Diagonal block `S_{kk}` of the regularized normal-equation system matrix `systemMat D lam`. -/
def cosmicDiagBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (D k)ᵀ * D k + ((if hk1 : 0 < k.1 then lam ⟨k.1 - 1, by omega⟩ else 0) +
    (if hk2 : k.1 + 1 < N then lam ⟨k.1, by omega⟩ else 0)) •
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)

/-- Definitional unfolding of `cosmicDiagBlock`. -/
theorem cosmicDiagBlock_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicDiagBlock D lam k =
      (D k)ᵀ * D k + ((if hk1 : 0 < k.1 then lam ⟨k.1 - 1, by omega⟩ else 0) +
        (if hk2 : k.1 + 1 < N then lam ⟨k.1, by omega⟩ else 0)) •
          (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := rfl

/-- Initial diagonal block `S_{00} = D(0)ᵀ D(0) + λ_0 I` when `2 ≤ N`. -/
theorem cosmicDiagBlock_zero (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicDiagBlock D lam ⟨0, by omega⟩ =
      (D ⟨0, by omega⟩)ᵀ * D ⟨0, by omega⟩ + lam ⟨0, by omega⟩ • 1 := by
  have h1 : ¬ 0 < (⟨0, by omega⟩ : Fin N).1 := by simp
  have h2 : (⟨0, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  rw [cosmicDiagBlock_def]; simp only [h1, h2, ↓reduceDIte, zero_add]

/-- Terminal diagonal block `S_{N-1,N-1} = D(N-1)ᵀ D(N-1) + λ_{N-2} I` when `2 ≤ N`. -/
theorem cosmicDiagBlock_last (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicDiagBlock D lam ⟨N - 1, by omega⟩ =
      (D ⟨N - 1, by omega⟩)ᵀ * D ⟨N - 1, by omega⟩ + lam ⟨N - 2, by omega⟩ • 1 := by
  have h1 : 0 < (⟨N - 1, by omega⟩ : Fin N).1 := by dsimp; omega
  have h2 : ¬ (⟨N - 1, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  have heq : (⟨(⟨N - 1, by omega⟩ : Fin N).1 - 1, by omega⟩ : Fin (N - 1)) =
      ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [cosmicDiagBlock_def]; simp only [h1, h2, ↓reduceDIte, add_zero, heq]

/-- Interior diagonal block `S_{kk} = D(k)ᵀ D(k) + (λ_{k-1} + λ_k) I` for `0 < k.1`, `k.1 + 1 < N`.
-/
theorem cosmicDiagBlock_interior (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) {k : Fin N} (hk0 : 0 < k.1) (hkN : k.1 + 1 < N) :
    cosmicDiagBlock D lam k =
      (D k)ᵀ * D k + (lam ⟨k.1 - 1, by omega⟩ + lam ⟨k.1, by omega⟩) • 1 := by
  rw [cosmicDiagBlock_def]; simp only [hk0, hkN, ↓reduceDIte]

/-- Symmetry of every diagonal block `cosmicDiagBlock D lam k`. -/
theorem isSymm_cosmicDiagBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : (cosmicDiagBlock D lam k).IsSymm := by
  rw [Matrix.IsSymm, cosmicDiagBlock_def, transpose_add, transpose_mul, transpose_transpose,
    transpose_smul, transpose_one]

/-- Hermitian property of every real diagonal block `cosmicDiagBlock D lam k`. -/
theorem isHermitian_cosmicDiagBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : (cosmicDiagBlock D lam k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cosmicDiagBlock D lam k)

private lemma posDef_of_posSemidef_add_posDef {α : Type*} [Finite α]
    {A B : Matrix α α ℝ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  classical
  cases nonempty_fintype α
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.add hB.posSemidef).isHermitian fun v hv ↦ ?_
  have h1 : 0 ≤ dotProduct v (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 < dotProduct v (B *ᵥ v) := by simpa using hB.dotProduct_mulVec_pos hv
  simp only [star_trivial, add_mulVec, dotProduct_add]; linarith

private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Finite β]
    (M : Matrix α β ℝ) : (Mᵀ * M).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self M

/-- Positive semidefiniteness of `cosmicDiagBlock D lam k` whenever `∀ r, 0 ≤ lam r`. -/
theorem posSemidef_cosmicDiagBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 ≤ lam r) (k : Fin N) :
    (cosmicDiagBlock D lam k).PosSemidef := by
  rw [cosmicDiagBlock_def]
  have hw : 0 ≤ (if hk1 : 0 < k.1 then lam ⟨k.1 - 1, by omega⟩ else 0) +
      (if hk2 : k.1 + 1 < N then lam ⟨k.1, by omega⟩ else 0) := by
    apply add_nonneg <;> split_ifs <;> [exact hlam _; exact le_rfl; exact hlam _; exact le_rfl]
  exact (posSemidef_transpose_mul_self (D k)).add (Matrix.PosSemidef.one.smul hw)

/-- Unconditional positive definiteness of every diagonal block `cosmicDiagBlock D lam k` when
`2 ≤ N` and `∀ r, 0 < lam r`. -/
theorem posDef_cosmicDiagBlock (hN : 2 ≤ N) (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) (k : Fin N) :
    (cosmicDiagBlock D lam k).PosDef := by
  rw [cosmicDiagBlock_def]
  have hw : 0 < (if hk1 : 0 < k.1 then lam ⟨k.1 - 1, by omega⟩ else 0) +
      (if hk2 : k.1 + 1 < N then lam ⟨k.1, by omega⟩ else 0) := by
    by_cases hk1 : 0 < k.1
    · simp only [hk1, ↓reduceDIte]
      have hnn : 0 ≤ if hk2 : k.1 + 1 < N then lam ⟨k.1, by omega⟩ else 0 := by
        split_ifs <;> [exact le_of_lt (hlam _); exact le_rfl]
      exact add_pos_of_pos_of_nonneg (hlam _) hnn
    · have hk2 : k.1 + 1 < N := by omega
      simp only [hk1, hk2, ↓reduceDIte, zero_add]; exact hlam _
  exact posDef_of_posSemidef_add_posDef (posSemidef_transpose_mul_self (D k))
    (Matrix.PosDef.one.smul hw)

/-- Off-diagonal coupling block `S_{r+1,r} = S_{r,r+1} = -λ_r I`. -/
def cosmicOffDiagBlock (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  -(lam r • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))

/-- Definitional unfolding of `cosmicOffDiagBlock`. -/
theorem cosmicOffDiagBlock_def (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    cosmicOffDiagBlock (p := p) (q := q) lam r =
      -(lam r • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)) := rfl

/-- Entrywise evaluation of `cosmicOffDiagBlock`. -/
@[simp, grind =]
lemma cosmicOffDiagBlock_apply (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) (i j : Fin p ⊕ Fin q) :
    cosmicOffDiagBlock lam r i j = if i = j then -lam r else 0 := by
  rw [cosmicOffDiagBlock_def]; simp [Matrix.one_apply]; split_ifs <;> simp

/-- Symmetry of every off-diagonal block `cosmicOffDiagBlock lam r`. -/
theorem isSymm_cosmicOffDiagBlock (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    (cosmicOffDiagBlock (p := p) (q := q) lam r).IsSymm := by
  rw [Matrix.IsSymm, cosmicOffDiagBlock_def, transpose_neg, transpose_smul, transpose_one]

private lemma transpose_blockDataMat_mul_blockDataMat_apply
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (k₁ k₂ : Fin N) (z₁ z₂ : Fin p ⊕ Fin q) :
    ((blockDataMat D)ᵀ * blockDataMat D) (k₁, z₁) (k₂, z₂) =
      if k₁ = k₂ then ((D k₁)ᵀ * D k₁) z₁ z₂ else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; rw [Finset.sum_eq_single k₁]
    · simp [blockDataMat_apply, Matrix.mul_apply]
    · intro k' _ hk'; simp [blockDataMat_apply, hk']
    · intro hk'; exact absurd (Finset.mem_univ k₁) hk'
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases hk1 : k' = k₁ <;> simp [blockDataMat_apply, hk1, hk]

/-- Diagonal block evaluation of `systemMat D lam`. -/
@[simp, grind =]
theorem systemMat_apply_same (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) (z₁ z₂ : Fin p ⊕ Fin q) :
    systemMat D lam (k, z₁) (k, z₂) = cosmicDiagBlock D lam k z₁ z₂ := by
  rw [systemMat_def, Matrix.add_apply, transpose_blockDataMat_mul_blockDataMat_apply,
    diff_regWeight_diff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), cosmicDiagBlock_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hz : z₁ = z₂ <;> simp [hz]

/-- Subdiagonal block evaluation of `systemMat D lam` at `(r + 1, r)`. -/
@[simp, grind =]
theorem systemMat_apply_succ_left (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) (z₁ z₂ : Fin p ⊕ Fin q) :
    systemMat D lam (⟨r.1 + 1, by omega⟩, z₁) (⟨r.1, by omega⟩, z₂) =
      cosmicOffDiagBlock lam r z₁ z₂ := by
  have hne : (⟨r.1 + 1, by omega⟩ : Fin N) ≠ ⟨r.1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  rw [systemMat_def, Matrix.add_apply, transpose_blockDataMat_mul_blockDataMat_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, diff_regWeight_diff_apply]
  by_cases hz : z₁ = z₂ <;> simp [hz, hne]

/-- Superdiagonal block evaluation of `systemMat D lam` at `(r, r + 1)`. -/
@[simp, grind =]
theorem systemMat_apply_succ_right (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) (z₁ z₂ : Fin p ⊕ Fin q) :
    systemMat D lam (⟨r.1, by omega⟩, z₁) (⟨r.1 + 1, by omega⟩, z₂) =
      cosmicOffDiagBlock lam r z₁ z₂ := by
  have hne : (⟨r.1, by omega⟩ : Fin N) ≠ ⟨r.1 + 1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  have hsub : ¬ ((⟨r.1 + 1, by omega⟩ : Fin N).1 + 1 = (⟨r.1, by omega⟩ : Fin N).1) := by
    dsimp; omega
  rw [systemMat_def, Matrix.add_apply, transpose_blockDataMat_mul_blockDataMat_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, diff_regWeight_diff_apply]
  by_cases hz : z₁ = z₂ <;> simp [hz, hne, hsub]

/-- Vanishing of `systemMat D lam` outside the three main block diagonals. -/
theorem systemMat_apply_eq_zero (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) {k₁ k₂ : Fin N} (hd : k₁ ≠ k₂)
    (hsub : k₂.1 + 1 ≠ k₁.1) (hsup : k₁.1 + 1 ≠ k₂.1) (z₁ z₂ : Fin p ⊕ Fin q) :
    systemMat D lam (k₁, z₁) (k₂, z₂) = 0 := by
  rw [systemMat_def, Matrix.add_apply, transpose_blockDataMat_mul_blockDataMat_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hd), zero_add, diff_regWeight_diff_apply]
  split_ifs <;> rfl

/-- Canonical index equivalence between `Σ _ : Fin ((N - 1) + 1), Fin p ⊕ Fin q` and
`Fin N × (Fin p ⊕ Fin q)` when `0 < N`. -/
def cosmicBlockEquiv (N p q : ℕ) (hN : 0 < N) :
    (Σ _ : Fin ((N - 1) + 1), Fin p ⊕ Fin q) ≃ Fin N × (Fin p ⊕ Fin q) where
  toFun := fun ⟨k, z⟩ ↦ (⟨k.1, by omega⟩, z)
  invFun := fun ⟨k, z⟩ ↦ ⟨⟨k.1, by omega⟩, z⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Forward evaluation of `cosmicBlockEquiv`. -/
@[simp, grind =]
lemma cosmicBlockEquiv_apply (hN : 0 < N) (k : Fin ((N - 1) + 1)) (z : Fin p ⊕ Fin q) :
    cosmicBlockEquiv N p q hN ⟨k, z⟩ = (⟨k.1, by omega⟩, z) := rfl

/-- Inverse evaluation of `cosmicBlockEquiv`. -/
@[simp, grind =]
lemma cosmicBlockEquiv_symm_apply (hN : 0 < N) (k : Fin N) (z : Fin p ⊕ Fin q) :
    (cosmicBlockEquiv N p q hN).symm (k, z) = ⟨⟨k.1, by omega⟩, z⟩ := rfl

/-- Submatrix bridge identifying `systemMat D lam` with `Matrix.blockTridiag`. -/
theorem systemMat_submatrix_cosmicBlockEquiv (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    (systemMat D lam).submatrix (cosmicBlockEquiv N p q hN) (cosmicBlockEquiv N p q hN) =
      Matrix.blockTridiag
        (fun k : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨k.1, by omega⟩)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) := by
  ext ⟨a, z₁⟩ ⟨b, z₂⟩
  simp only [Matrix.submatrix_apply, cosmicBlockEquiv_apply]
  by_cases hd : a = b
  · subst hd; rw [systemMat_apply_same, Matrix.blockTridiag_apply_same]
  · by_cases hL : b.1 + 1 = a.1
    · let r : Fin (N - 1) := ⟨b.1, by omega⟩
      rw [show a = r.succ from Fin.ext hL.symm, show b = r.castSucc from Fin.ext rfl,
        Matrix.blockTridiag_apply_succ_castSucc]
      exact systemMat_apply_succ_left D lam r z₁ z₂
    · by_cases hU : a.1 + 1 = b.1
      · let r : Fin (N - 1) := ⟨a.1, by omega⟩
        rw [show a = r.castSucc from Fin.ext rfl, show b = r.succ from Fin.ext hU.symm,
          Matrix.blockTridiag_apply_castSucc_succ]
        exact systemMat_apply_succ_right D lam r z₁ z₂
      · have hd' : (⟨a.1, by omega⟩ : Fin N) ≠ ⟨b.1, by omega⟩ :=
          fun h ↦ hd (Fin.ext (Fin.mk.inj h))
        rw [systemMat_apply_eq_zero D lam hd' hL hU,
          Matrix.blockTridiag_apply_eq_zero _ _ _ hd hL hU]

/-- Reindexing bridge identifying `Matrix.reindex ... (systemMat D lam)` with
`Matrix.blockTridiag`. -/
theorem reindex_systemMat_eq_blockTridiag (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix.reindex (cosmicBlockEquiv N p q hN).symm (cosmicBlockEquiv N p q hN).symm
        (systemMat D lam) =
      Matrix.blockTridiag
        (fun k : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨k.1, by omega⟩)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) :=
  systemMat_submatrix_cosmicBlockEquiv hN D lam

end AuxiliaryBlocksAndBridge

/-! ### 3. COSMIC Forward & Backward Passes, Block LU Factorization, and Optimality -/

section CosmicLUAndOptimality

variable {N L p q : ℕ}

/-- Forward Schur-complement pivot sequence `Λ_k` computed by the COSMIC forward pass. -/
def cosmicLambda (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Nat.rec (if h0 : 0 < N then cosmicDiagBlock D lam ⟨0, h0⟩ else 0)
    (fun j ih ↦ if hj : j + 1 < N then
      cosmicDiagBlock D lam ⟨j + 1, hj⟩ - (lam ⟨j, by omega⟩ ^ 2) • ih⁻¹ else 0) k.1

/-- Definitional unfolding of `cosmicLambda`. -/
theorem cosmicLambda_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicLambda D lam k =
      Nat.rec (if h0 : 0 < N then cosmicDiagBlock D lam ⟨0, h0⟩ else 0)
        (fun j ih ↦ if hj : j + 1 < N then
          cosmicDiagBlock D lam ⟨j + 1, hj⟩ - (lam ⟨j, by omega⟩ ^ 2) • ih⁻¹ else 0) k.1 := rfl

/-- Initial COSMIC pivot `Λ_0 = S_{00}` when `0 < N`. -/
theorem cosmicLambda_zero (h0 : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicLambda D lam ⟨0, h0⟩ = cosmicDiagBlock D lam ⟨0, h0⟩ := by
  rw [cosmicLambda_def]; simp only [h0, ↓reduceDIte]; rfl

/-- Inductive COSMIC pivot recurrence `Λ_{j+1} = S_{j+1,j+1} - λ_j^2 Λ_j⁻¹`. -/
theorem cosmicLambda_succ (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (j : ℕ) (hj : j + 1 < N) :
    cosmicLambda D lam ⟨j + 1, hj⟩ =
      cosmicDiagBlock D lam ⟨j + 1, hj⟩ -
        (lam ⟨j, by omega⟩ ^ 2) • (cosmicLambda D lam ⟨j, by omega⟩)⁻¹ := by
  rw [cosmicLambda_def]; dsimp only; simp only [hj, ↓reduceDIte]; rfl

/-- Symmetry of every COSMIC pivot `cosmicLambda D lam k`. -/
theorem isSymm_cosmicLambda (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : (cosmicLambda D lam k).IsSymm := by
  obtain ⟨j, hj⟩ := k
  induction j with
  | zero => rw [cosmicLambda_zero]; exact isSymm_cosmicDiagBlock D lam _
  | succ j ih =>
    rw [cosmicLambda_succ, Matrix.IsSymm, transpose_sub, transpose_smul,
      Matrix.transpose_nonsing_inv, ih (by omega), (isSymm_cosmicDiagBlock D lam _).eq]

/-- Hermitian property of every real COSMIC pivot `cosmicLambda D lam k`. -/
theorem isHermitian_cosmicLambda (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : (cosmicLambda D lam k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cosmicLambda D lam k)

/-- Schur correction term `Ω_{r+1} = S_{r+1,r} Λ_r⁻¹ S_{r,r+1}` in the COSMIC forward pass. -/
def cosmicOmega (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  cosmicOffDiagBlock lam r * (cosmicLambda D lam ⟨r.1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r

/-- Definitional unfolding of `cosmicOmega`. -/
theorem cosmicOmega_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    cosmicOmega D lam r =
      cosmicOffDiagBlock lam r * (cosmicLambda D lam ⟨r.1, by omega⟩)⁻¹ *
        cosmicOffDiagBlock lam r := rfl

/-- Simplification `cosmicOmega D lam r = λ_r^2 • Λ_r⁻¹` matching the algorithmic recurrence. -/
theorem cosmicOmega_eq_smul_inv (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    cosmicOmega D lam r = (lam r ^ 2) • (cosmicLambda D lam ⟨r.1, by omega⟩)⁻¹ := by
  rw [cosmicOmega_def, cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]

/-- Pivot recurrence written via `cosmicOmega`: `Λ_{r+1} = S_{r+1,r+1} - Ω_{r+1}`. -/
theorem cosmicLambda_succ_eq_sub_cosmicOmega (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    cosmicLambda D lam ⟨r.1 + 1, by omega⟩ =
      cosmicDiagBlock D lam ⟨r.1 + 1, by omega⟩ - cosmicOmega D lam r := by
  rw [cosmicLambda_succ, cosmicOmega_eq_smul_inv]

/-- Exact agreement between `cosmicLambda` and `Matrix.blockTridiagSchur` on `systemMat`. -/
theorem cosmicLambda_eq_blockTridiagSchur (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin ((N - 1) + 1)) :
    cosmicLambda D lam ⟨k.1, by omega⟩ =
      Matrix.blockTridiagSchur
        (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) k := by
  refine Fin.induction ?_ ?_ k
  · rw [Matrix.blockTridiagSchur_zero]; exact cosmicLambda_zero hN D lam
  · intro j ih
    change cosmicLambda D lam ⟨j.1 + 1, by omega⟩ = _
    rw [Matrix.blockTridiagSchur_succ, cosmicLambda_succ_eq_sub_cosmicOmega, cosmicOmega_def]
    have hprev : (⟨j.1, by omega⟩ : Fin N) = ⟨j.castSucc.1, by omega⟩ := rfl
    rw [hprev, ih]; rfl

/-- Forward-sweep intermediate matrix `Y_k` computed by the COSMIC forward pass. -/
def cosmicY (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  Nat.rec (if h0 : 0 < N then (cosmicLambda D lam ⟨0, h0⟩)⁻¹ * stepRHS D Xnext ⟨0, h0⟩ else 0)
    (fun j ih ↦ if hj : j + 1 < N then
      (cosmicLambda D lam ⟨j + 1, hj⟩)⁻¹ *
        (stepRHS D Xnext ⟨j + 1, hj⟩ + lam ⟨j, by omega⟩ • ih) else 0) k.1

/-- Definitional unfolding of `cosmicY`. -/
theorem cosmicY_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicY D Xnext lam k =
      Nat.rec (if h0 : 0 < N then (cosmicLambda D lam ⟨0, h0⟩)⁻¹ * stepRHS D Xnext ⟨0, h0⟩ else 0)
        (fun j ih ↦ if hj : j + 1 < N then
          (cosmicLambda D lam ⟨j + 1, hj⟩)⁻¹ *
            (stepRHS D Xnext ⟨j + 1, hj⟩ + lam ⟨j, by omega⟩ • ih) else 0) k.1 := rfl

/-- Initial forward-pass block `Y_0 = Λ_0⁻¹ Θ_0`. -/
theorem cosmicY_zero (h0 : 0 < N) (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicY D Xnext lam ⟨0, h0⟩ = (cosmicLambda D lam ⟨0, h0⟩)⁻¹ * stepRHS D Xnext ⟨0, h0⟩ := by
  rw [cosmicY_def]; simp only [h0, ↓reduceDIte]; rfl

/-- Inductive forward-pass step `Y_{j+1} = Λ_{j+1}⁻¹ (Θ_{j+1} + λ_j Y_j)`. -/
theorem cosmicY_succ (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (j : ℕ) (hj : j + 1 < N) :
    cosmicY D Xnext lam ⟨j + 1, hj⟩ =
      (cosmicLambda D lam ⟨j + 1, hj⟩)⁻¹ *
        (stepRHS D Xnext ⟨j + 1, hj⟩ + lam ⟨j, by omega⟩ • cosmicY D Xnext lam ⟨j, by omega⟩) := by
  rw [cosmicY_def]; dsimp only; simp only [hj, ↓reduceDIte]; rfl

/-- Columnwise agreement between `cosmicY` and `Matrix.blockTridiagForward`. -/
theorem cosmicY_eq_blockTridiagForward (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin ((N - 1) + 1)) (z : Fin p ⊕ Fin q) (col : Fin p) :
    cosmicY D Xnext lam ⟨k.1, by omega⟩ z col =
      Matrix.blockTridiagForward
        (Matrix.blockTridiagSchur
          (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
          (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam))
        (cosmicOffDiagBlock lam) (fun j w ↦ stepRHS D Xnext ⟨j.1, by omega⟩ w col) k z := by
  revert z; rw [← funext_iff]
  refine Fin.induction ?_ ?_ k
  · have h0 : (⟨(0 : Fin ((N - 1) + 1)).1, by omega⟩ : Fin N) = ⟨0, hN⟩ := rfl
    rw [Matrix.blockTridiagForward_zero, h0, cosmicY_zero hN,
      ← cosmicLambda_eq_blockTridiagSchur hN D lam 0]
    ext z; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro j ih
    change (fun z ↦ cosmicY D Xnext lam ⟨j.1 + 1, by omega⟩ z col) = _
    rw [Matrix.blockTridiagForward_succ, cosmicY_succ,
      ← cosmicLambda_eq_blockTridiagSchur hN D lam j.succ]
    have hprev : (⟨j.1, by omega⟩ : Fin N) = ⟨j.castSucc.1, by omega⟩ := rfl
    have hj1 : (⟨j.1 + 1, by omega⟩ : Fin N) = ⟨j.succ.1, by omega⟩ := rfl
    rw [← ih, hprev, hj1]; ext z
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [sub_eq_add_neg, cosmicOffDiagBlock_def, Matrix.neg_mulVec, neg_neg, Matrix.smul_mulVec,
      Matrix.one_mulVec]; rfl

/-- Backward-pass optimal parameter block `C^*(k)` computed by the COSMIC algorithm. -/
def cosmicBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  Nat.rec (if h0 : 0 < N then cosmicY D Xnext lam ⟨N - 1, by omega⟩ else 0)
    (fun d ih ↦ if hd : d + 1 < N then
      cosmicY D Xnext lam ⟨N - 1 - (d + 1), by omega⟩ + lam ⟨N - 1 - (d + 1), by omega⟩ •
        ((cosmicLambda D lam ⟨N - 1 - (d + 1), by omega⟩)⁻¹ * ih) else 0) (N - 1 - k.1)

/-- Definitional unfolding of `cosmicBlock`. -/
theorem cosmicBlock_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicBlock D Xnext lam k =
      Nat.rec (if h0 : 0 < N then cosmicY D Xnext lam ⟨N - 1, by omega⟩ else 0)
        (fun d ih ↦ if hd : d + 1 < N then
          cosmicY D Xnext lam ⟨N - 1 - (d + 1), by omega⟩ + lam ⟨N - 1 - (d + 1), by omega⟩ •
            ((cosmicLambda D lam ⟨N - 1 - (d + 1), by omega⟩)⁻¹ * ih) else 0)
        (N - 1 - k.1) := rfl

/-- Terminal backward-pass initialization `C^*(N - 1) = Y_{N-1}` when `0 < N`. -/
theorem cosmicBlock_last (hN : 0 < N) (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicBlock D Xnext lam ⟨N - 1, by omega⟩ = cosmicY D Xnext lam ⟨N - 1, by omega⟩ := by
  have hsub : N - 1 - (⟨N - 1, by omega⟩ : Fin N).1 = 0 := by dsimp; omega
  rw [cosmicBlock_def, hsub]; simp only [hN, ↓reduceDIte]; rfl

/-- Backward-pass recurrence `C^*(k) = Y_k + λ_k Λ_k⁻¹ C^*(k + 1)` when `k.1 + 1 < N`. -/
theorem cosmicBlock_step (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    {k : Fin N} (hk : k.1 + 1 < N) :
    cosmicBlock D Xnext lam k =
      cosmicY D Xnext lam k + lam ⟨k.1, by omega⟩ •
        ((cosmicLambda D lam k)⁻¹ * cosmicBlock D Xnext lam ⟨k.1 + 1, hk⟩) := by
  let d : ℕ := N - 1 - (k.1 + 1)
  have hd : N - 1 - k.1 = d + 1 := by dsimp [d]; omega
  have hd1 : d + 1 < N := by dsimp [d]; omega
  have heq : (⟨N - 1 - (d + 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp [d]; omega)
  have heq_lam : (⟨N - 1 - (d + 1), by omega⟩ : Fin (N - 1)) = ⟨k.1, by omega⟩ :=
    Fin.ext (by dsimp [d]; omega)
  rw [cosmicBlock_def, hd]; dsimp only; simp only [hd1, ↓reduceDIte, heq, heq_lam]; rfl

/-- Columnwise agreement between `cosmicBlock` and `Matrix.blockTridiagBackward`. -/
theorem cosmicBlock_eq_blockTridiagBackward (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin ((N - 1) + 1)) (z : Fin p ⊕ Fin q) (col : Fin p) :
    cosmicBlock D Xnext lam ⟨k.1, by omega⟩ z col =
      Matrix.blockTridiagBackward
        (Matrix.blockTridiagSchur
          (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
          (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam))
        (cosmicOffDiagBlock lam)
        (Matrix.blockTridiagForward
          (Matrix.blockTridiagSchur
            (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
            (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam))
          (cosmicOffDiagBlock lam) (fun j w ↦ stepRHS D Xnext ⟨j.1, by omega⟩ w col)) k z := by
  revert z; rw [← funext_iff]
  refine Fin.reverseInduction ?_ ?_ k
  · rw [Matrix.blockTridiagBackward_last]
    have hlast : (⟨(Fin.last (N - 1)).1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by simp)
    rw [hlast, cosmicBlock_last hN]
    ext z; exact cosmicY_eq_blockTridiagForward hN D Xnext lam (Fin.last (N - 1)) z col
  · intro j ih
    have hk : (⟨j.castSucc.1, by omega⟩ : Fin N).1 + 1 < N := by
      simp only [Fin.val_castSucc]; omega
    rw [Matrix.blockTridiagBackward_castSucc, cosmicBlock_step D Xnext lam hk]
    have hnext : (⟨(⟨j.castSucc.1, by omega⟩ : Fin N).1 + 1, hk⟩ : Fin N) =
        ⟨j.succ.1, by omega⟩ := Fin.ext (by simp)
    have hj_lam : (⟨(⟨j.castSucc.1, by omega⟩ : Fin N).1, by omega⟩ : Fin (N - 1)) = j :=
      Fin.ext (by simp)
    rw [hnext, hj_lam, ← ih, ← cosmicLambda_eq_blockTridiagSchur hN D lam j.castSucc,
      cosmicOffDiagBlock_def, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul]
    ext z
    rw [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add,
      ← cosmicY_eq_blockTridiagForward hN D Xnext lam j.castSucc z col]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Complete stacked matrix `C^* = stackBlocks (cosmicBlock D Xnext lam)` returned by COSMIC. -/
def cosmicAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
  stackBlocks (cosmicBlock D Xnext lam)

/-- Definitional unfolding of `cosmicAlg`. -/
theorem cosmicAlg_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicAlg D Xnext lam = stackBlocks (cosmicBlock D Xnext lam) := rfl

/-- Unstacking `cosmicAlg D Xnext lam` at step `k` yields `cosmicBlock D Xnext lam k`. -/
@[simp, grind =]
lemma unstackBlocks_cosmicAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    unstackBlocks (cosmicAlg D Xnext lam) k = cosmicBlock D Xnext lam k := rfl

/-- Columnwise bridge between `cosmicAlg` and `Matrix.blockTridiagSolve`. -/
theorem cosmicAlg_eq_blockTridiagSolve (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin ((N - 1) + 1)) (z : Fin p ⊕ Fin q) (col : Fin p) :
    cosmicAlg D Xnext lam (cosmicBlockEquiv N p q hN ⟨k, z⟩) col =
      Matrix.blockTridiagSolve
        (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam)
        (fun jw ↦ stackedRHS D Xnext (cosmicBlockEquiv N p q hN jw) col) ⟨k, z⟩ := by
  rw [cosmicAlg_def, cosmicBlockEquiv_apply, stackBlocks_apply, Matrix.blockTridiagSolve_apply]
  exact cosmicBlock_eq_blockTridiagBackward hN D Xnext lam k z col

/-- Block lower-bidiagonal factor `L` with diagonal blocks `Λ_k` and subdiagonal blocks `S_{k,k-1}`.
-/
def cosmicLowerMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.of fun iz jw ↦
    if iz.1 = jw.1 then cosmicLambda D lam iz.1 iz.2 jw.2
    else if hsub : jw.1.1 + 1 = iz.1.1 then
      cosmicOffDiagBlock lam ⟨jw.1.1, by omega⟩ iz.2 jw.2
    else 0

/-- Definitional unfolding of `cosmicLowerMat`. -/
theorem cosmicLowerMat_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    cosmicLowerMat D lam = Matrix.of fun iz jw ↦
      if iz.1 = jw.1 then cosmicLambda D lam iz.1 iz.2 jw.2
      else if hsub : jw.1.1 + 1 = iz.1.1 then
        cosmicOffDiagBlock lam ⟨jw.1.1, by omega⟩ iz.2 jw.2
      else 0 := rfl

/-- Diagonal block evaluation of `cosmicLowerMat`. -/
@[simp, grind =]
lemma cosmicLowerMat_apply_same (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicLowerMat D lam (k, z₁) (k, z₂) = cosmicLambda D lam k z₁ z₂ := by
  simp [cosmicLowerMat_def]

/-- Subdiagonal block evaluation of `cosmicLowerMat`. -/
@[simp, grind =]
lemma cosmicLowerMat_apply_sub (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicLowerMat D lam (⟨r.1 + 1, by omega⟩, z₁) (⟨r.1, by omega⟩, z₂) =
      cosmicOffDiagBlock lam r z₁ z₂ := by
  have hne : (⟨r.1 + 1, by omega⟩ : Fin N) ≠ ⟨r.1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  simp [cosmicLowerMat_def, hne]

/-- Off-band vanishing of `cosmicLowerMat`. -/
lemma cosmicLowerMat_apply_eq_zero (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) {k₁ k₂ : Fin N} (hd : k₁ ≠ k₂) (hsub : k₂.1 + 1 ≠ k₁.1)
    (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicLowerMat D lam (k₁, z₁) (k₂, z₂) = 0 := by
  simp [cosmicLowerMat_def, hd, hsub]

/-- Unit block upper-bidiagonal factor `M` with identity diagonal blocks and superdiagonal blocks
`Λ_k⁻¹ S_{k,k+1}`. -/
def cosmicUpperMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.of fun iz jw ↦
    if iz.1 = jw.1 then (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) iz.2 jw.2
    else if hsup : iz.1.1 + 1 = jw.1.1 then
      ((cosmicLambda D lam iz.1)⁻¹ * cosmicOffDiagBlock (p := p) (q := q) lam ⟨iz.1.1, by omega⟩)
        iz.2 jw.2
    else 0

/-- Definitional unfolding of `cosmicUpperMat`. -/
theorem cosmicUpperMat_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    cosmicUpperMat D lam = Matrix.of fun iz jw ↦
      if iz.1 = jw.1 then (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) iz.2 jw.2
      else if hsup : iz.1.1 + 1 = jw.1.1 then
        ((cosmicLambda D lam iz.1)⁻¹ * cosmicOffDiagBlock (p := p) (q := q) lam ⟨iz.1.1, by omega⟩)
          iz.2 jw.2
      else 0 := rfl

/-- Diagonal block evaluation of `cosmicUpperMat`. -/
@[simp, grind =]
lemma cosmicUpperMat_apply_same (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicUpperMat D lam (k, z₁) (k, z₂) =
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) z₁ z₂ := by
  simp [cosmicUpperMat_def]

/-- Superdiagonal block evaluation of `cosmicUpperMat`. -/
@[simp, grind =]
lemma cosmicUpperMat_apply_sup (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicUpperMat D lam (⟨r.1, by omega⟩, z₁) (⟨r.1 + 1, by omega⟩, z₂) =
      ((cosmicLambda D lam ⟨r.1, by omega⟩)⁻¹ *
        cosmicOffDiagBlock (p := p) (q := q) lam r) z₁ z₂ := by
  have hne : (⟨r.1, by omega⟩ : Fin N) ≠ ⟨r.1 + 1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  simp [cosmicUpperMat_def, hne]

/-- Off-band vanishing of `cosmicUpperMat`. -/
lemma cosmicUpperMat_apply_eq_zero (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) {k₁ k₂ : Fin N} (hd : k₁ ≠ k₂) (hsup : k₁.1 + 1 ≠ k₂.1)
    (z₁ z₂ : Fin p ⊕ Fin q) :
    cosmicUpperMat D lam (k₁, z₁) (k₂, z₂) = 0 := by
  simp [cosmicUpperMat_def, hd, hsup]

private lemma posSemidef_schur_scalar_step {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {c : ℝ} (hc : 0 < c)
    (hsub : (A - c • (1 : Matrix α α ℝ)).PosSemidef) :
    A.PosDef ∧ (c • (1 : Matrix α α ℝ) - (c ^ 2) • A⁻¹).PosSemidef := by
  have hA_pd : A.PosDef := by
    rw [show A = (A - c • 1) + c • 1 by simp [sub_add_cancel]]
    exact posDef_of_posSemidef_add_posDef hsub (Matrix.PosDef.one.smul hc)
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hAinv_symm : A⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (Matrix.isHermitian_iff_isSymm.mp hA_pd.isHermitian).eq]
  have hS_herm : (c • (1 : Matrix α α ℝ) - (c ^ 2) • A⁻¹).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one,
      transpose_smul, hAinv_symm.eq]
  refine ⟨hA_pd, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun v ↦ ?_⟩
  let u : α → ℝ := -(c • (A⁻¹ *ᵥ v))
  have hAu : A *ᵥ u = -(c • v) := by
    dsimp [u]; rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hA_unit, one_mulVec]
  have huAu : dotProduct u (A *ᵥ u) = c ^ 2 * dotProduct v (A⁻¹ *ᵥ v) := by
    rw [hAu]; dsimp [u]
    rw [dotProduct_neg, neg_dotProduct, neg_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm, ← mul_assoc, ← sq]
  have huv : dotProduct u v = -c * dotProduct v (A⁻¹ *ᵥ v) := by
    dsimp [u]; rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm]; ring
  have hquad_eq : dotProduct v ((c • (1 : Matrix α α ℝ) - (c ^ 2) • A⁻¹) *ᵥ v) =
      dotProduct u ((A - c • (1 : Matrix α α ℝ)) *ᵥ u) + c * dotProduct (u + v) (u + v) := by
    have hL : dotProduct v ((c • (1 : Matrix α α ℝ) - (c ^ 2) • A⁻¹) *ᵥ v) =
        c * dotProduct v v - c ^ 2 * dotProduct v (A⁻¹ *ᵥ v) := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hR1 : dotProduct u ((A - c • (1 : Matrix α α ℝ)) *ᵥ u) =
        dotProduct u (A *ᵥ u) - c * dotProduct u u := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hR2 : dotProduct (u + v) (u + v) =
        dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]; ring
    rw [hL, hR1, hR2, huAu, huv]; ring
  have hnn1 : 0 ≤ dotProduct u ((A - c • (1 : Matrix α α ℝ)) *ᵥ u) := by
    simpa using hsub.dotProduct_mulVec_nonneg u
  have hnn2 : 0 ≤ dotProduct (u + v) (u + v) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnn : 0 ≤ dotProduct v ((c • (1 : Matrix α α ℝ) - (c ^ 2) • A⁻¹) *ᵥ v) := by
    rw [hquad_eq]; nlinarith
  simpa using hnn

/-- Unconditional leading-pivot positive definiteness: whenever `∀ r, 0 < lam r`, every strict
leading pivot `cosmicLambda D lam k` (`k.1 + 1 < N`) satisfies
`(cosmicLambda D lam k - lam ⟨k.1, _⟩ • 1).PosSemidef` and `(cosmicLambda D lam k).PosDef`. -/
theorem posSemidef_cosmicLambda_sub_smul_one_and_posDef
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) (k : Fin N) (hk : k.1 + 1 < N) :
    (cosmicLambda D lam k - lam ⟨k.1, by omega⟩ • 1).PosSemidef ∧
      (cosmicLambda D lam k).PosDef := by
  obtain ⟨j, hj⟩ := k; dsimp only at hk
  induction j with
  | zero =>
    have hN : 2 ≤ N := by omega
    have hpsd : (cosmicLambda D lam ⟨0, hj⟩ - lam ⟨0, by omega⟩ • 1).PosSemidef := by
      rw [cosmicLambda_zero, cosmicDiagBlock_zero hN, add_sub_cancel_right]
      exact posSemidef_transpose_mul_self (D ⟨0, by omega⟩)
    exact ⟨hpsd, (posSemidef_schur_scalar_step (hlam _) hpsd).1⟩
  | succ j ih =>
    have hschur := (posSemidef_schur_scalar_step (hlam _) (ih (by omega) (by omega)).1).2
    have hdiag := cosmicDiagBlock_interior D lam (k := ⟨j + 1, hj⟩) (by simp) hk
    have hj0 : (⟨(⟨j + 1, hj⟩ : Fin N).1 - 1, by dsimp; omega⟩ : Fin (N - 1)) =
        ⟨j, by omega⟩ := Fin.ext (by simp)
    have hj1 : (⟨(⟨j + 1, hj⟩ : Fin N).1, by dsimp; omega⟩ : Fin (N - 1)) =
        ⟨j + 1, by omega⟩ := rfl
    have hsplit : cosmicLambda D lam ⟨j + 1, hj⟩ - lam ⟨j + 1, by omega⟩ • 1 =
        (D ⟨j + 1, hj⟩)ᵀ * D ⟨j + 1, hj⟩ + (lam ⟨j, by omega⟩ • 1 -
          (lam ⟨j, by omega⟩ ^ 2) • (cosmicLambda D lam ⟨j, by omega⟩)⁻¹) := by
      rw [cosmicLambda_succ, hdiag, hj0, hj1, add_smul]; abel
    have hpsd : (cosmicLambda D lam ⟨j + 1, hj⟩ - lam ⟨j + 1, by omega⟩ • 1).PosSemidef := by
      rw [hsplit]; exact (posSemidef_transpose_mul_self (D ⟨j + 1, hj⟩)).add hschur
    exact ⟨hpsd, (posSemidef_schur_scalar_step (hlam _) hpsd).1⟩

/-- Unconditional invertibility of every leading pivot `cosmicLambda D lam k` (`k.1 + 1 < N`) when
`∀ r, 0 < lam r`. -/
theorem isUnit_cosmicLambda_of_lt (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (k : Fin N) (hk : k.1 + 1 < N) : IsUnit (cosmicLambda D lam k) :=
  (posSemidef_cosmicLambda_sub_smul_one_and_posDef D hlam k hk).2.isUnit

/-- Unconditional positive semidefiniteness of the final COSMIC pivot `Λ_{N-1}` when `2 ≤ N` and
`∀ r, 0 < lam r`. -/
theorem posSemidef_cosmicLambda_last (hN : 2 ≤ N) (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    (cosmicLambda D lam ⟨N - 1, by omega⟩).PosSemidef := by
  have ih := posSemidef_cosmicLambda_sub_smul_one_and_posDef D hlam
    ⟨N - 2, by omega⟩ (by dsimp; omega)
  have hlast_eq : (⟨N - 1, by omega⟩ : Fin N) = ⟨(N - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hsplit : cosmicLambda D lam ⟨N - 1, by omega⟩ =
      (D ⟨N - 1, by omega⟩)ᵀ * D ⟨N - 1, by omega⟩ + (lam ⟨N - 2, by omega⟩ • 1 -
        (lam ⟨N - 2, by omega⟩ ^ 2) • (cosmicLambda D lam ⟨N - 2, by omega⟩)⁻¹) := by
    rw [hlast_eq, cosmicLambda_succ, ← hlast_eq, cosmicDiagBlock_last hN]; abel
  rw [hsplit]
  exact (posSemidef_transpose_mul_self (D ⟨N - 1, by omega⟩)).add
    (posSemidef_schur_scalar_step (hlam _) ih.1).2

private lemma unstackBlocks_cosmicLowerMat_mul_zero {β : Type*} (h0 : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (Y : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) :
    unstackBlocks (cosmicLowerMat D lam * Y) ⟨0, h0⟩ =
      cosmicLambda D lam ⟨0, h0⟩ * unstackBlocks Y ⟨0, h0⟩ := by
  ext z₁ j; rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨0, h0⟩ : Fin N), Matrix.mul_apply]
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [cosmicLowerMat_apply_same, unstackBlocks_apply]
  · intro l _ hl; exact Finset.sum_eq_zero fun w _ ↦ by
      rw [cosmicLowerMat_apply_eq_zero D lam (Ne.symm hl) (by dsimp; omega), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (⟨0, h0⟩ : Fin N)) hmem

private lemma unstackBlocks_cosmicLowerMat_mul_succ {β : Type*} (j : ℕ) (hj : j + 1 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (Y : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) :
    unstackBlocks (cosmicLowerMat D lam * Y) ⟨j + 1, hj⟩ =
      cosmicOffDiagBlock (p := p) (q := q) lam ⟨j, by omega⟩ * unstackBlocks Y ⟨j, by omega⟩ +
        cosmicLambda D lam ⟨j + 1, hj⟩ * unstackBlocks Y ⟨j + 1, hj⟩ := by
  ext z₁ col
  have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, hj⟩ := fun h ↦ by have := Fin.mk.inj h; omega
  rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ← Finset.sum_subset (s₁ := {(⟨j, by omega⟩ : Fin N), ⟨j + 1, hj⟩}) (Finset.subset_univ _),
    Finset.sum_pair hne, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  · congr 1
    · exact Finset.sum_congr rfl fun w _ ↦ by
        rw [cosmicLowerMat_apply_sub D lam ⟨j, by omega⟩ z₁ w, unstackBlocks_apply]
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [cosmicLowerMat_apply_same, unstackBlocks_apply]
  · intro l _ hl; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact Finset.sum_eq_zero fun w _ ↦ by
      rw [cosmicLowerMat_apply_eq_zero D lam (Ne.symm hl.2)
        (fun h ↦ hl.1 (Fin.ext (by dsimp at h ⊢; omega))), zero_mul]

private lemma unstackBlocks_cosmicUpperMat_mul_step {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) {k : Fin N} (hk : k.1 + 1 < N) :
    unstackBlocks (cosmicUpperMat D lam * C) k = unstackBlocks C k +
      ((cosmicLambda D lam k)⁻¹ * cosmicOffDiagBlock (p := p) (q := q) lam ⟨k.1, by omega⟩) *
        unstackBlocks C ⟨k.1 + 1, hk⟩ := by
  ext z₁ j
  have hkk' : k ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ← Finset.sum_subset (s₁ := {k, ⟨k.1 + 1, hk⟩}) (Finset.subset_univ _),
    Finset.sum_pair hkk', Matrix.add_apply]
  · congr 1
    · rw [← Matrix.one_mul (unstackBlocks C k), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [cosmicUpperMat_apply_same, unstackBlocks_apply]
    · rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun w _ ↦
        congr_arg (· * C (⟨k.1 + 1, hk⟩, w) j) (cosmicUpperMat_apply_sup D lam ⟨k.1, by omega⟩ z₁ w)
  · intro l _ hl; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact Finset.sum_eq_zero fun w _ ↦ by
      rw [cosmicUpperMat_apply_eq_zero D lam (Ne.symm hl.1)
        (fun h ↦ hl.2 (Fin.ext (by dsimp; omega))), zero_mul]

private lemma unstackBlocks_cosmicUpperMat_mul_last {β : Type*} (hN : 0 < N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) :
    unstackBlocks (cosmicUpperMat D lam * C) ⟨N - 1, by omega⟩ =
      unstackBlocks C ⟨N - 1, by omega⟩ := by
  ext z₁ j; rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N),
    ← Matrix.one_mul (unstackBlocks C ⟨N - 1, by omega⟩), Matrix.mul_apply]
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [cosmicUpperMat_apply_same, unstackBlocks_apply]
  · intro l _ hlk; exact Finset.sum_eq_zero fun w _ ↦ by
      rw [cosmicUpperMat_apply_eq_zero D lam (Ne.symm hlk) (by dsimp; omega), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N)) hmem

/-- Unconditional block $LU$ factorization `L * M = systemMat D lam` whenever `∀ r, 0 < lam r`. -/
theorem cosmicLowerMat_mul_cosmicUpperMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    cosmicLowerMat D lam * cosmicUpperMat D lam = systemMat D lam := by
  ext ⟨⟨i, hi⟩, z₁⟩ ⟨b, z₂⟩
  change (unstackBlocks (cosmicLowerMat D lam * cosmicUpperMat D lam) ⟨i, hi⟩) z₁ (b, z₂) =
    systemMat D lam (⟨i, hi⟩, z₁) (b, z₂)
  cases i with
  | zero =>
    rw [unstackBlocks_cosmicLowerMat_mul_zero hi D lam (cosmicUpperMat D lam), Matrix.mul_apply]
    simp_rw [unstackBlocks_apply]
    by_cases hb0 : b.1 = 0
    · rw [Fin.ext hb0 (b := ⟨0, hi⟩)]; simp_rw [cosmicUpperMat_apply_same]
      rw [← Matrix.mul_apply, Matrix.mul_one, cosmicLambda_zero, systemMat_apply_same]
    · by_cases hb1 : b.1 = 1
      · have h1N : 1 < N := by omega
        rw [Fin.ext hb1 (b := ⟨1, h1N⟩)]; simp_rw [cosmicUpperMat_apply_sup D lam ⟨0, by omega⟩]
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_cosmicLambda_of_lt D hlam ⟨0, hi⟩ h1N)
        rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        exact (systemMat_apply_succ_right D lam ⟨0, by omega⟩ z₁ z₂).symm
      · have hne : (⟨0, hi⟩ : Fin N) ≠ b := fun h ↦ hb0 (congr_arg Fin.val h).symm
        rw [systemMat_apply_eq_zero D lam hne (by dsimp; omega) (by dsimp; omega)]
        exact Finset.sum_eq_zero fun w _ ↦ by
          rw [cosmicUpperMat_apply_eq_zero D lam hne (by dsimp; omega), mul_zero]
  | succ j =>
    rw [unstackBlocks_cosmicLowerMat_mul_succ j hi D lam (cosmicUpperMat D lam), Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [unstackBlocks_apply]
    by_cases hbj : b.1 = j
    · have hne : (⟨j + 1, hi⟩ : Fin N) ≠ ⟨j, by omega⟩ := fun h ↦ by have := Fin.mk.inj h; omega
      rw [Fin.ext hbj (b := ⟨j, by omega⟩)]; simp_rw [cosmicUpperMat_apply_same,
        cosmicUpperMat_apply_eq_zero D lam hne (by dsimp; omega), mul_zero,
        Finset.sum_const_zero, add_zero, ← Matrix.mul_apply, Matrix.mul_one]
      exact (systemMat_apply_succ_left D lam ⟨j, by omega⟩ z₁ z₂).symm
    · by_cases hbj1 : b.1 = j + 1
      · rw [Fin.ext hbj1 (b := ⟨j + 1, hi⟩)]
        simp_rw [cosmicUpperMat_apply_sup D lam ⟨j, by omega⟩, cosmicUpperMat_apply_same]
        rw [← Matrix.mul_apply, ← Matrix.mul_assoc, ← cosmicOmega_def, ← Matrix.mul_apply,
          Matrix.mul_one, systemMat_apply_same, cosmicLambda_succ, cosmicOmega_eq_smul_inv]
        simp [add_sub_cancel]
      · by_cases hbj2 : b.1 = j + 2
        · have hj2 : j + 2 < N := by omega
          have hne0 : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 2, hj2⟩ :=
            fun h ↦ by have := Fin.mk.inj h; omega
          rw [Fin.ext hbj2 (b := ⟨j + 2, hj2⟩)]
          simp_rw [cosmicUpperMat_apply_eq_zero D lam hne0 (by dsimp; omega), mul_zero,
            Finset.sum_const_zero, zero_add, cosmicUpperMat_apply_sup D lam ⟨j + 1, by omega⟩]
          have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
            (isUnit_cosmicLambda_of_lt D hlam ⟨j + 1, hi⟩ hj2)
          rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
          exact (systemMat_apply_succ_right D lam ⟨j + 1, by omega⟩ z₁ z₂).symm
        · have hne0 : (⟨j, by omega⟩ : Fin N) ≠ b := fun h ↦ hbj (congr_arg Fin.val h).symm
          have hne1 : (⟨j + 1, hi⟩ : Fin N) ≠ b := fun h ↦ hbj1 (congr_arg Fin.val h).symm
          rw [systemMat_apply_eq_zero D lam hne1 (by dsimp; omega) (by dsimp; omega)]
          simp_rw [cosmicUpperMat_apply_eq_zero D lam hne0 (by dsimp; omega),
            cosmicUpperMat_apply_eq_zero D lam hne1 (by dsimp; omega), mul_zero,
            Finset.sum_const_zero, add_zero]

/-- Determinant of `cosmicLowerMat D lam` equals `∏ k, (cosmicLambda D lam k).det`. -/
theorem det_cosmicLowerMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    (cosmicLowerMat D lam).det = ∏ k : Fin N, (cosmicLambda D lam k).det := by
  have htri : (cosmicLowerMat D lam).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    rintro ⟨a, z₁⟩ ⟨b, z₂⟩ hlt; change a < b at hlt
    exact cosmicLowerMat_apply_eq_zero D lam (ne_of_lt hlt) (by omega) z₁ z₂
  rw [htri.det_fintype]; refine Fintype.prod_equiv OrderDual.ofDual _ _ fun b ↦ ?_
  let e : { i : Fin N × (Fin p ⊕ Fin q) // (OrderDual.toDual ∘ Prod.fst) i = b } ≃
      Fin p ⊕ Fin q :=
    { toFun := fun i ↦ i.1.2
      invFun := fun z ↦ ⟨(OrderDual.ofDual b, z), rfl⟩
      left_inv := by
        rintro ⟨⟨k', z⟩, hk⟩; exact Subtype.ext (Prod.ext (congr_arg OrderDual.ofDual hk.symm) rfl)
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1; ext z₁ z₂; simp [e, Matrix.toSquareBlock_def, cosmicLowerMat_apply_same]

/-- Determinant of `cosmicUpperMat D lam` equals `1`. -/
theorem det_cosmicUpperMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    (cosmicUpperMat D lam).det = 1 := by
  have htri : (cosmicUpperMat D lam).BlockTriangular Prod.fst := by
    rintro ⟨a, z₁⟩ ⟨b, z₂⟩ hlt; change b < a at hlt
    exact cosmicUpperMat_apply_eq_zero D lam (ne_of_gt hlt) (by omega) z₁ z₂
  rw [htri.det_fintype]; refine Finset.prod_eq_one fun k _ ↦ ?_
  let e : { i : Fin N × (Fin p ⊕ Fin q) // i.1 = k } ≃ Fin p ⊕ Fin q :=
    { toFun := fun i ↦ i.1.2
      invFun := fun z ↦ ⟨(k, z), rfl⟩
      left_inv := by rintro ⟨⟨k', z⟩, hk⟩; exact Subtype.ext (Prod.ext hk.symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e,
    show Matrix.reindex e e ((cosmicUpperMat D lam).toSquareBlock Prod.fst k) =
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) by
      ext z₁ z₂; simp [e, Matrix.toSquareBlock_def, cosmicUpperMat_apply_same], Matrix.det_one]

/-- Unconditional invertibility of `cosmicUpperMat D lam`. -/
theorem isUnit_cosmicUpperMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) : IsUnit (cosmicUpperMat D lam) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_cosmicUpperMat]; exact isUnit_one

/-- Unconditional determinant product formula
`(systemMat D lam).det = ∏ k, (cosmicLambda D lam k).det` when `∀ r, 0 < lam r`. -/
theorem det_systemMat_eq_prod_cosmicLambda (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    (systemMat D lam).det = ∏ k : Fin N, (cosmicLambda D lam k).det := by
  rw [← cosmicLowerMat_mul_cosmicUpperMat D hlam, Matrix.det_mul, det_cosmicLowerMat,
    det_cosmicUpperMat, mul_one]

/-- Every COSMIC pivot is invertible iff `systemMat D lam` is invertible
(under `∀ r, 0 < lam r`). -/
theorem isUnit_systemMat_iff_forall_isUnit_cosmicLambda
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    (∀ k : Fin N, IsUnit (cosmicLambda D lam k)) ↔ IsUnit (systemMat D lam) := by
  simp_rw [Matrix.isUnit_iff_isUnit_det]
  rw [det_systemMat_eq_prod_cosmicLambda D hlam, IsUnit.prod_univ_iff]

private lemma posDef_of_posSemidef_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hpsd : A.PosSemidef) (hunit : IsUnit A) : A.PosDef := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  have hnn : 0 ≤ dotProduct v (A *ᵥ v) := by simpa using hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun hzero ↦ hv ?_
  have hmv : A *ᵥ v = 0 := (dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero hpsd).mp hzero.symm
  rw [← one_mulVec v, ← Matrix.nonsing_inv_mul _ hdet, ← mulVec_mulVec, hmv, mulVec_zero]

/-- Every COSMIC pivot is positive definite iff `systemMat D lam` is positive definite
(under `∀ r, 0 < lam r`). -/
theorem posDef_systemMat_iff_forall_posDef_cosmicLambda
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    (∀ k : Fin N, (cosmicLambda D lam k).PosDef) ↔ (systemMat D lam).PosDef := by
  refine ⟨fun hpd ↦ ?_, fun hpd k ↦ ?_⟩
  · have hunit := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mp fun k ↦ (hpd k).isUnit
    exact posDef_of_posSemidef_of_isUnit (posSemidef_systemMat D fun r ↦ le_of_lt (hlam r)) hunit
  · have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hbt_pd : (Matrix.blockTridiag
        (fun j : Fin ((N - 1) + 1) ↦ cosmicDiagBlock D lam ⟨j.1, by omega⟩)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam)).PosDef := by
      rw [← systemMat_submatrix_cosmicBlockEquiv hN D lam]
      exact hpd.submatrix (cosmicBlockEquiv N p q hN).injective
    rw [show k = ⟨(⟨k.1, by omega⟩ : Fin ((N - 1) + 1)).1, by omega⟩ from Fin.ext rfl,
      cosmicLambda_eq_blockTridiagSchur hN]
    exact Matrix.posDef_blockTridiagSchur hbt_pd ⟨k.1, by omega⟩

/-- Equivalence between invertibility and positive definiteness of `systemMat D lam` when
`∀ r, 0 < lam r`. -/
theorem isUnit_systemMat_iff_posDef_systemMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r) :
    IsUnit (systemMat D lam) ↔ (systemMat D lam).PosDef :=
  ⟨fun hunit ↦
      posDef_of_posSemidef_of_isUnit (posSemidef_systemMat D fun r ↦ le_of_lt (hlam r)) hunit,
    fun hpd ↦ hpd.isUnit⟩

/-- Invertibility of every diagonal block `cosmicDiagBlock D lam k` when `∀ r, 0 < lam r` and
`IsUnit (systemMat D lam)`. -/
theorem isUnit_cosmicDiagBlock_of_isUnit_systemMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam)) (k : Fin N) : IsUnit (cosmicDiagBlock D lam k) := by
  rcases le_or_gt 2 N with hN | hN
  · exact (posDef_cosmicDiagBlock hN D hlam k).isUnit
  · have := k.isLt; have hN1 : N = 1 := by omega
    subst hN1; rw [Fin.eq_zero k, show (0 : Fin 1) = ⟨0, Nat.one_pos⟩ from rfl,
      ← cosmicLambda_zero Nat.one_pos D lam]
    exact (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit ⟨0, Nat.one_pos⟩

/-- Exactness of the COSMIC forward pass: `L * stackBlocks Y = Θ` whenever `∀ r, 0 < lam r` and
`IsUnit (systemMat D lam)`. -/
theorem cosmicLowerMat_mul_stackBlocks_cosmicY (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    cosmicLowerMat D lam * stackBlocks (cosmicY D Xnext lam) = stackedRHS D Xnext := by
  have hpivot := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit
  rw [← stackBlocks_unstackBlocks (cosmicLowerMat D lam * stackBlocks (cosmicY D Xnext lam)),
    ← stackBlocks_unstackBlocks (stackedRHS D Xnext)]
  congr 1; ext ⟨j, hj⟩ z col; rw [unstackBlocks_stackedRHS]
  cases j with
  | zero =>
    rw [unstackBlocks_cosmicLowerMat_mul_zero hj, unstackBlocks_stackBlocks, cosmicY_zero hj,
      ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpivot ⟨0, hj⟩)),
      Matrix.one_mul]
  | succ j =>
    rw [unstackBlocks_cosmicLowerMat_mul_succ j hj, unstackBlocks_stackBlocks,
      unstackBlocks_stackBlocks, cosmicY_succ, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpivot ⟨j + 1, hj⟩)),
      Matrix.one_mul, cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul]
    simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]

/-- Unconditional exactness of the COSMIC backward pass: `M * C^* = stackBlocks Y`. -/
theorem cosmicUpperMat_mul_cosmicAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicUpperMat D lam * cosmicAlg D Xnext lam = stackBlocks (cosmicY D Xnext lam) := by
  rw [← stackBlocks_unstackBlocks (cosmicUpperMat D lam * cosmicAlg D Xnext lam)]
  congr 1; ext k z col
  by_cases hk : k.1 + 1 < N
  · rw [unstackBlocks_cosmicUpperMat_mul_step D lam (cosmicAlg D Xnext lam) hk]
    simp_rw [unstackBlocks_cosmicAlg]
    rw [cosmicBlock_step D Xnext lam hk, cosmicOffDiagBlock_def, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul]; simp
  · have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hk_lt := k.isLt
    rw [show k = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      unstackBlocks_cosmicUpperMat_mul_last hN, unstackBlocks_cosmicAlg, cosmicBlock_last hN]

/-- Combined block-$LU$ equation `L * (M * C^*) = Θ` whenever `∀ r, 0 < lam r` and
`IsUnit (systemMat D lam)`. -/
theorem cosmicLowerMat_mul_cosmicUpperMat_mul_cosmicAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam)) :
    cosmicLowerMat D lam * (cosmicUpperMat D lam * cosmicAlg D Xnext lam) = stackedRHS D Xnext := by
  rw [cosmicUpperMat_mul_cosmicAlg, cosmicLowerMat_mul_stackBlocks_cosmicY D Xnext hlam hunit]

/-- Exact solution of the normal equations `systemMat D lam * cosmicAlg = stackedRHS D Xnext`. -/
theorem systemMat_mul_cosmicAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    systemMat D lam * cosmicAlg D Xnext lam = stackedRHS D Xnext := by
  rw [← cosmicLowerMat_mul_cosmicUpperMat D hlam, Matrix.mul_assoc,
    cosmicLowerMat_mul_cosmicUpperMat_mul_cosmicAlg D Xnext hlam hunit]

/-- Vanishing gradient `costGrad ... cosmicAlg = 0` under `∀ r, 0 < lam r` and
`IsUnit (systemMat D lam)`. -/
theorem costGrad_cosmicAlg_eq_zero (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    costGrad (blockDataMat D) (stackedNextState Xnext) lam (cosmicAlg D Xnext lam) = 0 := by
  rw [costGrad_eq_normalMat_mul_sub, ← systemMat_eq_normalMat,
    transpose_blockDataMat_mul_stackedNextState, systemMat_mul_cosmicAlg D Xnext hlam hunit,
    sub_self]

/-- Closed-form matrix-inverse identity `cosmicAlg = (systemMat D lam)⁻¹ * stackedRHS D Xnext`. -/
theorem cosmicAlg_eq_inv_systemMat_mul_stackedRHS (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    cosmicAlg D Xnext lam = (systemMat D lam)⁻¹ * stackedRHS D Xnext := by
  have hunit' : IsUnit (normalMat (blockDataMat D) lam) := by simpa using hunit
  have h := (normalMat_mul_eq_iff_eq_inv_mul (X' := stackedNextState Xnext) hunit'
    (cosmicAlg D Xnext lam)).mp (by
      rw [← systemMat_eq_normalMat, transpose_blockDataMat_mul_stackedNextState]
      exact systemMat_mul_cosmicAlg D Xnext hlam hunit)
  rwa [← systemMat_eq_normalMat, transpose_blockDataMat_mul_stackedNextState] at h

/-- Global optimality characterization: `C` minimizes `costWithSum` iff `C = cosmicAlg`. -/
theorem isMinOn_costWithSum_univ_iff_eq_cosmicAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum (blockDataMat D) (stackedNextState Xnext) lam) Set.univ C ↔
      C = cosmicAlg D Xnext lam := by
  have hnn : ∀ r : Fin (N - 1), 0 ≤ lam r := fun r ↦ le_of_lt (hlam r)
  have hunit' : IsUnit (normalMat (blockDataMat D) lam) := by simpa using hunit
  rw [isMinOn_costWithSum_univ_iff_eq_inv_mul (stackedNextState Xnext) hnn hunit' C,
    ← systemMat_eq_normalMat, transpose_blockDataMat_mul_stackedNextState,
    cosmicAlg_eq_inv_systemMat_mul_stackedRHS D Xnext hlam hunit]

end CosmicLUAndOptimality

end Papers.arxiv_2112_04355
