module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2107_00384.ForwardJacobian

/-!
# Stacked Real Gauss–Newton Operators, Subproblem Decoupling, and Normal Equations

This module formalizes the real-stacked FDEM residual and Jacobian operators, the columnwise
`Σ`-subproblem decoupling, and the open-orthant Fréchet derivatives, positive-definite Gram
matrix, full column rank, and Gauss–Newton normal equations for A. Buccini and P. Díaz de Alba,
*A variational non-linear constrained model for the inversion of FDEM data*
(`paper.tex`, Section 4.1).

Constrained least-squares minimization, the truncated Paige–Saunders GSVD step, and the
open-orthant Armijo–Goldstein line-search guarantees are formalized in
`Papers.«arxiv-2107.00384».TruncatedGSVD`.

## Main declarations

* **Stacked real residual and Jacobian operators**:
  `realStack`, `realStackCLM`, `realStackMatrix`,
  `fdemRealVec`, `fdemRealResidual`,
  `fdemRealJacobian`, `augmentedVec`,
  `augmentedResidual`,
  `erratum_augmentedResidual_sub_missing_sqrt_beta`,
  `augmentedJacobian`, `augmentedRowDim`, `augmentedRowEquiv`,
  `augmentedJacobianFin`, `augmentedResidualFin`.
* **Columnwise `Σ`-subproblem decoupling**:
  `fdem_sigma_subproblem_decoupling`,
  `fdem_sigma_subproblem_isMin_iff_cols`.
* **Open-orthant derivatives, normal equations, and full rank**:
  `hasFDerivAt_fdemRealResidual_of_pos`,
  `hasFDerivAt_augmentedResidual_of_pos`,
  `hasFDerivAt_half_euclidNormSq_augmentedResidual_of_pos`,
  `augmentedJacobian_transpose_mul_self_eq`,
  `posDef_augmentedJacobian_transpose_mul_self`,
  `isUnit_augmentedJacobian_transpose_mul_self`,
  `rank_augmentedJacobian_eq`,
  `isLeastSquaresSol_augmentedJacobian_iff_normalEq`,
  `existsUnique_leastSquares_augmentedJacobian`.

## Source correspondence

* `paper.tex`:
  - `\label{eq:Sigma_sub}`: `fdem_sigma_subproblem_decoupling`,
    `fdem_sigma_subproblem_isMin_iff_cols`, `augmentedVec`,
    `augmentedResidual`,
    `erratum_augmentedResidual_sub_missing_sqrt_beta`,
    `euclidNormSq_augmentedResidual`.
  - `\label{minimization}`, `\label{gaussnewt}`, `\label{leastsquaresnew}`, `\label{jacobian}`:
    `realStack`, `realStackMatrix`, `fdemRealVec`,
    `fdemRealResidual`, `fdemRealJacobian`,
    `augmentedJacobian`, `augmentedRowDim`, `augmentedRowEquiv`,
    `augmentedJacobianFin`, `augmentedResidualFin`,
    `hasFDerivAt_fdemRealResidual_of_pos`,
    `hasFDerivAt_augmentedResidual_of_pos`,
    `hasFDerivAt_half_euclidNormSq_augmentedResidual_of_pos`,
    `augmentedJacobian_transpose_mul_self_eq`,
    `posDef_augmentedJacobian_transpose_mul_self`,
    `isUnit_augmentedJacobian_transpose_mul_self`,
    `rank_augmentedJacobian_eq`,
    `isLeastSquaresSol_augmentedJacobian_iff_normalEq`,
    `existsUnique_leastSquares_augmentedJacobian`.

## Formalization notes

* **Residual display missing `√β` scaling**:
  `paper.tex` line 430 writes the unscaled vector `[b_j^δ; ξ_j^(k)]`
  before equating it on line 432 to `[M(σ) - b_j^δ; √β (σ - ξ_j^(k))]`; omitting `√β` on `ξ_j^(k)`
  yields a distinct vector whenever `0 ≤ β`, `β ≠ 1`, and `ξ ≠ 0`
  (`erratum_augmentedResidual_sub_missing_sqrt_beta`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Stacked real residual and Jacobian operators -/

section StackedOperators

/-- Stack real and imaginary parts of a complex vector `v : ι → ℂ` into `(ι ⊕ ι) → ℝ`. -/
def realStack {ι : Type*} (v : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun p ↦ (v p).re) (fun p ↦ (v p).im)

/-- Definitional unfolding of `realStack`. -/
theorem realStack_def {ι : Type*} (v : ι → ℂ) :
    realStack v = Sum.elim (fun p ↦ (v p).re) (fun p ↦ (v p).im) := rfl

@[simp, grind =]
theorem realStack_inl {ι : Type*} (v : ι → ℂ) (p : ι) :
    realStack v (Sum.inl p) = (v p).re := rfl

@[simp, grind =]
theorem realStack_inr {ι : Type*} (v : ι → ℂ) (p : ι) :
    realStack v (Sum.inr p) = (v p).im := rfl

@[simp]
theorem realStack_zero {ι : Type*} : realStack (0 : ι → ℂ) = 0 := by
  ext (p | p) <;> simp

/-- Additivity of `realStack`. -/
theorem realStack_add {ι : Type*} (u v : ι → ℂ) :
    realStack (u + v) = realStack u + realStack v := by
  ext (p | p) <;> simp

/-- Subtractivity of `realStack`. -/
theorem realStack_sub {ι : Type*} (u v : ι → ℂ) :
    realStack (u - v) = realStack u - realStack v := by
  ext (p | p) <;> simp

/-- Real scalar compatibility of `realStack`. -/
theorem realStack_smul {ι : Type*} (c : ℝ) (v : ι → ℂ) :
    realStack (c • v) = c • realStack v := by
  ext (p | p) <;> simp [Complex.real_smul]

/-- The squared Euclidean norm of `realStack v` equals `complexEuclidNormSq v`. -/
theorem euclidNormSq_realStack_eq_complexEuclidNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    euclidNormSq (realStack v) = complexEuclidNormSq v := by
  rw [euclidNormSq_def, complexEuclidNormSq_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [realStack_inl, realStack_inr, Complex.normSq_apply, sq, sq]

/-- Global continuity of `realStack`. -/
@[fun_prop]
theorem continuous_realStack {ι : Type*} : Continuous (realStack : (ι → ℂ) → ι ⊕ ι → ℝ) := by
  refine continuous_pi fun p ↦ ?_
  rcases p with p | p
  · exact Complex.continuous_re.comp (continuous_apply p)
  · exact Complex.continuous_im.comp (continuous_apply p)

/-- `realStack` bundled as an `ℝ`-continuous linear map `(ι → ℂ) →L[ℝ] (ι ⊕ ι → ℝ)`. -/
def realStackCLM (ι : Type*) : (ι → ℂ) →L[ℝ] ι ⊕ ι → ℝ where
  toFun := realStack
  map_add' := realStack_add
  map_smul' := realStack_smul
  cont := continuous_realStack

/-- Definitional unfolding of `realStackCLM`. -/
theorem realStackCLM_def (ι : Type*) :
    (realStackCLM ι : (ι → ℂ) → ι ⊕ ι → ℝ) = realStack := rfl

@[simp, grind =]
theorem realStackCLM_apply {ι : Type*} (v : ι → ℂ) : realStackCLM ι v = realStack v := rfl

/-- Fréchet derivative of `realStack` is `realStackCLM`. -/
theorem hasFDerivAt_realStack {ι : Type*} (v : ι → ℂ) :
    HasFDerivAt (realStack : (ι → ℂ) → ι ⊕ ι → ℝ) (realStackCLM ι) v :=
  (realStackCLM ι).hasFDerivAt

/-- Stack real and imaginary parts of a complex matrix `A : Matrix ι κ ℂ` vertically. -/
def realStackMatrix {ι κ : Type*} (A : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) κ ℝ :=
  Matrix.of fun p j ↦ Sum.elim (fun i ↦ (A i j).re) (fun i ↦ (A i j).im) p

/-- Definitional unfolding of `realStackMatrix`. -/
theorem realStackMatrix_def {ι κ : Type*} (A : Matrix ι κ ℂ) :
    realStackMatrix A =
      Matrix.of fun p j ↦ Sum.elim (fun i ↦ (A i j).re) (fun i ↦ (A i j).im) p := rfl

@[simp, grind =]
theorem realStackMatrix_inl {ι κ : Type*} (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    realStackMatrix A (Sum.inl i) j = (A i j).re := rfl

@[simp, grind =]
theorem realStackMatrix_inr {ι κ : Type*} (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    realStackMatrix A (Sum.inr i) j = (A i j).im := rfl

/-- Real matrix-vector multiplication by `realStackMatrix A` equals `realStack` of the complex
matrix-vector product on real vectors. -/
theorem realStackMatrix_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (δσ : κ → ℝ) :
    realStackMatrix A *ᵥ δσ = realStack (A.mulVec (fun j ↦ (δσ j : ℂ))) := by
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct]

/-- Real-stacked forward operator `M̃(σ)` for an FDEM survey configuration `cfg`. -/
def fdemRealVec (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) : MeasIdx cfg ⊕ MeasIdx cfg → ℝ :=
  realStack (fdemVec cfg σ)

/-- Definitional unfolding of `fdemRealVec`. -/
theorem fdemRealVec_def (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) :
    fdemRealVec cfg σ = realStack (fdemVec cfg σ) := rfl

@[simp, grind =]
theorem fdemRealVec_inl (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) (p : MeasIdx cfg) :
    fdemRealVec cfg σ (Sum.inl p) = (fdemVec cfg σ p).re := rfl

@[simp, grind =]
theorem fdemRealVec_inr (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) (p : MeasIdx cfg) :
    fdemRealVec cfg σ (Sum.inr p) = (fdemVec cfg σ p).im := rfl

/-- Global continuity of `fdemRealVec`. -/
@[fun_prop]
theorem continuous_fdemRealVec (cfg : FDEMDevice) : Continuous (fdemRealVec cfg) :=
  continuous_realStack.comp (continuous_fdemVec cfg)

/-- Real-stacked FDEM residual `r̃(σ) = M̃(σ) - realStack bδ`. -/
def fdemRealResidual (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (σ : Fin cfg.n → ℝ) :
    MeasIdx cfg ⊕ MeasIdx cfg → ℝ :=
  fdemRealVec cfg σ - realStack bδ

/-- Definitional unfolding of `fdemRealResidual`. -/
theorem fdemRealResidual_def (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (σ : Fin cfg.n → ℝ) :
    fdemRealResidual cfg bδ σ = fdemRealVec cfg σ - realStack bδ := rfl

@[simp, grind =]
theorem fdemRealResidual_inl (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg) :
    fdemRealResidual cfg bδ σ (Sum.inl p) = (fdemVec cfg σ p).re - (bδ p).re := rfl

@[simp, grind =]
theorem fdemRealResidual_inr (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg) :
    fdemRealResidual cfg bδ σ (Sum.inr p) = (fdemVec cfg σ p).im - (bδ p).im := rfl

/-- Real-stacked residual equals `realStack` of the complex residual `fdemVec cfg σ - bδ`. -/
theorem fdemRealResidual_eq_realStack (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    (σ : Fin cfg.n → ℝ) :
    fdemRealResidual cfg bδ σ = realStack (fdemVec cfg σ - bδ) := by
  rw [fdemRealResidual_def, fdemRealVec_def, realStack_sub]

/-- Real-stacked FDEM Jacobian `J̃(σ)`. -/
def fdemRealJacobian (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) :
    Matrix (MeasIdx cfg ⊕ MeasIdx cfg) (Fin cfg.n) ℝ :=
  realStackMatrix (fdemJacobian cfg σ)

/-- Definitional unfolding of `fdemRealJacobian`. -/
theorem fdemRealJacobian_def (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) :
    fdemRealJacobian cfg σ = realStackMatrix (fdemJacobian cfg σ) := rfl

@[simp, grind =]
theorem fdemRealJacobian_inl (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg) (j : Fin cfg.n) :
    fdemRealJacobian cfg σ (Sum.inl p) j = (fdemJacobian cfg σ p j).re := rfl

@[simp, grind =]
theorem fdemRealJacobian_inr (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg) (j : Fin cfg.n) :
    fdemRealJacobian cfg σ (Sum.inr p) j = (fdemJacobian cfg σ p j).im := rfl

/-- Continuity of `fdemRealJacobian cfg` on the open positive orthant `colConePos cfg.n`. -/
theorem continuousOn_fdemRealJacobian (cfg : FDEMDevice) :
    ContinuousOn (fdemRealJacobian cfg) (colConePos cfg.n) := by
  refine continuousOn_pi.mpr fun p ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hcomp := (continuous_apply j).comp_continuousOn
    ((continuous_apply (match p with | Sum.inl i => i | Sum.inr i => i)).comp_continuousOn
      (continuousOn_fdemJacobian cfg))
  rcases p with i | i
  · exact Complex.continuous_re.comp_continuousOn hcomp
  · exact Complex.continuous_im.comp_continuousOn hcomp

/-- Augmented real forward vector `M̂(σ) = [M̃(σ); √β σ]` for `0 ≤ β`. -/
def augmentedVec (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    (MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n → ℝ :=
  Sum.elim (fdemRealVec cfg σ) (Real.sqrt β • σ)

/-- Definitional unfolding of `augmentedVec`. -/
theorem augmentedVec_def (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedVec cfg β σ = Sum.elim (fdemRealVec cfg σ) (Real.sqrt β • σ) := rfl

@[simp, grind =]
theorem augmentedVec_inl (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg ⊕ MeasIdx cfg) :
    augmentedVec cfg β σ (Sum.inl p) = fdemRealVec cfg σ p := rfl

@[simp, grind =]
theorem augmentedVec_inr (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) (k : Fin cfg.n) :
    augmentedVec cfg β σ (Sum.inr k) = Real.sqrt β * σ k := rfl

/-- Augmented residual `r̂(σ) = [r̃(σ); √β (σ - ξ)]`. -/
def augmentedResidual (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) : (MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n → ℝ :=
  Sum.elim (fdemRealResidual cfg bδ σ) (Real.sqrt β • (σ - ξ))

/-- Definitional unfolding of `augmentedResidual`. -/
theorem augmentedResidual_def (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedResidual cfg bδ ξ β σ =
      Sum.elim (fdemRealResidual cfg bδ σ) (Real.sqrt β • (σ - ξ)) := rfl

@[simp, grind =]
theorem augmentedResidual_inl (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) (p : MeasIdx cfg ⊕ MeasIdx cfg) :
    augmentedResidual cfg bδ ξ β σ (Sum.inl p) = fdemRealResidual cfg bδ σ p := rfl

@[simp, grind =]
theorem augmentedResidual_inr (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) (k : Fin cfg.n) :
    augmentedResidual cfg bδ ξ β σ (Sum.inr k) = Real.sqrt β * (σ k - ξ k) := rfl

/-- `augmentedResidual` equals `augmentedVec cfg β σ - [realStack bδ; √β ξ]`. -/
theorem augmentedResidual_eq_sub (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedResidual cfg bδ ξ β σ =
      augmentedVec cfg β σ - Sum.elim (realStack bδ) (Real.sqrt β • ξ) := by
  ext (p | k)
  · simp [fdemRealResidual_def]
  · simp; ring

/-- Omitting the scaling factor `√β` on `ξ` in `M̂(σ) - [realStack bδ; ξ]` yields a vector
distinct from `augmentedResidual cfg bδ ξ β σ` whenever `0 ≤ β`, `β ≠ 1`, and `ξ ≠ 0`. -/
theorem erratum_augmentedResidual_sub_missing_sqrt_beta (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) {ξ : Fin cfg.n → ℝ} (hξ : ξ ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≠ 1) (σ : Fin cfg.n → ℝ) :
    augmentedVec cfg β σ - Sum.elim (realStack bδ) ξ ≠ augmentedResidual cfg bδ ξ β σ := by
  intro heq
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hξ
  have hrow := congrFun heq (Sum.inr k)
  simp only [Pi.sub_apply, augmentedVec_inr, Sum.elim_inr, augmentedResidual_inr] at hrow
  have hmul0 : (Real.sqrt β - 1) * ξ k = 0 := by linarith
  have hsqrt : Real.sqrt β = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hk)
  have hsq := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt hβ, one_pow] at hsq
  exact hβ1 hsq

/-- Half squared Euclidean norm of `augmentedResidual` for `0 ≤ β`. -/
theorem euclidNormSq_augmentedResidual (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    (ξ : Fin cfg.n → ℝ) {β : ℝ} (hβ : 0 ≤ β) (σ : Fin cfg.n → ℝ) :
    (1 / 2 : ℝ) * euclidNormSq (augmentedResidual cfg bδ ξ β σ) =
      (1 / 2 : ℝ) * complexEuclidNormSq (fdemVec cfg σ - bδ) +
        (β / 2) * euclidNormSq (σ - ξ) := by
  rw [euclidNormSq_def, Fintype.sum_sum_type]
  have h1 : ∑ p : MeasIdx cfg ⊕ MeasIdx cfg,
      augmentedResidual cfg bδ ξ β σ (Sum.inl p) ^ 2 =
      complexEuclidNormSq (fdemVec cfg σ - bδ) := by
    rw [← euclidNormSq_realStack_eq_complexEuclidNormSq, ← fdemRealResidual_eq_realStack,
      euclidNormSq_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [augmentedResidual_inl]
  have h2 : ∑ k : Fin cfg.n, augmentedResidual cfg bδ ξ β σ (Sum.inr k) ^ 2 =
      β * euclidNormSq (σ - ξ) := by
    rw [euclidNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [augmentedResidual_inr, mul_pow, Real.sq_sqrt hβ, Pi.sub_apply]
  rw [h1, h2]
  ring

/-- Augmented real Jacobian `Ĵ(σ) = [J̃(σ); √β I]`. -/
def augmentedJacobian (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    Matrix ((MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n) (Fin cfg.n) ℝ :=
  Matrix.of fun p j ↦
    Sum.elim (fun i ↦ fdemRealJacobian cfg σ i j) (fun k ↦ if k = j then Real.sqrt β else 0) p

/-- Definitional unfolding of `augmentedJacobian`. -/
theorem augmentedJacobian_def (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedJacobian cfg β σ = Matrix.of fun p j ↦
      Sum.elim (fun i ↦ fdemRealJacobian cfg σ i j)
        (fun k ↦ if k = j then Real.sqrt β else 0) p := rfl

@[simp, grind =]
theorem augmentedJacobian_inl (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ)
    (i : MeasIdx cfg ⊕ MeasIdx cfg) (j : Fin cfg.n) :
    augmentedJacobian cfg β σ (Sum.inl i) j = fdemRealJacobian cfg σ i j := rfl

@[simp, grind =]
theorem augmentedJacobian_inr (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ)
    (k j : Fin cfg.n) :
    augmentedJacobian cfg β σ (Sum.inr k) j = if k = j then Real.sqrt β else 0 := rfl

/-- Continuity of `augmentedJacobian cfg β` on the open positive orthant `colConePos cfg.n`. -/
theorem continuousOn_augmentedJacobian (cfg : FDEMDevice) (β : ℝ) :
    ContinuousOn (augmentedJacobian cfg β) (colConePos cfg.n) := by
  refine continuousOn_pi.mpr fun p ↦ continuousOn_pi.mpr fun j ↦ ?_
  rcases p with i | k
  · exact (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn (continuousOn_fdemRealJacobian cfg))
  · exact continuousOn_const

/-- Total row count `4 * mρ * mh * mω + n` of the real-stacked augmented residual and augmented
Jacobian (`2m + n` with `m = 2 mρ mh mω`). -/
def augmentedRowDim (cfg : FDEMDevice) : ℕ := 4 * cfg.mρ * cfg.mh * cfg.mω + cfg.n

/-- Definitional unfolding of `augmentedRowDim`. -/
theorem augmentedRowDim_def (cfg : FDEMDevice) :
    augmentedRowDim cfg = 4 * cfg.mρ * cfg.mh * cfg.mω + cfg.n := rfl

/-- Canonical block-preserving bijection between `Fin (augmentedRowDim cfg)` and the stacked row
index `(MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n`. -/
def augmentedRowEquiv (cfg : FDEMDevice) :
    Fin (augmentedRowDim cfg) ≃ (MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n :=
  let eMeas : MeasIdx cfg ≃ Fin (2 * (cfg.mρ * (cfg.mh * cfg.mω))) :=
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      ((Equiv.prodCongr (Equiv.refl (Fin cfg.mρ)) finProdFinEquiv).trans
        finProdFinEquiv)).trans finProdFinEquiv
  let eData : MeasIdx cfg ⊕ MeasIdx cfg ≃
      Fin (2 * (cfg.mρ * (cfg.mh * cfg.mω)) + 2 * (cfg.mρ * (cfg.mh * cfg.mω))) :=
    (Equiv.sumCongr eMeas eMeas).trans finSumFinEquiv
  ((Equiv.sumCongr eData (Equiv.refl (Fin cfg.n))).trans
    (finSumFinEquiv.trans (finCongr (by rw [augmentedRowDim_def]; ring)))).symm

/-- `Fin`-row-indexed augmented Jacobian `Ĵ(σ) ∈ ℝ^{(4 mρ mh mω + n) × n}` obtained from
`augmentedJacobian cfg β σ` along `augmentedRowEquiv cfg`. -/
def augmentedJacobianFin (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    Matrix (Fin (augmentedRowDim cfg)) (Fin cfg.n) ℝ :=
  (augmentedJacobian cfg β σ).submatrix (augmentedRowEquiv cfg) id

/-- Definitional unfolding of `augmentedJacobianFin`. -/
theorem augmentedJacobianFin_def (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedJacobianFin cfg β σ =
      (augmentedJacobian cfg β σ).submatrix (augmentedRowEquiv cfg) id := rfl

@[simp, grind =]
theorem augmentedJacobianFin_apply (cfg : FDEMDevice) (β : ℝ) (σ : Fin cfg.n → ℝ)
    (i : Fin (augmentedRowDim cfg)) (j : Fin cfg.n) :
    augmentedJacobianFin cfg β σ i j =
      augmentedJacobian cfg β σ (augmentedRowEquiv cfg i) j := rfl

/-- `Fin`-indexed augmented residual `r̂(σ) ∈ ℝ^{4 mρ mh mω + n}` obtained from
`augmentedResidual cfg bδ ξ β σ` along `augmentedRowEquiv cfg`. -/
def augmentedResidualFin (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ)
    (β : ℝ) (σ : Fin cfg.n → ℝ) : Fin (augmentedRowDim cfg) → ℝ :=
  fun i ↦ augmentedResidual cfg bδ ξ β σ (augmentedRowEquiv cfg i)

/-- Definitional unfolding of `augmentedResidualFin`. -/
theorem augmentedResidualFin_def (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    (ξ : Fin cfg.n → ℝ) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    augmentedResidualFin cfg bδ ξ β σ =
      fun i ↦ augmentedResidual cfg bδ ξ β σ (augmentedRowEquiv cfg i) := rfl

@[simp, grind =]
theorem augmentedResidualFin_apply (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    (ξ : Fin cfg.n → ℝ) (β : ℝ) (σ : Fin cfg.n → ℝ) (i : Fin (augmentedRowDim cfg)) :
    augmentedResidualFin cfg bδ ξ β σ i =
      augmentedResidual cfg bδ ξ β σ (augmentedRowEquiv cfg i) := rfl

/-- Entrywise evaluation of `augmentedJacobianFin cfg β σ *ᵥ q` along `augmentedRowEquiv cfg`. -/
theorem augmentedJacobianFin_mulVec_apply (cfg : FDEMDevice) (β : ℝ)
    (σ q : Fin cfg.n → ℝ) (i : Fin (augmentedRowDim cfg)) :
    (augmentedJacobianFin cfg β σ *ᵥ q) i =
      (augmentedJacobian cfg β σ *ᵥ q) (augmentedRowEquiv cfg i) := by
  simp [Matrix.mulVec, dotProduct]

/-- Euclidean squared norm invariance for `augmentedJacobianFin cfg β σ *ᵥ q`. -/
theorem euclidNormSq_augmentedJacobianFin_mulVec (cfg : FDEMDevice) (β : ℝ)
    (σ q : Fin cfg.n → ℝ) :
    euclidNormSq (augmentedJacobianFin cfg β σ *ᵥ q) =
      euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
  rw [euclidNormSq_def, euclidNormSq_def]
  simpa only [augmentedJacobianFin_mulVec_apply] using
    Equiv.sum_comp (augmentedRowEquiv cfg) (fun p ↦ (augmentedJacobian cfg β σ *ᵥ q) p ^ 2)

/-- Inner-product invariance between `augmentedJacobianFin` and `augmentedResidualFin`. -/
theorem dotProduct_augmentedJacobianFin_mulVec_augmentedResidualFin (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) (β : ℝ) (σ q : Fin cfg.n → ℝ) :
    dotProduct (augmentedJacobianFin cfg β σ *ᵥ q) (augmentedResidualFin cfg bδ ξ β σ) =
      dotProduct (augmentedJacobian cfg β σ *ᵥ q) (augmentedResidual cfg bδ ξ β σ) := by
  rw [dotProduct, dotProduct]
  simpa only [augmentedJacobianFin_mulVec_apply, augmentedResidualFin_apply] using
    Equiv.sum_comp (augmentedRowEquiv cfg)
      (fun p ↦ (augmentedJacobian cfg β σ *ᵥ q) p * augmentedResidual cfg bδ ξ β σ p)

/-- Gram-matrix identity `(augmentedJacobianFin cfg β σ)ᵀ * augmentedJacobianFin cfg β σ =`
`(augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ`. -/
theorem augmentedJacobianFin_transpose_mul_self (cfg : FDEMDevice) (β : ℝ)
    (σ : Fin cfg.n → ℝ) :
    (augmentedJacobianFin cfg β σ)ᵀ * augmentedJacobianFin cfg β σ =
      (augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ := by
  ext j k; rw [Matrix.mul_apply, Matrix.mul_apply]
  simpa only [Matrix.transpose_apply, augmentedJacobianFin_apply] using
    Equiv.sum_comp (augmentedRowEquiv cfg)
      (fun p ↦ augmentedJacobian cfg β σ p j * augmentedJacobian cfg β σ p k)

/-- Normal-equation right-hand side identity for `augmentedJacobianFin` and
`augmentedResidualFin`. -/
theorem augmentedJacobianFin_transpose_mulVec_augmentedResidualFin (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) (β : ℝ) (σ : Fin cfg.n → ℝ) :
    (augmentedJacobianFin cfg β σ)ᵀ *ᵥ augmentedResidualFin cfg bδ ξ β σ =
      (augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ := by
  ext j; rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simpa only [Matrix.transpose_apply, augmentedJacobianFin_apply, augmentedResidualFin_apply] using
    Equiv.sum_comp (augmentedRowEquiv cfg)
      (fun p ↦ augmentedJacobian cfg β σ p j * augmentedResidual cfg bδ ξ β σ p)

end StackedOperators

/-! ### Section 2: Columnwise `Σ`-subproblem decoupling -/

section SubproblemDecoupling

private lemma coe_ereal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, ih]

/-- **Columnwise decoupling of the `Σ`-subproblem**: for `0 ≤ β`, the extended-real 2D
`Σ`-subproblem objective equals the sum over columns `j : Fin N` of the `N` independent 1D
subproblem objectives. -/
theorem fdem_sigma_subproblem_decoupling (cfg : FDEMDevice) {N : ℕ}
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (((1 / 2 : ℝ) * (∑ p, ∑ j, Complex.normSq ((fdemDataMat cfg S - Bδ) p j)) +
        (β / 2) * (∑ i, ∑ j, (S i j - Ξ i j) ^ 2) : ℝ) : EReal) +
      indicatorEReal (nonnegMatCone cfg.n N) S =
    ∑ j : Fin N,
      ((((1 / 2 : ℝ) * euclidNormSq
        (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β (realMatCol S j)) : ℝ) : EReal) +
        indicatorNonneg (realMatCol S j)) := by
  have hdata : ∑ p, ∑ j, Complex.normSq ((fdemDataMat cfg S - Bδ) p j) =
      ∑ j : Fin N, complexEuclidNormSq (fdemVec cfg (realMatCol S j) - matCol Bδ j) := by
    rw [← sum_complexEuclidNormSq_matCol (fdemDataMat cfg S - Bδ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matCol_sub, matCol_fdemDataMat]
  have hreg : ∑ i, ∑ j, (S i j - Ξ i j) ^ 2 =
      ∑ j : Fin N, euclidNormSq (realMatCol S j - realMatCol Ξ j) := by
    simp_rw [← Matrix.sub_apply]
    rw [← sum_euclidNormSq_realMatCol (S - Ξ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [realMatCol_sub]
  have hreal : (1 / 2 : ℝ) * (∑ p, ∑ j, Complex.normSq ((fdemDataMat cfg S - Bδ) p j)) +
      (β / 2) * (∑ i, ∑ j, (S i j - Ξ i j) ^ 2) =
      ∑ j : Fin N, (1 / 2 : ℝ) * euclidNormSq
        (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β (realMatCol S j)) := by
    rw [hdata, hreg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (euclidNormSq_augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) hβ
      (realMatCol S j)).symm
  rw [hreal, coe_ereal_finset_sum, indicatorEReal_nonnegMatCone_eq_sum, ← Finset.sum_add_distrib]

/-- A conductivity matrix `S` globally minimizes the 2D `Σ`-subproblem over
`Matrix (Fin cfg.n) (Fin N) ℝ` if and only if every column `realMatCol S j` globally minimizes
the corresponding independent 1D subproblem. -/
theorem fdem_sigma_subproblem_isMin_iff_cols (cfg : FDEMDevice) {N : ℕ}
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ T : Matrix (Fin cfg.n) (Fin N) ℝ,
      (((1 / 2 : ℝ) * (∑ p, ∑ j, Complex.normSq ((fdemDataMat cfg S - Bδ) p j)) +
          (β / 2) * (∑ i, ∑ j, (S i j - Ξ i j) ^ 2) : ℝ) : EReal) +
        indicatorEReal (nonnegMatCone cfg.n N) S ≤
      (((1 / 2 : ℝ) * (∑ p, ∑ j, Complex.normSq ((fdemDataMat cfg T - Bδ) p j)) +
          (β / 2) * (∑ i, ∑ j, (T i j - Ξ i j) ^ 2) : ℝ) : EReal) +
        indicatorEReal (nonnegMatCone cfg.n N) T) ↔
    (∀ (j : Fin N) (σ : Fin cfg.n → ℝ),
      (((1 / 2 : ℝ) * euclidNormSq
        (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β
          (realMatCol S j)) : ℝ) : EReal) +
        indicatorNonneg (realMatCol S j) ≤
      (((1 / 2 : ℝ) * euclidNormSq
        (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β σ) : ℝ) : EReal) +
        indicatorNonneg σ) := by
  let colObj : Fin N → (Fin cfg.n → ℝ) → EReal := fun j σ ↦
    (((1 / 2 : ℝ) * euclidNormSq
      (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β σ) : ℝ) : EReal) +
      indicatorNonneg σ
  constructor
  · intro hmin j₀ σ
    have h0_le := hmin 0
    rw [indicatorEReal_of_mem (zero_mem_nonnegMatCone cfg.n N), add_zero] at h0_le
    have hS_lt_top : indicatorEReal (nonnegMatCone cfg.n N) S < ⊤ := by
      by_contra hnot
      rw [top_le_iff.mp (not_lt.mp hnot), EReal.coe_add_top] at h0_le
      exact (lt_of_le_of_lt h0_le (EReal.coe_lt_top _)).false
    have hS_cols : ∀ j : Fin N, indicatorNonneg (realMatCol S j) = 0 := fun j ↦
      indicatorNonneg_of_mem (mem_nonnegMatCone_iff_cols.mp
        (indicatorEReal_lt_top_iff.mp hS_lt_top) j)
    let T : Matrix (Fin cfg.n) (Fin N) ℝ := Matrix.of fun i j ↦ if j = j₀ then σ i else S i j
    have hT_min := hmin T
    rw [fdem_sigma_subproblem_decoupling cfg Bδ Ξ S hβ,
      fdem_sigma_subproblem_decoupling cfg Bδ Ξ T hβ] at hT_min
    change (∑ j : Fin N, colObj j (realMatCol S j)) ≤ ∑ j : Fin N, colObj j (realMatCol T j)
      at hT_min
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hT_min
    have hTj₀ : realMatCol T j₀ = σ := by ext i; simp [T]
    have hT_other : ∀ j ∈ Finset.univ.erase j₀,
        colObj j (realMatCol T j) = colObj j (realMatCol S j) := fun j hj ↦ by
      have hcol : realMatCol T j = realMatCol S j := by
        ext i; simp [T, (Finset.mem_erase.mp hj).1]
      rw [hcol]
    rw [hTj₀, Finset.sum_congr rfl hT_other] at hT_min
    let tailVal : ℝ := ∑ j ∈ Finset.univ.erase j₀,
      (1 / 2 : ℝ) * euclidNormSq
        (augmentedResidual cfg (matCol Bδ j) (realMatCol Ξ j) β (realMatCol S j))
    have htail_eq : ∑ j ∈ Finset.univ.erase j₀, colObj j (realMatCol S j) = (tailVal : EReal) := by
      rw [coe_ereal_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [colObj]; rw [hS_cols j, add_zero]
    rw [htail_eq] at hT_min
    exact (EReal.addLECancellable_coe tailVal).add_le_add_iff_right.mp hT_min
  · intro hcols T
    rw [fdem_sigma_subproblem_decoupling cfg Bδ Ξ S hβ,
      fdem_sigma_subproblem_decoupling cfg Bδ Ξ T hβ]
    exact Finset.sum_le_sum fun j _ ↦ hcols j (realMatCol T j)

end SubproblemDecoupling

/-! ### Section 3: Open-orthant derivatives, normal equations, and full rank -/

section OpenOrthantDerivatives

/-- Open-orthant Fréchet differentiability of `fdemRealResidual cfg bδ` on `colConePos cfg.n`,
with derivative `v ↦ fdemRealJacobian cfg σ *ᵥ v`. -/
theorem hasFDerivAt_fdemRealResidual_of_pos (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    {σ : Fin cfg.n → ℝ} (hσ : σ ∈ colConePos cfg.n) :
    HasFDerivAt (fdemRealResidual cfg bδ)
      ((Matrix.mulVecLin (fdemRealJacobian cfg σ)).toContinuousLinearMap) σ := by
  have hM : HasFDerivAt (fdemVec cfg) (fderiv ℝ (fdemVec cfg) σ) σ :=
    (differentiableAt_fdemVec_of_pos cfg hσ).hasFDerivAt
  have hstack : HasFDerivAt (fun s' ↦ realStack (fdemVec cfg s'))
      ((realStackCLM (MeasIdx cfg)).comp (fderiv ℝ (fdemVec cfg) σ)) σ :=
    (hasFDerivAt_realStack (fdemVec cfg σ)).comp σ hM
  refine ((hstack.sub (hasFDerivAt_const (realStack bδ) σ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s' ↦ by
      rw [Pi.sub_apply, fdemRealResidual_def, fdemRealVec_def])).congr_fderiv ?_
  ext v p
  simp only [sub_zero, ContinuousLinearMap.comp_apply, realStackCLM_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    fderiv_fdemVec_eq_mulVec cfg hσ v, fdemRealJacobian_def, realStackMatrix_mulVec]

/-- Open-orthant Fréchet differentiability of `augmentedResidual cfg bδ ξ β` on `colConePos cfg.n`,
with derivative `v ↦ augmentedJacobian cfg β σ *ᵥ v`. -/
theorem hasFDerivAt_augmentedResidual_of_pos (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ)
    (ξ : Fin cfg.n → ℝ) (β : ℝ) {σ : Fin cfg.n → ℝ} (hσ : σ ∈ colConePos cfg.n) :
    HasFDerivAt (augmentedResidual cfg bδ ξ β)
      ((Matrix.mulVecLin (augmentedJacobian cfg β σ)).toContinuousLinearMap) σ := by
  have hr := hasFDerivAt_fdemRealResidual_of_pos cfg bδ hσ
  have hreg : HasFDerivAt (fun s' : Fin cfg.n → ℝ ↦ Real.sqrt β • (s' - ξ))
      (Real.sqrt β • ContinuousLinearMap.id ℝ (Fin cfg.n → ℝ)) σ :=
    (((hasFDerivAt_id σ).sub (hasFDerivAt_const ξ σ)).const_smul (Real.sqrt β)).congr_fderiv
      (by ext v k; simp)
  have hcoord : ∀ p : (MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n,
      HasFDerivAt (fun s' ↦ augmentedResidual cfg bδ ξ β s' p)
        ((ContinuousLinearMap.proj p).comp
          ((Matrix.mulVecLin (augmentedJacobian cfg β σ)).toContinuousLinearMap)) σ := by
    rintro (i | k)
    · refine (((ContinuousLinearMap.proj i).hasFDerivAt.comp σ hr).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v; simp [Matrix.mulVec, dotProduct]
    · refine (((ContinuousLinearMap.proj k).hasFDerivAt.comp σ hreg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v; simp [Matrix.mulVec, dotProduct]
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v p; simp

/-- Open-orthant Fréchet differentiability of
`σ' ↦ (1 / 2 : ℝ) * euclidNormSq (augmentedResidual cfg bδ ξ β σ')` on `colConePos cfg.n`,
with derivative `v ↦ dotProduct ((Ĵ(σ))ᵀ *ᵥ r̂(σ)) v`. -/
theorem hasFDerivAt_half_euclidNormSq_augmentedResidual_of_pos (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) (β : ℝ) {σ : Fin cfg.n → ℝ}
    (hσ : σ ∈ colConePos cfg.n) :
    HasFDerivAt (fun σ' ↦ (1 / 2 : ℝ) * euclidNormSq (augmentedResidual cfg bδ ξ β σ'))
      ((dotProductBilin ℝ ℝ
        ((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ)).toContinuousLinearMap)
      σ := by
  have hr := hasFDerivAt_augmentedResidual_of_pos cfg bδ ξ β hσ
  have hcoord : ∀ p : (MeasIdx cfg ⊕ MeasIdx cfg) ⊕ Fin cfg.n,
      HasFDerivAt (fun σ' ↦ (augmentedResidual cfg bδ ξ β σ' p) ^ 2)
        ((2 * augmentedResidual cfg bδ ξ β σ p) •
          ((ContinuousLinearMap.proj p).comp
            ((Matrix.mulVecLin (augmentedJacobian cfg β σ)).toContinuousLinearMap))) σ := by
    intro p
    refine ((hasDerivAt_pow 2 (augmentedResidual cfg bδ ξ β σ p)).comp_hasFDerivAt σ
      ((ContinuousLinearMap.proj p).hasFDerivAt.comp σ hr)).congr_fderiv ?_
    ext v; simp [mul_assoc]
  have hhalf := (HasFDerivAt.sum (u := Finset.univ) fun p _ ↦ hcoord p).const_smul (1 / 2 : ℝ)
  refine (hhalf.congr_of_eventuallyEq (Eventually.of_forall fun σ' ↦ ?_)).congr_fderiv ?_
  · simp [euclidNormSq_def, smul_eq_mul]
  · ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, Finset.sum_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProductBilin_apply_apply,
      smul_eq_mul]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Gram decomposition of the augmented Jacobian when `0 ≤ β`:
`(augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ =`
`(fdemRealJacobian cfg σ)ᵀ * fdemRealJacobian cfg σ + β • 1`. -/
theorem augmentedJacobian_transpose_mul_self_eq (cfg : FDEMDevice) {β : ℝ} (hβ : 0 ≤ β)
    (σ : Fin cfg.n → ℝ) :
    (augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ =
      (fdemRealJacobian cfg σ)ᵀ * fdemRealJacobian cfg σ + β • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Fintype.sum_sum_type]
  have h2 : ∑ k : Fin cfg.n,
      (augmentedJacobian cfg β σ)ᵀ i (Sum.inr k) *
        augmentedJacobian cfg β σ (Sum.inr k) j = if i = j then β else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [Real.mul_self_sqrt hβ]
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.transpose_apply, augmentedJacobian_inr, augmentedJacobian_inr]
      split_ifs with h1 h2 <;> simp_all
  change (∑ p : MeasIdx cfg ⊕ MeasIdx cfg,
      (fdemRealJacobian cfg σ)ᵀ i p * fdemRealJacobian cfg σ p j) + _ = _
  rw [h2]; split_ifs <;> simp

/-- For `0 < β`, the augmented Gram matrix `Ĵ(σ)ᵀ * Ĵ(σ)` is positive definite. -/
theorem posDef_augmentedJacobian_transpose_mul_self (cfg : FDEMDevice) {β : ℝ} (hβ : 0 < β)
    (σ : Fin cfg.n → ℝ) :
    ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self (augmentedJacobian cfg β σ)
  · rw [star_trivial, augmentedJacobian_transpose_mul_self_eq cfg hβ.le σ, Matrix.add_mulVec,
      dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← euclidNormSq_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, ← euclidNormSq_eq_dotProduct]
    have hpos : 0 < β * euclidNormSq x :=
      mul_pos hβ (lt_of_le_of_ne (euclidNormSq_nonneg x)
        (Ne.symm (mt euclidNormSq_eq_zero_iff.mp hx)))
    linarith [euclidNormSq_nonneg (fdemRealJacobian cfg σ *ᵥ x)]

/-- For `0 < β`, the augmented Gram matrix `Ĵ(σ)ᵀ * Ĵ(σ)` is nonsingular (`IsUnit`). -/
theorem isUnit_augmentedJacobian_transpose_mul_self (cfg : FDEMDevice) {β : ℝ} (hβ : 0 < β)
    (σ : Fin cfg.n → ℝ) :
    IsUnit ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) :=
  (posDef_augmentedJacobian_transpose_mul_self cfg hβ σ).isUnit

/-- For `0 < β`, the augmented Jacobian `Ĵ(σ)` has full column rank `cfg.n`. -/
theorem rank_augmentedJacobian_eq (cfg : FDEMDevice) {β : ℝ} (hβ : 0 < β)
    (σ : Fin cfg.n → ℝ) :
    (augmentedJacobian cfg β σ).rank = cfg.n := by
  have hunit := isUnit_augmentedJacobian_transpose_mul_self cfg hβ σ
  have hinj : Function.Injective (augmentedJacobian cfg β σ).mulVec := by
    intro u v huv
    have hdiff : ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero]
    exact sub_eq_zero.mp ((Matrix.mulVec_injective_of_isUnit hunit)
      (by simpa using hdiff))
  have hker : LinearMap.ker (augmentedJacobian cfg β σ).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hfin := (augmentedJacobian cfg β σ).mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hfin
  simpa [Matrix.rank] using hfin

/-- Least-squares minimization for `augmentedJacobian cfg β σ` and `-r̂` is equivalent to the
normal equations `(Ĵᵀ * Ĵ) *ᵥ q = -(Ĵᵀ *ᵥ r̂)`. -/
theorem isLeastSquaresSol_augmentedJacobian_iff_normalEq (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) (β : ℝ) (σ q : Fin cfg.n → ℝ) :
    (augmentedJacobian cfg β σ).IsLeastSquaresSol
        (WithLp.toLp 2 (-augmentedResidual cfg bδ ξ β σ)) (WithLp.toLp 2 q) ↔
      ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ q =
        -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_neg]

/-- For `0 < β`, the Gauss–Newton normal equations `(Ĵᵀ * Ĵ) *ᵥ q = -(Ĵᵀ *ᵥ r̂)` (equivalently
`IsLeastSquaresSol`) admit a unique solution `q : Fin cfg.n → ℝ`. -/
theorem existsUnique_leastSquares_augmentedJacobian (cfg : FDEMDevice)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) {β : ℝ} (hβ : 0 < β) (σ : Fin cfg.n → ℝ) :
    ∃! q : Fin cfg.n → ℝ,
      ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ q =
        -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ) ∧
      (augmentedJacobian cfg β σ).IsLeastSquaresSol
        (WithLp.toLp 2 (-augmentedResidual cfg bδ ξ β σ)) (WithLp.toLp 2 q) := by
  obtain ⟨u, hu⟩ := isUnit_augmentedJacobian_transpose_mul_self cfg hβ σ
  let A := (augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ
  let rhs := -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ)
  let q₀ : Fin cfg.n → ℝ := (↑u⁻¹ : Matrix (Fin cfg.n) (Fin cfg.n) ℝ) *ᵥ rhs
  refine ⟨q₀, ⟨?_, ?_⟩, ?_⟩
  · dsimp [q₀, A]; rw [Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec]
  · rw [isLeastSquaresSol_augmentedJacobian_iff_normalEq]
    dsimp [q₀]; rw [Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec]
  · rintro q ⟨hq, _⟩
    have hmul : A *ᵥ q = A *ᵥ q₀ := by
      dsimp [A, q₀]; rw [hq, Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec]
    exact Matrix.mulVec_injective_of_isUnit ⟨u, hu⟩ hmul

end OpenOrthantDerivatives

end Papers.arxiv_2107_00384

end

end
