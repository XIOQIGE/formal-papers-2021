module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2103_11122.UEModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# UE Equation-Error Jacobian `B`, First-Order Linearization, and Covariance Positivity

Formalization of Appendix A (`e ≈ B Δm`), block Jacobian `B` invertibility, and positive
definiteness of `B Q Bᵀ` from `paper.tex` (`arXiv:2103.11122v1`).

## Main declarations

* `ueErrorJacobianB1`, `ueErrorJacobianB2`, `ueErrorJacobianB3`, `ueErrorJacobian`: block
  components and full `(4N - 2) × (4N - 2)` error Jacobian `B` (Section IV-A, eq. `b`).
* `hasFDerivAt_ueErrorVec_inl_zero`, `hasFDerivAt_ueErrorVec_inl_one`,
  `hasFDerivAt_ueErrorVec_inr_zero`, `hasFDerivAt_ueErrorVec_inr_one`,
  `hasFDerivAt_ueErrorVec`: Appendix A (`\label{B}`, eqs. `241`, `25i`, `26`, `28`) linearization.
* `isUnit_ueErrorJacobianB1`, `isUnit_ueErrorJacobianB3`, `isUnit_ueErrorJacobian`,
  `ueErrorCov`, `posDef_ueErrorCov`: invertibility of `B` and `PosDef (B Q Bᵀ)` (eq. `w`).
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Block Error Jacobian Matrix `B` -/

/-- Upper-left `2(N - 1) × 2(N - 1)` block `B₁` of the UE error Jacobian, with `2 × 2`
lower-triangular blocks `[[2 r_i, 0], [rDot_i, r_i]]` for `i ≠ 0`. -/
noncomputable def ueErrorJacobianB1 {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) :
    Matrix ({i : Fin N // i.val ≠ 0} × Fin 2) ({i : Fin N // i.val ≠ 0} × Fin 2) ℝ :=
  Matrix.of fun (i, k) (i', k') =>
    if i = i' then
      if k = 0 then (if k' = 0 then 2 * ueRange u (b i.1) else 0)
      else (if k' = 0 then ueRangeRate u uDot (b i.1) else ueRange u (b i.1))
    else 0

lemma ueErrorJacobianB1_def {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) :
    ueErrorJacobianB1 b u uDot = Matrix.of fun (i, k) (i', k') =>
      if i = i' then
        if k = 0 then (if k' = 0 then 2 * ueRange u (b i.1) else 0)
        else (if k' = 0 then ueRangeRate u uDot (b i.1) else ueRange u (b i.1))
      else 0 := by rfl

@[simp] lemma ueErrorJacobianB1_apply_zero_zero {N : ℕ}
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (i i' : {i : Fin N // i.val ≠ 0}) :
    ueErrorJacobianB1 b u uDot (i, 0) (i', 0) =
      if i = i' then 2 * ueRange u (b i.1) else 0 := by simp [ueErrorJacobianB1_def]

@[simp] lemma ueErrorJacobianB1_apply_zero_one {N : ℕ}
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (i i' : {i : Fin N // i.val ≠ 0}) :
    ueErrorJacobianB1 b u uDot (i, 0) (i', 1) = 0 := by simp [ueErrorJacobianB1_def]

@[simp] lemma ueErrorJacobianB1_apply_one_zero {N : ℕ}
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (i i' : {i : Fin N // i.val ≠ 0}) :
    ueErrorJacobianB1 b u uDot (i, 1) (i', 0) =
      if i = i' then ueRangeRate u uDot (b i.1) else 0 := by simp [ueErrorJacobianB1_def]

@[simp] lemma ueErrorJacobianB1_apply_one_one {N : ℕ}
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (i i' : {i : Fin N // i.val ≠ 0}) :
    ueErrorJacobianB1 b u uDot (i, 1) (i', 1) =
      if i = i' then ueRange u (b i.1) else 0 := by simp [ueErrorJacobianB1_def]

lemma ueErrorJacobianB1_mulVec_zero {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (v : {i : Fin N // i.val ≠ 0} × Fin 2 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobianB1 b u uDot *ᵥ v) (i, 0) = 2 * ueRange u (b i.1) * v (i, 0) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma ueErrorJacobianB1_mulVec_one {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (v : {i : Fin N // i.val ≠ 0} × Fin 2 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobianB1 b u uDot *ᵥ v) (i, 1) =
      ueRangeRate u uDot (b i.1) * v (i, 0) + ueRange u (b i.1) * v (i, 1) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]

/-- Upper-right `2(N - 1) × 2N` block `B₂` of the UE error Jacobian, coupling FDOA rows to
the reference RRH's azimuth and elevation errors `(a_i, b_i)` without division. -/
noncomputable def ueErrorJacobianB2 {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) : Matrix ({i : Fin N // i.val ≠ 0} × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun (i, k) (j, l) =>
    if k = 1 ∧ j = ⟨0, hN⟩ then
      if l = 0 then
        ueTdoa u (b i.1) (b ⟨0, hN⟩) * Real.cos (θ ⟨0, hN⟩) * ⟪azOrthVec (φ ⟨0, hN⟩), uDot⟫
      else ueTdoa u (b i.1) (b ⟨0, hN⟩) * ⟪elOrthVec (φ ⟨0, hN⟩) (θ ⟨0, hN⟩), uDot⟫
    else 0

lemma ueErrorJacobianB2_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) :
    ueErrorJacobianB2 hN b u uDot φ θ = Matrix.of fun (i, k) (j, l) =>
      if k = 1 ∧ j = ⟨0, hN⟩ then
        if l = 0 then
          ueTdoa u (b i.1) (b ⟨0, hN⟩) * Real.cos (θ ⟨0, hN⟩) * ⟪azOrthVec (φ ⟨0, hN⟩), uDot⟫
        else ueTdoa u (b i.1) (b ⟨0, hN⟩) * ⟪elOrthVec (φ ⟨0, hN⟩) (θ ⟨0, hN⟩), uDot⟫
      else 0 := by rfl

@[simp] lemma ueErrorJacobianB2_apply_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (i : {i : Fin N // i.val ≠ 0}) (c : Fin N × Fin 2) :
    ueErrorJacobianB2 hN b u uDot φ θ (i, 0) c = 0 := by
  rcases c with ⟨j, l⟩; simp [ueErrorJacobianB2_def]

lemma ueErrorJacobianB2_eq_paper_ab {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (h1 : u ≠ b ⟨0, hN⟩) (hcos : Real.cos (θ ⟨0, hN⟩) ≠ 0)
    (i : {i : Fin N // i.val ≠ 0}) :
    let r₁ := ueRange u (b ⟨0, hN⟩)
    let rᵢ₁ := ueTdoa u (b i.1) (b ⟨0, hN⟩)
    let φ₁ := φ ⟨0, hN⟩; let θ₁ := θ ⟨0, hN⟩
    let φDot₁ := ⟪azOrthVec φ₁, uDot⟫ / (r₁ * Real.cos θ₁)
    let θDot₁ := ⟪elOrthVec φ₁ θ₁, uDot⟫ / r₁
    ueErrorJacobianB2 hN b u uDot φ θ (i, 1) (⟨0, hN⟩, 0) =
        r₁ * rᵢ₁ * φDot₁ * Real.cos θ₁ ^ 2 ∧
      ueErrorJacobianB2 hN b u uDot φ θ (i, 1) (⟨0, hN⟩, 1) = r₁ * rᵢ₁ * θDot₁ := by
  have hr₁ : ueRange u (b ⟨0, hN⟩) ≠ 0 := (ueRange_pos h1).ne'
  simp only [ueErrorJacobianB2_def, Matrix.of_apply, true_and, ↓reduceIte, Fin.isValue,
    one_ne_zero]
  refine ⟨?_, ?_⟩ <;> field_simp [hr₁, hcos]

lemma ueErrorJacobianB2_mulVec_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (w : Fin N × Fin 2 → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobianB2 hN b u uDot φ θ *ᵥ w) (i, 0) = 0 := by
  simp [Matrix.mulVec, dotProduct]

lemma ueErrorJacobianB2_mulVec_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (w : Fin N × Fin 2 → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobianB2 hN b u uDot φ θ *ᵥ w) (i, 1) =
      ueTdoa u (b i.1) (b ⟨0, hN⟩) * Real.cos (θ ⟨0, hN⟩) *
          ⟪azOrthVec (φ ⟨0, hN⟩), uDot⟫ * w (⟨0, hN⟩, 0) +
        ueTdoa u (b i.1) (b ⟨0, hN⟩) *
          ⟪elOrthVec (φ ⟨0, hN⟩) (θ ⟨0, hN⟩), uDot⟫ * w (⟨0, hN⟩, 1) := by
  simp [Matrix.mulVec, dotProduct, ueErrorJacobianB2_def, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Lower-right `2N × 2N` diagonal block `B₃` of the UE error Jacobian with diagonal entries
`(r_j cos θ_j, r_j)`. -/
noncomputable def ueErrorJacobianB3 {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (θ : Fin N → ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.diagonal fun (j, k) =>
    if k = 0 then ueRange u (b j) * Real.cos (θ j) else ueRange u (b j)

lemma ueErrorJacobianB3_def {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (θ : Fin N → ℝ) :
    ueErrorJacobianB3 b u θ = Matrix.diagonal fun (j, k) =>
      if k = 0 then ueRange u (b j) * Real.cos (θ j) else ueRange u (b j) := by rfl

lemma ueErrorJacobianB3_mulVec_zero {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (θ : Fin N → ℝ) (w : Fin N × Fin 2 → ℝ) (j : Fin N) :
    (ueErrorJacobianB3 b u θ *ᵥ w) (j, 0) = ueRange u (b j) * Real.cos (θ j) * w (j, 0) := by
  rw [ueErrorJacobianB3_def, Matrix.mulVec_diagonal]; simp

lemma ueErrorJacobianB3_mulVec_one {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (θ : Fin N → ℝ) (w : Fin N × Fin 2 → ℝ) (j : Fin N) :
    (ueErrorJacobianB3 b u θ *ᵥ w) (j, 1) = ueRange u (b j) * w (j, 1) := by
  rw [ueErrorJacobianB3_def, Matrix.mulVec_diagonal]; simp

/-- Full `(4N - 2) × (4N - 2)` block upper-triangular UE error Jacobian
`B = fromBlocks B₁ B₂ 0 B₃`. -/
noncomputable def ueErrorJacobian {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ :=
  Matrix.fromBlocks (ueErrorJacobianB1 b u uDot) (ueErrorJacobianB2 hN b u uDot φ θ)
    0 (ueErrorJacobianB3 b u θ)

lemma ueErrorJacobian_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) :
    ueErrorJacobian hN b u uDot φ θ =
      Matrix.fromBlocks (ueErrorJacobianB1 b u uDot) (ueErrorJacobianB2 hN b u uDot φ θ)
        0 (ueErrorJacobianB3 b u θ) := by rfl

lemma ueErrorJacobian_mulVec_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (dm : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobian hN b u uDot φ θ *ᵥ dm) (Sum.inl (i, 0)) =
      2 * ueRange u (b i.1) * dm (Sum.inl (i, 0)) := by
  rw [ueErrorJacobian_def, Matrix.fromBlocks_mulVec]
  simp [ueErrorJacobianB1_mulVec_zero, ueErrorJacobianB2_mulVec_zero]

lemma ueErrorJacobian_mulVec_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (dm : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueErrorJacobian hN b u uDot φ θ *ᵥ dm) (Sum.inl (i, 1)) =
      ueRangeRate u uDot (b i.1) * dm (Sum.inl (i, 0)) +
        ueRange u (b i.1) * dm (Sum.inl (i, 1)) +
        ueTdoa u (b i.1) (b ⟨0, hN⟩) * Real.cos (θ ⟨0, hN⟩) *
          ⟪azOrthVec (φ ⟨0, hN⟩), uDot⟫ * dm (Sum.inr (⟨0, hN⟩, 0)) +
        ueTdoa u (b i.1) (b ⟨0, hN⟩) *
          ⟪elOrthVec (φ ⟨0, hN⟩) (θ ⟨0, hN⟩), uDot⟫ * dm (Sum.inr (⟨0, hN⟩, 1)) := by
  rw [ueErrorJacobian_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply, ueErrorJacobianB1_mulVec_one,
    ueErrorJacobianB2_mulVec_one, Function.comp_apply]
  ring

lemma ueErrorJacobian_mulVec_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (dm : UEMeasIdx N → ℝ) (j : Fin N) :
    (ueErrorJacobian hN b u uDot φ θ *ᵥ dm) (Sum.inr (j, 0)) =
      ueRange u (b j) * Real.cos (θ j) * dm (Sum.inr (j, 0)) := by
  rw [ueErrorJacobian_def, Matrix.fromBlocks_mulVec]; simp [ueErrorJacobianB3_mulVec_zero]

lemma ueErrorJacobian_mulVec_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (dm : UEMeasIdx N → ℝ) (j : Fin N) :
    (ueErrorJacobian hN b u uDot φ θ *ᵥ dm) (Sum.inr (j, 1)) =
      ueRange u (b j) * dm (Sum.inr (j, 1)) := by
  rw [ueErrorJacobian_def, Matrix.fromBlocks_mulVec]; simp [ueErrorJacobianB3_mulVec_one]

/-! ### 2. First-Order Linearization of the Equation Error Vector `e` -/

private lemma ueErrorVec_inl_zero_eq {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ)
    (u uDot : EuclideanSpace ℝ (Fin 3)) (i : {i : Fin N // i.val ≠ 0}) :
    ueErrorVec hN b m (stateVec6 u uDot) (Sum.inl (i, 0)) =
      m (Sum.inl (i, 0)) ^ 2 + 2 * (m (Sum.inl (i, 0)) *
        ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), u - b ⟨0, hN⟩⟫) -
        (⟪b i.1, b i.1⟫ - ⟪b ⟨0, hN⟩, b ⟨0, hN⟩⟫ + 2 * ⟪b ⟨0, hN⟩ - b i.1, u⟫) := by
  simp only [ueErrorVec_apply, ueRhsVec_inl_zero, ueDesignMat_mulVec_inl_zero,
    statePos_stateVec6, inner_sub_left, inner_sub_right, inner_smul_left, conj_trivial]
  ring

private lemma ueErrorVec_inl_one_eq {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ)
    (u uDot : EuclideanSpace ℝ (Fin 3)) (i : {i : Fin N // i.val ≠ 0}) :
    ueErrorVec hN b m (stateVec6 u uDot) (Sum.inl (i, 1)) =
      m (Sum.inl (i, 1)) * m (Sum.inl (i, 0)) + m (Sum.inl (i, 1)) *
        ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), u - b ⟨0, hN⟩⟫ +
        m (Sum.inl (i, 0)) *
          ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), uDot⟫ -
        ⟪b ⟨0, hN⟩ - b i.1, uDot⟫ := by
  simp only [ueErrorVec_apply, ueRhsVec_inl_one, ueDesignMat_mulVec_inl_one,
    statePos_stateVec6, stateVel_stateVec6, inner_sub_left, inner_sub_right, inner_smul_left,
    conj_trivial]
  ring

private lemma unitDir_ref_inners {N : ℕ} (hN : 0 < N)
    {b : Fin N → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 3)} {φ θ : Fin N → ℝ}
    (hdir₁ : u - b ⟨0, hN⟩ = ueRange u (b ⟨0, hN⟩) • unitDir (φ ⟨0, hN⟩) (θ ⟨0, hN⟩)) :
    ⟪unitDir (φ ⟨0, hN⟩) (θ ⟨0, hN⟩), u - b ⟨0, hN⟩⟫ = ueRange u (b ⟨0, hN⟩) ∧
      ⟪u - b ⟨0, hN⟩, azOrthVec (φ ⟨0, hN⟩)⟫ = 0 ∧
      ⟪u - b ⟨0, hN⟩, elOrthVec (φ ⟨0, hN⟩) (θ ⟨0, hN⟩)⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hdir₁, inner_smul_right, inner_unitDir_self, mul_one]
  · rw [hdir₁, inner_smul_left, conj_trivial, inner_unitDir_azOrthVec, mul_zero]
  · rw [hdir₁, inner_smul_left, conj_trivial, inner_unitDir_elOrthVec, mul_zero]

private lemma hasFDerivAt_inner_unitDir_ref {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    let p : (idx : UEMeasIdx N) → (UEMeasIdx N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    let φ₁ := φ ⟨0, hN⟩; let θ₁ := θ ⟨0, hN⟩
    HasFDerivAt (fun m : UEMeasIdx N → ℝ =>
        ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), v⟫)
      ((innerSL ℝ v).comp
        ((p (Sum.inr (⟨0, hN⟩, 0))).smulRight (Real.cos θ₁ • azOrthVec φ₁) +
          (p (Sum.inr (⟨0, hN⟩, 1))).smulRight (elOrthVec φ₁ θ₁)))
      (ueTrueMeasVec hN b u uDot φ θ) := by
  intro p φ₁ θ₁
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  have ha : HasFDerivAt
      (fun m : UEMeasIdx N → ℝ =>
        unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))))
      ((p (Sum.inr (⟨0, hN⟩, 0))).smulRight (Real.cos θ₁ • azOrthVec φ₁) +
        (p (Sum.inr (⟨0, hN⟩, 1))).smulRight (elOrthVec φ₁ θ₁)) m₀ := by
    have hc := (hasFDerivAt_unitDir (m₀ (Sum.inr (⟨0, hN⟩, 0)))
      (m₀ (Sum.inr (⟨0, hN⟩, 1)))).comp m₀
      ((p (Sum.inr (⟨0, hN⟩, 0))).hasFDerivAt.prodMk (p (Sum.inr (⟨0, hN⟩, 1))).hasFDerivAt)
    exact hc.congr_fderiv (by ext dm; simp [m₀, φ₁, θ₁, p, ContinuousLinearMap.smulRight_apply])
  exact ((innerSL ℝ v).hasFDerivAt.comp m₀ ha).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by
      simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm])

/-- First-order TDOA error linearization: the `(Sum.inl (i, 0))` entry of `m ↦ e(m, x₀)` has
Fréchet derivative `dm ↦ 2 r_i dm_{i,0}` at `m₀`. -/
theorem hasFDerivAt_ueErrorVec_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ)
    (hdir₁ : u - b ⟨0, hN⟩ = ueRange u (b ⟨0, hN⟩) • unitDir (φ ⟨0, hN⟩) (θ ⟨0, hN⟩))
    (i : {i : Fin N // i.val ≠ 0}) :
    let p : (idx : UEMeasIdx N) → (UEMeasIdx N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueErrorVec hN b m (stateVec6 u uDot) (Sum.inl (i, 0)))
      ((2 * ueRange u (b i.1)) • p (Sum.inl (i, 0))) (ueTrueMeasVec hN b u uDot φ θ) := by
  intro p
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  have hrᵢ₀ := (p (Sum.inl (i, 0))).hasFDerivAt (x := m₀)
  have hinner := hasFDerivAt_inner_unitDir_ref hN b u uDot φ θ (u - b ⟨0, hN⟩)
  have hfull := ((hrᵢ₀.pow 2).add ((hrᵢ₀.mul hinner).const_mul 2)).sub_const
    (⟪b i.1, b i.1⟫ - ⟪b ⟨0, hN⟩, b ⟨0, hN⟩⟫ + 2 * ⟪b ⟨0, hN⟩ - b i.1, u⟫)
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => by
    dsimp only; rw [ueErrorVec_inl_zero_eq]; rfl)).congr_fderiv ?_
  obtain ⟨ha_u, hc_u, hd_u⟩ := unitDir_ref_inners hN hdir₁
  ext dm
  simp only [smul_apply, ContinuousLinearMap.proj_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, m₀, ueTrueMeasVec_inl_zero, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one,
    inner_add_right, inner_smul_right, ha_u, hc_u, hd_u, ueTdoa_def, p]
  ring

/-- First-order FDOA error linearization: the `(Sum.inl (i, 1))` entry of `m ↦ e(m, x₀)` has
Fréchet derivative matching row `(i, 1)` of `[B₁ B₂]` at `m₀`. -/
theorem hasFDerivAt_ueErrorVec_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (h1 : u ≠ b ⟨0, hN⟩)
    (hdir₁ : u - b ⟨0, hN⟩ = ueRange u (b ⟨0, hN⟩) • unitDir (φ ⟨0, hN⟩) (θ ⟨0, hN⟩))
    (i : {i : Fin N // i.val ≠ 0}) :
    let p : (idx : UEMeasIdx N) → (UEMeasIdx N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    let φ₁ := φ ⟨0, hN⟩; let θ₁ := θ ⟨0, hN⟩; let rᵢ₁ := ueTdoa u (b i.1) (b ⟨0, hN⟩)
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueErrorVec hN b m (stateVec6 u uDot) (Sum.inl (i, 1)))
      (ueRangeRate u uDot (b i.1) • p (Sum.inl (i, 0)) + ueRange u (b i.1) • p (Sum.inl (i, 1)) +
        (rᵢ₁ * Real.cos θ₁ * ⟪azOrthVec φ₁, uDot⟫) • p (Sum.inr (⟨0, hN⟩, 0)) +
        (rᵢ₁ * ⟪elOrthVec φ₁ θ₁, uDot⟫) • p (Sum.inr (⟨0, hN⟩, 1)))
      (ueTrueMeasVec hN b u uDot φ θ) := by
  intro p φ₁ θ₁ rᵢ₁
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  have hrᵢ₀ := (p (Sum.inl (i, 0))).hasFDerivAt (x := m₀)
  have hrᵢ₁ := (p (Sum.inl (i, 1))).hasFDerivAt (x := m₀)
  have hinner_u := hasFDerivAt_inner_unitDir_ref hN b u uDot φ θ (u - b ⟨0, hN⟩)
  have hinner_uDot := hasFDerivAt_inner_unitDir_ref hN b u uDot φ θ uDot
  have hfull := (((hrᵢ₁.mul hrᵢ₀).add (hrᵢ₁.mul hinner_u)).add (hrᵢ₀.mul hinner_uDot)).sub_const
    ⟪b ⟨0, hN⟩ - b i.1, uDot⟫
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => by
    dsimp only; rw [ueErrorVec_inl_one_eq]; rfl)).congr_fderiv ?_
  obtain ⟨ha_u, hc_u, hd_u⟩ := unitDir_ref_inners hN hdir₁
  have ha_uDot : ⟪unitDir φ₁ θ₁, uDot⟫ = ueRangeRate u uDot (b ⟨0, hN⟩) := by
    rw [ueRangeRate_def, hdir₁, inner_smul_right, real_inner_comm uDot,
      mul_div_cancel_left₀ _ (ueRange_pos h1).ne']
  ext dm
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, m₀,
    ueTrueMeasVec_inl_zero, ueTrueMeasVec_inl_one, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one,
    φ₁, θ₁, rᵢ₁, ha_u, ha_uDot, inner_add_right, inner_smul_right, hc_u, hd_u, ueTdoa_def,
    ueFdoa_def, p, real_inner_comm uDot]
  ring

/-- First-order azimuth AOA error linearization: the `(Sum.inr (j, 0))` entry of
`m ↦ e(m, x₀)` has Fréchet derivative `dm ↦ (r_j cos θ_j) dm_{j,φ}` at `m₀`. -/
theorem hasFDerivAt_ueErrorVec_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) (j : Fin N) :
    let p : (idx : UEMeasIdx N) → (UEMeasIdx N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueErrorVec hN b m (stateVec6 u uDot) (Sum.inr (j, 0)))
      ((ueRange u (b j) * Real.cos (θ j)) • p (Sum.inr (j, 0)))
      (ueTrueMeasVec hN b u uDot φ θ) := by
  intro p
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  have hc : HasFDerivAt (fun m : UEMeasIdx N → ℝ => azOrthVec (m (Sum.inr (j, 0))))
      ((p (Sum.inr (j, 0))).smulRight (vec3 (-Real.cos (φ j)) (-Real.sin (φ j)) 0)) m₀ :=
    ((hasDerivAt_azOrthVec (m₀ (Sum.inr (j, 0)))).hasFDerivAt.comp m₀
      (p (Sum.inr (j, 0))).hasFDerivAt).congr_fderiv
      (by ext dm; simp [m₀, p, ContinuousLinearMap.smulRight_apply])
  refine (((innerSL ℝ (b j - u)).hasFDerivAt.comp m₀ hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m => by
      simp only [Function.comp_apply, innerSL_apply_apply, ueErrorVec_apply, ueRhsVec_inr_zero,
        ueDesignMat_mulVec_inr_zero, statePos_stateVec6, inner_sub_right,
        real_inner_comm (azOrthVec _)]))
    |>.congr_fderiv ?_
  have hbu : b j - u = -(ueRange u (b j) • unitDir (φ j) (θ j)) := by rw [← neg_sub u, hdir j]
  ext dm
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, hbu, inner_neg_left,
    inner_smul_left, inner_smul_right, conj_trivial, inner_unitDir_azOrthVec_deriv, p]
  ring

/-- First-order elevation AOA error linearization: the `(Sum.inr (j, 1))` entry of
`m ↦ e(m, x₀)` has Fréchet derivative `dm ↦ r_j dm_{j,θ}` at `m₀`. -/
theorem hasFDerivAt_ueErrorVec_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) (j : Fin N) :
    let p : (idx : UEMeasIdx N) → (UEMeasIdx N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueErrorVec hN b m (stateVec6 u uDot) (Sum.inr (j, 1)))
      (ueRange u (b j) • p (Sum.inr (j, 1))) (ueTrueMeasVec hN b u uDot φ θ) := by
  intro p
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  have hm0 : m₀ (Sum.inr (j, 0)) = φ j := ueTrueMeasVec_inr_zero hN b u uDot φ θ j
  have hm1 : m₀ (Sum.inr (j, 1)) = θ j := ueTrueMeasVec_inr_one hN b u uDot φ θ j
  have hd : HasFDerivAt
      (fun m : UEMeasIdx N → ℝ => elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))))
      ((p (Sum.inr (j, 0))).smulRight ((-Real.sin (θ j)) • azOrthVec (φ j)) +
        (p (Sum.inr (j, 1))).smulRight (-unitDir (φ j) (θ j))) m₀ := by
    have hcomp := (hasFDerivAt_elOrthVec (m₀ (Sum.inr (j, 0))) (m₀ (Sum.inr (j, 1)))).comp m₀
      ((p (Sum.inr (j, 0))).hasFDerivAt.prodMk (p (Sum.inr (j, 1))).hasFDerivAt)
    rw [hm0, hm1] at hcomp
    exact hcomp.congr_fderiv (by ext dm; simp [p, ContinuousLinearMap.smulRight_apply])
  refine (((innerSL ℝ (b j - u)).hasFDerivAt.comp m₀ hd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m => by
      simp only [Function.comp_apply, innerSL_apply_apply, ueErrorVec_apply, ueRhsVec_inr_one,
        ueDesignMat_mulVec_inr_one, statePos_stateVec6, inner_sub_right,
        real_inner_comm (elOrthVec _ _)]))
    |>.congr_fderiv ?_
  have hbu : b j - u = -(ueRange u (b j) • unitDir (φ j) (θ j)) := by rw [← neg_sub u, hdir j]
  ext dm
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, hbu, inner_add_right,
    inner_smul_right, inner_neg_right, inner_neg_left, inner_smul_left, conj_trivial,
    inner_unitDir_azOrthVec, inner_unitDir_self, p]
  ring

/-- Full vector first-order linearization of the equation error: the Fréchet derivative of
`m ↦ ueErrorVec hN b m (stateVec6 u uDot)` at `m₀` is `ueErrorJacobian hN b u uDot φ θ`. -/
theorem hasFDerivAt_ueErrorVec {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) :
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueErrorVec hN b m (stateVec6 u uDot))
      ((Matrix.mulVecLin (ueErrorJacobian hN b u uDot φ θ)).toContinuousLinearMap)
      (ueTrueMeasVec hN b u uDot φ θ) := by
  apply hasFDerivAt_pi''
  rintro (⟨i, k⟩ | ⟨j, k⟩) <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · refine (hasFDerivAt_ueErrorVec_inl_zero hN b u uDot φ θ (hdir ⟨0, hN⟩) i).congr_fderiv ?_
    ext dm; simp [LinearMap.coe_toContinuousLinearMap', ueErrorJacobian_mulVec_inl_zero]
  · refine (hasFDerivAt_ueErrorVec_inl_one hN b u uDot φ θ (hne ⟨0, hN⟩)
      (hdir ⟨0, hN⟩) i).congr_fderiv ?_
    ext dm; simp [LinearMap.coe_toContinuousLinearMap', ueErrorJacobian_mulVec_inl_one]
  · refine (hasFDerivAt_ueErrorVec_inr_zero hN b u uDot φ θ hdir j).congr_fderiv ?_
    ext dm; simp [LinearMap.coe_toContinuousLinearMap', ueErrorJacobian_mulVec_inr_zero]
  · refine (hasFDerivAt_ueErrorVec_inr_one hN b u uDot φ θ hdir j).congr_fderiv ?_
    ext dm; simp [LinearMap.coe_toContinuousLinearMap', ueErrorJacobian_mulVec_inr_one]

/-! ### 3. Invertibility of `B` and Positive Definiteness of `B Q Bᵀ` -/

/-- The upper-left block `B₁` is invertible whenever `u ≠ b i` for every `i ≠ 0`. -/
theorem isUnit_ueErrorJacobianB1 {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (hne : ∀ i : {i : Fin N // i.val ≠ 0}, u ≠ b i.1) :
    IsUnit (ueErrorJacobianB1 b u uDot) := by
  let B₁ := ueErrorJacobianB1 b u uDot
  let B₁Inv : Matrix ({i : Fin N // i.val ≠ 0} × Fin 2) ({i : Fin N // i.val ≠ 0} × Fin 2) ℝ :=
    Matrix.of fun (i, k) (i', k') =>
      let r := ueRange u (b i.1); let rDot := ueRangeRate u uDot (b i.1)
      if i = i' then
        if k = 0 then (if k' = 0 then (2 * r)⁻¹ else 0)
        else (if k' = 0 then -(rDot / (2 * r ^ 2)) else r⁻¹)
      else 0
  have hinv : B₁ * B₁Inv = 1 ∧ B₁Inv * B₁ = 1 := by
    constructor <;>
    · ext ⟨i, k⟩ ⟨i', k'⟩
      simp only [B₁, B₁Inv, ueErrorJacobianB1_def, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_add_distrib]; simp only [↓reduceIte]
      by_cases hii : i = i'
      · subst hii
        have hr : ueRange u (b i.1) ≠ 0 := (ueRange_pos (hne i)).ne'
        fin_cases k <;> fin_cases k' <;> simp
        all_goals field_simp [hr]
        ring
      · have hp : (i, k) ≠ (i', k') := fun h => hii (congrArg Prod.fst h)
        simp [hp, hii]
  exact ⟨⟨B₁, B₁Inv, hinv.1, hinv.2⟩, rfl⟩

/-- The lower-right diagonal block `B₃` is invertible whenever `u ≠ b j` and `cos θ_j ≠ 0`
for all `j`. -/
theorem isUnit_ueErrorJacobianB3 {N : ℕ} (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (θ : Fin N → ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0) :
    IsUnit (ueErrorJacobianB3 b u θ) := by
  let d : Fin N × Fin 2 → ℝ := fun (j, k) =>
    if k = 0 then ueRange u (b j) * Real.cos (θ j) else ueRange u (b j)
  let B₃Inv := Matrix.diagonal fun x => (d x)⁻¹
  have hd : ∀ x : Fin N × Fin 2, d x ≠ 0 := by
    rintro ⟨j, k⟩; fin_cases k
    · exact mul_ne_zero (ueRange_pos (hne j)).ne' (hcos j)
    · exact (ueRange_pos (hne j)).ne'
  have hinv : ueErrorJacobianB3 b u θ * B₃Inv = 1 ∧ B₃Inv * ueErrorJacobianB3 b u θ = 1 := by
    constructor <;>
    · rw [ueErrorJacobianB3_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext x; simp [d, mul_inv_cancel₀ (hd x), inv_mul_cancel₀ (hd x)]
  exact ⟨⟨ueErrorJacobianB3 b u θ, B₃Inv, hinv.1, hinv.2⟩, rfl⟩

/-- The full block upper-triangular UE error Jacobian `B` is invertible whenever `u ≠ b j`
and `cos θ_j ≠ 0` for all `j`. -/
theorem isUnit_ueErrorJacobian {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0) :
    IsUnit (ueErrorJacobian hN b u uDot φ θ) := by
  rw [ueErrorJacobian_def, Matrix.isUnit_fromBlocks_zero₂₁]
  exact ⟨isUnit_ueErrorJacobianB1 b u uDot fun i => hne i.1,
    isUnit_ueErrorJacobianB3 b u θ hne hcos⟩

/-- Linearized UE error covariance matrix `B Q Bᵀ`. -/
def ueErrorCov {N : ℕ} (B Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) :
    Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ :=
  B * Q * Bᵀ

lemma ueErrorCov_def {N : ℕ} (B Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) :
    ueErrorCov B Q = B * Q * Bᵀ := by rfl

/-- When measurement noise covariance `Q` is positive definite and `B` is invertible, the
linearized error covariance `B Q Bᵀ` is positive definite. -/
theorem posDef_ueErrorCov {N : ℕ} {B Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ}
    (hQ : Q.PosDef) (hB : IsUnit B) :
    (ueErrorCov B Q).PosDef := by
  let _ : Invertible B := hB.invertible
  have hB_inj : Function.Injective B.vecMul := fun _ _ hv => by
    simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* B⁻¹) hv
  rw [ueErrorCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial B]
  exact hQ.mul_mul_conjTranspose_same hB_inj

end Papers.arxiv_2103_11122
