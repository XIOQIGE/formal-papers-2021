module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loučka, Petr Vašík, "On
   multi-conditioned conic fitting in Geometric algebra for conics", arXiv:2103.14072,
   https://arxiv.org/abs/2103.14072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Quadratic Optimization and Explicit 2×2 Conic Eigensolvers

This module develops the finite-dimensional block quadratic optimization theory underlying the
matrix-operator conic fitting methods and explicit 2×2 closed-form solvers in arXiv:2103.14072,
proved under standard Lean axioms.

## Main declarations

- **Block quadratic forms, Schur complements, and Lagrangian stationarity**:
  `blockQuadForm`, `blockLagrangian`, `schurMatrix`, `IsLagrangianStationary`,
  `hasDerivAt_blockLagrangian`, `forall_deriv_blockLagrangian_eq_zero_iff`,
  `isLagrangianStationary_iff_deriv`, `blockQuadForm_eq_schur`, `schurMatrix_isSymm`,
  `schurMatrix_posDef_of_block_posDef`, `schurMatrix_posSemidef_of_block_posSemidef`,
  `blockQuadForm_ge_schur`, `blockQuadForm_eq_schur_iff`,
  `isLagrangianStationary_iff_eigenvector`, `blockQuadForm_eq_eigenvalue_of_stationary`,
  `eigenvalue_nonneg_of_stationary`.
- **Global optimality via `S⁻¹/² J S⁻¹/²`**:
  `IsMinNonnegEigenvalue`, `eq_of_isMinNonnegEigenvalue`, `exists_minPosEigenvalue`,
  `minPosEigenvalue_spec`, `blockQuadForm_global_min_iff`,
  `blockQuadForm_isGlobalMin_iff_of_isMinNonnegEigenvalue`.
- **Explicit 2×2 spectral theory and direct closed-form minimizers**:
  `J2`, `J2_isSymm`, `J2_mul_self`, `dotProduct_J2_mulVec`, `exists_pos_dotProduct_J2`,
  `J2_mul_entries_of_posDef`, `eigenvalue_of_J2_mul_posDef`,
  `isMinNonnegEigenvalue_J2_mul_posDef`, `unique_nonneg_eigenvalue_J2_mul_posDef`,
  `rpow_quarter_eq_sqrt_sqrt`, `directCentredVec`, `directCentredVec_dotProduct_J2`,
  `directCentredVec_eigenvector`, `directCentredVec_quadForm`,
  `quadForm_ge_minEigenvalue_fin2`, `quadForm_eq_minEigenvalue_iff_directCentredVec`,
  `eigenvector_pos_of_two_by_two`, `eigenvector_neg_of_two_by_two`,
  `J2_mul_eigenvector_pos`, `J2_mul_eigenvector_neg`.
-/

public section

namespace Papers.arxiv_2103_14072

open Matrix

/-! ### Part 1: Block Quadratic Form, Schur Complement, and Lagrangian Stationarity -/

section SchurDef

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- The Schur complement `Pc - P1ᵀ P0⁻¹ P1` of `P0` in the block matrix
`fromBlocks P0 P1 P1ᵀ Pc`. -/
noncomputable def schurMatrix (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ)
    (Pc : Matrix n n ℝ) : Matrix n n ℝ :=
  Pc - P1ᵀ * P0⁻¹ * P1

/-- Definitional formula for `schurMatrix`. -/
theorem schurMatrix_def (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) :
    schurMatrix P0 P1 Pc = Pc - P1ᵀ * P0⁻¹ * P1 := by rfl

/-- Entrywise evaluation of `schurMatrix`. -/
@[simp]
theorem schurMatrix_apply (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) (i j : n) :
    schurMatrix P0 P1 Pc i j = (Pc - P1ᵀ * P0⁻¹ * P1) i j := by rfl

end SchurDef

section BlockQuadForm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The block quadratic form `wᵀ P0 w + 2 wᵀ P1 v + vᵀ Pc v` associated with a symmetric
2×2 block matrix `fromBlocks P0 P1 P1ᵀ Pc`. -/
def blockQuadForm (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ)
    (w : m → ℝ) (v : n → ℝ) : ℝ :=
  w ⬝ᵥ (P0 *ᵥ w) + 2 * (w ⬝ᵥ (P1 *ᵥ v)) + v ⬝ᵥ (Pc *ᵥ v)

/-- Definitional formula for `blockQuadForm`. -/
theorem blockQuadForm_def (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) :
    blockQuadForm P0 P1 Pc = fun w v ↦
      w ⬝ᵥ (P0 *ᵥ w) + 2 * (w ⬝ᵥ (P1 *ᵥ v)) + v ⬝ᵥ (Pc *ᵥ v) := by rfl

/-- Pointwise evaluation of `blockQuadForm`. -/
@[simp]
theorem blockQuadForm_apply (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ)
    (w : m → ℝ) (v : n → ℝ) :
    blockQuadForm P0 P1 Pc w v =
      w ⬝ᵥ (P0 *ᵥ w) + 2 * (w ⬝ᵥ (P1 *ᵥ v)) + v ⬝ᵥ (Pc *ᵥ v) := by rfl

/-- The block quadratic form equals the quadratic form of `fromBlocks P0 P1 P1ᵀ Pc` evaluated
at `Sum.elim w v`. -/
theorem blockQuadForm_eq_fromBlocks (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ)
    (w : m → ℝ) (v : n → ℝ) :
    Sum.elim w v ⬝ᵥ (fromBlocks P0 P1 P1ᵀ Pc *ᵥ Sum.elim w v) =
      blockQuadForm P0 P1 Pc w v := by
  have h1 : Sum.elim w v ⬝ᵥ (fromBlocks P0 P1 P1ᵀ Pc *ᵥ Sum.elim w v) =
      w ⬝ᵥ (P0 *ᵥ w + P1 *ᵥ v) + v ⬝ᵥ (P1ᵀ *ᵥ w + Pc *ᵥ v) := by
    rw [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rfl
  have hcross : v ⬝ᵥ (P1ᵀ *ᵥ w) = w ⬝ᵥ (P1 *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [h1, dotProduct_add, dotProduct_add, hcross, blockQuadForm_apply]
  ring

/-- The constrained Lagrangian `blockQuadForm P0 P1 Pc w v + lam * (1 - vᵀ J v)`. -/
def blockLagrangian (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc J : Matrix n n ℝ)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) : ℝ :=
  blockQuadForm P0 P1 Pc w v + lam * (1 - v ⬝ᵥ (J *ᵥ v))

/-- Definitional formula for `blockLagrangian`. -/
theorem blockLagrangian_def (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc J : Matrix n n ℝ)
    (lam : ℝ) :
    blockLagrangian P0 P1 Pc J lam = fun w v ↦
      blockQuadForm P0 P1 Pc w v + lam * (1 - v ⬝ᵥ (J *ᵥ v)) := by rfl

/-- Pointwise evaluation of `blockLagrangian`. -/
@[simp]
theorem blockLagrangian_apply (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc J : Matrix n n ℝ)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) :
    blockLagrangian P0 P1 Pc J lam w v =
      w ⬝ᵥ (P0 *ᵥ w) + 2 * (w ⬝ᵥ (P1 *ᵥ v)) + v ⬝ᵥ (Pc *ᵥ v) +
        lam * (1 - v ⬝ᵥ (J *ᵥ v)) := by rfl

/-- First-order stationarity of `(w, v)` with multiplier `lam` for minimizing `blockQuadForm`
subject to `vᵀ J v = 1`. -/
def IsLagrangianStationary (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc J : Matrix n n ℝ)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) : Prop :=
  P0 *ᵥ w + P1 *ᵥ v = 0 ∧ P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v) = 0 ∧ v ⬝ᵥ (J *ᵥ v) = 1

/-- Definitional characterization of `IsLagrangianStationary`. -/
@[simp]
theorem isLagrangianStationary_iff (P0 : Matrix m m ℝ) (P1 : Matrix m n ℝ) (Pc J : Matrix n n ℝ)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) :
    IsLagrangianStationary P0 P1 Pc J lam w v ↔
      P0 *ᵥ w + P1 *ᵥ v = 0 ∧ P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v) = 0 ∧
        v ⬝ᵥ (J *ᵥ v) = 1 :=
  Iff.rfl

private theorem dotProduct_symm_swap {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.IsSymm) (x y : k → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private theorem quad_expand_symm {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.IsSymm) (x dx : k → ℝ) (t : ℝ) :
    (x + t • dx) ⬝ᵥ (A *ᵥ (x + t • dx)) =
      x ⬝ᵥ (A *ᵥ x) + (2 * (dx ⬝ᵥ (A *ᵥ x))) * t + (dx ⬝ᵥ (A *ᵥ dx)) * t ^ 2 := by
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_symm_swap hA x dx]
  simp only [smul_eq_mul]
  ring

/-- Directional derivative of `blockLagrangian` at `(w, v)` along `(dw, dv)`. -/
theorem hasDerivAt_blockLagrangian {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ}
    {Pc J : Matrix n n ℝ} (hP0 : P0.IsSymm) (hPc : Pc.IsSymm) (hJ : J.IsSymm)
    (lam : ℝ) (w dw : m → ℝ) (v dv : n → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ blockLagrangian P0 P1 Pc J lam (w + t • dw) (v + t • dv))
      (2 * (dw ⬝ᵥ (P0 *ᵥ w + P1 *ᵥ v)) +
        2 * (dv ⬝ᵥ (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v)))) 0 := by
  let c0 : ℝ := blockLagrangian P0 P1 Pc J lam w v
  let c1 : ℝ := 2 * (dw ⬝ᵥ (P0 *ᵥ w + P1 *ᵥ v)) +
    2 * (dv ⬝ᵥ (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v)))
  let c2 : ℝ := dw ⬝ᵥ (P0 *ᵥ dw) + 2 * (dw ⬝ᵥ (P1 *ᵥ dv)) +
    dv ⬝ᵥ (Pc *ᵥ dv) - lam * (dv ⬝ᵥ (J *ᵥ dv))
  have hfun : (fun t : ℝ ↦ blockLagrangian P0 P1 Pc J lam (w + t • dw) (v + t • dv)) =
      fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 := by
    funext t
    have hcross : w ⬝ᵥ (P1 *ᵥ dv) = dv ⬝ᵥ (P1ᵀ *ᵥ w) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    rw [blockLagrangian_apply, quad_expand_symm hP0, quad_expand_symm hPc, quad_expand_symm hJ]
    simp only [c0, c1, c2, blockLagrangian_apply, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
    ring
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ c0 + c1 * t) (0 + c1 * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).const_mul c1)
  have hd2 : HasDerivAt (fun t : ℝ ↦ c2 * t ^ 2) (c2 * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul c2
  have hd : HasDerivAt (fun t : ℝ ↦ (c0 + c1 * t) + c2 * t ^ 2)
      ((0 + c1 * 1) + c2 * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    hd1.add hd2
  convert hd using 1
  simp [c1]

/-- Vanishing of all directional derivatives of `blockLagrangian` at `(w, v)` is equivalent to
the two linear stationarity equations. -/
theorem forall_deriv_blockLagrangian_eq_zero_iff {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ}
    {Pc J : Matrix n n ℝ} (hP0 : P0.IsSymm) (hPc : Pc.IsSymm) (hJ : J.IsSymm)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) :
    (∀ (dw : m → ℝ) (dv : n → ℝ),
      deriv (fun t : ℝ ↦ blockLagrangian P0 P1 Pc J lam (w + t • dw) (v + t • dv)) 0 = 0) ↔
      P0 *ᵥ w + P1 *ᵥ v = 0 ∧ P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v) = 0 := by
  constructor
  · intro h
    have h1 : (P0 *ᵥ w + P1 *ᵥ v) ⬝ᵥ (P0 *ᵥ w + P1 *ᵥ v) = 0 := by
      have h0 := h (P0 *ᵥ w + P1 *ᵥ v) 0
      rw [(hasDerivAt_blockLagrangian hP0 hPc hJ lam w (P0 *ᵥ w + P1 *ᵥ v) v 0).deriv,
        zero_dotProduct, mul_zero, add_zero] at h0
      linarith
    have h2 : (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v)) ⬝ᵥ
        (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v)) = 0 := by
      have h0 := h 0 (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v))
      rw [(hasDerivAt_blockLagrangian hP0 hPc hJ lam w 0 v
        (P1ᵀ *ᵥ w + Pc *ᵥ v - lam • (J *ᵥ v))).deriv, zero_dotProduct, mul_zero, zero_add] at h0
      linarith
    exact ⟨dotProduct_self_eq_zero.mp h1, dotProduct_self_eq_zero.mp h2⟩
  · rintro ⟨hw, hv⟩ dw dv
    rw [(hasDerivAt_blockLagrangian hP0 hPc hJ lam w dw v dv).deriv, hw, hv]
    simp

/-- `IsLagrangianStationary` holds if and only if all directional derivatives of
`blockLagrangian` vanish and the constraint `vᵀ J v = 1` holds. -/
theorem isLagrangianStationary_iff_deriv {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ}
    {Pc J : Matrix n n ℝ} (hP0 : P0.IsSymm) (hPc : Pc.IsSymm) (hJ : J.IsSymm)
    (lam : ℝ) (w : m → ℝ) (v : n → ℝ) :
    IsLagrangianStationary P0 P1 Pc J lam w v ↔
      (∀ (dw : m → ℝ) (dv : n → ℝ),
        deriv (fun t : ℝ ↦ blockLagrangian P0 P1 Pc J lam (w + t • dw) (v + t • dv)) 0 = 0) ∧
      v ⬝ᵥ (J *ᵥ v) = 1 := by
  rw [isLagrangianStationary_iff, forall_deriv_blockLagrangian_eq_zero_iff hP0 hPc hJ, and_assoc]

private theorem isSymm_of_posDef {k : Type*} {A : Matrix k k ℝ} (hA : A.PosDef) :
    A.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian.eq

private theorem isSymm_inv_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, transpose_nonsing_inv, (isSymm_of_posDef hA).eq]

/-- Schur-complement completion-of-squares identity for `blockQuadForm`. -/
theorem blockQuadForm_eq_schur [DecidableEq m] {P0 : Matrix m m ℝ} (hP0 : P0.PosDef)
    (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) (w : m → ℝ) (v : n → ℝ) :
    blockQuadForm P0 P1 Pc w v =
      (w + P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P0 *ᵥ (w + P0⁻¹ *ᵥ (P1 *ᵥ v))) +
        v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := by
  have hdet : IsUnit P0.det := hP0.det_pos.ne'.isUnit
  have hP0_mul : P0 * P0⁻¹ = 1 := mul_nonsing_inv P0 hdet
  have hinv_mul : P0⁻¹ * P0 = 1 := nonsing_inv_mul P0 hdet
  have hinv_sym : P0⁻¹.IsSymm := isSymm_inv_of_posDef hP0
  have h1 : P0 *ᵥ (w + P0⁻¹ *ᵥ (P1 *ᵥ v)) = P0 *ᵥ w + P1 *ᵥ v := by
    rw [mulVec_add, mulVec_mulVec, hP0_mul, one_mulVec]
  have h2 : (P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P0 *ᵥ w) = w ⬝ᵥ (P1 *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hinv_sym.eq, mulVec_mulVec,
      hinv_mul, one_mulVec, dotProduct_comm]
  have h3 : (P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P1 *ᵥ v) = v ⬝ᵥ ((P1ᵀ * P0⁻¹ * P1) *ᵥ v) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct_comm]
  rw [h1, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, schurMatrix_def, sub_mulVec,
    dotProduct_sub, blockQuadForm_apply]
  ring

omit [Fintype n] in
/-- The Schur complement of a symmetric block matrix with positive-definite `P0` is symmetric. -/
theorem schurMatrix_isSymm [DecidableEq m] {P0 : Matrix m m ℝ} (hP0 : P0.PosDef)
    (P1 : Matrix m n ℝ) {Pc : Matrix n n ℝ} (hPc : Pc.IsSymm) :
    (schurMatrix P0 P1 Pc).IsSymm := by
  rw [schurMatrix_def, Matrix.IsSymm, transpose_sub, hPc.eq, transpose_mul, transpose_mul,
    transpose_transpose, (isSymm_inv_of_posDef hP0).eq, Matrix.mul_assoc]

omit [Fintype n] in
/-- If the block matrix `fromBlocks P0 P1 P1ᵀ Pc` is positive definite, then both `P0` and its
Schur complement `schurMatrix P0 P1 Pc` are positive definite. -/
theorem schurMatrix_posDef_of_block_posDef [DecidableEq m] [Finite n] {P0 : Matrix m m ℝ}
    {P1 : Matrix m n ℝ} {Pc : Matrix n n ℝ}
    (hB : (fromBlocks P0 P1 P1ᵀ Pc).PosDef) :
    P0.PosDef ∧ (schurMatrix P0 P1 Pc).PosDef := by
  have := Fintype.ofFinite n
  have hBsym : (fromBlocks P0 P1 P1ᵀ Pc).IsSymm := isSymm_of_posDef hB
  have hP0sym : P0.IsSymm := by
    ext i j
    have h := congrFun (congrFun hBsym (Sum.inl i)) (Sum.inl j)
    simpa [fromBlocks_transpose] using h
  have hPcsym : Pc.IsSymm := by
    ext i j
    have h := congrFun (congrFun hBsym (Sum.inr i)) (Sum.inr j)
    simpa [fromBlocks_transpose] using h
  have hP0 : P0.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP0sym.eq,
      fun w hw ↦ ?_⟩
    have hne : (Sum.elim w (0 : n → ℝ)) ≠ 0 := fun h0 ↦ hw (by
      ext i; exact congrFun h0 (Sum.inl i))
    have hpos := hB.dotProduct_mulVec_pos hne
    have hval : Sum.elim w (0 : n → ℝ) ⬝ᵥ
        (fromBlocks P0 P1 P1ᵀ Pc *ᵥ Sum.elim w (0 : n → ℝ)) = w ⬝ᵥ (P0 *ᵥ w) := by
      rw [blockQuadForm_eq_fromBlocks, blockQuadForm_apply]
      simp
    simpa [hval] using hpos
  refine ⟨hP0, ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
        (schurMatrix_isSymm hP0 P1 hPcsym).eq,
    fun v hv ↦ ?_⟩
  let w : m → ℝ := -(P0⁻¹ *ᵥ (P1 *ᵥ v))
  have hne : Sum.elim w v ≠ 0 := fun h0 ↦ hv (by
    ext j; exact congrFun h0 (Sum.inr j))
  have hpos := hB.dotProduct_mulVec_pos hne
  have hval : Sum.elim w v ⬝ᵥ (fromBlocks P0 P1 P1ᵀ Pc *ᵥ Sum.elim w v) =
      v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := by
    rw [blockQuadForm_eq_fromBlocks, blockQuadForm_eq_schur hP0]
    simp [w]
  simpa [hval] using hpos

omit [Fintype n] in
/-- If `fromBlocks P0 P1 P1ᵀ Pc` is positive semidefinite and `P0` is positive definite, then
`schurMatrix P0 P1 Pc` is positive semidefinite. -/
theorem schurMatrix_posSemidef_of_block_posSemidef [DecidableEq m] [Finite n] {P0 : Matrix m m ℝ}
    {P1 : Matrix m n ℝ} {Pc : Matrix n n ℝ}
    (hB : (fromBlocks P0 P1 P1ᵀ Pc).PosSemidef) (hP0 : P0.PosDef) :
    (schurMatrix P0 P1 Pc).PosSemidef := by
  have := Fintype.ofFinite n
  have hBsym : (fromBlocks P0 P1 P1ᵀ Pc).IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
    exact hB.isHermitian.eq
  have hPcsym : Pc.IsSymm := by
    ext i j
    have h := congrFun (congrFun hBsym (Sum.inr i)) (Sum.inr j)
    simpa [fromBlocks_transpose] using h
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
        (schurMatrix_isSymm hP0 P1 hPcsym).eq,
    fun v ↦ ?_⟩
  let w : m → ℝ := -(P0⁻¹ *ᵥ (P1 *ᵥ v))
  have hnn := hB.dotProduct_mulVec_nonneg (Sum.elim w v)
  have hval : Sum.elim w v ⬝ᵥ (fromBlocks P0 P1 P1ᵀ Pc *ᵥ Sum.elim w v) =
      v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := by
    rw [blockQuadForm_eq_fromBlocks, blockQuadForm_eq_schur hP0]
    simp [w]
  simpa [hval] using hnn

/-- The Schur complement quadratic form is a lower bound for `blockQuadForm`. -/
theorem blockQuadForm_ge_schur [DecidableEq m] {P0 : Matrix m m ℝ} (hP0 : P0.PosDef)
    (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) (w : m → ℝ) (v : n → ℝ) :
    v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) ≤ blockQuadForm P0 P1 Pc w v := by
  rw [blockQuadForm_eq_schur hP0]
  have hnn : 0 ≤ (w + P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P0 *ᵥ (w + P0⁻¹ *ᵥ (P1 *ᵥ v))) := by
    simpa using hP0.posSemidef.dotProduct_mulVec_nonneg (w + P0⁻¹ *ᵥ (P1 *ᵥ v))
  linarith

/-- Equality holds in `blockQuadForm_ge_schur` if and only if `w = -(P0⁻¹ *ᵥ (P1 *ᵥ v))`. -/
theorem blockQuadForm_eq_schur_iff [DecidableEq m] {P0 : Matrix m m ℝ} (hP0 : P0.PosDef)
    (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ) (w : m → ℝ) (v : n → ℝ) :
    blockQuadForm P0 P1 Pc w v = v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) ↔
      w = -(P0⁻¹ *ᵥ (P1 *ᵥ v)) := by
  rw [blockQuadForm_eq_schur hP0]
  constructor
  · intro heq
    have hzero : (w + P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P0 *ᵥ (w + P0⁻¹ *ᵥ (P1 *ᵥ v))) = 0 := by linarith
    have hu : w + P0⁻¹ *ᵥ (P1 *ᵥ v) = 0 := by
      by_contra hne
      have hpos : 0 < (w + P0⁻¹ *ᵥ (P1 *ᵥ v)) ⬝ᵥ (P0 *ᵥ (w + P0⁻¹ *ᵥ (P1 *ᵥ v))) := by
        simpa using hP0.dotProduct_mulVec_pos hne
      linarith
    exact eq_neg_of_add_eq_zero_left hu
  · intro hw
    rw [hw, neg_add_cancel, mulVec_zero, dotProduct_zero, zero_add]

/-- Characterization of `IsLagrangianStationary` in terms of the reduced eigenproblem for
`J * schurMatrix P0 P1 Pc`. -/
theorem isLagrangianStationary_iff_eigenvector [DecidableEq m] [DecidableEq n]
    {P0 : Matrix m m ℝ} (hP0 : P0.PosDef) (P1 : Matrix m n ℝ) (Pc : Matrix n n ℝ)
    {J : Matrix n n ℝ} (hJsq : J * J = 1) (lam : ℝ) (w : m → ℝ) (v : n → ℝ) :
    IsLagrangianStationary P0 P1 Pc J lam w v ↔
      w = -(P0⁻¹ *ᵥ (P1 *ᵥ v)) ∧ (J * schurMatrix P0 P1 Pc) *ᵥ v = lam • v ∧
        v ⬝ᵥ (J *ᵥ v) = 1 := by
  have hdet : IsUnit P0.det := hP0.det_pos.ne'.isUnit
  have hP0_mul : P0 * P0⁻¹ = 1 := mul_nonsing_inv P0 hdet
  have hinv_mul : P0⁻¹ * P0 = 1 := nonsing_inv_mul P0 hdet
  have hw_iff : P0 *ᵥ w + P1 *ᵥ v = 0 ↔ w = -(P0⁻¹ *ᵥ (P1 *ᵥ v)) := by
    constructor
    · intro h
      have h' : P0 *ᵥ w = -(P1 *ᵥ v) := eq_neg_of_add_eq_zero_left h
      have := congrArg (P0⁻¹ *ᵥ ·) h'
      simpa [mulVec_mulVec, hinv_mul, mulVec_neg] using this
    · intro hw
      rw [hw, mulVec_neg, mulVec_mulVec, hP0_mul, one_mulVec, neg_add_cancel]
  rw [isLagrangianStationary_iff, hw_iff]
  refine and_congr_right fun hw ↦ and_congr_left fun _ ↦ ?_
  have hsub : P1ᵀ *ᵥ w + Pc *ᵥ v = schurMatrix P0 P1 Pc *ᵥ v := by
    rw [hw, mulVec_neg, schurMatrix_def, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec]
    abel
  rw [hsub, sub_eq_zero]
  constructor
  · intro h
    have := congrArg (J *ᵥ ·) h
    simpa [mulVec_mulVec, mulVec_smul, hJsq] using this
  · intro h
    have := congrArg (J *ᵥ ·) h
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hJsq, mulVec_smul] using this

/-- At any stationary point, the objective `blockQuadForm` equals the Lagrange multiplier `lam`. -/
theorem blockQuadForm_eq_eigenvalue_of_stationary [DecidableEq n]
    {P0 : Matrix m m ℝ} (hP0 : P0.PosDef) {P1 : Matrix m n ℝ} {Pc J : Matrix n n ℝ}
    (hJsq : J * J = 1) {lam : ℝ} {w : m → ℝ} {v : n → ℝ}
    (hstat : IsLagrangianStationary P0 P1 Pc J lam w v) :
    blockQuadForm P0 P1 Pc w v = lam := by
  classical
  obtain ⟨hw, heig, hcon⟩ :=
    (isLagrangianStationary_iff_eigenvector hP0 P1 Pc hJsq lam w v).mp hstat
  have hschur : schurMatrix P0 P1 Pc *ᵥ v = lam • (J *ᵥ v) := by
    have := congrArg (J *ᵥ ·) heig
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hJsq, mulVec_smul] using this
  rw [(blockQuadForm_eq_schur_iff hP0 P1 Pc w v).mpr hw, hschur, dotProduct_smul, hcon,
    smul_eq_mul, mul_one]

/-- When the Schur complement is positive semidefinite, every stationary multiplier is
non-negative. -/
theorem eigenvalue_nonneg_of_stationary [DecidableEq m] [DecidableEq n]
    {P0 : Matrix m m ℝ} (hP0 : P0.PosDef) {P1 : Matrix m n ℝ} {Pc J : Matrix n n ℝ}
    (hS : (schurMatrix P0 P1 Pc).PosSemidef) (hJsq : J * J = 1)
    {lam : ℝ} {w : m → ℝ} {v : n → ℝ}
    (hstat : IsLagrangianStationary P0 P1 Pc J lam w v) :
    0 ≤ lam := by
  rw [← blockQuadForm_eq_eigenvalue_of_stationary hP0 hJsq hstat]
  have hge := blockQuadForm_ge_schur hP0 P1 Pc w v
  have hnn : 0 ≤ v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := by
    simpa using hS.dotProduct_mulVec_nonneg v
  linarith

end BlockQuadForm

/-! ### Part 2: Global Optimality under Positive-Definite Schur Complement -/

section GlobalOptimality

variable {n : Type*} [Fintype n]

/-- `lam` is a minimal non-negative real eigenvalue of the matrix `A`. -/
def IsMinNonnegEigenvalue (A : Matrix n n ℝ) (lam : ℝ) : Prop :=
  (∃ u : n → ℝ, u ≠ 0 ∧ A *ᵥ u = lam • u) ∧ 0 ≤ lam ∧
    ∀ (μ : ℝ) (u : n → ℝ), u ≠ 0 → 0 ≤ μ → A *ᵥ u = μ • u → lam ≤ μ

/-- Definitional characterization of `IsMinNonnegEigenvalue`. -/
@[simp]
theorem isMinNonnegEigenvalue_iff (A : Matrix n n ℝ) (lam : ℝ) :
    IsMinNonnegEigenvalue A lam ↔
      (∃ u : n → ℝ, u ≠ 0 ∧ A *ᵥ u = lam • u) ∧ 0 ≤ lam ∧
        ∀ (μ : ℝ) (u : n → ℝ), u ≠ 0 → 0 ≤ μ → A *ᵥ u = μ • u → lam ≤ μ :=
  Iff.rfl

/-- A minimal non-negative eigenvalue of `A` is unique. -/
theorem eq_of_isMinNonnegEigenvalue {A : Matrix n n ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : IsMinNonnegEigenvalue A lam₁) (h₂ : IsMinNonnegEigenvalue A lam₂) :
    lam₁ = lam₂ := by
  obtain ⟨⟨u₁, hu₁, he₁⟩, hnn₁, hmin₁⟩ := h₁
  obtain ⟨⟨u₂, hu₂, he₂⟩, hnn₂, hmin₂⟩ := h₂
  exact le_antisymm (hmin₁ lam₂ u₂ hu₂ hnn₂ he₂) (hmin₂ lam₁ u₁ hu₁ hnn₁ he₁)

section SpectralReduction

variable [DecidableEq n]

private noncomputable def posDefSqrt {S : Matrix n n ℝ} (hS : S.PosDef) : Matrix n n ℝ :=
  (hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
    diagonal (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k)) *
    (hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ

private noncomputable def posDefInvSqrt {S : Matrix n n ℝ} (hS : S.PosDef) : Matrix n n ℝ :=
  (hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
    diagonal (fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹) *
    (hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ

private theorem posDef_eigenvalues_pos {S : Matrix n n ℝ} (hS : S.PosDef) (k : n) :
    0 < hS.isHermitian.eigenvalues k := by
  let u : n → ℝ := ⇑(hS.isHermitian.eigenvectorBasis k)
  have hu_eig : S *ᵥ u = hS.isHermitian.eigenvalues k • u :=
    hS.isHermitian.mulVec_eigenvectorBasis k
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h1 : ‖hS.isHermitian.eigenvectorBasis k‖ = 1 :=
      hS.isHermitian.eigenvectorBasis.orthonormal.1 k
    have h2 : ‖hS.isHermitian.eigenvectorBasis k‖ ^ 2 = ∑ i, (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u]
    have h3 : u ⬝ᵥ u = ∑ i, (u i) ^ 2 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h3, ← h2, h1, one_pow]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hu_norm
    exact zero_ne_one hu_norm
  have hpos : 0 < u ⬝ᵥ (S *ᵥ u) := by
    simpa using hS.dotProduct_mulVec_pos hu_ne
  rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one] at hpos
  exact hpos

private theorem conj_diagonal_mul_conj_diagonal {U : Matrix n n ℝ} (hUtU : Uᵀ * U = 1)
    (d₁ d₂ : n → ℝ) :
    (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) =
      U * diagonal (fun k ↦ d₁ k * d₂ k) * Uᵀ := by
  have hdiag : diagonal d₁ * diagonal d₂ = diagonal (fun k ↦ d₁ k * d₂ k) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have h0 : (if i = j then d₁ i * d₂ i else 0) = 0 := by simp [hij]
      rw [h0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik
        simp [hij]
      · simp [hik]
  calc (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ)
      = U * diagonal d₁ * (Uᵀ * U) * diagonal d₂ * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal d₁ * diagonal d₂) * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U (diagonal d₁) (diagonal d₂)]
    _ = U * diagonal (fun k ↦ d₁ k * d₂ k) * Uᵀ := by rw [hdiag]

private theorem posDefInvSqrt_isSymm {S : Matrix n n ℝ} (hS : S.PosDef) :
    (posDefInvSqrt hS).IsSymm := by
  let U : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary
  let d : n → ℝ := fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹
  change (U * diagonal d * Uᵀ)ᵀ = U * diagonal d * Uᵀ
  have hd : (diagonal d)ᵀ = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.transpose_apply]
    · simp [Matrix.transpose_apply, h, Ne.symm h]
  rw [transpose_mul, transpose_mul, transpose_transpose, hd, ← Matrix.mul_assoc]

private theorem posDefSqrt_mul_self {S : Matrix n n ℝ} (hS : S.PosDef) :
    posDefSqrt hS * posDefSqrt hS = S := by
  let U : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eigenvectorUnitary.prop.1
  have hspec : S = U * diagonal hS.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.spectral_theorem
  have hf : (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k) *
      Real.sqrt (hS.isHermitian.eigenvalues k)) = hS.isHermitian.eigenvalues := by
    funext k
    exact Real.mul_self_sqrt (le_of_lt (posDef_eigenvalues_pos hS k))
  change (U * diagonal (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k)) * Uᵀ) *
    (U * diagonal (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k)) * Uᵀ) = S
  rw [conj_diagonal_mul_conj_diagonal hUtU, hf, ← hspec]

private theorem posDefInvSqrt_mul_sqrt {S : Matrix n n ℝ} (hS : S.PosDef) :
    posDefInvSqrt hS * posDefSqrt hS = 1 := by
  let U : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eigenvectorUnitary.prop.1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eigenvectorUnitary.prop.2
  have hf : (fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹ *
      Real.sqrt (hS.isHermitian.eigenvalues k)) = fun _ ↦ (1 : ℝ) := by
    funext k
    exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (posDef_eigenvalues_pos hS k)))
  have hd1 : diagonal (fun _ : n ↦ (1 : ℝ)) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  change (U * diagonal (fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹) * Uᵀ) *
    (U * diagonal (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k)) * Uᵀ) = 1
  rw [conj_diagonal_mul_conj_diagonal hUtU, hf, hd1, Matrix.mul_one, hUUt]

private theorem posDefSqrt_mul_invSqrt {S : Matrix n n ℝ} (hS : S.PosDef) :
    posDefSqrt hS * posDefInvSqrt hS = 1 := by
  let U : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eigenvectorUnitary.prop.1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eigenvectorUnitary.prop.2
  have hf : (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k) *
      (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext k
    exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (posDef_eigenvalues_pos hS k)))
  have hd1 : diagonal (fun _ : n ↦ (1 : ℝ)) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  change (U * diagonal (fun k ↦ Real.sqrt (hS.isHermitian.eigenvalues k)) * Uᵀ) *
    (U * diagonal (fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹) * Uᵀ) = 1
  rw [conj_diagonal_mul_conj_diagonal hUtU, hf, hd1, Matrix.mul_one, hUUt]

private theorem posDefInvSqrt_mul_self_mul_invSqrt {S : Matrix n n ℝ} (hS : S.PosDef) :
    posDefInvSqrt hS * S * posDefInvSqrt hS = 1 := by
  calc posDefInvSqrt hS * S * posDefInvSqrt hS
      = posDefInvSqrt hS * (posDefSqrt hS * posDefSqrt hS) * posDefInvSqrt hS := by
          rw [posDefSqrt_mul_self hS]
    _ = (posDefInvSqrt hS * posDefSqrt hS) * (posDefSqrt hS * posDefInvSqrt hS) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDefInvSqrt_mul_sqrt hS, posDefSqrt_mul_invSqrt hS, Matrix.mul_one]

private theorem posDefInvSqrt_mul_symm_mul_invSqrt {S J : Matrix n n ℝ} (hS : S.PosDef)
    (hJsym : J.IsSymm) :
    (posDefInvSqrt hS * J * posDefInvSqrt hS).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, (posDefInvSqrt_isSymm hS).eq, hJsym.eq,
    ← Matrix.mul_assoc]

private theorem mulVec_invSqrt_quad_S {S : Matrix n n ℝ} (hS : S.PosDef) (z : n → ℝ) :
    (posDefInvSqrt hS *ᵥ z) ⬝ᵥ (S *ᵥ (posDefInvSqrt hS *ᵥ z)) = z ⬝ᵥ z := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, (posDefInvSqrt_isSymm hS).eq,
    mulVec_mulVec, mulVec_mulVec, posDefInvSqrt_mul_self_mul_invSqrt hS,
    one_mulVec, dotProduct_comm]

private theorem mulVec_invSqrt_quad_J {S : Matrix n n ℝ} (hS : S.PosDef) (J : Matrix n n ℝ)
    (z : n → ℝ) :
    (posDefInvSqrt hS *ᵥ z) ⬝ᵥ (J *ᵥ (posDefInvSqrt hS *ᵥ z)) =
      z ⬝ᵥ ((posDefInvSqrt hS * J * posDefInvSqrt hS) *ᵥ z) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, (posDefInvSqrt_isSymm hS).eq,
    mulVec_mulVec, mulVec_mulVec, dotProduct_comm]

private theorem eigvec_H_iff_JS {S : Matrix n n ℝ} (hS : S.PosDef) {J : Matrix n n ℝ}
    (hJsq : J * J = 1) {lam : ℝ} (hlam : lam ≠ 0) (v : n → ℝ) :
    (posDefInvSqrt hS * J * posDefInvSqrt hS) *ᵥ (posDefSqrt hS *ᵥ v) =
        lam⁻¹ • (posDefSqrt hS *ᵥ v) ↔
      (J * S) *ᵥ v = lam • v := by
  have hsqrt_sq : posDefSqrt hS * posDefSqrt hS = S := posDefSqrt_mul_self hS
  have hleft : (posDefInvSqrt hS * J * posDefInvSqrt hS) *ᵥ (posDefSqrt hS *ᵥ v) =
      posDefInvSqrt hS *ᵥ (J *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, posDefInvSqrt_mul_sqrt hS,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hleft]
  constructor
  · intro h
    have h1 := congrArg (posDefSqrt hS *ᵥ ·) h
    rw [mulVec_mulVec, posDefSqrt_mul_invSqrt hS, one_mulVec, mulVec_smul, mulVec_mulVec,
      hsqrt_sq] at h1
    have h2 := congrArg (fun x ↦ lam • (J *ᵥ x)) h1
    simp only [mulVec_mulVec, hJsq, one_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hlam,
      one_smul] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg (J *ᵥ ·) h
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hJsq, Matrix.one_mul, mulVec_smul] at h1
    have h2 := congrArg (fun x ↦ lam⁻¹ • (posDefInvSqrt hS *ᵥ x)) h1
    simp only [mulVec_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul] at h2
    have h3 : posDefInvSqrt hS *ᵥ (S *ᵥ v) = posDefSqrt hS *ᵥ v := by
      calc posDefInvSqrt hS *ᵥ (S *ᵥ v)
          = (posDefInvSqrt hS * S) *ᵥ v := mulVec_mulVec _ _ _
        _ = (posDefInvSqrt hS * (posDefSqrt hS * posDefSqrt hS)) *ᵥ v := by rw [hsqrt_sq]
        _ = ((posDefInvSqrt hS * posDefSqrt hS) * posDefSqrt hS) *ᵥ v := by
            rw [Matrix.mul_assoc]
        _ = posDefSqrt hS *ᵥ v := by rw [posDefInvSqrt_mul_sqrt hS, Matrix.one_mul]
    rw [h3] at h2
    exact h2.symm

private theorem spectral_quad_repr {H : Matrix n n ℝ} (hH : H.IsHermitian) (z : n → ℝ) :
    let U : Matrix n n ℝ := hH.eigenvectorUnitary
    let c : n → ℝ := Uᵀ *ᵥ z
    z ⬝ᵥ z = ∑ k, (c k) ^ 2 ∧
      z ⬝ᵥ (H *ᵥ z) = ∑ k, hH.eigenvalues k * (c k) ^ 2 ∧
      (∀ μ : ℝ, H *ᵥ z = μ • z ↔ ∀ k, hH.eigenvalues k * c k = μ * c k) := by
  intro U c
  have hU_mem := hH.eigenvectorUnitary.prop
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU_mem.1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU_mem.2
  have hspec : H = U * diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hs
  have hHz_eq : H *ᵥ z = (U * diagonal hH.eigenvalues * Uᵀ) *ᵥ z :=
    congrArg (· *ᵥ z) hspec
  have hnorm : z ⬝ᵥ z = ∑ k, (c k) ^ 2 := by
    have hcc : c ⬝ᵥ c = z ⬝ᵥ z := by
      simp only [c]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hUUt, one_mulVec]
    rw [← hcc, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hquad : z ⬝ᵥ (H *ᵥ z) = ∑ k, hH.eigenvalues k * (c k) ^ 2 := by
    have h1 : z ⬝ᵥ (H *ᵥ z) = c ⬝ᵥ (diagonal hH.eigenvalues *ᵥ c) := by
      rw [hHz_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose]
    rw [h1, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mulVec_diagonal]
    ring
  refine ⟨hnorm, hquad, fun μ ↦ ?_⟩
  constructor
  · intro heig k
    have h1 := congrArg (Uᵀ *ᵥ ·) heig
    rw [hHz_eq, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      ← mulVec_mulVec, mulVec_smul] at h1
    have hk := congrFun h1 k
    simpa [c, mulVec_diagonal] using hk
  · intro hk
    have h1 : diagonal hH.eigenvalues *ᵥ c = μ • c := by
      ext k
      simpa [mulVec_diagonal] using hk k
    have h2 := congrArg (U *ᵥ ·) h1
    rw [mulVec_smul] at h2
    calc H *ᵥ z
        = (U * diagonal hH.eigenvalues * Uᵀ) *ᵥ z := hHz_eq
      _ = U *ᵥ (diagonal hH.eigenvalues *ᵥ c) := by
          simp only [c, mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (U *ᵥ c) := h2
      _ = μ • z := by simp only [c, mulVec_mulVec, hUUt, one_mulVec]

/-- Existence and complete characterization of the minimal positive eigenvalue `lam_star` of
`J * S` when `S` is positive definite and `J` is a symmetric involution with a positive
direction. -/
theorem exists_minPosEigenvalue [Nonempty n] {S J : Matrix n n ℝ} (hS : S.PosDef)
    (hJsym : J.IsSymm) (hJsq : J * J = 1) (hJpos : ∃ u : n → ℝ, 0 < u ⬝ᵥ (J *ᵥ u)) :
    ∃ lam_star : ℝ, 0 < lam_star ∧
      (∃ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 ∧ (J * S) *ᵥ v = lam_star • v) ∧
      (∀ (lam : ℝ) (v : n → ℝ), v ≠ 0 → 0 ≤ lam → (J * S) *ᵥ v = lam • v → lam_star ≤ lam) ∧
      (∀ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 → lam_star ≤ v ⬝ᵥ (S *ᵥ v)) ∧
      (∀ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 →
        (v ⬝ᵥ (S *ᵥ v) = lam_star ↔ (J * S) *ᵥ v = lam_star • v)) := by
  let H : Matrix n n ℝ := posDefInvSqrt hS * J * posDefInvSqrt hS
  have hHsym : H.IsSymm := posDefInvSqrt_mul_symm_mul_invSqrt hS hJsym
  have hH : H.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hHsym.eq
  let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
  have hle_max : ∀ k : n, hH.eigenvalues k ≤ μ_max :=
    fun k ↦ Finset.le_sup' hH.eigenvalues (Finset.mem_univ k)
  have hμ_pos : 0 < μ_max := by
    obtain ⟨u, hu⟩ := hJpos
    let z : n → ℝ := posDefSqrt hS *ᵥ u
    have hz : z ⬝ᵥ (H *ᵥ z) = u ⬝ᵥ (J *ᵥ u) := by
      have hu_eq : posDefInvSqrt hS *ᵥ z = u := by
        simp only [z, mulVec_mulVec, posDefInvSqrt_mul_sqrt hS, one_mulVec]
      simpa [H, hu_eq] using (mulVec_invSqrt_quad_J hS J z).symm
    obtain ⟨_, hquad, _⟩ := spectral_quad_repr hH z
    have hsum_pos : 0 < ∑ k : n,
        hH.eigenvalues k * ((hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ z) k ^ 2 := by
      linarith
    by_contra hle
    push Not at hle
    have hsum_nonpos : ∑ k : n,
        hH.eigenvalues k * ((hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ z) k ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      exact mul_nonpos_of_nonpos_of_nonneg (le_trans (hle_max k) hle) (sq_nonneg _)
    linarith
  have hμ_ne : μ_max ≠ 0 := ne_of_gt hμ_pos
  let lam_star : ℝ := μ_max⁻¹
  have hlam_pos : 0 < lam_star := inv_pos.mpr hμ_pos
  have hlam_ne : lam_star ≠ 0 := ne_of_gt hlam_pos
  have hrayleigh : ∀ z : n → ℝ, z ⬝ᵥ (H *ᵥ z) ≤ μ_max * (z ⬝ᵥ z) ∧
      (z ⬝ᵥ (H *ᵥ z) = μ_max * (z ⬝ᵥ z) ↔ H *ᵥ z = μ_max • z) := by
    intro z
    obtain ⟨hnorm, hquad, heig⟩ := spectral_quad_repr hH z
    let c : n → ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ z
    have hdiff : μ_max * (z ⬝ᵥ z) - z ⬝ᵥ (H *ᵥ z) =
        ∑ k : n, (μ_max - hH.eigenvalues k) * (c k) ^ 2 := by
      rw [hnorm, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset n), 0 ≤ (μ_max - hH.eigenvalues k) * (c k) ^ 2 :=
      fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hle_max k)) (sq_nonneg _)
    have hge : z ⬝ᵥ (H *ᵥ z) ≤ μ_max * (z ⬝ᵥ z) := by
      have hnn := Finset.sum_nonneg hterm_nn
      linarith
    refine ⟨hge, ?_⟩
    rw [heig μ_max]
    constructor
    · intro heq k
      have hsum0 : ∑ i ∈ (Finset.univ : Finset n),
          (μ_max - hH.eigenvalues i) * (c i) ^ 2 = 0 := by linarith
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hk0 with hμk | hck
      · have : hH.eigenvalues k = μ_max := by linarith
        rw [this]
      · have hck0 : ((hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ z) k = 0 := sq_eq_zero_iff.mp hck
        rw [hck0, mul_zero, mul_zero]
    · intro hk
      have hsum0 : ∑ i : n, (μ_max - hH.eigenvalues i) * (c i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := hk i
        calc (μ_max - hH.eigenvalues i) * (c i) ^ 2
            = (μ_max * c i - hH.eigenvalues i * c i) * c i := by ring
          _ = 0 := by rw [hi, sub_self, zero_mul]
      linarith
  refine ⟨lam_star, hlam_pos, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
    let z_max : n → ℝ := ⇑(hH.eigenvectorBasis k_max)
    have hz_eig : H *ᵥ z_max = μ_max • z_max := by
      have h1 := hH.mulVec_eigenvectorBasis k_max
      have h2 : hH.eigenvalues k_max = μ_max := hk_max.symm
      rw [h2] at h1
      exact h1
    have hz_norm : z_max ⬝ᵥ z_max = 1 := by
      have h1 : ‖hH.eigenvectorBasis k_max‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k_max
      have h2 : ‖hH.eigenvectorBasis k_max‖ ^ 2 = ∑ i, (z_max i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [z_max]
      have h3 : z_max ⬝ᵥ z_max = ∑ i, (z_max i) ^ 2 := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h3, ← h2, h1, one_pow]
    let v_star : n → ℝ := (Real.sqrt lam_star) • (posDefInvSqrt hS *ᵥ z_max)
    refine ⟨v_star, ?_, ?_⟩
    · have hquad : v_star ⬝ᵥ (J *ᵥ v_star) =
          (Real.sqrt lam_star) ^ 2 * (z_max ⬝ᵥ (H *ᵥ z_max)) := by
        simp only [v_star, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [mulVec_invSqrt_quad_J hS J z_max]
        ring
      rw [hquad, Real.sq_sqrt (le_of_lt hlam_pos), hz_eig, dotProduct_smul, hz_norm, smul_eq_mul,
        mul_one, inv_mul_cancel₀ hμ_ne]
    · have hsqrt_v : posDefSqrt hS *ᵥ v_star = (Real.sqrt lam_star) • z_max := by
        simp only [v_star, mulVec_smul, mulVec_mulVec, posDefSqrt_mul_invSqrt hS, one_mulVec]
      rw [← eigvec_H_iff_JS hS hJsq hlam_ne v_star, hsqrt_v, mulVec_smul, hz_eig, smul_comm]
      simp [lam_star]
  · intro lam v hv hlam_nn heig
    have hlam_ne' : lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at heig
      have hSv : S *ᵥ v = 0 := by
        have := congrArg (J *ᵥ ·) heig
        simpa [mulVec_mulVec, ← Matrix.mul_assoc, hJsq, mulVec_zero] using this
      have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_pos hv
      rw [hSv, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hlam_pos' : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam_ne')
    let z : n → ℝ := posDefSqrt hS *ᵥ v
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hv0 : v = 0 := by
        have := congrArg (posDefInvSqrt hS *ᵥ ·) hz0
        simpa [z, mulVec_mulVec, posDefInvSqrt_mul_sqrt hS, mulVec_zero] using this
      exact hv hv0
    have hz_pos : 0 < z ⬝ᵥ z := by
      have hnn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      have hne : z ⬝ᵥ z ≠ 0 := fun h0 ↦ hz_ne (dotProduct_self_eq_zero.mp h0)
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    have hHz : H *ᵥ z = lam⁻¹ • z := (eigvec_H_iff_JS hS hJsq hlam_ne' v).mpr heig
    have hle := (hrayleigh z).1
    rw [hHz, dotProduct_smul, smul_eq_mul] at hle
    have hinv_le : lam⁻¹ ≤ μ_max := by nlinarith
    have : μ_max⁻¹ ≤ (lam⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hlam_pos') hinv_le
    simpa [lam_star] using this
  · intro v hv
    let z : n → ℝ := posDefSqrt hS *ᵥ v
    have hv_eq : posDefInvSqrt hS *ᵥ z = v := by
      simp only [z, mulVec_mulVec, posDefInvSqrt_mul_sqrt hS, one_mulVec]
    have hz_J : z ⬝ᵥ (H *ᵥ z) = 1 := by
      have h := mulVec_invSqrt_quad_J hS J z
      rw [hv_eq, hv] at h
      exact h.symm
    have hz_S : z ⬝ᵥ z = v ⬝ᵥ (S *ᵥ v) := by
      have h := mulVec_invSqrt_quad_S hS z
      rw [hv_eq] at h
      exact h.symm
    have hle := (hrayleigh z).1
    rw [hz_J, hz_S] at hle
    have hmul : μ_max * lam_star ≤ μ_max * (v ⬝ᵥ (S *ᵥ v)) := by
      simpa [lam_star, mul_inv_cancel₀ hμ_ne] using hle
    exact le_of_mul_le_mul_left hmul hμ_pos
  · intro v hv
    let z : n → ℝ := posDefSqrt hS *ᵥ v
    have hv_eq : posDefInvSqrt hS *ᵥ z = v := by
      simp only [z, mulVec_mulVec, posDefInvSqrt_mul_sqrt hS, one_mulVec]
    have hz_J : z ⬝ᵥ (H *ᵥ z) = 1 := by
      have h := mulVec_invSqrt_quad_J hS J z
      rw [hv_eq, hv] at h
      exact h.symm
    have hz_S : z ⬝ᵥ z = v ⬝ᵥ (S *ᵥ v) := by
      have h := mulVec_invSqrt_quad_S hS z
      rw [hv_eq] at h
      exact h.symm
    have heq_iff : v ⬝ᵥ (S *ᵥ v) = lam_star ↔ z ⬝ᵥ (H *ᵥ z) = μ_max * (z ⬝ᵥ z) := by
      rw [hz_J, hz_S]
      constructor
      · intro h; rw [h, mul_inv_cancel₀ hμ_ne]
      · intro h
        have : μ_max * (v ⬝ᵥ (S *ᵥ v)) = μ_max * lam_star := by
          rw [mul_inv_cancel₀ hμ_ne]; exact h.symm
        exact mul_left_cancel₀ hμ_ne this
    rw [heq_iff, (hrayleigh z).2]
    have hinv : lam_star⁻¹ = μ_max := inv_inv μ_max
    simpa [H, z, hinv] using eigvec_H_iff_JS hS hJsq hlam_ne v

/-- Any minimal non-negative eigenvalue `lam_star` of `J * S` is positive, attained on the
constraint set `vᵀ J v = 1`, is the global minimum of `vᵀ S v` on that set, and characterizes
its exact global minimizers via `(J * S) *ᵥ v = lam_star • v`. -/
theorem minPosEigenvalue_spec [Nonempty n] {S J : Matrix n n ℝ} (hS : S.PosDef)
    (hJsym : J.IsSymm) (hJsq : J * J = 1) (hJpos : ∃ u : n → ℝ, 0 < u ⬝ᵥ (J *ᵥ u))
    {lam_star : ℝ} (hmin : IsMinNonnegEigenvalue (J * S) lam_star) :
    0 < lam_star ∧
      (∃ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 ∧ (J * S) *ᵥ v = lam_star • v) ∧
      (∀ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 → lam_star ≤ v ⬝ᵥ (S *ᵥ v)) ∧
      (∀ v : n → ℝ, v ⬝ᵥ (J *ᵥ v) = 1 →
        (v ⬝ᵥ (S *ᵥ v) = lam_star ↔ (J * S) *ᵥ v = lam_star • v)) := by
  obtain ⟨lam₀, hpos₀, ⟨v₀, hv₀J, hv₀eig⟩, hmin₀, hlb₀, hchar₀⟩ :=
    exists_minPosEigenvalue hS hJsym hJsq hJpos
  have hv₀ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hv₀J
    exact zero_ne_one hv₀J
  have hmin_lam₀ : IsMinNonnegEigenvalue (J * S) lam₀ :=
    ⟨⟨v₀, hv₀ne, hv₀eig⟩, le_of_lt hpos₀, hmin₀⟩
  have heq : lam_star = lam₀ := eq_of_isMinNonnegEigenvalue hmin hmin_lam₀
  subst heq
  exact ⟨hpos₀, ⟨v₀, hv₀J, hv₀eig⟩, hlb₀, hchar₀⟩

/-- Combined block global minimization theorem: there exists a unique minimal non-negative
eigenvalue `lam_star > 0` of `J * schurMatrix P0 P1 Pc`, which equals the global minimum of
`blockQuadForm P0 P1 Pc w v` over `vᵀ J v = 1`, and is attained by `(w, v)` if and only if
`w = -(P0⁻¹ *ᵥ (P1 *ᵥ v))` and `(J * schurMatrix P0 P1 Pc) *ᵥ v = lam_star • v`. -/
theorem blockQuadForm_global_min_iff {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ} {Pc J : Matrix n n ℝ}
    (hP0 : P0.PosDef) (hS : (schurMatrix P0 P1 Pc).PosDef)
    (hJsym : J.IsSymm) (hJsq : J * J = 1) (hJpos : ∃ u : n → ℝ, 0 < u ⬝ᵥ (J *ᵥ u)) :
    ∃! lam_star : ℝ, 0 < lam_star ∧
      IsMinNonnegEigenvalue (J * schurMatrix P0 P1 Pc) lam_star ∧
      (∃ (w : m → ℝ) (v : n → ℝ), v ⬝ᵥ (J *ᵥ v) = 1 ∧ blockQuadForm P0 P1 Pc w v = lam_star) ∧
      (∀ (w : m → ℝ) (v : n → ℝ), v ⬝ᵥ (J *ᵥ v) = 1 → lam_star ≤ blockQuadForm P0 P1 Pc w v) ∧
      (∀ (w : m → ℝ) (v : n → ℝ), v ⬝ᵥ (J *ᵥ v) = 1 →
        ((∀ (w' : m → ℝ) (v' : n → ℝ), v' ⬝ᵥ (J *ᵥ v') = 1 →
            blockQuadForm P0 P1 Pc w v ≤ blockQuadForm P0 P1 Pc w' v') ↔
          w = -(P0⁻¹ *ᵥ (P1 *ᵥ v)) ∧ (J * schurMatrix P0 P1 Pc) *ᵥ v = lam_star • v)) := by
  obtain ⟨lam_star, hpos, ⟨v₀, hv₀J, hv₀eig⟩, hmin, hlb, hchar⟩ :=
    exists_minPosEigenvalue hS hJsym hJsq hJpos
  have hv₀ne : v₀ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hv₀J; exact zero_ne_one hv₀J
  have hmin_spec : IsMinNonnegEigenvalue (J * schurMatrix P0 P1 Pc) lam_star :=
    ⟨⟨v₀, hv₀ne, hv₀eig⟩, le_of_lt hpos, hmin⟩
  have hatt : ∃ (w : m → ℝ) (v : n → ℝ),
      v ⬝ᵥ (J *ᵥ v) = 1 ∧ blockQuadForm P0 P1 Pc w v = lam_star := by
    refine ⟨-(P0⁻¹ *ᵥ (P1 *ᵥ v₀)), v₀, hv₀J, ?_⟩
    rw [(blockQuadForm_eq_schur_iff hP0 P1 Pc _ v₀).mpr rfl, (hchar v₀ hv₀J).mpr hv₀eig]
  have hglobal_lb : ∀ (w : m → ℝ) (v : n → ℝ),
      v ⬝ᵥ (J *ᵥ v) = 1 → lam_star ≤ blockQuadForm P0 P1 Pc w v := fun w v hv ↦
    le_trans (hlb v hv) (blockQuadForm_ge_schur hP0 P1 Pc w v)
  refine ⟨lam_star, ⟨hpos, hmin_spec, hatt, hglobal_lb, ?_⟩, ?_⟩
  · intro w v hv
    constructor
    · intro hopt
      obtain ⟨w₁, v₁, hv₁, hval₁⟩ := hatt
      have hle : blockQuadForm P0 P1 Pc w v ≤ lam_star := hval₁ ▸ hopt w₁ v₁ hv₁
      have hge1 : lam_star ≤ v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := hlb v hv
      have hge2 : v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) ≤ blockQuadForm P0 P1 Pc w v :=
        blockQuadForm_ge_schur hP0 P1 Pc w v
      have heq_schur : blockQuadForm P0 P1 Pc w v = v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) := by
        linarith
      have heq_lam : v ⬝ᵥ (schurMatrix P0 P1 Pc *ᵥ v) = lam_star := by linarith
      exact ⟨(blockQuadForm_eq_schur_iff hP0 P1 Pc w v).mp heq_schur, (hchar v hv).mp heq_lam⟩
    · rintro ⟨hw, heig⟩ w' v' hv'
      have hval : blockQuadForm P0 P1 Pc w v = lam_star := by
        rw [(blockQuadForm_eq_schur_iff hP0 P1 Pc w v).mpr hw, (hchar v hv).mpr heig]
      rw [hval]
      exact hglobal_lb w' v' hv'
  · rintro lam' ⟨_, hmin', _, _, _⟩
    exact eq_of_isMinNonnegEigenvalue hmin' hmin_spec

/-- Global minimizer characterization of `blockQuadForm` for any `lam_star` known to be the
minimal non-negative eigenvalue of `J * schurMatrix P0 P1 Pc`. -/
theorem blockQuadForm_isGlobalMin_iff_of_isMinNonnegEigenvalue
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ} {Pc J : Matrix n n ℝ}
    (hP0 : P0.PosDef) (hS : (schurMatrix P0 P1 Pc).PosDef)
    (hJsym : J.IsSymm) (hJsq : J * J = 1) (hJpos : ∃ u : n → ℝ, 0 < u ⬝ᵥ (J *ᵥ u))
    {lam_star : ℝ} (hmin : IsMinNonnegEigenvalue (J * schurMatrix P0 P1 Pc) lam_star)
    {w : m → ℝ} {v : n → ℝ} (hv : v ⬝ᵥ (J *ᵥ v) = 1) :
    (∀ (w' : m → ℝ) (v' : n → ℝ), v' ⬝ᵥ (J *ᵥ v') = 1 →
      blockQuadForm P0 P1 Pc w v ≤ blockQuadForm P0 P1 Pc w' v') ↔
      w = -(P0⁻¹ *ᵥ (P1 *ᵥ v)) ∧ (J * schurMatrix P0 P1 Pc) *ᵥ v = lam_star • v := by
  obtain ⟨lam₀, ⟨_, hmin₀, _, _, hiff₀⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0 hS hJsym hJsq hJpos
  have heq : lam_star = lam₀ := eq_of_isMinNonnegEigenvalue hmin hmin₀
  subst heq
  exact hiff₀ w v hv

end SpectralReduction

end GlobalOptimality

/-! ### Part 3: Explicit 2×2 Spectral and Direct Closed-Form Theory -/

section ExplicitTwoByTwo

/-- The 2×2 off-diagonal negative constraint matrix `B_c^0 = !![0, -1; -1, 0]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then (-1 : ℝ) else 0

/-- Definitional formula for `J2`. -/
theorem J2_def : J2 = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (-1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `J2`. -/
@[simp]
theorem J2_apply (i j : Fin 2) : J2 i j = if i ≠ j then (-1 : ℝ) else 0 := by rfl

/-- `J2` is symmetric. -/
theorem J2_isSymm : J2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2_apply]

/-- `J2` is an involution: `J2 * J2 = 1`. -/
theorem J2_mul_self : J2 * J2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, J2_apply]

/-- Explicit formula for the quadratic form of `J2`: `uᵀ J2 u = -2 * u 0 * u 1`. -/
theorem dotProduct_J2_mulVec (u : Fin 2 → ℝ) :
    u ⬝ᵥ (J2 *ᵥ u) = -2 * u 0 * u 1 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, J2_apply]
  ring

/-- `J2` admits a strictly positive quadratic direction. -/
theorem exists_pos_dotProduct_J2 : ∃ u : Fin 2 → ℝ, 0 < u ⬝ᵥ (J2 *ᵥ u) := by
  refine ⟨![1, -1], ?_⟩
  rw [dotProduct_J2_mulVec]
  norm_num

/-- Entrywise structure and strict sign/discriminant inequalities for `J2 * S` when
`S : Matrix (Fin 2) (Fin 2) ℝ` is positive definite. -/
theorem J2_mul_entries_of_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let Pcon := J2 * S
    let a := Pcon 0 0
    let r := Pcon 0 1
    let s := Pcon 1 0
    Pcon 1 1 = a ∧
      r = -S 1 1 ∧ r < 0 ∧
      s = -S 0 0 ∧ s < 0 ∧
      0 < r * s ∧
      a ^ 2 < r * s ∧
      0 < a + Real.sqrt (r * s) ∧
      a - Real.sqrt (r * s) < 0 := by
  intro Pcon a r s
  have hsym : S 1 0 = S 0 1 := congrFun (congrFun (isSymm_of_posDef hS) 0) 1
  have ha : a = -S 0 1 := by
    simp [a, Pcon, Matrix.mul_apply, Fin.sum_univ_two, J2_apply, hsym]
  have h11 : Pcon 1 1 = a := by
    simp [a, Pcon, Matrix.mul_apply, Fin.sum_univ_two, J2_apply, hsym]
  have hr : r = -S 1 1 := by
    simp [r, Pcon, Matrix.mul_apply, Fin.sum_univ_two, J2_apply]
  have hs : s = -S 0 0 := by
    simp [s, Pcon, Matrix.mul_apply, Fin.sum_univ_two, J2_apply]
  have hS00 : 0 < S 0 0 := by
    have h := hS.dotProduct_mulVec_pos (x := ![1, 0]) (by
      intro h0; exact one_ne_zero (congrFun h0 0))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hS11 : 0 < S 1 1 := by
    have h := hS.dotProduct_mulVec_pos (x := ![0, 1]) (by
      intro h0; exact one_ne_zero (congrFun h0 1))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hr_neg : r < 0 := by linarith
  have hs_neg : s < 0 := by linarith
  have hrs_pos : 0 < r * s := mul_pos_of_neg_of_neg hr_neg hs_neg
  have hdet_pos : a ^ 2 < r * s := by
    have hne : (![S 1 1, -S 0 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
      linarith
    have hpos : 0 < (![S 1 1, -S 0 1] : Fin 2 → ℝ) ⬝ᵥ (S *ᵥ ![S 1 1, -S 0 1]) := by
      simpa using hS.dotProduct_mulVec_pos hne
    have hexp : (![S 1 1, -S 0 1] : Fin 2 → ℝ) ⬝ᵥ
        (S *ᵥ ![S 1 1, -S 0 1]) = S 1 1 * (S 0 0 * S 1 1 - (S 0 1) ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
      ring
    rw [hexp] at hpos
    have hdiff : 0 < S 0 0 * S 1 1 - (S 0 1) ^ 2 := by nlinarith
    rw [ha, hr, hs]
    nlinarith
  have hsq : a ^ 2 < (Real.sqrt (r * s)) ^ 2 := by
    rwa [Real.sq_sqrt (le_of_lt hrs_pos)]
  have hsqrt_pos : 0 < Real.sqrt (r * s) := Real.sqrt_pos.mpr hrs_pos
  have habs : |a| < Real.sqrt (r * s) := by
    have := sq_lt_sq.mp hsq
    rwa [abs_of_pos hsqrt_pos] at this
  have hbounds := abs_lt.mp habs
  exact ⟨h11, hr, hr_neg, hs, hs_neg, hrs_pos, hdet_pos, by linarith, by linarith⟩

/-- Every real eigenvalue of `J2 * S` (for positive-definite `2 × 2` `S`) equals
`a + √(r * s)` or `a - √(r * s)`. -/
theorem eigenvalue_of_J2_mul_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) (heig : (J2 * S) *ᵥ v = lam • v) :
    let Pcon := J2 * S
    lam = Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0) ∨
      lam = Pcon 0 0 - Real.sqrt (Pcon 0 1 * Pcon 1 0) := by
  intro Pcon
  obtain ⟨h11, _, _, _, _, hrs_pos, _, _, _⟩ := J2_mul_entries_of_posDef hS
  have h0 : Pcon 0 0 * v 0 + Pcon 0 1 * v 1 = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have h1 : Pcon 1 0 * v 0 + Pcon 0 0 * v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11] using congrFun heig 1
  have hq0 : ((lam - Pcon 0 0) ^ 2 - Pcon 0 1 * Pcon 1 0) * v 0 = 0 := by
    calc ((lam - Pcon 0 0) ^ 2 - Pcon 0 1 * Pcon 1 0) * v 0
        = (lam - Pcon 0 0) * ((lam * v 0) - Pcon 0 0 * v 0) -
            Pcon 0 1 * (Pcon 1 0 * v 0) := by ring
      _ = (lam - Pcon 0 0) * (Pcon 0 1 * v 1) -
            Pcon 0 1 * ((lam - Pcon 0 0) * v 1) := by
          rw [← h0]; have h1' : Pcon 1 0 * v 0 = (lam - Pcon 0 0) * v 1 := by linarith
          rw [h1']; ring
      _ = 0 := by ring
  have hq1 : ((lam - Pcon 0 0) ^ 2 - Pcon 0 1 * Pcon 1 0) * v 1 = 0 := by
    calc ((lam - Pcon 0 0) ^ 2 - Pcon 0 1 * Pcon 1 0) * v 1
        = (lam - Pcon 0 0) * ((lam * v 1) - Pcon 0 0 * v 1) -
            Pcon 1 0 * (Pcon 0 1 * v 1) := by ring
      _ = (lam - Pcon 0 0) * (Pcon 1 0 * v 0) -
            Pcon 1 0 * ((lam - Pcon 0 0) * v 0) := by
          rw [← h1]; have h0' : Pcon 0 1 * v 1 = (lam - Pcon 0 0) * v 0 := by linarith
          rw [h0']; ring
      _ = 0 := by ring
  have hchar : (lam - Pcon 0 0) ^ 2 = (Real.sqrt (Pcon 0 1 * Pcon 1 0)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hrs_pos)]
    have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      funext i
      revert i
      rw [Fin.forall_fin_two]
      exact h
    rcases hnz with hv0 | hv1
    · have := (mul_eq_zero.mp hq0).resolve_right hv0; linarith
    · have := (mul_eq_zero.mp hq1).resolve_right hv1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hchar with hp | hm
  · left; linarith
  · right; linarith

/-- Explicit `a + √(r * s)` eigenvector of a `2 × 2` matrix with equal diagonal entries and
negative off-diagonal entries `r, s < 0`. -/
theorem eigenvector_pos_of_two_by_two {a r s : ℝ} (hr : r < 0) (hs : s < 0) :
    (!![a, r; s, a] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![-Real.sqrt (r / s), 1] =
      (a + Real.sqrt (r * s)) • ![-Real.sqrt (r / s), 1] := by
  have hnr : 0 < -r := neg_pos.mpr hr
  have hns : 0 < -s := neg_pos.mpr hs
  have hsr : Real.sqrt (r / s) = Real.sqrt (-r) / Real.sqrt (-s) := by
    rw [show r / s = (-r) / (-s) by rw [neg_div_neg_eq], Real.sqrt_div (le_of_lt hnr)]
  have hsm : Real.sqrt (r * s) = Real.sqrt (-r) * Real.sqrt (-s) := by
    rw [show r * s = (-r) * (-s) by ring, Real.sqrt_mul (le_of_lt hnr)]
  have hns_ne : Real.sqrt (-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hns)
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hsr, hsm]
    field_simp [hns_ne]
    linear_combination Real.sqrt (-s) * Real.sq_sqrt (le_of_lt hnr)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hsr, hsm]
    field_simp [hns_ne]
    linear_combination -Real.sqrt (-r) * Real.sq_sqrt (le_of_lt hns)

/-- Explicit `a - √(r * s)` eigenvector of a `2 × 2` matrix with equal diagonal entries and
negative off-diagonal entries `r, s < 0`. -/
theorem eigenvector_neg_of_two_by_two {a r s : ℝ} (hr : r < 0) (hs : s < 0) :
    (!![a, r; s, a] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.sqrt (r / s), 1] =
      (a - Real.sqrt (r * s)) • ![Real.sqrt (r / s), 1] := by
  have hnr : 0 < -r := neg_pos.mpr hr
  have hns : 0 < -s := neg_pos.mpr hs
  have hsr : Real.sqrt (r / s) = Real.sqrt (-r) / Real.sqrt (-s) := by
    rw [show r / s = (-r) / (-s) by rw [neg_div_neg_eq], Real.sqrt_div (le_of_lt hnr)]
  have hsm : Real.sqrt (r * s) = Real.sqrt (-r) * Real.sqrt (-s) := by
    rw [show r * s = (-r) * (-s) by ring, Real.sqrt_mul (le_of_lt hnr)]
  have hns_ne : Real.sqrt (-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hns)
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hsr, hsm]
    field_simp [hns_ne]
    linear_combination Real.sqrt (-s) * Real.sq_sqrt (le_of_lt hnr)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hsr, hsm]
    field_simp [hns_ne]
    linear_combination Real.sqrt (-r) * Real.sq_sqrt (le_of_lt hns)

private theorem J2_mul_eq_two_by_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    J2 * S = !![(J2 * S) 0 0, (J2 * S) 0 1; (J2 * S) 1 0, (J2 * S) 0 0] := by
  obtain ⟨h11, _, _, _, _, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

/-- Explicit positive-eigenvalue eigenvector of `J2 * S` for positive-definite `2 × 2` `S`. -/
theorem J2_mul_eigenvector_pos {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let Pcon := J2 * S
    Pcon *ᵥ ![-Real.sqrt (Pcon 0 1 / Pcon 1 0), 1] =
      (Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0)) • ![-Real.sqrt (Pcon 0 1 / Pcon 1 0), 1] := by
  obtain ⟨_, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  simpa [← J2_mul_eq_two_by_two hS] using
    eigenvector_pos_of_two_by_two (a := (J2 * S) 0 0) hr hs

/-- Explicit negative-eigenvalue eigenvector of `J2 * S` for positive-definite `2 × 2` `S`. -/
theorem J2_mul_eigenvector_neg {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let Pcon := J2 * S
    Pcon *ᵥ ![Real.sqrt (Pcon 0 1 / Pcon 1 0), 1] =
      (Pcon 0 0 - Real.sqrt (Pcon 0 1 * Pcon 1 0)) • ![Real.sqrt (Pcon 0 1 / Pcon 1 0), 1] := by
  obtain ⟨_, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  simpa [← J2_mul_eq_two_by_two hS] using
    eigenvector_neg_of_two_by_two (a := (J2 * S) 0 0) hr hs

/-- `Pcon 0 0 + √(Pcon 0 1 * Pcon 1 0)` is the unique non-negative eigenvalue of `J2 * S`. -/
theorem unique_nonneg_eigenvalue_J2_mul_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) (hnn : 0 ≤ lam) (heig : (J2 * S) *ᵥ v = lam • v) :
    lam = (J2 * S) 0 0 + Real.sqrt ((J2 * S) 0 1 * (J2 * S) 1 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hneg⟩ := J2_mul_entries_of_posDef hS
  rcases eigenvalue_of_J2_mul_posDef hS hv heig with hp | hm
  · exact hp
  · linarith

/-- `Pcon 0 0 + √(Pcon 0 1 * Pcon 1 0)` is the minimal non-negative eigenvalue of `J2 * S`. -/
theorem isMinNonnegEigenvalue_J2_mul_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    IsMinNonnegEigenvalue (J2 * S)
      ((J2 * S) 0 0 + Real.sqrt ((J2 * S) 0 1 * (J2 * S) 1 0)) := by
  obtain ⟨_, _, _, _, _, _, _, hpos, _⟩ := J2_mul_entries_of_posDef hS
  refine ⟨⟨![-Real.sqrt ((J2 * S) 0 1 / (J2 * S) 1 0), 1], ?_, J2_mul_eigenvector_pos hS⟩,
    le_of_lt hpos, fun μ u hu hnn heig ↦ ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 1)
  · rw [unique_nonneg_eigenvalue_J2_mul_posDef hS hu hnn heig]

/-- Fourth root identity `x ^ (1 / 4 : ℝ) = √(√x)` for `0 ≤ x`. -/
theorem rpow_quarter_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- Direct closed-form `J2`-normalized eigenvector
`±[(r / (4s))^(1/4), -1 / (2 (r / (4s))^(1/4))]`. -/
noncomputable def directCentredVec (r s sgn : ℝ) : Fin 2 → ℝ :=
  ![sgn * (r / (4 * s)) ^ ((1 : ℝ) / 4), -sgn / (2 * (r / (4 * s)) ^ ((1 : ℝ) / 4))]

/-- Definitional formula for `directCentredVec`. -/
theorem directCentredVec_def (r s sgn : ℝ) :
    directCentredVec r s sgn =
      ![sgn * (r / (4 * s)) ^ ((1 : ℝ) / 4), -sgn / (2 * (r / (4 * s)) ^ ((1 : ℝ) / 4))] := by
  rfl

/-- First coordinate of `directCentredVec`. -/
@[simp]
theorem directCentredVec_zero (r s sgn : ℝ) :
    directCentredVec r s sgn 0 = sgn * (r / (4 * s)) ^ ((1 : ℝ) / 4) := by rfl

/-- Second coordinate of `directCentredVec`. -/
@[simp]
theorem directCentredVec_one (r s sgn : ℝ) :
    directCentredVec r s sgn 1 = -sgn / (2 * (r / (4 * s)) ^ ((1 : ℝ) / 4)) := by rfl

private theorem directCentredVec_param_sq {r s : ℝ} (hr : r < 0) (hs : s < 0) :
    2 * ((r / (4 * s)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (-r) / Real.sqrt (-s) := by
  have hnr : 0 < -r := neg_pos.mpr hr
  have hns : 0 < -s := neg_pos.mpr hs
  have hq : r / (4 * s) = (-r) / (4 * (-s)) := by
    rw [show 4 * s = -(4 * (-s)) by ring, ← neg_div_neg_eq, neg_neg]
  have hq_nn : 0 ≤ r / (4 * s) := by
    rw [hq]; positivity
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [rpow_quarter_eq_sqrt_sqrt hq_nn, Real.sq_sqrt (Real.sqrt_nonneg _), hq,
    Real.sqrt_div (le_of_lt hnr), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  have hns_ne : Real.sqrt (-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hns)
  field_simp [hns_ne]

/-- The direct closed-form vector satisfies the constraint `vᵀ J2 v = 1`. -/
theorem directCentredVec_dotProduct_J2 {r s sgn : ℝ} (hr : r < 0) (hs : s < 0)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    directCentredVec r s sgn ⬝ᵥ (J2 *ᵥ directCentredVec r s sgn) = 1 := by
  have hq_pos : 0 < r / (4 * s) := div_pos_of_neg_of_neg hr (by linarith)
  have ht_ne : (r / (4 * s)) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq_pos _)
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [dotProduct_J2_mulVec, directCentredVec_zero, directCentredVec_one]
  field_simp [ht_ne]
  nlinarith

/-- The direct closed-form vector is an eigenvector of `J2 * S` for the unique positive
eigenvalue `a + √(r * s)`. -/
theorem directCentredVec_eigenvector {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (sgn : ℝ) :
    let Pcon := J2 * S
    Pcon *ᵥ directCentredVec (Pcon 0 1) (Pcon 1 0) sgn =
      (Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0)) •
        directCentredVec (Pcon 0 1) (Pcon 1 0) sgn := by
  intro Pcon
  obtain ⟨h11, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  set r := Pcon 0 1
  set s := Pcon 1 0
  set t := (r / (4 * s)) ^ ((1 : ℝ) / 4)
  have hnr : 0 < -r := neg_pos.mpr hr
  have hns : 0 < -s := neg_pos.mpr hs
  have hq_pos : 0 < r / (4 * s) := div_pos_of_neg_of_neg hr (by linarith)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hq_pos _
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hns_ne : Real.sqrt (-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hns)
  have h2t2 : 2 * t ^ 2 = Real.sqrt (-r) / Real.sqrt (-s) := directCentredVec_param_sq hr hs
  have hsm : Real.sqrt (r * s) = Real.sqrt (-r) * Real.sqrt (-s) := by
    rw [show r * s = (-r) * (-s) by ring, Real.sqrt_mul (le_of_lt hnr)]
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, directCentredVec_zero,
      directCentredVec_one, Pi.smul_apply, smul_eq_mul, hsm]
    change Pcon 0 0 * (sgn * t) + r * (-sgn / (2 * t)) =
      (Pcon 0 0 + Real.sqrt (-r) * Real.sqrt (-s)) * (sgn * t)
    field_simp [ht_ne]
    have hkey : 2 * t ^ 2 * (Real.sqrt (-r) * Real.sqrt (-s)) = -r := by
      rw [h2t2]
      field_simp [hns_ne]
      exact Real.sq_sqrt (le_of_lt hnr)
    linear_combination -sgn * hkey
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, directCentredVec_zero,
      directCentredVec_one, Pi.smul_apply, smul_eq_mul, hsm]
    change s * (sgn * t) + (J2 * S) 1 1 * (-sgn / (2 * t)) =
      ((J2 * S) 0 0 + Real.sqrt (-r) * Real.sqrt (-s)) * (-sgn / (2 * t))
    rw [h11]
    field_simp [ht_ne]
    have hkey : 2 * t ^ 2 * (-s) = Real.sqrt (-r) * Real.sqrt (-s) := by
      rw [h2t2]
      field_simp [hns_ne]
      rw [Real.sq_sqrt (le_of_lt hns)]
    linear_combination -sgn * hkey

/-- The quadratic form `vᵀ S v` at `directCentredVec` equals `a + √(r * s)`. -/
theorem directCentredVec_quadForm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let Pcon := J2 * S
    let v := directCentredVec (Pcon 0 1) (Pcon 1 0) sgn
    v ⬝ᵥ (S *ᵥ v) = Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0) := by
  intro Pcon v
  obtain ⟨_, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  have heig := directCentredVec_eigenvector hS sgn
  have hSv : S *ᵥ v = (Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0)) • (J2 *ᵥ v) := by
    have := congrArg (J2 *ᵥ ·) heig
    simpa [Pcon, v, mulVec_mulVec, ← Matrix.mul_assoc, J2_mul_self, mulVec_smul] using this
  rw [hSv, dotProduct_smul, directCentredVec_dotProduct_J2 hr hs hsgn, smul_eq_mul, mul_one]

/-- Exact lower bound for `uᵀ S u` over `uᵀ J2 u = 1`. -/
theorem quadForm_ge_minEigenvalue_fin2 {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {u : Fin 2 → ℝ} (hu : u ⬝ᵥ (J2 *ᵥ u) = 1) :
    (J2 * S) 0 0 + Real.sqrt ((J2 * S) 0 1 * (J2 * S) 1 0) ≤ u ⬝ᵥ (S *ᵥ u) := by
  have hmin := isMinNonnegEigenvalue_J2_mul_posDef hS
  exact (minPosEigenvalue_spec hS J2_isSymm J2_mul_self exists_pos_dotProduct_J2 hmin).2.2.1 u hu

/-- The two closed-form vectors `directCentredVec r s (±1)` are the exact global minimizers of
`uᵀ S u` subject to `uᵀ J2 u = 1`. -/
theorem quadForm_eq_minEigenvalue_iff_directCentredVec {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {u : Fin 2 → ℝ} (hu : u ⬝ᵥ (J2 *ᵥ u) = 1) :
    let Pcon := J2 * S
    u ⬝ᵥ (S *ᵥ u) = Pcon 0 0 + Real.sqrt (Pcon 0 1 * Pcon 1 0) ↔
      u = directCentredVec (Pcon 0 1) (Pcon 1 0) 1 ∨
        u = directCentredVec (Pcon 0 1) (Pcon 1 0) (-1) := by
  intro Pcon
  obtain ⟨_, hr_eq, hr, hs_eq, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  set r := Pcon 0 1
  set s := Pcon 1 0
  set a := Pcon 0 0
  have hsym : S 1 0 = S 0 1 := congrFun (congrFun (isSymm_of_posDef hS) 0) 1
  have ha_eq : a = -S 0 1 := by
    simp [a, Pcon, Matrix.mul_apply, Fin.sum_univ_two, J2_apply, hsym]
  have hnr : 0 < -r := neg_pos.mpr hr
  have hns : 0 < -s := neg_pos.mpr hs
  have hsm : Real.sqrt (r * s) = Real.sqrt (-r) * Real.sqrt (-s) := by
    rw [show r * s = (-r) * (-s) by ring, Real.sqrt_mul (le_of_lt hnr)]
  have hu_prod : -2 * u 0 * u 1 = 1 := by rwa [dotProduct_J2_mulVec] at hu
  constructor
  · intro hval
    have hexcess : u ⬝ᵥ (S *ᵥ u) - (a + Real.sqrt (r * s)) =
        (Real.sqrt (-s) * u 0 + Real.sqrt (-r) * u 1) ^ 2 := by
      have hS00 : S 0 0 = -s := by linarith [hs_eq]
      have hS11 : S 1 1 = -r := by linarith [hr_eq]
      have hS01 : S 0 1 = -a := by linarith [ha_eq]
      have hquad : u ⬝ᵥ (S *ᵥ u) =
          (-s) * (u 0) ^ 2 + 2 * (-a) * u 0 * u 1 + (-r) * (u 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym, hS00, hS11, hS01]
        ring
      have hsq_s : (Real.sqrt (-s)) ^ 2 = -s := Real.sq_sqrt (le_of_lt hns)
      have hsq_r : (Real.sqrt (-r)) ^ 2 = -r := Real.sq_sqrt (le_of_lt hnr)
      rw [hquad, hsm]
      nlinarith [hu_prod, hsq_s, hsq_r]
    have hlin : Real.sqrt (-s) * u 0 + Real.sqrt (-r) * u 1 = 0 := by
      have hsq0 : (Real.sqrt (-s) * u 0 + Real.sqrt (-r) * u 1) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hu_prod
      exact zero_ne_one hu_prod
    have hu1_eq : u 1 = -1 / (2 * u 0) := by
      field_simp [hu0_ne]
      linarith
    set t := (r / (4 * s)) ^ ((1 : ℝ) / 4)
    have hq_pos : 0 < r / (4 * s) := div_pos_of_neg_of_neg hr (by linarith)
    have ht_ne : t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq_pos _)
    have h2t2 : 2 * t ^ 2 = Real.sqrt (-r) / Real.sqrt (-s) := directCentredVec_param_sq hr hs
    have hns_ne : Real.sqrt (-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hns)
    have hu0_sq : (u 0) ^ 2 = t ^ 2 := by
      have h1 : 2 * Real.sqrt (-s) * (u 0) ^ 2 = Real.sqrt (-r) := by
        rw [hu1_eq] at hlin
        field_simp [hu0_ne] at hlin
        linarith
      have h2 : 2 * t ^ 2 * Real.sqrt (-s) = Real.sqrt (-r) := by
        rw [h2t2]
        field_simp [hns_ne]
      have : 2 * Real.sqrt (-s) * ((u 0) ^ 2 - t ^ 2) = 0 := by linarith
      have hcoef : 2 * Real.sqrt (-s) ≠ 0 := by positivity
      have := (mul_eq_zero.mp this).resolve_left hcoef
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu0_sq with hu0_pos | hu0_neg
    · left
      funext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa [directCentredVec_zero, t] using hu0_pos
      · rw [directCentredVec_one, hu1_eq, hu0_pos]
    · right
      funext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa [directCentredVec_zero, t] using hu0_neg
      · rw [directCentredVec_one, hu1_eq, hu0_neg]
        field_simp [ht_ne]
        ring
  · rintro (rfl | rfl)
    · exact directCentredVec_quadForm hS (Or.inl rfl)
    · exact directCentredVec_quadForm hS (Or.inr rfl)

end ExplicitTwoByTwo

end Papers.arxiv_2103_14072
