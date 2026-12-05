module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00779.DPCInnerSolver

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Dirty Paper Coding SINR Balancing: Outer Gradient and Implicit Differentiation

This module formalizes the outer gradient derivation from Section IV-B.3 (Eqs. (32)–(34)) and
Appendix D (Eqs. (66b)–(69)) of Xiang Liu, Tianyao Huang, and Yimin Liu, *Transmit Design for Joint
MIMO Radar and Multiuser Communications with Transmit Covariance Constraint* (`arXiv:2109.00779v1`),
in Lean with standard Lean axioms.

## Main declarations

* **Dual filter, sensitivity matrix, and sensitivity weights (Eqs. (32)–(33))**:
  `dpcDualFilter`, `dpcSensitivityMat`, `dpcSensitivityMat_isLowerTriangular`,
  `dpcSensitivityMat_diag_pos`, `isUnit_dpcSensitivityMat`, `dpcSensitivityWeight`,
  `dpcSensitivityMat_transpose_mulVec_weight`, `dpcSensitivityWeight_pos`,
  `sum_dpcSensitivityWeight_pos`.
* **Outer gradient and Fréchet differentiation (Eq. (34), Appendix D)**:
  `dpcOuterGrad`, `isHermitian_dpcOuterGrad`, `dpcOuterGradCLM`,
  `hasFDerivAt_and_contDiffAt_dpcInnerOptVal`, `contDiffAt_dpcInnerOptVal`,
  `hasFDerivAt_dpcInnerOptVal`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`, Section IV-B.3 (Eqs. (32)–(34)) and Appendix D
(Eqs. (66)–(69)).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2109_00779

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Private Matrix and Calculus Utilities -/

section Helpers

private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]

private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ ?_
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    have hmv : Matrix.vecMulVec v (star v) *ᵥ x = (star v ⬝ᵥ x) • v := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmv, dotProduct_smul, smul_eq_mul, mul_comm,
      show star x ⬝ᵥ v = star (star v ⬝ᵥ x) by simp [dotProduct, mul_comm],
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h1, Complex.nonneg_iff]; exact ⟨sq_nonneg _, rfl⟩

private lemma posDef_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]
  exact hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ (posSemidef_vecMulVec_self (u i)).smul (hd i))

private lemma ringInverse_eq_matrixInv {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} [CommRing α] {M : Matrix n n α} (hM : IsUnit M) :
    Ring.inverse M = M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc Ring.inverse M = Ring.inverse M * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet, mul_one]
    _ = (Ring.inverse M * M) * M⁻¹ := by rw [mul_assoc]
    _ = M⁻¹ := by rw [Ring.inverse_mul_cancel M hM, one_mul]

private def selfAdjointSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := (selfAdjoint (Matrix (Fin r) (Fin r) ℂ) : Set (Matrix (Fin r) (Fin r) ℂ))
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' c _ ha := by
    rw [SetLike.mem_coe, selfAdjoint.mem_iff, star_smul, star_trivial,
      selfAdjoint.mem_iff.mp ha]

private instance instCompleteSpaceSA (r : ℕ) :
    CompleteSpace (selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :=
  (isClosed_eq continuous_star continuous_id :
    IsClosed (selfAdjointSubmodule r : Set (Matrix (Fin r) (Fin r) ℂ))).completeSpace_coe

private instance instFiniteDimensionalSA (r : ℕ) :
    FiniteDimensional ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :=
  (inferInstance : FiniteDimensional ℝ (selfAdjointSubmodule r))

private lemma hasFDerivAt_ringInverse_of_posDef {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {r : ℕ} {M : X → Matrix (Fin r) (Fin r) ℂ}
    {M' : X →L[ℝ] Matrix (Fin r) (Fin r) ℂ} {x₀ : X}
    (hM : HasFDerivAt M M' x₀) (hcont : ContDiffAt ℝ 2 M x₀) (hpos : (M x₀).PosDef) :
    HasFDerivAt (fun x ↦ Ring.inverse (M x))
      (-((LinearMap.mulLeft ℝ (M x₀)⁻¹).toContinuousLinearMap.comp
        ((LinearMap.mulRight ℝ (M x₀)⁻¹).toContinuousLinearMap.comp M'))) x₀ := by
  have hinv_cd : ContDiffAt ℝ 2 (fun x ↦ Ring.inverse (M x)) x₀ := hcont.inverse hpos.isUnit
  have hinv_diff : DifferentiableAt ℝ (fun x ↦ Ring.inverse (M x)) x₀ :=
    hinv_cd.differentiableAt (by decide)
  have hdet_ne : (M x₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  have hdet_cont : ContinuousAt (fun x ↦ (M x).det) x₀ :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hM.continuousAt
  have hev_unit : ∀ᶠ x in nhds x₀, IsUnit (M x) := by
    filter_upwards [hdet_cont.eventually_ne hdet_ne] with x hx
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  have hprod : HasFDerivAt (fun x ↦ M x * Ring.inverse (M x))
      (0 : X →L[ℝ] Matrix (Fin r) (Fin r) ℂ) x₀ := by
    refine (hasFDerivAt_const (1 : Matrix (Fin r) (Fin r) ℂ) x₀).congr_of_eventuallyEq ?_
    filter_upwards [hev_unit] with x hx
    exact Ring.mul_inverse_cancel _ hx
  have hmul := HasFDerivAt.mul' (a := M) (b := fun x ↦ Ring.inverse (M x)) hM hinv_diff.hasFDerivAt
  have heq_fderiv : fderiv ℝ (M * fun x ↦ Ring.inverse (M x)) x₀ = 0 := hprod.fderiv
  rw [hmul.fderiv] at heq_fderiv
  refine hinv_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have h0 := congrArg (fun L ↦ L h) heq_fderiv
  have h0' : M x₀ * fderiv ℝ (fun x ↦ Ring.inverse (M x)) x₀ h + M' h * (M x₀)⁻¹ = 0 := by
    simpa [ringInverse_eq_matrixInv hpos.isUnit] using h0
  have hdet₀ : IsUnit (M x₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  calc fderiv ℝ (fun x ↦ Ring.inverse (M x)) x₀ h
      = (M x₀)⁻¹ * ((M x₀) * fderiv ℝ (fun x ↦ Ring.inverse (M x)) x₀ h) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet₀, one_mul]
    _ = (M x₀)⁻¹ * (-(M' h * (M x₀)⁻¹)) := by rw [eq_neg_of_add_eq_zero_left h0']
    _ = -((M x₀)⁻¹ * (M' h * (M x₀)⁻¹)) := by rw [mul_neg]
    _ = (-((LinearMap.mulLeft ℝ (M x₀)⁻¹).toContinuousLinearMap.comp
          ((LinearMap.mulRight ℝ (M x₀)⁻¹).toContinuousLinearMap.comp M'))) h := by simp

private lemma re_dotProduct_mul_mul_inv_eq_trace {r : ℕ} (u : Fin r → ℂ)
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef) (H : Matrix (Fin r) (Fin r) ℂ) :
    (star u ⬝ᵥ ((M⁻¹ * H * M⁻¹) *ᵥ u)).re =
      ((Matrix.vecMulVec (M⁻¹ *ᵥ u) (star (M⁻¹ *ᵥ u)) * H).trace).re := by
  have hstar : star (M⁻¹ *ᵥ u) = star u ᵥ* M⁻¹ := by
    rw [Matrix.star_mulVec, hM.isHermitian.inv.eq]
  have h1 : star u ⬝ᵥ ((M⁻¹ * H * M⁻¹) *ᵥ u) = star (M⁻¹ *ᵥ u) ⬝ᵥ (H *ᵥ (M⁻¹ *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec u M⁻¹ (H * M⁻¹),
      Matrix.dotProduct_mulVec (star u) M⁻¹ ((H * M⁻¹) *ᵥ u), ← hstar,
      ← Matrix.mulVec_mulVec u H M⁻¹]
  rw [h1]
  congr 1
  let w : Fin r → ℂ := M⁻¹ *ᵥ u
  change star w ⬝ᵥ (H *ᵥ w) = (Matrix.vecMulVec w (star w) * H).trace
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma re_dotProduct_mul_rankOne_mul_inv {r : ℕ} (u v : Fin r → ℂ)
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef) :
    (star u ⬝ᵥ ((M⁻¹ * Matrix.vecMulVec v (star v) * M⁻¹) *ᵥ u)).re =
      ‖star v ⬝ᵥ (M⁻¹ *ᵥ u)‖ ^ 2 := by
  have hstar : star (M⁻¹ *ᵥ u) = star u ᵥ* M⁻¹ := by
    rw [Matrix.star_mulVec, hM.isHermitian.inv.eq]
  have h1 : star u ⬝ᵥ ((M⁻¹ * Matrix.vecMulVec v (star v) * M⁻¹) *ᵥ u) =
      star (M⁻¹ *ᵥ u) ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ (M⁻¹ *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec u M⁻¹ (Matrix.vecMulVec v (star v) * M⁻¹),
      Matrix.dotProduct_mulVec (star u) M⁻¹ ((Matrix.vecMulVec v (star v) * M⁻¹) *ᵥ u),
      ← hstar, ← Matrix.mulVec_mulVec u (Matrix.vecMulVec v (star v)) M⁻¹]
  have hmv : Matrix.vecMulVec v (star v) *ᵥ (M⁻¹ *ᵥ u) = (star v ⬝ᵥ (M⁻¹ *ᵥ u)) • v := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hmv, dotProduct_smul, smul_eq_mul, mul_comm,
    show star (M⁻¹ *ᵥ u) ⬝ᵥ v = star (star v ⬝ᵥ (M⁻¹ *ᵥ u)) by simp [dotProduct, mul_comm],
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end Helpers

/-! ### Outer Gradient (`\eqref{eq-fk}`, `\eqref{eq-A}`, `\eqref{eq-gradY}`, Appendix D) -/

section OuterGradient

/-- Dual filter vector `\hat{f}_k^*(Y) = (Y + ∑_{i < k} d_i^*(Y) u_i u_iᴴ)⁻¹ u_k`
(`\eqref{eq-fk}`). -/
def dpcDualFilter {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (k : Fin K) : Fin r → ℂ :=
  (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k)⁻¹ *ᵥ u k

/-- Definitional expansion of `dpcDualFilter`. -/
theorem dpcDualFilter_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcDualFilter u Y = fun k ↦ (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k)⁻¹ *ᵥ u k :=
  funext fun k ↦ by rw [dpcDualFilter]

/-- Pointwise evaluation of `dpcDualFilter`. -/
@[simp, grind =]
theorem dpcDualFilter_apply {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (k : Fin K) :
    dpcDualFilter u Y k = (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k)⁻¹ *ᵥ u k := by
  rw [dpcDualFilter]

/-- Lower-triangular sensitivity matrix `A(Y) ∈ ℝ^{K × K}` (`\eqref{eq-A}`):
`A_{k,i} = - d_k^*(Y) |u_iᴴ \hat{f}_k^*(Y)|^2` for `i < k`,
`A_{k,k} = (u_kᴴ \hat{f}_k^*(Y)).re`, and `0` for `k < i`. -/
def dpcSensitivityMat {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k i : Fin K ↦
    if i < k then -(dpcInnerOptVec u Y k * ‖star (u i) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2)
    else if i = k then (star (u k) ⬝ᵥ dpcDualFilter u Y k).re
    else 0

/-- Definitional expansion of `dpcSensitivityMat`. -/
theorem dpcSensitivityMat_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcSensitivityMat u Y = Matrix.of fun k i : Fin K ↦
      if i < k then -(dpcInnerOptVec u Y k * ‖star (u i) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2)
      else if i = k then (star (u k) ⬝ᵥ dpcDualFilter u Y k).re
      else 0 := by
  rw [dpcSensitivityMat]

/-- Entrywise evaluation of `dpcSensitivityMat`. -/
@[simp, grind =]
theorem dpcSensitivityMat_apply {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (k i : Fin K) :
    dpcSensitivityMat u Y k i =
      if i < k then -(dpcInnerOptVec u Y k * ‖star (u i) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2)
      else if i = k then (star (u k) ⬝ᵥ dpcDualFilter u Y k).re
      else 0 := by
  rw [dpcSensitivityMat_def, Matrix.of_apply]

/-- `dpcSensitivityMat u Y` is lower-triangular. -/
theorem dpcSensitivityMat_isLowerTriangular {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : (dpcSensitivityMat u Y).IsLowerTriangular := by
  intro k i hki
  rw [dpcSensitivityMat_apply]
  split_ifs with h1 h2
  · exact absurd h1 (not_lt_of_gt hki)
  · exact absurd h2 (ne_of_gt hki)
  · rfl

/-- Every diagonal entry of `dpcSensitivityMat u Y` is strictly positive when `0 < K`, `Y.PosDef`,
and `∀ k, u k ≠ 0`. -/
theorem dpcSensitivityMat_diag_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    0 < dpcSensitivityMat u Y k k := by
  have hpos := dpcInnerOptVec_pos hK u hY hu
  have hM := posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) k
  rw [dpcSensitivityMat_apply, dpcDualFilter_apply]
  split_ifs with h1 h2
  · exact absurd h1 (lt_irrefl k)
  · exact hM.inv.re_dotProduct_pos (hu k)
  · exact absurd rfl h2

/-- `dpcSensitivityMat u Y` is invertible (`IsUnit`) when `0 < K`, `Y.PosDef`, and
`∀ k, u k ≠ 0`. -/
theorem isUnit_dpcSensitivityMat {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    IsUnit (dpcSensitivityMat u Y) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (dpcSensitivityMat u Y).det = ∏ k : Fin K, dpcSensitivityMat u Y k k :=
    Matrix.det_of_isLowerTriangular _ (dpcSensitivityMat_isLowerTriangular u Y)
  rw [hdet, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (dpcSensitivityMat_diag_pos hK u hY hu k).ne'

/-- Sensitivity weight vector `a = (A(Y)⁻¹)ᵀ 1_K` (`\eqref{eq-gradY}`). -/
def dpcSensitivityWeight {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (k : Fin K) : ℝ :=
  ((dpcSensitivityMat u Y)⁻¹ᵀ *ᵥ (1 : Fin K → ℝ)) k

/-- Definitional expansion of `dpcSensitivityWeight`. -/
theorem dpcSensitivityWeight_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcSensitivityWeight u Y = (dpcSensitivityMat u Y)⁻¹ᵀ *ᵥ (1 : Fin K → ℝ) :=
  funext fun k ↦ by rw [dpcSensitivityWeight]

/-- Pointwise evaluation of `dpcSensitivityWeight`. -/
@[simp, grind =]
theorem dpcSensitivityWeight_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (k : Fin K) :
    dpcSensitivityWeight u Y k = ((dpcSensitivityMat u Y)⁻¹ᵀ *ᵥ (1 : Fin K → ℝ)) k := by
  rw [dpcSensitivityWeight]

/-- Linear system `(dpcSensitivityMat u Y)ᵀ *ᵥ dpcSensitivityWeight u Y = 1`. -/
theorem dpcSensitivityMat_transpose_mulVec_weight {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    (dpcSensitivityMat u Y)ᵀ *ᵥ dpcSensitivityWeight u Y = 1 := by
  have hunit := isUnit_dpcSensitivityMat hK u hY hu
  have hdetT : IsUnit (dpcSensitivityMat u Y)ᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [dpcSensitivityWeight_def, Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]

/-- Strict positivity of every entry `dpcSensitivityWeight u Y k > 0`. -/
theorem dpcSensitivityWeight_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    0 < dpcSensitivityWeight u Y k := by
  have hsys := dpcSensitivityMat_transpose_mulVec_weight hK u hY hu
  have hpos_d := dpcInnerOptVec_pos hK u hY hu
  have hind : ∀ n : ℕ, ∀ j : Fin K, K - (j : ℕ) ≤ n → 0 < dpcSensitivityWeight u Y j := by
    intro n; induction n with
    | zero => intro j hj; omega
    | succ n ih =>
        intro j hj
        have hrow := congrFun hsys j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply] at hrow
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hrow
        have hdiag_pos : 0 < dpcSensitivityMat u Y j j := dpcSensitivityMat_diag_pos hK u hY hu j
        have hoff_le : ∑ i ∈ Finset.univ.erase j,
            dpcSensitivityMat u Y i j * dpcSensitivityWeight u Y i ≤ 0 := by
          refine Finset.sum_nonpos fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h0 : dpcSensitivityMat u Y i j = 0 :=
              dpcSensitivityMat_isLowerTriangular u Y hlt
            rw [h0, zero_mul]
          · have hle0 : dpcSensitivityMat u Y i j ≤ 0 := by
              rw [dpcSensitivityMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
              exact neg_nonpos.mpr (mul_nonneg (hpos_d i).le (sq_nonneg _))
            have hwi_pos : 0 < dpcSensitivityWeight u Y i := ih i (by omega)
            exact mul_nonpos_of_nonpos_of_nonneg hle0 hwi_pos.le
        have hprod_pos : 0 < dpcSensitivityMat u Y j j * dpcSensitivityWeight u Y j := by linarith
        exact pos_of_mul_pos_right hprod_pos hdiag_pos.le
  exact hind K k (by omega)

/-- Strict positivity of the sum `∑ k, dpcSensitivityWeight u Y k > 0`. -/
theorem sum_dpcSensitivityWeight_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    0 < ∑ k : Fin K, dpcSensitivityWeight u Y k := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_pos (fun k _ ↦ dpcSensitivityWeight_pos hK u hY hu k) Finset.univ_nonempty

/-- Outer gradient `\nabla \gamma_o(Y)` of the inner optimal value (`\eqref{eq-gradY}`). -/
def dpcOuterGrad {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  -(((∑ k : Fin K, dpcSensitivityWeight u Y k)⁻¹ : ℝ) : ℂ) •
    ∑ k : Fin K,
      ((dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k : ℝ) : ℂ) •
        Matrix.vecMulVec (dpcDualFilter u Y k) (star (dpcDualFilter u Y k))

/-- Definitional expansion of `dpcOuterGrad`. -/
theorem dpcOuterGrad_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcOuterGrad u Y =
      -(((∑ k : Fin K, dpcSensitivityWeight u Y k)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin K,
          ((dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k : ℝ) : ℂ) •
            Matrix.vecMulVec (dpcDualFilter u Y k) (star (dpcDualFilter u Y k)) := by
  rw [dpcOuterGrad]

/-- The outer gradient `dpcOuterGrad u Y` is always Hermitian. -/
theorem isHermitian_dpcOuterGrad {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : (dpcOuterGrad u Y).IsHermitian := by
  rw [dpcOuterGrad_def, neg_smul]
  have hsum : (∑ k : Fin K,
      ((dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k : ℝ) : ℂ) •
        Matrix.vecMulVec (dpcDualFilter u Y k) (star (dpcDualFilter u Y k))).IsHermitian :=
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb ↦ ha.add hb)
      Matrix.isHermitian_zero fun k _ ↦
        (isHermitian_vecMulVec_self (dpcDualFilter u Y k)).smul (Complex.conj_ofReal _)
  exact (hsum.smul (Complex.conj_ofReal _)).neg

/-- Continuous `ℝ`-linear functional `H ↦ Re(tr(∇γ_o(Y) H))` representing the Fréchet
derivative of `γ_o` at `Y` (`\eqref{eq-gradY}`, Appendix D `\label{A-4}`). -/
def dpcOuterGradCLM {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    selfAdjoint (Matrix (Fin r) (Fin r) ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (Fin r) ℝ ℂ).toContinuousLinearMap.comp
    ((LinearMap.mulLeft ℝ (dpcOuterGrad u Y)).toContinuousLinearMap.comp
      (selfAdjointSubmodule r).subtypeL))

/-- Characterization of `dpcOuterGradCLM` via functional extensionality. -/
theorem dpcOuterGradCLM_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    ⇑(dpcOuterGradCLM u Y) = fun H : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦
      ((dpcOuterGrad u Y) * H.1).trace.re := by
  ext H; rw [dpcOuterGradCLM]; rfl

/-- Pointwise evaluation of `dpcOuterGradCLM`. -/
@[simp, grind =]
theorem dpcOuterGradCLM_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (H : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :
    dpcOuterGradCLM u Y H = ((dpcOuterGrad u Y) * H.1).trace.re := by
  rw [dpcOuterGradCLM]; rfl

private def dpcImplicitMap {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (p : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ)) : (Fin K → ℝ) × ℝ :=
  (fun k : Fin K ↦
      p.2.1 k * (star (u k) ⬝ᵥ (Ring.inverse (dpcDualMatrixStep u p.1.1 p.2.1 k) *ᵥ u k)).re -
        p.2.2,
    (∑ k : Fin K, p.2.1 k) - 1)

private def dpcImplicitD2Inv {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (q : (Fin K → ℝ) × ℝ) : (Fin K → ℝ) × ℝ :=
  let a := dpcSensitivityWeight u Y
  let S := ∑ k : Fin K, a k
  let δγ := (q.2 - (a ⬝ᵥ q.1)) / S
  ((dpcSensitivityMat u Y)⁻¹ *ᵥ (q.1 + δγ • (1 : Fin K → ℝ)), δγ)

private def dpcImplicitDeriv {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y₀ : Matrix (Fin r) (Fin r) ℂ) :
    (selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ)) →ₗ[ℝ] (Fin K → ℝ) × ℝ where
  toFun h :=
    (fun k : Fin K ↦
        (dpcSensitivityMat u Y₀ *ᵥ h.2.1) k - h.2.2 -
          dpcInnerOptVec u Y₀ k *
            ((Matrix.vecMulVec (dpcDualFilter u Y₀ k) (star (dpcDualFilter u Y₀ k)) *
              h.1.1).trace).re,
      ∑ k : Fin K, h.2.1 k)
  map_add' h₁ h₂ := by
    ext k
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add,
        AddSubgroup.coe_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      ring
    · simp [Finset.sum_add_distrib]
  map_smul' c h := by
    ext k
    · have hcoe : ((c • h.1 : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) =
          c • h.1.1 := rfl
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_smul, hcoe, Matrix.mul_smul, Matrix.trace_smul,
        Complex.real_smul, Complex.re_ofReal_mul]
      ring
    · simp [Finset.mul_sum]

private lemma hasFDerivAt_and_contDiffAt_dpcImplicitMap {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y₀ : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)}
    (hY₀ : Y₀.1.PosDef) (hu : ∀ k, u k ≠ 0) :
    ContDiffAt ℝ 2 (dpcImplicitMap u)
        (Y₀, (dpcInnerOptVec u Y₀.1, dpcInnerOptVal u Y₀.1)) ∧
      HasFDerivAt (dpcImplicitMap u) (dpcImplicitDeriv u Y₀.1).toContinuousLinearMap
        (Y₀, (dpcInnerOptVec u Y₀.1, dpcInnerOptVal u Y₀.1)) := by
  let p₀ : (Fin K → ℝ) × ℝ := (dpcInnerOptVec u Y₀.1, dpcInnerOptVal u Y₀.1)
  obtain ⟨_, hpos₀, _, _⟩ := dpcInnerOpt_eq hK u hY₀ hu
  let M_step (k : Fin K) :
      selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ) → Matrix (Fin r) (Fin r) ℂ :=
    fun p ↦ dpcDualMatrixStep u p.1.1 p.2.1 k
  let M_lin (k : Fin K) :
      (selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ)) →L[ℝ]
        Matrix (Fin r) (Fin r) ℂ :=
    ((selfAdjointSubmodule r).subtypeL.comp
      (ContinuousLinearMap.fst ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
        ((Fin K → ℝ) × ℝ))) +
      ∑ i ∈ Finset.univ.filter (· < k),
        ((ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.fst ℝ (Fin K → ℝ) ℝ).comp
            (ContinuousLinearMap.snd ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
              ((Fin K → ℝ) × ℝ)))).smulRight
          (Matrix.vecMulVec (u i) (star (u i)))
  have hM_eq (k : Fin K) : M_step k = fun p ↦ M_lin k p := by
    ext p; simp only [M_step, M_lin, dpcDualMatrixStep_def, add_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
    rfl
  have hM_pos (k : Fin K) : (M_step k (Y₀, p₀)).PosDef :=
    posDef_dpcDualMatrixStep u hY₀ (fun i ↦ (hpos₀ i).le) k
  let evalQuadLin (k : Fin K) : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ star (u k) ⬝ᵥ (A *ᵥ u k)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, Matrix.smul_mulVec, dotProduct_smul] }
  let evalQuad (k : Fin K) : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (evalQuadLin k).toContinuousLinearMap
  let d_proj (k : Fin K) :
      (selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ (Fin K → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
          ((Fin K → ℝ) × ℝ)))
  let γ_proj :
      (selfAdjoint (Matrix (Fin r) (Fin r) ℂ) × ((Fin K → ℝ) × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
        ((Fin K → ℝ) × ℝ))
  have hq_cd (k : Fin K) :
      ContDiffAt ℝ 2 (fun p ↦ (star (u k) ⬝ᵥ (Ring.inverse (M_step k p) *ᵥ u k)).re) (Y₀, p₀) :=
    (evalQuad k).contDiff.contDiffAt.comp (Y₀, p₀)
      (((hM_eq k ▸ (M_lin k).contDiff.contDiffAt) : ContDiffAt ℝ 2 (M_step k) (Y₀, p₀)).inverse
        (hM_pos k).isUnit)
  have hq_fd (k : Fin K) :
      HasFDerivAt (fun p ↦ (star (u k) ⬝ᵥ (Ring.inverse (M_step k p) *ᵥ u k)).re)
        ((evalQuad k).comp
          (-((LinearMap.mulLeft ℝ (M_step k (Y₀, p₀))⁻¹).toContinuousLinearMap.comp
            ((LinearMap.mulRight ℝ (M_step k (Y₀, p₀))⁻¹).toContinuousLinearMap.comp
              (M_lin k))))) (Y₀, p₀) :=
    (evalQuad k).hasFDerivAt.comp (Y₀, p₀)
      (hasFDerivAt_ringInverse_of_posDef (hM_eq k ▸ (M_lin k).hasFDerivAt)
        (hM_eq k ▸ (M_lin k).contDiff.contDiffAt) (hM_pos k))
  refine ⟨ContDiffAt.prodMk (contDiffAt_pi.mpr fun k ↦
      ((d_proj k).contDiff.contDiffAt.mul (hq_cd k)).sub γ_proj.contDiff.contDiffAt)
    ((ContDiffAt.sum fun k _ ↦ (d_proj k).contDiff.contDiffAt).sub contDiffAt_const), ?_⟩
  have hraw := HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun k ↦
      ((d_proj k).hasFDerivAt.mul (hq_fd k)).sub γ_proj.hasFDerivAt)
    ((HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ (d_proj k).hasFDerivAt).sub
      (hasFDerivAt_const (1 : ℝ) (Y₀, p₀)))
  have hraw' :
      HasFDerivAt (dpcImplicitMap u)
        ((ContinuousLinearMap.pi fun k ↦
          (d_proj k) (Y₀, p₀) •
            evalQuad k ∘L
              (-LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (M_step k (Y₀, p₀))⁻¹) ∘L
                LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (M_step k (Y₀, p₀))⁻¹) ∘L
                  M_lin k) +
          (star (u k) ⬝ᵥ Ring.inverse (M_step k (Y₀, p₀)) *ᵥ u k).re • d_proj k - γ_proj).prod
          (∑ i, d_proj i - 0)) (Y₀, p₀) :=
    hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
      Prod.ext (funext fun k ↦ rfl) (by simp [dpcImplicitMap, d_proj]))
  refine hraw'.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  ext k
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, neg_apply,
      evalQuad, evalQuadLin, d_proj, γ_proj, M_lin, selfAdjointSubmodule,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Submodule.subtypeL_apply, Complex.reCLM_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      dpcImplicitDeriv, dpcDualFilter_apply]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← Matrix.mul_assoc,
      re_dotProduct_mul_mul_inv_eq_trace (u k) (hM_pos k) h.1.1,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hterm (i : Fin K) :
        (star (u k) ⬝ᵥ (((M_step k (Y₀, p₀))⁻¹ *
          (h.2.1 i • Matrix.vecMulVec (u i) (star (u i)) *
            (M_step k (Y₀, p₀))⁻¹)) *ᵥ u k)).re =
          h.2.1 i * ‖star (u i) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)‖ ^ 2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul, Complex.re_ofReal_mul, ← Matrix.mul_assoc,
        re_dotProduct_mul_rankOne_mul_inv (u k) (u i) (hM_pos k)]
    simp_rw [hterm]
    have hq_diag : (star (u k) ⬝ᵥ (Ring.inverse (M_step k (Y₀, p₀)) *ᵥ u k)).re =
        (star (u k) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)).re := by
      rw [ringInverse_eq_matrixInv (hM_pos k).isUnit]
    rw [hq_diag, Finset.sum_filter]
    have hdiag : (dpcSensitivityMat u Y₀.1 *ᵥ h.2.1) k =
        (∑ x : Fin K, if x < k then -(dpcInnerOptVec u Y₀.1 k *
          ‖star (u x) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)‖ ^ 2) * h.2.1 x else 0) +
        (star (u k) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)).re * h.2.1 k := by
      have hsplit (x : Fin K) :
          dpcSensitivityMat u Y₀.1 k x * h.2.1 x =
          (if x < k then -(dpcInnerOptVec u Y₀.1 k *
            ‖star (u x) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)‖ ^ 2) * h.2.1 x else 0) +
          (if x = k then (star (u k) ⬝ᵥ ((M_step k (Y₀, p₀))⁻¹ *ᵥ u k)).re * h.2.1 x else 0) := by
        simp only [dpcSensitivityMat_apply, dpcDualFilter_apply, M_step, p₀]
        split_ifs with h1 h2 h3
        · exact absurd (h2 ▸ h1) (lt_irrefl k)
        · simp
        · simp
        · simp
      change ∑ x : Fin K, dpcSensitivityMat u Y₀.1 k x * h.2.1 x = _
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hdiag]
    dsimp only [M_step, p₀]
    have hsum_d :
        ∑ x : Fin K, (if x < k then -(dpcInnerOptVec u Y₀.1 k *
          ‖star (u x) ⬝ᵥ ((dpcDualMatrixStep u Y₀.1 (dpcInnerOptVec u Y₀.1) k)⁻¹ *ᵥ u k)‖ ^ 2) *
          h.2.1 x else 0) =
        -(dpcInnerOptVec u Y₀.1 k * ∑ x : Fin K, if x < k then
          h.2.1 x *
            ‖star (u x) ⬝ᵥ ((dpcDualMatrixStep u Y₀.1 (dpcInnerOptVec u Y₀.1) k)⁻¹ *ᵥ u k)‖ ^ 2
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_d]
    ring
  · simp [dpcImplicitDeriv, d_proj]

/-- `C²` smoothness and Fréchet differentiability of `X ↦ dpcInnerOptVal u X.1` on the open cone
of Hermitian positive definite matrices (`\eqref{eq-gradY}`, Appendix D `\label{A-4}`). -/
theorem hasFDerivAt_and_contDiffAt_dpcInnerOptVal {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y₀ : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)}
    (hY₀ : Y₀.1.PosDef) (hu : ∀ k, u k ≠ 0) :
    ContDiffAt ℝ 2 (fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦ dpcInnerOptVal u X.1) Y₀ ∧
      HasFDerivAt (fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦ dpcInnerOptVal u X.1)
        (dpcOuterGradCLM u Y₀.1) Y₀ := by
  let p₀ : (Fin K → ℝ) × ℝ := (dpcInnerOptVec u Y₀.1, dpcInnerOptVal u Y₀.1)
  obtain ⟨hsum₀, hpos₀, _, heq₀⟩ := dpcInnerOpt_eq hK u hY₀ hu
  obtain ⟨hF_cd, hF_fderiv⟩ := hasFDerivAt_and_contDiffAt_dpcImplicitMap hK u hY₀ hu
  let D2 : ((Fin K → ℝ) × ℝ) →L[ℝ] ((Fin K → ℝ) × ℝ) :=
    (dpcImplicitDeriv u Y₀.1).toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) ((Fin K → ℝ) × ℝ)
  let invLin : ((Fin K → ℝ) × ℝ) →ₗ[ℝ] ((Fin K → ℝ) × ℝ) :=
    { toFun := dpcImplicitD2Inv u Y₀.1
      map_add' := fun q₁ q₂ ↦ by
        simp only [dpcImplicitD2Inv, Prod.fst_add, Prod.snd_add, dotProduct_add,
          Matrix.mulVec_add]
        have hsc : ((q₁.2 + q₂.2 -
              (dpcSensitivityWeight u Y₀.1 ⬝ᵥ q₁.1 + dpcSensitivityWeight u Y₀.1 ⬝ᵥ q₂.1)) /
              ∑ k, dpcSensitivityWeight u Y₀.1 k) • (1 : Fin K → ℝ) =
            ((q₁.2 - dpcSensitivityWeight u Y₀.1 ⬝ᵥ q₁.1) /
              ∑ k, dpcSensitivityWeight u Y₀.1 k) • (1 : Fin K → ℝ) +
            ((q₂.2 - dpcSensitivityWeight u Y₀.1 ⬝ᵥ q₂.1) /
              ∑ k, dpcSensitivityWeight u Y₀.1 k) • (1 : Fin K → ℝ) := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
        rw [hsc, Matrix.mulVec_add]
        refine Prod.ext (funext fun k ↦ ?_) (by simp only [Prod.snd_add]; ring)
        simp only [Prod.fst_add, Pi.add_apply]; ring
      map_smul' := fun c q ↦ by
        simp only [dpcImplicitD2Inv, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, dotProduct_smul, ← mul_sub, mul_div_assoc, mul_smul, ← smul_add,
          Matrix.mulVec_smul]
        exact Prod.ext (funext fun k ↦ rfl) (by simp only [Prod.smul_snd, smul_eq_mul]) }
  have hdetA : IsUnit (dpcSensitivityMat u Y₀.1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dpcSensitivityMat hK u hY₀ hu)
  have hS_ne : (∑ k : Fin K, dpcSensitivityWeight u Y₀.1 k) ≠ 0 :=
    (sum_dpcSensitivityWeight_pos hK u hY₀ hu).ne'
  have hleft : ∀ q : (Fin K → ℝ) × ℝ, invLin (D2 q) = q := by
    intro q
    have hrow (k : Fin K) :
        ∑ i : Fin K, dpcSensitivityWeight u Y₀.1 i * dpcSensitivityMat u Y₀.1 i k = 1 := by
      have h0 := congrFun (dpcSensitivityMat_transpose_mulVec_weight hK u hY₀ hu) k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hdot_a : dpcSensitivityWeight u Y₀.1 ⬝ᵥ
        (dpcSensitivityMat u Y₀.1 *ᵥ q.1 - q.2 • (1 : Fin K → ℝ)) =
        (∑ k : Fin K, q.1 k) - q.2 * ∑ k : Fin K, dpcSensitivityWeight u Y₀.1 k := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        (Finset.sum_congr rfl fun i _ ↦ by ring)
      calc ∑ i : Fin K, dpcSensitivityWeight u Y₀.1 i * (dpcSensitivityMat u Y₀.1 i k * q.1 k)
          = (∑ i : Fin K,
              dpcSensitivityWeight u Y₀.1 i * dpcSensitivityMat u Y₀.1 i k) * q.1 k := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = q.1 k := by rw [hrow k, one_mul]
    dsimp only [D2, invLin, dpcImplicitD2Inv, dpcImplicitDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [AddSubgroup.coe_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero]
    have hvec_eq : (fun k ↦ (dpcSensitivityMat u Y₀.1 *ᵥ q.1) k - q.2) =
        dpcSensitivityMat u Y₀.1 *ᵥ q.1 - q.2 • (1 : Fin K → ℝ) := by
      ext k; simp
    have hδγ : ((∑ k : Fin K, q.1 k) - dpcSensitivityWeight u Y₀.1 ⬝ᵥ
        (fun k ↦ (dpcSensitivityMat u Y₀.1 *ᵥ q.1) k - q.2)) /
        ∑ k : Fin K, dpcSensitivityWeight u Y₀.1 k = q.2 := by
      rw [hvec_eq, hdot_a]; field_simp [hS_ne]; ring
    rw [hδγ, hvec_eq, sub_add_cancel, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetA,
      Matrix.one_mulVec]
  have hright : ∀ q : (Fin K → ℝ) × ℝ, D2 (invLin q) = q := by
    intro q
    dsimp only [D2, invLin, dpcImplicitD2Inv, dpcImplicitDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [AddSubgroup.coe_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        add_sub_cancel_right]
    · have hsum_inv : ∑ k : Fin K, ((dpcSensitivityMat u Y₀.1)⁻¹ *ᵥ
          (q.1 + ((q.2 - dpcSensitivityWeight u Y₀.1 ⬝ᵥ q.1) /
            ∑ j : Fin K, dpcSensitivityWeight u Y₀.1 j) • (1 : Fin K → ℝ))) k =
          dpcSensitivityWeight u Y₀.1 ⬝ᵥ
            (q.1 + ((q.2 - dpcSensitivityWeight u Y₀.1 ⬝ᵥ q.1) /
              ∑ j : Fin K, dpcSensitivityWeight u Y₀.1 j) • (1 : Fin K → ℝ)) := by
        simp only [dpcSensitivityWeight_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.one_apply, mul_one, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum_inv, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, Pi.one_apply, mul_one]
      field_simp [hS_ne]; ring
  let eD2 : ((Fin K → ℝ) × ℝ) ≃L[ℝ] ((Fin K → ℝ) × ℝ) :=
    { invFun := invLin, left_inv := hleft, right_inv := hright,
      continuous_toFun := D2.continuous,
      continuous_invFun := invLin.toContinuousLinearMap.continuous,
      __ := D2.toLinearMap }
  have hinv₂ :
      (fderiv ℝ (dpcImplicitMap u) (Y₀, p₀) ∘L
        ContinuousLinearMap.inr ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
          ((Fin K → ℝ) × ℝ)).IsInvertible := by
    rw [hF_fderiv.fderiv]; exact ⟨eD2, rfl⟩
  let g := hF_cd.implicitFunction (by decide : (2 : WithTop ℕ∞) ≠ 0) hinv₂
  have hg_cd : ContDiffAt ℝ 2 g Y₀ := hF_cd.contDiffAt_implicitFunction (by decide) hinv₂
  have hg_self : g Y₀ = p₀ := hF_cd.implicitFunction_apply_self (by decide) hinv₂
  have hF_self : dpcImplicitMap u (Y₀, p₀) = 0 := by
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · have hM := posDef_dpcDualMatrixStep u hY₀ (fun i ↦ (hpos₀ i).le) k
      dsimp only [dpcImplicitMap, p₀]
      rw [ringInverse_eq_matrixInv hM.isUnit]
      exact sub_eq_zero.mpr (heq₀ k).symm
    · dsimp only [dpcImplicitMap, p₀]; exact sub_eq_zero.mpr hsum₀
  have hev_g : g =ᶠ[nhds Y₀] fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦
      (dpcInnerOptVec u X.1, dpcInnerOptVal u X.1) := by
    have hev_d : ∀ᶠ X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) in nhds Y₀,
        ∀ k : Fin K, 0 < (g X).1 k := by
      rw [eventually_all]; intro k
      have hck : ContinuousAt (fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦ (g X).1 k) Y₀ :=
        ((continuous_apply k).comp continuous_fst).continuousAt.comp hg_cd.continuousAt
      exact hck.eventually (lt_mem_nhds (by dsimp only; rw [hg_self]; exact hpos₀ k))
    filter_upwards [hF_cd.eventually_apply_implicitFunction (by decide) hinv₂,
      Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hY₀, hev_d] with X hFX hX_pd hXd_pos
    change dpcImplicitMap u (X, g X) = dpcImplicitMap u (Y₀, p₀) at hFX
    rw [hF_self] at hFX
    have hsumX : ∑ k : Fin K, (g X).1 k = 1 := sub_eq_zero.mp (congrArg Prod.snd hFX)
    have heqX (k : Fin K) : (g X).2 =
        (g X).1 k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u X.1 (g X).1 k)⁻¹ *ᵥ u k)).re := by
      have hM_X := posDef_dpcDualMatrixStep u hX_pd (fun i ↦ (hXd_pos i).le) k
      have hk0 := congrFun (congrArg Prod.fst hFX) k
      dsimp only [dpcImplicitMap, Pi.zero_apply] at hk0
      rw [ringInverse_eq_matrixInv hM_X.isUnit] at hk0
      exact (sub_eq_zero.mp hk0).symm
    obtain ⟨hd_eq, hγ_eq⟩ := dpcInnerOpt_unique hK u hX_pd hu hsumX hXd_pos heqX
    exact Prod.ext hd_eq hγ_eq
  refine ⟨((ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).contDiff.contDiffAt.comp Y₀ hg_cd)
      |>.congr_of_eventuallyEq (hev_g.mono fun X hX ↦ (congrArg Prod.snd hX).symm), ?_⟩
  have hval_fd := (ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).hasFDerivAt.comp Y₀
    ((hF_cd.hasStrictFDerivAt_implicitFunction (by decide) hinv₂).hasFDerivAt.congr_of_eventuallyEq
      hev_g.symm)
  refine hval_fd.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hinv_eq :
      (fderiv ℝ (dpcImplicitMap u) (Y₀, p₀) ∘L
        ContinuousLinearMap.inr ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
          ((Fin K → ℝ) × ℝ)).inverse =
        invLin.toContinuousLinearMap := by
    have hcomp :
        (fderiv ℝ (dpcImplicitMap u) (Y₀, p₀) ∘L
          ContinuousLinearMap.inr ℝ (selfAdjoint (Matrix (Fin r) (Fin r) ℂ))
            ((Fin K → ℝ) × ℝ)) = (eD2 : ((Fin K → ℝ) × ℝ) →L[ℝ] ((Fin K → ℝ) × ℝ)) := by
      rw [hF_fderiv.fderiv]; rfl
    rw [hcomp, ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.ext fun q ↦ rfl
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
  rw [hinv_eq]
  simp only [hF_fderiv.fderiv, ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_snd',
    dpcOuterGradCLM_apply, dpcOuterGrad_def, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_ofReal_mul]
  dsimp only [invLin, dpcImplicitD2Inv, dpcImplicitDeriv, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Matrix.mulVec_zero, neg_zero, zero_sub,
    mul_neg, Finset.sum_const_zero, Finset.sum_neg_distrib, dotProduct, neg_div]
  rw [neg_neg, div_eq_inv_mul, ← neg_mul]
  congr 2
  ext k; rw [mul_assoc]

/-- `C²` smoothness of `X ↦ dpcInnerOptVal u X.1` on the open cone of Hermitian positive definite
matrices. -/
theorem contDiffAt_dpcInnerOptVal {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y₀ : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)} (hY₀ : Y₀.1.PosDef) (hu : ∀ k, u k ≠ 0) :
    ContDiffAt ℝ 2 (fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦ dpcInnerOptVal u X.1) Y₀ :=
  (hasFDerivAt_and_contDiffAt_dpcInnerOptVal hK u hY₀ hu).1

/-- Fréchet derivative `HasFDerivAt` of `X ↦ dpcInnerOptVal u X.1` given by `dpcOuterGradCLM u Y₀.1`
(`\eqref{eq-gradY}`, Appendix D `\label{A-4}`). -/
theorem hasFDerivAt_dpcInnerOptVal {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y₀ : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)} (hY₀ : Y₀.1.PosDef) (hu : ∀ k, u k ≠ 0) :
    HasFDerivAt (fun X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) ↦ dpcInnerOptVal u X.1)
      (dpcOuterGradCLM u Y₀.1) Y₀ :=
  (hasFDerivAt_and_contDiffAt_dpcInnerOptVal hK u hY₀ hu).2

end OuterGradient

end Papers.arxiv_2109_00779

end
