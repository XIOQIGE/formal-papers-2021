module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ComplexStabilizability
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2111_08923.SteinCriteria

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Dual Discrete-Time Algebraic Riccati Equations and PBH Equivalences

Section 2.3 and PBH equivalence (`L905–909`) of Chiang and
Fan (`arXiv:2111.08923v1`) under standard Lean axioms. Formalization notes (`README.md`): `L517`,
`L552`, `L561–562`, `L569–570`, and `L907`.
-/

public section
open scoped Matrix ComplexOrder
namespace Papers.arxiv_2111_08923

/-! ### 1. Inverse congruence and auxiliary matrix identities -/
section Helpers
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma detU {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℂ} (h : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
private lemma isUnit_conjTranspose_iff {M : Matrix n n ℂ} : IsUnit Mᴴ ↔ IsUnit M := by
  simp [Matrix.isUnit_iff_isUnit_det]
private lemma isUnit_one_add_mul_comm {P Q : Matrix n n ℂ} (hPQ : IsUnit (1 + P * Q)) :
    IsUnit (1 + Q * P) := by
  refine (isUnit_and_inv_eq_of_mul_eq_one (N := 1 - Q * (1 + P * Q)⁻¹ * P) ?_).1
  rw [Matrix.mul_sub, Matrix.mul_one, show (1 + Q * P) * (Q * (1 + P * Q)⁻¹ * P) =
    Q * ((1 + P * Q) * (1 + P * Q)⁻¹) * P by simp [Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc], Matrix.mul_nonsing_inv _ (detU hPQ), Matrix.mul_one,
    add_sub_cancel_right]
private lemma mul_inv_one_add_comm {P Q : Matrix n n ℂ} (hPQ : IsUnit (1 + P * Q)) :
    Q * (1 + P * Q)⁻¹ = (1 + Q * P)⁻¹ * Q := by
  have hl := Matrix.nonsing_inv_mul _ (detU (isUnit_one_add_mul_comm hPQ))
  rw [show Q * (1 + P * Q)⁻¹ = (1 + Q * P)⁻¹ * ((1 + Q * P) * Q) * (1 + P * Q)⁻¹ by
      simp only [← Matrix.mul_assoc, hl, Matrix.one_mul], show (1 + Q * P) * Q =
      Q * (1 + P * Q) by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (detU hPQ), Matrix.mul_one]
private lemma isUnit_neg_inv_iff {X : Matrix n n ℂ} : IsUnit (-X⁻¹) ↔ IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, IsUnit.mul_iff, Matrix.det_nonsing_inv]
  simp [Matrix.isUnit_iff_isUnit_det]

/-- Inverse-congruence $X^{(A)} := A^{-\mathrm{H}} X A^{-1}$. -/
noncomputable def conjInv (A X : Matrix n n ℂ) : Matrix n n ℂ := A⁻¹ᴴ * X * A⁻¹
theorem conjInv_def (A X : Matrix n n ℂ) : conjInv A X = A⁻¹ᴴ * X * A⁻¹ := by rfl
@[simp, grind =] theorem conjInv_zero (A : Matrix n n ℂ) : conjInv A 0 = 0 := by
  simp [conjInv_def]
@[simp, grind =] theorem conjInv_one_left (X : Matrix n n ℂ) : conjInv 1 X = X := by
  simp [conjInv_def]
/-- Inverse-congruence distributes over subtraction. -/
theorem conjInv_sub (A X Y : Matrix n n ℂ) : conjInv A (X - Y) = conjInv A X - conjInv A Y := by
  simp only [conjInv_def, Matrix.mul_sub, Matrix.sub_mul]
/-- Inverse-congruence preserves Hermiticity. -/
theorem isHermitian_conjInv (A : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (conjInv A X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul A⁻¹ hX
/-- Inverse-congruence preserves positive semidefiniteness. -/
theorem posSemidef_conjInv (A : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (conjInv A X).PosSemidef := hX.conjTranspose_mul_mul_same A⁻¹
/-- Inverse-congruence cancels left/right congruence by `Aᴴ` and `A` when `IsUnit A`. -/
theorem conjInv_conjTranspose_mul_mul {A : Matrix n n ℂ} (hA : IsUnit A) (X : Matrix n n ℂ) :
    conjInv A (Aᴴ * X * A) = X := by
  rw [conjInv_def, Matrix.conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ⁻¹ Aᴴ, Matrix.nonsing_inv_mul Aᴴ
    (detU (isUnit_conjTranspose_iff.mpr hA)), Matrix.one_mul, Matrix.mul_nonsing_inv A (detU hA),
    Matrix.mul_one]
end Helpers

/-! ### 2. First kind of dual DARE coefficients and Woodbury identities -/
section Dual1Coeffs
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- First dual tilde state matrix $\widetilde{A} := A^{-1}$. -/
noncomputable def dual1Atilde (A : Matrix n n ℂ) : Matrix n n ℂ := A⁻¹
theorem dual1Atilde_def (A : Matrix n n ℂ) : dual1Atilde A = A⁻¹ := by rfl
@[simp, grind =] theorem dual1Atilde_one : dual1Atilde (1 : Matrix n n ℂ) = 1 := by
  simp [dual1Atilde_def]
/-- First dual tilde input matrix $\widetilde{B} := A^{-1} B$. -/
noncomputable def dual1Btilde (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Matrix n m ℂ := A⁻¹ * B
theorem dual1Btilde_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    dual1Btilde A B = A⁻¹ * B := by rfl
@[simp, grind =] theorem dual1Btilde_zero (A : Matrix n n ℂ) :
    dual1Btilde A (0 : Matrix n m ℂ) = 0 := by simp [dual1Btilde_def]
/-- First dual tilde cost $\widetilde{H} := H^{(A)}$. -/
noncomputable def dual1Htilde (A H : Matrix n n ℂ) : Matrix n n ℂ := conjInv A H
theorem dual1Htilde_def (A H : Matrix n n ℂ) : dual1Htilde A H = conjInv A H := by rfl
@[simp, grind =] theorem dual1Htilde_zero (A : Matrix n n ℂ) : dual1Htilde A 0 = 0 := by
  simp [dual1Htilde_def]
/-- First dual tilde cross-term $\widetilde{C} := B^H \widetilde{H}$. -/
noncomputable def dual1Ctilde (A : Matrix n n ℂ) (B : Matrix n m ℂ) (H : Matrix n n ℂ) :
    Matrix m n ℂ := Bᴴ * dual1Htilde A H
theorem dual1Ctilde_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (H : Matrix n n ℂ) :
    dual1Ctilde A B H = Bᴴ * dual1Htilde A H := by rfl
@[simp, grind =] theorem dual1Ctilde_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    dual1Ctilde A B 0 = 0 := by simp [dual1Ctilde_def]
/-- First dual tilde weight $\widetilde{R} := R + \widetilde{C} B$. -/
noncomputable def dual1Rtilde (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Matrix m m ℂ := R + dual1Ctilde A B H * B
theorem dual1Rtilde_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Rtilde A B R H = R + dual1Ctilde A B H * B := by rfl
@[simp, grind =] theorem dual1Rtilde_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) : dual1Rtilde A B R 0 = R := by simp [dual1Rtilde_def]
/-- First dual input matrix $\widehat{B} := A^{-1} B$. -/
noncomputable def dual1Bhat (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Matrix n m ℂ := A⁻¹ * B
theorem dual1Bhat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) : dual1Bhat A B = A⁻¹ * B := by rfl
@[simp, grind =] theorem dual1Bhat_zero (A : Matrix n n ℂ) :
    dual1Bhat A (0 : Matrix n m ℂ) = 0 := by simp [dual1Bhat_def]
/-- First dual weighting $\widehat{R} := R + B^{\mathrm{H}} H^{(A)} B$. -/
noncomputable def dual1Rhat (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Matrix m m ℂ := R + Bᴴ * conjInv A H * B
theorem dual1Rhat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Rhat A B R H = R + Bᴴ * conjInv A H * B := by rfl
@[simp, grind =] theorem dual1Rhat_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ) :
    dual1Rhat A B R 0 = R := by simp [dual1Rhat_def]
/-- Positive definiteness of $\widehat{R}$ when $R > 0$ and $H \ge 0$ (`L556`). -/
theorem posDef_dual1Rhat (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    (dual1Rhat A B R H).PosDef := posDef_add_conj_of_posSemidef hR B (posSemidef_conjInv A hH)
/-- Compact first dual state matrix $\widehat{A} := A^{-1} (I + G H^{(A)})^{-1}$. -/
noncomputable def dual1AhatCompact (A G H : Matrix n n ℂ) : Matrix n n ℂ :=
  A⁻¹ * (1 + G * conjInv A H)⁻¹
theorem dual1AhatCompact_def (A G H : Matrix n n ℂ) :
    dual1AhatCompact A G H = A⁻¹ * (1 + G * conjInv A H)⁻¹ := by rfl
@[simp, grind =] theorem dual1AhatCompact_zero_right (A G : Matrix n n ℂ) :
    dual1AhatCompact A G 0 = A⁻¹ := by simp [dual1AhatCompact_def]
/-- Compact first dual Gramian $\widehat{G} := \widehat{A} G A^{-\mathrm{H}}$. -/
noncomputable def dual1GhatCompact (A G H : Matrix n n ℂ) : Matrix n n ℂ :=
  dual1AhatCompact A G H * G * A⁻¹ᴴ
theorem dual1GhatCompact_def (A G H : Matrix n n ℂ) :
    dual1GhatCompact A G H = dual1AhatCompact A G H * G * A⁻¹ᴴ := by rfl
@[simp, grind =] theorem dual1GhatCompact_zero_left (A H : Matrix n n ℂ) :
    dual1GhatCompact A 0 H = 0 := by simp [dual1GhatCompact_def]
/-- Compact first dual stage cost $\widehat{H} := \widehat{A}^{\mathrm{H}} H A^{-1}$. -/
noncomputable def dual1HhatCompact (A G H : Matrix n n ℂ) : Matrix n n ℂ :=
  (dual1AhatCompact A G H)ᴴ * H * A⁻¹
theorem dual1HhatCompact_def (A G H : Matrix n n ℂ) :
    dual1HhatCompact A G H = (dual1AhatCompact A G H)ᴴ * H * A⁻¹ := by rfl
@[simp, grind =] theorem dual1HhatCompact_zero_right (A G : Matrix n n ℂ) :
    dual1HhatCompact A G 0 = 0 := by simp [dual1HhatCompact_def]
/-- Invertibility and explicit inverse of compact $\widehat{A}$. -/
theorem isUnit_dual1AhatCompact {A G H : Matrix n n ℂ} (hA : IsUnit A)
    (hGH : IsUnit (1 + G * conjInv A H)) : IsUnit (dual1AhatCompact A G H) ∧
      (dual1AhatCompact A G H)⁻¹ = (1 + G * conjInv A H) * A := by
  refine isUnit_and_inv_eq_of_mul_eq_one ?_
  rw [dual1AhatCompact_def, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + G * conjInv A H)⁻¹,
    Matrix.nonsing_inv_mul _ (detU hGH), Matrix.one_mul, Matrix.nonsing_inv_mul A (detU hA)]
/-- Congruence form `L517`: $\widehat{G} = ((I + G H^{(A)})^{-1} G)^{(A^{\mathrm{H}})}$. -/
theorem dual1GhatCompact_eq_conjInv (A G H : Matrix n n ℂ) :
    dual1GhatCompact A G H = conjInv Aᴴ ((1 + G * conjInv A H)⁻¹ * G) := by
  rw [dual1GhatCompact_def, dual1AhatCompact_def, conjInv_def Aᴴ,
    ← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv]; simp [Matrix.mul_assoc]
/-- Positive semidefiniteness of compact $\widehat{G}$. -/
theorem posSemidef_dual1GhatCompact (A : Matrix n n ℂ) {G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : (dual1GhatCompact A G H).PosSemidef := by
  have hK := posSemidef_conjInv A hH
  have hmid : ((1 + G * conjInv A H)⁻¹ * G).PosSemidef := by
    rw [← mul_inv_one_add_comm (isUnit_one_add_mul_comm (isUnit_one_add_mul_of_posSemidef hG hK))]
    exact posSemidef_mul_inv_one_add_mul hK hG
  simpa [dual1GhatCompact_def, dual1AhatCompact_def, Matrix.mul_assoc] using
    hmid.conjTranspose_mul_mul_same A⁻¹ᴴ
/-- Positive semidefiniteness of compact $\widehat{H}$. -/
theorem posSemidef_dual1HhatCompact (A : Matrix n n ℂ) {G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : (dual1HhatCompact A G H).PosSemidef := by
  have hK := posSemidef_conjInv A hH
  rw [dual1HhatCompact_def, dual1AhatCompact_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hK.isHermitian.eq, hG.isHermitian.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ᴴ H A⁻¹, ← conjInv_def,
    ← mul_inv_one_add_comm (isUnit_one_add_mul_of_posSemidef hG hK)]
  exact posSemidef_mul_inv_one_add_mul hG hK

section Dual1Primal
variable [Fintype m] [DecidableEq m]
/-- Primal-input first dual state matrix $\widehat{A} := A^{-1} (I + G H^{(A)})^{-1}$. -/
noncomputable def dual1Ahat (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Matrix n n ℂ := dual1AhatCompact A (dareG B R) H
theorem dual1Ahat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Ahat A B R H = A⁻¹ * (1 + dareG B R * conjInv A H)⁻¹ := by rfl
@[simp, grind =] theorem dual1Ahat_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) : dual1Ahat A B R 0 = A⁻¹ := by simp [dual1Ahat_def]
/-- Invertibility of primal-input `dual1Ahat` under `IsUnit A`, `R > 0`, and `H ≥ 0`. -/
theorem isUnit_dual1Ahat {A : Matrix n n ℂ} (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef) :
    IsUnit (dual1Ahat A B R H) := (isUnit_dual1AhatCompact hA (isUnit_one_add_mul_of_posSemidef
  (posSemidef_dareG B hR.posSemidef) (posSemidef_conjInv A hH))).1
/-- Primal-input first dual Gramian $\widehat{G} := \widehat{A} G A^{-\mathrm{H}}$. -/
noncomputable def dual1Ghat (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Matrix n n ℂ := dual1GhatCompact A (dareG B R) H
theorem dual1Ghat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Ghat A B R H = dual1Ahat A B R H * dareG B R * A⁻¹ᴴ := by rfl
@[simp, grind =] theorem dual1Ghat_zero_ctrl (A : Matrix n n ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Ghat A (0 : Matrix n m ℂ) R H = 0 := by simp [dual1Ghat_def]
/-- Positive semidefiniteness of primal-input $\widehat{G}$. -/
theorem posSemidef_dual1Ghat (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : (dual1Ghat A B R H).PosSemidef :=
  posSemidef_dual1GhatCompact A (posSemidef_dareG B hR.posSemidef) hH
/-- Primal-input first dual stage cost $\widehat{H} := \widehat{A}^{\mathrm{H}} H A^{-1}$. -/
noncomputable def dual1Hhat (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Matrix n n ℂ := dual1HhatCompact A (dareG B R) H
theorem dual1Hhat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Hhat A B R H = (dual1Ahat A B R H)ᴴ * H * A⁻¹ := by rfl
@[simp, grind =] theorem dual1Hhat_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) : dual1Hhat A B R 0 = 0 := by simp [dual1Hhat_def]
/-- Positive semidefiniteness of primal-input $\widehat{H}$. -/
theorem posSemidef_dual1Hhat (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : (dual1Hhat A B R H).PosSemidef :=
  posSemidef_dual1HhatCompact A (posSemidef_dareG B hR.posSemidef) hH
/-- Woodbury form `\label{dual3}`(a). -/
theorem dual1Ahat_eq_sub_bhat (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    dual1Ahat A B R H = A⁻¹ - dual1Bhat A B * (dual1Rhat A B R H)⁻¹ * Bᴴ * conjInv A H := by
  rw [dual1Ahat_def, inv_one_add_dareG_mul hR (inDareDom_of_posSemidef hR B (posSemidef_conjInv A
    hH)), Matrix.mul_sub, Matrix.mul_one, dual1Bhat_def, dual1Rhat_def]; simp [Matrix.mul_assoc]
/-- Tilde form (`L558`) for $\widehat{A}$. -/
theorem dual1Ahat_eq_tilde (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : dual1Ahat A B R H =
      dual1Atilde A - dual1Btilde A B * (dual1Rtilde A B R H)⁻¹ * dual1Ctilde A B H := by
  simp [dual1Ahat_eq_sub_bhat A B hR hH, dual1Atilde_def, dual1Btilde_def, dual1Ctilde_def,
    dual1Htilde_def, dual1Bhat_def, dual1Rtilde_def, dual1Rhat_def, Matrix.mul_assoc]
/-- Woodbury form `\label{dual3}`(b): $\widehat{G} = \widehat{B}\widehat{R}^{-1}\widehat{B}^H$. -/
theorem dual1Ghat_eq_dareG (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    dual1Ghat A B R H = dareG (dual1Bhat A B) (dual1Rhat A B R H) := by
  have hGH := detU (isUnit_one_add_mul_of_posSemidef (posSemidef_dareG B hR.posSemidef)
    (posSemidef_conjInv A hH))
  have hstep : (1 + dareG B R * conjInv A H) * (B * (dual1Rhat A B R H)⁻¹) = B * R⁻¹ := by
    rw [← Matrix.mul_assoc, show (1 + dareG B R * conjInv A H) * B = B * R⁻¹ * dual1Rhat A B R H
        by simp [dual1Rhat_def, dareG_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul R (detU hR.isUnit)], Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (detU (posDef_dual1Rhat A B hR hH).isUnit), Matrix.mul_one]
  rw [dual1Ghat_def, dual1Ahat_def, dual1Bhat_def, dareG_def (A⁻¹ * B), Matrix.conjTranspose_mul]
  nth_rw 2 [dareG_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B R⁻¹, ← Matrix.mul_assoc _ (B * R⁻¹), ← hstep,
    Matrix.nonsing_inv_mul_cancel_left _ _ hGH]; simp only [Matrix.mul_assoc]
/-- Repaired Woodbury form `\label{dual3}`(c). -/
theorem dual1Hhat_eq_sub (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : dual1Hhat A B R H =
      conjInv A H - conjInv A H * B * (dual1Rhat A B R H)⁻¹ * Bᴴ * conjInv A H := by
  simp [dual1Hhat_def, dual1Ahat_eq_sub_bhat A B hR hH, dual1Bhat_def, hH.isHermitian.eq,
    (posDef_dual1Rhat A B hR hH).isHermitian.inv.eq, Matrix.sub_mul, Matrix.mul_assoc,
    conjInv_def]
/-- Tilde form (`L558`) for $\widehat{H}$. -/
theorem dual1Hhat_eq_tilde (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : dual1Hhat A B R H =
      dual1Htilde A H - (dual1Ctilde A B H)ᴴ * (dual1Rtilde A B R H)⁻¹ * dual1Ctilde A B H := by
  simp [dual1Hhat_eq_sub A B hR hH, dual1Htilde_def, dual1Ctilde_def, dual1Rtilde_def,
    dual1Rhat_def, (isHermitian_conjInv A hH.isHermitian).eq, Matrix.mul_assoc]
end Dual1Primal
/-- Counterexample on `Fin 2` to the missing `G` typo at `L517`. -/
theorem dual1Ahat_line517_typo_counterexample :
    ∃ A G H : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A ∧ G.PosSemidef ∧ H.PosSemidef ∧
      A⁻¹ * (1 + conjInv A H)⁻¹ ≠ dual1AhatCompact A G H := by
  refine ⟨1, 0, 1, isUnit_one, Matrix.PosSemidef.zero, Matrix.PosDef.one.posSemidef, fun h ↦ ?_⟩
  have hd := congr_arg Matrix.det h
  simp [dual1AhatCompact_def, Matrix.det_nonsing_inv, Matrix.det_fin_two] at hd; norm_num at hd
/-- Counterexample on `Fin 2` to the transpose typo in `(552)` (`L552`). -/
theorem dual1Hhat_line552_typo_counterexample :
    ∃ A B R H : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      conjInv A H - Bᴴ * conjInv A H * (dual1Rhat A B R H)⁻¹ * conjInv A H * B ≠
        dual1Hhat A B R H := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨1, B, 1, 1, isUnit_one, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef, fun h ↦ ?_⟩
  rw [dual1Hhat_eq_sub 1 B Matrix.PosDef.one Matrix.PosDef.one.posSemidef, conjInv_one_left] at h
  have hB : Bᴴ * (1 + Bᴴ * B)⁻¹ * B = B * (1 + Bᴴ * B)⁻¹ * Bᴴ := by
    simpa [dual1Rhat_def] using congr_arg (fun M ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) - M) h
  rw [(isUnit_and_inv_eq_of_mul_eq_one (M := 1 + Bᴴ * B) (N := Matrix.diagonal ![1, (2 : ℂ)⁻¹])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)).2] at hB
  have h00 := congr_fun (congr_fun hB 0) 0
  simp [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00
end Dual1Coeffs

/-! ### 3. First dual DARE operator, universal identity, and spectral reciprocity -/
section Dual1Operator
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Compact first dual DARE operator $\mathcal{D}_1(Y)$. -/
noncomputable def dual1Map (A G H Y : Matrix n n ℂ) : Matrix n n ℂ :=
  dareMap (dual1AhatCompact A G H) (dual1GhatCompact A G H) (dual1HhatCompact A G H) Y
theorem dual1Map_def (A G H Y : Matrix n n ℂ) : dual1Map A G H Y =
    dareMap (dual1AhatCompact A G H) (dual1GhatCompact A G H) (dual1HhatCompact A G H) Y := by rfl
@[simp, grind =] theorem dual1Map_zero (A G H : Matrix n n ℂ) :
    dual1Map A G H 0 = dual1HhatCompact A G H := by simp [dual1Map_def]

section Dual1PrimalOp
variable [Fintype m] [DecidableEq m]
/-- Primal-input first dual DARE operator $\mathcal{D}_1(Y)$. -/
noncomputable def dual1Op (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Y : Matrix n n ℂ) : Matrix n n ℂ :=
  dareMap (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y
theorem dual1Op_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Y : Matrix n n ℂ) : dual1Op A B R H Y =
      dareMap (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y := by rfl
@[simp, grind =] theorem dual1Op_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1Op A B R H 0 = dual1Hhat A B R H := by simp [dual1Op_def]
/-- Equivalence of `dual1Op` with `dareOp` at the hatted matrices. -/
theorem dual1Op_eq_dareOp (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (Y : Matrix n n ℂ) (hR : R.PosDef) (hH : H.PosSemidef) :
    dual1Op A B R H Y =
      dareOp (dual1Ahat A B R H) (dual1Bhat A B) (dual1Rhat A B R H) (dual1Hhat A B R H) Y := by
  rw [dual1Op_def, dareOp_def, dual1Ghat_eq_dareG A B hR hH]
/-- Primal-input domain $\mathrm{dom}(\mathcal{D}_1)$. -/
noncomputable def dual1Dom (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {Y | Y.IsHermitian ∧ IsUnit (1 + dual1Ghat A B R H * Y)}
theorem dual1Dom_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ) (H : Matrix n n ℂ) :
    dual1Dom A B R H = {Y | Y.IsHermitian ∧ IsUnit (1 + dual1Ghat A B R H * Y)} := by rfl
@[simp, grind =] theorem mem_dual1Dom_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Y : Matrix n n ℂ} :
    Y ∈ dual1Dom A B R H ↔ Y.IsHermitian ∧ IsUnit (1 + dual1Ghat A B R H * Y) := by rfl
/-- Primal-input solution set $\mathcal{D}_=^{(1)}$. -/
noncomputable def dual1SolSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  dareCompactSolSet (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H)
theorem dual1SolSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1SolSet A B R H =
      dareCompactSolSet (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) := by rfl
@[simp, grind =] theorem mem_dual1SolSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Y : Matrix n n ℂ} : Y ∈ dual1SolSet A B R H ↔
      Y.IsHermitian ∧ IsUnit (1 + dual1Ghat A B R H * Y) ∧ Y = dual1Op A B R H Y := by
  rw [dual1SolSet_def, mem_dareCompactSolSet_iff, dual1Op_def]
/-- Primal-input supersolution set $\mathcal{D}_\ge^{(1)}$. -/
noncomputable def dual1SuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  dareCompactSuperSet (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H)
theorem dual1SuperSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1SuperSet A B R H =
      dareCompactSuperSet (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) := by rfl
@[simp, grind =] theorem mem_dual1SuperSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Y : Matrix n n ℂ} : Y ∈ dual1SuperSet A B R H ↔
      Y.IsHermitian ∧ IsUnit (1 + dual1Ghat A B R H * Y) ∧
        (Y - dual1Op A B R H Y).PosSemidef := by
  rw [dual1SuperSet_def, mem_dareCompactSuperSet_iff, dual1Op_def]
/-- Every solution of the first dual DARE is a supersolution. -/
theorem dual1SolSet_subset_dual1SuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dual1SolSet A B R H ⊆ dual1SuperSet A B R H :=
  dareCompactSolSet_subset_dareCompactSuperSet _ _ _
/-- Equivalence of `dual1SolSet` with `dareSolSet` at the hatted matrices. -/
theorem dual1SolSet_eq_dareSolSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    dual1SolSet A B R H =
      dareSolSet (dual1Ahat A B R H) (dual1Bhat A B) (dual1Rhat A B R H) (dual1Hhat A B R H) := by
  rw [dual1SolSet_def, dual1Ghat_eq_dareG A B hR hH,
    dareSolSet_eq_dareCompactSolSet _ _ _ (posDef_dual1Rhat A B hR hH)]
/-- Equivalence of `dual1SuperSet` with `dareSuperSet` at the hatted matrices. -/
theorem dual1SuperSet_eq_dareSuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) : dual1SuperSet A B R H =
      dareSuperSet (dual1Ahat A B R H) (dual1Bhat A B) (dual1Rhat A B R H)
        (dual1Hhat A B R H) := by
  rw [dual1SuperSet_def, dual1Ghat_eq_dareG A B hR hH,
    dareSuperSet_eq_dareCompactSuperSet _ _ _ (posDef_dual1Rhat A B hR hH)]
end Dual1PrimalOp

/-- (`L509–511`): $\widehat{A}^{-1} (I - \widehat{G} X) A^{-1} = I - G (X - H)^{(A)}$. -/
theorem inv_dual1AhatCompact_mul_one_sub_dual1GhatCompact_mul_inv {A G H : Matrix n n ℂ}
    (hA : IsUnit A) (hGH : IsUnit (1 + G * conjInv A H)) (X : Matrix n n ℂ) :
    (dual1AhatCompact A G H)⁻¹ * (1 - dual1GhatCompact A G H * X) * A⁻¹ =
      1 - G * conjInv A (X - H) := by
  have hAhat := isUnit_dual1AhatCompact hA hGH
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, dual1GhatCompact_def]; nth_rw 1 [hAhat.2]
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (detU hAhat.1), Matrix.one_mul]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A (detU hA), Matrix.mul_one]
  rw [← Matrix.mul_assoc A⁻¹ᴴ X A⁻¹, ← conjInv_def, conjInv_sub, Matrix.mul_sub]; abel
private lemma dual1Map_neg_add_eq_sub_conjInv {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hG : G.IsHermitian) (hH : H.IsHermitian)
    (hGH : IsUnit (1 + G * conjInv A H)) (hGXhat : IsUnit (1 - dual1GhatCompact A G H * X)) :
    (dual1Map A G H (-X) + X) * (dual1AhatCompact A G H)⁻¹ *
        (1 - dual1GhatCompact A G H * X) = X * A - (1 + X * G) * Aᴴ⁻¹ * (X - H) := by
  have hAhat := isUnit_dual1AhatCompact hA hGH; have hHG := isUnit_one_add_mul_comm hGH
  have hAhatH : (dual1AhatCompact A G H)ᴴ = (1 + conjInv A H * G)⁻¹ * A⁻¹ᴴ := by
    rw [dual1AhatCompact_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
    simp [(isHermitian_conjInv A hH).eq, hG.eq]
  have hHhat_inv : dual1HhatCompact A G H * (dual1AhatCompact A G H)⁻¹ = A⁻¹ᴴ * H := by
    rw [dual1HhatCompact_def, hAhatH, hAhat.2, show (1 + conjInv A H * G)⁻¹ * A⁻¹ᴴ * H * A⁻¹ *
        ((1 + G * conjInv A H) * A) = (1 + conjInv A H * G)⁻¹ * (1 + conjInv A H * G) *
          conjInv A H * A by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, conjInv_def],
      Matrix.nonsing_inv_mul _ (detU hHG), Matrix.one_mul, conjInv_def]
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (detU hA)]
  have hHG_mid : A⁻¹ᴴ * H * (dual1GhatCompact A G H * X) +
      (dual1AhatCompact A G H)ᴴ * X = A⁻¹ᴴ * X := by
    rw [dual1GhatCompact_def, hAhatH, dual1AhatCompact_def, show A⁻¹ᴴ * H * (A⁻¹ *
        (1 + G * conjInv A H)⁻¹ * G * A⁻¹ᴴ * X) + (1 + conjInv A H * G)⁻¹ * A⁻¹ᴴ * X =
      (1 + conjInv A H * G)⁻¹ * (1 + conjInv A H * G) * (A⁻¹ᴴ * X) by
        rw [Matrix.mul_add, Matrix.mul_one, add_comm, Matrix.add_mul,
          ← Matrix.mul_assoc _ (conjInv A H), ← mul_inv_one_add_comm hGH]
        simp [conjInv_def, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ (detU hHG), Matrix.one_mul]
  have hX_part : X * ((dual1AhatCompact A G H)⁻¹ * (1 - dual1GhatCompact A G H * X)) =
      X * A - X * G * A⁻¹ᴴ * (X - H) := by
    have hfac := congr_arg (· * A)
      (inv_dual1AhatCompact_mul_one_sub_dual1GhatCompact_mul_inv hA hGH X)
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (detU hA), Matrix.mul_one] at hfac
    simp [hfac, Matrix.sub_mul, Matrix.mul_sub, conjInv_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A (detU hA)]
  conv_lhs => rw [dual1Map_def, dareMap_def]; simp only [Matrix.add_mul]
  rw [show ((dual1AhatCompact A G H)ᴴ * (-X) * (1 + dual1GhatCompact A G H * (-X))⁻¹ *
        dual1AhatCompact A G H) * (dual1AhatCompact A G H)⁻¹ * (1 - dual1GhatCompact A G H * X) =
      -(dual1AhatCompact A G H)ᴴ * X by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← sub_eq_add_neg]
      rw [← Matrix.mul_assoc (dual1AhatCompact A G H), Matrix.mul_nonsing_inv _ (detU hAhat.1),
        Matrix.one_mul, Matrix.nonsing_inv_mul _ (detU hGXhat), Matrix.mul_one],
    hHhat_inv, Matrix.mul_sub (A⁻¹ᴴ * H), Matrix.mul_one, Matrix.mul_assoc X, hX_part,
    Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, ← Matrix.conjTranspose_nonsing_inv,
    Matrix.mul_sub A⁻¹ᴴ, ← hHG_mid]; simp only [Matrix.neg_mul]; abel
/-- Universal algebraic identity replacing `\label{dual1}` (`L561–562`). -/
theorem dual1Map_neg_add_universal {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hG : G.IsHermitian) (hH : H.IsHermitian) (hX : X.IsHermitian)
    (hGH : IsUnit (1 + G * conjInv A H)) (hGXhat : IsUnit (1 - dual1GhatCompact A G H * X))
    (hGX : IsUnit (1 + G * X)) :
    (dual1Map A G H (-X) + X) * (dual1AhatCompact A G H)⁻¹ *
          (1 - dual1GhatCompact A G H * X) = X * A - (1 + X * G) * Aᴴ⁻¹ * (X - H) ∧
      (dual1Map A G H (-X) + X) * (dual1AhatCompact A G H)⁻¹ *
          (1 - dual1GhatCompact A G H * X) = (1 + X * G) * Aᴴ⁻¹ * (dareMap A G H X - X) := by
  have h1 := dual1Map_neg_add_eq_sub_conjInv hA hG hH hGH hGXhat; refine ⟨h1, h1.trans ?_⟩
  rw [dareMap_def, show Aᴴ * X * (1 + G * X)⁻¹ * A + H - X =
      Aᴴ * (X * (1 + G * X)⁻¹) * A - (X - H) by simp only [Matrix.mul_assoc]; abel,
    mul_inv_one_add_mul_eq_inv_one_add_mul hG hX hGX]
  conv_rhs => rw [Matrix.mul_sub]
  congr 1; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ⁻¹ Aᴴ, Matrix.nonsing_inv_mul Aᴴ
    (detU (isUnit_conjTranspose_iff.mpr hA)), Matrix.one_mul, ← Matrix.mul_assoc (1 + X * G),
    Matrix.mul_nonsing_inv _ (detU (isUnit_one_add_mul_comm hGX)), Matrix.one_mul]
/-- Counterexample on `Fin 2` showing `\label{dual1}` (`L561–562`) fails off the solution set. -/
theorem dual1_off_solution_counterexample :
    ∃ A B R C X : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit A ∧ R.PosDef ∧ inDareDom B R X ∧ (-X) ∈ dual1Dom A B R (Cᴴ * C) ∧
        conjInv A (dareOp A B R (Cᴴ * C) X - X) ≠
          (dual1Op A B R (Cᴴ * C) (-X) - (-X)) * (1 + dareG B R * conjInv A (Cᴴ * C)) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  have hX : X.IsHermitian := by simp [X, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have h1X := isUnit_and_inv_eq_of_mul_eq_one (M := 1 + X) (N := (3 : ℂ)⁻¹ • 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [X] <;> norm_num)
  have hneg1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-X) = -1 := by dsimp [X]; rw [two_smul]; abel
  refine ⟨1, 1, 1, 0, X, isUnit_one, Matrix.PosDef.one, inDareDom_iff.mpr ⟨hX, by
    simpa [dareG_def] using h1X.1⟩, mem_dual1Dom_iff.mpr ⟨hX.neg, by
    simp [dual1Ghat_def, dareG_def, hneg1, isUnit_one.neg]⟩, fun heq ↦ ?_⟩
  simp only [dareOp_def, dual1Op_def, dareMap_def, dual1Ahat_zero, dual1Hhat_zero, dual1Ghat_def,
    dareG_def, Matrix.conjTranspose_zero, Matrix.mul_zero, conjInv_zero, add_zero, hneg1, h1X.2,
    (isUnit_and_inv_eq_of_mul_eq_one (M := (-1 : Matrix (Fin 2) (Fin 2) ℂ)) (N := -1)
      (by simp)).2, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, inv_one,
    conjInv_one_left, Matrix.mul_neg, neg_neg, sub_neg_eq_add] at heq
  have h00 := congr_fun (congr_fun heq 0) 0; simp [X] at h00; norm_num at h00
private lemma closedLoop_reciprocity_of_mem_dareCompactSolSet {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hGH : IsUnit (1 + G * conjInv A H)) (hX : X ∈ dareCompactSolSet A G H) :
    (dual1AhatCompact A G H)⁻¹ * (1 - dual1GhatCompact A G H * X) = dareClosedLoopCompact A G X ∧
      IsUnit (1 - dual1GhatCompact A G H * X) := by
  obtain ⟨_, hGX, hsol⟩ := mem_dareCompactSolSet_iff.mp hX
  have hfac := congr_arg (· * A)
    (inv_dual1AhatCompact_mul_one_sub_dual1GhatCompact_mul_inv hA hGH X)
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (detU hA), Matrix.mul_one] at hfac
  have hT : (dual1AhatCompact A G H)⁻¹ * (1 - dual1GhatCompact A G H * X) =
      dareClosedLoopCompact A G X := by
    rw [hfac, show conjInv A (X - H) = X * (1 + G * X)⁻¹ by
        rw [show X - H = Aᴴ * (X * (1 + G * X)⁻¹) * A by
          conv_lhs => rw [hsol, dareMap_def, add_sub_cancel_right]
          simp only [Matrix.mul_assoc], conjInv_conjTranspose_mul_mul hA],
      ← Matrix.mul_assoc G X, show 1 - (G * X) * (1 + G * X)⁻¹ = (1 + G * X - G * X) *
        (1 + G * X)⁻¹ by rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ (detU hGX)],
      add_sub_cancel_right, Matrix.one_mul, dareClosedLoopCompact_def]
  exact ⟨hT, (IsUnit.mul_iff.mp (hT ▸ dareClosedLoopCompact_def A G X ▸
    (isUnit_nonsing_inv hGX).mul hA)).2⟩
/-- Compact solution-set bijection (`L564`). -/
theorem mem_dareCompactSolSet_iff_neg_mem_dual1SolSet {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hG : G.IsHermitian) (hH : H.IsHermitian)
    (hGH : IsUnit (1 + G * conjInv A H)) :
    X ∈ dareCompactSolSet A G H ↔
      -X ∈ dareCompactSolSet (dual1AhatCompact A G H) (dual1GhatCompact A G H)
        (dual1HhatCompact A G H) := by
  have hAH := isUnit_conjTranspose_iff.mpr hA; have hAhat := (isUnit_dual1AhatCompact hA hGH).1
  constructor
  · intro hX; obtain ⟨_, hGXhat⟩ := closedLoop_reciprocity_of_mem_dareCompactSolSet hA hGH hX
    obtain ⟨hX_her, hGX, hsol⟩ := mem_dareCompactSolSet_iff.mp hX
    have hU := (dual1Map_neg_add_universal hA hG hH hX_her hGH hGXhat hGX).2
    rw [← hsol, sub_self, Matrix.mul_zero] at hU
    have hzero := congr_arg (· * (1 - dual1GhatCompact A G H * X)⁻¹ * dual1AhatCompact A G H) hU
    simp only [Matrix.zero_mul, Matrix.mul_assoc] at hzero
    rw [← Matrix.mul_assoc (1 - _), Matrix.mul_nonsing_inv _ (detU hGXhat), Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (detU hAhat), Matrix.mul_one, dual1Map_def] at hzero
    exact mem_dareCompactSolSet_iff.mpr ⟨hX_her.neg, by rwa [Matrix.mul_neg, ← sub_eq_add_neg],
      (eq_neg_iff_add_eq_zero.mpr hzero).symm⟩
  · intro hnegX; obtain ⟨hnegX_her, hGXhat', hsol⟩ := mem_dareCompactSolSet_iff.mp hnegX
    have hX_her : X.IsHermitian := by simpa using hnegX_her.neg
    have hGXhat : IsUnit (1 - dual1GhatCompact A G H * X) := by
      simpa only [Matrix.mul_neg, sub_eq_add_neg] using hGXhat'
    have hU1 := dual1Map_neg_add_eq_sub_conjInv hA hG hH hGH hGXhat
    rw [dual1Map_def, ← hsol, neg_add_cancel, Matrix.zero_mul, Matrix.zero_mul] at hU1
    have hX_conj : X = (1 + X * G) * conjInv A (X - H) := by
      conv_lhs =>
        rw [← Matrix.mul_one X, ← Matrix.mul_nonsing_inv A (detU hA), ← Matrix.mul_assoc]
      rw [sub_eq_zero.mp hU1.symm, conjInv_def, ← Matrix.conjTranspose_nonsing_inv]
      simp only [Matrix.mul_assoc]
    have hXG : IsUnit (1 + X * G) := (isUnit_and_inv_eq_of_mul_eq_one
      (N := 1 - conjInv A (X - H) * G) (by rw [Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, ← hX_conj, add_sub_cancel_right])).1
    have hGX := isUnit_one_add_mul_comm hXG
    have hU2 := dual1Map_neg_add_universal hA hG hH hX_her hGH hGXhat hGX
    have hdiff := congr_arg (Aᴴ * (1 + X * G)⁻¹ * ·) (hU1.trans (hU2.1.symm.trans hU2.2))
    simp only [Matrix.mul_zero, Matrix.mul_assoc] at hdiff
    rw [← Matrix.mul_assoc (1 + X * G)⁻¹, Matrix.nonsing_inv_mul _ (detU hXG), Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ, Matrix.mul_nonsing_inv Aᴴ (detU hAH), Matrix.one_mul] at hdiff
    exact mem_dareCompactSolSet_iff.mpr ⟨hX_her, hGX, (sub_eq_zero.mp hdiff.symm).symm⟩
/-- Primal solution-set bijection `X ∈ dareSolSet A B R H ↔ -X ∈ dual1SolSet A B R H`. -/
theorem mem_dareSolSet_iff_neg_mem_dual1SolSet [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X : Matrix n n ℂ}
    (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef) :
    X ∈ dareSolSet A B R H ↔ -X ∈ dual1SolSet A B R H := by
  have hG := posSemidef_dareG B hR.posSemidef
  rw [dareSolSet_eq_dareCompactSolSet A B H hR, dual1SolSet_def]
  exact mem_dareCompactSolSet_iff_neg_mem_dual1SolSet hA hG.isHermitian hH.isHermitian
    (isUnit_one_add_mul_of_posSemidef hG (posSemidef_conjInv A hH))
/-- Closed-loop reciprocity `(2.8)`. -/
theorem dareClosedLoopCompact_mul_dual1ClosedLoop_eq_one {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hGH : IsUnit (1 + G * conjInv A H)) (hX : X ∈ dareCompactSolSet A G H) :
    dareClosedLoopCompact A G X *
        dareClosedLoopCompact (dual1AhatCompact A G H) (dual1GhatCompact A G H) (-X) = 1 ∧
      IsUnit (dareClosedLoopCompact A G X) ∧
      dareClosedLoopCompact (dual1AhatCompact A G H) (dual1GhatCompact A G H) (-X) =
        (dareClosedLoopCompact A G X)⁻¹ := by
  obtain ⟨hT, hGXhat⟩ := closedLoop_reciprocity_of_mem_dareCompactSolSet hA hGH hX
  have hprod : dareClosedLoopCompact A G X *
      dareClosedLoopCompact (dual1AhatCompact A G H) (dual1GhatCompact A G H) (-X) = 1 := by
    rw [← hT, dareClosedLoopCompact_def, Matrix.mul_neg, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - dual1GhatCompact A G H * X),
      Matrix.mul_nonsing_inv _ (detU hGXhat), Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (detU (isUnit_dual1AhatCompact hA hGH).1)]
  have hi := isUnit_and_inv_eq_of_mul_eq_one hprod; exact ⟨hprod, hi.1, hi.2.symm⟩
/-- Spectral equivalence (`L566`). -/
theorem spectrum_dual1ClosedLoop_eq_inv {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hGH : IsUnit (1 + G * conjInv A H)) (hX : X ∈ dareCompactSolSet A G H) :
    spectrum ℂ (dareClosedLoopCompact (dual1AhatCompact A G H) (dual1GhatCompact A G H) (-X)) =
      spectrum ℂ (dareClosedLoopCompact A G X)⁻¹ := by
  rw [(dareClosedLoopCompact_mul_dual1ClosedLoop_eq_one hA hGH hX).2.2]
end Dual1Operator

/-! ### 4. PBH rank decomposition and stabilizability of `(dual1Ahat, dual1Bhat)` -/
section Dual1PBH
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
private lemma fromCols_inv_sub_eq {A : Matrix n n ℂ} (B : Matrix n m ℂ) {μ : ℂ} (hA : IsUnit A)
    (hμ : μ ≠ 0) :
    Matrix.fromCols (A⁻¹ - μ • 1) (A⁻¹ * B) = A⁻¹ * Matrix.fromCols (A - μ⁻¹ • 1) B *
      Matrix.fromBlocks (-μ • (1 : Matrix n n ℂ)) 0 0 (1 : Matrix m m ℂ) := by
  rw [Matrix.mul_assoc, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]; congr 1
  · rw [show (A - μ⁻¹ • 1) * (-μ • 1) = 1 - μ • A by
        rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
          smul_smul, mul_neg, inv_mul_cancel₀ hμ]
        simp only [neg_smul, one_smul]; abel,
      Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.nonsing_inv_mul A (detU hA)]
  · simp
/-- Corrected block factorization (`L907`) for `lam ≠ 0`. -/
theorem fromCols_dual1Ahat_sub_dual1Bhat_eq {A : Matrix n n ℂ} (B : Matrix n m ℂ)
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} {lam : ℂ} (hA : IsUnit A) (hR : R.PosDef)
    (hH : H.PosSemidef) (hlam : lam ≠ 0) :
    Matrix.fromCols (dual1Ahat A B R H - lam • 1) (dual1Bhat A B) =
      A⁻¹ * Matrix.fromCols (A - lam⁻¹ • 1) B *
        Matrix.fromBlocks (-lam • (1 : Matrix n n ℂ)) 0 0 (1 : Matrix m m ℂ) *
        Matrix.fromBlocks (1 : Matrix n n ℂ) 0 (-(dual1Rhat A B R H)⁻¹ * Bᴴ * conjInv A H)
          (1 : Matrix m m ℂ) := by
  rw [← fromCols_inv_sub_eq B hA hlam, Matrix.fromCols_mul_fromBlocks]; congr 1
  · rw [Matrix.mul_one, dual1Ahat_eq_sub_bhat A B hR hH, dual1Bhat_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]; abel
  · simp [dual1Bhat_def]
/-- Counterexample on `Fin 2` to the `L907` bottom-right `0` typo. -/
theorem dual1_pbh_decomp_typo_counterexample :
    ∃ A B R H : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      Matrix.fromCols (dual1Ahat A B R H - (1 : ℂ) • 1) (dual1Bhat A B) ≠
        A⁻¹ * Matrix.fromCols (A - (1 : ℂ)⁻¹ • 1) B *
          Matrix.fromBlocks (-(1 : ℂ) • 1) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0
            (-(dual1Rhat A B R H)⁻¹ * Bᴴ * conjInv A H) (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨1, 1, 1, 0, isUnit_one, Matrix.PosDef.one, Matrix.PosSemidef.zero, fun heq ↦ ?_⟩
  have hcol := congr_fun (congr_fun heq 0) (Sum.inr 0)
  simp [Matrix.fromCols_mul_fromBlocks, dual1Bhat_def] at hcol
/-- **PBH / stabilizability equivalence** (`L909`): `(dual1Ahat A B R H, dual1Bhat A B)` is
complex-stabilizable iff `fromCols (A - lam • 1) B` has full row rank on `0 < ‖lam‖ ≤ 1`. -/
theorem isComplexStabilizable_dual1Ahat_dual1Bhat_iff_pbh {A : Matrix n n ℂ} (B : Matrix n m ℂ)
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef) :
    Matrix.IsComplexStabilizable (dual1Ahat A B R H) (dual1Bhat A B) ↔
      ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
        (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n := by
  rw [dual1Ahat_eq_sub_bhat A B hR hH, Matrix.mul_assoc (dual1Bhat A B),
    Matrix.mul_assoc (dual1Bhat A B), Matrix.isComplexStabilizable_sub_mul_iff, dual1Bhat_def,
    Matrix.isComplexStabilizable_iff_forall_fromCols_rank]
  have hrank : ∀ μ : ℂ, μ ≠ 0 → (Matrix.fromCols (A⁻¹ - μ • 1) (A⁻¹ * B)).rank =
      (Matrix.fromCols (A - μ⁻¹ • 1) B).rank := fun μ hμ ↦ by
    have hblk := detU (isUnit_and_inv_eq_of_mul_eq_one
      (M := Matrix.fromBlocks (-μ • (1 : Matrix n n ℂ)) 0 0 (1 : Matrix m m ℂ))
      (N := Matrix.fromBlocks (-μ⁻¹ • 1) 0 0 1)
      (by rw [Matrix.fromBlocks_multiply]; simp [smul_smul, inv_mul_cancel₀ hμ])).1
    rw [fromCols_inv_sub_eq B hA hμ, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hblk,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (detU (isUnit_nonsing_inv hA))]
  refine ⟨fun h lam hlam hle ↦ ?_, fun h μ hμ ↦ ?_⟩
  · have h1 := h lam⁻¹ (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hlam)).mpr hle)
    rwa [hrank lam⁻¹ (inv_ne_zero hlam), inv_inv] at h1
  · have hμ0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ; norm_num at hμ
    rw [hrank μ hμ0]; exact h μ⁻¹ (inv_ne_zero hμ0)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hμ)
end Dual1PBH

/-! ### 5. Second kind of dual DARE -/
section Dual2
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Second dual DARE operator $\mathcal{D}_2(Y) := A Y (I + H Y)^{-1} A^H + G$. -/
noncomputable def dual2Op (A G H Y : Matrix n n ℂ) : Matrix n n ℂ := dareMap Aᴴ H G Y
theorem dual2Op_def (A G H Y : Matrix n n ℂ) : dual2Op A G H Y = dareMap Aᴴ H G Y := by rfl
/-- Expanded formula for `dual2Op`. -/
theorem dual2Op_apply (A G H Y : Matrix n n ℂ) :
    dual2Op A G H Y = A * Y * (1 + H * Y)⁻¹ * Aᴴ + G := by simp [dual2Op_def, dareMap_def]
@[simp, grind =] theorem dual2Op_zero (A G H : Matrix n n ℂ) : dual2Op A G H 0 = G := by
  simp [dual2Op_def]
/-- Second dual closed-loop matrix $(I + H Y)^{-1} A^{\mathrm{H}}$. -/
noncomputable def dual2ClosedLoop (A H Y : Matrix n n ℂ) : Matrix n n ℂ :=
  dareClosedLoopCompact Aᴴ H Y
theorem dual2ClosedLoop_def (A H Y : Matrix n n ℂ) :
    dual2ClosedLoop A H Y = dareClosedLoopCompact Aᴴ H Y := by rfl
/-- Expanded formula for `dual2ClosedLoop`. -/
theorem dual2ClosedLoop_apply (A H Y : Matrix n n ℂ) :
    dual2ClosedLoop A H Y = (1 + H * Y)⁻¹ * Aᴴ := by
  rw [dual2ClosedLoop_def, dareClosedLoopCompact_def]
@[simp, grind =] theorem dual2ClosedLoop_zero (A H : Matrix n n ℂ) :
    dual2ClosedLoop A H 0 = Aᴴ := by simp [dual2ClosedLoop_def]
/-- Domain $\mathrm{dom}(\mathcal{D}_2) := \{Y \in \mathbb{H}_n : \det(I + H Y) \neq 0\}$. -/
def dual2Dom (H : Matrix n n ℂ) : Set (Matrix n n ℂ) := {Y | Y.IsHermitian ∧ IsUnit (1 + H * Y)}
theorem dual2Dom_def (H : Matrix n n ℂ) :
    dual2Dom H = {Y | Y.IsHermitian ∧ IsUnit (1 + H * Y)} := by rfl
@[simp, grind =] theorem mem_dual2Dom_iff {H Y : Matrix n n ℂ} :
    Y ∈ dual2Dom H ↔ Y.IsHermitian ∧ IsUnit (1 + H * Y) := by rfl
/-- Solution set $\mathcal{D}_=^{(2)}$. -/
noncomputable def dual2SolSet (A G H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  dareCompactSolSet Aᴴ H G
theorem dual2SolSet_def (A G H : Matrix n n ℂ) :
    dual2SolSet A G H = dareCompactSolSet Aᴴ H G := by rfl
@[simp, grind =] theorem mem_dual2SolSet_iff {A G H Y : Matrix n n ℂ} :
    Y ∈ dual2SolSet A G H ↔ Y.IsHermitian ∧ IsUnit (1 + H * Y) ∧ Y = dual2Op A G H Y := by
  rw [dual2SolSet_def, mem_dareCompactSolSet_iff, dual2Op_def]
/-- Supersolution set $\mathcal{D}_\ge^{(2)}$. -/
noncomputable def dual2SuperSet (A G H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  dareCompactSuperSet Aᴴ H G
theorem dual2SuperSet_def (A G H : Matrix n n ℂ) :
    dual2SuperSet A G H = dareCompactSuperSet Aᴴ H G := by rfl
@[simp, grind =] theorem mem_dual2SuperSet_iff {A G H Y : Matrix n n ℂ} :
    Y ∈ dual2SuperSet A G H ↔
      Y.IsHermitian ∧ IsUnit (1 + H * Y) ∧ (Y - dual2Op A G H Y).PosSemidef := by
  rw [dual2SuperSet_def, mem_dareCompactSuperSet_iff, dual2Op_def]
/-- Every solution of the second dual DARE is a supersolution. -/
theorem dual2SolSet_subset_dual2SuperSet (A G H : Matrix n n ℂ) :
    dual2SolSet A G H ⊆ dual2SuperSet A G H := dareCompactSolSet_subset_dareCompactSuperSet Aᴴ H G
private lemma one_add_mul_neg_inv_helper {H X : Matrix n n ℂ} (hXu : IsUnit X)
    (hXH : IsUnit (X - H)) : IsUnit (1 + H * (-X⁻¹)) ∧ X⁻¹ * (1 + H * (-X⁻¹))⁻¹ = (X - H)⁻¹ := by
  have hprod : (1 + H * (-X⁻¹)) * X = X - H := by
    simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul X (detU hXu), sub_eq_add_neg]
  have hHY : IsUnit (1 + H * (-X⁻¹)) := (show 1 + H * (-X⁻¹) = (X - H) * X⁻¹ by
    rw [← hprod, Matrix.mul_assoc, Matrix.mul_nonsing_inv X (detU hXu), Matrix.mul_one]) ▸
      hXH.mul (isUnit_nonsing_inv hXu)
  refine ⟨hHY, (isUnit_and_inv_eq_of_mul_eq_one (M := X - H) (N := X⁻¹ * (1 + H * (-X⁻¹))⁻¹)
    (by rw [← Matrix.mul_assoc, ← hprod]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc X,
      Matrix.mul_nonsing_inv X (detU hXu), Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (detU hHY)])).2.symm⟩
/-- On `dareCompactSolSet A G H` (`IsUnit A`), `IsUnit (X - H) ↔ IsUnit X`. -/
theorem isUnit_sub_iff_isUnit_of_mem_dareCompactSolSet {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hX : X ∈ dareCompactSolSet A G H) : IsUnit (X - H) ↔ IsUnit X := by
  obtain ⟨_, hGX, hsol⟩ := mem_dareCompactSolSet_iff.mp hX
  rw [show X - H = Aᴴ * X * (1 + G * X)⁻¹ * A by
      rw [show X - H = dareMap A G H X - H by rw [← hsol], dareMap_def, add_sub_cancel_right],
    IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff, isUnit_conjTranspose_iff]
  exact ⟨fun ⟨⟨⟨_, h⟩, _⟩, _⟩ ↦ h, fun h ↦ ⟨⟨⟨hA, h⟩, isUnit_nonsing_inv hGX⟩, hA⟩⟩
/-- Counterexample on `Fin 2` to the unqualified `L569–570` claim (`X = 0`, `C = 0`). -/
theorem dual2_sub_H_nonsingular_counterexample :
    ∃ A B R C X : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit A ∧ R.PosDef ∧ X ∈ dareSolSet A B R (Cᴴ * C) ∧ ¬IsUnit (X - Cᴴ * C) := by
  refine ⟨1, 1, 1, 0, 0, isUnit_one, Matrix.PosDef.one, by simp [mem_dareSolSet_iff], ?_⟩
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, sub_zero]
  exact fun h ↦ by simpa using congr_fun (congr_fun (Matrix.mul_nonsing_inv _ (detU h)) 0) 0
/-- Closed-loop product identity `(2.12)`. -/
theorem mul_dareClosedLoopCompact_mul_inv_sub_conjTranspose_eq_one {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hX : X ∈ dareCompactSolSet A G H) (hXu : IsUnit X) :
    IsUnit (X - H) ∧ (X * dareClosedLoopCompact A G X) * ((X - H)⁻¹ * Aᴴ) = 1 := by
  have hXH := (isUnit_sub_iff_isUnit_of_mem_dareCompactSolSet hA hX).mpr hXu
  have hdetAH := detU (isUnit_conjTranspose_iff.mpr hA)
  have hXcl : X * dareClosedLoopCompact A G X = Aᴴ⁻¹ * (X - H) := by
    rw [show X - H = Aᴴ * (X * dareClosedLoopCompact A G X) by
        conv_lhs => rw [(mem_dareCompactSolSet_iff.mp hX).2.2, dareMap_def, add_sub_cancel_right]
        rw [dareClosedLoopCompact_def]; simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Aᴴ hdetAH, Matrix.one_mul]
  exact ⟨hXH, by rw [hXcl, Matrix.mul_assoc, ← Matrix.mul_assoc (X - H),
    Matrix.mul_nonsing_inv _ (detU hXH), Matrix.one_mul, Matrix.nonsing_inv_mul Aᴴ hdetAH]⟩
/-- Dual closed-loop reciprocity `(2.13)`. -/
theorem mul_dareClosedLoopCompact_mul_dual2ClosedLoop_eq_neg_one {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hX : X ∈ dareCompactSolSet A G H) (hXu : IsUnit X) :
    IsUnit (1 + H * (-X⁻¹)) ∧
      (X * dareClosedLoopCompact A G X) * (-X⁻¹ * dual2ClosedLoop A H (-X⁻¹)) = -1 ∧
      (-X⁻¹ * dual2ClosedLoop A H (-X⁻¹)) * (X * dareClosedLoopCompact A G X) = -1 := by
  obtain ⟨hXH, heye⟩ := mul_dareClosedLoopCompact_mul_inv_sub_conjTranspose_eq_one hA hX hXu
  obtain ⟨hHY, hinv⟩ := one_add_mul_neg_inv_helper hXu hXH
  have h1 : (X * dareClosedLoopCompact A G X) * (-X⁻¹ * dual2ClosedLoop A H (-X⁻¹)) = -1 := by
    rw [dual2ClosedLoop_apply, Matrix.neg_mul, ← Matrix.mul_assoc X⁻¹ _ Aᴴ, hinv,
      Matrix.mul_neg, heye]
  have hi := isUnit_and_inv_eq_of_mul_eq_one (show (-(X * dareClosedLoopCompact A G X)) *
    (-X⁻¹ * dual2ClosedLoop A H (-X⁻¹)) = 1 by rw [Matrix.neg_mul, h1, neg_neg])
  exact ⟨hHY, h1, neg_eq_iff_eq_neg.mp (by rw [← hi.2, ← Matrix.mul_neg,
    Matrix.nonsing_inv_mul _ (detU hi.1)])⟩
/-- Difference identity `(2.15a)`. -/
theorem neg_inv_sub_dual2Op_eq {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hXu : IsUnit X) (hGX : IsUnit (1 + G * X)) (hXH : IsUnit (X - H)) :
    IsUnit (1 + H * (-X⁻¹)) ∧ IsUnit (dareMap A G H X - H) ∧
      (-X⁻¹) - dual2Op A G H (-X⁻¹) = A * ((X - H)⁻¹ - (dareMap A G H X - H)⁻¹) * Aᴴ := by
  have hdetAH := detU (isUnit_conjTranspose_iff.mpr hA)
  obtain ⟨hHY, hXH_inv⟩ := one_add_mul_neg_inv_helper hXu hXH
  have hRH := isUnit_and_inv_eq_of_mul_eq_one (M := dareMap A G H X - H)
    (N := A⁻¹ * (1 + G * X) * X⁻¹ * Aᴴ⁻¹) (by
      rw [dareMap_def, add_sub_cancel_right]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A (detU hA), Matrix.one_mul,
        ← Matrix.mul_assoc (1 + G * X)⁻¹, Matrix.nonsing_inv_mul _ (detU hGX), Matrix.one_mul,
        ← Matrix.mul_assoc X X⁻¹, Matrix.mul_nonsing_inv X (detU hXu), Matrix.one_mul,
        Matrix.mul_nonsing_inv Aᴴ hdetAH])
  refine ⟨hHY, hRH.1, ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, ← hXH_inv, dual2Op_apply, hRH.2]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul Aᴴ hdetAH, Matrix.mul_one]
  rw [← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A (detU hA), Matrix.one_mul,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv X (detU hXu),
    Matrix.mul_one]
  simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
/-- Difference identity `(2.15b)`. -/
theorem neg_inv_sub_dareMap_eq {A G H Y : Matrix n n ℂ}
    (hA : IsUnit A) (hYu : IsUnit Y) (hHY : IsUnit (1 + H * Y)) (hYG : IsUnit (Y - G)) :
    IsUnit (1 + G * (-Y⁻¹)) ∧ IsUnit (dual2Op A G H Y - G) ∧
      (-Y⁻¹) - dareMap A G H (-Y⁻¹) = Aᴴ * ((Y - G)⁻¹ - (dual2Op A G H Y - G)⁻¹) * A := by
  simpa only [dual2Op_def, Matrix.conjTranspose_conjTranspose] using
    neg_inv_sub_dual2Op_eq (isUnit_conjTranspose_iff.mpr hA) hYu hHY hYG
/-- Forward nonsingular solution transfer from `dareCompactSolSet` to `dual2SolSet`. -/
theorem neg_inv_mem_dual2SolSet_of_mem_dareCompactSolSet {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hX : X ∈ dareCompactSolSet A G H) (hXu : IsUnit X) :
    (-X⁻¹) ∈ dual2SolSet A G H := by
  obtain ⟨hX_her, hGX, hsol⟩ := mem_dareCompactSolSet_iff.mp hX
  obtain ⟨hHY, _, hdiff⟩ := neg_inv_sub_dual2Op_eq hA hXu hGX
    ((isUnit_sub_iff_isUnit_of_mem_dareCompactSolSet hA hX).mpr hXu)
  rw [← hsol, sub_self, Matrix.mul_zero, Matrix.zero_mul] at hdiff
  exact mem_dual2SolSet_iff.mpr ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_nonsing_inv, hX_her.eq], hHY, sub_eq_zero.mp hdiff⟩
/-- Backward nonsingular solution transfer from `dual2SolSet` to `dareCompactSolSet`. -/
theorem neg_inv_mem_dareCompactSolSet_of_mem_dual2SolSet {A G H Y : Matrix n n ℂ}
    (hA : IsUnit A) (hY : Y ∈ dual2SolSet A G H) (hYu : IsUnit Y) :
    (-Y⁻¹) ∈ dareCompactSolSet A G H := by
  rw [dual2SolSet_def] at hY
  simpa only [dual2SolSet_def, Matrix.conjTranspose_conjTranspose] using
    neg_inv_mem_dual2SolSet_of_mem_dareCompactSolSet (isUnit_conjTranspose_iff.mpr hA) hY hYu
/-- Nonsingular solution bijection (`L593`) under $Y = -X^{-1}$. -/
theorem isUnit_and_mem_dareCompactSolSet_iff_dual2SolSet {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) :
    (IsUnit X ∧ X ∈ dareCompactSolSet A G H) ↔ (IsUnit (-X⁻¹) ∧ (-X⁻¹) ∈ dual2SolSet A G H) := by
  refine ⟨fun ⟨hXu, hX⟩ ↦ ⟨isUnit_neg_inv_iff.mpr hXu,
    neg_inv_mem_dual2SolSet_of_mem_dareCompactSolSet hA hX hXu⟩, fun ⟨hYu, hY⟩ ↦ ?_⟩
  have hXu := isUnit_neg_inv_iff.mp hYu
  have hinv : -(-X⁻¹)⁻¹ = X := neg_eq_iff_eq_neg.mpr (isUnit_and_inv_eq_of_mul_eq_one
    (M := -X⁻¹) (N := -X) (by rw [neg_mul_neg, Matrix.nonsing_inv_mul X (detU hXu)])).2
  exact ⟨hXu, hinv ▸ neg_inv_mem_dareCompactSolSet_of_mem_dual2SolSet hA hY hYu⟩
/-- Spectral equivalence `(2.16)`. -/
theorem spectrum_dual2ClosedLoop_neg_inv_eq {A G H X : Matrix n n ℂ}
    (hA : IsUnit A) (hX : X ∈ dareCompactSolSet A G H) (hXu : IsUnit X) :
    IsUnit ((1 + G * X)⁻¹ * A) ∧
      (1 + H * (-X⁻¹))⁻¹ * Aᴴ = X * ((1 + G * X)⁻¹ * A)⁻¹ * X⁻¹ ∧
      spectrum ℂ ((1 + H * (-X⁻¹))⁻¹ * Aᴴ) = spectrum ℂ ((1 + G * X)⁻¹ * A)⁻¹ := by
  obtain ⟨_, h1, _⟩ := mul_dareClosedLoopCompact_mul_dual2ClosedLoop_eq_neg_one hA hX hXu
  let TX := (1 + G * X)⁻¹ * A; let T2 := (1 + H * (-X⁻¹))⁻¹ * Aᴴ
  have hconj := isUnit_and_inv_eq_of_mul_eq_one (M := X * TX * X⁻¹) (N := T2) (by
    rw [← neg_neg (1 : Matrix n n ℂ), ← show (X * TX) * (-X⁻¹ * T2) = -1 by
      simpa only [dareClosedLoopCompact_def, dual2ClosedLoop_apply] using h1]
    simp [Matrix.mul_assoc])
  have hTX : IsUnit TX := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hconj.1).1).2
  have hT2 : T2 = X * TX⁻¹ * X⁻¹ := hconj.2.symm.trans (isUnit_and_inv_eq_of_mul_eq_one
    (M := X * TX * X⁻¹) (N := X * TX⁻¹ * X⁻¹) (by simp only [Matrix.mul_assoc]; rw [←
      Matrix.mul_assoc X⁻¹ X, Matrix.nonsing_inv_mul X (detU hXu), Matrix.one_mul, ←
      Matrix.mul_assoc TX TX⁻¹, Matrix.mul_nonsing_inv TX (detU hTX), Matrix.one_mul,
      Matrix.mul_nonsing_inv X (detU hXu)])).2
  refine ⟨hTX, hT2, ?_⟩
  change spectrum ℂ T2 = spectrum ℂ TX⁻¹; rw [hT2]; ext lam
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, show lam • (1 : Matrix n n ℂ) -
      X * TX⁻¹ * X⁻¹ = X * (lam • 1 - TX⁻¹) * X⁻¹ by simp [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_nonsing_inv X (detU hXu)], IsUnit.mul_iff, and_iff_left
    (isUnit_nonsing_inv hXu), and_iff_right hXu]
end Dual2

end Papers.arxiv_2111_08923
