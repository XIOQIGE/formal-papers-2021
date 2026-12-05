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

public import Papers.arxiv_2111_08923.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Discrete-Time Algebraic Riccati Operators, Woodbury Equivalences, and Cone Invariance

Primal and compact discrete-time algebraic Riccati operators, Sherman–Morrison–Woodbury
equivalences between formulations `(1.1a)` and `(1.1b)`,
closed-loop gain and transition matrices, solution and supersolution sets, standard fixed-point
iteration, and positive-semidefinite cone preservation from Section 1 and
Section 2.1 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_08923.dareFeedbackMat`, `Papers.arxiv_2111_08923.dareCostMat`,
  `Papers.arxiv_2111_08923.dareG`, `Papers.arxiv_2111_08923.inDareDom`,
  `Papers.arxiv_2111_08923.dareOpA`, `Papers.arxiv_2111_08923.dareGain`,
  `Papers.arxiv_2111_08923.dareClosedLoop`, `Papers.arxiv_2111_08923.dareQuadK`,
  `Papers.arxiv_2111_08923.darePairK`, `Papers.arxiv_2111_08923.dareClosedCost`,
  `Papers.arxiv_2111_08923.dareAuxU`, `Papers.arxiv_2111_08923.steinDiffSolSet`.
- `Papers.arxiv_2111_08923.dareMap`, `Papers.arxiv_2111_08923.dareClosedLoopCompact`,
  `Papers.arxiv_2111_08923.dareCompactSolSet`, `Papers.arxiv_2111_08923.dareCompactSuperSet`,
  `Papers.arxiv_2111_08923.dareFPI`, `Papers.arxiv_2111_08923.dareOp`,
  `Papers.arxiv_2111_08923.dareSolSet`, `Papers.arxiv_2111_08923.dareSuperSet`,
  `Papers.arxiv_2111_08923.dareOp_eq_dareOpA`,
  `Papers.arxiv_2111_08923.isUnit_one_add_mul_of_posSemidef`,
  `Papers.arxiv_2111_08923.posSemidef_dareMap`, `Papers.arxiv_2111_08923.posSemidef_dareOp`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{dare}`, `\label{dare-b}` (`L53–86`): primal and compact DARE operators,
  $\mathrm{dom}(\mathcal{R})$, $\mathcal{R}_=$, $\mathcal{R}_\ge$, $F_X$, and $T_X$.
- `\label{S1}` (`L307`): Stein difference solution set $\mathcal{S}_=$.
- `\label{fpi-psd}` (`L612`): standard fixed-point iteration $X_{k+1} = \mathcal{R}(X_k)$.

## Formalization notes

None in this module; see `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix ComplexOrder

namespace Papers.arxiv_2111_08923

/-! ### 1. Matrix invertibility and positive-definiteness helpers -/

section DareHelpers

/-- Right-inverse characterization of square complex matrix invertibility and inverse formula. -/
theorem isUnit_and_inv_eq_of_mul_eq_one {k : Type*} [Fintype k] [DecidableEq k]
    {M N : Matrix k k ℂ} (h : M * N = 1) : IsUnit M ∧ M⁻¹ = N := by
  have hdet : IsUnit M.det := Matrix.isUnit_det_of_right_inverse h
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hdet, ?_⟩
  calc M⁻¹ = M⁻¹ * (M * N) := by rw [h, Matrix.mul_one]
    _ = (M⁻¹ * M) * N := (Matrix.mul_assoc M⁻¹ M N).symm
    _ = N := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]

/-- If `R > 0` and `X ≥ 0`, then `R + Bᴴ * X * B` is positive definite. -/
theorem posDef_add_conj_of_posSemidef {n m : Type*} [Fintype n] {R : Matrix m m ℂ}
    (hR : R.PosDef) (B : Matrix n m ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (R + Bᴴ * X * B).PosDef :=
  hR.add_posSemidef (hX.conjTranspose_mul_mul_same B)

end DareHelpers

/-! ### 2. Feedback matrices, stage costs, and control Gramians -/

section DareFeedbackCost

variable {n m : Type*} [Fintype m]

/-- State-feedback closed-loop matrix $A_F := A - B F$ (`\label{lem2p1}`(i)). -/
def dareFeedbackMat (A : Matrix n n ℂ) (B : Matrix n m ℂ) (F : Matrix m n ℂ) : Matrix n n ℂ :=
  A - B * F

/-- Definitional unfolding of `dareFeedbackMat`. -/
theorem dareFeedbackMat_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (F : Matrix m n ℂ) :
    dareFeedbackMat A B F = A - B * F := by rfl

/-- At `F = 0`, `dareFeedbackMat A B 0 = A`. -/
@[simp, grind =]
theorem dareFeedbackMat_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    dareFeedbackMat A B 0 = A := by simp [dareFeedbackMat_def]

/-- State-feedback stage cost matrix $H_F := H + F^{\mathrm{H}} R F$ (`\label{lem2p1}`(i)). -/
def dareCostMat (H : Matrix n n ℂ) (R : Matrix m m ℂ) (F : Matrix m n ℂ) : Matrix n n ℂ :=
  H + Fᴴ * R * F

/-- Definitional unfolding of `dareCostMat`. -/
theorem dareCostMat_def (H : Matrix n n ℂ) (R : Matrix m m ℂ) (F : Matrix m n ℂ) :
    dareCostMat H R F = H + Fᴴ * R * F := by rfl

/-- At `F = 0`, `dareCostMat H R 0 = H`. -/
@[simp, grind =]
theorem dareCostMat_zero (H : Matrix n n ℂ) (R : Matrix m m ℂ) :
    dareCostMat H R (0 : Matrix m n ℂ) = H := by simp [dareCostMat_def]

/-- `dareCostMat H R F` is positive semidefinite when `H ≥ 0` and `R ≥ 0`. -/
theorem posSemidef_dareCostMat {H : Matrix n n ℂ} {R : Matrix m m ℂ} (hH : H.PosSemidef)
    (hR : R.PosSemidef) (F : Matrix m n ℂ) : (dareCostMat H R F).PosSemidef :=
  hH.add (hR.conjTranspose_mul_mul_same F)

end DareFeedbackCost

section DareGram

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- Control Gramian matrix $G := B R^{-1} B^{\mathrm{H}}$ associated with $(B, R)$. -/
noncomputable def dareG (B : Matrix n m ℂ) (R : Matrix m m ℂ) : Matrix n n ℂ := B * R⁻¹ * Bᴴ

/-- Definitional unfolding of `dareG`. -/
theorem dareG_def (B : Matrix n m ℂ) (R : Matrix m m ℂ) : dareG B R = B * R⁻¹ * Bᴴ := by rfl

/-- When `R = 1`, `dareG B 1 = B * Bᴴ`. -/
@[simp, grind =]
theorem dareG_one_right (B : Matrix n m ℂ) : dareG B (1 : Matrix m m ℂ) = B * Bᴴ := by
  simp [dareG_def]

/-- When `B = 0`, `dareG 0 R = 0`. -/
@[simp, grind =]
theorem dareG_zero_left (R : Matrix m m ℂ) : dareG (0 : Matrix n m ℂ) R = 0 := by
  simp [dareG_def]

/-- `dareG B R` is Hermitian whenever `R` is Hermitian. -/
theorem isHermitian_dareG (B : Matrix n m ℂ) {R : Matrix m m ℂ} (hR : R.IsHermitian) :
    (dareG B R).IsHermitian := by
  simpa only [dareG_def, Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul Bᴴ hR.inv

/-- `dareG B R` is positive semidefinite whenever `R` is positive semidefinite. -/
theorem posSemidef_dareG (B : Matrix n m ℂ) {R : Matrix m m ℂ} (hR : R.PosSemidef) :
    (dareG B R).PosSemidef := by
  simpa only [dareG_def, Matrix.conjTranspose_conjTranspose] using
    hR.inv.conjTranspose_mul_mul_same Bᴴ

end DareGram

/-! ### 3. Domain, feedback gain, closed-loop operator, and quadratic discrepancy -/

section DareDomAndGain

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Domain predicate $\mathrm{dom}(\mathcal{R}) := \{X \in \mathbb{H}_n :
\det(R + B^{\mathrm{H}} X B) \neq 0\}$. -/
def inDareDom (B : Matrix n m ℂ) (R : Matrix m m ℂ) (X : Matrix n n ℂ) : Prop :=
  X.IsHermitian ∧ IsUnit (R + Bᴴ * X * B)

/-- Definitional unfolding of `inDareDom`. -/
theorem inDareDom_def (B : Matrix n m ℂ) (R : Matrix m m ℂ) (X : Matrix n n ℂ) :
    inDareDom B R X = (X.IsHermitian ∧ IsUnit (R + Bᴴ * X * B)) := by rfl

/-- Simplification characterization of `inDareDom`. -/
@[simp, grind =]
theorem inDareDom_iff {B : Matrix n m ℂ} {R : Matrix m m ℂ} {X : Matrix n n ℂ} :
    inDareDom B R X ↔ X.IsHermitian ∧ IsUnit (R + Bᴴ * X * B) := by rfl

/-- Every positive semidefinite `X` belongs to `inDareDom B R` when `R > 0`. -/
theorem inDareDom_of_posSemidef {R : Matrix m m ℂ} (hR : R.PosDef) (B : Matrix n m ℂ)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : inDareDom B R X :=
  ⟨hX.isHermitian, (posDef_add_conj_of_posSemidef hR B hX).isUnit⟩

/-- When `R > 0`, `0 ∈ inDareDom B R`. -/
theorem inDareDom_zero {R : Matrix m m ℂ} (hR : R.PosDef) (B : Matrix n m ℂ) :
    inDareDom B R (0 : Matrix n n ℂ) :=
  inDareDom_of_posSemidef hR B Matrix.PosSemidef.zero

/-- Nonsingularity equivalence `IsUnit (R + Bᴴ * X * B) ↔ IsUnit (1 + R⁻¹ * Bᴴ * X * B)`. -/
theorem isUnit_add_conj_iff_isUnit_one_add_inv_mul {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {X : Matrix n n ℂ} (hR : IsUnit R) :
    IsUnit (R + Bᴴ * X * B) ↔ IsUnit (1 + R⁻¹ * Bᴴ * X * B) := by
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hprod : R * (1 + R⁻¹ * Bᴴ * X * B) = R + Bᴴ * X * B := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    calc R * (R⁻¹ * Bᴴ * X * B) = (R * R⁻¹) * Bᴴ * X * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * X * B := by rw [hR_inv, Matrix.one_mul]
  rw [← hprod, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

/-- Standard feedback-form DARE right-hand side. -/
noncomputable def dareOpA (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) : Matrix n n ℂ :=
  Aᴴ * X * A - Aᴴ * X * B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X * A + H

/-- Definitional unfolding of `dareOpA`. -/
theorem dareOpA_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) :
    dareOpA A B R H X = Aᴴ * X * A - Aᴴ * X * B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X * A + H := by rfl

/-- At `X = 0`, `dareOpA A B R H 0 = H`. -/
@[simp, grind =]
theorem dareOpA_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dareOpA A B R H 0 = H := by simp [dareOpA_def]

/-- Optimal state-feedback gain matrix $F_X := (R + B^{\mathrm{H}} X B)^{-1} B^{\mathrm{H}} X A$. -/
noncomputable def dareGain (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : Matrix m n ℂ :=
  (R + Bᴴ * X * B)⁻¹ * Bᴴ * X * A

/-- Definitional unfolding of `dareGain`. -/
theorem dareGain_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : dareGain A B R X = (R + Bᴴ * X * B)⁻¹ * Bᴴ * X * A := by rfl

/-- At `X = 0`, `dareGain A B R 0 = 0`. -/
@[simp, grind =]
theorem dareGain_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ) :
    dareGain A B R 0 = 0 := by simp [dareGain_def]

/-- Closed-loop state transition matrix $T_X := A - B F_X$. -/
noncomputable def dareClosedLoop (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  A - B * dareGain A B R X

/-- Definitional unfolding of `dareClosedLoop`. -/
theorem dareClosedLoop_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : dareClosedLoop A B R X = A - B * dareGain A B R X := by rfl

/-- At `X = 0`, `dareClosedLoop A B R 0 = A`. -/
@[simp, grind =]
theorem dareClosedLoop_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ) :
    dareClosedLoop A B R 0 = A := by simp [dareClosedLoop_def]

/-- `dareFeedbackMat A B (dareGain A B R X) = dareClosedLoop A B R X`. -/
@[simp, grind =]
theorem dareFeedbackMat_dareGain (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (X : Matrix n n ℂ) :
    dareFeedbackMat A B (dareGain A B R X) = dareClosedLoop A B R X := by
  rw [dareFeedbackMat_def, dareClosedLoop_def]

/-- Quadratic feedback discrepancy
$K_F(X) := (F - F_X)^{\mathrm{H}} (R + B^{\mathrm{H}} X B) (F - F_X)$ (`\label{lem2p1}`(i)). -/
noncomputable def dareQuadK (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (F : Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (F - dareGain A B R X)ᴴ * (R + Bᴴ * X * B) * (F - dareGain A B R X)

/-- Definitional unfolding of `dareQuadK`. -/
theorem dareQuadK_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (F : Matrix m n ℂ) (X : Matrix n n ℂ) :
    dareQuadK A B R F X =
      (F - dareGain A B R X)ᴴ * (R + Bᴴ * X * B) * (F - dareGain A B R X) := by rfl

/-- At `F = dareGain A B R X`, `dareQuadK A B R (dareGain A B R X) X = 0`. -/
@[simp, grind =]
theorem dareQuadK_dareGain_self (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : dareQuadK A B R (dareGain A B R X) X = 0 := by simp [dareQuadK_def]

/-- Pairwise quadratic discrepancy $K(\widehat{X}, X) := K_{F_{\widehat{X}}}(X)$
(`\label{lem2p1}`(ii)). -/
noncomputable def darePairK (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat X : Matrix n n ℂ) : Matrix n n ℂ :=
  dareQuadK A B R (dareGain A B R Xhat) X

/-- Definitional unfolding of `darePairK`. -/
theorem darePairK_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat X : Matrix n n ℂ) :
    darePairK A B R Xhat X = dareQuadK A B R (dareGain A B R Xhat) X := by rfl

/-- `darePairK A B R X X = 0`. -/
@[simp, grind =]
theorem darePairK_self (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (X : Matrix n n ℂ) : darePairK A B R X X = 0 := by simp [darePairK_def]

/-- At `X = 0`, $K(\widehat{X}, 0) = F_{\widehat{X}}^{\mathrm{H}} R F_{\widehat{X}}$. -/
@[simp, grind =]
theorem darePairK_zero_right (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat : Matrix n n ℂ) :
    darePairK A B R Xhat 0 = (dareGain A B R Xhat)ᴴ * R * dareGain A B R Xhat := by
  simp [darePairK_def, dareQuadK_def]

/-- `darePairK A B R Xhat X` is Hermitian whenever `R` and `X` are Hermitian. -/
theorem isHermitian_darePairK (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    (Xhat : Matrix n n ℂ) {X : Matrix n n ℂ} (hR : R.IsHermitian) (hX : X.IsHermitian) :
    (darePairK A B R Xhat X).IsHermitian := by
  rw [darePairK_def, dareQuadK_def]
  exact Matrix.isHermitian_conjTranspose_mul_mul _
    (hR.add (Matrix.isHermitian_conjTranspose_mul_mul B hX))

/-- `darePairK A B R Xhat X` is positive semidefinite whenever `(R + Bᴴ * X * B).PosSemidef`. -/
theorem posSemidef_dareQuadK (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    (F : Matrix m n ℂ) {X : Matrix n n ℂ} (hRX : (R + Bᴴ * X * B).PosSemidef) :
    (dareQuadK A B R F X).PosSemidef := by
  rw [dareQuadK_def]
  exact hRX.conjTranspose_mul_mul_same _

/-- `darePairK A B R Xhat X` is positive semidefinite whenever `(R + Bᴴ * X * B).PosSemidef`. -/
theorem posSemidef_darePairK (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    (Xhat : Matrix n n ℂ) {X : Matrix n n ℂ} (hRX : (R + Bᴴ * X * B).PosSemidef) :
    (darePairK A B R Xhat X).PosSemidef :=
  posSemidef_dareQuadK A B (dareGain A B R Xhat) hRX

/-- Closed-loop stage cost $H_{\widehat{X}} := H + F_{\widehat{X}}^{\mathrm{H}} R F_{\widehat{X}}$.
-/
noncomputable def dareClosedCost (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Xhat : Matrix n n ℂ) : Matrix n n ℂ :=
  dareCostMat H R (dareGain A B R Xhat)

/-- Definitional unfolding of `dareClosedCost`. -/
theorem dareClosedCost_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Xhat : Matrix n n ℂ) :
    dareClosedCost A B R H Xhat = H + (dareGain A B R Xhat)ᴴ * R * dareGain A B R Xhat :=
  dareCostMat_def H R (dareGain A B R Xhat)

/-- `dareClosedCost A B R H Xhat = H + darePairK A B R Xhat 0`. -/
theorem dareClosedCost_eq_add_darePairK_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (H Xhat : Matrix n n ℂ) :
    dareClosedCost A B R H Xhat = H + darePairK A B R Xhat 0 := by
  rw [dareClosedCost_def, darePairK_zero_right]

/-- `dareClosedCost A B R H Xhat` is positive semidefinite when `H ≥ 0` and `R ≥ 0`. -/
theorem posSemidef_dareClosedCost (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (Xhat : Matrix n n ℂ) (hH : H.PosSemidef) (hR : R.PosSemidef) :
    (dareClosedCost A B R H Xhat).PosSemidef :=
  posSemidef_dareCostMat hH hR (dareGain A B R Xhat)

/-- Auxiliary closed-loop product $U_{\widehat{X}} := \widehat{X} T_{\widehat{X}}$
(`\label{lem2p1}`(iii)). -/
noncomputable def dareAuxU (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat : Matrix n n ℂ) : Matrix n n ℂ :=
  Xhat * dareClosedLoop A B R Xhat

/-- Definitional unfolding of `dareAuxU`. -/
theorem dareAuxU_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat : Matrix n n ℂ) : dareAuxU A B R Xhat = Xhat * dareClosedLoop A B R Xhat := by rfl

/-- At `Xhat = 0`, `dareAuxU A B R 0 = 0`. -/
@[simp, grind =]
theorem dareAuxU_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ) :
    dareAuxU A B R 0 = 0 := by simp [dareAuxU_def]

/-- Stein difference solution set
$\mathcal{S}_= := \{Y \in \mathbb{H}_n : \mathcal{S}_{T_{\widehat{X}}}(Y) = K(\widehat{X}, X)\}$. -/
def steinDiffSolSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat X : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {Y : Matrix n n ℂ |
    Y.IsHermitian ∧ Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Y =
      darePairK A B R Xhat X}

/-- Definitional unfolding of `steinDiffSolSet`. -/
theorem steinDiffSolSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (Xhat X : Matrix n n ℂ) :
    steinDiffSolSet A B R Xhat X =
      {Y : Matrix n n ℂ |
        Y.IsHermitian ∧ Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Y =
          darePairK A B R Xhat X} := by rfl

/-- Membership characterization for `steinDiffSolSet`. -/
@[simp, grind =]
theorem mem_steinDiffSolSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {Xhat X Y : Matrix n n ℂ} :
    Y ∈ steinDiffSolSet A B R Xhat X ↔
      Y.IsHermitian ∧
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Y = darePairK A B R Xhat X := by
  rfl

end DareDomAndGain

/-! ### 4. Compact DARE operator, FPI, Woodbury equivalences, and PSD invariance -/

section DareCompact

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compact DARE operator $\mathcal{R}_{A,G,H}(X) := A^{\mathrm{H}} X (I + G X)^{-1} A + H$. -/
noncomputable def dareMap (A G H X : Matrix n n ℂ) : Matrix n n ℂ :=
  Aᴴ * X * (1 + G * X)⁻¹ * A + H

/-- Definitional unfolding of `dareMap`. -/
theorem dareMap_def (A G H X : Matrix n n ℂ) :
    dareMap A G H X = Aᴴ * X * (1 + G * X)⁻¹ * A + H := by rfl

/-- At `X = 0`, `dareMap A G H 0 = H`. -/
@[simp, grind =]
theorem dareMap_zero (A G H : Matrix n n ℂ) : dareMap A G H 0 = H := by simp [dareMap_def]

/-- Compact closed-loop state transition matrix $(I + G X)^{-1} A$. -/
noncomputable def dareClosedLoopCompact (A G X : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + G * X)⁻¹ * A

/-- Definitional unfolding of `dareClosedLoopCompact`. -/
theorem dareClosedLoopCompact_def (A G X : Matrix n n ℂ) :
    dareClosedLoopCompact A G X = (1 + G * X)⁻¹ * A := by rfl

/-- At `X = 0`, `dareClosedLoopCompact A G 0 = A`. -/
@[simp, grind =]
theorem dareClosedLoopCompact_zero (A G : Matrix n n ℂ) :
    dareClosedLoopCompact A G 0 = A := by simp [dareClosedLoopCompact_def]

/-- Commutation `X * (1 + G * X)⁻¹ = (1 + X * G)⁻¹ * X` when `IsUnit (1 + G * X)` and
`G, X` are Hermitian. -/
theorem mul_inv_one_add_mul_eq_inv_one_add_mul {G X : Matrix n n ℂ}
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hGX : IsUnit (1 + G * X)) :
    X * (1 + G * X)⁻¹ = (1 + X * G)⁻¹ * X := by
  let M : Matrix n n ℂ := 1 + G * X
  have hM_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hGX)
  have hMh_eq : Mᴴ = 1 + X * G := by
    dsimp [M]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hX.eq, hG.eq]
  have hMh_unit : IsUnit Mᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det Mᴴ, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hGX).star
  have hMh_inv : (Mᴴ)⁻¹ * Mᴴ = 1 :=
    Matrix.nonsing_inv_mul Mᴴ ((Matrix.isUnit_iff_isUnit_det Mᴴ).mp hMh_unit)
  have hcomm : Mᴴ * (X * M⁻¹) = X := by
    calc Mᴴ * (X * M⁻¹) = (1 + X * G) * X * M⁻¹ := by rw [hMh_eq, Matrix.mul_assoc]
      _ = X * M * M⁻¹ := by
          dsimp [M]
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = X := by rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  calc X * M⁻¹ = (Mᴴ)⁻¹ * (Mᴴ * (X * M⁻¹)) := by
          rw [← Matrix.mul_assoc, hMh_inv, Matrix.one_mul]
    _ = (1 + X * G)⁻¹ * X := by rw [hcomm, ← hMh_eq]

/-- Hermiticity of `X * (1 + G * X)⁻¹` when `G, X` are Hermitian and `IsUnit (1 + G * X)`. -/
theorem isHermitian_mul_inv_one_add_mul {G X : Matrix n n ℂ} (hG : G.IsHermitian)
    (hX : X.IsHermitian) (hGX : IsUnit (1 + G * X)) :
    (X * (1 + G * X)⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.eq, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hX.eq, hG.eq]
  exact (mul_inv_one_add_mul_eq_inv_one_add_mul hG hX hGX).symm

/-- `dareMap A G H X` is Hermitian whenever `G, H, X` are Hermitian and `IsUnit (1 + G * X)`. -/
theorem isHermitian_dareMap (A : Matrix n n ℂ) {G H X : Matrix n n ℂ}
    (hG : G.IsHermitian) (hH : H.IsHermitian) (hX : X.IsHermitian)
    (hGX : IsUnit (1 + G * X)) : (dareMap A G H X).IsHermitian := by
  rw [dareMap_def, Matrix.mul_assoc Aᴴ X]
  exact (Matrix.isHermitian_conjTranspose_mul_mul A
    (isHermitian_mul_inv_one_add_mul hG hX hGX)).add hH

/-- Compact closed-loop quadratic factorization of `dareMap A G H X - H`. -/
theorem dareMap_sub_eq_closedLoopCompact_quad (A : Matrix n n ℂ) {G : Matrix n n ℂ}
    (H : Matrix n n ℂ) {X : Matrix n n ℂ} (hG : G.IsHermitian) (hX : X.IsHermitian)
    (hGX : IsUnit (1 + G * X)) :
    dareMap A G H X - H =
      (dareClosedLoopCompact A G X)ᴴ * (X + X * G * X) * dareClosedLoopCompact A G X := by
  let M : Matrix n n ℂ := 1 + G * X
  have hM_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hGX)
  have hher := isHermitian_mul_inv_one_add_mul hG hX hGX
  have hmid : (M⁻¹)ᴴ * (X + X * G * X) * M⁻¹ = X * M⁻¹ := by
    have hfactor : X + X * G * X = X * M := by
      dsimp [M]; rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    calc (M⁻¹)ᴴ * (X + X * G * X) * M⁻¹
        = (M⁻¹)ᴴ * (X * (M * M⁻¹)) := by rw [hfactor]; simp only [Matrix.mul_assoc]
      _ = (X * M⁻¹)ᴴ := by rw [hM_inv, Matrix.mul_one, Matrix.conjTranspose_mul, hX.eq]
      _ = X * M⁻¹ := hher.eq
  rw [dareMap_def, add_sub_cancel_right, dareClosedLoopCompact_def, Matrix.conjTranspose_mul]
  change Aᴴ * X * M⁻¹ * A = (Aᴴ * (M⁻¹)ᴴ) * (X + X * G * X) * (M⁻¹ * A)
  calc Aᴴ * X * M⁻¹ * A = Aᴴ * ((M⁻¹)ᴴ * (X + X * G * X) * M⁻¹) * A := by
          rw [hmid, Matrix.mul_assoc Aᴴ X M⁻¹]
    _ = (Aᴴ * (M⁻¹)ᴴ) * (X + X * G * X) * (M⁻¹ * A) := by simp only [Matrix.mul_assoc]

/-- Compact DARE solution set. -/
def dareCompactSolSet (A G H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X | X.IsHermitian ∧ IsUnit (1 + G * X) ∧ X = dareMap A G H X}

/-- Definitional unfolding of `dareCompactSolSet`. -/
theorem dareCompactSolSet_def (A G H : Matrix n n ℂ) :
    dareCompactSolSet A G H =
      {X | X.IsHermitian ∧ IsUnit (1 + G * X) ∧ X = dareMap A G H X} := by rfl

/-- Membership characterization for `dareCompactSolSet`. -/
@[simp, grind =]
theorem mem_dareCompactSolSet_iff {A G H X : Matrix n n ℂ} :
    X ∈ dareCompactSolSet A G H ↔ X.IsHermitian ∧ IsUnit (1 + G * X) ∧ X = dareMap A G H X := by
  rfl

/-- Compact DARE supersolution set. -/
def dareCompactSuperSet (A G H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X | X.IsHermitian ∧ IsUnit (1 + G * X) ∧ (X - dareMap A G H X).PosSemidef}

/-- Definitional unfolding of `dareCompactSuperSet`. -/
theorem dareCompactSuperSet_def (A G H : Matrix n n ℂ) :
    dareCompactSuperSet A G H =
      {X | X.IsHermitian ∧ IsUnit (1 + G * X) ∧ (X - dareMap A G H X).PosSemidef} := by rfl

/-- Membership characterization for `dareCompactSuperSet`. -/
@[simp, grind =]
theorem mem_dareCompactSuperSet_iff {A G H X : Matrix n n ℂ} :
    X ∈ dareCompactSuperSet A G H ↔
      X.IsHermitian ∧ IsUnit (1 + G * X) ∧ (X - dareMap A G H X).PosSemidef := by rfl

/-- Every compact DARE solution belongs to `dareCompactSuperSet`. -/
theorem dareCompactSolSet_subset_dareCompactSuperSet (A G H : Matrix n n ℂ) :
    dareCompactSolSet A G H ⊆ dareCompactSuperSet A G H := by
  rintro X ⟨hher, hunit, hsol⟩
  exact ⟨hher, hunit, by rw [← hsol, sub_self]; exact Matrix.PosSemidef.zero⟩

/-- Standard fixed-point iteration (FPI) $X_{k+1} = \mathcal{R}_{A,G,H}(X_k)$.
-/
noncomputable def dareFPI (A G H X₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ :=
  fun k ↦ (dareMap A G H)^[k] X₀

/-- Definitional unfolding of `dareFPI`. -/
theorem dareFPI_def (A G H X₀ : Matrix n n ℂ) :
    dareFPI A G H X₀ = fun k ↦ (dareMap A G H)^[k] X₀ := by rfl

/-- Pointwise iterate formula `dareFPI A G H X₀ k = (dareMap A G H)^[k] X₀`. -/
theorem dareFPI_apply (A G H X₀ : Matrix n n ℂ) (k : ℕ) :
    dareFPI A G H X₀ k = (dareMap A G H)^[k] X₀ := by rfl

/-- Initial iterate `dareFPI A G H X₀ 0 = X₀`. -/
@[simp, grind =]
theorem dareFPI_zero (A G H X₀ : Matrix n n ℂ) : dareFPI A G H X₀ 0 = X₀ := by rfl

/-- One-step recursion `dareFPI A G H X₀ (k + 1) = dareMap A G H (dareFPI A G H X₀ k)`. -/
@[simp, grind =]
theorem dareFPI_succ (A G H X₀ : Matrix n n ℂ) (k : ℕ) :
    dareFPI A G H X₀ (k + 1) = dareMap A G H (dareFPI A G H X₀ k) :=
  Function.iterate_succ_apply' (dareMap A G H) k X₀

end DareCompact

section DareFull

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Primal DARE operator $\mathcal{R}(X) := A^{\mathrm{H}} X (I + G X)^{-1} A + H$ with
$G = B R^{-1} B^{\mathrm{H}}$. -/
noncomputable def dareOp (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) : Matrix n n ℂ :=
  dareMap A (dareG B R) H X

/-- Definitional unfolding of `dareOp`. -/
theorem dareOp_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) : dareOp A B R H X = dareMap A (dareG B R) H X := by rfl

/-- At `X = 0`, `dareOp A B R H 0 = H`. -/
@[simp, grind =]
theorem dareOp_zero (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : dareOp A B R H 0 = H := by simp [dareOp_def]

/-- Sherman–Morrison–Woodbury invertibility and inverse formula for `1 + dareG B R * X`. -/
theorem isUnit_and_inv_one_add_dareG_mul {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {X : Matrix n n ℂ} (hR : IsUnit R) (hS : IsUnit (R + Bᴴ * X * B)) :
    IsUnit (1 + dareG B R * X) ∧
      (1 + dareG B R * X)⁻¹ = 1 - B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X := by
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  have hR_inv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hstep1 : (1 + dareG B R * X) * B = B * R⁻¹ * S := by
    rw [dareG_def, Matrix.add_mul, Matrix.one_mul]
    have hXB : B * R⁻¹ * Bᴴ * X * B = B * R⁻¹ * (S - R) := by
      dsimp [S]; simp only [Matrix.mul_assoc, add_sub_cancel_left]
    rw [hXB, Matrix.mul_sub, Matrix.mul_assoc B R⁻¹ R, hR_inv, Matrix.mul_one, add_sub_cancel]
  refine isUnit_and_inv_eq_of_mul_eq_one ?_
  rw [Matrix.mul_sub, Matrix.mul_one]
  have hstep2 : (1 + dareG B R * X) * (B * S⁻¹ * Bᴴ * X) = dareG B R * X := by
    calc (1 + dareG B R * X) * (B * S⁻¹ * Bᴴ * X)
        = ((1 + dareG B R * X) * B) * S⁻¹ * Bᴴ * X := by simp only [Matrix.mul_assoc]
      _ = B * R⁻¹ * (S * S⁻¹) * Bᴴ * X := by rw [hstep1]; simp only [Matrix.mul_assoc]
      _ = dareG B R * X := by rw [hS_inv, Matrix.mul_one, dareG_def]
  change (1 + dareG B R * X) - (1 + dareG B R * X) * (B * S⁻¹ * Bᴴ * X) = 1
  rw [hstep2, add_sub_cancel_right]

/-- Sherman–Morrison–Woodbury invertibility equivalence: when `IsUnit R`,
`IsUnit (R + Bᴴ * X * B) ↔ IsUnit (1 + dareG B R * X)`. -/
theorem isUnit_add_conj_iff_isUnit_one_add_dareG_mul {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {X : Matrix n n ℂ} (hR : IsUnit R) :
    IsUnit (R + Bᴴ * X * B) ↔ IsUnit (1 + dareG B R * X) := by
  refine ⟨fun hS ↦ (isUnit_and_inv_one_add_dareG_mul hR hS).1, fun hGX ↦ ?_⟩
  let G : Matrix n n ℂ := dareG B R
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hGX_inv : (1 + G * X) * (1 + G * X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + G * X) ((Matrix.isUnit_iff_isUnit_det (1 + G * X)).mp hGX)
  have hstep1 : (R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * X) = Bᴴ * X * (1 + G * X) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
    have hleft : R * (R⁻¹ * Bᴴ * X) = Bᴴ * X := by
      calc R * (R⁻¹ * Bᴴ * X) = (R * R⁻¹) * Bᴴ * X := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * X := by rw [hR_inv, Matrix.one_mul]
    rw [hleft]
    congr 1
    dsimp [G]; rw [dareG_def]; simp only [Matrix.mul_assoc]
  refine (isUnit_and_inv_eq_of_mul_eq_one
    (N := R⁻¹ - R⁻¹ * Bᴴ * X * (1 + G * X)⁻¹ * B * R⁻¹) ?_).1
  rw [Matrix.mul_sub, Matrix.add_mul, hR_inv]
  have hstep2 :
      (R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * X * (1 + G * X)⁻¹ * B * R⁻¹) = Bᴴ * X * B * R⁻¹ := by
    calc (R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * X * (1 + G * X)⁻¹ * B * R⁻¹)
        = ((R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * X)) * (1 + G * X)⁻¹ * B * R⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Bᴴ * X * ((1 + G * X) * (1 + G * X)⁻¹) * B * R⁻¹ := by
            rw [hstep1]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * X * B * R⁻¹ := by rw [hGX_inv, Matrix.mul_one]
  rw [hstep2, add_sub_cancel_right]

/-- Woodbury inverse formula `(1 + dareG B R * X)⁻¹ = 1 - B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X`. -/
theorem inv_one_add_dareG_mul {B : Matrix n m ℂ} {R : Matrix m m ℂ} {X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) :
    (1 + dareG B R * X)⁻¹ = 1 - B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X :=
  (isUnit_and_inv_one_add_dareG_mul hR.isUnit hX.2).2

/-- Woodbury resolvent identity for `X * (1 + dareG B R * X)⁻¹`. -/
theorem mul_inv_one_add_dareG_mul {B : Matrix n m ℂ} {R : Matrix m m ℂ} {X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) :
    X * (1 + dareG B R * X)⁻¹ = X - X * B * (R + Bᴴ * X * B)⁻¹ * Bᴴ * X := by
  rw [inv_one_add_dareG_mul hR hX, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Compact closed-loop equivalence $T_X = (I + G X)^{-1} A$. -/
theorem dareClosedLoop_eq_inv_one_add_dareG_mul (A : Matrix n n ℂ) {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {X : Matrix n n ℂ} (hR : R.PosDef) (hX : inDareDom B R X) :
    dareClosedLoop A B R X = (1 + dareG B R * X)⁻¹ * A := by
  rw [inv_one_add_dareG_mul hR hX, Matrix.sub_mul, Matrix.one_mul, dareClosedLoop_def,
    dareGain_def]
  simp only [Matrix.mul_assoc]

/-- Equivalence of `dareClosedLoop` and `dareClosedLoopCompact A (dareG B R) X`. -/
theorem dareClosedLoop_eq_dareClosedLoopCompact (A : Matrix n n ℂ) {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {X : Matrix n n ℂ} (hR : R.PosDef) (hX : inDareDom B R X) :
    dareClosedLoop A B R X = dareClosedLoopCompact A (dareG B R) X :=
  dareClosedLoop_eq_inv_one_add_dareG_mul A hR hX

/-- Equivalence of DARE formulations `(1.1b)` (`dareOp`) and `(1.1a)` (`dareOpA`). -/
theorem dareOp_eq_dareOpA (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {X : Matrix n n ℂ} (hR : R.PosDef) (hX : inDareDom B R X) :
    dareOp A B R H X = dareOpA A B R H X := by
  rw [dareOp_def, dareMap_def, Matrix.mul_assoc Aᴴ X, mul_inv_one_add_dareG_mul hR hX,
    Matrix.mul_sub, Matrix.sub_mul, dareOpA_def]
  simp only [Matrix.mul_assoc]

/-- `dareOp A B R H X` is Hermitian whenever `R > 0`, `H` is Hermitian, and `inDareDom B R X`. -/
theorem isHermitian_dareOp (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X : Matrix n n ℂ} (hR : R.PosDef) (hH : H.IsHermitian) (hX : inDareDom B R X) :
    (dareOp A B R H X).IsHermitian :=
  isHermitian_dareMap A (isHermitian_dareG B hR.isHermitian) hH hX.1
    ((isUnit_add_conj_iff_isUnit_one_add_dareG_mul hR.isUnit).mp hX.2)

/-- Primal closed-loop quadratic factorization of `dareOp A B R H X - H`. -/
theorem dareOp_sub_eq_closedLoop_quad (A : Matrix n n ℂ) {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} (H : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) :
    dareOp A B R H X - H =
      (dareClosedLoop A B R X)ᴴ * (X + X * dareG B R * X) * dareClosedLoop A B R X := by
  rw [dareOp_def, dareClosedLoop_eq_dareClosedLoopCompact A hR hX]
  exact dareMap_sub_eq_closedLoopCompact_quad A H (isHermitian_dareG B hR.isHermitian) hX.1
    ((isUnit_add_conj_iff_isUnit_one_add_dareG_mul hR.isUnit).mp hX.2)

/-- Primal DARE solution set $\mathcal{R}_= := \{X \in \mathrm{dom}(\mathcal{R}) :
X = \mathcal{R}(X)\}$. -/
def dareSolSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X | inDareDom B R X ∧ X = dareOp A B R H X}

/-- Definitional unfolding of `dareSolSet`. -/
theorem dareSolSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) :
    dareSolSet A B R H = {X | inDareDom B R X ∧ X = dareOp A B R H X} := by rfl

/-- Membership characterization for `dareSolSet`. -/
@[simp, grind =]
theorem mem_dareSolSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X : Matrix n n ℂ} :
    X ∈ dareSolSet A B R H ↔ inDareDom B R X ∧ X = dareOp A B R H X := by rfl

/-- Primal DARE supersolution set $\mathcal{R}_\ge := \{X \in \mathrm{dom}(\mathcal{R}) :
X \ge \mathcal{R}(X)\}$. -/
def dareSuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X | inDareDom B R X ∧ (X - dareOp A B R H X).PosSemidef}

/-- Definitional unfolding of `dareSuperSet`. -/
theorem dareSuperSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H : Matrix n n ℂ) :
    dareSuperSet A B R H = {X | inDareDom B R X ∧ (X - dareOp A B R H X).PosSemidef} := by rfl

/-- Membership characterization for `dareSuperSet`. -/
@[simp, grind =]
theorem mem_dareSuperSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X : Matrix n n ℂ} :
    X ∈ dareSuperSet A B R H ↔ inDareDom B R X ∧ (X - dareOp A B R H X).PosSemidef := by rfl

/-- Every DARE solution in `dareSolSet` belongs to `dareSuperSet`. -/
theorem dareSolSet_subset_dareSuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (H : Matrix n n ℂ) :
    dareSolSet A B R H ⊆ dareSuperSet A B R H := by
  rintro X ⟨hdom, hsol⟩
  exact ⟨hdom, by rw [← hsol, sub_self]; exact Matrix.PosSemidef.zero⟩

/-- When `R > 0`, `dareSolSet A B R H = dareCompactSolSet A (dareG B R) H`. -/
@[simp, grind =]
theorem dareSolSet_eq_dareCompactSolSet (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {R : Matrix m m ℂ} (H : Matrix n n ℂ) (hR : R.PosDef) :
    dareSolSet A B R H = dareCompactSolSet A (dareG B R) H := by
  ext X
  simp only [mem_dareSolSet_iff, mem_dareCompactSolSet_iff, inDareDom_iff, dareOp_def,
    isUnit_add_conj_iff_isUnit_one_add_dareG_mul hR.isUnit, and_assoc]

/-- When `R > 0`, `dareSuperSet A B R H = dareCompactSuperSet A (dareG B R) H`. -/
@[simp, grind =]
theorem dareSuperSet_eq_dareCompactSuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {R : Matrix m m ℂ} (H : Matrix n n ℂ) (hR : R.PosDef) :
    dareSuperSet A B R H = dareCompactSuperSet A (dareG B R) H := by
  ext X
  simp only [mem_dareSuperSet_iff, mem_dareCompactSuperSet_iff, inDareDom_iff, dareOp_def,
    isUnit_add_conj_iff_isUnit_one_add_dareG_mul hR.isUnit, and_assoc]

end DareFull

section DareCompactPosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Whenever `G ≥ 0` and `X ≥ 0`, `1 + G * X` is nonsingular (`IsUnit`). -/
theorem isUnit_one_add_mul_of_posSemidef {G X : Matrix n n ℂ} (hG : G.PosSemidef)
    (hX : X.PosSemidef) : IsUnit (1 + G * X) := by
  obtain ⟨L, hGL⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  have hG_eq : G = dareG Lᴴ (1 : Matrix n n ℂ) := by
    rw [dareG_one_right, Matrix.conjTranspose_conjTranspose, hGL]
  rw [hG_eq, ← isUnit_add_conj_iff_isUnit_one_add_dareG_mul Matrix.PosDef.one.isUnit]
  exact (posDef_add_conj_of_posSemidef Matrix.PosDef.one Lᴴ hX).isUnit

/-- Whenever `G ≥ 0` and `X ≥ 0`, `X * (1 + G * X)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_inv_one_add_mul {G X : Matrix n n ℂ} (hG : G.PosSemidef)
    (hX : X.PosSemidef) : (X * (1 + G * X)⁻¹).PosSemidef := by
  have hGX : IsUnit (1 + G * X) := isUnit_one_add_mul_of_posSemidef hG hX
  have hquad := dareMap_sub_eq_closedLoopCompact_quad (1 : Matrix n n ℂ) (0 : Matrix n n ℂ)
    hG.isHermitian hX.isHermitian hGX
  simp only [dareMap_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, add_zero,
    sub_zero, dareClosedLoopCompact_def] at hquad
  rw [hquad]
  have hXGX : X * G * X = Xᴴ * G * X := by rw [hX.isHermitian.eq]
  exact (hX.add (hXGX ▸ hG.conjTranspose_mul_mul_same X)).conjTranspose_mul_mul_same (1 + G * X)⁻¹

/-- Whenever `G ≥ 0` and `X ≥ 0`, `(dareMap A G H X - H)` is positive semidefinite. -/
theorem posSemidef_dareMap_sub (A : Matrix n n ℂ) {G : Matrix n n ℂ} (H : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hG : G.PosSemidef) (hX : X.PosSemidef) :
    (dareMap A G H X - H).PosSemidef := by
  rw [dareMap_def, add_sub_cancel_right, Matrix.mul_assoc Aᴴ X]
  exact (posSemidef_mul_inv_one_add_mul hG hX).conjTranspose_mul_mul_same A

/-- Whenever `G ≥ 0`, `H ≥ 0`, and `X ≥ 0`, `dareMap A G H X` is positive semidefinite. -/
theorem posSemidef_dareMap (A : Matrix n n ℂ) {G H X : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosSemidef) :
    (dareMap A G H X).PosSemidef :=
  sub_add_cancel (dareMap A G H X) H ▸ (posSemidef_dareMap_sub A H hG hX).add hH

/-- Whenever `R > 0`, `H ≥ 0`, and `X ≥ 0`, `dareOp A B R H X` is positive semidefinite. -/
theorem posSemidef_dareOp {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) {R : Matrix m m ℂ} {H X : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) (hX : X.PosSemidef) :
    (dareOp A B R H X).PosSemidef :=
  posSemidef_dareMap A (posSemidef_dareG B hR.posSemidef) hH hX

/-- Every iterate `dareFPI A G H X₀ k` is positive semidefinite when `G, H, X₀ ≥ 0`. -/
theorem posSemidef_dareFPI (A : Matrix n n ℂ) {G H X₀ : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX₀ : X₀.PosSemidef) :
    ∀ k : ℕ, (dareFPI A G H X₀ k).PosSemidef
  | 0 => hX₀
  | k + 1 => by
      rw [dareFPI_succ]
      exact posSemidef_dareMap A hG hH (posSemidef_dareFPI A hG hH hX₀ k)

end DareCompactPosSemidef

end Papers.arxiv_2111_08923
