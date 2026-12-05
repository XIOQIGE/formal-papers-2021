module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions and Foundational Algebraic APIs for Complex DARE and Stability

Defines the discrete-time algebraic Riccati equation (DARE) operator `dareOp`, closed-loop
matrix `closedLoop`, solution/subsolution/supersolution sets `dareSuperSet`, `dareSubSet`,
`steinSuperSet`, `steinSubSet`, stability and extremality predicates `isStabilizing`,
`isAlmostStabilizing`, `isMaximalSol`, `isMinimalSol`, Stein operator `steinOp`, Jordan index
`jordanIndex`, asymptotic/Lyapunov stability predicates `isDiscreteAsympStable`,
`isDiscreteLyapStable`, and R-linear / R-superlinear convergence predicates
`IsRLinearConvergent`, `IsRSuperlinearConvergent`, together with PSD Woodbury invertibility
(`one_add_mul_posSemidef_isUnit`) and norm-equivalence invariance of `limsup` root convergence.

## Main declarations

* `Papers.arxiv_2110_11706.dareOp`, `Papers.arxiv_2110_11706.closedLoop`,
  `Papers.arxiv_2110_11706.isStabilizing`, `Papers.arxiv_2110_11706.isAlmostStabilizing`,
  `Papers.arxiv_2110_11706.isMaximalSol`, `Papers.arxiv_2110_11706.isMinimalSol`,
  `Papers.arxiv_2110_11706.dareSuperSet`, `Papers.arxiv_2110_11706.dareSubSet`,
  `Papers.arxiv_2110_11706.steinSuperSet`, `Papers.arxiv_2110_11706.steinSubSet`.
* `Papers.arxiv_2110_11706.steinOp`, `Papers.arxiv_2110_11706.jordanIndex`,
  `Papers.arxiv_2110_11706.isDiscreteAsympStable`,
  `Papers.arxiv_2110_11706.isDiscreteLyapStable`.
* `Papers.arxiv_2110_11706.inducedMatrixNorm`,
  `Papers.arxiv_2110_11706.IsRLinearConvergent`,
  `Papers.arxiv_2110_11706.IsRSuperlinearConvergent`,
  `Papers.arxiv_2110_11706.isRLinearConvergent_iff_l2`,
  `Papers.arxiv_2110_11706.isRSuperlinearConvergent_iff_l2`.
* `Papers.arxiv_2110_11706.one_add_mul_posSemidef_isUnit`,
  `Papers.arxiv_2110_11706.posSemidef_dareOp`,
  `Papers.arxiv_2110_11706.isHermitian_dareOp`,
  `Papers.arxiv_2110_11706.sub_dareOp_eq_steinOp`,
  `Papers.arxiv_2110_11706.sub_dareOp_eq_steinOp_closedLoop`.

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706`,
2021-10-22):
* Introduction (`\label{eq:NMEP}`, lines 115–182): `dareOp`, `closedLoop`, `isStabilizing`,
  `isAlmostStabilizing`, `isMaximalSol`, `isMinimalSol`.
* Section 2 (`\label{def:cov}`, lines 256–274): `inducedMatrixNorm`, `IsRLinearConvergent`,
  `IsRSuperlinearConvergent`, plus norm-equivalence invariance lemmas.
* Section 2 (`\label{SME}`, lines 469–485): `steinOp`, `jordanIndex`,
  `isDiscreteAsympStable`, `isDiscreteLyapStable`.
* Section 3 (`\label{lem-sayed}`, lines 567–589): `dareSuperSet`, `dareSubSet`, `steinSuperSet`,
  `steinSubSet`, and Woodbury identity `sub_dareOp_eq_steinOp`.

## Formalization notes

None in the definitions collected in this module.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Complex PSD / Matrix Inversion Helpers -/

section MatrixInversion

variable {n : ℕ}

/-- If `G` and `X` are positive semidefinite complex matrices, then `1 + G * X` is invertible. -/
theorem one_add_mul_posSemidef_isUnit {G X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hX : X.PosSemidef) : IsUnit (1 + G * X) := by
  have hunit : IsUnit (1 + CFC.sqrt G * X * CFC.sqrt G) := by
    have hsqrt : (CFC.sqrt G).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
    have hmid : (CFC.sqrt G * X * CFC.sqrt G).PosSemidef := by
      have heq : CFC.sqrt G * X * CFC.sqrt G = (CFC.sqrt G)ᴴ * X * CFC.sqrt G := by
        rw [hsqrt.eq]
      rw [heq]
      exact hX.conjTranspose_mul_mul_same (CFC.sqrt G)
    exact (PosDef.one.add_posSemidef hmid).isUnit
  have h1 : IsUnit (1 + CFC.sqrt G * (X * CFC.sqrt G)) := by
    simpa [Matrix.mul_assoc] using hunit
  have h2 := (Matrix.isUnit_one_add_mul_iff (CFC.sqrt G) (X * CFC.sqrt G)).mp h1
  have h3 : 1 + X * G = 1 + X * (CFC.sqrt G * CFC.sqrt G) := by
    rw [CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have h2' : IsUnit (1 + X * (CFC.sqrt G * CFC.sqrt G)) := by
    simpa only [Matrix.mul_assoc] using h2
  rw [← h3] at h2'
  exact (Matrix.isUnit_one_add_mul_iff G X).mpr h2'

/-- Push-through identity `X * (1 + G * X)⁻¹ = (1 + X * G)⁻¹ * X` whenever `1 + G * X` is a unit. -/
theorem mul_one_add_mul_inv_eq {G X : Matrix (Fin n) (Fin n) ℂ}
    (h : IsUnit (1 + G * X)) : X * (1 + G * X)⁻¹ = (1 + X * G)⁻¹ * X :=
  (Matrix.one_add_mul_inv_mul_eq ((Matrix.isUnit_one_add_mul_iff G X).mp h)).symm

/-- When `1 + G * X` is invertible, `X * (1 + G * X)⁻¹ = X - X * G * (1 + X * G)⁻¹ * X`. -/
theorem mul_one_add_mul_inv_eq_sub {G X : Matrix (Fin n) (Fin n) ℂ}
    (h : IsUnit (1 + G * X)) :
    X * (1 + G * X)⁻¹ = X - X * G * (1 + X * G)⁻¹ * X := by
  have hU : IsUnit (1 + X * G) := (Matrix.isUnit_one_add_mul_iff G X).mp h
  have hmul : (1 + X * G) * (1 + X * G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hinv_mul : (1 + X * G)⁻¹ * (1 + X * G) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hcomm : (1 + X * G)⁻¹ * (X * G) = (X * G) * (1 + X * G)⁻¹ := by
    have heq : (1 + X * G)⁻¹ * (X * G) = 1 - (1 + X * G)⁻¹ := by
      calc (1 + X * G)⁻¹ * (X * G)
          = (1 + X * G)⁻¹ * ((1 + X * G) - 1) := by congr 1; abel
        _ = (1 + X * G)⁻¹ * (1 + X * G) - (1 + X * G)⁻¹ * 1 := Matrix.mul_sub _ _ _
        _ = 1 - (1 + X * G)⁻¹ := by rw [hinv_mul, Matrix.mul_one]
    have heq' : (X * G) * (1 + X * G)⁻¹ = 1 - (1 + X * G)⁻¹ := by
      calc (X * G) * (1 + X * G)⁻¹
          = ((1 + X * G) - 1) * (1 + X * G)⁻¹ := by congr 1; abel
        _ = (1 + X * G) * (1 + X * G)⁻¹ - 1 * (1 + X * G)⁻¹ := Matrix.sub_mul _ _ _
        _ = 1 - (1 + X * G)⁻¹ := by rw [hmul, Matrix.one_mul]
    rw [heq, heq']
  rw [mul_one_add_mul_inv_eq h]
  calc (1 + X * G)⁻¹ * X
      = (1 - (1 + X * G)⁻¹ * (X * G)) * X := by
        congr 1
        calc (1 + X * G)⁻¹ = (1 + X * G)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (1 + X * G)⁻¹ * ((1 + X * G) - X * G) := by congr 1; abel
          _ = (1 + X * G)⁻¹ * (1 + X * G) - (1 + X * G)⁻¹ * (X * G) := Matrix.mul_sub _ _ _
          _ = 1 - (1 + X * G)⁻¹ * (X * G) := by rw [hinv_mul]
    _ = X - (1 + X * G)⁻¹ * (X * G) * X := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = X - X * G * (1 + X * G)⁻¹ * X := by rw [hcomm]

/-- If `G` and `X` are Hermitian and `1 + G * X` is invertible, then `X * (1 + G * X)⁻¹` is
Hermitian. -/
theorem isHermitian_mul_one_add_mul_inv {G X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hU : IsUnit (1 + G * X)) :
    (X * (1 + G * X)⁻¹).IsHermitian := by
  have h1 : (1 + G * X)ᴴ = 1 + X * G := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, hX.eq, hG.eq]
  rw [Matrix.IsHermitian, conjTranspose_mul, hX.eq, Matrix.conjTranspose_nonsing_inv, h1,
    mul_one_add_mul_inv_eq hU]

/-- Difference of `X ↦ X * (1 + G * X)⁻¹` factors as
`(1 + X * G)⁻¹ * (X - Y) * (1 + G * Y)⁻¹`. -/
theorem mul_one_add_mul_inv_sub_eq {G X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsUnit (1 + G * X)) (hY : IsUnit (1 + G * Y)) :
    X * (1 + G * X)⁻¹ - Y * (1 + G * Y)⁻¹ =
      (1 + X * G)⁻¹ * (X - Y) * (1 + G * Y)⁻¹ := by
  have hXU : IsUnit (1 + X * G) := (Matrix.isUnit_one_add_mul_iff G X).mp hX
  have hXinv : (1 + X * G)⁻¹ * (1 + X * G) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hXU)
  have hYinv : (1 + G * Y) * (1 + G * Y)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY)
  rw [mul_one_add_mul_inv_eq hX]
  calc (1 + X * G)⁻¹ * X - Y * (1 + G * Y)⁻¹
      = (1 + X * G)⁻¹ * (X * (1 + G * Y)) * (1 + G * Y)⁻¹ -
          (1 + X * G)⁻¹ * ((1 + X * G) * Y) * (1 + G * Y)⁻¹ := by
        congr 1
        · rw [Matrix.mul_assoc, Matrix.mul_assoc, hYinv, Matrix.mul_one]
        · rw [← Matrix.mul_assoc (1 + X * G)⁻¹ (1 + X * G) Y, hXinv, Matrix.one_mul]
    _ = (1 + X * G)⁻¹ * (X * (1 + G * Y) - (1 + X * G) * Y) * (1 + G * Y)⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (1 + X * G)⁻¹ * (X - Y) * (1 + G * Y)⁻¹ := by
        congr 2
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        abel

/-- If `G ≥ 0` and `X ≥ 0`, then `X * (1 + G * X)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_one_add_mul_inv {G X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hX : X.PosSemidef) : (X * (1 + G * X)⁻¹).PosSemidef := by
  have hU : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX
  have hX1 : X = (1 + X * G)⁻¹ * X * (1 + G * X) := by
    rw [← mul_one_add_mul_inv_eq hU, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.mul_one]
  have hXG1 : (1 + X * G)⁻¹ = ((1 + G * X)⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one,
      conjTranspose_mul, hX.isHermitian.eq, hG.isHermitian.eq]
  have hid : X * (1 + G * X)⁻¹ = ((1 + G * X)⁻¹)ᴴ * (X + X * G * X) * (1 + G * X)⁻¹ := by
    calc X * (1 + G * X)⁻¹
        = (1 + X * G)⁻¹ * X * (1 + G * X) * (1 + G * X)⁻¹ := by rw [← hX1]
      _ = (1 + X * G)⁻¹ * X * (1 + G * X)⁻¹ + (1 + X * G)⁻¹ * (X * G * X) * (1 + G * X)⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((1 + G * X)⁻¹)ᴴ * (X + X * G * X) * (1 + G * X)⁻¹ := by
          rw [hXG1]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hid]
  have hXGX : (X * G * X).PosSemidef := by
    have heq : X * G * X = Xᴴ * G * X := by rw [hX.isHermitian.eq]
    rw [heq]; exact hG.conjTranspose_mul_mul_same X
  exact (hX.add hXGX).conjTranspose_mul_mul_same (1 + G * X)⁻¹

end MatrixInversion

/-! ### 2. DARE Operator, Closed-Loop Matrix, Solutions, and Sub/Supersolution Sets -/

section DareDefinitions

variable {n : ℕ}

/-- The discrete-time algebraic Riccati equation (DARE) operator
`R_d(X) = H + Aᴴ * X * (1 + G * X)⁻¹ * A`. -/
noncomputable def dareOp (A G H X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  H + Aᴴ * X * (1 + G * X)⁻¹ * A

/-- Definitional formula for `dareOp`. -/
theorem dareOp_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    dareOp A G H X = H + Aᴴ * X * (1 + G * X)⁻¹ * A := by rfl

/-- Entrywise evaluation of `dareOp`. -/
@[simp, grind =]
lemma dareOp_apply (A G H X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    dareOp A G H X i j = (H + Aᴴ * X * (1 + G * X)⁻¹ * A) i j := by rfl

/-- The closed-loop matrix `T_X = (1 + G * X)⁻¹ * A`. -/
noncomputable def closedLoop (A G X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 + G * X)⁻¹ * A

/-- Definitional formula for `closedLoop`. -/
theorem closedLoop_def (A G X : Matrix (Fin n) (Fin n) ℂ) :
    closedLoop A G X = (1 + G * X)⁻¹ * A := by rfl

/-- Entrywise evaluation of `closedLoop`. -/
@[simp, grind =]
lemma closedLoop_apply (A G X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    closedLoop A G X i j = ((1 + G * X)⁻¹ * A) i j := by rfl

/-- The Stein matrix operator `S_A(X) = X - Aᴴ * X * A`. -/
def steinOp (A X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X - Aᴴ * X * A

/-- Definitional formula for `steinOp`. -/
theorem steinOp_def (A X : Matrix (Fin n) (Fin n) ℂ) :
    steinOp A X = X - Aᴴ * X * A := by rfl

/-- Entrywise evaluation of `steinOp`. -/
@[simp, grind =]
lemma steinOp_apply (A X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    steinOp A X i j = (X - Aᴴ * X * A) i j := by rfl

/-- `steinOp` preserves Hermitian matrices. -/
theorem isHermitian_steinOp (A : Matrix (Fin n) (Fin n) ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : (steinOp A X).IsHermitian := by
  rw [steinOp_def]
  refine hX.sub ?_
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq,
    Matrix.mul_assoc]

/-- The set `ℝ_≥ = {X : X.PosSemidef ∧ X ≥ dareOp A G H X}` of PSD DARE supersolutions. -/
noncomputable def dareSuperSet (A G H : Matrix (Fin n) (Fin n) ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X.PosSemidef ∧ dareOp A G H X ≤ X}

/-- Definitional expansion of `dareSuperSet`. -/
theorem dareSuperSet_def (A G H : Matrix (Fin n) (Fin n) ℂ) :
    dareSuperSet A G H = {X | X.PosSemidef ∧ dareOp A G H X ≤ X} := by rfl

@[simp, grind =]
lemma mem_dareSuperSet_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ dareSuperSet A G H ↔ X.PosSemidef ∧ dareOp A G H X ≤ X := by rfl

/-- The set `ℝ_≤ = {X : X.PosSemidef ∧ X ≤ dareOp A G H X}` of PSD DARE subsolutions. -/
noncomputable def dareSubSet (A G H : Matrix (Fin n) (Fin n) ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X.PosSemidef ∧ X ≤ dareOp A G H X}

/-- Definitional expansion of `dareSubSet`. -/
theorem dareSubSet_def (A G H : Matrix (Fin n) (Fin n) ℂ) :
    dareSubSet A G H = {X | X.PosSemidef ∧ X ≤ dareOp A G H X} := by rfl

@[simp, grind =]
lemma mem_dareSubSet_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ dareSubSet A G H ↔ X.PosSemidef ∧ X ≤ dareOp A G H X := by rfl

/-- The set `𝕊_≥ = {X : X.PosSemidef ∧ H ≤ steinOp A X}` of PSD Stein supersolutions. -/
def steinSuperSet (A H : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X.PosSemidef ∧ H ≤ steinOp A X}

/-- Definitional expansion of `steinSuperSet`. -/
theorem steinSuperSet_def (A H : Matrix (Fin n) (Fin n) ℂ) :
    steinSuperSet A H = {X | X.PosSemidef ∧ H ≤ steinOp A X} := by rfl

@[simp, grind =]
lemma mem_steinSuperSet_iff {A H X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ steinSuperSet A H ↔ X.PosSemidef ∧ H ≤ steinOp A X := by rfl

/-- The set `𝕊_≤ = {X : X.PosSemidef ∧ steinOp A X ≤ H}` of PSD Stein subsolutions. -/
def steinSubSet (A H : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X.PosSemidef ∧ steinOp A X ≤ H}

/-- Definitional expansion of `steinSubSet`. -/
theorem steinSubSet_def (A H : Matrix (Fin n) (Fin n) ℂ) :
    steinSubSet A H = {X | X.PosSemidef ∧ steinOp A X ≤ H} := by rfl

@[simp, grind =]
lemma mem_steinSubSet_iff {A H X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ steinSubSet A H ↔ X.PosSemidef ∧ steinOp A X ≤ H := by rfl

/-- `dareOp A G H X` is Hermitian when `G, H, X` are Hermitian and `1 + G * X` is invertible. -/
theorem isHermitian_dareOp {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (hH : H.IsHermitian) (hX : X.IsHermitian) (hU : IsUnit (1 + G * X)) :
    (dareOp A G H X).IsHermitian := by
  rw [dareOp_def]
  refine hH.add ?_
  have hmid := isHermitian_mul_one_add_mul_inv hG hX hU
  rw [Matrix.IsHermitian, Matrix.mul_assoc Aᴴ X _, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hmid.eq]
  simp only [Matrix.mul_assoc]

/-- `dareOp A G H X` is positive semidefinite when `G, H, X` are positive semidefinite. -/
theorem posSemidef_dareOp {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosSemidef) :
    (dareOp A G H X).PosSemidef := by
  rw [dareOp_def]
  have hmid := posSemidef_mul_one_add_mul_inv hG hX
  rw [Matrix.mul_assoc Aᴴ X (1 + G * X)⁻¹]
  exact hH.add (hmid.conjTranspose_mul_mul_same A)

/-- Closed-loop Stein identity:
`X - dareOp A G H X = steinOp A X - H + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A`. -/
theorem sub_dareOp_eq_steinOp {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit (1 + G * X)) :
    X - dareOp A G H X = steinOp A X - H + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A := by
  rw [dareOp_def, steinOp_def]
  have hinv := mul_one_add_mul_inv_eq_sub hU
  calc X - (H + Aᴴ * X * (1 + G * X)⁻¹ * A)
      = X - H - Aᴴ * (X * (1 + G * X)⁻¹) * A := by simp only [Matrix.mul_assoc]; abel
    _ = X - H - Aᴴ * (X - X * G * (1 + X * G)⁻¹ * X) * A := by rw [hinv]
    _ = X - Aᴴ * X * A - H + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Closed-loop identity `dareOp A G H X = H + T_Xᴴ * (X + X * G * X) * T_X`. -/
theorem dareOp_eq_closedLoop_herm {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hU : IsUnit (1 + G * X)) :
    dareOp A G H X = H + (closedLoop A G X)ᴴ * (X + X * G * X) * closedLoop A G X := by
  have hinv : ((1 + G * X)⁻¹)ᴴ = (1 + X * G)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
      hX.eq, hG.eq]
  have h1 : X * (1 + G * X)⁻¹ = ((1 + G * X)⁻¹)ᴴ * (X + X * G * X) * (1 + G * X)⁻¹ := by
    calc X * (1 + G * X)⁻¹
        = (1 + X * G)⁻¹ * ((1 + X * G) * X) * (1 + G * X)⁻¹ := by
          have hXU : IsUnit (1 + X * G) := (Matrix.isUnit_one_add_mul_iff G X).mp hU
          rw [← Matrix.mul_assoc (1 + X * G)⁻¹ (1 + X * G) X,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hXU), Matrix.one_mul]
      _ = ((1 + G * X)⁻¹)ᴴ * (X + X * G * X) * (1 + G * X)⁻¹ := by
          rw [hinv, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [dareOp_def, closedLoop_def, conjTranspose_mul, Matrix.mul_assoc Aᴴ X _, h1]
  simp only [Matrix.mul_assoc]

/-- Difference of closed-loop Stein form:
`X - dareOp A G H X = steinOp (closedLoop A G X) X - H - T_Xᴴ * X * G * X * T_X`. -/
theorem sub_dareOp_eq_steinOp_closedLoop {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hU : IsUnit (1 + G * X)) :
    X - dareOp A G H X =
      steinOp (closedLoop A G X) X - H -
        (closedLoop A G X)ᴴ * X * G * X * closedLoop A G X := by
  rw [dareOp_eq_closedLoop_herm hG hX hU, steinOp_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Every `X ∈ steinSuperSet A H` belongs to `dareSuperSet A G H` when `G ≥ 0`. -/
theorem steinSuperSet_subset_dareSuperSet {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) : steinSuperSet A H ⊆ dareSuperSet A G H := by
  intro X hX
  rw [mem_steinSuperSet_iff] at hX
  rw [mem_dareSuperSet_iff]
  refine ⟨hX.1, ?_⟩
  have hU : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX.1
  rw [Matrix.le_iff, sub_dareOp_eq_steinOp hU]
  have h1 : (steinOp A X - H).PosSemidef := Matrix.le_iff.mp hX.2
  have hmid : (X * G * (1 + X * G)⁻¹ * X).PosSemidef := by
    have hinv := posSemidef_mul_one_add_mul_inv hX.1 hG
    have heq : X * G * (1 + X * G)⁻¹ * X = Xᴴ * (G * (1 + X * G)⁻¹) * X := by
      rw [hX.1.isHermitian.eq]; simp only [Matrix.mul_assoc]
    rw [heq]; exact hinv.conjTranspose_mul_mul_same X
  have h2 : (Aᴴ * X * G * (1 + X * G)⁻¹ * X * A).PosSemidef := by
    have heq : Aᴴ * X * G * (1 + X * G)⁻¹ * X * A =
        Aᴴ * (X * G * (1 + X * G)⁻¹ * X) * A := by simp only [Matrix.mul_assoc]
    rw [heq]; exact hmid.conjTranspose_mul_mul_same A
  exact h1.add h2

/-- Every `X ∈ dareSubSet A G H` belongs to `steinSubSet A H` when `G ≥ 0`. -/
theorem dareSubSet_subset_steinSubSet {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) : dareSubSet A G H ⊆ steinSubSet A H := by
  intro X hX
  rw [mem_dareSubSet_iff] at hX
  rw [mem_steinSubSet_iff]
  refine ⟨hX.1, ?_⟩
  have hU : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX.1
  have hsub : (dareOp A G H X - X).PosSemidef := Matrix.le_iff.mp hX.2
  have hid : H - steinOp A X =
      (dareOp A G H X - X) + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A := by
    have heq := sub_dareOp_eq_steinOp (A := A) (G := G) (H := H) (X := X) hU
    calc H - steinOp A X
        = -(X - dareOp A G H X) + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A := by
          rw [heq]; abel
      _ = (dareOp A G H X - X) + Aᴴ * X * G * (1 + X * G)⁻¹ * X * A := by abel
  rw [Matrix.le_iff, hid]
  have hmid : (X * G * (1 + X * G)⁻¹ * X).PosSemidef := by
    have hinv := posSemidef_mul_one_add_mul_inv hX.1 hG
    have heq : X * G * (1 + X * G)⁻¹ * X = Xᴴ * (G * (1 + X * G)⁻¹) * X := by
      rw [hX.1.isHermitian.eq]; simp only [Matrix.mul_assoc]
    rw [heq]; exact hinv.conjTranspose_mul_mul_same X
  have h2 : (Aᴴ * X * G * (1 + X * G)⁻¹ * X * A).PosSemidef := by
    have heq : Aᴴ * X * G * (1 + X * G)⁻¹ * X * A =
        Aᴴ * (X * G * (1 + X * G)⁻¹ * X) * A := by simp only [Matrix.mul_assoc]
    rw [heq]; exact hmid.conjTranspose_mul_mul_same A
  exact hsub.add h2

/-- A Hermitian solution `X` of `dareOp A G H X = X` (with `1 + G * X` invertible) is maximal
over Hermitian solutions (with `1 + G * S` invertible). -/
def isMaximalSol (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
    ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → S ≤ X

/-- Definitional formula for `isMaximalSol`. -/
theorem isMaximalSol_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isMaximalSol A G H X =
      (X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → S ≤ X) :=
  by rfl

@[simp, grind =]
lemma isMaximalSol_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isMaximalSol A G H X ↔
      X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → S ≤ X :=
  by rfl

/-- A Hermitian solution `X` of `dareOp A G H X = X` (with `1 + G * X` invertible) is minimal
over Hermitian solutions (with `1 + G * S` invertible). -/
def isMinimalSol (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
    ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → X ≤ S

/-- Definitional formula for `isMinimalSol`. -/
theorem isMinimalSol_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isMinimalSol A G H X =
      (X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → X ≤ S) :=
  by rfl

@[simp, grind =]
lemma isMinimalSol_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isMinimalSol A G H X ↔
      X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        ∀ S, S.IsHermitian → IsUnit (1 + G * S) → dareOp A G H S = S → X ≤ S :=
  by rfl

end DareDefinitions

/-! ### 3. Jordan Index and Stability Definitions -/

section StabilityDefinitions

variable {n : ℕ}

/-- `jordanIndex A μ` is `ind_μ(A)`, the ascent index of `A - μ • 1` (size of the largest
Jordan block of `A` with eigenvalue `μ`, or `0` if `μ ∉ spectrum ℂ A`). -/
noncomputable def jordanIndex (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : ℕ :=
  sInf {m : ℕ | ∀ k, m ≤ k →
    LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin) =
      LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ m).mulVecLin)}

/-- Definitional formula for `jordanIndex`. -/
theorem jordanIndex_def (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    jordanIndex A μ = sInf {m : ℕ | ∀ k, m ≤ k →
      LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin) =
        LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ m).mulVecLin)} :=
  by rfl

private lemma ker_pow_eq_finrank_iff {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (μ : K) {m k : ℕ} (hmk : m ≤ k) :
    LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ k).mulVecLin) =
      LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ m).mulVecLin) ↔
    Module.finrank K
      (LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ k).mulVecLin)) =
    Module.finrank K
      (LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ m).mulVecLin)) := by
  have hle : LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ m).mulVecLin) ≤
      LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ k).mulVecLin) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [add_comm, pow_add]
    change ((A - algebraMap K _ μ) ^ d * (A - algebraMap K _ μ) ^ m) *ᵥ x = 0
    rw [← Matrix.mulVec_mulVec]
    have hx' : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ m) *ᵥ x = 0 := hx
    rw [hx', Matrix.mulVec_zero]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (Submodule.eq_of_le_of_finrank_le hle h.le).symm⟩

/-- Similarity preserves `jordanIndex`. -/
theorem IsSimilar.jordanIndex_eq {A B : Matrix (Fin n) (Fin n) ℂ} (h : Matrix.IsSimilar A B)
    (μ : ℂ) : jordanIndex A μ = jordanIndex B μ := by
  rw [jordanIndex_def, jordanIndex_def]
  congr 1; ext m
  refine forall_congr' fun k ↦ imp_congr_right fun hmk ↦ ?_
  rw [ker_pow_eq_finrank_iff μ hmk, ker_pow_eq_finrank_iff μ hmk,
    h.finrank_ker_sub_pow_eq μ k, h.finrank_ker_sub_pow_eq μ m]

/-- Exact characterization of `jordanIndex` on `jordanNormalMatrix` via max block size. -/
theorem jordanIndex_jordanNormalMatrix {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = n) (ν : ℂ) :
    jordanIndex (Matrix.jordanNormalMatrix r μ hsum) ν =
      Finset.sup (Finset.univ.filter (fun i ↦ μ i = ν)) r := by
  let J := Matrix.jordanNormalMatrix r μ hsum
  let S := Finset.univ.filter (fun i ↦ μ i = ν)
  let M : ℕ := Finset.sup S r
  have hker : ∀ m k, m ≤ k →
      (LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ m).mulVecLin) ↔
      ∑ i ∈ S, min k (r i) = ∑ i ∈ S, min m (r i)) := by
    intro m k hmk
    rw [ker_pow_eq_finrank_iff ν hmk,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν k,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν m]
  have hle_sum : ∀ m k, m ≤ k →
      (∑ i ∈ S, min k (r i) = ∑ i ∈ S, min m (r i) ↔ ∀ i ∈ S, min k (r i) = min m (r i)) := by
    intro m k hmk
    refine ⟨fun h i hi ↦ ?_, fun h ↦ Finset.sum_congr rfl h⟩
    have hle : ∀ j ∈ S, min m (r j) ≤ min k (r j) := fun j _ ↦ min_le_min hmk le_rfl
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp h.symm i hi).symm
  have hmem_M : ∀ k, M ≤ k →
      LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ M).mulVecLin) := by
    intro k hk
    rw [hker M k hk, hle_sum M k hk]
    intro i hi
    have hri : r i ≤ M := Finset.le_sup hi
    rw [min_eq_right (hri.trans hk), min_eq_right hri]
  have hM_le : ∀ m, (∀ k, m ≤ k →
      LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ m).mulVecLin)) →
      M ≤ m := by
    intro m hm
    refine Finset.sup_le fun i hi ↦ ?_
    by_contra! hlt
    have hkm := (hker m (r i) hlt.le).mp (hm (r i) hlt.le)
    have hi_eq := (hle_sum m (r i) hlt.le).mp hkm i hi
    rw [min_self, min_eq_left hlt.le] at hi_eq
    omega
  rw [jordanIndex_def]
  change sInf _ = M
  exact le_antisymm (Nat.sInf_le hmem_M) (le_csInf ⟨M, hmem_M⟩ hM_le)

/-- `jordanIndex A ν = 0` iff `ν` is not an eigenvalue of `A`. -/
theorem jordanIndex_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℂ) (ν : ℂ) :
    jordanIndex A ν = 0 ↔ ν ∉ spectrum ℂ A := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  rw [IsSimilar.jordanIndex_eq hsim ν, jordanIndex_jordanNormalMatrix r μ hsum ν]
  have hspec : ν ∈ spectrum ℂ A ↔ ∃ i, μ i = ν := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    change Module.End.HasEigenvalue A.mulVecLin ν ↔ _
    rw [hsim.hasEigenvalue_iff ν, Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr ν]
  rw [hspec]
  constructor
  · rintro h ⟨i, rfl⟩
    have hi : i ∈ Finset.univ.filter (fun j ↦ μ j = μ i) := by simp
    have hle : r i ≤ 0 := h ▸ Finset.le_sup hi
    exact absurd (hr i) (by omega)
  · intro h
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact False.elim (h ⟨i, hi⟩)

/-- `jordanIndex A ν ≤ 1` iff `ker ((A - ν • 1) ^ k) = ker (A - ν • 1)` for all `k ≥ 1`. -/
theorem jordanIndex_le_one_iff (A : Matrix (Fin n) (Fin n) ℂ) (ν : ℂ) :
    jordanIndex A ν ≤ 1 ↔ ∀ k, 1 ≤ k →
      LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  let J := Matrix.jordanNormalMatrix r μ hsum
  have hker_sim : ∀ k, 1 ≤ k →
      (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) ↔
      LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin)) := fun k hk ↦ by
    have hA1 : LinearMap.ker ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) =
        LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ 1).mulVecLin) := by
      rw [pow_one]
    have hJ1 : LinearMap.ker ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ 1).mulVecLin) := by
      rw [pow_one]
    rw [hA1, hJ1, ker_pow_eq_finrank_iff ν hk, ker_pow_eq_finrank_iff ν hk,
      hsim.finrank_ker_sub_pow_eq ν k, hsim.finrank_ker_sub_pow_eq ν 1]
  have hiff : (∀ k, 1 ≤ k →
      LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin)) ↔
      (∀ k, 1 ≤ k →
      LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ k).mulVecLin) =
        LinearMap.ker ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin)) :=
    forall_congr' fun k ↦ imp_congr_right fun hk ↦ hker_sim k hk
  rw [hiff, IsSimilar.jordanIndex_eq hsim ν, jordanIndex_jordanNormalMatrix r μ hsum ν,
    Finset.sup_le_iff]
  constructor
  · intro h k hk
    have hJ1 : LinearMap.ker ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ 1).mulVecLin) := by
      rw [pow_one]
    rw [hJ1, ker_pow_eq_finrank_iff ν hk,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν k,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : r i ≤ 1 := h i hi
    rw [min_eq_right (hi1.trans hk), min_eq_right hi1]
  · intro h i hi
    have h2 := h 2 (by omega)
    have hJ1 : LinearMap.ker ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin) =
        LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ 1).mulVecLin) := by
      rw [pow_one]
    rw [hJ1, ker_pow_eq_finrank_iff ν (by omega),
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 2,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 1] at h2
    have hle : ∀ j ∈ Finset.univ.filter (fun j ↦ μ j = ν), min 1 (r j) ≤ min 2 (r j) :=
      fun j _ ↦ min_le_min (by omega) le_rfl
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp h2.symm i hi
    omega

/-- `A` is discrete-time asymptotically stable if `spectralRadius ℂ A < 1` (i.e. all eigenvalues
lie in the open unit disk `D`). -/
noncomputable def isDiscreteAsympStable (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  spectralRadius ℂ A < 1

/-- Definitional formula for `isDiscreteAsympStable`. -/
theorem isDiscreteAsympStable_def (A : Matrix (Fin n) (Fin n) ℂ) :
    isDiscreteAsympStable A = (spectralRadius ℂ A < 1) := by rfl

@[simp, grind =]
lemma isDiscreteAsympStable_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    isDiscreteAsympStable A ↔ spectralRadius ℂ A < 1 := by rfl

/-- `A` is discrete-time Lyapunov stable if `spectralRadius ℂ A ≤ 1` and `jordanIndex A μ = 1`
for every unimodular eigenvalue `μ ∈ spectrum ℂ A` with `‖μ‖ = 1`. -/
noncomputable def isDiscreteLyapStable (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  spectralRadius ℂ A ≤ 1 ∧ ∀ μ ∈ spectrum ℂ A, ‖μ‖ = 1 → jordanIndex A μ = 1

/-- Definitional formula for `isDiscreteLyapStable`. -/
theorem isDiscreteLyapStable_def (A : Matrix (Fin n) (Fin n) ℂ) :
    isDiscreteLyapStable A =
      (spectralRadius ℂ A ≤ 1 ∧ ∀ μ ∈ spectrum ℂ A, ‖μ‖ = 1 → jordanIndex A μ = 1) := by rfl

@[simp, grind =]
lemma isDiscreteLyapStable_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    isDiscreteLyapStable A ↔
      spectralRadius ℂ A ≤ 1 ∧ ∀ μ ∈ spectrum ℂ A, ‖μ‖ = 1 → jordanIndex A μ = 1 := by rfl

open scoped ENNReal NNReal in
/-- Every discrete-time asymptotically stable matrix is discrete-time Lyapunov stable. -/
theorem isDiscreteLyapStable_of_isDiscreteAsympStable {A : Matrix (Fin n) (Fin n) ℂ}
    (h : isDiscreteAsympStable A) : isDiscreteLyapStable A := by
  rw [isDiscreteAsympStable_iff] at h
  rw [isDiscreteLyapStable_iff]
  refine ⟨h.le, fun μ hμ hnorm ↦ ?_⟩
  exfalso
  have h1 : (‖μ‖₊ : ℝ≥0∞) = 1 := by
    have hn : ‖μ‖₊ = (1 : ℝ≥0) := NNReal.eq hnorm
    rw [hn, ENNReal.coe_one]
  have hlt : spectralRadius ℂ A < (‖μ‖₊ : ℝ≥0∞) := h1 ▸ h
  have hres := spectrum.mem_resolventSet_of_spectralRadius_lt hlt
  exact hμ hres

/-- `X` is a stabilizing solution of DARE if `X.IsHermitian`, `1 + G * X` is invertible,
`dareOp A G H X = X`, and `isDiscreteAsympStable (closedLoop A G X)`. -/
noncomputable def isStabilizing (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
    isDiscreteAsympStable (closedLoop A G X)

/-- Definitional formula for `isStabilizing`. -/
theorem isStabilizing_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isStabilizing A G H X =
      (X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        isDiscreteAsympStable (closedLoop A G X)) := by rfl

@[simp, grind =]
lemma isStabilizing_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isStabilizing A G H X ↔
      X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        isDiscreteAsympStable (closedLoop A G X) := by rfl

/-- `X` is an almost stabilizing solution of DARE if `X.IsHermitian`, `1 + G * X` is invertible,
`dareOp A G H X = X`, and every eigenvalue of `closedLoop A G X` lies in the closed unit disk
(`spectralRadius ≤ 1`). -/
noncomputable def isAlmostStabilizing (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
    spectralRadius ℂ (closedLoop A G X) ≤ 1

/-- Definitional formula for `isAlmostStabilizing`. -/
theorem isAlmostStabilizing_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isAlmostStabilizing A G H X =
      (X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        spectralRadius ℂ (closedLoop A G X) ≤ 1) := by rfl

@[simp, grind =]
lemma isAlmostStabilizing_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isAlmostStabilizing A G H X ↔
      X.IsHermitian ∧ IsUnit (1 + G * X) ∧ dareOp A G H X = X ∧
        spectralRadius ℂ (closedLoop A G X) ≤ 1 := by rfl

/-- Every stabilizing solution is almost stabilizing. -/
theorem isAlmostStabilizing_of_isStabilizing {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (h : isStabilizing A G H X) : isAlmostStabilizing A G H X := by
  rw [isStabilizing_iff, isDiscreteAsympStable_iff] at h
  rw [isAlmostStabilizing_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

end StabilityDefinitions

/-! ### 4. Induced Matrix Norms and R-Linear / R-Superlinear Convergence (`def:cov`) -/

section ConvergenceDefinitions

private lemma continuous_of_linear_on_finDim {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W) :
    Continuous f :=
  LinearMap.continuous_of_finiteDimensional f

private lemma continuous_of_linear_on_equiv {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (f : V →ₗ[ℂ] W) :
    Continuous f :=
  @continuous_of_linear_on_finDim V W _ _ _ _ e.finiteDimensional f

/-- Induced matrix norm `‖A‖_{V,e}` on `Matrix (Fin n) (Fin n) ℂ` transported from a normed
`ℂ`-vector space `(V, ‖·‖)` via a linear isomorphism `e : (Fin n → ℂ) ≃ₗ[ℂ] V`. -/
noncomputable def inducedMatrixNorm {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
    (continuous_of_linear_on_equiv e _)‖

/-- If `L : V →L[ℂ] V` realizes the conjugated action `v ↦ e (M *ᵥ e.symm v)`, then
`inducedMatrixNorm e M = ‖L‖`. -/
theorem inducedMatrixNorm_eq_opNorm {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (M : Matrix (Fin n) (Fin n) ℂ) (L : V →L[ℂ] V)
    (hL : ∀ v, L v = e (M *ᵥ e.symm v)) :
    inducedMatrixNorm e M = ‖L‖ := by
  have heq : ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
      (continuous_of_linear_on_equiv e _) = L := by
    ext v
    exact (hL v).symm
  change ‖ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
    (continuous_of_linear_on_equiv e _)‖ = ‖L‖
  rw [heq]

/-- `inducedMatrixNorm e M` is nonnegative. -/
theorem inducedMatrixNorm_nonneg {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ inducedMatrixNorm e M := by
  change 0 ≤ ‖ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
    (continuous_of_linear_on_equiv e _)‖
  exact norm_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- Equivalence between `inducedMatrixNorm e` and the `ℓ²` operator norm on
`Matrix (Fin n) (Fin n) ℂ`: there exist `c₁, c₂ > 0` with
`c₁ * ‖M‖ ≤ inducedMatrixNorm e M ≤ c₂ * ‖M‖`. -/
theorem exists_pos_bounds_inducedMatrixNorm {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ M : Matrix (Fin n) (Fin n) ℂ,
        c₁ * ‖M‖ ≤ inducedMatrixNorm e M ∧ inducedMatrixNorm e M ≤ c₂ * ‖M‖ := by
  let ψ : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] V :=
    (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv.trans e
  let L₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] V :=
    ContinuousLinearMap.mk ψ.toLinearMap (LinearMap.continuous_of_finiteDimensional _)
  let L₂ : V →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ContinuousLinearMap.mk ψ.symm.toLinearMap (continuous_of_linear_on_equiv e _)
  have hL : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      inducedMatrixNorm e M =
        ‖L₁.comp ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).comp L₂)‖ := fun M ↦ by
    refine inducedMatrixNorm_eq_opNorm e M _ fun v ↦ ?_
    have hL2 : (L₂ v).ofLp = e.symm v := rfl
    have hM : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M (L₂ v)).ofLp = M *ᵥ e.symm v := by
      rw [Matrix.ofLp_toEuclideanCLM, hL2]
    change e ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M (L₂ v)).ofLp) = e (M *ᵥ e.symm v)
    rw [hM]
  let φ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V := fun M ↦
    ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
      (continuous_of_linear_on_equiv e _)
  have hconj_inv : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M =
        L₂.comp ((φ M).comp L₁) := fun M ↦ by
    ext x i
    have h2 : (φ M) (L₁ x) = e (M *ᵥ x.ofLp) := by
      change e (M *ᵥ e.symm (e x.ofLp)) = e (M *ᵥ x.ofLp)
      rw [e.symm_apply_apply]
    have h3 : (L₂ (e (M *ᵥ x.ofLp))).ofLp = M *ᵥ x.ofLp := by
      change e.symm (e (M *ᵥ x.ofLp)) = M *ᵥ x.ofLp
      exact e.symm_apply_apply _
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M x).ofLp i =
      (L₂ ((φ M) (L₁ x))).ofLp i
    rw [h2, h3, Matrix.ofLp_toEuclideanCLM]
  let c₂ : ℝ := ‖L₁‖ * ‖L₂‖ + 1
  let d : ℝ := ‖L₂‖ * ‖L₁‖ + 1
  refine ⟨d⁻¹, c₂, by positivity, by positivity, fun M ↦ ⟨?_, ?_⟩⟩
  · have hle : ‖M‖ ≤ d * inducedMatrixNorm e M := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (A := M), hconj_inv M]
      have hsub1 : ‖L₂.comp ((φ M).comp L₁)‖ ≤ ‖L₂‖ * ‖(φ M).comp L₁‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hsub2 : ‖(φ M).comp L₁‖ ≤ inducedMatrixNorm e M * ‖L₁‖ := by
        change ‖(φ M).comp L₁‖ ≤ ‖φ M‖ * ‖L₁‖
        exact ContinuousLinearMap.opNorm_comp_le _ _
      have hsub3 : ‖L₂‖ * (inducedMatrixNorm e M * ‖L₁‖) = (‖L₂‖ * ‖L₁‖) * inducedMatrixNorm e M :=
        by ring
      have hsub4 : (‖L₂‖ * ‖L₁‖) * inducedMatrixNorm e M ≤ d * inducedMatrixNorm e M :=
        mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (inducedMatrixNorm_nonneg e M)
      exact hsub1.trans ((mul_le_mul_of_nonneg_left hsub2 (norm_nonneg _)).trans
        (hsub3.le.trans hsub4))
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hle
  · rw [hL M]
    have hsub1 : ‖L₁.comp ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).comp L₂)‖ ≤
        ‖L₁‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).comp L₂‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hsub2 : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).comp L₂‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M‖ * ‖L₂‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hsub3 : ‖L₁‖ * (‖M‖ * ‖L₂‖) = (‖L₁‖ * ‖L₂‖) * ‖M‖ := by ring
    have hsub4 : (‖L₁‖ * ‖L₂‖) * ‖M‖ ≤ c₂ * ‖M‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg _)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hsub2
    exact hsub1.trans ((mul_le_mul_of_nonneg_left hsub2 (norm_nonneg _)).trans
      (hsub3.le.trans hsub4))

/-- Sequence `{X_k}` converges R-linearly to `X_⋆` w.r.t. the induced matrix norm `(V, e)` with
rate `σ ∈ (0, 1)`. Includes `IsBoundedUnder` to guard Mathlib's `Real.sInf ∅ = 0` totalization. -/
noncomputable def IsRLinearConvergent {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹)) ∧
    ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹))
        Filter.atTop ≤ σ

/-- Definitional formula for `IsRLinearConvergent`. -/
theorem isRLinearConvergent_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (X : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    IsRLinearConvergent e X Xstar =
      (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹))
            Filter.atTop ≤ σ) := by rfl

@[simp, grind =]
lemma isRLinearConvergent_iff {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : (Fin n → ℂ) ≃ₗ[ℂ] V} {X : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {Xstar : Matrix (Fin n) (Fin n) ℂ} :
    IsRLinearConvergent e X Xstar ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹))
            Filter.atTop ≤ σ := by rfl

/-- Sequence `{X_k}` converges R-superlinearly with at least integer order `r > 1` to `X_⋆`
w.r.t. the induced matrix norm `(V, e)`. Includes `IsBoundedUnder` to guard `Real.sInf ∅ = 0`. -/
noncomputable def IsRSuperlinearConvergent {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (r : ℕ) (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  1 < r ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) ∧
    ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹))
        Filter.atTop ≤ σ

/-- Definitional formula for `IsRSuperlinearConvergent`. -/
theorem isRSuperlinearConvergent_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (r : ℕ) (X : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    IsRSuperlinearConvergent e r X Xstar =
      (1 < r ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹))
            Filter.atTop ≤ σ) := by rfl

@[simp, grind =]
lemma isRSuperlinearConvergent_iff {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : (Fin n → ℂ) ≃ₗ[ℂ] V} {r : ℕ} {X : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {Xstar : Matrix (Fin n) (Fin n) ℂ} :
    IsRSuperlinearConvergent e r X Xstar ↔
      1 < r ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹))
            Filter.atTop ≤ σ := by rfl

private lemma limsup_const_mul_rpow_le {a : ℕ → ℝ} {b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hb : Filter.Tendsto b Filter.atTop (Filter.atTop : Filter ℝ))
    {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 ≤ σ)
    (hlim : Filter.limsup (fun k ↦ (a k) ^ ((b k)⁻¹)) Filter.atTop ≤ σ)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a k) ^ ((b k)⁻¹))) :
    Filter.limsup (fun k ↦ (c * a k) ^ ((b k)⁻¹)) Filter.atTop ≤ σ := by
  have hlim_c : Filter.Tendsto (fun k ↦ c ^ ((b k)⁻¹)) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun k ↦ (b k)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hb
    exact ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero c)).comp h0
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ (c * a k) ^ ((b k)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun k ↦ Real.rpow_nonneg (mul_nonneg hc.le (ha k)) _)
  have hev_prod : ∀ᶠ k in Filter.atTop,
      (c * a k) ^ ((b k)⁻¹) = c ^ ((b k)⁻¹) * (a k) ^ ((b k)⁻¹) := by
    filter_upwards [hb.eventually_gt_atTop 0] with k _
    exact Real.mul_rpow hc.le (ha k)
  have hbound : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (c * a k) ^ ((b k)⁻¹)) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨2 * max B 0, Filter.eventually_map.2 ?_⟩
    filter_upwards [hev_prod, Filter.eventually_map.1 hB,
      hlim_c.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k heq hkB hkc
    rw [heq]
    have hB0 : (a k) ^ ((b k)⁻¹) ≤ max B 0 := le_trans hkB (le_max_left B 0)
    have hc0 : 0 ≤ c ^ ((b k)⁻¹) := Real.rpow_nonneg hc.le ((b k)⁻¹)
    nlinarith [le_max_right B 0]
  refine (Filter.limsup_le_iff hcobdd hbound).2 fun y hy ↦ ?_
  let ε : ℝ := (y - σ) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hσ1 : 0 < σ + ε := by linarith
  have hrat : 1 < y / (σ + ε) := (one_lt_div hσ1).2 (by dsimp [ε]; linarith)
  have hev_a : ∀ᶠ k in Filter.atTop, (a k) ^ ((b k)⁻¹) < σ + ε :=
    Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (by linarith)) hbdd
  have hev_c : ∀ᶠ k in Filter.atTop, c ^ ((b k)⁻¹) < y / (σ + ε) :=
    hlim_c.eventually (Iio_mem_nhds hrat)
  filter_upwards [hev_prod, hev_a, hev_c] with k heq hka hkc
  rw [heq]
  have hc0 : 0 ≤ c ^ ((b k)⁻¹) := Real.rpow_nonneg hc.le _
  calc c ^ ((b k)⁻¹) * (a k) ^ ((b k)⁻¹)
      ≤ c ^ ((b k)⁻¹) * (σ + ε) := mul_le_mul_of_nonneg_left hka.le hc0
    _ < (y / (σ + ε)) * (σ + ε) := mul_lt_mul_of_pos_right hkc hσ1
    _ = y := div_mul_cancel₀ y hσ1.ne'

private lemma rpow_norm_equivalence_aux {a₁ a₂ b : ℕ → ℝ}
    (ha₁ : ∀ k, 0 ≤ a₁ k) (ha₂ : ∀ k, 0 ≤ a₂ k)
    (hb : Filter.Tendsto b Filter.atTop (Filter.atTop : Filter ℝ))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ k, c₁ * a₂ k ≤ a₁ k ∧ a₁ k ≤ c₂ * a₂ k) :
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a₁ k) ^ ((b k)⁻¹)) ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a₂ k) ^ ((b k)⁻¹))) ∧
    Filter.limsup (fun k ↦ (a₁ k) ^ ((b k)⁻¹)) Filter.atTop =
      Filter.limsup (fun k ↦ (a₂ k) ^ ((b k)⁻¹)) Filter.atTop := by
  have hstep : ∀ {u v : ℕ → ℝ}, (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) →
      ∀ {c : ℝ}, 0 < c → (∀ k, u k ≤ c * v k) →
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (v k) ^ ((b k)⁻¹)) →
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ ((b k)⁻¹)) ∧
        Filter.limsup (fun k ↦ (u k) ^ ((b k)⁻¹)) Filter.atTop ≤
          Filter.limsup (fun k ↦ (v k) ^ ((b k)⁻¹)) Filter.atTop := by
    intro u v hu hv c hc huv hbdd_v
    have hlim_v_nonneg : 0 ≤ Filter.limsup (fun k ↦ (v k) ^ ((b k)⁻¹)) Filter.atTop := by
      refine Filter.le_limsup_of_le hbdd_v fun z hz ↦ ?_
      obtain ⟨k, hk⟩ := hz.exists
      exact (Real.rpow_nonneg (hv k) _).trans hk
    have hle_dom : ∀ᶠ k in Filter.atTop,
        (u k) ^ ((b k)⁻¹) ≤ (c * v k) ^ ((b k)⁻¹) := by
      filter_upwards [hb.eventually_gt_atTop 0] with k hbk
      exact Real.rpow_le_rpow (hu k) (huv k) (inv_nonneg.mpr hbk.le)
    have hbdd_cv : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ (c * v k) ^ ((b k)⁻¹)) := by
      obtain ⟨B, hB⟩ := hbdd_v
      have hlim_c : Filter.Tendsto (fun k ↦ c ^ ((b k)⁻¹)) Filter.atTop (𝓝 1) := by
        have h0 : Filter.Tendsto (fun k ↦ (b k)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hb
        exact ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero c)).comp h0
      refine ⟨2 * max B 0, Filter.eventually_map.2 ?_⟩
      filter_upwards [hb.eventually_gt_atTop 0, Filter.eventually_map.1 hB,
        hlim_c.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hbk hkB hkc
      rw [Real.mul_rpow hc.le (hv k)]
      have hB0 : (v k) ^ ((b k)⁻¹) ≤ max B 0 := le_trans hkB (le_max_left B 0)
      have hc0 : 0 ≤ c ^ ((b k)⁻¹) := Real.rpow_nonneg hc.le ((b k)⁻¹)
      nlinarith [le_max_right B 0]
    have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ ((b k)⁻¹)) := by
      obtain ⟨B, hB⟩ := hbdd_cv
      refine ⟨B, Filter.eventually_map.2 ?_⟩
      filter_upwards [Filter.eventually_map.1 hB, hle_dom] with k hkB hkdom
      exact le_trans hkdom hkB
    have hco_u : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ ((b k)⁻¹)) :=
      Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Filter.Eventually.of_forall fun k ↦ Real.rpow_nonneg (hu k) _)
    refine ⟨hbdd_u, ?_⟩
    exact (Filter.limsup_le_limsup hle_dom hco_u hbdd_cv).trans
      (limsup_const_mul_rpow_le hv hb hc hlim_v_nonneg le_rfl hbdd_v)
  have hinv_bounds : ∀ k, a₂ k ≤ c₁⁻¹ * a₁ k := fun k ↦ by
    have h := (hbounds k).1
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc₁).le
    rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul
    exact hmul
  by_cases hb₂ : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a₂ k) ^ ((b k)⁻¹))
  · have ⟨hb₁, hle1⟩ := hstep ha₁ ha₂ hc₂ (fun k ↦ (hbounds k).2) hb₂
    have ⟨_, hle2⟩ := hstep ha₂ ha₁ (inv_pos.mpr hc₁) hinv_bounds hb₁
    exact ⟨⟨fun _ ↦ hb₂, fun _ ↦ hb₁⟩, le_antisymm hle1 hle2⟩
  · have hb₁ : ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a₁ k) ^ ((b k)⁻¹)) := by
      intro hb₁
      exact hb₂ (hstep ha₂ ha₁ (inv_pos.mpr hc₁) hinv_bounds hb₁).1
    have hsInf_zero : ∀ u : ℕ → ℝ,
        ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u →
        Filter.limsup u Filter.atTop = 0 := fun u hu ↦ by
      rw [Filter.limsup_eq]
      have hempty : {a : ℝ | ∀ᶠ k in Filter.atTop, u k ≤ a} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hu ⟨a, Filter.eventually_map.2 ha⟩
      rw [hempty, Real.sInf_empty]
    exact ⟨⟨fun h ↦ absurd h hb₁, fun h ↦ absurd h hb₂⟩,
      by rw [hsInf_zero _ hb₁, hsInf_zero _ hb₂]⟩

/-- If `a k ≥ 0`, `a k → 0`, and `b k → ∞`, then `k ↦ (a k) ^ (b k)⁻¹` is bounded above. -/
theorem isBoundedUnder_rpow_of_tendsto_zero {a b : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hb : Filter.Tendsto b Filter.atTop (Filter.atTop : Filter ℝ)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (a k) ^ ((b k)⁻¹)) := by
  refine ⟨1, Filter.eventually_map.2 ?_⟩
  filter_upwards [ha.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hb.eventually_ge_atTop 0] with k hka hkb
  exact Real.rpow_le_one (ha_nn k) hka (inv_nonneg.mpr hkb)

open scoped Matrix.Norms.L2Operator in
/-- Upper boundedness of `(inducedMatrixNorm e (X k - Xstar)) ^ (1/k)` agrees with the `ℓ²` norm. -/
theorem isBoundedUnder_inducedMatrixNorm_rpow_inv_iff_l2 {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹)) ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_bounds_inducedMatrixNorm e
  exact (rpow_norm_equivalence_aux
    (fun k ↦ inducedMatrixNorm_nonneg e (X k - Xstar))
    (fun k ↦ norm_nonneg (X k - Xstar))
    tendsto_natCast_atTop_atTop hc₁ hc₂ (fun k ↦ hbounds (X k - Xstar))).1

open scoped Matrix.Norms.L2Operator in
/-- Upper boundedness of `(inducedMatrixNorm e (X k - Xstar)) ^ (1/r^k)` agrees with `ℓ²` for
`1 < r`. -/
theorem isBoundedUnder_inducedMatrixNorm_rpow_pow_inv_iff_l2 {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) {r : ℕ} (hr : 1 < r)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ‖X k - Xstar‖ ^ (((r : ℝ) ^ k)⁻¹)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_bounds_inducedMatrixNorm e
  exact (rpow_norm_equivalence_aux
    (fun k ↦ inducedMatrixNorm_nonneg e (X k - Xstar))
    (fun k ↦ norm_nonneg (X k - Xstar))
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hr))
    hc₁ hc₂ (fun k ↦ hbounds (X k - Xstar))).1

open scoped Matrix.Norms.L2Operator in
/-- R-linear convergence bound `limsup ((inducedMatrixNorm e (X k - Xstar)) ^ (1/k))` agrees
exactly with the `ℓ²` operator norm `limsup`. -/
theorem limsup_inducedMatrixNorm_rpow_inv_eq_l2 {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ ((k : ℝ)⁻¹)) Filter.atTop =
      Filter.limsup (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) Filter.atTop := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_bounds_inducedMatrixNorm e
  exact (rpow_norm_equivalence_aux
    (fun k ↦ inducedMatrixNorm_nonneg e (X k - Xstar))
    (fun k ↦ norm_nonneg (X k - Xstar))
    tendsto_natCast_atTop_atTop hc₁ hc₂ (fun k ↦ hbounds (X k - Xstar))).2

open scoped Matrix.Norms.L2Operator in
/-- R-superlinear convergence bound `limsup ((inducedMatrixNorm e (X k - Xstar)) ^ (1/r^k))`
agrees exactly with the `ℓ²` operator norm `limsup` for `r > 1`. -/
theorem limsup_inducedMatrixNorm_rpow_pow_inv_eq_l2 {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) {r : ℕ} (hr : 1 < r)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (X k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹))
        Filter.atTop =
      Filter.limsup (fun k : ℕ ↦ ‖X k - Xstar‖ ^ (((r : ℝ) ^ k)⁻¹)) Filter.atTop := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_bounds_inducedMatrixNorm e
  exact (rpow_norm_equivalence_aux
    (fun k ↦ inducedMatrixNorm_nonneg e (X k - Xstar))
    (fun k ↦ norm_nonneg (X k - Xstar))
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hr))
    hc₁ hc₂ (fun k ↦ hbounds (X k - Xstar))).2

open scoped Matrix.Norms.L2Operator in
/-- `IsRLinearConvergent e X Xstar` is independent of the choice of induced matrix norm `(V, e)`
and coincides with the `ℓ²` operator-norm criterion. -/
theorem isRLinearConvergent_iff_l2 {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (X : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    IsRLinearConvergent e X Xstar ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) Filter.atTop ≤ σ := by
  simp_rw [isRLinearConvergent_iff, isBoundedUnder_inducedMatrixNorm_rpow_inv_iff_l2,
    limsup_inducedMatrixNorm_rpow_inv_eq_l2]

open scoped Matrix.Norms.L2Operator in
/-- `IsRSuperlinearConvergent e r X Xstar` is independent of the choice of induced matrix norm
`(V, e)` and coincides with the `ℓ²` operator-norm criterion. -/
theorem isRSuperlinearConvergent_iff_l2 {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (r : ℕ)
    (X : ℕ → Matrix (Fin n) (Fin n) ℂ) (Xstar : Matrix (Fin n) (Fin n) ℂ) :
    IsRSuperlinearConvergent e r X Xstar ↔
      1 < r ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ ‖X k - Xstar‖ ^ (((r : ℝ) ^ k)⁻¹)) ∧
        ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
          Filter.limsup (fun k : ℕ ↦ ‖X k - Xstar‖ ^ (((r : ℝ) ^ k)⁻¹)) Filter.atTop ≤ σ := by
  rw [isRSuperlinearConvergent_iff]
  constructor
  · rintro ⟨hr, hbdd, σ, hσ, hlim⟩
    rw [isBoundedUnder_inducedMatrixNorm_rpow_pow_inv_iff_l2 e hr] at hbdd
    rw [limsup_inducedMatrixNorm_rpow_pow_inv_eq_l2 e hr] at hlim
    exact ⟨hr, hbdd, σ, hσ, hlim⟩
  · rintro ⟨hr, hbdd, σ, hσ, hlim⟩
    rw [← isBoundedUnder_inducedMatrixNorm_rpow_pow_inv_iff_l2 e hr] at hbdd
    rw [← limsup_inducedMatrixNorm_rpow_pow_inv_eq_l2 e hr] at hlim
    exact ⟨hr, hbdd, σ, hσ, hlim⟩

end ConvergenceDefinitions

/-! ### 5. Three-Block Jordan Canonical Decomposition Carrier -/

section ThreeBlockDefinitions

/-- Canonical index equivalence `(Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ≃ Fin n` when `m₁ + m₂ + m₃ = n`. -/
def threeBlockEquiv {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n) :
    (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ≃ Fin n :=
  ((finSumFinEquiv.sumCongr (Equiv.refl (Fin m₃))).trans finSumFinEquiv).trans (finCongr hm)

/-- Definitional formula for `threeBlockEquiv`. -/
theorem threeBlockEquiv_def {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n) :
    threeBlockEquiv hm =
      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin m₃))).trans finSumFinEquiv).trans (finCongr hm) :=
  by rfl

/-- Assemble a `3 × 3` block-diagonal matrix `(B₁ ⊕ B₂) ⊕ B₃` on `Fin n` from blocks of sizes
`m₁, m₂, m₃` with `m₁ + m₂ + m₃ = n`. -/
def threeBlockDiag {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n)
    (B₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin m₂) ℂ)
    (B₃ : Matrix (Fin m₃) (Fin m₃) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (threeBlockEquiv hm) (threeBlockEquiv hm)
    (Matrix.fromBlocks (Matrix.fromBlocks B₁ 0 0 B₂) 0 0 B₃)

/-- Definitional formula for `threeBlockDiag`. -/
theorem threeBlockDiag_def {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n)
    (B₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin m₂) ℂ)
    (B₃ : Matrix (Fin m₃) (Fin m₃) ℂ) :
    threeBlockDiag hm B₁ B₂ B₃ = Matrix.reindex (threeBlockEquiv hm) (threeBlockEquiv hm)
      (Matrix.fromBlocks (Matrix.fromBlocks B₁ 0 0 B₂) 0 0 B₃) := by rfl

/-- Bundled three-block Jordan canonical decomposition of `T = closedLoop A G Xplus`
(`Lemma \ref{lem3}`): splits `T` via `P⁻¹ * T * P = J₁ ⊕ J_u ⊕ J_s` into unimodular
(`‖μ₁ i‖ = 1`), unstable (`1 < ‖μu i‖`), and asymptotically stable (`‖μs i‖ < 1`) Jordan normal
blocks, with `Pᴴ * H * P = 0_{m₁ + m₂} ⊕ Hs` and `m₁ + m₂ ≤ nullity(H)`. -/
structure ThreeBlockJordanDecomp {n : ℕ} (A G H Xplus : Matrix (Fin n) (Fin n) ℂ) where
  /-- Unimodular block size. -/
  m₁ : ℕ
  /-- Unstable block size. -/
  m₂ : ℕ
  /-- Asymptotically stable block size. -/
  m₃ : ℕ
  /-- Total size partition identity. -/
  hm : m₁ + m₂ + m₃ = n
  /-- Number of unimodular Jordan blocks. -/
  p₁ : ℕ
  /-- Number of unstable Jordan blocks. -/
  pu : ℕ
  /-- Number of stable Jordan blocks. -/
  ps : ℕ
  /-- Jordan block sizes for unimodular eigenvalues. -/
  r₁ : Fin p₁ → ℕ
  /-- Jordan block sizes for unstable eigenvalues. -/
  ru : Fin pu → ℕ
  /-- Jordan block sizes for stable eigenvalues. -/
  rs : Fin ps → ℕ
  /-- Eigenvalues on the unit circle. -/
  μ₁ : Fin p₁ → ℂ
  /-- Eigenvalues outside the closed unit disk. -/
  μu : Fin pu → ℂ
  /-- Eigenvalues inside the open unit disk. -/
  μs : Fin ps → ℂ
  /-- Sum of unimodular block sizes. -/
  hsum₁ : ∑ i, r₁ i = m₁
  /-- Sum of unstable block sizes. -/
  hsumu : ∑ i, ru i = m₂
  /-- Sum of stable block sizes. -/
  hsums : ∑ i, rs i = m₃
  /-- Positive unimodular block sizes. -/
  hr₁_pos : ∀ i, 0 < r₁ i
  /-- Positive unstable block sizes. -/
  hru_pos : ∀ i, 0 < ru i
  /-- Positive stable block sizes. -/
  hrs_pos : ∀ i, 0 < rs i
  /-- Unit modulus on unimodular blocks. -/
  hμ₁_norm : ∀ i, ‖μ₁ i‖ = 1
  /-- Strict outer modulus on unstable blocks. -/
  hμu_norm : ∀ i, 1 < ‖μu i‖
  /-- Strict inner modulus on stable blocks. -/
  hμs_norm : ∀ i, ‖μs i‖ < 1
  /-- Similarity matrix `P`. -/
  P : (Matrix (Fin n) (Fin n) ℂ)ˣ
  /-- Block-diagonal Jordan similarity `P⁻¹ * closedLoop A G Xplus * P = J₁ ⊕ J_u ⊕ J_s`. -/
  hP_T : P.inv * closedLoop A G Xplus * P.val = threeBlockDiag hm
    (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) (Matrix.jordanNormalMatrix ru μu hsumu)
    (Matrix.jordanNormalMatrix rs μs hsums)
  /-- Reduced lower-right Hermitian coefficient `Hs`. -/
  Hs : Matrix (Fin m₃) (Fin m₃) ℂ
  /-- Positivity of `Hs`. -/
  hHs_psd : Hs.PosSemidef
  /-- Congruence reduction `Pᴴ * H * P = 0 ⊕ 0 ⊕ Hs`. -/
  hH_cong : (P.val)ᴴ * H * P.val = threeBlockDiag hm 0 0 Hs
  /-- Nullity lower bound `m₁ + m₂ ≤ nullity(H)`. -/
  hnull_H : m₁ + m₂ ≤ Module.finrank ℂ (LinearMap.ker H.mulVecLin)

end ThreeBlockDefinitions

end Papers.arxiv_2110_11706
