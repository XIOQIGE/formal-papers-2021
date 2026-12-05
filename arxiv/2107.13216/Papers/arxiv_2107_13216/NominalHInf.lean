module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13216.BoundedRealLemma
public import Papers.arxiv_2107_13216.TrafficModel

import PaperLib.Analysis.ODE.RouthHurwitz
import Papers.arxiv_2107_13216.Stabilizability

/-!
# Nominal $H_\infty$ Output-Feedback Controller Synthesis

This module formalizes Section IV-C (`Problem`, `\label{lmi}`, `\label{coeff}`) of the source paper
for mixed traffic systems without parametric uncertainties:

1. **LMI `(29)` and controller reconstruction (`\label{lmi}`, `\label{nvar}`, `\label{coeff}`)**:
   - `nomCouplingMatrix X Y` defines the coupling block `fromBlocks X 1 1 Y`.
   - `nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat η` defines the `4 × 4` block LMI `(29)`.
   - `isUnit_one_sub_mul_of_coupling` proves `IsUnit (1 - Y * X)` from
     `(fromBlocks X 1 1 Y).PosDef`, enabling the explicit Scherer factorization `Λ₁`, `Λ₂`,
     `M = (1 - X * Y)`, `N = 1`, and Lyapunov certificate `P = Λ₂ * Λ₁⁻¹ ≻ 0`
     (`reconstructedController`, `lyapunovMatrix_posDef`).
2. **Main nominal $H_\infty$ synthesis theorem (`nominal_hinf_synthesis`)**:
   - Strict feasibility of `(29)` yields closed-loop Hurwitz stability
     (`closedLoopA.IsHurwitzStable`), strict frequency-domain bound
     `RobustControl.hInftyNorm (transferFunction ...) < γ` (and pointwise `‖T_zd(iω)‖₂ < γ`),
     and time-domain $L^2$ disturbance attenuation for `reconstructedController`.
3. **Ring-road infeasibility & open-road non-vacuity**:
   - `nominal_lmi_infeasible_ringRoad`: for any ring-road platoon (`n ≥ 2`),
     `(ringRoadUnctrlVec n, 0)` is a nonzero left nullvector of `closedLoopA`, preventing Hurwitz
     stability and rendering strict LMI `(29)` infeasible
     (`¬ (fromBlocks X 1 1 Y).PosDef ∨ ¬ (-nomLmiMatrix ...).PosDef`).
   - `nominal_openRoad_nonvacuity`: explicit rational witness establishing joint satisfiability
     of `(29)` on the intended open-road model `unitMixedTrafficParams 2` with
     `unitPerfWeights .openRoad`.

## Source correspondence

- `\label{si1}`, `\label{si2}`, `\label{si3}`, `\label{nvar}`, `\label{lmi}`, `\label{coeff}`
  (Section IV-C): `nomCouplingMatrix`, `nomLmiMatrix`, `reconstructedController`,
  `nominal_hinf_synthesis`, `nominal_lmi_infeasible_ringRoad`, `nominal_openRoad_nonvacuity`.

## Formalization Notes

- On a ring-road (`n ≥ 2`), the uncontrollable zero mode (`Property 2`) persists in every
  dynamic output-feedback closed-loop matrix `closedLoopA`, so strict LMI `(29)` is infeasible
  on ring-roads (`nominal_lmi_infeasible_ringRoad`), whereas it is jointly feasible on open-roads
  (`nominal_openRoad_nonvacuity`).
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix
open scoped MatrixOrder

/-! ### 1. LMI Definitions and Controller Reconstruction (`\label{lmi}`, `\label{coeff}`) -/

section Definitions

variable {stateIdx measIdx ctrlIdx distIdx perfIdx : Type*}
variable [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx] [Fintype distIdx] [Fintype perfIdx]
variable [DecidableEq stateIdx] [DecidableEq distIdx] [DecidableEq perfIdx]

/-- Coupling block `[[X, I], [I, Y]]` from LMI `(29)` (`\label{lmi}`). -/
def nomCouplingMatrix (X Y : Matrix stateIdx stateIdx ℝ) :
    Matrix (stateIdx ⊕ stateIdx) (stateIdx ⊕ stateIdx) ℝ :=
  fromBlocks X 1 1 Y

omit [Fintype stateIdx] in
lemma nomCouplingMatrix_def (X Y : Matrix stateIdx stateIdx ℝ) :
    nomCouplingMatrix X Y = fromBlocks X 1 1 Y := rfl

/-- The `4 × 4` block matrix of the nominal $H_\infty$ LMI `(29)` (`\label{lmi}`). -/
def nomLmiMatrix
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (η : ℝ) :
    Matrix ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx))
      ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ℝ :=
  let M11 := A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ
  let M12 := Ahatᵀ + A
  let M22 := Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ
  let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
  fromBlocks
    (fromBlocks M11 M12 M12ᵀ M22)
    (fromBlocks Bd M14 (Y * Bd) Czᵀ)
    (fromBlocks Bdᵀ (Bdᵀ * Y) (Cz * X + Dz * Chat) Cz)
    (fromBlocks (-(η • (1 : Matrix distIdx distIdx ℝ))) 0 0 (-(1 : Matrix perfIdx perfIdx ℝ)))

omit [Fintype distIdx] [Fintype perfIdx] [DecidableEq stateIdx] in
lemma nomLmiMatrix_def
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (η : ℝ) :
    nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat η =
      let M11 := A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ
      let M12 := Ahatᵀ + A
      let M22 := Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ
      let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
      fromBlocks
        (fromBlocks M11 M12 M12ᵀ M22)
        (fromBlocks Bd M14 (Y * Bd) Czᵀ)
        (fromBlocks Bdᵀ (Bdᵀ * Y) (Cz * X + Dz * Chat) Cz)
        (fromBlocks (-(η • (1 : Matrix distIdx distIdx ℝ))) 0 0
          (-(1 : Matrix perfIdx perfIdx ℝ))) :=
  rfl

/-- Reconstructed full-order output-feedback controller `(A_k, B_k, C_k)` (`\label{coeff}`)
using the canonical factorization `N = 1`, `M = 1 - X * Y` (`N * Mᵀ = 1 - Y * X` for symmetric
`X, Y`). -/
noncomputable def reconstructedController
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) :
    OutputFeedbackController stateIdx measIdx ctrlIdx :=
  let M := (1 : Matrix stateIdx stateIdx ℝ) - X * Y
  let MinvT := (Mᵀ)⁻¹
  { Ak := (Ahat - Bhat * C * X - Y * B * Chat - Y * A * X) * MinvT
    Bk := Bhat
    Ck := Chat * MinvT }

lemma reconstructedController_def
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) :
    reconstructedController A B C X Y Ahat Bhat Chat =
      let M := (1 : Matrix stateIdx stateIdx ℝ) - X * Y
      let MinvT := (Mᵀ)⁻¹
      { Ak := (Ahat - Bhat * C * X - Y * B * Chat - Y * A * X) * MinvT
        Bk := Bhat
        Ck := Chat * MinvT } :=
  rfl

end Definitions

/-! ### 2. Invertibility of `I - Y X` and Scherer Congruence Equivalence -/

/-- From `(nomCouplingMatrix X Y).PosDef`, both `X` and `Y` are positive definite and both
`1 - Y * X` and `1 - X * Y` are invertible. -/
theorem isUnit_one_sub_mul_of_coupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef) :
    X.PosDef ∧ Y.PosDef ∧ IsUnit (1 - Y * X) ∧ IsUnit (1 - X * Y) := by
  have hX : X.PosDef := by
    have hsub := hCpl.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ ι))
    have heq : (nomCouplingMatrix X Y).submatrix Sum.inl Sum.inl = X := by
      ext i j; rfl
    rwa [heq] at hsub
  have hY : Y.PosDef := by
    have hsub := hCpl.submatrix (Sum.inr_injective : Function.Injective (Sum.inr : ι → ι ⊕ ι))
    have heq : (nomCouplingMatrix X Y).submatrix Sum.inr Sum.inr = Y := by
      ext i j; rfl
    rwa [heq] at hsub
  have hSchur : (X - 1 * Y⁻¹ * 1ᵀ).PosDef :=
    (posDef_fromBlocks₂₂ X (1 : Matrix ι ι ℝ) hY).mp (by simpa [nomCouplingMatrix] using hCpl)
  have hSchur' : (X - Y⁻¹).PosDef := by simpa using hSchur
  have hdet_pos : 0 < (X - Y⁻¹).det := hSchur'.det_pos
  have hY_det_ne : Y.det ≠ 0 := hY.det_pos.ne'
  have hY_unit : IsUnit Y := hY.isUnit
  have hmul : Y * (X - Y⁻¹) = Y * X - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY_unit)]
  have hunit_sub : IsUnit (Y * X - 1) := by
    rw [← hmul, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero hY_det_ne hdet_pos.ne'
  have hunit_YX : IsUnit (1 - Y * X) := by
    rw [show (1 : Matrix ι ι ℝ) - Y * X = -(Y * X - 1) by abel]
    exact hunit_sub.neg
  have hunit_XY : IsUnit (1 - X * Y) := by
    have hcomm : (1 - X * Y).det = (1 - Y * X).det := Matrix.det_one_sub_mul_comm X Y
    rw [Matrix.isUnit_iff_isUnit_det, hcomm]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit_YX
  exact ⟨hX, hY, hunit_YX, hunit_XY⟩

/-- Scherer congruence matrix `Λ₁ = [[X, 1], [(1 - X * Y)ᵀ, 0]]`. -/
def schererLambda1 {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks X 1 ((1 - X * Y)ᵀ) 0

/-- Scherer congruence matrix `Λ₂ = [[1, Y], [0, 1]]`. -/
def schererLambda2 {ι : Type*} [DecidableEq ι] (Y : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 Y 0 1

/-- Reconstructed Lyapunov matrix `P = Λ₂ * Λ₁⁻¹`. -/
noncomputable def lyapunovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  schererLambda2 Y * (schererLambda1 X Y)⁻¹

lemma isUnit_schererLambda1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef) :
    IsUnit (schererLambda1 X Y) := by
  obtain ⟨_, _, _, hXY⟩ := isUnit_one_sub_mul_of_coupling hCpl
  have hMT : IsUnit ((1 - X * Y)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hXY)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let σ : Equiv.Perm (ι ⊕ ι) := Equiv.sumComm ι ι
  have hswap : (schererLambda1 X Y).submatrix id σ =
      fromBlocks 1 X 0 ((1 - X * Y)ᵀ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [schererLambda1, σ]
  have hdet2 : (fromBlocks 1 X 0 ((1 - X * Y)ᵀ)).det =
      (Equiv.Perm.sign σ : ℝ) * (schererLambda1 X Y).det := by
    have hm := Matrix.det_permute' σ (schererLambda1 X Y)
    rwa [hswap] at hm
  have hdet_swap : (schererLambda1 X Y).det =
      (Equiv.Perm.sign σ : ℝ) * (fromBlocks 1 X 0 ((1 - X * Y)ᵀ)).det := by
    rw [hdet2, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      have hu : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
        rw [← sq]
        exact Int.units_sq _
      have h1 : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        simpa only [Units.val_mul, Units.val_one] using congrArg Units.val hu
      exact_mod_cast h1
    rw [hsq, one_mul]
  rw [hdet_swap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)
  exact mul_ne_zero hsign_ne ((Matrix.isUnit_iff_isUnit_det _).mp hMT).ne_zero

private lemma schererLambda1_transpose_mul_lambda2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hX : Xᵀ = X) :
    (schererLambda1 X Y)ᵀ * schererLambda2 Y = nomCouplingMatrix X Y := by
  have hL1T : (schererLambda1 X Y)ᵀ = fromBlocks X (1 - X * Y) 1 0 := by
    rw [schererLambda1, Matrix.fromBlocks_transpose, hX, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.transpose_zero]
  rw [hL1T, schererLambda2, Matrix.fromBlocks_multiply, nomCouplingMatrix]
  congr 1 <;> simp

/-- Positivity of the reconstructed Lyapunov matrix `P = Λ₂ * Λ₁⁻¹`. -/
theorem lyapunovMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef) :
    (lyapunovMatrix X Y).PosDef := by
  obtain ⟨hX, _, _, _⟩ := isUnit_one_sub_mul_of_coupling hCpl
  have hUnit : IsUnit (schererLambda1 X Y) := isUnit_schererLambda1 hCpl
  have hconj : star (schererLambda1 X Y) * lyapunovMatrix X Y * schererLambda1 X Y =
      nomCouplingMatrix X Y := by
    have hL1_inv : (schererLambda1 X Y)⁻¹ * schererLambda1 X Y = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    change (schererLambda1 X Y)ᵀ * (schererLambda2 Y * (schererLambda1 X Y)⁻¹) *
      schererLambda1 X Y = nomCouplingMatrix X Y
    rw [Matrix.mul_assoc ((schererLambda1 X Y)ᵀ), Matrix.mul_assoc (schererLambda2 Y), hL1_inv,
      Matrix.mul_one]
    exact schererLambda1_transpose_mul_lambda2 hX.isHermitian.eq
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUnit).mp (by rwa [hconj])

private lemma scherer_topLeft_block_eq {stateIdx measIdx ctrlIdx : Type*}
    [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx] [DecidableEq stateIdx]
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) {X Y : Matrix stateIdx stateIdx ℝ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hXY : IsUnit (1 - X * Y))
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) :
    let K := reconstructedController A B C X Y Ahat Bhat Chat
    let Acl := closedLoopA A B C K
    let L1 := schererLambda1 X Y
    let L2 := schererLambda2 Y
    L1ᵀ * Aclᵀ * L2 + L2ᵀ * Acl * L1 =
      fromBlocks (A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ) (Ahatᵀ + A)
        (Aᵀ + Ahat) (Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ) := by
  intro K Acl L1 L2
  have hMT : IsUnit ((1 - X * Y)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hXY)
  have hM_mul : ((1 - X * Y)ᵀ)⁻¹ * (1 - X * Y)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT)
  have hCk : K.Ck * (1 - X * Y)ᵀ = Chat := by
    simp only [K, reconstructedController, Matrix.mul_assoc, hM_mul, Matrix.mul_one]
  have hAk : K.Ak * (1 - X * Y)ᵀ = Ahat - Bhat * C * X - Y * B * Chat - Y * A * X := by
    simp only [K, reconstructedController, Matrix.mul_assoc, hM_mul, Matrix.mul_one]
  have hL2T_Acl : L2ᵀ * Acl =
      fromBlocks A (B * K.Ck) (Y * A + K.Bk * C) (Y * B * K.Ck + K.Ak) := by
    have hL2T : L2ᵀ = fromBlocks 1 0 Y 1 := by
      rw [show L2 = schererLambda2 Y from rfl, schererLambda2, Matrix.fromBlocks_transpose,
        Matrix.transpose_one, Matrix.transpose_zero, hY]
    rw [hL2T, show Acl = closedLoopA A B C K from rfl, closedLoopA_def, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc]
  have hL2T_Acl_L1 : L2ᵀ * Acl * L1 =
      fromBlocks (A * X + B * Chat) A Ahat (Y * A + Bhat * C) := by
    rw [hL2T_Acl, show L1 = schererLambda1 X Y from rfl, schererLambda1,
      Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_assoc B K.Ck, hCk]
    · simp
    · calc
        (Y * A + K.Bk * C) * X + (Y * B * K.Ck + K.Ak) * (1 - X * Y)ᵀ
            = Y * A * X + Bhat * C * X + (Y * B * (K.Ck * (1 - X * Y)ᵀ) +
                K.Ak * (1 - X * Y)ᵀ) := by
              simp only [K, reconstructedController, Matrix.add_mul, Matrix.mul_assoc]
        _ = Y * A * X + Bhat * C * X + (Y * B * Chat +
              (Ahat - Bhat * C * X - Y * B * Chat - Y * A * X)) := by rw [hCk, hAk]
        _ = Ahat := by abel
    · simp [K, reconstructedController]
  have hL1T_AclT_L2 : L1ᵀ * Aclᵀ * L2 = (L2ᵀ * Acl * L1)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hL1T_AclT_L2, hL2T_Acl_L1, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
  congr 1 <;> simp only [Matrix.transpose_add, Matrix.transpose_mul, hX, hY] <;> abel

/-- Congruence equivalence: `(nomLmiMatrix ...)` is negative definite if and only if
`(brlMatrix (closedLoopA ...) (closedLoopB Bd) (closedLoopC Cz Dz K.Ck) (lyapunovMatrix X Y) γ)`
is negative definite (where `η = γ^2`). -/
theorem negDef_brlMatrix_iff_nomLmiMatrix {stateIdx measIdx ctrlIdx distIdx perfIdx : Type*}
    [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx] [Finite distIdx] [Finite perfIdx]
    [DecidableEq stateIdx] [DecidableEq distIdx] [DecidableEq perfIdx]
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (γ : ℝ) :
    let K := reconstructedController A B C X Y Ahat Bhat Chat
    let P := lyapunovMatrix X Y
    (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd) (closedLoopC Cz Dz K.Ck) P γ).PosDef ↔
      (-nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (γ ^ 2)).PosDef := by
  cases nonempty_fintype distIdx
  cases nonempty_fintype perfIdx
  intro K P
  obtain ⟨hX, hY, _, hXY⟩ := isUnit_one_sub_mul_of_coupling hCpl
  have hXsymm : Xᵀ = X := hX.isHermitian.eq
  have hYsymm : Yᵀ = Y := hY.isHermitian.eq
  have hUnitL1 : IsUnit (schererLambda1 X Y) := isUnit_schererLambda1 hCpl
  have hP_pos : P.PosDef := lyapunovMatrix_posDef hCpl
  have hPsymm : Pᵀ = P := hP_pos.isHermitian.eq
  let U : Matrix (((stateIdx ⊕ stateIdx) ⊕ distIdx) ⊕ perfIdx)
      (((stateIdx ⊕ stateIdx) ⊕ distIdx) ⊕ perfIdx) ℝ :=
    fromBlocks (fromBlocks (schererLambda1 X Y) 0 0 1) 0 0 1
  have hUnitU : IsUnit U := by
    dsimp only [U]
    rw [Matrix.isUnit_fromBlocks_zero₂₁, Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨⟨hUnitL1, isUnit_one⟩, isUnit_one⟩
  let e : ((stateIdx ⊕ stateIdx) ⊕ distIdx) ⊕ perfIdx ≃
      (stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx) :=
    Equiv.sumAssoc (stateIdx ⊕ stateIdx) distIdx perfIdx
  have hL1_inv : (schererLambda1 X Y)⁻¹ * schererLambda1 X Y = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitL1)
  have hPL1 : P * schererLambda1 X Y = schererLambda2 Y := by
    change schererLambda2 Y * (schererLambda1 X Y)⁻¹ * schererLambda1 X Y = schererLambda2 Y
    rw [Matrix.mul_assoc, hL1_inv, Matrix.mul_one]
  have hL1TP : (schererLambda1 X Y)ᵀ * P = (schererLambda2 Y)ᵀ := by
    have h1 := congrArg Matrix.transpose hPL1
    rwa [Matrix.transpose_mul, hPsymm] at h1
  have hMT : IsUnit ((1 - X * Y)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hXY)
  have hM_mul : ((1 - X * Y)ᵀ)⁻¹ * (1 - X * Y)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT)
  have hCk : K.Ck * (1 - X * Y)ᵀ = Chat := by
    simp only [K, reconstructedController, Matrix.mul_assoc, hM_mul, Matrix.mul_one]
  have hL2T_Bcl : (schererLambda2 Y)ᵀ * closedLoopB Bd = fromRows Bd (Y * Bd) := by
    have hL2T : (schererLambda2 Y)ᵀ = fromBlocks 1 0 Y 1 := by
      rw [schererLambda2, Matrix.fromBlocks_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, hYsymm]
    rw [hL2T, closedLoopB_def, fromBlocks_mul_fromRows]
    simp
  have hCcl_L1 : closedLoopC Cz Dz K.Ck * schererLambda1 X Y =
      fromCols (Cz * X + Dz * Chat) Cz := by
    rw [closedLoopC_def, schererLambda1, fromCols_mul_fromBlocks]
    congr 1
    · rw [Matrix.mul_assoc Dz K.Ck, hCk]
    · simp
  have hTL : (schererLambda1 X Y)ᵀ * ((closedLoopA A B C K)ᵀ * P +
        P * closedLoopA A B C K) * schererLambda1 X Y =
      fromBlocks (A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ) (Ahatᵀ + A)
        (Aᵀ + Ahat) (Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ) := by
    have h1 : (schererLambda1 X Y)ᵀ * ((closedLoopA A B C K)ᵀ * P) * schererLambda1 X Y =
        (schererLambda1 X Y)ᵀ * (closedLoopA A B C K)ᵀ * schererLambda2 Y := by
      calc
        (schererLambda1 X Y)ᵀ * ((closedLoopA A B C K)ᵀ * P) * schererLambda1 X Y
            = ((schererLambda1 X Y)ᵀ * (closedLoopA A B C K)ᵀ) *
                (P * schererLambda1 X Y) := by simp [Matrix.mul_assoc]
        _ = (schererLambda1 X Y)ᵀ * (closedLoopA A B C K)ᵀ * schererLambda2 Y := by rw [hPL1]
    have h2 : (schererLambda1 X Y)ᵀ * (P * closedLoopA A B C K) * schererLambda1 X Y =
        (schererLambda2 Y)ᵀ * closedLoopA A B C K * schererLambda1 X Y := by
      calc
        (schererLambda1 X Y)ᵀ * (P * closedLoopA A B C K) * schererLambda1 X Y
            = ((schererLambda1 X Y)ᵀ * P) * closedLoopA A B C K * schererLambda1 X Y := by
                simp [Matrix.mul_assoc]
        _ = (schererLambda2 Y)ᵀ * closedLoopA A B C K * schererLambda1 X Y := by rw [hL1TP]
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
    exact scherer_topLeft_block_eq A B C hXsymm hYsymm hXY Ahat Bhat Chat
  have hconj : (star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
      (closedLoopC Cz Dz K.Ck) P γ) * U).submatrix e.symm e.symm =
      -nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (γ ^ 2) := by
    have hUstar : star U =
        fromBlocks (fromBlocks (schererLambda1 X Y)ᵀ 0 0 1) 0 0 1 := by
      change Uᵀ = _
      dsimp only [U]
      simp [Matrix.fromBlocks_transpose]
    have hprod : star U * brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
        (closedLoopC Cz Dz K.Ck) P γ * U =
        fromBlocks
          (fromBlocks
            (fromBlocks (A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ) (Ahatᵀ + A)
              (Aᵀ + Ahat) (Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ))
            (fromRows Bd (Y * Bd))
            (fromCols Bdᵀ (Bdᵀ * Y))
            (-(γ ^ 2) • (1 : Matrix distIdx distIdx ℝ)))
          (fromRows ((fromCols (Cz * X + Dz * Chat) Cz)ᵀ) 0)
          (fromCols (fromCols (Cz * X + Dz * Chat) Cz) 0)
          (-(1 : Matrix perfIdx perfIdx ℝ)) := by
      rw [hUstar]
      dsimp only [U]
      rw [brlMatrix_def]
      have hleft :
          fromBlocks (fromBlocks (schererLambda1 X Y)ᵀ 0 0 1) 0 0 1 *
            fromBlocks
              (fromBlocks ((closedLoopA A B C K)ᵀ * P + P * closedLoopA A B C K)
                (P * closedLoopB Bd) ((closedLoopB Bd)ᵀ * P)
                (-(γ ^ 2) • (1 : Matrix distIdx distIdx ℝ)))
              (fromRows (closedLoopC Cz Dz K.Ck)ᵀ 0)
              (fromCols (closedLoopC Cz Dz K.Ck) 0)
              (-(1 : Matrix perfIdx perfIdx ℝ)) =
            fromBlocks
              (fromBlocks (schererLambda1 X Y)ᵀ 0 0 1 *
                fromBlocks ((closedLoopA A B C K)ᵀ * P + P * closedLoopA A B C K)
                  (P * closedLoopB Bd) ((closedLoopB Bd)ᵀ * P)
                  (-(γ ^ 2) • (1 : Matrix distIdx distIdx ℝ)))
              (fromBlocks (schererLambda1 X Y)ᵀ 0 0 (1 : Matrix distIdx distIdx ℝ) *
                fromRows (closedLoopC Cz Dz K.Ck)ᵀ (0 : Matrix distIdx perfIdx ℝ))
              (fromCols (closedLoopC Cz Dz K.Ck) 0)
              (-(1 : Matrix perfIdx perfIdx ℝ)) := by
        rw [Matrix.fromBlocks_multiply]
        simp
      rw [hleft, Matrix.fromBlocks_multiply]
      congr 1
      · simp only [Matrix.mul_zero, add_zero]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        congr 1
        · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
          exact hTL
        · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hL1TP, hL2T_Bcl]
        · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
          have hT : (closedLoopB Bd)ᵀ * schererLambda2 Y =
              ((schererLambda2 Y)ᵀ * closedLoopB Bd)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          have hfrT : (fromRows Bd (Y * Bd))ᵀ = fromCols Bdᵀ (Bdᵀ * Y) := by
            have hYB : (Y * Bd)ᵀ = Bdᵀ * Y := by rw [Matrix.transpose_mul, hYsymm]
            ext i j
            rcases j with j | j
            · simp
            · simpa using congrFun (congrFun hYB i) j
          rw [Matrix.mul_assoc, hPL1, hT, hL2T_Bcl, hfrT]
        · simp
      · simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
        have htr : fromBlocks (schererLambda1 X Y)ᵀ 0 0 (1 : Matrix distIdx distIdx ℝ) *
            fromRows (closedLoopC Cz Dz K.Ck)ᵀ (0 : Matrix distIdx perfIdx ℝ) =
            fromRows ((closedLoopC Cz Dz K.Ck * schererLambda1 X Y)ᵀ) 0 := by
          rw [fromBlocks_mul_fromRows]
          simp [Matrix.transpose_mul]
        rw [htr, hCcl_L1]
      · simp only [Matrix.mul_zero, add_zero]
        have htr : fromCols (closedLoopC Cz Dz K.Ck) (0 : Matrix perfIdx distIdx ℝ) *
            fromBlocks (schererLambda1 X Y) 0 0 (1 : Matrix distIdx distIdx ℝ) =
            fromCols (closedLoopC Cz Dz K.Ck * schererLambda1 X Y)
              (0 : Matrix perfIdx distIdx ℝ) := by
          rw [fromCols_mul_fromBlocks]
          simp
        rw [htr, hCcl_L1]
      · simp
    have hneg_prod : star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
        (closedLoopC Cz Dz K.Ck) P γ) * U =
        -(star U * brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
          (closedLoopC Cz Dz K.Ck) P γ * U) := by
      simp
    rw [hneg_prod, Matrix.submatrix_neg, hprod]
    congr 1
    have h14 : (fromCols (Cz * X + Dz * Chat) Cz)ᵀ =
        fromRows (X * Czᵀ + Chatᵀ * Dzᵀ) Czᵀ := by
      have h14' : (Cz * X + Dz * Chat)ᵀ = X * Czᵀ + Chatᵀ * Dzᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hXsymm]
      ext k j
      rcases k with k | k
      · simpa using congrFun (congrFun h14' k) j
      · simp
    rw [h14]
    ext i j
    rcases i with (i1 | i2) | (i3 | i4) <;> rcases j with (j1 | j2) | (j3 | j4) <;>
      simp [e, nomLmiMatrix, Equiv.sumAssoc, Matrix.transpose_add, add_comm]
  constructor
  · intro hBRL
    have h1 : (star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
        (closedLoopC Cz Dz K.Ck) P γ) * U).PosDef :=
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hUnitU).mpr hBRL
    have h2 := h1.submatrix e.symm.injective
    rwa [hconj] at h2
  · intro hNom
    have h1 : (star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
        (closedLoopC Cz Dz K.Ck) P γ) * U).PosDef := by
      have hsub : ((star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
          (closedLoopC Cz Dz K.Ck) P γ) * U).submatrix e.symm e.symm).PosDef := by
        rwa [hconj]
      have hsub2 := hsub.submatrix e.injective
      have heq : ((star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
          (closedLoopC Cz Dz K.Ck) P γ) * U).submatrix e.symm e.symm).submatrix e e =
          star U * (-brlMatrix (closedLoopA A B C K) (closedLoopB Bd)
            (closedLoopC Cz Dz K.Ck) P γ) * U := by
        ext i j; simp
      rwa [heq] at hsub2
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUnitU).mp h1

/-! ### 3. Main Nominal $H_\infty$ Synthesis Theorem (`\label{lmi}`, `\label{coeff}`) -/

open scoped Matrix.Norms.L2Operator in
/-- **Main Nominal $H_\infty$ Output-Feedback Synthesis Theorem (`Problem`, `\label{lmi}`,
`\label{coeff}`)**:
If `(nomCouplingMatrix X Y).PosDef` and
`(-nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (γ ^ 2)).PosDef`
with `0 < γ`, then `K = reconstructedController A B C X Y Ahat Bhat Chat` satisfies:
1. Closed-loop Hurwitz stability `(closedLoopA A B C K).IsHurwitzStable`;
2. Strict $H_\infty$ norm bound `RobustControl.hInftyNorm (transferFunction ...) < γ` and
   pointwise frequency-domain bound `‖T_zd(iω)‖₂ < γ` for all `ω : ℝ`;
3. Time-domain $L^2$ gain inequality `∫₀ᵀ ‖z(t)‖₂² dt ≤ γ² ∫₀ᵀ ‖d(t)‖₂² dt` from `x(0) = 0`.
-/
theorem nominal_hinf_synthesis {stateIdx measIdx ctrlIdx distIdx perfIdx : Type*}
    [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx] [Fintype distIdx] [Fintype perfIdx]
    [DecidableEq stateIdx] [DecidableEq distIdx] [DecidableEq perfIdx]
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hLMI : (-nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (γ ^ 2)).PosDef) :
    let K := reconstructedController A B C X Y Ahat Bhat Chat
    let Acl := closedLoopA A B C K
    let Bcl := closedLoopB Bd
    let Ccl := closedLoopC Cz Dz K.Ck
    Acl.IsHurwitzStable ∧
      (∀ ω : ℝ, Matrix.l2OpNorm (transferFunction Acl Bcl Ccl ω) < γ) ∧
      RobustControl.hInftyNorm (transferFunction Acl Bcl Ccl) < γ ∧
      (∀ (x : ℝ → stateIdx ⊕ stateIdx → ℝ) (d : ℝ → distIdx → ℝ),
        Continuous x → Continuous d → x 0 = 0 →
        (∀ t : ℝ, HasDerivAt x (Acl *ᵥ x t + Bcl *ᵥ d t) t) →
        ∀ T : ℝ, 0 ≤ T →
          (∫ t in (0 : ℝ)..T, (Ccl *ᵥ x t) ⬝ᵥ (Ccl *ᵥ x t)) ≤
            γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t)) := by
  intro K Acl Bcl Ccl
  have hP : (lyapunovMatrix X Y).PosDef := lyapunovMatrix_posDef hCpl
  have hBRL : (-brlMatrix Acl Bcl Ccl (lyapunovMatrix X Y) γ).PosDef :=
    (negDef_brlMatrix_iff_nomLmiMatrix A B C Bd Cz Dz hCpl Ahat Bhat Chat γ).mpr hLMI
  refine ⟨brl_hurwitzStable hP hBRL,
    fun ω ↦ brl_l2OpNorm_transferFunction_lt hγ hP hBRL ω,
    brl_hInftyNorm_lt hγ hP hBRL,
    fun x d hxc hdc hx0 hode T hT ↦ brl_timeDomain_l2_gain_le hP hBRL hxc hdc hx0 hode hT⟩

/-! ### 4. Ring-Road Infeasibility and Open-Road Non-Vacuity -/

/-- For any ring-road mixed-traffic system (`n ≥ 2`) and any dynamic output-feedback controller `K`,
the closed-loop state matrix `closedLoopA` has `(ringRoadUnctrlVec n, 0)` as a nonzero left
nullvector, so `closedLoopA` is never Hurwitz stable. -/
theorem ringRoad_closedLoop_not_isHurwitzStable {n m : ℕ} (hn : 2 ≤ n)
    (p : MixedTrafficParams n) (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (K : OutputFeedbackController (Fin n × Fin 2) (Fin m × Fin 2) (Fin (ctrlInputDim .ringRoad))) :
    ¬ (closedLoopA (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C K).IsHurwitzStable := by
  intro hHurw
  have hnull := (property2_ringRoad_uncontrollable_zero_subspace hn p).1
    (ringRoadUnctrlVec n) |>.2 ⟨1, by rw [one_smul]⟩
  let Acl := closedLoopA (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C K
  let ρ : (Fin n × Fin 2) ⊕ (Fin n × Fin 2) → ℂ :=
    Sum.elim (fun ia ↦ algebraMap ℝ ℂ (ringRoadUnctrlVec n ia)) 0
  have hn1 : 1 ≤ n := by omega
  have hne : ρ ≠ 0 := by
    intro h0
    apply ringRoadUnctrlVec_ne_zero hn1
    ext ia
    have := congrFun h0 (Sum.inl ia)
    simpa [ρ] using (algebraMap ℝ ℂ).injective (by simpa [ρ] using this)
  have hAcl_eig : (Aclᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ = (0 : ℂ) • ρ := by
    rw [zero_smul]
    have hreal_vec : Aclᵀ *ᵥ Sum.elim (ringRoadUnctrlVec n) (0 : Fin n × Fin 2 → ℝ) = 0 := by
      rw [show Acl = closedLoopA (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C K from rfl,
        closedLoopA_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      have hcomp1 : Sum.elim (ringRoadUnctrlVec n) (0 : Fin n × Fin 2 → ℝ) ∘ Sum.inl =
          ringRoadUnctrlVec n := rfl
      have hcomp2 : Sum.elim (ringRoadUnctrlVec n) (0 : Fin n × Fin 2 → ℝ) ∘ Sum.inr = 0 := rfl
      rw [hcomp1, hcomp2, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero, add_zero, hnull.1,
        Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hnull.2, Matrix.mulVec_zero]
      ext i
      rcases i with ia | ia <;> simp
    ext i
    have hmap : ((Aclᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) i =
        algebraMap ℝ ℂ ((Aclᵀ *ᵥ Sum.elim (ringRoadUnctrlVec n) 0) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, map_sum,
        map_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ρ, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
    rw [hmap, congrFun hreal_vec i, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hHurw.transpose 0 ρ hne hAcl_eig
  simp at hre

/-- **Ring-road strict LMI `(29)` infeasibility**:
For any ring-road mixed-traffic system (`n ≥ 2`), any observation matrix `C`, any performance
weights `w`, and any `η > 0`, the strict nominal $H_\infty$ LMI `(29)` is infeasible. -/
theorem nominal_lmi_infeasible_ringRoad {n m : ℕ} (hn : 2 ≤ n)
    (p : MixedTrafficParams n) (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (w : PerfWeights .ringRoad)
    (X Y Ahat : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (Bhat : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (Chat : Matrix (Fin (ctrlInputDim .ringRoad)) (Fin n × Fin 2) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ¬ ((nomCouplingMatrix X Y).PosDef ∧
        (-nomLmiMatrix (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C (distMatrix n)
          (perfStateMatrix .ringRoad n w) (perfInputMatrix .ringRoad n w)
          X Y Ahat Bhat Chat (γ ^ 2)).PosDef) := by
  rintro ⟨hCpl, hLMI⟩
  exact ringRoad_closedLoop_not_isHurwitzStable hn p C _
    (nominal_hinf_synthesis _ _ _ _ _ _ hCpl Ahat Bhat Chat hγ hLMI).1

/-- Open-road `n = 2` witness `X` matrix for LMI `(29)` and robust LMI `(33)`. -/
noncomputable def openRoadWitnessX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun ia jb ↦
    if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 1 / 16 else 0)
    else if ia.1 = 1 ∧ jb.1 = 1 then
      (if ia.2 = 0 then (if jb.2 = 0 then 3 / 16 else 1 / 16) else 1 / 16)
    else 0

lemma openRoadWitnessX_apply (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessX ia jb =
      if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 1 / 16 else 0)
      else if ia.1 = 1 ∧ jb.1 = 1 then
        (if ia.2 = 0 then (if jb.2 = 0 then 3 / 16 else 1 / 16) else 1 / 16)
      else 0 := rfl

/-- Open-road `n = 2` witness `Y` matrix for LMI `(29)` and robust LMI `(33)`. -/
def openRoadWitnessY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun ia jb ↦
    if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 100 else 0)
    else if ia.1 = 1 ∧ jb.1 = 1 then
      (if ia.2 = 0 then (if jb.2 = 0 then 300 else -100) else (if jb.2 = 0 then -100 else 100))
    else 0

lemma openRoadWitnessY_apply (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessY ia jb =
      if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 100 else 0)
      else if ia.1 = 1 ∧ jb.1 = 1 then
        (if ia.2 = 0 then (if jb.2 = 0 then 300 else -100) else (if jb.2 = 0 then -100 else 100))
      else 0 := rfl

/-- Open-road `n = 2` witness `Â` matrix for LMI `(29)` and robust LMI `(33)`. -/
def openRoadWitnessAhat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  -(stateMatrix .openRoad (unitMixedTrafficParams 2))ᵀ

/-- Open-road `n = 2` witness `B̂` matrix for LMI `(29)` and robust LMI `(33)`. -/
def openRoadWitnessBhat : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun ia kc ↦
    if ia.1 = 0 then
      (if ia.2 = kc.2 then -50 else 50)
    else if ia.2 = 0 ∧ kc.2 = 1 then -200
    else 0

lemma openRoadWitnessBhat_apply (ia : Fin 2 × Fin 2) (kc : Fin 1 × Fin 2) :
    openRoadWitnessBhat ia kc =
      if ia.1 = 0 then (if ia.2 = kc.2 then -50 else 50)
      else if ia.2 = 0 ∧ kc.2 = 1 then -200
      else 0 := rfl

/-- Open-road `n = 2` witness `Ĉ` matrix for LMI `(29)` and robust LMI `(33)`. -/
noncomputable def openRoadWitnessChat :
    Matrix (Fin (ctrlInputDim .openRoad)) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun c jb ↦
    if jb.1 = 0 then
      (if c.val = jb.2.val then -(1 / 2 : ℝ) else 1 / 32)
    else if c.val = 1 then -(1 / 16 : ℝ)
    else 0

lemma openRoadWitnessChat_apply (c : Fin (ctrlInputDim .openRoad)) (jb : Fin 2 × Fin 2) :
    openRoadWitnessChat c jb =
      if jb.1 = 0 then (if c.val = jb.2.val then -(1 / 2 : ℝ) else 1 / 32)
      else if c.val = 1 then -(1 / 16 : ℝ)
      else 0 := rfl

private def openRoadWitnessXInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun ia jb ↦
    if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 16 else 0)
    else if ia.1 = 1 ∧ jb.1 = 1 then
      (if ia.2 = 0 then (if jb.2 = 0 then 8 else -8) else (if jb.2 = 0 then -8 else 24))
    else 0

private lemma openRoadWitnessXInv_apply (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessXInv ia jb =
      if ia.1 = 0 ∧ jb.1 = 0 then (if ia.2 = jb.2 then 16 else 0)
      else if ia.1 = 1 ∧ jb.1 = 1 then
        (if ia.2 = 0 then (if jb.2 = 0 then 8 else -8) else (if jb.2 = 0 then -8 else 24))
      else 0 := rfl

lemma openRoadWitness_coupling_posDef :
    (nomCouplingMatrix openRoadWitnessX openRoadWitnessY).PosDef := by
  have hXsymm : openRoadWitnessX.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [openRoadWitnessX_apply]
  have hX : openRoadWitnessX.PosDef := by
    refine posDef_of_scaled_strictDiagDom openRoadWitnessX hXsymm
      (fun ia ↦ if ia.1 = 1 ∧ ia.2 = 1 then 2 else 1) ?_ ?_
    · intro ⟨i, a⟩; fin_cases i <;> fin_cases a <;> norm_num
    · intro ⟨i, a⟩
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (i, a)), Fintype.sum_prod_type]
      fin_cases i <;> fin_cases a <;>
        simp [Fin.sum_univ_two, openRoadWitnessX_apply]; norm_num
  have hXinv_mul : openRoadWitnessX * openRoadWitnessXInv = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [Fin.sum_univ_two, openRoadWitnessX_apply, openRoadWitnessXInv_apply] <;> norm_num
  have hXinv_eq : openRoadWitnessX⁻¹ = openRoadWitnessXInv :=
    Matrix.inv_eq_right_inv hXinv_mul
  have hS_symm : (openRoadWitnessY - openRoadWitnessX⁻¹).IsSymm := by
    rw [hXinv_eq]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [openRoadWitnessY_apply, openRoadWitnessXInv_apply]
  have hS : (openRoadWitnessY - openRoadWitnessX⁻¹).PosDef := by
    refine posDef_of_scaled_strictDiagDom (openRoadWitnessY - openRoadWitnessX⁻¹) hS_symm
      (fun ia ↦ if ia.1 = 1 ∧ ia.2 = 1 then 2 else 1) ?_ ?_
    · intro ⟨i, a⟩; fin_cases i <;> fin_cases a <;> norm_num
    · intro ⟨i, a⟩
      rw [hXinv_eq, Finset.sum_erase_eq_sub (Finset.mem_univ (i, a)), Fintype.sum_prod_type]
      fin_cases i <;> fin_cases a <;>
        simp [Fin.sum_univ_two, openRoadWitnessY_apply, openRoadWitnessXInv_apply] <;> norm_num
  rw [nomCouplingMatrix_def]
  have h11 := (posDef_fromBlocks₁₁ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    openRoadWitnessY hX).mpr (by simpa using hS)
  simpa using h11

/-- Entry lookup for the `1,1` block of `openRoadWitnessSchur`. -/
noncomputable def witnessS11Entry (i1 a1 j1 b1 : ℕ) : ℝ :=
  match i1, a1, j1, b1 with
  | 0, 0, 0, 0 => 763 / 1024 | 0, 0, 0, 1 => 1 / 32
  | 0, 0, 1, 0 => 1 / 512 | 0, 0, 1, 1 => 1 / 512
  | 0, 1, 0, 0 => 1 / 32 | 0, 1, 0, 1 => 476811 / 640000
  | 0, 1, 1, 0 => -1 / 32 | 0, 1, 1, 1 => -1 / 32
  | 1, 0, 0, 0 => 1 / 512 | 1, 0, 0, 1 => -1 / 32
  | 1, 0, 1, 0 => 21 / 256 | 1, 0, 1, 1 => -5 / 256
  | 1, 1, 0, 0 => 1 / 512 | 1, 1, 0, 1 => -1 / 32
  | 1, 1, 1, 0 => -5 / 256 | 1, 1, 1, 1 => 18109 / 160000
  | _, _, _, _ => 0

/-- Entry lookup for the `1,2` block of `openRoadWitnessSchur`. -/
noncomputable def witnessS12Entry (i1 a1 j1 b1 : ℕ) : ℝ :=
  match i1, a1, j1, b1 with
  | 0, 0, 0, 0 => -1 / 16 | 0, 1, 0, 1 => -29 / 400
  | 1, 0, 1, 0 => -3 / 16 | 1, 0, 1, 1 => -1 / 16
  | 1, 1, 1, 0 => -21 / 400 | 1, 1, 1, 1 => -29 / 400
  | _, _, _, _ => 0

/-- Entry lookup for the `2,2` block of `openRoadWitnessSchur`. -/
noncomputable def witnessS22Entry (i1 a1 j1 b1 : ℕ) : ℝ :=
  match i1, a1, j1, b1 with
  | 0, 0, 0, 0 => 99 | 0, 1, 0, 1 => 98
  | 1, 0, 1, 0 => 198 | 1, 0, 1, 1 => 1
  | 1, 1, 1, 0 => 1 | 1, 1, 1, 1 => 198
  | _, _, _, _ => 0

@[simp]
lemma witnessS11Entry_def (i1 a1 j1 b1 : ℕ) :
    witnessS11Entry i1 a1 j1 b1 =
      match i1, a1, j1, b1 with
      | 0, 0, 0, 0 => 763 / 1024 | 0, 0, 0, 1 => 1 / 32
      | 0, 0, 1, 0 => 1 / 512 | 0, 0, 1, 1 => 1 / 512
      | 0, 1, 0, 0 => 1 / 32 | 0, 1, 0, 1 => 476811 / 640000
      | 0, 1, 1, 0 => -1 / 32 | 0, 1, 1, 1 => -1 / 32
      | 1, 0, 0, 0 => 1 / 512 | 1, 0, 0, 1 => -1 / 32
      | 1, 0, 1, 0 => 21 / 256 | 1, 0, 1, 1 => -5 / 256
      | 1, 1, 0, 0 => 1 / 512 | 1, 1, 0, 1 => -1 / 32
      | 1, 1, 1, 0 => -5 / 256 | 1, 1, 1, 1 => 18109 / 160000
      | _, _, _, _ => 0 :=
  rfl

@[simp]
lemma witnessS12Entry_def (i1 a1 j1 b1 : ℕ) :
    witnessS12Entry i1 a1 j1 b1 =
      match i1, a1, j1, b1 with
      | 0, 0, 0, 0 => -1 / 16 | 0, 1, 0, 1 => -29 / 400
      | 1, 0, 1, 0 => -3 / 16 | 1, 0, 1, 1 => -1 / 16
      | 1, 1, 1, 0 => -21 / 400 | 1, 1, 1, 1 => -29 / 400
      | _, _, _, _ => 0 :=
  rfl

@[simp]
lemma witnessS22Entry_def (i1 a1 j1 b1 : ℕ) :
    witnessS22Entry i1 a1 j1 b1 =
      match i1, a1, j1, b1 with
      | 0, 0, 0, 0 => 99 | 0, 1, 0, 1 => 98
      | 1, 0, 1, 0 => 198 | 1, 0, 1, 1 => 1
      | 1, 1, 1, 0 => 1 | 1, 1, 1, 1 => 198
      | _, _, _, _ => 0 :=
  rfl

/-- Explicit `8 × 8` Schur complement block for the open-road `n = 2` witness. -/
noncomputable def openRoadWitnessSchur :
    Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
  fromBlocks
    (Matrix.of fun ia jb ↦ witnessS11Entry ia.1.val ia.2.val jb.1.val jb.2.val)
    (Matrix.of fun ia jb ↦ witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val)
    (Matrix.of fun ia jb ↦ witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val)ᵀ
    (Matrix.of fun ia jb ↦ witnessS22Entry ia.1.val ia.2.val jb.1.val jb.2.val)

lemma openRoadWitnessSchur_apply_inl_inl (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessSchur (Sum.inl ia) (Sum.inl jb) =
      witnessS11Entry ia.1.val ia.2.val jb.1.val jb.2.val := rfl

lemma openRoadWitnessSchur_apply_inl_inr (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessSchur (Sum.inl ia) (Sum.inr jb) =
      witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val := rfl

lemma openRoadWitnessSchur_apply_inr_inl (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessSchur (Sum.inr ia) (Sum.inl jb) =
      witnessS12Entry jb.1.val jb.2.val ia.1.val ia.2.val := rfl

lemma openRoadWitnessSchur_apply_inr_inr (ia jb : Fin 2 × Fin 2) :
    openRoadWitnessSchur (Sum.inr ia) (Sum.inr jb) =
      witnessS22Entry ia.1.val ia.2.val jb.1.val jb.2.val := rfl

lemma openRoadWitness_M11 :
    let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
    let B := inputMatrix .openRoad 2
    let X := openRoadWitnessX
    let Chat := openRoadWitnessChat
    A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ =
      diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then -(1 : ℝ) else -(1 / 8 : ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have hsum1 :
      (∑ c : Fin (ctrlInputDim .openRoad),
        inputMatrix .openRoad 2 (i, a) c * openRoadWitnessChat c (j, b)) =
      ∑ c : Fin 2,
        (if i.val = 0 then (if a.val = c.val then (1 : ℝ) else 0) else 0) *
          (if j = 0 then (if c.val = b.val then -(1 / 2 : ℝ) else 1 / 32)
           else if c.val = 1 then -(1 / 16) else 0) :=
    (Fintype.sum_equiv (finCongr ctrlInputDim_openRoad) _ _ fun _ ↦ rfl).symm
  have hsum2 :
      (∑ c : Fin (ctrlInputDim .openRoad),
        openRoadWitnessChat c (i, a) * inputMatrix .openRoad 2 (j, b) c) =
      ∑ c : Fin 2,
        (if i = 0 then (if c.val = a.val then -(1 / 2 : ℝ) else 1 / 32)
         else if c.val = 1 then -(1 / 16) else 0) *
          (if j.val = 0 then (if b.val = c.val then (1 : ℝ) else 0) else 0) :=
    (Fintype.sum_equiv (finCongr ctrlInputDim_openRoad) _ _ fun _ ↦ rfl).symm
  rw [hsum1, hsum2]
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Fin.sum_univ_two, openRoadWitnessX_apply, stateBlock_apply] <;>
    norm_num

lemma openRoadWitness_M12 :
    let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
    openRoadWitnessAhatᵀ + A = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [openRoadWitnessAhat]

lemma openRoadWitness_M22 :
    let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
    let C := cavObsMatrix 2
    let Y := openRoadWitnessY
    let Bhat := openRoadWitnessBhat
    Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ =
      diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then -(100 : ℝ) else -(200 : ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, openRoadWitnessY_apply,
      openRoadWitnessBhat_apply, stateBlock_apply] <;> norm_num

private lemma openRoadWitness_Chat_mul :
    openRoadWitnessChatᵀ * openRoadWitnessChat = Matrix.of fun ia jb : Fin 2 × Fin 2 ↦
      (if ia.1 = 0 then (if 0 = ia.2.val then -(1 / 2 : ℝ) else 1 / 32) else 0) *
        (if jb.1 = 0 then (if 0 = jb.2.val then -(1 / 2 : ℝ) else 1 / 32) else 0) +
      (if ia.1 = 0 then (if 1 = ia.2.val then -(1 / 2 : ℝ) else 1 / 32) else -(1 / 16)) *
        (if jb.1 = 0 then (if 1 = jb.2.val then -(1 / 2 : ℝ) else 1 / 32) else -(1 / 16)) := by
  ext ⟨i1, a1⟩ ⟨j1, b1⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hsum :
      (∑ j : Fin (ctrlInputDim .openRoad),
        openRoadWitnessChat j (i1, a1) * openRoadWitnessChat j (j1, b1)) =
      ∑ c : Fin 2,
        (if i1 = 0 then (if c.val = a1.val then -(1 / 2 : ℝ) else 1 / 32)
         else if c.val = 1 then -(1 / 16) else 0) *
        (if j1 = 0 then (if c.val = b1.val then -(1 / 2 : ℝ) else 1 / 32)
         else if c.val = 1 then -(1 / 16) else 0) :=
    (Fintype.sum_equiv (finCongr ctrlInputDim_openRoad) _ _ fun _ ↦ rfl).symm
  rw [hsum]
  fin_cases i1 <;> fin_cases a1 <;> fin_cases j1 <;> fin_cases b1 <;>
    · rw [Fin.sum_univ_two]
      simp

private lemma openRoadWitness_YBd :
    openRoadWitnessY * distMatrix 2 = Matrix.of fun ia : Fin 2 × Fin 2 ↦ fun j : Fin 2 ↦
      if ia.1 = j then
        (if ia.1 = 0 then (if ia.2 = 1 then (100 : ℝ) else 0)
         else if ia.2 = 0 then -100 else 100)
      else 0 := by
  ext ⟨i, a⟩ j
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, openRoadWitnessY_apply]

private lemma openRoadWitness_S11_eq :
    -(diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then (-(1 : ℝ)) else -(1 / 8 : ℝ)) -
      ((100 ^ 2 : ℝ)⁻¹ • (distMatrix 2 * (distMatrix 2)ᵀ) +
        (openRoadWitnessX * openRoadWitnessXᵀ + openRoadWitnessChatᵀ * openRoadWitnessChat)) =
      Matrix.of fun ia jb ↦ witnessS11Entry ia.1.val ia.2.val jb.1.val jb.2.val := by
  rw [openRoadWitness_Chat_mul]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      openRoadWitnessX_apply, witnessS11Entry] <;> norm_num

private lemma openRoadWitness_S12_eq :
    -(0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
      ((100 ^ 2 : ℝ)⁻¹ • (distMatrix 2 * (openRoadWitnessY * distMatrix 2)ᵀ) + openRoadWitnessX) =
      Matrix.of fun ia jb ↦ witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val := by
  rw [openRoadWitness_YBd]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.of_apply, openRoadWitnessX_apply, witnessS12Entry] <;>
    norm_num

private lemma openRoadWitness_S22_eq :
    -(diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then (-(100 : ℝ)) else -(200 : ℝ)) -
      ((100 ^ 2 : ℝ)⁻¹ •
        ((openRoadWitnessY * distMatrix 2) * (openRoadWitnessY * distMatrix 2)ᵀ) + 1) =
      Matrix.of fun ia jb ↦ witnessS22Entry ia.1.val ia.2.val jb.1.val jb.2.val := by
  rw [openRoadWitness_YBd]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.of_apply, witnessS22Entry] <;> norm_num

lemma openRoadWitness_schur_eq :
    let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
    let B := inputMatrix .openRoad 2
    let C := cavObsMatrix 2
    let Bd := distMatrix 2
    let Cz := perfStateMatrix .openRoad 2 (unitPerfWeights .openRoad)
    let Dz := perfInputMatrix .openRoad 2 (unitPerfWeights .openRoad)
    let X := openRoadWitnessX
    let Y := openRoadWitnessY
    let Ahat := openRoadWitnessAhat
    let Bhat := openRoadWitnessBhat
    let Chat := openRoadWitnessChat
    let M11 := A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ
    let M12 := Ahatᵀ + A
    let M22 := Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ
    let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
    let At := -(fromBlocks M11 M12 M12ᵀ M22)
    let Bt := -(fromBlocks Bd M14 (Y * Bd) Czᵀ)
    let Dt : Matrix (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)))
        (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))) ℝ :=
      fromBlocks ((100 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 1
    At - Bt * Dt⁻¹ * Btᵀ = openRoadWitnessSchur := by
  intro A B C Bd Cz Dz X Y Ahat Bhat Chat M11 M12 M22 M14 At Bt Dt
  have hDinv : Dt⁻¹ = fromBlocks (((100 ^ 2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      (1 : Matrix ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))
        ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Dt]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      smul_zero]
    rw [show (100 ^ 2 : ℝ)⁻¹ * (100 ^ 2) = 1 by norm_num, one_smul, Matrix.fromBlocks_one]
  have hprod : Bt * Dt⁻¹ * Btᵀ =
      fromBlocks
        ((100 ^ 2 : ℝ)⁻¹ • (Bd * Bdᵀ) + M14 * M14ᵀ)
        ((100 ^ 2 : ℝ)⁻¹ • (Bd * (Y * Bd)ᵀ) + M14 * Cz)
        ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * Bdᵀ) + Czᵀ * M14ᵀ)
        ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * (Y * Bd)ᵀ) + Czᵀ * Cz) := by
    rw [hDinv]
    dsimp only [Bt]
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;>
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
  have hsub : At - Bt * Dt⁻¹ * Btᵀ =
      fromBlocks
        (-M11 - ((100 ^ 2 : ℝ)⁻¹ • (Bd * Bdᵀ) + M14 * M14ᵀ))
        (-M12 - ((100 ^ 2 : ℝ)⁻¹ • (Bd * (Y * Bd)ᵀ) + M14 * Cz))
        (-M12ᵀ - ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * Bdᵀ) + Czᵀ * M14ᵀ))
        (-M22 - ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * (Y * Bd)ᵀ) + Czᵀ * Cz)) := by
    rw [hprod]
    dsimp only [At]
    rw [Matrix.fromBlocks_neg]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  have hM11_val : M11 =
      diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then -(1 : ℝ) else -(1 / 8 : ℝ) :=
    openRoadWitness_M11
  have hM12_val : M12 = 0 := openRoadWitness_M12
  have hM22_val : M22 =
      diagonal fun ia : Fin 2 × Fin 2 ↦ if ia.1 = 0 then -(100 : ℝ) else -(200 : ℝ) :=
    openRoadWitness_M22
  rw [hsub, hM11_val, hM12_val, hM22_val, openRoadWitnessSchur]
  have hCz_apply : ∀ (i : (Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)) (jb : Fin 2 × Fin 2),
      Cz i jb = match i with
        | Sum.inl ia => if ia = jb then 1 else 0
        | Sum.inr _ => 0 := by
    intro i ⟨j, b⟩
    rcases i with ⟨i, a⟩ | c
    · fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> simp [Cz] <;> rfl
    · simp [Cz]; rfl
  have hDz_apply : ∀ (i : (Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))
      (c : Fin (ctrlInputDim .openRoad)),
      Dz i c = match i with
        | Sum.inl _ => 0
        | Sum.inr c' => if c' = c then 1 else 0 := by
    intro i c₂
    rcases i with ⟨i, a⟩ | c₁
    · simp [Dz]; rfl
    · simp [Dz]; rfl
  have hM14 : M14 = fromCols X Chatᵀ := by
    ext ia j
    dsimp only [M14]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [fromCols, Matrix.of_apply, Matrix.transpose_apply, hCz_apply, hDz_apply]
    rcases j with jb | c
    · dsimp only [Sum.elim]; simp
    · dsimp only [Sum.elim]
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, mul_one]; rfl
      · intro b _ hbc; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbc.symm, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ c) hc
  have hM14_mul : M14 * M14ᵀ = X * Xᵀ + Chatᵀ * Chat := by
    ext ia jb
    rw [hM14, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    dsimp only [fromCols, Matrix.transpose_apply]
    rfl
  have hCz_mul : Czᵀ * Cz = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext ia jb
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, hCz_apply, Matrix.one_apply]
    simp [eq_comm]
  have hM14_Cz : M14 * Cz = X := by
    ext ia jb
    rw [hM14, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [fromCols, Matrix.of_apply, hCz_apply]
    dsimp only [Sum.elim]
    simp
  have hCzT_M14T : Czᵀ * M14ᵀ = Xᵀ := by
    calc
      Czᵀ * M14ᵀ = (M14 * Cz)ᵀ := by rw [Matrix.transpose_mul]
      _ = Xᵀ := by rw [hM14_Cz]
  have h21 : -(0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ -
      ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * Bdᵀ) + Xᵀ) =
      (Matrix.of fun ia jb ↦ witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val)ᵀ := by
    calc
      -(0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ -
          ((100 ^ 2 : ℝ)⁻¹ • ((Y * Bd) * Bdᵀ) + Xᵀ) =
          (-(0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
            ((100 ^ 2 : ℝ)⁻¹ • (Bd * (Y * Bd)ᵀ) + X))ᵀ := by
        simp [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_add]
      _ = (Matrix.of fun ia jb ↦ witnessS12Entry ia.1.val ia.2.val jb.1.val jb.2.val)ᵀ := by
        rw [openRoadWitness_S12_eq]
  rw [hM14_mul, hCz_mul, hM14_Cz, hCzT_M14T, openRoadWitness_S11_eq, openRoadWitness_S12_eq,
    h21, openRoadWitness_S22_eq]

/-- **Open-road LMI `(29)` non-vacuity**: On the `2`-vehicle open-road model
`unitMixedTrafficParams 2` with `unitPerfWeights .openRoad` and CAV-only measurements
`cavObsMatrix 2`, the nominal coupling matrix `(nomCouplingMatrix X Y).PosDef` and strict
$H_\infty$ LMI `(-nomLmiMatrix ... (100 ^ 2)).PosDef` are jointly satisfiable. -/
theorem nominal_openRoad_nonvacuity :
    let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
    let B := inputMatrix .openRoad 2
    let C := cavObsMatrix 2
    let Bd := distMatrix 2
    let Cz := perfStateMatrix .openRoad 2 (unitPerfWeights .openRoad)
    let Dz := perfInputMatrix .openRoad 2 (unitPerfWeights .openRoad)
    ∃ (X Y Ahat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (Bhat : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ)
      (Chat : Matrix (Fin (ctrlInputDim .openRoad)) (Fin 2 × Fin 2) ℝ)
      (γ : ℝ),
      0 < γ ∧
        (nomCouplingMatrix X Y).PosDef ∧
        (-nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (γ ^ 2)).PosDef := by
  refine ⟨openRoadWitnessX, openRoadWitnessY, openRoadWitnessAhat,
    openRoadWitnessBhat, openRoadWitnessChat, 100, by norm_num,
    openRoadWitness_coupling_posDef, ?_⟩
  let A := stateMatrix .openRoad (unitMixedTrafficParams 2)
  let B := inputMatrix .openRoad 2
  let C := cavObsMatrix 2
  let Bd := distMatrix 2
  let Cz := perfStateMatrix .openRoad 2 (unitPerfWeights .openRoad)
  let Dz := perfInputMatrix .openRoad 2 (unitPerfWeights .openRoad)
  let X := openRoadWitnessX
  let Y := openRoadWitnessY
  let Ahat := openRoadWitnessAhat
  let Bhat := openRoadWitnessBhat
  let Chat := openRoadWitnessChat
  let M11 := A * X + X * Aᵀ + B * Chat + Chatᵀ * Bᵀ
  let M12 := Ahatᵀ + A
  let M22 := Aᵀ * Y + Y * A + Bhat * C + Cᵀ * Bhatᵀ
  let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
  let At := -(fromBlocks M11 M12 M12ᵀ M22)
  let Bt := -(fromBlocks Bd M14 (Y * Bd) Czᵀ)
  let Dt : Matrix (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)))
      (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))) ℝ :=
    fromBlocks ((100 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 1
  have hXsymm : Xᵀ = X := by
    ext ⟨i1, a1⟩ ⟨j1, b1⟩
    fin_cases i1 <;> fin_cases a1 <;> fin_cases j1 <;> fin_cases b1 <;>
      simp [X, openRoadWitnessX_apply]
  have hYsymm : Yᵀ = Y := by
    ext ⟨i1, a1⟩ ⟨j1, b1⟩
    fin_cases i1 <;> fin_cases a1 <;> fin_cases j1 <;> fin_cases b1 <;>
      simp [Y, openRoadWitnessY_apply]
  have hneg : -nomLmiMatrix A B C Bd Cz Dz X Y Ahat Bhat Chat (100 ^ 2) =
      fromBlocks At Bt Btᵀ Dt := by
    rw [nomLmiMatrix_def, Matrix.fromBlocks_neg]
    have hD : -(fromBlocks (-((100 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0
        (-(1 : Matrix ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))
          ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)) ℝ))) = Dt := by
      dsimp only [Dt]
      rw [Matrix.fromBlocks_neg]
      simp only [neg_zero, neg_neg]
    have hB : -(fromBlocks Bd (X * Czᵀ + Chatᵀ * Dzᵀ) (Y * Bd) Czᵀ) = Bt := rfl
    have hC : -(fromBlocks Bdᵀ (Bdᵀ * Y) (Cz * X + Dz * Chat) Cz) = Btᵀ := by
      dsimp only [Bt]
      rw [Matrix.transpose_neg, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_neg]
      congr 1
      · simp [Matrix.transpose_mul, hYsymm]
      · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose,
          hXsymm]
    rw [hB, hC, hD]
  have hDt : Dt.PosDef := (posDef_fromBlocks_diag _ _).mpr
    ⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one⟩
  have hSchur_symm : openRoadWitnessSchur.IsSymm := by
    ext i j
    rcases i with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases j with ⟨j, b⟩ | ⟨j, b⟩ <;>
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [openRoadWitnessSchur_apply_inl_inl, openRoadWitnessSchur_apply_inl_inr,
        openRoadWitnessSchur_apply_inr_inl, openRoadWitnessSchur_apply_inr_inr,
        witnessS11Entry, witnessS12Entry, witnessS22Entry]
  have hSchur : openRoadWitnessSchur.PosDef := by
    refine posDef_of_scaled_strictDiagDom openRoadWitnessSchur hSchur_symm
      (Sum.elim (fun _ ↦ 16) (fun _ ↦ 1)) ?_ ?_
    · intro k; rcases k with k | k <;> norm_num
    · intro k
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      rcases k with ⟨i, a⟩ | ⟨i, a⟩ <;> fin_cases i <;> fin_cases a <;>
        simp [Fin.sum_univ_two, openRoadWitnessSchur_apply_inl_inl,
          openRoadWitnessSchur_apply_inl_inr, openRoadWitnessSchur_apply_inr_inl,
          openRoadWitnessSchur_apply_inr_inr, witnessS11Entry, witnessS12Entry,
          witnessS22Entry] <;> norm_num
  rw [hneg, posDef_fromBlocks₂₂ At Bt hDt, openRoadWitness_schur_eq]
  exact hSchur

end Papers.arxiv_2107_13216
