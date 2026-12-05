module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.JacobiEndpointLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2110_15913.JacobiRightLimits

/-!
# Normalized Left-Endpoint Jacobi Fundamental System `φ₀, θ₀`

This module formalizes under standard Lean axioms the normalized left-endpoint Jacobi fundamental
system `φ_{0,α,β}(z, ·)` and `θ_{0,α,β}(z, ·)`, their Jacobi ODE, Carathéodory
`IsSLQuasiSol` structure, entireness and Schwarz conjugation symmetry in `z`, Wronskian
`W(θ₀, φ₀) = 1`, left-endpoint boundary values `(0, 1)` and `(1, 0)`, and right-endpoint
boundary values at `x = +1`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 6 (`(6.14)`,
  lines 1170–1180).

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 3. Normalized Left-Endpoint Solutions `φ_{0,α,β}` and `θ_{0,α,β}` -/

/-- Normalized left-endpoint Jacobi solution `φ_{0,α,β}(z, x)` satisfying
`φ̃_{0,α,β}(z, -1) = 0`, `φ̃'_{0,α,β}(z, -1) = 1` for `β ∈ (-1, 1)`. -/
@[expose] def jacobiPhi0 (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if β < 0 then -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * jacobiY2Neg α β z x
  else jacobiY1Neg α β z x

/-- Definitional unfolding of `jacobiPhi0`. -/
theorem jacobiPhi0_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiPhi0 α β z x =
      if β < 0 then -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * jacobiY2Neg α β z x
      else jacobiY1Neg α β z x := rfl

/-- Evaluation of `jacobiPhi0` for `β < 0`. -/
@[simp]
theorem jacobiPhi0_of_neg (α : ℝ) {β : ℝ} (hβ : β < 0) (z : ℂ) (x : ℝ) :
    jacobiPhi0 α β z x = -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * jacobiY2Neg α β z x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hβ h

/-- Evaluation of `jacobiPhi0` for `0 ≤ β`. -/
@[simp]
theorem jacobiPhi0_of_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℂ) (x : ℝ) :
    jacobiPhi0 α β z x = jacobiY1Neg α β z x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hβ.not_gt

/-- Normalized left-endpoint Jacobi solution `θ_{0,α,β}(z, x)` satisfying
`θ̃_{0,α,β}(z, -1) = 1`, `θ̃'_{0,α,β}(z, -1) = 0` for `β ∈ (-1, 1)`. -/
@[expose] def jacobiTheta0 (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if β < 0 then jacobiY1Neg α β z x
  else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiY2ZeroNeg α z x
  else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x

/-- Definitional unfolding of `jacobiTheta0`. -/
theorem jacobiTheta0_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiTheta0 α β z x =
      if β < 0 then jacobiY1Neg α β z x
      else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiY2ZeroNeg α z x
      else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x := rfl

/-- Evaluation of `jacobiTheta0` for `β < 0`. -/
@[simp]
theorem jacobiTheta0_of_neg (α : ℝ) {β : ℝ} (hβ : β < 0) (z : ℂ) (x : ℝ) :
    jacobiTheta0 α β z x = jacobiY1Neg α β z x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hβ h

/-- Evaluation of `jacobiTheta0` for `β = 0`. -/
@[simp]
theorem jacobiTheta0_zero (α : ℝ) (z : ℂ) (x : ℝ) :
    jacobiTheta0 α 0 z x = -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiY2ZeroNeg α z x := by
  simp [jacobiTheta0]

/-- Evaluation of `jacobiTheta0` for `0 < β`. -/
@[simp]
theorem jacobiTheta0_of_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) (z : ℂ) (x : ℝ) :
    jacobiTheta0 α β z x = (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x := by
  rw [jacobiTheta0_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne']

/-- `jacobiPhi0 α β z` is `C^∞` on `(-1, 1)`. -/
theorem contDiffOn_jacobiPhi0 (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiPhi0 α β z) (Set.Ioo (-1) 1) := by
  by_cases hβ : β < 0
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ z)]
    exact contDiffOn_const.mul (contDiffOn_jacobiY2Neg α β z)
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ) z)]
    exact contDiffOn_jacobiY1Neg α β z

/-- `jacobiTheta0 α β z` is `C^∞` on `(-1, 1)`. -/
theorem contDiffOn_jacobiTheta0 (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiTheta0 α β z) (Set.Ioo (-1) 1) := by
  by_cases hβ : β < 0
  · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ z)]
    exact contDiffOn_jacobiY1Neg α β z
  · by_cases hz : β = 0
    · subst hz
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z)]
      exact contDiffOn_const.mul (contDiffOn_jacobiY2ZeroNeg α z)
    · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α
          (lt_of_le_of_ne (not_lt.mp hβ) (Ne.symm hz)) z)]
      exact contDiffOn_const.mul (contDiffOn_jacobiY2Neg α β z)

private lemma jacobiDiffExpr_const_mul (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ c * y t) x = c * jacobiDiffExpr α β y x := by
  have hd : deriv (fun t ↦ c * y t) = fun t ↦ c * deriv y t :=
    funext fun t ↦ deriv_const_mul_field c
  rw [jacobiDiffExpr_apply, jacobiDiffExpr_apply, hd, deriv_const_mul_field]
  dsimp only
  ring

/-- `jacobiPhi0 α β z` solves `(τ_{α,β} - z) y = 0` on `(-1, 1)`. -/
theorem jacobiDiffExpr_jacobiPhi0 (α β : ℝ) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiPhi0 α β z) x = z * jacobiPhi0 α β z x := by
  by_cases hβ0 : β < 0
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z)]
    rw [jacobiDiffExpr_const_mul,
      jacobiDiffExpr_jacobiY2Neg α (Or.inr fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
        z hx]
    ring
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ0) z),
      jacobiDiffExpr_jacobiY1Neg α (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) z hx]

/-- `jacobiTheta0 α β z` solves `(τ_{α,β} - z) y = 0` on `(-1, 1)` for `β ∈ (-1, 1)`. -/
theorem jacobiDiffExpr_jacobiTheta0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β (jacobiTheta0 α β z) x = z * jacobiTheta0 α β z x := by
  by_cases hβ0 : β < 0
  · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z),
      jacobiDiffExpr_jacobiY1Neg α (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n]) z hx]
  · by_cases hz : β = 0
    · subst hz
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        jacobiDiffExpr_const_mul, jacobiDiffExpr_jacobiY2ZeroNeg α z hx]
      ring
    · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α
          (lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)) z), jacobiDiffExpr_const_mul,
        jacobiDiffExpr_jacobiY2Neg α
          (Or.inr fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) z hx]
      ring

/-- Carathéodory quasi-solution witness for `jacobiPhi0 α β z`. -/
theorem isSLQuasiSol_jacobiPhi0 (α β : ℝ) (z : ℂ) :
    IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiPhi0 α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiPhi0 α β z) x)
      (fun x ↦ z * jacobiPhi0 α β z x) :=
  isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiPhi0 α β z).of_le le_top) fun _ hx ↦
    jacobiDiffExpr_jacobiPhi0 α β z hx

/-- Carathéodory quasi-solution witness for `jacobiTheta0 α β z` when `β ∈ (-1, 1)`. -/
theorem isSLQuasiSol_jacobiTheta0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiTheta0 α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiTheta0 α β z) x)
      (fun x ↦ z * jacobiTheta0 α β z x) :=
  isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiTheta0 α β z).of_le le_top) fun _ hx ↦
    jacobiDiffExpr_jacobiTheta0 α hβ z hx

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiPhi0 α β z x` is entire on `ℂ`. -/
theorem differentiable_jacobiPhi0 (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiPhi0 α β z x) := by
  by_cases hβ : β < 0
  · simp_rw [jacobiPhi0_of_neg α hβ]
    exact (differentiable_jacobiY2Neg α β hx).const_mul _
  · simp_rw [jacobiPhi0_of_nonneg α (not_lt.mp hβ)]
    exact differentiable_jacobiY1Neg α β hx

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiTheta0 α β z x` is entire on `ℂ`. -/
theorem differentiable_jacobiTheta0 (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiTheta0 α β z x) := by
  by_cases hβ : β < 0
  · simp_rw [jacobiTheta0_of_neg α hβ]
    exact differentiable_jacobiY1Neg α β hx
  · by_cases hz : β = 0
    · subst hz; simp_rw [jacobiTheta0_zero]
      exact (differentiable_jacobiY2ZeroNeg α hx).const_mul _
    · simp_rw [jacobiTheta0_of_pos α (lt_of_le_of_ne (not_lt.mp hβ) (Ne.symm hz))]
      exact (differentiable_jacobiY2Neg α β hx).const_mul _

/-- Schwarz conjugation symmetry `conj (jacobiPhi0 α β z x) = jacobiPhi0 α β (conj z) x`. -/
theorem conj_jacobiPhi0 (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiPhi0 α β z x) = jacobiPhi0 α β (conj z) x := by
  have h2c : conj ((2 : ℂ) ^ (-((α : ℂ) + 1))) = (2 : ℂ) ^ (-((α : ℂ) + 1)) := by
    rw [show -((α : ℂ) + 1) = ((-α - 1 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow two_pos.le, Complex.conj_ofReal]
  by_cases hβ : β < 0
  · rw [jacobiPhi0_of_neg α hβ, jacobiPhi0_of_neg α hβ, map_mul, map_neg, map_mul, map_inv₀,
      Complex.conj_ofReal, h2c, conj_jacobiY2Neg α β z hx]
  · rw [jacobiPhi0_of_nonneg α (not_lt.mp hβ), jacobiPhi0_of_nonneg α (not_lt.mp hβ),
      conj_jacobiY1Neg α β z hx]

/-- Schwarz conjugation symmetry `conj (jacobiTheta0 α β z x) = jacobiTheta0 α β (conj z) x`. -/
theorem conj_jacobiTheta0 (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiTheta0 α β z x) = jacobiTheta0 α β (conj z) x := by
  have h2c : conj ((2 : ℂ) ^ (-((α : ℂ) + 1))) = (2 : ℂ) ^ (-((α : ℂ) + 1)) := by
    rw [show -((α : ℂ) + 1) = ((-α - 1 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow two_pos.le, Complex.conj_ofReal]
  by_cases hβ : β < 0
  · rw [jacobiTheta0_of_neg α hβ, jacobiTheta0_of_neg α hβ, conj_jacobiY1Neg α β z hx]
  · by_cases hz : β = 0
    · subst hz
      rw [jacobiTheta0_zero, jacobiTheta0_zero, map_mul, map_neg, h2c,
        conj_jacobiY2ZeroNeg α z hx]
    · have hβp := lt_of_le_of_ne (not_lt.mp hβ) (Ne.symm hz)
      rw [jacobiTheta0_of_pos α hβp, jacobiTheta0_of_pos α hβp, map_mul, map_mul, map_inv₀,
        Complex.conj_ofReal, h2c, conj_jacobiY2Neg α β z hx]

/-- Normalized Wronskian `W(θ_{0,α,β}(z), φ_{0,α,β}(z))(x) = 1` on `(-1, 1)` for
`β ∈ (-1, 1)`. -/
theorem wronskian_jacobiTheta0_jacobiPhi0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (jacobiP α β x : ℂ) *
        (jacobiTheta0 α β z x * deriv (jacobiPhi0 α β z) x -
          deriv (jacobiTheta0 α β z) x * jacobiPhi0 α β z x) = 1 := by
  have h2 : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  have hP : (jacobiP α β x : ℂ) =
      ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [jacobiP_apply, Complex.ofReal_mul, Complex.ofReal_cpow h1x, Complex.ofReal_cpow hx1]
    push_cast; rfl
  by_cases hβ0 : β < 0
  · have hβ_ne : β ≠ 0 := hβ0.ne
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_ne
    have hW := wronskian_jacobiY1Neg_jacobiY2Neg α hβ_ne
      (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n])
      (fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) z hx
    rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z),
      show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z),
      deriv_const_mul_field, hP]
    calc ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
          (jacobiY1Neg α β z x * (-((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            deriv (jacobiY2Neg α β z) x) -
            deriv (jacobiY1Neg α β z) x * (-((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
              jacobiY2Neg α β z x))
        = -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
              (jacobiY1Neg α β z x * deriv (jacobiY2Neg α β z) x -
                deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x)) := by ring
      _ = -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) := by rw [hW]
      _ = ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
            ((β : ℂ)⁻¹ * (β : ℂ)) := by ring
      _ = 1 := by rw [h2, inv_mul_cancel₀ hβc, mul_one]
  · by_cases hz : β = 0
    · subst hz
      have hW := wronskian_jacobiY1Neg_jacobiY2ZeroNeg α z hx
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        show jacobiPhi0 α 0 z = _ from funext (jacobiPhi0_of_nonneg α le_rfl z),
        deriv_const_mul_field, hP, Complex.ofReal_zero, zero_add, Complex.cpow_one]
      calc ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) *
            (-(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiY2ZeroNeg α z x * deriv (jacobiY1Neg α 0 z) x -
              -(2 : ℂ) ^ (-((α : ℂ) + 1)) * deriv (jacobiY2ZeroNeg α z) x *
                jacobiY1Neg α 0 z x)
          = (2 : ℂ) ^ (-((α : ℂ) + 1)) *
              (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) *
                (jacobiY1Neg α 0 z x * deriv (jacobiY2ZeroNeg α z) x -
                  deriv (jacobiY1Neg α 0 z) x * jacobiY2ZeroNeg α z x)) := by ring
        _ = (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) := by rw [hW]
        _ = 1 := h2
    · have hβ_pos : 0 < β := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
      have hW := wronskian_jacobiY1Neg_jacobiY2Neg α hβ_pos.ne'
        (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n])
        (fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) z hx
      rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α hβ_pos z),
        show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α hβ_pos.le z),
        deriv_const_mul_field, hP]
      calc ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
            ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x *
                deriv (jacobiY1Neg α β z) x -
              (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * deriv (jacobiY2Neg α β z) x *
                jacobiY1Neg α β z x)
          = -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
              (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
                (jacobiY1Neg α β z x * deriv (jacobiY2Neg α β z) x -
                  deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x)) := by ring
        _ = -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
              (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) := by rw [hW]
        _ = ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) := by ring
        _ = 1 := by rw [h2, inv_mul_cancel₀ hβc, mul_one]

private lemma jacobiWronskIntegrandNeg_smul (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) :
    jacobiWronskIntegrandNeg α β (fun t ↦ c * y t) = fun x ↦ c * jacobiWronskIntegrandNeg α β y x :=
  funext fun x ↦ by simp [jacobiWronskIntegrandNeg_apply, deriv_const_mul_field]; ring

private lemma jacobiWronskPrimeIntegrandNeg_smul (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) :
    jacobiWronskPrimeIntegrandNeg α β (fun t ↦ c * y t) =
      fun x ↦ c * jacobiWronskPrimeIntegrandNeg α β y x :=
  funext fun x ↦ by simp [jacobiWronskPrimeIntegrandNeg_apply, deriv_const_mul_field]; ring

private lemma jacobiWronskIntegrandPos_smul (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) :
    jacobiWronskIntegrandPos α β (fun t ↦ c * y t) = fun x ↦ c * jacobiWronskIntegrandPos α β y x :=
  funext fun x ↦ by simp [jacobiWronskIntegrandPos_apply, deriv_const_mul_field]; ring

private lemma jacobiWronskPrimeIntegrandPos_smul (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) :
    jacobiWronskPrimeIntegrandPos α β (fun t ↦ c * y t) =
      fun x ↦ c * jacobiWronskPrimeIntegrandPos α β y x :=
  funext fun x ↦ by simp [jacobiWronskPrimeIntegrandPos_apply, deriv_const_mul_field]; ring

/-- Left-endpoint normalization: `φ̃_{0,α,β}(z, -1) = 0`. -/
theorem tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    Tendsto (jacobiWronskIntegrandNeg α β (jacobiPhi0 α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  by_cases hβ0 : β < 0
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z),
      jacobiWronskIntegrandNeg_smul]
    have ht := (tendsto_const_nhds (x := -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹))).mul
      (by simpa only [hβ0, ↓reduceIte] using tendsto_jacobiWronskIntegrandNeg_jacobiY2Neg α hβ z)
    rwa [mul_zero] at ht
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ0) z)]
    simpa only [hβ0, ↓reduceIte] using tendsto_jacobiWronskIntegrandNeg_jacobiY1Neg α hβ z

/-- Left-endpoint value `jacobiWronskTildeNeg α β (jacobiPhi0 α β z) = 0`. -/
theorem jacobiWronskTildeNeg_jacobiPhi0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildeNeg α β (jacobiPhi0 α β z) = 0 :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 α hβ z)

/-- Left-endpoint normalization: `φ̃'_{0,α,β}(z, -1) = 1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandNeg α β (jacobiPhi0 α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  by_cases hβ0 : β < 0
  · have h2 : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne
    rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z),
      jacobiWronskPrimeIntegrandNeg_smul]
    have ht := tendsto_const_nhds (x := -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)).mul
      (by simpa only [hβ0, ↓reduceIte] using
        tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2Neg α hβ z)
    rwa [show -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
        (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) = 1 by
      calc _ = ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
            ((β : ℂ)⁻¹ * (β : ℂ)) := by ring
        _ = 1 := by rw [h2, inv_mul_cancel₀ hβc, mul_one]] at ht
  · rw [show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ0) z)]
    simpa only [hβ0, ↓reduceIte] using tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY1Neg α hβ z

/-- Left-endpoint derivative `jacobiWronskTildePrimeNeg α β (jacobiPhi0 α β z) = 1`. -/
theorem jacobiWronskTildePrimeNeg_jacobiPhi0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimeNeg α β (jacobiPhi0 α β z) = 1 :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 α hβ z)

/-- Left-endpoint normalization: `θ̃_{0,α,β}(z, -1) = 1`. -/
theorem tendsto_jacobiWronskIntegrandNeg_jacobiTheta0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    Tendsto (jacobiWronskIntegrandNeg α β (jacobiTheta0 α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  have h2 : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  by_cases hβ0 : β < 0
  · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z)]
    simpa only [hβ0, ↓reduceIte] using tendsto_jacobiWronskIntegrandNeg_jacobiY1Neg α hβ z
  · by_cases hz : β = 0
    · subst hz
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        jacobiWronskIntegrandNeg_smul]
      have ht := tendsto_const_nhds (x := -(2 : ℂ) ^ (-((α : ℂ) + 1))).mul
        (tendsto_jacobiWronskIntegrandNeg_jacobiY2ZeroNeg α z)
      rwa [neg_mul_neg, h2] at ht
    · have hβp := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβp.ne'
      rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α hβp z),
        jacobiWronskIntegrandNeg_smul]
      have ht := tendsto_const_nhds (x := (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹).mul
        (by simpa only [hβ0, hz, ↓reduceIte] using
          tendsto_jacobiWronskIntegrandNeg_jacobiY2Neg α hβ z)
      rwa [show ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
          ((β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) = 1 by
        calc _ = ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) := by ring
          _ = 1 := by rw [h2, inv_mul_cancel₀ hβc, mul_one]] at ht

/-- Left-endpoint value `jacobiWronskTildeNeg α β (jacobiTheta0 α β z) = 1`. -/
theorem jacobiWronskTildeNeg_jacobiTheta0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildeNeg α β (jacobiTheta0 α β z) = 1 :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_jacobiTheta0 α hβ z)

/-- Left-endpoint normalization: `θ̃'_{0,α,β}(z, -1) = 0`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_jacobiTheta0 (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandNeg α β (jacobiTheta0 α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  by_cases hβ0 : β < 0
  · rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z)]
    simpa only [hβ0, ↓reduceIte] using tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY1Neg α hβ z
  · by_cases hz : β = 0
    · subst hz
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        jacobiWronskPrimeIntegrandNeg_smul]
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := -(2 : ℂ) ^ (-((α : ℂ) + 1)))).mul
          (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2ZeroNeg α z)
    · have hβp := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      rw [show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α hβp z),
        jacobiWronskPrimeIntegrandNeg_smul]
      have ht := (tendsto_const_nhds (x := (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)).mul (by
        simpa only [hβ0, ↓reduceIte] using
          tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2Neg α hβ z)
      rwa [mul_zero] at ht

/-- Left-endpoint derivative `jacobiWronskTildePrimeNeg α β (jacobiTheta0 α β z) = 0`. -/
theorem jacobiWronskTildePrimeNeg_jacobiTheta0 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimeNeg α β (jacobiTheta0 α β z) = 0 :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiTheta0 α hβ z)

/-- Right-endpoint generalized boundary limit of `jacobiPhi0 α β z` at `x = +1` for
`α, β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiPhi0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos α β (jacobiPhi0 α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if β < 0 then
          -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * jacobiWronskTildePos α β (jacobiY2Neg α β z)
        else jacobiWronskTildePos α β (jacobiY1Neg α β z))) := by
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h,
      show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z),
      jacobiWronskIntegrandPos_smul, jacobiWronskTildePos_jacobiY2Neg hα hβ hβ0.ne z]
    exact tendsto_const_nhds.mul (tendsto_jacobiWronskIntegrandPos_jacobiY2Neg hα hβ hβ0.ne z)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0,
      show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ0) z),
      jacobiWronskTildePos_jacobiY1Neg hα hβ z]
    exact tendsto_jacobiWronskIntegrandPos_jacobiY1Neg hα hβ z

/-- Right-endpoint generalized boundary value `jacobiWronskTildePos` of `jacobiPhi0 α β z`. -/
theorem jacobiWronskTildePos_jacobiPhi0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiPhi0 α β z) =
      if β < 0 then
        -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * jacobiWronskTildePos α β (jacobiY2Neg α β z)
      else jacobiWronskTildePos α β (jacobiY1Neg α β z) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiPhi0 hα hβ z)

/-- Right-endpoint generalized derivative limit of `jacobiPhi0 α β z` at `x = +1` for
`α, β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiPhi0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiPhi0 α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if β < 0 then
          -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            jacobiWronskTildePrimePos α β (jacobiY2Neg α β z)
        else jacobiWronskTildePrimePos α β (jacobiY1Neg α β z))) := by
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h,
      show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_neg α hβ0 z),
      jacobiWronskPrimeIntegrandPos_smul, jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβ0.ne z]
    exact tendsto_const_nhds.mul
      (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Neg hα hβ hβ0.ne z)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0,
      show jacobiPhi0 α β z = _ from funext (jacobiPhi0_of_nonneg α (not_lt.mp hβ0) z),
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ z]
    exact tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Neg hα hβ z

/-- Right-endpoint generalized derivative `jacobiWronskTildePrimePos` of `jacobiPhi0 α β z`. -/
theorem jacobiWronskTildePrimePos_jacobiPhi0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiPhi0 α β z) =
      if β < 0 then
        -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
          jacobiWronskTildePrimePos α β (jacobiY2Neg α β z)
      else jacobiWronskTildePrimePos α β (jacobiY1Neg α β z) :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiPhi0 hα hβ z)

/-- Right-endpoint generalized boundary limit of `jacobiTheta0 α β z` at `x = +1` for
`α, β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiTheta0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos α β (jacobiTheta0 α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if β < 0 then jacobiWronskTildePos α β (jacobiY1Neg α β z)
        else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiWronskTildePos α 0
            (jacobiY2ZeroNeg α z)
        else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
            jacobiWronskTildePos α β (jacobiY2Neg α β z))) := by
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h,
      show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z),
      jacobiWronskTildePos_jacobiY1Neg hα hβ z]
    exact tendsto_jacobiWronskIntegrandPos_jacobiY1Neg hα hβ z
  · by_cases hz : β = 0
    · subst hz; simp only [lt_irrefl, ↓reduceIte]
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        jacobiWronskIntegrandPos_smul, jacobiWronskTildePos_jacobiY2ZeroNeg hα z]
      exact tendsto_const_nhds.mul (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroNeg hα z)
    · have hβp := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
        show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α hβp z),
        jacobiWronskIntegrandPos_smul, jacobiWronskTildePos_jacobiY2Neg hα hβ hβp.ne' z]
      exact tendsto_const_nhds.mul
        (tendsto_jacobiWronskIntegrandPos_jacobiY2Neg hα hβ hβp.ne' z)

/-- Right-endpoint generalized boundary value `jacobiWronskTildePos` of `jacobiTheta0 α β z`. -/
theorem jacobiWronskTildePos_jacobiTheta0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiTheta0 α β z) =
      if β < 0 then jacobiWronskTildePos α β (jacobiY1Neg α β z)
      else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiWronskTildePos α 0
          (jacobiY2ZeroNeg α z)
      else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          jacobiWronskTildePos α β (jacobiY2Neg α β z) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiTheta0 hα hβ z)

/-- Right-endpoint generalized derivative limit of `jacobiTheta0 α β z` at `x = +1` for
`α, β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiTheta0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiTheta0 α β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (if β < 0 then jacobiWronskTildePrimePos α β (jacobiY1Neg α β z)
        else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiWronskTildePrimePos α 0
            (jacobiY2ZeroNeg α z)
        else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
            jacobiWronskTildePrimePos α β (jacobiY2Neg α β z))) := by
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h,
      show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_neg α hβ0 z),
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ z]
    exact tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Neg hα hβ z
  · by_cases hz : β = 0
    · subst hz; simp only [lt_irrefl, ↓reduceIte]
      rw [show jacobiTheta0 α 0 z = _ from funext (jacobiTheta0_zero α z),
        jacobiWronskPrimeIntegrandPos_smul, jacobiWronskTildePrimePos_jacobiY2ZeroNeg hα z]
      exact tendsto_const_nhds.mul (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroNeg hα z)
    · have hβp := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
        show jacobiTheta0 α β z = _ from funext (jacobiTheta0_of_pos α hβp z),
        jacobiWronskPrimeIntegrandPos_smul, jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβp.ne' z]
      exact tendsto_const_nhds.mul
        (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Neg hα hβ hβp.ne' z)

/-- Right-endpoint generalized derivative `jacobiWronskTildePrimePos` of `jacobiTheta0 α β z`. -/
theorem jacobiWronskTildePrimePos_jacobiTheta0 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiTheta0 α β z) =
      if β < 0 then jacobiWronskTildePrimePos α β (jacobiY1Neg α β z)
      else if β = 0 then -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiWronskTildePrimePos α 0
          (jacobiY2ZeroNeg α z)
      else (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          jacobiWronskTildePrimePos α β (jacobiY2Neg α β z) :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiTheta0 hα hβ z)

end Papers.arxiv_2110_15913

end
