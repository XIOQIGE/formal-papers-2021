module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Papers.arxiv_2107_03847.HadamardOrder
public import Papers.arxiv_2107_03847.Preliminaries
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 3: Fixed-Point Existence and Linear Convergence Rate for the QBEH

This module formalizes Section 3 of Bo Yu, Ning Dong, and Qiong Tang, *"Existence of The Solution
to The Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical Systems"*
(`arXiv:2107.03847v1`), strictly inside `Papers.arxiv_2107_03847`:

1. **Fixed-point iteration scheme (`\eqref{fix}`)**: `qbehIterStep` and `qbehIterSeq` solving
   `A * X_{k+1} + X_{k+1} * Aᵀ = -(G * X_k * Gᵀ) ⊙ (F * X_k * Fᵀ) - M * X_k * Mᵀ - D` for a
   Hurwitz-stable matrix `A`.
2. **Monotone existence and maximality (Theorem 3.1, ``)**:
   `qbehIterSeq_monotone_invariants`, `tendsto_qbehIterSeq_solves_qbeh`, and
   `qbehIterSeq_limit_maximal`, showing that if `0 ≤ Z` with `0 ≤ Q(Z)` and `Z ≤ X₀` with
   `Q(X₀) ≤ 0`, then `X_k` decreases monotonically in the Loewner order (`X_{k+1} ≤ X_k`,
   `Z ≤ X_k`, `Q(X_k) ≤ 0`) to a positive semidefinite solution `XStar` of `Q(XStar) = 0`, which is
   maximal among all positive semidefinite solutions dominated by `X₀`.
3. **Fréchet derivative and R-linear convergence rate (Theorem 3.2, ``)**:
   `frechetQBEHOperator`, `iterFrechetDeriv`, `hasFDerivAt_qbehIterStep`,
   `gelfandRadius_eq_toReal_spectralRadius_complexify`, `limsup_rpow_norm_sub_le_gelfandRadius`,
   and `limsup_rpow_seminorm_sub_le_gelfandRadius`, proving that when `X_k → XStar` and the
   spectral radius `ρ(L⁻¹ M_{XStar}) < 1`, one has
   `limsup_{k → ∞} ‖X_k - XStar‖^(1/k) ≤ ρ(L⁻¹ M_{XStar}) < 1` for every matrix norm.

## Main declarations

- `Papers.arxiv_2107_03847.qbehIterStep`, `Papers.arxiv_2107_03847.qbehIterSeq`,
  `Papers.arxiv_2107_03847.continuousLyapunovMap_qbehIterStep`.
- `Papers.arxiv_2107_03847.qbehIterSeq_monotone_invariants`,
  `Papers.arxiv_2107_03847.tendsto_qbehIterSeq_solves_qbeh`,
  `Papers.arxiv_2107_03847.tendsto_qbehIterSeq_posDef_of_posDef`,
  `Papers.arxiv_2107_03847.qbehIterSeq_limit_maximal`,
  `Papers.arxiv_2107_03847.exists_qbeh_symmetric_sol_not_le_limit_fin_three`.
- `Papers.arxiv_2107_03847.frechetQBEHOperator`,
  `Papers.arxiv_2107_03847.iterFrechetDeriv`,
  `Papers.arxiv_2107_03847.hasFDerivAt_qbehIterStep`,
  `Papers.arxiv_2107_03847.gelfandRadius_eq_toReal_spectralRadius_complexify`,
  `Papers.arxiv_2107_03847.limsup_rpow_norm_sub_le_gelfandRadius`,
  `Papers.arxiv_2107_03847.limsup_rpow_seminorm_sub_le_gelfandRadius`,
  `Papers.arxiv_2107_03847.
    exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two`,
  `Papers.arxiv_2107_03847.exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one`.

## Source correspondence

- Section 3, iteration `\eqref{fix}` (lines 324–326): `qbehIterStep`, `qbehIterSeq`,
  `continuousLyapunovMap_qbehIterStep`.
- Section 3, Theorem 3.1 (``, lines 328–336): `qbehIterSeq_monotone_invariants`,
  `tendsto_qbehIterSeq_solves_qbeh`, `tendsto_qbehIterSeq_posDef_of_posDef`,
  `qbehIterSeq_limit_maximal`, `exists_qbeh_symmetric_sol_not_le_limit_fin_three`.
- Section 3, Theorem 3.2 (``, lines 378–386): `frechetQBEHOperator`,
  `iterFrechetDeriv`, `hasFDerivAt_qbehIterStep`,
  `gelfandRadius_eq_toReal_spectralRadius_complexify`, `limsup_rpow_norm_sub_le_gelfandRadius`,
  `limsup_rpow_seminorm_sub_le_gelfandRadius`,
  `exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two`,
  `exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one`.

## Formalization notes

- In Theorem 3.1(2) (``, line 334 of `arXiv:2107.03847v1`), maximality of $X^\ast$
  holds among positive semidefinite solutions (`0 ≤ Y`), rather than all symmetric solutions:
  `exists_qbeh_symmetric_sol_not_le_limit_fin_three` exhibits a `3 × 3` system satisfying all
  hypotheses of Theorem 3.1 where `X₀` upper-bounds every symmetric solution, yet an indefinite
  symmetric solution `Y` fails `Y ≤ XStar`.
- In Theorem 3.2 (``, lines 378–386 of `arXiv:2107.03847v1`), the statement requires
  `A` to be Hurwitz stable (so `L⁻¹` is well-defined; refuted for semi-stable `A` in
  `exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two`) and `X_k → XStar`
  (so the iterates enter the local basin of attraction of `XStar`; refuted on `Fin 1` without
  convergence in `exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one`).
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix Topology
open scoped Matrix MatrixOrder

/-! ### 1. Fixed-Point Iteration Scheme and Algebraic Difference Identities -/

section FixedPointIteration

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step `F(X) = L⁻¹(-(G * X * Gᵀ) ⊙ (F * X * Fᵀ) - M * X * Mᵀ - D)` of the fixed-point
iteration `\eqref{fix}` for a Hurwitz-stable matrix `A`. -/
noncomputable def qbehIterStep {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X : Matrix n n ℝ) : Matrix n n ℝ :=
  (continuousLyapunovEquiv hA).symm
    (-((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D)

private lemma qbehIterStep_def {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X : Matrix n n ℝ) :
    qbehIterStep hA G F M D X =
      (continuousLyapunovEquiv hA).symm
        (-((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D) := rfl

/-- Applying `continuousLyapunovMap A` to `qbehIterStep hA G F M D X` yields the right-hand side
of `\eqref{fix}`. -/
@[grind =]
theorem continuousLyapunovMap_qbehIterStep {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X : Matrix n n ℝ) :
    continuousLyapunovMap A (qbehIterStep hA G F M D X) =
      -((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D := by
  rw [qbehIterStep_def, continuousLyapunovMap_apply, ← continuousLyapunovEquiv_apply hA,
    (continuousLyapunovEquiv hA).apply_symm_apply]

/-- `X` is a fixed point of `qbehIterStep hA G F M D` if and only if `qbehResidual A G F M D X = 0`.
-/
theorem qbehIterStep_eq_self_iff {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X : Matrix n n ℝ) :
    qbehIterStep hA G F M D X = X ↔ qbehResidual A G F M D X = 0 := by
  constructor
  · intro hfix
    have hL := congrArg (continuousLyapunovMap A) hfix
    rw [continuousLyapunovMap_qbehIterStep, continuousLyapunovMap_apply] at hL
    rw [qbehResidual_def]
    calc
      A * X + X * Aᵀ + D + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)
        = (A * X + X * Aᵀ) - (-((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D) := by abel
      _ = 0 := sub_eq_zero.mpr hL.symm
  · intro hQ
    refine (continuousLyapunovEquiv hA).injective ?_
    rw [continuousLyapunovEquiv_apply hA (qbehIterStep hA G F M D X),
      continuousLyapunovEquiv_apply hA X,
      ← continuousLyapunovMap_apply A (qbehIterStep hA G F M D X),
      continuousLyapunovMap_qbehIterStep]
    rw [qbehResidual_def] at hQ
    calc
      -((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D
        = (A * X + X * Aᵀ) -
            (A * X + X * Aᵀ + D + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)) := by abel
      _ = A * X + X * Aᵀ := by rw [hQ, sub_zero]

/-- Continuity of `qbehIterStep hA G F M D` in `X`. -/
theorem continuous_qbehIterStep {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D : Matrix n n ℝ) :
    Continuous (qbehIterStep hA G F M D) := by
  have h1 : Continuous fun X : Matrix n n ℝ ↦
      -((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.neg_apply, hadamard_apply, Matrix.mul_apply]
    fun_prop
  have hfun : qbehIterStep hA G F M D = fun X ↦ (continuousLyapunovCLE hA).symm
      (-((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D) := by
    ext1 X
    rw [qbehIterStep_def, continuousLyapunovEquiv_symm_apply, continuousLyapunovCLE_symm_apply]
  rw [hfun]
  exact (continuousLyapunovCLE hA).symm.continuous.comp h1

/-- Fixed-point iterate sequence `X_0 = X₀`, `X_{k+1} = qbehIterStep hA G F M D X_k`. -/
noncomputable def qbehIterSeq {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => X₀
  | k + 1 => qbehIterStep hA G F M D (qbehIterSeq hA G F M D X₀ k)

@[simp]
theorem qbehIterSeq_zero {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X₀ : Matrix n n ℝ) :
    qbehIterSeq hA G F M D X₀ 0 = X₀ := by
  rw [qbehIterSeq]

@[simp]
theorem qbehIterSeq_succ {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X₀ : Matrix n n ℝ) (k : ℕ) :
    qbehIterSeq hA G F M D X₀ (k + 1) =
      qbehIterStep hA G F M D (qbehIterSeq hA G F M D X₀ k) := by
  rw [qbehIterSeq]

private lemma continuousLyapunovMap_qbehIterStep_sub_self {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M D X : Matrix n n ℝ) :
    continuousLyapunovMap A (qbehIterStep hA G F M D X - X) =
      -qbehResidual A G F M D X := by
  rw [map_sub, continuousLyapunovMap_qbehIterStep, continuousLyapunovMap_apply, qbehResidual_def]
  abel

private lemma continuousLyapunovMap_qbehIterStep_sub_anchor {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M D X Z : Matrix n n ℝ) :
    continuousLyapunovMap A (qbehIterStep hA G F M D X - Z) =
      -(((G * (X - Z) * Gᵀ) ⊙ (F * X * Fᵀ)) +
        ((G * Z * Gᵀ) ⊙ (F * (X - Z) * Fᵀ)) +
        M * (X - Z) * Mᵀ) - qbehResidual A G F M D Z := by
  have hhad :
      (G * X * Gᵀ) ⊙ (F * X * Fᵀ) - (G * Z * Gᵀ) ⊙ (F * Z * Fᵀ) =
        (G * (X - Z) * Gᵀ) ⊙ (F * X * Fᵀ) + (G * Z * Gᵀ) ⊙ (F * (X - Z) * Fᵀ) := by
    rw [hadamard_sub_hadamard]
    have hG : G * X * Gᵀ - G * Z * Gᵀ = G * (X - Z) * Gᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hF : F * X * Fᵀ - F * Z * Fᵀ = F * (X - Z) * Fᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hG, hF]
  have hM : M * X * Mᵀ - M * Z * Mᵀ = M * (X - Z) * Mᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [map_sub, continuousLyapunovMap_qbehIterStep, continuousLyapunovMap_apply, qbehResidual_def]
  have hdiff :
      -((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D - (A * Z + Z * Aᵀ) =
        -((G * X * Gᵀ) ⊙ (F * X * Fᵀ) - (G * Z * Gᵀ) ⊙ (F * Z * Fᵀ)) -
          (M * X * Mᵀ - M * Z * Mᵀ) -
          (A * Z + Z * Aᵀ + D + M * Z * Mᵀ + (G * Z * Gᵀ) ⊙ (F * Z * Fᵀ)) := by
    abel
  rw [hdiff, hhad, hM]
  abel

private lemma continuousLyapunovMap_qbehIterStep_sub_qbehIterStep {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M D X Y : Matrix n n ℝ) :
    continuousLyapunovMap A (qbehIterStep hA G F M D X - qbehIterStep hA G F M D Y) =
      -(((G * (X - Y) * Gᵀ) ⊙ (F * X * Fᵀ)) +
        ((G * Y * Gᵀ) ⊙ (F * (X - Y) * Fᵀ)) +
        M * (X - Y) * Mᵀ) := by
  have hhad :
      (G * X * Gᵀ) ⊙ (F * X * Fᵀ) - (G * Y * Gᵀ) ⊙ (F * Y * Fᵀ) =
        (G * (X - Y) * Gᵀ) ⊙ (F * X * Fᵀ) + (G * Y * Gᵀ) ⊙ (F * (X - Y) * Fᵀ) := by
    rw [hadamard_sub_hadamard]
    have hG : G * X * Gᵀ - G * Y * Gᵀ = G * (X - Y) * Gᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hF : F * X * Fᵀ - F * Y * Fᵀ = F * (X - Y) * Fᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hG, hF]
  have hM : M * X * Mᵀ - M * Y * Mᵀ = M * (X - Y) * Mᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [map_sub, continuousLyapunovMap_qbehIterStep, continuousLyapunovMap_qbehIterStep]
  have hdiff :
      -((G * X * Gᵀ) ⊙ (F * X * Fᵀ)) - M * X * Mᵀ - D -
          (-((G * Y * Gᵀ) ⊙ (F * Y * Fᵀ)) - M * Y * Mᵀ - D) =
        -((G * X * Gᵀ) ⊙ (F * X * Fᵀ) - (G * Y * Gᵀ) ⊙ (F * Y * Fᵀ)) -
          (M * X * Mᵀ - M * Y * Mᵀ) := by
    abel
  rw [hdiff, hhad, hM]
  abel

private lemma qbehResidual_qbehIterStep_eq {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D X : Matrix n n ℝ) :
    qbehResidual A G F M D (qbehIterStep hA G F M D X) =
      continuousLyapunovMap A
        (qbehIterStep hA G F M D X - qbehIterStep hA G F M D (qbehIterStep hA G F M D X)) := by
  rw [map_sub, continuousLyapunovMap_apply A (qbehIterStep hA G F M D X),
    continuousLyapunovMap_qbehIterStep, qbehResidual_def]
  abel

end FixedPointIteration

/-! ### 2. Theorem 3.1: Monotone Existence and Maximality of the QBEH Solution -/

section Theorem31

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma quadTerms_nonneg {G F M P Q R : Matrix n n ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    0 ≤ ((G * P * Gᵀ) ⊙ (F * Q * Fᵀ)) +
        ((G * R * Gᵀ) ⊙ (F * P * Fᵀ)) +
        M * P * Mᵀ := by
  have hGP : 0 ≤ G * P * Gᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using mul_mul_transpose_mono G hP
  have hFQ : 0 ≤ F * Q * Fᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using mul_mul_transpose_mono F hQ
  have hGR : 0 ≤ G * R * Gᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using mul_mul_transpose_mono G hR
  have hFP : 0 ≤ F * P * Fᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using mul_mul_transpose_mono F hP
  have hMP : 0 ≤ M * P * Mᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using mul_mul_transpose_mono M hP
  exact add_nonneg
    (add_nonneg (Matrix.hadamard_nonneg hGP hFQ) (Matrix.hadamard_nonneg hGR hFP)) hMP

/-- **Theorem 3.1(1) (``)**: If `A` is Hurwitz stable, `0 ≤ Z` with `0 ≤ Q(Z)`, and
`Z ≤ X₀` with `Q(X₀) ≤ 0`, then for every `k ≥ 0` the fixed-point iterates `X_k` satisfy
`X_{k+1} ≤ X_k`, `Z ≤ X_k`, and `Q(X_k) ≤ 0` in the Loewner partial order. -/
theorem qbehIterSeq_monotone_invariants {A G F M D Z X₀ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hZ : 0 ≤ Z) (hQZ : 0 ≤ qbehResidual A G F M D Z)
    (hZX₀ : Z ≤ X₀) (hQX₀ : qbehResidual A G F M D X₀ ≤ 0) (k : ℕ) :
    qbehIterSeq hA G F M D X₀ (k + 1) ≤ qbehIterSeq hA G F M D X₀ k ∧
      Z ≤ qbehIterSeq hA G F M D X₀ k ∧
      qbehResidual A G F M D (qbehIterSeq hA G F M D X₀ k) ≤ 0 := by
  induction k with
  | zero =>
    have hL0 : continuousLyapunovMap A (X₀ - qbehIterStep hA G F M D X₀) =
        qbehResidual A G F M D X₀ := by
      have h := continuousLyapunovMap_qbehIterStep_sub_self hA G F M D X₀
      rw [← neg_sub, map_neg] at h
      exact neg_inj.mp h
    rw [continuousLyapunovMap_apply] at hL0
    have hstep0 : qbehIterStep hA G F M D X₀ ≤ X₀ :=
      sub_nonneg.mp (nonneg_of_continuousLyapunov_nonpos hA hL0 hQX₀)
    exact ⟨hstep0, hZX₀, hQX₀⟩
  | succ k ih =>
    rcases ih with ⟨hstep_k, hZk, hQk⟩
    set Xk := qbehIterSeq hA G F M D X₀ k
    set Xk1 := qbehIterSeq hA G F M D X₀ (k + 1)
    set Xk2 := qbehIterSeq hA G F M D X₀ (k + 2)
    have hXk_nonneg : 0 ≤ Xk := hZ.trans hZk
    have hLZ : continuousLyapunovMap A (Xk1 - Z) ≤ 0 := by
      change continuousLyapunovMap A (qbehIterStep hA G F M D Xk - Z) ≤ 0
      rw [continuousLyapunovMap_qbehIterStep_sub_anchor]
      have hpos := quadTerms_nonneg (G := G) (F := F) (M := M)
        (sub_nonneg.mpr hZk) hXk_nonneg hZ
      exact sub_nonpos.mpr ((neg_nonpos.mpr hpos).trans hQZ)
    rw [continuousLyapunovMap_apply] at hLZ
    have hZk1 : Z ≤ Xk1 := sub_nonneg.mp (nonneg_of_continuousLyapunov_nonpos hA rfl hLZ)
    have hXk1_nonneg : 0 ≤ Xk1 := hZ.trans hZk1
    have hLstep : continuousLyapunovMap A (Xk1 - Xk2) ≤ 0 := by
      change continuousLyapunovMap A
        (qbehIterStep hA G F M D Xk - qbehIterStep hA G F M D Xk1) ≤ 0
      rw [continuousLyapunovMap_qbehIterStep_sub_qbehIterStep]
      have hpos := quadTerms_nonneg (G := G) (F := F) (M := M)
        (sub_nonneg.mpr hstep_k) hXk_nonneg hXk1_nonneg
      exact neg_nonpos.mpr hpos
    have hLstep' : A * (Xk1 - Xk2) + (Xk1 - Xk2) * Aᵀ ≤ 0 := by
      simpa only [continuousLyapunovMap_apply] using hLstep
    have hstep_k1 : Xk2 ≤ Xk1 :=
      sub_nonneg.mp (nonneg_of_continuousLyapunov_nonpos hA rfl hLstep')
    have hQk1 : qbehResidual A G F M D Xk1 ≤ 0 := by
      change qbehResidual A G F M D (qbehIterStep hA G F M D Xk) ≤ 0
      rw [qbehResidual_qbehIterStep_eq]
      exact hLstep
    exact ⟨hstep_k1, hZk1, hQk1⟩

/-- **Theorem 3.1(2) (``)**: Under the hypotheses of Theorem 3.1, the fixed-point
iteration sequence `{X_k}` converges as `k → ∞` to a positive semidefinite solution `XStar`
(`0 ≤ Z ≤ XStar`) of the QBEH `qbehResidual A G F M D XStar = 0`. -/
theorem tendsto_qbehIterSeq_solves_qbeh {A G F M D Z X₀ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hZ : 0 ≤ Z) (hQZ : 0 ≤ qbehResidual A G F M D Z)
    (hZX₀ : Z ≤ X₀) (hQX₀ : qbehResidual A G F M D X₀ ≤ 0) :
    ∃ XStar : Matrix n n ℝ,
      Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar) ∧
        0 ≤ XStar ∧ Z ≤ XStar ∧ qbehResidual A G F M D XStar = 0 := by
  have hant : Antitone (qbehIterSeq hA G F M D X₀) :=
    antitone_nat_of_succ_le fun k ↦
      (qbehIterSeq_monotone_invariants hA hZ hQZ hZX₀ hQX₀ k).1
  have hbound : ∀ k, Z ≤ qbehIterSeq hA G F M D X₀ k :=
    fun k ↦ (qbehIterSeq_monotone_invariants hA hZ hQZ hZX₀ hQX₀ k).2.1
  rcases tendsto_of_antitone_loewner hant hbound with ⟨XStar, htend, hZXStar, -⟩
  have hshift : Tendsto (fun k ↦ qbehIterSeq hA G F M D X₀ (k + 1)) atTop (𝓝 XStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hstep_tend : Tendsto (fun k ↦ qbehIterSeq hA G F M D X₀ (k + 1)) atTop
      (𝓝 (qbehIterStep hA G F M D XStar)) :=
    ((continuous_qbehIterStep hA G F M D).tendsto XStar).comp htend
  have hfix : qbehIterStep hA G F M D XStar = XStar :=
    tendsto_nhds_unique hstep_tend hshift
  refine ⟨XStar, htend, hZ.trans hZXStar, hZXStar, ?_⟩
  exact (qbehIterStep_eq_self_iff hA G F M D XStar).mp hfix

/-- **Theorem 3.1(2) maximality (``)**: If `X₀` upper-bounds every positive
semidefinite solution `Y` of `qbehResidual A G F M D Y = 0`, then the limit `XStar` of the
fixed-point iteration dominates every positive semidefinite solution `Y` (`Y ≤ XStar`). -/
theorem qbehIterSeq_limit_maximal {A G F M D Z X₀ XStar : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hZ : 0 ≤ Z) (hQZ : 0 ≤ qbehResidual A G F M D Z)
    (hZX₀ : Z ≤ X₀) (hQX₀ : qbehResidual A G F M D X₀ ≤ 0)
    (htend : Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar))
    (hmax : ∀ Y : Matrix n n ℝ, 0 ≤ Y → qbehResidual A G F M D Y = 0 → Y ≤ X₀)
    {Y : Matrix n n ℝ} (hY : 0 ≤ Y) (hQY : qbehResidual A G F M D Y = 0) :
    Y ≤ XStar := by
  have hbound : ∀ k, Y ≤ qbehIterSeq hA G F M D X₀ k := by
    intro k
    induction k with
    | zero => exact hmax Y hY hQY
    | succ k ih =>
      have hXk : 0 ≤ qbehIterSeq hA G F M D X₀ k :=
        hZ.trans (qbehIterSeq_monotone_invariants hA hZ hQZ hZX₀ hQX₀ k).2.1
      have hLZ : continuousLyapunovMap A (qbehIterSeq hA G F M D X₀ (k + 1) - Y) ≤ 0 := by
        rw [qbehIterSeq_succ, continuousLyapunovMap_qbehIterStep_sub_anchor, hQY, sub_zero]
        exact neg_nonpos.mpr (quadTerms_nonneg (sub_nonneg.mpr ih) hXk hY)
      rw [continuousLyapunovMap_apply] at hLZ
      exact sub_nonneg.mp (nonneg_of_continuousLyapunov_nonpos hA rfl hLZ)
  exact loewner_le_of_tendsto htend hbound

/-- **Theorem 3.1(2) positive-definite corollary (``)**: when the lower anchor `Z`
is strictly positive definite (`Z.PosDef`), the monotone limit `XStar` is likewise positive
definite (`XStar.PosDef`). -/
theorem tendsto_qbehIterSeq_posDef_of_posDef {A G F M D Z X₀ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hZ : Z.PosDef) (hQZ : 0 ≤ qbehResidual A G F M D Z)
    (hZX₀ : Z ≤ X₀) (hQX₀ : qbehResidual A G F M D X₀ ≤ 0) :
    ∃ XStar : Matrix n n ℝ,
      Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar) ∧
        XStar.PosDef ∧ Z ≤ XStar ∧ qbehResidual A G F M D XStar = 0 := by
  have hZ0 : 0 ≤ Z := Matrix.nonneg_iff_posSemidef.mpr hZ.posSemidef
  rcases tendsto_qbehIterSeq_solves_qbeh hA hZ0 hQZ hZX₀ hQX₀ with
    ⟨XStar, htend, -, hZXStar, hQStar⟩
  have hdiff : (XStar - Z).PosSemidef := Matrix.le_iff.mp hZXStar
  have hXStar_pd : XStar.PosDef := by
    simpa only [add_sub_cancel] using hZ.add_posSemidef hdiff
  exact ⟨XStar, htend, hXStar_pd, hZXStar, hQStar⟩

/-- **Counterexample to unrestricted maximality in Theorem 3.1(2) (``)**: without
restricting to positive semidefinite solutions (`0 ≤ Y`), `XStar` need not dominate every
symmetric solution `Y` of `qbehResidual A G F M D Y = 0`, even when `A` is Hurwitz stable,
`0 ≤ Z ≤ X₀`, `0 ≤ Q(Z)`, `Q(X₀) ≤ 0`, `X_k → XStar`, and `X₀` upper-bounds every symmetric
solution `W`. -/
theorem exists_qbeh_symmetric_sol_not_le_limit_fin_three :
    ∃ (A G F M Z X₀ XStar Y : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (hA : A.IsHurwitzStable),
      0 ≤ Z ∧
      0 ≤ qbehResidual A G F M (vecMulVec b b) Z ∧
      Z ≤ X₀ ∧
      qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0 ∧
      Tendsto (qbehIterSeq hA G F M (vecMulVec b b) X₀) atTop (𝓝 XStar) ∧
      (∀ W : Matrix (Fin 3) (Fin 3) ℝ,
        W.IsSymm → qbehResidual A G F M (vecMulVec b b) W = 0 → W ≤ X₀) ∧
      Y.IsSymm ∧
      qbehResidual A G F M (vecMulVec b b) Y = 0 ∧
      ¬ (Y ≤ XStar) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, -2]
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 0], ![4, 0, 4], ![0, 0, 0]]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 0, 0], ![0, 0, 0], ![0, 2, 0]]
  let b : Fin 3 → ℝ := ![1, 0, 0]
  let Z : Matrix (Fin 3) (Fin 3) ℝ := 0
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 0, 0]
  let XStar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 0, 0]
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5 / 8, -1 / 2, -1 / 2]
  have hdiag_nonneg : ∀ (d0 d1 d2 : ℝ), 0 ≤ d0 → 0 ≤ d1 → 0 ≤ d2 →
      (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ Matrix.diagonal ![d0, d1, d2] := by
    intro d0 d1 d2 h0 h1 h2
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [h0, h1, h2]
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff]
    intro z hz
    have hchar : A.charpoly =
        (Polynomial.X - Polynomial.C (-1 : ℝ)) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ))) := by
      simp [A, Matrix.charpoly_diagonal, Fin.prod_univ_three]
      ring
    rw [hchar, map_mul, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at hz
    rcases mul_eq_zero.mp hz with h0 | h12
    · have hz0 : z = (-1 : ℝ) := sub_eq_zero.mp h0
      rw [hz0]; norm_num
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hz1 : z = (-1 : ℝ) := sub_eq_zero.mp h1
        rw [hz1]; norm_num
      · have hz2 : z = (-2 : ℝ) := sub_eq_zero.mp h2
        rw [hz2]; norm_num
  have hQZ : 0 ≤ qbehResidual A G F M (vecMulVec b b) Z := by
    rw [qbehResidual_zero, Matrix.nonneg_iff_posSemidef]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star b
  have hZX₀ : Z ≤ X₀ := hdiag_nonneg 2 0 0 (by norm_num) le_rfl le_rfl
  have hQX₀ : qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0 := by
    rw [← sub_nonneg, zero_sub]
    have heq : -qbehResidual A G F M (vecMulVec b b) X₀ = Matrix.diagonal ![3, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qbehResidual_def, A, G, F, M, b, X₀, vecMulVec, vecMul, dotProduct,
          hadamard_apply, Fin.sum_univ_three];
        norm_num
    rw [heq]
    exact hdiag_nonneg 3 0 0 (by norm_num) le_rfl le_rfl
  have hstep₀ : qbehIterStep hA G F M (vecMulVec b b) X₀ = XStar := by
    refine (continuousLyapunovEquiv hA).injective ?_
    rw [continuousLyapunovEquiv_apply hA (qbehIterStep hA G F M (vecMulVec b b) X₀),
      ← continuousLyapunovMap_apply A, continuousLyapunovMap_qbehIterStep,
      continuousLyapunovEquiv_apply hA XStar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, F, M, b, X₀, XStar, vecMulVec, vecMul, dotProduct, hadamard_apply,
        Fin.sum_univ_three];
      norm_num
  have hstepStar : qbehIterStep hA G F M (vecMulVec b b) XStar = XStar := by
    refine (continuousLyapunovEquiv hA).injective ?_
    rw [continuousLyapunovEquiv_apply hA (qbehIterStep hA G F M (vecMulVec b b) XStar),
      ← continuousLyapunovMap_apply A, continuousLyapunovMap_qbehIterStep,
      continuousLyapunovEquiv_apply hA XStar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, F, M, b, XStar, vecMulVec, vecMul, dotProduct, hadamard_apply,
        Fin.sum_univ_three];
      norm_num
  have hseq_eq : ∀ k : ℕ, qbehIterSeq hA G F M (vecMulVec b b) X₀ (k + 1) = XStar := by
    intro k
    induction k with
    | zero => simpa only [qbehIterSeq_succ, qbehIterSeq_zero] using hstep₀
    | succ k ih => rw [qbehIterSeq_succ, ih, hstepStar]
  have htend : Tendsto (qbehIterSeq hA G F M (vecMulVec b b) X₀) atTop (𝓝 XStar) :=
    (tendsto_add_atTop_iff_nat 1).mp
      (tendsto_const_nhds.congr fun k ↦ (hseq_eq k).symm)
  have hmax : ∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      W.IsSymm → qbehResidual A G F M (vecMulVec b b) W = 0 → W ≤ X₀ := by
    intro W hWsymm hQW
    have h00 : -W 0 0 + -W 0 0 + 1 + W 1 1 * W 1 1 = 0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 0 0
    have h01 : -W 0 1 + -W 0 1 + W 1 2 * (W 1 0 * 4 + W 1 2 * 4) = 0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 0 1
    have h02 : -W 0 2 + -(W 0 2 * 2) = 0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 0 2
    have h11 :
        -W 1 1 + -W 1 1 + W 2 2 * (4 * (W 0 0 * 4 + W 0 2 * 4) + 4 * (W 2 0 * 4 + W 2 2 * 4)) =
          0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 1 1
    have h12 : -W 1 2 + -(W 1 2 * 2) = 0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 1 2
    have h22 : -(2 * W 2 2) + -(W 2 2 * 2) + 2 * (W 1 1 * 2) = 0 := by
      simpa [qbehResidual_def, A, G, F, M, b, vecMulVec, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_three] using congr_fun₂ hQW 2 2
    have hw10 : W 1 0 = W 0 1 := hWsymm.apply 0 1
    have hw20 : W 2 0 = W 0 2 := hWsymm.apply 0 2
    have hw21 : W 2 1 = W 1 2 := hWsymm.apply 1 2
    rw [hw10] at h01
    rw [hw20] at h11
    have h02_zero : W 0 2 = 0 := by linarith
    have h12_zero : W 1 2 = 0 := by linarith
    rw [h12_zero] at h01
    rw [h02_zero] at h11
    have h01_zero : W 0 1 = 0 := by linarith
    have h22_eq : W 2 2 = W 1 1 := by linarith
    rw [h22_eq] at h11
    have h00_eq : W 0 0 = (1 + W 1 1 ^ 2) / 2 := by linarith
    rw [h00_eq] at h11
    have hpoly : W 1 1 * (2 * W 1 1 + 1) * (2 * W 1 1 + 3) = 0 := by
      linear_combination h11 / 2
    have hW_diag : ∀ d0 d1 d2 : ℝ,
        W 0 0 = d0 → W 1 1 = d1 → W 2 2 = d2 → W = Matrix.diagonal ![d0, d1, d2] := by
      intro d0 d1 d2 hd0 hd1 hd2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hd0, hd1, hd2, h01_zero, h02_zero, h12_zero, hw10, hw20, hw21]
    rcases mul_eq_zero.mp hpoly with h01' | h3
    · rcases mul_eq_zero.mp h01' with hw0 | hw1
      · have hW_eq := hW_diag (1 / 2) 0 0 (by rw [h00_eq, hw0]; norm_num) hw0 (by rw [h22_eq, hw0])
        rw [← sub_nonneg, hW_eq]
        have hdiff : X₀ - Matrix.diagonal ![1 / 2, 0, 0] = Matrix.diagonal ![3 / 2, 0, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [X₀]; norm_num
        rw [hdiff]
        exact hdiag_nonneg (3 / 2) 0 0 (by norm_num) le_rfl le_rfl
      · have hw1' : W 1 1 = -1 / 2 := by linarith
        have hW_eq := hW_diag (5 / 8) (-1 / 2) (-1 / 2)
          (by rw [h00_eq, hw1']; norm_num) hw1' (by rw [h22_eq, hw1'])
        rw [← sub_nonneg, hW_eq]
        have hdiff : X₀ - Matrix.diagonal ![5 / 8, -1 / 2, -1 / 2] =
            Matrix.diagonal ![11 / 8, 1 / 2, 1 / 2] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [X₀] <;> norm_num
        rw [hdiff]
        exact hdiag_nonneg (11 / 8) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    · have hw2' : W 1 1 = -3 / 2 := by linarith
      have hW_eq := hW_diag (13 / 8) (-3 / 2) (-3 / 2)
        (by rw [h00_eq, hw2']; norm_num) hw2' (by rw [h22_eq, hw2'])
      rw [← sub_nonneg, hW_eq]
      have hdiff : X₀ - Matrix.diagonal ![13 / 8, -3 / 2, -3 / 2] =
          Matrix.diagonal ![3 / 8, 3 / 2, 3 / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X₀] <;> norm_num
      rw [hdiff]
      exact hdiag_nonneg (3 / 8) (3 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hYsymm : Y.IsSymm := Matrix.isSymm_diagonal _
  have hQY : qbehResidual A G F M (vecMulVec b b) Y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qbehResidual_def, A, G, F, M, b, Y, vecMulVec, vecMul, dotProduct, hadamard_apply,
        Fin.sum_univ_three] <;>
      norm_num
  have hnot_le : ¬ (Y ≤ XStar) := by
    intro hle
    have hdiag0 := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)).diag_nonneg (i := 0)
    simp [XStar, Y] at hdiag0
    norm_num at hdiag0
  exact ⟨A, G, F, M, Z, X₀, XStar, Y, b, hA, le_rfl, hQZ, hZX₀, hQX₀,
    htend, hmax, hYsymm, hQY, hnot_le⟩

end Theorem31

/-! ### 3. Theorem 3.2: Fréchet Derivative and R-Linear Convergence Rate -/

section Theorem32

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linearized QBEH operator
`M_{XStar}(Δ) = M * Δ * Mᵀ + (G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ) + (G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)`
bundled as a continuous `ℝ`-linear operator on `Matrix n n ℝ`. -/
noncomputable def frechetQBEHOperator (G F M XStar : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun Δ ↦
      M * Δ * Mᵀ +
        ((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)) +
        ((G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ))
    map_add' := fun Δ₁ Δ₂ ↦ by
      have hmul (K : Matrix n n ℝ) : K * (Δ₁ + Δ₂) * Kᵀ = K * Δ₁ * Kᵀ + K * Δ₂ * Kᵀ := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [hmul M, hmul F, hmul G]
      ext i j
      simp only [Matrix.add_apply, hadamard_apply]
      ring
    map_smul' := fun c Δ ↦ by
      have hmul (K : Matrix n n ℝ) : K * (c • Δ) * Kᵀ = c • (K * Δ * Kᵀ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hmul M, hmul F, hmul G]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply,
        RingHom.id_apply]
      ring
    cont := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [Matrix.add_apply, hadamard_apply, Matrix.mul_apply]
      fun_prop }

omit [DecidableEq n] in
@[simp, grind =]
theorem frechetQBEHOperator_apply (G F M XStar Δ : Matrix n n ℝ) :
    frechetQBEHOperator G F M XStar Δ =
      M * Δ * Mᵀ +
        ((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)) +
        ((G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)) := by
  dsimp [frechetQBEHOperator]

/-- The Fréchet derivative `F'_{XStar} = -L⁻¹ ∘ M_{XStar}` of `qbehIterStep` at `XStar`. -/
noncomputable def iterFrechetDeriv {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M XStar : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  -((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
      (frechetQBEHOperator G F M XStar))

private lemma iterFrechetDeriv_def {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M XStar : Matrix n n ℝ) :
    iterFrechetDeriv hA G F M XStar =
      -((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
          (frechetQBEHOperator G F M XStar)) := rfl

@[simp, grind =]
theorem iterFrechetDeriv_apply {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M XStar Δ : Matrix n n ℝ) :
    iterFrechetDeriv hA G F M XStar Δ =
      -(continuousLyapunovCLE hA).symm (frechetQBEHOperator G F M XStar Δ) := by
  rw [iterFrechetDeriv_def]; rfl

/-- The Gelfand spectral radius of `iterFrechetDeriv` coincides with the Gelfand spectral radius of
`L⁻¹ ∘ M_{XStar}`. -/
theorem gelfandRadius_iterFrechetDeriv {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M XStar : Matrix n n ℝ) :
    gelfandRadius (iterFrechetDeriv hA G F M XStar) =
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) := by
  rw [iterFrechetDeriv_def, gelfandRadius_neg]

/-- Equivalence between `gelfandRadius T` on `E →L[ℝ] E` and the real value of the complex
spectral radius `spectralRadius ℂ T.complexify` of the complexified operator. -/
theorem gelfandRadius_eq_toReal_spectralRadius_complexify {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) :
    gelfandRadius T = (spectralRadius ℂ T.complexify).toReal := by
  have hpow : ∀ m : ℕ, ‖T ^ m‖ = ‖T.complexify ^ m‖ := fun m ↦ by
    rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.norm_complexify]
  rw [gelfandRadius_eq_of_norm_pow_eq hpow, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

private noncomputable def quadErrorOp (G F : Matrix n n ℝ) (Δ : Matrix n n ℝ) : Matrix n n ℝ :=
  (G * Δ * Gᵀ) ⊙ (F * Δ * Fᵀ)

private lemma exists_quadErrorOp_bound (G F : Matrix n n ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Δ : Matrix n n ℝ, ‖quadErrorOp G F Δ‖ ≤ K * ‖Δ‖ ^ 2 := by
  refine ⟨‖G‖ * ‖Gᵀ‖ * ‖F‖ * ‖Fᵀ‖, by positivity, fun Δ ↦ ?_⟩
  have h1 : ‖G * Δ * Gᵀ‖ ≤ ‖G‖ * ‖Δ‖ * ‖Gᵀ‖ :=
    (l2_opNorm_mul (G * Δ) Gᵀ).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul G Δ) (norm_nonneg _))
  have h2 : ‖F * Δ * Fᵀ‖ ≤ ‖F‖ * ‖Δ‖ * ‖Fᵀ‖ :=
    (l2_opNorm_mul (F * Δ) Fᵀ).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul F Δ) (norm_nonneg _))
  calc
    ‖quadErrorOp G F Δ‖ = ‖(G * Δ * Gᵀ) ⊙ (F * Δ * Fᵀ)‖ := rfl
    _ ≤ ‖G * Δ * Gᵀ‖ * ‖F * Δ * Fᵀ‖ := l2_opNorm_hadamard_le _ _
    _ ≤ (‖G‖ * ‖Δ‖ * ‖Gᵀ‖) * (‖F‖ * ‖Δ‖ * ‖Fᵀ‖) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖G‖ * ‖Gᵀ‖ * ‖F‖ * ‖Fᵀ‖ * ‖Δ‖ ^ 2 := by ring

private lemma qbehIterStep_add_eq {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D XStar Δ : Matrix n n ℝ) :
    qbehIterStep hA G F M D (XStar + Δ) =
      qbehIterStep hA G F M D XStar +
        iterFrechetDeriv hA G F M XStar Δ -
        (continuousLyapunovCLE hA).symm (quadErrorOp G F Δ) := by
  have hmul (K : Matrix n n ℝ) :
      K * (XStar + Δ) * Kᵀ = K * XStar * Kᵀ + K * Δ * Kᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hrhs :
      -((G * (XStar + Δ) * Gᵀ) ⊙ (F * (XStar + Δ) * Fᵀ)) - M * (XStar + Δ) * Mᵀ - D =
        (-((G * XStar * Gᵀ) ⊙ (F * XStar * Fᵀ)) - M * XStar * Mᵀ - D) +
          (-frechetQBEHOperator G F M XStar Δ) -
          quadErrorOp G F Δ := by
    rw [hmul G, hmul F, hmul M]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, hadamard_apply,
      frechetQBEHOperator_apply, quadErrorOp]
    ring
  rw [qbehIterStep_def, qbehIterStep_def, iterFrechetDeriv_apply, hrhs]
  have heq (B : Matrix n n ℝ) :
      (continuousLyapunovEquiv hA).symm B = (continuousLyapunovCLE hA).symm B := by
    rw [continuousLyapunovEquiv_symm_apply, continuousLyapunovCLE_symm_apply]
  simp_rw [heq]
  rw [map_sub, map_add, map_neg, sub_eq_add_neg, sub_eq_add_neg]

/-- **Fréchet differentiability of the fixed-point map (``)**: at every matrix `XStar`,
`qbehIterStep hA G F M D` is Fréchet differentiable with derivative
`iterFrechetDeriv hA G F M XStar`. -/
theorem hasFDerivAt_qbehIterStep {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M D XStar : Matrix n n ℝ) :
    HasFDerivAt (qbehIterStep hA G F M D) (iterFrechetDeriv hA G F M XStar) XStar := by
  rcases exists_quadErrorOp_bound G F with ⟨K, hK_nonneg, hK⟩
  let Lsymm := (continuousLyapunovCLE hA).symm.toContinuousLinearMap
  have hbigO : (fun X ↦ qbehIterStep hA G F M D X - qbehIterStep hA G F M D XStar -
      iterFrechetDeriv hA G F M XStar (X - XStar)) =O[𝓝 XStar] fun X ↦ ‖X - XStar‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖Lsymm‖ * K) (Filter.Eventually.of_forall fun X ↦ ?_)
    have hexp := qbehIterStep_add_eq hA G F M D XStar (X - XStar)
    rw [add_sub_cancel] at hexp
    have hdiff : qbehIterStep hA G F M D X - qbehIterStep hA G F M D XStar -
        iterFrechetDeriv hA G F M XStar (X - XStar) =
        -Lsymm (quadErrorOp G F (X - XStar)) := by
      rw [hexp]
      abel
    rw [hdiff, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖Lsymm (quadErrorOp G F (X - XStar))‖ ≤ ‖Lsymm‖ * ‖quadErrorOp G F (X - XStar)‖ :=
        Lsymm.le_opNorm _
      _ ≤ ‖Lsymm‖ * (K * ‖X - XStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hK _) (norm_nonneg Lsymm)
      _ = ‖Lsymm‖ * K * ‖X - XStar‖ ^ 2 := by ring
  have hsq : (fun X : Matrix n n ℝ ↦ ‖X - XStar‖ ^ 2) =o[𝓝 XStar] fun X ↦ X - XStar := by
    rw [← Asymptotics.isLittleO_norm_right]
    rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun X hX ↦ by simp [hX])]
    have ht : Tendsto (fun X : Matrix n n ℝ ↦ ‖X - XStar‖) (𝓝 XStar) (𝓝 0) := by
      have hsub : Tendsto (fun X : Matrix n n ℝ ↦ X - XStar) (𝓝 XStar) (𝓝 (XStar - XStar)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at hsub
      exact tendsto_norm_zero.comp hsub
    refine ht.congr fun X ↦ ?_
    by_cases hX : ‖X - XStar‖ = 0
    · simp [hX]
    · rw [sq, mul_div_cancel_right₀ _ hX]
  exact hasFDerivAt_iff_isLittleO.mpr (hbigO.trans_isLittleO hsq)

private lemma geom_telescope_identity (r r' : ℝ) (j : ℕ) :
    (r - r') * (∑ m ∈ Finset.range (j + 1), r' ^ (j - m) * r ^ m) + r' ^ (j + 1) =
      r ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsplit :
        ∑ m ∈ Finset.range (j + 1), r' ^ (j + 1 - m) * r ^ m =
          r' * ∑ m ∈ Finset.range (j + 1), r' ^ (j - m) * r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Nat.succ_sub hm_le, pow_succ']
      ring
    rw [hsplit]
    calc
      (r - r') * (r' * ∑ m ∈ Finset.range (j + 1), r' ^ (j - m) * r ^ m + r ^ (j + 1)) +
          r' ^ (j + 2)
        = r' * ((r - r') * (∑ m ∈ Finset.range (j + 1), r' ^ (j - m) * r ^ m) +
            r' ^ (j + 1)) + (r - r') * r ^ (j + 1) := by
          rw [pow_succ']
          ring
      _ = r' * r ^ (j + 1) + (r - r') * r ^ (j + 1) := by rw [ih]
      _ = r ^ (j + 2) := by
          rw [pow_succ']
          ring

private lemma perturbed_linear_recursion_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (R : E → E) (e : ℕ → E) {C K r r' : ℝ}
    (hC : 0 < C) (hr'0 : 0 < r') (hr'r : r' < r)
    (hTpow : ∀ m : ℕ, ‖T ^ m‖ ≤ C * r' ^ m)
    (hR : ∀ x : E, ‖R x‖ ≤ K * ‖x‖ ^ 2)
    (hrec : ∀ k : ℕ, e (k + 1) = T (e k) + R (e k))
    {N : ℕ} (hsmall : ∀ k : ℕ, N ≤ k → C * K * ‖e k‖ ≤ r - r') :
    ∀ j : ℕ, ‖e (N + j)‖ ≤ max 1 C * ‖e N‖ * r ^ j := by
  let M : ℝ := max 1 C * ‖e N‖
  have hM_nonneg : 0 ≤ M := mul_nonneg (le_trans zero_le_one (le_max_left 1 C)) (norm_nonneg _)
  have hduhamel : ∀ j : ℕ,
      e (N + j) = (T ^ j) (e N) + ∑ m ∈ Finset.range j, (T ^ (j - 1 - m)) (R (e (N + m))) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : N + (j + 1) = (N + j) + 1 := by omega
      rw [h1, hrec, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_apply_eq_self]
      have hshift :
          T ((T ^ j) (e N) + ∑ m ∈ Finset.range j, (T ^ (j - 1 - m)) (R (e (N + m)))) =
            (T ^ (j + 1)) (e N) + ∑ m ∈ Finset.range j, (T ^ (j - m)) (R (e (N + m))) := by
        rw [map_add, map_sum, ← mul_apply_eq_comp, ← pow_succ']
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < j := Finset.mem_range.mp hm
        rw [← mul_apply_eq_comp, ← pow_succ', show j - 1 - m + 1 = j - m by omega]
      rw [ih, hshift, add_assoc]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 C)
    | succ j =>
      rw [hduhamel (j + 1)]
      calc
        ‖(T ^ (j + 1)) (e N) +
            ∑ m ∈ Finset.range (j + 1), (T ^ (j + 1 - 1 - m)) (R (e (N + m)))‖
          ≤ ‖(T ^ (j + 1)) (e N)‖ +
              ‖∑ m ∈ Finset.range (j + 1), (T ^ (j - m)) (R (e (N + m)))‖ := by
            simpa only [Nat.add_sub_cancel] using norm_add_le _ _
        _ ≤ ‖T ^ (j + 1)‖ * ‖e N‖ +
              ∑ m ∈ Finset.range (j + 1), ‖(T ^ (j - m)) (R (e (N + m)))‖ :=
            add_le_add ((T ^ (j + 1)).le_opNorm _) (norm_sum_le _ _)
        _ ≤ C * r' ^ (j + 1) * ‖e N‖ +
              ∑ m ∈ Finset.range (j + 1), C * r' ^ (j - m) * (K * ‖e (N + m)‖ ^ 2) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (hTpow (j + 1)) (norm_nonneg _))
              (Finset.sum_le_sum fun m _ ↦ ?_)
            calc
              ‖(T ^ (j - m)) (R (e (N + m)))‖ ≤ ‖T ^ (j - m)‖ * ‖R (e (N + m))‖ :=
                (T ^ (j - m)).le_opNorm _
              _ ≤ (C * r' ^ (j - m)) * (K * ‖e (N + m)‖ ^ 2) :=
                mul_le_mul (hTpow (j - m)) (hR _) (norm_nonneg _)
                  (mul_nonneg hC.le (pow_nonneg hr'0.le _))
        _ ≤ M * r' ^ (j + 1) +
              ∑ m ∈ Finset.range (j + 1), (r - r') * r' ^ (j - m) * (M * r ^ m) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun m hm ↦ ?_)
            · have hC_le : C ≤ max 1 C := le_max_right 1 C
              have h1 : C * r' ^ (j + 1) * ‖e N‖ = C * ‖e N‖ * r' ^ (j + 1) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
                (pow_nonneg hr'0.le _)
            · have hm_lt : m < j + 1 := Finset.mem_range.mp hm
              have hsmall_m : C * K * ‖e (N + m)‖ ≤ r - r' := hsmall (N + m) (Nat.le_add_right N m)
              have hih_m : ‖e (N + m)‖ ≤ M * r ^ m := ih m hm_lt
              calc
                C * r' ^ (j - m) * (K * ‖e (N + m)‖ ^ 2)
                  = (C * K * ‖e (N + m)‖) * r' ^ (j - m) * ‖e (N + m)‖ := by ring
                _ ≤ (r - r') * r' ^ (j - m) * (M * r ^ m) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_right hsmall_m (pow_nonneg hr'0.le _))
                    hih_m
                    (norm_nonneg _)
                    (mul_nonneg (sub_nonneg.mpr hr'r.le) (pow_nonneg hr'0.le _))
        _ = M * ((r - r') * (∑ m ∈ Finset.range (j + 1), r' ^ (j - m) * r ^ m) + r' ^ (j + 1)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = M * r ^ (j + 1) := by rw [geom_telescope_identity r r' j]

private lemma limsup_rpow_le_of_eventually_le_const_mul_pow {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) {C₀ r : ℝ} (hr : 0 < r)
    (hbound : ∀ᶠ k in atTop, u k ≤ C₀ * r ^ k) :
    limsup (fun k : ℕ ↦ u k ^ ((k : ℝ)⁻¹)) atTop ≤ r := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ u k ^ ((k : ℝ)⁻¹)) :=
    ⟨0, fun b hb ↦ by
      rw [Filter.eventually_map, Filter.eventually_atTop] at hb
      rcases hb with ⟨N, hN⟩
      exact (Real.rpow_nonneg (hu N) _).trans (hN N le_rfl)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
  refine Filter.limsup_le_of_le hcob ?_
  have hC₁ : 0 < max 1 C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun k : ℕ ↦ (max 1 C₀) ^ ((k : ℝ)⁻¹)) atTop
      (𝓝 ((max 1 C₀) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hC₁.ne').tendsto.comp hinv
  rw [Real.rpow_zero] at hbase
  have hlim : Tendsto (fun k : ℕ ↦ (max 1 C₀) ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 (1 * r)) :=
    hbase.mul tendsto_const_nhds
  rw [one_mul] at hlim
  have hev_s : ∀ᶠ k : ℕ in atTop, (max 1 C₀) ^ ((k : ℝ)⁻¹) * r < s :=
    (tendsto_order.mp hlim).2 s hs
  filter_upwards [hbound, hev_s, eventually_ge_atTop 1] with k hk_u hk_s hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  calc
    u k ^ ((k : ℝ)⁻¹) ≤ (max 1 C₀ * r ^ k) ^ ((k : ℝ)⁻¹) := by
      refine Real.rpow_le_rpow (hu k) ?_ (inv_nonneg.mpr hk_pos.le)
      exact hk_u.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (pow_nonneg hr.le k))
    _ = (max 1 C₀) ^ ((k : ℝ)⁻¹) * (r ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.mul_rpow hC₁.le (pow_nonneg hr.le k)
    _ = (max 1 C₀) ^ ((k : ℝ)⁻¹) * r := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hk_ne, Real.rpow_one]
    _ ≤ s := hk_s.le

/-- **Theorem 3.2 (``, canonical matrix norm)**: Let `A` be Hurwitz stable,
`XStar` be a solution of the QBEH `qbehResidual A G F M D XStar = 0`, and `{X_k}` be the
sequence generated by `\eqref{fix}` converging to `XStar`. If the spectral radius
`ρ(L⁻¹ M_{XStar}) < 1`, then
`limsup_{k → ∞} ‖X_k - XStar‖^(1/k) ≤ ρ(L⁻¹ M_{XStar}) < 1`. -/
theorem limsup_rpow_norm_sub_le_gelfandRadius {A G F M D X₀ XStar : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hQStar : qbehResidual A G F M D XStar = 0)
    (htend : Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar))
    (hrho : gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
      (frechetQBEHOperator G F M XStar)) < 1) :
    limsup (fun k : ℕ ↦ ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) atTop ≤
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) ∧
    limsup (fun k : ℕ ↦ ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) atTop < 1 := by
  let T := iterFrechetDeriv hA G F M XStar
  let Lsymm := (continuousLyapunovCLE hA).symm.toContinuousLinearMap
  let R : Matrix n n ℝ → Matrix n n ℝ := fun Δ ↦ -Lsymm (quadErrorOp G F Δ)
  let e : ℕ → Matrix n n ℝ := fun k ↦ qbehIterSeq hA G F M D X₀ k - XStar
  have hT_rho : gelfandRadius T =
      gelfandRadius (Lsymm.comp (frechetQBEHOperator G F M XStar)) :=
    gelfandRadius_iterFrechetDeriv hA G F M XStar
  rw [← hT_rho]
  have hT_lt : gelfandRadius T < 1 := hT_rho ▸ hrho
  have hfix : qbehIterStep hA G F M D XStar = XStar :=
    (qbehIterStep_eq_self_iff hA G F M D XStar).mpr hQStar
  have hrec : ∀ k : ℕ, e (k + 1) = T (e k) + R (e k) := by
    intro k
    have hexp := qbehIterStep_add_eq hA G F M D XStar (e k)
    have hsum : XStar + e k = qbehIterSeq hA G F M D X₀ k := add_sub_cancel XStar _
    rw [hsum, hfix] at hexp
    change qbehIterStep hA G F M D (qbehIterSeq hA G F M D X₀ k) - XStar =
      T (e k) + (-Lsymm (quadErrorOp G F (e k)))
    rw [hexp]
    abel
  rcases exists_quadErrorOp_bound G F with ⟨K₀, hK₀_nonneg, hK₀⟩
  let K : ℝ := ‖Lsymm‖ * K₀
  have hR : ∀ Δ : Matrix n n ℝ, ‖R Δ‖ ≤ K * ‖Δ‖ ^ 2 := fun Δ ↦ by
    dsimp only [R, K]
    rw [norm_neg]
    calc
      ‖Lsymm (quadErrorOp G F Δ)‖ ≤ ‖Lsymm‖ * ‖quadErrorOp G F Δ‖ := Lsymm.le_opNorm _
      _ ≤ ‖Lsymm‖ * (K₀ * ‖Δ‖ ^ 2) := mul_le_mul_of_nonneg_left (hK₀ Δ) (norm_nonneg Lsymm)
      _ = ‖Lsymm‖ * K₀ * ‖Δ‖ ^ 2 := by ring
  have he_tend : Tendsto e atTop (𝓝 0) := by
    have hsub := htend.sub (tendsto_const_nhds (x := XStar))
    simpa only [e, sub_self] using hsub
  have hmain : limsup (fun k : ℕ ↦ ‖e k‖ ^ ((k : ℝ)⁻¹)) atTop ≤ gelfandRadius T := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    let r₀ : ℝ := min r ((gelfandRadius T + 1) / 2)
    have hr₀_gt : gelfandRadius T < r₀ := lt_min hr (by linarith)
    have hr₀_le : r₀ ≤ r := min_le_left _ _
    have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (gelfandRadius_nonneg T) hr₀_gt
    let r' : ℝ := (gelfandRadius T + r₀) / 2
    have hr'_gt : gelfandRadius T < r' := by dsimp [r']; linarith
    have hr'_lt : r' < r₀ := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := lt_of_le_of_lt (gelfandRadius_nonneg T) hr'_gt
    rcases norm_pow_le_mul_pow_of_gelfandRadius_lt T hr'_gt with ⟨C, hC_pos, hTpow⟩
    have hdiff_pos : 0 < r₀ - r' := sub_pos.mpr hr'_lt
    have hev_small : ∀ᶠ k in atTop, C * K * ‖e k‖ ≤ r₀ - r' := by
      have hlim : Tendsto (fun k : ℕ ↦ C * K * ‖e k‖) atTop
          (𝓝 (C * K * ‖(0 : Matrix n n ℝ)‖)) :=
        tendsto_const_nhds.mul (continuous_norm.tendsto 0 |>.comp he_tend)
      rw [norm_zero, mul_zero] at hlim
      filter_upwards [(tendsto_order.mp hlim).2 (r₀ - r') hdiff_pos] with k hk
      exact hk.le
    rw [eventually_atTop] at hev_small
    rcases hev_small with ⟨N, hN⟩
    have hgeom := perturbed_linear_recursion_bound T R e hC_pos hr'_pos hr'_lt hTpow hR hrec hN
    let C₀ : ℝ := max 1 C * ‖e N‖ * (r₀ ^ N)⁻¹
    refine (limsup_rpow_le_of_eventually_le_const_mul_pow (C₀ := C₀)
      (fun k ↦ norm_nonneg (e k)) hr₀_pos ?_).trans hr₀_le
    filter_upwards [eventually_ge_atTop N] with k hkN
    rcases Nat.exists_eq_add_of_le hkN with ⟨j, rfl⟩
    calc
      ‖e (N + j)‖ ≤ max 1 C * ‖e N‖ * r₀ ^ j := hgeom j
      _ = C₀ * r₀ ^ (N + j) := by
        dsimp [C₀]
        rw [pow_add]
        have hr₀N_ne : r₀ ^ N ≠ 0 := pow_ne_zero N hr₀_pos.ne'
        field_simp [hr₀N_ne]
  exact ⟨hmain, hmain.trans_lt hT_lt⟩

/-- **Theorem 3.2 for an arbitrary matrix norm (``)**: Under the hypotheses of
Theorem 3.2, the asymptotic linear convergence bound
`limsup_{k → ∞} ν(X_k - XStar)^(1/k) ≤ ρ(L⁻¹ M_{XStar}) < 1` holds for every seminorm (and in
particular every matrix norm) `ν : Matrix n n ℝ → ℝ`. -/
theorem limsup_rpow_seminorm_sub_le_gelfandRadius {A G F M D X₀ XStar : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hQStar : qbehResidual A G F M D XStar = 0)
    (htend : Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar))
    (hrho : gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
      (frechetQBEHOperator G F M XStar)) < 1)
    (ν : Matrix n n ℝ → ℝ) (hν_nonneg : ∀ X, 0 ≤ ν X)
    (hν_smul : ∀ (c : ℝ) (X : Matrix n n ℝ), ν (c • X) = |c| * ν X)
    (hν_add : ∀ X Y : Matrix n n ℝ, ν (X + Y) ≤ ν X + ν Y) :
    limsup (fun k : ℕ ↦ ν (qbehIterSeq hA G F M D X₀ k - XStar) ^ ((k : ℝ)⁻¹)) atTop ≤
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) ∧
    limsup (fun k : ℕ ↦ ν (qbehIterSeq hA G F M D X₀ k - XStar) ^ ((k : ℝ)⁻¹)) atTop < 1 := by
  let Cν : ℝ := ∑ i : n, ∑ j : n, ν (Matrix.single i j 1)
  have hCν_nonneg : 0 ≤ Cν :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hν_nonneg _
  have hν_le : ∀ X : Matrix n n ℝ, ν X ≤ Cν * ‖X‖ := by
    intro X
    have hdecomp : X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℝ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        simp [hjb]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hia]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    have hsum_le : ∀ (s : Finset n) (g : n → Matrix n n ℝ),
        ν (∑ x ∈ s, g x) ≤ ∑ x ∈ s, ν (g x) := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ν (0 : Matrix n n ℝ) = 0 := by
          simpa only [zero_smul, abs_zero, zero_mul] using hν_smul 0 0
        simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hν_add _ _).trans (add_le_add_right ih _)
    calc
      ν X = ν (∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℝ)) := by rw [← hdecomp]
      _ ≤ ∑ i : n, ν (∑ j : n, X i j • Matrix.single i j (1 : ℝ)) := hsum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, ν (X i j • Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hsum_le _ _
      _ = ∑ i : n, ∑ j : n, |X i j| * ν (Matrix.single i j 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hν_smul]
      _ ≤ ∑ i : n, ∑ j : n, ‖X‖ * ν (Matrix.single i j 1) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hij : |X i j| ≤ ‖X‖ := by
          simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm X i j
        exact mul_le_mul_of_nonneg_right hij (hν_nonneg _)
      _ = Cν * ‖X‖ := by
        dsimp [Cν]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmain := (limsup_rpow_norm_sub_le_gelfandRadius hA hQStar htend hrho).1
  have hbdd_norm : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) := by
    refine ⟨(1 : ℝ), ?_⟩
    rw [Filter.eventually_map]
    have hev1 : ∀ᶠ k : ℕ in atTop, ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ≤ 1 := by
      have hsub := htend.sub (tendsto_const_nhds (x := XStar))
      rw [sub_self] at hsub
      have hball : Metric.ball (0 : Matrix n n ℝ) 1 ∈ 𝓝 (0 : Matrix n n ℝ) :=
        Metric.ball_mem_nhds 0 zero_lt_one
      filter_upwards [hsub hball] with k hk
      change qbehIterSeq hA G F M D X₀ k - XStar ∈ Metric.ball 0 1 at hk
      rw [Metric.mem_ball, dist_zero_right] at hk
      exact hk.le
    filter_upwards [hev1, eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
    calc
      ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)
        ≤ (1 : ℝ) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (norm_nonneg _) hk (inv_nonneg.mpr hk_pos.le)
      _ = 1 := Real.one_rpow _
  have hcob_ν : IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ν (qbehIterSeq hA G F M D X₀ k - XStar) ^ ((k : ℝ)⁻¹)) :=
    ⟨0, fun b hb ↦ by
      rw [Filter.eventually_map, Filter.eventually_atTop] at hb
      rcases hb with ⟨N, hN⟩
      exact (Real.rpow_nonneg (hν_nonneg _) _).trans (hN N le_rfl)⟩
  have hbound :
      limsup (fun k : ℕ ↦ ν (qbehIterSeq hA G F M D X₀ k - XStar) ^ ((k : ℝ)⁻¹)) atTop ≤
        gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
          (frechetQBEHOperator G F M XStar)) := by
    refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt (gelfandRadius_nonneg _) hs
    let s' : ℝ :=
      (gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) + s) / 2
    have hs'_gt :
        gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
          (frechetQBEHOperator G F M XStar)) < s' := by dsimp [s']; linarith
    have hs'_lt : s' < s := by dsimp [s']; linarith
    have hs'_pos : 0 < s' := lt_of_le_of_lt (gelfandRadius_nonneg _) hs'_gt
    have hev_norm : ∀ᶠ k in atTop,
        ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹) < s' :=
      eventually_lt_of_limsup_lt (hmain.trans_lt hs'_gt) hbdd_norm
    have hC₁ : 0 < max 1 Cν := lt_of_lt_of_le zero_lt_one (le_max_left 1 Cν)
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hbase : Tendsto (fun k : ℕ ↦ (max 1 Cν) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 ((max 1 Cν) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC₁.ne').tendsto.comp hinv
    rw [Real.rpow_zero] at hbase
    have hlim : Tendsto (fun k : ℕ ↦ (max 1 Cν) ^ ((k : ℝ)⁻¹) * s') atTop (𝓝 (1 * s')) :=
      hbase.mul tendsto_const_nhds
    rw [one_mul] at hlim
    have hev_s : ∀ᶠ k : ℕ in atTop, (max 1 Cν) ^ ((k : ℝ)⁻¹) * s' < s :=
      (tendsto_order.mp hlim).2 s hs'_lt
    refine Filter.limsup_le_of_le hcob_ν ?_
    filter_upwards [hev_norm, hev_s, eventually_ge_atTop 1] with k hk_n hk_s hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
    calc
      ν (qbehIterSeq hA G F M D X₀ k - XStar) ^ ((k : ℝ)⁻¹)
        ≤ (max 1 Cν * ‖qbehIterSeq hA G F M D X₀ k - XStar‖) ^ ((k : ℝ)⁻¹) := by
          refine Real.rpow_le_rpow (hν_nonneg _) ?_ (inv_nonneg.mpr hk_pos.le)
          exact (hν_le _).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cν) (norm_nonneg _))
      _ = (max 1 Cν) ^ ((k : ℝ)⁻¹) *
            ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹) :=
        Real.mul_rpow hC₁.le (norm_nonneg _)
      _ ≤ (max 1 Cν) ^ ((k : ℝ)⁻¹) * s' :=
        mul_le_mul_of_nonneg_left hk_n.le (Real.rpow_nonneg hC₁.le _)
      _ ≤ s := hk_s.le
  exact ⟨hbound, hbound.trans_lt hrho⟩

/-- **Counterexample to omitting Hurwitz stability in Theorem 3.2 (``)**: for the
Hurwitz semi-stable skew-symmetric matrix `A = [[0, -1], [1, 0]]`, `continuousLyapunovMap A 1 = 0`
with `1 ≠ 0`, so the operator `L(X) = A * X + X * Aᵀ` is not invertible. -/
theorem exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two :
    ∃ (A X : Matrix (Fin 2) (Fin 2) ℝ),
      IsHurwitzSemistable A ∧ X ≠ 0 ∧ continuousLyapunovMap A X = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  have hA_semi : IsHurwitzSemistable A := by
    intro z hz
    have hchar : A.charpoly = Polynomial.X ^ 2 + 1 := by
      rw [charpoly_fin_two]
      simp [A, trace, Fin.sum_univ_two, det_fin_two]
    rw [hchar, map_add, map_pow, Polynomial.aeval_X, map_one] at hz
    have hsq : z * z = -1 := by linear_combination hz
    have him : (z * z).im = 0 := by rw [hsq]; simp
    have hre : (z * z).re = -1 := by rw [hsq]; simp
    rw [Complex.mul_im] at him
    rw [Complex.mul_re] at hre
    rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hzr | hzi
    · exact hzr.le
    · exfalso
      rw [hzi] at hre
      nlinarith [sq_nonneg z.re]
  have hL_zero : continuousLyapunovMap A 1 = 0 := by
    rw [continuousLyapunovMap_apply, Matrix.mul_one, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  exact ⟨A, 1, hA_semi, one_ne_zero, hL_zero⟩

/-- **Counterexample to omitting convergence `X_k → XStar` in Theorem 3.2 (``)**: on
`Fin 1` with `A = -1`, `G = F = 1`, `M = 0`, `D = (3 / 4) • 1`, `Z = 0`, `X₀ = (3 / 2) • 1`, and
`XStar = (1 / 2) • 1`, all Theorem 3.1 hypotheses hold (`0 ≤ Z ≤ X₀`, `0 ≤ Q(Z)`, `Q(X₀) ≤ 0`),
`XStar` is a positive semidefinite solution (`0 ≤ XStar`, `Q(XStar) = 0`), and
`gelfandRadius (L⁻¹ ∘ M_{XStar}) = 1 / 2 < 1`, yet `X_k = X₀` for all `k` so
`limsup_{k → ∞} ‖X_k - XStar‖^(1/k) = 1 > gelfandRadius (L⁻¹ ∘ M_{XStar})`. -/
theorem exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one :
    ∃ (A G F M D Z X₀ XStar : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.IsHurwitzStable),
      0 ≤ Z ∧
      0 ≤ qbehResidual A G F M D Z ∧
      Z ≤ X₀ ∧
      qbehResidual A G F M D X₀ ≤ 0 ∧
      0 ≤ XStar ∧
      qbehResidual A G F M D XStar = 0 ∧
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) < 1 ∧
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) <
        limsup (fun k : ℕ ↦
          ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) atTop := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := -1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : Matrix (Fin 1) (Fin 1) ℝ := 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := ((3 : ℝ) / 4) • 1
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let X₀ : Matrix (Fin 1) (Fin 1) ℝ := ((3 : ℝ) / 2) • 1
  let XStar : Matrix (Fin 1) (Fin 1) ℝ := ((1 : ℝ) / 2) • 1
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff]
    intro z hz
    have hchar : A.charpoly = Polynomial.X + 1 := by simp [A, Matrix.charpoly, Matrix.charmatrix]
    rw [hchar, map_add, Polynomial.aeval_X, map_one] at hz
    rw [eq_neg_of_add_eq_zero_left hz]; norm_num
  have hsmul_nonneg : ∀ c : ℝ, 0 ≤ c → (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ c • 1 := by
    intro c hc
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl), fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    nlinarith [sq_nonneg (x 0)]
  have hQZ : 0 ≤ qbehResidual A G F M D Z := by
    rw [qbehResidual_zero]
    exact hsmul_nonneg (3 / 4) (by norm_num)
  have hZX₀ : Z ≤ X₀ := hsmul_nonneg (3 / 2) (by norm_num)
  have hQX₀ : qbehResidual A G F M D X₀ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [qbehResidual_def, A, G, F, M, D, X₀, hadamard_apply]
    norm_num
  have hXStar0 : 0 ≤ XStar := hsmul_nonneg (1 / 2) (by norm_num)
  have hQStar : qbehResidual A G F M D XStar = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [qbehResidual_def, A, G, F, M, D, XStar, hadamard_apply]
    norm_num
  let T : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    (continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp (frechetQBEHOperator G F M XStar)
  have hT_rho : gelfandRadius T ≤ 1 / 2 := by
    refine (gelfandRadius_le_norm T).trans
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Δ ↦ ?_)
    have hL :
        (continuousLyapunovCLE hA).symm (frechetQBEHOperator G F M XStar Δ) =
          ((-1 : ℝ) / 2) • Δ := by
      refine (continuousLyapunovCLE hA).injective ?_
      rw [(continuousLyapunovCLE hA).apply_symm_apply, continuousLyapunovCLE_apply]
      ext a b
      fin_cases a; fin_cases b
      simp [A, G, F, M, XStar, frechetQBEHOperator_apply, hadamard_apply]
      ring
    change ‖(continuousLyapunovCLE hA).symm (frechetQBEHOperator G F M XStar Δ)‖ ≤ 1 / 2 * ‖Δ‖
    rw [hL, norm_smul, Real.norm_eq_abs]
    norm_num
  have hstep₀ : qbehIterStep hA G F M D X₀ = X₀ :=
    (qbehIterStep_eq_self_iff hA G F M D X₀).mpr hQX₀
  have hseq_eq : ∀ k : ℕ, qbehIterSeq hA G F M D X₀ k = X₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [qbehIterSeq_succ, ih, hstep₀]
  have hdiff_norm : ‖X₀ - XStar‖ = 1 := by
    have hsub : X₀ - XStar = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [X₀, XStar]
      norm_num
    rw [hsub, norm_one]
  have hlimsup_eq :
      limsup (fun k : ℕ ↦
        ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) atTop = 1 := by
    have hev : (fun k : ℕ ↦ ‖qbehIterSeq hA G F M D X₀ k - XStar‖ ^ ((k : ℝ)⁻¹)) =ᶠ[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
      rw [hseq_eq k, hdiff_norm, Real.one_rpow]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  refine ⟨A, G, F, M, D, Z, X₀, XStar, hA, le_rfl, hQZ, hZX₀,
    hQX₀.le, hXStar0, hQStar, ?_, ?_⟩
  · change gelfandRadius T < 1
    exact lt_of_le_of_lt hT_rho (by norm_num)
  · change gelfandRadius T < _
    exact lt_of_le_of_lt hT_rho (by rw [hlimsup_eq]; norm_num)

end Theorem32

end Papers.arxiv_2107_03847
