module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.FlowDuality

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Self-Similar Characterization for Curvature Flow (`Theorem c3t2`)

This module defines the self-similar and soliton solution predicates for the curvature flow (CF)
and inverse curvature flow (ICF) on $Q_+^2$, develops Lie algebra $\mathfrak{o}_1(3)$ and
one-parameter isometry derivatives, and formalizes Theorem `c3t2` characterizing self-similar and
soliton solutions to the CF via $k(s) = c + \langle T(s), v \rangle$ (`\eqref{eq2}`).

## Main declarations

- `IsSelfSimilarCurvatureFlowSol`, `IsSolitonCurvatureFlowSol`,
  `IsSelfSimilarInverseCurvatureFlowSol`, `IsSolitonInverseCurvatureFlowSol`: solution predicates.
- `thm_c3t2`, `thm_c3t2_soliton`: self-similar and soliton CF characterization (`\eqref{eq2}`).

## Source correspondence

- `Self_similar_cone2021.tex` Section 1 (`Theorem c3t2`, lines 190–198) and
  Section 2 (proof of `Theorem c3t2`, lines 281–375).
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Self-Similar and Soliton Solution Predicates -/

/-- A spacelike curve `X` on `I` is a self-similar solution to the CF if there exist positive
scalings `f`, $Q_+^2$-isometries `M`, and an open interval `J ∋ 0` realizing a CF evolution. -/
def IsSelfSimilarCurvatureFlowSol (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧
    ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13) (J : Set ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        IsSelfSimilarEvolution Xhat f M X I J ∧ IsCurvatureFlow Xhat X I J

lemma isSelfSimilarCurvatureFlowSol_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsSelfSimilarCurvatureFlowSol X I ↔
      IsSpacelikeCurveOn X I ∧
        ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13) (J : Set ℝ),
          IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
            IsSelfSimilarEvolution Xhat f M X I J ∧ IsCurvatureFlow Xhat X I J := Iff.rfl

/-- A spacelike curve `X` on `I` is a soliton solution to the CF (`f ≡ 1`). -/
def IsSolitonCurvatureFlowSol (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧
    ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (M : ℝ → O13) (J : Set ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        IsSelfSimilarEvolution Xhat (fun _ ↦ 1) M X I J ∧ IsCurvatureFlow Xhat X I J

lemma isSolitonCurvatureFlowSol_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsSolitonCurvatureFlowSol X I ↔
      IsSpacelikeCurveOn X I ∧
        ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (M : ℝ → O13) (J : Set ℝ),
          IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
            IsSelfSimilarEvolution Xhat (fun _ ↦ 1) M X I J ∧ IsCurvatureFlow Xhat X I J :=
  Iff.rfl

/-- A spacelike curve `X` on `I` is a self-similar solution to the ICF. -/
def IsSelfSimilarInverseCurvatureFlowSol (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧
    ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13) (J : Set ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        IsSelfSimilarEvolution Xhat f M X I J ∧ IsInverseCurvatureFlow Xhat X I J

lemma isSelfSimilarInverseCurvatureFlowSol_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsSelfSimilarInverseCurvatureFlowSol X I ↔
      IsSpacelikeCurveOn X I ∧
        ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13) (J : Set ℝ),
          IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
            IsSelfSimilarEvolution Xhat f M X I J ∧ IsInverseCurvatureFlow Xhat X I J :=
  Iff.rfl

/-- A spacelike curve `X` on `I` is a soliton solution to the ICF (`f ≡ 1`). -/
def IsSolitonInverseCurvatureFlowSol (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧
    ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (M : ℝ → O13) (J : Set ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        IsSelfSimilarEvolution Xhat (fun _ ↦ 1) M X I J ∧ IsInverseCurvatureFlow Xhat X I J

lemma isSolitonInverseCurvatureFlowSol_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsSolitonInverseCurvatureFlowSol X I ↔
      IsSpacelikeCurveOn X I ∧
        ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (M : ℝ → O13) (J : Set ℝ),
          IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
            IsSelfSimilarEvolution Xhat (fun _ ↦ 1) M X I J ∧
            IsInverseCurvatureFlow Xhat X I J := Iff.rfl

lemma IsSolitonCurvatureFlowSol.toSelfSimilar {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSolitonCurvatureFlowSol X I) : IsSelfSimilarCurvatureFlowSol X I :=
  let ⟨hX, Xhat, M, J, hJo, hJord, h0J, hss, hCF⟩ := h
  ⟨hX, Xhat, fun _ ↦ 1, M, J, hJo, hJord, h0J, hss, hCF⟩

lemma IsSolitonInverseCurvatureFlowSol.toSelfSimilar {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSolitonInverseCurvatureFlowSol X I) : IsSelfSimilarInverseCurvatureFlowSol X I :=
  let ⟨hX, Xhat, M, J, hJo, hJord, h0J, hss, hICF⟩ := h
  ⟨hX, Xhat, fun _ ↦ 1, M, J, hJo, hJord, h0J, hss, hICF⟩

/-! ### 2. Lie Algebra $\mathfrak{o}_1(3)$, One-Parameter Subgroups, and Orientation Sign -/

private lemma so13Basis_inner_cross (a₁ a₂ a₃ : ℝ) (x y : Fin 3 → ℝ) :
    minkowski3Inner ((a₁ • so13Basis1 + a₂ • so13Basis2 + a₃ • so13Basis3).mulVec x) y =
      minkowski3Inner (minkowski3Cross x y) ![-a₁ - a₂, -a₂, a₃] := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, so13Basis1_mulVec, so13Basis2_mulVec,
    so13Basis3_mulVec, minkowski3Inner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, minkowski3Cross_apply_zero, minkowski3Cross_apply_one,
    minkowski3Cross_apply_two]
  ring

private lemma rotIso23_zero : rotIso23 0 = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ by ext i; fin_cases i <;> simp)

private lemma parabIso2_zero : parabIso2 0 = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ by ext i; fin_cases i <;> simp)

private lemma boostIso12_zero : boostIso12 0 = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ by ext i; fin_cases i <;> simp)

private noncomputable def rotMat23Deriv (θ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -Real.sin θ * w 1 - Real.cos θ * w 2, Real.cos θ * w 1 - Real.sin θ * w 2]

private noncomputable def parabMat2Deriv (θ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![θ * w 0 - θ * w 1 - w 2, θ * w 0 - θ * w 1 - w 2, -w 0 + w 1]

private noncomputable def boostMat12Deriv (θ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sinh θ * w 0 + Real.cosh θ * w 1, Real.cosh θ * w 0 + Real.sinh θ * w 1, 0]

private lemma inner_rotMat23Deriv (θ : ℝ) (x y : Fin 3 → ℝ) :
    minkowski3Inner (rotMat23Deriv θ x) ((rotIso23 θ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) y) =
      minkowski3Inner (minkowski3Cross x y) e1Vec := by
  simp only [rotMat23Deriv, rotIso23_apply, rotMat23_mulVec, minkowski3Inner_apply, e1Vec_def,
    minkowski3Cross_apply_zero, minkowski3Cross_apply_one, minkowski3Cross_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h := Real.cos_sq_add_sin_sq θ
  linear_combination (x 1 * y 2 - x 2 * y 1) * h

private lemma inner_parabMat2Deriv (θ : ℝ) (x y : Fin 3 → ℝ) :
    minkowski3Inner (parabMat2Deriv θ x) ((parabIso2 θ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) y) =
      minkowski3Inner (minkowski3Cross x y) e2Vec := by
  simp only [parabMat2Deriv, parabIso2_apply, parabMat2_mulVec, minkowski3Inner_apply, e2Vec_def,
    minkowski3Cross_apply_zero, minkowski3Cross_apply_one, minkowski3Cross_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma inner_boostMat12Deriv (θ : ℝ) (x y : Fin 3 → ℝ) :
    minkowski3Inner (boostMat12Deriv θ x)
        ((boostIso12 θ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) y) =
      minkowski3Inner (minkowski3Cross x y) e3Vec := by
  simp only [boostMat12Deriv, boostIso12_apply, boostMat12_mulVec, minkowski3Inner_apply,
    e3Vec_def, minkowski3Cross_apply_zero, minkowski3Cross_apply_one, minkowski3Cross_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h := Real.cosh_sq_sub_sinh_sq θ
  linear_combination (x 0 * y 1 - x 1 * y 0) * h

private lemma hasDerivAt_rotIso23 {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t)
    (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ ↦ (rotIso23 (θ τ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w)
      (θ' • rotMat23Deriv (θ t) w) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [rotIso23_apply, rotMat23_mulVec, rotMat23Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero]
    exact hasDerivAt_const t (w 0)
  · simp only [rotIso23_apply, rotMat23_mulVec, rotMat23Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (((hθ.cos).mul_const (w 1)).fun_sub ((hθ.sin).mul_const (w 2))).congr_deriv (by ring)
  · simp only [rotIso23_apply, rotMat23_mulVec, rotMat23Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact (((hθ.sin).mul_const (w 1)).fun_add ((hθ.cos).mul_const (w 2))).congr_deriv (by ring)

private lemma hasDerivAt_parabIso2 {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t)
    (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ ↦ (parabIso2 (θ τ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w)
      (θ' • parabMat2Deriv (θ t) w) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsq : HasDerivAt (fun τ ↦ θ τ ^ 2 / 2) (θ t * θ') t :=
    ((hθ.fun_pow 2).div_const (2 : ℝ)).congr_deriv (by simp; ring)
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [parabIso2_apply, parabMat2_mulVec, parabMat2Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    have h1 := ((((hasDerivAt_const t 1).fun_add hsq).mul_const (w 0)).fun_sub
      (hsq.mul_const (w 1))).fun_sub (hθ.mul_const (w 2))
    exact h1.congr_deriv (by ring)
  · simp only [parabIso2_apply, parabMat2_mulVec, parabMat2Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := ((hsq.mul_const (w 0)).fun_add
      (((hasDerivAt_const t 1).fun_sub hsq).mul_const (w 1))).fun_sub (hθ.mul_const (w 2))
    exact h1.congr_deriv (by ring)
  · simp only [parabIso2_apply, parabMat2_mulVec, parabMat2Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := ((hθ.fun_neg.mul_const (w 0)).fun_add (hθ.mul_const (w 1))).add_const (w 2)
    exact h1.congr_deriv (by ring)

private lemma hasDerivAt_boostIso12 {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t)
    (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ ↦ (boostIso12 (θ τ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w)
      (θ' • boostMat12Deriv (θ t) w) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [boostIso12_apply, boostMat12_mulVec, boostMat12Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    exact (((hθ.cosh).mul_const (w 0)).fun_add ((hθ.sinh).mul_const (w 1))).congr_deriv (by ring)
  · simp only [boostIso12_apply, boostMat12_mulVec, boostMat12Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (((hθ.sinh).mul_const (w 0)).fun_add ((hθ.cosh).mul_const (w 1))).congr_deriv (by ring)
  · simp only [boostIso12_apply, boostMat12_mulVec, boostMat12Deriv, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero]
    exact hasDerivAt_const t (w 2)

private lemma contDiffOn_conjIso (Q : O13) {N : ℝ → O13} {J : Set ℝ}
    (hN : ∀ (w : Fin 3 → ℝ) (p : Fin 3),
      ContDiffOn ℝ ∞ (fun t ↦ (N t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w p) J) :
    ∀ i j : Fin 3, ContDiffOn ℝ ∞
      (fun t ↦ ((((Q⁻¹ * N t * Q : O13) :
        (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) J := fun i j ↦ by
  let u : Fin 3 → ℝ := (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single j 1)
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
  have heq : (fun t ↦ ((((Q⁻¹ * N t * Q : O13) :
      (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) =
      fun t ↦ ∑ p : Fin 3,
        L.toMatrix' i p * (N t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) u p := by
    funext t
    rw [LinearMap.toMatrix'_apply]
    change L ((N t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) u) i = _
    have hmv := LinearMap.toMatrix'_mulVec L ((N t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) u)
    exact (congrFun hmv i).symm
  rw [heq]
  exact ContDiffOn.sum fun p _ ↦ contDiffOn_const.mul (hN u p)

lemma eq_const_of_continuousOn_pm_one {ρ : ℝ → ℝ} {I : Set ℝ}
    (hI_ord : I.OrdConnected) (hρ_cont : ContinuousOn ρ I)
    (hρ_pm : ∀ s ∈ I, ρ s = 1 ∨ ρ s = -1) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {s : ℝ} (hs : s ∈ I) :
    ρ s = ρ s₀ := by
  by_contra hne
  have h0 : ∃ u ∈ I, ρ u = 0 := by
    rcases le_total s s₀ with hle | hle
    · have hseg : Icc s s₀ ⊆ I := hI_ord.out hs hs₀
      rcases hρ_pm s hs with hp | hn <;> rcases hρ_pm s₀ hs₀ with hp0 | hn0
      · exact absurd (hp.trans hp0.symm) hne
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hle (hρ_cont.mono hseg)
          (show (0 : ℝ) ∈ Icc (ρ s₀) (ρ s) from ⟨by linarith, by linarith⟩)
        exact ⟨u, hseg hu, hu0⟩
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hle (hρ_cont.mono hseg)
          (show (0 : ℝ) ∈ Icc (ρ s) (ρ s₀) from ⟨by linarith, by linarith⟩)
        exact ⟨u, hseg hu, hu0⟩
      · exact absurd (hn.trans hn0.symm) hne
    · have hseg : Icc s₀ s ⊆ I := hI_ord.out hs₀ hs
      rcases hρ_pm s hs with hp | hn <;> rcases hρ_pm s₀ hs₀ with hp0 | hn0
      · exact absurd (hp.trans hp0.symm) hne
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hle (hρ_cont.mono hseg)
          (show (0 : ℝ) ∈ Icc (ρ s₀) (ρ s) from ⟨by linarith, by linarith⟩)
        exact ⟨u, hseg hu, hu0⟩
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hle (hρ_cont.mono hseg)
          (show (0 : ℝ) ∈ Icc (ρ s) (ρ s₀) from ⟨by linarith, by linarith⟩)
        exact ⟨u, hseg hu, hu0⟩
      · exact absurd (hn.trans hn0.symm) hne
  obtain ⟨u, hu, hu0⟩ := h0
  rcases hρ_pm u hu with h | h <;> linarith

private lemma exists_const_cross_frame_sign {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ I, minkowski3Cross (X s) (assocCurve X s) = σ • unitTangent X s := by
  let ρ : ℝ → ℝ := fun s ↦
    minkowski3Inner (minkowski3Cross (X s) (assocCurve X s)) (unitTangent X s)
  have hcont_coord : ∀ {f : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ f I →
      ∀ i : Fin 3, ContinuousOn (fun s ↦ f s i) I := fun hf i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).continuous.comp_continuousOn
      hf.continuousOn)
  have hX_c : ∀ i : Fin 3, ContinuousOn (fun s ↦ X s i) I := hcont_coord hX.contDiffOn
  have hY_c : ∀ i : Fin 3, ContinuousOn (fun s ↦ assocCurve X s i) I :=
    hcont_coord (contDiffOn_assocCurve_of_isSpacelike_any hX)
  have hT_c : ∀ i : Fin 3, ContinuousOn (fun s ↦ unitTangent X s i) I :=
    hcont_coord (contDiffOn_unitTangent_of_isSpacelike hX)
  have hρ_cont : ContinuousOn ρ I := by
    have heq : ρ = fun s ↦
        -(-(X s 1 * assocCurve X s 2 - X s 2 * assocCurve X s 1) * unitTangent X s 0) +
          -(X s 0 * assocCurve X s 2 - X s 2 * assocCurve X s 0) * unitTangent X s 1 +
          (X s 0 * assocCurve X s 1 - X s 1 * assocCurve X s 0) * unitTangent X s 2 := by
      funext s
      simp only [ρ, minkowski3Inner_apply, minkowski3Cross_apply_zero, minkowski3Cross_apply_one,
        minkowski3Cross_apply_two]
      ring
    rw [heq]
    exact (((((((hX_c 1).mul (hY_c 2)).sub ((hX_c 2).mul (hY_c 1))).neg).mul (hT_c 0)).neg).add
      ((((((hX_c 0).mul (hY_c 2)).sub ((hX_c 2).mul (hY_c 0))).neg).mul (hT_c 1)))).add
      (((((hX_c 0).mul (hY_c 1)).sub ((hX_c 1).mul (hY_c 0))).mul (hT_c 2)))
  have hρ_pm : ∀ s ∈ I, ρ s = 1 ∨ ρ s = -1 := fun s hs ↦ by
    have hcr := minkowski3Cross_frame_eq_pos_or_neg
      (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
      (minkowski3Inner_assocCurve_self hX hs)
      (minkowski3Inner_unitTangent_self hX hs)
      (minkowski3Inner_X_unitTangent hX hs)
      (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
      (minkowski3Inner_X_assocCurve hX hs)
    rcases hcr with h1 | h1
    · left; dsimp only [ρ]; rw [h1, minkowski3Inner_unitTangent_self hX hs]
    · right; dsimp only [ρ]; rw [h1, minkowski3Inner_neg_left,
        minkowski3Inner_unitTangent_self hX hs]
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  refine ⟨ρ s₀, hρ_pm s₀ hs₀, fun s hs ↦ ?_⟩
  have hρ_eq : ρ s = ρ s₀ :=
    eq_const_of_continuousOn_pm_one hX.ordConnected hρ_cont hρ_pm hs₀ hs
  have hcr := minkowski3Cross_frame_eq_pos_or_neg
    (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
    (minkowski3Inner_assocCurve_self hX hs)
    (minkowski3Inner_unitTangent_self hX hs)
    (minkowski3Inner_X_unitTangent hX hs)
    (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
    (minkowski3Inner_X_assocCurve hX hs)
  rcases hcr with h1 | h1 <;> rcases hρ_pm s hs with h2 | h2
  · rw [h1, ← hρ_eq, h2, one_smul]
  · exfalso; have : ρ s = 1 := by dsimp only [ρ]; rw [h1, minkowski3Inner_unitTangent_self hX hs]
    linarith
  · exfalso; have : ρ s = -1 := by
      dsimp only [ρ]; rw [h1, minkowski3Inner_neg_left, minkowski3Inner_unitTangent_self hX hs]
    linarith
  · rw [h1, ← hρ_eq, h2, neg_one_smul]

/-! ### 3. Characterization of Self-Similar Curvature Flow Solutions (`Theorem c3t2`) -/

private lemma thm_c3t2_forward {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13} {J : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hJ_open : IsOpen J) (h0J : (0 : ℝ) ∈ J)
    (hss : IsSelfSimilarEvolution Xhat f M X I J) (hCF : IsCurvatureFlow Xhat X I J) :
    ∃ (v : Fin 3 → ℝ) (c : ℝ), v ≠ 0 ∧ c = deriv f 0 ∧
      ∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v := by
  let c : ℝ := deriv f 0
  have hf_d0 : HasDerivAt f c 0 :=
    ((hss.contDiff_f.differentiableOn (by simp) 0 h0J).differentiableAt
      (hJ_open.mem_nhds h0J)).hasDerivAt
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    deriv (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) 0
  have hA_d : HasDerivAt
      (fun t ↦ ((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') A 0 := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    exact ((hss.contDiff_M i j).differentiableOn (by simp) 0 h0J |>.differentiableAt
      (hJ_open.mem_nhds h0J)).hasDerivAt
  have hAskew := isSkewMinkowski3_of_hasDerivAt_o13 hss.M_zero hA_d
  obtain ⟨a₁, a₂, a₃, hAeq⟩ := eq_so13Basis_combo hAskew
  let u₀ : Fin 3 → ℝ := ![-a₁ - a₂, -a₂, a₃]
  obtain ⟨σ, hσ, hcross⟩ := exists_const_cross_frame_sign hX
  have hk_raw : ∀ s ∈ I,
      curvature X s = c + minkowski3Inner (unitTangent X s) (σ • u₀) := fun s hs ↦ by
    have hM_s : HasDerivAt (fun t ↦ (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X s))
        (A.mulVec (X s)) 0 := by
      have heq : (fun t ↦ (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X s)) =
          fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix').mulVec
            (X s) := by
        funext t; exact (LinearMap.toMatrix'_mulVec _ _).symm
      rw [heq]
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA_d i) j).mul_const (X s j)
    have hXhat_d : HasDerivAt (Xhat s) (c • X s + A.mulVec (X s)) 0 := by
      have heq : Xhat s =ᶠ[𝓝 0] fun t ↦ f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X s) := by
        filter_upwards [hJ_open.mem_nhds h0J] with t ht; exact hss.eq hs ht
      have hsm := hf_d0.smul hM_s
      rw [hss.f_zero, hss.M_zero, o13_one_apply, one_smul] at hsm
      exact (hsm.congr_deriv (add_comm _ _)).congr_of_eventuallyEq heq
    have hcf := hCF.eq hs h0J
    obtain ⟨_, hY0, hk0⟩ := prop_c3p1 hX hss hs h0J
    have hM0 : M 0 = 1 := hss.M_zero
    rw [hss.f_zero, hM0, o13_one_apply, inv_one, one_smul] at hY0
    rw [hss.f_zero, one_pow, div_one] at hk0
    rw [hXhat_d.deriv, hY0, hk0, minkowski3Inner_add_left, minkowski3Inner_smul_left,
      minkowski3Inner_X_assocCurve hX hs, mul_one, hAeq, so13Basis_inner_cross, hcross s hs,
      minkowski3Inner_smul_left, ← minkowski3Inner_smul_right] at hcf
    exact hcf.symm
  by_cases hu0 : u₀ = 0
  · obtain ⟨s₀, hs₀⟩ := hX.nonempty
    let w₀ : Fin 3 → ℝ := c • X s₀ + assocCurve X s₀
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      have h1 : minkowski3Inner (X s₀) w₀ = 1 := by
        dsimp only [w₀]
        rw [minkowski3Inner_add_right, minkowski3Inner_smul_right,
          (mem_posLightCone_iff.mp (hX.mem_posLightCone hs₀)).2.1,
          minkowski3Inner_X_assocCurve hX hs₀, mul_zero, zero_add]
      rw [h0, minkowski3Inner_zero_right] at h1
      norm_num at h1
    have hk_const : ∀ s ∈ I, curvature X s = c := fun s hs ↦ by
      have h := hk_raw s hs
      rw [hu0, smul_zero, minkowski3Inner_zero_right, add_zero] at h
      exact h
    have hw_const : ∀ s ∈ I, c • X s + assocCurve X s = w₀ := fun s hs ↦ by
      have hd : ∀ u ∈ I, HasDerivAt (fun t ↦ c • X t + assocCurve X t) 0 u := fun u hu ↦ by
        have hx := (hX.hasDerivAt_X hu).const_smul c
        have hx_norm : deriv X u =
            Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) • unitTangent X u := by
          rw [unitTangent_def, smul_smul,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne', one_smul]
        have hx' : HasDerivAt (fun t ↦ c • X t)
            ((Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * c) •
              unitTangent X u) u := by
          refine hx.congr_deriv ?_
          conv_lhs => rw [hx_norm]
          rw [smul_smul, mul_comm c _]
        have hy := hasDerivAt_assocCurve_of_isSpacelike hX hu
        rw [hk_const u hu] at hy
        exact (hx'.fun_add hy).congr_deriv (by rw [neg_smul, add_neg_cancel])
      exact hX.isOpen.is_const_of_deriv_eq_zero hX.ordConnected.isPreconnected
        (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hd u hu).deriv) hs hs₀
    refine ⟨w₀, c, hw₀_ne, rfl, fun s hs ↦ ?_⟩
    rw [← hw_const s hs, minkowski3Inner_add_right, minkowski3Inner_smul_right,
      minkowski3Inner_comm (unitTangent X s) (X s), minkowski3Inner_X_unitTangent hX hs,
      minkowski3Inner_comm (unitTangent X s) (assocCurve X s),
      minkowski3Inner_assocCurve_unitTangent hX hs, mul_zero, add_zero, add_zero, hk_const s hs]
  · refine ⟨σ • u₀, c, ?_, rfl, hk_raw⟩
    rcases hσ with h1 | h1 <;> [rw [h1, one_smul]; rw [h1, neg_one_smul, neg_ne_zero]] <;>
      exact hu0

private lemma thm_c3t2_backward {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {v : Fin 3 → ℝ} {c : ℝ}
    (hX : IsSpacelikeCurveOn X I) (hv : v ≠ 0)
    (hk : ∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v) :
    ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13) (J : Set ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
      (c = 0 → f = fun _ ↦ 1) ∧
      IsSelfSimilarEvolution Xhat f M X I J ∧ IsCurvatureFlow Xhat X I J := by
  obtain ⟨Q, hQ, a, σ_v, ha, hσv, horb⟩ := exists_posLightConeIsometry_map_eq hv
  let Xtilde : ℝ → Fin 3 → ℝ := fun s ↦ (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X s)
  have hXtilde : IsSpacelikeCurveOn Xtilde I := by
    simpa [Xtilde] using isSpacelikeCurveOn_smul_o13 hX one_pos hQ
  obtain ⟨σ_Q, hσQ, hcross_tilde⟩ := exists_const_cross_frame_sign hXtilde
  have hframe_tilde : ∀ s ∈ I,
      unitTangent Xtilde s = (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X s) ∧
      assocCurve Xtilde s = (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X s) := fun s hs ↦ by
    obtain ⟨hT, _, _, hY⟩ := frame_smul_o13 hX one_pos Q hs
    exact ⟨by simpa [Xtilde] using hT, by simpa [Xtilde, inv_one, one_smul] using hY⟩
  let ε : ℝ := σ_Q * σ_v
  have hε_sq : ε * σ_Q = σ_v := by
    dsimp only [ε]; rcases hσQ with h | h <;> simp [h]
  let J : Set ℝ := if c = 0 then Set.univ else {t | 0 < 2 * c * t + 1}
  let f : ℝ → ℝ := if c = 0 then fun _ ↦ 1 else fun t ↦ Real.sqrt (2 * c * t + 1)
  let φ : ℝ → ℝ := if c = 0 then fun t ↦ a * t
    else fun t ↦ (a / c) * Real.log (Real.sqrt (2 * c * t + 1))
  let θ : ℝ → ℝ := fun t ↦ ε * φ t
  have hJ_open : IsOpen J := by
    by_cases hc : c = 0
    · simp [J, hc]
    · simp only [J, hc, ite_false]
      exact isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  have hJ_ord : J.OrdConnected := by
    by_cases hc : c = 0
    · simp [J, hc, ordConnected_univ]
    · simp only [J, hc, ite_false]
      exact ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
        have h1 : 0 < 2 * c * t₁ + 1 := ht₁
        have h2 : 0 < 2 * c * t₂ + 1 := ht₂
        change 0 < 2 * c * t + 1
        rcases le_or_gt c 0 with hcn | hcp <;> nlinarith [ht.1, ht.2]⟩
  have h0J : (0 : ℝ) ∈ J := by by_cases hc : c = 0 <;> simp [J, hc]
  have hf_pos : ∀ t ∈ J, 0 < f t := fun t ht ↦ by
    by_cases hc : c = 0
    · simp [f, hc]
    · simp only [f, J, hc, ite_false] at ht ⊢; exact Real.sqrt_pos.mpr ht
  have hf0 : f 0 = 1 := by by_cases hc : c = 0 <;> simp [f, hc]
  have hf_smooth : ContDiffOn ℝ ∞ f J := by
    by_cases hc : c = 0
    · simp [f, hc, contDiffOn_const]
    · simp only [f, J, hc, ite_false] at *
      exact ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).sqrt fun t ht ↦
        (show 0 < 2 * c * t + 1 from ht).ne'
  have hθ_smooth : ContDiffOn ℝ ∞ θ J := by
    by_cases hc : c = 0
    · simp only [θ, φ, hc, ite_true]
      exact contDiffOn_const.mul (contDiffOn_const.mul contDiffOn_id)
    · simp only [θ, φ, J, hc, ite_false]
      have hsq : ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (2 * c * t + 1)) {t | 0 < 2 * c * t + 1} :=
        ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).sqrt fun t ht ↦
          (show 0 < 2 * c * t + 1 from ht).ne'
      exact contDiffOn_const.mul (contDiffOn_const.mul (hsq.log fun t ht ↦
        (Real.sqrt_pos.mpr ht).ne'))
  have hφ_zero : φ 0 = 0 := by by_cases hc : c = 0 <;> simp [φ, hc]
  have hf_deriv : ∀ t ∈ J, HasDerivAt f (c / f t) t := fun t ht ↦ by
    by_cases hc : c = 0
    · simp [f, hc, hasDerivAt_const]
    · simp only [f, J, hc, ite_false] at ht ⊢
      have hg : HasDerivAt (fun τ ↦ 2 * c * τ + 1) (2 * c) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * c)).add_const 1
      refine (hg.sqrt (show 0 < 2 * c * t + 1 from ht).ne').congr_deriv ?_
      have hsn : Real.sqrt (2 * c * t + 1) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [hsn]
  have hφ_deriv : ∀ t ∈ J, HasDerivAt φ (a / f t ^ 2) t := fun t ht ↦ by
    by_cases hc : c = 0
    · simp only [φ, f, hc, ite_true, one_pow, div_one]
      simpa using (hasDerivAt_id t).const_mul a
    · simp only [φ, f, J, hc, ite_false] at ht ⊢
      have hg : HasDerivAt (fun τ ↦ 2 * c * τ + 1) (2 * c) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * c)).add_const 1
      have hpos : 0 < 2 * c * t + 1 := ht
      have hsq_d := hg.sqrt hpos.ne'
      have hlog_d := (hsq_d.log (Real.sqrt_pos.mpr hpos).ne').const_mul (a / c)
      refine hlog_d.congr_deriv ?_
      have hsn : Real.sqrt (2 * c * t + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Real.sq_sqrt hpos.le, div_div, div_mul_eq_mul_div, mul_assoc,
        Real.mul_self_sqrt hpos.le]
      field_simp [hc, hpos.ne']
  have build_for_family : ∀ (N : ℝ → O13) (e : Fin 3 → ℝ)
      (MatDeriv : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      N 0 = 1 → (∀ θ₀, IsPosLightConeIsometry (N θ₀)) →
      (∀ (w : Fin 3 → ℝ) (p : Fin 3),
        ContDiff ℝ ∞ (fun θ₀ ↦ (N θ₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w p)) →
      (∀ {ψ : ℝ → ℝ} {ψ' t : ℝ} (hψ : HasDerivAt ψ ψ' t) (w : Fin 3 → ℝ),
        HasDerivAt (fun τ ↦ (N (ψ τ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w)
          (ψ' • MatDeriv (ψ t) w) t) →
      (∀ θ₀ x y, minkowski3Inner (MatDeriv θ₀ x)
        ((N θ₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) y) =
        minkowski3Inner (minkowski3Cross x y) e) →
      (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (σ_v * a) • e →
      ∃ (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f' : ℝ → ℝ) (M : ℝ → O13) (J' : Set ℝ),
        IsOpen J' ∧ J'.OrdConnected ∧ (0 : ℝ) ∈ J' ∧
        (c = 0 → f' = fun _ ↦ 1) ∧
        IsSelfSimilarEvolution Xhat f' M X I J' ∧ IsCurvatureFlow Xhat X I J' := by
    intro N e MatDeriv hN0 hNiso hNsm hNderiv hNcross hQv
    let M : ℝ → O13 := fun t ↦ Q⁻¹ * N (θ t) * Q
    let Xhat : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦
      f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)
    have hM0 : M 0 = 1 := by simp [M, θ, hφ_zero, hN0]
    have hMiso : ∀ t ∈ J, IsPosLightConeIsometry (M t) := fun t _ ↦
      isPosLightConeIsometry_mul
        (isPosLightConeIsometry_mul (isPosLightConeIsometry_inv hQ) (hNiso _)) hQ
    have hMsmooth : ∀ i j : Fin 3, ContDiffOn ℝ ∞
        (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) J :=
      contDiffOn_conjIso Q fun w p ↦ (hNsm w p).contDiffOn.comp hθ_smooth (mapsTo_univ _ _)
    have hss : IsSelfSimilarEvolution Xhat f M X I J :=
      IsSelfSimilarEvolution.mk hf_smooth hf_pos hf0 hMsmooth hMiso hM0 fun _ _ _ _ ↦ rfl
    have hXd : ∀ u t, t ∈ J → HasDerivAt (Xhat u)
        (f t • ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
          ((ε * (a / f t ^ 2)) • MatDeriv (θ t) (Xtilde u)) +
          (c / f t) • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) t := fun u t ht ↦ by
      have hdf := hf_deriv t ht
      have hθd := ((hφ_deriv t ht).const_mul ε)
      have hNd := hNderiv hθd (Xtilde u)
      have hMd : HasDerivAt (fun τ ↦ (M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u))
          (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
            ((ε * (a / f t ^ 2)) • MatDeriv (θ t) (Xtilde u))) t := by
        have heq : (fun τ ↦ (M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) =
            fun τ ↦ ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
              ((N (θ τ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Xtilde u)) := by
          funext τ; simp [M, Xtilde]
        rw [heq]
        let QinvL :=
          (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap
        exact QinvL.hasFDerivAt.comp_hasDerivAt t hNd
      exact (hdf.smul hMd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hCF : IsCurvatureFlow Xhat X I J := by
      refine IsCurvatureFlow.mk hX.isOpen hX.ordConnected hX.nonempty hJ_open hJ_ord h0J
        (fun t ht ↦ isSpacelikeCurveOn_smul_o13 hX (hf_pos t ht) (hMiso t ht))
        (fun u _ ↦ by dsimp only [Xhat]; rw [hf0, hM0, o13_one_apply, one_smul])
        (fun u _ t ht ↦ (hXd u t ht).differentiableAt) ?_
      intro u hu t ht
      obtain ⟨_, hYhat, hkhat⟩ := prop_c3p1 hX hss hu ht
      rw [(hXd u t ht).deriv, hYhat, hkhat, minkowski3Inner_add_left, minkowski3Inner_smul_left,
        minkowski3Inner_smul_left, minkowski3Inner_smul_right, minkowski3Inner_smul_right,
        o13_apply_inner, minkowski3Inner_X_assocCurve hX hu, mul_one]
      have hcross_term :
          minkowski3Inner (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
            ((ε * (a / f t ^ 2)) • MatDeriv (θ t) (Xtilde u)))
            ((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X u)) =
          (ε * (a / f t ^ 2)) *
            minkowski3Inner (minkowski3Cross (Xtilde u) (assocCurve Xtilde u)) e := by
        have hM_eq : (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X u) =
            ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
              ((N (θ t) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve Xtilde u)) := by
          simp [M, Xtilde, (hframe_tilde u hu).2]
        rw [hM_eq, map_smul, minkowski3Inner_smul_left, o13_apply_inner, hNcross]
      rw [hcross_term, hcross_tilde u hu, minkowski3Inner_smul_left]
      have hinner_v : minkowski3Inner (unitTangent Xtilde u) e =
          (minkowski3Inner (unitTangent X u) v) / (σ_v * a) := by
        have hT := (hframe_tilde u hu).1
        have h1 : minkowski3Inner (unitTangent X u) v =
            minkowski3Inner (unitTangent Xtilde u)
              ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v) := by
          rw [hT, o13_apply_inner]
        rw [hQv, minkowski3Inner_smul_right] at h1
        have hσne : σ_v ≠ 0 := by rcases hσv with h | h <;> simp [h]
        field_simp [hσne, ha.ne'] at h1 ⊢
        linarith
      rw [hinner_v]
      have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
      have hσne : σ_v ≠ 0 := by rcases hσv with h | h <;> simp [h]
      have he_mul : ε * (a / f t ^ 2) * (σ_Q * (minkowski3Inner (unitTangent X u) v /
          (σ_v * a))) = minkowski3Inner (unitTangent X u) v / f t ^ 2 := by
        have htmp : ε * σ_Q = σ_v := hε_sq
        calc ε * (a / f t ^ 2) *
              (σ_Q * (minkowski3Inner (unitTangent X u) v / (σ_v * a)))
            = (ε * σ_Q) / σ_v * (a / a) * (minkowski3Inner (unitTangent X u) v / f t ^ 2) := by
              ring
          _ = (σ_v / σ_v) * (a / a) * (minkowski3Inner (unitTangent X u) v / f t ^ 2) := by
              rw [htmp]
          _ = minkowski3Inner (unitTangent X u) v / f t ^ 2 := by
              rw [div_self hσne, div_self ha.ne', one_mul, one_mul]
      rw [he_mul, hk u hu]
      field_simp [hft_ne]
      ring
    exact ⟨Xhat, f, M, J, hJ_open, hJ_ord, h0J, fun hc0 ↦ by simp [f, hc0], hss, hCF⟩
  rcases horb with ⟨_, hQeq⟩ | ⟨_, hQeq⟩ | ⟨_, hσ1, hQeq⟩
  · exact build_for_family rotIso23 e1Vec rotMat23Deriv rotIso23_zero
      isPosLightConeIsometry_rotIso23
      (fun w p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
        · simp only [rotIso23_apply, rotMat23_mulVec, Matrix.cons_val_zero]
          exact contDiff_const
        · simp only [rotIso23_apply, rotMat23_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
        · simp only [rotIso23_apply, rotMat23_mulVec, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const))
      (fun hψ w ↦ hasDerivAt_rotIso23 hψ w) inner_rotMat23Deriv hQeq
  · exact build_for_family parabIso2 e2Vec parabMat2Deriv parabIso2_zero
      isPosLightConeIsometry_parabIso2
      (fun w p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
        · simp only [parabIso2_apply, parabMat2_mulVec, Matrix.cons_val_zero]
          exact (((contDiff_const.add ((contDiff_id.pow 2).div_const 2)).mul contDiff_const).sub
            (((contDiff_id.pow 2).div_const 2).mul contDiff_const)).sub
            (contDiff_id.mul contDiff_const)
        · simp only [parabIso2_apply, parabMat2_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact ((((contDiff_id.pow 2).div_const 2).mul contDiff_const).add
            ((contDiff_const.sub ((contDiff_id.pow 2).div_const 2)).mul contDiff_const)).sub
            (contDiff_id.mul contDiff_const)
        · simp only [parabIso2_apply, parabMat2_mulVec, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          exact ((contDiff_id.neg.mul contDiff_const).add (contDiff_id.mul contDiff_const)).add
            contDiff_const)
      (fun hψ w ↦ hasDerivAt_parabIso2 hψ w) inner_parabMat2Deriv hQeq
  · exact build_for_family boostIso12 e3Vec boostMat12Deriv boostIso12_zero
      isPosLightConeIsometry_boostIso12
      (fun w p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
        · simp only [boostIso12_apply, boostMat12_mulVec, Matrix.cons_val_zero]
          exact (Real.contDiff_cosh.mul contDiff_const).add
            (Real.contDiff_sinh.mul contDiff_const)
        · simp only [boostIso12_apply, boostMat12_mulVec, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          exact (Real.contDiff_sinh.mul contDiff_const).add
            (Real.contDiff_cosh.mul contDiff_const)
        · simp only [boostIso12_apply, boostMat12_mulVec, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          exact contDiff_const)
      (fun hψ w ↦ hasDerivAt_boostIso12 hψ w) inner_boostMat12Deriv (by simpa [hσ1] using hQeq)

private lemma thm_c3t2_any {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I) :
    (IsSelfSimilarCurvatureFlowSol X I ↔
      ∃ (v : Fin 3 → ℝ) (c : ℝ), v ≠ 0 ∧
        ∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v) ∧
    (IsSolitonCurvatureFlowSol X I ↔
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ s ∈ I, curvature X s = minkowski3Inner (unitTangent X s) v) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, Xhat, f, M, J, hJo, _, h0J, hss, hCF⟩
    obtain ⟨v, c, hv, _, hcurv⟩ := thm_c3t2_forward hX hJo h0J hss hCF
    exact ⟨v, c, hv, hcurv⟩
  · rintro ⟨v, c, hv, hcurv⟩
    obtain ⟨Xhat, f, M, J, hJo, hJord, h0J, _, hss, hCF⟩ := thm_c3t2_backward hX hv hcurv
    exact ⟨hX, Xhat, f, M, J, hJo, hJord, h0J, hss, hCF⟩
  · rintro ⟨_, Xhat, M, J, hJo, _, h0J, hss, hCF⟩
    obtain ⟨v, c, hv, hc, hcurv⟩ := thm_c3t2_forward hX hJo h0J hss hCF
    have hc0 : c = 0 := by rw [hc]; simp
    exact ⟨v, hv, fun s hs ↦ by simpa [hc0] using hcurv s hs⟩
  · rintro ⟨v, hv, hcurv⟩
    obtain ⟨Xhat, f, M, J, hJo, hJord, h0J, hf1, hss, hCF⟩ :=
      thm_c3t2_backward hX hv (c := 0) fun s hs ↦ by simpa using hcurv s hs
    exact ⟨hX, Xhat, M, J, hJo, hJord, h0J, by simpa [hf1 rfl] using hss, hCF⟩

/-- **Theorem `c3t2`** (`\label{c3t2}`, lines 192–198): a spacelike curve $X : I \to Q_+^2$ is a
self-similar solution to the CF if and only if there exist $v \in \mathbb{R}_1^3 \setminus \{0\}$
and $c \in \mathbb{R}$ such that $c + \langle T(s), v \rangle = k(s)$ for all $s \in I$
(generalizing the arc-length-parametrized statement). In particular, $X$ is a soliton solution
to the CF whenever $c = 0$. -/
theorem thm_c3t2 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I) :
    (IsSelfSimilarCurvatureFlowSol X I ↔
      ∃ (v : Fin 3 → ℝ) (c : ℝ), v ≠ 0 ∧
        ∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v) ∧
    (∀ {v : Fin 3 → ℝ}, v ≠ 0 →
      (∀ s ∈ I, curvature X s = minkowski3Inner (unitTangent X s) v) →
      IsSolitonCurvatureFlowSol X I) :=
  ⟨(thm_c3t2_any hX).1, fun hv hk ↦ (thm_c3t2_any hX).2.mpr ⟨_, hv, hk⟩⟩

/-- **Soliton equivalence for Theorem `c3t2`**: `X` is a soliton solution to the CF if and only if
$k(s) = \langle T(s), v \rangle$ for some nonzero $v \in \mathbb{R}_1^3 \setminus \{0\}$. -/
theorem thm_c3t2_soliton {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I) :
    IsSolitonCurvatureFlowSol X I ↔
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ s ∈ I, curvature X s = minkowski3Inner (unitTangent X s) v :=
  (thm_c3t2_any hX).2

end Papers.arxiv_2109_03677
