module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Runge–Kutta Adjoints, Hager Transformation, and Reduced Gradient

Formalization of the discrete state equations, block Jacobians and their Hilbert-space transposes,
contraction invertibility, block discrete adjoint equations, Hager's adjoint Runge–Kutta
transformation, discrete reduced gradient identity, 3-stage Radau IIA witness, and the source
`R(k+1)` index erratum counterexample from Section 5 (`sec_discrete_EqnsPI.tex`, lines 5–453) of
Pytlak and Suski (`arXiv:2101.05829`), grounded in the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped InnerProductSpace ContinuousLinearMap

namespace Papers.arxiv_2101_05829

/-! ### 1. Augmented Discrete State Vector and Runge–Kutta Residual -/

section AugmentedResidual

/-- Augmented stage-and-state vector `(x₁, ..., x_s, x)` in `(Fin s → E) × E`. -/
abbrev AugmentedVec (s : ℕ) (E : Type*) := (Fin s → E) × E

section Inner

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Block inner product `⟪X, Y⟫_aug = ∑ i, ⟪X.1 i, Y.1 i⟫ + ⟪X.2, Y.2⟫` on
`AugmentedVec s E`. -/
noncomputable def augInner (X Y : AugmentedVec s E) : ℝ :=
  (∑ i : Fin s, ⟪X.1 i, Y.1 i⟫_ℝ) + ⟪X.2, Y.2⟫_ℝ

/-- Definitional unfolding of `augInner`. -/
theorem augInner_def :
    (augInner (s := s) (E := E)) =
      fun X Y ↦ (∑ i : Fin s, ⟪X.1 i, Y.1 i⟫_ℝ) + ⟪X.2, Y.2⟫_ℝ := by rfl

/-- Evaluation formula for `augInner`. -/
@[simp, grind =]
theorem augInner_apply (X Y : AugmentedVec s E) :
    augInner X Y = (∑ i : Fin s, ⟪X.1 i, Y.1 i⟫_ℝ) + ⟪X.2, Y.2⟫_ℝ := by rfl

/-- Symmetry of `augInner`. -/
theorem augInner_comm (X Y : AugmentedVec s E) : augInner X Y = augInner Y X := by
  simp only [augInner_apply, real_inner_comm]

/-- Left additivity of `augInner`. -/
theorem augInner_add_left (X Y Z : AugmentedVec s E) :
    augInner (X + Y) Z = augInner X Z + augInner Y Z := by
  simp only [augInner_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left,
    Finset.sum_add_distrib]
  ring

/-- Right additivity of `augInner`. -/
theorem augInner_add_right (X Y Z : AugmentedVec s E) :
    augInner X (Y + Z) = augInner X Y + augInner X Z := by
  simp only [augInner_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
    Finset.sum_add_distrib]
  ring

/-- Left scalar linearity of `augInner`. -/
theorem augInner_smul_left (c : ℝ) (X Y : AugmentedVec s E) :
    augInner (c • X) Y = c * augInner X Y := by
  simp only [augInner_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left,
    ← Finset.mul_sum]
  ring

/-- Right scalar linearity of `augInner`. -/
theorem augInner_smul_right (c : ℝ) (X Y : AugmentedVec s E) :
    augInner X (c • Y) = c * augInner X Y := by
  simp only [augInner_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_right,
    ← Finset.mul_sum]
  ring

/-- Nonnegativity of `augInner X X`. -/
theorem augInner_self_nonneg (X : AugmentedVec s E) : 0 ≤ augInner X X := by
  rw [augInner_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ real_inner_self_nonneg) real_inner_self_nonneg

/-- Definiteness of `augInner`: `augInner X X = 0 ↔ X = 0`. -/
theorem augInner_self_eq_zero_iff (X : AugmentedVec s E) : augInner X X = 0 ↔ X = 0 := by
  rw [augInner_apply, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ real_inner_self_nonneg) real_inner_self_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ real_inner_self_nonneg]
  simp [Prod.ext_iff, funext_iff]

/-- Non-degeneracy of `augInner`: equality of pairings against all test vectors implies equality
in `AugmentedVec s E`. -/
theorem eq_of_forall_augInner_eq {R₁ R₂ : AugmentedVec s E}
    (h : ∀ Z : AugmentedVec s E, augInner Z R₁ = augInner Z R₂) : R₁ = R₂ := by
  classical
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · have hi := h (Pi.single i (R₁.1 i - R₂.1 i), 0)
    simp only [augInner_apply, inner_zero_left, add_zero] at hi
    have hs : ∀ (R : Fin s → E) (j : Fin s),
        ⟪(Pi.single i (R₁.1 i - R₂.1 i) : Fin s → E) j, R j⟫_ℝ =
          if j = i then ⟪R₁.1 i - R₂.1 i, R i⟫_ℝ else 0 := fun R j ↦ by
      by_cases hj : j = i <;> simp [hj]
    simp_rw [hs R₁.1, hs R₂.1] at hi
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    exact sub_eq_zero.mp <|
      (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_right, hi, sub_self])
  · have h0 := h (0, R₁.2 - R₂.2)
    simp only [augInner_apply, Pi.zero_apply, inner_zero_left,
      Finset.sum_const_zero, zero_add] at h0
    exact sub_eq_zero.mp <|
      (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_right, h0, sub_self])

end Inner

section Residual

variable {s : ℕ} {E U : Type*} [AddCommGroup E] [Module ℝ E]

/-- Augmented discrete Runge–Kutta residual `F(X^+, X, u)` for one integration step of size `h`,
encoding both the internal stage equations and the step readout equation. -/
def rkDiscreteResidual (T : ButcherTableau s) (f : E → U → E) (h : ℝ)
    (Xp X : AugmentedVec s E) (u : U) : AugmentedVec s E :=
  (fun i ↦ Xp.1 i - X.2 - h • ∑ j : Fin s, T.matrix i j • f (Xp.1 j) u,
   Xp.2 - X.2 - h • ∑ i : Fin s, T.weights i • f (Xp.1 i) u)

/-- Definitional unfolding of `rkDiscreteResidual`. -/
theorem rkDiscreteResidual_def (T : ButcherTableau s) (f : E → U → E) (h : ℝ) :
    (rkDiscreteResidual T f h : AugmentedVec s E → AugmentedVec s E → U → AugmentedVec s E) =
      fun Xp X u ↦
        (fun i ↦ Xp.1 i - X.2 - h • ∑ j : Fin s, T.matrix i j • f (Xp.1 j) u,
         Xp.2 - X.2 - h • ∑ i : Fin s, T.weights i • f (Xp.1 i) u) := by rfl

/-- Evaluation formula for `rkDiscreteResidual`. -/
@[simp, grind =]
theorem rkDiscreteResidual_apply (T : ButcherTableau s) (f : E → U → E) (h : ℝ)
    (Xp X : AugmentedVec s E) (u : U) :
    rkDiscreteResidual T f h Xp X u =
      (fun i ↦ Xp.1 i - X.2 - h • ∑ j : Fin s, T.matrix i j • f (Xp.1 j) u,
       Xp.2 - X.2 - h • ∑ i : Fin s, T.weights i • f (Xp.1 i) u) := by rfl

/-- Vanishing of the augmented discrete residual `F(X^+, X, u) = 0` is equivalent to `Xp.1`
solving the Runge–Kutta stage equation from `X.2` and `Xp.2` matching `T.stageOut`. -/
theorem rkDiscreteResidual_eq_zero_iff (T : ButcherTableau s) (f : E → U → E) (h : ℝ)
    (Xp X : AugmentedVec s E) (u : U) :
    rkDiscreteResidual T f h Xp X u = 0 ↔
      T.IsStageSolution (fun x ↦ f x u) h X.2 Xp.1 ∧
        Xp.2 = T.stageOut (fun x ↦ f x u) h X.2 Xp.1 := by
  rw [rkDiscreteResidual_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
    T.isStageSolution_iff_forall, T.stageOut_apply]
  simp only [Pi.zero_apply, sub_sub, sub_eq_zero]
  exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl

/-- Component-wise characterization of `rkDiscreteResidual T f h Xp X u = 0`. -/
theorem rkDiscreteResidual_eq_zero_iff_steps (T : ButcherTableau s) (f : E → U → E) (h : ℝ)
    (Xp X : AugmentedVec s E) (u : U) :
    rkDiscreteResidual T f h Xp X u = 0 ↔
      (∀ i : Fin s, Xp.1 i = X.2 + h • ∑ j : Fin s, T.matrix i j • f (Xp.1 j) u) ∧
        Xp.2 = X.2 + h • ∑ i : Fin s, T.weights i • f (Xp.1 i) u := by
  rw [rkDiscreteResidual_eq_zero_iff, T.isStageSolution_iff_forall, T.stageOut_apply]
  exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl

end Residual

end AugmentedResidual

/-! ### 2. Exact Block Jacobians `F_{X^+}`, `F_X`, `F_u` and Hilbert Adjoints -/

section Jacobians

section ForwardJacobians

section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact block Jacobian `F_{X^+}` of `rkDiscreteResidual` with respect to `Xp`. -/
noncomputable def discreteJacXp (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ) :
    AugmentedVec s E →L[ℝ] AugmentedVec s E :=
  let proj := fun j : Fin s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
      (ContinuousLinearMap.fst ℝ (Fin s → E) E)
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦
      proj i - h • ∑ j : Fin s, T.matrix i j • (fx j).comp (proj j))
    (ContinuousLinearMap.snd ℝ (Fin s → E) E -
      h • ∑ i : Fin s, T.weights i • (fx i).comp (proj i))

/-- Definitional unfolding of `discreteJacXp`. -/
theorem discreteJacXp_def (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ) :
    discreteJacXp T fx h =
      let proj := fun j : Fin s ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
          (ContinuousLinearMap.fst ℝ (Fin s → E) E)
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun i ↦
          proj i - h • ∑ j : Fin s, T.matrix i j • (fx j).comp (proj j))
        (ContinuousLinearMap.snd ℝ (Fin s → E) E -
          h • ∑ i : Fin s, T.weights i • (fx i).comp (proj i)) := by rfl

/-- Evaluation formula for `discreteJacXp`. -/
@[simp, grind =]
theorem discreteJacXp_apply (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (Z : AugmentedVec s E) :
    discreteJacXp T fx h Z =
      (fun i ↦ Z.1 i - h • ∑ j : Fin s, T.matrix i j • fx j (Z.1 j),
       Z.2 - h • ∑ i : Fin s, T.weights i • fx i (Z.1 i)) := by
  rw [discreteJacXp_def]
  ext i <;> simp

end

/-- Exact block Jacobian `F_X` of `rkDiscreteResidual` with respect to `X`. -/
noncomputable def discreteJacX (s : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AugmentedVec s E →L[ℝ] AugmentedVec s E :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun _ ↦ -ContinuousLinearMap.snd ℝ (Fin s → E) E)
    (-ContinuousLinearMap.snd ℝ (Fin s → E) E)

/-- Definitional unfolding of `discreteJacX`. -/
theorem discreteJacX_def (s : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    discreteJacX s E =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun _ ↦ -ContinuousLinearMap.snd ℝ (Fin s → E) E)
        (-ContinuousLinearMap.snd ℝ (Fin s → E) E) := by rfl

/-- Evaluation formula for `discreteJacX`. -/
@[simp, grind =]
theorem discreteJacX_apply (s : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : AugmentedVec s E) :
    discreteJacX s E Z = (fun _ ↦ -Z.2, -Z.2) := by
  rw [discreteJacX_def]
  ext i <;> simp

/-- Fréchet differentiability of `rkDiscreteResidual` with respect to `X`. -/
theorem hasFDerivAt_rkDiscreteResidual_X {s : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) (f : E → U → E) (h : ℝ)
    (Xp X : AugmentedVec s E) (u : U) :
    HasFDerivAt (fun Z ↦ rkDiscreteResidual T f h Xp Z u) (discreteJacX s E) X := by
  have heq : (fun Z ↦ rkDiscreteResidual T f h Xp Z u) =
      fun Z ↦ discreteJacX s E Z + rkDiscreteResidual T f h Xp 0 u := by
    funext Z
    ext i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [heq]
  exact (discreteJacX s E).hasFDerivAt.add_const _

section
variable {s : ℕ} {E U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet differentiability of `rkDiscreteResidual` with respect to `Xp`. -/
theorem hasFDerivAt_rkDiscreteResidual_Xp (T : ButcherTableau s) {f : E → U → E} {h : ℝ}
    {Xp X : AugmentedVec s E} {u : U} {fx : Fin s → (E →L[ℝ] E)}
    (hf : ∀ j : Fin s, HasFDerivAt (fun x ↦ f x u) (fx j) (Xp.1 j)) :
    HasFDerivAt (fun Z ↦ rkDiscreteResidual T f h Z X u) (discreteJacXp T fx h) Xp := by
  let proj := fun j : Fin s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
      (ContinuousLinearMap.fst ℝ (Fin s → E) E)
  have hfx : ∀ j : Fin s,
      HasFDerivAt (fun Z : AugmentedVec s E ↦ f (Z.1 j) u) ((fx j).comp (proj j)) Xp :=
    fun j ↦ (hf j).comp (f := fun Z : AugmentedVec s E ↦ Z.1 j) Xp (proj j).hasFDerivAt
  have hfst : HasFDerivAt
      (fun Z : AugmentedVec s E ↦ fun i ↦
        Z.1 i - X.2 - h • ∑ j : Fin s, T.matrix i j • f (Z.1 j) u)
      (ContinuousLinearMap.pi fun i ↦
        proj i - h • ∑ j : Fin s, T.matrix i j • (fx j).comp (proj j)) Xp :=
    hasFDerivAt_pi'.2 fun i ↦ ((proj i).hasFDerivAt.sub_const X.2).sub
      ((HasFDerivAt.fun_sum fun j _ ↦ (hfx j).const_smul (T.matrix i j)).const_smul h)
  have hsnd : HasFDerivAt
      (fun Z : AugmentedVec s E ↦ Z.2 - X.2 - h • ∑ i : Fin s, T.weights i • f (Z.1 i) u)
      (ContinuousLinearMap.snd ℝ (Fin s → E) E -
        h • ∑ i : Fin s, T.weights i • (fx i).comp (proj i)) Xp :=
    ((ContinuousLinearMap.snd ℝ (Fin s → E) E).hasFDerivAt.sub_const X.2).sub
      ((HasFDerivAt.fun_sum fun i _ ↦ (hfx i).const_smul (T.weights i)).const_smul h)
  rw [discreteJacXp_def]
  exact hfst.prodMk hsnd

end

section
variable {s : ℕ} {E U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Exact block Jacobian `F_u` of `rkDiscreteResidual` with respect to `u`. -/
noncomputable def discreteJacU (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) :
    U →L[ℝ] AugmentedVec s E :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦ -(h • ∑ j : Fin s, T.matrix i j • fu j))
    (-(h • ∑ i : Fin s, T.weights i • fu i))

/-- Definitional unfolding of `discreteJacU`. -/
theorem discreteJacU_def (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) :
    discreteJacU T fu h =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun i ↦ -(h • ∑ j : Fin s, T.matrix i j • fu j))
        (-(h • ∑ i : Fin s, T.weights i • fu i)) := by rfl

/-- Evaluation formula for `discreteJacU`. -/
@[simp, grind =]
theorem discreteJacU_apply (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) (w : U) :
    discreteJacU T fu h w =
      (fun i ↦ -(h • ∑ j : Fin s, T.matrix i j • fu j w),
       -(h • ∑ i : Fin s, T.weights i • fu i w)) := by
  rw [discreteJacU_def]; ext i <;> simp

/-- Fréchet differentiability of `rkDiscreteResidual` with respect to `u`. -/
theorem hasFDerivAt_rkDiscreteResidual_u (T : ButcherTableau s) {f : E → U → E} {h : ℝ}
    {Xp X : AugmentedVec s E} {u : U} {fu : Fin s → (U →L[ℝ] E)}
    (hf : ∀ j : Fin s, HasFDerivAt (fun w ↦ f (Xp.1 j) w) (fu j) u) :
    HasFDerivAt (fun w ↦ rkDiscreteResidual T f h Xp X w) (discreteJacU T fu h) u := by
  have hfst : HasFDerivAt
      (fun w : U ↦ fun i ↦ Xp.1 i - X.2 - h • ∑ j : Fin s, T.matrix i j • f (Xp.1 j) w)
      (ContinuousLinearMap.pi fun i ↦ -(h • ∑ j : Fin s, T.matrix i j • fu j)) u :=
    hasFDerivAt_pi'.2 fun i ↦ ((HasFDerivAt.fun_sum fun j _ ↦
      (hf j).const_smul (T.matrix i j)).const_smul h).const_sub (Xp.1 i - X.2)
  have hsnd : HasFDerivAt
      (fun w : U ↦ Xp.2 - X.2 - h • ∑ i : Fin s, T.weights i • f (Xp.1 i) w)
      (-(h • ∑ i : Fin s, T.weights i • fu i)) u :=
    ((HasFDerivAt.fun_sum fun i _ ↦
      (hf i).const_smul (T.weights i)).const_smul h).const_sub (Xp.2 - X.2)
  rw [discreteJacU_def]
  exact hfst.prodMk hsnd

end

end ForwardJacobians

section AdjointJacobians

section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact Hilbert-space transpose `F_{X^+}^T` of `discreteJacXp`. -/
noncomputable def discreteJacXpAdj (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ) :
    AugmentedVec s E →L[ℝ] AugmentedVec s E :=
  let proj := fun j : Fin s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
      (ContinuousLinearMap.fst ℝ (Fin s → E) E);
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦
      proj i - h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint.comp (proj j) -
        (h * T.weights i) • (fx i).adjoint.comp (ContinuousLinearMap.snd ℝ (Fin s → E) E))
    (ContinuousLinearMap.snd ℝ (Fin s → E) E)

/-- Definitional unfolding of `discreteJacXpAdj`. -/
theorem discreteJacXpAdj_def (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ) :
    discreteJacXpAdj T fx h =
      let proj := fun j : Fin s ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
          (ContinuousLinearMap.fst ℝ (Fin s → E) E);
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun i ↦
          proj i - h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint.comp (proj j) -
            (h * T.weights i) • (fx i).adjoint.comp (ContinuousLinearMap.snd ℝ (Fin s → E) E))
        (ContinuousLinearMap.snd ℝ (Fin s → E) E) := by rfl

/-- Evaluation formula for `discreteJacXpAdj`. -/
@[simp, grind =]
theorem discreteJacXpAdj_apply (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (R : AugmentedVec s E) :
    discreteJacXpAdj T fx h R =
      (fun i ↦ R.1 i - h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint (R.1 j) -
        (h * T.weights i) • (fx i).adjoint R.2,
       R.2) := by
  rw [discreteJacXpAdj_def]; ext i <;> simp

end

/-- Exact Hilbert-space transpose `F_X^T` of `discreteJacX`. -/
noncomputable def discreteJacXAdj (s : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : AugmentedVec s E →L[ℝ] AugmentedVec s E :=
  let proj := fun j : Fin s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
      (ContinuousLinearMap.fst ℝ (Fin s → E) E);
  ContinuousLinearMap.prod 0
    (-((∑ i : Fin s, proj i) + ContinuousLinearMap.snd ℝ (Fin s → E) E))

/-- Definitional unfolding of `discreteJacXAdj`. -/
theorem discreteJacXAdj_def (s : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    discreteJacXAdj s E =
      let proj := fun j : Fin s ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
          (ContinuousLinearMap.fst ℝ (Fin s → E) E);
      ContinuousLinearMap.prod 0
        (-((∑ i : Fin s, proj i) + ContinuousLinearMap.snd ℝ (Fin s → E) E)) := by rfl

/-- Evaluation formula for `discreteJacXAdj`. -/
@[simp, grind =]
theorem discreteJacXAdj_apply (s : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : AugmentedVec s E) :
    discreteJacXAdj s E R = (0, -((∑ i : Fin s, R.1 i) + R.2)) := by
  rw [discreteJacXAdj_def]; ext i <;> simp

section
variable {s : ℕ} {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Exact Hilbert-space transpose `F_u^T` of `discreteJacU`. -/
noncomputable def discreteJacUAdj (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) :
    AugmentedVec s E →L[ℝ] U :=
  let proj := fun j : Fin s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
      (ContinuousLinearMap.fst ℝ (Fin s → E) E);
  -(h • (∑ i : Fin s, ∑ j : Fin s, T.matrix i j • (fu j).adjoint.comp (proj i)) +
    h • ∑ i : Fin s, T.weights i • (fu i).adjoint.comp (ContinuousLinearMap.snd ℝ (Fin s → E) E))

/-- Definitional unfolding of `discreteJacUAdj`. -/
theorem discreteJacUAdj_def (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) :
    discreteJacUAdj T fu h =
      let proj := fun j : Fin s ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) j).comp
          (ContinuousLinearMap.fst ℝ (Fin s → E) E);
      -(h • (∑ i : Fin s, ∑ j : Fin s, T.matrix i j • (fu j).adjoint.comp (proj i)) +
        h • ∑ i : Fin s, T.weights i •
          (fu i).adjoint.comp (ContinuousLinearMap.snd ℝ (Fin s → E) E)) := by rfl

/-- Evaluation formula for `discreteJacUAdj`. -/
@[simp, grind =]
theorem discreteJacUAdj_apply (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ)
    (R : AugmentedVec s E) :
    discreteJacUAdj T fu h R =
      -(h • (∑ i : Fin s, ∑ j : Fin s, T.matrix i j • (fu j).adjoint (R.1 i)) +
        h • ∑ i : Fin s, T.weights i • (fu i).adjoint R.2) := by
  rw [discreteJacUAdj_def]; simp

end

section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact transpose pairing identity for `F_{X^+}` and `F_{X^+}^T` under `augInner`. -/
theorem augInner_discreteJacXp_eq (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (Z R : AugmentedVec s E) :
    augInner (discreteJacXp T fx h Z) R = augInner Z (discreteJacXpAdj T fx h R) := by
  simp only [augInner_apply, discreteJacXp_apply, discreteJacXpAdj_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_sum, sum_inner, ContinuousLinearMap.adjoint_inner_right, Finset.sum_sub_distrib]
  have hswap :
      (∑ x : Fin s, h * ∑ x_1 : Fin s, T.matrix x x_1 * ⟪(fx x_1) (Z.1 x_1), R.1 x⟫_ℝ) =
        ∑ x : Fin s, h * ∑ x_1 : Fin s, T.matrix x_1 x * ⟪(fx x) (Z.1 x), R.1 x_1⟫_ℝ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hwt : h * ∑ i : Fin s, T.weights i * ⟪(fx i) (Z.1 i), R.2⟫_ℝ =
      ∑ i : Fin s, h * T.weights i * ⟪(fx i) (Z.1 i), R.2⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, hwt]; ring

end

/-- Exact transpose pairing identity for `F_X` and `F_X^T` under `augInner`. -/
theorem augInner_discreteJacX_eq (s : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Z R : AugmentedVec s E) :
    augInner (discreteJacX s E Z) R = augInner Z (discreteJacXAdj s E R) := by
  simp only [augInner_apply, discreteJacX_apply, discreteJacXAdj_apply,
    Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, zero_add, inner_neg_left,
    inner_neg_right, inner_add_right, inner_sum, Finset.sum_neg_distrib]
  ring

section
variable {s : ℕ} {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Exact transpose pairing identity for `F_u` and `F_u^T`. -/
theorem augInner_discreteJacU_eq (T : ButcherTableau s) (fu : Fin s → (U →L[ℝ] E)) (h : ℝ)
    (w : U) (R : AugmentedVec s E) :
    augInner (discreteJacU T fu h w) R = ⟪w, discreteJacUAdj T fu h R⟫_ℝ := by
  simp only [augInner_apply, discreteJacU_apply, discreteJacUAdj_apply,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    inner_add_right, inner_sum, Finset.sum_neg_distrib,
    ContinuousLinearMap.adjoint_inner_right, sum_inner, ← Finset.mul_sum]
  ring

end

end AdjointJacobians

end Jacobians

/-! ### 3. Contraction Invertibility of `F_{X^+}` and `F_{X^+}^T` -/

section Invertibility

section ForwardInvertibility

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def stageJacStep (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E))
    (h : ℝ) (rhs : Fin s → E) (Y : Fin s → E) (i : Fin s) : E :=
  rhs i + h • ∑ j : Fin s, T.matrix i j • fx j (Y j)

omit [CompleteSpace E] in
private theorem contractingWith_stageJacStep (T : ButcherTableau s)
    {fx : Fin s → (E →L[ℝ] E)} {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (rhs : Fin s → E) :
    ContractingWith
      ⟨|h| * T.rowSumNorm * L,
        mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL⟩
      (stageJacStep T fx h rhs) := by
  have hθ0 : 0 ≤ |h| * T.rowSumNorm * L :=
    mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  refine ⟨by exact_mod_cast hh, LipschitzWith.of_dist_le_mul fun Y W ↦ ?_⟩
  change dist (stageJacStep T fx h rhs Y) (stageJacStep T fx h rhs W) ≤
    (|h| * T.rowSumNorm * L) * dist Y W
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0 (norm_nonneg _))).2 fun i ↦ ?_
  have hdiff : stageJacStep T fx h rhs Y i - stageJacStep T fx h rhs W i =
      h • ∑ j : Fin s, T.matrix i j • fx j (Y j - W j) := by
    simp only [stageJacStep, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib,
      map_sub]
  rw [Pi.sub_apply, hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ j : Fin s, T.matrix i j • fx j (Y j - W j)‖
        ≤ |h| * ∑ j : Fin s, ‖T.matrix i j • fx j (Y j - W j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ j : Fin s, |T.matrix i j| * ‖fx j (Y j - W j)‖ := by
          simp [norm_smul]
    _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (L * ‖Y - W‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm (fx j) (Y j - W j)).trans
              (mul_le_mul (hfx j) (norm_le_pi_norm (Y - W) j) (norm_nonneg _) hL))
            (abs_nonneg _)) (abs_nonneg h)
    _ = |h| * (∑ j : Fin s, |T.matrix i j|) * L * ‖Y - W‖ := by
          rw [← Finset.sum_mul]; ring
    _ ≤ |h| * T.rowSumNorm * L * ‖Y - W‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h)) hL)
            (norm_nonneg _)

/-- Unique solvability of `F_{X^+} Z = Λ` under the contraction bound `|h| * ‖A‖_∞ * L < 1`. -/
theorem existsUnique_discreteJacXp_eq (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Λ : AugmentedVec s E) :
    ∃! Z : AugmentedVec s E, discreteJacXp T fx h Z = Λ := by
  have hcontr := contractingWith_stageJacStep T hL hfx hh Λ.1
  let Ystar : Fin s → E := hcontr.fixedPoint (stageJacStep T fx h Λ.1)
  have hfix : stageJacStep T fx h Λ.1 Ystar = Ystar := hcontr.fixedPoint_isFixedPt
  refine ⟨(Ystar, Λ.2 + h • ∑ i : Fin s, T.weights i • fx i (Ystar i)), ?_, fun Z hZ ↦ ?_⟩
  · dsimp only
    rw [discreteJacXp_apply, Prod.ext_iff]
    refine ⟨funext fun i ↦ ?_, by simp⟩
    dsimp only
    have hi : Ystar i = Λ.1 i + h • ∑ j : Fin s, T.matrix i j • fx j (Ystar j) :=
      (congrFun hfix i).symm
    rw [hi, add_sub_cancel_right]
  · dsimp only at hZ
    rw [discreteJacXp_apply, Prod.ext_iff] at hZ
    have hZ1 : Z.1 = Ystar := hcontr.fixedPoint_unique <| funext fun i ↦ by
      have hi := congrFun hZ.1 i
      rw [stageJacStep, ← hi, sub_add_cancel]
    exact Prod.ext hZ1 (by have h2 := hZ.2; rw [hZ1] at h2; exact eq_add_of_sub_eq h2)

/-- Bijectivity of `discreteJacXp T fx h` under `|h| * T.rowSumNorm * L < 1`. -/
theorem discreteJacXp_bijective (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    Function.Bijective (discreteJacXp T fx h) := by
  refine ⟨fun Z₁ Z₂ hZ ↦ ?_, fun Λ ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ :=
      existsUnique_discreteJacXp_eq T hL hfx hh (discreteJacXp T fx h Z₂)
    exact (huniq Z₁ hZ).trans (huniq Z₂ rfl).symm
  · obtain ⟨Zstar, hZstar, _⟩ := existsUnique_discreteJacXp_eq T hL hfx hh Λ
    exact ⟨Zstar, hZstar⟩

/-- Bounded inverse equivalence `(F_{X^+}) : AugmentedVec s E ≃L[ℝ] AugmentedVec s E` under
`|h| * T.rowSumNorm * L < 1`. -/
noncomputable def discreteJacXpEquiv (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    AugmentedVec s E ≃L[ℝ] AugmentedVec s E :=
  ContinuousLinearEquiv.ofBijective (discreteJacXp T fx h)
    (LinearMap.ker_eq_bot.mpr (discreteJacXp_bijective T hL hfx hh).1)
    (LinearMap.range_eq_top.mpr (discreteJacXp_bijective T hL hfx hh).2)

/-- Definitional unfolding of `discreteJacXpEquiv`. -/
theorem discreteJacXpEquiv_def (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    discreteJacXpEquiv T hL hfx hh =
      ContinuousLinearEquiv.ofBijective (discreteJacXp T fx h)
        (LinearMap.ker_eq_bot.mpr (discreteJacXp_bijective T hL hfx hh).1)
        (LinearMap.range_eq_top.mpr (discreteJacXp_bijective T hL hfx hh).2) := by rfl

/-- Underlying continuous linear map of `discreteJacXpEquiv`. -/
@[simp, grind =]
theorem discreteJacXpEquiv_toContinuousLinearMap (T : ButcherTableau s)
    {fx : Fin s → (E →L[ℝ] E)} {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    (discreteJacXpEquiv T hL hfx hh : AugmentedVec s E →L[ℝ] AugmentedVec s E) =
      discreteJacXp T fx h := by rfl

/-- Evaluation formula for `discreteJacXpEquiv`. -/
@[simp, grind =]
theorem discreteJacXpEquiv_apply (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Z : AugmentedVec s E) :
    discreteJacXpEquiv T hL hfx hh Z = discreteJacXp T fx h Z := by rfl

/-- Inverse characterization for `discreteJacXpEquiv`. -/
theorem discreteJacXpEquiv_symm_apply_eq (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Λ Z : AugmentedVec s E) :
    (discreteJacXpEquiv T hL hfx hh).symm Λ = Z ↔ discreteJacXp T fx h Z = Λ :=
  (discreteJacXpEquiv T hL hfx hh).symm_apply_eq.trans eq_comm

end ForwardInvertibility

section AdjointInvertibility

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private noncomputable def stageJacAdjStep (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E))
    (h : ℝ) (rhs : Fin s → E) (r : PiLp 1 (fun _ : Fin s ↦ E)) :
    PiLp 1 (fun _ : Fin s ↦ E) :=
  WithLp.toLp 1 fun i ↦ rhs i + h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint (r.ofLp j)

private theorem contractingWith_stageJacAdjStep (T : ButcherTableau s)
    {fx : Fin s → (E →L[ℝ] E)} {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (rhs : Fin s → E) :
    ContractingWith
      ⟨|h| * T.rowSumNorm * L,
        mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL⟩
      (stageJacAdjStep T fx h rhs) := by
  refine ⟨by exact_mod_cast hh, LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_⟩
  change dist (stageJacAdjStep T fx h rhs r₁) (stageJacAdjStep T fx h rhs r₂) ≤
    (|h| * T.rowSumNorm * L) * dist r₁ r₂
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  have hcomp : ∀ i : Fin s,
      ‖(stageJacAdjStep T fx h rhs r₁ - stageJacAdjStep T fx h rhs r₂).ofLp i‖ ≤
        |h| * L * ∑ j : Fin s, |T.matrix j i| * ‖(r₁ - r₂).ofLp j‖ := fun i ↦ by
    have hdiff : (stageJacAdjStep T fx h rhs r₁ - stageJacAdjStep T fx h rhs r₂).ofLp i =
        h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint ((r₁ - r₂).ofLp j) := by
      simp only [stageJacAdjStep, PiLp.sub_apply, add_sub_add_left_eq_sub, ← smul_sub,
        ← Finset.sum_sub_distrib, map_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hadj : ‖(fx i).adjoint‖ ≤ L :=
      (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (fx i)).symm ▸ hfx i
    calc
      |h| * ‖∑ j : Fin s, T.matrix j i • (fx i).adjoint ((r₁ - r₂).ofLp j)‖
          ≤ |h| * ∑ j : Fin s, ‖T.matrix j i • (fx i).adjoint ((r₁ - r₂).ofLp j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
      _ = |h| * ∑ j : Fin s, |T.matrix j i| * ‖(fx i).adjoint ((r₁ - r₂).ofLp j)‖ := by
            simp [norm_smul]
      _ ≤ |h| * ∑ j : Fin s, |T.matrix j i| * (L * ‖(r₁ - r₂).ofLp j‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm (fx i).adjoint _).trans
                (mul_le_mul_of_nonneg_right hadj (norm_nonneg _)))
              (abs_nonneg _)) (abs_nonneg h)
      _ = |h| * L * ∑ j : Fin s, |T.matrix j i| * ‖(r₁ - r₂).ofLp j‖ := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    ∑ i : Fin s, ‖(stageJacAdjStep T fx h rhs r₁ - stageJacAdjStep T fx h rhs r₂).ofLp i‖
        ≤ ∑ i : Fin s, |h| * L * ∑ j : Fin s, |T.matrix j i| * ‖(r₁ - r₂).ofLp j‖ :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
    _ = |h| * L * ∑ j : Fin s, (∑ i : Fin s, |T.matrix j i|) * ‖(r₁ - r₂).ofLp j‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    _ ≤ |h| * L * ∑ j : Fin s, T.rowSumNorm * ‖(r₁ - r₂).ofLp j‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j) (norm_nonneg _))
            (mul_nonneg (abs_nonneg h) hL)
    _ = (|h| * T.rowSumNorm * L) * ∑ j : Fin s, ‖(r₁ - r₂).ofLp j‖ := by
          rw [← Finset.mul_sum]; ring

/-- Unique solvability of `F_{X^+}^T R = Λ⁺` under the `ℓ¹`-transpose contraction bound
`|h| * T.rowSumNorm * L < 1`. -/
theorem existsUnique_discreteJacXpAdj_eq (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Λp : AugmentedVec s E) :
    ∃! R : AugmentedVec s E, discreteJacXpAdj T fx h R = Λp := by
  let rhs : Fin s → E := fun i ↦ Λp.1 i + (h * T.weights i) • (fx i).adjoint Λp.2
  have hcontr := contractingWith_stageJacAdjStep T hL hfx hh rhs
  let rstar : PiLp 1 (fun _ : Fin s ↦ E) := hcontr.fixedPoint (stageJacAdjStep T fx h rhs)
  have hfix : stageJacAdjStep T fx h rhs rstar = rstar := hcontr.fixedPoint_isFixedPt
  refine ⟨(rstar.ofLp, Λp.2), ?_, fun R hR ↦ ?_⟩
  · dsimp only
    rw [discreteJacXpAdj_apply, Prod.ext_iff]
    refine ⟨funext fun i ↦ ?_, rfl⟩
    dsimp only
    have hi : rstar.ofLp i =
        rhs i + h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint (rstar.ofLp j) :=
      congrArg (fun u : PiLp 1 (fun _ : Fin s ↦ E) ↦ u.ofLp i) hfix.symm
    rw [hi]; dsimp [rhs]; abel
  · dsimp only at hR
    rw [discreteJacXpAdj_apply, Prod.ext_iff] at hR
    have hR2 : R.2 = Λp.2 := hR.2
    have hR1 : WithLp.toLp 1 R.1 = rstar := hcontr.fixedPoint_unique <| by
      ext i
      have hi := congrFun hR.1 i
      dsimp only at hi; rw [hR2] at hi; dsimp only [stageJacAdjStep, rhs]
      rw [← hi, sub_add_cancel, sub_add_cancel]
    exact Prod.ext (congrArg WithLp.ofLp hR1) hR2

/-- Bijectivity of `discreteJacXpAdj T fx h` under `|h| * T.rowSumNorm * L < 1`. -/
theorem discreteJacXpAdj_bijective (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    Function.Bijective (discreteJacXpAdj T fx h) := by
  refine ⟨fun R₁ R₂ hR ↦ ?_, fun Λp ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ :=
      existsUnique_discreteJacXpAdj_eq T hL hfx hh (discreteJacXpAdj T fx h R₂)
    exact (huniq R₁ hR).trans (huniq R₂ rfl).symm
  · obtain ⟨Rstar, hRstar, _⟩ := existsUnique_discreteJacXpAdj_eq T hL hfx hh Λp
    exact ⟨Rstar, hRstar⟩

/-- Bounded inverse equivalence `(F_{X^+}^T) : AugmentedVec s E ≃L[ℝ] AugmentedVec s E` under
`|h| * T.rowSumNorm * L < 1`. -/
noncomputable def discreteJacXpAdjEquiv (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    AugmentedVec s E ≃L[ℝ] AugmentedVec s E :=
  ContinuousLinearEquiv.ofBijective (discreteJacXpAdj T fx h)
    (LinearMap.ker_eq_bot.mpr (discreteJacXpAdj_bijective T hL hfx hh).1)
    (LinearMap.range_eq_top.mpr (discreteJacXpAdj_bijective T hL hfx hh).2)

/-- Definitional unfolding of `discreteJacXpAdjEquiv`. -/
theorem discreteJacXpAdjEquiv_def (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    discreteJacXpAdjEquiv T hL hfx hh =
      ContinuousLinearEquiv.ofBijective (discreteJacXpAdj T fx h)
        (LinearMap.ker_eq_bot.mpr (discreteJacXpAdj_bijective T hL hfx hh).1)
        (LinearMap.range_eq_top.mpr (discreteJacXpAdj_bijective T hL hfx hh).2) := by rfl

/-- Underlying continuous linear map of `discreteJacXpAdjEquiv`. -/
@[simp, grind =]
theorem discreteJacXpAdjEquiv_toContinuousLinearMap (T : ButcherTableau s)
    {fx : Fin s → (E →L[ℝ] E)} {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) :
    (discreteJacXpAdjEquiv T hL hfx hh : AugmentedVec s E →L[ℝ] AugmentedVec s E) =
      discreteJacXpAdj T fx h := by rfl

/-- Evaluation formula for `discreteJacXpAdjEquiv`. -/
@[simp, grind =]
theorem discreteJacXpAdjEquiv_apply (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (R : AugmentedVec s E) :
    discreteJacXpAdjEquiv T hL hfx hh R = discreteJacXpAdj T fx h R := by rfl

/-- Inverse characterization for `discreteJacXpAdjEquiv`. -/
theorem discreteJacXpAdjEquiv_symm_apply_eq (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Λp R : AugmentedVec s E) :
    (discreteJacXpAdjEquiv T hL hfx hh).symm Λp = R ↔ discreteJacXpAdj T fx h R = Λp :=
  (discreteJacXpAdjEquiv T hL hfx hh).symm_apply_eq.trans eq_comm

end AdjointInvertibility

end Invertibility

/-! ### 4. Block Discrete Adjoint Equations and Hager Transformation -/

section DiscreteAdjointAndHager

section AdjointPair

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Block discrete adjoint pair `(Λ, R)` at step input `Λ⁺` solving equations `(161)–(162)`:
`F_{X^+}^T R = Λ⁺` and `Λ = -F_X^T R`. -/
def IsDiscreteAdjointPair (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (Λ R Λp : AugmentedVec s E) : Prop :=
  discreteJacXpAdj T fx h R = Λp ∧ Λ = -(discreteJacXAdj s E R)

/-- Definitional unfolding of `IsDiscreteAdjointPair`. -/
theorem isDiscreteAdjointPair_def (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (Λ R Λp : AugmentedVec s E) :
    IsDiscreteAdjointPair T fx h Λ R Λp =
      (discreteJacXpAdj T fx h R = Λp ∧ Λ = -(discreteJacXAdj s E R)) := by rfl

/-- Characterization of `IsDiscreteAdjointPair`. -/
@[simp, grind =]
theorem isDiscreteAdjointPair_iff {T : ButcherTableau s} {fx : Fin s → (E →L[ℝ] E)} {h : ℝ}
    {Λ R Λp : AugmentedVec s E} :
    IsDiscreteAdjointPair T fx h Λ R Λp ↔
      discreteJacXpAdj T fx h R = Λp ∧ Λ = -(discreteJacXAdj s E R) := by exact Iff.rfl

/-- Component-wise characterization of `IsDiscreteAdjointPair` matching `(247)`, `(251)`, `(259)`,
and `(263)`. -/
theorem isDiscreteAdjointPair_iff_components (T : ButcherTableau s)
    (fx : Fin s → (E →L[ℝ] E)) (h : ℝ) (Λ R Λp : AugmentedVec s E) :
    IsDiscreteAdjointPair T fx h Λ R Λp ↔
      (∀ i : Fin s,
        R.1 i = Λp.1 i + h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint (R.1 j) +
          (h * T.weights i) • (fx i).adjoint R.2) ∧
      R.2 = Λp.2 ∧ Λ.1 = 0 ∧ Λ.2 = (∑ i : Fin s, R.1 i) + R.2 := by
  rw [isDiscreteAdjointPair_iff, discreteJacXpAdj_apply, discreteJacXAdj_apply,
    Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_zero, neg_neg]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun i ↦ by rw [← congrFun h1 i]; abel, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨funext fun i ↦ by rw [h1 i]; abel, h2⟩, ⟨h3, h4⟩⟩

/-- Equivalence between the explicit inverse form `(151)` and the split system `(161)–(162)`
under the contraction bound `|h| * T.rowSumNorm * L < 1`. -/
theorem isDiscreteAdjointPair_iff_inv (T : ButcherTableau s) {fx : Fin s → (E →L[ℝ] E)}
    {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (Λ R Λp : AugmentedVec s E) :
    IsDiscreteAdjointPair T fx h Λ R Λp ↔
      R = (discreteJacXpAdjEquiv T hL hfx hh).symm Λp ∧
        Λ = -(discreteJacXAdj s E ((discreteJacXpAdjEquiv T hL hfx hh).symm Λp)) := by
  rw [isDiscreteAdjointPair_iff, ← discreteJacXpAdjEquiv_symm_apply_eq T hL hfx hh]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by rw [← h1] at h2; exact h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by rw [h1]; exact h2⟩⟩

/-- Induction over discrete steps `k ≤ K` showing `(269)`: if `(Λ K).1 = 0`, then the stage
multipliers vanish at every step `k ≤ K`. -/
theorem discreteAdjoint_stage_mul_eq_zero {K : ℕ} (T : ButcherTableau s)
    (fx : ℕ → Fin s → (E →L[ℝ] E)) (h : ℕ → ℝ) (Λ R : ℕ → AugmentedVec s E)
    (hstep : ∀ k < K, IsDiscreteAdjointPair T (fx k) (h k) (Λ k) (R k) (Λ (k + 1)))
    (hK : (Λ K).1 = 0) :
    ∀ k ≤ K, (Λ k).1 = 0 := by
  intro k hk
  rcases hk.eq_or_lt with rfl | hlt
  · exact hK
  · exact ((isDiscreteAdjointPair_iff_components T (fx k) (h k)
      (Λ k) (R k) (Λ (k + 1))).mp (hstep k hlt)).2.2.1

end AdjointPair

section HagerStage

variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Hager's adjoint stage variable `(278)`:
`λ_i = ∑_j (a_{ji} / b_i) r_j + λ⁺`. -/
noncomputable def hagerStageAdj (T : ButcherTableau s) (R : AugmentedVec s E) (lamPlus : E)
    (i : Fin s) : E :=
  (∑ j : Fin s, (T.matrix j i / T.weights i) • R.1 j) + lamPlus

/-- Definitional unfolding of `hagerStageAdj`. -/
theorem hagerStageAdj_def (T : ButcherTableau s) (R : AugmentedVec s E) (lamPlus : E) :
    hagerStageAdj T R lamPlus =
      fun i ↦ (∑ j : Fin s, (T.matrix j i / T.weights i) • R.1 j) + lamPlus := by rfl

/-- Evaluation formula for `hagerStageAdj`. -/
@[simp, grind =]
theorem hagerStageAdj_apply (T : ButcherTableau s) (R : AugmentedVec s E) (lamPlus : E)
    (i : Fin s) :
    hagerStageAdj T R lamPlus i =
      (∑ j : Fin s, (T.matrix j i / T.weights i) • R.1 j) + lamPlus := by rfl

end HagerStage

section HagerEquivalence

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inverse of Hager's transformation `(282)`: `r_i = h b_i f_{xi}^T λ_i`. -/
noncomputable def hagerInvR (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (lamStages : Fin s → E) (i : Fin s) : E :=
  (h * T.weights i) • (fx i).adjoint (lamStages i)

/-- Definitional unfolding of `hagerInvR`. -/
theorem hagerInvR_def (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (lamStages : Fin s → E) :
    hagerInvR T fx h lamStages =
      fun i ↦ (h * T.weights i) • (fx i).adjoint (lamStages i) := by rfl

/-- Evaluation formula for `hagerInvR`. -/
@[simp, grind =]
theorem hagerInvR_apply (T : ButcherTableau s) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (lamStages : Fin s → E) (i : Fin s) :
    hagerInvR T fx h lamStages i = (h * T.weights i) • (fx i).adjoint (lamStages i) := by rfl

private theorem hagerInvR_hagerStageAdj_eq (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (R : AugmentedVec s E) (lamPlus : E) (i : Fin s) :
    hagerInvR T fx h (hagerStageAdj T R lamPlus) i =
      h • ∑ j : Fin s, T.matrix j i • (fx i).adjoint (R.1 j) +
        (h * T.weights i) • (fx i).adjoint lamPlus := by
  rw [hagerInvR_apply, hagerStageAdj_apply, map_add, map_sum, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_smul, smul_smul]; have hbi := hb i; congr 1; field_simp

private theorem hagerStageAdj_hagerInvR_eq (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (lamStages : Fin s → E) (R : AugmentedVec s E) (lamPlus : E)
    (hR : ∀ j : Fin s, R.1 j = hagerInvR T fx h lamStages j) (i : Fin s) :
    hagerStageAdj T R lamPlus i =
      lamPlus + h • ∑ j : Fin s, T.adjointTableau.matrix i j • (fx j).adjoint (lamStages j) := by
  rw [hagerStageAdj_apply, add_comm]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hR j, hagerInvR_apply, smul_smul, smul_smul, ButcherTableau.adjointTableau_matrix_apply]
  have hbi := hb i; congr 1; field_simp

/-- Hager's equivalence `(273) + (267) ↔ (286) + (290)`: when `Λ⁺.1 = 0` and all weights are
nonzero, `(Λ, R)` forms a discrete adjoint pair iff `R` inverts `hagerStageAdj` via `(282)` and
`hagerStageAdj T R Λ⁺.2` solves the adjoint Runge–Kutta scheme with tableau `T.adjointTableau`. -/
theorem discreteAdjointPair_iff_hagerAdjointRK (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (Λ R Λp : AugmentedVec s E) (hΛp : Λp.1 = 0) :
    IsDiscreteAdjointPair T fx h Λ R Λp ↔
      (∀ i : Fin s, R.1 i = hagerInvR T fx h (hagerStageAdj T R Λp.2) i) ∧
      R.2 = Λp.2 ∧
      Λ.1 = 0 ∧
      (∀ i : Fin s, hagerStageAdj T R Λp.2 i =
        Λp.2 + h • ∑ j : Fin s,
          T.adjointTableau.matrix i j • (fx j).adjoint (hagerStageAdj T R Λp.2 j)) ∧
      Λ.2 = Λp.2 + h • ∑ i : Fin s,
        T.adjointTableau.weights i • (fx i).adjoint (hagerStageAdj T R Λp.2 i) := by
  rw [isDiscreteAdjointPair_iff_components]
  have hsum : ∀ (hR1 : ∀ i : Fin s, R.1 i = hagerInvR T fx h (hagerStageAdj T R Λp.2) i)
      (h2 : R.2 = Λp.2), (∑ i : Fin s, R.1 i) + R.2 =
        Λp.2 + h • ∑ i : Fin s,
          T.adjointTableau.weights i • (fx i).adjoint (hagerStageAdj T R Λp.2 i) :=
        fun hR1 h2 ↦ by
    rw [h2, add_comm]; congr 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR1 i, hagerInvR_apply, ButcherTableau.adjointTableau_weights_apply, smul_smul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hR1 : ∀ i : Fin s, R.1 i = hagerInvR T fx h (hagerStageAdj T R Λp.2) i := fun i ↦ by
      rw [hagerInvR_hagerStageAdj_eq T hb fx h R Λp.2 i, ← h2]
      simpa [hΛp] using h1 i
    exact ⟨hR1, h2, h3,
      fun i ↦ hagerStageAdj_hagerInvR_eq T hb fx h (hagerStageAdj T R Λp.2) R Λp.2 hR1 i,
      h4.trans (hsum hR1 h2)⟩
  · rintro ⟨hR1, h2, h3, _, hL2⟩
    refine ⟨fun i ↦ ?_, h2, h3, hL2.trans (hsum hR1 h2).symm⟩
    have hi := hagerInvR_hagerStageAdj_eq T hb fx h R Λp.2 i
    rw [← hR1 i, ← h2] at hi
    rw [hΛp, Pi.zero_apply, zero_add]; exact hi

/-- Forward construction from a solution `lamStages` of Hager's adjoint Runge–Kutta scheme
`(286), (290)` to a block discrete adjoint pair `(Λ, R)`. -/
theorem hagerAdjointRK_to_discreteAdjointPair (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : Fin s → (E →L[ℝ] E)) (h : ℝ)
    (lamStages : Fin s → E) (Λ Λp : AugmentedVec s E) (hΛp : Λp.1 = 0)
    (hstg : ∀ i : Fin s, lamStages i =
      Λp.2 + h • ∑ j : Fin s, T.adjointTableau.matrix i j • (fx j).adjoint (lamStages j))
    (hL1 : Λ.1 = 0)
    (hL2 : Λ.2 =
      Λp.2 + h • ∑ i : Fin s, T.adjointTableau.weights i • (fx i).adjoint (lamStages i)) :
    let R : AugmentedVec s E := (hagerInvR T fx h lamStages, Λp.2)
    hagerStageAdj T R Λp.2 = lamStages ∧ IsDiscreteAdjointPair T fx h Λ R Λp := by
  intro R
  have hlam : hagerStageAdj T R Λp.2 = lamStages := funext fun i ↦ by
    rw [hagerStageAdj_hagerInvR_eq T hb fx h lamStages R Λp.2 (fun _ ↦ rfl) i, ← hstg i]
  refine ⟨hlam, ?_⟩
  rw [discreteAdjointPair_iff_hagerAdjointRK T hb fx h Λ R Λp hΛp]
  exact ⟨fun i ↦ by rw [hlam], rfl, hL1, fun i ↦ by rw [hlam]; exact hstg i,
    by rw [hlam]; exact hL2⟩

/-- Non-autonomous backward-time Runge–Kutta correspondence `(347)–(362)`: under
`fxAt (t + h * T.nodes j) = fx j`, equations `(286)` and `(290)` are equivalent to integrating
`λ'(τ) = -f_x(τ)^T λ(τ)` backward from `t + h` with step `-h` by `T.adjointTableau`
(`matrix i j = a_{ji} b_j / b_i`, `weights = b`, `nodes i = 1 - c_i`). -/
theorem hagerAdjointRK_iff_adjointTableau_nonauto (T : ButcherTableau s)
    (fx : Fin s → (E →L[ℝ] E)) (fxAt : ℝ → (E →L[ℝ] E)) (t h : ℝ)
    (hfxAt : ∀ j : Fin s, fxAt (t + h * T.nodes j) = fx j)
    (lamStages : Fin s → E) (lam lamPlus : E) :
    ((∀ i : Fin s, lamStages i =
        lamPlus + h • ∑ j : Fin s, T.adjointTableau.matrix i j • (fx j).adjoint (lamStages j)) ∧
      lam = lamPlus + h • ∑ i : Fin s,
        T.adjointTableau.weights i • (fx i).adjoint (lamStages i)) ↔
      T.adjointTableau.IsStageSolutionNonauto
          (fun τ y ↦ -(fxAt τ).adjoint y) (t + h) (-h) lamPlus lamStages ∧
        lam = T.adjointTableau.stageOutNonauto
          (fun τ y ↦ -(fxAt τ).adjoint y) (t + h) (-h) lamPlus lamStages := by
  have htime : ∀ j : Fin s, t + h + (-h) * T.adjointTableau.nodes j = t + h * T.nodes j :=
    fun j ↦ by rw [ButcherTableau.adjointTableau_nodes_apply]; ring
  rw [T.adjointTableau.isStageSolutionNonauto_iff_forall, T.adjointTableau.stageOutNonauto_apply]
  have hstg : (∀ i : Fin s, lamStages i =
      lamPlus + h • ∑ j : Fin s, T.adjointTableau.matrix i j • (fx j).adjoint (lamStages j)) ↔
      ∀ i : Fin s, lamPlus + (-h) • ∑ j : Fin s,
        T.adjointTableau.matrix i j • -(fxAt (t + h + (-h) * T.adjointTableau.nodes j)).adjoint
          (lamStages j) = lamStages i := by
    refine forall_congr' fun i ↦ ?_
    simp only [htime, hfxAt, smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg]
    exact eq_comm
  have hout : lam =
      lamPlus + h • ∑ i : Fin s, T.adjointTableau.weights i • (fx i).adjoint (lamStages i) ↔
      lam = lamPlus + (-h) • ∑ i : Fin s,
        T.adjointTableau.weights i • -(fxAt (t + h + (-h) * T.adjointTableau.nodes i)).adjoint
          (lamStages i) := by
    simp only [htime, hfxAt, smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg]
  exact and_congr hstg hout

/-- Autonomous constant-Jacobian specialization of `hagerAdjointRK_iff_adjointTableau_nonauto`:
when `∀ j, fx j = A`, `(286)` and `(290)` reduce directly to `T.adjointTableau.IsStageSolution`
and `T.adjointTableau.stageOut` for `y ↦ A.adjoint y`. -/
theorem hagerAdjointRK_iff_adjointTableau_const (T : ButcherTableau s)
    (fx : Fin s → (E →L[ℝ] E)) (A : E →L[ℝ] E) (hfx : ∀ j : Fin s, fx j = A)
    (h : ℝ) (lamStages : Fin s → E) (lam lamPlus : E) :
    ((∀ i : Fin s, lamStages i =
        lamPlus + h • ∑ j : Fin s, T.adjointTableau.matrix i j • (fx j).adjoint (lamStages j)) ∧
      lam = lamPlus + h • ∑ i : Fin s,
        T.adjointTableau.weights i • (fx i).adjoint (lamStages i)) ↔
      T.adjointTableau.IsStageSolution (fun y ↦ A.adjoint y) h lamPlus lamStages ∧
        lam = T.adjointTableau.stageOut (fun y ↦ A.adjoint y) h lamPlus lamStages := by
  rw [T.adjointTableau.isStageSolution_iff_forall, T.adjointTableau.stageOut_apply]
  simp_rw [hfx]
  exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl

end HagerEquivalence

end DiscreteAdjointAndHager

/-! ### 5. Discrete Reduced Gradient, Radau IIA Witness, and Index Erratum -/

section ReducedGradientAndWitnesses

section ReducedGradient

variable {s : ℕ} {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Single-step discrete reduced gradient identity `(418)`: for a discrete adjoint pair `(Λ, R)`
with `Λ⁺.1 = 0` and nonzero weights, `-F_u^T R = h ∑_i b_i f_{ui}^T λ_i`. -/
theorem neg_discreteJacUAdj_eq_hager (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : Fin s → (E →L[ℝ] E))
    (fu : Fin s → (U →L[ℝ] E)) (h : ℝ) (Λ R Λp : AugmentedVec s E)
    (hΛp : Λp.1 = 0) (hpair : IsDiscreteAdjointPair T fx h Λ R Λp) :
    -(discreteJacUAdj T fu h R) =
      h • ∑ i : Fin s, T.weights i • (fu i).adjoint (hagerStageAdj T R Λp.2 i) := by
  obtain ⟨hR1, hR2, _, hstg, _⟩ :=
    (discreteAdjointPair_iff_hagerAdjointRK T hb fx h Λ R Λp hΛp).mp hpair
  rw [discreteJacUAdj_apply, neg_neg, hR2]
  have hterm1 :
      (∑ i : Fin s, ∑ j : Fin s, T.matrix i j • (fu j).adjoint (R.1 i)) =
        ∑ j : Fin s, T.weights j •
          ((fu j).adjoint (hagerStageAdj T R Λp.2 j) - (fu j).adjoint Λp.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff : hagerStageAdj T R Λp.2 j - Λp.2 =
        h • ∑ i : Fin s, T.adjointTableau.matrix j i •
          (fx i).adjoint (hagerStageAdj T R Λp.2 i) := by
      rw [hstg j, add_sub_cancel_left]
    rw [← map_sub, hdiff, map_smul, map_sum, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR1 i, hagerInvR_apply, map_smul, map_smul, smul_smul, smul_smul,
      ButcherTableau.adjointTableau_matrix_apply]
    have hbj := hb j
    congr 1; field_simp
  rw [hterm1]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel]

/-- Explicit inverse reduced-gradient formula `(367) + (418)` using `discreteJacXpAdjEquiv`. -/
theorem neg_discreteJacUAdj_inv_eq_hager (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) {fx : Fin s → (E →L[ℝ] E)}
    (fu : Fin s → (U →L[ℝ] E)) {h L : ℝ} (hL : 0 ≤ L) (hfx : ∀ j : Fin s, ‖fx j‖ ≤ L)
    (hh : |h| * T.rowSumNorm * L < 1) (lamPlus : E) :
    let R := (discreteJacXpAdjEquiv T hL hfx hh).symm (0, lamPlus);
    -(discreteJacUAdj T fu h R) =
      h • ∑ i : Fin s, T.weights i • (fu i).adjoint (hagerStageAdj T R lamPlus i) := by
  intro R
  have hR : discreteJacXpAdj T fx h R = (0, lamPlus) :=
    (discreteJacXpAdjEquiv_symm_apply_eq T hL hfx hh (0, lamPlus) R).mp rfl
  exact neg_discreteJacUAdj_eq_hager T hb fx fu h (-(discreteJacXAdj s E R)) R (0, lamPlus)
    rfl ⟨hR, rfl⟩

/-- Control-interval discrete reduced gradient sum `(422)`: summing `-F_u^T(k) R(k)` over
`k ∈ [k_lo, k_hi)` yields `∑ k, h(k) ∑_i b_i f_u^T(x_i(k+1), u_n) λ_i(k)`. -/
theorem sum_neg_discreteJacUAdj_eq_hager {K : ℕ} (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : ℕ → Fin s → (E →L[ℝ] E))
    (fu : ℕ → Fin s → (U →L[ℝ] E)) (h : ℕ → ℝ) (Λ R : ℕ → AugmentedVec s E)
    (hstep : ∀ k < K, IsDiscreteAdjointPair T (fx k) (h k) (Λ k) (R k) (Λ (k + 1)))
    (hK : (Λ K).1 = 0) {k_lo k_hi : ℕ} (hkhi : k_hi ≤ K) :
    ∑ k ∈ Finset.Ico k_lo k_hi, -(discreteJacUAdj T (fu k) (h k) (R k)) =
      ∑ k ∈ Finset.Ico k_lo k_hi,
        h k • ∑ i : Fin s,
          T.weights i • (fu k i).adjoint (hagerStageAdj T (R k) (Λ (k + 1)).2 i) := by
  have hzero := discreteAdjoint_stage_mul_eq_zero T fx h Λ R hstep hK
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < K := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hkhi
  exact neg_discreteJacUAdj_eq_hager T hb (fx k) (fu k) (h k)
    (Λ k) (R k) (Λ (k + 1)) (hzero (k + 1) hklt) (hstep k hklt)

/-- Correspondence `(448)–(451)` with the continuous reduced-gradient quadrature formula: when
the step sizes agree (`t (k + 1) - t k = h k`) and the quadrature nodes recover the stage
evaluations (`fu k i = fuAt (t k + c_i h_k)`, `λ_i(k) = lamCont (t k + c_i h_k)`), the
discrete reduced gradient `(422)` coincides identically with the quadrature sum `(448)`. -/
theorem sum_neg_discreteJacUAdj_eq_quadrature_of_stage_eq {K : ℕ} (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (fx : ℕ → Fin s → (E →L[ℝ] E))
    (fu : ℕ → Fin s → (U →L[ℝ] E)) (h : ℕ → ℝ) (Λ R : ℕ → AugmentedVec s E)
    (hstep : ∀ k < K, IsDiscreteAdjointPair T (fx k) (h k) (Λ k) (R k) (Λ (k + 1)))
    (hK : (Λ K).1 = 0) {k_lo k_hi : ℕ} (hkhi : k_hi ≤ K)
    (t : ℕ → ℝ) (fuAt : ℝ → (U →L[ℝ] E)) (lamCont : ℝ → E)
    (ht : ∀ k ∈ Finset.Ico k_lo k_hi, t (k + 1) - t k = h k)
    (hfu : ∀ k ∈ Finset.Ico k_lo k_hi, ∀ i : Fin s,
      fu k i = fuAt (t k + T.nodes i * (t (k + 1) - t k)))
    (hlam : ∀ k ∈ Finset.Ico k_lo k_hi, ∀ i : Fin s,
      hagerStageAdj T (R k) (Λ (k + 1)).2 i = lamCont (t k + T.nodes i * (t (k + 1) - t k))) :
    ∑ k ∈ Finset.Ico k_lo k_hi, -(discreteJacUAdj T (fu k) (h k) (R k)) =
      ∑ k ∈ Finset.Ico k_lo k_hi,
        (t (k + 1) - t k) • ∑ i : Fin s,
          T.weights i • (fuAt (t k + T.nodes i * (t (k + 1) - t k))).adjoint
            (lamCont (t k + T.nodes i * (t (k + 1) - t k))) := by
  rw [sum_neg_discreteJacUAdj_eq_hager T hb fx fu h Λ R hstep hK hkhi]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ht k hk]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfu k hk i, hlam k hk i, ht k hk]

end ReducedGradient

section RadauIIA3Witness

private noncomputable def doubleIntA :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi
      ![0, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0]).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private theorem doubleIntA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntA x = !₂[0, x.ofLp 0] := by
  ext i; fin_cases i <;> simp [doubleIntA]

private theorem norm_doubleIntA_le : ‖doubleIntA‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, doubleIntA_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith [sq_nonneg (x.ofLp 1)]

private theorem doubleIntA_adjoint_apply (y : EuclideanSpace ℝ (Fin 2)) :
    doubleIntA.adjoint y = !₂[y.ofLp 1, 0] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, doubleIntA_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def doubleIntB : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0])

private theorem doubleIntB_apply (w : ℝ) : doubleIntB w = !₂[w, 0] := by
  ext i; fin_cases i <;> simp [doubleIntB]

private theorem doubleIntB_adjoint_apply (y : EuclideanSpace ℝ (Fin 2)) :
    doubleIntB.adjoint y = y.ofLp 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right doubleIntB 1 y
  simp only [PiLp.inner_apply, Fin.sum_univ_two, doubleIntB_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h
  exact h

private theorem radauIIA3Tableau_rowSumNorm_le_one :
    ButcherTableau.radauIIA3Tableau.rowSumNorm ≤ 1 := by
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hlo : (2.4 : ℝ) < Real.sqrt 6 := by nlinarith
  have hhi : Real.sqrt 6 < (2.5 : ℝ) := by nlinarith
  rw [ButcherTableau.rowSumNorm_def, NNReal.coe_le_one, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, Fin.sum_univ_three]
  simp only [NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
  have h012 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h012 i with rfl | rfl | rfl
  · rw [ButcherTableau.radauIIA3Tableau_matrix_zero_zero,
      ButcherTableau.radauIIA3Tableau_matrix_zero_one,
      ButcherTableau.radauIIA3Tableau_matrix_zero_two,
      abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [ButcherTableau.radauIIA3Tableau_matrix_one_zero,
      ButcherTableau.radauIIA3Tableau_matrix_one_one,
      ButcherTableau.radauIIA3Tableau_matrix_one_two,
      abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [ButcherTableau.radauIIA3Tableau_matrix_two_zero,
      ButcherTableau.radauIIA3Tableau_matrix_two_one,
      ButcherTableau.radauIIA3Tableau_matrix_two_two,
      abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by norm_num)]; linarith

/-- Concrete non-vacuous 2-dimensional double-integrator witness using the 3-stage Radau IIA
tableau (`radauIIA3Tableau`) and its adjoint Radau IA tableau (`radauIA3Tableau`) at step size
`h = 1 / 2`: verifies forward residual vanishing (`rkDiscreteResidual = 0`), Fréchet derivatives,
contraction invertibility (`|h| * rowSumNorm * 1 < 1`), Hager adjoint RK correspondence, and
exact discrete reduced gradient `1 / 8`. -/
theorem radauIIA3_doubleIntegrator_witness (u : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x w ↦ !₂[w, x.ofLp 0];
    let h : ℝ := 1 / 2;
    ∃ (fx : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (fu : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Xp : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)))
      (Λ R : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)))
      (hfx : ‖fx‖ ≤ 1)
      (hh : |h| * ButcherTableau.radauIIA3Tableau.rowSumNorm * 1 < 1),
      (∀ j : Fin 3, HasFDerivAt (fun x ↦ f x u) fx (Xp.1 j)) ∧
      (∀ j : Fin 3, HasFDerivAt (fun w ↦ f (Xp.1 j) w) fu u) ∧
      rkDiscreteResidual ButcherTableau.radauIIA3Tableau f h Xp (0, 0) u = 0 ∧
      Xp.2 = !₂[u / 2, u / 8] ∧
      IsDiscreteAdjointPair ButcherTableau.radauIIA3Tableau (fun _ ↦ fx) h Λ R
        (0, !₂[0, 1]) ∧
      R = (discreteJacXpAdjEquiv ButcherTableau.radauIIA3Tableau zero_le_one
        (fun _ ↦ hfx) hh).symm (0, !₂[0, 1]) ∧
      ButcherTableau.radauIA3Tableau.IsStageSolution (fun y ↦ fx.adjoint y) h !₂[0, 1]
        (hagerStageAdj ButcherTableau.radauIIA3Tableau R !₂[0, 1]) ∧
      Λ.2 = ButcherTableau.radauIA3Tableau.stageOut (fun y ↦ fx.adjoint y) h !₂[0, 1]
        (hagerStageAdj ButcherTableau.radauIIA3Tableau R !₂[0, 1]) ∧
      Λ.2 = !₂[1 / 2, 1] ∧
      -(discreteJacUAdj ButcherTableau.radauIIA3Tableau (fun _ ↦ fu) h R) = (1 / 8 : ℝ) := by
  intro f h
  let T := ButcherTableau.radauIIA3Tableau
  let Xp : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)) :=
    (fun i ↦ !₂[h * T.nodes i * u, h ^ 2 * (T.nodes i ^ 2 / 2) * u], !₂[u / 2, u / 8])
  have hh : |h| * T.rowSumNorm * 1 < 1 := by
    have h1 : |h| = 1 / 2 := by norm_num [h]
    have h2 : T.rowSumNorm ≤ 1 := radauIIA3Tableau_rowSumNorm_le_one
    rw [h1]; linarith
  have hf_eq : ∀ x w, f x w = doubleIntA x + doubleIntB w := fun x w ↦ by
    ext i; fin_cases i <;> simp [f, doubleIntA_apply, doubleIntB_apply]
  have hfx_deriv : ∀ j : Fin 3, HasFDerivAt (fun x ↦ f x u) doubleIntA (Xp.1 j) := fun j ↦ by
    rw [show (fun x ↦ f x u) = fun x ↦ doubleIntA x + doubleIntB u from funext fun x ↦ hf_eq x u]
    exact doubleIntA.hasFDerivAt.add_const _
  have hfu_deriv : ∀ j : Fin 3, HasFDerivAt (fun w ↦ f (Xp.1 j) w) doubleIntB u := fun j ↦ by
    rw [show (fun w ↦ f (Xp.1 j) w) = fun w ↦ doubleIntA (Xp.1 j) + doubleIntB w from
      funext fun w ↦ hf_eq (Xp.1 j) w]
    exact doubleIntB.hasFDerivAt.const_add _
  have hB1 : ∑ i : Fin 3, T.weights i = 1 := ButcherTableau.radauIIA3Tableau_sum_weights
  have hB2 : ∑ i : Fin 3, T.weights i * T.nodes i = 1 / 2 := by
    have hq := ButcherTableau.radauIIA3Tableau_hasQuadratureOrder_five 2 (by omega) (by omega)
    norm_num at hq; exact hq
  have hres : rkDiscreteResidual T f h Xp (0, 0) u = 0 := by
    rw [rkDiscreteResidual_apply, Prod.ext_iff]
    refine ⟨funext fun i ↦ ?_, ?_⟩
    · have hnc : T.nodes i = ∑ j : Fin 3, T.matrix i j :=
        ButcherTableau.radauIIA3Tableau_isNodeConsistent i
      have hC2 : ∑ j : Fin 3, T.matrix i j * T.nodes j = T.nodes i ^ 2 / 2 := by
        have hc := ButcherTableau.radauIIA3Tableau_hasStageOrder_three i 2 (by omega) (by omega)
        norm_num at hc; exact hc
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Xp, f, Prod.fst_zero, Pi.zero_apply, PiLp.sub_apply, PiLp.zero_apply,
          WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero, smul_eq_mul, sub_zero]
        rw [← Finset.sum_mul, ← hnc]; ring
      · simp only [Xp, f, Prod.fst_zero, Pi.zero_apply, PiLp.sub_apply, PiLp.zero_apply,
          WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_zero]
        have hsum : (∑ j : Fin 3, T.matrix i j * (h * T.nodes j * u)) =
            (h * u) * ∑ j : Fin 3, T.matrix i j * T.nodes j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hC2]; ring
    · rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Xp, f, h, Prod.snd_zero, PiLp.sub_apply, PiLp.zero_apply, WithLp.ofLp_smul,
          WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
          smul_eq_mul, sub_zero]
        rw [← Finset.sum_mul, hB1]; ring
      · simp only [Xp, f, h, Prod.snd_zero, PiLp.sub_apply, PiLp.zero_apply, WithLp.ofLp_smul,
          WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, sub_zero]
        have hsum : (∑ j : Fin 3, T.weights j * (1 / 2 * T.nodes j * u)) =
            (1 / 2 * u) * ∑ j : Fin 3, T.weights j * T.nodes j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hB2]; ring
  let lamPlus : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let lamStages : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ !₂[h * ButcherTableau.radauIA3Tableau.nodes i, 1]
  let Λ : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)) := (0, !₂[1 / 2, 1])
  let R : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)) :=
    (hagerInvR T (fun _ ↦ doubleIntA) h lamStages, lamPlus)
  have hb : ∀ i : Fin 3, T.weights i ≠ 0 :=
    fun i ↦ (ButcherTableau.radauIIA3Tableau_weights_pos i).ne'
  have hstg : ∀ i : Fin 3, lamStages i =
      lamPlus + h • ∑ j : Fin 3,
        T.adjointTableau.matrix i j • doubleIntA.adjoint (lamStages j) := fun i ↦ by
    rw [← ButcherTableau.radauIA3Tableau_def]
    have hnc := ButcherTableau.radauIA3Tableau_isNodeConsistent i
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [lamStages, lamPlus, doubleIntA_adjoint_apply, PiLp.add_apply, WithLp.ofLp_smul,
        WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, zero_add, mul_one]
      rw [← hnc]
    · simp [lamStages, lamPlus, doubleIntA_adjoint_apply]
  have hL2 : Λ.2 =
      lamPlus +
        h • ∑ i : Fin 3, T.adjointTableau.weights i • doubleIntA.adjoint (lamStages i) := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [Λ, lamPlus, lamStages, doubleIntA_adjoint_apply,
        ButcherTableau.adjointTableau_weights_apply, PiLp.add_apply, WithLp.ofLp_smul,
        WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, zero_add, mul_one]
      rw [hB1]; norm_num [h]
    · simp [Λ, lamPlus, doubleIntA_adjoint_apply]
  obtain ⟨hlam, hpair⟩ := hagerAdjointRK_to_discreteAdjointPair T hb (fun _ ↦ doubleIntA) h
    lamStages Λ (0, lamPlus) rfl hstg rfl hL2
  have hRinv : R = (discreteJacXpAdjEquiv T zero_le_one (fun _ ↦ norm_doubleIntA_le) hh).symm
      (0, !₂[0, 1]) :=
    ((discreteJacXpAdjEquiv_symm_apply_eq T zero_le_one (fun _ ↦ norm_doubleIntA_le) hh
      (0, !₂[0, 1]) R).mpr hpair.1).symm
  have hRK := (hagerAdjointRK_iff_adjointTableau_const T (fun _ ↦ doubleIntA) doubleIntA
    (fun _ ↦ rfl) h lamStages Λ.2 lamPlus).mp ⟨hstg, hL2⟩
  rw [← hlam, ← ButcherTableau.radauIA3Tableau_def] at hRK
  have hgrad : -(discreteJacUAdj T (fun _ ↦ doubleIntB) h R) = (1 / 8 : ℝ) := by
    rw [neg_discreteJacUAdj_eq_hager T hb (fun _ ↦ doubleIntA) (fun _ ↦ doubleIntB) h
      Λ R (0, lamPlus) rfl hpair, hlam]
    simp only [smul_eq_mul, doubleIntB_adjoint_apply, lamStages, Matrix.cons_val_zero,
      ButcherTableau.radauIA3Tableau_def, ButcherTableau.adjointTableau_nodes_apply]
    have hsum : (∑ i : Fin 3, T.weights i * (h * (1 - T.nodes i))) =
        h * ((∑ i : Fin 3, T.weights i) - ∑ i : Fin 3, T.weights i * T.nodes i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hB1, hB2]; norm_num [h]
  exact ⟨doubleIntA, doubleIntB, Xp, Λ, R, norm_doubleIntA_le, hh, hfx_deriv, hfu_deriv,
    hres, rfl, hpair, hRinv, hRK.1, hRK.2, rfl, hgrad⟩

end RadauIIA3Witness

section ErratumCounterexample

/-- Concrete 2-step Forward Euler counterexample to the index erratum in
`sec_discrete_EqnsPI.tex` lines `164, 367, 389, 391, 409, 410, 416`, which write
`-F_u^T(k) R(k+1)` instead of `-F_u^T(k) R(k)`: for `f x u = x + u`, `h = 1`, `Λ(2) = (0, 1)`,
the exact term `-F_u^T(0) (F_{X^+}^T(0))⁻¹ Λ(1) = -F_u^T(0) R(0) = 2`, whereas
`-F_u^T(0) R(1) = 1 ≠ 2`. -/
theorem forwardEuler_reducedGrad_index_erratum_counterexample :
    let T := forwardEulerTableau;
    let fx : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ;
    let fu : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ;
    let h : ℝ := 1;
    let Λ : ℕ → AugmentedVec 1 ℝ := fun
      | 0 => (0, 4)
      | 1 => (0, 2)
      | _ => (0, 1);
    let R : ℕ → AugmentedVec 1 ℝ := fun
      | 0 => (fun _ ↦ 2, 2)
      | _ => (fun _ ↦ 1, 1);
    ∃ (hh : |h| * T.rowSumNorm * 1 < 1) (hfx : ∀ j : Fin 1, ‖fx j‖ ≤ 1),
      (Λ 2).1 = 0 ∧
      (Λ 2).2 = 1 ∧
      (∀ k < 2, IsDiscreteAdjointPair T fx h (Λ k) (R k) (Λ (k + 1))) ∧
      R 0 = (discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 1) ∧
      R 1 = (discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 2) ∧
      -(discreteJacUAdj T fu h ((discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 1))) = 2 ∧
      -(discreteJacUAdj T fu h (R 0)) = 2 ∧
      -(discreteJacUAdj T fu h (R 1)) = 1 ∧
      -(discreteJacUAdj T fu h (R 1)) ≠
        -(discreteJacUAdj T fu h ((discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 1))) := by
  intro T fx fu h Λ R
  have hh : |h| * T.rowSumNorm * 1 < 1 := by simp [T, h, forwardEulerTableau_rowSumNorm]
  have hfx : ∀ j : Fin 1, ‖fx j‖ ≤ 1 := fun _ ↦ by simp [fx]
  have hstep : ∀ k < 2, IsDiscreteAdjointPair T fx h (Λ k) (R k) (Λ (k + 1)) := by
    intro k hk
    rw [isDiscreteAdjointPair_iff_components]
    rcases k with _ | _ | k
    · refine ⟨fun i ↦ ?_, rfl, rfl, ?_⟩
      · simp [T, fx, h, Λ, R, ContinuousLinearMap.adjoint_id]
      · simp [Λ, R]; norm_num
    · refine ⟨fun i ↦ ?_, rfl, rfl, ?_⟩
      · simp [T, fx, h, Λ, R, ContinuousLinearMap.adjoint_id]
      · simp [Λ, R]; norm_num
    · omega
  have hR0 : R 0 = (discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 1) :=
    ((discreteJacXpAdjEquiv_symm_apply_eq T zero_le_one hfx hh (Λ 1) (R 0)).mpr
      (hstep 0 (by omega)).1).symm
  have hR1 : R 1 = (discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 2) :=
    ((discreteJacXpAdjEquiv_symm_apply_eq T zero_le_one hfx hh (Λ 2) (R 1)).mpr
      (hstep 1 (by omega)).1).symm
  have hu0 : -(discreteJacUAdj T fu h (R 0)) = 2 := by
    simp [discreteJacUAdj_apply, T, fu, h, R, ContinuousLinearMap.adjoint_id]
  have hu1 : -(discreteJacUAdj T fu h (R 1)) = 1 := by
    simp [discreteJacUAdj_apply, T, fu, h, R, ContinuousLinearMap.adjoint_id]
  have hu_inv :
      -(discreteJacUAdj T fu h
        ((discreteJacXpAdjEquiv T zero_le_one hfx hh).symm (Λ 1))) = 2 := by
    rw [← hR0]; exact hu0
  refine ⟨hh, hfx, rfl, rfl, hstep, hR0, hR1, hu_inv, hu0, hu1, ?_⟩
  rw [hu1, hu_inv]; norm_num

end ErratumCounterexample

end ReducedGradientAndWitnesses

end Papers.arxiv_2101_05829
