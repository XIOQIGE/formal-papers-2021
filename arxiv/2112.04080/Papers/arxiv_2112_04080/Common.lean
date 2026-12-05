module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.Normed.NeumannExpansion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Estimates, Banach Perturbation, and Method Definition

This module defines the four-step seventh-order Xiao--Yin / Homeier-like iterative scheme in
Banach spaces, develops the Banach perturbation lemma for invertible continuous linear operators
with quantitative operator-norm bounds, and establishes the fundamental integral remainder
identities, Hölder derivative/integral estimates, and uniqueness in `D ∩ closedBall x* ϱ` for
Fréchet differentiable operators.

## Main declarations

- **Banach perturbation lemma**:
  - `banachPerturbationEquiv`: constructs the continuous linear equivalence `B : X ≃L[ℝ] Y`
    from `A : X ≃L[ℝ] Y` whenever `‖A.symm.toContinuousLinearMap.comp (B - A)‖ < 1`.
  - `banachPerturbationEquiv_toContinuousLinearMap`, `norm_banachPerturbation_symm_comp_le`:
    exact identification and bound `‖B⁻¹ A‖ ≤ (1 - ‖A⁻¹ (B - A)‖)⁻¹`.
  - `eq_zero_of_norm_sub_one_lt_one`: injectivity of `M : X →L[ℝ] X` when `‖M - 1‖ < 1`.
- **Xiao--Yin four-step seventh-order method**:
  - `clmInv`: canonical totalized inverse of a continuous linear map.
  - `seventhOrderY`, `seventhOrderZ1`, `seventhOrderZ2`, `seventhOrderNext`: the four substeps
    of each iteration.
  - `seventhOrderSeq`: recursive sequence `n ↦ x_n` generated from `x₀`.
  - `IsSeventhOrderStepWellDefined`: well-definedness predicate asserting invertibility of
    `T'(x)` and `T'(y)`.
- **Integral expansion and Hölder estimates**:
  - `continuousOn_fderiv_of_holder`: continuity of `fderiv ℝ T` on `D` from the Hölder bound.
  - `holder_deriv_bound`, `holder_segment_deriv_bound`, `holder_integral_bound`: derivative,
    segment, and integral estimates `‖A⁻¹ T(x)‖ ≤ (1 + κ₀ / (q + 1) * ‖x - x*‖^q) * ‖x - x*‖`.
  - `holder_newton_remainder_bound`:
    `‖A⁻¹ (T'(x) (x - x*) - T(x))‖ ≤ κ / (q + 1) * ‖x - x*‖^(q + 1)` when `T(x*) = 0`.
  - `holder_uniqueness_in_closedBall`: uniqueness of `x*` as a root of `T(x) = 0` in
    `D ∩ closedBall x* ϱ` for `0 ≤ ϱ < ((q + 1) / κ₀) ^ (1 / q)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.04080v1`):
- Section 1, Eq. (1.4): `seventhOrderY`, `seventhOrderZ1`, `seventhOrderZ2`, `seventhOrderNext`,
  `seventhOrderSeq`, `IsSeventhOrderStepWellDefined`.
- Section 3, Lemma 3.1: `holder_deriv_bound`, `holder_segment_deriv_bound`,
  `holder_integral_bound`.
-/

@[expose] public section

open Set Metric Filter Topology Real
open scoped Interval

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Banach Perturbation Lemma for Continuous Linear Operators -/

section BanachPerturbation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Given `A : X ≃L[ℝ] Y` and `B : X →L[ℝ] Y` with `‖A⁻¹ ∘ (B - A)‖ < 1`, the operator
`B` is a continuous linear equivalence `X ≃L[ℝ] Y` constructed via the Neumann series
`(1 + A⁻¹ ∘ (B - A))⁻¹`. -/
noncomputable def banachPerturbationEquiv (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) : X ≃L[ℝ] Y :=
  let u : (X →L[ℝ] X)ˣ :=
    (NormedRing.isUnit_one_add_of_norm_lt_one hB).unit
  (ContinuousLinearEquiv.unitsEquiv ℝ X u).trans A

theorem banachPerturbationEquiv_def (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) :
    banachPerturbationEquiv A B hB =
      (ContinuousLinearEquiv.unitsEquiv ℝ X
        (NormedRing.isUnit_one_add_of_norm_lt_one hB).unit).trans A :=
  rfl

@[simp, grind =]
theorem banachPerturbationEquiv_toContinuousLinearMap (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) :
    (banachPerturbationEquiv A B hB : X →L[ℝ] Y) = B := by
  ext x
  simp only [banachPerturbationEquiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.unitsEquiv_apply]
  have hunit : (((NormedRing.isUnit_one_add_of_norm_lt_one hB).unit : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) =
      1 + (A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y)) :=
    (NormedRing.isUnit_one_add_of_norm_lt_one hB).unit_spec
  rw [hunit]
  simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearEquiv.coe_coe, map_add,
    ContinuousLinearEquiv.apply_symm_apply, map_sub, add_sub_cancel]

@[simp, grind =]
theorem banachPerturbationEquiv_apply (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) (x : X) :
    banachPerturbationEquiv A B hB x = B x := by
  exact congrArg (fun f : X →L[ℝ] Y ↦ f x)
    (banachPerturbationEquiv_toContinuousLinearMap A B hB)

/-- Exact formula for `B⁻¹ ∘ A` as the Neumann inverse `Ring.inverse (1 + A⁻¹ ∘ (B - A))`. -/
theorem banachPerturbationEquiv_symm_comp (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) :
    ((banachPerturbationEquiv A B hB).symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y) =
      Ring.inverse (1 + (A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))) := by
  set u := (NormedRing.isUnit_one_add_of_norm_lt_one hB).unit
  have hu : (u : X →L[ℝ] X) = 1 + (A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y)) :=
    (NormedRing.isUnit_one_add_of_norm_lt_one hB).unit_spec
  rw [← hu, Ring.inverse_unit]
  ext x
  change ((ContinuousLinearEquiv.unitsEquiv ℝ X u).trans A).symm (A x) =
      ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) x
  rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Quantitative Banach perturbation bound `‖B⁻¹ ∘ A‖ ≤ (1 - ‖A⁻¹ ∘ (B - A)‖)⁻¹`, valid in
every Banach space `X` (including the trivial zero space where `‖1‖ = 0 ≤ 1`). -/
theorem norm_banachPerturbation_symm_comp_le (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) :
    ‖((banachPerturbationEquiv A B hB).symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖)⁻¹ := by
  rw [banachPerturbationEquiv_symm_comp A B hB]
  by_cases hX : Nontrivial X
  · have : NormOneClass (X →L[ℝ] X) := inferInstance
    exact NormedRing.norm_inverse_one_add_le hB
  · rw [not_nontrivial_iff_subsingleton] at hX
    have : Subsingleton X := hX
    have h0 : Ring.inverse (1 + (A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity [sub_pos.mpr hB]

/-- Variant of the Banach perturbation bound allowing an arbitrary upper bound `c < 1` on
`‖A⁻¹ ∘ (B - A)‖`. -/
theorem norm_banachPerturbation_symm_comp_le_of_le (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    {c : ℝ} (hle : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ ≤ c) (hc : c < 1) :
    ‖((banachPerturbationEquiv A B (hle.trans_lt hc)).symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - c)⁻¹ := by
  have h1 := norm_banachPerturbation_symm_comp_le A B (hle.trans_lt hc)
  have hpos : 0 < 1 - c := sub_pos.mpr hc
  have hsub : 1 - c ≤ 1 - ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ := by linarith
  exact h1.trans ((inv_le_inv₀ (hpos.trans_le hsub) hpos).mpr hsub)

/-- Operator invertibility existence: if `‖A⁻¹ ∘ (B - A)‖ < 1`, then `B` is invertible. -/
theorem isInvertible_of_banachPerturbation (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (hB : ‖(A.symm : Y →L[ℝ] X).comp (B - (A : X →L[ℝ] Y))‖ < 1) :
    B.IsInvertible :=
  ⟨banachPerturbationEquiv A B hB, banachPerturbationEquiv_toContinuousLinearMap A B hB⟩

omit [CompleteSpace X] in
/-- Elementary invertibility / injectivity criterion: if `‖M - 1‖ < 1`, then `M v = 0` implies
`v = 0`. -/
theorem eq_zero_of_norm_sub_one_lt_one {M : X →L[ℝ] X} (hM : ‖M - 1‖ < 1) {v : X}
    (hv : M v = 0) : v = 0 := by
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have heq : (M - 1) v = -v := by simp [hv]
  have h1 : ‖v‖ ≤ ‖M - 1‖ * ‖v‖ := by
    calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
      _ = ‖(M - 1) v‖ := by rw [heq]
      _ ≤ ‖M - 1‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (M - 1) v
  have h2 : ‖M - 1‖ * ‖v‖ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hM hpos
  linarith

end BanachPerturbation

/-! ### 2. Xiao--Yin Four-Step Seventh-Order Iterative Method -/

section SeventhOrderMethod

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Canonical totalized inverse of a continuous linear map `L : X →L[ℝ] Y`: returns `e.symm`
when `L = (e : X →L[ℝ] Y)` is a continuous linear equivalence, and `0` otherwise. -/
noncomputable def clmInv (L : X →L[ℝ] Y) : Y →L[ℝ] X :=
  @dite (Y →L[ℝ] X) L.IsInvertible (Classical.propDecidable _)
    (fun h ↦ (h.choose.symm : Y →L[ℝ] X)) (fun _ ↦ 0)

theorem clmInv_def (L : X →L[ℝ] Y) :
    clmInv L =
      @dite (Y →L[ℝ] X) L.IsInvertible (Classical.propDecidable _)
        (fun h ↦ (h.choose.symm : Y →L[ℝ] X)) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem clmInv_coe_equiv (e : X ≃L[ℝ] Y) : clmInv (e : X →L[ℝ] Y) = (e.symm : Y →L[ℝ] X) := by
  have h : (e : X →L[ℝ] Y).IsInvertible := ⟨e, rfl⟩
  rw [clmInv_def, dite_eq_left_of_eq_true (eq_true h)]
  have heq : h.choose = e := by
    ext x
    exact congrArg (fun f : X →L[ℝ] Y ↦ f x) h.choose_spec
  rw [heq]

/-- First substep of the Xiao--Yin seventh-order method:
`y = x - (1 / 2) * T'(x)⁻¹ (T x)`. -/
noncomputable def seventhOrderY (T : X → Y) (x : X) : X :=
  x - (1 / 2 : ℝ) • clmInv (fderiv ℝ T x) (T x)

/-- Second substep of the Xiao--Yin seventh-order method:
`z⁽¹⁾ = x - T'(y)⁻¹ (T x)`. -/
noncomputable def seventhOrderZ1 (T : X → Y) (x : X) : X :=
  x - clmInv (fderiv ℝ T (seventhOrderY T x)) (T x)

/-- Third substep of the Xiao--Yin seventh-order method:
`z⁽²⁾ = z⁽¹⁾ - (2 * T'(y)⁻¹ - T'(x)⁻¹) (T z⁽¹⁾)`. -/
noncomputable def seventhOrderZ2 (T : X → Y) (x : X) : X :=
  let z1 := seventhOrderZ1 T x
  let y := seventhOrderY T x
  z1 - ((2 : ℝ) • clmInv (fderiv ℝ T y) - clmInv (fderiv ℝ T x)) (T z1)

/-- Fourth substep (full iteration map) of the Xiao--Yin seventh-order method:
`x_{n+1} = z⁽²⁾ - (2 * T'(y)⁻¹ - T'(x)⁻¹) (T z⁽²⁾)`. -/
noncomputable def seventhOrderNext (T : X → Y) (x : X) : X :=
  let z2 := seventhOrderZ2 T x
  let y := seventhOrderY T x
  z2 - ((2 : ℝ) • clmInv (fderiv ℝ T y) - clmInv (fderiv ℝ T x)) (T z2)

/-- Recursive sequence `{x_n}` generated by the Xiao--Yin seventh-order method from
initial guess `x₀`. -/
noncomputable def seventhOrderSeq (T : X → Y) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => seventhOrderNext T (seventhOrderSeq T x₀ n)

theorem seventhOrderY_def (T : X → Y) (x : X) :
    seventhOrderY T x = x - (1 / 2 : ℝ) • clmInv (fderiv ℝ T x) (T x) := rfl

theorem seventhOrderZ1_def (T : X → Y) (x : X) :
    seventhOrderZ1 T x = x - clmInv (fderiv ℝ T (seventhOrderY T x)) (T x) := rfl

theorem seventhOrderZ2_def (T : X → Y) (x : X) :
    seventhOrderZ2 T x =
      seventhOrderZ1 T x -
        ((2 : ℝ) • clmInv (fderiv ℝ T (seventhOrderY T x)) - clmInv (fderiv ℝ T x))
          (T (seventhOrderZ1 T x)) := rfl

theorem seventhOrderNext_def (T : X → Y) (x : X) :
    seventhOrderNext T x =
      seventhOrderZ2 T x -
        ((2 : ℝ) • clmInv (fderiv ℝ T (seventhOrderY T x)) - clmInv (fderiv ℝ T x))
          (T (seventhOrderZ2 T x)) := rfl

@[simp, grind =]
theorem seventhOrderSeq_zero (T : X → Y) (x₀ : X) :
    seventhOrderSeq T x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem seventhOrderSeq_succ (T : X → Y) (x₀ : X) (n : ℕ) :
    seventhOrderSeq T x₀ (n + 1) = seventhOrderNext T (seventhOrderSeq T x₀ n) := rfl

/-- Well-definedness predicate at step `x`: `T'(x)` and `T'(y)` are both invertible continuous
linear operators (`∈ L(Y, X)`). -/
def IsSeventhOrderStepWellDefined (T : X → Y) (x : X) : Prop :=
  (fderiv ℝ T x).IsInvertible ∧ (fderiv ℝ T (seventhOrderY T x)).IsInvertible

@[simp, grind =]
theorem isSeventhOrderStepWellDefined_iff (T : X → Y) (x : X) :
    IsSeventhOrderStepWellDefined T x ↔
      (fderiv ℝ T x).IsInvertible ∧ (fderiv ℝ T (seventhOrderY T x)).IsInvertible := Iff.rfl

end SeventhOrderMethod

/-! ### 3. Integral Expansion, Hölder Remainder Estimates, and Uniqueness -/

section HolderIntegralEstimates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Continuity of `x ↦ fderiv ℝ T x` on `D` follows automatically from the Hölder bound
`‖A⁻¹ (T'(x) - T'(y))‖ ≤ κ ‖x - y‖^q`. -/
theorem continuousOn_fderiv_of_holder {T : X → Y} {D : Set X} {A : X ≃L[ℝ] Y}
    {κ q : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q) :
    ContinuousOn (fderiv ℝ T) D := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_cases hA0 : ‖(A : X →L[ℝ] Y)‖ = 0
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have hcomp : fderiv ℝ T y - fderiv ℝ T x =
        (A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)) := by
      ext v; simp
    rw [dist_eq_norm, hcomp]
    calc ‖(A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))‖
        ≤ ‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = 0 := by rw [hA0, zero_mul]
      _ < ε := hε
  · have hApos : 0 < ‖(A : X →L[ℝ] Y)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
    by_cases hκ0 : κ = 0
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hcomp : fderiv ℝ T y - fderiv ℝ T x =
          (A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)) := by
        ext v; simp
      have h0 : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖ ≤ 0 := by
        simpa [hκ0] using hHolder y hy x hx
      rw [dist_eq_norm, hcomp]
      calc ‖(A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))‖
          ≤ ‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(A : X →L[ℝ] Y)‖ * 0 := mul_le_mul_of_nonneg_left h0 hApos.le
        _ = 0 := mul_zero _
        _ < ε := hε
    · have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
      set δ : ℝ := (ε / (2 * ‖(A : X →L[ℝ] Y)‖ * κ)) ^ (1 / q)
      have hδpos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδpos, fun y hy hxy ↦ ?_⟩
      have hcomp : fderiv ℝ T y - fderiv ℝ T x =
          (A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)) := by
        ext v; simp
      rw [dist_eq_norm] at hxy ⊢
      have hrpow : ‖y - x‖ ^ q ≤ δ ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hxy.le hq.le
      have hδq : δ ^ q = ε / (2 * ‖(A : X →L[ℝ] Y)‖ * κ) := by
        dsimp only [δ]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
      have hnorm_eq : ‖fderiv ℝ T y - fderiv ℝ T x‖ =
          ‖(A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))‖ :=
        congrArg norm hcomp
      calc ‖fderiv ℝ T y - fderiv ℝ T x‖
          = ‖(A : X →L[ℝ] Y).comp ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))‖ :=
            hnorm_eq
        _ ≤ ‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(A : X →L[ℝ] Y)‖ * (κ * ‖y - x‖ ^ q) :=
            mul_le_mul_of_nonneg_left (hHolder y hy x hx) hApos.le
        _ ≤ ‖(A : X →L[ℝ] Y)‖ * (κ * (ε / (2 * ‖(A : X →L[ℝ] Y)‖ * κ))) := by
            rw [← hδq]
            gcongr
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

omit [CompleteSpace Y] in
/-- Fundamental theorem of calculus along a line segment inside a convex open domain:
`A⁻¹ (T x - T a) = ∫ t in (0 : ℝ)..1, A⁻¹ (T'(a + t • (x - a)) (x - a))`. -/
theorem integral_comp_fderiv_segment_eq {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    (A : X ≃L[ℝ] Y) {a x : X} (ha : a ∈ D) (hx : x ∈ D) :
    ∫ t in (0 : ℝ)..1, (A.symm : Y →L[ℝ] X) (fderiv ℝ T (a + t • (x - a)) (x - a)) =
      A.symm (T x - T a) := by
  let γ : ℝ → X := fun t ↦ a + t • (x - a)
  let g : ℝ → X := fun t ↦ A.symm (T (γ t))
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := by
    intro t ht
    have hcomb : γ t = (1 - t) • a + t • x := by
      simp only [γ, smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hD_conv ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - a) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (x - a)) ((1 : ℝ) • (x - a)) t :=
      (hasDerivAt_id t).smul_const (x - a)
    simpa [γ] using h1.const_add a
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((A.symm : Y →L[ℝ] X) (fderiv ℝ T (γ t) (x - a))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hT : HasFDerivAt T (fderiv ℝ T (γ t)) (γ t) := (hDiff (γ t) (hγ_mem t ht)).hasFDerivAt
    have hAT : HasFDerivAt (fun z ↦ A.symm (T z))
        ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (γ t))) (γ t) :=
      (A.symm : Y →L[ℝ] X).hasFDerivAt.comp (γ t) hT
    exact hAT.comp_hasDerivAt t (hγ_deriv t)
  have hγ_cont : Continuous γ := by fun_prop
  have hderiv_cont : ContinuousOn
      (fun t : ℝ ↦ (A.symm : Y →L[ℝ] X) (fderiv ℝ T (γ t) (x - a))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ T (γ t)) (Set.Icc 0 1) :=
      hCont.comp hγ_cont.continuousOn hγ_mem
    have h2 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ T (γ t) (x - a)) (Set.Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ Y (x - a)).continuous.comp_continuousOn h1
    exact (A.symm : Y →L[ℝ] X).continuous.comp_continuousOn h2
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (A.symm : Y →L[ℝ] X) (fderiv ℝ T (γ t) (x - a))) MeasureTheory.volume 0 1 :=
    hderiv_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have hg1 : g 1 = A.symm (T x) := by simp [g, γ]
  have hg0 : g 0 = A.symm (T a) := by simp [g, γ]
  rw [hg1, hg0, ← map_sub] at hftc
  exact hftc

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Hölder derivative bound `‖[T'(x*)]⁻¹ T'(x)‖ ≤ 1 + κ₀ ‖x - x*‖^q`. -/
theorem holder_deriv_bound {T : X → Y} {D : Set X} {x_star : X}
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ q : ℝ}
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    {x : X} (hx : x ∈ D) :
    ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x)‖ ≤ 1 + κ₀ * ‖x - x_star‖ ^ q := by
  have hid : (A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x_star) = ContinuousLinearMap.id ℝ X := by
    rw [hA]
    ext v; simp
  have hsplit : (A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x) =
      ContinuousLinearMap.id ℝ X +
        (A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star) := by
    rw [ContinuousLinearMap.comp_sub, hid, add_sub_cancel]
  rw [hsplit]
  calc ‖ContinuousLinearMap.id ℝ X +
        (A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖
      ≤ ‖ContinuousLinearMap.id ℝ X‖ +
          ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ := norm_add_le _ _
    _ ≤ 1 + κ₀ * ‖x - x_star‖ ^ q := add_le_add ContinuousLinearMap.norm_id_le (hHolder0 x hx)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Hölder segment derivative bound `‖[T'(x*)]⁻¹ T'(x* + t(x - x*))‖ ≤ 1 + κ₀ t^q ‖x - x*‖^q`
for `t ∈ [0, 1]`. -/
theorem holder_segment_deriv_bound {T : X → Y} {D : Set X} (hD_conv : Convex ℝ D)
    {x_star : X} (hx_star : x_star ∈ D)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ q : ℝ}
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    {x : X} (hx : x ∈ D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (x_star + t • (x - x_star)))‖ ≤
      1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q := by
  have hmem : x_star + t • (x - x_star) ∈ D := by
    have hcomb : x_star + t • (x - x_star) = (1 - t) • x_star + t • x := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    exact hD_conv hx_star hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have h1 := holder_deriv_bound hA hHolder0 hmem
  have hnorm : ‖x_star + t • (x - x_star) - x_star‖ ^ q = t ^ q * ‖x - x_star‖ ^ q := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0,
      Real.mul_rpow ht0 (norm_nonneg _)]
  rw [hnorm] at h1
  linarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] in
/-- Helper: `∫ t in (0 : ℝ)..1, t ^ q = 1 / (q + 1)` for `q > 0`. -/
private lemma integral_rpow_zero_one {q : ℝ} (hq : 0 < q) :
    ∫ t in (0 : ℝ)..1, t ^ q = 1 / (q + 1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < q))]
  simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] in
/-- Helper: `∫ t in (0 : ℝ)..1, (1 - t) ^ q = 1 / (q + 1)` for `q > 0`. -/
private lemma integral_one_sub_rpow_zero_one {q : ℝ} (hq : 0 < q) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ q = 1 / (q + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ q) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  rw [h, integral_rpow_zero_one hq]

omit [CompleteSpace Y] in
/-- Hölder integral bound `‖[T'(x*)]⁻¹ T(x)‖ ≤ (1 + (κ₀ / (q + 1)) * ‖x - x*‖^q) * ‖x - x*‖`. -/
theorem holder_integral_bound {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ q : ℝ} (hq : 0 < q)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    {x : X} (hx : x ∈ D) :
    ‖A.symm (T x)‖ ≤ (1 + κ₀ / (q + 1) * ‖x - x_star‖ ^ q) * ‖x - x_star‖ := by
  have hftc := integral_comp_fderiv_segment_eq hD_conv hDiff hCont A hx_star hx
  rw [hTx_star, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star))‖ ≤
        (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖ := by
    intro t ht
    have hcomp : (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star)) =
        ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (x_star + t • (x - x_star)))) (x - x_star) := rfl
    rw [hcomp]
    calc ‖((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (x_star + t • (x - x_star)))) (x - x_star)‖
        ≤ ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (x_star + t • (x - x_star)))‖ *
            ‖x - x_star‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖ :=
          mul_le_mul_of_nonneg_right
            (holder_segment_deriv_bound hD_conv hx_star hA hHolder0 hx ht.1 ht.2)
            (norm_nonneg _)
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..1,
          (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star))‖ ≤
        ∫ t in (0 : ℝ)..1, (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖ := by
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hpow : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc 0 1) :=
        fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr hq.le)).continuousWithinAt
      exact (continuousOn_const.add
        ((continuousOn_const.mul hpow).mul continuousOn_const)).mul continuousOn_const
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦ ‖(A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star))‖)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_star + t • (x - x_star) ∈ D := fun t ht ↦ by
        have hcomb : x_star + t • (x - x_star) = (1 - t) • x_star + t • x := by
          simp only [smul_sub, sub_smul, one_smul]; abel
        rw [hcomb]
        exact hD_conv hx_star hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ T (x_star + t • (x - x_star)))
          (Set.Icc 0 1) :=
        hCont.comp (by fun_prop : Continuous (fun t : ℝ ↦ x_star + t • (x - x_star))).continuousOn
          hγ_mem
      have h2 : ContinuousOn
          (fun t : ℝ ↦ (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star)))
          (Set.Icc 0 1) :=
        (A.symm : Y →L[ℝ] X).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Y (x - x_star)).continuous.comp_continuousOn h1)
      exact h2.norm
    calc ‖∫ t in (0 : ℝ)..1,
            (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star))‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖(A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖ :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hbound
  have hcalc : ∫ t in (0 : ℝ)..1, (1 + κ₀ * t ^ q * ‖x - x_star‖ ^ q) * ‖x - x_star‖ =
      (1 + κ₀ / (q + 1) * ‖x - x_star‖ ^ q) * ‖x - x_star‖ := by
    rw [intervalIntegral.integral_mul_const]
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ q) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr hq.le)).continuousWithinAt
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hpow_int.const_mul κ₀).mul_const _)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_rpow_zero_one hq]
    ring
  exact hnorm_le.trans_eq hcalc

omit [CompleteSpace Y] in
/-- Key Newton remainder estimate under the Hölder condition:
`‖[T'(x*)]⁻¹ (T'(x)(x - x*) - T(x))‖ ≤ (κ / (q + 1)) * ‖x - x*‖^(q + 1)` when `T(x*) = 0`. -/
theorem holder_newton_remainder_bound {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y}
    {κ q : ℝ} (hq : 0 < q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    {x : X} (hx : x ∈ D) :
    ‖A.symm (fderiv ℝ T x (x - x_star) - T x)‖ ≤
      κ / (q + 1) * ‖x - x_star‖ ^ q * ‖x - x_star‖ := by
  have hftc := integral_comp_fderiv_segment_eq hD_conv hDiff hCont A hx_star hx
  rw [hTx_star, sub_zero] at hftc
  have hconst_int :
      ∫ _t in (0 : ℝ)..1, (A.symm : Y →L[ℝ] X) (fderiv ℝ T x (x - x_star)) =
        A.symm (fderiv ℝ T x (x - x_star)) := by
    simp
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_star + t • (x - x_star) ∈ D := fun t ht ↦ by
    have hcomb : x_star + t • (x - x_star) = (1 - t) • x_star + t • x := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    exact hD_conv hx_star hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hseg_cont : ContinuousOn
      (fun t : ℝ ↦ (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ T (x_star + t • (x - x_star)))
        (Set.Icc 0 1) :=
      hCont.comp (by fun_prop : Continuous (fun t : ℝ ↦ x_star + t • (x - x_star))).continuousOn
        hγ_mem
    exact (A.symm : Y →L[ℝ] X).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ Y (x - x_star)).continuous.comp_continuousOn h1)
  have hsub_eq :
      A.symm (fderiv ℝ T x (x - x_star) - T x) =
        ∫ t in (0 : ℝ)..1,
          ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
            (x - x_star) := by
    have hsub_pt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
            (x - x_star) =
          (A.symm : Y →L[ℝ] X) (fderiv ℝ T x (x - x_star)) -
            (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star)) := by
      intro t _
      rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    rw [intervalIntegral.integral_congr hsub_pt,
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume))
        hseg_cont.intervalIntegrable,
      hconst_int, hftc, map_sub]
  rw [hsub_eq]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
          (x - x_star)‖ ≤
        κ * (1 - t) ^ q * ‖x - x_star‖ ^ q * ‖x - x_star‖ := by
    intro t ht
    have hdiff : x - (x_star + t • (x - x_star)) = (1 - t) • (x - x_star) := by
      simp only [sub_smul, one_smul]; abel
    have hnorm_diff : ‖x - (x_star + t • (x - x_star))‖ ^ q =
        (1 - t) ^ q * ‖x - x_star‖ ^ q := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.mul_rpow (sub_nonneg.mpr ht.2) (norm_nonneg _)]
    calc ‖((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
            (x - x_star)‖
        ≤ ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star)))‖ *
            ‖x - x_star‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (κ * ‖x - (x_star + t • (x - x_star))‖ ^ q) * ‖x - x_star‖ :=
          mul_le_mul_of_nonneg_right (hHolder x hx _ (hγ_mem t ht)) (norm_nonneg _)
      _ = κ * (1 - t) ^ q * ‖x - x_star‖ ^ q * ‖x - x_star‖ := by
          rw [hnorm_diff]; ring
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖((A.symm : Y →L[ℝ] X).comp
          (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star)))) (x - x_star)‖)
      MeasureTheory.volume 0 1 := by
    have hsub_cont : ContinuousOn
        (fun t : ℝ ↦ ((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star)))) (x - x_star))
        (Set.uIcc 0 1) := by
      have h : (fun t : ℝ ↦ ((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star)))) (x - x_star)) =
          fun t : ℝ ↦ (A.symm : Y →L[ℝ] X) (fderiv ℝ T x (x - x_star)) -
            (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (x - x_star)) (x - x_star)) := by
        ext t
        rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      rw [h]
      exact continuousOn_const.sub hseg_cont
    exact hsub_cont.norm.intervalIntegrable
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ q) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t _
    exact ((Real.continuousAt_rpow_const (1 - t) q (Or.inr hq.le)).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ κ * (1 - t) ^ q * ‖x - x_star‖ ^ q * ‖x - x_star‖)
      MeasureTheory.volume 0 1 :=
    (((hpow_cont.intervalIntegrable.const_mul κ).mul_const _).mul_const _)
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..1,
          ((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
            (x - x_star)‖ ≤
        ∫ t in (0 : ℝ)..1, κ * (1 - t) ^ q * ‖x - x_star‖ ^ q * ‖x - x_star‖ := by
    calc _ ≤ ∫ t in (0 : ℝ)..1,
              ‖((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T (x_star + t • (x - x_star))))
                (x - x_star)‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hbound
  have hcalc : ∫ t in (0 : ℝ)..1, κ * (1 - t) ^ q * ‖x - x_star‖ ^ q * ‖x - x_star‖ =
      κ / (q + 1) * ‖x - x_star‖ ^ q * ‖x - x_star‖ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, integral_one_sub_rpow_zero_one hq]
    ring
  exact hnorm_le.trans_eq hcalc

omit [CompleteSpace Y] in
/-- Uniqueness of the solution `x*` of `T(x) = 0` in `D ∩ closedBall x* ϱ` whenever
`0 ≤ ϱ < ((q + 1) / κ₀) ^ (1 / q)`.

Note: this is the sharp upper bound; at the boundary `ϱ = ((q + 1) / κ₀) ^ (1 / q)`, uniqueness
fails (e.g. `T(x) = x - x²` with `q = 1, κ₀ = 2, ϱ = 1`). -/
theorem holder_uniqueness_in_closedBall {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ q ϱ : ℝ} (hκ₀ : 0 < κ₀) (hq : 0 < q) (hϱ_nonneg : 0 ≤ ϱ)
    (hϱ_lt : ϱ < ((q + 1) / κ₀) ^ (1 / q))
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    {y_star : X} (hy_mem : y_star ∈ D ∩ closedBall x_star ϱ) (hTy : T y_star = 0) :
    y_star = x_star := by
  by_contra hne
  have hy_D : y_star ∈ D := hy_mem.1
  have hy_ball : ‖y_star - x_star‖ ≤ ϱ := by simpa [mem_closedBall, dist_eq_norm] using hy_mem.2
  have hpos : 0 < ‖y_star - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hftc := integral_comp_fderiv_segment_eq hD_conv hDiff hCont A hx_star hy_D
  rw [hTy, hTx_star, sub_self, map_zero] at hftc
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_star + t • (y_star - x_star) ∈ D := fun t ht ↦ by
    have hcomb : x_star + t • (y_star - x_star) = (1 - t) • x_star + t • y_star := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    exact hD_conv hx_star hy_D (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hseg_cont : ContinuousOn
      (fun t : ℝ ↦ (A.symm : Y →L[ℝ] X)
        (fderiv ℝ T (x_star + t • (y_star - x_star)) (y_star - x_star))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ T (x_star + t • (y_star - x_star)))
        (Set.Icc 0 1) :=
      hCont.comp
        (by fun_prop : Continuous (fun t : ℝ ↦ x_star + t • (y_star - x_star))).continuousOn
        hγ_mem
    exact (A.symm : Y →L[ℝ] X).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ Y (y_star - x_star)).continuous.comp_continuousOn h1)
  have hid : (A.symm : Y →L[ℝ] X) (fderiv ℝ T x_star (y_star - x_star)) = y_star - x_star := by
    rw [hA]; simp
  have hconst : ∫ _t in (0 : ℝ)..1, (y_star - x_star) = y_star - x_star := by simp
  have hdiff_int : y_star - x_star =
      ∫ t in (0 : ℝ)..1,
        -((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
          (y_star - x_star) := by
    have hsub_pt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        -((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
            (y_star - x_star) =
          (y_star - x_star) -
            (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (y_star - x_star))
              (y_star - x_star)) := by
      intro t _
      rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub, hid]
      abel
    rw [intervalIntegral.integral_congr hsub_pt,
      intervalIntegral.integral_sub
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hseg_cont.intervalIntegrable,
      hconst, hftc, sub_zero]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-((A.symm : Y →L[ℝ] X).comp
          (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
          (y_star - x_star)‖ ≤
        κ₀ * t ^ q * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ := by
    intro t ht
    rw [norm_neg]
    have hnorm_pt : ‖x_star + t • (y_star - x_star) - x_star‖ ^ q =
        t ^ q * ‖y_star - x_star‖ ^ q := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
        Real.mul_rpow ht.1 (norm_nonneg _)]
    calc ‖((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star)) (y_star - x_star)‖
        ≤ ‖(A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star)‖ *
            ‖y_star - x_star‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (κ₀ * ‖x_star + t • (y_star - x_star) - x_star‖ ^ q) * ‖y_star - x_star‖ :=
          mul_le_mul_of_nonneg_right (hHolder0 _ (hγ_mem t ht)) (norm_nonneg _)
      _ = κ₀ * t ^ q * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ := by
          rw [hnorm_pt]; ring
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖-((A.symm : Y →L[ℝ] X).comp
          (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
          (y_star - x_star)‖) MeasureTheory.volume 0 1 := by
    have hsub_cont : ContinuousOn
        (fun t : ℝ ↦ -((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
            (y_star - x_star)) (Set.uIcc 0 1) := by
      have h : (fun t : ℝ ↦ -((A.symm : Y →L[ℝ] X).comp
            (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
            (y_star - x_star)) =
          fun t : ℝ ↦ (y_star - x_star) -
            (A.symm : Y →L[ℝ] X) (fderiv ℝ T (x_star + t • (y_star - x_star))
              (y_star - x_star)) := by
        ext t
        rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
        rw [hid]
        abel
      rw [h]
      exact continuousOn_const.sub hseg_cont
    exact hsub_cont.norm.intervalIntegrable
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr hq.le)).continuousWithinAt
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ κ₀ * t ^ q * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖)
      MeasureTheory.volume 0 1 :=
    (((hpow_cont.intervalIntegrable.const_mul κ₀).mul_const _).mul_const _)
  have hnorm_le : ‖y_star - x_star‖ ≤
      κ₀ / (q + 1) * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ := by
    calc ‖y_star - x_star‖
        = ‖∫ t in (0 : ℝ)..1,
            -((A.symm : Y →L[ℝ] X).comp
              (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
              (y_star - x_star)‖ := by rw [← hdiff_int]
      _ ≤ ∫ t in (0 : ℝ)..1,
            ‖-((A.symm : Y →L[ℝ] X).comp
              (fderiv ℝ T (x_star + t • (y_star - x_star)) - fderiv ℝ T x_star))
              (y_star - x_star)‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, κ₀ * t ^ q * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hbound
      _ = κ₀ / (q + 1) * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul, integral_rpow_zero_one hq]
          ring
  have hpow_lt : ‖y_star - x_star‖ ^ q < (q + 1) / κ₀ := by
    have h1 : ‖y_star - x_star‖ ^ q ≤ ϱ ^ q := Real.rpow_le_rpow (norm_nonneg _) hy_ball hq.le
    have h2 : ϱ ^ q < (((q + 1) / κ₀) ^ (1 / q)) ^ q :=
      Real.rpow_lt_rpow hϱ_nonneg hϱ_lt hq
    have h3 : (((q + 1) / κ₀) ^ (1 / q)) ^ q = (q + 1) / κ₀ := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
    linarith
  have hcoeff_lt : κ₀ / (q + 1) * ‖y_star - x_star‖ ^ q < 1 := by
    have hmul := mul_lt_mul_of_pos_left hpow_lt (show 0 < κ₀ / (q + 1) by positivity)
    have heq : κ₀ / (q + 1) * ((q + 1) / κ₀) = 1 := by field_simp
    linarith
  have hstrict : κ₀ / (q + 1) * ‖y_star - x_star‖ ^ q * ‖y_star - x_star‖ < 1 * ‖y_star - x_star‖ :=
    mul_lt_mul_of_pos_right hcoeff_lt hpos
  linarith

end HolderIntegralEstimates

end Papers.arxiv_2112_04080.SeventhOrderConvergence
