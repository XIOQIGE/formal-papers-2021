/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karameris, "A computational proof of the
   existence of the Dual Isogeny", arXiv:2104.09213, https://arxiv.org/abs/2104.09213. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.CMFormalSeries
public import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.LaurentExpansion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Normalized Isogenies, Vélu Isogeny Normalization, and Variable-Change Scaling

Formalizes Section 1 (Definition, inseparability remark, Vélu's formula remark), Section 2
(normalizing isomorphism existence), and Section 3 (explicit variable-change differential pullback)
of Markos Karameris, *"A computational proof of the existence of the Dual Isogeny"*,
`arXiv:2104.09213`.

## Main declarations

* `Papers.arxiv_2104_09213.IsNormalized`: predicate `φ.pullbackDifferential ω' = ω`.
* `Papers.arxiv_2104_09213.coeff_one_formalSeries_eq_isogenyDifferentialScale`: in arbitrary
  characteristic, the linear coefficient of `φ.formalSeries` equals `isogenyDifferentialScale φ`.
* `Papers.arxiv_2104_09213.isNormalized_veluIsogeny`: every Vélu isogeny `veluIsogeny W Φ` is
  normalized in arbitrary characteristic.
* `Papers.arxiv_2104_09213.exists_variableChangeIsogeny_comp_isNormalized`: every separable
  isogeny normalizes via an explicit variable-change scaling.
* `Papers.arxiv_2104_09213.pullbackDifferential_variableChangeIsogeny_inv`: the change of
  variables `(x, y) ↦ (u²x + t₁, u³y + t₂u²x + t₃)` pulls back `ω'` to `u⁻¹ • ω`.
* `Papers.arxiv_2104_09213.isNormalized_variableChangeIsogeny_inv_comp_iff`: composing with
  `i(x, y) = (u²x + t₁, u³y + t₂u²x + t₃)` normalizes `φ` iff `u = isogenyDifferentialScale φ`.

## Source correspondence

* Section 1 Definition (`Dual_Iso.tex:43-45`): `IsNormalized`, `isNormalized_iff`.
* Section 1 Remark (`Dual_Iso.tex:50`): `not_isNormalized_of_not_isSeparable`.
* Section 1 Eq. (1) & Remark (`Dual_Iso.tex:51-59`): `isNormalized_veluIsogeny`,
  `pointMap_veluIsogeny_add_mem`, `existsUnique_normalized_variableChange_veluIsogeny`.
* Section 2 Proposition (`Dual_Iso.tex:74-76`):
  `exists_variableChangeIsogeny_comp_isNormalized`.
* Section 3 Remark & Lemma (`Dual_Iso.tex:101-110`):
  `pullbackDifferential_variableChangeIsogeny_inv`, `pointMap_variableChangeIsogeny_inv_some`,
  `isNormalized_variableChangeIsogeny_inv_comp_iff`.

## Formalization Notes

See `README.md#formalization-notes` for the reciprocal scaling factor `u = c⁻¹` (vs. `u = c`)
in Section 3 (`Dual_Iso.tex:113-114`), proved sharp in
`isNormalized_variableChangeIsogeny_inv_comp_iff`.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny HahnSeries
open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2104_09213

section Definition

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

/-- An isogeny `φ : W₁ → W₂` is *normalized* if pulling back the invariant differential of `W₂`
recovers the invariant differential of `W₁` (`φ^* ω₂ = ω₁`, i.e., differential scale `1`). -/
def IsNormalized (φ : Isogeny W₁ W₂) : Prop :=
  φ.pullbackDifferential (invariantDifferential W₂) = invariantDifferential W₁

@[simp]
theorem isNormalized_iff (φ : Isogeny W₁ W₂) :
    IsNormalized φ ↔ φ.pullbackDifferential (invariantDifferential W₂) = invariantDifferential W₁ :=
  Iff.rfl

/-- `IsNormalized φ` holds iff the unique differential scale scalar `c` equals `1`. -/
theorem isNormalized_iff_isogenyDifferentialScale_eq_one
    {V₁ V₂ : WeierstrassCurve F} [V₂.IsElliptic] (φ : Isogeny V₁.toAffine V₂.toAffine) :
    IsNormalized φ ↔ isogenyDifferentialScale φ = 1 := by
  constructor
  · intro h
    exact isogenyDifferentialScale_eq_of_smul φ (by simpa [isNormalized_iff] using h)
  · intro h
    rw [isNormalized_iff, pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale,
      h, one_smul]

/-- The identity isogeny is normalized. -/
theorem isNormalized_id (W : WeierstrassCurve.Affine F) :
    IsNormalized (Isogeny.id W) := by
  simp [isNormalized_iff]

/-- A composite of normalized isogenies is normalized. -/
theorem isNormalized_comp
    {ψ : Isogeny W₂ W₃} {φ : Isogeny W₁ W₂} (hψ : IsNormalized ψ) (hφ : IsNormalized φ) :
    IsNormalized (ψ.comp φ) := by
  rw [isNormalized_iff] at hψ hφ ⊢
  rw [Isogeny.pullbackDifferential_comp, LinearMap.comp_apply, hψ, hφ]

/-- If `ψ ∘ φ` and `φ` are normalized, then `ψ` is normalized. -/
theorem isNormalized_of_comp_left [W₁.IsElliptic] [W₃.IsElliptic]
    {ψ : Isogeny W₂ W₃} {φ : Isogeny W₁ W₂}
    (hcomp : IsNormalized (ψ.comp φ)) (hφ : IsNormalized φ) :
    IsNormalized ψ := by
  obtain ⟨c, hc, _⟩ := existsUnique_pullbackDifferential_invariantDifferential_eq_smul ψ
  rw [isNormalized_iff] at hcomp hφ ⊢
  rw [Isogeny.pullbackDifferential_comp, LinearMap.comp_apply, hc, map_smul, hφ] at hcomp
  have h0 : (c - 1) • invariantDifferential W₁ = 0 := by
    rw [sub_smul, one_smul, hcomp, sub_self]
  have hc1 : c = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (invariantDifferential_ne_zero W₁))
  rw [hc, hc1, one_smul]

/-- An inseparable isogeny cannot be normalized (Remark, `Dual_Iso.tex:50`). -/
theorem not_isNormalized_of_not_isSeparable [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂)
    (hinsep : ¬ Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField) :
    ¬ IsNormalized φ := by
  intro h
  apply hinsep
  rw [isSeparable_iff_pullbackDifferential_ne_zero, h]
  exact invariantDifferential_ne_zero W₁

/-- Every normalized isogeny is separable. -/
theorem isSeparable_of_isNormalized [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W₁ W₂} (hφ : IsNormalized φ) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [isSeparable_iff_pullbackDifferential_ne_zero, hφ]
  exact invariantDifferential_ne_zero W₁

/-- Normalization of a variable change `C`: `variableChangeIsogeny C h` is normalized iff
`C.u = 1`. -/
theorem isNormalized_variableChangeIsogeny_iff [W₁.IsElliptic]
    (C : VariableChange F) (h : C • W₁ = W₂) :
    IsNormalized (variableChangeIsogeny C h) ↔ (C.u : F) = 1 := by
  rw [isNormalized_iff, pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  refine ⟨fun heq ↦ ?_, fun hu ↦ by rw [hu, one_smul]⟩
  have h0 : ((C.u : F) - 1) • invariantDifferential W₁ = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (invariantDifferential_ne_zero W₁))

/-- An isomorphism between two short Weierstrass normal forms in characteristic `≠ 2, 3` that is
normalized must be the identity variable change `C = 1`. -/
theorem variableChange_eq_one_of_isNormalized_of_isShortNF
    {V₁ V₂ : WeierstrassCurve F} [V₁.IsElliptic]
    [V₁.IsShortNF] [V₂.IsShortNF] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : VariableChange F) (hC : C • V₁ = V₂)
    (hnorm : IsNormalized (variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC))) :
    C = 1 := by
  have hC' : (C • V₁).IsShortNF := hC ▸ inferInstance
  have h2r : IsRegular (2 : F) := isRegular_iff_ne_zero.mpr h2
  have h3r : IsRegular (3 : F) := isRegular_iff_ne_zero.mpr h3
  have hu : C.u = 1 := Units.val_inj.mp
    ((isNormalized_variableChangeIsogeny_iff C _).mp hnorm)
  have hs : C.s = 0 := VariableChange.s_eq_zero_of_isShortNF V₁ C h2r
  have ht : C.t = 0 := VariableChange.t_eq_zero_of_isShortNF V₁ C h2r
  have hr : C.r = 0 := VariableChange.r_eq_zero_of_isShortNF V₁ C h2r h3r
  ext
  · exact congrArg Units.val hu
  · exact hr
  · exact hs
  · exact ht

end Definition

section VariableChangeScaling

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- Explicit coordinate formula for Karameris's isomorphism
`i(x, y) = (u² x + t₁, u³ y + t₂ u² x + t₃)` (`Dual_Iso.tex:104`), realized as
`variableChangeIsogeny C⁻¹ h` for `C = ⟨u, t₁, t₂, t₃⟩`. -/
theorem pointMap_variableChangeIsogeny_inv_some [DecidableEq F]
    [W₁.IsElliptic] [W₂.IsElliptic]
    (u : Fˣ) (t₁ t₂ t₃ : F) (h : (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ • W₁ = W₂)
    {x y : F} (hns : W₁.Nonsingular x y) :
    let i := variableChangeIsogeny (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ h
    let P' := (Hom.ofIsogeny i).pointMap (.some x y hns)
    P' ≠ 0 ∧
      P'.xCoord = (u : F) ^ 2 * x + t₁ ∧
      P'.yCoord = (u : F) ^ 3 * y + (u : F) ^ 2 * t₂ * x + t₃ := by
  simpa using TauCeti.VeluPointMap.pointMap_variableChangeIsogeny_some
    (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ h hns

/-- Section 3 Lemma (`Dual_Iso.tex:105-110`): the variable-change isomorphism
`i(x, y) = (u² x + t₁, u³ y + t₂ u² x + t₃)` pulls back the invariant differential `ω'` to
`u⁻¹ • ω`. -/
theorem pullbackDifferential_variableChangeIsogeny_inv
    (u : Fˣ) (t₁ t₂ t₃ : F) (h : (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ • W₁ = W₂) :
    (variableChangeIsogeny (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ h).pullbackDifferential
      (invariantDifferential W₂) = (u : F)⁻¹ • invariantDifferential W₁ := by
  rw [pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp [VariableChange.inv_def]

/-- Exact normalization criterion for Karameris's scaling isomorphism
`i(x, y) = (u² x + t₁, u³ y + t₂ u² x + t₃)`: the composite `i ∘ φ` is normalized iff
`u = isogenyDifferentialScale φ` (repairing the reciprocal `u = c⁻¹` in `Dual_Iso.tex:113-114`). -/
theorem isNormalized_variableChangeIsogeny_inv_comp_iff
    {V₁ V₂ : WeierstrassCurve F} [V₁.IsElliptic] [V₂.IsElliptic]
    (φ : Isogeny V₁.toAffine V₂.toAffine)
    (u : Fˣ) (t₁ t₂ t₃ : F) {W₃ : WeierstrassCurve.Affine F}
    (h : (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ • V₂.toAffine = W₃) :
    IsNormalized ((variableChangeIsogeny (⟨u, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ h).comp φ) ↔
      (u : F) = isogenyDifferentialScale φ := by
  rw [isNormalized_iff, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    pullbackDifferential_variableChangeIsogeny_inv, map_smul,
    pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale, smul_smul]
  constructor
  · intro heq
    have h0 : ((u : F)⁻¹ * isogenyDifferentialScale φ - 1) •
        invariantDifferential V₁.toAffine = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    have h1 : (u : F)⁻¹ * isogenyDifferentialScale φ = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (invariantDifferential_ne_zero _))
    calc (u : F) = (u : F) * ((u : F)⁻¹ * isogenyDifferentialScale φ) := by rw [h1, mul_one]
      _ = isogenyDifferentialScale φ := by rw [← mul_assoc, mul_inv_cancel₀ u.ne_zero, one_mul]
  · intro hu
    rw [← hu, inv_mul_cancel₀ u.ne_zero, one_smul]

/-- Section 2 Proposition (`Dual_Iso.tex:74-76`): for every separable isogeny `φ : W₁ → W₂`, there
exists an explicit variable-change isomorphism `i : W₂ → C • W₂` such that `i ∘ φ` is
normalized. -/
theorem exists_variableChangeIsogeny_comp_isNormalized
    [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField) :
    ∃ (C : VariableChange F),
      IsNormalized ((variableChangeIsogeny C (rfl : C • W₂ = C • W₂)).comp φ) := by
  obtain ⟨c, hc, _⟩ := existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ
  have hc0 : c ≠ 0 := (isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ hc).mp hsep
  let C : VariableChange F := ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), 0, 0, 0⟩
  refine ⟨C, ?_⟩
  rw [isNormalized_iff, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    pullbackDifferential_variableChangeIsogeny_invariantDifferential, map_smul, hc, smul_smul]
  simp [C, inv_mul_cancel₀ hc0]

end VariableChangeScaling

section VeluNormalization

private lemma laurentSeries_derivative_ofPowerSeries {F : Type*} [Field F] (q : F⟦X⟧) :
    LaurentSeries.derivative F (ofPowerSeries ℤ F q) =
      ofPowerSeries ℤ F (PowerSeries.derivative q) := by
  ext n; cases n with
  | ofNat k => simp [LaurentSeries.derivative_apply]
  | negSucc k => cases k <;> simp [LaurentSeries.derivative_apply]

/-- In arbitrary characteristic, the linear coefficient `coeff 1 φ.formalSeries` of the formal
power series of an isogeny equals its invariant-differential pullback scalar
`isogenyDifferentialScale φ`. -/
theorem coeff_one_formalSeries_eq_isogenyDifferentialScale {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve F} [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    PowerSeries.coeff 1 φ.formalSeries = isogenyDifferentialScale φ := by
  have : W₁.IsElliptic := φ.isElliptic
  let ι := W₁.functionFieldLaurentExpansion
  let _ : Algebra W₁.toAffine.FunctionField F⸨X⸩ := ι.toRingHom.toAlgebra
  have hι (a : W₁.toAffine.FunctionField) : algebraMap W₁.toAffine.FunctionField F⸨X⸩ a = ι a := rfl
  have _ : IsScalarTower F W₁.toAffine.FunctionField F⸨X⸩ := ⟨fun c a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, hι, hι, map_mul, AlgHom.commutes,
      mul_assoc, TauCeti.laurentSeries_algebraMap_mul_eq_smul]⟩
  let D : Derivation F W₁.toAffine.FunctionField F⸨X⸩ :=
    { toFun := fun a ↦ LaurentSeries.derivative F (ι a)
      map_add' := fun a b ↦ by simp only [map_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
        rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_smul]
      map_one_eq_zero' := by
        change LaurentSeries.derivative F (ι 1) = 0
        rw [map_one, ← TauCeti.laurentSeriesDerivation_apply]
        exact (TauCeti.laurentSeriesDerivation F).map_one_eq_zero
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Algebra.smul_def, hι,
          LaurentSeries.derivative_mul]; ring }
  let Λ := D.liftKaehlerDifferential
  have hΛD (a) : Λ (KaehlerDifferential.D F W₁.toAffine.FunctionField a) =
      LaurentSeries.derivative F (ι a) := by
    change D.liftKaehlerDifferential (KaehlerDifferential.D F _ a) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have hΛsmul (a) (η) : Λ (a • η) = ι a * Λ η := by rw [map_smul, Algebra.smul_def, hι]
  have hΛF (c : F) (η) : Λ (c • η) = (PowerSeries.C c : F⸨X⸩) * Λ η := by
    rw [← algebraMap_smul W₁.toAffine.FunctionField c η, hΛsmul, AlgHom.commutes]; rfl
  have hD_eval (W : WeierstrassCurve F) (q : F⟦X⟧) (hq : PowerSeries.constantCoeff q = 0)
      (gx gy : W₁.toAffine.FunctionField) (hgy0 : ι gy ≠ 0)
      (hden0 : 2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃ ≠ 0)
      (h1 : ι (-gx / gy) = (q : F⸨X⸩))
      (h2 : ι (-gy⁻¹) = (PowerSeries.subst q W.formalW : F⸨X⸩)) :
      (2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃)⁻¹ *
        LaurentSeries.derivative F (ι gx) =
        (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ *
          (PowerSeries.derivative q : F⸨X⸩) := by
    have hq_sub : PowerSeries.HasSubst q := .of_constantCoeff_zero' hq
    rw [map_div₀, map_neg] at h1; rw [map_neg, map_inv₀] at h2
    have hw0 : (PowerSeries.subst q W.formalW : F⸨X⸩) ≠ 0 := by
      rw [← h2]; exact neg_ne_zero.mpr (inv_ne_zero hgy0)
    have hx : ι gx = (q : F⸨X⸩) / (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      rw [← h1, ← h2]; field_simp [hgy0]
    have hy : ι gy = -1 / (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      rw [← h2]; field_simp [hgy0]
    have hw_eq : (PowerSeries.subst q W.formalW : F⸨X⸩) =
        wEquationRHS W (q : F⸨X⸩) (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      have h := congrArg (PowerSeries.substAlgHom hq_sub) W.formalW_wEquation
      rw [wEquationRHS_powerSeries] at h
      simp only [map_add, map_mul, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hq_sub,
        PowerSeries.subst_C] at h
      have hC (a : F) : ofPowerSeries ℤ F (MvPowerSeries.C a) = algebraMap F F⸨X⸩ a := by
        rw [LaurentSeries.algebraMap_apply]; exact ofPowerSeries_C a
      simpa only [map_add, map_mul, map_pow, wEquationRHS_def, hC] using
        congrArg (ofPowerSeries ℤ F) h
    have hG_eq : (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩) =
        1 - algebraMap F F⸨X⸩ W.a₁ * (q : F⸨X⸩) - algebraMap F F⸨X⸩ W.a₂ * (q : F⸨X⸩) ^ 2 -
          2 * algebraMap F F⸨X⸩ W.a₃ * (PowerSeries.subst q W.formalW : F⸨X⸩) -
          2 * algebraMap F F⸨X⸩ W.a₄ * ((q : F⸨X⸩) * (PowerSeries.subst q W.formalW : F⸨X⸩)) -
          3 * algebraMap F F⸨X⸩ W.a₆ * (PowerSeries.subst q W.formalW : F⸨X⸩) ^ 2 := by
      rw [W.subst_formalInvariantDifferentialDenom hq_sub]
      simp only [PowerSeries.smul_eq_C_mul, map_sub, map_one, map_mul, map_pow, map_ofNat,
        ofPowerSeries_C, LaurentSeries.algebraMap_apply]
    have hG0 : (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩) ≠ 0 := fun h0 ↦ by
      have hc0 := congrArg MvPowerSeries.constantCoeff
        (ofPowerSeries_injective (Γ := ℤ) (R := F) (h0.trans (map_zero _).symm))
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq] at hc0; simp at hc0
    have hu0 : -2 + algebraMap F F⸨X⸩ W.a₁ * (q : F⸨X⸩) +
        algebraMap F F⸨X⸩ W.a₃ * (PowerSeries.subst q W.formalW : F⸨X⸩) ≠ 0 := by
      have hfac : -2 + algebraMap F F⸨X⸩ W.a₁ * (q : F⸨X⸩) +
          algebraMap F F⸨X⸩ W.a₃ * (PowerSeries.subst q W.formalW : F⸨X⸩) =
          (PowerSeries.subst q W.formalW : F⸨X⸩) *
            (2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃) := by
        rw [hx, hy]; field_simp [hw0]
      rw [hfac]
      exact mul_ne_zero hw0 hden0
    have hderiv := W.inv_evalEval_polynomialY_smul_derivation_div
      (TauCeti.laurentSeriesDerivation F) hw_eq (hG_eq ▸ hG0) hu0
    have hden : 2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃ =
        (W⁄F⸨X⸩).toAffine.polynomialY.evalEval (ι gx) (ι gy) := by
      rw [Affine.evalEval_polynomialY]; simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    rw [← hG_eq] at hderiv; rw [hden, hx, hy]
    simpa only [smul_eq_mul, TauCeti.laurentSeriesDerivation_apply,
      laurentSeries_derivative_ofPowerSeries] using hderiv
  have hden₁ : 2 * ι W₁.toAffine.genericY + algebraMap F F⸨X⸩ W₁.a₁ * ι W₁.toAffine.genericX +
      algebraMap F F⸨X⸩ W₁.a₃ ≠ 0 := by
    have h := (map_ne_zero_iff ι ι.injective).mpr
      (Affine.invariantDifferentialDenom_ne_zero W₁.toAffine)
    simp only [Affine.invariantDifferentialDenom_def, map_add, map_mul, map_ofNat,
      AlgHom.commutes] at h
    exact h
  have hden₂ : 2 * ι (φ.fieldPullback W₂.toAffine.genericY) +
      algebraMap F F⸨X⸩ W₂.a₁ * ι (φ.fieldPullback W₂.toAffine.genericX) +
      algebraMap F F⸨X⸩ W₂.a₃ ≠ 0 := by
    have h := (map_ne_zero_iff ι ι.injective).mpr
      ((map_ne_zero_iff φ.fieldPullback φ.fieldPullback.injective).mpr
        (Affine.invariantDifferentialDenom_ne_zero W₂.toAffine))
    simp only [Affine.invariantDifferentialDenom_def, map_add, map_mul, map_ofNat,
      AlgHom.commutes] at h
    exact h
  have hω₁ : Λ (Affine.invariantDifferential W₁.toAffine) =
      (W₁.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ := by
    rw [Affine.invariantDifferential_def, hΛsmul, hΛD, map_inv₀,
      Affine.invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes]
    simpa only [PowerSeries.X_subst, PowerSeries.derivative_X, map_one, mul_one] using
      hD_eval W₁ PowerSeries.X (by simp) W₁.toAffine.genericX W₁.toAffine.genericY
        ((map_ne_zero_iff ι ι.injective).mpr W₁.toAffine.genericY_ne_zero) hden₁
        W₁.functionFieldLaurentExpansion_neg_genericX_div_genericY
        (W₁.functionFieldLaurentExpansion_neg_inv_genericY.trans (by rw [PowerSeries.X_subst]))
  have hω₂ : Λ (φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine)) =
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ *
        (PowerSeries.derivative φ.formalSeries : F⸨X⸩) := by
    rw [Affine.invariantDifferential_def, Isogeny.pullbackDifferential_smul,
      Isogeny.pullbackDifferential_D, hΛsmul, hΛD, map_inv₀, map_inv₀,
      Affine.invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes]
    exact hD_eval W₂ φ.formalSeries φ.constantCoeff_formalSeries
      (φ.fieldPullback W₂.toAffine.genericX) (φ.fieldPullback W₂.toAffine.genericY)
      ((map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff φ.fieldPullback
        φ.fieldPullback.injective).mpr W₂.toAffine.genericY_ne_zero)) hden₂
      (by simpa only [map_div₀, map_neg] using φ.coe_formalSeries.symm)
      (by simpa only [map_neg, map_inv₀] using φ.coe_subst_formalW_formalSeries.symm)
  have hcmp := congrArg Λ (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ)
  rw [hω₂, hΛF, hω₁] at hcmp
  have hG₁0 : (W₁.formalInvariantDifferentialDenom : F⸨X⸩) ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg PowerSeries.constantCoeff
      (ofPowerSeries_injective (Γ := ℤ) (R := F) (h0.trans (map_zero _).symm))
    simp at hc0
  have hG₂0 : (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : F⸨X⸩) ≠ 0 :=
    fun h0 ↦ by
      have hc0 := congrArg MvPowerSeries.constantCoeff
        (ofPowerSeries_injective (Γ := ℤ) (R := F) (h0.trans (map_zero _).symm))
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_formalSeries] at hc0
      simp at hc0
  have hmul : (PowerSeries.derivative φ.formalSeries * W₁.formalInvariantDifferentialDenom : F⟦X⟧) =
      PowerSeries.C (isogenyDifferentialScale φ) *
        PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom := by
    apply ofPowerSeries_injective (R := F) (Γ := ℤ)
    simp only [map_mul]
    have hmul' := congrArg
      (fun z ↦ (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : F⸨X⸩) *
        z * (W₁.formalInvariantDifferentialDenom : F⸨X⸩)) hcmp
    rw [← mul_assoc, mul_inv_cancel₀ hG₂0, one_mul] at hmul'
    rw [mul_assoc _ _ (W₁.formalInvariantDifferentialDenom : F⸨X⸩),
      mul_assoc _ _ (W₁.formalInvariantDifferentialDenom : F⸨X⸩),
      inv_mul_cancel₀ hG₁0, mul_one] at hmul'
    simpa [mul_comm] using hmul'
  have hc0 := congrArg PowerSeries.constantCoeff hmul
  have hcw₂ : PowerSeries.constantCoeff
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom) = 1 := by
    change MvPowerSeries.constantCoeff _ = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_formalSeries]
    exact W₂.constantCoeff_formalInvariantDifferentialDenom
  rw [map_mul, map_mul, W₁.constantCoeff_formalInvariantDifferentialDenom, mul_one,
    PowerSeries.constantCoeff_C, hcw₂, mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative] at hc0
  simpa using hc0

private theorem velu_formalSeries_coeff_one {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    PowerSeries.coeff 1 (veluIsogeny W.toAffine Φ).formalSeries = 1 := by
  let _ := Fintype.ofFinite Φ
  let ι := W.functionFieldLaurentExpansion
  have hX_diff : ∃ gX : F⟦X⟧,
      (gX : F⸨X⸩) = ι (W.toAffine.veluX Φ - W.toAffine.genericX) := by
    rw [W.exists_powerSeries_functionFieldLaurentExpansion_iff, Affine.veluX_def]
    have hsplit : (∑ Q : Φ, Affine.translation W.toAffine Q.1 W.toAffine.genericX) -
        algebraMap F W.toAffine.FunctionField
          (∑ Q : Φ, Affine.Point.xCoord (Q : (W⁄F).toAffine.Point)) - W.toAffine.genericX =
        (∑ Q ∈ Finset.univ.erase (0 : Φ), Affine.translation W.toAffine Q.1 W.toAffine.genericX) -
          algebraMap F W.toAffine.FunctionField
            (∑ Q : Φ, Affine.Point.xCoord (Q : (W⁄F).toAffine.Point)) := by
      have h0 : (0 : Φ) ∈ (Finset.univ : Finset Φ) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0, show (0 : Φ).1 = 0 from rfl,
        Affine.translation_zero, AlgEquiv.one_apply]
      ring
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine Valuation.map_sum_le _ fun Q hQ ↦ ?_
      have hQ0 : Q.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h)
      rw [Affine.genericX_def]
      exact Affine.valuation_translation_le_one W.toAffine hQ0 _
    · exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  have hY_diff : ∃ gY : F⟦X⟧,
      (gY : F⸨X⸩) = ι (W.toAffine.veluY Φ - W.toAffine.genericY) := by
    rw [W.exists_powerSeries_functionFieldLaurentExpansion_iff, Affine.veluY_def]
    have hsplit : (∑ Q : Φ, Affine.translation W.toAffine Q.1 W.toAffine.genericY) -
        algebraMap F W.toAffine.FunctionField
          (∑ Q : Φ, Affine.Point.yCoord (Q : (W⁄F).toAffine.Point)) - W.toAffine.genericY =
        (∑ Q ∈ Finset.univ.erase (0 : Φ), Affine.translation W.toAffine Q.1 W.toAffine.genericY) -
          algebraMap F W.toAffine.FunctionField
            (∑ Q : Φ, Affine.Point.yCoord (Q : (W⁄F).toAffine.Point)) := by
      have h0 : (0 : Φ) ∈ (Finset.univ : Finset Φ) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0, show (0 : Φ).1 = 0 from rfl,
        Affine.translation_zero, AlgEquiv.one_apply]
      ring
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine Valuation.map_sum_le _ fun Q hQ ↦ ?_
      have hQ0 : Q.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h)
      rw [Affine.genericY_def]
      exact Affine.valuation_translation_le_one W.toAffine hQ0 _
    · exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  obtain ⟨gX, hgX⟩ := hX_diff
  obtain ⟨gY, hgY⟩ := hY_diff
  have hXeq : ι (W.toAffine.veluX Φ) = ι W.toAffine.genericX + (gX : F⸨X⸩) := by
    rw [hgX, map_sub, add_sub_cancel]
  have hYeq : ι (W.toAffine.veluY Φ) = ι W.toAffine.genericY + (gY : F⸨X⸩) := by
    rw [hgY, map_sub, add_sub_cancel]
  set f := (veluIsogeny W.toAffine Φ).formalSeries
  have hf_laur : (f : F⸨X⸩) = -ι (W.toAffine.veluX Φ) / ι (W.toAffine.veluY Φ) := by
    have h := (veluIsogeny W.toAffine Φ).coe_formalSeries
    rw [map_div₀, map_neg, Affine.fieldPullback_veluIsogeny_genericX,
      Affine.fieldPullback_veluIsogeny_genericY, map_div₀, map_neg] at h
    exact h
  have hw := W.functionFieldLaurentExpansion_neg_inv_genericY
  have ht := W.functionFieldLaurentExpansion_neg_genericX_div_genericY
  have hgy0 : ι W.toAffine.genericY ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr W.toAffine.genericY_ne_zero
  have hvy0 : ι (W.toAffine.veluY Φ) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (Affine.veluY_ne_zero W.toAffine Φ)
  have hmul : (f : F⸨X⸩) * (1 - (W.formalW : F⸨X⸩) * (gY : F⸨X⸩)) =
      ((PowerSeries.X : F⟦X⟧) : F⸨X⸩) + (W.formalW : F⸨X⸩) * (gX : F⸨X⸩) := by
    have h1 : 1 - (W.formalW : F⸨X⸩) * (gY : F⸨X⸩) =
        -(W.formalW : F⸨X⸩) * ι (W.toAffine.veluY Φ) := by
      rw [hYeq, ← hw, map_neg, map_inv₀]
      dsimp only [ι] at hgy0 ⊢
      field_simp [hgy0]
      ring
    have h2 : ((PowerSeries.X : F⟦X⟧) : F⸨X⸩) + (W.formalW : F⸨X⸩) * (gX : F⸨X⸩) =
        (W.formalW : F⸨X⸩) * ι (W.toAffine.veluX Φ) := by
      rw [hXeq, ← ht, ← hw, map_div₀, map_neg, map_neg, map_inv₀]
      dsimp only [ι] at hgy0 ⊢
      field_simp [hgy0]
      ring
    rw [h1, h2, hf_laur]
    field_simp [hvy0]
  have hps : f * (1 - W.formalW * gY) = PowerSeries.X + W.formalW * gX := by
    apply ofPowerSeries_injective (R := F) (Γ := ℤ)
    simpa only [map_mul, map_sub, map_add, map_one] using hmul
  have hcoeff := congrArg (PowerSeries.coeff 1) hps
  have hW_coeff0 : PowerSeries.coeff 0 W.formalW = 0 := by
    rw [W.formalW_eq_X_pow_mul_formalU]; simp
  have hW_mul_coeff0 (g : F⟦X⟧) : PowerSeries.coeff 0 (W.formalW * g) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      hW_coeff0, zero_mul]
  have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hW_mul_coeff1 (g : F⟦X⟧) : PowerSeries.coeff 1 (W.formalW * g) = 0 := by
    rw [PowerSeries.coeff_mul, hanti1]
    simp [W.formalW_eq_X_pow_mul_formalU, PowerSeries.coeff_X_pow_mul']
  have hf0 : PowerSeries.coeff 0 f = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (veluIsogeny W.toAffine Φ).constantCoeff_formalSeries
  rw [PowerSeries.coeff_mul, hanti1] at hcoeff
  simpa [hf0, hW_mul_coeff0, hW_mul_coeff1] using hcoeff

/-- Section 1 Remark (`Dual_Iso.tex:57-59`): every Vélu isogeny `veluIsogeny W Φ` is normalized,
in arbitrary characteristic. -/
theorem isNormalized_veluIsogeny {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    IsNormalized (veluIsogeny W.toAffine Φ) := by
  rw [isNormalized_iff_isogenyDifferentialScale_eq_one,
    ← coeff_one_formalSeries_eq_isogenyDifferentialScale]
  exact velu_formalSeries_coeff_one W Φ

/-- Section 1 Remark (`Dual_Iso.tex:57-58`): the pointwise Vélu map is invariant under translation
by elements of `Φ`. -/
theorem pointMap_veluIsogeny_add_mem {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (P Q : W.Point) (hQ : Affine.Point.equivBaseChangeSelf W Q ∈ Φ) :
    (Hom.ofIsogeny (veluIsogeny W Φ)).pointMap (P + Q) =
      (Hom.ofIsogeny (veluIsogeny W Φ)).pointMap P := by
  have hQ0 : (Hom.ofIsogeny (veluIsogeny W Φ)).pointMap Q = 0 :=
    (TauCeti.VeluPointMap.pointMap_velu_eq_zero_iff Φ (veluIsogeny W Φ)
      (Affine.fieldPullback_veluIsogeny_genericX W Φ) Q).mpr hQ
  rw [Hom.pointMap_add, hQ0, add_zero]

/-- Section 1 Remark (`Dual_Iso.tex:57-59`): any normalized isogeny `φ` with
`Nat.card φ.ker = φ.degree` differs from `veluIsogeny W φ.ker` by a unique normalized variable
change `C` (`C.u = 1`). -/
theorem existsUnique_normalized_variableChange_veluIsogeny {F : Type*} [Field F] [DecidableEq F]
    {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) (hcard : Nat.card φ.ker = φ.degree)
    (hnorm : IsNormalized φ) :
    ∃! C : VariableChange F,
      (C.u : F) = 1 ∧
      ∃ h : C • (veluCurve W.toAffine φ.ker).toAffine = W'.toAffine,
        (variableChangeIsogeny C h).comp (veluIsogeny W.toAffine φ.ker) = φ := by
  obtain ⟨C, ⟨h, hcomp⟩, huniq⟩ :=
    Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq φ hcard
  have hu : (C.u : F) = 1 := by
    rw [← isNormalized_variableChangeIsogeny_iff C h]
    exact isNormalized_of_comp_left (hcomp.symm ▸ hnorm) (isNormalized_veluIsogeny W φ.ker)
  refine ⟨C, ⟨hu, h, hcomp⟩, fun C' ⟨_, hC'⟩ ↦ huniq C' hC'⟩

end VeluNormalization

end Papers.arxiv_2104_09213
