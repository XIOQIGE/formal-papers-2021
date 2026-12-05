module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4
public import Papers.arxiv_2105_08439.StateSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Beam-Shaker Operator Domains, Open-Loop Operator `A`, and Closed-Loop Operator `\tilde{A}`

This module formalizes the operator domain `D(\tilde{A}) = D(A) ⊂ X₀ ⊂ X`, the open-loop
differential operator `A`, the bounded finite-rank feedback perturbation `K`, and the closed-loop
operator `\tilde{A} = A + K` (`arXiv:2105.08439`, Section 3).

## Main declarations

* `Papers.arxiv_2105_08439.beamDomain`, `Papers.arxiv_2105_08439.beamAmbientDomain`: the
  domain `D(\tilde{A}) = D(A)` with `W^{4,2}(0, l₀) ∩ W^{4,2}(l₀, l)` regularity, simply
  supported bending moments `u''(0) = u''(l) = 0`, `u''(l₀-) = u''(l₀+)`, velocity `v ∈
  \overset{\circ}{H}^2(0, l)`, and compatible shaker velocity `q = v(l₀)`.
* `Papers.arxiv_2105_08439.undampedBeamOp`, `Papers.arxiv_2105_08439.beamFeedbackCLM`,
  `Papers.arxiv_2105_08439.dampedBeamOp`,
  `Papers.arxiv_2105_08439.dampedBeamAmbientOp`: `A`, `K`, `\tilde{A} = A + K`, and its
  ambient embedding into `BeamAmbientSpace P`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 172–225`): `beamDomain`, `undampedBeamOp`, `beamFeedbackCLM`,
    `dampedBeamOp`, `dampedBeamAmbientOp`.

## Formalization Notes

See `StateSpace.lean` for the compatibility subspace `X₀ ⊊ X`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 2: Operator domains, `A`, `K`, and `\tilde{A}` -/

section Operators

variable {k : ℕ} (P : BeamShaker k)

/-- Left subinterval `(0, l₀)` embeds into `(0, l)`. -/
theorem beam_sub_left_le : subInterval 0 P.l₀ ≤ beamInterval P.l := fun _ hx ↦
  ⟨hx.1, hx.2.trans P.l₀_lt_l⟩

/-- Right subinterval `(l₀, l)` embeds into `(0, l)`. -/
theorem beam_sub_right_le : subInterval P.l₀ P.l ≤ beamInterval P.l := fun _ hx ↦
  ⟨P.l₀_pos.trans hx.1, hx.2⟩

/-- Left endpoint `0` in `[0, l₀]`. -/
@[expose] def pt0L : Icc 0 P.l₀ := ⟨0, left_mem_Icc.2 P.l₀_pos.le⟩
/-- Interface point `l₀` in `[0, l₀]`. -/
@[expose] def ptl0L : Icc 0 P.l₀ := ⟨P.l₀, right_mem_Icc.2 P.l₀_pos.le⟩
/-- Interface point `l₀` in `[l₀, l]`. -/
@[expose] def ptl0R : Icc P.l₀ P.l := ⟨P.l₀, left_mem_Icc.2 P.l₀_lt_l.le⟩
/-- Right endpoint `l` in `[l₀, l]`. -/
@[expose] def ptlR : Icc P.l₀ P.l := ⟨P.l, right_mem_Icc.2 P.l₀_lt_l.le⟩
/-- Interface point `l₀` in `[0, l]`. -/
@[expose] def ptl0Full : Icc 0 P.l := ⟨P.l₀, P.l₀_pos.le, P.l₀_lt_l.le⟩

@[simp] theorem pt0L_val : (pt0L P : ℝ) = 0 := (rfl)
@[simp] theorem ptl0L_val : (ptl0L P : ℝ) = P.l₀ := (rfl)
@[simp] theorem ptl0R_val : (ptl0R P : ℝ) = P.l₀ := (rfl)
@[simp] theorem ptlR_val : (ptlR P : ℝ) = P.l := (rfl)
@[simp] theorem ptl0Full_val : (ptl0Full P : ℝ) = P.l₀ := (rfl)

/-- Two functions agreeing a.e. on `(0, l₀)` and `(l₀, l)` agree a.e. on `(0, l)`. -/
theorem ae_restrict_Ioo_of_split {f g : ℝ → ℝ}
    (hL : f =ᵐ[volume.restrict (Ioo 0 P.l₀)] g)
    (hR : f =ᵐ[volume.restrict (Ioo P.l₀ P.l)] g) :
    f =ᵐ[volume.restrict (Ioo 0 P.l)] g := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hL,
    (ae_restrict_iff' measurableSet_Ioo).1 hR, volume.ae_ne P.l₀] with x hxL hxR hne hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hxL ⟨hx.1, hlt⟩
  · exact hxR ⟨hgt, hx.2⟩

private lemma restriction_ae_add {a b : ℝ} (hsub : subInterval a b ≤ beamInterval P.l)
    {u₁ u₂ : Wkp volume (subInterval a b) 2 4} {v₁ v₂ : BeamDeflection P.l}
    (h1 : (Wkp.value 4 u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] Wkp.value 2 v₁.toWkp)
    (h2 : (Wkp.value 4 u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] Wkp.value 2 v₂.toWkp) :
    (Wkp.value 4 (u₁ + u₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      Wkp.value 2 (v₁ + v₂).toWkp := by
  have hs1 : (Wkp.value 4 (u₁ + u₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.value 4 u₁ x + Wkp.value 4 u₂ x := by rw [Wkp.value_add]; exact Lp.coeFn_add _ _
  have hs2 : (Wkp.value 2 (v₁ + v₂).toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.value 2 v₁.toWkp x + Wkp.value 2 v₂.toWkp x := by
    rw [BeamDeflection.toWkp_add, Wkp.value_add]
    exact (Lp.coeFn_add _ _).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hs1, hs2, h1, h2] with x a1 a2 b1 b2; rw [a1, a2, b1, b2]

private lemma restriction_ae_smul {a b : ℝ} (hsub : subInterval a b ≤ beamInterval P.l)
    (c : ℝ) {u : Wkp volume (subInterval a b) 2 4} {v : BeamDeflection P.l}
    (h : (Wkp.value 4 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] Wkp.value 2 v.toWkp) :
    (Wkp.value 4 (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      Wkp.value 2 (c • v).toWkp := by
  have hs1 : (Wkp.value 4 (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ c * Wkp.value 4 u x := by rw [Wkp.value_smul]; exact Lp.coeFn_smul c _
  have hs2 : (Wkp.value 2 (c • v).toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ c * Wkp.value 2 v.toWkp x := by
    rw [BeamDeflection.toWkp_smul, Wkp.value_smul]
    exact (Lp.coeFn_smul c _).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hs1, hs2, h] with x a1 a2 b1; rw [a1, a2, b1]

/-- Predicate characterizing elements `ξ = (u, v, p, q) ∈ BeamStateSpace P` in the operator
domain `D(\tilde{A}) = D(A)` (`Asymptotic.tex`, lines 173–187). -/
def IsInBeamDomain (ξ : BeamStateSpace P) : Prop :=
  (∃ uL : Wkp volume (subInterval 0 P.l₀) 2 4,
    (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)] Wkp.value 2 ξ.1.u.toWkp ∧
    W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (pt0L P) = 0 ∧
    ∃ uR : Wkp volume (subInterval P.l₀ P.l) 2 4,
      (Wkp.value 4 uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)] Wkp.value 2 ξ.1.u.toWkp ∧
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptlR P) = 0 ∧
      W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (ptl0L P) =
        W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P)) ∧
  (∃ vH : BeamDeflection P.l,
    Wkp.value 2 vH.toWkp = ξ.1.v ∧ ξ.1.q = vH.evalAt P.l_pos (ptl0Full P))

theorem isInBeamDomain_iff (ξ : BeamStateSpace P) :
    IsInBeamDomain P ξ ↔
      (∃ uL : Wkp volume (subInterval 0 P.l₀) 2 4,
        (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)] Wkp.value 2 ξ.1.u.toWkp ∧
        W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (pt0L P) = 0 ∧
        ∃ uR : Wkp volume (subInterval P.l₀ P.l) 2 4,
          (Wkp.value 4 uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)] Wkp.value 2 ξ.1.u.toWkp ∧
          W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptlR P) = 0 ∧
          W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (ptl0L P) =
            W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P)) ∧
      (∃ vH : BeamDeflection P.l,
        Wkp.value 2 vH.toWkp = ξ.1.v ∧ ξ.1.q = vH.evalAt P.l_pos (ptl0Full P)) := Iff.rfl

private lemma zero_isInBeamDomain : IsInBeamDomain P (0 : BeamStateSpace P) := by
  refine ⟨⟨0, ?_, ?_, 0, ?_, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩
  · have h0L : Wkp.value 4 (0 : Wkp volume (subInterval 0 P.l₀) 2 4) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    have h0F : Wkp.value 2 ((0 : BeamStateSpace P).1.u.toWkp) = 0 := by
      rw [show (0 : BeamStateSpace P).1.u = 0 from rfl, BeamDeflection.toWkp_zero,
        ← Wkp.valueL_apply, map_zero]
    rw [h0L, h0F]
    exact (Lp.coeFn_zero ℝ 2 _).trans ((Lp.coeFn_zero ℝ 2 _).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))).symm
  · rw [wkp4SecondDerivW1p_zero, map_zero]; rfl
  · have h0R : Wkp.value 4 (0 : Wkp volume (subInterval P.l₀ P.l) 2 4) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    have h0F : Wkp.value 2 ((0 : BeamStateSpace P).1.u.toWkp) = 0 := by
      rw [show (0 : BeamStateSpace P).1.u = 0 from rfl, BeamDeflection.toWkp_zero,
        ← Wkp.valueL_apply, map_zero]
    rw [h0R, h0F]
    exact (Lp.coeFn_zero ℝ 2 _).trans ((Lp.coeFn_zero ℝ 2 _).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))).symm
  · rw [wkp4SecondDerivW1p_zero, map_zero]; rfl
  · simp only [wkp4SecondDerivW1p_zero, map_zero, ContinuousMap.zero_apply]
  · rw [BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]; rfl
  · simp [map_zero]

private lemma add_isInBeamDomain {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : IsInBeamDomain P ξ₁) (h₂ : IsInBeamDomain P ξ₂) :
    IsInBeamDomain P (ξ₁ + ξ₂) := by
  rcases h₁ with ⟨⟨uL₁, huL₁, h0₁, uR₁, huR₁, hl₁, hm₁⟩, ⟨vH₁, hv₁, hq₁⟩⟩
  rcases h₂ with ⟨⟨uL₂, huL₂, h0₂, uR₂, huR₂, hl₂, hm₂⟩, ⟨vH₂, hv₂, hq₂⟩⟩
  have huadd : (ξ₁ + ξ₂).1.u = ξ₁.1.u + ξ₂.1.u := rfl
  refine ⟨⟨uL₁ + uL₂, ?_, ?_, uR₁ + uR₂, ?_, ?_, ?_⟩, ⟨vH₁ + vH₂, ?_, ?_⟩⟩
  · rw [huadd]; exact restriction_ae_add P (beam_sub_left_le P) huL₁ huL₂
  · rw [wkp4SecondDerivW1p_add, map_add, ContinuousMap.add_apply, h0₁, h0₂, add_zero]
  · rw [huadd]; exact restriction_ae_add P (beam_sub_right_le P) huR₁ huR₂
  · rw [wkp4SecondDerivW1p_add, map_add, ContinuousMap.add_apply, hl₁, hl₂, add_zero]
  · rw [wkp4SecondDerivW1p_add, map_add, ContinuousMap.add_apply,
      wkp4SecondDerivW1p_add, map_add, ContinuousMap.add_apply, hm₁, hm₂]
  · rw [BeamDeflection.toWkp_add, Wkp.value_add, hv₁, hv₂]; rfl
  · change ξ₁.1.q + ξ₂.1.q = (vH₁ + vH₂).evalAt P.l_pos (ptl0Full P); rw [map_add, hq₁, hq₂]

private lemma smul_isInBeamDomain (c : ℝ) {ξ : BeamStateSpace P}
    (h : IsInBeamDomain P ξ) : IsInBeamDomain P (c • ξ) := by
  rcases h with ⟨⟨uL, huL, h0, uR, huR, hl, hm⟩, ⟨vH, hv, hq⟩⟩
  have husmul : (c • ξ).1.u = c • ξ.1.u := rfl
  refine ⟨⟨c • uL, ?_, ?_, c • uR, ?_, ?_, ?_⟩, ⟨c • vH, ?_, ?_⟩⟩
  · rw [husmul]; exact restriction_ae_smul P (beam_sub_left_le P) c huL
  · rw [wkp4SecondDerivW1p_smul, map_smul, ContinuousMap.smul_apply, h0, smul_eq_mul, mul_zero]
  · rw [husmul]; exact restriction_ae_smul P (beam_sub_right_le P) c huR
  · rw [wkp4SecondDerivW1p_smul, map_smul, ContinuousMap.smul_apply, hl, smul_eq_mul, mul_zero]
  · rw [wkp4SecondDerivW1p_smul, map_smul, ContinuousMap.smul_apply,
      wkp4SecondDerivW1p_smul, map_smul, ContinuousMap.smul_apply, hm]
  · rw [BeamDeflection.toWkp_smul, Wkp.value_smul, hv]; rfl
  · change c * ξ.1.q = (c • vH).evalAt P.l_pos (ptl0Full P); rw [map_smul, hq, smul_eq_mul]

/-- Operator domain `D(\tilde{A}) = D(A)` as a submodule of `BeamStateSpace P`. -/
def beamDomain : Submodule ℝ (BeamStateSpace P) where
  carrier := {ξ | IsInBeamDomain P ξ}
  zero_mem' := zero_isInBeamDomain P
  add_mem' h₁ h₂ := add_isInBeamDomain P h₁ h₂
  smul_mem' c _ h := smul_isInBeamDomain P c h

/-- Operator domain `D(\tilde{A}) = D(A)` viewed as a submodule of `BeamAmbientSpace P`. -/
def beamAmbientDomain : Submodule ℝ (BeamAmbientSpace P) :=
  (beamDomain P).map (compatibilitySubmodule P).subtype

@[simp]
theorem mem_beamDomain_iff (ξ : BeamStateSpace P) :
    ξ ∈ beamDomain P ↔ IsInBeamDomain P ξ := Iff.rfl

theorem mem_beamAmbientDomain_iff (ξ : BeamAmbientSpace P) :
    ξ ∈ beamAmbientDomain P ↔ ∃ h : ξ ∈ compatibilitySubmodule P, ⟨ξ, h⟩ ∈ beamDomain P :=
  ⟨fun ⟨x, hx, hxe⟩ ↦ ⟨hxe ▸ x.2, by cases x; cases hxe; exact hx⟩,
    fun ⟨h, hx⟩ ↦ ⟨⟨ξ, h⟩, hx, rfl⟩⟩

theorem beamAmbientDomain_le_compatibilitySubmodule :
    beamAmbientDomain P ≤ compatibilitySubmodule P := fun ξ hξ ↦
  ((mem_beamAmbientDomain_iff P ξ).mp hξ).1

/-- Canonical left `W^{4,2}(0, l₀)` piece of `ξ ∈ beamDomain P`. -/
def beamDomainUL {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    Wkp volume (subInterval 0 P.l₀) 2 4 := hξ.1.choose

/-- Canonical right `W^{4,2}(l₀, l)` piece of `ξ ∈ beamDomain P`. -/
def beamDomainUR {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    Wkp volume (subInterval P.l₀ P.l) 2 4 := hξ.1.choose_spec.2.2.choose

/-- Canonical `BeamDeflection P.l` lift of `ξ.1.v` for `ξ ∈ beamDomain P`. -/
def beamDomainVH {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    BeamDeflection P.l := hξ.2.choose

theorem beamDomainUL_ae {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    (Wkp.value 4 (beamDomainUL P hξ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      Wkp.value 2 ξ.1.u.toWkp := hξ.1.choose_spec.1

theorem beamDomainUL_secondDeriv_zero {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    W1p.intervalRepresentativeL P.l₀_pos
      (wkp4SecondDerivW1p (beamDomainUL P hξ)) (pt0L P) = 0 := hξ.1.choose_spec.2.1

theorem beamDomainUR_ae {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    (Wkp.value 4 (beamDomainUR P hξ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      Wkp.value 2 ξ.1.u.toWkp := hξ.1.choose_spec.2.2.choose_spec.1

theorem beamDomainUR_secondDeriv_l {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    W1p.intervalRepresentativeL P.l₀_lt_l
      (wkp4SecondDerivW1p (beamDomainUR P hξ)) (ptlR P) = 0 :=
  hξ.1.choose_spec.2.2.choose_spec.2.1

theorem beamDomain_secondDeriv_interface {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    W1p.intervalRepresentativeL P.l₀_pos
      (wkp4SecondDerivW1p (beamDomainUL P hξ)) (ptl0L P) =
    W1p.intervalRepresentativeL P.l₀_lt_l
      (wkp4SecondDerivW1p (beamDomainUR P hξ)) (ptl0R P) :=
  hξ.1.choose_spec.2.2.choose_spec.2.2

theorem beamDomainVH_value {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    Wkp.value 2 (beamDomainVH P hξ).toWkp = ξ.1.v := hξ.2.choose_spec.1

theorem beamDomainVH_evalAt_l0 {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    ξ.1.q = (beamDomainVH P hξ).evalAt P.l_pos (ptl0Full P) := hξ.2.choose_spec.2

theorem beamDomainUL_eq {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P)
    {uL : Wkp volume (subInterval 0 P.l₀) 2 4}
    (huL : (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)] Wkp.value 2 ξ.1.u.toWkp) :
    beamDomainUL P hξ = uL :=
  Wkp.ext 4 (Lp.ext ((beamDomainUL_ae P hξ).trans huL.symm))

theorem beamDomainUR_eq {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P)
    {uR : Wkp volume (subInterval P.l₀ P.l) 2 4}
    (huR : (Wkp.value 4 uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)] Wkp.value 2 ξ.1.u.toWkp) :
    beamDomainUR P hξ = uR :=
  Wkp.ext 4 (Lp.ext ((beamDomainUR_ae P hξ).trans huR.symm))

theorem beamDomainVH_eq {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P)
    {vH : BeamDeflection P.l} (hv : Wkp.value 2 vH.toWkp = ξ.1.v) :
    beamDomainVH P hξ = vH :=
  BeamDeflection.ext (Wkp.ext 2 ((beamDomainVH_value P hξ).trans hv.symm))

/-- The third-derivative jump `L = E I (u'''(l₀-) - u'''(l₀+))` for `ξ ∈ beamDomain P`. -/
def beamJump {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) : ℝ :=
  P.E * P.I *
    (W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p (beamDomainUL P hξ)) (ptl0L P) -
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p (beamDomainUR P hξ)) (ptl0R P))

theorem beamJump_def {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    beamJump P hξ = P.E * P.I *
      (W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p (beamDomainUL P hξ)) (ptl0L P) -
        W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p (beamDomainUR P hξ)) (ptl0R P)) :=
  (rfl)

private lemma indicator_memLp_beam_left (f : Lp ℝ 2 (volume.restrict (Ioo 0 P.l₀))) :
    MemLp ((Ioo 0 P.l₀).indicator (f : ℝ → ℝ)) 2 (volume.restrict (Ioo 0 P.l)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right P.l₀_lt_l.le)]
  exact Lp.memLp f

private lemma indicator_memLp_beam_right (f : Lp ℝ 2 (volume.restrict (Ioo P.l₀ P.l))) :
    MemLp ((Ioo P.l₀ P.l).indicator (f : ℝ → ℝ)) 2 (volume.restrict (Ioo 0 P.l)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left P.l₀_pos.le)]
  exact Lp.memLp f

/-- Assembled global `L²(0, l)` class of `-(E I / ρ) u''''` on `(0, l) \ {l₀}` for
`ξ ∈ beamDomain P`. -/
def beamUndampedAccel {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) : L2Interval P.l :=
  (-(P.E * P.I / P.rho)) •
    ((indicator_memLp_beam_left P (wkp4FourthDeriv (beamDomainUL P hξ))).toLp
        ((Ioo 0 P.l₀).indicator (wkp4FourthDeriv (beamDomainUL P hξ) : ℝ → ℝ)) +
      (indicator_memLp_beam_right P (wkp4FourthDeriv (beamDomainUR P hξ))).toLp
        ((Ioo P.l₀ P.l).indicator (wkp4FourthDeriv (beamDomainUR P hξ) : ℝ → ℝ)))

private lemma beamUndampedAccel_ae_aux {a b : ℝ} (hsub : subInterval a b ≤ beamInterval P.l)
    (gL : Lp ℝ 2 (volume.restrict (Ioo 0 P.l₀))) (gR : Lp ℝ 2 (volume.restrict (Ioo P.l₀ P.l)))
    (c : ℝ) :
    ((c • ((indicator_memLp_beam_left P gL).toLp ((Ioo 0 P.l₀).indicator (gL : ℝ → ℝ)) +
      (indicator_memLp_beam_right P gR).toLp ((Ioo P.l₀ P.l).indicator (gR : ℝ → ℝ))) :
        L2Interval P.l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ c * ((Ioo 0 P.l₀).indicator (gL : ℝ → ℝ) x +
        (Ioo P.l₀ P.l).indicator (gR : ℝ → ℝ) x) := by
  let extL := (indicator_memLp_beam_left P gL).toLp ((Ioo 0 P.l₀).indicator (gL : ℝ → ℝ))
  let extR := (indicator_memLp_beam_right P gR).toLp ((Ioo P.l₀ P.l).indicator (gR : ℝ → ℝ))
  have hm := ae_mono (Measure.restrict_mono (μ := volume) hsub le_rfl)
  filter_upwards [(Lp.coeFn_smul c (extL + extR)).filter_mono hm,
    (Lp.coeFn_add extL extR).filter_mono hm,
    (indicator_memLp_beam_left P gL).coeFn_toLp.filter_mono hm,
    (indicator_memLp_beam_right P gR).coeFn_toLp.filter_mono hm] with x hs ha hl hr
  change (c • (extL + extR) : L2Interval P.l) x = _
  rw [hs, Pi.smul_apply, ha, Pi.add_apply, hl, hr, smul_eq_mul]

theorem beamUndampedAccel_ae_left {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    (beamUndampedAccel P hξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      fun x ↦ -(P.E * P.I / P.rho) * wkp4FourthDeriv (beamDomainUL P hξ) x := by
  have haux := beamUndampedAccel_ae_aux P (beam_sub_left_le P)
    (wkp4FourthDeriv (beamDomainUL P hξ)) (wkp4FourthDeriv (beamDomainUR P hξ))
    (-(P.E * P.I / P.rho))
  rw [beamUndampedAccel]
  filter_upwards [haux, ae_restrict_mem measurableSet_Ioo] with x hx hxL
  rw [hx, indicator_of_mem hxL, indicator_of_notMem
    (fun hxR : x ∈ Ioo P.l₀ P.l ↦ not_lt.mpr hxL.2.le hxR.1), add_zero]

theorem beamUndampedAccel_ae_right {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P) :
    (beamUndampedAccel P hξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      fun x ↦ -(P.E * P.I / P.rho) * wkp4FourthDeriv (beamDomainUR P hξ) x := by
  have haux := beamUndampedAccel_ae_aux P (beam_sub_right_le P)
    (wkp4FourthDeriv (beamDomainUL P hξ)) (wkp4FourthDeriv (beamDomainUR P hξ))
    (-(P.E * P.I / P.rho))
  rw [beamUndampedAccel]
  filter_upwards [haux, ae_restrict_mem measurableSet_Ioo] with x hx hxR
  rw [hx, indicator_of_notMem (fun hxL : x ∈ Ioo 0 P.l₀ ↦ not_lt.mpr hxR.1.le hxL.2),
    indicator_of_mem hxR, zero_add]

private lemma beamDomainUL_add {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : ξ₁ ∈ beamDomain P) (h₂ : ξ₂ ∈ beamDomain P) :
    beamDomainUL P (add_mem h₁ h₂) = beamDomainUL P h₁ + beamDomainUL P h₂ :=
  beamDomainUL_eq P (add_mem h₁ h₂) (restriction_ae_add P (beam_sub_left_le P)
    (beamDomainUL_ae P h₁) (beamDomainUL_ae P h₂))

private lemma beamDomainUR_add {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : ξ₁ ∈ beamDomain P) (h₂ : ξ₂ ∈ beamDomain P) :
    beamDomainUR P (add_mem h₁ h₂) = beamDomainUR P h₁ + beamDomainUR P h₂ :=
  beamDomainUR_eq P (add_mem h₁ h₂) (restriction_ae_add P (beam_sub_right_le P)
    (beamDomainUR_ae P h₁) (beamDomainUR_ae P h₂))

private lemma beamDomainVH_add {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : ξ₁ ∈ beamDomain P) (h₂ : ξ₂ ∈ beamDomain P) :
    beamDomainVH P (add_mem h₁ h₂) = beamDomainVH P h₁ + beamDomainVH P h₂ := by
  apply beamDomainVH_eq P (add_mem h₁ h₂)
  rw [BeamDeflection.toWkp_add, Wkp.value_add, beamDomainVH_value, beamDomainVH_value]; rfl

private lemma beamDomainUL_smul (c : ℝ) {ξ : BeamStateSpace P} (h : ξ ∈ beamDomain P) :
    beamDomainUL P (Submodule.smul_mem _ c h) = c • beamDomainUL P h :=
  beamDomainUL_eq P (Submodule.smul_mem _ c h)
    (restriction_ae_smul P (beam_sub_left_le P) c (beamDomainUL_ae P h))

private lemma beamDomainUR_smul (c : ℝ) {ξ : BeamStateSpace P} (h : ξ ∈ beamDomain P) :
    beamDomainUR P (Submodule.smul_mem _ c h) = c • beamDomainUR P h :=
  beamDomainUR_eq P (Submodule.smul_mem _ c h)
    (restriction_ae_smul P (beam_sub_right_le P) c (beamDomainUR_ae P h))

private lemma beamDomainVH_smul (c : ℝ) {ξ : BeamStateSpace P} (h : ξ ∈ beamDomain P) :
    beamDomainVH P (Submodule.smul_mem _ c h) = c • beamDomainVH P h := by
  apply beamDomainVH_eq P (Submodule.smul_mem _ c h)
  rw [BeamDeflection.toWkp_smul, Wkp.value_smul, beamDomainVH_value]; rfl

private lemma beamUndampedAccel_add {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : ξ₁ ∈ beamDomain P) (h₂ : ξ₂ ∈ beamDomain P) :
    beamUndampedAccel P (add_mem h₁ h₂) = beamUndampedAccel P h₁ + beamUndampedAccel P h₂ := by
  apply Lp.ext
  refine ae_restrict_Ioo_of_split P ?_ ?_
  · have hadd := (Lp.coeFn_add (beamUndampedAccel P h₁) (beamUndampedAccel P h₂)).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
    have hg4 : (wkp4FourthDeriv (beamDomainUL P (add_mem h₁ h₂)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 P.l₀)] fun x ↦
          wkp4FourthDeriv (beamDomainUL P h₁) x + wkp4FourthDeriv (beamDomainUL P h₂) x := by
      rw [beamDomainUL_add P h₁ h₂, wkp4FourthDeriv_add]; exact Lp.coeFn_add _ _
    filter_upwards [beamUndampedAccel_ae_left P (add_mem h₁ h₂), beamUndampedAccel_ae_left P h₁,
      beamUndampedAccel_ae_left P h₂, hadd, hg4] with x h12 h1 h2 ha hg
    rw [ha, Pi.add_apply, h12, h1, h2, hg]; ring
  · have hadd := (Lp.coeFn_add (beamUndampedAccel P h₁) (beamUndampedAccel P h₂)).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
    have hg4 : (wkp4FourthDeriv (beamDomainUR P (add_mem h₁ h₂)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo P.l₀ P.l)] fun x ↦
          wkp4FourthDeriv (beamDomainUR P h₁) x + wkp4FourthDeriv (beamDomainUR P h₂) x := by
      rw [beamDomainUR_add P h₁ h₂, wkp4FourthDeriv_add]; exact Lp.coeFn_add _ _
    filter_upwards [beamUndampedAccel_ae_right P (add_mem h₁ h₂), beamUndampedAccel_ae_right P h₁,
      beamUndampedAccel_ae_right P h₂, hadd, hg4] with x h12 h1 h2 ha hg
    rw [ha, Pi.add_apply, h12, h1, h2, hg]; ring

private lemma beamUndampedAccel_smul (c : ℝ) {ξ : BeamStateSpace P} (h : ξ ∈ beamDomain P) :
    beamUndampedAccel P (Submodule.smul_mem _ c h) = c • beamUndampedAccel P h := by
  apply Lp.ext
  refine ae_restrict_Ioo_of_split P ?_ ?_
  · have hsmul := (Lp.coeFn_smul c (beamUndampedAccel P h)).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
    have hg4 : (wkp4FourthDeriv (beamDomainUL P (Submodule.smul_mem _ c h)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 P.l₀)] fun x ↦ c * wkp4FourthDeriv (beamDomainUL P h) x := by
      rw [beamDomainUL_smul P c h, wkp4FourthDeriv_smul]; exact Lp.coeFn_smul c _
    filter_upwards [beamUndampedAccel_ae_left P (Submodule.smul_mem _ c h),
      beamUndampedAccel_ae_left P h, hsmul, hg4] with x hc h1 hs hg
    rw [hs, Pi.smul_apply, smul_eq_mul, hc, h1, hg]; ring
  · have hsmul := (Lp.coeFn_smul c (beamUndampedAccel P h)).filter_mono
      (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
    have hg4 : (wkp4FourthDeriv (beamDomainUR P (Submodule.smul_mem _ c h)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo P.l₀ P.l)] fun x ↦ c * wkp4FourthDeriv (beamDomainUR P h) x := by
      rw [beamDomainUR_smul P c h, wkp4FourthDeriv_smul]; exact Lp.coeFn_smul c _
    filter_upwards [beamUndampedAccel_ae_right P (Submodule.smul_mem _ c h),
      beamUndampedAccel_ae_right P h, hsmul, hg4] with x hc h1 hs hg
    rw [hs, Pi.smul_apply, smul_eq_mul, hc, h1, hg]; ring

private lemma beamJump_add {ξ₁ ξ₂ : BeamStateSpace P}
    (h₁ : ξ₁ ∈ beamDomain P) (h₂ : ξ₂ ∈ beamDomain P) :
    beamJump P (add_mem h₁ h₂) = beamJump P h₁ + beamJump P h₂ := by
  rw [beamJump, beamJump, beamJump, beamDomainUL_add P h₁ h₂, beamDomainUR_add P h₁ h₂,
    wkp4ThirdDerivW1p_add, map_add, ContinuousMap.add_apply,
    wkp4ThirdDerivW1p_add, map_add, ContinuousMap.add_apply]
  ring

private lemma beamJump_smul (c : ℝ) {ξ : BeamStateSpace P} (h : ξ ∈ beamDomain P) :
    beamJump P (Submodule.smul_mem _ c h) = c * beamJump P h := by
  rw [beamJump, beamJump, beamDomainUL_smul P c h, beamDomainUR_smul P c h,
    wkp4ThirdDerivW1p_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    wkp4ThirdDerivW1p_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- The undamped open-loop differential operator `A : D(A) → X₀` (`Asymptotic.tex`,
line 224). -/
def undampedBeamOp : BeamStateSpace P →ₗ.[ℝ] BeamStateSpace P where
  domain := beamDomain P
  toFun :=
    { toFun := fun ξ ↦
        ⟨⟨beamDomainVH P ξ.2, beamUndampedAccel P ξ.2, ξ.1.1.q,
            (1 / P.m) * (beamJump P ξ.2 - P.kappa * ξ.1.1.p)⟩,
          (mem_compatibilitySubmodule_iff P _).mpr (beamDomainVH_evalAt_l0 P ξ.2)⟩
      map_add' := fun ξ₁ ξ₂ ↦ by
        apply Subtype.ext
        apply BeamAmbientSpace.ext
        · exact beamDomainVH_add P ξ₁.2 ξ₂.2
        · exact beamUndampedAccel_add P ξ₁.2 ξ₂.2
        · rfl
        · change (1 / P.m) * (beamJump P (add_mem ξ₁.2 ξ₂.2) - P.kappa * (ξ₁.1.1.p + ξ₂.1.1.p)) =
            (1 / P.m) * (beamJump P ξ₁.2 - P.kappa * ξ₁.1.1.p) +
            (1 / P.m) * (beamJump P ξ₂.2 - P.kappa * ξ₂.1.1.p)
          rw [beamJump_add P ξ₁.2 ξ₂.2]; ring
      map_smul' := fun c ξ ↦ by
        apply Subtype.ext
        apply BeamAmbientSpace.ext
        · exact beamDomainVH_smul P c ξ.2
        · exact beamUndampedAccel_smul P c ξ.2
        · rfl
        · change (1 / P.m) *
              (beamJump P (Submodule.smul_mem _ c ξ.2) - P.kappa * (c * ξ.1.1.p)) =
            c * ((1 / P.m) * (beamJump P ξ.2 - P.kappa * ξ.1.1.p))
          rw [beamJump_smul P c ξ.2]; ring }

@[simp]
theorem undampedBeamOp_domain : (undampedBeamOp P).domain = beamDomain P := (rfl)

/-- Coerce a membership witness in `(undampedBeamOp P).domain` to `beamDomain P`. -/
theorem mem_beamDomain_of_undamped (ξ : (undampedBeamOp P).domain) :
    (ξ : BeamStateSpace P) ∈ beamDomain P := by
  rw [← undampedBeamOp_domain P]; exact ξ.2

theorem undampedBeamOp_apply (ξ : (undampedBeamOp P).domain) :
    ((undampedBeamOp P ξ : BeamStateSpace P) : BeamAmbientSpace P) =
      ⟨beamDomainVH P (mem_beamDomain_of_undamped P ξ),
        beamUndampedAccel P (mem_beamDomain_of_undamped P ξ), ξ.1.1.q,
        (1 / P.m) * (beamJump P (mem_beamDomain_of_undamped P ξ) - P.kappa * ξ.1.1.p)⟩ := (rfl)

/-- Assemble four bounded component maps into a bounded linear map into `BeamAmbientSpace P`. -/
def mkAmbientCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Tu : E →L[ℝ] BeamDeflection P.l) (Tv : E →L[ℝ] L2Interval P.l)
    (Tp Tq : E →L[ℝ] ℝ) : E →L[ℝ] BeamAmbientSpace P :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨Tu x, Tv x, Tp x, Tq x⟩
      map_add' := fun x y ↦ by ext <;> simp [map_add]
      map_smul' := fun c x ↦ by ext <;> simp [map_smul] }
    (Real.sqrt (P.E * P.I * ‖Tu‖ ^ 2 + P.rho * ‖Tv‖ ^ 2 + P.kappa * ‖Tp‖ ^ 2 + P.m * ‖Tq‖ ^ 2))
    fun x ↦ by
      have hEI : 0 ≤ P.E * P.I := (mul_pos P.E_pos P.I_pos).le
      have hsq : ‖(⟨Tu x, Tv x, Tp x, Tq x⟩ : BeamAmbientSpace P)‖ ^ 2 ≤
          (P.E * P.I * ‖Tu‖ ^ 2 + P.rho * ‖Tv‖ ^ 2 + P.kappa * ‖Tp‖ ^ 2 + P.m * ‖Tq‖ ^ 2) *
            ‖x‖ ^ 2 := by
        rw [BeamAmbientSpace.norm_sq_def]
        have hu := pow_le_pow_left₀ (norm_nonneg _) (Tu.le_opNorm x) 2
        have hv := pow_le_pow_left₀ (norm_nonneg _) (Tv.le_opNorm x) 2
        have hp : Tp x ^ 2 ≤ (‖Tp‖ * ‖x‖) ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (Tp.le_opNorm x) 2
        have hq : Tq x ^ 2 ≤ (‖Tq‖ * ‖x‖) ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (Tq.le_opNorm x) 2
        nlinarith [P.rho_pos.le, P.kappa_pos.le, P.m_pos.le]
      have hC : 0 ≤ P.E * P.I * ‖Tu‖ ^ 2 + P.rho * ‖Tv‖ ^ 2 + P.kappa * ‖Tp‖ ^ 2 +
          P.m * ‖Tq‖ ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg hEI (sq_nonneg _))
          (mul_nonneg P.rho_pos.le (sq_nonneg _))) (mul_nonneg P.kappa_pos.le (sq_nonneg _)))
          (mul_nonneg P.m_pos.le (sq_nonneg _))
      calc
        ‖(⟨Tu x, Tv x, Tp x, Tq x⟩ : BeamAmbientSpace P)‖
            = Real.sqrt (‖(⟨Tu x, Tv x, Tp x, Tq x⟩ : BeamAmbientSpace P)‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((P.E * P.I * ‖Tu‖ ^ 2 + P.rho * ‖Tv‖ ^ 2 + P.kappa * ‖Tp‖ ^ 2 +
              P.m * ‖Tq‖ ^ 2) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (P.E * P.I * ‖Tu‖ ^ 2 + P.rho * ‖Tv‖ ^ 2 + P.kappa * ‖Tp‖ ^ 2 +
              P.m * ‖Tq‖ ^ 2) * ‖x‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem mkAmbientCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Tu : E →L[ℝ] BeamDeflection P.l) (Tv : E →L[ℝ] L2Interval P.l)
    (Tp Tq : E →L[ℝ] ℝ) (x : E) :
    mkAmbientCLM P Tu Tv Tp Tq x = ⟨Tu x, Tv x, Tp x, Tq x⟩ := (rfl)

private def feedbackForceFunctional : BeamStateSpace P →L[ℝ] ℝ :=
  (-(P.alpha0 / P.m)) • ((BeamAmbientSpace.projQ P).comp (compatibilitySubmodule P).subtypeL)

private def feedbackActuatorCLM (j : Fin k) : BeamStateSpace P →L[ℝ] L2Interval P.l :=
  ((-(P.alpha j / P.rho)) •
    ((innerSL ℝ (P.secondDerivLp j)).comp
      ((BeamAmbientSpace.projV P).comp (compatibilitySubmodule P).subtypeL))).smulRight
    (P.secondDerivLp j)

private def feedbackAmbientCLM : BeamStateSpace P →L[ℝ] BeamAmbientSpace P :=
  mkAmbientCLM P 0 (∑ j : Fin k, feedbackActuatorCLM P j) 0 (feedbackForceFunctional P)

/-- Bounded finite-rank linear feedback perturbation `K = \tilde{A} - A` on `BeamStateSpace P`. -/
def beamFeedbackCLM : BeamStateSpace P →L[ℝ] BeamStateSpace P :=
  (feedbackAmbientCLM P).codRestrict (compatibilitySubmodule P) fun ξ ↦ by
    rw [mem_compatibilitySubmodule_iff]
    change (0 : ℝ) = (0 : BeamDeflection P.l).evalAt P.l_pos (ptl0Full P)
    rw [map_zero]

theorem beamFeedbackCLM_apply_u (ξ : BeamStateSpace P) : (beamFeedbackCLM P ξ).1.u = 0 := (rfl)
theorem beamFeedbackCLM_apply_p (ξ : BeamStateSpace P) : (beamFeedbackCLM P ξ).1.p = 0 := (rfl)

theorem beamFeedbackCLM_apply_q (ξ : BeamStateSpace P) :
    (beamFeedbackCLM P ξ).1.q = -(P.alpha0 / P.m) * ξ.1.q := by
  change feedbackForceFunctional P ξ = _
  simp [feedbackForceFunctional, BeamAmbientSpace.projQ_apply]

theorem beamFeedbackCLM_apply_v (ξ : BeamStateSpace P) :
    (beamFeedbackCLM P ξ).1.v =
      ∑ j : Fin k, (-(P.alpha j / P.rho) *
        ∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.v x) • P.secondDerivLp j := by
  change (∑ j : Fin k, feedbackActuatorCLM P j) ξ = _
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [feedbackActuatorCLM, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
    BeamAmbientSpace.projV_apply, innerSL_apply_apply, smul_eq_mul]
  congr 2
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [P.secondDerivLp_ae j] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The closed-loop damped beam-shaker operator `\tilde{A} = A + K` on `BeamStateSpace P`. -/
def dampedBeamOp : BeamStateSpace P →ₗ.[ℝ] BeamStateSpace P :=
  (beamFeedbackCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P) +ᵥ undampedBeamOp P

@[simp]
theorem dampedBeamOp_domain : (dampedBeamOp P).domain = beamDomain P := (rfl)

/-- Embed an element of `D(\tilde{A})` into `D(A)`. -/
@[expose] def toUndampedDomain (ξ : (dampedBeamOp P).domain) : (undampedBeamOp P).domain :=
  ⟨ξ.1, by rw [undampedBeamOp_domain P, ← dampedBeamOp_domain P]; exact ξ.2⟩

@[simp]
theorem toUndampedDomain_coe (ξ : (dampedBeamOp P).domain) :
    (toUndampedDomain P ξ : BeamStateSpace P) = (ξ : BeamStateSpace P) := (rfl)

/-- Coerce a membership witness in `(dampedBeamOp P).domain` to `beamDomain P`. -/
theorem mem_beamDomain_of_damped (ξ : (dampedBeamOp P).domain) :
    (ξ : BeamStateSpace P) ∈ beamDomain P := by
  rw [← dampedBeamOp_domain P]; exact ξ.2

theorem dampedBeamOp_apply (ξ : (dampedBeamOp P).domain) :
    (dampedBeamOp P ξ : BeamStateSpace P) =
      beamFeedbackCLM P ξ.1 + undampedBeamOp P (toUndampedDomain P ξ) := by
  rw [show (dampedBeamOp P ξ : BeamStateSpace P) =
      ((beamFeedbackCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P) +ᵥ undampedBeamOp P)
        ⟨ξ.1, ξ.2⟩ from rfl, LinearPMap.vadd_apply]
  rfl

/-- The closed-loop operator `\tilde{A}` embedded into the ambient Hilbert space
`BeamAmbientSpace P` with domain `beamAmbientDomain P ⊊ BeamAmbientSpace P`. -/
def dampedBeamAmbientOp : BeamAmbientSpace P →ₗ.[ℝ] BeamAmbientSpace P where
  domain := beamAmbientDomain P
  toFun :=
    { toFun := fun ξ ↦
        (dampedBeamOp P ⟨⟨ξ.1, ((mem_beamAmbientDomain_iff P ξ.1).mp ξ.2).1⟩,
          ((mem_beamAmbientDomain_iff P ξ.1).mp ξ.2).2⟩ : BeamStateSpace P).1
      map_add' := fun ξ₁ ξ₂ ↦ congrArg Subtype.val ((dampedBeamOp P).map_add
        ⟨⟨ξ₁.1, ((mem_beamAmbientDomain_iff P ξ₁.1).mp ξ₁.2).1⟩,
          ((mem_beamAmbientDomain_iff P ξ₁.1).mp ξ₁.2).2⟩
        ⟨⟨ξ₂.1, ((mem_beamAmbientDomain_iff P ξ₂.1).mp ξ₂.2).1⟩,
          ((mem_beamAmbientDomain_iff P ξ₂.1).mp ξ₂.2).2⟩)
      map_smul' := fun c ξ ↦ congrArg Subtype.val ((dampedBeamOp P).map_smul c
        ⟨⟨ξ.1, ((mem_beamAmbientDomain_iff P ξ.1).mp ξ.2).1⟩,
          ((mem_beamAmbientDomain_iff P ξ.1).mp ξ.2).2⟩) }

@[simp]
theorem dampedBeamAmbientOp_domain :
    (dampedBeamAmbientOp P).domain = beamAmbientDomain P := (rfl)

/-- Coerce an element of `D(\tilde{A})` in `BeamAmbientSpace P` into `D(\tilde{A})` on
`BeamStateSpace P`. -/
@[expose] def toDampedStateDomain (ξ : (dampedBeamAmbientOp P).domain) : (dampedBeamOp P).domain :=
  ⟨⟨ξ.1, ((mem_beamAmbientDomain_iff P ξ.1).mp (by
      rw [← dampedBeamAmbientOp_domain P]; exact ξ.2)).1⟩,
    by
      rw [dampedBeamOp_domain P]
      exact ((mem_beamAmbientDomain_iff P ξ.1).mp (by
        rw [← dampedBeamAmbientOp_domain P]; exact ξ.2)).2⟩

@[simp]
theorem toDampedStateDomain_coe (ξ : (dampedBeamAmbientOp P).domain) :
    ((toDampedStateDomain P ξ : BeamStateSpace P) : BeamAmbientSpace P) = ξ.1 := (rfl)

theorem dampedBeamAmbientOp_apply (ξ : (dampedBeamAmbientOp P).domain) :
    dampedBeamAmbientOp P ξ = (dampedBeamOp P (toDampedStateDomain P ξ) : BeamStateSpace P).1 :=
  (rfl)

end Operators

end

end Papers.arxiv_2105_08439

end
