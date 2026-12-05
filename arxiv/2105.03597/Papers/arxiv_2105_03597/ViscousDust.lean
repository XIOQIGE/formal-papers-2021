/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peibiao Zhao, Uday Chand De, Bülent Ünal,
   Krishnendu De, "Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
   spacetime", arXiv:2105.03597 (v1), https://arxiv.org/abs/2105.03597, DOI:
   https://doi.org/10.1142/S0219887821502170. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2105_03597.Defs

import PaperLib.Geometry.PseudoRiemannian.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Viscous and Dust Fluid Pseudosymmetric Spacetimes (`arXiv:2105.03597v1`, Section 4)

Formalizes Section 4 (`manuscript.tex:364-430`) of Peibiao Zhao, Uday Chand De, Bülent Ünal, and
Krishnendu De, *Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
spacetime* (`arXiv:2105.03597v1`).

## Main results

* `Papers.arxiv_2105_03597.viscousFluid_energyDensity_eq`: relation `κ * σ = R₀` for viscous
  fluid `(PS)_n` spacetimes of constant scalar curvature (eq. `(4.4)`).
* `Papers.arxiv_2105_03597.viscousFluid_contracted_einstein_eq`: contracted Einstein equation
  for viscous fluids (eq. `(4.3)`).
* `Papers.arxiv_2105_03597.viscousFluid_isentropic_eq`,
  `Papers.arxiv_2105_03597.viscousFluid_isentropic_eq'`: Theorem 4.1 (`\label{thm4.1}`, eq.
  `(4.5)`), showing a viscous fluid `(PS)_n` spacetime of constant scalar curvature satisfies the
  isentropic equation of state `p = ((4 - n) / (2 (n - 1))) σ`.
* `Papers.arxiv_2105_03597.viscousFluid_pressure_eq_zero_dim_four`,
  `Papers.arxiv_2105_03597.viscousFluid_isDustFluid_of_dim_four`: Remark
  (`manuscript.tex:402-404`) for `n = 4` giving `p = 0` and dust stress-energy once anisotropic
  pressure vanishes.
* `Papers.arxiv_2105_03597.dustFluid_energyDensity_eq`,
  `Papers.arxiv_2105_03597.dustFluid_contracted_einstein_eq`: eqs. `(4.8)` and `(4.9)`.
* `Papers.arxiv_2105_03597.dustFluid_isVacuum_of_const_scalarCurvature`,
  `dustFluid_isVacuum_of_isChakiPseudosymmetric`: Theorem 4.2, proving every `(PS)_n` dust fluid
  spacetime with constant scalar curvature
  satisfying Einstein's field equations without cosmological constant is vacuum (`R = 0`, `σ = 0`,
  `T = 0`), proved uniformly in all dimensions including `n = 4` (both when the Chaki `1`-form
  equals `v` and for arbitrary Chaki `1`-forms `η`).
* `Papers.arxiv_2105_03597.viscous_dust_nonvacuous_witness`: joint non-vacuity witness for all
  viscous and dust fluid hypotheses on 4D Minkowski space `(ℝ⁴, minkowskiMetric4)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

section ViscousAndDust

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private lemma metricTrace_covectorTensorSelf
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u w ↦ α u * α w)
        (fun _ _ _ ↦ by simp only [map_add, add_mul])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by simp only [map_add, mul_add])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)) =
      g x (g.sharp x α) (g.sharp x α) := by
  have hmk :
      LinearMap.mk₂ ℝ (fun u w ↦ α u * α w)
        (fun _ _ _ ↦ by simp only [map_add, add_mul])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by simp only [map_add, mul_add])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring) =
        α.toLinearMap.smulRight α.toLinearMap := by
    ext u w; rfl
  rw [hmk, LinearMap.BilinForm.metricTrace_smulRight, ← g.sharp_eq_metricSharp x,
    ← g.apply_sharp_apply x α]

private lemma contracted_einstein_viscous_aux
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ : ℝ}
    (hE : SatisfiesEinsteinEq g κ T)
    (hT : IsViscousFluidStressEnergy g T p σ v D) (x : M) :
    ((2 - (Module.finrank ℝ E : ℝ)) / 2) * g.scalarCurvature g.leviCivitaConnection x =
      κ * (((Module.finrank ℝ E : ℝ) - 1) * p x - σ x) := by
  let vv : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u w ↦ v x u * v x w)
      (fun _ _ _ ↦ by simp only [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by simp only [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hbilin :
      g.leviCivitaConnection.ricciTensor x -
        (g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm =
      (κ * (p x + σ x)) • vv + (κ * p x) • (g x).toBilinForm + κ • (D x).toBilinForm := by
    ext u w
    have he := (satisfiesEinsteinEq_iff g κ T).mp hE x u w
    have ht := ((isViscousFluidStressEnergy_iff g T p σ v D).mp hT).2.2.2.2.2 x u w
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, vv, LinearMap.mk₂_apply]
    rw [he, ht]
    ring
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  have hvv : (g x).toBilinForm.metricTrace (g.nondegenerate x) vv = -1 := by
    rw [metricTrace_covectorTensorSelf g x (v x)]
    exact ((isViscousFluidStressEnergy_iff g T p σ v D).mp hT).2.1 x
  have hD : (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x).toBilinForm = 0 :=
    ((isViscousFluidStressEnergy_iff g T p σ v D).mp hT).2.2.2.2.1 x
  rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    ← g.scalarCurvature_def, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq,
    hvv, hD] at htr
  linarith

omit [T2Space M] in
private lemma isViscousFluidStressEnergy_of_isDustFluidStressEnergy
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hT : IsDustFluidStressEnergy g T σ v) :
    IsViscousFluidStressEnergy g T 0 σ v 0 := by
  obtain ⟨hv_sm, hv_unit, hT_eq⟩ := (isDustFluidStressEnergy_iff g T σ v).mp hT
  refine (isViscousFluidStressEnergy_iff g T 0 σ v 0).mpr
    ⟨hv_sm, hv_unit, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ ?_, fun x u w ↦ ?_⟩
  · change (g x).toBilinForm.metricTrace (g.nondegenerate x) 0 = 0
    exact LinearMap.BilinForm.metricTrace_zero _ _
  · simp only [Pi.zero_apply, zero_apply, zero_add, zero_mul, add_zero]
    exact hT_eq x u w

/-- In a viscous fluid Chaki pseudosymmetric manifold with constant scalar curvature satisfying
Einstein's field equations without cosmological constant, the energy density and scalar curvature
are related by `κ * σ x = R₀`. -/
theorem viscousFluid_energyDensity_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T)
    (hT : IsViscousFluidStressEnergy g T p σ v D) :
    ∀ x : M, κ * σ x = R₀ := by
  intro x
  obtain ⟨_, hv_unit, _, hDv, _, hTeq⟩ := (isViscousFluidStressEnergy_iff g T p σ v D).mp hT
  let vSharp : TangentSpace I x := g.sharp x (v x)
  have hv_eval : v x vSharp = -1 := by
    have h := g.apply_sharp_apply x (v x) vSharp
    rw [hv_unit x] at h
    exact h.symm
  have hRic : g.leviCivitaConnection.ricciTensor x vSharp vSharp = R₀ / 2 := by
    have h1 := ricciTensor_sharp_eq_of_isChakiPseudosymmetric_const_scalarCurvature hη hR x vSharp
    rw [hR x, hv_eval] at h1
    linarith
  have he := (satisfiesEinsteinEq_iff g κ T).mp hE x vSharp vSharp
  rw [hRic, hR x, hv_unit x, hTeq x vSharp vSharp, hv_eval, hv_unit x, hDv x vSharp] at he
  linarith

/-- Contracted Einstein field equation for a viscous fluid manifold without cosmological
constant (`κ ≠ 0`): `((2 - n) / (2 * κ)) * R = (n - 1) * p - σ`, where `n = finrank ℝ E`. -/
theorem viscousFluid_contracted_einstein_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ : ℝ}
    (hκ : κ ≠ 0) (hE : SatisfiesEinsteinEq g κ T)
    (hT : IsViscousFluidStressEnergy g T p σ v D) :
    ∀ x : M,
      ((2 - (Module.finrank ℝ E : ℝ)) / (2 * κ)) * g.scalarCurvature g.leviCivitaConnection x =
        ((Module.finrank ℝ E : ℝ) - 1) * p x - σ x := by
  intro x
  have haux := contracted_einstein_viscous_aux hE hT x
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  field_simp
  linarith

/-- A viscous fluid Chaki pseudosymmetric manifold with constant scalar curvature in dimension
`n ≥ 2` satisfying Einstein's field equations without cosmological constant (`κ ≠ 0`) is
isentropic with equation of state `p = ((4 - n) / (2 * (n - 1))) * σ`. -/
theorem viscousFluid_isentropic_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsViscousFluidStressEnergy g T p σ v D)
    (hn : 2 ≤ Module.finrank ℝ E) :
    ∀ x : M, p x =
      ((4 - (Module.finrank ℝ E : ℝ)) / (2 * ((Module.finrank ℝ E : ℝ) - 1))) * σ x := by
  intro x
  have hσ := viscousFluid_energyDensity_eq hη hR hE hT x
  have hc := viscousFluid_contracted_einstein_eq hκ hE hT x
  rw [hR x, ← hσ] at hc
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hden : 2 * ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := mul_ne_zero two_ne_zero hn1
  have hlin : (2 - (Module.finrank ℝ E : ℝ)) / 2 * σ x =
      ((Module.finrank ℝ E : ℝ) - 1) * p x - σ x := by
    have hmul :
        ((2 - (Module.finrank ℝ E : ℝ)) / (2 * κ)) * (κ * σ x) =
          (2 - (Module.finrank ℝ E : ℝ)) / 2 * σ x := by
      field_simp
    linarith
  field_simp
  linarith

/-- Paired form of the viscous fluid equation of state and energy density relation under constant
scalar curvature and Chaki pseudosymmetry (`n ≥ 2`, `κ ≠ 0`). -/
theorem viscousFluid_isentropic_eq'
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsViscousFluidStressEnergy g T p σ v D)
    (hn : 2 ≤ Module.finrank ℝ E) :
    ∀ x : M, κ * σ x = R₀ ∧
      p x = ((4 - (Module.finrank ℝ E : ℝ)) / (2 * ((Module.finrank ℝ E : ℝ) - 1))) * σ x :=
  fun x ↦ ⟨viscousFluid_energyDensity_eq hη hR hE hT x,
    viscousFluid_isentropic_eq hη hR hE hκ hT hn x⟩

/-- In four dimensions, a viscous fluid Chaki pseudosymmetric manifold of constant scalar
curvature satisfying Einstein's field equations without cosmological constant (`κ ≠ 0`) has zero
isotropic pressure `p = 0`, so the anisotropic-free tensor `T - D` is a dust stress-energy
tensor. -/
theorem viscousFluid_pressure_eq_zero_dim_four
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsViscousFluidStressEnergy g T p σ v D)
    (hn : Module.finrank ℝ E = 4) :
    (∀ x : M, p x = 0) ∧ IsDustFluidStressEnergy g (fun y ↦ T y - D y) σ v := by
  have hp : ∀ x : M, p x = 0 := by
    intro x
    have hiso := viscousFluid_isentropic_eq hη hR hE hκ hT (by omega) x
    rw [hn] at hiso
    norm_num at hiso
    exact hiso
  obtain ⟨hv_sm, hv_unit, _, _, _, hTeq⟩ := (isViscousFluidStressEnergy_iff g T p σ v D).mp hT
  refine ⟨hp, (isDustFluidStressEnergy_iff g (fun y ↦ T y - D y) σ v).mpr
    ⟨hv_sm, hv_unit, fun x u w ↦ ?_⟩⟩
  simp only [sub_apply, hTeq x u w, hp x, zero_add, zero_mul, add_zero, add_sub_cancel_right]

/-- In four dimensions, when the anisotropic pressure tensor `D` vanishes identically, a viscous
fluid Chaki pseudosymmetric manifold of constant scalar curvature satisfying Einstein's field
equations without cosmological constant (`κ ≠ 0`) has dust fluid stress-energy `T`. -/
theorem viscousFluid_isDustFluid_of_dim_four
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsViscousFluidStressEnergy g T p σ v D)
    (hn : Module.finrank ℝ E = 4) (hD : ∀ x : M, D x = 0) :
    IsDustFluidStressEnergy g T σ v := by
  have hp := (viscousFluid_pressure_eq_zero_dim_four hη hR hE hκ hT hn).1
  obtain ⟨hv_sm, hv_unit, _, _, _, hTeq⟩ := (isViscousFluidStressEnergy_iff g T p σ v D).mp hT
  refine (isDustFluidStressEnergy_iff g T σ v).mpr ⟨hv_sm, hv_unit, fun x u w ↦ ?_⟩
  have hz : (0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u w = 0 := rfl
  rw [hTeq x u w, hp x, hD x, hz]
  ring

/-- In a dust fluid Chaki pseudosymmetric manifold with constant scalar curvature satisfying
Einstein's field equations without cosmological constant, `κ * σ x = R₀`. -/
theorem dustFluid_energyDensity_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T)
    (hT : IsDustFluidStressEnergy g T σ v) :
    ∀ x : M, κ * σ x = R₀ :=
  viscousFluid_energyDensity_eq hη hR hE
    (isViscousFluidStressEnergy_of_isDustFluidStressEnergy hT)

/-- Contracted Einstein field equation for a dust fluid manifold without cosmological constant:
`((2 - n) / 2) * R = -(κ * σ)`. -/
theorem dustFluid_contracted_einstein_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ} {κ : ℝ}
    (hE : SatisfiesEinsteinEq g κ T)
    (hT : IsDustFluidStressEnergy g T σ v) :
    ∀ x : M,
      ((2 - (Module.finrank ℝ E : ℝ)) / 2) * g.scalarCurvature g.leviCivitaConnection x =
        -(κ * σ x) := by
  intro x
  have haux := contracted_einstein_viscous_aux hE
    (isViscousFluidStressEnergy_of_isDustFluidStressEnergy hT) x
  simp only [Pi.zero_apply, mul_zero, zero_sub] at haux
  linarith

/-- Every Chaki pseudosymmetric dust fluid manifold of constant scalar curvature satisfying
Einstein's field equations without cosmological constant (`κ ≠ 0`) is vacuum (`R = 0`, `σ = 0`,
and `T = 0`), in all dimensions including `n = 4`. -/
theorem dustFluid_isVacuum_of_const_scalarCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {σ : M → ℝ} {v : (x : M) → TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hη : IsChakiPseudosymmetricFor g v)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsDustFluidStressEnergy g T σ v) :
    (∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 0) ∧
      (∀ x : M, σ x = 0) ∧ (∀ x : M, T x = 0) := by
  obtain ⟨hv_sm, hv_unit, hTeq⟩ := (isDustFluidStressEnergy_iff g T σ v).mp hT
  have hκσ := dustFluid_energyDensity_eq hη hR hE hT
  have hRic : ∀ (y : M) (u w : TangentSpace I y),
      g.leviCivitaConnection.ricciTensor y u w = (R₀ / 2) * g y u w + R₀ * v y u * v y w := by
    intro y u w
    have he := (satisfiesEinsteinEq_iff g κ T).mp hE y u w
    rw [hR y, hTeq y u w] at he
    have he' : g.leviCivitaConnection.ricciTensor y u w =
        (R₀ / 2) * g y u w + (κ * σ y) * v y u * v y w := by linarith
    rw [he', hκσ y]
  let V : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (v y)
  have hV_sm : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (V y)) :=
    g.contMDiff_sharp le_rfl hv_sm
  have hvV : ∀ y : M, v y (V y) = -1 := fun y ↦ by
    have h := g.apply_sharp_apply y (v y) (V y)
    rw [hv_unit y] at h
    exact h.symm
  have hRic_VV : (fun y ↦ g.leviCivitaConnection.ricciTensor y (V y) (V y)) =
      fun _ ↦ R₀ / 2 := by
    funext y
    rw [hRic y (V y) (V y), hv_unit y, hvV y]
    ring
  have hR_zero : ∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 0 := by
    intro x
    have hVx : MDiffAt (T% V) x := (hV_sm x).mdifferentiableAt (by simp)
    have hderiv1 := g.leviCivitaConnection.derivRicciTensor_apply hVx hVx (V x)
    have hortho : g x (V x) (g.leviCivitaConnection V x (V x)) = 0 :=
      g.apply_leviCivitaConnection_self_eq_zero_of_const_norm hVx hv_unit (V x)
    have hv_ortho : v x (g.leviCivitaConnection V x (V x)) = 0 := by
      have h := g.apply_sharp_apply x (v x) (g.leviCivitaConnection V x (V x))
      rw [hortho] at h
      exact h.symm
    have hg_ortho : g x (g.leviCivitaConnection V x (V x)) (V x) = 0 := by
      rw [g.apply_comm]
      exact hortho
    have hRic_left :
        g.leviCivitaConnection.ricciTensor x (g.leviCivitaConnection V x (V x)) (V x) = 0 := by
      rw [hRic x (g.leviCivitaConnection V x (V x)) (V x), hg_ortho, hv_ortho]
      ring
    have hRic_right :
        g.leviCivitaConnection.ricciTensor x (V x) (g.leviCivitaConnection V x (V x)) = 0 := by
      rw [hRic x (V x) (g.leviCivitaConnection V x (V x)), hortho, hv_ortho]
      ring
    rw [hRic_VV, mvfderiv_const, _root_.zero_apply, hRic_left, hRic_right] at hderiv1
    have hderiv2 := derivRicciTensor_of_isChakiPseudosymmetric hη x (V x) (V x) (V x)
    have hRm0 :
        g.riemannTensor g.leviCivitaConnection x (V x) (V x) (V x) (V x) = 0 := by
      have ha := g.riemannTensor_antisymm_first g.leviCivitaConnection x (V x) (V x) (V x) (V x)
      linarith
    change g.leviCivitaConnection.derivRicciTensor x (V x) (V x) (V x) =
      2 * v x (V x) * g.leviCivitaConnection.ricciTensor x (V x) (V x) +
        v x (V x) * g.leviCivitaConnection.ricciTensor x (V x) (V x) +
        v x (V x) * g.leviCivitaConnection.ricciTensor x (V x) (V x) +
        g.riemannTensor g.leviCivitaConnection x (V x) (V x) (V x) (V x) +
        g.riemannTensor g.leviCivitaConnection x (V x) (V x) (V x) (V x) at hderiv2
    have hR₀ : R₀ = 0 := by
      rw [hderiv1, hvV x, congrFun hRic_VV x, hRm0] at hderiv2
      linarith
    rw [hR x, hR₀]
  have hσ_zero : ∀ x : M, σ x = 0 := by
    intro x
    have hx := hκσ x
    have hsc := hR_zero x
    rw [hR x] at hsc
    rw [hsc] at hx
    exact (mul_eq_zero.mp hx).resolve_left hκ
  have hT_zero : ∀ x : M, T x = 0 := by
    intro x
    ext u w
    rw [hTeq x u w, hσ_zero x]
    simp
  exact ⟨hR_zero, hσ_zero, hT_zero⟩

/-- Every Chaki pseudosymmetric dust fluid manifold of constant scalar curvature satisfying
Einstein's field equations without cosmological constant (`κ ≠ 0`) is vacuum (`R = 0`, `σ = 0`,
and `T = 0`), in all dimensions and for an arbitrary Chaki `1`-form `η` (not assumed equal to
the dust velocity `u`). -/
theorem dustFluid_isVacuum_of_isChakiPseudosymmetric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {σ : M → ℝ} {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {κ R₀ : ℝ}
    (hps : IsChakiPseudosymmetric g)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hE : SatisfiesEinsteinEq g κ T) (hκ : κ ≠ 0)
    (hT : IsDustFluidStressEnergy g T σ u) :
    (∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 0) ∧
      (∀ x : M, σ x = 0) ∧ (∀ x : M, T x = 0) := by
  obtain ⟨η, hηcov⟩ := (isChakiPseudosymmetric_iff g).mp hps
  obtain ⟨_, ⟨x₀, hx₀⟩, hη⟩ := (isChakiPseudosymmetricCovector_iff g η).mp hηcov
  obtain ⟨hu_sm, hu_unit, hTeq⟩ := (isDustFluidStressEnergy_iff g T σ u).mp hT
  have hcon (y : M) : κ * σ y = ((Module.finrank ℝ E : ℝ) - 2) / 2 * R₀ := by
    have hc := dustFluid_contracted_einstein_eq hE hT y
    rw [hR y] at hc
    linarith
  have hRic (y : M) (w z : TangentSpace I y) :
      g.leviCivitaConnection.ricciTensor y w z =
        (R₀ / 2) * g y w z + (((Module.finrank ℝ E : ℝ) - 2) / 2 * R₀) * u y w * u y z := by
    have he := (satisfiesEinsteinEq_iff g κ T).mp hE y w z
    rw [hR y, hTeq y w z] at he
    have hc := hcon y
    calc g.leviCivitaConnection.ricciTensor y w z
        = (R₀ / 2) * g y w z + (κ * σ y) * u y w * u y z := by linarith
      _ = (R₀ / 2) * g y w z + (((Module.finrank ℝ E : ℝ) - 2) / 2 * R₀) * u y w * u y z := by
        rw [hc]
  let U : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (u y)
  have huU (y : M) : u y (U y) = -1 := by
    have h := g.apply_sharp_apply y (u y) (U y)
    rw [hu_unit y] at h
    exact h.symm
  have hguU (y : M) (w : TangentSpace I y) : g y w (U y) = u y w := by
    rw [g.apply_comm]
    exact g.apply_sharp_apply y (u y) w
  have hu_eta : u x₀ (g.sharp x₀ (η x₀)) = η x₀ (U x₀) := by
    rw [← hguU x₀ (g.sharp x₀ (η x₀)), g.apply_sharp_apply]
    rfl
  have hsharp (w : TangentSpace I x₀) :
      g.leviCivitaConnection.ricciTensor x₀ w (g.sharp x₀ (η x₀)) = -(R₀ / 2) * η x₀ w := by
    have h1 := ricciTensor_sharp_eq_of_isChakiPseudosymmetric_const_scalarCurvature hη hR x₀ w
    rwa [hR x₀] at h1
  have hlin (w : TangentSpace I x₀) :
      R₀ * η x₀ w + (((Module.finrank ℝ E : ℝ) - 2) / 2 * R₀) * η x₀ (U x₀) * u x₀ w = 0 := by
    have h1 := hsharp w
    have h2 := hRic x₀ w (g.sharp x₀ (η x₀))
    rw [g.apply_comm x₀ w, g.apply_sharp_apply, hu_eta] at h2
    have h3 : ((η x₀).toLinearMap w) = η x₀ w := rfl
    rw [h3] at h2
    linarith
  have hRηU : R₀ * η x₀ (U x₀) = 0 := by
    by_cases hn : Module.finrank ℝ E = 4
    · have hU_sm : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (U y)) :=
        g.contMDiff_sharp le_rfl hu_sm
      have hUx₀ : MDiffAt (T% U) x₀ := (hU_sm x₀).mdifferentiableAt (by simp)
      have hderiv1 := g.leviCivitaConnection.derivRicciTensor_apply hUx₀ hUx₀ (U x₀)
      have hRic_UU : (fun y ↦ g.leviCivitaConnection.ricciTensor y (U y) (U y)) =
          fun _ ↦ R₀ / 2 := by
        funext y
        rw [hRic y (U y) (U y), hu_unit y, huU y, hn]
        ring
      have hortho : g x₀ (U x₀) (g.leviCivitaConnection U x₀ (U x₀)) = 0 :=
        g.apply_leviCivitaConnection_self_eq_zero_of_const_norm hUx₀ hu_unit (U x₀)
      have hRic_U (w : TangentSpace I x₀) :
          g.leviCivitaConnection.ricciTensor x₀ w (U x₀) = -(R₀ / 2) * g x₀ w (U x₀) := by
        rw [hRic x₀ w (U x₀), huU x₀, hguU x₀ w, hn]
        ring
      have hRic_left :
          g.leviCivitaConnection.ricciTensor x₀
            (g.leviCivitaConnection U x₀ (U x₀)) (U x₀) = 0 := by
        rw [hRic_U, g.apply_comm, hortho, mul_zero]
      have hRic_right :
          g.leviCivitaConnection.ricciTensor x₀ (U x₀)
            (g.leviCivitaConnection U x₀ (U x₀)) = 0 := by
        rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm, hRic_left]
      rw [hRic_UU, mvfderiv_const, _root_.zero_apply, hRic_left, hRic_right] at hderiv1
      have hderiv2 := derivRicciTensor_of_isChakiPseudosymmetric hη x₀ (U x₀) (U x₀) (U x₀)
      have hRm1 :
          g.riemannTensor g.leviCivitaConnection x₀ (U x₀) (U x₀) (U x₀)
            (g.sharp x₀ (η x₀)) = 0 := by
        have ha := g.riemannTensor_antisymm_first g.leviCivitaConnection x₀
          (U x₀) (U x₀) (U x₀) (g.sharp x₀ (η x₀))
        linarith
      have hRm2 :
          g.riemannTensor g.leviCivitaConnection x₀ (g.sharp x₀ (η x₀))
            (U x₀) (U x₀) (U x₀) = 0 := by
        have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
        have ha := hmc.riemannTensor_antisymm_last
          x₀ (g.sharp x₀ (η x₀)) (U x₀) (U x₀) (U x₀)
        linarith
      have hUval : g.leviCivitaConnection.ricciTensor x₀ (U x₀) (U x₀) = R₀ / 2 :=
        congrFun hRic_UU x₀
      rw [hderiv1, hUval, hRm1, hRm2] at hderiv2
      linarith
    · have hU := hlin (U x₀)
      rw [huU x₀] at hU
      have hmul : ((4 - (Module.finrank ℝ E : ℝ)) / 2) * (R₀ * η x₀ (U x₀)) = 0 := by linarith
      have hne : (4 - (Module.finrank ℝ E : ℝ)) / 2 ≠ 0 := by
        have hn' : (Module.finrank ℝ E : ℝ) ≠ 4 := by exact_mod_cast hn
        intro h0
        apply hn'
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
  have hR_zero_pt (w : TangentSpace I x₀) : R₀ * η x₀ w = 0 := by
    have hw := hlin w
    have heq : (((Module.finrank ℝ E : ℝ) - 2) / 2 * R₀) * η x₀ (U x₀) * u x₀ w =
        (((Module.finrank ℝ E : ℝ) - 2) / 2 * u x₀ w) * (R₀ * η x₀ (U x₀)) := by ring
    rw [heq, hRηU, mul_zero] at hw
    linarith
  have hw_nz : ∃ w : TangentSpace I x₀, η x₀ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₀ (ContinuousLinearMap.ext h)
  obtain ⟨w₀, hw₀⟩ := hw_nz
  have hR₀ : R₀ = 0 := (mul_eq_zero.mp (hR_zero_pt w₀)).resolve_right hw₀
  have hR_zero : ∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 0 := fun x ↦ by
    rw [hR x, hR₀]
  have hσ_zero : ∀ x : M, σ x = 0 := fun x ↦ by
    have hx := hcon x
    rw [hR₀, mul_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left hκ
  have hT_zero : ∀ x : M, T x = 0 := fun x ↦ by
    ext a b
    rw [hTeq x a b, hσ_zero x]
    simp
  exact ⟨hR_zero, hσ_zero, hT_zero⟩

end ViscousAndDust

section NonVacuity

/-- Joint non-vacuity witness for the viscous and dust fluid theorems on four-dimensional
Minkowski space `(EuclideanSpace ℝ (Fin 4), minkowskiMetric4)`. -/
theorem viscous_dust_nonvacuous_witness :
    ∃ (τ : TimeOrientation minkowskiMetric4)
      (v : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ),
      IsLorentzianMetric 3 minkowskiMetric4 ∧
      IsChakiPseudosymmetricFor minkowskiMetric4 v ∧
      IsChakiPseudosymmetricCovector minkowskiMetric4 v ∧
      SatisfiesEinsteinEq minkowskiMetric4 1 0 ∧
      IsViscousFluidStressEnergy minkowskiMetric4 0 0 0 v 0 ∧
      IsDustFluidStressEnergy minkowskiMetric4 0 0 v ∧
      (∀ y, minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection y = 0) ∧
      (∀ x, v x (τ x) = -1) := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let I4 : ModelWithCorners ℝ E4 E4 := 𝓘(ℝ, E4)
  let e0 : E4 := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have he0_coord (i : Fin 4) : e0 i = if i = 0 then 1 else 0 := by
    simp [e0, EuclideanSpace.basisFun_apply]
  have he0_norm (x : E4) : minkowskiMetric4 x e0 e0 = -1 := by
    change minkowskiBilin4CLM e0 e0 = -1
    rw [minkowskiBilin4CLM_apply]
    simp only [he0_coord]
    norm_num
  let τ : TimeOrientation minkowskiMetric4 :=
    { timeField := ⟨fun _ ↦ e0, (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const⟩
      timelike := fun x ↦ by
        change minkowskiMetric4 x e0 e0 < 0
        rw [he0_norm x]
        norm_num }
  let v : (x : E4) → TangentSpace I4 x →L[ℝ] ℝ :=
    fun _ ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
  have hv_eq (x : E4) : v x = minkowskiMetric4 x e0 := by
    ext u
    let u' : E4 := u
    change -(u' 0) = minkowskiBilin4CLM e0 u'
    rw [minkowskiBilin4CLM_apply]
    simp [he0_coord]
  have hv_sm : ContMDiff I4 (I4.prod 𝓘(ℝ, E4 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] ℝ)
        (E := fun y : E4 ↦ TangentSpace I4 y →L[ℝ] ℝ) x (v x)) := by
    have hmk : ContMDiff I4 (I4.prod 𝓘(ℝ, E4 →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] ℝ)
          (E := fun y : E4 ↦ TangentSpace I4 y →L[ℝ] ℝ) x (minkowskiMetric4 x (τ x))) :=
      fun x ↦ (minkowskiMetric4.contMDiff x).clm_bundle_apply (τ.contMDiff x)
    exact hmk.congr fun x ↦ by rw [hv_eq x]; rfl
  have hv_sharp (x : E4) : minkowskiMetric4.sharp x (v x) = e0 := by
    symm
    refine (minkowskiMetric4.eq_sharp_iff x e0 (v x)).2 fun w ↦ ?_
    rw [hv_eq x]
    rfl
  have hv_unit (x : E4) :
      minkowskiMetric4 x (minkowskiMetric4.sharp x (v x))
        (minkowskiMetric4.sharp x (v x)) = -1 := by
    rw [hv_sharp x, he0_norm x]
  have hv_nz : ∃ x : E4, v x ≠ 0 := by
    refine ⟨(0 : E4), fun h0 ↦ ?_⟩
    have h := congrArg (fun L : TangentSpace I4 (0 : E4) →L[ℝ] ℝ ↦ L e0) h0
    have h1 : v (0 : E4) e0 = -1 := by
      rw [hv_eq 0, he0_norm 0]
    change v (0 : E4) e0 = (0 : ℝ) at h
    linarith
  have hcurv (x : E4) : minkowskiMetric4.leviCivitaConnection.curvatureTensor x = 0 := by
    rw [minkowskiMetric4_def]
    exact curvatureTensor_constNondegenerateMetric _ _ _ x
  have hric (x : E4) : minkowskiMetric4.leviCivitaConnection.ricciTensor x = 0 := by
    rw [minkowskiMetric4_def]
    exact ricciTensor_constNondegenerateMetric _ _ _ x
  have hsc (x : E4) :
      minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0 := by
    rw [minkowskiMetric4_def]
    exact scalarCurvature_constNondegenerateMetric _ _ _ x
  have hps : IsChakiPseudosymmetricFor minkowskiMetric4 v := by
    refine (isChakiPseudosymmetricFor_iff minkowskiMetric4 v).2 fun x l h i j k ↦ ?_
    have hdc : minkowskiMetric4.leviCivitaConnection.derivCurvatureTensor
        minkowskiMetric4.leviCivitaConnection x = 0 :=
      derivCurvatureTensor_eq_zero_of_curvatureTensor_eq_zero _ _ hcurv x
    simp [ContMDiffNondegenerateMetric.riemannTensor_apply, hdc, hcurv]
  refine ⟨τ, v, isLorentzianMetric_minkowskiMetric4, hps, ?_, ?_, ?_, ?_, hsc, fun x ↦ ?_⟩
  · exact (isChakiPseudosymmetricCovector_iff minkowskiMetric4 v).2 ⟨hv_sm, hv_nz, hps⟩
  · refine (satisfiesEinsteinEq_iff minkowskiMetric4 1 0).2 fun x u w ↦ ?_
    simp [hric x, hsc x]
  · refine (isViscousFluidStressEnergy_iff minkowskiMetric4 0 0 0 v 0).2
      ⟨hv_sm, hv_unit, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ ?_, fun x u w ↦ ?_⟩
    · change (minkowskiMetric4 x).toBilinForm.metricTrace (minkowskiMetric4.nondegenerate x) 0 = 0
      exact LinearMap.BilinForm.metricTrace_zero _ _
    · simp
  · refine (isDustFluidStressEnergy_iff minkowskiMetric4 0 0 v).2
      ⟨hv_sm, hv_unit, fun x u w ↦ ?_⟩
    simp
  · rw [hv_eq x]
    exact he0_norm x

end NonVacuity

end Papers.arxiv_2105_03597
