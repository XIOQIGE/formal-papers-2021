/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Pigazzini, Cenap Ozel, Patrick
   Linker, Saeid Jafari, "On PNDP-manifold", arXiv:2102.09240, https://arxiv.org/abs/2102.09240,
   DOI: https://doi.org/10.33786/pjaa.2021.v08i01(i).011. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09240.ProductSplitting
public import Papers.arxiv_2102_09240.VirtualDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar

/-!
# PNDP-Manifolds, Characterization Theorem, and Classification

Formalization of `Definition 4`, `Theorem` (`(1***)`, `(1**)`, `(1*)`), and the proof via `(1****)`
from Section 1.1, together with the `Type I` / `Type II` classification (`Section 2`) and the
desuspension projections `π_{(n-d)}` (`Section 3`) of `arXiv:2102.09240` (*On PNDP-manifold*).

## Main declarations

* `Papers.arxiv_2102_09240.IsPNDPManifold`, `Papers.arxiv_2102_09240.IsSymmetricPNDPManifold`:
  predicates defining a PNDP-manifold `(B' × B̃) ×_f (ℝ^d + E)` and its symmetric case
  (`Definition 4`).
* `Papers.arxiv_2102_09240.IsPNDPSystem`, `Papers.arxiv_2102_09240.IsPNDPScalarSystem`,
  `Papers.arxiv_2102_09240.IsPNDPScalarPositiveDimSystem`: systems `(1***)`, `(1**)`, and `(1*)`.
* `Papers.arxiv_2102_09240.isPNDPManifold_iff_system`,
  `Papers.arxiv_2102_09240.ricciTensor_base_eq_of_isPNDPSystem`,
  `Papers.arxiv_2102_09240.isPNDPSystem_of_splitWarpedRicci_and_einstein`: characterization
  equivalence `Ric̄ = lam ḡ ↔ (1***)`, base Ricci decomposition, and derivation from `(1****)`.
* `Papers.arxiv_2102_09240.scalarCurvature_total_eq_of_isPNDPManifold`,
  `Papers.arxiv_2102_09240.scalarCurvature_eq_of_isPNDPScalarSystem`: total scalar curvature
  `R̄ = dim(M) * lam`.
* `Papers.arxiv_2102_09240.PNDPRegime`, `Papers.arxiv_2102_09240.classifyPNDP`,
  `Papers.arxiv_2102_09240.pndpTypeIProjection`, `Papers.arxiv_2102_09240.pndpTypeIIProjection`,
  `Papers.arxiv_2102_09240.pndpDesuspensionProjection`: regime classification and desuspension
  projections (`Sections 2` and `3`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace Papers.arxiv_2102_09240

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  (M₁ : Type*) [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  (F : DerivedFlatFiber)

section PNDPDefinition

variable
  [instTotRiem : RiemannianBundle (fun r : (M₁ × M₂) × F.Carrier ↦
    TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r)]
  [instTotCont : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
    ((E₁ × E₂) × F.Carrier)
    (fun r : (M₁ × M₂) × F.Carrier ↦
      TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r)]

/-- `Definition 4` (`arXiv:2102.09240`, Section 1.1): `(B' × B̃) ×_f (ℝ^d + E)` with smooth
positive factor functions `f₁ : B' → ℝ_{>0}`, `f₂ : B̃ → ℝ_{>0}`, Einstein factor `B̃` with
constant `lam`, and derived flat fiber `F = ℝ^d + E` is a **PNDP-manifold** with constant `lam`
if the warped product metric `g_B + f² g_F` is Einstein with constant `lam`. -/
def IsPNDPManifold (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) : Prop :=
  ContMDiff I₁ 𝓘(ℝ) ∞ f₁ ∧ ContMDiff I₂ 𝓘(ℝ) ∞ f₂ ∧
  (∀ x : M₁, 0 < f₁ x) ∧ (∀ y : M₂, 0 < f₂ y) ∧
  IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
    (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) ∧
  IsEinsteinWithConst I₂ M₂ lam ∧
  IsEinsteinWithConst ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) lam

/-- Unfolding of `IsPNDPManifold`. -/
theorem isPNDPManifold_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) :
    IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔
      ContMDiff I₁ 𝓘(ℝ) ∞ f₁ ∧ ContMDiff I₂ 𝓘(ℝ) ∞ f₂ ∧
      (∀ x : M₁, 0 < f₁ x) ∧ (∀ y : M₂, 0 < f₂ y) ∧
      IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
        (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) ∧
      IsEinsteinWithConst I₂ M₂ lam ∧
      IsEinsteinWithConst ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) lam := by
  rw [IsPNDPManifold]

/-- Symmetric PNDP-manifold (`Definition 4`): a PNDP-manifold whose derived flat fiber `ℝ^d + E`
has obstruction bundle rank `2d` (`virtualDim = -d`). -/
def IsSymmetricPNDPManifold (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) : Prop :=
  F.obstructionRank = 2 * F.baseDim ∧ IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam

/-- Unfolding of `IsSymmetricPNDPManifold`. -/
theorem isSymmetricPNDPManifold_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) :
    IsSymmetricPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔
      F.obstructionRank = 2 * F.baseDim ∧ IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam := by
  rw [IsSymmetricPNDPManifold]

/-- Positivity of the additive warping function `f(x, y) = f₁(x) + f₂(y)` of a PNDP-manifold. -/
theorem IsPNDPManifold.warping_pos {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (h : IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam) (p : M₁ × M₂) :
    0 < f₁ p.1 + f₂ p.2 := by
  rw [isPNDPManifold_iff] at h
  exact add_pos (h.2.2.1 p.1) (h.2.2.2.1 p.2)

include instTotCont in
/-- Total scalar curvature of a PNDP-manifold: since the total warped product is Einstein with
constant `lam`, its scalar curvature equals `dim((B' × B̃) × F) * lam`. -/
theorem scalarCurvature_total_eq_of_isPNDPManifold
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (h : IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam) (r : (M₁ × M₂) × F.Carrier) :
    (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _).scalarCurvature r =
      (Module.finrank ℝ ((E₁ × E₂) × F.Carrier) : ℝ) * lam := by
  rw [isPNDPManifold_iff] at h
  exact h.2.2.2.2.2.2.scalarCurvature_eq r

end PNDPDefinition

section PNDPSystems

open scoped TauCeti

variable [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]

/-- System `(1***)` (`Theorem`, lines 289–293 of `arXiv:2102.09240`): the five PDE/curvature
equations characterizing when `(B' × B̃) ×_f F` is a PNDP-manifold with constant `lam`. -/
def IsPNDPSystem (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) : Prop :=
  (∀ (p : M₁ × M₂) (u₁ v₁ : TangentSpace I₁ p.1),
    (leviCivitaConnection I₁ M₁).ricciTensor p.1 u₁ v₁ -
      (F.baseDim : ℝ) / (f₁ p.1 + f₂ p.2) * hessian I₁ f₁ p.1 u₁ v₁ = lam * inner ℝ u₁ v₁) ∧
  (∀ (y : M₂) (u₂ v₂ : TangentSpace I₂ y), hessian I₂ f₂ y u₂ v₂ = 0) ∧
  IsEinsteinWithConst I₂ M₂ lam ∧ IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
  (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
    ((F.baseDim : ℝ) - 1) *
      ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
    lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0)

/-- Unfolding of `IsPNDPSystem`. -/
@[simp, grind =]
theorem isPNDPSystem_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) :
    IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔
      (∀ (p : M₁ × M₂) (u₁ v₁ : TangentSpace I₁ p.1),
        (leviCivitaConnection I₁ M₁).ricciTensor p.1 u₁ v₁ -
          (F.baseDim : ℝ) / (f₁ p.1 + f₂ p.2) * hessian I₁ f₁ p.1 u₁ v₁ = lam * inner ℝ u₁ v₁) ∧
      (∀ (y : M₂) (u₂ v₂ : TangentSpace I₂ y), hessian I₂ f₂ y u₂ v₂ = 0) ∧
      IsEinsteinWithConst I₂ M₂ lam ∧ IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
      (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
        ((F.baseDim : ℝ) - 1) *
          ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
        lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0) := by
  rw [IsPNDPSystem]

/-- System `(1**)` (`Theorem`, lines 303–305 of `arXiv:2102.09240`): the scalar curvature trace
equations for a PNDP-manifold with base dimensions `n' = dim B'` and `ñ = dim B̃`. -/
def IsPNDPScalarSystem (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) : Prop :=
  (∀ p : M₁ × M₂,
    (leviCivitaConnection I₁ M₁).scalarCurvature p.1 * (f₁ p.1 + f₂ p.2) -
      laplaceBeltrami I₁ f₁ p.1 * (F.baseDim : ℝ) =
      (Module.finrank ℝ E₁ : ℝ) * (f₁ p.1 + f₂ p.2) * lam) ∧
  (∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0) ∧
  (∀ y : M₂, (leviCivitaConnection I₂ M₂).scalarCurvature y = lam * (Module.finrank ℝ E₂ : ℝ)) ∧
  IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
  (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
    ((F.baseDim : ℝ) - 1) *
      ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
    lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0)

/-- Unfolding of `IsPNDPScalarSystem`. -/
@[simp, grind =]
theorem isPNDPScalarSystem_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) :
    IsPNDPScalarSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔
      (∀ p : M₁ × M₂,
        (leviCivitaConnection I₁ M₁).scalarCurvature p.1 * (f₁ p.1 + f₂ p.2) -
          laplaceBeltrami I₁ f₁ p.1 * (F.baseDim : ℝ) =
          (Module.finrank ℝ E₁ : ℝ) * (f₁ p.1 + f₂ p.2) * lam) ∧
      (∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0) ∧
      (∀ y : M₂,
        (leviCivitaConnection I₂ M₂).scalarCurvature y = lam * (Module.finrank ℝ E₂ : ℝ)) ∧
      IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
      (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
        ((F.baseDim : ℝ) - 1) *
          ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
        lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0) := by
  rw [IsPNDPScalarSystem]

/-- System `(1*)` (`Theorem`, lines 312–314 of `arXiv:2102.09240`): specialization of `(1**)`
when `n - d > 0` and `d = n'` (`F.baseDim = Module.finrank ℝ E₁`). -/
def IsPNDPScalarPositiveDimSystem (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) : Prop :=
  (∀ p : M₁ × M₂,
    (leviCivitaConnection I₁ M₁).scalarCurvature p.1 * (f₁ p.1 + f₂ p.2) -
      laplaceBeltrami I₁ f₁ p.1 * (Module.finrank ℝ E₁ : ℝ) =
      (Module.finrank ℝ E₁ : ℝ) * (f₁ p.1 + f₂ p.2) * lam) ∧
  (∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0) ∧
  (∀ y : M₂, (leviCivitaConnection I₂ M₂).scalarCurvature y = lam * (Module.finrank ℝ E₂ : ℝ)) ∧
  IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
  (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
    ((Module.finrank ℝ E₁ : ℝ) - 1) *
      ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
    lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0)

/-- Unfolding of `IsPNDPScalarPositiveDimSystem`. -/
@[simp, grind =]
theorem isPNDPScalarPositiveDimSystem_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) (lam : ℝ) :
    IsPNDPScalarPositiveDimSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔
      (∀ p : M₁ × M₂,
        (leviCivitaConnection I₁ M₁).scalarCurvature p.1 * (f₁ p.1 + f₂ p.2) -
          laplaceBeltrami I₁ f₁ p.1 * (Module.finrank ℝ E₁ : ℝ) =
          (Module.finrank ℝ E₁ : ℝ) * (f₁ p.1 + f₂ p.2) * lam) ∧
      (∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0) ∧
      (∀ y : M₂,
        (leviCivitaConnection I₂ M₂).scalarCurvature y = lam * (Module.finrank ℝ E₂ : ℝ)) ∧
      IsEinsteinWithConst 𝓘(ℝ, F.Carrier) F.Carrier 0 ∧
      (∀ p : M₁ × M₂, (f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
        ((Module.finrank ℝ E₁ : ℝ) - 1) *
          ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 +
        lam * (f₁ p.1 + f₂ p.2) ^ 2 = 0) := by
  rw [IsPNDPScalarPositiveDimSystem]

variable {I₁ I₂ M₁ M₂ F}

/-- The underlying Euclidean fiber `F.Carrier` satisfies `IsEinsteinWithConst _ _ 0`. -/
theorem DerivedFlatFiber.isEinsteinWithConst_zero (G : DerivedFlatFiber) :
    IsEinsteinWithConst 𝓘(ℝ, G.Carrier) G.Carrier 0 := by
  rw [isEinsteinWithConst_iff]
  intro x u v
  rw [G.ricciTensor_eq_zero x]
  simp

omit [T2Space M₁] in
private lemma hessian_add_const {f : M₁ → ℝ} (hf : MDifferentiable I₁ 𝓘(ℝ) f) (c : ℝ)
    (x : M₁) (u v : TangentSpace I₁ x) :
    hessian I₁ (fun z ↦ f z + c) x u v = hessian I₁ f x u v := by
  have hfn : (fun z ↦ f z + c) = f + fun _ ↦ c := rfl
  rw [hessian_def, hessian_def, hfn, mgradient_add hf mdifferentiable_const, mgradient_const,
    add_zero]

/-- Product-base Ricci decomposition (`arXiv:2102.09240`, line 295): under `IsPNDPSystem`, the
Ricci tensor of `B' × B̃` satisfies `Ric = lam (g' + g̃) + (d / f) τ₁* ∇₁² f₁`. -/
theorem ricciTensor_base_eq_of_isPNDPSystem
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hsys : IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam)
    (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p) :
    (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).ricciTensor p u v =
      lam * inner ℝ u v +
        (F.baseDim : ℝ) / (f₁ p.1 + f₂ p.2) *
          hessian I₁ f₁ p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 := by
  rw [isPNDPSystem_iff] at hsys
  rcases hsys with ⟨h1, _, hein₂, _, _⟩
  rw [ricciTensor_leviCivitaConnection_prod (I := I₁) (J := I₂),
    inner_tangentSpace_prod (I := I₁) (J := I₂)]
  have ha := h1 p (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
  have hb := hein₂.ricciTensor_apply p.2 (tangentSpaceProdEquiv p u).2
    (tangentSpaceProdEquiv p v).2
  linear_combination ha + hb

/-- Scalar curvature system `(1**)` (`Theorem`, lines 303–305) implied by `IsPNDPSystem`. -/
theorem isPNDPScalarSystem_of_isPNDPSystem
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁)
    (hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2)
    (hsys : IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam) :
    IsPNDPScalarSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam := by
  rw [isPNDPSystem_iff] at hsys
  rw [isPNDPScalarSystem_iff]
  rcases hsys with ⟨h1, hhess₂, hein₂, hflat, h5⟩
  refine ⟨?_, ?_, ?_, hflat, h5⟩
  · intro p
    have hc := scalarCurvature_eq_of_first_eq (I := I₁) (F := F.Carrier)
      (f := fun x ↦ f₁ x + f₂ p.2) (lam := lam) ?_ p.1 (hf_pos p).ne'
    · rw [finrank_euclideanSpace_fin] at hc
      have hlap_const : laplaceBeltrami I₁ (fun z ↦ f₁ z + f₂ p.2) p.1 =
          laplaceBeltrami I₁ f₁ p.1 := by
        let b := stdOrthonormalBasis ℝ (TangentSpace I₁ p.1)
        rw [laplaceBeltrami_eq_sum_hessian I₁ _ p.1 b, laplaceBeltrami_eq_sum_hessian I₁ f₁ p.1 b]
        simp only [hessian_add_const hf₁]
      rw [hlap_const] at hc
      have hne : f₁ p.1 + f₂ p.2 ≠ 0 := (hf_pos p).ne'
      have hcalc : ((leviCivitaConnection I₁ M₁).scalarCurvature p.1 * (f₁ p.1 + f₂ p.2) -
          laplaceBeltrami I₁ f₁ p.1 * (F.baseDim : ℝ)) * (f₁ p.1 + f₂ p.2) =
          ((Module.finrank ℝ E₁ : ℝ) * (f₁ p.1 + f₂ p.2) * lam) * (f₁ p.1 + f₂ p.2) := by
        linear_combination hc
      exact mul_right_cancel₀ hne hcalc
    · intro x u v
      rw [finrank_euclideanSpace_fin, hessian_add_const hf₁]
      exact h1 (x, p.2) u v
  · intro y
    let b := stdOrthonormalBasis ℝ (TangentSpace I₂ y)
    rw [laplaceBeltrami_eq_sum_hessian I₂ f₂ y b]
    simp only [hhess₂, Finset.sum_const_zero]
  · intro y
    rw [hein₂.scalarCurvature_eq y, mul_comm]

/-- Positive-virtual-dimension scalar curvature system `(1*)` (`Theorem`, lines 312–314)
implied by `IsPNDPSystem` when `d = n'` (`F.baseDim = Module.finrank ℝ E₁`). -/
theorem isPNDPScalarPositiveDimSystem_of_isPNDPSystem
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁)
    (hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2)
    (hd_eq : F.baseDim = Module.finrank ℝ E₁)
    (hsys : IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam) :
    IsPNDPScalarPositiveDimSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam := by
  have hs := isPNDPScalarSystem_of_isPNDPSystem hf₁ hf_pos hsys
  rw [isPNDPScalarSystem_iff] at hs
  rw [isPNDPScalarPositiveDimSystem_iff]
  rcases hs with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, h2, h3, h4, ?_⟩ <;> intro p
  · simpa only [hd_eq] using h1 p
  · simpa only [hd_eq] using h5 p

end PNDPSystems

section MainEquivalence

variable
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [instTotRiem : RiemannianBundle (fun r : (M₁ × M₂) × F.Carrier ↦
    TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r)]
  [instTotCont : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
    ((E₁ × E₂) × F.Carrier)
    (fun r : (M₁ × M₂) × F.Carrier ↦
      TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r)]

include instTotRiem instTotCont

/-- Proof of the `Theorem` (`main.tex`, line 318) via system `(1****)`: if the split warped-product
Ricci equations `IsSplitWarpedRicciSystem` hold on `(B' × B̃) ×_f F`, `B̃` and the total warped
product are Einstein with constant `lam`, and `d = F.baseDim > 0`, then `IsPNDPSystem` (`(1***)`)
holds. -/
theorem isPNDPSystem_of_splitWarpedRicci_and_einstein
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (hsplit : IsSplitWarpedRicciSystem I₁ I₂ 𝓘(ℝ, F.Carrier) M₁ M₂ F.Carrier f₁ f₂)
    (hein₂ : IsEinsteinWithConst I₂ M₂ lam)
    (hein_tot : IsEinsteinWithConst ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier))
      ((M₁ × M₂) × F.Carrier) lam)
    (hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2))
    (hd : 0 < F.baseDim) [Nonempty M₁] :
    IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam := by
  rw [isPNDPSystem_iff]
  rw [isSplitWarpedRicciSystem_iff] at hsplit
  have hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) :=
    (hf₁.comp contMDiff_fst).add (hf₂.comp contMDiff_snd)
  have hfinrank : Module.finrank ℝ F.Carrier = F.baseDim := finrank_euclideanSpace_fin
  have hdim_tan : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, F.Carrier) (0 : F.Carrier)) := by
    change 0 < Module.finrank ℝ F.Carrier; rw [hfinrank]; exact hd
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F.Carrier) (0 : F.Carrier))
  let w := b ⟨0, hdim_tan⟩
  have hw_norm : inner ℝ w w = 1 := b.inner_eq_one ⟨0, hdim_tan⟩
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  have hf_ne : ∀ p : M₁ × M₂, f₁ p.1 + f₂ p.2 ≠ 0 := fun p hf0 ↦
    hw_ne (hw.eq_zero_of_warping_eq_zero (p := (p, (0 : F.Carrier))) hf0 w)
  rcases hsplit with ⟨hs1, hs2, hs3, _, _⟩
  refine ⟨?_, ?_, hein₂, F.isEinsteinWithConst_zero, ?_⟩
  · intro p u₁ v₁
    have heq := hs1 (p, (0 : F.Carrier)) u₁ v₁
    rw [hein_tot.ricciTensor_apply, hw.inner_eq] at heq
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero,
      inner_tangentSpace_prod, hfinrank] at heq
    exact heq.symm
  · intro y u₂ v₂
    obtain ⟨x₀⟩ := ‹Nonempty M₁›
    have heq1 := hs2 ((x₀, y), (0 : F.Carrier)) u₂ v₂
    have heq2 := hw.ricciTensor_horizontal hf_smooth ((x₀, y), (0 : F.Carrier))
      ((tangentSpaceProdEquiv (x₀, y)).symm (0, u₂))
      ((tangentSpaceProdEquiv (x₀, y)).symm (0, v₂))
    rw [ricciTensor_leviCivitaConnection_prod (I := I₁) (J := I₂),
      hessian_add_prod I₁ I₂ hf₁ hf₂] at heq2
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add, hfinrank,
      hessian_def, inner_zero_right] at heq2
    rw [← hessian_def] at heq2
    have hprod : (F.baseDim : ℝ) / (f₁ x₀ + f₂ y) * hessian I₂ f₂ y u₂ v₂ = 0 := by linarith
    have hd_ne : (F.baseDim : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_eq_zero.mp hprod).resolve_left (div_ne_zero hd_ne (hf_ne (x₀, y)))
  · intro p
    have heq := hs3 (p, (0 : F.Carrier)) w w
    dsimp only at heq
    rw [hein_tot.ricciTensor_apply, hw.inner_eq, F.ricciTensor_eq_zero] at heq
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add, hw_norm, mul_one,
      LinearMap.zero_apply, zero_sub, hfinrank] at heq
    have hne : f₁ p.1 + f₂ p.2 ≠ 0 := hf_ne p
    have hmul : lam * (f₁ p.1 + f₂ p.2) ^ 2 =
        -((f₁ p.1 + f₂ p.2) * laplaceBeltrami I₁ f₁ p.1 +
          ((F.baseDim : ℝ) - 1) *
            ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2) := by
      rw [heq]; field_simp
    linarith

/-- `Theorem` (`arXiv:2102.09240`, lines 284–294): for a warped product `(B' × B̃) ×_f (ℝ^d + E)`
over nonempty manifolds `B'`, `B̃` with Einstein factor `B̃`, positive smooth additive warping
components `f₁ > 0`, `f₂ > 0`, and fiber base dimension `d > 0`, `IsPNDPManifold` holds if and
only if the five-equation system `IsPNDPSystem` (`(1***)`) holds. -/
theorem isPNDPManifold_iff_system
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (hf₁_pos : ∀ x : M₁, 0 < f₁ x) (hf₂_pos : ∀ y : M₂, 0 < f₂ y)
    (hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2))
    (hd : 0 < F.baseDim) [Nonempty M₁] [Nonempty M₂] :
    IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ lam ↔ IsPNDPSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam := by
  have hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2 :=
    fun p ↦ add_pos (hf₁_pos p.1) (hf₂_pos p.2)
  have hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) :=
    (hf₁.comp contMDiff_fst).add (hf₂.comp contMDiff_snd)
  have hfinrank : Module.finrank ℝ F.Carrier = F.baseDim := finrank_euclideanSpace_fin
  have hd_ne : (F.baseDim : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : Nontrivial F.Carrier :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfinrank]; exact hd)
  constructor
  · intro h
    rw [isPNDPManifold_iff] at h
    rcases h with ⟨_, _, _, _, _, hein₂, hein_tot⟩
    obtain ⟨mu, hsys_w⟩ :=
      isEinsteinWarpedSystem_of_isEinsteinWithConst (M₁ × M₂) F.Carrier hw hf_smooth hein_tot
    rw [isEinsteinWarpedSystem_iff] at hsys_w
    have h1' : ∀ (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p),
        (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).ricciTensor p u v -
          (F.baseDim : ℝ) / (f₁ p.1 + f₂ p.2) *
            hessian (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p u v =
          lam * inner ℝ u v := by
      simpa only [hfinrank] using hsys_w.1
    obtain ⟨x₀⟩ := ‹Nonempty M₁›
    have hhess₂ : ∀ (y : M₂) (u₂ v₂ : TangentSpace I₂ y), hessian I₂ f₂ y u₂ v₂ = 0 :=
      fun y u₂ v₂ ↦ hessian_snd_eq_zero_of_first_eq_and_einstein I₁ I₂ hf₁ hf₂ hd_ne hein₂
        h1' x₀ y (hf_pos (x₀, y)).ne' u₂ v₂
    have hsplit := isSplitWarpedRicciSystem_of_warpedProd I₁ I₂ 𝓘(ℝ, F.Carrier) M₁ M₂ F.Carrier
      hf₁ hf₂ (fun p ↦ (hf_pos p).ne') hw hhess₂
    exact isPNDPSystem_of_splitWarpedRicci_and_einstein I₁ I₂ M₁ M₂ F hf₁ hf₂ hsplit hein₂
      hein_tot hw hd
  · intro hsys
    rw [isPNDPSystem_iff] at hsys
    rw [isPNDPManifold_iff]
    rcases hsys with ⟨h1_part, hhess₂, hein₂, hflat, h5_part⟩
    have hlap₂ : ∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0 := by
      intro y
      let b := stdOrthonormalBasis ℝ (TangentSpace I₂ y)
      rw [laplaceBeltrami_eq_sum_hessian I₂ f₂ y b]
      simp only [hhess₂, Finset.sum_const_zero]
    refine ⟨hf₁, hf₂, hf₁_pos, hf₂_pos, hw, hein₂,
      isEinsteinWithConst_warpedProd_of_system (M₁ × M₂) F.Carrier hw hf_smooth (mu := 0) ?_⟩
    rw [isEinsteinWarpedSystem_iff]
    refine ⟨?_, hflat, ?_⟩
    · intro p u v
      rw [ricciTensor_leviCivitaConnection_prod (I := I₁) (J := I₂),
        hessian_add_prod I₁ I₂ hf₁ hf₂, inner_tangentSpace_prod (I := I₁) (J := I₂), hfinrank]
      simp only [hhess₂, add_zero]
      have ha := h1_part p (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
      have hb := hein₂.ricciTensor_apply p.2 (tangentSpaceProdEquiv p u).2
        (tangentSpaceProdEquiv p v).2
      linear_combination ha + hb
    · intro p
      rw [hfinrank, laplaceBeltrami_add_prod I₁ I₂ hf₁ hf₂, hlap₂, add_zero]
      exact h5_part p

private lemma warpedProd_scalarCurvature_aux
    [instB : IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
      (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)]
    [instCov : ContMDiffCovariantDerivative
      (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _) ∞]
    {f : M₁ × M₂ → ℝ}
    (hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier f)
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ f) (r : (M₁ × M₂) × F.Carrier) (hf₀ : f r.1 ≠ 0) :
    (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _).scalarCurvature r =
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).scalarCurvature r.1 +
        (leviCivitaConnection 𝓘(ℝ, F.Carrier) F.Carrier).scalarCurvature r.2 / f r.1 ^ 2 -
        2 * (Module.finrank ℝ F.Carrier : ℝ) * laplaceBeltrami (I₁.prod I₂) f r.1 / f r.1 -
        (Module.finrank ℝ F.Carrier : ℝ) * (Module.finrank ℝ F.Carrier - 1) *
          ‖mgradient (I₁.prod I₂) f r.1‖ ^ 2 / f r.1 ^ 2 := by
  have : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) 1
      ((E₁ × E₂) × F.Carrier)
      (fun r : (M₁ × M₂) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instTotCont.of_le (by simp)
  exact hw.scalarCurvature hf r hf₀

/-- Total scalar curvature under the scalar system `(1**)` (`Theorem`, line 303): on a warped
product `(B' × B̃) ×_f F` satisfying `IsPNDPScalarSystem`, the total scalar curvature equals
`dim((B' × B̃) × F) * lam`. -/
theorem scalarCurvature_eq_of_isPNDPScalarSystem
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2)
    (hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2))
    (hsys : IsPNDPScalarSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam)
    (r : (M₁ × M₂) × F.Carrier) :
    (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _).scalarCurvature r =
      (Module.finrank ℝ ((E₁ × E₂) × F.Carrier) : ℝ) * lam := by
  have : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) 1
      ((E₁ × E₂) × F.Carrier)
      (fun r : (M₁ × M₂) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instTotCont.of_le (by simp)
  have : IsContMDiffRiemannianBundle (I₁.prod I₂) 1 (E₁ × E₂)
      (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p) :=
    (TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (I := I₁) (J := I₂) (n := ∞)).of_le
      (by simp)
  rw [isPNDPScalarSystem_iff] at hsys
  have hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) :=
    (hf₁.comp contMDiff_fst).add (hf₂.comp contMDiff_snd)
  have hne : f₁ r.1.1 + f₂ r.1.2 ≠ 0 := (hf_pos r.1).ne'
  have hcov : ContMDiffCovariantDerivative
      (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _) ∞ :=
    CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection
  rw [warpedProd_scalarCurvature_aux I₁ I₂ M₁ M₂ F
      (instB := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd)
      (instCov := hcov) hw hf_smooth r hne,
    scalarCurvature_leviCivitaConnection_prod (I := I₁) (J := I₂),
    laplaceBeltrami_add_prod I₁ I₂ hf₁ hf₂, F.scalarCurvature_eq_zero]
  rcases hsys with ⟨h1, h2, h3, _, h5⟩
  have hp1 := h1 r.1
  have hp5 := h5 r.1
  have hfin : Module.finrank ℝ ((E₁ × E₂) × F.Carrier) =
      Module.finrank ℝ E₁ + Module.finrank ℝ E₂ + Module.finrank ℝ F.Carrier := by
    simp [Module.finrank_prod, add_assoc]
  have hfinF : (Module.finrank ℝ F.Carrier : ℝ) = F.baseDim := by rw [finrank_euclideanSpace_fin]
  rw [h2 r.1.2, h3 r.1.2, hfin]
  push_cast
  rw [hfinF]
  field_simp
  linear_combination (f₁ r.1.1 + f₂ r.1.2) * hp1 - (F.baseDim : ℝ) * hp5

/-- Total scalar curvature under the positive-virtual-dimension scalar system `(1*)` (`Theorem`,
line 312) when `d = n'` (`F.baseDim = Module.finrank ℝ E₁`). -/
theorem scalarCurvature_eq_of_isPNDPScalarPositiveDimSystem
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {lam : ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2)
    (hd_eq : F.baseDim = Module.finrank ℝ E₁)
    (hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2))
    (hsys : IsPNDPScalarPositiveDimSystem I₁ I₂ M₁ M₂ F f₁ f₂ lam)
    (r : (M₁ × M₂) × F.Carrier) :
    (@leviCivitaConnection ((E₁ × E₂) × F.Carrier) _ _ _ _
        ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ((M₁ × M₂) × F.Carrier) _ _
        (IsManifold.of_le (m := 2) (n := ∞) (by simp))
        instTotRiem (instTotCont.of_le (by simp)) _).scalarCurvature r =
      (Module.finrank ℝ ((E₁ × E₂) × F.Carrier) : ℝ) * lam := by
  rw [isPNDPScalarPositiveDimSystem_iff] at hsys
  rcases hsys with ⟨h1, h2, h3, h4, h5⟩
  refine scalarCurvature_eq_of_isPNDPScalarSystem I₁ I₂ M₁ M₂ F hf₁ hf₂ hf_pos hw
    ⟨?_, h2, h3, h4, ?_⟩ r
  · intro p; simpa only [hd_eq] using h1 p
  · intro p; simpa only [hd_eq] using h5 p

end MainEquivalence

section ClassificationAndProjections

/-- Dimensional regimes of a symmetric PNDP-manifold (`Sections 2` and `3` of `arXiv:2102.09240`):
- `typeI_pointLike`: `n - d = 0` (`Type I`, virtual dimension `0`, projects to a point);
- `typeII_positive`: `n - d > 0` (`Type II`, virtual dimension `n - d > 0`, projects onto `B̃`);
- `negativeVirtualDim`: `n - d < 0` (virtual dimension `n - d < 0`, `(n - d)`-fold desuspension of
  a point). -/
inductive PNDPRegime
  | typeI_pointLike
  | typeII_positive
  | negativeVirtualDim
  deriving DecidableEq, Repr

/-- Classify a symmetric PNDP-manifold by base dimension `n` and fiber base dimension `d`. -/
def classifyPNDP (n d : ℕ) : PNDPRegime :=
  if n = d then .typeI_pointLike else if d < n then .typeII_positive else .negativeVirtualDim

/-- Evaluation of `classifyPNDP`. -/
@[simp]
theorem classifyPNDP_def (n d : ℕ) :
    classifyPNDP n d =
      if n = d then .typeI_pointLike else if d < n then .typeII_positive
      else .negativeVirtualDim := by
  rw [classifyPNDP]

/-- Equivalence between `classifyPNDP n d` and the sign of the virtual dimension `n - d`. -/
theorem classifyPNDP_vdim_spec (n d : ℕ) :
    match classifyPNDP n d with
    | .typeI_pointLike => (n : ℤ) - (d : ℤ) = 0
    | .typeII_positive => 0 < (n : ℤ) - (d : ℤ)
    | .negativeVirtualDim => (n : ℤ) - (d : ℤ) < 0 := by
  rw [classifyPNDP_def]
  split_ifs with h1 h2 <;> omega

/-- Section 3 (`π_{0}`): point-like projection of a `Type I` (`(n, -n)`) PNDP-manifold onto a
`0`-dimensional point (`Unit`). -/
def pndpTypeIProjection {M₁ M₂ F : Type*} :
    (M₁ × M₂) × F → Unit :=
  fun _ ↦ ()

/-- Unfolding of `pndpTypeIProjection`. -/
theorem pndpTypeIProjection_def {M₁ M₂ F : Type*} :
    (pndpTypeIProjection : (M₁ × M₂) × F → Unit) = fun _ ↦ () := by
  funext r; rw [pndpTypeIProjection]

/-- Evaluation of `pndpTypeIProjection`. -/
@[simp]
theorem pndpTypeIProjection_apply {M₁ M₂ F : Type*}
    (r : (M₁ × M₂) × F) :
    pndpTypeIProjection r = () :=
  congrFun pndpTypeIProjection_def r

/-- Section 3 (`π_{(n-d)}`, line 389): desuspension projection of a `Type II`
(`n - d > 0`, `n' = d`) PNDP-manifold `(B' × B̃) ×_f F` onto its Einstein factor `B̃`. -/
def pndpTypeIIProjection {M₁ M₂ F : Type*} :
    (M₁ × M₂) × F → M₂ :=
  fun r ↦ r.1.2

/-- Unfolding of `pndpTypeIIProjection`. -/
theorem pndpTypeIIProjection_def {M₁ M₂ F : Type*} :
    (pndpTypeIIProjection : (M₁ × M₂) × F → M₂) = fun r ↦ r.1.2 := by
  funext r; rw [pndpTypeIIProjection]

/-- Evaluation of `pndpTypeIIProjection`. -/
@[simp]
theorem pndpTypeIIProjection_apply {M₁ M₂ F : Type*}
    (r : (M₁ × M₂) × F) :
    pndpTypeIIProjection r = r.1.2 :=
  congrFun pndpTypeIIProjection_def r

/-- Surjectivity of `pndpTypeIIProjection` whenever `B'` (`M₁`) and `F` are nonempty. -/
theorem pndpTypeIIProjection_surjective {M₁ M₂ F : Type*} [Nonempty M₁] [Nonempty F] :
    Function.Surjective (pndpTypeIIProjection : (M₁ × M₂) × F → M₂) := by
  intro y
  obtain ⟨x₀⟩ := ‹Nonempty M₁›
  obtain ⟨z₀⟩ := ‹Nonempty F›
  exact ⟨((x₀, y), z₀), pndpTypeIIProjection_apply _⟩

/-- Section 3 (`π_{(n-d)}`, line 397): desuspension projection of a negative-virtual-dimension
(`n + F.virtualDim < 0`) PNDP-manifold `(B' × B̃) ×_f F` onto the `(-n - F.virtualDim)`-fold
desuspension `Σ^{n + m}(p)` of a `0`-dimensional point `p`. -/
def pndpDesuspensionProjection {M₁ M₂ α : Type*} (F : DerivedFlatFiber)
    (C : VirtualDimCalculus α) (p : α) (n : ℕ) :
    (M₁ × M₂) × F.Carrier → α :=
  fun _ ↦ C.desusp^[(-((n : ℤ) + F.virtualDim)).toNat] p

/-- Unfolding of `pndpDesuspensionProjection`. -/
theorem pndpDesuspensionProjection_def {M₁ M₂ α : Type*} (F : DerivedFlatFiber)
    (C : VirtualDimCalculus α) (p : α) (n : ℕ) :
    pndpDesuspensionProjection (M₁ := M₁) (M₂ := M₂) F C p n =
      fun _ ↦ C.desusp^[(-((n : ℤ) + F.virtualDim)).toNat] p := by
  funext r; rw [pndpDesuspensionProjection]

/-- Evaluation of `pndpDesuspensionProjection`. -/
@[simp]
theorem pndpDesuspensionProjection_apply {M₁ M₂ α : Type*} (F : DerivedFlatFiber)
    (C : VirtualDimCalculus α) (p : α) (n : ℕ) (r : (M₁ × M₂) × F.Carrier) :
    pndpDesuspensionProjection F C p n r = C.desusp^[(-((n : ℤ) + F.virtualDim)).toNat] p :=
  congrFun (pndpDesuspensionProjection_def F C p n) r

/-- When `n + F.virtualDim ≤ 0` and `p` is a `0`-dimensional point (`C.vdim p = 0`), every value
of `pndpDesuspensionProjection` has virtual dimension `F.totalVirtualDim n = n + F.virtualDim`. -/
theorem vdim_pndpDesuspensionProjection {M₁ M₂ α : Type*} (F : DerivedFlatFiber)
    (C : VirtualDimCalculus α) {p : α} (hp : C.vdim p = 0) {n : ℕ}
    (hvdim : F.totalVirtualDim n ≤ 0) (r : (M₁ × M₂) × F.Carrier) :
    C.vdim (pndpDesuspensionProjection F C p n r) = F.totalVirtualDim n := by
  rw [pndpDesuspensionProjection_apply, C.vdim_iterDesusp_of_vdim_zero hp,
    F.totalVirtualDim_def]
  rw [F.totalVirtualDim_def] at hvdim
  omega

end ClassificationAndProjections

end Papers.arxiv_2102_09240
