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

public import Papers.arxiv_2102_09240.EinsteinWarped
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci

/-!
# Product Base Splitting and Ricci Decomposition

Formalization of the product-base differential identities (`(i)`–`(viii)`) and warped-product
Ricci system `(1****)` from Section 1.1 (`Proposition`, lines 256–282) of `arXiv:2102.09240`
(*On PNDP-manifold*).

## Main declarations

* `Papers.arxiv_2102_09240.mgradient_add_prod`: gradient splitting
  `∇(f₁ + f₂) = (∇₁ f₁, ∇₂ f₂)` on a Riemannian product `M₁ × M₂`.
* `Papers.arxiv_2102_09240.norm_mgradient_sq_add_prod`: gradient norm identity
  `|∇(f₁ + f₂)|² = |∇₁ f₁|² + |∇₂ f₂|²` (`Proposition (vii)`).
* `Papers.arxiv_2102_09240.hessian_add_prod`: Hessian splitting
  `∇²(f₁ + f₂) = τ₁* ∇₁² f₁ + τ₂* ∇₂² f₂` (`Proposition (vi)`).
* `Papers.arxiv_2102_09240.laplaceBeltrami_add_prod`: Laplace–Beltrami splitting
  `Δ(f₁ + f₂) = Δ₁ f₁ + Δ₂ f₂` (`Proposition (viii)`).
* `Papers.arxiv_2102_09240.hessian_snd_eq_zero_of_first_eq_and_einstein`: vanishing of `∇₂² f₂`
  (and hence `Δ₂ f₂ = 0`) when the base satisfies `Ric - (d / f) ∇²f = lam g` and `M₂` is Einstein
  with constant `lam`.
* `Papers.arxiv_2102_09240.IsSplitWarpedRicciSystem` and
  `Papers.arxiv_2102_09240.isSplitWarpedRicciSystem_of_warpedProd`: the five-equation Ricci
  tensor decomposition `(1****)` of `(M₁ × M₂) ×_f N`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace Papers.arxiv_2102_09240

section ProductBaseOperators

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Gradient splitting on a Riemannian product `M₁ × M₂` for an additively split smooth function
`f(x, y) = f₁(x) + f₂(y)`: `∇f(x, y) = (∇₁ f₁(x), ∇₂ f₂(y))`. -/
theorem mgradient_add_prod
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁) (hf₂ : MDifferentiable I₂ 𝓘(ℝ) f₂)
    (p : M₁ × M₂) :
    mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p =
      prodVectorField (mgradient I₁ f₁) (mgradient I₂ f₂) p := by
  symm
  rw [eq_mgradient_iff]
  intro v
  have h1 : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) (f₁ ∘ Prod.fst) p :=
    (hf₁ p.1).comp p mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) (f₂ ∘ Prod.snd) p :=
    (hf₂ p.2).comp p mdifferentiableAt_snd
  have hsum : (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) = (f₁ ∘ Prod.fst) + (f₂ ∘ Prod.snd) := rfl
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField, inner_mgradient,
    inner_mgradient, hsum, mvfderiv_add h1 h2, add_apply,
    TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
  simp only [tangentSpaceProdEquiv_apply]

/-- Proposition `(vii)`: squared gradient norm splitting
`|∇(f₁ + f₂)|² = |∇₁ f₁|² + |∇₂ f₂|²` on `M₁ × M₂`. -/
theorem norm_mgradient_sq_add_prod
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁) (hf₂ : MDifferentiable I₂ 𝓘(ℝ) f₂)
    (p : M₁ × M₂) :
    ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 =
      ‖mgradient I₁ f₁ p.1‖ ^ 2 + ‖mgradient I₂ f₂ p.2‖ ^ 2 := by
  rw [mgradient_add_prod I₁ I₂ hf₁ hf₂ p, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prodVectorField, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

variable
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Proposition `(vi)`: Hessian splitting `∇²(f₁ + f₂) = τ₁* ∇₁² f₁ + τ₂* ∇₂² f₂` on `M₁ × M₂`
(in particular, the mixed `M₁ × M₂` Hessian block vanishes). -/
theorem hessian_add_prod
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p) :
    hessian (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p u v =
      hessian I₁ f₁ p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        hessian I₂ f₂ p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let _ : IsManifold I₁ (1 + 1) M₁ := .of_le (n := ∞) (by simp)
  let _ : IsManifold I₂ (1 + 1) M₂ := .of_le (n := ∞) (by simp)
  have hm₁ : MDifferentiable I₁ 𝓘(ℝ) f₁ := hf₁.mdifferentiable (by simp)
  have hm₂ : MDifferentiable I₂ 𝓘(ℝ) f₂ := hf₂.mdifferentiable (by simp)
  have hgrad : mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) =
      prodVectorField (mgradient I₁ f₁) (mgradient I₂ f₂) :=
    funext (mgradient_add_prod I₁ I₂ hm₁ hm₂)
  have hg₁ : ContMDiff I₁ I₁.tangent 1 (fun x ↦ (⟨x, mgradient I₁ f₁ x⟩ : TangentBundle I₁ M₁)) :=
    contMDiff_mgradient (I := I₁) (f := f₁) (n := 1) (hf₁.of_le (by simp))
  have hg₂ : ContMDiff I₂ I₂.tangent 1 (fun y ↦ (⟨y, mgradient I₂ f₂ y⟩ : TangentBundle I₂ M₂)) :=
    contMDiff_mgradient (I := I₂) (f := f₂) (n := 1) (hf₂.of_le (by simp))
  rw [hessian_def, hgrad, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      ((hg₁ p.1).mdifferentiableAt (by simp)) ((hg₂ p.2).mdifferentiableAt (by simp)),
    hessian_def, hessian_def]

/-- Proposition `(viii)`: Laplace–Beltrami splitting
`Δ(f₁ + f₂) = Δ₁ f₁ + Δ₂ f₂` on `M₁ × M₂`. -/
theorem laplaceBeltrami_add_prod
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (p : M₁ × M₂) :
    laplaceBeltrami (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p =
      laplaceBeltrami I₁ f₁ p.1 + laplaceBeltrami I₂ f₂ p.2 := by
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I₁ p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace I₂ p.2)
  rw [laplaceBeltrami_eq_sum_hessian (I₁.prod I₂) _ p
      ((b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm),
    laplaceBeltrami_eq_sum_hessian I₁ f₁ p.1 b₁,
    laplaceBeltrami_eq_sum_hessian I₂ f₂ p.2 b₂, Fintype.sum_sum_type]
  simp only [hessian_add_prod I₁ I₂ hf₁ hf₂ p, OrthonormalBasis.map_apply,
    tangentSpaceProdLinearIsometryEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, hessian_def, inner_zero_right, map_zero,
    add_zero, zero_add]

variable [T2Space M₁] [T2Space M₂]

/-- When `(M₁ × M₂)` satisfies the first Einstein warped-product equation
`Ric_B - (d / f) ∇²f = lam g_B` with `d ≠ 0`, `f = f₁ + f₂` nonvanishing, and `M₂` Einstein
with the same constant `lam`, the `M₂`-Hessian `∇₂² f₂` vanishes identically (justifying
`Proposition (vi)`). -/
theorem hessian_snd_eq_zero_of_first_eq_and_einstein
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    {d_dim : ℝ} (hd : d_dim ≠ 0) {lam : ℝ}
    (hein₂ : IsEinsteinWithConst I₂ M₂ lam)
    (h1 : ∀ (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p),
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).ricciTensor p u v -
        d_dim / (f₁ p.1 + f₂ p.2) *
          hessian (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p u v =
        lam * inner ℝ u v)
    (x₀ : M₁) (y : M₂) (hf_ne : f₁ x₀ + f₂ y ≠ 0)
    (u₂ v₂ : TangentSpace I₂ y) :
    hessian I₂ f₂ y u₂ v₂ = 0 := by
  let u := (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y)).symm (0, u₂)
  let v := (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y)).symm (0, v₂)
  have heq := h1 (x₀, y) u v
  rw [ricciTensor_leviCivitaConnection_prod (I := I₁) (J := I₂),
    hessian_add_prod I₁ I₂ hf₁ hf₂, inner_tangentSpace_prod (I := I₁) (J := I₂)] at heq
  simp only [u, v, ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add, hessian_def,
    inner_zero_right] at heq
  rw [← hessian_def, hein₂.ricciTensor_apply y u₂ v₂] at heq
  have hprod : d_dim / (f₁ x₀ + f₂ y) * hessian I₂ f₂ y u₂ v₂ = 0 := by linarith
  have hcoef : d_dim / (f₁ x₀ + f₂ y) ≠ 0 := div_ne_zero hd hf_ne
  exact (mul_eq_zero.mp hprod).resolve_left hcoef

/-- Under the hypotheses of `hessian_snd_eq_zero_of_first_eq_and_einstein`, the `M₂`-Laplacian
`Δ₂ f₂` vanishes identically (justifying `Proposition (viii)`). -/
theorem laplaceBeltrami_snd_eq_zero_of_first_eq_and_einstein
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    {d_dim : ℝ} (hd : d_dim ≠ 0) {lam : ℝ}
    (hein₂ : IsEinsteinWithConst I₂ M₂ lam)
    (h1 : ∀ (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p),
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).ricciTensor p u v -
        d_dim / (f₁ p.1 + f₂ p.2) *
          hessian (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p u v =
        lam * inner ℝ u v)
    (x₀ : M₁) (y : M₂) (hf_ne : f₁ x₀ + f₂ y ≠ 0) :
    laplaceBeltrami I₂ f₂ y = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I₂ y)
  rw [laplaceBeltrami_eq_sum_hessian I₂ f₂ y b]
  simp only [hessian_snd_eq_zero_of_first_eq_and_einstein I₁ I₂ hf₁ hf₂ hd hein₂ h1 x₀ y hf_ne,
    Finset.sum_const_zero]

end ProductBaseOperators

section SplitWarpedRicci

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  (M₁ : Type*) [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun z : N ↦ TangentSpace J z)]
  [IsContMDiffRiemannianBundle J ∞ F (fun z : N ↦ TangentSpace J z)]
  [RiemannianBundle (fun r : (M₁ × M₂) × N ↦ TangentSpace ((I₁.prod I₂).prod J) r)]
  [IsContMDiffRiemannianBundle ((I₁.prod I₂).prod J) ∞ ((E₁ × E₂) × F)
    (fun r : (M₁ × M₂) × N ↦ TangentSpace ((I₁.prod I₂).prod J) r)]

/-- System `(1****)` (`Proposition`, lines 277–279 of `arXiv:2102.09240`): the five block-Ricci
identities of a warped product `(M₁ × M₂) ×_f N` with `f(x, y) = f₁(x) + f₂(y)` and vanishing
`M₂`-Hessian `∇₂² f₂ = 0`. -/
def IsSplitWarpedRicciSystem (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) : Prop :=
  (∀ (r : (M₁ × M₂) × N) (u₁ v₁ : TangentSpace I₁ r.1.1),
    (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (u₁, 0), 0))
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (v₁, 0), 0)) =
      (leviCivitaConnection I₁ M₁).ricciTensor r.1.1 u₁ v₁ -
        (Module.finrank ℝ F : ℝ) / (f₁ r.1.1 + f₂ r.1.2) * hessian I₁ f₁ r.1.1 u₁ v₁) ∧
  (∀ (r : (M₁ × M₂) × N) (u₂ v₂ : TangentSpace I₂ r.1.2),
    (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, u₂), 0))
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, v₂), 0)) =
      (leviCivitaConnection I₂ M₂).ricciTensor r.1.2 u₂ v₂) ∧
  (∀ (r : (M₁ × M₂) × N) (w₁ w₂ : TangentSpace J r.2),
    let f_val := f₁ r.1.1 + f₂ r.1.2
    let f_star :=
      laplaceBeltrami I₁ f₁ r.1.1 / f_val +
        ((Module.finrank ℝ F : ℝ) - 1) *
          ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) r.1‖ ^ 2 / f_val ^ 2
    (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
        ((tangentSpaceProdEquiv r).symm (0, w₁))
        ((tangentSpaceProdEquiv r).symm (0, w₂)) =
      (leviCivitaConnection J N).ricciTensor r.2 w₁ w₂ -
        f_val ^ 2 * inner ℝ w₁ w₂ * f_star) ∧
  (∀ (r : (M₁ × M₂) × N) (u₁ : TangentSpace I₁ r.1.1) (v₂ : TangentSpace I₂ r.1.2),
    (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (u₁, 0), 0))
        ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, v₂), 0)) = 0) ∧
  (∀ (r : (M₁ × M₂) × N) (u : TangentSpace (I₁.prod I₂) r.1) (w : TangentSpace J r.2),
    (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
        ((tangentSpaceProdEquiv r).symm (u, 0))
        ((tangentSpaceProdEquiv r).symm (0, w)) = 0)

/-- Definitional unfolding of `IsSplitWarpedRicciSystem`. -/
@[simp, grind =]
theorem isSplitWarpedRicciSystem_iff (f₁ : M₁ → ℝ) (f₂ : M₂ → ℝ) :
    IsSplitWarpedRicciSystem I₁ I₂ J M₁ M₂ N f₁ f₂ ↔
      (∀ (r : (M₁ × M₂) × N) (u₁ v₁ : TangentSpace I₁ r.1.1),
        (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (u₁, 0), 0))
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (v₁, 0), 0)) =
          (leviCivitaConnection I₁ M₁).ricciTensor r.1.1 u₁ v₁ -
            (Module.finrank ℝ F : ℝ) / (f₁ r.1.1 + f₂ r.1.2) * hessian I₁ f₁ r.1.1 u₁ v₁) ∧
      (∀ (r : (M₁ × M₂) × N) (u₂ v₂ : TangentSpace I₂ r.1.2),
        (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, u₂), 0))
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, v₂), 0)) =
          (leviCivitaConnection I₂ M₂).ricciTensor r.1.2 u₂ v₂) ∧
      (∀ (r : (M₁ × M₂) × N) (w₁ w₂ : TangentSpace J r.2),
        let f_val := f₁ r.1.1 + f₂ r.1.2
        let f_star :=
          laplaceBeltrami I₁ f₁ r.1.1 / f_val +
            ((Module.finrank ℝ F : ℝ) - 1) *
              ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) r.1‖ ^ 2 /
                f_val ^ 2
        (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
            ((tangentSpaceProdEquiv r).symm (0, w₁))
            ((tangentSpaceProdEquiv r).symm (0, w₂)) =
          (leviCivitaConnection J N).ricciTensor r.2 w₁ w₂ -
            f_val ^ 2 * inner ℝ w₁ w₂ * f_star) ∧
      (∀ (r : (M₁ × M₂) × N) (u₁ : TangentSpace I₁ r.1.1) (v₂ : TangentSpace I₂ r.1.2),
        (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (u₁, 0), 0))
            ((tangentSpaceProdEquiv r).symm ((tangentSpaceProdEquiv r.1).symm (0, v₂), 0)) = 0) ∧
      (∀ (r : (M₁ × M₂) × N) (u : TangentSpace (I₁.prod I₂) r.1) (w : TangentSpace J r.2),
        (leviCivitaConnection ((I₁.prod I₂).prod J) ((M₁ × M₂) × N)).ricciTensor r
            ((tangentSpaceProdEquiv r).symm (u, 0))
            ((tangentSpaceProdEquiv r).symm (0, w)) = 0) :=
  Iff.rfl

/-- Proof of the `Proposition` (`(1****)`, lines 277–279): on a warped product `(M₁ × M₂) ×_f N`
where `M₁ × M₂` carries the product Riemannian metric, `f(x, y) = f₁(x) + f₂(y)` is nonvanishing,
and `∇₂² f₂ = 0`, all five block equations of `IsSplitWarpedRicciSystem` hold. -/
theorem isSplitWarpedRicciSystem_of_warpedProd
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂)
    (hf_ne : ∀ p : M₁ × M₂, f₁ p.1 + f₂ p.2 ≠ 0)
    (hw : IsWarpedProduct (I₁.prod I₂) J N (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2))
    (hhess₂ : ∀ (y : M₂) (u₂ v₂ : TangentSpace I₂ y), hessian I₂ f₂ y u₂ v₂ = 0) :
    IsSplitWarpedRicciSystem I₁ I₂ J M₁ M₂ N f₁ f₂ := by
  have hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) :=
    (hf₁.comp contMDiff_fst).add (hf₂.comp contMDiff_snd)
  have hlap₂ : ∀ y : M₂, laplaceBeltrami I₂ f₂ y = 0 := by
    intro y
    let b := stdOrthonormalBasis ℝ (TangentSpace I₂ y)
    rw [laplaceBeltrami_eq_sum_hessian I₂ f₂ y b]
    simp only [hhess₂, Finset.sum_const_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r u₁ v₁
    rw [hw.ricciTensor_horizontal hf_smooth, ricciTensor_leviCivitaConnection_prod,
      hessian_add_prod I₁ I₂ hf₁ hf₂]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero, hessian_def,
      inner_zero_right]
  · intro r u₂ v₂
    rw [hw.ricciTensor_horizontal hf_smooth, ricciTensor_leviCivitaConnection_prod,
      hessian_add_prod I₁ I₂ hf₁ hf₂]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add, hhess₂, hessian_def,
      inner_zero_right, mul_zero, sub_zero]
  · intro r w₁ w₂
    dsimp only
    rw [hw.ricciTensor_vertical hf_smooth, laplaceBeltrami_add_prod I₁ I₂ hf₁ hf₂, hlap₂, add_zero]
    have hne : f₁ r.1.1 + f₂ r.1.2 ≠ 0 := hf_ne r.1
    field_simp
  · intro r u₁ v₂
    rw [hw.ricciTensor_horizontal hf_smooth, ricciTensor_leviCivitaConnection_prod,
      hessian_add_prod I₁ I₂ hf₁ hf₂]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
      add_zero, hessian_def, inner_zero_left, inner_zero_right]
    ring
  · intro r u w
    exact hw.ricciTensor_horizontal_vertical hf_smooth r u w

end SplitWarpedRicci

end Papers.arxiv_2102_09240
