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

public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci

/-!
# Einstein Warped Product Equations

Formalization of the Einstein warped product characterization and its scalar-curvature and
gradient-norm contractions from Section 1.1 (`Definition 3`, equations `(1)`–`(4)`) of
`arXiv:2102.09240` (*On PNDP-manifold*).

## Main declarations

* `Papers.arxiv_2102_09240.IsEinsteinWithConst`: predicate asserting that a Riemannian manifold
  has Ricci tensor equal to `lam • g` (abbreviating `CovariantDerivative.IsEinsteinWith`).
* `Papers.arxiv_2102_09240.IsEinsteinWarpedSystem`: the coupled system of three equations `(1)`
  governing an Einstein warped product `(M × N, g_M + f² g_N)`.
* `Papers.arxiv_2102_09240.isEinsteinWithConst_warpedProd_iff`: equivalence between
  `IsEinsteinWithConst (I.prod J) (M × N) lam` and `∃ mu, IsEinsteinWarpedSystem I J M N f lam mu`
  for a positive smooth warping function `f` on nonempty base `M` and nontrivial fiber `N`.
* `Papers.arxiv_2102_09240.scalarCurvature_eq_of_first_eq`: scalar curvature trace equation `(2)`.
* `Papers.arxiv_2102_09240.norm_mgradient_sq_eq_of_system`: gradient norm identity `(4)` for
  fiber dimensions `d ≠ 0` and `d ≠ 1`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2102_09240

section EinsteinBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold `(M, g)` is **Einstein with constant `lam`** if its Levi-Civita
Ricci tensor satisfies `Ric(u, v) = lam * ⟪u, v⟫` everywhere on `M`. -/
abbrev IsEinsteinWithConst (lam : ℝ) : Prop :=
  (leviCivitaConnection I M).IsEinsteinWith lam

/-- Characterization of `IsEinsteinWithConst`. -/
theorem isEinsteinWithConst_iff (lam : ℝ) :
    IsEinsteinWithConst I M lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v :=
  CovariantDerivative.isEinsteinWith_iff (leviCivitaConnection I M) lam

variable {I M}

/-- Pointwise evaluation of the Ricci tensor on an Einstein manifold with constant `lam`. -/
theorem IsEinsteinWithConst.ricciTensor_apply {lam : ℝ} (h : IsEinsteinWithConst I M lam)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v :=
  (isEinsteinWithConst_iff I M lam).mp h x u v

/-- On an Einstein manifold `(M, g)` with constant `lam`, the scalar curvature equals
`(dim M) * lam`. -/
theorem IsEinsteinWithConst.scalarCurvature_eq {lam : ℝ} (h : IsEinsteinWithConst I M lam)
    (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = (Module.finrank ℝ E : ℝ) * lam :=
  CovariantDerivative.scalarCurvature_eq_of_isEinsteinWith h x

end EinsteinBasic

section WarpedSystemDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The system of three equations `(1)` characterizing when a warped product
`(M × N, g_M + f² g_N)` is Einstein with constant `lam` and fiber Einstein constant `mu`. -/
def IsEinsteinWarpedSystem (f : M → ℝ) (lam mu : ℝ) : Prop :=
  (∀ (x : M) (u v : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x u v -
      (Module.finrank ℝ F : ℝ) / f x * hessian I f x u v = lam * inner ℝ u v) ∧
  IsEinsteinWithConst J N mu ∧
  (∀ x : M,
    f x * laplaceBeltrami I f x +
      ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 + lam * f x ^ 2 = mu)

/-- Definitional unfolding of `IsEinsteinWarpedSystem`. -/
@[simp, grind =]
theorem isEinsteinWarpedSystem_iff (f : M → ℝ) (lam mu : ℝ) :
    IsEinsteinWarpedSystem I J M N f lam mu ↔
      (∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v -
          (Module.finrank ℝ F : ℝ) / f x * hessian I f x u v = lam * inner ℝ u v) ∧
      IsEinsteinWithConst J N mu ∧
      (∀ x : M,
        f x * laplaceBeltrami I f x +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 + lam * f x ^ 2 = mu) :=
  Iff.rfl

end WarpedSystemDef

section WarpedEinsteinEquiv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [instProdRiem : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [instProdCont : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]

include instProdRiem instProdCont

/-- Sufficiency in Definition 3 (`(1)`): if `IsEinsteinWarpedSystem I J M N f lam mu` holds,
then the warped product `(M × N, g_M + f² g_N)` is Einstein with constant `lam`. -/
theorem isEinsteinWithConst_warpedProd_of_system
    {f : M → ℝ} (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam mu : ℝ} (hsys : IsEinsteinWarpedSystem I J M N f lam mu) :
    IsEinsteinWithConst (I.prod J) (M × N) lam := by
  rw [isEinsteinWithConst_iff]
  intro p u v
  rcases hsys with ⟨h1, h2, h3⟩
  rw [h.ricciTensor_eq hf p u v, h.inner_eq p u v]
  have h1' := h1 p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
  have h2' :=
    h2.ricciTensor_apply p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
  have h3' := h3 p.1
  linear_combination h1' + h2' - inner ℝ (tangentSpaceProdEquiv p u).2
    (tangentSpaceProdEquiv p v).2 * h3'

/-- Necessity in Definition 3 (`(1)`): if a warped product over a nonempty base `M` and
nontrivial fiber `N` is Einstein with constant `lam`, then there exists a fiber Einstein constant
`mu` satisfying `IsEinsteinWarpedSystem`. -/
theorem isEinsteinWarpedSystem_of_isEinsteinWithConst
    {f : M → ℝ} (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    [Nonempty M] [Nonempty N] [Nontrivial F]
    {lam : ℝ} (hein : IsEinsteinWithConst (I.prod J) (M × N) lam) :
    ∃ mu : ℝ, IsEinsteinWarpedSystem I J M N f lam mu := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  let mu : ℝ :=
    f x₀ * laplaceBeltrami I f x₀ +
      ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x₀‖ ^ 2 + lam * f x₀ ^ 2
  have h1 : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v -
        (Module.finrank ℝ F : ℝ) / f x * hessian I f x u v = lam * inner ℝ u v := by
    intro x u v
    have heq := hein.ricciTensor_apply (x, y₀) ((tangentSpaceProdEquiv (x, y₀)).symm (u, 0))
      ((tangentSpaceProdEquiv (x, y₀)).symm (v, 0))
    rw [h.ricciTensor_horizontal hf (x, y₀) u v, h.inner_eq] at heq
    simpa using heq
  have h2 : IsEinsteinWithConst J N mu := by
    rw [isEinsteinWithConst_iff]
    intro y u v
    have heq := hein.ricciTensor_apply (x₀, y) ((tangentSpaceProdEquiv (x₀, y)).symm (0, u))
      ((tangentSpaceProdEquiv (x₀, y)).symm (0, v))
    rw [h.ricciTensor_vertical hf (x₀, y) u v, h.inner_eq] at heq
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add] at heq
    dsimp only [mu]
    linear_combination heq
  have h3 : ∀ x : M,
      f x * laplaceBeltrami I f x +
        ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 + lam * f x ^ 2 = mu := by
    intro x
    have hdim : 0 < Module.finrank ℝ (TangentSpace J y₀) := by
      change 0 < Module.finrank ℝ F
      exact Module.finrank_pos
    let b := stdOrthonormalBasis ℝ (TangentSpace J y₀)
    let w : TangentSpace J y₀ := b ⟨0, hdim⟩
    have hw : inner ℝ w w = 1 := b.inner_eq_one ⟨0, hdim⟩
    have heq := hein.ricciTensor_apply (x, y₀) ((tangentSpaceProdEquiv (x, y₀)).symm (0, w))
      ((tangentSpaceProdEquiv (x, y₀)).symm (0, w))
    rw [h.ricciTensor_vertical hf (x, y₀) w w, h.inner_eq, h2.ricciTensor_apply y₀ w w] at heq
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add, hw,
      mul_one] at heq
    linear_combination -heq
  exact ⟨mu, h1, h2, h3⟩

/-- Full equivalence of Definition 3 (`(1)`) on a warped product with nonempty base `M` and
nontrivial fiber `N`. -/
theorem isEinsteinWithConst_warpedProd_iff
    {f : M → ℝ} (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    [Nonempty M] [Nonempty N] [Nontrivial F] (lam : ℝ) :
    IsEinsteinWithConst (I.prod J) (M × N) lam ↔
      ∃ mu : ℝ, IsEinsteinWarpedSystem I J M N f lam mu :=
  ⟨isEinsteinWarpedSystem_of_isEinsteinWithConst M N h hf,
    fun ⟨_, hsys⟩ ↦ isEinsteinWithConst_warpedProd_of_system M N h hf hsys⟩

end WarpedEinsteinEquiv

section ScalarContractions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equation `(2)`: contracting the first equation `Ric_B - (d / f) ∇²f = lam g_B` gives
`R_B f² - f Δf d = n f² lam`. -/
theorem scalarCurvature_eq_of_first_eq
    {f : M → ℝ} {lam : ℝ}
    (h1 : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v -
        (Module.finrank ℝ F : ℝ) / f x * hessian I f x u v = lam * inner ℝ u v)
    (x : M) (hf_ne : f x ≠ 0) :
    (leviCivitaConnection I M).scalarCurvature x * f x ^ 2 -
      f x * laplaceBeltrami I f x * (Module.finrank ℝ F : ℝ) =
        (Module.finrank ℝ E : ℝ) * f x ^ 2 * lam := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, ((leviCivitaConnection I M).ricciTensor x (b i) (b i) -
      (Module.finrank ℝ F : ℝ) / f x * hessian I f x (b i) (b i)) =
      ∑ i, lam * inner ℝ (b i) (b i) :=
    Finset.sum_congr rfl fun i _ ↦ h1 x (b i) (b i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← scalarCurvature_eq_sum _ x b,
    ← laplaceBeltrami_eq_sum_hessian I f x b] at hsum
  simp only [b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hsum' : (leviCivitaConnection I M).scalarCurvature x -
      (Module.finrank ℝ F : ℝ) / f x * laplaceBeltrami I f x =
      (Module.finrank ℝ E : ℝ) * lam := hsum
  calc
    (leviCivitaConnection I M).scalarCurvature x * f x ^ 2 -
        f x * laplaceBeltrami I f x * (Module.finrank ℝ F : ℝ)
      = ((leviCivitaConnection I M).scalarCurvature x -
          (Module.finrank ℝ F : ℝ) / f x * laplaceBeltrami I f x) * f x ^ 2 := by
        field_simp
    _ = ((Module.finrank ℝ E : ℝ) * lam) * f x ^ 2 := by rw [hsum']
    _ = (Module.finrank ℝ E : ℝ) * f x ^ 2 * lam := by ring

end ScalarContractions

section GradientIdentity

section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equation `(3)`: multiplying the third Einstein warped-product equation by the fiber
dimension `d = Module.finrank ℝ F`. -/
theorem third_eq_mul_finrank
    {f : M → ℝ} {lam mu : ℝ}
    (h3 : ∀ x : M,
      f x * laplaceBeltrami I f x +
        ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 + lam * f x ^ 2 = mu)
    (x : M) :
    f x * laplaceBeltrami I f x * (Module.finrank ℝ F : ℝ) +
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 +
      lam * f x ^ 2 * (Module.finrank ℝ F : ℝ) = mu * (Module.finrank ℝ F : ℝ) := by
  linear_combination (Module.finrank ℝ F : ℝ) * h3 x

end

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Equation `(4)` (unnormalized form): eliminating `f Δf d` between `(2)` and `(3)` yields
`d(d - 1) |∇f|² + (lam (d - n) + R_B) f² = mu d`. -/
theorem finrank_mul_norm_mgradient_sq_eq_of_system
    {f : M → ℝ} {lam mu : ℝ} (hsys : IsEinsteinWarpedSystem I J M N f lam mu)
    (x : M) (hf_ne : f x ≠ 0) :
    (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 +
      (lam * ((Module.finrank ℝ F : ℝ) - (Module.finrank ℝ E : ℝ)) +
        (leviCivitaConnection I M).scalarCurvature x) * f x ^ 2 =
      mu * (Module.finrank ℝ F : ℝ) := by
  have h2 := scalarCurvature_eq_of_first_eq hsys.1 x hf_ne
  have h3 := third_eq_mul_finrank hsys.2.2 x
  linear_combination h2 + h3

/-- Equation `(4)`: for `d ≠ 0` and `d ≠ 1`, dividing by `d(d - 1)` gives
`|∇f|² + ((lam (d - n) + R_B) / (d (d - 1))) f² = mu / (d - 1)`. -/
theorem norm_mgradient_sq_eq_of_system
    {f : M → ℝ} {lam mu : ℝ} (hsys : IsEinsteinWarpedSystem I J M N f lam mu)
    (x : M) (hf_ne : f x ≠ 0)
    (hd0 : Module.finrank ℝ F ≠ 0) (hd1 : Module.finrank ℝ F ≠ 1) :
    ‖mgradient I f x‖ ^ 2 +
      ((lam * ((Module.finrank ℝ F : ℝ) - (Module.finrank ℝ E : ℝ)) +
        (leviCivitaConnection I M).scalarCurvature x) /
        ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1))) * f x ^ 2 =
      mu / ((Module.finrank ℝ F : ℝ) - 1) := by
  have hd0' : (Module.finrank ℝ F : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hd1' : (Module.finrank ℝ F : ℝ) - 1 ≠ 0 := by
    intro h
    apply hd1
    have : (Module.finrank ℝ F : ℝ) = 1 := by linarith
    exact_mod_cast this
  have h4 := finrank_mul_norm_mgradient_sq_eq_of_system hsys x hf_ne
  calc
    ‖mgradient I f x‖ ^ 2 +
        ((lam * ((Module.finrank ℝ F : ℝ) - (Module.finrank ℝ E : ℝ)) +
          (leviCivitaConnection I M).scalarCurvature x) /
          ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1))) * f x ^ 2
      = ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f x‖ ^ 2 +
          (lam * ((Module.finrank ℝ F : ℝ) - (Module.finrank ℝ E : ℝ)) +
            (leviCivitaConnection I M).scalarCurvature x) * f x ^ 2) /
          ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1)) := by
        field_simp
    _ = (mu * (Module.finrank ℝ F : ℝ)) /
          ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1)) := by rw [h4]
    _ = mu / ((Module.finrank ℝ F : ℝ) - 1) := by field_simp

end GradientIdentity

end Papers.arxiv_2102_09240
