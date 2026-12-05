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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2102_09240.PNDPManifold
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Concrete PNDP-Manifold Examples and Structural Type II Projections

Formalization of the concrete PNDP-manifold constructions, warping-function constancy rigidity,
non-Ricci-flat non-constant-warping example, and structural Type II desuspension projections from
`arXiv:2102.09240` (*On PNDP-manifold*):

* `Papers.arxiv_2102_09240.example1_pndpManifold`: `Example 1` and `Example 6` (`main.tex` lines
  332 and 413), realizing `(ℝ² × ℝ²) ×_1 (ℝ² + E)` as a Ricci-flat symmetric `(4, -2)`-PNDP
  manifold (`Type II`, virtual dimension `2`, surjective projection onto `ℝ²`, fiber metric
  signature `(0, 2)`).
* `Papers.arxiv_2102_09240.example2_pndpManifold` and
  `Papers.arxiv_2102_09240.example2_warping_const_of_isPNDPManifold`: `Example 2` and `Example 7`
  (`main.tex` lines 335 and 417), realizing `(ℝ¹ × ℝ²) ×_1 (ℝ³ + E)` as a Ricci-flat symmetric
  `(3, -3)`-PNDP manifold (`Type I`, virtual dimension `0`, surjective projection onto `Unit`),
  together with constancy of any smooth positive warping function `f₁ + f₂` on this background.
* `Papers.arxiv_2102_09240.example3_pndpManifold`: `Example 3` and `Example 8` (`main.tex` lines
  342 and 421), realizing `(ℝ¹ × ℝ²) ×_1 (ℝ⁴ + E)` as a Ricci-flat symmetric `(3, -4)`-PNDP
  manifold of negative virtual dimension `-1` (desuspension of a point).
* `Papers.arxiv_2102_09240.nonRicciFlat_nonConstWarping_pndpManifold`: genuine non-Ricci-flat
  (`lam = -1`) PNDP-manifold `(ℝ × ℍ²) ×_{cosh x} (ℝ¹ + E)` (`main.tex` line 517) with strictly
  non-constant warping function `f(x, y) = (cosh x - 1/2) + 1/2 = cosh x > 0` and virtual
  dimension `2 > 0` (`Type II`).
* `Papers.arxiv_2102_09240.example4_typeII_projection` and
  `Papers.arxiv_2102_09240.example5_typeII_projection`: structural Type II desuspension
  projections (`Examples 4–5`, `main.tex` lines 401–409) for `(6 - 3)`- and `(8 - 4)`-PNDP
  manifolds.
* `Papers.arxiv_2102_09240.grapheneWormhole_typeII_pndpManifold` and
  `Papers.arxiv_2102_09240.hiddenTime_typeI_pndpManifold`: Ricci-flat `(4, -3)` (`Section 4`,
  equations `(9)`–`(10)`) and `(2, -2)` (`Section 5`, line 522) PNDP-manifold realizations.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_09240

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

section Helpers

private lemma isEinsteinWithConst_zero_euclid (k : ℕ) :
    IsEinsteinWithConst 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) 0 := by
  rw [isEinsteinWithConst_iff]
  intro x u v
  rw [ricciTensor_leviCivitaConnection_model_space]
  simp

private lemma isPNDPManifold_const_half_of_ricciFlat
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (F : DerivedFlatFiber) (hd : 0 < F.baseDim) [Nonempty M₁] [Nonempty M₂]
    (h₁ : IsEinsteinWithConst I₁ M₁ 0) (h₂ : IsEinsteinWithConst I₂ M₂ 0) :
    let _ : RiemannianBundle (fun r : (M₁ × M₂) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      instRiemannianBundleProd
    let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
        ((E₁ × E₂) × F.Carrier)
        (fun r : (M₁ × M₂) × F.Carrier ↦
          TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      instIsContMDiffRiemannianBundleProd
    IsPNDPManifold I₁ I₂ M₁ M₂ F (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 := by
  let _ : RiemannianBundle (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    instRiemannianBundleProd
  let _ : IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
      (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    instIsContMDiffRiemannianBundleProd
  let _ : RiemannianBundle (fun r : (M₁ × M₂) × F.Carrier ↦
      TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instRiemannianBundleProd
  let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
      ((E₁ × E₂) × F.Carrier)
      (fun r : (M₁ × M₂) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instIsContMDiffRiemannianBundleProd
  have hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun _ : M₁ × M₂ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
    have hsum : (fun _ : M₁ × M₂ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext; norm_num
    rw [hsum]
    exact TauCeti.Manifold.isWarpedProduct_one
  refine (isPNDPManifold_iff_system I₁ I₂ M₁ M₂ F contMDiff_const contMDiff_const
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hw hd).mpr ?_
  rw [isPNDPSystem_iff]
  refine ⟨?_, ?_, h₂, F.isEinsteinWithConst_zero, ?_⟩
  · intro p u₁ v₁
    have hhess : hessian I₁ (fun _ : M₁ ↦ (1 / 2 : ℝ)) p.1 u₁ v₁ = 0 := by
      rw [hessian_def, mgradient_const]
      simp
    rw [h₁.ricciTensor_apply p.1 u₁ v₁, hhess]
    ring
  · intro y u₂ v₂
    rw [hessian_def, mgradient_const]
    simp
  · intro p
    have hlap : laplaceBeltrami I₁ (fun _ : M₁ ↦ (1 / 2 : ℝ)) p.1 = 0 := by
      let b := stdOrthonormalBasis ℝ (TangentSpace I₁ p.1)
      rw [laplaceBeltrami_eq_sum_hessian I₁ (fun _ : M₁ ↦ (1 / 2 : ℝ)) p.1 b]
      have h0 : ∀ i, hessian I₁ (fun _ : M₁ ↦ (1 / 2 : ℝ)) p.1 (b i) (b i) = 0 := by
        intro i
        rw [hessian_def, mgradient_const]
        simp
      simp only [h0, Finset.sum_const_zero]
    have hgrad : mgradient (I₁.prod I₂)
        (fun _ : M₁ × M₂ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ)) p = 0 := by
      have hconst : (fun _ : M₁ × M₂ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
        ext; norm_num
      rw [hconst, mgradient_const]
      rfl
    rw [hlap, hgrad]
    simp

private lemma eq_const_of_mgradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g)
    (hgrad : ∀ x : E, mgradient 𝓘(ℝ, E) g x = 0) :
    ∀ x : E, g x = g 0 := by
  have hdiff : Differentiable ℝ g := (contMDiff_iff_contDiff.mp hg).differentiable (by simp)
  have hfderiv : ∀ x : E, fderiv ℝ g x = 0 := by
    intro x
    have hmv : mvfderiv 𝓘(ℝ, E) g x = 0 := mgradient_eq_zero_iff.mp (hgrad x)
    ext v
    have hv := DFunLike.congr_fun hmv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    rw [mvfderiv_eq_fderiv] at hv
    simpa using hv
  exact fun x ↦ is_const_of_fderiv_eq_zero hdiff hfderiv x 0

end Helpers

section FlatExamples

open scoped TauCeti

/-- `Example 1` and `Example 6` (`arXiv:2102.09240`, lines 332 and 413):
`(ℝ² × ℝ²) ×_1 (ℝ² + E)` with `rank(E) = 4` (`f₁ ≡ 1/2`, `f₂ ≡ 1/2`, `f = f₁ + f₂ = 1`) is a
Ricci-flat symmetric `(4, -2)`-PNDP-manifold of virtual dimension `4 - 2 = 2 > 0` (`Type II`),
admitting a surjective projection onto `ℝ²` and negative-definite fiber metric of signature
`(0, 2)`. -/
theorem example1_pndpManifold :
    let F := DerivedFlatFiber.symmetric 2 zero_lt_two
    IsSymmetricPNDPManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
    F.totalVirtualDim 4 = 2 ∧
    classifyPNDP 4 F.baseDim = .typeII_positive ∧
    Function.Surjective (pndpTypeIIProjection
      (M₁ := EuclideanSpace ℝ (Fin 2)) (M₂ := EuclideanSpace ℝ (Fin 2))
      (F := F.Carrier)) ∧
    F.negMetric.signature 0 = (0, 2) := by
  intro F
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], isPNDPManifold_const_half_of_ricciFlat F (by simp [F])
      (isEinsteinWithConst_zero_euclid 2) (isEinsteinWithConst_zero_euclid 2)⟩,
    by simp [F], by simp [F, classifyPNDP_def], pndpTypeIIProjection_surjective, by simp [F]⟩

/-- `Example 2` and `Example 7` (`arXiv:2102.09240`, lines 335 and 417):
`(ℝ¹ × ℝ²) ×_1 (ℝ³ + E)` with `rank(E) = 6` (`f₁ ≡ 1/2`, `f₂ ≡ 1/2`, `f = f₁ + f₂ = 1`) is a
Ricci-flat symmetric `(3, -3)`-PNDP-manifold of virtual dimension `3 - 3 = 0` (`Type I`),
projecting onto a `0`-dimensional point (`Unit`). -/
theorem example2_pndpManifold :
    let F := DerivedFlatFiber.symmetric 3 zero_lt_three
    IsSymmetricPNDPManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
    F.totalVirtualDim 3 = 0 ∧
    classifyPNDP 3 F.baseDim = .typeI_pointLike ∧
    Function.Surjective (pndpTypeIProjection
      (M₁ := EuclideanSpace ℝ (Fin 1)) (M₂ := EuclideanSpace ℝ (Fin 2))
      (F := F.Carrier)) := by
  intro F
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], isPNDPManifold_const_half_of_ricciFlat F (by simp [F])
      (isEinsteinWithConst_zero_euclid 1) (isEinsteinWithConst_zero_euclid 2)⟩,
    by simp [F], by simp [F, classifyPNDP_def], ?_⟩
  rintro ⟨⟩
  exact ⟨((0, 0), 0), rfl⟩

/-- `Example 3` and `Example 8` (`arXiv:2102.09240`, lines 342 and 421):
`(ℝ¹ × ℝ²) ×_1 (ℝ⁴ + E)` with `rank(E) = 8` (`f₁ ≡ 1/2`, `f₂ ≡ 1/2`, `f = f₁ + f₂ = 1`) is a
Ricci-flat symmetric `(3, -4)`-PNDP-manifold of negative virtual dimension `3 - 4 = -1`
(desuspension of a point). -/
theorem example3_pndpManifold :
    let F := DerivedFlatFiber.symmetric 4 zero_lt_four
    IsSymmetricPNDPManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
    F.totalVirtualDim 3 = -1 ∧
    classifyPNDP 3 F.baseDim = .negativeVirtualDim ∧
    ∀ r : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) × F.Carrier,
      intVirtualDimCalculus.vdim
        (pndpDesuspensionProjection F intVirtualDimCalculus (0 : ℤ) 3 r) = -1 := by
  intro F
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], isPNDPManifold_const_half_of_ricciFlat F (by simp [F])
      (isEinsteinWithConst_zero_euclid 1) (isEinsteinWithConst_zero_euclid 2)⟩,
    by simp [F], by simp [F, classifyPNDP_def], fun r ↦ ?_⟩
  rw [vdim_pndpDesuspensionProjection F intVirtualDimCalculus
    (intVirtualDimCalculus_vdim 0) (by simp [F])]
  simp [F]

/-- `Section 4`, equations `(9)`–`(10)` (`arXiv:2102.09240`, lines 491–502):
`(ℝ³ × ℝ¹) ×_1 (ℝ³ + E)` (`n = 4`, `d = 3`, `m = -3`) is a Ricci-flat symmetric PNDP-manifold
with total virtual dimension `4 - 3 = 1` (`Type II`), projecting onto `ℝ¹`. -/
theorem grapheneWormhole_typeII_pndpManifold :
    let F := DerivedFlatFiber.symmetric 3 zero_lt_three
    IsSymmetricPNDPManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1)) F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
    F.virtualDim = -3 ∧
    F.totalVirtualDim 4 = 1 ∧
    classifyPNDP 4 F.baseDim = .typeII_positive ∧
    Function.Surjective (pndpTypeIIProjection
      (M₁ := EuclideanSpace ℝ (Fin 3)) (M₂ := EuclideanSpace ℝ (Fin 1))
      (F := F.Carrier)) ∧
    F.negMetric.signature 0 = (0, 3) := by
  intro F
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], isPNDPManifold_const_half_of_ricciFlat F (by simp [F])
      (isEinsteinWithConst_zero_euclid 3) (isEinsteinWithConst_zero_euclid 1)⟩,
    by simp [F], by simp [F], by simp [F, classifyPNDP_def], pndpTypeIIProjection_surjective,
    by simp [F]⟩

/-- `Section 5` (`arXiv:2102.09240`, line 522):
`(ℝ¹ × ℝ¹) ×_1 (ℝ² + E)` (`n = 2`, `d = 2`, `m = -2`) is a Ricci-flat symmetric PNDP-manifold
with total virtual dimension `2 - 2 = 0` (`Type I`, point-like manifold). -/
theorem hiddenTime_typeI_pndpManifold :
    let F := DerivedFlatFiber.symmetric 2 zero_lt_two
    IsSymmetricPNDPManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
    F.virtualDim = -2 ∧
    F.totalVirtualDim 2 = 0 ∧
    classifyPNDP 2 F.baseDim = .typeI_pointLike ∧
    Function.Surjective (pndpTypeIProjection
      (M₁ := EuclideanSpace ℝ (Fin 1)) (M₂ := EuclideanSpace ℝ (Fin 1))
      (F := F.Carrier)) ∧
    F.negMetric.signature 0 = (0, 2) := by
  intro F
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], isPNDPManifold_const_half_of_ricciFlat F (by simp [F])
      (isEinsteinWithConst_zero_euclid 1) (isEinsteinWithConst_zero_euclid 1)⟩,
    by simp [F], by simp [F], by simp [F, classifyPNDP_def], ?_, by simp [F]⟩
  rintro ⟨⟩
  exact ⟨((0, 0), 0), rfl⟩

end FlatExamples

section WarpingRigidity

/-- Rigidity of the warping function in `Example 2` (`arXiv:2102.09240`, line 335):
for any smooth positive functions `f₁ : ℝ¹ → ℝ` and `f₂ : ℝ² → ℝ` making
`(ℝ¹ × ℝ²) ×_f (ℝ³ + E)` a Ricci-flat (`lam = 0`) PNDP-manifold, `Ric₁ = 0`, `lam = 0`, and
`d = 3 ≠ 1` force `Δ₁ f₁ = 0` and `|∇(f₁ + f₂)|² = 0`, so `f₁`, `f₂`, and `f₁ + f₂` are all
constant. -/
theorem example2_warping_const_of_isPNDPManifold
    (instTotRiem : RiemannianBundle (fun r :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ×
        (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier ↦
      TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) r))
    (instTotCont : IsContMDiffRiemannianBundle
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) ∞
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ×
        (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)
      (fun r : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ×
          (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier ↦
        TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) r))
    {f₁ : EuclideanSpace ℝ (Fin 1) → ℝ} {f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : let _ := instTotRiem
      let _ := instTotCont
      IsPNDPManifold
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
        (DerivedFlatFiber.symmetric 3 zero_lt_three) f₁ f₂ 0) :
    (∃ c : ℝ, ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      f₁ p.1 + f₂ p.2 = c) ∧
    (∃ c₁ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), f₁ x = c₁) ∧
    (∃ c₂ : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2), f₂ y = c₂) := by
  let F := DerivedFlatFiber.symmetric 3 zero_lt_three
  let I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let M₁ := EuclideanSpace ℝ (Fin 1)
  let M₂ := EuclideanSpace ℝ (Fin 2)
  let _ : RiemannianBundle (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    instRiemannianBundleProd
  let _ : IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (M₁ × M₂)
      (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    instIsContMDiffRiemannianBundleProd
  let _ : RiemannianBundle (fun r : (M₁ × M₂) × F.Carrier ↦
      TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instTotRiem
  let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
      ((M₁ × M₂) × F.Carrier)
      (fun r : (M₁ × M₂) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
    instTotCont
  rw [isPNDPManifold_iff] at h
  rcases h with ⟨hf₁, hf₂, hf₁_pos, hf₂_pos, hw, _, hein_tot⟩
  have hpndp : IsPNDPManifold I₁ I₂ M₁ M₂ F f₁ f₂ 0 :=
    (isPNDPManifold_iff I₁ I₂ M₁ M₂ F f₁ f₂ 0).mpr
      ⟨hf₁, hf₂, hf₁_pos, hf₂_pos, hw, isEinsteinWithConst_zero_euclid 2, hein_tot⟩
  have hsys :=
    (isPNDPManifold_iff_system I₁ I₂ M₁ M₂ F hf₁ hf₂ hf₁_pos hf₂_pos hw (by simp [F])).mp hpndp
  have hf_pos : ∀ p : M₁ × M₂, 0 < f₁ p.1 + f₂ p.2 :=
    fun p ↦ add_pos (hf₁_pos p.1) (hf₂_pos p.2)
  have hsc := isPNDPScalarSystem_of_isPNDPSystem (hf₁.mdifferentiable (by simp)) hf_pos hsys
  rw [isPNDPScalarSystem_iff] at hsc
  rcases hsc with ⟨h1, _, _, _, h5⟩
  have hlap : ∀ x : M₁, laplaceBeltrami I₁ f₁ x = 0 := by
    intro x
    have hp1 := h1 (x, 0)
    have hR : (leviCivitaConnection I₁ M₁).scalarCurvature x = 0 :=
      scalarCurvature_leviCivitaConnection_model_space x
    rw [hR] at hp1
    have hmul : laplaceBeltrami I₁ f₁ x * (F.baseDim : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num [F])
  have hgrad_prod : ∀ p : M₁ × M₂,
      ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 := by
    intro p
    have hp5 := h5 p
    rw [hlap p.1] at hp5
    have hmul : ((F.baseDim : ℝ) - 1) *
        ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num [F])
  have hgrad₁ : ∀ x : M₁, mgradient I₁ f₁ x = 0 := by
    intro x
    have hsplit := norm_mgradient_sq_add_prod I₁ I₂
      (hf₁.mdifferentiable (by simp)) (hf₂.mdifferentiable (by simp)) (x, (0 : M₂))
    rw [hgrad_prod (x, (0 : M₂))] at hsplit
    have hsq1 : ‖mgradient I₁ f₁ x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖mgradient I₁ f₁ x‖, sq_nonneg ‖mgradient I₂ f₂ (0 : M₂)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
  have hgrad₂ : ∀ y : M₂, mgradient I₂ f₂ y = 0 := by
    intro y
    have hsplit := norm_mgradient_sq_add_prod I₁ I₂
      (hf₁.mdifferentiable (by simp)) (hf₂.mdifferentiable (by simp)) ((0 : M₁), y)
    rw [hgrad_prod ((0 : M₁), y)] at hsplit
    have hsq2 : ‖mgradient I₂ f₂ y‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖mgradient I₁ f₁ (0 : M₁)‖, sq_nonneg ‖mgradient I₂ f₂ y‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq2)
  have hc₁ : ∀ x : M₁, f₁ x = f₁ 0 := eq_const_of_mgradient_eq_zero hf₁ hgrad₁
  have hc₂ : ∀ y : M₂, f₂ y = f₂ 0 := eq_const_of_mgradient_eq_zero hf₂ hgrad₂
  exact ⟨⟨f₁ 0 + f₂ 0, fun p ↦ by rw [hc₁ p.1, hc₂ p.2]⟩, ⟨f₁ 0, hc₁⟩, ⟨f₂ 0, hc₂⟩⟩

end WarpingRigidity

section NonRicciFlatExample

private lemma mgradient_coshSubHalf (x : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2) x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Real.sinh x) := by
  symm
  rw [eq_mgradient_iff]
  intro v
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh t - 1 / 2) (Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).sub_const (1 / 2 : ℝ)
  rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, h1.hasFDerivAt.fderiv]
  simp [RCLike.inner_apply]

private lemma hessian_coshSubHalf (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    hessian 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2) x u v =
      Real.cosh x * inner ℝ u v := by
  have hgrad_eq : mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2) = Real.sinh := by
    funext y
    rw [mgradient_coshSubHalf, NormedSpace.fromTangentSpace_symm_apply]
  have hcov :
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        (mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2)) x u =
      Real.cosh x • u := by
    have hV : DifferentiableAt ℝ
        (mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2)) x := by
      rw [hgrad_eq]
      exact Real.differentiable_sinh.differentiableAt
    have heq := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) hV
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u)
    rw [ContinuousLinearEquiv.symm_apply_apply] at heq
    have hderiv : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    have hfd : fderiv ℝ (mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2)) x
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u) =
        tangentSpaceCastModel 𝓘(ℝ, ℝ) x (Real.cosh x • u) := by
      rw [hgrad_eq]
      change fderiv ℝ Real.sinh x (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u) =
        Real.cosh x * (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u)
      rw [hderiv.hasFDerivAt.fderiv]
      exact mul_comm _ _
    rw [hfd] at heq
    exact (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective heq
  rw [hessian_def, hcov, real_inner_smul_left]

private lemma laplaceBeltrami_coshSubHalf (x : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) (fun t : ℝ ↦ Real.cosh t - 1 / 2) x = Real.cosh x := by
  rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hessian_coshSubHalf x)]
  simp

/-- Genuine non-Ricci-flat, non-constant-warping PNDP-manifold (`arXiv:2102.09240`, line 517):
`(ℝ × ℍ²) ×_{cosh x} (ℝ¹ + E)` with `B' = ℝ`, `B̃ = UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`
(`Ric_{B̃} = -g_{B̃}`), `F = DerivedFlatFiber.symmetric 1 zero_lt_one` (`d = 1`, `rank(E) = 2`),
`f₁(x) = cosh x - 1/2 > 0`, `f₂(y) = 1/2 > 0` (`f(x, y) = cosh x`), and `lam = -1 ≠ 0` is a
symmetric `(3, -1)`-PNDP-manifold of positive virtual dimension `3 - 1 = 2 > 0` (`Type II`) with
strictly non-constant warping function `f`. -/
theorem nonRicciFlat_nonConstWarping_pndpManifold :
    let F := DerivedFlatFiber.symmetric 1 zero_lt_one
    let E₂ := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
    let I₂ := 𝓘(ℝ, E₂)
    let BTilde := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let f₁ : ℝ → ℝ := fun x ↦ Real.cosh x - 1 / 2
    let f₂ : BTilde → ℝ := fun _ ↦ 1 / 2
    let _ : RiemannianBundle (fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q) :=
      instRiemannianBundleProd
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod I₂) ∞ (ℝ × E₂)
        (fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q) :=
      instIsContMDiffRiemannianBundleProd
    let gBase : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod I₂) ∞ (ℝ × E₂)
        (fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q) :=
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    let gF : ContMDiffRiemannianMetric 𝓘(ℝ, F.Carrier) ∞ F.Carrier
        (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z) :=
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    let hf_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I₂) 𝓘(ℝ) ∞
        (fun q : ℝ × BTilde ↦ f₁ q.1 + f₂ q.2) :=
      ((contMDiff_iff_contDiff.mpr ((Real.contDiff_cosh (n := ∞)).sub contDiff_const)).comp
        contMDiff_fst).add contMDiff_const
    let hf_ne : ∀ q : ℝ × BTilde, f₁ q.1 + f₂ q.2 ≠ 0 :=
      fun q ↦ by dsimp [f₁, f₂]; linarith [Real.one_le_cosh q.1]
    let gW := gBase.warpedProdTangentSpace (fun q : ℝ × BTilde ↦ f₁ q.1 + f₂ q.2)
      hf_smooth hf_ne gF
    let _ : RiemannianBundle (fun r : (ℝ × BTilde) × F.Carrier ↦
        TangentSpace ((𝓘(ℝ, ℝ).prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gW.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle ((𝓘(ℝ, ℝ).prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
        ((ℝ × E₂) × F.Carrier)
        (fun r : (ℝ × BTilde) × F.Carrier ↦
          TangentSpace ((𝓘(ℝ, ℝ).prod I₂).prod 𝓘(ℝ, F.Carrier)) r) := by
      refine (isWarpedProduct_of_eq hf_ne ?_).isContMDiffRiemannianBundle hf_smooth
      refine (gBase.warpedProdTangentSpace_toRiemannianMetric _ hf_smooth hf_ne gF).trans ?_
      congr 1
      · rcases h₁ : (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
            (IB := 𝓘(ℝ, ℝ).prod I₂) (n := ∞) (F := ℝ × E₂)
            (V := fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q)).toRiemannianMetric
          with ⟨i₁, _, _, _, _⟩
        rcases h₂ : (RiemannianBundle.g :
            RiemannianMetric (fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q))
          with ⟨i₂, _, _, _, _⟩
        have hi : i₁ = i₂ := by
          funext q; ext v w
          exact (congrArg (fun m ↦ m.inner q v w) h₁.symm).trans
            ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
              (IB := 𝓘(ℝ, ℝ).prod I₂) (n := ∞) (F := ℝ × E₂) q v w).trans
              (congrArg (fun m ↦ m.inner q v w) h₂))
        subst hi
        rfl
      · rcases h₁ : (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
            (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier)
            (V := fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z)).toRiemannianMetric
          with ⟨i₁, _, _, _, _⟩
        rcases h₂ : (RiemannianBundle.g :
            RiemannianMetric (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
          with ⟨i₂, _, _, _, _⟩
        have hi : i₁ = i₂ := by
          funext z; ext v w
          exact (congrArg (fun m ↦ m.inner z v w) h₁.symm).trans
            ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
              (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier) z v w).trans
              (congrArg (fun m ↦ m.inner z v w) h₂))
        subst hi
        rfl
    let y₀ : BTilde := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)
    IsSymmetricPNDPManifold 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) ∧
    (-1 : ℝ) ≠ 0 ∧
    IsPNDPSystem 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) ∧
    IsPNDPScalarPositiveDimSystem 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) ∧
    F.totalVirtualDim 3 = 2 ∧
    (0 : ℤ) < F.totalVirtualDim 3 ∧
    classifyPNDP 3 F.baseDim = .typeII_positive ∧
    f₁ 0 + f₂ y₀ ≠ f₁ 1 + f₂ y₀ := by
  intro F E₂ I₂ BTilde f₁ f₂ _ _ gBase gF hf_smooth hf_ne gW _ _ y₀
  have hw : IsWarpedProduct (𝓘(ℝ, ℝ).prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : ℝ × BTilde ↦ f₁ q.1 + f₂ q.2) := by
    refine isWarpedProduct_of_eq hf_ne ?_
    refine (gBase.warpedProdTangentSpace_toRiemannianMetric _ hf_smooth hf_ne gF).trans ?_
    congr 1
    · rcases h₁ : (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := 𝓘(ℝ, ℝ).prod I₂) (n := ∞) (F := ℝ × E₂)
          (V := fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q)).toRiemannianMetric
        with ⟨i₁, _, _, _, _⟩
      rcases h₂ : (RiemannianBundle.g :
          RiemannianMetric (fun q : ℝ × BTilde ↦ TangentSpace (𝓘(ℝ, ℝ).prod I₂) q))
        with ⟨i₂, _, _, _, _⟩
      have hi : i₁ = i₂ := by
        funext q; ext v w
        exact (congrArg (fun m ↦ m.inner q v w) h₁.symm).trans
          ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
            (IB := 𝓘(ℝ, ℝ).prod I₂) (n := ∞) (F := ℝ × E₂) q v w).trans
            (congrArg (fun m ↦ m.inner q v w) h₂))
      subst hi
      rfl
    · rcases h₁ : (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier)
          (V := fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z)).toRiemannianMetric
        with ⟨i₁, _, _, _, _⟩
      rcases h₂ : (RiemannianBundle.g :
          RiemannianMetric (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
        with ⟨i₂, _, _, _, _⟩
      have hi : i₁ = i₂ := by
        funext z; ext v w
        exact (congrArg (fun m ↦ m.inner z v w) h₁.symm).trans
          ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
            (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier) z v w).trans
            (congrArg (fun m ↦ m.inner z v w) h₂))
      subst hi
      rfl
  have hf₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f₁ :=
    contMDiff_iff_contDiff.mpr ((Real.contDiff_cosh (n := ∞)).sub contDiff_const)
  have hf₂ : ContMDiff I₂ 𝓘(ℝ) ∞ f₂ := contMDiff_const
  have hf₁_pos : ∀ x : ℝ, 0 < f₁ x := fun x ↦ by dsimp [f₁]; linarith [Real.one_le_cosh x]
  have hf₂_pos : ∀ y : BTilde, 0 < f₂ y := fun _ ↦ by dsimp [f₂]; norm_num
  have hein₂ : IsEinsteinWithConst I₂ BTilde (-1) := by
    rw [isEinsteinWithConst_iff]
    intro y u v
    rw [TauCeti.UpperHalfSpace.ricciTensor_eq, finrank_euclideanSpace_fin,
      TauCeti.UpperHalfSpace.inner_def y u v, WithLp.prod_inner_apply]
    simp
  have hd_eq : F.baseDim = 1 := by simp [F]
  have hsys : IsPNDPSystem 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) := by
    rw [isPNDPSystem_iff]
    refine ⟨?_, ?_, hein₂, F.isEinsteinWithConst_zero, ?_⟩
    · intro p u₁ v₁
      rw [ricciTensor_leviCivitaConnection_model_space, hessian_coshSubHalf, hd_eq]
      dsimp [f₁, f₂]
      have hcosh : 0 < Real.cosh p.1 := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh p.1)
      have hsum : Real.cosh p.1 - 1 / 2 + 1 / 2 = Real.cosh p.1 := by ring
      rw [hsum]
      field_simp
      ring
    · intro y u₂ v₂
      rw [hessian_def, mgradient_const]
      simp
    · intro p
      rw [laplaceBeltrami_coshSubHalf, hd_eq]
      dsimp [f₁, f₂]
      ring
  have hpndp : IsPNDPManifold 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) :=
    (isPNDPManifold_iff_system 𝓘(ℝ, ℝ) I₂ ℝ BTilde F hf₁ hf₂ hf₁_pos hf₂_pos hw
      (by simp [F])).mpr hsys
  have hsc : IsPNDPScalarPositiveDimSystem 𝓘(ℝ, ℝ) I₂ ℝ BTilde F f₁ f₂ (-1) :=
    isPNDPScalarPositiveDimSystem_of_isPNDPSystem (hf₁.mdifferentiable (by simp))
      (fun p ↦ add_pos (hf₁_pos p.1) (hf₂_pos p.2)) (by simp [F]) hsys
  have hnonconst : f₁ 0 + f₂ y₀ ≠ f₁ 1 + f₂ y₀ := by
    dsimp [f₁, f₂]
    have h0 : Real.cosh 0 = 1 := Real.cosh_zero
    have h1 : 1 < Real.cosh 1 := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp)
      have hmul : 2 < Real.exp 1 + (Real.exp 1)⁻¹ := by
        field_simp
        nlinarith
      linarith
    linarith
  rw [isSymmetricPNDPManifold_iff]
  refine ⟨⟨by simp [F], hpndp⟩, by norm_num, hsys, hsc, by simp [F], by simp [F],
    by simp [F, classifyPNDP_def], hnonconst⟩

end NonRicciFlatExample

section StructuralProjections

open scoped TauCeti

/-- `Example 4` (`arXiv:2102.09240`, lines 401–404):
structural Type II desuspension projection for a `6`-factor `(6 - 3)`-PNDP-manifold
`((B'₁ × B'₂ × B'₃) × (B̃₄ × B̃₅ × B̃₆)) ×_f (ℝ³ + E)`: from `IsPNDPManifold`, the factor
`B̃ = B̃₄ × B̃₅ × B̃₆` is Einstein with the same constant `lam`, the total virtual dimension is
`6 - 3 = 3 > 0` (`Type II`), and `pndpTypeIIProjection` surjects onto `B̃`. -/
theorem example4_typeII_projection
    {E'₁ : Type*} [NormedAddCommGroup E'₁] [NormedSpace ℝ E'₁] [FiniteDimensional ℝ E'₁]
    {H'₁ : Type*} [TopologicalSpace H'₁] {I'₁ : ModelWithCorners ℝ E'₁ H'₁}
    {E'₂ : Type*} [NormedAddCommGroup E'₂] [NormedSpace ℝ E'₂] [FiniteDimensional ℝ E'₂]
    {H'₂ : Type*} [TopologicalSpace H'₂] {I'₂ : ModelWithCorners ℝ E'₂ H'₂}
    {E'₃ : Type*} [NormedAddCommGroup E'₃] [NormedSpace ℝ E'₃] [FiniteDimensional ℝ E'₃]
    {H'₃ : Type*} [TopologicalSpace H'₃] {I'₃ : ModelWithCorners ℝ E'₃ H'₃}
    {ETilde₄ : Type*} [NormedAddCommGroup ETilde₄] [NormedSpace ℝ ETilde₄]
    [FiniteDimensional ℝ ETilde₄]
    {HTilde₄ : Type*} [TopologicalSpace HTilde₄] {ITilde₄ : ModelWithCorners ℝ ETilde₄ HTilde₄}
    {ETilde₅ : Type*} [NormedAddCommGroup ETilde₅] [NormedSpace ℝ ETilde₅]
    [FiniteDimensional ℝ ETilde₅]
    {HTilde₅ : Type*} [TopologicalSpace HTilde₅] {ITilde₅ : ModelWithCorners ℝ ETilde₅ HTilde₅}
    {ETilde₆ : Type*} [NormedAddCommGroup ETilde₆] [NormedSpace ℝ ETilde₆]
    [FiniteDimensional ℝ ETilde₆]
    {HTilde₆ : Type*} [TopologicalSpace HTilde₆] {ITilde₆ : ModelWithCorners ℝ ETilde₆ HTilde₆}
    (B'₁ : Type*) [TopologicalSpace B'₁] [ChartedSpace H'₁ B'₁] [IsManifold I'₁ ∞ B'₁] [T2Space B'₁]
    [RiemannianBundle (fun x : B'₁ ↦ TangentSpace I'₁ x)] [Nonempty B'₁]
    (B'₂ : Type*) [TopologicalSpace B'₂] [ChartedSpace H'₂ B'₂] [IsManifold I'₂ ∞ B'₂] [T2Space B'₂]
    [RiemannianBundle (fun x : B'₂ ↦ TangentSpace I'₂ x)] [Nonempty B'₂]
    (B'₃ : Type*) [TopologicalSpace B'₃] [ChartedSpace H'₃ B'₃] [IsManifold I'₃ ∞ B'₃] [T2Space B'₃]
    [RiemannianBundle (fun x : B'₃ ↦ TangentSpace I'₃ x)] [Nonempty B'₃]
    (BTilde₄ : Type*) [TopologicalSpace BTilde₄] [ChartedSpace HTilde₄ BTilde₄]
    [IsManifold ITilde₄ ∞ BTilde₄] [T2Space BTilde₄]
    [RiemannianBundle (fun y : BTilde₄ ↦ TangentSpace ITilde₄ y)]
    [IsContMDiffRiemannianBundle ITilde₄ ∞ ETilde₄ (fun y : BTilde₄ ↦ TangentSpace ITilde₄ y)]
    (BTilde₅ : Type*) [TopologicalSpace BTilde₅] [ChartedSpace HTilde₅ BTilde₅]
    [IsManifold ITilde₅ ∞ BTilde₅] [T2Space BTilde₅]
    [RiemannianBundle (fun y : BTilde₅ ↦ TangentSpace ITilde₅ y)]
    [IsContMDiffRiemannianBundle ITilde₅ ∞ ETilde₅ (fun y : BTilde₅ ↦ TangentSpace ITilde₅ y)]
    (BTilde₆ : Type*) [TopologicalSpace BTilde₆] [ChartedSpace HTilde₆ BTilde₆]
    [IsManifold ITilde₆ ∞ BTilde₆] [T2Space BTilde₆]
    [RiemannianBundle (fun y : BTilde₆ ↦ TangentSpace ITilde₆ y)]
    [IsContMDiffRiemannianBundle ITilde₆ ∞ ETilde₆ (fun y : BTilde₆ ↦ TangentSpace ITilde₆ y)]
    [instTotRiem : RiemannianBundle (fun r :
      ((B'₁ × (B'₂ × B'₃)) × (BTilde₄ × (BTilde₅ × BTilde₆))) ×
        (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier ↦
      TangentSpace (((I'₁.prod (I'₂.prod I'₃)).prod (ITilde₄.prod (ITilde₅.prod ITilde₆))).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) r)]
    [instTotCont : IsContMDiffRiemannianBundle
      (((I'₁.prod (I'₂.prod I'₃)).prod (ITilde₄.prod (ITilde₅.prod ITilde₆))).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) ∞
      (((E'₁ × (E'₂ × E'₃)) × (ETilde₄ × (ETilde₅ × ETilde₆))) ×
        (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)
      (fun r : ((B'₁ × (B'₂ × B'₃)) × (BTilde₄ × (BTilde₅ × BTilde₆))) ×
          (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier ↦
        TangentSpace (((I'₁.prod (I'₂.prod I'₃)).prod (ITilde₄.prod (ITilde₅.prod ITilde₆))).prod
          𝓘(ℝ, (DerivedFlatFiber.symmetric 3 zero_lt_three).Carrier)) r)]
    (hdim : Module.finrank ℝ ((E'₁ × (E'₂ × E'₃)) × (ETilde₄ × (ETilde₅ × ETilde₆))) = 6)
    {f₁ : B'₁ × (B'₂ × B'₃) → ℝ} {f₂ : BTilde₄ × (BTilde₅ × BTilde₆) → ℝ} {lam : ℝ}
    (h : IsPNDPManifold (I'₁.prod (I'₂.prod I'₃)) (ITilde₄.prod (ITilde₅.prod ITilde₆))
      (B'₁ × (B'₂ × B'₃)) (BTilde₄ × (BTilde₅ × BTilde₆))
      (DerivedFlatFiber.symmetric 3 zero_lt_three) f₁ f₂ lam) :
    let F := DerivedFlatFiber.symmetric 3 zero_lt_three
    let n := Module.finrank ℝ ((E'₁ × (E'₂ × E'₃)) × (ETilde₄ × (ETilde₅ × ETilde₆)))
    IsEinsteinWithConst (ITilde₄.prod (ITilde₅.prod ITilde₆)) (BTilde₄ × (BTilde₅ × BTilde₆)) lam ∧
    F.totalVirtualDim n = 3 ∧
    classifyPNDP n F.baseDim = .typeII_positive ∧
    Function.Surjective (pndpTypeIIProjection
      (M₁ := B'₁ × (B'₂ × B'₃)) (M₂ := BTilde₄ × (BTilde₅ × BTilde₆))
      (F := F.Carrier)) := by
  intro F n
  rw [isPNDPManifold_iff] at h
  have hn : n = 6 := hdim
  refine ⟨h.2.2.2.2.2.1, ?_, ?_, pndpTypeIIProjection_surjective⟩
  · rw [hn]
    simp [F]
  · rw [hn]
    simp [F, classifyPNDP_def]

/-- `Example 5` (`arXiv:2102.09240`, lines 406–409):
structural Type II desuspension projection for a `4`-factor `(8 - 4)`-PNDP-manifold
`((B'₁ × B'₂) × (B̃₃ × B̃₄)) ×_f (ℝ⁴ + E)`: from `IsPNDPManifold`, the factor `B̃ = B̃₃ × B̃₄`
is Einstein with the same constant `lam`, the total virtual dimension is `8 - 4 = 4 > 0`
(`Type II`), and `pndpTypeIIProjection` surjects onto `B̃`. -/
theorem example5_typeII_projection
    {E'₁ : Type*} [NormedAddCommGroup E'₁] [NormedSpace ℝ E'₁] [FiniteDimensional ℝ E'₁]
    {H'₁ : Type*} [TopologicalSpace H'₁] {I'₁ : ModelWithCorners ℝ E'₁ H'₁}
    {E'₂ : Type*} [NormedAddCommGroup E'₂] [NormedSpace ℝ E'₂] [FiniteDimensional ℝ E'₂]
    {H'₂ : Type*} [TopologicalSpace H'₂] {I'₂ : ModelWithCorners ℝ E'₂ H'₂}
    {ETilde₃ : Type*} [NormedAddCommGroup ETilde₃] [NormedSpace ℝ ETilde₃]
    [FiniteDimensional ℝ ETilde₃]
    {HTilde₃ : Type*} [TopologicalSpace HTilde₃] {ITilde₃ : ModelWithCorners ℝ ETilde₃ HTilde₃}
    {ETilde₄ : Type*} [NormedAddCommGroup ETilde₄] [NormedSpace ℝ ETilde₄]
    [FiniteDimensional ℝ ETilde₄]
    {HTilde₄ : Type*} [TopologicalSpace HTilde₄] {ITilde₄ : ModelWithCorners ℝ ETilde₄ HTilde₄}
    (B'₁ : Type*) [TopologicalSpace B'₁] [ChartedSpace H'₁ B'₁] [IsManifold I'₁ ∞ B'₁] [T2Space B'₁]
    [RiemannianBundle (fun x : B'₁ ↦ TangentSpace I'₁ x)] [Nonempty B'₁]
    (B'₂ : Type*) [TopologicalSpace B'₂] [ChartedSpace H'₂ B'₂] [IsManifold I'₂ ∞ B'₂] [T2Space B'₂]
    [RiemannianBundle (fun x : B'₂ ↦ TangentSpace I'₂ x)] [Nonempty B'₂]
    (BTilde₃ : Type*) [TopologicalSpace BTilde₃] [ChartedSpace HTilde₃ BTilde₃]
    [IsManifold ITilde₃ ∞ BTilde₃] [T2Space BTilde₃]
    [RiemannianBundle (fun y : BTilde₃ ↦ TangentSpace ITilde₃ y)]
    [IsContMDiffRiemannianBundle ITilde₃ ∞ ETilde₃ (fun y : BTilde₃ ↦ TangentSpace ITilde₃ y)]
    (BTilde₄ : Type*) [TopologicalSpace BTilde₄] [ChartedSpace HTilde₄ BTilde₄]
    [IsManifold ITilde₄ ∞ BTilde₄] [T2Space BTilde₄]
    [RiemannianBundle (fun y : BTilde₄ ↦ TangentSpace ITilde₄ y)]
    [IsContMDiffRiemannianBundle ITilde₄ ∞ ETilde₄ (fun y : BTilde₄ ↦ TangentSpace ITilde₄ y)]
    [instTotRiem : RiemannianBundle (fun r :
      ((B'₁ × B'₂) × (BTilde₃ × BTilde₄)) ×
        (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier ↦
      TangentSpace (((I'₁.prod I'₂).prod (ITilde₃.prod ITilde₄)).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier)) r)]
    [instTotCont : IsContMDiffRiemannianBundle
      (((I'₁.prod I'₂).prod (ITilde₃.prod ITilde₄)).prod
        𝓘(ℝ, (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier)) ∞
      (((E'₁ × E'₂) × (ETilde₃ × ETilde₄)) ×
        (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier)
      (fun r : ((B'₁ × B'₂) × (BTilde₃ × BTilde₄)) ×
          (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier ↦
        TangentSpace (((I'₁.prod I'₂).prod (ITilde₃.prod ITilde₄)).prod
          𝓘(ℝ, (DerivedFlatFiber.symmetric 4 zero_lt_four).Carrier)) r)]
    (hdim : Module.finrank ℝ ((E'₁ × E'₂) × (ETilde₃ × ETilde₄)) = 8)
    {f₁ : B'₁ × B'₂ → ℝ} {f₂ : BTilde₃ × BTilde₄ → ℝ} {lam : ℝ}
    (h : IsPNDPManifold (I'₁.prod I'₂) (ITilde₃.prod ITilde₄)
      (B'₁ × B'₂) (BTilde₃ × BTilde₄)
      (DerivedFlatFiber.symmetric 4 zero_lt_four) f₁ f₂ lam) :
    let F := DerivedFlatFiber.symmetric 4 zero_lt_four
    let n := Module.finrank ℝ ((E'₁ × E'₂) × (ETilde₃ × ETilde₄))
    IsEinsteinWithConst (ITilde₃.prod ITilde₄) (BTilde₃ × BTilde₄) lam ∧
    F.totalVirtualDim n = 4 ∧
    classifyPNDP n F.baseDim = .typeII_positive ∧
    Function.Surjective (pndpTypeIIProjection
      (M₁ := B'₁ × B'₂) (M₂ := BTilde₃ × BTilde₄)
      (F := F.Carrier)) := by
  intro F n
  rw [isPNDPManifold_iff] at h
  have hn : n = 8 := hdim
  refine ⟨h.2.2.2.2.2.1, ?_, ?_, pndpTypeIIProjection_surjective⟩
  · rw [hn]
    simp [F]
  · rw [hn]
    simp [F, classifyPNDP_def]

end StructuralProjections

end Papers.arxiv_2102_09240
