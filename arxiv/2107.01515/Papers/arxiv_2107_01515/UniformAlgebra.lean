/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamu Hatori, "The Mazur–Ulam property for
   uniform algebras", arXiv:2107.01515, https://arxiv.org/abs/2107.01515, DOI:
   https://doi.org/10.4064/sm210703-11-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.FunctionAlgebra
public import Papers.arxiv_2107_01515.Defs

import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Uniform Algebras: Arens–Kelley and the Hausdorff Condition

This module formalizes the uniform-algebra characterizations needed for Osamu Hatori's proof of
the complex Mazur–Ulam property for uniform algebras (`arXiv:2107.01515`, `main.tex`).

## Main declarations

* `Papers.arxiv_2107_01515.toCarrierLIE`, `Papers.arxiv_2107_01515.evalDualA`: canonical
  isometric identification of a uniform algebra `A` with `A.carrier.toSubmodule` and point
  evaluation functionals on `A`.
* `Papers.arxiv_2107_01515.mem_extremePoints_dual_closedBall_one_uniformAlgebra_iff`,
  `Papers.arxiv_2107_01515.complexFaceAt_evalDualA_mem_maximalConvexSphereSubsets`,
  `Papers.arxiv_2107_01515.uniformAlgebra_complexExtremeDuals_eq`,
  `Papers.arxiv_2107_01515.uniformAlgebra_isComplexRepSet`: Arens–Kelley characterization of
  the extreme duals `Q` and representative set `P = {\delta_x : x \in \mathrm{Ch}(A)}`
  (`Example \ref{examp3}`, `main.tex:289-293`).
* `Papers.arxiv_2107_01515.uniformAlgebra_complexFaceAt_inter_nonempty`,
  `Papers.arxiv_2107_01515.uniformAlgebra_satisfiesHausdorffCondition`: non-empty intersection
  of slices at distinct Choquet boundary points and verification of the Hausdorff distance
  condition (`Example \ref{examp9}`, `main.tex:499-502`).

## Source correspondence

* Section 2 (`main.tex:289-293`, `Example \ref{examp3}`): `nonempty_of_nontrivial`,
  `evalDualA_injective`, `mem_extremePoints_dual_closedBall_one_uniformAlgebra_iff`,
  `complexFaceAt_evalDualA_mem_maximalConvexSphereSubsets`,
  `uniformAlgebra_complexExtremeDuals_eq`, `uniformAlgebra_isComplexRepSet`.
* Section 3 (`main.tex:499-502`, `Example \ref{examp9}`):
  `uniformAlgebra_complexFaceAt_inter_nonempty`, `uniformAlgebra_satisfiesHausdorffCondition`.

## Formalization notes

None for the uniform-algebra sections.
-/

public section

open Filter Metric Set Topology
open scoped ComplexOrder

namespace Papers.arxiv_2107_01515

section Helpers

private lemma openSegment_complex_eq_real {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x y : E) : openSegment ℂ x y = openSegment ℝ x y := by
  ext z
  simp only [openSegment, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ ?_, fun ⟨a, b, ha, hb, hab, h⟩ ↦ ?_⟩
  · rw [Complex.lt_def] at ha hb
    have ha' : (a.re : ℂ) = a := Complex.ext rfl ha.2
    have hb' : (b.re : ℂ) = b := Complex.ext rfl hb.2
    refine ⟨a.re, b.re, by simpa using ha.1, by simpa using hb.1,
      by exact_mod_cast congrArg Complex.re hab, ?_⟩
    rw [← h, ← Complex.coe_smul, ← Complex.coe_smul, ha', hb']
  · refine ⟨(a : ℂ), (b : ℂ), Complex.lt_def.mpr ⟨ha, rfl⟩, Complex.lt_def.mpr ⟨hb, rfl⟩,
      by exact_mod_cast hab, by simpa [Complex.coe_smul] using h⟩

private lemma extremePoints_complex_eq_real {E : Type*} [AddCommGroup E] [Module ℂ E]
    (s : Set E) : Set.extremePoints ℂ s = Set.extremePoints ℝ s := by
  ext x
  simp only [Set.extremePoints, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy z hz hseg ↦ ?_⟩
    rw [← openSegment_complex_eq_real] at hseg
    exact h hy hz hseg
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy z hz hseg ↦ ?_⟩
    rw [openSegment_complex_eq_real] at hseg
    exact h hy hz hseg

private lemma sphere_ne_zero {γ : sphere (0 : ℂ) 1} : γ.1 ≠ 0 := by
  intro h0
  have hn : ‖γ.1‖ = 1 := mem_sphere_zero_iff_norm.mp γ.2
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private noncomputable def smulDualIso (γ : sphere (0 : ℂ) 1) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : StrongDual ℂ E ≃ₗᵢ[ℝ] StrongDual ℂ E where
  toFun φ := γ.1 • φ
  invFun φ := γ.1⁻¹ • φ
  left_inv φ := by dsimp only; rw [smul_smul, inv_mul_cancel₀ sphere_ne_zero, one_smul]
  right_inv φ := by dsimp only; rw [smul_smul, mul_inv_cancel₀ sphere_ne_zero, one_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' r φ := by
    change γ.1 • ((r : ℝ) • φ) = (r : ℝ) • (γ.1 • φ)
    rw [smul_comm]
  norm_map' φ := by
    change ‖γ.1 • φ‖ = ‖φ‖
    rw [norm_smul, mem_sphere_zero_iff_norm.mp γ.2, one_mul]

private lemma smul_mem_extremePoints_dual_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {γ : sphere (0 : ℂ) 1} {φ : StrongDual ℂ E} :
    γ.1 • φ ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ E) 1) ↔
      φ ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ E) 1) := by
  rw [extremePoints_complex_eq_real]
  exact (smulDualIso γ E).mem_extremePoints_closedBall_iff

private lemma smul_complexFaceAt_mem_maximalConvexSphereSubsets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : StrongDual ℂ E} (γ : sphere (0 : ℂ) 1)
    (hp : complexFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets E) :
    complexFaceAt (γ.1 • p) 1 ∈ NormedSpace.maximalConvexSphereSubsets E := by
  have hγ_norm : ‖γ.1‖ = 1 := mem_sphere_zero_iff_norm.mp γ.2
  have hγ_ne : γ.1 ≠ 0 := sphere_ne_zero
  have hmem : ∀ a : E, a ∈ complexFaceAt (γ.1 • p) 1 ↔ γ.1 • a ∈ complexFaceAt p 1 := fun a ↦ by
    simp only [mem_complexFaceAt_iff, mem_sphere_zero_iff_norm, norm_smul, hγ_norm, one_mul,
      smul_apply, smul_eq_mul, map_smul]
  rw [NormedSpace.mem_maximalConvexSphereSubsets_iff] at hp ⊢
  refine ⟨?_, fun _ hx ↦ (mem_complexFaceAt_iff.mp hx).1, fun G hGconv hGsph hsub ↦ ?_⟩
  · rintro a ha b hb r s hr hs hrs
    rw [hmem, smul_add, smul_comm γ.1 r a, smul_comm γ.1 s b]
    exact hp.1 ((hmem a).mp ha) ((hmem b).mp hb) hr hs hrs
  · let G' : Set E := (γ.1 • ·) '' G
    have hG'conv : Convex ℝ G' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r s hr hs hrs
      refine ⟨r • a + s • b, hGconv ha hb hr hs hrs, ?_⟩
      dsimp only; rw [smul_add, smul_comm γ.1 r a, smul_comm γ.1 s b]
    have hG'sph : G' ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨a, ha, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, hγ_norm, one_mul]
      exact mem_sphere_zero_iff_norm.mp (hGsph ha)
    have hpG' : complexFaceAt p 1 ⊆ G' := by
      intro a ha
      refine ⟨γ.1⁻¹ • a, hsub ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hγ_ne, one_smul]⟩
      rw [hmem, smul_smul, mul_inv_cancel₀ hγ_ne, one_smul]
      exact ha
    have heq : G' = complexFaceAt p 1 := hp.2.2 G' hG'conv hG'sph hpG'
    ext a
    exact ⟨fun haG ↦ (hmem a).mpr (heq ▸ ⟨a, haG, rfl⟩), fun ha ↦ hsub ha⟩

end Helpers

section Bridge

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- If a Banach function algebra `A` on `X` is nontrivial, then `X` is nonempty. -/
theorem nonempty_of_nontrivial (A : BanachFunctionAlgebra X) [Nontrivial A] : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  have : Subsingleton C(X, ℂ) := inferInstance
  exact one_ne_zero (A.toContinuousMap_injective (Subsingleton.elim _ _))

omit [T2Space X] in
private lemma norm_one_continuousMap [Nonempty X] : ‖(1 : C(X, ℂ))‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) ?_
  calc
    (1 : ℝ) = ‖(1 : C(X, ℂ)) (Classical.arbitrary X)‖ := by simp
    _ ≤ ‖(1 : C(X, ℂ))‖ := ContinuousMap.norm_coe_le_norm (1 : C(X, ℂ)) _

/-- The multiplicative identity of a nontrivial uniform algebra has norm `1`. -/
theorem norm_one_uniformAlgebra (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    [Nontrivial A] : ‖(1 : A)‖ = 1 := by
  have _ : Nonempty X := nonempty_of_nontrivial A
  rw [hA 1, map_one]
  exact norm_one_continuousMap

/-- Canonical `ℂ`-linear isometric equivalence between a uniform algebra `A` and its underlying
subalgebra `A.carrier.toSubmodule` equipped with the supremum norm on `C(X, ℂ)`. -/
noncomputable def toCarrierLIE (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    A ≃ₗᵢ[ℂ] A.carrier.toSubmodule where
  toFun f := ⟨f.val.1, f.val.2⟩
  invFun g := ⟨⟨g.1, g.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (hA f).symm

/-- Definitional unfolding of `toCarrierLIE`. -/
theorem toCarrierLIE_def (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    toCarrierLIE A hA =
      { toFun := fun f ↦ ⟨f.val.1, f.val.2⟩
        invFun := fun g ↦ ⟨⟨g.1, g.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun f ↦ (hA f).symm } := by
  rfl

/-- Application of `toCarrierLIE` sends `f` to `A.toContinuousMap f` in `C(X, ℂ)`. -/
@[simp, grind =]
theorem toCarrierLIE_apply (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (f : A) :
    (toCarrierLIE A hA f : C(X, ℂ)) = A.toContinuousMap f := by
  rfl

/-- Inverse application of `toCarrierLIE`. -/
theorem toCarrierLIE_symm_apply (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (g : A.carrier.toSubmodule) :
    A.toContinuousMap ((toCarrierLIE A hA).symm g) = (g : C(X, ℂ)) := by
  rfl

/-- Point evaluation at `x : X` on a uniform algebra `A` as a continuous complex-linear
functional `StrongDual ℂ A`. -/
noncomputable def evalDualA (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (x : X) :
    StrongDual ℂ A :=
  (A.evalDual x).comp (toCarrierLIE A hA).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `evalDualA`. -/
theorem evalDualA_def (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (x : X) :
    evalDualA A hA x =
      (A.evalDual x).comp (toCarrierLIE A hA).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Point evaluation functional `evalDualA A hA x` evaluates `f` at `x`. -/
@[simp, grind =]
theorem evalDualA_apply (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (x : X)
    (f : A) : evalDualA A hA x f = A.toContinuousMap f x := by
  rfl

/-- The operator norm of `evalDualA A hA x` is at most `1`. -/
theorem norm_evalDualA_le_one (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (x : X) :
    ‖evalDualA A hA x‖ ≤ 1 := by
  rw [evalDualA_def]
  exact (A.evalDual x).opNorm_comp_linearIsometryEquiv (toCarrierLIE A hA) ▸
    A.norm_evalDual_le_one x

/-- Point evaluation `evalDualA A hA x` lies in the dual closed unit ball. -/
theorem evalDualA_mem_closedBall (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (x : X) : evalDualA A hA x ∈ closedBall (0 : StrongDual ℂ A) 1 := by
  simp only [mem_closedBall, dist_zero_right]
  exact norm_evalDualA_le_one A hA x

/-- The operator norm of `evalDualA A hA x` is `1` when `A` is nontrivial. -/
theorem norm_evalDualA_eq_one (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    [Nontrivial A] (x : X) : ‖evalDualA A hA x‖ = 1 := by
  refine le_antisymm (norm_evalDualA_le_one A hA x) ?_
  have h1 : ‖(1 : A)‖ = 1 := norm_one_uniformAlgebra A hA
  calc
    (1 : ℝ) = ‖evalDualA A hA x 1‖ := by simp
    _ ≤ ‖evalDualA A hA x‖ * ‖(1 : A)‖ := (evalDualA A hA x).le_opNorm 1
    _ = ‖evalDualA A hA x‖ := by rw [h1, mul_one]

/-- Point evaluation functionals on a uniform algebra separate points of `X`. -/
theorem evalDualA_injective (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    Function.Injective (evalDualA A hA) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, hfA, hfne⟩ := A.separatesPoints x y hne
  have hval := congrArg (fun φ : StrongDual ℂ A ↦ φ ⟨⟨f, hfA⟩⟩) hxy
  simp only [evalDualA_apply, BanachFunctionAlgebra.toContinuousMap_mk] at hval
  exact hfne hval

/-- Point evaluation `evalDualA A hA x` is an extreme point of the dual closed unit ball if and
only if `x` belongs to the Choquet boundary of `A`. -/
theorem evalDualA_mem_extremePoints_iff (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (x : X) :
    evalDualA A hA x ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ A) 1) ↔
      x ∈ A.choquetBoundary := by
  let e : StrongDual ℂ A.carrier.toSubmodule ≃ₗᵢ[ℝ] StrongDual ℂ A :=
    (toCarrierLIE A hA).dualReal
  have he : e (A.evalDual x) = evalDualA A hA x := by
    ext f
    rw [LinearIsometryEquiv.dualReal_apply, evalDualA_apply, BanachFunctionAlgebra.evalDual_apply,
      toCarrierLIE_apply]
  rw [BanachFunctionAlgebra.mem_choquetBoundary_iff, extremePoints_complex_eq_real,
    extremePoints_complex_eq_real, ← he, e.mem_extremePoints_closedBall_iff]

end Bridge

section ArensKelley

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Characterization of extreme points of the dual closed unit ball of a nontrivial uniform
algebra as unimodular multiples of Choquet boundary point evaluations. -/
theorem mem_extremePoints_dual_closedBall_one_uniformAlgebra_iff
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    {p : StrongDual ℂ A} :
    p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ A) 1) ↔
      ∃ x ∈ A.choquetBoundary, ∃ γ : sphere (0 : ℂ) 1, p = γ.1 • evalDualA A hA x := by
  constructor
  · intro hp
    have _ : Nonempty X := nonempty_of_nontrivial A
    have _ : LocallyConvexSpace ℝ (WeakDual ℂ C(X, ℂ)) := WeakBilin.locallyConvexSpace
    let e := toCarrierLIE A hA
    let q : StrongDual ℂ A.carrier.toSubmodule := e.dualReal.symm p
    have hp_real : p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℂ A) 1) := by
      rwa [← extremePoints_complex_eq_real]
    have hq_ext :
        q ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1) :=
      (e.dualReal.symm.mem_extremePoints_closedBall_iff).mpr hp_real
    have hq_norm : ‖q‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hq_ext.1
    obtain ⟨Φ₀, hΦ₀_ext, hΦ₀_norm⟩ := exists_extension_norm_eq A.carrier.toSubmodule q
    let S : Set (WeakDual ℂ C(X, ℂ)) :=
      {Φ : WeakDual ℂ C(X, ℂ) |
        WeakDual.toStrongDual Φ ∈ closedBall (0 : StrongDual ℂ C(X, ℂ)) 1 ∧
        ∀ f : A.carrier.toSubmodule, Φ (f : C(X, ℂ)) = q f}
    have hS_ne : S.Nonempty := ⟨WeakDual.toStrongDual.symm Φ₀,
      by simp only [mem_closedBall, dist_zero_right, LinearEquiv.apply_symm_apply]
         exact hΦ₀_norm.le.trans hq_norm, fun f ↦ hΦ₀_ext f⟩
    have hS_comp : IsCompact S := by
      have hclosed : IsClosed {Φ : WeakDual ℂ C(X, ℂ) |
          ∀ f : A.carrier.toSubmodule, Φ (f : C(X, ℂ)) = q f} := by
        rw [show {Φ : WeakDual ℂ C(X, ℂ) | ∀ f : A.carrier.toSubmodule, Φ (f : C(X, ℂ)) = q f} =
          ⋂ f : A.carrier.toSubmodule, {Φ : WeakDual ℂ C(X, ℂ) | Φ (f : C(X, ℂ)) = q f} by
          ext Φ; simp]
        exact isClosed_iInter fun f ↦ isClosed_eq (WeakDual.eval_continuous _) continuous_const
      have hball := WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(X, ℂ)) 1
      exact hball.of_isClosed_subset (hball.isClosed.inter hclosed) fun _ h ↦ h.1
    obtain ⟨Φ, hΦ_ext⟩ := hS_comp.extremePoints_nonempty hS_ne
    let Ψ : StrongDual ℂ C(X, ℂ) := WeakDual.toStrongDual Φ
    have hΨ_ext : Ψ ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℂ C(X, ℂ)) 1) := by
      have hsub_ball : ∀ Ψ' ∈ closedBall (0 : StrongDual ℂ C(X, ℂ)) 1,
          Ψ'.comp A.carrier.toSubmodule.subtypeL ∈
            closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1 := by
        intro Ψ' hΨ'
        have hΨ'_norm : ‖Ψ'‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hΨ'
        simp only [mem_closedBall, dist_zero_right]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
          calc
            ‖(Ψ'.comp A.carrier.toSubmodule.subtypeL) f‖ = ‖Ψ' (f : C(X, ℂ))‖ := rfl
            _ ≤ ‖Ψ'‖ * ‖(f : C(X, ℂ))‖ := Ψ'.le_opNorm _
            _ ≤ 1 * ‖f‖ := mul_le_mul hΨ'_norm le_rfl (norm_nonneg _) zero_le_one
      refine ⟨hΦ_ext.1.1, fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      let q₁ : StrongDual ℂ A.carrier.toSubmodule := Ψ₁.comp A.carrier.toSubmodule.subtypeL
      let q₂ : StrongDual ℂ A.carrier.toSubmodule := Ψ₂.comp A.carrier.toSubmodule.subtypeL
      have hq_seg : q ∈ openSegment ℝ q₁ q₂ := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        ext f
        have hval := congrArg (fun φ : StrongDual ℂ C(X, ℂ) ↦ φ (f : C(X, ℂ))) hcomb
        change a * Ψ₁ (f : C(X, ℂ)) + b * Ψ₂ (f : C(X, ℂ)) = Ψ (f : C(X, ℂ)) at hval
        change a * Ψ₁ (f : C(X, ℂ)) + b * Ψ₂ (f : C(X, ℂ)) = q f
        exact hval.trans (hΦ_ext.1.2 f)
      have hq₁_eq : q₁ = q := hq_ext.2 (hsub_ball Ψ₁ hΨ₁) (hsub_ball Ψ₂ hΨ₂) hq_seg
      have hq₂_eq : q₂ = q :=
        hq_ext.2 (hsub_ball Ψ₂ hΨ₂) (hsub_ball Ψ₁ hΨ₁) (openSegment_symm ℝ q₁ q₂ ▸ hq_seg)
      have h1S : WeakDual.toStrongDual.symm Ψ₁ ∈ S :=
        ⟨by simpa using hΨ₁, fun f ↦ congrArg (fun φ : StrongDual ℂ _ ↦ φ f) hq₁_eq⟩
      have h2S : WeakDual.toStrongDual.symm Ψ₂ ∈ S :=
        ⟨by simpa using hΨ₂, fun f ↦ congrArg (fun φ : StrongDual ℂ _ ↦ φ f) hq₂_eq⟩
      have hseg' : Φ ∈ openSegment ℝ (WeakDual.toStrongDual.symm Ψ₁)
          (WeakDual.toStrongDual.symm Ψ₂) := by
        refine ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective ?_⟩
        ext f
        exact congrArg (fun φ : StrongDual ℂ C(X, ℂ) ↦ φ f) hcomb
      exact WeakDual.toStrongDual.symm.injective (hΦ_ext.2 h1S h2S hseg')
    obtain ⟨x, γ, hγ, hΨ_eq⟩ := ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mp hΨ_ext
    let γs : sphere (0 : ℂ) 1 := ⟨γ, mem_sphere_zero_iff_norm.mpr hγ⟩
    have hq_eq : q = γs.1 • A.evalDual x := by
      ext f
      have hΦf : Φ (f : C(X, ℂ)) = Ψ (f : C(X, ℂ)) := rfl
      rw [← hΦ_ext.1.2 f, hΦf, hΨ_eq, smul_apply, ContinuousMap.evalCLM_apply]
      rfl
    have hp_eq : p = γs.1 • evalDualA A hA x := by
      ext f
      calc
        p f = (e.dualReal q) f := by simp [q]
        _ = q (e f) := rfl
        _ = (γs.1 • evalDualA A hA x) f := by
            rw [hq_eq]
            simp only [smul_apply, smul_eq_mul, evalDualA_apply,
              BanachFunctionAlgebra.evalDual_apply, toCarrierLIE_apply, e]
    have hx_choquet : x ∈ A.choquetBoundary := by
      rw [← evalDualA_mem_extremePoints_iff A hA x, ← smul_mem_extremePoints_dual_iff (γ := γs),
        ← hp_eq]
      exact hp
    exact ⟨x, hx_choquet, γs, hp_eq⟩
  · rintro ⟨x, hx, γ, rfl⟩
    rw [smul_mem_extremePoints_dual_iff, evalDualA_mem_extremePoints_iff]
    exact hx

/-- For any Choquet boundary point `x` of a nontrivial uniform algebra `A`, the slice
`complexFaceAt (evalDualA A hA x) 1` is a maximal convex subset of the unit sphere `S(A)`. -/
theorem complexFaceAt_evalDualA_mem_maximalConvexSphereSubsets
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    {x : X} (hx : x ∈ A.choquetBoundary) :
    complexFaceAt (evalDualA A hA x) 1 ∈ NormedSpace.maximalConvexSphereSubsets A := by
  have _ : Nonempty X := nonempty_of_nontrivial A
  have hx_sb : x ∈ A.strongBoundary := by rw [hA.strongBoundary_eq_choquetBoundary]; exact hx
  rw [NormedSpace.mem_maximalConvexSphereSubsets_iff]
  refine ⟨?_, fun _ h ↦ (mem_complexFaceAt_iff.mp h).1, fun G hGconv hGsph hsub ↦ ?_⟩
  · rw [complexFaceAt_def]
    exact NormedSpace.convex_sphere_inter_dual_eq_one_complex (norm_evalDualA_le_one A hA x)
  · refine subset_antisymm (fun g hgG ↦ ?_) hsub
    rw [mem_complexFaceAt_iff]
    refine ⟨hGsph hgG, ?_⟩
    have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp (hGsph hgG)
    have hmap_norm : ‖A.toContinuousMap g‖ = 1 := (hA g).symm.trans hg_norm
    set z : ℂ := A.toContinuousMap g x
    rw [evalDualA_apply]
    change z = 1
    by_contra hz
    have hz_norm : ‖z‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm (A.toContinuousMap g) x).trans_eq hmap_norm
    have hz_re_lt : z.re < 1 := by
      refine lt_of_le_of_ne ((Complex.re_le_norm z).trans hz_norm) fun hre ↦ hz ?_
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rw [Complex.sq_norm, Complex.normSq_apply, hre] at hsq
      exact Complex.ext hre (by simp at hsq ⊢; nlinarith [sq_nonneg z.im])
    have h1pz_lt : ‖1 + z‖ < 2 := by
      have hnz : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        linarith [sq z.re, sq z.im]
      have hsq : ‖1 + z‖ ^ 2 < 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        nlinarith
      nlinarith [norm_nonneg (1 + z)]
    set δ : ℝ := (2 - ‖1 + z‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let U : Set X := {y : X | ‖A.toContinuousMap g y - z‖ < δ}
    have hU_open : IsOpen U :=
      isOpen_lt ((A.toContinuousMap g).continuous.sub continuous_const).norm continuous_const
    have hxU : x ∈ U := by simpa [U, z] using hδ_pos
    obtain ⟨v, hvx, hv_norm, hv_out⟩ :=
      (A.mem_strongBoundary_iff x).mp hx_sb U (hU_open.mem_nhds hxU) (1 / 2) (by norm_num)
    have hv_mem : v ∈ complexFaceAt (evalDualA A hA x) 1 := by
      rw [mem_complexFaceAt_iff]
      exact ⟨by rw [mem_sphere_zero_iff_norm, hA v, hv_norm],
        by simpa [evalDualA_apply] using hvx⟩
    have h1_mem : (1 : A) ∈ complexFaceAt (evalDualA A hA x) 1 := by
      rw [mem_complexFaceAt_iff]
      exact ⟨by rw [mem_sphere_zero_iff_norm]; exact norm_one_uniformAlgebra A hA, by simp⟩
    let m : A := (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • v
    have hmG : m ∈ G :=
      hGconv (hsub h1_mem) (hsub hv_mem) (by norm_num) (by norm_num) (by norm_num)
    let h : A := (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • g
    have hhG : h ∈ G := hGconv hmG hgG (by norm_num) (by norm_num) (by norm_num)
    have hh_norm : ‖A.toContinuousMap h‖ = 1 :=
      (hA h).symm.trans (mem_sphere_zero_iff_norm.mp (hGsph hhG))
    set b : ℝ := max (7 / 8 : ℝ) (1 - δ / 4)
    have hb_nonneg : 0 ≤ b := le_trans (by norm_num) (le_max_left _ _)
    have hb_lt : b < 1 := max_lt (by norm_num) (by linarith)
    have hh_le : ‖A.toContinuousMap h‖ ≤ b := by
      refine (ContinuousMap.norm_le _ hb_nonneg).mpr fun y ↦ ?_
      have hgy_le : ‖A.toContinuousMap g y‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm (A.toContinuousMap g) y).trans_eq hmap_norm
      have hvy_le : ‖A.toContinuousMap v y‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm (A.toContinuousMap v) y).trans_eq hv_norm
      have hhy : A.toContinuousMap h y =
          (1 / 4 : ℂ) * 1 + (1 / 4 : ℂ) * A.toContinuousMap v y +
            (1 / 2 : ℂ) * A.toContinuousMap g y := by
        have hmap_rsmul : ∀ (r : ℝ) (a : A),
            A.toContinuousMap (r • a) y = (r : ℂ) * A.toContinuousMap a y := fun _ _ ↦ rfl
        simp only [h, m, map_add, hmap_rsmul, map_one, ContinuousMap.add_apply,
          ContinuousMap.one_apply]
        push_cast; ring
      by_cases hyU : y ∈ U
      · have hyU' : ‖A.toContinuousMap g y - z‖ < δ := hyU
        have h1g : ‖1 + A.toContinuousMap g y‖ ≤ ‖1 + z‖ + δ := by
          rw [show 1 + A.toContinuousMap g y = (1 + z) + (A.toContinuousMap g y - z) by ring]
          exact (norm_add_le _ _).trans (add_le_add le_rfl hyU'.le)
        have hvg : ‖A.toContinuousMap v y + A.toContinuousMap g y‖ ≤ 2 :=
          (norm_add_le _ _).trans (by linarith)
        rw [hhy, show (1 / 4 : ℂ) * 1 + (1 / 4 : ℂ) * A.toContinuousMap v y +
          (1 / 2 : ℂ) * A.toContinuousMap g y = (1 / 4 : ℂ) * (1 + A.toContinuousMap g y) +
            (1 / 4 : ℂ) * (A.toContinuousMap v y + A.toContinuousMap g y) by ring]
        calc
          ‖(1 / 4 : ℂ) * (1 + A.toContinuousMap g y) +
              (1 / 4 : ℂ) * (A.toContinuousMap v y + A.toContinuousMap g y)‖
              ≤ (1 / 4 : ℝ) * ‖1 + A.toContinuousMap g y‖ +
                (1 / 4 : ℝ) * ‖A.toContinuousMap v y + A.toContinuousMap g y‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
              · rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
          _ ≤ (1 / 4 : ℝ) * (‖1 + z‖ + δ) + (1 / 4 : ℝ) * 2 := by linarith
          _ = 1 - δ / 4 := by dsimp [δ]; ring
          _ ≤ b := le_max_right _ _
      · have hvy_out : ‖A.toContinuousMap v y‖ ≤ 1 / 2 := hv_out y hyU
        rw [hhy]
        calc
          ‖(1 / 4 : ℂ) * 1 + (1 / 4 : ℂ) * A.toContinuousMap v y +
              (1 / 2 : ℂ) * A.toContinuousMap g y‖
              ≤ (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * ‖A.toContinuousMap v y‖ +
                (1 / 2 : ℝ) * ‖A.toContinuousMap g y‖ := by
              refine (norm_add_le _ _).trans (add_le_add
                ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
              · rw [norm_mul, norm_one, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
              · rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
              · rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          _ ≤ (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * 1 := by linarith
          _ = 7 / 8 := by norm_num
          _ ≤ b := le_max_left _ _
    linarith

/-- For a nontrivial uniform algebra `A`, the set `complexExtremeDuals A` of extreme duals
defining maximal convex unit-sphere subsets consists precisely of the unimodular multiples of
Choquet boundary point evaluations. -/
theorem uniformAlgebra_complexExtremeDuals_eq
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A] :
    complexExtremeDuals A =
      {p : StrongDual ℂ A | ∃ x ∈ A.choquetBoundary, ∃ γ : sphere (0 : ℂ) 1,
        p = γ.1 • evalDualA A hA x} := by
  ext p
  rw [mem_complexExtremeDuals_iff, mem_extremePoints_dual_closedBall_one_uniformAlgebra_iff A hA]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨x, hx, γ, hEq⟩ ↦ ⟨⟨x, hx, γ, hEq⟩, hEq ▸
    smul_complexFaceAt_mem_maximalConvexSphereSubsets γ
      (complexFaceAt_evalDualA_mem_maximalConvexSphereSubsets A hA hx)⟩⟩

private lemma eq_of_complexFaceAt_smul_evalDualA_eq
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    {x₁ x₂ : X} (hx₁ : x₁ ∈ A.choquetBoundary) (_hx₂ : x₂ ∈ A.choquetBoundary)
    {γ₁ γ₂ : sphere (0 : ℂ) 1}
    (hface : complexFaceAt (γ₁.1 • evalDualA A hA x₁) 1 =
      complexFaceAt (γ₂.1 • evalDualA A hA x₂) 1) :
    x₁ = x₂ ∧ γ₁ = γ₂ := by
  have _ : Nonempty X := nonempty_of_nontrivial A
  have hx12 : x₁ = x₂ := by
    by_contra hne
    have hx₁_sb : x₁ ∈ A.strongBoundary := by rw [hA.strongBoundary_eq_choquetBoundary]; exact hx₁
    obtain ⟨v, hvx₁, hv_norm, hv_out⟩ := (A.mem_strongBoundary_iff x₁).mp hx₁_sb
      ({x₂}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds (by simp [hne])) (1 / 2) (by norm_num)
    let f : A := γ₁.1⁻¹ • v
    have hf_norm : ‖f‖ = 1 := by
      rw [norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp γ₁.2, inv_one, one_mul, hA v, hv_norm]
    have hf_mem₁ : f ∈ complexFaceAt (γ₁.1 • evalDualA A hA x₁) 1 := by
      rw [mem_complexFaceAt_iff]
      refine ⟨mem_sphere_zero_iff_norm.mpr hf_norm, ?_⟩
      simp only [f, smul_apply, map_smul, smul_eq_mul, evalDualA_apply, hvx₁, mul_one]
      exact inv_mul_cancel₀ sphere_ne_zero
    rw [hface, mem_complexFaceAt_iff] at hf_mem₁
    have hnorm₂ := congrArg norm hf_mem₁.2
    simp only [f, smul_apply, map_smul, smul_eq_mul, evalDualA_apply, norm_mul, norm_inv,
      mem_sphere_zero_iff_norm.mp γ₁.2, mem_sphere_zero_iff_norm.mp γ₂.2, inv_one, one_mul,
      norm_one] at hnorm₂
    have hvx₂ : ‖A.toContinuousMap v x₂‖ ≤ 1 / 2 := hv_out x₂ (by simp)
    linarith
  subst hx12
  refine ⟨rfl, Subtype.ext ?_⟩
  have h1_mem : γ₁.1⁻¹ • (1 : A) ∈ complexFaceAt (γ₁.1 • evalDualA A hA x₁) 1 := by
    rw [mem_complexFaceAt_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp γ₁.2,
        inv_one, one_mul]
      exact norm_one_uniformAlgebra A hA
    · simp only [smul_apply, map_smul, evalDualA_apply, map_one, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ sphere_ne_zero
  rw [hface, mem_complexFaceAt_iff] at h1_mem
  have hval : γ₁.1⁻¹ * γ₂.1 = 1 := by
    simpa [smul_apply, map_smul, evalDualA_apply, map_one, ContinuousMap.one_apply, smul_eq_mul,
      mul_one] using h1_mem.2
  calc
    γ₁.1 = γ₁.1 * (γ₁.1⁻¹ * γ₂.1) := by rw [hval, mul_one]
    _ = γ₂.1 := by rw [← mul_assoc, mul_inv_cancel₀ sphere_ne_zero, one_mul]

/-- For a nontrivial uniform algebra `A`, the set of point evaluations at Choquet boundary points
forms a set of representatives for maximal convex unit-sphere subsets. -/
theorem uniformAlgebra_isComplexRepSet
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A] :
    IsComplexRepSet (evalDualA A hA '' A.choquetBoundary) := by
  rw [isComplexRepSet_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [uniformAlgebra_complexExtremeDuals_eq A hA]
    exact ⟨x, hx, ⟨1, by simp⟩, by simp⟩
  · rw [uniformAlgebra_complexExtremeDuals_eq A hA] at hq
    obtain ⟨x, hx, γ, rfl⟩ := hq
    refine ⟨⟨evalDualA A hA x, ⟨x, hx, rfl⟩⟩, (complexFaceEquiv_iff).mpr ⟨γ, rfl⟩, ?_⟩
    rintro ⟨_, ⟨x', hx', rfl⟩⟩ hEq
    obtain ⟨γ', hface⟩ := (complexFaceEquiv_iff).mp hEq
    obtain ⟨hx_eq, -⟩ := eq_of_complexFaceAt_smul_evalDualA_eq A hA hx hx' hface
    subst hx_eq
    rfl

end ArensKelley

section HausdorffCondition

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma exists_eval_one_zero (A : BanachFunctionAlgebra X) {x x' : X} (hne : x ≠ x') :
    ∃ w : A, A.toContinuousMap w x = 1 ∧ A.toContinuousMap w x' = 0 := by
  obtain ⟨g₀, hg₀, hne_g⟩ := A.separatesPoints x x' hne
  let g : A := ⟨⟨g₀, hg₀⟩⟩
  let c : ℂ := A.toContinuousMap g x - A.toContinuousMap g x'
  have hc : c ≠ 0 := sub_ne_zero.mpr hne_g
  refine ⟨c⁻¹ • (g - (A.toContinuousMap g x') • (1 : A)), ?_, ?_⟩
  · simp only [map_smul, map_sub, map_one, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hc
  · simp [sub_self]

private lemma face_step_nhd_bound
    {A : BanachFunctionAlgebra X} {n : ℕ} {x : X} {lam lam' : sphere (0 : ℂ) 1}
    {f f' u₁ w₁ uw₂ : A} {y : X}
    (hfx_y : ‖A.toContinuousMap f y - A.toContinuousMap f x‖ < (2 : ℝ)⁻¹ ^ (n + 1) / 8)
    (hw₁_y : ‖A.toContinuousMap w₁ y - 1‖ < (2 : ℝ)⁻¹ ^ (n + 1) / 8)
    (hfx : A.toContinuousMap f x = ((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * lam.1)
    (hu₁_le : ‖A.toContinuousMap u₁ y‖ ≤ 1) (huw₂_le : ‖A.toContinuousMap uw₂ y‖ ≤ 1 / 8)
    (hf'y : A.toContinuousMap f' y =
      A.toContinuousMap f y + (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * lam.1 *
        A.toContinuousMap u₁ y * A.toContinuousMap w₁ y +
        (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * lam'.1 * A.toContinuousMap uw₂ y) :
    ‖A.toContinuousMap f' y‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 2) := by
  set step : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  set η : ℝ := step / 8
  have hstep_pos : 0 < step := by positivity
  have hstep_le : step ≤ 1 / 2 := by
    simpa [step, pow_succ'] using mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (pow_le_one₀ (by norm_num) (by norm_num : (2 : ℝ)⁻¹ ≤ 1))
  have hlam_norm : ‖lam.1‖ = 1 := mem_sphere_zero_iff_norm.mp lam.2
  have hlam'_norm : ‖lam'.1‖ = 1 := mem_sphere_zero_iff_norm.mp lam'.2
  have hdecomp : A.toContinuousMap f' y =
      (((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) + (step : ℂ) * A.toContinuousMap u₁ y) * lam.1 +
        (A.toContinuousMap f y - A.toContinuousMap f x) +
        (step : ℂ) * lam.1 * A.toContinuousMap u₁ y * (A.toContinuousMap w₁ y - 1) +
        (step : ℂ) * lam'.1 * A.toContinuousMap uw₂ y := by
    rw [hf'y, hfx]; dsimp [step]; ring
  have h1nn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ n := by
    linarith [pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
  have hstep2 : (2 : ℝ)⁻¹ ^ n = 2 * step := by dsimp [step]; rw [pow_succ']; ring
  have ht1 : ‖(((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) +
      (step : ℂ) * A.toContinuousMap u₁ y) * lam.1‖ ≤ 1 - step := by
    rw [norm_mul, hlam_norm, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg h1nn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hstep_pos.le]
    have hu1_bnd : step * ‖A.toContinuousMap u₁ y‖ ≤ step :=
      mul_le_of_le_one_right hstep_pos.le hu₁_le
    linarith
  have ht2 : ‖A.toContinuousMap f y - A.toContinuousMap f x‖ ≤ η := hfx_y.le
  have ht3 :
      ‖(step : ℂ) * lam.1 * A.toContinuousMap u₁ y * (A.toContinuousMap w₁ y - 1)‖ ≤ η := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hstep_pos.le,
      hlam_norm, mul_one]
    have h12 : step * ‖A.toContinuousMap u₁ y‖ ≤ step :=
      mul_le_of_le_one_right hstep_pos.le hu₁_le
    have h3 : ‖A.toContinuousMap w₁ y - 1‖ ≤ 1 / 8 := hw₁_y.le.trans (by dsimp [η]; linarith)
    exact (mul_le_mul h12 h3 (norm_nonneg _) hstep_pos.le).trans_eq (by dsimp [η]; ring)
  have ht4 : ‖(step : ℂ) * lam'.1 * A.toContinuousMap uw₂ y‖ ≤ η := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hstep_pos.le,
      hlam'_norm, mul_one]
    exact (mul_le_mul_of_nonneg_left huw₂_le hstep_pos.le).trans_eq (by dsimp [η]; ring)
  have hs2 : (2 : ℝ)⁻¹ ^ (n + 2) = step / 2 := by dsimp [step]; rw [pow_succ]; ring
  rw [hdecomp]
  calc
    ‖(((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) + (step : ℂ) * A.toContinuousMap u₁ y) * lam.1 +
        (A.toContinuousMap f y - A.toContinuousMap f x) +
        (step : ℂ) * lam.1 * A.toContinuousMap u₁ y * (A.toContinuousMap w₁ y - 1) +
        (step : ℂ) * lam'.1 * A.toContinuousMap uw₂ y‖
      ≤ ‖(((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) + (step : ℂ) * A.toContinuousMap u₁ y) * lam.1‖ +
          ‖A.toContinuousMap f y - A.toContinuousMap f x‖ +
          ‖(step : ℂ) * lam.1 * A.toContinuousMap u₁ y * (A.toContinuousMap w₁ y - 1)‖ +
          ‖(step : ℂ) * lam'.1 * A.toContinuousMap uw₂ y‖ := by
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 2) := by
        linarith [ht1, ht2, ht3, ht4, hs2, hstep_pos, (show η = step / 8 from rfl)]

/-- At any two distinct Choquet boundary points `x ≠ x'` of a uniform algebra `A`,
every pair of unimodular unit-sphere slices `F_{\delta_x, \lambda}` and
`F_{\delta_{x'}, \lambda'}` has nonempty intersection. -/
theorem uniformAlgebra_complexFaceAt_inter_nonempty
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    {x x' : X} (hx : x ∈ A.choquetBoundary) (hx' : x' ∈ A.choquetBoundary) (hne : x ≠ x')
    (lam lam' : sphere (0 : ℂ) 1) :
    (complexFaceAt (evalDualA A hA x) lam.1 ∩
      complexFaceAt (evalDualA A hA x') lam'.1).Nonempty := by
  have hx_sb : x ∈ A.strongBoundary := by rw [hA.strongBoundary_eq_choquetBoundary]; exact hx
  have hx'_sb : x' ∈ A.strongBoundary := by rw [hA.strongBoundary_eq_choquetBoundary]; exact hx'
  obtain ⟨w₁, hw₁x, hw₁x'⟩ := exists_eval_one_zero A hne
  obtain ⟨w₂, hw₂x', hw₂x⟩ := exists_eval_one_zero A hne.symm
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hxV₁, hx'V₂, hV_disj⟩ := t2_separation hne
  let Inv (n : ℕ) (f : A) : Prop :=
    ‖f‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 1) ∧
    A.toContinuousMap f x = ((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * lam.1 ∧
    A.toContinuousMap f x' = ((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * lam'.1
  have hstep : ∀ (n : ℕ) (f : A), Inv n f →
      ∃ f' : A, Inv (n + 1) f' ∧ ‖f' - f‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * (‖w₁‖ + ‖w₂‖) := by
    intro n f ⟨hf_norm, hfx, hfx'⟩
    set step : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
    set η : ℝ := step / 8
    have hstep_pos : 0 < step := by positivity
    have hη_pos : 0 < η := by positivity
    let U₁ : Set X := V₁ ∩ {y : X | ‖A.toContinuousMap f y - A.toContinuousMap f x‖ < η} ∩
      {y : X | ‖A.toContinuousMap w₁ y - 1‖ < η}
    let U₂ : Set X := V₂ ∩ {y : X | ‖A.toContinuousMap f y - A.toContinuousMap f x'‖ < η} ∩
      {y : X | ‖A.toContinuousMap w₂ y - 1‖ < η}
    have hU₁_open : IsOpen U₁ :=
      (hV₁_open.inter (isOpen_lt ((A.toContinuousMap f).continuous.sub continuous_const).norm
        continuous_const)).inter
        (isOpen_lt ((A.toContinuousMap w₁).continuous.sub continuous_const).norm continuous_const)
    have hU₂_open : IsOpen U₂ :=
      (hV₂_open.inter (isOpen_lt ((A.toContinuousMap f).continuous.sub continuous_const).norm
        continuous_const)).inter
        (isOpen_lt ((A.toContinuousMap w₂).continuous.sub continuous_const).norm continuous_const)
    have hxU₁ : x ∈ U₁ := ⟨⟨hxV₁, by simpa using hη_pos⟩,
      by simp only [Set.mem_ofPred_eq, hw₁x, sub_self, norm_zero, hη_pos]⟩
    have hx'U₂ : x' ∈ U₂ := ⟨⟨hx'V₂, by simpa using hη_pos⟩,
      by simp only [Set.mem_ofPred_eq, hw₂x', sub_self, norm_zero, hη_pos]⟩
    have hU_disj : Disjoint U₁ U₂ :=
      hV_disj.mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left)
    obtain ⟨u₁, hu₁x, hu₁_norm, hu₁_out⟩ := (A.mem_strongBoundary_iff x).mp hx_sb U₁
      (hU₁_open.mem_nhds hxU₁) (8 * (‖w₁‖ + 1))⁻¹ (by positivity)
    obtain ⟨u₂, hu₂x', hu₂_norm, hu₂_out⟩ := (A.mem_strongBoundary_iff x').mp hx'_sb U₂
      (hU₂_open.mem_nhds hx'U₂) (8 * (‖w₂‖ + 1))⁻¹ (by positivity)
    let h : A := lam.1 • (u₁ * w₁) + lam'.1 • (u₂ * w₂)
    let f' : A := f + (step : ℂ) • h
    have hu₁_normA : ‖u₁‖ = 1 := (hA u₁).trans hu₁_norm
    have hu₂_normA : ‖u₂‖ = 1 := (hA u₂).trans hu₂_norm
    have hlam_norm : ‖lam.1‖ = 1 := mem_sphere_zero_iff_norm.mp lam.2
    have hlam'_norm : ‖lam'.1‖ = 1 := mem_sphere_zero_iff_norm.mp lam'.2
    have hu₁_le : ∀ y : X, ‖A.toContinuousMap u₁ y‖ ≤ 1 := fun y ↦
      (ContinuousMap.norm_coe_le_norm (A.toContinuousMap u₁) y).trans_eq hu₁_norm
    have hu₂_le : ∀ y : X, ‖A.toContinuousMap u₂ y‖ ≤ 1 := fun y ↦
      (ContinuousMap.norm_coe_le_norm (A.toContinuousMap u₂) y).trans_eq hu₂_norm
    have hfy_le : ∀ y : X, ‖A.toContinuousMap f y‖ ≤ 1 - step := fun y ↦
      (ContinuousMap.norm_coe_le_norm (A.toContinuousMap f) y).trans ((hA f).symm ▸ hf_norm)
    have hout : ∀ (u w : A) (U : Set X),
        (∀ y ∉ U, ‖A.toContinuousMap u y‖ ≤ (8 * (‖w‖ + 1))⁻¹) →
        ∀ y ∉ U, ‖A.toContinuousMap (u * w) y‖ ≤ 1 / 8 := fun u w U hu y hy ↦ by
      have hwy : ‖A.toContinuousMap w y‖ ≤ ‖w‖ := by
        rw [hA w]; exact ContinuousMap.norm_coe_le_norm _ y
      rw [map_mul, ContinuousMap.mul_apply, norm_mul]
      calc ‖A.toContinuousMap u y‖ * ‖A.toContinuousMap w y‖
            ≤ (8 * (‖w‖ + 1))⁻¹ * (‖w‖ + 1) :=
            mul_le_mul (hu y hy) (hwy.trans (by linarith)) (norm_nonneg _) (by positivity)
        _ = 1 / 8 := by field_simp
    have hout₁ := hout u₁ w₁ U₁ hu₁_out
    have hout₂ := hout u₂ w₂ U₂ hu₂_out
    have hbound_norm : ‖f'‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 2) := by
      have hrhs : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 2) := by
        linarith [pow_le_one₀ (n := n + 2) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
      rw [hA f']
      refine (ContinuousMap.norm_le _ hrhs).mpr fun y ↦ ?_
      have hf'y : A.toContinuousMap f' y =
          A.toContinuousMap f y + (step : ℂ) * lam.1 * A.toContinuousMap (u₁ * w₁) y +
            (step : ℂ) * lam'.1 * A.toContinuousMap (u₂ * w₂) y := by
        simp only [f', h, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul]
        ring
      by_cases hy₁ : y ∈ U₁
      · exact face_step_nhd_bound (lam := lam) (lam' := lam') hy₁.1.2 hy₁.2 hfx (hu₁_le y)
          (hout₂ y (hU_disj.notMem_of_mem_left hy₁))
          (by rw [hf'y, map_mul, ContinuousMap.mul_apply]; dsimp [step]; ring)
      · by_cases hy₂ : y ∈ U₂
        · exact face_step_nhd_bound (lam := lam') (lam' := lam) hy₂.1.2 hy₂.2 hfx' (hu₂_le y)
            (hout₁ y hy₁) (by rw [hf'y, map_mul, ContinuousMap.mul_apply]; dsimp [step]; ring)
        · have ht1 : ‖(step : ℂ) * lam.1 * A.toContinuousMap (u₁ * w₁) y‖ ≤ η := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hstep_pos.le,
              hlam_norm, mul_one]
            exact (mul_le_mul_of_nonneg_left (hout₁ y hy₁) hstep_pos.le).trans_eq
              (by dsimp [η]; ring)
          have ht2 : ‖(step : ℂ) * lam'.1 * A.toContinuousMap (u₂ * w₂) y‖ ≤ η := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hstep_pos.le,
              hlam'_norm, mul_one]
            exact (mul_le_mul_of_nonneg_left (hout₂ y hy₂) hstep_pos.le).trans_eq
              (by dsimp [η]; ring)
          have hs2 : (2 : ℝ)⁻¹ ^ (n + 2) = step / 2 := by dsimp [step]; rw [pow_succ]; ring
          rw [hf'y]
          calc
            ‖A.toContinuousMap f y + (step : ℂ) * lam.1 * A.toContinuousMap (u₁ * w₁) y +
                (step : ℂ) * lam'.1 * A.toContinuousMap (u₂ * w₂) y‖
              ≤ ‖A.toContinuousMap f y‖ +
                  ‖(step : ℂ) * lam.1 * A.toContinuousMap (u₁ * w₁) y‖ +
                  ‖(step : ℂ) * lam'.1 * A.toContinuousMap (u₂ * w₂) y‖ := by
                refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 2) := by
                linarith [hfy_le y, ht1, ht2, hs2, hstep_pos, (show η = step / 8 from rfl)]
    have hpow_id : (1 - (2 : ℝ)⁻¹ ^ n : ℝ) + step = 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
      dsimp [step]; rw [pow_succ]; ring
    have hf'x : A.toContinuousMap f' x = ((1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * lam.1 := by
      simp only [f', h, map_add, map_smul, map_mul, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, hfx, hu₁x, hw₁x,
        hw₂x, mul_zero, mul_one, add_zero]
      rw [← hpow_id]; push_cast; ring
    have hf'x' : A.toContinuousMap f' x' = ((1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * lam'.1 := by
      simp only [f', h, map_add, map_smul, map_mul, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, hfx', hu₂x', hw₂x',
        hw₁x', mul_zero, mul_one, zero_add]
      rw [← hpow_id]; push_cast; ring
    have hdiff : ‖f' - f‖ ≤ step * (‖w₁‖ + ‖w₂‖) := by
      rw [show f' - f = (step : ℂ) • h by dsimp [f']; abel, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hstep_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hstep_pos.le
      have h1 : ‖lam.1 • (u₁ * w₁)‖ ≤ ‖w₁‖ := by
        rw [norm_smul, hlam_norm, one_mul]
        exact (norm_mul_le _ _).trans (by rw [hu₁_normA, one_mul])
      have h2 : ‖lam'.1 • (u₂ * w₂)‖ ≤ ‖w₂‖ := by
        rw [norm_smul, hlam'_norm, one_mul]
        exact (norm_mul_le _ _).trans (by rw [hu₂_normA, one_mul])
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    exact ⟨f', ⟨hbound_norm, hf'x, hf'x'⟩, hdiff⟩
  let seq : (n : ℕ) → {f : A // Inv n f} := fun n ↦
    Nat.rec ⟨0, by dsimp [Inv]; exact ⟨by norm_num, by norm_num; rfl, by norm_num; rfl⟩⟩
      (fun k prev ↦ ⟨Classical.choose (hstep k prev.1 prev.2),
        (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩) n
  let f : ℕ → A := fun n ↦ (seq n).1
  have hf_inv : ∀ n : ℕ, Inv n (f n) := fun n ↦ (seq n).2
  have hf0 : f 0 = 0 := rfl
  have hf_diff : ∀ n : ℕ, ‖f (n + 1) - f n‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * (‖w₁‖ + ‖w₂‖) := fun n ↦
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2
  let d : ℕ → A := fun n ↦ f (n + 1) - f n
  have hsum_d : Summable d := by
    refine Summable.of_norm_bounded
      ((summable_geometric_two.mul_left 2⁻¹).mul_right (‖w₁‖ + ‖w₂‖)) fun n ↦ ?_
    simpa [d, pow_succ', mul_assoc] using hf_diff n
  let F : A := ∑' n : ℕ, d n
  have hF_tendsto : Tendsto f atTop (𝓝 F) := by
    have ht : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, d k) atTop (𝓝 F) :=
      hsum_d.hasSum.tendsto_sum_nat
    have heq : (fun N ↦ ∑ k ∈ Finset.range N, d k) = f := by
      ext N; rw [Finset.sum_range_sub f N, hf0, sub_zero]
    rwa [heq] at ht
  have hF_norm_le : ‖F‖ ≤ 1 := by
    refine le_of_tendsto (continuous_norm.tendsto F |>.comp hF_tendsto) ?_
    exact Eventually.of_forall fun n ↦ (hf_inv n).1.trans
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (n + 1)])
  have heval_cont : ∀ y : X, Continuous (A.evalAlgHom y) := fun y ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom y) 1 fun g ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap g) y).trans (A.supNorm_le_norm g)
  have hpow_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : ∀ (y : X) (μ : ℂ),
      (∀ n, A.toContinuousMap (f n) y = ((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * μ) →
      A.toContinuousMap F y = μ := fun y μ hy ↦ by
    have h1 : Tendsto (fun n ↦ A.toContinuousMap (f n) y) atTop (𝓝 (A.toContinuousMap F y)) :=
      (heval_cont y).continuousAt.tendsto.comp hF_tendsto
    have h2 : Tendsto (fun n ↦ ((1 - (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * μ) atTop (𝓝 μ) := by
      have hreal : Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hpow_lim
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const μ
    exact tendsto_nhds_unique (h1.congr hy) h2
  have hFx : A.toContinuousMap F x = lam.1 := hlim x lam.1 fun n ↦ (hf_inv n).2.1
  have hFx' : A.toContinuousMap F x' = lam'.1 := hlim x' lam'.1 fun n ↦ (hf_inv n).2.2
  have hF_norm : ‖F‖ = 1 := by
    refine le_antisymm hF_norm_le ?_
    calc (1 : ℝ) = ‖lam.1‖ := (mem_sphere_zero_iff_norm.mp lam.2).symm
      _ = ‖evalDualA A hA x F‖ := by rw [evalDualA_apply, hFx]
      _ ≤ ‖evalDualA A hA x‖ * ‖F‖ := (evalDualA A hA x).le_opNorm F
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right (norm_evalDualA_le_one A hA x) (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  exact ⟨F, (mem_complexFaceAt_iff).mpr ⟨mem_sphere_zero_iff_norm.mpr hF_norm, by
      rw [evalDualA_apply, hFx]⟩,
    (mem_complexFaceAt_iff).mpr ⟨mem_sphere_zero_iff_norm.mpr hF_norm, by
      rw [evalDualA_apply, hFx']⟩⟩

private lemma complexFaceAt_smul_evalDualA_nonempty
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    (x : X) (γ lam : sphere (0 : ℂ) 1) :
    (complexFaceAt (γ.1 • evalDualA A hA x) lam.1).Nonempty := by
  refine ⟨(γ.1⁻¹ * lam.1) • (1 : A), (mem_complexFaceAt_iff).mpr ⟨?_, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, norm_inv,
      mem_sphere_zero_iff_norm.mp γ.2, mem_sphere_zero_iff_norm.mp lam.2, inv_one, mul_one,
      one_mul]
    exact norm_one_uniformAlgebra A hA
  · simp only [smul_apply, map_smul, evalDualA_apply, map_one,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [mul_right_comm, inv_mul_cancel₀ sphere_ne_zero, one_mul]

/-- Every nontrivial uniform algebra satisfies the Hausdorff distance condition on its maximal
convex unit-sphere subsets. -/
theorem uniformAlgebra_satisfiesHausdorffCondition
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A] :
    SatisfiesHausdorffCondition A := by
  rw [satisfiesHausdorffCondition_iff]
  intro q₁ hq₁ q₂ hq₂ lam₁ lam₂
  rw [uniformAlgebra_complexExtremeDuals_eq A hA] at hq₁ hq₂
  obtain ⟨x₁, hx₁, γ₁, rfl⟩ := hq₁
  obtain ⟨x₂, hx₂, γ₂, rfl⟩ := hq₂
  have hnorm₁ : ‖γ₁.1 • evalDualA A hA x₁‖ ≤ 1 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp γ₁.2, one_mul]
    exact norm_evalDualA_le_one A hA x₁
  have hnorm₂ : ‖γ₂.1 • evalDualA A hA x₂‖ ≤ 1 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp γ₂.2, one_mul]
    exact norm_evalDualA_le_one A hA x₂
  have hne₁ := complexFaceAt_smul_evalDualA_nonempty A hA x₁ γ₁ lam₁
  have hne₂ := complexFaceAt_smul_evalDualA_nonempty A hA x₂ γ₂ lam₂
  have hbdd₁ : Bornology.IsBounded (complexFaceAt (γ₁.1 • evalDualA A hA x₁) lam₁.1) :=
    isBounded_sphere.subset fun _ h ↦ (mem_complexFaceAt_iff.mp h).1
  have hbdd₂ : Bornology.IsBounded (complexFaceAt (γ₂.1 • evalDualA A hA x₂) lam₂.1) :=
    isBounded_sphere.subset fun _ h ↦ (mem_complexFaceAt_iff.mp h).1
  have hfin : hausdorffEDist (complexFaceAt (γ₁.1 • evalDualA A hA x₁) lam₁.1)
      (complexFaceAt (γ₂.1 • evalDualA A hA x₂) lam₂.1) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hbdd₁ hbdd₂
  constructor
  · intro γ hface
    have hface' : complexFaceAt (γ₁.1 • evalDualA A hA x₁) 1 =
        complexFaceAt ((γ.1 * γ₂.1) • evalDualA A hA x₂) 1 := by rwa [smul_smul] at hface
    let γ' : sphere (0 : ℂ) 1 := ⟨γ.1 * γ₂.1, by
      rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp γ.2,
        mem_sphere_zero_iff_norm.mp γ₂.2, mul_one]⟩
    obtain ⟨hx_eq, hγ_eq⟩ := eq_of_complexFaceAt_smul_evalDualA_eq A hA hx₁ hx₂ (γ₂ := γ') hface'
    subst hx_eq
    have hq_eq : γ₁.1 • evalDualA A hA x₁ = γ.1 • (γ₂.1 • evalDualA A hA x₁) := by
      rw [smul_smul]; exact congrArg (· • evalDualA A hA x₁) (congrArg Subtype.val hγ_eq)
    have hface₂ : complexFaceAt (γ₂.1 • evalDualA A hA x₁) lam₂.1 =
        complexFaceAt (γ₁.1 • evalDualA A hA x₁) (γ.1 * lam₂.1) := by
      ext f
      simp only [mem_complexFaceAt_iff, hq_eq, smul_apply, smul_eq_mul, and_congr_right_iff]
      exact fun _ ↦ ⟨fun h ↦ by rw [← h],
        fun h ↦ mul_left_cancel₀ (sphere_ne_zero (γ := γ)) (by linear_combination h)⟩
    let μ₂ : sphere (0 : ℂ) 1 := ⟨γ.1 * lam₂.1, by
      rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp γ.2,
        mem_sphere_zero_iff_norm.mp lam₂.2, mul_one]⟩
    have hhalf : ∀ (ν₁ ν₂ : sphere (0 : ℂ) 1) (a : A),
        a ∈ complexFaceAt (γ₁.1 • evalDualA A hA x₁) ν₁.1 →
        ∃ b ∈ complexFaceAt (γ₁.1 • evalDualA A hA x₁) ν₂.1, dist a b ≤ ‖ν₁.1 - ν₂.1‖ := by
      intro ν₁ ν₂ a ha
      rw [mem_complexFaceAt_iff] at ha
      have hν₁_ne : ν₁.1 ≠ 0 := sphere_ne_zero
      refine ⟨(ν₂.1 * ν₁.1⁻¹) • a, (mem_complexFaceAt_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, norm_inv,
          mem_sphere_zero_iff_norm.mp ν₂.2, mem_sphere_zero_iff_norm.mp ν₁.2, inv_one,
          mul_one, one_mul]
        exact mem_sphere_zero_iff_norm.mp ha.1
      · simp only [map_smul, smul_eq_mul, ha.2, mul_assoc, inv_mul_cancel₀ hν₁_ne, mul_one]
      · rw [dist_eq_norm, show a - (ν₂.1 * ν₁.1⁻¹) • a =
            ((1 - ν₂.1 * ν₁.1⁻¹) : ℂ) • a by rw [sub_smul, one_smul],
          norm_smul, mem_sphere_zero_iff_norm.mp ha.1, mul_one,
          show (1 : ℂ) - ν₂.1 * ν₁.1⁻¹ = (ν₁.1 - ν₂.1) * ν₁.1⁻¹ by field_simp [hν₁_ne],
          norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp ν₁.2, inv_one, mul_one]
    rw [hface₂]
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_mem_dist (norm_nonneg _)
        (fun a ha ↦ hhalf lam₁ μ₂ a ha)
        (fun b hb ↦ by
          obtain ⟨a, ha, hdist⟩ := hhalf μ₂ lam₁ b hb
          exact ⟨a, ha, by rwa [norm_sub_rev] at hdist⟩)
    · obtain ⟨a, ha⟩ := hne₁
      have hle_inf : ‖lam₁.1 - γ.1 * lam₂.1‖ ≤
          infDist a (complexFaceAt (γ₁.1 • evalDualA A hA x₁) (γ.1 * lam₂.1)) := by
        refine (le_infDist (hface₂ ▸ hne₂)).mpr fun b hb ↦ ?_
        rw [mem_complexFaceAt_iff] at ha hb
        calc ‖lam₁.1 - γ.1 * lam₂.1‖ =
              ‖(γ₁.1 • evalDualA A hA x₁) (a - b)‖ := by rw [map_sub, ha.2, hb.2]
          _ ≤ ‖γ₁.1 • evalDualA A hA x₁‖ * ‖a - b‖ := (γ₁.1 • evalDualA A hA x₁).le_opNorm _
          _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hnorm₁ (norm_nonneg _)
          _ = dist a b := by rw [one_mul, dist_eq_norm]
      exact hle_inf.trans (infDist_le_hausdorffDist_of_mem ha (hface₂ ▸ hfin))
  · intro hneq
    have hx_ne : x₁ ≠ x₂ := by
      rintro rfl
      refine hneq ((complexFaceEquiv_iff).mpr ⟨⟨γ₁.1 * γ₂.1⁻¹, ?_⟩, ?_⟩)
      · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp γ₁.2,
          mem_sphere_zero_iff_norm.mp γ₂.2, inv_one, mul_one]
      · rw [smul_smul, mul_assoc, inv_mul_cancel₀ (sphere_ne_zero (γ := γ₂)), mul_one]
    have hle2 : ∀ a ∈ sphere (0 : A) 1, ∀ b ∈ sphere (0 : A) 1, dist a b ≤ 2 :=
      fun a ha b hb ↦ by
        rw [dist_eq_norm]
        exact (norm_sub_le a b).trans (by
          rw [mem_sphere_zero_iff_norm.mp ha, mem_sphere_zero_iff_norm.mp hb]; norm_num)
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_mem_dist (by norm_num)
        (fun a ha ↦ let ⟨b, hb⟩ := hne₂; ⟨b, hb, hle2 a (mem_complexFaceAt_iff.mp ha).1 b
          (mem_complexFaceAt_iff.mp hb).1⟩)
        (fun b hb ↦ let ⟨a, ha⟩ := hne₁; ⟨a, ha, hle2 b (mem_complexFaceAt_iff.mp hb).1 a
          (mem_complexFaceAt_iff.mp ha).1⟩)
    · let μ₁ : sphere (0 : ℂ) 1 := ⟨γ₁.1⁻¹ * lam₁.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp γ₁.2,
          mem_sphere_zero_iff_norm.mp lam₁.2, inv_one, mul_one]⟩
      let μ₂ : sphere (0 : ℂ) 1 := ⟨γ₂.1⁻¹ * (-lam₂.1), by
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, norm_neg,
          mem_sphere_zero_iff_norm.mp γ₂.2, mem_sphere_zero_iff_norm.mp lam₂.2, inv_one, mul_one]⟩
      obtain ⟨a, ha₁, ha₂⟩ :=
        uniformAlgebra_complexFaceAt_inter_nonempty A hA hx₁ hx₂ hx_ne μ₁ μ₂
      rw [mem_complexFaceAt_iff] at ha₁ ha₂
      have ha₁' : a ∈ complexFaceAt (γ₁.1 • evalDualA A hA x₁) lam₁.1 := by
        rw [mem_complexFaceAt_iff]
        refine ⟨ha₁.1, ?_⟩
        simp only [smul_apply, smul_eq_mul, ha₁.2, μ₁, ← mul_assoc,
          mul_inv_cancel₀ (sphere_ne_zero (γ := γ₁)), one_mul]
      have ha₂' : (γ₂.1 • evalDualA A hA x₂) a = -lam₂.1 := by
        simp only [smul_apply, smul_eq_mul, ha₂.2, μ₂, ← mul_assoc,
          mul_inv_cancel₀ (sphere_ne_zero (γ := γ₂)), one_mul]
      have hle_inf : 2 ≤ infDist a (complexFaceAt (γ₂.1 • evalDualA A hA x₂) lam₂.1) := by
        refine (le_infDist hne₂).mpr fun b hb ↦ ?_
        rw [mem_complexFaceAt_iff] at hb
        have hdiff : (γ₂.1 • evalDualA A hA x₂) (a - b) = (-2 : ℂ) * lam₂.1 := by
          rw [map_sub, ha₂', hb.2]; ring
        calc (2 : ℝ) = ‖(-2 : ℂ) * lam₂.1‖ := by
              rw [norm_mul, mem_sphere_zero_iff_norm.mp lam₂.2, mul_one]; norm_num
          _ = ‖(γ₂.1 • evalDualA A hA x₂) (a - b)‖ := by rw [hdiff]
          _ ≤ ‖γ₂.1 • evalDualA A hA x₂‖ * ‖a - b‖ := (γ₂.1 • evalDualA A hA x₂).le_opNorm _
          _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hnorm₂ (norm_nonneg _)
          _ = dist a b := by rw [one_mul, dist_eq_norm]
      exact hle_inf.trans (infDist_le_hausdorffDist_of_mem ha₁' hfin)

end HausdorffCondition

end Papers.arxiv_2107_01515

