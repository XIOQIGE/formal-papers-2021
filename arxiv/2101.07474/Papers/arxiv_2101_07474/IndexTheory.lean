module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Song Yang, Weisheng Huang, "Indices of
   equilibrium points of linear control systems with saturated state feedback", arXiv:2101.07474
   (v1), https://arxiv.org/abs/2101.07474. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Papers.arxiv_2101_07474.Defs
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Degree.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Geometry.Manifold.Boundary.Restriction
import TauCeti.Geometry.Manifold.Degree.Integral
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Topological Index Theory for Vector Fields and Boundary Degree

This module proves all results of Section 2 of Yang--Huang (`arXiv:2101.07474v1`) under standard
Lean axioms:

- `Papers.«arxiv-2101.07474».ballIndex_add_eq`: Proposition 2.1 (Rouché-type perturbation
  invariance of `ballIndex` on `S^{n-1}(r)`).
- `Papers.«arxiv-2101.07474».ballIndex_eq_brouwerDegree`,
  `Papers.«arxiv-2101.07474».pointIndex_eq_brouwerDegree`,
  `Papers.«arxiv-2101.07474».pointIndex_eq_sign_det_of_hasFDerivAt`: exact identification of the
  normalized-sphere-map index with `TauCeti.brouwerDegree` and the Jacobian determinant sign at
  nondegenerate zeros.
- `Papers.«arxiv-2101.07474».sign_det_eq_neg_one_pow_negRealEigenvalueCount`: the real-matrix
  determinant sign formula `sign(det A) = (-1)^m`, where `m` is the count of complex eigenvalues
  with strictly negative real part.
- `Papers.«arxiv-2101.07474».exists_ballIndex_linear_add_eq`: Proposition 2.2 (asymptotic ball
  index `(-1)^m` for a nonsingular linear map plus a bounded continuous perturbation).
- `Papers.«arxiv-2101.07474».degreeAtRegularValue_boundary_eq_zero`: Lemma 2.4 (Milnor's boundary
  degree lemma: a smooth map on the boundary of a compact oriented manifold that extends smoothly
  to the interior has degree `0` at every regular value).
- `Papers.«arxiv-2101.07474».finite_zeros_in_closedBall`,
  `Papers.«arxiv-2101.07474».sum_pointIndex_eq_ballIndex`: Theorem 2.3 (finiteness of isolated
  zeros in `B(r)` and the sum-of-local-indices formula).
-/

public section

noncomputable section

open CategoryTheory Filter Matrix Metric Module Set Topology
open scoped ContDiff Manifold Polynomial unitInterval

namespace Papers.arxiv_2101_07474

/-! ### Proposition 2.1: Perturbation invariance of the ball index -/

section Prop21

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Proposition 2.1** (`ms.tex:62-75`): if `f` and `g` are continuous on the sphere `S(0, r)`
with `r > 0` and `‖g x‖ < ‖f x‖` at every `x ∈ S(0, r)`, then `ballIndex (f + g) r = ballIndex f r`.
-/
theorem ballIndex_add_eq {f g : E → E} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere (0 : E) r)) (hg : ContinuousOn g (sphere (0 : E) r))
    (hlt : ∀ x ∈ sphere (0 : E) r, ‖g x‖ < ‖f x‖) :
    ballIndex (fun x ↦ f x + g x) r = ballIndex f r := by
  have hne_f : ∀ x ∈ sphere (0 : E) r, f x ≠ 0 := fun x hx hfx ↦ by
    have h := hlt x hx
    rw [hfx, norm_zero] at h
    exact (norm_nonneg (g x)).not_gt h
  have hne_t : ∀ (t : unitInterval) (x : E), x ∈ sphere (0 : E) r →
      f x + (t : ℝ) • g x ≠ 0 := by
    intro t x hx hzero
    have hfx_eq : f x = -((t : ℝ) • g x) := eq_neg_of_add_eq_zero_left hzero
    have hle : ‖f x‖ ≤ ‖g x‖ := by
      rw [hfx_eq, norm_neg, norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    exact (hlt x hx).not_ge hle
  have hne_fg : ∀ x ∈ sphere (0 : E) r, f x + g x ≠ 0 := fun x hx ↦ by
    simpa using hne_t 1 x hx
  have hfg : ContinuousOn (fun x ↦ f x + g x) (sphere (0 : E) r) := hf.add hg
  rw [ballIndex_eq_sphereDegree hr hfg hne_fg, ballIndex_eq_sphereDegree hr hf hne_f]
  have hmem : ∀ u : sphere (0 : E) 1, (0 : E) + r • (u : E) ∈ sphere (0 : E) r := fun u ↦ by
    rw [zero_add, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
  have hhom : (normalizedSphereMap f 0 hr hf hne_f).Homotopic
      (normalizedSphereMap (fun x ↦ f x + g x) 0 hr hfg hne_fg) := by
    refine ⟨{
      toFun := fun p ↦
        let v := f (0 + r • (p.2 : E)) + (p.1 : ℝ) • g (0 + r • (p.2 : E))
        ⟨‖v‖⁻¹ • v, by
          have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_t p.1 _ (hmem p.2))
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]⟩
      continuous_toFun := by
        have harg : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
            (0 : E) + r • (p.2 : E)) :=
          continuous_const.add
            (continuous_const.smul (continuous_subtype_val.comp continuous_snd))
        have hfcomp : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
            f (0 + r • (p.2 : E))) :=
          hf.comp_continuous harg fun p ↦ hmem p.2
        have hgcomp : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
            g (0 + r • (p.2 : E))) :=
          hg.comp_continuous harg fun p ↦ hmem p.2
        have hv : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
            f (0 + r • (p.2 : E)) + (p.1 : ℝ) • g (0 + r • (p.2 : E))) :=
          hfcomp.add ((continuous_subtype_val.comp continuous_fst).smul hgcomp)
        have hvne : ∀ p : unitInterval × sphere (0 : E) 1,
            ‖f (0 + r • (p.2 : E)) + (p.1 : ℝ) • g (0 + r • (p.2 : E))‖ ≠ 0 :=
          fun p ↦ norm_ne_zero_iff.mpr (hne_t p.1 _ (hmem p.2))
        exact ((hv.norm.inv₀ hvne).smul hv).subtype_mk _
      map_zero_left := fun u ↦ by ext; simp
      map_one_left := fun u ↦ by ext; simp
    }⟩
  exact hhom.sphereDegree_eq.symm

end Prop21

/-! ### Sphere-degree / Brouwer-degree bridge -/

section DegreeBridge

/-- Radial extension of a continuous self-map `φ` of the unit sphere to `E`, sending `0 ↦ 0` and
`x ↦ ‖x‖ • φ(x / ‖x‖)` for `x ≠ 0`. -/
private def radialExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) (x : E) : E :=
  @dite E (x = 0) (Classical.propDecidable _)
    (fun _ ↦ 0)
    (fun hx ↦ ‖x‖ • (φ ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : E))

private lemma radialExtension_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    radialExtension φ 0 = 0 := by
  rw [radialExtension, dite_eq_left rfl]

private lemma radialExtension_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) {x : E} (hx : x ≠ 0) :
    radialExtension φ x = ‖x‖ • (φ ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : E) := by
  rw [radialExtension, dite_eq_right hx]

private lemma norm_radialExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) (x : E) :
    ‖radialExtension φ x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, radialExtension_zero, norm_zero]
  · rw [radialExtension_of_ne_zero φ hx, norm_smul]
    simp [mem_sphere_zero_iff_norm.mp (φ _).2]

private lemma radialExtension_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) (x : E) :
    radialExtension φ x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_radialExtension, norm_eq_zero]

private lemma continuous_radialExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    Continuous (radialExtension φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, radialExtension_zero, sub_zero, norm_radialExtension]
    simpa [dist_eq_norm] using hy
  · have hcontOn : ContinuousOn (radialExtension φ) ({0}ᶜ : Set E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hunit : Continuous (fun y : ({0}ᶜ : Set E) ↦
          (⟨‖(y : E)‖⁻¹ • (y : E), by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩ : sphere (0 : E) 1)) := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_subtype_val.norm.inv₀ fun y : ({0}ᶜ : Set E) ↦
          norm_ne_zero_iff.mpr y.2).smul continuous_subtype_val)
      have hfn : (({0}ᶜ : Set E).domRestrict (radialExtension φ)) =
          fun y : ({0}ᶜ : Set E) ↦ ‖(y : E)‖ • (φ ⟨‖(y : E)‖⁻¹ • (y : E), by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩ : E) := by
        funext y
        exact radialExtension_of_ne_zero φ y.2
      rw [hfn]
      exact continuous_subtype_val.norm.smul
        (continuous_subtype_val.comp (φ.continuous.comp hunit))
    exact hcontOn.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)

/-- Radial homeomorphism between unit spheres induced by a continuous linear equivalence. -/
private def sphereHomeomorphOfCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun u :=
    ⟨‖L u‖⁻¹ • L u, by
      have hu : (u : E) ≠ 0 := by
        intro h0
        have := mem_sphere_zero_iff_norm.mp u.2
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      have hLu : ‖L u‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hu)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLu]⟩
  invFun v :=
    ⟨‖L.symm v‖⁻¹ • L.symm v, by
      have hv : (v : F) ≠ 0 := by
        intro h0
        have := mem_sphere_zero_iff_norm.mp v.2
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      have hLv : ‖L.symm v‖ ≠ 0 := norm_ne_zero_iff.mpr (L.symm.map_ne_zero_iff.mpr hv)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLv]⟩
  left_inv u := by
    ext
    have hu : (u : E) ≠ 0 := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp u.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hLu : 0 < ‖L u‖ := norm_pos_iff.mpr (L.map_ne_zero_iff.mpr hu)
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, norm_inv, norm_norm,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hLu.ne',
      one_smul]
  right_inv v := by
    ext
    have hv : (v : F) ≠ 0 := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp v.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hLv : 0 < ‖L.symm v‖ := norm_pos_iff.mpr (L.symm.map_ne_zero_iff.mpr hv)
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, norm_smul, norm_inv, norm_norm,
      mem_sphere_zero_iff_norm.mp v.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hLv.ne',
      one_smul]
  continuous_toFun := by
    have h1 : Continuous (fun u : sphere (0 : E) 1 ↦ L (u : E)) :=
      L.continuous.comp continuous_subtype_val
    have hne : ∀ u : sphere (0 : E) 1, ‖L (u : E)‖ ≠ 0 := fun u ↦ by
      refine norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr ?_)
      intro h0
      have := mem_sphere_zero_iff_norm.mp u.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact ((h1.norm.inv₀ hne).smul h1).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous (fun v : sphere (0 : F) 1 ↦ L.symm (v : F)) :=
      L.symm.continuous.comp continuous_subtype_val
    have hne : ∀ v : sphere (0 : F) 1, ‖L.symm (v : F)‖ ≠ 0 := fun v ↦ by
      refine norm_ne_zero_iff.mpr (L.symm.map_ne_zero_iff.mpr ?_)
      intro h0
      have := mem_sphere_zero_iff_norm.mp v.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact ((h1.norm.inv₀ hne).smul h1).subtype_mk _

private lemma coe_sphereHomeomorphOfCLE_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F)
    (u : sphere (0 : E) 1) :
    ((sphereHomeomorphOfCLE L u : sphere (0 : F) 1) : F) = ‖L (u : E)‖⁻¹ • L (u : E) :=
  rfl

private lemma coe_sphereHomeomorphOfCLE_symm_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F)
    (v : sphere (0 : F) 1) :
    (((sphereHomeomorphOfCLE L).symm v : sphere (0 : E) 1) : E) =
      ‖L.symm (v : F)‖⁻¹ • L.symm (v : F) :=
  rfl

/-- Pulling back a continuous map along an open embedding preserves `localIndex` at an isolated
point of its fiber. -/
private lemma localIndex_comap_isOpenEmbedding {V M₁ M₂ N : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
    (hd : Module.finrank ℝ V = d)
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace V M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace V M₂]
    [TopologicalSpace N] [T2Space N] [ChartedSpace V N]
    (o₂ : TauCeti.HomologicalOrientation M₂ V d)
    (oN : TauCeti.HomologicalOrientation N V d)
    {j : C(M₁, M₂)} (hj : IsOpenEmbedding j) (g : C(M₂, N)) (x : M₁)
    (hiso : ∀ z : M₁, g (j z) = g (j x) → z = x) :
    (o₂.comap hj).localIndex oN (g.comp j) x = o₂.localIndex oN g (j x) := by
  have hU_open : IsOpen (range j) := hj.isOpen_range
  have hxU : j x ∈ range j := mem_range_self x
  have hU_iso : ∀ z ∈ range j, g z = g (j x) → z = j x := by
    rintro _ ⟨w, rfl⟩ hgw
    exact congrArg j (hiso w hgw)
  rw [(o₂.comap hj).localIndex_eq_iff oN hd (g.comp j) rfl isOpen_univ (mem_univ x)
    (fun z _ hz ↦ hiso z hz)]
  symm
  change o₂.localIndex oN g (j x) • (oN (g (j x))).val = _
  rw [← o₂.localHomologyMap_restrict_localOrientationEquiv_symm oN g rfl hU_open hxU hU_iso]
  -- Identify `univ ⊆ M₁` with `range j ⊆ M₂` via the homeomorphism induced by `hj`.
  let j₁ : C((Set.univ : Set M₁), M₁) :=
    ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩
  let j_to_rng : C(M₁, (range j : Set M₂)) :=
    ⟨fun z ↦ ⟨j z, mem_range_self z⟩, hj.continuous.subtype_mk _⟩
  have hj_rng_emb : IsOpenEmbedding j_to_rng :=
    IsOpenEmbedding.of_comp j_to_rng hU_open.isOpenEmbedding_subtypeVal hj
  let j_univ_rng : C((Set.univ : Set M₁), (range j : Set M₂)) := j_to_rng.comp j₁
  have hpre_j₁ : j₁ ⁻¹' {x} ⊆ {⟨x, mem_univ x⟩} := fun z hz ↦ Subtype.ext hz
  have hpre_jrng : j_to_rng ⁻¹' {⟨j x, hxU⟩} ⊆ {x} := fun z hz ↦
    hj.injective (congrArg Subtype.val hz)
  have hpre_comp : j_univ_rng ⁻¹' {⟨j x, hxU⟩} ⊆ {⟨x, mem_univ x⟩} :=
    fun z hz ↦ hpre_j₁ (hpre_jrng hz)
  have hpre_g : (g.restrict (range j)) ⁻¹' {g (j x)} ⊆ {⟨j x, hxU⟩} :=
    fun z hz ↦ Subtype.ext (hU_iso z.1 z.2 hz)
  have hfac : (g.comp j).restrict Set.univ = (g.restrict (range j)).comp j_univ_rng :=
    ContinuousMap.ext fun _ ↦ rfl
  have hpre_lhs : ((g.comp j).restrict Set.univ) ⁻¹' {g (j x)} ⊆ {⟨x, mem_univ x⟩} :=
    fun z hz ↦ Subtype.ext (hiso z.1 hz)
  have hlhs : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((g.comp j).restrict Set.univ) hpre_lhs d
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, mem_univ x⟩ d).symm
          ((o₂.comap hj) x)).val =
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (g.restrict (range j)) hpre_g d
        ((hU_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨j x, hxU⟩ d).symm
          (o₂ (j x))).val := by
    rw [TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfac hpre_lhs d,
      ← TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) j_univ_rng
        (g.restrict (range j)) hpre_comp hpre_g d,
      ConcreteCategory.comp_apply]
    congr 1
    rw [← TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) j₁ j_to_rng
      hpre_j₁ hpre_jrng d, ConcreteCategory.comp_apply,
      isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
        ⟨x, mem_univ x⟩ _ hpre_j₁]
    have hcomap : (o₂.comap hj) x = (hj.localOrientationEquiv x d).symm (o₂ (j x)) :=
      (Equiv.eq_symm_apply _).mpr
        (TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply o₂ hj x)
    rw [hcomap]
    have htrans : hj.localOrientationEquiv x d =
        (hj_rng_emb.localOrientationEquiv x d).trans
          (hU_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨j x, hxU⟩ d) :=
      (Topology.IsOpenEmbedding.localOrientationEquiv_trans hj_rng_emb
        hU_open.isOpenEmbedding_subtypeVal x d).symm
    rw [htrans, Equiv.symm_trans_apply]
    exact hj_rng_emb.localHomologyMap_localOrientationEquiv_symm x _ hpre_jrng
  exact hlhs.symm

/-- On `V = EuclideanSpace ℝ (Fin (k + 1))`, the Brouwer degree of `radialExtension φ` on any open
neighborhood `Ω` of `0` equals `φ.sphereDegree`. -/
private lemma brouwerDegree_radialExtension_eq_sphereDegree {k : ℕ}
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
    {Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ Ω) :
    TauCeti.brouwerDegree (radialExtension φ) Ω 0 = φ.sphereDegree := by
  let V := EuclideanSpace ℝ (Fin (k + 1))
  have hd : Module.finrank ℝ V = k + 1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k + 1)
  let o : TauCeti.HomologicalOrientation V V (k + 1) :=
    (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hd).some
  let U : TopologicalSpace.Opens V := ⟨Ω, hΩ⟩
  let gC : C(V, V) := ⟨radialExtension φ, continuous_radialExtension φ⟩
  let jU : C(U, V) := ⟨Subtype.val, U.isOpenEmbedding'.continuous⟩
  let gU : C(U, V) := gC.comp jU
  rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o hΩ
    (continuous_radialExtension φ).continuousOn 0]
  have hgU_eq : (⟨fun x : U ↦ radialExtension φ x.1,
      (continuous_radialExtension φ).continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ x.2⟩ : C(U, V)) = gU := rfl
  rw [hgU_eq]
  have hfibU : gU ⁻¹' {(0 : V)} = {⟨0, h0⟩} := by
    ext x
    simp [gU, gC, jU, radialExtension_eq_zero_iff, Subtype.ext_iff]
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_localIndex o hd hd gU hfibU]
  have hidx_eq : (o.comap U.isOpenEmbedding').localIndex o gU ⟨0, h0⟩ = o.localIndex o gC 0 :=
    localIndex_comap_isOpenEmbedding hd o o (j := jU) U.isOpenEmbedding' gC (⟨0, h0⟩ : U)
      fun z hz ↦ by
        have hz' : z ∈ gU ⁻¹' {(0 : V)} := by
          simpa [gU, gC, jU, radialExtension_zero] using hz
        rw [hfibU, mem_singleton_iff] at hz'
        exact hz'
  rw [hidx_eq]
  -- Evaluate `o.localIndex o gC 0` using `localIndex_eq_iff` on `Set.univ : Set V`.
  rw [o.localIndex_eq_iff o hd gC (radialExtension_zero φ) isOpen_univ (mem_univ (0 : V))
    (fun z _ hz ↦ (radialExtension_eq_zero_iff φ z).mp hz)]
  let j₁ : C((Set.univ : Set V), V) :=
    ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩
  have hj₁ : j₁ ⁻¹' {(0 : V)} ⊆ {⟨0, mem_univ (0 : V)⟩} := fun z hz ↦ Subtype.ext hz
  have hgC_pre : gC ⁻¹' {(0 : V)} ⊆ {(0 : V)} := fun z hz ↦
    (radialExtension_eq_zero_iff φ z).mp hz
  have hfac : gC.restrict Set.univ = gC.comp j₁ := ContinuousMap.ext fun _ ↦ rfl
  have hpre_lhs : (gC.restrict Set.univ) ⁻¹' {(0 : V)} ⊆ {⟨0, mem_univ (0 : V)⟩} :=
    fun z hz ↦ Subtype.ext ((radialExtension_eq_zero_iff φ z.1).mp hz)
  have hreduce : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (gC.restrict Set.univ) hpre_lhs (k + 1)
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨0, mem_univ (0 : V)⟩ (k + 1)).symm (o 0)).val =
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) gC hgC_pre (k + 1) (o 0).val := by
    rw [TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfac hpre_lhs (k + 1),
      ← TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) j₁ gC hj₁ hgC_pre (k + 1),
      ConcreteCategory.comp_apply,
      isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
        ⟨0, mem_univ (0 : V)⟩ (o 0) hj₁]
  rw [hreduce]
  -- Show `localHomologyMap gC = φ.sphereDegree • 𝟙 _`.
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hg_maps : MapsTo gC ({0}ᶜ : Set V) {0}ᶜ := fun x hx hgx ↦
    hx ((radialExtension_eq_zero_iff φ x).mp hgx)
  let gPair : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V)) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V)) :=
    TopPair.ofSubsetMap (TopCat.ofHom gC) hg_maps
  have hmap_eq : TauCeti.localHomologyMap R gC hgC_pre (k + 1) =
      TopPair.singularHomologyMap gPair R (k + 1) :=
    TauCeti.localHomologyMap_def R gC hgC_pre (k + 1)
  let ρ := TauCeti.complSingletonHomotopyEquivSphere (0 : V)
  let gRestr : TopCat.of ({0}ᶜ : Set V) ⟶ TopCat.of ({0}ᶜ : Set V) :=
    TopCat.ofHom ⟨hg_maps.restrict, gC.continuous.restrict hg_maps⟩
  have hsnd_eq : TopPair.Hom.snd gPair = gRestr := by
    ext x
    exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom gC) hg_maps x)
  have hsq : gRestr ≫ TopCat.ofHom ρ.toFun = TopCat.ofHom ρ.toFun ≫ TopCat.ofHom φ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
    have hx0 : (x : V) ≠ 0 := x.2
    simp only [gRestr, ρ, TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, MapsTo.val_restrict_apply,
      TauCeti.coe_complSingletonHomotopyEquivSphere_apply, sub_zero]
    have hρx : (TauCeti.complSingletonHomotopyEquivSphere (0 : V)).toFun x =
        ⟨‖(x : V)‖⁻¹ • (x : V), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩ := by
      ext1
      simp [TauCeti.coe_complSingletonHomotopyEquivSphere_apply]
    rw [hρx]
    change ‖radialExtension φ (x : V)‖⁻¹ • radialExtension φ (x : V) =
      (φ ⟨‖(x : V)‖⁻¹ • (x : V), _⟩ : V)
    rw [norm_radialExtension, radialExtension_of_ne_zero φ hx0, smul_smul]
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hρ_map := ((TauCeti.reducedSingularHomologyFunctor R k).map_comp _ _).symm.trans
    ((congrArg (TauCeti.reducedSingularHomologyFunctor R k).map hsq).trans
      ((TauCeti.reducedSingularHomologyFunctor R k).map_comp _ _))
  rw [φ.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hd] at hρ_map
  have : IsIso ((TauCeti.reducedSingularHomologyFunctor R k).map (TopCat.ofHom ρ.toFun)) := by
    rw [← ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom]
    infer_instance
  have hsnd_gRestr : (TauCeti.reducedSingularHomologyFunctor R k).map gRestr =
      φ.sphereDegree • 𝟙 _ := by
    refine (cancel_mono ((TauCeti.reducedSingularHomologyFunctor R k).map
      (TopCat.ofHom ρ.toFun))).1 (hρ_map.trans ?_)
    rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]
  have hsnd : (TauCeti.reducedSingularHomologyFunctor R k).map (TopPair.Hom.snd gPair) =
      φ.sphereDegree • 𝟙 _ := by
    rw [hsnd_eq]
    exact hsnd_gRestr
  have : IsIso ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).reducedSingularHomologyδ R k) :=
    @TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace _ _ _ _
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))) R
      (inferInstanceAs (ContractibleSpace V)) k
  have hδ := TopPair.reducedSingularHomologyδ_naturality R gPair k
  rw [hsnd, Preadditive.comp_zsmul, Category.comp_id] at hδ
  have hpair : TopPair.singularHomologyMap gPair R (k + 1) = φ.sphereDegree • 𝟙 _ := by
    rw [← cancel_mono ((TopPair.ofSubset
      ({0}ᶜ : Set (TopCat.of V))).reducedSingularHomologyδ R k), ← hδ, Preadditive.zsmul_comp,
      Category.id_comp]
  change (TauCeti.localHomologyMap R gC hgC_pre (k + 1)) (o 0).val = _
  rw [hmap_eq, hpair]
  simp

/-- **Sphere-degree / Brouwer-degree bridge**: for a continuous map `f` on `closedBall 0 r`
(`r > 0`) with no zeros on `sphere 0 r`, `ballIndex f r` coincides with
`TauCeti.brouwerDegree f (ball 0 r) 0`. -/
theorem ballIndex_eq_brouwerDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {f : E → E} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall (0 : E) r))
    (hne : ∀ x ∈ sphere (0 : E) r, f x ≠ 0) :
    ballIndex f r = TauCeti.brouwerDegree f (ball (0 : E) r) 0 := by
  have hfs : ContinuousOn f (sphere (0 : E) r) := hf.mono sphere_subset_closedBall
  rw [ballIndex_eq_sphereDegree hr hfs hne]
  let φ := normalizedSphereMap f 0 hr hfs hne
  let g := radialExtension φ
  -- Step 1: On `sphere 0 r`, `g x` is a positive scalar multiple of `f x`.
  have hseg : TauCeti.brouwerDegree f (ball (0 : E) r) 0 =
      TauCeti.brouwerDegree g (ball (0 : E) r) 0 := by
    refine TauCeti.brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball
      (by rwa [closure_ball (0 : E) hr.ne'])
      (continuous_radialExtension φ).continuousOn fun t ht x hx heq ↦ ?_
    rw [frontier_ball (0 : E) hr.ne'] at hx
    have hx_norm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx_norm; linarith
    have hgx : g x = (r * ‖f x‖⁻¹) • f x := by
      dsimp only [g]
      rw [radialExtension_of_ne_zero φ hx0]
      simp only [φ, normalizedSphereMap_coe_apply, zero_add]
      rw [hx_norm]
      have hrx : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hrx, smul_smul]
    rw [hgx, smul_smul, ← add_smul] at heq
    have hc_pos : 0 < (1 - t) + t * (r * ‖f x‖⁻¹) := by
      have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr (hne x hx)
      have hprod_pos : 0 < r * ‖f x‖⁻¹ := mul_pos hr (inv_pos.mpr hfx_pos)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        nlinarith
    rcases smul_eq_zero.mp heq with hc0 | hfx0
    · linarith
    · exact hne x hx hfx0
  rw [hseg]
  -- Step 2: Transfer to `V = EuclideanSpace ℝ (Fin (k + 1))` via a continuous linear equivalence.
  set k := Module.finrank ℝ E - 1
  have hE : Module.finrank ℝ E = k + 1 :=
    (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))).symm
  let V := EuclideanSpace ℝ (Fin (k + 1))
  let L : E ≃L[ℝ] V :=
    ((Module.finBasisOfFinrankEq ℝ E hE).equivFun.trans
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv L g (ball (0 : E) r) 0
  rw [map_zero] at hconj
  rw [← hconj]
  let hL : sphere (0 : E) 1 ≃ₜ sphere (0 : V) 1 := sphereHomeomorphOfCLE L
  let φV : C(sphere (0 : V) 1, sphere (0 : V) 1) :=
    ContinuousMap.comp ⟨hL, hL.continuous⟩ (φ.comp ⟨hL.symm, hL.symm.continuous⟩)
  have hV_open : IsOpen (L '' ball (0 : E) r) := L.toHomeomorph.isOpen_image.2 isOpen_ball
  have hV_bdd : Bornology.IsBounded (L '' ball (0 : E) r) :=
    (L : E →L[ℝ] V).lipschitzWith.isBounded_image isBounded_ball
  have h0V : (0 : V) ∈ L '' ball (0 : E) r := ⟨0, mem_ball_self hr, map_zero L⟩
  have hsegV : TauCeti.brouwerDegree (L ∘ g ∘ L.symm) (L '' ball (0 : E) r) 0 =
      TauCeti.brouwerDegree (radialExtension φV) (L '' ball (0 : E) r) 0 := by
    refine TauCeti.brouwerDegree_eq_of_segment_ne hV_open hV_bdd
      (L.continuous.comp ((continuous_radialExtension φ).comp L.symm.continuous)).continuousOn
      (continuous_radialExtension φV).continuousOn fun t ht y hy heq ↦ ?_
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0] at hy
      exact hy.2 (by rw [hV_open.interior_eq]; exact h0V)
    have hLy0 : L.symm y ≠ 0 := L.symm.map_ne_zero_iff.mpr hy0
    have hnorm_Ly : 0 < ‖L.symm y‖ := norm_pos_iff.mpr hLy0
    have hnorm_y : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set v : sphere (0 : V) 1 := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_y.ne']⟩
    set u : sphere (0 : E) 1 := hL.symm v
    have hu_eq : (u : E) = ‖L.symm y‖⁻¹ • L.symm y := by
      change ((hL.symm v : sphere (0 : E) 1) : E) = _
      rw [coe_sphereHomeomorphOfCLE_symm_apply]
      change ‖L.symm (‖y‖⁻¹ • y)‖⁻¹ • L.symm (‖y‖⁻¹ • y) = _
      rw [map_smul, norm_smul, norm_inv, norm_norm, smul_smul, mul_inv, inv_inv]
      congr 1
      field_simp [hnorm_y.ne', hnorm_Ly.ne']
    have hLg : (L ∘ g ∘ L.symm) y = ‖L.symm y‖ • L (φ u : E) := by
      simp only [Function.comp_apply, g]
      rw [radialExtension_of_ne_zero φ hLy0, map_smul]
      congr 2
      have hsub : (⟨‖L.symm y‖⁻¹ • L.symm y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_Ly.ne']⟩ : sphere (0 : E) 1) = u :=
        Subtype.ext hu_eq.symm
      exact congrArg (fun w : sphere (0 : E) 1 ↦ (φ w : E)) hsub
    have hLφu_ne : L (φ u : E) ≠ 0 := by
      refine L.map_ne_zero_iff.mpr ?_
      intro h0
      have := mem_sphere_zero_iff_norm.mp (φ u).2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hLφu_pos : 0 < ‖L (φ u : E)‖ := norm_pos_iff.mpr hLφu_ne
    have hrad : radialExtension φV y = (‖y‖ * ‖L (φ u : E)‖⁻¹) • L (φ u : E) := by
      rw [radialExtension_of_ne_zero φV hy0]
      change ‖y‖ • ((hL (φ (hL.symm v)) : sphere (0 : V) 1) : V) = _
      rw [coe_sphereHomeomorphOfCLE_apply, smul_smul]
    rw [hLg, hrad, smul_smul, smul_smul, ← add_smul] at heq
    have hc_pos : 0 < (1 - t) * ‖L.symm y‖ + t * (‖y‖ * ‖L (φ u : E)‖⁻¹) := by
      have hp1 : 0 < ‖L.symm y‖ := hnorm_Ly
      have hp2 : 0 < ‖y‖ * ‖L (φ u : E)‖⁻¹ := mul_pos hnorm_y (inv_pos.mpr hLφu_pos)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        nlinarith
    rcases smul_eq_zero.mp heq with hc0 | hv0
    · linarith
    · exact hLφu_ne hv0
  rw [hsegV, brouwerDegree_radialExtension_eq_sphereDegree φV hV_open h0V]
  exact (φ.sphereDegree_conj_homeomorph hL).symm

/-- **Local index / Brouwer-degree bridge**: on any closed ball `closedBall x₀ δ` (`δ > 0`) where
`f` is continuous and has no zeros other than possibly `x₀`, `pointIndex f x₀` equals
`TauCeti.brouwerDegree f (ball x₀ δ) 0`. -/
theorem pointIndex_eq_brouwerDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {f : E → E} {x₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (closedBall x₀ δ))
    (hne : ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → f x ≠ 0) :
    pointIndex f x₀ = TauCeti.brouwerDegree f (ball x₀ δ) 0 := by
  let g : E → E := fun y ↦ f (x₀ + y)
  have hg : ContinuousOn g (closedBall (0 : E) δ) := by
    refine hf.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ ?_
    simpa [mem_closedBall_iff_norm] using hy
  have hgne : ∀ y ∈ sphere (0 : E) δ, g y ≠ 0 := fun y hy ↦ by
    refine hne (x₀ + y) ?_ ?_
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact (mem_sphere_zero_iff_norm.mp hy).le
    · intro heq
      have hy0 : y = 0 := by simpa using heq
      rw [hy0, mem_sphere_zero_iff_norm, norm_zero] at hy
      linarith
  have hidx_eq : pointIndex f x₀ = ballIndex g δ := by
    rw [pointIndex_eq_sphereDegree hδ hf hne,
      ballIndex_eq_sphereDegree hδ (hg.mono sphere_subset_closedBall) hgne]
    congr 1
    ext u
    simp [g]
  rw [hidx_eq, ballIndex_eq_brouwerDegree hδ hg hgne]
  let ψ : E ≃ₜ E := Homeomorph.addLeft x₀
  have hconj := TauCeti.brouwerDegree_conj_homeomorph ψ g (ball (0 : E) δ) 0
  have himg : ψ '' ball (0 : E) δ = ball x₀ δ := by
    ext z
    simp only [mem_image, mem_ball, dist_eq_norm, ψ, Homeomorph.coe_addLeft]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      refine ⟨z - x₀, ?_, add_sub_cancel x₀ z⟩
      simpa [sub_zero] using hz
  have hfn : ψ ∘ g ∘ ψ.symm = fun z ↦ x₀ + f z := by
    funext z
    change x₀ + f (x₀ + (-x₀ + z)) = x₀ + f z
    rw [add_neg_cancel_left]
  have hψ0 : ψ 0 = x₀ := by simp [ψ]
  rw [himg, hfn, hψ0] at hconj
  rw [← hconj, ← TauCeti.brouwerDegree_sub_const (fun z ↦ x₀ + f z) (ball x₀ δ) x₀]
  refine TauCeti.brouwerDegree_congr_on fun z _ ↦ ?_
  simp

/-- **Nondegenerate-zero index formula**: if `f` is continuous in a neighborhood of `x₀`,
`f x₀ = 0`, `HasFDerivAt f f' x₀`, and `f'.det ≠ 0`, then `pointIndex f x₀ = SignType.sign f'.det`.
-/
theorem pointIndex_eq_sign_det_of_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {f : E → E} {f' : E →L[ℝ] E} {x₀ : E}
    (hf : ∀ᶠ x in 𝓝 x₀, ContinuousAt f x) (hx₀ : f x₀ = 0)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    pointIndex f x₀ = SignType.sign f'.det := by
  have hev_ne : ∀ᶠ x in 𝓝[≠] x₀, f x ≠ 0 := by
    have h := hderiv.eventually_ne (c := f x₀)
      ⟨_, (f'.toContinuousLinearEquivOfDetNeZero hdet).antilipschitzWith⟩
    simpa [hx₀] using h
  rw [Metric.eventually_nhds_iff] at hf
  obtain ⟨ε₁, hε₁, hcont⟩ := hf
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε₂, hε₂, hne⟩ := hev_ne
  let δ := min ε₁ ε₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hε₁ hε₂)
  have hδ₁ : δ < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
  have hδ₂ : δ < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
  have hf_cb : ContinuousOn f (closedBall x₀ δ) := fun x hx ↦
    (hcont ((mem_closedBall.mp hx).trans_lt hδ₁)).continuousWithinAt
  have hne_cb : ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → f x ≠ 0 := fun x hx hne' ↦
    hne ((mem_closedBall.mp hx).trans_lt hδ₂) hne'
  rw [pointIndex_eq_brouwerDegree hδ hf_cb hne_cb]
  refine TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
    (by rwa [closure_ball x₀ hδ.ne']) (mem_ball_self hδ) hx₀ (fun x hx hfx ↦ ?_) hderiv hdet
  rw [closure_ball x₀ hδ.ne'] at hx
  by_contra hne'
  exact hne_cb x hx hne' hfx

end DegreeBridge

/-! ### Eigenvalue sign formula and Proposition 2.2 -/

section Prop22

/-- **Real-matrix determinant sign formula**: for a nonsingular real matrix `A`,
`sign(det A) = (-1)^m`, where `m = negRealEigenvalueCount A` is the number of complex eigenvalues
of `A` with strictly negative real part counted with algebraic multiplicity. -/
theorem sign_det_eq_neg_one_pow_negRealEigenvalueCount {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    (SignType.sign A.det : ℤ) = (-1 : ℤ) ^ negRealEigenvalueCount A := by
  let p : ℝ[X] := A.charpoly
  let pc : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := Matrix.charpoly_monic A
  have hpc_monic : pc.Monic := hp_monic.map (algebraMap ℝ ℂ)
  have hpc_deg : pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsplits : pc.Splits := IsAlgClosed.splits pc
  have hcard : pc.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hpc_deg]
  have hpc_prod : pc = (pc.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpc_monic
      (hcard.trans hpc_deg.symm)).symm
  -- Evaluate at `0` to obtain `(A.det : ℂ) = pc.roots.prod`.
  have hdet_prod : (A.det : ℂ) = pc.roots.prod := by
    have heval0 : pc.eval 0 = ((-1 : ℂ) ^ n) * (A.det : ℂ) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero]
      have h0 : A.det = (-1 : ℝ) ^ n * p.coeff 0 := by
        simpa [Fintype.card_fin] using Matrix.det_eq_sign_charpoly_coeff A
      have hmul : (-1 : ℝ) ^ n * A.det = p.coeff 0 := by
        rw [h0, ← mul_assoc, ← mul_pow]; norm_num
      have := congrArg (algebraMap ℝ ℂ) hmul.symm
      simpa using this
    have heval0' : pc.eval 0 = (-1 : ℂ) ^ n * pc.roots.prod := by
      conv_lhs => rw [hpc_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      have hmap : (pc.roots.map ((Polynomial.eval 0) ∘ fun a ↦ Polynomial.X - Polynomial.C a)) =
          pc.roots.map (fun a : ℂ ↦ (-1 : ℂ) * a) := by
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        simp
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id', hcard]
    have hne1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact mul_left_cancel₀ hne1 (heval0.symm.trans heval0')
  -- `0` is not a root since `A.det ≠ 0`.
  have hzero_notMem : (0 : ℂ) ∉ pc.roots := by
    intro h0
    have hprod0 : pc.roots.prod = 0 := Multiset.prod_eq_zero h0
    rw [hprod0] at hdet_prod
    exact hA (Complex.ofReal_eq_zero.mp hdet_prod)
  -- Conjugation preserves `pc.roots` with multiplicity because `pc` has real coefficients.
  have hconj_pc : pc.map (starRingEnd ℂ) = pc := by
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    rw [hcomp]
  have hconj_roots : pc.roots.map (starRingEnd ℂ) = pc.roots := by
    have hprod_conj :
        pc = ((pc.roots.map (starRingEnd ℂ)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      conv_lhs => rw [← hconj_pc, hpc_prod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ ↦ ?_
      simp
    have hroots := congrArg Polynomial.roots hprod_conj
    rw [Polynomial.roots_multiset_prod_X_sub_C] at hroots
    exact hroots.symm
  -- Partition `S = pc.roots` into 4 disjoint multisets.
  set S := pc.roots
  let S_pos := S.filter (fun z : ℂ ↦ z.im = 0 ∧ 0 < z.re)
  let S_neg := S.filter (fun z : ℂ ↦ z.im = 0 ∧ z.re < 0)
  let S_up := S.filter (fun z : ℂ ↦ 0 < z.im)
  let S_dn := S.filter (fun z : ℂ ↦ z.im < 0)
  have hS_split : S = S_pos + S_neg + S_up + S_dn := by
    ext z
    simp only [S_pos, S_neg, S_up, S_dn, Multiset.count_add, Multiset.count_filter]
    by_cases hz : z ∈ S
    · have hz0 : z ≠ 0 := fun h ↦ hzero_notMem (h ▸ hz)
      rcases lt_trichotomy z.im 0 with him | him | him
      · have h1 : ¬(z.im = 0 ∧ 0 < z.re) := fun h ↦ him.ne h.1
        have h2 : ¬(z.im = 0 ∧ z.re < 0) := fun h ↦ him.ne h.1
        have h3 : ¬(0 < z.im) := him.not_gt
        simp [h1, h2, h3, him]
      · have hre : z.re ≠ 0 := fun h ↦ hz0 (Complex.ext h him)
        rcases hre.lt_or_gt with hre' | hre'
        · have h1 : ¬(0 < z.re) := hre'.not_gt
          simp [him, hre', h1]
        · have h2 : ¬(z.re < 0) := hre'.not_gt
          simp [him, hre', h2]
      · have h1 : ¬(z.im = 0 ∧ 0 < z.re) := fun h ↦ him.ne' h.1
        have h2 : ¬(z.im = 0 ∧ z.re < 0) := fun h ↦ him.ne' h.1
        have h4 : ¬(z.im < 0) := him.not_gt
        simp [h1, h2, him, h4]
    · simp [Multiset.count_eq_zero_of_notMem hz]
  -- `S_dn = S_up.map (starRingEnd ℂ)`.
  have hS_dn_eq : S_dn = S_up.map (starRingEnd ℂ) := by
    ext z
    have hcount_conj : S.count (starRingEnd ℂ z) = S.count z := by
      have h1 := congrArg (fun M : Multiset ℂ ↦ M.count (starRingEnd ℂ z)) hconj_roots
      rw [Multiset.count_map_eq_count' (starRingEnd ℂ) S (starRingEnd ℂ).injective z] at h1
      exact h1.symm
    have h2 : (S_up.map (starRingEnd ℂ)).count z = S_up.count (starRingEnd ℂ z) := by
      have hinv : starRingEnd ℂ (starRingEnd ℂ z) = z := star_star z
      conv_lhs => rw [← hinv]
      exact Multiset.count_map_eq_count' (starRingEnd ℂ) S_up (starRingEnd ℂ).injective _
    rw [h2]
    simp only [S_dn, S_up, Multiset.count_filter, Complex.conj_im, Left.neg_pos_iff, hcount_conj]
  -- Evaluate the products of the four pieces as real numbers with controlled signs.
  have hprod_pos : ∃ r₁ : ℝ, 0 < r₁ ∧ S_pos.prod = (r₁ : ℂ) := by
    refine ⟨(S_pos.map Complex.re).prod, ?_, ?_⟩
    · refine Multiset.prod_pos fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact (Multiset.mem_filter.mp hz).2.2
    · rw [← Complex.coe_algebraMap, map_multiset_prod, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id' S_pos]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ ?_)
      have him : z.im = 0 := (Multiset.mem_filter.mp hz).2.1
      exact Complex.ext (by simp) (by simpa using him)
  have hprod_neg : ∃ r₂ : ℝ, 0 < r₂ ∧ S_neg.prod = (((-1 : ℝ) ^ S_neg.card * r₂ : ℝ) : ℂ) := by
    refine ⟨(S_neg.map fun z : ℂ ↦ -z.re).prod, ?_, ?_⟩
    · refine Multiset.prod_pos fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact neg_pos.mpr (Multiset.mem_filter.mp hz).2.2
    · push_cast
      rw [← Complex.coe_algebraMap, map_multiset_prod, Multiset.map_map]
      have hmap : S_neg = S_neg.map (fun z : ℂ ↦ (-1 : ℂ) * ((-z.re : ℝ) : ℂ)) := by
        conv_lhs => rw [← Multiset.map_id' S_neg]
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        have him : z.im = 0 := (Multiset.mem_filter.mp hz).2.1
        exact Complex.ext (by simp) (by simpa using him)
      conv_lhs => rw [hmap]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
      rfl
  have hprod_pair : ∃ r₃ : ℝ, 0 < r₃ ∧ (S_up + S_dn).prod = (r₃ : ℂ) := by
    refine ⟨‖S_up.prod‖ ^ 2, ?_, ?_⟩
    · have hne_up : S_up.prod ≠ 0 := by
        intro h0
        rcases Multiset.prod_eq_zero_iff.mp h0 with hz
        exact hzero_notMem (Multiset.mem_filter.mp hz).1
      exact sq_pos_of_pos (norm_pos_iff.mpr hne_up)
    · rw [Multiset.prod_add, hS_dn_eq, ← map_multiset_prod (starRingEnd ℂ), Complex.mul_conj']
      norm_cast
  obtain ⟨r₁, hr₁, hP₁⟩ := hprod_pos
  obtain ⟨r₂, hr₂, hP₂⟩ := hprod_neg
  obtain ⟨r₃, hr₃, hP₃⟩ := hprod_pair
  have hdet_eq : A.det = (-1 : ℝ) ^ S_neg.card * (r₁ * r₂ * r₃) := by
    apply Complex.ofReal_injective
    rw [hdet_prod, hS_split, add_assoc, Multiset.prod_add, Multiset.prod_add, hP₁, hP₂, hP₃]
    push_cast
    ring
  have hr_pos : 0 < r₁ * r₂ * r₃ := mul_pos (mul_pos hr₁ hr₂) hr₃
  have hsign_eq : (SignType.sign A.det : ℤ) = (-1 : ℤ) ^ S_neg.card := by
    rw [hdet_eq]
    rcases Nat.even_or_odd S_neg.card with heven | hodd
    · have h1 : (-1 : ℝ) ^ S_neg.card = 1 := heven.neg_one_pow
      have h2 : (-1 : ℤ) ^ S_neg.card = 1 := heven.neg_one_pow
      rw [h1, one_mul, h2, sign_pos hr_pos]
      rfl
    · have h1 : (-1 : ℝ) ^ S_neg.card = -1 := hodd.neg_one_pow
      have h2 : (-1 : ℤ) ^ S_neg.card = -1 := hodd.neg_one_pow
      rw [h1, neg_one_mul, h2, sign_neg (neg_lt_zero.mpr hr_pos)]
      rfl
  -- Compare `negRealEigenvalueCount A` with `S_neg.card` modulo 2.
  have hcount_neg : negRealEigenvalueCount A =
      S_neg.card + 2 * (S_up.filter (fun z : ℂ ↦ z.re < 0)).card := by
    rw [negRealEigenvalueCount_def]
    change (S.filter (fun z : ℂ ↦ z.re < 0)).card = _
    rw [hS_split, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, Multiset.card_add]
    have hpos_filt : S_pos.filter (fun z : ℂ ↦ z.re < 0) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz
      exact (Multiset.mem_filter.mp hz).2.2.not_gt
    have hneg_filt : S_neg.filter (fun z : ℂ ↦ z.re < 0) = S_neg := by
      rw [Multiset.filter_eq_self]
      intro z hz
      exact (Multiset.mem_filter.mp hz).2.2
    have hdn_filt : (S_dn.filter (fun z : ℂ ↦ z.re < 0)).card =
        (S_up.filter (fun z : ℂ ↦ z.re < 0)).card := by
      rw [hS_dn_eq, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hpos_filt, Multiset.card_zero, zero_add, hneg_filt, hdn_filt]
    omega
  rw [hsign_eq, hcount_neg, pow_add, pow_mul]
  norm_num

/-- **Proposition 2.2** (`ms.tex:93-95`, `\label{pro:2-2}`): for `n ≥ 1`, a nonsingular real
`n × n` matrix `A`, and a bounded continuous map `g : ℝ^n → ℝ^n`, there exists `r > 0` such that
`ballIndex (fun x ↦ A x + g x) r = (-1)^m`, where `m = negRealEigenvalueCount A`. -/
theorem exists_ballIndex_linear_add_eq {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (hbdd : Bornology.IsBounded (range g)) :
    ∃ r > 0, ballIndex (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x + g x) r =
      (-1 : ℤ) ^ negRealEigenvalueCount A := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  have hC_bound : ∀ x, ‖g x‖ ≤ max C 0 := fun x ↦ by
    have hx : g x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C := hC (mem_range_self x)
    rw [mem_closedBall_zero_iff] at hx
    exact hx.trans (le_max_left _ _)
  let e := A.toEuclideanCLE hA
  set K := ‖e.symm.toContinuousLinearMap‖ + 1
  have hK_pos : 0 < K := by positivity
  have hlower : ∀ x : EuclideanSpace ℝ (Fin n),
      K⁻¹ * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
    intro x
    have h1 : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
      have hx : x = e.symm.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
        rw [← Matrix.coe_toEuclideanCLE A hA]
        exact (e.symm_apply_apply x).symm
      conv_lhs => rw [hx]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖x‖ ≤ K * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    rw [inv_mul_le_iff₀ hK_pos]
    exact h2
  set r := K * (max C 0 + 1)
  have hr : 0 < r := mul_pos hK_pos (by positivity)
  refine ⟨r, hr, ?_⟩
  have hlt : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖g x‖ < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
    intro x hx
    have hxr : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hge := hlower x
    rw [hxr, inv_mul_cancel_left₀ hK_pos.ne'] at hge
    linarith [hC_bound x]
  rw [ballIndex_add_eq hr (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn
    hg.continuousOn hlt]
  have hneA : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x ≠ 0 := fun x hx h0 ↦ by
    have h := hlt x hx
    rw [h0, norm_zero] at h
    exact (norm_nonneg (g x)).not_gt h
  rw [ballIndex_eq_brouwerDegree hr (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn hneA]
  have huniq : ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x = 0 → x = 0 := fun x _ hx ↦ by
    rw [← Matrix.coe_toEuclideanCLE A hA] at hx
    exact (e.map_eq_zero_iff).mp hx
  rw [TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn (mem_ball_self hr) (map_zero _)
    huniq (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt
    (by rw [Matrix.det_toEuclideanCLM]; exact hA),
    Matrix.det_toEuclideanCLM, sign_det_eq_neg_one_pow_negRealEigenvalueCount A hA]

end Prop22

/-! ### Lemma 2.4: Boundary degree lemma -/

section Lemma24

/-- **Lemma 2.4** (`ms.tex:128-133`, Milnor's boundary degree lemma): let `M` be a compact oriented
Hausdorff smooth `(n + 1)`-manifold with boundary `K = ∂M`, let `N` be an oriented Hausdorff smooth
boundaryless `n`-manifold, and let `F : M → N` be `C²`. Then for every regular value `y : N` of
`F|_{∂M}`, the degree of `F|_{∂M}` at `y` vanishes. -/
theorem degreeAtRegularValue_boundary_eq_zero {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N] [T2Space N]
    (o' : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N (Fin n))
    {F : M → N} (hF : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 F)
    {y : N}
    (hy : let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ((𝓡∂ (n + 1)).boundary M) :=
        TauCeti.isManifold_boundary M
      TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (F ∘ (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M)) y) :
    let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ((𝓡∂ (n + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    TauCeti.degreeAtRegularValue (TauCeti.boundaryOrientation o) o'
      (F ∘ (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M)) y = 0 := by
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary M
  have hf_mdiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
      (F ∘ Subtype.val : ((𝓡∂ (n + 1)).boundary M) → N) :=
    (hF.of_le (by norm_num)).comp
      (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) M).contMDiff
  have hcomp_bdry : CompactSpace ((𝓡∂ (n + 1)).boundary M) :=
    isCompact_iff_compactSpace.mp
      ((𝓡∂ (n + 1)).isClosed_boundary (M := M) one_ne_zero).isCompact
  obtain ⟨V, hV, hdeg_int⟩ :=
    TauCeti.exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
      (TauCeti.boundaryOrientation o) o' hf_mdiff hf_mdiff.continuous.isProperMap hy
  obtain ⟨φ, hφV, hφ_int⟩ :=
    TauCeti.exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y hV
  have hφ_smooth : TauCeti.IsSmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ.1.1 :=
    φ.1.isSmoothForm
  have hφ_comp : IsCompact
      (_root_.tsupport (α := EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ) φ.1.1) :=
    (TauCeti.mem_compactlySupportedForms _).mp
      ((TauCeti.mem_compactlySupportedClosedForms _).mp φ.2).1
  have hφ_intbl : TauCeti.IntegrableTopForm φ.1.1 :=
    hφ_smooth.integrableTopForm hφ_comp (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdeg_eq := hdeg_int φ.1.1 hφ_intbl hφV
  rw [hφ_int, mul_one] at hdeg_eq
  -- By Stokes' theorem on `M`, `∫_{∂M} (F|_{∂M})^* φ = ∫_M d(F^* φ) = 0`.
  let ψ := TauCeti.mpullback (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F φ.1.1
  have hψ_bdry : TauCeti.boundaryRestriction ψ =
      TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (F ∘ Subtype.val) φ.1.1 :=
    TauCeti.boundaryRestriction_mpullback (hF.mdifferentiable (by norm_num)) φ.1.1
  have hψ_smooth : TauCeti.IsSmoothForm (𝓡∂ (n + 1)) 1 ψ :=
    (hφ_smooth.of_le (by simp)).mpullback hF
  have hψ_comp : IsCompact
      (_root_.tsupport (α := EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ) ψ) :=
    (isClosed_tsupport _).isCompact
  have hφ_closed : TauCeti.mextDeriv φ.1.1 = 0 :=
    TauCeti.mextDeriv_eq_zero_of_finrank_le (by simp) φ.1.1
  have hψ_closed : TauCeti.mextDeriv ψ = 0 :=
    (hφ_smooth.of_le (by simp)).mextDeriv_mpullback_eq_zero hφ_closed hF
  have hstokes := TauCeti.integralTopForm_mextDeriv o hψ_smooth hψ_comp
  rw [hψ_closed, TauCeti.integralTopForm_zero, hψ_bdry, hdeg_eq] at hstokes
  exact Int.cast_eq_zero.mp hstokes.symm

end Lemma24

/-! ### Theorem 2.3: Sum of local indices equals ball index -/

section Thm23

/-- **Finiteness of isolated zeros in a closed ball**: if `f` is continuous on `closedBall 0 r` and
every zero of `f` in `closedBall 0 r` is isolated, then `{x ∈ closedBall 0 r | f x = 0}` is finite.
-/
theorem finite_zeros_in_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {r : ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) r))
    (hiso : ∀ x ∈ closedBall (0 : E) r, f x = 0 → ∀ᶠ y in 𝓝[≠] x, f y ≠ 0) :
    {x ∈ closedBall (0 : E) r | f x = 0}.Finite := by
  have hclosed : IsClosed {x ∈ closedBall (0 : E) r | f x = 0} :=
    hf.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := (0 : E)))
  have hcompact : IsCompact {x ∈ closedBall (0 : E) r | f x = 0} :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset hclosed fun _ hx ↦ hx.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun x hx ↦ ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [hiso x hx.1 hx.2] with y hy hyZ
  exact hy hyZ.2

/-- **Theorem 2.3** (`ms.tex:113-123`, `\label{th:2-3}`): if `f` is continuous on `closedBall 0 r`
(`r > 0`), nonvanishing on `sphere 0 r`, and has only isolated zeros in `closedBall 0 r`, then the
sum of the local indices `pointIndex f x` over all zeros `x` of `f` in `closedBall 0 r` equals
`ballIndex f r`. -/
theorem sum_pointIndex_eq_ballIndex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {f : E → E} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall (0 : E) r))
    (hne : ∀ x ∈ sphere (0 : E) r, f x ≠ 0)
    (hiso : ∀ x ∈ closedBall (0 : E) r, f x = 0 → ∀ᶠ y in 𝓝[≠] x, f y ≠ 0)
    (hfin : {x ∈ closedBall (0 : E) r | f x = 0}.Finite) :
    ∑ x ∈ hfin.toFinset, pointIndex f x = ballIndex f r := by
  rw [ballIndex_eq_brouwerDegree hr hf hne]
  set d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  have hd : Module.finrank ℝ V = d := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  let L : E ≃L[ℝ] V :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let o : TauCeti.HomologicalOrientation V V d :=
    (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hd).some
  have hf_ball : ContinuousOn f (ball (0 : E) r) := hf.mono ball_subset_closedBall
  rw [TauCeti.brouwerDegree_def f (ball (0 : E) r) 0 L o,
    dite_eq_left_of_eq_true (eq_true ⟨isOpen_ball, hf_ball⟩)]
  let U : TopologicalSpace.Opens V :=
    ⟨L '' ball (0 : E) r, L.toHomeomorph.isOpen_image.2 isOpen_ball⟩
  let gU : C(U, V) :=
    ⟨fun y : U ↦ L (f (L.symm y.1)),
      L.continuous.comp <| hf_ball.comp_continuous
        (L.symm.continuous.comp continuous_subtype_val) fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          rwa [← hxy, L.symm_apply_apply]⟩
  have hz_ball : ∀ x ∈ closedBall (0 : E) r, f x = 0 → x ∈ ball (0 : E) r := fun x hx hfx ↦ by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hx
    refine lt_of_le_of_ne hx fun heq ↦ hne x (mem_sphere_zero_iff_norm.mpr heq) hfx
  have hmemU (y : U) : gU y = L 0 ↔ f (L.symm y.1) = 0 := by
    simp [gU]
  have hy_ball (y : U) : L.symm y.1 ∈ ball (0 : E) r := by
    rcases y.2 with ⟨x, hx, hxy⟩
    rwa [← hxy, L.symm_apply_apply]
  have hfinU : (gU ⁻¹' {L 0}).Finite := by
    refine (hfin.preimage (f := fun y : U ↦ L.symm y.1) (fun y₁ _ y₂ _ hy ↦ Subtype.ext ?_)).subset
      fun y hy ↦ ⟨ball_subset_closedBall (hy_ball y), (hmemU y).1 hy⟩
    simpa using congrArg L hy
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o hd hd gU hfinU]
  symm
  refine Finset.sum_bij (fun (y : U) _ ↦ L.symm y.1) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finite.mem_toFinset] at hy ⊢
    exact ⟨ball_subset_closedBall (hy_ball y), (hmemU y).1 hy⟩
  · intro y₁ _ y₂ _ hy
    exact Subtype.ext (by simpa using congrArg L hy)
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    refine ⟨⟨L x, x, hz_ball x hx.1 hx.2, rfl⟩, ?_, by simp⟩
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hmemU]
    simpa using hx.2
  · intro y hy
    rw [Finite.mem_toFinset] at hy
    set x := L.symm y.1
    have hx_ball : x ∈ ball (0 : E) r := hy_ball y
    have hfx : f x = 0 := (hmemU y).1 hy
    -- Pick a small ball `closedBall x δ ⊆ ball 0 r` isolating `x`.
    have hball_nhds : ball (0 : E) r ∈ 𝓝 x := isOpen_ball.mem_nhds hx_ball
    obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hball_nhds
    have hiso_x := hiso x (ball_subset_closedBall hx_ball) hfx
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso_x
    obtain ⟨ε₂, hε₂, hne₂⟩ := hiso_x
    let δ := min ε₁ ε₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hε₁ hε₂)
    have hδ₁ : δ < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
    have hδ₂ : δ < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
    have hcb_sub : closedBall x δ ⊆ ball (0 : E) r := fun z hz ↦
      hsub₁ ((mem_closedBall.mp hz).trans_lt hδ₁)
    have hne_cb : ∀ z ∈ closedBall x δ, z ≠ x → f z ≠ 0 := fun z hz hzx ↦
      hne₂ ((mem_closedBall.mp hz).trans_lt hδ₂) hzx
    have hf_sub : ContinuousOn f (ball x δ) := hf_ball.mono (ball_subset_closedBall.trans hcb_sub)
    rw [pointIndex_eq_brouwerDegree hδ (hf_ball.mono hcb_sub) hne_cb,
      TauCeti.brouwerDegree_def f (ball x δ) 0 L o,
      dite_eq_left_of_eq_true (eq_true ⟨isOpen_ball, hf_sub⟩)]
    -- Compare the local degree on `W = L '' ball x δ ⊆ U` with `localIndex gU y`.
    let W : TopologicalSpace.Opens V :=
      ⟨L '' ball x δ, L.toHomeomorph.isOpen_image.2 isOpen_ball⟩
    have hWU : (W : Set V) ⊆ (U : Set V) :=
      image_mono (ball_subset_closedBall.trans hcb_sub)
    let jWU : C(W, U) := ⟨fun z ↦ ⟨z.1, hWU z.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hjWU : IsOpenEmbedding jWU :=
      IsOpenEmbedding.of_comp jWU U.isOpenEmbedding' W.isOpenEmbedding'
    have hyW : y.1 ∈ (W : Set V) := ⟨x, mem_ball_self hδ, L.apply_symm_apply y.1⟩
    let yW : W := ⟨y.1, hyW⟩
    have hjWU_yW : jWU yW = y := Subtype.ext rfl
    let gW : C(W, V) := gU.comp jWU
    change (o.comap U.isOpenEmbedding').localIndex o gU y =
      (o.comap W.isOpenEmbedding').localDegree o hd gW (L 0)
    have hfibW : gW ⁻¹' {L 0} = {yW} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, gW, ContinuousMap.comp_apply, Subtype.ext_iff]
      constructor
      · intro hgz
        have hfLz : f (L.symm z.1) = 0 := by simpa [gU, jWU] using hgz
        rcases z.2 with ⟨w, hw, hwz⟩
        have hLw : L.symm z.1 = w := by rw [← hwz, L.symm_apply_apply]
        have hwx : w = x := by
          by_contra hne'
          exact hne_cb w (ball_subset_closedBall hw) hne' (hLw ▸ hfLz)
        rw [← hwz, hwx]
        exact L.apply_symm_apply y.1
      · intro hz
        have hzy : z.1 = y.1 := hz
        simp [gU, jWU, hzy, x, hfx]
    rw [(o.comap W.isOpenEmbedding').localDegree_eq_localIndex o hd hd gW hfibW]
    have hcomap_eq : o.comap W.isOpenEmbedding' = (o.comap U.isOpenEmbedding').comap hjWU :=
      (TauCeti.HomologicalOrientation.comap_comap o U.isOpenEmbedding' hjWU).symm
    rw [hcomap_eq, ← hjWU_yW]
    exact (localIndex_comap_isOpenEmbedding hd (o.comap U.isOpenEmbedding') o hjWU gU yW
      fun z hz ↦ by
        have hz' : z ∈ gW ⁻¹' {L 0} := by
          simpa [gW, gU, jWU, yW, x, hfx] using hz
        rw [hfibW, mem_singleton_iff] at hz'
        exact hz').symm

end Thm23

end Papers.arxiv_2101_07474
