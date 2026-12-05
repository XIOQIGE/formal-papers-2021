module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hyperplane families, envelopes, and creativity

This module formalizes the foundational definitions, canonical tangent/cotangent
identifications on the unit sphere, and basic properties from Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), in Lean with
standard axioms.

## Main declarations

* `AmbientSpace`, `UnitSphere`: Euclidean space `ℝⁿ⁺¹` and the unit sphere `Sⁿ`.
* `hyperplane`, `hyperplaneFamily`: the affine hyperplane `H_{(P, v)}` and the family
  `H_{(φ, ν)}` parametrized by an `n`-manifold `N`.
* `IsGaussMap`, `IsFrontal`, `IsEnvelope`, `CreatesEnvelope`, `CreatesUniqueEnvelope`:
  frontal mappings, Gauss mappings, envelopes created by a hyperplane family, and existence /
  uniqueness of created envelopes.
* `supportFn`: the signed distance / support function `γ̃(x) = ⟪φ x, ν x⟫` along the family.
* `sphereTangentCLE`, `cotangentToAmbient`, `ambientToCotangent`: canonical identifications of
  `T_X Sⁿ` and `T*_X Sⁿ` with the orthogonal complement `(ℝ ∙ X)ᗮ ⊆ ℝⁿ⁺¹`, together with their
  smoothness on the total space (`contMDiff_cotangentToAmbient`, `contMDiff_ambientToCotangent`).
* `IsCreator`, `IsCreative`: the creativity condition via a smooth section of `T*Sⁿ` over `ν`
  whose pullback along `ν` equals `dγ̃`, together with its ambient characterization
  `isCreator_iff_ambient` / `isCreative_iff_ambient`.
* Basic properties and examples: `hyperplane_eq_iff`, `const_isEnvelope`,
  `isEnvelope_self_iff_isGaussMap`, `isEnvelope_self_iff_isFrontal`, `isCreative_of_comp`,
  `not_isCreative_const_sq`, `isCreative_reparam_iff`, `isCreative_congr_hyperplaneFamily`.

## Source correspondence

* Ambient setup, Definition 1, and frontal/Gauss-mapping characterizations: Section 1.
* Definition 2 and canonical identifications on `Sⁿ`: Section 1.
* Basic remarks, composition criterion, non-creative example `φ(t) = t^2 ν(t)` with
  classical discriminant, and invariance under reparametrization and choice of generators:
  Section 1, Remark 1.1 and following observations.
-/

public section

open Bundle FiberBundle Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Ambient space, unit sphere, and hyperplane families -/

/-- The `(n + 1)`-dimensional Euclidean ambient space `ℝⁿ⁺¹`. -/
abbrev AmbientSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The `n`-dimensional unit sphere `Sⁿ` inside `AmbientSpace n`. -/
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : AmbientSpace n) 1

section UnitSphereBasics

variable {n : ℕ}

/-- Every point of `UnitSphere n` has squared norm `1`. -/
theorem unitSphere_inner_self (v : UnitSphere n) :
    ⟪(v : AmbientSpace n), (v : AmbientSpace n)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]

/-- Every point of `UnitSphere n` is nonzero in `AmbientSpace n`. -/
theorem unitSphere_ne_zero (v : UnitSphere n) : (v : AmbientSpace n) ≠ 0 :=
  ne_zero_of_mem_unit_sphere v

/-- No point of `UnitSphere n` equals its own antipode. -/
theorem unitSphere_ne_neg (v : UnitSphere n) : v ≠ -v :=
  ne_neg_of_mem_unit_sphere ℝ v

end UnitSphereBasics

section Hyperplane

variable {n : ℕ}

/-- The affine hyperplane through `P : AmbientSpace n` with unit normal `v : UnitSphere n`. -/
def hyperplane (P : AmbientSpace n) (v : UnitSphere n) : Set (AmbientSpace n) :=
  {X : AmbientSpace n | ⟪X - P, (v : AmbientSpace n)⟫_ℝ = 0}

/-- Unfolding lemma for `hyperplane`. -/
theorem hyperplane_def (P : AmbientSpace n) (v : UnitSphere n) :
    hyperplane P v = {X : AmbientSpace n | ⟪X - P, (v : AmbientSpace n)⟫_ℝ = 0} := by
  rw [hyperplane]

/-- Membership in an affine hyperplane `hyperplane P v`. -/
@[simp]
theorem mem_hyperplane_iff {P X : AmbientSpace n} {v : UnitSphere n} :
    X ∈ hyperplane P v ↔ ⟪X - P, (v : AmbientSpace n)⟫_ℝ = 0 := by
  rw [hyperplane]
  rfl

/-- Membership in `hyperplane P v` expressed as equality of projections onto `v`. -/
theorem mem_hyperplane_iff_inner_eq {P X : AmbientSpace n} {v : UnitSphere n} :
    X ∈ hyperplane P v ↔ ⟪X, (v : AmbientSpace n)⟫_ℝ = ⟪P, (v : AmbientSpace n)⟫_ℝ := by
  rw [mem_hyperplane_iff, inner_sub_left, sub_eq_zero]

/-- The base point `P` lies in `hyperplane P v`. -/
theorem self_mem_hyperplane (P : AmbientSpace n) (v : UnitSphere n) : P ∈ hyperplane P v := by
  simp [mem_hyperplane_iff]

/-- Every affine hyperplane `hyperplane P v` is nonempty. -/
theorem hyperplane_nonempty (P : AmbientSpace n) (v : UnitSphere n) :
    (hyperplane P v).Nonempty :=
  ⟨P, self_mem_hyperplane P v⟩

/-- Two affine hyperplanes coincide if and only if their unit normals agree up to sign and their
base points have the same inner product against the normal. -/
theorem hyperplane_eq_iff {P₁ P₂ : AmbientSpace n} {v₁ v₂ : UnitSphere n} :
    hyperplane P₁ v₁ = hyperplane P₂ v₂ ↔
      (v₁ = v₂ ∨ v₁ = -v₂) ∧
        ⟪P₁, (v₁ : AmbientSpace n)⟫_ℝ = ⟪P₂, (v₁ : AmbientSpace n)⟫_ℝ := by
  constructor
  · intro h
    have hP₁ : P₁ ∈ hyperplane P₂ v₂ := h ▸ self_mem_hyperplane P₁ v₁
    have hP₂ : P₂ ∈ hyperplane P₁ v₁ := h.symm ▸ self_mem_hyperplane P₂ v₂
    have h_inner : ⟪P₁, (v₁ : AmbientSpace n)⟫_ℝ = ⟪P₂, (v₁ : AmbientSpace n)⟫_ℝ :=
      (mem_hyperplane_iff_inner_eq.mp hP₂).symm
    have hv : v₁ = v₂ ∨ v₁ = -v₂ := by
      have horth : (v₂ : AmbientSpace n) ∈ (ℝ ∙ (v₁ : AmbientSpace n))ᗮᗮ := by
        intro w hw
        have hw1 : P₁ + w ∈ hyperplane P₁ v₁ := by
          rw [mem_hyperplane_iff, add_sub_cancel_left,
            (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw]
        have hw2 : P₁ + w ∈ hyperplane P₂ v₂ := h ▸ hw1
        rw [mem_hyperplane_iff, add_sub_right_comm, inner_add_left,
          mem_hyperplane_iff.mp hP₁, zero_add] at hw2
        exact hw2
      rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at horth
      obtain ⟨c, hc⟩ := horth
      have hnorm : |c| = 1 := by
        have h1 : ‖c • (v₁ : AmbientSpace n)‖ = 1 := by
          simpa only [hc] using norm_eq_of_mem_sphere v₂
        simpa [norm_smul, norm_eq_of_mem_sphere v₁] using h1
      rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
      · left
        exact Subtype.ext (by simpa using hc)
      · right
        exact Subtype.ext (by
          have h' : -(v₁ : AmbientSpace n) = (v₂ : AmbientSpace n) := by simpa using hc
          rw [coe_neg_sphere]
          exact neg_eq_iff_eq_neg.mp h')
    exact ⟨hv, h_inner⟩
  · rintro ⟨hv | hv, h_inner⟩
    · subst hv
      ext X
      simp only [mem_hyperplane_iff_inner_eq, h_inner]
    · subst hv
      simp only [coe_neg_sphere, inner_neg_right, neg_inj] at h_inner
      ext X
      simp only [mem_hyperplane_iff_inner_eq, coe_neg_sphere, inner_neg_right, neg_inj, h_inner]

/-- A parametrized family of affine hyperplanes `x ↦ hyperplane (φ x) (ν x)`. -/
def hyperplaneFamily {N : Type*} (φ : N → AmbientSpace n) (ν : N → UnitSphere n) :
    N → Set (AmbientSpace n) :=
  fun x ↦ hyperplane (φ x) (ν x)

/-- Evaluation of `hyperplaneFamily` at a parameter point. -/
@[simp]
theorem hyperplaneFamily_apply {N : Type*} (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (x : N) :
    hyperplaneFamily φ ν x = hyperplane (φ x) (ν x) := by
  rw [hyperplaneFamily]

end Hyperplane

/-! ### Frontals, Gauss mappings, envelopes, and support functions -/

section EnvelopeDefs

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A smooth map `ν : N → UnitSphere n` is a **Gauss mapping** of a smooth map
`f : N → AmbientSpace n` if the differential `df_x(v)` is orthogonal to `ν x` for every
`x ∈ N` and every tangent vector `v ∈ T_x N`. -/
structure IsGaussMap (f : N → AmbientSpace n) (ν : N → UnitSphere n) : Prop where
  smooth_f : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ f
  smooth_ν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν
  orthogonal : ∀ x (v : TangentSpace (𝓡 n) x),
    ⟪mvfderiv (𝓡 n) f x v, (ν x : AmbientSpace n)⟫_ℝ = 0

/-- Characterization of `IsGaussMap` as a conjunction. -/
theorem isGaussMap_iff {f : N → AmbientSpace n} {ν : N → UnitSphere n} :
    IsGaussMap f ν ↔
      ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ f ∧
        ContMDiff (𝓡 n) (𝓡 n) ∞ ν ∧
        ∀ x (v : TangentSpace (𝓡 n) x),
          ⟪mvfderiv (𝓡 n) f x v, (ν x : AmbientSpace n)⟫_ℝ = 0 :=
  ⟨fun h ↦ ⟨h.smooth_f, h.smooth_ν, h.orthogonal⟩, fun ⟨hf, hν, ho⟩ ↦ ⟨hf, hν, ho⟩⟩

/-- Negating a Gauss mapping preserves the Gauss-mapping relation. -/
theorem IsGaussMap.neg {f : N → AmbientSpace n} {ν : N → UnitSphere n} (h : IsGaussMap f ν) :
    IsGaussMap f (fun x ↦ -ν x) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  exact ⟨h.smooth_f, (contMDiff_neg_sphere (E := AmbientSpace n) (n := n)).comp h.smooth_ν,
    fun x v ↦ by rw [coe_neg_sphere, inner_neg_right, h.orthogonal x v, neg_zero]⟩

/-- A smooth mapping `f : N → AmbientSpace n` is a **frontal** if it admits a Gauss mapping
`ν : N → UnitSphere n`. -/
def IsFrontal (f : N → AmbientSpace n) : Prop :=
  ∃ ν : N → UnitSphere n, IsGaussMap f ν

/-- Unfolding lemma for `IsFrontal`. -/
theorem isFrontal_def {f : N → AmbientSpace n} :
    IsFrontal f ↔ ∃ ν : N → UnitSphere n, IsGaussMap f ν := by
  rw [IsFrontal]

/-- A mapping `f : N → AmbientSpace n` is an **envelope created by** the hyperplane family
`hyperplaneFamily φ ν` if `f x ∈ hyperplane (φ x) (ν x)` for all `x` and `ν` is a Gauss mapping
of `f`. -/
structure IsEnvelope (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (f : N → AmbientSpace n) : Prop where
  mem_hyperplane : ∀ x, f x ∈ hyperplane (φ x) (ν x)
  isGaussMap : IsGaussMap f ν

/-- Characterization of `IsEnvelope` in terms of hyperplane incidence and `IsGaussMap`. -/
theorem isEnvelope_iff_isGaussMap {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} :
    IsEnvelope φ ν f ↔ (∀ x, f x ∈ hyperplane (φ x) (ν x)) ∧ IsGaussMap f ν :=
  ⟨fun h ↦ ⟨h.mem_hyperplane, h.isGaussMap⟩, fun ⟨hm, hg⟩ ↦ ⟨hm, hg⟩⟩

/-- Every envelope created by a hyperplane family is a frontal. -/
theorem IsEnvelope.isFrontal {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) : IsFrontal f :=
  ⟨ν, hf.isGaussMap⟩

/-- The envelope map `f` of an envelope is smooth. -/
theorem IsEnvelope.smooth_f {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ f :=
  hf.isGaussMap.smooth_f

/-- The normal map `ν` of an envelope is smooth. -/
theorem IsEnvelope.smooth_ν {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ ν :=
  hf.isGaussMap.smooth_ν

/-- A hyperplane family **creates an envelope** if there exists at least one envelope `f`. -/
def CreatesEnvelope (φ : N → AmbientSpace n) (ν : N → UnitSphere n) : Prop :=
  ∃ f : N → AmbientSpace n, IsEnvelope φ ν f

/-- Unfolding lemma for `CreatesEnvelope`. -/
theorem createsEnvelope_def {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesEnvelope φ ν ↔ ∃ f : N → AmbientSpace n, IsEnvelope φ ν f := by
  rw [CreatesEnvelope]

/-- A hyperplane family **creates a unique envelope** if there exists a unique envelope `f`. -/
def CreatesUniqueEnvelope (φ : N → AmbientSpace n) (ν : N → UnitSphere n) : Prop :=
  ∃! f : N → AmbientSpace n, IsEnvelope φ ν f

/-- Unfolding lemma for `CreatesUniqueEnvelope`. -/
theorem createsUniqueEnvelope_def {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesUniqueEnvelope φ ν ↔ ∃! f : N → AmbientSpace n, IsEnvelope φ ν f := by
  rw [CreatesUniqueEnvelope]

/-- Uniquely creating an envelope implies creating an envelope. -/
theorem CreatesUniqueEnvelope.createsEnvelope {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (h : CreatesUniqueEnvelope φ ν) : CreatesEnvelope φ ν :=
  let ⟨f, hf, _⟩ := h
  ⟨f, hf⟩

end EnvelopeDefs

section SupportFn

variable {n : ℕ} {N : Type*}

/-- The support / signed-distance function `γ̃(x) = ⟪φ x, ν x⟫` along a hyperplane family. -/
def supportFn (φ : N → AmbientSpace n) (ν : N → UnitSphere n) : N → ℝ :=
  fun x ↦ ⟪φ x, (ν x : AmbientSpace n)⟫_ℝ

/-- Evaluation of `supportFn`. -/
@[simp]
theorem supportFn_apply (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (x : N) :
    supportFn φ ν x = ⟪φ x, (ν x : AmbientSpace n)⟫_ℝ := by
  rw [supportFn]

/-- For any envelope `f` of `(φ, ν)`, the projection `⟪f x, ν x⟫` equals `supportFn φ ν x`. -/
theorem IsEnvelope.inner_eq_supportFn [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) (x : N) :
    ⟪f x, (ν x : AmbientSpace n)⟫_ℝ = supportFn φ ν x :=
  mem_hyperplane_iff_inner_eq.mp (hf.mem_hyperplane x)

/-- If `φ` and `ν` are smooth, then `supportFn φ ν` is smooth. -/
theorem contMDiff_supportFn [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ)
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (fun x ↦ (ν x : AmbientSpace n)) :=
    contMDiff_coe_sphere.comp hν
  have hpair : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n × AmbientSpace n) ∞
      (fun x ↦ (φ x, (ν x : AmbientSpace n))) :=
    hφ.prodMk_space hcoe
  have hinner : ContDiff ℝ ∞ (fun p : AmbientSpace n × AmbientSpace n ↦ ⟪p.1, p.2⟫_ℝ) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := AmbientSpace n)).contDiff
  exact hinner.contMDiff.comp hpair

/-- For any envelope `f` of `(φ, ν)`, `supportFn φ ν` is smooth even without assuming smoothness
of the tangential part of `φ`. -/
theorem IsEnvelope.smooth_supportFn [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := by
  have heq : supportFn φ ν = supportFn f ν :=
    funext fun x ↦ (hf.inner_eq_supportFn x).symm
  rw [heq]
  exact contMDiff_supportFn hf.smooth_f hf.smooth_ν

end SupportFn

/-! ### Canonical tangent and cotangent identifications on the unit sphere -/

section SphereIdentifications

variable {n : ℕ}

/-- Canonical continuous linear equivalence identifying `TangentSpace (𝓡 n) X` with the
orthogonal complement `(ℝ ∙ (X : AmbientSpace n))ᗮ ⊆ AmbientSpace n` via the differential of
the sphere inclusion. -/
def sphereTangentCLE (X : UnitSphere n) :
    TangentSpace (𝓡 n) X ≃L[ℝ] (ℝ ∙ (X : AmbientSpace n))ᗮ :=
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  (TauCeti.sphereTangentEquiv X).toContinuousLinearEquiv

/-- In the ambient space, `sphereTangentCLE X v` is the manifold derivative of the sphere
inclusion applied to `v`. -/
@[simp]
theorem coe_sphereTangentCLE_apply (X : UnitSphere n) (v : TangentSpace (𝓡 n) X) :
    (sphereTangentCLE X v : AmbientSpace n) =
      mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  rw [sphereTangentCLE, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TauCeti.coe_sphereTangentEquiv_apply, mvfderiv_apply_eq_mfderiv_apply]

/-- `sphereTangentCLE X` preserves the Euclidean inner product against the round metric
(represented in the ambient space via the differential of the inclusion). -/
theorem inner_sphereTangentCLE (X : UnitSphere n) (v w : TangentSpace (𝓡 n) X) :
    ⟪(sphereTangentCLE X v : AmbientSpace n), (sphereTangentCLE X w : AmbientSpace n)⟫_ℝ =
      ⟪mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v,
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X w⟫_ℝ := by
  simp only [coe_sphereTangentCLE_apply]

/-- Every image of `sphereTangentCLE X` is orthogonal to `X`. -/
theorem sphereTangentCLE_orthogonal (X : UnitSphere n) (v : TangentSpace (𝓡 n) X) :
    ⟪(sphereTangentCLE X v : AmbientSpace n), (X : AmbientSpace n)⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (sphereTangentCLE X v).2

/-- Canonical embedding of the cotangent space `TangentSpace (𝓡 n) X →L[ℝ] ℝ` into
`AmbientSpace n` via the Riesz representation on `(ℝ ∙ (X : AmbientSpace n))ᗮ`. -/
def cotangentToAmbient (X : UnitSphere n) :
    (TangentSpace (𝓡 n) X →L[ℝ] ℝ) →L[ℝ] AmbientSpace n :=
  let _ : CompleteSpace (ℝ ∙ (X : AmbientSpace n))ᗮ := FiniteDimensional.completeSpace ℝ _
  let dualMap : (TangentSpace (𝓡 n) X →L[ℝ] ℝ) →L[ℝ] ((ℝ ∙ (X : AmbientSpace n))ᗮ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ ∙ (X : AmbientSpace n))ᗮ
      (TangentSpace (𝓡 n) X) ℝ).flip (sphereTangentCLE X).symm.toContinuousLinearMap
  (ℝ ∙ (X : AmbientSpace n))ᗮ.subtypeL.comp
    ((InnerProductSpace.toDual ℝ (ℝ ∙ (X : AmbientSpace n))ᗮ).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp dualMap)

/-- The image of a covector under `cotangentToAmbient X` is orthogonal to `X`. -/
@[simp]
theorem cotangentToAmbient_orthogonal (X : UnitSphere n)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) :
    ⟪cotangentToAmbient X η, (X : AmbientSpace n)⟫_ℝ = 0 := by
  let _ : CompleteSpace (ℝ ∙ (X : AmbientSpace n))ᗮ := FiniteDimensional.completeSpace ℝ _
  let u : (ℝ ∙ (X : AmbientSpace n))ᗮ :=
    (InnerProductSpace.toDual ℝ (ℝ ∙ (X : AmbientSpace n))ᗮ).symm
      (η.comp (sphereTangentCLE X).symm.toContinuousLinearMap)
  have hu : cotangentToAmbient X η = (u : AmbientSpace n) := by
    rw [cotangentToAmbient]
    rfl
  rw [hu, real_inner_comm]
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp u.2

/-- Pairing the ambient vector `cotangentToAmbient X η` with the tangent pushforward of `v`
recovers `η v`. -/
theorem inner_cotangentToAmbient_mfderiv (X : UnitSphere n)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) (v : TangentSpace (𝓡 n) X) :
    ⟪cotangentToAmbient X η,
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v⟫_ℝ = η v := by
  let _ : CompleteSpace (ℝ ∙ (X : AmbientSpace n))ᗮ := FiniteDimensional.completeSpace ℝ _
  rw [← coe_sphereTangentCLE_apply X v]
  have hu : cotangentToAmbient X η =
      (((InnerProductSpace.toDual ℝ (ℝ ∙ (X : AmbientSpace n))ᗮ).symm
        (η.comp (sphereTangentCLE X).symm.toContinuousLinearMap) :
        (ℝ ∙ (X : AmbientSpace n))ᗮ) : AmbientSpace n) := by
    rw [cotangentToAmbient]
    rfl
  rw [hu, ← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- `cotangentToAmbient X` is injective. -/
theorem cotangentToAmbient_injective (X : UnitSphere n) :
    Function.Injective (cotangentToAmbient X) := by
  intro η₁ η₂ h
  ext v
  rw [← inner_cotangentToAmbient_mfderiv X η₁ v, h, inner_cotangentToAmbient_mfderiv X η₂ v]

/-- An ambient vector equals `cotangentToAmbient X η` if and only if it is orthogonal to `X` and
pairs with `d(Subtype.val)_X v` to give `η v` for every `v`. -/
theorem eq_cotangentToAmbient_iff {X : UnitSphere n} {η : TangentSpace (𝓡 n) X →L[ℝ] ℝ}
    {w : AmbientSpace n} :
    w = cotangentToAmbient X η ↔
      ⟪w, (X : AmbientSpace n)⟫_ℝ = 0 ∧
        ∀ v : TangentSpace (𝓡 n) X,
          ⟪w, mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v⟫_ℝ = η v := by
  constructor
  · rintro rfl
    exact ⟨cotangentToAmbient_orthogonal X η, fun v ↦ inner_cotangentToAmbient_mfderiv X η v⟩
  · rintro ⟨hw_orth, hw_pair⟩
    have hw_mem : w ∈ (ℝ ∙ (X : AmbientSpace n))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hw_orth
    have hc_mem : cotangentToAmbient X η ∈ (ℝ ∙ (X : AmbientSpace n))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact cotangentToAmbient_orthogonal X η
    let w' : (ℝ ∙ (X : AmbientSpace n))ᗮ := ⟨w, hw_mem⟩
    let c' : (ℝ ∙ (X : AmbientSpace n))ᗮ := ⟨cotangentToAmbient X η, hc_mem⟩
    suffices w' = c' from congrArg Subtype.val this
    apply ext_inner_right ℝ
    intro u
    let v : TangentSpace (𝓡 n) X := (sphereTangentCLE X).symm u
    have hu : (u : AmbientSpace n) =
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v := by
      rw [← coe_sphereTangentCLE_apply X v, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Submodule.coe_inner, w', c', hu]
    rw [hw_pair v, inner_cotangentToAmbient_mfderiv X η v]

/-- Canonical projection from `AmbientSpace n` to the cotangent space
`TangentSpace (𝓡 n) X →L[ℝ] ℝ`, obtained by pulling back `⟪w, ·⟫` along the differential of the
sphere inclusion. -/
def ambientToCotangent (X : UnitSphere n) :
    AmbientSpace n →L[ℝ] (TangentSpace (𝓡 n) X →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace (𝓡 n) X) (AmbientSpace n) ℝ).flip
    (mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X)).comp
    (innerSL ℝ)

/-- Evaluation of `ambientToCotangent X w` on a tangent vector `v`. -/
@[simp]
theorem ambientToCotangent_apply (X : UnitSphere n) (w : AmbientSpace n)
    (v : TangentSpace (𝓡 n) X) :
    ambientToCotangent X w v =
      ⟪w, mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X v⟫_ℝ := by
  rw [ambientToCotangent]
  rfl

/-- `ambientToCotangent X` is a left inverse to `cotangentToAmbient X`. -/
@[simp]
theorem ambientToCotangent_cotangentToAmbient (X : UnitSphere n)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) :
    ambientToCotangent X (cotangentToAmbient X η) = η := by
  ext v
  rw [ambientToCotangent_apply, inner_cotangentToAmbient_mfderiv]

/-- `ambientToCotangent X` annihilates `X`. -/
@[simp]
theorem ambientToCotangent_self (X : UnitSphere n) :
    ambientToCotangent X (X : AmbientSpace n) = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  ext v
  simp only [ambientToCotangent_apply, zero_apply]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere X v

/-- `ambientToCotangent X` annihilates scalar multiples of `X`. -/
theorem ambientToCotangent_smul_self (X : UnitSphere n) (c : ℝ) :
    ambientToCotangent X (c • (X : AmbientSpace n)) = 0 := by
  rw [map_smul, ambientToCotangent_self, smul_zero]

/-- Applying `cotangentToAmbient X ∘ ambientToCotangent X` projects orthogonally onto
`(ℝ ∙ (X : AmbientSpace n))ᗮ`. -/
theorem cotangentToAmbient_ambientToCotangent_eq_sub (X : UnitSphere n) (w : AmbientSpace n) :
    cotangentToAmbient X (ambientToCotangent X w) =
      w - ⟪w, (X : AmbientSpace n)⟫_ℝ • (X : AmbientSpace n) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  symm
  rw [eq_cotangentToAmbient_iff]
  constructor
  · rw [inner_sub_left, real_inner_smul_left, unitSphere_inner_self, mul_one, sub_self]
  · intro v
    rw [inner_sub_left, real_inner_smul_left,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere X v, mul_zero, sub_zero,
      ambientToCotangent_apply]

/-- On vectors orthogonal to `X`, `cotangentToAmbient X` is a right inverse to
`ambientToCotangent X`. -/
theorem cotangentToAmbient_ambientToCotangent {X : UnitSphere n} {w : AmbientSpace n}
    (hw : ⟪w, (X : AmbientSpace n)⟫_ℝ = 0) :
    cotangentToAmbient X (ambientToCotangent X w) = w := by
  rw [cotangentToAmbient_ambientToCotangent_eq_sub, hw, zero_smul, sub_zero]

/-- `cotangentToAmbient X η` agrees with the sphere pushforward of the Riemannian Riesz dual of
`η` for the round metric. -/
private theorem cotangentToAmbient_eq_mvfderiv_rieszDual (X : UnitSphere n)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) :
    cotangentToAmbient X η =
      mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) X
        (Riemannian.Tensor.rieszDual (I := 𝓡 n) X η) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  symm
  rw [eq_cotangentToAmbient_iff]
  constructor
  · rw [real_inner_comm]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere X _
  · intro v
    rw [← TauCeti.inner_tangentSpace_sphere X, Riemannian.Tensor.inner_rieszDual]

/-- Smoothness of `cotangentToAmbient` as a map from the total space of `T*Sⁿ` into `ℝⁿ⁺¹`. -/
theorem contMDiff_cotangentToAmbient (n : ℕ) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      𝓘(ℝ, AmbientSpace n) ∞
      (fun z : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) ↦
        cotangentToAmbient z.proj z.2) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let ICot := (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let ITan := (𝓡 n).tangent
  let rieszSection : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) →
      TangentBundle (𝓡 n) (UnitSphere n) :=
    fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.proj
      (Riemannian.Tensor.rieszDual (I := 𝓡 n) z.proj z.2)
  have hriesz : ContMDiff ICot ITan ∞ rieszSection := by
    intro z₀
    let a : UnitSphere n := z₀.proj
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) a
    let S : Set (UnitSphere n) := (chartAt (EuclideanSpace ℝ (Fin n)) a).source
    let U : Set (TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)) := TotalSpace.proj ⁻¹' S
    have hS_open : IsOpen S := (chartAt (EuclideanSpace ℝ (Fin n)) a).open_source
    have hU_open : IsOpen U := (FiberBundle.continuous_proj _ _).isOpen_preimage S hS_open
    have hz₀U : z₀ ∈ U := mem_chart_source (EuclideanSpace ℝ (Fin n)) a
    have hproj_on : ContMDiffOn ICot (𝓡 n) ∞
        (TotalSpace.proj : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) → UnitSphere n) U :=
      (contMDiff_proj (E := fun x : UnitSphere n ↦ TangentSpace (𝓡 n) x →L[ℝ] ℝ)).contMDiffOn
    have heval (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        ContMDiffAt ICot 𝓘(ℝ) ∞
          (fun z : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) ↦
            z.2 (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a j z.proj)) z₀ := by
      have h := (((contMDiffAt_hom_bundle (IB := 𝓡 n) (n := ∞)
        (id : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) → _)).1
        (contMDiffAt_id (x := z₀))).2).clm_apply
          (contMDiffAt_const (c := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)) j))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp only [ContinuousLinearMap.inCoordinates,
          Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.continuousLinearMapAt_trivialization,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply,
          Riemannian.Tensor.chartLocalFrame_eq_symmL]
        rfl)
    have hcoeff (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        ContMDiffAt ICot 𝓘(ℝ) ∞
          (fun z : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) ↦
            ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) a z.proj i j *
              z.2 (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a j z.proj)) z₀ := by
      refine contMDiffAt_finsetSum fun j _ ↦ ?_
      have hinv : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
          (fun y : UnitSphere n ↦ Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) a y i j) S := by
        simpa only [S, TangentBundle.trivializationAt_baseSet] using
          (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 n) (n := ω) a i j).of_le
            le_top
      exact ((hinv.contMDiffAt (hS_open.mem_nhds (mem_chart_source _ a))).comp z₀
        ((contMDiff_proj
          (E := fun x : UnitSphere n ↦ TangentSpace (𝓡 n) x →L[ℝ] ℝ)) z₀)).mul (heval j)
    have hsum_coord : ContMDiffAt ICot 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun z : TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) ↦
          ∑ i, (∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) a z.proj i j *
            z.2 (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a j z.proj)) •
              Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)) i) z₀ :=
      contMDiffAt_finsetSum fun i _ ↦ (hcoeff i).smul contMDiffAt_const
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨(contMDiff_proj
      (E := fun x : UnitSphere n ↦ TangentSpace (𝓡 n) x →L[ℝ] ℝ)) z₀, ?_⟩
    refine hsum_coord.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    have hzS : z.proj ∈ S := hz
    have hz' : z.proj ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hzS
    have hcoord_eq (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.proj
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a i z.proj))).2 =
          Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)) i := by
      rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, e.symmL_apply hz']
      exact congrArg Prod.snd
        (e.apply_mk_symm hz' (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
    have hriesz_eq := Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := 𝓡 n) a hzS z.2
    change (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.proj
      (Riemannian.Tensor.rieszDual (I := 𝓡 n) z.proj z.2))).2 = _
    rw [hriesz_eq]
    simp only [Matrix.mulVec, dotProduct]
    let L := (e.linear ℝ hz').mk'
    change L (∑ i, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, show L (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a i z.proj) =
      (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.proj
        (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) a i z.proj))).2 from rfl, hcoord_eq i]
  have hdiff : ContMDiff ITan 𝓘(ℝ, AmbientSpace n) ∞
      (fun p : TangentBundle (𝓡 n) (UnitSphere n) ↦
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) p.1 p.2) :=
    (contMDiff_coe_sphere (n := n) (m := ∞)).contMDiff_mvfderiv_apply (by simp)
  refine (hdiff.comp hriesz).congr fun z ↦ ?_
  exact cotangentToAmbient_eq_mvfderiv_rieszDual z.proj z.2

/-- Smoothness of `ambientToCotangent` into the total space of `T*Sⁿ`. -/
theorem contMDiff_ambientToCotangent (n : ℕ) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, AmbientSpace n))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : UnitSphere n × AmbientSpace n ↦
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p.1
          (ambientToCotangent p.1 p.2) :
          TauCeti.CotangentBundle (𝓡 n) (UnitSphere n))) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let IProd := (𝓡 n).prod 𝓘(ℝ, AmbientSpace n)
  let Ψ : UnitSphere n × AmbientSpace n →
      TauCeti.CotangentBundle 𝓘(ℝ, AmbientSpace n) (AmbientSpace n) :=
    fun p ↦ TotalSpace.mk' (AmbientSpace n →L[ℝ] ℝ) (p.1 : AmbientSpace n)
      ((innerSL ℝ p.2).comp
        (NormedSpace.fromTangentSpace (p.1 : AmbientSpace n)).toContinuousLinearMap)
  have hΨ : ContMDiff IProd (𝓘(ℝ, AmbientSpace n).prod 𝓘(ℝ, AmbientSpace n →L[ℝ] ℝ)) ∞ Ψ := by
    intro p₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨(contMDiff_coe_sphere.comp contMDiff_fst) p₀, ?_⟩
    have hinner : ContMDiff IProd 𝓘(ℝ, AmbientSpace n →L[ℝ] ℝ) ∞
        (fun p : UnitSphere n × AmbientSpace n ↦ innerSL ℝ p.2) :=
      (innerSL ℝ : AmbientSpace n →L[ℝ] AmbientSpace n →L[ℝ] ℝ).contDiff.contMDiff.comp
        contMDiff_snd
    exact (hinner p₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      ext v
      simp only [Ψ, ContinuousLinearMap.inCoordinates,
        Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_comp, TangentBundle.symmL_model_space]
      rfl)
  have hcomp := TauCeti.CotangentBundle.contMDiff_mk_comp_mfderiv
    (f := ((↑) : UnitSphere n → AmbientSpace n))
    (g := Prod.fst)
    (Ψ := Ψ)
    (fun _ ↦ rfl) hΨ contMDiff_fst (contMDiff_coe_sphere (m := ∞)) (by simp)
  refine hcomp.congr fun p ↦ TauCeti.CotangentBundle.ext rfl fun v ↦ ?_
  simp only [Ψ, ContinuousLinearMap.comp_apply, ambientToCotangent_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  rfl

end SphereIdentifications

/-! ### Smoothness of the total-space differential and Definition 2 (Creativity) -/

section CreativityDefs

/-- The differential of a smooth scalar function on a manifold forms a smooth section of its
cotangent bundle. -/
private theorem contMDiff_totalSpaceMk_mvfderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ξ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) y (mvfderiv I ξ y) :
        TauCeti.CotangentBundle I M)) := by
  rw [TauCeti.contMDiff_hom_bundle_iff]
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨(contMDiff_proj (E := TangentSpace I)) p₀, ?_⟩
  have hval : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞
      (fun p : TangentBundle I M ↦ mvfderiv I ξ p.1 p.2) :=
    hξ.contMDiff_mvfderiv_apply (by simp)
  exact (hval p₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A smooth map `Ω : N → T*Sⁿ` over `ν` is a **creator** for the hyperplane family
`hyperplaneFamily φ ν` if `ν` and `supportFn φ ν` are smooth and `d(supportFn φ ν)_x` equals the
pullback of the covector `(Ω x).2` along `dν_x` at every `x ∈ N`. -/
structure IsCreator (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)) : Prop where
  smooth_Ω : ContMDiff (𝓡 n)
    ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω
  smooth_ν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν
  smooth_supportFn : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν)
  proj_eq : ∀ x, (Ω x).proj = ν x
  deriv_eq : ∀ x (v : TangentSpace (𝓡 n) x),
    mvfderiv (𝓡 n) (supportFn φ ν) x v =
      (Ω x).2 (tangentSpaceCast (𝓡 n) (ν x) (Ω x).proj (mfderiv (𝓡 n) (𝓡 n) ν x v))

/-- A hyperplane family `hyperplaneFamily φ ν` is **creative** if it admits a creator
`Ω : N → T*Sⁿ`. -/
def IsCreative (φ : N → AmbientSpace n) (ν : N → UnitSphere n) : Prop :=
  ∃ Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n), IsCreator φ ν Ω

/-- Unfolding lemma for `IsCreative`. -/
theorem isCreative_def {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    IsCreative φ ν ↔ ∃ Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n), IsCreator φ ν Ω := by
  rw [IsCreative]

/-- If `Ω` is a creator and `Ω x` is written explicitly over `ν x` as `TotalSpace.mk' _ (ν x) η`,
then `mvfderiv (𝓡 n) (supportFn φ ν) x = η ∘L mfderiv (𝓡 n) (𝓡 n) ν x`. -/
theorem IsCreator.deriv_eq_of_eq {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    {x : N} {η : TangentSpace (𝓡 n) (ν x) →L[ℝ] ℝ}
    (hη : Ω x = TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x) η) :
    mvfderiv (𝓡 n) (supportFn φ ν) x = η ∘L mfderiv (𝓡 n) (𝓡 n) ν x := by
  ext v
  rw [hΩ.deriv_eq x v, hη]
  rfl

private theorem cotangent_proj_pair {X Y : UnitSphere n} (hXY : X = Y)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) (w : TangentSpace (𝓡 n) Y) :
    ⟪cotangentToAmbient X η, mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) Y w⟫_ℝ =
      η (tangentSpaceCast (𝓡 n) Y X w) := by
  subst hXY
  exact inner_cotangentToAmbient_mfderiv X η w

/-- Ambient-space characterization of `IsCreator`: `Ω` is a creator of `(φ, ν)` if and only if
`Ω`, `ν`, and `supportFn φ ν` are smooth, `(Ω x).proj = ν x`, and the ambient vector
`ω x = cotangentToAmbient (Ω x).proj (Ω x).2` satisfies
`d(supportFn φ ν)_x(v) = ⟪ω x, d(Subtype.val ∘ ν)_x(v)⟫` for all `x, v`. -/
theorem isCreator_iff_ambient {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} :
    IsCreator φ ν Ω ↔
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω ∧
        ContMDiff (𝓡 n) (𝓡 n) ∞ ν ∧
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) ∧
        (∀ x, (Ω x).proj = ν x) ∧
        ∀ x (v : TangentSpace (𝓡 n) x),
          mvfderiv (𝓡 n) (supportFn φ ν) x v =
            ⟪cotangentToAmbient (Ω x).proj (Ω x).2,
              mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hcomp_eq (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) (x : N) (v : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v =
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) (ν x)
          (mfderiv (𝓡 n) (𝓡 n) ν x v) := by
    have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
        ((↑) : UnitSphere n → AmbientSpace n) (ν x) :=
      (contMDiff_coe_sphere (n := n) (m := ∞) (ν x)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) ν x := (hν x).mdifferentiableAt (by simp)
    exact mvfderiv_comp_apply (f := ν) (g := ((↑) : UnitSphere n → AmbientSpace n)) x h1 h2 v
  have hpair (hproj : ∀ x, (Ω x).proj = ν x) (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) (x : N)
      (v : TangentSpace (𝓡 n) x) :
      ⟪cotangentToAmbient (Ω x).proj (Ω x).2,
          mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ =
        (Ω x).2 (tangentSpaceCast (𝓡 n) (ν x) (Ω x).proj (mfderiv (𝓡 n) (𝓡 n) ν x v)) := by
    rw [hcomp_eq hν x v]
    exact cotangent_proj_pair (hproj x) (Ω x).2 (mfderiv (𝓡 n) (𝓡 n) ν x v)
  constructor
  · intro hΩ
    refine ⟨hΩ.smooth_Ω, hΩ.smooth_ν, hΩ.smooth_supportFn, hΩ.proj_eq, fun x v ↦ ?_⟩
    rw [hΩ.deriv_eq x v, hpair hΩ.proj_eq hΩ.smooth_ν x v]
  · rintro ⟨hΩs, hνs, hγs, hproj, hderiv⟩
    refine ⟨hΩs, hνs, hγs, hproj, fun x v ↦ ?_⟩
    rw [hderiv x v, hpair hproj hνs x v]

/-- Ambient-space characterization of `IsCreative`: assuming `ν` and `supportFn φ ν` are smooth,
`IsCreative φ ν` holds if and only if there exists a smooth ambient vector field `ωv : N → ℝⁿ⁺¹`
everywhere orthogonal to `ν` such that `d(supportFn φ ν)_x(v) = ⟪ωv x, dν_x(v)⟫` for all
`x, v`. -/
theorem isCreative_iff_ambient {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν)) :
    IsCreative φ ν ↔
      ∃ ωv : N → AmbientSpace n,
        ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ ωv ∧
        (∀ x, ⟪ωv x, (ν x : AmbientSpace n)⟫_ℝ = 0) ∧
        ∀ x (v : TangentSpace (𝓡 n) x),
          mvfderiv (𝓡 n) (supportFn φ ν) x v =
            ⟪ωv x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ := by
  constructor
  · rintro ⟨Ω, hΩ⟩
    have h := isCreator_iff_ambient.mp hΩ
    refine ⟨fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2,
      (contMDiff_cotangentToAmbient n).comp h.1, fun x ↦ ?_, h.2.2.2.2⟩
    rw [← h.2.2.2.1 x]
    exact cotangentToAmbient_orthogonal (Ω x).proj (Ω x).2
  · rintro ⟨ωv, hωvs, hωvorth, hωvderiv⟩
    let Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
        (ambientToCotangent (ν x) (ωv x))
    refine ⟨Ω, isCreator_iff_ambient.mpr ?_⟩
    have hΩs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω :=
      (contMDiff_ambientToCotangent n).comp (hν.prodMk hωvs)
    refine ⟨hΩs, hν, hγ, fun _ ↦ rfl, fun x v ↦ ?_⟩
    change mvfderiv (𝓡 n) (supportFn φ ν) x v =
      ⟪cotangentToAmbient (ν x) (ambientToCotangent (ν x) (ωv x)),
        mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ
    rw [cotangentToAmbient_ambientToCotangent (hωvorth x)]
    exact hωvderiv x v

end CreativityDefs

/-! ### Basic properties and examples -/

section ExamplesAndProperties

variable {n : ℕ}

/-- Every constant mapping `f(x) = c` is an envelope created by `hyperplaneFamily (fun _ ↦ c) ν`
for any smooth normal map `ν`. -/
theorem const_isEnvelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (c : AmbientSpace n)
    {ν : N → UnitSphere n} (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) :
    IsEnvelope (fun _ : N ↦ c) ν (fun _ : N ↦ c) where
  mem_hyperplane x := self_mem_hyperplane c (ν x)
  isGaussMap :=
    { smooth_f := contMDiff_const
      smooth_ν := hν
      orthogonal := fun x v ↦ by
        rw [mvfderiv_const, zero_apply, inner_zero_left] }

/-- A mapping `f` is an envelope created by `hyperplaneFamily f ν` if and only if `ν` is a
Gauss mapping of `f`. -/
theorem isEnvelope_self_iff_isGaussMap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → AmbientSpace n}
    {ν : N → UnitSphere n} :
    IsEnvelope f ν f ↔ IsGaussMap f ν :=
  ⟨fun h ↦ h.isGaussMap, fun h ↦ ⟨fun x ↦ self_mem_hyperplane (f x) (ν x), h⟩⟩

/-- A mapping `f` is a frontal if and only if it is an envelope created by `hyperplaneFamily f ν`
for some `ν : N → UnitSphere n`. -/
theorem isEnvelope_self_iff_isFrontal {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → AmbientSpace n} :
    (∃ ν : N → UnitSphere n, IsEnvelope f ν f) ↔ IsFrontal f :=
  exists_congr fun _ ↦ isEnvelope_self_iff_isGaussMap

/-- If the support function factors as `supportFn φ ν = ξ ∘ ν` for a smooth function
`ξ : UnitSphere n → ℝ` and smooth `ν : N → UnitSphere n`, then `hyperplaneFamily φ ν` is
creative. -/
theorem isCreative_of_comp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {ξ : UnitSphere n → ℝ}
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) (hξ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ)
    (hγ : supportFn φ ν = ξ ∘ ν) :
    IsCreative φ ν := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
    fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
      (mvfderiv (𝓡 n) ξ (ν x))
  have hΩ : ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω :=
    (contMDiff_totalSpaceMk_mvfderiv hξ).comp hν
  refine ⟨Ω, ⟨hΩ, hν, hγ ▸ hξ.comp hν, fun _ ↦ rfl, fun x v ↦ ?_⟩⟩
  rw [hγ]
  have hξd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ξ (ν x) := (hξ (ν x)).mdifferentiableAt (by simp)
  have hνd : MDifferentiableAt (𝓡 n) (𝓡 n) ν x := (hν x).mdifferentiableAt (by simp)
  exact mvfderiv_comp_apply x hξd hνd v

/-- Over `N = UnitSphere n` with `ν = id`, every smooth `φ : UnitSphere n → AmbientSpace n`
yields a creative hyperplane family. -/
theorem isCreative_id_sphere (φ : UnitSphere n → AmbientSpace n)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ) :
    IsCreative φ id :=
  isCreative_of_comp contMDiff_id (contMDiff_supportFn hφ contMDiff_id) rfl

/-- On `EuclideanSpace ℝ (Fin 1)`, for any constant normal `ν(t) = v₀` and base curve
`φ(t) = (t 0)^2 • v₀`, the line family `hyperplaneFamily φ ν` is neither creative nor creates
an envelope, whereas its classical discriminant `{X | ∃ t, F(X, t) = ∂F/∂t(X, t) = 0}` equals
the nonempty line `hyperplane 0 v₀`. -/
theorem not_isCreative_const_sq (v₀ : UnitSphere 1) :
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun _ ↦ v₀
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ (t 0) ^ 2 • (v₀ : AmbientSpace 1)
    ¬ IsCreative φ ν ∧ ¬ CreatesEnvelope φ ν ∧
      {X : AmbientSpace 1 | ∃ t : ℝ,
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ t),
          (ν (WithLp.toLp 2 fun _ ↦ t) : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0} =
        hyperplane 0 (ν 0) ∧
      (hyperplane (0 : AmbientSpace 1) (ν 0)).Nonempty := by
  intro ν φ
  let t₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have ht₁ : t₁ 0 = 1 := rfl
  let v₁ : TangentSpace (𝓡 1) t₁ := (NormedSpace.fromTangentSpace t₁).symm t₁
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hγ_eq : supportFn φ ν = fun t ↦ (p₀ t) ^ 2 := by
    funext t
    simp [φ, ν, p₀, real_inner_smul_left]
  have hγ_deriv : HasFDerivAt (supportFn φ ν) ((2 * p₀ t₁) • p₀) t₁ := by
    rw [hγ_eq]
    have hp := (hasDerivAt_pow 2 (p₀ t₁)).hasFDerivAt.comp t₁ p₀.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    ring
  have hγ_val : mvfderiv (𝓡 1) (supportFn φ ν) t₁ v₁ = 2 := by
    rw [mvfderiv_eq_fderiv, hγ_deriv.fderiv]
    change ((2 * p₀ t₁) • p₀) t₁ = 2
    simp [p₀, ht₁]
  have h_not_cre : ¬ IsCreative φ ν := by
    rintro ⟨Ω, hΩ⟩
    have hd := hΩ.deriv_eq t₁ v₁
    have hν0 : mfderiv (𝓡 1) (𝓡 1) ν t₁ = 0 := mfderiv_const
    rw [hν0, zero_apply, map_zero, map_zero, hγ_val] at hd
    norm_num at hd
  have h_not_env : ¬ CreatesEnvelope φ ν := by
    rintro ⟨f, hf⟩
    have heq : supportFn φ ν = fun t ↦ ⟪f t, (v₀ : AmbientSpace 1)⟫_ℝ :=
      funext fun t ↦ (hf.inner_eq_supportFn t).symm
    have hfd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) f t₁ :=
      (hf.smooth_f t₁).mdifferentiableAt (by simp)
    have hfd' : DifferentiableAt ℝ f t₁ := mdifferentiableAt_iff_differentiableAt.mp hfd
    have hinner : HasFDerivAt (fun t ↦ ⟪f t, (v₀ : AmbientSpace 1)⟫_ℝ)
        ((innerSL ℝ (v₀ : AmbientSpace 1)).comp (fderiv ℝ f t₁)) t₁ := by
      have hlin := (innerSL ℝ (v₀ : AmbientSpace 1)).hasFDerivAt.comp t₁ hfd'.hasFDerivAt
      simpa [Function.comp_def, real_inner_comm] using hlin
    have hzero : mvfderiv (𝓡 1) (supportFn φ ν) t₁ v₁ = 0 := by
      rw [heq, mvfderiv_eq_fderiv, hinner.fderiv]
      change ⟪(v₀ : AmbientSpace 1), fderiv ℝ f t₁ t₁⟫_ℝ = 0
      rw [real_inner_comm]
      have horth := hf.isGaussMap.orthogonal t₁ v₁
      rw [mvfderiv_eq_fderiv] at horth
      simpa only [ν, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        v₁, ContinuousLinearEquiv.apply_symm_apply] using horth
    rw [hγ_val] at hzero
    norm_num at hzero
  have h_disc :
      {X : AmbientSpace 1 | ∃ t : ℝ,
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ t),
          (ν (WithLp.toLp 2 fun _ ↦ t) : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0} =
        hyperplane 0 (ν 0) := by
    have hF (X : AmbientSpace 1) (s : ℝ) :
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ =
          ⟪X, (v₀ : AmbientSpace 1)⟫_ℝ - s ^ 2 := by
      simp [φ, ν, inner_sub_left, real_inner_smul_left]
    have hdF (X : AmbientSpace 1) (t : ℝ) :
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = -(2 * t) := by
      have hd : HasDerivAt (fun s : ℝ ↦ ⟪X, (v₀ : AmbientSpace 1)⟫_ℝ - s ^ 2) (-(2 * t)) t := by
        simpa [Pi.sub_def] using
          (hasDerivAt_const t ⟪X, (v₀ : AmbientSpace 1)⟫_ℝ).sub (hasDerivAt_pow 2 t)
      have heq : (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) =
          fun s : ℝ ↦ ⟪X, (v₀ : AmbientSpace 1)⟫_ℝ - s ^ 2 :=
        funext (hF X)
      rw [heq]
      exact hd.deriv
    ext X
    simp only [Set.mem_ofPred_eq, mem_hyperplane_iff, sub_zero, ν]
    constructor
    · rintro ⟨t, ht1, ht2⟩
      rw [hdF] at ht2
      have ht0 : t = 0 := by linarith
      rw [hF, ht0, sq, mul_zero, sub_zero] at ht1
      exact ht1
    · intro hX
      refine ⟨0, ?_, ?_⟩
      · rw [hF, sq, mul_zero, sub_zero]
        exact hX
      · rw [hdF, mul_zero, neg_zero]
  exact ⟨h_not_cre, h_not_env, h_disc, hyperplane_nonempty 0 (ν 0)⟩

/-! ### Invariance under diffeomorphism reparametrization and hyperplane-family equality -/

section Invariance

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- Gauss-mapping invariance under precomposition by a smooth diffeomorphism. -/
theorem isGaussMap_comp_diffeomorph_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    {f : N → AmbientSpace n} {ν : N → UnitSphere n} :
    IsGaussMap (f ∘ ψ) (ν ∘ ψ) ↔ IsGaussMap f ν := by
  constructor
  · intro h
    have hf : f = (f ∘ ψ) ∘ ψ.symm := funext fun y ↦ by simp
    have hν : ν = (ν ∘ ψ) ∘ ψ.symm := funext fun y ↦ by simp
    refine ⟨hf ▸ h.smooth_f.comp ψ.symm.contMDiff,
      hν ▸ h.smooth_ν.comp ψ.symm.contMDiff, fun y w ↦ ?_⟩
    have hd : mvfderiv (𝓡 n) f y w =
        mvfderiv (𝓡 n) (f ∘ ψ) (ψ.symm y) (mfderiv (𝓡 n) (𝓡 n) ψ.symm y w) := by
      nth_rw 1 [hf]
      exact mvfderiv_comp_apply y
        ((h.smooth_f (ψ.symm y)).mdifferentiableAt (by simp))
        (ψ.symm.contMDiff.mdifferentiable (by simp) y) w
    rw [hd]
    simpa using h.orthogonal (ψ.symm y) (mfderiv (𝓡 n) (𝓡 n) ψ.symm y w)
  · intro h
    refine ⟨h.smooth_f.comp ψ.contMDiff, h.smooth_ν.comp ψ.contMDiff, fun x v ↦ ?_⟩
    have hd : mvfderiv (𝓡 n) (f ∘ ψ) x v =
        mvfderiv (𝓡 n) f (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v) :=
      mvfderiv_comp_apply x ((h.smooth_f (ψ x)).mdifferentiableAt (by simp))
        (ψ.contMDiff.mdifferentiable (by simp) x) v
    rw [hd]
    exact h.orthogonal (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v)

/-- Envelope invariance under precomposition by a smooth diffeomorphism. -/
theorem isEnvelope_comp_diffeomorph_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {f : N → AmbientSpace n} :
    IsEnvelope (φ ∘ ψ) (ν ∘ ψ) (f ∘ ψ) ↔ IsEnvelope φ ν f := by
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, (isGaussMap_comp_diffeomorph_iff ψ).mp h.isGaussMap⟩,
    fun h ↦ ⟨fun x ↦ h.mem_hyperplane (ψ x), (isGaussMap_comp_diffeomorph_iff ψ).mpr h.isGaussMap⟩⟩
  simpa using h.mem_hyperplane (ψ.symm y)

/-- Existence of a created envelope is invariant under smooth diffeomorphism reparametrization. -/
theorem createsEnvelope_comp_diffeomorph_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesEnvelope (φ ∘ ψ) (ν ∘ ψ) ↔ CreatesEnvelope φ ν := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ ψ.symm, (isEnvelope_comp_diffeomorph_iff ψ).mp ?_⟩
    have hfun : (g ∘ ψ.symm) ∘ ψ = g := funext fun x ↦ by simp
    rwa [hfun]
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ ψ, (isEnvelope_comp_diffeomorph_iff ψ).mpr hf⟩

/-- Uniqueness of a created envelope is invariant under smooth diffeomorphism reparametrization. -/
theorem createsUniqueEnvelope_comp_diffeomorph_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesUniqueEnvelope (φ ∘ ψ) (ν ∘ ψ) ↔ CreatesUniqueEnvelope φ ν := by
  constructor
  · rintro ⟨g, hg, huniq⟩
    refine ⟨g ∘ ψ.symm, (isEnvelope_comp_diffeomorph_iff ψ).mp ?_, fun f hf ↦ ?_⟩
    · have hfun : (g ∘ ψ.symm) ∘ ψ = g := funext fun x ↦ by simp
      rwa [hfun]
    · have hfg := huniq (f ∘ ψ) ((isEnvelope_comp_diffeomorph_iff ψ).mpr hf)
      funext y
      simpa using congrFun hfg (ψ.symm y)
  · rintro ⟨f, hf, huniq⟩
    refine ⟨f ∘ ψ, (isEnvelope_comp_diffeomorph_iff ψ).mpr hf, fun g hg ↦ ?_⟩
    have hg' : IsEnvelope φ ν (g ∘ ψ.symm) := by
      refine (isEnvelope_comp_diffeomorph_iff ψ).mp ?_
      have hfun : (g ∘ ψ.symm) ∘ ψ = g := funext fun x ↦ by simp
      rwa [hfun]
    have hgf := huniq (g ∘ ψ.symm) hg'
    funext x
    simpa using congrFun hgf (ψ x)

/-- Creativity is invariant under smooth diffeomorphism reparametrization of the parameter
manifold. -/
theorem isCreative_reparam_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    IsCreative (φ ∘ ψ) (ν ∘ ψ) ↔ IsCreative φ ν := by
  constructor
  · rintro ⟨Ω, hΩ⟩
    have hamp := isCreator_iff_ambient.mp hΩ
    have hsupp : supportFn φ ν = supportFn (φ ∘ ψ) (ν ∘ ψ) ∘ ψ.symm := funext fun y ↦ by
      simp [supportFn]
    have hν : ν = (ν ∘ ψ) ∘ ψ.symm := funext fun y ↦ by simp
    have hν_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ ν := hν ▸ hΩ.smooth_ν.comp ψ.symm.contMDiff
    have hγ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) :=
      hsupp ▸ hΩ.smooth_supportFn.comp ψ.symm.contMDiff
    refine (isCreative_iff_ambient hν_smooth hγ_smooth).mpr
      ⟨fun y ↦ cotangentToAmbient (Ω (ψ.symm y)).proj (Ω (ψ.symm y)).2,
        ((contMDiff_cotangentToAmbient n).comp hΩ.smooth_Ω).comp ψ.symm.contMDiff,
        fun y ↦ ?_, fun y w ↦ ?_⟩
    · have hp : (Ω (ψ.symm y)).proj = ν y := by simpa using hΩ.proj_eq (ψ.symm y)
      rw [← hp]
      exact cotangentToAmbient_orthogonal (Ω (ψ.symm y)).proj (Ω (ψ.symm y)).2
    · have h1 : mvfderiv (𝓡 n) (supportFn φ ν) y w =
          mvfderiv (𝓡 n) (supportFn (φ ∘ ψ) (ν ∘ ψ)) (ψ.symm y)
            (mfderiv (𝓡 n) (𝓡 n) ψ.symm y w) := by
        nth_rw 1 [hsupp]
        exact mvfderiv_comp_apply y
          ((hΩ.smooth_supportFn (ψ.symm y)).mdifferentiableAt (by simp))
          (ψ.symm.contMDiff.mdifferentiable (by simp) y) w
      have h2 : mvfderiv (𝓡 n) (fun z ↦ (ν z : AmbientSpace n)) y w =
          mvfderiv (𝓡 n) (fun x ↦ ((ν ∘ ψ) x : AmbientSpace n)) (ψ.symm y)
            (mfderiv (𝓡 n) (𝓡 n) ψ.symm y w) := by
        have hcoe : (fun z ↦ (ν z : AmbientSpace n)) =
            (fun x ↦ ((ν ∘ ψ) x : AmbientSpace n)) ∘ ψ.symm := funext fun z ↦ by simp
        rw [hcoe]
        let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
          TauCeti.finrank_euclideanSpace_fin_succ_fact n
        have hs : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
            (fun x ↦ ((ν ∘ ψ) x : AmbientSpace n)) (ψ.symm y) :=
          ((contMDiff_coe_sphere.comp hΩ.smooth_ν) (ψ.symm y)).mdifferentiableAt (by simp)
        exact mvfderiv_comp_apply y hs (ψ.symm.contMDiff.mdifferentiable (by simp) y) w
      rw [h1, h2]
      exact hamp.2.2.2.2 (ψ.symm y) (mfderiv (𝓡 n) (𝓡 n) ψ.symm y w)
  · rintro ⟨Ω, hΩ⟩
    refine ⟨Ω ∘ ψ, hΩ.smooth_Ω.comp ψ.contMDiff, hΩ.smooth_ν.comp ψ.contMDiff, ?_,
      fun x ↦ hΩ.proj_eq (ψ x), fun x v ↦ ?_⟩
    · have hsupp : supportFn (φ ∘ ψ) (ν ∘ ψ) = supportFn φ ν ∘ ψ := rfl
      exact hsupp ▸ hΩ.smooth_supportFn.comp ψ.contMDiff
    · have hsupp : supportFn (φ ∘ ψ) (ν ∘ ψ) = supportFn φ ν ∘ ψ := rfl
      have h1 : mvfderiv (𝓡 n) (supportFn (φ ∘ ψ) (ν ∘ ψ)) x v =
          mvfderiv (𝓡 n) (supportFn φ ν) (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v) := by
        rw [hsupp]
        exact mvfderiv_comp_apply x
          ((hΩ.smooth_supportFn (ψ x)).mdifferentiableAt (by simp))
          (ψ.contMDiff.mdifferentiable (by simp) x) v
      have h2 : mfderiv (𝓡 n) (𝓡 n) (ν ∘ ψ) x v =
          mfderiv (𝓡 n) (𝓡 n) ν (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v) := by
        rw [mfderiv_comp x ((hΩ.smooth_ν (ψ x)).mdifferentiableAt (by simp))
          (ψ.contMDiff.mdifferentiable (by simp) x), ContinuousLinearMap.comp_apply]
      rw [h1, h2]
      exact hΩ.deriv_eq (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v)

/-- Two smooth pairs generating the exact same hyperplane family admit the exact same envelopes. -/
theorem isEnvelope_congr_hyperplaneFamily
    {φ₁ φ₂ : N → AmbientSpace n} {ν₁ ν₂ : N → UnitSphere n}
    (hν₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₁) (hν₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₂)
    (hH : hyperplaneFamily φ₁ ν₁ = hyperplaneFamily φ₂ ν₂) {f : N → AmbientSpace n} :
    IsEnvelope φ₁ ν₁ f ↔ IsEnvelope φ₂ ν₂ f := by
  have haux (a b : N → AmbientSpace n) (u w : N → UnitSphere n)
      (hw : ContMDiff (𝓡 n) (𝓡 n) ∞ w)
      (heq : hyperplaneFamily a u = hyperplaneFamily b w) :
      IsEnvelope a u f → IsEnvelope b w f := by
    intro hf
    refine ⟨fun x ↦ ?_, ⟨hf.smooth_f, hw, fun x v ↦ ?_⟩⟩
    · have hx : hyperplane (a x) (u x) = hyperplane (b x) (w x) := congrFun heq x
      exact hx ▸ hf.mem_hyperplane x
    · have hx : hyperplane (a x) (u x) = hyperplane (b x) (w x) := congrFun heq x
      rcases (hyperplane_eq_iff.mp hx).1 with h | h
      · rw [← h]
        exact hf.isGaussMap.orthogonal x v
      · have hw' : (w x : AmbientSpace n) = -(u x : AmbientSpace n) := by
          have h' : w x = -u x := neg_eq_iff_eq_neg.mp h.symm
          rw [h', coe_neg_sphere]
        rw [hw', inner_neg_right, hf.isGaussMap.orthogonal x v, neg_zero]
  exact ⟨haux φ₁ φ₂ ν₁ ν₂ hν₂ hH, haux φ₂ φ₁ ν₂ ν₁ hν₁ hH.symm⟩

/-- Existence of a created envelope depends only on the hyperplane family (given smooth normal
maps). -/
theorem createsEnvelope_congr_hyperplaneFamily
    {φ₁ φ₂ : N → AmbientSpace n} {ν₁ ν₂ : N → UnitSphere n}
    (hν₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₁) (hν₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₂)
    (hH : hyperplaneFamily φ₁ ν₁ = hyperplaneFamily φ₂ ν₂) :
    CreatesEnvelope φ₁ ν₁ ↔ CreatesEnvelope φ₂ ν₂ :=
  exists_congr fun _ ↦ isEnvelope_congr_hyperplaneFamily hν₁ hν₂ hH

/-- Creativity depends only on the hyperplane family (given smooth normal maps). -/
theorem isCreative_congr_hyperplaneFamily
    {φ₁ φ₂ : N → AmbientSpace n} {ν₁ ν₂ : N → UnitSphere n}
    (hν₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₁) (hν₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ ν₂)
    (hH : hyperplaneFamily φ₁ ν₁ = hyperplaneFamily φ₂ ν₂) :
    IsCreative φ₁ ν₁ ↔ IsCreative φ₂ ν₂ := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have haux (a b : N → AmbientSpace n) (u w : N → UnitSphere n)
      (hu : ContMDiff (𝓡 n) (𝓡 n) ∞ u) (hw : ContMDiff (𝓡 n) (𝓡 n) ∞ w)
      (heq : hyperplaneFamily a u = hyperplaneFamily b w) :
      IsCreative a u → IsCreative b w := by
    rintro ⟨Ω, hΩ⟩
    have hamp := isCreator_iff_ambient.mp hΩ
    let ωv : N → AmbientSpace n := fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2
    have hωvs : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ ωv :=
      (contMDiff_cotangentToAmbient n).comp hamp.1
    let Apos : Set N := {x : N | w x = u x}
    let Aneg : Set N := {x : N | w x = -u x}
    have hApos_closed : IsClosed Apos :=
      isClosed_eq hw.continuous hu.continuous
    have hAneg_closed : IsClosed Aneg :=
      isClosed_eq hw.continuous
        ((contMDiff_neg_sphere (m := ∞) (E := AmbientSpace n) (n := n)).continuous.comp
          hu.continuous)
    have hUnion : Apos ∪ Aneg = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Apos, Aneg]
      rcases (hyperplane_eq_iff.mp (congrFun heq x)).1 with hx | hx
      · left; exact hx.symm
      · right; exact neg_eq_iff_eq_neg.mp hx.symm
    have hDisj : Disjoint Apos Aneg := by
      rw [Set.disjoint_iff]
      intro x ⟨h1, h2⟩
      exact unitSphere_ne_neg (u x) (h1.symm.trans h2)
    have hApos_open : IsOpen Apos := by
      have hc : Apos = Anegᶜ := by
        ext x
        simp only [Set.mem_compl_iff]
        constructor
        · intro hx hnx
          exact hDisj.le_bot ⟨hx, hnx⟩
        · intro hnx
          have hx : x ∈ Apos ∪ Aneg := hUnion.symm ▸ Set.mem_univ x
          exact hx.resolve_right hnx
      rw [hc]
      exact hAneg_closed.isOpen_compl
    have hAneg_open : IsOpen Aneg := by
      have hc : Aneg = Aposᶜ := by
        ext x
        simp only [Set.mem_compl_iff]
        constructor
        · intro hx hnx
          exact hDisj.le_bot ⟨hnx, hx⟩
        · intro hnx
          have hx : x ∈ Apos ∪ Aneg := hUnion.symm ▸ Set.mem_univ x
          exact hx.resolve_left hnx
      rw [hc]
      exact hApos_closed.isOpen_compl
    have hsupp_pos : Set.EqOn (supportFn b w) (supportFn a u) Apos := by
      intro x hx
      have h1 : hyperplane (a x) (u x) = hyperplane (b x) (w x) := congrFun heq x
      have h2 := (hyperplane_eq_iff.mp h1).2
      have hwx : w x = u x := hx
      simp only [supportFn_apply, hwx, h2]
    have hsupp_neg : Set.EqOn (supportFn b w) (fun y ↦ -supportFn a u y) Aneg := by
      intro x hx
      have h1 : hyperplane (a x) (u x) = hyperplane (b x) (w x) := congrFun heq x
      have h2 := (hyperplane_eq_iff.mp h1).2
      have hwx : (w x : AmbientSpace n) = -(u x : AmbientSpace n) := by
        have hx' : w x = -u x := hx
        rw [hx', coe_neg_sphere]
      simp only [supportFn_apply, hwx, inner_neg_right, h2]
    have hγb_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn b w) := by
      intro x
      have hx : x ∈ Apos ∪ Aneg := hUnion.symm ▸ Set.mem_univ x
      rcases hx with hx | hx
      · exact (hΩ.smooth_supportFn x).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hApos_open.mem_nhds hx) hsupp_pos)
      · exact (hΩ.smooth_supportFn x).neg.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hAneg_open.mem_nhds hx) hsupp_neg)
    refine (isCreative_iff_ambient hw hγb_smooth).mpr ⟨ωv, hωvs, fun x ↦ ?_, fun x v ↦ ?_⟩
    · have h1 : hyperplane (a x) (u x) = hyperplane (b x) (w x) := congrFun heq x
      have hω_orth : ⟪ωv x, (u x : AmbientSpace n)⟫_ℝ = 0 := by
        rw [← hΩ.proj_eq x]
        exact cotangentToAmbient_orthogonal (Ω x).proj (Ω x).2
      rcases (hyperplane_eq_iff.mp h1).1 with h | h
      · rw [← h]
        exact hω_orth
      · have hwx : (w x : AmbientSpace n) = -(u x : AmbientSpace n) := by
          have h' : w x = -u x := neg_eq_iff_eq_neg.mp h.symm
          rw [h', coe_neg_sphere]
        rw [hwx, inner_neg_right, hω_orth, neg_zero]
    · have hx : x ∈ Apos ∪ Aneg := hUnion.symm ▸ Set.mem_univ x
      rcases hx with hx | hx
      · have hev_s : supportFn b w =ᶠ[𝓝 x] supportFn a u :=
          Filter.eventuallyEq_of_mem (hApos_open.mem_nhds hx) hsupp_pos
        have hev_w : (fun y ↦ (w y : AmbientSpace n)) =ᶠ[𝓝 x] (fun y ↦ (u y : AmbientSpace n)) :=
          Filter.eventuallyEq_of_mem (hApos_open.mem_nhds hx) fun y hy ↦ by
            have hy' : w y = u y := hy
            rw [hy']
        rw [hev_s.mvfderiv_eq, hev_w.mvfderiv_eq]
        exact hamp.2.2.2.2 x v
      · have hev_s : supportFn b w =ᶠ[𝓝 x] fun y ↦ -supportFn a u y :=
          Filter.eventuallyEq_of_mem (hAneg_open.mem_nhds hx) hsupp_neg
        have hev_w : (fun y ↦ (w y : AmbientSpace n)) =ᶠ[𝓝 x]
            fun y ↦ -(u y : AmbientSpace n) :=
          Filter.eventuallyEq_of_mem (hAneg_open.mem_nhds hx) fun y hy ↦ by
            have hy' : w y = -u y := hy
            rw [hy', coe_neg_sphere]
        rw [hev_s.mvfderiv_eq, hev_w.mvfderiv_eq]
        change mvfderiv (𝓡 n) (-supportFn a u) x v =
          ⟪ωv x, mvfderiv (𝓡 n) (-fun y ↦ (u y : AmbientSpace n)) x v⟫_ℝ
        rw [mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply, inner_neg_right,
          hamp.2.2.2.2 x v]
  exact ⟨haux φ₁ φ₂ ν₁ ν₂ hν₁ hν₂ hH, haux φ₂ φ₁ ν₂ ν₁ hν₂ hν₁ hH.symm⟩

end Invariance

end ExamplesAndProperties

end Papers.arxiv_2104_01574

end
