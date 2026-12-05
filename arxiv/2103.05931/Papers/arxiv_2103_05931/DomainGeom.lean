module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Polygonal Domain Geometry: Isometries, Generic Rotations, and Free-Space Topology

This module provides foundational geometric operations and topological facts for
`SimplePolygonDomain` and `PolygonalDomain`:

1. **Canonical embedding (`SimplePolygonDomain.toPolygonalDomain`)**: views any simple polygon as a
   `0`-hole `PolygonalDomain` with identical free space and boundary.
2. **Affine isometry transformations (`mapIso`, `rotAffEquiv`, `reflectXAffEquiv`,
   `exists_unit_generic_re`)**: rigid rotations and horizontal reflections preserve simplicity,
   enclosure, boundaries, free spaces, `TauCeti.intrinsicEDist`, and `geodesicDist`; every finite
   planar point set admits a unit rotation giving pairwise distinct real parts.
3. **Free-space interior topology (`PolygonalDomain.interiorFreeSpace`)**: the open interior of a
   polygonal domain is nonempty, open, dense in `P.freeSpace` (`closure = P.freeSpace`), and
   path-connected (proved by induction on the number of holes via `TauCeti.janiszewski`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2103_05931

/-! ### 1. Canonical Simple-Polygon Embedding and Affine Isometries -/

section DomainTransformations

/-- Embed a `SimplePolygonDomain` as a `0`-hole `PolygonalDomain`. -/
def SimplePolygonDomain.toPolygonalDomain (Q : SimplePolygonDomain) : PolygonalDomain where
  outer := Q
  numHoles := 0
  holes := Fin.elim0
  holes_strictlyEnclosed := fun i ↦ Fin.elim0 i
  holes_disjoint := fun i ↦ Fin.elim0 i

@[simp]
theorem SimplePolygonDomain.toPolygonalDomain_outer (Q : SimplePolygonDomain) :
    Q.toPolygonalDomain.outer = Q := by rfl

@[simp]
theorem SimplePolygonDomain.toPolygonalDomain_numHoles (Q : SimplePolygonDomain) :
    Q.toPolygonalDomain.numHoles = 0 := by rfl

theorem SimplePolygonDomain.toPolygonalDomain_freeSpace (Q : SimplePolygonDomain) :
    Q.toPolygonalDomain.freeSpace = Q.region := by
  rw [PolygonalDomain.freeSpace_eq_sdiff]
  simp [SimplePolygonDomain.toPolygonalDomain]

theorem SimplePolygonDomain.toPolygonalDomain_boundary (Q : SimplePolygonDomain) :
    Q.toPolygonalDomain.boundary = Q.boundary := by
  rw [PolygonalDomain.boundary_eq_union]
  simp [SimplePolygonDomain.toPolygonalDomain]

/-- Multiplication by a unit complex number `u` (`‖u‖ = 1`) as an affine equivalence `ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def rotAffEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵃ[ℝ] ℂ :=
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  { toFun := fun z ↦ u * z
    invFun := fun z ↦ u⁻¹ * z
    left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    linear :=
      { toFun := fun z ↦ u * z
        map_add' := fun x y ↦ mul_add u x y
        map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
        invFun := fun z ↦ u⁻¹ * z
        left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] }
    map_vadd' := fun p v ↦ by simp [mul_add] }

theorem rotAffEquiv_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    rotAffEquiv u hu z = u * z := by rfl

theorem isometry_rotAffEquiv (u : ℂ) (hu : ‖u‖ = 1) : Isometry (rotAffEquiv u hu) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (u * x) (u * y) = dist x y
  rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, hu, one_mul]

/-- Horizontal reflection `z ↦ -z.re + z.im * I` as a real affine equivalence `ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def reflectXAffEquiv : ℂ ≃ᵃ[ℝ] ℂ :=
  { toFun := fun z ↦ ⟨-z.re, z.im⟩
    invFun := fun z ↦ ⟨-z.re, z.im⟩
    left_inv := fun z ↦ by apply Complex.ext <;> simp
    right_inv := fun z ↦ by apply Complex.ext <;> simp
    linear :=
      { toFun := fun z ↦ ⟨-z.re, z.im⟩
        map_add' := fun x y ↦ by apply Complex.ext <;> simp; ring
        map_smul' := fun r x ↦ by apply Complex.ext <;> simp [Complex.real_smul]
        invFun := fun z ↦ ⟨-z.re, z.im⟩
        left_inv := fun z ↦ by apply Complex.ext <;> simp
        right_inv := fun z ↦ by apply Complex.ext <;> simp }
    map_vadd' := fun p v ↦ by apply Complex.ext <;> simp; ring }

theorem reflectXAffEquiv_apply (z : ℂ) : reflectXAffEquiv z = ⟨-z.re, z.im⟩ := by rfl

theorem isometry_reflectXAffEquiv : Isometry reflectXAffEquiv := by
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (⟨-x.re, x.im⟩ : ℂ) ⟨-y.re, y.im⟩ = dist x y
  rw [Complex.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Homeomorphism `ℂ ≃ₜ ℂ` underlying any isometric real affine equivalence `e : ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def affIsoHomeomorph (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) : ℂ ≃ₜ ℂ where
  toEquiv := e.toEquiv
  continuous_toFun := he.continuous
  continuous_invFun := by
    have hinv : Isometry e.symm := by
      rw [isometry_iff_dist_eq]
      intro x y
      have h1 := isometry_iff_dist_eq.mp he (e.symm x) (e.symm y)
      simpa using h1.symm
    exact hinv.continuous

theorem affIsoHomeomorph_apply (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) (z : ℂ) :
    affIsoHomeomorph e he z = e z := by rfl

/-- Image of a `SimplePolygonDomain` under an isometric affine equivalence `e : ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def SimplePolygonDomain.mapIso (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (_he : Isometry e) : SimplePolygonDomain where
  poly :=
    { numVertices := Q.poly.numVertices
      neZero := Q.poly.neZero
      toPolygon := Q.poly.toPolygon.map e.toAffineMap
      isSimple := Q.poly.isSimple.map e.injective }

theorem SimplePolygonDomain.mapIso_numVertices (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (Q.mapIso e he).poly.numVertices = Q.poly.numVertices := by rfl

theorem SimplePolygonDomain.mapIso_vertex (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) (i : Fin (Q.mapIso e he).poly.numVertices) :
    (Q.mapIso e he).poly.toPolygon i =
      e (Q.poly.toPolygon (i.cast (Q.mapIso_numVertices e he))) :=
  Polygon.map_apply _ _ _

theorem SimplePolygonDomain.mapIso_boundary (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (Q.mapIso e he).boundary = e '' Q.boundary := by
  rw [SimplePolygonDomain.boundary_eq_polygon_boundary,
    SimplePolygonDomain.boundary_eq_polygon_boundary]
  dsimp only [SimplePolygonDomain.mapIso]
  exact Polygon.boundary_map (R := ℝ) (poly := Q.poly.toPolygon) (f := e.toAffineMap)

theorem SimplePolygonDomain.mapIso_region (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (Q.mapIso e he).region = e '' Q.region := by
  rw [SimplePolygonDomain.region_eq_filledHull, SimplePolygonDomain.region_eq_filledHull,
    Q.mapIso_boundary e he]
  exact (TauCeti.image_filledHull_homeomorph (affIsoHomeomorph e he) Q.boundary).symm

theorem SimplePolygonDomain.mapIso_interior (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (Q.mapIso e he).interior = e '' Q.interior := by
  rw [SimplePolygonDomain.interior_eq_jordanInside, SimplePolygonDomain.interior_eq_jordanInside,
    Q.mapIso_boundary e he]
  exact (TauCeti.image_jordanInside_homeomorph (affIsoHomeomorph e he) Q.boundary).symm

/-- Image of a `PolygonalDomain` under an isometric affine equivalence `e : ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def PolygonalDomain.mapIso (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) : PolygonalDomain where
  outer := P.outer.mapIso e he
  numHoles := P.numHoles
  holes := fun i ↦ (P.holes i).mapIso e he
  holes_strictlyEnclosed := fun i ↦ by
    rw [(P.holes i).mapIso_boundary e he, P.outer.mapIso_boundary e he]
    exact (TauCeti.jordanStrictlyEncloses_image_homeomorph_iff
      (affIsoHomeomorph e he)).mpr (P.holes_strictlyEnclosed i)
  holes_disjoint := fun i j hij ↦ by
    rw [(P.holes i).mapIso_region e he, (P.holes j).mapIso_region e he]
    exact Set.disjoint_image_of_injective e.injective (P.holes_disjoint i j hij)

theorem PolygonalDomain.mapIso_outer (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (P.mapIso e he).outer = P.outer.mapIso e he := by rfl

theorem PolygonalDomain.mapIso_numHoles (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) : (P.mapIso e he).numHoles = P.numHoles := by rfl

theorem PolygonalDomain.mapIso_holes (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) (i : Fin (P.mapIso e he).numHoles) :
    (P.mapIso e he).holes i = (P.holes (i.cast (P.mapIso_numHoles e he))).mapIso e he := by rfl

theorem PolygonalDomain.mapIso_boundary (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (P.mapIso e he).boundary = e '' P.boundary := by
  rw [PolygonalDomain.boundary_eq_union, PolygonalDomain.boundary_eq_union]
  simp only [PolygonalDomain.mapIso, SimplePolygonDomain.mapIso_boundary,
    Set.image_union, Set.image_iUnion]

theorem PolygonalDomain.mapIso_freeSpace (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (P.mapIso e he).freeSpace = e '' P.freeSpace := by
  rw [PolygonalDomain.freeSpace_eq_sdiff, PolygonalDomain.freeSpace_eq_sdiff]
  simp only [PolygonalDomain.mapIso, SimplePolygonDomain.mapIso_region,
    SimplePolygonDomain.mapIso_interior, ← Set.image_iUnion, Set.image_sdiff e.injective]

/-- Exact isometry invariance of `TauCeti.intrinsicEDist` on subspaces mapped by an isometric
equivalence `e : ℂ ≃ᵃ[ℝ] ℂ`. -/
theorem intrinsicEDist_mapIso {D₁ D₂ : Set ℂ} (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e)
    (hD : e '' D₁ = D₂) (p q : ↥D₁) :
    TauCeti.intrinsicEDist (⟨e p.1, hD ▸ Set.mem_image_of_mem e p.2⟩ : ↥D₂)
      ⟨e q.1, hD ▸ Set.mem_image_of_mem e q.2⟩ =
      TauCeti.intrinsicEDist p q := by
  have hle : ∀ {A B : Set ℂ} (f : ℂ ≃ᵃ[ℝ] ℂ) (hf : Isometry f) (hAB : f '' A = B) (x y : ↥A),
      TauCeti.intrinsicEDist (⟨f x.1, hAB ▸ Set.mem_image_of_mem f x.2⟩ : ↥B)
        ⟨f y.1, hAB ▸ Set.mem_image_of_mem f y.2⟩ ≤ TauCeti.intrinsicEDist x y := by
    intro A B f hf hAB x y
    rw [TauCeti.intrinsicEDist_def, TauCeti.intrinsicEDist_def]
    refine le_iInf fun γ ↦ ?_
    let fsub : ↥A → ↥B := fun a ↦ ⟨f a.1, hAB ▸ Set.mem_image_of_mem f a.2⟩
    have hfsub_iso : Isometry fsub := fun a b ↦ hf a.1 b.1
    let γ' : Path (fsub x) (fsub y) := γ.map hfsub_iso.continuous
    refine (iInf_le _ γ').trans ?_
    have hvar : eVariationOn γ' Set.univ = eVariationOn γ Set.univ := by
      unfold eVariationOn
      refine iSup_congr fun u ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      exact hfsub_iso (γ (u.2.1 (i + 1))) (γ (u.2.1 i))
    exact hvar.le
  have hinv_iso : Isometry e.symm := by
    rw [isometry_iff_dist_eq]
    intro x y
    have h1 := isometry_iff_dist_eq.mp he (e.symm x) (e.symm y)
    simpa using h1.symm
  have hD_inv : e.symm '' D₂ = D₁ := by
    rw [← hD]
    ext z
    simp [Set.mem_image]
  refine le_antisymm (hle e he hD p q) ?_
  let p' : ↥D₂ := ⟨e p.1, hD ▸ Set.mem_image_of_mem e p.2⟩
  let q' : ↥D₂ := ⟨e q.1, hD ▸ Set.mem_image_of_mem e q.2⟩
  have hback := hle e.symm hinv_iso hD_inv p' q'
  have hp_eq : ∀ h, (⟨e.symm p'.1, h⟩ : ↥D₁) = p := fun _ ↦ Subtype.ext (e.symm_apply_apply p.1)
  have hq_eq : ∀ h, (⟨e.symm q'.1, h⟩ : ↥D₁) = q := fun _ ↦ Subtype.ext (e.symm_apply_apply q.1)
  rw [hp_eq, hq_eq] at hback
  exact hback

/-- Exact isometry invariance of `geodesicDist` under an isometric affine equivalence `e`. -/
theorem geodesicDist_mapIso {D₁ D₂ : Set ℂ} (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e)
    (hD : e '' D₁ = D₂) (p q : ↥D₁) :
    geodesicDist D₂ ⟨e p.1, hD ▸ Set.mem_image_of_mem e p.2⟩
      ⟨e q.1, hD ▸ Set.mem_image_of_mem e q.2⟩ = geodesicDist D₁ p q := by
  simp only [geodesicDist_eq_toReal, intrinsicEDist_mapIso e he hD p q]

/-- For every finite set `F ⊆ ℂ`, there exists a unit complex number `u` (`‖u‖ = 1`) such that
multiplying by `u` gives all distinct points of `F` distinct real parts. -/
theorem exists_unit_generic_re (F : Finset ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (u * a).re ≠ (u * b).re := by
  classical
  let bad : Finset ℝ := (F ×ˢ F).image fun ab ↦ (ab.1 - ab.2).re / (ab.1 - ab.2).im
  let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  have ht_not' : t ∉ bad := by
    intro ht
    have hne : bad.Nonempty := ⟨t, ht⟩
    have hle : t ≤ bad.max' hne := Finset.le_max' bad t ht
    simp only [t, hne, ↓reduceDIte] at hle
    linarith
  let w : ℂ := ⟨1, t⟩
  have hw_pos : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp [w] at this
  let u : ℂ := (‖w‖ : ℂ)⁻¹ * w
  refine ⟨u, ?_, fun a ha b hb hab heq ↦ ?_⟩
  · dsimp only [u]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      inv_mul_cancel₀ hw_pos.ne']
  · have hre0 : (u * (a - b)).re = 0 := by
      rw [mul_sub, Complex.sub_re, sub_eq_zero]
      exact heq
    have hscale : (u * (a - b)).re = ‖w‖⁻¹ * (w * (a - b)).re := by
      dsimp only [u]
      rw [mul_assoc, show ((‖w‖ : ℂ)⁻¹) = ((‖w‖⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
    rw [hscale, mul_eq_zero] at hre0
    have hw_re : (w * (a - b)).re = 0 := hre0.resolve_left (inv_ne_zero hw_pos.ne')
    simp only [Complex.mul_re, w] at hw_re
    have hdiff : (a - b).re - t * (a - b).im = 0 := by linarith
    by_cases him : (a - b).im = 0
    · have hre : (a - b).re = 0 := by rw [him, mul_zero, sub_zero] at hdiff; exact hdiff
      apply hab
      apply sub_eq_zero.mp
      exact Complex.ext hre him
    · have ht_eq : t = (a - b).re / (a - b).im := by
        rw [eq_div_iff him]
        linarith
      apply ht_not'
      rw [ht_eq]
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

end DomainTransformations

/-! ### 2. Open Free-Space Interior: Density and Path-Connectedness -/

section InteriorFreeSpace

/-- The open free-space interior of a polygonal domain: `outer.interior` minus the closed regions
of all holes. -/
noncomputable def PolygonalDomain.interiorFreeSpace (P : PolygonalDomain) : Set ℂ :=
  P.outer.interior \ ⋃ i : Fin P.numHoles, (P.holes i).region

theorem PolygonalDomain.mem_interiorFreeSpace_iff (P : PolygonalDomain) {z : ℂ} :
    z ∈ P.interiorFreeSpace ↔
      z ∈ P.outer.interior ∧ ∀ i : Fin P.numHoles, z ∉ (P.holes i).region := by
  simp [PolygonalDomain.interiorFreeSpace]

theorem PolygonalDomain.interiorFreeSpace_subset_freeSpace (P : PolygonalDomain) :
    P.interiorFreeSpace ⊆ P.freeSpace := by
  intro z hz
  rw [P.mem_interiorFreeSpace_iff] at hz
  rw [PolygonalDomain.freeSpace_eq_sdiff]
  refine ⟨?_, ?_⟩
  · rw [SimplePolygonDomain.region_eq_filledHull]
    exact TauCeti.jordanInside_subset_filledHull _
      (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz.1)
  · simp only [Set.mem_iUnion, not_exists]
    intro i hi
    exact hz.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸
      TauCeti.jordanInside_subset_filledHull _
        (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))

theorem PolygonalDomain.isOpen_interiorFreeSpace (P : PolygonalDomain) :
    IsOpen P.interiorFreeSpace := by
  have hout : IsOpen P.outer.interior := by
    rw [SimplePolygonDomain.interior_eq_jordanInside]
    exact P.outer.isJordanCurve_boundary.isOpen_jordanInside
  have hholes : IsClosed (⋃ i : Fin P.numHoles, (P.holes i).region) :=
    isClosed_iUnion_of_finite fun i ↦ (P.holes i).isCompact_region.isClosed
  exact hout.sdiff hholes

theorem PolygonalDomain.mapIso_interiorFreeSpace (P : PolygonalDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (P.mapIso e he).interiorFreeSpace = e '' P.interiorFreeSpace := by
  change (P.outer.mapIso e he).interior \ ⋃ i, ((P.holes i).mapIso e he).region =
    e '' (P.outer.interior \ ⋃ i, (P.holes i).region)
  simp only [SimplePolygonDomain.mapIso_interior, SimplePolygonDomain.mapIso_region,
    ← Set.image_iUnion, Set.image_sdiff e.injective]

theorem PolygonalDomain.disjoint_interiorFreeSpace_boundary (P : PolygonalDomain) :
    Disjoint P.interiorFreeSpace P.boundary := by
  rw [Set.disjoint_left]
  intro z hz hzb
  rw [P.mem_interiorFreeSpace_iff] at hz
  rw [PolygonalDomain.boundary_eq_union] at hzb
  rcases hzb with hout | hhole
  · have hz1 : z ∈ TauCeti.jordanInside P.outer.boundary :=
      SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz.1
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz1 hout
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
    exact hz.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hi)

/-- The open free-space interior is dense in the compact free space:
`closure P.interiorFreeSpace = P.freeSpace`. -/
theorem PolygonalDomain.closure_interiorFreeSpace (P : PolygonalDomain) :
    closure P.interiorFreeSpace = P.freeSpace := by
  refine Set.Subset.antisymm
    (closure_minimal P.interiorFreeSpace_subset_freeSpace P.isCompact_freeSpace.isClosed) ?_
  intro z hz
  rw [PolygonalDomain.freeSpace_eq_sdiff] at hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz_int : z ∈ P.interiorFreeSpace
  · exact ⟨z, hz_int, by simpa using hε⟩
  · -- `z` lies on either `P.outer.boundary` or `(P.holes i).boundary` for some `i`.
    by_cases hz_out : z ∈ P.outer.boundary
    · have hholes_cl : IsClosed (⋃ i : Fin P.numHoles, (P.holes i).region) :=
        isClosed_iUnion_of_finite fun i ↦ (P.holes i).isCompact_region.isClosed
      have hz_not_holes : z ∉ ⋃ i : Fin P.numHoles, (P.holes i).region := by
        simp only [Set.mem_iUnion, not_exists]
        intro i hi
        have hsub : (P.holes i).region ⊆ P.outer.interior := by
          rw [SimplePolygonDomain.region_eq_filledHull,
            SimplePolygonDomain.interior_eq_jordanInside]
          exact (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
            (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
        have h1 : z ∈ TauCeti.jordanInside P.outer.boundary :=
          SimplePolygonDomain.interior_eq_jordanInside _ ▸ hsub hi
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) h1 hz_out
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hholes_cl.isOpen_compl z hz_not_holes
      have hz_cl : z ∈ closure P.outer.interior := by
        rw [SimplePolygonDomain.interior_eq_jordanInside,
          P.outer.isJordanCurve_boundary.closure_jordanInside]
        exact SimplePolygonDomain.region_eq_filledHull _ ▸ hz.1
      obtain ⟨y, hy_int, hy_dist⟩ := Metric.mem_closure_iff.mp hz_cl (min ε r) (lt_min hε hr_pos)
      have hy_ball : y ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_comm]
        exact hy_dist.trans_le (min_le_right _ _)
      refine ⟨y, ?_, hy_dist.trans_le (min_le_left _ _)⟩
      exact ⟨hy_int, hr_sub hy_ball⟩
    · have hz_out_int : z ∈ P.outer.interior := by
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hz.1, hz_out⟩
      have hex_hole : ∃ i : Fin P.numHoles, z ∈ (P.holes i).region := by
        by_contra hnone
        push Not at hnone
        exact hz_int ((P.mem_interiorFreeSpace_iff).mpr ⟨hz_out_int, hnone⟩)
      obtain ⟨i, hi_reg⟩ := hex_hole
      have hi_not_int : z ∉ (P.holes i).interior := fun h ↦
        hz.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
      have hi_bd : z ∈ (P.holes i).boundary := by
        have h1 : z ∈ TauCeti.filledHull (P.holes i).boundary :=
          SimplePolygonDomain.region_eq_filledHull _ ▸ hi_reg
        have h2 : z ∉ TauCeti.jordanInside (P.holes i).boundary := by
          rwa [← SimplePolygonDomain.interior_eq_jordanInside]
        rw [TauCeti.mem_jordanInside_iff] at h2
        push Not at h2
        exact h2 h1
      let U : Set ℂ := P.outer.interior \ ⋃ (j : Fin P.numHoles) (_ : j ≠ i), (P.holes j).region
      have hU_open : IsOpen U := by
        have hcl : IsClosed (⋃ (j : Fin P.numHoles) (_ : j ≠ i), (P.holes j).region) :=
          isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
            (P.holes j).isCompact_region.isClosed
        have hout_open : IsOpen P.outer.interior := by
          rw [SimplePolygonDomain.interior_eq_jordanInside]
          exact P.outer.isJordanCurve_boundary.isOpen_jordanInside
        exact hout_open.sdiff hcl
      have hzU : z ∈ U := by
        refine ⟨hz_out_int, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        intro j hji hj
        exact Set.disjoint_left.mp (P.holes_disjoint j i hji) hj hi_reg
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z hzU
      have hz_cl_out : z ∈ closure (TauCeti.jordanOutside (P.holes i).boundary) := by
        rw [(P.holes i).isJordanCurve_boundary.closure_jordanOutside_eq_union]
        exact Or.inl hi_bd
      obtain ⟨y, hy_out, hy_dist⟩ :=
        Metric.mem_closure_iff.mp hz_cl_out (min ε r) (lt_min hε hr_pos)
      have hyU : y ∈ U := hr_sub (by
        rw [Metric.mem_ball, dist_comm]
        exact hy_dist.trans_le (min_le_right _ _))
      refine ⟨y, (P.mem_interiorFreeSpace_iff).mpr ⟨hyU.1, fun j hj ↦ ?_⟩,
        hy_dist.trans_le (min_le_left _ _)⟩
      by_cases hji : j = i
      · subst hji
        exact TauCeti.mem_jordanOutside_iff.mp hy_out
          (SimplePolygonDomain.region_eq_filledHull _ ▸ hj)
      · exact hyU.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, hj⟩⟩)

/-- The open free-space interior of every polygonal domain is nonempty. -/
theorem PolygonalDomain.nonempty_interiorFreeSpace (P : PolygonalDomain) :
    P.interiorFreeSpace.Nonempty := by
  have hne_bd : P.outer.boundary.Nonempty := by
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    exact ⟨P.outer.poly.toPolygon 0, Polygon.apply_mem_boundary ℝ P.outer.poly.toPolygon 0⟩
  obtain ⟨z₀, hz₀⟩ := hne_bd
  have hz₀_free : z₀ ∈ P.freeSpace := by
    rw [PolygonalDomain.freeSpace_eq_sdiff]
    refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz₀, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi
    have hsub : (P.holes i).interior ⊆ P.outer.interior := by
      rw [SimplePolygonDomain.interior_eq_jordanInside,
        SimplePolygonDomain.interior_eq_jordanInside]
      exact (TauCeti.jordanInside_subset_filledHull _).trans
        ((P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
          (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary)
    have h1 : z₀ ∈ TauCeti.jordanInside P.outer.boundary :=
      SimplePolygonDomain.interior_eq_jordanInside _ ▸ hsub hi
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) h1 hz₀
  rw [← P.closure_interiorFreeSpace, Metric.mem_closure_iff] at hz₀_free
  obtain ⟨y, hy, _⟩ := hz₀_free 1 zero_lt_one
  exact ⟨y, hy⟩

/-- The open free-space interior of every polygonal domain is connected (proved by induction on
the number of holes via `TauCeti.janiszewski`). -/
theorem PolygonalDomain.isConnected_interiorFreeSpace (P : PolygonalDomain) :
    IsConnected P.interiorFreeSpace := by
  refine ⟨P.nonempty_interiorFreeSpace, isPreconnected_of_forall_pair fun z hz w hw ↦ ?_⟩
  -- Induct on `k ≤ P.numHoles` to show `w ∈ connectedComponentIn (K_k)ᶜ z` where
  -- `K_k = outer.boundary ∪ ⋃_{i < k} (holes i).region`.
  let K (k : ℕ) : Set ℂ :=
    P.outer.boundary ∪ ⋃ (i : Fin P.numHoles) (_ : i.1 < k), (P.holes i).region
  have hK_comp : ∀ k : ℕ, IsCompact (K k) := fun k ↦
    P.outer.isJordanCurve_boundary.isCompact.union
      (isCompact_iUnion fun i ↦ by
        by_cases h : i.1 < k
        · simp [h, (P.holes i).isCompact_region]
        · simp [h])
  have hK_cl : ∀ k : ℕ, IsClosed (K k) := fun k ↦ (hK_comp k).isClosed
  have hK_bdd : ∀ k : ℕ, Bornology.IsBounded (K k) := fun k ↦ (hK_comp k).isBounded
  have hz_out_ji : z ∈ TauCeti.jordanInside P.outer.boundary :=
    SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz.1
  have hw_out_ji : w ∈ TauCeti.jordanInside P.outer.boundary :=
    SimplePolygonDomain.interior_eq_jordanInside _ ▸ hw.1
  have hind : ∀ k : ℕ, k ≤ P.numHoles → w ∈ connectedComponentIn (K k)ᶜ z := by
    intro k
    induction k with
    | zero =>
      intro _
      have hK0 : K 0 = P.outer.boundary := by
        ext u; simp [K]
      rw [hK0, P.outer.isJordanCurve_boundary.connectedComponentIn_compl_eq_jordanInside hz_out_ji]
      exact hw_out_ji
    | succ m ih =>
      intro hsm
      have hm_le : m ≤ P.numHoles := Nat.le_of_succ_le hsm
      let idx : Fin P.numHoles := ⟨m, hsm⟩
      have hK_succ : K (m + 1) = K m ∪ (P.holes idx).region := by
        ext u
        simp only [K, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (ho | ⟨i, hi, hui⟩)
          · exact Or.inl (Or.inl ho)
          · by_cases him : i.1 = m
            · have hi_eq : i = idx := Fin.ext him
              exact Or.inr (hi_eq ▸ hui)
            · exact Or.inl (Or.inr ⟨i, by omega, hui⟩)
        · rintro ((ho | ⟨i, hi, hui⟩) | hidx)
          · exact Or.inl ho
          · exact Or.inr ⟨i, by omega, hui⟩
          · exact Or.inr ⟨idx, Nat.lt_succ_self m, hidx⟩
      have hdisj_inter : K m ∩ (P.holes idx).region = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u ⟨huK, huH⟩ ↦ ?_
        have hsub_out : (P.holes idx).region ⊆ TauCeti.jordanInside P.outer.boundary := by
          rw [SimplePolygonDomain.region_eq_filledHull]
          exact (P.holes_strictlyEnclosed idx).filledHull_subset_jordanInside
            (P.holes idx).isJordanCurve_boundary P.outer.isJordanCurve_boundary
        rcases huK with hout | hprev
        · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) (hsub_out huH) hout
        · obtain ⟨j, hj_lt, huj⟩ := Set.mem_iUnion₂.mp hprev
          have hne : j ≠ idx := fun h ↦ by
            have := congrArg Fin.val h
            dsimp only [idx] at this
            omega
          exact Set.disjoint_left.mp (P.holes_disjoint j idx hne) huj huH
      have hS_sep : w ∈ connectedComponentIn (K m)ᶜ z := ih hm_le
      have hT_sep : w ∈ connectedComponentIn ((P.holes idx).region)ᶜ z := by
        have hcompl_eq :
            ((P.holes idx).region)ᶜ = TauCeti.jordanOutside (P.holes idx).boundary := by
          ext u
          rw [Set.mem_compl_iff, SimplePolygonDomain.region_eq_filledHull,
            TauCeti.mem_jordanOutside_iff]
        rw [hcompl_eq]
        have hz_out : z ∈ TauCeti.jordanOutside (P.holes idx).boundary :=
          TauCeti.mem_jordanOutside_iff.mpr
            (by rw [← SimplePolygonDomain.region_eq_filledHull]
                exact (P.mem_interiorFreeSpace_iff.mp hz).2 idx)
        have hw_out : w ∈ TauCeti.jordanOutside (P.holes idx).boundary :=
          TauCeti.mem_jordanOutside_iff.mpr
            (by rw [← SimplePolygonDomain.region_eq_filledHull]
                exact (P.mem_interiorFreeSpace_iff.mp hw).2 idx)
        exact (P.holes idx).isJordanCurve_boundary.isConnected_jordanOutside.isPreconnected
          |>.subset_connectedComponentIn hz_out Set.Subset.rfl hw_out
      rw [hK_succ]
      exact TauCeti.janiszewski (hK_cl m) (P.holes idx).isCompact_region.isClosed
        (hK_bdd m) (P.holes idx).isCompact_region.isBounded
        (hdisj_inter ▸ isPreconnected_empty) hS_sep hT_sep
  have hK_all :
      K P.numHoles = P.outer.boundary ∪ ⋃ i : Fin P.numHoles, (P.holes i).region := by
    ext u
    simp only [K, Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.imp id (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩),
      fun h ↦ h.imp id (fun ⟨i, hi⟩ ↦ ⟨i, i.2, hi⟩)⟩
  have hw_comp : w ∈ connectedComponentIn (K P.numHoles)ᶜ z := hind P.numHoles le_rfl
  refine ⟨connectedComponentIn (K P.numHoles)ᶜ z, fun u hu ↦ ?_,
    mem_connectedComponentIn (fun h ↦ ?_), hw_comp, isPreconnected_connectedComponentIn⟩
  · have hu_compl : u ∈ (K P.numHoles)ᶜ := connectedComponentIn_subset _ z hu
    rw [hK_all] at hu_compl
    have hu_in_out : u ∈ P.outer.interior := by
      rw [SimplePolygonDomain.interior_eq_jordanInside,
        ← P.outer.isJordanCurve_boundary.connectedComponentIn_compl_eq_jordanInside hz_out_ji]
      have hsub : (K P.numHoles)ᶜ ⊆ P.outer.boundaryᶜ := by
        rw [hK_all]; exact Set.compl_subset_compl.mpr Set.subset_union_left
      exact connectedComponentIn_mono z hsub hu
    exact ⟨hu_in_out, fun h ↦ hu_compl (Or.inr h)⟩
  · rw [hK_all] at h
    rcases h with hout | hhole
    · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz_out_ji hout
    · exact hz.2 hhole

/-- The open free-space interior of every polygonal domain is path-connected. -/
theorem PolygonalDomain.isPathConnected_interiorFreeSpace (P : PolygonalDomain) :
    IsPathConnected P.interiorFreeSpace :=
  P.isOpen_interiorFreeSpace.isConnected_iff_isPathConnected.mp P.isConnected_interiorFreeSpace

end InteriorFreeSpace

end Papers.arxiv_2103_05931
