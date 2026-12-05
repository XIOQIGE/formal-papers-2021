module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan S. Fox, "Geodesic bicombings on some
   hyperspaces", arXiv:2106.12681v2, https://arxiv.org/abs/2106.12681. Original paper copyright
   (c) 2021-2022 Logan S. Fox, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.BusemannSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2106_12681.ConicalBicombing
public import Papers.arxiv_2106_12681.Hyperspace
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Reversibility, Normed Convex-Subset Bicombings, and Geodesic Non-Uniqueness

This module formalizes the general reversibility corollary, isometric transport of geodesic
bicombings, the normed convex-subset special case (over $\mathbb{R}$ and $\mathbb{C}$), and the
geodesic non-uniqueness examples in $CK(\mathbb{R})$, $CB(\mathbb{R})$, $CK(\mathbb{R}^{n+1})$,
and $CB(\mathbb{R}^{n+1})$ from Section 4 of Logan S. Fox, *Geodesic bicombings on some
hyperspaces* (`arXiv:2106.12681v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_12681.bicombingJoin_symm`,
  `Papers.arxiv_2106_12681.isReversible_hyperspaceBicombing`: symmetry of pairwise geodesic joins
  and preservation of reversibility on $CB(X)$.
- `Papers.arxiv_2106_12681.GeodesicBicombing.mapIsometryEquiv`,
  `Papers.arxiv_2106_12681.ConvexClosedBoundeds.mapIsometryEquiv`,
  `Papers.arxiv_2106_12681.hyperspaceBicombing_mapIsometryEquiv`: pushforward of geodesic
  bicombings and $CB(X)$ across isometric equivalences, preserving conicality, convexity,
  consistency, and reversibility and intertwining `hyperspaceBicombing`.
- `Papers.arxiv_2106_12681.isConvexSet_bicombingJoin_convexSubsetBicombing`,
  `Papers.arxiv_2106_12681.coe_hyperspaceBicombing_convexSubset`,
  `Papers.arxiv_2106_12681.image_val_hyperspaceBicombing_convexSubset`,
  `Papers.arxiv_2106_12681.isReversible_hyperspaceBicombing_convexSubset`,
  `Papers.arxiv_2106_12681.isConsistent_hyperspaceBicombing_convexSubset`,
  `Papers.arxiv_2106_12681.isConvexBicombing_hyperspaceBicombing_convexSubset`,
  `Papers.arxiv_2106_12681.complexConvexSubsetBicombing`,
  `Papers.arxiv_2106_12681.isReversible_isConsistent_isConvexBicombing_complexConvexSubset`:
  reversible consistent convex bicombing on $CB(S)$ for any convex subset $S$ of a real or complex
  normed space (without requiring $S$ to be closed in the ambient space).
- `Papers.arxiv_2106_12681.ckIntervalA`, `Papers.arxiv_2106_12681.ckIntervalB`,
  `Papers.arxiv_2106_12681.ckIntervalU`, `Papers.arxiv_2106_12681.ckIntervalV`,
  `Papers.arxiv_2106_12681.γU`, `Papers.arxiv_2106_12681.γV`,
  `Papers.arxiv_2106_12681.ckEuclideanBoxA`, `Papers.arxiv_2106_12681.ckEuclideanBoxB`,
  `Papers.arxiv_2106_12681.ckEuclideanBoxU`, `Papers.arxiv_2106_12681.ckEuclideanBoxV`,
  `Papers.arxiv_2106_12681.not_isBusemannSpace_convexNonemptyCompacts_real`,
  `Papers.arxiv_2106_12681.not_isCATZeroSpace_convexNonemptyCompacts_real`,
  `Papers.arxiv_2106_12681.not_isBusemannSpace_convexClosedBoundeds_real`,
  `Papers.arxiv_2106_12681.not_isCATZeroSpace_convexClosedBoundeds_real`,
  `Papers.arxiv_2106_12681.not_isBusemannSpace_convexNonemptyCompacts_euclidean`,
  `Papers.arxiv_2106_12681.not_isCATZeroSpace_convexNonemptyCompacts_euclidean`,
  `Papers.arxiv_2106_12681.not_isBusemannSpace_convexClosedBoundeds_euclidean`,
  `Papers.arxiv_2106_12681.not_isCATZeroSpace_convexClosedBoundeds_euclidean`: explicit distinct
  geodesics in $CK(\mathbb{R})$, $CB(\mathbb{R})$, $CK(\mathbb{R}^{n+1})$, and
  $CB(\mathbb{R}^{n+1})$, refuting Busemann and $\mathrm{CAT}(0)$ nonpositive curvature.

## Source correspondence

- Section 4 (`\label{sec: cases}`, `BicombingHyperspace.tex`, lines 396–476):
  - Corollary 4.2 (`\label{cor: reversible}`, lines 402–404): `bicombingJoin_symm`,
    `isReversible_hyperspaceBicombing`.
  - Proposition 4.3 (`\label{prop: hrmndr2}`, lines 413–433):
    `isConvexSet_bicombingJoin_convexSubsetBicombing`, `coe_hyperspaceBicombing_convexSubset`,
    `image_val_hyperspaceBicombing_convexSubset`, `isReversible_hyperspaceBicombing_convexSubset`,
    `isConsistent_hyperspaceBicombing_convexSubset`,
    `isConvexBicombing_hyperspaceBicombing_convexSubset`, `complexConvexSubsetBicombing`,
    `isReversible_isConsistent_isConvexBicombing_complexConvexSubset`.
  - Example 4.6 (lines 471–476): `dist_ckInterval`, `ckIntervalA`, `ckIntervalB`, `ckIntervalU`,
    `ckIntervalV`, `dist_ckIntervalA_ckIntervalB`, `dist_ckIntervalA_ckIntervalU`,
    `dist_ckIntervalA_ckIntervalV`, `dist_ckIntervalB_ckIntervalU`,
    `dist_ckIntervalB_ckIntervalV`, `ckIntervalU_ne_ckIntervalV`, `γU`, `γV`,
    `isGeodesicSegment_γU`, `isGeodesicSegment_γV`, `γU_half_ne_γV_half`,
    `not_isBusemannSpace_convexNonemptyCompacts_real`,
    `not_isCATZeroSpace_convexNonemptyCompacts_real`,
    `not_isBusemannSpace_convexClosedBoundeds_real`,
    `not_isCATZeroSpace_convexClosedBoundeds_real`, `ckCylinderEmbed`, `isometry_ckCylinderEmbed`,
    `ckEuclideanBoxA`, `ckEuclideanBoxB`, `ckEuclideanBoxU`, `ckEuclideanBoxV`,
    `γUEuclidean`, `γVEuclidean`, `not_isBusemannSpace_convexNonemptyCompacts_euclidean`,
    `not_isCATZeroSpace_convexNonemptyCompacts_euclidean`,
    `not_isBusemannSpace_convexClosedBoundeds_euclidean`,
    `not_isCATZeroSpace_convexClosedBoundeds_euclidean`.

## Formalization notes

None.
-/

public section
noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2106_12681

/-! ### Reversibility of Hyperspace Geodesic Bicombings -/

section Reversibility

variable {X : Type*} [MetricSpace X]

/-- Under a reversible geodesic bicombing $\sigma$, reversing the parameter $t \mapsto 1 - t$
swaps the two set arguments of `bicombingJoin`. -/
theorem bicombingJoin_symm {σ : GeodesicBicombing X} (hrev : σ.IsReversible) (A B : Set X)
    (t : unitInterval) :
    bicombingJoin σ A B t = bicombingJoin σ B A (unitInterval.symm t) := by
  ext z
  simp only [mem_bicombingJoin_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, (GeodesicBicombing.isReversible_iff.1 hrev a b t).symm⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, GeodesicBicombing.isReversible_iff.1 hrev a b t⟩

/-- If a consistent convex geodesic bicombing $\sigma$ on $X$ is reversible, then the induced
conical bicombing `hyperspaceBicombing` on $CB(X)$ is also reversible. -/
theorem isReversible_hyperspaceBicombing {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (hrev : σ.IsReversible) :
    (hyperspaceBicombing hcons hconv).IsReversible := by
  rw [GeodesicBicombing.isReversible_iff]
  intro A B t
  apply ConvexClosedBoundeds.ext
  rw [coe_hyperspaceBicombing, coe_hyperspaceBicombing, bicombingJoin_symm hrev]

end Reversibility

/-! ### Isometric Transport of Geodesic Bicombings and Hyperspaces -/

namespace GeodesicBicombing

section MapIsometryEquiv

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Push forward a `GeodesicBicombing` along an isometric equivalence $e : X \simeq_i Y$. -/
def mapIsometryEquiv (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) : GeodesicBicombing Y where
  toFun x y t := e (σ (e.symm x) (e.symm y) t)
  apply_zero' x y := by rw [σ.apply_zero, e.apply_symm_apply]
  apply_one' x y := by rw [σ.apply_one, e.apply_symm_apply]
  dist_apply_eq' x y s t := by rw [e.dist_eq, σ.dist_apply_eq, e.symm.dist_eq]

theorem mapIsometryEquiv_def (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e : Y → Y → unitInterval → Y) =
      fun x y t ↦ e (σ (e.symm x) (e.symm y) t) := by rfl

@[simp, grind =]
theorem mapIsometryEquiv_apply (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) (x y : Y)
    (t : unitInterval) :
    σ.mapIsometryEquiv e x y t = e (σ (e.symm x) (e.symm y) t) := by rfl

@[grind =]
theorem mapIsometryEquiv_apply_coe (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) (x y : X)
    (t : unitInterval) :
    σ.mapIsometryEquiv e (e x) (e y) t = e (σ x y t) := by
  rw [mapIsometryEquiv_apply, e.symm_apply_apply, e.symm_apply_apply]

@[simp]
theorem mapIsometryEquiv_refl (σ : GeodesicBicombing X) :
    σ.mapIsometryEquiv (IsometryEquiv.refl X) = σ := by
  ext x y t
  rfl

theorem mapIsometryEquiv_trans (σ : GeodesicBicombing X) (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) :
    (σ.mapIsometryEquiv e₁).mapIsometryEquiv e₂ = σ.mapIsometryEquiv (e₁.trans e₂) := by
  ext x y t
  rfl

@[simp]
theorem mapIsometryEquiv_symm (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).mapIsometryEquiv e.symm = σ := by
  ext x y t
  simp

/-- Uniqueness characterization: if $e : X \simeq_i Y$ intertwines $\sigma$ and $\tau$, then
$\tau = \sigma.\mathrm{mapIsometryEquiv}\ e$. -/
theorem eq_mapIsometryEquiv_of_semiconj {σ : GeodesicBicombing X} {τ : GeodesicBicombing Y}
    (e : X ≃ᵢ Y) (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t) :
    τ = σ.mapIsometryEquiv e := by
  ext x y t
  rw [mapIsometryEquiv_apply, he, e.apply_symm_apply, e.apply_symm_apply]

theorem IsConical.mapIsometryEquiv {σ : GeodesicBicombing X} (h : σ.IsConical) (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).IsConical := by
  rw [isConical_iff]
  intro a b c d t
  rw [mapIsometryEquiv_apply, mapIsometryEquiv_apply, e.dist_eq,
    ← e.symm.dist_eq a c, ← e.symm.dist_eq b d]
  exact isConical_iff.1 h (e.symm a) (e.symm b) (e.symm c) (e.symm d) t

@[simp]
theorem isConical_mapIsometryEquiv_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).IsConical ↔ σ.IsConical :=
  ⟨fun h ↦ by simpa using h.mapIsometryEquiv e.symm, fun h ↦ h.mapIsometryEquiv e⟩

theorem IsConvexBicombing.mapIsometryEquiv {σ : GeodesicBicombing X} (h : σ.IsConvexBicombing)
    (e : X ≃ᵢ Y) : (σ.mapIsometryEquiv e).IsConvexBicombing := by
  rw [isConvexBicombing_iff_unitComb]
  intro a b c d r s t
  simp only [mapIsometryEquiv_apply, e.dist_eq]
  exact isConvexBicombing_iff_unitComb.1 h (e.symm a) (e.symm b) (e.symm c) (e.symm d) r s t

@[simp]
theorem isConvexBicombing_mapIsometryEquiv_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).IsConvexBicombing ↔ σ.IsConvexBicombing :=
  ⟨fun h ↦ by simpa using h.mapIsometryEquiv e.symm, fun h ↦ h.mapIsometryEquiv e⟩

theorem IsConsistent.mapIsometryEquiv {σ : GeodesicBicombing X} (h : σ.IsConsistent)
    (e : X ≃ᵢ Y) : (σ.mapIsometryEquiv e).IsConsistent := by
  rw [isConsistent_iff]
  intro x y r s t hrs
  simp only [mapIsometryEquiv_apply, e.symm_apply_apply]
  rw [isConsistent_iff.1 h (e.symm x) (e.symm y) r s t hrs]

@[simp]
theorem isConsistent_mapIsometryEquiv_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).IsConsistent ↔ σ.IsConsistent :=
  ⟨fun h ↦ by simpa using h.mapIsometryEquiv e.symm, fun h ↦ h.mapIsometryEquiv e⟩

theorem IsReversible.mapIsometryEquiv {σ : GeodesicBicombing X} (h : σ.IsReversible)
    (e : X ≃ᵢ Y) : (σ.mapIsometryEquiv e).IsReversible := by
  rw [isReversible_iff]
  intro x y t
  simp only [mapIsometryEquiv_apply]
  rw [isReversible_iff.1 h (e.symm x) (e.symm y) t]

@[simp]
theorem isReversible_mapIsometryEquiv_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y) :
    (σ.mapIsometryEquiv e).IsReversible ↔ σ.IsReversible :=
  ⟨fun h ↦ by simpa using h.mapIsometryEquiv e.symm, fun h ↦ h.mapIsometryEquiv e⟩

/-- Pushforward of $\sigma$-convexity of sets along an isometric equivalence. -/
theorem isConvexSet_mapIsometryEquiv_image_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y)
    {C : Set X} : (σ.mapIsometryEquiv e).IsConvexSet (e '' C) ↔ σ.IsConvexSet C := by
  rw [isConvexSet_iff, isConvexSet_iff]
  constructor
  · intro hC x hx y hy t
    have hmem := hC (mem_image_of_mem e hx) (mem_image_of_mem e hy) t
    rw [mapIsometryEquiv_apply_coe] at hmem
    exact e.injective.mem_set_image.1 hmem
  · rintro hC _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t
    rw [mapIsometryEquiv_apply_coe]
    exact mem_image_of_mem e (hC hx hy t)

theorem isConvexSet_mapIsometryEquiv_iff {σ : GeodesicBicombing X} (e : X ≃ᵢ Y) {D : Set Y} :
    (σ.mapIsometryEquiv e).IsConvexSet D ↔ σ.IsConvexSet (e.symm '' D) := by
  have hD : e '' (e.symm '' D) = D := e.image_symm_image D
  rw [← isConvexSet_mapIsometryEquiv_image_iff e, hD]

/-- Closed $\sigma$-convex hulls commute with isometric equivalences. -/
theorem closedConvexHull_mapIsometryEquiv_image (σ : GeodesicBicombing X) (e : X ≃ᵢ Y)
    (A : Set X) :
    (σ.mapIsometryEquiv e).closedConvexHull (e '' A) = e '' σ.closedConvexHull A := by
  apply Subset.antisymm
  · refine closedConvexHull_min (image_mono (σ.subset_closedConvexHull A))
      (e.toHomeomorph.isClosed_image.2 (σ.isClosed_closedConvexHull A)) ?_
    exact (isConvexSet_mapIsometryEquiv_image_iff e).2 (σ.isConvexSet_closedConvexHull A)
  · rintro _ ⟨x, hx, rfl⟩
    set D : Set Y := (σ.mapIsometryEquiv e).closedConvexHull (e '' A)
    have hsub : A ⊆ e.symm '' D := by
      intro a ha
      refine ⟨e a, (σ.mapIsometryEquiv e).subset_closedConvexHull (e '' A) (mem_image_of_mem e ha),
        e.symm_apply_apply a⟩
    have hclosed : IsClosed (e.symm '' D) :=
      e.symm.toHomeomorph.isClosed_image.2
        ((σ.mapIsometryEquiv e).isClosed_closedConvexHull (e '' A))
    have hconv : σ.IsConvexSet (e.symm '' D) :=
      (isConvexSet_mapIsometryEquiv_iff e).1
        ((σ.mapIsometryEquiv e).isConvexSet_closedConvexHull (e '' A))
    obtain ⟨y, hy, rfl⟩ := closedConvexHull_min hsub hclosed hconv hx
    simpa using hy

end MapIsometryEquiv

end GeodesicBicombing

section HyperspaceIsometryTransport

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Pairwise geodesic joins commute with isometric equivalences. -/
theorem bicombingJoin_mapIsometryEquiv_image (σ : GeodesicBicombing X) (e : X ≃ᵢ Y)
    (A B : Set X) (t : unitInterval) :
    bicombingJoin (σ.mapIsometryEquiv e) (e '' A) (e '' B) t = e '' bicombingJoin σ A B t := by
  ext y
  simp only [mem_bicombingJoin_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [GeodesicBicombing.mapIsometryEquiv_apply_coe]
    exact ⟨σ a b t, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩,
      GeodesicBicombing.mapIsometryEquiv_apply_coe σ e a b t⟩

private def mapConvexClosedBoundedsAux {σ : GeodesicBicombing X} {τ : GeodesicBicombing Y}
    (e : X ≃ᵢ Y) (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (A : ConvexClosedBoundeds σ) : ConvexClosedBoundeds τ :=
  ⟨⟨e '' (A : Set X),
      ⟨A.nonempty.image e, e.toHomeomorph.isClosed_image.2 A.isClosed,
        e.isometry.lipschitzWith.isBounded_image A.isBounded⟩⟩,
    GeodesicBicombing.isConvexSet_iff.2 <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t
      rw [← he x y t]
      exact mem_image_of_mem e (GeodesicBicombing.isConvexSet_iff.1 A.isConvexSet hx hy t)⟩

/-- Induced isometric equivalence $CB(X) \simeq_i CB(Y)$ between convex-closed-bounded hyperspaces
along any isometric equivalence $e : X \simeq_i Y$ intertwining $\sigma$ and $\tau$. -/
def ConvexClosedBoundeds.equivOfIsometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t) :
    ConvexClosedBoundeds σ ≃ᵢ ConvexClosedBoundeds τ where
  toFun := mapConvexClosedBoundedsAux e he
  invFun := mapConvexClosedBoundedsAux e.symm fun x y t ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply]
  left_inv A := ConvexClosedBoundeds.ext (e.symm_image_image (A : Set X))
  right_inv B := ConvexClosedBoundeds.ext (e.image_symm_image (B : Set Y))
  isometry_toFun A B := by
    change Metric.hausdorffEDist (e '' (A : Set X)) (e '' (B : Set X)) =
      Metric.hausdorffEDist (A : Set X) (B : Set X)
    exact Metric.hausdorffEDist_image e.isometry

@[simp, grind =]
theorem ConvexClosedBoundeds.coe_equivOfIsometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (A : ConvexClosedBoundeds σ) :
    ((ConvexClosedBoundeds.equivOfIsometrySemiconj e he A : ConvexClosedBoundeds τ) : Set Y) =
      e '' (A : Set X) := by rfl

@[simp, grind =]
theorem ConvexClosedBoundeds.coe_equivOfIsometrySemiconj_symm {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (B : ConvexClosedBoundeds τ) :
    (((ConvexClosedBoundeds.equivOfIsometrySemiconj e he).symm B : ConvexClosedBoundeds σ) :
        Set X) =
      e.symm '' (B : Set Y) := by rfl

/-- Induced isometric equivalence $CB(X) \simeq_i CB(Y)$ for
`GeodesicBicombing.mapIsometryEquiv`. -/
def ConvexClosedBoundeds.mapIsometryEquiv (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) :
    ConvexClosedBoundeds σ ≃ᵢ ConvexClosedBoundeds (σ.mapIsometryEquiv e) :=
  ConvexClosedBoundeds.equivOfIsometrySemiconj e fun x y t ↦
    (σ.mapIsometryEquiv_apply_coe e x y t).symm

theorem ConvexClosedBoundeds.mapIsometryEquiv_def (σ : GeodesicBicombing X) (e : X ≃ᵢ Y) :
    ConvexClosedBoundeds.mapIsometryEquiv σ e =
      ConvexClosedBoundeds.equivOfIsometrySemiconj e
        (fun x y t ↦ (σ.mapIsometryEquiv_apply_coe e x y t).symm) := by rfl

@[simp, grind =]
theorem ConvexClosedBoundeds.coe_mapIsometryEquiv (σ : GeodesicBicombing X) (e : X ≃ᵢ Y)
    (A : ConvexClosedBoundeds σ) :
    ((ConvexClosedBoundeds.mapIsometryEquiv σ e A :
        ConvexClosedBoundeds (σ.mapIsometryEquiv e)) : Set Y) =
      e '' (A : Set X) := by rfl

@[simp, grind =]
theorem ConvexClosedBoundeds.coe_mapIsometryEquiv_symm (σ : GeodesicBicombing X) (e : X ≃ᵢ Y)
    (B : ConvexClosedBoundeds (σ.mapIsometryEquiv e)) :
    (((ConvexClosedBoundeds.mapIsometryEquiv σ e).symm B : ConvexClosedBoundeds σ) : Set X) =
      e.symm '' (B : Set Y) := by rfl

/-- `ConvexClosedBoundeds.mapIsometryEquiv` intertwines `hyperspaceBicombing` pointwise. -/
theorem hyperspaceBicombing_mapIsometryEquiv_apply {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing) (e : X ≃ᵢ Y)
    (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    hyperspaceBicombing (hcons.mapIsometryEquiv e) (hconv.mapIsometryEquiv e)
        (ConvexClosedBoundeds.mapIsometryEquiv σ e A)
        (ConvexClosedBoundeds.mapIsometryEquiv σ e B) t =
      ConvexClosedBoundeds.mapIsometryEquiv σ e (hyperspaceBicombing hcons hconv A B t) := by
  apply ConvexClosedBoundeds.ext
  rw [coe_hyperspaceBicombing, ConvexClosedBoundeds.coe_mapIsometryEquiv,
    ConvexClosedBoundeds.coe_mapIsometryEquiv, ConvexClosedBoundeds.coe_mapIsometryEquiv,
    coe_hyperspaceBicombing, bicombingJoin_mapIsometryEquiv_image,
    GeodesicBicombing.closedConvexHull_mapIsometryEquiv_image]

/-- `hyperspaceBicombing` commutes with `GeodesicBicombing.mapIsometryEquiv` along
`ConvexClosedBoundeds.mapIsometryEquiv`. -/
theorem hyperspaceBicombing_mapIsometryEquiv {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing) (e : X ≃ᵢ Y) :
    hyperspaceBicombing (hcons.mapIsometryEquiv e) (hconv.mapIsometryEquiv e) =
      (hyperspaceBicombing hcons hconv).mapIsometryEquiv
        (ConvexClosedBoundeds.mapIsometryEquiv σ e) := by
  refine (GeodesicBicombing.eq_mapIsometryEquiv_of_semiconj
    (ConvexClosedBoundeds.mapIsometryEquiv σ e) fun A B t ↦ ?_)
  exact (hyperspaceBicombing_mapIsometryEquiv_apply hcons hconv e A B t).symm

/-- Semi-conjugate intertwining of `hyperspaceBicombing` along an isometric equivalence
$e : X \simeq_i Y$ intertwining $\sigma$ and $\tau$. -/
theorem hyperspaceBicombing_equivOfIsometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (hconsσ : σ.IsConsistent) (hconvσ : σ.IsConvexBicombing)
    (hconsτ : τ.IsConsistent) (hconvτ : τ.IsConvexBicombing) (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t) :
    hyperspaceBicombing hconsτ hconvτ =
      (hyperspaceBicombing hconsσ hconvσ).mapIsometryEquiv
        (ConvexClosedBoundeds.equivOfIsometrySemiconj e he) := by
  have hτ : τ = σ.mapIsometryEquiv e := GeodesicBicombing.eq_mapIsometryEquiv_of_semiconj e he
  subst hτ
  exact hyperspaceBicombing_mapIsometryEquiv hconsσ hconvσ e

/-- Consistency of `hyperspaceBicombing` transfers across any bicombing-intertwining isometric
equivalence. -/
theorem isConsistent_hyperspaceBicombing_of_isometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (hconsσ : σ.IsConsistent) (hconvσ : σ.IsConvexBicombing)
    (hconsτ : τ.IsConsistent) (hconvτ : τ.IsConvexBicombing) (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (hH : (hyperspaceBicombing hconsσ hconvσ).IsConsistent) :
    (hyperspaceBicombing hconsτ hconvτ).IsConsistent := by
  rw [hyperspaceBicombing_equivOfIsometrySemiconj hconsσ hconvσ hconsτ hconvτ e he]
  exact hH.mapIsometryEquiv _

/-- Convexity of `hyperspaceBicombing` transfers across any bicombing-intertwining isometric
equivalence. -/
theorem isConvexBicombing_hyperspaceBicombing_of_isometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (hconsσ : σ.IsConsistent) (hconvσ : σ.IsConvexBicombing)
    (hconsτ : τ.IsConsistent) (hconvτ : τ.IsConvexBicombing) (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (hH : (hyperspaceBicombing hconsσ hconvσ).IsConvexBicombing) :
    (hyperspaceBicombing hconsτ hconvτ).IsConvexBicombing := by
  rw [hyperspaceBicombing_equivOfIsometrySemiconj hconsσ hconvσ hconsτ hconvτ e he]
  exact hH.mapIsometryEquiv _

/-- Reversibility of `hyperspaceBicombing` transfers across any bicombing-intertwining isometric
equivalence. -/
theorem isReversible_hyperspaceBicombing_of_isometrySemiconj {σ : GeodesicBicombing X}
    {τ : GeodesicBicombing Y} (hconsσ : σ.IsConsistent) (hconvσ : σ.IsConvexBicombing)
    (hconsτ : τ.IsConsistent) (hconvτ : τ.IsConvexBicombing) (e : X ≃ᵢ Y)
    (he : ∀ (x y : X) (t : unitInterval), e (σ x y t) = τ (e x) (e y) t)
    (hH : (hyperspaceBicombing hconsσ hconvσ).IsReversible) :
    (hyperspaceBicombing hconsτ hconvτ).IsReversible := by
  rw [hyperspaceBicombing_equivOfIsometrySemiconj hconsσ hconvσ hconsτ hconvτ e he]
  exact hH.mapIsometryEquiv _

end HyperspaceIsometryTransport

/-! ### Convex Subsets of Real and Complex Normed Spaces -/

section RealNormedConvexSubset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- For subsets $A, B \subseteq S$ of a convex set $S \subseteq E$, the ambient image of
`bicombingJoin (convexSubsetBicombing hS) A B t` in $E$ is the Minkowski convex combination
$(1 - t)A + tB$. -/
theorem image_val_bicombingJoin_convexSubsetBicombing (hS : Convex ℝ S) (A B : Set S)
    (t : unitInterval) :
    (Subtype.val : S → E) '' bicombingJoin (convexSubsetBicombing hS) A B t =
      (1 - (t : ℝ)) • ((Subtype.val : S → E) '' A) +
        (t : ℝ) • ((Subtype.val : S → E) '' B) := by
  ext w
  simp only [mem_image, mem_bicombingJoin_iff, Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [coe_convexSubsetBicombing_apply]
    exact ⟨(1 - (t : ℝ)) • (a : E), ⟨(a : E), ⟨a, ha, rfl⟩, rfl⟩,
      (t : ℝ) • (b : E), ⟨(b : E), ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    exact ⟨convexSubsetBicombing hS a b t, ⟨a, ha, b, hb, rfl⟩,
      coe_convexSubsetBicombing_apply hS a b t⟩

/-- For $\sigma$-convex subsets $A, B \subseteq S$ of a convex set $S \subseteq E$, the pairwise
geodesic join `bicombingJoin (convexSubsetBicombing hS) A B t` is $\sigma$-convex. -/
theorem isConvexSet_bicombingJoin_convexSubsetBicombing_of_isConvexSet (hS : Convex ℝ S)
    {A B : Set S} (hA : (convexSubsetBicombing hS).IsConvexSet A)
    (hB : (convexSubsetBicombing hS).IsConvexSet B) (t : unitInterval) :
    (convexSubsetBicombing hS).IsConvexSet
      (bicombingJoin (convexSubsetBicombing hS) A B t) := by
  rw [isConvexSet_convexSubsetBicombing_iff, image_val_bicombingJoin_convexSubsetBicombing]
  exact (((isConvexSet_convexSubsetBicombing_iff hS).1 hA).smul (1 - (t : ℝ))).add
    (((isConvexSet_convexSubsetBicombing_iff hS).1 hB).smul (t : ℝ))

/-- For $A, B \in CB(S)$ on a convex subset $S \subseteq E$, the pairwise geodesic join
`bicombingJoin (convexSubsetBicombing hS) A B t` is `(convexSubsetBicombing hS)`-convex. -/
theorem isConvexSet_bicombingJoin_convexSubsetBicombing (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (convexSubsetBicombing hS)) (t : unitInterval) :
    (convexSubsetBicombing hS).IsConvexSet
      (bicombingJoin (convexSubsetBicombing hS) (A : Set S) (B : Set S) t) :=
  isConvexSet_bicombingJoin_convexSubsetBicombing_of_isConvexSet hS A.isConvexSet B.isConvexSet t

/-- On a convex subset $S \subseteq E$, `hyperspaceBicombing` simplifies to the subspace closure
of the pairwise linear join. -/
theorem coe_hyperspaceBicombing_convexSubset (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (convexSubsetBicombing hS)) (t : unitInterval) :
    ((hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
        (isConvexBicombing_convexSubsetBicombing hS) A B t :
        ConvexClosedBoundeds (convexSubsetBicombing hS)) : Set S) =
      closure (bicombingJoin (convexSubsetBicombing hS) (A : Set S) (B : Set S) t) := by
  rw [coe_hyperspaceBicombing,
    (isConical_convexSubsetBicombing hS).closedConvexHull_eq_closure
      (isConvexSet_bicombingJoin_convexSubsetBicombing hS A B t)]

private lemma image_val_closure_subtype {M : Type*} [MetricSpace M] {T : Set M} (U : Set T) :
    (Subtype.val : T → M) '' closure U = T ∩ closure ((Subtype.val : T → M) '' U) := by
  ext x
  simp only [mem_image, mem_inter_iff, Metric.mem_closure_iff, Subtype.exists, Subtype.dist_eq]
  constructor
  · rintro ⟨y, hyT, hcl, rfl⟩
    refine ⟨hyT, fun ε hε ↦ ?_⟩
    obtain ⟨z, hzT, hzU, hdist⟩ := hcl ε hε
    exact ⟨z, ⟨z, hzT, hzU, rfl⟩, hdist⟩
  · rintro ⟨hxT, hcl⟩
    refine ⟨x, hxT, fun ε hε ↦ ?_, rfl⟩
    obtain ⟨_, ⟨z, hzT, hzU, rfl⟩, hdist⟩ := hcl ε hε
    exact ⟨z, hzT, hzU, hdist⟩

/-- Ambient-space representation of `hyperspaceBicombing` on a convex subset $S \subseteq E$: its
image in $E$ is $S \cap \overline{(1 - t)A + tB}$. -/
theorem image_val_hyperspaceBicombing_convexSubset (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (convexSubsetBicombing hS)) (t : unitInterval) :
    (Subtype.val : S → E) ''
        ((hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
            (isConvexBicombing_convexSubsetBicombing hS) A B t :
            ConvexClosedBoundeds (convexSubsetBicombing hS)) : Set S) =
      S ∩ closure
        ((1 - (t : ℝ)) • ((Subtype.val : S → E) '' (A : Set S)) +
          (t : ℝ) • ((Subtype.val : S → E) '' (B : Set S))) := by
  rw [coe_hyperspaceBicombing_convexSubset, image_val_closure_subtype,
    image_val_bicombingJoin_convexSubsetBicombing]

/-- When $S \subseteq E$ is also closed in $E$, the ambient image of `hyperspaceBicombing` equals
$\overline{(1 - t)A + tB}$ directly. -/
theorem image_val_hyperspaceBicombing_convexSubset_of_isClosed (hS : Convex ℝ S)
    (hS_closed : IsClosed S) (A B : ConvexClosedBoundeds (convexSubsetBicombing hS))
    (t : unitInterval) :
    (Subtype.val : S → E) ''
        ((hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
            (isConvexBicombing_convexSubsetBicombing hS) A B t :
            ConvexClosedBoundeds (convexSubsetBicombing hS)) : Set S) =
      closure
        ((1 - (t : ℝ)) • ((Subtype.val : S → E) '' (A : Set S)) +
          (t : ℝ) • ((Subtype.val : S → E) '' (B : Set S))) := by
  rw [image_val_hyperspaceBicombing_convexSubset, inter_eq_right]
  refine closure_minimal ?_ hS_closed
  rw [← image_val_bicombingJoin_convexSubsetBicombing hS (A : Set S) (B : Set S) t]
  rintro _ ⟨z, _, rfl⟩
  exact z.2

private lemma convex_recombine_coord (hS : Convex ℝ S)
    {C : ConvexClosedBoundeds (convexSubsetBicombing hS)} {c₁ c₂ : S}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) {α₁ α₂ w : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = w) :
    ∃ c₃ ∈ C, w • (c₃ : E) = α₁ • (c₁ : E) + α₂ • (c₂ : E) := by
  have hw : 0 ≤ w := by linarith
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · have hα₁0 : α₁ = 0 := by linarith
    have hα₂0 : α₂ = 0 := by linarith
    exact ⟨c₁, hc₁, by simp [hα₁0, hα₂0]⟩
  · let θ : unitInterval := ⟨α₂ / w, div_nonneg hα₂ hw_pos.le,
      (div_le_one hw_pos).2 (by linarith)⟩
    refine ⟨convexSubsetBicombing hS c₁ c₂ θ,
      GeodesicBicombing.isConvexSet_iff.1 C.isConvexSet hc₁ hc₂ θ, ?_⟩
    have h1θ : w * (1 - (θ : ℝ)) = α₁ := by
      change w * (1 - α₂ / w) = α₁
      field_simp [hw_pos.ne']
      linarith
    have hθ : w * (θ : ℝ) = α₂ := mul_div_cancel₀ α₂ hw_pos.ne'
    rw [coe_convexSubsetBicombing_apply, smul_add, smul_smul, smul_smul, h1θ, hθ]

/-- On any convex subset $S$ of a real normed space $E$, `hyperspaceBicombing` on $CB(S)$ is
reversible. -/
theorem isReversible_hyperspaceBicombing_convexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
      (isConvexBicombing_convexSubsetBicombing hS)).IsReversible :=
  isReversible_hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
    (isConvexBicombing_convexSubsetBicombing hS) (isReversible_convexSubsetBicombing hS)

/-- On any convex subset $S$ of a real normed space $E$, `hyperspaceBicombing` on $CB(S)$ is
consistent. -/
theorem isConsistent_hyperspaceBicombing_convexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
      (isConvexBicombing_convexSubsetBicombing hS)).IsConsistent := by
  rw [GeodesicBicombing.isConsistent_iff]
  intro A B r s t _
  apply ConvexClosedBoundeds.ext
  let σS := convexSubsetBicombing hS
  let W : unitInterval → Set S := fun p ↦ bicombingJoin σS (A : Set S) (B : Set S) p
  let u := unitComb r s t
  let f : S × S → S := fun p ↦ σS p.1 p.2 t
  have hf : Continuous f :=
    (isConical_convexSubsetBicombing hS).continuous_uncurry.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hjoin_eq : ∀ U V : Set S, bicombingJoin σS U V t = f '' (U ×ˢ V) := fun U V ↦ by
    ext z
    simp only [mem_bicombingJoin_iff, mem_image, Prod.exists, mem_prod, f]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩,
      fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
  rw [coe_hyperspaceBicombing_convexSubset, coe_hyperspaceBicombing_convexSubset,
    coe_hyperspaceBicombing_convexSubset, coe_hyperspaceBicombing_convexSubset, hjoin_eq]
  change closure (f '' (closure (W r) ×ˢ closure (W s))) = closure (W u)
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rw [← closure_prod_eq]
    refine (image_closure_subset_closure_image hf).trans (closure_mono ?_)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_bicombingJoin_iff.1 hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_bicombingJoin_iff.1 hy
    obtain ⟨a₃, ha₃, ha₃_eq⟩ := convex_recombine_coord hS ha₁ ha₂
      (mul_nonneg (unitInterval.one_sub_nonneg t) (unitInterval.one_sub_nonneg r))
      (mul_nonneg t.2.1 (unitInterval.one_sub_nonneg s))
      (by simp [u, coe_unitComb]; ring :
        (1 - (t : ℝ)) * (1 - (r : ℝ)) + (t : ℝ) * (1 - (s : ℝ)) = 1 - (u : ℝ))
    obtain ⟨b₃, hb₃, hb₃_eq⟩ := convex_recombine_coord hS hb₁ hb₂
      (mul_nonneg (unitInterval.one_sub_nonneg t) r.2.1)
      (mul_nonneg t.2.1 s.2.1)
      (coe_unitComb r s t).symm
    have hpt : f (σS a₁ b₁ r, σS a₂ b₂ s) = σS a₃ b₃ u := by
      apply Subtype.ext
      simp only [f, σS, coe_convexSubsetBicombing_apply]
      rw [ha₃_eq, hb₃_eq]
      module
    rw [hpt]
    exact apply_mem_bicombingJoin ha₃ hb₃ u
  · refine closure_mono ?_
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_bicombingJoin_iff.1 hz
    refine ⟨(σS a b r, σS a b s),
      ⟨subset_closure (apply_mem_bicombingJoin ha hb r),
        subset_closure (apply_mem_bicombingJoin ha hb s)⟩, ?_⟩
    exact (isConsistent_convexSubsetBicombing hS).apply_of_isReversible
      (isReversible_convexSubsetBicombing hS) a b r s t

/-- On any convex subset $S$ of a real normed space $E$, `hyperspaceBicombing` on $CB(S)$ is a
convex geodesic bicombing. -/
theorem isConvexBicombing_hyperspaceBicombing_convexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
      (isConvexBicombing_convexSubsetBicombing hS)).IsConvexBicombing :=
  (isConical_hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
    (isConvexBicombing_convexSubsetBicombing hS)).isConvexBicombing_of_isConsistent
      (isConsistent_hyperspaceBicombing_convexSubset hS)

/-- Combined statement for convex subsets of real normed spaces: `hyperspaceBicombing` on $CB(S)$
is reversible, consistent, and convex. -/
theorem isReversible_isConsistent_isConvexBicombing_convexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
        (isConvexBicombing_convexSubsetBicombing hS)).IsReversible ∧
      (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
        (isConvexBicombing_convexSubsetBicombing hS)).IsConsistent ∧
      (hyperspaceBicombing (isConsistent_convexSubsetBicombing hS)
        (isConvexBicombing_convexSubsetBicombing hS)).IsConvexBicombing :=
  ⟨isReversible_hyperspaceBicombing_convexSubset hS,
    isConsistent_hyperspaceBicombing_convexSubset hS,
    isConvexBicombing_hyperspaceBicombing_convexSubset hS⟩

end RealNormedConvexSubset

section ComplexNormedConvexSubset

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S : Set F}

/-- The canonical linear geodesic bicombing $\sigma(x, y, t) = (1 - t)x + ty$ on a convex subset
$S$ of a complex normed space $F$ (via restriction of scalars `NormedSpace.complexToReal`). -/
def complexConvexSubsetBicombing (hS : Convex ℝ S) : GeodesicBicombing S :=
  convexSubsetBicombing hS

theorem complexConvexSubsetBicombing_def (hS : Convex ℝ S) :
    complexConvexSubsetBicombing hS = convexSubsetBicombing hS := by rfl

@[simp, norm_cast, grind =]
theorem coe_complexConvexSubsetBicombing_apply (hS : Convex ℝ S) (x y : S) (t : unitInterval) :
    ((complexConvexSubsetBicombing hS x y t : S) : F) =
      (1 - (t : ℝ)) • (x : F) + (t : ℝ) • (y : F) :=
  coe_convexSubsetBicombing_apply hS x y t

theorem isReversible_complexConvexSubsetBicombing (hS : Convex ℝ S) :
    (complexConvexSubsetBicombing hS).IsReversible :=
  isReversible_convexSubsetBicombing hS

theorem isConsistent_complexConvexSubsetBicombing (hS : Convex ℝ S) :
    (complexConvexSubsetBicombing hS).IsConsistent :=
  isConsistent_convexSubsetBicombing hS

theorem isConical_complexConvexSubsetBicombing (hS : Convex ℝ S) :
    (complexConvexSubsetBicombing hS).IsConical :=
  isConical_convexSubsetBicombing hS

theorem isConvexBicombing_complexConvexSubsetBicombing (hS : Convex ℝ S) :
    (complexConvexSubsetBicombing hS).IsConvexBicombing :=
  isConvexBicombing_convexSubsetBicombing hS

theorem isConvexSet_bicombingJoin_complexConvexSubsetBicombing (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (complexConvexSubsetBicombing hS)) (t : unitInterval) :
    (complexConvexSubsetBicombing hS).IsConvexSet
      (bicombingJoin (complexConvexSubsetBicombing hS) (A : Set S) (B : Set S) t) :=
  isConvexSet_bicombingJoin_convexSubsetBicombing hS A B t

theorem coe_hyperspaceBicombing_complexConvexSubset (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (complexConvexSubsetBicombing hS)) (t : unitInterval) :
    ((hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
        (isConvexBicombing_complexConvexSubsetBicombing hS) A B t :
        ConvexClosedBoundeds (complexConvexSubsetBicombing hS)) : Set S) =
      closure (bicombingJoin (complexConvexSubsetBicombing hS) (A : Set S) (B : Set S) t) :=
  coe_hyperspaceBicombing_convexSubset hS A B t

theorem image_val_hyperspaceBicombing_complexConvexSubset (hS : Convex ℝ S)
    (A B : ConvexClosedBoundeds (complexConvexSubsetBicombing hS)) (t : unitInterval) :
    (Subtype.val : S → F) ''
        ((hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
            (isConvexBicombing_complexConvexSubsetBicombing hS) A B t :
            ConvexClosedBoundeds (complexConvexSubsetBicombing hS)) : Set S) =
      S ∩ closure
        ((1 - (t : ℝ)) • ((Subtype.val : S → F) '' (A : Set S)) +
          (t : ℝ) • ((Subtype.val : S → F) '' (B : Set S))) :=
  image_val_hyperspaceBicombing_convexSubset hS A B t

theorem isReversible_hyperspaceBicombing_complexConvexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
      (isConvexBicombing_complexConvexSubsetBicombing hS)).IsReversible :=
  isReversible_hyperspaceBicombing_convexSubset hS

theorem isConsistent_hyperspaceBicombing_complexConvexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
      (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConsistent :=
  isConsistent_hyperspaceBicombing_convexSubset hS

theorem isConvexBicombing_hyperspaceBicombing_complexConvexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
      (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConvexBicombing :=
  isConvexBicombing_hyperspaceBicombing_convexSubset hS

/-- On any convex subset $S$ of a complex normed space $F$, the hyperspace bicombing on $CB(S)$ is
reversible, consistent, and convex. -/
theorem isReversible_isConsistent_isConvexBicombing_complexConvexSubset (hS : Convex ℝ S) :
    (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
        (isConvexBicombing_complexConvexSubsetBicombing hS)).IsReversible ∧
      (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
        (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConsistent ∧
      (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
        (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConvexBicombing :=
  isReversible_isConsistent_isConvexBicombing_convexSubset hS

end ComplexNormedConvexSubset

/-! ### Geodesic Non-Uniqueness in $CK(\mathbb{R})$, $CB(\mathbb{R})$, and $\mathbb{R}^{n+1}$ -/

section NonUniqueGeodesicsReal

/-- Compact interval $[a, b] \subseteq \mathbb{R}$ packaged as an element of $CK(\mathbb{R})$. -/
def ckInterval (a b : ℝ) (hab : a ≤ b) : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ⟨⟨⟨Set.Icc a b, isCompact_Icc⟩, Set.nonempty_Icc.2 hab⟩,
    isConvexSet_normedBicombing_iff.2 (convex_Icc a b)⟩

theorem ckInterval_def (a b : ℝ) (hab : a ≤ b) :
    ckInterval a b hab =
      ⟨⟨⟨Set.Icc a b, isCompact_Icc⟩, Set.nonempty_Icc.2 hab⟩,
        isConvexSet_normedBicombing_iff.2 (convex_Icc a b)⟩ := by rfl

@[simp, grind =]
theorem coe_ckInterval (a b : ℝ) (hab : a ≤ b) :
    ((ckInterval a b hab : ConvexNonemptyCompacts (normedBicombing ℝ)) : Set ℝ) =
      Set.Icc a b := by rfl

@[simp, grind =]
theorem mem_ckInterval {a b x : ℝ} (hab : a ≤ b) :
    x ∈ ckInterval a b hab ↔ a ≤ x ∧ x ≤ b := Iff.rfl

private lemma infDist_Icc_le_max {a₁ b₁ a₂ b₂ : ℝ} (hab₂ : a₂ ≤ b₂) {x : ℝ}
    (hx : x ∈ Set.Icc a₁ b₁) :
    Metric.infDist x (Set.Icc a₂ b₂) ≤ max |a₁ - a₂| |b₁ - b₂| := by
  let y : ℝ := min b₂ (max a₂ x)
  have hy : y ∈ Set.Icc a₂ b₂ := ⟨le_min hab₂ (le_max_left _ _), min_le_left _ _⟩
  refine (Metric.infDist_le_dist_of_mem hy).trans ?_
  rw [Real.dist_eq]
  rcases le_or_gt x a₂ with hxa | hax
  · have hy_eq : y = a₂ := by simp [y, max_eq_left hxa, min_eq_right hab₂]
    rw [hy_eq, abs_of_nonpos (sub_nonpos.2 hxa)]
    exact (by linarith [hx.1, le_abs_self (a₂ - a₁), abs_sub_comm a₁ a₂] :
      -(x - a₂) ≤ |a₁ - a₂|).trans (le_max_left _ _)
  · rcases le_or_gt x b₂ with hxb | hbx
    · have hy_eq : y = x := by simp [y, max_eq_right hax.le, min_eq_right hxb]
      rw [hy_eq, sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · have hy_eq : y = b₂ := by simp [y, max_eq_right hax.le, min_eq_left hbx.le]
      rw [hy_eq, abs_of_nonneg (sub_nonneg.2 hbx.le)]
      exact (by linarith [hx.2, le_abs_self (b₁ - b₂)] :
        x - b₂ ≤ |b₁ - b₂|).trans (le_max_right _ _)

private lemma abs_left_endpoint_le_dist {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    |a₁ - a₂| ≤ dist (ckInterval a₁ b₁ hab₁) (ckInterval a₂ b₂ hab₂) := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ b₁ a₂ b₂
  · rw [abs_sub_comm, dist_comm]
    exact this hab₂ hab₁ (le_of_not_ge hle)
  have hfin := (ckInterval a₁ b₁ hab₁).hausdorffEDist_ne_top (ckInterval a₂ b₂ hab₂)
  rw [coe_ckInterval, coe_ckInterval] at hfin
  rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub, ConvexNonemptyCompacts.dist_eq,
    coe_ckInterval, coe_ckInterval]
  have hmem : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, hab₁⟩
  have hinf : a₂ - a₁ ≤ Metric.infDist a₁ (Set.Icc a₂ b₂) :=
    (Metric.le_infDist (Set.nonempty_Icc.2 hab₂)).2 fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle.trans hy.1))]
      linarith [hy.1]
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hmem hfin)

private lemma abs_right_endpoint_le_dist {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    |b₁ - b₂| ≤ dist (ckInterval a₁ b₁ hab₁) (ckInterval a₂ b₂ hab₂) := by
  wlog hle : b₂ ≤ b₁ generalizing a₁ b₁ a₂ b₂
  · rw [abs_sub_comm, dist_comm]
    exact this hab₂ hab₁ (le_of_not_ge hle)
  have hfin := (ckInterval a₁ b₁ hab₁).hausdorffEDist_ne_top (ckInterval a₂ b₂ hab₂)
  rw [coe_ckInterval, coe_ckInterval] at hfin
  rw [abs_of_nonneg (sub_nonneg.2 hle), ConvexNonemptyCompacts.dist_eq,
    coe_ckInterval, coe_ckInterval]
  have hmem : b₁ ∈ Set.Icc a₁ b₁ := ⟨hab₁, le_rfl⟩
  have hinf : b₁ - b₂ ≤ Metric.infDist b₁ (Set.Icc a₂ b₂) :=
    (Metric.le_infDist (Set.nonempty_Icc.2 hab₂)).2 fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hy.2.trans hle))]
      linarith [hy.2]
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hmem hfin)

/-- Exact Hausdorff distance formula between compact intervals in $CK(\mathbb{R})$:
$d_H([a_1, b_1], [a_2, b_2]) = \max(|a_1 - a_2|, |b_1 - b_2|)$. -/
theorem dist_ckInterval {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    dist (ckInterval a₁ b₁ hab₁) (ckInterval a₂ b₂ hab₂) = max |a₁ - a₂| |b₁ - b₂| := by
  refine le_antisymm ?_
    (max_le (abs_left_endpoint_le_dist hab₁ hab₂) (abs_right_endpoint_le_dist hab₁ hab₂))
  rw [ConvexNonemptyCompacts.dist_eq, coe_ckInterval, coe_ckInterval]
  refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left (abs_nonneg _))
    (fun x hx ↦ infDist_Icc_le_max hab₂ hx) (fun y hy ↦ ?_)
  simpa [abs_sub_comm] using infDist_Icc_le_max hab₁ hy

/-- Compact interval $A = [-1, 1] \in CK(\mathbb{R})$. -/
def ckIntervalA : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (-1) 1 (by norm_num)

/-- Compact interval $B = [-2, 3] \in CK(\mathbb{R})$. -/
def ckIntervalB : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (-2) 3 (by norm_num)

/-- Compact interval $U = [-1, 2] \in CK(\mathbb{R})$. -/
def ckIntervalU : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (-1) 2 (by norm_num)

/-- Compact interval $V = [-2, 2] \in CK(\mathbb{R})$. -/
def ckIntervalV : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (-2) 2 (by norm_num)

@[simp, grind =] theorem coe_ckIntervalA :
    ((ckIntervalA : ConvexNonemptyCompacts (normedBicombing ℝ)) : Set ℝ) = Set.Icc (-1) 1 := by rfl

@[simp, grind =] theorem coe_ckIntervalB :
    ((ckIntervalB : ConvexNonemptyCompacts (normedBicombing ℝ)) : Set ℝ) = Set.Icc (-2) 3 := by rfl

@[simp, grind =] theorem coe_ckIntervalU :
    ((ckIntervalU : ConvexNonemptyCompacts (normedBicombing ℝ)) : Set ℝ) = Set.Icc (-1) 2 := by rfl

@[simp, grind =] theorem coe_ckIntervalV :
    ((ckIntervalV : ConvexNonemptyCompacts (normedBicombing ℝ)) : Set ℝ) = Set.Icc (-2) 2 := by rfl

@[simp] theorem dist_ckIntervalA_ckIntervalB : dist ckIntervalA ckIntervalB = 2 := by
  rw [ckIntervalA, ckIntervalB, dist_ckInterval]; norm_num

@[simp] theorem dist_ckIntervalA_ckIntervalU : dist ckIntervalA ckIntervalU = 1 := by
  rw [ckIntervalA, ckIntervalU, dist_ckInterval]; norm_num

@[simp] theorem dist_ckIntervalA_ckIntervalV : dist ckIntervalA ckIntervalV = 1 := by
  rw [ckIntervalA, ckIntervalV, dist_ckInterval]; norm_num

@[simp] theorem dist_ckIntervalB_ckIntervalU : dist ckIntervalB ckIntervalU = 1 := by
  rw [ckIntervalB, ckIntervalU, dist_ckInterval]; norm_num

@[simp] theorem dist_ckIntervalB_ckIntervalV : dist ckIntervalB ckIntervalV = 1 := by
  rw [ckIntervalB, ckIntervalV, dist_ckInterval]; norm_num

/-- The two metric midpoints $U = [-1, 2]$ and $V = [-2, 2]$ between $A$ and $B$ are distinct. -/
theorem ckIntervalU_ne_ckIntervalV : ckIntervalU ≠ ckIntervalV := by
  intro hEq
  have hmem : (-2 : ℝ) ∈ (ckIntervalV : Set ℝ) := by simp
  rw [← hEq, coe_ckIntervalU, mem_Icc] at hmem
  linarith

theorem ckIntervalU_mem_midpointSet :
    ckIntervalU ∈ Metric.midpointSet ckIntervalA ckIntervalB := by
  rw [Metric.mem_midpointSet_iff_dist, dist_comm ckIntervalU ckIntervalB,
    dist_ckIntervalA_ckIntervalU, dist_ckIntervalB_ckIntervalU, dist_ckIntervalA_ckIntervalB]
  norm_num

theorem ckIntervalV_mem_midpointSet :
    ckIntervalV ∈ Metric.midpointSet ckIntervalA ckIntervalB := by
  rw [Metric.mem_midpointSet_iff_dist, dist_comm ckIntervalV ckIntervalB,
    dist_ckIntervalA_ckIntervalV, dist_ckIntervalB_ckIntervalV, dist_ckIntervalA_ckIntervalB]
  norm_num

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)
private lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left 0 _

private lemma clamp01_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  rw [clamp01, min_eq_right ht.2, max_eq_right ht.1]

/-- First linearly reparametrized geodesic $t \mapsto [\min(-1, -2t),\, 1 + 2t]$ from $A = [-1, 1]$
to $B = [-2, 3]$ in $CK(\mathbb{R})$, passing through $U = [-1, 2]$ at $t = 1/2$. -/
def γU (t : ℝ) : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (min (-1) (-2 * clamp01 t)) (1 + 2 * clamp01 t)
    (by linarith [min_le_left (-1) (-2 * clamp01 t), clamp01_nonneg t])

/-- Second linearly reparametrized geodesic $t \mapsto [\max(-2, -1 - 2t),\, 1 + 2t]$ from
$A = [-1, 1]$ to $B = [-2, 3]$ in $CK(\mathbb{R})$, passing through $V = [-2, 2]$ at $t = 1/2$. -/
def γV (t : ℝ) : ConvexNonemptyCompacts (normedBicombing ℝ) :=
  ckInterval (max (-2) (-1 - 2 * clamp01 t)) (1 + 2 * clamp01 t)
    (by
      have hle : max (-2) (-1 - 2 * clamp01 t) ≤ -1 :=
        max_le (by norm_num) (by linarith [clamp01_nonneg t])
      linarith [clamp01_nonneg t, hle])

@[simp] theorem γU_zero : γU 0 = ckIntervalA := by
  apply ConvexNonemptyCompacts.ext
  rw [γU, coe_ckInterval, coe_ckIntervalA, clamp01_eq_of_mem ⟨le_rfl, zero_le_one⟩]; norm_num

@[simp] theorem γU_one : γU 1 = ckIntervalB := by
  apply ConvexNonemptyCompacts.ext
  rw [γU, coe_ckInterval, coe_ckIntervalB, clamp01_eq_of_mem ⟨zero_le_one, le_rfl⟩]; norm_num

/-- At $t = 1 / 2$, `γU` passes through $U = [-1, 2]$. -/
theorem γU_half : γU (1 / 2) = ckIntervalU := by
  apply ConvexNonemptyCompacts.ext
  rw [γU, coe_ckInterval, coe_ckIntervalU, clamp01_eq_of_mem ⟨by norm_num, by norm_num⟩]; norm_num

@[simp] theorem γV_zero : γV 0 = ckIntervalA := by
  apply ConvexNonemptyCompacts.ext
  rw [γV, coe_ckInterval, coe_ckIntervalA, clamp01_eq_of_mem ⟨le_rfl, zero_le_one⟩]; norm_num

@[simp] theorem γV_one : γV 1 = ckIntervalB := by
  apply ConvexNonemptyCompacts.ext
  rw [γV, coe_ckInterval, coe_ckIntervalB, clamp01_eq_of_mem ⟨zero_le_one, le_rfl⟩]; norm_num

/-- At $t = 1 / 2$, `γV` passes through $V = [-2, 2]$. -/
theorem γV_half : γV (1 / 2) = ckIntervalV := by
  apply ConvexNonemptyCompacts.ext
  rw [γV, coe_ckInterval, coe_ckIntervalV, clamp01_eq_of_mem ⟨by norm_num, by norm_num⟩]; norm_num

private lemma abs_right_linear_step (s t : ℝ) :
    |(1 + 2 * s) - (1 + 2 * t)| = |s - t| * 2 := by
  rw [(by ring : (1 + 2 * s) - (1 + 2 * t) = 2 * (s - t)), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

/-- `γU` is a linearly reparametrized minimizing geodesic segment from $A$ to $B$ in
$CK(\mathbb{R})$. -/
theorem isGeodesicSegment_γU : TauCeti.IsGeodesicSegment γU ckIntervalA ckIntervalB where
  source := γU_zero
  target := γU_one
  dist_eq s hs t ht := by
    rw [γU, γU, dist_ckInterval, clamp01_eq_of_mem hs, clamp01_eq_of_mem ht,
      dist_ckIntervalA_ckIntervalB, abs_right_linear_step]
    refine max_eq_right ?_
    have h0 : 0 ≤ |s - t| := abs_nonneg _
    have hst : s - t ≤ |s - t| := le_abs_self _
    have hts : t - s ≤ |s - t| := by simpa using neg_le_abs (s - t)
    rw [abs_le]
    rcases le_total (-1 : ℝ) (-2 * s) with hs' | hs' <;>
      rcases le_total (-1 : ℝ) (-2 * t) with ht' | ht'
    · rw [min_eq_left hs', min_eq_left ht']
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hs', min_eq_right ht']
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hs', min_eq_left ht']
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hs', min_eq_right ht']
      exact ⟨by linarith, by linarith⟩

/-- `γV` is a linearly reparametrized minimizing geodesic segment from $A$ to $B$ in
$CK(\mathbb{R})$. -/
theorem isGeodesicSegment_γV : TauCeti.IsGeodesicSegment γV ckIntervalA ckIntervalB where
  source := γV_zero
  target := γV_one
  dist_eq s hs t ht := by
    rw [γV, γV, dist_ckInterval, clamp01_eq_of_mem hs, clamp01_eq_of_mem ht,
      dist_ckIntervalA_ckIntervalB, abs_right_linear_step]
    refine max_eq_right ?_
    have h0 : 0 ≤ |s - t| := abs_nonneg _
    have hst : s - t ≤ |s - t| := le_abs_self _
    have hts : t - s ≤ |s - t| := by simpa using neg_le_abs (s - t)
    rw [abs_le]
    rcases le_total (-2 : ℝ) (-1 - 2 * s) with hs' | hs' <;>
      rcases le_total (-2 : ℝ) (-1 - 2 * t) with ht' | ht'
    · rw [max_eq_right hs', max_eq_right ht']
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right hs', max_eq_left ht']
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hs', max_eq_right ht']
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hs', max_eq_left ht']
      exact ⟨by linarith, by linarith⟩

/-- `γU` and `γV` disagree at $t = 1 / 2$. -/
theorem γU_half_ne_γV_half : γU (1 / 2) ≠ γV (1 / 2) := by
  rw [γU_half, γV_half]
  exact ckIntervalU_ne_ckIntervalV

/-- First geodesic segment in $CB(\mathbb{R})$ obtained by including `γU`. -/
def cbGeodesicU (t : ℝ) : ConvexClosedBoundeds (normedBicombing ℝ) :=
  (γU t).toConvexClosedBoundeds

/-- Second geodesic segment in $CB(\mathbb{R})$ obtained by including `γV`. -/
def cbGeodesicV (t : ℝ) : ConvexClosedBoundeds (normedBicombing ℝ) :=
  (γV t).toConvexClosedBoundeds

theorem isGeodesicSegment_cbGeodesicU :
    TauCeti.IsGeodesicSegment cbGeodesicU
      ckIntervalA.toConvexClosedBoundeds ckIntervalB.toConvexClosedBoundeds :=
  isGeodesicSegment_γU.comp_isometry ConvexNonemptyCompacts.isometry_toConvexClosedBoundeds

theorem isGeodesicSegment_cbGeodesicV :
    TauCeti.IsGeodesicSegment cbGeodesicV
      ckIntervalA.toConvexClosedBoundeds ckIntervalB.toConvexClosedBoundeds :=
  isGeodesicSegment_γV.comp_isometry ConvexNonemptyCompacts.isometry_toConvexClosedBoundeds

theorem cbGeodesicU_half_ne_cbGeodesicV_half : cbGeodesicU (1 / 2) ≠ cbGeodesicV (1 / 2) :=
  fun h ↦ γU_half_ne_γV_half (ConvexNonemptyCompacts.toConvexClosedBoundeds_injective h)

private lemma not_isBusemannSpace_of_two_geodesics {M : Type*} [MetricSpace M] {γ₁ γ₂ : ℝ → M}
    {x y : M} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) (hne : γ₁ (1 / 2) ≠ γ₂ (1 / 2)) :
    ¬ Metric.IsBusemannSpace M :=
  fun hB ↦
    let _ := hB
    hne (hγ₁.eqOn_of_isBusemannSpace hγ₂ ⟨by norm_num, by norm_num⟩)

private lemma not_isCATZeroSpace_of_not_isBusemannSpace {M : Type*} [MetricSpace M]
    (h : ¬ Metric.IsBusemannSpace M) : ¬ TauCeti.IsCATZeroSpace M :=
  fun hC ↦
    let _ := hC
    h TauCeti.IsCATZeroSpace.toIsBusemannSpace

/-- $CK(\mathbb{R})$ is not a Busemann space because geodesics between $[-1, 1]$ and $[-2, 3]$
are not unique. -/
theorem not_isBusemannSpace_convexNonemptyCompacts_real :
    ¬ Metric.IsBusemannSpace (ConvexNonemptyCompacts (normedBicombing ℝ)) :=
  not_isBusemannSpace_of_two_geodesics isGeodesicSegment_γU isGeodesicSegment_γV γU_half_ne_γV_half

/-- $CK(\mathbb{R})$ is not a $\mathrm{CAT}(0)$ space. -/
theorem not_isCATZeroSpace_convexNonemptyCompacts_real :
    ¬ TauCeti.IsCATZeroSpace (ConvexNonemptyCompacts (normedBicombing ℝ)) :=
  not_isCATZeroSpace_of_not_isBusemannSpace not_isBusemannSpace_convexNonemptyCompacts_real

/-- $CB(\mathbb{R})$ is not a Busemann space. -/
theorem not_isBusemannSpace_convexClosedBoundeds_real :
    ¬ Metric.IsBusemannSpace (ConvexClosedBoundeds (normedBicombing ℝ)) :=
  not_isBusemannSpace_of_two_geodesics isGeodesicSegment_cbGeodesicU isGeodesicSegment_cbGeodesicV
    cbGeodesicU_half_ne_cbGeodesicV_half

/-- $CB(\mathbb{R})$ is not a $\mathrm{CAT}(0)$ space. -/
theorem not_isCATZeroSpace_convexClosedBoundeds_real :
    ¬ TauCeti.IsCATZeroSpace (ConvexClosedBoundeds (normedBicombing ℝ)) :=
  not_isCATZeroSpace_of_not_isBusemannSpace not_isBusemannSpace_convexClosedBoundeds_real

end NonUniqueGeodesicsReal

section NonUniqueGeodesicsEuclidean

private def cylinderCarrier (n : ℕ) (S : Set ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 ∈ S ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1}

private lemma cylinderCarrier_eq_preimage (n : ℕ) (S : Set ℝ) :
    cylinderCarrier n S =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹'
        Set.pi Set.univ (fun j : Fin (n + 1) ↦
          Fin.cases (motive := fun _ ↦ Set ℝ) S (fun _ ↦ Set.Icc 0 1) j) := by
  ext x
  simp only [cylinderCarrier, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  constructor
  · rintro ⟨hx0, hxi⟩ j
    refine Fin.cases ?_ ?_ j
    · simpa using hx0
    · intro i
      simpa using hxi i
  · intro h
    exact ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩

private lemma isCompact_cylinderCarrier (n : ℕ) {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (cylinderCarrier n S) := by
  let F : Fin (n + 1) → Set ℝ :=
    fun j ↦ Fin.cases (motive := fun _ ↦ Set ℝ) S (fun _ ↦ Set.Icc 0 1) j
  have hpi : IsCompact (Set.pi Set.univ F) :=
    isCompact_univ_pi <| Fin.cases hS fun _ ↦ isCompact_Icc
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have himg : e.symm '' Set.pi Set.univ F = cylinderCarrier n S := by
    ext x
    rw [cylinderCarrier_eq_preimage, mem_preimage, mem_image]
    exact ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ (e.apply_symm_apply f).symm ▸ hf,
      fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
  rw [← himg]
  exact hpi.image e.symm.continuous

private lemma nonempty_cylinderCarrier (n : ℕ) {S : Set ℝ} (hS : S.Nonempty) :
    (cylinderCarrier n S).Nonempty := by
  obtain ⟨a, ha⟩ := hS
  refine ⟨EuclideanSpace.single 0 a, ?_, ?_⟩
  · simpa using ha
  · intro i
    simp [Fin.succ_ne_zero]

private lemma convex_cylinderCarrier (n : ℕ) {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ (cylinderCarrier n S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa using hS hx.1 hy.1 ha hb hab
  · simpa using (convex_Icc (0 : ℝ) 1) (hx.2 i) (hy.2 i) ha hb hab

/-- Isometric cylinder embedding $CK(\mathbb{R}) \to CK(\mathbb{R}^{n+1})$ sending a compact convex
subset $K \subseteq \mathbb{R}$ to $K \times [0, 1]^n \subseteq \mathbb{R}^{n+1}$. -/
def ckCylinderEmbed (n : ℕ) (K : ConvexNonemptyCompacts (normedBicombing ℝ)) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ⟨⟨⟨cylinderCarrier n (K : Set ℝ), isCompact_cylinderCarrier n K.isCompact⟩,
      nonempty_cylinderCarrier n K.nonempty⟩,
    isConvexSet_normedBicombing_iff.2
      (convex_cylinderCarrier n (isConvexSet_normedBicombing_iff.1 K.isConvexSet))⟩

@[simp, grind =]
theorem mem_ckCylinderEmbed {n : ℕ} {K : ConvexNonemptyCompacts (normedBicombing ℝ)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ ckCylinderEmbed n K ↔ x 0 ∈ K ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private lemma infDist_ckCylinderEmbed_eq (n : ℕ)
    (L : ConvexNonemptyCompacts (normedBicombing ℝ))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist x (ckCylinderEmbed n L : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      Metric.infDist (x 0) (L : Set ℝ) := by
  have he0 : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨b, hb, hxb⟩ := (Metric.infDist_lt_iff L.nonempty).1
      (lt_add_of_pos_right (Metric.infDist (x 0) (L : Set ℝ)) hε)
    let y : EuclideanSpace ℝ (Fin (n + 1)) :=
      x + (b - x 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have hy : y ∈ (ckCylinderEmbed n L : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      refine ⟨?_, fun i ↦ ?_⟩
      · have hy0 : y 0 = b := by simp [y]
        rwa [hy0]
      · have hyi : y i.succ = x i.succ := by simp [y, Fin.succ_ne_zero]
        rw [hyi]
        exact hx i
    have hxy : dist x y = dist (x 0) b := by
      rw [dist_comm x y, dist_eq_norm, add_sub_cancel_left, norm_smul, he0, mul_one,
        Real.norm_eq_abs, abs_sub_comm, Real.dist_eq]
    exact (Metric.infDist_le_dist_of_mem hy).trans (hxy.trans_lt hxb).le
  · refine (Metric.le_infDist (ckCylinderEmbed n L).nonempty).2 fun y hy ↦ ?_
    exact (Metric.infDist_le_dist_of_mem hy.1).trans (PiLp.dist_apply_le x y 0)

/-- `ckCylinderEmbed n` preserves Hausdorff distances exactly. -/
@[simp]
theorem dist_ckCylinderEmbed (n : ℕ) (K L : ConvexNonemptyCompacts (normedBicombing ℝ)) :
    dist (ckCylinderEmbed n K) (ckCylinderEmbed n L) = dist K L := by
  rw [ConvexNonemptyCompacts.dist_eq, ConvexNonemptyCompacts.dist_eq]
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
    · rw [infDist_ckCylinderEmbed_eq n L hx.2]
      exact Metric.infDist_le_hausdorffDist_of_mem hx.1 (K.hausdorffEDist_ne_top L)
    · rw [infDist_ckCylinderEmbed_eq n K hy.2, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hy.1 (L.hausdorffEDist_ne_top K)
  · rw [hausdorffDist_eq_max_sSup_infDist K.nonempty L.nonempty K.isBounded L.isBounded]
    refine max_le ?_ ?_
    · rw [csSup_le_iff
        ⟨Metric.hausdorffDist (K : Set ℝ) L, by
          rintro _ ⟨a, ha, rfl⟩
          exact Metric.infDist_le_hausdorffDist_of_mem ha (K.hausdorffEDist_ne_top L)⟩
        (K.nonempty.image _)]
      rintro _ ⟨a, ha, rfl⟩
      dsimp only
      let x : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 a
      have hx_mem : x ∈ (ckCylinderEmbed n K : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        ⟨by simpa [x] using ha, fun i ↦ by simp [x, Fin.succ_ne_zero]⟩
      have hx0 : x 0 = a := by simp [x]
      rw [← hx0, ← infDist_ckCylinderEmbed_eq n L (x := x) hx_mem.2]
      exact Metric.infDist_le_hausdorffDist_of_mem hx_mem
        ((ckCylinderEmbed n K).hausdorffEDist_ne_top (ckCylinderEmbed n L))
    · rw [Metric.hausdorffDist_comm]
      rw [csSup_le_iff
        ⟨Metric.hausdorffDist (L : Set ℝ) K, by
          rintro _ ⟨b, hb, rfl⟩
          exact Metric.infDist_le_hausdorffDist_of_mem hb (L.hausdorffEDist_ne_top K)⟩
        (L.nonempty.image _)]
      rintro _ ⟨b, hb, rfl⟩
      dsimp only
      let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 b
      have hy_mem : y ∈ (ckCylinderEmbed n L : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        ⟨by simpa [y] using hb, fun i ↦ by simp [y, Fin.succ_ne_zero]⟩
      have hy0 : y 0 = b := by simp [y]
      rw [← hy0, ← infDist_ckCylinderEmbed_eq n K (x := y) hy_mem.2]
      exact Metric.infDist_le_hausdorffDist_of_mem hy_mem
        ((ckCylinderEmbed n L).hausdorffEDist_ne_top (ckCylinderEmbed n K))

/-- The cylinder map $K \mapsto K \times [0, 1]^n$ is an isometric embedding
$CK(\mathbb{R}) \hookrightarrow CK(\mathbb{R}^{n+1})$. -/
theorem isometry_ckCylinderEmbed (n : ℕ) : Isometry (ckCylinderEmbed n) :=
  Isometry.of_dist_eq (dist_ckCylinderEmbed n)

theorem ckCylinderEmbed_injective (n : ℕ) : Function.Injective (ckCylinderEmbed n) :=
  (isometry_ckCylinderEmbed n).injective

/-- Compact box $A_n = [-1, 1] \times [0, 1]^n \in CK(\mathbb{R}^{n+1})$. -/
def ckEuclideanBoxA (n : ℕ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n ckIntervalA

/-- Compact box $B_n = [-2, 3] \times [0, 1]^n \in CK(\mathbb{R}^{n+1})$. -/
def ckEuclideanBoxB (n : ℕ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n ckIntervalB

/-- Compact box $U_n = [-1, 2] \times [0, 1]^n \in CK(\mathbb{R}^{n+1})$. -/
def ckEuclideanBoxU (n : ℕ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n ckIntervalU

/-- Compact box $V_n = [-2, 2] \times [0, 1]^n \in CK(\mathbb{R}^{n+1})$. -/
def ckEuclideanBoxV (n : ℕ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n ckIntervalV

@[simp, grind =] theorem mem_ckEuclideanBoxA {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ ckEuclideanBoxA n ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp, grind =] theorem mem_ckEuclideanBoxB {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ ckEuclideanBoxB n ↔ x 0 ∈ Set.Icc (-2 : ℝ) 3 ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp, grind =] theorem mem_ckEuclideanBoxU {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ ckEuclideanBoxU n ↔ x 0 ∈ Set.Icc (-1 : ℝ) 2 ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp, grind =] theorem mem_ckEuclideanBoxV {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ ckEuclideanBoxV n ↔ x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ ∀ i : Fin n, x i.succ ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp] theorem dist_ckEuclideanBoxA_ckEuclideanBoxB (n : ℕ) :
    dist (ckEuclideanBoxA n) (ckEuclideanBoxB n) = 2 := by
  rw [ckEuclideanBoxA, ckEuclideanBoxB, dist_ckCylinderEmbed, dist_ckIntervalA_ckIntervalB]

@[simp] theorem dist_ckEuclideanBoxA_ckEuclideanBoxU (n : ℕ) :
    dist (ckEuclideanBoxA n) (ckEuclideanBoxU n) = 1 := by
  rw [ckEuclideanBoxA, ckEuclideanBoxU, dist_ckCylinderEmbed, dist_ckIntervalA_ckIntervalU]

@[simp] theorem dist_ckEuclideanBoxA_ckEuclideanBoxV (n : ℕ) :
    dist (ckEuclideanBoxA n) (ckEuclideanBoxV n) = 1 := by
  rw [ckEuclideanBoxA, ckEuclideanBoxV, dist_ckCylinderEmbed, dist_ckIntervalA_ckIntervalV]

@[simp] theorem dist_ckEuclideanBoxB_ckEuclideanBoxU (n : ℕ) :
    dist (ckEuclideanBoxB n) (ckEuclideanBoxU n) = 1 := by
  rw [ckEuclideanBoxB, ckEuclideanBoxU, dist_ckCylinderEmbed, dist_ckIntervalB_ckIntervalU]

@[simp] theorem dist_ckEuclideanBoxB_ckEuclideanBoxV (n : ℕ) :
    dist (ckEuclideanBoxB n) (ckEuclideanBoxV n) = 1 := by
  rw [ckEuclideanBoxB, ckEuclideanBoxV, dist_ckCylinderEmbed, dist_ckIntervalB_ckIntervalV]

theorem ckEuclideanBoxU_ne_ckEuclideanBoxV (n : ℕ) :
    ckEuclideanBoxU n ≠ ckEuclideanBoxV n :=
  fun h ↦ ckIntervalU_ne_ckIntervalV (ckCylinderEmbed_injective n h)

/-- First geodesic segment in $CK(\mathbb{R}^{n+1})$ connecting $A_n$ and $B_n$ through $U_n$. -/
def γUEuclidean (n : ℕ) (t : ℝ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n (γU t)

/-- Second geodesic segment in $CK(\mathbb{R}^{n+1})$ connecting $A_n$ and $B_n$ through $V_n$. -/
def γVEuclidean (n : ℕ) (t : ℝ) :
    ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ckCylinderEmbed n (γV t)

@[simp] theorem γUEuclidean_zero (n : ℕ) : γUEuclidean n 0 = ckEuclideanBoxA n := by
  rw [γUEuclidean, γU_zero, ckEuclideanBoxA]

@[simp] theorem γUEuclidean_one (n : ℕ) : γUEuclidean n 1 = ckEuclideanBoxB n := by
  rw [γUEuclidean, γU_one, ckEuclideanBoxB]

/-- At $t = 1 / 2$, `γUEuclidean n` passes through `ckEuclideanBoxU n`. -/
theorem γUEuclidean_half (n : ℕ) : γUEuclidean n (1 / 2) = ckEuclideanBoxU n := by
  rw [γUEuclidean, γU_half, ckEuclideanBoxU]

@[simp] theorem γVEuclidean_zero (n : ℕ) : γVEuclidean n 0 = ckEuclideanBoxA n := by
  rw [γVEuclidean, γV_zero, ckEuclideanBoxA]

@[simp] theorem γVEuclidean_one (n : ℕ) : γVEuclidean n 1 = ckEuclideanBoxB n := by
  rw [γVEuclidean, γV_one, ckEuclideanBoxB]

/-- At $t = 1 / 2$, `γVEuclidean n` passes through `ckEuclideanBoxV n`. -/
theorem γVEuclidean_half (n : ℕ) : γVEuclidean n (1 / 2) = ckEuclideanBoxV n := by
  rw [γVEuclidean, γV_half, ckEuclideanBoxV]

theorem isGeodesicSegment_γUEuclidean (n : ℕ) :
    TauCeti.IsGeodesicSegment (γUEuclidean n) (ckEuclideanBoxA n) (ckEuclideanBoxB n) :=
  isGeodesicSegment_γU.comp_isometry (isometry_ckCylinderEmbed n)

theorem isGeodesicSegment_γVEuclidean (n : ℕ) :
    TauCeti.IsGeodesicSegment (γVEuclidean n) (ckEuclideanBoxA n) (ckEuclideanBoxB n) :=
  isGeodesicSegment_γV.comp_isometry (isometry_ckCylinderEmbed n)

theorem γUEuclidean_half_ne_γVEuclidean_half (n : ℕ) :
    γUEuclidean n (1 / 2) ≠ γVEuclidean n (1 / 2) := by
  rw [γUEuclidean_half, γVEuclidean_half]
  exact ckEuclideanBoxU_ne_ckEuclideanBoxV n

/-- First geodesic segment in $CB(\mathbb{R}^{n+1})$ connecting $A_n$ and $B_n$ through $U_n$. -/
def cbGeodesicUEuclidean (n : ℕ) (t : ℝ) :
    ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (γUEuclidean n t).toConvexClosedBoundeds

/-- Second geodesic segment in $CB(\mathbb{R}^{n+1})$ connecting $A_n$ and $B_n$ through $V_n$. -/
def cbGeodesicVEuclidean (n : ℕ) (t : ℝ) :
    ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (γVEuclidean n t).toConvexClosedBoundeds

theorem isGeodesicSegment_cbGeodesicUEuclidean (n : ℕ) :
    TauCeti.IsGeodesicSegment (cbGeodesicUEuclidean n)
      (ckEuclideanBoxA n).toConvexClosedBoundeds (ckEuclideanBoxB n).toConvexClosedBoundeds :=
  (isGeodesicSegment_γUEuclidean n).comp_isometry
    ConvexNonemptyCompacts.isometry_toConvexClosedBoundeds

theorem isGeodesicSegment_cbGeodesicVEuclidean (n : ℕ) :
    TauCeti.IsGeodesicSegment (cbGeodesicVEuclidean n)
      (ckEuclideanBoxA n).toConvexClosedBoundeds (ckEuclideanBoxB n).toConvexClosedBoundeds :=
  (isGeodesicSegment_γVEuclidean n).comp_isometry
    ConvexNonemptyCompacts.isometry_toConvexClosedBoundeds

theorem cbGeodesicUEuclidean_half_ne_cbGeodesicVEuclidean_half (n : ℕ) :
    cbGeodesicUEuclidean n (1 / 2) ≠ cbGeodesicVEuclidean n (1 / 2) :=
  fun h ↦ γUEuclidean_half_ne_γVEuclidean_half n
    (ConvexNonemptyCompacts.toConvexClosedBoundeds_injective h)

/-- $CK(\mathbb{R}^{n+1})$ is not a Busemann space for any $n \in \mathbb{N}$. -/
theorem not_isBusemannSpace_convexNonemptyCompacts_euclidean (n : ℕ) :
    ¬ Metric.IsBusemannSpace
      (ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1))))) :=
  not_isBusemannSpace_of_two_geodesics (isGeodesicSegment_γUEuclidean n)
    (isGeodesicSegment_γVEuclidean n) (γUEuclidean_half_ne_γVEuclidean_half n)

/-- $CK(\mathbb{R}^{n+1})$ is not a $\mathrm{CAT}(0)$ space for any $n \in \mathbb{N}$. -/
theorem not_isCATZeroSpace_convexNonemptyCompacts_euclidean (n : ℕ) :
    ¬ TauCeti.IsCATZeroSpace
      (ConvexNonemptyCompacts (normedBicombing (EuclideanSpace ℝ (Fin (n + 1))))) :=
  not_isCATZeroSpace_of_not_isBusemannSpace
    (not_isBusemannSpace_convexNonemptyCompacts_euclidean n)

/-- $CB(\mathbb{R}^{n+1})$ is not a Busemann space for any $n \in \mathbb{N}$. -/
theorem not_isBusemannSpace_convexClosedBoundeds_euclidean (n : ℕ) :
    ¬ Metric.IsBusemannSpace
      (ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin (n + 1))))) :=
  not_isBusemannSpace_of_two_geodesics (isGeodesicSegment_cbGeodesicUEuclidean n)
    (isGeodesicSegment_cbGeodesicVEuclidean n)
    (cbGeodesicUEuclidean_half_ne_cbGeodesicVEuclidean_half n)

/-- $CB(\mathbb{R}^{n+1})$ is not a $\mathrm{CAT}(0)$ space for any $n \in \mathbb{N}$. -/
theorem not_isCATZeroSpace_convexClosedBoundeds_euclidean (n : ℕ) :
    ¬ TauCeti.IsCATZeroSpace
      (ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin (n + 1))))) :=
  not_isCATZeroSpace_of_not_isBusemannSpace
    (not_isBusemannSpace_convexClosedBoundeds_euclidean n)

end NonUniqueGeodesicsEuclidean

/-! ### Non-Closed Complex Convex-Subset Witness -/

section NonClosedComplexWitness

/-- Joint non-vacuity witness on the open unit disk $B_{\mathbb{C}}(0, 1) \subseteq \mathbb{C}$:
a genuinely non-closed convex subset of a complex normed space whose hyperspace $CB(S)$ carries a
reversible, consistent, convex geodesic bicombing connecting distinct non-singleton closed
subdisks. -/
theorem exists_nonClosed_complex_convexSubset_witness :
    ∃ (S : Set ℂ) (hS : Convex ℝ S),
      ¬ IsClosed S ∧
        ∃ A B : ConvexClosedBoundeds (complexConvexSubsetBicombing hS),
          A ≠ B ∧ (A : Set S).Nontrivial ∧ (B : Set S).Nontrivial ∧
            (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
              (isConvexBicombing_complexConvexSubsetBicombing hS)).IsReversible ∧
            (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
              (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConsistent ∧
            (hyperspaceBicombing (isConsistent_complexConvexSubsetBicombing hS)
              (isConvexBicombing_complexConvexSubsetBicombing hS)).IsConvexBicombing := by
  let S : Set ℂ := Metric.ball (0 : ℂ) 1
  have hS : Convex ℝ S := convex_ball (0 : ℂ) 1
  have hnot_closed : ¬ IsClosed S := by
    intro hcl
    have hmem : (1 : ℂ) ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := max 0 (1 - ε / 2)
      have hr0 : 0 ≤ r := le_max_left 0 _
      have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
      refine ⟨(r : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact hr1
      · rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 hr1.le)]
        linarith [le_max_right 0 (1 - ε / 2)]
    have h1 : (1 : ℂ) ∈ S := hcl.closure_eq ▸ hmem
    simp [S] at h1
  let z0 : S := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let zQuarter : S := ⟨(1 / 4 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let zHalf : S := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let A : ConvexClosedBoundeds (complexConvexSubsetBicombing hS) :=
    ⟨⟨Metric.closedBall z0 (1 / 4), Metric.isClosedBounded_closedBall (by norm_num)⟩,
      (isConical_complexConvexSubsetBicombing hS).isConvexSet_closedBall z0 (1 / 4)⟩
  let B : ConvexClosedBoundeds (complexConvexSubsetBicombing hS) :=
    ⟨⟨Metric.closedBall z0 (1 / 2), Metric.isClosedBounded_closedBall (by norm_num)⟩,
      (isConical_complexConvexSubsetBicombing hS).isConvexSet_closedBall z0 (1 / 2)⟩
  have hAB : A ≠ B := by
    intro hEq
    have hB : zHalf ∈ (B : Set S) := by
      change dist zHalf z0 ≤ 1 / 2
      rw [Subtype.dist_eq, dist_zero_right]
      norm_num [zHalf]
    rw [← hEq] at hB
    change dist zHalf z0 ≤ 1 / 4 at hB
    rw [Subtype.dist_eq, dist_zero_right] at hB
    norm_num [zHalf] at hB
  have h0q : z0 ≠ zQuarter := by
    intro h
    have hval : (z0 : ℂ) = (zQuarter : ℂ) := congrArg Subtype.val h
    norm_num [z0, zQuarter] at hval
  have hAnt : (A : Set S).Nontrivial :=
    ⟨z0, Metric.mem_closedBall_self (by norm_num), zQuarter, by
      change dist zQuarter z0 ≤ 1 / 4
      rw [Subtype.dist_eq, dist_zero_right]
      norm_num [zQuarter], h0q⟩
  have hBnt : (B : Set S).Nontrivial :=
    ⟨z0, Metric.mem_closedBall_self (by norm_num), zQuarter, by
      change dist zQuarter z0 ≤ 1 / 2
      rw [Subtype.dist_eq, dist_zero_right]
      norm_num [zQuarter], h0q⟩
  exact ⟨S, hS, hnot_closed, A, B, hAB, hAnt, hBnt,
    isReversible_isConsistent_isConvexBicombing_complexConvexSubset hS⟩

end NonClosedComplexWitness

end Papers.arxiv_2106_12681
