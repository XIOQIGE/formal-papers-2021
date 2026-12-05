/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, "Convex envelopes for ray-concave functions", arXiv:2105.03532 (v1),
   https://arxiv.org/abs/2105.03532, DOI: https://doi.org/10.1007/s11590-022-01852-2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConcaveEnvelope
public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Topology.Order.Compact

/-!
# Ray-Concave Functions, Boundary Ray Intersections, and Conical Facet Regions

Foundational definitions and elementary ray-attainment properties for convex envelopes of
ray-concave functions over convex polytopes:

* **Concave envelopes**: pointwise `concaveEnvelopeOf` paired with the canonical
  `Convex.IsConcaveMajorantOn` and `Convex.IsConcaveEnvelopeOn` predicates from
  `PaperLib.Analysis.Convex.ConcaveEnvelope`.
* **Ray-concavity and positive homogeneity**: `raySet`, `IsRayConcaveOn`, and
  `IsPositivelyHomogeneousOn`.
* **Boundary ray scalars, endpoints, and secant interpolation**: `rayScalarSet`,
  `rayEntryScalar`, `rayExitScalar`, `rayEntry`, `rayExit`, `rayWeight`, and `raySecant`, with
  compact-convex attainment, positive-scaling invariance, convex-combination uniqueness, and the
  chord-segment characterization of ray-concavity.
* **Conical facet regions and normalized facet hyperplanes**: `rayCone`, `regionPair`,
  `regionOrigin`, `fullDimRegions`, `IsOutHyperplaneVec`, and `IsInHyperplaneVec`.

## Main declarations

* `Papers.arxiv_2105_03532.concaveEnvelopeOf`,
  `Papers.arxiv_2105_03532.eqOn_concaveEnvelopeOf_of_isConcaveEnvelopeOn`.
* `Papers.arxiv_2105_03532.raySet`, `Papers.arxiv_2105_03532.IsRayConcaveOn`,
  `Papers.arxiv_2105_03532.IsPositivelyHomogeneousOn`.
* `Papers.arxiv_2105_03532.rayScalarSet`, `Papers.arxiv_2105_03532.rayEntryScalar`,
  `Papers.arxiv_2105_03532.rayExitScalar`, `Papers.arxiv_2105_03532.rayEntry`,
  `Papers.arxiv_2105_03532.rayExit`, `Papers.arxiv_2105_03532.rayWeight`,
  `Papers.arxiv_2105_03532.raySecant`.
* `Papers.arxiv_2105_03532.isRayConcaveOn_iff_concaveOn_segment`,
  `Papers.arxiv_2105_03532.raySecant_eq_of_convexComb`.
* `Papers.arxiv_2105_03532.rayCone`, `Papers.arxiv_2105_03532.regionPair`,
  `Papers.arxiv_2105_03532.regionOrigin`, `Papers.arxiv_2105_03532.fullDimRegions`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec`, `Papers.arxiv_2105_03532.IsInHyperplaneVec`.

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`):
* Section 1, Definition 1 (lines 73–79) and Section 4 concave envelope notation (lines 984–986):
  `Convex.convexEnvelopeOf`, `Convex.IsConcaveMajorantOn`, `Convex.IsConcaveEnvelopeOn`,
  `concaveEnvelopeOf`.
* Section 1, Definition 2 (`\label{def:rayconcave}`, lines 84–86): `raySet`, `IsRayConcaveOn`.
* Section 3, Definition 3 and segment characterization (lines 164–175), Eq. `(1)` (`\label{eq:def}`,
  lines 189–195), and Definition 4 (`\label{def:regions}`, lines 207–221): `rayScalarSet`,
  `rayEntryScalar`, `rayExitScalar`, `rayEntry`, `rayExit`, `rayWeight`, `raySecant`,
  `isRayConcaveOn_iff_concaveOn_segment`, `rayCone`, `regionPair`, `regionOrigin`,
  `fullDimRegions`, `IsOutHyperplaneVec`, `IsInHyperplaneVec`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2105_03532

open Set
open scoped RealInnerProductSpace

/-! ### 1. Pointwise Concave Envelope -/

section ConcaveEnvelope

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {C S : Set E} {f g : E → ℝ}

/-- Pointwise concave envelope of `f` over `S`, defined via negation duality from
`Convex.convexEnvelopeOf S (-f)`. -/
@[expose] noncomputable def concaveEnvelopeOf (S : Set E) (f : E → ℝ) (x : E) : ℝ :=
  -Convex.convexEnvelopeOf S (-f) x

theorem concaveEnvelopeOf_def (S : Set E) (f : E → ℝ) (x : E) :
    concaveEnvelopeOf S f x = -Convex.convexEnvelopeOf S (-f) x := rfl

/-- Any concave envelope `g` of `f` on a convex set `C` agrees on `C` with
`concaveEnvelopeOf C f`. -/
theorem eqOn_concaveEnvelopeOf_of_isConcaveEnvelopeOn (hC : Convex ℝ C)
    (hg : Convex.IsConcaveEnvelopeOn C f g) : Set.EqOn g (concaveEnvelopeOf C f) C := by
  have hg' : Convex.IsConvexEnvelopeOf C (-f) (-g) :=
    (Convex.isConvexEnvelopeOf_of_convex hC).mpr (Convex.isConvexEnvelopeOn_neg_iff.mpr hg)
  have heq := hg'.eqOn_convexEnvelopeOf
  rw [hC.convexHull_eq] at heq
  intro x hx
  have hx' := heq hx
  simp only [Pi.neg_apply] at hx'
  linarith [concaveEnvelopeOf_def C f x]

end ConcaveEnvelope

/-! ### 2. Ray-Concavity, Positive Homogeneity, and Ray Endpoints -/

section RayDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The closed ray `{α • v | 0 ≤ α}` emanating from the origin through `v`. -/
@[expose] def raySet (v : E) : Set E := {w : E | ∃ α : ℝ, 0 ≤ α ∧ w = α • v}

theorem raySet_def (v : E) : raySet v = {w : E | ∃ α : ℝ, 0 ≤ α ∧ w = α • v} := rfl

@[simp]
theorem mem_raySet_iff {v w : E} : w ∈ raySet v ↔ ∃ α : ℝ, 0 ≤ α ∧ w = α • v := Iff.rfl

/-- A function `f : E → ℝ` is ray-concave over `P` if for every `x ∈ P`, the restriction of `f` to
`{α • x | 0 ≤ α} ∩ P` is concave. -/
@[expose] def IsRayConcaveOn (P : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ P, ConcaveOn ℝ (raySet x ∩ P) f

theorem isRayConcaveOn_def (P : Set E) (f : E → ℝ) :
    IsRayConcaveOn P f ↔ ∀ x ∈ P, ConcaveOn ℝ (raySet x ∩ P) f := Iff.rfl

/-- A function `f : E → ℝ` is positively homogeneous on `P` if `f (t • v) = t * f v` whenever
`v ∈ P`, `0 < t`, and `t • v ∈ P`. -/
@[expose] def IsPositivelyHomogeneousOn (P : Set E) (f : E → ℝ) : Prop :=
  ∀ v ∈ P, ∀ t : ℝ, 0 < t → t • v ∈ P → f (t • v) = t * f v

theorem isPositivelyHomogeneousOn_def (P : Set E) (f : E → ℝ) :
    IsPositivelyHomogeneousOn P f ↔
      ∀ v ∈ P, ∀ t : ℝ, 0 < t → t • v ∈ P → f (t • v) = t * f v := Iff.rfl

/-- If `0 ∈ P` and `f` is positively homogeneous on `P`, then `f 0 = 0`. -/
theorem IsPositivelyHomogeneousOn.map_zero {P : Set E} {f : E → ℝ}
    (hf : IsPositivelyHomogeneousOn P f) (h0 : (0 : E) ∈ P) : f 0 = 0 := by
  have h := hf 0 h0 2 zero_lt_two (by simpa using h0)
  rw [smul_zero] at h
  linarith

/-- Nonnegative scalars `α ≥ 0` along which the ray through `v` meets `P`. -/
@[expose] def rayScalarSet (P : Set E) (v : E) : Set ℝ := {α : ℝ | 0 ≤ α ∧ α • v ∈ P}

theorem rayScalarSet_def (P : Set E) (v : E) :
    rayScalarSet P v = {α : ℝ | 0 ≤ α ∧ α • v ∈ P} := rfl

@[simp]
theorem mem_rayScalarSet_iff {P : Set E} {v : E} {α : ℝ} :
    α ∈ rayScalarSet P v ↔ 0 ≤ α ∧ α • v ∈ P := Iff.rfl

/-- Exit scalar `α⁺(v) = sup {α ≥ 0 | α • v ∈ P}` of the ray through `v`. -/
@[expose] noncomputable def rayExitScalar (P : Set E) (v : E) : ℝ := sSup (rayScalarSet P v)

theorem rayExitScalar_def (P : Set E) (v : E) :
    rayExitScalar P v = sSup (rayScalarSet P v) := rfl

/-- Entry scalar `α⁻(v) = inf {α ≥ 0 | α • v ∈ P}` of the ray through `v`. -/
@[expose] noncomputable def rayEntryScalar (P : Set E) (v : E) : ℝ := sInf (rayScalarSet P v)

theorem rayEntryScalar_def (P : Set E) (v : E) :
    rayEntryScalar P v = sInf (rayScalarSet P v) := rfl

/-- Exit boundary intersection `v⁺ = α⁺(v) • v` of the ray through `v`. -/
@[expose] noncomputable def rayExit (P : Set E) (v : E) : E := rayExitScalar P v • v

theorem rayExit_def (P : Set E) (v : E) : rayExit P v = rayExitScalar P v • v := rfl

/-- Entry boundary intersection `v⁻ = α⁻(v) • v` of the ray through `v`. -/
@[expose] noncomputable def rayEntry (P : Set E) (v : E) : E := rayEntryScalar P v • v

theorem rayEntry_def (P : Set E) (v : E) : rayEntry P v = rayEntryScalar P v • v := rfl

/-- Convex-combination weight `α_v ∈ [0, 1]` satisfying `v = α_v • v⁻ + (1 - α_v) • v⁺`. -/
@[expose] noncomputable def rayWeight (P : Set E) (v : E) : ℝ :=
  if rayExitScalar P v = rayEntryScalar P v then 0
  else (rayExitScalar P v - 1) / (rayExitScalar P v - rayEntryScalar P v)

theorem rayWeight_def (P : Set E) (v : E) :
    rayWeight P v =
      if rayExitScalar P v = rayEntryScalar P v then 0
      else (rayExitScalar P v - 1) / (rayExitScalar P v - rayEntryScalar P v) := rfl

/-- The ray-secant function `g(v) = α_v f(v⁻) + (1 - α_v) f(v⁺)` on `P` (with `g(0) = f(0)`). -/
noncomputable def raySecant (P : Set E) (f : E → ℝ) (v : E) : ℝ := by
  classical
  exact if v = 0 then f 0
    else rayWeight P v * f (rayEntry P v) + (1 - rayWeight P v) * f (rayExit P v)

@[simp]
theorem raySecant_zero (P : Set E) (f : E → ℝ) : raySecant P f 0 = f 0 := by
  simp [raySecant]

theorem raySecant_of_ne_zero {P : Set E} {f : E → ℝ} {v : E} (hv : v ≠ 0) :
    raySecant P f v =
      rayWeight P v * f (rayEntry P v) + (1 - rayWeight P v) * f (rayExit P v) := by
  simp [raySecant, hv]

theorem raySecant_eq_ite [DecidableEq E] (P : Set E) (f : E → ℝ) (v : E) :
    raySecant P f v =
      if v = 0 then f 0
      else rayWeight P v * f (rayEntry P v) + (1 - rayWeight P v) * f (rayExit P v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · simp [raySecant_of_ne_zero hv, hv]

/-- Conical hull `{t • y | 0 ≤ t, y ∈ S}` generated by a subset `S ⊆ E` from the origin. -/
@[expose] def rayCone (S : Set E) : Set E := {v : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, v = t • y}

theorem rayCone_def (S : Set E) :
    rayCone S = {v : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, v = t • y} := rfl

@[simp]
theorem mem_rayCone_iff {S : Set E} {v : E} :
    v ∈ rayCone S ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, v = t • y := Iff.rfl

/-- Region `B_{F₁, F₂} = {v ∈ P | v ≠ 0, v⁻ ∈ F₁, v⁺ ∈ F₂}` when `0 ∉ P`. -/
@[expose] def regionPair (P F₁ F₂ : Set E) : Set E :=
  {v ∈ P | v ≠ 0 ∧ rayEntry P v ∈ F₁ ∧ rayExit P v ∈ F₂}

theorem regionPair_def (P F₁ F₂ : Set E) :
    regionPair P F₁ F₂ = {v ∈ P | v ≠ 0 ∧ rayEntry P v ∈ F₁ ∧ rayExit P v ∈ F₂} := rfl

@[simp]
theorem mem_regionPair_iff {P F₁ F₂ : Set E} {v : E} :
    v ∈ regionPair P F₁ F₂ ↔ v ∈ P ∧ v ≠ 0 ∧ rayEntry P v ∈ F₁ ∧ rayExit P v ∈ F₂ := Iff.rfl

/-- Region `B_{0, F} = {v ∈ P | v = 0 ∨ (v ≠ 0 ∧ v⁺ ∈ F)}` when `0 ∈ P`. -/
@[expose] def regionOrigin (P F : Set E) : Set E :=
  {v ∈ P | v = 0 ∨ (v ≠ 0 ∧ rayExit P v ∈ F)}

theorem regionOrigin_def (P F : Set E) :
    regionOrigin P F = {v ∈ P | v = 0 ∨ (v ≠ 0 ∧ rayExit P v ∈ F)} := rfl

@[simp]
theorem mem_regionOrigin_iff {P F : Set E} {v : E} :
    v ∈ regionOrigin P F ↔ v ∈ P ∧ (v = 0 ∨ (v ≠ 0 ∧ rayExit P v ∈ F)) := Iff.rfl

end RayDefs

section RegionSetDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Collection `ℬ` of all full-dimensional conical facet regions of `P`. -/
@[expose] def fullDimRegions (P : Set E) : Set (Set E) :=
  {B : Set E |
    ((0 : E) ∈ P ∧ ∃ F, Convex.IsFacet P F ∧ B = regionOrigin P F ∧ (interior B).Nonempty) ∨
    ((0 : E) ∉ P ∧ ∃ F₁ F₂, Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
      B = regionPair P F₁ F₂ ∧ (interior B).Nonempty)}

theorem fullDimRegions_def (P : Set E) :
    fullDimRegions P = {B : Set E |
      ((0 : E) ∈ P ∧ ∃ F, Convex.IsFacet P F ∧ B = regionOrigin P F ∧ (interior B).Nonempty) ∨
      ((0 : E) ∉ P ∧ ∃ F₁ F₂, Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
        B = regionPair P F₁ F₂ ∧ (interior B).Nonempty)} := rfl

theorem fullDimRegions_of_zero_mem {P : Set E} (h0 : (0 : E) ∈ P) :
    fullDimRegions P =
      {B : Set E | ∃ F, Convex.IsFacet P F ∧ B = regionOrigin P F ∧ (interior B).Nonempty} := by
  ext B; simp [fullDimRegions, h0]

theorem fullDimRegions_of_zero_notMem {P : Set E} (h0 : (0 : E) ∉ P) :
    fullDimRegions P =
      {B : Set E | ∃ F₁ F₂, Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
        B = regionPair P F₁ F₂ ∧ (interior B).Nonempty} := by
  ext B; simp [fullDimRegions, h0]

end RegionSetDefs

section HyperplaneDefs

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized out-hyperplane vector `a⁺` for a facet `F` of `P`: `⟪a⁺, x⟫ ≤ 1` for all `x ∈ P` and
`F = {x ∈ P | ⟪a⁺, x⟫ = 1}`. -/
@[expose] def IsOutHyperplaneVec (P F : Set E) (a : E) : Prop :=
  Convex.IsFacet P F ∧ (∀ x ∈ P, ⟪a, x⟫ ≤ 1) ∧ F = {x ∈ P | ⟪a, x⟫ = 1}

theorem isOutHyperplaneVec_def (P F : Set E) (a : E) :
    IsOutHyperplaneVec P F a ↔
      Convex.IsFacet P F ∧ (∀ x ∈ P, ⟪a, x⟫ ≤ 1) ∧ F = {x ∈ P | ⟪a, x⟫ = 1} := Iff.rfl

/-- Normalized in-hyperplane vector `a⁻` for a facet `F` of `P`: `1 ≤ ⟪a⁻, x⟫` for all `x ∈ P` and
`F = {x ∈ P | ⟪a⁻, x⟫ = 1}`. -/
@[expose] def IsInHyperplaneVec (P F : Set E) (a : E) : Prop :=
  Convex.IsFacet P F ∧ (∀ x ∈ P, 1 ≤ ⟪a, x⟫) ∧ F = {x ∈ P | ⟪a, x⟫ = 1}

theorem isInHyperplaneVec_def (P F : Set E) (a : E) :
    IsInHyperplaneVec P F a ↔
      Convex.IsFacet P F ∧ (∀ x ∈ P, 1 ≤ ⟪a, x⟫) ∧ F = {x ∈ P | ⟪a, x⟫ = 1} := Iff.rfl

end HyperplaneDefs

/-! ### 3. Compact Attainment and Segment Characterization of Ray-Concavity -/

section RayAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Set E}

private lemma concaveOn_singleton_real (f : E → ℝ) (x₀ : E) :
    ConcaveOn ℝ ({x₀} : Set E) f := by
  refine ⟨convex_singleton x₀, fun x hx y hy a b _ _ hab ↦ ?_⟩
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  simp [smul_eq_mul, ← add_smul, ← add_mul, hab]

/-- For a compact set `P` and `v ≠ 0`, `rayScalarSet P v` is compact. -/
theorem isCompact_rayScalarSet (hP : IsCompact P) {v : E} (hv : v ≠ 0) :
    IsCompact (rayScalarSet P v) := by
  have hclosed : IsClosed (rayScalarSet P v) :=
    isClosed_Ici.inter (hP.isClosed.preimage (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hP.isBounded
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨max R 0 / ‖v‖, ?_⟩)
  rintro α ⟨hα0, hαP⟩
  have hbd : ‖α • v‖ ≤ R := by simpa [dist_zero_right] using hR hαP
  rw [norm_smul, Real.norm_of_nonneg hα0] at hbd
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hα0]
  exact (le_div_iff₀ hvp).mpr (hbd.trans (le_max_left R 0))

/-- For `v ∈ P`, `1 ∈ rayScalarSet P v`. -/
theorem one_mem_rayScalarSet {v : E} (hvP : v ∈ P) : (1 : ℝ) ∈ rayScalarSet P v :=
  ⟨zero_le_one, by simpa using hvP⟩

/-- For compact `P` and `v ≠ 0` with `(rayScalarSet P v).Nonempty`, `rayEntryScalar P v` and
`rayExitScalar P v` belong to `rayScalarSet P v`. -/
theorem rayEntryScalar_mem (hP : IsCompact P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) : rayEntryScalar P v ∈ rayScalarSet P v :=
  (isCompact_rayScalarSet hP hv).isClosed.csInf_mem hne ⟨0, fun _ h ↦ h.1⟩

theorem rayExitScalar_mem (hP : IsCompact P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) : rayExitScalar P v ∈ rayScalarSet P v :=
  (isCompact_rayScalarSet hP hv).isClosed.csSup_mem hne (isCompact_rayScalarSet hP hv).bddAbove

/-- When `P` is compact and convex and `v ≠ 0` has `(rayScalarSet P v).Nonempty`, `rayScalarSet P v`
equals the closed interval `[rayEntryScalar P v, rayExitScalar P v]`. -/
theorem rayScalarSet_eq_Icc (hP : IsCompact P) (hconv : Convex ℝ P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) :
    rayScalarSet P v = Icc (rayEntryScalar P v) (rayExitScalar P v) := by
  have hmin := rayEntryScalar_mem hP hv hne
  have hmax := rayExitScalar_mem hP hv hne
  have hbda := (isCompact_rayScalarSet hP hv).bddAbove
  have hbdb : BddBelow (rayScalarSet P v) := ⟨0, fun _ h ↦ h.1⟩
  ext α
  simp only [mem_Icc]
  refine ⟨fun hα ↦ ⟨csInf_le hbdb hα, le_csSup hbda hα⟩, fun ⟨h1, h2⟩ ↦ ⟨hmin.1.trans h1, ?_⟩⟩
  by_cases heq : rayEntryScalar P v = rayExitScalar P v
  · have hαeq : α = rayEntryScalar P v := le_antisymm (h2.trans_eq heq.symm) h1
    rw [hαeq]; exact hmin.2
  · have hlt : rayEntryScalar P v < rayExitScalar P v :=
      lt_of_le_of_ne (h1.trans h2) heq
    have hne' : rayExitScalar P v - rayEntryScalar P v ≠ 0 := sub_ne_zero.mpr hlt.ne'
    set t : ℝ := (rayExitScalar P v - α) / (rayExitScalar P v - rayEntryScalar P v)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have hsub : 1 - t = (α - rayEntryScalar P v) / (rayExitScalar P v - rayEntryScalar P v) := by
        dsimp [t]; field_simp [hne']; ring
      rw [hsub]; exact div_nonneg (by linarith) (by linarith)
    have hcomb : t * rayEntryScalar P v + (1 - t) * rayExitScalar P v = α := by
      dsimp [t]; field_simp [hne']; ring
    have hmem := hconv hmin.2 hmax.2 ht0 ht1 (by ring)
    rwa [smul_smul, smul_smul, ← add_smul, hcomb] at hmem

/-- Membership of `rayEntry P v` and `rayExit P v` in `P` for `v ∈ P \ {0}`. -/
theorem rayEntry_mem (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    rayEntry P v ∈ P :=
  (rayEntryScalar_mem hP hv ⟨1, one_mem_rayScalarSet hvP⟩).2

theorem rayExit_mem (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    rayExit P v ∈ P :=
  (rayExitScalar_mem hP hv ⟨1, one_mem_rayScalarSet hvP⟩).2

/-- Bounds `0 ≤ rayEntryScalar P v ≤ 1 ≤ rayExitScalar P v` for `v ∈ P \ {0}`. -/
theorem rayEntryScalar_nonneg (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    0 ≤ rayEntryScalar P v :=
  (rayEntryScalar_mem hP hv ⟨1, one_mem_rayScalarSet hvP⟩).1

theorem rayEntryScalar_le_one {v : E} (hvP : v ∈ P) : rayEntryScalar P v ≤ 1 :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ (one_mem_rayScalarSet hvP)

theorem one_le_rayExitScalar (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    1 ≤ rayExitScalar P v :=
  le_csSup (isCompact_rayScalarSet hP hv).bddAbove (one_mem_rayScalarSet hvP)

theorem rayExitScalar_pos (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    0 < rayExitScalar P v :=
  zero_lt_one.trans_le (one_le_rayExitScalar hP hvP hv)

theorem rayEntryScalar_pos_of_zero_notMem (hP : IsCompact P) (h0 : (0 : E) ∉ P) {v : E}
    (hvP : v ∈ P) : 0 < rayEntryScalar P v := by
  have hv : v ≠ 0 := fun h ↦ h0 (h ▸ hvP)
  have hmem := rayEntryScalar_mem hP hv ⟨1, one_mem_rayScalarSet hvP⟩
  exact lt_of_le_of_ne hmem.1 fun heq ↦ h0 (by simpa [← heq] using hmem.2)

/-- If `0 ∈ P`, then `rayEntryScalar P v = 0` and `rayEntry P v = 0` for every `v`. -/
theorem rayEntryScalar_eq_zero_of_zero_mem (h0 : (0 : E) ∈ P) (v : E) :
    rayEntryScalar P v = 0 := by
  refine le_antisymm ?_ (le_csInf ⟨0, le_rfl, by simpa using h0⟩ fun _ h ↦ h.1)
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, by simpa using h0⟩

theorem rayEntry_eq_zero_of_zero_mem (h0 : (0 : E) ∈ P) (v : E) :
    rayEntry P v = 0 := by
  rw [rayEntry_def, rayEntryScalar_eq_zero_of_zero_mem h0, zero_smul]

/-- Positive-ray scaling invariance of `rayExit` and `rayEntry` when the ray meets compact `P`. -/
theorem rayExit_smul_pos (hP : IsCompact P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) {t : ℝ} (ht : 0 < t) :
    rayExit P (t • v) = rayExit P v := by
  have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
  have hset : rayScalarSet P (t • v) = (fun α ↦ α / t) '' rayScalarSet P v := by
    ext β; simp only [mem_rayScalarSet_iff, mem_image]
    constructor
    · rintro ⟨hβ0, hβP⟩
      refine ⟨β * t, ⟨mul_nonneg hβ0 ht.le, by rwa [smul_smul] at hβP⟩, ?_⟩
      exact mul_div_cancel_right₀ β ht.ne'
    · rintro ⟨α, ⟨hα0, hαP⟩, rfl⟩
      exact ⟨div_nonneg hα0 ht.le, by rwa [smul_smul, div_mul_cancel₀ _ ht.ne']⟩
  have hne' : (rayScalarSet P (t • v)).Nonempty := hset ▸ hne.image _
  have hmax := rayExitScalar_mem hP hv hne
  have hmax' := rayExitScalar_mem hP htv hne'
  have hle1 : rayExitScalar P (t • v) * t ≤ rayExitScalar P v :=
    le_csSup (isCompact_rayScalarSet hP hv).bddAbove
      ⟨mul_nonneg hmax'.1 ht.le, by simpa [smul_smul] using hmax'.2⟩
  have hle2 : rayExitScalar P v / t ≤ rayExitScalar P (t • v) :=
    le_csSup (isCompact_rayScalarSet hP htv).bddAbove
      ⟨div_nonneg hmax.1 ht.le, by simpa [smul_smul, div_mul_cancel₀ _ ht.ne'] using hmax.2⟩
  have hsc : rayExitScalar P (t • v) * t = rayExitScalar P v :=
    le_antisymm hle1 ((div_le_iff₀ ht).mp hle2)
  rw [rayExit_def, rayExit_def, smul_smul, hsc]

theorem rayEntry_smul_pos (hP : IsCompact P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) {t : ℝ} (ht : 0 < t) :
    rayEntry P (t • v) = rayEntry P v := by
  have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
  have hne' : (rayScalarSet P (t • v)).Nonempty := by
    obtain ⟨α, hα0, hαP⟩ := hne
    exact ⟨α / t, div_nonneg hα0 ht.le, by simpa [smul_smul, div_mul_cancel₀ _ ht.ne'] using hαP⟩
  have hmin := rayEntryScalar_mem hP hv hne
  have hmin' := rayEntryScalar_mem hP htv hne'
  have hge1 : rayEntryScalar P v ≤ rayEntryScalar P (t • v) * t :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨mul_nonneg hmin'.1 ht.le, by simpa [smul_smul] using hmin'.2⟩
  have hge2 : rayEntryScalar P (t • v) ≤ rayEntryScalar P v / t :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩
      ⟨div_nonneg hmin.1 ht.le, by simpa [smul_smul, div_mul_cancel₀ _ ht.ne'] using hmin.2⟩
  have hsc : rayEntryScalar P (t • v) * t = rayEntryScalar P v :=
    le_antisymm ((le_div_iff₀ ht).mp hge2) hge1
  rw [rayEntry_def, rayEntry_def, smul_smul, hsc]

/-- For `v ∈ P \ {0}`, `rayWeight P v ∈ [0, 1]` and expresses `v` as a convex combination of
`rayEntry P v` and `rayExit P v`. -/
theorem rayWeight_mem_Icc (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    rayWeight P v ∈ Icc (0 : ℝ) 1 := by
  rw [rayWeight_def]
  split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1 := rayEntryScalar_le_one hvP
    have h2 := one_le_rayExitScalar hP hvP hv
    have hlt : rayEntryScalar P v < rayExitScalar P v := lt_of_le_of_ne (h1.trans h2) (Ne.symm heq)
    refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem rayWeight_comb (hP : IsCompact P) {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    rayWeight P v • rayEntry P v + (1 - rayWeight P v) • rayExit P v = v := by
  rw [rayEntry_def, rayExit_def, smul_smul, smul_smul, ← add_smul]
  have h1 := rayEntryScalar_le_one hvP
  have h2 := one_le_rayExitScalar hP hvP hv
  rw [rayWeight_def]
  split_ifs with heq
  · have h_one : rayExitScalar P v = 1 := le_antisymm (heq ▸ h1) h2
    simp [h_one]
  · have hne : rayExitScalar P v - rayEntryScalar P v ≠ 0 := sub_ne_zero.mpr heq
    have hscalar :
        (rayExitScalar P v - 1) / (rayExitScalar P v - rayEntryScalar P v) * rayEntryScalar P v +
          (1 - (rayExitScalar P v - 1) / (rayExitScalar P v - rayEntryScalar P v)) *
            rayExitScalar P v = 1 := by
      field_simp [hne]; ring
    rw [hscalar, one_smul]

/-- `raySecant P f v` equals `α * f (rayEntry P v) + (1 - α) * f (rayExit P v)` for any scalar `α`
satisfying `v = α • rayEntry P v + (1 - α) • rayExit P v`. -/
theorem raySecant_eq_of_convexComb {f : E → ℝ} {v : E} (hv : v ≠ 0) {α : ℝ}
    (hcomb : v = α • rayEntry P v + (1 - α) • rayExit P v) :
    raySecant P f v = α * f (rayEntry P v) + (1 - α) * f (rayExit P v) := by
  rw [raySecant_of_ne_zero hv]
  by_cases heq : rayExitScalar P v = rayEntryScalar P v
  · have hentry_eq : rayEntry P v = rayExit P v := by rw [rayEntry_def, rayExit_def, heq]
    rw [hentry_eq]
    ring
  · have hcomb' :
        (α * rayEntryScalar P v + (1 - α) * rayExitScalar P v) • v = (1 : ℝ) • v := by
      rw [one_smul, add_smul, ← smul_smul, ← smul_smul, ← rayEntry_def, ← rayExit_def]
      exact hcomb.symm
    have hsc : α * rayEntryScalar P v + (1 - α) * rayExitScalar P v = 1 :=
      smul_left_injective ℝ hv hcomb'
    have hne : rayExitScalar P v - rayEntryScalar P v ≠ 0 := sub_ne_zero.mpr heq
    have hα_eq : α = rayWeight P v := by
      simp only [rayWeight_def, heq, ↓reduceIte]
      rw [eq_div_iff hne]
      linarith
    rw [hα_eq]

/-- For compact convex `P` and `v ≠ 0` with `(rayScalarSet P v).Nonempty`, the intersection of the
ray through `v` with `P` is the closed segment `[rayEntry P v, rayExit P v]`. -/
theorem raySet_inter_eq_segment (hP : IsCompact P) (hconv : Convex ℝ P) {v : E} (hv : v ≠ 0)
    (hne : (rayScalarSet P v).Nonempty) :
    raySet v ∩ P = segment ℝ (rayEntry P v) (rayExit P v) := by
  have hIcc := rayScalarSet_eq_Icc hP hconv hv hne
  have hle : rayEntryScalar P v ≤ rayExitScalar P v := by
    obtain ⟨α, hα⟩ := hne
    rw [hIcc] at hα
    exact hα.1.trans hα.2
  ext w
  constructor
  · rintro ⟨⟨α, hα0, rfl⟩, hαP⟩
    have hα : α ∈ Icc (rayEntryScalar P v) (rayExitScalar P v) := by
      rw [← hIcc]; exact ⟨hα0, hαP⟩
    rw [segment_eq_image]
    by_cases heq : rayEntryScalar P v = rayExitScalar P v
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hαeq : α = rayEntryScalar P v := le_antisymm (hα.2.trans_eq heq.symm) hα.1
      simp [rayEntry_def, hαeq]
    · have hlt : rayEntryScalar P v < rayExitScalar P v := lt_of_le_of_ne hle heq
      refine ⟨(α - rayEntryScalar P v) / (rayExitScalar P v - rayEntryScalar P v),
        ⟨div_nonneg (by linarith [hα.1]) (by linarith),
         (div_le_one (by linarith)).mpr (by linarith [hα.2])⟩, ?_⟩
      set t := (α - rayEntryScalar P v) / (rayExitScalar P v - rayEntryScalar P v)
      have hne' : rayExitScalar P v - rayEntryScalar P v ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hsc : (1 - t) * rayEntryScalar P v + t * rayExitScalar P v = α := by
        dsimp [t]; field_simp [hne']; ring
      change (1 - t) • rayEntry P v + t • rayExit P v = α • v
      rw [rayEntry_def, rayExit_def, smul_smul, smul_smul, ← add_smul, hsc]
  · rw [segment_eq_image]
    rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    change (1 - t) • rayEntry P v + t • rayExit P v ∈ raySet v ∩ P
    set α := (1 - t) * rayEntryScalar P v + t * rayExitScalar P v
    have hmin := rayEntryScalar_mem hP hv hne
    have hmax := rayExitScalar_mem hP hv hne
    have hα_mem : α ∈ rayScalarSet P v := by
      rw [hIcc]
      exact ⟨by nlinarith, by nlinarith⟩
    have hw_eq : (1 - t) • rayEntry P v + t • rayExit P v = α • v := by
      rw [rayEntry_def, rayExit_def, smul_smul, smul_smul, ← add_smul]
    rw [hw_eq]
    exact ⟨⟨α, hα_mem.1, rfl⟩, hα_mem.2⟩

/-- Segment characterization of ray-concavity on a compact convex set `P`: `f` is ray-concave on
`P` iff `f` is concave on `segment ℝ (rayEntry P v) (rayExit P v)` for all `v ∈ P \ {0}`. -/
theorem isRayConcaveOn_iff_concaveOn_segment (hP : IsCompact P) (hconv : Convex ℝ P) {f : E → ℝ} :
    IsRayConcaveOn P f ↔
      ∀ v ∈ P, v ≠ 0 → ConcaveOn ℝ (segment ℝ (rayEntry P v) (rayExit P v)) f := by
  rw [isRayConcaveOn_def]
  constructor
  · intro hf v hvP hv
    rw [← raySet_inter_eq_segment hP hconv hv ⟨1, one_mem_rayScalarSet hvP⟩]
    exact hf v hvP
  · intro hf x hxP
    by_cases hx : x = 0
    · subst hx
      have hsub : raySet (0 : E) ∩ P = {(0 : E)} := by
        ext w; simp only [mem_inter_iff, mem_raySet_iff, smul_zero, mem_singleton_iff]
        exact ⟨fun ⟨⟨_, _, hw⟩, _⟩ ↦ hw, fun hw ↦ ⟨⟨0, le_rfl, hw⟩, hw ▸ hxP⟩⟩
      rw [hsub]
      exact concaveOn_singleton_real f 0
    · rw [raySet_inter_eq_segment hP hconv hx ⟨1, one_mem_rayScalarSet hxP⟩]
      exact hf x hxP hx

/-- Equivalent formulation of ray-concavity quantifying over all `v ≠ 0` whose ray meets `P`. -/
theorem isRayConcaveOn_iff_forall_rayScalarSet_nonempty (hP : IsCompact P) (hconv : Convex ℝ P)
    {f : E → ℝ} :
    IsRayConcaveOn P f ↔
      ∀ v : E, v ≠ 0 → (rayScalarSet P v).Nonempty →
        ConcaveOn ℝ (segment ℝ (rayEntry P v) (rayExit P v)) f := by
  rw [isRayConcaveOn_iff_concaveOn_segment hP hconv]
  refine ⟨fun hf v hv hne ↦ ?_, fun hf v hvP hv ↦ hf v hv ⟨1, one_mem_rayScalarSet hvP⟩⟩
  have hex := rayExitScalar_mem hP hv hne
  have hbdb : BddBelow (rayScalarSet P v) := ⟨0, fun _ h ↦ h.1⟩
  by_cases h0 : rayExitScalar P v = 0
  · have hent : rayEntryScalar P v = 0 :=
      le_antisymm ((csInf_le hbdb hex).trans_eq h0) (le_csInf hne fun _ h ↦ h.1)
    rw [rayEntry_def, rayExit_def, h0, hent, zero_smul, segment_same]
    exact concaveOn_singleton_real f 0
  · have hpos : 0 < rayExitScalar P v := lt_of_le_of_ne hex.1 (Ne.symm h0)
    have htv_ne : rayExit P v ≠ 0 := smul_ne_zero hpos.ne' hv
    have hent_eq : rayEntry P (rayExit P v) = rayEntry P v := by
      rw [rayExit_def]; exact rayEntry_smul_pos hP hv hne hpos
    have hex_eq : rayExit P (rayExit P v) = rayExit P v := by
      nth_rw 2 [rayExit_def]; exact rayExit_smul_pos hP hv hne hpos
    simpa only [hent_eq, hex_eq] using hf (rayExit P v) hex.2 htv_ne

end RayAttainment

end Papers.arxiv_2105_03532
