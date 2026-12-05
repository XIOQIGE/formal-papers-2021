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

public import Papers.arxiv_2105_03532.Defs

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Conical Facet Regions, Explicit Ray Formulas, and Continuity

Structural properties of the conical facet region subdivision `fullDimRegions P` of a convex
polytope `P` with nonempty interior, normalized in- and out-hyperplane vectors, explicit ray
formulas on each region, finite closed covering of `P`, and continuity of `rayEntryScalar`,
`rayExitScalar`, `rayEntry`, `rayExit`, and `raySecant`.

## Main declarations

* `Papers.arxiv_2105_03532.IsOutHyperplaneVec.unique`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.unique`,
  `Papers.arxiv_2105_03532.zero_notMem_interior_regionOrigin`,
  `Papers.arxiv_2105_03532.existsUnique_isOutHyperplaneVec_of_interior_regionOrigin`,
  `Papers.arxiv_2105_03532.existsUnique_isInHyperplaneVec_of_interior_regionPair`,
  `Papers.arxiv_2105_03532.existsUnique_isOutHyperplaneVec_of_interior_regionPair`.
* `Papers.arxiv_2105_03532.IsOutHyperplaneVec.inner_pos_of_mem_rayExit`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.rayExitScalar_eq_inv_inner`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.rayExit_eq_inv_inner_smul`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.inner_pos_of_mem_rayEntry`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.rayEntryScalar_eq_inv_inner`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.rayEntry_eq_inv_inner_smul`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.inner_lt_one_of_mem_interior`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.one_lt_inner_of_mem_interior`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.zero_notMem`,
  `Papers.arxiv_2105_03532.one_sub_rayWeight_eq_inner_of_zero_mem`,
  `Papers.arxiv_2105_03532.rayWeight_eq_one_sub_inner_of_zero_mem`,
  `Papers.arxiv_2105_03532.raySecant_eq_of_mem_regionOrigin`,
  `Papers.arxiv_2105_03532.rayWeight_div_add_one_sub_div_eq_one`,
  `Papers.arxiv_2105_03532.inner_lt_one_lt_inner_of_mem_interior`,
  `Papers.arxiv_2105_03532.rayWeight_eq_of_mem_regionPair_of_mem_interior`,
  `Papers.arxiv_2105_03532.raySecant_eq_of_mem_regionPair`.
* `Papers.arxiv_2105_03532.IsOutHyperplaneVec.rayCone_eq_polyhedron`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.rayCone_eq_polyhedron`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.isConvexPolyhedron_rayCone`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.isClosed_rayCone`,
  `Papers.arxiv_2105_03532.IsOutHyperplaneVec.convex_rayCone`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.isConvexPolyhedron_rayCone`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.isClosed_rayCone`,
  `Papers.arxiv_2105_03532.IsInHyperplaneVec.convex_rayCone`,
  `Papers.arxiv_2105_03532.regionOrigin_eq_rayCone_inter`,
  `Papers.arxiv_2105_03532.regionPair_eq_rayCone_inter`,
  `Papers.arxiv_2105_03532.subset_of_mem_fullDimRegions`,
  `Papers.arxiv_2105_03532.nonempty_of_mem_fullDimRegions`,
  `Papers.arxiv_2105_03532.isPolytope_of_mem_fullDimRegions`,
  `Papers.arxiv_2105_03532.isClosed_of_mem_fullDimRegions`,
  `Papers.arxiv_2105_03532.convex_of_mem_fullDimRegions`,
  `Papers.arxiv_2105_03532.ne_of_interior_regionPair_nonempty`,
  `Papers.arxiv_2105_03532.interior_regionPair_swap_eq_empty`.
* `Papers.arxiv_2105_03532.finite_fullDimRegions`,
  `Papers.arxiv_2105_03532.biUnion_fullDimRegions_eq`,
  `Papers.arxiv_2105_03532.continuousOn_rayExitScalar`,
  `Papers.arxiv_2105_03532.continuousOn_rayEntryScalar`,
  `Papers.arxiv_2105_03532.continuousOn_rayExit`,
  `Papers.arxiv_2105_03532.continuousOn_rayEntry`,
  `Papers.arxiv_2105_03532.exists_pos_le_norm_rayExit_of_zero_mem`,
  `Papers.arxiv_2105_03532.continuousOn_raySecant`.

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`):
* Section 3, continuity remark (line 172) and continuity of `raySecant` (line 669):
  `continuousOn_rayEntryScalar`, `continuousOn_rayExitScalar`, `continuousOn_rayEntry`,
  `continuousOn_rayExit`, `continuousOn_raySecant`.
* Section 3, Definition 4 (`\label{def:regions}`, lines 207–221) and polyhedral subdivision
  (lines 223–249, Eq. `(2)` `\label{eq:bijascones}`): `finite_fullDimRegions`,
  `biUnion_fullDimRegions_eq`, `regionOrigin_eq_rayCone_inter`, `regionPair_eq_rayCone_inter`,
  `isPolytope_of_mem_fullDimRegions`, `interior_regionPair_swap_eq_empty` (recording the sharp
  boundary behavior of line 225: when $B_{12} \in \mathcal{B}$ is full-dimensional, the swapped
  region satisfies $B_{21} \subseteq F_1 \cap F_2$ and $\mathrm{int}(B_{21}) = \emptyset$).
* Section 3, Remark 2 (`\label{vpm}`, lines 250–263, Eq. `(3)` `\label{eq:relAlphaHiperplanes}`):
  `existsUnique_isOutHyperplaneVec_of_interior_regionOrigin`,
  `existsUnique_isInHyperplaneVec_of_interior_regionPair`,
  `existsUnique_isOutHyperplaneVec_of_interior_regionPair`,
  `IsOutHyperplaneVec.rayExit_eq_inv_inner_smul`,
  `IsInHyperplaneVec.rayEntry_eq_inv_inner_smul`,
  `one_sub_rayWeight_eq_inner_of_zero_mem`,
  `rayWeight_div_add_one_sub_div_eq_one`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology
open scoped RealInnerProductSpace

/-! ### 1. Unique Normalized Hyperplane Vectors -/

section UniqueHyperplanes

private lemma affineDim_eq_finrank_of_nonempty_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hint : (interior P).Nonempty) :
    Convex.affineDim P = Module.finrank ℝ E := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hle := Convex.affineDim_mono
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset))
  rw [Convex.affineDim_closedBall_eq_finrank x₀ (half_pos hr)] at hle
  exact le_antisymm (Submodule.finrank_le _) hle

private lemma vectorSpan_facet_eq_ker_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {a : E} (ha : F = {x ∈ P | ⟪a, x⟫ = 1}) :
    vectorSpan ℝ F = LinearMap.ker (innerSL ℝ a).toLinearMap := by
  rw [Convex.isFacet_iff] at hF
  obtain ⟨q₀, hq₀F⟩ := hF.2.1
  have hq₀a : ⟪a, q₀⟫ = 1 := by rw [ha] at hq₀F; exact hq₀F.2
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ a).toLinearMap
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hq0 := LinearMap.congr_fun h0 q₀; change ⟪a, q₀⟫ = 0 at hq0; linarith
  have hle : vectorSpan ℝ F ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [ha] at hx hy; change ⟪a, x - y⟫ = 0; rw [inner_sub_right, hx.2, hy.2, sub_self]
  have hfin := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
  have hdimP := affineDim_eq_finrank_of_nonempty_interior hint
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := hF.2.2.2
  rw [Convex.affineDim_def, hdimP, ← hfin] at h1
  exact Nat.add_right_cancel h1

private lemma hyperplaneVec_unique {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {a b : E} (ha : F = {x ∈ P | ⟪a, x⟫ = 1}) (hb : F = {x ∈ P | ⟪b, x⟫ = 1}) :
    a = b := by
  obtain ⟨q₀, hq₀F⟩ := (Convex.isFacet_iff.mp hF).2.1
  have hq₀a : ⟪a, q₀⟫ = 1 := by rw [ha] at hq₀F; exact hq₀F.2
  have hq₀b : ⟪b, q₀⟫ = 1 := by rw [hb] at hq₀F; exact hq₀F.2
  have heq_a := vectorSpan_facet_eq_ker_innerSL hint hF ha
  have heq_b := vectorSpan_facet_eq_ker_innerSL hint hF hb
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw_a : w - ⟪a, w⟫ • q₀ ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := by
    change ⟪a, w - ⟪a, w⟫ • q₀⟫ = 0; rw [inner_sub_right, inner_smul_right, hq₀a, mul_one, sub_self]
  have hw_b : w - ⟪a, w⟫ • q₀ ∈ LinearMap.ker (innerSL ℝ b).toLinearMap :=
    heq_b ▸ heq_a ▸ hw_a
  change ⟪b, w - ⟪a, w⟫ • q₀⟫ = 0 at hw_b
  rw [inner_sub_right, inner_smul_right, hq₀b, mul_one, sub_eq_zero] at hw_b
  exact hw_b.symm

/-- Uniqueness of the normalized out-hyperplane vector `a` for a facet `F` of a set `P` with
nonempty interior. -/
theorem IsOutHyperplaneVec.unique {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} {a b : E} (ha : IsOutHyperplaneVec P F a) (hb : IsOutHyperplaneVec P F b)
    (hint : (interior P).Nonempty) : a = b := by
  rw [isOutHyperplaneVec_def] at ha hb
  exact hyperplaneVec_unique hint ha.1 ha.2.2 hb.2.2

/-- Uniqueness of the normalized in-hyperplane vector `a` for a facet `F` of a set `P` with
nonempty interior. -/
theorem IsInHyperplaneVec.unique {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} {a b : E} (ha : IsInHyperplaneVec P F a) (hb : IsInHyperplaneVec P F b)
    (hint : (interior P).Nonempty) : a = b := by
  rw [isInHyperplaneVec_def] at ha hb
  exact hyperplaneVec_unique hint ha.1 ha.2.2 hb.2.2

private lemma exists_inner_supporting_of_isFacet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hF : Convex.IsFacet P F) :
    ∃ (u : E) (c : ℝ), u ≠ 0 ∧ (∀ x ∈ P, ⟪u, x⟫ ≤ c) ∧ F = {x ∈ P | ⟪u, x⟫ = c} := by
  have hF' := Convex.isFacet_iff.mp hF
  obtain ⟨l, hFl⟩ := (Convex.isFace_iff.mp hF'.1) hF'.2.1
  obtain ⟨q₀, hq₀F⟩ := hF'.2.1
  have hq₀_pair : q₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l q₀ := by rwa [hFl] at hq₀F
  let u : E := (InnerProductSpace.toDual ℝ E).symm l
  have hu_apply (x : E) : ⟪u, x⟫ = l x := InnerProductSpace.toDual_symm_apply
  refine ⟨u, l q₀, fun hu0 ↦ hF'.2.2.1 ?_, fun x hx ↦ (hu_apply x).symm ▸ hq₀_pair.2 x hx, ?_⟩
  · rw [hFl]; ext x; refine ⟨fun hx ↦ hx.1, fun hxP ↦ ⟨hxP, fun y _ ↦ ?_⟩⟩
    rw [← hu_apply y, ← hu_apply x, hu0, inner_zero_left, inner_zero_left]
  · rw [hFl]; ext x; simp only [mem_ofPred_eq, hu_apply]
    exact and_congr_right fun hxP ↦ ⟨fun hmax ↦ le_antisymm (hq₀_pair.2 x hxP) (hmax q₀ hq₀_pair.1),
      fun heq y hyP ↦ heq ▸ hq₀_pair.2 y hyP⟩

private lemma inner_lt_of_ne_zero_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {u : E} {c : ℝ} (hu : u ≠ 0) (hle : ∀ x ∈ P, ⟪u, x⟫ ≤ c)
    {v : E} (hv : v ∈ interior P) : ⟪u, v⟫ < c := by
  refine lt_of_le_of_ne (hle v (interior_subset hv)) fun heq ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
  let t : ℝ := r / (2 * ‖u‖)
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have htp : 0 < t := div_pos hr (by positivity)
  have hmem : v + t • u ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le]
    have hmul : t * ‖u‖ = r / 2 := by dsimp [t]; field_simp [hup.ne']
    linarith
  have h1 := hle (v + t • u) hmem
  rw [inner_add_right, inner_smul_right, heq, real_inner_self_eq_norm_sq] at h1
  nlinarith [mul_pos htp (sq_pos_of_pos hup)]

private lemma one_lt_rayExitScalar_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) {v : E} (hvint : v ∈ interior P) (hv : v ≠ 0) :
    1 < rayExitScalar P v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hvint
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ε : ℝ := r / (2 * ‖v‖)
  have hεp : 0 < ε := div_pos hr (by positivity)
  have hmem : (1 + ε) • v ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hεp.le]
    have hmul : ε * ‖v‖ = r / 2 := by dsimp [ε]; field_simp [hvp.ne']
    linarith
  have hle : 1 + ε ≤ rayExitScalar P v :=
    le_csSup (isCompact_rayScalarSet hP.isCompact hv).bddAbove ⟨by linarith, hmem⟩
  linarith

private lemma rayEntryScalar_lt_one_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {v : E} (hvint : v ∈ interior P) (hv : v ≠ 0) :
    rayEntryScalar P v < 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hvint
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ε : ℝ := min (1 / 2) (r / (2 * ‖v‖))
  have hεp : 0 < ε := lt_min (by norm_num) (div_pos hr (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hmem : (1 - ε) • v ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_smul, one_smul, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_of_nonneg hεp.le]
    have hmul : ε * ‖v‖ ≤ r / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hvp.le).trans_eq (by field_simp [hvp.ne'])
    linarith
  have hle : rayEntryScalar P v ≤ 1 - ε :=
    csInf_le (s := rayScalarSet P v) ⟨0, fun _ h ↦ h.1⟩ ⟨by linarith, hmem⟩
  linarith

/-- The origin `0` never belongs to `interior (regionOrigin P F)` for any facet `F` of a polytope
`P`. -/
theorem zero_notMem_interior_regionOrigin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} (hP : Convex.IsPolytope P) (hF : Convex.IsFacet P F) :
    (0 : E) ∉ interior (regionOrigin P F) := by
  intro h0int
  have h0Pint : (0 : E) ∈ interior P :=
    interior_mono (fun _ hv ↦ (mem_regionOrigin_iff.mp hv).1) h0int
  have hF' := Convex.isFacet_iff.mp hF
  have h0notF : (0 : E) ∉ F := fun h0F ↦
    hF'.2.2.1 ((Convex.isFace_iff.mp hF'.1).eq_of_mem_intrinsicInterior
      h0F (interior_subset_intrinsicInterior h0Pint))
  obtain ⟨v₀, hv₀F⟩ := hF'.2.1
  have hv₀ne : v₀ ≠ 0 := fun h ↦ h0notF (h ▸ hv₀F)
  have htend : Tendsto (fun t : ℝ ↦ (-t) • v₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (-t) • v₀) := continuous_neg.smul continuous_const
    simpa [neg_zero, zero_smul] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨ε, hεpos, hεB⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp h0int))).exists
  replace hεpos : 0 < ε := hεpos
  have hwne : (-ε) • v₀ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hεpos.ne') hv₀ne
  obtain ⟨hwP, hcase⟩ := mem_regionOrigin_iff.mp hεB
  have hwF : rayExit P ((-ε) • v₀) ∈ F := (hcase.resolve_left hwne).2
  have hαpos : 0 < rayExitScalar P ((-ε) • v₀) := rayExitScalar_pos hP.isCompact hwP hwne
  let s : ℝ := rayExitScalar P ((-ε) • v₀) * ε
  have hspos : 0 < s := mul_pos hαpos hεpos
  have hsF : (-s) • v₀ ∈ F := by
    rwa [rayExit_def, smul_smul, show rayExitScalar P ((-ε) • v₀) * -ε = -s by dsimp [s]; ring]
      at hwF
  have hcomb : (s / (1 + s)) • v₀ + (1 / (1 + s)) • ((-s) • v₀) = 0 := by
    rw [smul_smul, ← add_smul, show s / (1 + s) + 1 / (1 + s) * (-s) = 0 by field_simp; ring,
      zero_smul]
  exact h0notF (hcomb ▸ (hF'.1.convex hP.convex) hv₀F hsF (div_nonneg hspos.le (by linarith))
    (div_nonneg zero_le_one (by linarith)) (by field_simp; ring))

private lemma fiber_eq_rescale_of_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P F : Set E} {u : E} {c : ℝ} (hc : c ≠ 0) (hFeq : F = {x ∈ P | ⟪u, x⟫ = c}) :
    F = {x ∈ P | ⟪c⁻¹ • u, x⟫ = 1} := by
  rw [hFeq]; ext x; refine and_congr_right fun _ ↦ ?_
  rw [inner_smul_left, conj_trivial]
  exact ⟨fun h ↦ by rw [h, inv_mul_cancel₀ hc], fun h ↦ by
    calc ⟪u, x⟫ = c * (c⁻¹ * ⟪u, x⟫) := by field_simp [hc]
      _ = c := by rw [h, mul_one]⟩

private lemma isInHyperplaneVec_of_neg_inner_supporting {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P F : Set E} (hF : Convex.IsFacet P F) {u : E} {c : ℝ}
    (hc : c < 0) (hle : ∀ x ∈ P, ⟪u, x⟫ ≤ c) (hFeq : F = {x ∈ P | ⟪u, x⟫ = c}) :
    IsInHyperplaneVec P F (c⁻¹ • u) := by
  rw [isInHyperplaneVec_def]
  refine ⟨hF, fun x hxP ↦ ?_, fiber_eq_rescale_of_ne_zero hc.ne hFeq⟩
  rw [inner_smul_left, conj_trivial]
  calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne).symm
    _ ≤ c⁻¹ * ⟪u, x⟫ := mul_le_mul_of_nonpos_left (hle x hxP) (inv_nonpos.mpr hc.le)

private lemma isOutHyperplaneVec_of_pos_inner_supporting {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P F : Set E} (hF : Convex.IsFacet P F) {u : E} {c : ℝ}
    (hc : 0 < c) (hle : ∀ x ∈ P, ⟪u, x⟫ ≤ c) (hFeq : F = {x ∈ P | ⟪u, x⟫ = c}) :
    IsOutHyperplaneVec P F (c⁻¹ • u) := by
  rw [isOutHyperplaneVec_def]
  refine ⟨hF, fun x hxP ↦ ?_, fiber_eq_rescale_of_ne_zero hc.ne' hFeq⟩
  rw [inner_smul_left, conj_trivial]
  calc c⁻¹ * ⟪u, x⟫ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (hle x hxP) (inv_nonneg.mpr hc.le)
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-- Existence and uniqueness of the normalized out-hyperplane vector for a facet `F` when `0 ∈ P`
and `interior (regionOrigin P F)` is nonempty. -/
theorem existsUnique_isOutHyperplaneVec_of_interior_regionOrigin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) {F : Set E}
    (hF : Convex.IsFacet P F) (hB : (interior (regionOrigin P F)).Nonempty) :
    ∃! a : E, IsOutHyperplaneVec P F a := by
  have hintP : (interior P).Nonempty :=
    hB.mono (interior_mono fun _ hv ↦ (mem_regionOrigin_iff.mp hv).1)
  obtain ⟨u, c, hu, hle, hFeq⟩ := exists_inner_supporting_of_isFacet hF
  have hc0 : 0 ≤ c := by simpa using hle 0 h0
  have hne0 : c ≠ 0 := by
    intro hceq; subst hceq
    have hBF : regionOrigin P F ⊆ F := fun v hvB ↦ by
      obtain ⟨hvP, rfl | ⟨hvne, hvF⟩⟩ := mem_regionOrigin_iff.mp hvB
      · rw [hFeq]; exact ⟨h0, by simp⟩
      · rw [hFeq] at hvF ⊢
        have huv : ⟪u, rayExit P v⟫ = 0 := hvF.2
        rw [rayExit_def, inner_smul_right] at huv
        exact ⟨hvP, (mul_eq_zero.mp huv).resolve_left
          (rayExitScalar_pos hP.isCompact hvP hvne).ne'⟩
    obtain ⟨w, hwB⟩ := hB
    have hwF : w ∈ interior F := interior_mono hBF hwB
    have hlt := inner_lt_of_ne_zero_of_mem_interior hu hle
      (interior_mono (Convex.isFacet_iff.mp hF).1.subset hwF)
    have heq : ⟪u, w⟫ = 0 := by rw [hFeq] at hwF; exact (interior_subset hwF).2
    linarith
  have ha := isOutHyperplaneVec_of_pos_inner_supporting hF
    (lt_of_le_of_ne hc0 hne0.symm) hle hFeq
  exact ⟨c⁻¹ • u, ha, fun b hb ↦ hb.unique ha hintP⟩

/-- Existence and uniqueness of the normalized in-hyperplane vector for facet `F₁` when `0 ∉ P`
and `interior (regionPair P F₁ F₂)` is nonempty. -/
theorem existsUnique_isInHyperplaneVec_of_interior_regionPair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (h0 : (0 : E) ∉ P) {F₁ F₂ : Set E}
    (hF₁ : Convex.IsFacet P F₁) (hB : (interior (regionPair P F₁ F₂)).Nonempty) :
    ∃! a : E, IsInHyperplaneVec P F₁ a := by
  have hintP : (interior P).Nonempty :=
    hB.mono (interior_mono fun _ hv ↦ (mem_regionPair_iff.mp hv).1)
  obtain ⟨u, c, hu, hle, hFeq⟩ := exists_inner_supporting_of_isFacet hF₁
  obtain ⟨v, hvint⟩ := hB
  obtain ⟨hvP, hvne, hvF₁, -⟩ := mem_regionPair_iff.mp (interior_subset hvint)
  have hvPint : v ∈ interior P := interior_mono (fun _ hw ↦ (mem_regionPair_iff.mp hw).1) hvint
  have hlt_c := inner_lt_of_ne_zero_of_mem_interior hu hle hvPint
  have hα_pos := rayEntryScalar_pos_of_zero_notMem hP.isCompact h0 hvP
  have hα_lt := rayEntryScalar_lt_one_of_mem_interior hvPint hvne
  have heq_c : rayEntryScalar P v * ⟪u, v⟫ = c := by
    rw [hFeq] at hvF₁; simpa [rayEntry_def, inner_smul_right] using hvF₁.2
  have ha := isInHyperplaneVec_of_neg_inner_supporting hF₁ (by nlinarith) hle hFeq
  exact ⟨c⁻¹ • u, ha, fun b hb ↦ hb.unique ha hintP⟩

/-- Existence and uniqueness of the normalized out-hyperplane vector for facet `F₂` when
`interior (regionPair P F₁ F₂)` is nonempty. -/
theorem existsUnique_isOutHyperplaneVec_of_interior_regionPair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) {F₁ F₂ : Set E}
    (hF₂ : Convex.IsFacet P F₂) (hB : (interior (regionPair P F₁ F₂)).Nonempty) :
    ∃! a : E, IsOutHyperplaneVec P F₂ a := by
  have hintP : (interior P).Nonempty :=
    hB.mono (interior_mono fun _ hv ↦ (mem_regionPair_iff.mp hv).1)
  obtain ⟨u, c, hu, hle, hFeq⟩ := exists_inner_supporting_of_isFacet hF₂
  obtain ⟨v, hvint⟩ := hB
  obtain ⟨-, hvne, -, hvF₂⟩ := mem_regionPair_iff.mp (interior_subset hvint)
  have hvPint : v ∈ interior P := interior_mono (fun _ hw ↦ (mem_regionPair_iff.mp hw).1) hvint
  have hlt_c := inner_lt_of_ne_zero_of_mem_interior hu hle hvPint
  have hα_gt := one_lt_rayExitScalar_of_mem_interior hP hvPint hvne
  have heq_c : rayExitScalar P v * ⟪u, v⟫ = c := by
    rw [hFeq] at hvF₂; simpa [rayExit_def, inner_smul_right] using hvF₂.2
  have ha := isOutHyperplaneVec_of_pos_inner_supporting hF₂ (by nlinarith) hle hFeq
  exact ⟨c⁻¹ • u, ha, fun b hb ↦ hb.unique ha hintP⟩

end UniqueHyperplanes

/-! ### 2. Explicit Ray Formulas and Weight Relation -/

section ExplicitRayFormulas

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `a` is an out-hyperplane vector for `F` and `rayExit P v ∈ F`, `0 < ⟪a, v⟫`. -/
theorem IsOutHyperplaneVec.inner_pos_of_mem_rayExit {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hvF : rayExit P v ∈ F) : 0 < ⟪a, v⟫ := by
  rw [isOutHyperplaneVec_def] at ha; rw [ha.2.2] at hvF
  have hmul : rayExitScalar P v * ⟪a, v⟫ = 1 := by
    simpa [rayExit_def, inner_smul_right] using hvF.2
  have hnn : 0 ≤ rayExitScalar P v := Real.sSup_nonneg fun _ h ↦ h.1
  nlinarith

/-- Explicit formula `rayExitScalar P v = ⟪a, v⟫⁻¹` when `rayExit P v ∈ F`. -/
theorem IsOutHyperplaneVec.rayExitScalar_eq_inv_inner {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hvF : rayExit P v ∈ F) :
    rayExitScalar P v = ⟪a, v⟫⁻¹ := by
  rw [isOutHyperplaneVec_def] at ha; rw [ha.2.2] at hvF
  exact eq_inv_of_mul_eq_one_left (by simpa [rayExit_def, inner_smul_right] using hvF.2)

/-- Explicit formula `rayExit P v = ⟪a, v⟫⁻¹ • v` when `rayExit P v ∈ F`. -/
theorem IsOutHyperplaneVec.rayExit_eq_inv_inner_smul {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hvF : rayExit P v ∈ F) :
    rayExit P v = ⟪a, v⟫⁻¹ • v := by
  rw [rayExit_def, ha.rayExitScalar_eq_inv_inner hvF]

/-- When `a` is an in-hyperplane vector for `F` and `rayEntry P v ∈ F`, `0 < ⟪a, v⟫`. -/
theorem IsInHyperplaneVec.inner_pos_of_mem_rayEntry {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) {v : E} (hvF : rayEntry P v ∈ F) : 0 < ⟪a, v⟫ := by
  rw [isInHyperplaneVec_def] at ha; rw [ha.2.2] at hvF
  have hmul : rayEntryScalar P v * ⟪a, v⟫ = 1 := by
    simpa [rayEntry_def, inner_smul_right] using hvF.2
  have hnn : 0 ≤ rayEntryScalar P v := Real.sInf_nonneg fun _ h ↦ h.1
  nlinarith

/-- Explicit formula `rayEntryScalar P v = ⟪a, v⟫⁻¹` when `rayEntry P v ∈ F`. -/
theorem IsInHyperplaneVec.rayEntryScalar_eq_inv_inner {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) {v : E} (hvF : rayEntry P v ∈ F) :
    rayEntryScalar P v = ⟪a, v⟫⁻¹ := by
  rw [isInHyperplaneVec_def] at ha; rw [ha.2.2] at hvF
  exact eq_inv_of_mul_eq_one_left (by simpa [rayEntry_def, inner_smul_right] using hvF.2)

/-- Explicit formula `rayEntry P v = ⟪a, v⟫⁻¹ • v` when `rayEntry P v ∈ F`. -/
theorem IsInHyperplaneVec.rayEntry_eq_inv_inner_smul {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) {v : E} (hvF : rayEntry P v ∈ F) :
    rayEntry P v = ⟪a, v⟫⁻¹ • v := by
  rw [rayEntry_def, ha.rayEntryScalar_eq_inv_inner hvF]

/-- An in-hyperplane vector precludes `0 ∈ P`. -/
theorem IsInHyperplaneVec.zero_notMem {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) : (0 : E) ∉ P := fun h0 ↦ by
  rw [isInHyperplaneVec_def] at ha
  have := ha.2.1 0 h0
  rw [inner_zero_right] at this
  linarith

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict interior bound `⟪a, v⟫ < 1` for an out-hyperplane vector `a`. -/
theorem IsOutHyperplaneVec.inner_lt_one_of_mem_interior {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hv : v ∈ interior P) : ⟪a, v⟫ < 1 := by
  rw [isOutHyperplaneVec_def] at ha
  obtain ⟨q₀, hq₀⟩ := ha.1.2.1
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [ha.2.2] at hq₀; have hq1 := hq₀.2; rw [h, inner_zero_left] at hq1; norm_num at hq1
  exact inner_lt_of_ne_zero_of_mem_interior ha0 ha.2.1 hv

/-- Strict interior bound `1 < ⟪a, v⟫` for an in-hyperplane vector `a`. -/
theorem IsInHyperplaneVec.one_lt_inner_of_mem_interior {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) {v : E} (hv : v ∈ interior P) : 1 < ⟪a, v⟫ := by
  rw [isInHyperplaneVec_def] at ha
  obtain ⟨q₀, hq₀⟩ := ha.1.2.1
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [ha.2.2] at hq₀; have hq1 := hq₀.2; rw [h, inner_zero_left] at hq1; norm_num at hq1
  have hneg_le : ∀ x ∈ P, ⟪-a, x⟫ ≤ -1 := fun x hx ↦ by
    rw [inner_neg_left]; linarith [ha.2.1 x hx]
  have hlt := inner_lt_of_ne_zero_of_mem_interior (neg_ne_zero.mpr ha0) hneg_le hv
  rw [inner_neg_left] at hlt; linarith

/-- Simultaneous strict interior bounds `⟪aOut, v⟫ < 1` and `1 < ⟪aIn, v⟫`. -/
theorem inner_lt_one_lt_inner_of_mem_interior {P F₁ F₂ : Set E} {aIn aOut : E}
    (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {v : E} (hv : v ∈ interior P) : ⟪aOut, v⟫ < 1 ∧ 1 < ⟪aIn, v⟫ :=
  ⟨haOut.inner_lt_one_of_mem_interior hv, haIn.one_lt_inner_of_mem_interior hv⟩

/-- When `0 ∈ P` and `v ∈ regionOrigin P F` is nonzero, `rayWeight P v = 1 - ⟪a, v⟫`. -/
theorem rayWeight_eq_one_sub_inner_of_zero_mem {P : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) {F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hvB : v ∈ regionOrigin P F) (hv : v ≠ 0) :
    rayWeight P v = 1 - ⟪a, v⟫ := by
  obtain ⟨hvP, hcase⟩ := mem_regionOrigin_iff.mp hvB
  have hvF : rayExit P v ∈ F := (hcase.resolve_left hv).2
  have hent0 := rayEntryScalar_eq_zero_of_zero_mem h0 v
  have hex_ge := one_le_rayExitScalar hP.isCompact hvP hv
  have hex_ne : rayExitScalar P v ≠ rayEntryScalar P v := by linarith
  have hinv := ha.rayExitScalar_eq_inv_inner hvF
  have hpos := ha.inner_pos_of_mem_rayExit hvF
  rw [rayWeight_def, ite_eq_right (fun h ↦ absurd h hex_ne), hent0, sub_zero, hinv]
  field_simp [hpos.ne']

/-- When `0 ∈ P` and `v ∈ regionOrigin P F` is nonzero, `1 - rayWeight P v = ⟪a, v⟫`. -/
theorem one_sub_rayWeight_eq_inner_of_zero_mem {P : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) {F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) {v : E} (hvB : v ∈ regionOrigin P F) (hv : v ≠ 0) :
    1 - rayWeight P v = ⟪a, v⟫ := by
  linarith [rayWeight_eq_one_sub_inner_of_zero_mem hP h0 ha hvB hv]

/-- Explicit formula `raySecant P f v = (1 - ⟪a, v⟫) * f 0 + ⟪a, v⟫ * f (⟪a, v⟫⁻¹ • v)`
on `regionOrigin P F` when `0 ∈ P`. -/
theorem raySecant_eq_of_mem_regionOrigin {P : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) {F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) (f : E → ℝ) {v : E} (hvB : v ∈ regionOrigin P F) :
    raySecant P f v = (1 - ⟪a, v⟫) * f 0 + ⟪a, v⟫ * f (⟪a, v⟫⁻¹ • v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · obtain ⟨-, hcase⟩ := mem_regionOrigin_iff.mp hvB
    rw [raySecant_of_ne_zero hv, rayEntry_eq_zero_of_zero_mem h0 v,
      ha.rayExit_eq_inv_inner_smul (hcase.resolve_left hv).2,
      rayWeight_eq_one_sub_inner_of_zero_mem hP h0 ha hvB hv,
      show 1 - (1 - ⟪a, v⟫) = ⟪a, v⟫ by ring]

/-- Hyperplane-weight identity `rayWeight P v / ⟪aIn, v⟫ + (1 - rayWeight P v) / ⟪aOut, v⟫ = 1`
on `regionPair P F₁ F₂`. -/
theorem rayWeight_div_add_one_sub_div_eq_one {P : Set E} (hP : Convex.IsPolytope P)
    {F₁ F₂ : Set E} {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn)
    (haOut : IsOutHyperplaneVec P F₂ aOut) {v : E} (hvB : v ∈ regionPair P F₁ F₂) :
    rayWeight P v / ⟪aIn, v⟫ + (1 - rayWeight P v) / ⟪aOut, v⟫ = 1 := by
  obtain ⟨hvP, hv, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  have hcomb := rayWeight_comb hP.isCompact hvP hv
  rw [rayEntry_def, rayExit_def, haIn.rayEntryScalar_eq_inv_inner hv₁,
    haOut.rayExitScalar_eq_inv_inner hv₂, smul_smul, smul_smul, ← add_smul] at hcomb
  simpa [div_eq_mul_inv] using smul_left_injective ℝ hv (hcomb.trans (one_smul ℝ v).symm)

/-- Explicit weight formula `rayWeight P v = (⟪aOut, v⟫⁻¹ - 1) / (⟪aOut, v⟫⁻¹ - ⟪aIn, v⟫⁻¹)` on
`regionPair P F₁ F₂ ∩ interior P`. -/
theorem rayWeight_eq_of_mem_regionPair_of_mem_interior {P F₁ F₂ : Set E} {aIn aOut : E}
    (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {v : E} (hvB : v ∈ regionPair P F₁ F₂) (hvint : v ∈ interior P) :
    rayWeight P v = (⟪aOut, v⟫⁻¹ - 1) / (⟪aOut, v⟫⁻¹ - ⟪aIn, v⟫⁻¹) := by
  obtain ⟨-, -, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  have hpos_out := haOut.inner_pos_of_mem_rayExit hv₂
  have hbd := inner_lt_one_lt_inner_of_mem_interior haIn haOut hvint
  have hne : ⟪aOut, v⟫⁻¹ ≠ ⟪aIn, v⟫⁻¹ := by
    have h1 : ⟪aIn, v⟫⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbd.2
    have h2 : 1 < ⟪aOut, v⟫⁻¹ := (one_lt_inv₀ hpos_out).mpr hbd.1
    linarith
  rw [rayWeight_def, haOut.rayExitScalar_eq_inv_inner hv₂,
    haIn.rayEntryScalar_eq_inv_inner hv₁, ite_eq_right (fun h ↦ absurd h hne)]

/-- Explicit `raySecant` formula on `regionPair P F₁ F₂`. -/
theorem raySecant_eq_of_mem_regionPair {P F₁ F₂ : Set E} {aIn aOut : E}
    (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    (f : E → ℝ) {v : E} (hvB : v ∈ regionPair P F₁ F₂) :
    raySecant P f v =
      rayWeight P v * f (⟪aIn, v⟫⁻¹ • v) + (1 - rayWeight P v) * f (⟪aOut, v⟫⁻¹ • v) := by
  obtain ⟨-, hv, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  rw [raySecant_of_ne_zero hv, haIn.rayEntry_eq_inv_inner_smul hv₁,
    haOut.rayExit_eq_inv_inner_smul hv₂]

end Normed

end ExplicitRayFormulas

/-! ### 3. Conical Polyhedral Structure and Eq. (2) -/

section ConicalStructure

section BasicRegions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Every full-dimensional region `B ∈ fullDimRegions P` is contained in `P`. -/
theorem subset_of_mem_fullDimRegions {P B : Set E} (hB : B ∈ fullDimRegions P) : B ⊆ P := by
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨_, F, _, rfl, _⟩ | ⟨_, F₁, F₂, _, _, rfl, _⟩
  · exact fun _ hv ↦ (mem_regionOrigin_iff.mp hv).1
  · exact fun _ hv ↦ (mem_regionPair_iff.mp hv).1

/-- Every full-dimensional region `B ∈ fullDimRegions P` is nonempty. -/
theorem nonempty_of_mem_fullDimRegions {P B : Set E} (hB : B ∈ fullDimRegions P) :
    B.Nonempty := by
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨_, _, _, _, hintB⟩ | ⟨_, _, _, _, _, _, hintB⟩
  · exact hintB.mono interior_subset
  · exact hintB.mono interior_subset

end BasicRegions

section NormedCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rayExit_eq_of_mem_facet_out {P F : Set E} {a : E}
    (hP : Convex.IsPolytope P) (ha : IsOutHyperplaneVec P F a) {y : E} (hyF : y ∈ F) :
    rayExit P y = y := by
  rw [isOutHyperplaneVec_def] at ha
  have hyP : y ∈ P := ha.1.1.subset hyF
  have hay : ⟪a, y⟫ = 1 := by rw [ha.2.2] at hyF; exact hyF.2
  have hyne : y ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at hay; norm_num at hay
  have hle1 : rayExitScalar P y ≤ 1 := by
    have := ha.2.1 (rayExit P y) (rayExit_mem hP.isCompact hyP hyne)
    rwa [rayExit_def, inner_smul_right, hay, mul_one] at this
  have heq1 : rayExitScalar P y = 1 := le_antisymm hle1 (one_le_rayExitScalar hP.isCompact hyP hyne)
  rw [rayExit_def, heq1, one_smul]

private lemma rayEntry_eq_of_mem_facet_in {P F : Set E} {a : E}
    (hP : Convex.IsPolytope P) (ha : IsInHyperplaneVec P F a) {y : E} (hyF : y ∈ F) :
    rayEntry P y = y := by
  rw [isInHyperplaneVec_def] at ha
  have hyP : y ∈ P := ha.1.1.subset hyF
  have hay : ⟪a, y⟫ = 1 := by rw [ha.2.2] at hyF; exact hyF.2
  have hyne : y ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at hay; norm_num at hay
  have h1le : 1 ≤ rayEntryScalar P y := by
    have := ha.2.1 (rayEntry P y) (rayEntry_mem hP.isCompact hyP hyne)
    rwa [rayEntry_def, inner_smul_right, hay, mul_one] at this
  have heq1 : rayEntryScalar P y = 1 := le_antisymm (rayEntryScalar_le_one hyP) h1le
  rw [rayEntry_def, heq1, one_smul]

/-- Conical characterization `regionOrigin P F = rayCone F ∩ P`. -/
theorem regionOrigin_eq_rayCone_inter {P : Set E} (hP : Convex.IsPolytope P)
    {F : Set E} {a : E} (ha : IsOutHyperplaneVec P F a) :
    regionOrigin P F = rayCone F ∩ P := by
  have ha' := ha; rw [isOutHyperplaneVec_def] at ha
  ext v; rw [mem_regionOrigin_iff, mem_inter_iff, mem_rayCone_iff]
  constructor
  · rintro ⟨hvP, rfl | ⟨_, hvF⟩⟩
    · obtain ⟨y₀, hy₀F⟩ := ha.1.2.1; exact ⟨⟨0, le_rfl, y₀, hy₀F, by simp⟩, hvP⟩
    · have hpos := ha'.inner_pos_of_mem_rayExit hvF
      exact ⟨⟨⟪a, v⟫, hpos.le, rayExit P v, hvF,
        by rw [ha'.rayExit_eq_inv_inner_smul hvF, smul_inv_smul₀ hpos.ne']⟩, hvP⟩
  · rintro ⟨⟨t, ht0, y, hyF, rfl⟩, htvP⟩
    refine ⟨htvP, ?_⟩
    by_cases htv0 : t • y = 0
    · exact Or.inl htv0
    · refine Or.inr ⟨htv0, ?_⟩
      have htpos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ htv0 (by simp [← h])
      have hay : ⟪a, y⟫ = 1 := by rw [ha.2.2] at hyF; exact hyF.2
      have hyne : y ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at hay; norm_num at hay
      rw [rayExit_smul_pos hP.isCompact hyne ⟨1, one_mem_rayScalarSet (ha.1.1.subset hyF)⟩ htpos,
        rayExit_eq_of_mem_facet_out hP ha' hyF]
      exact hyF

/-- Conical characterization `regionPair P F₁ F₂ = rayCone F₁ ∩ rayCone F₂ ∩ P`. -/
theorem regionPair_eq_rayCone_inter {P : Set E} (hP : Convex.IsPolytope P)
    {F₁ F₂ : Set E} {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn)
    (haOut : IsOutHyperplaneVec P F₂ aOut) :
    regionPair P F₁ F₂ = rayCone F₁ ∩ rayCone F₂ ∩ P := by
  have h0not : (0 : E) ∉ P := haIn.zero_notMem
  have haIn' := haIn; have haOut' := haOut
  rw [isInHyperplaneVec_def] at haIn; rw [isOutHyperplaneVec_def] at haOut
  ext v; rw [mem_regionPair_iff, mem_inter_iff, mem_inter_iff, mem_rayCone_iff, mem_rayCone_iff]
  constructor
  · rintro ⟨hvP, _, hv₁, hv₂⟩
    have hp₁ := haIn'.inner_pos_of_mem_rayEntry hv₁
    have hp₂ := haOut'.inner_pos_of_mem_rayExit hv₂
    refine ⟨⟨⟨⟪aIn, v⟫, hp₁.le, rayEntry P v, hv₁, ?_⟩,
      ⟨⟪aOut, v⟫, hp₂.le, rayExit P v, hv₂, ?_⟩⟩, hvP⟩
    · rw [haIn'.rayEntry_eq_inv_inner_smul hv₁, smul_inv_smul₀ hp₁.ne']
    · rw [haOut'.rayExit_eq_inv_inner_smul hv₂, smul_inv_smul₀ hp₂.ne']
  · rintro ⟨⟨⟨t₁, ht₁, y₁, hy₁F, rfl⟩, ⟨t₂, ht₂, y₂, hy₂F, hEq⟩⟩, hvP⟩
    have hvne : t₁ • y₁ ≠ 0 := fun h ↦ h0not (h ▸ hvP)
    refine ⟨hvP, hvne, ?_, ?_⟩
    · have ht₁pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h ↦ hvne (by simp [← h])
      have ha₁y : ⟪aIn, y₁⟫ = 1 := by rw [haIn.2.2] at hy₁F; exact hy₁F.2
      have hy₁ne : y₁ ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at ha₁y; norm_num at ha₁y
      rwa [rayEntry_smul_pos hP.isCompact hy₁ne
        ⟨1, one_mem_rayScalarSet (haIn.1.1.subset hy₁F)⟩ ht₁pos,
        rayEntry_eq_of_mem_facet_in hP haIn' hy₁F]
    · rw [hEq] at hvP ⊢
      have hvne₂ : t₂ • y₂ ≠ 0 := fun h ↦ h0not (h ▸ hvP)
      have ht₂pos : 0 < t₂ := lt_of_le_of_ne ht₂ fun h ↦ hvne₂ (by simp [← h])
      have ha₂y : ⟪aOut, y₂⟫ = 1 := by rw [haOut.2.2] at hy₂F; exact hy₂F.2
      have hy₂ne : y₂ ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at ha₂y; norm_num at ha₂y
      rwa [rayExit_smul_pos hP.isCompact hy₂ne
        ⟨1, one_mem_rayScalarSet (haOut.1.1.subset hy₂F)⟩ ht₂pos,
        rayExit_eq_of_mem_facet_out hP haOut' hy₂F]

/-- If `interior (regionPair P F₁ F₂)` is nonempty for a facet `F₁` of `P`, then `F₁ ≠ F₂`. -/
theorem ne_of_interior_regionPair_nonempty {P : Set E} (hP : Convex.IsPolytope P)
    {F₁ F₂ : Set E} (hF₁ : Convex.IsFacet P F₁)
    (hB : (interior (regionPair P F₁ F₂)).Nonempty) : F₁ ≠ F₂ := by
  rintro rfl
  obtain ⟨v, hvint⟩ := hB
  obtain ⟨hvP, hvne, hv₁, hv₂⟩ := mem_regionPair_iff.mp (interior_subset hvint)
  have hvPint : v ∈ interior P := interior_mono (fun _ hw ↦ (mem_regionPair_iff.mp hw).1) hvint
  have h1 := rayWeight_comb hP.isCompact hvP hvne
  have hw := rayWeight_mem_Icc hP.isCompact hvP hvne
  have hvF₁ : v ∈ F₁ :=
    h1 ▸ (hF₁.1.convex hP.convex) hv₁ hv₂ hw.1 (sub_nonneg.mpr hw.2) (add_sub_cancel _ _)
  exact hF₁.2.2.1 ((Convex.isFace_iff.mp hF₁.1).eq_of_mem_intrinsicInterior hvF₁
    (interior_subset_intrinsicInterior hvPint))

end NormedCones

section PolyhedralCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rayCone_eq_polyhedron_of_inner_eq_one {P F : Set E}
    (hP : Convex.IsPolytope P) (hFface : Convex.IsFace P F) (hFne : F.Nonempty)
    {a : E} (ha : ∀ x ∈ F, ⟪a, x⟫ = 1) :
    ∃ (n : ℕ) (l : Fin n → StrongDual ℝ E), rayCone F = {v : E | ∀ i, l i v ≤ 0} := by
  have hFcp := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hFne, hP.of_isFace hFface⟩
  obtain ⟨-, hFcomp, m, l, c, hFeq⟩ := Convex.isCompactPolyhedron_iff_exists_halfspace.mp hFcp
  have hFmem (y : E) : y ∈ F ↔ ∀ i : Fin m, l i y ≤ c i := by
    rw [hFeq, mem_iInter]
    exact forall_congr' fun i ↦ ContinuousLinearMap.mem_supportingHalfspace_iff
  let φ : Fin (m + 1) → StrongDual ℝ E :=
    Fin.cases (-(innerSL ℝ a)) (fun i ↦ l i - c i • innerSL ℝ a)
  refine ⟨m + 1, φ, ?_⟩
  ext v; rw [mem_rayCone_iff]
  simp only [mem_ofPred_eq, Fin.forall_fin_succ, φ, Fin.cases_zero, Fin.cases_succ,
    neg_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, neg_nonpos, sub_nonpos]
  constructor
  · rintro ⟨t, ht0, y, hyF, rfl⟩
    have hay : ⟪a, y⟫ = 1 := ha y hyF
    refine ⟨by rw [inner_smul_right, hay, mul_one]; exact ht0, fun i ↦ ?_⟩
    rw [map_smul, smul_eq_mul, inner_smul_right, hay, mul_one, mul_comm (c i) t]
    exact mul_le_mul_of_nonneg_left ((hFmem y).mp hyF i) ht0
  · rintro ⟨hav0, hli⟩
    rcases eq_or_lt_of_le hav0 with hav_eq | hav_pos
    · have hv0 : v = 0 := by
        obtain ⟨y₀, hy₀F⟩ := hFne
        have hray : ∀ t : ℝ, 0 < t → y₀ + t • v ∈ F := fun t ht ↦ (hFmem _).mpr fun i ↦ by
          have h1 := hli i; rw [← hav_eq, mul_zero] at h1; rw [map_add, map_smul, smul_eq_mul]
          linarith [(hFmem y₀).mp hy₀F i, mul_nonpos_of_nonneg_of_nonpos ht.le h1]
        obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hFcomp.isBounded
        by_contra hvne
        have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
        let t : ℝ := (max R 0 + ‖y₀‖ + 1) / ‖v‖
        have htp : 0 < t := div_pos (by positivity) hvp
        have hbd : ‖y₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
        have htri : ‖t • v‖ ≤ ‖y₀ + t • v‖ + ‖y₀‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (y₀ + t • v) y₀
        have htv : ‖t • v‖ = max R 0 + ‖y₀‖ + 1 := by
          rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
        linarith [le_max_left R 0]
      obtain ⟨y₀, hy₀F⟩ := hFne; exact ⟨0, le_rfl, y₀, hy₀F, by simp [hv0]⟩
    · refine ⟨⟪a, v⟫, hav_pos.le, ⟪a, v⟫⁻¹ • v, (hFmem _).mpr fun i ↦ ?_,
        by rw [smul_smul, mul_inv_cancel₀ hav_pos.ne', one_smul]⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hav_pos, mul_comm]; exact hli i

/-- Homogeneous polyhedral cone presentation of `rayCone F` for an out-hyperplane vector. -/
theorem IsOutHyperplaneVec.rayCone_eq_polyhedron {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) (hP : Convex.IsPolytope P) :
    ∃ (n : ℕ) (l : Fin n → StrongDual ℝ E), rayCone F = {v : E | ∀ i, l i v ≤ 0} := by
  rw [isOutHyperplaneVec_def] at ha
  exact rayCone_eq_polyhedron_of_inner_eq_one hP ha.1.1 ha.1.2.1 fun x hx ↦ by
    rw [ha.2.2] at hx; exact hx.2

/-- Homogeneous polyhedral cone presentation of `rayCone F` for an in-hyperplane vector. -/
theorem IsInHyperplaneVec.rayCone_eq_polyhedron {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) (hP : Convex.IsPolytope P) :
    ∃ (n : ℕ) (l : Fin n → StrongDual ℝ E), rayCone F = {v : E | ∀ i, l i v ≤ 0} := by
  rw [isInHyperplaneVec_def] at ha
  exact rayCone_eq_polyhedron_of_inner_eq_one hP ha.1.1 ha.1.2.1 fun x hx ↦ by
    rw [ha.2.2] at hx; exact hx.2

/-- `rayCone F` is a convex polyhedron when `F` has an out-hyperplane vector. -/
theorem IsOutHyperplaneVec.isConvexPolyhedron_rayCone {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) (hP : Convex.IsPolytope P) :
    TauCeti.IsConvexPolyhedron (rayCone F) := by
  obtain ⟨n, l, hEq⟩ := ha.rayCone_eq_polyhedron hP
  exact TauCeti.isConvexPolyhedron_iff.mpr ⟨n, fun i ↦ (l i).toContinuousAffineMap, hEq⟩

/-- `rayCone F` is closed when `F` has an out-hyperplane vector. -/
theorem IsOutHyperplaneVec.isClosed_rayCone {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) (hP : Convex.IsPolytope P) : IsClosed (rayCone F) :=
  (ha.isConvexPolyhedron_rayCone hP).isClosed

/-- `rayCone F` is convex when `F` has an out-hyperplane vector. -/
theorem IsOutHyperplaneVec.convex_rayCone {P F : Set E} {a : E}
    (ha : IsOutHyperplaneVec P F a) (hP : Convex.IsPolytope P) : Convex ℝ (rayCone F) :=
  (ha.isConvexPolyhedron_rayCone hP).convex

/-- `rayCone F` is a convex polyhedron when `F` has an in-hyperplane vector. -/
theorem IsInHyperplaneVec.isConvexPolyhedron_rayCone {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) (hP : Convex.IsPolytope P) :
    TauCeti.IsConvexPolyhedron (rayCone F) := by
  obtain ⟨n, l, hEq⟩ := ha.rayCone_eq_polyhedron hP
  exact TauCeti.isConvexPolyhedron_iff.mpr ⟨n, fun i ↦ (l i).toContinuousAffineMap, hEq⟩

/-- `rayCone F` is closed when `F` has an in-hyperplane vector. -/
theorem IsInHyperplaneVec.isClosed_rayCone {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) (hP : Convex.IsPolytope P) : IsClosed (rayCone F) :=
  (ha.isConvexPolyhedron_rayCone hP).isClosed

/-- `rayCone F` is convex when `F` has an in-hyperplane vector. -/
theorem IsInHyperplaneVec.convex_rayCone {P F : Set E} {a : E}
    (ha : IsInHyperplaneVec P F a) (hP : Convex.IsPolytope P) : Convex ℝ (rayCone F) :=
  (ha.isConvexPolyhedron_rayCone hP).convex

/-- Every full-dimensional region `B ∈ fullDimRegions P` is a convex polytope. -/
theorem isPolytope_of_mem_fullDimRegions {P : Set E} (hP : Convex.IsPolytope P)
    {B : Set E} (hB : B ∈ fullDimRegions P) : Convex.IsPolytope B := by
  have hBne := nonempty_of_mem_fullDimRegions hB
  have hPcp := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hBne.mono (subset_of_mem_fullDimRegions hB), hP⟩
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨h0, F, hF, rfl, hintB⟩ | ⟨h0, F₁, F₂, hF₁, hF₂, rfl, hintB⟩
  · obtain ⟨a, ha, -⟩ := existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hF hintB
    rw [regionOrigin_eq_rayCone_inter hP ha]
    refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨?_, ?_, ?_⟩).2
    · rwa [← regionOrigin_eq_rayCone_inter hP ha]
    · exact hP.isCompact.of_isClosed_subset
        ((ha.isClosed_rayCone hP).inter hP.isCompact.isClosed) inter_subset_right
    · exact (ha.isConvexPolyhedron_rayCone hP).inter hPcp.isConvexPolyhedron
  · obtain ⟨aIn, haIn, -⟩ :=
      existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hintB
    obtain ⟨aOut, haOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hintB
    rw [regionPair_eq_rayCone_inter hP haIn haOut]
    refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨?_, ?_, ?_⟩).2
    · rwa [← regionPair_eq_rayCone_inter hP haIn haOut]
    · exact hP.isCompact.of_isClosed_subset
        (((haIn.isClosed_rayCone hP).inter (haOut.isClosed_rayCone hP)).inter hP.isCompact.isClosed)
        inter_subset_right
    · exact ((haIn.isConvexPolyhedron_rayCone hP).inter
        (haOut.isConvexPolyhedron_rayCone hP)).inter hPcp.isConvexPolyhedron

/-- Every full-dimensional region `B ∈ fullDimRegions P` is closed. -/
theorem isClosed_of_mem_fullDimRegions {P : Set E} (hP : Convex.IsPolytope P)
    {B : Set E} (hB : B ∈ fullDimRegions P) : IsClosed B :=
  (isPolytope_of_mem_fullDimRegions hP hB).isCompact.isClosed

/-- Every full-dimensional region `B ∈ fullDimRegions P` is convex. -/
theorem convex_of_mem_fullDimRegions {P : Set E} (hP : Convex.IsPolytope P)
    {B : Set E} (hB : B ∈ fullDimRegions P) : Convex ℝ B :=
  (isPolytope_of_mem_fullDimRegions hP hB).convex

/-- Swapping the facets of a full-dimensional region `regionPair P F₁ F₂` forces the swapped
region `regionPair P F₂ F₁` to lie inside `F₁ ∩ F₂` and therefore have empty interior. -/
theorem interior_regionPair_swap_eq_empty {P : Set E} (hP : Convex.IsPolytope P)
    (h0 : (0 : E) ∉ P) {F₁ F₂ : Set E} (hF₁ : Convex.IsFacet P F₁)
    (hF₂ : Convex.IsFacet P F₂) (hmem : regionPair P F₁ F₂ ∈ fullDimRegions P) :
    interior (regionPair P F₂ F₁) = ∅ ∧ regionPair P F₂ F₁ ⊆ F₁ ∩ F₂ := by
  have hintB : (interior (regionPair P F₁ F₂)).Nonempty := by
    rw [fullDimRegions_of_zero_notMem h0] at hmem
    obtain ⟨_, _, _, _, _, hne⟩ := hmem
    exact hne
  obtain ⟨aIn, haIn, -⟩ :=
    existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hintB
  obtain ⟨aOut, haOut, -⟩ :=
    existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hintB
  have hsub : regionPair P F₂ F₁ ⊆ F₁ ∩ F₂ := by
    intro v hv
    obtain ⟨hvP, hvne, hvF₂, hvF₁⟩ := mem_regionPair_iff.mp hv
    have hα_pos := rayEntryScalar_pos_of_zero_notMem hP.isCompact h0 hvP
    have hα_le := rayEntryScalar_le_one hvP
    have hβ_ge := one_le_rayExitScalar hP.isCompact hvP hvne
    refine ⟨?_, ?_⟩
    · rw [isInHyperplaneVec_def] at haIn
      have hv_eq : ⟪aIn, rayExit P v⟫ = 1 := by rw [haIn.2.2] at hvF₁; exact hvF₁.2
      rw [rayExit_def, inner_smul_right] at hv_eq
      rw [haIn.2.2]; exact ⟨hvP, le_antisymm (by nlinarith) (haIn.2.1 v hvP)⟩
    · rw [isOutHyperplaneVec_def] at haOut
      have hv_eq : ⟪aOut, rayEntry P v⟫ = 1 := by rw [haOut.2.2] at hvF₂; exact hvF₂.2
      rw [rayEntry_def, inner_smul_right] at hv_eq
      rw [haOut.2.2]; exact ⟨hvP, le_antisymm (haOut.2.1 v hvP) (by nlinarith)⟩
  refine ⟨eq_empty_iff_forall_notMem.mpr fun x hxint ↦ ?_, hsub⟩
  have hxP := interior_mono (hsub.trans (inter_subset_left.trans hF₁.1.subset)) hxint
  exact hF₁.2.2.1 ((Convex.isFace_iff.mp hF₁.1).eq_of_mem_intrinsicInterior
    (hsub (interior_subset hxint)).1 (interior_subset_intrinsicInterior hxP))

end PolyhedralCones

end ConicalStructure

/-! ### 4. Finite Covering and Continuity -/

section CoveringAndContinuity

/-- The collection `fullDimRegions P` of full-dimensional conical facet regions is finite. -/
theorem finite_fullDimRegions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) : (fullDimRegions P).Finite := by
  have hfac : {F : Set E | Convex.IsFacet P F}.Finite :=
    hP.finite_faces.subset fun _ hF ↦ (Convex.isFacet_iff.mp hF).1
  by_cases h0 : (0 : E) ∈ P
  · rw [fullDimRegions_of_zero_mem h0]
    exact (hfac.image (regionOrigin P)).subset fun B ⟨F, hF, hEq, _⟩ ↦ ⟨F, hF, hEq.symm⟩
  · rw [fullDimRegions_of_zero_notMem h0]
    exact ((hfac.prod hfac).image fun p : Set E × Set E ↦ regionPair P p.1 p.2).subset
      fun B ⟨F₁, F₂, hF₁, hF₂, hEq, _⟩ ↦ ⟨(F₁, F₂), ⟨hF₁, hF₂⟩, hEq.symm⟩

section InteriorCovering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma affineSpan_facet_eq_hyperplane {P F : Set E} {a : E}
    (hint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    (ha : F = {x ∈ P | ⟪a, x⟫ = 1}) :
    (affineSpan ℝ F : Set E) = {x : E | ⟪a, x⟫ = 1} := by
  obtain ⟨q₀, hq₀F⟩ := (Convex.isFacet_iff.mp hF).2.1
  have hq₀a : ⟪a, q₀⟫ = 1 := by rw [ha] at hq₀F; exact hq₀F.2
  have heq_dir := vectorSpan_facet_eq_ker_innerSL hint hF ha
  ext x; rw [SetLike.mem_coe]
  constructor
  · intro hx
    have hdir : x - q₀ ∈ (affineSpan ℝ F).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ F hq₀F)
    rw [direction_affineSpan, heq_dir] at hdir
    change ⟪a, x - q₀⟫ = 0 at hdir; rw [inner_sub_right, hq₀a, sub_eq_zero] at hdir; exact hdir
  · intro hx
    have hker : x - q₀ ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := by
      change ⟪a, x - q₀⟫ = 0; rw [inner_sub_right, hx, hq₀a, sub_self]
    rw [← heq_dir, ← direction_affineSpan ℝ F] at hker
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hker (subset_affineSpan ℝ F hq₀F)

private lemma rayCone_mem_nhds_of_inv_inner_smul {P F : Set E} {a : E}
    (hint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    (ha : F = {x ∈ P | ⟪a, x⟫ = 1}) {v : E}
    (hav_pos : 0 < ⟪a, v⟫) (hv_int : ⟪a, v⟫⁻¹ • v ∈ intrinsicInterior ℝ F) :
    rayCone F ∈ 𝓝 v := by
  let π : E → E := fun w ↦ ⟪a, w⟫⁻¹ • w
  have hπ_cont : ContinuousAt π v :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.inv₀
      hav_pos.ne').smul continuousAt_id
  have hev_in := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hv_int).2
  have hev_pos : ∀ᶠ w in 𝓝 v, 0 < ⟪a, w⟫ :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt hav_pos
  have hspan := affineSpan_facet_eq_hyperplane hint hF ha
  filter_upwards [hπ_cont.tendsto.eventually hev_in, hev_pos] with w hwF hwpos
  have hw_span : π w ∈ affineSpan ℝ F := by
    change π w ∈ (affineSpan ℝ F : Set E); rw [hspan]
    exact show ⟪a, π w⟫ = 1 from by simp [π, inner_smul_right, hwpos.ne']
  exact mem_rayCone_iff.mpr
    ⟨⟪a, w⟫, hwpos.le, π w, hwF hw_span, by simp [π, smul_smul, mul_inv_cancel₀ hwpos.ne']⟩

private lemma rayCone_mem_nhds_of_rayExit_mem_intrinsicInterior {P F : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hF : Convex.IsFacet P F) {v : E} (hvint : v ∈ interior P) (hvne : v ≠ 0)
    (hvF : rayExit P v ∈ intrinsicInterior ℝ F) :
    ∃ a : E, IsOutHyperplaneVec P F a ∧ rayCone F ∈ 𝓝 v := by
  obtain ⟨u, c, hu, hle, hFeq⟩ := exists_inner_supporting_of_isFacet hF
  have hlt_c := inner_lt_of_ne_zero_of_mem_interior hu hle hvint
  have hα_gt := one_lt_rayExitScalar_of_mem_interior hP hvint hvne
  have heq_c : rayExitScalar P v * ⟪u, v⟫ = c := by
    rw [hFeq] at hvF; simpa [rayExit_def, inner_smul_right] using (intrinsicInterior_subset hvF).2
  have ha := isOutHyperplaneVec_of_pos_inner_supporting hF (by nlinarith) hle hFeq
  have hav_pos := ha.inner_pos_of_mem_rayExit (intrinsicInterior_subset hvF)
  have hv_int' : ⟪c⁻¹ • u, v⟫⁻¹ • v ∈ intrinsicInterior ℝ F := by
    rwa [← ha.rayExit_eq_inv_inner_smul (intrinsicInterior_subset hvF)]
  exact ⟨c⁻¹ • u, ha, rayCone_mem_nhds_of_inv_inner_smul hint hF
    (isOutHyperplaneVec_def P F (c⁻¹ • u) |>.mp ha).2.2 hav_pos hv_int'⟩

private lemma rayCone_mem_nhds_of_rayEntry_mem_intrinsicInterior {P F : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (h0 : (0 : E) ∉ P)
    (hF : Convex.IsFacet P F) {v : E} (hvint : v ∈ interior P) (hvne : v ≠ 0)
    (hvF : rayEntry P v ∈ intrinsicInterior ℝ F) :
    ∃ a : E, IsInHyperplaneVec P F a ∧ rayCone F ∈ 𝓝 v := by
  obtain ⟨u, c, hu, hle, hFeq⟩ := exists_inner_supporting_of_isFacet hF
  have hlt_c := inner_lt_of_ne_zero_of_mem_interior hu hle hvint
  have hα_pos := rayEntryScalar_pos_of_zero_notMem hP.isCompact h0 (interior_subset hvint)
  have hα_lt := rayEntryScalar_lt_one_of_mem_interior hvint hvne
  have heq_c : rayEntryScalar P v * ⟪u, v⟫ = c := by
    rw [hFeq] at hvF; simpa [rayEntry_def, inner_smul_right] using (intrinsicInterior_subset hvF).2
  have ha := isInHyperplaneVec_of_neg_inner_supporting hF (by nlinarith) hle hFeq
  have hav_pos := ha.inner_pos_of_mem_rayEntry (intrinsicInterior_subset hvF)
  have hv_int' : ⟪c⁻¹ • u, v⟫⁻¹ • v ∈ intrinsicInterior ℝ F := by
    rwa [← ha.rayEntry_eq_inv_inner_smul (intrinsicInterior_subset hvF)]
  exact ⟨c⁻¹ • u, ha, rayCone_mem_nhds_of_inv_inner_smul hint hF
    (isInHyperplaneVec_def P F (c⁻¹ • u) |>.mp ha).2.2 hav_pos hv_int'⟩

private lemma facet_of_minimalFace_not_mem_bad {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) {v x : E} (hxP : x ∈ P)
    (hx_not_int : x ∉ interior P) {t : ℝ} (ht_pos : 0 < t) (hvx : x = t • v)
    (havoid : ∀ G : Set E, Convex.IsFace P G → G.Nonempty → G ≠ P → ¬ Convex.IsFacet P G →
      v ∉ (affineSpan ℝ (insert 0 G) : Set E)) :
    Convex.IsFacet P (Convex.minimalFace P x) := by
  set G := Convex.minimalFace P x
  have hGface := Convex.isFace_minimalFace hP hxP
  have hGne := Convex.minimalFace_nonempty P x
  have hG_ne_P : G ≠ P := fun hGP ↦ by
    have hxint := Convex.mem_intrinsicInterior_minimalFace hP hxP
    change x ∈ intrinsicInterior ℝ G at hxint; rw [hGP] at hxint
    have hsp : affineSpan ℝ P = ⊤ :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hP.convex).mp hint
    exact hx_not_int <| mem_interior_iff_mem_nhds.mpr <|
      (TauCeti.mem_intrinsicInterior_iff_eventually.mp hxint).2.mono fun y hy ↦
        hy (hsp ▸ AffineSubspace.mem_top ℝ E y)
  by_contra hnot; apply havoid G hGface hGne hG_ne_P hnot
  have hv_mem : v = (AffineMap.lineMap (0 : E) x : ℝ → E) t⁻¹ := by
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, hvx, smul_smul,
      inv_mul_cancel₀ ht_pos.ne', one_smul]
  rw [hv_mem]
  exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ _ (mem_insert (0 : E) G))
    (subset_affineSpan ℝ _ (mem_insert_of_mem 0 (Convex.mem_minimalFace P x)))

private lemma badFaces_subspace_not_ge [Nontrivial E] {P C : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (hCdim : Convex.affineDim C = Module.finrank ℝ E)
    {badFaces : Finset (Set E)}
    (hbad : ∀ G ∈ badFaces, Convex.IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ ¬ Convex.IsFacet P G)
    {A : AffineSubspace ℝ E}
    (hA : A = (⊥ : Submodule ℝ E).toAffineSubspace ∨
      ∃ G ∈ badFaces, A = affineSpan ℝ (insert 0 G)) :
    ¬ affineSpan ℝ C ≤ A := by
  have hdimP := affineDim_eq_finrank_of_nonempty_interior hint
  intro hle
  have hdir := AffineSubspace.direction_le hle
  rw [direction_affineSpan] at hdir
  have hle_fr := Submodule.finrank_mono hdir
  rw [← Convex.affineDim_def, hCdim] at hle_fr
  rcases hA with rfl | ⟨G, hG, rfl⟩
  · have hEpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    have hbot : ((⊥ : Submodule ℝ E).toAffineSubspace).direction = ⊥ := by ext; simp
    rw [hbot, finrank_bot] at hle_fr
    omega
  · obtain ⟨hGface, hGne, hGneP, hGnot⟩ := hbad G hG
    have ⟨g₀, hg₀⟩ := hGne
    have hGlt := Convex.affineDim_lt_of_isFace_ne hP.convex hGface hGne hGneP
    have hGlt1 : Convex.affineDim G + 1 < Module.finrank ℝ E := by
      rw [← hdimP]; by_contra hge; exact hGnot ⟨hGface, hGne, hGneP, by omega⟩
    have hvec_le : vectorSpan ℝ (insert (0 : E) G) ≤
        vectorSpan ℝ G ⊔ Submodule.span ℝ {0 - g₀} := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
      rcases ha with rfl | haG <;> rcases hb with rfl | hbG
      · rw [vsub_self]; exact Submodule.zero_mem _
      · rw [show (0 : E) -ᵥ b = (g₀ - b) + (0 - g₀) by rw [vsub_eq_sub]; abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hg₀ hbG))
          (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
      · rw [show a -ᵥ (0 : E) = (a - g₀) + -(0 - g₀) by rw [vsub_eq_sub]; abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haG hg₀))
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))))
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haG hbG)
    have hfr1 := Submodule.finrank_mono hvec_le
    have hfr2 :=
      Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ G) (Submodule.span ℝ {0 - g₀})
    have hfr3 : Module.finrank ℝ (Submodule.span ℝ {0 - g₀}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    rw [direction_affineSpan] at hle_fr; rw [Convex.affineDim_def] at hGlt1; omega

/-- Finite covering of a full-dimensional convex polytope by its full-dimensional conical facet
regions: `(⋃ B ∈ fullDimRegions P, B) = P`. -/
theorem biUnion_fullDimRegions_eq [Nontrivial E] {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) :
    (⋃ B ∈ fullDimRegions P, B) = P := by
  classical
  let U : Set E := ⋃ B ∈ fullDimRegions P, B
  have hUsub : U ⊆ P := iUnion₂_subset fun _ hB ↦ subset_of_mem_fullDimRegions hB
  have hUcl : IsClosed U :=
    (finite_fullDimRegions hP).isClosed_biUnion fun _ hB ↦ isClosed_of_mem_fullDimRegions hP hB
  refine Subset.antisymm hUsub ?_
  have hPcl : P = closure (interior P) := by
    rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hint,
      hP.isCompact.isClosed.closure_eq]
  have hint_sub : interior P ⊆ U := by
    intro x hxint
    rw [← hUcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    let δ : ℝ := min (r / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    let C : Set E := Metric.closedBall x δ
    have hCsub : C ⊆ interior P :=
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hball
    have hBadFin : {G : Set E |
        Convex.IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ ¬ Convex.IsFacet P G}.Finite :=
      hP.finite_faces.subset fun _ h ↦ h.1
    let badFaces : Finset (Set E) := hBadFin.toFinset
    let S : Finset (AffineSubspace ℝ E) :=
      insert (⊥ : Submodule ℝ E).toAffineSubspace
        (badFaces.image fun G ↦ affineSpan ℝ (insert 0 G))
    have hS : ∀ A ∈ S, ¬ affineSpan ℝ C ≤ A := fun A hA ↦
      badFaces_subspace_not_ge hP hint (Convex.affineDim_closedBall_eq_finrank x hδpos)
        (fun G hG ↦ hBadFin.mem_toFinset.mp hG) (by
          rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact Or.inl rfl
          · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hA'; exact Or.inr ⟨G, hG, rfl⟩)
    obtain ⟨v, hvintC, hvnotS⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion
      ⟨x, Metric.mem_closedBall_self hδpos.le⟩ (convex_closedBall x δ) S hS
    have hvC : v ∈ C := intrinsicInterior_subset hvintC
    have hvPint : v ∈ interior P := hCsub hvC
    have hvP : v ∈ P := interior_subset hvPint
    have hvne : v ≠ 0 := fun h ↦ hvnotS (⊥ : Submodule ℝ E).toAffineSubspace
      (Finset.mem_insert_self _ _) (by simp [h])
    have hv_dist : dist x v < ε := by
      rw [dist_comm]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hvC)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have havoid : ∀ G : Set E, Convex.IsFace P G → G.Nonempty → G ≠ P → ¬ Convex.IsFacet P G →
        v ∉ (affineSpan ℝ (insert 0 G) : Set E) := fun G h1 h2 h3 h4 ↦
      hvnotS (affineSpan ℝ (insert 0 G))
        (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (hBadFin.mem_toFinset.mpr ⟨h1, h2, h3, h4⟩)))
    have hex_not_int : rayExit P v ∉ interior P := fun hex_int ↦ by
      have hpos := rayExitScalar_pos hP.isCompact hvP hvne
      have hne_ex : rayExit P v ≠ 0 := smul_ne_zero hpos.ne' hvne
      have hlt := one_lt_rayExitScalar_of_mem_interior hP hex_int hne_ex
      have ht_mem := rayExit_mem hP.isCompact (rayExit_mem hP.isCompact hvP hvne) hne_ex
      have hsc : rayExitScalar P (rayExit P v) * rayExitScalar P v ∈ rayScalarSet P v := by
        refine ⟨mul_nonneg (by linarith) hpos.le, ?_⟩
        simpa [rayExit_def, smul_smul] using ht_mem
      have hle := le_csSup (isCompact_rayScalarSet hP.isCompact hvne).bddAbove hsc
      rw [← rayExitScalar_def] at hle; nlinarith
    have hF₂ : Convex.IsFacet P (Convex.minimalFace P (rayExit P v)) :=
      facet_of_minimalFace_not_mem_bad hP hint (rayExit_mem hP.isCompact hvP hvne)
        hex_not_int (rayExitScalar_pos hP.isCompact hvP hvne) rfl havoid
    obtain ⟨a₂, ha₂, hnhds₂⟩ := rayCone_mem_nhds_of_rayExit_mem_intrinsicInterior hP hint hF₂
      hvPint hvne (Convex.mem_intrinsicInterior_minimalFace hP (rayExit_mem hP.isCompact hvP hvne))
    have hPnhds : P ∈ 𝓝 v := mem_interior_iff_mem_nhds.mp hvPint
    refine ⟨v, mem_iUnion₂.mpr ?_, hv_dist⟩
    by_cases h0 : (0 : E) ∈ P
    · refine ⟨regionOrigin P (Convex.minimalFace P (rayExit P v)), ?_,
        ⟨hvP, Or.inr ⟨hvne, Convex.mem_minimalFace P (rayExit P v)⟩⟩⟩
      rw [fullDimRegions_of_zero_mem h0]
      refine ⟨Convex.minimalFace P (rayExit P v), hF₂, rfl, ⟨v, ?_⟩⟩
      rw [mem_interior_iff_mem_nhds, regionOrigin_eq_rayCone_inter hP ha₂]
      exact inter_mem hnhds₂ hPnhds
    · have hent_not_int : rayEntry P v ∉ interior P := fun hent_int ↦ by
        have hpos := rayEntryScalar_pos_of_zero_notMem hP.isCompact h0 hvP
        have hne_en : rayEntry P v ≠ 0 := smul_ne_zero hpos.ne' hvne
        have hlt := rayEntryScalar_lt_one_of_mem_interior hent_int hne_en
        have ht_mem := rayEntry_mem hP.isCompact (rayEntry_mem hP.isCompact hvP hvne) hne_en
        have hpos2 :=
          rayEntryScalar_nonneg hP.isCompact (rayEntry_mem hP.isCompact hvP hvne) hne_en
        have hsc : rayEntryScalar P (rayEntry P v) * rayEntryScalar P v ∈ rayScalarSet P v := by
          refine ⟨mul_nonneg hpos2 hpos.le, ?_⟩
          simpa [rayEntry_def, smul_smul] using ht_mem
        have hle := csInf_le (s := rayScalarSet P v) ⟨0, fun _ h ↦ h.1⟩ hsc
        rw [← rayEntryScalar_def] at hle; nlinarith
      have hF₁ : Convex.IsFacet P (Convex.minimalFace P (rayEntry P v)) :=
        facet_of_minimalFace_not_mem_bad hP hint (rayEntry_mem hP.isCompact hvP hvne)
          hent_not_int (rayEntryScalar_pos_of_zero_notMem hP.isCompact h0 hvP) rfl havoid
      obtain ⟨a₁, ha₁, hnhds₁⟩ := rayCone_mem_nhds_of_rayEntry_mem_intrinsicInterior hP hint h0 hF₁
        hvPint hvne
        (Convex.mem_intrinsicInterior_minimalFace hP (rayEntry_mem hP.isCompact hvP hvne))
      refine ⟨regionPair P (Convex.minimalFace P (rayEntry P v))
          (Convex.minimalFace P (rayExit P v)), ?_,
        ⟨hvP, hvne, Convex.mem_minimalFace P (rayEntry P v),
          Convex.mem_minimalFace P (rayExit P v)⟩⟩
      rw [fullDimRegions_of_zero_notMem h0]
      refine ⟨Convex.minimalFace P (rayEntry P v), Convex.minimalFace P (rayExit P v),
        hF₁, hF₂, rfl, ⟨v, ?_⟩⟩
      rw [mem_interior_iff_mem_nhds, regionPair_eq_rayCone_inter hP ha₁ ha₂]
      exact inter_mem (inter_mem hnhds₁ hnhds₂) hPnhds
  calc P = closure (interior P) := hPcl
    _ ⊆ closure U := closure_mono hint_sub
    _ = U := hUcl.closure_eq

end InteriorCovering

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma continuousOn_biUnion_sdiff_singleton_of_isClosed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    {S : Finset (Set X)} {p : X}
    (hS : ∀ B ∈ S, IsClosed B) (hg : ∀ B ∈ S, ContinuousOn g (B \ {p})) :
    ContinuousOn g ((⋃ B ∈ S, B) \ {p}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert B₀ S _ ih =>
    have hB₀cl : IsClosed B₀ := hS B₀ (Finset.mem_insert_self _ _)
    have hScl : ∀ B ∈ S, IsClosed B := fun B hB ↦ hS B (Finset.mem_insert_of_mem hB)
    have hUcl : IsClosed (⋃ B ∈ S, B) := S.finite_toSet.isClosed_biUnion fun B hB ↦ hScl B hB
    have ih' := ih hScl fun B hB ↦ hg B (Finset.mem_insert_of_mem hB)
    have hB₀g : ContinuousOn g (B₀ \ {p}) := hg B₀ (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, Set.union_sdiff_distrib]
    intro x hx
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hxB₀ : x ∈ B₀ \ {p}
      · exact hB₀g x hxB₀
      · refine continuousWithinAt_of_notMem_closure fun hcl ↦ ?_
        have hxp : x ≠ p := hx.elim (fun h ↦ h.2) (fun h ↦ h.2)
        exact hxB₀ ⟨(closure_minimal sdiff_subset hB₀cl) hcl, hxp⟩
    · by_cases hxU : x ∈ (⋃ B ∈ S, B) \ {p}
      · exact ih' x hxU
      · refine continuousWithinAt_of_notMem_closure fun hcl ↦ ?_
        have hxp : x ≠ p := hx.elim (fun h ↦ h.2) (fun h ↦ h.2)
        exact hxU ⟨(closure_minimal sdiff_subset hUcl) hcl, hxp⟩

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_inv_inner_of_pos {a : E} {s : Set E}
    (hpos : ∀ v ∈ s, 0 < ⟪a, v⟫) :
    ContinuousOn (fun v : E ↦ ⟪a, v⟫⁻¹) s :=
  ContinuousOn.inv₀
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun v hv ↦ (hpos v hv).ne'

private lemma continuousOn_of_fullDimRegions_sdiff_zero {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) {g : E → ℝ}
    (hg : ∀ B ∈ fullDimRegions P, ContinuousOn g (B \ {0})) :
    ContinuousOn g (P \ {0}) := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [show P \ {0} = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hx.2 (Subsingleton.elim x 0)]
    exact continuousOn_empty _
  have hfin := finite_fullDimRegions hP
  have hEq : (⋃ B ∈ hfin.toFinset, B) = P := by
    simpa [hfin.coe_toFinset] using biUnion_fullDimRegions_eq hP hint
  rw [show P \ {0} = (⋃ B ∈ hfin.toFinset, B) \ {0} by rw [hEq]]
  exact continuousOn_biUnion_sdiff_singleton_of_isClosed
    (fun B hB ↦ isClosed_of_mem_fullDimRegions hP (hfin.mem_toFinset.mp hB))
    (fun B hB ↦ hg B (hfin.mem_toFinset.mp hB))

/-- Continuity of `rayExitScalar P` on `P \ {0}`. -/
theorem continuousOn_rayExitScalar {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) :
    ContinuousOn (rayExitScalar P) (P \ {0}) := by
  refine continuousOn_of_fullDimRegions_sdiff_zero hP hint fun B hB ↦ ?_
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨h0, F, hF, rfl, hintB⟩ | ⟨_, F₁, F₂, _, hF₂, rfl, hintB⟩
  · obtain ⟨a, ha, -⟩ := existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hF hintB
    refine (continuousOn_inv_inner_of_pos (s := regionOrigin P F \ {0}) fun v hv ↦
      ha.inner_pos_of_mem_rayExit ((mem_regionOrigin_iff.mp hv.1).2.resolve_left hv.2).2).congr
      fun v hv ↦ ha.rayExitScalar_eq_inv_inner
        ((mem_regionOrigin_iff.mp hv.1).2.resolve_left hv.2).2
  · obtain ⟨a, ha, -⟩ := existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hintB
    refine (continuousOn_inv_inner_of_pos (s := regionPair P F₁ F₂ \ {0}) fun v hv ↦
      ha.inner_pos_of_mem_rayExit (mem_regionPair_iff.mp hv.1).2.2.2).congr
      fun v hv ↦ ha.rayExitScalar_eq_inv_inner (mem_regionPair_iff.mp hv.1).2.2.2

/-- Continuity of `rayEntryScalar P` on `P \ {0}`. -/
theorem continuousOn_rayEntryScalar {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) :
    ContinuousOn (rayEntryScalar P) (P \ {0}) := by
  refine continuousOn_of_fullDimRegions_sdiff_zero hP hint fun B hB ↦ ?_
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨h0, F, _, rfl, _⟩ | ⟨h0, F₁, F₂, hF₁, _, rfl, hintB⟩
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun v _ ↦
      rayEntryScalar_eq_zero_of_zero_mem h0 v
  · obtain ⟨a, ha, -⟩ := existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hintB
    refine (continuousOn_inv_inner_of_pos (s := regionPair P F₁ F₂ \ {0}) fun v hv ↦
      ha.inner_pos_of_mem_rayEntry (mem_regionPair_iff.mp hv.1).2.2.1).congr
      fun v hv ↦ ha.rayEntryScalar_eq_inv_inner (mem_regionPair_iff.mp hv.1).2.2.1

/-- Continuity of `rayExit P` on `P \ {0}`. -/
theorem continuousOn_rayExit {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) :
    ContinuousOn (rayExit P) (P \ {0}) :=
  ((continuousOn_rayExitScalar hP hint).smul continuousOn_id).congr fun v _ ↦ rayExit_def P v

/-- Continuity of `rayEntry P` on `P \ {0}`. -/
theorem continuousOn_rayEntry {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) :
    ContinuousOn (rayEntry P) (P \ {0}) :=
  ((continuousOn_rayEntryScalar hP hint).smul continuousOn_id).congr fun v _ ↦ rayEntry_def P v

/-- Uniform positive lower bound on `‖rayExit P v‖` across `P \ {0}` when `0 ∈ P`. -/
theorem exists_pos_le_norm_rayExit_of_zero_mem {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (h0 : (0 : E) ∈ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ P, v ≠ 0 → c ≤ ‖rayExit P v‖ := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, zero_lt_one, fun v _ hv ↦ False.elim (hv (Subsingleton.elim v 0))⟩
  let ℱ : Set (Set E) := {F : Set E | Convex.IsFacet P F ∧ (interior (regionOrigin P F)).Nonempty}
  have hℱfin : ℱ.Finite := hP.finite_faces.subset fun _ h ↦ (Convex.isFacet_iff.mp h.1).1
  let Fs : Finset (Set E) := hℱfin.toFinset
  have hEx : ∀ F ∈ Fs, ∃ a : E, IsOutHyperplaneVec P F a := fun F hF ↦ by
    obtain ⟨hFfac, hB⟩ := hℱfin.mem_toFinset.mp hF
    obtain ⟨a, ha, -⟩ := existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hFfac hB
    exact ⟨a, ha⟩
  choose aVec haVec using fun (F : Fs) ↦ hEx F.1 F.2
  have ha_pos (F : Fs) : 0 < ‖aVec F‖⁻¹ := inv_pos.mpr <| norm_pos_iff.mpr <| fun ha0 ↦ by
    have hF := haVec F; rw [isOutHyperplaneVec_def] at hF
    obtain ⟨q, hq⟩ := hF.1.2.1; rw [hF.2.2] at hq
    have h1 := hq.2; rw [ha0, inner_zero_left] at h1; norm_num at h1
  rcases Fs.eq_empty_or_nonempty with hFs_empty | hFs_ne
  · refine ⟨1, zero_lt_one, fun v hvP _ ↦ ?_⟩
    obtain ⟨B, hB, _⟩ := mem_iUnion₂.mp ((biUnion_fullDimRegions_eq hP hint).symm ▸ hvP)
    rw [fullDimRegions_of_zero_mem h0] at hB
    obtain ⟨F, hFfac, rfl, hintB⟩ := hB
    have hFmem : F ∈ Fs := hℱfin.mem_toFinset.mpr ⟨hFfac, hintB⟩
    rw [hFs_empty] at hFmem
    exact False.elim (Finset.notMem_empty _ hFmem)
  · have hS_ne : (Fs.attach).Nonempty := Finset.attach_nonempty_iff.mpr hFs_ne
    refine ⟨Fs.attach.inf' hS_ne (fun F ↦ ‖aVec F‖⁻¹),
      (Finset.lt_inf'_iff hS_ne).mpr fun F _ ↦ ha_pos F, fun v hvP hvne ↦ ?_⟩
    obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.mp ((biUnion_fullDimRegions_eq hP hint).symm ▸ hvP)
    rw [fullDimRegions_of_zero_mem h0] at hB
    obtain ⟨F, hFfac, rfl, hintB⟩ := hB
    have hFmem : F ∈ Fs := hℱfin.mem_toFinset.mpr ⟨hFfac, hintB⟩
    have hvF : rayExit P v ∈ F := ((mem_regionOrigin_iff.mp hvB).2.resolve_left hvne).2
    have hFa := haVec ⟨F, hFmem⟩; dsimp only at hFa
    rw [isOutHyperplaneVec_def] at hFa; rw [hFa.2.2] at hvF
    have hcs : 1 ≤ ‖aVec ⟨F, hFmem⟩‖ * ‖rayExit P v‖ := by
      have h1 : |⟪aVec ⟨F, hFmem⟩, rayExit P v⟫| = 1 := by simp [hvF.2]
      exact h1 ▸ abs_real_inner_le_norm _ _
    have ha_norm_pos : 0 < ‖aVec ⟨F, hFmem⟩‖ := inv_pos.mp (ha_pos ⟨F, hFmem⟩)
    have hle : ‖aVec ⟨F, hFmem⟩‖⁻¹ ≤ ‖rayExit P v‖ := by
      rw [inv_eq_one_div, div_le_iff₀ ha_norm_pos]; linarith
    exact (Finset.inf'_le (fun F ↦ ‖aVec F‖⁻¹) (Finset.mem_attach Fs ⟨F, hFmem⟩)).trans hle

private lemma continuousWithinAt_raySecant_zero {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (h0 : (0 : E) ∈ P) {f : E → ℝ} (hf : ContinuousOn f P) :
    ContinuousWithinAt (raySecant P f) P 0 := by
  obtain ⟨c, hcpos, hbd⟩ := exists_pos_le_norm_rayExit_of_zero_mem hP hint h0
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := f 0).mp
    (hP.isCompact.image_of_continuousOn hf).isBounded
  let M : ℝ := max R 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hbound : ∀ w ∈ P, |raySecant P f w - f 0| ≤ (M / c) * ‖w‖ := fun w hwP ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · have hdist : |f (rayExit P w) - f 0| ≤ M := by
        have := hR ⟨rayExit P w, rayExit_mem hP.isCompact hwP hw, rfl⟩
        rw [Metric.mem_closedBall, Real.dist_eq] at this; exact this.trans (le_max_left R 1)
      have hw_comb := rayWeight_comb hP.isCompact hwP hw
      rw [rayEntry_eq_zero_of_zero_mem h0 w, smul_zero, zero_add] at hw_comb
      have hwm := rayWeight_mem_Icc hP.isCompact hwP hw
      have h1mw_nn : 0 ≤ 1 - rayWeight P w := sub_nonneg.mpr hwm.2
      have hnorm_w : ‖w‖ = (1 - rayWeight P w) * ‖rayExit P w‖ := by
        calc ‖w‖ = ‖(1 - rayWeight P w) • rayExit P w‖ := congrArg norm hw_comb.symm
          _ = (1 - rayWeight P w) * ‖rayExit P w‖ := by
              rw [norm_smul, Real.norm_of_nonneg h1mw_nn]
      have h1mw_le : 1 - rayWeight P w ≤ ‖w‖ / c := by
        rw [le_div_iff₀ hcpos]
        calc (1 - rayWeight P w) * c ≤ (1 - rayWeight P w) * ‖rayExit P w‖ :=
              mul_le_mul_of_nonneg_left (hbd w hwP hw) h1mw_nn
          _ = ‖w‖ := hnorm_w.symm
      rw [raySecant_of_ne_zero hw, rayEntry_eq_zero_of_zero_mem h0 w]
      have hdiff : rayWeight P w * f 0 + (1 - rayWeight P w) * f (rayExit P w) - f 0 =
          (1 - rayWeight P w) * (f (rayExit P w) - f 0) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg h1mw_nn]
      calc (1 - rayWeight P w) * |f (rayExit P w) - f 0|
          ≤ (‖w‖ / c) * M := mul_le_mul h1mw_le hdist (abs_nonneg _)
            (div_nonneg (norm_nonneg _) hcpos.le)
        _ = (M / c) * ‖w‖ := by ring
  rw [ContinuousWithinAt, raySecant_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; refine ⟨ε * c / M, by positivity, fun w hwP hwd ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_zero_right] at hwd
  have h1 := hbound w hwP
  have h2 : (M / c) * ‖w‖ < (M / c) * (ε * c / M) :=
    mul_lt_mul_of_pos_left hwd (div_pos hMpos hcpos)
  have h3 : (M / c) * (ε * c / M) = ε := by field_simp [hMpos.ne', hcpos.ne']
  linarith

/-- Continuity of the ray-secant interpolant `raySecant P f` on `P` whenever `f` is continuous
on `P`. -/
theorem continuousOn_raySecant {P : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) {f : E → ℝ} (hf : ContinuousOn f P) :
    ContinuousOn (raySecant P f) P := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · exact continuous_of_discreteTopology.continuousOn
  intro v hvP
  by_cases hv : v = 0
  · subst hv; exact continuousWithinAt_raySecant_zero hP hint hvP hf
  · have hnhds : 𝓝[P] v = 𝓝[P \ {0}] v := nhdsWithin_eq_iff_eventuallyEqSet.mpr <| by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact ⟨fun hwP ↦ ⟨hwP, hw⟩, fun hwP ↦ hwP.1⟩
    rw [ContinuousWithinAt, hnhds]; change ContinuousWithinAt (raySecant P f) (P \ {0}) v
    have hcont_en := continuousOn_rayEntry hP hint v ⟨hvP, hv⟩
    have hcont_ex := continuousOn_rayExit hP hint v ⟨hvP, hv⟩
    have hcont_ens := continuousOn_rayEntryScalar hP hint v ⟨hvP, hv⟩
    have hcont_exs := continuousOn_rayExitScalar hP hint v ⟨hvP, hv⟩
    have hf_en : ContinuousWithinAt (fun w ↦ f (rayEntry P w)) (P \ {0}) v :=
      (hf (rayEntry P v) (rayEntry_mem hP.isCompact hvP hv)).comp hcont_en
        fun _ hw ↦ rayEntry_mem hP.isCompact hw.1 hw.2
    have hf_ex : ContinuousWithinAt (fun w ↦ f (rayExit P w)) (P \ {0}) v :=
      (hf (rayExit P v) (rayExit_mem hP.isCompact hvP hv)).comp hcont_ex
        fun _ hw ↦ rayExit_mem hP.isCompact hw.1 hw.2
    by_cases heq : rayExitScalar P v = rayEntryScalar P v
    · have h1_ex : rayExitScalar P v = 1 :=
        le_antisymm (heq ▸ rayEntryScalar_le_one hvP) (one_le_rayExitScalar hP.isCompact hvP hv)
      have hv_en : rayEntry P v = v := by rw [rayEntry_def, ← heq, h1_ex, one_smul]
      have hv_ex : rayExit P v = v := by rw [rayExit_def, h1_ex, one_smul]
      have hsec_v : raySecant P f v = f v := by rw [raySecant_of_ne_zero hv, hv_en, hv_ex]; ring
      rw [ContinuousWithinAt, hsec_v, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hf_en.tendsto (ε / 2) (by linarith)
      obtain ⟨δ₂, hδ₂pos, hδ₂⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hf_ex.tendsto (ε / 2) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, fun w hw hdw ↦ ?_⟩
      have h1 := hδ₁ hw (lt_of_lt_of_le hdw (min_le_left _ _))
      have h2 := hδ₂ hw (lt_of_lt_of_le hdw (min_le_right _ _))
      rw [hv_en, Real.dist_eq] at h1; rw [hv_ex, Real.dist_eq] at h2
      have hwm := rayWeight_mem_Icc hP.isCompact hw.1 hw.2
      rw [Real.dist_eq, raySecant_of_ne_zero hw.2]
      have hsplit :
          rayWeight P w * f (rayEntry P w) + (1 - rayWeight P w) * f (rayExit P w) - f v =
            rayWeight P w * (f (rayEntry P w) - f v) +
              (1 - rayWeight P w) * (f (rayExit P w) - f v) := by ring
      rw [hsplit]
      have hle_sum :
          |rayWeight P w * (f (rayEntry P w) - f v) +
              (1 - rayWeight P w) * (f (rayExit P w) - f v)| ≤
            rayWeight P w * (ε / 2) + (1 - rayWeight P w) * (ε / 2) :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_nonneg hwm.1, abs_of_nonneg (sub_nonneg.mpr hwm.2)]
          exact add_le_add (mul_le_mul_of_nonneg_left h1.le hwm.1)
            (mul_le_mul_of_nonneg_left h2.le (sub_nonneg.mpr hwm.2))
      linarith
    · have hdiff_ne : rayExitScalar P v - rayEntryScalar P v ≠ 0 := sub_ne_zero.mpr heq
      have hcont_w : ContinuousWithinAt
          (fun w ↦ (rayExitScalar P w - 1) / (rayExitScalar P w - rayEntryScalar P w))
          (P \ {0}) v :=
        (hcont_exs.sub continuousWithinAt_const).div (hcont_exs.sub hcont_ens) hdiff_ne
      have hcont_g : ContinuousWithinAt
          (fun w ↦
            ((rayExitScalar P w - 1) / (rayExitScalar P w - rayEntryScalar P w)) *
              f (rayEntry P w) +
            (1 - (rayExitScalar P w - 1) / (rayExitScalar P w - rayEntryScalar P w)) *
              f (rayExit P w)) (P \ {0}) v :=
        (hcont_w.mul hf_en).add ((continuousWithinAt_const.sub hcont_w).mul hf_ex)
      refine hcont_g.congr_of_eventuallyEq ?_ ?_
      · have hev_ne : ∀ᶠ w in 𝓝[P \ {0}] v, rayExitScalar P w ≠ rayEntryScalar P w :=
          ((hcont_exs.sub hcont_ens).tendsto.eventually (isOpen_ne.mem_nhds hdiff_ne)).mono
            fun _ hw ↦ sub_ne_zero.mp hw
        filter_upwards [hev_ne, self_mem_nhdsWithin] with w hwne hwP
        rw [raySecant_of_ne_zero hwP.2, rayWeight_def, ite_eq_right (fun h ↦ absurd h hwne)]
      · rw [raySecant_of_ne_zero hv, rayWeight_def, ite_eq_right (fun h ↦ absurd h heq)]

end Continuity

end CoveringAndContinuity

end Papers.arxiv_2105_03532
