/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ra-Zakee Muhammad, Javier Santiago, Eyob
   Tsegaye, "Explicit Constructions of Finite Groups as Monodromy Groups", arXiv:2103.10407,
   https://arxiv.org/abs/2103.10407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10407.Defs
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Fuchsian groups, free-locus coverings, and monodromy

Formalizes Section 2 (`Preliminaries`, lines 107–121) of `arXiv:2103.10407`:
- Neighborhood characterization `isFuchsian_iff_forall_mem_exists_nhds` of Fuchsian subgroups of
  `PSL(2, ℝ)` (`main.tex:109-111`), subgroup inheritance `IsFuchsian.mono`, and discreteness of
  `PSL(2, ℤ)` and subgroups of `SL(2, ℤ)` projected to `PSL(2, ℝ)` (`main.tex:113`).
- Topological properties of the free locus `TauCeti.freeLocus Γ ℍ` for a Fuchsian group `Γ`
  (open, nonempty, dense, path-connected, locally compact, locally path-connected) and open
  embeddings of the unbranched quotients onto dense co-countable open subsets of `Γ \ ℍ` and
  `Γ' \ ℍ`.
- Covering-space structure `isCoveringMap_freeQuotientProj` on
  `freeQuotientProj hle : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ` via
  `IsOpen.trivializationDiscrete` and `IsFiberBundle.isCoveringMap`.
- Normal-core monodromy isomorphism `monodromyGroup_freeQuotientProj_equiv_quotientNormalCore`
  (`main.tex:116`), Corollary `normalIntersection` (`main.tex:118-119`), and the surjective
  homomorphism forms `monodromyGroup_freeQuotientProj_equiv_of_ker_eq` and
  `monodromyGroup_freeQuotientProj_ker_equiv`.
-/

public section

namespace Papers.arxiv_2103_10407

open Matrix Matrix.SpecialLinearGroup MulAction Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Topology

/-! ### Discreteness, neighborhood characterization, and subgroup inheritance -/

/-- A subgroup `Γ ≤ G` of a topological group carries the discrete subspace topology if and
only if every `γ ∈ Γ` admits a neighborhood `V` in `G` such that `V ∩ Γ = {γ}`. -/
theorem discreteTopology_subgroup_iff_forall_mem_exists_nhds {G : Type*} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    DiscreteTopology Γ ↔ ∀ γ ∈ Γ, ∃ V ∈ 𝓝 γ, V ∩ (Γ : Set G) = {γ} := by
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  constructor
  · intro hdisc γ hγ
    exact nhds_inter_eq_singleton_of_mem_discrete hdisc hγ
  · intro h
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun γ hγ ↦ ?_
    obtain ⟨V, hV, hVint⟩ := h γ hγ
    obtain ⟨U, hUV, hUopen, hγU⟩ := mem_nhds_iff.mp hV
    refine ⟨U, hUopen, Set.Subset.antisymm ?_ ?_⟩
    · intro x ⟨hxU, hxΓ⟩
      have hxV : x ∈ V ∩ (Γ : Set G) := ⟨hUV hxU, hxΓ⟩
      rwa [hVint] at hxV
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨hγU, hγ⟩

/-- A subgroup `Γ ≤ G` carries the discrete subspace topology if and only if every `γ ∈ Γ` has an
open neighborhood `V` in `G` such that `V ∩ Γ = {γ}`. -/
theorem discreteTopology_subgroup_iff_forall_mem_exists_isOpen {G : Type*} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    DiscreteTopology Γ ↔ ∀ γ ∈ Γ, ∃ V : Set G, IsOpen V ∧ V ∩ (Γ : Set G) = {γ} := by
  simpa only [SetLike.mem_coe] using
    (SetLike.isDiscrete_iff_discreteTopology (s := Γ)).symm.trans
      isDiscrete_iff_forall_mem_exists_isOpen

/-- Definition of a Fuchsian group (`main.tex:109-111`): `Γ ≤ PSL(2, ℝ)` is Fuchsian if and only
if every `γ ∈ Γ` has a neighborhood `V` in `PSL(2, ℝ)` satisfying `V ∩ Γ = {γ}`. -/
theorem isFuchsian_iff_forall_mem_exists_nhds (Γ : Subgroup PSL(2, ℝ)) :
    IsFuchsian Γ ↔ ∀ γ ∈ Γ, ∃ V ∈ 𝓝 γ, V ∩ (Γ : Set PSL(2, ℝ)) = {γ} := by
  rw [isFuchsian_iff, discreteTopology_subgroup_iff_forall_mem_exists_nhds]

/-- Open-neighborhood characterization of a Fuchsian group `Γ ≤ PSL(2, ℝ)`. -/
theorem isFuchsian_iff_forall_mem_exists_isOpen (Γ : Subgroup PSL(2, ℝ)) :
    IsFuchsian Γ ↔ ∀ γ ∈ Γ, ∃ V : Set PSL(2, ℝ), IsOpen V ∧ V ∩ (Γ : Set PSL(2, ℝ)) = {γ} := by
  rw [isFuchsian_iff, discreteTopology_subgroup_iff_forall_mem_exists_isOpen]

/-- A Fuchsian group carries the discrete subspace topology. -/
theorem IsFuchsian.discreteTopology {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    DiscreteTopology Γ :=
  (isFuchsian_iff Γ).mp hΓ

/-- Every subgroup of a Fuchsian group is Fuchsian (`main.tex:113`). -/
theorem IsFuchsian.mono {Γ' Γ : Subgroup PSL(2, ℝ)} (h : Γ' ≤ Γ) (hΓ : IsFuchsian Γ) :
    IsFuchsian Γ' := by
  rw [isFuchsian_iff]
  exact DiscreteTopology.of_subset hΓ.discreteTopology h

/-- The image of `PSL(2, ℤ)` in `PSL(2, ℝ)` is a Fuchsian group (`main.tex:113`). -/
theorem isFuchsian_psl2zToPSL2R_range : IsFuchsian psl2zToPSL2R.range := by
  rw [isFuchsian_iff]
  exact TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange.discreteTopology

/-- The image of `SL(2, ℤ)` in `PSL(2, ℝ)` is a Fuchsian group. -/
theorem isFuchsian_sl2zToPSL2R_range : IsFuchsian sl2zToPSL2R.range := by
  rw [TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  exact isFuchsian_psl2zToPSL2R_range

/-- The image in `PSL(2, ℝ)` of any subgroup of `SL(2, ℤ)` is a Fuchsian group
(`main.tex:113`). -/
theorem isFuchsian_map_sl2zToPSL2R (H : Subgroup SL(2, ℤ)) : IsFuchsian (H.map sl2zToPSL2R) :=
  IsFuchsian.mono (Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R H) isFuchsian_psl2zToPSL2R_range

/-- The level-two principal congruence subgroup `Γ(2)` in `PSL(2, ℝ)` is Fuchsian. -/
theorem isFuchsian_gammaTwoPSL : IsFuchsian gammaTwoPSL := by
  rw [gammaTwoPSL_def]
  exact isFuchsian_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2)

/-- Every subgroup `F_r ≤ Γ(2)` is Fuchsian. -/
theorem isFuchsian_freeSubgroup (r : ℕ) : IsFuchsian (freeSubgroup r) :=
  IsFuchsian.mono (freeSubgroup_le_gammaTwoPSL r) isFuchsian_gammaTwoPSL

/-! ### Topological properties of the free locus of a Fuchsian group -/

/-- A Fuchsian group is discrete and therefore countable. -/
theorem IsFuchsian.countable {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) : Countable Γ := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  infer_instance

/-- A Fuchsian group acts properly discontinuously on the upper half-plane. -/
theorem IsFuchsian.properlyDiscontinuousSMul {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    ProperlyDiscontinuousSMul Γ ℍ := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  infer_instance

/-- The free locus `TauCeti.freeLocus Γ ℍ` of a Fuchsian group is open in `ℍ`. -/
theorem isOpen_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    IsOpen (TauCeti.freeLocus Γ ℍ : Set ℍ) := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  exact TauCeti.isOpen_freeLocus Γ ℍ

/-- The elliptic fixed-point set `(TauCeti.freeLocus Γ ℍ)ᶜ` of a Fuchsian group is countable. -/
theorem countable_compl_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    ((TauCeti.freeLocus Γ ℍ : Set ℍ)ᶜ).Countable := by
  have : Countable Γ := hΓ.countable
  exact Subgroup.countable_compl_freeLocus Γ

/-- The free locus of a Fuchsian group is nonempty as a subset of `ℍ`. -/
theorem freeLocus_nonempty {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    (TauCeti.freeLocus Γ ℍ : Set ℍ).Nonempty := by
  have : Countable Γ := hΓ.countable
  exact Subgroup.freeLocus_nonempty Γ

/-- The free locus subtype of a Fuchsian group is nonempty. -/
theorem nonempty_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    Nonempty (TauCeti.freeLocus Γ ℍ) :=
  (freeLocus_nonempty hΓ).to_subtype

/-- The free locus of a Fuchsian group is dense in `ℍ`. -/
theorem dense_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    Dense (TauCeti.freeLocus Γ ℍ : Set ℍ) := by
  have h : Dense ((TauCeti.freeLocus Γ ℍ : Set ℍ)ᶜ)ᶜ :=
    (countable_compl_freeLocus hΓ).dense_compl_upperHalfPlane
  rwa [compl_compl] at h

/-- The free locus of a Fuchsian group is path-connected as a subset of `ℍ`. -/
theorem isPathConnected_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    IsPathConnected (TauCeti.freeLocus Γ ℍ : Set ℍ) := by
  have h : IsPathConnected ((TauCeti.freeLocus Γ ℍ : Set ℍ)ᶜ)ᶜ :=
    (countable_compl_freeLocus hΓ).isPathConnected_compl_upperHalfPlane
  rwa [compl_compl] at h

/-- The free locus of a Fuchsian group is a path-connected space. -/
theorem pathConnectedSpace_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    PathConnectedSpace (TauCeti.freeLocus Γ ℍ) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_freeLocus hΓ)

/-- The free locus of a Fuchsian group is locally compact. -/
theorem locallyCompactSpace_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    LocallyCompactSpace (TauCeti.freeLocus Γ ℍ) := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  infer_instance

/-- The free locus of a Fuchsian group is locally path-connected. -/
theorem locallyPathConnectedSpace_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    LocallyPathConnectedSpace (TauCeti.freeLocus Γ ℍ) :=
  (isOpen_freeLocus hΓ).locallyPathConnectedSpace

/-- Canonical homeomorphism `TauCeti.freeLocus Γ ℍ ≃ₜ restrictedFreeLocus hle` for `Γ' ≤ Γ`. -/
noncomputable def freeLocusHomeomorphRestricted {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    TauCeti.freeLocus Γ ℍ ≃ₜ restrictedFreeLocus hle where
  toFun := freeLocusToRestricted hle
  invFun := restrictedFreeLocusToFreeLocus hle
  left_inv := restrictedFreeLocusToFreeLocus_symm hle
  right_inv := freeLocusToRestricted_symm hle
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_subtype_val.congr fun z ↦ (coe_freeLocusToRestricted hle z).symm)
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_subtype_val.congr fun z ↦ (coe_restrictedFreeLocusToFreeLocus hle z).symm)

theorem freeLocusHomeomorphRestricted_def {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    freeLocusHomeomorphRestricted hle =
      { toFun := freeLocusToRestricted hle
        invFun := restrictedFreeLocusToFreeLocus hle
        left_inv := restrictedFreeLocusToFreeLocus_symm hle
        right_inv := freeLocusToRestricted_symm hle
        continuous_toFun := continuous_induced_rng.mpr
          (continuous_subtype_val.congr fun z ↦ (coe_freeLocusToRestricted hle z).symm)
        continuous_invFun := continuous_induced_rng.mpr
          (continuous_subtype_val.congr fun z ↦
            (coe_restrictedFreeLocusToFreeLocus hle z).symm) } := by
  rfl

@[simp]
theorem freeLocusHomeomorphRestricted_apply {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : TauCeti.freeLocus Γ ℍ) :
    freeLocusHomeomorphRestricted hle z = freeLocusToRestricted hle z := by
  rfl

@[simp]
theorem freeLocusHomeomorphRestricted_symm_apply {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) :
    (freeLocusHomeomorphRestricted hle).symm z = restrictedFreeLocusToFreeLocus hle z := by
  rfl

/-! ### Open embeddings of unbranched quotients and diagram compatibility -/

private theorem isOpenEmbedding_of_quotientMk_val {H : Subgroup PSL(2, ℝ)}
    (S : SubMulAction H ℍ) (hS_open : IsOpen (S : Set ℍ))
    (i : orbitRel.Quotient H S → orbitRel.Quotient H ℍ)
    (hi : ∀ z : S, i (Quotient.mk (orbitRel H S) z) = Quotient.mk (orbitRel H ℍ) z.1) :
    IsOpenEmbedding i := by
  let qS : S → orbitRel.Quotient H S := Quotient.mk (orbitRel H S)
  let qH : ℍ → orbitRel.Quotient H ℍ := Quotient.mk (orbitRel H ℍ)
  have hcont : Continuous i :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      ((continuous_quot_mk.comp continuous_subtype_val).congr fun z ↦ (hi z).symm)
  have hinj : Function.Injective i := by
    intro a b hab
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    change i (qS a) = i (qS b) at hab
    rw [hi a, hi b] at hab
    have hrel : orbitRel H ℍ a.1 b.1 := Quotient.exact hab
    rw [orbitRel_apply, mem_orbit_iff] at hrel
    obtain ⟨h, hh⟩ := hrel
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨h, Subtype.ext hh⟩))
  have hopen : IsOpenMap i := by
    intro U hU
    rw [← (isQuotientMap_quotient_mk' (s := orbitRel H ℍ)).isOpen_preimage]
    have hpre : qH ⁻¹' (i '' U) = Subtype.val '' (qS ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨q, hqU, hqi⟩
        induction q using Quotient.inductionOn' with | h z =>
        change i (qS z) = qH w at hqi
        rw [hi z] at hqi
        have hrel : orbitRel H ℍ z.1 w := Quotient.exact hqi
        rw [orbitRel_apply, mem_orbit_iff] at hrel
        obtain ⟨h, hw⟩ := hrel
        have hw_mem : w ∈ S := by
          rw [← inv_smul_eq_iff.mpr hw.symm]
          exact S.smul_mem h⁻¹ z.2
        refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
        have hqeq : qS ⟨w, hw_mem⟩ = qS z :=
          Quotient.sound (orbitRel_apply.mpr
            (mem_orbit_iff.mpr ⟨h⁻¹, Subtype.ext (inv_smul_eq_iff.mpr hw.symm)⟩))
        simpa [qS, hqeq] using hqU
      · rintro ⟨z, hzU, rfl⟩
        exact ⟨qS z, hzU, hi z⟩
    change IsOpen (qH ⁻¹' (i '' U))
    rw [hpre]
    exact hS_open.isOpenMap_subtype_val _ (hU.preimage continuous_quot_mk)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private theorem denseRange_of_quotientMk_val {H : Subgroup PSL(2, ℝ)}
    (S : SubMulAction H ℍ) (hS_dense : Dense (S : Set ℍ))
    (i : orbitRel.Quotient H S → orbitRel.Quotient H ℍ)
    (hi : ∀ z : S, i (Quotient.mk (orbitRel H S) z) = Quotient.mk (orbitRel H ℍ) z.1) :
    DenseRange i := by
  let qH : ℍ → orbitRel.Quotient H ℍ := Quotient.mk (orbitRel H ℍ)
  have hrange : Set.range i = qH '' (S : Set ℍ) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn' with | h z =>
      exact ⟨z.1, z.2, (hi z).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Quotient.mk (orbitRel H S) ⟨w, hw⟩, hi ⟨w, hw⟩⟩
  change Dense (Set.range i)
  rw [hrange]
  exact isQuotientMap_quotient_mk'.surjective.denseRange.dense_image continuous_quot_mk hS_dense

private theorem countable_compl_range_of_quotientMk_val {H : Subgroup PSL(2, ℝ)}
    (S : SubMulAction H ℍ) (hS_cnt : ((S : Set ℍ)ᶜ).Countable)
    (i : orbitRel.Quotient H S → orbitRel.Quotient H ℍ)
    (hi : ∀ z : S, i (Quotient.mk (orbitRel H S) z) = Quotient.mk (orbitRel H ℍ) z.1) :
    (Set.range i)ᶜ.Countable := by
  let qH : ℍ → orbitRel.Quotient H ℍ := Quotient.mk (orbitRel H ℍ)
  have hcompl : (Set.range i)ᶜ = qH '' (S : Set ℍ)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := Quotient.exists_rep x
      refine ⟨w, ?_, rfl⟩
      intro hwS
      exact hx ⟨Quotient.mk (orbitRel H S) ⟨w, hwS⟩, hi ⟨w, hwS⟩⟩
    · rintro ⟨w, hw, rfl⟩ ⟨q, hq⟩
      induction q using Quotient.inductionOn' with | h z =>
      change i (Quotient.mk (orbitRel H S) z) = qH w at hq
      rw [hi z] at hq
      have hrel : orbitRel H ℍ z.1 w := Quotient.exact hq
      rw [orbitRel_apply, mem_orbit_iff] at hrel
      obtain ⟨h, hzw⟩ := hrel
      rw [← inv_smul_eq_iff.mpr hzw.symm] at hw
      exact hw (S.smul_mem h⁻¹ z.2)
  change (Set.range i)ᶜ.Countable
  rw [hcompl]
  exact hS_cnt.image qH

/-- `freeLocusToQuotient Γ` is an open embedding of the unbranched quotient `Γ \ freeLocus Γ ℍ`
into `Γ \ ℍ`. -/
theorem isOpenEmbedding_freeLocusToQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    IsOpenEmbedding (freeLocusToQuotient Γ) :=
  isOpenEmbedding_of_quotientMk_val (TauCeti.freeLocus Γ ℍ) (isOpen_freeLocus hΓ)
    (freeLocusToQuotient Γ) (freeLocusToQuotient_mk Γ)

/-- The image of `freeLocusToQuotient Γ` is open in `Γ \ ℍ`. -/
theorem isOpen_range_freeLocusToQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    IsOpen (Set.range (freeLocusToQuotient Γ)) :=
  (isOpenEmbedding_freeLocusToQuotient hΓ).isOpen_range

/-- `freeLocusToQuotient Γ` has dense range in `Γ \ ℍ`. -/
theorem denseRange_freeLocusToQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    DenseRange (freeLocusToQuotient Γ) :=
  denseRange_of_quotientMk_val (TauCeti.freeLocus Γ ℍ) (dense_freeLocus hΓ)
    (freeLocusToQuotient Γ) (freeLocusToQuotient_mk Γ)

/-- The complement of the image of `freeLocusToQuotient Γ` in `Γ \ ℍ` is countable. -/
theorem countable_compl_range_freeLocusToQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    (Set.range (freeLocusToQuotient Γ))ᶜ.Countable :=
  countable_compl_range_of_quotientMk_val (TauCeti.freeLocus Γ ℍ) (countable_compl_freeLocus hΓ)
    (freeLocusToQuotient Γ) (freeLocusToQuotient_mk Γ)

/-- `restrictedFreeLocusToQuotient hle` is an open embedding of `Γ' \ freeLocus Γ ℍ` into
`Γ' \ ℍ`. -/
theorem isOpenEmbedding_restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) :
    IsOpenEmbedding (restrictedFreeLocusToQuotient hle) := by
  have hopen : IsOpen (restrictedFreeLocus hle : Set ℍ) := by
    rw [restrictedFreeLocus_carrier hle]
    exact isOpen_freeLocus hΓ
  exact isOpenEmbedding_of_quotientMk_val (restrictedFreeLocus hle) hopen
    (restrictedFreeLocusToQuotient hle) (restrictedFreeLocusToQuotient_mk hle)

/-- The image of `restrictedFreeLocusToQuotient hle` is open in `Γ' \ ℍ`. -/
theorem isOpen_range_restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) :
    IsOpen (Set.range (restrictedFreeLocusToQuotient hle)) :=
  (isOpenEmbedding_restrictedFreeLocusToQuotient hΓ hle).isOpen_range

/-- `restrictedFreeLocusToQuotient hle` has dense range in `Γ' \ ℍ`. -/
theorem denseRange_restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) :
    DenseRange (restrictedFreeLocusToQuotient hle) := by
  have hdense : Dense (restrictedFreeLocus hle : Set ℍ) := by
    rw [restrictedFreeLocus_carrier hle]
    exact dense_freeLocus hΓ
  exact denseRange_of_quotientMk_val (restrictedFreeLocus hle) hdense
    (restrictedFreeLocusToQuotient hle) (restrictedFreeLocusToQuotient_mk hle)

/-- The complement of the image of `restrictedFreeLocusToQuotient hle` in `Γ' \ ℍ` is
countable. -/
theorem countable_compl_range_restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) :
    (Set.range (restrictedFreeLocusToQuotient hle))ᶜ.Countable := by
  have hcnt : ((restrictedFreeLocus hle : Set ℍ)ᶜ).Countable := by
    rw [restrictedFreeLocus_carrier hle]
    exact countable_compl_freeLocus hΓ
  exact countable_compl_range_of_quotientMk_val (restrictedFreeLocus hle) hcnt
    (restrictedFreeLocusToQuotient hle) (restrictedFreeLocusToQuotient_mk hle)

/-- Function-level commutation of `branchQuotientProj hle` and `freeQuotientProj hle` with the
unbranched-locus inclusions. -/
theorem branchQuotientProj_comp_restrictedFreeLocusToQuotient_eq {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hle : Γ' ≤ Γ) :
    branchQuotientProj hle ∘ restrictedFreeLocusToQuotient hle =
      freeLocusToQuotient Γ ∘ freeQuotientProj hle := by
  funext q
  exact branchQuotientProj_comp_restrictedFreeLocusToQuotient hle q

/-- The preimage under `branchQuotientProj hle` of the unbranched locus in `Γ \ ℍ` is exactly
the image of `restrictedFreeLocusToQuotient hle` in `Γ' \ ℍ`. -/
theorem preimage_range_freeLocusToQuotient_eq_range_restrictedFreeLocusToQuotient
    {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    branchQuotientProj hle ⁻¹' Set.range (freeLocusToQuotient Γ) =
      Set.range (restrictedFreeLocusToQuotient hle) := by
  ext x
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn' with | h w =>
    rw [freeLocusToQuotient_mk] at hq
    change Quotient.mk (orbitRel Γ ℍ) w.1 =
      branchQuotientProj hle (Quotient.mk (orbitRel Γ' ℍ) z) at hq
    rw [branchQuotientProj_mk] at hq
    have hz : z ∈ TauCeti.freeLocus Γ ℍ :=
      (TauCeti.mem_freeLocus_iff_of_quotientMk_eq Γ ℍ hq.symm).mpr w.2
    exact ⟨Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle))
      ⟨z, (mem_restrictedFreeLocus_iff hle).mpr hz⟩, restrictedFreeLocusToQuotient_mk hle _⟩
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn' with | h w =>
    rw [Set.mem_preimage, ← hq, branchQuotientProj_comp_restrictedFreeLocusToQuotient]
    exact ⟨freeQuotientProj hle (Quotient.mk _ w), rfl⟩

/-! ### Covering map on the free locus -/

/-- The quotient projection from `TauCeti.freeLocus Γ ℍ` to `Γ \ freeLocus Γ ℍ` is a quotient
covering map for a Fuchsian group `Γ`. -/
theorem isQuotientCoveringMap_freeLocus {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    IsQuotientCoveringMap
      (Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ))) Γ := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  exact TauCeti.isQuotientCoveringMap_quotientMk_freeLocus Γ ℍ

/-- The free-locus quotient `Γ \ freeLocus Γ ℍ` is nonempty when `Γ` is Fuchsian. -/
theorem nonempty_freeLocusQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    Nonempty (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :=
  (nonempty_freeLocus hΓ).map (Quotient.mk _)

/-- The free-locus quotient `Γ \ freeLocus Γ ℍ` is path-connected when `Γ` is Fuchsian. -/
theorem pathConnectedSpace_freeLocusQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    PathConnectedSpace (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :=
  have : PathConnectedSpace (TauCeti.freeLocus Γ ℍ) := pathConnectedSpace_freeLocus hΓ
  Quotient.mk_surjective.pathConnectedSpace continuous_quot_mk

/-- The free-locus quotient `Γ \ freeLocus Γ ℍ` is locally compact when `Γ` is Fuchsian. -/
theorem locallyCompactSpace_freeLocusQuotient {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) :
    LocallyCompactSpace (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :=
  have : DiscreteTopology Γ := hΓ.discreteTopology
  MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

/-- Continuity of `freeQuotientProj hle` for any `Γ' ≤ Γ`. -/
theorem continuous_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    Continuous (freeQuotientProj hle) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  have hcomp : freeQuotientProj hle ∘ Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle)) =
      Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) ∘
        (freeLocusHomeomorphRestricted hle).symm := by
    funext z
    rw [Function.comp_apply, freeQuotientProj_mk, Function.comp_apply,
      freeLocusHomeomorphRestricted_symm_apply]
  change Continuous (freeQuotientProj hle ∘ Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle)))
  rw [hcomp]
  exact continuous_quot_mk.comp (freeLocusHomeomorphRestricted hle).symm.continuous

/-- Surjectivity of `freeQuotientProj hle` for any `Γ' ≤ Γ`. -/
theorem surjective_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    Function.Surjective (freeQuotientProj hle) := by
  intro x
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  exact ⟨Quotient.mk _ (freeLocusToRestricted hle z), by simp⟩

private noncomputable def freeLocusToQuotientSub {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : TauCeti.freeLocus Γ ℍ) : orbitRel.Quotient Γ' (restrictedFreeLocus hle) :=
  Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle)) (freeLocusHomeomorphRestricted hle z)

private lemma freeLocusToQuotientSub_continuous {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    Continuous (freeLocusToQuotientSub hle) :=
  continuous_quot_mk.comp (freeLocusHomeomorphRestricted hle).continuous

private lemma freeLocusToQuotientSub_isOpenMap {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    IsOpenMap (freeLocusToQuotientSub hle) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp
    (freeLocusHomeomorphRestricted hle).isOpenMap

private lemma freeLocusToQuotientSub_surjective {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    Function.Surjective (freeLocusToQuotientSub hle) :=
  Quotient.mk_surjective.comp (freeLocusHomeomorphRestricted hle).surjective

private lemma freeQuotientProj_comp_freeLocusToQuotientSub {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hle : Γ' ≤ Γ) (z : TauCeti.freeLocus Γ ℍ) :
    freeQuotientProj hle (freeLocusToQuotientSub hle z) =
      Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) z := by
  rw [freeLocusToQuotientSub, freeQuotientProj_mk, freeLocusHomeomorphRestricted_apply,
    restrictedFreeLocusToFreeLocus_symm]

private lemma freeLocusToRestricted_subgroup_smul {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (h : Γ') (z : TauCeti.freeLocus Γ ℍ) :
    freeLocusToRestricted hle ((⟨(h : PSL(2, ℝ)), hle h.2⟩ : Γ) • z) =
      h • freeLocusToRestricted hle z := by
  apply Subtype.ext
  rw [coe_freeLocusToRestricted, SubMulAction.val_smul, SubMulAction.val_smul,
    coe_freeLocusToRestricted, Subgroup.smul_def, Subgroup.smul_def]

private lemma freeLocusToQuotientSub_smul_eq {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (h : Γ') (z : TauCeti.freeLocus Γ ℍ) :
    freeLocusToQuotientSub hle ((⟨(h : PSL(2, ℝ)), hle h.2⟩ : Γ) • z) =
      freeLocusToQuotientSub hle z := by
  rw [freeLocusToQuotientSub, freeLocusHomeomorphRestricted_apply,
    freeLocusToRestricted_subgroup_smul]
  exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨h, rfl⟩))

private lemma exists_trivialization_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ)
    (x : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :
    let _ : TopologicalSpace (Γ ⧸ Γ'.subgroupOf Γ) := ⊥
    ∃ e : Bundle.Trivialization (Γ ⧸ Γ'.subgroupOf Γ) (freeQuotientProj hle),
      x ∈ e.baseSet := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  let _ : TopologicalSpace (Γ ⧸ Γ'.subgroupOf Γ) := ⊥
  have : DiscreteTopology (Γ ⧸ Γ'.subgroupOf Γ) := ⟨rfl⟩
  let q : TauCeti.freeLocus Γ ℍ → orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) :=
    Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ))
  have hq : IsQuotientCoveringMap q Γ := isQuotientCoveringMap_freeLocus hΓ
  obtain ⟨u₀, hu₀⟩ := hq.surjective x
  obtain ⟨W₀, hW₀, hdisjW⟩ := hq.disjoint u₀
  let U₀ : Set (TauCeti.freeLocus Γ ℍ) := interior W₀
  have hU₀_open : IsOpen U₀ := isOpen_interior
  have hu₀_U₀ : u₀ ∈ U₀ := mem_interior_iff_mem_nhds.mpr hW₀
  have hdisj : ∀ g : Γ, (g • U₀ ∩ U₀).Nonempty → g = 1 := by
    rintro g ⟨z, hz1, hz2⟩
    obtain ⟨y, hyU, rfl⟩ := Set.mem_smul_set.mp hz1
    exact hdisjW g ⟨g • y, ⟨y, interior_subset hyU, rfl⟩, interior_subset hz2⟩
  let V : Set (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) := q '' U₀
  have hV_open : IsOpen V := hq.isOpenQuotientMap.isOpenMap _ hU₀_open
  have h_sheet_well : ∀ g₁ g₂ : Γ, QuotientGroup.leftRel (Γ'.subgroupOf Γ) g₁ g₂ →
      freeLocusToQuotientSub hle '' (g₁⁻¹ • U₀) =
        freeLocusToQuotientSub hle '' (g₂⁻¹ • U₀) := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have hmem : ((g₁⁻¹ * g₂ : Γ) : PSL(2, ℝ)) ∈ Γ' := hrel
    have hsub : ∀ g₁' g₂' : Γ, ((g₁'⁻¹ * g₂' : Γ) : PSL(2, ℝ)) ∈ Γ' →
        freeLocusToQuotientSub hle '' (g₁'⁻¹ • U₀) ⊆
          freeLocusToQuotientSub hle '' (g₂'⁻¹ • U₀) := by
      intro a b hab y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx
      refine ⟨b⁻¹ • u, Set.smul_mem_smul_set hu, ?_⟩
      let kab : Γ' := ⟨((a⁻¹ * b : Γ) : PSL(2, ℝ)), hab⟩
      have hact : (⟨(kab : PSL(2, ℝ)), hle kab.2⟩ : Γ) • (b⁻¹ • u) = a⁻¹ • u := by
        rw [smul_smul]; congr 1; apply Subtype.ext; simp [kab]
      rw [← hact, freeLocusToQuotientSub_smul_eq hle kab (b⁻¹ • u)]
    refine Set.Subset.antisymm (hsub g₁ g₂ hmem) (hsub g₂ g₁ ?_)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv] using
      Γ'.inv_mem hmem
  let sheets : Γ ⧸ Γ'.subgroupOf Γ →
      Set (orbitRel.Quotient Γ' (restrictedFreeLocus hle)) :=
    Quotient.lift (fun g : Γ ↦ freeLocusToQuotientSub hle '' (g⁻¹ • U₀)) h_sheet_well
  have : Nonempty (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) →
      orbitRel.Quotient Γ' (restrictedFreeLocus hle)) :=
    ⟨fun _ ↦ freeLocusToQuotientSub hle u₀⟩
  refine ⟨hV_open.trivializationDiscrete sheets V ?_ ?_ ?_ ?_ ?_, ⟨u₀, hu₀_U₀, hu₀⟩⟩
  · intro c W hWV
    induction c using QuotientGroup.induction_on with | H g =>
    change IsOpen W ↔ IsOpen (freeQuotientProj hle ⁻¹' W ∩
      freeLocusToQuotientSub hle '' (g⁻¹ • U₀))
    have hsheet_open : IsOpen (freeLocusToQuotientSub hle '' (g⁻¹ • U₀)) :=
      freeLocusToQuotientSub_isOpenMap hle _ (hU₀_open.smul g⁻¹)
    refine ⟨fun hW ↦ (hW.preimage (continuous_freeQuotientProj hle)).inter hsheet_open,
      fun hpre ↦ ?_⟩
    rw [← hq.toIsQuotientMap.isOpen_preimage]
    have hS : IsOpen (q ⁻¹' W ∩ g⁻¹ • U₀) := by
      have hpull : IsOpen (freeLocusToQuotientSub hle ⁻¹'
          (freeQuotientProj hle ⁻¹' W ∩ freeLocusToQuotientSub hle '' (g⁻¹ • U₀))) :=
        hpre.preimage (freeLocusToQuotientSub_continuous hle)
      have hinter : freeLocusToQuotientSub hle ⁻¹'
          (freeQuotientProj hle ⁻¹' W ∩ freeLocusToQuotientSub hle '' (g⁻¹ • U₀)) ∩
          g⁻¹ • U₀ = q ⁻¹' W ∩ g⁻¹ • U₀ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage,
          freeQuotientProj_comp_freeLocusToQuotientSub]
        exact and_congr_left fun hw ↦ and_iff_left ⟨w, hw, rfl⟩
      exact hinter ▸ hpull.inter (hU₀_open.smul g⁻¹)
    have hcover : q ⁻¹' W = ⋃ k : Γ, k • (q ⁻¹' W ∩ g⁻¹ • U₀) := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.iUnion_subset fun k _ hw ↦ ?_)
      · obtain ⟨u, hu, hqu⟩ := hWV hw
        obtain ⟨m, hm⟩ := hq.apply_eq_iff_mem_orbit.mp hqu.symm
        dsimp only at hm
        refine Set.mem_iUnion.mpr ⟨m * g, Set.mem_smul_set.mpr ⟨g⁻¹ • u, ⟨?_, ?_⟩, ?_⟩⟩
        · rw [Set.mem_preimage, hq.map_smul, hqu]
          exact hw
        · exact Set.smul_mem_smul_set hu
        · rw [mul_smul, smul_inv_smul, hm]
      · obtain ⟨w', ⟨hw', -⟩, rfl⟩ := Set.mem_smul_set.mp hw
        rw [Set.mem_preimage, hq.map_smul]
        exact hw'
    rw [hcover]
    exact isOpen_iUnion fun k ↦ hS.smul k
  · intro c
    induction c using QuotientGroup.induction_on with | H g =>
    rintro y₁ hy₁ y₂ hy₂ hyeq
    obtain ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ := hy₁
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩ := hy₂
    simp only [freeQuotientProj_comp_freeLocusToQuotientSub] at hyeq
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.mp hyeq
    dsimp only at hk
    have hk' : (g * k * g⁻¹) • u₂ = u₁ := by
      rw [mul_smul, mul_smul, hk, smul_inv_smul]
    have hgk1 : g * k * g⁻¹ = 1 :=
      hdisj _ ⟨u₁, Set.mem_smul_set.mpr ⟨u₂, hu₂, hk'⟩, hu₁⟩
    have hk1 : k = 1 := by
      calc
        k = g⁻¹ * (g * k * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hgk1]
        _ = 1 := by simp
    rw [hk1, one_smul] at hk
    dsimp only
    rw [hk]
  · intro c
    induction c using QuotientGroup.induction_on with | H g =>
    rintro v ⟨u, hu, rfl⟩
    refine ⟨freeLocusToQuotientSub hle (g⁻¹ • u), ⟨g⁻¹ • u, Set.smul_mem_smul_set hu, rfl⟩, ?_⟩
    rw [freeQuotientProj_comp_freeLocusToQuotientSub]
    change q (g⁻¹ • u) = q u
    rw [hq.map_smul]
  · intro c₁ c₂ hne
    induction c₁ using QuotientGroup.induction_on with | H g₁ =>
    induction c₂ using QuotientGroup.induction_on with | H g₂ =>
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hy⟩
    have horb : freeLocusToQuotientSub hle (g₁⁻¹ • u₁) =
        freeLocusToQuotientSub hle (g₂⁻¹ • u₂) := hy.symm
    have hrel : orbitRel Γ' (restrictedFreeLocus hle)
        (freeLocusToRestricted hle (g₁⁻¹ • u₁))
        (freeLocusToRestricted hle (g₂⁻¹ • u₂)) := Quotient.exact horb
    rw [orbitRel_apply, mem_orbit_iff] at hrel
    obtain ⟨h, hh⟩ := hrel
    have hact : (g₁ * ⟨(h : PSL(2, ℝ)), hle h.2⟩ * g₂⁻¹) • u₂ = u₁ := by
      have hh' : ((h : PSL(2, ℝ)) • ((g₂⁻¹ : Γ) • (u₂ : ℍ))) =
          ((g₁⁻¹ : Γ) • (u₁ : ℍ)) := by
        have hval := congrArg Subtype.val hh
        simpa only [SubMulAction.val_smul, Subgroup.smul_def,
          coe_freeLocusToRestricted] using hval
      apply Subtype.ext
      calc
        ((g₁ * ⟨(h : PSL(2, ℝ)), hle h.2⟩ * g₂⁻¹ : Γ) • u₂ : ℍ)
            = (g₁ : PSL(2, ℝ)) • ((h : PSL(2, ℝ)) • ((g₂⁻¹ : Γ) • (u₂ : ℍ))) := by
              simp [mul_smul, Subgroup.smul_def]
        _ = (g₁ : PSL(2, ℝ)) • ((g₁⁻¹ : Γ) • (u₁ : ℍ)) := by rw [hh']
        _ = (u₁ : ℍ) := by simp [Subgroup.smul_def, ← mul_smul]
    have hk1 : g₁ * ⟨(h : PSL(2, ℝ)), hle h.2⟩ * g₂⁻¹ = 1 :=
      hdisj _ ⟨u₁, Set.mem_smul_set.mpr ⟨u₂, hu₂, hact⟩, hu₁⟩
    have hmem : g₁⁻¹ * g₂ ∈ Γ'.subgroupOf Γ := by
      have hk' : (⟨(h : PSL(2, ℝ)), hle h.2⟩ : Γ) = g₁⁻¹ * g₂ := by
        calc
          (⟨(h : PSL(2, ℝ)), hle h.2⟩ : Γ)
              = g₁⁻¹ * (g₁ * ⟨(h : PSL(2, ℝ)), hle h.2⟩ * g₂⁻¹) * g₂ := by group
          _ = g₁⁻¹ * 1 * g₂ := by rw [hk1]
          _ = g₁⁻¹ * g₂ := by simp
      rw [← hk']
      exact h.2
    exact hne (Quotient.sound (QuotientGroup.leftRel_apply.mpr hmem))
  · intro y hy
    obtain ⟨w, rfl⟩ := freeLocusToQuotientSub_surjective hle y
    rw [Set.mem_preimage, freeQuotientProj_comp_freeLocusToQuotientSub] at hy
    obtain ⟨u, hu, hqu⟩ := hy
    obtain ⟨d, hd⟩ := hq.apply_eq_iff_mem_orbit.mp hqu.symm
    dsimp only at hd
    refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk (d⁻¹ : Γ), w, ⟨u, hu, ?_⟩, rfl⟩
    simpa using hd

/-- The unbranched projection `freeQuotientProj hle : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ`
is a covering map whenever `Γ` is Fuchsian (`main.tex:116`). -/
theorem isCoveringMap_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    (hle : Γ' ≤ Γ) : IsCoveringMap (freeQuotientProj hle) := by
  let _ : TopologicalSpace (Γ ⧸ Γ'.subgroupOf Γ) := ⊥
  have : DiscreteTopology (Γ ⧸ Γ'.subgroupOf Γ) := ⟨rfl⟩
  exact IsFiberBundle.isCoveringMap (exists_trivialization_freeQuotientProj hΓ hle)

/-- `freeQuotientProj hle` is an open map when `Γ` is Fuchsian. -/
theorem isOpenMap_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    (hle : Γ' ≤ Γ) : IsOpenMap (freeQuotientProj hle) :=
  (isCoveringMap_freeQuotientProj hΓ hle).isOpenMap

/-- `freeQuotientProj hle` is a quotient map when `Γ` is Fuchsian. -/
theorem isQuotientMap_freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    (hle : Γ' ≤ Γ) : IsQuotientMap (freeQuotientProj hle) :=
  (isCoveringMap_freeQuotientProj hΓ hle).isQuotientMap (surjective_freeQuotientProj hle)

/-! ### Monodromy group of `freeQuotientProj` (`main.tex:116-119`) -/

private noncomputable def freeQuotientProjFiberEquiv {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀) :
    Γ ⧸ Γ'.subgroupOf Γ ≃ freeQuotientProj hle ⁻¹' {x₀} := by
  let q : TauCeti.freeLocus Γ ℍ → orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) :=
    Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ))
  have hq : IsQuotientCoveringMap q Γ := isQuotientCoveringMap_freeLocus hΓ
  have hmem (c : Γ) : freeQuotientProj hle (freeLocusToQuotientSub hle (c⁻¹ • u₀)) = x₀ := by
    rw [freeQuotientProj_comp_freeLocusToQuotientSub]
    exact (hq.map_smul c⁻¹).trans hu₀
  refine Equiv.ofBijective (Quotient.lift (fun c : Γ ↦
      (⟨freeLocusToQuotientSub hle (c⁻¹ • u₀), hmem c⟩ : freeQuotientProj hle ⁻¹' {x₀}))
      fun a b hab ↦ ?_) ⟨?_, ?_⟩
  · change QuotientGroup.leftRel (Γ'.subgroupOf Γ) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    let k : Γ' := ⟨((a⁻¹ * b : Γ) : PSL(2, ℝ)), hab⟩
    have hact : (⟨(k : PSL(2, ℝ)), hle k.2⟩ : Γ) • (b⁻¹ • u₀) = a⁻¹ • u₀ := by
      rw [smul_smul]; congr 1; apply Subtype.ext; simp [k]
    apply Subtype.ext
    dsimp only
    rw [← hact, freeLocusToQuotientSub_smul_eq hle k (b⁻¹ • u₀)]
  · intro c₁ c₂ hceq
    induction c₁ using QuotientGroup.induction_on with | H a =>
    induction c₂ using QuotientGroup.induction_on with | H b =>
    have hqeq : freeLocusToQuotientSub hle (a⁻¹ • u₀) =
        freeLocusToQuotientSub hle (b⁻¹ • u₀) := congrArg Subtype.val hceq
    have hrel : orbitRel Γ' (restrictedFreeLocus hle)
        (freeLocusToRestricted hle (a⁻¹ • u₀))
        (freeLocusToRestricted hle (b⁻¹ • u₀)) := Quotient.exact hqeq
    rw [orbitRel_apply, mem_orbit_iff] at hrel
    obtain ⟨k, hk⟩ := hrel
    have hact : (a * ⟨(k : PSL(2, ℝ)), hle k.2⟩ * b⁻¹) • u₀ = u₀ := by
      have hk' : ((k : PSL(2, ℝ)) • ((b⁻¹ : Γ) • (u₀ : ℍ))) =
          ((a⁻¹ : Γ) • (u₀ : ℍ)) := by
        have hval := congrArg Subtype.val hk
        simpa only [SubMulAction.val_smul, Subgroup.smul_def,
          coe_freeLocusToRestricted] using hval
      apply Subtype.ext
      calc
        ((a * ⟨(k : PSL(2, ℝ)), hle k.2⟩ * b⁻¹ : Γ) • u₀ : ℍ)
            = (a : PSL(2, ℝ)) • ((k : PSL(2, ℝ)) • ((b⁻¹ : Γ) • (u₀ : ℍ))) := by
              simp [mul_smul, Subgroup.smul_def]
        _ = (a : PSL(2, ℝ)) • ((a⁻¹ : Γ) • (u₀ : ℍ)) := by rw [hk']
        _ = (u₀ : ℍ) := by simp [Subgroup.smul_def, ← mul_smul]
    have hm1 : a * ⟨(k : PSL(2, ℝ)), hle k.2⟩ * b⁻¹ = 1 :=
      hq.isCancelSMul.right_cancel _ _ u₀ (by simpa using hact)
    have hmemab : a⁻¹ * b ∈ Γ'.subgroupOf Γ := by
      have hka : (⟨(k : PSL(2, ℝ)), hle k.2⟩ : Γ) = a⁻¹ * b := by
        calc
          (⟨(k : PSL(2, ℝ)), hle k.2⟩ : Γ)
              = a⁻¹ * (a * ⟨(k : PSL(2, ℝ)), hle k.2⟩ * b⁻¹) * b := by group
          _ = a⁻¹ * 1 * b := by rw [hm1]
          _ = a⁻¹ * b := by simp
      rw [← hka]
      exact k.2
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr hmemab)
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := freeLocusToQuotientSub_surjective hle y
    rw [Set.mem_preimage, Set.mem_singleton_iff,
      freeQuotientProj_comp_freeLocusToQuotientSub] at hy
    obtain ⟨d, hd⟩ := hq.apply_eq_iff_mem_orbit.mp (hy.trans hu₀.symm)
    dsimp only at hd
    refine ⟨QuotientGroup.mk (d⁻¹ : Γ), Subtype.ext ?_⟩
    dsimp only
    simp [hd]

private lemma freeQuotientProjFiberEquiv_apply {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    (hle : Γ' ≤ Γ) {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀) (c : Γ) :
    ((freeQuotientProjFiberEquiv hΓ hle u₀ hu₀ (QuotientGroup.mk c)) :
        orbitRel.Quotient Γ' (restrictedFreeLocus hle)) =
      freeLocusToQuotientSub hle (c⁻¹ • u₀) := by
  rfl

private noncomputable def fundamentalGroupToSubgroup {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀) :
    FundamentalGroup (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) x₀ →* Γ where
  toFun γ :=
    ((isQuotientCoveringMap_freeLocus hΓ).fundamentalGroupToMulOpposite ⟨u₀, hu₀⟩ γ).unop⁻¹
  map_one' := by simp
  map_mul' γ₁ γ₂ := by
    rw [map_mul, MulOpposite.unop_mul, _root_.mul_inv_rev]

private lemma fundamentalGroupToSubgroup_surjective {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀) :
    Function.Surjective (fundamentalGroupToSubgroup hΓ u₀ hu₀) := by
  have : PathConnectedSpace (TauCeti.freeLocus Γ ℍ) := pathConnectedSpace_freeLocus hΓ
  intro g
  obtain ⟨γ, hγ⟩ :=
    (isQuotientCoveringMap_freeLocus hΓ).fundamentalGroupToMulOpposite_surjective ⟨u₀, hu₀⟩
      (MulOpposite.op g⁻¹)
  refine ⟨γ, ?_⟩
  simp [fundamentalGroupToSubgroup, hγ]

private lemma monodromyPerm_fromPath_eq {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ)
    {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀)
    (γp : Path x₀ x₀) :
    let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γp)
    (isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀ γ =
      (freeQuotientProjFiberEquiv hΓ hle u₀ hu₀).permCongrHom
        (MulAction.toPermHom Γ (Γ ⧸ Γ'.subgroupOf Γ)
          (fundamentalGroupToSubgroup hΓ u₀ hu₀ γ)) := by
  intro γ
  let q : TauCeti.freeLocus Γ ℍ → orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) :=
    Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ))
  have hq : IsQuotientCoveringMap q Γ := isQuotientCoveringMap_freeLocus hΓ
  have hcov : IsCoveringMap (freeQuotientProj hle) := isCoveringMap_freeQuotientProj hΓ hle
  let e := freeQuotientProjFiberEquiv hΓ hle u₀ hu₀
  let Φ := fundamentalGroupToSubgroup hΓ u₀ hu₀
  have : ContinuousConstSMul Γ (TauCeti.freeLocus Γ ℍ) := hq.toContinuousConstSMul
  ext y
  obtain ⟨c, rfl⟩ := e.surjective y
  induction c using QuotientGroup.induction_on with | H c =>
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, e.symm_apply_apply,
    MulAction.toPermHom_apply]
  have he_mk (g : Γ) :
      (e (QuotientGroup.mk g)).1 = freeLocusToQuotientSub hle (g⁻¹ • u₀) :=
    freeQuotientProjFiberEquiv_apply hΓ hle u₀ hu₀ g
  change (hcov.monodromyPerm x₀ γ (e (QuotientGroup.mk c))).1 =
    (e (QuotientGroup.mk (Φ γ * c))).1
  rw [he_mk (Φ γ * c)]
  let Γ_E : C(unitInterval, TauCeti.freeLocus Γ ℍ) :=
    hq.isCoveringMap.liftPath γp u₀ (γp.source.trans hu₀.symm)
  let Γ_Y : C(unitInterval, orbitRel.Quotient Γ' (restrictedFreeLocus hle)) :=
    ⟨fun t ↦ freeLocusToQuotientSub hle (c⁻¹ • Γ_E t),
      (freeLocusToQuotientSub_continuous hle).comp
        ((continuous_const_smul c⁻¹).comp Γ_E.continuous)⟩
  have hpΓ : freeQuotientProj hle ∘ Γ_Y = γp := by
    ext t
    simp only [Function.comp_apply, Γ_Y, ContinuousMap.coe_mk]
    rw [freeQuotientProj_comp_freeLocusToQuotientSub]
    change q (c⁻¹ • Γ_E t) = γp t
    rw [hq.map_smul]
    exact congr_fun (hq.isCoveringMap.liftPath_lifts γp u₀ (γp.source.trans hu₀.symm)) t
  have hΓ0 : Γ_Y 0 = (e (QuotientGroup.mk c)).1 := by
    simp only [Γ_Y, ContinuousMap.coe_mk]
    rw [show Γ_E 0 = u₀ from hq.isCoveringMap.liftPath_zero ..]
    exact (he_mk c).symm
  have hΓ1 : Γ_E 1 = (Φ γ)⁻¹ • u₀ := by
    let e₀ : q ⁻¹' {x₀} := ⟨u₀, hu₀⟩
    have hmon_E : (hq.isCoveringMap.monodromy γ.asHom e₀ : TauCeti.freeLocus Γ ℍ) = Γ_E 1 :=
      hq.isCoveringMap.coe_monodromy_mk γp e₀
    have hsmul := hq.unop_fundamentalGroupToMulOpposite_smul (e := e₀) (γ := γ)
    rw [hmon_E] at hsmul
    dsimp only [Φ, fundamentalGroupToSubgroup, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [inv_inv]
    exact hsmul.symm
  have hmon := hcov.monodromy_eq_apply_one hpΓ hΓ0
  change (hcov.monodromy (Path.Homotopic.Quotient.mk γp) (e (QuotientGroup.mk c))).1 = _
  rw [hmon]
  simp only [Γ_Y, ContinuousMap.coe_mk]
  rw [hΓ1, ← mul_smul]
  congr 2
  exact (_root_.mul_inv_rev (Φ γ) c).symm

private lemma monodromyPerm_eq_permCongrHom_toPermHom {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ)
    {x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)}
    (u₀ : TauCeti.freeLocus Γ ℍ)
    (hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀)
    (γ : FundamentalGroup (orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) x₀) :
    (isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀ γ =
      (freeQuotientProjFiberEquiv hΓ hle u₀ hu₀).permCongrHom
        (MulAction.toPermHom Γ (Γ ⧸ Γ'.subgroupOf Γ)
          (fundamentalGroupToSubgroup hΓ u₀ hu₀ γ)) := by
  have hγ_rep : ∀ q' : Path.Homotopic.Quotient x₀ x₀,
      ∃ γp : Path x₀ x₀, q' = Path.Homotopic.Quotient.mk γp := fun q' ↦
    Quotient.inductionOn' q' fun γp ↦ ⟨γp, Path.Homotopic.Quotient.mk''_eq_mk γp⟩
  obtain ⟨γp, hγp⟩ := hγ_rep γ.toPath
  have hγ_sub : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γp) :=
    congrArg FundamentalGroup.fromPath hγp
  rw [hγ_sub]
  exact monodromyPerm_fromPath_eq hΓ hle u₀ hu₀ γp

/-- Membership characterization of the normal core of `Γ'` in `Γ` (`main.tex:116`):
`g ∈ (Γ'.subgroupOf Γ).normalCore` if and only if `γ⁻¹ * g * γ ∈ Γ'.subgroupOf Γ` for all
`γ : Γ`. -/
theorem mem_normalCore_subgroupOf_iff {Γ' Γ : Subgroup PSL(2, ℝ)} (g : Γ) :
    g ∈ (Γ'.subgroupOf Γ).normalCore ↔ ∀ γ : Γ, γ⁻¹ * g * γ ∈ Γ'.subgroupOf Γ := by
  rw [Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf]
  refine ⟨fun h γ ↦ ?_, fun h γ ↦ ?_⟩
  · simpa [MulAut.conj_apply] using h γ⁻¹
  · simpa [MulAut.conj_apply] using h γ⁻¹

/-- Explicit conjugate-intersection formula `⋂_{γ ∈ Γ} γ⁻¹ Γ' γ` for the normal core inside `Γ`
(`main.tex:116`). -/
theorem normalCore_subgroupOf_eq_iInf {Γ' Γ : Subgroup PSL(2, ℝ)} :
    (Γ'.subgroupOf Γ).normalCore =
      ⨅ γ : Γ, (Γ'.subgroupOf Γ).comap (MulAut.conj γ⁻¹).toMonoidHom := by
  ext g
  rw [mem_normalCore_subgroupOf_iff, Subgroup.mem_iInf]
  simp

/-- The normal core of `Γ'` in `Γ` is contained in `Γ'.subgroupOf Γ` (`main.tex:116`). -/
theorem normalCore_subgroupOf_le {Γ' Γ : Subgroup PSL(2, ℝ)} :
    (Γ'.subgroupOf Γ).normalCore ≤ Γ'.subgroupOf Γ :=
  Subgroup.normalCore_le _

/-- The normal core of `Γ'` in `Γ` is the largest normal subgroup of `Γ` contained in `Γ'`
(`main.tex:116`). -/
theorem le_normalCore_subgroupOf_of_normal {Γ' Γ : Subgroup PSL(2, ℝ)} {N : Subgroup Γ}
    [hN_norm : N.Normal] (hN : N ≤ Γ'.subgroupOf Γ) :
    N ≤ (Γ'.subgroupOf Γ).normalCore := by
  rw [Subgroup.normalCore_eq_iSup]
  exact le_iSup₂_of_le N hN_norm (le_iSup_of_le hN le_rfl)

/-- **General normal-core monodromy theorem** (`main.tex:116`): for Fuchsian groups `Γ' ≤ Γ`,
the monodromy group of the unbranched covering `freeQuotientProj hle : Γ' \ freeLocus Γ ℍ →
Γ \ freeLocus Γ ℍ` is canonically isomorphic to `Γ ⧸ (Γ'.subgroupOf Γ).normalCore`. -/
noncomputable def monodromyGroup_freeQuotientProj_equiv_quotientNormalCore
    {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ)
    (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :
    Γ ⧸ (Γ'.subgroupOf Γ).normalCore ≃*
      ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range := by
  let u₀ : TauCeti.freeLocus Γ ℍ := (Quotient.exists_rep x₀).choose
  have hu₀ : Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) u₀ = x₀ :=
    (Quotient.exists_rep x₀).choose_spec
  let θ : Γ →* Equiv.Perm (freeQuotientProj hle ⁻¹' {x₀}) :=
    (freeQuotientProjFiberEquiv hΓ hle u₀ hu₀).permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom Γ (Γ ⧸ Γ'.subgroupOf Γ))
  have hker : (Γ'.subgroupOf Γ).normalCore = θ.ker := by
    rw [Subgroup.normalCore_eq_ker]
    ext g
    simp [θ]
  have hrange : θ.range = ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range := by
    ext σ
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨γ, rfl⟩ := fundamentalGroupToSubgroup_surjective hΓ u₀ hu₀ g
      exact ⟨γ, by
        dsimp only [θ, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
        exact monodromyPerm_eq_permCongrHom_toPermHom hΓ hle u₀ hu₀ γ⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨fundamentalGroupToSubgroup hΓ u₀ hu₀ γ, by
        dsimp only [θ, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
        exact (monodromyPerm_eq_permCongrHom_toPermHom hΓ hle u₀ hu₀ γ).symm⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange θ).trans (MulEquiv.subgroupCongr hrange))

/-- **Corollary `normalIntersection`** (`main.tex:118-119`): when `Γ' ◁ Γ` (`(Γ'.subgroupOf
Γ).Normal`), the monodromy group of `freeQuotientProj hle` is isomorphic to `Γ ⧸ Γ'.subgroupOf
Γ`. -/
noncomputable def normalIntersection {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ)
    (hle : Γ' ≤ Γ) [(Γ'.subgroupOf Γ).Normal]
    (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :
    Γ ⧸ Γ'.subgroupOf Γ ≃*
      ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range :=
  (QuotientGroup.quotientMulEquivOfEq (Γ'.subgroupOf Γ).normalCore_eq_self.symm).trans
    (monodromyGroup_freeQuotientProj_equiv_quotientNormalCore hΓ hle x₀)

/-- Surjective-homomorphism form of `normalIntersection`: if `φ : Γ →* G` is surjective and
`Γ'.subgroupOf Γ = φ.ker` with `Γ' ≤ Γ`, then `G` is isomorphic to the monodromy group of
`freeQuotientProj hle`. -/
noncomputable def monodromyGroup_freeQuotientProj_equiv_of_ker_eq {G : Type*} [Group G]
    {Γ' Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) (hle : Γ' ≤ Γ) (φ : Γ →* G)
    (hφ : Function.Surjective φ) (hker : Γ'.subgroupOf Γ = φ.ker)
    (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :
    G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range :=
  have : (Γ'.subgroupOf Γ).Normal := hker ▸ inferInstance
  (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (normalIntersection hΓ hle x₀))

/-- Kernel realization of a quotient group as a monodromy group (`main.tex:156, 160`): for a
surjective homomorphism `φ : Γ →* G` from a Fuchsian group `Γ`, setting `Γ' := φ.ker.map
Γ.subtype`, `G` is isomorphic to the monodromy group of `freeQuotientProj`. -/
noncomputable def monodromyGroup_freeQuotientProj_ker_equiv {G : Type*} [Group G]
    {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsFuchsian Γ) (φ : Γ →* G)
    (hφ : Function.Surjective φ)
    (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)) :
    G ≃* ((isCoveringMap_freeQuotientProj hΓ
      (Subgroup.map_subtype_le φ.ker)).monodromyPerm x₀).range :=
  monodromyGroup_freeQuotientProj_equiv_of_ker_eq hΓ (Subgroup.map_subtype_le φ.ker) φ hφ
    (Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _) x₀

end Papers.arxiv_2103_10407
