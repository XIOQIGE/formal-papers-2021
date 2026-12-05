module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najmeh Khajoei, "Unified dynamical systems
   on coarse spaces", arXiv:2105.02729v1, https://arxiv.org/abs/2105.02729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.Coproduct
public import PaperLib.Topology.Coarse.PowerHyperspace
public import PaperLib.Topology.Coarse.CoarseGroup
public import PaperLib.Topology.Coarse.AbelianGroupDimension

/-!
# Preliminaries on Coarse Spaces, Coarse Groups, Asymptotic Dimension, and Hyperspaces

This module provides paper-level statements and proofs for the background definitions,
propositions, remarks, and theorems in Section 2, the finitary-coarse-structure portion of
Remark 3.2(i), and the hyperspace Propositions 3.13–3.14 of Najmeh Khajoei, *Unified dynamical
systems on coarse spaces* (`arXiv:2105.02729v1`, 2021), on canonical `PaperLib` coarse-geometry
carriers under standard Lean axioms.

## Main declarations

- **Coarse spaces and maps**: `def2_1_metricCoarse_base`, `def2_1_pseudoMetricCoarse_base`,
  `def2_2_product_base`, `def2_3_coproduct_controlled_iff`, `def2_4_subspace_controlled_iff`,
  `def2_4_subspace_controlled_inter_iff`, `def2_5_asymorphism_equiv`,
  `def2_5_asymorphicEmbedding_equiv`, `def2_5_coarseEquiv_equiv`,
  `asymorphism_iff_bijective_coarseEquiv`, `exists_asymorphism_iff_bijective_coarseEquiv`.
- **Coarse groups and group ideals**: `prop2_6_leftGroupCoarse_iff`,
  `def2_8_groupIdeal_iUnion_isSubgroup`, `def2_9_leftGroupEntourage_base`,
  `def2_9_leftGroupEntourage_image_singleton`, `prop2_10_inv_isAsymorphism`,
  `prop2_11_leftCoarseGroup_iff`, `remark2_12_discrete_and_bounded`, `remark2_12_finitary`,
  `remark2_12_leftInvariantPseudoMetric`.
- **Asymptotic dimension and finitary non-equivalence**: `def2_13_uniformlyBounded_iff`,
  `def2_15_uniformlyBounded_groupIdeal_iff`, `def2_16_scaleDisjoint_groupIdeal_iff`,
  `thm2_17_dranishnikovSmith_addCommGroup`, `thm2_17_dranishnikovSmith_commGroup`,
  `remark3_2_finitary_int_real_not_coarselyEquivalent`.
- **Coarse hyperspaces**: `prop3_13_powerset_coarseSpace`, `prop3_14_powerset_functoriality`,
  `prop3_14_powerset_asymorphism_equiv`.

## Source correspondence

- Definition 2.1 and metric coarse structure (`main.tex:81-104`): `def2_1_metricCoarse_base`,
  `def2_1_pseudoMetricCoarse_base`.
- Definition 2.2 (`main.tex:105-109`): `def2_2_product_base`.
- Definition 2.3 (`\label{n14}`, `main.tex:111-113`): `def2_3_coproduct_controlled_iff`.
- Definition 2.4 (`main.tex:116-118`): `def2_4_subspace_controlled_iff`,
  `def2_4_subspace_controlled_inter_iff`.
- Definition 2.5 (`\label{d1}`, `main.tex:120-136`): `def2_5_asymorphism_equiv`,
  `def2_5_asymorphicEmbedding_equiv`, `def2_5_coarseEquiv_equiv`,
  `asymorphism_iff_bijective_coarseEquiv`, `exists_asymorphism_iff_bijective_coarseEquiv`.
- Proposition 2.6 and Definition 2.7 (`\label{n7}`, `main.tex:153-159`):
  `prop2_6_leftGroupCoarse_iff`.
- Definition 2.8 (`\label{n12}`, `main.tex:162-168`): `def2_8_groupIdeal_iUnion_isSubgroup`.
- Definition 2.9 (`\label{n8}`, `main.tex:169-178`): `def2_9_leftGroupEntourage_base`,
  `def2_9_leftGroupEntourage_image_singleton`.
- Proposition 2.10 (`main.tex:179-181`): `prop2_10_inv_isAsymorphism`.
- Proposition 2.11 (`\label{n9}`, `main.tex:183-187`): `prop2_11_leftCoarseGroup_iff`.
- Remark 2.12 (`\label{n10}`, `main.tex:191-196`): `remark2_12_discrete_and_bounded`,
  `remark2_12_finitary`, `remark2_12_leftInvariantPseudoMetric`.
- Definition 2.13 (`main.tex:205-207`): `def2_13_uniformlyBounded_iff`.
- Definition 2.15 and Definition 2.16 (`main.tex:213-219`):
  `def2_15_uniformlyBounded_groupIdeal_iff`, `def2_16_scaleDisjoint_groupIdeal_iff`.
- Theorem 2.17 (`\label{n11}`, `main.tex:221-227`): `thm2_17_dranishnikovSmith_addCommGroup`,
  `thm2_17_dranishnikovSmith_commGroup`.
- Remark 3.2(i) finitary part (`main.tex:251`):
  `remark3_2_finitary_int_real_not_coarselyEquivalent`.
- Definition 3.12 and Proposition 3.13 (`main.tex:345-350`): `prop3_13_powerset_coarseSpace`.
- Proposition 3.14 (`\label{n17}`, `main.tex:351-357`): `prop3_14_powerset_functoriality`,
  `prop3_14_powerset_asymorphism_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02729

open CoarseSpace Set
open scoped NNReal ENNReal

/-! ### 1. Coarse Spaces and Maps -/

section CoarseSpacesAndMaps

/-- On an extended pseudometric space, the strips `S_r = ⋃ m, {m} × Metric.eball m (.ofReal r)`
for `r > 0` form a coarse base for the extended-metric coarse structure
`CoarseSpace.ofPseudoEMetricSpace M`. -/
theorem def2_1_metricCoarse_base (M : Type*) [PseudoEMetricSpace M] :
    @IsBase M (ofPseudoEMetricSpace M)
      {S : SetRel M M |
        ∃ r : ℝ, 0 < r ∧ S = ⋃ m : M, ({m} : Set M) ×ˢ Metric.eball m (ENNReal.ofReal r)} := by
  refine ⟨?_, ?_⟩
  · rintro S ⟨r, hr, rfl⟩
    let R : ℝ≥0 := ⟨r, hr.le⟩
    refine isControlled_ofPseudoEMetricSpace_iff.mpr ⟨R, ?_⟩
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Metric.mem_eball] at hxy
    rcases hxy with ⟨m, rfl, hm⟩
    have hcoe : (R : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
    change edist x y ≤ (R : ℝ≥0∞)
    rw [hcoe, edist_comm]
    exact hm.le
  · intro E hE
    obtain ⟨R, hR⟩ := isControlled_ofPseudoEMetricSpace_iff.mp hE
    refine ⟨⋃ m : M, ({m} : Set M) ×ˢ Metric.eball m (ENNReal.ofReal ((R : ℝ) + 1)),
      ⟨(R : ℝ) + 1, by positivity, rfl⟩, ?_⟩
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Metric.mem_eball]
    refine ⟨x, rfl, ?_⟩
    rw [edist_comm]
    calc
      edist x y ≤ (R : ℝ≥0∞) := hR (x, y) hxy
      _ < ENNReal.ofReal ((R : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_one (R : ℝ))

/-- On a pseudometric space, the strips `S_r = ⋃ m, {m} × Metric.ball m r` for `r > 0` form a
coarse base for the metric coarse structure `CoarseSpace.ofPseudoMetricSpace M`. -/
theorem def2_1_pseudoMetricCoarse_base (M : Type*) [PseudoMetricSpace M] :
    @IsBase M (ofPseudoMetricSpace M)
      {S : SetRel M M |
        ∃ r : ℝ, 0 < r ∧ S = ⋃ m : M, ({m} : Set M) ×ˢ Metric.ball m r} := by
  rw [ofPseudoMetricSpace_eq_ofPseudoEMetricSpace]
  convert def2_1_metricCoarse_base M using 2
  ext S
  constructor <;> rintro ⟨r, hr, rfl⟩ <;> refine ⟨r, hr, ?_⟩ <;>
    exact Set.iUnion_congr fun m ↦ by rw [Metric.eball_ofReal]

/-- For a family of coarse spaces `{M_i}_{i ∈ ι}`, the intersections
`⋂ i, (p_i × p_i)⁻¹(E_i)` of preimages of controlled relations form a coarse base for the
product coarse structure on `∀ i, M i`. -/
theorem def2_2_product_base {ι : Type*} (M : ι → Type*) [∀ i, CoarseSpace (M i)] :
    IsBase {F : SetRel (∀ i, M i) (∀ i, M i) |
      ∃ E : ∀ i, SetRel (M i) (M i), (∀ i, IsControlled (E i)) ∧
        F = ⋂ i : ι, Prod.map (Function.eval i) (Function.eval i) ⁻¹' (E i)} := by
  refine ⟨?_, ?_⟩
  · rintro F ⟨E, hE, rfl⟩
    refine isControlled_pi_iff.mpr fun i ↦ (hE i).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Set.mem_iInter.mp hp i
  · intro F hF
    refine ⟨⋂ i : ι, Prod.map (Function.eval i) (Function.eval i) ⁻¹'
      (Prod.map (Function.eval i) (Function.eval i) '' F),
      ⟨fun i ↦ Prod.map (Function.eval i) (Function.eval i) '' F,
        isControlled_pi_iff.mp hF, rfl⟩, ?_⟩
    intro p hp
    exact Set.mem_iInter.mpr fun i ↦ ⟨p, hp, rfl⟩

/-- Controlled relations for the coproduct coarse structure on `M ⊕ M'` are precisely the unions
`(inl × inl)(X) ∪ (inr × inr)(Y)` with `X` controlled on `M` and `Y` controlled on `M'`. -/
theorem def2_3_coproduct_controlled_iff {M M' : Type*} [CoarseSpace M] [CoarseSpace M']
    {E : SetRel (M ⊕ M') (M ⊕ M')} :
    IsControlled E ↔
      ∃ (X : SetRel M M) (Y : SetRel M' M'), IsControlled X ∧ IsControlled Y ∧
        E = (Prod.map Sum.inl Sum.inl '' X) ∪ (Prod.map Sum.inr Sum.inr '' Y) := by
  simpa [sumEntourage_def] using
    (isControlled_sum_iff (cX := ‹CoarseSpace M›) (cY := ‹CoarseSpace M'›) (E := E))

/-- Controlled relations for the subspace coarse structure on `N ⊆ M` are precisely the pullbacks
`(val × val)⁻¹(F)` of controlled relations `F` on `M`. -/
theorem def2_4_subspace_controlled_iff {M : Type*} [CoarseSpace M] {N : Set M}
    {E : SetRel N N} :
    IsControlled E ↔
      ∃ F : SetRel M M, IsControlled F ∧
        E = Prod.map (Subtype.val : N → M) Subtype.val ⁻¹' F := by
  constructor
  · intro hE
    refine ⟨Prod.map (Subtype.val : N → M) Subtype.val '' E,
      isControlled_subtype_iff.mp hE, ?_⟩
    exact (Set.preimage_image_eq E (Subtype.val_injective.prodMap Subtype.val_injective)).symm
  · rintro ⟨F, hF, rfl⟩
    exact isControlled_subtype_iff.mpr (hF.mono (Set.image_preimage_subset _ _))

/-- Pushing a subspace relation `E` on `N ⊆ M` into `M × M`, `E` is controlled iff its ambient
image equals `F ∩ (N ×ˢ N)` for some controlled relation `F` on `M`. -/
theorem def2_4_subspace_controlled_inter_iff {M : Type*} [CoarseSpace M] {N : Set M}
    {E : SetRel N N} :
    IsControlled E ↔
      ∃ F : SetRel M M, IsControlled F ∧
        Prod.map (Subtype.val : N → M) Subtype.val '' E = F ∩ (N ×ˢ N) := by
  rw [def2_4_subspace_controlled_iff]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, hF, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_preimage, Prod.map_apply, Set.mem_inter_iff, Set.mem_prod,
      Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨a, ha, b, hb, hab, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨hab, ha, hb⟩
    · rintro ⟨hxy, hx, hy⟩
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨F, hF, hEq⟩
    refine ⟨F, hF, ?_⟩
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hmem : (x, y) ∈ Prod.map (Subtype.val : N → M) Subtype.val '' E ↔ (x, y) ∈ F ∩ (N ×ˢ N) :=
      by rw [hEq]
    simpa [Set.mem_image, Prod.map_apply, hx, hy,
      (Subtype.val_injective.prodMap Subtype.val_injective).eq_iff] using hmem

/-- A bijection `e : M ≃ N` is an asymorphism (`IsBornologous e ∧ IsBornologous e.symm`) if and
only if `e` is both bornologous and effectively proper. -/
theorem def2_5_asymorphism_equiv {M N : Type*} [CoarseSpace M] [CoarseSpace N] (e : M ≃ N) :
    IsAsymorphism e ↔ IsBornologous e ∧ IsEffectivelyProper e :=
  isAsymorphism_iff_isCoarseEmbedding.trans
    isCoarseEmbedding_iff_isBornologous_and_isEffectivelyProper

/-- A map `f : M → N` is an asymorphic embedding (injective, bornologous, and effectively proper)
if and only if its corestriction to `Set.range f` with the subspace coarse structure is an
asymorphism. -/
theorem def2_5_asymorphicEmbedding_equiv {M N : Type*} [CoarseSpace M] [CoarseSpace N]
    (f : M → N) :
    IsAsymorphicEmbedding f ↔
      ∃ hf : Function.Injective f, IsAsymorphism (Equiv.ofInjective f hf) :=
  isAsymorphicEmbedding_iff_range_isAsymorphism

/-- A map `f : M → N` is a coarse equivalence (admitting a bornologous coarse inverse) if and only
if `f` is bornologous, effectively proper, and has coarsely dense (large) image in `N`. -/
theorem def2_5_coarseEquiv_equiv {M N : Type*} [CoarseSpace M] [CoarseSpace N] (f : M → N) :
    IsCoarseEquiv f ↔ IsBornologous f ∧ IsEffectivelyProper f ∧ IsCoarselyDense (Set.range f) := by
  rw [isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense,
    isCoarseEmbedding_iff_isBornologous_and_isEffectivelyProper, and_assoc]

/-- For a bijection `e : M ≃ N`, being an asymorphism is equivalent to being a coarse
equivalence. -/
theorem asymorphism_iff_bijective_coarseEquiv {M N : Type*} [CoarseSpace M] [CoarseSpace N]
    (e : M ≃ N) :
    IsAsymorphism e ↔ IsCoarseEquiv e :=
  isAsymorphism_iff_bijective_isCoarseEquiv

/-- Asymorphisms between coarse spaces are precisely the bijective coarse equivalences. -/
theorem exists_asymorphism_iff_bijective_coarseEquiv {M N : Type*} [CoarseSpace M] [CoarseSpace N]
    (f : M → N) :
    (∃ hf : Function.Bijective f, IsAsymorphism (Equiv.ofBijective f hf)) ↔
      Function.Bijective f ∧ IsCoarseEquiv f := by
  constructor
  · rintro ⟨hf, hasym⟩
    refine ⟨hf, ?_⟩
    simpa [Equiv.coe_ofBijective] using (asymorphism_iff_bijective_coarseEquiv _).mp hasym
  · rintro ⟨hf, hce⟩
    refine ⟨hf, (asymorphism_iff_bijective_coarseEquiv _).mpr ?_⟩
    simpa [Equiv.coe_ofBijective] using hce

end CoarseSpacesAndMaps

/-! ### 2. Coarse Groups and Group Ideals -/

section CoarseGroups

/-- A coarse structure on a group `G` is a left group coarse structure (`G · E` is controlled for
every controlled `E`) if and only if the family of left translations `{g * · | g ∈ G}` is
uniformly bornologous. -/
theorem prop2_6_leftGroupCoarse_iff (G : Type*) [Group G] [CoarseSpace G] :
    IsLeftGroupCoarse G ↔
      ∀ ⦃E : SetRel G G⦄, IsControlled E →
        ∃ F : SetRel G G, IsControlled F ∧ ∀ g : G, Prod.map (g * ·) (g * ·) '' E ⊆ F :=
  isLeftGroupCoarse_iff_uniformlyBornologous

/-- The union `⋃₀ I.sets` of a group ideal `I` on `G` is the carrier of the canonical subgroup
`I.toSubgroup` of `G`. -/
theorem def2_8_groupIdeal_iUnion_isSubgroup {G : Type*} [Group G] (I : GroupIdeal G) :
    (I.toSubgroup : Set G) = ⋃₀ I.sets :=
  I.coe_toSubgroup

/-- The left-invariant entourages `{E_H^l | H ∈ I}` form a coarse base for the left `I`-group
coarse structure on `G`. -/
theorem def2_9_leftGroupEntourage_base {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsBase G (ofGroupIdealLeft I) (leftGroupEntourage '' I.sets) :=
  isBase_ofGroupIdealLeft I

/-- For every subset `H` of a group `G` and element `g : G`, the `E_H^l`-ball around `g` is the
left coset `g H`. -/
theorem def2_9_leftGroupEntourage_image_singleton {G : Type*} [Group G] (H : Set G) (g : G) :
    (leftGroupEntourage H).image {g} = (g * ·) '' H :=
  leftGroupEntourage_image_singleton H g

/-- Group inversion `g ↦ g⁻¹` is an asymorphism from the left `I`-coarse group `(G, E_I^l)` to
the right `I`-coarse group `(G, E_I^r)`. -/
theorem prop2_10_inv_isAsymorphism {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsAsymorphism G G (ofGroupIdealLeft I) (ofGroupIdealRight I) (Equiv.inv G) :=
  isAsymorphism_inv_ofGroupIdealLeft_right I

/-- Nicas–Rosenthal characterization: a coarse structure on a group `G` makes `G` a left coarse
group if and only if it equals `ofGroupIdealLeft I` for the group ideal
`I = {E[{1}] | E is controlled}`. -/
theorem prop2_11_leftCoarseGroup_iff (G : Type*) [Group G] [CoarseSpace G] :
    IsLeftGroupCoarse G ↔
      ∃ I : GroupIdeal G,
        I.sets = {H : Set G | ∃ E : SetRel G G, IsControlled E ∧ H = E.image {1}} ∧
        ‹CoarseSpace G› = ofGroupIdealLeft I := by
  constructor
  · intro h
    refine ⟨groupIdealOfCoarse G, ?_, eq_ofGroupIdealLeft_groupIdealOfCoarse⟩
    ext H
    rw [GroupIdeal.mem_sets_iff, mem_groupIdealOfCoarse_iff]
    rfl
  · rintro ⟨I, _, hEq⟩
    rw [hEq]
    exact isLeftGroupCoarse_ofGroupIdealLeft I

/-- The trivial group ideals `GroupIdeal.bot G` (generated by `{1}`) and `GroupIdeal.top G` (all
subsets of `G`) generate the discrete coarse structure `⊥` and bounded coarse structure `⊤`,
respectively. -/
theorem remark2_12_discrete_and_bounded (G : Type*) [Group G] :
    ofGroupIdealLeft (GroupIdeal.bot G) = ⊥ ∧ ofGroupIdealLeft (GroupIdeal.top G) = ⊤ :=
  ⟨ofGroupIdealLeft_bot G, ofGroupIdealLeft_top G⟩

/-- Controlled relations in the finitary-group coarse structure on `G` are precisely the subsets
of `leftGroupEntourage H` for finite subsets `H ⊆ G`. -/
theorem remark2_12_finitary {G : Type*} [Group G] {E : SetRel G G} :
    @IsControlled G (ofGroupIdealLeft (GroupIdeal.finitary G)) E ↔
      ∃ H : Set G, H.Finite ∧ E ⊆ leftGroupEntourage H :=
  isControlled_ofGroupIdealLeft_finitary_iff

/-- For any left-invariant pseudometric on a group `G`, the metric-group coarse structure
generated by the ideal of bounded subsets coincides with the metric coarse structure. -/
theorem remark2_12_leftInvariantPseudoMetric {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y) :
    ofGroupIdealLeft (GroupIdeal.ofPseudoMetric hinv) = ofPseudoMetricSpace G :=
  ofGroupIdealLeft_ofPseudoMetric_eq hinv

end CoarseGroups

/-! ### 3. Asymptotic Dimension and Finitary Non-Equivalence -/

section AsymptoticDimensionAndFinitary

/-- A family `U` of subsets of a coarse space `M` is uniformly bounded if and only if there exists
a controlled relation `E` such that `U i ⊆ E[{u}]` for every `i` and every `u ∈ U i`. -/
theorem def2_13_uniformlyBounded_iff {M ι : Type*} [CoarseSpace M] {U : ι → Set M} :
    IsUniformlyBoundedFamily U ↔
      ∃ E : SetRel M M, IsControlled E ∧ ∀ i : ι, ∀ u ∈ U i, U i ⊆ E.image {u} := by
  rw [isUniformlyBoundedFamily_iff]
  constructor
  · intro hU
    refine ⟨⋃ i : ι, U i ×ˢ U i, hU, fun i u hu v hv ↦ ?_⟩
    exact ⟨u, Set.mem_singleton u, Set.mem_iUnion.mpr ⟨i, hu, hv⟩⟩
  · rintro ⟨E, hE, hU⟩
    refine hE.mono ?_
    rintro ⟨u, v⟩ huv
    rcases Set.mem_iUnion.mp huv with ⟨i, hu, hv⟩
    rcases hU i u hu hv with ⟨x, hx, hxv⟩
    rw [Set.mem_singleton_iff.mp hx] at hxv
    exact hxv

/-- A family `U` of subsets of a left `I`-coarse group `(G, ofGroupIdealLeft I)` is uniformly
bounded if and only if there exists `H ∈ I` such that `U i ⊆ u · H` for every `i` and every
`u ∈ U i`. -/
theorem def2_15_uniformlyBounded_groupIdeal_iff {G ι : Type*} [Group G] {I : GroupIdeal G}
    {U : ι → Set G} :
    @IsUniformlyBoundedFamily G ι (ofGroupIdealLeft I) U ↔
      ∃ H ∈ I, ∀ i : ι, ∀ u ∈ U i, U i ⊆ (u * ·) '' H := by
  rw [@def2_13_uniformlyBounded_iff G ι (ofGroupIdealLeft I) U]
  constructor
  · rintro ⟨E, hE, hU⟩
    obtain ⟨H, hH, hEH⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
    refine ⟨H, hH, fun i u hu ↦ ?_⟩
    calc
      U i ⊆ E.image {u} := hU i u hu
      _ ⊆ (leftGroupEntourage H).image {u} := fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hEH hxy⟩
      _ = (u * ·) '' H := leftGroupEntourage_image_singleton H u
  · rintro ⟨H, hH, hU⟩
    refine ⟨leftGroupEntourage H,
      isControlled_ofGroupIdealLeft_iff.mpr ⟨H, hH, Subset.rfl⟩, fun i u hu ↦ ?_⟩
    rw [leftGroupEntourage_image_singleton]
    exact hU i u hu

/-- In a group `G`, a family `U` is `leftGroupEntourage S`-disjoint if and only if for all
distinct indices `i ≠ j`, `U i` is disjoint from the `S`-thickening `U j · S`. -/
theorem def2_16_scaleDisjoint_groupIdeal_iff {G ι : Type*} [Group G] {S : Set G}
    {U : ι → Set G} :
    IsScaleDisjoint (leftGroupEntourage S) U ↔
      ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (U i) {x : G | ∃ v ∈ U j, ∃ s ∈ S, x = v * s} := by
  rw [isScaleDisjoint_iff]
  constructor
  · intro h i j hij
    refine Set.disjoint_left.mpr fun x hxi hxjs ↦ ?_
    rcases hxjs with ⟨v, hvj, s, hs, rfl⟩
    exact h hij.symm hvj hxi (mem_leftGroupEntourage_iff.mpr ⟨s, hs, rfl⟩)
  · intro h i j x y hij hxi hyj hxy
    rcases mem_leftGroupEntourage_iff.mp hxy with ⟨s, hs, hys⟩
    exact Set.disjoint_left.mp (h hij.symm) hyj ⟨x, hxi, s, hs, hys⟩

/-- Dranishnikov–Smith theorem for additive abelian groups: the asymptotic dimension of an
additive abelian group `G` with the finitary-group coarse structure equals its torsion-free rank
`torsionFreeRank G`. -/
theorem thm2_17_dranishnikovSmith_addCommGroup (G : Type*) [AddCommGroup G] :
    @asymptoticDim G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) = torsionFreeRank G :=
  asymptoticDim_finitary_addCommGroup G

/-- Dranishnikov–Smith theorem for multiplicative abelian groups: the asymptotic dimension of a
commutative group `G` with the finitary-group coarse structure equals its torsion-free rank
`commGroupTorsionFreeRank G`. -/
theorem thm2_17_dranishnikovSmith_commGroup (G : Type*) [CommGroup G] :
    @asymptoticDim G (ofGroupIdealLeft (GroupIdeal.finitary G)) = commGroupTorsionFreeRank G :=
  asymptoticDim_finitary_commGroup G

/-- Under their finitary-group coarse structures, `ℤ` has asymptotic dimension `1`, `ℝ` has
asymptotic dimension `⊤`, and therefore `(ℤ, finitary)` and `(ℝ, finitary)` are not coarsely
equivalent. -/
theorem remark3_2_finitary_int_real_not_coarselyEquivalent :
    @asymptoticDim ℤ (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℤ)) = 1 ∧
      @asymptoticDim ℝ (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℝ)) = ⊤ ∧
      ¬ @IsCoarselyEquivalent ℤ ℝ
        (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℤ))
        (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℝ)) :=
  ⟨asymptoticDim_finitary_int, asymptoticDim_finitary_real,
    not_isCoarselyEquivalent_finitary_int_real⟩

end AsymptoticDimensionAndFinitary

/-! ### 4. Coarse Hyperspaces -/

section CoarseHyperspaces

/-- For any coarse space `M`, the powerset coarse structure `CoarseSpace.powerset M` on `Set M` is
a coarse structure with base `{powerExpRel E | IsControlled E}`. -/
theorem prop3_13_powerset_coarseSpace (M : Type*) [CoarseSpace M] :
    @IsBase (Set M) (powerset M) (powerExpRel '' {E : SetRel M M | IsControlled E}) :=
  isBase_setOf_isControlled.powerExpRel_image

/-- Functoriality of the full-powerset coarse hyperspace `exp`: for any map `f : M → M'` between
coarse spaces, `f` is (i) bornologous, (ii) effectively proper, (iii) an asymorphism, or (iv) a
coarse equivalence if and only if `Set.image f : Set M → Set M'` has the corresponding property. -/
theorem prop3_14_powerset_functoriality {M M' : Type*} [CoarseSpace M] [CoarseSpace M']
    (f : M → M') :
    (IsBornologous f ↔
      @IsBornologous (Set M) (Set M') (powerset M) (powerset M') (Set.image f)) ∧
    (IsEffectivelyProper f ↔
      @IsEffectivelyProper (Set M) (Set M') (powerset M) (powerset M') (Set.image f)) ∧
    ((∃ hf : Function.Bijective f, IsAsymorphism (Equiv.ofBijective f hf)) ↔
      (∃ hF : Function.Bijective (Set.image f),
        @IsAsymorphism (Set M) (Set M') (powerset M) (powerset M')
          (Equiv.ofBijective (Set.image f) hF))) ∧
    (IsCoarseEquiv f ↔
      @IsCoarseEquiv (Set M) (Set M') (powerset M) (powerset M') (Set.image f)) := by
  refine ⟨isBornologous_image_iff, isEffectivelyProper_image_iff, ?_, isCoarseEquiv_image_iff⟩
  rw [exists_asymorphism_iff_bijective_coarseEquiv,
    @exists_asymorphism_iff_bijective_coarseEquiv (Set M) (Set M') (powerset M) (powerset M'),
    bijective_image_iff, isCoarseEquiv_image_iff]

/-- Bundled-equivalence form of hyperspace asymorphism functoriality: a bijection `e : M ≃ M'` is
an asymorphism if and only if `powersetEquiv e : Set M ≃ Set M'` is an asymorphism. -/
theorem prop3_14_powerset_asymorphism_equiv {M M' : Type*} [CoarseSpace M] [CoarseSpace M']
    (e : M ≃ M') :
    IsAsymorphism e ↔
      @IsAsymorphism (Set M) (Set M') (powerset M) (powerset M') (powersetEquiv e) :=
  isAsymorphism_powersetEquiv_iff

end CoarseHyperspaces

end Papers.arxiv_2105_02729
