/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04210.GateDefs
public import Papers.arxiv_2110_04210.LieAlgebraProjector

import PaperLib.Algebra.Lie.UnitarySimple
import PaperLib.Geometry.Lie.MostowCompact.Theorem
import Papers.arxiv_2110_04210.Errata
import TauCeti.Geometry.Lie.Adjoint.Compact

/-!
# Subgroup Universality and Membership Problems for Quantum Gates

Formalization under standard Lean axioms of Subsections 3.2 and 3.3 (`Paper.tex` L627–1087) of
`arXiv:2110.04210`. The intended-domain non-vacuity witnesses on `SU(3)` live in
`Papers.arxiv_2110_04210.SubgroupWitnesses`.

## Main declarations

* `Papers.arxiv_2110_04210.connectedLieSubgroup_eq_closure_lieExp`,
  `Papers.arxiv_2110_04210.coe_connectedLieSubgroup_eq_wordClosure_lieExp`,
  `Papers.arxiv_2110_04210.eq_connectedLieSubgroup_of_range_lieMapToHom_eq`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_image_lieExp_subalgebra`,
  `Papers.arxiv_2110_04210.adCommutant_eq_adGroupCentralizer_integralLeaf`:
  Lie subalgebra–subgroup and centralizer correspondence lemmas.
* `Papers.arxiv_2110_04210.isClosed_integralLeafSubgroup_of_isSemisimple`,
  `Papers.arxiv_2110_04210.lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple`:
  Mostow's closedness lemma and Lie-algebra recovery for semisimple integral leaf subgroups of
  compact Lie groups.
* `Papers.arxiv_2110_04210.subgroup_universality_problem`,
  `Papers.arxiv_2110_04210.derivedSeries_one_u_eq_su`,
  `Papers.arxiv_2110_04210.simple_subalgebra_u_le_su`,
  `Papers.arxiv_2110_04210.not_groupAlgebraCommute_iff_not_subset_center_subgroup`,
  `Papers.arxiv_2110_04210.not_groupAlgebraCommute_gateClosure_iff_exists_wordSet`:
  Subgroup universality criterion on `SU(N)` and accompanying remarks.
* `Papers.arxiv_2110_04210.subset_gateClosure_iff_gateClosure_eq_union`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_eq_of_gateClosure_eq`,
  `Papers.arxiv_2110_04210.membership_problem_group`,
  `Papers.arxiv_2110_04210.membership_problem_group2`,
  `Papers.arxiv_2110_04210.membership_problem_group2_printed_diagram`:
  Necessary condition and solutions to the quantum gate membership problem on `SU(N)`.

## Source correspondence

In `Paper.tex` (`arXiv:2110.04210`), Subsections 3.2–3.3
(L627–1087):
* `` (L630–640): `connectedLieSubgroup_eq_closure_lieExp`,
  `coe_connectedLieSubgroup_eq_wordClosure_lieExp`,
  `eq_connectedLieSubgroup_of_range_lieMapToHom_eq`.
* `` (L641–671): `adGroupCentralizer_image_lieExp_subalgebra`,
  `adCommutant_eq_adGroupCentralizer_integralLeaf`.
* `` (L672–687): `isClosed_integralLeafSubgroup_of_isSemisimple`,
  `lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple`.
* `` (L701–811): `subgroup_universality_problem`.
* `` and remarks (L812–848): `derivedSeries_one_u_eq_su`,
  `simple_subalgebra_u_le_su`, `not_groupAlgebraCommute_iff_not_subset_center_subgroup`,
  `not_groupAlgebraCommute_gateClosure_iff_exists_wordSet`.
* `` (L861–908): `subset_gateClosure_iff_gateClosure_eq_union`,
  `adGroupCentralizer_eq_of_gateClosure_eq`.
* `` (L952–1001): `membership_problem_group`.
* `` (L1003–1076): `membership_problem_group2`,
  `membership_problem_group2_printed_diagram`.

## Formalization Notes

* ``, `` (`Paper.tex` L919–923, L1003–1020): as shown
  in `Errata.lean` (`erratum_membership_group2_su_inconsistent`), the printed top-row equality
  `C(Ad_{S₁}) = C(Ad_{S₂})` is jointly inconsistent with `C(Ad_{S₂}) = C(ad_{X₂})` and
  `C(ad_{X₂}) < C(ad_{X₁})` because `C(ad_{X₁}) ≤ C(Ad_{exp(X₁)})` always holds. The paper's proof
  (L1021–1076) never uses `C(Ad_{S₁}) = C(Ad_{S₂})`; `membership_problem_group2` formalizes the
  non-vacuous theorem obtained by dropping that top-row equality, while
  `membership_problem_group2_printed_diagram` records the literal printed diagram implication.
-/

public section

noncomputable section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2110_04210

/-! ### 1. Subalgebra–Subgroup Correspondence, Centralizer Correspondence, and Mostow's Lemma -/

section CorrespondenceAndMostow

open TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section GeneralCorrespondence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [T2Space K]

/-- **Subalgebra–subgroup correspondence** (``): for a Hausdorff smooth
finite-dimensional real Lie group `K` and Lie subalgebra `𝔤 ≤ Lie(K)`, the connected Lie subgroup
`G = 𝔤.integralLeafSubgroup` equals `Subgroup.closure (lieExp '' 𝔤)`. -/
theorem connectedLieSubgroup_eq_closure_lieExp
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    𝔤.integralLeafSubgroup (I := I) =
      Subgroup.closure (lieExp (I := I) '' (𝔤 : Set (LeftInvariantDerivation I K))) :=
  𝔤.integralLeafSubgroup_eq_closure_lieExp

/-- **Word-closure subalgebra–subgroup correspondence** (``): since
`lieExp '' 𝔤` is symmetric under inversion (`(lieExp X)⁻¹ = lieExp (-X)`), the carrier of
`𝔤.integralLeafSubgroup` equals the finite-word closure `wordClosure (lieExp '' 𝔤)`. -/
theorem coe_connectedLieSubgroup_eq_wordClosure_lieExp
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    (𝔤.integralLeafSubgroup (I := I) : Set K) =
      wordClosure (lieExp (I := I) '' (𝔤 : Set (LeftInvariantDerivation I K))) := by
  rw [connectedLieSubgroup_eq_closure_lieExp, ← wordClosure_eq_subgroup_closure_of_inv_mem]
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨-X, 𝔤.neg_mem hX, lieExp_neg X⟩

/-- **Uniqueness of connected Lie subgroups** (``): any connected immersed
Lie subgroup presentation `d` of `G ≤ K` whose differential has range `𝔤` satisfies
`G = 𝔤.integralLeafSubgroup`. -/
theorem eq_connectedLieSubgroup_of_range_lieMapToHom_eq
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)} {G : Subgroup K}
    (d : ImmersedLieSubgroupData I G) (hd : d.lieMapToHom.range = 𝔤) :
    G = 𝔤.integralLeafSubgroup (I := I) :=
  LieSubalgebra.eq_integralLeafSubgroup_of_range_lieMapToHom_eq d hd

/-- For any Lie subalgebra `𝔤 ≤ Lie(K)` of a Hausdorff smooth finite-dimensional real Lie group
`K`, the group adjoint centralizer of `lieExp '' 𝔤` equals `adCommutant ℝ _ 𝔤`. -/
theorem adGroupCentralizer_image_lieExp_subalgebra
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    adGroupCentralizer (I := I) (lieExp (I := I) '' (𝔤 : Set (LeftInvariantDerivation I K))) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _) := by
  rw [← adGroupCentralizer_wordClosure, ← coe_connectedLieSubgroup_eq_wordClosure_lieExp,
    adGroupCentralizer_integralLeafSubgroup]

/-- **Centralizer correspondence** (``): for a Hausdorff smooth
finite-dimensional real Lie group `K`, a Lie subalgebra `𝔤 ≤ Lie(K)`, and its connected Lie
subgroup `G = 𝔤.integralLeafSubgroup`, `C_{gl(k)}(ad_𝔤) = C_{gl(k)}(Ad_G)`. -/
theorem adCommutant_eq_adGroupCentralizer_integralLeaf
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _) =
      adGroupCentralizer (I := I) (𝔤.integralLeafSubgroup (I := I) : Set K) := by
  calc LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _)
      = adGroupCentralizer (I := I) (lieExp (I := I) '' (𝔤 : Set _)) :=
        (adGroupCentralizer_image_lieExp_subalgebra 𝔤).symm
    _ = adGroupCentralizer (I := I) (wordClosure (lieExp (I := I) '' (𝔤 : Set _))) :=
        (adGroupCentralizer_wordClosure _).symm
    _ = adGroupCentralizer (I := I) (𝔤.integralLeafSubgroup (I := I) : Set K) := by
        rw [coe_connectedLieSubgroup_eq_wordClosure_lieExp]

end GeneralCorrespondence

section MostowLemma

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K]
  [CompactSpace K] [T2Space K]

/-- **Mostow's closedness lemma** (``): for a compact Hausdorff smooth
finite-dimensional real Lie group `K` modelled without boundary and a semisimple Lie subalgebra
`𝔤 ≤ Lie(K)`, the connected Lie subgroup `G = 𝔤.integralLeafSubgroup` is closed in `K`. -/
theorem isClosed_integralLeafSubgroup_of_isSemisimple
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSemisimple ℝ 𝔤] :
    IsClosed (𝔤.integralLeafSubgroup (I := I) : Set K) := by
  let d := 𝔤.integralLeafImmersedData (I := I)
  have hd : d.lieMapToHom.range = 𝔤 := 𝔤.range_lieMapToHom_integralLeafImmersedData
  have _ : LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range := hd.symm ▸ inferInstance
  exact LieGroup.isClosed_of_isSemisimple d

/-- **Mostow Lie-algebra identification** (``): under the hypotheses of
`isClosed_integralLeafSubgroup_of_isSemisimple`, the ambient subgroup Lie algebra
`lieSubalgebraOfSubgroup (𝔤.integralLeafSubgroup)` equals `𝔤`. -/
theorem lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSemisimple ℝ 𝔤] :
    lieSubalgebraOfSubgroup (I := I) (𝔤.integralLeafSubgroup (I := I)) = 𝔤 := by
  let d := 𝔤.integralLeafImmersedData (I := I)
  have hd : d.lieMapToHom.range = 𝔤 := 𝔤.range_lieMapToHom_integralLeafImmersedData
  have _ : LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range := hd.symm ▸ inferInstance
  exact (LieGroup.range_lieMapToHom_eq_lieSubalgebraOfSubgroup d).symm.trans hd

end MostowLemma

end CorrespondenceAndMostow

/-! ### 2. Subgroup Universality Problem and Remarks -/

section SubgroupUniversality

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma nontrivial_of_isSimple {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSimple R L] : Nontrivial L :=
  not_subsingleton_iff_nontrivial.mp fun h ↦
    LieAlgebra.IsSimple.non_abelian (R := R) (L := L) ⟨fun _ _ ↦ h.elim _ _⟩

private lemma derivedSeries_one_eq_top_of_isSimple {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieAlgebra.IsSimple R L] :
    LieAlgebra.derivedSeries R L 1 = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.derivedSeries R L 1) with hbot | htop
  · exfalso
    refine LieAlgebra.IsSimple.non_abelian (R := R) (L := L) ⟨fun a b ↦ ?_⟩
    have hmem : ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R L 1 :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  · exact htop

private lemma isSemisimple_of_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {g₁ g₂ : LieSubalgebra R L} (h : g₁ = g₂) [hs : LieAlgebra.IsSemisimple R g₂] :
    LieAlgebra.IsSemisimple R g₁ := by
  subst h; exact hs

private lemma isSimple_of_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {g₁ g₂ : LieSubalgebra R L} (h : g₁ = g₂) [hs : LieAlgebra.IsSimple R g₂] :
    LieAlgebra.IsSimple R g₁ := by
  subst h; exact hs

private lemma nontrivial_of_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {g₁ g₂ : LieSubalgebra R L} (h : g₁ = g₂) [hn : Nontrivial g₂] :
    Nontrivial g₁ := by
  subst h; exact hn

private lemma center_eq_bot_of_isSimple (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSimple R L] :
    LieAlgebra.center R L = ⊥ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.center R L) with hc | hc
  · exact hc
  · exfalso
    refine LieAlgebra.IsSimple.non_abelian (R := R) (L := L) ⟨fun a b ↦ ?_⟩
    have hb : b ∈ LieAlgebra.center R L := by rw [hc]; exact LieSubmodule.mem_top b
    exact (LieModule.mem_maxTrivSubmodule R L L b).mp hb a

private lemma Ad_mem_lieSubalgebraOfSubgroup_of_isClosed
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [T2Space K]
    {H : Subgroup K} (hH : IsClosed (H : Set K)) {h : K} (hh : h ∈ H)
    {w : LeftInvariantDerivation I K} (hw : w ∈ lieSubalgebraOfSubgroup (I := I) H) :
    Ad (I := I) h w ∈ lieSubalgebraOfSubgroup (I := I) H := by
  refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
  have hs : t • Ad (I := I) h w = Ad (I := I) h (t • w) := (map_smul _ t w).symm
  rw [hs, ← conj_lieExp]
  exact H.mul_mem (H.mul_mem hh ((mem_lieSubalgebraOfSubgroup hH).mp hw t)) (H.inv_mem hh)

private lemma finite_of_lieSubalgebraOfSubgroup_eq_bot
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [T2Space K]
    {H : Subgroup K} (hH_closed : IsClosed (H : Set K)) (hH_compact : IsCompact (H : Set K))
    (hbot : lieSubalgebraOfSubgroup (I := I) H = ⊥) : Finite H := by
  have : DiscreteTopology H :=
    (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hH_closed).mpr hbot
  exact Set.finite_coe_iff.mpr (hH_compact.finite ⟨inferInstance⟩)

private lemma not_groupAlgebraCommute_integralLeafSubgroup_inter_nhds_of_isSimple
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K]
    [CompactSpace K] [T2Space K]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSimple ℝ 𝔤]
    {B : Set K} (hB : B ∈ 𝓝 (1 : K)) :
    ¬ GroupAlgebraCommute (I := I) ((𝔤.integralLeafSubgroup (I := I) : Set K) ∩ B)
      (𝔤 : Set _) := by
  intro hcomm
  rw [groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup] at hcomm
  let G := 𝔤.integralLeafSubgroup (I := I)
  let d := 𝔤.integralLeafImmersedData (I := I)
  have hd : d.lieMapToHom.range = 𝔤 := 𝔤.range_lieMapToHom_integralLeafImmersedData
  have : LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range := isSemisimple_of_eq hd
  have : Nontrivial 𝔤 := nontrivial_of_isSimple (R := ℝ) (L := 𝔤)
  have : Nontrivial d.lieMapToHom.range := nontrivial_of_eq hd
  have : Finite (Subgroup.center G) := LieGroup.finite_center_of_isSemisimple d
  let toCenter : ↑((G : Set K) ∩ B) → Subgroup.center G := fun x ↦
    ⟨⟨x.1, x.2.1⟩, Subgroup.mem_center_iff.mpr fun g ↦
      Subtype.ext (hcomm x.1 x.2 g.1 g.2).symm⟩
  have hinj : Function.Injective toCenter := fun x y hxy ↦
    Subtype.ext (congrArg (fun z : Subgroup.center G ↦ (z.1 : K)) hxy)
  have hfin : ((G : Set K) ∩ B).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective toCenter hinj)
  exact (LieGroup.infinite_inter_nhds_one_of_nontrivial d hB) hfin

private lemma finite_or_eq_integralLeafSubgroup_of_isSimple
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K]
    [CompactSpace K] [T2Space K]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSimple ℝ 𝔤]
    {H : Subgroup K} (hH_closed : IsClosed (H : Set K)) (hH_compact : IsCompact (H : Set K))
    (hH_le_G : H ≤ 𝔤.integralLeafSubgroup (I := I))
    (hcent_HG : adGroupCentralizer (I := I) (H : Set K) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _)) :
    Finite H ∨ H = 𝔤.integralLeafSubgroup (I := I) := by
  let 𝔥 := lieSubalgebraOfSubgroup (I := I) H
  have h𝔥_le_𝔤 : 𝔥 ≤ 𝔤 :=
    (lieSubalgebraOfSubgroup_mono hH_le_G).trans
      (lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple 𝔤).le
  have hbr := lie_mem_of_adGroupCentralizer_eq_adCommutant hcent_HG
    (W := 𝔥.toSubmodule) fun h hh w hw ↦
      Ad_mem_lieSubalgebraOfSubgroup_of_isClosed hH_closed hh hw
  let J : LieIdeal ℝ 𝔤 :=
    { carrier := {x : 𝔤 | (x : LeftInvariantDerivation I K) ∈ 𝔥}
      zero_mem' := 𝔥.zero_mem
      add_mem' := fun ha hb ↦ 𝔥.add_mem ha hb
      smul_mem' := fun r {_} ha ↦ 𝔥.smul_mem r ha
      lie_mem := fun {x _} hy ↦ hbr x.1 x.2 _ hy }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with hJ_bot | hJ_top
  · left
    have h𝔥_bot : 𝔥 = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
      have hwJ : (⟨w, h𝔥_le_𝔤 hw⟩ : 𝔤) ∈ J := hw
      rw [hJ_bot, LieSubmodule.mem_bot] at hwJ
      rw [LieSubalgebra.mem_bot]
      exact congrArg Subtype.val hwJ
    exact finite_of_lieSubalgebraOfSubgroup_eq_bot (I := I) hH_closed hH_compact h𝔥_bot
  · right
    have h𝔤_le_𝔥 : 𝔤 ≤ 𝔥 := fun x hx ↦
      (SetLike.ext_iff.mp hJ_top ⟨x, hx⟩).mpr (LieSubmodule.mem_top _)
    exact le_antisymm hH_le_G
      (LieSubalgebra.integralLeafSubgroup_le_of_le_lieSubalgebraOfSubgroup hH_closed h𝔤_le_𝔥)

section SpecialUnitarySubgroupUniversality

open scoped Matrix.SpecialUnitaryGroup

/-- **Subgroup universality theorem** (``): for
`K = Matrix.specialUnitaryGroup N ℂ`, `X ⊆ Lie(K)` generating a simple Lie subalgebra `𝔤`,
`G = 𝔤.integralLeafSubgroup`, `Y ⊆ 𝔤`, `S = lieExp '' Y`, and `H = gateClosure S`, we have `H = G`
if and only if `C_{gl(k)}(Ad_S) = C_{gl(k)}(ad_X)` and `H ∩ B_K` does not commute with `X`. -/
theorem subgroup_universality_problem
    {N : Type*} [Fintype N] [DecidableEq N]
    (X : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)))
    [LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) X)]
    {Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ))}
    (hY : Y ⊆ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) X : Set _)) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let 𝔤 := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X
    let G := 𝔤.integralLeafSubgroup (I := I)
    let S : Set K := lieExp (I := I) '' Y
    let H := gateClosure S
    H = G ↔
      adGroupCentralizer (I := I) S =
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X ∧
      ¬ GroupAlgebraCommute (I := I) ((H : Set K) ∩ suCenterBall N) X := by
  intro K I 𝔤 G S H
  have hAd_S : adGroupCentralizer (I := I) S = adGroupCentralizer (I := I) (H : Set K) :=
    (adGroupCentralizer_gateClosure (I := I) S).symm
  have had_X : LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X =
      adGroupCentralizer (I := I) (G : Set K) :=
    (LieAlgebra.adCommutant_lieSpan X).symm.trans
      (adCommutant_eq_adGroupCentralizer_integralLeaf 𝔤)
  have hG_closed : IsClosed (G : Set K) := isClosed_integralLeafSubgroup_of_isSemisimple 𝔤
  have hS_sub_G : S ⊆ (G : Set K) := by
    rintro _ ⟨y, hy, rfl⟩
    exact LieSubalgebra.lieExp_mem_integralLeafSubgroup (hY hy)
  have hH_le_G : H ≤ G := (gateClosure_le_iff hG_closed).mpr hS_sub_G
  constructor
  · intro hHG
    refine ⟨hAd_S.trans ((congrArg (fun M : Subgroup K ↦ adGroupCentralizer (I := I) (M : Set K))
      hHG).trans had_X.symm), fun hcomm ↦ ?_⟩
    have hcomm' : GroupAlgebraCommute (I := I) ((G : Set K) ∩ suCenterBall N) (𝔤 : Set _) :=
      (groupAlgebraCommute_lieSpan_iff (I := I) _ X).mpr <|
        hcomm.mono (Set.inter_subset_inter_left _ (congrArg SetLike.coe hHG.symm).subset)
          Subset.rfl
    exact not_groupAlgebraCommute_integralLeafSubgroup_inter_nhds_of_isSimple (I := I) (K := ↥K)
      𝔤 (suCenterBall_mem_nhds_one N) hcomm'
  · rintro ⟨hcent, hncomm⟩
    have hcent_HG : adGroupCentralizer (I := I) (H : Set K) =
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _) :=
      hAd_S.symm.trans (hcent.trans (LieAlgebra.adCommutant_lieSpan X).symm)
    rcases finite_or_eq_integralLeafSubgroup_of_isSimple (I := I) (K := ↥K) 𝔤
        (isClosed_gateClosure S) (isCompact_gateClosure S) hH_le_G hcent_HG with hfin | hHG
    · exfalso
      have : Finite H := hfin
      have hcomm_𝔤 := groupAlgebraCommute_inter_suCenterBall_of_finite 𝔤 H hcent_HG
      exact hncomm (hcomm_𝔤.mono Subset.rfl LieSubalgebra.subset_lieSpan)
    · exact hHG

end SpecialUnitarySubgroupUniversality

section Remarks

/-- **Derived subalgebra of `u(N)`** (``): for every finite index type `N`, the
derived ideal `[u(N), u(N)]` mapped into `Matrix N N ℂ` equals `su(N)`. -/
theorem derivedSeries_one_u_eq_su (N : Type*) [Fintype N] [DecidableEq N] :
    (LieAlgebra.derivedSeries ℝ (u N) 1).toLieSubalgebra.map (u N).incl = su N := by
  rw [← LieSubalgebra.toSubmodule_inj]
  refine le_antisymm derivedSeries_one_u_le_su ?_
  by_cases hN : Fintype.card N ≤ 1
  · intro A hA
    have hsub : Subsingleton (su N) := by
      refine ⟨fun X Y ↦ Subtype.ext ?_⟩
      rcases isEmpty_or_nonempty N with hE | ⟨⟨i₀⟩⟩
      · ext i; exact (hE.false i).elim
      · have _ : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hN
        let _ : Unique N := ⟨⟨i₀⟩, fun i ↦ Subsingleton.elim i i₀⟩
        have hX := trace_eq_zero_of_mem_su X.2; have hY := trace_eq_zero_of_mem_su Y.2
        simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton] at hX hY
        ext i j; rw [Subsingleton.elim i default, Subsingleton.elim j default, hX, hY]
    have hA0 : (⟨A, hA⟩ : su N) = 0 := hsub.elim _ _
    have hA_eq : A = 0 := congrArg Subtype.val hA0
    rw [hA_eq]; exact Submodule.zero_mem _
  · have _ : LieAlgebra.IsSimple ℝ (su N) := isSimple_su (by omega : 2 ≤ Fintype.card N)
    have hperf : LieAlgebra.derivedSeries ℝ (su N) 1 = ⊤ :=
      derivedSeries_one_eq_top_of_isSimple (R := ℝ) (L := su N)
    let e := LieSubalgebra.equivOfLe (su_le_u N)
    have hperf' : LieAlgebra.derivedSeries ℝ ((su N).ofLe (su_le_u N)) 1 = ⊤ := by
      have hmap := LieIdeal.derivedSeries_map_eq (f := e.toLieHom) 1 e.surjective
      rw [hperf, ← LieHom.idealRange_eq_map,
        e.toLieHom.idealRange_eq_top_of_surjective e.surjective] at hmap
      exact hmap.symm
    intro A hA
    exact ⟨⟨A, su_le_u N hA⟩, LieAlgebra.perfect_le_derivedSeries_one _ hperf'
      ((LieSubalgebra.mem_ofLe (su_le_u N) ⟨A, su_le_u N hA⟩).mpr hA), rfl⟩

/-- **No-`U(N)` extension remark** (``): every simple real Lie subalgebra `𝔭 ≤ u(N)`
is perfect (`[𝔭, 𝔭] = ⊤`) and therefore lies in `[u(N), u(N)] = su(N)`. -/
theorem simple_subalgebra_u_le_su {N : Type*} [Fintype N] [DecidableEq N]
    {𝔭 : LieSubalgebra ℝ (Matrix N N ℂ)} (h𝔭 : 𝔭 ≤ u N) [LieAlgebra.IsSimple ℝ 𝔭] :
    LieAlgebra.derivedSeries ℝ 𝔭 1 = ⊤ ∧
      𝔭 ≤ (LieAlgebra.derivedSeries ℝ (u N) 1).toLieSubalgebra.map (u N).incl ∧
      𝔭 ≤ su N := by
  have hperf : LieAlgebra.derivedSeries ℝ 𝔭 1 = ⊤ :=
    derivedSeries_one_eq_top_of_isSimple (R := ℝ) (L := 𝔭)
  have hsu : 𝔭 ≤ su N := le_su_of_le_u_of_perfect h𝔭 hperf
  exact ⟨hperf, by rwa [derivedSeries_one_u_eq_su], hsu⟩

section RemarkSubgroupCenter

open scoped Matrix.SpecialUnitaryGroup

/-- **Center-of-`G` reformulation remark** (`Paper.tex` L819–834): under the setup of
`subgroup_universality_problem` (`[LieAlgebra.IsSimple ℝ 𝔤]` and `Y ⊆ 𝔤`), `H ≤ G` and
`H ∩ B_K` fails to commute with `X` if and only if `H ∩ B_K` is not contained in `C_G(G)`
(`subgroupCentralizer G G = Subgroup.center G`), or equivalently does not centralize `G`. -/
theorem not_groupAlgebraCommute_iff_not_subset_center_subgroup
    {N : Type*} [Fintype N] [DecidableEq N]
    (X : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)))
    [LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) X)]
    {Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ))}
    (hY : Y ⊆ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) X : Set _)) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let 𝔤 := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X
    let G := 𝔤.integralLeafSubgroup (I := I)
    let S : Set K := lieExp (I := I) '' Y
    let H := gateClosure S
    (¬ GroupAlgebraCommute (I := I) ((H : Set K) ∩ suCenterBall N) X ↔
      ¬ ((H : Set K) ∩ suCenterBall N ⊆
        Subtype.val '' (subgroupCentralizer G (G : Set K) : Set G))) ∧
    (Subtype.val '' (subgroupCentralizer G (G : Set K) : Set G) =
      Subtype.val '' (Subgroup.center G : Set G)) ∧
    (¬ GroupAlgebraCommute (I := I) ((H : Set K) ∩ suCenterBall N) X ↔
      ¬ ∀ g ∈ (H : Set K) ∩ suCenterBall N, ∀ x ∈ G, Commute g x) := by
  intro K I 𝔤 G S H
  have hG_closed : IsClosed (G : Set K) := isClosed_integralLeafSubgroup_of_isSemisimple 𝔤
  have hH_le_G : H ≤ G := (gateClosure_le_iff hG_closed).mpr <| by
    rintro _ ⟨y, hy, rfl⟩
    exact LieSubalgebra.lieExp_mem_integralLeafSubgroup (hY hy)
  have hiff_comm : GroupAlgebraCommute (I := I) ((H : Set K) ∩ suCenterBall N) X ↔
      ∀ g ∈ (H : Set K) ∩ suCenterBall N, ∀ x ∈ G, Commute g x := by
    rw [← groupAlgebraCommute_lieSpan_iff,
      groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup]
  have hiff_sub : (∀ g ∈ (H : Set K) ∩ suCenterBall N, ∀ x ∈ G, Commute g x) ↔
      (H : Set K) ∩ suCenterBall N ⊆
        Subtype.val '' (subgroupCentralizer G (G : Set K) : Set G) := by
    refine ⟨fun h g hg ↦
        ⟨⟨g, hH_le_G hg.1⟩, mem_subgroupCentralizer_iff.mpr fun x hx ↦ (h g hg x hx).eq, rfl⟩,
      fun h g hg x hx ↦ ?_⟩
    obtain ⟨g', hg', rfl⟩ := h hg
    exact (mem_subgroupCentralizer_iff.mp hg') x hx
  exact ⟨not_congr (hiff_comm.trans hiff_sub),
    by rw [subgroupCentralizer_self_eq_center],
    not_congr hiff_comm⟩

/-- **Finite-word length witness remark** (`Paper.tex` L835–848): `gateClosure S ∩ suCenterBall N`
fails to commute with `X` if and only if there exists a word length `n : ℕ` such that
`wordSet S n ∩ suCenterBall N` fails to commute with `X`. -/
theorem not_groupAlgebraCommute_gateClosure_iff_exists_wordSet
    {N : Type*} [Fintype N] [DecidableEq N]
    (S : Set (Matrix.specialUnitaryGroup N ℂ))
    (X : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ))) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    ¬ GroupAlgebraCommute (I := I) ((gateClosure S : Set K) ∩ suCenterBall N) X ↔
      ∃ n : ℕ, ¬ GroupAlgebraCommute (I := I) (wordSet S n ∩ suCenterBall N) X := by
  intro K I
  refine ⟨fun hnot ↦ ?_, fun ⟨n, hn⟩ hcomm ↦
    hn (hcomm.mono (Set.inter_subset_inter_left _ (wordSet_subset_gateClosure S n)) Subset.rfl)⟩
  by_contra hall; push Not at hall
  apply hnot
  rw [groupAlgebraCommute_iff]
  let ρ := continuousAdjointRepresentation (I := I) (G := K)
  have hρ_cont : Continuous ρ :=
    (contMDiff_continuousAdjointRepresentation (I := I) (G := K)).continuous
  let C_X : Set K := ⋂ x ∈ X, {g : K | ρ g x = x}
  have hC_closed : IsClosed C_X := isClosed_biInter fun x _ ↦
    isClosed_eq ((ContinuousLinearMap.apply ℝ _ x).continuous.comp hρ_cont) continuous_const
  have hword_sub : wordClosure S ∩ suCenterBall N ⊆ C_X := by
    rintro g ⟨hgw, hgb⟩
    obtain ⟨n, hgn⟩ := mem_wordClosure_iff.mp hgw
    exact Set.mem_iInter₂.mpr fun x hx ↦
      (continuousAdjointRepresentation_apply g x).trans
        (groupAlgebraCommute_iff.mp (hall n) g ⟨hgn, hgb⟩ x hx)
  intro g hg x hx
  have hg_cl : g ∈ closure (wordClosure S ∩ suCenterBall N) := by
    have hg1 : g ∈ closure (wordClosure S) := (coe_gateClosure S).subset hg.1
    rw [mem_closure_iff] at hg1 ⊢
    intro U hU hgU
    obtain ⟨w, hwU, hwW⟩ := hg1 (U ∩ suCenterBall N)
      (hU.inter (isOpen_suCenterBall N)) ⟨hgU, hg.2⟩
    exact ⟨w, hwU.1, hwW, hwU.2⟩
  have hmem : g ∈ {z : K | ρ z x = x} :=
    Set.mem_iInter₂.mp (closure_minimal hword_sub hC_closed hg_cl) x hx
  exact (continuousAdjointRepresentation_apply g x).symm.trans hmem

end RemarkSubgroupCenter

end Remarks

end SubgroupUniversality

/-! ### 3. Quantum Gate Membership Problem -/

section MembershipProblem

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Reformulation of gate membership (`Paper.tex` L861–862): in a compact topological group `K`,
`T ⊆ gateClosure S₁` if and only if `gateClosure S₁ = gateClosure (S₁ ∪ T)`. -/
theorem subset_gateClosure_iff_gateClosure_eq_union
    {K : Type*} [TopologicalSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    (S₁ T : Set K) :
    T ⊆ (gateClosure S₁ : Set K) ↔ gateClosure S₁ = gateClosure (S₁ ∪ T) :=
  ⟨fun hT ↦ le_antisymm (gateClosure_mono Set.subset_union_left)
      ((gateClosure_le_iff (isClosed_gateClosure S₁)).mpr
        (Set.union_subset (subset_gateClosure S₁) hT)),
    fun heq ↦ heq ▸ (Set.subset_union_right.trans (subset_gateClosure (S₁ ∪ T)))⟩

/-- **Necessary condition for gate membership** (``): in a compact smooth
finite-dimensional real Lie group `K`, if `gateClosure S₁ = gateClosure (S₁ ∪ T)`, then
`adGroupCentralizer S₁ = adGroupCentralizer (S₁ ∪ T)`. -/
theorem adGroupCentralizer_eq_of_gateClosure_eq
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [IsTopologicalGroup K]
    [LieGroup I ∞ K] [CompactSpace K] {S₁ T : Set K}
    (hH : gateClosure S₁ = gateClosure (S₁ ∪ T)) :
    adGroupCentralizer (I := I) S₁ = adGroupCentralizer (I := I) (S₁ ∪ T) := by
  calc adGroupCentralizer (I := I) S₁
      = adGroupCentralizer (I := I) (gateClosure S₁ : Set K) :=
        (adGroupCentralizer_gateClosure (I := I) S₁).symm
    _ = adGroupCentralizer (I := I) (gateClosure (S₁ ∪ T) : Set K) := by rw [hH]
    _ = adGroupCentralizer (I := I) (S₁ ∪ T) :=
        adGroupCentralizer_gateClosure (I := I) (S₁ ∪ T)

section SpecialUnitaryMembership

open scoped Matrix.SpecialUnitaryGroup

/-- **First group membership theorem** (``): on
`K = Matrix.specialUnitaryGroup N ℂ`, let `S₁ = lieExp '' X₁`, `T = lieExp '' Y`, `S₂ = S₁ ∪ T`,
`X₂ = X₁ ∪ Y`, `𝔤ᵢ = lieSpan Xᵢ`, `Gᵢ = 𝔤ᵢ.integralLeafSubgroup`, and `Hᵢ = gateClosure Sᵢ`. If `𝔤₂`
is simple, `C(Ad_{S₁}) = C(Ad_{S₂})`, `C(Ad_{S₁}) = C(ad_{X₁})`, `C(Ad_{S₂}) = C(ad_{X₂})`, and
`H₁ ∩ B_K` does not commute with `X₁`, then `H₁ = G₁ = G₂ = H₂` and `T ⊆ H₁`. -/
theorem membership_problem_group
    {N : Type*} [Fintype N] [DecidableEq N]
    (X₁ Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)))
    [LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) (X₁ ∪ Y))]
    (hAd12 : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
          X₁) =
      adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
          X₁ ∪
          lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
            Y))
    (hAd1 : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
          X₁) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) X₁)
    (hAd2 : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
          X₁ ∪
          lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
            Y) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) (X₁ ∪ Y))
    (hncomm : ¬ GroupAlgebraCommute
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      ((gateClosure
          (lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
            X₁) :
          Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) X₁) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let S₁ : Set K := lieExp (I := I) '' X₁
    let T : Set K := lieExp (I := I) '' Y
    let S₂ : Set K := S₁ ∪ T
    let X₂ := X₁ ∪ Y
    let 𝔤₁ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁
    let 𝔤₂ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₂
    let G₁ := 𝔤₁.integralLeafSubgroup (I := I)
    let G₂ := 𝔤₂.integralLeafSubgroup (I := I)
    let H₁ := gateClosure S₁
    let H₂ := gateClosure S₂
    H₁ = G₁ ∧ G₁ = G₂ ∧ G₂ = H₂ ∧ H₁ = H₂ ∧ T ⊆ (H₁ : Set K) := by
  intro K I S₁ T S₂ X₂ 𝔤₁ 𝔤₂ G₁ G₂ H₁ H₂
  let _ : LieAlgebra.IsCompact (LeftInvariantDerivation I K) :=
    LieAlgebra.isCompact_of_equiv (suEquivLeftInvariantDerivation N)
  have had12 : LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁ =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ :=
    hAd1.symm.trans (hAd12.trans hAd2)
  have hspan2 : Submodule.span ℝ
      (centralizerProj (LeftInvariantDerivation I K) X₂ '' X₂) = ⊥ :=
    (map_center_lieSpan_eq_span_centralizerProj
      (k := LeftInvariantDerivation I K) X₂).symm.trans <|
      (congrArg (fun J : LieIdeal ℝ 𝔤₂ ↦ Submodule.map 𝔤₂.incl.toLinearMap J.toSubmodule)
        (center_eq_bot_of_isSimple ℝ 𝔤₂)).trans (Submodule.map_bot _)
  have hspan1 : Submodule.span ℝ
      (centralizerProj (LeftInvariantDerivation I K) X₂ '' X₁) = ⊥ :=
    eq_bot_iff.mpr ((Submodule.span_mono (Set.image_mono Set.subset_union_left)).trans hspan2.le)
  have h𝔤12 : 𝔤₁ = 𝔤₂ := (lieSpan_eq_lieSpan_union_iff_right X₁ Y).mpr
    ⟨had12, congrArg (fun V : Submodule ℝ (LeftInvariantDerivation I K) ↦ Module.finrank ℝ V)
      (hspan1.trans hspan2.symm)⟩
  have : LieAlgebra.IsSimple ℝ 𝔤₁ := isSimple_of_eq h𝔤12
  have hG12 : G₁ = G₂ := congrArg (LieSubalgebra.integralLeafSubgroup (I := I)) h𝔤12
  have hH₁G₁ : H₁ = G₁ :=
    (subgroup_universality_problem X₁ LieSubalgebra.subset_lieSpan).mpr ⟨hAd1, hncomm⟩
  have hS₂_eq : S₂ = lieExp (I := I) '' X₂ := (Set.image_union _ X₁ Y).symm
  have hH₁_le_H₂ : (H₁ : Set K) ⊆ (H₂ : Set K) := gateClosure_mono Set.subset_union_left
  have hncomm2 : ¬ GroupAlgebraCommute (I := I) ((H₂ : Set K) ∩ suCenterBall N) X₂ := fun hc ↦
    hncomm (hc.mono (Set.inter_subset_inter_left _ hH₁_le_H₂) Set.subset_union_left)
  have hAd2' : adGroupCentralizer (I := I) (lieExp (I := I) '' X₂) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ :=
    (congrArg (adGroupCentralizer (I := I)) hS₂_eq.symm).trans hAd2
  have hncomm2' : ¬ GroupAlgebraCommute (I := I)
      ((gateClosure (lieExp (I := I) '' X₂) : Set K) ∩ suCenterBall N) X₂ := fun hc ↦
    hncomm2 (hc.mono (Set.inter_subset_inter_left _
      (congrArg (fun S ↦ (gateClosure S : Set K)) hS₂_eq).subset) Subset.rfl)
  have hH₂G₂ : H₂ = G₂ := (congrArg gateClosure hS₂_eq).trans
    ((subgroup_universality_problem X₂ LieSubalgebra.subset_lieSpan).mpr ⟨hAd2', hncomm2'⟩)
  have hH12 : H₁ = H₂ := hH₁G₁.trans (hG12.trans hH₂G₂.symm)
  exact ⟨hH₁G₁, hG12, hH₂G₂.symm, hH12,
    (subset_gateClosure_iff_gateClosure_eq_union S₁ T).mpr hH12⟩

/-- **Second group membership theorem (repaired non-vacuous form)**
(``): under the setup of `membership_problem_group`, if both `𝔤₁` and
`𝔤₂` are simple, `C(Ad_{S₂}) = C(ad_{X₂})`, `C(ad_{X₂}) < C(ad_{X₁})`, and `H₁ ∩ B_K` does not
commute with `X₁`, then `H₁ ≤ G₁ < G₂ = H₂`, `C(Ad_{S₂}) < C(Ad_{S₁})`, `H₁ ≠ H₂`, and
`¬ (T ⊆ H₁)`. -/
theorem membership_problem_group2
    {N : Type*} [Fintype N] [DecidableEq N]
    (X₁ Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)))
    [LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) X₁)]
    [LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) (X₁ ∪ Y))]
    (hAd2 : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
          X₁ ∪
          lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
            Y) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) (X₁ ∪ Y))
    (hstrict : LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) (X₁ ∪ Y) <
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) X₁)
    (hncomm : ¬ GroupAlgebraCommute
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      ((gateClosure
          (lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) ''
            X₁) :
          Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) X₁) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let S₁ : Set K := lieExp (I := I) '' X₁
    let T : Set K := lieExp (I := I) '' Y
    let S₂ : Set K := S₁ ∪ T
    let X₂ := X₁ ∪ Y
    let 𝔤₁ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁
    let 𝔤₂ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₂
    let G₁ := 𝔤₁.integralLeafSubgroup (I := I)
    let G₂ := 𝔤₂.integralLeafSubgroup (I := I)
    let H₁ := gateClosure S₁
    let H₂ := gateClosure S₂
    H₁ ≤ G₁ ∧ G₁ < G₂ ∧ G₂ = H₂ ∧ H₁ ≠ H₂ ∧ ¬ (T ⊆ (H₁ : Set K)) ∧
      adGroupCentralizer (I := I) S₂ < adGroupCentralizer (I := I) S₁ := by
  intro K I S₁ T S₂ X₂ 𝔤₁ 𝔤₂ G₁ G₂ H₁ H₂
  have h𝔤_le : 𝔤₁ ≤ 𝔤₂ := LieSubalgebra.lieSpan_mono Set.subset_union_left
  have h𝔤_ne : 𝔤₁ ≠ 𝔤₂ := fun heq ↦ hstrict.ne <|
    (LieAlgebra.adCommutant_lieSpan X₂).symm.trans <|
      (congrArg
        (fun g : LieSubalgebra ℝ (LeftInvariantDerivation I K) ↦
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)
            (g : Set (LeftInvariantDerivation I K)))
        heq.symm).trans (LieAlgebra.adCommutant_lieSpan X₁)
  have hG_le : G₁ ≤ G₂ := LieSubalgebra.integralLeafSubgroup_mono h𝔤_le
  have hG_ne : G₁ ≠ G₂ := fun hGeq ↦ h𝔤_ne <|
    (lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple 𝔤₁).symm.trans
      ((congrArg (lieSubalgebraOfSubgroup (I := I)) hGeq).trans
        (lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple 𝔤₂))
  have hG₁_lt_G₂ : G₁ < G₂ := lt_of_le_of_ne hG_le hG_ne
  have hS₂_eq : S₂ = lieExp (I := I) '' X₂ := (Set.image_union _ X₁ Y).symm
  have hH₁_le_H₂ : (H₁ : Set K) ⊆ (H₂ : Set K) := gateClosure_mono Set.subset_union_left
  have hncomm2 : ¬ GroupAlgebraCommute (I := I) ((H₂ : Set K) ∩ suCenterBall N) X₂ := fun hc ↦
    hncomm (hc.mono (Set.inter_subset_inter_left _ hH₁_le_H₂) Set.subset_union_left)
  have hAd2' : adGroupCentralizer (I := I) (lieExp (I := I) '' X₂) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ :=
    (congrArg (adGroupCentralizer (I := I)) hS₂_eq.symm).trans hAd2
  have hncomm2' : ¬ GroupAlgebraCommute (I := I)
      ((gateClosure (lieExp (I := I) '' X₂) : Set K) ∩ suCenterBall N) X₂ := fun hc ↦
    hncomm2 (hc.mono (Set.inter_subset_inter_left _
      (congrArg (fun S ↦ (gateClosure S : Set K)) hS₂_eq).subset) Subset.rfl)
  have hH₂G₂ : H₂ = G₂ := (congrArg gateClosure hS₂_eq).trans
    ((subgroup_universality_problem X₂ LieSubalgebra.subset_lieSpan).mpr ⟨hAd2', hncomm2'⟩)
  have hG₁_closed : IsClosed (G₁ : Set K) := isClosed_integralLeafSubgroup_of_isSemisimple 𝔤₁
  have hH₁_le_G₁ : H₁ ≤ G₁ := (gateClosure_le_iff hG₁_closed).mpr <| by
    rintro _ ⟨x, hx, rfl⟩
    exact LieSubalgebra.lieExp_mem_integralLeafSubgroup (LieSubalgebra.subset_lieSpan hx)
  have hH₁_ne_H₂ : H₁ ≠ H₂ :=
    (lt_of_le_of_lt hH₁_le_G₁ (hG₁_lt_G₂.trans_eq hH₂G₂.symm)).ne
  have hAd_lt : adGroupCentralizer (I := I) S₂ < adGroupCentralizer (I := I) S₁ :=
    (hAd2.trans_lt hstrict).trans_le
      ((adCommutant_le_adGroupCentralizer_image_lieExp X₁).trans_eq
        (adGroupCentralizer_def S₁).symm)
  exact ⟨hH₁_le_G₁, hG₁_lt_G₂, hH₂G₂.symm, hH₁_ne_H₂,
    mt (subset_gateClosure_iff_gateClosure_eq_union S₁ T).mp hH₁_ne_H₂, hAd_lt⟩

/-- **Inconsistency of the literal printed diagram in the second group membership theorem**
(``, ``): in terms of `adGroupCentralizer`, the
printed top-row equality `adGroupCentralizer S₁ = adGroupCentralizer S₂` is jointly incompatible
with `adGroupCentralizer S₂ = adCommutant X₂` and `adCommutant X₂ < adCommutant X₁` for all subsets
`X₁, Y ⊆ Lie(SU(N))`; dropping `adGroupCentralizer S₁ = adGroupCentralizer S₂` yields the
non-vacuous `membership_problem_group2`. -/
theorem membership_problem_group2_printed_diagram
    {N : Type*} [Fintype N] [DecidableEq N]
    (X₁ Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ))) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let S₁ : Set K := lieExp (I := I) '' X₁
    let S₂ : Set K := S₁ ∪ lieExp (I := I) '' Y
    let X₂ := X₁ ∪ Y
    ¬ (adGroupCentralizer (I := I) S₁ = adGroupCentralizer (I := I) S₂ ∧
        adGroupCentralizer (I := I) S₂ =
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ ∧
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ <
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁) := by
  intro K I S₁ S₂ X₂ h
  exact erratum_membership_group2_su_inconsistent X₁ Y
    ⟨(adGroupCentralizer_def S₁).symm.trans (h.1.trans (adGroupCentralizer_def S₂)),
      (adGroupCentralizer_def S₂).symm.trans h.2.1, h.2.2⟩

end SpecialUnitaryMembership

end MembershipProblem

end Papers.arxiv_2110_04210
