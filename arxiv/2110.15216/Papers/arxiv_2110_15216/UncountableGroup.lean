module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Algebra.Group.GroupTopology

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# Group Topologies and Disjoint Subgroups on Uncountable Abelian Groups

This module develops the algebraic and topological ingredients for the uncountable case of
Igor Protasov, *On a question of Clark and Ledet* (`arXiv:2110.15216v1`), in Lean with standard
axioms:

1. **Extension and restriction along open subgroups (`namespace AddGroupTopology`)**:
   an additive group topology `σ` on a subgroup `S ≤ G` extends to an additive group topology
   `extendSubgroup S σ` on `G` in which `S` is a neighborhood of `0`, inverse to subspace
   restriction `restrictSubgroup S` and preserving the Hausdorff (`T2Space`) property, yielding
   the bijection `openSubgroupHausdorffEquiv`.
2. **Disjoint full-cardinality subgroups (`namespace AddSubgroup`)**:
   every countable subgroup `H` of an uncountable abelian group `G` admits a subgroup `S ≤ G`
   with `#S = #G` and `Disjoint S H` (equivalently, `(S : Set G) ∩ (H : Set G) = {0}`), proved by
   embedding `H` into a countable divisible group and extending to `G` via Baer's criterion.
3. **Counting Hausdorff group topologies (`namespace AddGroupTopology`)**:
   every uncountable abelian group `G` admits `2 ^ (2 ^ #G)` Hausdorff group topologies
   (the theorem of Berhanu, Comfort, and Reid cited as `[1]` in the paper), proved via a maximal
   independent set of cyclic subgroups, divisible hull embedding, and ultrafilter subgroup bases.

## Main declarations

- `AddGroupTopology.extendSubgroup`, `AddGroupTopology.restrictSubgroup`,
  `AddGroupTopology.restrictSubgroup_def`, `AddGroupTopology.nhds_zero_restrictSubgroup`,
  `AddGroupTopology.nhds_zero_extendSubgroup`, `AddGroupTopology.coe_mem_nhds_zero_extendSubgroup`,
  `AddGroupTopology.restrictSubgroup_extendSubgroup`,
  `AddGroupTopology.extendSubgroup_restrictSubgroup`,
  `AddGroupTopology.t2Space_restrictSubgroup`, `AddGroupTopology.t2Space_extendSubgroup_iff`,
  `AddGroupTopology.openSubgroupHausdorffEquiv`,
  `AddGroupTopology.openSubgroupHausdorffEquiv_apply`,
  `AddGroupTopology.openSubgroupHausdorffEquiv_symm_apply`
- `Disjoint.coe_inter_eq_singleton_zero`,
  `AddSubgroup.exists_disjoint_card_eq_of_not_countable`
- `AddGroupTopology.card_hausdorff_of_not_countable`

## Source correspondence

- `main.tex`, lines 143–146 (Case 2 subgroup choice):
  `AddSubgroup.exists_disjoint_card_eq_of_not_countable`, `Disjoint.coe_inter_eq_singleton_zero`.
- `main.tex`, lines 147–149 and `[1]` (Hausdorff group topologies
  with a prescribed open subgroup and the Berhanu–Comfort–Reid cardinality theorem):
  `AddGroupTopology.openSubgroupHausdorffEquiv`,
  `AddGroupTopology.card_hausdorff_of_not_countable`.

## Formalization notes

In `main.tex`, lines 147–149 (`arXiv:2110.15216v1`), after choosing
a subgroup $S \le G$ with $|S| = |G|$ and $S \cap H = \{0\}$, the text writes $H$ in place of $S$
when defining $M$ as the family of Hausdorff group topologies in which the chosen subgroup is open
and concluding $|M| = 2^{2^{|S|}} = 2^{2^{|G|}}$. Here `AddGroupTopology.openSubgroupHausdorffEquiv`
is formulated for any subgroup $S \le G$ so that applying it to the full-cardinality subgroup $S$
together with `AddGroupTopology.card_hausdorff_of_not_countable` yields the intended cardinality
$2^{2^{|G|}}$.
-/

public section

open Cardinal Filter Set
open scoped Pointwise Topology

universe u

namespace Papers.arxiv_2110_15216

/-! ### Open-Subgroup Extension and Restriction of Group Topologies -/

namespace AddGroupTopology

section OpenSubgroup

variable {G : Type u} [AddCommGroup G]

private theorem ext_nhds_zero {A : Type*} [AddGroup A] {τ₁ τ₂ : AddGroupTopology A}
    (h : @nhds A τ₁.toTopologicalSpace 0 = @nhds A τ₂.toTopologicalSpace 0) : τ₁ = τ₂ :=
  _root_.AddGroupTopology.toTopologicalSpace_injective
    (τ₁.toIsTopologicalAddGroup.ext τ₂.toIsTopologicalAddGroup h)

@[instance_reducible]
private def extendSubgroupBasis (S : AddSubgroup G) (σ : AddGroupTopology S) :
    AddGroupFilterBasis G :=
  let _ : TopologicalSpace S := σ.toTopologicalSpace
  have : IsTopologicalAddGroup S := σ.toIsTopologicalAddGroup
  addGroupFilterBasisOfComm
    {U : Set G | ∃ V ∈ 𝓝 (0 : S), U = Subtype.val '' V}
    ⟨Subtype.val '' (univ : Set S), univ, univ_mem, rfl⟩
    (by
      rintro _ _ ⟨V₁, hV₁, rfl⟩ ⟨V₂, hV₂, rfl⟩
      exact ⟨Subtype.val '' (V₁ ∩ V₂), ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, rfl⟩,
        image_inter_subset Subtype.val V₁ V₂⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨0, mem_of_mem_nhds hV, rfl⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      have hadd : (fun p : S × S ↦ p.1 + p.2) ⁻¹' V ∈ 𝓝 ((0, 0) : S × S) :=
        σ.continuous_add'.continuousAt (by simpa using hV)
      rw [nhds_prod_eq, mem_prod_self_iff] at hadd
      obtain ⟨W, hW, hWV⟩ := hadd
      refine ⟨Subtype.val '' W, ⟨W, hW, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, hWV (mk_mem_prod ha hb), rfl⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      have hneg : (Neg.neg : S → S) ⁻¹' V ∈ 𝓝 (0 : S) :=
        σ.continuous_neg'.continuousAt (by simpa using hV)
      refine ⟨Subtype.val '' ((Neg.neg : S → S) ⁻¹' V), ⟨_, hneg, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, ha, rfl⟩)

/-- Extend an additive group topology `σ` on a subgroup `S ≤ G` to an additive group topology on
`G` whose `0`-neighborhood filter is `Filter.map S.subtype (𝓝 0)`. -/
def extendSubgroup (S : AddSubgroup G) (σ : AddGroupTopology S) : AddGroupTopology G :=
  let B := extendSubgroupBasis S σ
  { toTopologicalSpace := B.topology
    toIsTopologicalAddGroup := B.isTopologicalAddGroup }

/-- Restrict an additive group topology `τ` on `G` to the subspace additive group topology on a
subgroup `S ≤ G`. -/
@[expose]
def restrictSubgroup (S : AddSubgroup G) (τ : AddGroupTopology G) : AddGroupTopology S :=
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup
  { toTopologicalSpace := TopologicalSpace.induced S.subtype τ.toTopologicalSpace
    toIsTopologicalAddGroup := isTopologicalAddGroup_induced S.subtype }

/-- The underlying topological space of `restrictSubgroup S τ` is induced by `S.subtype`. -/
theorem restrictSubgroup_def (S : AddSubgroup G) (τ : AddGroupTopology G) :
    (restrictSubgroup S τ).toTopologicalSpace =
      TopologicalSpace.induced S.subtype τ.toTopologicalSpace :=
  rfl

/-- The `0`-neighborhood filter of `restrictSubgroup S τ` is the pullback along `S.subtype`. -/
theorem nhds_zero_restrictSubgroup (S : AddSubgroup G) (τ : AddGroupTopology G) :
    @nhds S (restrictSubgroup S τ).toTopologicalSpace 0 =
      Filter.comap S.subtype (@nhds G τ.toTopologicalSpace 0) := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  rw [restrictSubgroup_def, nhds_induced, map_zero]

/-- The `0`-neighborhood filter of `extendSubgroup S σ` is the pushforward along `S.subtype` of
the `0`-neighborhood filter of `σ`. -/
theorem nhds_zero_extendSubgroup (S : AddSubgroup G) (σ : AddGroupTopology S) :
    @nhds G (extendSubgroup S σ).toTopologicalSpace 0 =
      Filter.map S.subtype (@nhds S σ.toTopologicalSpace 0) := by
  let B := extendSubgroupBasis S σ
  change @nhds G B.topology 0 = _
  rw [B.nhds_zero_eq]
  ext U
  rw [FilterBasis.mem_filter_iff, mem_map]
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, hVU⟩
    exact mem_of_superset hV (image_subset_iff.mp hVU)
  · intro hU
    exact ⟨Subtype.val '' (S.subtype ⁻¹' U), ⟨S.subtype ⁻¹' U, hU, rfl⟩, image_preimage_subset _ _⟩

/-- The subgroup `S` is a neighborhood of `0` in `extendSubgroup S σ`. -/
theorem coe_mem_nhds_zero_extendSubgroup (S : AddSubgroup G) (σ : AddGroupTopology S) :
    (S : Set G) ∈ @nhds G (extendSubgroup S σ).toTopologicalSpace 0 := by
  rw [nhds_zero_extendSubgroup, mem_map]
  convert @univ_mem S (@nhds S σ.toTopologicalSpace 0)
  ext x
  simp

@[simp]
theorem restrictSubgroup_extendSubgroup (S : AddSubgroup G) (σ : AddGroupTopology S) :
    restrictSubgroup S (extendSubgroup S σ) = σ := by
  apply ext_nhds_zero
  rw [nhds_zero_restrictSubgroup, nhds_zero_extendSubgroup, comap_map S.subtype_injective]

/-- Extending the subspace topology on `S` recovers `τ` whenever `S` is a `0`-neighborhood in
`τ`. -/
theorem extendSubgroup_restrictSubgroup {S : AddSubgroup G} {τ : AddGroupTopology G}
    (hS : (S : Set G) ∈ @nhds G τ.toTopologicalSpace 0) :
    extendSubgroup S (restrictSubgroup S τ) = τ := by
  apply ext_nhds_zero
  rw [nhds_zero_extendSubgroup, nhds_zero_restrictSubgroup]
  apply map_comap_of_mem
  simpa using hS

/-- Restricting a Hausdorff additive group topology to a subgroup yields a Hausdorff topology. -/
theorem t2Space_restrictSubgroup {S : AddSubgroup G} {τ : AddGroupTopology G}
    (h : @T2Space G τ.toTopologicalSpace) :
    @T2Space S (restrictSubgroup S τ).toTopologicalSpace := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  let _ : TopologicalSpace S := (restrictSubgroup S τ).toTopologicalSpace
  exact Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, Subtype.val_injective⟩

@[simp]
theorem t2Space_extendSubgroup_iff (S : AddSubgroup G) (σ : AddGroupTopology S) :
    @T2Space G (extendSubgroup S σ).toTopologicalSpace ↔ @T2Space S σ.toTopologicalSpace := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hS := t2Space_restrictSubgroup (S := S) h
    rwa [restrictSubgroup_extendSubgroup] at hS
  · let B := extendSubgroupBasis S σ
    refine (B.t2Space_iff_sInter_subset (t := (extendSubgroup S σ).toTopologicalSpace) rfl).mpr ?_
    intro x hx
    have hxS : x ∈ (S : Set G) := by
      have huniv : Subtype.val '' (univ : Set S) ∈ B.sets :=
        ⟨univ, @univ_mem S (@nhds S σ.toTopologicalSpace 0), rfl⟩
      rcases hx _ huniv with ⟨s, -, rfl⟩
      exact s.2
    let s : S := ⟨x, hxS⟩
    suffices s = 0 by exact congrArg Subtype.val this
    let _ : TopologicalSpace S := σ.toTopologicalSpace
    have : IsTopologicalAddGroup S := σ.toIsTopologicalAddGroup
    by_contra hs0
    obtain ⟨U, V, _, hVopen, hsU, h0V, hUV⟩ := t2_separation hs0
    have hVn : V ∈ 𝓝 (0 : S) := hVopen.mem_nhds h0V
    have himg : Subtype.val '' V ∈ B.sets := ⟨V, hVn, rfl⟩
    rcases hx _ himg with ⟨t, ht, hts⟩
    have hst : t = s := Subtype.val_injective hts
    exact hUV.notMem_of_mem_left hsU (hst ▸ ht)

/-- Hausdorff additive group topologies on `G` in which a subgroup `S` is a neighborhood of `0`
correspond bijectively to Hausdorff additive group topologies on `S`. -/
@[expose]
def openSubgroupHausdorffEquiv (S : AddSubgroup G) :
    {τ : AddGroupTopology G //
      @T2Space G τ.toTopologicalSpace ∧ (S : Set G) ∈ @nhds G τ.toTopologicalSpace 0} ≃
    {σ : AddGroupTopology S // @T2Space S σ.toTopologicalSpace} where
  toFun τ := ⟨restrictSubgroup S τ.1, t2Space_restrictSubgroup τ.2.1⟩
  invFun σ := ⟨extendSubgroup S σ.1, (t2Space_extendSubgroup_iff S σ.1).mpr σ.2,
    coe_mem_nhds_zero_extendSubgroup S σ.1⟩
  left_inv τ := Subtype.ext (extendSubgroup_restrictSubgroup τ.2.2)
  right_inv σ := Subtype.ext (restrictSubgroup_extendSubgroup S σ.1)

@[simp]
theorem openSubgroupHausdorffEquiv_apply (S : AddSubgroup G)
    (τ : {τ : AddGroupTopology G //
      @T2Space G τ.toTopologicalSpace ∧ (S : Set G) ∈ @nhds G τ.toTopologicalSpace 0}) :
    openSubgroupHausdorffEquiv S τ =
      ⟨restrictSubgroup S τ.1, t2Space_restrictSubgroup τ.2.1⟩ :=
  rfl

@[simp]
theorem openSubgroupHausdorffEquiv_symm_apply (S : AddSubgroup G)
    (σ : {σ : AddGroupTopology S // @T2Space S σ.toTopologicalSpace}) :
    (openSubgroupHausdorffEquiv S).symm σ =
      ⟨extendSubgroup S σ.1, (t2Space_extendSubgroup_iff S σ.1).mpr σ.2,
        coe_mem_nhds_zero_extendSubgroup S σ.1⟩ :=
  rfl

end OpenSubgroup

end AddGroupTopology

/-! ### Divisible Finsupp Helpers and Disjoint Full-Cardinality Subgroups -/

@[instance_reducible]
private noncomputable def finsuppDivisibleBy {ι A : Type*} [AddCommGroup A] [DivisibleBy A ℤ] :
    DivisibleBy (ι →₀ A) ℤ := by
  classical
  refine divisibleByOfSMulRightSurj _ _ fun {n} hn f ↦ ?_
  let d : A → A := fun a ↦ if a = 0 then 0 else DivisibleBy.div a n
  refine ⟨f.mapRange d (ite_eq_left rfl), ?_⟩
  ext i
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, d]
  split_ifs with h0
  · simp [h0]
  · exact DivisibleBy.div_cancel (f i) hn

private lemma countable_finsupp {ι A : Type*} [Countable ι] [Countable A] [Zero A] :
    Countable (ι →₀ A) :=
  (Finsupp.graph_injective ι A).countable

/-- Two disjoint additive subgroups intersect only at `0` at the carrier-set level. -/
theorem Disjoint.coe_inter_eq_singleton_zero {G : Type u} [AddGroup G] {S H : AddSubgroup G}
    (h : Disjoint S H) : (S : Set G) ∩ (H : Set G) = {0} := by
  rw [← AddSubgroup.coe_inf, h.eq_bot, AddSubgroup.coe_bot]

namespace AddSubgroup

/-- Every countable subgroup `H` of an uncountable abelian group `G` admits a disjoint subgroup
`S ≤ G` of the same cardinality as `G`. -/
theorem exists_disjoint_card_eq_of_not_countable {G : Type u} [AddCommGroup G]
    (hG : ¬ Countable G) (H : AddSubgroup G) [Countable H] :
    ∃ S : AddSubgroup G, #S = #G ∧ Disjoint S H := by
  obtain ⟨p, hp⟩ := exists_surjective_nat H
  let π : (ℕ →₀ ℤ) →+ H := Finsupp.liftAddHom fun n ↦ zmultiplesHom H (p n)
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨n, rfl⟩ := hp y
    refine ⟨Finsupp.single n 1, ?_⟩
    simp [π]
  let K : AddSubgroup (ℕ →₀ ℤ) := π.ker
  let j : (ℕ →₀ ℤ) →+ (ℕ →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hj : Function.Injective j := by
    intro x y hxy
    ext n
    have hn : (x n : ℚ) = (y n : ℚ) := by
      simpa [j] using DFunLike.congr_fun hxy n
    exact Int.cast_injective hn
  let E₀ := (ℕ →₀ ℚ) ⧸ K.map j
  let E := ULift.{u} E₀
  have hCountQ : Countable (ℕ →₀ ℚ) := countable_finsupp
  have hCountE₀ : Countable E₀ := Quotient.countable
  have hCountE : Countable E := Equiv.ulift.countable_iff.mpr hCountE₀
  let _ : DivisibleBy (ℕ →₀ ℚ) ℤ := finsuppDivisibleBy
  let _ : DivisibleBy (ℕ →₀ ℚ) ℕ := AddGroup.divisibleByNatOfDivisibleByInt (ℕ →₀ ℚ)
  let _ : DivisibleBy E₀ ℕ := inferInstance
  let _ : DivisibleBy E₀ ℤ := AddGroup.divisibleByIntOfDivisibleByNat E₀
  let _ : DivisibleBy E ℤ := inferInstance
  let qMap : (ℕ →₀ ℤ) →+ E₀ := (QuotientAddGroup.mk' (K.map j)).comp j
  have hqKer : K ≤ qMap.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_map_of_mem j hx
  let liftQ : ((ℕ →₀ ℤ) ⧸ K) →+ E₀ := QuotientAddGroup.lift K qMap hqKer
  have hliftQ_inj : Function.Injective liftQ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (QuotientAddGroup.mk' (K.map j)) (j x) = 0 at hz
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hz
    rcases hz with ⟨x', hx'K, hx'eq⟩
    have hxx' : x' = x := hj hx'eq
    exact (QuotientAddGroup.eq_zero_iff x).mpr (hxx' ▸ hx'K)
  let eH : ((ℕ →₀ ℤ) ⧸ K) ≃+ H := QuotientAddGroup.quotientKerEquivOfSurjective π hπ
  let upHom : E₀ →+ E :=
    { toFun := ULift.up
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ι : H →+ E := upHom.comp (liftQ.comp eH.symm.toAddMonoidHom)
  have hι_inj : Function.Injective ι :=
    ULift.up_injective.comp (hliftQ_inj.comp eH.symm.injective)
  obtain ⟨φ, hφ⟩ :=
    (Module.Baer.of_divisible E).extension_property_addMonoidHom H.subtype Subtype.val_injective ι
  let S : AddSubgroup G := φ.ker
  refine ⟨S, ?_, ?_⟩
  · have hG_gt : ℵ₀ < #G := by rwa [← mk_le_aleph0_iff, not_le] at hG
    have hQuotLe : #(G ⧸ S) ≤ ℵ₀ := by
      have hinj : Function.Injective (Subtype.val ∘ QuotientAddGroup.rangeKerLift φ) :=
        Subtype.val_injective.comp (QuotientAddGroup.rangeKerLift_injective φ)
      exact (mk_le_of_injective hinj).trans mk_le_aleph0
    have hProd : #G = #(G ⧸ S) * #S :=
      (mk_congr AddSubgroup.addGroupEquivQuotientProdAddSubgroup).trans
        (by rw [mk_prod, lift_id, lift_id])
    have hMax : #(G ⧸ S) * #S = max #(G ⧸ S) #S :=
      mul_eq_max' (hProd ▸ hG_gt.le)
    rw [hProd, hMax] at hG_gt ⊢
    rcases max_cases #(G ⧸ S) #S with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd (h1 ▸ hG_gt) (not_lt.mpr hQuotLe)
    · exact h2.symm
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hxS, hxH⟩
    have h0 : ι ⟨x, hxH⟩ = 0 := by
      rw [← hφ]
      exact hxS
    have hx0 : (⟨x, hxH⟩ : H) = 0 := hι_inj (h0.trans (map_zero ι).symm)
    exact congrArg Subtype.val hx0

end AddSubgroup

/-! ### Counting Hausdorff Group Topologies on Uncountable Abelian Groups -/

namespace AddGroupTopology

section BerhanuComfortReid

variable {G : Type u} [AddCommGroup G]

private noncomputable def linComb (X : Set G) : (X →₀ ℤ) →+ G :=
  Finsupp.liftAddHom fun x : X ↦ zmultiplesHom G (x : G)

private lemma linComb_apply (X : Set G) (f : X →₀ ℤ) :
    linComb X f = f.sum (fun x k ↦ k • (x : G)) :=
  rfl

private lemma linComb_single (X : Set G) (x : X) (k : ℤ) :
    linComb X (Finsupp.single x k) = k • (x : G) := by
  simp [linComb]

private lemma range_linComb (X : Set G) : (linComb X).range = AddSubgroup.closure X := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [linComb_apply, Finsupp.sum]
    exact sum_mem fun x _ ↦ zsmul_mem (AddSubgroup.subset_closure x.2) (f x)
  · rw [AddSubgroup.closure_le]
    intro g hg
    refine ⟨Finsupp.single ⟨g, hg⟩ 1, ?_⟩
    simp [linComb]

private lemma linComb_comapDomain {X Y : Set G} {ι : X → Y} (hι : Function.Injective ι)
    (hval : ∀ x : X, (ι x : G) = (x : G)) (f : Y →₀ ℤ)
    (hsupp : (f.support : Set Y) ⊆ range ι) :
    linComb X (f.comapDomain ι hι.injOn) = linComb Y f := by
  have hmap : Finsupp.mapDomain ι (f.comapDomain ι hι.injOn) = f := by
    ext y
    by_cases hy : y ∈ range ι
    · rcases hy with ⟨x, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective hι, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ y hy]
      symm
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ hy (hsupp hmem)
  calc
    linComb X (f.comapDomain ι hι.injOn)
        = (f.comapDomain ι hι.injOn).sum (fun x k ↦ zmultiplesHom G (ι x : G) k) := by
          simp only [linComb_apply, zmultiplesHom_apply, hval]
    _ = (Finsupp.mapDomain ι (f.comapDomain ι hι.injOn)).sum
          (fun y k ↦ zmultiplesHom G (y : G) k) :=
          (Finsupp.sum_mapDomain_index_addMonoidHom fun y : Y ↦ zmultiplesHom G (y : G)).symm
    _ = linComb Y f := by
          rw [hmap]
          rfl

private def IsIndepCyclicSet (X : Set G) : Prop :=
  (0 : G) ∉ X ∧ ∀ f : X →₀ ℤ, linComb X f = 0 → ∀ x : X, f x • (x : G) = 0

private lemma exists_maximal_isIndepCyclicSet :
    ∃ X : Set G, Maximal IsIndepCyclicSet X := by
  classical
  refine zorn_subset {X : Set G | IsIndepCyclicSet X} fun c hc hchain ↦ ?_
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
  · rintro ⟨X, hXc, h0X⟩
    exact (hc hXc).1 h0X
  · intro f hf x₀
    rcases x₀.2 with ⟨X₀, hX₀c, -⟩
    have hfin : ∀ s : Finset (⋃₀ c), ∃ X ∈ c, ∀ y ∈ s, (y : G) ∈ X := by
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨X₀, hX₀c, by simp⟩
      | insert y s _ ih =>
        obtain ⟨X₁, hX₁c, hX₁⟩ := ih
        obtain ⟨X₂, hX₂c, hyX₂⟩ := y.2
        rcases hchain.total hX₁c hX₂c with h12 | h21
        · refine ⟨X₂, hX₂c, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact hyX₂
          · exact h12 (hX₁ z hzs)
        · refine ⟨X₁, hX₁c, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact h21 hyX₂
          · exact hX₁ z hzs
    obtain ⟨X, hXc, hXmem⟩ := hfin (insert x₀ f.support)
    let ι : X → ⋃₀ c := fun z ↦ ⟨z.1, mem_sUnion_of_mem z.2 hXc⟩
    have hι : Function.Injective ι := by
      rintro ⟨_, _⟩ ⟨_, _⟩ hab
      cases hab
      rfl
    let f' : X →₀ ℤ := f.comapDomain ι hι.injOn
    have hsupp : (f.support : Set (⋃₀ c)) ⊆ range ι := by
      intro y hy
      exact ⟨⟨y.1, hXmem y (Finset.mem_insert_of_mem hy)⟩, rfl⟩
    have hsum : linComb X f' = 0 :=
      (linComb_comapDomain hι (fun _ ↦ rfl) f hsupp).trans hf
    have hx₀X : (x₀ : G) ∈ X := hXmem x₀ (Finset.mem_insert_self x₀ f.support)
    simpa [f', ι] using (hc hXc).2 f' hsum ⟨x₀.1, hx₀X⟩

private lemma exists_zsmul_mem_closure_ne_zero_of_maximal {X : Set G}
    (hXmax : Maximal IsIndepCyclicSet X) {g : G} (hg : g ≠ 0) :
    ∃ k : ℤ, k • g ∈ AddSubgroup.closure X ∧ k • g ≠ 0 := by
  classical
  by_contra! hno
  have hgX : g ∉ X := by
    intro hgX
    have h1 : (1 : ℤ) • g ∈ AddSubgroup.closure X := by
      rw [one_zsmul]
      exact AddSubgroup.subset_closure hgX
    exact hg (by simpa only [one_zsmul] using hno 1 h1)
  have hInd : IsIndepCyclicSet (insert g X) := by
    refine ⟨?_, ?_⟩
    · rintro (h0g | h0X)
      · exact hg h0g.symm
      · exact hXmax.prop.1 h0X
    · intro f hf y
      let g' : (insert g X : Set G) := ⟨g, mem_insert g X⟩
      let f₀ : (insert g X : Set G) →₀ ℤ := f.erase g'
      have hf_split : f = Finsupp.single g' (f g') + f₀ := by
        ext z
        by_cases hzg : z = g'
        · subst hzg
          simp [f₀]
        · simp [f₀, hzg]
      let ι : X → (insert g X : Set G) := fun x ↦ ⟨x.1, mem_insert_of_mem g x.2⟩
      have hι : Function.Injective ι := by
        rintro ⟨_, _⟩ ⟨_, _⟩ hab
        cases hab
        rfl
      have hsupp : (f₀.support : Set (insert g X : Set G)) ⊆ range ι := by
        intro z hz
        have hzg : z ≠ g' := by
          intro hzeq
          subst hzeq
          exact Finsupp.notMem_support_iff.mpr (Finsupp.erase_same (a := g') (f := f)) hz
        rcases z.2 with hval | hzX
        · exact absurd (Subtype.ext hval) hzg
        · exact ⟨⟨z.1, hzX⟩, rfl⟩
      let fX : X →₀ ℤ := f₀.comapDomain ι hι.injOn
      have hlin : linComb (insert g X) f₀ = linComb X fX :=
        (linComb_comapDomain hι (fun _ ↦ rfl) f₀ hsupp).symm
      have hf₀_mem : linComb (insert g X) f₀ ∈ AddSubgroup.closure X := by
        rw [hlin, ← range_linComb]
        exact ⟨fX, rfl⟩
      have hfg_sum : f g' • g + linComb (insert g X) f₀ = 0 := by
        have h1 := hf
        rw [hf_split, map_add, linComb_single] at h1
        exact h1
      have hfg_mem : f g' • g ∈ AddSubgroup.closure X := by
        have hneg : f g' • g = -linComb (insert g X) f₀ := eq_neg_of_add_eq_zero_left hfg_sum
        rw [hneg]
        exact neg_mem hf₀_mem
      have hfg_zero : f g' • g = 0 := hno (f g') hfg_mem
      have hfX_zero : linComb X fX = 0 := by
        rw [← hlin]
        simpa [hfg_zero] using hfg_sum
      by_cases hyg : y = g'
      · subst hyg
        exact hfg_zero
      · rcases y.2 with hval | hyX
        · exact absurd (Subtype.ext hval) hyg
        · have hx := hXmax.prop.2 fX hfX_zero ⟨y.1, hyX⟩
          have hfy : fX ⟨y.1, hyX⟩ = f y := by
            change f₀ (ι ⟨y.1, hyX⟩) = f y
            have hy_eq : ι ⟨y.1, hyX⟩ = y := Subtype.ext rfl
            rw [hy_eq, Finsupp.erase_ne hyg]
          rwa [hfy] at hx
  have hle : insert g X ⊆ X := hXmax.eq_of_le hInd (subset_insert g X) ▸ Subset.rfl
  exact hgX (hle (mem_insert g X))

private noncomputable def cyclicTargetHom (a : G) : ℤ →+ ℚ × AddCircle (1 : ℚ) := by
  classical
  exact if addOrderOf a = 0 then
    (AddMonoidHom.inl ℚ (AddCircle (1 : ℚ))).comp (Int.castAddHom ℚ)
  else
    (AddMonoidHom.inr ℚ (AddCircle (1 : ℚ))).comp
      (zmultiplesHom (AddCircle (1 : ℚ)) (QuotientAddGroup.mk ((addOrderOf a : ℚ)⁻¹)))

private lemma cyclicTargetHom_eq_zero_iff (a : G) (k : ℤ) :
    cyclicTargetHom a k = 0 ↔ k • a = 0 := by
  classical
  rw [cyclicTargetHom]
  split_ifs with h0
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, Int.coe_castAddHom,
      Prod.mk_eq_zero, Int.cast_eq_zero, and_true]
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h0, Nat.cast_zero, zero_dvd_iff]
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, zmultiplesHom_apply,
      Prod.mk_eq_zero, true_and]
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff]
    have hm0 : (addOrderOf a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero]
    constructor
    · rintro ⟨z, hz⟩
      rw [zsmul_one] at hz
      have hkz : (k : ℚ) = (z : ℚ) * (addOrderOf a : ℚ) :=
        (mul_inv_eq_iff_eq_mul₀ hm0).mp hz.symm
      have hkz' : k = z * (addOrderOf a : ℤ) := by
        exact_mod_cast hkz
      exact ⟨z, by rw [hkz', mul_comm]⟩
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [zsmul_one]
      symm
      rw [mul_inv_eq_iff_eq_mul₀ hm0]
      push_cast
      ring

private lemma card_eq_of_maximal_isIndepCyclicSet (hG : ¬ Countable G) {X : Set G}
    (hXmax : Maximal IsIndepCyclicSet X) : #X = #G := by
  let C₀ := ℚ × AddCircle (1 : ℚ)
  let C := ULift.{u} C₀
  let D := X →₀ C
  let upC : C₀ →+ C :=
    { toFun := ULift.up
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let Ψ : (X →₀ ℤ) →+ D :=
    Finsupp.liftAddHom fun x : X ↦ (Finsupp.singleAddHom x).comp (upC.comp (cyclicTargetHom x.1))
  have hΨ_apply : ∀ (f : X →₀ ℤ) (x : X), Ψ f x = ULift.up (cyclicTargetHom x.1 (f x)) := by
    intro f x
    classical
    let ev : D →+ C :=
      { toFun := fun d ↦ d x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change ev (Ψ f) = _
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, map_sum]
    change ∑ y ∈ f.support, (Finsupp.single y (ULift.up (cyclicTargetHom y.1 (f y))) : D) x = _
    by_cases hx : x ∈ f.support
    · rw [Finset.sum_eq_single x]
      · exact Finsupp.single_eq_same
      · intro y _ hyx
        exact Finsupp.single_eq_of_ne hyx.symm
      · intro hx'
        exact absurd hx hx'
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp hx, map_zero]
        rfl
      · intro y hy
        exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hy hx).symm
  have hKerEq : (linComb X).ker = Ψ.ker := by
    ext f
    simp only [AddMonoidHom.mem_ker]
    constructor
    · intro hf
      refine Finsupp.ext fun x ↦ ?_
      have hx0 : f x • (x : G) = 0 := hXmax.prop.2 f hf x
      rw [hΨ_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact ULift.ext ((cyclicTargetHom_eq_zero_iff x.1 (f x)).mpr hx0)
    · intro hf
      rw [linComb_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx0 : ULift.up (cyclicTargetHom x.1 (f x)) = 0 := by
        rw [← hΨ_apply, hf, Finsupp.coe_zero, Pi.zero_apply]
      exact (cyclicTargetHom_eq_zero_iff x.1 (f x)).mp (ULift.up_injective hx0)
  let B : AddSubgroup G := AddSubgroup.closure X
  let eRange : ((X →₀ ℤ) ⧸ (linComb X).ker) ≃+ (linComb X).range :=
    QuotientAddGroup.quotientKerEquivRange (linComb X)
  let eB : B ≃+ ((X →₀ ℤ) ⧸ Ψ.ker) :=
    (AddEquiv.addSubgroupCongr (range_linComb X).symm).trans
      (eRange.symm.trans (QuotientAddGroup.quotientAddEquivOfEq hKerEq))
  let ιB : B →+ D := (QuotientAddGroup.kerLift Ψ).comp eB.toAddMonoidHom
  have hιB_inj : Function.Injective ιB :=
    (QuotientAddGroup.kerLift_injective Ψ).comp eB.injective
  let _ : DivisibleBy D ℤ := finsuppDivisibleBy
  obtain ⟨Φ, hΦ⟩ :=
    (Module.Baer.of_divisible D).extension_property_addMonoidHom B.subtype Subtype.val_injective ιB
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    obtain ⟨k, hkB, hk0⟩ := exists_zsmul_mem_closure_ne_zero_of_maximal hXmax hg0
    have hmap : ιB ⟨k • g, hkB⟩ = 0 := by
      rw [← hΦ]
      change Φ (k • g) = 0
      rw [map_zsmul, hg, zsmul_zero]
    have hsub0 : (⟨k • g, hkB⟩ : B) = 0 := hιB_inj (hmap.trans (map_zero ιB).symm)
    exact hk0 (congrArg Subtype.val hsub0)
  have hG_gt : ℵ₀ < #G := by rwa [← mk_le_aleph0_iff, not_le] at hG
  have hG_le_D : #G ≤ #D := mk_le_of_injective hΦ_inj
  have hCountCircle : Countable (AddCircle (1 : ℚ)) := Quotient.countable
  have hCountC₀ : Countable C₀ := inferInstance
  have hCountC : Countable C := Equiv.ulift.countable_iff.mpr hCountC₀
  have hInfC₀ : Infinite C₀ := Prod.infinite_of_left
  have hInfC : Infinite C := Equiv.ulift.infinite_iff.mpr hInfC₀
  have hCardC : #C = ℵ₀ := mk_le_aleph0.antisymm (aleph0_le_mk C)
  have hX_nonempty : Nonempty X := by
    by_contra! hEmpty
    have hCountD : Countable D := countable_finsupp
    exact absurd (hG_le_D.trans mk_le_aleph0) (not_le.mpr hG_gt)
  have hCardD : #D = max #X ℵ₀ := by
    rw [mk_finsupp_of_infinite' X C, hCardC]
  have hMaxGt : ℵ₀ < max #X ℵ₀ := hG_gt.trans_le (hG_le_D.trans_eq hCardD)
  have hX_gt : ℵ₀ < #X := by
    by_contra! hle
    rw [max_eq_right hle] at hMaxGt
    exact lt_irrefl ℵ₀ hMaxGt
  have hG_le_X : #G ≤ #X := by
    calc
      #G ≤ #D := hG_le_D
      _ = max #X ℵ₀ := hCardD
      _ = #X := max_eq_left hX_gt.le
  exact le_antisymm (mk_le_of_injective Subtype.val_injective) hG_le_X

private lemma exists_supported_linComb_of_mem_closure {X : Set G} {P : Set X} {g : G}
    (hg : g ∈ AddSubgroup.closure (Subtype.val '' P)) :
    ∃ f : X →₀ ℤ, (∀ x ∈ f.support, x ∈ P) ∧ linComb X f = g := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun g _ ↦ ∃ f : X →₀ ℤ, (∀ x ∈ f.support, x ∈ P) ∧ linComb X f = g) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨x, hxP, rfl⟩
    refine ⟨Finsupp.single x 1, ?_, ?_⟩
    · intro y hy
      exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hy)) ▸ hxP
    · simp [linComb]
  · exact ⟨0, by simp, map_zero _⟩
  · rintro _ _ _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    refine ⟨f₁ + f₂, ?_, map_add _ f₁ f₂⟩
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact hf₁ x h1
    · exact hf₂ x h2
  · rintro _ _ ⟨f, hf, rfl⟩
    refine ⟨-f, ?_, map_neg _ f⟩
    intro x hx
    exact hf x (Finsupp.support_neg f ▸ hx)

private lemma zsmul_eq_zero_of_mem_closure_image {X : Set G} (hX : IsIndepCyclicSet X)
    {P : Set X} {f : X →₀ ℤ} (hmem : linComb X f ∈ AddSubgroup.closure (Subtype.val '' P))
    {x : X} (hx : x ∉ P) : f x • (x : G) = 0 := by
  obtain ⟨f₂, hf₂, heq⟩ := exists_supported_linComb_of_mem_closure hmem
  have hsub : linComb X (f - f₂) = 0 := by
    rw [map_sub, heq, sub_self]
  have hx_sub := hX.2 (f - f₂) hsub x
  have hf₂x : f₂ x = 0 := by
    by_contra hne
    exact hx (hf₂ x (Finsupp.mem_support_iff.mpr hne))
  simpa [Finsupp.sub_apply, hf₂x] using hx_sub

private def tailPred {X : Set G} (e : X × ℕ ≃ X) (A : Set X) (k : ℕ) : Set X :=
  {x : X | (e.symm x).1 ∈ A ∧ k ≤ (e.symm x).2}

private def tailSubgroup {X : Set G} (e : X × ℕ ≃ X) (A : Set X) (k : ℕ) : AddSubgroup G :=
  AddSubgroup.closure (Subtype.val '' tailPred e A k)

private lemma tailSubgroup_anti_mono {X : Set G} (e : X × ℕ ≃ X) {A₁ A₂ : Set X} {k₁ k₂ : ℕ}
    (hA : A₁ ⊆ A₂) (hk : k₂ ≤ k₁) :
    tailSubgroup e A₁ k₁ ≤ tailSubgroup e A₂ k₂ :=
  AddSubgroup.closure_mono <| image_mono fun _ hx ↦ ⟨hA hx.1, hk.trans hx.2⟩

@[instance_reducible]
private def ultrafilterTailBasis {X : Set G} (e : X × ℕ ≃ X) (ψ : Ultrafilter X) :
    AddGroupFilterBasis G :=
  addGroupFilterBasisOfComm
    {W : Set G | ∃ A ∈ ψ, ∃ k : ℕ, W = (tailSubgroup e A k : Set G)}
    ⟨(tailSubgroup e univ 0 : Set G), univ, univ_mem, 0, rfl⟩
    (by
      rintro _ _ ⟨A₁, hA₁, k₁, rfl⟩ ⟨A₂, hA₂, k₂, rfl⟩
      refine ⟨(tailSubgroup e (A₁ ∩ A₂) (max k₁ k₂) : Set G),
        ⟨A₁ ∩ A₂, inter_mem hA₁ hA₂, max k₁ k₂, rfl⟩, subset_inter ?_ ?_⟩
      · exact tailSubgroup_anti_mono e inter_subset_left (le_max_left k₁ k₂)
      · exact tailSubgroup_anti_mono e inter_subset_right (le_max_right k₁ k₂))
    (by
      rintro _ ⟨A, _, k, rfl⟩
      exact (tailSubgroup e A k).zero_mem)
    (by
      rintro _ ⟨A, _, k, rfl⟩
      refine ⟨(tailSubgroup e A k : Set G), ⟨A, ‹_›, k, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (tailSubgroup e A k).add_mem ha hb)
    (by
      rintro _ ⟨A, _, k, rfl⟩
      refine ⟨(tailSubgroup e A k : Set G), ⟨A, ‹_›, k, rfl⟩, ?_⟩
      intro a ha
      exact (tailSubgroup e A k).neg_mem ha)

private def ultrafilterTailTopology {X : Set G} (e : X × ℕ ≃ X) (ψ : Ultrafilter X) :
    AddGroupTopology G :=
  let B := ultrafilterTailBasis e ψ
  { toTopologicalSpace := B.topology
    toIsTopologicalAddGroup := B.isTopologicalAddGroup }

private lemma t2Space_ultrafilterTailTopology {X : Set G} (hX : IsIndepCyclicSet X)
    (e : X × ℕ ≃ X) (ψ : Ultrafilter X) :
    @T2Space G (ultrafilterTailTopology e ψ).toTopologicalSpace := by
  let B := ultrafilterTailBasis e ψ
  refine (B.t2Space_iff_sInter_subset
    (t := (ultrafilterTailTopology e ψ).toTopologicalSpace) rfl).mpr ?_
  intro g hg
  have hg0 : g ∈ tailSubgroup e univ 0 :=
    hg _ ⟨univ, univ_mem, 0, rfl⟩
  have hsubX : tailSubgroup e univ 0 ≤ AddSubgroup.closure X := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hgX : g ∈ (linComb X).range := by
    rw [range_linComb]
    exact hsubX hg0
  obtain ⟨f, rfl⟩ := hgX
  let K : ℕ := f.support.sup (fun x ↦ (e.symm x).2) + 1
  have hgK : linComb X f ∈ tailSubgroup e univ K :=
    hg _ ⟨univ, univ_mem, K, rfl⟩
  rw [mem_singleton_iff, linComb_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  apply zsmul_eq_zero_of_mem_closure_image hX hgK
  intro hxK
  have hle : (e.symm x).2 ≤ f.support.sup (fun y ↦ (e.symm y).2) :=
    Finset.le_sup (f := fun y : X ↦ (e.symm y).2) hx
  exact absurd (hxK.2.trans hle) (Nat.not_succ_le_self _)

private lemma ultrafilterTailTopology_injective {X : Set G} (hX : IsIndepCyclicSet X)
    (e : X × ℕ ≃ X) : Function.Injective (ultrafilterTailTopology e) := by
  have hno_compl : ∀ {ψ₁ ψ₂ : Ultrafilter X},
      ultrafilterTailTopology e ψ₁ = ultrafilterTailTopology e ψ₂ →
      ∀ {A : Set X}, A ∈ ψ₁ → Aᶜ ∉ ψ₂ := by
    intro ψ₁ ψ₂ heq A hA hAc
    let B₁ := ultrafilterTailBasis e ψ₁
    let B₂ := ultrafilterTailBasis e ψ₂
    have hmem₁ : (tailSubgroup e A 0 : Set G) ∈
        @nhds G (ultrafilterTailTopology e ψ₁).toTopologicalSpace 0 :=
      B₁.mem_nhds_zero ⟨A, hA, 0, rfl⟩
    rw [heq] at hmem₁
    change (tailSubgroup e A 0 : Set G) ∈ @nhds G B₂.topology 0 at hmem₁
    rw [B₂.nhds_zero_hasBasis.mem_iff] at hmem₁
    rcases hmem₁ with ⟨_, ⟨A₂, hA₂, k, rfl⟩, hsub⟩
    have hne : (A₂ ∩ Aᶜ).Nonempty := Filter.nonempty_of_mem (inter_mem hA₂ hAc)
    obtain ⟨i₀, hi₀A₂, hi₀nA⟩ := hne
    let x₀ : X := e (i₀, k)
    have hx₀_in : x₀ ∈ tailPred e A₂ k := by
      simp [tailPred, x₀, hi₀A₂]
    have hx₀_mem : (x₀ : G) ∈ tailSubgroup e A₂ k :=
      AddSubgroup.subset_closure ⟨x₀, hx₀_in, rfl⟩
    have hx₀_memA : linComb X (Finsupp.single x₀ 1) ∈ tailSubgroup e A 0 := by
      rw [linComb_single, one_zsmul]
      exact hsub hx₀_mem
    have hx₀_out : x₀ ∉ tailPred e A 0 := by
      intro h
      exact hi₀nA (by simpa [tailPred, x₀] using h.1)
    have hzero := zsmul_eq_zero_of_mem_closure_image hX hx₀_memA hx₀_out
    rw [Finsupp.single_eq_same, one_zsmul] at hzero
    exact hX.1 (hzero ▸ x₀.2)
  intro ψ₁ ψ₂ heq
  ext A
  constructor
  · intro hA
    exact (ψ₂.mem_or_compl_mem A).resolve_right (hno_compl heq hA)
  · intro hA
    exact (ψ₁.mem_or_compl_mem A).resolve_right (hno_compl heq.symm hA)

/-- Every uncountable abelian group `G` admits `2 ^ (2 ^ #G)` Hausdorff additive group
topologies. -/
theorem card_hausdorff_of_not_countable (hG : ¬ Countable G) :
    #{τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} = 2 ^ (2 ^ #G : Cardinal) := by
  apply le_antisymm
  · have hinj : Function.Injective
        (fun τ : {τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} ↦
          {s : Set G | τ.1.IsOpen s}) := by
      intro τ₁ τ₂ h
      apply Subtype.ext
      apply _root_.AddGroupTopology.ext'
      ext s
      exact Set.ext_iff.mp h s
    calc
      #{τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace}
          ≤ #(Set (Set G)) := mk_le_of_injective hinj
      _ = 2 ^ (2 ^ #G : Cardinal) := by rw [mk_set, mk_set]
  · obtain ⟨X, hXmax⟩ := exists_maximal_isIndepCyclicSet (G := G)
    have hCardX : #X = #G := card_eq_of_maximal_isIndepCyclicSet hG hXmax
    have hG_gt : ℵ₀ < #G := by rwa [← mk_le_aleph0_iff, not_le] at hG
    have hX_gt : ℵ₀ < #X := hCardX.symm ▸ hG_gt
    have : Infinite X := aleph0_le_mk_iff.mp hX_gt.le
    have hCardNat : #(ULift.{u} ℕ) = ℵ₀ :=
      mk_le_aleph0.antisymm (aleph0_le_mk (ULift.{u} ℕ))
    have hCardProd : #(X × ULift.{u} ℕ) = #X := by
      rw [mk_prod, lift_id, lift_id, hCardNat, mul_eq_max hX_gt.le le_rfl, max_eq_left hX_gt.le]
    obtain ⟨e₀⟩ := Cardinal.eq.mp hCardProd
    let e : X × ℕ ≃ X := (Equiv.prodCongr (Equiv.refl X) Equiv.ulift.symm).trans e₀
    let f : Ultrafilter X → {τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} :=
      fun ψ ↦ ⟨ultrafilterTailTopology e ψ, t2Space_ultrafilterTailTopology hXmax.prop e ψ⟩
    have hf : Function.Injective f := fun ψ₁ ψ₂ h ↦
      ultrafilterTailTopology_injective hXmax.prop e (congrArg Subtype.val h)
    calc
      2 ^ (2 ^ #G : Cardinal) = 2 ^ (2 ^ #X : Cardinal) := by rw [hCardX]
      _ = #(Ultrafilter X) := (Cardinal.mk_ultrafilter_of_infinite (α := X)).symm
      _ ≤ #{τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} := mk_le_of_injective hf

end BerhanuComfortReid

end AddGroupTopology

end Papers.arxiv_2110_15216
