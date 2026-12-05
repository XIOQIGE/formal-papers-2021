module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lifang Wang, Lijian An, "Finite groups
   which have maximal covers", arXiv:2103.10598, https://arxiv.org/abs/2103.10598. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.MinMax
public import PaperLib.GroupTheory.PowerGraph.MaximalCover
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Order Bounds and Dihedral Rigidity for Maximal Irredundant Covers

This module formalizes Section 3 (element-order bounds and dihedral characterization) of Lifang
Wang and Lijian An, *Finite groups which have maximal covers* (`arXiv:2103.10598v1`, 2021),
in Lean with standard axioms on `Group.maxIrredundantCoverSize`, `Monoid.maxOrder`,
`Group.maximalCyclicSubgroups`, and `DihedralGroup`.

## Main declarations

- **Finite maximum element orders and maximal cyclic generators**:
  `maxOrder_lt_top_of_finite`, `coe_toNat_maxOrder`, `orderOf_le_toNat_maxOrder`,
  `maxOrder_le_coe_iff`, `maxOrder_eq_coe_iff`,
  `exists_generator_of_mem_maximalCyclicSubgroups`, `maximalCyclicGen`,
  `zpowers_maximalCyclicGen`, `maximalCyclicGen_mem`, `orderOf_maximalCyclicGen`,
  `maximalCyclicGen_injective`, `exists_mem_maximalCyclicSubgroups_card_eq_toNat_maxOrder`,
  `maxIrredundantCoverSize_add_ncard_biUnion_le`,
  `maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two`,
  `ncard_biUnion_ge_card_add_two_mul`.
- **Exponent-2 and exponent-3 formulas**: `maxOrder_eq_two_iff`,
  `maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three`,
  `maxIrredundantCoverSize_eq_of_maxOrder_eq_three`.
- **Upper bound on maximum element order**: `maxOrder_le_sub_maxIrredundantCoverSize_add_one`,
  `coe_sub_maxIrredundantCoverSize_add_one`, `orderOf_le_sub_maxIrredundantCoverSize_add_one`,
  `maxIrredundantCoverSize_add_card_sub_one_le_natCard`.
- **Dihedral rigidity at the upper bound**: `maximalCyclicSubgroup_card_eq_two_of_maxOrder_eq`,
  `nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq`.
- **Prime-order maximal cyclic subgroup bound and order-5 obstruction**:
  `maxIrredundantCoverSize_add_mul_sub_two_add_one_le`,
  `maxIrredundantCoverSize_le_sub_mul_sub_two_sub_one`,
  `not_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_five`.
- **Non-vacuity witnesses**: `dihedralThree_maxOrder_eq_three`,
  `dihedralThree_witness_card_order_three`, `dihedralThree_witness_rigidity`.

## Source correspondence

- `arXiv:2103.10598v1`, Section 3 (*Some properties*):
  - `` (1): `maxOrder_eq_two_iff`.
  - `` (2): `maxIrredundantCoverSize_eq_of_maxOrder_eq_three`,
    `maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three`.
  - ``: `maxOrder_le_sub_maxIrredundantCoverSize_add_one`,
    `orderOf_le_sub_maxIrredundantCoverSize_add_one`,
    `maxIrredundantCoverSize_add_card_sub_one_le_natCard`.
  - `` (1)–(2):
    `maximalCyclicSubgroup_card_eq_two_of_maxOrder_eq`,
    `nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq`.
  - ``: `maxIrredundantCoverSize_le_sub_mul_sub_two_sub_one`,
    `maxIrredundantCoverSize_add_mul_sub_two_add_one_le`.
  - Section 3 (`Theorem=solvable`) and Section 4 (`o(g_1) = 5` obstruction for
    `\lambda(G) = |G| - 5`): `not_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10598

/-! ### 1. Finite Maximum Element Orders and Maximal Cyclic Generators -/

section MaxOrderAndGenerators

variable {G : Type*} [Group G]

/-- Every finite group `G` has finite maximum element order (`Monoid.maxOrder G < ⊤`). -/
theorem maxOrder_lt_top_of_finite [Finite G] : Monoid.maxOrder G < ⊤ :=
  Monoid.maxOrder_lt_top_iff_exponentExists.mpr Monoid.ExponentExists.of_finite

/-- Coercing `(Monoid.maxOrder G).toNat` back to `ℕ∞` recovers `Monoid.maxOrder G` for any
finite group `G`. -/
@[simp]
theorem coe_toNat_maxOrder [Finite G] : ((Monoid.maxOrder G).toNat : ℕ∞) = Monoid.maxOrder G :=
  ENat.natCast_toNat (maxOrder_lt_top_of_finite (G := G)).ne

/-- Every element `g : G` in a finite group has `orderOf g ≤ (Monoid.maxOrder G).toNat`. -/
theorem orderOf_le_toNat_maxOrder [Finite G] (g : G) :
    orderOf g ≤ (Monoid.maxOrder G).toNat := by
  have hle := Monoid.extOrderOf_le_maxOrder g
  rw [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite g), ← coe_toNat_maxOrder, Nat.cast_le]
    at hle
  exact hle

/-- In any finite group `G`, `1 ≤ (Monoid.maxOrder G).toNat`. -/
theorem one_le_toNat_maxOrder [Finite G] : 1 ≤ (Monoid.maxOrder G).toNat := by
  simpa only [orderOf_one] using orderOf_le_toNat_maxOrder (1 : G)

/-- In any finite nontrivial group `G`, `2 ≤ (Monoid.maxOrder G).toNat`. -/
theorem two_le_toNat_maxOrder_of_nontrivial [Finite G] [Nontrivial G] :
    2 ≤ (Monoid.maxOrder G).toNat := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
  have hle := orderOf_le_toNat_maxOrder x
  omega

/-- A finite group `G` has `Monoid.maxOrder G ≤ (n : ℕ∞)` if and only if every element has order
at most `n`. -/
theorem maxOrder_le_coe_iff [Finite G] {n : ℕ} :
    Monoid.maxOrder G ≤ (n : ℕ∞) ↔ ∀ g : G, orderOf g ≤ n := by
  rw [Monoid.maxOrder_le_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · simpa [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite g)] using h g
  · simpa [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite g)] using h g

/-- A finite group `G` has `Monoid.maxOrder G = (n : ℕ∞)` if and only if `n` is the maximum
element order attained in `G`. -/
theorem maxOrder_eq_coe_iff [Finite G] {n : ℕ} :
    Monoid.maxOrder G = (n : ℕ∞) ↔ (∃ g : G, orderOf g = n) ∧ ∀ g : G, orderOf g ≤ n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, _, hg⟩ := Monoid.exists_orderOf_eq_maxOrder (maxOrder_lt_top_of_finite (G := G))
    exact ⟨⟨g, Nat.cast_inj.mp (hg.trans h)⟩, maxOrder_le_coe_iff.mp h.le⟩
  · rintro ⟨⟨g, hg⟩, hle⟩
    refine le_antisymm (maxOrder_le_coe_iff.mpr hle) ?_
    simpa [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite g), hg] using
      Monoid.extOrderOf_le_maxOrder g

/-- Every maximal cyclic subgroup `M ∈ Group.maximalCyclicSubgroups G` admits a generator `g : G`
with `Subgroup.zpowers g = M` and `orderOf g = Nat.card M`. -/
theorem exists_generator_of_mem_maximalCyclicSubgroups {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) :
    ∃ g : G, Subgroup.zpowers g = M ∧ orderOf g = Nat.card M := by
  have hcyc : IsCyclic M := (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  obtain ⟨g, hg⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hcyc
  exact ⟨g, hg, (Nat.card_zpowers g).symm.trans (congrArg (fun S : Subgroup G ↦ Nat.card S) hg)⟩

/-- Choice of a generator for each maximal cyclic subgroup of `G`. -/
noncomputable def maximalCyclicGen (M : ↥(Group.maximalCyclicSubgroups G)) : G :=
  (exists_generator_of_mem_maximalCyclicSubgroups M.2).choose

/-- The cyclic subgroup generated by `maximalCyclicGen M` equals `M`. -/
@[simp]
theorem zpowers_maximalCyclicGen (M : ↥(Group.maximalCyclicSubgroups G)) :
    Subgroup.zpowers (maximalCyclicGen M) = M.1 :=
  (exists_generator_of_mem_maximalCyclicSubgroups M.2).choose_spec.1

/-- The chosen generator `maximalCyclicGen M` belongs to `M`. -/
theorem maximalCyclicGen_mem (M : ↥(Group.maximalCyclicSubgroups G)) :
    maximalCyclicGen M ∈ M.1 := by
  rw [← zpowers_maximalCyclicGen M]
  exact Subgroup.mem_zpowers _

/-- The order of `maximalCyclicGen M` equals `Nat.card M`. -/
theorem orderOf_maximalCyclicGen (M : ↥(Group.maximalCyclicSubgroups G)) :
    orderOf (maximalCyclicGen M) = Nat.card M.1 :=
  (exists_generator_of_mem_maximalCyclicSubgroups M.2).choose_spec.2

/-- The generator map `maximalCyclicGen` is injective on `Group.maximalCyclicSubgroups G`. -/
theorem maximalCyclicGen_injective : Function.Injective (maximalCyclicGen (G := G)) := by
  intro M₁ M₂ hEq
  apply Subtype.ext
  rw [← zpowers_maximalCyclicGen M₁, ← zpowers_maximalCyclicGen M₂, hEq]

/-- The generator `maximalCyclicGen M` cannot belong to any distinct cyclic subgroup `K` of
`G`. -/
theorem maximalCyclicGen_notMem_of_isCyclic_of_ne (M : ↥(Group.maximalCyclicSubgroups G))
    {K : Subgroup G} (hK : IsCyclic K) (hne : M.1 ≠ K) :
    maximalCyclicGen M ∉ K := by
  intro hmem
  have hle : M.1 ≤ K := by
    rw [← zpowers_maximalCyclicGen M, Subgroup.zpowers_le]
    exact hmem
  exact hne ((Group.mem_maximalCyclicSubgroups_iff.mp M.2).eq_of_le hK hle)

/-- The generator `maximalCyclicGen M` cannot belong to any distinct maximal cyclic subgroup `K`. -/
theorem maximalCyclicGen_notMem_of_ne {M K : ↥(Group.maximalCyclicSubgroups G)} (hne : M ≠ K) :
    maximalCyclicGen M ∉ K.1 :=
  maximalCyclicGen_notMem_of_isCyclic_of_ne M
    (Group.mem_maximalCyclicSubgroups_iff.mp K.2).isCyclic (fun h ↦ hne (Subtype.ext h))

/-- In a finite nontrivial group `G`, every maximal cyclic subgroup has cardinality at least `2`. -/
theorem two_le_card_of_mem_maximalCyclicSubgroups [Finite G] [Nontrivial G] {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) : 2 ≤ Nat.card M := by
  have hne_bot : M ≠ ⊥ := fun hbot ↦
    Group.not_isMaximalCyclicSubgroup_bot (hbot ▸ Group.mem_maximalCyclicSubgroups_iff.mp hM)
  have hne1 : Nat.card M ≠ 1 := mt Subgroup.card_eq_one.mp hne_bot
  have hpos : 0 < Nat.card M := Nat.card_pos
  omega

/-- In a finite group `G`, every maximal cyclic subgroup has cardinality at most
`(Monoid.maxOrder G).toNat`. -/
theorem card_le_toNat_maxOrder_of_mem_maximalCyclicSubgroups [Finite G] {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) :
    Nat.card M ≤ (Monoid.maxOrder G).toNat := by
  obtain ⟨g, -, hord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM
  rw [← hord]
  exact orderOf_le_toNat_maxOrder g

/-- In any finite group `G`, there exists a maximal cyclic subgroup whose cardinality equals
`(Monoid.maxOrder G).toNat`. -/
theorem exists_mem_maximalCyclicSubgroups_card_eq_toNat_maxOrder [Finite G] :
    ∃ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = (Monoid.maxOrder G).toNat := by
  obtain ⟨g, _, hg⟩ := Monoid.exists_orderOf_eq_maxOrder (maxOrder_lt_top_of_finite (G := G))
  obtain ⟨z, hzM, hgz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers g
  have hord_g : orderOf g = (Monoid.maxOrder G).toNat := by
    rw [← coe_toNat_maxOrder] at hg
    exact Nat.cast_inj.mp hg
  have hdvd : orderOf g ∣ orderOf z := orderOf_dvd_of_mem_zpowers hgz
  have hpos_z : 0 < orderOf z := (isOfFinOrder_of_finite z).orderOf_pos
  have hle1 : (Monoid.maxOrder G).toNat ≤ orderOf z :=
    hord_g ▸ Nat.le_of_dvd hpos_z hdvd
  have hle2 : orderOf z ≤ (Monoid.maxOrder G).toNat := orderOf_le_toNat_maxOrder z
  refine ⟨Subgroup.zpowers z, hzM, ?_⟩
  rw [Nat.card_zpowers]
  omega

/-- If `Monoid.maxOrder G = (n : ℕ∞)` in a finite group `G`, then there exists a maximal cyclic
subgroup of order `n`. -/
theorem exists_maximalCyclicSubgroup_of_maxOrder_eq [Finite G] {n : ℕ}
    (h : Monoid.maxOrder G = (n : ℕ∞)) :
    ∃ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = n := by
  obtain ⟨M, hM, hcard⟩ := exists_mem_maximalCyclicSubgroups_card_eq_toNat_maxOrder (G := G)
  refine ⟨M, hM, ?_⟩
  rwa [h, ENat.toNat_natCast] at hcard

private lemma ncard_subgroup (M : Subgroup G) :
    (M : Set G).ncard = Nat.card M :=
  (Nat.card_coe_set_eq (M : Set G)).symm

/-- General counting bound for any subset `S` of maximal cyclic subgroups in a finite group `G`:
the remaining maximal cyclic subgroups contribute distinct elements outside `⋃ M ∈ S, M`. -/
theorem maxIrredundantCoverSize_add_ncard_biUnion_le [Finite G] {S : Set (Subgroup G)}
    (hS : S ⊆ Group.maximalCyclicSubgroups G) :
    Group.maxIrredundantCoverSize G + (⋃ M ∈ S, (M : Set G)).ncard ≤ Nat.card G + S.ncard := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let D : Set (Subgroup G) := Group.maximalCyclicSubgroups G \ S
  let U : Set G := ⋃ M ∈ S, (M : Set G)
  have hmem : ∀ M : ↥D, maximalCyclicGen ⟨M.1, M.2.1⟩ ∈ Uᶜ := by
    rintro ⟨M, hMM, hMS⟩ hmemU
    simp only [U, Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hmemU
    obtain ⟨K, hKS, hgenK⟩ := hmemU
    have hKcyc : IsCyclic K := (Group.mem_maximalCyclicSubgroups_iff.mp (hS hKS)).isCyclic
    exact maximalCyclicGen_notMem_of_isCyclic_of_ne ⟨M, hMM⟩ hKcyc
      (fun hEq : M = K ↦ hMS (hEq ▸ hKS)) hgenK
  let f : ↥D → ↥Uᶜ := fun M ↦ ⟨maximalCyclicGen ⟨M.1, M.2.1⟩, hmem M⟩
  have hfinj : Function.Injective f := fun M₁ M₂ hEq ↦ by
    have hgen : maximalCyclicGen ⟨M₁.1, M₁.2.1⟩ = maximalCyclicGen ⟨M₂.1, M₂.2.1⟩ :=
      congrArg Subtype.val hEq
    have hMeq : (⟨M₁.1, M₁.2.1⟩ : ↥(Group.maximalCyclicSubgroups G)) = ⟨M₂.1, M₂.2.1⟩ :=
      maximalCyclicGen_injective hgen
    have hval : M₁.1 = M₂.1 :=
      congrArg (fun K : ↥(Group.maximalCyclicSubgroups G) ↦ K.1) hMeq
    exact Subtype.ext hval
  have hcard_le : D.ncard ≤ (Uᶜ).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hfinj
  have hD : D.ncard + S.ncard = Group.maxIrredundantCoverSize G := by
    rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
    exact Set.ncard_sdiff_add_ncard_of_subset hS (Set.toFinite _)
  have hU : (Uᶜ).ncard + U.ncard = Nat.card G := by
    rw [Set.compl_eq_univ_sdiff]
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ U) (Set.toFinite Set.univ)
    rwa [Set.ncard_univ G] at hsum
  dsimp only [D, U] at hcard_le hD hU
  omega

/-- Exact counting equality when every maximal cyclic subgroup outside a nonempty subset `S` has
cardinality `2`. -/
theorem maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two [Finite G]
    {S : Set (Subgroup G)} (hS : S ⊆ Group.maximalCyclicSubgroups G) (hSne : S.Nonempty)
    (h2 : ∀ M ∈ Group.maximalCyclicSubgroups G \ S, Nat.card M = 2) :
    Group.maxIrredundantCoverSize G + (⋃ M ∈ S, (M : Set G)).ncard = Nat.card G + S.ncard := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let D : Set (Subgroup G) := Group.maximalCyclicSubgroups G \ S
  let U : Set G := ⋃ M ∈ S, (M : Set G)
  have hmem : ∀ M : ↥D, maximalCyclicGen ⟨M.1, M.2.1⟩ ∈ Uᶜ := by
    rintro ⟨M, hMM, hMS⟩ hmemU
    simp only [U, Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hmemU
    obtain ⟨K, hKS, hgenK⟩ := hmemU
    have hKcyc : IsCyclic K := (Group.mem_maximalCyclicSubgroups_iff.mp (hS hKS)).isCyclic
    exact maximalCyclicGen_notMem_of_isCyclic_of_ne ⟨M, hMM⟩ hKcyc
      (fun hEq : M = K ↦ hMS (hEq ▸ hKS)) hgenK
  let f : ↥D → ↥Uᶜ := fun M ↦ ⟨maximalCyclicGen ⟨M.1, M.2.1⟩, hmem M⟩
  have hfbij : Function.Bijective f := by
    refine ⟨fun M₁ M₂ hEq ↦ ?_, fun ⟨x, hxU⟩ ↦ ?_⟩
    · have hgen : maximalCyclicGen ⟨M₁.1, M₁.2.1⟩ = maximalCyclicGen ⟨M₂.1, M₂.2.1⟩ :=
        congrArg Subtype.val hEq
      have hMeq : (⟨M₁.1, M₁.2.1⟩ : ↥(Group.maximalCyclicSubgroups G)) = ⟨M₂.1, M₂.2.1⟩ :=
        maximalCyclicGen_injective hgen
      have hval : M₁.1 = M₂.1 :=
        congrArg (fun K : ↥(Group.maximalCyclicSubgroups G) ↦ K.1) hMeq
      exact Subtype.ext hval
    · obtain ⟨K₀, hK₀S⟩ := hSne
      have h1U : (1 : G) ∈ U := Set.mem_biUnion hK₀S (one_mem K₀)
      have hx1 : x ≠ 1 := fun h1 ↦ hxU (h1 ▸ h1U)
      obtain ⟨z, hzM, hxz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers x
      have hMS : Subgroup.zpowers z ∉ S := fun hmemS ↦ hxU (Set.mem_biUnion hmemS hxz)
      have hMD : Subgroup.zpowers z ∈ D := ⟨hzM, hMS⟩
      let M : ↥D := ⟨Subgroup.zpowers z, hMD⟩
      have hcard2 : Nat.card M.1 = 2 := h2 M.1 hMD
      have hord2 : orderOf (maximalCyclicGen ⟨M.1, M.2.1⟩) = 2 :=
        (orderOf_maximalCyclicGen ⟨M.1, M.2.1⟩).trans hcard2
      have hx_in : x ∈ Subgroup.zpowers (maximalCyclicGen ⟨M.1, M.2.1⟩) := by
        rw [zpowers_maximalCyclicGen]
        exact hxz
      rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hord2).mp hx_in with rfl | hEq
      · exact absurd rfl hx1
      · exact ⟨M, Subtype.ext hEq.symm⟩
  have hcard_eq : D.ncard = (Uᶜ).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f hfbij)
  have hD : D.ncard + S.ncard = Group.maxIrredundantCoverSize G := by
    rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
    exact Set.ncard_sdiff_add_ncard_of_subset hS (Set.toFinite _)
  have hU : (Uᶜ).ncard + U.ncard = Nat.card G := by
    rw [Set.compl_eq_univ_sdiff]
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ U) (Set.toFinite Set.univ)
    rwa [Set.ncard_univ G] at hsum
  dsimp only [D, U] at hcard_eq hD hU
  omega

/-- Lower bound on the union of a set `S` of maximal cyclic subgroups containing `M₀` such that
every `M ∈ S` distinct from `M₀` has cardinality at least `3`: each additional member contributes
at least its two distinct inverse generators outside `M₀`. -/
theorem ncard_biUnion_ge_card_add_two_mul [Finite G] {S : Set (Subgroup G)} {M₀ : Subgroup G}
    (hS : S ⊆ Group.maximalCyclicSubgroups G) (hM₀ : M₀ ∈ S)
    (h3 : ∀ M ∈ S, M ≠ M₀ → 3 ≤ Nat.card M) :
    Nat.card M₀ + 2 * (S.ncard - 1) ≤ (⋃ M ∈ S, (M : Set G)).ncard := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let D : Set (Subgroup G) := S \ {M₀}
  let U : Set G := ⋃ M ∈ S, (M : Set G)
  let V : Set G := U \ (M₀ : Set G)
  let genPair : ↥D × Bool → G := fun ⟨M, b⟩ ↦
    if b then maximalCyclicGen ⟨M.1, hS M.2.1⟩ else (maximalCyclicGen ⟨M.1, hS M.2.1⟩)⁻¹
  have hgen_not_mem : ∀ M : ↥D, ∀ {K : Subgroup G}, IsCyclic K → M.1 ≠ K →
      maximalCyclicGen ⟨M.1, hS M.2.1⟩ ∉ K ∧ (maximalCyclicGen ⟨M.1, hS M.2.1⟩)⁻¹ ∉ K := by
    intro M K hK hne
    have h1 := maximalCyclicGen_notMem_of_isCyclic_of_ne ⟨M.1, hS M.2.1⟩ hK hne
    exact ⟨h1, fun hinv ↦ h1 (inv_inv (maximalCyclicGen ⟨M.1, hS M.2.1⟩) ▸ K.inv_mem hinv)⟩
  have hmemV : ∀ p : ↥D × Bool, genPair p ∈ V := by
    rintro ⟨M, b⟩
    have hnot := (hgen_not_mem M (Group.mem_maximalCyclicSubgroups_iff.mp (hS hM₀)).isCyclic
      M.2.2)
    have hM_mem : maximalCyclicGen ⟨M.1, hS M.2.1⟩ ∈ M.1 :=
      maximalCyclicGen_mem ⟨M.1, hS M.2.1⟩
    cases b with
    | true =>
      exact ⟨Set.mem_biUnion M.2.1 hM_mem, hnot.1⟩
    | false =>
      exact ⟨Set.mem_biUnion M.2.1 (M.1.inv_mem hM_mem), hnot.2⟩
  let f : ↥D × Bool → ↥V := fun p ↦ ⟨genPair p, hmemV p⟩
  have hfinj : Function.Injective f := by
    rintro ⟨M₁, b₁⟩ ⟨M₂, b₂⟩ hEq
    have hval : genPair (M₁, b₁) = genPair (M₂, b₂) := congrArg Subtype.val hEq
    have hMeq : M₁ = M₂ := by
      by_contra hne
      have hMne : M₁.1 ≠ M₂.1 := fun h ↦ hne (Subtype.ext h)
      have hK₂ : IsCyclic M₂.1 := (Group.mem_maximalCyclicSubgroups_iff.mp (hS M₂.2.1)).isCyclic
      have hnot := hgen_not_mem M₁ hK₂ hMne
      have hmem₂ : genPair (M₂, b₂) ∈ M₂.1 := by
        have hg₂ : maximalCyclicGen ⟨M₂.1, hS M₂.2.1⟩ ∈ M₂.1 :=
          maximalCyclicGen_mem ⟨M₂.1, hS M₂.2.1⟩
        cases b₂ <;> simp only [genPair]
        · exact M₂.1.inv_mem hg₂
        · exact hg₂
      rw [← hval] at hmem₂
      cases b₁ <;> simp only [genPair] at hmem₂
      · exact hnot.2 hmem₂
      · exact hnot.1 hmem₂
    subst hMeq
    have hord : 3 ≤ orderOf (maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩) := by
      rw [orderOf_maximalCyclicGen]
      exact h3 M₁.1 M₁.2.1 M₁.2.2
    have hne_inv : maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩ ≠
        (maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩)⁻¹ := by
      intro hinv
      have hsq : (maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩) ^ 2 = 1 := by
        rw [sq]
        exact mul_eq_one_iff_eq_inv.mpr hinv
      have hdvd : orderOf (maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩) ∣ 2 :=
        orderOf_dvd_of_pow_eq_one hsq
      have hle2 : orderOf (maximalCyclicGen ⟨M₁.1, hS M₁.2.1⟩) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hval.symm hne_inv
    · exact absurd hval hne_inv
    · rfl
  have hle_V : 2 * D.ncard ≤ V.ncard := by
    have hcard := Nat.card_le_card_of_injective f hfinj
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [Nat.card_prod, Nat.card_coe_set_eq, hbool, mul_comm, Nat.card_coe_set_eq] at hcard
    exact hcard
  have hD : D.ncard = S.ncard - 1 := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hM₀)
      (Set.toFinite S)
    rw [Set.ncard_singleton] at hsum
    dsimp only [D]
    omega
  have hsub : (M₀ : Set G) ⊆ U := Set.subset_biUnion_of_mem (u := fun M : Subgroup G ↦ (M : Set G))
    hM₀
  have hU : V.ncard + (M₀ : Set G).ncard = U.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite U)
  have hM₀_card : (M₀ : Set G).ncard = Nat.card M₀ := ncard_subgroup M₀
  dsimp only [V, U] at hU hle_V
  omega

private lemma inf_eq_bot_of_mem_maximalCyclicSubgroups_of_prime {M₁ M₂ : Subgroup G} {p : ℕ}
    (hp : p.Prime) (hM₁ : M₁ ∈ Group.maximalCyclicSubgroups G) (hcard₁ : Nat.card M₁ = p)
    (hM₂ : M₂ ∈ Group.maximalCyclicSubgroups G) (hne : M₁ ≠ M₂) :
    M₁ ⊓ M₂ = ⊥ := by
  have hdvd : Nat.card ↥(M₁ ⊓ M₂) ∣ p :=
    hcard₁ ▸ Subgroup.card_dvd_of_le (inf_le_left : M₁ ⊓ M₂ ≤ M₁)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    have : Finite M₁ := Nat.finite_of_card_ne_zero (hcard₁ ▸ hp.ne_zero)
    have hinf_eq : M₁ ⊓ M₂ = M₁ :=
      Subgroup.eq_of_le_of_card_ge (inf_le_left : M₁ ⊓ M₂ ≤ M₁) (by rw [hp_eq, hcard₁])
    have hle : M₁ ≤ M₂ := hinf_eq ▸ inf_le_right
    have hM₂cyc : IsCyclic M₂ := (Group.mem_maximalCyclicSubgroups_iff.mp hM₂).isCyclic
    exact hne ((Group.mem_maximalCyclicSubgroups_iff.mp hM₁).eq_of_le hM₂cyc hle)

private lemma ncard_biUnion_eq_of_pairwise_inf_bot [Finite G] {S : Set (Subgroup G)}
    (hSne : S.Nonempty) {m : ℕ} (hm : ∀ M ∈ S, Nat.card M = m)
    (hdisj : S.Pairwise fun M₁ M₂ ↦ M₁ ⊓ M₂ = ⊥) :
    (⋃ M ∈ S, (M : Set G)).ncard = 1 + S.ncard * (m - 1) := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Finite ↥S := Set.toFinite S
  have : Fintype ↥S := Fintype.ofFinite ↥S
  let U : Set G := ⋃ M ∈ S, (M : Set G)
  let W : Set G := U \ {(1 : G)}
  let f : (Σ M : ↥S, ↥((M.1 : Set G) \ {(1 : G)})) → ↥W :=
    fun ⟨M, x⟩ ↦ ⟨x.1, Set.mem_biUnion M.2 x.2.1, x.2.2⟩
  have hfbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨M₁, x₁, hx₁M, hx₁1⟩ ⟨M₂, x₂, hx₂M, hx₂1⟩ hEq
      have hx : x₁ = x₂ := congrArg Subtype.val hEq
      subst hx
      have hMeq : M₁ = M₂ := by
        by_contra hne
        have hMne : M₁.1 ≠ M₂.1 := fun h ↦ hne (Subtype.ext h)
        have hbot : M₁.1 ⊓ M₂.1 = ⊥ := hdisj M₁.2 M₂.2 hMne
        have hmem_bot : x₁ ∈ (⊥ : Subgroup G) := hbot ▸ ⟨hx₁M, hx₂M⟩
        exact hx₁1 (Subgroup.mem_bot.mp hmem_bot)
      subst hMeq
      rfl
    · rintro ⟨x, hxU, hx1⟩
      simp only [U, Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hxU
      obtain ⟨M, hMS, hxM⟩ := hxU
      exact ⟨⟨⟨M, hMS⟩, ⟨x, hxM, hx1⟩⟩, rfl⟩
  have hW_card : W.ncard = S.ncard * (m - 1) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hfbij), Nat.card_sigma]
    have hterm : ∀ M : ↥S, Nat.card ↥((M.1 : Set G) \ {(1 : G)}) = m - 1 := fun M ↦ by
      rw [Nat.card_coe_set_eq]
      have hsub : {(1 : G)} ⊆ (M.1 : Set G) := Set.singleton_subset_iff.mpr (one_mem M.1)
      have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite (M.1 : Set G))
      rw [Set.ncard_singleton, ncard_subgroup, hm M.1 M.2] at hsum
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq, smul_eq_mul]
  obtain ⟨M₀, hM₀S⟩ := hSne
  have h1U : {(1 : G)} ⊆ U := Set.singleton_subset_iff.mpr (Set.mem_biUnion hM₀S (one_mem M₀))
  have hsum := Set.ncard_sdiff_add_ncard_of_subset h1U (Set.toFinite U)
  rw [Set.ncard_singleton] at hsum
  dsimp only [W, U] at hW_card hsum
  omega

end MaxOrderAndGenerators

/-! ### 2. Proposition 3.1: Exponent-2 Equivalence and Exponent-3 Formula -/

section PropThreeOne

private lemma maxOrder_le_sub_cover_aux {G : Type*} [Group G] [Finite G] :
    Monoid.maxOrder G ≤ ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) := by
  obtain ⟨M₀, hM₀, hcard₀⟩ := exists_mem_maximalCyclicSubgroups_card_eq_toNat_maxOrder (G := G)
  have hle_sum := maxIrredundantCoverSize_add_ncard_biUnion_le
    (Set.singleton_subset_iff.mpr hM₀)
  have hU : (⋃ M ∈ ({M₀} : Set (Subgroup G)), (M : Set G)) = (M₀ : Set G) := by
    ext x
    simp
  rw [hU, Set.ncard_singleton, ncard_subgroup, hcard₀] at hle_sum
  have hcov_le : Group.maxIrredundantCoverSize G ≤ Nat.card G :=
    Group.maxIrredundantCoverSize_le_natCard
  have htoNat : (Monoid.maxOrder G).toNat ≤ Nat.card G - Group.maxIrredundantCoverSize G + 1 := by
    omega
  rw [← coe_toNat_maxOrder, Nat.cast_le]
  exact htoNat

/-- In any finite group `G`, the maximum element order equals `2` if and only if
`Group.maxIrredundantCoverSize G = Nat.card G - 1`. -/
theorem maxOrder_eq_two_iff {G : Type*} [Group G] [Finite G] :
    Monoid.maxOrder G = 2 ↔ Group.maxIrredundantCoverSize G = Nat.card G - 1 := by
  constructor
  · intro hmax
    have hnt : Nontrivial G := by
      by_contra hnot
      have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
      have h1 : Monoid.maxOrder G = 1 := Monoid.maxOrder_of_subsingleton G
      rw [h1] at hmax
      exact absurd hmax (by decide)
    have htoNat : (Monoid.maxOrder G).toNat = 2 := by rw [hmax]; rfl
    have h2 : ∀ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = 2 := fun M hM ↦ by
      have hge := two_le_card_of_mem_maximalCyclicSubgroups hM
      have hle := htoNat ▸ card_le_toNat_maxOrder_of_mem_maximalCyclicSubgroups hM
      omega
    obtain ⟨M₀, hM₀, _⟩ := exists_mem_maximalCyclicSubgroups_card_eq_toNat_maxOrder (G := G)
    have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two
      (Set.singleton_subset_iff.mpr hM₀) ⟨M₀, Set.mem_singleton M₀⟩
      (fun M hMD ↦ h2 M hMD.1)
    have hU : (⋃ M ∈ ({M₀} : Set (Subgroup G)), (M : Set G)) = (M₀ : Set G) := by
      ext x
      simp
    rw [hU, Set.ncard_singleton, ncard_subgroup, h2 M₀ hM₀] at hsum
    have hpos : 1 ≤ Nat.card G := Nat.card_pos
    omega
  · intro hcov
    have hnt : Nontrivial G := by
      by_contra hnot
      have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
      rw [Group.maxIrredundantCoverSize_of_subsingleton, Nat.card_unique] at hcov
      omega
    have hle : Monoid.maxOrder G ≤ ((2 : ℕ) : ℕ∞) := by
      have hbound := maxOrder_le_sub_cover_aux (G := G)
      have hcard_pos : 1 ≤ Nat.card G := Nat.card_pos
      have h2 : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 2 := by omega
      rwa [h2] at hbound
    have hge : 2 ≤ (Monoid.maxOrder G).toNat := two_le_toNat_maxOrder_of_nontrivial
    have hle' : (Monoid.maxOrder G).toNat ≤ 2 := by
      rw [← coe_toNat_maxOrder, Nat.cast_le] at hle
      exact hle
    rw [← coe_toNat_maxOrder]
    have htoNat2 : (Monoid.maxOrder G).toNat = 2 := by omega
    rw [htoNat2]
    rfl

/-- Addition identity for finite groups with maximum element order `3`:
`Group.maxIrredundantCoverSize G + Nat.card {H : Subgroup G // Nat.card H = 3} + 1 = Nat.card G`.
-/
theorem maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three
    {G : Type*} [Group G] [Finite G] (hmax : Monoid.maxOrder G = 3) :
    Group.maxIrredundantCoverSize G + Nat.card {H : Subgroup G // Nat.card H = 3} + 1 =
      Nat.card G := by
  have htoNat : (Monoid.maxOrder G).toNat = 3 := by rw [hmax]; rfl
  have hmax_coe : Monoid.maxOrder G = ((3 : ℕ) : ℕ∞) := hmax
  obtain ⟨g₀, hg₀⟩ := (maxOrder_eq_coe_iff.mp hmax_coe).1
  have hnt : Nontrivial G := ⟨⟨g₀, 1, fun h ↦ by rw [h, orderOf_one] at hg₀; omega⟩⟩
  let S : Set (Subgroup G) := {H : Subgroup G | Nat.card H = 3}
  have hS_sub : S ⊆ Group.maximalCyclicSubgroups G := by
    intro H hH
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hHcyc : IsCyclic H := isCyclic_of_prime_card hH
    refine ⟨hHcyc, fun K hK hle ↦ ?_⟩
    obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    have hz_le : orderOf z ≤ 3 := htoNat ▸ orderOf_le_toNat_maxOrder z
    have hcard_le : Nat.card (Subgroup.zpowers z) ≤ 3 := by rwa [Nat.card_zpowers]
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hH]; exact hcard_le)
  have hSne : S.Nonempty := ⟨Subgroup.zpowers g₀, by rw [Set.mem_ofPred_eq, Nat.card_zpowers, hg₀]⟩
  have h2 : ∀ M ∈ Group.maximalCyclicSubgroups G \ S, Nat.card M = 2 := by
    intro M ⟨hM, hMS⟩
    have hge := two_le_card_of_mem_maximalCyclicSubgroups hM
    have hle := htoNat ▸ card_le_toNat_maxOrder_of_mem_maximalCyclicSubgroups hM
    have hne3 : Nat.card M ≠ 3 := hMS
    omega
  have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two hS_sub hSne h2
  have hdisj : S.Pairwise fun M₁ M₂ ↦ M₁ ⊓ M₂ = ⊥ := fun M₁ h₁ M₂ h₂ hne ↦
    inf_eq_bot_of_mem_maximalCyclicSubgroups_of_prime Nat.prime_three (hS_sub h₁) h₁ (hS_sub h₂) hne
  have hU : (⋃ M ∈ S, (M : Set G)).ncard = 1 + S.ncard * 2 :=
    ncard_biUnion_eq_of_pairwise_inf_bot hSne (fun _ h ↦ h) hdisj
  have hS_card : S.ncard = Nat.card {H : Subgroup G // Nat.card H = 3} :=
    (Nat.card_coe_set_eq S).symm
  omega

/-- If a finite group `G` has maximum element order `3`, then
`Group.maxIrredundantCoverSize G = Nat.card G - Nat.card {H : Subgroup G // Nat.card H = 3} - 1`.
-/
theorem maxIrredundantCoverSize_eq_of_maxOrder_eq_three {G : Type*} [Group G] [Finite G]
    (hmax : Monoid.maxOrder G = 3) :
    Group.maxIrredundantCoverSize G =
      Nat.card G - Nat.card {H : Subgroup G // Nat.card H = 3} - 1 := by
  have hsum := maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three hmax
  omega

end PropThreeOne

/-! ### 3. Proposition 3.2: Upper Bound on Maximum Element Order -/

section PropThreeTwo

/-- For any finite group `G`, `Monoid.maxOrder G ≤ Nat.card G - Group.maxIrredundantCoverSize G + 1`
in `ℕ∞`. -/
theorem maxOrder_le_sub_maxIrredundantCoverSize_add_one {G : Type*} [Group G] [Finite G] :
    Monoid.maxOrder G ≤ ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) :=
  maxOrder_le_sub_cover_aux

/-- Compatibility rewrite between the natural-number cast
`((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞)` and `ℕ∞` subtraction. -/
theorem coe_sub_maxIrredundantCoverSize_add_one {G : Type*} [Group G] :
    ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) =
      (Nat.card G : ℕ∞) - (Group.maxIrredundantCoverSize G : ℕ∞) + 1 := by
  rw [Nat.cast_add, ENat.natCast_sub, Nat.cast_one]

/-- Natural-number element-order form: for every `g : G` in a finite group `G`,
`orderOf g ≤ Nat.card G - Group.maxIrredundantCoverSize G + 1`. -/
theorem orderOf_le_sub_maxIrredundantCoverSize_add_one {G : Type*} [Group G] [Finite G] (g : G) :
    orderOf g ≤ Nat.card G - Group.maxIrredundantCoverSize G + 1 := by
  have h1 := orderOf_le_toNat_maxOrder g
  have h2 := maxOrder_le_sub_maxIrredundantCoverSize_add_one (G := G)
  rw [← coe_toNat_maxOrder, Nat.cast_le] at h2
  omega

/-- Addition form for any maximal cyclic subgroup `M`:
`Group.maxIrredundantCoverSize G + (Nat.card M - 1) ≤ Nat.card G`. -/
theorem maxIrredundantCoverSize_add_card_sub_one_le_natCard {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G) :
    Group.maxIrredundantCoverSize G + (Nat.card M - 1) ≤ Nat.card G := by
  have hle := maxIrredundantCoverSize_add_ncard_biUnion_le (Set.singleton_subset_iff.mpr hM)
  have hU : (⋃ K ∈ ({M} : Set (Subgroup G)), (K : Set G)) = (M : Set G) := by
    ext x
    simp
  rw [hU, Set.ncard_singleton, ncard_subgroup] at hle
  have hpos : 1 ≤ Nat.card M := Nat.card_pos
  omega

end PropThreeTwo

/-! ### 4. Theorem 3.3: Rigidity and Dihedral Classification at Equality -/

section TheoremThreeThree

/-- First part of the rigidity theorem at equality: if `G` is finite, non-cyclic, and
`Monoid.maxOrder G = Nat.card G - Group.maxIrredundantCoverSize G + 1`, then there is a maximal
cyclic subgroup `M₀` of order `Nat.card G - Group.maxIrredundantCoverSize G + 1`, every other
maximal cyclic subgroup has order `2`, and every element outside `M₀` has order `2`. -/
theorem maximalCyclicSubgroup_card_eq_two_of_maxOrder_eq {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G)
    (hmax : Monoid.maxOrder G =
      ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞)) :
    ∃ M₀ ∈ Group.maximalCyclicSubgroups G,
      Nat.card M₀ = Nat.card G - Group.maxIrredundantCoverSize G + 1 ∧
      (∀ M ∈ Group.maximalCyclicSubgroups G, M ≠ M₀ → Nat.card M = 2) ∧
      (∀ g : G, g ∉ M₀ → orderOf g = 2) := by
  have hnt : Nontrivial G := by
    by_contra hnot
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
    exact hnc isCyclic_of_subsingleton
  let n := Nat.card G - Group.maxIrredundantCoverSize G + 1
  obtain ⟨M₀, hM₀, hcard₀⟩ := exists_maximalCyclicSubgroup_of_maxOrder_eq hmax
  have hM_eq2 : ∀ M ∈ Group.maximalCyclicSubgroups G, M ≠ M₀ → Nat.card M = 2 := by
    intro M hM hne
    have hge2 : 2 ≤ Nat.card M := two_le_card_of_mem_maximalCyclicSubgroups hM
    by_contra hne2
    have hge3 : 3 ≤ Nat.card M := by omega
    let S : Set (Subgroup G) := {M₀, M}
    have hS_sub : S ⊆ Group.maximalCyclicSubgroups G :=
      Set.insert_subset hM₀ (Set.singleton_subset_iff.mpr hM)
    have hS_card : S.ncard = 2 := Set.ncard_pair hne.symm
    have hU_ge := ncard_biUnion_ge_card_add_two_mul hS_sub (Set.mem_insert M₀ {M})
      (fun K hKS hK0 ↦ by
        rcases hKS with rfl | rfl
        · exact absurd rfl hK0
        · exact hge3)
    have hU_le := maxIrredundantCoverSize_add_ncard_biUnion_le hS_sub
    have hcov_le : Group.maxIrredundantCoverSize G ≤ Nat.card G :=
      Group.maxIrredundantCoverSize_le_natCard
    rw [hS_card] at hU_ge hU_le
    rw [hcard₀] at hU_ge
    omega
  refine ⟨M₀, hM₀, hcard₀, hM_eq2, fun g hg ↦ ?_⟩
  have hg1 : g ≠ 1 := fun h1 ↦ hg (h1 ▸ one_mem M₀)
  obtain ⟨z, hzM, hgz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers g
  have hzne : Subgroup.zpowers z ≠ M₀ := fun heq ↦ hg (heq ▸ hgz)
  have hcard_z : Nat.card (Subgroup.zpowers z) = 2 := hM_eq2 _ hzM hzne
  have hdvd : orderOf g ∣ 2 := by
    have hd := orderOf_dvd_of_mem_zpowers hgz
    rwa [← Nat.card_zpowers z, hcard_z] at hd
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg1
  have hle2 : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Dihedral classification at equality: if `G` is finite, non-cyclic, satisfies
`Group.maxIrredundantCoverSize G < Nat.card G - 1`, and attains the upper bound
`Monoid.maxOrder G = Nat.card G - Group.maxIrredundantCoverSize G + 1`, then `G` is isomorphic to
`DihedralGroup (Nat.card G - Group.maxIrredundantCoverSize G + 1)`. -/
theorem nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (hlt : Group.maxIrredundantCoverSize G < Nat.card G - 1)
    (hmax : Monoid.maxOrder G =
      ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞)) :
    Nonempty (G ≃* DihedralGroup (Nat.card G - Group.maxIrredundantCoverSize G + 1)) := by
  have hnt : Nontrivial G := by
    by_contra hnot
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
    exact hnc isCyclic_of_subsingleton
  let n := Nat.card G - Group.maxIrredundantCoverSize G + 1
  have h1lt : 1 < Nat.card G := Finite.one_lt_card
  have hn3 : 3 ≤ n := by omega
  obtain ⟨M₀, hM₀, hcard₀, _, h_ord2⟩ :=
    maximalCyclicSubgroup_card_eq_two_of_maxOrder_eq hnc hmax
  obtain ⟨g₁, hg₁_eq, hg₁_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₀
  have hg₁_ord_n : orderOf g₁ = n := hg₁_ord.trans hcard₀
  have hnot_top : M₀ ≠ ⊤ := fun htop ↦
    hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g₁, hg₁_eq.trans htop⟩)
  have hex_x : ∃ x : G, x ∉ M₀ := by
    by_contra hno
    push Not at hno
    exact hnot_top ((Subgroup.eq_top_iff' M₀).mpr hno)
  obtain ⟨x, hx⟩ := hex_x
  have hord_x : orderOf x = 2 := h_ord2 x hx
  have hx1 : x ≠ 1 := fun h1 ↦ hx (h1 ▸ one_mem M₀)
  have hx_sq : x * x = 1 := by
    simpa [sq, hord_x] using pow_orderOf_eq_one x
  have hgx_not : g₁ * x ∉ M₀ := by
    intro hmem
    have hg₁_mem : g₁ ∈ M₀ := hg₁_eq ▸ Subgroup.mem_zpowers g₁
    have hx_mem : x ∈ M₀ := by
      have : g₁⁻¹ * (g₁ * x) = x := inv_mul_cancel_left g₁ x
      exact this ▸ M₀.mul_mem (M₀.inv_mem hg₁_mem) hmem
    exact hx hx_mem
  have hord_gx : orderOf (g₁ * x) = 2 := h_ord2 (g₁ * x) hgx_not
  have hgx1 : g₁ * x ≠ 1 := fun h1 ↦ hgx_not (h1 ▸ one_mem M₀)
  have hgx_sq : (g₁ * x) * (g₁ * x) = 1 := by
    simpa [sq, hord_gx] using pow_orderOf_eq_one (g₁ * x)
  have hst_ord : orderOf ((g₁ * x) * x) = n := by
    rw [mul_assoc, hx_sq, mul_one]
    exact hg₁_ord_n
  have hgen : Subgroup.closure ({g₁ * x, x} : Set G) = ⊤ := by
    by_contra hne_top
    let H := Subgroup.closure ({g₁ * x, x} : Set G)
    have hxH : x ∈ H := Subgroup.subset_closure (by simp)
    have hgxH : g₁ * x ∈ H := Subgroup.subset_closure (by simp)
    have hg₁H : g₁ ∈ H := by
      have : (g₁ * x) * x⁻¹ = g₁ := mul_inv_cancel_right g₁ x
      exact this ▸ H.mul_mem hgxH (H.inv_mem hxH)
    have hM₀H : M₀ ≤ H := by
      rw [← hg₁_eq, Subgroup.zpowers_le]
      exact hg₁H
    have hex_y : ∃ y : G, y ∉ H := by
      by_contra hno
      push Not at hno
      exact hne_top ((Subgroup.eq_top_iff' H).mpr hno)
    obtain ⟨y, hyH⟩ := hex_y
    have hyM₀ : y ∉ M₀ := fun hy ↦ hyH (hM₀H hy)
    have hord_y : orderOf y = 2 := h_ord2 y hyM₀
    have hy_sq : y * y = 1 := by
      simpa [sq, hord_y] using pow_orderOf_eq_one y
    have hgy_not : g₁ * y ∉ M₀ := by
      intro hmem
      have hg₁_mem : g₁ ∈ M₀ := hg₁_eq ▸ Subgroup.mem_zpowers g₁
      have hy_mem : y ∈ M₀ := by
        have : g₁⁻¹ * (g₁ * y) = y := inv_mul_cancel_left g₁ y
        exact this ▸ M₀.mul_mem (M₀.inv_mem hg₁_mem) hmem
      exact hyM₀ hy_mem
    have hord_gy : orderOf (g₁ * y) = 2 := h_ord2 (g₁ * y) hgy_not
    have hgy_sq : (g₁ * y) * (g₁ * y) = 1 := by
      simpa [sq, hord_gy] using pow_orderOf_eq_one (g₁ * y)
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx_sq
    have hgx_inv : (g₁ * x)⁻¹ = g₁ * x := inv_eq_of_mul_eq_one_right hgx_sq
    have hgx_comm : g₁ * x = x * g₁⁻¹ := by
      rw [← hgx_inv, mul_inv_rev, hx_inv]
    have hgy_comm : y * g₁ = g₁⁻¹ * y := by
      calc y * g₁
          = (g₁⁻¹ * ((g₁ * y) * (g₁ * y))) * y := by
              simp only [mul_assoc, hy_sq, mul_one, inv_mul_cancel_left]
        _ = (g₁⁻¹ * 1) * y := by rw [hgy_sq]
        _ = g₁⁻¹ * y := by rw [mul_one]
    have hcomm : Commute g₁ (x * y) := by
      change g₁ * (x * y) = (x * y) * g₁
      calc g₁ * (x * y)
          = (g₁ * x) * y := (mul_assoc g₁ x y).symm
        _ = (x * g₁⁻¹) * y := by rw [hgx_comm]
        _ = x * (g₁⁻¹ * y) := mul_assoc x g₁⁻¹ y
        _ = x * (y * g₁) := by rw [← hgy_comm]
        _ = (x * y) * g₁ := (mul_assoc x y g₁).symm
    have hxy_not : x * y ∉ M₀ := by
      intro hmem
      have hy_mem : y ∈ H := by
        have : x⁻¹ * (x * y) = y := inv_mul_cancel_left x y
        exact this ▸ H.mul_mem (H.inv_mem hxH) (hM₀H hmem)
      exact hyH hy_mem
    have hgxy_not : g₁ * (x * y) ∉ M₀ := by
      intro hmem
      have hg₁_mem : g₁ ∈ M₀ := hg₁_eq ▸ Subgroup.mem_zpowers g₁
      have hxy_mem : x * y ∈ M₀ := by
        have : g₁⁻¹ * (g₁ * (x * y)) = x * y := inv_mul_cancel_left g₁ (x * y)
        exact this ▸ M₀.mul_mem (M₀.inv_mem hg₁_mem) hmem
      exact hxy_not hxy_mem
    have hxy_sq : (x * y) ^ 2 = 1 :=
      (h_ord2 (x * y) hxy_not) ▸ pow_orderOf_eq_one (x * y)
    have hgxy_sq : (g₁ * (x * y)) ^ 2 = 1 :=
      (h_ord2 (g₁ * (x * y)) hgxy_not) ▸ pow_orderOf_eq_one (g₁ * (x * y))
    have hg₁_sq : g₁ ^ 2 = 1 := by
      rw [hcomm.mul_pow, hxy_sq, mul_one] at hgxy_sq
      exact hgxy_sq
    have hdvd2 : n ∣ 2 := hg₁_ord_n ▸ orderOf_dvd_of_pow_eq_one hg₁_sq
    have hn_le2 : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  obtain ⟨e⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv hgx_sq hx_sq hgx1 hx1 hst_ord hgen
  exact ⟨e.symm⟩

end TheoremThreeThree

/-! ### 5. Proposition 3.4 and the Order-5 Obstruction -/

section PropThreeFourAndFive

/-- Addition form of the prime-order maximal cyclic subgroup bound: for any prime `p` realized as
the order of at least one maximal cyclic subgroup in a finite group `G`,
`λ(G) + k * (p - 2) + 1 ≤ |G|`, where `k` is the number of maximal cyclic subgroups of order `p`.
-/
theorem maxIrredundantCoverSize_add_mul_sub_two_add_one_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime)
    (hex : ∃ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = p) :
    Group.maxIrredundantCoverSize G +
      Nat.card {M : Subgroup G // M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = p} * (p - 2) +
        1 ≤ Nat.card G := by
  let S : Set (Subgroup G) := {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = p}
  have hS_sub : S ⊆ Group.maximalCyclicSubgroups G := fun _ h ↦ h.1
  obtain ⟨M₀, hM₀, hcard₀⟩ := hex
  have hSne : S.Nonempty := ⟨M₀, hM₀, hcard₀⟩
  have hdisj : S.Pairwise fun M₁ M₂ ↦ M₁ ⊓ M₂ = ⊥ := fun M₁ h₁ M₂ h₂ hne ↦
    inf_eq_bot_of_mem_maximalCyclicSubgroups_of_prime hp h₁.1 h₁.2 h₂.1 hne
  have hU := ncard_biUnion_eq_of_pairwise_inf_bot hSne (fun _ h ↦ h.2) hdisj
  have hle := maxIrredundantCoverSize_add_ncard_biUnion_le hS_sub
  rw [hU] at hle
  have hS_card : S.ncard =
      Nat.card {M : Subgroup G // M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = p} :=
    (Nat.card_coe_set_eq S).symm
  have hp2 : p - 1 = (p - 2) + 1 := by
    have := hp.two_le
    omega
  rw [hp2, mul_add, mul_one] at hle
  rw [← hS_card]
  omega

/-- Truncated-subtraction form of the prime-order maximal cyclic subgroup bound: for any prime `p`
realized as the order of a maximal cyclic subgroup in a finite group `G`,
`λ(G) ≤ |G| - k * (p - 2) - 1`, where `k` is the number of maximal cyclic subgroups of order `p`.
-/
theorem maxIrredundantCoverSize_le_sub_mul_sub_two_sub_one {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime)
    (hex : ∃ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = p) :
    Group.maxIrredundantCoverSize G ≤
      Nat.card G -
        Nat.card {M : Subgroup G // M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = p} *
          (p - 2) - 1 := by
  have h := maxIrredundantCoverSize_add_mul_sub_two_add_one_le hp hex
  omega

/-- A finite group `G` cannot simultaneously satisfy
`Group.maxIrredundantCoverSize G = Nat.card G - 5` and `Monoid.maxOrder G = 5`. -/
theorem not_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_five
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 5) : False := by
  have hnc : ¬ IsCyclic G := by
    intro hcyc
    have hlam1 : Group.maxIrredundantCoverSize G = 1 :=
      Group.maxIrredundantCoverSize_eq_one_iff_isCyclic.mpr hcyc
    have hcard5 : Monoid.maxOrder G = (Nat.card G : ℕ∞) :=
      Group.isCyclic_iff_maxOrder_eq_natCard.mp hcyc
    have hnat : Nat.card G = 5 := Nat.cast_inj.mp (hcard5.symm.trans hmax)
    omega
  have h2_lam : 2 ≤ Group.maxIrredundantCoverSize G := by
    have h1 := Group.one_le_maxIrredundantCoverSize (G := G)
    have hne1 : Group.maxIrredundantCoverSize G ≠ 1 :=
      Group.maxIrredundantCoverSize_eq_one_iff_isCyclic.not.mpr hnc
    omega
  have hcov_le : Group.maxIrredundantCoverSize G ≤ Nat.card G :=
    Group.maxIrredundantCoverSize_le_natCard
  have hcard_ge7 : 7 ≤ Nat.card G := by omega
  obtain ⟨M₁, hM₁, hcard₁⟩ := exists_maximalCyclicSubgroup_of_maxOrder_eq hmax
  obtain ⟨g₁, hg₁_eq, hg₁_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₁
  have hg₁_ord5 : orderOf g₁ = 5 := hg₁_ord.trans hcard₁
  have htoNat5 : (Monoid.maxOrder G).toNat = 5 := by rw [hmax]; rfl
  have hle3 : ∀ M ∈ Group.maximalCyclicSubgroups G, M ≠ M₁ → Nat.card M ≤ 3 := by
    intro M hM hne
    have hbot : M₁ ⊓ M = ⊥ :=
      inf_eq_bot_of_mem_maximalCyclicSubgroups_of_prime (by decide : Nat.Prime 5) hM₁ hcard₁ hM
        hne.symm
    let S : Set (Subgroup G) := {M₁, M}
    have hS_sub : S ⊆ Group.maximalCyclicSubgroups G :=
      Set.insert_subset hM₁ (Set.singleton_subset_iff.mpr hM)
    have hU : (⋃ K ∈ S, (K : Set G)).ncard = 4 + Nat.card M := by
      have hUeq : (⋃ K ∈ S, (K : Set G)) = (M₁ : Set G) ∪ (M : Set G) := by
        ext x
        simp [S]
      rw [hUeq]
      have hinter : (M₁ : Set G) ∩ (M : Set G) = {(1 : G)} := by
        ext x
        change x ∈ M₁ ⊓ M ↔ x = 1
        rw [hbot, Subgroup.mem_bot]
      have hsum := Set.ncard_union_add_ncard_inter (M₁ : Set G) (M : Set G) (Set.toFinite _)
        (Set.toFinite _)
      rw [hinter, Set.ncard_singleton, ncard_subgroup, ncard_subgroup, hcard₁] at hsum
      omega
    have hS_card : S.ncard = 2 := Set.ncard_pair hne.symm
    have hle := maxIrredundantCoverSize_add_ncard_biUnion_le hS_sub
    rw [hU, hS_card] at hle
    omega
  have hex_three : ∃ M₂ ∈ Group.maximalCyclicSubgroups G, Nat.card M₂ = 3 := by
    by_contra hno3
    push Not at hno3
    have hnt : Nontrivial G := by
      by_contra hnot
      have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
      exact hnc isCyclic_of_subsingleton
    have hall2 : ∀ M ∈ Group.maximalCyclicSubgroups G \ {M₁}, Nat.card M = 2 := by
      intro M ⟨hM, hMne⟩
      have h2 := two_le_card_of_mem_maximalCyclicSubgroups hM
      have h3 := hle3 M hM hMne
      have hne3 := hno3 M hM
      omega
    have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two
      (Set.singleton_subset_iff.mpr hM₁) ⟨M₁, Set.mem_singleton M₁⟩ hall2
    have hU : (⋃ M ∈ ({M₁} : Set (Subgroup G)), (M : Set G)) = (M₁ : Set G) := by
      ext x
      simp
    rw [hU, Set.ncard_singleton, ncard_subgroup, hcard₁] at hsum
    omega
  obtain ⟨M₂, hM₂, hcard₂⟩ := hex_three
  obtain ⟨g₂, hg₂_eq, hg₂_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₂
  have hg₂_ord3 : orderOf g₂ = 3 := hg₂_ord.trans hcard₂
  have huniq : ∀ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = 5 → M = M₁ := by
    intro M hM hcard
    by_contra hne
    have := hle3 M hM hne
    omega
  have hnorm : M₁.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    let φ : G ≃* G := MulAut.conj g
    have hM_conj : M₁.map φ.toMonoidHom ∈ Group.maximalCyclicSubgroups G :=
      (Group.isMaximalCyclicSubgroup_map_iff φ).mpr hM₁
    have hcard_conj : Nat.card ↥(M₁.map φ.toMonoidHom) = 5 := by
      rw [← hcard₁]
      exact Nat.card_congr (Subgroup.equivMapOfInjective M₁ φ.toMonoidHom φ.injective).symm
    have hMeq : M₁.map φ.toMonoidHom = M₁ := huniq _ hM_conj hcard_conj
    have himg : g * x * g⁻¹ ∈ M₁.map φ.toMonoidHom := ⟨x, hx, rfl⟩
    change g * x * g⁻¹ ∈ M₁
    rwa [← hMeq]
  have hconj_mem : g₂ * g₁ * g₂⁻¹ ∈ M₁ :=
    hnorm.conj_mem g₁ (hg₁_eq ▸ Subgroup.mem_zpowers g₁) g₂
  rw [← hg₁_eq, ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hconj_mem
  obtain ⟨k, hk⟩ := hconj_mem
  let r := k % 5
  have hr_lt : r < 5 := Nat.mod_lt k (by decide)
  have hconj_eq : g₂ * g₁ * g₂⁻¹ = g₁ ^ r := by
    have hg₁_pow5 : g₁ ^ 5 = 1 := by simpa [hg₁_ord5] using pow_orderOf_eq_one g₁
    have hpow : g₁ ^ k = g₁ ^ r := by
      rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hg₁_pow5, one_pow, one_mul]
    exact hk.symm.trans hpow
  have hiter : ∀ m : ℕ, g₂ ^ m * g₁ * (g₂ ^ m)⁻¹ = g₁ ^ (r ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc g₂ ^ (m + 1) * g₁ * (g₂ ^ (m + 1))⁻¹
          = g₂ ^ m * (g₂ * g₁ * g₂⁻¹) * (g₂ ^ m)⁻¹ := by
            rw [pow_succ, mul_inv_rev]
            simp only [mul_assoc]
        _ = g₂ ^ m * g₁ ^ r * (g₂ ^ m)⁻¹ := by rw [hconj_eq]
        _ = (g₂ ^ m * g₁ * (g₂ ^ m)⁻¹) ^ r := by simp [conj_pow]
        _ = (g₁ ^ (r ^ m)) ^ r := by rw [ih]
        _ = g₁ ^ (r ^ (m + 1)) := by rw [← pow_mul, pow_succ]
  have hg₂_pow3 : g₂ ^ 3 = 1 := hg₂_ord3 ▸ pow_orderOf_eq_one g₂
  have hr3_eq : g₁ ^ (r ^ 3) = g₁ ^ 1 := by
    have h3 := hiter 3
    rw [hg₂_pow3, one_mul, inv_one, mul_one] at h3
    rw [pow_one]
    exact h3.symm
  have hr3_mod : r ^ 3 % 5 = 1 := by
    have hmod := pow_eq_pow_iff_modEq.mp hr3_eq
    rw [hg₁_ord5] at hmod
    simpa [Nat.ModEq] using hmod
  have hr_eq1 : r = 1 := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr
    · rw [hr] at hr3_mod; norm_num at hr3_mod
    · exact hr
    · rw [hr] at hr3_mod; norm_num at hr3_mod
    · rw [hr] at hr3_mod; norm_num at hr3_mod
    · rw [hr] at hr3_mod; norm_num at hr3_mod
  have hcomm : Commute g₁ g₂ := by
    rw [hr_eq1, pow_one] at hconj_eq
    change g₁ * g₂ = g₂ * g₁
    have := congrArg (· * g₂) hconj_eq
    simpa [mul_assoc] using this.symm
  have hord_mul : orderOf (g₁ * g₂) = 15 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hg₁_ord5, hg₂_ord3]; decide),
      hg₁_ord5, hg₂_ord3]
  have hle5 := htoNat5 ▸ orderOf_le_toNat_maxOrder (g₁ * g₂)
  omega

end PropThreeFourAndFive

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete evaluation: `DihedralGroup 3` has maximum element order `3`. -/
theorem dihedralThree_maxOrder_eq_three :
    Monoid.maxOrder (DihedralGroup 3) = 3 := by
  refine maxOrder_eq_coe_iff.mpr ⟨⟨DihedralGroup.r 1, ?_⟩, fun g ↦ ?_⟩
  · have h3 : (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 := by
      rw [DihedralGroup.r_pow]
      decide
    have h1 : (DihedralGroup.r (1 : ZMod 3)) ≠ 1 := by
      intro h
      have h' : (1 : ZMod 3) = 0 := DihedralGroup.r.inj h
      exact absurd h' (by decide)
    exact orderOf_eq_prime h3 h1
  · rcases g with i | i
    · have hpow : (DihedralGroup.r i) ^ 3 = 1 := by
        rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero]
        rfl
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
    · rw [DihedralGroup.orderOf_sr]
      decide

/-- Non-vacuity witness: `DihedralGroup 3` realizes `λ = |G| - k - 1` with `k = 1` order-3
subgroup. -/
theorem dihedralThree_witness_card_order_three :
    Nat.card {H : Subgroup (DihedralGroup 3) // Nat.card H = 3} = 1 := by
  have hsum := maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three
    dihedralThree_maxOrder_eq_three
  have hcard : Nat.card (DihedralGroup 3) = 6 := by
    rw [DihedralGroup.nat_card]
  rw [DihedralGroup.maxIrredundantCoverSize_three, hcard] at hsum
  omega

/-- Non-vacuity witness: `DihedralGroup 3` satisfies all joint hypotheses of
`nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq`. -/
theorem dihedralThree_witness_rigidity :
    Nonempty (DihedralGroup 3 ≃*
      DihedralGroup (Nat.card (DihedralGroup 3) -
        Group.maxIrredundantCoverSize (DihedralGroup 3) + 1)) := by
  have hcard : Nat.card (DihedralGroup 3) = 6 := by
    rw [DihedralGroup.nat_card]
  refine nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq
    (DihedralGroup.not_isCyclic (by decide)) ?_ ?_
  · rw [DihedralGroup.maxIrredundantCoverSize_three, hcard]
    decide
  · rw [DihedralGroup.maxIrredundantCoverSize_three, hcard]
    exact dihedralThree_maxOrder_eq_three

end Witnesses

end Papers.arxiv_2103_10598
