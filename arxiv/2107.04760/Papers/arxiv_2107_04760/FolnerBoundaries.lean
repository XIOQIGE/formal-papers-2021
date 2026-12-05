module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.Real

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Moore–Smith Nets and Set Boundaries in Topological Groups

This module formalizes Moore–Smith net convergence, subnets, and extended-real limit inferior and
limit superior over directed preorders and partially ordered sets, together with classical Følner,
van Hove, and strong Følner set boundaries and their comparison inclusions in topological groups,
following Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru, *Leptin densities in
amenable groups* (`arXiv:2107.04760`), proved under standard Lean axioms.

## Main declarations

- **Moore–Smith nets, cluster points, limits, and Hausdorff uniqueness**:
  `netRange`, `IsNetClusterPt`, `isNetClusterPt_iff_mapClusterPt`, `IsNetLimit`,
  `isNetLimit_iff_tendsto`, `IsNetLimit.isNetClusterPt`, `IsNetLimit.eq_of_t2Space`,
  `t2Space_iff_netLimit_unique`.
- **Subnets and cluster-point characterization**:
  `IsStrictlyCofinal`, `isStrictlyCofinal_iff_tendsto`, `IsStrictlyCofinal.comp`,
  `IsNetLimit.comp_isStrictlyCofinal`, `isNetClusterPt_iff_exists_subnet_preorder`,
  `isNetClusterPt_iff_exists_subnet`.
- **Extended-real monotone nets, `netLiminf`, and `netLimsup`**:
  `isNetLimit_sSup_of_monotone_ereal`, `isNetLimit_sInf_of_antitone_ereal`,
  `isNetLimit_sSup_of_monotone_ennreal`, `isNetLimit_sInf_of_antitone_ennreal`,
  `netLiminf`, `netLimsup`, `netLiminf_eq_liminf`, `netLimsup_eq_limsup`,
  `isNetLimit_tailInf_netLiminf`, `isNetLimit_tailSup_netLimsup`, `netLiminf_le_netLimsup`,
  `isNetClusterPt_netLiminf`, `isNetClusterPt_netLimsup`,
  `netLiminf_le_of_isNetClusterPt`, `le_netLimsup_of_isNetClusterPt`,
  `isLeast_isNetClusterPt_netLiminf`, `isGreatest_isNetClusterPt_netLimsup`,
  `IsNetLimit.netLiminf_eq`, `IsNetLimit.netLimsup_eq`,
  `isNetLimit_iff_netLiminf_eq_and_netLimsup_eq`.
- **Følner, van Hove, and strong Følner boundaries and boundary comparison**:
  `folnerSymmBoundary`, `vanHoveBoundary`, `strongFolnerBoundary`, `mem_strongFolnerBoundary_iff`,
  `mul_strongFolnerBoundary_subset`,
  `folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one`,
  `strongFolnerBoundary_subset_vanHoveBoundary`, `vanHoveBoundary_subset_strongFolnerBoundary_sq`,
  `folnerSymmBoundary_subset_strongFolnerBoundary_of_one_mem`,
  `folnerSymmBoundary_subset_strongFolnerBoundary`,
  `strongFolnerBoundary_subset_mul_folnerSymmBoundary_of_one_mem`,
  `strongFolnerBoundary_subset_mul_folnerSymmBoundary`,
  `strongFolnerBoundary_mul_subset_folnerSymmBoundary_sq`,
  `folnerSymmBoundary_subset_vanHoveBoundary_of_one_mem`, `boundary_comparison`.

## Source correspondence

- `main.tex`:
  - Appendix A (`\label{sec:nets}`, lines 1327–1379):
    - Subsections A.1–A.2 (lines 1331–1349): `netRange`, `IsNetClusterPt`, `IsNetLimit`,
      `IsNetLimit.isNetClusterPt`, `IsNetLimit.eq_of_t2Space`, `t2Space_iff_netLimit_unique`.
    - Subsection A.3 & Proposition A.1 (`\label{prop:charcp}`, lines 1350–1356):
      `IsStrictlyCofinal`, `IsStrictlyCofinal.comp`, `IsNetLimit.comp_isStrictlyCofinal`,
      `isNetClusterPt_iff_exists_subnet_preorder`, `isNetClusterPt_iff_exists_subnet`.
    - Subsection A.4, Lemma A.2, & Eq. (A.1) (`\label{eq:limsup}`, lines 1358–1379):
      `isNetLimit_sSup_of_monotone_ereal`, `isNetLimit_sInf_of_antitone_ereal`,
      `isNetLimit_sSup_of_monotone_ennreal`, `isNetLimit_sInf_of_antitone_ennreal`,
      `netLiminf`, `netLimsup`, `netLiminf_eq_liminf`, `netLimsup_eq_limsup`,
      `isNetLimit_tailInf_netLiminf`, `isNetLimit_tailSup_netLimsup`, `netLiminf_le_netLimsup`,
      `isNetClusterPt_netLiminf`, `isNetClusterPt_netLimsup`,
      `netLiminf_le_of_isNetClusterPt`, `le_netLimsup_of_isNetClusterPt`.
  - Subsection 5.1 (lines 700–763, plus lines 787 and 818):
    - Boundary definitions & basic identities (lines 702–731, 787, 818): `folnerSymmBoundary`,
      `folnerSymmBoundary_eq_union`, `folnerSymmBoundary_of_one_mem`,
      `disjoint_self_folnerSymmBoundary_of_one_mem`, `union_folnerSymmBoundary_of_one_mem`,
      `mul_subset_union_folnerSymmBoundary`, `folnerSymmBoundary_mul_right`,
      `vanHoveBoundary`, `vanHoveBoundary_mono_left`, `vanHoveBoundary_mul_right`,
      `strongFolnerBoundary`, `mem_strongFolnerBoundary_iff`, `strongFolnerBoundary_mono_left`,
      `mul_strongFolnerBoundary_subset`, `strongFolnerBoundary_mul_right`,
      `folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one`.
    - Lemma 5.2 (`\label{lem:vHsF}`, lines 732–762):
      `strongFolnerBoundary_subset_vanHoveBoundary`,
      `vanHoveBoundary_subset_strongFolnerBoundary_sq`,
      `folnerSymmBoundary_subset_strongFolnerBoundary_of_one_mem`,
      `folnerSymmBoundary_subset_strongFolnerBoundary`,
      `strongFolnerBoundary_subset_mul_folnerSymmBoundary_of_one_mem`,
      `strongFolnerBoundary_subset_mul_folnerSymmBoundary`,
      `strongFolnerBoundary_mul_subset_folnerSymmBoundary_sq`,
      `folnerSymmBoundary_subset_vanHoveBoundary_of_one_mem`,
      `boundary_comparison`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter Set
open scoped ENNReal Pointwise symmDiff Topology

universe u v

/-! ### 1. Moore–Smith nets, cluster points, limits, and Hausdorff uniqueness -/

section NetRange

/-- The range `{x i | i : ι}` of a family `x : ι → X`. -/
def netRange {ι X : Type*} (x : ι → X) : Set X :=
  Set.range x

/-- Definitional equation for `netRange`. -/
theorem netRange_def {ι X : Type*} (x : ι → X) :
    netRange x = Set.range x := by rfl

@[simp, grind =]
theorem mem_netRange_iff {ι X : Type*} {x : ι → X} {a : X} :
    a ∈ netRange x ↔ ∃ i : ι, x i = a := Iff.rfl

end NetRange

section NetDefs

variable {ι X : Type*} [Preorder ι] [TopologicalSpace X]

/-- A point `a : X` is a **cluster point** of a net `x : ι → X` indexed by a preorder `ι` if for
every neighborhood `U ∈ 𝓝 a` and every `i₀ : ι` there exists `i ≥ i₀` with `x i ∈ U`. -/
def IsNetClusterPt (x : ι → X) (a : X) : Prop :=
  ∀ U ∈ 𝓝 a, ∀ i₀ : ι, ∃ i : ι, i₀ ≤ i ∧ x i ∈ U

/-- Definitional characterization of `IsNetClusterPt`. -/
theorem isNetClusterPt_def (x : ι → X) (a : X) :
    IsNetClusterPt x a ↔ ∀ U ∈ 𝓝 a, ∀ i₀ : ι, ∃ i : ι, i₀ ≤ i ∧ x i ∈ U := Iff.rfl

/-- A net `x : ι → X` indexed by a preorder `ι` **converges** to `a : X` if for every neighborhood
`U ∈ 𝓝 a` there exists `i₀ : ι` such that `x i ∈ U` for all `i ≥ i₀`. -/
def IsNetLimit (x : ι → X) (a : X) : Prop :=
  ∀ U ∈ 𝓝 a, ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → x i ∈ U

/-- Definitional characterization of `IsNetLimit`. -/
theorem isNetLimit_def (x : ι → X) (a : X) :
    IsNetLimit x a ↔ ∀ U ∈ 𝓝 a, ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → x i ∈ U := Iff.rfl

end NetDefs

section DirectedNets

variable {ι X : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [TopologicalSpace X]

/-- Every limit point of a net over a directed preorder is a cluster point of the net. -/
theorem IsNetLimit.isNetClusterPt {x : ι → X} {a : X} (hx : IsNetLimit x a) :
    IsNetClusterPt x a := by
  intro U hU i₀
  obtain ⟨i₁, hi₁⟩ := hx U hU
  obtain ⟨i, hi₀, hi₁'⟩ := exists_ge_ge i₀ i₁
  exact ⟨i, hi₀, hi₁ i hi₁'⟩

end DirectedNets

section NonemptyDirectedNets

variable {ι X : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [TopologicalSpace X]

/-- Over a nonempty directed preorder `ι`, `IsNetClusterPt x a` coincides with
`MapClusterPt a atTop x`. -/
@[simp, grind =]
theorem isNetClusterPt_iff_mapClusterPt {x : ι → X} {a : X} :
    IsNetClusterPt x a ↔ MapClusterPt a atTop x := by
  rw [isNetClusterPt_def, MapClusterPt, (𝓝 a).basis_sets.clusterPt_iff (atTop_basis.map x)]
  constructor
  · rintro h U hU i₀ -
    obtain ⟨i, hi, hxi⟩ := h U hU i₀
    exact ⟨x i, hxi, i, hi, rfl⟩
  · intro h U hU i₀
    obtain ⟨_, hU', i, hi, rfl⟩ := h hU trivial
    exact ⟨i, hi, hU'⟩

/-- Over a nonempty directed preorder `ι`, `IsNetLimit x a` coincides with
`Tendsto x atTop (𝓝 a)`. -/
@[simp, grind =]
theorem isNetLimit_iff_tendsto {x : ι → X} {a : X} :
    IsNetLimit x a ↔ Tendsto x atTop (𝓝 a) := by
  rw [isNetLimit_def, ((𝓝 a).basis_sets.tendsto_right_iff)]
  simp only [id_eq, eventually_atTop]

/-- In a Hausdorff (`T2Space`) topological space, net limits over a nonempty directed preorder are
unique. -/
theorem IsNetLimit.eq_of_t2Space [T2Space X] {x : ι → X} {a b : X}
    (ha : IsNetLimit x a) (hb : IsNetLimit x b) : a = b := by
  rw [isNetLimit_iff_tendsto] at ha hb
  exact tendsto_nhds_unique ha hb

end NonemptyDirectedNets

section HausdorffCharacterization

/-- Kelley's Hausdorff characterization: a topological space `X : Type u` is `T2Space` if and only
if every net indexed by a nonempty directed partially ordered set `ι : Type u` has at most one
limit point. -/
theorem t2Space_iff_netLimit_unique {X : Type u} [TopologicalSpace X] :
    T2Space X ↔
      ∀ (ι : Type u) [PartialOrder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
        (x : ι → X) (a b : X), IsNetLimit x a → IsNetLimit x b → a = b := by
  constructor
  · intro _ ι _ _ _ x a b ha hb
    exact ha.eq_of_t2Space hb
  · intro huniq
    rw [t2Space_iff]
    intro a b hab
    by_contra! hnd
    have hne : ∀ U V : Set X, IsOpen U → IsOpen V → a ∈ U → b ∈ V → (U ∩ V).Nonempty := by
      intro U V hU hV haU hbV
      exact Set.not_disjoint_iff_nonempty_inter.mp (hnd U V hU hV haU hbV)
    let J : Type u :=
      {p : (Set X)ᵒᵈ × (Set X)ᵒᵈ //
        IsOpen (OrderDual.ofDual p.1) ∧ a ∈ OrderDual.ofDual p.1 ∧
          IsOpen (OrderDual.ofDual p.2) ∧ b ∈ OrderDual.ofDual p.2}
    have hJ_ne : Nonempty J :=
      ⟨⟨(OrderDual.toDual univ, OrderDual.toDual univ),
        isOpen_univ, mem_univ a, isOpen_univ, mem_univ b⟩⟩
    have hJ_dir : IsDirected J (· ≤ ·) := by
      refine ⟨fun p q ↦ ?_⟩
      refine ⟨⟨(OrderDual.toDual (OrderDual.ofDual p.1.1 ∩ OrderDual.ofDual q.1.1),
          OrderDual.toDual (OrderDual.ofDual p.1.2 ∩ OrderDual.ofDual q.1.2)),
        p.2.1.inter q.2.1, ⟨p.2.2.1, q.2.2.1⟩,
        p.2.2.2.1.inter q.2.2.2.1, ⟨p.2.2.2.2, q.2.2.2.2⟩⟩, ?_, ?_⟩
      · exact ⟨inter_subset_left, inter_subset_left⟩
      · exact ⟨inter_subset_right, inter_subset_right⟩
    let x : J → X := fun p ↦ (hne _ _ p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2).some
    have hx_mem : ∀ p : J, x p ∈ OrderDual.ofDual p.1.1 ∩ OrderDual.ofDual p.1.2 :=
      fun p ↦ (hne _ _ p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2).some_mem
    have hxa : IsNetLimit x a := by
      intro U hU
      obtain ⟨U₀, hU₀_sub, hU₀_open, haU₀⟩ := mem_nhds_iff.mp hU
      refine ⟨⟨(OrderDual.toDual U₀, OrderDual.toDual univ),
        hU₀_open, haU₀, isOpen_univ, mem_univ b⟩, fun p hp ↦ ?_⟩
      exact hU₀_sub (hp.1 (hx_mem p).1)
    have hxb : IsNetLimit x b := by
      intro V hV
      obtain ⟨V₀, hV₀_sub, hV₀_open, hbV₀⟩ := mem_nhds_iff.mp hV
      refine ⟨⟨(OrderDual.toDual univ, OrderDual.toDual V₀),
        isOpen_univ, mem_univ a, hV₀_open, hbV₀⟩, fun p hp ↦ ?_⟩
      exact hV₀_sub (hp.2 (hx_mem p).2)
    exact hab (huniq J x a b hxa hxb)

end HausdorffCharacterization

/-! ### 2. Subnets and characterization of cluster points -/

section Subnets

/-- A map `φ : J → ι` between preorders is **strictly cofinal** if for every `i₀ : ι` there exists
`j₀ : J` such that `j₀ ≤ j` implies `i₀ ≤ φ j`. -/
def IsStrictlyCofinal {J ι : Type*} [Preorder J] [Preorder ι] (φ : J → ι) : Prop :=
  ∀ i₀ : ι, ∃ j₀ : J, ∀ j : J, j₀ ≤ j → i₀ ≤ φ j

/-- Definitional characterization of `IsStrictlyCofinal`. -/
theorem isStrictlyCofinal_def {J ι : Type*} [Preorder J] [Preorder ι] (φ : J → ι) :
    IsStrictlyCofinal φ ↔ ∀ i₀ : ι, ∃ j₀ : J, ∀ j : J, j₀ ≤ j → i₀ ≤ φ j := Iff.rfl

/-- When the domain `J` is a nonempty directed preorder, `IsStrictlyCofinal φ` coincides with
`Tendsto φ atTop atTop`. -/
@[simp, grind =]
theorem isStrictlyCofinal_iff_tendsto {J ι : Type*} [Preorder J] [IsDirected J (· ≤ ·)]
    [Nonempty J] [Preorder ι] {φ : J → ι} :
    IsStrictlyCofinal φ ↔ Tendsto φ atTop atTop := by
  rw [isStrictlyCofinal_def, Filter.tendsto_atTop]
  simp only [eventually_atTop]

/-- The composition of two strictly cofinal maps between preorders is strictly cofinal. -/
theorem IsStrictlyCofinal.comp {K J ι : Type*} [Preorder K] [Preorder J] [Preorder ι]
    {φ : J → ι} {ψ : K → J} (hφ : IsStrictlyCofinal φ) (hψ : IsStrictlyCofinal ψ) :
    IsStrictlyCofinal (φ ∘ ψ) := by
  intro i₀
  obtain ⟨j₀, hj₀⟩ := hφ i₀
  obtain ⟨k₀, hk₀⟩ := hψ j₀
  exact ⟨k₀, fun k hk ↦ hj₀ (ψ k) (hk₀ k hk)⟩

/-- Every subnet `x ∘ φ` (along a strictly cofinal map `φ`) of a convergent net `x` converges to
the same limit. -/
theorem IsNetLimit.comp_isStrictlyCofinal {J ι X : Type*} [Preorder J] [Preorder ι]
    [TopologicalSpace X] {x : ι → X} {a : X} {φ : J → ι}
    (hx : IsNetLimit x a) (hφ : IsStrictlyCofinal φ) :
    IsNetLimit (x ∘ φ) a := by
  intro U hU
  obtain ⟨i₀, hi₀⟩ := hx U hU
  obtain ⟨j₀, hj₀⟩ := hφ i₀
  exact ⟨j₀, fun j hj ↦ hi₀ (φ j) (hj₀ j hj)⟩

/-- Cluster-point characterization over directed preorders: `a : X` is a cluster point of
`x : ι → X` if and only if `x` admits a subnet indexed by a nonempty directed preorder converging
to `a`. -/
theorem isNetClusterPt_iff_exists_subnet_preorder {X : Type u} {ι : Type v}
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [TopologicalSpace X]
    {x : ι → X} {a : X} :
    IsNetClusterPt x a ↔
      ∃ (J : Type (max u v)) (_ : Preorder J) (_ : IsDirected J (· ≤ ·))
        (_ : Nonempty J) (φ : J → ι), IsStrictlyCofinal φ ∧ IsNetLimit (x ∘ φ) a := by
  constructor
  · intro hx
    let J : Type (max u v) :=
      {p : ι × (Set X)ᵒᵈ // OrderDual.ofDual p.2 ∈ 𝓝 a ∧ x p.1 ∈ OrderDual.ofDual p.2}
    have hJ_ne : Nonempty J := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨⟨(i₀, OrderDual.toDual univ), Filter.univ_mem, mem_univ _⟩⟩
    have hJ_dir : IsDirected J (· ≤ ·) := by
      refine ⟨fun p q ↦ ?_⟩
      obtain ⟨i₀, hp_le, hq_le⟩ := exists_ge_ge p.1.1 q.1.1
      have hW : OrderDual.ofDual p.1.2 ∩ OrderDual.ofDual q.1.2 ∈ 𝓝 a :=
        Filter.inter_mem p.2.1 q.2.1
      obtain ⟨i, hi₀, hxi⟩ := hx _ hW i₀
      exact ⟨⟨(i, OrderDual.toDual (OrderDual.ofDual p.1.2 ∩ OrderDual.ofDual q.1.2)), hW, hxi⟩,
        ⟨hp_le.trans hi₀, inter_subset_left⟩,
        ⟨hq_le.trans hi₀, inter_subset_right⟩⟩
    refine ⟨J, inferInstance, hJ_dir, hJ_ne, fun p ↦ p.1.1, ?_, ?_⟩
    · intro i₀
      obtain ⟨i₁, hi₁, _⟩ := hx univ Filter.univ_mem i₀
      exact ⟨⟨(i₁, OrderDual.toDual univ), Filter.univ_mem, mem_univ _⟩,
        fun j hj ↦ hi₁.trans hj.1⟩
    · intro U hU
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      obtain ⟨i₁, _, hxi₁⟩ := hx U hU i₀
      exact ⟨⟨(i₁, OrderDual.toDual U), hU, hxi₁⟩, fun j hj ↦ hj.2 j.2.2⟩
  · rintro ⟨J, instPre, instDir, _, φ, hφ, hlim⟩ U hU i₀
    obtain ⟨j₁, hj₁⟩ := hφ i₀
    obtain ⟨j₂, hj₂⟩ := hlim U hU
    obtain ⟨j, hj₁', hj₂'⟩ := @exists_ge_ge J instPre.toLE instDir j₁ j₂
    exact ⟨φ j, hj₁ j hj₁', hj₂ j hj₂'⟩

/-- Kelley's subnet characterization of cluster points: for `X : Type u` and a nonempty directed
partially ordered set `ι : Type v`, `a : X` is a cluster point of `x : ι → X` if and only if `x`
admits a subnet indexed by a nonempty directed partially ordered set `J : Type (max u v)`
converging to `a`. -/
theorem isNetClusterPt_iff_exists_subnet {X : Type u} {ι : Type v}
    [PartialOrder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [TopologicalSpace X]
    {x : ι → X} {a : X} :
    IsNetClusterPt x a ↔
      ∃ (J : Type (max u v)) (_ : PartialOrder J) (_ : IsDirected J (· ≤ ·))
        (_ : Nonempty J) (φ : J → ι), IsStrictlyCofinal φ ∧ IsNetLimit (x ∘ φ) a := by
  constructor
  · intro hx
    let J : Type (max u v) :=
      {p : ι × (Set X)ᵒᵈ // OrderDual.ofDual p.2 ∈ 𝓝 a ∧ x p.1 ∈ OrderDual.ofDual p.2}
    have hJ_ne : Nonempty J := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨⟨(i₀, OrderDual.toDual univ), Filter.univ_mem, mem_univ _⟩⟩
    have hJ_dir : IsDirected J (· ≤ ·) := by
      refine ⟨fun p q ↦ ?_⟩
      obtain ⟨i₀, hp_le, hq_le⟩ := exists_ge_ge p.1.1 q.1.1
      have hW : OrderDual.ofDual p.1.2 ∩ OrderDual.ofDual q.1.2 ∈ 𝓝 a :=
        Filter.inter_mem p.2.1 q.2.1
      obtain ⟨i, hi₀, hxi⟩ := hx _ hW i₀
      exact ⟨⟨(i, OrderDual.toDual (OrderDual.ofDual p.1.2 ∩ OrderDual.ofDual q.1.2)), hW, hxi⟩,
        ⟨hp_le.trans hi₀, inter_subset_left⟩,
        ⟨hq_le.trans hi₀, inter_subset_right⟩⟩
    refine ⟨J, inferInstance, hJ_dir, hJ_ne, fun p ↦ p.1.1, ?_, ?_⟩
    · intro i₀
      obtain ⟨i₁, hi₁, _⟩ := hx univ Filter.univ_mem i₀
      exact ⟨⟨(i₁, OrderDual.toDual univ), Filter.univ_mem, mem_univ _⟩,
        fun j hj ↦ hi₁.trans hj.1⟩
    · intro U hU
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      obtain ⟨i₁, _, hxi₁⟩ := hx U hU i₀
      exact ⟨⟨(i₁, OrderDual.toDual U), hU, hxi₁⟩, fun j hj ↦ hj.2 j.2.2⟩
  · rintro ⟨J, instPO, instDir, instNe, φ, hφ, hlim⟩
    exact isNetClusterPt_iff_exists_subnet_preorder.mpr
      ⟨J, instPO.toPreorder, instDir, instNe, φ, hφ, hlim⟩

end Subnets

/-! ### 3. Monotone nets in `EReal` and `ℝ≥0∞`, `netLiminf`, and `netLimsup` -/

section MonotoneNets

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- Every monotone net `x : ι → EReal` on a nonempty directed preorder converges to the supremum
`sSup (Set.range x)`. -/
theorem isNetLimit_sSup_of_monotone_ereal {x : ι → EReal} (hx : Monotone x) :
    IsNetLimit x (sSup (Set.range x)) := by
  rw [isNetLimit_iff_tendsto, sSup_range]
  exact tendsto_atTop_iSup hx

/-- Every antitone net `x : ι → EReal` on a nonempty directed preorder converges to the infimum
`sInf (Set.range x)`. -/
theorem isNetLimit_sInf_of_antitone_ereal {x : ι → EReal} (hx : Antitone x) :
    IsNetLimit x (sInf (Set.range x)) := by
  rw [isNetLimit_iff_tendsto, sInf_range]
  exact tendsto_atTop_iInf hx

/-- Every monotone net `x : ι → ℝ≥0∞` on a nonempty directed preorder converges to the supremum
`sSup (Set.range x)`. -/
theorem isNetLimit_sSup_of_monotone_ennreal {x : ι → ℝ≥0∞} (hx : Monotone x) :
    IsNetLimit x (sSup (Set.range x)) := by
  rw [isNetLimit_iff_tendsto, sSup_range]
  exact tendsto_atTop_iSup hx

/-- Every antitone net `x : ι → ℝ≥0∞` on a nonempty directed preorder converges to the infimum
`sInf (Set.range x)`. -/
theorem isNetLimit_sInf_of_antitone_ennreal {x : ι → ℝ≥0∞} (hx : Antitone x) :
    IsNetLimit x (sInf (Set.range x)) := by
  rw [isNetLimit_iff_tendsto, sInf_range]
  exact tendsto_atTop_iInf hx

end MonotoneNets

section NetLiminfLimsupDefs

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- The **limit inferior** $\sup_{i \in \iota} \inf_{j \ge i} x_j$ of a net `x : ι → α` valued in a
complete lattice. -/
def netLiminf (x : ι → α) : α :=
  ⨆ i : ι, ⨅ j : {j : ι // i ≤ j}, x j.1

/-- Definitional equation for `netLiminf`. -/
theorem netLiminf_def (x : ι → α) :
    netLiminf x = ⨆ i : ι, ⨅ j : {j : ι // i ≤ j}, x j.1 := by rfl

/-- The **limit superior** $\inf_{i \in \iota} \sup_{j \ge i} x_j$ of a net `x : ι → α` valued in a
complete lattice. -/
def netLimsup (x : ι → α) : α :=
  ⨅ i : ι, ⨆ j : {j : ι // i ≤ j}, x j.1

/-- Definitional equation for `netLimsup`. -/
theorem netLimsup_def (x : ι → α) :
    netLimsup x = ⨅ i : ι, ⨆ j : {j : ι // i ≤ j}, x j.1 := by rfl

/-- Over a directed preorder `ι`, the net limit inferior is bounded above by the net limit superior
in any complete lattice. -/
theorem netLiminf_le_netLimsup [IsDirected ι (· ≤ ·)] (x : ι → α) :
    netLiminf x ≤ netLimsup x := by
  refine iSup_le fun i₁ ↦ le_iInf fun i₂ ↦ ?_
  obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge i₁ i₂
  exact (iInf_le (fun j : {j : ι // i₁ ≤ j} ↦ x j.1) ⟨k, hk₁⟩).trans
    (le_iSup (fun j : {j : ι // i₂ ≤ j} ↦ x j.1) ⟨k, hk₂⟩)

end NetLiminfLimsupDefs

section NetLiminfLimsupCompleteLattice

variable {ι α : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [CompleteLattice α]

/-- Over a nonempty directed preorder `ι`, `netLiminf x` agrees with `Filter.liminf x atTop`. -/
theorem netLiminf_eq_liminf (x : ι → α) :
    netLiminf x = Filter.liminf x atTop := by
  rw [netLiminf_def, atTop_basis.liminf_eq_iSup_iInf]
  simp only [iSup_true, mem_Ici, iInf_subtype']

/-- Over a nonempty directed preorder `ι`, `netLimsup x` agrees with `Filter.limsup x atTop`. -/
theorem netLimsup_eq_limsup (x : ι → α) :
    netLimsup x = Filter.limsup x atTop := by
  rw [netLimsup_def, atTop_basis.limsup_eq_iInf_iSup]
  simp only [iInf_true, mem_Ici, iSup_subtype']

end NetLiminfLimsupCompleteLattice

section NetLiminfLimsupOrderTopology

variable {ι α : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  [CompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- The increasing tail-infimum net `i ↦ ⨅ j : {j // i ≤ j}, x j.1` converges to `netLiminf x`. -/
theorem isNetLimit_tailInf_netLiminf (x : ι → α) :
    IsNetLimit (fun i : ι ↦ ⨅ j : {j : ι // i ≤ j}, x j.1) (netLiminf x) := by
  rw [isNetLimit_iff_tendsto, netLiminf_def]
  refine tendsto_atTop_iSup fun i₁ i₂ hle ↦ le_iInf fun j ↦ ?_
  exact iInf_le (fun k : {k : ι // i₁ ≤ k} ↦ x k.1) ⟨j.1, hle.trans j.2⟩

/-- The decreasing tail-supremum net `i ↦ ⨆ j : {j // i ≤ j}, x j.1` converges to `netLimsup x`. -/
theorem isNetLimit_tailSup_netLimsup (x : ι → α) :
    IsNetLimit (fun i : ι ↦ ⨆ j : {j : ι // i ≤ j}, x j.1) (netLimsup x) := by
  rw [isNetLimit_iff_tendsto, netLimsup_def]
  refine tendsto_atTop_iInf fun i₁ i₂ hle ↦ iSup_le fun j ↦ ?_
  exact le_iSup (fun k : {k : ι // i₁ ≤ k} ↦ x k.1) ⟨j.1, hle.trans j.2⟩

/-- In a complete linear order with the order topology (such as `EReal` or `ℝ≥0∞`), `netLiminf x`
is a cluster point of the net `x`. -/
theorem isNetClusterPt_netLiminf (x : ι → α) :
    IsNetClusterPt x (netLiminf x) := by
  rw [isNetClusterPt_iff_mapClusterPt, netLiminf_eq_liminf]
  exact ClusterPt.limsInf

/-- In a complete linear order with the order topology (such as `EReal` or `ℝ≥0∞`), `netLimsup x`
is a cluster point of the net `x`. -/
theorem isNetClusterPt_netLimsup (x : ι → α) :
    IsNetClusterPt x (netLimsup x) := by
  rw [isNetClusterPt_iff_mapClusterPt, netLimsup_eq_limsup]
  exact ClusterPt.limsSup

/-- Every cluster point `a` of `x` satisfies `netLiminf x ≤ a`. -/
theorem netLiminf_le_of_isNetClusterPt {x : ι → α} {a : α} (ha : IsNetClusterPt x a) :
    netLiminf x ≤ a := by
  rw [isNetClusterPt_iff_mapClusterPt] at ha
  rw [netLiminf_eq_liminf]
  exact ha.limsInf_le

/-- Every cluster point `a` of `x` satisfies `a ≤ netLimsup x`. -/
theorem le_netLimsup_of_isNetClusterPt {x : ι → α} {a : α} (ha : IsNetClusterPt x a) :
    a ≤ netLimsup x := by
  rw [isNetClusterPt_iff_mapClusterPt] at ha
  rw [netLimsup_eq_limsup]
  exact ha.le_limsSup

/-- `netLiminf x` is the least cluster point of the net `x`. -/
theorem isLeast_isNetClusterPt_netLiminf (x : ι → α) :
    IsLeast {a : α | IsNetClusterPt x a} (netLiminf x) :=
  ⟨isNetClusterPt_netLiminf x, fun _ ha ↦ netLiminf_le_of_isNetClusterPt ha⟩

/-- `netLimsup x` is the greatest cluster point of the net `x`. -/
theorem isGreatest_isNetClusterPt_netLimsup (x : ι → α) :
    IsGreatest {a : α | IsNetClusterPt x a} (netLimsup x) :=
  ⟨isNetClusterPt_netLimsup x, fun _ ha ↦ le_netLimsup_of_isNetClusterPt ha⟩

/-- If `x` converges to `a`, then `netLiminf x = a`. -/
theorem IsNetLimit.netLiminf_eq {x : ι → α} {a : α} (hx : IsNetLimit x a) :
    netLiminf x = a := by
  rw [isNetLimit_iff_tendsto] at hx
  rw [netLiminf_eq_liminf]
  exact hx.liminf_eq

/-- If `x` converges to `a`, then `netLimsup x = a`. -/
theorem IsNetLimit.netLimsup_eq {x : ι → α} {a : α} (hx : IsNetLimit x a) :
    netLimsup x = a := by
  rw [isNetLimit_iff_tendsto] at hx
  rw [netLimsup_eq_limsup]
  exact hx.limsup_eq

/-- A net `x` valued in a complete linear order with the order topology converges to `a` if and
only if `netLiminf x = a` and `netLimsup x = a`. -/
theorem isNetLimit_iff_netLiminf_eq_and_netLimsup_eq {x : ι → α} {a : α} :
    IsNetLimit x a ↔ netLiminf x = a ∧ netLimsup x = a := by
  refine ⟨fun hx ↦ ⟨hx.netLiminf_eq, hx.netLimsup_eq⟩, fun ⟨hinf, hsup⟩ ↦ ?_⟩
  rw [isNetLimit_iff_tendsto]
  rw [netLiminf_eq_liminf] at hinf
  rw [netLimsup_eq_limsup] at hsup
  exact le_nhds_of_limsSup_eq_limsInf isBounded_le_of_top isBounded_ge_of_bot hsup hinf

end NetLiminfLimsupOrderTopology

/-! ### 4. Følner, van Hove, and strong Følner boundaries -/

section FolnerSymmBoundaryMul

variable {G : Type*} [Mul G]

/-- The classical **Følner boundary** $\delta^K A := (K \cdot A) \triangle A$ of `A ⊆ G` with
respect to `K ⊆ G`. -/
def folnerSymmBoundary (K A : Set G) : Set G :=
  symmDiff (K * A) A

/-- Definitional equation for `folnerSymmBoundary`. -/
theorem folnerSymmBoundary_def (K A : Set G) :
    folnerSymmBoundary K A = symmDiff (K * A) A := by rfl

/-- Set-theoretic expansion $\delta^K A = ((K \cdot A) \cap A^c) \cup ((K \cdot A)^c \cap A)$. -/
theorem folnerSymmBoundary_eq_union (K A : Set G) :
    folnerSymmBoundary K A = ((K * A) ∩ Aᶜ) ∪ ((K * A)ᶜ ∩ A) := by
  ext x
  simp only [folnerSymmBoundary_def, mem_symmDiff, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

/-- Every left Minkowski product `K * A` is contained in `A ∪ folnerSymmBoundary K A`. -/
theorem mul_subset_union_folnerSymmBoundary (K A : Set G) :
    K * A ⊆ A ∪ folnerSymmBoundary K A := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  · exact Or.inr (Or.inl ⟨hx, hxA⟩)

end FolnerSymmBoundaryMul

section FolnerSymmBoundaryMulOne

variable {G : Type*} [MulOneClass G]

/-- When `(1 : G) ∈ K`, we have `A ⊆ K * A` and therefore $\delta^K A = (K \cdot A) \setminus A$. -/
theorem folnerSymmBoundary_of_one_mem {K : Set G} (h1 : (1 : G) ∈ K) (A : Set G) :
    folnerSymmBoundary K A = (K * A) \ A := by
  have hsub : A ⊆ K * A := fun a ha ↦ ⟨1, h1, a, ha, one_mul a⟩
  exact symmDiff_of_ge hsub

/-- When `(1 : G) ∈ K`, the set `A` is disjoint from `folnerSymmBoundary K A`. -/
theorem disjoint_self_folnerSymmBoundary_of_one_mem {K : Set G} (h1 : (1 : G) ∈ K) (A : Set G) :
    Disjoint A (folnerSymmBoundary K A) := by
  rw [folnerSymmBoundary_of_one_mem h1]
  exact disjoint_sdiff_self_right

/-- When `(1 : G) ∈ K`, we have the decomposition $A \cup \delta^K A = K \cdot A$. -/
theorem union_folnerSymmBoundary_of_one_mem {K : Set G} (h1 : (1 : G) ∈ K) (A : Set G) :
    A ∪ folnerSymmBoundary K A = K * A := by
  have hsub : A ⊆ K * A := fun a ha ↦ ⟨1, h1, a, ha, one_mul a⟩
  rw [folnerSymmBoundary_of_one_mem h1, Set.union_sdiff_cancel hsub]

end FolnerSymmBoundaryMulOne

section RightMulHelper

private lemma mul_singleton_eq_image {G : Type*} [Group G] (B : Set G) (s : G) :
    B * ({s} : Set G) = (· * s) '' B := by
  ext x
  simp only [Set.mem_mul, mem_singleton_iff, exists_eq_left, mem_image]

private lemma mem_mul_singleton_iff {G : Type*} [Group G] {B : Set G} {s x : G} :
    x ∈ B * ({s} : Set G) ↔ x * s⁻¹ ∈ B := by
  rw [mul_singleton_eq_image, mem_image]
  exact ⟨fun ⟨b, hb, hbx⟩ ↦ by subst hbx; simpa using hb,
    fun hx ↦ ⟨x * s⁻¹, hx, inv_mul_cancel_right x s⟩⟩

/-- Right-equivariance of the classical Følner boundary:
$\delta^K(A \cdot \{s\}) = (\delta^K A) \cdot \{s\}$. -/
theorem folnerSymmBoundary_mul_right {G : Type*} [Group G] (K A : Set G) (s : G) :
    folnerSymmBoundary K (A * {s}) = folnerSymmBoundary K A * {s} := by
  ext x
  simp only [folnerSymmBoundary_def, ← mul_assoc, mem_symmDiff, mem_mul_singleton_iff]

end RightMulHelper

section VanHoveBoundary

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The **van Hove boundary**
$\partial^K A := ((K \cdot A) \cap \overline{A^c}) \cup ((K^{-1} \cdot \overline{A^c}) \cap A)$
of `A ⊆ G` with respect to `K ⊆ G`. -/
def vanHoveBoundary (K A : Set G) : Set G :=
  ((K * A) ∩ closure Aᶜ) ∪ ((K⁻¹ * closure Aᶜ) ∩ A)

/-- Definitional equation for `vanHoveBoundary`. -/
theorem vanHoveBoundary_def (K A : Set G) :
    vanHoveBoundary K A = ((K * A) ∩ closure Aᶜ) ∪ ((K⁻¹ * closure Aᶜ) ∩ A) := by rfl

/-- Monotonicity of the van Hove boundary in the thickening set `K`. -/
theorem vanHoveBoundary_mono_left {K₁ K₂ : Set G} (h : K₁ ⊆ K₂) (A : Set G) :
    vanHoveBoundary K₁ A ⊆ vanHoveBoundary K₂ A :=
  union_subset_union
    (inter_subset_inter_left _ (mul_subset_mul_right h))
    (inter_subset_inter_left _ (mul_subset_mul_right (inv_subset_inv.mpr h)))

/-- Right-equivariance of the van Hove boundary in a topological group:
$\partial^K(A \cdot \{s\}) = (\partial^K A) \cdot \{s\}$. -/
theorem vanHoveBoundary_mul_right [IsTopologicalGroup G] (K A : Set G) (s : G) :
    vanHoveBoundary K (A * {s}) = vanHoveBoundary K A * {s} := by
  have hcompl : (A * ({s} : Set G))ᶜ = Aᶜ * {s} := by
    ext x
    simp only [mem_compl_iff, mem_mul_singleton_iff]
  have hclos : closure (A * ({s} : Set G))ᶜ = closure Aᶜ * {s} := by
    rw [hcompl, mul_singleton_eq_image, mul_singleton_eq_image]
    exact ((Homeomorph.mulRight s).image_closure Aᶜ).symm
  ext x
  simp only [vanHoveBoundary_def, hclos, ← mul_assoc, mem_union, mem_inter_iff,
    mem_mul_singleton_iff]

end VanHoveBoundary

section StrongFolnerBoundary

variable {G : Type*} [Group G]

/-- The **strong Følner boundary** $\partial_K A := (K^{-1} \cdot A) \cap (K^{-1} \cdot A^c)$ of
`A ⊆ G` with respect to `K ⊆ G`. -/
def strongFolnerBoundary (K A : Set G) : Set G :=
  (K⁻¹ * A) ∩ (K⁻¹ * Aᶜ)

/-- Definitional equation for `strongFolnerBoundary`. -/
theorem strongFolnerBoundary_def (K A : Set G) :
    strongFolnerBoundary K A = (K⁻¹ * A) ∩ (K⁻¹ * Aᶜ) := by rfl

private lemma mem_inv_mul_iff_nonempty_inter {K B : Set G} {g : G} :
    g ∈ K⁻¹ * B ↔ ((K * {g}) ∩ B).Nonempty := by
  constructor
  · rintro ⟨x, hxK, b, hbB, rfl⟩
    exact ⟨b, ⟨x⁻¹, Set.mem_inv.mp hxK, x * b, rfl, inv_mul_cancel_left x b⟩, hbB⟩
  · rintro ⟨b, ⟨k, hkK, y, hy, rfl⟩, hbB⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨k⁻¹, Set.inv_mem_inv.mpr hkK, k * y, hbB, inv_mul_cancel_left k y⟩

/-- Pointwise characterization of the strong Følner boundary:
$g \in \partial_K A \iff (K g \cap A \neq \varnothing) \wedge (K g \cap A^c \neq \varnothing)$. -/
@[simp, grind =]
theorem mem_strongFolnerBoundary_iff {K A : Set G} {g : G} :
    g ∈ strongFolnerBoundary K A ↔ ((K * {g}) ∩ A).Nonempty ∧ ((K * {g}) ∩ Aᶜ).Nonempty := by
  rw [strongFolnerBoundary_def, mem_inter_iff, mem_inv_mul_iff_nonempty_inter,
    mem_inv_mul_iff_nonempty_inter]

/-- Monotonicity of the strong Følner boundary in the thickening set `K`. -/
theorem strongFolnerBoundary_mono_left {K₁ K₂ : Set G} (h : K₁ ⊆ K₂) (A : Set G) :
    strongFolnerBoundary K₁ A ⊆ strongFolnerBoundary K₂ A :=
  inter_subset_inter
    (mul_subset_mul_right (inv_subset_inv.mpr h))
    (mul_subset_mul_right (inv_subset_inv.mpr h))

/-- Left-multiplication absorption for the strong Følner boundary:
$L \cdot \partial_K A \subseteq \partial_{K \cdot L^{-1}} A$. -/
theorem mul_strongFolnerBoundary_subset (L K A : Set G) :
    L * strongFolnerBoundary K A ⊆ strongFolnerBoundary (K * L⁻¹) A := by
  rintro x ⟨l, hlL, y, ⟨hyA, hyAc⟩, rfl⟩
  have hinv : (K * L⁻¹)⁻¹ = L * K⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  rw [strongFolnerBoundary_def, hinv, mul_assoc, mul_assoc]
  exact ⟨⟨l, hlL, y, hyA, rfl⟩, ⟨l, hlL, y, hyAc, rfl⟩⟩

/-- Right-equivariance of the strong Følner boundary:
$\partial_K(A \cdot \{s\}) = (\partial_K A) \cdot \{s\}$. -/
theorem strongFolnerBoundary_mul_right (K A : Set G) (s : G) :
    strongFolnerBoundary K (A * {s}) = strongFolnerBoundary K A * {s} := by
  have hcompl : (A * ({s} : Set G))ᶜ = Aᶜ * {s} := by
    ext x
    simp only [mem_compl_iff, mem_mul_singleton_iff]
  ext x
  simp only [strongFolnerBoundary_def, hcompl, ← mul_assoc, mem_inter_iff, mem_mul_singleton_iff]

/-- For every nonempty subset `K ⊆ G` and arbitrary `A ⊆ G`,
$\delta^K A \subseteq \partial_{\{1\} \cup K^{-1}} A$. -/
theorem folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one {K : Set G}
    (hK : K.Nonempty) (A : Set G) :
    folnerSymmBoundary K A ⊆ strongFolnerBoundary (insert (1 : G) K⁻¹) A := by
  have hinv : (insert (1 : G) K⁻¹)⁻¹ = insert (1 : G) K := by
    ext z
    simp only [Set.mem_inv, mem_insert_iff, inv_eq_one, inv_inv]
  intro x hx
  rw [strongFolnerBoundary_def, hinv]
  rcases hx with ⟨hxKA, hxA⟩ | ⟨hxA, hxKA⟩
  · exact ⟨mul_subset_mul_right (subset_insert 1 K) hxKA,
      ⟨1, mem_insert 1 K, x, hxA, one_mul x⟩⟩
  · obtain ⟨k, hkK⟩ := hK
    have hk_compl : k⁻¹ * x ∈ Aᶜ := fun hmem ↦ hxKA ⟨k, hkK, k⁻¹ * x, hmem, mul_inv_cancel_left k x⟩
    exact ⟨⟨1, mem_insert 1 K, x, hxA, one_mul x⟩,
      ⟨k, mem_insert_of_mem 1 hkK, k⁻¹ * x, hk_compl, mul_inv_cancel_left k x⟩⟩

end StrongFolnerBoundary

/-! ### 5. Boundary comparison inclusions -/

section BoundaryComparisonAlgebraic

variable {G : Type*} [Group G]

/-- For any symmetric subset `K ⊆ G` containing `1`, $\delta^K A \subseteq \partial_K A$. -/
theorem folnerSymmBoundary_subset_strongFolnerBoundary_of_one_mem {K : Set G}
    (hK_symm : K⁻¹ = K) (h1 : (1 : G) ∈ K) (A : Set G) :
    folnerSymmBoundary K A ⊆ strongFolnerBoundary K A := by
  rw [folnerSymmBoundary_of_one_mem h1, strongFolnerBoundary_def, hK_symm]
  rintro x ⟨hxKA, hxA⟩
  exact ⟨hxKA, ⟨1, h1, x, hxA, one_mul x⟩⟩

/-- For any symmetric subset `K ⊆ G` containing `1`, $\partial_K A \subseteq K \cdot \delta^K A$. -/
theorem strongFolnerBoundary_subset_mul_folnerSymmBoundary_of_one_mem {K : Set G}
    (hK_symm : K⁻¹ = K) (h1 : (1 : G) ∈ K) (A : Set G) :
    strongFolnerBoundary K A ⊆ K * folnerSymmBoundary K A := by
  rw [strongFolnerBoundary_def, hK_symm]
  rintro x ⟨hxKA, hxKAc⟩
  by_cases hxA : x ∈ A
  · rcases hxKAc with ⟨k, hkK, y, hyAc, rfl⟩
    have hk_inv : k⁻¹ ∈ K := hK_symm ▸ inv_mem_inv.mpr hkK
    have hy_mem : y ∈ folnerSymmBoundary K A :=
      Or.inl ⟨⟨k⁻¹, hk_inv, k * y, hxA, inv_mul_cancel_left k y⟩, hyAc⟩
    exact ⟨k, hkK, y, hy_mem, rfl⟩
  · exact ⟨1, h1, x, Or.inl ⟨hxKA, hxA⟩, one_mul x⟩

/-- For any symmetric subset `K ⊆ G` and arbitrary `A ⊆ G`,
$\partial_K(K \cdot A) \subseteq \delta^{K \cdot K} A$. -/
theorem strongFolnerBoundary_mul_subset_folnerSymmBoundary_sq {K : Set G}
    (hK_symm : K⁻¹ = K) (A : Set G) :
    strongFolnerBoundary K (K * A) ⊆ folnerSymmBoundary (K * K) A := by
  rw [strongFolnerBoundary_def, hK_symm, ← mul_assoc]
  rintro x ⟨hxK2A, k, hkK, y, hyKAc, rfl⟩
  refine Or.inl ⟨hxK2A, fun hxA ↦ ?_⟩
  have hk_inv : k⁻¹ ∈ K := hK_symm ▸ inv_mem_inv.mpr hkK
  exact hyKAc ⟨k⁻¹, hk_inv, k * y, hxA, inv_mul_cancel_left k y⟩

end BoundaryComparisonAlgebraic

section BoundaryComparisonTopological

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For any subset `K ⊆ G` containing `1`, $\delta^K A \subseteq \partial^K A$. -/
theorem folnerSymmBoundary_subset_vanHoveBoundary_of_one_mem {K : Set G}
    (h1 : (1 : G) ∈ K) (A : Set G) :
    folnerSymmBoundary K A ⊆ vanHoveBoundary K A := by
  rw [folnerSymmBoundary_of_one_mem h1, vanHoveBoundary_def]
  rintro x ⟨hxKA, hxA⟩
  exact Or.inl ⟨hxKA, subset_closure hxA⟩

/-- For any symmetric subset `K ⊆ G` and arbitrary `A ⊆ G`,
$\partial_K A \subseteq \partial^K A$. -/
theorem strongFolnerBoundary_subset_vanHoveBoundary {K : Set G}
    (hK_symm : K⁻¹ = K) (A : Set G) :
    strongFolnerBoundary K A ⊆ vanHoveBoundary K A := by
  rw [strongFolnerBoundary_def, vanHoveBoundary_def, hK_symm]
  rintro x ⟨hxKA, hxKAc⟩
  by_cases hxA : x ∈ A
  · exact Or.inr ⟨mul_subset_mul_left subset_closure hxKAc, hxA⟩
  · exact Or.inl ⟨hxKA, subset_closure hxA⟩

/-- For any symmetric neighborhood `K ∈ 𝓝 (1 : G)`, $\delta^K A \subseteq \partial_K A$. -/
theorem folnerSymmBoundary_subset_strongFolnerBoundary {K : Set G}
    (hK_symm : K⁻¹ = K) (hK_nhds : K ∈ 𝓝 (1 : G)) (A : Set G) :
    folnerSymmBoundary K A ⊆ strongFolnerBoundary K A :=
  folnerSymmBoundary_subset_strongFolnerBoundary_of_one_mem hK_symm (mem_of_mem_nhds hK_nhds) A

/-- For any symmetric neighborhood `K ∈ 𝓝 (1 : G)`, $\partial_K A \subseteq K \cdot \delta^K A$. -/
theorem strongFolnerBoundary_subset_mul_folnerSymmBoundary {K : Set G}
    (hK_symm : K⁻¹ = K) (hK_nhds : K ∈ 𝓝 (1 : G)) (A : Set G) :
    strongFolnerBoundary K A ⊆ K * folnerSymmBoundary K A :=
  strongFolnerBoundary_subset_mul_folnerSymmBoundary_of_one_mem hK_symm (mem_of_mem_nhds hK_nhds) A

end BoundaryComparisonTopological

section BoundaryComparisonTopGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma closure_subset_mul_of_mem_nhds_one {K : Set G} (hK_nhds : K ∈ 𝓝 (1 : G))
    (B : Set G) : closure B ⊆ K * B := by
  intro x hx
  have hcont : Continuous fun y : G ↦ x * y⁻¹ :=
    continuous_const.mul continuous_inv
  have hmem : {y : G | x * y⁻¹ ∈ K} ∈ 𝓝 x := by
    have h1 : K ∈ 𝓝 (x * x⁻¹) := by simpa using hK_nhds
    exact hcont.continuousAt.preimage_mem_nhds h1
  obtain ⟨y, hyK, hyB⟩ := mem_closure_iff_nhds.mp hx _ hmem
  exact ⟨x * y⁻¹, hyK, y, hyB, inv_mul_cancel_right x y⟩

/-- In a topological group `G`, for every symmetric unit neighborhood `K ∈ 𝓝 (1 : G)` and every
`A ⊆ G`, $\partial^K A \subseteq \partial_{K \cdot K} A$. -/
theorem vanHoveBoundary_subset_strongFolnerBoundary_sq {K : Set G}
    (hK_symm : K⁻¹ = K) (hK_nhds : K ∈ 𝓝 (1 : G)) (A : Set G) :
    vanHoveBoundary K A ⊆ strongFolnerBoundary (K * K) A := by
  have h1 : (1 : G) ∈ K := mem_of_mem_nhds hK_nhds
  have hsub_self : ∀ S : Set G, S ⊆ K * S := fun S s hs ↦ ⟨1, h1, s, hs, one_mul s⟩
  have hclos : closure Aᶜ ⊆ K * Aᶜ := closure_subset_mul_of_mem_nhds_one hK_nhds Aᶜ
  have hK2_symm : (K * K)⁻¹ = K * K := by
    rw [mul_inv_rev, hK_symm]
  rw [vanHoveBoundary_def, strongFolnerBoundary_def, hK_symm, hK2_symm, mul_assoc, mul_assoc]
  rintro x (⟨hxKA, hxcl⟩ | ⟨hxKcl, hxA⟩)
  · exact ⟨hsub_self _ hxKA, hsub_self _ (hclos hxcl)⟩
  · exact ⟨hsub_self _ (hsub_self _ hxA), mul_subset_mul_left hclos hxKcl⟩

/-- Boundary comparison in a topological group: for every symmetric unit neighborhood
`K ∈ 𝓝 (1 : G)` and every `A ⊆ G`,
$\partial_K A \subseteq \partial^K A \subseteq \partial_{K^2} A$,
$\delta^K A \subseteq \partial_K A \subseteq K \cdot \delta^K A$, and
$\partial_K(K \cdot A) \subseteq \delta^{K^2} A$. -/
theorem boundary_comparison {K : Set G}
    (hK_symm : K⁻¹ = K) (hK_nhds : K ∈ 𝓝 (1 : G)) (A : Set G) :
    strongFolnerBoundary K A ⊆ vanHoveBoundary K A ∧
      vanHoveBoundary K A ⊆ strongFolnerBoundary (K * K) A ∧
      folnerSymmBoundary K A ⊆ strongFolnerBoundary K A ∧
      strongFolnerBoundary K A ⊆ K * folnerSymmBoundary K A ∧
      strongFolnerBoundary K (K * A) ⊆ folnerSymmBoundary (K * K) A :=
  ⟨strongFolnerBoundary_subset_vanHoveBoundary hK_symm A,
    vanHoveBoundary_subset_strongFolnerBoundary_sq hK_symm hK_nhds A,
    folnerSymmBoundary_subset_strongFolnerBoundary hK_symm hK_nhds A,
    strongFolnerBoundary_subset_mul_folnerSymmBoundary hK_symm hK_nhds A,
    strongFolnerBoundary_mul_subset_folnerSymmBoundary_sq hK_symm A⟩

end BoundaryComparisonTopGroup

end Papers.arxiv_2107_04760
