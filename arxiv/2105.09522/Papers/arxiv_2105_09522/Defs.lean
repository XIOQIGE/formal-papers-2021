module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import PaperLib.Combinatorics.Hypergraph.Defs
public import TauCeti.Data.Finset.Laminar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Matchings with Group Fairness Constraints

Core data structures and semantic API for the formalization of Sankar, Louis, Nasre, and
Nimbhorkar, *Matchings with Group Fairness Constraints: Online and Offline Algorithms*
(`arXiv:2105.09522`).

## Main definitions

* `Papers.arxiv_2105_09522.IsLaminarFamily`, `IsLaminarIndexed`, `maximalMembers`: laminar
  families of finite sets built on `TauCeti.Data.Finset.Laminar`'s `Finset.NestedOrDisjoint`
  (Section 1, footnote 1, `main.tex:231-233`).
* `Papers.arxiv_2105_09522.GMISInstance`: generalized maximum independent set on finite
  hypergraphs with arbitrary hyperedge quotas (`main.tex:336-349`), with a bridge
  `GMISInstance.ofHypergraph` from `Mathlib.Combinatorics.Hypergraph.Basic`.
* `Papers.arxiv_2105_09522.ClassConstraint`, `ManyToOneCMM` (Model 1,
  `main.tex:252-254`), and `ManyToManyCMM` (Model 2, `main.tex:256-261`):
  classified maximum matching instances, feasibility predicates, and optimal values.

## Main results

* Structural lemmas for laminar families: inclusion chains on a common element, existence of a
  minimum member containing a fixed element, pairwise disjointness of inclusion-maximal members,
  and preservation under supersets, singletons, intersections, and injective maps.
* Exact embedding `ManyToOneCMM.isFeasible_toManyToMany_iff` of Model 1 into Model 2.
* Degree and maximum-degree correspondence for `GMISInstance.ofHypergraph` against
  `PaperLib.Combinatorics.Hypergraph.Defs`.
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### Laminar families on finite sets -/

section Laminar

variable {α β ι : Type*}

/-- A finite family `ℱ` of finite sets is laminar if every pair of members is either nested or
disjoint (`Finset.NestedOrDisjoint`, `main.tex:231-233`). -/
def IsLaminarFamily (ℱ : Finset (Finset α)) : Prop :=
  ∀ X ∈ ℱ, ∀ Y ∈ ℱ, Finset.NestedOrDisjoint X Y

/-- An indexed family `c : ι → Finset α` restricted to `I : Finset ι` is laminar if every pair
of indexed sets is nested or disjoint. -/
def IsLaminarIndexed (c : ι → Finset α) (I : Finset ι) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, Finset.NestedOrDisjoint (c i) (c j)

theorem isLaminarFamily_iff {ℱ : Finset (Finset α)} :
    IsLaminarFamily ℱ ↔ ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
  simp only [IsLaminarFamily, Finset.nestedOrDisjoint_def]

theorem isLaminarIndexed_iff {c : ι → Finset α} {I : Finset ι} :
    IsLaminarIndexed c I ↔ ∀ i ∈ I, ∀ j ∈ I, c i ⊆ c j ∨ c j ⊆ c i ∨ Disjoint (c i) (c j) := by
  simp only [IsLaminarIndexed, Finset.nestedOrDisjoint_def]

theorem isLaminarIndexed_of_nestedOrDisjoint {c : ι → Finset α} {I : Finset ι}
    (h : ∀ i ∈ I, ∀ j ∈ I, Finset.NestedOrDisjoint (c i) (c j)) : IsLaminarIndexed c I :=
  h

theorem IsLaminarIndexed.nestedOrDisjoint {c : ι → Finset α} {I : Finset ι}
    (hI : IsLaminarIndexed c I) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    Finset.NestedOrDisjoint (c i) (c j) :=
  hI i hi j hj

/-- Two members of a laminar family that share a common element are comparable by inclusion. -/
theorem IsLaminarFamily.subset_or_superset_of_mem {ℱ : Finset (Finset α)} (hℱ : IsLaminarFamily ℱ)
    {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ) {x : α} (hxX : x ∈ X) (hxY : x ∈ Y) :
    X ⊆ Y ∨ Y ⊆ X := by
  rcases Finset.nestedOrDisjoint_def.mp (hℱ X hX Y hY) with h | h | hdisj
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxY (Finset.disjoint_left.mp hdisj hxX)

/-- Indexed form of `IsLaminarFamily.subset_or_superset_of_mem`. -/
theorem IsLaminarIndexed.subset_or_superset_of_mem {c : ι → Finset α} {I : Finset ι}
    (hI : IsLaminarIndexed c I) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {x : α} (hxi : x ∈ c i) (hxj : x ∈ c j) :
    c i ⊆ c j ∨ c j ⊆ c i := by
  rcases Finset.nestedOrDisjoint_def.mp (hI i hi j hj) with h | h | hdisj
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxj (Finset.disjoint_left.mp hdisj hxi)

/-- Any subfamily of a laminar family is laminar. -/
theorem IsLaminarFamily.subset {ℱ 𝒢 : Finset (Finset α)} (hℱ : IsLaminarFamily ℱ) (h : 𝒢 ⊆ ℱ) :
    IsLaminarFamily 𝒢 :=
  fun X hX Y hY => hℱ X (h hX) Y (h hY)

/-- Any sub-index set of a laminar indexed family is laminar. -/
theorem IsLaminarIndexed.subset {c : ι → Finset α} {I J : Finset ι}
    (hI : IsLaminarIndexed c I) (h : J ⊆ I) : IsLaminarIndexed c J :=
  fun i hi j hj => hI i (h hi) j (h hj)

/-- Every empty indexed family is laminar. -/
theorem isLaminarIndexed_empty (c : ι → Finset α) : IsLaminarIndexed c ∅ := by
  intro i hi
  exact absurd hi (Finset.notMem_empty i)

/-- Every singleton indexed family is laminar. -/
theorem isLaminarIndexed_singleton (c : ι → Finset α) (i : ι) : IsLaminarIndexed c {i} := by
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  exact Finset.NestedOrDisjoint.of_subset subset_rfl

/-- Every nonempty laminar indexed family whose members all contain a fixed element `x` has an
inclusion-minimum member. -/
theorem IsLaminarIndexed.exists_min_of_mem {c : ι → Finset α} {I : Finset ι}
    (hI : IsLaminarIndexed c I) (hne : I.Nonempty) {x : α} (hx : ∀ i ∈ I, x ∈ c i) :
    ∃ i₀ ∈ I, ∀ i ∈ I, c i₀ ⊆ c i := by
  obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image (fun i => (c i).card) hne
  refine ⟨i₀, hi₀, fun i hi => ?_⟩
  rcases hI.subset_or_superset_of_mem hi₀ hi (hx i₀ hi₀) (hx i hi) with hsub | hsup
  · exact hsub
  · have hcard : (c i).card = (c i₀).card := le_antisymm (Finset.card_le_card hsup) (hmin i hi)
    exact (Finset.eq_of_subset_of_card_le hsup hcard.ge).symm.subset

/-- Inserting a superset of all members preserves laminarity. -/
theorem IsLaminarFamily.insert_superset [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsLaminarFamily ℱ) {U : Finset α} (hU : ∀ X ∈ ℱ, X ⊆ U) :
    IsLaminarFamily (insert U ℱ) := by
  intro X hX Y hY
  rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
  · exact Finset.NestedOrDisjoint.of_subset subset_rfl
  · exact Finset.NestedOrDisjoint.of_superset (hU Y hY')
  · exact Finset.NestedOrDisjoint.of_subset (hU X hX')
  · exact hℱ X hX' Y hY'

/-- Inserting a singleton preserves laminarity. -/
theorem IsLaminarFamily.insert_singleton [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsLaminarFamily ℱ) (a : α) : IsLaminarFamily (insert {a} ℱ) := by
  intro X hX Y hY
  rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
  · exact Finset.NestedOrDisjoint.of_subset subset_rfl
  · by_cases ha : a ∈ Y
    · exact Finset.NestedOrDisjoint.of_subset (Finset.singleton_subset_iff.mpr ha)
    · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_left.mpr ha)
  · by_cases ha : a ∈ X
    · exact Finset.NestedOrDisjoint.of_superset (Finset.singleton_subset_iff.mpr ha)
    · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_right.mpr ha)
  · exact hℱ X hX' Y hY'

/-- Any pairwise disjoint family is laminar. -/
theorem isLaminarFamily_of_pairwiseDisjoint {ℱ : Finset (Finset α)}
    (hdisj : (ℱ : Set (Finset α)).PairwiseDisjoint id) : IsLaminarFamily ℱ := by
  intro X hX Y hY
  by_cases hXY : X = Y
  · subst hXY; exact Finset.NestedOrDisjoint.of_subset subset_rfl
  · exact Finset.NestedOrDisjoint.of_disjoint (hdisj hX hY hXY)

/-- Any chain (monotone family on a linear order) is laminar. -/
theorem isLaminarIndexed_of_monotone [LinearOrder ι] {c : ι → Finset α}
    (hmono : Monotone c) (I : Finset ι) : IsLaminarIndexed c I := by
  intro i _ j _
  rcases le_total i j with hij | hji
  · exact Finset.NestedOrDisjoint.of_subset (hmono hij)
  · exact Finset.NestedOrDisjoint.of_superset (hmono hji)

/-- Intersecting every set in a laminar family with a fixed set preserves laminarity. -/
theorem IsLaminarIndexed.inter_right [DecidableEq α] {c : ι → Finset α} {I : Finset ι}
    (hI : IsLaminarIndexed c I) (S : Finset α) :
    IsLaminarIndexed (fun i => c i ∩ S) I := by
  intro i hi j hj
  rcases Finset.nestedOrDisjoint_def.mp (hI i hi j hj) with h | h | hdisj
  · exact Finset.NestedOrDisjoint.of_subset (Finset.inter_subset_inter_right h)
  · exact Finset.NestedOrDisjoint.of_superset (Finset.inter_subset_inter_right h)
  · exact Finset.NestedOrDisjoint.of_disjoint
      (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- Mapping a laminar indexed family through an injective function preserves laminarity. -/
theorem IsLaminarIndexed.image_of_injective [DecidableEq β] {c : ι → Finset α} {I : Finset ι}
    (hI : IsLaminarIndexed c I) {f : α → β} (hf : Function.Injective f) :
    IsLaminarIndexed (fun i => (c i).image f) I := by
  intro i hi j hj
  rcases Finset.nestedOrDisjoint_def.mp (hI i hi j hj) with h | h | hdisj
  · exact Finset.NestedOrDisjoint.of_subset (Finset.image_subset_image h)
  · exact Finset.NestedOrDisjoint.of_superset (Finset.image_subset_image h)
  · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨x₂, hx₂, hx₂eq⟩ := Finset.mem_image.mp hy2
      have h12 : x₂ = x₁ := hf hx₂eq
      exact Finset.disjoint_left.mp hdisj hx₁ (h12 ▸ hx₂))

/-- The inclusion-maximal members of a finite family of finite sets. -/
def maximalMembers [DecidableEq α] (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.filter (fun X => ∀ Y ∈ ℱ, X ⊆ Y → Y = X)

theorem mem_maximalMembers [DecidableEq α] {ℱ : Finset (Finset α)} {X : Finset α} :
    X ∈ maximalMembers ℱ ↔ X ∈ ℱ ∧ ∀ Y ∈ ℱ, X ⊆ Y → Y = X := by
  simp only [maximalMembers, Finset.mem_filter]

theorem maximalMembers_subset [DecidableEq α] (ℱ : Finset (Finset α)) :
    maximalMembers ℱ ⊆ ℱ :=
  Finset.filter_subset _ _

/-- Every member of a finite family `ℱ` is contained in some inclusion-maximal member of `ℱ`. -/
theorem exists_mem_maximalMembers_superset [DecidableEq α] {ℱ : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ ℱ) : ∃ M ∈ maximalMembers ℱ, X ⊆ M := by
  let S := ℱ.filter (fun Y => X ⊆ Y)
  have hSne : S.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, subset_rfl⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card hSne
  obtain ⟨hMℱ, hXM⟩ := Finset.mem_filter.mp hMS
  refine ⟨M, mem_maximalMembers.mpr ⟨hMℱ, fun Y hY hMY => ?_⟩, hXM⟩
  have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨hY, hXM.trans hMY⟩
  exact (Finset.eq_of_subset_of_card_le hMY (hMmax Y hYS)).symm

/-- The inclusion-maximal members of a laminar family are pairwise disjoint. -/
theorem IsLaminarFamily.pairwiseDisjoint_maximalMembers [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsLaminarFamily ℱ) :
    (maximalMembers ℱ : Set (Finset α)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  obtain ⟨hXℱ, hXmax⟩ := mem_maximalMembers.mp hX
  obtain ⟨hYℱ, hYmax⟩ := mem_maximalMembers.mp hY
  rcases Finset.nestedOrDisjoint_def.mp (hℱ X hXℱ Y hYℱ) with hXY | hYX | hdisj
  · exact absurd (hXmax Y hYℱ hXY).symm hne
  · exact absurd (hYmax X hXℱ hYX) hne
  · exact hdisj

end Laminar

/-! ### Generalized Maximum Independent Set on Hypergraphs (GMIS) -/

/-- A finite instance of the generalized maximum independent set problem on a hypergraph
(`main.tex:336-349`): hyperedges `edge i ⊆ V` indexed by `I` with integer quotas `quota i`. -/
@[ext]
structure GMISInstance (V I : Type*) where
  /-- The vertex set of each hyperedge. -/
  edge : I → Finset V
  /-- The maximum number of vertices allowed from each hyperedge. -/
  quota : I → ℕ

namespace GMISInstance

section Basic

variable {V I : Type*}

/-- A subset `S ⊆ V` is feasible if `|S ∩ edge i| ≤ quota i` for every hyperedge `i`
(`main.tex:338, 443`). -/
def IsFeasible [DecidableEq V] (H : GMISInstance V I) (S : Finset V) : Prop :=
  ∀ i : I, (S ∩ H.edge i).card ≤ H.quota i

theorem isFeasible_iff [DecidableEq V] {H : GMISInstance V I} {S : Finset V} :
    H.IsFeasible S ↔ ∀ i : I, (S ∩ H.edge i).card ≤ H.quota i :=
  Iff.rfl

instance instDecidableIsFeasible [DecidableEq V] [Fintype I] (H : GMISInstance V I)
    (S : Finset V) : Decidable (H.IsFeasible S) :=
  decidable_of_iff (∀ i : I, (S ∩ H.edge i).card ≤ H.quota i) isFeasible_iff.symm

/-- A subset `S ⊆ V` is maximal feasible if it is feasible and no vertex outside `S` can be
added without violating feasibility (`main.tex:444`). -/
def IsMaximal [DecidableEq V] (H : GMISInstance V I) (S : Finset V) : Prop :=
  H.IsFeasible S ∧ ∀ v : V, v ∉ S → ¬ H.IsFeasible (insert v S)

theorem isMaximal_iff [DecidableEq V] {H : GMISInstance V I} {S : Finset V} :
    H.IsMaximal S ↔ H.IsFeasible S ∧ ∀ v : V, v ∉ S → ¬ H.IsFeasible (insert v S) :=
  Iff.rfl

theorem IsMaximal.isFeasible [DecidableEq V] {H : GMISInstance V I} {S : Finset V}
    (h : H.IsMaximal S) : H.IsFeasible S :=
  h.1

theorem IsMaximal.not_isFeasible_insert [DecidableEq V] {H : GMISInstance V I} {S : Finset V}
    (h : H.IsMaximal S) {v : V} (hv : v ∉ S) : ¬ H.IsFeasible (insert v S) :=
  h.2 v hv

/-- The empty vertex set is always feasible. -/
theorem isFeasible_empty [DecidableEq V] (H : GMISInstance V I) : H.IsFeasible ∅ := by
  intro i
  simp only [Finset.empty_inter, Finset.card_empty, Nat.zero_le]

/-- Feasibility is downward-closed under subset inclusion. -/
theorem IsFeasible.subset [DecidableEq V] {H : GMISInstance V I} {S T : Finset V}
    (hS : H.IsFeasible S) (hTS : T ⊆ S) : H.IsFeasible T := fun i =>
  (Finset.card_le_card (Finset.inter_subset_inter_right hTS)).trans (hS i)

/-- The strong independent set specialization (`quota i = 1`, `main.tex:339`): every hyperedge
contains at most one chosen vertex. -/
theorem isFeasible_strong_iff [DecidableEq V] {H : GMISInstance V I}
    (h1 : ∀ i, H.quota i = 1) {S : Finset V} :
    H.IsFeasible S ↔ ∀ i : I, (S ∩ H.edge i).card ≤ 1 := by
  simp only [IsFeasible, h1]

/-- The weak independent set specialization (`quota i = |edge i| - 1`, `main.tex:340`): for
nonempty hyperedges, `S` contains no hyperedge completely. -/
theorem isFeasible_weak_iff [DecidableEq V] {H : GMISInstance V I}
    (hweak : ∀ i, H.quota i = (H.edge i).card - 1) (hne : ∀ i, (H.edge i).Nonempty)
    {S : Finset V} :
    H.IsFeasible S ↔ ∀ i : I, ¬ H.edge i ⊆ S := by
  simp only [IsFeasible, hweak]
  refine forall_congr' fun i => ?_
  have hpos : 0 < (H.edge i).card := (hne i).card_pos
  constructor
  · intro hle hsub
    have heq : S ∩ H.edge i = H.edge i := Finset.inter_eq_right.mpr hsub
    rw [heq] at hle
    omega
  · intro hnsub
    have hssub : S ∩ H.edge i ⊂ H.edge i :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun heq => hnsub (Finset.inter_eq_right.mp heq)⟩
    have hlt := Finset.card_lt_card hssub
    omega

/-- The hyperedges incident to a vertex `v`. -/
def incidentEdges [DecidableEq V] [Fintype I] (H : GMISInstance V I) (v : V) : Finset I :=
  Finset.univ.filter (fun i => v ∈ H.edge i)

theorem mem_incidentEdges [DecidableEq V] [Fintype I] {H : GMISInstance V I} {v : V} {i : I} :
    i ∈ H.incidentEdges v ↔ v ∈ H.edge i := by
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The degree of a vertex `v` in `H`, i.e., the number of hyperedges containing `v`. -/
def degree [DecidableEq V] [Fintype I] (H : GMISInstance V I) (v : V) : ℕ :=
  (H.incidentEdges v).card

theorem degree_eq_card_incidentEdges [DecidableEq V] [Fintype I] (H : GMISInstance V I) (v : V) :
    H.degree v = (H.incidentEdges v).card := by
  rfl

/-- The hyperedges incident to `v` can be covered by at most `Δ` laminar families
(`main.tex:430, 467-468`). -/
def HasLaminarCoverAt (H : GMISInstance V I) (Δ : ℕ) (v : V) : Prop :=
  ∃ ℱ : Fin Δ → Finset I,
    (∀ i : I, v ∈ H.edge i → ∃ k : Fin Δ, i ∈ ℱ k) ∧
    ∀ k : Fin Δ, IsLaminarIndexed H.edge (ℱ k)

theorem hasLaminarCoverAt_iff {H : GMISInstance V I} {Δ : ℕ} {v : V} :
    H.HasLaminarCoverAt Δ v ↔
      ∃ ℱ : Fin Δ → Finset I,
        (∀ i : I, v ∈ H.edge i → ∃ k : Fin Δ, i ∈ ℱ k) ∧
        ∀ k : Fin Δ, IsLaminarIndexed H.edge (ℱ k) :=
  Iff.rfl

/-- Every vertex of `H` has its incident hyperedges covered by at most `Δ` laminar families. -/
def HasLaminarCover (H : GMISInstance V I) (Δ : ℕ) : Prop :=
  ∀ v : V, H.HasLaminarCoverAt Δ v

theorem hasLaminarCover_iff {H : GMISInstance V I} {Δ : ℕ} :
    H.HasLaminarCover Δ ↔ ∀ v : V, H.HasLaminarCoverAt Δ v :=
  Iff.rfl

theorem HasLaminarCover.at_vertex {H : GMISInstance V I} {Δ : ℕ}
    (h : H.HasLaminarCover Δ) (v : V) : H.HasLaminarCoverAt Δ v :=
  h v

/-- If `deg(v) ≤ Δ`, then the incident hyperedges of `v` admit a `Δ`-laminar cover (using
singleton laminar families). -/
theorem hasLaminarCoverAt_of_degree_le [DecidableEq V] [Fintype I] {H : GMISInstance V I} {Δ : ℕ}
    {v : V} (hdeg : H.degree v ≤ Δ) : H.HasLaminarCoverAt Δ v := by
  classical
  let L := (H.incidentEdges v).toList
  have hlen : L.length ≤ Δ := by
    simpa only [L, Finset.length_toList, degree] using hdeg
  refine ⟨fun k => if h : k.1 < L.length then {L[k.1]} else ∅, ?_, ?_⟩
  · intro i hi
    have hiL : i ∈ L := Finset.mem_toList.mpr (mem_incidentEdges.mpr hi)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hiL
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
    simp only [hidx, ↓reduceDIte, Finset.mem_singleton]
  · intro k
    dsimp only
    split_ifs
    · exact isLaminarIndexed_singleton H.edge _
    · exact isLaminarIndexed_empty H.edge

/-- A hypergraph of maximum degree at most `Δ` has a `Δ`-laminar cover at every vertex. -/
theorem hasLaminarCover_of_forall_degree_le [DecidableEq V] [Fintype I] {H : GMISInstance V I}
    {Δ : ℕ} (hdeg : ∀ v : V, H.degree v ≤ Δ) : H.HasLaminarCover Δ :=
  fun v => hasLaminarCoverAt_of_degree_le (hdeg v)

/-- Restricting a GMIS instance to a subset of vertices `U : Finset V`. -/
def induce [DecidableEq V] (H : GMISInstance V I) (U : Finset V) :
    GMISInstance {v : V // v ∈ U} I where
  edge i := (H.edge i).subtype (· ∈ U)
  quota i := H.quota i

theorem induce_edge [DecidableEq V] (H : GMISInstance V I) (U : Finset V) (i : I) :
    (H.induce U).edge i = (H.edge i).subtype (· ∈ U) := by
  rfl

theorem induce_quota [DecidableEq V] (H : GMISInstance V I) (U : Finset V) (i : I) :
    (H.induce U).quota i = H.quota i := by
  rfl

theorem mem_induce_edge [DecidableEq V] {H : GMISInstance V I} {U : Finset V}
    {i : I} {v : {v : V // v ∈ U}} :
    v ∈ (H.induce U).edge i ↔ v.1 ∈ H.edge i := by
  simp only [induce, Finset.mem_subtype]

/-- Feasibility on the induced hypergraph is equivalent to feasibility of the embedded set in
`H`. -/
theorem isFeasible_induce_iff [DecidableEq V] {H : GMISInstance V I} {U : Finset V}
    {S : Finset {v : V // v ∈ U}} :
    (H.induce U).IsFeasible S ↔ H.IsFeasible (S.map (Function.Embedding.subtype _)) := by
  refine forall_congr' fun i => ?_
  have hcard : (S ∩ (H.induce U).edge i).card =
      ((S.map (Function.Embedding.subtype _)) ∩ H.edge i).card := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ U))]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_inter, Function.Embedding.coe_subtype,
      mem_induce_edge, Subtype.exists]
    constructor
    · rintro ⟨a, haU, ⟨haS, haE⟩, rfl⟩
      exact ⟨⟨a, haU, haS, rfl⟩, haE⟩
    · rintro ⟨⟨a, haU, haS, rfl⟩, haE⟩
      exact ⟨a, haU, ⟨haS, haE⟩, rfl⟩
  rw [hcard]
  rfl

/-- Inducing on a subset of vertices preserves vertex degrees (exact equality on vertices in
`U`). -/
theorem degree_induce [DecidableEq V] [Fintype I] (H : GMISInstance V I) (U : Finset V)
    (v : {v : V // v ∈ U}) : (H.induce U).degree v = H.degree v.1 := by
  simp only [degree, incidentEdges, mem_induce_edge]

/-- Inducing on a subset of vertices preserves laminar covers. -/
theorem HasLaminarCoverAt.induce [DecidableEq V] {H : GMISInstance V I} {Δ : ℕ}
    {U : Finset V} {v : {v : V // v ∈ U}} (hcov : H.HasLaminarCoverAt Δ v.1) :
    (H.induce U).HasLaminarCoverAt Δ v := by
  obtain ⟨ℱ, hcover, hlam⟩ := hcov
  refine ⟨ℱ, fun i hi => hcover i (mem_induce_edge.mp hi), fun k i hi j hj => ?_⟩
  rcases Finset.nestedOrDisjoint_def.mp (hlam k i hi j hj) with h | h | hdisj
  · exact Finset.NestedOrDisjoint.of_subset fun x hx =>
      mem_induce_edge.mpr (h (mem_induce_edge.mp hx))
  · exact Finset.NestedOrDisjoint.of_superset fun x hx =>
      mem_induce_edge.mpr (h (mem_induce_edge.mp hx))
  · exact Finset.NestedOrDisjoint.of_disjoint
      (Finset.disjoint_left.mpr fun x hxi hxj =>
        Finset.disjoint_left.mp hdisj (mem_induce_edge.mp hxi) (mem_induce_edge.mp hxj))

/-- The optimal cardinality of a feasible independent set in a finite GMIS instance. -/
noncomputable def optCard [Fintype V] [DecidableEq V] (H : GMISInstance V I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => H.IsFeasible S)).sup Finset.card

/-- Every feasible set has cardinality at most `H.optCard`. -/
theorem card_le_optCard [Fintype V] [DecidableEq V] {H : GMISInstance V I} {S : Finset V}
    (hS : H.IsFeasible S) : S.card ≤ H.optCard := by
  classical
  unfold optCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists a feasible set attaining `H.optCard`. -/
theorem exists_isFeasible_card_eq_optCard [Fintype V] [DecidableEq V] (H : GMISInstance V I) :
    ∃ S : Finset V, H.IsFeasible S ∧ S.card = H.optCard := by
  classical
  let ℱ := Finset.univ.filter (fun S : Finset V => H.IsFeasible S)
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, H.isFeasible_empty⟩⟩
  obtain ⟨S, hSℱ, hSmax⟩ := ℱ.exists_max_image Finset.card hne
  have hS : H.IsFeasible S := (Finset.mem_filter.mp hSℱ).2
  refine ⟨S, hS, le_antisymm (H.card_le_optCard hS) ?_⟩
  unfold optCard
  exact Finset.sup_le fun T hT => hSmax T hT

/-- Total weight of a vertex set `S` under weight function `w : V → ℝ`. -/
def totalWeight (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

theorem totalWeight_eq_sum (w : V → ℝ) (S : Finset V) :
    totalWeight w S = ∑ v ∈ S, w v := by
  rfl

@[simp]
theorem totalWeight_empty (w : V → ℝ) : totalWeight w ∅ = 0 := by
  simp only [totalWeight, Finset.sum_empty]

theorem totalWeight_insert [DecidableEq V] (w : V → ℝ) {v : V} {S : Finset V} (hv : v ∉ S) :
    totalWeight w (insert v S) = w v + totalWeight w S := by
  simp only [totalWeight, Finset.sum_insert hv]

/-- Bridge from Mathlib's `Hypergraph V` (with finite vertex and edge sets) and a quota function
`f : Set V → ℕ` to `GMISInstance`. -/
noncomputable def ofHypergraph {V : Type*} (H : Hypergraph V) (hV : H.vertexSet.Finite)
    (hE : H.edgeSet.Finite) (f : Set V → ℕ) :
    GMISInstance hV.toFinset hE.toFinset where
  edge e := by
    classical
    exact hV.toFinset.attach.filter (fun v => v.1 ∈ e.1)
  quota e := f e.1

/-- Vertex degree in `GMISInstance.ofHypergraph` equals `Hypergraph.degree` from
`PaperLib.Combinatorics.Hypergraph.Defs`. -/
theorem degree_ofHypergraph {V : Type*} [DecidableEq V] (H : Hypergraph V)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite) (f : Set V → ℕ) (v : hV.toFinset) :
    (ofHypergraph H hV hE f).degree v = H.degree v.1 := by
  classical
  rw [degree, incidentEdges, Hypergraph.degree_def]
  have hfin : (H.incEdges v.1).Finite := hE.subset (H.incEdges_subset_edgeSet v.1)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofHypergraph,
      Finset.mem_attach] at he
    exact hfin.mem_toFinset.mpr (H.mem_incEdges_iff.mpr ⟨hE.mem_toFinset.mp e.2, he⟩)
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heE, hve⟩ := H.mem_incEdges_iff.mp (hfin.mem_toFinset.mp he)
    refine ⟨⟨e, hE.mem_toFinset.mpr heE⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofHypergraph, Finset.mem_attach, hve]

/-- Every vertex in `GMISInstance.ofHypergraph` has degree at most `H.maxDegree`. -/
theorem degree_ofHypergraph_le_maxDegree {V : Type*} [DecidableEq V] (H : Hypergraph V)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite) (f : Set V → ℕ) (v : hV.toFinset) :
    (ofHypergraph H hV hE f).degree v ≤ H.maxDegree := by
  rw [degree_ofHypergraph, Hypergraph.maxDegree_def]
  have hbdd : BddAbove (H.degree '' H.vertexSet) := (hV.image H.degree).bddAbove
  exact le_csSup hbdd ⟨v.1, hV.mem_toFinset.mp v.2, rfl⟩

end Basic

end GMISInstance

/-! ### Classified Maximum Matching (Models 1 and 2) -/

/-- A fairness class constraint on a finite set of members with an upper quota
(`main.tex:172-175`). -/
@[ext]
structure ClassConstraint (α : Type*) where
  /-- The elements belonging to this class. -/
  members : Finset α
  /-- Upper bound on how many elements from `members` may be matched. -/
  quota : ℕ

/-- An instance of the **Many-to-One** Classified Maximum Matching problem (Model 1,
`main.tex:167-179, 252-254`). Each platform `p` specifies an overall quota
`platformQuota p` and a list of fairness classes `platformClasses p` whose member sets lie in
the neighborhood `N(p)`. -/
@[ext]
structure ManyToOneCMM (A P : Type*) [DecidableEq A] [DecidableEq P] where
  /-- The bipartite edge set `E ⊆ A × P`. -/
  edges : Finset (A × P)
  /-- Overall capacity quota `q_p` for each platform `p`. -/
  platformQuota : P → ℕ
  /-- Collection of fairness classes `𝒞_p` for each platform `p`. -/
  platformClasses : P → List (ClassConstraint A)
  /-- Every class of platform `p` is a subset of `N(p)` (`main.tex:172`). -/
  platformClasses_subset :
    ∀ p c, c ∈ platformClasses p → c.members ⊆ (edges.filter (·.2 = p)).image Prod.fst

namespace ManyToOneCMM

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Neighborhood `N(p)` of platform `p` in the bipartite graph. -/
def platformNeighbors (I : ManyToOneCMM A P) (p : P) : Finset A :=
  (I.edges.filter (·.2 = p)).image Prod.fst

theorem mem_platformNeighbors {I : ManyToOneCMM A P} {p : P} {a : A} :
    a ∈ I.platformNeighbors p ↔ (a, p) ∈ I.edges := by
  simp only [platformNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', p', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨a, p, ⟨h, rfl⟩, rfl⟩

/-- Items matched to platform `p` under a matching `M ⊆ E`. -/
def matchedItems (M : Finset (A × P)) (p : P) : Finset A :=
  (M.filter (·.2 = p)).image Prod.fst

/-- Platforms matched to item `a` under a matching `M ⊆ E`. -/
def matchedPlatforms (M : Finset (A × P)) (a : A) : Finset P :=
  (M.filter (·.1 = a)).image Prod.snd

theorem mem_matchedItems {M : Finset (A × P)} {p : P} {a : A} :
    a ∈ matchedItems M p ↔ (a, p) ∈ M := by
  simp only [matchedItems, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', p', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨a, p, ⟨h, rfl⟩, rfl⟩

theorem mem_matchedPlatforms {M : Finset (A × P)} {a : A} {p : P} :
    p ∈ matchedPlatforms M a ↔ (a, p) ∈ M := by
  simp only [matchedPlatforms, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', p', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨a, p, ⟨h, rfl⟩, rfl⟩

theorem card_matchedItems (M : Finset (A × P)) (p : P) :
    (matchedItems M p).card = (M.filter (·.2 = p)).card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hx2 : x.2 = p := (Finset.mem_filter.mp hx).2
  have hy2 : y.2 = p := (Finset.mem_filter.mp hy).2
  exact Prod.ext hxy (hx2.trans hy2.symm)

theorem matchedItems_mono {M N : Finset (A × P)} (h : M ⊆ N) (p : P) :
    matchedItems M p ⊆ matchedItems N p := by
  intro a ha
  exact mem_matchedItems.mpr (h (mem_matchedItems.mp ha))

theorem matchedItems_subset_image {M E : Finset (A × P)} (h : M ⊆ E) (p : P) :
    matchedItems M p ⊆ (E.filter (·.2 = p)).image Prod.fst :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

theorem card_matchedPlatforms (M : Finset (A × P)) (a : A) :
    (matchedPlatforms M a).card = (M.filter (·.1 = a)).card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hx1 : x.1 = a := (Finset.mem_filter.mp hx).2
  have hy1 : y.1 = a := (Finset.mem_filter.mp hy).2
  exact Prod.ext (hx1.trans hy1.symm) hxy

/-- Feasibility of a matching `M ⊆ E` in the Many-to-One CMM model (Model 1, `main.tex:252-254`). -/
def IsFeasible (I : ManyToOneCMM A P) (M : Finset (A × P)) : Prop :=
  M ⊆ I.edges ∧
  (∀ a : A, (matchedPlatforms M a).card ≤ 1) ∧
  (∀ p : P, (matchedItems M p).card ≤ I.platformQuota p) ∧
  (∀ p : P, ∀ c ∈ I.platformClasses p, (matchedItems M p ∩ c.members).card ≤ c.quota)

theorem isFeasible_iff {I : ManyToOneCMM A P} {M : Finset (A × P)} :
    I.IsFeasible M ↔
      M ⊆ I.edges ∧
      (∀ a : A, (matchedPlatforms M a).card ≤ 1) ∧
      (∀ p : P, (matchedItems M p).card ≤ I.platformQuota p) ∧
      (∀ p : P, ∀ c ∈ I.platformClasses p, (matchedItems M p ∩ c.members).card ≤ c.quota) :=
  Iff.rfl

theorem isFeasible_empty (I : ManyToOneCMM A P) : I.IsFeasible ∅ := by
  refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩ <;>
    simp [matchedPlatforms, matchedItems]

theorem IsFeasible.subset {I : ManyToOneCMM A P} {M N : Finset (A × P)}
    (hM : I.IsFeasible M) (hNM : N ⊆ M) : I.IsFeasible N := by
  rcases hM with ⟨hsub, hmo, hq, hc⟩
  refine ⟨hNM.trans hsub, fun a => ?_, fun p => ?_, fun p c hcmem => ?_⟩
  · exact (Finset.card_le_card
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM))).trans (hmo a)
  · exact (Finset.card_le_card
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM))).trans (hq p)
  · exact (Finset.card_le_card (Finset.inter_subset_inter_right
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM)))).trans (hc p c hcmem)

/-- Optimal matching cardinality for a Many-to-One CMM instance. -/
noncomputable def optCard (I : ManyToOneCMM A P) : ℕ := by
  classical
  exact (I.edges.powerset.filter (fun M => I.IsFeasible M)).sup Finset.card

theorem card_le_optCard {I : ManyToOneCMM A P} {M : Finset (A × P)} (hM : I.IsFeasible M) :
    M.card ≤ I.optCard := by
  classical
  unfold optCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩)

theorem exists_isFeasible_card_eq_optCard (I : ManyToOneCMM A P) :
    ∃ M : Finset (A × P), I.IsFeasible M ∧ M.card = I.optCard := by
  classical
  let ℱ := I.edges.powerset.filter (fun M => I.IsFeasible M)
  have hne : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, I.isFeasible_empty⟩⟩
  obtain ⟨M, hMℱ, hMmax⟩ := ℱ.exists_max_image Finset.card hne
  have hM : I.IsFeasible M := (Finset.mem_filter.mp hMℱ).2
  refine ⟨M, hM, le_antisymm (I.card_le_optCard hM) ?_⟩
  unfold optCard
  exact Finset.sup_le fun N hN => hMmax N hN

/-- Each item `a` belongs to at most `Δ` laminar families of classes of platform `p`
(`main.tex:293, 430`). -/
def HasLaminarCoverAt (I : ManyToOneCMM A P) (Δ : ℕ) (p : P) (a : A) : Prop :=
  ∃ ℱ : Fin Δ → Finset (Fin (I.platformClasses p).length),
    (∀ idx : Fin (I.platformClasses p).length,
      a ∈ ((I.platformClasses p)[idx]).members → ∃ k : Fin Δ, idx ∈ ℱ k) ∧
    ∀ k : Fin Δ, IsLaminarIndexed (fun idx : Fin (I.platformClasses p).length =>
      ((I.platformClasses p)[idx]).members) (ℱ k)

theorem hasLaminarCoverAt_iff {I : ManyToOneCMM A P} {Δ : ℕ} {p : P} {a : A} :
    I.HasLaminarCoverAt Δ p a ↔
      ∃ ℱ : Fin Δ → Finset (Fin (I.platformClasses p).length),
        (∀ idx : Fin (I.platformClasses p).length,
          a ∈ ((I.platformClasses p)[idx]).members → ∃ k : Fin Δ, idx ∈ ℱ k) ∧
        ∀ k : Fin Δ, IsLaminarIndexed (fun idx : Fin (I.platformClasses p).length =>
          ((I.platformClasses p)[idx]).members) (ℱ k) :=
  Iff.rfl

end ManyToOneCMM

/-- An instance of the **Many-to-Many** Classified Maximum Matching problem (Model 2,
`main.tex:256-261`). Both platforms and items specify fairness classes and overall
quotas. -/
@[ext]
structure ManyToManyCMM (A P : Type*) [DecidableEq A] [DecidableEq P] where
  /-- The bipartite edge set `E ⊆ A × P`. -/
  edges : Finset (A × P)
  /-- Overall capacity quota `q_p` for each platform `p`. -/
  platformQuota : P → ℕ
  /-- Collection of fairness classes `𝒞_p` for each platform `p`. -/
  platformClasses : P → List (ClassConstraint A)
  /-- Every class of platform `p` is a subset of `N(p)`. -/
  platformClasses_subset :
    ∀ p c, c ∈ platformClasses p → c.members ⊆ (edges.filter (·.2 = p)).image Prod.fst
  /-- Overall capacity quota `q_a` for each item `a`. -/
  itemQuota : A → ℕ
  /-- Collection of fairness classes `𝒞_a` for each item `a`. -/
  itemClasses : A → List (ClassConstraint P)
  /-- Every class of item `a` is a subset of `N(a)`. -/
  itemClasses_subset :
    ∀ a c, c ∈ itemClasses a → c.members ⊆ (edges.filter (·.1 = a)).image Prod.snd

namespace ManyToManyCMM

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Neighborhood `N(p)` of platform `p`. -/
def platformNeighbors (I : ManyToManyCMM A P) (p : P) : Finset A :=
  (I.edges.filter (·.2 = p)).image Prod.fst

/-- Neighborhood `N(a)` of item `a`. -/
def itemNeighbors (I : ManyToManyCMM A P) (a : A) : Finset P :=
  (I.edges.filter (·.1 = a)).image Prod.snd

theorem mem_platformNeighbors {I : ManyToManyCMM A P} {p : P} {a : A} :
    a ∈ I.platformNeighbors p ↔ (a, p) ∈ I.edges := by
  simp only [platformNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ => h, fun h => ⟨a, p, ⟨h, rfl⟩, rfl⟩⟩

theorem mem_itemNeighbors {I : ManyToManyCMM A P} {a : A} {p : P} :
    p ∈ I.itemNeighbors a ↔ (a, p) ∈ I.edges := by
  simp only [itemNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ => h, fun h => ⟨a, p, ⟨h, rfl⟩, rfl⟩⟩

theorem platformClasses_subset_neighbors (I : ManyToManyCMM A P) (p : P)
    (c : ClassConstraint A) (hc : c ∈ I.platformClasses p) :
    c.members ⊆ I.platformNeighbors p :=
  I.platformClasses_subset p c hc

theorem itemClasses_subset_neighbors (I : ManyToManyCMM A P) (a : A)
    (c : ClassConstraint P) (hc : c ∈ I.itemClasses a) :
    c.members ⊆ I.itemNeighbors a :=
  I.itemClasses_subset a c hc

/-- Feasibility of a matching `M ⊆ E` in the Many-to-Many CMM model (Model 2,
`main.tex:256-261`). -/
def IsFeasible (I : ManyToManyCMM A P) (M : Finset (A × P)) : Prop :=
  M ⊆ I.edges ∧
  (∀ p : P, (ManyToOneCMM.matchedItems M p).card ≤ I.platformQuota p) ∧
  (∀ p : P, ∀ c ∈ I.platformClasses p,
    (ManyToOneCMM.matchedItems M p ∩ c.members).card ≤ c.quota) ∧
  (∀ a : A, (ManyToOneCMM.matchedPlatforms M a).card ≤ I.itemQuota a) ∧
  (∀ a : A, ∀ c ∈ I.itemClasses a,
    (ManyToOneCMM.matchedPlatforms M a ∩ c.members).card ≤ c.quota)

theorem isFeasible_iff {I : ManyToManyCMM A P} {M : Finset (A × P)} :
    I.IsFeasible M ↔
      M ⊆ I.edges ∧
      (∀ p : P, (ManyToOneCMM.matchedItems M p).card ≤ I.platformQuota p) ∧
      (∀ p : P, ∀ c ∈ I.platformClasses p,
        (ManyToOneCMM.matchedItems M p ∩ c.members).card ≤ c.quota) ∧
      (∀ a : A, (ManyToOneCMM.matchedPlatforms M a).card ≤ I.itemQuota a) ∧
      (∀ a : A, ∀ c ∈ I.itemClasses a,
        (ManyToOneCMM.matchedPlatforms M a ∩ c.members).card ≤ c.quota) :=
  Iff.rfl

theorem isFeasible_empty (I : ManyToManyCMM A P) : I.IsFeasible ∅ := by
  refine ⟨Finset.empty_subset _, ?_, ?_, ?_, ?_⟩ <;>
    simp [ManyToOneCMM.matchedItems, ManyToOneCMM.matchedPlatforms]

theorem IsFeasible.subset {I : ManyToManyCMM A P} {M N : Finset (A × P)}
    (hM : I.IsFeasible M) (hNM : N ⊆ M) : I.IsFeasible N := by
  rcases hM with ⟨hsub, hpq, hpc, haq, hac⟩
  refine ⟨hNM.trans hsub, fun p => ?_, fun p c hcm => ?_, fun a => ?_, fun a c hcm => ?_⟩
  · exact (Finset.card_le_card
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM))).trans (hpq p)
  · exact (Finset.card_le_card (Finset.inter_subset_inter_right
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM)))).trans (hpc p c hcm)
  · exact (Finset.card_le_card
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM))).trans (haq a)
  · exact (Finset.card_le_card (Finset.inter_subset_inter_right
      (Finset.image_subset_image (Finset.filter_subset_filter _ hNM)))).trans (hac a c hcm)

/-- Optimal matching cardinality for a Many-to-Many CMM instance. -/
noncomputable def optCard (I : ManyToManyCMM A P) : ℕ := by
  classical
  exact (I.edges.powerset.filter (fun M => I.IsFeasible M)).sup Finset.card

theorem card_le_optCard {I : ManyToManyCMM A P} {M : Finset (A × P)} (hM : I.IsFeasible M) :
    M.card ≤ I.optCard := by
  classical
  unfold optCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩)

/-- A Many-to-Many CMM instance has laminar classes if for every platform `p`, its classes form a
laminar family, and for every item `a`, its classes form a laminar family (`main.tex:683`). -/
def HasLaminarClasses (I : ManyToManyCMM A P) : Prop :=
  (∀ p : P, IsLaminarIndexed (fun idx : Fin (I.platformClasses p).length =>
    ((I.platformClasses p)[idx]).members) Finset.univ) ∧
  (∀ a : A, IsLaminarIndexed (fun idx : Fin (I.itemClasses a).length =>
    ((I.itemClasses a)[idx]).members) Finset.univ)

theorem hasLaminarClasses_iff {I : ManyToManyCMM A P} :
    I.HasLaminarClasses ↔
      (∀ p : P, IsLaminarIndexed (fun idx : Fin (I.platformClasses p).length =>
        ((I.platformClasses p)[idx]).members) Finset.univ) ∧
      (∀ a : A, IsLaminarIndexed (fun idx : Fin (I.itemClasses a).length =>
        ((I.itemClasses a)[idx]).members) Finset.univ) :=
  Iff.rfl

end ManyToManyCMM

/-- Canonical embedding of Many-to-One CMM (Model 1) into Many-to-Many CMM (Model 2) by setting
every item's overall quota to `1` and giving items no additional classes. -/
@[expose]
def ManyToOneCMM.toManyToMany {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) : ManyToManyCMM A P where
  edges := I.edges
  platformQuota := I.platformQuota
  platformClasses := I.platformClasses
  platformClasses_subset := I.platformClasses_subset
  itemQuota := fun _ => 1
  itemClasses := fun _ => []
  itemClasses_subset := fun _ _ h => absurd h (List.not_mem_nil)

@[simp]
theorem ManyToOneCMM.toManyToMany_edges {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) : I.toManyToMany.edges = I.edges := by rfl

@[simp]
theorem ManyToOneCMM.toManyToMany_platformQuota {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) : I.toManyToMany.platformQuota p = I.platformQuota p := by rfl

@[simp]
theorem ManyToOneCMM.toManyToMany_platformClasses {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) :
    I.toManyToMany.platformClasses p = I.platformClasses p := by rfl

@[simp]
theorem ManyToOneCMM.toManyToMany_itemQuota {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (a : A) : I.toManyToMany.itemQuota a = 1 := by rfl

@[simp]
theorem ManyToOneCMM.toManyToMany_itemClasses {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (a : A) : I.toManyToMany.itemClasses a = [] := by rfl

/-- Feasibility in `ManyToOneCMM` coincides identically with feasibility in its `ManyToManyCMM`
embedding. -/
theorem ManyToOneCMM.isFeasible_toManyToMany_iff {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (M : Finset (A × P)) :
    I.toManyToMany.IsFeasible M ↔ I.IsFeasible M := by
  simp only [ManyToManyCMM.IsFeasible, ManyToOneCMM.IsFeasible, ManyToOneCMM.toManyToMany,
    List.not_mem_nil, false_implies, implies_true, and_true]
  tauto

end Papers.arxiv_2105_09522
