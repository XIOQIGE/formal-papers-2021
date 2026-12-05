module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Locating Dominating Sets and Rooted Subtree DP Specifications for $\beta_1$

This module formalizes the locating-dominating characterization and rooted-tree dynamic
programming value specifications from Section 5.2 of Richard C. Tillquist, Rafael M. Frongillo,
and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Locating dominating sets**:
   `Papers.arxiv_2106_14314.IsLocatingDominating`,
   `Papers.arxiv_2106_14314.IsLocatingDominatingOn`, and the neighbor-set characterization
   `Papers.arxiv_2106_14314.isLocatingDominating_iff_neighborSet`.
2. **Rooted tree sector geometry**:
   adjacency containment and disjointness across child sectors, root children finset identity,
   and partition identities for subsets of `hT.sector root v`.
3. **Rooted subtree DP specifications and base cases**:
   `Papers.arxiv_2106_14314.dpR`, `Papers.arxiv_2106_14314.dpR'`,
   `Papers.arxiv_2106_14314.dpR''`, `Papers.arxiv_2106_14314.dpR'''`, and the forced-root
   value `Papers.arxiv_2106_14314.dpRIn`, with realization lemmas, monotonicities, and leaf
   base cases.

## Main declarations

* `Papers.arxiv_2106_14314.truncatedEDist_one_le_one_iff`,
  `Papers.arxiv_2106_14314.truncatedEDist_one_eq`.
* `Papers.arxiv_2106_14314.IsLocatingDominating`,
  `Papers.arxiv_2106_14314.IsLocatingDominatingOn`,
  `Papers.arxiv_2106_14314.isLocatingDominating_iff_on_univ`,
  `Papers.arxiv_2106_14314.isLocatingDominating_iff_neighborSet`.
* `Papers.arxiv_2106_14314.dpR`, `Papers.arxiv_2106_14314.dpR'`,
  `Papers.arxiv_2106_14314.dpR''`, `Papers.arxiv_2106_14314.dpR'''`,
  `Papers.arxiv_2106_14314.dpRIn`.
* `Papers.arxiv_2106_14314.dpR_leaf`, `Papers.arxiv_2106_14314.dpR'_leaf`,
  `Papers.arxiv_2106_14314.dpR''_leaf`, `Papers.arxiv_2106_14314.dpR'''_leaf`,
  `Papers.arxiv_2106_14314.dpRIn_leaf`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5.2:
  * Locating dominating sets: `IsLocatingDominating`, `IsLocatingDominatingOn`,
    `isLocatingDominating_iff_neighborSet`.
  * Functions $R(v), R'(v), R''(v), R'''(v)$ and leaf base cases: `dpR`, `dpR'`, `dpR''`,
    `dpR'''`, `dpR_leaf`, `dpR'_leaf`, `dpR''_leaf`, `dpR'''_leaf`.

## Formalization Notes

None in this module (recurrence equations and errata are handled in `TreesBetaOneEqs.lean` and
`TreesBetaOne.lean`).
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### $k = 1$ Truncated Distance and Locating Dominating Sets -/

section LocatingDominating

variable {V : Type*}

/-- Extended $1$-truncated distance is at most `1` iff the vertices coincide or are adjacent. -/
theorem truncatedEDist_one_le_one_iff (G : SimpleGraph V) (u v : V) :
    truncatedEDist G 1 u v ≤ 1 ↔ u = v ∨ G.Adj u v := by
  rw [truncatedEDist_def]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, min_le_iff]
  constructor
  · rintro (h | h)
    · rw [edist_le_one_iff_adj_or_eq, or_comm] at h
      exact h
    · exact absurd h (by decide)
  · intro h
    left
    rw [edist_le_one_iff_adj_or_eq, or_comm]
    exact h

/-- Extended $1$-truncated distance equals `1` iff the two vertices are adjacent. -/
theorem truncatedEDist_one_eq_one_iff (G : SimpleGraph V) (u v : V) :
    truncatedEDist G 1 u v = 1 ↔ G.Adj u v := by
  rw [truncatedEDist_def]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  constructor
  · intro h
    have hle : G.edist u v ≤ 1 := by
      have : min (G.edist u v) 2 ≤ 1 := h.le
      rcases min_le_iff.mp this with h1 | h2
      · exact h1
      · exact absurd h2 (by decide)
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hadj
    · simp at h
  · intro hadj
    rw [edist_eq_one_iff_adj.mpr hadj]
    decide

/-- Extended $1$-truncated distance equals `2` iff the vertices are distinct and non-adjacent. -/
theorem truncatedEDist_one_eq_two_iff (G : SimpleGraph V) (u v : V) :
    truncatedEDist G 1 u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v := by
  have hle : truncatedEDist G 1 u v ≤ 2 := truncatedEDist_le G 1 u v
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at h
    · intro hadj
      have h1 := (truncatedEDist_one_eq_one_iff G u v).mpr hadj
      rw [h1] at h
      exact absurd h (by decide)
  · rintro ⟨hne, hnadj⟩
    have hgt : ¬ truncatedEDist G 1 u v ≤ 1 := by
      rw [truncatedEDist_one_le_one_iff]
      push Not
      exact ⟨hne, hnadj⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      apply hgt
      exact Order.le_of_lt_add_one (lt_of_lt_of_eq hlt (by decide))
    · exact heq

/-- Explicit formula for `truncatedEDist G 1 u r` on any simple graph. -/
theorem truncatedEDist_one_eq (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u r : V) : truncatedEDist G 1 u r = if u = r then 0 else if G.Adj u r then 1 else 2 := by
  split_ifs with h1 h2
  · subst h1; simp
  · exact (truncatedEDist_one_eq_one_iff G u r).mpr h2
  · exact (truncatedEDist_one_eq_two_iff G u r).mpr ⟨h1, h2⟩

/-- A subset `R : Set V` is a *locating dominating set* of `G` if `R` is a $1$-truncated
resolving set and every vertex `v : V` lies within extended distance `1` of some `r ∈ R`. -/
def IsLocatingDominating (G : SimpleGraph V) (R : Set V) : Prop :=
  IsTruncatedResolving G 1 R ∧ ∀ v : V, ∃ r ∈ R, truncatedEDist G 1 v r ≤ 1

/-- Definitional expansion of `Papers.arxiv_2106_14314.IsLocatingDominating`. -/
theorem isLocatingDominating_def (G : SimpleGraph V) (R : Set V) :
    IsLocatingDominating G R ↔
      IsTruncatedResolving G 1 R ∧ ∀ v : V, ∃ r ∈ R, truncatedEDist G 1 v r ≤ 1 :=
  Iff.rfl

/-- Every locating dominating set is a $1$-truncated resolving set. -/
theorem IsLocatingDominating.isTruncatedResolving {G : SimpleGraph V} {R : Set V}
    (hR : IsLocatingDominating G R) : IsTruncatedResolving G 1 R :=
  hR.1

/-- Restricted locating-dominating condition on a subset `A : Set V` relative to `R : Set V`:
every `v ∈ A` is dominated by `R`, and any two vertices in `A` with equal $1$-truncated
distance profiles to `R` coincide. -/
def IsLocatingDominatingOn (G : SimpleGraph V) (A R : Set V) : Prop :=
  (∀ v ∈ A, ∃ r ∈ R, truncatedEDist G 1 v r ≤ 1) ∧
    ∀ ⦃u v : V⦄, u ∈ A → v ∈ A →
      (∀ r ∈ R, truncatedEDist G 1 u r = truncatedEDist G 1 v r) → u = v

/-- Definitional expansion of `Papers.arxiv_2106_14314.IsLocatingDominatingOn`. -/
theorem isLocatingDominatingOn_def (G : SimpleGraph V) (A R : Set V) :
    IsLocatingDominatingOn G A R ↔
      (∀ v ∈ A, ∃ r ∈ R, truncatedEDist G 1 v r ≤ 1) ∧
        ∀ ⦃u v : V⦄, u ∈ A → v ∈ A →
          (∀ r ∈ R, truncatedEDist G 1 u r = truncatedEDist G 1 v r) → u = v :=
  Iff.rfl

/-- `IsLocatingDominatingOn` is antitone in the target set `A` and monotone in `R`. -/
theorem IsLocatingDominatingOn.mono {G : SimpleGraph V} {A₁ A₂ R₁ R₂ : Set V}
    (hA : A₁ ⊆ A₂) (hR : R₁ ⊆ R₂) (h : IsLocatingDominatingOn G A₂ R₁) :
    IsLocatingDominatingOn G A₁ R₂ :=
  ⟨fun v hv ↦ let ⟨r, hr, hle⟩ := h.1 v (hA hv); ⟨r, hR hr, hle⟩,
    fun _ _ hu hv heq ↦ h.2 (hA hu) (hA hv) fun r hr ↦ heq r (hR hr)⟩

/-- On any nonempty vertex type, `IsLocatingDominating G R` coincides with
`IsLocatingDominatingOn G Set.univ R`. -/
theorem isLocatingDominating_iff_on_univ [Nonempty V] (G : SimpleGraph V) (R : Set V) :
    IsLocatingDominating G R ↔ IsLocatingDominatingOn G Set.univ R := by
  rw [isLocatingDominating_def, isTruncatedResolving_def, isLocatingDominatingOn_def]
  constructor
  · rintro ⟨⟨_, hres⟩, hdom⟩
    exact ⟨fun v _ ↦ hdom v, fun _ _ _ _ heq ↦ hres heq⟩
  · rintro ⟨hdom, hres⟩
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨r₀, hr₀, -⟩ := hdom v₀ (Set.mem_univ v₀)
    exact ⟨⟨⟨r₀, hr₀⟩, fun _ _ heq ↦ hres (Set.mem_univ _) (Set.mem_univ _) heq⟩,
      fun v ↦ hdom v (Set.mem_univ v)⟩

/-- Neighbor-set characterization of `IsLocatingDominatingOn`: every `v ∈ A \ R` has a nonempty
neighborhood in `R`, and `v ↦ R ∩ G.neighborSet v` is injective on `A \ R`. -/
theorem isLocatingDominatingOn_iff_neighborSet (G : SimpleGraph V) (A R : Set V) :
    IsLocatingDominatingOn G A R ↔
      (∀ v ∈ A, v ∈ R ∨ (R ∩ G.neighborSet v).Nonempty) ∧
        Set.InjOn (fun v ↦ R ∩ G.neighborSet v) (A \ R) := by
  classical
  constructor
  · rintro ⟨hdom, hres⟩
    refine ⟨fun v hv ↦ ?_, fun u hu v hv heq ↦ hres hu.1 hv.1 fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hle⟩ := hdom v hv
      rcases (truncatedEDist_one_le_one_iff G v r).mp hle with rfl | hadj
      · exact Or.inl hr
      · exact Or.inr ⟨r, hr, hadj⟩
    · have hu_ne : u ≠ r := fun h ↦ hu.2 (h ▸ hr)
      have hv_ne : v ≠ r := fun h ↦ hv.2 (h ▸ hr)
      have hadj_iff : G.Adj u r ↔ G.Adj v r := by
        have h1 : r ∈ R ∩ G.neighborSet u ↔ r ∈ R ∩ G.neighborSet v :=
          Set.ext_iff.mp heq r
        simpa [hr] using h1
      rw [truncatedEDist_one_eq, truncatedEDist_one_eq]
      simp [hu_ne, hv_ne, hadj_iff]
  · rintro ⟨hdom, hinj⟩
    refine ⟨fun v hv ↦ ?_, fun u v hu hv heq ↦ ?_⟩
    · rcases hdom v hv with hvR | ⟨r, hr, hadj⟩
      · exact ⟨v, hvR, by simp⟩
      · exact ⟨r, hr, (truncatedEDist_one_le_one_iff G v r).mpr (Or.inr hadj)⟩
    · by_cases huR : u ∈ R
      · have h0 := heq u huR
        rw [truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at h0
        exact h0.symm
      · by_cases hvR : v ∈ R
        · have h0 := heq v hvR
          rw [truncatedEDist_self, truncatedEDist_eq_zero_iff] at h0
          exact h0
        · refine hinj ⟨hu, huR⟩ ⟨hv, hvR⟩ ?_
          ext r
          simp only [Set.mem_inter_iff, mem_neighborSet]
          refine and_congr_right fun hr ↦ ?_
          rw [← truncatedEDist_one_eq_one_iff, ← truncatedEDist_one_eq_one_iff, heq r hr]

/-- Neighbor-set characterization of locating dominating sets on any nonempty graph:
every `v ∉ R` is adjacent to a distinct nonempty subset of `R`. -/
theorem isLocatingDominating_iff_neighborSet [Nonempty V] (G : SimpleGraph V) (R : Set V) :
    IsLocatingDominating G R ↔
      (∀ v : V, v ∈ R ∨ (R ∩ G.neighborSet v).Nonempty) ∧
        Set.InjOn (fun v ↦ R ∩ G.neighborSet v) Rᶜ := by
  rw [isLocatingDominating_iff_on_univ, isLocatingDominatingOn_iff_neighborSet]
  simp [Set.sdiff_eq]

end LocatingDominating

/-! ### Rooted Tree Sector and Adjacency Geometry -/

section TreeSectorGeometry

variable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)

/-- A neighbor of `v` lies in `hT.sector root v` iff it is a child of `v`. -/
theorem adj_mem_sector_iff_isChild (root v r : V) :
    r ∈ hT.sector root v ∧ T.Adj v r ↔ hT.IsChild root v r :=
  ⟨fun ⟨hr, hadj⟩ ↦ ⟨hadj, hr⟩, fun h ↦ ⟨h.isAncestor, h.adj⟩⟩

/-- Every neighbor of a strict descendant `y ∈ hT.sector root u \ {u}` remains in
`hT.sector root u`. -/
theorem adj_mem_sector_of_mem_sector_ne {root u y r : V} (hy : y ∈ hT.sector root u)
    (hne : y ≠ u) (hadj : T.Adj y r) : r ∈ hT.sector root u := by
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hadj with hchild | hpar
  · exact hT.isAncestor_trans hy hchild.isAncestor
  · have hy_root : y ≠ root := by
      intro hy_eq
      rw [hy_eq] at hy hne
      exact hne (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hy)).symm
    have hr_eq : r = hT.treeParent root y := (hT.treeParent_eq_iff hy_root).mpr hpar |>.symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy_root).mp hy with rfl | hanc'
    · exact absurd rfl hne
    · exact hr_eq ▸ hanc'

/-- Any neighbor of a child `u` of `v` is either `v` itself or a child of `u`. -/
theorem adj_eq_or_isChild_of_isChild {root v u r : V} (hu : hT.IsChild root v u)
    (hadj : T.Adj u r) : r = v ∨ hT.IsChild root u r := by
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hadj with hchild | hpar
  · exact Or.inr hchild
  · exact Or.inl (hpar.unique_parent hu)

/-- Distinct child sectors around `v` share no edges. -/
theorem not_adj_of_isChild_ne {root v u₁ u₂ x₁ x₂ : V}
    (h₁ : hT.IsChild root v u₁) (h₂ : hT.IsChild root v u₂) (hne : u₁ ≠ u₂)
    (hx₁ : x₁ ∈ hT.sector root u₁) (hx₂ : x₂ ∈ hT.sector root u₂) : ¬ T.Adj x₁ x₂ := by
  intro hadj
  have hdisj := hT.disjoint_sector_of_isChild_ne h₁ h₂ hne
  by_cases h1 : x₁ = u₁
  · subst h1
    rcases adj_eq_or_isChild_of_isChild hT h₁ hadj with rfl | hchild
    · exact hT.notMem_sector_of_isChild h₂ hx₂
    · exact Set.disjoint_left.mp hdisj hchild.isAncestor hx₂
  · exact Set.disjoint_left.mp hdisj (adj_mem_sector_of_mem_sector_ne hT hx₁ h1 hadj) hx₂

/-- For any vertex `v`, the children of `v` in the tree rooted at `v` are exactly
`T.neighborFinset v`. -/
theorem childrenFinset_self_eq_neighborFinset [T.LocallyFinite] (v : V) :
    hT.childrenFinset v v = T.neighborFinset v := by
  ext u
  simp [hT.mem_childrenFinset_iff, hT.isChild_def]

/-- Restriction of a finite vertex subset `R` to a rooted sector `hT.sector root u`. -/
noncomputable def sectorFilter (root : V) (R : Finset V) (u : V) : Finset V := by
  classical
  exact R.filter (· ∈ hT.sector root u)

/-- Definitional expansion of `Papers.arxiv_2106_14314.sectorFilter`. -/
theorem sectorFilter_def (root : V) (R : Finset V) (u : V) :
    sectorFilter hT root R u = by classical exact R.filter (· ∈ hT.sector root u) := by rfl

@[simp, grind =] theorem mem_sectorFilter_iff {root : V} {R : Finset V} {u r : V} :
    r ∈ sectorFilter hT root R u ↔ r ∈ R ∧ r ∈ hT.sector root u := by
  classical
  rw [sectorFilter_def, Finset.mem_filter]

theorem coe_sectorFilter_subset (root : V) (R : Finset V) (u : V) :
    (sectorFilter hT root R u : Set V) ⊆ hT.sector root u :=
  fun _ hr ↦ (mem_sectorFilter_iff hT).mp hr |>.2

theorem sectorFilter_subset (root : V) (R : Finset V) (u : V) :
    sectorFilter hT root R u ⊆ R :=
  fun _ hr ↦ (mem_sectorFilter_iff hT).mp hr |>.1

/-- Partition identity for `R : Finset V` supported in `hT.sector root v` when `v ∉ R`. -/
theorem card_sector_partition_of_notMem [T.LocallyFinite]
    {root v : V} {R : Finset V} (hRsub : (R : Set V) ⊆ hT.sector root v) (hv : v ∉ R) :
    R.card = ∑ u ∈ hT.childrenFinset root v, (sectorFilter hT root R u).card := by
  classical
  have hEq : R = (hT.childrenFinset root v).biUnion (sectorFilter hT root R) := by
    ext r
    simp only [Finset.mem_biUnion, hT.mem_childrenFinset_iff, mem_sectorFilter_iff]
    constructor
    · intro hr
      have hr_ne : r ≠ v := fun h ↦ hv (h ▸ hr)
      have hr_sec := hRsub hr
      rw [hT.sector_eq_insert_biUnion_children] at hr_sec
      rcases Set.mem_insert_iff.mp hr_sec with rfl | hmem
      · exact absurd rfl hr_ne
      · simp only [Set.mem_iUnion, hT.mem_children_iff] at hmem
        obtain ⟨u, huc, hru⟩ := hmem
        exact ⟨u, huc, hr, hru⟩
    · rintro ⟨_, _, hr, _⟩
      exact hr
  have hdisj : Set.PairwiseDisjoint (hT.childrenFinset root v : Set V)
      (sectorFilter hT root R) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hu₁ hu₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [mem_sectorFilter_iff] at hr₁ hr₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hu₁ hu₂ hne) hr₁.2 hr₂.2
  rw [← Finset.card_biUnion hdisj, ← hEq]

/-- Partition identity for `R : Finset V` supported in `hT.sector root v` when `v ∈ R`. -/
theorem card_sector_partition_of_mem [T.LocallyFinite]
    {root v : V} {R : Finset V} (hRsub : (R : Set V) ⊆ hT.sector root v) (hv : v ∈ R) :
    R.card = 1 + ∑ u ∈ hT.childrenFinset root v, (sectorFilter hT root R u).card := by
  classical
  have hRsub' : ((R.erase v : Finset V) : Set V) ⊆ hT.sector root v :=
    fun r hr ↦ hRsub (Finset.mem_of_mem_erase hr)
  have hpart := card_sector_partition_of_notMem hT hRsub' (Finset.notMem_erase v R)
  have hsum : ∑ u ∈ hT.childrenFinset root v, (sectorFilter hT root (R.erase v) u).card =
      ∑ u ∈ hT.childrenFinset root v, (sectorFilter hT root R u).card := by
    refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
    rw [hT.mem_childrenFinset_iff] at hu
    ext r
    simp only [mem_sectorFilter_iff, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hr⟩, hru⟩ ↦ ⟨hr, hru⟩, fun ⟨hr, hru⟩ ↦
      ⟨⟨fun h ↦ hT.notMem_sector_of_isChild hu (h ▸ hru), hr⟩, hru⟩⟩
  rw [← Finset.card_erase_add_one hv, add_comm, hpart, hsum]

end TreeSectorGeometry

/-! ### Rooted Subtree Dynamic Programming Specifications -/

section TreeDPDefs

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)

/-- Minimum size of a locating dominating set `R ⊆ hT.sector root v` for the subtree
`hT.sector root v`. -/
noncomputable def dpR (root v : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
    IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.dpR`. -/
theorem dpR_def (root v : V) :
    dpR T hT root v =
      sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
        IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d} := by rfl

/-- Minimum size of a locating dominating set `R ⊆ hT.sector root v` for
`hT.sector root v \ {v}` such that `v` lies within distance `1` of some `r ∈ R`. -/
noncomputable def dpR' (root v : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
    IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
    (∃ r ∈ R, truncatedEDist T 1 v r ≤ 1) ∧ (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.dpR'`. -/
theorem dpR'_def (root v : V) :
    dpR' T hT root v =
      sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
        IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
        (∃ r ∈ R, truncatedEDist T 1 v r ≤ 1) ∧ (R.card : ℕ∞) = d} := by rfl

/-- Minimum size of a locating dominating set `R ⊆ hT.sector root v` for
`hT.sector root v \ {v}` without requiring domination of `v`. -/
noncomputable def dpR'' (root v : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
    IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧ (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.dpR''`. -/
theorem dpR''_def (root v : V) :
    dpR'' T hT root v =
      sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
        IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧ (R.card : ℕ∞) = d} := by
  rfl

/-- Minimum size of a locating dominating set `R ⊆ hT.sector root v \ {v}` for
`hT.sector root v`. -/
noncomputable def dpR''' (root v : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v \ {v} ∧
    IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.dpR'''`. -/
theorem dpR'''_def (root v : V) :
    dpR''' T hT root v =
      sInf {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v \ {v} ∧
        IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d} := by rfl

/-- Minimum size of a locating dominating set `R ⊆ hT.sector root v` for `hT.sector root v`
containing the subtree root `v`. -/
noncomputable def dpRIn (root v : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset V, v ∈ R ∧ (R : Set V) ⊆ hT.sector root v ∧
    IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.dpRIn`. -/
theorem dpRIn_def (root v : V) :
    dpRIn T hT root v =
      sInf {d : ℕ∞ | ∃ R : Finset V, v ∈ R ∧ (R : Set V) ⊆ hT.sector root v ∧
        IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d} := by rfl

/-- On any rooted tree, `dpR T hT r₁ r₁ = dpR T hT r₂ r₂` since `hT.sector r r = Set.univ`. -/
theorem dpR_root_eq (r₁ r₂ : V) : dpR T hT r₁ r₁ = dpR T hT r₂ r₂ := by
  simp [dpR_def]

variable {T hT}

/-- Any valid `R` gives `dpR ≤ R.card`. -/
theorem dpR_le_of_isLocatingDominatingOn {root v : V} {R : Finset V}
    (hsub : (R : Set V) ⊆ hT.sector root v)
    (hdom : IsLocatingDominatingOn T (hT.sector root v) (R : Set V)) :
    dpR T hT root v ≤ (R.card : ℕ∞) := by
  rw [dpR_def]
  exact sInf_le ⟨R, hsub, hdom, rfl⟩

/-- Any valid `R` gives `dpR' ≤ R.card`. -/
theorem dpR'_le_of_isLocatingDominatingOn {root v : V} {R : Finset V}
    (hsub : (R : Set V) ⊆ hT.sector root v)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V))
    (hv : ∃ r ∈ R, truncatedEDist T 1 v r ≤ 1) :
    dpR' T hT root v ≤ (R.card : ℕ∞) := by
  rw [dpR'_def]
  exact sInf_le ⟨R, hsub, hdom, hv, rfl⟩

/-- Any valid `R` gives `dpR'' ≤ R.card`. -/
theorem dpR''_le_of_isLocatingDominatingOn {root v : V} {R : Finset V}
    (hsub : (R : Set V) ⊆ hT.sector root v)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    dpR'' T hT root v ≤ (R.card : ℕ∞) := by
  rw [dpR''_def]
  exact sInf_le ⟨R, hsub, hdom, rfl⟩

/-- Any valid `R` gives `dpR''' ≤ R.card`. -/
theorem dpR'''_le_of_isLocatingDominatingOn {root v : V} {R : Finset V}
    (hsub : (R : Set V) ⊆ hT.sector root v \ {v})
    (hdom : IsLocatingDominatingOn T (hT.sector root v) (R : Set V)) :
    dpR''' T hT root v ≤ (R.card : ℕ∞) := by
  rw [dpR'''_def]
  exact sInf_le ⟨R, hsub, hdom, rfl⟩

/-- Any valid `R` containing `v` gives `dpRIn ≤ R.card`. -/
theorem dpRIn_le_of_isLocatingDominatingOn {root v : V} {R : Finset V}
    (hv : v ∈ R) (hsub : (R : Set V) ⊆ hT.sector root v)
    (hdom : IsLocatingDominatingOn T (hT.sector root v) (R : Set V)) :
    dpRIn T hT root v ≤ (R.card : ℕ∞) := by
  rw [dpRIn_def]
  exact sInf_le ⟨R, hv, hsub, hdom, rfl⟩

private lemma exists_mem_of_sInf_lt_top {S : Set ℕ∞} (h : sInf S < ⊤) : sInf S ∈ S := by
  have hne : S.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    exact h.ne (by rw [hem, sInf_empty])
  exact csInf_mem hne

/-- If `dpR T hT root v < ⊤`, a realizing `Finset V` attains `dpR`. -/
theorem exists_finset_card_eq_dpR {root v : V} (hlt : dpR T hT root v < ⊤) :
    ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
      IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧
      (R.card : ℕ∞) = dpR T hT root v := by
  rw [dpR_def] at hlt ⊢
  exact exists_mem_of_sInf_lt_top hlt

/-- If `dpR' T hT root v < ⊤`, a realizing `Finset V` attains `dpR'`. -/
theorem exists_finset_card_eq_dpR' {root v : V} (hlt : dpR' T hT root v < ⊤) :
    ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
      IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
      (∃ r ∈ R, truncatedEDist T 1 v r ≤ 1) ∧
      (R.card : ℕ∞) = dpR' T hT root v := by
  rw [dpR'_def] at hlt ⊢
  exact exists_mem_of_sInf_lt_top hlt

/-- If `dpR'' T hT root v < ⊤`, a realizing `Finset V` attains `dpR''`. -/
theorem exists_finset_card_eq_dpR'' {root v : V} (hlt : dpR'' T hT root v < ⊤) :
    ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v ∧
      IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
      (R.card : ℕ∞) = dpR'' T hT root v := by
  rw [dpR''_def] at hlt ⊢
  exact exists_mem_of_sInf_lt_top hlt

/-- If `dpR''' T hT root v < ⊤`, a realizing `Finset V` attains `dpR'''`. -/
theorem exists_finset_card_eq_dpR''' {root v : V} (hlt : dpR''' T hT root v < ⊤) :
    ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v \ {v} ∧
      IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧
      (R.card : ℕ∞) = dpR''' T hT root v := by
  rw [dpR'''_def] at hlt ⊢
  exact exists_mem_of_sInf_lt_top hlt

/-- If `dpRIn T hT root v < ⊤`, a realizing `Finset V` attains `dpRIn`. -/
theorem exists_finset_card_eq_dpRIn {root v : V} (hlt : dpRIn T hT root v < ⊤) :
    ∃ R : Finset V, v ∈ R ∧ (R : Set V) ⊆ hT.sector root v ∧
      IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧
      (R.card : ℕ∞) = dpRIn T hT root v := by
  rw [dpRIn_def] at hlt ⊢
  exact exists_mem_of_sInf_lt_top hlt

/-- `dpR'' ≤ dpR'`. -/
theorem dpR''_le_dpR' (root v : V) : dpR'' T hT root v ≤ dpR' T hT root v := by
  rw [dpR'_def]
  refine le_sInf ?_
  rintro d ⟨R, hsub, hdom, _, rfl⟩
  exact dpR''_le_of_isLocatingDominatingOn hsub hdom

/-- `dpR' ≤ dpR`. -/
theorem dpR'_le_dpR (root v : V) : dpR' T hT root v ≤ dpR T hT root v := by
  rw [dpR_def]
  refine le_sInf ?_
  rintro d ⟨R, hsub, hdom, rfl⟩
  obtain ⟨r, hr, hle⟩ := hdom.1 v (hT.self_mem_sector root v)
  exact dpR'_le_of_isLocatingDominatingOn hsub
    (hdom.mono Set.sdiff_subset Set.Subset.rfl) ⟨r, hr, hle⟩

/-- `dpR ≤ dpR'''`. -/
theorem dpR_le_dpR''' (root v : V) : dpR T hT root v ≤ dpR''' T hT root v := by
  rw [dpR'''_def]
  refine le_sInf ?_
  rintro d ⟨R, hsub, hdom, rfl⟩
  exact dpR_le_of_isLocatingDominatingOn (hsub.trans Set.sdiff_subset) hdom

/-- `dpR ≤ dpRIn`. -/
theorem dpR_le_dpRIn (root v : V) : dpR T hT root v ≤ dpRIn T hT root v := by
  rw [dpRIn_def]
  refine le_sInf ?_
  rintro d ⟨R, _, hsub, hdom, rfl⟩
  exact dpR_le_of_isLocatingDominatingOn hsub hdom

/-- `dpR' ≤ dpR'' + 1`. -/
theorem dpR'_le_dpR''_add_one (root v : V) :
    dpR' T hT root v ≤ dpR'' T hT root v + 1 := by
  classical
  rw [dpR''_def, ENat.sInf_add]
  refine le_iInf₂ ?_
  rintro d ⟨R, hsub, hdom, rfl⟩
  let R' := insert v R
  have hsub' : (R' : Set V) ⊆ hT.sector root v := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (hT.self_mem_sector root v) hsub
  have hdom' : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R' : Set V) :=
    hdom.mono Set.Subset.rfl (Finset.coe_subset.mpr (Finset.subset_insert v R))
  have hv' : ∃ r ∈ R', truncatedEDist T 1 v r ≤ 1 := ⟨v, Finset.mem_insert_self v R, by simp⟩
  have hcard : (R'.card : ℕ∞) ≤ (R.card : ℕ∞) + 1 :=
    Nat.cast_le.mpr (Finset.card_insert_le v R)
  exact (dpR'_le_of_isLocatingDominatingOn hsub' hdom' hv').trans hcard

/-- On any finite tree, `dpRIn < ⊤` (hence `dpR`, `dpR'`, `dpR''` are all `< ⊤`). -/
theorem dpRIn_lt_top [Finite V] (root v : V) : dpRIn T hT root v < ⊤ := by
  classical
  have hfin : (hT.sector root v).Finite := Set.toFinite _
  let R : Finset V := hfin.toFinset
  have hcoe : (R : Set V) = hT.sector root v := hfin.coe_toFinset
  have hv : v ∈ R := hfin.mem_toFinset.mpr (hT.self_mem_sector root v)
  have hdom : IsLocatingDominatingOn T (hT.sector root v) (R : Set V) := by
    rw [hcoe]
    refine ⟨fun x hx ↦ ⟨x, hx, by simp⟩, fun x y hx _ heq ↦ ?_⟩
    have h0 := heq x hx
    rw [truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at h0
    exact h0.symm
  exact (dpRIn_le_of_isLocatingDominatingOn hv hcoe.subset hdom).trans_lt (ENat.natCast_lt_top _)

/-- On any finite tree, `dpR < ⊤`. -/
theorem dpR_lt_top [Finite V] (root v : V) : dpR T hT root v < ⊤ :=
  (dpR_le_dpRIn root v).trans_lt (dpRIn_lt_top root v)

/-- On any finite tree, `dpR' < ⊤`. -/
theorem dpR'_lt_top [Finite V] (root v : V) : dpR' T hT root v < ⊤ :=
  (dpR'_le_dpR root v).trans_lt (dpR_lt_top root v)

/-- On any finite tree, `dpR'' < ⊤`. -/
theorem dpR''_lt_top [Finite V] (root v : V) : dpR'' T hT root v < ⊤ :=
  (dpR''_le_dpR' root v).trans_lt (dpR'_lt_top root v)

/-! ### Leaf Base Cases -/

/-- For a leaf `v` (`hT.childrenFinset root v = ∅`), its sector is `{v}`. -/
theorem sector_eq_singleton_of_children_empty [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : hT.sector root v = {v} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    obtain ⟨c, ⟨huc, _⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := root) (u := v) (v := x)).mp ⟨hx, hne⟩
    have hc : c ∈ hT.childrenFinset root v := hT.mem_childrenFinset_iff.mpr huc
    rw [hleaf] at hc
    exact Finset.notMem_empty c hc
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hT.self_mem_sector root v

/-- Leaf base case for `dpRIn`: `dpRIn = 1`. -/
theorem dpRIn_leaf [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : dpRIn T hT root v = 1 := by
  have hsec := sector_eq_singleton_of_children_empty hleaf
  apply le_antisymm
  · have hdom : IsLocatingDominatingOn T (hT.sector root v) ({v} : Finset V) := by
      rw [hsec, Finset.coe_singleton]
      exact ⟨fun x hx ↦ ⟨v, rfl, by rw [Set.mem_singleton_iff.mp hx]; simp⟩,
        fun x y hx hy _ ↦ by simp only [Set.mem_singleton_iff] at hx hy; rw [hx, hy]⟩
    exact (dpRIn_le_of_isLocatingDominatingOn (Finset.mem_singleton_self v)
      (by simp [hsec]) hdom).trans_eq (by simp)
  · rw [dpRIn_def]
    refine le_sInf ?_
    rintro d ⟨R, hv, _, _, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨v, hv⟩)

/-- Leaf base case for `dpR`: `dpR = 1`. -/
theorem dpR_leaf [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : dpR T hT root v = 1 := by
  apply le_antisymm
  · exact (dpR_le_dpRIn root v).trans_eq (dpRIn_leaf hleaf)
  · rw [dpR_def]
    refine le_sInf ?_
    rintro d ⟨R, _, hdom, rfl⟩
    obtain ⟨r, hr, -⟩ := hdom.1 v (hT.self_mem_sector root v)
    exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨r, hr⟩)

/-- Leaf base case for `dpR'`: `dpR' = 1`. -/
theorem dpR'_leaf [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : dpR' T hT root v = 1 := by
  apply le_antisymm
  · exact (dpR'_le_dpR root v).trans_eq (dpR_leaf hleaf)
  · rw [dpR'_def]
    refine le_sInf ?_
    rintro d ⟨R, _, _, ⟨r, hr, _⟩, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨r, hr⟩)

/-- Leaf base case for `dpR''`: `dpR'' = 0`. -/
theorem dpR''_leaf [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : dpR'' T hT root v = 0 := by
  have hsec := sector_eq_singleton_of_children_empty hleaf
  refine le_antisymm ?_ bot_le
  have hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) ((∅ : Finset V) : Set V) := by
    rw [hsec, Set.sdiff_self]
    exact ⟨fun _ hx ↦ False.elim hx, fun _ _ hx ↦ False.elim hx⟩
  exact (dpR''_le_of_isLocatingDominatingOn (by simp) hdom).trans_eq (by simp)

/-- Leaf base case for `dpR'''`: `dpR''' = ⊤`. -/
theorem dpR'''_leaf [T.LocallyFinite] {root v : V}
    (hleaf : hT.childrenFinset root v = ∅) : dpR''' T hT root v = ⊤ := by
  have hsec := sector_eq_singleton_of_children_empty hleaf
  rw [dpR'''_def]
  have hem : {d : ℕ∞ | ∃ R : Finset V, (R : Set V) ⊆ hT.sector root v \ {v} ∧
      IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧ (R.card : ℕ∞) = d} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro R hsub hdom _
    rw [hsec, Set.sdiff_self, Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
    obtain ⟨r, hr, -⟩ := hdom.1 v (hT.self_mem_sector root v)
    rw [hsub] at hr
    exact Finset.notMem_empty r hr
  rw [hem, sInf_empty]

end TreeDPDefs

end Papers.arxiv_2106_14314
