module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Braun, Dean Crnković, Maarten De
   Boeck, Vedrana Mikulić Crnković, Andrea Švob, "q-analogs of strongly regular graphs",
   arXiv:2105.14525, https://arxiv.org/abs/2105.14525, DOI:
   https://doi.org/10.1016/j.laa.2023.11.001. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Classical Strongly Regular Graphs and Neighborhood Designs

This module formalizes Section 2 (Preliminaries) and the classical `1`-regular graph part of
Section 3 of Braun, Crnković, De Boeck, Mikulić Crnković, and Švob, *q-analogs of strongly regular
graphs* (`arXiv:2105.14525`), proved under standard Lean axioms on `SimpleGraph V`,
`SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsSRGWith`, `Finset.IsTDesign`, and
`Finset.IsSymmetricBIBD`.

## Main declarations

- `Papers.arxiv_2105_14525.twoSubsetEdges`,
  `Papers.arxiv_2105_14525.simpleGraphEquivTwoSubsets`,
  `Papers.arxiv_2105_14525.singletonSubsetEquiv`: identification of simple graphs on `V` with
  families of `2`-element subsets of `V`, and of vertices `V` with `1`-element subsets of `V`.
- `Papers.arxiv_2105_14525.closedNeighborhood`,
  `Papers.arxiv_2105_14525.closedNeighborFinset`,
  `Papers.arxiv_2105_14525.closedNeighborhood_eq_singleton_of_neighborSet_eq_empty`,
  `Papers.arxiv_2105_14525.closedNeighborhood_eq_biUnion_edgeSet`,
  `Papers.arxiv_2105_14525.closedNeighborhood_eq_biUnion_twoSubsetEdges`,
  `Papers.arxiv_2105_14525.closedNeighborhoodMapEquiv`: closed neighborhoods, isolated vs.
  non-isolated edge-union formulas, and the bijection between simple graphs and reflexive symmetric
  set-valued maps `V → Set V`.
- `Papers.arxiv_2105_14525.IsRGWith`,
  `Papers.arxiv_2105_14525.isRegularOfDegree_iff_card_closedNeighborFinset`,
  `Papers.arxiv_2105_14525.regularGraphEquivSingletonToKPlusOneMap`,
  `Papers.arxiv_2105_14525.isRGWith_one_iff_isSRGWith`,
  `Papers.arxiv_2105_14525.IsRGWith.even_of_one`: `k`-regular graphs on `v` vertices, the
  bijection with reflexive symmetric maps from `1`-subsets to `(k + 1)`-subsets, and the identity
  `RG(v, 1) = SRG(v, 1, 0, 0)` with `v` even.
- `Papers.arxiv_2105_14525.isSRGWith_iff_closedNeighborFinset`,
  `Papers.arxiv_2105_14525.card_closedNeighborFinset_inter_of_adj`,
  `Papers.arxiv_2105_14525.card_closedNeighborFinset_inter_of_not_adj`,
  `Papers.arxiv_2105_14525.standard_equation`: closed-neighborhood characterization of strongly
  regular graphs and the integer parameter identity `k * (k - 1 - l) = (v - k - 1) * μ`.
- `Papers.arxiv_2105_14525.neighborhoodDesignBlocks`,
  `Papers.arxiv_2105_14525.isSymmetricBIBD_neighborhoodDesignBlocks`,
  `Papers.arxiv_2105_14525.isTDesign_neighborhoodDesignBlocks`,
  `Papers.arxiv_2105_14525.complete_fin4_isSRGWith_and_not_isTDesign`,
  `Papers.arxiv_2105_14525.cycleFourGraph`: closed-neighborhood symmetric `2`-`(v, k + 1, μ)`
  design theorem for non-complete `SRG(v, k, μ - 2, μ)` graphs (`2 ≤ μ`, `k + 1 < v`), the `K_4`
  counterexample at `k + 1 = v`, and the `C_4` positive witness.

## Source correspondence

- `main.tex` (`arXiv:2105.14525`):
  - Section 2 intro (L82–83): `card_subtype_finset_card_eq`.
  - `` (L89–91): `twoSubsetEdges`, `twoSubsetEdges_def`,
    `mem_twoSubsetEdges_iff`, `pair_mem_twoSubsetEdges_iff`, `simpleGraphEquivTwoSubsets`.
  - `` (L93–95): `singletonSubsetEquiv`,
    `adj_singletonSubsetEquiv_symm_iff`.
  - `` (L97–101): `closedNeighborhood`, `closedNeighborFinset`,
    `card_closedNeighborFinset`, `closedNeighborFinset_sdiff_singleton`.
  - `` (L103–105):
    `closedNeighborhood_eq_singleton_of_neighborSet_eq_empty`,
    `closedNeighborhood_eq_biUnion_edgeSet`, `closedNeighborhood_eq_biUnion_twoSubsetEdges`.
  - `` (L107–109): `closedNeighborhoodMapEquiv`.
  - `` & Remark (L111–117): `IsRGWith`,
    `isRegularOfDegree_iff_card_closedNeighborFinset`, `regularGraphEquivSingletonToKPlusOneMap`.
  - `` & neighborhood characterization (L119–129):
    `isSRGWith_iff_closedNeighborFinset`, `card_closedNeighborFinset_inter_of_adj`,
    `card_closedNeighborFinset_inter_of_not_adj`.
  - `` (L133–138): `standard_equation`.
  - Block design definition & `` (L142–153): `neighborhoodDesignBlocks`,
    `isSymmetricBIBD_neighborhoodDesignBlocks`, `isTDesign_neighborhoodDesignBlocks`.
  - Classical `RG(v, 1) = SRG(v, 1, 0, 0)` in Section 3 (L245–246): `isRGWith_one_iff_isSRGWith`,
    `IsRGWith.even_of_one`, `IsRGWith.card_edgeFinset_of_one`.

## Formalization Notes

- In `` (L151–153), the set of closed neighborhoods
  `B_Γ = {N_Γ(x) | x ∈ V}` of `Γ ∈ SRG(v, k, μ - 2, μ)` requires excluding the complete graph
  `k = v - 1` (i.e. `k + 1 < v`, alongside `2 ≤ μ` so that `μ - 2 ≥ 0`): for `K_4` on `Fin 4` we
  have `K_4 ∈ SRG(4, 3, 2, 4)` with `2 = 4 - 2`, whereas every closed neighborhood equals
  `Finset.univ`, so `#B_{K_4} = 1 ≠ 4` and `B_{K_4}` is not a `2`-`(4, 4, 4)` design (see
  `complete_fin4_isSRGWith_and_not_isTDesign`). Under `2 ≤ μ` and `k + 1 < v`, distinct vertices
  have distinct closed neighborhoods and `B_Γ` is a symmetric `2`-`(v, k + 1, μ)` design (see
  `isSymmetricBIBD_neighborhoodDesignBlocks`).
-/

public section

namespace Papers.arxiv_2105_14525

open scoped Finset

/-! ### 1. Graphs via `2`-element subsets and `1`-element subsets -/

section SubsetsAndEdges

variable {V : Type*}

/-- The cardinality of the type of `s`-element subsets of a `v`-element type `V` equals the
binomial coefficient `v.choose s`. -/
theorem card_subtype_finset_card_eq [Fintype V] {v s : ℕ} (hv : Fintype.card V = v) :
    Fintype.card {S : Finset V // #S = s} = v.choose s := by
  classical
  have heq : Fintype.card {S : Finset V // #S = s} =
      #((Finset.univ : Finset V).powersetCard s) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun S ↦ ?_)
    simp
  rw [heq, Finset.card_powersetCard, Finset.card_univ, hv]

/-- The edge family of a simple graph `G : SimpleGraph V` viewed as a subset of `2`-element finite
subsets of `V`. -/
def twoSubsetEdges (G : SimpleGraph V) : Set (Finset V) :=
  {e : Finset V | #e = 2 ∧ ∀ ⦃x⦄, x ∈ e → ∀ ⦃y⦄, y ∈ e → x ≠ y → G.Adj x y}

lemma twoSubsetEdges_def (G : SimpleGraph V) :
    twoSubsetEdges G =
      {e : Finset V | #e = 2 ∧ ∀ ⦃x⦄, x ∈ e → ∀ ⦃y⦄, y ∈ e → x ≠ y → G.Adj x y} := by
  rfl

lemma mem_twoSubsetEdges_iff {G : SimpleGraph V} {e : Finset V} :
    e ∈ twoSubsetEdges G ↔ #e = 2 ∧ ∀ ⦃x⦄, x ∈ e → ∀ ⦃y⦄, y ∈ e → x ≠ y → G.Adj x y := by rfl

lemma card_of_mem_twoSubsetEdges {G : SimpleGraph V} {e : Finset V}
    (he : e ∈ twoSubsetEdges G) : #e = 2 :=
  (mem_twoSubsetEdges_iff.mp he).1

/-- A `2`-element pair `{x, y}` belongs to `twoSubsetEdges G` if and only if `G.Adj x y`. -/
@[simp, grind =]
theorem pair_mem_twoSubsetEdges_iff [DecidableEq V] {G : SimpleGraph V} {x y : V} :
    ({x, y} : Finset V) ∈ twoSubsetEdges G ↔ G.Adj x y := by
  rw [mem_twoSubsetEdges_iff]
  constructor
  · intro he
    have hne : x ≠ y := by
      rintro rfl
      have hc := he.1
      simp at hc
    exact he.2 (by simp) (by simp) hne
  · intro hadj
    refine ⟨Finset.card_pair hadj.ne, fun u hu v hv huv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (huv rfl).elim

/-- Existential characterization of membership in `twoSubsetEdges G` as unordered pairs `{x, y}` of
adjacent vertices. -/
theorem mem_twoSubsetEdges_iff_exists_pair [DecidableEq V] {G : SimpleGraph V} {e : Finset V} :
    e ∈ twoSubsetEdges G ↔ ∃ x y : V, G.Adj x y ∧ e = {x, y} := by
  constructor
  · intro he
    obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp (card_of_mem_twoSubsetEdges he)
    exact ⟨x, y, pair_mem_twoSubsetEdges_iff.mp he, rfl⟩
  · rintro ⟨x, y, hadj, rfl⟩
    exact pair_mem_twoSubsetEdges_iff.mpr hadj

/-- Simple graphs on `V` correspond bijectively to subsets `E` of the `2`-element subsets of `V`. -/
def simpleGraphEquivTwoSubsets :
    SimpleGraph V ≃ {E : Set (Finset V) // ∀ e ∈ E, #e = 2} where
  toFun G := ⟨twoSubsetEdges G, fun _ he ↦ card_of_mem_twoSubsetEdges he⟩
  invFun E :=
    { Adj x y := x ≠ y ∧ ∃ e ∈ E.1, x ∈ e ∧ y ∈ e
      symm := ⟨fun _ _ ⟨hne, e, he, hx, hy⟩ ↦ ⟨hne.symm, e, he, hy, hx⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  left_inv G := by
    ext x y
    constructor
    · rintro ⟨hne, e, he, hx, hy⟩
      exact (mem_twoSubsetEdges_iff.mp he).2 hx hy hne
    · intro hadj
      classical
      exact ⟨hadj.ne, {x, y}, pair_mem_twoSubsetEdges_iff.mpr hadj, by simp, by simp⟩
  right_inv E := by
    ext e
    simp only [mem_twoSubsetEdges_iff]
    constructor
    · rintro ⟨hc, hadj⟩
      classical
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨_, e', he', hx', hy'⟩ := hadj (by simp) (by simp) hxy
      have hsub : ({x, y} : Finset V) ⊆ e' :=
        Finset.insert_subset_iff.mpr ⟨hx', Finset.singleton_subset_iff.mpr hy'⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [E.2 e' he', hc])
      exact heq ▸ he'
    · intro he
      exact ⟨E.2 e he, fun x hx y hy hxy ↦ ⟨hxy, e, he, hx, hy⟩⟩

@[simp, grind =]
lemma simpleGraphEquivTwoSubsets_apply_coe (G : SimpleGraph V) :
    (simpleGraphEquivTwoSubsets G).1 = twoSubsetEdges G := by
  rfl

@[simp, grind =]
lemma simpleGraphEquivTwoSubsets_symm_adj [DecidableEq V]
    (E : {E : Set (Finset V) // ∀ e ∈ E, #e = 2}) (x y : V) :
    (simpleGraphEquivTwoSubsets.symm E).Adj x y ↔ ({x, y} : Finset V) ∈ E.1 := by
  rw [← pair_mem_twoSubsetEdges_iff, ← simpleGraphEquivTwoSubsets_apply_coe,
    Equiv.apply_symm_apply]

/-- Canonical bijection between vertices `V` and `1`-element subsets `{X : Finset V // #X = 1}`. -/
noncomputable def singletonSubsetEquiv : V ≃ {X : Finset V // #X = 1} where
  toFun x := ⟨{x}, Finset.card_singleton x⟩
  invFun X := (Finset.card_eq_one.mp X.2).choose
  left_inv x :=
    Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton x)).choose_spec.symm
  right_inv X := Subtype.ext (Finset.card_eq_one.mp X.2).choose_spec.symm

@[simp, grind =]
lemma singletonSubsetEquiv_apply_coe (x : V) :
    (singletonSubsetEquiv x : Finset V) = {x} := by
  rfl

@[simp, grind =]
lemma singletonSubsetEquiv_symm_singleton (x : V) :
    singletonSubsetEquiv.symm ⟨{x}, Finset.card_singleton x⟩ = x :=
  singletonSubsetEquiv.symm_apply_apply x

lemma eq_singleton_singletonSubsetEquiv_symm (X : {X : Finset V // #X = 1}) :
    X.1 = {singletonSubsetEquiv.symm X} := by
  have h := congrArg Subtype.val (singletonSubsetEquiv.apply_symm_apply X)
  rw [singletonSubsetEquiv_apply_coe] at h
  exact h.symm

/-- Adjacency expressed purely in terms of `1`-subsets and `2`-subsets: two `1`-subsets `X` and `Y`
correspond to adjacent vertices if and only if their union lies in `twoSubsetEdges G`. -/
theorem adj_singletonSubsetEquiv_symm_iff [DecidableEq V] (G : SimpleGraph V)
    (X Y : {X : Finset V // #X = 1}) :
    G.Adj (singletonSubsetEquiv.symm X) (singletonSubsetEquiv.symm Y) ↔
      X.1 ∪ Y.1 ∈ twoSubsetEdges G := by
  have hunion : X.1 ∪ Y.1 = {singletonSubsetEquiv.symm X, singletonSubsetEquiv.symm Y} := by
    rw [eq_singleton_singletonSubsetEquiv_symm X, eq_singleton_singletonSubsetEquiv_symm Y]
    ext z
    simp
  rw [hunion, pair_mem_twoSubsetEdges_iff]

end SubsetsAndEdges

/-! ### 2. Closed neighborhoods and graph-as-map equivalence -/

section ClosedNeighborhoods

variable {V : Type*}

/-- The closed neighborhood `N_G(x)` of a vertex `x` in `G : SimpleGraph V`, consisting of `x`
together with all neighbors of `x`. -/
def closedNeighborhood (G : SimpleGraph V) (x : V) : Set V :=
  insert x (G.neighborSet x)

lemma closedNeighborhood_def (G : SimpleGraph V) (x : V) :
    closedNeighborhood G x = insert x (G.neighborSet x) := by
  rfl

@[simp, grind =]
lemma mem_closedNeighborhood_iff {G : SimpleGraph V} {x y : V} :
    y ∈ closedNeighborhood G x ↔ y = x ∨ G.Adj x y := by
  simp [closedNeighborhood_def]

lemma self_mem_closedNeighborhood (G : SimpleGraph V) (x : V) :
    x ∈ closedNeighborhood G x :=
  mem_closedNeighborhood_iff.mpr (Or.inl rfl)

lemma mem_closedNeighborhood_comm {G : SimpleGraph V} {x y : V} :
    x ∈ closedNeighborhood G y ↔ y ∈ closedNeighborhood G x := by
  simp [eq_comm, SimpleGraph.adj_comm]

lemma closedNeighborhood_sdiff_singleton (G : SimpleGraph V) (x : V) :
    closedNeighborhood G x \ {x} = G.neighborSet x := by
  ext y
  simp only [Set.mem_sdiff, mem_closedNeighborhood_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h.ne'⟩⟩

/-- For an isolated vertex `x` (`G.neighborSet x = ∅`), the closed neighborhood equals `{x}`. -/
theorem closedNeighborhood_eq_singleton_of_neighborSet_eq_empty {G : SimpleGraph V} {x : V}
    (hx : G.neighborSet x = ∅) : closedNeighborhood G x = {x} := by
  simp [closedNeighborhood_def, hx]

/-- For a non-isolated vertex `x`, the closed neighborhood is the union of all incident edges in
`G.edgeSet`. -/
theorem closedNeighborhood_eq_biUnion_edgeSet {G : SimpleGraph V} {x : V}
    (hx : (G.neighborSet x).Nonempty) :
    closedNeighborhood G x = ⋃ (e ∈ G.edgeSet) (_ : x ∈ e), {y : V | y ∈ e} := by
  obtain ⟨y₀, hy₀⟩ := hx
  ext y
  simp only [mem_closedNeighborhood_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro (hyx | hadj)
    · subst hyx
      exact ⟨s(y, y₀), hy₀, Sym2.mem_mk_left y y₀, Sym2.mem_mk_left y y₀⟩
    · exact ⟨s(x, y), hadj, Sym2.mem_mk_left x y, Sym2.mem_mk_right x y⟩
  · rintro ⟨e, he, hxe, hye⟩
    rcases eq_or_ne y x with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inr he

/-- For a non-isolated vertex `x`, the closed neighborhood is the union of all `2`-element edges in
`twoSubsetEdges G` containing `x`. -/
theorem closedNeighborhood_eq_biUnion_twoSubsetEdges {G : SimpleGraph V} {x : V}
    (hx : (G.neighborSet x).Nonempty) :
    closedNeighborhood G x = ⋃ (e ∈ twoSubsetEdges G) (_ : x ∈ e), (e : Set V) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hx
  ext y
  simp only [mem_closedNeighborhood_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  constructor
  · rintro (hyx | hadj)
    · subst hyx
      exact ⟨{y, y₀}, pair_mem_twoSubsetEdges_iff.mpr hy₀, by simp, by simp⟩
    · exact ⟨{x, y}, pair_mem_twoSubsetEdges_iff.mpr hadj, by simp, by simp⟩
  · rintro ⟨e, he, hxe, hye⟩
    rcases eq_or_ne y x with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ((mem_twoSubsetEdges_iff.mp he).2 hxe hye hne.symm)

/-- Identification of simple graphs on `V` with reflexive symmetric maps `φ : V → Set V` via
`G ↦ closedNeighborhood G`. -/
def closedNeighborhoodMapEquiv :
    SimpleGraph V ≃ {φ : V → Set V // (∀ x, x ∈ φ x) ∧ ∀ x y, x ∈ φ y ↔ y ∈ φ x} where
  toFun G := ⟨closedNeighborhood G, self_mem_closedNeighborhood G,
    fun _ _ ↦ mem_closedNeighborhood_comm⟩
  invFun φ :=
    { Adj x y := x ≠ y ∧ y ∈ φ.1 x
      symm := ⟨fun x y ⟨hne, hyx⟩ ↦ ⟨hne.symm, (φ.2.2 x y).mpr hyx⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  left_inv G := by
    ext x y
    simp only [mem_closedNeighborhood_iff]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne.symm, fun h ↦ ⟨h.ne, Or.inr h⟩⟩
  right_inv φ := by
    ext x y
    simp only [mem_closedNeighborhood_iff]
    exact ⟨fun h ↦ h.elim (fun hyx ↦ hyx ▸ φ.2.1 x) And.right,
      fun hyx ↦ (eq_or_ne y x).imp id fun hne ↦ ⟨hne.symm, hyx⟩⟩

@[simp, grind =]
lemma closedNeighborhoodMapEquiv_apply_coe (G : SimpleGraph V) (x : V) :
    (closedNeighborhoodMapEquiv G).1 x = closedNeighborhood G x := by
  rfl

@[simp, grind =]
lemma closedNeighborhoodMapEquiv_symm_adj
    (φ : {φ : V → Set V // (∀ x, x ∈ φ x) ∧ ∀ x y, x ∈ φ y ↔ y ∈ φ x}) (x y : V) :
    (closedNeighborhoodMapEquiv.symm φ).Adj x y ↔ x ≠ y ∧ y ∈ φ.1 x := by
  rfl

/-- Finite closed neighborhood `N_G(x)` as a `Finset V` on a finite vertex type. -/
def closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : Finset V :=
  insert x (G.neighborFinset x)

lemma closedNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    closedNeighborFinset G x = insert x (G.neighborFinset x) := by
  rfl

@[simp, grind =]
lemma mem_closedNeighborFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} :
    y ∈ closedNeighborFinset G x ↔ y = x ∨ G.Adj x y := by
  simp [closedNeighborFinset_def]

lemma self_mem_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    x ∈ closedNeighborFinset G x :=
  mem_closedNeighborFinset_iff.mpr (Or.inl rfl)

lemma mem_closedNeighborFinset_comm [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} :
    x ∈ closedNeighborFinset G y ↔ y ∈ closedNeighborFinset G x := by
  simp [eq_comm, SimpleGraph.adj_comm]

@[simp, grind =]
lemma coe_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (closedNeighborFinset G x : Set V) = closedNeighborhood G x := by
  ext y
  simp

/-- The cardinality of the closed neighborhood `closedNeighborFinset G x` equals
`G.degree x + 1`. -/
@[simp, grind =]
theorem card_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    #(closedNeighborFinset G x) = G.degree x + 1 := by
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Removing `x` from `closedNeighborFinset G x` recovers the open neighborhood
`G.neighborFinset x`. -/
theorem closedNeighborFinset_sdiff_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    closedNeighborFinset G x \ {x} = G.neighborFinset x := by
  ext y
  simp only [Finset.mem_sdiff, mem_closedNeighborFinset_iff, Finset.mem_singleton,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h.ne'⟩⟩

end ClosedNeighborhoods

/-! ### 3. Regular graphs `RG(v, k)` and `RG(v, 1) = SRG(v, 1, 0, 0)` -/

section RegularGraphs

variable {V : Type*}

/-- A graph `G : SimpleGraph V` lies in `RG(v, k)` (`IsRGWith G v k`) if `V` has `v` vertices and
`G` is `k`-regular. -/
def IsRGWith [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v k : ℕ) : Prop :=
  Fintype.card V = v ∧ G.IsRegularOfDegree k

lemma isRGWith_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v k : ℕ) :
    IsRGWith G v k ↔ Fintype.card V = v ∧ G.IsRegularOfDegree k := by
  rfl

@[simp, grind =]
lemma isRGWith_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ} :
    IsRGWith G v k ↔ Fintype.card V = v ∧ G.IsRegularOfDegree k := by
  rfl

lemma IsRGWith.card [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (h : IsRGWith G v k) : Fintype.card V = v :=
  (isRGWith_iff.mp h).1

lemma IsRGWith.regular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (h : IsRGWith G v k) : G.IsRegularOfDegree k :=
  (isRGWith_iff.mp h).2

/-- A finite simple graph `G` is `k`-regular if and only if every closed neighborhood has
cardinality `k + 1`. -/
theorem isRegularOfDegree_iff_card_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsRegularOfDegree k ↔ ∀ x : V, #(closedNeighborFinset G x) = k + 1 := by
  simp [SimpleGraph.IsRegularOfDegree]

private noncomputable def singletonMapOfRegularGraph [Fintype V] {k : ℕ}
    (G : {G : SimpleGraph V // ∀ [DecidableRel G.Adj], G.IsRegularOfDegree k}) :
    {φ : {X : Finset V // #X = 1} → {K : Finset V // #K = k + 1} //
      (∀ X, X.1 ⊆ (φ X).1) ∧ ∀ X Y, X.1 ⊆ (φ Y).1 ↔ Y.1 ⊆ (φ X).1} := by
  classical
  refine ⟨fun X ↦ ⟨closedNeighborFinset G.1 (singletonSubsetEquiv.symm X), ?_⟩, ?_, ?_⟩
  · rw [card_closedNeighborFinset, G.2 (singletonSubsetEquiv.symm X)]
  · intro X
    rw [eq_singleton_singletonSubsetEquiv_symm X, Finset.singleton_subset_iff]
    exact self_mem_closedNeighborFinset G.1 _
  · intro X Y
    rw [eq_singleton_singletonSubsetEquiv_symm X, eq_singleton_singletonSubsetEquiv_symm Y,
      Finset.singleton_subset_iff, Finset.singleton_subset_iff, mem_closedNeighborFinset_comm]

private lemma mem_singletonMapOfRegularGraph_iff [Fintype V] {k : ℕ}
    (G : {G : SimpleGraph V // ∀ [DecidableRel G.Adj], G.IsRegularOfDegree k})
    (X : {X : Finset V // #X = 1}) (z : V) :
    z ∈ ((singletonMapOfRegularGraph G).1 X).1 ↔
      z ∈ closedNeighborhood G.1 (singletonSubsetEquiv.symm X) := by
  classical
  change z ∈ closedNeighborFinset G.1 (singletonSubsetEquiv.symm X) ↔ _
  rw [← coe_closedNeighborFinset, Finset.mem_coe]

private noncomputable def setMapOfSingletonMap {k : ℕ}
    (φ : {φ : {X : Finset V // #X = 1} → {K : Finset V // #K = k + 1} //
      (∀ X, X.1 ⊆ (φ X).1) ∧ ∀ X Y, X.1 ⊆ (φ Y).1 ↔ Y.1 ⊆ (φ X).1}) :
    {ψ : V → Set V // (∀ x, x ∈ ψ x) ∧ ∀ x y, x ∈ ψ y ↔ y ∈ ψ x} :=
  ⟨fun x ↦ ((φ.1 (singletonSubsetEquiv x)).1 : Set V),
    fun x ↦ by simpa using φ.2.1 (singletonSubsetEquiv x),
    fun x y ↦ by simpa using φ.2.2 (singletonSubsetEquiv x) (singletonSubsetEquiv y)⟩

/-- Equivalence between `k`-regular simple graphs on `V` and reflexive symmetric maps from
`1`-element subsets of `V` to `(k + 1)`-element subsets of `V`. -/
noncomputable def regularGraphEquivSingletonToKPlusOneMap [Fintype V] (k : ℕ) :
    {G : SimpleGraph V // ∀ [DecidableRel G.Adj], G.IsRegularOfDegree k} ≃
      {φ : {X : Finset V // #X = 1} → {K : Finset V // #K = k + 1} //
        (∀ X, X.1 ⊆ (φ X).1) ∧ ∀ X Y, X.1 ⊆ (φ Y).1 ↔ Y.1 ⊆ (φ X).1} where
  toFun := singletonMapOfRegularGraph
  invFun φ := ⟨closedNeighborhoodMapEquiv.symm (setMapOfSingletonMap φ), fun [DecidableRel _] ↦ by
    let _ : DecidableEq V := Classical.decEq V
    rw [isRegularOfDegree_iff_card_closedNeighborFinset]
    intro x
    have hset : closedNeighborhood (closedNeighborhoodMapEquiv.symm (setMapOfSingletonMap φ)) x =
        ((φ.1 (singletonSubsetEquiv x)).1 : Set V) := by
      rw [← closedNeighborhoodMapEquiv_apply_coe, Equiv.apply_symm_apply]
      rfl
    have hfin : closedNeighborFinset (closedNeighborhoodMapEquiv.symm (setMapOfSingletonMap φ)) x =
        (φ.1 (singletonSubsetEquiv x)).1 := by
      rw [← Finset.coe_inj, coe_closedNeighborFinset, hset]
    rw [hfin]
    exact (φ.1 (singletonSubsetEquiv x)).2⟩
  left_inv G := by
    ext x y
    rw [closedNeighborhoodMapEquiv_symm_adj]
    change (x ≠ y ∧ y ∈ ((singletonMapOfRegularGraph G).1 (singletonSubsetEquiv x)).1) ↔ _
    rw [mem_singletonMapOfRegularGraph_iff, singletonSubsetEquiv.symm_apply_apply,
      mem_closedNeighborhood_iff]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne.symm, fun h ↦ ⟨h.ne, Or.inr h⟩⟩
  right_inv φ := by
    ext X z
    rw [mem_singletonMapOfRegularGraph_iff, ← closedNeighborhoodMapEquiv_apply_coe,
      Equiv.apply_symm_apply]
    change z ∈ ((φ.1 (singletonSubsetEquiv (singletonSubsetEquiv.symm X))).1 : Set V) ↔ _
    rw [singletonSubsetEquiv.apply_symm_apply, Finset.mem_coe]

@[simp, grind =]
lemma mem_regularGraphEquivSingletonToKPlusOneMap_iff [Fintype V] {k : ℕ}
    (G : {G : SimpleGraph V // ∀ [DecidableRel G.Adj], G.IsRegularOfDegree k})
    (X : {X : Finset V // #X = 1}) (z : V) :
    z ∈ ((regularGraphEquivSingletonToKPlusOneMap k G).1 X).1 ↔
      z ∈ closedNeighborhood G.1 (singletonSubsetEquiv.symm X) :=
  mem_singletonMapOfRegularGraph_iff G X z

@[simp, grind =]
lemma regularGraphEquivSingletonToKPlusOneMap_symm_adj [Fintype V] {k : ℕ}
    (φ : {φ : {X : Finset V // #X = 1} → {K : Finset V // #K = k + 1} //
      (∀ X, X.1 ⊆ (φ X).1) ∧ ∀ X Y, X.1 ⊆ (φ Y).1 ↔ Y.1 ⊆ (φ X).1})
    (x y : V) :
    ((regularGraphEquivSingletonToKPlusOneMap k).symm φ).1.Adj x y ↔
      x ≠ y ∧ y ∈ (φ.1 (singletonSubsetEquiv x)).1 := by
  rfl

/-- Every `1`-regular graph on `v` vertices has an even number of vertices `v`. -/
theorem IsRGWith.even_of_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ}
    (h : IsRGWith G v 1) : Even v := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hreg : ∑ x : V, G.degree x = v := by
    simp [h.regular.degree_eq, h.card]
  rw [hreg] at hsum
  exact ⟨#G.edgeFinset, by omega⟩

/-- Every `1`-regular graph on `v` vertices is the disjoint union of `v / 2` edges. -/
theorem IsRGWith.card_edgeFinset_of_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : ℕ} (h : IsRGWith G v 1) : #G.edgeFinset = v / 2 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hreg : ∑ x : V, G.degree x = v := by
    simp [h.regular.degree_eq, h.card]
  omega

/-- Classical `RG(v, 1) = SRG(v, 1, 0, 0)`: a graph on `v` vertices is `1`-regular if and only if
it is strongly regular with parameters `(v, 1, 0, 0)`. -/
theorem isRGWith_one_iff_isSRGWith [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℕ) : IsRGWith G v 1 ↔ G.IsSRGWith v 1 0 0 := by
  refine ⟨fun h ↦ ⟨h.card, h.regular, ?_, ?_⟩, fun h ↦ ⟨h.card, h.regular⟩⟩
  · intro x y hadj
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
    rw [SimpleGraph.mem_commonNeighbors] at hz
    have hcard : #(G.neighborFinset x) = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hy : y = w := Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset x y).mpr hadj)
    have hz' : z = w := Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset x z).mpr hz.1)
    have hyz : z = y := hz'.trans hy.symm
    exact G.loopless.irrefl y (hyz ▸ hz.2)
  · intro x y hne _
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
    rw [SimpleGraph.mem_commonNeighbors] at hz
    have hcard : #(G.neighborFinset z) = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular z]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hx : x = w := Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset z x).mpr hz.1.symm)
    have hy : y = w := Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset z y).mpr hz.2.symm)
    exact hne (hx.trans hy.symm)

end RegularGraphs

/-! ### 4. Closed-neighborhood characterization of SRGs and the standard equation -/

section StronglyRegularCharacterization

variable {V : Type*}

/-- Removing `{x, y}` from the intersection of closed neighborhoods recovers the intersection of
open neighborhoods `G.neighborFinset x ∩ G.neighborFinset y`. -/
theorem closedNeighborFinset_inter_sdiff_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    (closedNeighborFinset G x ∩ closedNeighborFinset G y) \ {x, y} =
      G.neighborFinset x ∩ G.neighborFinset y := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_closedNeighborFinset_iff, Finset.mem_insert,
    Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    push Not at hnot
    exact ⟨hx.resolve_left hnot.1, hy.resolve_left hnot.2⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨Or.inr hx, Or.inr hy⟩, ?_⟩
    rintro (rfl | rfl)
    · exact G.loopless.irrefl z hx
    · exact G.loopless.irrefl z hy

/-- Closed-neighborhood characterization of `SimpleGraph.IsSRGWith`: a graph `G` lies in
`SRG(v, k, l, μ)` if and only if `G ∈ RG(v, k)` and for all `x ≠ y`,
`#((closedNeighborFinset G x ∩ closedNeighborFinset G y) \ {x, y})` equals `l` when `G.Adj x y` and
`μ` otherwise. -/
theorem isSRGWith_iff_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v k l μ : ℕ} :
    G.IsSRGWith v k l μ ↔
      IsRGWith G v k ∧
        ∀ x y : V, x ≠ y →
          #((closedNeighborFinset G x ∩ closedNeighborFinset G y) \ {x, y}) =
            if G.Adj x y then l else μ := by
  have hcommon : ∀ x y : V,
      #(G.neighborFinset x ∩ G.neighborFinset y) = Fintype.card (G.commonNeighbors x y) := by
    intro x y
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  constructor
  · intro h
    refine ⟨⟨h.card, h.regular⟩, fun x y hne ↦ ?_⟩
    rw [closedNeighborFinset_inter_sdiff_pair, hcommon]
    split_ifs with hadj
    · exact h.of_adj x y hadj
    · exact h.of_not_adj hne hadj
  · rintro ⟨⟨hcard, hreg⟩, hnbh⟩
    refine ⟨hcard, hreg, fun x y hadj ↦ ?_, fun x y hne hnadj ↦ ?_⟩
    · have hxy := hnbh x y hadj.ne
      rw [closedNeighborFinset_inter_sdiff_pair, hcommon] at hxy
      simpa [hadj] using hxy
    · have hxy := hnbh x y hne
      rw [closedNeighborFinset_inter_sdiff_pair, hcommon] at hxy
      simpa [hnadj] using hxy

/-- In `G ∈ SRG(v, k, l, μ)`, the closed neighborhoods of two adjacent vertices intersect in
`l + 2` vertices (`x`, `y`, and their `l` common neighbors). -/
theorem card_closedNeighborFinset_inter_of_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k l μ : ℕ} (h : G.IsSRGWith v k l μ) {x y : V} (hadj : G.Adj x y) :
    #(closedNeighborFinset G x ∩ closedNeighborFinset G y) = l + 2 := by
  have hsub : ({x, y} : Finset V) ⊆ closedNeighborFinset G x ∩ closedNeighborFinset G y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_inter, mem_closedNeighborFinset_iff]
    rcases hz with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr hadj.symm⟩
    · exact ⟨Or.inr hadj, Or.inl rfl⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hval := ((isSRGWith_iff_closedNeighborFinset G).mp h).2 x y hadj.ne
  simp only [hadj, ↓reduceIte] at hval
  rw [← hcard, hval, Finset.card_pair hadj.ne]

/-- In `G ∈ SRG(v, k, l, μ)`, the closed neighborhoods of two distinct non-adjacent vertices
intersect in `μ` vertices. -/
theorem card_closedNeighborFinset_inter_of_not_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k l μ : ℕ} (h : G.IsSRGWith v k l μ) {x y : V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    #(closedNeighborFinset G x ∩ closedNeighborFinset G y) = μ := by
  have hdisj : Disjoint (closedNeighborFinset G x ∩ closedNeighborFinset G y) {x, y} := by
    rw [Finset.disjoint_right]
    intro z hz hinter
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_inter, mem_closedNeighborFinset_iff] at hinter
    rcases hz with rfl | rfl
    · exact hinter.2.elim hne fun hyx ↦ hnadj hyx.symm
    · exact hinter.1.elim hne.symm hnadj
  have hsdiff := Finset.sdiff_eq_self_of_disjoint hdisj
  have hval := ((isSRGWith_iff_closedNeighborFinset G).mp h).2 x y hne
  rw [hsdiff] at hval
  simpa [hnadj] using hval

private lemma add_one_le_verts_of_isSRGWith [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k l μ : ℕ} (h : G.IsSRGWith v k l μ) (hv : 0 < v) : k + 1 ≤ v := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.card ▸ hv)
  have hlt := G.degree_lt_card_verts x
  rw [h.regular x, h.card] at hlt
  omega

private lemma add_one_le_degree_of_isSRGWith [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k l μ : ℕ} (h : G.IsSRGWith v k l μ) (hv : 0 < v) (hk : 1 ≤ k) : l + 1 ≤ k := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.card ▸ hv)
  have hcard_nbh : 0 < #(G.neighborFinset x) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_nbh
  have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
  have hlt := hadj.card_commonNeighbors_lt_degree
  rw [h.of_adj x y hadj, h.regular x] at hlt
  omega

/-- Standard parameter equation for a strongly regular graph `G ∈ SRG(v, k, l, μ)` on `v > 0`
vertices: `(k : ℤ) * (k - 1 - l) = (v - k - 1) * μ`. -/
theorem standard_equation [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v k l μ : ℕ}
    (h : G.IsSRGWith v k l μ) (hv : 0 < v) :
    (k : ℤ) * ((k : ℤ) - 1 - l) = ((v : ℤ) - k - 1) * μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases le_or_gt v 1 with hv1 | hv2
    · obtain rfl : v = 1 := by omega
      simp
    · obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (h.card ▸ hv2)
      have hnadj : ¬ G.Adj x y := by
        intro hadj
        have hmem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
        have hpos : 0 < #(G.neighborFinset x) := Finset.card_pos.mpr ⟨y, hmem⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular x] at hpos
        omega
      have hμ0 : μ = 0 := by
        have hle := G.card_commonNeighbors_le_degree_left x y
        rw [h.of_not_adj hxy hnadj, h.regular x] at hle
        omega
      simp [hμ0]
  · have hkv : k + 1 ≤ v := add_one_le_verts_of_isSRGWith h hv
    have hlk : l + 1 ≤ k := add_one_le_degree_of_isSRGWith h hv hk
    have hp := SimpleGraph.IsSRGWith.param_eq G h hv
    rw [Nat.sub_sub k l 1, Nat.sub_sub v k 1] at hp
    have hpz := congrArg (Nat.cast (R := ℤ)) hp
    push_cast [Nat.cast_sub hlk, Nat.cast_sub hkv] at hpz
    linarith

end StronglyRegularCharacterization

/-! ### 5. Closed-neighborhood block designs and witnesses -/

section NeighborhoodDesigns

variable {V : Type*}

/-- The family `B_G = {N_G(x) | x ∈ V}` of closed neighborhoods of all vertices of `G`. -/
def neighborhoodDesignBlocks [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image (closedNeighborFinset G)

lemma neighborhoodDesignBlocks_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    neighborhoodDesignBlocks G = Finset.univ.image (closedNeighborFinset G) := by
  rfl

@[simp, grind =]
lemma mem_neighborhoodDesignBlocks_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {β : Finset V} :
    β ∈ neighborhoodDesignBlocks G ↔ ∃ x : V, closedNeighborFinset G x = β := by
  simp [neighborhoodDesignBlocks_def]

/-- In any non-complete strongly regular graph `G ∈ SRG(v, k, μ - 2, μ)` (`2 ≤ μ`, `k + 1 < v`),
distinct vertices have distinct closed neighborhoods. -/
theorem closedNeighborFinset_injective_of_isSRGWith [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k μ : ℕ}
    (h : G.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    Function.Injective (closedNeighborFinset G) := by
  intro x y hxy
  by_contra hne
  have hy_mem : y ∈ closedNeighborFinset G x := hxy ▸ self_mem_closedNeighborFinset G y
  have hadj : G.Adj x y := (mem_closedNeighborFinset_iff.mp hy_mem).resolve_left (Ne.symm hne)
  have hinter_eq : closedNeighborFinset G x ∩ closedNeighborFinset G y =
      closedNeighborFinset G x := by
    rw [hxy, Finset.inter_self]
  have hc1 : #(closedNeighborFinset G x ∩ closedNeighborFinset G y) = k + 1 := by
    rw [hinter_eq, card_closedNeighborFinset, h.regular x]
  have hc2 : #(closedNeighborFinset G x ∩ closedNeighborFinset G y) = μ := by
    rw [card_closedNeighborFinset_inter_of_adj h hadj]
    omega
  have hμ_eq : μ = k + 1 := hc2.symm.trans hc1
  have heq := standard_equation G h (by omega)
  have hsub_eq : ((μ - 2 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hμ_z : (μ : ℤ) = (k : ℤ) + 1 := by omega
  rw [hsub_eq, hμ_z] at heq
  have hpos1 : (0 : ℤ) < (v : ℤ) - k - 1 := by omega
  have hpos2 : (0 : ℤ) < (k : ℤ) + 1 := by omega
  nlinarith

/-- For a non-complete strongly regular graph `G ∈ SRG(v, k, μ - 2, μ)` (`2 ≤ μ`, `k + 1 < v`),
the closed neighborhoods `neighborhoodDesignBlocks G` form a symmetric `2`-`(v, k + 1, μ)` block
design. -/
theorem isSymmetricBIBD_neighborhoodDesignBlocks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k μ : ℕ}
    (h : G.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    (neighborhoodDesignBlocks G).IsSymmetricBIBD v (k + 1) μ := by
  have hinj := closedNeighborFinset_injective_of_isSRGWith h hμ hkv
  rw [Finset.isSymmetricBIBD_iff, Finset.isBIBD_iff]
  refine ⟨⟨h.card, by omega, ?_, ?_⟩, ?_⟩
  · intro β hβ
    obtain ⟨x, rfl⟩ := mem_neighborhoodDesignBlocks_iff.mp hβ
    rw [card_closedNeighborFinset, h.regular x]
  · intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    rw [neighborhoodDesignBlocks_def, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    have hfilter_eq : (Finset.univ : Finset V).filter (fun z ↦ {x, y} ⊆ closedNeighborFinset G z) =
        closedNeighborFinset G x ∩ closedNeighborFinset G y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.mem_inter, mem_closedNeighborFinset_comm]
    rw [hfilter_eq]
    by_cases hadj : G.Adj x y
    · rw [card_closedNeighborFinset_inter_of_adj h hadj]
      omega
    · exact card_closedNeighborFinset_inter_of_not_adj h hxy hadj
  · rw [neighborhoodDesignBlocks_def, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, h.card]

/-- Corollary: `neighborhoodDesignBlocks G` is a `2`-`(v, k + 1, μ)` design whenever
`G ∈ SRG(v, k, μ - 2, μ)` satisfies `2 ≤ μ` and `k + 1 < v`. -/
theorem isTDesign_neighborhoodDesignBlocks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k μ : ℕ}
    (h : G.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    (neighborhoodDesignBlocks G).IsTDesign 2 v (k + 1) μ :=
  (isSymmetricBIBD_neighborhoodDesignBlocks G h hμ hkv).isTDesign

/-- Counterexample at `k + 1 = v`: the complete graph `K_4` on `Fin 4` satisfies
`IsSRGWith 4 3 (4 - 2) 4` with `2 ≤ 4`, yet `neighborhoodDesignBlocks K_4` has only `1` block and
is neither a `2`-`(4, 4, 4)` design nor a symmetric `(4, 4, 4)`-BIBD. -/
theorem complete_fin4_isSRGWith_and_not_isTDesign :
    (⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 (4 - 2) 4 ∧
      #(neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))) = 1 ∧
      ¬ (neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))).IsTDesign 2 4 4 4 ∧
      ¬ (neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))).IsSymmetricBIBD 4 4 4 := by
  have hsrg : (⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 (4 - 2) 4 :=
    SimpleGraph.IsSRGWith.top (V := Fin 4) (μ := 4)
  have hnbh : ∀ x : Fin 4, closedNeighborFinset (⊤ : SimpleGraph (Fin 4)) x = Finset.univ := by
    intro x
    ext y
    simp only [mem_closedNeighborFinset_iff, SimpleGraph.top_adj, Finset.mem_univ, iff_true]
    exact (eq_or_ne y x).imp_right Ne.symm
  have hblocks : neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4)) = {Finset.univ} := by
    ext β
    simp [hnbh, eq_comm]
  have hcard : #(neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))) = 1 := by
    rw [hblocks, Finset.card_singleton]
  have hnot_tdes : ¬ (neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))).IsTDesign 2 4 4 4 := by
    intro hd
    have hmul := hd.card_mul_choose_eq
    rw [hcard] at hmul
    revert hmul
    decide
  exact ⟨hsrg, hcard, hnot_tdes, fun hsym ↦ hnot_tdes hsym.isTDesign⟩

/-- The `4`-cycle graph `C_4` on `Fin 4` (`K_4` minus the two diagonal edges `{0, 2}` and
`{1, 3}`). -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ x - y ≠ 2
  symm := ⟨fun x y ⟨hne, hdiff⟩ ↦ ⟨hne.symm, by
    intro hyx
    apply hdiff
    revert x y hyx
    decide⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma cycleFourGraph_adj_def (x y : Fin 4) :
    cycleFourGraph.Adj x y ↔ x ≠ y ∧ x - y ≠ 2 := by
  rfl

@[simp, grind =]
lemma cycleFourGraph_adj {x y : Fin 4} :
    cycleFourGraph.Adj x y ↔ x ≠ y ∧ x - y ≠ 2 := by
  rfl

/-- Decidable adjacency on `cycleFourGraph`. -/
instance instDecidableRelCycleFourGraphAdj : DecidableRel cycleFourGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ x - y ≠ 2))

/-- The `4`-cycle `cycleFourGraph` is a strongly regular graph in `SRG(4, 2, 0, 2)`, matching
`SRG(v, k, μ - 2, μ)` with `(v, k, μ) = (4, 2, 2)`. -/
theorem cycleFourGraph_isSRGWith : cycleFourGraph.IsSRGWith 4 2 (2 - 2) 2 where
  card := Fintype.card_fin 4
  regular := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    revert x
    decide
  of_adj := by
    intro x y hadj
    revert x y hadj
    decide
  of_not_adj := by
    intro x y hne hnadj
    revert x y hne hnadj
    decide

/-- Intended-domain joint witness: `cycleFourGraph` satisfies all hypotheses of
`isSymmetricBIBD_neighborhoodDesignBlocks` (`2 ≤ 2` and `2 + 1 < 4`), yielding a symmetric
`2`-`(4, 3, 2)` neighborhood block design on `Fin 4`. -/
theorem isSymmetricBIBD_neighborhoodDesignBlocks_cycleFourGraph :
    (neighborhoodDesignBlocks cycleFourGraph).IsSymmetricBIBD 4 (2 + 1) 2 :=
  isSymmetricBIBD_neighborhoodDesignBlocks cycleFourGraph cycleFourGraph_isSRGWith
    (by decide) (by decide)

end NeighborhoodDesigns

end Papers.arxiv_2105_14525
