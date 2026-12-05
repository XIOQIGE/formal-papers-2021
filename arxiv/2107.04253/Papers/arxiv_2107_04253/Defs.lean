module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.ConflictColoring
public import Papers.arxiv_2107_04253.Parameters

/-!
# Wasteful Colouring Combinatorial State, Parameters, and Truncation (`arXiv:2107.04253v1`)

Defines partial list colourings, edge-conflict neighbourhoods, pair and total conflict counts
(`NSet`, `tParam`, `tTotal`), the consistency invariants (`IsPartialConflictColoring`,
`SatisfiesPropertyP`, `NoDuplicateConstraints`), and initial high-conflict colour truncation
establishing Property `P(0)` for Aliaj and Molloy (`arXiv:2107.04253v1`).

## Main declarations

- **Partial states, constraints, and neighbourhoods**: `PartialListColoring`, `hasConstraint`,
  `pairConflictDegree`, `conflictDegree`, `neighborFinset`, `uncolNeighbors`.
- **Constraint sets and parameters**: `NSet`, `tParam`, `tTotal`, `tTotal_eq_card_sigma`,
  `tParam_le_pairConflictDegree`, `tParam_le_conflictDegree`, `tParam_le_rpow_half_sub_beta`.
- **Invariants and Property `P(i)`**: `IsPartialConflictColoring`, `SatisfiesPropertyP`,
  `NoDuplicateConstraints`.
- **Initial truncation and `P(0)`**: `initialPartial`, `modifiedLists`, `modifiedState`,
  `truncation_bad_colors_card_le`, `card_sdiff_modifiedLists_le`,
  `isPartialConflictColoring_modifiedState`, `satisfiesPropertyP_zero_modifiedState`.

## Source correspondence

- `arXiv:2107.04253v1`, ``: `pairConflictDegree`,
  `conflictDegree`.
- `arXiv:2107.04253v1`, ``: `PartialListColoring`, `hasConstraint`,
  `neighborFinset`, `uncolNeighbors`, `NSet`, `tParam`, `tTotal`, `tTotal_eq_card_sigma`.
- `arXiv:2107.04253v1`, ``: `tParam_le_pairConflictDegree`,
  `tParam_le_conflictDegree`, `tParam_le_rpow_half_sub_beta`.
- `arXiv:2107.04253v1`, ``, ``: `NoDuplicateConstraints`,
  `IsPartialConflictColoring`, `SatisfiesPropertyP`.
- `arXiv:2107.04253v1`, ``, ``: `initialPartial`,
  `modifiedLists`, `modifiedState`, `truncation_bad_colors_card_le`, `card_sdiff_modifiedLists_le`,
  `isPartialConflictColoring_modifiedState`, `satisfiesPropertyP_zero_modifiedState`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_04253

open Set Finset Graph
open scoped Graph

/-! ### 1. Partial List Colorings, Constraints, and Neighborhoods -/

/-- A partial list coloring of a vertex type `V`, recording an optional assigned color `color v`
and a finset `lists v` of remaining available colors at each vertex `v`. -/
@[ext]
structure PartialListColoring (V : Type*) where
  /-- The color assigned to a vertex, or `none` if the vertex is still uncolored. -/
  color : V → Option ℕ
  /-- The finset of candidate colors currently available at a vertex. -/
  lists : V → Finset ℕ

section ConstraintsAndNeighbors

variable {α β : Type*} {G : Graph α β}

/-- Two vertices `v, u : V(G)` are constrained by `(c, c')` under `(o, τ)` when some actual edge
between `v` and `u` forbids `c` at `v` simultaneously with `c'` at `u`. -/
def hasConstraint (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v u : V(G)) (c c' : ℕ) : Prop :=
  ∃ e : E(G), (o.tail e = v ∧ o.head e = u ∧ τ e = (c, c')) ∨
    (o.tail e = u ∧ o.head e = v ∧ τ e = (c', c))

lemma hasConstraint_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c c' : ℕ) :
    hasConstraint o τ v u c c' =
      ∃ e : E(G), (o.tail e = v ∧ o.head e = u ∧ τ e = (c, c')) ∨
        (o.tail e = u ∧ o.head e = v ∧ τ e = (c', c)) := rfl

@[simp, grind =]
theorem hasConstraint_iff {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c c' : ℕ} :
    hasConstraint o τ v u c c' ↔
      ∃ e : E(G), (o.tail e = v ∧ o.head e = u ∧ τ e = (c, c')) ∨
        (o.tail e = u ∧ o.head e = v ∧ τ e = (c', c)) := .rfl

/-- Symmetry of `hasConstraint` under swapping endpoints and colors. -/
theorem hasConstraint_comm {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c c' : ℕ} :
    hasConstraint o τ v u c c' ↔ hasConstraint o τ u v c' c := by
  simp only [hasConstraint_iff]
  exact exists_congr fun _ ↦ or_comm

/-- A constraint between `v` and `u` implies `v` and `u` are adjacent in `G`. -/
theorem hasConstraint.adj {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c c' : ℕ}
    (h : hasConstraint o τ v u c c') : G.Adj v.1 u.1 := by
  obtain ⟨e, ⟨ht, hh, _⟩ | ⟨ht, hh, _⟩⟩ := h
  · simpa [ht, hh] using (o.isLink e).adj
  · simpa [ht, hh] using (o.isLink e).symm.adj

/-- In a loopless multigraph, constrained endpoints are distinct. -/
theorem hasConstraint.ne [G.Loopless] {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {v u : V(G)} {c c' : ℕ} (h : hasConstraint o τ v u c c') : v ≠ u :=
  fun heq ↦ h.adj.ne (congrArg Subtype.val heq)

/-- The pair conflict degree `d(τ, c, u, v)` (``), recalled
from `Graph.Orientation.pairConflictDegree`. -/
noncomputable abbrev pairConflictDegree (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (c : ℕ) (u v : V(G)) : ℕ :=
  o.pairConflictDegree τ c u v

/-- The conflict degree `D(τ)` (``), recalled from
`Graph.Orientation.conflictDegree`. -/
noncomputable abbrev conflictDegree (o : G.Orientation) (τ : E(G) → ℕ × ℕ) : ℕ :=
  o.conflictDegree τ

/-- The finset of neighbors of `v : V(G)` in a multigraph with finitely many vertices. -/
noncomputable def neighborFinset (G : Graph α β) [Finite V(G)] (v : V(G)) : Finset V(G) :=
  (Set.toFinite {u : V(G) | G.Adj v.1 u.1}).toFinset

lemma neighborFinset_def (G : Graph α β) [Finite V(G)] (v : V(G)) :
    neighborFinset G v = (Set.toFinite {u : V(G) | G.Adj v.1 u.1}).toFinset := rfl

@[simp, grind =]
theorem mem_neighborFinset {G : Graph α β} [Finite V(G)] {v u : V(G)} :
    u ∈ neighborFinset G v ↔ G.Adj v.1 u.1 := by
  simp [neighborFinset_def]

/-- No vertex of a loopless multigraph lies in its own `neighborFinset`. -/
theorem not_mem_neighborFinset_self [G.Loopless] [Finite V(G)] (v : V(G)) :
    v ∉ neighborFinset G v := fun h ↦ G.not_adj_self v.1 (mem_neighborFinset.mp h)

/-- Membership in `neighborFinset` is symmetric. -/
theorem mem_neighborFinset_comm [Finite V(G)] {v u : V(G)} :
    u ∈ neighborFinset G v ↔ v ∈ neighborFinset G u := by
  simp only [mem_neighborFinset, G.adj_comm]

/-- In a finite loopless multigraph, `(neighborFinset G v).card ≤ G.degree v.1`. -/
theorem card_neighborFinset_le_degree [G.Loopless] [Finite V(G)] [Finite E(G)] (v : V(G)) :
    (neighborFinset G v).card ≤ G.degree v.1 := by
  classical
  rcases (neighborFinset G v).eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · simp [hemp]
  · rw [G.degree_eq_incidenceCount, G.incidenceCount_def, ← Set.ncard_coe_finset]
    have hlink : ∀ u ∈ (↑(neighborFinset G v) : Set V(G)), ∃ e : β, G.IsLink e v.1 u.1 :=
      fun u hu ↦ mem_neighborFinset.mp hu
    let b₀ : β := Classical.choose (hlink u₀ (Finset.mem_coe.mpr hu₀))
    let f : V(G) → β := fun u ↦
      if hu : u ∈ (↑(neighborFinset G v) : Set V(G)) then Classical.choose (hlink u hu) else b₀
    refine Set.ncard_le_ncard_of_injOn f (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hfeq ↦ ?_)
      (G.finite_incidenceSet v.1)
    · simp only [f, hu, ↓reduceDIte]
      exact ⟨u.1, Classical.choose_spec (hlink u hu)⟩
    · simp only [f, hu₁, hu₂, ↓reduceDIte] at hfeq
      have h1 := Classical.choose_spec (hlink u₁ hu₁)
      have h2 := Classical.choose_spec (hlink u₂ hu₂)
      exact Subtype.ext (h1.right_unique (hfeq ▸ h2))

/-- In a finite loopless multigraph, `(neighborFinset G v).card ≤ G.maxDegree`. -/
theorem card_neighborFinset_le_maxDegree [G.Loopless] [Finite V(G)] [Finite E(G)] (v : V(G)) :
    (neighborFinset G v).card ≤ G.maxDegree :=
  (card_neighborFinset_le_degree v).trans (G.degree_le_maxDegree v.1)

/-- The finset of uncolored neighbors of `v : V(G)` under `S`. -/
noncomputable def uncolNeighbors (G : Graph α β) [Finite V(G)]
    (S : PartialListColoring V(G)) (v : V(G)) : Finset V(G) :=
  (Set.toFinite {u : V(G) | G.Adj v.1 u.1 ∧ S.color u = none}).toFinset

lemma uncolNeighbors_def (G : Graph α β) [Finite V(G)]
    (S : PartialListColoring V(G)) (v : V(G)) :
    uncolNeighbors G S v =
      (Set.toFinite {u : V(G) | G.Adj v.1 u.1 ∧ S.color u = none}).toFinset := rfl

@[simp, grind =]
theorem mem_uncolNeighbors {G : Graph α β} [Finite V(G)]
    {S : PartialListColoring V(G)} {v u : V(G)} :
    u ∈ uncolNeighbors G S v ↔ G.Adj v.1 u.1 ∧ S.color u = none := by
  simp [uncolNeighbors_def]

/-- Every uncolored neighbor of `v` belongs to `neighborFinset G v`. -/
theorem uncolNeighbors_subset_neighborFinset [Finite V(G)]
    (S : PartialListColoring V(G)) (v : V(G)) :
    uncolNeighbors G S v ⊆ neighborFinset G v :=
  fun _ hu ↦ mem_neighborFinset.mpr (mem_uncolNeighbors.mp hu).1

end ConstraintsAndNeighbors

/-! ### 2. Conflict-Pair Sets `NSet`, Parameters `tParam` and `tTotal`, and Conflict Bounds -/

section Parameters

variable {α β : Type*} {G : Graph α β}

/-- The set `N(v, u, c)` of constraint pairs `(c, c')` between `v` and an uncolored neighbor `u`
with `c'` remaining in `S.lists u`. -/
noncomputable def NSet (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) : Finset (ℕ × ℕ) :=
  @ite (Finset (ℕ × ℕ)) (G.Adj v.1 u.1 ∧ S.color u = none) (Classical.propDecidable _)
    ((@Finset.filter ℕ (fun c' ↦ hasConstraint o τ v u c c')
      (fun _ ↦ Classical.propDecidable _) (S.lists u)).image (fun c' ↦ (c, c')))
    ∅

lemma NSet_def (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v u : V(G)) (c : ℕ) :
    NSet S o τ v u c =
      @ite (Finset (ℕ × ℕ)) (G.Adj v.1 u.1 ∧ S.color u = none) (Classical.propDecidable _)
        ((@Finset.filter ℕ (fun c' ↦ hasConstraint o τ v u c c')
          (fun _ ↦ Classical.propDecidable _) (S.lists u)).image (fun c' ↦ (c, c')))
        ∅ := rfl

@[simp, grind =]
theorem mem_NSet_iff {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {v u : V(G)} {c : ℕ} {p : ℕ × ℕ} :
    p ∈ NSet S o τ v u c ↔
      G.Adj v.1 u.1 ∧ S.color u = none ∧ p.1 = c ∧ p.2 ∈ S.lists u ∧
        hasConstraint o τ v u c p.2 := by
  classical
  rw [NSet_def]
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨c', ⟨hc'L, hc'⟩, rfl⟩
      exact ⟨h.1, h.2, rfl, hc'L, hc'⟩
    · rintro ⟨_, _, hp1, hp2L, hp2c⟩
      exact ⟨p.2, ⟨hp2L, hp2c⟩, Prod.ext hp1.symm rfl⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun h1 h2 _ _ _ ↦ h ⟨h1, h2⟩

/-- `NSet` is empty unless `u` is an uncolored neighbor of `v`. -/
theorem NSet_eq_empty_of_not {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : ¬ (G.Adj v.1 u.1 ∧ S.color u = none)) :
    NSet S o τ v u c = ∅ := by
  ext p
  simp only [mem_NSet_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun h1 h2 _ _ _ ↦ h ⟨h1, h2⟩

/-- `NSet` is empty when `v` and `u` are not adjacent. -/
theorem NSet_eq_empty_of_not_adj {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : ¬ G.Adj v.1 u.1) :
    NSet S o τ v u c = ∅ :=
  NSet_eq_empty_of_not fun hadj ↦ h hadj.1

/-- `NSet` is empty when `u` is already colored. -/
theorem NSet_eq_empty_of_color_ne_none {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : S.color u ≠ none) :
    NSet S o τ v u c = ∅ :=
  NSet_eq_empty_of_not fun huncol ↦ h huncol.2

/-- Explicit filter-image expression for `NSet` when `u` is an uncolored neighbor of `v`. -/
theorem NSet_eq_image_filter (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    [DecidablePred fun c' ↦ hasConstraint o τ v u c c']
    (hadj : G.Adj v.1 u.1) (huncol : S.color u = none) :
    NSet S o τ v u c = ((S.lists u).filter fun c' ↦ hasConstraint o τ v u c c').image
      (fun c' ↦ (c, c')) := by
  ext p
  simp only [mem_NSet_iff, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hp1, hp2L, hp2c⟩
    exact ⟨p.2, ⟨hp2L, hp2c⟩, Prod.ext hp1.symm rfl⟩
  · rintro ⟨c', ⟨hc'L, hc'c⟩, rfl⟩
    exact ⟨hadj, huncol, rfl, hc'L, hc'c⟩

/-- Shrinking lists and coloring more vertices can only shrink `NSet`. -/
theorem NSet_subset_of_lists_subset {S S' : PartialListColoring V(G)} (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    (huncol : S'.color u = none → S.color u = none)
    (hsub : S'.color u = none → S'.lists u ⊆ S.lists u) :
    NSet S' o τ v u c ⊆ NSet S o τ v u c := fun p hp ↦ by
  rw [mem_NSet_iff] at hp ⊢
  exact ⟨hp.1, huncol hp.2.1, hp.2.2.1, hsub hp.2.1 hp.2.2.2.1, hp.2.2.2.2⟩

/-- The pair-conflict count `t(v, u, c) = |N(v, u, c)|` at state `S`. -/
noncomputable def tParam (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) : ℕ :=
  (NSet S o τ v u c).card

lemma tParam_def (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v u : V(G)) (c : ℕ) :
    tParam S o τ v u c = (NSet S o τ v u c).card := rfl

/-- `tParam` vanishes unless `u` is an uncolored neighbor of `v`. -/
theorem tParam_eq_zero_of_not {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : ¬ (G.Adj v.1 u.1 ∧ S.color u = none)) :
    tParam S o τ v u c = 0 := by
  rw [tParam_def, NSet_eq_empty_of_not h, Finset.card_empty]

/-- `tParam` vanishes when `v` and `u` are not adjacent. -/
theorem tParam_eq_zero_of_not_adj {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : ¬ G.Adj v.1 u.1) :
    tParam S o τ v u c = 0 :=
  tParam_eq_zero_of_not fun hadj ↦ h hadj.1

/-- `tParam` vanishes when `u` is already colored. -/
theorem tParam_eq_zero_of_color_ne_none {S : PartialListColoring V(G)} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ} (h : S.color u ≠ none) :
    tParam S o τ v u c = 0 :=
  tParam_eq_zero_of_not fun huncol ↦ h huncol.2

/-- Filter-cardinality formula for `tParam` when `u` is an uncolored neighbor of `v`. -/
theorem tParam_eq_card_filter (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    [DecidablePred fun c' ↦ hasConstraint o τ v u c c']
    (hadj : G.Adj v.1 u.1) (huncol : S.color u = none) :
    tParam S o τ v u c = ((S.lists u).filter fun c' ↦ hasConstraint o τ v u c c').card := by
  rw [tParam_def, NSet_eq_image_filter S o τ v u c hadj huncol,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]

/-- `Set.ncard` characterization of `tParam` when `u` is an uncolored neighbor of `v`. -/
theorem tParam_eq_ncard (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    (hadj : G.Adj v.1 u.1) (huncol : S.color u = none) :
    tParam S o τ v u c =
      ({c' : ℕ | c' ∈ S.lists u ∧ hasConstraint o τ v u c c'} : Set ℕ).ncard := by
  classical
  rw [tParam_eq_card_filter S o τ v u c hadj huncol, ← Set.ncard_coe_finset]
  congr 1; ext c'; simp

/-- Monotonicity of `tParam` under coloring more vertices and shrinking lists. -/
theorem tParam_le_of_lists_subset {S S' : PartialListColoring V(G)} (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    (huncol : S'.color u = none → S.color u = none)
    (hsub : S'.color u = none → S'.lists u ⊆ S.lists u) :
    tParam S' o τ v u c ≤ tParam S o τ v u c :=
  Finset.card_le_card (NSet_subset_of_lists_subset o τ v u c huncol hsub)

/-- Every `tParam S o τ v u c` is bounded above by the pair conflict degree
`o.pairConflictDegree τ c v u`. -/
theorem tParam_le_pairConflictDegree [Finite E(G)] (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) :
    tParam S o τ v u c ≤ o.pairConflictDegree τ c v u := by
  classical
  rcases (NSet S o τ v u c).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · simp [tParam_def, hemp]
  · rw [tParam_def, o.pairConflictDegree_def, ← Set.ncard_coe_finset]
    let A : Set E(G) := {e : E(G) | (o.tail e = v ∧ o.head e = u ∧ (τ e).1 = c) ∨
      (o.tail e = u ∧ o.head e = v ∧ (τ e).2 = c)}
    have hex : ∀ p ∈ (↑(NSet S o τ v u c) : Set (ℕ × ℕ)),
        ∃ e : E(G), (o.tail e = v ∧ o.head e = u ∧ τ e = (c, p.2)) ∨
          (o.tail e = u ∧ o.head e = v ∧ τ e = (p.2, c)) := fun p hp ↦ by
      rw [Finset.mem_coe, mem_NSet_iff] at hp
      exact hp.2.2.2.2
    let e₀ : E(G) := Classical.choose (hex p₀ (Finset.mem_coe.mpr hp₀))
    let f : ℕ × ℕ → E(G) := fun p ↦
      if hp : p ∈ (↑(NSet S o τ v u c) : Set (ℕ × ℕ)) then Classical.choose (hex p hp)
      else e₀
    have hf_mem : ∀ p (hp : p ∈ (↑(NSet S o τ v u c) : Set (ℕ × ℕ))),
        (o.tail (f p) = v ∧ o.head (f p) = u ∧ τ (f p) = (c, p.2)) ∨
          (o.tail (f p) = u ∧ o.head (f p) = v ∧ τ (f p) = (p.2, c)) := by
      intro p hp
      simp only [f, hp, ↓reduceDIte]
      exact Classical.choose_spec (hex p hp)
    refine Set.ncard_le_ncard_of_injOn f (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hfeq ↦ ?_)
      (Set.toFinite A)
    · rcases hf_mem p hp with ⟨ht, hh, hτ⟩ | ⟨ht, hh, hτ⟩
      · exact .inl ⟨ht, hh, congrArg Prod.fst hτ⟩
      · exact .inr ⟨ht, hh, congrArg Prod.snd hτ⟩
    · have hp₁' := (mem_NSet_iff.mp (Finset.mem_coe.mp hp₁)).2.2.1
      have hp₂' := (mem_NSet_iff.mp (Finset.mem_coe.mp hp₂)).2.2.1
      have h1 := hf_mem p₁ hp₁
      have h2 := hf_mem p₂ hp₂
      rw [← hfeq] at h2
      have hsnd : p₁.2 = p₂.2 := by
        rcases h1 with ⟨_, _, hτ₁⟩ | ⟨_, _, hτ₁⟩ <;> rcases h2 with ⟨_, _, hτ₂⟩ | ⟨_, _, hτ₂⟩
        · exact (Prod.mk.inj (hτ₁.symm.trans hτ₂)).2
        · have heq := Prod.mk.inj (hτ₁.symm.trans hτ₂)
          exact heq.2.trans heq.1
        · have heq := Prod.mk.inj (hτ₁.symm.trans hτ₂)
          exact heq.1.trans heq.2
        · exact (Prod.mk.inj (hτ₁.symm.trans hτ₂)).1
      exact Prod.ext (hp₁'.trans hp₂'.symm) hsnd

/-- Every `tParam S o τ v u c` is bounded above by the conflict degree `o.conflictDegree τ`. -/
theorem tParam_le_conflictDegree [Finite E(G)] (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) :
    tParam S o τ v u c ≤ o.conflictDegree τ :=
  (tParam_le_pairConflictDegree S o τ v u c).trans
    (o.pairConflictDegree_le_conflictDegree τ c v u)

/-- When `o.conflictDegree τ ≤ dBound ε Δ` and `thresh ε Δ ≤ x`, every `tParam S o τ v u c` is at
most `x ^ (1 / 2 - beta ε)`. -/
theorem tParam_le_rpow_half_sub_beta [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : 2 ≤ Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) (S : PartialListColoring V(G))
    (v u : V(G)) (c : ℕ) {x : ℝ} (hx : thresh ε Δ ≤ x) :
    (tParam S o τ v u c : ℝ) ≤ x ^ (1 / 2 - beta ε) := by
  have h1 : (tParam S o τ v u c : ℝ) ≤ (o.conflictDegree τ : ℝ) := by
    exact_mod_cast tParam_le_conflictDegree S o τ v u c
  exact h1.trans (hD.trans (dBound_le_rpow_half_sub_beta hε hΔ hx))

/-- The total conflict count `t(v, c) = ∑ u ∈ N(v), t(v, u, c)` at state `S`. -/
noncomputable def tTotal [Finite V(G)] (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) : ℕ :=
  ∑ u ∈ neighborFinset G v, tParam S o τ v u c

lemma tTotal_def [Finite V(G)] (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    tTotal S o τ v c = ∑ u ∈ neighborFinset G v, tParam S o τ v u c := rfl

/-- `tTotal S o τ v c` equals the cardinality of the disjoint union `N(v, c)` over all
neighbors `u` of `v`. -/
theorem tTotal_eq_card_sigma [Finite V(G)] (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    tTotal S o τ v c = ((neighborFinset G v).sigma fun u ↦ NSet S o τ v u c).card := by
  rw [tTotal_def, Finset.card_sigma]
  simp_rw [tParam_def]

/-- `tTotal S o τ v c` equals the sum of `tParam S o τ v u c` over uncolored neighbors `u` of
`v`. -/
theorem tTotal_eq_sum_uncolNeighbors [Finite V(G)] (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    tTotal S o τ v c = ∑ u ∈ uncolNeighbors G S v, tParam S o τ v u c := by
  rw [tTotal_def, ← Finset.sum_subset (uncolNeighbors_subset_neighborFinset S v)]
  intro u hu hn
  have huncol : S.color u ≠ none := fun h ↦
    hn (mem_uncolNeighbors.mpr ⟨mem_neighborFinset.mp hu, h⟩)
  exact tParam_eq_zero_of_color_ne_none huncol

/-- Monotonicity of `tTotal` under coloring more vertices and shrinking lists. -/
theorem tTotal_le_of_lists_subset [Finite V(G)] {S S' : PartialListColoring V(G)}
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (huncol : ∀ u : V(G), S'.color u = none → S.color u = none)
    (hsub : ∀ u : V(G), S'.color u = none → S'.lists u ⊆ S.lists u) :
    tTotal S' o τ v c ≤ tTotal S o τ v c := by
  rw [tTotal_def, tTotal_def]
  exact Finset.sum_le_sum fun u _ ↦ tParam_le_of_lists_subset o τ v u c (huncol u) (hsub u)

/-- Summing `tTotal S o τ v c` over any finite color set `C` is at most `G.degree v.1`. -/
theorem sum_tTotal_le_degree [G.Loopless] [Finite V(G)] [Finite E(G)]
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (C : Finset ℕ) :
    ∑ c ∈ C, tTotal S o τ v c ≤ G.degree v.1 := by
  calc ∑ c ∈ C, tTotal S o τ v c
      = ∑ c ∈ C, ∑ u ∈ neighborFinset G v, tParam S o τ v u c := by simp_rw [tTotal_def]
    _ ≤ ∑ c ∈ C, ∑ u ∈ neighborFinset G v, o.pairConflictDegree τ c v u :=
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun u _ ↦
          tParam_le_pairConflictDegree S o τ v u c
    _ = ∑ u ∈ neighborFinset G v, ∑ c ∈ C, o.pairConflictDegree τ c v u := Finset.sum_comm
    _ ≤ G.degree v.1 := o.sum_sum_pairConflictDegree_le_degree τ v (neighborFinset G v) C

/-- Summing `tTotal S o τ v c` over any finite color set `C` is at most `G.maxDegree`. -/
theorem sum_tTotal_le_maxDegree [G.Loopless] [Finite V(G)] [Finite E(G)]
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (C : Finset ℕ) :
    ∑ c ∈ C, tTotal S o τ v c ≤ G.maxDegree :=
  (sum_tTotal_le_degree S o τ v C).trans (G.degree_le_maxDegree v.1)

end Parameters

/-! ### 3. Partial Conflict Colorings, Property `P(i)`, and Deduplication Predicate -/

section Invariants

variable {α β : Type*} {G : Graph α β}

/-- Consistency invariant for a partial list coloring `S` relative to `(o, τ, Linit)`:
(1) colored vertices take colors in `Linit`,
(2) uncolored vertices keep sublists of `Linit`,
(3) no edge conflicts between two colored endpoints, and
(4)–(5) no edge conflicts between a colored endpoint and any color remaining in an uncolored
endpoint's list. -/
def IsPartialConflictColoring (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (Linit : V(G) → Finset ℕ) (S : PartialListColoring V(G)) : Prop :=
  (∀ (v : V(G)) (c : ℕ), S.color v = some c → c ∈ Linit v) ∧
  (∀ v : V(G), S.color v = none → S.lists v ⊆ Linit v) ∧
  (∀ (e : E(G)) (c₁ c₂ : ℕ),
    S.color (o.tail e) = some c₁ → S.color (o.head e) = some c₂ → τ e ≠ (c₁, c₂)) ∧
  (∀ (e : E(G)) (c₁ c₂ : ℕ),
    S.color (o.tail e) = some c₁ → S.color (o.head e) = none →
      c₂ ∈ S.lists (o.head e) → τ e ≠ (c₁, c₂)) ∧
  (∀ (e : E(G)) (c₁ c₂ : ℕ),
    S.color (o.tail e) = none → S.color (o.head e) = some c₂ →
      c₁ ∈ S.lists (o.tail e) → τ e ≠ (c₁, c₂))

lemma isPartialConflictColoring_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (Linit : V(G) → Finset ℕ) (S : PartialListColoring V(G)) :
    IsPartialConflictColoring o τ Linit S =
      ((∀ (v : V(G)) (c : ℕ), S.color v = some c → c ∈ Linit v) ∧
      (∀ v : V(G), S.color v = none → S.lists v ⊆ Linit v) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = some c₁ → S.color (o.head e) = some c₂ → τ e ≠ (c₁, c₂)) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = some c₁ → S.color (o.head e) = none →
          c₂ ∈ S.lists (o.head e) → τ e ≠ (c₁, c₂)) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = none → S.color (o.head e) = some c₂ →
          c₁ ∈ S.lists (o.tail e) → τ e ≠ (c₁, c₂))) := rfl

@[simp, grind =]
theorem isPartialConflictColoring_iff {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)} :
    IsPartialConflictColoring o τ Linit S ↔
      (∀ (v : V(G)) (c : ℕ), S.color v = some c → c ∈ Linit v) ∧
      (∀ v : V(G), S.color v = none → S.lists v ⊆ Linit v) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = some c₁ → S.color (o.head e) = some c₂ → τ e ≠ (c₁, c₂)) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = some c₁ → S.color (o.head e) = none →
          c₂ ∈ S.lists (o.head e) → τ e ≠ (c₁, c₂)) ∧
      (∀ (e : E(G)) (c₁ c₂ : ℕ),
        S.color (o.tail e) = none → S.color (o.head e) = some c₂ →
          c₁ ∈ S.lists (o.tail e) → τ e ≠ (c₁, c₂)) := .rfl

/-- Colored vertices under a partial conflict coloring lie in `Linit`. -/
theorem IsPartialConflictColoring.mem_of_color_eq_some {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (h : IsPartialConflictColoring o τ Linit S) {v : V(G)} {c : ℕ}
    (hc : S.color v = some c) : c ∈ Linit v :=
  h.1 v c hc

/-- Uncolored vertices under a partial conflict coloring have sublists of `Linit`. -/
theorem IsPartialConflictColoring.lists_subset_of_color_eq_none {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (h : IsPartialConflictColoring o τ Linit S) {v : V(G)} (hv : S.color v = none) :
    S.lists v ⊆ Linit v :=
  h.2.1 v hv

/-- Two colored endpoints of an edge never conflict under a partial conflict coloring. -/
theorem IsPartialConflictColoring.ne_of_color_some_some {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (h : IsPartialConflictColoring o τ Linit S) (e : E(G)) {c₁ c₂ : ℕ}
    (h₁ : S.color (o.tail e) = some c₁) (h₂ : S.color (o.head e) = some c₂) :
    τ e ≠ (c₁, c₂) :=
  h.2.2.1 e c₁ c₂ h₁ h₂

/-- A colored tail never conflicts with a color remaining in an uncolored head's list. -/
theorem IsPartialConflictColoring.ne_of_color_some_none {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (h : IsPartialConflictColoring o τ Linit S) (e : E(G)) {c₁ c₂ : ℕ}
    (h₁ : S.color (o.tail e) = some c₁) (h₂ : S.color (o.head e) = none)
    (hc₂ : c₂ ∈ S.lists (o.head e)) : τ e ≠ (c₁, c₂) :=
  h.2.2.2.1 e c₁ c₂ h₁ h₂ hc₂

/-- A colored head never conflicts with a color remaining in an uncolored tail's list. -/
theorem IsPartialConflictColoring.ne_of_color_none_some {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (h : IsPartialConflictColoring o τ Linit S) (e : E(G)) {c₁ c₂ : ℕ}
    (h₁ : S.color (o.tail e) = none) (h₂ : S.color (o.head e) = some c₂)
    (hc₁ : c₁ ∈ S.lists (o.tail e)) : τ e ≠ (c₁, c₂) :=
  h.2.2.2.2 e c₁ c₂ h₁ h₂ hc₁

/-- Property `P(i)` for a partial list coloring `S`: every uncolored vertex `v` has list size
at least `LSeq ε Δ i` and every color `c ∈ S.lists v` satisfies
`(tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i`. -/
def SatisfiesPropertyP [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (S : PartialListColoring V(G)) : Prop :=
  ∀ v : V(G), S.color v = none →
    LSeq ε Δ i ≤ ((S.lists v).card : ℝ) ∧
    ∀ c ∈ S.lists v, (tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i

lemma satisfiesPropertyP_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (S : PartialListColoring V(G)) :
    SatisfiesPropertyP ε Δ i o τ S =
      ∀ v : V(G), S.color v = none →
        LSeq ε Δ i ≤ ((S.lists v).card : ℝ) ∧
        ∀ c ∈ S.lists v, (tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i := rfl

@[simp, grind =]
theorem satisfiesPropertyP_iff [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {S : PartialListColoring V(G)} :
    SatisfiesPropertyP ε Δ i o τ S ↔
      ∀ v : V(G), S.color v = none →
        LSeq ε Δ i ≤ ((S.lists v).card : ℝ) ∧
        ∀ c ∈ S.lists v, (tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i := .rfl

/-- List-size lower bound extracted from `SatisfiesPropertyP`. -/
theorem SatisfiesPropertyP.le_card_lists [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {S : PartialListColoring V(G)} (h : SatisfiesPropertyP ε Δ i o τ S)
    {v : V(G)} (hv : S.color v = none) : LSeq ε Δ i ≤ ((S.lists v).card : ℝ) :=
  (h v hv).1

/-- Total-conflict upper bound extracted from `SatisfiesPropertyP`. -/
theorem SatisfiesPropertyP.tTotal_le [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {S : PartialListColoring V(G)} (h : SatisfiesPropertyP ε Δ i o τ S)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    (tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i :=
  (h v hv).2 c hc

/-- Predicate stating that no two distinct actual edges encode the exact same ordered or swapped
conflict constraint between the same pair of vertices. -/
def NoDuplicateConstraints (o : G.Orientation) (τ : E(G) → ℕ × ℕ) : Prop :=
  ∀ e₁ e₂ : E(G),
    ((o.tail e₁ = o.tail e₂ ∧ o.head e₁ = o.head e₂ ∧ τ e₁ = τ e₂) ∨
      (o.tail e₁ = o.head e₂ ∧ o.head e₁ = o.tail e₂ ∧ τ e₁ = (τ e₂).swap)) →
    e₁ = e₂

lemma noDuplicateConstraints_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    NoDuplicateConstraints o τ =
      ∀ e₁ e₂ : E(G),
        ((o.tail e₁ = o.tail e₂ ∧ o.head e₁ = o.head e₂ ∧ τ e₁ = τ e₂) ∨
          (o.tail e₁ = o.head e₂ ∧ o.head e₁ = o.tail e₂ ∧ τ e₁ = (τ e₂).swap)) →
        e₁ = e₂ := rfl

@[simp, grind =]
theorem noDuplicateConstraints_iff {o : G.Orientation} {τ : E(G) → ℕ × ℕ} :
    NoDuplicateConstraints o τ ↔
      ∀ e₁ e₂ : E(G),
        ((o.tail e₁ = o.tail e₂ ∧ o.head e₁ = o.head e₂ ∧ τ e₁ = τ e₂) ∨
          (o.tail e₁ = o.head e₂ ∧ o.head e₁ = o.tail e₂ ∧ τ e₁ = (τ e₂).swap)) →
        e₁ = e₂ := .rfl

/-- `NoDuplicateConstraints` passes to any subgraph restriction. -/
theorem NoDuplicateConstraints.restrict {H : Graph α β} (hHG : H ≤ G)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (h : NoDuplicateConstraints o τ) :
    NoDuplicateConstraints (o.restrict hHG) (fun e ↦ τ ⟨e.1, hHG.edgeSet_mono e.2⟩) := by
  intro e₁ e₂ hdup
  let e₁G : E(G) := ⟨e₁.1, hHG.edgeSet_mono e₁.2⟩
  let e₂G : E(G) := ⟨e₂.1, hHG.edgeSet_mono e₂.2⟩
  have heqG : e₁G = e₂G := by
    apply h e₁G e₂G
    rcases hdup with ⟨ht, hh, hτ⟩ | ⟨ht, hh, hτ⟩
    · exact .inl ⟨Subtype.ext (by simpa [e₁G, e₂G] using congrArg Subtype.val ht),
        Subtype.ext (by simpa [e₁G, e₂G] using congrArg Subtype.val hh), hτ⟩
    · exact .inr ⟨Subtype.ext (by simpa [e₁G, e₂G] using congrArg Subtype.val ht),
        Subtype.ext (by simpa [e₁G, e₂G] using congrArg Subtype.val hh), hτ⟩
  exact Subtype.ext (congrArg (fun x : E(G) ↦ x.1) heqG)

end Invariants

/-! ### 4. Initial State, Color Truncation, and Property `P(0)` -/

section Modification

variable {α β : Type*} {G : Graph α β}

/-- The uncolored initial state on lists `Linit`. -/
def initialPartial {V : Type*} (Linit : V → Finset ℕ) : PartialListColoring V where
  color := fun _ ↦ none
  lists := Linit

@[simp, grind =]
theorem initialPartial_color {V : Type*} (Linit : V → Finset ℕ) (v : V) :
    (initialPartial Linit).color v = none := rfl

@[simp, grind =]
theorem initialPartial_lists {V : Type*} (Linit : V → Finset ℕ) (v : V) :
    (initialPartial Linit).lists v = Linit v := rfl

/-- The initial uncolored state is always a partial conflict coloring. -/
theorem isPartialConflictColoring_initialPartial (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (Linit : V(G) → Finset ℕ) :
    IsPartialConflictColoring o τ Linit (initialPartial Linit) := by
  refine ⟨fun v c h ↦ by simp at h, fun v _ ↦ Finset.Subset.rfl,
    fun e c₁ c₂ h₁ _ ↦ by simp at h₁, fun e c₁ c₂ h₁ _ _ ↦ by simp at h₁,
    fun e c₁ c₂ _ h₂ _ ↦ by simp at h₂⟩

/-- The truncated color lists obtained by removing every `c ∈ Linit v` with initial conflict
total `t₀(v, c) > T₀ ε Δ`. -/
noncomputable def modifiedLists [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) : Finset ℕ :=
  @Finset.filter ℕ (fun c ↦ (tTotal (initialPartial Linit) o τ v c : ℝ) ≤ T₀ ε Δ)
    (fun _ ↦ Classical.propDecidable _) (Linit v)

lemma modifiedLists_def [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) :
    modifiedLists ε Δ o τ Linit v =
      @Finset.filter ℕ (fun c ↦ (tTotal (initialPartial Linit) o τ v c : ℝ) ≤ T₀ ε Δ)
        (fun _ ↦ Classical.propDecidable _) (Linit v) := rfl

@[simp, grind =]
theorem mem_modifiedLists_iff [Finite V(G)] {ε : ℝ} {Δ : ℕ} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {Linit : V(G) → Finset ℕ} {v : V(G)} {c : ℕ} :
    c ∈ modifiedLists ε Δ o τ Linit v ↔
      c ∈ Linit v ∧ (tTotal (initialPartial Linit) o τ v c : ℝ) ≤ T₀ ε Δ := by
  classical
  rw [modifiedLists_def]
  simp [Finset.mem_filter]

/-- Each modified color list is a subset of the original list `Linit v`. -/
theorem modifiedLists_subset [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) :
    modifiedLists ε Δ o τ Linit v ⊆ Linit v :=
  fun _ hc ↦ (mem_modifiedLists_iff.mp hc).1

/-- The partial coloring state after removing high-conflict initial colors. -/
noncomputable def modifiedState [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) : PartialListColoring V(G) where
  color := fun _ ↦ none
  lists := modifiedLists ε Δ o τ Linit

lemma modifiedState_def [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) :
    modifiedState ε Δ o τ Linit = ⟨fun _ ↦ none, modifiedLists ε Δ o τ Linit⟩ := rfl

@[simp, grind =]
theorem modifiedState_color [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) :
    (modifiedState ε Δ o τ Linit).color v = none := rfl

@[simp, grind =]
theorem modifiedState_lists [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) :
    (modifiedState ε Δ o τ Linit).lists v = modifiedLists ε Δ o τ Linit v := rfl

/-- At each vertex `v`, any finset `C` of colors whose initial total conflict exceeds `T₀ ε Δ`
has cardinality at most `L₀ ε Δ`. -/
theorem truncation_bad_colors_card_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G))
    (C : Finset ℕ) (hC : ∀ c ∈ C, T₀ ε Δ < (tTotal (initialPartial Linit) o τ v c : ℝ)) :
    (C.card : ℝ) ≤ L₀ ε Δ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [(L₀_pos hε hΔ).le]
  · have hTpos : 0 < T₀ ε Δ := T₀_pos hε hΔ
    have hsum_lt : (C.card : ℝ) * T₀ ε Δ <
        ∑ c ∈ C, (tTotal (initialPartial Linit) o τ v c : ℝ) := by
      calc (C.card : ℝ) * T₀ ε Δ = ∑ _c ∈ C, T₀ ε Δ := by simp
        _ < ∑ c ∈ C, (tTotal (initialPartial Linit) o τ v c : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun c hc ↦ hC c hc
    have hsum_le : ∑ c ∈ C, (tTotal (initialPartial Linit) o τ v c : ℝ) ≤ (Δ : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (sum_tTotal_le_maxDegree (initialPartial Linit) o τ v C).trans hdeg
    have hmul : (C.card : ℝ) * T₀ ε Δ < L₀ ε Δ * T₀ ε Δ := by
      rw [L₀_mul_T₀ hε hΔ]
      exact hsum_lt.trans_le hsum_le
    exact (lt_of_mul_lt_mul_right hmul hTpos.le).le

/-- The number of initial colors dropped from `Linit v` by initial truncation is at most
`L₀ ε Δ`. -/
theorem card_sdiff_modifiedLists_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) (v : V(G)) :
    ((Linit v \ modifiedLists ε Δ o τ Linit v).card : ℝ) ≤ L₀ ε Δ := by
  refine truncation_bad_colors_card_le hε hΔ hdeg o τ Linit v _ fun c hc ↦ ?_
  rw [Finset.mem_sdiff, mem_modifiedLists_iff] at hc
  by_contra hle
  push Not at hle
  exact hc.2 ⟨hc.1, hle⟩

/-- The truncated initial state `modifiedState` is a partial conflict coloring. -/
theorem isPartialConflictColoring_modifiedState [Finite V(G)] (ε : ℝ) (Δ : ℕ)
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ) :
    IsPartialConflictColoring o τ Linit (modifiedState ε Δ o τ Linit) := by
  refine ⟨fun v c h ↦ by simp at h, fun v _ ↦ modifiedLists_subset ε Δ o τ Linit v,
    fun e c₁ c₂ h₁ _ ↦ by simp at h₁, fun e c₁ c₂ h₁ _ _ ↦ by simp at h₁,
    fun e c₁ c₂ _ h₂ _ ↦ by simp at h₂⟩

/-- If every initial list has size at least `(2 * Real.sqrt 2 + ε) * Real.sqrt (Δ / Real.log Δ)`,
then the truncated initial state `modifiedState` satisfies Property `P(0)`. -/
theorem satisfiesPropertyP_zero_modifiedState [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (Linit : V(G) → Finset ℕ)
    (hLinit : ∀ v : V(G),
      (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤
        ((Linit v).card : ℝ)) :
    SatisfiesPropertyP ε Δ 0 o τ (modifiedState ε Δ o τ Linit) := by
  rw [satisfiesPropertyP_iff]
  intro v _
  rw [LSeq_zero, TSeq_zero, modifiedState_lists]
  refine ⟨?_, ?_⟩
  · have hsplit : (Linit v \ modifiedLists ε Δ o τ Linit v).card +
        (modifiedLists ε Δ o τ Linit v).card = (Linit v).card :=
      Finset.card_sdiff_add_card_eq_card (modifiedLists_subset ε Δ o τ Linit v)
    have hsplitR : ((Linit v \ modifiedLists ε Δ o τ Linit v).card : ℝ) +
        ((modifiedLists ε Δ o τ Linit v).card : ℝ) = ((Linit v).card : ℝ) := by
      exact_mod_cast hsplit
    have hbad := card_sdiff_modifiedLists_le hε hΔ hdeg o τ Linit v
    have h2L : (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) =
        2 * L₀ ε Δ := by
      rw [L₀_def]; ring
    linarith [hLinit v]
  · intro c hc
    have hle : (tTotal (modifiedState ε Δ o τ Linit) o τ v c : ℝ) ≤
        (tTotal (initialPartial Linit) o τ v c : ℝ) := by
      exact_mod_cast tTotal_le_of_lists_subset o τ v c
        (fun u _ ↦ initialPartial_color Linit u)
        (fun u _ ↦ modifiedLists_subset ε Δ o τ Linit u)
    exact hle.trans (mem_modifiedLists_iff.mp hc).2

end Modification

end Papers.arxiv_2107_04253
