module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15192.LocalSearchCore

/-!
# Held–Karp 1-Tree Reduced Costs and Candidate Edge Selection

Formalization under standard Lean axioms of Section 3.3 (*Candidate edges*) of William Cook,
Stephan Held, and Keld Helsgaun, *Constrained Local Search for Last-Mile Routing*,
`arXiv:2112.15192`:

1. **Constrained 1-Trees Containing a Prescribed Edge**:
   finite family `oneTreesWithEdge v₀ e` of all 1-trees anchored at `v₀` containing `e`,
   together with constructive nonemptiness `oneTreesWithEdge_nonempty` for every distinct pair
   `i ≠ j` on `3 ≤ Fintype.card V` via star spanning trees on `V \ {v₀}`.
2. **Held–Karp 1-Tree Reduced Cost `α(i, j)` and Tour Lower Bounds**:
   constrained minimum 1-tree cost `minOneTreeCostWithEdge`, genuine 1-tree reduced cost
   `oneTreeAlpha` (and totalized two-variable `oneTreeAlphaFn`), symmetry, upper bound from any
   witness 1-tree, attainment, nonnegativity at a minimum 1-tree, vanishing on edges of a minimum
   1-tree, and the Held–Karp lower bound for both constrained 1-trees and Hamiltonian tours
   (`tourEdgeFinset`, `isOneTree_tourEdgeFinset`, `heldKarp_tour_lower_bound`).
3. **Saturated Degree-Bounded Candidate Edge Sets**:
   `defaultMaxCandidates = 6`, saturated candidate-set specification `IsCandidateSet` rejecting
   vacuous empty selections (`not_isCandidateSet_empty`), degree and total-cardinality bounds, and
   universal existence `exists_isCandidateSet`.
4. **Intended-Domain Benchmark on `Fin 4`**:
   explicit edge weights, minimum 1-tree `S*`, exact reduced costs `α = 0` on tree edges and
   `α > 0` on non-tree edges, and a concrete saturated candidate neighbor family.

## Main declarations

- `Papers.arxiv_2112_15192.oneTreesWithEdge`,
  `Papers.arxiv_2112_15192.oneTreesWithEdge_nonempty`
- `Papers.arxiv_2112_15192.minOneTreeCostWithEdge`,
  `Papers.arxiv_2112_15192.oneTreeAlpha`, `Papers.arxiv_2112_15192.oneTreeAlphaFn`,
  `Papers.arxiv_2112_15192.oneTreeAlpha_symm`,
  `Papers.arxiv_2112_15192.oneTreeAlpha_le_of_isOneTree_mem`,
  `Papers.arxiv_2112_15192.exists_isOneTree_achieving_oneTreeAlpha`,
  `Papers.arxiv_2112_15192.oneTreeAlpha_nonneg`,
  `Papers.arxiv_2112_15192.oneTreeAlpha_eq_zero_of_mem`,
  `Papers.arxiv_2112_15192.oneTreeCost_add_oneTreeAlpha_le`
- `Papers.arxiv_2112_15192.tourEdgeFinset`,
  `Papers.arxiv_2112_15192.isOneTree_tourEdgeFinset`,
  `Papers.arxiv_2112_15192.heldKarp_tour_lower_bound`
- `Papers.arxiv_2112_15192.defaultMaxCandidates`,
  `Papers.arxiv_2112_15192.IsCandidateSet`,
  `Papers.arxiv_2112_15192.not_isCandidateSet_empty`,
  `Papers.arxiv_2112_15192.exists_isCandidateSet`
- `Papers.arxiv_2112_15192.benchmarkFin4Weight`,
  `Papers.arxiv_2112_15192.benchmarkFin4MinOneTree`,
  `Papers.arxiv_2112_15192.benchmarkFin4Candidates`,
  `Papers.arxiv_2112_15192.isCandidateSet_benchmarkFin4Candidates`

## Source correspondence

- `jpt.tex`:
  - Section 3.3 (Candidate edges): lines 248–258

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2112_15192

/-! ### Constrained 1-Trees Containing a Prescribed Edge -/

section ConstrainedOneTrees

/-- The finite family of all 1-trees anchored at `v₀` that contain the undirected edge `e`. -/
noncomputable def oneTreesWithEdge {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (e : Sym2 V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter fun S' ↦ @decide (IsOneTree v₀ S' ∧ e ∈ S') (Classical.propDecidable _)

theorem oneTreesWithEdge_def {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) (e : Sym2 V) :
    oneTreesWithEdge v₀ e =
      Finset.univ.filter fun S' ↦
        @decide (IsOneTree v₀ S' ∧ e ∈ S') (Classical.propDecidable _) := rfl

/-- Membership in `oneTreesWithEdge v₀ e` holds iff `S'` is a 1-tree at `v₀` containing `e`. -/
@[simp, grind =]
theorem mem_oneTreesWithEdge_iff {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ : V} {e : Sym2 V} {S' : Finset (Sym2 V)} :
    S' ∈ oneTreesWithEdge v₀ e ↔ IsOneTree v₀ S' ∧ e ∈ S' := by
  simp only [oneTreesWithEdge, Finset.mem_filter, Finset.mem_univ, true_and]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private def starEdges {U : Type*} [Fintype U] [DecidableEq U] (r : U) : Finset (Sym2 U) :=
  (Finset.univ.erase r).image fun u ↦ s(r, u)

private lemma sym2_mk_left_injective {U : Type*} (r : U) :
    Function.Injective (fun u : U ↦ s(r, u)) := by
  intro u₁ u₂ h
  dsimp only at h
  rcases Sym2.eq_iff.mp h with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₂
  · exact h₂.trans h₁

private lemma isSpanningTree_starEdges {U : Type*} [Fintype U] [DecidableEq U] (r : U) :
    (⊤ : SimpleGraph U).IsSpanningTree (starEdges r : Set (Sym2 U)) := by
  have hsub : (starEdges r : Set (Sym2 U)) ⊆ (⊤ : SimpleGraph U).edgeSet := by
    intro e he
    simp only [Finset.mem_coe, starEdges, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at he
    rcases he with ⟨u, hur, rfl⟩
    simp [hur.symm]
  refine ⟨hsub, ?_⟩
  let H : SimpleGraph U := SimpleGraph.fromEdgeSet (starEdges r : Set (Sym2 U))
  have hreach : ∀ u : U, H.Reachable r u := by
    intro u
    by_cases hur : u = r
    · subst hur
      rfl
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩, rfl⟩),
        Ne.symm hur⟩
  have hconn : H.Connected := by
    have : Nonempty U := ⟨r⟩
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hcard_star : (starEdges r).card = Fintype.card U - 1 := by
    rw [starEdges, Finset.card_image_of_injective _ (sym2_mk_left_injective r),
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hedge : H.edgeSet = (starEdges r : Set (Sym2 U)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    refine Set.disjoint_left.mpr fun e he ↦ ?_
    exact (⊤ : SimpleGraph U).not_isDiag_of_mem_edgeSet (hsub he)
  change H.IsTree
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨r⟩
  have hcardE : Nat.card H.edgeSet = (starEdges r).card := by
    rw [hedge]
    exact Set.ncard_coe_finset (starEdges r)
  rw [hcardE, hcard_star, Nat.card_eq_fintype_card]
  omega

private def mkStarOneTree {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (r x y : {v : V // v ≠ v₀}) : Finset (Sym2 V) :=
  {s(v₀, x.val), s(v₀, y.val)} ∪ (starEdges r).image (Sym2.map Subtype.val)

private lemma isOneTree_mkStarOneTree {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (r : {v : V // v ≠ v₀}) {x y : {v : V // v ≠ v₀}} (hxy : x ≠ y) :
    IsOneTree v₀ (mkStarOneTree v₀ r x y) := by
  let W := {v : V // v ≠ v₀}
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [mkStarOneTree, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, starEdges, Finset.mem_erase, Finset.mem_univ, and_true] at he
    rcases he with (rfl | rfl) | ⟨e', ⟨u, hur, rfl⟩, rfl⟩
    · simp [x.property.symm]
    · simp [y.property.symm]
    · have hne : u.val ≠ r.val := Subtype.coe_ne_coe.mpr hur
      simp [hne.symm]
  · have hfilt : (mkStarOneTree v₀ r x y).filter (fun e ↦ v₀ ∈ e) =
        {s(v₀, x.val), s(v₀, y.val)} := by
      ext e
      simp only [Finset.mem_filter, mkStarOneTree, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨(rfl | rfl) | ⟨e', -, rfl⟩, hv₀⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [Sym2.mem_map] at hv₀
          rcases hv₀ with ⟨u, -, hu⟩
          exact False.elim (u.property hu)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inl rfl), Sym2.mem_mk_left _ _⟩
        · exact ⟨Or.inl (Or.inr rfl), Sym2.mem_mk_left _ _⟩
    have hpair_ne : (s(v₀, x.val) : Sym2 V) ≠ s(v₀, y.val) := fun h ↦
      hxy (Subtype.ext (sym2_mk_left_injective v₀ h))
    rw [hfilt, Finset.card_pair hpair_ne]
  · have hset : {e' : Sym2 W | e'.map Subtype.val ∈ mkStarOneTree v₀ r x y} =
        (starEdges r : Set (Sym2 W)) := by
      ext e'
      simp only [Set.mem_ofPred_eq, mkStarOneTree, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_coe]
      constructor
      · rintro ((h₁ | h₂) | ⟨e'', he'', heq⟩)
        · have hv₀ : v₀ ∈ e'.map Subtype.val := h₁ ▸ Sym2.mem_mk_left _ _
          rw [Sym2.mem_map] at hv₀
          rcases hv₀ with ⟨u, -, hu⟩
          exact False.elim (u.property hu)
        · have hv₀ : v₀ ∈ e'.map Subtype.val := h₂ ▸ Sym2.mem_mk_left _ _
          rw [Sym2.mem_map] at hv₀
          rcases hv₀ with ⟨u, -, hu⟩
          exact False.elim (u.property hu)
        · rwa [← Sym2.map.injective Subtype.val_injective heq]
      · intro he'
        exact Or.inr ⟨e', he', rfl⟩
    rw [hset]
    exact isSpanningTree_starEdges r

/-- On at least `3` vertices, every loopless edge `s(i, j)` (`i ≠ j`) is contained in at least one
1-tree anchored at `v₀`. -/
theorem oneTreesWithEdge_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) {i j : V} (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    (oneTreesWithEdge v₀ s(i, j)).Nonempty := by
  let W := {v : V // v ≠ v₀}
  have hWcard : Fintype.card W = Fintype.card V - 1 := by simp [W]
  by_cases hi : i = v₀
  · subst hi
    let x : W := ⟨j, hne.symm⟩
    have herase : 0 < (Finset.univ.erase x : Finset W).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    refine ⟨mkStarOneTree i x x y, mem_oneTreesWithEdge_iff.mpr ⟨?_, ?_⟩⟩
    · exact isOneTree_mkStarOneTree i x hxy
    · simp [mkStarOneTree, x]
  · by_cases hj : j = v₀
    · subst hj
      let x : W := ⟨i, hi⟩
      have herase : 0 < (Finset.univ.erase x : Finset W).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      refine ⟨mkStarOneTree j x x y, mem_oneTreesWithEdge_iff.mpr ⟨?_, ?_⟩⟩
      · exact isOneTree_mkStarOneTree j x hxy
      · rw [Sym2.eq_swap]
        simp [mkStarOneTree, x]
    · let x : W := ⟨i, hi⟩
      let y : W := ⟨j, hj⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
      refine ⟨mkStarOneTree v₀ x x y, mem_oneTreesWithEdge_iff.mpr ⟨?_, ?_⟩⟩
      · exact isOneTree_mkStarOneTree v₀ x hxy
      · simp only [mkStarOneTree, Finset.mem_union, Finset.mem_image, starEdges,
          Finset.mem_erase, Finset.mem_univ, and_true]
        exact Or.inr ⟨s(x, y), ⟨y, hxy.symm, rfl⟩, by simp [x, y]⟩

end ConstrainedOneTrees

/-! ### Held–Karp 1-Tree Reduced Cost `α(i, j)` and Tour Lower Bounds -/

section ReducedCost

/-- Minimum total edge weight among all 1-trees anchored at `v₀` that contain `s(i, j)`. -/
noncomputable def minOneTreeCostWithEdge {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (i j : V)
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) : ℝ :=
  (oneTreesWithEdge v₀ s(i, j)).inf' (oneTreesWithEdge_nonempty v₀ hcard hne) (oneTreeCost w)

theorem minOneTreeCostWithEdge_def {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (i j : V)
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    minOneTreeCostWithEdge v₀ w i j hcard hne =
      (oneTreesWithEdge v₀ s(i, j)).inf' (oneTreesWithEdge_nonempty v₀ hcard hne)
        (oneTreeCost w) := rfl

/-- Held–Karp 1-tree reduced cost `α(i, j)` of edge `s(i, j)` with respect to a reference 1-tree
`S`: the increase in length over `S` when `s(i, j)` is required to belong to the 1-tree. -/
noncomputable def oneTreeAlpha {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i j : V)
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) : ℝ :=
  minOneTreeCostWithEdge v₀ w i j hcard hne - oneTreeCost w S

theorem oneTreeAlpha_def {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i j : V)
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    oneTreeAlpha v₀ w S i j hcard hne =
      minOneTreeCostWithEdge v₀ w i j hcard hne - oneTreeCost w S := rfl

/-- Totalized two-variable 1-tree reduced-cost function returning `oneTreeAlpha` on distinct
endpoints when `3 ≤ Fintype.card V` and `0` otherwise. -/
noncomputable def oneTreeAlphaFn {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i j : V) : ℝ :=
  if hcard : 3 ≤ Fintype.card V then
    if hne : i ≠ j then oneTreeAlpha v₀ w S i j hcard hne else 0
  else 0

theorem oneTreeAlphaFn_def {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i j : V) :
    oneTreeAlphaFn v₀ w S i j =
      if hcard : 3 ≤ Fintype.card V then
        if hne : i ≠ j then oneTreeAlpha v₀ w S i j hcard hne else 0
      else 0 := rfl

@[simp, grind =]
theorem oneTreeAlphaFn_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    oneTreeAlphaFn v₀ w S i j = oneTreeAlpha v₀ w S i j hcard hne := by
  simp [oneTreeAlphaFn, hcard, hne]

@[simp, grind =]
theorem oneTreeAlphaFn_self {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i : V) :
    oneTreeAlphaFn v₀ w S i i = 0 := by
  simp [oneTreeAlphaFn]

/-- Symmetry of the 1-tree reduced cost `α(i, j) = α(j, i)`. -/
theorem oneTreeAlpha_symm {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    oneTreeAlpha v₀ w S i j hcard hne = oneTreeAlpha v₀ w S j i hcard hne.symm := by
  simp only [oneTreeAlpha_def, minOneTreeCostWithEdge_def]
  congr 1
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun S' hS' ↦ Finset.inf'_le _ ?_
    simpa [Sym2.eq_swap] using hS'
  · refine Finset.le_inf' _ _ fun S' hS' ↦ Finset.inf'_le _ ?_
    simpa [Sym2.eq_swap] using hS'

/-- Symmetry of the totalized reduced-cost function `oneTreeAlphaFn`. -/
theorem oneTreeAlphaFn_symm {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (i j : V) :
    oneTreeAlphaFn v₀ w S i j = oneTreeAlphaFn v₀ w S j i := by
  by_cases hcard : 3 ≤ Fintype.card V
  · by_cases hne : i = j
    · subst hne
      rfl
    · rw [oneTreeAlphaFn_of_ne v₀ w S hcard hne,
        oneTreeAlphaFn_of_ne v₀ w S hcard (Ne.symm hne),
        oneTreeAlpha_symm v₀ w S hcard hne]
  · simp [oneTreeAlphaFn, hcard]

/-- Every 1-tree `S'` containing `s(i, j)` upper-bounds `oneTreeAlpha v₀ w S i j`. -/
theorem oneTreeAlpha_le_of_isOneTree_mem {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ : V} (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) {S' : Finset (Sym2 V)} {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j)
    (hS' : IsOneTree v₀ S') (he : s(i, j) ∈ S') :
    oneTreeAlpha v₀ w S i j hcard hne ≤ oneTreeCost w S' - oneTreeCost w S :=
  sub_le_sub_right (Finset.inf'_le _ (mem_oneTreesWithEdge_iff.mpr ⟨hS', he⟩)) _

/-- Existence of an optimal constrained 1-tree achieving `oneTreeAlpha v₀ w S i j`. -/
theorem exists_isOneTree_achieving_oneTreeAlpha {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j) :
    ∃ S' : Finset (Sym2 V), IsOneTree v₀ S' ∧ s(i, j) ∈ S' ∧
      oneTreeCost w S' - oneTreeCost w S = oneTreeAlpha v₀ w S i j hcard hne := by
  obtain ⟨S', hS'mem, hS'eq⟩ :=
    Finset.exists_mem_eq_inf' (oneTreesWithEdge_nonempty v₀ hcard hne) (oneTreeCost w)
  obtain ⟨hS', he⟩ := mem_oneTreesWithEdge_iff.mp hS'mem
  refine ⟨S', hS', he, ?_⟩
  rw [oneTreeAlpha_def, minOneTreeCostWithEdge_def, hS'eq]

/-- When `S` is a minimum-cost 1-tree, all 1-tree reduced costs `α(i, j)` are nonnegative. -/
theorem oneTreeAlpha_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ : V} {w : Sym2 V → ℝ} {S : Finset (Sym2 V)} {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j)
    (hmin : ∀ S' : Finset (Sym2 V), IsOneTree v₀ S' → oneTreeCost w S ≤ oneTreeCost w S') :
    0 ≤ oneTreeAlpha v₀ w S i j hcard hne := by
  obtain ⟨S', hS', -, heq⟩ := exists_isOneTree_achieving_oneTreeAlpha v₀ w S hcard hne
  rw [← heq]
  exact sub_nonneg.mpr (hmin S' hS')

/-- Every edge already belonging to a minimum-cost 1-tree `S` has reduced cost `0`. -/
theorem oneTreeAlpha_eq_zero_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ : V} {w : Sym2 V → ℝ} {S : Finset (Sym2 V)} {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j)
    (hS : IsOneTree v₀ S) (he : s(i, j) ∈ S)
    (hmin : ∀ S' : Finset (Sym2 V), IsOneTree v₀ S' → oneTreeCost w S ≤ oneTreeCost w S') :
    oneTreeAlpha v₀ w S i j hcard hne = 0 := by
  apply le_antisymm
  · simpa using oneTreeAlpha_le_of_isOneTree_mem w S hcard hne hS he
  · exact oneTreeAlpha_nonneg hcard hne hmin

/-- Held–Karp lower bound for any 1-tree `S'` containing `s(i, j)`: the cost of `S'` is at least
`oneTreeCost w S + oneTreeAlpha v₀ w S i j`. -/
theorem oneTreeCost_add_oneTreeAlpha_le {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ : V} {w : Sym2 V → ℝ} {S S' : Finset (Sym2 V)} {i j : V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j)
    (hS' : IsOneTree v₀ S') (he : s(i, j) ∈ S') :
    oneTreeCost w S + oneTreeAlpha v₀ w S i j hcard hne ≤ oneTreeCost w S' := by
  have hle := oneTreeAlpha_le_of_isOneTree_mem w S hcard hne hS' he
  linarith

/-- Undirected edge set of a cyclic tour `T : List V`. -/
def tourEdgeFinset {V : Type*} [DecidableEq V] (T : List V) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Fin T.length)).image fun k ↦
    s(T[k.1]'k.2, T[(k.1 + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)))

theorem tourEdgeFinset_def {V : Type*} [DecidableEq V] (T : List V) :
    tourEdgeFinset T =
      (Finset.univ : Finset (Fin T.length)).image fun k ↦
        s(T[k.1]'k.2, T[(k.1 + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) := rfl

private lemma tourEdge_injective {V : Type*} {T : List V} (hnd : T.Nodup)
    (hlen3 : 3 ≤ T.length) :
    Function.Injective (fun k : Fin T.length ↦
      s(T[k.1]'k.2, T[(k.1 + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)))) := by
  intro k₁ k₂ h
  dsimp only at h
  ext
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hinj_idx : ∀ {a b : ℕ} (ha : a < T.length) (hb : b < T.length),
      T[a]'ha = T[b]'hb → a = b :=
    fun {a b} ha hb hab ↦ congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ hab)
  rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · exact hinj_idx k₁.2 k₂.2 h₁
  · have e₁ : k₁.1 = (k₂.1 + 1) % T.length := hinj_idx k₁.2 _ h₁
    have e₂ : (k₁.1 + 1) % T.length = k₂.1 := hinj_idx _ k₂.2 h₂
    have hk₁ := k₁.2
    have hk₂ := k₂.2
    by_cases hlt₂ : k₂.1 + 1 < T.length
    · rw [Nat.mod_eq_of_lt hlt₂] at e₁
      by_cases hlt₁ : k₁.1 + 1 < T.length
      · rw [Nat.mod_eq_of_lt hlt₁] at e₂
        omega
      · have heq : k₁.1 + 1 = T.length := by omega
        rw [heq, Nat.mod_self] at e₂
        omega
    · have heq₂ : k₂.1 + 1 = T.length := by omega
      rw [heq₂, Nat.mod_self] at e₁
      have hlt₁ : k₁.1 + 1 < T.length := by omega
      rw [Nat.mod_eq_of_lt hlt₁] at e₂
      omega

/-- On at least `3` vertices, the edge set of every Hamiltonian tour `T` has cost equal to its
cyclic tour length. -/
theorem oneTreeCost_tourEdgeFinset {V : Type*} [DecidableEq V] (w : Sym2 V → ℝ)
    {T : List V} (hnd : T.Nodup) (hlen3 : 3 ≤ T.length) :
    oneTreeCost w (tourEdgeFinset T) = cyclicTourLength (fun u v ↦ w s(u, v)) T := by
  rw [oneTreeCost_def, tourEdgeFinset_def,
    Finset.sum_image (fun a _ b _ hab ↦ tourEdge_injective hnd hlen3 hab),
    cyclicTourLength_eq_sum_fin]

/-- On at least `3` vertices, the edge set of every Hamiltonian tour `T` is a 1-tree anchored at
any chosen vertex `v₀ : V`. -/
theorem isOneTree_tourEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    {T : List V} (hcard : 3 ≤ Fintype.card V) (hnd : T.Nodup)
    (hlen : T.length = Fintype.card V) :
    IsOneTree v₀ (tourEdgeFinset T) := by
  have hlen3 : 3 ≤ T.length := by omega
  let n := T.length
  let edgeAt : Fin n → Sym2 V := fun k ↦
    s(T[k.1]'k.2, T[(k.1 + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)))
  have hinj_get := List.nodup_iff_injective_getElem.mp hnd
  have hinj_idx : ∀ {a b : ℕ} (ha : a < T.length) (hb : b < T.length),
      T[a]'ha = T[b]'hb → a = b :=
    fun {a b} ha hb hab ↦ congrArg Fin.val (@hinj_get ⟨a, ha⟩ ⟨b, hb⟩ hab)
  have hinj_edge : Function.Injective edgeAt := tourEdge_injective hnd hlen3
  have hall_mem : ∀ x : V, x ∈ T := by
    intro x
    have hfin : T.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.card_toFinset, List.dedup_eq_self.mpr hnd, hlen, Finset.card_univ]
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ x)
  obtain ⟨idx, hidx, hTidx⟩ := List.getElem_of_mem (hall_mem v₀)
  let i₀ : Fin n := ⟨idx, hidx⟩
  let iprev : Fin n := ⟨(idx + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hiprev_succ : (iprev.1 + 1) % n = idx := by
    change ((idx + n - 1) % n + 1) % n = idx
    by_cases h0 : idx = 0
    · subst h0
      have h1 : n - 1 < n := by omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : idx + n - 1 = n + (idx - 1) := by omega
      have h2 : idx - 1 < n := by omega
      have h3 : idx - 1 + 1 = idx := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt hidx]
  have hi₀_ne_iprev : i₀ ≠ iprev := by
    intro h
    have hv := congrArg Fin.val h
    change idx = (idx + n - 1) % n at hv
    by_cases h0 : idx = 0
    · subst h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have h1 : idx + n - 1 = n + (idx - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have hloopless : ∀ e ∈ tourEdgeFinset T, ¬ e.IsDiag := by
    intro e he
    simp only [tourEdgeFinset_def, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨k, rfl⟩
    simp only [Sym2.mk_isDiag_iff]
    intro heq
    have hk : k.1 = (k.1 + 1) % n := hinj_idx k.2 _ heq
    by_cases hlt : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hk
      omega
    · have heqn : k.1 + 1 = n := by omega
      rw [heqn, Nat.mod_self] at hk
      omega
  have hdeg2 : ((tourEdgeFinset T).filter (fun e ↦ v₀ ∈ e)).card = 2 := by
    have hfilt : (tourEdgeFinset T).filter (fun e ↦ v₀ ∈ e) = {edgeAt i₀, edgeAt iprev} := by
      ext e
      simp only [Finset.mem_filter, tourEdgeFinset_def, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, rfl⟩, hv⟩
        simp only [Sym2.mem_iff, ← hTidx] at hv
        rcases hv with hk1 | hk2
        · left
          have hkeq : k = i₀ := Fin.ext (hinj_idx k.2 hidx hk1.symm)
          exact congrArg edgeAt hkeq
        · right
          have hksucc : (k.1 + 1) % n = idx := hinj_idx _ hidx hk2.symm
          have hkeq : k = iprev := by
            ext
            change k.1 = (idx + n - 1) % n
            rw [← hksucc]
            by_cases hlt : k.1 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt]
              have h1 : k.1 + 1 + n - 1 = n + k.1 := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt k.2]
            · have heqn : k.1 + 1 = n := by omega
              rw [heqn, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              omega
          exact congrArg edgeAt hkeq
      · rintro (rfl | rfl)
        · exact ⟨⟨i₀, rfl⟩, by simp [edgeAt, i₀, hTidx]⟩
        · refine ⟨⟨iprev, rfl⟩, ?_⟩
          have hmem : T[(iprev.1 + 1) % n]'(Nat.mod_lt _ (by omega)) = v₀ := by
            simp [hiprev_succ, hTidx]
          exact Sym2.mem_iff.mpr (Or.inr hmem.symm)
    rw [hfilt, Finset.card_pair (fun h ↦ hi₀_ne_iprev (hinj_edge h))]
  refine ⟨hloopless, hdeg2, ?_⟩
  let W := {v : V // v ≠ v₀}
  let TW_set : Set (Sym2 W) := {e' : Sym2 W | e'.map Subtype.val ∈ tourEdgeFinset T}
  have hsub : TW_set ⊆ (⊤ : SimpleGraph W).edgeSet := by
    refine Sym2.ind fun a b he' ↦ ?_
    have hndV : ¬ (s(a.val, b.val) : Sym2 V).IsDiag := hloopless _ he'
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    intro hab
    subst hab
    exact hndV (Sym2.mk_isDiag_iff.mpr rfl)
  refine ⟨hsub, ?_⟩
  let H : SimpleGraph W := SimpleGraph.fromEdgeSet TW_set
  have posAt : ∀ t : ℕ, t < n - 1 → T[(idx + 1 + t) % n]'(Nat.mod_lt _ (by omega)) ≠ v₀ := by
    intro t ht hcontra
    rw [← hTidx] at hcontra
    have heq : (idx + 1 + t) % n = idx := hinj_idx _ hidx hcontra
    by_cases hwrap : idx + 1 + t < n
    · rw [Nat.mod_eq_of_lt hwrap] at heq
      omega
    · have h2 : idx + 1 + t - n < n := by omega
      have h3 : idx + 1 + t = n + (idx + 1 + t - n) := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt h2] at heq
      omega
  let wVert : ∀ t : ℕ, t < n - 1 → W := fun t ht ↦
    ⟨T[(idx + 1 + t) % n]'(Nat.mod_lt _ (by omega)), posAt t ht⟩
  have hw_reach : ∀ t : ℕ, (ht : t < n - 1) → H.Reachable (wVert 0 (by omega)) (wVert t ht) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro htsucc
      have ht : t < n - 1 := by omega
      refine (ih ht).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.fromEdgeSet_adj]
      let p : Fin n := ⟨(idx + 1 + t) % n, Nat.mod_lt _ (by omega)⟩
      have hp_succ : (p.1 + 1) % n = (idx + 1 + (t + 1)) % n := by
        change ((idx + 1 + t) % n + 1) % n = (idx + 1 + (t + 1)) % n
        rw [Nat.mod_add_mod, Nat.add_assoc (idx + 1) t 1]
      refine ⟨?_, ?_⟩
      · change s((wVert t ht).val, (wVert (t + 1) htsucc).val) ∈ tourEdgeFinset T
        simp only [tourEdgeFinset_def, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨p, ?_⟩
        have hsnd : T[(p.1 + 1) % T.length]'(Nat.mod_lt _ (by omega)) =
            T[(idx + 1 + (t + 1)) % n]'(Nat.mod_lt _ (by omega)) := by
          simp only [n] at hp_succ ⊢
          simp only [hp_succ]
        simp only [wVert, p, hsnd]
      · intro heq
        have hv := congrArg Subtype.val heq
        simp only [wVert] at hv
        have hfin : p.1 = (idx + 1 + (t + 1)) % n := hinj_idx p.2 _ hv
        rw [← hp_succ] at hfin
        by_cases hlt : p.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hfin
          omega
        · have heqn : p.1 + 1 = n := by omega
          rw [heqn, Nat.mod_self] at hfin
          omega
  have hw_surj : ∀ u : W, ∃ (t : ℕ) (ht : t < n - 1), wVert t ht = u := by
    intro u
    obtain ⟨pos, hpos, hTpos⟩ := List.getElem_of_mem (hall_mem u.val)
    have hpos_ne : pos ≠ idx := fun h ↦ u.property (by subst h; exact hTpos.symm.trans hTidx)
    let t : ℕ := if idx < pos then pos - (idx + 1) else pos + n - (idx + 1)
    have ht : t < n - 1 := by simp only [t]; split_ifs <;> omega
    have hmod : (idx + 1 + t) % n = pos := by
      simp only [t]
      split_ifs with hlt
      · have h1 : idx + 1 + (pos - (idx + 1)) = pos := by omega
        rw [h1, Nat.mod_eq_of_lt hpos]
      · have h1 : idx + 1 + (pos + n - (idx + 1)) = n + pos := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hpos]
    refine ⟨t, ht, Subtype.ext ?_⟩
    simp [wVert, hmod, hTpos]
  have hconn : H.Connected := by
    have : Nonempty W := ⟨wVert 0 (by omega)⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨tu, htu, rfl⟩ := hw_surj u
    obtain ⟨tv, htv, rfl⟩ := hw_surj v
    exact (hw_reach tu htu).symm.trans (hw_reach tv htv)
  let TW_fin : Finset (Sym2 W) :=
    Finset.univ.filter fun e' ↦ e'.map Subtype.val ∈ tourEdgeFinset T
  have hTW_coe : (TW_fin : Set (Sym2 W)) = TW_set := by ext e'; simp [TW_fin, TW_set]
  have hedge : H.edgeSet = (TW_fin : Set (Sym2 W)) := by
    rw [hTW_coe, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e' he' ↦
      (⊤ : SimpleGraph W).not_isDiag_of_mem_edgeSet (hsub he')
  have himg : TW_fin.image (Sym2.map Subtype.val) =
      (tourEdgeFinset T).filter (fun e ↦ v₀ ∉ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, TW_fin]
    constructor
    · rintro ⟨e', he', rfl⟩
      refine ⟨he', ?_⟩
      rw [Sym2.mem_map]
      rintro ⟨u, -, hu⟩
      exact u.property hu
    · refine Sym2.ind (fun a b ⟨hab, hnot⟩ ↦ ?_) e
      have ha : a ≠ v₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_right a b)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa using hab, by simp⟩
  have hTW_card : TW_fin.card = n - 2 := by
    have hcard_img : TW_fin.card = ((tourEdgeFinset T).filter (fun e ↦ v₀ ∉ e)).card := by
      rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have htot : (tourEdgeFinset T).card = n := by
      rw [tourEdgeFinset_def, Finset.card_image_of_injective _ hinj_edge, Finset.card_fin]
    have hsplit := (tourEdgeFinset T).card_filter_add_card_filter_not (fun e ↦ v₀ ∈ e)
    omega
  change H.IsTree
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcardE : Nat.card H.edgeSet = TW_fin.card := by
    rw [hedge]
    exact Set.ncard_coe_finset TW_fin
  have hW_card : Fintype.card W = Fintype.card V - 1 := by simp [W]
  rw [hcardE, hTW_card, Nat.card_eq_fintype_card, hW_card]
  omega

/-- **Held–Karp Constrained Tour Lower Bound**: for any Hamiltonian tour `T` using edge `s(i, j)`
and any reference 1-tree `S`, `oneTreeCost w S + oneTreeAlpha v₀ w S i j` lower-bounds the tour
length of `T`. -/
theorem heldKarp_tour_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) {i j : V} {T : List V}
    (hcard : 3 ≤ Fintype.card V) (hne : i ≠ j)
    (hnd : T.Nodup) (hlen : T.length = Fintype.card V)
    (he : s(i, j) ∈ tourEdgeFinset T) :
    oneTreeCost w S + oneTreeAlpha v₀ w S i j hcard hne ≤
      cyclicTourLength (fun u v ↦ w s(u, v)) T := by
  rw [← oneTreeCost_tourEdgeFinset w hnd (by omega)]
  exact oneTreeCost_add_oneTreeAlpha_le hcard hne (isOneTree_tourEdgeFinset v₀ hcard hnd hlen) he

end ReducedCost

/-! ### Saturated Degree-Bounded Candidate Edge Sets -/

section CandidateSets

/-- Default `MAX_CANDIDATES` degree bound (`6`) in LKH-AMZ. -/
def defaultMaxCandidates : ℕ := 6

@[simp, grind =]
theorem defaultMaxCandidates_eq : defaultMaxCandidates = 6 := rfl

/-- Saturated candidate neighbor set at parameter `maxCand` with respect to eligible incident
neighbors `eligible` and reduced costs `alpha`: each `cand i` is a subset of `eligible i` of exact
cardinality `min maxCand (eligible i).card` whose members have `alpha i ·` values at most every
excluded eligible neighbor. -/
def IsCandidateSet {V : Type*} (maxCand : ℕ) (eligible : V → Finset V)
    (alpha : V → V → ℝ) (cand : V → Finset V) : Prop :=
  (∀ i, cand i ⊆ eligible i) ∧
    (∀ i, (cand i).card = min maxCand (eligible i).card) ∧
    ∀ i, ∀ j ∈ cand i, ∀ k ∈ eligible i, k ∉ cand i → alpha i j ≤ alpha i k

theorem isCandidateSet_def {V : Type*} (maxCand : ℕ) (eligible : V → Finset V)
    (alpha : V → V → ℝ) (cand : V → Finset V) :
    IsCandidateSet maxCand eligible alpha cand =
      ((∀ i, cand i ⊆ eligible i) ∧
        (∀ i, (cand i).card = min maxCand (eligible i).card) ∧
        ∀ i, ∀ j ∈ cand i, ∀ k ∈ eligible i, k ∉ cand i → alpha i j ≤ alpha i k) := rfl

/-- Exact saturation cardinality formula `(cand i).card = min maxCand (eligible i).card`. -/
theorem IsCandidateSet.card_eq_min {V : Type*} {maxCand : ℕ} {eligible : V → Finset V}
    {alpha : V → V → ℝ} {cand : V → Finset V}
    (h : IsCandidateSet maxCand eligible alpha cand) (i : V) :
    (cand i).card = min maxCand (eligible i).card := h.2.1 i

/-- Every node has at most `maxCand` incident candidate neighbors. -/
theorem IsCandidateSet.card_le {V : Type*} {maxCand : ℕ} {eligible : V → Finset V}
    {alpha : V → V → ℝ} {cand : V → Finset V}
    (h : IsCandidateSet maxCand eligible alpha cand) (i : V) :
    (cand i).card ≤ maxCand := by
  rw [h.card_eq_min i]
  exact Nat.min_le_left _ _

/-- Total directed candidate-edge count across a finite vertex set is at most `maxCand * |V|`. -/
theorem IsCandidateSet.sum_card_le {V : Type*} [Fintype V] {maxCand : ℕ}
    {eligible : V → Finset V} {alpha : V → V → ℝ} {cand : V → Finset V}
    (h : IsCandidateSet maxCand eligible alpha cand) :
    (∑ i : V, (cand i).card) ≤ maxCand * Fintype.card V := by
  calc ∑ i : V, (cand i).card
      ≤ ∑ _i : V, maxCand := Finset.sum_le_sum fun i _ ↦ h.card_le i
    _ = maxCand * Fintype.card V := by simp [Nat.mul_comm]

/-- Vacuous empty candidate families are rejected whenever `0 < maxCand` and at least one node has
a nonempty eligible neighbor set. -/
theorem not_isCandidateSet_empty {V : Type*} {maxCand : ℕ} {eligible : V → Finset V}
    {alpha : V → V → ℝ} (hpos : 0 < maxCand) (hne : ∃ i : V, (eligible i).Nonempty) :
    ¬ IsCandidateSet maxCand eligible alpha (fun _ ↦ ∅) := by
  intro h
  obtain ⟨i, hi⟩ := hne
  have hcard := h.card_eq_min i
  have hipos : 0 < (eligible i).card := Finset.card_pos.mpr hi
  simp only [Finset.card_empty] at hcard
  omega

private lemma exists_min_subset {V : Type*} (m : ℕ) (s : Finset V) (f : V → ℝ) :
    ∃ c : Finset V, c ⊆ s ∧ c.card = min m s.card ∧
      ∀ j ∈ c, ∀ k ∈ s, k ∉ c → f j ≤ f k := by
  classical
  induction m generalizing s with
  | zero =>
    exact ⟨∅, Finset.empty_subset s, by simp, by simp⟩
  | succ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨x, hxs, hxmin⟩ := Finset.exists_min_image s f hs
      obtain ⟨c', hc'sub, hc'card, hc'ord⟩ := ih (s.erase x)
      have hxnot : x ∉ c' := fun hxc' ↦ (Finset.mem_erase.mp (hc'sub hxc')).1 rfl
      refine ⟨insert x c', Finset.insert_subset hxs (hc'sub.trans (Finset.erase_subset x s)),
        ?_, ?_⟩
      · have herase : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hxs
        rw [Finset.card_insert_of_notMem hxnot, hc'card]
        omega
      · intro j hj k hks hknot
        have hkx : k ≠ x := fun h ↦ hknot (h ▸ Finset.mem_insert_self x c')
        have hkc' : k ∉ c' := fun h ↦ hknot (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hj with rfl | hjc'
        · exact hxmin k hks
        · exact hc'ord j hjc' k (Finset.mem_erase.mpr ⟨hkx, hks⟩) hkc'

/-- **Universal Existence of Saturated Candidate Edge Sets**: for any degree cap `maxCand`,
eligible-neighbor map `eligible`, and reduced-cost function `alpha`, there exists a candidate
neighbor family `cand` satisfying `IsCandidateSet maxCand eligible alpha cand`. -/
theorem exists_isCandidateSet {V : Type*} (maxCand : ℕ) (eligible : V → Finset V)
    (alpha : V → V → ℝ) :
    ∃ cand : V → Finset V, IsCandidateSet maxCand eligible alpha cand := by
  have hall : ∀ i : V, ∃ c : Finset V, c ⊆ eligible i ∧
      c.card = min maxCand (eligible i).card ∧
      ∀ j ∈ c, ∀ k ∈ eligible i, k ∉ c → alpha i j ≤ alpha i k :=
    fun i ↦ exists_min_subset maxCand (eligible i) (alpha i)
  choose cand hsub hcard hord using hall
  exact ⟨cand, hsub, hcard, hord⟩

end CandidateSets

/-! ### Concrete Intended-Domain Benchmark on `Fin 4` -/

section BenchmarkFin4

/-- Explicit edge weights on `Fin 4`: edges `{0, 1}`, `{0, 2}`, `{1, 2}`, `{2, 3}` have weight `1`,
`{1, 3}` has weight `3`, and `{0, 3}` has weight `4`. -/
def benchmarkFin4Weight (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 3) then 4
  else if e = s(1, 3) then 3
  else if e.IsDiag then 0
  else 1

theorem benchmarkFin4Weight_def (e : Sym2 (Fin 4)) :
    benchmarkFin4Weight e =
      if e = s(0, 3) then 4
      else if e = s(1, 3) then 3
      else if e.IsDiag then 0
      else 1 := rfl

private lemma one_le_benchmarkFin4Weight_of_not_isDiag {e : Sym2 (Fin 4)} (h : ¬ e.IsDiag) :
    1 ≤ benchmarkFin4Weight e := by
  rw [benchmarkFin4Weight_def]
  split_ifs <;> norm_num

/-- Reference minimum 1-tree `S* = {{0, 1}, {0, 2}, {1, 2}, {2, 3}}` on `Fin 4` anchored at `0`. -/
def benchmarkFin4MinOneTree : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(2, 3)}

theorem benchmarkFin4MinOneTree_def :
    benchmarkFin4MinOneTree = ({s(0, 1), s(0, 2), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := rfl

/-- `benchmarkFin4MinOneTree` is a genuine 1-tree on `Fin 4` anchored at `0`. -/
theorem isOneTree_benchmarkFin4MinOneTree : IsOneTree (0 : Fin 4) benchmarkFin4MinOneTree := by
  have heq : benchmarkFin4MinOneTree =
      mkStarOneTree (0 : Fin 4) ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    decide
  rw [heq]
  exact isOneTree_mkStarOneTree (0 : Fin 4) ⟨2, by decide⟩ (by decide)

/-- The reference 1-tree `benchmarkFin4MinOneTree` has total weight `4`. -/
@[simp, grind =]
theorem oneTreeCost_benchmarkFin4MinOneTree :
    oneTreeCost benchmarkFin4Weight benchmarkFin4MinOneTree = 4 := by
  rw [oneTreeCost_def, benchmarkFin4MinOneTree_def]
  have h01 : (s(0, 1) : Sym2 (Fin 4)) ∉ ({s(0, 2), s(1, 2), s(2, 3)} : Finset _) := by decide
  have h02 : (s(0, 2) : Sym2 (Fin 4)) ∉ ({s(1, 2), s(2, 3)} : Finset _) := by decide
  have h12 : (s(1, 2) : Sym2 (Fin 4)) ∉ ({s(2, 3)} : Finset _) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_insert h12, Finset.sum_singleton]
  have d01 : ¬ (s(0, 1) : Sym2 (Fin 4)).IsDiag := by decide
  have d02 : ¬ (s(0, 2) : Sym2 (Fin 4)).IsDiag := by decide
  have d12 : ¬ (s(1, 2) : Sym2 (Fin 4)).IsDiag := by decide
  have d23 : ¬ (s(2, 3) : Sym2 (Fin 4)).IsDiag := by decide
  have n1 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
  have n2 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(0, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
  have n3 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(1, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
  have n4 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
  simp only [benchmarkFin4Weight_def, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, n4.1, n4.2,
    d01, d02, d12, d23, ↓reduceIte]
  norm_num

/-- `benchmarkFin4MinOneTree` minimizes `oneTreeCost benchmarkFin4Weight` over all 1-trees on
`Fin 4` anchored at `0`. -/
theorem benchmarkFin4MinOneTree_isMin (S' : Finset (Sym2 (Fin 4)))
    (hS' : IsOneTree (0 : Fin 4) S') :
    oneTreeCost benchmarkFin4Weight benchmarkFin4MinOneTree ≤
      oneTreeCost benchmarkFin4Weight S' := by
  rw [oneTreeCost_benchmarkFin4MinOneTree, oneTreeCost_def]
  have hcard : S'.card = 4 := by simpa using hS'.card_eq
  calc (4 : ℝ)
      = ∑ _e ∈ S', (1 : ℝ) := by simp [hcard]
    _ ≤ ∑ e ∈ S', benchmarkFin4Weight e :=
        Finset.sum_le_sum fun e he ↦ one_le_benchmarkFin4Weight_of_not_isDiag (hS'.1 e he)

private lemma benchmarkFin4_cost_ge_add_three {S' : Finset (Sym2 (Fin 4))} {e₀ : Sym2 (Fin 4)}
    (hS' : IsOneTree (0 : Fin 4) S') (he₀ : e₀ ∈ S') :
    benchmarkFin4Weight e₀ + 3 ≤ oneTreeCost benchmarkFin4Weight S' := by
  rw [oneTreeCost_def, ← Finset.add_sum_erase _ _ he₀]
  have hcard : (S'.erase e₀).card = 3 := by
    have h4 : S'.card = 4 := by simpa using hS'.card_eq
    rw [Finset.card_erase_of_mem he₀, h4]
  have herase : (3 : ℝ) ≤ ∑ e ∈ S'.erase e₀, benchmarkFin4Weight e := by
    calc (3 : ℝ)
        = ∑ _e ∈ S'.erase e₀, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ e ∈ S'.erase e₀, benchmarkFin4Weight e :=
          Finset.sum_le_sum fun e he ↦
            one_le_benchmarkFin4Weight_of_not_isDiag (hS'.1 e (Finset.mem_of_mem_erase he))
  linarith

/-- Tree edge `s(0, 1)` has reduced cost `0` with respect to `benchmarkFin4MinOneTree`. -/
theorem oneTreeAlpha_benchmarkFin4_zero_one :
    oneTreeAlpha (0 : Fin 4) benchmarkFin4Weight benchmarkFin4MinOneTree 0 1
      (by decide) (by decide) = 0 :=
  oneTreeAlpha_eq_zero_of_mem (by decide) (by decide) isOneTree_benchmarkFin4MinOneTree
    (by decide) benchmarkFin4MinOneTree_isMin

/-- Non-tree edge `s(1, 3)` has strictly positive reduced cost `2` with respect to
`benchmarkFin4MinOneTree`. -/
theorem oneTreeAlpha_benchmarkFin4_one_three :
    oneTreeAlpha (0 : Fin 4) benchmarkFin4Weight benchmarkFin4MinOneTree 1 3
      (by decide) (by decide) = 2 := by
  apply le_antisymm
  · let S₁₃ : Finset (Sym2 (Fin 4)) :=
      mkStarOneTree (0 : Fin 4) ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    have hS₁₃ : IsOneTree (0 : Fin 4) S₁₃ :=
      isOneTree_mkStarOneTree (0 : Fin 4) ⟨1, by decide⟩ (by decide)
    have hmem : (s(1, 3) : Sym2 (Fin 4)) ∈ S₁₃ := by decide
    have hcost : oneTreeCost benchmarkFin4Weight S₁₃ = 6 := by
      have heq : S₁₃ = {s(0, 1), s(0, 2), s(1, 2), s(1, 3)} := by decide
      rw [heq, oneTreeCost_def]
      have h01 : (s(0, 1) : Sym2 (Fin 4)) ∉ ({s(0, 2), s(1, 2), s(1, 3)} : Finset _) := by decide
      have h02 : (s(0, 2) : Sym2 (Fin 4)) ∉ ({s(1, 2), s(1, 3)} : Finset _) := by decide
      have h12 : (s(1, 2) : Sym2 (Fin 4)) ∉ ({s(1, 3)} : Finset _) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_insert h12, Finset.sum_singleton]
      have d01 : ¬ (s(0, 1) : Sym2 (Fin 4)).IsDiag := by decide
      have d02 : ¬ (s(0, 2) : Sym2 (Fin 4)).IsDiag := by decide
      have d12 : ¬ (s(1, 2) : Sym2 (Fin 4)).IsDiag := by decide
      have n1 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      have n2 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(0, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      have n3 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(1, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      have n4 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(0, 3) := by decide
      simp only [benchmarkFin4Weight_def, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, n4,
        d01, d02, d12, ↓reduceIte]
      norm_num
    have hle := oneTreeAlpha_le_of_isOneTree_mem benchmarkFin4Weight benchmarkFin4MinOneTree
      (by decide) (by decide) hS₁₃ hmem
    rw [hcost, oneTreeCost_benchmarkFin4MinOneTree] at hle
    linarith
  · obtain ⟨S', hS', he, heq⟩ := exists_isOneTree_achieving_oneTreeAlpha
      (0 : Fin 4) benchmarkFin4Weight benchmarkFin4MinOneTree (i := 1) (j := 3)
      (by decide) (by decide)
    have hge := benchmarkFin4_cost_ge_add_three hS' he
    have hw13 : benchmarkFin4Weight s(1, 3) = 3 := by
      have n4 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(0, 3) := by decide
      simp [benchmarkFin4Weight_def, n4]
    rw [← heq, oneTreeCost_benchmarkFin4MinOneTree]
    linarith

/-- Non-tree edge `s(0, 3)` has strictly positive reduced cost `3` with respect to
`benchmarkFin4MinOneTree`. -/
theorem oneTreeAlpha_benchmarkFin4_zero_three :
    oneTreeAlpha (0 : Fin 4) benchmarkFin4Weight benchmarkFin4MinOneTree 0 3
      (by decide) (by decide) = 3 := by
  apply le_antisymm
  · let S₀₃ : Finset (Sym2 (Fin 4)) :=
      mkStarOneTree (0 : Fin 4) ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    have hS₀₃ : IsOneTree (0 : Fin 4) S₀₃ :=
      isOneTree_mkStarOneTree (0 : Fin 4) ⟨2, by decide⟩ (by decide)
    have hmem : (s(0, 3) : Sym2 (Fin 4)) ∈ S₀₃ := by decide
    have hcost : oneTreeCost benchmarkFin4Weight S₀₃ = 7 := by
      have heq : S₀₃ = {s(0, 1), s(0, 3), s(1, 2), s(2, 3)} := by decide
      rw [heq, oneTreeCost_def]
      have h01 : (s(0, 1) : Sym2 (Fin 4)) ∉ ({s(0, 3), s(1, 2), s(2, 3)} : Finset _) := by decide
      have h03 : (s(0, 3) : Sym2 (Fin 4)) ∉ ({s(1, 2), s(2, 3)} : Finset _) := by decide
      have h12 : (s(1, 2) : Sym2 (Fin 4)) ∉ ({s(2, 3)} : Finset _) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h03, Finset.sum_insert h12, Finset.sum_singleton]
      have d01 : ¬ (s(0, 1) : Sym2 (Fin 4)).IsDiag := by decide
      have d12 : ¬ (s(1, 2) : Sym2 (Fin 4)).IsDiag := by decide
      have d23 : ¬ (s(2, 3) : Sym2 (Fin 4)).IsDiag := by decide
      have n1 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      have n3 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(1, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      have n4 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 3) ∧ (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by
        decide
      simp only [benchmarkFin4Weight_def, n1.1, n1.2, n3.1, n3.2, n4.1, n4.2,
        d01, d12, d23, ↓reduceIte]
      norm_num
    have hle := oneTreeAlpha_le_of_isOneTree_mem benchmarkFin4Weight benchmarkFin4MinOneTree
      (by decide) (by decide) hS₀₃ hmem
    rw [hcost, oneTreeCost_benchmarkFin4MinOneTree] at hle
    linarith
  · obtain ⟨S', hS', he, heq⟩ := exists_isOneTree_achieving_oneTreeAlpha
      (0 : Fin 4) benchmarkFin4Weight benchmarkFin4MinOneTree (i := 0) (j := 3)
      (by decide) (by decide)
    have hge := benchmarkFin4_cost_ge_add_three hS' he
    have hw03 : benchmarkFin4Weight s(0, 3) = 4 := by simp [benchmarkFin4Weight_def]
    rw [← heq, oneTreeCost_benchmarkFin4MinOneTree]
    linarith

/-- Concrete degree-`2` saturated candidate neighbor family on `Fin 4` induced by
`oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree`. -/
def benchmarkFin4Candidates : Fin 4 → Finset (Fin 4)
  | 0 => {1, 2}
  | 1 => {0, 2}
  | 2 => {0, 1}
  | 3 => {1, 2}

theorem benchmarkFin4Candidates_def (i : Fin 4) :
    benchmarkFin4Candidates i =
      match i with
      | 0 => {1, 2}
      | 1 => {0, 2}
      | 2 => {0, 1}
      | 3 => {1, 2} := rfl

/-- `benchmarkFin4Candidates` satisfies `IsCandidateSet` at degree cap `2` for the genuine 1-tree
reduced costs on `Fin 4`, whereas the empty candidate map is rejected. -/
theorem isCandidateSet_benchmarkFin4Candidates :
    IsCandidateSet 2 (fun i : Fin 4 ↦ Finset.univ.erase i)
      (oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree)
      benchmarkFin4Candidates ∧
    ¬ IsCandidateSet 2 (fun i : Fin 4 ↦ Finset.univ.erase i)
      (oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree)
      (fun _ ↦ ∅) := by
  refine ⟨⟨?_, ?_, ?_⟩, not_isCandidateSet_empty (by decide) ⟨0, ⟨1, by decide⟩⟩⟩
  · decide
  · decide
  · have hcard : 3 ≤ Fintype.card (Fin 4) := by decide
    have h0_mem : ∀ u v : Fin 4, (hne : u ≠ v) → s(u, v) ∈ benchmarkFin4MinOneTree →
        oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree u v = 0 := by
      intro u v hne hmem
      rw [oneTreeAlphaFn_of_ne _ _ _ hcard hne]
      exact oneTreeAlpha_eq_zero_of_mem hcard hne isOneTree_benchmarkFin4MinOneTree hmem
        benchmarkFin4MinOneTree_isMin
    have h01 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 0 1 = 0 :=
      h0_mem 0 1 (by decide) (by decide)
    have h02 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 0 2 = 0 :=
      h0_mem 0 2 (by decide) (by decide)
    have h10 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 1 0 = 0 :=
      h0_mem 1 0 (by decide) (by decide)
    have h12 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 1 2 = 0 :=
      h0_mem 1 2 (by decide) (by decide)
    have h20 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 2 0 = 0 :=
      h0_mem 2 0 (by decide) (by decide)
    have h21 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 2 1 = 0 :=
      h0_mem 2 1 (by decide) (by decide)
    have h23 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 2 3 = 0 :=
      h0_mem 2 3 (by decide) (by decide)
    have h32 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 3 2 = 0 :=
      h0_mem 3 2 (by decide) (by decide)
    have h03 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 0 3 = 3 := by
      rw [oneTreeAlphaFn_of_ne _ _ _ hcard (by decide)]
      exact oneTreeAlpha_benchmarkFin4_zero_three
    have h30 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 3 0 = 3 := by
      rw [oneTreeAlphaFn_symm, h03]
    have h13 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 1 3 = 2 := by
      rw [oneTreeAlphaFn_of_ne _ _ _ hcard (by decide)]
      exact oneTreeAlpha_benchmarkFin4_one_three
    have h31 : oneTreeAlphaFn 0 benchmarkFin4Weight benchmarkFin4MinOneTree 3 1 = 2 := by
      rw [oneTreeAlphaFn_symm, h13]
    intro i j hj k hk hknot
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [benchmarkFin4Candidates]); norm_num

end BenchmarkFin4

end Papers.arxiv_2112_15192
