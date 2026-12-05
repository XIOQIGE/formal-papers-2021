module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.Defs

/-!
# Induced-Subproblem Reductions, Measure Drop, and Concrete Benchmarks

This module establishes the primitive color-update and vertex-deletion reductions (Rules R0--R4),
invariant preservation for `HasSubgraphRelaxedCondition`, the universal pointwise measure-drop lemma
`subScaledMeasure_add_le_of_killed`, the neighbor-fixing `3`-colorability equivalence
`fixVertexList`, and concrete degree-6 and mixed-degree benchmark witnesses.

## Main declarations

- **Color update and branching**: `colorUpdate`, `hasSubgraphListColoring_iff_exists_colorUpdate`,
  `hasSubgraphListColoring_iff_colorUpdate_or_sdiff`,
  `hasSubgraphListColoring_iff_colorUpdate_of_unit_or_pure`,
  `HasSubgraphRelaxedCondition.colorUpdate_erase`.
- **Degree-dominated and false-twin deletions (R0--R4)**:
  `hasSubgraphListColoring_iff_erase_of_subNeighbors_lt_card`,
  `hasSubgraphListColoring_iff_erase_of_subNeighbors_le_one`,
  `HasSubgraphRelaxedCondition.erase_of_forall_subNeighbors_le_two`,
  `erase_of_subNeighbors_le_one_and_le_two`,
  `HasSubgraphRelaxedCondition.erase_of_subNeighbors_subset_singleton`,
  `erase_of_subNeighbors_eq_singleton_high_slack`,
  `hasSubgraphListColoring_iff_erase_of_false_twin`, `erase_of_false_twin`.
- **Measure-drop calculus**: `subScaledMeasure_add_le_of_le_one`,
  `subScaledMeasure_add_le_of_killed`, `subScaledMeasure_mono`,
  `subScaledMeasure_add_one_le_of_notMem`.
- **Vertex-fixing 3-colorability reduction and benchmarks**: `fixVertexList`,
  `colorable_three_iff_hasListColoring_fixVertexList`,
  `colorable_three_iff_hasListColoring_fix_vertex`, `listSizeCount_fixVertexList_two`,
  `listSizeCount_fixVertexList_three`, `listExponent_fixVertexList`,
  `natCard_neighborSet_completeGraph_fin_seven`,
  `six_le_natCard_neighborSet_completeGraph_fin_seven`,
  `not_colorable_three_completeGraph_fin_seven`, `k333Graph`, `connected_k333Graph`,
  `natCard_neighborSet_k333Graph`, `colorable_three_k333Graph`, `mixedBenchGraph`,
  `mixedBenchList`, `not_forall_six_le_natCard_neighborSet_mixedBenchGraph`,
  `hasLowDegreeListTwoCondition_mixedBenchGraph`, `hasListColoring_mixedBenchGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`):
- Section 1, Corollary 2 (lines 182--186): `fixVertexList`,
  `colorable_three_iff_hasListColoring_fix_vertex`, `listSizeCount_fixVertexList_two`,
  `listSizeCount_fixVertexList_three`, `listExponent_fixVertexList`.
- Section 2 (lines 200--534): unit-list elimination, branching `colorUpdate`, degree-1 and
  false-twin list-2 deletions, and measure-drop calculus `subScaledMeasure_add_le_of_killed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

private lemma card_finset_fin_three_le (s : Finset (Fin 3)) : s.card ≤ 3 := by
  simpa using s.card_le_univ

private lemma eq_univ_of_card_fin_three {s : Finset (Fin 3)} (hs : s.card = 3) :
    s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)

/-! ### 1. Color Update, Branching, and Deletion Reductions (R0--R4) -/

section Reductions

variable {V : Type*}

/-- Updated list assignment obtained by assigning color `c` to `v` and removing `c` from the lists
of all neighbors of `v` in `G`. -/
noncomputable def colorUpdate (G : SimpleGraph V) (v : V) (c : Fin 3)
    (L : V → Finset (Fin 3)) : V → Finset (Fin 3) := by
  classical exact fun x ↦ if G.Adj v x then L x \ {c} else L x

lemma colorUpdate_def (G : SimpleGraph V) (v : V) (c : Fin 3) (L : V → Finset (Fin 3)) :
    colorUpdate G v c L = (by classical exact fun x ↦ if G.Adj v x then L x \ {c} else L x) :=
  by rfl

@[simp, grind =] theorem colorUpdate_of_adj {G : SimpleGraph V} {v x : V} (h : G.Adj v x)
    (c : Fin 3) (L : V → Finset (Fin 3)) : colorUpdate G v c L x = L x \ {c} := by
  classical simp [colorUpdate, h]

@[simp, grind =] theorem colorUpdate_of_not_adj {G : SimpleGraph V} {v x : V} (h : ¬ G.Adj v x)
    (c : Fin 3) (L : V → Finset (Fin 3)) : colorUpdate G v c L x = L x := by
  classical simp [colorUpdate, h]

/-- Updating neighbor lists around `v` leaves `L v` itself unchanged. -/
theorem colorUpdate_self (G : SimpleGraph V) (v : V) (c : Fin 3) (L : V → Finset (Fin 3)) :
    colorUpdate G v c L v = L v := colorUpdate_of_not_adj (G.loopless.irrefl v) c L

@[simp, grind =] theorem mem_colorUpdate {G : SimpleGraph V} {v x : V} {c d : Fin 3}
    {L : V → Finset (Fin 3)} :
    d ∈ colorUpdate G v c L x ↔ d ∈ L x ∧ (G.Adj v x → d ≠ c) := by
  classical by_cases h : G.Adj v x <;> simp [h]

/-- `colorUpdate` shrinks lists pointwise (`colorUpdate G v c L x ⊆ L x`). -/
theorem colorUpdate_subset (G : SimpleGraph V) (v : V) (c : Fin 3) (L : V → Finset (Fin 3))
    (x : V) : colorUpdate G v c L x ⊆ L x := fun _ hd ↦ (mem_colorUpdate.mp hd).1

/-- List cardinalities do not increase under `colorUpdate`. -/
theorem card_colorUpdate_le (G : SimpleGraph V) (v : V) (c : Fin 3) (L : V → Finset (Fin 3))
    (x : V) : (colorUpdate G v c L x).card ≤ (L x).card :=
  Finset.card_le_card (colorUpdate_subset G v c L x)

/-- List cardinalities drop by at most `1` under `colorUpdate`. -/
theorem sub_one_le_card_colorUpdate (G : SimpleGraph V) (v : V) (c : Fin 3)
    (L : V → Finset (Fin 3)) (x : V) : (L x).card - 1 ≤ (colorUpdate G v c L x).card := by
  classical
  by_cases h : G.Adj v x
  · rw [colorUpdate_of_adj h, Finset.sdiff_singleton_eq_erase]
    exact Finset.pred_card_le_card_erase
  · rw [colorUpdate_of_not_adj h]; omega

/-- If `c ∉ L x`, then `colorUpdate G v c L x = L x` even when `G.Adj v x`. -/
theorem colorUpdate_of_notMem {G : SimpleGraph V} {v x : V} {c : Fin 3} {L : V → Finset (Fin 3)}
    (hc : c ∉ L x) : colorUpdate G v c L x = L x := by
  ext d; simp only [mem_colorUpdate, and_iff_left_iff_imp]; rintro hd _ rfl; exact hc hd

/-- On a neighbor `x` of `v` with `c ∈ L x`, `colorUpdate` decreases `(L x).card` by `1`. -/
theorem card_colorUpdate_of_adj_of_mem {G : SimpleGraph V} {v x : V} {c : Fin 3}
    {L : V → Finset (Fin 3)} (hadj : G.Adj v x) (hc : c ∈ L x) :
    (colorUpdate G v c L x).card = (L x).card - 1 := by
  rw [colorUpdate_of_adj hadj, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hc]

/-- Every neighbor `x` of `v` with `(L x).card = 3` has list cardinality `2` after `colorUpdate`. -/
theorem card_colorUpdate_of_adj_of_card_eq_three {G : SimpleGraph V} {v x : V} (hadj : G.Adj v x)
    (c : Fin 3) {L : V → Finset (Fin 3)} (hx : (L x).card = 3) :
    (colorUpdate G v c L x).card = 2 := by
  rw [card_colorUpdate_of_adj_of_mem hadj (eq_univ_of_card_fin_three hx ▸ Finset.mem_univ c), hx]

/-- Removing the first color of a two-color list `{c₁, c₂}` (`c₁ ≠ c₂`) on a neighbor of `v`
leaves `{c₂}`. -/
theorem colorUpdate_pair_left {G : SimpleGraph V} {v x : V} {c₁ c₂ : Fin 3}
    {L : V → Finset (Fin 3)} (hadj : G.Adj v x) (hne : c₁ ≠ c₂) (hLx : L x = {c₁, c₂}) :
    colorUpdate G v c₁ L x = {c₂} := by
  ext d; simp only [mem_colorUpdate, hLx, Finset.mem_insert, Finset.mem_singleton, hadj,
    forall_const]
  exact ⟨fun ⟨h, hne'⟩ ↦ h.resolve_left hne', fun h ↦ ⟨Or.inr h, h ▸ hne.symm⟩⟩

/-- Removing the second color of a two-color list `{c₁, c₂}` (`c₁ ≠ c₂`) on a neighbor of `v`
leaves `{c₁}`. -/
theorem colorUpdate_pair_right {G : SimpleGraph V} {v x : V} {c₁ c₂ : Fin 3}
    {L : V → Finset (Fin 3)} (hadj : G.Adj v x) (hne : c₁ ≠ c₂) (hLx : L x = {c₁, c₂}) :
    colorUpdate G v c₂ L x = {c₁} :=
  colorUpdate_pair_left hadj hne.symm (by rw [hLx, Finset.pair_comm])

private lemma fn_update_valid_on {G : SimpleGraph V} {S : Finset V} {f : V → Fin 3} {u : V}
    {c : Fin 3} [DecidableEq V]
    (hfAdj : ∀ x ∈ S.erase u, ∀ y ∈ S.erase u, G.Adj x y → f x ≠ f y)
    (huAdj : ∀ y ∈ S, G.Adj u y → c ≠ f y) :
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Function.update f u c x ≠ Function.update f u c y := by
  intro x hx y hy hxy
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · exact absurd (hxu.trans hyu.symm) hxy.ne
  · subst hxu; simp only [Function.update_self, Function.update_of_ne hyu]; exact huAdj y hy hxy
  · subst hyu; simp only [Function.update_self, Function.update_of_ne hxu]
    exact (huAdj x hx hxy.symm).symm
  · simp only [Function.update_of_ne hxu, Function.update_of_ne hyu]
    exact hfAdj x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy

private lemma subNeighbors_eq_of_not_adj {G : SimpleGraph V} (S : Finset V)
    (L : V → Finset (Fin 3)) {u x : V} (hnadj : ¬ G.Adj u x) :
    subNeighbors G (by classical exact S.erase u) x = subNeighbors G S x ∧
      subListLeTwoNeighbors G (by classical exact S.erase u) L x =
        subListLeTwoNeighbors G S L x := by
  classical
  exact ⟨(subNeighbors_erase G S u x).trans
      (Finset.erase_eq_of_notMem fun huN ↦ hnadj (mem_subNeighbors.mp huN).2.symm),
    (subListLeTwoNeighbors_erase G S L u x).trans
      (Finset.erase_eq_of_notMem fun huN ↦ hnadj (mem_subListLeTwoNeighbors.mp huN).1.2.symm)⟩

/-- Exhaustive branching equivalence at a vertex `v ∈ S`: `(S, L)` is list-colorable in `G` if and
only if there exists `c ∈ L v` such that `(S.erase v, colorUpdate G v c L)` is list-colorable. -/
theorem hasSubgraphListColoring_iff_exists_colorUpdate {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) :
    HasSubgraphListColoring G S L ↔ ∃ c ∈ L v,
      HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v c L) := by
  classical
  rw [hasSubgraphListColoring_iff_exists_fn]
  constructor
  · rintro ⟨f, hfL, hfAdj⟩
    refine ⟨f v, hfL v hv, hasSubgraphListColoring_iff_exists_fn.mpr ⟨f, fun x hx ↦ ?_,
      fun x hx y hy ↦ hfAdj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩⟩
    have hxS := Finset.mem_of_mem_erase hx
    exact mem_colorUpdate.mpr ⟨hfL x hxS, fun hadj ↦ (hfAdj v hv x hxS hadj).symm⟩
  · rintro ⟨c, hc, hsub⟩
    rcases hasSubgraphListColoring_iff_exists_fn.mp hsub with ⟨f, hfL, hfAdj⟩
    refine ⟨Function.update f v c, fun x hx ↦ ?_, fn_update_valid_on hfAdj fun y hy hvy ↦ ?_⟩
    · by_cases hxv : x = v
      · subst hxv; simp [hc]
      · simp only [Function.update_of_ne hxv]
        exact (mem_colorUpdate.mp (hfL x (Finset.mem_erase.mpr ⟨hxv, hx⟩))).1
    · exact ((mem_colorUpdate.mp (hfL y (Finset.mem_erase.mpr ⟨hvy.ne', hy⟩))).2 hvy).symm

/-- Binary color-splitting equivalence at `v ∈ S`: either `v` receives color `c ∈ L v` or `c` is
removed from `L v`. -/
theorem hasSubgraphListColoring_iff_colorUpdate_or_sdiff {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} {c : Fin 3} (hv : v ∈ S) :
    HasSubgraphListColoring G S L ↔
      (c ∈ L v ∧
          HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v c L)) ∨
        HasSubgraphListColoring G S (by classical exact Function.update L v (L v \ {c})) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (hasSubgraphListColoring_iff_exists_colorUpdate hv).mp h with ⟨d, hdL, hdCol⟩
    by_cases hdc : d = c
    · exact hdc ▸ Or.inl ⟨hdL, hdCol⟩
    · refine Or.inr ((hasSubgraphListColoring_iff_exists_colorUpdate hv).mpr
        ⟨d, by simp [Function.update_self, hdL, hdc],
          (hasSubgraphListColoring_congr_list ?_).mp hdCol⟩)
      intro x hx; ext e; simp [mem_colorUpdate, Function.update_of_ne (Finset.mem_erase.mp hx).1]
  · rintro (⟨hcL, hcCol⟩ | hRest)
    · exact (hasSubgraphListColoring_iff_exists_colorUpdate hv).mpr ⟨c, hcL, hcCol⟩
    · refine hRest.mono_list fun x _ ↦ ?_; by_cases hxv : x = v <;> simp [hxv]

/-- **Rule R1 (Unit-list and pure-color dominance)**: if `u ∈ S`, `c ∈ L u`, and either
`L u = {c}` or `c` appears in no induced neighbor's list in `S`, then coloring `u` with `c`
is an exact equivalence. -/
theorem hasSubgraphListColoring_iff_colorUpdate_of_unit_or_pure {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} {u : V} {c : Fin 3}
    (hu : u ∈ S) (hc : c ∈ L u) (hdom : L u = {c} ∨ ∀ w ∈ subNeighbors G S u, c ∉ L w) :
    HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u) (colorUpdate G u c L) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ (hasSubgraphListColoring_iff_exists_colorUpdate hu).mpr ⟨c, hc, h⟩⟩
  rcases hdom with hunit | hpure
  · rcases (hasSubgraphListColoring_iff_exists_colorUpdate hu).mp h with ⟨d, hd, hcol⟩
    exact (Finset.mem_singleton.mp (hunit ▸ hd)) ▸ hcol
  · rcases hasSubgraphListColoring_iff_exists_fn.mp h with ⟨f, hfL, hfAdj⟩
    refine hasSubgraphListColoring_iff_exists_fn.mpr ⟨f, fun x hx ↦ ?_,
      fun x hx y hy ↦ hfAdj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
    have hxS := Finset.mem_of_mem_erase hx
    exact mem_colorUpdate.mpr ⟨hfL x hxS,
      fun hadj hfx ↦ hpure x (mem_subNeighbors.mpr ⟨hxS, hadj⟩) (hfx ▸ hfL x hxS)⟩

/-- **Op 1 Invariant Preservation**: assigning any color `c` to any vertex `v` and erasing `v`
preserves `HasSubgraphRelaxedCondition`. -/
theorem HasSubgraphRelaxedCondition.colorUpdate_erase {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L) (v : V) (c : Fin 3) :
    HasSubgraphRelaxedCondition G (by classical exact S.erase v) (colorUpdate G v c L) := by
  classical
  rw [hasSubgraphRelaxedCondition_iff] at hInv ⊢
  intro x hx hdeg hLx'
  have hxS := Finset.mem_of_mem_erase hx
  have hLx : (L x).card = 3 := by
    have := card_finset_fin_three_le (L x); have := card_colorUpdate_le G v c L x; omega
  have hnadj : ¬ G.Adj v x := fun hadj ↦ by
    have := card_colorUpdate_of_adj_of_card_eq_three hadj c hLx; omega
  have hN_eq := (subNeighbors_eq_of_not_adj S L hnadj).1
  have hsub : subListLeTwoNeighbors G S L x ⊆
      subListLeTwoNeighbors G (S.erase v) (colorUpdate G v c L) x := fun w hw ↦ by
    rcases mem_subListLeTwoNeighbors.mp hw with ⟨hwN, hw2⟩
    have hwN' : w ∈ subNeighbors G (S.erase v) x := hN_eq.symm ▸ mem_subNeighbors.mpr hwN
    exact mem_subListLeTwoNeighbors.mpr
      ⟨mem_subNeighbors.mp hwN', (card_colorUpdate_le G v c L w).trans hw2⟩
  exact (hInv x hxS (hN_eq ▸ hdeg) hLx).trans (Finset.card_le_card hsub)

/-- **Rule R0 Coloring Equivalence (Strict degree below list size)**: any vertex `u` whose induced
degree `(subNeighbors G S u).card` is strictly less than `(L u).card` can be deleted from `S`
without changing `HasSubgraphListColoring`. -/
theorem hasSubgraphListColoring_iff_erase_of_subNeighbors_lt_card {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} {u : V}
    (hlt : (subNeighbors G S u).card < (L u).card) :
    HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u) L := by
  classical
  refine ⟨fun h ↦ h.mono_finset (Finset.erase_subset u S), fun h ↦ ?_⟩
  rcases hasSubgraphListColoring_iff_exists_fn.mp h with ⟨f, hfL, hfAdj⟩
  have himg : ((subNeighbors G S u).image f).card < (L u).card :=
    lt_of_le_of_lt Finset.card_image_le hlt
  obtain ⟨c, hcL, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  refine hasSubgraphListColoring_iff_exists_fn.mpr
    ⟨Function.update f u c, fun x hx ↦ ?_, fn_update_valid_on hfAdj fun y hy huy heq ↦
      hcNot (Finset.mem_image.mpr ⟨y, mem_subNeighbors.mpr ⟨hy, huy⟩, heq.symm⟩)⟩
  by_cases hxu : x = u
  · subst hxu; simp [hcL]
  · simp [Function.update_of_ne hxu, hfL x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]

/-- **Rule R2a Coloring Equivalence**: a vertex `u` with `2 ≤ (L u).card` and at most `1` induced
neighbor in `S` can be deleted from `S` without changing `HasSubgraphListColoring`. -/
theorem hasSubgraphListColoring_iff_erase_of_subNeighbors_le_one {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} {u : V}
    (hLu : 2 ≤ (L u).card) (hdeg : (subNeighbors G S u).card ≤ 1) :
    HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u) L :=
  hasSubgraphListColoring_iff_erase_of_subNeighbors_lt_card (lt_of_le_of_lt hdeg (by omega))

/-- **Rules R2 & R4 Invariant Preservation**: deleting a vertex `u` that has no list-size-`3`
neighbor in `S` (`∀ w ∈ subNeighbors G S u, (L w).card ≤ 2`) preserves
`HasSubgraphRelaxedCondition`. -/
theorem HasSubgraphRelaxedCondition.erase_of_forall_subNeighbors_le_two {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L)
    {u : V} (hN2 : ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2) :
    HasSubgraphRelaxedCondition G (by classical exact S.erase u) L := by
  classical
  rw [hasSubgraphRelaxedCondition_iff] at hInv ⊢
  intro x hx hdeg hLx
  have hxS := Finset.mem_of_mem_erase hx
  have hnadj : ¬ G.Adj u x := fun hadj ↦ by
    have := hN2 x (mem_subNeighbors.mpr ⟨hxS, hadj⟩); omega
  rcases subNeighbors_eq_of_not_adj S L hnadj with ⟨hN_eq, hN2_eq⟩
  exact hN2_eq ▸ hInv x hxS (hN_eq ▸ hdeg) hLx

/-- **Combined Rule R2 (Low-degree list-2 deletion without size-3 neighbor)**: simultaneous
list-coloring equivalence and `HasSubgraphRelaxedCondition` preservation. -/
theorem erase_of_subNeighbors_le_one_and_le_two {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u : V} (hLu : 2 ≤ (L u).card)
    (hdeg : (subNeighbors G S u).card ≤ 1) (hN2 : ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2) :
    (HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G (by classical exact S.erase u) L) ∧
      (HasSubgraphRelaxedCondition G S L →
        HasSubgraphRelaxedCondition G (by classical exact S.erase u) L) :=
  ⟨hasSubgraphListColoring_iff_erase_of_subNeighbors_le_one hLu hdeg,
    fun hInv ↦ hInv.erase_of_forall_subNeighbors_le_two hN2⟩

/-- **Rule R3 Invariant Preservation**: if `subNeighbors G S u ⊆ {p}` where `p` has either induced
degree at least `7` or at least `4` list-size-`≤ 2` neighbors in `S`, then deleting `u` preserves
`HasSubgraphRelaxedCondition`. -/
theorem HasSubgraphRelaxedCondition.erase_of_subNeighbors_subset_singleton {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L)
    {u p : V} (hNu : subNeighbors G S u ⊆ {p})
    (hslack : 7 ≤ (subNeighbors G S p).card ∨ 4 ≤ (subListLeTwoNeighbors G S L p).card) :
    HasSubgraphRelaxedCondition G (by classical exact S.erase u) L := by
  classical
  rw [hasSubgraphRelaxedCondition_iff] at hInv ⊢
  intro x hx hdeg hLx
  have hxS := Finset.mem_of_mem_erase hx
  by_cases hadj : G.Adj u x
  · have hxp := Finset.mem_singleton.mp (hNu (mem_subNeighbors.mpr ⟨hxS, hadj⟩))
    subst hxp
    rcases hslack with h7 | h4
    · rw [subNeighbors_erase G S u x] at hdeg
      have := Finset.pred_card_le_card_erase (s := subNeighbors G S x) (a := u); omega
    · rw [subListLeTwoNeighbors_erase G S L u x]
      have := Finset.pred_card_le_card_erase (s := subListLeTwoNeighbors G S L x) (a := u); omega
  · rcases subNeighbors_eq_of_not_adj S L hadj with ⟨hN_eq, hN2_eq⟩
    exact hN2_eq ▸ hInv x hxS (hN_eq ▸ hdeg) hLx

/-- **Combined Rule R3 (Degree-1 list-2 deletion on high-slack neighbor)**: if `subNeighbors G S u`
is `{p}`, `2 ≤ (L u).card`, and `p` has induced degree `≥ 7` or `≥ 4` list-size-`≤ 2` neighbors,
deleting `u` preserves both list-colorability and `HasSubgraphRelaxedCondition`. -/
theorem erase_of_subNeighbors_eq_singleton_high_slack {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u p : V} (hLu : 2 ≤ (L u).card) (hNu : subNeighbors G S u = {p})
    (hslack : 7 ≤ (subNeighbors G S p).card ∨ 4 ≤ (subListLeTwoNeighbors G S L p).card) :
    (HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G (by classical exact S.erase u) L) ∧
      (HasSubgraphRelaxedCondition G S L →
        HasSubgraphRelaxedCondition G (by classical exact S.erase u) L) :=
  ⟨hasSubgraphListColoring_iff_erase_of_subNeighbors_le_one hLu (by simp [hNu]),
    fun hInv ↦ hInv.erase_of_subNeighbors_subset_singleton hNu.le hslack⟩

/-- **Rule R4 Coloring Equivalence (False-twin deletion)**: if `u₁ ∈ S`, `u₁ ≠ u₂`, `L u₁ ⊆ L u₂`,
and `subNeighbors G S u₂ ⊆ subNeighbors G S u₁`, then `u₂` can be deleted from `S` without
changing `HasSubgraphListColoring` (by copying the color of `u₁` onto `u₂`). -/
theorem hasSubgraphListColoring_iff_erase_of_false_twin {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u₁ u₂ : V} (hu₁ : u₁ ∈ S) (hne : u₁ ≠ u₂)
    (hL : L u₁ ⊆ L u₂) (hN : subNeighbors G S u₂ ⊆ subNeighbors G S u₁) :
    HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u₂) L := by
  classical
  refine ⟨fun h ↦ h.mono_finset (Finset.erase_subset u₂ S), fun h ↦ ?_⟩
  rcases hasSubgraphListColoring_iff_exists_fn.mp h with ⟨f, hfL, hfAdj⟩
  have hu₁' : u₁ ∈ S.erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
  refine hasSubgraphListColoring_iff_exists_fn.mpr
    ⟨Function.update f u₂ (f u₁), fun x hx ↦ ?_, fn_update_valid_on hfAdj fun y hy huy ↦
      hfAdj u₁ hu₁' y (Finset.mem_erase.mpr ⟨huy.ne', hy⟩)
        (mem_subNeighbors.mp (hN (mem_subNeighbors.mpr ⟨hy, huy⟩))).2⟩
  by_cases hxu₂ : x = u₂
  · subst hxu₂; simpa using hL (hfL u₁ hu₁')
  · simp [Function.update_of_ne hxu₂, hfL x (Finset.mem_erase.mpr ⟨hxu₂, hx⟩)]

/-- **Combined Rule R4 (False-twin list-2 deletion without size-3 neighbor)**: simultaneous
list-coloring equivalence and `HasSubgraphRelaxedCondition` preservation. -/
theorem erase_of_false_twin {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}
    {u₁ u₂ : V} (hu₁ : u₁ ∈ S) (hne : u₁ ≠ u₂) (hL : L u₁ ⊆ L u₂)
    (hN : subNeighbors G S u₂ ⊆ subNeighbors G S u₁)
    (hN2 : ∀ w ∈ subNeighbors G S u₂, (L w).card ≤ 2) :
    (HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G (by classical exact S.erase u₂) L) ∧
      (HasSubgraphRelaxedCondition G S L →
        HasSubgraphRelaxedCondition G (by classical exact S.erase u₂) L) :=
  ⟨hasSubgraphListColoring_iff_erase_of_false_twin hu₁ hne hL hN,
    fun hInv ↦ hInv.erase_of_forall_subNeighbors_le_two hN2⟩

/-- Pointwise measure-drop bound accounting for vertices in `K₃` dropping from list size `3` to
at most `2`, vertices in `K₃₁ ⊆ K₃` dropping to list size at most `1` (or leaving `S'`), and
vertices in `K₂` dropping from list size `2` to at most `1` (or leaving `S'`). -/
theorem subScaledMeasure_add_le_of_le_one {S' S : Finset V} {L' L : V → Finset (Fin 3)}
    {K₃ K₃₁ K₂ : Finset V} (hS : S' ⊆ S) (hL : ∀ x ∈ S', L' x ⊆ L x)
    (hK₃ : K₃ ⊆ subListSizeFinset S L 3) (hK₃₁ : K₃₁ ⊆ K₃) (hK₂ : K₂ ⊆ subListSizeFinset S L 2)
    (hd₃ : ∀ z ∈ K₃, z ∈ S' → (L' z).card ≤ 2) (hd₃₁ : ∀ z ∈ K₃₁, z ∈ S' → (L' z).card ≤ 1)
    (hd₂ : ∀ u ∈ K₂, u ∈ S' → (L' u).card ≤ 1) :
    subScaledMeasure S' L' + K₃.card + K₃₁.card + K₂.card ≤ subScaledMeasure S L := by
  classical
  have hK₃_sub := hK₃.trans (subListSizeFinset_subset S L 3)
  have hsum_S' : subScaledMeasure S' L' =
      ∑ x ∈ S, if x ∈ S' then listVertexWeight (L' x) else 0 := by
    rw [subScaledMeasure_eq_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hS]
  have hc : ∀ T : Finset V, T ⊆ S → T.card = ∑ x ∈ S, if x ∈ T then 1 else 0 := fun T hT ↦ by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]; simp
  rw [hsum_S', hc K₃ hK₃_sub, hc K₃₁ (hK₃₁.trans hK₃_sub),
    hc K₂ (hK₂.trans (subListSizeFinset_subset S L 2)), subScaledMeasure_eq_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hxK₃₁ : x ∈ K₃₁
  · have hx3 := (mem_subListSizeFinset.mp (hK₃ (hK₃₁ hxK₃₁))).2
    have hxNot2 : x ∉ K₂ := fun h ↦ by have := (mem_subListSizeFinset.mp (hK₂ h)).2; omega
    by_cases hxS' : x ∈ S'
    · simp [hK₃₁ hxK₃₁, hxK₃₁, hxNot2, hxS', listVertexWeight_of_card_eq_three hx3,
        listVertexWeight_of_card_le_one (hd₃₁ x hxK₃₁ hxS')]
    · simp [hK₃₁ hxK₃₁, hxK₃₁, hxNot2, hxS', listVertexWeight_of_card_eq_three hx3]
  · by_cases hxK₃ : x ∈ K₃
    · have hx3 := (mem_subListSizeFinset.mp (hK₃ hxK₃)).2
      have hxNot2 : x ∉ K₂ := fun h ↦ by have := (mem_subListSizeFinset.mp (hK₂ h)).2; omega
      simp only [hxK₃, hxK₃₁, hxNot2, ↓reduceIte, listVertexWeight_of_card_eq_three hx3]
      by_cases hxS' : x ∈ S'
      · simp only [hxS', ↓reduceIte]
        have := hd₃ x hxK₃ hxS'; rw [listVertexWeight_def]; split_ifs <;> omega
      · simp [hxS']
    · by_cases hxK₂ : x ∈ K₂
      · have hx2 := (mem_subListSizeFinset.mp (hK₂ hxK₂)).2
        by_cases hxS' : x ∈ S'
        · simp [hxK₃, hxK₃₁, hxK₂, hxS', listVertexWeight_of_card_eq_two hx2,
            listVertexWeight_of_card_le_one (hd₂ x hxK₂ hxS')]
        · simp [hxK₃, hxK₃₁, hxK₂, hxS', listVertexWeight_of_card_eq_two hx2]
      · by_cases hxS' : x ∈ S'
        · simp only [hxK₃, hxK₃₁, hxK₂, hxS', ↓reduceIte, add_zero]
          exact listVertexWeight_mono (hL x hxS')
        · simp [hxK₃, hxK₃₁, hxK₂, hxS']

/-- **Universal Pointwise Measure-Drop Lemma**: if `S' ⊆ S`, `∀ x ∈ S', L' x ⊆ L x`, every vertex
in `K₃ ⊆ subListSizeFinset S L 3` drops to list size at most `2` on `S'`, every vertex in
`K₃₁ ⊆ K₃` is removed from `S'`, and every vertex in `K₂ ⊆ subListSizeFinset S L 2` is removed from
`S'`, then `subScaledMeasure S' L' + K₃.card + K₃₁.card + K₂.card ≤ subScaledMeasure S L`. -/
theorem subScaledMeasure_add_le_of_killed {S' S : Finset V} {L' L : V → Finset (Fin 3)}
    {K₃ K₃₁ K₂ : Finset V} (hS : S' ⊆ S) (hL : ∀ x ∈ S', L' x ⊆ L x)
    (hK₃ : K₃ ⊆ subListSizeFinset S L 3) (hK₃₁ : K₃₁ ⊆ K₃) (hK₂ : K₂ ⊆ subListSizeFinset S L 2)
    (hd₃ : ∀ z ∈ K₃, z ∈ S' → (L' z).card ≤ 2) (hd₃₁ : ∀ z ∈ K₃₁, z ∉ S')
    (hd₂ : ∀ u ∈ K₂, u ∉ S') :
    subScaledMeasure S' L' + K₃.card + K₃₁.card + K₂.card ≤ subScaledMeasure S L :=
  subScaledMeasure_add_le_of_le_one hS hL hK₃ hK₃₁ hK₂ hd₃
    (fun z hz hzS' ↦ absurd hzS' (hd₃₁ z hz)) (fun u hu huS' ↦ absurd huS' (hd₂ u hu))

/-- Monotonicity of `subScaledMeasure` under vertex-set and list inclusion. -/
theorem subScaledMeasure_mono {S' S : Finset V} {L' L : V → Finset (Fin 3)}
    (hS : S' ⊆ S) (hL : ∀ x ∈ S', L' x ⊆ L x) :
    subScaledMeasure S' L' ≤ subScaledMeasure S L := by
  simpa using subScaledMeasure_add_le_of_killed (K₃ := ∅) (K₃₁ := ∅) (K₂ := ∅)
    hS hL (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
    (by simp) (by simp) (by simp)

/-- Strict drop of `subScaledMeasure` by at least `1` whenever some removed vertex `u ∈ S`,
`u ∉ S'` had `2 ≤ (L u).card`. -/
theorem subScaledMeasure_add_one_le_of_notMem {S' S : Finset V} {L' L : V → Finset (Fin 3)}
    {u : V} (hS : S' ⊆ S) (hL : ∀ x ∈ S', L' x ⊆ L x)
    (huS : u ∈ S) (huS' : u ∉ S') (hLu : 2 ≤ (L u).card) :
    subScaledMeasure S' L' + 1 ≤ subScaledMeasure S L := by
  have hu3 := card_finset_fin_three_le (L u)
  by_cases h3 : (L u).card = 3
  · simpa using subScaledMeasure_add_le_of_killed (K₃ := {u}) (K₃₁ := ∅) (K₂ := ∅)
      hS hL (Finset.singleton_subset_iff.mpr (mem_subListSizeFinset.mpr ⟨huS, h3⟩))
      (Finset.empty_subset _) (Finset.empty_subset _)
      (fun z hz hzS' ↦ absurd (Finset.mem_singleton.mp hz ▸ hzS') huS') (by simp) (by simp)
  · simpa using subScaledMeasure_add_le_of_killed (K₃ := ∅) (K₃₁ := ∅) (K₂ := {u})
      hS hL (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.singleton_subset_iff.mpr (mem_subListSizeFinset.mpr ⟨huS, by omega⟩))
      (by simp) (by simp) (fun z hz ↦ Finset.mem_singleton.mp hz ▸ huS')

end Reductions

/-! ### 2. Neighbor-Fixing 3-Colorability Reduction and Concrete Benchmarks -/

section FixVertexAndBenchmarks

variable {V : Type*}

/-- Canonical list assignment fixing a chosen vertex `v₀` to color `0`, restricting neighbors of
`v₀` to `{1, 2}`, and leaving `Finset.univ` on all non-neighbors of `v₀`. -/
noncomputable def fixVertexList (G : SimpleGraph V) (v₀ : V) : V → Finset (Fin 3) := by
  classical exact fun u ↦ if u = v₀ then {0} else if G.Adj v₀ u then {1, 2} else Finset.univ

lemma fixVertexList_def (G : SimpleGraph V) (v₀ : V) : fixVertexList G v₀ =
    (by classical exact
      fun u ↦ if u = v₀ then {0} else if G.Adj v₀ u then {1, 2} else Finset.univ) := by rfl

@[simp, grind =] theorem fixVertexList_self (G : SimpleGraph V) (v₀ : V) :
    fixVertexList G v₀ v₀ = {0} := by classical simp [fixVertexList]

@[simp, grind =] theorem fixVertexList_of_adj {G : SimpleGraph V} {v₀ u : V} (h : G.Adj v₀ u) :
    fixVertexList G v₀ u = {1, 2} := by classical simp [fixVertexList, h, h.ne']

@[simp, grind =] theorem fixVertexList_of_ne_of_not_adj {G : SimpleGraph V} {v₀ u : V}
    (hne : u ≠ v₀) (hnadj : ¬ G.Adj v₀ u) : fixVertexList G v₀ u = Finset.univ := by
  classical simp [fixVertexList, hne, hnadj]

/-- A simple graph `G` is `3`-colorable if and only if it admits an `L`-list coloring for
`fixVertexList G v₀` at an arbitrary vertex `v₀`. -/
theorem colorable_three_iff_hasListColoring_fixVertexList {G : SimpleGraph V} (v₀ : V) :
    G.Colorable 3 ↔ G.HasListColoring (fixVertexList G v₀) := by
  classical
  refine ⟨?_, fun ⟨C, _⟩ ↦ ⟨C⟩⟩
  rintro ⟨C⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (C v₀) 0
  have hmem12 : ∀ z : Fin 3, z ≠ 0 → z ∈ ({1, 2} : Finset (Fin 3)) := by decide
  refine ⟨Coloring.mk (fun u ↦ σ (C u)) fun h ↦ σ.injective.ne (C.valid h), fun u ↦ ?_⟩
  change σ (C u) ∈ fixVertexList G v₀ u
  by_cases huv₀ : u = v₀
  · subst huv₀; simp [σ]
  · by_cases hadj : G.Adj v₀ u
    · rw [fixVertexList_of_adj hadj]
      refine hmem12 (σ (C u)) ?_
      have h1 : σ (C u) ≠ σ (C v₀) := σ.injective.ne (C.valid hadj).symm
      simpa [σ] using h1
    · rw [fixVertexList_of_ne_of_not_adj huv₀ hadj]; exact Finset.mem_univ _

/-- Inline formulation of the neighbor-fixing equivalence reducing `G.Colorable 3` to
`G.HasListColoring` with `v₀` fixed to `{0}` and `N(v₀)` restricted to `{1, 2}`. -/
theorem colorable_three_iff_hasListColoring_fix_vertex {G : SimpleGraph V} (v₀ : V) :
    G.Colorable 3 ↔ G.HasListColoring (α := Fin 3)
      (by classical exact fun u ↦
        if u = v₀ then {0} else if G.Adj v₀ u then {1, 2} else Finset.univ) :=
  colorable_three_iff_hasListColoring_fixVertexList v₀

/-- In any finite simple graph `G`, `1 + Nat.card (G.neighborSet v₀) ≤ Fintype.card V`. -/
theorem one_add_natCard_neighborSet_le_card [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    1 + Nat.card (G.neighborSet v₀) ≤ Fintype.card V := by
  classical
  rw [← card_subNeighbors_univ G v₀]
  calc 1 + (subNeighbors G Finset.univ v₀).card
      = (insert v₀ (subNeighbors G Finset.univ v₀)).card := by
        rw [Finset.card_insert_of_notMem (notMem_subNeighbors_self G Finset.univ v₀), Nat.add_comm]
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

@[simp] theorem listSizeCount_fixVertexList_one [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    listSizeCount (fixVertexList G v₀) 1 = 1 := by
  classical
  have heq : listSizeFinset (fixVertexList G v₀) 1 = {v₀} := by
    ext u; simp only [mem_listSizeFinset, Finset.mem_singleton]
    by_cases huv₀ : u = v₀
    · subst huv₀; simp
    · by_cases hadj : G.Adj v₀ u <;> simp [huv₀, hadj]
  rw [listSizeCount_def, heq, Finset.card_singleton]

/-- Under `fixVertexList G v₀`, the number of list-size-`2` vertices equals the degree
`Nat.card (G.neighborSet v₀)`. -/
@[simp] theorem listSizeCount_fixVertexList_two [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    listSizeCount (fixVertexList G v₀) 2 = Nat.card (G.neighborSet v₀) := by
  classical
  have heq : listSizeFinset (fixVertexList G v₀) 2 = subNeighbors G Finset.univ v₀ := by
    ext u; simp only [mem_listSizeFinset, mem_subNeighbors, Finset.mem_univ, true_and]
    by_cases huv₀ : u = v₀
    · subst huv₀; simp
    · by_cases hadj : G.Adj v₀ u
      · simp [hadj]
      · simp [hadj, fixVertexList_of_ne_of_not_adj huv₀ hadj]
  rw [listSizeCount_def, heq, card_subNeighbors_univ]

/-- Under `fixVertexList G v₀`, the number of list-size-`3` vertices equals
`Fintype.card V - 1 - Nat.card (G.neighborSet v₀)`. -/
@[simp] theorem listSizeCount_fixVertexList_three [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    listSizeCount (fixVertexList G v₀) 3 = Fintype.card V - 1 - Nat.card (G.neighborSet v₀) := by
  classical
  have hunion : (Finset.univ : Finset V) =
      ({v₀} ∪ subNeighbors G Finset.univ v₀) ∪ listSizeFinset (fixVertexList G v₀) 3 := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, mem_subNeighbors,
      true_and, mem_listSizeFinset, true_iff]
    by_cases huv₀ : u = v₀
    · exact Or.inl (Or.inl huv₀)
    · by_cases hadj : G.Adj v₀ u
      · exact Or.inl (Or.inr hadj)
      · exact Or.inr (by simp [fixVertexList_of_ne_of_not_adj huv₀ hadj])
  have hdisj₁ := Finset.disjoint_singleton_left.mpr (notMem_subNeighbors_self G Finset.univ v₀)
  have hdisj₂ : Disjoint ({v₀} ∪ subNeighbors G Finset.univ v₀)
      (listSizeFinset (fixVertexList G v₀) 3) := by
    rw [Finset.disjoint_left]; intro u hu12 hu3
    have hc3 := mem_listSizeFinset.mp hu3
    rcases Finset.mem_union.mp hu12 with hu0 | huN
    · rw [Finset.mem_singleton.mp hu0] at hc3; simp at hc3
    · rw [fixVertexList_of_adj (mem_subNeighbors.mp huN).2] at hc3
      have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      omega
  have hcard : Fintype.card V =
      1 + Nat.card (G.neighborSet v₀) + listSizeCount (fixVertexList G v₀) 3 := by
    rw [← Finset.card_univ, hunion, Finset.card_union_of_disjoint hdisj₂,
      Finset.card_union_of_disjoint hdisj₁, Finset.card_singleton, card_subNeighbors_univ,
      card_listSizeFinset]
  omega

@[simp] theorem listExponent_fixVertexList [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    listExponent (fixVertexList G v₀) =
      (Fintype.card V : ℝ) - 1 - 0.5 * (Nat.card (G.neighborSet v₀) : ℝ) := by
  have := one_add_natCard_neighborSet_le_card G v₀
  rw [listExponent_def, listSizeCount_fixVertexList_three, listSizeCount_fixVertexList_two]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring

/-! #### Benchmark 1: Complete Graph $K_7$ (Minimum Degree `6`, Not `3`-Colorable) -/

/-- Every vertex of `completeGraph (Fin 7)` has degree `6`. -/
theorem natCard_neighborSet_completeGraph_fin_seven (v : Fin 7) :
    Nat.card ((completeGraph (Fin 7)).neighborSet v) = 6 := by
  rw [completeGraph_eq_top, natCard_neighborSet_eq_degree]; revert v; decide

/-- `completeGraph (Fin 7)` has minimum degree at least `6`. -/
theorem six_le_natCard_neighborSet_completeGraph_fin_seven (v : Fin 7) :
    6 ≤ Nat.card ((completeGraph (Fin 7)).neighborSet v) :=
  (natCard_neighborSet_completeGraph_fin_seven v).ge

/-- `completeGraph (Fin 7)` is not `3`-colorable. -/
theorem not_colorable_three_completeGraph_fin_seven :
    ¬ (completeGraph (Fin 7)).Colorable 3 := by
  rintro ⟨C⟩
  have hinj : Function.Injective C := fun u v huv ↦ by by_contra hne; exact C.valid hne huv
  have hle := Fintype.card_le_of_injective C hinj; simp at hle

/-! #### Benchmark 2: Complete Tripartite Graph $K_{3,3,3}$ on `Fin 9` -/

/-- The complete balanced tripartite graph $K_{3,3,3}$ on `Fin 9`, with parts given by residue
classes modulo `3`. -/
def k333Graph : SimpleGraph (Fin 9) where
  Adj i j := i.1 % 3 ≠ j.1 % 3
  symm := ⟨fun _ _ h ↦ Ne.symm h⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

@[simp, grind =] theorem k333Graph_adj {i j : Fin 9} : k333Graph.Adj i j ↔ i.1 % 3 ≠ j.1 % 3 :=
  by rfl

/-- `k333Graph` is connected. -/
theorem connected_k333Graph : k333Graph.Connected := by
  refine Connected.mk fun i j ↦ ?_
  by_cases hij : i.1 % 3 ≠ j.1 % 3
  · exact ⟨Walk.cons hij Walk.nil⟩
  · push Not at hij
    let k : Fin 9 := ⟨(i.1 + 1) % 3, by omega⟩
    have hik : k333Graph.Adj i k := by rw [k333Graph_adj]; change i.1 % 3 ≠ (i.1 + 1) % 3 % 3; omega
    have hkj : k333Graph.Adj k j := by rw [k333Graph_adj]; change (i.1 + 1) % 3 % 3 ≠ j.1 % 3; omega
    exact ⟨Walk.cons hik (Walk.cons hkj Walk.nil)⟩

/-- `k333Graph` is `6`-regular (`Nat.card (k333Graph.neighborSet v) = 6` for every `v : Fin 9`). -/
theorem natCard_neighborSet_k333Graph (v : Fin 9) :
    Nat.card (k333Graph.neighborSet v) = 6 := by
  let _ : DecidableRel k333Graph.Adj := fun i j ↦ decidable_of_iff' _ k333Graph_adj
  rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]; revert v; decide

/-- `k333Graph` is `3`-colorable. -/
theorem colorable_three_k333Graph : k333Graph.Colorable 3 :=
  ⟨Coloring.mk (fun i ↦ ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩) fun {_ _} hij heq ↦
    hij (congrArg Fin.val heq)⟩

/-! #### Benchmark 3: Mixed-Degree Witness on `Fin 10` -/

/-- Connected `10`-vertex graph formed by adjoining vertex `9` of degree `3` (adjacent to
`{0, 3, 6}`) to a copy of $K_{3,3,3}$ on `{0, …, 8}`, yielding vertex degrees `7` (three vertices),
`6` (six vertices), and `3` (one vertex). -/
def mixedBenchGraph : SimpleGraph (Fin 10) where
  Adj i j :=
    (i.1 < 9 ∧ j.1 < 9 ∧ i.1 % 3 ≠ j.1 % 3) ∨
      (i.1 = 9 ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 6)) ∨
      (j.1 = 9 ∧ (i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 6))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hi, hj, hmod⟩ | h1 | h2
    · exact Or.inl ⟨hj, hi, hmod.symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, hmod⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

@[simp, grind =] theorem mixedBenchGraph_adj {i j : Fin 10} :
    mixedBenchGraph.Adj i j ↔
      (i.1 < 9 ∧ j.1 < 9 ∧ i.1 % 3 ≠ j.1 % 3) ∨
        (i.1 = 9 ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 6)) ∨
        (j.1 = 9 ∧ (i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 6)) := by rfl

/-- List assignment on `Fin 10` giving `{0, 1}` (size `2`) to `{0, 3, 6}` and `Finset.univ` (size
`3`) to all remaining `7` vertices (including the degree-`3` vertex `9`). -/
def mixedBenchList (v : Fin 10) : Finset (Fin 3) :=
  if v.1 = 0 ∨ v.1 = 3 ∨ v.1 = 6 then {0, 1} else Finset.univ

lemma mixedBenchList_def (v : Fin 10) :
    mixedBenchList v = if v.1 = 0 ∨ v.1 = 3 ∨ v.1 = 6 then {0, 1} else Finset.univ := by rfl

/-- `mixedBenchGraph` is connected. -/
theorem connected_mixedBenchGraph : mixedBenchGraph.Connected := by
  let _ : DecidableRel mixedBenchGraph.Adj := fun i j ↦ decidable_of_iff' _ mixedBenchGraph_adj
  have hreach0 : ∀ v : Fin 10, mixedBenchGraph.Reachable 0 v := fun v ↦ by
    by_cases hv9 : v = 9
    · exact hv9 ▸ ⟨Walk.cons (by decide : mixedBenchGraph.Adj 0 9) Walk.nil⟩
    · by_cases hvmod : v.1 % 3 ≠ 0
      · have hadj : mixedBenchGraph.Adj 0 v := by
          rw [mixedBenchGraph_adj]; exact Or.inl ⟨by decide, by omega, hvmod.symm⟩
        exact ⟨Walk.cons hadj Walk.nil⟩
      · have h01 : mixedBenchGraph.Adj 0 1 := by decide
        have h1v : mixedBenchGraph.Adj 1 v := by
          rw [mixedBenchGraph_adj]; exact Or.inl ⟨by decide, by omega, by omega⟩
        exact ⟨Walk.cons h01 (Walk.cons h1v Walk.nil)⟩
  exact Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

/-- Vertex `9` in `mixedBenchGraph` has degree `3` and list size `3`. -/
theorem natCard_neighborSet_mixedBenchGraph_nine :
    Nat.card (mixedBenchGraph.neighborSet 9) = 3 ∧ (mixedBenchList 9).card = 3 := by
  let _ : DecidableRel mixedBenchGraph.Adj := fun i j ↦ decidable_of_iff' _ mixedBenchGraph_adj
  rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  simp only [mixedBenchList_def]; decide

/-- Every vertex of `mixedBenchGraph` has degree at least `3`. -/
theorem three_le_natCard_neighborSet_mixedBenchGraph (v : Fin 10) :
    3 ≤ Nat.card (mixedBenchGraph.neighborSet v) := by
  let _ : DecidableRel mixedBenchGraph.Adj := fun i j ↦ decidable_of_iff' _ mixedBenchGraph_adj
  rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]; revert v; decide

/-- `mixedBenchGraph` does not have minimum degree at least `6`. -/
theorem not_forall_six_le_natCard_neighborSet_mixedBenchGraph :
    ¬ ∀ v : Fin 10, 6 ≤ Nat.card (mixedBenchGraph.neighborSet v) := fun h ↦ by
  have := h 9; have := natCard_neighborSet_mixedBenchGraph_nine.1; omega

/-- `(mixedBenchGraph, mixedBenchList)` satisfies `HasLowDegreeListTwoCondition` non-vacuously. -/
theorem hasLowDegreeListTwoCondition_mixedBenchGraph :
    HasLowDegreeListTwoCondition mixedBenchGraph mixedBenchList := by
  let _ : DecidableRel mixedBenchGraph.Adj := fun i j ↦ decidable_of_iff' _ mixedBenchGraph_adj
  have h6 : ∀ u : Fin 10, u ≠ 9 → 6 ≤ (mixedBenchGraph.neighborFinset u).card := by decide
  rw [hasLowDegreeListTwoCondition_iff]
  intro v hdeg _
  have hv9 : v = 9 := by
    by_contra hne; have := h6 v hne
    rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree] at hdeg; omega
  subst hv9
  have hsub : ({0, 3, 6} : Finset (Fin 10)) ⊆
      listSizeNeighbors mixedBenchGraph mixedBenchList 2 9 := by
    intro w hw; rw [mem_listSizeNeighbors]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨by decide, by decide⟩
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact ⟨by decide, by decide⟩
      · rw [Finset.mem_singleton.mp hw'']; exact ⟨by decide, by decide⟩
  exact le_trans (by decide : 3 ≤ ({0, 3, 6} : Finset (Fin 10)).card) (Finset.card_le_card hsub)

/-- `mixedBenchGraph` admits a proper `mixedBenchList`-coloring. -/
theorem hasListColoring_mixedBenchGraph :
    mixedBenchGraph.HasListColoring mixedBenchList := by
  let _ : DecidableRel mixedBenchGraph.Adj := fun i j ↦ decidable_of_iff' _ mixedBenchGraph_adj
  let col : Fin 10 → Fin 3 := fun v ↦
    if v = 9 then 1 else ⟨v.1 % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk col ?_, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro v
    simp only [mixedBenchList_def]
    fin_cases v <;> decide

end FixVertexAndBenchmarks

end Papers.arxiv_2104_06547
