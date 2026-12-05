module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Einollahzadeh, M. A. Nematollahi, "An
   improved lower bound for the Seidel energy of tree graphs", arXiv:2109.04826,
   https://arxiv.org/abs/2109.04826. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04826.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Odd-Set Graph Structure and Edge Lower Bounds for Trees

This module formalizes the combinatorial tree theory from Section 2 of M. Einollahzadeh and
M. A. Nematollahi, *"An improved lower bound for the Seidel energy of tree graphs"*
(`arXiv:2109.04826v1`), under standard Lean axioms:

- **Bounds and attainment for `D(T)` (`maxAdjLeaves`)**:
  `1 ≤ maxAdjLeaves T ≤ T.maxDegree` for every tree of order `n ≥ 2`, with attainment on path
  graphs (`maxAdjLeaves (pathGraph n) = 1` for `n = 2` or `n ≥ 4`, and `2` for `n = 3`) and star
  graphs (`maxAdjLeaves (starGraph r) = Fintype.card V - 1 = (starGraph r).maxDegree`).
- **Classification of non-adjacent pairs in `Λ(T)`**:
  For every tree `T` of order `n ≥ 4` and distinct vertices `u ≠ v` with
  `¬ (oddSetGraph T).Adj u v`, exactly one of `IsCase1Pair T u v`, `IsCase2Pair T u v`, or
  `IsCase3Pair T u v` holds.
- **Size lower bound for `Λ(T)` and the odd-pair polynomial chain**:
  For every tree `T` of order `n ≥ 4` not isomorphic to `Sₙ`, `P₄`, `P₅`, or `P₆`,
  `2 * |E(Λ(T))| ≥ n (n - D(T))`, yielding the polynomial lower bound chain used in the main
  Seidel energy theorem.

## Source correspondence

Corresponds to Section 2 of
`An_improved_lower_bound_for_the_Seidel_energy_of_tree_graphs.tex`
(`arXiv:2109.04826v1`):
- Definition 3 bounds and attainment (lines 189–192): `one_le_maxAdjLeaves_of_isTree`,
  `maxAdjLeaves_bounds_of_isTree`, `maxAdjLeaves_starGraph`,
  `maxAdjLeaves_starGraph_eq_maxDegree`, `maxAdjLeaves_pathGraph_three`, `maxAdjLeaves_pathGraph`.
- Lemma 2 (``, lines 152–188): `nonadj_oddSetGraph_tree_cases`,
  `nonadj_oddSetGraph_tree_cases_exclusive`, `dist_eq_two_of_isCase1Pair`,
  `dist_eq_one_of_isCase2Pair`, `dist_eq_three_of_isCase3Pair`, `not_isCase1_and_isCase2`,
  `not_isCase1_and_isCase3`, `not_isCase2_and_isCase3`.
- Lemma 4 (``, lines 219–258): `isStarGraph_or_isType1Tree_of_isCase2Pair`,
  `iso_pathGraph_four_or_isType2Tree_of_isCase3Pair`, `card_edgeFinset_oddSetGraph_ge`,
  `card_edgeFinset_oddSetGraph_ge_real`.
- Equation `\eqref{p6}` polynomial chain (lines 285–288):
  `mul_sub_three_mul_sub_maxAdjLeaves_le`, `sq_sub_two_mul_sub_maxAdjLeaves_le`,
  `sq_sub_two_mul_sub_maxAdjLeaves_le_real`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2109_04826

/-! ### 1. Bounds and Attainment for `D(T)` (`maxAdjLeaves`) -/

section MaxAdjLeavesBounds

/-- Every tree of order at least `2` has `1 ≤ maxAdjLeaves T`. -/
theorem one_le_maxAdjLeaves_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    1 ≤ maxAdjLeaves T := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨v, huv, -⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hu
  have hmem : u ∈ (T.neighborFinset v).filter fun w ↦ T.degree w = 1 := by
    simp only [Finset.mem_filter, mem_neighborFinset]
    exact ⟨huv.symm, hu⟩
  have hpos : 1 ≤ adjLeafCount T v := by
    rw [adjLeafCount_def]
    exact Finset.card_pos.mpr ⟨u, hmem⟩
  exact hpos.trans (adjLeafCount_le_maxAdjLeaves T v)

/-- For every tree `T` of order at least `2`,
`1 ≤ maxAdjLeaves T ∧ maxAdjLeaves T ≤ T.maxDegree`. -/
theorem maxAdjLeaves_bounds_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    1 ≤ maxAdjLeaves T ∧ maxAdjLeaves T ≤ T.maxDegree :=
  ⟨one_le_maxAdjLeaves_of_isTree hT hn, maxAdjLeaves_le_maxDegree T⟩

/-- On any star graph `starGraph r`, `D(starGraph r) = |V| - 1`. -/
theorem maxAdjLeaves_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    maxAdjLeaves (starGraph r) = Fintype.card V - 1 := by
  have : Nonempty V := ⟨r⟩
  apply le_antisymm
  · have hlt := maxAdjLeaves_lt_card (starGraph r)
    omega
  · have hcenter : adjLeafCount (starGraph r) r = Fintype.card V - 1 := by
      rw [adjLeafCount_def]
      have hfilt :
          ((starGraph r).neighborFinset r).filter (fun w ↦ (starGraph r).degree w = 1) =
            (starGraph r).neighborFinset r := by
        refine Finset.filter_eq_self.mpr fun w hw ↦ ?_
        rw [mem_neighborFinset, starGraph_adj] at hw
        exact degree_starGraph_of_ne_center hw.1.symm
      rw [hfilt, card_neighborFinset_eq_degree, degree_starGraph_center]
    exact hcenter ▸ adjLeafCount_le_maxAdjLeaves (starGraph r) r

/-- On any star graph `starGraph r`, the upper bound `D(starGraph r) = Δ(starGraph r)` is
attained. -/
theorem maxAdjLeaves_starGraph_eq_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    maxAdjLeaves (starGraph r) = (starGraph r).maxDegree := by
  apply le_antisymm (maxAdjLeaves_le_maxDegree _)
  rw [maxAdjLeaves_starGraph]
  exact (starGraph r).maxDegree_le_of_forall_degree_le _ fun v ↦ by
    have := (starGraph r).degree_lt_card_verts v
    omega

/-- On the three-vertex path `P₃`, the middle vertex is adjacent to two leaves, so `D(P₃) = 2`. -/
theorem maxAdjLeaves_pathGraph_three : maxAdjLeaves (pathGraph 3) = 2 := by
  let e : pathGraph 3 ≃g starGraph (1 : Fin 3) :=
    ⟨Equiv.refl _, fun {x y} ↦ by
      fin_cases x <;> fin_cases y <;> simp [pathGraph_adj, starGraph_adj]⟩
  rw [maxAdjLeaves_of_iso e, maxAdjLeaves_starGraph]
  rfl

private lemma degree_pathGraph_internal {n : ℕ} {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) + 1 < n) :
    (pathGraph n).degree i ≠ 1 := by
  intro hdeg
  obtain ⟨w, -, huniq⟩ := (pathGraph n).degree_eq_one_iff_existsUnique_adj.mp hdeg
  let a : Fin n := ⟨(i : ℕ) - 1, by omega⟩
  let b : Fin n := ⟨(i : ℕ) + 1, hin⟩
  have ha : (pathGraph n).Adj i a := by
    rw [pathGraph_adj]
    right
    dsimp [a]
    omega
  have hb : (pathGraph n).Adj i b := by
    rw [pathGraph_adj]
    left
    rfl
  have haw : a = w := huniq a ha
  have hbw : b = w := huniq b hb
  have hab : (a : ℕ) = (b : ℕ) := congrArg Fin.val (haw.trans hbw.symm)
  dsimp [a, b] at hab
  omega

/-- On `Pₙ` for `n = 2` or `n ≥ 4`, the lower bound `D(Pₙ) = 1` is attained. -/
theorem maxAdjLeaves_pathGraph {n : ℕ} (hn : n = 2 ∨ 4 ≤ n) :
    maxAdjLeaves (pathGraph n) = 1 := by
  rcases hn with rfl | hn4
  · have hlt : maxAdjLeaves (pathGraph 2) < Fintype.card (Fin 2) := maxAdjLeaves_lt_card _
    have hge : 1 ≤ maxAdjLeaves (pathGraph 2) :=
      one_le_maxAdjLeaves_of_isTree (isTree_pathGraph_add_one 1) (by simp)
    simp only [Fintype.card_fin] at hlt
    omega
  · apply le_antisymm
    · rw [maxAdjLeaves_le_iff]
      intro v
      rw [adjLeafCount_def]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      simp only [Finset.mem_filter, mem_neighborFinset, pathGraph_adj] at ha hb
      have ha_end : (a : ℕ) = 0 ∨ (a : ℕ) + 1 = n := by
        by_contra hnot
        push Not at hnot
        exact degree_pathGraph_internal (by omega) (by omega) ha.2
      have hb_end : (b : ℕ) = 0 ∨ (b : ℕ) + 1 = n := by
        by_contra hnot
        push Not at hnot
        exact degree_pathGraph_internal (by omega) (by omega) hb.2
      ext
      omega
    · exact one_le_maxAdjLeaves_of_isTree ((isTree_pathGraph (n := n)).mpr (by omega))
        (by simp; omega)

end MaxAdjLeavesBounds

/-! ### 2. Classification of Non-Adjacent Pairs in `Λ(T)` -/

section NonAdjClassification

private lemma isTree_dist_eq_length_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    T.dist u v = p.length := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hpq : p = q := (hT.existsUnique_path u v).unique hp hq
  rw [hpq, hlen]

private lemma isTree_not_adj_of_isPath_length_ge_two {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ¬ T.Adj u v := by
  intro hadj
  have h1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  have h2 : T.dist u v = p.length := isTree_dist_eq_length_of_isPath hT hp
  omega

private lemma isPath_two {V : Type*} {T : SimpleGraph V} {u w v : V}
    (huw : T.Adj u w) (hwv : T.Adj w v) (huv : u ≠ v) :
    (Walk.cons huw (Walk.cons hwv Walk.nil)).IsPath := by
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
  · simp [hwv.ne]
  · simp [huw.ne, huv]

private lemma isPath_three {V : Type*} {T : SimpleGraph V} {u p₁ p₂ v : V}
    (h1 : T.Adj u p₁) (h2 : T.Adj p₁ p₂) (h3 : T.Adj p₂ v)
    (huv : u ≠ v) (hup₂ : u ≠ p₂) (hp₁v : p₁ ≠ v) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath := by
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩
  · simp [h3.ne]
  · simp [h2.ne, hp₁v]
  · simp [h1.ne, hup₂, huv]

/-- In a tree `T`, a Case 1 pair has distance `2`. -/
theorem dist_eq_two_of_isCase1Pair {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (h : IsCase1Pair T u v) :
    T.dist u v = 2 := by
  obtain ⟨huv, -, -, w, huw, hvw⟩ := (isCase1Pair_def T u v).mp h
  exact isTree_dist_eq_length_of_isPath hT (isPath_two huw hvw.symm huv)

/-- In any simple graph `T`, a Case 2 pair has distance `1`. -/
theorem dist_eq_one_of_isCase2Pair {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {u v : V} (h : IsCase2Pair T u v) :
    T.dist u v = 1 :=
  dist_eq_one_iff_adj.mpr ((isCase2Pair_def T u v).mp h).1

/-- In a tree `T`, a Case 3 pair has distance `3`. -/
theorem dist_eq_three_of_isCase3Pair {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (h : IsCase3Pair T u v) :
    T.dist u v = 3 := by
  obtain ⟨p₁, p₂, huv, _, hp₁v, hp₂u, _, _, h1, h2, h3, _, _, _, _⟩ :=
    (isCase3Pair_def T u v).mp h
  exact isTree_dist_eq_length_of_isPath hT (isPath_three h1 h2 h3 huv hp₂u.symm hp₁v)

/-- Cases 1 and 2 of the non-adjacent pair classification in `Λ(T)` are mutually exclusive. -/
theorem not_isCase1_and_isCase2 {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} :
    ¬ (IsCase1Pair T u v ∧ IsCase2Pair T u v) := by
  rintro ⟨h1, h2⟩
  have d1 := dist_eq_two_of_isCase1Pair hT h1
  have d2 := dist_eq_one_of_isCase2Pair h2
  omega

/-- Cases 1 and 3 of the non-adjacent pair classification in `Λ(T)` are mutually exclusive. -/
theorem not_isCase1_and_isCase3 {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} :
    ¬ (IsCase1Pair T u v ∧ IsCase3Pair T u v) := by
  rintro ⟨h1, h3⟩
  have d1 := dist_eq_two_of_isCase1Pair hT h1
  have d3 := dist_eq_three_of_isCase3Pair hT h3
  omega

/-- Cases 2 and 3 of the non-adjacent pair classification in `Λ(T)` are mutually exclusive. -/
theorem not_isCase2_and_isCase3 {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} :
    ¬ (IsCase2Pair T u v ∧ IsCase3Pair T u v) := by
  rintro ⟨h2, h3⟩
  have d2 := dist_eq_one_of_isCase2Pair h2
  have d3 := dist_eq_three_of_isCase3Pair hT h3
  omega

private lemma exists_outside_adj_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) {u v : V} :
    ∃ z : V, z ≠ u ∧ z ≠ v ∧ (T.Adj u z ∨ T.Adj v z) := by
  classical
  have hcard : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have hne : (Finset.univ \ ({u, v} : Finset V)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (Finset.univ \ ({u, v} : Finset V)).card = 0 := by simp [hemp]
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨z₀, hz₀⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hz₀
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u z₀
  rcases p with _ | @⟨_, w, _, huw, q⟩
  · exact (hz₀.1 rfl).elim
  · by_cases hwv : w = v
    · subst hwv
      rcases q with _ | @⟨_, w', _, hvw', q'⟩
      · exact (hz₀.2 rfl).elim
      · have hnodup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        obtain ⟨⟨-, huq'⟩, -⟩ := hnodup
        exact ⟨w', fun e ↦ huq' (e ▸ q'.start_mem_support), hvw'.ne.symm, Or.inr hvw'⟩
    · exact ⟨w, huw.ne.symm, hwv, Or.inl huw⟩

private lemma case2_of_dist_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    {u v : V} (huv_adj : T.Adj u v) (hnonadj : ¬ (oddSetGraph T).Adj u v) :
    IsCase2Pair T u v := by
  have huv : u ≠ v := huv_adj.ne
  have hno_both : ∀ z : V, ¬ (T.Adj u z ∧ T.Adj v z) := fun z ⟨huz, hvz⟩ ↦
    isTree_not_adj_of_isPath_length_ge_two hT (isPath_two huz hvz.symm huv) (by simp) huv_adj
  obtain ⟨z₀, hz₀u, hz₀v, hz₀adj⟩ := exists_outside_adj_pair hT hn (u := u) (v := v)
  have hall : ∀ z : V, z ≠ u → z ≠ v → ¬ (T.Adj u z ↔ T.Adj v z) := by
    rcases (not_oddSetGraph_adj_iff T huv).mp hnonadj with hsame | hdiff
    · exfalso
      have hiff := hsame z₀ hz₀u hz₀v
      rcases hz₀adj with huz₀ | hvz₀
      · exact hno_both z₀ ⟨huz₀, hiff.mp huz₀⟩
      · exact hno_both z₀ ⟨hiff.mpr hvz₀, hvz₀⟩
    · exact hdiff
  have hexact : ∀ z : V, z ≠ u → z ≠ v → (T.Adj u z ∨ T.Adj v z) := fun z hzu hzv ↦ by
    have := hall z hzu hzv
    tauto
  rw [isCase2Pair_def]
  refine ⟨huv_adj, fun z hzu hzv ↦ ⟨?_, hexact z hzu hzv⟩⟩
  rw [T.degree_eq_one_iff_existsUnique_adj]
  rcases hexact z hzu hzv with huz | hvz
  · refine ⟨u, huz.symm, fun y hy ↦ ?_⟩
    by_contra hyu
    have huy_ne : u ≠ y := fun e ↦ hyu e.symm
    have hyv : y ≠ v := fun e ↦ hno_both z ⟨huz, e ▸ hy.symm⟩
    rcases hexact y hyu hyv with huy | hvy
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two huz hy huy_ne)
        (by simp) huy
    · exact isTree_not_adj_of_isPath_length_ge_two hT
        (isPath_three huz hy hvy.symm huv huy_ne hzv) (by simp) huv_adj
  · refine ⟨v, hvz.symm, fun y hy ↦ ?_⟩
    by_contra hyv
    have hvy_ne : v ≠ y := fun e ↦ hyv e.symm
    have hyu : y ≠ u := fun e ↦ hno_both z ⟨e ▸ hy.symm, hvz⟩
    rcases hexact y hyu hyv with huy | hvy
    · exact isTree_not_adj_of_isPath_length_ge_two hT
        (isPath_three huy hy.symm hvz.symm huv hzu.symm hyv) (by simp) huv_adj
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two hvz hy hvy_ne)
        (by simp) hvy

private lemma case1_of_dist_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {u w v : V} (huw : T.Adj u w) (hwv : T.Adj w v)
    (hp : (Walk.cons huw (Walk.cons hwv Walk.nil)).IsPath)
    (hnonadj : ¬ (oddSetGraph T).Adj u v) :
    IsCase1Pair T u v := by
  have hnodup := hp.support_nodup
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨huw_ne, huv⟩, hwv_ne, -⟩ := hnodup
  have hwu : w ≠ u := fun e ↦ huw_ne e.symm
  have hnadj_uv : ¬ T.Adj u v := isTree_not_adj_of_isPath_length_ge_two hT hp (by simp)
  have hsame : ∀ z : V, z ≠ u → z ≠ v → (T.Adj u z ↔ T.Adj v z) := by
    rcases (not_oddSetGraph_adj_iff T huv).mp hnonadj with hsame | hdiff
    · exact hsame
    · exact ((hdiff w hwu hwv_ne) ⟨fun _ ↦ hwv.symm, fun _ ↦ huw⟩).elim
  have huniq_common : ∀ z : V, T.Adj u z → T.Adj v z → z = w := fun z huz hvz ↦ by
    have hpath_z : (Walk.cons huz (Walk.cons hvz.symm Walk.nil)).IsPath :=
      isPath_two huz hvz.symm huv
    have heq := (hT.existsUnique_path u v).unique hpath_z hp
    have hsup := congrArg Walk.support heq
    simpa using hsup
  rw [isCase1Pair_def]
  refine ⟨huv, ?_, ?_, w, huw, hwv.symm⟩
  · rw [T.degree_eq_one_iff_existsUnique_adj]
    refine ⟨w, huw, fun z huz ↦ ?_⟩
    have hzu : z ≠ u := huz.ne.symm
    have hzv : z ≠ v := fun e ↦ hnadj_uv (e ▸ huz)
    exact huniq_common z huz ((hsame z hzu hzv).mp huz)
  · rw [T.degree_eq_one_iff_existsUnique_adj]
    refine ⟨w, hwv.symm, fun z hvz ↦ ?_⟩
    have hzu : z ≠ u := fun e ↦ hnadj_uv (e ▸ hvz.symm)
    have hzv : z ≠ v := hvz.ne.symm
    exact huniq_common z ((hsame z hzu hzv).mpr hvz) hvz

private lemma degree_eq_two_of_neighborFinset_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {x a b : V} (hab : a ≠ b)
    (hxa : T.Adj x a) (hxb : T.Adj x b) (honly : ∀ y : V, T.Adj x y → y = a ∨ y = b) :
    T.degree x = 2 := by
  classical
  rw [← T.card_neighborFinset_eq_degree]
  have hset : T.neighborFinset x = {a, b} := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly y, fun h ↦ h.elim (fun e ↦ e ▸ hxa) (fun e ↦ e ▸ hxb)⟩
  rw [hset, Finset.card_pair hab]

private lemma case3_of_dist_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {u p₁ p₂ v : V} (h1 : T.Adj u p₁) (h2 : T.Adj p₁ p₂) (h3 : T.Adj p₂ v)
    (hp : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath)
    (hnonadj : ¬ (oddSetGraph T).Adj u v) :
    IsCase3Pair T u v := by
  have hnodup := hp.support_nodup
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨hup₁, hup₂, huv⟩, ⟨hp₁p₂, hp₁v⟩, hp₂v, -⟩ := hnodup
  have hp₁u : p₁ ≠ u := fun e ↦ hup₁ e.symm
  have hp₂u : p₂ ≠ u := fun e ↦ hup₂ e.symm
  have hnadj_vp₁ : ¬ T.Adj v p₁ := fun hvp₁ ↦
    isTree_not_adj_of_isPath_length_ge_two hT (isPath_two h2 h3 hp₁v) (by simp) hvp₁.symm
  have hnadj_up₂ : ¬ T.Adj u p₂ :=
    isTree_not_adj_of_isPath_length_ge_two hT (isPath_two h1 h2 hup₂) (by simp)
  have hno_both : ∀ z : V, ¬ (T.Adj u z ∧ T.Adj v z) := fun z ⟨huz, hvz⟩ ↦ by
    have hlen2 : T.dist u v = 2 := isTree_dist_eq_length_of_isPath hT (isPath_two huz hvz.symm huv)
    have hlen3 : T.dist u v = 3 := isTree_dist_eq_length_of_isPath hT hp
    omega
  have hdiff : ∀ z : V, z ≠ u → z ≠ v → ¬ (T.Adj u z ↔ T.Adj v z) := by
    rcases (not_oddSetGraph_adj_iff T huv).mp hnonadj with hsame | hdiff
    · exact (hnadj_vp₁ ((hsame p₁ hp₁u hp₁v).mp h1)).elim
    · exact hdiff
  have hexact : ∀ z : V, z ≠ u → z ≠ v → (T.Adj u z ∨ T.Adj v z) := fun z hzu hzv ↦ by
    have := hdiff z hzu hzv
    tauto
  have hp₁_only : ∀ y : V, T.Adj p₁ y → y = u ∨ y = p₂ := fun y hy ↦ by
    by_contra hnot
    push Not at hnot
    have hyv : y ≠ v := fun e ↦ hnadj_vp₁ (e ▸ hy.symm)
    rcases hexact y hnot.1 hyv with huy | hvy
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two h1 hy hnot.1.symm)
        (by simp) huy
    · have hq₁ : (Walk.cons hy (Walk.cons hvy.symm Walk.nil)).IsPath :=
        isPath_two hy hvy.symm hp₁v
      have hq₂ : (Walk.cons h2 (Walk.cons h3 Walk.nil)).IsPath := isPath_two h2 h3 hp₁v
      have heq := congrArg Walk.support ((hT.existsUnique_path p₁ v).unique hq₁ hq₂)
      exact hnot.2 (by simpa using heq)
  have hp₂_only : ∀ y : V, T.Adj p₂ y → y = p₁ ∨ y = v := fun y hy ↦ by
    by_contra hnot
    push Not at hnot
    have hyu : y ≠ u := fun e ↦ hnadj_up₂ (e ▸ hy.symm)
    rcases hexact y hyu hnot.2 with huy | hvy
    · have hq₁ : (Walk.cons huy (Walk.cons hy.symm Walk.nil)).IsPath :=
        isPath_two huy hy.symm hup₂
      have hq₂ : (Walk.cons h1 (Walk.cons h2 Walk.nil)).IsPath := isPath_two h1 h2 hup₂
      have heq := congrArg Walk.support ((hT.existsUnique_path u p₂).unique hq₁ hq₂)
      exact hnot.1 (by simpa using heq)
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two h3.symm hy hnot.2.symm)
        (by simp) hvy
  rw [isCase3Pair_def]
  refine ⟨p₁, p₂, huv, hp₁u, hp₁v, hp₂u, hp₂v, hp₁p₂, h1, h2, h3,
    isTree_not_adj_of_isPath_length_ge_two hT hp (by simp),
    degree_eq_two_of_neighborFinset_pair hup₂ h1.symm h2 hp₁_only,
    degree_eq_two_of_neighborFinset_pair hp₁v h2.symm h3 hp₂_only,
    fun z hzu hzv hzp₁ hzp₂ ↦ ⟨?_, hexact z hzu hzv⟩⟩
  rw [T.degree_eq_one_iff_existsUnique_adj]
  rcases hexact z hzu hzv with huz | hvz
  · refine ⟨u, huz.symm, fun y hy ↦ ?_⟩
    by_contra hyu
    have huy_ne : u ≠ y := fun e ↦ hyu e.symm
    have hyv : y ≠ v := fun e ↦ hno_both z ⟨huz, e ▸ hy.symm⟩
    rcases hexact y hyu hyv with huy | hvy
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two huz hy huy_ne)
        (by simp) huy
    · have hqz : (Walk.cons huz (Walk.cons hy (Walk.cons hvy.symm Walk.nil))).IsPath :=
        isPath_three huz hy hvy.symm huv huy_ne hzv
      have heq := congrArg Walk.support ((hT.existsUnique_path u v).unique hqz hp)
      simp only [Walk.support_cons, List.cons.injEq] at heq
      exact hzp₁ heq.2.1
  · refine ⟨v, hvz.symm, fun y hy ↦ ?_⟩
    by_contra hyv
    have hvy_ne : v ≠ y := fun e ↦ hyv e.symm
    have hyu : y ≠ u := fun e ↦ hno_both z ⟨e ▸ hy.symm, hvz⟩
    rcases hexact y hyu hyv with huy | hvy
    · have hqz : (Walk.cons huy (Walk.cons hy.symm (Walk.cons hvz.symm Walk.nil))).IsPath :=
        isPath_three huy hy.symm hvz.symm huv hzu.symm hyv
      have heq := congrArg Walk.support ((hT.existsUnique_path u v).unique hqz hp)
      simp only [Walk.support_cons, List.cons.injEq] at heq
      exact hzp₂ heq.2.2.1
    · exact isTree_not_adj_of_isPath_length_ge_two hT (isPath_two hvz hy hvy_ne)
        (by simp) hvy

/-- **Classification of non-adjacent pairs in `Λ(T)`**: for every tree `T` of order `n ≥ 4` and
distinct vertices `u ≠ v` non-adjacent in `Λ(T)`, at least one of Case 1, Case 2, or Case 3
occurs. -/
theorem nonadj_oddSetGraph_tree_cases {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hnonadj : ¬ (oddSetGraph T).Adj u v) :
    IsCase1Pair T u v ∨ IsCase2Pair T u v ∨ IsCase3Pair T u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  rcases p with _ | @⟨_, w, _, h1, p₁⟩
  · exact (huv rfl).elim
  · rcases p₁ with _ | @⟨_, x, _, h2, p₂⟩
    · exact Or.inr (Or.inl (case2_of_dist_one hT hn h1 hnonadj))
    · rcases p₂ with _ | @⟨_, y, _, h3, p₃⟩
      · exact Or.inl (case1_of_dist_two hT h1 h2 hp hnonadj)
      · rcases p₃ with _ | @⟨_, z, _, h4, p₄⟩
        · exact Or.inr (Or.inr (case3_of_dist_three hT h1 h2 h3 hp hnonadj))
        · exfalso
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          obtain ⟨⟨huw, hux, -⟩, ⟨-, -, hwp₄⟩, ⟨-, hxp₄⟩, -⟩ := hnodup
          have hv_mem : v ∈ p₄.support := p₄.end_mem_support
          have hwu : w ≠ u := fun e ↦ huw e.symm
          have hwv : w ≠ v := fun e ↦ hwp₄ (e ▸ hv_mem)
          have hxu : x ≠ u := fun e ↦ hux e.symm
          have hxv : x ≠ v := fun e ↦ hxp₄ (e ▸ hv_mem)
          have hp_wv : (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 p₄))).IsPath := hp.of_cons
          have hp_xv : (Walk.cons h3 (Walk.cons h4 p₄)).IsPath := hp_wv.of_cons
          have hnadj_vw : ¬ T.Adj v w := fun hvw ↦
            isTree_not_adj_of_isPath_length_ge_two hT hp_wv (by simp) hvw.symm
          have hnadj_ux : ¬ T.Adj u x :=
            isTree_not_adj_of_isPath_length_ge_two hT (isPath_two h1 h2 hux) (by simp)
          have hnadj_vx : ¬ T.Adj v x := fun hvx ↦
            isTree_not_adj_of_isPath_length_ge_two hT hp_xv (by simp) hvx.symm
          rcases (not_oddSetGraph_adj_iff T huv).mp hnonadj with hsame | hdiff
          · exact hnadj_vw ((hsame w hwu hwv).mp h1)
          · exact hdiff x hxu hxv ⟨fun h ↦ (hnadj_ux h).elim, fun h ↦ (hnadj_vx h).elim⟩

/-- **Exclusive classification of non-adjacent pairs in `Λ(T)`**: for every tree `T` of order
`n ≥ 4` and distinct `u ≠ v` with `¬ (oddSetGraph T).Adj u v`, **exactly one** of Case 1, Case 2,
or Case 3 holds. -/
theorem nonadj_oddSetGraph_tree_cases_exclusive {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hnonadj : ¬ (oddSetGraph T).Adj u v) :
    (IsCase1Pair T u v ∧ ¬ IsCase2Pair T u v ∧ ¬ IsCase3Pair T u v) ∨
      (¬ IsCase1Pair T u v ∧ IsCase2Pair T u v ∧ ¬ IsCase3Pair T u v) ∨
      (¬ IsCase1Pair T u v ∧ ¬ IsCase2Pair T u v ∧ IsCase3Pair T u v) := by
  have h12 := not_isCase1_and_isCase2 hT (u := u) (v := v)
  have h13 := not_isCase1_and_isCase3 hT (u := u) (v := v)
  have h23 := not_isCase2_and_isCase3 hT (u := u) (v := v)
  rcases nonadj_oddSetGraph_tree_cases T hT hn huv hnonadj with h1 | h2 | h3
  · exact Or.inl ⟨h1, fun h2 ↦ h12 ⟨h1, h2⟩, fun h3 ↦ h13 ⟨h1, h3⟩⟩
  · exact Or.inr (Or.inl ⟨fun h1 ↦ h12 ⟨h1, h2⟩, h2, fun h3 ↦ h23 ⟨h2, h3⟩⟩)
  · exact Or.inr (Or.inr ⟨fun h1 ↦ h13 ⟨h1, h3⟩, fun h2 ↦ h23 ⟨h2, h3⟩, h3⟩)

end NonAdjClassification

/-! ### 3. Size Lower Bound for `Λ(T)` -/

section OddSetSizeBound

private lemma deg_one_unique_neighbor {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x w₁ w₂ : V} (hd : T.degree x = 1)
    (h1 : T.Adj x w₁) (h2 : T.Adj x w₂) :
    w₁ = w₂ := by
  obtain ⟨w, -, huniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hd
  exact (huniq w₁ h1).trans (huniq w₂ h2).symm

private lemma nonempty_iso_pathGraph_of_chain {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = k)
    (f : Fin k → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    Nonempty (T ≃g pathGraph k) := by
  classical
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp [hcard]⟩
  let e : Fin k ≃ V := Equiv.ofBijective f hf_bij
  let H : SimpleGraph (Fin k) := T.comap e
  have hH_iso : H ≃g T := Iso.comap e T
  have hH_tree : H.IsTree := hH_iso.isTree_iff.mpr hT
  have hle : pathGraph k ≤ H := by
    intro i j hij
    rw [pathGraph_adj] at hij
    change T.Adj (f i) (f j)
    rcases hij with h1 | h2
    · have hi : (i : ℕ) + 1 < k := h1 ▸ j.isLt
      have hj_eq : (⟨(i : ℕ) + 1, hi⟩ : Fin k) = j := Fin.ext h1
      exact hj_eq ▸ hf_adj i hi
    · have hj : (j : ℕ) + 1 < k := h2 ▸ i.isLt
      have hi_eq : (⟨(j : ℕ) + 1, hj⟩ : Fin k) = i := Fin.ext h2
      exact hi_eq ▸ (hf_adj j hj).symm
  have hP_tree : (pathGraph k).IsTree := (isTree_pathGraph (n := k)).mpr (by omega)
  have hcard_eq : (pathGraph k).edgeFinset.card = H.edgeFinset.card := by
    have h1 := hP_tree.card_edgeFinset
    have h2 := hH_tree.card_edgeFinset
    omega
  have heq_finset : (pathGraph k).edgeFinset = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_subset_edgeFinset.mpr hle) (by omega)
  have heq : pathGraph k = H := edgeFinset_inj.mp heq_finset
  exact ⟨hH_iso.symm.trans (heq ▸ Iso.refl)⟩

/-- Any tree admitting a Case 2 pair is either a star graph or a Type 1 tree. -/
theorem isStarGraph_or_isType1Tree_of_isCase2Pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (h2 : IsCase2Pair T u v) :
    IsStarGraph T ∨ IsType1Tree T := by
  classical
  obtain ⟨huv_adj, hall⟩ := (isCase2Pair_def T u v).mp h2
  by_cases hu : ∃ x : V, x ≠ v ∧ T.Adj u x
  · by_cases hv : ∃ y : V, y ≠ u ∧ T.Adj v y
    · exact Or.inr ((isType1Tree_def T).mpr ⟨u, v, h2, hu, hv⟩)
    · push Not at hv
      left
      rw [isStarGraph_def]
      refine ⟨u, eq_starGraph_of_isUniversal_of_cliqueFree_three ?_ hT.isAcyclic.cliqueFree_three⟩
      intro z hzu
      by_cases hzv : z = v
      · exact hzv ▸ huv_adj
      · rcases (hall z hzu.symm hzv).2 with huz | hvz
        · exact huz
        · exact (hv z hzu.symm hvz).elim
  · push Not at hu
    left
    rw [isStarGraph_def]
    refine ⟨v, eq_starGraph_of_isUniversal_of_cliqueFree_three ?_ hT.isAcyclic.cliqueFree_three⟩
    intro z hzv
    by_cases hzu : z = u
    · exact hzu ▸ huv_adj.symm
    · rcases (hall z hzu hzv.symm).2 with huz | hvz
      · exact (hu z hzv.symm huz).elim
      · exact hvz

/-- Any tree of order at least `4` admitting a Case 3 pair is either isomorphic to `P₄` or a
Type 2 tree. -/
theorem iso_pathGraph_four_or_isType2Tree_of_isCase3Pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    {u v : V} (h3 : IsCase3Pair T u v) :
    Nonempty (T ≃g pathGraph 4) ∨ IsType2Tree T := by
  classical
  by_cases h5 : 5 ≤ Fintype.card V
  · exact Or.inr ((isType2Tree_def T).mpr ⟨u, v, h3, h5⟩)
  · left
    obtain ⟨p₁, p₂, huv, hp₁u, hp₁v, hp₂u, hp₂v, hp₁p₂, h1, h2, h3e, _, _, _, _⟩ :=
      (isCase3Pair_def T u v).mp h3
    let f : Fin 4 → V := ![u, p₁, p₂, v]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact (huv hij).elim | exact (huv hij.symm).elim |
          exact (hp₁u hij).elim | exact (hp₁u hij.symm).elim |
          exact (hp₁v hij).elim | exact (hp₁v hij.symm).elim |
          exact (hp₂u hij).elim | exact (hp₂u hij.symm).elim |
          exact (hp₂v hij).elim | exact (hp₂v hij.symm).elim |
          exact (hp₁p₂ hij).elim | exact (hp₁p₂ hij.symm).elim
    refine nonempty_iso_pathGraph_of_chain hT (by decide) (by omega) f hf_inj fun i hi ↦ ?_
    have hi' : i < 3 := by omega
    interval_cases i <;> simp [f, h1, h2, h3e]

private lemma type1Tree_structure {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (h1 : IsType1Tree T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4)) :
    ∃ (u v : V) (A B : Finset V),
      Disjoint A B ∧ 1 ≤ B.card ∧ B.card ≤ A.card ∧ 2 ≤ A.card ∧
      A.card + B.card + 2 = Fintype.card V ∧
      maxAdjLeaves T = A.card ∧
      ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y →
        (({x, y} : Finset V) = {u, v} ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
  obtain ⟨u₀, v₀, hc2₀, ⟨x₀, hx₀v, hux₀⟩, ⟨y₀, hy₀u, hvy₀⟩⟩ := (isType1Tree_def T).mp h1
  obtain ⟨huv₀, hall₀⟩ := (isCase2Pair_def T u₀ v₀).mp hc2₀
  let A₀ : Finset V := (T.neighborFinset u₀).erase v₀
  let B₀ : Finset V := (T.neighborFinset v₀).erase u₀
  have hswap : ∀ (u v : V) (A B : Finset V),
      A = (T.neighborFinset u).erase v → B = (T.neighborFinset v).erase u →
      IsCase2Pair T u v → 1 ≤ A.card → 1 ≤ B.card → B.card ≤ A.card →
      Disjoint A B ∧ 1 ≤ B.card ∧ B.card ≤ A.card ∧ 2 ≤ A.card ∧
      A.card + B.card + 2 = Fintype.card V ∧
      maxAdjLeaves T = A.card ∧
      ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y →
        (({x, y} : Finset V) = {u, v} ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
    intro u v A B hA hB hc2 hA1 hB1 hBA
    obtain ⟨huv_adj, hall⟩ := (isCase2Pair_def T u v).mp hc2
    have huv : u ≠ v := huv_adj.ne
    have hno_both : ∀ z : V, ¬ (T.Adj u z ∧ T.Adj v z) := fun z ⟨huz, hvz⟩ ↦
      isTree_not_adj_of_isPath_length_ge_two hT (isPath_two huz hvz.symm huv) (by simp) huv_adj
    have memA_iff : ∀ z : V, z ∈ A ↔ z ≠ v ∧ T.Adj u z := fun z ↦ by
      simp [hA, mem_neighborFinset]
    have memB_iff : ∀ z : V, z ∈ B ↔ z ≠ u ∧ T.Adj v z := fun z ↦ by
      simp [hB, mem_neighborFinset]
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦
      hno_both z ⟨((memA_iff z).mp hzA).2, ((memB_iff z).mp hzB).2⟩
    have hpart : A ∪ B = Finset.univ \ ({u, v} : Finset V) := by
      ext z
      simp only [Finset.mem_union, memA_iff, memB_iff, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      constructor
      · rintro (⟨hzv, huz⟩ | ⟨hzu, hvz⟩)
        · exact ⟨huz.ne.symm, hzv⟩
        · exact ⟨hzu, hvz.ne.symm⟩
      · rintro ⟨hzu, hzv⟩
        rcases (hall z hzu hzv).2 with huz | hvz
        · exact Or.inl ⟨hzv, huz⟩
        · exact Or.inr ⟨hzu, hvz⟩
    have hcard_sum : A.card + B.card + 2 = Fintype.card V := by
      have h1 := Finset.card_union_of_disjoint hdisj
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset V))
      rw [← hpart, h1, Finset.card_univ, Finset.card_pair huv] at h2
      omega
    have ha2 : 2 ≤ A.card := by
      by_contra ha_lt
      have ha1 : A.card = 1 := by omega
      have hb1 : B.card = 1 := by omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp ha1
      obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hb1
      have ha₀A : a₀ ∈ A := ha₀ ▸ Finset.mem_singleton_self a₀
      have hb₀B : b₀ ∈ B := hb₀ ▸ Finset.mem_singleton_self b₀
      obtain ⟨ha₀v, hua₀⟩ := (memA_iff a₀).mp ha₀A
      obtain ⟨hb₀u, hvb₀⟩ := (memB_iff b₀).mp hb₀B
      have ha₀b₀ : a₀ ≠ b₀ := fun e ↦ Finset.disjoint_left.mp hdisj ha₀A (e ▸ hb₀B)
      let f : Fin 4 → V := ![a₀, u, v, b₀]
      have hf_inj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
          first | rfl | exact (hua₀.ne hij).elim | exact (hua₀.ne hij.symm).elim |
            exact (ha₀v hij).elim | exact (ha₀v hij.symm).elim |
            exact (ha₀b₀ hij).elim | exact (ha₀b₀ hij.symm).elim |
            exact (huv hij).elim | exact (huv hij.symm).elim |
            exact (hb₀u hij.symm).elim | exact (hb₀u hij).elim |
            exact (hvb₀.ne hij).elim | exact (hvb₀.ne hij.symm).elim
      apply hP4
      refine nonempty_iso_pathGraph_of_chain hT (by decide) (by omega) f hf_inj fun i hi ↦ ?_
      have hi' : i < 3 := by omega
      interval_cases i <;> simp [f, hua₀.symm, huv_adj, hvb₀]
    have hdeg_z : ∀ z : V, z ≠ u → z ≠ v → T.degree z = 1 := fun z hzu hzv ↦ (hall z hzu hzv).1
    have hdeg_u : T.degree u = A.card + 1 := by
      rw [← T.card_neighborFinset_eq_degree, hA]
      have := Finset.card_erase_add_one ((mem_neighborFinset _ _ _).mpr huv_adj)
      omega
    have hdeg_v : T.degree v = B.card + 1 := by
      rw [← T.card_neighborFinset_eq_degree, hB]
      have := Finset.card_erase_add_one ((mem_neighborFinset _ _ _).mpr huv_adj.symm)
      omega
    have hmax : maxAdjLeaves T = A.card := by
      apply le_antisymm
      · rw [maxAdjLeaves_le_iff]
        intro w
        by_cases hwu : w = u
        · rw [hwu, adjLeafCount_def]
          have hsub : ((T.neighborFinset u).filter fun z ↦ T.degree z = 1) ⊆ A := by
            intro z hz
            simp only [Finset.mem_filter, mem_neighborFinset] at hz
            rw [memA_iff]
            exact ⟨fun e ↦ by rw [e] at hz; omega, hz.1⟩
          exact Finset.card_le_card hsub
        · by_cases hwv : w = v
          · rw [hwv, adjLeafCount_def]
            have hsub : ((T.neighborFinset v).filter fun z ↦ T.degree z = 1) ⊆ B := by
              intro z hz
              simp only [Finset.mem_filter, mem_neighborFinset] at hz
              rw [memB_iff]
              exact ⟨fun e ↦ by rw [e] at hz; omega, hz.1⟩
            exact (Finset.card_le_card hsub).trans hBA
          · have hle1 : adjLeafCount T w ≤ 1 := (hdeg_z w hwu hwv) ▸ adjLeafCount_le_degree T w
            omega
      · have hsub : A ⊆ (T.neighborFinset u).filter fun z ↦ T.degree z = 1 := by
          intro z hz
          obtain ⟨hzv, huz⟩ := (memA_iff z).mp hz
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨huz, hdeg_z z huz.ne.symm hzv⟩
        have hle : A.card ≤ adjLeafCount T u := by
          rw [adjLeafCount_def]
          exact Finset.card_le_card hsub
        exact hle.trans (adjLeafCount_le_maxAdjLeaves T u)
    refine ⟨hdisj, hB1, hBA, ha2, hcard_sum, hmax, fun x y hxy hnonadj ↦ ?_⟩
    rcases nonadj_oddSetGraph_tree_cases T hT (by omega) hxy hnonadj with hc1 | hc2' | hc3'
    · obtain ⟨_, hdx, hdy, w, hxw, hyw⟩ := (isCase1Pair_def T x y).mp hc1
      have hxu : x ≠ u := fun e ↦ by rw [e] at hdx; omega
      have hxv : x ≠ v := fun e ↦ by rw [e] at hdx; omega
      have hyu : y ≠ u := fun e ↦ by rw [e] at hdy; omega
      have hyv : y ≠ v := fun e ↦ by rw [e] at hdy; omega
      rcases (hall x hxu hxv).2 with hux | hvx
      · have hwu : w = u := deg_one_unique_neighbor hdx hxw hux.symm
        rw [hwu] at hyw
        exact Or.inr (Or.inl ⟨(memA_iff x).mpr ⟨hxv, hux⟩, (memA_iff y).mpr ⟨hyv, hyw.symm⟩⟩)
      · have hwv : w = v := deg_one_unique_neighbor hdx hxw hvx.symm
        rw [hwv] at hyw
        exact Or.inr (Or.inr ⟨(memB_iff x).mpr ⟨hxu, hvx⟩, (memB_iff y).mpr ⟨hyu, hyw.symm⟩⟩)
    · obtain ⟨_, hall'⟩ := (isCase2Pair_def T x y).mp hc2'
      have hx_uv : x = u ∨ x = v := by
        by_contra hnot
        push Not at hnot
        by_cases hyu : y = u
        · have := (hall' v hnot.2.symm (hyu ▸ huv.symm)).1
          omega
        · have := (hall' u hnot.1.symm (fun e ↦ hyu e.symm)).1
          omega
      have hy_uv : y = u ∨ y = v := by
        by_contra hnot
        push Not at hnot
        by_cases hxu : x = u
        · have := (hall' v (hxu ▸ huv.symm) hnot.2.symm).1
          omega
        · have := (hall' u (fun e ↦ hxu e.symm) hnot.1.symm).1
          omega
      left
      rcases hx_uv with hxu | hxv <;> rcases hy_uv with hyu | hyv
      · exact (hxy (hxu.trans hyu.symm)).elim
      · rw [hxu, hyv]
      · rw [hxv, hyu, Finset.pair_comm]
      · exact (hxy (hxv.trans hyv.symm)).elim
    · exfalso
      obtain ⟨q₁, q₂, _, _, _, _, _, _, _, _, _, _, hq₁_deg, hq₂_deg, hq_rest⟩ :=
        (isCase3Pair_def T x y).mp hc3'
      have hu_mem : u = x ∨ u = y ∨ u = q₁ ∨ u = q₂ := by
        by_contra hnot
        push Not at hnot
        have := (hq_rest u hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2).1
        omega
      rcases hu_mem with hux | huy | huq₁ | huq₂
      · rw [← hux] at hc3'
        have hdist : T.dist u y = 3 := dist_eq_three_of_isCase3Pair hT hc3'
        by_cases hyv : y = v
        · rw [hyv] at hdist
          have h1d : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv_adj
          omega
        · have hyu : y ≠ u := fun e ↦ hxy (hux.symm.trans e.symm)
          rcases (hall y hyu hyv).2 with huy' | hvy'
          · have h1d : T.dist u y = 1 := dist_eq_one_iff_adj.mpr huy'
            omega
          · have h2d : T.dist u y = 2 :=
              isTree_dist_eq_length_of_isPath hT (isPath_two huv_adj hvy' hyu.symm)
            omega
      · rw [← huy] at hc3'
        have hdist : T.dist x u = 3 := dist_eq_three_of_isCase3Pair hT hc3'
        by_cases hxv : x = v
        · rw [hxv] at hdist
          have h1d : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv_adj.symm
          omega
        · have hxu : x ≠ u := fun e ↦ hxy (e.trans huy)
          rcases (hall x hxu hxv).2 with hux' | hvx'
          · have h1d : T.dist x u = 1 := dist_eq_one_iff_adj.mpr hux'.symm
            omega
          · have h2d : T.dist x u = 2 :=
              isTree_dist_eq_length_of_isPath hT (isPath_two hvx'.symm huv_adj.symm hxu)
            omega
      · rw [← huq₁] at hq₁_deg; omega
      · rw [← huq₂] at hq₂_deg; omega
  have hA₀1 : 1 ≤ A₀.card := Finset.card_pos.mpr ⟨x₀, by simp [A₀, mem_neighborFinset, hx₀v, hux₀]⟩
  have hB₀1 : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨y₀, by simp [B₀, mem_neighborFinset, hy₀u, hvy₀]⟩
  by_cases hle : B₀.card ≤ A₀.card
  · exact ⟨u₀, v₀, A₀, B₀, hswap u₀ v₀ A₀ B₀ rfl rfl hc2₀ hA₀1 hB₀1 hle⟩
  · have hc2_sym : IsCase2Pair T v₀ u₀ := by
      rw [isCase2Pair_def]
      exact ⟨huv₀.symm, fun z hzv hzu ↦ ⟨(hall₀ z hzu hzv).1, (hall₀ z hzu hzv).2.symm⟩⟩
    exact ⟨v₀, u₀, B₀, A₀, hswap v₀ u₀ B₀ A₀ rfl rfl hc2_sym hB₀1 hA₀1 (by omega)⟩

private lemma type2Tree_structure {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (h2 : IsType2Tree T)
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5)) (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    ∃ (u v : V) (A B : Finset V),
      Disjoint A B ∧ B.card ≤ A.card ∧ 2 ≤ A.card ∧
      A.card + B.card + 4 = Fintype.card V ∧
      maxAdjLeaves T = A.card ∧
      ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y →
        (({x, y} : Finset V) = {u, v} ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
  obtain ⟨u₀, v₀, hc3₀, hn5⟩ := (isType2Tree_def T).mp h2
  obtain ⟨p₁₀, p₂₀, huv₀, hp₁u₀, hp₁v₀, hp₂u₀, hp₂v₀, hp₁p₂₀, h1₀, h2₀, h3₀, _, hp₁d₀, hp₂d₀,
      hall₀⟩ :=
    (isCase3Pair_def T u₀ v₀).mp hc3₀
  let A₀ : Finset V := (T.neighborFinset u₀).erase p₁₀
  let B₀ : Finset V := (T.neighborFinset v₀).erase p₂₀
  have hswap : ∀ (u v p₁ p₂ : V) (A B : Finset V),
      A = (T.neighborFinset u).erase p₁ → B = (T.neighborFinset v).erase p₂ →
      u ≠ v → p₁ ≠ u → p₁ ≠ v → p₂ ≠ u → p₂ ≠ v → p₁ ≠ p₂ →
      T.Adj u p₁ → T.Adj p₁ p₂ → T.Adj p₂ v → T.degree p₁ = 2 → T.degree p₂ = 2 →
      (∀ z : V, z ≠ u → z ≠ v → z ≠ p₁ → z ≠ p₂ → T.degree z = 1 ∧ (T.Adj u z ∨ T.Adj v z)) →
      B.card ≤ A.card →
      Disjoint A B ∧ B.card ≤ A.card ∧ 2 ≤ A.card ∧
      A.card + B.card + 4 = Fintype.card V ∧
      maxAdjLeaves T = A.card ∧
      ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y →
        (({x, y} : Finset V) = {u, v} ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
    intro u v p₁ p₂ A B hA hB huv hp₁u hp₁v hp₂u hp₂v hp₁p₂ h1 h2e h3e hp₁d hp₂d hall hBA
    have hp : (Walk.cons h1 (Walk.cons h2e (Walk.cons h3e Walk.nil))).IsPath :=
      isPath_three h1 h2e h3e huv hp₂u.symm hp₁v
    have hno_both : ∀ z : V, ¬ (T.Adj u z ∧ T.Adj v z) := fun z ⟨huz, hvz⟩ ↦ by
      have d2 : T.dist u v = 2 := isTree_dist_eq_length_of_isPath hT (isPath_two huz hvz.symm huv)
      have d3 : T.dist u v = 3 := isTree_dist_eq_length_of_isPath hT hp
      omega
    have hp₁_neigh : ∀ z : V, T.Adj p₁ z → z = u ∨ z = p₂ := fun z hz ↦ by
      have hsub : ({u, p₂} : Finset V) ⊆ T.neighborFinset p₁ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        exact hw.elim (fun e ↦ e ▸ h1.symm) (fun e ↦ e ▸ h2e)
      have heq : ({u, p₂} : Finset V) = T.neighborFinset p₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [T.card_neighborFinset_eq_degree, hp₁d,
          Finset.card_pair hp₂u.symm])
      have hz_mem : z ∈ ({u, p₂} : Finset V) := heq ▸ (mem_neighborFinset _ _ _).mpr hz
      simpa using hz_mem
    have hp₂_neigh : ∀ z : V, T.Adj p₂ z → z = p₁ ∨ z = v := fun z hz ↦ by
      have hsub : ({p₁, v} : Finset V) ⊆ T.neighborFinset p₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        exact hw.elim (fun e ↦ e ▸ h2e.symm) (fun e ↦ e ▸ h3e)
      have heq : ({p₁, v} : Finset V) = T.neighborFinset p₂ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [T.card_neighborFinset_eq_degree, hp₂d,
          Finset.card_pair hp₁v])
      have hz_mem : z ∈ ({p₁, v} : Finset V) := heq ▸ (mem_neighborFinset _ _ _).mpr hz
      simpa using hz_mem
    have memA_iff : ∀ z : V, z ∈ A ↔ z ≠ u ∧ z ≠ v ∧ z ≠ p₁ ∧ z ≠ p₂ ∧ T.Adj u z := fun z ↦ by
      rw [hA, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨hzp₁, huz⟩ ↦ ?_, fun ⟨_, _, hzp₁, _, huz⟩ ↦ ⟨hzp₁, huz⟩⟩
      refine ⟨huz.ne.symm, fun e ↦ ?_, hzp₁, fun e ↦ ?_, huz⟩
      · rw [e] at huz
        have d1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huz
        have d3 : T.dist u v = 3 := isTree_dist_eq_length_of_isPath hT hp
        omega
      · rw [e] at huz
        rcases hp₂_neigh u huz.symm with h | h
        · exact hp₁u h.symm
        · exact huv h
    have memB_iff : ∀ z : V, z ∈ B ↔ z ≠ u ∧ z ≠ v ∧ z ≠ p₁ ∧ z ≠ p₂ ∧ T.Adj v z := fun z ↦ by
      rw [hB, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨hzp₂, hvz⟩ ↦ ?_, fun ⟨_, _, _, hzp₂, hvz⟩ ↦ ⟨hzp₂, hvz⟩⟩
      refine ⟨fun e ↦ ?_, hvz.ne.symm, fun e ↦ ?_, hzp₂, hvz⟩
      · rw [e] at hvz
        have d1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr hvz.symm
        have d3 : T.dist u v = 3 := isTree_dist_eq_length_of_isPath hT hp
        omega
      · rw [e] at hvz
        rcases hp₁_neigh v hvz.symm with h | h
        · exact huv h.symm
        · exact hp₂v h.symm
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦
      hno_both z ⟨((memA_iff z).mp hzA).2.2.2.2, ((memB_iff z).mp hzB).2.2.2.2⟩
    let S : Finset V := {u, v, p₁, p₂}
    have hS_card : S.card = 4 := by
      simp [S, huv, hp₁u.symm, hp₂u.symm, hp₁v.symm, hp₂v.symm, hp₁p₂]
    have hpart : A ∪ B = Finset.univ \ S := by
      ext z
      simp only [Finset.mem_union, memA_iff, memB_iff, Finset.mem_sdiff, Finset.mem_univ,
        S, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      constructor
      · rintro (⟨h1', h2', h3', h4', _⟩ | ⟨h1', h2', h3', h4', _⟩) <;> exact ⟨h1', h2', h3', h4'⟩
      · rintro ⟨h1', h2', h3', h4'⟩
        rcases (hall z h1' h2' h3' h4').2 with huz | hvz
        · exact Or.inl ⟨h1', h2', h3', h4', huz⟩
        · exact Or.inr ⟨h1', h2', h3', h4', hvz⟩
    have hcard_sum : A.card + B.card + 4 = Fintype.card V := by
      have h1 := Finset.card_union_of_disjoint hdisj
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [← hpart, h1, Finset.card_univ, hS_card] at h2
      omega
    have ha2 : 2 ≤ A.card := by
      by_contra ha_lt
      have ha1 : A.card = 1 := by omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp ha1
      have ha₀A : a₀ ∈ A := ha₀ ▸ Finset.mem_singleton_self a₀
      obtain ⟨ha₀u, ha₀v, ha₀p₁, ha₀p₂, hua₀⟩ := (memA_iff a₀).mp ha₀A
      by_cases hb0 : B.card = 0
      · let f : Fin 5 → V := ![a₀, u, p₁, p₂, v]
        have hf_inj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
            first | rfl | exact (ha₀u hij).elim | exact (ha₀u hij.symm).elim |
              exact (ha₀v hij).elim | exact (ha₀v hij.symm).elim |
              exact (ha₀p₁ hij).elim | exact (ha₀p₁ hij.symm).elim |
              exact (ha₀p₂ hij).elim | exact (ha₀p₂ hij.symm).elim |
              exact (huv hij).elim | exact (huv hij.symm).elim |
              exact (hp₁u hij).elim | exact (hp₁u hij.symm).elim |
              exact (hp₁v hij).elim | exact (hp₁v hij.symm).elim |
              exact (hp₂u hij).elim | exact (hp₂u hij.symm).elim |
              exact (hp₂v hij).elim | exact (hp₂v hij.symm).elim |
              exact (hp₁p₂ hij).elim | exact (hp₁p₂ hij.symm).elim
        apply hP5
        refine nonempty_iso_pathGraph_of_chain hT (by decide) (by omega) f hf_inj fun i hi ↦ ?_
        have hi' : i < 4 := by omega
        interval_cases i <;> simp [f, hua₀.symm, h1, h2e, h3e]
      · have hb1 : B.card = 1 := by omega
        obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hb1
        have hb₀B : b₀ ∈ B := hb₀ ▸ Finset.mem_singleton_self b₀
        obtain ⟨hb₀u, hb₀v, hb₀p₁, hb₀p₂, hvb₀⟩ := (memB_iff b₀).mp hb₀B
        have ha₀b₀ : a₀ ≠ b₀ := fun e ↦ Finset.disjoint_left.mp hdisj ha₀A (e ▸ hb₀B)
        let f : Fin 6 → V := ![a₀, u, p₁, p₂, v, b₀]
        have hf_inj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
            first | rfl | exact (ha₀u hij).elim | exact (ha₀u hij.symm).elim |
              exact (ha₀v hij).elim | exact (ha₀v hij.symm).elim |
              exact (ha₀p₁ hij).elim | exact (ha₀p₁ hij.symm).elim |
              exact (ha₀p₂ hij).elim | exact (ha₀p₂ hij.symm).elim |
              exact (ha₀b₀ hij).elim | exact (ha₀b₀ hij.symm).elim |
              exact (hb₀u hij).elim | exact (hb₀u hij.symm).elim |
              exact (hb₀v hij).elim | exact (hb₀v hij.symm).elim |
              exact (hb₀p₁ hij).elim | exact (hb₀p₁ hij.symm).elim |
              exact (hb₀p₂ hij).elim | exact (hb₀p₂ hij.symm).elim |
              exact (huv hij).elim | exact (huv hij.symm).elim |
              exact (hp₁u hij).elim | exact (hp₁u hij.symm).elim |
              exact (hp₁v hij).elim | exact (hp₁v hij.symm).elim |
              exact (hp₂u hij).elim | exact (hp₂u hij.symm).elim |
              exact (hp₂v hij).elim | exact (hp₂v hij.symm).elim |
              exact (hp₁p₂ hij).elim | exact (hp₁p₂ hij.symm).elim
        apply hP6
        refine nonempty_iso_pathGraph_of_chain hT (by decide) (by omega) f hf_inj fun i hi ↦ ?_
        have hi' : i < 5 := by omega
        interval_cases i <;> simp [f, hua₀.symm, h1, h2e, h3e, hvb₀]
    have hdeg_z : ∀ z : V, z ≠ u → z ≠ v → z ≠ p₁ → z ≠ p₂ → T.degree z = 1 :=
      fun z h1' h2' h3' h4' ↦ (hall z h1' h2' h3' h4').1
    have hdeg_u : T.degree u = A.card + 1 := by
      rw [← T.card_neighborFinset_eq_degree, hA]
      have := Finset.card_erase_add_one ((mem_neighborFinset _ _ _).mpr h1)
      omega
    have hdeg_v : T.degree v = B.card + 1 := by
      rw [← T.card_neighborFinset_eq_degree, hB]
      have := Finset.card_erase_add_one ((mem_neighborFinset _ _ _).mpr h3e.symm)
      omega
    have hmax : maxAdjLeaves T = A.card := by
      apply le_antisymm
      · rw [maxAdjLeaves_le_iff]
        intro w
        by_cases hwu : w = u
        · rw [hwu, adjLeafCount_def]
          have hsub : ((T.neighborFinset u).filter fun z ↦ T.degree z = 1) ⊆ A := by
            intro z hz
            simp only [Finset.mem_filter, mem_neighborFinset] at hz
            rw [hA, Finset.mem_erase, mem_neighborFinset]
            exact ⟨fun e ↦ by rw [e] at hz; omega, hz.1⟩
          exact Finset.card_le_card hsub
        · by_cases hwv : w = v
          · rw [hwv, adjLeafCount_def]
            have hsub : ((T.neighborFinset v).filter fun z ↦ T.degree z = 1) ⊆ B := by
              intro z hz
              simp only [Finset.mem_filter, mem_neighborFinset] at hz
              rw [hB, Finset.mem_erase, mem_neighborFinset]
              exact ⟨fun e ↦ by rw [e] at hz; omega, hz.1⟩
            exact (Finset.card_le_card hsub).trans hBA
          · by_cases hwp₁ : w = p₁
            · rw [hwp₁]
              have hle2 : adjLeafCount T p₁ ≤ 2 := hp₁d ▸ adjLeafCount_le_degree T p₁
              omega
            · by_cases hwp₂ : w = p₂
              · rw [hwp₂]
                have hle2 : adjLeafCount T p₂ ≤ 2 := hp₂d ▸ adjLeafCount_le_degree T p₂
                omega
              · have hle1 : adjLeafCount T w ≤ 1 :=
                  (hdeg_z w hwu hwv hwp₁ hwp₂) ▸ adjLeafCount_le_degree T w
                omega
      · have hsub : A ⊆ (T.neighborFinset u).filter fun z ↦ T.degree z = 1 := by
          intro z hz
          obtain ⟨h1', h2', h3', h4', huz⟩ := (memA_iff z).mp hz
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨huz, hdeg_z z h1' h2' h3' h4'⟩
        have hle : A.card ≤ adjLeafCount T u := by
          rw [adjLeafCount_def]
          exact Finset.card_le_card hsub
        exact hle.trans (adjLeafCount_le_maxAdjLeaves T u)
    refine ⟨hdisj, hBA, ha2, hcard_sum, hmax, fun x y hxy hnonadj ↦ ?_⟩
    rcases nonadj_oddSetGraph_tree_cases T hT (by omega) hxy hnonadj with hc1 | hc2' | hc3'
    · obtain ⟨_, hdx, hdy, w, hxw, hyw⟩ := (isCase1Pair_def T x y).mp hc1
      have hxu : x ≠ u := fun e ↦ by rw [e] at hdx; omega
      have hxp₁ : x ≠ p₁ := fun e ↦ by rw [e] at hdx; omega
      have hxp₂ : x ≠ p₂ := fun e ↦ by rw [e] at hdx; omega
      have hyu : y ≠ u := fun e ↦ by rw [e] at hdy; omega
      have hyp₁ : y ≠ p₁ := fun e ↦ by rw [e] at hdy; omega
      have hyp₂ : y ≠ p₂ := fun e ↦ by rw [e] at hdy; omega
      by_cases hxv : x = v
      · rw [hxv] at hdx hxw
        have hwp₂ : w = p₂ := deg_one_unique_neighbor hdx hxw h3e.symm
        rw [hwp₂] at hyw
        rcases hp₂_neigh y hyw.symm with rfl | rfl
        · exact (hyp₁ rfl).elim
        · exact (hxy (hxv.trans rfl)).elim
      · by_cases hyv : y = v
        · rw [hyv] at hdy hyw
          have hwp₂ : w = p₂ := deg_one_unique_neighbor hdy hyw h3e.symm
          rw [hwp₂] at hxw
          rcases hp₂_neigh x hxw.symm with rfl | rfl
          · exact (hxp₁ rfl).elim
          · exact (hxy (rfl.trans hyv.symm)).elim
        · rcases (hall x hxu hxv hxp₁ hxp₂).2 with hux | hvx
          · have hwu : w = u := deg_one_unique_neighbor hdx hxw hux.symm
            rw [hwu] at hyw
            exact Or.inr (Or.inl ⟨(memA_iff x).mpr ⟨hxu, hxv, hxp₁, hxp₂, hux⟩,
              (memA_iff y).mpr ⟨hyu, hyv, hyp₁, hyp₂, hyw.symm⟩⟩)
          · have hwv : w = v := deg_one_unique_neighbor hdx hxw hvx.symm
            rw [hwv] at hyw
            exact Or.inr (Or.inr ⟨(memB_iff x).mpr ⟨hxu, hxv, hxp₁, hxp₂, hvx⟩,
              (memB_iff y).mpr ⟨hyu, hyv, hyp₁, hyp₂, hyw.symm⟩⟩)
    · exfalso
      obtain ⟨_, hall'⟩ := (isCase2Pair_def T x y).mp hc2'
      have hu_mem : u = x ∨ u = y := by
        by_contra hnot
        push Not at hnot
        have := (hall' u hnot.1 hnot.2).1
        omega
      have hp₁_mem : p₁ = x ∨ p₁ = y := by
        by_contra hnot
        push Not at hnot
        have := (hall' p₁ hnot.1 hnot.2).1
        omega
      have hp₂_mem : p₂ = x ∨ p₂ = y := by
        by_contra hnot
        push Not at hnot
        have := (hall' p₂ hnot.1 hnot.2).1
        omega
      rcases hu_mem with rfl | rfl <;> rcases hp₁_mem with rfl | rfl <;>
        rcases hp₂_mem with rfl | rfl <;>
        first | exact hp₁u rfl | exact hp₂u rfl | exact hp₁p₂ rfl
    · obtain ⟨q₁, q₂, _, _, _, _, _, _, _, _, _, _, hq₁d, hq₂d, hq_rest⟩ :=
        (isCase3Pair_def T x y).mp hc3'
      have hu_mem : u = x ∨ u = y ∨ u = q₁ ∨ u = q₂ := by
        by_contra hnot
        push Not at hnot
        have := (hq_rest u hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2).1
        omega
      have hu_xy : u = x ∨ u = y := by
        rcases hu_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hdeg_u; omega
        · rw [h] at hdeg_u; omega
      have hdist_u : ∀ w : V, T.dist u w = 3 → w = v := fun w hw ↦ by
        by_cases hwu : w = u
        · rw [hwu, dist_self] at hw; omega
        · by_cases hwv : w = v
          · exact hwv
          · by_cases hwp₁ : w = p₁
            · rw [hwp₁, dist_eq_one_iff_adj.mpr h1] at hw; omega
            · by_cases hwp₂ : w = p₂
              · have : T.dist u p₂ = 2 :=
                  isTree_dist_eq_length_of_isPath hT (isPath_two h1 h2e hp₂u.symm)
                rw [hwp₂, this] at hw; omega
              · rcases (hall w hwu hwv hwp₁ hwp₂).2 with huw | hvw
                · rw [dist_eq_one_iff_adj.mpr huw] at hw; omega
                · have hp₁w : p₁ ≠ w := fun e ↦ hwp₁ e.symm
                  have hp₂w : p₂ ≠ w := fun e ↦ hwp₂ e.symm
                  have huw_ne : u ≠ w := fun e ↦ hwu e.symm
                  have hw_path : (Walk.cons h1 (Walk.cons h2e
                      (Walk.cons h3e (Walk.cons hvw Walk.nil)))).IsPath := by
                    rw [Walk.cons_isPath_iff]
                    refine ⟨isPath_three h2e h3e hvw hp₁w hp₁v hp₂w, ?_⟩
                    simp [hp₁u.symm, hp₂u.symm, huv, huw_ne]
                  have : T.dist u w = 4 := isTree_dist_eq_length_of_isPath hT hw_path
                  omega
      have hdist_xy : T.dist x y = 3 := dist_eq_three_of_isCase3Pair hT hc3'
      left
      rcases hu_xy with rfl | rfl
      · rw [hdist_u y hdist_xy]
      · rw [hdist_u x (dist_comm.trans hdist_xy), Finset.pair_comm]
  by_cases hle : B₀.card ≤ A₀.card
  · exact ⟨u₀, v₀, A₀, B₀, hswap u₀ v₀ p₁₀ p₂₀ A₀ B₀ rfl rfl huv₀ hp₁u₀ hp₁v₀ hp₂u₀ hp₂v₀
      hp₁p₂₀ h1₀ h2₀ h3₀ hp₁d₀ hp₂d₀ hall₀ hle⟩
  · exact ⟨v₀, u₀, B₀, A₀, hswap v₀ u₀ p₂₀ p₁₀ B₀ A₀ rfl rfl huv₀.symm hp₂v₀ hp₂u₀ hp₁v₀ hp₁u₀
      hp₁p₂₀.symm h3₀.symm h2₀.symm h1₀.symm hp₂d₀ hp₁d₀
      (fun z hzv hzu hzp₂ hzp₁ ↦ ⟨(hall₀ z hzu hzv hzp₁ hzp₂).1,
        (hall₀ z hzu hzv hzp₁ hzp₂).2.symm⟩) (by omega)⟩

private lemma finset_card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x
    by_cases hx : p x <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma finset_card_offDiag {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card]
  cases h : s.card with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.add_sub_cancel]

private lemma two_mul_card_edgeFinset_add_nonadj_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card +
      (Finset.univ.offDiag.filter fun p : V × V ↦ ¬ G.Adj p.1 p.2).card =
        Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hsum := finset_card_filter_add_not (Finset.univ : Finset V).offDiag
    (fun p : V × V ↦ G.Adj p.1 p.2)
  have hadj_filt : (Finset.univ.offDiag.filter fun p : V × V ↦ G.Adj p.1 p.2) =
      Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun h ↦ h.ne
  rw [hadj_filt, ← G.two_mul_card_edgeFinset, finset_card_offDiag, Finset.card_univ] at hsum
  exact hsum

private lemma bound_of_nonadj_subset_two_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {u v : V} {A B : Finset V}
    (hBA : B.card ≤ A.card) (ha2 : 2 ≤ A.card)
    (hsum_le : A.card + B.card + 2 ≤ Fintype.card V)
    (hmax : maxAdjLeaves T = A.card)
    (hnonadj_sub : ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y →
      (({x, y} : Finset V) = {u, v} ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))) :
    Fintype.card V * (Fintype.card V - maxAdjLeaves T) ≤
      2 * (oddSetGraph T).edgeFinset.card := by
  let N := Finset.univ.offDiag.filter fun p : V × V ↦ ¬ (oddSetGraph T).Adj p.1 p.2
  have hsub : N ⊆ ({(u, v), (v, u)} : Finset (V × V)) ∪ (A.offDiag ∪ B.offDiag) := by
    rintro ⟨x, y⟩ hp
    simp only [N, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Finset.mem_offDiag]
    rcases hnonadj_sub x y hp.1 hp.2 with hpair | hAA | hBB
    · have hx : x ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({u, v} : Finset V) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hp.1 rfl).elim
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact (hp.1 rfl).elim
    · exact Or.inr (Or.inl ⟨hAA.1, hAA.2, hp.1⟩)
    · exact Or.inr (Or.inr ⟨hBB.1, hBB.2, hp.1⟩)
  have hN_le1 : N.card ≤ 2 + (A.offDiag.card + B.offDiag.card) := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    gcongr
    · exact Finset.card_le_two
    · exact Finset.card_union_le _ _
  have hB_le : B.card * (B.card - 1) ≤ B.card * (A.card - 1) :=
    Nat.mul_le_mul_left B.card (by omega)
  have h2_le : 2 ≤ 2 * (A.card - 1) := by omega
  have hN_le2 : N.card ≤ Fintype.card V * (A.card - 1) := by
    calc N.card
        ≤ 2 + (A.card * (A.card - 1) + B.card * (B.card - 1)) := by
          rw [← finset_card_offDiag A, ← finset_card_offDiag B]; exact hN_le1
      _ ≤ 2 * (A.card - 1) + (A.card * (A.card - 1) + B.card * (B.card - 1)) := by omega
      _ ≤ 2 * (A.card - 1) + (A.card * (A.card - 1) + B.card * (A.card - 1)) := by
          gcongr
      _ = (A.card + B.card + 2) * (A.card - 1) := by ring
      _ ≤ Fintype.card V * (A.card - 1) := Nat.mul_le_mul_right _ hsum_le
  have htot : 2 * (oddSetGraph T).edgeFinset.card + N.card =
      Fintype.card V * (Fintype.card V - 1) :=
    two_mul_card_edgeFinset_add_nonadj_eq (oddSetGraph T)
  rw [hmax]
  have hn_ge : A.card ≤ Fintype.card V := by omega
  have ha_ge1 : 1 ≤ A.card := by omega
  zify [hn_ge, ha_ge1, show 1 ≤ Fintype.card V by omega] at htot hN_le2 ⊢
  nlinarith

/-- For every tree `T` of order `n ≥ 4` not isomorphic to `Sₙ`, `P₄`, `P₅`, or `P₆`,
`n (n - D(T)) ≤ 2 |E(Λ(T))|`. -/
theorem card_edgeFinset_oddSetGraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hS : ¬ IsStarGraph T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4))
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5))
    (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    Fintype.card V * (Fintype.card V - maxAdjLeaves T) ≤
      2 * (oddSetGraph T).edgeFinset.card := by
  by_cases h1 : IsType1Tree T
  · obtain ⟨u, v, A, B, _, _, hBA, ha2, hsum, hmax, hnonadj⟩ := type1Tree_structure hT h1 hP4
    exact bound_of_nonadj_subset_two_cliques T hBA ha2 (by omega) hmax hnonadj
  · by_cases h2 : IsType2Tree T
    · obtain ⟨u, v, A, B, _, hBA, ha2, hsum, hmax, hnonadj⟩ := type2Tree_structure hT h2 hP5 hP6
      exact bound_of_nonadj_subset_two_cliques T hBA ha2 (by omega) hmax hnonadj
    · have hcase1 : ∀ x y : V, x ≠ y → ¬ (oddSetGraph T).Adj x y → IsCase1Pair T x y := by
        intro x y hxy hnonadj
        rcases nonadj_oddSetGraph_tree_cases T hT hn hxy hnonadj with hc1 | hc2 | hc3
        · exact hc1
        · exfalso
          rcases isStarGraph_or_isType1Tree_of_isCase2Pair hT hc2 with hs | ht1
          · exact hS hs
          · exact h1 ht1
        · exfalso
          rcases iso_pathGraph_four_or_isType2Tree_of_isCase3Pair hT hn hc3 with hp4 | ht2
          · exact hP4 hp4
          · exact h2 ht2
      have hdeg_ge : ∀ w : V, Fintype.card V - maxAdjLeaves T ≤ (oddSetGraph T).degree w := by
        intro w
        let Nw := (Finset.univ.erase w).filter fun z : V ↦ ¬ (oddSetGraph T).Adj w z
        have hpart : (oddSetGraph T).degree w + Nw.card = Fintype.card V - 1 := by
          rw [← (oddSetGraph T).card_neighborFinset_eq_degree]
          have hneigh : (oddSetGraph T).neighborFinset w =
              (Finset.univ.erase w).filter fun z : V ↦ (oddSetGraph T).Adj w z := by
            ext z
            simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              and_true]
            exact ⟨fun h ↦ ⟨h.ne.symm, h⟩, fun h ↦ h.2⟩
          rw [hneigh]
          have hsum := finset_card_filter_add_not (Finset.univ.erase w)
            (fun z : V ↦ (oddSetGraph T).Adj w z)
          rwa [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hsum
        by_cases hdw : T.degree w = 1
        · obtain ⟨v, hwv, -⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdw
          have hNw_sub : Nw ⊆ ((T.neighborFinset v).filter fun z ↦ T.degree z = 1).erase w := by
            intro z hz
            simp only [Nw, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hz
            obtain ⟨_, _, hdz, u, hwu, hzu⟩ :=
              (isCase1Pair_def T w z).mp (hcase1 w z hz.1.symm hz.2)
            have huv : u = v := deg_one_unique_neighbor hdw hwu hwv
            rw [huv] at hzu
            simp only [Finset.mem_erase, Finset.mem_filter, mem_neighborFinset]
            exact ⟨hz.1, hzu.symm, hdz⟩
          have hw_mem : w ∈ (T.neighborFinset v).filter fun z ↦ T.degree z = 1 := by
            simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨hwv.symm, hdw⟩
          have hNw_le : Nw.card + 1 ≤ maxAdjLeaves T := by
            have hc1 :
                Nw.card ≤ (((T.neighborFinset v).filter fun z ↦ T.degree z = 1).erase w).card :=
              Finset.card_le_card hNw_sub
            have hc2 := Finset.card_erase_add_one hw_mem
            have hc3 : adjLeafCount T v ≤ maxAdjLeaves T := adjLeafCount_le_maxAdjLeaves T v
            rw [adjLeafCount_def] at hc3
            omega
          omega
        · have hNw_empty : Nw = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            simp only [Nw, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hz
            obtain ⟨_, hdw', _, _, _, _⟩ := (isCase1Pair_def T w z).mp (hcase1 w z hz.1.symm hz.2)
            exact hdw hdw'
          have hNw0 : Nw.card = 0 := by simp [hNw_empty]
          have hD1 : 1 ≤ maxAdjLeaves T := one_le_maxAdjLeaves_of_isTree hT (by omega)
          omega
      calc Fintype.card V * (Fintype.card V - maxAdjLeaves T)
          = ∑ _w : V, (Fintype.card V - maxAdjLeaves T) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ w : V, (oddSetGraph T).degree w := Finset.sum_le_sum fun w _ ↦ hdeg_ge w
        _ = 2 * (oddSetGraph T).edgeFinset.card := (oddSetGraph T).sum_degrees_eq_twice_card_edges

/-- Real-valued version of `card_edgeFinset_oddSetGraph_ge`:
`((n : ℝ) * (n - D(T))) / 2 ≤ |E(Λ(T))|`. -/
theorem card_edgeFinset_oddSetGraph_ge_real {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hS : ¬ IsStarGraph T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4))
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5))
    (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - maxAdjLeaves T)) / 2 ≤
      (oddSetGraph T).edgeFinset.card := by
  have hnat := card_edgeFinset_oddSetGraph_ge T hT hn hS hP4 hP5 hP6
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : maxAdjLeaves T ≤ Fintype.card V := (maxAdjLeaves_lt_card T).le
  have hcast : ((Fintype.card V * (Fintype.card V - maxAdjLeaves T) : ℕ) : ℝ) ≤
      ((2 * (oddSetGraph T).edgeFinset.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linarith

end OddSetSizeBound

/-! ### 4. Polynomial Odd-Pair Chain Inequalities -/

section PolynomialChain

private lemma sq_sub_two_le_mul_sub_three {n : ℕ} (hn : 4 ≤ n) :
    (n - 2) ^ 2 ≤ n * (n - 3) := by
  zify [show 2 ≤ n by omega, show 3 ≤ n by omega]
  nlinarith

/-- First polynomial step in the odd-pair lower bound chain:
`n (n - 3) (n - D(T)) ≤ 2 |E(Λ(T))| (n - 3)`. -/
theorem mul_sub_three_mul_sub_maxAdjLeaves_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hS : ¬ IsStarGraph T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4))
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5))
    (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    Fintype.card V * (Fintype.card V - 3) * (Fintype.card V - maxAdjLeaves T) ≤
      2 * (oddSetGraph T).edgeFinset.card * (Fintype.card V - 3) := by
  have h4 := card_edgeFinset_oddSetGraph_ge T hT hn hS hP4 hP5 hP6
  calc Fintype.card V * (Fintype.card V - 3) * (Fintype.card V - maxAdjLeaves T)
      = Fintype.card V * (Fintype.card V - maxAdjLeaves T) * (Fintype.card V - 3) := by ring
    _ ≤ 2 * (oddSetGraph T).edgeFinset.card * (Fintype.card V - 3) :=
        Nat.mul_le_mul_right _ h4

/-- Second polynomial step in the odd-pair lower bound chain:
`(n - 2)^2 (n - D(T)) ≤ n (n - 3) (n - D(T))`. -/
theorem sq_sub_two_mul_sub_maxAdjLeaves_le {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V - 2) ^ 2 * (Fintype.card V - maxAdjLeaves T) ≤
      Fintype.card V * (Fintype.card V - 3) * (Fintype.card V - maxAdjLeaves T) :=
  Nat.mul_le_mul_right _ (sq_sub_two_le_mul_sub_three hn)

/-- Combined real-valued inequality from the odd-pair chain:
`((n - 2)^2 (n - D(T))) / 2 ≤ |E(Λ(T))| (n - 3)`. -/
theorem sq_sub_two_mul_sub_maxAdjLeaves_le_real {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hS : ¬ IsStarGraph T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4))
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5))
    (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    (((Fintype.card V : ℝ) - 2) ^ 2 * ((Fintype.card V : ℝ) - maxAdjLeaves T)) / 2 ≤
      ((oddSetGraph T).edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 3) := by
  have h1 := sq_sub_two_mul_sub_maxAdjLeaves_le T hn
  have h2 := mul_sub_three_mul_sub_maxAdjLeaves_le T hT hn hS hP4 hP5 hP6
  have h12 : (Fintype.card V - 2) ^ 2 * (Fintype.card V - maxAdjLeaves T) ≤
      2 * (oddSetGraph T).edgeFinset.card * (Fintype.card V - 3) := h1.trans h2
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hleD : maxAdjLeaves T ≤ Fintype.card V := (maxAdjLeaves_lt_card T).le
  have hcast : (((Fintype.card V - 2) ^ 2 * (Fintype.card V - maxAdjLeaves T) : ℕ) : ℝ) ≤
      ((2 * (oddSetGraph T).edgeFinset.card * (Fintype.card V - 3) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h12
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
    Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_sub hleD, Nat.cast_ofNat] at hcast
  linarith

end PolynomialChain

end Papers.arxiv_2109_04826
