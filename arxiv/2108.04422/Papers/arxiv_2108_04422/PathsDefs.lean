module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy McMahan, "A $D$-competitive
   algorithm for the Multilevel Aggregation Problem with Deadlines", arXiv:2108.04422,
   https://arxiv.org/abs/2108.04422. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2108_04422.Defs

import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Rooted Path Graphs and the `Double` Algorithm

This module defines rooted path trees, proves their equivalence with Mathlib's
`SimpleGraph.pathGraph`, defines Algorithm 1 (`Double`, `main.tex:154-168`), and establishes its
feasibility, cost bound, stopping condition, and doubling step property.

## Main definitions

- `WeightedRootedTree.IsRootedPath`: a rooted tree whose ancestor order is total (`main.tex:151`).
- `pathWeightedTree`: canonical weighted rooted path on `SimpleGraph.pathGraph D` rooted at `0`.
- `doubleExtend`, `doubleStep`, `doubleSchedule`: Algorithm 1 (`Double`, `main.tex:154-168`).
- `TriggersDouble`: relation expressing that request `ρ` triggers service `i` of `Double`.

## Main results

- `WeightedRootedTree.isRootedPath_iff_iso_pathGraph`: equivalence of `IsRootedPath` with
  graph isomorphism to `SimpleGraph.pathGraph (Fintype.card V)` sending root to `0`.
- `doubleSchedule_isFeasible`: `Double` produces a feasible schedule.
- `double_doubling_step`: consecutive triggered services of `Double` with overlapping arrival
  windows satisfy `S₁ ⊂ P_{ρ₂}` and `2 c(P_{ρ₁}) < c(P_{ρ₂})`.
- `double_at_most_one_larger`: at most one larger service (`c(S) ≥ c(O)`) of `Double` can be
  charged to any service `O` (`main.tex:183`).
-/

public section

namespace Papers.arxiv_2108_04422

/-! ### Rooted Path Trees -/

/-- A weighted rooted tree is a *rooted path* (a path graph with one endpoint as root,
`main.tex:151`) if every two vertices are comparable in the ancestor order. -/
def WeightedRootedTree.IsRootedPath {V : Type*} (T : WeightedRootedTree V) : Prop :=
  ∀ u v : V, T.IsAncestor u v ∨ T.IsAncestor v u

theorem WeightedRootedTree.isRootedPath_iff {V : Type*} {T : WeightedRootedTree V} :
    T.IsRootedPath ↔ ∀ u v : V, T.IsAncestor u v ∨ T.IsAncestor v u :=
  Iff.rfl

/-- Distance from `0` in `SimpleGraph.pathGraph n` equals the `Fin` index value. -/
theorem pathGraph_dist_zero {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (SimpleGraph.pathGraph n).dist ⟨0, hn⟩ x = x.1 := by
  have htree : (SimpleGraph.pathGraph n).IsTree :=
    SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  have hle : ∀ k : ℕ, ∀ (hk : k < n),
      (SimpleGraph.pathGraph n).dist ⟨0, hn⟩ ⟨k, hk⟩ ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hwalk := (SimpleGraph.pathGraph n).dist_le
        ((htree.uniquePath ⟨0, hn⟩ ⟨k, hk'⟩).concat hadj)
      rw [SimpleGraph.Walk.length_concat, htree.uniquePath_length_eq_dist] at hwalk
      have ihk := ih hk'
      omega
  have hge : ∀ {u v : Fin n} (w : (SimpleGraph.pathGraph n).Walk u v),
      v.1 ≤ u.1 + w.length := by
    intro u v w
    induction w with
    | nil => simp
    | cons hadj rest ih =>
      rw [SimpleGraph.Walk.length_cons]
      rw [SimpleGraph.pathGraph_adj] at hadj
      omega
  apply le_antisymm
  · exact hle x.1 x.2
  · have h := hge (htree.uniquePath ⟨0, hn⟩ x)
    rw [htree.uniquePath_length_eq_dist] at h
    simpa using h

/-- Distance between any two vertices in `SimpleGraph.pathGraph n`. -/
theorem pathGraph_dist {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = if u.1 ≤ v.1 then v.1 - u.1 else u.1 - v.1 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u.1) u.2
  have htree : (SimpleGraph.pathGraph n).IsTree :=
    SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  have hge : ∀ {a b : Fin n} (w : (SimpleGraph.pathGraph n).Walk a b),
      (if a.1 ≤ b.1 then b.1 - a.1 else a.1 - b.1) ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp
    | cons hadj rest ih =>
      rw [SimpleGraph.Walk.length_cons]
      rw [SimpleGraph.pathGraph_adj] at hadj
      split_ifs at ih ⊢ <;> omega
  have hle_of_le : ∀ d : ℕ, ∀ (a b : Fin n), a.1 ≤ b.1 → b.1 - a.1 = d →
      (SimpleGraph.pathGraph n).dist a b ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a b hle hdiff
      have heq : a = b := Fin.ext (by omega)
      subst heq
      simp
    | succ d ih =>
      intro a b hle hdiff
      have ha1 : a.1 + 1 < n := by omega
      let a' : Fin n := ⟨a.1 + 1, ha1⟩
      have hadj : (SimpleGraph.pathGraph n).Adj a a' :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hwalk := (SimpleGraph.pathGraph n).dist_le
        (SimpleGraph.Walk.cons hadj (htree.uniquePath a' b))
      rw [SimpleGraph.Walk.length_cons, htree.uniquePath_length_eq_dist] at hwalk
      have ih' := ih a' b (by simp [a']; omega) (by simp [a']; omega)
      omega
  apply le_antisymm
  · split_ifs with h
    · exact hle_of_le (v.1 - u.1) u v h rfl
    · rw [SimpleGraph.dist_comm]
      exact hle_of_le (u.1 - v.1) v u (by omega) rfl
  · have h := hge (htree.uniquePath u v)
    rwa [htree.uniquePath_length_eq_dist] at h

/-- Canonical weighted rooted path on `Fin D` (`D > 0`) using `SimpleGraph.pathGraph D` rooted at
`0`. -/
def pathWeightedTree {D : ℕ} (hD : 0 < D) (cost : Fin D → ℝ)
    (hpos : ∀ i : Fin D, 0 < cost i) : WeightedRootedTree (Fin D) where
  graph := SimpleGraph.pathGraph D
  isTree := SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hD)
  root := ⟨0, hD⟩
  cost := cost
  cost_pos := hpos

theorem pathWeightedTree_cost {D : ℕ} (hD : 0 < D) (cost : Fin D → ℝ)
    (hpos : ∀ i : Fin D, 0 < cost i) (i : Fin D) :
    (pathWeightedTree hD cost hpos).cost i = cost i := by
  rfl

theorem pathWeightedTree_isAncestor_iff {D : ℕ} (hD : 0 < D) (cost : Fin D → ℝ)
    (hpos : ∀ i : Fin D, 0 < cost i) (u v : Fin D) :
    (pathWeightedTree hD cost hpos).IsAncestor u v ↔ u.1 ≤ v.1 := by
  rw [(pathWeightedTree hD cost hpos).isAncestor_iff_dist_add_dist_eq]
  change (SimpleGraph.pathGraph D).dist ⟨0, hD⟩ u + (SimpleGraph.pathGraph D).dist u v =
    (SimpleGraph.pathGraph D).dist ⟨0, hD⟩ v ↔ u.1 ≤ v.1
  rw [pathGraph_dist_zero hD u, pathGraph_dist_zero hD v, pathGraph_dist u v]
  split_ifs with h <;> omega

theorem pathWeightedTree_isRootedPath {D : ℕ} (hD : 0 < D) (cost : Fin D → ℝ)
    (hpos : ∀ i : Fin D, 0 < cost i) :
    (pathWeightedTree hD cost hpos).IsRootedPath := by
  intro u v
  rw [pathWeightedTree_isAncestor_iff, pathWeightedTree_isAncestor_iff]
  exact le_total u.1 v.1

theorem pathWeightedTree_depth {D : ℕ} (hD : 0 < D) (cost : Fin D → ℝ)
    (hpos : ∀ i : Fin D, 0 < cost i) :
    (pathWeightedTree hD cost hpos).depth = D := by
  apply le_antisymm
  · rw [(pathWeightedTree hD cost hpos).depth_le_iff]
    intro x
    rw [(pathWeightedTree hD cost hpos).level_eq_dist_add_one]
    change (SimpleGraph.pathGraph D).dist ⟨0, hD⟩ x + 1 ≤ D
    rw [pathGraph_dist_zero hD x]
    omega
  · have hlast := (pathWeightedTree hD cost hpos).level_le_depth ⟨D - 1, Nat.sub_lt hD one_pos⟩
    rw [(pathWeightedTree hD cost hpos).level_eq_dist_add_one] at hlast
    change (SimpleGraph.pathGraph D).dist ⟨0, hD⟩ ⟨D - 1, _⟩ + 1 ≤ _ at hlast
    rw [pathGraph_dist_zero hD] at hlast
    simp only at hlast
    omega

/-- Equivalence between `WeightedRootedTree.IsRootedPath` and being graph-isomorphic to
`SimpleGraph.pathGraph (Fintype.card V)` with the root mapped to `0`. -/
theorem WeightedRootedTree.isRootedPath_iff_iso_pathGraph {V : Type*} [Fintype V]
    (T : WeightedRootedTree V) :
    T.IsRootedPath ↔
      ∃ e : T.graph ≃g SimpleGraph.pathGraph (Fintype.card V),
        e T.root = ⟨0, Fintype.card_pos_iff.mpr ⟨T.root⟩⟩ := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  constructor
  · intro hpath
    have hdist_inj : Function.Injective fun v : V ↦ T.graph.dist T.root v := by
      intro u v heq
      dsimp only at heq
      rcases hpath u v with huv | hvu
      · by_contra hne
        have hlt := T.level_lt_of_isProperAncestor (T.isProperAncestor_iff.mpr ⟨huv, hne⟩)
        rw [T.level_eq_dist_add_one, T.level_eq_dist_add_one] at hlt
        omega
      · by_contra hne
        have hlt := T.level_lt_of_isProperAncestor (T.isProperAncestor_iff.mpr ⟨hvu, Ne.symm hne⟩)
        rw [T.level_eq_dist_add_one, T.level_eq_dist_add_one] at hlt
        omega
    have hdist_lt : ∀ v : V, T.graph.dist T.root v < Fintype.card V := by
      intro v
      have hcard : (T.pathTo v).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [T.card_pathTo, T.level_eq_dist_add_one] at hcard
      omega
    let f : V → Fin (Fintype.card V) := fun v ↦ ⟨T.graph.dist T.root v, hdist_lt v⟩
    have hf_inj : Function.Injective f := fun u v h ↦
      hdist_inj (congrArg Fin.val h)
    let eEquiv : V ≃ Fin (Fintype.card V) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
    refine ⟨⟨eEquiv, ?_⟩, ?_⟩
    · intro u v
      change (SimpleGraph.pathGraph (Fintype.card V)).Adj (f u) (f v) ↔ T.graph.Adj u v
      rw [SimpleGraph.pathGraph_adj]
      change T.graph.dist T.root u + 1 = T.graph.dist T.root v ∨
        T.graph.dist T.root v + 1 = T.graph.dist T.root u ↔ T.graph.Adj u v
      constructor
      · intro hstep
        have hadj_of_step : ∀ a b : V, T.graph.dist T.root a + 1 = T.graph.dist T.root b →
            T.graph.Adj a b := by
          intro a b hab
          have hb_ne : b ≠ T.root := by
            rintro rfl
            simp at hab
          have hp_child : T.IsChild (T.parent b) b := T.isChild_parent hb_ne
          have hp_dist : T.graph.dist T.root b = T.graph.dist T.root (T.parent b) + 1 :=
            (T.isChild_iff_adj_and_dist_eq.mp hp_child).2
          have hdeq : T.graph.dist T.root a = T.graph.dist T.root (T.parent b) := by omega
          have ha_eq : a = T.parent b := hdist_inj hdeq
          rw [ha_eq]
          exact (T.isChild_iff_adj_and_dist_eq.mp hp_child).1
        rcases hstep with h1 | h2
        · exact hadj_of_step u v h1
        · exact (hadj_of_step v u h2).symm
      · intro hadj
        rcases T.isTree.adj_iff_isChild_or_isChild (o := T.root) |>.mp hadj with hc | hc
        · left
          have h := (T.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
          omega
        · right
          have h := (T.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
          omega
    · apply Fin.ext
      change T.graph.dist T.root T.root = 0
      simp
  · rintro ⟨e, hroot⟩
    have hdist_eq : ∀ u v : V, T.graph.dist u v =
        (SimpleGraph.pathGraph (Fintype.card V)).dist (e u) (e v) := by
      intro u v
      exact (e.dist_eq u v).symm
    intro u v
    rw [T.isAncestor_iff_dist_add_dist_eq, T.isAncestor_iff_dist_add_dist_eq,
      hdist_eq T.root u, hdist_eq u v, hdist_eq T.root v, hdist_eq v u, hroot,
      pathGraph_dist_zero hpos (e u), pathGraph_dist_zero hpos (e v),
      pathGraph_dist (e u) (e v), pathGraph_dist (e v) (e u)]
    split_ifs <;> omega

/-- On a rooted path, any two subtrees are comparable by inclusion (`main.tex:177`). -/
theorem WeightedRootedTree.isSubtree_total {V : Type*} {T : WeightedRootedTree V}
    (hpath : T.IsRootedPath) {S₁ S₂ : Finset V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_cases hsub : S₁ ⊆ S₂
  · exact Or.inl hsub
  · right
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨u, hu₁, hu₂⟩
    intro v hv₂
    rcases hpath u v with huv | hvu
    · exact absurd ((T.isSubtree_iff.mp h₂).2 hv₂ huv) hu₂
    · exact (T.isSubtree_iff.mp h₁).2 hu₁ hvu

theorem WeightedRootedTree.ssubset_of_not_mem_of_isRootedPath {V : Type*} [DecidableEq V]
    {T : WeightedRootedTree V} (hpath : T.IsRootedPath) {S : Finset V} (hS : T.IsSubtree S)
    {v : V} (hv : v ∉ S) :
    S ⊂ T.pathTo v := by
  rcases T.isSubtree_total hpath hS (T.isSubtree_pathTo v) with h1 | h2
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq ↦ hv (heq ▸ T.self_mem_pathTo v)⟩
  · exact absurd (h2 (T.self_mem_pathTo v)) hv

theorem WeightedRootedTree.subset_iff_nodeSetCost_le {V : Type*} {T : WeightedRootedTree V}
    (hpath : T.IsRootedPath) {S₁ S₂ : Finset V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) :
    S₁ ⊆ S₂ ↔ T.nodeSetCost S₁ ≤ T.nodeSetCost S₂ := by
  constructor
  · exact fun h ↦ T.nodeSetCost_mono h
  · intro hle
    rcases T.isSubtree_total hpath h₁ h₂ with h12 | h21
    · exact h12
    · by_cases heq : S₂ = S₁
      · exact heq ▸ Finset.Subset.refl _
      · have hlt := T.nodeSetCost_lt_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h21, heq⟩)
        linarith

theorem WeightedRootedTree.ssubset_iff_nodeSetCost_lt {V : Type*} {T : WeightedRootedTree V}
    (hpath : T.IsRootedPath) {S₁ S₂ : Finset V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) :
    S₁ ⊂ S₂ ↔ T.nodeSetCost S₁ < T.nodeSetCost S₂ := by
  constructor
  · exact fun h ↦ T.nodeSetCost_lt_of_ssubset h
  · intro hlt
    have hsub := (T.subset_iff_nodeSetCost_le hpath h₁ h₂).mpr hlt.le
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt

theorem WeightedRootedTree.card_le_depth_of_isSubtree {V : Type*} [Fintype V]
    {T : WeightedRootedTree V} (hpath : T.IsRootedPath) {S : Finset V} (hS : T.IsSubtree S) :
    S.card ≤ T.depth := by
  classical
  have hne : S.Nonempty := ⟨T.root, (T.isSubtree_iff.mp hS).1⟩
  rcases Finset.exists_max_image S T.level hne with ⟨m, hmS, hmax⟩
  have hsub : S ⊆ T.pathTo m := by
    intro u hu
    rw [T.mem_pathTo_iff]
    rcases hpath u m with hum | hmu
    · exact hum
    · by_cases heq : u = m
      · exact heq ▸ T.isAncestor_refl m
      · have hlt := T.level_lt_of_isProperAncestor (T.isProperAncestor_iff.mpr ⟨hmu, Ne.symm heq⟩)
        have hle := hmax u hu
        omega
  calc
    S.card ≤ (T.pathTo m).card := Finset.card_le_card hsub
    _ = T.level m := T.card_pathTo m
    _ ≤ T.depth := T.level_le_depth m

/-! ### Algorithm 1: `Double` (`main.tex:154-168`) -/

/-- The `while` loop of Algorithm 1 (`Double`, `main.tex:160-166`). -/
noncomputable def doubleExtend {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (T : WeightedRootedTree V) (budget : ℝ) (S : Finset V) :
    List (Request V Time) → Finset V
  | [] => S
  | γ :: rest => by
    classical
    exact if γ.node ∈ S then doubleExtend T budget S rest
      else
        let S' := S ∪ T.pathTo γ.node
        if T.nodeSetCost S' > budget then S
        else doubleExtend T budget S' rest

theorem doubleExtend_nil {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (T : WeightedRootedTree V) (budget : ℝ) (S : Finset V) :
    doubleExtend T budget S ([] : List (Request V Time)) = S := by
  rfl

theorem doubleExtend_cons {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (T : WeightedRootedTree V) (budget : ℝ) (S : Finset V)
    (γ : Request V Time) (rest : List (Request V Time)) :
    doubleExtend T budget S (γ :: rest) =
      by
        classical
        exact if γ.node ∈ S then doubleExtend T budget S rest
          else if T.nodeSetCost (S ∪ T.pathTo γ.node) > budget then S
          else doubleExtend T budget (S ∪ T.pathTo γ.node) rest := by
  rfl

theorem subset_doubleExtend {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (T : WeightedRootedTree V) (budget : ℝ) (S : Finset V) (active : List (Request V Time)) :
    S ⊆ doubleExtend T budget S active := by
  induction active generalizing S with
  | nil => exact Finset.Subset.refl S
  | cons γ rest ih =>
    classical
    rw [doubleExtend_cons]
    split_ifs with hmem hgt
    · exact ih S
    · exact Finset.Subset.refl S
    · exact Finset.subset_union_left.trans (ih (S ∪ T.pathTo γ.node))

theorem isSubtree_doubleExtend {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {T : WeightedRootedTree V} (budget : ℝ) {S : Finset V} (hS : T.IsSubtree S)
    (active : List (Request V Time)) :
    T.IsSubtree (doubleExtend T budget S active) := by
  induction active generalizing S with
  | nil => exact hS
  | cons γ rest ih =>
    classical
    rw [doubleExtend_cons]
    split_ifs with hmem hgt
    · exact ih hS
    · exact hS
    · exact ih (T.isSubtree_union hS (T.isSubtree_pathTo γ.node))

theorem nodeSetCost_doubleExtend_le {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {T : WeightedRootedTree V} {budget : ℝ} {S : Finset V} (hle : T.nodeSetCost S ≤ budget)
    (active : List (Request V Time)) :
    T.nodeSetCost (doubleExtend T budget S active) ≤ budget := by
  induction active generalizing S with
  | nil => exact hle
  | cons γ rest ih =>
    classical
    rw [doubleExtend_cons]
    split_ifs with hmem hgt
    · exact ih hle
    · exact hle
    · exact ih (le_of_not_gt hgt)

/-- Stopping condition of `doubleExtend`. -/
theorem doubleExtend_stopping {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {T : WeightedRootedTree V} {budget : ℝ} {S : Finset V} {active : List (Request V Time)}
    (hpw : active.Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline)
    {γ : Request V Time} (hγ : γ ∈ active)
    (hnot : γ.node ∉ doubleExtend T budget S active) :
    ∃ β ∈ active, β.deadline ≤ γ.deadline ∧ β.node ∉ doubleExtend T budget S active ∧
      budget < T.nodeSetCost (doubleExtend T budget S active ∪ T.pathTo β.node) := by
  induction active generalizing S with
  | nil => cases hγ
  | cons a rest ih =>
    classical
    rw [doubleExtend_cons] at hnot ⊢
    rcases List.pairwise_cons.mp hpw with ⟨ha_lt, hrest_pw⟩
    split_ifs at hnot ⊢ with hmem hgt
    · rcases List.mem_cons.mp hγ with hEq | hγ'
      · rw [hEq] at hnot
        exact absurd (subset_doubleExtend T budget S rest hmem) hnot
      · rcases ih hrest_pw hγ' hnot with ⟨β, hβ, hle, hβnot, hβgt⟩
        exact ⟨β, List.mem_cons_of_mem a hβ, hle, hβnot, hβgt⟩
    · refine ⟨a, List.mem_cons_self, ?_, hmem, hgt⟩
      rcases List.mem_cons.mp hγ with hEq | hγ'
      · rw [hEq]
      · exact (ha_lt γ hγ').le
    · rcases List.mem_cons.mp hγ with hEq | hγ'
      · exfalso
        rw [hEq] at hnot
        exact hnot (subset_doubleExtend T budget (S ∪ T.pathTo a.node) rest
          (Finset.mem_union_right S (T.self_mem_pathTo a.node)))
      · rcases ih hrest_pw hγ' hnot with ⟨β, hβ, hle, hβnot, hβgt⟩
        exact ⟨β, List.mem_cons_of_mem a hβ, hle, hβnot, hβgt⟩

/-- The list of active requests at deadline `d` with respect to partial schedule `sched`, in
increasing deadline order. -/
noncomputable def doubleActive {V Time : Type*} [LinearOrder Time]
    (I : MLAPDInstance V Time) (sched : Schedule I.tree Time) (d : Time) :
    List (Request V Time) := by
  classical
  exact I.sortedReqs.filter fun γ ↦ γ.arrival ≤ d ∧ ¬ IsSatisfiedBySchedule sched γ

theorem doubleActive_eq_filter {V Time : Type*} [LinearOrder Time]
    (I : MLAPDInstance V Time) (sched : Schedule I.tree Time) (d : Time) :
    doubleActive I sched d = by
      classical
      exact I.sortedReqs.filter fun γ ↦ γ.arrival ≤ d ∧ ¬ IsSatisfiedBySchedule sched γ := by
  rfl

/-- One online step of `Double` (`main.tex:154-168`). -/
noncomputable def doubleStep {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (sched : Schedule I.tree Time) (ρ : Request V Time) :
    Schedule I.tree Time := by
  classical
  exact if IsSatisfiedBySchedule sched ρ then sched
    else
      let active := doubleActive I sched ρ.deadline
      let S := doubleExtend I.tree (2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node))
        (I.tree.pathTo ρ.node) active
      let hS : I.tree.IsSubtree S := isSubtree_doubleExtend _ (I.tree.isSubtree_pathTo ρ.node) _
      sched ++ [⟨S, hS, ρ.deadline⟩]

/-- The schedule produced by `Double` on an MLAPD instance `I` (`main.tex:154-168`). -/
noncomputable def doubleSchedule {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) : Schedule I.tree Time :=
  I.sortedReqs.foldl (doubleStep I) []

theorem doubleSchedule_eq_foldl {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) :
    doubleSchedule I = I.sortedReqs.foldl (doubleStep I) [] := by
  rfl

theorem doubleStep_of_satisfied {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} {sched : Schedule I.tree Time} {ρ : Request V Time}
    (hsat : IsSatisfiedBySchedule sched ρ) :
    doubleStep I sched ρ = sched := by
  classical
  simp [doubleStep, hsat]

theorem doubleStep_of_not_satisfied {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} {sched : Schedule I.tree Time} {ρ : Request V Time}
    (hunsat : ¬ IsSatisfiedBySchedule sched ρ) :
    ∃ s : Service I.tree Time,
      s.nodes = doubleExtend I.tree (2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node))
        (I.tree.pathTo ρ.node) (doubleActive I sched ρ.deadline) ∧
      s.time = ρ.deadline ∧
      doubleStep I sched ρ = sched ++ [s] := by
  classical
  let active := doubleActive I sched ρ.deadline
  let S := doubleExtend I.tree (2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node))
    (I.tree.pathTo ρ.node) active
  refine ⟨⟨S, isSubtree_doubleExtend _ (I.tree.isSubtree_pathTo ρ.node) active, ρ.deadline⟩,
    rfl, rfl, ?_⟩
  simp [doubleStep, hunsat, S, active]

/-- Predicate expressing that request `ρ` triggers the `i`-th service of `doubleSchedule I`. -/
def TriggersDouble {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (ρ : Request V Time) (i : Fin (doubleSchedule I).length) : Prop :=
  ρ ∈ I.reqs ∧ ((doubleSchedule I)[i]).time = ρ.deadline

theorem triggersDouble_iff {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} {ρ : Request V Time} {i : Fin (doubleSchedule I).length} :
    TriggersDouble I ρ i ↔ ρ ∈ I.reqs ∧ ((doubleSchedule I)[i]).time = ρ.deadline :=
  Iff.rfl

private noncomputable def doubleTraceStep {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time)
    (st : Schedule I.tree Time × List (Request V Time)) (ρ : Request V Time) :
    Schedule I.tree Time × List (Request V Time) := by
  classical
  exact if IsSatisfiedBySchedule st.1 ρ then st
    else
      let active := doubleActive I st.1 ρ.deadline
      let S := doubleExtend I.tree (2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node))
        (I.tree.pathTo ρ.node) active
      let hS : I.tree.IsSubtree S := isSubtree_doubleExtend _ (I.tree.isSubtree_pathTo ρ.node) _
      (st.1 ++ [⟨S, hS, ρ.deadline⟩], st.2 ++ [ρ])

private lemma foldl_doubleTraceStep_fst {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (reqs : List (Request V Time))
    (st : Schedule I.tree Time × List (Request V Time)) :
    (reqs.foldl (doubleTraceStep I) st).1 = reqs.foldl (doubleStep I) st.1 := by
  induction reqs generalizing st with
  | nil => rfl
  | cons ρ rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    classical
    simp only [doubleTraceStep, doubleStep]
    split_ifs <;> rfl

/-- Packaged execution invariant for `doubleSchedule`. -/
structure DoubleTrace {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time)) : Prop where
  /-- One service per triggering request. -/
  len_eq : sched.length = triggers.length
  /-- Every trigger came from `processed`. -/
  triggers_sub : ∀ ρ ∈ triggers, ρ ∈ processed
  /-- Triggers are strictly ordered by deadline. -/
  triggers_pw : triggers.Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline
  /-- Every processed request is satisfied by `sched`. -/
  satisfied_all : ∀ ρ ∈ processed, IsSatisfiedBySchedule sched ρ
  /-- Service `i` is transmitted at the deadline of trigger `i`. -/
  time_eq : ∀ (i : ℕ) (hi : i < triggers.length),
    (sched[i]'(len_eq ▸ hi)).time = (triggers[i]).deadline
  /-- Service `i` contains `P_{triggers[i]}`. -/
  path_sub : ∀ (i : ℕ) (hi : i < triggers.length),
    I.tree.pathTo (triggers[i]).node ⊆ (sched[i]'(len_eq ▸ hi)).nodes
  /-- Service `i` has cost at most `2 c(P_{triggers[i]})`. -/
  cost_le : ∀ (i : ℕ) (hi : i < triggers.length),
    I.tree.nodeSetCost (sched[i]'(len_eq ▸ hi)).nodes ≤
      2 * I.tree.nodeSetCost (I.tree.pathTo (triggers[i]).node)
  /-- Earlier services do not satisfy later triggers. -/
  unsat_before : ∀ (i j : ℕ) (hi : i < triggers.length) (hj : j < triggers.length), i < j →
    ¬ (triggers[j]).IsSatisfiedBy (sched[i]'(len_eq ▸ hi))
  /-- Stopping witness for any active request not satisfied by service `i`. -/
  stopping : ∀ (i : ℕ) (hi : i < triggers.length) (γ : Request V Time),
    γ ∈ I.reqs → γ.arrival ≤ (triggers[i]).deadline →
    (∀ (j : ℕ) (hj : j < i), ¬ γ.IsSatisfiedBy (sched[j]'(len_eq ▸ (hj.trans hi)))) →
    γ.node ∉ (sched[i]'(len_eq ▸ hi)).nodes →
    ∃ β ∈ I.reqs, β.arrival ≤ (triggers[i]).deadline ∧ β.deadline ≤ γ.deadline ∧
      (∀ (j : ℕ) (hj : j < i), ¬ β.IsSatisfiedBy (sched[j]'(len_eq ▸ (hj.trans hi)))) ∧
      β.node ∉ (sched[i]'(len_eq ▸ hi)).nodes ∧
      2 * I.tree.nodeSetCost (I.tree.pathTo (triggers[i]).node) <
        I.tree.nodeSetCost ((sched[i]'(len_eq ▸ hi)).nodes ∪ I.tree.pathTo β.node)

private lemma doubleTraceStep_preserves {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time))
    (ρ : Request V Time)
    (hinv : DoubleTrace I processed sched triggers)
    (hlt : ∀ γ ∈ processed, γ.deadline < ρ.deadline) :
    DoubleTrace I (processed ++ [ρ])
      (doubleTraceStep I (sched, triggers) ρ).1
      (doubleTraceStep I (sched, triggers) ρ).2 := by
  classical
  have hlen_s : sched.length = triggers.length := hinv.len_eq
  by_cases hsat : IsSatisfiedBySchedule sched ρ
  · have hst : doubleTraceStep I (sched, triggers) ρ = (sched, triggers) := by
      simp [doubleTraceStep, hsat]
    rw [hst]
    refine ⟨hinv.len_eq, ?_, hinv.triggers_pw, ?_, hinv.time_eq, hinv.path_sub,
      hinv.cost_le, hinv.unsat_before, hinv.stopping⟩
    · intro γ hγ
      exact List.mem_append_left _ (hinv.triggers_sub γ hγ)
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · exact hinv.satisfied_all γ hγ'
      · rw [List.mem_singleton.mp hγ']
        exact hsat
  · let active : List (Request V Time) := doubleActive I sched ρ.deadline
    let S : Finset V := doubleExtend I.tree (2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node))
      (I.tree.pathTo ρ.node) active
    let hS : I.tree.IsSubtree S := isSubtree_doubleExtend _ (I.tree.isSubtree_pathTo ρ.node) _
    let sρ : Service I.tree Time := ⟨S, hS, ρ.deadline⟩
    have hst : doubleTraceStep I (sched, triggers) ρ = (sched ++ [sρ], triggers ++ [ρ]) := by
      unfold doubleTraceStep
      rw [ite_eq_right_iff.mpr fun h ↦ (hsat h).elim]
    rw [hst]
    dsimp only
    have hlen : (sched ++ [sρ]).length = (triggers ++ [ρ]).length := by
      simp [hlen_s]
    have hPsub : I.tree.pathTo ρ.node ⊆ S :=
      subset_doubleExtend I.tree _ (I.tree.pathTo ρ.node) active
    have hcost : I.tree.nodeSetCost S ≤ 2 * I.tree.nodeSetCost (I.tree.pathTo ρ.node) := by
      apply nodeSetCost_doubleExtend_le
      have hnn := I.tree.nodeSetCost_nonneg (I.tree.pathTo ρ.node)
      linarith
    have hget_sched_last : (sched ++ [sρ])[triggers.length]'(by simp [hlen_s]) = sρ := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen_s]
    have hget_trig_last : (triggers ++ [ρ])[triggers.length]'(by simp) = ρ := by
      rw [List.getElem_append_right le_rfl]
      simp
    refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · exact List.mem_append_left _ (hinv.triggers_sub γ hγ')
      · exact List.mem_append_right _ hγ'
    · rw [List.pairwise_append]
      refine ⟨hinv.triggers_pw, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact hlt a (hinv.triggers_sub a ha)
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · rcases isSatisfiedBySchedule_iff.mp (hinv.satisfied_all γ hγ') with ⟨s, hs, hsatγ⟩
        exact isSatisfiedBySchedule_iff.mpr ⟨s, List.mem_append_left _ hs, hsatγ⟩
      · rw [List.mem_singleton.mp hγ']
        refine isSatisfiedBySchedule_iff.mpr
          ⟨sρ, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        exact Request.isSatisfiedBy_iff.mpr
          ⟨hPsub (I.tree.self_mem_pathTo ρ.node), ρ.arrival_le_deadline, le_rfl⟩
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < triggers.length
      · have his : i < sched.length := hlen_s ▸ hi'
        rw [List.getElem_append_left his, List.getElem_append_left hi']
        exact hinv.time_eq i hi'
      · have hieq : i = triggers.length := by omega
        subst hieq
        rw [hget_sched_last, hget_trig_last]
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < triggers.length
      · have his : i < sched.length := hlen_s ▸ hi'
        rw [List.getElem_append_left his, List.getElem_append_left hi']
        exact hinv.path_sub i hi'
      · have hieq : i = triggers.length := by omega
        subst hieq
        rw [hget_sched_last, hget_trig_last]
        exact hPsub
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < triggers.length
      · have his : i < sched.length := hlen_s ▸ hi'
        rw [List.getElem_append_left his, List.getElem_append_left hi']
        exact hinv.cost_le i hi'
      · have hieq : i = triggers.length := by omega
        subst hieq
        rw [hget_sched_last, hget_trig_last]
        exact hcost
    · intro i j hi hj hij
      rw [List.length_append, List.length_singleton] at hi hj
      by_cases hj' : j < triggers.length
      · have hi' : i < triggers.length := hij.trans hj'
        have his : i < sched.length := hlen_s ▸ hi'
        rw [List.getElem_append_left his, List.getElem_append_left hj']
        exact hinv.unsat_before i j hi' hj' hij
      · have hjeq : j = triggers.length := by omega
        have hi' : i < triggers.length := by omega
        have his : i < sched.length := hlen_s ▸ hi'
        subst hjeq
        rw [List.getElem_append_left his, hget_trig_last]
        intro hsat'
        apply hsat
        exact isSatisfiedBySchedule_iff.mpr ⟨sched[i]'his, List.getElem_mem his, hsat'⟩
    · intro i hi γ hγ hγarr hγunsat hγnot
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < triggers.length
      · have his : i < sched.length := hlen_s ▸ hi'
        rw [List.getElem_append_left hi'] at hγarr ⊢
        rw [List.getElem_append_left his] at hγnot ⊢
        have hγunsat' : ∀ (j : ℕ) (hj : j < i),
            ¬ γ.IsSatisfiedBy (sched[j]'(hinv.len_eq ▸ (hj.trans hi'))) := by
          intro j hj
          have hjs : j < sched.length := hlen_s ▸ (hj.trans hi')
          have h := hγunsat j hj
          rwa [List.getElem_append_left hjs] at h
        rcases hinv.stopping i hi' γ hγ hγarr hγunsat' hγnot with
          ⟨β, hβ, hβarr, hβdl, hβunsat, hβnot, hβgt⟩
        refine ⟨β, hβ, hβarr, hβdl, ?_, hβnot, hβgt⟩
        intro j hj
        have hjs : j < sched.length := hlen_s ▸ (hj.trans hi')
        rw [List.getElem_append_left hjs]
        exact hβunsat j hj
      · have hieq : i = triggers.length := by omega
        subst hieq
        rw [hget_trig_last] at hγarr ⊢
        rw [hget_sched_last] at hγnot ⊢
        have hγ_unsat_sched : ¬ IsSatisfiedBySchedule sched γ := by
          intro hsatγ
          rcases isSatisfiedBySchedule_iff.mp hsatγ with ⟨s, hs, hsat'⟩
          rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
          have hj' : j < triggers.length := hlen_s ▸ hj
          have h := hγunsat j hj'
          rw [List.getElem_append_left hj] at h
          exact h hsat'
        have hγ_act : γ ∈ active := by
          simp only [active, doubleActive, List.mem_filter, decide_eq_true_eq]
          exact ⟨I.mem_sortedReqs_iff.mpr hγ, hγarr, hγ_unsat_sched⟩
        have hact_pw : active.Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline := by
          simpa only [active, doubleActive] using I.sortedReqs_pairwise_lt.filter _
        rcases doubleExtend_stopping hact_pw hγ_act hγnot with
          ⟨β, hβact, hβdl, hβnot, hβgt⟩
        simp only [active, doubleActive, List.mem_filter, decide_eq_true_eq] at hβact
        refine ⟨β, I.mem_sortedReqs_iff.mp hβact.1, hβact.2.1, hβdl, ?_, hβnot, hβgt⟩
        intro j hj
        have hjs : j < sched.length := hlen_s ▸ hj
        rw [List.getElem_append_left hjs]
        intro hsatβ
        exact hβact.2.2 (isSatisfiedBySchedule_iff.mpr ⟨sched[j]'hjs, List.getElem_mem hjs, hsatβ⟩)

private lemma foldl_doubleTraceStep_invariant {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (rest processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time))
    (hinv : DoubleTrace I processed sched triggers)
    (hpw : (processed ++ rest).Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline) :
    DoubleTrace I (processed ++ rest)
      (rest.foldl (doubleTraceStep I) (sched, triggers)).1
      (rest.foldl (doubleTraceStep I) (sched, triggers)).2 := by
  induction rest generalizing processed sched triggers with
  | nil => simpa using hinv
  | cons ρ tail ih =>
    simp only [List.foldl_cons]
    have hlt : ∀ γ ∈ processed, γ.deadline < ρ.deadline := by
      have h1 := (List.pairwise_append.mp hpw).2.2
      intro γ hγ
      exact h1 γ hγ ρ List.mem_cons_self
    have hstep := doubleTraceStep_preserves I processed sched triggers ρ hinv hlt
    have hpw' : ((processed ++ [ρ]) ++ tail).Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline := by
      simpa [List.append_assoc] using hpw
    have hres := ih (processed ++ [ρ])
      ((doubleTraceStep I (sched, triggers) ρ).1)
      ((doubleTraceStep I (sched, triggers) ρ).2) hstep hpw'
    simpa [List.append_assoc] using hres

/-- Existence of a `DoubleTrace` witnessing all execution invariants of `doubleSchedule I`. -/
theorem doubleSchedule_trace {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) :
    ∃ triggers : List (Request V Time),
      DoubleTrace I I.sortedReqs (doubleSchedule I) triggers := by
  let st := I.sortedReqs.foldl (doubleTraceStep I) ([], [])
  refine ⟨st.2, ?_⟩
  have hinit : DoubleTrace I [] [] [] :=
    ⟨rfl, fun _ h ↦ h, List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ _ hi _ _ ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ hi _ _ _ _ _ ↦ (Nat.not_lt_zero _ hi).elim⟩
  have hres := foldl_doubleTraceStep_invariant I I.sortedReqs [] [] [] hinit
    (by simpa using I.sortedReqs_pairwise_lt)
  have hfst : st.1 = doubleSchedule I := foldl_doubleTraceStep_fst I I.sortedReqs ([], [])
  simpa [st, hfst] using hres

/-- `Double` always produces a feasible schedule for any MLAPD instance. -/
theorem doubleSchedule_isFeasible {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) : I.IsFeasibleSchedule (doubleSchedule I) := by
  rcases doubleSchedule_trace I with ⟨_, hinv⟩
  rw [I.isFeasibleSchedule_iff]
  intro ρ hρ
  exact hinv.satisfied_all ρ (I.mem_sortedReqs_iff.mpr hρ)

/-- Any request triggering service `i` of `Double` equals `triggers[i]` in any `DoubleTrace`. -/
theorem triggersDouble_eq_trace {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} {triggers : List (Request V Time)}
    (hinv : DoubleTrace I I.sortedReqs (doubleSchedule I) triggers)
    {ρ : Request V Time} {i : Fin (doubleSchedule I).length}
    (htrig : TriggersDouble I ρ i) :
    ρ = triggers[i.1]'(hinv.len_eq ▸ i.2) := by
  have hi : i.1 < triggers.length := hinv.len_eq ▸ i.2
  have hmem : triggers[i.1]'hi ∈ I.reqs :=
    I.mem_sortedReqs_iff.mp (hinv.triggers_sub _ (List.getElem_mem hi))
  have hd : ((doubleSchedule I)[i.1]'i.2).time = (triggers[i.1]'hi).deadline :=
    hinv.time_eq i.1 hi
  exact I.eq_of_deadline_eq htrig.1 hmem (htrig.2.symm.trans hd)

/-- Core doubling property on paths: if two triggering requests `triggers[i₁]` and `triggers[i₂]`
with `i₁ < i₂` satisfy `(triggers[i₂]).arrival ≤ (triggers[i₁]).deadline`, then
`S_{i₁} ⊂ P_{ρ_{i₂}}` and `2 · c(P_{ρ_{i₁}}) < c(P_{ρ_{i₂}})`. -/
theorem double_path_doubling_step {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} (hpath : I.tree.IsRootedPath)
    {triggers : List (Request V Time)}
    (hinv : DoubleTrace I I.sortedReqs (doubleSchedule I) triggers)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < triggers.length) (hi₂ : i₂ < triggers.length) (h12 : i₁ < i₂)
    (harr : (triggers[i₂]).arrival ≤ (triggers[i₁]).deadline) :
    ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).nodes ⊂ I.tree.pathTo (triggers[i₂]).node ∧
      2 * I.tree.nodeSetCost (I.tree.pathTo (triggers[i₁]).node) <
        I.tree.nodeSetCost (I.tree.pathTo (triggers[i₂]).node) := by
  have hd_lt : (triggers[i₁]).deadline < (triggers[i₂]).deadline :=
    (List.pairwise_iff_getElem.mp hinv.triggers_pw) i₁ i₂ hi₁ hi₂ h12
  have hnot_mem : (triggers[i₂]).node ∉ ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).nodes := by
    intro hmem
    apply hinv.unsat_before i₁ i₂ hi₁ hi₂ h12
    rw [Request.isSatisfiedBy_iff, hinv.time_eq i₁ hi₁]
    exact ⟨hmem, harr, hd_lt.le⟩
  have hssub : ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).nodes ⊂
      I.tree.pathTo (triggers[i₂]).node :=
    I.tree.ssubset_of_not_mem_of_isRootedPath hpath
      ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).isSubtree hnot_mem
  refine ⟨hssub, ?_⟩
  have hmem₂ : triggers[i₂] ∈ I.reqs :=
    I.mem_sortedReqs_iff.mp (hinv.triggers_sub _ (List.getElem_mem hi₂))
  have hunsat₂ : ∀ (j : ℕ) (hj : j < i₁),
      ¬ (triggers[i₂]).IsSatisfiedBy ((doubleSchedule I)[j]'(hinv.len_eq ▸ (hj.trans hi₁))) :=
    fun j hj ↦ hinv.unsat_before j i₂ (hj.trans hi₁) hi₂ (hj.trans h12)
  rcases hinv.stopping i₁ hi₁ (triggers[i₂]) hmem₂ harr hunsat₂ hnot_mem with
    ⟨β, hβreqs, hβarr, hβdl, hβunsat, hβnot, hβgt⟩
  have hS1_ssub_β : ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).nodes ⊂ I.tree.pathTo β.node :=
    I.tree.ssubset_of_not_mem_of_isRootedPath hpath
      ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).isSubtree hβnot
  have hunion_β : ((doubleSchedule I)[i₁]'(hinv.len_eq ▸ hi₁)).nodes ∪ I.tree.pathTo β.node =
      I.tree.pathTo β.node :=
    Finset.union_eq_right.mpr hS1_ssub_β.subset
  rw [hunion_β] at hβgt
  by_cases hβeq : β = triggers[i₂]
  · rwa [hβeq] at hβgt
  · have hβlt : β.deadline < (triggers[i₂]).deadline :=
      lt_of_le_of_ne hβdl fun heq ↦ hβeq (I.eq_of_deadline_eq hβreqs hmem₂ heq)
    rcases isSatisfiedBySchedule_iff.mp
        (hinv.satisfied_all β (I.mem_sortedReqs_iff.mpr hβreqs)) with ⟨sk, hsk, hsatβ⟩
    rcases List.mem_iff_getElem.mp hsk with ⟨k, hk, rfl⟩
    have hk' : k < triggers.length := hinv.len_eq ▸ hk
    have hsatβ' := Request.isSatisfiedBy_iff.mp hsatβ
    have hk_gt : i₁ < k := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hβunsat k hlt hsatβ
      · exact hβnot hsatβ'.1
    have htk_lt : ((doubleSchedule I)[k]'hk).time < (triggers[i₂]).deadline :=
      hsatβ'.2.2.trans_lt hβlt
    have hk_lt : k < i₂ := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt | rfl
      · have hdl := (List.pairwise_iff_getElem.mp hinv.triggers_pw) i₂ k hi₂ hk' hlt
        rw [hinv.time_eq k hk'] at htk_lt
        exact not_lt_of_gt hdl htk_lt
      · rw [hinv.time_eq i₂ hi₂] at htk_lt
        exact lt_irrefl _ htk_lt
    have hρ₂_not_sk : (triggers[i₂]).node ∉ ((doubleSchedule I)[k]'hk).nodes := by
      intro hmem
      apply hinv.unsat_before k i₂ hk' hi₂ hk_lt
      rw [Request.isSatisfiedBy_iff]
      have hti₁_lt_tk : (triggers[i₁]).deadline < ((doubleSchedule I)[k]'hk).time := by
        rw [hinv.time_eq k hk']
        exact (List.pairwise_iff_getElem.mp hinv.triggers_pw) i₁ k hi₁ hk' hk_gt
      exact ⟨hmem, harr.trans hti₁_lt_tk.le, htk_lt.le⟩
    have hsk_ssub : ((doubleSchedule I)[k]'hk).nodes ⊂ I.tree.pathTo (triggers[i₂]).node :=
      I.tree.ssubset_of_not_mem_of_isRootedPath hpath
        ((doubleSchedule I)[k]'hk).isSubtree hρ₂_not_sk
    have hPβ_sub_sk : I.tree.pathTo β.node ⊆ ((doubleSchedule I)[k]'hk).nodes :=
      I.tree.pathTo_subset_of_mem ((doubleSchedule I)[k]'hk).isSubtree hsatβ'.1
    have hcost_β_lt : I.tree.nodeSetCost (I.tree.pathTo β.node) <
        I.tree.nodeSetCost (I.tree.pathTo (triggers[i₂]).node) :=
      I.tree.nodeSetCost_lt_of_ssubset (Finset.ssubset_of_subset_of_ssubset hPβ_sub_sk hsk_ssub)
    linarith

/-- At most one larger `Double` service (`c(S) ≥ c(O)`) can be triggered by requests satisfied by
a given service `O` on a rooted path (`main.tex:183`). -/
theorem double_at_most_one_larger {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} (hpath : I.tree.IsRootedPath)
    {triggers : List (Request V Time)}
    (hinv : DoubleTrace I I.sortedReqs (doubleSchedule I) triggers)
    {O : Service I.tree Time}
    {i₁ i₂ : Fin (doubleSchedule I).length}
    (hbig₁ : I.tree.nodeSetCost O.nodes ≤ I.tree.nodeSetCost ((doubleSchedule I)[i₁]).nodes)
    (hsat₁ : (triggers[i₁.1]'(hinv.len_eq ▸ i₁.2)).IsSatisfiedBy O)
    (hsat₂ : (triggers[i₂.1]'(hinv.len_eq ▸ i₂.2)).IsSatisfiedBy O) :
    i₂.1 ≤ i₁.1 := by
  by_contra hlt
  push Not at hlt
  have h1 := Request.isSatisfiedBy_iff.mp hsat₁
  have h2 := Request.isSatisfiedBy_iff.mp hsat₂
  have harr : (triggers[i₂.1]'(hinv.len_eq ▸ i₂.2)).arrival ≤
      (triggers[i₁.1]'(hinv.len_eq ▸ i₁.2)).deadline := h2.2.1.trans h1.2.2
  have hssub := (double_path_doubling_step hpath hinv
    (hinv.len_eq ▸ i₁.2) (hinv.len_eq ▸ i₂.2) hlt harr).1
  have hO_sub_S1 : O.nodes ⊆ ((doubleSchedule I)[i₁]).nodes :=
    (I.tree.subset_iff_nodeSetCost_le hpath O.isSubtree
      ((doubleSchedule I)[i₁]).isSubtree).mpr hbig₁
  have hP2_sub_O : I.tree.pathTo (triggers[i₂.1]'(hinv.len_eq ▸ i₂.2)).node ⊆ O.nodes :=
    I.tree.pathTo_subset_of_mem O.isSubtree h2.1
  have hssub' : O.nodes ⊂ O.nodes :=
    Finset.ssubset_of_subset_of_ssubset hO_sub_S1
      (Finset.ssubset_of_ssubset_of_subset hssub hP2_sub_O)
  exact lt_irrefl _ hssub'

end Papers.arxiv_2108_04422
