module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Rotation Lemma and Structural Properties of Optimal Clustering Trees

This module formalizes all results of Section 2 of `arXiv:2105.12093` under standard Lean axioms:

## Main results

* `rotation_lemma_nat`, `rotation_lemma`: Rotation Lemma (`lemma:rotate`, `main.tex:277-280`),
  computing the exact change in `DC-value` under a left/right binary tree rotation.
* `optimal_root_cut_empty_of_not_connected`: Claim (`claim:disconn`, `main.tex:312-314`; Dasgupta
  2016 Lemma 2, proved unconditionally from scratch): the root cut of an optimal clustering tree
  of a disconnected graph is empty.
* `optimal_subtree_connected`: Theorem (`thm:conn`, `main.tex:307-309`): every subtree of an
  optimal clustering tree of a connected graph induces a connected subgraph.
* `optimal_isViable`: Corollary (`cor:cut`, `main.tex:322-324`): every optimal clustering tree of
  any graph (connected or disconnected) is viable, i.e., every internal cut is inclusion-wise
  minimal.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Basic Context & Subtree Properties -/

/-- If `(C.plug t).leafList` has no duplicates, then `t.leafList` has no duplicates. -/
theorem nodup_of_plug_nodup {V : Type u} (C : BinTreeContext V) {t : BinTree V}
    (h : (C.plug t).leafList.Nodup) : t.leafList.Nodup := by
  induction C with
  | hole => exact h
  | left C r ih =>
    rw [BinTreeContext.plug_left, BinTree.leafList_node, List.nodup_append] at h
    exact ih h.1
  | right l C ih =>
    rw [BinTreeContext.plug_right, BinTree.leafList_node, List.nodup_append] at h
    exact ih h.2.1

/-- Swapping the two children of a node preserves `dcCost`. -/
theorem dcCost_swap {V : Type u} (G : SimpleGraph V) (l r : BinTree V) :
    dcCost G (.node l r) = dcCost G (.node r l) := by
  classical
  simp only [dcCost_node, cutEdgeCount_comm G l.leafSet r.leafSet, Finset.union_comm]
  omega

/-- Swapping the two children of a node preserves `leafList.Nodup`. -/
theorem nodup_swap {V : Type u} {l r : BinTree V} (h : (BinTree.node l r).leafList.Nodup) :
    (BinTree.node r l).leafList.Nodup := by
  rw [BinTree.leafList_node, List.nodup_append] at h ⊢
  exact ⟨h.2.1, h.1, fun a ha b hb => Ne.symm (h.2.2 b hb a ha)⟩

/-- Left rotation preserves `leafSet`. -/
theorem leafSet_rotate_left {V : Type u} (a b c : BinTree V) :
    (BinTree.node a (.node b c)).leafSet = (BinTree.node (.node a b) c).leafSet := by
  classical
  simp [BinTree.leafSet_node, Finset.union_assoc]

/-- Left rotation preserves `leafList.Nodup`. -/
theorem nodup_rotate_left {V : Type u} {a b c : BinTree V}
    (h : (BinTree.node a (.node b c)).leafList.Nodup) :
    (BinTree.node (.node a b) c).leafList.Nodup := by
  simp only [BinTree.leafList_node, List.append_assoc] at h ⊢
  exact h

/-- Right rotation preserves `leafList.Nodup`. -/
theorem nodup_rotate_right {V : Type u} {a b c : BinTree V}
    (h : (BinTree.node (.node a b) c).leafList.Nodup) :
    (BinTree.node a (.node b c)).leafList.Nodup := by
  simp only [BinTree.leafList_node, List.append_assoc] at h ⊢
  exact h

/-! ### Rotation Lemma (`lemma:rotate`) -/

/-- Local form of the Rotation Lemma at the rotated subtree (`lemma:rotate`, `main.tex:277-280`). -/
theorem rotation_lemma_local_nat {V : Type u} (G : SimpleGraph V) (a b c : BinTree V)
    (hnodup : (BinTree.node a (.node b c)).leafList.Nodup) :
    dcCost G (.node a (.node b c)) + a.leafSet.card * cutEdgeCount G b.leafSet c.leafSet =
      dcCost G (.node (.node a b) c) + c.leafSet.card * cutEdgeCount G a.leafSet b.leafSet := by
  classical
  have habc : Disjoint a.leafSet (b.leafSet ∪ c.leafSet) := by
    have h := BinTree.disjoint_leafSet_of_nodup hnodup
    simpa [BinTree.leafSet_node] using h
  have hab : Disjoint a.leafSet b.leafSet := (Finset.disjoint_union_right.mp habc).1
  have hac : Disjoint a.leafSet c.leafSet := (Finset.disjoint_union_right.mp habc).2
  have hbc : Disjoint b.leafSet c.leafSet := by
    rw [BinTree.leafList_node, List.nodup_append] at hnodup
    exact BinTree.disjoint_leafSet_of_nodup hnodup.2.1
  have hab_c : Disjoint (a.leafSet ∪ b.leafSet) c.leafSet :=
    Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  simp only [dcCost_node, BinTree.leafSet_node]
  rw [cutEdgeCount_union_right G a.leafSet b.leafSet c.leafSet hbc,
    cutEdgeCount_union_left G a.leafSet b.leafSet c.leafSet hab,
    Finset.card_union_of_disjoint habc, Finset.card_union_of_disjoint hbc,
    Finset.card_union_of_disjoint hab_c, Finset.card_union_of_disjoint hab]
  ring

/-- Rotation Lemma (`lemma:rotate`, `main.tex:277-280`) in natural-number form for any context `C`:
rotating `node a (node b c)` left to `node (node a b) c` inside `C` satisfies
`DC(T) + |a| * m(G[b, c]) = DC(T') + |c| * m(G[a, b])`. -/
theorem rotation_lemma_nat {V : Type u} (G : SimpleGraph V) (C : BinTreeContext V)
    (a b c : BinTree V) (hnodup : (BinTree.node a (.node b c)).leafList.Nodup) :
    dcCost G (C.plug (.node a (.node b c))) + a.leafSet.card * cutEdgeCount G b.leafSet c.leafSet =
      dcCost G (C.plug (.node (.node a b) c)) +
        c.leafSet.card * cutEdgeCount G a.leafSet b.leafSet := by
  have hplug := dcCost_plug_add G C (leafSet_rotate_left a b c)
  have hloc := rotation_lemma_local_nat G a b c hnodup
  omega

/-- **Rotation Lemma** (`lemma:rotate`, `main.tex:277-280`):
for clustering trees `T = C[node a (node b c)]` and `T' = C[node (node a b) c]` related by a left
(equivalently right) tree rotation,
`DC-value(G, T) - DC-value(G, T') = n(G[c]) * m(G[a, b]) - n(G[a]) * m(G[b, c])`. -/
theorem rotation_lemma {V : Type u} (G : SimpleGraph V) (C : BinTreeContext V)
    (a b c : BinTree V) (hnodup : (BinTree.node a (.node b c)).leafList.Nodup) :
    (dcCost G (C.plug (.node a (.node b c))) : ℤ) -
        (dcCost G (C.plug (.node (.node a b) c)) : ℤ) =
      (c.leafSet.card : ℤ) * (cutEdgeCount G a.leafSet b.leafSet : ℤ) -
        (a.leafSet.card : ℤ) * (cutEdgeCount G b.leafSet c.leafSet : ℤ) := by
  have h := rotation_lemma_nat G C a b c hnodup
  have hZ : ((dcCost G (C.plug (.node a (.node b c))) +
      a.leafSet.card * cutEdgeCount G b.leafSet c.leafSet : ℕ) : ℤ) =
      ((dcCost G (C.plug (.node (.node a b) c)) +
      c.leafSet.card * cutEdgeCount G a.leafSet b.leafSet : ℕ) : ℤ) := congrArg Nat.cast h
  push_cast at hZ
  linarith

/-! ### Restriction of Clustering Trees and Claim `claim:disconn` -/

/-- `T.restrict S` is `some` iff `T` has at least one leaf in `S`. -/
theorem restrict_isSome_iff {V : Type u} (S : Finset V) (T : BinTree V) :
    (T.restrict S).isSome ↔ ∃ v ∈ T.leafSet, v ∈ S := by
  classical
  induction T with
  | leaf v =>
    rw [BinTree.restrict_leaf]
    simp only [BinTree.leafSet_leaf, Finset.mem_singleton, exists_eq_left]
    split_ifs with hv <;> simp [hv]
  | node l r ihl ihr =>
    rw [BinTree.restrict_node]
    simp only [BinTree.mem_leafSet_node]
    cases hl : l.restrict S <;> cases hr : r.restrict S <;>
      simp_all only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_iff,
        true_iff, not_exists, not_and]
    · intro v hv hS
      rcases hv with hvl | hvr
      · exact ihl v hvl hS
      · exact ihr v hvr hS
    · rcases ihr with ⟨v, hvr, hS⟩
      exact ⟨v, Or.inr hvr, hS⟩
    · rcases ihl with ⟨v, hvl, hS⟩
      exact ⟨v, Or.inl hvl, hS⟩
    · rcases ihl with ⟨v, hvl, hS⟩
      exact ⟨v, Or.inl hvl, hS⟩

/-- Membership in the leaf list of a restricted binary tree. -/
theorem mem_leafList_restrict {V : Type u} {S : Finset V} {T T' : BinTree V}
    (h : T.restrict S = some T') {v : V} :
    v ∈ T'.leafList ↔ v ∈ T.leafList ∧ v ∈ S := by
  classical
  induction T generalizing T' with
  | leaf u =>
    rw [BinTree.restrict_leaf] at h
    split_ifs at h with hu
    · cases h
      simp only [BinTree.leafList_leaf, List.mem_singleton]
      exact ⟨fun hv => ⟨hv, hv ▸ hu⟩, fun ⟨hv, _⟩ => hv⟩
  | node l r ihl ihr =>
    rw [BinTree.restrict_node] at h
    cases hl : l.restrict S with
    | none =>
      rw [hl] at h
      cases hr : r.restrict S with
      | none => rw [hr] at h; cases h
      | some tr =>
        rw [hr] at h
        cases h
        have hnone : ∀ w ∈ l.leafSet, w ∉ S := by
          have := (restrict_isSome_iff S l).not.mp (by simp [hl])
          simpa using this
        rw [ihr hr]
        simp only [BinTree.leafList_node, List.mem_append]
        exact ⟨fun ⟨hvr, hvS⟩ => ⟨Or.inr hvr, hvS⟩, fun ⟨hvlr, hvS⟩ =>
          ⟨hvlr.resolve_left (fun hvl => hnone v (BinTree.mem_leafSet.mpr hvl) hvS), hvS⟩⟩
    | some tl =>
      rw [hl] at h
      cases hr : r.restrict S with
      | none =>
        rw [hr] at h
        cases h
        have hnone : ∀ w ∈ r.leafSet, w ∉ S := by
          have := (restrict_isSome_iff S r).not.mp (by simp [hr])
          simpa using this
        rw [ihl hl]
        simp only [BinTree.leafList_node, List.mem_append]
        exact ⟨fun ⟨hvl, hvS⟩ => ⟨Or.inl hvl, hvS⟩, fun ⟨hvlr, hvS⟩ =>
          ⟨hvlr.resolve_right (fun hvr => hnone v (BinTree.mem_leafSet.mpr hvr) hvS), hvS⟩⟩
      | some tr =>
        rw [hr] at h
        cases h
        simp only [BinTree.leafList_node, List.mem_append, ihl hl, ihr hr]
        tauto

/-- The leaf set of `T.restrict S` is `T.leafSet ∩ S`. -/
theorem leafSet_restrict {V : Type u} [DecidableEq V] {S : Finset V} {T T' : BinTree V}
    (h : T.restrict S = some T') : T'.leafSet = T.leafSet ∩ S := by
  ext v
  simp [BinTree.mem_leafSet, mem_leafList_restrict h]

/-- Restriction preserves `leafList.Nodup`. -/
theorem nodup_restrict {V : Type u} {S : Finset V} {T T' : BinTree V}
    (hnodup : T.leafList.Nodup) (h : T.restrict S = some T') : T'.leafList.Nodup := by
  classical
  induction T generalizing T' with
  | leaf u =>
    rw [BinTree.restrict_leaf] at h
    split_ifs at h with hu
    · cases h; exact hnodup
  | node l r ihl ihr =>
    rw [BinTree.leafList_node, List.nodup_append] at hnodup
    rw [BinTree.restrict_node] at h
    cases hl : l.restrict S with
    | none =>
      rw [hl] at h
      cases hr : r.restrict S with
      | none => rw [hr] at h; cases h
      | some tr => rw [hr] at h; cases h; exact ihr hnodup.2.1 hr
    | some tl =>
      rw [hl] at h
      cases hr : r.restrict S with
      | none => rw [hr] at h; cases h; exact ihl hnodup.1 hl
      | some tr =>
        rw [hr] at h
        cases h
        rw [BinTree.leafList_node, List.nodup_append]
        refine ⟨ihl hnodup.1 hl, ihr hnodup.2.1 hr, fun a ha b hb => ?_⟩
        exact hnodup.2.2 a ((mem_leafList_restrict hl).mp ha).1 b
          ((mem_leafList_restrict hr).mp hb).1

/-- Helper: combined `dcCost` of restricting `T` to two disjoint sets `S₁, S₂`. -/
private noncomputable def splitCost {V : Type u} (G : SimpleGraph V) (S₁ S₂ : Finset V)
    (T : BinTree V) : ℕ :=
  (match T.restrict S₁ with | none => 0 | some t₁ => dcCost G t₁) +
  (match T.restrict S₂ with | none => 0 | some t₂ => dcCost G t₂)

private lemma optCost_restrict_node {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (l r : BinTree V) :
    (match (BinTree.node l r).restrict S with | none => 0 | some t => dcCost G t) =
      cutEdgeCount G (l.leafSet ∩ S) (r.leafSet ∩ S) *
        ((l.leafSet ∩ S) ∪ (r.leafSet ∩ S)).card +
      (match l.restrict S with | none => 0 | some tl => dcCost G tl) +
      (match r.restrict S with | none => 0 | some tr => dcCost G tr) := by
  have hempty_l : l.restrict S = none → l.leafSet ∩ S = ∅ := by
    intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have := (restrict_isSome_iff S l).mpr
      ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    simp [h] at this
  have hempty_r : r.restrict S = none → r.leafSet ∩ S = ∅ := by
    intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have := (restrict_isSome_iff S r).mpr
      ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    simp [h] at this
  rw [BinTree.restrict_node]
  cases hl : l.restrict S with
  | none =>
    have hle := hempty_l hl
    cases hr : r.restrict S with
    | none =>
      have hre := hempty_r hr
      simp [hle, hre]
    | some tr =>
      simp [hle]
  | some tl =>
    cases hr : r.restrict S with
    | none =>
      have hre := hempty_r hr
      simp [hre]
    | some tr =>
      simp only [dcCost_node, leafSet_restrict hl, leafSet_restrict hr]

/-- Splitting a clustering tree along a zero-edge partition `(S₁, S₂)` never increases `dcCost`. -/
private lemma splitCost_le_dcCost {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (S₁ S₂ : Finset V) (hdisj : Disjoint S₁ S₂)
    (hnoedge : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    ∀ T : BinTree V, T.leafList.Nodup → T.leafSet ⊆ S₁ ∪ S₂ →
      splitCost G S₁ S₂ T ≤ dcCost G T := by
  intro T hnodup hsub
  induction T with
  | leaf v =>
    unfold splitCost
    rw [BinTree.restrict_leaf, BinTree.restrict_leaf, dcCost_leaf]
    split_ifs <;> simp [dcCost_leaf]
  | node l r ihl ihr =>
    rw [BinTree.leafList_node, List.nodup_append] at hnodup
    have hsub_l : l.leafSet ⊆ S₁ ∪ S₂ :=
      Finset.Subset.trans (by simp [BinTree.leafSet_node]) hsub
    have hsub_r : r.leafSet ⊆ S₁ ∪ S₂ :=
      Finset.Subset.trans (by simp [BinTree.leafSet_node]) hsub
    have hihl := ihl hnodup.1 hsub_l
    have hihr := ihr hnodup.2.1 hsub_r
    have hl_eq : l.leafSet = (l.leafSet ∩ S₁) ∪ (l.leafSet ∩ S₂) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => (Finset.mem_union.mp (hsub_l hv)).imp (⟨hv, ·⟩) (⟨hv, ·⟩),
        fun h => h.elim And.left And.left⟩
    have hr_eq : r.leafSet = (r.leafSet ∩ S₁) ∪ (r.leafSet ∩ S₂) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => (Finset.mem_union.mp (hsub_r hv)).imp (⟨hv, ·⟩) (⟨hv, ·⟩),
        fun h => h.elim And.left And.left⟩
    have hd_l : Disjoint (l.leafSet ∩ S₁) (l.leafSet ∩ S₂) :=
      Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd_r : Disjoint (r.leafSet ∩ S₁) (r.leafSet ∩ S₂) :=
      Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hcut12 : cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₂) = 0 :=
      cutEdgeCount_eq_zero_iff.mpr fun u hu v hv =>
        hnoedge u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
    have hcut21 : cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₁) = 0 :=
      cutEdgeCount_eq_zero_iff.mpr fun u hu v hv => fun hadj =>
        hnoedge v (Finset.mem_inter.mp hv).2 u (Finset.mem_inter.mp hu).2 hadj.symm
    have hcut_eq : cutEdgeCount G l.leafSet r.leafSet =
        cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) +
        cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) := by
      conv_lhs => rw [hl_eq, hr_eq]
      rw [cutEdgeCount_union_left G _ _ _ hd_l,
        cutEdgeCount_union_right G _ _ _ hd_r,
        cutEdgeCount_union_right G _ _ _ hd_r, hcut12, hcut21]
      omega
    have hcard1 : ((l.leafSet ∩ S₁) ∪ (r.leafSet ∩ S₁)).card ≤ (l.leafSet ∪ r.leafSet).card :=
      Finset.card_le_card
        (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left)
    have hcard2 : ((l.leafSet ∩ S₂) ∪ (r.leafSet ∩ S₂)).card ≤ (l.leafSet ∪ r.leafSet).card :=
      Finset.card_le_card
        (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left)
    unfold splitCost at hihl hihr ⊢
    rw [optCost_restrict_node G S₁ l r, optCost_restrict_node G S₂ l r, dcCost_node]
    rw [hcut_eq, Nat.add_mul]
    have hm1 := Nat.mul_le_mul_left (cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁)) hcard1
    have hm2 := Nat.mul_le_mul_left (cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂)) hcard2
    omega

/-- **Claim** (`claim:disconn`, `main.tex:312-314`; Dasgupta 2016, Lemma 2):
for any disconnected finite graph `G` and any optimal clustering tree `T = node l r` of `G`,
the cut induced by the root is empty (`m(G[l, r]) = 0`). -/
theorem optimal_root_cut_empty_of_not_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hdisc : ¬ G.Connected) {l r : BinTree V} (hopt : IsOptimalClusteringTree G (.node l r)) :
    cutEdgeCount G l.leafSet r.leafSet = 0 := by
  classical
  have hneV : Nonempty V := by
    obtain ⟨v, _⟩ := (BinTree.node l r).leafSet_nonempty
    exact ⟨v⟩
  have hnotpre : ¬ G.Preconnected := fun hpre => hdisc ⟨hpre⟩
  unfold Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨u₀, v₀, hnotreach⟩ := hnotpre
  let S₁ : Finset V := Finset.univ.filter (fun x => G.Reachable u₀ x)
  let S₂ : Finset V := Finset.univ.filter (fun x => ¬ G.Reachable u₀ x)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hS₁_ne : S₁.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl u₀⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotreach⟩⟩
  have hnoedge : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact (Finset.mem_filter.mp hv).2 ((Finset.mem_filter.mp hu).2.trans hadj.reachable)
  have hT_univ : (BinTree.node l r).leafSet = Finset.univ := hopt.isClusteringTree.leafSet_eq_univ
  have hsome1 : ((BinTree.node l r).restrict S₁).isSome := by
    rw [restrict_isSome_iff]
    obtain ⟨x, hx⟩ := hS₁_ne
    exact ⟨x, by rw [hT_univ]; exact Finset.mem_univ x, hx⟩
  have hsome2 : ((BinTree.node l r).restrict S₂).isSome := by
    rw [restrict_isSome_iff]
    obtain ⟨x, hx⟩ := hS₂_ne
    exact ⟨x, by rw [hT_univ]; exact Finset.mem_univ x, hx⟩
  obtain ⟨T₁, hT₁⟩ := Option.isSome_iff_exists.mp hsome1
  obtain ⟨T₂, hT₂⟩ := Option.isSome_iff_exists.mp hsome2
  have hT₁_set : T₁.leafSet = S₁ := by
    rw [leafSet_restrict hT₁, hT_univ, Finset.univ_inter]
  have hT₂_set : T₂.leafSet = S₂ := by
    rw [leafSet_restrict hT₂, hT_univ, Finset.univ_inter]
  have hcl : (BinTree.node T₁ T₂).IsClusteringTree := by
    rw [BinTree.isClusteringTree_iff]
    refine ⟨?_, ?_⟩
    · rw [BinTree.leafList_node, List.nodup_append]
      refine ⟨nodup_restrict hopt.isClusteringTree.nodup hT₁,
        nodup_restrict hopt.isClusteringTree.nodup hT₂, fun a ha b hb hab => ?_⟩
      subst hab
      have ha' : a ∈ S₁ := by rw [← hT₁_set]; exact BinTree.mem_leafSet.mpr ha
      have hb' : a ∈ S₂ := by rw [← hT₂_set]; exact BinTree.mem_leafSet.mpr hb
      exact Finset.disjoint_left.mp hdisj ha' hb'
    · intro x
      rw [BinTree.leafList_node, List.mem_append, ← BinTree.mem_leafSet, ← BinTree.mem_leafSet,
        hT₁_set, hT₂_set, ← Finset.mem_union, hunion]
      exact Finset.mem_univ x
  have hle_opt : dcCost G (.node l r) ≤ dcCost G (.node T₁ T₂) := by
    rw [hopt.dcCost_eq]
    exact dcValue_le hcl
  have hcut12_top : cutEdgeCount G T₁.leafSet T₂.leafSet = 0 := by
    rw [hT₁_set, hT₂_set]
    exact cutEdgeCount_eq_zero_iff.mpr hnoedge
  have hcost_new : dcCost G (.node T₁ T₂) = splitCost G S₁ S₂ (.node l r) := by
    rw [dcCost_node, hcut12_top]
    simp only [zero_mul, zero_add, splitCost, hT₁, hT₂]
  by_contra hne0
  have hpos : 0 < cutEdgeCount G l.leafSet r.leafSet := Nat.pos_of_ne_zero hne0
  have hnodup_lr := hopt.isClusteringTree.nodup
  rw [BinTree.leafList_node, List.nodup_append] at hnodup_lr
  have hsub_l : l.leafSet ⊆ S₁ ∪ S₂ := by rw [hunion]; exact Finset.subset_univ _
  have hsub_r : r.leafSet ⊆ S₁ ∪ S₂ := by rw [hunion]; exact Finset.subset_univ _
  have hle_l := splitCost_le_dcCost G S₁ S₂ hdisj hnoedge l hnodup_lr.1 hsub_l
  have hle_r := splitCost_le_dcCost G S₁ S₂ hdisj hnoedge r hnodup_lr.2.1 hsub_r
  have hl_eq : l.leafSet = (l.leafSet ∩ S₁) ∪ (l.leafSet ∩ S₂) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => (Finset.mem_union.mp (hsub_l hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun h => h.elim And.left And.left⟩
  have hr_eq : r.leafSet = (r.leafSet ∩ S₁) ∪ (r.leafSet ∩ S₂) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => (Finset.mem_union.mp (hsub_r hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun h => h.elim And.left And.left⟩
  have hd_l : Disjoint (l.leafSet ∩ S₁) (l.leafSet ∩ S₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd_r : Disjoint (r.leafSet ∩ S₁) (r.leafSet ∩ S₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hcut12 : cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₂) = 0 :=
    cutEdgeCount_eq_zero_iff.mpr fun u hu v hv =>
      hnoedge u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
  have hcut21 : cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₁) = 0 :=
    cutEdgeCount_eq_zero_iff.mpr fun u hu v hv => fun hadj =>
      hnoedge v (Finset.mem_inter.mp hv).2 u (Finset.mem_inter.mp hu).2 hadj.symm
  have hcut_eq : cutEdgeCount G l.leafSet r.leafSet =
      cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) +
      cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) := by
    conv_lhs => rw [hl_eq, hr_eq]
    rw [cutEdgeCount_union_left G _ _ _ hd_l,
      cutEdgeCount_union_right G _ _ _ hd_r,
      cutEdgeCount_union_right G _ _ _ hd_r, hcut12, hcut21]
    omega
  have hS1_eq : (l.leafSet ∩ S₁) ∪ (r.leafSet ∩ S₁) = S₁ := by
    rw [← Finset.union_inter_distrib_right, ← BinTree.leafSet_node, hT_univ, Finset.univ_inter]
  have hS2_eq : (l.leafSet ∩ S₂) ∪ (r.leafSet ∩ S₂) = S₂ := by
    rw [← Finset.union_inter_distrib_right, ← BinTree.leafSet_node, hT_univ, Finset.univ_inter]
  have hcard_tot : (l.leafSet ∪ r.leafSet).card = S₁.card + S₂.card := by
    rw [← BinTree.leafSet_node, hT_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hS1_pos : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
  have hS2_pos : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
  have hsplit_eq : splitCost G S₁ S₂ (.node l r) =
      cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) * S₁.card +
      cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) * S₂.card +
      splitCost G S₁ S₂ l + splitCost G S₁ S₂ r := by
    unfold splitCost
    rw [optCost_restrict_node G S₁ l r, optCost_restrict_node G S₂ l r, hS1_eq, hS2_eq]
    omega
  have hdc_eq : dcCost G (.node l r) =
      cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) * (S₁.card + S₂.card) +
      cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) * (S₁.card + S₂.card) +
      dcCost G l + dcCost G r := by
    rw [dcCost_node, hcut_eq, hcard_tot, Nat.add_mul]
  have hstrict : cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) * S₁.card +
      cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) * S₂.card <
      cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁) * (S₁.card + S₂.card) +
      cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂) * (S₁.card + S₂.card) := by
    set c₁ := cutEdgeCount G (l.leafSet ∩ S₁) (r.leafSet ∩ S₁)
    set c₂ := cutEdgeCount G (l.leafSet ∩ S₂) (r.leafSet ∩ S₂)
    have hpos' : 0 < c₁ + c₂ := by omega
    by_cases hc1 : 0 < c₁
    · have : 0 < c₁ * S₂.card := Nat.mul_pos hc1 hS2_pos
      nlinarith
    · have hc2 : 0 < c₂ := by omega
      have : 0 < c₂ * S₁.card := Nat.mul_pos hc2 hS1_pos
      nlinarith
  omega

/-! ### Subtree Optimality, Theorem `thm:conn`, and Corollary `cor:cut` -/

/-- Lift a subtree `t` with leaves in `S` to a `BinTree {v // v ∈ S}`. -/
@[expose] def liftSubtree {V : Type u} (S : Set V) :
    (t : BinTree V) → (∀ v ∈ t.leafList, v ∈ S) → BinTree {v : V // v ∈ S}
  | .leaf v, h => .leaf ⟨v, h v (by simp)⟩
  | .node l r, h =>
      .node
        (liftSubtree S l (fun v hv => h v (by simp [hv])))
        (liftSubtree S r (fun v hv => h v (by simp [hv])))

/-- Projecting `liftSubtree S t h` back to `V` recovers `t`. -/
theorem map_val_liftSubtree {V : Type u} (S : Set V) (t : BinTree V)
    (h : ∀ v ∈ t.leafList, v ∈ S) : (liftSubtree S t h).map Subtype.val = t := by
  induction t with
  | leaf v => rfl
  | node l r ihl ihr =>
    simp only [liftSubtree, BinTree.map_node]
    rw [ihl, ihr]

/-- `dcCost` of a lifted subtree on `G.induce S` equals its `dcCost` in `G`. -/
theorem dcCost_induce_map_val {V : Type u} (G : SimpleGraph V) (S : Set V)
    (t : BinTree {v : V // v ∈ S}) :
    dcCost (G.induce S) t = dcCost G (t.map Subtype.val) := by
  classical
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [BinTree.map_node, dcCost_node, ihl, ihr, BinTree.leafSet_map]
    have hcut : cutEdgeCount (G.induce S) l.leafSet r.leafSet =
        cutEdgeCount G (l.leafSet.image Subtype.val) (r.leafSet.image Subtype.val) := by
      rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
        rcases hp.1.1 with ⟨a, ha, ha_eq⟩
        rcases hp.1.2 with ⟨b, hb, hb_eq⟩
        refine ⟨(a, b), ?_, Prod.ext ha_eq hb_eq⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha, hb⟩, ?_⟩
        change G.Adj a.1 b.1
        rw [ha_eq, hb_eq]
        exact hp.2
    have hcard : (l.leafSet ∪ r.leafSet).card =
        (l.leafSet.image Subtype.val ∪ r.leafSet.image Subtype.val).card := by
      rw [← Finset.image_union, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcut, hcard]

/-- Membership in the leaf set of `liftSubtree`. -/
theorem mem_leafSet_liftSubtree {V : Type u} {S : Set V} {t : BinTree V}
    (ht : ∀ v ∈ t.leafList, v ∈ S) {x : {v : V // v ∈ S}} :
    x ∈ (liftSubtree S t ht).leafSet ↔ x.1 ∈ t.leafSet := by
  simp only [BinTree.mem_leafSet]
  have hmap := map_val_liftSubtree S t ht
  constructor
  · intro hx
    have : x.1 ∈ ((liftSubtree S t ht).map Subtype.val).leafList := by
      rw [BinTree.leafList_map]; exact List.mem_map_of_mem hx
    rwa [hmap] at this
  · intro hx
    rw [← hmap, BinTree.leafList_map, List.mem_map] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy

/-- Every subtree of an optimal clustering tree of `G` is optimal for its induced subgraph. -/
theorem IsOptimalClusteringTree.subtree {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C : BinTreeContext V} {t : BinTree V} (hopt : IsOptimalClusteringTree G (C.plug t)) :
    IsOptimalClusteringTree (G.induce (t.leafSet : Set V))
      (liftSubtree (t.leafSet : Set V) t (fun _ hv => BinTree.mem_leafSet.mpr hv)) := by
  classical
  let S : Set V := (t.leafSet : Set V)
  let t' : BinTree {v : V // v ∈ S} := liftSubtree S t (fun v hv => BinTree.mem_leafSet.mpr hv)
  have ht'_map : t'.map Subtype.val = t := map_val_liftSubtree S t _
  have hnodup_t : t.leafList.Nodup := nodup_of_plug_nodup C hopt.isClusteringTree.nodup
  have ht'_cl : t'.IsClusteringTree := by
    rw [BinTree.isClusteringTree_iff]
    refine ⟨?_, ?_⟩
    · have : (t'.map Subtype.val).leafList.Nodup := by rw [ht'_map]; exact hnodup_t
      rw [BinTree.leafList_map] at this
      exact List.Nodup.of_map Subtype.val this
    · intro x
      have hx : x.1 ∈ t.leafList := BinTree.mem_leafSet.mp x.2
      rw [← ht'_map, BinTree.leafList_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      subst this
      exact hy
  have hne_S : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := t.leafSet_nonempty
    exact ⟨⟨v, hv⟩⟩
  rw [isOptimalClusteringTree_iff]
  refine ⟨ht'_cl, le_antisymm ?_ (dcValue_le ht'_cl)⟩
  obtain ⟨u, hu⟩ := exists_isOptimalClusteringTree (G.induce S)
  change dcCost (G.induce S) t' ≤ dcValue (G.induce S)
  rw [← hu.dcCost_eq]
  let uV : BinTree V := u.map Subtype.val
  have huV_set : t.leafSet = uV.leafSet := by
    ext v
    simp only [uV, BinTree.leafSet_map, Finset.mem_image, hu.isClusteringTree.leafSet_eq_univ,
      Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ => hwv ▸ hw⟩
  have huV_nodup : uV.leafList.Nodup := by
    rw [BinTree.leafList_map]
    exact hu.isClusteringTree.nodup.map Subtype.val_injective
  have hplug_cl : (C.plug uV).IsClusteringTree :=
    C.isClusteringTree_plug huV_set huV_nodup hopt.isClusteringTree
  have hopt_le : dcCost G (C.plug t) ≤ dcCost G (C.plug uV) := by
    rw [hopt.dcCost_eq]
    exact dcValue_le hplug_cl
  have hplug_add := dcCost_plug_add G C huV_set
  have hcost_t : dcCost (G.induce S) t' = dcCost G t := by
    rw [dcCost_induce_map_val, ht'_map]
  have hcost_u : dcCost (G.induce S) u = dcCost G uV := dcCost_induce_map_val G S u
  omega

/-- Helper: if `G[A ∪ B]` is connected and `A, B` are nonempty disjoint, then some edge connects
`A` and `B`. -/
private lemma cutEdgeCount_pos_of_connected_union {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hconn : (G.induce ((A ∪ B : Finset V) : Set V)).Connected) :
    0 < cutEdgeCount G A B := by
  rw [cutEdgeCount_pos_iff]
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨p⟩ := hconn.preconnected ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩
  suffices ∀ {x y : {v : V // v ∈ (A ∪ B : Finset V)}}
      (q : (G.induce ((A ∪ B : Finset V) : Set V)).Walk x y),
      x.1 ∈ A → y.1 ∈ B → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v from this p ha hb
  intro x y q hx hy
  induction q with
  | nil => exact absurd hy (Finset.disjoint_left.mp hdisj hx)
  | @cons x z y hadj q ih =>
    rcases Finset.mem_union.mp z.2 with hzA | hzB
    · exact ih hzA hy
    · exact ⟨x.1, hx, z.1, hzB, hadj⟩

/-- Helper: for a connected graph `G` and optimal root `node a r`, the right child `r` induces
a connected subgraph. -/
private lemma optimal_right_child_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {a r : BinTree V} (hopt : IsOptimalClusteringTree G (.node a r)) :
    (G.induce (r.leafSet : Set V)).Connected := by
  classical
  by_contra ht_disc
  cases r with
  | leaf v =>
    apply ht_disc
    exact
      { preconnected := fun x y => by
          have hx : x.1 = v := Finset.mem_singleton.mp (by simpa using x.2)
          have hy : y.1 = v := Finset.mem_singleton.mp (by simpa using y.2)
          have : x = y := Subtype.ext (hx.trans hy.symm)
          rw [this]
        nonempty := ⟨⟨v, by simp⟩⟩ }
  | node b c =>
    have hsub_opt := IsOptimalClusteringTree.subtree (C := .right a .hole) (t := .node b c) hopt
    have hcut_bc : cutEdgeCount G b.leafSet c.leafSet = 0 := by
      let S : Set V := ((BinTree.node b c).leafSet : Set V)
      let hb_sub : ∀ v ∈ b.leafList, v ∈ S := fun v hv =>
        BinTree.mem_leafSet.mpr (by simp [hv])
      let hc_sub : ∀ v ∈ c.leafList, v ∈ S := fun v hv =>
        BinTree.mem_leafSet.mpr (by simp [hv])
      have hzero := optimal_root_cut_empty_of_not_connected ht_disc hsub_opt
      rw [cutEdgeCount_eq_zero_iff] at hzero ⊢
      intro u hu v hv hadj
      have hu' : ⟨u, hb_sub u (BinTree.mem_leafSet.mp hu)⟩ ∈
          (liftSubtree S b hb_sub).leafSet := (mem_leafSet_liftSubtree hb_sub).mpr hu
      have hv' : ⟨v, hc_sub v (BinTree.mem_leafSet.mp hv)⟩ ∈
          (liftSubtree S c hc_sub).leafSet := (mem_leafSet_liftSubtree hc_sub).mpr hv
      exact hzero _ hu' _ hv' hadj
    have hnodup_u : (BinTree.node a (.node b c)).leafList.Nodup := hopt.isClusteringTree.nodup
    have hdisj_at : Disjoint a.leafSet (BinTree.node b c).leafSet :=
      BinTree.disjoint_leafSet_of_nodup hnodup_u
    have hu_conn :
        (G.induce ((a.leafSet ∪ (BinTree.node b c).leafSet : Finset V) : Set V)).Connected := by
      have huniv : a.leafSet ∪ (BinTree.node b c).leafSet = Finset.univ := by
        rw [← BinTree.leafSet_node]
        exact hopt.isClusteringTree.leafSet_eq_univ
      refine
        { preconnected := fun x y => by
            obtain ⟨p⟩ := hG.preconnected x.1 y.1
            let liftU : G →g
                G.induce ((a.leafSet ∪ (BinTree.node b c).leafSet : Finset V) : Set V) :=
              { toFun := fun v => ⟨v, by rw [huniv]; exact Finset.mem_univ v⟩
                map_rel' := id }
            exact ⟨(p.map liftU).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
          nonempty := hG.nonempty.map fun v => ⟨v, by rw [huniv]; exact Finset.mem_univ v⟩ }
    have hcut_pos : 0 < cutEdgeCount G a.leafSet (BinTree.node b c).leafSet :=
      cutEdgeCount_pos_of_connected_union a.leafSet_nonempty (BinTree.node b c).leafSet_nonempty
        hdisj_at hu_conn
    have hnodup_bc : (BinTree.node b c).leafList.Nodup := by
      rw [BinTree.leafList_node, List.nodup_append] at hnodup_u
      exact hnodup_u.2.1
    have hdisj_bc : Disjoint b.leafSet c.leafSet := BinTree.disjoint_leafSet_of_nodup hnodup_bc
    rw [BinTree.leafSet_node, cutEdgeCount_union_right G a.leafSet b.leafSet c.leafSet hdisj_bc]
      at hcut_pos
    by_cases hab : 0 < cutEdgeCount G a.leafSet b.leafSet
    · have hrot := rotation_lemma_local_nat G a b c hnodup_u
      have hcl' : (BinTree.node (.node a b) c).IsClusteringTree :=
        BinTreeContext.hole.isClusteringTree_plug (leafSet_rotate_left a b c)
          (nodup_rotate_left hnodup_u) hopt.isClusteringTree
      have hle' : dcCost G (.node a (.node b c)) ≤ dcCost G (.node (.node a b) c) := by
        rw [hopt.dcCost_eq]; exact dcValue_le hcl'
      have hc_pos : 0 < c.leafSet.card := Finset.card_pos.mpr c.leafSet_nonempty
      have hprod : 0 < c.leafSet.card * cutEdgeCount G a.leafSet b.leafSet :=
        Nat.mul_pos hc_pos hab
      rw [hcut_bc, mul_zero, add_zero] at hrot
      omega
    · have hac : 0 < cutEdgeCount G a.leafSet c.leafSet := by omega
      have hnodup_acb : (BinTree.node a (.node c b)).leafList.Nodup := by
        rw [BinTree.leafList_node, List.nodup_append] at hnodup_u ⊢
        refine ⟨hnodup_u.1, nodup_swap hnodup_u.2.1, fun x hx y hy => ?_⟩
        rw [BinTree.leafList_node, List.mem_append] at hy
        exact hnodup_u.2.2 x hx y (by rw [BinTree.leafList_node, List.mem_append]; exact hy.symm)
      have hset_cb : (BinTree.node a (.node b c)).leafSet =
          (BinTree.node a (.node c b)).leafSet := by
        simp [BinTree.leafSet_node, Finset.union_comm b.leafSet c.leafSet]
      have hswap_cb : dcCost G (.node a (.node c b)) = dcCost G (.node a (.node b c)) := by
        simp only [dcCost_node, BinTree.leafSet_node, Finset.union_comm b.leafSet c.leafSet,
          dcCost_swap G b c]
      have hrot := rotation_lemma_local_nat G a c b hnodup_acb
      have hcl' : (BinTree.node (.node a c) b).IsClusteringTree :=
        BinTreeContext.hole.isClusteringTree_plug
          (hset_cb.trans (leafSet_rotate_left a c b))
          (nodup_rotate_left hnodup_acb) hopt.isClusteringTree
      have hle' : dcCost G (.node a (.node b c)) ≤ dcCost G (.node (.node a c) b) := by
        rw [hopt.dcCost_eq]; exact dcValue_le hcl'
      have hb_pos : 0 < b.leafSet.card := Finset.card_pos.mpr b.leafSet_nonempty
      have hprod : 0 < b.leafSet.card * cutEdgeCount G a.leafSet c.leafSet :=
        Nat.mul_pos hb_pos hac
      rw [hswap_cb, cutEdgeCount_comm G c.leafSet b.leafSet, hcut_bc, mul_zero, add_zero] at hrot
      omega

/-- Depth of a binary-tree context (number of steps from the root to the hole). -/
private def contextDepth {V : Type u} : BinTreeContext V → ℕ
  | .hole => 0
  | .left C _ => 1 + contextDepth C
  | .right _ C => 1 + contextDepth C

/-- Helper: lift a `BinTreeContext V` whose plugged tree lies in `S` to
`BinTreeContext {v // v ∈ S}`. -/
private def liftContext {V : Type u} (S : Set V) :
    (C : BinTreeContext V) → (t : BinTree V) → (∀ v ∈ (C.plug t).leafList, v ∈ S) →
      BinTreeContext {v : V // v ∈ S}
  | .hole, _, _ => .hole
  | .left C r, t, h =>
      .left
        (liftContext S C t (fun v hv => h v (by simp [hv])))
        (liftSubtree S r (fun v hv => h v (by simp [hv])))
  | .right l C, t, h =>
      .right
        (liftSubtree S l (fun v hv => h v (by simp [hv])))
        (liftContext S C t (fun v hv => h v (by simp [hv])))

private lemma contextDepth_liftContext {V : Type u} (S : Set V) (C : BinTreeContext V)
    (t : BinTree V) (h : ∀ v ∈ (C.plug t).leafList, v ∈ S) :
    contextDepth (liftContext S C t h) = contextDepth C := by
  induction C with
  | hole => rfl
  | left C r ih => simp [liftContext, contextDepth, ih]
  | right l C ih => simp [liftContext, contextDepth, ih]

private lemma liftContext_plug_eq {V : Type u} (S : Set V) (C : BinTreeContext V) (t : BinTree V)
    (h : ∀ v ∈ (C.plug t).leafList, v ∈ S)
    (ht : ∀ v ∈ t.leafList, v ∈ S) :
    (liftContext S C t h).plug (liftSubtree S t ht) = liftSubtree S (C.plug t) h := by
  induction C with
  | hole => rfl
  | left C r ih =>
    simp only [liftContext, BinTreeContext.plug_left, liftSubtree]
    rw [ih]
  | right l C ih =>
    simp only [liftContext, BinTreeContext.plug_right, liftSubtree]
    rw [ih]

private lemma connected_of_induce_nested {V : Type u} {G : SimpleGraph V} {S : Set V}
    (t : BinTree V) (ht : ∀ v ∈ t.leafList, v ∈ S)
    (hconn :
      ((G.induce S).induce ((liftSubtree S t ht).leafSet : Set {v : V // v ∈ S})).Connected) :
    (G.induce (t.leafSet : Set V)).Connected := by
  classical
  let t' := liftSubtree S t ht
  let φ : ((G.induce S).induce (t'.leafSet : Set {v : V // v ∈ S})) ≃g
      G.induce (t.leafSet : Set V) :=
    { toFun := fun x => ⟨x.1.1, (mem_leafSet_liftSubtree ht).mp x.2⟩
      invFun := fun y =>
        ⟨⟨y.1, ht y.1 (BinTree.mem_leafSet.mp y.2)⟩, (mem_leafSet_liftSubtree ht).mpr y.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact
    { preconnected := fun a b => by
        obtain ⟨p⟩ := hconn.preconnected (φ.symm a) (φ.symm b)
        exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply a) (φ.apply_symm_apply b)⟩
      nonempty := hconn.nonempty.map φ }

/-- **Theorem** (`thm:conn`, `main.tex:307-309`):
if `G` is a connected finite graph and `T` is an optimal clustering tree of `G`, then for every
subtree `t` of `T` (written `C.plug t = T`), the induced subgraph `G[L(t)]` is connected. -/
theorem optimal_subtree_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {T : BinTree V} (hopt : IsOptimalClusteringTree G T)
    (C : BinTreeContext V) (t : BinTree V) (hplug : C.plug t = T) :
    (G.induce (t.leafSet : Set V)).Connected := by
  classical
  suffices ∀ (d : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W}
      (_hH : H.Connected) {T' : BinTree W} (_hopt' : IsOptimalClusteringTree H T')
      (C' : BinTreeContext W) (t' : BinTree W) (_hplug' : C'.plug t' = T')
      (_hd : contextDepth C' = d), (H.induce (t'.leafSet : Set W)).Connected from
    this (contextDepth C) hG hopt C t hplug rfl
  intro d
  induction d with
  | zero =>
    intro W _ H hH T' hopt' C' t' hplug' hd
    cases C' with
    | hole =>
      subst hplug'
      have hset : (t'.leafSet : Set W) = Set.univ := by
        ext v
        simp only [Finset.mem_coe, BinTree.mem_leafSet, Set.mem_univ, iff_true]
        exact hopt'.isClusteringTree.mem_leafList v
      let φ : H ≃g H.induce (t'.leafSet : Set W) :=
        { toFun := fun v => ⟨v, by rw [hset]; trivial⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact
        { preconnected := fun x y => by
            obtain ⟨p⟩ := hH.preconnected x.1 y.1
            exact ⟨(p.map φ.toHom).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
          nonempty := hH.nonempty.map φ }
    | left _ _ => simp [contextDepth] at hd
    | right _ _ => simp [contextDepth] at hd
  | succ d ih =>
    intro W _ H hH T' hopt' C' t' hplug' hd
    cases C' with
    | hole => simp [contextDepth] at hd
    | left C₀ r =>
      subst hplug'
      have hd₀ : contextDepth C₀ = d := by simp [contextDepth] at hd; omega
      have hopt_swap : IsOptimalClusteringTree H (.node r (C₀.plug t')) := by
        rw [isOptimalClusteringTree_iff]
        refine ⟨BinTreeContext.hole.isClusteringTree_plug
          (by simp [BinTree.leafSet_node, Finset.union_comm])
          (nodup_swap hopt'.isClusteringTree.nodup) hopt'.isClusteringTree, ?_⟩
        rw [dcCost_swap]
        exact hopt'.dcCost_eq
      have hl_conn : (H.induce ((C₀.plug t').leafSet : Set W)).Connected :=
        optimal_right_child_connected hH hopt_swap
      have hl_opt := IsOptimalClusteringTree.subtree (C := .left .hole r) (t := C₀.plug t') hopt'
      have ht_sub : ∀ v ∈ t'.leafList, v ∈ ((C₀.plug t').leafSet : Set W) := by
        intro v hv
        have hmem : v ∈ (C₀.plug t').leafList := by
          clear hopt' hopt_swap hl_conn hl_opt ih hd hd₀
          induction C₀ with
          | hole => exact hv
          | left C₁ r₁ ihC => simp [ihC]
          | right l₁ C₁ ihC => simp [ihC]
        exact BinTree.mem_leafSet.mpr hmem
      let S : Set W := ((C₀.plug t').leafSet : Set W)
      let C₁ := liftContext S C₀ t' (fun _ hv => BinTree.mem_leafSet.mpr hv)
      let t₁ := liftSubtree S t' ht_sub
      have hplug₁ : C₁.plug t₁ =
          liftSubtree S (C₀.plug t') (fun _ hv => BinTree.mem_leafSet.mpr hv) :=
        liftContext_plug_eq S C₀ t' _ ht_sub
      exact connected_of_induce_nested t' ht_sub
        (ih hl_conn hl_opt C₁ t₁ hplug₁ (by rw [contextDepth_liftContext, hd₀]))
    | right l C₀ =>
      subst hplug'
      have hd₀ : contextDepth C₀ = d := by simp [contextDepth] at hd; omega
      have hr_conn : (H.induce ((C₀.plug t').leafSet : Set W)).Connected :=
        optimal_right_child_connected hH hopt'
      have hr_opt := IsOptimalClusteringTree.subtree (C := .right l .hole) (t := C₀.plug t') hopt'
      have ht_sub : ∀ v ∈ t'.leafList, v ∈ ((C₀.plug t').leafSet : Set W) := by
        intro v hv
        have hmem : v ∈ (C₀.plug t').leafList := by
          clear hopt' hr_conn hr_opt ih hd hd₀
          induction C₀ with
          | hole => exact hv
          | left C₁ r₁ ihC => simp [ihC]
          | right l₁ C₁ ihC => simp [ihC]
        exact BinTree.mem_leafSet.mpr hmem
      let S : Set W := ((C₀.plug t').leafSet : Set W)
      let C₁ := liftContext S C₀ t' (fun _ hv => BinTree.mem_leafSet.mpr hv)
      let t₁ := liftSubtree S t' ht_sub
      have hplug₁ : C₁.plug t₁ =
          liftSubtree S (C₀.plug t') (fun _ hv => BinTree.mem_leafSet.mpr hv) :=
        liftContext_plug_eq S C₀ t' _ ht_sub
      exact connected_of_induce_nested t' ht_sub
        (ih hr_conn hr_opt C₁ t₁ hplug₁ (by rw [contextDepth_liftContext, hd₀]))

/-- Characterization of minimal cuts induced by a bipartition `(A, B)` of a connected induced
subgraph `G[A ∪ B]`: `E(G[A, B])` is an inclusion-wise minimal cut when `G[A]` and `G[B]` are
both connected. -/
theorem isMinimalCut_inducedCutEdgeSet_of_connected {V : Type u} {G : SimpleGraph V}
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hconnA : (G.induce A).Connected) (hconnB : (G.induce B).Connected) :
    IsMinimalCut (G.induce (A ∪ B)) (inducedCutEdgeSet G A B) := by
  let H := G.induce (A ∪ B)
  let F := inducedCutEdgeSet G A B
  have hF_sub : F ⊆ H.edgeSet := fun _ he => (mem_inducedCutEdgeSet_iff.mp he).1
  have hF_disc : ¬ (H.deleteEdges F).Connected := by
    intro hconn
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨p⟩ := hconn.preconnected ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩
    suffices ∀ {x y : {v : V // v ∈ A ∪ B}} (q : (H.deleteEdges F).Walk x y),
        x.1 ∈ A → y.1 ∈ B → False from this p ha hb
    intro x y q hx hy
    induction q with
    | nil => exact Set.disjoint_left.mp hdisj hx hy
    | @cons x z y hadj q ih =>
      rcases z.2 with hzA | hzB
      · exact ih hzA hy
      · rw [deleteEdges_adj] at hadj
        exact hadj.2 (mem_inducedCutEdgeSet_iff.mpr ⟨hadj.1, x, z, rfl, hx, hzB⟩)
  rw [isMinimalCut_iff]
  refine ⟨⟨hF_sub, hF_disc⟩, ?_⟩
  intro S ⟨_, hS_disc⟩ hSF
  by_contra hnot
  have hex : ∃ e ∈ F, e ∉ S := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨e, heF, heS⟩ := hex
  obtain ⟨he_edge, x, y, rfl, hxA, hyB⟩ := mem_inducedCutEdgeSet_iff.mp heF
  apply hS_disc
  have hreachA : ∀ u v : {w : V // w ∈ A ∪ B}, u.1 ∈ A → v.1 ∈ A →
      (H.deleteEdges S).Reachable u v := by
    intro u v hu hv
    obtain ⟨p⟩ := hconnA.preconnected ⟨u.1, hu⟩ ⟨v.1, hv⟩
    let liftA : (G.induce A) →g (H.deleteEdges S) :=
      { toFun := fun z => ⟨z.1, Or.inl z.2⟩
        map_rel' := fun {a b} hab => by
          rw [deleteEdges_adj]
          refine ⟨hab, fun hmem => ?_⟩
          rcases mem_inducedCutEdgeSet_iff.mp (hSF hmem) with ⟨_, p₁, p₂, heq, _, hp₂⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Set.disjoint_left.mp hdisj b.2 (congrArg Subtype.val h2 ▸ hp₂)
          · exact Set.disjoint_left.mp hdisj a.2 (congrArg Subtype.val h1 ▸ hp₂) }
    exact ⟨p.map liftA⟩
  have hreachB : ∀ u v : {w : V // w ∈ A ∪ B}, u.1 ∈ B → v.1 ∈ B →
      (H.deleteEdges S).Reachable u v := by
    intro u v hu hv
    obtain ⟨p⟩ := hconnB.preconnected ⟨u.1, hu⟩ ⟨v.1, hv⟩
    let liftB : (G.induce B) →g (H.deleteEdges S) :=
      { toFun := fun z => ⟨z.1, Or.inr z.2⟩
        map_rel' := fun {a b} hab => by
          rw [deleteEdges_adj]
          refine ⟨hab, fun hmem => ?_⟩
          rcases mem_inducedCutEdgeSet_iff.mp (hSF hmem) with ⟨_, p₁, p₂, heq, hp₁, _⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Set.disjoint_left.mp hdisj hp₁ (congrArg Subtype.val h1 ▸ a.2)
          · exact Set.disjoint_left.mp hdisj hp₁ (congrArg Subtype.val h2 ▸ b.2) }
    exact ⟨p.map liftB⟩
  have hxy : (H.deleteEdges S).Adj x y := by
    rw [deleteEdges_adj]
    exact ⟨he_edge, heS⟩
  refine
    { preconnected := fun u v => ?_
      nonempty := ⟨x⟩ }
  rcases u.2 with huA | huB <;> rcases v.2 with hvA | hvB
  · exact hreachA u v huA hvA
  · exact (hreachA u x huA hxA).trans (hxy.reachable.trans (hreachB y v hyB hvB))
  · exact (hreachB u y huB hyB).trans (hxy.symm.reachable.trans (hreachA x v hxA hvA))
  · exact hreachB u v huB hvB

/-- **Corollary** (`cor:cut`, `main.tex:322-324`):
every optimal clustering tree `T` of a finite graph `G` (not necessarily connected) is a viable
clustering tree: for every internal node `t` with children `u, v`, the cut `E(G[u, v])` is an
inclusion-wise minimal cut in `G[t]`. -/
theorem optimal_isViable {V : Type u} [Fintype V] {G : SimpleGraph V} {T : BinTree V}
    (hopt : IsOptimalClusteringTree G T) : IsViableClusteringTree G T := by
  classical
  rw [isViableClusteringTree_iff]
  refine ⟨hopt.isClusteringTree, fun C u v hplug => ?_⟩
  let S : Set V := (u.leafSet : Set V) ∪ (v.leafSet : Set V)
  have hS_eq : S = ((BinTree.node u v).leafSet : Set V) := by
    simp [S, BinTree.leafSet_node]
  have hnodup_uv : (BinTree.node u v).leafList.Nodup :=
    nodup_of_plug_nodup C (hplug ▸ hopt.isClusteringTree.nodup)
  have hdisj : Disjoint (u.leafSet : Set V) (v.leafSet : Set V) :=
    Finset.disjoint_coe.mpr (BinTree.disjoint_leafSet_of_nodup hnodup_uv)
  have hsub_opt := IsOptimalClusteringTree.subtree (C := C) (t := .node u v) (hplug ▸ hopt)
  by_cases hconn : (G.induce S).Connected
  · have hconn' : (G.induce ((BinTree.node u v).leafSet : Set V)).Connected := by
      rwa [← hS_eq]
    have hu_conn' := optimal_subtree_connected hconn' hsub_opt
      (.left .hole (liftSubtree _ v _)) (liftSubtree _ u _) rfl
    have hv_conn' := optimal_subtree_connected hconn' hsub_opt
      (.right (liftSubtree _ u _) .hole) (liftSubtree _ v _) rfl
    have hu_conn : (G.induce (u.leafSet : Set V)).Connected := by
      let u' := liftSubtree ((BinTree.node u v).leafSet : Set V) u
        (fun w hw => BinTree.mem_leafSet.mpr (by simp [hw]))
      have hu'_map : u'.map Subtype.val = u := map_val_liftSubtree _ u _
      let φ : ((G.induce ((BinTree.node u v).leafSet : Set V)).induce (u'.leafSet : Set _)) ≃g
          G.induce (u.leafSet : Set V) :=
        { toFun := fun x => ⟨x.1.1, by
            have hx : x.1 ∈ u'.leafList := BinTree.mem_leafSet.mp x.2
            have : x.1.1 ∈ (u'.map Subtype.val).leafList := by
              rw [BinTree.leafList_map]; exact List.mem_map_of_mem hx
            rw [hu'_map] at this
            exact BinTree.mem_leafSet.mpr this⟩
          invFun := fun y =>
            ⟨⟨y.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_left _ y.2⟩, by
              have hy : y.1 ∈ (u'.map Subtype.val).leafList := by
                rw [hu'_map]; exact BinTree.mem_leafSet.mp y.2
              rw [BinTree.leafList_map, List.mem_map] at hy
              rcases hy with ⟨z, hz, hzy⟩
              have : z = ⟨y.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_left _ y.2⟩ :=
                Subtype.ext hzy
              exact BinTree.mem_leafSet.mpr (this ▸ hz)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      exact
        { preconnected := fun a b => by
            obtain ⟨p⟩ := hu_conn'.preconnected (φ.symm a) (φ.symm b)
            exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply a) (φ.apply_symm_apply b)⟩
          nonempty := hu_conn'.nonempty.map φ }
    have hv_conn : (G.induce (v.leafSet : Set V)).Connected := by
      let v' := liftSubtree ((BinTree.node u v).leafSet : Set V) v
        (fun w hw => BinTree.mem_leafSet.mpr (by simp [hw]))
      have hv'_map : v'.map Subtype.val = v := map_val_liftSubtree _ v _
      let φ : ((G.induce ((BinTree.node u v).leafSet : Set V)).induce (v'.leafSet : Set _)) ≃g
          G.induce (v.leafSet : Set V) :=
        { toFun := fun x => ⟨x.1.1, by
            have hx : x.1 ∈ v'.leafList := BinTree.mem_leafSet.mp x.2
            have : x.1.1 ∈ (v'.map Subtype.val).leafList := by
              rw [BinTree.leafList_map]; exact List.mem_map_of_mem hx
            rw [hv'_map] at this
            exact BinTree.mem_leafSet.mpr this⟩
          invFun := fun y =>
            ⟨⟨y.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_right _ y.2⟩, by
              have hy : y.1 ∈ (v'.map Subtype.val).leafList := by
                rw [hv'_map]; exact BinTree.mem_leafSet.mp y.2
              rw [BinTree.leafList_map, List.mem_map] at hy
              rcases hy with ⟨z, hz, hzy⟩
              have : z = ⟨y.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_right _ y.2⟩ :=
                Subtype.ext hzy
              exact BinTree.mem_leafSet.mpr (this ▸ hz)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      exact
        { preconnected := fun a b => by
            obtain ⟨p⟩ := hv_conn'.preconnected (φ.symm a) (φ.symm b)
            exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply a) (φ.apply_symm_apply b)⟩
          nonempty := hv_conn'.nonempty.map φ }
    exact isMinimalCut_inducedCutEdgeSet_of_connected
      (Finset.coe_nonempty.mpr u.leafSet_nonempty)
      (Finset.coe_nonempty.mpr v.leafSet_nonempty) hdisj hu_conn hv_conn
  · have hconn' : ¬ (G.induce ((BinTree.node u v).leafSet : Set V)).Connected := by
      rwa [← hS_eq]
    have hzero := optimal_root_cut_empty_of_not_connected hconn' hsub_opt
    have hF_empty : inducedCutEdgeSet G (u.leafSet : Set V) (v.leafSet : Set V) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨he_edge, x, y, rfl, hx, hy⟩ := mem_inducedCutEdgeSet_iff.mp he
      let hu_sub : ∀ w ∈ u.leafList, w ∈ ((BinTree.node u v).leafSet : Set V) := fun _ hw =>
        BinTree.mem_leafSet.mpr (by simp [hw])
      let hv_sub : ∀ w ∈ v.leafList, w ∈ ((BinTree.node u v).leafSet : Set V) := fun _ hw =>
        BinTree.mem_leafSet.mpr (by simp [hw])
      have hu' : ⟨x.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_left _ hx⟩ ∈
          (liftSubtree ((BinTree.node u v).leafSet : Set V) u hu_sub).leafSet :=
        (mem_leafSet_liftSubtree hu_sub).mpr hx
      have hv' : ⟨y.1, by rw [BinTree.leafSet_node]; exact Finset.mem_union_right _ hy⟩ ∈
          (liftSubtree ((BinTree.node u v).leafSet : Set V) v hv_sub).leafSet :=
        (mem_leafSet_liftSubtree hv_sub).mpr hy
      exact cutEdgeCount_eq_zero_iff.mp hzero _ hu' _ hv' he_edge
    rw [hF_empty, isMinimalCut_iff]
    refine ⟨⟨Set.empty_subset _, by simpa [deleteEdges_empty] using hconn⟩, ?_⟩
    intro _ _ _
    exact Set.empty_subset _

end Papers.arxiv_2105_12093
