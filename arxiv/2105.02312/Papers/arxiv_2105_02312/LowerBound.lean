module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02312.Defs
public import Papers.arxiv_2105_02312.Endpaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lower Bound on the Boundary Independence Broadcast Number of a Tree

Proof of the sharp lower bound
`n - b(T) - |W_int(T)| + α(Int(T)) ≤ α_bn(T)` for every finite tree `T` with at least one
branch vertex (`b(T) ≥ 1`), together with the non-subtractive additive formulation and a concrete
witness check on `doubleStar 2 2`.

## Main declarations

- `IsTree.branchNum_add_card_intDegTwoFinset_le_card`:
  `branchNum T + (intDegTwoFinset T).card ≤ Fintype.card V` when `T` is a finite tree with
  `1 ≤ branchNum T`.
- `IsTree.lowerBound_bnIndepBroadcastNum`:
  `Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum ≤
    bnIndepBroadcastNum T`.
- `IsTree.card_add_indepNum_interiorGraph_le`: additive form without natural-number subtraction.
- `exists_doubleStar_two_two_lowerBound`: nontrivial witness showing `doubleStar 2 2` is a tree
  with `branchNum (doubleStar 2 2) = 2 ≥ 1`, evaluating the bound to `4 ≤ bnIndepBroadcastNum`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 2 (``) and Section 5
(``).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Cardinality Bound and Endpath Helpers -/

section Helpers

variable {V : Type*}

/-- In any finite tree with at least one branch vertex, the number of branch vertices plus the
number of interior degree-`2` vertices is at most the total number of vertices. -/
theorem IsTree.branchNum_add_card_intDegTwoFinset_le_card [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) :
    branchNum T + (intDegTwoFinset T).card ≤ Fintype.card V := by
  have hb₀ : T.branchVertexSet.Nonempty :=
    (IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mpr hb
  have hsum := IsTree.sum_card_branchSubtreeFinset_sub_one_add hT hb₀
  omega

private lemma eq_of_mem_degTwoSet_of_ne_adj {T : SimpleGraph V} {w prev u v : V}
    (hw : w ∈ degTwoSet T) (hprev : T.Adj w prev) (hu : T.Adj w u) (hv : T.Adj w v)
    (hup : u ≠ prev) (hvp : v ≠ prev) : u = v := by
  by_contra huv
  exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hw
    (T.mem_branchVertexSet_iff.mpr ⟨prev, u, v, hprev, hu, hv, hup.symm, hvp.symm, huv⟩)

private lemma degTwo_walk_prefix_aux {T : SimpleGraph V} {prev w y₁ y₂ : V}
    (hadj : T.Adj prev w) {p₁ : T.Walk w y₁} {p₂ : T.Walk w y₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hprev₁ : prev ∉ p₁.support) (hprev₂ : prev ∉ p₂.support)
    (hdeg₁ : ∀ z ∈ p₁.support, z ≠ y₁ → z ∈ degTwoSet T)
    (hdeg₂ : ∀ z ∈ p₂.support, z ≠ y₂ → z ∈ degTwoSet T) :
    y₁ ∈ p₂.support ∨ y₂ ∈ p₁.support := by
  induction p₁ generalizing prev with
  | nil => exact Or.inl p₂.start_mem_support
  | @cons w u y₁ hw₁ q₁ ih =>
    by_cases hwy₂ : w = y₂
    · exact Or.inr (hwy₂ ▸ (Walk.cons hw₁ q₁).start_mem_support)
    have hwy₁ : w ≠ y₁ := fun h ↦
      ((Walk.cons_isPath_iff hw₁ q₁).mp hp₁).2 (h ▸ q₁.end_mem_support)
    have hwdeg : w ∈ degTwoSet T := hdeg₁ w (Walk.start_mem_support _) hwy₁
    cases p₂ with
    | nil => exact absurd rfl hwy₂
    | @cons _ v _ hw₂ q₂ =>
      have huv : u = v := eq_of_mem_degTwoSet_of_ne_adj hwdeg hadj.symm hw₁ hw₂
        (fun h ↦ hprev₁ (h ▸ by simp)) (fun h ↦ hprev₂ (h ▸ by simp))
      subst huv
      exact (ih hw₁ hp₁.of_cons hp₂.of_cons ((Walk.cons_isPath_iff hw₁ q₁).mp hp₁).2
        ((Walk.cons_isPath_iff hw₂ q₂).mp hp₂).2
        (fun z hz ↦ hdeg₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hdeg₂ z (List.mem_cons_of_mem _ hz))).imp
        (fun h ↦ List.mem_cons_of_mem _ h) (fun h ↦ List.mem_cons_of_mem _ h)

private lemma eq_leaf_of_mem_endpaths_ne {T : SimpleGraph V} (hT : T.IsTree)
    {b l₁ l₂ x : V} (hl₁ : l₁ ∈ branchLeaves T b) (hl₂ : l₂ ∈ branchLeaves T b)
    {p₁ : T.Walk b l₁} {p₂ : T.Walk b l₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hx₁ : x ∈ p₁.support) (hx₂ : x ∈ p₂.support) (hxb : x ≠ b) : l₁ = l₂ := by
  classical
  have he₁ := IsTree.isEndpath_of_mem_branchLeaves hT hl₁ hp₁
  have he₂ := IsTree.isEndpath_of_mem_branchLeaves hT hl₂ hp₂
  by_contra hne
  have hxl₁ : x ≠ l₁ := fun h ↦ by
    subst h
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (he₂.2.2 x hx₂ hxb hne) (T.mem_leafSet_iff.mpr he₁.2.1)
  have hxl₂ : x ≠ l₂ := fun h ↦ by
    subst h
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (he₁.2.2 x hx₁ hxb (Ne.symm hne)) (T.mem_leafSet_iff.mpr he₂.2.1)
  let q₁ := p₁.takeUntil x hx₁
  let r₁ := p₁.dropUntil x hx₁
  let q₂ := p₂.takeUntil x hx₂
  let r₂ := p₂.dropUntil x hx₂
  have hq : q₁ = q₂ :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path b x).elim
      ⟨q₁, hp₁.takeUntil hx₁⟩ ⟨q₂, hp₂.takeUntil hx₂⟩)
  have hnq₁ : ¬ q₁.reverse.Nil := Walk.not_nil_of_ne hxb
  let prev := q₁.reverse.snd
  have hadj : T.Adj prev x := (q₁.reverse.adj_snd hnq₁).symm
  have hprev_q₁ : prev ∈ q₁.support := by
    have hm := q₁.reverse.snd_mem_tail_support hnq₁
    exact List.mem_reverse.mp (Walk.support_reverse q₁ ▸ List.mem_of_mem_tail hm)
  have hne_px : prev ≠ x := T.ne_of_adj hadj
  have hnot_tail : ∀ {l : V} {p : T.Walk b l} (hp : p.IsPath) (hx : x ∈ p.support),
      prev ∈ (p.takeUntil x hx).support → prev ∉ (p.dropUntil x hx).support := by
    intro l p hp hx hpq hpr
    have hnd := hp.support_nodup
    rw [← p.take_spec hx, Walk.support_append, List.nodup_append] at hnd
    have htail : prev ∈ (p.dropUntil x hx).support.tail :=
      (List.mem_cons.mp (Walk.cons_tail_support (p.dropUntil x hx) ▸ hpr)).resolve_left hne_px
    exact hnd.2.2 prev hpq prev htail rfl
  have hprev₁ : prev ∉ r₁.support := hnot_tail hp₁ hx₁ hprev_q₁
  have hprev₂ : prev ∉ r₂.support :=
    hnot_tail hp₂ hx₂ (show prev ∈ q₂.support from hq ▸ hprev_q₁)
  have hdeg_drop : ∀ {l : V} {p : T.Walk b l} (hp : p.IsPath) (hx : x ∈ p.support)
      (hend : IsEndpath T p),
      ∀ z ∈ (p.dropUntil x hx).support, z ≠ l → z ∈ degTwoSet T := by
    intro l p hp hx hend z hz hzl
    refine hend.2.2 z (p.support_dropUntil_subset_support hx hz) ?_ hzl
    intro hzb; subst hzb
    have hnd := hp.support_nodup
    rw [← p.take_spec hx, Walk.support_append, List.nodup_append] at hnd
    have htail : z ∈ (p.dropUntil x hx).support.tail :=
      (List.mem_cons.mp (Walk.cons_tail_support (p.dropUntil x hx) ▸ hz)).resolve_left hxb.symm
    exact hnd.2.2 z (p.takeUntil x hx).start_mem_support z htail rfl
  rcases degTwo_walk_prefix_aux hadj (hp₁.dropUntil hx₁) (hp₂.dropUntil hx₂)
      hprev₁ hprev₂ (hdeg_drop hp₁ hx₁ he₁) (hdeg_drop hp₂ hx₂ he₂) with hu | hv
  · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (hdeg_drop hp₂ hx₂ he₂ l₁ hu hne) (T.mem_leafSet_iff.mpr he₁.2.1)
  · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (hdeg_drop hp₁ hx₁ he₁ l₂ hv (Ne.symm hne)) (T.mem_leafSet_iff.mpr he₂.2.1)

private noncomputable def leafBranch {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (l : V) : V := by
  classical
  exact if hl : l ∈ T.leafSet then
    (IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hl).choose
  else l

private lemma leafBranch_mem_branchVertexSet {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {l : V} (hl : l ∈ T.leafSet) :
    leafBranch hT hb₀ l ∈ T.branchVertexSet := by
  classical
  simp only [leafBranch, hl, ↓reduceDIte]
  exact (IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hl).choose_spec.1

private lemma leafBranch_mem_branchLeaves {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {l : V} (hl : l ∈ T.leafSet) :
    l ∈ branchLeaves T (leafBranch hT hb₀ l) := by
  classical
  simp only [leafBranch, hl, ↓reduceDIte]
  exact (IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hl).choose_spec.2

private lemma leafBranch_eq_of_mem_branchLeaves {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {b l : V} (hb : b ∈ T.branchVertexSet)
    (hl : l ∈ branchLeaves T b) : leafBranch hT hb₀ l = b := by
  have hl_leaf : l ∈ T.leafSet := (mem_branchLeaves_iff.mp hl).1
  exact unique_branchVertex_of_mem_branchLeaves
    (leafBranch_mem_branchVertexSet hT hb₀ hl_leaf) hb
    (leafBranch_mem_branchLeaves hT hb₀ hl_leaf) hl

private noncomputable def lowerBroadcast {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) (v : V) : ℕ := by
  classical
  exact if hv : v ∈ T.leafSet then
    let b := leafBranch hT hb₀ v
    if b ∈ X_V ∧ b ∈ branchEqSet T 1 then T.dist b v + 1 else T.dist b v
  else if v ∈ X_V ∧ v ∉ branchEqSet T 1 then 1 else 0

private lemma lowerBroadcast_of_mem_leafSet {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {l : V} (hl : l ∈ T.leafSet) :
    lowerBroadcast hT hb₀ X_V l = by
      classical
      exact if leafBranch hT hb₀ l ∈ X_V ∧ leafBranch hT hb₀ l ∈ branchEqSet T 1 then
        T.dist (leafBranch hT hb₀ l) l + 1
      else T.dist (leafBranch hT hb₀ l) l := by
  classical
  simp only [lowerBroadcast, hl, ↓reduceDIte]

private lemma lowerBroadcast_of_mem_branchLeaves {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {b l : V} (hb : b ∈ T.branchVertexSet)
    (hl : l ∈ branchLeaves T b) :
    lowerBroadcast hT hb₀ X_V l = by
      classical
      exact if b ∈ X_V ∧ b ∈ branchEqSet T 1 then T.dist b l + 1 else T.dist b l := by
  classical
  have hl_leaf : l ∈ T.leafSet := (mem_branchLeaves_iff.mp hl).1
  rw [lowerBroadcast_of_mem_leafSet hT hb₀ X_V hl_leaf,
    leafBranch_eq_of_mem_branchLeaves hT hb₀ hb hl]

private lemma lowerBroadcast_of_notMem_leafSet {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {v : V} (hv : v ∉ T.leafSet) :
    lowerBroadcast hT hb₀ X_V v = by
      classical
      exact if v ∈ X_V ∧ v ∉ branchEqSet T 1 then 1 else 0 := by
  classical
  simp only [lowerBroadcast, hv, ↓reduceDIte]

private lemma lowerBroadcast_of_mem_leafSet_pos {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {l : V} (hl : l ∈ T.leafSet)
    (hb : leafBranch hT hb₀ l ∈ X_V ∧ leafBranch hT hb₀ l ∈ branchEqSet T 1) :
    lowerBroadcast hT hb₀ X_V l = T.dist (leafBranch hT hb₀ l) l + 1 := by
  classical
  rw [lowerBroadcast_of_mem_leafSet hT hb₀ X_V hl]
  split_ifs; rfl

private lemma lowerBroadcast_of_mem_leafSet_neg {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {l : V} (hl : l ∈ T.leafSet)
    (hb : ¬ (leafBranch hT hb₀ l ∈ X_V ∧ leafBranch hT hb₀ l ∈ branchEqSet T 1)) :
    lowerBroadcast hT hb₀ X_V l = T.dist (leafBranch hT hb₀ l) l := by
  classical
  rw [lowerBroadcast_of_mem_leafSet hT hb₀ X_V hl]
  split_ifs; rfl

private lemma lowerBroadcast_of_notMem_leafSet_pos {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {v : V} (hv : v ∉ T.leafSet)
    (hvin : v ∈ X_V ∧ v ∉ branchEqSet T 1) :
    lowerBroadcast hT hb₀ X_V v = 1 := by
  classical
  rw [lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv]
  split_ifs; rfl

private lemma mem_posSet_lowerBroadcast_of_notMem_leafSet {T : SimpleGraph V}
    (hT : T.IsTree) (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) {v : V}
    (hv : v ∉ T.leafSet) (hv_pos : v ∈ posSet (lowerBroadcast hT hb₀ X_V)) :
    v ∈ X_V ∧ v ∉ branchEqSet T 1 := by
  classical
  rw [mem_posSet_iff, lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv] at hv_pos
  split_ifs at hv_pos with h
  · exact h
  · omega

private lemma isBroadcast_lowerBroadcast {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) (X_V : Finset V) :
    IsBroadcast T (lowerBroadcast hT hb₀ X_V) := by
  classical
  rw [isBroadcast_iff]
  intro v
  by_cases hv : v ∈ T.leafSet
  · rw [lowerBroadcast_of_mem_leafSet hT hb₀ X_V hv]
    set b := leafBranch hT hb₀ v
    split_ifs with hb
    · simpa only [Nat.cast_add, Nat.cast_one] using
        IsTree.dist_add_one_le_eccent_of_mem_branchEqSet_one hT hb.2
          (leafBranch_mem_branchLeaves hT hb₀ hv)
    · have hreach := hT.connected v b
      rw [T.dist_comm, hreach.coe_dist_eq_edist]
      exact edist_le_compEccent_of_reachable hreach
  · rw [lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv]
    split_ifs
    · obtain ⟨b₀, hb₀'⟩ := hb₀
      obtain ⟨u₁, u₂, _, _, _, _, h12, _⟩ := T.mem_branchVertexSet_iff.mp hb₀'
      have : Nontrivial V := ⟨⟨u₁, u₂, h12⟩⟩
      simpa using one_le_compEccent_of_connected hT.connected v
    · exact bot_le

private lemma broadcastWeight_lowerBroadcast [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {X_V : Finset V} (hX_sub : (X_V : Set V) ⊆ interiorVerts T) :
    broadcastWeight (lowerBroadcast hT hb₀ X_V) =
      (∑ b ∈ branchGeFinset T 1, ((branchSubtreeFinset T b).card - 1)) + X_V.card := by
  classical
  let f := lowerBroadcast hT hb₀ X_V
  have hcompl : ∑ v ∈ T.leafFinsetᶜ, f v = (X_V.filter fun v ↦ v ∉ branchEqSet T 1).card := by
    have hsub : (X_V.filter fun v ↦ v ∉ branchEqSet T 1) ⊆ T.leafFinsetᶜ := by
      intro v hv
      rw [Finset.mem_compl, T.mem_leafFinset]
      have hv_int : v ∈ interiorVerts T := hX_sub (Finset.mem_filter.mp hv).1
      exact Set.disjoint_right.mp (disjoint_leafSet_interiorVerts T) hv_int
    calc
      ∑ v ∈ T.leafFinsetᶜ, f v
          = ∑ v ∈ T.leafFinsetᶜ, if v ∈ X_V ∧ v ∉ branchEqSet T 1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hnl : v ∉ T.leafSet := by simpa [T.mem_leafFinset] using hv
              exact lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hnl
      _ = (T.leafFinsetᶜ.filter fun v ↦ v ∈ X_V ∧ v ∉ branchEqSet T 1).card := by
            rw [Finset.sum_boole, Nat.cast_id]
      _ = (X_V.filter fun v ↦ v ∉ branchEqSet T 1).card := by
            congr 1; ext v
            simp only [Finset.mem_filter, Finset.mem_compl, T.mem_leafFinset]
            refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨?_, h.1, h.2⟩⟩
            have hv_comp := hsub (Finset.mem_filter.mpr h)
            simpa [Finset.mem_compl, T.mem_leafFinset] using hv_comp
  have hpart : T.leafFinset = (branchGeFinset T 1).biUnion (branchLeavesFinset T) := by
    ext l
    simp only [T.mem_leafFinset, Finset.mem_biUnion, mem_branchGeFinset, mem_branchGeSet_iff,
      mem_branchLeavesFinset]
    refine ⟨fun hl ↦ ?_, fun ⟨_, _, hl⟩ ↦ (mem_branchLeaves_iff.mp hl).1⟩
    refine ⟨leafBranch hT hb₀ l, ⟨leafBranch_mem_branchVertexSet hT hb₀ hl, ?_⟩,
      leafBranch_mem_branchLeaves hT hb₀ hl⟩
    exact Nat.succ_le_of_lt
      ((Set.ncard_pos (Set.toFinite _)).mpr ⟨l, leafBranch_mem_branchLeaves hT hb₀ hl⟩)
  have hdisj : Set.PairwiseDisjoint (branchGeFinset T 1 : Set V) (branchLeavesFinset T) := by
    intro b₁ hb₁ b₂ hb₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_coe, mem_branchGeFinset, mem_branchGeSet_iff] at hb₁ hb₂
    rw [mem_branchLeavesFinset] at hl₁ hl₂
    exact hne (unique_branchVertex_of_mem_branchLeaves hb₁.1 hb₂.1 hl₁ hl₂)
  have hleaf_sum : ∑ l ∈ T.leafFinset, f l =
      (∑ b ∈ branchGeFinset T 1, ((branchSubtreeFinset T b).card - 1)) +
        (X_V.filter fun b ↦ b ∈ branchEqSet T 1).card := by
    rw [hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ b ∈ branchGeFinset T 1,
        ∑ l ∈ branchLeavesFinset T b, f l =
          ((branchSubtreeFinset T b).card - 1) +
            if b ∈ X_V ∧ b ∈ branchEqSet T 1 then 1 else 0 := by
      intro b hb
      have hb_br : b ∈ T.branchVertexSet := (mem_branchGeSet_iff.mp (mem_branchGeFinset.mp hb)).1
      have hcard_sub := IsTree.card_branchSubtreeFinset_eq_one_add_sum_dist hT hb_br
      have hsum_eq : ∑ l ∈ branchLeavesFinset T b, T.dist b l =
          (branchSubtreeFinset T b).card - 1 := by omega
      have hcongr : ∑ l ∈ branchLeavesFinset T b, f l =
          ∑ l ∈ branchLeavesFinset T b,
            if b ∈ X_V ∧ b ∈ branchEqSet T 1 then T.dist b l + 1 else T.dist b l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        exact lowerBroadcast_of_mem_branchLeaves hT hb₀ X_V hb_br (mem_branchLeavesFinset.mp hl)
      rw [hcongr]
      split_ifs with hb1
      · have hcard1 : (branchLeavesFinset T b).card = 1 := by
          rw [card_branchLeavesFinset_eq_ncard]
          exact (mem_branchEqSet_iff.mp hb1.2).2
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard1, mul_one, hsum_eq]
      · rw [hsum_eq, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext b
    simp only [Finset.mem_filter, mem_branchGeFinset, mem_branchGeSet_iff]
    refine ⟨fun ⟨_, hX, h1⟩ ↦ ⟨hX, h1⟩, fun ⟨hX, h1⟩ ↦ ?_⟩
    have h1' := mem_branchEqSet_iff.mp h1
    exact ⟨⟨h1'.1, by omega⟩, hX, h1⟩
  rw [broadcastWeight_def, ← Finset.sum_add_sum_compl T.leafFinset f, hleaf_sum, hcompl,
    add_assoc, Finset.card_filter_add_card_filter_not]

private lemma lowerBroadcast_typeI_case [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {X_V : Finset V} (hX_sub : (X_V : Set V) ⊆ interiorVerts T)
    {u v x b_u : V} (hb_u : b_u ∈ T.branchVertexSet) (hu_bl : u ∈ branchLeaves T b_u)
    (hbu_not : ¬ (b_u ∈ X_V ∧ b_u ∈ branchEqSet T 1)) (huv : u ≠ v)
    (hv_pos : v ∈ posSet (lowerBroadcast hT hb₀ X_V))
    (hux : T.dist u x ≤ T.dist b_u u)
    (hvx : T.dist v x ≤ lowerBroadcast hT hb₀ X_V v) :
    T.dist u x = T.dist b_u u ∧ T.dist v x = lowerBroadcast hT hb₀ X_V v := by
  have hx_sub : x ∈ branchSubtreeVerts T b_u :=
    IsTree.mem_branchSubtreeVerts_of_dist_le hT hu_bl hux
  by_cases hv_leaf : v ∈ T.leafSet
  · let b_v := leafBranch hT hb₀ v
    have hb_v : b_v ∈ T.branchVertexSet := leafBranch_mem_branchVertexSet hT hb₀ hv_leaf
    have hv_bl : v ∈ branchLeaves T b_v := leafBranch_mem_branchLeaves hT hb₀ hv_leaf
    by_cases hbv_in : b_v ∈ X_V ∧ b_v ∈ branchEqSet T 1
    · have hfv : lowerBroadcast hT hb₀ X_V v = T.dist b_v v + 1 :=
        lowerBroadcast_of_mem_leafSet_pos hT hb₀ X_V hv_leaf hbv_in
      rw [hfv] at hvx ⊢
      have hne_b : b_u ≠ b_v := fun heq ↦ hbu_not (heq ▸ hbv_in)
      obtain ⟨p_v, hp_v⟩ := hT.connected.exists_isPath b_v v
      rcases IsTree.mem_support_or_adj_of_dist_le_endpath_add_one hT hv_bl hp_v hvx with
        ⟨_, hvx_le⟩ | ⟨hadj_bvx, hvx_eq⟩
      · have hx_sub_v : x ∈ branchSubtreeVerts T b_v :=
          IsTree.mem_branchSubtreeVerts_of_dist_le hT hv_bl hvx_le
        exact False.elim (Set.disjoint_left.mp
          (IsTree.disjoint_branchSubtreeVerts hT hb_u hb_v hne_b) hx_sub hx_sub_v)
      · refine ⟨?_, hvx_eq⟩
        by_cases hxb : x = b_u
        · subst hxb; exact T.dist_comm
        · have hbv_sub := IsTree.adj_mem_branchSubtreeVerts_of_ne hT hx_sub hxb hadj_bvx.symm
          exact False.elim (Set.disjoint_left.mp
            (IsTree.disjoint_branchSubtreeVerts hT hb_u hb_v hne_b) hbv_sub
            (mem_branchSubtreeVerts_self T b_v))
    · have hfv : lowerBroadcast hT hb₀ X_V v = T.dist b_v v :=
        lowerBroadcast_of_mem_leafSet_neg hT hb₀ X_V hv_leaf hbv_in
      rw [hfv] at hvx ⊢
      have hx_sub_v : x ∈ branchSubtreeVerts T b_v :=
        IsTree.mem_branchSubtreeVerts_of_dist_le hT hv_bl hvx
      by_cases hbb : b_u = b_v
      · rw [← hbb] at hv_bl hvx ⊢
        obtain ⟨p_u, hp_u⟩ := hT.connected.exists_isPath b_u u
        obtain ⟨p_v, hp_v⟩ := hT.connected.exists_isPath b_u v
        have hx_pu := IsTree.mem_support_of_dist_le_endpath hT hu_bl hp_u hux
        have hx_pv := IsTree.mem_support_of_dist_le_endpath hT hv_bl hp_v hvx
        by_cases hxb : x = b_u
        · subst hxb; exact ⟨T.dist_comm, T.dist_comm⟩
        · exact False.elim (huv (eq_leaf_of_mem_endpaths_ne hT hu_bl hv_bl hp_u hp_v
            hx_pu hx_pv hxb))
      · exact False.elim (Set.disjoint_left.mp
          (IsTree.disjoint_branchSubtreeVerts hT hb_u hb_v hbb) hx_sub hx_sub_v)
  · have hv_in := mem_posSet_lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv_leaf hv_pos
    have hfv : lowerBroadcast hT hb₀ X_V v = 1 :=
      lowerBroadcast_of_notMem_leafSet_pos hT hb₀ X_V hv_leaf hv_in
    rw [hfv] at hvx ⊢
    have hv_int : v ∈ interiorVerts T := hX_sub hv_in.1
    have hvb_ne : v ≠ b_u := by
      intro hvb
      have hbu_int : b_u ∈ interiorVerts T := hvb ▸ hv_int
      rw [interiorVerts_def, Set.mem_union] at hbu_int
      rcases hbu_int with hsm | hint
      · have hle1 : (branchLeaves T b_u).ncard ≤ 1 := (mem_smallLeafBranchSet_iff.mp hsm).2
        have hge1 : 1 ≤ (branchLeaves T b_u).ncard :=
          Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu_bl⟩)
        exact hv_in.2 (hvb ▸ mem_branchEqSet_iff.mpr ⟨hb_u, by omega⟩)
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
          (mem_intDegTwoSet_iff.mp hint).1 hb_u
    have hxv_ne : x ≠ v := by
      rintro rfl
      exact IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hx_sub hvb_ne hv_int
    have hvx_eq : T.dist v x = 1 := by
      have hpos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne hxv_ne.symm
      omega
    have hadj_vx : T.Adj v x := T.dist_eq_one_iff_adj.mp hvx_eq
    by_cases hxb : x = b_u
    · subst hxb; exact ⟨T.dist_comm, hvx_eq⟩
    · have hv_sub := IsTree.adj_mem_branchSubtreeVerts_of_ne hT hx_sub hxb hadj_vx.symm
      exact False.elim (IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT
        hv_sub hvb_ne hv_int)

private lemma lowerBroadcast_typeII_typeII {T : SimpleGraph V} (hT : T.IsTree)
    {X_V : Finset V} (hX_indep : T.IsIndepSet (X_V : Set V))
    {u v x b_u b_v : V} (hu_bl : u ∈ branchLeaves T b_u) (hv_bl : v ∈ branchLeaves T b_v)
    (hbu_in : b_u ∈ X_V ∧ b_u ∈ branchEqSet T 1) (hbv_in : b_v ∈ X_V ∧ b_v ∈ branchEqSet T 1)
    (huv : u ≠ v) (hux : T.dist u x ≤ T.dist b_u u + 1) (hvx : T.dist v x ≤ T.dist b_v v + 1) :
    T.dist u x = T.dist b_u u + 1 ∧ T.dist v x = T.dist b_v v + 1 := by
  have hb_ne : b_u ≠ b_v := by
    rintro rfl
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (mem_branchEqSet_iff.mp hbu_in.2).2
    have huw : u = w := by simpa [hw] using hu_bl
    have hvw : v = w := by simpa [hw] using hv_bl
    exact huv (huw.trans hvw.symm)
  have hnadj : ¬ T.Adj b_u b_v := hX_indep hbu_in.1 hbv_in.1 hb_ne
  obtain ⟨p_u, hp_u⟩ := hT.connected.exists_isPath b_u u
  obtain ⟨p_v, hp_v⟩ := hT.connected.exists_isPath b_v v
  have hb_u_br : b_u ∈ T.branchVertexSet := (mem_branchEqSet_iff.mp hbu_in.2).1
  have hb_v_br : b_v ∈ T.branchVertexSet := (mem_branchEqSet_iff.mp hbv_in.2).1
  have hu_case := IsTree.mem_support_or_adj_of_dist_le_endpath_add_one hT hu_bl hp_u hux
  have hv_case := IsTree.mem_support_or_adj_of_dist_le_endpath_add_one hT hv_bl hp_v hvx
  rcases hu_case with ⟨_, hux_le⟩ | ⟨hadj_bux, hux_eq⟩
  · have hx_sub_u := IsTree.mem_branchSubtreeVerts_of_dist_le hT hu_bl hux_le
    rcases hv_case with ⟨_, hvx_le⟩ | ⟨hadj_bvx, _⟩
    · have hx_sub_v := IsTree.mem_branchSubtreeVerts_of_dist_le hT hv_bl hvx_le
      exact False.elim (Set.disjoint_left.mp
        (IsTree.disjoint_branchSubtreeVerts hT hb_u_br hb_v_br hb_ne) hx_sub_u hx_sub_v)
    · by_cases hxb : x = b_u
      · subst hxb; exact False.elim (hnadj hadj_bvx.symm)
      · have hbv_sub := IsTree.adj_mem_branchSubtreeVerts_of_ne hT hx_sub_u hxb hadj_bvx.symm
        exact False.elim (Set.disjoint_left.mp
          (IsTree.disjoint_branchSubtreeVerts hT hb_u_br hb_v_br hb_ne) hbv_sub
          (mem_branchSubtreeVerts_self T b_v))
  · rcases hv_case with ⟨_, hvx_le⟩ | ⟨_, hvx_eq⟩
    · have hx_sub_v := IsTree.mem_branchSubtreeVerts_of_dist_le hT hv_bl hvx_le
      by_cases hxb : x = b_v
      · subst hxb; exact False.elim (hnadj hadj_bux)
      · have hbu_sub := IsTree.adj_mem_branchSubtreeVerts_of_ne hT hx_sub_v hxb hadj_bux.symm
        exact False.elim (Set.disjoint_left.mp
          (IsTree.disjoint_branchSubtreeVerts hT hb_u_br hb_v_br hb_ne)
          (mem_branchSubtreeVerts_self T b_u) hbu_sub)
    · exact ⟨hux_eq, hvx_eq⟩

private lemma lowerBroadcast_typeII_typeIII {T : SimpleGraph V} (hT : T.IsTree)
    {X_V : Finset V} (hX_sub : (X_V : Set V) ⊆ interiorVerts T)
    (hX_indep : T.IsIndepSet (X_V : Set V)) {u v x b_u : V}
    (hu_bl : u ∈ branchLeaves T b_u) (hbu_in : b_u ∈ X_V ∧ b_u ∈ branchEqSet T 1)
    (hv_in : v ∈ X_V ∧ v ∉ branchEqSet T 1) (hux : T.dist u x ≤ T.dist b_u u + 1)
    (hvx : T.dist v x ≤ 1) : T.dist u x = T.dist b_u u + 1 ∧ T.dist v x = 1 := by
  have hbv_ne : b_u ≠ v := fun heq ↦ hv_in.2 (heq ▸ hbu_in.2)
  have hnadj : ¬ T.Adj b_u v := hX_indep hbu_in.1 hv_in.1 hbv_ne
  have hv_int : v ∈ interiorVerts T := hX_sub hv_in.1
  obtain ⟨p_u, hp_u⟩ := hT.connected.exists_isPath b_u u
  rcases IsTree.mem_support_or_adj_of_dist_le_endpath_add_one hT hu_bl hp_u hux with
    ⟨_, hux_le⟩ | ⟨hadj_bux, hux_eq⟩
  · have hx_sub := IsTree.mem_branchSubtreeVerts_of_dist_le hT hu_bl hux_le
    by_cases hxb : x = b_u
    · subst hxb
      have hvx_pos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne hbv_ne.symm
      have hvx_eq : T.dist v x = 1 := by omega
      exact False.elim (hnadj (T.dist_eq_one_iff_adj.mp hvx_eq).symm)
    · have hxv_ne : x ≠ v := by
        rintro rfl
        exact IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hx_sub hxb hv_int
      have hvx_pos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne hxv_ne.symm
      have hvx_eq : T.dist v x = 1 := by omega
      have hadj_vx := T.dist_eq_one_iff_adj.mp hvx_eq
      have hv_sub := IsTree.adj_mem_branchSubtreeVerts_of_ne hT hx_sub hxb hadj_vx.symm
      exact False.elim (IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT
        hv_sub hbv_ne.symm hv_int)
  · have hxv_ne : x ≠ v := fun h ↦ hnadj (h ▸ hadj_bux)
    have hvx_pos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne hxv_ne.symm
    exact ⟨hux_eq, by omega⟩

private lemma isBnIndep_lowerBroadcast [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {X_V : Finset V} (hX_sub : (X_V : Set V) ⊆ interiorVerts T)
    (hX_indep : T.IsIndepSet (X_V : Set V)) :
    IsBnIndep T (lowerBroadcast hT hb₀ X_V) := by
  classical
  let f := lowerBroadcast hT hb₀ X_V
  refine ⟨isBroadcast_lowerBroadcast hT hb₀ X_V, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
  have hdist_le : ∀ {w : V}, x ∈ fNeighborhood T f w → T.dist w x ≤ f w := by
    intro w hxw
    rw [mem_fNeighborhood_iff, T.edist_comm, ← (hT.connected w x).coe_dist_eq_edist, Nat.cast_le]
      at hxw
    exact hxw
  have hbd_of_eq : ∀ {w : V}, T.dist w x = f w → x ∈ fBoundary T f w := by
    intro w heq
    rw [mem_fBoundary_iff, T.edist_comm, ← (hT.connected w x).coe_dist_eq_edist, heq]
  have hux_le : T.dist u x ≤ f u := hdist_le hxu
  have hvx_le : T.dist v x ≤ f v := hdist_le hxv
  suffices hpair : T.dist u x = f u ∧ T.dist v x = f v from
    ⟨hbd_of_eq hpair.1, hbd_of_eq hpair.2⟩
  by_cases hu_leaf : u ∈ T.leafSet
  · let b_u := leafBranch hT hb₀ u
    have hb_u : b_u ∈ T.branchVertexSet := leafBranch_mem_branchVertexSet hT hb₀ hu_leaf
    have hu_bl : u ∈ branchLeaves T b_u := leafBranch_mem_branchLeaves hT hb₀ hu_leaf
    by_cases hbu_in : b_u ∈ X_V ∧ b_u ∈ branchEqSet T 1
    · have hfu : f u = T.dist b_u u + 1 :=
        lowerBroadcast_of_mem_leafSet_pos hT hb₀ X_V hu_leaf hbu_in
      by_cases hv_leaf : v ∈ T.leafSet
      · let b_v := leafBranch hT hb₀ v
        have hb_v : b_v ∈ T.branchVertexSet := leafBranch_mem_branchVertexSet hT hb₀ hv_leaf
        have hv_bl : v ∈ branchLeaves T b_v := leafBranch_mem_branchLeaves hT hb₀ hv_leaf
        by_cases hbv_in : b_v ∈ X_V ∧ b_v ∈ branchEqSet T 1
        · have hfv : f v = T.dist b_v v + 1 :=
            lowerBroadcast_of_mem_leafSet_pos hT hb₀ X_V hv_leaf hbv_in
          rw [hfu] at hux_le ⊢
          rw [hfv] at hvx_le ⊢
          exact lowerBroadcast_typeII_typeII hT hX_indep hu_bl hv_bl hbu_in hbv_in huv
            hux_le hvx_le
        · have hfv : f v = T.dist b_v v :=
            lowerBroadcast_of_mem_leafSet_neg hT hb₀ X_V hv_leaf hbv_in
          have hsym := lowerBroadcast_typeI_case hT hb₀ hX_sub hb_v hv_bl hbv_in huv.symm
            hu (hfv ▸ hvx_le) hux_le
          exact ⟨hsym.2, hfv ▸ hsym.1⟩
      · have hv_in := mem_posSet_lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv_leaf hv
        have hfv : f v = 1 := lowerBroadcast_of_notMem_leafSet_pos hT hb₀ X_V hv_leaf hv_in
        rw [hfu] at hux_le ⊢
        rw [hfv] at hvx_le ⊢
        exact lowerBroadcast_typeII_typeIII hT hX_sub hX_indep hu_bl hbu_in hv_in hux_le hvx_le
    · have hfu : f u = T.dist b_u u :=
        lowerBroadcast_of_mem_leafSet_neg hT hb₀ X_V hu_leaf hbu_in
      have hres := lowerBroadcast_typeI_case hT hb₀ hX_sub hb_u hu_bl hbu_in huv hv
        (hfu ▸ hux_le) hvx_le
      exact ⟨hfu ▸ hres.1, hres.2⟩
  · have hu_in := mem_posSet_lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hu_leaf hu
    have hfu : f u = 1 := lowerBroadcast_of_notMem_leafSet_pos hT hb₀ X_V hu_leaf hu_in
    by_cases hv_leaf : v ∈ T.leafSet
    · let b_v := leafBranch hT hb₀ v
      have hb_v : b_v ∈ T.branchVertexSet := leafBranch_mem_branchVertexSet hT hb₀ hv_leaf
      have hv_bl : v ∈ branchLeaves T b_v := leafBranch_mem_branchLeaves hT hb₀ hv_leaf
      by_cases hbv_in : b_v ∈ X_V ∧ b_v ∈ branchEqSet T 1
      · have hfv : f v = T.dist b_v v + 1 :=
          lowerBroadcast_of_mem_leafSet_pos hT hb₀ X_V hv_leaf hbv_in
        rw [hfu] at hux_le ⊢
        rw [hfv] at hvx_le ⊢
        have hsym := lowerBroadcast_typeII_typeIII hT hX_sub hX_indep hv_bl hbv_in hu_in
          hvx_le hux_le
        exact ⟨hsym.2, hsym.1⟩
      · have hfv : f v = T.dist b_v v :=
          lowerBroadcast_of_mem_leafSet_neg hT hb₀ X_V hv_leaf hbv_in
        have hsym := lowerBroadcast_typeI_case hT hb₀ hX_sub hb_v hv_bl hbv_in huv.symm
          hu (hfv ▸ hvx_le) hux_le
        exact ⟨hsym.2, hfv ▸ hsym.1⟩
    · have hv_in := mem_posSet_lowerBroadcast_of_notMem_leafSet hT hb₀ X_V hv_leaf hv
      have hfv : f v = 1 := lowerBroadcast_of_notMem_leafSet_pos hT hb₀ X_V hv_leaf hv_in
      rw [hfu] at hux_le ⊢
      rw [hfv] at hvx_le ⊢
      have hnadj : ¬ T.Adj u v := hX_indep hu_in.1 hv_in.1 huv
      have hxu_ne : x ≠ u := by
        rintro rfl
        have hvx_pos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne huv.symm
        exact hnadj (T.dist_eq_one_iff_adj.mp (by omega)).symm
      have hxv_ne : x ≠ v := by
        rintro rfl
        have hux_pos : 0 < T.dist u x := (hT.connected u x).pos_dist_of_ne huv
        exact hnadj (T.dist_eq_one_iff_adj.mp (by omega))
      have hux_pos : 0 < T.dist u x := (hT.connected u x).pos_dist_of_ne hxu_ne.symm
      have hvx_pos : 0 < T.dist v x := (hT.connected v x).pos_dist_of_ne hxv_ne.symm
      exact ⟨by omega, by omega⟩

end Helpers

/-! ### 2. Lower Bound on the Boundary Independence Broadcast Number -/

section LowerBound

variable {V : Type*}

/-- Lower bound on `bnIndepBroadcastNum T` for any finite tree with at least one branch vertex:
`Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum ≤
bnIndepBroadcastNum T`. -/
theorem IsTree.lowerBound_bnIndepBroadcastNum [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) :
    Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum ≤
      bnIndepBroadcastNum T := by
  classical
  have hb₀ : T.branchVertexSet.Nonempty :=
    (IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mpr hb
  obtain ⟨X, hX⟩ := (interiorGraph T).maximumIndepSet_exists
  have hX_card : X.card = (interiorGraph T).indepNum :=
    (interiorGraph T).maximumIndepSet_card_eq_indepNum X hX
  let X_V : Finset V := X.image Subtype.val
  have hXV_card : X_V.card = (interiorGraph T).indepNum := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hX_card]
  have hXV_sub : (X_V : Set V) ⊆ interiorVerts T := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact x.2
  have hXV_indep : T.IsIndepSet (X_V : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hX.isIndepSet hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
      (show (interiorGraph T).Adj u' v' by rw [interiorGraph_def]; exact hadj)
  have hbn := isBnIndep_lowerBroadcast hT hb₀ hXV_sub hXV_indep
  have hwt := broadcastWeight_lowerBroadcast hT hb₀ hXV_sub
  have hpart := IsTree.sum_card_branchSubtreeFinset_sub_one_add hT hb₀
  have hle := hbn.broadcastWeight_le
  rw [hwt, hXV_card] at hle
  omega

/-- Additive companion to the lower bound without natural-number subtraction:
`Fintype.card V + (interiorGraph T).indepNum ≤
bnIndepBroadcastNum T + branchNum T + (intDegTwoFinset T).card`. -/
theorem IsTree.card_add_indepNum_interiorGraph_le [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) :
    Fintype.card V + (interiorGraph T).indepNum ≤
      bnIndepBroadcastNum T + branchNum T + (intDegTwoFinset T).card := by
  have h1 := IsTree.branchNum_add_card_intDegTwoFinset_le_card hT hb
  have h2 := IsTree.lowerBound_bnIndepBroadcastNum hT hb
  omega

end LowerBound

/-! ### 3. Concrete Nontrivial Witness on `doubleStar 2 2` -/

section Witness

/-- Joint satisfiability and bound evaluation witness on `doubleStar 2 2`: a `6`-vertex tree with
`branchNum (doubleStar 2 2) = 2 ≥ 1`, `(intDegTwoFinset (doubleStar 2 2)).card = 0`,
`(interiorGraph (doubleStar 2 2)).indepNum = 0`, and lower bound `4 ≤ bnIndepBroadcastNum`. -/
theorem exists_doubleStar_two_two_lowerBound :
    let T := doubleStar 2 2
    T.IsTree ∧ branchNum T = 2 ∧ 1 ≤ branchNum T ∧ (intDegTwoFinset T).card = 0 ∧
      (interiorGraph T).indepNum = 0 ∧
      Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) - branchNum T - (intDegTwoFinset T).card +
        (interiorGraph T).indepNum = 4 ∧
      4 ≤ bnIndepBroadcastNum T := by
  let T := doubleStar 2 2
  have hT : T.IsTree := isTree_doubleStar 2 2
  have hdeg_check : ∀ v : Option (Fin 2) ⊕ Option (Fin 2),
      T.degree v = 3 ∨ T.degree v = 1 := by
    rintro ((_ | i) | (_ | j))
    · exact Or.inl (degree_doubleStar_inl_none 2 2)
    · exact Or.inr (degree_doubleStar_inl_some 2 2 i)
    · exact Or.inl (degree_doubleStar_inr_none 2 2)
    · exact Or.inr (degree_doubleStar_inr_some 2 2 j)
  have hbr_fin : T.branchVertexFinset = {.inl none, .inr none} := by
    ext v
    rw [T.mem_branchVertexFinset, isBranchVertex_iff_three_le_degree, Finset.mem_insert,
      Finset.mem_singleton]
    rcases v with (_ | i) | (_ | j)
    · simp [T, degree_doubleStar_inl_none]
    · simp [T, degree_doubleStar_inl_some]
    · simp [T, degree_doubleStar_inr_none]
    · simp [T, degree_doubleStar_inr_some]
  have hb2 : branchNum T = 2 := by
    rw [branchNum_def, hbr_fin, Finset.card_pair (by simp)]
  have hint0 : (intDegTwoFinset T).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_intDegTwoFinset, mem_intDegTwoSet_iff, mem_degTwoSet_iff_degree_eq_two] at hv
    rcases hdeg_check v with h3 | h1 <;> omega
  have hsm_empty : smallLeafBranchSet T = ∅ :=
    IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2
  have hint_set_empty : intDegTwoSet T = ∅ := by
    rw [← coe_intDegTwoFinset, Finset.card_eq_zero.mp hint0, Finset.coe_empty]
  have hinter_empty : interiorVerts T = ∅ := by
    rw [interiorVerts_def, hsm_empty, hint_set_empty, Set.empty_union]
  have hindep0 : (interiorGraph T).indepNum = 0 := by
    obtain ⟨s, hs⟩ := (interiorGraph T).exists_isNIndepSet_indepNum
    have hempty : IsEmpty ↥(interiorVerts T) := ⟨fun x ↦ by
      rw [Set.ext_iff] at hinter_empty
      exact (hinter_empty x.1).mp x.2⟩
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ hempty.false x
    simpa [hs0] using hs.card_eq.symm
  have hcard6 : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  have h1 : 1 ≤ branchNum T := by rw [hb2]; decide
  have hlb := IsTree.lowerBound_bnIndepBroadcastNum hT h1
  have heval : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) - branchNum T -
      (intDegTwoFinset T).card + (interiorGraph T).indepNum = 4 := by
    rw [hcard6, hb2, hint0, hindep0]
  refine ⟨hT, hb2, h1, hint0, hindep0, heval, heval ▸ hlb⟩

end Witness

end Papers.arxiv_2105_02312
