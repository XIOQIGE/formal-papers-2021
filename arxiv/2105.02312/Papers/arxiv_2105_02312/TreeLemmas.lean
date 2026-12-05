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
public import Papers.arxiv_2105_02312.Maximality
public import Papers.arxiv_2105_02312.Endpaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Tree Broadcast Lemmas

Structural lemmas for maximum boundary-independent broadcasts (`α_bn`-broadcasts) on finite
trees: local replacement inside a broadcast neighborhood, non-hearing of non-leaf broadcasters by
leaves, existence of an `α_bn`-broadcast whose values exceeding `1` are supported on leaves,
strict diameter lower bound when branch vertices exist, and exact strength determination for leaves
of a dominated branch vertex.

## Main declarations

- **Local neighborhood replacement**: `localReplacement`, `localReplacement_isBnIndep`,
  `localReplacement_broadcastWeight`.
- **Leaf hearing and non-leaf strength**: `IsAlphaBnBroadcast.not_hears_of_isLeaf_of_not_isLeaf`,
  `IsTree.exists_isAlphaBnBroadcast_gtOneSet_subset_leafSet`.
- **Diameter and support size**: `IsTree.diam_lt_bnIndepBroadcastNum_of_one_le_branchNum`,
  `IsAlphaBnBroadcast.two_le_card_posFinset_of_one_le_branchNum`.
- **Branch-leaf values**: `IsAlphaBnBroadcast.leaf_of_mem_branchLeaves`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 3 (`Lemma 3.5(i)-(iii)`), together with the
local-replacement and diameter-bound helpers used to establish those properties.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Tree Path, Component, and Local Replacement Helpers -/

section Helpers

variable {V : Type*}

private lemma mem_fNeighborhood_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fNeighborhood G f v ↔ G.dist v u ≤ f v := by
  rw [mem_fNeighborhood_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_le]

private lemma mem_fBoundary_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fBoundary G f v ↔ G.dist v u = f v := by
  rw [mem_fBoundary_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_inj]

private lemma dist_le_compEccent {G : SimpleGraph V} (hG : G.Connected) {u v : V} :
    (G.dist u v : ℕ∞) ≤ compEccent G u := by
  rw [(hG u v).coe_dist_eq_edist]
  exact edist_le_compEccent_of_reachable (hG u v)

private lemma eq_of_dist_eq_zero {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (h : G.dist u v = 0) : u = v := by
  by_contra hne; have := hG.pos_dist_of_ne hne; omega

private lemma isBnIndep_of_subsingleton_posSet {G : SimpleGraph V} {h : V → ℕ}
    (hbc : IsBroadcast G h) (hsub : (posSet h).Subsingleton) : IsBnIndep G h :=
  isBnIndep_iff.mpr ⟨hbc, fun _ ha _ hb hab ↦ False.elim (hab (hsub ha hb))⟩

private lemma isPath_append_of_mem_inter_eq {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
  subst hxy
  have hxq : x ∈ q.support := Walk.cons_tail_support q ▸ List.mem_cons_of_mem v hy₂
  have hxv : x = v := hinter x hx₁ hxq
  have hnd := hq.support_nodup
  rw [← Walk.cons_tail_support q, List.nodup_cons] at hnd
  exact hnd.1 (hxv ▸ hy₂)

private lemma dist_getVert_getVert_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = Int.natAbs ((i : ℤ) - j) := by
  have hle : ∀ {a b : ℕ}, a ≤ b → b ≤ p.length →
      T.dist (p.getVert a) (p.getVert b) = b - a := fun {a b} hab hb ↦ by
    have hmem : p.getVert a ∈ (p.take b).support := by
      have hget : (p.take b).getVert a = p.getVert a := by simp [hab]
      exact hget ▸ (p.take b).getVert_mem_support a
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT (hp.take b) hmem
    have hda := IsTree.dist_getVert_of_isPath hT hp (hab.trans hb)
    have hdb := IsTree.dist_getVert_of_isPath hT hp hb
    omega
  rcases le_total i j with hij | hji
  · rw [hle hij hj]; omega
  · rw [SimpleGraph.dist_comm, hle hji hi]; omega

private lemma dist_append_reverse_getVert {T : SimpleGraph V} (hT : T.IsTree) {v x y : V}
    {q₁ : T.Walk v x} {q₂ : T.Walk v y} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    {j : ℕ} (hj : j ≤ q₁.length + q₂.length) :
    T.dist v ((q₁.reverse.append q₂).getVert j) = Int.natAbs ((q₁.length : ℤ) - j) := by
  rw [Walk.getVert_append]
  split_ifs with hjl
  · rw [Walk.length_reverse] at hjl
    rw [SimpleGraph.dist_comm, IsTree.dist_getVert_end_of_isPath hT hq₁.reverse j,
      Walk.length_reverse]
    omega
  · rw [Walk.length_reverse] at hjl ⊢
    rw [IsTree.dist_getVert_of_isPath hT hq₂ (by omega)]
    omega

private lemma exists_boundary_step_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {a b v : V}
    {p : T.Walk a b} (_hp : p.IsPath) {r : ℕ} (ha : T.dist v a ≤ r) (hb : r + 1 ≤ T.dist v b) :
    ∃ i < p.length, T.dist v (p.getVert i) = r ∧ T.dist v (p.getVert (i + 1)) = r + 1 := by
  classical
  let I : Finset ℕ := (Finset.range (p.length + 1)).filter fun i ↦ T.dist v (p.getVert i) ≤ r
  have h0 : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa⟩
  let i := I.max' ⟨0, h0⟩
  have hi_mem : i ∈ I := Finset.max'_mem I ⟨0, h0⟩
  have hi_le : i ≤ p.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_dist : T.dist v (p.getVert i) ≤ r := (Finset.mem_filter.mp hi_mem).2
  have hi_lt : i < p.length := lt_of_le_of_ne hi_le fun hlen ↦ by
    have hpend : p.getVert i = b := by rw [hlen, Walk.getVert_length]
    rw [hpend] at hi_dist; omega
  have hi1_dist : r + 1 ≤ T.dist v (p.getVert (i + 1)) := by
    by_contra hlt; push Not at hlt
    have hle := Finset.le_max' I (i + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
    omega
  have hstep := hT.dist_eq_dist_add_one_of_adj v (p.adj_getVert_succ hi_lt)
  exact ⟨i, hi_lt, by omega, by omega⟩

private lemma mem_supp_complComp_of_isPath {T : SimpleGraph V} {v x : V}
    {p : T.Walk v x} (hp : p.IsPath) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ p.length) :
    ∃ (hxi : p.getVert i ≠ v) (hx : x ≠ v),
      (T.induce ({v}ᶜ : Set V)).connectedComponentMk
          ⟨p.getVert i, Set.mem_compl_singleton_iff.mpr hxi⟩ =
        (T.induce ({v}ᶜ : Set V)).connectedComponentMk
          ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩ := by
  classical
  have hne : ∀ k ≤ p.length, 1 ≤ k → p.getVert k ≠ v := fun k hk1 hk2 heq ↦ by
    have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (heq.trans p.getVert_zero.symm)
    omega
  have hxi : p.getVert i ≠ v := hne i hi2 hi1
  have hx : x ≠ v := by simpa using hne p.length le_rfl (by omega)
  have hmem : p.getVert i ∈ p.support := p.getVert_mem_support i
  refine ⟨hxi, hx, ConnectedComponent.sound
    ⟨Walk.induce ({v}ᶜ : Set V) (p.dropUntil (p.getVert i) hmem) fun z hz ↦ ?_⟩⟩
  rw [Set.mem_compl_singleton_iff]; intro hzv
  have hnd := hp.support_nodup
  rw [← p.take_spec hmem, Walk.support_append, List.nodup_append] at hnd
  have htail : v ∈ (p.dropUntil (p.getVert i) hmem).support.tail := by
    rw [← Walk.cons_tail_support] at hz
    exact (List.mem_cons.mp (hzv ▸ hz)).resolve_left hxi.symm
  exact hnd.2.2 v (p.takeUntil (p.getVert i) hmem).start_mem_support v htail rfl

private lemma dist_eq_add_of_complComp_ne {T : SimpleGraph V} (hT : T.IsTree) {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v)
    (hne : (T.induce ({v}ᶜ : Set V)).connectedComponentMk
        ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩ ≠
      (T.induce ({v}ᶜ : Set V)).connectedComponentMk
        ⟨y, Set.mem_compl_singleton_iff.mpr hy⟩) :
    T.dist x y = T.dist x v + T.dist v y := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
  have hv_mem : v ∈ p.support := by
    by_contra hv_not
    exact hne (ConnectedComponent.sound ⟨Walk.induce ({v}ᶜ : Set V) p fun z hz ↦
      Set.mem_compl_singleton_iff.mpr (fun h ↦ hv_not (h ▸ hz))⟩)
  exact (IsTree.dist_add_dist_eq_of_mem_support hT hp hv_mem).symm

private lemma snd_eq_of_complComp_eq {T : SimpleGraph V} (hT : T.IsTree) {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v) {p_x : T.Walk v x} {p_y : T.Walk v y}
    (hp_x : p_x.IsPath) (hp_y : p_y.IsPath)
    (heq : (T.induce ({v}ᶜ : Set V)).connectedComponentMk
        ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩ =
      (T.induce ({v}ᶜ : Set V)).connectedComponentMk
        ⟨y, Set.mem_compl_singleton_iff.mpr hy⟩) :
    p_x.snd = p_y.snd := by
  have hpx1 : 1 ≤ p_x.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hx.symm)
  have hpy1 : 1 ≤ p_y.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hy.symm)
  obtain ⟨_, _, hcx⟩ := mem_supp_complComp_of_isPath hp_x le_rfl hpx1
  obtain ⟨_, _, hcy⟩ := mem_supp_complComp_of_isPath hp_y le_rfl hpy1
  have hadj_x : T.Adj v (p_x.getVert 1) := by simpa using p_x.adj_getVert_succ hpx1
  have hadj_y : T.Adj v (p_y.getVert 1) := by simpa using p_y.adj_getVert_succ hpy1
  have hcomp_eq :
      TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v ⟨p_x.getVert 1, hadj_x⟩ =
        TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v ⟨p_y.getVert 1, hadj_y⟩ := by
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
      TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    exact hcx.trans (heq.trans hcy.symm)
  simpa [Walk.getVert] using congrArg (fun n : ↥(T.neighborSet v) ↦ n.1)
    ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v).injective hcomp_eq)

private lemma exists_isLeaf_in_component [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) (C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    ∃ y : C.supp, y.1.1 ∈ T.leafSet := by
  classical
  have : Fintype C.supp := Fintype.ofFinite _
  have : Nonempty C.supp := ⟨⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset C.supp)
    (fun z ↦ T.dist v z.1.1) Finset.univ_nonempty
  refine ⟨y, ?_⟩
  have hyv : y.1.1 ≠ v := Set.mem_compl_singleton_iff.mp y.1.2
  have : Nontrivial V := ⟨⟨y.1.1, v, hyv⟩⟩
  by_contra hnl
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v y.1.1
  obtain ⟨a, ha, b, hb, hab⟩ := (T.isNonLeaf_iff_not_isLeaf hT.connected).mpr hnl
  obtain ⟨w, hyw, hwp⟩ : ∃ w : V, T.Adj y.1.1 w ∧ w ≠ p.penultimate := by
    by_cases hap : a = p.penultimate
    · exact ⟨b, hb, fun hbp ↦ hab (hap.trans hbp.symm)⟩
    · exact ⟨a, ha, hap⟩
  have hw_not : w ∉ p.support := fun hm ↦
    hwp ((hT.isAcyclic.eq_snd_of_adj_start hp.reverse hyw
      (by simpa [Walk.support_reverse] using hm)).trans p.snd_reverse)
  have hwv : w ≠ v := fun hwv ↦ hw_not (hwv ▸ p.start_mem_support)
  have hdist_w : T.dist v w = T.dist v y.1.1 + 1 := by
    rw [hT.dist_eq_length_of_isPath (hp.concat hw_not hyw), Walk.length_concat,
      ← hT.dist_eq_length_of_isPath hp]
  have hle : T.dist v w ≤ T.dist v y.1.1 :=
    hmax ⟨⟨w, Set.mem_compl_singleton_iff.mpr hwv⟩, C.mem_supp_of_adj_mem_supp y.2 hyw⟩
      (Finset.mem_univ _)
  omega

private lemma isPath_inter_endpath_eq_singleton {T : SimpleGraph V} (hT : T.IsTree) {w l' y : V}
    {p : T.Walk w l'} (hend : IsEndpath T p) (hy : y ∉ p.support)
    {q : T.Walk y w} (hq : q.IsPath) : ∀ x ∈ q.support, x ∈ p.support → x = w := by
  classical
  have hp := hend.1
  let S : Finset V := q.reverse.support.toFinset ∩ p.support.toFinset
  have hwS : w ∈ S := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr q.reverse.start_mem_support,
     List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (T.dist w) ⟨w, hwS⟩
  have hmq : m ∈ q.reverse.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).1
  have hmp : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).2
  have hmw : m = w := by
    by_contra hne
    have hm_ne_l' : m ≠ l' := by
      rintro rfl
      exact (isNonLeaf_of_internal_isPath hq.reverse hmq hne
        fun h ↦ hy (h ▸ p.end_mem_support)).not_isLeaf hend.2.1
    have hp_eq : p.takeUntil m hmp = q.reverse.takeUntil m hmq :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path w m).elim
        ⟨_, hp.takeUntil hmp⟩ ⟨_, hq.reverse.takeUntil hmq⟩)
    have hnil_take : ¬ (p.takeUntil m hmp).reverse.Nil := Walk.not_nil_of_ne hne
    let prev := (p.takeUntil m hmp).reverse.snd
    have hprev_eq : (q.reverse.takeUntil m hmq).reverse.snd = prev := by simp only [prev, hp_eq]
    have hnil_pdrop : ¬ (p.dropUntil m hmp).Nil := Walk.not_nil_of_ne hm_ne_l'
    have hnil_qdrop : ¬ (q.reverse.dropUntil m hmq).Nil :=
      Walk.not_nil_of_ne fun h ↦ hy (h ▸ hmp)
    let yp := (p.dropUntil m hmp).snd
    let yq := (q.reverse.dropUntil m hmq).snd
    have hyp_ne : yp ≠ prev := fun heq ↦ by
      have hnd := hp.support_nodup
      rw [← p.take_spec hmp, Walk.support_append, List.nodup_append] at hnd
      have h1 : prev ∈ (p.takeUntil m hmp).support := by
        rw [← List.mem_reverse, ← Walk.support_reverse]
        exact (p.takeUntil m hmp).reverse.getVert_mem_support 1
      exact hnd.2.2 prev h1 yp ((p.dropUntil m hmp).snd_mem_tail_support hnil_pdrop) heq.symm
    have hyq_ne : yq ≠ prev := fun heq ↦ by
      have hnd := hq.reverse.support_nodup
      rw [← q.reverse.take_spec hmq, Walk.support_append, List.nodup_append] at hnd
      have h1 : prev ∈ (q.reverse.takeUntil m hmq).support := by
        rw [← hprev_eq, ← List.mem_reverse, ← Walk.support_reverse]
        exact (q.reverse.takeUntil m hmq).reverse.getVert_mem_support 1
      exact hnd.2.2 prev h1 yq
        ((q.reverse.dropUntil m hmq).snd_mem_tail_support hnil_qdrop) heq.symm
    have hy_eq : yp = yq := by
      by_contra hne_pq
      exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
        (hend.2.2 m hmp hne hm_ne_l')
        (T.mem_branchVertexSet_iff.mpr ⟨prev, yp, yq,
          (p.takeUntil m hmp).reverse.adj_snd hnil_take,
          (p.dropUntil m hmp).adj_snd hnil_pdrop,
          (q.reverse.dropUntil m hmq).adj_snd hnil_qdrop,
          hyp_ne.symm, hyq_ne.symm, hne_pq⟩)
    have hq_tail : (q.reverse.dropUntil m hmq).snd ∈ (q.reverse.dropUntil m hmq).support.tail :=
      (q.reverse.dropUntil m hmq).snd_mem_tail_support hnil_qdrop
    have hp_tail : (p.dropUntil m hmp).snd ∈ (p.dropUntil m hmp).support.tail :=
      (p.dropUntil m hmp).snd_mem_tail_support hnil_pdrop
    have hyp_S : yp ∈ S := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (q.reverse.support_dropUntil_subset_support hmq
          (hy_eq ▸ List.mem_of_mem_tail hq_tail)),
       List.mem_toFinset.mpr (p.support_dropUntil_subset_support hmp
          (List.mem_of_mem_tail hp_tail))⟩
    have hdist_yp : T.dist w yp = T.dist w m + 1 := by
      let r := (p.takeUntil m hmp).append ((p.dropUntil m hmp).adj_snd hnil_pdrop).toWalk
      have hr : r.IsPath := by
        refine isPath_append_of_mem_inter_eq (hp.takeUntil hmp)
          ((p.dropUntil m hmp).adj_snd hnil_pdrop).isPath_toWalk fun z hz1 hz2 ↦ ?_
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl
        · rfl
        · exfalso
          have hnd := hp.support_nodup
          rw [← p.take_spec hmp, Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 yp hz1 yp hp_tail rfl
      rw [hT.dist_eq_length_of_isPath hr, Walk.length_append, Walk.length_cons, Walk.length_nil,
        ← hT.dist_eq_length_of_isPath (hp.takeUntil hmp)]
    have hle := hmax yp hyp_S
    omega
  intro x hxq hxp
  have hle := hmax x (Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (by simpa [Walk.support_reverse] using hxq), List.mem_toFinset.mpr hxp⟩)
  rw [hmw, SimpleGraph.dist_self] at hle
  exact (eq_of_dist_eq_zero hT.connected (Nat.le_zero.mp hle)).symm

private lemma broadcastWeight_eq_card_of_one [Fintype V] {g : ℕ → V} {n : ℕ}
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) {h : V → ℕ}
    (hh : ∀ x, (0 < h x ↔ ∃ m < n, x = g m) ∧ (∀ m < n, x = g m → h x = 1)) :
    broadcastWeight h = n := by
  classical
  let S : Finset V := (Finset.range n).image g
  rw [broadcastWeight_eq_sum_posFinset]
  have hpos : posFinset h = S := by
    ext x; rw [mem_posFinset, Finset.mem_image, (hh x).1]
    simp only [Finset.mem_range, eq_comm (b := x)]
  have hsum : ∑ x ∈ S, h x = S.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact (hh (g m)).2 m (Finset.mem_range.mp hm) rfl
  rw [hpos, hsum, Finset.card_image_of_injOn hg, Finset.card_range]

/-- Local broadcast replacement inside `fNeighborhood T f v`: sets `g x = h x` on
`fNeighborhood T f v` and retains `f x` outside `fNeighborhood T f v`. -/
noncomputable def localReplacement (T : SimpleGraph V) (f : V → ℕ) (v : V) (h : V → ℕ)
    (x : V) : ℕ := by
  classical exact if x ∈ fNeighborhood T f v then h x else f x
lemma localReplacement_def (T : SimpleGraph V) (f : V → ℕ) (v : V) (h : V → ℕ) (x : V) :
    localReplacement T f v h x = by
      classical exact if x ∈ fNeighborhood T f v then h x else f x := rfl

@[simp] lemma localReplacement_apply_of_mem {T : SimpleGraph V} {f : V → ℕ} {v : V}
    {h : V → ℕ} {x : V} (hx : x ∈ fNeighborhood T f v) :
    localReplacement T f v h x = h x := by
  classical simp [localReplacement_def, hx]

@[simp] lemma localReplacement_apply_of_notMem {T : SimpleGraph V} {f : V → ℕ} {v : V}
    {h : V → ℕ} {x : V} (hx : x ∉ fNeighborhood T f v) :
    localReplacement T f v h x = f x := by
  classical simp [localReplacement_def, hx]

lemma localReplacement_eq_ite {T : SimpleGraph V} {f : V → ℕ} {v : V}
    [DecidablePred (· ∈ fNeighborhood T f v)] (h : V → ℕ) (x : V) :
    localReplacement T f v h x = if x ∈ fNeighborhood T f v then h x else f x := by
  by_cases hx : x ∈ fNeighborhood T f v <;> simp [hx]

/-- Replacing a boundary-independent broadcast `f` inside `fNeighborhood T f v` (`v ∈ posSet f`)
by a boundary-independent broadcast `h` whose positive neighborhoods lie in `fNeighborhood T f v`
preserves boundary independence. -/
theorem localReplacement_isBnIndep {T : SimpleGraph V} (hT : T.Connected)
    {f : V → ℕ} (hf : IsBnIndep T f) {v : V} (hv : v ∈ posSet f) {h : V → ℕ}
    (hh : IsBnIndep T h) (hsub : ∀ u ∈ posSet h, fNeighborhood T h u ⊆ fNeighborhood T f v) :
    IsBnIndep T (localReplacement T f v h) := by
  classical
  let g := localReplacement T f v h
  have hbc : IsBroadcast T g := fun x ↦ by
    by_cases hx : x ∈ fNeighborhood T f v
    · simpa [g, hx] using hh.1 x
    · simpa [g, hx] using hf.1 x
  refine isBnIndep_iff.mpr ⟨hbc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
  have hcross : ∀ {a₀ b₀ : V}, a₀ ∈ fNeighborhood T f v → b₀ ∉ fNeighborhood T f v →
      a₀ ∈ posSet g → b₀ ∈ posSet g → x ∈ fNeighborhood T g a₀ → x ∈ fNeighborhood T g b₀ →
      x ∈ fBoundary T g a₀ ∩ fBoundary T g b₀ := by
    intro a₀ b₀ ha₀ hb₀ ha₀_pos hb₀_pos hxa₀ hxb₀
    have ha₀_h : a₀ ∈ posSet h := by simpa [mem_posSet_iff, g, ha₀] using ha₀_pos
    have hb₀_f : b₀ ∈ posSet f := by simpa [mem_posSet_iff, g, hb₀] using hb₀_pos
    have hb₀_v : b₀ ≠ v := fun heq ↦ hb₀ (heq ▸ mem_fNeighborhood_self T f v)
    have hxa₀_h : x ∈ fNeighborhood T h a₀ := by simpa [mem_fNeighborhood_iff, g, ha₀] using hxa₀
    have hxb₀_f : x ∈ fNeighborhood T f b₀ := by simpa [mem_fNeighborhood_iff, g, hb₀] using hxb₀
    have hbd := hf.2 v hv b₀ hb₀_f hb₀_v.symm ⟨hsub a₀ ha₀_h hxa₀_h, hxb₀_f⟩
    have hdx_b : T.dist x b₀ = f b₀ := by
      rw [SimpleGraph.dist_comm]; exact (mem_fBoundary_iff_dist hT).mp hbd.2
    have hfb_pos : 1 ≤ f b₀ := mem_posSet_iff.mp hb₀_f
    obtain ⟨p, hp⟩ := (hT x b₀).exists_walk_length_eq_dist
    have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    let x' := p.snd
    have hadj : T.Adj x x' := p.adj_snd hnil
    have hdx'_b : T.dist x' b₀ = f b₀ - 1 := by
      have hsub_len := length_eq_dist_of_subwalk hp (p.isSubwalk_drop 1)
      change p.tail.length = T.dist x' b₀ at hsub_len
      have hl1 := p.length_tail_add_one hnil
      omega
    have hx'_b : x' ∈ fNeighborhood T f b₀ := by
      rw [mem_fNeighborhood_iff_dist hT, SimpleGraph.dist_comm, hdx'_b]; omega
    have hx'_not_v : x' ∉ fNeighborhood T f v := fun hx'v ↦ by
      have hbd' := (hf.2 v hv b₀ hb₀_f hb₀_v.symm ⟨hx'v, hx'_b⟩).2
      rw [mem_fBoundary_iff_dist hT, SimpleGraph.dist_comm, hdx'_b] at hbd'
      omega
    have hx'_not_h : x' ∉ fNeighborhood T h a₀ := fun hxh ↦ hx'_not_v (hsub a₀ ha₀_h hxh)
    rw [mem_fNeighborhood_iff_dist hT] at hx'_not_h
    have hdx_a_le : T.dist a₀ x ≤ h a₀ := (mem_fNeighborhood_iff_dist hT).mp hxa₀_h
    have htri : T.dist a₀ x' ≤ T.dist a₀ x + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using (hT.dist_triangle (u := a₀) (v := x) (w := x'))
    have hda_eq : T.dist a₀ x = h a₀ := by omega
    exact ⟨(mem_fBoundary_iff_dist hT).mpr (by simpa [g, ha₀] using hda_eq),
      (mem_fBoundary_iff_dist hT).mpr (by rw [SimpleGraph.dist_comm]; simpa [g, hb₀] using hdx_b)⟩
  by_cases haN : a ∈ fNeighborhood T f v <;> by_cases hbN : b ∈ fNeighborhood T f v
  · have ha' : a ∈ posSet h := by simpa [mem_posSet_iff, g, haN] using ha
    have hb' : b ∈ posSet h := by simpa [mem_posSet_iff, g, hbN] using hb
    have hbd := hh.2 a ha' b hb' hab ⟨by simpa [mem_fNeighborhood_iff, g, haN] using hxa,
      by simpa [mem_fNeighborhood_iff, g, hbN] using hxb⟩
    simpa [mem_fBoundary_iff, g, haN, hbN] using hbd
  · exact hcross haN hbN ha hb hxa hxb
  · have hsym := hcross hbN haN hb ha hxb hxa; exact ⟨hsym.2, hsym.1⟩
  · have ha' : a ∈ posSet f := by simpa [mem_posSet_iff, g, haN] using ha
    have hb' : b ∈ posSet f := by simpa [mem_posSet_iff, g, hbN] using hb
    have hbd := hf.2 a ha' b hb' hab ⟨by simpa [mem_fNeighborhood_iff, g, haN] using hxa,
      by simpa [mem_fNeighborhood_iff, g, hbN] using hxb⟩
    simpa [mem_fBoundary_iff, g, haN, hbN] using hbd

/-- Weight relation for `localReplacement`: when `h` vanishes outside `fNeighborhood T f v`,
replacing `f` on `fNeighborhood T f v` satisfies
`broadcastWeight (localReplacement T f v h) + f v = broadcastWeight f + broadcastWeight h`. -/
theorem localReplacement_broadcastWeight [Fintype V] {T : SimpleGraph V} {f : V → ℕ}
    (hf : IsBnIndep T f) {v : V} (hv : v ∈ posSet f) {h : V → ℕ}
    (hzero : ∀ x, x ∉ fNeighborhood T f v → h x = 0) :
    broadcastWeight (localReplacement T f v h) + f v = broadcastWeight f + broadcastWeight h := by
  classical
  have hpt : ∀ x : V,
      localReplacement T f v h x + (if x = v then f v else 0) = f x + h x := fun x ↦ by
    by_cases hxv : x = v
    · subst hxv; simp [add_comm]
    · by_cases hxN : x ∈ fNeighborhood T f v
      · have hfx0 : f x = 0 := by
          by_contra hne
          have hbd := (hf.2 x (Nat.pos_of_ne_zero hne) v hv hxv
            ⟨mem_fNeighborhood_self T f x, hxN⟩).1
          rw [mem_fBoundary_iff, T.edist_self] at hbd
          exact hne (Nat.cast_eq_zero.mp hbd.symm)
        simp [hxv, hxN, hfx0]
      · simp [hxv, hxN, hzero x hxN]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ ↦ hpt x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  simpa [broadcastWeight_def] using hsum

end Helpers

/-! ### 2. Leaf Hearing and Non-Leaf Strength Reduction -/

section LeafAndNonLeaf

variable {V : Type*}

/-- In any finite tree, under an `α_bn`-broadcast, no leaf hears a broadcast from a non-leaf
vertex. -/
theorem IsAlphaBnBroadcast.not_hears_of_isLeaf_of_not_isLeaf [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) {l v : V}
    (hl : l ∈ T.leafSet) (hv : v ∉ T.leafSet) : ¬ Hears T f l v := by
  classical
  intro hhear
  let r := f v
  have hr_pos : 1 ≤ r := hhear.pos
  have hlv : l ≠ v := fun h ↦ hv (h ▸ hl)
  have : Nontrivial V := ⟨⟨l, v, hlv⟩⟩
  have hT_conn := hT.connected
  have hd_le : T.dist v l ≤ r := by
    rw [SimpleGraph.dist_comm]; exact ((hears_iff_dist_of_connected hT_conn).mp hhear).2
  let d := T.dist v l
  have hd_pos : 1 ≤ d := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlv.symm)
  let H := T.induce ({v}ᶜ : Set V)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := (T.isNonLeaf_iff_not_isLeaf hT_conn).mpr hv
  have : Nontrivial H.ConnectedComponent :=
    ⟨⟨e ⟨u₁, hu₁⟩, e ⟨u₂, hu₂⟩, e.injective.ne fun h ↦ hu12 (congrArg Subtype.val h)⟩⟩
  let comp : ∀ x : V, x ≠ v → H.ConnectedComponent := fun x hx ↦
    H.connectedComponentMk ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
  let B_out : Set V := {z ∈ fBoundary T f v | ∃ z', T.Adj z z' ∧ z' ∉ fNeighborhood T f v}
  have hBout_ne_v : ∀ {z : V}, z ∈ B_out → z ≠ v := fun {z} hz heq ↦ by
    have hdz : T.dist v z = r := (mem_fBoundary_iff_dist hT_conn).mp hz.1
    rw [heq, SimpleGraph.dist_self] at hdz; omega
  have hBout_comp : ∀ {z : V} (hz : z ∈ B_out),
      ∃ z', T.Adj z z' ∧ ∃ (hz' : z' ≠ v),
        comp z' hz' = comp z (hBout_ne_v hz) ∧ r + 1 ≤ T.dist v z' := by
    rintro z ⟨hzB, z', hzz', hz'N⟩
    have hdz : T.dist v z = r := (mem_fBoundary_iff_dist hT_conn).mp hzB
    have hdz'_gt : r < T.dist v z' := by rw [mem_fNeighborhood_iff_dist hT_conn] at hz'N; omega
    have hz'v : z' ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdz'_gt; omega
    refine ⟨z', hzz', hz'v, ConnectedComponent.sound (Adj.reachable (show H.Adj
      ⟨z', Set.mem_compl_singleton_iff.mpr hz'v⟩
      ⟨z, Set.mem_compl_singleton_iff.mpr (hBout_ne_v ⟨hzB, z', hzz', hz'N⟩)⟩ from hzz'.symm)),
      by omega⟩
  have hno_Bout_le : ∀ (C : H.ConnectedComponent),
      (∀ z, ∀ hz : z ≠ v, comp z hz = C → z ∉ B_out) →
      ∀ x, ∀ hx : x ≠ v, comp x hx = C → T.dist v x ≤ r := by
    intro C hC x hx hxC
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp⟩ := hT_conn.exists_isPath v x
    have hplen : p.length = T.dist v x := (hT.dist_eq_length_of_isPath hp).symm
    have hr_lt : r < p.length := by omega
    have hz_B : p.getVert r ∈ B_out :=
      ⟨(mem_fBoundary_iff_dist hT_conn).mpr (IsTree.dist_getVert_of_isPath hT hp (by omega)),
        p.getVert (r + 1), p.adj_getVert_succ hr_lt, fun hm ↦ by
          rw [mem_fNeighborhood_iff_dist hT_conn, IsTree.dist_getVert_of_isPath hT hp (by omega)]
            at hm
          omega⟩
    obtain ⟨hzv, _, hceq⟩ := mem_supp_complComp_of_isPath hp hr_pos (by omega)
    exact hC (p.getVert r) hzv (hceq.trans hxC) hz_B
  by_cases hcase1 : ∃ (C : H.ConnectedComponent),
      (∀ z, ∀ hz : z ≠ v, comp z hz = C → z ∉ B_out) ∧
      ∃ z₀, ∃ hz₀ : z₀ ≠ v, comp z₀ hz₀ ≠ C ∧ r ≤ T.dist v z₀
  · obtain ⟨C, hC_no, z₀, hz₀, hz₀C, hz₀_dist⟩ := hcase1
    let u := e.symm C
    have hu_adj : T.Adj v u.1 := u.2
    have hu_ne : u.1 ≠ v := (T.ne_of_adj hu_adj).symm
    have hu_comp : comp u.1 hu_ne = C := by
      have h1 := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT v u
      rw [Equiv.apply_symm_apply] at h1; exact h1.symm
    let h : V → ℕ := Function.update 0 u.1 (r + 1)
    have hh_bc : IsBroadcast T h := fun x ↦ by
      by_cases hxu : x = u.1
      · rw [hxu]; simp only [h, Function.update_self]
        have hduz : T.dist u.1 z₀ = 1 + T.dist v z₀ := by
          have hne_c : comp u.1 hu_ne ≠ comp z₀ hz₀ := by rw [hu_comp]; exact hz₀C.symm
          rw [dist_eq_add_of_complComp_ne hT hu_ne hz₀ hne_c,
            SimpleGraph.dist_comm, dist_eq_one_iff_adj.mpr hu_adj]
        exact (Nat.cast_le.mpr (by omega : r + 1 ≤ T.dist u.1 z₀)).trans
          (dist_le_compEccent hT_conn)
      · simp [h, hxu]
    have hh_bn : IsBnIndep T h := isBnIndep_of_subsingleton_posSet hh_bc fun a ha b hb ↦ by
      have ha' : a = u.1 := by by_contra hne; simp [mem_posSet_iff, h, hne] at ha
      have hb' : b = u.1 := by by_contra hne; simp [mem_posSet_iff, h, hne] at hb
      exact ha'.trans hb'.symm
    have hsub : ∀ a ∈ posSet h, fNeighborhood T h a ⊆ fNeighborhood T f v := fun a ha x hx ↦ by
      have hau : a = u.1 := by by_contra hne; simp [mem_posSet_iff, h, hne] at ha
      rw [hau, mem_fNeighborhood_iff_dist hT_conn] at hx
      dsimp only [h] at hx; rw [Function.update_self] at hx
      rw [mem_fNeighborhood_iff_dist hT_conn]
      by_cases hxv : x = v
      · rw [hxv, SimpleGraph.dist_self]; omega
      · by_cases hxC : comp x hxv = C
        · exact hno_Bout_le C hC_no x hxv hxC
        · have hdux : T.dist u.1 x = 1 + T.dist v x := by
            have hne_c : comp u.1 hu_ne ≠ comp x hxv := by rw [hu_comp]; exact Ne.symm hxC
            rw [dist_eq_add_of_complComp_ne hT hu_ne hxv hne_c,
              SimpleGraph.dist_comm, dist_eq_one_iff_adj.mpr hu_adj]
          omega
    have hg_bn := localReplacement_isBnIndep hT_conn hf.1 (mem_posSet_iff.mpr hr_pos) hh_bn hsub
    have hzero : ∀ x, x ∉ fNeighborhood T f v → h x = 0 := fun x hx ↦ by
      by_contra hne; exact hx (hsub x (Nat.pos_of_ne_zero hne) (mem_fNeighborhood_self T h x))
    have hwt := localReplacement_broadcastWeight hf.1 (mem_posSet_iff.mpr hr_pos) hzero
    have hwt_h : broadcastWeight h = r + 1 := by
      have := broadcastWeight_update_add (0 : V → ℕ) u.1 (r + 1)
      simpa [h, broadcastWeight_zero] using this
    have hle := hg_bn.broadcastWeight_le; rw [← hf.2] at hle; omega
  · push Not at hcase1
    have hBout_ne : B_out.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hne_reach : Nonempty {w : V // T.Reachable v w} := ⟨⟨v, Reachable.refl v⟩⟩
      obtain ⟨⟨z_ecc, _⟩, hmax⟩ := exists_eq_ciSup_of_finite
        (f := fun w : {w : V // T.Reachable v w} ↦ T.edist v w.1)
      have hz_dist : r ≤ T.dist v z_ecc := by
        have h1 := (isBroadcast_iff.mp hf.1.1 v).trans hmax.symm.le
        rwa [← (hT_conn v z_ecc).coe_dist_eq_edist, Nat.cast_le] at h1
      have hzv : z_ecc ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at hz_dist; omega
      obtain ⟨C, hCz⟩ := exists_ne (comp z_ecc hzv)
      have hlt := hcase1 C (fun z _ _ hzm ↦ by rw [hemp] at hzm; exact hzm) z_ecc hzv hCz.symm
      omega
    have hCl_Bout : ∃ z ∈ B_out, ∃ hz : z ≠ v, comp z hz = comp l hlv := by
      by_contra hno; push Not at hno
      obtain ⟨z₁, hz₁⟩ := hBout_ne; obtain ⟨z', _, hz'v, hz'c, _⟩ := hBout_comp hz₁
      have hz₁_ne : comp z₁ (hBout_ne_v hz₁) ≠ comp l hlv := fun h ↦ hno z₁ hz₁ (hBout_ne_v hz₁) h
      have hlt := hcase1 (comp l hlv) (fun z hz hzc hzm ↦ hno z hzm hz hzc) z' hz'v
        (by rw [hz'c]; exact hz₁_ne)
      omega
    have hC2_Bout : ∃ z₂ ∈ B_out, ∃ hz₂ : z₂ ≠ v, comp z₂ hz₂ ≠ comp l hlv := by
      by_contra hno; push Not at hno
      obtain ⟨C₂, hC₂⟩ := exists_ne (comp l hlv)
      obtain ⟨z₁, hz₁, _, hz₁c⟩ := hCl_Bout; obtain ⟨z', _, hz'v, hz'c, _⟩ := hBout_comp hz₁
      have hlt := hcase1 C₂ (fun z hz hzc hzm ↦ hC₂ (hzc.symm.trans (hno z hzm hz))) z' hz'v
        (by rw [hz'c, hz₁c]; exact hC₂.symm)
      omega
    let B_fin : Finset V := B_out.toFinset
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      B_fin.exists_min_image (T.dist l) (Set.toFinset_nonempty.mpr hBout_ne)
    have hz₀_B : z₀ ∈ B_out := Set.mem_toFinset.mp hz₀_mem
    have hz₀_ne : z₀ ≠ v := hBout_ne_v hz₀_B
    have hz₀_dist : T.dist v z₀ = r := (mem_fBoundary_iff_dist hT_conn).mp hz₀_B.1
    obtain ⟨p_l, hp_l⟩ := hT_conn.exists_isPath v l
    have hpl_len : p_l.length = d := (hT.dist_eq_length_of_isPath hp_l).symm
    obtain ⟨p_0, hp_0⟩ := hT_conn.exists_isPath v z₀
    have hp0_len : p_0.length = r := by rw [← hT.dist_eq_length_of_isPath hp_0, hz₀_dist]
    have hz₀_comp : comp z₀ hz₀_ne = comp l hlv := by
      by_contra hne
      obtain ⟨z₁, hz₁_B, hz₁v, hz₁c⟩ := hCl_Bout
      have hz₁_dist : T.dist v z₁ = r := (mem_fBoundary_iff_dist hT_conn).mp hz₁_B.1
      obtain ⟨p_1, hp_1⟩ := hT_conn.exists_isPath v z₁
      have hp1_len : p_1.length = r := by rw [← hT.dist_eq_length_of_isPath hp_1, hz₁_dist]
      have hsnd : p_l.snd = p_1.snd := snd_eq_of_complComp_eq hT hlv hz₁v hp_l hp_1 hz₁c.symm
      have h1 : T.dist l p_l.snd = d - 1 := by
        rw [← hpl_len, SimpleGraph.dist_comm]
        simpa [Walk.snd] using IsTree.dist_getVert_end_of_isPath hT hp_l 1
      have h2 : T.dist p_1.snd z₁ = r - 1 := by
        rw [← hp1_len]; simpa [Walk.snd] using IsTree.dist_getVert_end_of_isPath hT hp_1 1
      have htri : T.dist l z₁ ≤ T.dist l p_1.snd + T.dist p_1.snd z₁ := hT_conn.dist_triangle
      rw [h2, ← hsnd, h1] at htri
      have hdist_z0 : T.dist l z₀ = d + r := by
        rw [dist_eq_add_of_complComp_ne hT hlv hz₀_ne (Ne.symm hne),
          SimpleGraph.dist_comm (u := l) (v := v), hz₀_dist]
      have hle := hz₀_min z₁ (Set.mem_toFinset.mpr hz₁_B)
      omega
    let k := T.dist l z₀
    let I_supp : Finset V := p_l.support.toFinset ∩ p_0.support.toFinset
    have hv_I : v ∈ I_supp := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr p_l.start_mem_support, List.mem_toFinset.mpr p_0.start_mem_support⟩
    obtain ⟨u, hu_I, hu_max⟩ := I_supp.exists_max_image (T.dist v) ⟨v, hv_I⟩
    have hu_l : u ∈ p_l.support := List.mem_toFinset.mp (Finset.mem_inter.mp hu_I).1
    have hu_0 : u ∈ p_0.support := List.mem_toFinset.mp (Finset.mem_inter.mp hu_I).2
    let s := T.dist v u
    have hs_ge1 : 1 ≤ s := by
      have hp_l_nil : ¬ p_l.Nil := Walk.not_nil_of_ne hlv.symm
      have hsnd : p_l.snd = p_0.snd := snd_eq_of_complComp_eq hT hlv hz₀_ne hp_l hp_0 hz₀_comp.symm
      have hsnd_I : p_l.snd ∈ I_supp := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (p_l.getVert_mem_support 1),
         List.mem_toFinset.mpr (hsnd ▸ p_0.getVert_mem_support 1)⟩
      have h1 : T.dist v p_l.snd = 1 := dist_eq_one_iff_adj.mpr (p_l.adj_snd hp_l_nil)
      have hle := hu_max p_l.snd hsnd_I
      omega
    have hl_not_p0 : l ∉ p_0.support := fun hm ↦ by
      have hz0_nl : T.IsNonLeaf z₀ := by
        obtain ⟨z', hzz', _, _, hz'd⟩ := hBout_comp hz₀_B
        have hp0_nil : ¬ p_0.Nil := Walk.not_nil_of_ne hz₀_ne.symm
        have hpen_dist : T.dist v p_0.penultimate = r - 1 := by
          have := IsTree.dist_getVert_of_isPath hT hp_0 (by omega : p_0.length - 1 ≤ p_0.length)
          simpa [Walk.penultimate, hp0_len] using this
        have hne_z' : z' ≠ p_0.penultimate := fun h ↦ by rw [h, hpen_dist] at hz'd; omega
        exact ⟨z', hzz', p_0.penultimate, (p_0.adj_penultimate hp0_nil).symm, hne_z'⟩
      exact (isNonLeaf_of_internal_isPath hp_0 hm hlv
        fun h ↦ hz0_nl.not_isLeaf (h ▸ hl)).not_isLeaf hl
    have hs_lt_d : s < d := by
      have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp_l hu_l
      have hpos : 0 < T.dist u l := hT_conn.pos_dist_of_ne (fun h ↦ hl_not_p0 (h ▸ hu_0))
      omega
    have hk_eq : k = r + d - 2 * s := by
      let q_l := (p_l.dropUntil u hu_l).reverse
      let q_0 := p_0.dropUntil u hu_0
      have hinter : ∀ w ∈ q_l.support, w ∈ q_0.support → w = u := fun w hw_l hw_0 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw_l
        have hw_max : T.dist v w ≤ s := hu_max w (Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (p_l.support_dropUntil_subset_support hu_l hw_l),
           List.mem_toFinset.mpr (p_0.support_dropUntil_subset_support hu_0 hw_0)⟩)
        let r_w := (p_l.takeUntil u hu_l).append ((p_l.dropUntil u hu_l).takeUntil w hw_l)
        have hr_w : r_w.IsPath := isPath_append_of_mem_inter_eq (hp_l.takeUntil hu_l)
          ((hp_l.dropUntil hu_l).takeUntil hw_l) fun a ha1 ha2 ↦ by
            have hnd := hp_l.support_nodup
            rw [← p_l.take_spec hu_l, Walk.support_append, List.nodup_append] at hnd
            by_contra hau
            have ha2' := (p_l.dropUntil u hu_l).support_takeUntil_subset_support hw_l ha2
            rw [← Walk.cons_tail_support] at ha2'
            exact hnd.2.2 a ha1 a ((List.mem_cons.mp ha2').resolve_left hau) rfl
        have hdw : T.dist v w = s + T.dist u w := by
          rw [hT.dist_eq_length_of_isPath hr_w, Walk.length_append,
            ← hT.dist_eq_length_of_isPath (hp_l.takeUntil hu_l),
            ← hT.dist_eq_length_of_isPath ((hp_l.dropUntil hu_l).takeUntil hw_l)]
        exact (eq_of_dist_eq_zero hT_conn (by omega)).symm
      have hq_path : (q_l.append q_0).IsPath :=
        isPath_append_of_mem_inter_eq (hp_l.dropUntil hu_l).reverse (hp_0.dropUntil hu_0) hinter
      have hlen_l : q_l.length = d - s := by
        rw [Walk.length_reverse, ← hT.dist_eq_length_of_isPath (hp_l.dropUntil hu_l)]
        have := IsTree.dist_add_dist_eq_of_mem_support hT hp_l hu_l; omega
      have hlen_0 : q_0.length = r - s := by
        rw [← hT.dist_eq_length_of_isPath (hp_0.dropUntil hu_0)]
        have := IsTree.dist_add_dist_eq_of_mem_support hT hp_0 hu_0; omega
      rw [show k = T.dist l z₀ from rfl, hT.dist_eq_length_of_isPath hq_path, Walk.length_append,
        hlen_l, hlen_0]
      omega
    obtain ⟨z₂, hz₂_B, hz₂_ne, hz₂_comp⟩ := hC2_Bout
    have hz₂_dist : T.dist v z₂ = r := (mem_fBoundary_iff_dist hT_conn).mp hz₂_B.1
    obtain ⟨p_2, hp_2⟩ := hT_conn.exists_isPath v z₂
    have hp2_len : p_2.length = r := by rw [← hT.dist_eq_length_of_isPath hp_2, hz₂_dist]
    let Q := p_l.reverse.append p_2
    have hQ_len : Q.length = d + r := by
      dsimp only [Q]; rw [Walk.length_append, Walk.length_reverse, hpl_len, hp2_len]
    have hQ_path : Q.IsPath := isPath_append_of_mem_inter_eq hp_l.reverse hp_2 fun w hw_l hw_2 ↦ by
      by_contra hwv
      rw [Walk.support_reverse, List.mem_reverse] at hw_l
      obtain ⟨i₁, hw_i₁, hi₁⟩ := Walk.mem_support_iff_exists_getVert.mp hw_l
      obtain ⟨i₂, hw_i₂, hi₂⟩ := Walk.mem_support_iff_exists_getVert.mp hw_2
      have hi₁_pos : 1 ≤ i₁ := Nat.pos_of_ne_zero fun h ↦
        hwv (by rw [← hw_i₁, h, Walk.getVert_zero])
      have hi₂_pos : 1 ≤ i₂ := Nat.pos_of_ne_zero fun h ↦
        hwv (by rw [← hw_i₂, h, Walk.getVert_zero])
      obtain ⟨hw1_ne, hcw1⟩ := mem_supp_complComp_of_isPath hp_l hi₁_pos hi₁
      obtain ⟨hw2_ne, hcw2⟩ := mem_supp_complComp_of_isPath hp_2 hi₂_pos hi₂
      rcases hcw1 with ⟨_, hcw1'⟩
      rcases hcw2 with ⟨_, hcw2'⟩
      have hw_eq : (⟨p_l.getVert i₁, Set.mem_compl_singleton_iff.mpr hw1_ne⟩ : ↥({v}ᶜ : Set V)) =
          ⟨p_2.getVert i₂, Set.mem_compl_singleton_iff.mpr hw2_ne⟩ :=
        Subtype.ext (hw_i₁.trans hw_i₂.symm)
      have hcw_eq := congrArg H.connectedComponentMk hw_eq
      exact hz₂_comp (hcw2'.symm.trans (hcw_eq.symm.trans hcw1'))
    let h₀ : V → ℕ := fun x ↦ if ∃ m < s, x = Q.getVert (k + 1 + 2 * m) then 1 else 0
    let h : V → ℕ := Function.update h₀ l k
    have hl_ne_Q : ∀ m < s, l ≠ Q.getVert (k + 1 + 2 * m) := fun m hm heq ↦ by
      have h0 : Q.getVert 0 = l := by simp
      have hinj := hQ_path.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h0.trans heq)
      omega
    have hh_l : h l = k := Function.update_self l k h₀
    have hh_m : ∀ m < s, h (Q.getVert (k + 1 + 2 * m)) = 1 := fun m hm ↦ by
      dsimp only [h]; rw [Function.update_of_ne (hl_ne_Q m hm).symm]
      dsimp only [h₀]; split_ifs with hcond
      · rfl
      · exact absurd ⟨m, hm, rfl⟩ hcond
    have hh_pos_iff : ∀ x, x ∈ posSet h ↔
        x = l ∨ ∃ m < s, x = Q.getVert (k + 1 + 2 * m) := fun x ↦ by
      rw [mem_posSet_iff]; dsimp only [h, h₀]
      by_cases hxl : x = l
      · rw [hxl, Function.update_self]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by omega⟩
      · rw [Function.update_of_ne hxl]
        split_ifs with hxm
        · exact ⟨fun _ ↦ Or.inr hxm, fun _ ↦ by omega⟩
        · exact ⟨fun h0 ↦ by omega,
            fun hex ↦ hex.elim (fun h1 ↦ absurd h1 hxl) (fun h2 ↦ absurd h2 hxm)⟩
    have hh_bc : IsBroadcast T h := fun x ↦ by
      rcases (Classical.em (x ∈ posSet h)) with hx | hx
      · rcases (hh_pos_iff x).mp hx with hxl | ⟨m, hm, hxm⟩
        · rw [hxl, hh_l]; exact (Nat.cast_le.mpr le_rfl).trans (dist_le_compEccent hT_conn)
        · rw [hxm, hh_m m hm]
          exact (Nat.cast_le.mpr le_rfl).trans (one_le_compEccent_of_connected hT_conn _)
      · have hx0 : h x = 0 := by rw [mem_posSet_iff, not_lt, Nat.le_zero] at hx; exact hx
        rw [hx0]; exact bot_le
    have hh_bn : IsBnIndep T h := by
      refine isBnIndep_iff.mpr ⟨hh_bc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
      have hstep : ∀ {m : ℕ} (hm : m < s),
          x ∈ fNeighborhood T h l → x ∈ fNeighborhood T h (Q.getVert (k + 1 + 2 * m)) →
          x ∈ fBoundary T h l ∩ fBoundary T h (Q.getVert (k + 1 + 2 * m)) :=
        fun {m} hm hxl' hxb' ↦ by
          have hdx_l : T.dist l x ≤ k := by
            simpa [mem_fNeighborhood_iff_dist hT_conn, hh_l] using hxl'
          have hdx_b : T.dist (Q.getVert (k + 1 + 2 * m)) x ≤ 1 := by
            simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m m hm] using hxb'
          have hdl_b : T.dist l (Q.getVert (k + 1 + 2 * m)) = k + 1 + 2 * m := by
            simpa [Q] using IsTree.dist_getVert_of_isPath hT hQ_path
              (by omega : k + 1 + 2 * m ≤ Q.length)
          have htri : T.dist l (Q.getVert (k + 1 + 2 * m)) ≤
              T.dist l x + T.dist x (Q.getVert (k + 1 + 2 * m)) := hT_conn.dist_triangle
          rw [SimpleGraph.dist_comm (u := x)] at htri
          have hdl_eq : T.dist l x = k := by omega
          have hdb_eq : T.dist (Q.getVert (k + 1 + 2 * m)) x = 1 := by
            by_contra hne1
            have hxeq := eq_of_dist_eq_zero hT_conn
              (by omega : T.dist (Q.getVert (k + 1 + 2 * m)) x = 0)
            rw [← hxeq, hdl_b] at hdl_eq; omega
          exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_l]; exact hdl_eq),
            (mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_m m hm]; exact hdb_eq)⟩
      rcases (hh_pos_iff a).mp ha with hal | ⟨ma, hma, ham⟩
      · rcases (hh_pos_iff b).mp hb with hbl | ⟨mb, hmb, hbm⟩
        · exact absurd (hal.trans hbl.symm) hab
        · rw [hal] at hxa ⊢; rw [hbm] at hxb ⊢; exact hstep hmb hxa hxb
      · rcases (hh_pos_iff b).mp hb with hbl | ⟨mb, hmb, hbm⟩
        · rw [ham] at hxa ⊢; rw [hbl] at hxb ⊢
          have hsym := hstep hma hxb hxa; exact ⟨hsym.2, hsym.1⟩
        · rw [ham] at hab hxa ⊢; rw [hbm] at hab hxb ⊢
          have hmne : ma ≠ mb := fun heq ↦ hab (by rw [heq])
          have hd_ab : T.dist (Q.getVert (k + 1 + 2 * ma)) (Q.getVert (k + 1 + 2 * mb)) =
              Int.natAbs ((k + 1 + 2 * ma : ℤ) - (k + 1 + 2 * mb)) :=
            dist_getVert_getVert_of_isPath hT hQ_path (by omega) (by omega)
          have hd_ax : T.dist (Q.getVert (k + 1 + 2 * ma)) x ≤ 1 := by
            simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m ma hma] using hxa
          have hd_bx : T.dist (Q.getVert (k + 1 + 2 * mb)) x ≤ 1 := by
            simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m mb hmb] using hxb
          have htri : T.dist (Q.getVert (k + 1 + 2 * ma)) (Q.getVert (k + 1 + 2 * mb)) ≤
              T.dist (Q.getVert (k + 1 + 2 * ma)) x + T.dist x (Q.getVert (k + 1 + 2 * mb)) :=
            hT_conn.dist_triangle
          rw [SimpleGraph.dist_comm (u := x), hd_ab] at htri
          exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_m ma hma]; omega),
            (mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_m mb hmb]; omega)⟩
    have hsub : ∀ a ∈ posSet h, fNeighborhood T h a ⊆ fNeighborhood T f v := fun a ha x hx ↦ by
      rcases (hh_pos_iff a).mp ha with hal | ⟨m, hm, ham⟩
      · rw [hal] at hx
        have hdx_l : T.dist l x ≤ k := by simpa [mem_fNeighborhood_iff_dist hT_conn, hh_l] using hx
        rw [mem_fNeighborhood_iff_dist hT_conn]
        by_contra hgt; push Not at hgt
        obtain ⟨q, hq⟩ := hT_conn.exists_isPath l x
        obtain ⟨i, hil, hzi, hz'i⟩ := exists_boundary_step_of_isPath hT hq hd_le hgt
        have hzi_B : q.getVert i ∈ B_out := ⟨(mem_fBoundary_iff_dist hT_conn).mpr hzi,
          q.getVert (i + 1), q.adj_getVert_succ hil, fun hm' ↦ by
            rw [mem_fNeighborhood_iff_dist hT_conn] at hm'; omega⟩
        have hdz_l : T.dist l (q.getVert i) = i := IsTree.dist_getVert_of_isPath hT hq hil.le
        have hql : q.length = T.dist l x := (hT.dist_eq_length_of_isPath hq).symm
        have hmin := hz₀_min (q.getVert i) (Set.mem_toFinset.mpr hzi_B)
        omega
      · rw [ham] at hx
        have hdx_m : T.dist (Q.getVert (k + 1 + 2 * m)) x ≤ 1 := by
          simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m m hm] using hx
        have hdv_m : T.dist v (Q.getVert (k + 1 + 2 * m)) =
            Int.natAbs ((d : ℤ) - (k + 1 + 2 * m)) := by
          have := dist_append_reverse_getVert hT hp_l hp_2
            (by omega : k + 1 + 2 * m ≤ p_l.length + p_2.length)
          simpa [Q, hpl_len] using this
        have htri : T.dist v x ≤
            T.dist v (Q.getVert (k + 1 + 2 * m)) + T.dist (Q.getVert (k + 1 + 2 * m)) x :=
          hT_conn.dist_triangle
        rw [mem_fNeighborhood_iff_dist hT_conn]; omega
    have hg_bn := localReplacement_isBnIndep hT_conn hf.1 (mem_posSet_iff.mpr hr_pos) hh_bn hsub
    have hzero : ∀ x, x ∉ fNeighborhood T f v → h x = 0 := fun x hx ↦ by
      by_contra hne; exact hx (hsub x (Nat.pos_of_ne_zero hne) (mem_fNeighborhood_self T h x))
    have hwt := localReplacement_broadcastWeight hf.1 (mem_posSet_iff.mpr hr_pos) hzero
    have hwt_h0 : broadcastWeight h₀ = s := by
      refine broadcastWeight_eq_card_of_one (g := fun m ↦ Q.getVert (k + 1 + 2 * m))
        (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) fun x ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
        have := hQ_path.getVert_injOn (by simp [show k + 1 + 2 * m₁ ≤ Q.length by omega])
          (by simp [show k + 1 + 2 * m₂ ≤ Q.length by omega]) heq
        omega
      · dsimp only [h₀]; constructor
        · split_ifs with hxm
          · exact ⟨fun _ ↦ hxm, fun _ ↦ by omega⟩
          · exact ⟨fun h0 ↦ by omega, fun hxm' ↦ absurd hxm' hxm⟩
        · intro m hm heq; rw [heq]; split_ifs with hxm
          · rfl
          · exact absurd ⟨m, hm, rfl⟩ hxm
    have hh0_l : h₀ l = 0 := by
      dsimp only [h₀]; split_ifs with hex
      · exact absurd hex.choose_spec.2 (hl_ne_Q _ hex.choose_spec.1)
      · rfl
    have hwt_h : broadcastWeight h = k + s := by
      have hupd := broadcastWeight_update_add h₀ l k
      change broadcastWeight h + h₀ l = broadcastWeight h₀ + k at hupd
      rw [hh0_l, hwt_h0] at hupd; omega
    have hle := hg_bn.broadcastWeight_le; rw [← hf.2] at hle; omega

/-- Every finite tree admits an `α_bn`-broadcast such that all vertices broadcasting with strength
strictly greater than `1` are leaves. -/
theorem IsTree.exists_isAlphaBnBroadcast_gtOneSet_subset_leafSet [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∃ f, IsAlphaBnBroadcast T f ∧ gtOneSet f ⊆ T.leafSet := by
  classical
  let S : Set ℕ := {k | ∃ f, IsAlphaBnBroadcast T f ∧ (gtOneSet f \ T.leafSet).ncard = k}
  have hSne : S.Nonempty := let ⟨f, hf⟩ := exists_isAlphaBnBroadcast T; ⟨_, f, hf, rfl⟩
  obtain ⟨f, hf, hmin⟩ := Nat.sInf_mem hSne
  by_cases hsub : gtOneSet f ⊆ T.leafSet
  · exact ⟨f, hf, hsub⟩
  · exfalso
    obtain ⟨v, hv_gt, hv_nl⟩ := Set.not_subset.mp hsub
    let r := f v
    have hr2 : 2 ≤ r := mem_gtOneSet_iff.mp hv_gt
    have hT_conn := hT.connected
    have : Nontrivial V := by
      have hle : (2 : ℕ∞) ≤ compEccent T v :=
        (Nat.cast_le.mpr hr2).trans (isBroadcast_iff.mp hf.1.1 v)
      by_contra hss; rw [not_nontrivial_iff_subsingleton] at hss
      have h0 : compEccent T v = 0 := by
        rw [compEccent_def]
        refine le_antisymm (iSup_le fun ⟨w, _⟩ ↦ ?_) bot_le
        simp only [Subsingleton.elim v w, edist_self, le_refl]
      rw [h0] at hle; exact absurd hle (by decide)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := (T.isNonLeaf_iff_not_isLeaf hT_conn).mpr hv_nl
    let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v
    let C₁ := e ⟨u₁, hu₁⟩
    let C₂ := e ⟨u₂, hu₂⟩
    have hC12 : C₁ ≠ C₂ := e.injective.ne fun h ↦ hu12 (congrArg Subtype.val h)
    obtain ⟨y₁, hy₁_leaf⟩ := exists_isLeaf_in_component hT v C₁
    obtain ⟨y₂, hy₂_leaf⟩ := exists_isLeaf_in_component hT v C₂
    have hy₁_dist : r + 1 ≤ T.dist v y₁.1.1 := by
      have hnh := hf.not_hears_of_isLeaf_of_not_isLeaf hT hy₁_leaf hv_nl
      rw [hears_iff_dist_of_connected hT_conn, SimpleGraph.dist_comm] at hnh
      push Not at hnh; exact hnh (by omega)
    have hy₂_dist : r + 1 ≤ T.dist v y₂.1.1 := by
      have hnh := hf.not_hears_of_isLeaf_of_not_isLeaf hT hy₂_leaf hv_nl
      rw [hears_iff_dist_of_connected hT_conn, SimpleGraph.dist_comm] at hnh
      push Not at hnh; exact hnh (by omega)
    obtain ⟨p₁, hp₁⟩ := hT_conn.exists_isPath v y₁.1.1
    obtain ⟨p₂, hp₂⟩ := hT_conn.exists_isPath v y₂.1.1
    have hp1_len : r + 1 ≤ p₁.length := by rwa [hT.dist_eq_length_of_isPath hp₁] at hy₁_dist
    have hp2_len : r + 1 ≤ p₂.length := by rwa [hT.dist_eq_length_of_isPath hp₂] at hy₂_dist
    let q₁ := p₁.take (r - 1)
    let q₂ := p₂.take (r - 1)
    have hq1_len : q₁.length = r - 1 := by simp [q₁]; omega
    have hq2_len : q₂.length = r - 1 := by simp [q₂]; omega
    let Q := q₁.reverse.append q₂
    have hQ_len : Q.length = 2 * r - 2 := by
      dsimp only [Q]; rw [Walk.length_append, Walk.length_reverse, hq1_len, hq2_len]; omega
    have hQ_path : Q.IsPath := isPath_append_of_mem_inter_eq (hp₁.take (r - 1)).reverse
      (hp₂.take (r - 1)) fun w hw₁ hw₂ ↦ by
        by_contra hwv
        rw [Walk.support_reverse, List.mem_reverse] at hw₁
        have hw_p1 := (p₁.isSubwalk_take (r - 1)).support_subset hw₁
        have hw_p2 := (p₂.isSubwalk_take (r - 1)).support_subset hw₂
        obtain ⟨i₁, hwi₁, hi₁⟩ := Walk.mem_support_iff_exists_getVert.mp hw_p1
        obtain ⟨i₂, hwi₂, hi₂⟩ := Walk.mem_support_iff_exists_getVert.mp hw_p2
        have hi1_pos : 1 ≤ i₁ := Nat.pos_of_ne_zero fun h ↦
          hwv (by rw [← hwi₁, h, Walk.getVert_zero])
        have hi2_pos : 1 ≤ i₂ := Nat.pos_of_ne_zero fun h ↦
          hwv (by rw [← hwi₂, h, Walk.getVert_zero])
        obtain ⟨hw1_ne, _, hcw1⟩ := mem_supp_complComp_of_isPath hp₁ hi1_pos hi₁
        obtain ⟨hw2_ne, _, hcw2⟩ := mem_supp_complComp_of_isPath hp₂ hi2_pos hi₂
        have hw_eq : (⟨p₁.getVert i₁, Set.mem_compl_singleton_iff.mpr hw1_ne⟩ : ↥({v}ᶜ : Set V)) =
            ⟨p₂.getVert i₂, Set.mem_compl_singleton_iff.mpr hw2_ne⟩ :=
          Subtype.ext (hwi₁.trans hwi₂.symm)
        have hcw_eq := congrArg (T.induce ({v}ᶜ : Set V)).connectedComponentMk hw_eq
        have hy1_C1 := (ConnectedComponent.mem_supp_iff C₁ y₁.1).mp y₁.2
        have hy2_C2 := (ConnectedComponent.mem_supp_iff C₂ y₂.1).mp y₂.2
        exact hC12 (hy1_C1.symm.trans (hcw1.symm.trans (hcw_eq.trans (hcw2.trans hy2_C2))))
    let h : V → ℕ := fun x ↦ if ∃ m < r, x = Q.getVert (2 * m) then 1 else 0
    have hh_m : ∀ m < r, h (Q.getVert (2 * m)) = 1 := fun m hm ↦ by
      dsimp only [h]; split_ifs with hcond
      · rfl
      · exact absurd ⟨m, hm, rfl⟩ hcond
    have hh_pos_iff : ∀ x, x ∈ posSet h ↔ ∃ m < r, x = Q.getVert (2 * m) := fun x ↦ by
      rw [mem_posSet_iff]; dsimp only [h]; split_ifs with hxm
      · exact ⟨fun _ ↦ hxm, fun _ ↦ by omega⟩
      · exact ⟨fun h0 ↦ by omega, fun hxm' ↦ absurd hxm' hxm⟩
    have hh_bc : IsBroadcast T h := isBroadcast_of_le_one_of_connected hT_conn fun x ↦ by
      dsimp only [h]; split_ifs <;> omega
    have hh_bn : IsBnIndep T h := by
      refine isBnIndep_iff.mpr ⟨hh_bc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
      obtain ⟨ma, hma, ham⟩ := (hh_pos_iff a).mp ha
      obtain ⟨mb, hmb, hbm⟩ := (hh_pos_iff b).mp hb
      rw [ham] at hab hxa ⊢; rw [hbm] at hab hxb ⊢
      have hmne : ma ≠ mb := fun heq ↦ hab (by rw [heq])
      have hd_ab : T.dist (Q.getVert (2 * ma)) (Q.getVert (2 * mb)) =
          Int.natAbs ((2 * ma : ℤ) - 2 * mb) :=
        dist_getVert_getVert_of_isPath hT hQ_path (by omega) (by omega)
      have hd_ax : T.dist (Q.getVert (2 * ma)) x ≤ 1 := by
        simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m ma hma] using hxa
      have hd_bx : T.dist (Q.getVert (2 * mb)) x ≤ 1 := by
        simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m mb hmb] using hxb
      have htri : T.dist (Q.getVert (2 * ma)) (Q.getVert (2 * mb)) ≤
          T.dist (Q.getVert (2 * ma)) x + T.dist x (Q.getVert (2 * mb)) := hT_conn.dist_triangle
      rw [SimpleGraph.dist_comm (u := x), hd_ab] at htri
      exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_m ma hma]; omega),
        (mem_fBoundary_iff_dist hT_conn).mpr (by rw [hh_m mb hmb]; omega)⟩
    have hsub_N : ∀ a ∈ posSet h, fNeighborhood T h a ⊆ fNeighborhood T f v := fun a ha x hx ↦ by
      obtain ⟨m, hm, ham⟩ := (hh_pos_iff a).mp ha
      rw [ham] at hx
      have hdx_m : T.dist (Q.getVert (2 * m)) x ≤ 1 := by
        simpa [mem_fNeighborhood_iff_dist hT_conn, hh_m m hm] using hx
      have hdv_m : T.dist v (Q.getVert (2 * m)) = Int.natAbs ((r - 1 : ℤ) - 2 * m) := by
        have hlen1 : q₁.length = r - 1 := hq1_len
        have h1 := dist_append_reverse_getVert hT (hp₁.take (r - 1)) (hp₂.take (r - 1))
          (by change 2 * m ≤ q₁.length + q₂.length; omega)
        change T.dist v (Q.getVert (2 * m)) = Int.natAbs ((q₁.length : ℤ) - 2 * m) at h1
        rw [hlen1, show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] at h1
        exact h1
      have htri : T.dist v x ≤
          T.dist v (Q.getVert (2 * m)) + T.dist (Q.getVert (2 * m)) x := hT_conn.dist_triangle
      rw [mem_fNeighborhood_iff_dist hT_conn]; omega
    let g := localReplacement T f v h
    have hg_bn := localReplacement_isBnIndep hT_conn hf.1 (mem_posSet_iff.mpr (by omega))
      hh_bn hsub_N
    have hzero : ∀ x, x ∉ fNeighborhood T f v → h x = 0 := fun x hx ↦ by
      by_contra hne; exact hx (hsub_N x (Nat.pos_of_ne_zero hne) (mem_fNeighborhood_self T h x))
    have hwt := localReplacement_broadcastWeight hf.1 (mem_posSet_iff.mpr (by omega)) hzero
    have hwt_h : broadcastWeight h = r := by
      refine broadcastWeight_eq_card_of_one (g := fun m ↦ Q.getVert (2 * m))
        (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) fun x ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
        have := hQ_path.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) heq
        omega
      · exact ⟨hh_pos_iff x, fun m hm heq ↦ heq ▸ hh_m m hm⟩
    have hg_alpha : IsAlphaBnBroadcast T g := isAlphaBnBroadcast_iff.mpr ⟨hg_bn, by
      change broadcastWeight g + r = broadcastWeight f + broadcastWeight h at hwt
      rw [hwt_h] at hwt; rw [← hf.2]; omega⟩
    have hssub : gtOneSet g \ T.leafSet ⊂ gtOneSet f \ T.leafSet := by
      refine ⟨fun x ⟨hx_gt, hx_nl⟩ ↦ ⟨?_, hx_nl⟩, fun hmem ↦ ?_⟩
      · rw [mem_gtOneSet_iff] at hx_gt ⊢
        have hx_notN : x ∉ fNeighborhood T f v := fun hxN ↦ by
          dsimp only [g] at hx_gt
          rw [localReplacement_apply_of_mem hxN] at hx_gt
          have h1 : h x ≤ 1 := by dsimp only [h]; split_ifs <;> omega
          omega
        dsimp only [g] at hx_gt
        rwa [localReplacement_apply_of_notMem hx_notN] at hx_gt
      · have hv_g : v ∈ gtOneSet g := (hmem ⟨hv_gt, hv_nl⟩).1
        rw [mem_gtOneSet_iff] at hv_g
        dsimp only [g] at hv_g
        rw [localReplacement_apply_of_mem (mem_fNeighborhood_self T f v)] at hv_g
        have h1 : h v ≤ 1 := by dsimp only [h]; split_ifs <;> omega
        omega
    have hlt_card : (gtOneSet g \ T.leafSet).ncard < (gtOneSet f \ T.leafSet).ncard :=
      Set.ncard_lt_ncard hssub (Set.toFinite _)
    have hm_S : (gtOneSet g \ T.leafSet).ncard ∈ S := ⟨g, hg_alpha, rfl⟩
    have := Nat.sInf_le hm_S
    omega

end LeafAndNonLeaf

/-! ### 3. Diameter Bound and Broadcasting Vertex Count -/

section DiamAndPosCard

variable {V : Type*}

/-- Every finite tree with at least one branch vertex satisfies `T.diam < α_bn(T)`. -/
theorem IsTree.diam_lt_bnIndepBroadcastNum_of_one_le_branchNum [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) : T.diam < bnIndepBroadcastNum T := by
  classical
  have hT_conn := hT.connected
  have : Nonempty V := hT_conn.nonempty
  obtain ⟨b, hb_mem⟩ := (IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mpr hb
  obtain ⟨u, v, huv_dist⟩ := T.exists_dist_eq_diam
  obtain ⟨P, hP⟩ := hT_conn.exists_isPath u v
  obtain ⟨x, hx_not⟩ : ∃ x : V, x ∉ P.support := by
    by_cases hb_supp : b ∈ P.support
    · obtain ⟨w₁, w₂, w₃, h1, h2, h3, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hb_mem
      have h_in_P : ∀ {w : V}, T.Adj b w → w ∈ P.support →
          w = (P.takeUntil b hb_supp).reverse.snd ∨ w = (P.dropUntil b hb_supp).snd :=
        fun {w} hbw hw ↦ by
          have hw' : w ∈ ((P.takeUntil b hb_supp).append (P.dropUntil b hb_supp)).support := by
            rwa [P.take_spec hb_supp]
          rcases (Walk.mem_support_append_iff _ _).mp hw' with hw1 | hw2
          · exact Or.inl (hT.isAcyclic.eq_snd_of_adj_start (hP.takeUntil hb_supp).reverse hbw
              (by simpa [Walk.support_reverse] using hw1))
          · exact Or.inr (hT.isAcyclic.eq_snd_of_adj_start (hP.dropUntil hb_supp) hbw hw2)
      by_contra hnone; push Not at hnone
      rcases h_in_P h1 (hnone w₁) with hw1 | hw1 <;>
        rcases h_in_P h2 (hnone w₂) with hw2 | hw2 <;>
        rcases h_in_P h3 (hnone w₃) with hw3 | hw3 <;>
        first
        | exact h12 (hw1.trans hw2.symm)
        | exact h13 (hw1.trans hw3.symm)
        | exact h23 (hw2.trans hw3.symm)
    · exact ⟨b, hb_supp⟩
  obtain ⟨y, hy_mem, hy_min⟩ := P.support.toFinset.exists_min_image (T.dist x)
    ⟨u, List.mem_toFinset.mpr P.start_mem_support⟩
  have hy_supp : y ∈ P.support := List.mem_toFinset.mp hy_mem
  have hxy_ne : x ≠ y := fun h ↦ hx_not (h ▸ hy_supp)
  have hxy_pos : 1 ≤ T.dist x y := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hxy_ne)
  obtain ⟨q, hq⟩ := hT_conn.exists_isPath x y
  have hq_inter : ∀ w ∈ q.support, w ∈ P.support → w = y := fun w hwq hwP ↦ by
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hq hwq
    have hle := hy_min w (List.mem_toFinset.mpr hwP)
    exact eq_of_dist_eq_zero hT_conn (by omega)
  have hdist_xz : ∀ z ∈ P.support, T.dist x z = T.dist x y + T.dist y z := fun z hzP ↦ by
    have hz' : z ∈ ((P.takeUntil y hy_supp).append (P.dropUntil y hy_supp)).support := by
      rwa [P.take_spec hy_supp]
    have hr : ∃ r : T.Walk y z, r.IsPath ∧ r.support ⊆ P.support := by
      rcases (Walk.mem_support_append_iff _ _).mp hz' with hz1 | hz2
      · have hz1' : z ∈ (P.takeUntil y hy_supp).reverse.support := by
          simpa [Walk.support_reverse] using hz1
        refine ⟨(P.takeUntil y hy_supp).reverse.takeUntil z hz1',
          (hP.takeUntil hy_supp).reverse.takeUntil hz1', fun a ha ↦ ?_⟩
        have ha' := (P.takeUntil y hy_supp).reverse.support_takeUntil_subset_support hz1' ha
        rw [Walk.support_reverse, List.mem_reverse] at ha'
        exact P.support_takeUntil_subset_support hy_supp ha'
      · refine ⟨(P.dropUntil y hy_supp).takeUntil z hz2,
          (hP.dropUntil hy_supp).takeUntil hz2, fun a ha ↦ ?_⟩
        exact P.support_dropUntil_subset_support hy_supp
          ((P.dropUntil y hy_supp).support_takeUntil_subset_support hz2 ha)
    obtain ⟨r, hr, hr_sub⟩ := hr
    have hqr : (q.append r).IsPath := isPath_append_of_mem_inter_eq hq hr
      fun a haq har ↦ hq_inter a haq (hr_sub har)
    rw [hT.dist_eq_length_of_isPath hqr, Walk.length_append,
      ← hT.dist_eq_length_of_isPath hq, ← hT.dist_eq_length_of_isPath hr]
  have hediam_ne : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT_conn
  have hyu : y ≠ u := fun h ↦ by
    have hdxv := hdist_xz v P.end_mem_support
    have hle := T.dist_le_diam hediam_ne (u := x) (v := v)
    rw [h, huv_dist] at hdxv; rw [h] at hxy_pos; omega
  have hyv : y ≠ v := fun h ↦ by
    have hdxu := hdist_xz u P.start_mem_support
    have hle := T.dist_le_diam hediam_ne (u := x) (v := u)
    rw [h, SimpleGraph.dist_comm (u := v) (v := u), huv_dist] at hdxu
    rw [h] at hxy_pos; omega
  have huv_ne : u ≠ v := fun h ↦ by
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hP hy_supp
    have h1 := hT_conn.pos_dist_of_ne hyu.symm
    have h2 := hT_conn.pos_dist_of_ne hyv
    rw [h, SimpleGraph.dist_self] at hadd; omega
  have hxu_ne : x ≠ u := fun h ↦ hx_not (h ▸ P.start_mem_support)
  have hxv_ne : x ≠ v := fun h ↦ hx_not (h ▸ P.end_mem_support)
  let f : V → ℕ := fun z ↦
    if z = u then T.dist u y else if z = v then T.dist v y else if z = x then T.dist x y else 0
  have hf_u : f u = T.dist u y := by simp [f]
  have hf_v : f v = T.dist v y := by simp [f, huv_ne.symm]
  have hf_x : f x = T.dist x y := by simp [f, hxu_ne, hxv_ne]
  have hduv : T.dist u v = T.dist u y + T.dist v y := by
    have := IsTree.dist_add_dist_eq_of_mem_support hT hP hy_supp
    rw [SimpleGraph.dist_comm (u := y) (v := v)] at this; exact this.symm
  have hdux : T.dist u x = T.dist u y + T.dist x y := by
    rw [SimpleGraph.dist_comm (u := u) (v := x), hdist_xz u P.start_mem_support,
      SimpleGraph.dist_comm (u := y) (v := u), add_comm]
  have hdvx : T.dist v x = T.dist v y + T.dist x y := by
    rw [SimpleGraph.dist_comm (u := v) (v := x), hdist_xz v P.end_mem_support,
      SimpleGraph.dist_comm (u := y) (v := v), add_comm]
  have hf_bc : IsBroadcast T f := fun z ↦ by
    dsimp only [f]
    split_ifs with hzu hzv hzx
    · rw [hzu]; exact (Nat.cast_le.mpr (by omega : T.dist u y ≤ T.dist u v)).trans
        (dist_le_compEccent hT_conn)
    · rw [hzv]
      have hle : T.dist v y ≤ T.dist v u := by
        rw [SimpleGraph.dist_comm (u := v) (v := u)]; omega
      exact (Nat.cast_le.mpr hle).trans (dist_le_compEccent hT_conn)
    · rw [hzx]
      have hle : T.dist x y ≤ T.dist x u := by
        rw [SimpleGraph.dist_comm (u := x) (v := u)]; omega
      exact (Nat.cast_le.mpr hle).trans (dist_le_compEccent hT_conn)
    · exact bot_le
  have hf_bn : IsBnIndep T f := by
    refine isBnIndep_iff.mpr ⟨hf_bc, fun a ha b hb hab z ⟨hza, hzb⟩ ↦ ?_⟩
    have hpos_mem : ∀ {w : V}, w ∈ posSet f → w = u ∨ w = v ∨ w = x := fun {w} hw ↦ by
      rw [mem_posSet_iff] at hw; dsimp only [f] at hw
      split_ifs at hw with hwu hwv hwx
      · exact Or.inl hwu
      · exact Or.inr (Or.inl hwv)
      · exact Or.inr (Or.inr hwx)
      · omega
    have hpair_dist : ∀ {a₀ b₀ : V},
        (a₀ = u ∨ a₀ = v ∨ a₀ = x) → (b₀ = u ∨ b₀ = v ∨ b₀ = x) → a₀ ≠ b₀ →
        T.dist a₀ b₀ = f a₀ + f b₀ := fun ha₀ hb₀ hne ↦ by
      rcases ha₀ with rfl | rfl | rfl <;> rcases hb₀ with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hf_u, hf_v, hduv]
      · rw [hf_u, hf_x, hdux]
      · rw [hf_v, hf_u, SimpleGraph.dist_comm, hduv, add_comm]
      · exact absurd rfl hne
      · rw [hf_v, hf_x, hdvx]
      · rw [hf_x, hf_u, SimpleGraph.dist_comm, hdux, add_comm]
      · rw [hf_x, hf_v, SimpleGraph.dist_comm, hdvx, add_comm]
      · exact absurd rfl hne
    have hd_ab := hpair_dist (hpos_mem ha) (hpos_mem hb) hab
    have hdz_a : T.dist a z ≤ f a := (mem_fNeighborhood_iff_dist hT_conn).mp hza
    have hdz_b : T.dist b z ≤ f b := (mem_fNeighborhood_iff_dist hT_conn).mp hzb
    have htri : T.dist a b ≤ T.dist a z + T.dist z b := hT_conn.dist_triangle
    rw [SimpleGraph.dist_comm (u := z)] at htri
    exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by omega),
      (mem_fBoundary_iff_dist hT_conn).mpr (by omega)⟩
  have hwt_f : broadcastWeight f = T.diam + T.dist x y := by
    have hpos_eq : posFinset f = {u, v, x} := by
      ext z; rw [mem_posFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz; dsimp only [f] at hz
        split_ifs at hz with hzu hwv hzx
        · exact Or.inl hzu
        · exact Or.inr (Or.inl hwv)
        · exact Or.inr (Or.inr hzx)
        · omega
      · rintro (rfl | rfl | rfl)
        · rw [hf_u]; exact hT_conn.pos_dist_of_ne hyu.symm
        · rw [hf_v]; exact hT_conn.pos_dist_of_ne hyv.symm
        · rw [hf_x]; exact hxy_pos
    rw [broadcastWeight_eq_sum_posFinset, hpos_eq,
      Finset.sum_insert (by simp [huv_ne, hxu_ne.symm]),
      Finset.sum_insert (by simp [hxv_ne.symm]), Finset.sum_singleton,
      hf_u, hf_v, hf_x, ← add_assoc, ← hduv, huv_dist]
  have hle := hf_bn.broadcastWeight_le; omega

/-- Every `α_bn`-broadcast on a finite tree with at least one branch vertex has at least two
broadcasting vertices. -/
theorem IsAlphaBnBroadcast.two_le_card_posFinset_of_one_le_branchNum [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hb : 1 ≤ branchNum T) {f : V → ℕ}
    (hf : IsAlphaBnBroadcast T f) : 2 ≤ (posFinset f).card := by
  have hlt := IsTree.diam_lt_bnIndepBroadcastNum_of_one_le_branchNum hT hb
  rw [← hf.2] at hlt
  by_contra hle; push Not at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (posFinset f).card ≤ 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    have hwt := broadcastWeight_eq_sum_posFinset f; rw [h0, Finset.sum_empty] at hwt; omega
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    have hwt := broadcastWeight_eq_sum_posFinset f; rw [hv, Finset.sum_singleton] at hwt
    have hdiam := hf.1.1.le_diam_of_connected hT.connected v; omega

end DiamAndPosCard

/-! ### 4. Branch-Leaf Broadcast Values -/

section BranchLeaves

variable {V : Type*}

/-- If an `α_bn`-broadcast `f` on a finite tree has a leaf `l` dominating a branch vertex `w`,
then every attached leaf `l' ∈ branchLeaves T w` that does not hear `f` from `l` belongs to
`posSet f`, the `l'–w` path meets `fBoundary T f l` at some vertex `b`, and `f l' = T.dist b l'`. -/
theorem IsAlphaBnBroadcast.leaf_of_mem_branchLeaves [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) {l w l' : V}
    (hl : l ∈ T.leafSet) (hw : w ∈ T.branchVertexSet) (hd : Hears T f w l)
    (hl' : l' ∈ branchLeaves T w) (hnhear : ¬ Hears T f l' l) :
    l' ∈ posSet f ∧ ∃ b ∈ fBoundary T f l,
      (∃ p : T.Walk l' w, p.IsPath ∧ b ∈ p.support) ∧ f l' = T.dist b l' := by
  classical
  have hT_conn := hT.connected
  have hl_pos : l ∈ posSet f := hd.pos
  have hl_dist_w : T.dist l w ≤ f l := by
    rw [SimpleGraph.dist_comm]; exact ((hears_iff_dist_of_connected hT_conn).mp hd).2
  have hl_lt_l' : f l < T.dist l l' := by
    rw [hears_iff_dist_of_connected hT_conn, SimpleGraph.dist_comm] at hnhear
    push Not at hnhear; exact hnhear hl_pos
  have hl'_leaf : l' ∈ T.leafSet := hl'.1
  have hll' : l ≠ l' := fun h ↦ by rw [h, SimpleGraph.dist_self] at hl_lt_l'; omega
  have hw_nl : w ∉ T.leafSet := fun hm ↦
    (T.mem_branchVertexSet_iff.mp hw).not_isLeaf (T.mem_leafSet_iff.mp hm)
  have : Nontrivial V := ⟨⟨l, l', hll'⟩⟩
  obtain ⟨p, hp⟩ := hT_conn.exists_isPath w l'
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl' hp
  have hl_not_p : l ∉ p.support := fun hm ↦ by
    by_cases hlw : l = w
    · exact hw_nl (hlw ▸ hl)
    · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (hend.2.2 l hm hlw hll') hl
  obtain ⟨i, hi_lt, hbi, _⟩ := exists_boundary_step_of_isPath hT hp hl_dist_w (by omega)
  let b := p.getVert i
  have hb_supp : b ∈ p.support := p.getVert_mem_support i
  have hbi' : T.dist l b = f l := hbi
  have hb_bd : b ∈ fBoundary T f l := (mem_fBoundary_iff_dist hT_conn).mpr hbi'
  have hbl' : b ≠ l' := fun heq ↦ by
    have heq' : p.getVert i = p.getVert p.length := by simpa [b] using heq
    have := hp.getVert_injOn (by simp [hi_lt.le]) (by simp) heq'
    omega
  have hbl : b ≠ l := fun h ↦ hl_not_p (h ▸ hb_supp)
  have hb_not_pos : b ∉ posSet f := fun hb_pos ↦ by
    have hbd := (hf.1.2 b hb_pos l hl_pos hbl
      ⟨mem_fNeighborhood_self T f b, fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
    rw [mem_fBoundary_iff, T.edist_self] at hbd
    have hfb0 : f b = 0 := Nat.cast_eq_zero.mp hbd.symm
    rw [mem_posSet_iff] at hb_pos; omega
  have hdist_from_not_p : ∀ {y : V}, y ∉ p.support → ∀ {m : ℕ}, m ≤ p.length →
      T.dist y (p.getVert m) = T.dist y w + m := fun {y} hy_not {m} hm ↦ by
    obtain ⟨q, hq⟩ := hT_conn.exists_isPath y w
    have hq_inter := isPath_inter_endpath_eq_singleton hT hend hy_not hq
    let r := p.take m
    have hr_sub : r.support ⊆ p.support := (p.isSubwalk_take m).support_subset
    have hqr : (q.append r).IsPath :=
      isPath_append_of_mem_inter_eq hq (hp.take m) fun z hzq hzr ↦ hq_inter z hzq (hr_sub hzr)
    have hr_len : r.length = m := by rw [Walk.take_length, min_eq_left hm]
    rw [hT.dist_eq_length_of_isPath hqr, Walk.length_append, hr_len,
      ← hT.dist_eq_length_of_isPath hq]
  have hdom : IsDominatingBroadcast T f :=
    ((isMaximalBnIndep_iff_isDominating_and hT_conn hf.1).mp hf.isMaximalBnIndep).1
  obtain ⟨u, hu⟩ := hdom.hears l'
  have hu_pos : u ∈ posSet f := hu.pos
  have hu_leaf : u ∈ T.leafSet := by
    by_contra hu_nl; exact (hf.not_hears_of_isLeaf_of_not_isLeaf hT hl'_leaf hu_nl) hu
  have hul : u ≠ l := fun h ↦ hnhear (h ▸ hu)
  have hul' : u = l' := by
    by_contra hne
    have hu_not_p : u ∉ p.support := fun hm ↦ by
      by_cases huw : u = w
      · exact hw_nl (huw ▸ hu_leaf)
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (hend.2.2 u hm huw hne) hu_leaf
    have hdu_b := hdist_from_not_p hu_not_p hi_lt.le
    have hdu_l' : T.dist u l' = T.dist u w + p.length := by
      simpa using hdist_from_not_p hu_not_p le_rfl
    have hdu_l'_le : T.dist u l' ≤ f u := by
      rw [SimpleGraph.dist_comm]; exact ((hears_iff_dist_of_connected hT_conn).mp hu).2
    have hdb_lt : T.dist u b < f u := by change T.dist u (p.getVert i) < f u at *; omega
    have hbd := (hf.1.2 u hu_pos l hl_pos hul
      ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdb_lt.le,
       fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
    rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
  have hl'_pos : l' ∈ posSet f := hul' ▸ hu_pos
  have hfl'_le : f l' ≤ T.dist b l' := by
    by_contra hgt; push Not at hgt
    have hb_nl' : b ∈ fNeighborhood T f l' := by
      rw [mem_fNeighborhood_iff_dist hT_conn, SimpleGraph.dist_comm]; exact hgt.le
    have hbd := (hf.1.2 l' hl'_pos l hl_pos hll'.symm
      ⟨hb_nl', fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
    rw [mem_fBoundary_iff_dist hT_conn, SimpleGraph.dist_comm] at hbd; omega
  have hfl'_eq : f l' = T.dist b l' := by
    by_contra hne
    have hfl'_lt : f l' < T.dist b l' := lt_of_le_of_ne hfl'_le hne
    have hdb_l' : T.dist b l' = p.length - i := by
      have h := dist_getVert_getVert_of_isPath hT hp hi_lt.le le_rfl
      rw [Walk.getVert_length] at h; change T.dist b l' = _ at h; omega
    let S : Finset V := (Finset.Ioc i p.length).image p.getVert
    have hl'_S : l' ∈ S := Finset.mem_image.mpr
      ⟨p.length, Finset.mem_Ioc.mpr ⟨hi_lt, le_rfl⟩, Walk.getVert_length p⟩
    let g : V → ℕ := fun z ↦ if z ∈ S then (if z = l' then T.dist b l' else 0) else f z
    have hg_bc : IsBroadcast T g := fun z ↦ by
      dsimp only [g]
      split_ifs with hzS hzl'
      · rw [hzl']
        have hdll' : T.dist l' l = f l + T.dist b l' := by
          have h1 := hdist_from_not_p hl_not_p le_rfl
          have h2 := hdist_from_not_p hl_not_p hi_lt.le
          rw [Walk.getVert_length] at h1
          change T.dist l b = T.dist l w + i at h2
          rw [SimpleGraph.dist_comm]; omega
        exact (Nat.cast_le.mpr (by omega : T.dist b l' ≤ T.dist l' l)).trans
          (dist_le_compEccent hT_conn)
      · exact bot_le
      · exact hf.1.1 z
    have hg_bn : IsBnIndep T g := by
      refine isBnIndep_iff.mpr ⟨hg_bc, fun x hx y hy hxy z ⟨hzx, hzy⟩ ↦ ?_⟩
      have hcross : ∀ {y₀ : V}, y₀ ∉ S → y₀ ∈ posSet f →
          z ∈ fNeighborhood T g l' → z ∈ fNeighborhood T f y₀ →
          z ∈ fBoundary T g l' ∩ fBoundary T f y₀ := by
        intro y₀ hy₀_not hy₀_pos hzl' hzy₀
        have hgl' : g l' = T.dist b l' := by simp [g, hl'_S]
        have hdz_l' : T.dist l' z ≤ T.dist b l' := by
          simpa [mem_fNeighborhood_iff_dist hT_conn, hgl'] using hzl'
        have hdw_l' : T.dist b l' ≤ T.dist w l' := by
          have := IsTree.dist_add_dist_eq_of_mem_support hT hp hb_supp; omega
        have hz_p : z ∈ p.support := IsTree.mem_support_of_dist_le_endpath hT hl' hp
          (hdz_l'.trans hdw_l')
        obtain ⟨mz, hzmz, hmz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_p
        have hdz_l'_eq : T.dist l' z = p.length - mz := by
          have h := dist_getVert_getVert_of_isPath hT hp hmz_le le_rfl
          rw [Walk.getVert_length, hzmz, SimpleGraph.dist_comm] at h; omega
        have hmz_ge : i ≤ mz := by omega
        have hy₀_not_b : y₀ ≠ b := fun h ↦ hb_not_pos (h ▸ hy₀_pos)
        have hdy₀_z : T.dist y₀ z = T.dist y₀ b + T.dist b z := by
          have hdbz : T.dist b z = mz - i := by
            have h := dist_getVert_getVert_of_isPath hT hp hi_lt.le hmz_le
            rw [hzmz] at h; change T.dist b z = _ at h; omega
          by_cases hy₀_p : y₀ ∈ p.support
          · obtain ⟨my, hymy, hmy_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy₀_p
            have hmy_lt : my < i := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hy₀_not_b (by simpa [b] using hymy.symm)
              · exact hy₀_not (Finset.mem_image.mpr
                  ⟨my, Finset.mem_Ioc.mpr ⟨hgt, hmy_le⟩, hymy⟩)
            have hdyz : T.dist y₀ z = mz - my := by
              have h := dist_getVert_getVert_of_isPath hT hp hmy_le hmz_le
              rw [hymy, hzmz] at h; omega
            have hdyb : T.dist y₀ b = i - my := by
              have h := dist_getVert_getVert_of_isPath hT hp hmy_le hi_lt.le
              rw [hymy] at h; change T.dist y₀ b = _ at h; omega
            omega
          · have hdyz := hdist_from_not_p hy₀_p hmz_le
            have hdyb := hdist_from_not_p hy₀_p hi_lt.le
            rw [hzmz] at hdyz; change T.dist y₀ b = T.dist y₀ w + i at hdyb; omega
        have hdy₀_z_le : T.dist y₀ z ≤ f y₀ := (mem_fNeighborhood_iff_dist hT_conn).mp hzy₀
        by_cases hzb : z = b
        · have hdy₀_b : T.dist y₀ b = f y₀ := by
            by_cases hy₀l : y₀ = l
            · rw [hy₀l]; exact hbi'
            · exact (mem_fBoundary_iff_dist hT_conn).mp
                (hf.1.2 y₀ hy₀_pos l hl_pos hy₀l
                  ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr
                      (by rw [hzb] at hdy₀_z_le; exact hdy₀_z_le),
                   fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
          exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by rw [hzb, hgl', SimpleGraph.dist_comm]),
            (mem_fBoundary_iff_dist hT_conn).mpr (by rw [hzb]; exact hdy₀_b)⟩
        · exfalso
          have hdbz_pos : 1 ≤ T.dist b z :=
            Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne (Ne.symm hzb))
          have hy₀l : y₀ ≠ l := fun h ↦ by rw [h] at hdy₀_z hdy₀_z_le; omega
          have hbd := (hf.1.2 y₀ hy₀_pos l hl_pos hy₀l
            ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr (by omega),
             fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
          rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
      have h_eq_l' : ∀ {a₀ : V}, a₀ ∈ S → a₀ ∈ posSet g → a₀ = l' := fun {a₀} ha₀S ha₀_pos ↦ by
        by_contra hne_a
        have ha0 : g a₀ = 0 := by simp [g, ha₀S, hne_a]
        rw [mem_posSet_iff, ha0] at ha₀_pos; omega
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact absurd ((h_eq_l' hxS hx).trans (h_eq_l' hyS hy).symm) hxy
      · have hres := hcross hyS (by simpa [mem_posSet_iff, g, hyS] using hy)
          (h_eq_l' hxS hx ▸ hzx) (by simpa [mem_fNeighborhood_iff, g, hyS] using hzy)
        rw [h_eq_l' hxS hx]
        exact ⟨hres.1, by simpa [mem_fBoundary_iff, g, hyS] using hres.2⟩
      · have hres := hcross hxS (by simpa [mem_posSet_iff, g, hxS] using hx)
          (h_eq_l' hyS hy ▸ hzy) (by simpa [mem_fNeighborhood_iff, g, hxS] using hzx)
        rw [h_eq_l' hyS hy]
        exact ⟨by simpa [mem_fBoundary_iff, g, hxS] using hres.2, hres.1⟩
      · have hbd := hf.1.2 x (by simpa [mem_posSet_iff, g, hxS] using hx)
          y (by simpa [mem_posSet_iff, g, hyS] using hy) hxy
          ⟨by simpa [mem_fNeighborhood_iff, g, hxS] using hzx,
           by simpa [mem_fNeighborhood_iff, g, hyS] using hzy⟩
        simpa [mem_fBoundary_iff, g, hxS, hyS] using hbd
    let covIdx : V → Finset ℕ := fun x ↦
      (Finset.Ico i p.length).filter fun j ↦ CoversEdge T f x (p.getVert j) (p.getVert (j + 1))
    have hdisj_cov : (S : Set V).PairwiseDisjoint covIdx := fun x₁ _ x₂ _ hne ↦
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne (hf.1.eq_of_coversEdge (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2)
    have hcov_card_le : ∀ x ∈ S, (if x = l' then f x else 2 * f x) ≤ (covIdx x).card := by
      intro x hxS
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hxS
      rw [Finset.mem_Ioc] at hm
      by_cases hml : p.getVert m = l'
      · simp only [hml, ↓reduceIte]
        let J := Finset.Ico (p.length - f l') p.length
        have hJ_sub : J ⊆ covIdx l' := fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj.2⟩,
            p.adj_getVert_succ hj.2, hl'_pos, ?_, ?_, ?_⟩
          · rw [mem_fNeighborhood_iff_dist hT_conn, SimpleGraph.dist_comm]
            have h := dist_getVert_getVert_of_isPath hT hp hj.2.le le_rfl
            rw [Walk.getVert_length] at h; omega
          · rw [mem_fNeighborhood_iff_dist hT_conn, SimpleGraph.dist_comm]
            have h := dist_getVert_getVert_of_isPath hT hp (by omega : j + 1 ≤ p.length) le_rfl
            rw [Walk.getVert_length] at h; omega
          · rintro ⟨_, hbd⟩
            rw [mem_fBoundary_iff_dist hT_conn, SimpleGraph.dist_comm] at hbd
            have h := dist_getVert_getVert_of_isPath hT hp (by omega : j + 1 ≤ p.length) le_rfl
            rw [Walk.getVert_length] at h; omega
        have hJ_card : J.card = f l' := by rw [Nat.card_Ico]; omega
        exact hJ_card ▸ Finset.card_le_card hJ_sub
      · simp only [hml, ↓reduceIte]
        by_cases hfx0 : f (p.getVert m) = 0
        · simp [hfx0]
        · have hx_pos : p.getVert m ∈ posSet f := Nat.pos_of_ne_zero hfx0
          have hm_lt : m < p.length := lt_of_le_of_ne hm.2 fun hlen ↦
            hml (by rw [hlen, Walk.getVert_length])
          have hfx_le_b : f (p.getVert m) ≤ m - i := by
            have hxl : p.getVert m ≠ l := fun h ↦ hl_not_p (h ▸ p.getVert_mem_support m)
            have hnb : ¬ T.dist (p.getVert m) b < f (p.getVert m) := fun hlt ↦ by
              have hbd := (hf.1.2 (p.getVert m) hx_pos l hl_pos hxl
                ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hlt.le,
                 fBoundary_subset_fNeighborhood T f l hb_bd⟩).1
              rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
            have hdmb : T.dist (p.getVert m) b = m - i := by
              have h := dist_getVert_getVert_of_isPath hT hp hm.2 hi_lt.le
              change T.dist (p.getVert m) b = _ at h; omega
            omega
          have hfx_lt_l' : f (p.getVert m) < p.length - m := by
            have hm_pos : 0 < m := by omega
            have hxm_nl : p.getVert m ∉ T.leafSet := fun hleaf ↦ by
              have hdeg := hend.2.2 (p.getVert m) (p.getVert_mem_support m)
                (fun h ↦ by
                  have := hp.getVert_injOn (by simp [hm.2]) (by simp) (h.trans p.getVert_zero.symm)
                  omega)
                hml
              exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) hdeg hleaf
            have hnhear_x := hf.not_hears_of_isLeaf_of_not_isLeaf hT hl'_leaf hxm_nl
            rw [hears_iff_dist_of_connected hT_conn, SimpleGraph.dist_comm] at hnhear_x
            push Not at hnhear_x
            have hdm_l' : T.dist (p.getVert m) l' = p.length - m := by
              have h := dist_getVert_getVert_of_isPath hT hp hm.2 le_rfl
              rw [Walk.getVert_length] at h; omega
            have hlt := hnhear_x hx_pos; omega
          let J := Finset.Ico (m - f (p.getVert m)) (m + f (p.getVert m))
          have hJ_sub : J ⊆ covIdx (p.getVert m) := fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            have hj_lt : j < p.length := by omega
            have h1 := dist_getVert_getVert_of_isPath hT hp hm.2 hj_lt.le
            have h2 := dist_getVert_getVert_of_isPath hT hp hm.2 (by omega : j + 1 ≤ p.length)
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj_lt⟩,
              p.adj_getVert_succ hj_lt, hx_pos, ?_, ?_, ?_⟩
            · rw [mem_fNeighborhood_iff_dist hT_conn]; omega
            · rw [mem_fNeighborhood_iff_dist hT_conn]; omega
            · rintro ⟨hbd1, hbd2⟩; rw [mem_fBoundary_iff_dist hT_conn] at hbd1 hbd2; omega
          have hJ_card : J.card = 2 * f (p.getVert m) := by rw [Nat.card_Ico]; omega
          exact hJ_card ▸ Finset.card_le_card hJ_sub
    have hsum_bd : ∑ x ∈ S, (if x = l' then f x else 2 * f x) ≤ T.dist b l' := calc
      ∑ x ∈ S, (if x = l' then f x else 2 * f x) ≤ ∑ x ∈ S, (covIdx x).card :=
        Finset.sum_le_sum hcov_card_le
      _ = (S.biUnion covIdx).card := (Finset.card_biUnion hdisj_cov).symm
      _ ≤ (Finset.Ico i p.length).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      _ = T.dist b l' := by rw [Nat.card_Ico, hdb_l']
    have hsum_lt : ∑ x ∈ S, f x < ∑ x ∈ S, g x := by
      have hsum_g : ∑ x ∈ S, g x = T.dist b l' := by
        rw [Finset.sum_eq_single_of_mem l' hl'_S]
        · simp [g, hl'_S]
        · intro x hx hne; simp [g, hx, hne]
      have hle_pt : ∀ x ∈ S, f x ≤ if x = l' then f x else 2 * f x := fun _ _ ↦ by
        split_ifs <;> omega
      have hle_sum : ∑ x ∈ S, f x ≤ T.dist b l' := (Finset.sum_le_sum hle_pt).trans hsum_bd
      rw [hsum_g]; refine lt_of_le_of_ne hle_sum fun heq ↦ ?_
      have hall0 : ∀ x ∈ S, x ≠ l' → f x = 0 := fun x hx hne ↦ by
        have h_eq := (Finset.sum_eq_sum_iff_of_le hle_pt).mp
          (le_antisymm (Finset.sum_le_sum hle_pt) (heq.symm ▸ hsum_bd)) x hx
        simp only [hne, ↓reduceIte] at h_eq; omega
      have hsum_f_eq : ∑ x ∈ S, f x = f l' :=
        Finset.sum_eq_single_of_mem l' hl'_S fun x hx hne ↦ hall0 x hx hne
      omega
    have hwt_lt : broadcastWeight f < broadcastWeight g := by
      rw [broadcastWeight_def, broadcastWeight_def, ← Finset.sum_sdiff (Finset.subset_univ S),
        ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hrest : ∑ x ∈ Finset.univ \ S, g x = ∑ x ∈ Finset.univ \ S, f x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [g, (Finset.mem_sdiff.mp hx).2]
      rw [hrest]; exact Nat.add_lt_add_left hsum_lt _
    have hwt_le := hg_bn.broadcastWeight_le; rw [hf.2] at hwt_lt; omega
  exact ⟨hl'_pos, b, hb_bd, ⟨p.reverse, hp.reverse, by simpa [Walk.support_reverse] using hb_supp⟩,
    hfl'_eq⟩

end BranchLeaves

end Papers.arxiv_2105_02312
