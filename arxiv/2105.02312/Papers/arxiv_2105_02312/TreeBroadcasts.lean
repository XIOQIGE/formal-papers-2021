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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Papers.arxiv_2105_02312.Endpaths
import Papers.arxiv_2105_02312.Maximality
import Papers.arxiv_2105_02312.TreeLemmas

/-!
# Branch-Overdomination Dichotomy and Upper Bound for Trees

Existence of an `α_bn`-broadcast on a finite tree with at least two branch vertices that minimizes
the number of overdominated branch vertices and satisfies the branch-overdomination boundary
dichotomy, together with the general tree upper bound `α_bn(T) ≤ n - b(T) + ρ(T)`.

## Main declarations

- `overdominatedBranchFinset` (with `overdominatedBranchFinset_def` and
  `mem_overdominatedBranchFinset`): finite set of branch vertices overdominated by some vertex.
- `notMem_branchSubtreeVerts_sdiff_of_notMem_leaf_notMem_extDegTwo`: non-leaf vertices outside
  exterior degree-`2` vertices lie outside `V(T_b) \ {b}`.
- `IsTree.exists_isAlphaBnBroadcast_branch_cases`: branch-overdomination dichotomy for a minimal
  `α_bn(T)`-broadcast whose values exceeding `1` are supported on leaves.
- `IsTree.bnIndepBroadcastNum_le_card_sub_branchNum_add_rhoNum`: upper bound
  `bnIndepBroadcastNum T ≤ Fintype.card V - branchNum T + rhoNum T` for every finite tree `T`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 3 (`Lemma 3.6`) and Section 2 (`Theorem 2.2`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Overdominated Branch Vertices and Endpath Non-Membership -/

section PublicAPI

variable {V : Type*}

/-- The finite set of branch vertices of `T` that are overdominated by some vertex under `f`. -/
noncomputable def overdominatedBranchFinset [Fintype V] (T : SimpleGraph V) (f : V → ℕ) :
    Finset V := by
  classical exact T.branchVertexFinset.filter fun b ↦ ∃ u, Overdominates T f u b

lemma overdominatedBranchFinset_def [Fintype V] (T : SimpleGraph V) (f : V → ℕ) :
    overdominatedBranchFinset T f = by
      classical exact T.branchVertexFinset.filter fun b ↦ ∃ u, Overdominates T f u b := rfl

@[simp, grind =] lemma mem_overdominatedBranchFinset [Fintype V] {T : SimpleGraph V}
    {f : V → ℕ} {b : V} :
    b ∈ overdominatedBranchFinset T f ↔ b ∈ T.branchVertexSet ∧ ∃ u, Overdominates T f u b := by
  classical simp [overdominatedBranchFinset_def]

/-- Any vertex that is neither a leaf nor an exterior degree-`2` vertex lies outside
`branchSubtreeVerts T b \ {b}` for every vertex `b`. -/
theorem notMem_branchSubtreeVerts_sdiff_of_notMem_leaf_notMem_extDegTwo {T : SimpleGraph V}
    (hT : T.IsTree) {b v : V} (hnl : v ∉ T.leafSet) (hne : v ∉ extDegTwoSet T) :
    v ∉ branchSubtreeVerts T b \ {b} := by
  rintro ⟨hv_sub, hvb⟩
  obtain ⟨l, hl, p, hp, hvp⟩ := (mem_branchSubtreeVerts_iff.mp hv_sub).resolve_left hvb
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
  by_cases hvl : v = l
  · exact hnl (hvl ▸ hl.1)
  · exact hne (mem_extDegTwoSet_iff.mpr ⟨(isEndpath_iff.mp hend).2.2 v hvp hvb hvl,
      b, l, p, hend, hvp⟩)

end PublicAPI

/-! ### 2. Tree Distance, Path, and Component Helpers -/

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
  rw [(hG u v).coe_dist_eq_edist]; exact edist_le_compEccent_of_reachable (hG u v)

private lemma eq_of_dist_eq_zero {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (h : G.dist u v = 0) : u = v := by
  by_contra hne; have := hG.pos_dist_of_ne hne; omega

private lemma notMem_leafSet_of_mem_branchVertexSet {T : SimpleGraph V} {w : V}
    (hw : w ∈ T.branchVertexSet) : w ∉ T.leafSet := fun hl ↦
  (T.mem_branchVertexSet_iff.mp hw).not_isLeaf (T.mem_leafSet_iff.mp hl)

private lemma isPath_append_of_mem_inter_eq {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
  subst hxy
  have hxq : x ∈ q.support := Walk.cons_tail_support q ▸ List.mem_cons_of_mem v hy₂
  have hxv : x = v := hinter x hx₁ hxq
  have hnd := hq.support_nodup; rw [← Walk.cons_tail_support q, List.nodup_cons] at hnd
  exact hnd.1 (hxv ▸ hy₂)

private lemma isPath_inter_endpath_eq_singleton {T : SimpleGraph V} (hT : T.IsTree) {w l' y : V}
    {p : T.Walk w l'} (hend : IsEndpath T p) (hy : y ∉ p.support)
    {q : T.Walk y w} (hq : q.IsPath) : ∀ x ∈ q.support, x ∈ p.support → x = w := by
  classical
  let S : Finset V := q.support.toFinset ∩ p.support.toFinset
  have hwS : w ∈ S := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr q.end_mem_support, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (T.dist y) ⟨w, hwS⟩
  have hmq : m ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).1
  have hmp : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).2
  have hmw : m = w := by
    by_contra hmw
    have hmy : m ≠ y := fun h ↦ hy (h ▸ hmp)
    have hml' : m ≠ l' := fun h ↦
      (isNonLeaf_of_internal_isPath hq hmq hmy hmw).not_isLeaf (h ▸ hend.2.1)
    have hm_deg : m ∈ degTwoSet T := hend.2.2 m hmp hmw hml'
    let q_take := q.takeUntil m hmq
    have hnq : ¬ q_take.reverse.Nil := Walk.not_nil_of_ne hmy
    let prev_q := q_take.reverse.snd
    have hprev_adj : T.Adj m prev_q := q_take.reverse.adj_snd hnq
    have hprev_supp : prev_q ∈ q_take.support :=
      List.mem_reverse.mp (Walk.support_reverse q_take ▸
        List.mem_of_mem_tail (q_take.reverse.snd_mem_tail_support hnq))
    have hprev_q : prev_q ∈ q.support := q.support_takeUntil_subset_support hmq hprev_supp
    have hdist_prev : T.dist y prev_q + 1 = T.dist y m := by
      have hq_take : q_take.IsPath := hq.takeUntil hmq
      have h1 := hT.dist_eq_length_of_isPath hq_take.reverse.tail
      have h2 := hT.dist_eq_length_of_isPath hq_take
      have hl1 := q_take.reverse.length_tail_add_one hnq; rw [Walk.length_reverse] at hl1
      change T.dist prev_q y = _ at h1; change T.dist y m = _ at h2
      rw [SimpleGraph.dist_comm (u := y) (v := prev_q)]; omega
    have hprev_not_p : prev_q ∉ p.support := fun hm_p ↦ by
      have hle := hmin prev_q (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hprev_q, List.mem_toFinset.mpr hm_p⟩)
      omega
    let p_take := p.takeUntil m hmp; let p_drop := p.dropUntil m hmp
    have hnp1 : ¬ p_take.reverse.Nil := Walk.not_nil_of_ne hmw
    have hnp2 : ¬ p_drop.Nil := Walk.not_nil_of_ne hml'
    let n₁ := p_take.reverse.snd; let n₂ := p_drop.snd
    have hn1_t : n₁ ∈ p_take.support := List.mem_reverse.mp (Walk.support_reverse p_take ▸
      List.mem_of_mem_tail (p_take.reverse.snd_mem_tail_support hnp1))
    have hn1_p : n₁ ∈ p.support := p.support_takeUntil_subset_support hmp hn1_t
    have hn2_p : n₂ ∈ p.support := p.support_dropUntil_subset_support hmp
      (List.mem_of_mem_tail (p_drop.snd_mem_tail_support hnp2))
    have hn12 : n₁ ≠ n₂ := fun heq ↦ by
      have hnd := hend.1.support_nodup
      rw [← p.take_spec hmp, Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 n₁ hn1_t n₂ (p_drop.snd_mem_tail_support hnp2) heq
    have hm_br : m ∈ T.branchVertexSet := T.mem_branchVertexSet_iff.mpr
      ⟨n₁, n₂, prev_q, p_take.reverse.adj_snd hnp1, p_drop.adj_snd hnp2, hprev_adj,
        hn12, fun h ↦ hprev_not_p (h ▸ hn1_p), fun h ↦ hprev_not_p (h ▸ hn2_p)⟩
    exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hm_deg hm_br
  intro x hxq hxp
  have hle := hmin x (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxq, List.mem_toFinset.mpr hxp⟩)
  have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hq hxq; rw [hmw] at hle
  have h0 : T.dist x w = 0 := by omega
  exact eq_of_dist_eq_zero hT.connected h0

private lemma dist_from_notMem_endpath {T : SimpleGraph V} (hT : T.IsTree) {w l' y z : V}
    {p : T.Walk w l'} (hend : IsEndpath T p) (hy : y ∉ p.support) (hz : z ∈ p.support) :
    T.dist y z = T.dist y w + T.dist w z := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath y w
  have hinter := isPath_inter_endpath_eq_singleton hT hend hy hq
  let r := p.takeUntil z hz
  have hqr : (q.append r).IsPath := isPath_append_of_mem_inter_eq hq (hend.1.takeUntil hz)
    fun a haq har ↦ by
      change a ∈ (p.takeUntil z hz).support at har
      exact hinter a haq (p.support_takeUntil_subset_support hz har)
  rw [hT.dist_eq_length_of_isPath hqr, Walk.length_append,
    ← hT.dist_eq_length_of_isPath hq, ← hT.dist_eq_length_of_isPath (hend.1.takeUntil hz)]

private lemma exists_isPath_length_eq_of_le_compEccent [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {r : ℕ} (hr : (r : ℕ∞) ≤ compEccent T v) :
    ∃ (z : V) (p : T.Walk v z), p.IsPath ∧ p.length = r ∧
      ∀ i ≤ r, T.dist v (p.getVert i) = i := by
  have hne : Nonempty {u : V // T.Reachable v u} := ⟨⟨v, Reachable.refl v⟩⟩
  obtain ⟨⟨u, _⟩, hmax⟩ := exists_eq_ciSup_of_finite
    (f := fun u : {u : V // T.Reachable v u} ↦ T.edist v u.1)
  have hr_le : r ≤ T.dist v u := by
    have h1 := hr.trans hmax.symm.le
    rwa [← (hT.connected v u).coe_dist_eq_edist, Nat.cast_le] at h1
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath v u
  have hqlen : r ≤ q.length := by rwa [← hT.dist_eq_length_of_isPath hq]
  let p := q.take r; have hp : p.IsPath := hq.take r
  have hplen : p.length = r := by simp [p, hqlen]
  refine ⟨q.getVert r, p, hp, hplen, fun i hi ↦ ?_⟩
  rw [← hplen] at hi; exact IsTree.dist_getVert_of_isPath hT hp hi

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
      (by rw [Set.mem_ofPred_eq]; omega) (heq.trans p.getVert_zero.symm); omega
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

private lemma eq_zero_of_mem_fNeighborhood_ne {G : SimpleGraph V} {f : V → ℕ} (hf : IsBnIndep G f)
    {l z : V} (hl : l ∈ posSet f) (hz : z ∈ fNeighborhood G f l) (hzl : z ≠ l) : f z = 0 := by
  by_contra hne
  have hbd := (hf.2 z (Nat.pos_of_ne_zero hne) l hl hzl ⟨mem_fNeighborhood_self G f z, hz⟩).1
  rw [mem_fBoundary_iff, G.edist_self] at hbd; exact hne (Nat.cast_eq_zero.mp hbd.symm)

private lemma fNeighborhood_complComp_of_eq_dist {T : SimpleGraph V} (hT : T.IsTree)
    {g : V → ℕ} {a b' : V} (ha : a ≠ b') (hga : g a = T.dist a b') {z : V}
    (hz : z ∈ fNeighborhood T g a) :
    z = b' ∨ ∃ hzb' : z ≠ b',
      (T.induce ({b'}ᶜ : Set V)).connectedComponentMk
          ⟨z, Set.mem_compl_singleton_iff.mpr hzb'⟩ =
        (T.induce ({b'}ᶜ : Set V)).connectedComponentMk
          ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩ := by
  by_cases hzb' : z = b'
  · exact Or.inl hzb'
  · refine Or.inr ⟨hzb', ?_⟩; by_contra hneC
    have hdz_a : T.dist a z = T.dist a b' + T.dist b' z :=
      dist_eq_add_of_complComp_ne hT ha hzb' (fun h ↦ hneC h.symm)
    have hdz_le : T.dist a z ≤ T.dist a b' := by
      simpa [mem_fNeighborhood_iff_dist hT.connected, hga] using hz
    have h1 := Order.one_le_iff_pos.mpr (hT.connected.pos_dist_of_ne (Ne.symm hzb')); omega

end Helpers

/-! ### 3. Branch-Overdomination Dichotomy -/

section BranchCases

variable {V : Type*}

private def IsMinBranchBroadcast [Fintype V] (T : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsAlphaBnBroadcast T f ∧ gtOneSet f ⊆ T.leafSet ∧
    ∀ g : V → ℕ, IsAlphaBnBroadcast T g → gtOneSet g ⊆ T.leafSet →
      (overdominatedBranchFinset T f).card ≤ (overdominatedBranchFinset T g).card ∧
      ((overdominatedBranchFinset T f).card = (overdominatedBranchFinset T g).card →
        ∑ x ∈ T.leafFinset, f x ≤ ∑ x ∈ T.leafFinset, g x)

private lemma exists_isMinBranchBroadcast [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ f : V → ℕ, IsMinBranchBroadcast T f := by
  classical
  let M := Fintype.card V * Fintype.card V
  let score (f : V → ℕ) : ℕ :=
    (overdominatedBranchFinset T f).card * (M + 1) + ∑ x ∈ T.leafFinset, f x
  let S : Set ℕ := {k | ∃ f, IsAlphaBnBroadcast T f ∧ gtOneSet f ⊆ T.leafSet ∧ score f = k}
  have hSne : S.Nonempty := by
    obtain ⟨f, hf, hgt⟩ := IsTree.exists_isAlphaBnBroadcast_gtOneSet_subset_leafSet hT
    exact ⟨score f, f, hf, hgt, rfl⟩
  obtain ⟨f, hf, hgt, hmin⟩ := Nat.sInf_mem hSne
  have hsum_le : ∀ g : V → ℕ, IsBroadcast T g → ∑ x ∈ T.leafFinset, g x ≤ M := fun g hg ↦ calc
    ∑ x ∈ T.leafFinset, g x ≤ ∑ _x ∈ T.leafFinset, Fintype.card V :=
      Finset.sum_le_sum fun x _ ↦
        (hg.le_card_sub_one_of_finite x).trans (by rw [Nat.card_eq_fintype_card]; omega)
    _ = T.leafFinset.card * Fintype.card V := by simp [smul_eq_mul]
    _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  refine ⟨f, hf, hgt, fun g hg hgt_g ↦ ?_⟩
  have hle : score f ≤ score g := by rw [hmin]; exact Nat.sInf_le ⟨g, hg, hgt_g, rfl⟩
  have hsf := hsum_le f hf.1.1; have hsg := hsum_le g hg.1.1
  have hc : (overdominatedBranchFinset T f).card ≤ (overdominatedBranchFinset T g).card := by
    by_contra hlt; push Not at hlt
    have h1 : ((overdominatedBranchFinset T g).card + 1) * (M + 1) ≤
        (overdominatedBranchFinset T f).card * (M + 1) := Nat.mul_le_mul_right _ hlt
    have h2 : ((overdominatedBranchFinset T g).card + 1) * (M + 1) =
        (overdominatedBranchFinset T g).card * (M + 1) + (M + 1) := Nat.add_one_mul _ _
    dsimp only [score] at hle; omega
  refine ⟨hc, fun heq ↦ ?_⟩; dsimp only [score] at hle; rw [heq] at hle; omega

private lemma localReplacement_three_props [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet) {l x₁ x₂ : V}
    (hl : l ∈ T.leafSet) (hr3 : 3 ≤ f l) (hx12 : x₁ ≠ x₂)
    (hd1 : T.dist l x₁ = f l - 1) (hd2 : T.dist l x₂ = f l - 1) :
    ∃ g : V → ℕ, IsAlphaBnBroadcast T g ∧ gtOneSet g ⊆ T.leafSet ∧
      overdominatedBranchFinset T g ⊆ overdominatedBranchFinset T f ∧
      g l = f l - 2 ∧ g x₁ = 1 ∧ g x₂ = 1 ∧
      (∀ x ∈ fNeighborhood T f l, x ≠ l → x ≠ x₁ → x ≠ x₂ → g x = 0) ∧
      (∀ x ∉ fNeighborhood T f l, g x = f x) := by
  classical
  have hT_conn := hT.connected; have : Nontrivial V := ⟨⟨x₁, x₂, hx12⟩⟩
  have hlx1 : l ≠ x₁ := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hd1; omega
  have hlx2 : l ≠ x₂ := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hd2; omega
  have hd_x12 : 2 ≤ T.dist x₁ x₂ := by
    have h1 := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hx12)
    by_contra hlt; push Not at hlt
    have hadj : T.Adj x₁ x₂ := dist_eq_one_iff_adj.mp (by omega)
    rcases hT.dist_eq_dist_add_one_of_adj l hadj with h | h <;> omega
  let h : V → ℕ := fun x ↦ if x = l then f l - 2 else if x = x₁ ∨ x = x₂ then 1 else 0
  have hh_l : h l = f l - 2 := by simp [h]
  have hh_x1 : h x₁ = 1 := by simp [h, hlx1.symm]
  have hh_x2 : h x₂ = 1 := by simp [h, hlx2.symm, hx12.symm]
  have hh_pos_iff : ∀ x, x ∈ posSet h ↔ x = l ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
    rw [mem_posSet_iff]; dsimp only [h]
    split_ifs with hxl hx12'
    · exact ⟨fun _ ↦ Or.inl hxl, fun _ ↦ by omega⟩
    · exact ⟨fun _ ↦ Or.inr hx12', fun _ ↦ by omega⟩
    · exact ⟨fun h0 ↦ by omega,
        fun hx ↦ hx.elim (fun h1 ↦ absurd h1 hxl) (fun h2 ↦ absurd h2 hx12')⟩
  have hh_bc : IsBroadcast T h := fun x ↦ by
    dsimp only [h]; split_ifs with hxl hx12'
    · rw [hxl]; exact (Nat.cast_le.mpr (by omega : f l - 2 ≤ f l)).trans (hf.1.1 l)
    · exact one_le_compEccent_of_connected hT_conn x
    · exact bot_le
  have hh_bn : IsBnIndep T h := by
    refine isBnIndep_iff.mpr ⟨hh_bc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
    have hpair : ∀ {a₀ b₀ : V}, a₀ ∈ posSet h → b₀ ∈ posSet h → a₀ ≠ b₀ →
        h a₀ + h b₀ ≤ T.dist a₀ b₀ := fun {a₀ b₀} ha₀ hb₀ hne ↦ by
      rcases (hh_pos_iff a₀).mp ha₀ with rfl | rfl | rfl <;>
        rcases (hh_pos_iff b₀).mp hb₀ with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hh_l, hh_x1, hd1]; omega
      · rw [hh_l, hh_x2, hd2]; omega
      · rw [hh_x1, hh_l, SimpleGraph.dist_comm, hd1]; omega
      · exact absurd rfl hne
      · rw [hh_x1, hh_x2]; omega
      · rw [hh_x2, hh_l, SimpleGraph.dist_comm, hd2]; omega
      · rw [hh_x2, hh_x1, SimpleGraph.dist_comm]; omega
      · exact absurd rfl hne
    have hd_ab := hpair ha hb hab
    have hdx_a := (mem_fNeighborhood_iff_dist hT_conn).mp hxa
    have hdx_b := (mem_fNeighborhood_iff_dist hT_conn).mp hxb
    have htri : T.dist a b ≤ T.dist a x + T.dist x b := hT_conn.dist_triangle
    rw [SimpleGraph.dist_comm (u := x)] at htri
    exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by omega),
      (mem_fBoundary_iff_dist hT_conn).mpr (by omega)⟩
  have hsub : ∀ u ∈ posSet h, fNeighborhood T h u ⊆ fNeighborhood T f l := fun u hu x hx ↦ by
    rw [mem_fNeighborhood_iff_dist hT_conn] at hx ⊢
    rcases (hh_pos_iff u).mp hu with rfl | h12
    · rw [hh_l] at hx; omega
    · have hu1 : h u = 1 := by rcases h12 with rfl | rfl <;> [exact hh_x1; exact hh_x2]
      have hdu : T.dist l u = f l - 1 := by rcases h12 with rfl | rfl <;> assumption
      rw [hu1] at hx; have htri := hT_conn.dist_triangle (u := l) (v := u) (w := x); omega
  let g := localReplacement T f l h
  have hl_pos : l ∈ posSet f := by rw [mem_posSet_iff]; omega
  have hg_bn := localReplacement_isBnIndep hT_conn hf.1 hl_pos hh_bn hsub
  have hzero : ∀ x, x ∉ fNeighborhood T f l → h x = 0 := fun x hx ↦ by
    by_contra hne; exact hx (hsub x (Nat.pos_of_ne_zero hne) (mem_fNeighborhood_self T h x))
  have hwt := localReplacement_broadcastWeight hf.1 hl_pos hzero
  change broadcastWeight g + f l = broadcastWeight f + broadcastWeight h at hwt
  have hwt_h : broadcastWeight h = f l := by
    have heq_f : ∀ x : V, h x = (if x = l then f l - 2 else 0) +
        (if x = x₁ then 1 else 0) + (if x = x₂ then 1 else 0) := fun x ↦ by
      dsimp only [h]; by_cases hxl : x = l
      · subst hxl; simp [hlx1, hlx2]
      · by_cases hx1 : x = x₁
        · subst hx1; simp [hlx1.symm, hx12]
        · by_cases hx2 : x = x₂
          · subst hx2; simp [hlx2.symm, hx12.symm]
          · simp [hxl, hx1, hx2]
    rw [broadcastWeight_def]; simp_rw [heq_f, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
  have hg_alpha : IsAlphaBnBroadcast T g := isAlphaBnBroadcast_iff.mpr ⟨hg_bn, by
    rw [hwt_h] at hwt; rw [← hf.2]; omega⟩
  have hg_gt : gtOneSet g ⊆ T.leafSet := fun x hx ↦ by
    rw [mem_gtOneSet_iff] at hx; by_cases hxN : x ∈ fNeighborhood T f l
    · dsimp only [g] at hx; rw [localReplacement_apply_of_mem hxN] at hx
      have hxl : x = l := by by_contra hne; dsimp only [h] at hx; split_ifs at hx <;> omega
      exact hxl ▸ hl
    · dsimp only [g] at hx; rw [localReplacement_apply_of_notMem hxN] at hx
      exact hgt (mem_gtOneSet_iff.mpr hx)
  have hsub_ov : overdominatedBranchFinset T g ⊆ overdominatedBranchFinset T f := by
    intro b hb; rw [mem_overdominatedBranchFinset] at hb; rcases hb with ⟨hb_br, u, huv⟩
    rw [overdominates_iff_dist_of_connected hT_conn] at huv
    refine mem_overdominatedBranchFinset.mpr ⟨hb_br, ?_⟩
    by_cases huN : u ∈ fNeighborhood T f l
    · dsimp only [g] at huv; rw [localReplacement_apply_of_mem huN] at huv
      rcases (hh_pos_iff u).mp (mem_posSet_iff.mpr (by omega)) with hul | h12
      · rw [hul] at huv
        exact ⟨l, (overdominates_iff_dist_of_connected hT_conn).mpr (by rw [hh_l] at huv; omega)⟩
      · have hu1 : h u = 1 := by rcases h12 with rfl | rfl <;> [exact hh_x1; exact hh_x2]
        have hdu : T.dist l u = f l - 1 := by rcases h12 with rfl | rfl <;> assumption
        rw [hu1] at huv; have hbu : b = u := eq_of_dist_eq_zero hT_conn (by omega)
        exact ⟨l, (overdominates_iff_dist_of_connected hT_conn).mpr
          (by rw [hbu, SimpleGraph.dist_comm, hdu]; omega)⟩
    · dsimp only [g] at huv; rw [localReplacement_apply_of_notMem huN] at huv
      exact ⟨u, (overdominates_iff_dist_of_connected hT_conn).mpr huv⟩
  have hx1N : x₁ ∈ fNeighborhood T f l := (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)
  have hx2N : x₂ ∈ fNeighborhood T f l := (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)
  refine ⟨g, hg_alpha, hg_gt, hsub_ov, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · dsimp only [g]; rw [localReplacement_apply_of_mem (mem_fNeighborhood_self T f l), hh_l]
  · dsimp only [g]; rw [localReplacement_apply_of_mem hx1N, hh_x1]
  · dsimp only [g]; rw [localReplacement_apply_of_mem hx2N, hh_x2]
  · intro x hxN hxl hx1 hx2; dsimp only [g]; rw [localReplacement_apply_of_mem hxN]
    simp [h, hxl, hx1, hx2]
  · exact localReplacement_apply_of_notMem hx

private lemma not_dist_add_two_of_isMinBranchBroadcast [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l w : V}
    (hl : l ∈ T.leafSet) (hw : w ∈ T.branchVertexSet) (hov : Overdominates T f l w) :
    f l ≠ T.dist l w + 2 := by
  classical
  intro heq; rcases hmin with ⟨hf, hgt, hmin_prop⟩
  have hT_conn := hT.connected
  have hlw : l ≠ w := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw (h ▸ hl)
  have hd_pos : 1 ≤ T.dist l w := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlw)
  obtain ⟨p, hp⟩ := hT_conn.exists_isPath l w; let prev := p.penultimate
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hw
  obtain ⟨a₁, a₂, ha₁, ha₂, ha12, ha1p, ha2p⟩ :
      ∃ a₁ a₂ : V, T.Adj w a₁ ∧ T.Adj w a₂ ∧ a₁ ≠ a₂ ∧ a₁ ≠ prev ∧ a₂ ≠ prev := by
    by_cases h1 : u₁ = prev
    · exact ⟨u₂, u₃, hu₂, hu₃, h23, h1 ▸ h12.symm, h1 ▸ h13.symm⟩
    · by_cases h2 : u₂ = prev
      · exact ⟨u₁, u₃, hu₁, hu₃, h13, h1, h2 ▸ h23.symm⟩
      · exact ⟨u₁, u₂, hu₁, hu₂, h12, h1, h2⟩
  have ha_dist : ∀ {a : V}, T.Adj w a → a ≠ prev → T.dist l a = T.dist l w + 1 :=
    fun {a} hwa hap ↦ by
      have ha_not : a ∉ p.support := fun hm ↦ hap <|
        (hT.isAcyclic.eq_snd_of_adj_start hp.reverse hwa
          (by simpa [Walk.support_reverse] using hm)).trans p.snd_reverse
      rw [hT.dist_eq_length_of_isPath (hp.concat ha_not hwa), Walk.length_concat,
        ← hT.dist_eq_length_of_isPath hp]
  have hd_la1 : T.dist l a₁ = f l - 1 := by rw [ha_dist ha₁ ha1p]; omega
  have hd_la2 : T.dist l a₂ = f l - 1 := by rw [ha_dist ha₂ ha2p]; omega
  obtain ⟨g, hg_alpha, hg_gt, hsub_ov, hgl, hga1, hga2, hg_zero, hg_out⟩ :=
    localReplacement_three_props hT hf hgt hl (by omega) ha12 hd_la1 hd_la2
  have hw_not_g : w ∉ overdominatedBranchFinset T g := by
    intro hmem; obtain ⟨_, u, huv⟩ := mem_overdominatedBranchFinset.mp hmem
    rw [overdominates_iff_dist_of_connected hT_conn] at huv
    by_cases huN : u ∈ fNeighborhood T f l
    · by_cases hul : u = l
      · rw [hul, hgl, SimpleGraph.dist_comm] at huv; omega
      · by_cases hu1 : u = a₁
        · rw [hu1, hga1, dist_eq_one_iff_adj.mpr ha₁] at huv; omega
        · by_cases hu2 : u = a₂
          · rw [hu2, hga2, dist_eq_one_iff_adj.mpr ha₂] at huv; omega
          · rw [hg_zero u huN hul hu1 hu2] at huv; omega
    · rw [hg_out u huN] at huv
      have hul : u ≠ l := fun h ↦ huN (h ▸ mem_fNeighborhood_self T f l)
      have hu_pos : u ∈ posSet f := mem_posSet_iff.mpr (by omega)
      have hbd := (hf.1.2 u hu_pos l hov.pos hul
        ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr (by rw [SimpleGraph.dist_comm]; exact huv.le),
         (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)⟩).1
      rw [mem_fBoundary_iff_dist hT_conn, SimpleGraph.dist_comm] at hbd; omega
  have hsub_er : overdominatedBranchFinset T g ⊆ (overdominatedBranchFinset T f).erase w :=
    fun b hb ↦ Finset.mem_erase.mpr ⟨fun h ↦ hw_not_g (h ▸ hb), hsub_ov hb⟩
  have hlt_card := (Finset.card_le_card hsub_er).trans_lt
    (Finset.card_erase_lt_of_mem (mem_overdominatedBranchFinset.mpr ⟨hw, l, hov⟩))
  have hle_card := (hmin_prop g hg_alpha hg_gt).1; omega

private lemma update_leaf_endpath_props [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet)
    {l b' l' : V} (x w : V) (hl : l ∈ T.leafSet) (hl_pos : l ∈ posSet f)
    (hb' : b' ∈ T.branchVertexSet) (hl' : l' ∈ branchLeaves T b') (hl'l : l' ≠ l)
    {p' : T.Walk b' l'} (hp' : p'.IsPath) (hx_supp : x ∈ p'.support)
    {r' : ℕ} (hr'_lt : r' < f l) (hx_l : T.dist l x = r')
    (hb'_ov : T.dist l b' < f l) (hf_l' : f l' + (f l - r') = T.dist x l')
    (hp'_zero : ∀ z ∈ p'.support, z ≠ l' → f z = 0)
    (hw_ov : T.dist l w < f l) (hw_r' : r' ≤ T.dist l w) :
    ∃ g : V → ℕ, IsAlphaBnBroadcast T g ∧ gtOneSet g ⊆ T.leafSet ∧
      ∀ b₀ ∈ overdominatedBranchFinset T g,
        b₀ ∈ overdominatedBranchFinset T f ∧ b₀ ≠ w := by
  classical
  have hT_conn := hT.connected; have hend' := IsTree.isEndpath_of_mem_branchLeaves hT hl' hp'
  have hlb' : l ≠ b' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb' (h ▸ hl)
  have hl_not_p' : l ∉ p'.support := fun hm ↦
    Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (hend'.2.2 l hm hlb' hl'l.symm) hl
  have hdist_lp' : ∀ z ∈ p'.support, T.dist l z = T.dist l b' + T.dist b' z := fun z hz ↦
    dist_from_notMem_endpath hT hend' hl_not_p' hz
  have hadd_x := IsTree.dist_add_dist_eq_of_mem_support hT hp' hx_supp
  let f₁ := Function.update f l r'; let g := Function.update f₁ l' (T.dist x l')
  have hgl : g l = r' := by
    dsimp only [g, f₁]; rw [Function.update_of_ne hl'l.symm, Function.update_self]
  have hgl' : g l' = T.dist x l' := Function.update_self _ _ _
  have hg_other : ∀ {u : V}, u ≠ l → u ≠ l' → g u = f u := fun {u} hul hul' ↦ by
    dsimp only [g, f₁]; rw [Function.update_of_ne hul', Function.update_of_ne hul]
  have hg_wt : broadcastWeight g = broadcastWeight f := by
    have h1 := broadcastWeight_update_add f l r'
    have h2 := broadcastWeight_update_add f₁ l' (T.dist x l')
    have hf1_l' : f₁ l' = f l' := by dsimp only [f₁]; rw [Function.update_of_ne hl'l]
    change broadcastWeight g + f₁ l' = broadcastWeight f₁ + T.dist x l' at h2
    change broadcastWeight f₁ + f l = broadcastWeight f + r' at h1; rw [hf1_l'] at h2; omega
  have hg_bc : IsBroadcast T g := fun u ↦ by
    by_cases hul : u = l
    · rw [hul, hgl]; exact (Nat.cast_le.mpr hr'_lt.le).trans (hf.1.1 l)
    · by_cases hul' : u = l'
      · rw [hul', hgl']
        have hle : T.dist x l' ≤ T.dist l' l := by
          have h1 := hdist_lp' l' p'.end_mem_support
          rw [SimpleGraph.dist_comm (u := l) (v := l')] at h1; omega
        exact (Nat.cast_le.mpr hle).trans (dist_le_compEccent hT_conn)
      · rw [hg_other hul hul']; exact hf.1.1 u
  have hg_bn : IsBnIndep T g := by
    refine isBnIndep_iff.mpr ⟨hg_bc, fun a ha b hb hab z ⟨hza, hzb⟩ ↦ ?_⟩
    have hstep : ∀ {b₀ : V}, b₀ ∈ posSet g → b₀ ≠ l' →
        z ∈ fNeighborhood T g l' → z ∈ fNeighborhood T g b₀ →
        z ∈ fBoundary T g l' ∩ fBoundary T g b₀ := fun {b₀} hb₀_pos hb₀_l' hzl' hzb0 ↦ by
      have hdz_l' : T.dist l' z ≤ T.dist x l' := by
        simpa [mem_fNeighborhood_iff_dist hT_conn, hgl'] using hzl'
      have hdz_l'_comm : T.dist z l' ≤ T.dist x l' := by
        rw [SimpleGraph.dist_comm]; exact hdz_l'
      have hz_p' : z ∈ p'.support := IsTree.mem_support_of_dist_le_endpath hT hl' hp' (by omega)
      have hadd_z := IsTree.dist_add_dist_eq_of_mem_support hT hp' hz_p'
      by_cases hb0_l : b₀ = l
      · subst b₀
        have hdz_l : T.dist l z ≤ r' := by
          simpa [mem_fNeighborhood_iff_dist hT_conn, hgl] using hzb0
        have hdlz := hdist_lp' z hz_p'; have hdlx := hdist_lp' x hx_supp
        exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr (by rw [hgl', SimpleGraph.dist_comm]; omega),
          (mem_fBoundary_iff_dist hT_conn).mpr (by rw [hgl]; omega)⟩
      · exfalso
        have hb0_f : b₀ ∈ posSet f := by
          rw [mem_posSet_iff, hg_other hb0_l hb₀_l'] at hb₀_pos; exact hb₀_pos
        have hb0_not_p' : b₀ ∉ p'.support := fun hm ↦ by
          have := hp'_zero b₀ hm hb₀_l'; rw [mem_posSet_iff] at hb0_f; omega
        have hdz_b0 : T.dist b₀ z ≤ f b₀ := by
          simpa [mem_fNeighborhood_iff_dist hT_conn, hg_other hb0_l hb₀_l'] using hzb0
        have hdbz := dist_from_notMem_endpath hT hend' hb0_not_p' hz_p'
        have hdb'b0 : T.dist b₀ b' ≤ f b₀ := by omega
        have hbd := (hf.1.2 b₀ hb0_f l hl_pos hb0_l
          ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdb'b0,
           (mem_fNeighborhood_iff_dist hT_conn).mpr hb'_ov.le⟩).2
        rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
    by_cases hal' : a = l'
    · subst hal'; exact hstep hb hab.symm hza hzb
    · by_cases hbl' : b = l'
      · subst hbl'; have hres := hstep ha hab hzb hza; exact ⟨hres.2, hres.1⟩
      · have hle_a : g a ≤ f a := by
          by_cases hal : a = l
          · rw [hal, hgl]; omega
          · rw [hg_other hal hal']
        have hle_b : g b ≤ f b := by
          by_cases hbl : b = l
          · rw [hbl, hgl]; omega
          · rw [hg_other hbl hbl']
        have hbd := hf.1.2 a (lt_of_lt_of_le (mem_posSet_iff.mp ha) hle_a)
          b (lt_of_lt_of_le (mem_posSet_iff.mp hb) hle_b) hab
          ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr
            (((mem_fNeighborhood_iff_dist hT_conn).mp hza).trans hle_a),
           (mem_fNeighborhood_iff_dist hT_conn).mpr
            (((mem_fNeighborhood_iff_dist hT_conn).mp hzb).trans hle_b)⟩
        have hane_l : a ≠ l := fun h ↦ by
          have h1 := (mem_fBoundary_iff_dist hT_conn).mp hbd.1
          have h2 := (mem_fNeighborhood_iff_dist hT_conn).mp hza
          rw [h, hgl] at h2; rw [h] at h1; omega
        have hbne_l : b ≠ l := fun h ↦ by
          have h1 := (mem_fBoundary_iff_dist hT_conn).mp hbd.2
          have h2 := (mem_fNeighborhood_iff_dist hT_conn).mp hzb
          rw [h, hgl] at h2; rw [h] at h1; omega
        simpa [mem_fBoundary_iff_dist hT_conn, hg_other hane_l hal',
          hg_other hbne_l hbl'] using hbd
  have hg_alpha : IsAlphaBnBroadcast T g := ⟨hg_bn, hg_wt.trans hf.2⟩
  have hg_gt : gtOneSet g ⊆ T.leafSet := fun u hu ↦ by
    rw [mem_gtOneSet_iff] at hu; by_cases hul : u = l
    · exact hul ▸ hl
    · by_cases hul' : u = l'
      · exact hul' ▸ hl'.1
      · rw [hg_other hul hul'] at hu; exact hgt (mem_gtOneSet_iff.mpr hu)
  have hsub_ov : ∀ b₀ ∈ overdominatedBranchFinset T g,
      b₀ ∈ overdominatedBranchFinset T f ∧ b₀ ≠ w := by
    intro b₀ hb₀; rw [mem_overdominatedBranchFinset] at hb₀
    rcases hb₀ with ⟨hb0_br, u, huv⟩; rw [overdominates_iff_dist_of_connected hT_conn] at huv
    have hub_l' : u ≠ l' := fun h ↦ by
      rw [h, hgl'] at huv
      have hdb0_l' : T.dist l' b₀ ≤ T.dist b' l' := by
        rw [SimpleGraph.dist_comm (u := l') (v := b₀)]; omega
      have hb0_p' : b₀ ∈ p'.support := IsTree.mem_support_of_dist_le_endpath hT hl' hp' hdb0_l'
      have hb0_b' : b₀ = b' := by
        by_contra hne_b'
        have hb0_l' : b₀ ≠ l' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb0_br (h ▸ hl'.1)
        exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
          (hend'.2.2 b₀ hb0_p' hne_b' hb0_l') hb0_br
      rw [hb0_b'] at huv; omega
    have hbw : b₀ ≠ w := fun h ↦ by
      rw [h] at huv
      by_cases hul : u = l
      · rw [hul, hgl, SimpleGraph.dist_comm] at huv; omega
      · have hu_f : u ∈ posSet f := mem_posSet_iff.mpr (by rw [← hg_other hul hub_l']; omega)
        rw [hg_other hul hub_l'] at huv
        have hbd := (hf.1.2 u hu_f l hl_pos hul
          ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr (by rw [SimpleGraph.dist_comm]; exact huv.le),
           (mem_fNeighborhood_iff_dist hT_conn).mpr hw_ov.le⟩).1
        rw [mem_fBoundary_iff_dist hT_conn, SimpleGraph.dist_comm] at hbd; omega
    refine ⟨mem_overdominatedBranchFinset.mpr ⟨hb0_br, u, ?_⟩, hbw⟩
    rw [overdominates_iff_dist_of_connected hT_conn]
    by_cases hul : u = l
    · rw [hul, hgl] at huv; rw [hul]; omega
    · rwa [hg_other hul hub_l'] at huv
  exact ⟨g, hg_alpha, hg_gt, hsub_ov⟩

private lemma eq_of_mem_branchLeaves_of_dist_add_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l w l₁ : V}
    (hl : l ∈ T.leafSet) (hw : w ∈ T.branchVertexSet) (hov : Overdominates T f l w)
    (heq : f l = T.dist l w + 1) (hl₁ : l₁ ∈ branchLeaves T w) : l₁ = l := by
  classical
  rcases hmin with ⟨hf, hgt, hmin_prop⟩; have hT_conn := hT.connected; by_contra hne
  have hlw : l ≠ w := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw (h ▸ hl)
  have hwl1 : w ≠ l₁ := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw (h ▸ hl₁.1)
  have hl1_pos_dist : 1 ≤ T.dist w l₁ := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hwl1)
  obtain ⟨p, hp⟩ := hT_conn.exists_isPath w l₁
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl₁ hp
  have hl_not_p : l ∉ p.support := fun hm ↦ by
    by_cases hll1 : l = l₁
    · exact hne hll1.symm
    · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (hend.2.2 l hm hlw hll1) hl
  have hdist_lp : ∀ z ∈ p.support, T.dist l z = T.dist l w + T.dist w z := fun z hz ↦
    dist_from_notMem_endpath hT hend hl_not_p hz
  have hfl1_eq : f l₁ = T.dist w l₁ - 1 := by
    by_cases hd1 : T.dist w l₁ = 1
    · have hdll1 : T.dist l l₁ = f l := by rw [hdist_lp l₁ p.end_mem_support]; omega
      have hf0 : f l₁ = 0 := eq_zero_of_mem_fNeighborhood_ne hf.1 hov.pos
        ((mem_fNeighborhood_iff_dist hT_conn).mpr hdll1.le) hne
      omega
    · have hdll1 : f l < T.dist l l₁ := by rw [hdist_lp l₁ p.end_mem_support]; omega
      have hnhear : ¬ Hears T f l₁ l := fun hh ↦ by
        have hle := ((hears_iff_dist_of_connected hT_conn).mp hh).2
        rw [SimpleGraph.dist_comm] at hle; omega
      obtain ⟨_, b, hb_bd, ⟨q, hq, hbq⟩, hfl1⟩ := IsAlphaBnBroadcast.leaf_of_mem_branchLeaves
        hT hf hl hw hov.hears hl₁ hnhear
      have hpq : q = p.reverse := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path l₁ w).elim ⟨q, hq⟩ ⟨p.reverse, hp.reverse⟩)
      have hb_supp : b ∈ p.support := by
        rw [hpq, Walk.support_reverse, List.mem_reverse] at hbq; exact hbq
      have hdlb : T.dist l b = f l := (mem_fBoundary_iff_dist hT_conn).mp hb_bd
      have hdlb' := hdist_lp b hb_supp
      have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp hb_supp
      rw [hT.dist_eq_length_of_isPath hp] at hadd
      have hlen : p.length = T.dist w l₁ := (hT.dist_eq_length_of_isPath hp).symm; omega
  have hp_zero : ∀ z ∈ p.support, z ≠ l₁ → f z = 0 := fun z hz hzl1 ↦ by
    by_cases hdw1 : T.dist w z ≤ 1
    · have hdlz : T.dist l z ≤ f l := by rw [hdist_lp z hz]; omega
      exact eq_zero_of_mem_fNeighborhood_ne hf.1 hov.pos
        ((mem_fNeighborhood_iff_dist hT_conn).mpr hdlz) fun h ↦ hl_not_p (h ▸ hz)
    · have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp hz
      have hdzl1 : T.dist z l₁ < f l₁ := by omega
      exact eq_zero_of_mem_fNeighborhood_ne hf.1 (by omega : 0 < f l₁)
        ((mem_fNeighborhood_iff_dist hT_conn).mpr (by rw [SimpleGraph.dist_comm]; omega)) hzl1
  have hdlw_pos : 1 ≤ T.dist l w := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlw)
  obtain ⟨g, hg_alpha, hg_gt, hsub_ov⟩ := update_leaf_endpath_props hT hf hgt w w hl hov.pos hw hl₁
    hne hp p.start_mem_support (r' := T.dist l w) (by omega) rfl (by omega) (by omega) hp_zero
    (by omega) le_rfl
  have hsub_er : overdominatedBranchFinset T g ⊆ (overdominatedBranchFinset T f).erase w :=
    fun b hb ↦ Finset.mem_erase.mpr ⟨(hsub_ov b hb).2, (hsub_ov b hb).1⟩
  have hw_mem : w ∈ overdominatedBranchFinset T f := mem_overdominatedBranchFinset.mpr ⟨hw, l, hov⟩
  have hlt_card := (Finset.card_le_card hsub_er).trans_lt (Finset.card_erase_lt_of_mem hw_mem)
  have hle_card := (hmin_prop g hg_alpha hg_gt).1; omega

private lemma false_of_two_nonLeaf_dist_sub_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l x₁ x₂ : V}
    (hl : l ∈ T.leafSet) (hr3 : 3 ≤ f l) (hx12 : x₁ ≠ x₂)
    (hd1 : T.dist l x₁ = f l - 1) (hd2 : T.dist l x₂ = f l - 1)
    (hnl1 : x₁ ∉ T.leafSet) (hnl2 : x₂ ∉ T.leafSet) : False := by
  classical
  rcases hmin with ⟨hf, hgt, hmin_prop⟩
  obtain ⟨g, hg_alpha, hg_gt, hsub_ov, hgl, _, _, hg_zero, hg_out⟩ :=
    localReplacement_three_props hT hf hgt hl hr3 hx12 hd1 hd2
  have hle_sum := (hmin_prop g hg_alpha hg_gt).2
    (le_antisymm (hmin_prop g hg_alpha hg_gt).1 (Finset.card_le_card hsub_ov))
  have hl_pos : l ∈ posSet f := by rw [mem_posSet_iff]; omega
  have hpt_leaf : ∀ x ∈ T.leafFinset, g x + (if x = l then 2 else 0) = f x := fun x hx ↦ by
    have hx_leaf : x ∈ T.leafSet := T.coe_leafFinset ▸ hx
    by_cases hxl : x = l
    · subst x; rw [hgl]; simp; omega
    · by_cases hxN : x ∈ fNeighborhood T f l
      · have hfx0 : f x = 0 := eq_zero_of_mem_fNeighborhood_ne hf.1 hl_pos hxN hxl
        have hxx1 : x ≠ x₁ := fun h ↦ hnl1 (h ▸ hx_leaf)
        have hxx2 : x ≠ x₂ := fun h ↦ hnl2 (h ▸ hx_leaf)
        rw [hg_zero x hxN hxl hxx1 hxx2]; simp [hxl, hfx0]
      · rw [hg_out x hxN]; simp [hxl]
  have hsum_eq : ∑ x ∈ T.leafFinset, g x + 2 = ∑ x ∈ T.leafFinset, f x := by
    have hl_fin : l ∈ T.leafFinset := T.mem_leafFinset.mpr (T.mem_leafSet_iff.mp hl)
    have hsum := Finset.sum_congr (s₁ := T.leafFinset) rfl hpt_leaf
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum; simpa [hl_fin] using hsum
  omega

private lemma ncard_fBoundary_eq_one_of_dist_add_three_le [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l : V} (hl : l ∈ T.leafSet)
    (hXne : {w ∈ T.branchVertexSet | Overdominates T f l w}.Nonempty)
    (hge3 : ∀ w ∈ T.branchVertexSet, Overdominates T f l w → T.dist l w + 3 ≤ f l) :
    (fBoundary T f l).ncard = 1 := by
  classical
  have hT_conn := hT.connected; obtain ⟨w₀, hw₀_br, hw₀_ov⟩ := hXne
  have hr4 : 4 ≤ f l := by
    have hlw0 : l ≠ w₀ := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw₀_br (h ▸ hl)
    have h1 := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlw0)
    have h3 := hge3 w₀ hw₀_br hw₀_ov; omega
  have hne : (fBoundary T f l).Nonempty := by
    obtain ⟨z, p, _, hplen, hp_dist⟩ := exists_isPath_length_eq_of_le_compEccent hT (hmin.1.1.1 l)
    exact ⟨z, (mem_fBoundary_iff_dist hT_conn).mpr (by simpa [← hplen] using hp_dist (f l) le_rfl)⟩
  refine Set.ncard_eq_one.mpr ⟨hne.some, Set.eq_singleton_iff_unique_mem.mpr ⟨hne.some_mem, ?_⟩⟩
  intro z₂ hz₂; let z₁ := hne.some; have hz₁ : z₁ ∈ fBoundary T f l := hne.some_mem
  by_contra hne_z
  have hdz1 : T.dist l z₁ = f l := (mem_fBoundary_iff_dist hT_conn).mp hz₁
  have hdz2 : T.dist l z₂ = f l := (mem_fBoundary_iff_dist hT_conn).mp hz₂
  obtain ⟨p₁, hp₁⟩ := hT_conn.exists_isPath l z₁; obtain ⟨p₂, hp₂⟩ := hT_conn.exists_isPath l z₂
  have hp1_len : p₁.length = f l := by rwa [← hT.dist_eq_length_of_isPath hp₁]
  have hp2_len : p₂.length = f l := by rwa [← hT.dist_eq_length_of_isPath hp₂]
  let I : Finset V := p₁.support.toFinset ∩ p₂.support.toFinset
  have hlI : l ∈ I := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr p₁.start_mem_support, List.mem_toFinset.mpr p₂.start_mem_support⟩
  obtain ⟨s, hsI, hs_max⟩ := I.exists_max_image (T.dist l) ⟨l, hlI⟩
  have hs1 : s ∈ p₁.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsI).1
  have hs2 : s ∈ p₂.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsI).2
  let k := T.dist l s
  have hk_ge1 : 1 ≤ k := by
    have hnil1 : ¬ p₁.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hnil2 : ¬ p₂.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hsnd : p₁.snd = p₂.snd := (T.mem_leafSet_iff.mp hl).eq_of_adj
      (p₁.adj_snd hnil1) (p₂.adj_snd hnil2)
    have h1 : T.dist l p₁.snd = 1 := dist_eq_one_iff_adj.mpr (p₁.adj_snd hnil1)
    have hle := hs_max p₁.snd (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
      (p₁.getVert_mem_support 1), List.mem_toFinset.mpr (hsnd ▸ p₂.getVert_mem_support 1)⟩)
    omega
  have hk_lt_r : k < f l := by
    have hadd1 := IsTree.dist_add_dist_eq_of_mem_support hT hp₁ hs1
    by_contra hge; push Not at hge
    have hsz1 : s = z₁ := eq_of_dist_eq_zero hT_conn (by omega)
    have hadd2 := IsTree.dist_add_dist_eq_of_mem_support hT hp₂ hs2
    have hsz2 : s = z₂ := eq_of_dist_eq_zero hT_conn (by omega); exact hne_z (hsz2.symm.trans hsz1)
  obtain ⟨i₁, hsi₁, hi₁⟩ := Walk.mem_support_iff_exists_getVert.mp hs1
  obtain ⟨i₂, hsi₂, hi₂⟩ := Walk.mem_support_iff_exists_getVert.mp hs2
  have hi1_k : i₁ = k := by
    have := IsTree.dist_getVert_of_isPath hT hp₁ hi₁; rw [hsi₁] at this; exact this.symm
  have hi2_k : i₂ = k := by
    have := IsTree.dist_getVert_of_isPath hT hp₂ hi₂; rw [hsi₂] at this; exact this.symm
  subst hi1_k hi2_k
  have htake_eq : p₁.take k = (p₂.take k).copy rfl (hsi₂.trans hsi₁.symm) := by
    have ht2 : ((p₂.take k).copy rfl (hsi₂.trans hsi₁.symm)).IsPath := by
      rw [Walk.isPath_copy]; exact hp₂.take k
    exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path l (p₁.getVert k)).elim
      ⟨p₁.take k, hp₁.take k⟩ ⟨_, ht2⟩)
  have hprev_eq : p₁.getVert (k - 1) = p₂.getVert (k - 1) := by
    have h1 : (p₁.take k).getVert (k - 1) = p₁.getVert (k - 1) := by simp
    have h2 : ((p₂.take k).copy rfl (hsi₂.trans hsi₁.symm)).getVert (k - 1) =
        p₂.getVert (k - 1) := by simp
    rw [← h1, htake_eq, h2]
  have hs_br : s ∈ T.branchVertexSet := by
    let prev := p₁.getVert (k - 1); let n₁ := p₁.getVert (k + 1); let n₂ := p₂.getVert (k + 1)
    have hadj_prev : T.Adj s prev := by
      rw [← hsi₁]; have h := p₁.adj_getVert_succ (by omega : k - 1 < p₁.length)
      rw [show k - 1 + 1 = k by omega] at h; exact h.symm
    have hadj_n1 : T.Adj s n₁ := by
      rw [← hsi₁]; exact p₁.adj_getVert_succ (by omega : k < p₁.length)
    have hadj_n2 : T.Adj s n₂ := by
      rw [← hsi₂]; exact p₂.adj_getVert_succ (by omega : k < p₂.length)
    have hd_prev : T.dist l prev = k - 1 := IsTree.dist_getVert_of_isPath hT hp₁ (by omega)
    have hd_n1 : T.dist l n₁ = k + 1 := IsTree.dist_getVert_of_isPath hT hp₁ (by omega)
    have hd_n2 : T.dist l n₂ = k + 1 := IsTree.dist_getVert_of_isPath hT hp₂ (by omega)
    have hpn1 : prev ≠ n₁ := fun h ↦ by rw [h, hd_n1] at hd_prev; omega
    have hpn2 : prev ≠ n₂ := fun h ↦ by rw [h, hd_n2] at hd_prev; omega
    have hn12 : n₁ ≠ n₂ := fun heq ↦ by
      have hmI : n₁ ∈ I := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (p₁.getVert_mem_support (k + 1)),
         List.mem_toFinset.mpr (heq ▸ p₂.getVert_mem_support (k + 1))⟩
      have hle := hs_max n₁ hmI; omega
    exact T.mem_branchVertexSet_iff.mpr
      ⟨prev, n₁, n₂, hadj_prev, hadj_n1, hadj_n2, hpn1, hpn2, hn12⟩
  have hk3 : k + 3 ≤ f l := hge3 s hs_br ((overdominates_iff_dist_of_connected hT_conn).mpr
    (by rw [SimpleGraph.dist_comm]; exact hk_lt_r))
  let x₁ := p₁.getVert (f l - 1); let x₂ := p₂.getVert (f l - 1)
  have hdx1 : T.dist l x₁ = f l - 1 := IsTree.dist_getVert_of_isPath hT hp₁ (by omega)
  have hdx2 : T.dist l x₂ = f l - 1 := IsTree.dist_getVert_of_isPath hT hp₂ (by omega)
  have hx12 : x₁ ≠ x₂ := fun heq ↦ by
    have hmI : x₁ ∈ I := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (p₁.getVert_mem_support (f l - 1)),
       List.mem_toFinset.mpr (heq ▸ p₂.getVert_mem_support (f l - 1))⟩
    have hle := hs_max x₁ hmI; omega
  have hnl1 : x₁ ∉ T.leafSet := fun hlx ↦ (isNonLeaf_of_internal_isPath hp₁
    (p₁.getVert_mem_support (f l - 1))
    (fun h ↦ by change x₁ = l at h; rw [h, SimpleGraph.dist_self] at hdx1; omega)
    (fun h ↦ by change x₁ = z₁ at h; rw [h, hdz1] at hdx1; omega)).not_isLeaf
    (T.mem_leafSet_iff.mp hlx)
  have hnl2 : x₂ ∉ T.leafSet := fun hlx ↦ (isNonLeaf_of_internal_isPath hp₂
    (p₂.getVert_mem_support (f l - 1))
    (fun h ↦ by change x₂ = l at h; rw [h, SimpleGraph.dist_self] at hdx2; omega)
    (fun h ↦ by change x₂ = z₂ at h; rw [h, hdz2] at hdx2; omega)).not_isLeaf
    (T.mem_leafSet_iff.mp hlx)
  exact false_of_two_nonLeaf_dist_sub_one hT hmin hl (by omega) hx12 hdx1 hdx2 hnl1 hnl2

private lemma branch_cases_dichotomy_of_isMinBranchBroadcast [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l : V} (hl : l ∈ T.leafSet)
    (hXne : {w ∈ T.branchVertexSet | Overdominates T f l w}.Nonempty) :
    (∃ w ∈ {w ∈ T.branchVertexSet | Overdominates T f l w}, f l = T.dist l w + 1 ∧
      ((branchLeaves T w = {l} ∧ {w ∈ T.branchVertexSet | Overdominates T f l w} = {w}) ∨
       (branchLeaves T w = ∅ ∧ ∀ w' ∈ {w ∈ T.branchVertexSet | Overdominates T f l w},
          w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
    ((∀ w ∈ {w ∈ T.branchVertexSet | Overdominates T f l w}, T.dist l w + 3 ≤ f l) ∧
      (fBoundary T f l).ncard = 1) := by
  have hT_conn := hT.connected; let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
  have hne2 : ∀ w ∈ X, f l ≠ T.dist l w + 2 := fun w ⟨hw_br, hw_ov⟩ ↦
    not_dist_add_two_of_isMinBranchBroadcast hT hmin hl hw_br hw_ov
  have hge1 : ∀ w ∈ X, T.dist l w + 1 ≤ f l := fun w ⟨_, hw_ov⟩ ↦ by
    have h1 := (overdominates_iff_dist_of_connected hT_conn).mp hw_ov
    rw [SimpleGraph.dist_comm] at h1; omega
  by_cases hex : ∃ w ∈ X, f l = T.dist l w + 1
  · refine Or.inl ?_; obtain ⟨w, hwX, hfl_w⟩ := hex; refine ⟨w, hwX, hfl_w, ?_⟩
    have huniv : ∀ l₁ ∈ branchLeaves T w, l₁ = l := fun l₁ hl₁ ↦
      eq_of_mem_branchLeaves_of_dist_add_one hT hmin hl hwX.1 hwX.2 hfl_w hl₁
    by_cases hlw_bl : l ∈ branchLeaves T w
    · refine Or.inl ⟨Set.ext fun l₁ ↦ ⟨fun h ↦ huniv l₁ h, fun h ↦ h ▸ hlw_bl⟩, ?_⟩
      refine Set.ext fun w' ↦ ⟨fun hw'X ↦ ?_, fun h ↦ h ▸ hwX⟩
      obtain ⟨p, hp⟩ := hT_conn.exists_isPath w l
      have hend := IsTree.isEndpath_of_mem_branchLeaves hT hlw_bl hp
      have hdist_le : T.dist l w' ≤ T.dist w l := by
        have h1 := (overdominates_iff_dist_of_connected hT_conn).mp hw'X.2
        rw [SimpleGraph.dist_comm] at h1; rw [SimpleGraph.dist_comm (u := w)]; omega
      have hw'_p : w' ∈ p.support := IsTree.mem_support_of_dist_le_endpath hT hlw_bl hp hdist_le
      rw [Set.mem_singleton_iff]; by_contra hww'
      have hw'l : w' ≠ l := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw'X.1 (h ▸ hl)
      exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
        (hend.2.2 w' hw'_p hww' hw'l) hw'X.1
    · refine Or.inr ⟨Set.eq_empty_iff_forall_notMem.mpr fun l₁ hl₁ ↦
        hlw_bl (huniv l₁ hl₁ ▸ hl₁), fun w' hw'X hww' ↦ ?_⟩
      have h1 := hge1 w' hw'X; have h2 := hne2 w' hw'X
      have hne1 : f l ≠ T.dist l w' + 1 := fun hfl_w' ↦ by
        have hr3 : 3 ≤ f l := by
          by_contra hlt; push Not at hlt
          have hlw : l ≠ w := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hwX.1 (h ▸ hl)
          have hlw' : l ≠ w' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw'X.1 (h ▸ hl)
          have hd_w := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlw)
          have hd_w' := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hlw')
          exact hww' ((T.mem_leafSet_iff.mp hl).eq_of_adj
            (dist_eq_one_iff_adj.mp (by omega)) (dist_eq_one_iff_adj.mp (by omega)))
        exact false_of_two_nonLeaf_dist_sub_one hT hmin hl hr3 hww' (by omega) (by omega)
          (notMem_leafSet_of_mem_branchVertexSet hw'X.1)
          (notMem_leafSet_of_mem_branchVertexSet hwX.1)
      omega
  · push Not at hex
    have hge3 : ∀ w ∈ X, T.dist l w + 3 ≤ f l := fun w hwX ↦ by
      have h1 := hge1 w hwX; have h2 := hne2 w hwX; have h3 := hex w hwX; omega
    exact Or.inr ⟨hge3, ncard_fBoundary_eq_one_of_dist_add_three_le hT hmin hl hXne
      fun w hw hov ↦ hge3 w ⟨hw, hov⟩⟩

private lemma endpath_boundary_setup [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) {l v b' l' : V} (hl : l ∈ T.leafSet)
    (hv_bd : v ∈ fBoundary T f l) (hb' : b' ∈ T.branchVertexSet) (hl' : l' ∈ branchLeaves T b')
    {p' : T.Walk b' l'} (hp' : p'.IsPath) (hvp' : v ∈ p'.support) (hvb' : v ≠ b')
    (hXne : {w ∈ T.branchVertexSet | Overdominates T f l w}.Nonempty) :
    l' ≠ l ∧ Overdominates T f l b' ∧
      (∀ z ∈ p'.support, T.dist l z = T.dist l b' + T.dist b' z) ∧
      f l' = T.dist v l' ∧ ∀ z ∈ p'.support, z ≠ l' → f z = 0 := by
  have hT_conn := hT.connected; have hend' := IsTree.isEndpath_of_mem_branchLeaves hT hl' hp'
  have hdlv : T.dist l v = f l := (mem_fBoundary_iff_dist hT_conn).mp hv_bd
  have hl'l : l' ≠ l := by
    intro hl'_eq; subst hl'_eq; obtain ⟨w, hw_br, hw_ov⟩ := hXne
    have hdlw : T.dist l' w < f l' := by
      rw [SimpleGraph.dist_comm]; exact (overdominates_iff_dist_of_connected hT_conn).mp hw_ov
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
    have hdlb' : T.dist l' v ≤ T.dist b' l' := by
      rw [SimpleGraph.dist_comm (u := l') (v := v)]; omega
    have hwb' : w ≠ b' := fun h ↦ by
      rw [h, SimpleGraph.dist_comm] at hdlw; omega
    have hw_p' : w ∈ p'.support := IsTree.mem_support_of_dist_le_endpath hT hl' hp' (by omega)
    have hwl' : w ≠ l' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hw_br (h ▸ hl'.1)
    exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
      (hend'.2.2 w hw_p' hwb' hwl') hw_br
  have hl_not_p' : l ∉ p'.support := fun hm ↦ by
    have hlb' : l ≠ b' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb' (h ▸ hl)
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (hend'.2.2 l hm hlb' hl'l.symm) hl
  have hdist_lp' : ∀ z ∈ p'.support, T.dist l z = T.dist l b' + T.dist b' z := fun z hz ↦
    dist_from_notMem_endpath hT hend' hl_not_p' hz
  have hdb'v_pos : 1 ≤ T.dist b' v := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hvb'.symm)
  have hdlb'_lt : T.dist l b' < f l := by rw [hdist_lp' v hvp'] at hdlv; omega
  have hov_b' : Overdominates T f l b' := (overdominates_iff_dist_of_connected hT_conn).mpr
    (by rw [SimpleGraph.dist_comm]; exact hdlb'_lt)
  have hl_pos : l ∈ posSet f := hov_b'.pos
  have hfl'_eq : f l' = T.dist v l' := by
    by_cases hvl' : v = l'
    · subst hvl'; simp [eq_zero_of_mem_fNeighborhood_ne hf.1 hl_pos
        (fBoundary_subset_fNeighborhood T f l hv_bd) hl'l]
    · have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
      have hdv_l'_pos : 1 ≤ T.dist v l' := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hvl')
      have hdlv' := hdist_lp' v hvp'
      have hdll' : f l < T.dist l l' := by rw [hdist_lp' l' p'.end_mem_support]; omega
      have hnhear : ¬ Hears T f l' l := fun hh ↦ by
        have hle := ((hears_iff_dist_of_connected hT_conn).mp hh).2
        rw [SimpleGraph.dist_comm] at hle; omega
      obtain ⟨_, b₀, hb₀_bd, ⟨q, hq, hbq⟩, hfl'⟩ := IsAlphaBnBroadcast.leaf_of_mem_branchLeaves
        hT hf hl hb' hov_b'.hears hl' hnhear
      have hpq : q = p'.reverse := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path l' b').elim ⟨q, hq⟩ ⟨p'.reverse, hp'.reverse⟩)
      have hb₀_supp : b₀ ∈ p'.support := by
        rw [hpq, Walk.support_reverse, List.mem_reverse] at hbq; exact hbq
      have hdlb0 : T.dist l b₀ = f l := (mem_fBoundary_iff_dist hT_conn).mp hb₀_bd
      have hdlb0' := hdist_lp' b₀ hb₀_supp
      have hb0_eq : b₀ = v := by
        obtain ⟨i₀, hbi₀, hi₀⟩ := Walk.mem_support_iff_exists_getVert.mp hb₀_supp
        obtain ⟨iv, hviv, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp hvp'
        have di0 := IsTree.dist_getVert_of_isPath hT hp' hi₀
        have div := IsTree.dist_getVert_of_isPath hT hp' hiv
        rw [hbi₀] at di0; rw [hviv] at div; rw [← hbi₀, ← hviv, show i₀ = iv by omega]
      rw [hfl', hb0_eq]
  have hp'_zero : ∀ z ∈ p'.support, z ≠ l' → f z = 0 := fun z hz hzl' ↦ by
    by_cases hdzv : T.dist b' z ≤ T.dist b' v
    · have hdlz : T.dist l z ≤ f l := by rw [hdist_lp' z hz, ← hdlv, hdist_lp' v hvp']; omega
      exact eq_zero_of_mem_fNeighborhood_ne hf.1 hl_pos
        ((mem_fNeighborhood_iff_dist hT_conn).mpr hdlz) fun h ↦ hl_not_p' (h ▸ hz)
    · have hadd_z := IsTree.dist_add_dist_eq_of_mem_support hT hp' hz
      have hadd_v := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
      have hdzl' : T.dist z l' < f l' := by omega
      exact eq_zero_of_mem_fNeighborhood_ne hf.1 (by omega : 0 < f l')
        ((mem_fNeighborhood_iff_dist hT_conn).mpr (by rw [SimpleGraph.dist_comm]; omega)) hzl'
  exact ⟨hl'l, hov_b', hdist_lp', hfl'_eq, hp'_zero⟩

private lemma notMem_leaf_notMem_extDegTwo_of_case_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hmin : IsMinBranchBroadcast T f) {l v b' l' : V}
    (hl : l ∈ T.leafSet) (hv_bd : v ∈ fBoundary T f l) (hb' : b' ∈ T.branchVertexSet)
    (hl' : l' ∈ branchLeaves T b') {p' : T.Walk b' l'} (hp' : p'.IsPath)
    (hvp' : v ∈ p'.support) (hvb' : v ≠ b')
    (hcase1 : ∃ w ∈ {w ∈ T.branchVertexSet | Overdominates T f l w}, f l = T.dist l w + 1 ∧
      ((branchLeaves T w = {l} ∧ {w ∈ T.branchVertexSet | Overdominates T f l w} = {w}) ∨
       (branchLeaves T w = ∅ ∧ ∀ w' ∈ {w ∈ T.branchVertexSet | Overdominates T f l w},
          w' ≠ w → T.dist l w' + 3 ≤ f l))) :
    False := by
  classical
  rcases hmin with ⟨hf, hgt, hmin_prop⟩; have hT_conn := hT.connected
  obtain ⟨w, hwX, hfl_w, hdisj_w⟩ := hcase1
  obtain ⟨hl'l, hov_b', hdist_lp', hfl'_eq, hp'_zero⟩ :=
    endpath_boundary_setup hT hf hl hv_bd hb' hl' hp' hvp' hvb' ⟨w, hwX⟩
  have hwb' : w ≠ b' := by
    rintro rfl; rcases hdisj_w with ⟨hL, _⟩ | ⟨hL, _⟩
    · exact hl'l (Set.mem_singleton_iff.mp (hL ▸ hl'))
    · exact Set.notMem_empty l' (hL ▸ hl')
  have h3_b' : T.dist l b' + 3 ≤ f l := by
    rcases hdisj_w with ⟨_, hX⟩ | ⟨_, hge3⟩
    · exact absurd (Set.mem_singleton_iff.mp (hX ▸ ⟨hb', hov_b'⟩)).symm hwb'
    · exact hge3 b' ⟨hb', hov_b'⟩ hwb'.symm
  have hdlv : T.dist l v = f l := (mem_fBoundary_iff_dist hT_conn).mp hv_bd
  have hdb'v : T.dist b' v = f l - T.dist l b' := by have := hdist_lp' v hvp'; omega
  have hdb'l'_ge : T.dist b' v ≤ p'.length := by
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
    rw [hT.dist_eq_length_of_isPath hp'] at hadd; omega
  let k := f l - 2 - T.dist l b'; let x := p'.getVert k
  have hdx_b' : T.dist b' x = k := IsTree.dist_getVert_of_isPath hT hp' (by omega)
  have hdx_l' : T.dist x l' = T.dist v l' + 2 := by
    have h1 := IsTree.dist_getVert_end_of_isPath hT hp' k
    have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
    rw [hT.dist_eq_length_of_isPath hp'] at hadd; change T.dist x l' = p'.length - k at h1; omega
  have hx_l : T.dist l x = f l - 2 := by
    rw [hdist_lp' x (p'.getVert_mem_support k), hdx_b']; omega
  obtain ⟨g, hg_alpha, hg_gt, hsub_ov⟩ := update_leaf_endpath_props hT hf hgt x w hl hov_b'.pos
    hb' hl' hl'l hp' (p'.getVert_mem_support k) (by omega) hx_l (by omega)
    (by rw [hfl'_eq, hdx_l']; omega) hp'_zero (by omega) (by omega)
  have hsub_er : overdominatedBranchFinset T g ⊆ (overdominatedBranchFinset T f).erase w :=
    fun b hb ↦ Finset.mem_erase.mpr ⟨(hsub_ov b hb).2, (hsub_ov b hb).1⟩
  have hw_mem : w ∈ overdominatedBranchFinset T f :=
    mem_overdominatedBranchFinset.mpr ⟨hwX.1, l, hwX.2⟩
  have hlt_card := (Finset.card_le_card hsub_er).trans_lt (Finset.card_erase_lt_of_mem hw_mem)
  have hle_card := (hmin_prop g hg_alpha hg_gt).1; omega

private lemma notMem_leaf_notMem_extDegTwo_of_case_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hb : 2 ≤ branchNum T)
    {l v b' l' : V} (hl : l ∈ T.leafSet) (hv_bd : v ∈ fBoundary T f l)
    (hb' : b' ∈ T.branchVertexSet) (hl' : l' ∈ branchLeaves T b') {p' : T.Walk b' l'}
    (hp' : p'.IsPath) (hvp' : v ∈ p'.support) (hvb' : v ≠ b')
    (hXne : {w ∈ T.branchVertexSet | Overdominates T f l w}.Nonempty)
    (hge3 : ∀ w ∈ T.branchVertexSet, Overdominates T f l w → T.dist l w + 3 ≤ f l)
    (hncard : (fBoundary T f l).ncard = 1) :
    False := by
  classical
  have hT_conn := hT.connected
  obtain ⟨hl'l, hov_b', hdist_lp', hfl'_eq, hp'_zero⟩ :=
    endpath_boundary_setup hT hf hl hv_bd hb' hl' hp' hvp' hvb' hXne
  have hbd_eq : fBoundary T f l = {v} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hncard
    exact (Set.mem_singleton_iff.mp (ha ▸ hv_bd)) ▸ ha
  have hdlb'_lt : T.dist l b' + 3 ≤ f l := hge3 b' hb' hov_b'
  have hlb' : l ≠ b' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb' (h ▸ hl)
  have : Nontrivial V := ⟨⟨l, b', hlb'⟩⟩
  by_cases hvl' : v = l'
  · subst v
    have h2pos := IsAlphaBnBroadcast.two_le_card_posFinset_of_one_le_branchNum hT (by omega) hf
    have hnonsing : ¬ ∃ u, posSet f = {u} := by
      rintro ⟨u, hu⟩; obtain ⟨a, ha, b, hb_pos, hab⟩ := two_le_card_posFinset_iff.mp h2pos
      exact hab ((Set.mem_singleton_iff.mp (hu ▸ ha)).trans
        (Set.mem_singleton_iff.mp (hu ▸ hb_pos)).symm)
    have hmax := ((isMaximalBnIndep_iff_isDominating_and hT_conn hf.1).mp hf.isMaximalBnIndep).2
    obtain ⟨x, hxB, hxPB⟩ := hmax.resolve_left hnonsing l hov_b'.pos
    have hxl' : x = l' := Set.mem_singleton_iff.mp (hbd_eq ▸ hxB); subst x
    rw [mem_fPrivateBoundary_iff] at hxPB
    have hex : ∃ u, Hears T (Function.update f l (f l - 1)) l' u := by
      by_contra hno; exact hxPB ⟨fBoundary_subset_fNeighborhood T f l hv_bd, hno⟩
    obtain ⟨u, hu⟩ := hex
    have hul : u ≠ l := by
      intro hul_eq; subst u
      rw [hears_iff, Function.update_self, ← (hT_conn l' l).coe_dist_eq_edist,
        Nat.cast_le, SimpleGraph.dist_comm] at hu
      have hdlv := (mem_fBoundary_iff_dist hT_conn).mp hv_bd; omega
    rw [hears_iff, Function.update_of_ne hul] at hu
    have hu_pos : u ∈ posSet f := hu.1
    have hduv_le : T.dist u l' ≤ f u := by
      rw [SimpleGraph.dist_comm]; exact ((hears_iff_dist_of_connected hT_conn).mp hu).2
    have hul' : u ≠ l' := fun h ↦ by
      have h0 := eq_zero_of_mem_fNeighborhood_ne hf.1 hov_b'.pos
        (fBoundary_subset_fNeighborhood T f l hv_bd) hl'l
      rw [h, mem_posSet_iff] at hu_pos; omega
    have hp'_nil : ¬ p'.Nil := Walk.not_nil_of_ne (fun h ↦ hvb' h.symm)
    let n := p'.penultimate; have hadj_nl' : T.Adj n l' := p'.adj_penultimate hp'_nil
    have hdn_l : T.dist l n = f l - 1 := by
      have hdlv := (mem_fBoundary_iff_dist hT_conn).mp hv_bd
      have h1 := IsTree.dist_getVert_of_isPath hT hp' (by omega : p'.length - 1 ≤ p'.length)
      have h2 := hT.dist_eq_length_of_isPath hp'
      have hdn := hdist_lp' n (p'.getVert_mem_support (p'.length - 1))
      have hdv := hdist_lp' l' p'.end_mem_support; change T.dist b' n = p'.length - 1 at h1; omega
    obtain ⟨q, hq⟩ := hT_conn.exists_isPath u l'
    have hq_nil : ¬ q.Nil := Walk.not_nil_of_ne hul'
    have hqn : q.penultimate = n := (T.mem_leafSet_iff.mp hl'.1).eq_of_adj
      (q.adj_penultimate hq_nil).symm hadj_nl'.symm
    have hdun : T.dist u n + 1 = T.dist u l' := by
      have hdn_u : T.dist u q.penultimate + 1 = T.dist u l' := by
        rw [hT.dist_eq_length_of_isPath hq.dropLast, hT.dist_eq_length_of_isPath hq]
        exact q.length_dropLast_add_one hq_nil
      rwa [← hqn]
    have hl_pos : 0 < f l := mem_posSet_iff.mp hov_b'.pos
    have hnu : n ∈ fNeighborhood T f u := (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)
    have hnl : n ∈ fNeighborhood T f l := (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)
    have hbd := (hf.1.2 u hu_pos l hov_b'.pos hul ⟨hnu, hnl⟩).2
    rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
  · have hend' := IsTree.isEndpath_of_mem_branchLeaves hT hl' hp'
    let H := T.induce ({b'}ᶜ : Set V)
    let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b'
    let comp : ∀ x : V, x ≠ b' → H.ConnectedComponent := fun x hx ↦
      H.connectedComponentMk ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
    have hcomp_congr : ∀ {x y : V} (hx : x ≠ b') (hy : y ≠ b'), x = y → comp x hx = comp y hy :=
      fun _ _ h ↦ by subst h; rfl
    have hl'b' : l' ≠ b' := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb' (h ▸ hl'.1)
    let C₁ := comp l hlb'; let C₂ := comp l' hl'b'
    obtain ⟨q_l, hql⟩ := hT_conn.exists_isPath b' l
    have hql_nil : ¬ q_l.Nil := Walk.not_nil_of_ne hlb'.symm
    have hp'_nil : ¬ p'.Nil := Walk.not_nil_of_ne hl'b'.symm
    have hl_not_p' : l ∉ p'.support := fun hm ↦
      Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (hend'.2.2 l hm hlb' hl'l.symm) hl
    have hC12 : C₁ ≠ C₂ := fun heq ↦ by
      have hq_len1 : 1 ≤ q_l.length := Walk.not_nil_iff_lt_length.mp hql_nil
      have hp_len1 : 1 ≤ p'.length := Walk.not_nil_iff_lt_length.mp hp'_nil
      obtain ⟨_, _, hc1⟩ := mem_supp_complComp_of_isPath hql le_rfl hq_len1
      obtain ⟨hp1_ne, _, hc2⟩ := mem_supp_complComp_of_isPath hp' le_rfl hp_len1
      have hce : e ⟨q_l.getVert 1, by simpa using q_l.adj_getVert_succ hq_len1⟩ =
          e ⟨p'.getVert 1, by simpa using p'.adj_getVert_succ hp_len1⟩ := by
        rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
          TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
        exact hc1.trans (heq.trans hc2.symm)
      have hsnd_eq : q_l.getVert 1 = p'.getVert 1 := congrArg (fun n : ↥(T.neighborSet b') ↦ n.1)
        (e.injective hce)
      exact hp1_ne (isPath_inter_endpath_eq_singleton hT hend' hl_not_p' hql.reverse
        (p'.getVert 1) (by simpa [Walk.support_reverse] using
          (hsnd_eq ▸ q_l.getVert_mem_support 1)) (p'.getVert_mem_support 1))
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hb'
    obtain ⟨y, hby, hC_y⟩ : ∃ y : V, ∃ hby : T.Adj b' y,
        e ⟨y, hby⟩ ≠ C₁ ∧ e ⟨y, hby⟩ ≠ C₂ := by
      have hn12 : (⟨u₁, hu₁⟩ : ↥(T.neighborSet b')) ≠ ⟨u₂, hu₂⟩ :=
        fun h ↦ h12 (congrArg Subtype.val h)
      have hn13 : (⟨u₁, hu₁⟩ : ↥(T.neighborSet b')) ≠ ⟨u₃, hu₃⟩ :=
        fun h ↦ h13 (congrArg Subtype.val h)
      have hn23 : (⟨u₂, hu₂⟩ : ↥(T.neighborSet b')) ≠ ⟨u₃, hu₃⟩ :=
        fun h ↦ h23 (congrArg Subtype.val h)
      have hy_ex : ∀ a b : ↥(T.neighborSet b'), ∃ n : ↥(T.neighborSet b'), n ≠ a ∧ n ≠ b := by
        intro a b; by_cases h1 : (⟨u₁, hu₁⟩ : ↥(T.neighborSet b')) = a
        · by_cases h2 : (⟨u₂, hu₂⟩ : ↥(T.neighborSet b')) = b
          · exact ⟨⟨u₃, hu₃⟩, h1 ▸ hn13.symm, h2 ▸ hn23.symm⟩
          · exact ⟨⟨u₂, hu₂⟩, h1 ▸ hn12.symm, h2⟩
        · by_cases h1b : (⟨u₁, hu₁⟩ : ↥(T.neighborSet b')) = b
          · by_cases h2 : (⟨u₂, hu₂⟩ : ↥(T.neighborSet b')) = a
            · exact ⟨⟨u₃, hu₃⟩, h2 ▸ hn23.symm, h1b ▸ hn13.symm⟩
            · exact ⟨⟨u₂, hu₂⟩, h2, h1b ▸ hn12.symm⟩
          · exact ⟨⟨u₁, hu₁⟩, h1, h1b⟩
      obtain ⟨n, hna, hnb⟩ := hy_ex (e.symm C₁) (e.symm C₂)
      exact ⟨n.1, n.2, fun h ↦ hna (e.injective (h.trans (e.apply_symm_apply C₁).symm)),
        fun h ↦ hnb (e.injective (h.trans (e.apply_symm_apply C₂).symm))⟩
    let C₃ := e ⟨y, hby⟩; have hyb' : y ≠ b' := (T.ne_of_adj hby).symm
    have hy_C3 : comp y hyb' = C₃ :=
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT b' ⟨y, hby⟩).symm
    have hC3_bound : ∀ z : V, ∀ hzb' : z ≠ b', comp z hzb' = C₃ → T.dist l z < f l := by
      intro z hzb' hzC; by_contra hge; push Not at hge
      have hne_1z : comp l hlb' ≠ comp z hzb' := by rw [hzC]; exact hC_y.1.symm
      have hdz_l : T.dist l z = T.dist l b' + T.dist b' z :=
        dist_eq_add_of_complComp_ne hT hlb' hzb' hne_1z
      obtain ⟨r, hr⟩ := hT_conn.exists_isPath l z
      have hr_len : f l ≤ r.length := by rwa [← hT.dist_eq_length_of_isPath hr]
      have hv'_eq : r.getVert (f l) = v := Set.mem_singleton_iff.mp <| hbd_eq ▸
        ((mem_fBoundary_iff_dist hT_conn).mpr (IsTree.dist_getVert_of_isPath hT hr hr_len))
      have hv_supp : v ∈ r.support := hv'_eq ▸ r.getVert_mem_support (f l)
      have hb'_supp : b' ∈ r.support := by
        rw [IsTree.mem_support_iff_dist_add_dist_eq hT hr, SimpleGraph.dist_comm (u := b'),
          SimpleGraph.dist_comm (u := z) (v := b'), hdz_l]
      have hv_comp : comp v hvb' = C₂ := by
        obtain ⟨iv, hviv, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp hvp'
        have hiv1 : 1 ≤ iv := Nat.pos_of_ne_zero fun h ↦ hvb' (by rw [← hviv, h, Walk.getVert_zero])
        obtain ⟨h1, _, hcv⟩ := mem_supp_complComp_of_isPath hp' hiv1 hiv
        exact (hcomp_congr hvb' h1 hviv.symm).trans hcv
      have hvz_comp : comp v hvb' = C₃ := by
        have hdrop : (r.dropUntil b' hb'_supp).IsPath := hr.dropUntil hb'_supp
        have hv_drop : v ∈ (r.dropUntil b' hb'_supp).support := by
          by_contra hv_not
          have hv_take : v ∈ (r.takeUntil b' hb'_supp).support := by
            have hm : v ∈ ((r.takeUntil b' hb'_supp).append (r.dropUntil b' hb'_supp)).support := by
              rwa [r.take_spec hb'_supp]
            exact (Walk.mem_support_append_iff _ _).mp hm |>.resolve_right hv_not
          have hadd := IsTree.dist_add_dist_eq_of_mem_support hT (hr.takeUntil hb'_supp) hv_take
          have hdlv := (mem_fBoundary_iff_dist hT_conn).mp hv_bd; omega
        obtain ⟨iv, hviv, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp hv_drop
        have hiv1 : 1 ≤ iv := Nat.pos_of_ne_zero fun h ↦ hvb' (by rw [← hviv, h, Walk.getVert_zero])
        obtain ⟨h1, _, hcv⟩ := mem_supp_complComp_of_isPath hdrop hiv1 hiv
        exact (hcomp_congr hvb' h1 hviv.symm).trans (hcv.trans hzC)
      exact hC_y.2 (hvz_comp.symm.trans hv_comp)
    have hC3_zero : ∀ z : V, ∀ hzb' : z ≠ b', comp z hzb' = C₃ → f z = 0 := fun z hzb' hzC ↦
      eq_zero_of_mem_fNeighborhood_ne hf.1 hov_b'.pos
        ((mem_fNeighborhood_iff_dist hT_conn).mpr (hC3_bound z hzb' hzC).le)
        fun h ↦ hC_y.1 (hzC.symm.trans (hcomp_congr hzb' hlb' h))
    have hy_C3_zero : f y = 0 := hC3_zero y hyb' hy_C3
    have hb'_zero : f b' = 0 := eq_zero_of_mem_fNeighborhood_ne hf.1 hov_b'.pos
      ((mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)) hlb'.symm
    have hly : l ≠ y := fun h ↦ hC_y.1 (hy_C3.symm.trans (hcomp_congr hyb' hlb' h.symm))
    have hl'y : l' ≠ y := fun h ↦ hC_y.2 (hy_C3.symm.trans (hcomp_congr hyb' hl'b' h.symm))
    let g : V → ℕ := fun u ↦
      if u = l then T.dist l b' else if u = l' then T.dist b' l' else if u = y then 1 else f u
    have hgl : g l = T.dist l b' := by simp [g]
    have hgl' : g l' = T.dist b' l' := by simp [g, hl'l]
    have hgy : g y = 1 := by simp [g, hly.symm, hl'y.symm]
    have hg_other : ∀ {u : V}, u ≠ l → u ≠ l' → u ≠ y → g u = f u := fun {u} hul hul' huy ↦ by
      simp [g, hul, hul', huy]
    have hg_bc : IsBroadcast T g := fun u ↦ by
      dsimp only [g]; split_ifs with hul hul' huy
      · rw [hul]; exact dist_le_compEccent hT_conn
      · rw [hul', SimpleGraph.dist_comm]; exact dist_le_compEccent hT_conn
      · rw [huy]; exact one_le_compEccent_of_connected hT_conn y
      · exact hf.1.1 u
    have hNl_sub : ∀ z ∈ fNeighborhood T g l, z = b' ∨ ∃ hzb' : z ≠ b', comp z hzb' = C₁ :=
      fun z hz ↦ fNeighborhood_complComp_of_eq_dist hT hlb' hgl hz
    have hNl'_sub : ∀ z ∈ fNeighborhood T g l', z ∈ p'.support ∧
        (z = b' ∨ ∃ hzb' : z ≠ b', comp z hzb' = C₂) := by
      intro z hz
      have hdz : T.dist l' z ≤ T.dist b' l' := by
        simpa [mem_fNeighborhood_iff_dist hT_conn, hgl'] using hz
      have hz_p' : z ∈ p'.support := IsTree.mem_support_of_dist_le_endpath hT hl' hp' hdz
      refine ⟨hz_p', ?_⟩; by_cases hzb' : z = b'
      · exact Or.inl hzb'
      · refine Or.inr ⟨hzb', ?_⟩
        obtain ⟨iz, hziz, hiz⟩ := Walk.mem_support_iff_exists_getVert.mp hz_p'
        have hiz1 : 1 ≤ iz := Nat.pos_of_ne_zero fun h ↦ hzb' (by rw [← hziz, h, Walk.getVert_zero])
        obtain ⟨h1, _, hcz⟩ := mem_supp_complComp_of_isPath hp' hiz1 hiz
        exact (hcomp_congr hzb' h1 hziz.symm).trans hcz
    have hNy_sub : ∀ z ∈ fNeighborhood T g y, z = b' ∨ ∃ hzb' : z ≠ b', comp z hzb' = C₃ := by
      intro z hz; exact (fNeighborhood_complComp_of_eq_dist hT hyb'
        (by rw [hgy, dist_eq_one_iff_adj.mpr hby.symm]) hz).imp_right
        fun ⟨hzb', hcz⟩ ↦ ⟨hzb', hcz.trans hy_C3⟩
    have hg_bn : IsBnIndep T g := by
      refine isBnIndep_iff.mpr ⟨hg_bc, fun a ha b hb hab z ⟨hza, hzb⟩ ↦ ?_⟩
      have hpair_top : ∀ {a₀ b₀ : V} (Ca Cb : H.ConnectedComponent), Ca ≠ Cb →
          (∀ w ∈ fNeighborhood T g a₀, w = b' ∨ ∃ hwb' : w ≠ b', comp w hwb' = Ca) →
          (∀ w ∈ fNeighborhood T g b₀, w = b' ∨ ∃ hwb' : w ≠ b', comp w hwb' = Cb) →
          T.dist a₀ b' = g a₀ → T.dist b₀ b' = g b₀ →
          z ∈ fNeighborhood T g a₀ → z ∈ fNeighborhood T g b₀ →
          z ∈ fBoundary T g a₀ ∩ fBoundary T g b₀ := by
        intro a₀ b₀ Ca Cb hCab hNa hNb hda hdb hza₀ hzb₀
        rcases hNa z hza₀ with rfl | ⟨hzb', hcza⟩
        · exact ⟨(mem_fBoundary_iff_dist hT_conn).mpr hda, (mem_fBoundary_iff_dist hT_conn).mpr hdb⟩
        · rcases hNb z hzb₀ with rfl | ⟨_, hczb⟩
          · exact absurd rfl hzb'
          · exact absurd (hcza.symm.trans hczb) hCab
      have hcross_other : ∀ {a₀ b₀ : V}, a₀ ∈ ({l, l', y} : Set V) → b₀ ∈ posSet g →
          b₀ ∉ ({l, l', y} : Set V) →
          z ∈ fNeighborhood T g a₀ → z ∈ fNeighborhood T g b₀ → False := by
        intro a₀ b₀ ha₀ hb₀_pos hb₀_not hza₀ hzb₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb₀_not
        have hb0_f : b₀ ∈ posSet f := by
          rw [mem_posSet_iff, hg_other hb₀_not.1 hb₀_not.2.1 hb₀_not.2.2] at hb₀_pos; exact hb₀_pos
        have hb0_b' : b₀ ≠ b' := fun h ↦ by rw [h, mem_posSet_iff, hb'_zero] at hb0_f; omega
        have hdz_b0 : T.dist b₀ z ≤ f b₀ := by
          simpa [mem_fNeighborhood_iff_dist hT_conn,
            hg_other hb₀_not.1 hb₀_not.2.1 hb₀_not.2.2] using hzb₀
        have hb'_contr : T.dist b₀ b' ≤ f b₀ → False := fun hle ↦ by
          have hbd := (hf.1.2 b₀ hb0_f l hov_b'.pos hb₀_not.1
            ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hle,
             (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)⟩).2
          rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
        rcases ha₀ with ha₀_l | ha₀_l' | ha₀_y
        · rw [ha₀_l] at hza₀
          have hdz_l : T.dist l z ≤ T.dist l b' := by
            simpa [mem_fNeighborhood_iff_dist hT_conn, hgl] using hza₀
          have hbd := (hf.1.2 b₀ hb0_f l hov_b'.pos hb₀_not.1
            ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdz_b0,
             (mem_fNeighborhood_iff_dist hT_conn).mpr (by omega)⟩).2
          rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
        · rw [ha₀_l'] at hza₀; obtain ⟨hz_p', _⟩ := hNl'_sub z hza₀
          have hb0_not_p' : b₀ ∉ p'.support := fun hm ↦ by
            have := hp'_zero b₀ hm hb₀_not.2.1; rw [mem_posSet_iff] at hb0_f; omega
          have hdbz := dist_from_notMem_endpath hT hend' hb0_not_p' hz_p'
          exact hb'_contr (by omega)
        · rw [ha₀_y] at hza₀
          rcases hNy_sub z hza₀ with rfl | ⟨hzb', hcz⟩
          · exact hb'_contr hdz_b0
          · have hneC : comp b₀ hb0_b' ≠ C₃ := fun h ↦ by
              have := hC3_zero b₀ hb0_b' h; rw [mem_posSet_iff] at hb0_f; omega
            have hne_bz : comp b₀ hb0_b' ≠ comp z hzb' := by rw [hcz]; exact hneC
            have hdbz := dist_eq_add_of_complComp_ne hT hb0_b' hzb' hne_bz
            rw [SimpleGraph.dist_comm (u := b')] at hdbz; exact hb'_contr (by omega)
      by_cases ha_in : a ∈ ({l, l', y} : Set V) <;> by_cases hb_in : b ∈ ({l, l', y} : Set V)
      · have hgl'c : T.dist l' b' = g l' := by rw [hgl', SimpleGraph.dist_comm]
        have hgyc : T.dist y b' = g y := by rw [hgy, dist_eq_one_iff_adj.mpr hby.symm]
        rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hpair_top C₁ C₂ hC12 hNl_sub (fun w hw ↦ (hNl'_sub w hw).2) hgl.symm hgl'c hza hzb
        · exact hpair_top C₁ C₃ hC_y.1.symm hNl_sub hNy_sub hgl.symm hgyc hza hzb
        · exact hpair_top C₂ C₁ hC12.symm (fun w hw ↦ (hNl'_sub w hw).2)
            hNl_sub hgl'c hgl.symm hza hzb
        · exact absurd rfl hab
        · exact hpair_top C₂ C₃ hC_y.2.symm (fun w hw ↦ (hNl'_sub w hw).2)
            hNy_sub hgl'c hgyc hza hzb
        · exact hpair_top C₃ C₁ hC_y.1 hNy_sub hNl_sub hgyc hgl.symm hza hzb
        · exact hpair_top C₃ C₂ hC_y.2 hNy_sub (fun w hw ↦ (hNl'_sub w hw).2)
            hgyc hgl'c hza hzb
        · exact absurd rfl hab
      · exact False.elim (hcross_other ha_in hb hb_in hza hzb)
      · exact False.elim (hcross_other hb_in ha ha_in hzb hza)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_in hb_in
        have ha_f : a ∈ posSet f :=
          mem_posSet_iff.mpr (by rw [← hg_other ha_in.1 ha_in.2.1 ha_in.2.2]; exact ha)
        have hb_f : b ∈ posSet f :=
          mem_posSet_iff.mpr (by rw [← hg_other hb_in.1 hb_in.2.1 hb_in.2.2]; exact hb)
        simpa [mem_fBoundary_iff, hg_other ha_in.1 ha_in.2.1 ha_in.2.2,
          hg_other hb_in.1 hb_in.2.1 hb_in.2.2] using hf.1.2 a ha_f b hb_f hab
            ⟨by simpa [mem_fNeighborhood_iff, hg_other ha_in.1 ha_in.2.1 ha_in.2.2] using hza,
             by simpa [mem_fNeighborhood_iff, hg_other hb_in.1 hb_in.2.1 hb_in.2.2] using hzb⟩
    have hlt_wt : broadcastWeight f < broadcastWeight g := by
      rw [broadcastWeight_def, broadcastWeight_def,
        ← Finset.sum_sdiff (Finset.subset_univ ({l, l', y} : Finset V)),
        ← Finset.sum_sdiff (Finset.subset_univ ({l, l', y} : Finset V))]
      have hrest : ∑ u ∈ Finset.univ \ {l, l', y}, g u = ∑ u ∈ Finset.univ \ {l, l', y}, f u :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hmem := (Finset.mem_sdiff.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          exact hg_other hmem.1 hmem.2.1 hmem.2.2
      have hsum_f : ∑ u ∈ ({l, l', y} : Finset V), f u = f l + f l' + f y := by
        rw [Finset.sum_insert (by simp [hl'l.symm, hly]), Finset.sum_pair hl'y, add_assoc]
      have hsum_g : ∑ u ∈ ({l, l', y} : Finset V), g u = g l + g l' + g y := by
        rw [Finset.sum_insert (by simp [hl'l.symm, hly]), Finset.sum_pair hl'y, add_assoc]
      have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hp' hvp'
      have hdlv := (mem_fBoundary_iff_dist hT_conn).mp hv_bd
      have hdlv' := hdist_lp' v hvp'
      rw [hrest, hsum_f, hsum_g, hgl, hgl', hgy, hfl'_eq, hy_C3_zero]; omega
    have hle_wt := hg_bn.broadcastWeight_le; rw [hf.2] at hlt_wt; omega

/-- In a finite tree with at least two branch vertices, there exists an `α_bn(T)`-broadcast whose
values greater than `1` are supported on leaves, minimizing the number of overdominated branch
vertices, and satisfying the branch-overdomination dichotomy at every leaf overdominating at least
one branch vertex. -/
theorem IsTree.exists_isAlphaBnBroadcast_branch_cases [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 2 ≤ branchNum T) :
    ∃ f : V → ℕ,
      IsAlphaBnBroadcast T f ∧
      gtOneSet f ⊆ T.leafSet ∧
      (∀ g : V → ℕ, IsAlphaBnBroadcast T g → gtOneSet g ⊆ T.leafSet →
        (overdominatedBranchFinset T f).card ≤ (overdominatedBranchFinset T g).card) ∧
      ∀ l ∈ T.leafSet,
        let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
        X.Nonempty →
          (∀ v ∈ fBoundary T f l, v ∉ T.leafSet ∧ v ∉ extDegTwoSet T) ∧
          ((∃ w ∈ X, f l = T.dist l w + 1 ∧
              ((branchLeaves T w = {l} ∧ X = {w}) ∨
               (branchLeaves T w = ∅ ∧ ∀ w' ∈ X, w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
            ((∀ w ∈ X, T.dist l w + 3 ≤ f l) ∧ (fBoundary T f l).ncard = 1)) := by
  obtain ⟨f, hmin⟩ := exists_isMinBranchBroadcast hT
  refine ⟨f, hmin.1, hmin.2.1, fun g hg hgt ↦ (hmin.2.2 g hg hgt).1, fun l hl hXne ↦ ?_⟩
  have hdich := branch_cases_dichotomy_of_isMinBranchBroadcast hT hmin hl hXne
  refine ⟨fun v hv_bd ↦ ?_, hdich⟩
  have hb₀ : T.branchVertexSet.Nonempty :=
    (IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mpr (by omega)
  by_contra hbad
  have hmem_end : v ∈ T.leafSet ∨ v ∈ extDegTwoSet T := by tauto
  obtain ⟨b', hb', l', hl', p', hp', hvp', hvb'⟩ :
      ∃ b' ∈ T.branchVertexSet, ∃ l' ∈ branchLeaves T b',
        ∃ p' : T.Walk b' l', p'.IsPath ∧ v ∈ p'.support ∧ v ≠ b' := by
    rcases hmem_end with hvl | hve
    · obtain ⟨b', hb', hbl'⟩ := IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hvl
      obtain ⟨p', hp'⟩ := hT.connected.exists_isPath b' v
      exact ⟨b', hb', v, hbl', p', hp', p'.end_mem_support,
        fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb' (h ▸ hvl)⟩
    · obtain ⟨hv_deg, b', hb', l', hbl', p', hp', hvp'⟩ :=
        (IsTree.mem_extDegTwoSet_iff_exists_branchLeaf_path hT hb₀).mp hve
      exact ⟨b', hb', l', hbl', p', hp', hvp',
        fun h ↦ Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) (h ▸ hv_deg) hb'⟩
  rcases hdich with hcase1 | ⟨hge3, hncard⟩
  · exact notMem_leaf_notMem_extDegTwo_of_case_one hT hmin hl hv_bd hb' hl' hp' hvp' hvb' hcase1
  · exact notMem_leaf_notMem_extDegTwo_of_case_two hT hmin.1 hb hl hv_bd hb' hl' hp' hvp' hvb'
      hXne (fun w hw hov ↦ hge3 w ⟨hw, hov⟩) hncard

end BranchCases

/-! ### 4. General Tree Upper Bound -/

section TreeUpperBound

variable {V : Type*}

/-- For every finite tree `T` of order `n`, `α_bn(T) ≤ n - b(T) + ρ(T)`. -/
theorem IsTree.bnIndepBroadcastNum_le_card_sub_branchNum_add_rhoNum [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    bnIndepBroadcastNum T ≤ Fintype.card V - branchNum T + rhoNum T := by
  classical
  by_cases hb : 2 ≤ branchNum T
  · obtain ⟨f, hf, hgt, _, hcases⟩ := IsTree.exists_isAlphaBnBroadcast_branch_cases hT hb
    have hT_conn := hT.connected
    have hex_path : ∀ u ∈ posFinset f,
        ∃ (v : V) (p : T.Walk u v), p.IsPath ∧ p.length = f u ∧
          ∀ i ≤ f u, T.dist u (p.getVert i) = i := fun u _ ↦
      exists_isPath_length_eq_of_le_compEccent hT (hf.1.1 u)
    choose v_of p_of hp_of hp_len hp_dist using hex_path
    let S : V → Finset V := fun u ↦
      if hu : u ∈ posFinset f then (p_of u hu).support.toFinset.erase (v_of u hu) else ∅
    have hS_eq : ∀ {u : V} (hu : u ∈ posFinset f),
        S u = (p_of u hu).support.toFinset.erase (v_of u hu) := fun hu ↦ by
      simp only [S, hu, ↓reduceDIte]
    have hS_card : ∀ u ∈ posFinset f, (S u).card = f u := fun u hu ↦ by
      rw [hS_eq hu]; have hnd := (hp_of u hu).support_nodup
      have hv_mem : v_of u hu ∈ (p_of u hu).support.toFinset :=
        List.mem_toFinset.mpr (p_of u hu).end_mem_support
      rw [Finset.card_erase_of_mem hv_mem, List.toFinset_card_of_nodup hnd,
        Walk.length_support, hp_len u hu, Nat.add_sub_cancel]
    have hS_dist : ∀ {u : V} (hu : u ∈ posFinset f) {x : V}, x ∈ S u → T.dist u x < f u := by
      intro u hu x hx; rw [hS_eq hu, Finset.mem_erase, List.mem_toFinset] at hx
      obtain ⟨i, hxi, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx.2
      rw [hp_len u hu] at hi_le
      have hi_lt : i < f u := lt_of_le_of_ne hi_le fun hieq ↦ hx.1 <| by
        rw [← hxi, hieq, ← hp_len u hu, Walk.getVert_length]
      rw [← hxi, hp_dist u hu i hi_le]; exact hi_lt
    have hS_nonLeaf : ∀ {u : V} (hu : u ∈ posFinset f) {x : V},
        x ∈ S u → x ≠ u → x ∉ T.leafSet := by
      intro u hu x hx hxu hx_leaf; rw [hS_eq hu, Finset.mem_erase, List.mem_toFinset] at hx
      exact (isNonLeaf_of_internal_isPath (hp_of u hu) hx.2 hxu hx.1).not_isLeaf
        (T.mem_leafSet_iff.mp hx_leaf)
    have hS_disj : Set.PairwiseDisjoint (posFinset f : Set V) S := by
      intro u hu v hv huv; change Disjoint (S u) (S v); rw [Finset.disjoint_left]; intro x hxu hxv
      have hdx_u := hS_dist (Finset.mem_coe.mp hu) hxu
      have hdx_v := hS_dist (Finset.mem_coe.mp hv) hxv
      have hbd := (hf.1.2 u (mem_posFinset.mp (Finset.mem_coe.mp hu))
        v (mem_posFinset.mp (Finset.mem_coe.mp hv)) huv
        ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdx_u.le,
         (mem_fNeighborhood_iff_dist hT_conn).mpr hdx_v.le⟩).1
      rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
    let S_all := (posFinset f).biUnion S
    have hS_all_card : S_all.card = bnIndepBroadcastNum T := by
      rw [Finset.card_biUnion hS_disj, ← hf.2, broadcastWeight_eq_sum_posFinset]
      exact Finset.sum_congr rfl hS_card
    have hS_all_not_mem_of_bd : ∀ {u x : V}, u ∈ posSet f →
        x ∈ fBoundary T f u → x ∉ S_all := fun {u x} hu hxB hxS ↦ by
      obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hxS; have hdx_w := hS_dist hw hxw
      by_cases hwu : w = u
      · subst hwu; rw [mem_fBoundary_iff_dist hT_conn] at hxB; omega
      · have hbd := (hf.1.2 w (mem_posFinset.mp hw) u hu hwu
          ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdx_w.le,
           fBoundary_subset_fNeighborhood T f u hxB⟩).1
        rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
    have hex_inj : ∀ b : ↥(branchGeFinset T 2),
        ∃ y : ↥(Finset.univ \ S_all), y.1 ∈ branchSubtreeVerts T b.1 := by
      intro ⟨b, hb_mem⟩; rw [mem_branchGeFinset, mem_branchGeSet_iff] at hb_mem
      rcases hb_mem with ⟨hb_br, hb_card2⟩
      by_cases hbS : b ∈ S_all
      · obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.mp hbS; have hd_ub := hS_dist hu hbu
        by_cases hub : u = b
        · subst hub
          have hfb1 : f u = 1 := by
            have hu_nl := notMem_leafSet_of_mem_branchVertexSet hb_br
            have hu_ngt : u ∉ gtOneSet f := fun h ↦ hu_nl (hgt h)
            rw [mem_gtOneSet_iff] at hu_ngt; have hu_pos := mem_posFinset.mp hu; omega
          have hne_bl : (branchLeavesFinset T u).Nonempty := by
            rw [← Finset.card_pos, card_branchLeavesFinset_eq_ncard]; omega
          obtain ⟨l, hl⟩ := hne_bl; rw [mem_branchLeavesFinset] at hl
          obtain ⟨p, hp⟩ := hT_conn.exists_isPath u l
          have hnil : ¬ p.Nil := Walk.not_nil_of_ne (fun h ↦
            notMem_leafSet_of_mem_branchVertexSet hb_br (h ▸ hl.1))
          let z := p.snd
          have hz_sub : z ∈ branchSubtreeVerts T u := mem_branchSubtreeVerts_iff.mpr
            (Or.inr ⟨l, hl, p, hp, p.snd_mem_tail_support hnil |> List.mem_of_mem_tail⟩)
          have hz_bd : z ∈ fBoundary T f u := (mem_fBoundary_iff_dist hT_conn).mpr
            (by rw [hfb1]; exact dist_eq_one_iff_adj.mpr (p.adj_snd hnil))
          exact ⟨⟨z, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ z, hS_all_not_mem_of_bd (mem_posFinset.mp hu) hz_bd⟩⟩, hz_sub⟩
        · have hdu_pos : 1 ≤ T.dist u b := Order.one_le_iff_pos.mpr (hT_conn.pos_dist_of_ne hub)
          have hu_leaf : u ∈ T.leafSet := hgt (mem_gtOneSet_iff.mpr (by omega))
          have hXne : {w ∈ T.branchVertexSet | Overdominates T f u w}.Nonempty :=
            ⟨b, hb_br, (overdominates_iff_dist_of_connected hT_conn).mpr
              (by rw [SimpleGraph.dist_comm]; exact hd_ub)⟩
          have hno_bd := (hcases u hu_leaf hXne).1
          have hne_er : ((branchLeavesFinset T b).erase u).Nonempty := by
            rw [← Finset.card_pos]; have hc : (branchLeavesFinset T b).card ≥ 2 := by
              rwa [card_branchLeavesFinset_eq_ncard]
            have hle := Finset.pred_card_le_card_erase (s := branchLeavesFinset T b) (a := u); omega
          obtain ⟨l', hl'⟩ := hne_er; rw [Finset.mem_erase, mem_branchLeavesFinset] at hl'
          rcases hl' with ⟨hl'u, hl'_bl⟩
          have hd_ul'_lt : T.dist u l' < f u := by
            by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
            · exact (hno_bd l' ((mem_fBoundary_iff_dist hT_conn).mpr heq.symm)).1 hl'_bl.1
            · have hnhear : ¬ Hears T f l' u := fun hh ↦ by
                have hle := ((hears_iff_dist_of_connected hT_conn).mp hh).2
                rw [SimpleGraph.dist_comm] at hle; omega
              have hhear_b : Hears T f b u := (hears_iff_dist_of_connected hT_conn).mpr
                ⟨mem_posFinset.mp hu, by rw [SimpleGraph.dist_comm]; exact hd_ub.le⟩
              obtain ⟨_, z, hz_bd, ⟨q, hq, hzq⟩, _⟩ := IsAlphaBnBroadcast.leaf_of_mem_branchLeaves
                hT hf hu_leaf hb_br hhear_b hl'_bl hnhear
              obtain ⟨p, hp⟩ := hT_conn.exists_isPath b l'
              have hpq : q = p.reverse := congrArg Subtype.val
                ((hT.isAcyclic.subsingleton_path l' b).elim ⟨q, hq⟩ ⟨p.reverse, hp.reverse⟩)
              have hz_supp : z ∈ p.support := by
                rw [hpq, Walk.support_reverse, List.mem_reverse] at hzq; exact hzq
              have hzb : z ≠ b := fun h ↦ by
                have hdz := (mem_fBoundary_iff_dist hT_conn).mp hz_bd; rw [h] at hdz; omega
              by_cases hzl' : z = l'
              · exact (hno_bd z hz_bd).1 (hzl' ▸ hl'_bl.1)
              · have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl'_bl hp
                exact (hno_bd z hz_bd).2 (mem_extDegTwoSet_iff.mpr
                  ⟨hend.2.2 z hz_supp hzb hzl', b, l', p, hend, hz_supp⟩)
          have hl'_not : l' ∉ S_all := fun hl'S ↦ by
            obtain ⟨w, hw, hl'w⟩ := Finset.mem_biUnion.mp hl'S; have hdw_l' := hS_dist hw hl'w
            by_cases hwu : w = u
            · subst hwu; exact hS_nonLeaf hw hl'w hl'u hl'_bl.1
            · have hbd := (hf.1.2 w (mem_posFinset.mp hw) u (mem_posFinset.mp hu) hwu
                ⟨(mem_fNeighborhood_iff_dist hT_conn).mpr hdw_l'.le,
                 (mem_fNeighborhood_iff_dist hT_conn).mpr hd_ul'_lt.le⟩).1
              rw [mem_fBoundary_iff_dist hT_conn] at hbd; omega
          exact ⟨⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_univ l', hl'_not⟩⟩,
            IsTree.mem_branchSubtreeVerts_of_dist_le hT hl'_bl
              (by rw [SimpleGraph.dist_self]; exact Nat.zero_le _)⟩
      · exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbS⟩⟩, mem_branchSubtreeVerts_self T b⟩
    choose φ hφ using hex_inj
    have hinj : Function.Injective φ := fun b₁ b₂ heq ↦ by
      by_contra hne; have hb₁ := (mem_branchGeSet_iff.mp (mem_branchGeFinset.mp b₁.2)).1
      have hb₂ := (mem_branchGeSet_iff.mp (mem_branchGeFinset.mp b₂.2)).1
      have hdisj := IsTree.disjoint_branchSubtreeVerts hT hb₁ hb₂ (fun h ↦ hne (Subtype.ext h))
      exact Set.disjoint_left.mp hdisj (hφ b₁) ((congrArg Subtype.val heq).symm ▸ hφ b₂)
    have hcard_le := Fintype.card_le_of_injective φ hinj; simp only [Fintype.card_coe] at hcard_le
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_all_card] at hcard_le
    have hS_le : bnIndepBroadcastNum T ≤ Fintype.card V :=
      hS_all_card ▸ Finset.card_le_univ S_all
    have hbr_le : branchNum T ≤ Fintype.card V := by rw [branchNum_def]; exact Finset.card_le_univ _
    have hsplit := branchNum_eq_rhoNum_add_card_ge_two T; omega
  · have hle := IsTree.bnIndepBroadcastNum_le_card_sub_one hT; omega

end TreeUpperBound

end Papers.arxiv_2105_02312
