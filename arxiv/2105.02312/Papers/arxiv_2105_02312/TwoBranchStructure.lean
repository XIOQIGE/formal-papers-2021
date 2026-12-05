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
import Mathlib.Tactic.Linarith
import Papers.arxiv_2105_02312.Endpaths
import Papers.arxiv_2105_02312.LowerBound
import Papers.arxiv_2105_02312.Maximality
import Papers.arxiv_2105_02312.TreeBroadcasts
import Papers.arxiv_2105_02312.TreeLemmas

/-!
# Structural Decomposition and Lower Bound for Two-Branch Trees

Structural vertex and path decomposition, interior path independence number, cardinality partition,
branch-gain broadcast construction, and lower bound for finite trees with exactly two branch
vertices `b₁ ≠ b₂`.

## Main declarations

- **Tree path and endpath helpers**: `twoBranch_pathGraph_indepNum`,
  `twoBranch_dist_getVert_getVert_of_isPath`, `twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts`,
  `twoBranch_eq_leaf_of_mem_endpaths_same`, `twoBranch_dist_eq_add_of_branchLeaves_ne`.
- **Two-branch structural decomposition**: `twoBranch_branchNum_eq_two`,
  `twoBranch_two_le_card_branchLeavesFinset`, `twoBranch_one_le_lossVal`,
  `twoBranch_notMem_branchSubtreeVerts_of_mem_support`,
  `twoBranch_dist_of_mem_branchSubtreeVerts_mem_support`, `twoBranch_dist_between_branchSubtrees`,
  `twoBranch_vertex_partition`, `twoBranch_intDegTwoSet_eq`, `twoBranchIntDegTwoEquivPathGraph`,
  `twoBranch_card_intDegTwoFinset`, `twoBranch_indepNum_interiorGraph`,
  `twoBranch_card_eq_sumLeafVal_add`, `twoBranch_broadcastWeight_partition`.
- **Two-branch lower bound and branch-subtree weight lemmas**: `twoBranchGainBroadcast`,
  `isBnIndep_twoBranchGainBroadcast`, `broadcastWeight_twoBranchGainBroadcast`,
  `twoBranch_lower_bound`, `twoBranch_alpha_branchVertex_zero`,
  `twoBranch_sum_branchSubtree_le`.

## Source correspondence

Corresponds to the structural decomposition and lower-bound constructions for `arXiv:2105.02312v1`,
Section 2 (``) and Section 5 (``).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Independence and Tree Distance Helpers -/

section BasicHelpers

variable {V W : Type*}

private lemma iso_indepNum_le {A B : Type*} [Finite B] {G : SimpleGraph A}
    {H : SimpleGraph B} (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet (S.map e.toEquiv.toEmbedding : Finset B) := by
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hS.isIndepSet ha hb (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
  simpa [hS.card_eq] using hind.card_le_indepNum

private lemma iso_indepNum_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (iso_indepNum_le e) (iso_indepNum_le e.symm)

/-- The independence number of the path graph on `m` vertices equals `(m + 1) / 2`. -/
theorem twoBranch_pathGraph_indepNum (m : ℕ) : (pathGraph m).indepNum = (m + 1) / 2 := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (pathGraph m).exists_isNIndepSet_indepNum
    let f : Fin m → Fin ((m + 1) / 2) := fun i ↦ ⟨i.1 / 2, by omega⟩
    have hinj : Set.InjOn f (S : Set (Fin m)) := fun a ha b hb heq ↦ by
      by_contra hne
      have : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
      exact hS.isIndepSet ha hb hne (pathGraph_adj.mpr (by omega))
    have hcard := Finset.card_le_card_of_injOn f
      (fun a _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; rwa [hS.card_eq] at hcard
  · let g : Fin ((m + 1) / 2) → Fin m := fun j ↦ ⟨2 * j.1, by omega⟩
    have hinj : Function.Injective g := fun j₁ j₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)
    have hind : (pathGraph m).IsIndepSet (Finset.univ.image g : Set (Fin m)) := by
      intro a ha b hb _ hadj
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨j₁, rfl⟩ := ha; obtain ⟨j₂, rfl⟩ := hb
      rw [pathGraph_adj] at hadj; dsimp only [g] at hadj; omega
    have hle := hind.card_le_indepNum
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle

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

private lemma notMem_leafSet_of_mem_branchVertexSet {T : SimpleGraph V} {w : V}
    (hw : w ∈ T.branchVertexSet) : w ∉ T.leafSet := fun hl ↦
  (T.mem_branchVertexSet_iff.mp hw).not_isLeaf (T.mem_leafSet_iff.mp hl)

/-- In a tree, the distance between `p.getVert i` and `p.getVert j` along a path `p` equals
`|i - j|`. -/
theorem twoBranch_dist_getVert_getVert_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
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

private lemma walk_mem_branchSubtreeVerts_of_notMem {T : SimpleGraph V} (hT : T.IsTree)
    {b z y : V} (r : T.Walk z y) (hz : z ∈ branchSubtreeVerts T b) (hb : b ∉ r.support) :
    y ∈ branchSubtreeVerts T b := by
  induction r with
  | nil => exact hz
  | @cons u v _ huv r' ih =>
    have hub : u ≠ b := fun h ↦ hb (h ▸ Walk.start_mem_support _)
    exact ih (IsTree.adj_mem_branchSubtreeVerts_of_ne hT hz hub huv)
      fun hm ↦ hb (List.mem_cons_of_mem u hm)

/-- In a tree, the distance from `y ∉ branchSubtreeVerts T b` to `z ∈ branchSubtreeVerts T b`
adds through `b`. -/
theorem twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts {T : SimpleGraph V} (hT : T.IsTree)
    {b z y : V} (hz : z ∈ branchSubtreeVerts T b) (hy : y ∉ branchSubtreeVerts T b) :
    T.dist y z = T.dist y b + T.dist b z := by
  by_cases hzb : z = b
  · subst hzb; simp
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath z y
  have hb_supp : b ∈ q.support := by
    by_contra hnb
    exact hy (walk_mem_branchSubtreeVerts_of_notMem hT q hz hnb)
  have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hq hb_supp
  rw [SimpleGraph.dist_comm (u := z) (v := y), SimpleGraph.dist_comm (u := z) (v := b),
    SimpleGraph.dist_comm (u := b) (v := y), add_comm] at hadd
  exact hadd.symm

private lemma eq_of_mem_degTwoSet_of_ne_adj {T : SimpleGraph V} {w prev u v : V}
    (hw : w ∈ degTwoSet T) (hprev : T.Adj w prev) (hu : T.Adj w u) (hv : T.Adj w v)
    (hup : u ≠ prev) (hvp : v ≠ prev) : u = v := by
  by_contra huv
  exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hw
    (T.mem_branchVertexSet_iff.mpr ⟨prev, u, v, hprev, hu, hv, hup.symm, hvp.symm, huv⟩)

/-- In a tree, if two `b`-endpaths to leaves `l₁, l₂ ∈ branchLeaves T b` share a vertex
`x ≠ b`, then `l₁ = l₂`. -/
theorem twoBranch_eq_leaf_of_mem_endpaths_same {T : SimpleGraph V} (hT : T.IsTree)
    {b l₁ l₂ x : V} (hl₁ : l₁ ∈ branchLeaves T b) (hl₂ : l₂ ∈ branchLeaves T b)
    {p₁ : T.Walk b l₁} {p₂ : T.Walk b l₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hx₁ : x ∈ p₁.support) (hx₂ : x ∈ p₂.support) (hxb : x ≠ b) : l₁ = l₂ := by
  classical
  wlog hlen : p₁.length ≤ p₂.length generalizing l₁ l₂ p₁ p₂
  · exact (this hl₂ hl₁ hp₂ hp₁ hx₂ hx₁ (le_of_not_ge hlen)).symm
  have he₁ := IsTree.isEndpath_of_mem_branchLeaves hT hl₁ hp₁
  have he₂ := IsTree.isEndpath_of_mem_branchLeaves hT hl₂ hp₂
  let i := T.dist b x
  have hi_pos : 0 < i := hT.connected.pos_dist_of_ne hxb.symm
  have hi_le1 : i ≤ p₁.length := by
    obtain ⟨m, hxm, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁
    have := IsTree.dist_getVert_of_isPath hT hp₁ hm
    rw [hxm] at this; omega
  have htake : p₁.takeUntil x hx₁ = p₂.takeUntil x hx₂ :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path b x).elim
      ⟨p₁.takeUntil x hx₁, hp₁.takeUntil hx₁⟩ ⟨p₂.takeUntil x hx₂, hp₂.takeUntil hx₂⟩)
  have hget : ∀ j ≤ p₁.length, p₁.getVert j = p₂.getVert j := by
    intro j hj
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hji : j ≤ i
      · have htake_len : (p₁.takeUntil x hx₁).length = i := by
          rw [← hT.dist_eq_length_of_isPath (hp₁.takeUntil hx₁)]
        have h1 : p₁.getVert j = (p₁.takeUntil x hx₁).getVert j :=
          (Walk.getVert_takeUntil hx₁ (by omega : j ≤ (p₁.takeUntil x hx₁).length)).symm
        have h2 : p₂.getVert j = (p₂.takeUntil x hx₂).getVert j :=
          (Walk.getVert_takeUntil hx₂ (by rw [← htake, htake_len]; exact hji)).symm
        rw [h1, h2, htake]
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hk_lt1 : k < p₁.length := by omega
        have hk_lt2 : k < p₂.length := hk_lt1.trans_le hlen
        have hk_eq : p₁.getVert k = p₂.getVert k := ih k (by omega) hk_lt1.le
        have hk1_eq : p₁.getVert (k - 1) = p₂.getVert (k - 1) := ih (k - 1) (by omega) (by omega)
        have hkb : p₁.getVert k ≠ b := fun h ↦ by
          have := (hp₁.getVert_eq_start_iff hk_lt1.le).mp h; omega
        have hkl1 : p₁.getVert k ≠ l₁ := fun h ↦ by
          have := (hp₁.getVert_eq_end_iff hk_lt1.le).mp h; omega
        have hdeg : p₁.getVert k ∈ degTwoSet T :=
          (isEndpath_iff.mp he₁).2.2 _ (p₁.getVert_mem_support k) hkb hkl1
        have hprev : T.Adj (p₁.getVert k) (p₁.getVert (k - 1)) := by
          have := p₁.adj_getVert_succ (by omega : k - 1 < p₁.length)
          rw [show k - 1 + 1 = k by omega] at this; exact this.symm
        have hadj1 : T.Adj (p₁.getVert k) (p₁.getVert (k + 1)) := p₁.adj_getVert_succ hk_lt1
        have hadj2 : T.Adj (p₁.getVert k) (p₂.getVert (k + 1)) := by
          rw [hk_eq]; exact p₂.adj_getVert_succ hk_lt2
        have hne1 : p₁.getVert (k + 1) ≠ p₁.getVert (k - 1) := fun h ↦ by
          have := hp₁.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h
          omega
        have hne2 : p₂.getVert (k + 1) ≠ p₁.getVert (k - 1) := fun h ↦ by
          rw [hk1_eq] at h
          have := hp₂.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h
          omega
        exact eq_of_mem_degTwoSet_of_ne_adj hdeg hprev hadj1 hadj2 hne1 hne2
  have hl1_eq : l₁ = p₂.getVert p₁.length :=
    (Walk.getVert_length p₁).symm.trans (hget p₁.length le_rfl)
  rcases eq_or_lt_of_le hlen with hlen_eq | hlen_lt
  · rw [hl1_eq, hlen_eq, Walk.getVert_length]
  · exfalso
    have hl1_deg : l₁ ∈ degTwoSet T := (isEndpath_iff.mp he₂).2.2 l₁
      (hl1_eq ▸ p₂.getVert_mem_support p₁.length)
      (fun h ↦ by rw [hl1_eq] at h; have := (hp₂.getVert_eq_start_iff hlen).mp h; omega)
      (fun h ↦ by rw [hl1_eq] at h; have := (hp₂.getVert_eq_end_iff hlen).mp h; omega)
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) hl1_deg hl₁.1

/-- In a tree, if `x ≠ l` are both in `branchLeaves T b` and `y` lies on the `b`–`l` path,
then `T.dist x y = T.dist x b + T.dist b y`. -/
theorem twoBranch_dist_eq_add_of_branchLeaves_ne {T : SimpleGraph V} (hT : T.IsTree)
    {b x l y : V} (hx : x ∈ branchLeaves T b) (hl : l ∈ branchLeaves T b) (hxl : x ≠ l)
    {p_x : T.Walk b x} (hp_x : p_x.IsPath) {q : T.Walk b l} (hq : q.IsPath)
    (hy : y ∈ q.support) : T.dist x y = T.dist x b + T.dist b y := by
  classical
  by_cases hyb : y = b
  · subst hyb; simp
  obtain ⟨r, hr⟩ := hT.connected.exists_isPath x y
  have hb_r : b ∈ r.support := by
    by_contra hnb
    let S : Finset V := p_x.support.toFinset ∩ r.support.toFinset
    have hxS : x ∈ S := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr p_x.end_mem_support, List.mem_toFinset.mpr r.start_mem_support⟩
    obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image (T.dist b) ⟨x, hxS⟩
    have hsp : s ∈ p_x.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsS).1
    have hsr : s ∈ r.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsS).2
    have hsr_path : ((p_x.takeUntil s hsp).append (r.dropUntil s hsr)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      refine List.nodup_append.mpr ⟨(hp_x.takeUntil hsp).support_nodup,
        (hr.dropUntil hsr).support_nodup.tail, fun z hz₁ w hw₂ hzw ↦ ?_⟩
      subst hzw
      have hzp := p_x.support_takeUntil_subset_support hsp hz₁
      have hzr := r.support_dropUntil_subset_support hsr
        (Walk.cons_tail_support _ ▸ List.mem_cons_of_mem s hw₂)
      have hle := hsmin z (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hzp, List.mem_toFinset.mpr hzr⟩)
      have h1 := IsTree.dist_add_dist_eq_of_mem_support hT (hp_x.takeUntil hsp) hz₁
      have hnd := (hr.dropUntil hsr).support_nodup
      rw [← Walk.cons_tail_support _, List.nodup_cons] at hnd
      have hpos := hT.connected.pos_dist_of_ne (fun (h : z = s) ↦ hnd.1 (h ▸ hw₂))
      omega
    have hq_take : (p_x.takeUntil s hsp).append (r.dropUntil s hsr) = q.takeUntil y hy :=
      congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path b y).elim ⟨_, hsr_path⟩ ⟨_, hq.takeUntil hy⟩)
    have hsq : s ∈ q.support := q.support_takeUntil_subset_support hy (by
      rw [← hq_take]
      exact Walk.support_subset_support_append_right _ _ (r.dropUntil s hsr).start_mem_support)
    exact hxl (twoBranch_eq_leaf_of_mem_endpaths_same hT hx hl hp_x hq hsp hsq
      (fun h ↦ hnb (h ▸ hsr)))
  exact (IsTree.dist_add_dist_eq_of_mem_support hT hr hb_r).symm

end BasicHelpers

/-! ### 2. Structural Decomposition of Two-Branch Trees -/

section TwoBranchStructure

variable {V : Type*}

/-- A tree whose branch vertex set is a two-element pair `{b₁, b₂}` (`b₁ ≠ b₂`) has
`branchNum T = 2`. -/
theorem twoBranch_branchNum_eq_two [Fintype V] {T : SimpleGraph V} {b₁ b₂ : V}
    (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) : branchNum T = 2 := by
  rw [branchNum_eq_ncard, hB, Set.ncard_pair hne]

/-- In a two-branch tree, both branch vertices have at least two attached leaves. -/
theorem twoBranch_two_le_card_branchLeavesFinset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) :
    2 ≤ (branchLeavesFinset T b₁).card := by
  rw [card_branchLeavesFinset_eq_ncard]
  exact IsTree.two_le_ncard_branchLeaves_of_branchNum_eq_two hT
    (twoBranch_branchNum_eq_two hne hB) (hB ▸ Set.mem_insert b₁ {b₂})

/-- In a two-branch tree, every branch vertex has loss at least `1`. -/
theorem twoBranch_one_le_lossVal [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V}
    (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) : 1 ≤ lossVal T b₁ := by
  classical
  have hb1 : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne hB
  obtain ⟨l₁, hl₁, hl₁_max⟩ :=
    exists_mem_dist_eq_maxLeafVal (T := T) (b := b₁) (Finset.card_pos.mp (by omega))
  have hcard_er : 1 ≤ ((branchLeavesFinset T b₁).erase l₁).card := by
    have := Finset.card_erase_add_one hl₁
    omega
  obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp hcard_er
  obtain ⟨hl₂_ne, hl₂_mem⟩ := Finset.mem_erase.mp hl₂
  have hl₂_ne_b1 : l₂ ≠ b₁ := fun h ↦
    notMem_leafSet_of_mem_branchVertexSet hb1 (h ▸ (mem_branchLeavesFinset.mp hl₂_mem).1)
  have hd2_pos : 1 ≤ T.dist b₁ l₂ := hT.connected.pos_dist_of_ne hl₂_ne_b1.symm
  have hpair : ({l₁, l₂} : Finset V) ⊆ branchLeavesFinset T b₁ := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hl₁
    · exact (Finset.mem_singleton.mp hx) ▸ hl₂_mem
  have hsum : T.dist b₁ l₁ + T.dist b₁ l₂ ≤ sumLeafVal T b₁ := by
    rw [sumLeafVal_def, ← Finset.sum_pair hl₂_ne.symm]
    exact Finset.sum_le_sum_of_subset hpair
  rw [lossVal_def, ← hl₁_max]
  omega

/-- No vertex of `p.support` other than `b₁` lies in `branchSubtreeVerts T b₁`. -/
theorem twoBranch_notMem_branchSubtreeVerts_of_mem_support {T : SimpleGraph V}
    (hT : T.IsTree) {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    {p : T.Walk b₁ b₂} (hp : p.IsPath) {u : V} (hu : u ∈ p.support) (hub₁ : u ≠ b₁) :
    u ∉ branchSubtreeVerts T b₁ := by
  classical
  intro hu_sub
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hb1_not : b₁ ∉ (p.dropUntil u hu).support := by
    intro hm
    have hnd := hp.support_nodup
    rw [← p.take_spec hu, Walk.support_append, List.nodup_append] at hnd
    have htail : b₁ ∈ (p.dropUntil u hu).support.tail :=
      (List.mem_cons.mp (Walk.cons_tail_support (p.dropUntil u hu) ▸ hm)).resolve_left hub₁.symm
    exact hnd.2.2 b₁ (p.takeUntil u hu).start_mem_support b₁ htail rfl
  have hb2_sub : b₂ ∈ branchSubtreeVerts T b₁ :=
    walk_mem_branchSubtreeVerts_of_notMem hT (p.dropUntil u hu) hu_sub hb1_not
  exact Set.disjoint_left.mp (IsTree.disjoint_branchSubtreeVerts hT hb₁ hb₂ hne) hb2_sub
    (mem_branchSubtreeVerts_self T b₂)

/-- Distance from any `z ∈ branchSubtreeVerts T b₁` to any `u ∈ p.support` adds through `b₁`. -/
theorem twoBranch_dist_of_mem_branchSubtreeVerts_mem_support {T : SimpleGraph V}
    (hT : T.IsTree) {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    {p : T.Walk b₁ b₂} (hp : p.IsPath) {z u : V} (hz : z ∈ branchSubtreeVerts T b₁)
    (hu : u ∈ p.support) : T.dist z u = T.dist z b₁ + T.dist b₁ u := by
  by_cases hub₁ : u = b₁
  · subst hub₁; simp
  · rw [SimpleGraph.dist_comm (u := z) (v := u),
      twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts hT hz
        (twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp hu hub₁),
      SimpleGraph.dist_comm (u := u) (v := b₁), SimpleGraph.dist_comm (u := b₁) (v := z),
      add_comm]

/-- Distance between vertices of `branchSubtreeVerts T b₁` and `branchSubtreeVerts T b₂` adds
through `b₁` and `b₂`. -/
theorem twoBranch_dist_between_branchSubtrees {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    {p : T.Walk b₁ b₂} (hp : p.IsPath) {z w : V} (hz : z ∈ branchSubtreeVerts T b₁)
    (hw : w ∈ branchSubtreeVerts T b₂) :
    T.dist z w = T.dist z b₁ + T.dist b₁ b₂ + T.dist b₂ w := by
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hw_not1 : w ∉ branchSubtreeVerts T b₁ :=
    Set.disjoint_right.mp (IsTree.disjoint_branchSubtreeVerts hT hb₁ hb₂ hne) hw
  have hb1_not2 : b₁ ∉ branchSubtreeVerts T b₂ :=
    twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne.symm
      (by rw [hB, Set.pair_comm]) hp.reverse
      (by simp [Walk.support_reverse]) hne
  have h1 := twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts hT hz hw_not1
  have h2 := twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts hT hw hb1_not2
  rw [SimpleGraph.dist_comm (u := w) (v := z), SimpleGraph.dist_comm (u := b₁) (v := z)] at h1
  rw [SimpleGraph.dist_comm (u := w) (v := b₁)] at h1
  omega

private lemma closest_inter_twoBranch_path {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂} (hp : p.IsPath)
    {v z : V} (hv : v ∉ p.support) (hz : z ∈ p.support) {q : T.Walk v z} (hq : q.IsPath) :
    ∃ m, m ∈ q.support ∧ m ∈ p.support ∧ (m = b₁ ∨ m = b₂) ∧
      ∀ x ∈ q.support, x ∈ p.support → T.dist v m ≤ T.dist v x := by
  classical
  let S : Finset V := q.support.toFinset ∩ p.support.toFinset
  have hzS : z ∈ S := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr q.end_mem_support, List.mem_toFinset.mpr hz⟩
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (T.dist v) ⟨z, hzS⟩
  have hmq : m ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).1
  have hmp : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).2
  have hmb : m = b₁ ∨ m = b₂ := by
    by_contra hneither
    push Not at hneither
    have hmv : m ≠ v := fun h ↦ hv (h ▸ hmp)
    let p_t := p.takeUntil m hmp
    let p_d := p.dropUntil m hmp
    let q_t := q.takeUntil m hmq
    have hn1 : ¬ p_t.reverse.Nil := Walk.not_nil_of_ne hneither.1
    have hn2 : ¬ p_d.Nil := Walk.not_nil_of_ne hneither.2
    have hn3 : ¬ q_t.reverse.Nil := Walk.not_nil_of_ne hmv
    let n₁ := p_t.reverse.snd
    let n₂ := p_d.snd
    let n₃ := q_t.reverse.snd
    have hn1_p : n₁ ∈ p.support := p.support_takeUntil_subset_support hmp
      (List.mem_reverse.mp (Walk.support_reverse p_t ▸
        List.mem_of_mem_tail (p_t.reverse.snd_mem_tail_support hn1)))
    have hn2_p : n₂ ∈ p.support := p.support_dropUntil_subset_support hmp
      (List.mem_of_mem_tail (p_d.snd_mem_tail_support hn2))
    have hn3_q : n₃ ∈ q.support := q.support_takeUntil_subset_support hmq
      (List.mem_reverse.mp (Walk.support_reverse q_t ▸
        List.mem_of_mem_tail (q_t.reverse.snd_mem_tail_support hn3)))
    have hdist_n3 : T.dist v n₃ + 1 = T.dist v m := by
      have h1 := hT.dist_eq_length_of_isPath (hq.takeUntil hmq).reverse.tail
      have h2 := hT.dist_eq_length_of_isPath (hq.takeUntil hmq)
      have hlen := q_t.reverse.length_tail_add_one hn3
      rw [Walk.length_reverse] at hlen
      have hlen' : (q.takeUntil m hmq).reverse.tail.length + 1 = (q.takeUntil m hmq).length := by
        simpa [q_t] using hlen
      rw [← h1, ← h2] at hlen'
      rw [SimpleGraph.dist_comm (u := v) (v := n₃)]; omega
    have hn3_not_p : n₃ ∉ p.support := fun hm ↦ by
      have hle := hmin n₃ (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hn3_q, List.mem_toFinset.mpr hm⟩)
      omega
    have hn12 : n₁ ≠ n₂ := fun heq ↦ by
      have hnd := hp.support_nodup
      rw [← p.take_spec hmp, Walk.support_append, List.nodup_append] at hnd
      have h1 := List.mem_reverse.mp (Walk.support_reverse p_t ▸
        List.mem_of_mem_tail (p_t.reverse.snd_mem_tail_support hn1))
      exact hnd.2.2 _ h1 _ (p_d.snd_mem_tail_support hn2) heq
    have hm_br : m ∈ T.branchVertexSet := T.mem_branchVertexSet_iff.mpr
      ⟨n₁, n₂, n₃, p_t.reverse.adj_snd hn1, p_d.adj_snd hn2, q_t.reverse.adj_snd hn3,
        hn12, fun h ↦ hn3_not_p (h ▸ hn1_p), fun h ↦ hn3_not_p (h ▸ hn2_p)⟩
    rw [hB] at hm_br; exact hm_br.elim hneither.1 hneither.2
  exact ⟨m, hmq, hmp, hmb, fun x hxq hxp ↦
    hmin x (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxq, List.mem_toFinset.mpr hxp⟩)⟩

private lemma intDegTwoSet_subset_twoBranch_path [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) {v : V} (hv : v ∈ intDegTwoSet T) : v ∈ p.support := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  by_contra hvp
  obtain ⟨q₁, hq₁⟩ := hT.connected.exists_isPath v b₁
  obtain ⟨m, hmq, _, hmb, hmin⟩ :=
    closest_inter_twoBranch_path hT hB hp hvp p.start_mem_support hq₁
  obtain ⟨b, b', hbb', hB', p', hp', q, hq, hm_eq⟩ :
      ∃ (b b' : V), b ≠ b' ∧ T.branchVertexSet = {b, b'} ∧
        ∃ (p' : T.Walk b b') (hp' : p'.IsPath) (q : T.Walk v b), q.IsPath ∧
          ∀ x ∈ q.support, x ∈ p'.support → x = b := by
    rcases hmb with rfl | rfl
    · refine ⟨m, b₂, hne, hB, p, hp, q₁, hq₁, fun x hxq hxp ↦ ?_⟩
      have hle := hmin x hxq hxp
      have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hq₁ hxq
      by_contra hxm
      have := hT.connected.pos_dist_of_ne hxm; omega
    · refine ⟨m, b₁, hne.symm, by rw [hB, Set.pair_comm], p.reverse, hp.reverse,
        q₁.takeUntil m hmq, hq₁.takeUntil hmq, fun x hxq hxp ↦ ?_⟩
      have hxq' := q₁.support_takeUntil_subset_support hmq hxq
      have hle := hmin x hxq' (by simpa [Walk.support_reverse] using hxp)
      have hadd := IsTree.dist_add_dist_eq_of_mem_support hT (hq₁.takeUntil hmq) hxq
      by_contra hxm
      have := hT.connected.pos_dist_of_ne hxm; omega
  have hvb : v ≠ b := fun h ↦ hvp (by
    rw [h]; rcases (by rw [hB] at hB'; exact Set.pair_eq_pair_iff.mp hB'.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p.start_mem_support
    · exact p.end_mem_support)
  have hnq : ¬ q.Nil := Walk.not_nil_of_ne hvb
  let u := q.snd
  have hvu : T.Adj v u := q.adj_snd hnq
  obtain ⟨a₁, a₂, ha12, hset⟩ := Set.ncard_eq_two.mp hv.1
  have hmem_nbr : ∀ x, T.Adj v x ↔ x = a₁ ∨ x = a₂ := fun x ↦ by
    change x ∈ T.neighborSet v ↔ x ∈ ({a₁, a₂} : Set V); rw [hset]
  obtain ⟨w, hvw, hwu⟩ : ∃ w : V, T.Adj v w ∧ w ≠ u := by
    rcases (hmem_nbr u).mp hvu with hua | hua
    · exact ⟨a₂, (hmem_nbr a₂).mpr (Or.inr rfl), fun h ↦ ha12 (hua.symm.trans h.symm)⟩
    · exact ⟨a₁, (hmem_nbr a₁).mpr (Or.inl rfl), fun h ↦ ha12 (h.trans hua)⟩
  let cand : Finset V := Finset.univ.filter fun l ↦
    ∃ r : T.Walk v l, r.IsPath ∧ ∃ hr : ¬ r.Nil, r.snd = w
  have hw_mem : w ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ w, Walk.cons hvw Walk.nil, Walk.IsPath.nil.cons (fun h ↦
      T.ne_of_adj hvw (by simpa using h)), Walk.not_nil_cons, rfl⟩
  obtain ⟨l, hl_cand, hmax⟩ := cand.exists_max_image (T.dist v) ⟨w, hw_mem⟩
  obtain ⟨r, hr, hr_nil, hr_snd⟩ := (Finset.mem_filter.mp hl_cand).2
  have hl_leaf : T.IsLeaf l := by
    refine ⟨r.penultimate, (r.adj_penultimate hr_nil).symm, fun y hly ↦ ?_⟩
    by_cases hyr : y ∈ r.support
    · obtain ⟨i, hiy, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hyr
      have hd1 : T.dist y l = 1 := T.dist_eq_one_iff_adj.mpr hly.symm
      have hdi : T.dist y l = r.length - i := by
        rw [← hiy]; exact IsTree.dist_getVert_end_of_isPath hT hr i
      have hir : i = r.length - 1 := by omega
      rw [← hiy, hir]
    · exfalso
      let r' := r.concat hly
      have hr' : r'.IsPath := hr.concat hyr hly
      have hr'_len : 1 ≤ r'.length := by rw [Walk.length_concat]; omega
      have hr'_nil : ¬ r'.Nil := Walk.not_nil_iff_lt_length.mpr hr'_len
      have hr'_snd : r'.snd = w := by
        dsimp only [r']; have hsnd : r.snd = w := hr_snd
        cases r with
        | nil => exact absurd Walk.Nil.nil hr_nil
        | cons _ _ => simpa [Walk.snd, Walk.getVert_zero] using hsnd
      have hy_cand : y ∈ cand := Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, r', hr', hr'_nil, hr'_snd⟩
      have hle := hmax y hy_cand
      have hdy : T.dist v y = r.length + 1 := by
        rw [hT.dist_eq_length_of_isPath hr', Walk.length_concat]
      have hdl : T.dist v l = r.length := hT.dist_eq_length_of_isPath hr
      omega
  obtain ⟨b_l, hb_l, hl_bl⟩ :=
    IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT ⟨b₁, hB ▸ Set.mem_insert b₁ {b₂}⟩
      (T.mem_leafSet_iff.mpr hl_leaf)
  obtain ⟨e_l, he_l⟩ := hT.connected.exists_isPath b_l l
  have hb_l_cases : b_l = b ∨ b_l = b' := by rw [hB'] at hb_l; exact hb_l
  have takeUntil_snd : ∀ {a c x : V} {t : T.Walk a c} (ht : ¬ t.Nil) (hx : x ∈ t.support)
      (hxa : x ≠ a), (t.takeUntil x hx).snd = t.snd := fun {a c x t} ht hx hxa ↦ by
    cases t with
    | nil => exact absurd Walk.Nil.nil ht
    | cons _ t' =>
      dsimp [Walk.takeUntil]; split_ifs with h
      · exact absurd h.symm hxa
      · simp [Walk.snd]
  obtain ⟨s, hs, hs_nil, hs_rev_snd⟩ :
      ∃ s : T.Walk b_l v, s.IsPath ∧ ¬ s.Nil ∧ s.reverse.snd = u := by
    rcases hb_l_cases with rfl | rfl
    · refine ⟨q.reverse, hq.reverse, Walk.not_nil_iff_lt_length.mpr (by
        rw [Walk.length_reverse]; exact Walk.not_nil_iff_lt_length.mp hnq), by simp [u]⟩
    · have h_inter : ∀ x ∈ p'.reverse.support, x ∈ q.reverse.support → x = b := fun x hxp hxq ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hxp hxq; exact hm_eq x hxq hxp
      let s := p'.reverse.append q.reverse
      have hs : s.IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        refine List.nodup_append.mpr ⟨hp'.reverse.support_nodup, hq.reverse.support_nodup.tail,
          fun x hx₁ y hy₂ hxy ↦ ?_⟩
        subst hxy
        have hxs := h_inter x hx₁ (Walk.cons_tail_support q.reverse ▸ List.mem_cons_of_mem b hy₂)
        have hnd := hq.reverse.support_nodup
        rw [← Walk.cons_tail_support q.reverse, List.nodup_cons] at hnd
        exact hnd.1 (hxs ▸ hy₂)
      have hs_len : 1 ≤ s.length := by
        rw [Walk.length_append, Walk.length_reverse, Walk.length_reverse]
        have := Walk.not_nil_iff_lt_length.mp hnq; omega
      have hs_rev_snd : s.reverse.snd = u := by
        have hqs : q.snd = u := rfl
        change (p'.reverse.append q.reverse).reverse.snd = u
        rw [Walk.reverse_append, Walk.reverse_reverse, Walk.reverse_reverse]
        cases q with
        | nil => exact absurd Walk.Nil.nil hnq
        | cons _ _ => simpa [Walk.snd, Walk.getVert_zero] using hqs
      exact ⟨s, hs, Walk.not_nil_iff_lt_length.mpr hs_len, hs_rev_snd⟩
  have hsr_inter : ∀ x ∈ s.support, x ∈ r.support → x = v := by
    intro x hxs hxr
    by_contra hxv
    have hx_rev : x ∈ s.reverse.support := by simpa [Walk.support_reverse] using hxs
    have hs_rev_nil : ¬ s.reverse.Nil := Walk.not_nil_iff_lt_length.mpr (by
      rw [Walk.length_reverse]; exact Walk.not_nil_iff_lt_length.mp hs_nil)
    have h1 := takeUntil_snd hs_rev_nil hx_rev hxv
    have h2 := takeUntil_snd hr_nil hxr hxv
    have hpath_eq : s.reverse.takeUntil x hx_rev = r.takeUntil x hxr :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path v x).elim
        ⟨_, hs.reverse.takeUntil hx_rev⟩ ⟨_, hr.takeUntil hxr⟩)
    have hsnd_eq : (s.reverse.takeUntil x hx_rev).snd = (r.takeUntil x hxr).snd :=
      congrArg Walk.snd hpath_eq
    rw [h1, h2, hs_rev_snd, hr_snd] at hsnd_eq
    exact hwu hsnd_eq.symm
  have hsr_path : (s.append r).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨hs.support_nodup, hr.support_nodup.tail,
      fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy
    have hxv := hsr_inter x hx₁ (Walk.cons_tail_support r ▸ List.mem_cons_of_mem v hy₂)
    have hnd := hr.support_nodup
    rw [← Walk.cons_tail_support r, List.nodup_cons] at hnd
    exact hnd.1 (hxv ▸ hy₂)
  have hel_eq : e_l = s.append r :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path b_l l).elim ⟨e_l, he_l⟩ ⟨_, hsr_path⟩)
  have hv_el : v ∈ e_l.support := by
    rw [hel_eq]; exact Walk.support_subset_support_append_right s r r.start_mem_support
  exact hv.2 ⟨hv.1, b_l, l, e_l, IsTree.isEndpath_of_mem_branchLeaves hT hl_bl he_l, hv_el⟩

/-- Every vertex of a two-branch tree lies in `branchSubtreeVerts T b₁ \ {b₁}`,
`branchSubtreeVerts T b₂ \ {b₂}`, or `p.support`. -/
theorem twoBranch_vertex_partition [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) (v : V) :
    v ∈ branchSubtreeVerts T b₁ \ {b₁} ∨ v ∈ branchSubtreeVerts T b₂ \ {b₂} ∨ v ∈ p.support := by
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  rcases IsTree.vertex_partition_of_branchVertexSet_nonempty hT ⟨b₁, hb₁⟩ v with
    ⟨b, hb, hv_sub⟩ | hbv | hv_int
  · rw [mem_branchGeSet_iff, hB] at hb
    rcases hb.1 with rfl | rfl
    · exact Or.inl hv_sub
    · exact Or.inr (Or.inl hv_sub)
  · rw [hB] at hbv
    rcases hbv with rfl | rfl
    · exact Or.inr (Or.inr p.start_mem_support)
    · exact Or.inr (Or.inr p.end_mem_support)
  · exact Or.inr (Or.inr (intDegTwoSet_subset_twoBranch_path hT hne hB hp hv_int))

/-- In a two-branch tree with branch vertices `b₁ ≠ b₂` and connecting path `p`, the interior
degree-`2` set `intDegTwoSet T` consists precisely of the internal vertices of `p`. -/
theorem twoBranch_intDegTwoSet_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) : intDegTwoSet T = {x | x ∈ p.support ∧ x ≠ b₁ ∧ x ≠ b₂} := by
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  ext x
  constructor
  · intro hx
    have hx_int : x ∈ interiorVerts T := by rw [interiorVerts_def]; exact Or.inr hx
    have hx_ne1 : x ≠ b₁ := fun h ↦
      Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hx.1 (h ▸ hb₁)
    have hx_ne2 : x ≠ b₂ := fun h ↦
      Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hx.1 (h ▸ hb₂)
    rcases twoBranch_vertex_partition hT hne hB hp x with hx1 | hx2 | hxp
    · exact False.elim (IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hx1.1 hx1.2
        hx_int)
    · exact False.elim (IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hx2.1 hx2.2
        hx_int)
    · exact ⟨hxp, hx_ne1, hx_ne2⟩
  · rintro ⟨hxp, hx1, hx2⟩
    have hx_nb : ¬ T.IsBranchVertex x := fun h ↦ by
      change x ∈ T.branchVertexSet at h; rw [hB] at h
      exact h.elim hx1 hx2
    have hx_deg : x ∈ degTwoSet T :=
      degTwo_of_internal_not_isBranchVertex hT.connected hp hxp hx1 hx2 hx_nb
    refine ⟨hx_deg, fun hxext ↦ ?_⟩
    obtain ⟨_, b, hb, l, hbl, q, hq, hxq⟩ :=
      (IsTree.mem_extDegTwoSet_iff_exists_branchLeaf_path hT ⟨b₁, hb₁⟩).mp hxext
    have hx_sub : x ∈ branchSubtreeVerts T b :=
      mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hbl, q, hq, hxq⟩)
    rw [hB] at hb
    rcases hb with rfl | rfl
    · exact twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp hxp hx1 hx_sub
    · exact twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne.symm
        (by rw [hB, Set.pair_comm]) hp.reverse (by simpa [Walk.support_reverse] using hxp)
        hx2 hx_sub

/-- The subgraph induced on `intDegTwoSet T` of a two-branch tree is isomorphic to
`pathGraph (p.length - 1)`. -/
noncomputable def twoBranchIntDegTwoEquivPathGraph [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    {p : T.Walk b₁ b₂} (hp : p.IsPath) :
    T.induce (intDegTwoSet T) ≃g pathGraph (p.length - 1) := by
  have hint_eq := twoBranch_intDegTwoSet_eq hT hne hB hp
  have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  let toV : Fin (p.length - 1) → ↥(intDegTwoSet T) := fun i ↦
    ⟨p.getVert (i.1 + 1), by
      rw [hint_eq]
      refine ⟨p.getVert_mem_support _, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (hp.getVert_eq_start_iff (by omega : i.1 + 1 ≤ p.length)).mp h; omega
      · have := (hp.getVert_eq_end_iff (by omega : i.1 + 1 ≤ p.length)).mp h; omega⟩
  have hmem_idx : ∀ x : ↥(intDegTwoSet T),
      ∃ m < p.length - 1, p.getVert (m + 1) = x.1 := fun x ↦ by
    have hx : x.1 ∈ p.support ∧ x.1 ≠ b₁ ∧ x.1 ≠ b₂ := by simpa [hint_eq] using x.2
    obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ hx.2.1 (by rw [← hm_eq, h, Walk.getVert_zero])
    have hm_lt : m < p.length :=
      lt_of_le_of_ne hm_le fun h ↦ hx.2.2 (by rw [← hm_eq, h, Walk.getVert_length])
    exact ⟨m - 1, by omega, by simpa [show m - 1 + 1 = m by omega] using hm_eq⟩
  let invV : ↥(intDegTwoSet T) → Fin (p.length - 1) := fun x ↦
    ⟨(hmem_idx x).choose, (hmem_idx x).choose_spec.1⟩
  refine {
    toFun := invV
    invFun := toV
    left_inv := fun x ↦ Subtype.ext (hmem_idx x).choose_spec.2
    right_inv := fun i ↦ by
      apply Fin.ext
      dsimp only [invV, toV]
      have hspec := (hmem_idx (toV i)).choose_spec
      have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hspec.2
      omega
    map_rel_iff' := by
      intro x y
      have hmap : ∀ (i j : Fin (p.length - 1)),
          (T.induce (intDegTwoSet T)).Adj (toV i) (toV j) ↔ (pathGraph (p.length - 1)).Adj i j := by
        intro i j
        rw [pathGraph_adj]
        change T.Adj (p.getVert (i.1 + 1)) (p.getVert (j.1 + 1)) ↔ _
        rw [← T.dist_eq_one_iff_adj,
          twoBranch_dist_getVert_getVert_of_isPath hT hp (by omega) (by omega)]
        omega
      have hx : toV (invV x) = x := Subtype.ext (hmem_idx x).choose_spec.2
      have hy : toV (invV y) = y := Subtype.ext (hmem_idx y).choose_spec.2
      conv_rhs => rw [← hx, ← hy]
      exact (hmap (invV x) (invV y)).symm }

/-- In a two-branch tree, `(intDegTwoFinset T).card = T.dist b₁ b₂ - 1`. -/
theorem twoBranch_card_intDegTwoFinset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) :
    (intDegTwoFinset T).card = T.dist b₁ b₂ - 1 := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath b₁ b₂
  have he := twoBranchIntDegTwoEquivPathGraph hT hne hB hp
  have hlen : p.length = T.dist b₁ b₂ := (hT.dist_eq_length_of_isPath hp).symm
  have hcard : Fintype.card ↥(intDegTwoSet T) = T.dist b₁ b₂ - 1 := by
    rw [Fintype.card_congr he.toEquiv, Fintype.card_fin, hlen]
  have hfin : (intDegTwoFinset T).card = Fintype.card ↥(intDegTwoSet T) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [mem_intDegTwoFinset])
  omega

/-- In a two-branch tree, `(interiorGraph T).indepNum = T.dist b₁ b₂ / 2`. -/
theorem twoBranch_indepNum_interiorGraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) :
    (interiorGraph T).indepNum = T.dist b₁ b₂ / 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath b₁ b₂
  have hb2 := twoBranch_branchNum_eq_two hne hB
  have hsm := IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2
  have hint : interiorVerts T = intDegTwoSet T := by
    rw [interiorVerts_def, hsm, Set.empty_union]
  let eInt : interiorGraph T ≃g T.induce (intDegTwoSet T) :=
    { toFun := fun x ↦ ⟨x.1, hint ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hint.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hpath := twoBranchIntDegTwoEquivPathGraph hT hne hB hp
  have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  have hplen : p.length = T.dist b₁ b₂ := (hT.dist_eq_length_of_isPath hp).symm
  rw [iso_indepNum_eq (eInt.trans hpath), twoBranch_pathGraph_indepNum, hplen,
    show T.dist b₁ b₂ - 1 + 1 = T.dist b₁ b₂ by omega]

/-- Cardinality partition for a two-branch tree:
`sumLeafVal T b₁ + sumLeafVal T b₂ + T.dist b₁ b₂ + 1 = Fintype.card V`. -/
theorem twoBranch_card_eq_sumLeafVal_add [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) :
    sumLeafVal T b₁ + sumLeafVal T b₂ + T.dist b₁ b₂ + 1 = Fintype.card V := by
  classical
  have hb1 : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb2 : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hpart := IsTree.sum_card_branchSubtreeFinset_sub_one_add hT ⟨b₁, hb1⟩
  have hge_eq : branchGeFinset T 1 = {b₁, b₂} := by
    ext b; rw [mem_branchGeFinset, mem_branchGeSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hb, _⟩ ↦ ?_, ?_⟩
    · rw [hB] at hb; exact hb
    · rintro (rfl | rfl)
      · have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne hB
        rw [card_branchLeavesFinset_eq_ncard] at h2; exact ⟨hb1, by omega⟩
      · have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne.symm (by rw [hB, Set.pair_comm])
        rw [card_branchLeavesFinset_eq_ncard] at h2; exact ⟨hb2, by omega⟩
  rw [hge_eq, Finset.sum_pair hne,
    IsTree.card_branchSubtreeFinset_eq_sumLeafVal_add_one hT hb1,
    IsTree.card_branchSubtreeFinset_eq_sumLeafVal_add_one hT hb2,
    twoBranch_branchNum_eq_two hne hB,
    twoBranch_card_intDegTwoFinset hT hne hB] at hpart
  have hd_pos : 1 ≤ T.dist b₁ b₂ := hT.connected.pos_dist_of_ne hne
  omega

/-- Partition of `broadcastWeight f` across the two branch subtrees and internal degree-`2` path
for any two-branch tree. -/
theorem twoBranch_broadcastWeight_partition [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) (f : V → ℕ) :
    broadcastWeight f = ∑ v ∈ branchSubtreeFinset T b₁, f v +
      ∑ v ∈ branchSubtreeFinset T b₂, f v + ∑ u ∈ intDegTwoFinset T, f u := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hint_eq := twoBranch_intDegTwoSet_eq hT hne hB hp
  have huniv : branchSubtreeFinset T b₁ ∪ branchSubtreeFinset T b₂ ∪ intDegTwoFinset T =
      Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_branchSubtreeFinset, mem_intDegTwoFinset,
      Finset.mem_univ, iff_true]
    rcases twoBranch_vertex_partition hT hne hB hp v with hv1 | hv2 | hvp
    · exact Or.inl (Or.inl hv1.1)
    · exact Or.inl (Or.inr hv2.1)
    · by_cases h1 : v = b₁
      · exact Or.inl (Or.inl (h1 ▸ mem_branchSubtreeVerts_self T b₁))
      · by_cases h2 : v = b₂
        · exact Or.inl (Or.inr (h2 ▸ mem_branchSubtreeVerts_self T b₂))
        · refine Or.inr ?_; rw [hint_eq]; exact ⟨hvp, h1, h2⟩
  have hdisj12 : Disjoint (branchSubtreeFinset T b₁) (branchSubtreeFinset T b₂) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ Set.disjoint_left.mp
      (IsTree.disjoint_branchSubtreeVerts hT hb₁ hb₂ hne) (mem_branchSubtreeFinset.mp hv1)
      (mem_branchSubtreeFinset.mp hv2)
  have hdisj12_int : Disjoint (branchSubtreeFinset T b₁ ∪ branchSubtreeFinset T b₂)
      (intDegTwoFinset T) := Finset.disjoint_left.mpr fun v hv12 hvint ↦ by
    rw [Finset.mem_union, mem_branchSubtreeFinset, mem_branchSubtreeFinset] at hv12
    rw [mem_intDegTwoFinset] at hvint
    rcases hv12 with hv1 | hv2
    · by_cases h1 : v = b₁
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hvint.1 (h1 ▸ hb₁)
      · exact IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hv1 h1
          (by rw [interiorVerts_def]; exact Or.inr hvint)
    · by_cases h2 : v = b₂
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hvint.1 (h2 ▸ hb₂)
      · exact IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne hT hv2 h2
          (by rw [interiorVerts_def]; exact Or.inr hvint)
  rw [broadcastWeight_def, ← huniv, Finset.sum_union hdisj12_int, Finset.sum_union hdisj12]

end TwoBranchStructure

/-! ### 3. Lower Bound Constructions for Two-Branch Trees -/

section TwoBranchLowerBound

variable {V : Type*}

/-- Broadcast assigning `T.dist x b₂` to a leaf `x ∈ L(b₁)`, `T.dist b₂ l` to every leaf
`l ∈ L(b₂)`, and `0` elsewhere. -/
noncomputable def twoBranchGainBroadcast (T : SimpleGraph V) (b₂ x : V) (v : V) : ℕ := by
  classical
  exact if v = x then T.dist x b₂ else if v ∈ branchLeaves T b₂ then T.dist b₂ v else 0

lemma twoBranchGainBroadcast_def (T : SimpleGraph V) (b₂ x v : V) :
    twoBranchGainBroadcast T b₂ x v = by
      classical
      exact if v = x then T.dist x b₂ else if v ∈ branchLeaves T b₂ then T.dist b₂ v else 0 :=
  rfl

/-- `twoBranchGainBroadcast T b₂ x` is boundary-independent whenever `T` is a two-branch
tree and `x ∈ branchLeaves T b₁`. -/
theorem isBnIndep_twoBranchGainBroadcast {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ x : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    (hx : x ∈ branchLeaves T b₁) :
    IsBnIndep T (twoBranchGainBroadcast T b₂ x) := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hx_not2 : x ∉ branchLeaves T b₂ := fun hx2 ↦
    hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx hx2)
  let f := twoBranchGainBroadcast T b₂ x
  have hfx : f x = T.dist x b₂ := by simp [f, twoBranchGainBroadcast_def]
  have hfl : ∀ {l : V}, l ∈ branchLeaves T b₂ → f l = T.dist b₂ l := fun {l} hl ↦ by
    have hlx : l ≠ x := fun h ↦ hx_not2 (h ▸ hl)
    dsimp only [f]; rw [twoBranchGainBroadcast_def]; split_ifs <;> simp_all
  have hf_mem : ∀ {u : V}, u ∈ posSet f → u = x ∨ u ∈ branchLeaves T b₂ := fun {u} hu ↦ by
    rw [mem_posSet_iff] at hu; dsimp only [f] at hu; rw [twoBranchGainBroadcast_def] at hu
    split_ifs at hu with hux hul
    · exact Or.inl hux
    · exact Or.inr hul
    · omega
  have hbc : IsBroadcast T f := fun v ↦ by
    dsimp only [f]; rw [twoBranchGainBroadcast_def]
    split_ifs with hvx hvl
    · rw [hvx]; exact dist_le_compEccent hT.connected
    · rw [SimpleGraph.dist_comm]; exact dist_le_compEccent hT.connected
    · exact bot_le
  refine ⟨hbc, fun u hu v hv huv z ⟨hzu, hzv⟩ ↦ ?_⟩
  have hpair_case : ∀ {a c : V}, a = x → c ∈ branchLeaves T b₂ →
      z ∈ fNeighborhood T f a → z ∈ fNeighborhood T f c →
      z ∈ fBoundary T f a ∩ fBoundary T f c := fun {a c} ha hc hza hzc ↦ by
    have hdza : T.dist a z ≤ T.dist a b₂ := by
      have := (mem_fNeighborhood_iff_dist hT.connected).mp hza; rwa [ha, hfx, ← ha] at this
    have hdzc : T.dist c z ≤ T.dist b₂ c := by
      have := (mem_fNeighborhood_iff_dist hT.connected).mp hzc; rwa [hfl hc] at this
    have hz_sub2 : z ∈ branchSubtreeVerts T b₂ :=
      IsTree.mem_branchSubtreeVerts_of_dist_le hT hc hdzc
    have ha_sub1 : a ∈ branchSubtreeVerts T b₁ := by
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ a
      exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨a, ha ▸ hx, q, hq, q.end_mem_support⟩)
    have ha_not2 : a ∉ branchSubtreeVerts T b₂ :=
      Set.disjoint_left.mp (IsTree.disjoint_branchSubtreeVerts hT hb₁ hb₂ hne) ha_sub1
    have hdac := twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts hT hz_sub2 ha_not2
    have hzb2 : z = b₂ := by
      by_contra hne_z
      have hpos := hT.connected.pos_dist_of_ne (fun h ↦ hne_z h.symm)
      omega
    subst hzb2
    exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr (by rw [ha, hfx, ← ha]),
      (mem_fBoundary_iff_dist hT.connected).mpr (by rw [hfl hc, SimpleGraph.dist_comm])⟩
  rcases hf_mem hu with hu_eq | hu2 <;> rcases hf_mem hv with hv_eq | hv2
  · exact absurd (hu_eq.trans hv_eq.symm) huv
  · exact hpair_case hu_eq hv2 hzu hzv
  · have h := hpair_case hv_eq hu2 hzv hzu; exact ⟨h.2, h.1⟩
  · have hdz_u : T.dist u z ≤ T.dist b₂ u := by
      have := (mem_fNeighborhood_iff_dist hT.connected).mp hzu
      change T.dist u z ≤ f u at this; rwa [hfl hu2] at this
    have hdz_v : T.dist v z ≤ T.dist b₂ v := by
      have := (mem_fNeighborhood_iff_dist hT.connected).mp hzv
      change T.dist v z ≤ f v at this; rwa [hfl hv2] at this
    obtain ⟨pu, hpu⟩ := hT.connected.exists_isPath b₂ u
    obtain ⟨pv, hpv⟩ := hT.connected.exists_isPath b₂ v
    have hzu_p := IsTree.mem_support_of_dist_le_endpath hT hu2 hpu hdz_u
    have hzv_p := IsTree.mem_support_of_dist_le_endpath hT hv2 hpv hdz_v
    have hzb2 : z = b₂ := by
      by_contra hne_z
      exact huv (twoBranch_eq_leaf_of_mem_endpaths_same hT hu2 hv2 hpu hpv hzu_p hzv_p hne_z)
    subst hzb2
    exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr
        (by change T.dist u z = f u; rw [hfl hu2, SimpleGraph.dist_comm]),
      (mem_fBoundary_iff_dist hT.connected).mpr
        (by change T.dist v z = f v; rw [hfl hv2, SimpleGraph.dist_comm])⟩

/-- Weight formula for `twoBranchGainBroadcast`. -/
theorem broadcastWeight_twoBranchGainBroadcast [Fintype V] {T : SimpleGraph V}
    {b₁ b₂ x : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂})
    (hx : x ∈ branchLeaves T b₁) :
    broadcastWeight (twoBranchGainBroadcast T b₂ x) = T.dist x b₂ + sumLeafVal T b₂ := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hx_not2 : x ∉ branchLeaves T b₂ := fun hx2 ↦
    hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx hx2)
  have hx_not_fin : x ∉ branchLeavesFinset T b₂ := fun hm ↦
    hx_not2 (mem_branchLeavesFinset.mp hm)
  let S := insert x (branchLeavesFinset T b₂)
  rw [broadcastWeight_def, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hrest : ∑ v ∈ Finset.univ \ S, twoBranchGainBroadcast T b₂ x v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      have hv_not := (Finset.mem_sdiff.mp hv).2
      simp only [S, Finset.mem_insert, mem_branchLeavesFinset, not_or] at hv_not
      simp [twoBranchGainBroadcast_def, hv_not.1, hv_not.2]
  have hS_sum : ∑ v ∈ S, twoBranchGainBroadcast T b₂ x v =
      T.dist x b₂ + sumLeafVal T b₂ := by
    rw [Finset.sum_insert hx_not_fin]
    have hfx : twoBranchGainBroadcast T b₂ x x = T.dist x b₂ := by
      simp [twoBranchGainBroadcast_def]
    have hL : ∑ v ∈ branchLeavesFinset T b₂, twoBranchGainBroadcast T b₂ x v =
        sumLeafVal T b₂ := by
      rw [sumLeafVal_def]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlx : l ≠ x := fun h ↦ hx_not_fin (h ▸ hl)
      rw [twoBranchGainBroadcast_def]
      split_ifs <;> simp_all [mem_branchLeavesFinset.mp hl]
    rw [hfx, hL]
  rw [hrest, zero_add, hS_sum]

/-- Lower bound for two-branch trees:
`n - 1 - min ((dist_T(b₁, b₂) + 1) / 2) (min (lossVal T b₁) (lossVal T b₂)) ≤ α_bn(T)`. -/
theorem twoBranch_lower_bound [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) :
    Fintype.card V - 1 - min ((T.dist b₁ b₂ + 1) / 2) (min (lossVal T b₁) (lossVal T b₂)) ≤
      bnIndepBroadcastNum T := by
  have hb2 := twoBranch_branchNum_eq_two hne hB
  have hcard := twoBranch_card_eq_sumLeafVal_add hT hne hB
  have hlb1 : Fintype.card V - 1 - (T.dist b₁ b₂ + 1) / 2 ≤ bnIndepBroadcastNum T := by
    have hgen := IsTree.lowerBound_bnIndepBroadcastNum hT (by omega : 1 ≤ branchNum T)
    have hle_n := IsTree.branchNum_add_card_intDegTwoFinset_le_card hT (by omega : 1 ≤ branchNum T)
    rw [hb2, twoBranch_card_intDegTwoFinset hT hne hB,
      twoBranch_indepNum_interiorGraph hT hne hB] at hgen
    rw [hb2, twoBranch_card_intDegTwoFinset hT hne hB] at hle_n
    have hpos : 1 ≤ T.dist b₁ b₂ := hT.connected.pos_dist_of_ne hne
    omega
  have hloss_bound : ∀ {a c : V}, a ≠ c → T.branchVertexSet = {a, c} →
      Fintype.card V - 1 - lossVal T a ≤ bnIndepBroadcastNum T := by
    intro a c hac hBac
    have h2c := twoBranch_two_le_card_branchLeavesFinset hT hac hBac
    obtain ⟨x, hx, hxmax⟩ :=
      exists_mem_dist_eq_maxLeafVal (T := T) (b := a) (Finset.card_pos.mp (by omega))
    have hx_bl : x ∈ branchLeaves T a := mem_branchLeavesFinset.mp hx
    have hbn := isBnIndep_twoBranchGainBroadcast hT hac hBac hx_bl
    have hwt := broadcastWeight_twoBranchGainBroadcast hac hBac hx_bl
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a c
    have hx_sub : x ∈ branchSubtreeVerts T a := by
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath a x
      exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x, hx_bl, q, hq, q.end_mem_support⟩)
    have hdx_c : T.dist x c = T.dist x a + T.dist a c :=
      twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hac hBac hp hx_sub p.end_mem_support
    have hcard_ac := twoBranch_card_eq_sumLeafVal_add hT hac hBac
    have hloss := maxLeafVal_add_lossVal_eq_sumLeafVal T a
    have hle := hbn.broadcastWeight_le
    rw [hwt, hdx_c, SimpleGraph.dist_comm (u := x) (v := a), hxmax] at hle
    omega
  have hlb2 := hloss_bound hne hB
  have hlb3 : Fintype.card V - 1 - lossVal T b₂ ≤ bnIndepBroadcastNum T :=
    hloss_bound hne.symm (by rw [hB, Set.pair_comm])
  omega

end TwoBranchLowerBound

/-! ### 4. Branch-Vertex Zero and Subtree Weight Bounds -/

section BranchSubtreeWeight

variable {V : Type*}

/-- In an `α_bn(T)`-broadcast whose values `> 1` are supported on leaves, any branch vertex with
at least two attached leaves must broadcast with strength `0`. -/
theorem twoBranch_alpha_branchVertex_zero [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b : V} (hb : b ∈ T.branchVertexSet) (h2 : 2 ≤ (branchLeaves T b).ncard)
    {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet) : f b = 0 := by
  classical
  have hfb_le1 : f b ≤ 1 := by
    by_contra hgt1
    exact notMem_leafSet_of_mem_branchVertexSet hb (hgt (mem_gtOneSet_iff.mpr (by omega)))
  by_contra hne0
  have hfb1 : f b = 1 := by omega
  have hno_reach_b : ∀ v ∈ posSet f, v ≠ b → f v < T.dist v b := by
    intro v hv hvb
    by_contra hge; push Not at hge
    have hbd := (hf.1.2 b (mem_posSet_iff.mpr (by omega)) v hv hvb.symm
      ⟨mem_fNeighborhood_self T f b, (mem_fNeighborhood_iff_dist hT.connected).mpr hge⟩).1
    rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd; omega
  let g : V → ℕ := fun u ↦
    if u ∈ branchSubtreeVerts T b then (if u ∈ branchLeaves T b then T.dist b u else 0) else f u
  have hg_bc : IsBroadcast T g := fun u ↦ by
    dsimp only [g]; split_ifs
    · rw [SimpleGraph.dist_comm]; exact dist_le_compEccent hT.connected
    · exact bot_le
    · exact hf.1.1 u
  have hg_bn : IsBnIndep T g := by
    refine ⟨hg_bc, fun u hu v hv huv z ⟨hzu, hzv⟩ ↦ ?_⟩
    have hcase_in : ∀ {w₁ w₂ : V}, w₁ ∈ branchSubtreeVerts T b → w₁ ∈ posSet g →
        w₂ ∉ branchSubtreeVerts T b → w₂ ∈ posSet g →
        z ∈ fNeighborhood T g w₁ → z ∈ fNeighborhood T g w₂ →
        z ∈ fBoundary T g w₁ ∩ fBoundary T g w₂ := by
      intro w₁ w₂ hw1_sub hw1_pos hw2_not hw2_pos hzw₁ hzw₂
      have hw1_bl : w₁ ∈ branchLeaves T b := by
        by_contra hnl; rw [mem_posSet_iff] at hw1_pos; dsimp only [g] at hw1_pos
        split_ifs at hw1_pos; omega
      have gw1 : g w₁ = T.dist b w₁ := by dsimp only [g]; split_ifs; rfl
      have gw2 : g w₂ = f w₂ := by dsimp only [g]; split_ifs; rfl
      have hw2_f : w₂ ∈ posSet f := by rw [mem_posSet_iff] at hw2_pos ⊢; rwa [← gw2]
      have hw2_neb : w₂ ≠ b := fun h ↦ hw2_not (h ▸ mem_branchSubtreeVerts_self T b)
      have hz_sub : z ∈ branchSubtreeVerts T b := IsTree.mem_branchSubtreeVerts_of_dist_le hT hw1_bl
        (by have := (mem_fNeighborhood_iff_dist hT.connected).mp hzw₁; rwa [gw1] at this)
      have hdw2z := twoBranch_dist_eq_add_of_notMem_branchSubtreeVerts hT hz_sub hw2_not
      have hdw2z_le : T.dist w₂ z ≤ f w₂ := by
        have := (mem_fNeighborhood_iff_dist hT.connected).mp hzw₂; rwa [gw2] at this
      have hlt := hno_reach_b w₂ hw2_f hw2_neb; omega
    by_cases hu_sub : u ∈ branchSubtreeVerts T b <;> by_cases hv_sub : v ∈ branchSubtreeVerts T b
    · have hu_bl : u ∈ branchLeaves T b := by
        by_contra hnl; rw [mem_posSet_iff] at hu; dsimp only [g] at hu; split_ifs at hu; omega
      have hv_bl : v ∈ branchLeaves T b := by
        by_contra hnl; rw [mem_posSet_iff] at hv; dsimp only [g] at hv; split_ifs at hv; omega
      have hgu : g u = T.dist b u := by dsimp only [g]; split_ifs; rfl
      have hgv : g v = T.dist b v := by dsimp only [g]; split_ifs; rfl
      have hdz_u : T.dist u z ≤ T.dist b u := by
        have := (mem_fNeighborhood_iff_dist hT.connected).mp hzu; rwa [hgu] at this
      have hdz_v : T.dist v z ≤ T.dist b v := by
        have := (mem_fNeighborhood_iff_dist hT.connected).mp hzv; rwa [hgv] at this
      obtain ⟨pu, hpu⟩ := hT.connected.exists_isPath b u
      obtain ⟨pv, hpv⟩ := hT.connected.exists_isPath b v
      have hzb : z = b := by
        by_contra hne_z
        exact huv (twoBranch_eq_leaf_of_mem_endpaths_same hT hu_bl hv_bl hpu hpv
          (IsTree.mem_support_of_dist_le_endpath hT hu_bl hpu hdz_u)
          (IsTree.mem_support_of_dist_le_endpath hT hv_bl hpv hdz_v) hne_z)
      subst hzb
      exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr (by rw [hgu, SimpleGraph.dist_comm]),
        (mem_fBoundary_iff_dist hT.connected).mpr (by rw [hgv, SimpleGraph.dist_comm])⟩
    · exact hcase_in hu_sub hu hv_sub hv hzu hzv
    · have hres := hcase_in hv_sub hv hu_sub hu hzv hzu; exact ⟨hres.2, hres.1⟩
    · have hgu : g u = f u := by dsimp only [g]; split_ifs; rfl
      have hgv : g v = f v := by dsimp only [g]; split_ifs; rfl
      have hu_f : u ∈ posSet f := by rw [mem_posSet_iff] at hu ⊢; rwa [← hgu]
      have hv_f : v ∈ posSet f := by rw [mem_posSet_iff] at hv ⊢; rwa [← hgv]
      have hzu' : z ∈ fNeighborhood T f u := by
        rw [mem_fNeighborhood_iff_dist hT.connected, ← hgu]
        exact (mem_fNeighborhood_iff_dist hT.connected).mp hzu
      have hzv' : z ∈ fNeighborhood T f v := by
        rw [mem_fNeighborhood_iff_dist hT.connected, ← hgv]
        exact (mem_fNeighborhood_iff_dist hT.connected).mp hzv
      have hbd := hf.1.2 u hu_f v hv_f huv ⟨hzu', hzv'⟩
      exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr
          (by rw [hgu]; exact (mem_fBoundary_iff_dist hT.connected).mp hbd.1),
        (mem_fBoundary_iff_dist hT.connected).mpr
          (by rw [hgv]; exact (mem_fBoundary_iff_dist hT.connected).mp hbd.2)⟩
  let pathOf (l : V) : T.Walk b l := (hT.connected.exists_isPath b l).choose
  have hpathOf : ∀ l, (pathOf l).IsPath := fun l ↦ (hT.connected.exists_isPath b l).choose_spec
  let arm (l : V) : Finset V := (pathOf l).support.tail.toFinset
  have hmem_arm : ∀ l x, x ∈ arm l ↔ x ∈ (pathOf l).support ∧ x ≠ b := fun l x ↦ by
    simp only [arm, List.mem_toFinset]
    refine ⟨fun hx ↦ ⟨Walk.cons_tail_support (pathOf l) ▸ List.mem_cons_of_mem b hx, fun h ↦ ?_⟩,
      fun ⟨hx, hxb⟩ ↦ ?_⟩
    · have hnd := (hpathOf l).support_nodup
      rw [← Walk.cons_tail_support (pathOf l), List.nodup_cons] at hnd; exact hnd.1 (h ▸ hx)
    · rw [← Walk.cons_tail_support (pathOf l)] at hx; exact (List.mem_cons.mp hx).resolve_left hxb
  have hbi : (branchLeavesFinset T b).biUnion arm = (branchSubtreeFinset T b).erase b := by
    ext x; simp only [Finset.mem_biUnion, mem_branchLeavesFinset, hmem_arm, Finset.mem_erase,
      mem_branchSubtreeFinset, mem_branchSubtreeVerts_iff]
    refine ⟨fun ⟨l, hl, hx, hxb⟩ ↦ ⟨hxb, Or.inr ⟨l, hl, pathOf l, hpathOf l, hx⟩⟩, ?_⟩
    rintro ⟨hxb, rfl | ⟨l, hl, p, hp, hxp⟩⟩
    · exact absurd rfl hxb
    · have hp_eq : p = pathOf l := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path b l).elim ⟨p, hp⟩ ⟨pathOf l, hpathOf l⟩)
      exact ⟨l, hl, hp_eq ▸ hxp, hxb⟩
  have hdisj_arm : Set.PairwiseDisjoint (branchLeavesFinset T b : Set V) arm :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [hmem_arm] at hx₁ hx₂
      exact hne (twoBranch_eq_leaf_of_mem_endpaths_same hT (mem_branchLeavesFinset.mp hl₁)
        (mem_branchLeavesFinset.mp hl₂) (hpathOf l₁) (hpathOf l₂) hx₁.1 hx₂.1 hx₁.2)
  have harm_le : ∀ l ∈ branchLeavesFinset T b, ∑ u ∈ arm l, f u ≤ T.dist b l - 1 := by
    intro l hl
    have hl_bl : l ∈ branchLeaves T b := mem_branchLeavesFinset.mp hl
    have hlb : l ≠ b := fun h ↦ notMem_leafSet_of_mem_branchVertexSet hb (h ▸ hl_bl.1)
    let q := pathOf l
    have hq : q.IsPath := hpathOf l
    let d := T.dist b l
    have hq_len : q.length = d := (hT.dist_eq_length_of_isPath hq).symm
    have hd_pos : 1 ≤ d := hT.connected.pos_dist_of_ne hlb.symm
    have hfl_lt : f l < d := by
      by_cases hfl0 : f l = 0
      · omega
      · have hdc : d = T.dist l b := SimpleGraph.dist_comm
        rw [hdc]; exact hno_reach_b l (mem_posSet_iff.mpr (Nat.pos_of_ne_zero hfl0)) hlb
    let idxMap : Fin d → V := fun i ↦ q.getVert (i.1 + 1)
    have hinj : Function.Injective idxMap := fun i j hij ↦ Fin.ext (by
      have := hq.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hij
      omega)
    have harm_eq : arm l = Finset.univ.image idxMap := by
      ext x; rw [hmem_arm, Finset.mem_image]
      refine ⟨fun ⟨hx_supp, hxb⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ?_⟩
      · obtain ⟨k, hkx, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        rw [hq_len] at hk_le
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ hxb (by rw [← hkx, h, Walk.getVert_zero])
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by
          simpa [idxMap, show k - 1 + 1 = k by omega] using hkx⟩
      · subst hi
        exact ⟨q.getVert_mem_support _, fun h ↦ by
          have := (hq.getVert_eq_start_iff (by omega : i.1 + 1 ≤ q.length)).mp h; omega⟩
    rw [harm_eq, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    let K : Finset (Fin d) := Finset.univ.filter fun i ↦ i.1 + 1 < d - f l
    have hle_pt : ∀ i ∈ Finset.univ, f (idxMap i) ≤
        (if i.1 + 1 = d then f l else 0) + (if i ∈ K then 1 else 0) := fun i _ ↦ by
      dsimp only [idxMap]
      by_cases hlast : i.1 + 1 = d
      · have hget : q.getVert (i.1 + 1) = l := by rw [hlast, ← hq_len, Walk.getVert_length]
        rw [hget]; split_ifs <;> omega
      · by_cases hiK : i ∈ K
        · have hnl : q.getVert (i.1 + 1) ∉ T.leafSet := fun hl' ↦
            (isNonLeaf_of_internal_isPath hq (q.getVert_mem_support _)
              (fun h ↦ by
                have := (hq.getVert_eq_start_iff (by omega : i.1 + 1 ≤ q.length)).mp h; omega)
              (fun h ↦ by
                have := (hq.getVert_eq_end_iff (by omega : i.1 + 1 ≤ q.length)).mp h; omega)
              ).not_isLeaf (T.mem_leafSet_iff.mp hl')
          have hle1 : f (q.getVert (i.1 + 1)) ≤ 1 := by
            by_contra hgt1; exact hnl (hgt (mem_gtOneSet_iff.mpr (by omega)))
          simp [hlast, hiK, hle1]
        · have hi_ge : d - f l ≤ i.1 + 1 := by
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiK; exact hiK
          have hdl_u : T.dist l (q.getVert (i.1 + 1)) ≤ f l := by
            have := IsTree.dist_getVert_end_of_isPath hT hq (i.1 + 1)
            rw [SimpleGraph.dist_comm, this, hq_len]; change d - (i.1 + 1) ≤ f l; omega
          have hzero : f (q.getVert (i.1 + 1)) = 0 := by
            by_contra hpos
            have hfu : 0 < f (q.getVert (i.1 + 1)) := by omega
            have hne_ul : q.getVert (i.1 + 1) ≠ l := fun h ↦ by
              have := (hq.getVert_eq_end_iff (by omega : i.1 + 1 ≤ q.length)).mp h; omega
            have hbd := (hf.1.2 _ (mem_posSet_iff.mpr hfu) l (mem_posSet_iff.mpr (by omega)) hne_ul
              ⟨mem_fNeighborhood_self T f _, (mem_fNeighborhood_iff_dist hT.connected).mpr hdl_u⟩).1
            rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd; omega
          simp [hzero]
    have hsum1 : ∑ i : Fin d, f (idxMap i) ≤ f l + K.card := by
      refine (Finset.sum_le_sum hle_pt).trans ?_
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin d, (if i.1 + 1 = d then f l else 0) ≤ f l := by
        let last : Fin d := ⟨d - 1, by omega⟩
        have hsing : ∀ i : Fin d,
            (if i.1 + 1 = d then f l else 0) = if i = last then f l else 0 := fun i ↦ by
          by_cases hi : i = last
          · subst hi; simp [last, Nat.sub_add_cancel hd_pos]
          · have hne : i.1 + 1 ≠ d := fun h' ↦ hi (Fin.ext (by simp [last]; omega))
            simp [hi, hne]
        simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact le_rfl
      have hK_sum : ∑ i : Fin d, (if i ∈ K then 1 else 0) = K.card := by simp
      omega
    have hK_card : K.card ≤ d - 1 - f l := by
      let toF : K → Fin (d - 1 - f l) := fun i ↦
        ⟨i.1.1, by have := (Finset.mem_filter.mp i.2).2; omega⟩
      have hinjK : Function.Injective toF := fun x y hxy ↦ Subtype.ext (Fin.ext (by
        have := congrArg Fin.val hxy; dsimp only [toF] at this; exact this))
      simpa using Fintype.card_le_of_injective toF hinjK
    omega
  have hsum_f_sub : ∑ u ∈ branchSubtreeFinset T b, f u < sumLeafVal T b := by
    have hb_mem : b ∈ branchSubtreeFinset T b :=
      mem_branchSubtreeFinset.mpr (mem_branchSubtreeVerts_self T b)
    rw [← Finset.add_sum_erase _ f hb_mem, hfb1, ← hbi, Finset.sum_biUnion hdisj_arm]
    have hsum1 := Finset.sum_le_sum harm_le
    have hsum2 : (∑ l ∈ branchLeavesFinset T b, (T.dist b l - 1)) +
        (branchLeavesFinset T b).card = sumLeafVal T b := by
      have hcard_eq : (branchLeavesFinset T b).card =
          ∑ _ ∈ branchLeavesFinset T b, 1 := by simp
      rw [sumLeafVal_def, hcard_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlb : l ≠ b := fun h ↦
        notMem_leafSet_of_mem_branchVertexSet hb (h ▸ (mem_branchLeavesFinset.mp hl).1)
      have := hT.connected.pos_dist_of_ne hlb.symm; omega
    have h2' : 2 ≤ (branchLeavesFinset T b).card := by rwa [card_branchLeavesFinset_eq_ncard]
    omega
  have hsum_g_sub : ∑ u ∈ branchSubtreeFinset T b, g u = sumLeafVal T b := by
    have hsub : branchLeavesFinset T b ⊆ branchSubtreeFinset T b := fun l hl ↦ by
      rw [mem_branchSubtreeFinset, mem_branchSubtreeVerts_iff]
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath b l
      exact Or.inr ⟨l, mem_branchLeavesFinset.mp hl, p, hp, p.end_mem_support⟩
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ u ∈ branchSubtreeFinset T b \ branchLeavesFinset T b, g u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
        rw [mem_branchSubtreeFinset] at hu1; rw [mem_branchLeavesFinset] at hu2
        dsimp only [g]; split_ifs; rfl
    have hleaves : ∑ l ∈ branchLeavesFinset T b, g l = sumLeafVal T b := by
      rw [sumLeafVal_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have h1 := mem_branchSubtreeFinset.mp (hsub hl)
      have h2 := mem_branchLeavesFinset.mp hl
      dsimp only [g]; split_ifs; rfl
    rw [hzero, zero_add, hleaves]
  have hwt_lt : broadcastWeight f < broadcastWeight g := by
    rw [broadcastWeight_def, broadcastWeight_def,
      ← Finset.sum_add_sum_compl (branchSubtreeFinset T b) f,
      ← Finset.sum_add_sum_compl (branchSubtreeFinset T b) g]
    have hcompl : ∑ u ∈ (branchSubtreeFinset T b)ᶜ, g u = ∑ u ∈ (branchSubtreeFinset T b)ᶜ, f u :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hnot : u ∉ branchSubtreeVerts T b := by
          simpa [Finset.mem_compl, mem_branchSubtreeFinset] using hu
        dsimp only [g]; split_ifs; rfl
    rw [hcompl, hsum_g_sub]; omega
  have hle := hg_bn.broadcastWeight_le
  rw [hf.2] at hwt_lt
  omega

/-- Restriction of a bn-independent broadcast `f` to `branchSubtree T b` when `f b = 0` and
`f l ≤ T.dist b l` for every `l ∈ L(b)` has total weight on `V(T_b)` at most `sumLeafVal T b`. -/
theorem twoBranch_sum_branchSubtree_le [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b : V} (hb : b ∈ T.branchVertexSet) {f : V → ℕ} (hf : IsBnIndep T f) (hfb : f b = 0)
    (hgt : gtOneSet f ⊆ T.leafSet) (hle : ∀ l ∈ branchLeaves T b, f l ≤ T.dist b l) :
    ∑ v ∈ branchSubtreeFinset T b, f v ≤ sumLeafVal T b := by
  classical
  let Tb := branchSubtree T b
  have hTb_tree : Tb.IsTree := IsTree.isTree_branchSubtree hT b
  let fb : ↥(branchSubtreeVerts T b) → ℕ := fun v ↦ f v.1
  have hfb_bc : IsBroadcast Tb fb := fun v ↦ by
    by_cases hvb : v.1 = b
    · simp [fb, hvb, hfb]
    · by_cases hvl : v.1 ∈ branchLeaves T b
      · have hdist : Tb.dist ⟨b, mem_branchSubtreeVerts_self T b⟩ v = T.dist b v.1 :=
          IsTree.dist_branchSubtree_eq hT b _ _
        have hle' : fb v ≤ Tb.dist v ⟨b, mem_branchSubtreeVerts_self T b⟩ := by
          rw [SimpleGraph.dist_comm, hdist]; exact hle v.1 hvl
        exact (Nat.cast_le.mpr hle').trans (dist_le_compEccent hTb_tree.connected)
      · obtain ⟨l, hl, p, hp, hvp⟩ := (mem_branchSubtreeVerts_iff.mp v.2).resolve_left hvb
        have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
        have hv_nl : v.1 ∉ T.leafSet := by
          by_cases hv_l : v.1 = l
          · exact False.elim (hvl (hv_l ▸ hl))
          · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
              ((isEndpath_iff.mp hend).2.2 v.1 hvp hvb hv_l)
        have hv1 : fb v ≤ 1 := by
          dsimp only [fb]
          by_contra hgt1
          exact hv_nl (hgt (mem_gtOneSet_iff.mpr (by omega)))
        have : Nontrivial ↥(branchSubtreeVerts T b) := ⟨⟨v, ⟨b, mem_branchSubtreeVerts_self T b⟩,
          fun h ↦ hvb (congrArg Subtype.val h)⟩⟩
        exact (Nat.cast_le.mpr hv1).trans
          (by simpa using one_le_compEccent_of_connected hTb_tree.connected v)
  have hfb_bn : IsBnIndep Tb fb := by
    refine ⟨hfb_bc, fun u hu v hv huv z ⟨hzu, hzv⟩ ↦ ?_⟩
    have hzu' : z.1 ∈ fNeighborhood T f u.1 := by
      rw [mem_fNeighborhood_iff_dist hT.connected, ← IsTree.dist_branchSubtree_eq hT b]
      exact (mem_fNeighborhood_iff_dist hTb_tree.connected).mp hzu
    have hzv' : z.1 ∈ fNeighborhood T f v.1 := by
      rw [mem_fNeighborhood_iff_dist hT.connected, ← IsTree.dist_branchSubtree_eq hT b]
      exact (mem_fNeighborhood_iff_dist hTb_tree.connected).mp hzv
    have hbd := hf.2 u.1 hu v.1 hv (fun h ↦ huv (Subtype.ext h)) ⟨hzu', hzv'⟩
    exact ⟨(mem_fBoundary_iff_dist hTb_tree.connected).mpr
        (by rw [IsTree.dist_branchSubtree_eq hT b]
            exact (mem_fBoundary_iff_dist hT.connected).mp hbd.1),
      (mem_fBoundary_iff_dist hTb_tree.connected).mpr
        (by rw [IsTree.dist_branchSubtree_eq hT b]
            exact (mem_fBoundary_iff_dist hT.connected).mp hbd.2)⟩
  have hle_num := IsTree.bnIndepBroadcastNum_le_card_sub_one hTb_tree
  have hwt := hfb_bn.broadcastWeight_le
  have hcard : Fintype.card ↥(branchSubtreeVerts T b) = sumLeafVal T b + 1 := by
    have h := IsTree.card_branchSubtreeFinset_eq_sumLeafVal_add_one hT hb
    have hfin : (branchSubtreeFinset T b).card = Fintype.card ↥(branchSubtreeVerts T b) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [mem_branchSubtreeFinset])
    omega
  have hsum_eq : broadcastWeight fb = ∑ v ∈ branchSubtreeFinset T b, f v := by
    rw [broadcastWeight_def]
    let e : ↥(branchSubtreeVerts T b) ≃ ↥(branchSubtreeFinset T b) :=
      Equiv.subtypeEquivRight fun x ↦ by rw [mem_branchSubtreeFinset]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans
      (Finset.sum_coe_sort (branchSubtreeFinset T b) f)
  omega

end BranchSubtreeWeight

end Papers.arxiv_2105_02312
