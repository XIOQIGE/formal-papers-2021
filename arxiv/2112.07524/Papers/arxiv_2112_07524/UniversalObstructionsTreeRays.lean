module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsClaim4Base

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Nat.Find

/-!
# Section 5: Pruned Spanning Trees, Tree Rays, and Subdivision Path Models

Helper theorems for Branch 2 of Claim 4 (`arXiv:2112.07524`, Section 5):

1. `exists_pruned_tree_spanning`: in a connected graph containing a nonempty terminal set `N`,
   there exists a spanning tree `T` on an induced subset `U ⊇ N` whose leaves all lie in `N`.
2. `tree_kdist_card_le` & `exists_leaf_ray_of_adj`: in a bounded-degree tree `T` with `Δ(T) ≤ d`,
   the weighted `K`-distance ball around a root has size at most `(d + 1)^L`, and every edge off a
   path extends to a disjoint leaf ray.
3. `weakTopMinor_subdivideEdges_of_paths`: uniform criterion embedding `subdivideEdges G S` as a
   weak topological minor of `H` via internally disjoint simple paths.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Pruned Minimal Spanning Tree on a Terminal Subset -/

section TreeHelpers

lemma walk_cons_decomp' {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : 1 ≤ p.length) :
    ∃ (w : V) (hadj : G.Adj u w) (rest : G.Walk w v), p = Walk.cons hadj rest := by
  cases p with
  | nil => simp at h
  | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩

private lemma walk_length_pos_of_ne' {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => exact Nat.succ_pos _

/-- Any strictly internal vertex of a simple path has at least two distinct neighbors. -/
private lemma two_le_ncard_neighborSet_of_internal_isPath {V : Type*} [Finite V]
    {G : SimpleGraph V} {a b u : V} (p : G.Walk a b) (hp : p.IsPath)
    (hu : u ∈ p.support) (hua : u ≠ a) (hub : u ≠ b) :
    2 ≤ (G.neighborSet u).ncard := by
  classical
  let p1 := p.takeUntil u hu
  let p2 := p.dropUntil u hu
  have hp1_len : 1 ≤ p1.length := walk_length_pos_of_ne' p1 hua.symm
  have hp2_len : 1 ≤ p2.length := walk_length_pos_of_ne' p2 hub
  obtain ⟨x, hux, r1, hr1⟩ :=
    walk_cons_decomp' p1.reverse (by rw [Walk.length_reverse]; exact hp1_len)
  obtain ⟨y, huy, r2, hr2⟩ := walk_cons_decomp' p2 hp2_len
  have hx_mem : x ∈ p1.support := by
    have : x ∈ p1.reverse.support := by rw [hr1]; exact List.mem_cons_of_mem _ r1.start_mem_support
    rwa [Walk.support_reverse, List.mem_reverse] at this
  have hy_mem : y ∈ p2.support.tail := by
    rw [hr2, Walk.support_cons, List.tail_cons]; exact r2.start_mem_support
  have hxy : x ≠ y := by
    intro heq; subst heq
    have hnod := hp.support_nodup
    rw [← Walk.take_spec p hu, Walk.support_append] at hnod
    exact (List.nodup_append.mp hnod).2.2 x hx_mem x hy_mem rfl
  have hsub : ({x, y} : Set V) ⊆ G.neighborSet u := by
    rintro z (rfl | rfl)
    · exact (SimpleGraph.mem_neighborSet _ _ _).mpr hux
    · exact (SimpleGraph.mem_neighborSet _ _ _).mpr huy
  calc 2 = ({x, y} : Set V).ncard := (Set.ncard_pair hxy).symm
    _ ≤ (G.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Given a connected finite simple graph `G` and a nonempty terminal set `N`, there exists a
subset `U ⊇ N` and a spanning tree `T ≤ G.induce U` whose leaves all lie in `N`. -/
theorem exists_pruned_tree_spanning {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (N : Finset V) (hN : N.Nonempty) :
    ∃ (U : Finset V) (T : SimpleGraph U),
      N ⊆ U ∧ T ≤ G.induce (U : Set V) ∧ T.IsTree ∧
      ∀ u : U, (T.neighborSet u).ncard ≤ 1 → u.1 ∈ N := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let C_U : Finset (Finset V) :=
    Finset.univ.filter fun U : Finset V ↦ N ⊆ U ∧ (G.induce (U : Set V)).Connected
  have hCU_ne : C_U.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ N, ?_⟩⟩
    obtain ⟨v0⟩ := hconn.nonempty
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v0, Finset.mem_univ v0⟩⟩⟩
    obtain ⟨p⟩ := hconn a.1 b.1
    let emb : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩, map_rel' := fun h ↦ h }
    exact ⟨p.map emb⟩
  obtain ⟨U, hU_mem, hU_min⟩ := C_U.exists_min_image Finset.card hCU_ne
  obtain ⟨hNU, hGU_conn⟩ := (Finset.mem_filter.mp hU_mem).2
  let G_U : SimpleGraph U := G.induce (U : Set V)
  let C_E : Finset (Finset (Sym2 U)) :=
    Finset.univ.filter fun E : Finset (Sym2 U) ↦
      SimpleGraph.fromEdgeSet (E : Set (Sym2 U)) ≤ G_U ∧
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 U))).Connected
  have hCE_ne : C_E.Nonempty := by
    refine ⟨G_U.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    · rw [coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]; exact hGU_conn
  obtain ⟨E, hE_mem, hE_min⟩ := C_E.exists_min_image Finset.card hCE_ne
  obtain ⟨hT_le, hT_conn⟩ := (Finset.mem_filter.mp hE_mem).2
  let T : SimpleGraph U := SimpleGraph.fromEdgeSet (E : Set (Sym2 U))
  have hT_acyc : T.IsAcyclic := by
    intro u c hc
    obtain ⟨v, huv, rest, hceq⟩ := walk_cons_decomp' c (by have h3 := hc.three_le_length; omega)
    have hrest_no : s(u, v) ∉ rest.edges := by
      have hnod := hc.edges_nodup
      rw [hceq, Walk.edges_cons, List.nodup_cons] at hnod
      exact hnod.1
    have huv_mem : s(u, v) ∈ E := Finset.mem_coe.mp huv.1
    let E' : Finset (Sym2 U) := E.erase s(u, v)
    let T' : SimpleGraph U := SimpleGraph.fromEdgeSet (E' : Set (Sym2 U))
    have hT'_le : T' ≤ T := fun a b hab ↦
      ⟨Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hab.1)), hab.2⟩
    have hlift_no : ∀ {a b : U} (p : T.Walk a b), s(u, v) ∉ p.edges → T'.Reachable a b := by
      intro a b p hno
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy q ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at hno
        have hxy' : T'.Adj x y :=
          ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hno.1, Finset.mem_coe.mp hxy.1⟩),
           hxy.ne⟩
        exact hxy'.reachable.trans (ih hno.2)
    have huv_reach : T'.Reachable u v := (hlift_no rest hrest_no).symm
    have hT'_conn : T'.Connected := by
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, hT_conn.nonempty⟩
      obtain ⟨p⟩ := hT_conn a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy q ih =>
        by_cases hse : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv_reach.trans ih
          · exact huv_reach.symm.trans ih
        · have hxy' : T'.Adj x y :=
            ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hse, Finset.mem_coe.mp hxy.1⟩), hxy.ne⟩
          exact hxy'.reachable.trans ih
    have hE'_mem : E' ∈ C_E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_le.trans hT_le, hT'_conn⟩
    have hcard_le := hE_min E' hE'_mem
    have hcard_lt : E'.card < E.card := Finset.card_erase_lt_of_mem huv_mem
    omega
  have hleaf_mem : ∀ u : U, (T.neighborSet u).ncard ≤ 1 → u.1 ∈ N := by
    intro u hdeg
    by_contra huN
    let U' : Finset V := U.erase u.1
    have hNU' : N ⊆ U' := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ huN (h ▸ hx), hNU hx⟩
    have hU'_conn : (G.induce (U' : Set V)).Connected := by
      obtain ⟨n0, hn0⟩ := hN
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨n0, hNU' hn0⟩⟩⟩
      let aU : U := ⟨a.1, Finset.mem_of_mem_erase a.2⟩
      let bU : U := ⟨b.1, Finset.mem_of_mem_erase b.2⟩
      obtain ⟨p, hp⟩ := (hT_conn aU bU).exists_isPath
      have hu_not : u ∉ p.support := by
        intro hu_mem
        have hua : u ≠ aU := fun h ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
        have hub : u ≠ bU := fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
        have h2 : 2 ≤ (T.neighborSet u).ncard :=
          two_le_ncard_neighborSet_of_internal_isPath p hp hu_mem hua hub
        omega
      have hlift : ∀ {x y : U} (q : T.Walk x y), u ∉ q.support →
          ∀ (hx : x.1 ∈ U') (hy : y.1 ∈ U'),
            (G.induce (U' : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ hx hy; exact Reachable.refl _
        | @cons x y z hxy rest ih =>
          intro hno hx hz
          have hyU' : y.1 ∈ U' := Finset.mem_erase.mpr
            ⟨fun h ↦ hno (List.mem_cons_of_mem x (Subtype.ext h ▸ rest.start_mem_support)), y.2⟩
          have hadj : (G.induce (U' : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hyU'⟩ := hT_le hxy
          exact hadj.reachable.trans (ih (fun h ↦ hno (List.mem_cons_of_mem x h)) hyU' hz)
      exact hlift p hu_not a.2 b.2
    have hU'_mem : U' ∈ C_U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNU', hU'_conn⟩
    have hcard_le := hU_min U' hU'_mem
    have hcard_lt : U'.card < U.card := Finset.card_erase_lt_of_mem u.2
    omega
  exact ⟨U, T, hNU, hT_le, ⟨hT_conn, hT_acyc⟩, hleaf_mem⟩

end TreeHelpers

/-! ### 2. Acyclic Path Neighbors, Leaf Rays, and Weighted-Distance Bound -/

section TreeRaysAndKDist

/-- In an acyclic graph, any neighbor `z` of `b` lying on a simple path `p : Walk a b` must be
the penultimate vertex `p.reverse.getVert 1`. -/
private lemma isAcyclic_neighbor_on_path_end {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {a b z : V} (p : G.Walk a b) (hp : p.IsPath)
    (hz : z ∈ p.support) (hbn : G.Adj b z) :
    z = p.reverse.getVert 1 := by
  classical
  have hz_rev : z ∈ p.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  let q1 : G.Path b z := ⟨p.reverse.takeUntil z hz_rev, hp.reverse.takeUntil hz_rev⟩
  let q2 : G.Path b z :=
    ⟨Walk.cons hbn Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hbn.ne])⟩
  have heq : q1.1 = q2.1 :=
    congrArg Subtype.val ((hacyc.subsingleton_path b z).elim q1 q2)
  have hspec := Walk.take_spec p.reverse hz_rev
  have h1 : p.reverse = Walk.cons hbn (p.reverse.dropUntil z hz_rev) :=
    hspec.symm.trans (congrArg (·.append (p.reverse.dropUntil z hz_rev)) heq)
  rw [h1, Walk.getVert_cons_succ, Walk.getVert_zero]

/-- In an acyclic graph, any vertex `u` on a simple path `p` has at most `2` neighbors on `p`. -/
lemma isAcyclic_ncard_neighbors_on_path_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {a b u : V} (p : G.Walk a b) (hp : p.IsPath) (hu : u ∈ p.support) :
    (G.neighborSet u ∩ {v | v ∈ p.support}).ncard ≤ 2 := by
  classical
  let p1 := p.takeUntil u hu
  let p2 := p.dropUntil u hu
  have hsub : G.neighborSet u ∩ {v | v ∈ p.support} ⊆ {p1.reverse.getVert 1, p2.getVert 1} := by
    rintro z ⟨huz, hzp⟩
    rw [SimpleGraph.mem_neighborSet] at huz
    rw [← Walk.take_spec p hu] at hzp
    rcases (Walk.mem_support_append_iff _ _).mp hzp with h1 | h2
    · exact Or.inl (isAcyclic_neighbor_on_path_end hacyc p1 (hp.takeUntil hu) h1 huz)
    · have hz2 : z ∈ p2.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
      have heq := isAcyclic_neighbor_on_path_end hacyc p2.reverse (hp.dropUntil hu).reverse hz2 huz
      rw [Walk.reverse_reverse] at heq
      exact Or.inr heq
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))

/-- In a finite acyclic graph, any edge `(u, w)` extends to a simple path `Walk.cons huw r`
ending at a leaf `ℓ` (`(T.neighborSet ℓ).ncard ≤ 1`). -/
theorem exists_leaf_ray_of_adj {U : Type*} [Finite U]
    {T : SimpleGraph U} (hacyc : T.IsAcyclic) {u w : U} (huw : T.Adj u w) :
    ∃ (ℓ : U) (r : T.Walk w ℓ), (Walk.cons huw r).IsPath ∧ (T.neighborSet ℓ).ncard ≤ 1 := by
  have : Fintype U := Fintype.ofFinite U
  classical
  let Plen (n : ℕ) : Prop :=
    ∃ (v : U) (r : T.Walk w v), (Walk.cons huw r).IsPath ∧ r.length = n
  have hP0 : Plen 0 := ⟨w, Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huw.ne]), rfl⟩
  have hbound : ∀ n, Plen n → n ≤ Fintype.card U := by
    rintro n ⟨v, r, hp, rfl⟩
    have hlen : (Walk.cons huw r).support.length ≤ Fintype.card U := hp.support_nodup.length_le_card
    rw [Walk.length_support, Walk.length_cons] at hlen
    omega
  let m := Nat.findGreatest Plen (Fintype.card U)
  have hPm : Plen m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨ℓ, r, hpath, hlen⟩ := hPm
  refine ⟨ℓ, r, hpath, ?_⟩
  have hsub : T.neighborSet ℓ ⊆ {(Walk.cons huw r).reverse.getVert 1} := by
    intro z hz
    rw [SimpleGraph.mem_neighborSet] at hz
    by_cases hmem : z ∈ (Walk.cons huw r).support
    · exact Set.mem_singleton_iff.mpr (isAcyclic_neighbor_on_path_end hacyc _ hpath hmem hz)
    · exfalso
      let r' : T.Walk w z := r.append (Walk.cons hz Walk.nil)
      have hpath' : (Walk.cons huw r').IsPath := by
        have heq : Walk.cons huw r' = (Walk.cons huw r).append (Walk.cons hz Walk.nil) := rfl
        have htail : (Walk.cons hz Walk.nil).support.tail = [z] := rfl
        rw [heq, Walk.isPath_def, Walk.support_append, htail]
        exact List.nodup_append.mpr ⟨hpath.support_nodup, List.nodup_singleton z,
          fun x hx y hy ↦ by rw [List.mem_singleton.mp hy]; exact fun h ↦ hmem (h ▸ hx)⟩
      have hr'_len : r'.length = m + 1 := by
        dsimp only [r']; rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hlen]
      have hPm1 : Plen (m + 1) := ⟨z, r', hpath', hr'_len⟩
      have hle_m := Nat.le_findGreatest (hbound (m + 1) hPm1) hPm1
      omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])

/-- Weighted-distance bound in a finite tree `T`: if `Δ(T) ≤ Δ`, `K ⊆ U` contains every vertex of
degree `≥ 3`, and `r ∈ K`, then for all `d`, the set of `u ∈ K` whose unique path from `r` meets
at most `d` vertices of `K` has cardinality at most `(Δ + 1) ^ d`. -/
theorem tree_kdist_card_le {U : Type*} [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree) (Δ : ℕ)
    (hΔ : ∀ u : U, (T.neighborSet u).ncard ≤ Δ)
    (K : Set U) [DecidablePred (· ∈ K)]
    (hK3 : ∀ u : U, 3 ≤ (T.neighborSet u).ncard → u ∈ K)
    (r : U) (hrK : r ∈ K) :
    ∀ d : ℕ, {u : U | u ∈ K ∧
      ((hT.existsUnique_path r u).choose).support.countP (fun v ↦ decide (v ∈ K)) ≤ d}.ncard ≤
      (Δ + 1) ^ d := by
  have : Fintype U := Fintype.ofFinite U
  classical
  let pathTo (u : U) : T.Walk r u := (hT.existsUnique_path r u).choose
  have hpathTo : ∀ u : U, (pathTo u).IsPath := fun u ↦ (hT.existsUnique_path r u).choose_spec.1
  let kdist (u : U) : ℕ := (pathTo u).support.countP (fun v ↦ decide (v ∈ K))
  have hkdist_pos : ∀ u ∈ K, 1 ≤ kdist u := fun u huK ↦ by
    dsimp only [kdist]
    have h1 : 0 < (pathTo u).support.countP (fun v ↦ decide (v ∈ K)) :=
      List.countP_pos_iff.mpr ⟨u, (pathTo u).end_mem_support, decide_eq_true huK⟩
    omega
  have hkdist_take : ∀ {u w : U} (hw : w ∈ (pathTo u).support),
      ((pathTo u).takeUntil w hw) = pathTo w := fun {u w} hw ↦
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r w).elim
      ⟨(pathTo u).takeUntil w hw, (hpathTo u).takeUntil hw⟩ ⟨pathTo w, hpathTo w⟩)
  intro d
  induction d with
  | zero =>
    have hempty : {u : U | u ∈ K ∧ kdist u ≤ 0} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨huK, hle⟩; have := hkdist_pos u huK; omega
    change {u : U | u ∈ K ∧ kdist u ≤ 0}.ncard ≤ _
    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  | succ d ih =>
    change {u : U | u ∈ K ∧ kdist u ≤ d + 1}.ncard ≤ (Δ + 1) ^ (d + 1)
    change {u : U | u ∈ K ∧ kdist u ≤ d}.ncard ≤ (Δ + 1) ^ d at ih
    let Bd : Set U := {u : U | u ∈ K ∧ kdist u ≤ d}
    let Ld : Set U := {u : U | u ∈ K ∧ kdist u = d + 1}
    have hsplit : {u : U | u ∈ K ∧ kdist u ≤ d + 1} ⊆ Bd ∪ Ld := by
      rintro u ⟨huK, hle⟩
      by_cases hlt : kdist u ≤ d
      · exact Or.inl ⟨huK, hlt⟩
      · exact Or.inr ⟨huK, by omega⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hLd_sub : Ld ⊆ {r} := by
        rintro u ⟨huK, h1⟩
        by_contra hur
        have hsub2 : ({r, u} : Finset U) ⊆ (pathTo u).support.toFinset.filter (· ∈ K) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
          · rcases hx with hx | hx
            · rw [hx]; exact (pathTo u).start_mem_support
            · rw [hx]; exact (pathTo u).end_mem_support
          · rcases hx with rfl | rfl <;> assumption
        have hcnt : (pathTo u).support.countP (fun v ↦ decide (v ∈ K)) =
            ((pathTo u).support.toFinset.filter (· ∈ K)).card := by
          rw [List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup ((hpathTo u).support_nodup.filter _)]
          congr 1; ext x; simp
        have hle2 : 2 ≤ kdist u := by
          dsimp only [kdist]; rw [hcnt]
          exact (Finset.card_pair (Ne.symm hur)) ▸ Finset.card_le_card hsub2
        omega
      have hBd0 : Bd.ncard = 0 := by
        have hempty : Bd = ∅ := by
          ext u; simp only [Bd, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨huK, hle⟩; have := hkdist_pos u huK; omega
        rw [hempty, Set.ncard_empty]
      have hLd1 : Ld.ncard ≤ 1 :=
        (Set.ncard_le_ncard hLd_sub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
      calc {u : U | u ∈ K ∧ kdist u ≤ 1}.ncard
          ≤ (Bd ∪ Ld).ncard := Set.ncard_le_ncard hsplit (Set.toFinite _)
        _ ≤ Bd.ncard + Ld.ncard := Set.ncard_union_le Bd Ld
        _ ≤ (Δ + 1) ^ 1 := by rw [pow_one]; omega
    · have hparent : ∀ u ∈ Ld, ∃ (w z : U), w ∈ Bd ∧ T.Adj w z ∧
          ∃ (hw : w ∈ (pathTo u).support),
            ((pathTo u).dropUntil w hw).getVert 1 = z ∧
            ∀ v ∈ ((pathTo u).dropUntil w hw).support, v ∈ K → v = w ∨ v = u := by
        rintro u ⟨huK, hkd⟩
        have hur : u ≠ r := by
          intro h
          have hp_nil : pathTo r = Walk.nil :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r r).elim
              ⟨pathTo r, hpathTo r⟩ ⟨Walk.nil, Walk.IsPath.nil⟩)
          have h1 : kdist r = 1 := by dsimp only [kdist]; rw [hp_nil]; simp [hrK]
          rw [h] at hkd
          omega
        have hlen_pos : 1 ≤ (pathTo u).reverse.length := by
          rw [Walk.length_reverse]
          exact walk_length_pos_of_ne' (pathTo u) hur.symm
        obtain ⟨u', huu', rest, hrev⟩ := walk_cons_decomp' (pathTo u).reverse hlen_pos
        have hr_rest : r ∈ rest.support := by
          have hr_rev : r ∈ (pathTo u).reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact (pathTo u).start_mem_support
          rw [hrev, Walk.support_cons, List.mem_cons] at hr_rev
          exact hr_rev.resolve_left (Ne.symm hur)
        obtain ⟨w, hw_rest, hwK, hfirst⟩ := exists_first_mem_walk K rest hrK
        have hw_rev : w ∈ (pathTo u).reverse.support := by
          rw [hrev]; exact List.mem_cons_of_mem u hw_rest
        have hw_mem : w ∈ (pathTo u).support := by
          rwa [Walk.support_reverse, List.mem_reverse] at hw_rev
        have hwu : w ≠ u := by
          intro h
          have hnod := (hpathTo u).reverse.support_nodup
          rw [hrev, Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1 (h ▸ hw_rest)
        let p_wu := (pathTo u).dropUntil w hw_mem
        have hp_wu_len : 1 ≤ p_wu.length := walk_length_pos_of_ne' p_wu hwu
        obtain ⟨z, hwz, tail, hp_wu_eq⟩ := walk_cons_decomp' p_wu hp_wu_len
        have hp_wu_rev : p_wu.reverse = Walk.cons huu' (rest.takeUntil w hw_rest) := by
          have hpath1 : p_wu.reverse.IsPath := ((hpathTo u).dropUntil hw_mem).reverse
          have hpath2 : (Walk.cons huu' (rest.takeUntil w hw_rest)).IsPath := by
            have h1 : (Walk.cons huu' rest).IsPath := hrev ▸ (hpathTo u).reverse
            have h2 := h1.takeUntil (List.mem_cons_of_mem u hw_rest)
            have htake : (Walk.cons huu' rest).takeUntil w (List.mem_cons_of_mem u hw_rest) =
                Walk.cons huu' (rest.takeUntil w hw_rest) := by
              simp only [Walk.takeUntil, hwu.symm, ↓reduceDIte]
            rwa [htake] at h2
          exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u w).elim
            ⟨_, hpath1⟩ ⟨_, hpath2⟩)
        have hno_int : ∀ v ∈ p_wu.support, v ∈ K → v = w ∨ v = u := by
          intro v hv hvK
          have hv' : v ∈ p_wu.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
          rw [hp_wu_rev, Walk.support_cons, List.mem_cons] at hv'
          rcases hv' with rfl | hrest
          · exact Or.inr rfl
          · exact Or.inl (hfirst v hrest hvK)
        have hw_Bd : w ∈ Bd := by
          refine ⟨hwK, ?_⟩
          have hspec := Walk.take_spec (pathTo u) hw_mem
          have hsupp : (pathTo u).support = (pathTo w).support ++ p_wu.support.tail := by
            rw [← hspec, Walk.support_append, hkdist_take hw_mem]
          have hcnt : kdist u = kdist w + p_wu.support.tail.countP (fun v ↦ decide (v ∈ K)) := by
            dsimp only [kdist]; rw [hsupp, List.countP_append]
          have hu_tail : u ∈ p_wu.support.tail := by
            rw [hp_wu_eq, Walk.support_cons, List.tail_cons]; exact tail.end_mem_support
          have htail_pos : 1 ≤ p_wu.support.tail.countP (fun v ↦ decide (v ∈ K)) :=
            Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨u, hu_tail, decide_eq_true huK⟩)
          omega
        refine ⟨w, z, hw_Bd, hwz, hw_mem, ?_, hno_int⟩
        change p_wu.getVert 1 = z; rw [hp_wu_eq, Walk.getVert_cons_succ, Walk.getVert_zero]
      let f : Ld → {p : U × U // p.1 ∈ Bd ∧ T.Adj p.1 p.2} := fun u ↦
        ⟨((hparent u.1 u.2).choose, (hparent u.1 u.2).choose_spec.choose),
          (hparent u.1 u.2).choose_spec.choose_spec.1,
          (hparent u.1 u.2).choose_spec.choose_spec.2.1⟩
      have hf_inj : Function.Injective f := by
        intro u1 u2 heq
        let w := (hparent u1.1 u1.2).choose
        let z := (hparent u1.1 u1.2).choose_spec.choose
        have hw_eq : (hparent u2.1 u2.2).choose = w :=
          (congrArg (fun p ↦ p.1.1) heq).symm
        have hz_eq : (hparent u2.1 u2.2).choose_spec.choose = z :=
          (congrArg (fun p ↦ p.1.2) heq).symm
        obtain ⟨hwBd, hwz, hw1, hget1, hno1⟩ := (hparent u1.1 u1.2).choose_spec.choose_spec
        obtain ⟨_, _, hw2', hget2', hno2'⟩ := (hparent u2.1 u2.2).choose_spec.choose_spec
        have hw2 : w ∈ (pathTo u2.1).support := hw_eq ▸ hw2'
        have hdrop2 : ∀ (w' : U) (h : w' = w) (hw' : w' ∈ (pathTo u2.1).support),
            (pathTo u2.1).dropUntil w (h ▸ hw') = ((pathTo u2.1).dropUntil w' hw').copy h rfl := by
          rintro w' rfl hw'; rfl
        have hget2 : ((pathTo u2.1).dropUntil w hw2).getVert 1 = z := by
          rw [hdrop2 _ hw_eq hw2', Walk.getVert_copy, hget2', hz_eq]
        have hno2 : ∀ v ∈ ((pathTo u2.1).dropUntil w hw2).support, v ∈ K → v = w ∨ v = u2.1 := by
          intro v hv hvK
          rw [hdrop2 _ hw_eq hw2', Walk.support_copy] at hv
          rcases hno2' v hv hvK with h | h
          · exact Or.inl (h.trans hw_eq)
          · exact Or.inr h
        let p1 := (pathTo u1.1).dropUntil w hw1
        let p2 := (pathTo u2.1).dropUntil w hw2
        have hp1 : p1.IsPath := (hpathTo u1.1).dropUntil hw1
        have hp2 : p2.IsPath := (hpathTo u2.1).dropUntil hw2
        have hw_ne_u1 : w ≠ u1.1 := by
          intro h; have h1 := hwBd.2; have h2 := u1.2.2; change kdist w ≤ d at h1; rw [h] at h1
          omega
        have hw_ne_u2 : w ≠ u2.1 := by
          intro h; have h1 := hwBd.2; have h2 := u2.2.2; change kdist w ≤ d at h1; rw [h] at h1
          omega
        have hp1_len : 1 ≤ p1.length := walk_length_pos_of_ne' p1 hw_ne_u1
        have hp2_len : 1 ≤ p2.length := walk_length_pos_of_ne' p2 hw_ne_u2
        obtain ⟨z1, _, t1, ht1⟩ := walk_cons_decomp' p1 hp1_len
        obtain ⟨z2, _, t2, ht2⟩ := walk_cons_decomp' p2 hp2_len
        have hget1' : p1.getVert 1 = z := hget1
        have hget2' : p2.getVert 1 = z := hget2
        have hz1 : z1 = z := by
          rw [← hget1', ht1, Walk.getVert_cons_succ, Walk.getVert_zero]
        have hz2 : z2 = z := by
          rw [← hget2', ht2, Walk.getVert_cons_succ, Walk.getVert_zero]
        have hw_p2 : w ∈ p2.support := p2.start_mem_support
        obtain ⟨a, ha_rev, ha_p2, ha_first⟩ := exists_first_mem_walk {v | v ∈ p2.support}
          p1.reverse hw_p2
        have ha_p1 : a ∈ p1.support := by rwa [Walk.support_reverse, List.mem_reverse] at ha_rev
        have hz_p1 : z ∈ p1.support := by
          rw [ht1]; exact List.mem_cons_of_mem w (hz1 ▸ t1.start_mem_support)
        have hz_p2 : z ∈ p2.support := by
          rw [ht2]; exact List.mem_cons_of_mem w (hz2 ▸ t2.start_mem_support)
        have haw : a ≠ w := by
          intro h; subst h
          have htake_eq : p1.reverse.takeUntil w ha_rev = p1.reverse :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u1.1 w).elim
              ⟨_, hp1.reverse.takeUntil ha_rev⟩ ⟨_, hp1.reverse⟩)
          have hz_take : z ∈ (p1.reverse.takeUntil w ha_rev).support := by
            rw [htake_eq, Walk.support_reverse, List.mem_reverse]; exact hz_p1
          exact hwz.ne (ha_first z hz_take hz_p2).symm
        by_contra hne
        have hne_val : u1.1 ≠ u2.1 := fun h ↦ hne (Subtype.ext h)
        by_cases ha1 : a = u1.1
        · rw [ha1] at ha_p2 haw
          rcases hno2 u1.1 ha_p2 u1.2.1 with h1 | h12
          · exact haw h1
          · exact hne_val h12
        by_cases ha2 : a = u2.1
        · rw [ha2] at ha_p1 haw
          rcases hno1 u2.1 ha_p1 u2.2.1 with h2 | h21
          · exact haw h2
          · exact hne_val h21.symm
        have htake_eq : p1.takeUntil a ha_p1 = p2.takeUntil a ha_p2 :=
          congrArg Subtype.val ((hT.isAcyclic.subsingleton_path w a).elim
            ⟨_, hp1.takeUntil ha_p1⟩ ⟨_, hp2.takeUntil ha_p2⟩)
        have hta_len : 1 ≤ (p1.takeUntil a ha_p1).length :=
          walk_length_pos_of_ne' (p1.takeUntil a ha_p1) haw.symm
        have hd1_len : 1 ≤ (p1.dropUntil a ha_p1).length :=
          walk_length_pos_of_ne' (p1.dropUntil a ha_p1) ha1
        have hd2_len : 1 ≤ (p2.dropUntil a ha_p2).length :=
          walk_length_pos_of_ne' (p2.dropUntil a ha_p2) ha2
        obtain ⟨n0, han0, rn0, hrn0⟩ := walk_cons_decomp' (p1.takeUntil a ha_p1).reverse
          (by rw [Walk.length_reverse]; exact hta_len)
        obtain ⟨n1, han1, rn1, hrn1⟩ := walk_cons_decomp' (p1.dropUntil a ha_p1) hd1_len
        obtain ⟨n2, han2, rn2, hrn2⟩ := walk_cons_decomp' (p2.dropUntil a ha_p2) hd2_len
        have hn0_in_t : n0 ∈ (p1.takeUntil a ha_p1).support := by
          have : n0 ∈ (p1.takeUntil a ha_p1).reverse.support := by
            rw [hrn0]; exact List.mem_cons_of_mem a rn0.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hn1_in_d1 : n1 ∈ (p1.dropUntil a ha_p1).support.tail := by
          rw [hrn1, Walk.support_cons, List.tail_cons]; exact rn1.start_mem_support
        have hn2_in_d2 : n2 ∈ (p2.dropUntil a ha_p2).support.tail := by
          rw [hrn2, Walk.support_cons, List.tail_cons]; exact rn2.start_mem_support
        have h01 : n0 ≠ n1 := by
          intro h; subst h
          have hnod := hp1.support_nodup
          rw [← Walk.take_spec p1 ha_p1, Walk.support_append] at hnod
          exact (List.nodup_append.mp hnod).2.2 n0 hn0_in_t n0 hn1_in_d1 rfl
        have h02 : n0 ≠ n2 := by
          intro h; subst h
          have hnod := hp2.support_nodup
          rw [← Walk.take_spec p2 ha_p2, Walk.support_append, ← htake_eq] at hnod
          exact (List.nodup_append.mp hnod).2.2 n0 hn0_in_t n0 hn2_in_d2 rfl
        have hn1_not_p2 : n1 ∉ p2.support := by
          intro hn1_p2
          have hrev_eq : (p1.dropUntil a ha_p1).reverse = p1.reverse.takeUntil a ha_rev :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u1.1 a).elim
              ⟨_, (hp1.dropUntil ha_p1).reverse⟩ ⟨_, hp1.reverse.takeUntil ha_rev⟩)
          have hn1_take : n1 ∈ (p1.reverse.takeUntil a ha_rev).support := by
            rw [← hrev_eq, Walk.support_reverse, List.mem_reverse, hrn1]
            exact List.mem_cons_of_mem a rn1.start_mem_support
          exact han1.ne (ha_first n1 hn1_take hn1_p2).symm
        have h12 : n1 ≠ n2 := fun h ↦ hn1_not_p2 (h ▸
          Walk.support_dropUntil_subset_support p2 ha_p2 (List.mem_of_mem_tail hn2_in_d2))
        have hdeg3 : 3 ≤ (T.neighborSet a).ncard := by
          have hsub3 : ({n0, n1, n2} : Set U) ⊆ T.neighborSet a := by
            rintro x (rfl | rfl | rfl) <;>
              exact (SimpleGraph.mem_neighborSet _ _ _).mpr (by assumption)
          have hcard3 : ({n0, n1, n2} : Set U).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
          calc 3 = ({n0, n1, n2} : Set U).ncard := hcard3.symm
            _ ≤ _ := Set.ncard_le_ncard hsub3 (Set.toFinite _)
        rcases hno1 a ha_p1 (hK3 a hdeg3) with rfl | rfl
        · exact haw rfl
        · exact ha1 rfl
      have hLd_le : Ld.ncard ≤ Bd.ncard * Δ := by
        let S_pairs : Finset (U × U) :=
          Bd.toFinset.biUnion fun w ↦ (T.neighborFinset w).map
            ⟨fun z ↦ (w, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        have hcard_S : S_pairs.card ≤ Bd.ncard * Δ := by
          calc S_pairs.card
              ≤ ∑ w ∈ Bd.toFinset, ((T.neighborFinset w).map _).card := Finset.card_biUnion_le
            _ = ∑ w ∈ Bd.toFinset, (T.neighborFinset w).card :=
                Finset.sum_congr rfl fun w _ ↦ Finset.card_map _
            _ ≤ ∑ _w ∈ Bd.toFinset, Δ := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                rw [← Set.ncard_coe_finset, coe_neighborFinset]; exact hΔ w
            _ = Bd.toFinset.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ = Bd.ncard * Δ := by rw [Set.ncard_eq_toFinset_card' Bd]
        have hinj_set : Set.InjOn
            (fun u : U ↦ if h : u ∈ Ld then (f ⟨u, h⟩).1 else (r, r)) Ld := by
          intro a ha b hb heq
          simp only [ha, hb, ↓reduceDIte] at heq
          exact congrArg Subtype.val (hf_inj (Subtype.ext heq))
        have hmaps : Set.MapsTo (fun u : U ↦ if h : u ∈ Ld then (f ⟨u, h⟩).1 else (r, r))
            Ld (S_pairs : Set (U × U)) := by
          intro u hu
          simp only [hu, ↓reduceDIte, Finset.mem_coe, S_pairs, Finset.mem_biUnion,
            Set.mem_toFinset, Finset.mem_map]
          exact ⟨(f ⟨u, hu⟩).1.1, (f ⟨u, hu⟩).2.1, (f ⟨u, hu⟩).1.2,
            (mem_neighborFinset T _ _).mpr (f ⟨u, hu⟩).2.2, rfl⟩
        calc Ld.ncard
            ≤ (S_pairs : Set (U × U)).ncard :=
              Set.ncard_le_ncard_of_injOn _ hmaps hinj_set (Set.toFinite _)
          _ = S_pairs.card := Set.ncard_coe_finset S_pairs
          _ ≤ Bd.ncard * Δ := hcard_S
      calc {u : U | u ∈ K ∧ kdist u ≤ d + 1}.ncard
          ≤ (Bd ∪ Ld).ncard := Set.ncard_le_ncard hsplit (Set.toFinite _)
        _ ≤ Bd.ncard + Ld.ncard := Set.ncard_union_le Bd Ld
        _ ≤ Bd.ncard + Bd.ncard * Δ := Nat.add_le_add_left hLd_le _
        _ = Bd.ncard * (Δ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ (Δ + 1) ^ d * (Δ + 1) := Nat.mul_le_mul_right _ ih
        _ = (Δ + 1) ^ (d + 1) := (pow_succ (Δ + 1) d).symm

end TreeRaysAndKDist

/-! ### 3. General `subdivideEdges` Path-Model Bridge -/

section SubdividePathModel

/-- Uniform bridge: if `D = subdivideEdges G S` is simple, `φ₀ : Fin G.n ↪ Fin H.n`, and every edge
`e : Fin G.m` is realized by an internally disjoint simple path `q e` in `H` such that every
`e ∈ S` has `2 ≤ (q e).length` and every `e ∉ S` with `2 ≤ (q e).length` has an endpoint of
edge-degree `2` in `G`, then `WeakTopMinor (subdivideEdges G S) H`. -/
theorem weakTopMinor_subdivideEdges_of_paths {G H : FinMultigraph}
    (S : Finset (Fin G.m)) (hDSimple : IsSimpleMultigraph (subdivideEdges G S))
    (φ₀ : Fin G.n → Fin H.n) (hφ₀ : Function.Injective φ₀)
    (q : ∀ e : Fin G.m, H.graph.toSimpleGraph.Walk (φ₀ (edgeEndA G e)) (φ₀ (edgeEndB G e)))
    (hq_path : ∀ e, (q e).IsPath)
    (hq_sub : ∀ e ∈ S, 2 ≤ (q e).length)
    (hq_unsub : ∀ e ∉ S, 2 ≤ (q e).length → ∃ u ∈ G.graph.ends e, edeg G.graph u = 2)
    (hq_avoid : ∀ e z, z ∈ (q e).support → z ≠ φ₀ (edgeEndA G e) → z ≠ φ₀ (edgeEndB G e) →
      z ∉ Set.range φ₀)
    (hq_disj : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ z, z ∈ (q e₁).support → z ∈ (q e₂).support →
      z ∈ Set.range φ₀) :
    WeakTopMinor (subdivideEdges G S) H := by
  classical
  let D := subdivideEdges G S
  have hDn : D.n = G.n + S.card := rfl
  have hDm : D.m = G.m + S.card := rfl
  -- Decompose each `q e` (`e ∈ S`) into first step `φ₀ a ~ w e` and tail `r e`.
  have hdecomp : ∀ e : {e : Fin G.m // e ∈ S},
      ∃ (w : Fin H.n) (hadj : H.graph.toSimpleGraph.Adj (φ₀ (edgeEndA G e.1)) w)
        (r : H.graph.toSimpleGraph.Walk w (φ₀ (edgeEndB G e.1))), q e.1 = Walk.cons hadj r :=
    fun e ↦ walk_cons_decomp' (q e.1) (by have := hq_sub e.1 e.2; omega)
  choose w hadj r hr using hdecomp
  have hw_neA : ∀ e : {e : Fin G.m // e ∈ S}, w e ≠ φ₀ (edgeEndA G e.1) := fun e ↦ (hadj e).ne.symm
  have hw_neB : ∀ e : {e : Fin G.m // e ∈ S}, w e ≠ φ₀ (edgeEndB G e.1) := fun e heq ↦ by
    have hlen : 1 ≤ (r e).length := by
      have := hq_sub e.1 e.2; rw [hr e, Walk.length_cons] at this; omega
    obtain ⟨_, _, r1, hr1⟩ := walk_cons_decomp' (r e) hlen
    have hr_path : (r e).IsPath := (hr e ▸ hq_path e.1).of_cons
    have hnod := List.nodup_cons.mp (hr1 ▸ hr_path.support_nodup)
    rw [heq] at hnod
    exact hnod.1 r1.end_mem_support
  have hw_mem : ∀ e : {e : Fin G.m // e ∈ S}, w e ∈ (q e.1).support := fun e ↦ by
    rw [hr e]; exact List.mem_cons_of_mem _ (r e).start_mem_support
  have hw_not_range : ∀ e : {e : Fin G.m // e ∈ S}, w e ∉ Set.range φ₀ := fun e ↦
    hq_avoid e.1 (w e) (hw_mem e) (hw_neA e) (hw_neB e)
  have hw_inj : Function.Injective w := by
    intro e1 e2 heq; by_contra hne
    have hne' : e1.1 ≠ e2.1 := fun h ↦ hne (Subtype.ext h)
    exact hw_not_range e1 (hq_disj e1.1 e2.1 hne' (w e1) (hw_mem e1) (heq ▸ hw_mem e2))
  -- Define `φ : Fin D.n → Fin H.n`.
  let φ : Fin D.n → Fin H.n := fun v ↦
    if hv : v.1 < G.n then φ₀ ⟨v.1, hv⟩
    else w ((subdivEquiv S).symm ⟨v.1 - G.n, by have := v.isLt; omega⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    dsimp only [φ] at heq
    by_cases hu : u.1 < G.n <;> by_cases hv : v.1 < G.n
    · simp only [hu, hv, ↓reduceDIte] at heq
      have hv' := congrArg Fin.val (hφ₀ heq); exact Fin.ext hv'
    · simp only [hu, hv, ↓reduceDIte] at heq
      exact (hw_not_range _ ⟨⟨u.1, hu⟩, heq⟩).elim
    · simp only [hu, hv, ↓reduceDIte] at heq
      exact (hw_not_range _ ⟨⟨v.1, hv⟩, heq.symm⟩).elim
    · simp only [hu, hv, ↓reduceDIte] at heq
      have hk := (subdivEquiv S).symm.injective (hw_inj heq)
      have hkv := congrArg Fin.val hk; dsimp only at hkv
      exact Fin.ext (by omega)
  have hrange : ∀ z : Fin H.n, z ∈ Set.range φ ↔
      z ∈ Set.range φ₀ ∨ ∃ e : {e : Fin G.m // e ∈ S}, z = w e := by
    intro z
    constructor
    · rintro ⟨v, rfl⟩
      dsimp only [φ]
      by_cases hv : v.1 < G.n
      · simp only [hv, ↓reduceDIte]; exact Or.inl ⟨⟨v.1, hv⟩, rfl⟩
      · simp only [hv, ↓reduceDIte]; exact Or.inr ⟨_, rfl⟩
    · rintro (⟨u, rfl⟩ | ⟨e, rfl⟩)
      · refine ⟨⟨u.1, by have := u.isLt; omega⟩, ?_⟩
        dsimp only [φ]; simp only [u.isLt, ↓reduceDIte]
      · let k := subdivEquiv S e
        refine ⟨⟨G.n + k.1, by omega⟩, ?_⟩
        dsimp only [φ]
        have hnot : ¬ G.n + k.1 < G.n := by omega
        simp only [hnot, ↓reduceDIte]
        have hk : (⟨G.n + k.1 - G.n, by omega⟩ : Fin S.card) = k := Fin.ext (by dsimp only; omega)
        rw [hk, Equiv.symm_apply_apply]
  -- Exact endpoint pairs of every edge `f : Fin D.m` under `φ`.
  have hends_eq : ∀ f : Fin D.m,
      s(φ (edgeEndA D f), φ (edgeEndB D f)) =
        if hf : f.1 < G.m then
          if heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S then
            s(φ₀ (edgeEndA G ⟨f.1, hf⟩), w ⟨⟨f.1, hf⟩, heS⟩)
          else s(φ₀ (edgeEndA G ⟨f.1, hf⟩), φ₀ (edgeEndB G ⟨f.1, hf⟩))
        else
          let e := (subdivEquiv S).symm
            ⟨f.1 - G.m, by have hfl : f.1 < G.m + S.card := f.isLt; omega⟩
          s(w e, φ₀ (edgeEndB G e.1)) := by
    intro f
    have h1 : s(φ (edgeEndA D f), φ (edgeEndB D f)) = Sym2.map φ (D.graph.ends f) := by
      rw [(edgeEnd_isLink D f).ends_eq, Sym2.map_mk]
    rw [h1]
    have hfLt : f.1 < G.m + S.card := f.isLt
    change Sym2.map (fun v : Fin (G.n + S.card) ↦
        if hv : v.1 < G.n then φ₀ ⟨v.1, hv⟩
        else w ((subdivEquiv S).symm ⟨v.1 - G.n, by omega⟩))
      (subdivideEdgesEnds G S ⟨f.1, hfLt⟩) = _
    rw [subdivideEdgesEnds_eq]
    by_cases hf : f.1 < G.m
    · simp only [hf, ↓reduceDIte]
      by_cases heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S
      · simp only [heS, ↓reduceDIte, Sym2.map_mk]
        have hltA : (edgeEndA G ⟨f.1, hf⟩).1 < G.n := (edgeEndA G _).isLt
        have hnotW : ¬ G.n + (subdivEquiv S ⟨⟨f.1, hf⟩, heS⟩).1 < G.n := by omega
        simp only [hltA, hnotW, ↓reduceDIte]
        have hk : (⟨G.n + (subdivEquiv S ⟨⟨f.1, hf⟩, heS⟩).1 - G.n, by omega⟩ : Fin S.card) =
            subdivEquiv S ⟨⟨f.1, hf⟩, heS⟩ := Fin.ext (by dsimp only; omega)
        rw [hk, Equiv.symm_apply_apply]
      · simp only [heS, ↓reduceDIte, Sym2.map_mk]
        have hltA : (edgeEndA G ⟨f.1, hf⟩).1 < G.n := (edgeEndA G _).isLt
        have hltB : (edgeEndB G ⟨f.1, hf⟩).1 < G.n := (edgeEndB G _).isLt
        simp only [hltA, hltB, ↓reduceDIte]
    · simp only [hf, ↓reduceDIte, Sym2.map_mk]
      have hnotW : ¬ G.n + (f.1 - G.m) < G.n := by omega
      have hltB : (edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, by omega⟩).1).1 < G.n :=
        (edgeEndB G _).isLt
      simp only [hnotW, hltB, ↓reduceDIte]
      have hk : (⟨G.n + (f.1 - G.m) - G.n, by omega⟩ : Fin S.card) = ⟨f.1 - G.m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hk]
  -- Define `P f` using `orientWalk`.
  let P : ∀ f : Fin D.m, H.graph.toSimpleGraph.Walk (φ (edgeEndA D f)) (φ (edgeEndB D f)) :=
    fun f ↦
      if hf : f.1 < G.m then
        if heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S then
          orientWalk (Walk.cons (hadj ⟨⟨f.1, hf⟩, heS⟩) Walk.nil) (by
            have h := hends_eq f; simp only [hf, heS, ↓reduceDIte] at h; exact h.symm)
        else
          orientWalk (q ⟨f.1, hf⟩) (by
            have h := hends_eq f; simp only [hf, heS, ↓reduceDIte] at h; exact h.symm)
      else
        orientWalk (r ((subdivEquiv S).symm ⟨f.1 - G.m, by have := f.isLt; omega⟩)) (by
          have h := hends_eq f; simp only [hf, ↓reduceDIte] at h; exact h.symm)
  -- Base edge of `G` associated to `f : Fin D.m`.
  let baseE (f : Fin D.m) : Fin G.m :=
    if hf : f.1 < G.m then ⟨f.1, hf⟩
    else ((subdivEquiv S).symm ⟨f.1 - G.m, by have := f.isLt; omega⟩).1
  have hP_path : ∀ f, (P f).IsPath := by
    intro f; dsimp only [P]
    split_ifs with hf heS
    · rw [orientWalk_isPath]
      exact Walk.IsPath.cons Walk.IsPath.nil (by
        simp only [Walk.support_nil, List.mem_singleton]; exact (hadj ⟨⟨f.1, hf⟩, heS⟩).ne)
    · rw [orientWalk_isPath]; exact hq_path ⟨f.1, hf⟩
    · rw [orientWalk_isPath]; exact (hr _ ▸ hq_path _).of_cons
  have hP_sub : ∀ f z, z ∈ (P f).support → z ∈ (q (baseE f)).support := by
    intro f z hz
    dsimp only [P] at hz
    by_cases hf : f.1 < G.m
    · have hbase : baseE f = ⟨f.1, hf⟩ := by dsimp only [baseE]; simp only [hf, ↓reduceDIte]
      rw [hbase]
      simp only [hf, ↓reduceDIte] at hz
      by_cases heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S
      · simp only [heS, ↓reduceDIte] at hz
        rw [mem_support_orientWalk] at hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact (q ⟨f.1, hf⟩).start_mem_support
        · exact hw_mem ⟨⟨f.1, hf⟩, heS⟩
      · simp only [heS, ↓reduceDIte] at hz; rwa [mem_support_orientWalk] at hz
    · have hbase : baseE f =
          ((subdivEquiv S).symm ⟨f.1 - G.m, by have := f.isLt; omega⟩).1 := by
        dsimp only [baseE]; simp only [hf, ↓reduceDIte]
      rw [hbase]
      simp only [hf, ↓reduceDIte] at hz
      rw [mem_support_orientWalk] at hz
      rw [hr]; exact List.mem_cons_of_mem _ hz
  refine weakTopMinor_of_pathSubdivision hDSimple φ hφ_inj P hP_path
    (fun f z hz hA hB hmem ↦ ?_) (fun f1 f2 hne z hz1 hz2 ↦ ?_) (fun f hlen ↦ ?_)
  · -- Internal vertices of `P f` avoid `Set.range φ`.
    have hnot_ends : z ∉ s(φ (edgeEndA D f), φ (edgeEndB D f)) := by
      rw [Sym2.mem_iff]; exact fun h ↦ h.elim hA hB
    rw [hends_eq f] at hnot_ends
    dsimp only [P] at hz
    by_cases hf : f.1 < G.m
    · simp only [hf, ↓reduceDIte] at hz hnot_ends
      by_cases heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S
      · simp only [heS, ↓reduceDIte] at hz hnot_ends
        rw [mem_support_orientWalk] at hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rw [Sym2.mem_iff] at hnot_ends; exact hnot_ends hz
      · simp only [heS, ↓reduceDIte] at hz hnot_ends
        rw [mem_support_orientWalk] at hz
        rw [Sym2.mem_iff] at hnot_ends; push Not at hnot_ends
        rcases (hrange z).mp hmem with h0 | ⟨e', rfl⟩
        · exact hq_avoid ⟨f.1, hf⟩ z hz hnot_ends.1 hnot_ends.2 h0
        · have hne' : e'.1 ≠ ⟨f.1, hf⟩ := fun h ↦ heS (h ▸ e'.2)
          exact hw_not_range e' (hq_disj e'.1 ⟨f.1, hf⟩ hne' (w e') (hw_mem e') hz)
    · simp only [hf, ↓reduceDIte] at hz hnot_ends
      rw [mem_support_orientWalk] at hz
      rw [Sym2.mem_iff] at hnot_ends; push Not at hnot_ends
      let e := (subdivEquiv S).symm ⟨f.1 - G.m, by have hfl : f.1 < G.m + S.card := f.isLt; omega⟩
      have hne_a : z ≠ φ₀ (edgeEndA G e.1) := fun h ↦
        (List.nodup_cons.mp (hr e ▸ hq_path e.1).support_nodup).1 (h ▸ hz)
      have hz_q : z ∈ (q e.1).support := by rw [hr e]; exact List.mem_cons_of_mem _ hz
      rcases (hrange z).mp hmem with h0 | ⟨e', rfl⟩
      · exact hq_avoid e.1 z hz_q hne_a hnot_ends.2 h0
      · by_cases heq : e' = e
        · exact hnot_ends.1 (congrArg w heq)
        · have hne' : e'.1 ≠ e.1 := fun h ↦ heq (Subtype.ext h)
          exact hw_not_range e' (hq_disj e'.1 e.1 hne' (w e') (hw_mem e') hz_q)
  · -- Distinct edges `f1 ≠ f2` share only vertices in `Set.range φ`.
    by_contra hnot
    have hne_base : baseE f1 = baseE f2 → False := by
      intro hbeq
      have hnot_len1 : ∀ f : Fin D.m, z ∈ (P f).support →
          ¬ (∃ hf : f.1 < G.m, (⟨f.1, hf⟩ : Fin G.m) ∈ S) := by
        rintro f hzf ⟨hf, heS⟩
        dsimp only [P] at hzf
        simp only [hf, heS, ↓reduceDIte] at hzf
        rw [mem_support_orientWalk] at hzf
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzf
        rcases hzf with rfl | rfl
        · exact hnot ((hrange _).mpr (Or.inl ⟨_, rfl⟩))
        · exact hnot ((hrange _).mpr (Or.inr ⟨_, rfl⟩))
      by_cases h1 : f1.1 < G.m <;> by_cases h2 : f2.1 < G.m
      · dsimp only [baseE] at hbeq; simp only [h1, h2, ↓reduceDIte] at hbeq
        exact hne (Fin.ext (congrArg (Fin.val (n := G.m)) hbeq))
      · dsimp only [baseE] at hbeq; simp only [h1, h2, ↓reduceDIte] at hbeq
        have hmemS : (⟨f1.1, h1⟩ : Fin G.m) ∈ S := hbeq ▸ ((subdivEquiv S).symm _).2
        exact hnot_len1 f1 hz1 ⟨h1, hmemS⟩
      · dsimp only [baseE] at hbeq; simp only [h1, h2, ↓reduceDIte] at hbeq
        have hmemS : (⟨f2.1, h2⟩ : Fin G.m) ∈ S := hbeq.symm ▸ ((subdivEquiv S).symm _).2
        exact hnot_len1 f2 hz2 ⟨h2, hmemS⟩
      · dsimp only [baseE] at hbeq; simp only [h1, h2, ↓reduceDIte] at hbeq
        have hk := (subdivEquiv S).symm.injective (Subtype.ext hbeq)
        have hkv := congrArg Fin.val hk; dsimp only at hkv
        exact hne (Fin.ext (by omega))
    by_cases hb : baseE f1 = baseE f2
    · exact hne_base hb
    · exact hnot ((hrange z).mpr (Or.inl (hq_disj _ _ hb z (hP_sub f1 z hz1) (hP_sub f2 z hz2))))
  · -- Every edge `f` with `2 ≤ (P f).length` has an endpoint of edge-degree `2` in `D`.
    dsimp only [P] at hlen
    by_cases hf : f.1 < G.m
    · simp only [hf, ↓reduceDIte] at hlen
      by_cases heS : (⟨f.1, hf⟩ : Fin G.m) ∈ S
      · simp only [heS, ↓reduceDIte] at hlen; rw [orientWalk_length] at hlen; simp at hlen
      · simp only [heS, ↓reduceDIte] at hlen; rw [orientWalk_length] at hlen
        obtain ⟨u, hu_mem, hu_deg⟩ := hq_unsub ⟨f.1, hf⟩ heS hlen
        refine ⟨⟨u.1, by have := u.isLt; change u.1 < G.n + S.card; omega⟩, ?_, ?_⟩
        · change (⟨u.1, _⟩ : Fin (G.n + S.card)) ∈ subdivideEdgesEnds G S ⟨f.1, f.isLt⟩
          rw [subdivideEdgesEnds_eq]
          simp only [hf, heS, ↓reduceDIte, Sym2.mem_iff]
          rw [(edgeEnd_isLink G ⟨f.1, hf⟩).ends_eq, Sym2.mem_iff] at hu_mem
          rcases hu_mem with rfl | rfl
          · left; exact Fin.ext rfl
          · right; exact Fin.ext rfl
        · have h1 := edeg_subdivideEdges_orig G S u
          change edeg (subdivideEdges G S).graph (⟨u.1, _⟩ : Fin (G.n + S.card)) = 2
          exact (congrArg (edeg (subdivideEdges G S).graph) (Fin.ext rfl)).trans (h1.trans hu_deg)
    · let idx : Fin S.card := ⟨f.1 - G.m, by have hfl : f.1 < G.m + S.card := f.isLt; omega⟩
      refine ⟨⟨G.n + idx.1, by change G.n + idx.1 < G.n + S.card; omega⟩, ?_, ?_⟩
      · change (⟨G.n + idx.1, _⟩ : Fin (G.n + S.card)) ∈ subdivideEdgesEnds G S ⟨f.1, f.isLt⟩
        rw [subdivideEdgesEnds_eq]
        simp only [hf, ↓reduceDIte, Sym2.mem_iff]
        left; trivial
      · have h1 := edeg_subdivideEdges_new G S idx
        change edeg (subdivideEdges G S).graph (⟨G.n + idx.1, _⟩ : Fin (G.n + S.card)) = 2
        exact (congrArg (edeg (subdivideEdges G S).graph) (Fin.ext rfl)).trans h1

end SubdividePathModel


end Papers.arxiv_2112_07524
