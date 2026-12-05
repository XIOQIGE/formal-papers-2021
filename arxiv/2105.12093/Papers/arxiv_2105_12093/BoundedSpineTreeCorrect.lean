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

public import Papers.arxiv_2105_12093.BoundedSpineTreeDP
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Bounded-Spine-Tree Dynamic Programming Algorithms

This module proves that the executable dynamic programming algorithms `solveBoundedSpineDC` and
`solveBoundedSpineVPT` (defined in `Papers.arxiv_2105_12093.BoundedSpineTreeDP`) compute the
exact `DC-value` and `VPT-sum` of every finite tree `G : Cslib.Complexity.Graph`
(`G.induced.IsTree`).

## Main results

* `enumSubtrees_spec`: `enumSubtrees` enumerates, without duplicates, the exact canonical bitmasks
  of all nonempty connected induced subtrees of `spineTree G.induced`.
* `bucketSortMasks_spec`: `bucketSortMasks` preserves membership and `Nodup`, and orders masks by
  nondecreasing cardinality.
* `solveBoundedSpineDC_eq`: for every tree `G : Cslib.Complexity.Graph`,
  `solveBoundedSpineDC G = dcValue G.induced`.
* `solveBoundedSpineVPT_eq`: for every tree `G : Cslib.Complexity.Graph`,
  `solveBoundedSpineVPT G = vptSum G.induced`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph Cslib.Complexity Cslib.GenericRAM

universe u

/-! ### Auxiliary Lemmas on Trees, Bitmasks, and Enumeration -/

private lemma connected_of_iso_cor {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected :=
  { preconnected := fun u v => by
      obtain ⟨p⟩ := hG.preconnected (φ.symm u) (φ.symm v)
      exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
    nonempty := ⟨φ hG.nonempty.some⟩ }

private lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  refine ⟨connected_of_iso_cor φ hG.connected, fun v p hp => ?_⟩
  have hmap : (p.map φ.symm.toHom).IsCycle := hp.map φ.symm.injective
  exact hG.isAcyclic (p.map φ.symm.toHom) hmap

private lemma length_distinctVertices_eq_card (G : Cslib.Complexity.Graph) :
    G.distinctVertices.length = Fintype.card {v // v ∈ G.vertices} := by
  rw [G.card_vertexSubtype, ← List.toFinset_card_of_nodup G.nodup_distinctVertices]
  congr 1; ext v
  simp [G.mem_distinctVertices]

private lemma card_coe_set_finset_cor {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]

private lemma decodeBaseMask_nonempty {m d idx : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (maskToFinset m (decodeBaseMask m d idx)).Nonempty :=
  ⟨⟨idx % m, Nat.mod_lt idx hm⟩, mem_maskToFinset_iff.mpr <|
    (decodeBaseMask_getD_iff m d idx (idx % m) (Nat.mod_lt idx hm)).mpr
      ⟨0, hd, by simp⟩⟩

private lemma treeLeaves_card_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    (treeLeaves G).card = (treeLeaves H).card := by
  classical
  refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
  · intro x hx
    rw [mem_treeLeaves_iff, φ.degree_eq x]
    exact mem_treeLeaves_iff.mp hx
  · intro a _ b _ h; exact φ.injective h
  · intro y hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    rw [mem_treeLeaves_iff, φ.symm.degree_eq y]
    exact mem_treeLeaves_iff.mp hy

private lemma connectedSubtrees_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Finset V) :
    S ∈ connectedSubtrees G ↔
      S.map ⟨φ, φ.injective⟩ ∈ connectedSubtrees H := by
  classical
  let ψ : G.induce (S : Set V) ≃g H.induce ((S.map ⟨φ, φ.injective⟩ : Finset W) : Set W) :=
    { toFun := fun x => ⟨φ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨φ.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have : φ.symm y.1 = x := by rw [← hxy]; exact φ.symm_apply_apply x
        exact this ▸ hx⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} => φ.map_rel_iff }
  rw [mem_connectedSubtrees_iff, mem_connectedSubtrees_iff]
  constructor
  · rintro ⟨hne, hconn⟩
    exact ⟨hne.map, connected_of_iso_cor ψ hconn⟩
  · rintro ⟨⟨w, hw⟩, hconn⟩
    rcases Finset.mem_map.mp hw with ⟨v₀, hv₀, _⟩
    exact ⟨⟨v₀, hv₀⟩, connected_of_iso_cor ψ.symm hconn⟩

/-- `enumSubtrees` enumerates, without duplicates, the exact canonical length-`m` bitmasks of all
nonempty connected induced subtrees of `spineGraphOfAdj m (execSpineAdj G)`. -/
theorem enumSubtrees_spec {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree)
    (hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices})
    (hm2 : 2 ≤ (execSpineVerts G).length) :
    let n := G.distinctVertices.length
    let m := (execSpineVerts G).length
    let adj := execSpineAdj G
    let d := max 1 (execSpineLeafCount G)
    let T := spineGraphOfAdj m adj
    let masks := enumSubtrees n m d adj
    masks.Nodup ∧
      (∀ mask ∈ masks, mask.length = m ∧ maskToFinset m mask ∈ connectedSubtrees T) ∧
      (∀ S ∈ connectedSubtrees T, finsetToMask m S ∈ masks) := by
  classical
  intro n m adj d T masks
  obtain ⟨φ, hadj_iff, _, _, hleaf_eq⟩ := spineGraphOfAdj_adj_iff G hTree hcard
  have hT_tree : T.IsTree := isTree_of_iso φ (spineTree_isTree hTree hcard)
  have hn_eq : n = Fintype.card {v // v ∈ G.vertices} := length_distinctVertices_eq_card G
  have hn3 : 3 ≤ n := by omega
  have hcond : ¬(n ≤ 2 ∨ m ≤ 1) := by omega
  have hmasks_eq : masks =
      (List.range (m ^ d)).foldl (fun acc i => enumSubtreesBody m d adj i acc) [] :=
    enumSubtrees_eq_foldl hcond
  have hm_pos : 0 < m := by omega
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hfold_inv : ∀ k : ℕ,
      let L := (List.range k).foldl (fun acc i => enumSubtreesBody m d adj i acc) []
      L.Nodup ∧
      (∀ mask ∈ L, mask.length = m ∧ maskToFinset m mask ∈ connectedSubtrees T) ∧
      (∀ idx < k, pruneHull m adj (decodeBaseMask m d idx) ∈ L) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hnd, hvalid, hcov⟩ := ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set L := (List.range k).foldl (fun acc i => enumSubtreesBody m d adj i acc) []
      set S := pruneHull m adj (decodeBaseMask m d k)
      have hS_len : S.length = m := pruneHull_length m adj _
      have hS_conn : maskToFinset m S ∈ connectedSubtrees T := by
        rw [pruneHull_eq_treeHull hT_tree hadj_iff (decodeBaseMask_nonempty hm_pos hd_pos)]
        exact treeHull_mem_connectedSubtrees hT_tree (decodeBaseMask_nonempty hm_pos hd_pos)
      refine ⟨nodup_enumSubtreesBody m d adj k hnd, fun mask hm => ?_, fun idx hidx => ?_⟩
      · rcases (mem_enumSubtreesBody_iff m d adj k L mask).mp hm with rfl | hmL
        · exact ⟨hS_len, hS_conn⟩
        · exact hvalid mask hmL
      · rw [mem_enumSubtreesBody_iff]
        by_cases hlt : idx < k
        · exact Or.inr (hcov idx hlt)
        · have : idx = k := by omega
          subst this; exact Or.inl rfl
  obtain ⟨hnd, hvalid, hcov⟩ := hfold_inv (m ^ d)
  rw [← hmasks_eq] at hnd hvalid hcov
  refine ⟨hnd, hvalid, fun S hS => ?_⟩
  have hE_eq : treeHull T (treeEndpoints T S) = S := treeHull_endpoints_eq hT_tree hS
  have hE_ne : (treeEndpoints T S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hhull_empty : treeHull T (∅ : Finset (Fin m)) = ∅ := by
      ext w; simp [mem_treeHull_iff]
    rw [hemp, hhull_empty] at hE_eq
    exact (mem_connectedSubtrees_iff.mp hS).1.ne_empty hE_eq.symm
  have hE_le : (treeEndpoints T S).card ≤ d := by
    have hle := card_endpoints_le_max_one_leaves hT_tree hS
    have hleaf_T : (treeLeaves T).card = spineLeafCount G.induced := by
      rw [spineLeafCount_eq_card, ← treeLeaves_card_iso φ]
    have hd_eq : max 1 (treeLeaves T).card = d := by
      rw [hleaf_T, ← hleaf_eq]
    omega
  obtain ⟨e₀, he₀⟩ := hE_ne
  let L := (treeEndpoints T S).toList
  have hL_len : L.length ≤ d := by simpa [L, Finset.length_toList] using hE_le
  let t : Fin d → Fin m := fun j => L.getD j.1 e₀
  obtain ⟨idx, hidx_lt, hidx_spec⟩ := exists_decodeBaseMask_eq hm_pos t
  have hdec_eq : maskToFinset m (decodeBaseMask m d idx) = treeEndpoints T S := by
    ext i
    rw [mem_maskToFinset_iff, hidx_spec i]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp only [t]
      by_cases hlt : j.1 < L.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact Finset.mem_toList.mp (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
        exact he₀
    · intro hi
      have hiL : i ∈ L := Finset.mem_toList.mpr hi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hiL
      refine ⟨⟨k, lt_of_lt_of_le hk hL_len⟩, ?_⟩
      dsimp only [t]
      rw [List.getD_eq_getElem _ _ hk, hget]
  have hhull_eq : pruneHull m adj (decodeBaseMask m d idx) = finsetToMask m S := by
    rw [← finsetToMask_maskToFinset (pruneHull_length m adj _),
      pruneHull_eq_treeHull hT_tree hadj_iff (hdec_eq.symm ▸ ⟨e₀, he₀⟩), hdec_eq, hE_eq]
  rw [← hhull_eq]
  exact hcov idx hidx_lt

/-- `bucketSortMasks` preserves membership and `Nodup`, and orders masks by nondecreasing
cardinality. -/
theorem bucketSortMasks_spec {m : ℕ} {masks : List (List Bool)} (hnd : masks.Nodup)
    (hlen : ∀ S ∈ masks, S.length = m ∧ 1 ≤ S.countP id) :
    let ordered := bucketSortMasks m masks
    ordered.Nodup ∧
      (∀ S, S ∈ ordered ↔ S ∈ masks) ∧
      ordered.Pairwise (fun A B => A.countP id ≤ B.countP id) := by
  intro ordered
  have hmem_iff : ∀ S, S ∈ ordered ↔ S ∈ masks := by
    intro S
    rw [mem_bucketSortMasks_iff]
    exact ⟨fun h => h.1, fun hS =>
      let ⟨hSm, hpos⟩ := hlen S hS
      ⟨hS, hpos, List.countP_le_length.trans_eq hSm⟩⟩
  have hnd_ord : ordered.Nodup := by
    change ((List.range m).flatMap fun k =>
      masks.filter fun S => decide (S.countP id = k + 1)).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => hnd.filter _, ?_⟩
    refine (List.nodup_range (n := m)).imp_of_mem fun {a b} _ _ hab S hSa hSb => ?_
    have ha := of_decide_eq_true (List.mem_filter.mp hSa).2
    have hb := of_decide_eq_true (List.mem_filter.mp hSb).2
    omega
  have hpair : ordered.Pairwise (fun A B => A.countP id ≤ B.countP id) := by
    change ((List.range m).flatMap fun k =>
      masks.filter fun S => decide (S.countP id = k + 1)).Pairwise _
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
      have ha := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
      have hb := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj)).2
      omega
    · refine (List.pairwise_lt_range (n := m)).imp fun {k₁ k₂} hlt A hA B hB => ?_
      have hA' := of_decide_eq_true (List.mem_filter.mp hA).2
      have hB' := of_decide_eq_true (List.mem_filter.mp hB).2
      omega
  exact ⟨hnd_ord, hmem_iff, hpair⟩

private lemma foldl_add_eq_sum {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.Nodup →
      l.foldl (fun acc x => acc + f x) init = init + ∑ x ∈ l.toFinset, f x := by
  intro l
  induction l with
  | nil => intro init _; simp
  | cons a tl ih =>
    intro init hnd
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd_tl⟩
    rw [List.foldl_cons, ih (init + f a) hnd_tl, List.toFinset_cons,
      Finset.sum_insert (fun h => ha (List.mem_toFinset.mp h))]
    omega

/-! ### Components of Edge and Vertex Deletion on Bitmasks -/

private lemma tree_deleteEdge_two_components {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    let H := T.deleteEdges {s(u, v)}
    let Cu := H.connectedComponentMk u
    let Cv := H.connectedComponentMk v
    Cu ≠ Cv ∧ ∀ C : H.ConnectedComponent, C = Cu ∨ C = Cv := by
  classical
  intro H Cu Cv
  have hne : Cu ≠ Cv := by
    intro h_same
    obtain ⟨q⟩ := ConnectedComponent.exact h_same
    let emb : H →g T := ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
    have hp1 : (q.toPath.1.map emb).IsPath := q.toPath.2.map Function.injective_id
    have hp2 : huv.toWalk.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
    have heqp : q.toPath.1.map emb = huv.toWalk :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
    have hmem_e : s(u, v) ∈ (q.toPath.1.map emb).edges := by rw [heqp]; simp [emb]
    rw [Walk.edges_map, List.mem_map] at hmem_e
    rcases hmem_e with ⟨e', he', heq'⟩
    have hnot : s(u, v) ∉ q.toPath.1.edges := fun h =>
      (deleteEdges_adj.mp (Walk.edges_subset_edgeSet q.toPath.1 h)).2 rfl
    have he_eq : e' = s(u, v) := by
      induction e' using Sym2.ind with
      | _ a b => simpa [emb] using heq'
    exact hnot (he_eq ▸ he')
  refine ⟨hne, fun C => C.ind fun w => ?_⟩
  obtain ⟨q⟩ := hT.connected w u
  let p := q.toPath
  have hlift : ∀ {a b : V} (r : T.Walk a b), s(u, v) ∉ r.edges → H.Reachable a b := by
    intro a b r hr
    induction r with
    | nil => exact Reachable.refl _
    | @cons a c b hac r' ih =>
      have hac_H : H.Adj a c := by
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hac, fun heq => hr (by simp [heq])⟩
      exact hac_H.reachable.trans (ih fun h => hr (by simp [h]))
  by_cases hmem : s(u, v) ∈ p.1.edges
  · right
    have hv_supp : v ∈ p.1.support := Walk.snd_mem_support_of_mem_edges p.1 hmem
    let p1 := p.1.takeUntil v hv_supp
    have hnot_p1 : s(u, v) ∉ p1.edges := by
      intro hin
      have hu_p1 : u ∈ p1.support := Walk.fst_mem_support_of_mem_edges p1 hin
      have hcat := p.1.take_spec hv_supp
      have hnd := p.2.support_nodup
      rw [← hcat, Walk.support_append] at hnd
      have hu_drop : u ∈ (p.1.dropUntil v hv_supp).support.tail := by
        cases hdrop : p.1.dropUntil v hv_supp with
        | nil => exact absurd rfl huv.ne.symm
        | cons _ rest =>
          simp only [Walk.support_cons, List.tail_cons]
          exact Walk.end_mem_support rest
      exact (List.disjoint_of_nodup_append hnd) hu_p1 hu_drop
    exact ConnectedComponent.sound (hlift p1 hnot_p1)
  · left
    exact ConnectedComponent.sound (hlift p.1 hmem)

private lemma maskToFinset_eraseMaskBit {m : ℕ} (S : List Bool) (x : Fin m) :
    maskToFinset m (eraseMaskBit m S x.1) = (maskToFinset m S).erase x := by
  ext i
  rw [mem_maskToFinset_iff, Finset.mem_erase, mem_maskToFinset_iff,
    eraseMaskBit_getD m S x.1 i.1 i.2]
  simp [Fin.ext_iff, and_comm]

private lemma compMasks_spec {m : ℕ} {T : SimpleGraph (Fin m)} {adj : List (List Bool)}
    (hadj : ∀ u v : Fin m, (adj.getD u.1 []).getD v.1 false = true ↔ T.Adj u v)
    (S' : List Bool) :
    let H := T.induce (maskToFinset m S' : Set (Fin m))
    let comps := compMasks m adj S'
    comps.Nodup ∧
      (∀ C ∈ comps, C.length = m ∧ ∃ D : H.ConnectedComponent,
        ∀ w : Fin m, w ∈ maskToFinset m C ↔ ∃ hw : w ∈ maskToFinset m S',
          H.connectedComponentMk ⟨w, hw⟩ = D) ∧
      (∀ D : H.ConnectedComponent, ∃ C ∈ comps,
        ∀ w : Fin m, w ∈ maskToFinset m C ↔ ∃ hw : w ∈ maskToFinset m S',
          H.connectedComponentMk ⟨w, hw⟩ = D) := by
  classical
  intro H comps
  have hreach_H : ∀ y : Fin m, (hy : y ∈ maskToFinset m S') →
      ∀ w : Fin m, w ∈ maskToFinset m (reachMask m adj S' m m y.1) ↔
        ∃ hw : w ∈ maskToFinset m S',
          H.connectedComponentMk ⟨w, hw⟩ = H.connectedComponentMk ⟨y, hy⟩ := by
    intro y hy w
    have h := reachMask_eq_component (fu := m) (fv := m) hadj hy w
    have hH_eq : (T.induce (maskToFinset m S' : Set (Fin m))).deleteEdges
        (if h : m < m ∧ m < m then
          if h' : (⟨m, h.1⟩ : Fin m) ∈ maskToFinset m S' ∧ (⟨m, h.2⟩ : Fin m) ∈ maskToFinset m S'
          then {s(⟨⟨m, h.1⟩, h'.1⟩, ⟨⟨m, h.2⟩, h'.2⟩)} else ∅ else ∅) = H := by
      simp [H]
    simpa [hH_eq] using h
  have hfold : ∀ k ≤ m,
      let L := (List.range k).foldl
        (fun acc y =>
          if S'.getD y false then
            let C := reachMask m adj S' m m y
            if acc.any (fun U => decide (U = C)) then acc else C :: acc
          else acc) []
      L.Nodup ∧
      (∀ C ∈ L, C.length = m ∧ ∃ D : H.ConnectedComponent,
        ∀ w : Fin m, w ∈ maskToFinset m C ↔ ∃ hw : w ∈ maskToFinset m S',
          H.connectedComponentMk ⟨w, hw⟩ = D) ∧
      (∀ (y : Fin m), y.1 < k → (hy : y ∈ maskToFinset m S') →
        reachMask m adj S' m m y.1 ∈ L) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkm
      obtain ⟨hnd, hval, hcov⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set L := (List.range k).foldl
        (fun acc y =>
          if S'.getD y false then
            let C := reachMask m adj S' m m y
            if acc.any (fun U => decide (U = C)) then acc else C :: acc
          else acc) []
      split_ifs with hk hany
      · set C := reachMask m adj S' m m k
        have hCin : C ∈ L := by
          rcases List.any_eq_true.mp hany with ⟨U, hU, hUC⟩
          have hUC' : U = C := of_decide_eq_true hUC
          exact hUC' ▸ hU
        refine ⟨hnd, hval, fun y hy_lt hy => ?_⟩
        by_cases hlt : y.1 < k
        · exact hcov y hlt hy
        · have : y.1 = k := by omega
          simpa [this] using hCin
      · have hk_lt : k < m := by omega
        have hk_mem : (⟨k, hk_lt⟩ : Fin m) ∈ maskToFinset m S' := mem_maskToFinset_iff.mpr hk
        set C := reachMask m adj S' m m k
        have hCnot : C ∉ L := fun h =>
          hany (List.any_eq_true.mpr ⟨C, h, decide_eq_true rfl⟩)
        refine ⟨List.nodup_cons.mpr ⟨hCnot, hnd⟩, fun U hU => ?_, fun y hy_lt hy => ?_⟩
        · rcases List.mem_cons.mp hU with rfl | hUL
          · exact ⟨reachMask_length m adj S' m m k,
              H.connectedComponentMk ⟨⟨k, hk_lt⟩, hk_mem⟩, hreach_H ⟨k, hk_lt⟩ hk_mem⟩
          · exact hval U hUL
        · by_cases hlt : y.1 < k
          · exact List.mem_cons_of_mem C (hcov y hlt hy)
          · have : y.1 = k := by omega
            rw [this]
            exact List.mem_cons_self
      · refine ⟨hnd, hval, fun y hy_lt hy => ?_⟩
        have hlt : y.1 < k := by
          by_contra hge
          have heq : y.1 = k := by omega
          exact hk (heq ▸ mem_maskToFinset_iff.mp hy)
        exact hcov y hlt hy
  obtain ⟨hnd, hval, hcov⟩ := hfold m le_rfl
  refine ⟨hnd, hval, fun D => ?_⟩
  obtain ⟨⟨y, hy⟩, hyD⟩ := D.connected_toSimpleGraph.nonempty
  refine ⟨reachMask m adj S' m m y.1, hcov y y.2 hy, fun w => ?_⟩
  rw [hreach_H y hy w, hyD]

/-! ### Generic Bottom-Up DP Fold Invariant -/

private lemma dp_foldl_invariant {m : ℕ} {T : SimpleGraph (Fin m)}
    {f : List Bool → ℕ}
    {step : List (List Bool × ℕ) → List Bool → List (List Bool × ℕ)}
    (hstep : ∀ (table : List (List Bool × ℕ)) (S : List Bool),
      S.length = m → maskToFinset m S ∈ connectedSubtrees T →
      (∀ U : List Bool, U.length = m → maskToFinset m U ∈ connectedSubtrees T →
        U.countP id < S.countP id → tableLookup table U = f U) →
      step table S = (S, f S) :: table)
    {ordered : List (List Bool)}
    (hnd : ordered.Nodup)
    (hvalid : ∀ S ∈ ordered, S.length = m ∧ maskToFinset m S ∈ connectedSubtrees T)
    (hfull : ∀ S : List Bool, S.length = m → maskToFinset m S ∈ connectedSubtrees T → S ∈ ordered)
    (hpair : ordered.Pairwise (fun A B => A.countP id ≤ B.countP id)) :
    ∀ S ∈ ordered, tableLookup (ordered.foldl step []) S = f S := by
  suffices ∀ (rest done : List (List Bool)) (table : List (List Bool × ℕ)),
      done ++ rest = ordered →
      (∀ A ∈ done, tableLookup table A = f A) →
      ∀ S ∈ ordered, tableLookup (rest.foldl step table) S = f S by
    exact this ordered [] [] rfl (by simp)
  intro rest
  induction rest with
  | nil =>
    intro done table hcat hinv S hS
    rw [List.append_nil] at hcat
    exact hinv S (hcat ▸ hS)
  | cons S tl ih =>
    intro done table hcat hinv
    have hS_ord : S ∈ ordered := hcat ▸ List.mem_append_right done List.mem_cons_self
    obtain ⟨hS_len, hS_conn⟩ := hvalid S hS_ord
    have hprev : ∀ U : List Bool, U.length = m → maskToFinset m U ∈ connectedSubtrees T →
        U.countP id < S.countP id → tableLookup table U = f U := by
      intro U hU_len hU_conn hU_lt
      have hU_ord : U ∈ done ++ (S :: tl) := hcat ▸ hfull U hU_len hU_conn
      rcases List.mem_append.mp hU_ord with hUd | hUst
      · exact hinv U hUd
      · rcases List.mem_cons.mp hUst with rfl | hUtl
        · omega
        · have hpair' := List.pairwise_append.mp (hcat ▸ hpair)
          have hSle : S.countP id ≤ U.countP id :=
            (List.pairwise_cons.mp hpair'.2.1).1 U hUtl
          omega
    have hstep_eq := hstep table S hS_len hS_conn hprev
    rw [List.foldl_cons, hstep_eq]
    refine ih (done ++ [S]) ((S, f S) :: table) (by simpa [List.append_assoc] using hcat) ?_
    intro A hA
    rw [tableLookup_cons]
    rcases List.mem_append.mp hA with hAd | hAs
    · have hne : S ≠ A := by
        intro heq; subst heq
        have hnd' := List.nodup_append.mp (hcat ▸ hnd)
        exact hnd'.2.2 S hAd S List.mem_cons_self rfl
      simp only [hne, ↓reduceIte]
      exact hinv A hAd
    · have : A = S := List.mem_singleton.mp hAs
      subst this
      simp only [↓reduceIte]

/-! ### Small / Star Case Helper -/

private lemma isStar_of_tree_card_two_or_spine_le_one {G : Cslib.Complexity.Graph}
    (hTree : G.induced.IsTree)
    (hn2 : 2 ≤ Fintype.card {v // v ∈ G.vertices})
    (hsmall : Fintype.card {v // v ∈ G.vertices} ≤ 2 ∨ (execSpineVerts G).length ≤ 1) :
    IsStar G.induced := by
  classical
  by_cases hcard3 : 3 ≤ Fintype.card {v // v ∈ G.vertices}
  · have hm1 : (execSpineVerts G).length ≤ 1 := hsmall.resolve_left (by omega)
    obtain ⟨φ, _, _, _, _⟩ := spineGraphOfAdj_adj_iff G hTree hcard3
    have hne_sp := (spineTree_isTree hTree hcard3).connected.nonempty
    obtain ⟨c⟩ := hne_sp
    have hcard_sp :
        Fintype.card {v // v ∈ spineVertices G.induced} = (execSpineVerts G).length := by
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    have huniq_sp : ∀ x : {v // v ∈ spineVertices G.induced}, x = c := fun x => by
      have : Subsingleton {v // v ∈ spineVertices G.induced} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim x c
    refine isStar_iff.mpr ⟨c.1, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj]
    constructor
    · intro huv
      refine ⟨huv.ne, ?_⟩
      by_cases hu : u ∈ treeLeaves G.induced
      · obtain ⟨w, hwu, hw_only, _, hw_sp⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard3 hu
        have hwc : w = c.1 := congrArg Subtype.val (huniq_sp ⟨w, hw_sp⟩)
        exact Or.inr ((hw_only v huv).trans hwc)
      · exact Or.inl (congrArg Subtype.val (huniq_sp ⟨u, mem_spineVertices_iff.mpr hu⟩))
    · rintro ⟨hne, rfl | rfl⟩
      · have hvL : v ∈ treeLeaves G.induced := by
          by_contra hv_notL
          exact hne (congrArg Subtype.val (huniq_sp ⟨v, mem_spineVertices_iff.mpr hv_notL⟩)).symm
        obtain ⟨w, hvw, _, _, hw_sp⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard3 hvL
        have hwc : w = c.1 := congrArg Subtype.val (huniq_sp ⟨w, hw_sp⟩)
        exact hwc ▸ hvw
      · have huL : u ∈ treeLeaves G.induced := by
          by_contra hu_notL
          exact hne (congrArg Subtype.val (huniq_sp ⟨u, mem_spineVertices_iff.mpr hu_notL⟩))
        obtain ⟨w, huw, _, _, hw_sp⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard3 huL
        have hwc : w = c.1 := congrArg Subtype.val (huniq_sp ⟨w, hw_sp⟩)
        exact hwc ▸ huw.symm
  · obtain ⟨c, d, hcd⟩ :=
      Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {v // v ∈ G.vertices})
    have hcd_adj : G.induced.Adj c d := by
      obtain ⟨q⟩ := hTree.connected c d
      cases hp : q.toPath.1 with
      | nil => exact absurd rfl hcd
      | @cons _ z _ hcz rest =>
        cases rest with
        | nil => exact hcz
        | @cons _ w _ hzw rest' =>
          exfalso
          have hnd : (q.toPath.1).support.Nodup := q.toPath.2.support_nodup
          rw [hp] at hnd
          have hlen_le : (Walk.cons hcz (Walk.cons hzw rest')).support.length ≤
              Fintype.card {v // v ∈ G.vertices} := hnd.length_le_card
          simp only [Walk.support_cons, List.length_cons] at hlen_le
          have := Walk.length_support rest'
          omega
    have hall : ∀ x : {v // v ∈ G.vertices}, x = c ∨ x = d := fun x => by
      by_contra hnot
      push Not at hnot
      have hsub : ({c, d, x} : Finset {v // v ∈ G.vertices}) ⊆ Finset.univ := Finset.subset_univ _
      have h3 := (Finset.card_le_card hsub).trans_eq Finset.card_univ
      rw [Finset.card_insert_of_notMem (by simp [hcd, Ne.symm hnot.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton] at h3
      omega
    refine isStar_iff.mpr ⟨c, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj]
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl
    · simp
    · exact ⟨fun _ => ⟨hcd, Or.inl rfl⟩, fun _ => hcd_adj⟩
    · exact ⟨fun _ => ⟨hcd.symm, Or.inr rfl⟩, fun _ => hcd_adj.symm⟩
    · simp

private lemma replicate_true_mem_connectedSubtrees {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) (hm : 0 < m) :
    maskToFinset m (List.replicate m true) ∈ connectedSubtrees T := by
  have hmask_univ : maskToFinset m (List.replicate m true) = Finset.univ := by
    ext i; simp only [mem_maskToFinset_iff, Finset.mem_univ, iff_true]
    rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_replicate]
  rw [hmask_univ]
  refine mem_connectedSubtrees_iff.mpr ⟨⟨⟨0, hm⟩, Finset.mem_univ _⟩, ?_⟩
  let ψ : T ≃g T.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  exact connected_of_iso_cor ψ hT.connected

private lemma toSp_replicate_true {G : Cslib.Complexity.Graph} {m : ℕ} {adj : List (List Bool)}
    (φ : spineTree G.induced ≃g spineGraphOfAdj m adj) :
    (maskToFinset m (List.replicate m true)).map ⟨φ.symm, φ.symm.injective⟩ = Finset.univ := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, iff_true]
  refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
  rw [mem_maskToFinset_iff, List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]

private def induceUnivIso {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
  { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }

private lemma augWeight_eq_card_augSpine {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree)
    (hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices}) {m : ℕ} {adj : List (List Bool)}
    (φ : spineTree G.induced ≃g spineGraphOfAdj m adj)
    (hleafWts_eq : ∀ i : Fin m, (execLeafWts G).getD i.1 0 = spineLeafDeg G.induced (φ.symm i))
    (S : List Bool) :
    augWeight m (execLeafWts G) S =
      (augSpine G.induced ((maskToFinset m S).map ⟨φ.symm, φ.symm.injective⟩)).card := by
  rw [augWeight_eq_sum, card_augSpine_eq_sum hTree hcard, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [hleafWts_eq i]

private lemma ordered_enumSubtrees_spec {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree)
    (hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices}) (hm2 : 2 ≤ (execSpineVerts G).length) :
    let n := G.distinctVertices.length
    let m := (execSpineVerts G).length
    let adj := execSpineAdj G
    let d := max 1 (execSpineLeafCount G)
    let T := spineGraphOfAdj m adj
    let ordered := bucketSortMasks m (enumSubtrees n m d adj)
    ordered.Nodup ∧
      (∀ S ∈ ordered, S.length = m ∧ maskToFinset m S ∈ connectedSubtrees T) ∧
      (∀ S : List Bool, S.length = m → maskToFinset m S ∈ connectedSubtrees T → S ∈ ordered) ∧
      ordered.Pairwise (fun A B => A.countP id ≤ B.countP id) ∧
      List.replicate m true ∈ ordered := by
  intro n m adj d T ordered
  obtain ⟨φ, _, _, _, _⟩ := spineGraphOfAdj_adj_iff G hTree hcard
  have hT_tree : T.IsTree := isTree_of_iso φ (spineTree_isTree hTree hcard)
  obtain ⟨hnd_e, hval_e, hcov_e⟩ := enumSubtrees_spec hTree hcard hm2
  have hlen_e : ∀ S ∈ enumSubtrees n m d adj, S.length = m ∧ 1 ≤ S.countP id := fun S hS => by
    obtain ⟨hSl, hSc⟩ := hval_e S hS
    refine ⟨hSl, ?_⟩
    rw [countP_id_eq_card_maskToFinset hSl]
    exact Finset.card_pos.mpr (mem_connectedSubtrees_iff.mp hSc).1
  obtain ⟨hnd_o, hmem_o, hpair_o⟩ := bucketSortMasks_spec hnd_e hlen_e
  have hfull : ∀ S : List Bool, S.length = m → maskToFinset m S ∈ connectedSubtrees T →
      S ∈ ordered := fun S hSl hSc => by
    change S ∈ bucketSortMasks m (enumSubtrees n m d adj)
    rw [hmem_o, ← finsetToMask_maskToFinset hSl]
    exact hcov_e (maskToFinset m S) hSc
  exact ⟨hnd_o, fun S hS => hval_e S ((hmem_o S).mp hS), hfull, hpair_o,
    hfull _ List.length_replicate (replicate_true_mem_connectedSubtrees hT_tree (by omega))⟩

/-! ### Main Correctness Theorems for `solveBoundedSpineDC` and `solveBoundedSpineVPT` -/

/-- Exact correctness of `solveBoundedSpineDC` on every finite tree `G : Cslib.Complexity.Graph`.
-/
theorem solveBoundedSpineDC_eq {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree) :
    solveBoundedSpineDC G = dcValue G.induced := by
  classical
  set n := G.distinctVertices.length
  set sp := execSpineVerts G
  set m := sp.length
  set adj := execSpineAdj G
  let d := max 1 (execSpineLeafCount G)
  have hn_eq : n = Fintype.card {v // v ∈ G.vertices} := length_distinctVertices_eq_card G
  change (if n ≤ 2 ∨ m ≤ 1 then
      if n ≤ 1 then 0 else n * (n + 1) / 2 - 1
    else
      tableLookup ((bucketSortMasks m (enumSubtrees n m d adj)).foldl
        (dpStepDC n m (execLeafWts G) adj) []) (List.replicate m true)) = dcValue G.induced
  by_cases hsmall : n ≤ 2 ∨ m ≤ 1
  · simp only [hsmall, ↓reduceIte]
    by_cases hn1 : n ≤ 1
    · simp only [hn1, ↓reduceIte]
      have : Subsingleton {v // v ∈ G.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Nonempty {v // v ∈ G.vertices} := hTree.connected.nonempty
      exact (dcValue_of_subsingleton (G := G.induced)).symm
    · simp only [hn1, ↓reduceIte]
      have hm_eq : m = (execSpineVerts G).length := rfl
      have hstar : IsStar G.induced :=
        isStar_of_tree_card_two_or_spine_le_one hTree (by omega) (by omega)
      rw [dcValue_of_isStar hstar, ← hn_eq]
  · simp only [hsmall, ↓reduceIte]
    have hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices} := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨φ, hadj_iff, _, hleafWts_eq, _⟩ := spineGraphOfAdj_adj_iff G hTree hcard
    let T := spineGraphOfAdj m adj
    obtain ⟨hnd_o, hval_o, hfull, hpair_o, huniv_in⟩ := ordered_enumSubtrees_spec hTree hcard hm2
    set ordered := bucketSortMasks m (enumSubtrees n m d adj)
    let toSp : Finset (Fin m) → Finset {v // v ∈ spineVertices G.induced} :=
      fun A => A.map ⟨φ.symm, φ.symm.injective⟩
    let f : List Bool → ℕ := fun S =>
      dcValue (G.induced.induce (augSpine G.induced (toSp (maskToFinset m S)) : Set _))
    have haug_wt := augWeight_eq_card_augSpine hTree hcard φ hleafWts_eq
    have hstep_dc : ∀ (table : List (List Bool × ℕ)) (S : List Bool),
        S.length = m → maskToFinset m S ∈ connectedSubtrees T →
        (∀ U : List Bool, U.length = m → maskToFinset m U ∈ connectedSubtrees T →
          U.countP id < S.countP id → tableLookup table U = f U) →
        dpStepDC n m (execLeafWts G) adj table S = (S, f S) :: table := by
      intro table S hS_len hS_conn hprev
      set Sfin := maskToFinset m S
      set Ssp := toSp Sfin
      have hSsp_conn : Ssp ∈ connectedSubtrees (spineTree G.induced) :=
        (connectedSubtrees_iso_iff φ.symm Sfin).mp hS_conn
      have hS_cnt : S.countP id = Sfin.card := countP_id_eq_card_maskToFinset hS_len
      have haug_card : (augSpine G.induced Ssp).card ≤ n := by
        rw [hn_eq]; exact Finset.card_le_univ _
      have hf_le_cap : f S ≤ n * n * n + 1 := by
        have hH_tree : (G.induced.induce (augSpine G.induced Ssp : Set _)).IsTree :=
          isTree_induce_of_connected hTree (augSpine_connected hSsp_conn)
        have h1 : f S ≤ (augSpine G.induced Ssp).card ^ 3 := by
          simpa [f, card_coe_set_finset_cor] using dcValue_le_cube_of_isTree hH_tree
        have h2 : (augSpine G.induced Ssp).card ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left haug_card 3
        have h3 : n ^ 3 = n * n * n := by ring
        omega
      change (S, min (if S.countP id ≤ 1 then
            augWeight m (execLeafWts G) S * (augWeight m (execLeafWts G) S + 1) / 2 - 1
          else
            augWeight m (execLeafWts G) S +
              listMin (n * n * n + 1)
                ((List.range m).flatMap fun u =>
                  if S.getD u false then
                    (List.range m).flatMap fun v =>
                      if S.getD v false && (adj.getD u []).getD v false then
                        [tableLookup table (reachMask m adj S u v u) +
                          tableLookup table (reachMask m adj S u v v)]
                      else []
                  else [])) (n * n * n + 1)) :: table = (S, f S) :: table
      rw [haug_wt S]
      suffices hval_eq : (if S.countP id ≤ 1 then
            (augSpine G.induced Ssp).card * ((augSpine G.induced Ssp).card + 1) / 2 - 1
          else
            (augSpine G.induced Ssp).card +
              listMin (n * n * n + 1)
                ((List.range m).flatMap fun u =>
                  if S.getD u false then
                    (List.range m).flatMap fun v =>
                      if S.getD v false && (adj.getD u []).getD v false then
                        [tableLookup table (reachMask m adj S u v u) +
                          tableLookup table (reachMask m adj S u v v)]
                      else []
                  else [])) = f S by
        rw [hval_eq, min_eq_left hf_le_cap]
      by_cases h1 : S.countP id ≤ 1
      · simp only [h1, ↓reduceIte]
        have hcard1 : Ssp.card = 1 := by
          have hpos := Finset.card_pos.mpr (mem_connectedSubtrees_iff.mp hS_conn).1
          rw [Finset.card_map]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have hstar : IsStar (G.induced.induce (augSpine G.induced Ssp : Set _)) := by
          rw [hx]; exact augSpine_singleton_isStar hTree hcard x
        dsimp only [f]
        rw [dcValue_of_isStar hstar, card_coe_set_finset_cor]
      · simp only [h1, ↓reduceIte]
        have hSsp2 : 2 ≤ Ssp.card := by rw [Finset.card_map]; omega
        dsimp only [f]
        rw [dcValue_augSpine_recurrence hTree hcard hSsp_conn hSsp2]
        refine congrArg ((augSpine G.induced Ssp).card + ·) ?_
        set TS := (spineTree G.induced).induce (Ssp : Set _)
        let _ : Fintype TS.edgeSet := Fintype.ofFinite _
        have hTS_tree : TS.IsTree :=
          isTree_induce_of_connected (spineTree_isTree hTree hcard)
            (mem_connectedSubtrees_iff.mp hSsp_conn).2
        have hne_e : TS.edgeFinset.Nonempty := by
          have hc : TS.edgeFinset.card + 1 = Ssp.card := by
            simpa [card_coe_set_finset_cor Ssp] using hTS_tree.card_edgeFinset
          exact Finset.card_pos.mp (by omega)
        let evalEdge : Sym2 (Ssp : Set _) → ℕ := fun e =>
          have : Fintype (TS.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
          ∑ D : (TS.deleteEdges {e}).ConnectedComponent,
            dcValue (G.induced.induce
              (augSpine G.induced (edgeCompFinset G.induced Ssp e D) : Set _))
        set edgeVals : List ℕ :=
          (List.range m).flatMap fun u =>
            if S.getD u false then
              (List.range m).flatMap fun v =>
                if S.getD v false && (adj.getD u []).getD v false then
                  [tableLookup table (reachMask m adj S u v u) +
                    tableLookup table (reachMask m adj S u v v)]
                else []
            else []
        -- For every directed edge `(u, v)` in `T[Sfin]`, `Su`/`Sv` correspond to the two components
        have hpair_eval : ∀ (u v : Fin m) (hu : u ∈ Sfin) (hv : v ∈ Sfin) (huv : T.Adj u v),
            let hu' : φ.symm u ∈ Ssp := Finset.mem_map.mpr ⟨u, hu, rfl⟩
            let hv' : φ.symm v ∈ Ssp := Finset.mem_map.mpr ⟨v, hv, rfl⟩
            let e : Sym2 (Ssp : Set _) := s(⟨φ.symm u, hu'⟩, ⟨φ.symm v, hv'⟩)
            tableLookup table (reachMask m adj S u.1 v.1 u.1) +
              tableLookup table (reachMask m adj S u.1 v.1 v.1) = evalEdge e := by
          intro u v hu hv huv hu' hv' e
          have he_adj : TS.Adj ⟨φ.symm u, hu'⟩ ⟨φ.symm v, hv'⟩ := φ.symm.map_rel_iff.mpr huv
          let HT := (T.induce (Sfin : Set (Fin m))).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}
          let ψ : HT ≃g TS.deleteEdges {e} :=
            { toFun := fun x => ⟨φ.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y => ⟨φ y.1, by
                rcases Finset.mem_map.mp y.2 with ⟨z, hz, hzy⟩
                have : φ y.1 = z := by rw [← hzy]; exact φ.apply_symm_apply z
                exact this ▸ hz⟩
              left_inv := fun x => Subtype.ext (φ.apply_symm_apply x.1)
              right_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1)
              map_rel_iff' := fun {a b} => by
                simp only [HT, deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.induce_adj, e,
                  Sym2.eq_iff, Equiv.coe_fn_mk, Subtype.mk.injEq]
                have hiff : ∀ (p : (Sfin : Set (Fin m))) (q : Fin m) (hq : q ∈ Sfin),
                    (φ.symm p.1 = φ.symm q) ↔ (p = ⟨q, hq⟩) := fun p q hq =>
                  φ.symm.injective.eq_iff.trans
                    (Subtype.ext_iff (a1 := p) (a2 := ⟨q, hq⟩)).symm
                exact and_congr φ.symm.map_rel_iff
                  (not_congr (or_congr
                    (and_congr (hiff a u hu) (hiff b v hv))
                    (and_congr (hiff a v hv) (hiff b u hu)))) }
          let Du := (TS.deleteEdges {e}).connectedComponentMk ⟨φ.symm u, hu'⟩
          let Dv := (TS.deleteEdges {e}).connectedComponentMk ⟨φ.symm v, hv'⟩
          obtain ⟨hDu_ne_Dv, htwo⟩ := tree_deleteEdge_two_components hTS_tree he_adj
          have hrm_iff : ∀ (st : Fin m) (hst : st ∈ Sfin) (w : Fin m),
              w ∈ maskToFinset m (reachMask m adj S u.1 v.1 st.1) ↔
                ∃ hw : w ∈ Sfin,
                  HT.connectedComponentMk ⟨w, hw⟩ = HT.connectedComponentMk ⟨st, hst⟩ := by
            intro st hst w
            have h := reachMask_eq_component (fu := u.1) (fv := v.1) hadj_iff hst w
            have hH_eq : (T.induce (maskToFinset m S : Set (Fin m))).deleteEdges
                (if h1 : u.1 < m ∧ v.1 < m then
                  if h2 : (⟨u.1, h1.1⟩ : Fin m) ∈ maskToFinset m S ∧
                      (⟨v.1, h1.2⟩ : Fin m) ∈ maskToFinset m S
                  then {s(⟨⟨u.1, h1.1⟩, h2.1⟩, ⟨⟨v.1, h1.2⟩, h2.2⟩)} else ∅ else ∅) = HT := by
              have h1 : u.1 < m ∧ v.1 < m := ⟨u.2, v.2⟩
              have h2 : (⟨u.1, h1.1⟩ : Fin m) ∈ maskToFinset m S ∧
                  (⟨v.1, h1.2⟩ : Fin m) ∈ maskToFinset m S := ⟨hu, hv⟩
              simp only [h1, h2]; rfl
            rw [hH_eq] at h
            exact h
          have hreach_eq : ∀ (st : Fin m) (hst : st ∈ Sfin),
              toSp (maskToFinset m (reachMask m adj S u.1 v.1 st.1)) =
                edgeCompFinset G.induced Ssp e
                  ((TS.deleteEdges {e}).connectedComponentMk
                    ⟨φ.symm st, Finset.mem_map.mpr ⟨st, hst, rfl⟩⟩) := by
            intro st hst
            ext x
            rw [Finset.mem_map, mem_edgeCompFinset_iff]
            constructor
            · rintro ⟨w, hw, rfl⟩
              obtain ⟨hwS, hcomp⟩ := (hrm_iff st hst w).mp hw
              refine ⟨Finset.mem_map.mpr ⟨w, hwS, rfl⟩, ?_⟩
              obtain ⟨q⟩ := ConnectedComponent.exact hcomp
              exact ConnectedComponent.sound ⟨q.map ψ.toHom⟩
            · rintro ⟨hxS, hcomp⟩
              rcases Finset.mem_map.mp hxS with ⟨w, hwS, rfl⟩
              refine ⟨w, (hrm_iff st hst w).mpr ⟨hwS, ?_⟩, rfl⟩
              obtain ⟨q⟩ := ConnectedComponent.exact hcomp
              exact ConnectedComponent.sound
                ⟨(q.map ψ.symm.toHom).copy (Subtype.ext (φ.apply_symm_apply w))
                  (Subtype.ext (φ.apply_symm_apply st))⟩
          have hSu_sp := hreach_eq u hu
          have hSv_sp := hreach_eq v hv
          have hcomp_conn_lt : ∀ (st other : Fin m) (hst : st ∈ Sfin) (hoth : other ∈ Sfin)
              (hdiff : (TS.deleteEdges {e}).connectedComponentMk
                ⟨φ.symm st, Finset.mem_map.mpr ⟨st, hst, rfl⟩⟩ ≠
                (TS.deleteEdges {e}).connectedComponentMk
                ⟨φ.symm other, Finset.mem_map.mpr ⟨other, hoth, rfl⟩⟩),
              let R := reachMask m adj S u.1 v.1 st.1
              R.length = m ∧ maskToFinset m R ∈ connectedSubtrees T ∧
                R.countP id < S.countP id := by
            intro st other hst hoth hdiff R
            have hRlen : R.length = m := reachMask_length m adj S u.1 v.1 st.1
            have hRsub : maskToFinset m R ⊆ Sfin := fun w hw => ((hrm_iff st hst w).mp hw).1
            have hoth_not : other ∉ maskToFinset m R := fun h => by
              have hmem_sp : φ.symm other ∈ toSp (maskToFinset m R) :=
                Finset.mem_map.mpr ⟨other, h, rfl⟩
              rw [hreach_eq st hst, mem_edgeCompFinset_iff] at hmem_sp
              exact hdiff hmem_sp.2.symm
            have hRlt : R.countP id < S.countP id := by
              rw [countP_id_eq_card_maskToFinset hRlen, hS_cnt]
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, fun heq => hoth_not (heq ▸ hoth)⟩)
            have hRconn : maskToFinset m R ∈ connectedSubtrees T := by
              have hst_in : st ∈ maskToFinset m R := (hrm_iff st hst st).mpr ⟨hst, rfl⟩
              refine mem_connectedSubtrees_iff.mpr
                ⟨⟨st, hst_in⟩, { preconnected := fun a b => ?_, nonempty := ⟨⟨st, hst_in⟩⟩ }⟩
              obtain ⟨haS, haC⟩ := (hrm_iff st hst a.1).mp a.2
              obtain ⟨hbS, hbC⟩ := (hrm_iff st hst b.1).mp b.2
              obtain ⟨qa⟩ := ConnectedComponent.exact haC
              obtain ⟨qb⟩ := ConnectedComponent.exact hbC
              have hlift_walk : ∀ {x y : (Sfin : Set (Fin m))}
                  (q : HT.Walk x y) (hx : x.1 ∈ maskToFinset m R),
                  (T.induce (maskToFinset m R : Set (Fin m))).Reachable
                    ⟨x.1, hx⟩ ⟨y.1, (hrm_iff st hst y.1).mpr
                      ⟨y.2, (ConnectedComponent.sound q.reverse.reachable).trans
                        ((hrm_iff st hst x.1).mp hx).2⟩⟩ := by
                intro x y q hxR
                induction q with
                | nil => exact Reachable.refl _
                | @cons x c y hxc q' ih =>
                  have hcR : c.1 ∈ maskToFinset m R :=
                    (hrm_iff st hst c.1).mpr
                      ⟨c.2, (ConnectedComponent.sound hxc.symm.reachable).trans
                        ((hrm_iff st hst x.1).mp hxR).2⟩
                  have hstep : (T.induce (maskToFinset m R : Set (Fin m))).Adj
                      ⟨x.1, hxR⟩ ⟨c.1, hcR⟩ := hxc.1
                  exact hstep.reachable.trans (ih hcR)
              exact (hlift_walk qa a.2).trans (hlift_walk qb b.2).symm
            exact ⟨hRlen, hRconn, hRlt⟩
          obtain ⟨hSu_len, hSu_conn, hSu_lt⟩ := hcomp_conn_lt u v hu hv hDu_ne_Dv
          obtain ⟨hSv_len, hSv_conn, hSv_lt⟩ := hcomp_conn_lt v u hv hu hDu_ne_Dv.symm
          rw [hprev _ hSu_len hSu_conn hSu_lt, hprev _ hSv_len hSv_conn hSv_lt]
          dsimp only [f, evalEdge]
          rw [hSu_sp, hSv_sp]
          let _ : Fintype (TS.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
          have huniv :
              (Finset.univ : Finset (TS.deleteEdges {e}).ConnectedComponent) = {Du, Dv} := by
            ext D; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            exact htwo D
          change dcValue _ + dcValue _ = ∑ D : (TS.deleteEdges {e}).ConnectedComponent, _
          rw [huniv, Finset.sum_pair hDu_ne_Dv]
        have hmem_vals : ∀ k : ℕ, k ∈ edgeVals ↔ ∃ e ∈ TS.edgeFinset, evalEdge e = k := by
          intro k
          simp only [edgeVals, List.mem_flatMap, List.mem_range]
          constructor
          · rintro ⟨u, hu_lt, h1⟩
            split_ifs at h1 with huS
            · rcases List.mem_flatMap.mp h1 with ⟨v, hv_lt, h2⟩
              rw [List.mem_range] at hv_lt
              split_ifs at h2 with hvS
              · rcases Bool.and_eq_true_iff.mp hvS with ⟨hvS', huv_b⟩
                have hk_eq := (List.mem_singleton.mp h2).symm
                have hu_in : (⟨u, hu_lt⟩ : Fin m) ∈ Sfin := mem_maskToFinset_iff.mpr huS
                have hv_in : (⟨v, hv_lt⟩ : Fin m) ∈ Sfin := mem_maskToFinset_iff.mpr hvS'
                have huv_T : T.Adj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩ := (hadj_iff _ _).mp huv_b
                let hu' : φ.symm ⟨u, hu_lt⟩ ∈ Ssp := Finset.mem_map.mpr ⟨_, hu_in, rfl⟩
                let hv' : φ.symm ⟨v, hv_lt⟩ ∈ Ssp := Finset.mem_map.mpr ⟨_, hv_in, rfl⟩
                refine ⟨s(⟨φ.symm ⟨u, hu_lt⟩, hu'⟩, ⟨φ.symm ⟨v, hv_lt⟩, hv'⟩),
                  TS.mem_edgeFinset.mpr (φ.symm.map_rel_iff.mpr huv_T), ?_⟩
                rw [← hpair_eval ⟨u, hu_lt⟩ ⟨v, hv_lt⟩ hu_in hv_in huv_T, hk_eq]
              · simp at h2
            · simp at h1
          · rintro ⟨e, he, rfl⟩
            induction e using Sym2.ind with
            | _ a b =>
              have hab : TS.Adj a b := TS.mem_edgeFinset.mp he
              rcases Finset.mem_map.mp a.2 with ⟨u, hu, hua⟩
              rcases Finset.mem_map.mp b.2 with ⟨v, hv, hvb⟩
              dsimp only [Function.Embedding.coeFn_mk] at hua hvb
              have huv_T : T.Adj u v := φ.symm.map_rel_iff.mp (by rw [hua, hvb]; exact hab)
              refine ⟨u.1, u.2, ?_⟩
              simp only [mem_maskToFinset_iff.mp hu, ↓reduceIte]
              refine List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2, ?_⟩
              have hv_cond : (S.getD v.1 false && (adj.getD u.1 []).getD v.1 false) = true :=
                Bool.and_eq_true_iff.mpr ⟨mem_maskToFinset_iff.mp hv, (hadj_iff u v).mpr huv_T⟩
              simp only [hv_cond, ↓reduceIte, List.mem_singleton]
              have ha_eq : (⟨φ.symm u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩ : (Ssp : Set _)) = a :=
                Subtype.ext hua
              have hb_eq : (⟨φ.symm v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩ : (Ssp : Set _)) = b :=
                Subtype.ext hvb
              rw [hpair_eval u v hu hv huv_T]
              congr 1; rw [ha_eq, hb_eq]
        have hedge_ne : edgeVals ≠ [] := by
          obtain ⟨e₀, he₀⟩ := hne_e
          intro hnil
          have := (hmem_vals (evalEdge e₀)).mpr ⟨e₀, he₀, rfl⟩
          rw [hnil] at this; simp at this
        have hedge_cap : ∀ x ∈ edgeVals, x ≤ n * n * n + 1 := by
          intro x hx
          rcases (hmem_vals x).mp hx with ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : TS.Adj a b := TS.mem_edgeFinset.mp he
            obtain ⟨hDa_ne_Db, htwo⟩ := tree_deleteEdge_two_components hTS_tree hab
            let Da := (TS.deleteEdges {s(a, b)}).connectedComponentMk a
            let Db := (TS.deleteEdges {s(a, b)}).connectedComponentMk b
            dsimp only [evalEdge]
            let _ : Fintype (TS.deleteEdges {s(a, b)}).ConnectedComponent :=
              fintypeConnectedComponent _
            have huniv : (Finset.univ :
                Finset (TS.deleteEdges {s(a, b)}).ConnectedComponent) = {Da, Db} := by
              ext D; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              exact htwo D
            change ∑ D : (TS.deleteEdges {s(a, b)}).ConnectedComponent, _ ≤ _
            rw [huniv, Finset.sum_pair hDa_ne_Db]
            have hdisj_sp : Disjoint (edgeCompFinset G.induced Ssp s(a, b) Da)
                (edgeCompFinset G.induced Ssp s(a, b) Db) := by
              rw [Finset.disjoint_left]; intro z h1 h2
              exact hDa_ne_Db ((mem_edgeCompFinset_iff.mp h1).2.symm.trans
                (mem_edgeCompFinset_iff.mp h2).2)
            have hdisj_aug := augSpine_disjoint hTree hcard hdisj_sp
            have hsub_u : augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Da) ∪
                augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Db) ⊆
                augSpine G.induced Ssp :=
              Finset.union_subset
                (augSpine_mono fun z hz => (mem_edgeCompFinset_iff.mp hz).1)
                (augSpine_mono fun z hz => (mem_edgeCompFinset_iff.mp hz).1)
            have hsum_le_n : (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Da)).card +
                (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Db)).card ≤ n := by
              rw [← Finset.card_union_of_disjoint hdisj_aug]
              exact (Finset.card_le_card hsub_u).trans haug_card
            have hconn_comp : ∀ D : (TS.deleteEdges {s(a, b)}).ConnectedComponent,
                edgeCompFinset G.induced Ssp s(a, b) D ∈
                  connectedSubtrees (spineTree G.induced) := by
              intro D
              obtain ⟨⟨z₀, hz₀⟩⟩ := D.connected_toSimpleGraph.nonempty
              have hz₀_mem : z₀.1 ∈ edgeCompFinset G.induced Ssp s(a, b) D :=
                mem_edgeCompFinset_iff.mpr ⟨z₀.2, hz₀⟩
              refine mem_connectedSubtrees_iff.mpr
                ⟨⟨z₀.1, hz₀_mem⟩, { preconnected := fun x y => ?_, nonempty := ⟨⟨z₀.1, hz₀_mem⟩⟩ }⟩
              obtain ⟨hxS, hxD⟩ := mem_edgeCompFinset_iff.mp x.2
              obtain ⟨hyS, hyD⟩ := mem_edgeCompFinset_iff.mp y.2
              obtain ⟨q⟩ := ConnectedComponent.exact (hxD.trans hyD.symm)
              have hwalk : ∀ {u w : (Ssp : Set _)} (q : (TS.deleteEdges {s(a, b)}).Walk u w)
                  (hu : (TS.deleteEdges {s(a, b)}).connectedComponentMk u = D),
                  ((spineTree G.induced).induce
                    (edgeCompFinset G.induced Ssp s(a, b) D : Set _)).Reachable
                    ⟨u.1, mem_edgeCompFinset_iff.mpr ⟨u.2, hu⟩⟩
                    ⟨w.1, mem_edgeCompFinset_iff.mpr
                      ⟨w.2, (ConnectedComponent.sound q.reachable).symm.trans hu⟩⟩ := by
                intro u w q hu
                induction q with
                | nil => exact Reachable.refl _
                | @cons u c w huc q' ih =>
                  have hc : (TS.deleteEdges {s(a, b)}).connectedComponentMk c = D :=
                    (ConnectedComponent.sound huc.reachable).symm.trans hu
                  have hstep : ((spineTree G.induced).induce
                      (edgeCompFinset G.induced Ssp s(a, b) D : Set _)).Adj
                      ⟨u.1, mem_edgeCompFinset_iff.mpr ⟨u.2, hu⟩⟩
                      ⟨c.1, mem_edgeCompFinset_iff.mpr ⟨c.2, hc⟩⟩ := huc.1
                  exact hstep.reachable.trans (ih hc)
              exact hwalk q hxD
            have h1 := dcValue_le_cube_of_isTree (isTree_induce_of_connected hTree
              (augSpine_connected (hconn_comp Da)))
            have h2 := dcValue_le_cube_of_isTree (isTree_induce_of_connected hTree
              (augSpine_connected (hconn_comp Db)))
            rw [card_coe_set_finset_cor] at h1 h2
            set c1 := (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Da)).card
            set c2 := (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Db)).card
            have hcube : c1 ^ 3 + c2 ^ 3 ≤ (c1 + c2) ^ 3 := by
              have hre : (c1 + c2) ^ 3 = c1 ^ 3 + 3 * c1 ^ 2 * c2 + 3 * c1 * c2 ^ 2 + c2 ^ 3 := by
                ring
              omega
            have hpow : (c1 + c2) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hsum_le_n 3
            have h3 : n ^ 3 = n * n * n := by ring
            have h1' : dcValue (G.induced.induce
                (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Da) : Set _)) ≤ c1 ^ 3 :=
              h1
            have h2' : dcValue (G.induced.induce
                (augSpine G.induced (edgeCompFinset G.induced Ssp s(a, b) Db) : Set _)) ≤ c2 ^ 3 :=
              h2
            exact (Nat.add_le_add h1' h2').trans (by omega)
        rw [listMin_eq_inf' hedge_ne hedge_cap]
        apply le_antisymm
        · refine Finset.le_inf' hne_e _ fun e he =>
            Finset.inf'_le id (List.mem_toFinset.mpr ((hmem_vals (evalEdge e)).mpr ⟨e, he, rfl⟩))
        · refine Finset.le_inf' _ _ fun k hk => ?_
          rcases (hmem_vals k).mp (List.mem_toFinset.mp hk) with ⟨e, he, rfl⟩
          exact Finset.inf'_le evalEdge he
    have hdp := dp_foldl_invariant hstep_dc hnd_o hval_o hfull hpair_o
    change tableLookup (ordered.foldl (dpStepDC n m (execLeafWts G) adj) [])
      (List.replicate m true) = dcValue G.induced
    rw [hdp (List.replicate m true) huniv_in]
    dsimp only [f]
    have hmu : toSp (maskToFinset m (List.replicate m true)) = Finset.univ := toSp_replicate_true φ
    rw [hmu, augSpine_univ hTree hcard]
    exact dcValue_iso (induceUnivIso G.induced)

/-- Exact correctness of `solveBoundedSpineVPT` on every finite tree `G : Cslib.Complexity.Graph`.
-/
theorem solveBoundedSpineVPT_eq {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree) :
    solveBoundedSpineVPT G = vptSum G.induced := by
  classical
  set n := G.distinctVertices.length
  set sp := execSpineVerts G
  set m := sp.length
  set adj := execSpineAdj G
  let d := max 1 (execSpineLeafCount G)
  have hn_eq : n = Fintype.card {v // v ∈ G.vertices} := length_distinctVertices_eq_card G
  change (if n ≤ 2 ∨ m ≤ 1 then
      if n ≤ 1 then n else 2 * n - 1
    else
      tableLookup ((bucketSortMasks m (enumSubtrees n m d adj)).foldl
        (dpStepVPT n m (execLeafWts G) adj) []) (List.replicate m true)) = vptSum G.induced
  by_cases hsmall : n ≤ 2 ∨ m ≤ 1
  · simp only [hsmall, ↓reduceIte]
    by_cases hn1 : n ≤ 1
    · simp only [hn1, ↓reduceIte]
      have hsub : Subsingleton {v // v ∈ G.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨v₀⟩ := hTree.connected.nonempty
      have hstar : IsStar G.induced := isStar_iff.mpr ⟨v₀, by
        ext a b
        simp only [SimpleGraph.starGraph_adj, Subsingleton.elim a b, ne_eq, not_true_eq_false,
          false_and, iff_false]
        exact G.induced.loopless.irrefl b⟩
      rw [vptSum_of_isStar hstar, ← hn_eq]
      have hpos := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    · simp only [hn1, ↓reduceIte]
      have hm_eq : m = (execSpineVerts G).length := rfl
      have hstar : IsStar G.induced :=
        isStar_of_tree_card_two_or_spine_le_one hTree (by omega) (by omega)
      rw [vptSum_of_isStar hstar, ← hn_eq]
  · simp only [hsmall, ↓reduceIte]
    have hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices} := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨φ, hadj_iff, _, hleafWts_eq, _⟩ := spineGraphOfAdj_adj_iff G hTree hcard
    let T := spineGraphOfAdj m adj
    obtain ⟨hnd_o, hval_o, hfull, hpair_o, huniv_in⟩ := ordered_enumSubtrees_spec hTree hcard hm2
    set ordered := bucketSortMasks m (enumSubtrees n m d adj)
    let toSp : Finset (Fin m) → Finset {v // v ∈ spineVertices G.induced} :=
      fun A => A.map ⟨φ.symm, φ.symm.injective⟩
    let f : List Bool → ℕ := fun S =>
      vptSum (G.induced.induce (augSpine G.induced (toSp (maskToFinset m S)) : Set _))
    have haug_wt := augWeight_eq_card_augSpine hTree hcard φ hleafWts_eq
    have hstep_vpt : ∀ (table : List (List Bool × ℕ)) (S : List Bool),
        S.length = m → maskToFinset m S ∈ connectedSubtrees T →
        (∀ U : List Bool, U.length = m → maskToFinset m U ∈ connectedSubtrees T →
          U.countP id < S.countP id → tableLookup table U = f U) →
        dpStepVPT n m (execLeafWts G) adj table S = (S, f S) :: table := by
      intro table S hS_len hS_conn hprev
      set Sfin := maskToFinset m S
      set Ssp := toSp Sfin
      have hSsp_conn : Ssp ∈ connectedSubtrees (spineTree G.induced) :=
        (connectedSubtrees_iso_iff φ.symm Sfin).mp hS_conn
      have hS_cnt : S.countP id = Sfin.card := countP_id_eq_card_maskToFinset hS_len
      have haug_card : (augSpine G.induced Ssp).card ≤ n := by
        rw [hn_eq]; exact Finset.card_le_univ _
      have hf_le_cap : f S ≤ n * n + 1 := by
        have h1 : f S ≤ (augSpine G.induced Ssp).card ^ 2 := by
          simpa [f, card_coe_set_finset_cor] using
            vptSum_le_sq_of_connected (augSpine_connected hSsp_conn)
        have h2 : (augSpine G.induced Ssp).card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left haug_card 2
        have h3 : n ^ 2 = n * n := by ring
        omega
      change (S, min (augWeight m (execLeafWts G) S +
          listMin (n * n + 1)
            ((List.range m).flatMap fun x =>
              if S.getD x false then
                [(execLeafWts G).getD x 0 +
                  (compMasks m adj (eraseMaskBit m S x)).foldl
                    (fun acc C => acc + tableLookup table C) 0]
              else [])) (n * n + 1)) :: table = (S, f S) :: table
      rw [haug_wt S]
      suffices hval_eq : (augSpine G.induced Ssp).card +
          listMin (n * n + 1)
            ((List.range m).flatMap fun x =>
              if S.getD x false then
                [(execLeafWts G).getD x 0 +
                  (compMasks m adj (eraseMaskBit m S x)).foldl
                    (fun acc C => acc + tableLookup table C) 0]
              else []) = f S by
        rw [hval_eq, min_eq_left hf_le_cap]
      dsimp only [f]
      rw [vptSum_augSpine_recurrence hTree hcard hSsp_conn]
      refine congrArg ((augSpine G.induced Ssp).card + ·) ?_
      have hne_sp :
          (Finset.univ : Finset (Ssp : Set {v // v ∈ spineVertices G.induced})).Nonempty := by
        obtain ⟨x, hx⟩ := (mem_connectedSubtrees_iff.mp hSsp_conn).1
        exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
      let evalVert : {x // x ∈ (Ssp : Set {v // v ∈ spineVertices G.induced})} → ℕ := fun x =>
        let TS' := ((spineTree G.induced).induce (Ssp : Set _)).induce ({x}ᶜ : Set _)
        have : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
        spineLeafDeg G.induced x.1 +
          ∑ D : TS'.ConnectedComponent,
            vptSum (G.induced.induce
              (augSpine G.induced (vertexCompFinset G.induced Ssp x D) : Set _))
      set vertVals : List ℕ :=
        (List.range m).flatMap fun x =>
          if S.getD x false then
            [(execLeafWts G).getD x 0 +
              (compMasks m adj (eraseMaskBit m S x)).foldl
                (fun acc C => acc + tableLookup table C) 0]
          else []
      have hvert_eval : ∀ (x : Fin m) (hx : x ∈ Sfin),
          let hx' : φ.symm x ∈ Ssp := Finset.mem_map.mpr ⟨x, hx, rfl⟩
          (execLeafWts G).getD x.1 0 +
            (compMasks m adj (eraseMaskBit m S x.1)).foldl
              (fun acc C => acc + tableLookup table C) 0 =
            evalVert ⟨φ.symm x, hx'⟩ := by
        intro x hx hx'
        rw [hleafWts_eq x]
        dsimp only [evalVert]
        refine congrArg (spineLeafDeg G.induced (φ.symm x) + ·) ?_
        set S' := eraseMaskBit m S x.1
        set HT := T.induce (maskToFinset m S' : Set (Fin m))
        set TS' := ((spineTree G.induced).induce (Ssp : Set _)).induce
          ({(⟨φ.symm x, hx'⟩ : (Ssp : Set _))}ᶜ : Set _)
        let _ : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
        obtain ⟨hnd_c, hval_c, hcov_c⟩ := compMasks_spec hadj_iff S'
        rw [foldl_add_eq_sum _ _ 0 hnd_c, zero_add]
        let ψ : HT ≃g TS' :=
          { toFun := fun y =>
              have hy' := Finset.mem_erase.mp (maskToFinset_eraseMaskBit S x ▸ y.2)
              ⟨⟨φ.symm y.1, Finset.mem_map.mpr ⟨y.1, hy'.2, rfl⟩⟩, fun heq =>
                hy'.1 (φ.symm.injective (congrArg Subtype.val (Set.mem_singleton_iff.mp heq)))⟩
            invFun := fun z =>
              ⟨φ z.1.1, by
                rw [Finset.mem_coe, maskToFinset_eraseMaskBit, Finset.mem_erase]
                rcases Finset.mem_map.mp z.1.2 with ⟨w, hw, hzw⟩
                dsimp only [Function.Embedding.coeFn_mk] at hzw
                have hφ : φ z.1.1 = w := by rw [← hzw]; exact φ.apply_symm_apply w
                refine ⟨fun h => z.2 (Set.mem_singleton_iff.mpr
                  (Subtype.ext (by rw [← hzw, ← hφ, h]))), hφ ▸ hw⟩⟩
            left_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
            right_inv := fun z => Subtype.ext (Subtype.ext (φ.symm_apply_apply z.1.1))
            map_rel_iff' := fun {a b} => φ.symm.map_rel_iff }
        have hC_to_D : ∀ C ∈ compMasks m adj S', ∃ D : TS'.ConnectedComponent,
            toSp (maskToFinset m C) = vertexCompFinset G.induced Ssp ⟨φ.symm x, hx'⟩ D ∧
            tableLookup table C =
              vptSum (G.induced.induce (augSpine G.induced
                (vertexCompFinset G.induced Ssp ⟨φ.symm x, hx'⟩ D) : Set _)) := by
          intro C hC
          obtain ⟨hClen, DH, hDH⟩ := hval_c C hC
          obtain ⟨y₀, hy₀⟩ := DH.connected_toSimpleGraph.nonempty
          let D : TS'.ConnectedComponent := TS'.connectedComponentMk (ψ y₀)
          have hset_eq : toSp (maskToFinset m C) =
              vertexCompFinset G.induced Ssp ⟨φ.symm x, hx'⟩ D := by
            ext z
            rw [Finset.mem_map, mem_vertexCompFinset_iff]
            constructor
            · rintro ⟨w, hwC, rfl⟩
              obtain ⟨hwS', hwDH⟩ := (hDH w).mp hwC
              have hw_er := Finset.mem_erase.mp (maskToFinset_eraseMaskBit S x ▸ hwS')
              refine ⟨Finset.mem_map.mpr ⟨w, hw_er.2, rfl⟩, fun h =>
                hw_er.1 (φ.symm.injective (congrArg Subtype.val (Set.mem_singleton_iff.mp h))), ?_⟩
              obtain ⟨q⟩ := ConnectedComponent.exact (hwDH.trans hy₀.symm)
              exact ConnectedComponent.sound ⟨q.map ψ.toHom⟩
            · rintro ⟨hzS, hzne, hzD⟩
              rcases Finset.mem_map.mp hzS with ⟨w, hwS, rfl⟩
              have hw_ne : w ≠ x := fun h => hzne (Set.mem_singleton_iff.mpr
                (Subtype.ext (congrArg φ.symm h)))
              have hwS' : w ∈ maskToFinset m S' := by
                rw [maskToFinset_eraseMaskBit]; exact Finset.mem_erase.mpr ⟨hw_ne, hwS⟩
              refine ⟨w, (hDH w).mpr ⟨hwS', ?_⟩, rfl⟩
              obtain ⟨q⟩ := ConnectedComponent.exact hzD
              have hq : HT.Reachable ⟨w, hwS'⟩ y₀ :=
                ⟨(q.map ψ.symm.toHom).copy (Subtype.ext (φ.apply_symm_apply w))
                  (ψ.symm_apply_apply y₀)⟩
              exact (ConnectedComponent.sound hq).trans hy₀
          have hC_conn : maskToFinset m C ∈ connectedSubtrees T := by
            have hy₀_in : y₀.1 ∈ maskToFinset m C := (hDH y₀.1).mpr ⟨y₀.2, hy₀⟩
            refine mem_connectedSubtrees_iff.mpr
              ⟨⟨y₀.1, hy₀_in⟩, { preconnected := fun a b => ?_, nonempty := ⟨⟨y₀.1, hy₀_in⟩⟩ }⟩
            obtain ⟨haS', haDH⟩ := (hDH a.1).mp a.2
            obtain ⟨hbS', hbDH⟩ := (hDH b.1).mp b.2
            obtain ⟨q⟩ := ConnectedComponent.exact (haDH.trans hbDH.symm)
            have hwalk : ∀ {u w : (maskToFinset m S' : Set (Fin m))} (q : HT.Walk u w)
                (hu : HT.connectedComponentMk u = DH),
                (T.induce (maskToFinset m C : Set (Fin m))).Reachable
                  ⟨u.1, (hDH u.1).mpr ⟨u.2, hu⟩⟩
                  ⟨w.1, (hDH w.1).mpr
                    ⟨w.2, (ConnectedComponent.sound q.reachable).symm.trans hu⟩⟩ := by
              intro u w q hu
              induction q with
              | nil => exact Reachable.refl _
              | @cons u c w huc q' ih =>
                have hc : HT.connectedComponentMk c = DH :=
                  (ConnectedComponent.sound huc.reachable).symm.trans hu
                have hstep : (T.induce (maskToFinset m C : Set (Fin m))).Adj
                    ⟨u.1, (hDH u.1).mpr ⟨u.2, hu⟩⟩ ⟨c.1, (hDH c.1).mpr ⟨c.2, hc⟩⟩ := huc
                exact hstep.reachable.trans (ih hc)
            exact hwalk q haDH
          have hC_lt : C.countP id < S.countP id := by
            rw [countP_id_eq_card_maskToFinset hClen, hS_cnt]
            have hsub : maskToFinset m C ⊆ Sfin.erase x := fun w hw =>
              maskToFinset_eraseMaskBit S x ▸ ((hDH w).mp hw).1
            exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)
          exact ⟨D, hset_eq, by rw [hprev C hClen hC_conn hC_lt]; dsimp only [f]; rw [hset_eq]⟩
        choose fD hfD_set hfD_val using fun C (hC : C ∈ (compMasks m adj S').toFinset) =>
          hC_to_D C (List.mem_toFinset.mp hC)
        refine Finset.sum_bij (fun C hC => fD C hC) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro C₁ hC₁ C₂ hC₂ heq
          have h1 := hfD_set C₁ hC₁
          have h2 := hfD_set C₂ hC₂
          rw [heq] at h1
          have hfin_eq : maskToFinset m C₁ = maskToFinset m C₂ := by
            have := h1.trans h2.symm
            ext w
            have hiff : φ.symm w ∈ toSp (maskToFinset m C₁) ↔
                φ.symm w ∈ toSp (maskToFinset m C₂) := by rw [this]
            simpa [toSp] using hiff
          have hlen1 := (hval_c C₁ (List.mem_toFinset.mp hC₁)).1
          have hlen2 := (hval_c C₂ (List.mem_toFinset.mp hC₂)).1
          rw [← finsetToMask_maskToFinset hlen1, ← finsetToMask_maskToFinset hlen2, hfin_eq]
        · intro D _
          obtain ⟨z₀, hz₀⟩ := D.connected_toSimpleGraph.nonempty
          let DH : HT.ConnectedComponent := HT.connectedComponentMk (ψ.symm z₀)
          obtain ⟨C, hC, hCDH⟩ := hcov_c DH
          refine ⟨C, List.mem_toFinset.mpr hC, ?_⟩
          have hz₀_in : z₀.1.1 ∈ vertexCompFinset G.induced Ssp ⟨φ.symm x, hx'⟩
              (fD C (List.mem_toFinset.mpr hC)) := by
            rw [← hfD_set C (List.mem_toFinset.mpr hC)]
            refine Finset.mem_map.mpr ⟨(ψ.symm z₀).1, (hCDH _).mpr ⟨(ψ.symm z₀).2, rfl⟩, ?_⟩
            exact φ.symm_apply_apply z₀.1.1
          exact (mem_vertexCompFinset_iff.mp hz₀_in).2.2.symm.trans hz₀
        · intro C hC
          exact hfD_val C hC
      have hmem_vals : ∀ k : ℕ, k ∈ vertVals ↔
          ∃ x : {y // y ∈ (Ssp : Set {v // v ∈ spineVertices G.induced})}, evalVert x = k := by
        intro k
        simp only [vertVals, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨x, hx_lt, h1⟩
          split_ifs at h1 with hxS
          · have hk_eq := (List.mem_singleton.mp h1).symm
            have hx_in : (⟨x, hx_lt⟩ : Fin m) ∈ Sfin := mem_maskToFinset_iff.mpr hxS
            refine ⟨⟨φ.symm ⟨x, hx_lt⟩, Finset.mem_map.mpr ⟨_, hx_in, rfl⟩⟩, ?_⟩
            rw [← hvert_eval ⟨x, hx_lt⟩ hx_in, hk_eq]
          · simp at h1
        · rintro ⟨x, rfl⟩
          rcases Finset.mem_map.mp x.2 with ⟨i, hi, hix⟩
          dsimp only [Function.Embedding.coeFn_mk] at hix
          refine ⟨i.1, i.2, ?_⟩
          simp only [mem_maskToFinset_iff.mp hi, ↓reduceIte, List.mem_singleton]
          rw [hvert_eval i hi]
          congr 1; exact Subtype.ext hix.symm
      have hvert_ne : vertVals ≠ [] := by
        obtain ⟨x₀, _⟩ := hne_sp
        intro hnil
        have := (hmem_vals (evalVert x₀)).mpr ⟨x₀, rfl⟩
        rw [hnil] at this; simp at this
      have hvert_cap : ∀ k ∈ vertVals, k ≤ n * n + 1 := by
        intro k hk
        rcases (hmem_vals k).mp hk with ⟨x, rfl⟩
        dsimp only [evalVert]
        set TS' := ((spineTree G.induced).induce (Ssp : Set _)).induce ({x}ᶜ : Set _)
        let _ : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
        have hcomp_conn : ∀ D : TS'.ConnectedComponent,
            vertexCompFinset G.induced Ssp x D ∈ connectedSubtrees (spineTree G.induced) := by
          intro D
          obtain ⟨⟨z₀, hz₀⟩⟩ := D.connected_toSimpleGraph.nonempty
          have hz₀_mem : z₀.1.1 ∈ vertexCompFinset G.induced Ssp x D :=
            mem_vertexCompFinset_iff.mpr ⟨z₀.1.2, z₀.2, hz₀⟩
          refine mem_connectedSubtrees_iff.mpr
            ⟨⟨z₀.1.1, hz₀_mem⟩, { preconnected := fun a b => ?_, nonempty := ⟨⟨z₀.1.1, hz₀_mem⟩⟩ }⟩
          obtain ⟨haS, ha_ne, haD⟩ := mem_vertexCompFinset_iff.mp a.2
          obtain ⟨hbS, hb_ne, hbD⟩ := mem_vertexCompFinset_iff.mp b.2
          obtain ⟨q⟩ := ConnectedComponent.exact (haD.trans hbD.symm)
          have hwalk : ∀ {u w : ({x}ᶜ : Set (Ssp : Set _))} (q : TS'.Walk u w)
              (hu : TS'.connectedComponentMk u = D),
              ((spineTree G.induced).induce
                (vertexCompFinset G.induced Ssp x D : Set _)).Reachable
                ⟨u.1.1, mem_vertexCompFinset_iff.mpr ⟨u.1.2, u.2, hu⟩⟩
                ⟨w.1.1, mem_vertexCompFinset_iff.mpr
                  ⟨w.1.2, w.2, (ConnectedComponent.sound q.reachable).symm.trans hu⟩⟩ := by
            intro u w q hu
            induction q with
            | nil => exact Reachable.refl _
            | @cons u c w huc q' ih =>
              have hc : TS'.connectedComponentMk c = D :=
                (ConnectedComponent.sound huc.reachable).symm.trans hu
              have hstep : ((spineTree G.induced).induce
                  (vertexCompFinset G.induced Ssp x D : Set _)).Adj
                  ⟨u.1.1, mem_vertexCompFinset_iff.mpr ⟨u.1.2, u.2, hu⟩⟩
                  ⟨c.1.1, mem_vertexCompFinset_iff.mpr ⟨c.1.2, c.2, hc⟩⟩ := huc
              exact hstep.reachable.trans (ih hc)
          exact hwalk q haD
        have hsum_sq : (∑ D : TS'.ConnectedComponent,
            vptSum (G.induced.induce
              (augSpine G.induced (vertexCompFinset G.induced Ssp x D) : Set _))) ≤
            (∑ D : TS'.ConnectedComponent,
              (augSpine G.induced (vertexCompFinset G.induced Ssp x D)).card) ^ 2 := by
          have h1 : (∑ D : TS'.ConnectedComponent,
              vptSum (G.induced.induce
                (augSpine G.induced (vertexCompFinset G.induced Ssp x D) : Set _))) ≤
              ∑ D : TS'.ConnectedComponent,
                (augSpine G.induced (vertexCompFinset G.induced Ssp x D)).card ^ 2 :=
            Finset.sum_le_sum fun D _ => by
              simpa [card_coe_set_finset_cor] using
                vptSum_le_sq_of_connected (augSpine_connected (hcomp_conn D))
          have h2 : ∀ (s : Finset TS'.ConnectedComponent) (g : TS'.ConnectedComponent → ℕ),
              (∑ D ∈ s, g D ^ 2) ≤ (∑ D ∈ s, g D) ^ 2 := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have hre : (g a + ∑ D ∈ t, g D) ^ 2 =
                  g a ^ 2 + 2 * g a * (∑ D ∈ t, g D) + (∑ D ∈ t, g D) ^ 2 := by ring
              omega
          exact h1.trans (h2 _ _)
        have hsum_card : spineLeafDeg G.induced x.1 +
            ∑ D : TS'.ConnectedComponent,
              (augSpine G.induced (vertexCompFinset G.induced Ssp x D)).card ≤ n := by
          have hbi_sub : Finset.univ.biUnion
              (fun D : TS'.ConnectedComponent =>
                augSpine G.induced (vertexCompFinset G.induced Ssp x D)) ⊆
              augSpine G.induced (Ssp.erase x.1) := by
            intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨D, _, hvD⟩
            refine augSpine_mono (fun z hz => ?_) hvD
            obtain ⟨hzS, hzne, _⟩ := mem_vertexCompFinset_iff.mp hz
            exact Finset.mem_erase.mpr
              ⟨fun h => hzne (Set.mem_singleton_iff.mpr (Subtype.ext h)), hzS⟩
          have hcard_bi : (∑ D : TS'.ConnectedComponent,
              (augSpine G.induced (vertexCompFinset G.induced Ssp x D)).card) ≤
              (augSpine G.induced (Ssp.erase x.1)).card := by
            rw [← Finset.card_biUnion (fun D₁ _ D₂ _ hne => by
              refine augSpine_disjoint hTree hcard ?_
              rw [Finset.disjoint_left]; intro z h1 h2
              exact hne ((mem_vertexCompFinset_iff.mp h1).2.2.symm.trans
                (mem_vertexCompFinset_iff.mp h2).2.2))]
            exact Finset.card_le_card hbi_sub
          have hdisj_x : Disjoint (augSpine G.induced {x.1}) (augSpine G.induced (Ssp.erase x.1)) :=
            augSpine_disjoint hTree hcard (by simp)
          have hsub_tot : augSpine G.induced {x.1} ∪ augSpine G.induced (Ssp.erase x.1) ⊆
              augSpine G.induced Ssp :=
            Finset.union_subset (augSpine_mono (Finset.singleton_subset_iff.mpr x.2))
              (augSpine_mono (Finset.erase_subset _ _))
          have hsing : (augSpine G.induced {x.1}).card = 1 + spineLeafDeg G.induced x.1 := by
            rw [card_augSpine_eq_sum hTree hcard, Finset.sum_singleton]
          have htot := (Finset.card_le_card hsub_tot).trans haug_card
          rw [Finset.card_union_of_disjoint hdisj_x, hsing] at htot
          omega
        set a := spineLeafDeg G.induced x.1
        set b := ∑ D : TS'.ConnectedComponent,
          (augSpine G.induced (vertexCompFinset G.induced Ssp x D)).card
        have ha_sq : a ≤ a ^ 2 := by nlinarith
        have hcomb : a + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
        have hpow : (a + b) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsum_card 2
        have h3 : n ^ 2 = n * n := by ring
        change a + _ ≤ n * n + 1
        exact (Nat.add_le_add_left hsum_sq a).trans (by omega)
      rw [listMin_eq_inf' hvert_ne hvert_cap]
      apply le_antisymm
      · refine Finset.le_inf' hne_sp _ fun x _ => ?_
        exact Finset.inf'_le id (List.mem_toFinset.mpr ((hmem_vals (evalVert x)).mpr ⟨x, rfl⟩))
      · refine Finset.le_inf' _ _ fun k hk => ?_
        rcases (hmem_vals k).mp (List.mem_toFinset.mp hk) with ⟨x, rfl⟩
        exact Finset.inf'_le evalVert (Finset.mem_univ x)
    have hdp := dp_foldl_invariant hstep_vpt hnd_o hval_o hfull hpair_o
    change tableLookup (ordered.foldl (dpStepVPT n m (execLeafWts G) adj) [])
      (List.replicate m true) = vptSum G.induced
    rw [hdp (List.replicate m true) huniv_in]
    dsimp only [f]
    have hmu : toSp (maskToFinset m (List.replicate m true)) = Finset.univ := toSp_replicate_true φ
    rw [hmu, augSpine_univ hTree hcard]
    exact vptSum_iso (induceUnivIso G.induced)

end Papers.arxiv_2105_12093
