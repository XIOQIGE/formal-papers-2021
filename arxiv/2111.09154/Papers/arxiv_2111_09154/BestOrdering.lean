module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2111_09154.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Best-Order Communication Time (`arXiv:2111.09154`, Theorem 1 Eq. `eq:gtworstb`)

Proof of the best-ordering half of Theorem 1 (`thm:main`, Eq. `eq:gtworstb`, `main.tex:195-199`,
Appendix `main.tex:357-378`), together with the minimum spanning walk identity (Eq. `eq:minspan`),
spanning-tree reduction, rooted-tree sector decomposition, tree diameter identity
`T_min(T) = 2(n - 1) - diam(T)`, and the star-graph extremal construction (`main.tex:191,378`).

## Main results

- `Papers.arxiv_2111_09154.minCommTime_eq_minSpanningWalkLen`: Eq. `eq:minspan` (`main.tex:361`).
- `Papers.arxiv_2111_09154.exists_spanning_tree`: every connected graph has a spanning tree.
- `Papers.arxiv_2111_09154.isTree_minCommTime_eq`: `T_min(T) = 2 * (|V| - 1) - diam(T)`
  (`main.tex:375`).
- `Papers.arxiv_2111_09154.minCommTime_le_two_mul_sub_four`: `T_min(G) ≤ 2n - 4` for `n ≥ 3`.
- `Papers.arxiv_2111_09154.minCommTime_starGraph`: `T_min(starGraph r) = 2n - 4` (`n ≥ 3`).
- `Papers.arxiv_2111_09154.thm_main_min`: Theorem 1, Eq. `eq:gtworstb` (`main.tex:199`).
-/

public section

namespace Papers.arxiv_2111_09154

open SimpleGraph

/-! ### Walk Distance & Minimum Spanning Walk Identity (Eq. `eq:minspan`) -/

section MinSpanningWalk

variable {V : Type*}

/-- Along any walk `w`, vertices at indices `a ≤ b ≤ w.length` are at distance at most `b - a`. -/
theorem dist_getVert_le {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    G.dist (w.getVert a) (w.getVert b) ≤ b - a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hex : ∀ k : ℕ, a + k ≤ w.length →
      ∃ p : G.Walk (w.getVert a) (w.getVert (a + k)), p.length = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : G.Adj (w.getVert (a + k)) (w.getVert (a + k + 1)) :=
        w.adj_getVert_succ (by omega)
      exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩
  obtain ⟨p, hp⟩ := hex d hb
  calc
    G.dist (w.getVert a) (w.getVert (a + d)) ≤ p.length := SimpleGraph.dist_le p
    _ = d := hp
    _ = a + d - a := by omega

/-- **Eq. `eq:minspan` (`main.tex:361`)**: On any finite connected undirected graph `G`, the
best-order communication time `T_min(G)` equals the minimum edge-length of a spanning walk. -/
theorem minCommTime_eq_minSpanningWalkLen [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    minCommTime G = minSpanningWalkLen G := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  apply le_antisymm
  · -- Direction `≤`: any spanning walk induces an ordering by first-visit index.
    have hex_walk : ∃ (u v : V) (w : G.Walk u v), IsSpanningWalk w := by
      let π := Fintype.equivFin V
      suffices ∀ k : ℕ, (hk : k < Fintype.card V) →
          ∃ w : G.Walk (π.symm ⟨0, hn_pos⟩) (π.symm ⟨k, hk⟩),
            ∀ j : ℕ, (hj : j ≤ k) → π.symm ⟨j, by omega⟩ ∈ w.support by
        obtain ⟨w, hw⟩ := this (Fintype.card V - 1) (by omega)
        refine ⟨_, _, w, (isSpanningWalk_iff w).mpr fun x ↦ ?_⟩
        have h := hw (π x).val (by omega)
        simpa using h
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Walk.nil, fun j hj ↦ by
          have hj0 : j = 0 := by omega
          subst hj0
          simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        obtain ⟨p⟩ := hconn (π.symm ⟨k, by omega⟩) (π.symm ⟨k + 1, hk⟩)
        refine ⟨w.append p, fun j hj ↦ ?_⟩
        rw [Walk.mem_support_append_iff]
        by_cases hjk : j ≤ k
        · exact Or.inl (hw j hjk)
        · have hjeq : j = k + 1 := by omega
          subst hjeq
          exact Or.inr p.end_mem_support
    obtain ⟨u, v, w, hspan, hlen⟩ := exists_spanningWalk_length_eq_minSpanningWalkLen hex_walk
    rw [← hlen]
    have hspan_mem : ∀ x : V, x ∈ w.support := (isSpanningWalk_iff w).mp hspan
    let firstIdx : V → ℕ := fun x ↦ w.support.idxOf x
    have hfirst_lt : ∀ x : V, firstIdx x < w.support.length := fun x ↦
      List.idxOf_lt_length_of_mem (hspan_mem x)
    have hfirst_le : ∀ x : V, firstIdx x ≤ w.length := by
      intro x
      have h := hfirst_lt x
      rw [Walk.length_support] at h
      omega
    have hget_first : ∀ x : V, w.getVert (firstIdx x) = x := by
      intro x
      rw [Walk.getVert_eq_support_getElem w (hfirst_le x)]
      exact List.getElem_idxOf (hfirst_lt x)
    have hfirst_inj : Function.Injective firstIdx := by
      intro x y hxy
      have := congrArg w.getVert hxy
      rwa [hget_first x, hget_first y] at this
    let S : Finset ℕ := Finset.univ.image firstIdx
    have hScard : S.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ hfirst_inj, Finset.card_univ]
    let t : Fin (Fintype.card V) ↪o ℕ := S.orderEmbOfFin hScard
    have ht_mem : ∀ i : Fin (Fintype.card V), t i ∈ S := fun i ↦
      Finset.orderEmbOfFin_mem S hScard i
    have ht_le : ∀ i : Fin (Fintype.card V), t i ≤ w.length := by
      intro i
      obtain ⟨x, _, hxi⟩ := Finset.mem_image.mp (ht_mem i)
      exact hxi ▸ hfirst_le x
    let σ : Fin (Fintype.card V) → V := fun i ↦ w.getVert (t i)
    have hfirst_σ : ∀ i : Fin (Fintype.card V), firstIdx (σ i) = t i := by
      intro i
      obtain ⟨x, _, hxi⟩ := Finset.mem_image.mp (ht_mem i)
      have hσx : σ i = x := by
        change w.getVert (t i) = x
        rw [← hxi, hget_first x]
      rw [hσx, hxi]
    have hσ_inj : Function.Injective σ := by
      intro i j hij
      have h1 : t i = t j := by
        rw [← hfirst_σ i, ← hfirst_σ j, hij]
      exact t.injective h1
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, by simp⟩
    let π : V ≃ Fin (Fintype.card V) := (Equiv.ofBijective σ hσ_bij).symm
    have hπ_symm : ∀ i : Fin (Fintype.card V), π.symm i = w.getVert (t i) := fun _ ↦ rfl
    have hcomm_le : commTime G π ≤ w.length := by
      rw [commTime_eq_sum]
      have hterm : ∀ i : Fin (Fintype.card V - 1),
          G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) ≤
            t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩ := by
        intro i
        rw [hπ_symm, hπ_symm]
        have hlt : t ⟨i.val, by omega⟩ < t ⟨i.val + 1, by omega⟩ :=
          t.strictMono (by simp [Fin.lt_def])
        exact dist_getVert_le w (le_of_lt hlt) (ht_le _)
      have htele : ∀ k : ℕ, (hk : k < Fintype.card V) →
          ∑ i : Fin k, (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩) =
            t ⟨k, hk⟩ - t ⟨0, hn_pos⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]
          have h1 : t ⟨0, hn_pos⟩ ≤ t ⟨k, by omega⟩ := t.monotone (by simp)
          have h2 : t ⟨k, by omega⟩ ≤ t ⟨k + 1, hk⟩ := t.monotone (by simp [Fin.le_def])
          omega
      calc
        ∑ i : Fin (Fintype.card V - 1),
            G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
            ≤ ∑ i : Fin (Fintype.card V - 1),
                (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = t ⟨Fintype.card V - 1, by omega⟩ - t ⟨0, hn_pos⟩ :=
              htele (Fintype.card V - 1) (by omega)
        _ ≤ t ⟨Fintype.card V - 1, by omega⟩ := Nat.sub_le _ _
        _ ≤ w.length := ht_le _
    exact le_trans (minCommTime_le G π) hcomm_le
  · -- Direction `≥`: concatenate shortest paths along an optimal ordering `π`.
    obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime G
    rw [← hπ]
    suffices ∀ k : ℕ, (hk : k < Fintype.card V) →
        ∃ w : G.Walk (π.symm ⟨0, hn_pos⟩) (π.symm ⟨k, hk⟩),
          (∀ j : ℕ, (hj : j ≤ k) → π.symm ⟨j, by omega⟩ ∈ w.support) ∧
          w.length = ∑ i : Fin k,
            G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) by
      obtain ⟨w, hspan, hlen⟩ := this (Fintype.card V - 1) (by omega)
      have hsp : IsSpanningWalk w := (isSpanningWalk_iff w).mpr fun x ↦ by
        have h := hspan (π x).val (by omega)
        simpa using h
      calc
        minSpanningWalkLen G ≤ w.length := minSpanningWalkLen_le hsp
        _ = commTime G π := by rw [commTime_eq_sum]; exact hlen
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Walk.nil, fun j hj ↦ ?_, by simp⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp
    | succ k ih =>
      intro hk
      obtain ⟨w, hw_span, hw_len⟩ := ih (by omega)
      obtain ⟨p, hp_len⟩ :=
        (hconn (π.symm ⟨k, by omega⟩) (π.symm ⟨k + 1, hk⟩)).exists_walk_length_eq_dist
      refine ⟨w.append p, fun j hj ↦ ?_, ?_⟩
      · rw [Walk.mem_support_append_iff]
        by_cases hjk : j ≤ k
        · exact Or.inl (hw_span j hjk)
        · have hjeq : j = k + 1 := by omega
          subst hjeq
          exact Or.inr p.end_mem_support
      · rw [Walk.length_append, hw_len, hp_len, Fin.sum_univ_castSucc]
        simp

/-- Every connected graph admits a spanning tree `T ≤ G`. -/
theorem exists_spanning_tree {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨T, -, hmax⟩ :=
    SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic (G := G) (H := ⊥) bot_le isAcyclic_bot
  refine ⟨T, hmax.prop.1, ?_, hmax.prop.2⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach_of_adj : ∀ {x y : V}, G.Adj x y → T.Reachable x y := by
    intro x y hxy
    by_contra hnr
    let T' : SimpleGraph V := T ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    have hTle : T ≤ T' := le_sup_left
    have hT'le : T' ≤ G := by
      refine sup_le hmax.prop.1 ?_
      intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    have hT'acyc : T'.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
      intro v c hc
      have he_mem : s(x, y) ∈ c.edges := by
        by_contra hnot
        have hcT : ∀ e ∈ c.edges, e ∈ T.edgeSet := by
          intro e he
          have he' : e ∈ T'.edgeSet := c.edges_subset_edgeSet he
          have hmem : e ∈ T.edgeSet ∨ e = s(x, y) ∧ ¬ e.IsDiag := by
            simpa [T', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] using he'
          rcases hmem with h1 | ⟨h2, _⟩
          · exact h1
          · exact (hnot (h2 ▸ he)).elim
        let cT : T.Walk v v := c.transfer T hcT
        have htrail : cT.IsTrail := by
          rw [Walk.isTrail_def, Walk.edges_transfer]
          exact hc.edges_nodup
        have hne : cT ≠ Walk.nil := by
          intro hnil
          have hlen := congrArg Walk.length hnil
          simp only [cT, Walk.length_transfer, Walk.length_nil] at hlen
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at hlen
        have hsupp : cT.support.tail.Nodup := by
          rw [Walk.support_transfer]
          exact hc.support_nodup
        exact hmax.prop.2 cT ⟨⟨htrail, hne⟩, hsupp⟩
      have hdel : T'.deleteEdges {s(x, y)} ≤ T := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rcases hab.1 with hT_ab | hfrom
        · exact hT_ab
        · rw [SimpleGraph.fromEdgeSet_adj] at hfrom
          exact (hab.2 hfrom.1).elim
      have he_in : s(x, y) ∈ T'.edgeSet := Or.inr ⟨rfl, hxy.ne⟩
      have hnot_bridge : ¬ T'.IsBridge s(x, y) := by
        rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he_in]
        intro h
        exact h c hc he_mem
      have hreach_del : (T'.deleteEdges {s(x, y)}).Reachable x y := by
        by_contra hndel
        exact hnot_bridge (SimpleGraph.isBridge_iff.mpr hndel)
      exact hnr (hreach_del.mono hdel)
    have hT'eq : T' ≤ T := hmax.le_of_ge ⟨hT'le, hT'acyc⟩ hTle
    have hadjT : T.Adj x y := hT'eq (Or.inr ⟨rfl, hxy.ne⟩)
    exact hnr hadjT.reachable
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hreach_of_adj hadj).trans ih

end MinSpanningWalk

/-! ### Rooted Tree Sector Cutting -/

section TreeSectorCutting

variable {V : Type*} {T : SimpleGraph V}

/-- Finite sector (subtree) rooted at `v` in the rooted tree `(T, o)`. -/
noncomputable def sectorFinset [Fintype V] (hT : T.IsTree) (o v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x ↦ hT.IsAncestor o v x)

theorem mem_sectorFinset [Fintype V] (hT : T.IsTree) {o v x : V} :
    x ∈ sectorFinset hT o v ↔ hT.IsAncestor o v x := by
  classical
  simp [sectorFinset]

theorem sectorFinset_root [Fintype V] (hT : T.IsTree) (o : V) :
    sectorFinset hT o o = Finset.univ := by
  ext x
  simp [mem_sectorFinset]

private theorem isAncestor_iff_of_isChild (hT : T.IsTree) {o x y v : V}
    (hxy : hT.IsChild o x y) (hv : v ≠ y) :
    hT.IsAncestor o v y ↔ hT.IsAncestor o v x := by
  rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hxy.ne_root,
    hT.isAncestor_treeParent_of_isChild hxy]
  simp [hv]

private theorem existsUnique_sector_flip_of_adj (hT : T.IsTree) (o : V) {x y : V}
    (hadj : T.Adj x y) :
    ∃! v : V, v ≠ o ∧ (hT.IsAncestor o v x ↔ ¬ hT.IsAncestor o v y) := by
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
  · refine ⟨y, ⟨hxy.ne_root, ?_⟩, fun v ⟨_, hflip⟩ ↦ ?_⟩
    · have hx : ¬ hT.IsAncestor o y x := hT.notMem_sector_of_isChild hxy
      simp [hx]
    · by_contra hvy
      have heq := isAncestor_iff_of_isChild hT hxy hvy
      tauto
  · refine ⟨x, ⟨hyx.ne_root, ?_⟩, fun v ⟨_, hflip⟩ ↦ ?_⟩
    · have hy : ¬ hT.IsAncestor o x y := hT.notMem_sector_of_isChild hyx
      simp [hy]
    · by_contra hvx
      have heq := isAncestor_iff_of_isChild hT hyx hvx
      tauto

private theorem mem_support_of_sector_flip (hT : T.IsTree) {o v : V} (hv : v ≠ o)
    {x y : V} (w : T.Walk x y) (hflip : hT.IsAncestor o v x ↔ ¬ hT.IsAncestor o v y) :
    v ∈ w.support ∧ hT.treeParent o v ∈ w.support := by
  induction w with
  | nil => tauto
  | @cons a b c hab q ih =>
    by_cases hbc : hT.IsAncestor o v b ↔ ¬ hT.IsAncestor o v c
    · obtain ⟨h1, h2⟩ := ih hbc
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · have hab_flip : hT.IsAncestor o v a ↔ ¬ hT.IsAncestor o v b := by tauto
      obtain ⟨w₀, _, huniq⟩ := existsUnique_sector_flip_of_adj hT o hab
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hab with hchild | hchild
      · have hvb : v = b := by
          have h1 := huniq v ⟨hv, hab_flip⟩
          have h2 := huniq b ⟨hchild.ne_root, by
            have ha : ¬ hT.IsAncestor o b a := hT.notMem_sector_of_isChild hchild
            simp [ha]⟩
          exact h1.trans h2.symm
        subst hvb
        rw [hT.isAncestor_treeParent_of_isChild hchild]
        exact ⟨List.mem_cons_of_mem a q.start_mem_support, List.mem_cons_self⟩
      · have hva : v = a := by
          have h1 := huniq v ⟨hv, hab_flip⟩
          have h2 := huniq a ⟨hchild.ne_root, by
            have hb : ¬ hT.IsAncestor o a b := hT.notMem_sector_of_isChild hchild
            simp [hb]⟩
          exact h1.trans h2.symm
        subst hva
        rw [hT.isAncestor_treeParent_of_isChild hchild]
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem v q.start_mem_support⟩

/-- Exact tree distance as the number of non-root vertices whose rooted sector separates `x` and
`y`. -/
theorem isTree_dist_eq_card_sector_flip [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (o x y : V) [∀ v z, Decidable (hT.IsAncestor o v z)] :
    T.dist x y =
      ((Finset.univ.erase o).filter
        (fun v ↦ decide (hT.IsAncestor o v x) ≠ decide (hT.IsAncestor o v y))).card := by
  suffices ∀ {x y : V} (p : T.Walk x y), p.IsPath →
      p.length = ((Finset.univ.erase o).filter
        (fun v ↦ decide (hT.IsAncestor o v x) ≠ decide (hT.IsAncestor o v y))).card by
    rw [← hT.uniquePath_length_eq_dist x y]
    exact this (hT.uniquePath x y) (hT.uniquePath_isPath x y)
  intro x y p hp
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have ha_notmem : a ∉ q.support := ((Walk.cons_isPath_iff hab q).mp hp).2
    obtain ⟨v₀, ⟨hv₀_ne, hv₀_flip⟩, huniq⟩ := existsUnique_sector_flip_of_adj hT o hab
    have hv₀_not_q : ¬ (hT.IsAncestor o v₀ b ↔ ¬ hT.IsAncestor o v₀ c) := by
      intro hflip_q
      obtain ⟨h1, h2⟩ := mem_support_of_sector_flip hT hv₀_ne q hflip_q
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hab with hchild | hchild
      · have hvb : v₀ = b := by
          have h := huniq b ⟨hchild.ne_root, by
            have ha : ¬ hT.IsAncestor o b a := hT.notMem_sector_of_isChild hchild
            simp [ha]⟩
          exact h.symm
        subst hvb
        rw [hT.isAncestor_treeParent_of_isChild hchild] at h2
        exact ha_notmem h2
      · have hva : v₀ = a := by
          have h := huniq a ⟨hchild.ne_root, by
            have hb : ¬ hT.IsAncestor o a b := hT.notMem_sector_of_isChild hchild
            simp [hb]⟩
          exact h.symm
        subst hva
        exact ha_notmem h1
    have hset :
        (Finset.univ.erase o).filter
          (fun v ↦ decide (hT.IsAncestor o v a) ≠ decide (hT.IsAncestor o v c)) =
        insert v₀ ((Finset.univ.erase o).filter
          (fun v ↦ decide (hT.IsAncestor o v b) ≠ decide (hT.IsAncestor o v c))) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, ne_eq, decide_eq_decide]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        simp only [true_or, iff_true]
        refine ⟨hv₀_ne, ?_⟩
        tauto
      · simp only [hvv₀, false_or]
        constructor
        · rintro ⟨hvo, hac⟩
          refine ⟨hvo, ?_⟩
          have hnotab : ¬ (hT.IsAncestor o v a ↔ ¬ hT.IsAncestor o v b) :=
            fun hf ↦ hvv₀ (huniq v ⟨hvo, hf⟩)
          tauto
        · rintro ⟨hvo, hbc⟩
          refine ⟨hvo, ?_⟩
          have hnotab : ¬ (hT.IsAncestor o v a ↔ ¬ hT.IsAncestor o v b) :=
            fun hf ↦ hvv₀ (huniq v ⟨hvo, hf⟩)
          tauto
    have hv₀_notmem : v₀ ∉ (Finset.univ.erase o).filter
        (fun v ↦ decide (hT.IsAncestor o v b) ≠ decide (hT.IsAncestor o v c)) := by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        decide_eq_decide, not_and]
      intro _ hbc
      exact hv₀_not_q (by tauto)
    rw [Walk.length_cons, hset, Finset.card_insert_of_notMem hv₀_notmem, ih hq_path]

/-- Double counting on a finite rooted tree: the sum of sector sizes over all non-root vertices
equals the sum of root distances over all vertices. -/
theorem isTree_sum_card_sectorFinset_eq_sum_dist [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (o : V) :
    ∑ v ∈ Finset.univ.erase o, (sectorFinset hT o v).card = ∑ x : V, T.dist o x := by
  classical
  have h1 : ∑ v ∈ Finset.univ.erase o, (sectorFinset hT o v).card =
      ∑ v ∈ Finset.univ.erase o, ∑ x : V, if hT.IsAncestor o v x then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [sectorFinset]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hanc : (Finset.univ.erase o).filter (fun v ↦ hT.IsAncestor o v x) =
      (hT.ancestorFinset o x).erase o := by
    ext v
    simp [Finset.mem_erase, hT.mem_ancestorFinset_iff]
  rw [← Finset.card_filter, hanc, Finset.card_erase_of_mem
    (hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root o x)),
    hT.card_ancestorFinset, SimpleGraph.vertexLength_def]
  omega

/-- Adjacent transitions along a Boolean list. -/
private def boolListTransitions : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a ≠ b then 1 else 0) + boolListTransitions (b :: t)

private theorem boolListTransitions_parity (a : Bool) (t : List Bool) :
    (boolListTransitions (a :: t)) % 2 =
      if a ≠ (a :: t).getLast (List.cons_ne_nil a t) then 1 else 0 := by
  induction t generalizing a with
  | nil => simp [boolListTransitions]
  | cons b l ih =>
    simp only [boolListTransitions, List.getLast_cons (List.cons_ne_nil b l)]
    have h := ih b
    generalize (b :: l).getLast (List.cons_ne_nil b l) = z at h ⊢
    cases a <;> cases b <;> cases z <;> simp at h ⊢ <;> omega

private theorem boolListTransitions_pos_of_mem_ne {a x : Bool} {t : List Bool}
    (hx : x ∈ a :: t) (hne : x ≠ a) : 0 < boolListTransitions (a :: t) := by
  induction t generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx
    exact (hne hx).elim
  | cons b l ih =>
    simp only [boolListTransitions]
    split_ifs with hab
    · omega
    · push Not at hab
      subst hab
      rcases List.mem_cons.mp hx with rfl | hxb
      · exact (hne rfl).elim
      · have hpos := ih hxb hne
        omega

private theorem isTree_sum_boolListTransitions_eq_walk_length [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (o : V) [∀ x z, Decidable (hT.IsAncestor o x z)]
    {u v : V} (w : T.Walk u v) :
    ∑ x ∈ Finset.univ.erase o,
      boolListTransitions (w.support.map (fun z ↦ decide (hT.IsAncestor o x z))) = w.length := by
  induction w with
  | nil =>
    simp [boolListTransitions]
  | @cons a b c hab q ih =>
    have hq_supp : q.support = b :: q.support.tail := by
      cases q <;> rfl
    have hstep : ∀ x ∈ Finset.univ.erase o,
        boolListTransitions ((Walk.cons hab q).support.map (fun z ↦ decide (hT.IsAncestor o x z))) =
          (if decide (hT.IsAncestor o x a) ≠ decide (hT.IsAncestor o x b) then 1 else 0) +
          boolListTransitions (q.support.map (fun z ↦ decide (hT.IsAncestor o x z))) := by
      intro x _
      rw [Walk.support_cons, List.map_cons, hq_supp, List.map_cons, boolListTransitions]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, Walk.length_cons]
    obtain ⟨v₀, ⟨hv₀_ne, hv₀_flip⟩, huniq⟩ := existsUnique_sector_flip_of_adj hT o hab
    have hsum1 :
        ∑ x ∈ Finset.univ.erase o,
          (if decide (hT.IsAncestor o x a) ≠ decide (hT.IsAncestor o x b) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single v₀]
      · simp only [ne_eq, decide_eq_decide]
        have h : ¬ (hT.IsAncestor o v₀ a ↔ hT.IsAncestor o v₀ b) := by tauto
        simp [h]
      · intro x hx hxv₀
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        simp only [ne_eq, decide_eq_decide]
        have hno : ¬ (hT.IsAncestor o x a ↔ ¬ hT.IsAncestor o x b) :=
          fun hf ↦ hxv₀ (huniq x ⟨hx, hf⟩)
        have h : hT.IsAncestor o x a ↔ hT.IsAncestor o x b := by tauto
        simp [h]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_univ v₀⟩)).elim
    omega

end TreeSectorCutting

/-! ### Tree Minimum Spanning Walk Identity and Theorem 1 (`eq:gtworstb`) -/

section BestOrdering

variable {V : Type*}

private theorem isTree_exists_closed_subtree_walk [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∀ x : V, ∃ w : T.Walk x x,
      (∀ y ∈ sectorFinset hT o x, y ∈ w.support) ∧
      w.length = 2 * ((sectorFinset hT o x).card - 1) := by
  classical
  suffices ∀ k : ℕ, ∀ x : V, (sectorFinset hT o x).card = k →
      ∃ w : T.Walk x x,
        (∀ y ∈ sectorFinset hT o x, y ∈ w.support) ∧
        w.length = 2 * (k - 1) from fun x ↦ this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hcard
    let C : Finset V := Finset.univ.filter (fun c ↦ hT.IsChild o x c)
    have hdisj : (C : Set V).PairwiseDisjoint (fun c ↦ sectorFinset hT o c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, C] at hc₁ hc₂
      change Disjoint (sectorFinset hT o c₁) (sectorFinset hT o c₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [mem_sectorFinset] at hy₁ hy₂
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hy₁ hy₂
    have hdecomp : sectorFinset hT o x = insert x (C.biUnion (fun c ↦ sectorFinset hT o c)) := by
      ext y
      simp only [mem_sectorFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, C]
      have h := hT.sector_eq_insert_biUnion_children o x
      have hmem : y ∈ hT.sector o x ↔
          y ∈ insert x (⋃ c ∈ hT.children o x, hT.sector o c) := by rw [h]
      simpa [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_children_iff] using hmem
    have hx_not_biUnion : x ∉ C.biUnion (fun c ↦ sectorFinset hT o c) := by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C,
        mem_sectorFinset, not_exists, not_and]
      intro c hxc
      exact hT.notMem_sector_of_isChild hxc
    have hcard_eq : (sectorFinset hT o x).card =
        1 + ∑ c ∈ C, (sectorFinset hT o c).card := by
      rw [hdecomp, Finset.card_insert_of_notMem hx_not_biUnion, Finset.card_biUnion hdisj]
      omega
    have hchain : ∀ D : Finset V, D ⊆ C →
        ∃ w : T.Walk x x,
          (∀ c ∈ D, ∀ y ∈ sectorFinset hT o c, y ∈ w.support) ∧
          w.length = 2 * ∑ c ∈ D, (sectorFinset hT o c).card := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨Walk.nil, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
      | @insert c D hcD ihD =>
        intro hsub
        have hcC : c ∈ C := hsub (Finset.mem_insert_self c D)
        have hchild : hT.IsChild o x c := (Finset.mem_filter.mp hcC).2
        have hc_lt : (sectorFinset hT o c).card < k := by
          have hle : (sectorFinset hT o c).card ≤ ∑ d ∈ C, (sectorFinset hT o d).card :=
            Finset.single_le_sum (f := fun d ↦ (sectorFinset hT o d).card)
              (fun _ _ ↦ Nat.zero_le _) hcC
          omega
        have hc_pos : 1 ≤ (sectorFinset hT o c).card :=
          Finset.card_pos.mpr ⟨c, (mem_sectorFinset hT).mpr (hT.isAncestor_refl o c)⟩
        obtain ⟨wc, hwc_supp, hwc_len⟩ := ih _ hc_lt c rfl
        obtain ⟨wD, hwD_supp, hwD_len⟩ :=
          ihD (Finset.Subset.trans (Finset.subset_insert c D) hsub)
        let loop : T.Walk x x := (Walk.cons hchild.adj wc).concat hchild.adj.symm
        refine ⟨loop.append wD, fun d hd y hy ↦ ?_, ?_⟩
        · rw [Walk.mem_support_append_iff]
          rcases Finset.mem_insert.mp hd with rfl | hdD
          · left
            rw [Walk.support_concat, List.mem_append]
            exact Or.inl (List.mem_cons_of_mem x (hwc_supp y hy))
          · exact Or.inr (hwD_supp d hdD y hy)
        · rw [Walk.length_append, hwD_len, Finset.sum_insert hcD]
          have hloop_len : loop.length = 2 * (sectorFinset hT o c).card := by
            simp only [loop, Walk.length_concat, Walk.length_cons, hwc_len]
            omega
          rw [hloop_len]
          omega
    obtain ⟨w, hw_supp, hw_len⟩ := hchain C (Finset.Subset.refl C)
    refine ⟨w, fun y hy ↦ ?_, ?_⟩
    · rw [hdecomp, Finset.mem_insert, Finset.mem_biUnion] at hy
      rcases hy with rfl | ⟨c, hcC, hyc⟩
      · exact w.start_mem_support
      · exact hw_supp c hcC y hyc
    · rw [hw_len, ← hcard]
      omega

private theorem isTree_exists_open_subtree_walk [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o v : V) :
    ∀ x : V, hT.IsAncestor o x v →
      ∃ w : T.Walk x v,
        (∀ y ∈ sectorFinset hT o x, y ∈ w.support) ∧
        w.length + T.dist x v = 2 * ((sectorFinset hT o x).card - 1) := by
  classical
  suffices ∀ k : ℕ, ∀ x : V, (sectorFinset hT o x).card = k → hT.IsAncestor o x v →
      ∃ w : T.Walk x v,
        (∀ y ∈ sectorFinset hT o x, y ∈ w.support) ∧
        w.length + T.dist x v = 2 * (k - 1) from fun x hx ↦ this _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hcard hxv
    by_cases hxeq : x = v
    · subst hxeq
      obtain ⟨w, hw_supp, hw_len⟩ := isTree_exists_closed_subtree_walk hT o x
      exact ⟨w, hw_supp, by rw [SimpleGraph.dist_self, add_zero, hw_len, hcard]⟩
    · have hne_vx : v ≠ x := Ne.symm hxeq
      obtain ⟨c₀, ⟨hxc₀, hc₀v⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := x) (v := v)).mp ⟨hxv, hne_vx⟩
      let C : Finset V := Finset.univ.filter (fun c ↦ hT.IsChild o x c)
      have hc₀C : c₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc₀⟩
      have hdisj : (C : Set V).PairwiseDisjoint (fun c ↦ sectorFinset hT o c) := by
        intro c₁ hc₁ c₂ hc₂ hne
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, C] at hc₁ hc₂
        change Disjoint (sectorFinset hT o c₁) (sectorFinset hT o c₂)
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rw [mem_sectorFinset] at hy₁ hy₂
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hy₁ hy₂
      have hdecomp : sectorFinset hT o x = insert x (C.biUnion (fun c ↦ sectorFinset hT o c)) := by
        ext y
        simp only [mem_sectorFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, C]
        have h := hT.sector_eq_insert_biUnion_children o x
        have hmem : y ∈ hT.sector o x ↔
            y ∈ insert x (⋃ c ∈ hT.children o x, hT.sector o c) := by rw [h]
        simpa [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_children_iff] using hmem
      have hx_not_biUnion : x ∉ C.biUnion (fun c ↦ sectorFinset hT o c) := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C,
          mem_sectorFinset, not_exists, not_and]
        intro c hxc
        exact hT.notMem_sector_of_isChild hxc
      have hcard_eq : k = 1 + ∑ c ∈ C, (sectorFinset hT o c).card := by
        rw [← hcard, hdecomp, Finset.card_insert_of_notMem hx_not_biUnion,
          Finset.card_biUnion hdisj]
        omega
      have hother : ∀ D : Finset V, D ⊆ C →
          ∃ w : T.Walk x x,
            (∀ c ∈ D, ∀ y ∈ sectorFinset hT o c, y ∈ w.support) ∧
            w.length = 2 * ∑ c ∈ D, (sectorFinset hT o c).card := by
        intro D
        induction D using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨Walk.nil, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
        | @insert c D hcD ihD =>
          intro hsub
          have hcC : c ∈ C := hsub (Finset.mem_insert_self c D)
          have hchild : hT.IsChild o x c := (Finset.mem_filter.mp hcC).2
          have hc_pos : 1 ≤ (sectorFinset hT o c).card :=
            Finset.card_pos.mpr ⟨c, (mem_sectorFinset hT).mpr (hT.isAncestor_refl o c)⟩
          obtain ⟨wc, hwc_supp, hwc_len⟩ := isTree_exists_closed_subtree_walk hT o c
          obtain ⟨wD, hwD_supp, hwD_len⟩ :=
            ihD (Finset.Subset.trans (Finset.subset_insert c D) hsub)
          let loop : T.Walk x x := (Walk.cons hchild.adj wc).concat hchild.adj.symm
          refine ⟨loop.append wD, fun d hd y hy ↦ ?_, ?_⟩
          · rw [Walk.mem_support_append_iff]
            rcases Finset.mem_insert.mp hd with rfl | hdD
            · left
              rw [Walk.support_concat, List.mem_append]
              exact Or.inl (List.mem_cons_of_mem x (hwc_supp y hy))
            · exact Or.inr (hwD_supp d hdD y hy)
          · rw [Walk.length_append, hwD_len, Finset.sum_insert hcD]
            have hloop_len : loop.length = 2 * (sectorFinset hT o c).card := by
              simp only [loop, Walk.length_concat, Walk.length_cons, hwc_len]
              omega
            rw [hloop_len]
            omega
      obtain ⟨wOther, hwOther_supp, hwOther_len⟩ :=
        hother (C.erase c₀) (Finset.erase_subset c₀ C)
      have hc₀_lt : (sectorFinset hT o c₀).card < k := by
        have hle : (sectorFinset hT o c₀).card ≤ ∑ c ∈ C, (sectorFinset hT o c).card :=
          Finset.single_le_sum (f := fun c ↦ (sectorFinset hT o c).card)
            (fun _ _ ↦ Nat.zero_le _) hc₀C
        omega
      have hc₀_pos : 1 ≤ (sectorFinset hT o c₀).card :=
        Finset.card_pos.mpr ⟨c₀, (mem_sectorFinset hT).mpr (hT.isAncestor_refl o c₀)⟩
      obtain ⟨wc₀, hwc₀_supp, hwc₀_len⟩ := ih _ hc₀_lt c₀ rfl hc₀v
      have hdist_eq : T.dist x v = 1 + T.dist c₀ v := by
        have h1 : T.dist o x + T.dist x v = T.dist o v :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hxv
        have h2 : T.dist o c₀ + T.dist c₀ v = T.dist o v :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hc₀v
        have h3 : T.dist o c₀ = T.dist o x + 1 :=
          (hT.isChild_iff_adj_and_dist_eq.mp hxc₀).2
        omega
      refine ⟨wOther.append (Walk.cons hxc₀.adj wc₀), fun y hy ↦ ?_, ?_⟩
      · rw [Walk.mem_support_append_iff]
        rw [hdecomp, Finset.mem_insert, Finset.mem_biUnion] at hy
        rcases hy with rfl | ⟨c, hcC, hyc⟩
        · exact Or.inl wOther.start_mem_support
        · by_cases hcc₀ : c = c₀
          · subst hcc₀
            exact Or.inr (List.mem_cons_of_mem x (hwc₀_supp y hyc))
          · exact Or.inl (hwOther_supp c (Finset.mem_erase.mpr ⟨hcc₀, hcC⟩) y hyc)
      · rw [Walk.length_append, Walk.length_cons, hwOther_len, hdist_eq]
        have hsum_split : (sectorFinset hT o c₀).card +
            ∑ c ∈ C.erase c₀, (sectorFinset hT o c).card =
            ∑ c ∈ C, (sectorFinset hT o c).card :=
          Finset.add_sum_erase C (fun c ↦ (sectorFinset hT o c).card) hc₀C
        omega

/-- **Tree minimum spanning walk identity (`main.tex:375`)**: for any finite tree `T`,
`T_min(T) = 2 * (|V| - 1) - diam(T)`. -/
theorem isTree_minCommTime_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    minCommTime T = 2 * (Fintype.card V - 1) - T.diam := by
  classical
  have : Nonempty V := hT.connected.nonempty
  rw [minCommTime_eq_minSpanningWalkLen hT.connected]
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := T)
    obtain ⟨w, hw_supp, hw_len⟩ :=
      isTree_exists_open_subtree_walk hT u v u (hT.isAncestor_root u v)
    have hsp : IsSpanningWalk w := (isSpanningWalk_iff w).mpr fun y ↦
      hw_supp y (by rw [sectorFinset_root]; exact Finset.mem_univ y)
    rw [sectorFinset_root, Finset.card_univ, huv] at hw_len
    have hle : minSpanningWalkLen T ≤ w.length := minSpanningWalkLen_le hsp
    omega
  · have hex : ∃ (u v : V) (w : T.Walk u v), IsSpanningWalk w := by
      obtain ⟨u, v, _⟩ := SimpleGraph.exists_dist_eq_diam (G := T)
      obtain ⟨w, hw_supp, _⟩ :=
        isTree_exists_open_subtree_walk hT u v u (hT.isAncestor_root u v)
      exact ⟨u, v, w, (isSpanningWalk_iff w).mpr fun y ↦
        hw_supp y (by rw [sectorFinset_root]; exact Finset.mem_univ y)⟩
    obtain ⟨u, v, w, hspan, hlen⟩ := exists_spanningWalk_length_eq_minSpanningWalkLen hex
    rw [← hlen]
    have hspan_mem : ∀ y : V, y ∈ w.support := (isSpanningWalk_iff w).mp hspan
    have hsum_len := isTree_sum_boolListTransitions_eq_walk_length hT u w
    have hterm : ∀ x ∈ Finset.univ.erase u,
        (if hT.IsAncestor u x v then 1 else 2) ≤
          boolListTransitions (w.support.map (fun z ↦ decide (hT.IsAncestor u x z))) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hxu : x ≠ u := hx.1
      have hhead_list : w.support = u :: w.support.tail := by
        cases w <;> rfl
      have hmap_eq : w.support.map (fun z ↦ decide (hT.IsAncestor u x z)) =
          decide (hT.IsAncestor u x u) ::
            w.support.tail.map (fun z ↦ decide (hT.IsAncestor u x z)) := by
        conv_lhs => rw [hhead_list]
        rfl
      have hstart : decide (hT.IsAncestor u x u) = false := by
        simp [hT.isAncestor_root_iff, hxu]
      have hlast : (decide (hT.IsAncestor u x u) ::
          w.support.tail.map (fun z ↦ decide (hT.IsAncestor u x z))).getLast
            (List.cons_ne_nil _ _) = decide (hT.IsAncestor u x v) := by
        have hl : (w.support.map (fun z ↦ decide (hT.IsAncestor u x z))).getLast
            (by simp) = decide (hT.IsAncestor u x v) := by
          rw [List.getLast_map, Walk.getLast_support]
        calc
          _ = (w.support.map (fun z ↦ decide (hT.IsAncestor u x z))).getLast (by simp) := by
            congr 1
            exact hmap_eq.symm
          _ = decide (hT.IsAncestor u x v) := hl
      have hmem_true : true ∈ decide (hT.IsAncestor u x u) ::
          w.support.tail.map (fun z ↦ decide (hT.IsAncestor u x z)) := by
        rw [← hmap_eq, List.mem_map]
        exact ⟨x, hspan_mem x, by simp⟩
      rw [hmap_eq]
      have hpos := boolListTransitions_pos_of_mem_ne hmem_true (by simp [hstart])
      have hpar := boolListTransitions_parity (decide (hT.IsAncestor u x u))
        (w.support.tail.map (fun z ↦ decide (hT.IsAncestor u x z)))
      rw [hlast, hstart] at hpar
      rw [hstart] at hpos ⊢
      by_cases hxv : hT.IsAncestor u x v
      · simp only [hxv, ↓reduceIte]; omega
      · simp only [hxv, ↓reduceIte]
        simp only [hxv, decide_false, ne_eq, not_true_eq_false, ↓reduceIte] at hpar
        omega
    have hlower : ∑ x ∈ Finset.univ.erase u, (if hT.IsAncestor u x v then 1 else 2) ≤ w.length := by
      rw [← hsum_len]
      exact Finset.sum_le_sum hterm
    have hsum_val :
        ∑ x ∈ Finset.univ.erase u, (if hT.IsAncestor u x v then 1 else 2) + T.dist u v =
          2 * (Fintype.card V - 1) := by
      have hdist_eq : ((Finset.univ.erase u).filter (fun x ↦ hT.IsAncestor u x v)).card =
          T.dist u v := by
        have hset : (Finset.univ.erase u).filter (fun x ↦ hT.IsAncestor u x v) =
            (hT.ancestorFinset u v).erase u := by
          ext x
          simp [Finset.mem_erase, hT.mem_ancestorFinset_iff]
        rw [hset, Finset.card_erase_of_mem (hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root u v)),
          hT.card_ancestorFinset, SimpleGraph.vertexLength_def]
        omega
      have h2 : ∑ x ∈ Finset.univ.erase u, ((if hT.IsAncestor u x v then 1 else 2) +
          (if hT.IsAncestor u x v then 1 else 0)) = 2 * (Fintype.card V - 1) := by
        have heach : ∀ x ∈ Finset.univ.erase u,
            (if hT.IsAncestor u x v then 1 else 2) +
              (if hT.IsAncestor u x v then 1 else 0) = 2 := by
          intro x _
          by_cases h : hT.IsAncestor u x v <;> simp [h]
        rw [Finset.sum_congr rfl heach, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, hdist_eq] at h2
      exact h2
    have hdist_le_diam : T.dist u v ≤ T.diam :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
    omega

/-- Any finite tree on `n ≥ 3` vertices has diameter at least `2` (`main.tex:378`). -/
theorem isTree_two_le_diam [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) : 2 ≤ T.diam := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne0 : T.diam ≠ 0 :=
    (SimpleGraph.connected_iff_diam_ne_zero (G := T)).mp hT.connected
  have hne1 : T.diam ≠ 1 := by
    intro h1
    have htop : T = ⊤ := SimpleGraph.diam_eq_one.mp h1
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
        intro x _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr (hno x hxu)
      have hc := Finset.card_le_card hsub
      have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ] at hc
      omega
    obtain ⟨w, hwu, hwv⟩ := hex_w
    have h1 : T.Adj u v := by rw [htop]; exact huv
    have h2 : T.Adj v w := by rw [htop]; exact hwv.symm
    have h3 : T.Adj w u := by rw [htop]; exact hwu
    let cyc : T.Walk u u := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
    have htrail : cyc.IsTrail := by
      rw [Walk.isTrail_def]
      simp [cyc, huv, hwu]
      tauto
    have hcyc : cyc.IsCycle :=
      ⟨⟨htrail, by simp [cyc]⟩, by simp [cyc, huv.symm, hwv.symm, hwu]⟩
    exact hT.isAcyclic cyc hcyc
  omega

/-- Upper bound of Theorem 1, Eq. `eq:gtworstb`: for any connected undirected graph `G` on `n ≥ 3`
vertices, `T_min(G) ≤ 2n - 4`. -/
theorem minCommTime_le_two_mul_sub_four [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    minCommTime G ≤ 2 * Fintype.card V - 4 := by
  obtain ⟨T, hTG, hT⟩ := exists_spanning_tree hconn
  have hdiam := isTree_two_le_diam hT hcard
  calc
    minCommTime G ≤ minCommTime T := minCommTime_anti hTG hT.connected
    _ = 2 * (Fintype.card V - 1) - T.diam := isTree_minCommTime_eq hT
    _ ≤ 2 * Fintype.card V - 4 := by omega

/-- Exact distance in `starGraph r`: `1` if one endpoint is `r`, `2` between distinct leaves. -/
theorem dist_starGraph_eq [DecidableEq V] (r u v : V) :
    (starGraph r).dist u v =
      if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hrv
  · subst huv; exact SimpleGraph.dist_self
  · rw [SimpleGraph.dist_eq_one_iff_adj]
    exact starGraph_adj.mpr ⟨huv, hrv⟩
  · push Not at hrv
    apply le_antisymm
    · have h1 : (starGraph r).Adj u r := starGraph_adj.mpr ⟨hrv.1, Or.inr rfl⟩
      have h2 : (starGraph r).Adj r v := starGraph_adj.mpr ⟨hrv.2.symm, Or.inl rfl⟩
      exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    · have hne0 : (starGraph r).dist u v ≠ 0 := by
        intro h0
        exact huv ((isTree_starGraph r).connected.dist_eq_zero_iff.mp h0)
      have hne1 : (starGraph r).dist u v ≠ 1 := by
        intro h1
        have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
        rcases (starGraph_adj.mp hadj).2 with rfl | rfl
        · exact hrv.1 rfl
        · exact hrv.2 rfl
      omega

/-- Exact best-order communication time of the star graph `starGraph r` (`n ≥ 3`):
`T_min(starGraph r) = 2n - 4` (`main.tex:191,378`). -/
theorem minCommTime_starGraph [Fintype V] (r : V) (hcard : 3 ≤ Fintype.card V) :
    minCommTime (starGraph r) = 2 * Fintype.card V - 4 := by
  classical
  apply le_antisymm (minCommTime_le_two_mul_sub_four (isTree_starGraph r).connected hcard)
  obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime (starGraph r)
  rw [← hπ, commTime_eq_sum]
  let k : ℕ := (π r).val
  have hlower : ∀ i : Fin (Fintype.card V - 1),
      (if i.val = k ∨ i.val + 1 = k then 1 else 2) ≤
        (starGraph r).dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) := by
    intro i
    rw [dist_starGraph_eq]
    have hne : π.symm ⟨i.val, by omega⟩ ≠ π.symm ⟨i.val + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val (π.symm.injective h)
      simp at hv
    simp only [hne, ↓reduceIte]
    have hiff : (π.symm ⟨i.val, by omega⟩ = r ∨ π.symm ⟨i.val + 1, by omega⟩ = r) ↔
        (i.val = k ∨ i.val + 1 = k) := by
      simp only [Equiv.symm_apply_eq, Fin.ext_iff, k]
    by_cases h : i.val = k ∨ i.val + 1 = k
    · simp only [h, hiff.mpr h, ↓reduceIte, le_refl]
    · simp only [h, hiff, ↓reduceIte, le_refl]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlower i
  let bad : Finset (Fin (Fintype.card V - 1)) :=
    Finset.univ.filter (fun i : Fin (Fintype.card V - 1) ↦ i.val = k ∨ i.val + 1 = k)
  have hbad_card : bad.card ≤ 2 := by
    have hsub : bad.image Fin.val ⊆ {k, k - 1} := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hi.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
    exact le_trans h1 Finset.card_le_two
  have hsum_eq :
      ∑ i : Fin (Fintype.card V - 1), (if i.val = k ∨ i.val + 1 = k then 1 else 2) + bad.card =
        2 * (Fintype.card V - 1) := by
    have h2 : ∑ i : Fin (Fintype.card V - 1),
        ((if i.val = k ∨ i.val + 1 = k then 1 else 2) +
          (if i.val = k ∨ i.val + 1 = k then 1 else 0)) = 2 * (Fintype.card V - 1) := by
      have heach : ∀ i : Fin (Fintype.card V - 1),
          (if i.val = k ∨ i.val + 1 = k then 1 else 2) +
            (if i.val = k ∨ i.val + 1 = k then 1 else 0) = 2 := by
        intro i
        by_cases h : i.val = k ∨ i.val + 1 = k <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ ↦ heach i), Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at h2
    exact h2
  omega

/-- Concrete motivating example (`main.tex:191`, Figure `fig:starcom`): the `7`-node star graph has
`T_min = 2 * 7 - 4 = 10`. -/
theorem minCommTime_starGraph_seven : minCommTime (starGraph (0 : Fin 7)) = 10 := by
  simpa using minCommTime_starGraph (0 : Fin 7) (by decide)

/-- **Theorem 1, Eq. `eq:gtworstb` (`main.tex:195-199`)**: for `n ≥ 3` agents, the maximum
best-order communication time `max_G T_min(G)` over all undirected connected graphs on `n` vertices
is `2n - 4` (attained by the star graph `starGraph 0`). -/
theorem thm_main_min {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t}
      (2 * n - 4) ∧
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t} = 2 * n - 4 := by
  have hmem : 2 * n - 4 ∈
      {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t} := by
    refine ⟨starGraph (⟨0, by omega⟩ : Fin n), (isTree_starGraph _).connected, ?_⟩
    simpa using minCommTime_starGraph (⟨0, by omega⟩ : Fin n) (by simpa using hn)
  have hub : ∀ t ∈ {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t},
      t ≤ 2 * n - 4 := by
    rintro _ ⟨G, hconn, rfl⟩
    simpa using minCommTime_le_two_mul_sub_four hconn (by simpa using hn)
  have hgr : IsGreatest
      {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t} (2 * n - 4) :=
    ⟨hmem, hub⟩
  exact ⟨hgr, hgr.csSup_eq⟩

end BestOrdering

end Papers.arxiv_2111_09154
