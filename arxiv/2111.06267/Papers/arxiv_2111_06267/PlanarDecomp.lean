module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.PlanarSep
public import Papers.arxiv_2111_06267.PlanarSepPoly
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree Decomposition): Bounded-Width Tree Decomposition Constructor

This module implements Reed's balanced-separator algorithm (`buildTD`) converting a bounded-
treewidth graph `G : SimpleGraph (Fin n)` (`G.HasTreewidthLe w`) into a parent-indexed tree
decomposition of width at most `4 * w + 3` (`IsTreeDecompositionOfWidthLe`), proved correct
(`buildTD_spec`) and polynomial-time computable in unary `budget ≥ 3 ^ (3 * w + 3)`
(`computableInPolyTime_buildTD`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Parent-Indexed Trees and Decomposition Criteria -/

section ParentTreeCriteria

/-- Undirected simple graph induced by a parent-pointer array `nodes : List (List Bool × ℕ)`,
where `i ≠ j` are adjacent iff one is the parent of the other. -/
@[expose] def ParentTree.toSimpleGraph (nodes : List (List Bool × ℕ)) :
    SimpleGraph (Fin nodes.length) where
  Adj i j := i ≠ j ∧ (nodes[i].2 = j.val ∨ nodes[j].2 = i.val)
  symm := ⟨by rintro _ _ ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma walk_head_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : ¬ w.Nil) :
    w.edges[0]'(by rw [Walk.length_edges]; exact Walk.not_nil_iff_lt_length.mp hw) = s(u, w.snd) ∧
      w.snd ∈ w.support := by
  cases w with
  | nil => exact absurd Walk.Nil.nil hw
  | cons h p => simp [Walk.snd, Walk.edges, Walk.support]

/-- Any non-empty parent array with `nodes[0].2 = 0` and `∀ i > 0, nodes[i].2 < i`
defines a tree (`SimpleGraph.IsTree`). -/
theorem ParentTree.isTree (nodes : List (List Bool × ℕ)) (hne : 0 < nodes.length)
    (hroot : nodes[0].2 = 0)
    (hlt : ∀ i : Fin nodes.length, 0 < i.val → nodes[i].2 < i.val) :
    (ParentTree.toSimpleGraph nodes).IsTree := by
  let T := ParentTree.toSimpleGraph nodes
  have : Nonempty (Fin nodes.length) := ⟨⟨0, hne⟩⟩
  have hreach0 : ∀ k (hk : k < nodes.length), T.Reachable ⟨0, hne⟩ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact Reachable.refl _
      · have hp : nodes[k].2 < k := hlt ⟨k, hk⟩ hpos
        have hp_len : nodes[k].2 < nodes.length := hp.trans hk
        have hadj : T.Adj ⟨nodes[k].2, hp_len⟩ ⟨k, hk⟩ := by
          dsimp only [T, ParentTree.toSimpleGraph]
          exact ⟨fun h ↦ by have h1 := congrArg Fin.val h; dsimp at h1; omega, Or.inr rfl⟩
        exact (ih _ hp hp_len).trans hadj.reachable
  have hconn : T.Connected := Connected.mk fun u v ↦
    (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  have hacyc : T.IsAcyclic := by
    intro v₀ c hc
    let maxVal := c.support.foldl (fun a (x : Fin nodes.length) ↦ max a x.val) 0
    have hmax_ge : ∀ x ∈ c.support, x.val ≤ maxVal := by
      have hfold : ∀ (l : List (Fin nodes.length)) (init : ℕ),
          init ≤ l.foldl (fun a x ↦ max a x.val) init ∧
            ∀ x ∈ l, x.val ≤ l.foldl (fun a y ↦ max a y.val) init := by
        intro l
        induction l with
        | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
        | cons y t ih =>
          intro init
          have h1 := (ih (max init y.val)).1
          refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (le_max_right _ _) h1
          · exact (ih (max init y.val)).2 x hx'
      exact (hfold c.support 0).2
    have hex_max : ∃ m ∈ c.support, m.val = maxVal := by
      have hfold : ∀ (l : List (Fin nodes.length)) (init : ℕ),
          l.foldl (fun a x ↦ max a x.val) init = init ∨
            ∃ m ∈ l, m.val = l.foldl (fun a x ↦ max a x.val) init := by
        intro l
        induction l with
        | nil => intro init; left; rfl
        | cons y t ih =>
          intro init
          rcases ih (max init y.val) with heq | ⟨m, hm, hmeq⟩
          · rw [List.foldl_cons, heq]
            by_cases h : init ≤ y.val
            · right; exact ⟨y, List.mem_cons_self, by simp [max_eq_right h]⟩
            · left; simp [max_eq_left (Nat.le_of_not_ge h)]
          · right; exact ⟨m, List.mem_cons_of_mem _ hm, hmeq⟩
      rcases hfold c.support 0 with h0 | hok
      · refine ⟨v₀, c.start_mem_support, ?_⟩
        have hle := hmax_ge v₀ c.start_mem_support
        dsimp [maxVal] at hle ⊢
        omega
      · exact hok
    obtain ⟨m, hm_mem, hm_eq⟩ := hex_max
    let c' := c.rotate m hm_mem
    have hc' : c'.IsCycle := hc.rotate hm_mem
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    have hn1 : ¬ c'.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hn_rev : ¬ c'.reverse.Nil :=
      Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_reverse]; omega)
    let u₁ := c'.snd
    let u₂ := c'.reverse.snd
    have hadj1 : T.Adj m u₁ := c'.adj_snd hn1
    have hadj2 : T.Adj m u₂ := c'.reverse.adj_snd hn_rev
    have hw1 := walk_head_edge c' hn1
    have hw2 := walk_head_edge c'.reverse hn_rev
    have hne12 : u₁ ≠ u₂ := by
      have hnd := hc'.isTrail.edges_nodup
      have hlen_e : c'.edges.length = c'.length := Walk.length_edges c'
      have hlt0 : 0 < c'.edges.length := by omega
      have hltL : c'.edges.length - 1 < c'.edges.length := by omega
      have he0 : c'.edges[0] = s(m, u₁) := hw1.1
      have heL : c'.edges[c'.edges.length - 1] = s(m, u₂) := by
        have hrev : c'.edges.reverse = c'.reverse.edges := (Walk.edges_reverse c').symm
        have he_rev0 : c'.reverse.edges[0]'(by rw [Walk.length_edges, Walk.length_reverse]; omega) =
            s(m, u₂) := hw2.1
        have hget := congrArg (fun l ↦ l[0]?) hrev
        rw [List.getElem?_reverse (by omega)] at hget
        simp only [Nat.sub_zero] at hget
        rw [List.getElem?_eq_getElem hltL,
          List.getElem?_eq_getElem (by rw [Walk.length_edges, Walk.length_reverse]; omega)] at hget
        exact (Option.some.inj hget).trans he_rev0
      intro heq
      have hdup := hnd.getElem_inj_iff.mp (he0.trans (by rw [heq, ← heL]))
      omega
    have hu1_mem : u₁ ∈ c.support :=
      (Walk.mem_support_rotate_iff c m hm_mem).mp hw1.2
    have hu2_mem : u₂ ∈ c.support :=
      (Walk.mem_support_rotate_iff c m hm_mem).mp
        (List.mem_reverse.mp (Walk.support_reverse c' ▸ hw2.2))
    have hu1_lt : u₁.val < m.val :=
      Nat.lt_of_le_of_ne ((hmax_ge u₁ hu1_mem).trans hm_eq.symm.le) (Fin.val_ne_of_ne hadj1.ne.symm)
    have hu2_lt : u₂.val < m.val :=
      Nat.lt_of_le_of_ne ((hmax_ge u₂ hu2_mem).trans hm_eq.symm.le) (Fin.val_ne_of_ne hadj2.ne.symm)
    have hpar1 : nodes[m].2 = u₁.val := by
      rcases hadj1.2 with h | h
      · exact h
      · exfalso
        rcases Nat.eq_zero_or_pos u₁.val with hu0 | hup
        · have hzero : nodes[(0 : ℕ)].2 = 0 := hroot
          have : nodes[u₁].2 = 0 := by simp only [Fin.getElem_fin, hu0]; exact hzero
          omega
        · have := hlt u₁ hup; omega
    have hpar2 : nodes[m].2 = u₂.val := by
      rcases hadj2.2 with h | h
      · exact h
      · exfalso
        rcases Nat.eq_zero_or_pos u₂.val with hu0 | hup
        · have hzero : nodes[(0 : ℕ)].2 = 0 := hroot
          have : nodes[u₂].2 = 0 := by simp only [Fin.getElem_fin, hu0]; exact hzero
          omega
        · have := hlt u₂ hup; omega
    exact hne12 (Fin.ext (hpar1.symm.trans hpar2))
  exact ⟨hconn, hacyc⟩

/-- Sufficient conditions on a parent-pointer array `nodes` to form a valid tree decomposition
of width at most `w_out`. -/
theorem ParentTree.isTreeDecompositionOfWidthLe {n w_out : ℕ} (G : SimpleGraph (Fin n))
    (nodes : List (List Bool × ℕ)) (hne : 0 < nodes.length)
    (hroot : nodes[0].2 = 0)
    (hlt : ∀ i : Fin nodes.length, 0 < i.val → nodes[i].2 < i.val)
    (hlen : ∀ i : Fin nodes.length, nodes[i].1.length = n)
    (hwidth : ∀ i : Fin nodes.length, nodes[i].1.count true ≤ w_out + 1)
    (hvert : ∀ v : Fin n, ∃ i : Fin nodes.length, nodes[i].1.getD v.val false = true)
    (hedge : ∀ u v : Fin n, G.Adj u v →
      ∃ i : Fin nodes.length, nodes[i].1.getD u.val false = true ∧
        nodes[i].1.getD v.val false = true)
    (hrun : ∀ (v : Fin n) (j : Fin nodes.length),
      nodes[j].1.getD v.val false = true →
      (∃ i : Fin nodes.length, i.val < j.val ∧ nodes[i].1.getD v.val false = true) →
      (nodes.getD nodes[j].2 ([], 0)).1.getD v.val false = true) :
    G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out := by
  let T := ParentTree.toSimpleGraph nodes
  let X : Fin nodes.length → Set (Fin n) := fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}
  refine isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ParentTree.isTree nodes hne hroot hlt
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hvert v
  · intro u v huv
    exact hedge u v huv
  · intro v ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hreach_min : ∀ (k : ℕ) (hk : k < nodes.length) (hv : v ∈ X ⟨k, hk⟩),
        ∃ (i₀ : Fin nodes.length) (hi₀ : v ∈ X i₀),
          (∀ r : Fin nodes.length, v ∈ X r → i₀.val ≤ r.val) ∧
          (T.induce {i | v ∈ X i}).Reachable ⟨i₀, hi₀⟩ ⟨⟨k, hk⟩, hv⟩ := by
      have hex : ∃ m : Fin nodes.length, v ∈ X m ∧ ∀ r : Fin nodes.length, v ∈ X r →
        m.val ≤ r.val := by
        let s : Finset ℕ := (Finset.range nodes.length).filter
          fun idx ↦ ∃ h : idx < nodes.length, v ∈ X ⟨idx, h⟩
        have hsne : s.Nonempty := by
          obtain ⟨i, hi⟩ := hvert v
          exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, i.isLt, hi⟩⟩
        let m₀ := s.min' hsne
        have hm0 := Finset.mem_filter.mp (Finset.min'_mem s hsne)
        refine ⟨⟨m₀, hm0.2.1⟩, hm0.2.2, fun r hr ↦ Finset.min'_le s r.val
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, r.isLt, hr⟩)⟩
      obtain ⟨i₀, hi₀, hmin⟩ := hex
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hvk
        by_cases hkeq : k = i₀.val
        · have heq : (⟨k, hk⟩ : Fin nodes.length) = i₀ := Fin.ext hkeq
          subst heq
          exact ⟨⟨k, hk⟩, hvk, fun r hr ↦ hmin r hr, Reachable.refl _⟩
        · have hlt_i : i₀.val < k := Nat.lt_of_le_of_ne (hmin ⟨k, hk⟩ hvk) (Ne.symm hkeq)
          have hpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_i
          have hp_lt : nodes[k].2 < k := hlt ⟨k, hk⟩ hpos
          have hp_lk : nodes[k].2 < nodes.length := hp_lt.trans hk
          have hp_mem_raw := hrun v ⟨k, hk⟩ hvk ⟨i₀, hlt_i, hi₀⟩
          have hp_mem : v ∈ X ⟨nodes[k].2, hp_lk⟩ := by
            simpa [X, List.getD_eq_getElem?_getD, hp_lk] using hp_mem_raw
          obtain ⟨i₀', hi₀', hmin', hreach⟩ := ih nodes[k].2 hp_lt hp_lk hp_mem
          have hadj : (T.induce {i | v ∈ X i}).Adj
              ⟨⟨nodes[k].2, hp_lk⟩, hp_mem⟩ ⟨⟨k, hk⟩, hvk⟩ := by
            dsimp only [T, ParentTree.toSimpleGraph]
            exact ⟨fun h ↦ by
              change (⟨nodes[k].2, hp_lk⟩ : Fin nodes.length) = ⟨k, hk⟩ at h
              have h1 := congrArg Fin.val h; dsimp at h1; omega, Or.inr rfl⟩
          have hi₀_eq : i₀' = i₀ := Fin.ext (le_antisymm (hmin' i₀ hi₀) (hmin i₀' hi₀'))
          subst hi₀_eq
          exact ⟨i₀', hi₀', hmin', hreach.trans hadj.reachable⟩
    obtain ⟨i₁, hi₁, hmin₁, hr₁⟩ := hreach_min j₁.val j₁.isLt hj₁
    obtain ⟨i₂, hi₂, hmin₂, hr₂⟩ := hreach_min j₂.val j₂.isLt hj₂
    have heq : (⟨i₁, hi₁⟩ : {i | v ∈ X i}) = ⟨i₂, hi₂⟩ :=
      Subtype.ext (Fin.ext (le_antisymm (hmin₁ i₂ hi₂) (hmin₂ i₁ hi₁)))
    exact hr₁.symm.trans (heq ▸ hr₂)
  · intro i
    refine ⟨Set.toFinite _, ?_⟩
    have hX : {v : Fin n | nodes[i].1.getD v.val false = true} =
        ↑(Finset.univ.filter fun v : Fin n ↦ nodes[i].1.getD v.val false = true) := by
      ext v; simp
    rw [hX, Set.ncard_coe_finset]
    have hbij : (Finset.univ.filter fun v : Fin n ↦ nodes[i].1.getD v.val false = true).card =
        ((List.range n).filter fun k ↦ nodes[i].1.getD k false).length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hv
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨v.isLt, hv.2⟩
      · rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    rw [hbij, ← List.countP_eq_length_filter]
    have hcnt : ((List.range n).countP fun k ↦ nodes[i].1.getD k false) =
        nodes[i].1.count true := by
      rw [← hlen i]
      have hl : ∀ l : List Bool,
          ((List.range l.length).countP fun k ↦ l.getD k false) = l.count true := by
        intro l
        induction l with
        | nil => simp
        | cons b t ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
          have hsub : (List.range t.length).countP
                ((fun k ↦ (b :: t).getD k false) ∘ Nat.succ) =
              (List.range t.length).countP (fun k ↦ t.getD k false) := by
            congr 1
          rw [hsub, ih, List.count_cons]
          cases b <;> simp
      exact hl nodes[i].1
    rw [hcnt]
    exact hwidth i

end ParentTreeCriteria

/-! ### Part 2: Reed's Tree-Centroid Separator and Bounded Triple Search -/

section ReedSeparator

private lemma exists_centroid_bag {n m : ℕ} {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    {X : Fin m → Set (Fin n)} (hTD : G.IsTreeDecomposition T X) (hm : 0 < m)
    (S : Finset (Fin n))
    [∀ t₀ u : Fin m, DecidablePred (fun v : Fin n ↦ v ∉ X t₀ ∧
      ∃ r : Fin m, (∃ p : T.Walk u r, ∀ x ∈ p.support, x ≠ t₀) ∧ v ∈ X r)] :
    ∃ t₀ : Fin m, ∀ u : Fin m, T.Adj t₀ u →
      (S.filter fun v ↦ v ∉ X t₀ ∧
        ∃ r : Fin m, (∃ p : T.Walk u r, ∀ x ∈ p.support, x ≠ t₀) ∧ v ∈ X r).card ≤
          S.card / 2 := by
  classical
  let bVerts (t u : Fin m) : Set (Fin m) :=
    {r : Fin m | ∃ p : T.Walk u r, ∀ x ∈ p.support, x ≠ t}
  let bS (t u : Fin m) : Finset (Fin n) :=
    S.filter fun v ↦ v ∉ X t ∧ ∃ r : Fin m, r ∈ bVerts t u ∧ v ∈ X r
  have hbVerts_disj : ∀ {t u : Fin m}, T.Adj t u → Disjoint (bVerts t u) (bVerts u t) := by
    intro t u hadj
    rw [Set.disjoint_left]
    rintro r ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    let q₁ : T.Walk t r := Walk.cons hadj p₁.toPath.val
    have hne_t : t ∉ p₁.toPath.val.support :=
      fun ht ↦ hp₁ t (Walk.support_toPath_subset_support p₁ ht) rfl
    have hq1_path : q₁.IsPath :=
      (Walk.cons_isPath_iff hadj _).mpr ⟨p₁.toPath.property, hne_t⟩
    have hq2_path : p₂.toPath.val.IsPath := p₂.toPath.property
    have hu_in_q1 : u ∈ q₁.support := by
      simp [q₁, p₁.toPath.val.start_mem_support]
    have hu_not_q2 : u ∉ p₂.toPath.val.support :=
      fun hu ↦ hp₂ u (Walk.support_toPath_subset_support p₂ hu) rfl
    have heq := (hTD.isTree.existsUnique_path t r).unique hq1_path hq2_path
    rw [heq] at hu_in_q1
    exact hu_not_q2 hu_in_q1
  have hbS_disj_edge : ∀ {t u : Fin m}, T.Adj t u → Disjoint (bS t u) (bS u t) := by
    intro t u hadj
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1 hv2
    obtain ⟨r₁, ⟨p₁, hp₁⟩, hr1⟩ := hv1.2.2
    obtain ⟨r₂, hr2_verts, hr2⟩ := hv2.2.2
    obtain ⟨q⟩ := hTD.preconnected_fiber v ⟨r₁, hr1⟩ ⟨r₂, hr2⟩
    let q' : T.Walk r₁ r₂ := q.map ⟨Subtype.val, fun h ↦ h⟩
    have hq'_avoid : ∀ x ∈ q'.support, x ≠ t := by
      intro x hx heq
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨z, _, rfl⟩ := hx
      exact hv1.2.1 (heq ▸ z.2)
    have hr2_in_tu : r₂ ∈ bVerts t u :=
      ⟨p₁.append q', fun x hx ↦ by
        rw [Walk.support_append, List.mem_append] at hx
        rcases hx with h | h
        · exact hp₁ x h
        · exact hq'_avoid x (List.tail_subset _ h)⟩
    exact Set.disjoint_left.mp (hbVerts_disj hadj) hr2_in_tu hr2_verts
  by_contra hno
  push Not at hno
  choose f hf using hno
  have hf2 : ∀ t : Fin m, f (f t) ≠ t := fun t heq ↦ by
    have hadj := (hf t).1
    have hdisj := hbS_disj_edge hadj
    have hle := Finset.card_union_of_disjoint hdisj
    have hsub : bS t (f t) ∪ bS (f t) t ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := hle.symm.trans_le (Finset.card_le_card hsub)
    have h1 : S.card / 2 < (bS t (f t)).card := by convert (hf t).2
    have h2 : S.card / 2 < (bS (f t) t).card := by
      have h2_raw := (hf (f t)).2
      rw [heq] at h2_raw
      convert h2_raw
    omega
  let t₀ : Fin m := ⟨0, hm⟩
  have hwalk : ∀ k : ℕ, ∃ p : T.Walk t₀ (f^[k] t₀),
      p.IsPath ∧ p.length = k ∧
        (k = 0 ∨ p.edges.getLast? = some s(f^[k - 1] t₀, f (f^[k - 1] t₀))) := by
    intro k
    induction k with
    | zero => exact ⟨Walk.nil, Walk.IsPath.nil, rfl, Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨p, hp, hplen, hlast⟩ := ih
      have hadj : T.Adj (f^[k] t₀) (f (f^[k] t₀)) := (hf _).1
      rw [Function.iterate_succ_apply']
      refine ⟨p.concat hadj, ?_, by rw [Walk.length_concat, hplen], Or.inr (by
        rw [Walk.edges_concat, List.concat_eq_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Nat.add_sub_cancel])⟩
      rw [hTD.isTree.isAcyclic.isPath_iff_isChain, Walk.edges_concat, List.concat_eq_append,
        List.isChain_append]
      refine ⟨(hTD.isTree.isAcyclic.isPath_iff_isChain p).mp hp, List.isChain_singleton _, ?_⟩
      intro e he e' he'
      simp only [List.head?_cons, Option.mem_some_iff] at he'
      subst he'
      rcases hlast with rfl | hlast_eq
      · have hpe : p.edges = [] := List.length_eq_zero_iff.mp (p.length_edges.trans hplen)
        rw [hpe] at he; simp at he
      · rw [he, Option.some.injEq] at hlast_eq
        subst hlast_eq
        cases k with
        | zero =>
          have hpe : p.edges = [] := List.length_eq_zero_iff.mp (p.length_edges.trans hplen)
          rw [hpe] at he; simp at he
        | succ k' =>
          have hk1 : f^[k' + 1] t₀ = f (f^[k'] t₀) := Function.iterate_succ_apply' f k' t₀
          intro heq
          rw [hk1, Sym2.eq_iff] at heq
          rcases heq with ⟨hff, _⟩ | ⟨hff, _⟩
          · exact (hf (f^[k'] t₀)).1.ne hff
          · exact hf2 (f^[k'] t₀) hff.symm
  obtain ⟨p, hp, hplen, _⟩ := hwalk m
  have hle := hp.support_nodup.length_le_card
  rw [Walk.length_support, hplen, Fintype.card_fin] at hle
  omega

private lemma partition_pieces {α : Type*} [DecidableEq α] (w : ℕ)
    (pieces : List (Finset α)) (Mset : Finset α)
    (hsmall : ∀ P ∈ pieces, P.card ≤ (3 * w + 3) / 2)
    (hdisj : pieces.Pairwise Disjoint)
    (hunion : pieces.foldl (· ∪ ·) ∅ = Mset)
    (hM_lo : 2 * w + 2 ≤ Mset.card) (hM_hi : Mset.card ≤ 3 * w + 3) :
    ∃ A B : Finset α, A ∪ B = Mset ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card ≤ 2 * w + 2 ∧ B.card ≤ 2 * w + 2 ∧
      (∀ x ∈ A, ∃ P ∈ pieces, x ∈ P ∧ Disjoint P B) ∧ (∀ x ∈ B, ∃ P ∈ pieces, x ∈ P) := by
  classical
  have hmem_foldl : ∀ (l : List (Finset α)) (init : Finset α) (x : α),
      x ∈ l.foldl (· ∪ ·) init ↔ x ∈ init ∨ ∃ P ∈ l, x ∈ P := by
    intro l
    induction l with
    | nil => intro init x; simp
    | cons P t ih =>
      intro init x
      rw [List.foldl_cons, ih]
      simp only [Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨Q, hQ, hxQ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨P, Or.inl rfl, h⟩
        · exact Or.inr ⟨Q, Or.inr hQ, hxQ⟩
      · rintro (h | ⟨Q, rfl | hQ, hxQ⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxQ)
        · exact Or.inr ⟨Q, hQ, hxQ⟩
  have hpiece_sub : ∀ P ∈ pieces, P ⊆ Mset := by
    intro P hP x hx
    rw [← hunion, hmem_foldl]
    exact Or.inr ⟨P, hP, hx⟩
  by_cases hbig : ∃ P ∈ pieces, w + 1 ≤ P.card
  · obtain ⟨P, hP, hP_lo⟩ := hbig
    have hP_hi : P.card ≤ (3 * w + 3) / 2 := hsmall P hP
    refine ⟨P, Mset \ P, Finset.union_sdiff_of_subset (hpiece_sub P hP),
      disjoint_sdiff_self_right, Finset.card_pos.mp (by omega),
      Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (hpiece_sub P hP)]; omega),
      by omega, by rw [Finset.card_sdiff_of_subset (hpiece_sub P hP)]; omega,
      fun x hx ↦ ⟨P, hP, hx, disjoint_sdiff_self_right⟩, fun x hx ↦ ?_⟩
    rw [Finset.mem_sdiff, ← hunion, hmem_foldl] at hx
    rcases hx.1 with hfalse | hok
    · simp at hfalse
    · exact hok
  · push Not at hbig
    have hfind2 : ∀ (l : List (Finset α)) (init : Finset α),
        l.Pairwise Disjoint →
        (∀ P ∈ l, Disjoint init P) →
        (∀ P ∈ l, P.card ≤ w) →
        init.card ≤ w →
        w + 1 ≤ (l.foldl (· ∪ ·) init).card →
        ∃ (L₁ L₂ : List (Finset α)),
          (∀ P ∈ L₁, P ∈ l) ∧ (∀ P ∈ L₂, P ∈ l) ∧
          (∀ P ∈ L₁, Disjoint (L₂.foldl (· ∪ ·) ∅) P) ∧
          w + 1 ≤ (L₁.foldl (· ∪ ·) init).card ∧
          (L₁.foldl (· ∪ ·) init).card ≤ 2 * w ∧
          (L₁.foldl (· ∪ ·) init) ∪ (L₂.foldl (· ∪ ·) ∅) = l.foldl (· ∪ ·) init := by
      intro l
      induction l with
      | nil => intro init _ _ _ hi hg; simp at hg; omega
      | cons P t ih =>
        intro init hpw hdj hP_all hi hg
        rw [List.pairwise_cons] at hpw
        rw [List.foldl_cons] at hg ⊢
        have hP_le := hP_all P List.mem_cons_self
        by_cases hnow : w + 1 ≤ (init ∪ P).card
        · refine ⟨[P], t, fun Q hQ ↦ by simp only [List.mem_singleton] at hQ; simp [hQ],
            fun Q hQ ↦ List.mem_cons_of_mem _ hQ, ?_, ?_, ?_, ?_⟩
          · intro Q hQ
            rcases List.mem_singleton.mp hQ with rfl
            rw [Finset.disjoint_left]
            intro x hx hxP
            rw [hmem_foldl] at hx
            rcases hx with hfalse | ⟨R, hR, hxR⟩
            · simp at hfalse
            · exact Finset.disjoint_left.mp (hpw.1 R hR).symm hxR hxP
          · simpa using hnow
          · simp only [List.foldl_cons, List.foldl_nil]
            exact (Finset.card_union_le _ _).trans (by omega)
          · ext x
            simp only [List.foldl_cons, List.foldl_nil, Finset.mem_union, hmem_foldl,
              Finset.notMem_empty, false_or]
        · have hdj' : ∀ Q ∈ t, Disjoint (init ∪ P) Q := fun Q hQ ↦
            Finset.disjoint_union_left.mpr ⟨hdj Q (List.mem_cons_of_mem _ hQ), hpw.1 Q hQ⟩
          obtain ⟨L₁, L₂, h1, h2, hdj12, hlo, hhi, hun⟩ := ih (init ∪ P) hpw.2 hdj'
            (fun Q hQ ↦ hP_all Q (List.mem_cons_of_mem _ hQ)) (by omega) hg
          refine ⟨P :: L₁, L₂, fun Q hQ ↦ ?_, fun Q hQ ↦ List.mem_cons_of_mem _ (h2 Q hQ),
            fun Q hQ ↦ ?_, hlo, hhi, hun⟩
          · rcases List.mem_cons.mp hQ with rfl | hQ'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (h1 Q hQ')
          · rcases List.mem_cons.mp hQ with rfl | hQ'
            · rw [Finset.disjoint_left]
              intro x hx hxQ
              rw [hmem_foldl] at hx
              rcases hx with hfalse | ⟨R, hR, hxR⟩
              · simp at hfalse
              · exact Finset.disjoint_left.mp (hpw.1 R (h2 R hR)).symm hxR hxQ
            · exact hdj12 Q hQ'
    obtain ⟨L₁, L₂, h1, h2, hdj12, hlo, hhi, hun⟩ :=
      hfind2 pieces ∅ hdisj (fun _ _ ↦ Finset.disjoint_empty_left _)
        (fun P hP ↦ Nat.lt_succ_iff.mp (hbig P hP)) (by simp) (by rw [hunion]; omega)
    rw [hunion] at hun
    let A := L₁.foldl (· ∪ ·) ∅
    let B := L₂.foldl (· ∪ ·) ∅
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [hmem_foldl] at hxA
      rcases hxA with hfalse | ⟨P, hP, hxP⟩
      · simp at hfalse
      · exact Finset.disjoint_left.mp (hdj12 P hP).symm hxP hxB
    have hcard_sum := Finset.card_union_of_disjoint hAB_disj
    rw [hun] at hcard_sum
    have hA_lo' : w + 1 ≤ A.card := hlo
    have hA_hi' : A.card ≤ 2 * w := hhi
    refine ⟨A, B, hun, hAB_disj, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
      by omega, by omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hmem_foldl] at hx
      rcases hx with hfalse | ⟨P, hP, hxP⟩
      · simp at hfalse
      · exact ⟨P, h1 P hP, hxP, (hdj12 P hP).symm⟩
    · rw [hmem_foldl] at hx
      rcases hx with hfalse | ⟨P, hP, hxP⟩
      · simp at hfalse
      · exact ⟨P, h2 P hP, hxP⟩

/-- From `G.HasTreewidthLe w` and `S` disjoint from `W` with `S.card = 3 * w + 3`, there exist
disjoint non-empty `A, B, Srem` partitioning `S` and `Y ⊆ W` separating `A` and `B` in
`G[(W ∪ S) \ (Srem ∪ Y)]` with `A.card ≤ 2 * w + 2`, `B.card ≤ 2 * w + 2`, `Srem.card ≤ w + 1`,
and `Y.card ≤ w + 1 - Srem.card`. -/
theorem exists_balanced_sep_triple_of_hasTreewidthLe {n w : ℕ} {G : SimpleGraph (Fin n)}
    (hTW : G.HasTreewidthLe w) (W S : Finset (Fin n)) (hdisj : Disjoint W S)
    (hScard : S.card = 3 * w + 3) :
    ∃ A B Srem Y : Finset (Fin n),
      A ∪ B ∪ Srem = S ∧ Disjoint A B ∧ Disjoint A Srem ∧ Disjoint B Srem ∧
      A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ 2 * w + 2 ∧ B.card ≤ 2 * w + 2 ∧ Srem.card ≤ w + 1 ∧
      Y ⊆ W ∧ Y.card ≤ w + 1 - Srem.card ∧
      ∀ (u v : Fin n) (hu : u ∈ (W ∪ S) \ (Srem ∪ Y)) (hv : v ∈ (W ∪ S) \ (Srem ∪ Y)),
        u ∈ A → v ∈ B →
        ¬ (G.induce (↑((W ∪ S) \ (Srem ∪ Y)) : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  obtain ⟨m, T, X, hTD, hbags⟩ := hTW
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr ⟨hTD.isTree.connected.nonempty.some⟩
  obtain ⟨t₀, ht₀⟩ := exists_centroid_bag hTD hm S
  let bVerts (u : Fin m) : Set (Fin m) :=
    {r : Fin m | ∃ p : T.Walk u r, ∀ x ∈ p.support, x ≠ t₀}
  let bS (u : Fin m) : Finset (Fin n) :=
    S.filter fun v ↦ v ∉ X t₀ ∧ ∃ r : Fin m, r ∈ bVerts u ∧ v ∈ X r
  have hbVerts_disj : ∀ {u₁ u₂ : Fin m}, T.Adj t₀ u₁ → T.Adj t₀ u₂ → u₁ ≠ u₂ →
      Disjoint (bVerts u₁) (bVerts u₂) := by
    intro u₁ u₂ h1 h2 hne
    rw [Set.disjoint_left]
    rintro r ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    let q₁ : T.Walk t₀ r := Walk.cons h1 p₁.toPath.val
    let q₂ : T.Walk t₀ r := Walk.cons h2 p₂.toPath.val
    have hq1 : q₁.IsPath := (Walk.cons_isPath_iff h1 _).mpr
      ⟨p₁.toPath.property, fun ht ↦ hp₁ t₀ (Walk.support_toPath_subset_support p₁ ht) rfl⟩
    have hq2 : q₂.IsPath := (Walk.cons_isPath_iff h2 _).mpr
      ⟨p₂.toPath.property, fun ht ↦ hp₂ t₀ (Walk.support_toPath_subset_support p₂ ht) rfl⟩
    have heq := (hTD.isTree.existsUnique_path t₀ r).unique hq1 hq2
    have hsnd : q₁.snd = q₂.snd := congrArg Walk.snd heq
    simp only [q₁, q₂, Walk.snd_cons] at hsnd
    exact hne hsnd
  have hbS_disj : ∀ {u₁ u₂ : Fin m}, T.Adj t₀ u₁ → T.Adj t₀ u₂ → u₁ ≠ u₂ →
      Disjoint (bS u₁) (bS u₂) := by
    intro u₁ u₂ h1 h2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1 hv2
    obtain ⟨r₁, ⟨p₁, hp₁⟩, hr1⟩ := hv1.2.2
    obtain ⟨r₂, hr2_v, hr2⟩ := hv2.2.2
    obtain ⟨q⟩ := hTD.preconnected_fiber v ⟨r₁, hr1⟩ ⟨r₂, hr2⟩
    let q' : T.Walk r₁ r₂ := q.map ⟨Subtype.val, fun h ↦ h⟩
    have hq'_avoid : ∀ x ∈ q'.support, x ≠ t₀ := fun x hx heq ↦ by
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨z, _, rfl⟩ := hx
      exact hv1.2.1 (heq ▸ z.2)
    have hr2_in1 : r₂ ∈ bVerts u₁ :=
      ⟨p₁.append q', fun x hx ↦ by
        rw [Walk.support_append, List.mem_append] at hx
        rcases hx with h | h
        · exact hp₁ x h
        · exact hq'_avoid x (List.tail_subset _ h)⟩
    exact Set.disjoint_left.mp (hbVerts_disj h1 h2 hne) hr2_in1 hr2_v
  let Srem : Finset (Fin n) := S.filter fun v ↦ v ∈ X t₀
  let Y : Finset (Fin n) := W.filter fun v ↦ v ∈ X t₀
  have hSremY_disj : Disjoint Srem Y := Finset.disjoint_filter_filter hdisj.symm
  have hSremY_sub : (↑(Srem ∪ Y) : Set (Fin n)) ⊆ X t₀ := by
    intro v hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Srem, Y,
      Finset.mem_filter] at hv
    rcases hv with h | h <;> exact h.2
  have hSY_card : Srem.card + Y.card ≤ w + 1 := by
    rw [← Finset.card_union_of_disjoint hSremY_disj, ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hSremY_sub (hbags t₀).1).trans (hbags t₀).2
  let nbrs := (Finset.univ.filter (T.Adj t₀)).toList
  let pieces := nbrs.map bS
  have hcover_S_sdiff : ∀ v ∈ S \ Srem, ∃ u ∈ nbrs, v ∈ bS u := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_filter] at hv
    have hv_not : v ∉ X t₀ := fun h ↦ hv.2 ⟨hv.1, h⟩
    obtain ⟨r, hr⟩ := hTD.exists_mem_of_vertex v
    have hne_r : t₀ ≠ r := fun h ↦ hv_not (h ▸ hr)
    obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path t₀ r
    cases hp_eq : p with
    | nil => exact absurd rfl hne_r
    | @cons _ u _ htu q =>
      have hq_path := (Walk.cons_isPath_iff htu q).mp (hp_eq ▸ hp)
      have hr_vert : r ∈ bVerts u := ⟨q, fun x hx heq ↦ hq_path.2 (heq ▸ hx)⟩
      exact ⟨u, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu⟩),
        Finset.mem_filter.mpr ⟨hv.1, hv_not, r, hr_vert, hr⟩⟩
  have hmem_foldl : ∀ (l : List (Finset (Fin n))) (init : Finset (Fin n)) (x : Fin n),
      x ∈ l.foldl (· ∪ ·) init ↔ x ∈ init ∨ ∃ P ∈ l, x ∈ P := by
    intro l
    induction l with
    | nil => intro init x; simp
    | cons P t ih =>
      intro init x
      rw [List.foldl_cons, ih]
      simp only [Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨Q, hQ, hxQ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨P, Or.inl rfl, h⟩
        · exact Or.inr ⟨Q, Or.inr hQ, hxQ⟩
      · rintro (h | ⟨Q, rfl | hQ, hxQ⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxQ)
        · exact Or.inr ⟨Q, hQ, hxQ⟩
  have hunion : pieces.foldl (· ∪ ·) ∅ = S \ Srem := by
    ext v
    rw [hmem_foldl]
    constructor
    · rintro (hfalse | ⟨P, hP, hvP⟩)
      · simp at hfalse
      · rw [List.mem_map] at hP
        obtain ⟨u, _, rfl⟩ := hP
        rw [Finset.mem_filter] at hvP
        exact Finset.mem_sdiff.mpr ⟨hvP.1, fun hm ↦ hvP.2.1 (Finset.mem_filter.mp hm).2⟩
    · intro hv
      right
      obtain ⟨u, hu, hvu⟩ := hcover_S_sdiff v hv
      exact ⟨bS u, List.mem_map_of_mem hu, hvu⟩
  have hpw : pieces.Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne ↦ ?_
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hbS_disj hu₁ hu₂ hne
  have hsmall : ∀ P ∈ pieces, P.card ≤ (3 * w + 3) / 2 := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    rw [Finset.mem_toList, Finset.mem_filter] at hu
    simpa [bS, bVerts, hScard] using ht₀ u hu.2
  have hS_sub : Srem ⊆ S := Finset.filter_subset _ _
  have hdiff_lo : 2 * w + 2 ≤ (S \ Srem).card := by
    rw [Finset.card_sdiff_of_subset hS_sub]; omega
  have hdiff_hi : (S \ Srem).card ≤ 3 * w + 3 := by
    rw [Finset.card_sdiff_of_subset hS_sub]; omega
  obtain ⟨A, B, hAB_un, hAB_disj, hAne, hBne, hA_le, hB_le, hA_pcs, hB_pcs⟩ :=
    partition_pieces w pieces (S \ Srem) hsmall hpw hunion hdiff_lo hdiff_hi
  refine ⟨A, B, Srem, Y, ?_, hAB_disj, ?_, ?_, hAne, hBne, hA_le, hB_le, by omega,
    Finset.filter_subset _ _, by omega, ?_⟩
  · rw [hAB_un, Finset.sdiff_union_of_subset hS_sub]
  · rw [Finset.disjoint_left]
    intro x hxA hxR
    have hx : x ∈ S \ Srem := hAB_un ▸ Finset.mem_union_left B hxA
    exact (Finset.mem_sdiff.mp hx).2 hxR
  · rw [Finset.disjoint_left]
    intro x hxB hxR
    have hx : x ∈ S \ Srem := hAB_un ▸ Finset.mem_union_right A hxB
    exact (Finset.mem_sdiff.mp hx).2 hxR
  · intro a b ha hb haA hbB ⟨q⟩
    have hcomp_walk : ∀ {x y : ↑((W ∪ S) \ (Srem ∪ Y))}
        (p : (G.induce (↑((W ∪ S) \ (Srem ∪ Y)) : Set (Fin n))).Walk x y)
        (u : Fin m), T.Adj t₀ u →
        (∃ r ∈ bVerts u, x.val ∈ X r) → (∃ r ∈ bVerts u, y.val ∈ X r) := by
      intro x y p u hadj hx_r
      have hnot_xt0 : ∀ z ∈ (W ∪ S) \ (Srem ∪ Y), z ∉ X t₀ := fun z hz hzx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hz
        rcases hz.1 with hzW | hzS
        · exact hz.2 (Or.inr (Finset.mem_filter.mpr ⟨hzW, hzx⟩))
        · exact hz.2 (Or.inl (Finset.mem_filter.mpr ⟨hzS, hzx⟩))
      induction p with
      | nil => exact hx_r
      | @cons z₀ z₁ z₂ hadj_z p_tail ih =>
        apply ih
        obtain ⟨r₀, hr₀_v, hzr₀⟩ := hx_r
        have hadjG : G.Adj z₀.val z₁.val := hadj_z
        obtain ⟨r₁, hz₀r₁, hz₁r₁⟩ := hTD.exists_bag_of_adj hadjG
        obtain ⟨fibw⟩ := hTD.preconnected_fiber z₀.val ⟨r₀, hzr₀⟩ ⟨r₁, hz₀r₁⟩
        let fw : T.Walk r₀ r₁ := fibw.map ⟨Subtype.val, fun h ↦ h⟩
        have hfw_avoid : ∀ x ∈ fw.support, x ≠ t₀ := fun x hx_s heq ↦ by
          rw [Walk.support_map, List.mem_map] at hx_s
          obtain ⟨z, _, rfl⟩ := hx_s
          exact hnot_xt0 z₀.val z₀.2 (heq ▸ z.2)
        obtain ⟨pw₀, hpw₀⟩ := hr₀_v
        refine ⟨r₁, ⟨pw₀.append fw, fun x hx_s ↦ ?_⟩, hz₁r₁⟩
        rw [Walk.support_append, List.mem_append] at hx_s
        rcases hx_s with h | h
        · exact hpw₀ x h
        · exact hfw_avoid x (List.tail_subset _ h)
    obtain ⟨Pa, hPa, haPa, hPa_disj⟩ := hA_pcs a haA
    rw [List.mem_map] at hPa
    obtain ⟨ua, hua, rfl⟩ := hPa
    rw [Finset.mem_toList, Finset.mem_filter] at hua
    have ha_r := (Finset.mem_filter.mp haPa).2.2
    obtain ⟨r₀, hr₀, har₀⟩ := hcomp_walk q ua hua.2 ha_r
    obtain ⟨Pb, hPb, hbPb⟩ := hB_pcs b hbB
    rw [List.mem_map] at hPb
    obtain ⟨ub, hub, rfl⟩ := hPb
    rw [Finset.mem_toList, Finset.mem_filter] at hub
    have hb_in : b ∈ bS ub := hbPb
    have hb_in_a : b ∈ bS ua := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb_in).1, (Finset.mem_filter.mp hb_in).2.1, r₀, hr₀, har₀⟩
    by_cases heq : ua = ub
    · subst heq
      exact Finset.disjoint_left.mp hPa_disj hbPb hbB
    · exact Finset.disjoint_left.mp (hbS_disj hua.2 hub.2 heq) hb_in_a hb_in

end ReedSeparator

/-! ### Part 2b: Algorithmic Balanced Separator (`findBalancedSep`) -/

section FindBalancedSep

/-- Pointwise Boolean disjunction of two masks truncated/padded to length `n`. -/
@[expose] def maskOr (n : ℕ) (a b : List Bool) : List Bool :=
  (List.range n).map fun i ↦ a.getD i false || b.getD i false

/-- Pointwise Boolean difference `a \ b` of two masks truncated/padded to length `n`. -/
@[expose] def maskDiff (n : ℕ) (a b : List Bool) : List Bool :=
  (List.range n).map fun i ↦ a.getD i false && !b.getD i false

/-- Number of `true` entries in `m` over indices `< n`. -/
@[expose] def maskCount (n : ℕ) (m : List Bool) : ℕ :=
  ((List.range n).filter fun i ↦ m.getD i false).length

/-- Least index `< n` where `m.getD i false = true`, or `n` if none exists. -/
@[expose] def firstTrue (n : ℕ) (m : List Bool) : ℕ :=
  (List.range n).foldl (fun acc i ↦ if acc < n then acc else if m.getD i false then i else acc) n

/-- Set bit `idx` to `true` in a mask of length `n`. -/
@[expose] def maskSetBit (n : ℕ) (m : List Bool) (idx : ℕ) : List Bool :=
  (List.range n).map fun i ↦ m.getD i false || decide (i = idx)

/-- Set bit `idx` to `false` in a mask of length `n`. -/
@[expose] def maskClearBit (n : ℕ) (m : List Bool) (idx : ℕ) : List Bool :=
  (List.range n).map fun i ↦ m.getD i false && !decide (i = idx)

/-- Whether some vertex in mask `c` is adjacent to some vertex in mask `a`. -/
@[expose] def touchesMask (n : ℕ) (adj : List (List Bool)) (c a : List Bool) : Bool :=
  (List.range n).any fun u ↦
    c.getD u false && (List.range n).any fun v ↦ a.getD v false && adjAt adj u v

/-- Extend candidate `(s1, s2)` partitions of `sMask` at index `i`, capped by `budget`. -/
@[expose] def tripleExtendStep (n budget : ℕ) (sMask : List Bool)
    (acc : List (List Bool × List Bool)) (i : ℕ) : List (List Bool × List Bool) :=
  if sMask.getD i false then
    (acc.flatMap fun p ↦ [(maskSetBit n p.1 i, p.2), (p.1, maskSetBit n p.2 i), p]).take budget
  else acc

/-- Enumerate all 3-way partitions `(s1, s2)` of `sMask` (up to `budget` entries). -/
@[expose] def allTriples (n budget : ℕ) (sMask : List Bool) : List (List Bool × List Bool) :=
  let z := List.replicate n false
  (List.range n).foldl (tripleExtendStep n budget sMask) [(z, z)]

/-- Single fold step of `findBalancedSep`. -/
@[expose] def findBalancedSepStep (n w : ℕ) (adj : List (List Bool)) (wMask sMask : List Bool)
    (acc : Option ((List Bool × List Bool) × (List Bool × List Bool)))
    (p : List Bool × List Bool) : Option ((List Bool × List Bool) × (List Bool × List Bool)) :=
  match acc with
  | some _ => acc
  | none =>
    let s1 := p.1
    let s2 := p.2
    let srem := maskDiff n sMask (maskOr n s1 s2)
    let c1 := maskCount n s1
    let c2 := maskCount n s2
    let cr := maskCount n srem
    let disj := (List.range n).all fun i ↦ !(s1.getD i false && s2.getD i false)
    let sub := (List.range n).all fun i ↦
      !(s1.getD i false || s2.getD i false) || sMask.getD i false
    if disj && sub && decide (0 < c1) && decide (c1 ≤ 2 * w + 2) &&
        decide (0 < c2) && decide (c2 ≤ 2 * w + 2) && decide (cr ≤ w + 1) then
      let wSep := maskDiff n (maskOr n wMask sMask) srem
      let res := minVertexSep n adj wSep sMask s1 s2 (w + 1 - cr)
      if res.1 then some ((s1, s2), (srem, res.2)) else none
    else none

/-- Search for a balanced `(A, B, Srem, Y)` separator triple on `(wMask, sMask)`. -/
@[expose] def findBalancedSep (n w : ℕ) (adj : List (List Bool)) (wMask sMask : List Bool)
    (budget : ℕ) : Option ((List Bool × List Bool) × (List Bool × List Bool)) :=
  (allTriples n budget sMask).foldl (findBalancedSepStep n w adj wMask sMask) none

lemma maskOr_length (n : ℕ) (a b : List Bool) : (maskOr n a b).length = n := by
  simp [maskOr]

lemma maskDiff_length (n : ℕ) (a b : List Bool) : (maskDiff n a b).length = n := by
  simp [maskDiff]

lemma maskSetBit_length (n : ℕ) (m : List Bool) (idx : ℕ) : (maskSetBit n m idx).length = n := by
  simp [maskSetBit]

lemma maskClearBit_length (n : ℕ) (m : List Bool) (idx : ℕ) :
    (maskClearBit n m idx).length = n := by
  simp [maskClearBit]

lemma maskOr_getD {n i : ℕ} (a b : List Bool) (hi : i < n) :
    (maskOr n a b).getD i false = (a.getD i false || b.getD i false) := by
  simp [maskOr, List.getD_eq_getElem?_getD, hi]

lemma maskDiff_getD {n i : ℕ} (a b : List Bool) (hi : i < n) :
    (maskDiff n a b).getD i false = (a.getD i false && !b.getD i false) := by
  simp [maskDiff, List.getD_eq_getElem?_getD, hi]

lemma maskSetBit_getD {n i idx : ℕ} (m : List Bool) (hi : i < n) :
    (maskSetBit n m idx).getD i false = (m.getD i false || decide (i = idx)) := by
  simp [maskSetBit, List.getD_eq_getElem?_getD, hi]

lemma maskClearBit_getD {n i idx : ℕ} (m : List Bool) (hi : i < n) :
    (maskClearBit n m idx).getD i false = (m.getD i false && !decide (i = idx)) := by
  simp [maskClearBit, List.getD_eq_getElem?_getD, hi]

lemma maskCount_eq_finset_card (n : ℕ) (m : List Bool) :
    maskCount n m = ((Finset.range n).filter fun i ↦ m.getD i false = true).card := by
  rw [maskCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext i; simp [List.mem_toFinset]

lemma maskCount_eq_fin_card (n : ℕ) (m : List Bool) :
    maskCount n m = (Finset.univ.filter fun v : Fin n ↦ m.getD v.val false = true).card := by
  rw [maskCount_eq_finset_card]
  refine Finset.card_bij (fun i _ ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1⟩)
    (fun i hi ↦ ?_) (fun a _ b _ h ↦ by simpa using congrArg Fin.val h) (fun v hv ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
  · rw [Finset.mem_filter] at hv
    exact ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, hv.2⟩, by simp⟩

lemma maskCount_eq_countP (n : ℕ) (m : List Bool) :
    maskCount n m = (List.range n).countP (fun i ↦ m.getD i false) := by
  rw [maskCount, List.countP_eq_length_filter]

lemma firstTrue_le (n : ℕ) (m : List Bool) : firstTrue n m ≤ n := by
  let f : ℕ → ℕ → ℕ := fun acc i ↦ if acc < n then acc else if m.getD i false then i else acc
  have hinv : ∀ (l : List ℕ) (init : ℕ),
      (∀ x ∈ l, x < n) → init ≤ n → l.foldl f init ≤ n := by
    intro l
    induction l with
    | nil => intro init _ h; exact h
    | cons a t ih =>
      intro init ha hinit
      rw [List.foldl_cons]
      refine ih _ (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)) ?_
      dsimp only [f]
      split_ifs with h1 h2
      · exact h1.le
      · exact (ha a List.mem_cons_self).le
      · exact hinit
  exact hinv _ _ (fun _ h ↦ List.mem_range.mp h) le_rfl

lemma firstTrue_spec {n : ℕ} (m : List Bool) :
    (firstTrue n m < n ↔ ∃ i < n, m.getD i false = true) ∧
    (firstTrue n m < n → m.getD (firstTrue n m) false = true) := by
  let f : ℕ → ℕ → ℕ := fun acc i ↦ if acc < n then acc else if m.getD i false then i else acc
  let Inv : List ℕ → ℕ → Prop := fun seen acc ↦
    acc ≤ n ∧ (acc < n → m.getD acc false = true) ∧
    (acc = n ↔ ∀ i ∈ seen, m.getD i false = false)
  have hbase : Inv [] n :=
    ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _), ⟨fun _ _ h ↦ by simp at h, fun _ ↦ rfl⟩⟩
  have hstep : ∀ seen acc a, a < n → Inv seen acc → Inv (seen ++ [a]) (f acc a) := by
    intro seen acc a ha ⟨hle, htrue, heq⟩
    dsimp only [f]
    by_cases hacc : acc < n
    · simp only [hacc, ↓reduceIte]
      refine ⟨hacc.le, fun _ ↦ htrue hacc, ⟨fun h ↦ absurd h hacc.ne, fun hfalse ↦ ?_⟩⟩
      exfalso
      have hall : ∀ i ∈ seen, m.getD i false = false := fun i hi ↦
        hfalse i (List.mem_append_left _ hi)
      have := heq.mpr hall
      omega
    · simp only [hacc, ↓reduceIte]
      have hacc_eq : acc = n := le_antisymm hle (not_lt.mp hacc)
      have hseen_false : ∀ i ∈ seen, m.getD i false = false := heq.mp hacc_eq
      by_cases hma : m.getD a false = true
      · simp only [hma, ↓reduceIte]
        refine ⟨ha.le, fun _ ↦ hma, ⟨fun h ↦ absurd h ha.ne, fun hfalse ↦ ?_⟩⟩
        have := hfalse a (by simp)
        rw [hma] at this; contradiction
      · have hmaf : m.getD a false = false := Bool.eq_false_of_not_eq_true hma
        simp only [hma, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hle, fun h ↦ absurd h hacc, ⟨fun _ i hi ↦ ?_, fun _ ↦ hacc_eq⟩⟩
        rw [List.mem_append, List.mem_singleton] at hi
        rcases hi with hs | rfl
        · exact hseen_false i hs
        · exact hmaf
  have hfold : ∀ (l seen : List ℕ) (acc : ℕ),
      (∀ x ∈ l, x < n) → Inv seen acc → Inv (seen ++ l) (l.foldl f acc) := by
    intro l
    induction l with
    | nil => intro seen acc _ hi; simpa using hi
    | cons a t ih =>
      intro seen acc ha hi
      rw [List.foldl_cons]
      have ha' := hstep seen acc a (ha a List.mem_cons_self) hi
      simpa [List.append_assoc] using ih (seen ++ [a]) (f acc a)
        (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)) ha'
  have hfin := hfold (List.range n) [] n (fun _ h ↦ List.mem_range.mp h) hbase
  simp only [List.nil_append] at hfin
  refine ⟨⟨fun hlt ↦ ⟨firstTrue n m, hlt, hfin.2.1 hlt⟩, fun ⟨i, hi, hmi⟩ ↦ ?_⟩, hfin.2.1⟩
  refine lt_of_le_of_ne hfin.1 fun heq ↦ ?_
  have := hfin.2.2.mp heq i (List.mem_range.mpr hi)
  rw [hmi] at this; contradiction

lemma touchesMask_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (c a : List Bool) :
    touchesMask n adj c a = true ↔
      ∃ u v : Fin n, c.getD u.val false = true ∧ a.getD v.val false = true ∧ G.Adj u v := by
  simp only [touchesMask, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, hcu, v, hv, hav, huv⟩
    have h := hadj ⟨u, hu⟩ ⟨v, hv⟩
    change adjAt adj u v = decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) at h
    rw [huv] at h
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hcu, hav, of_decide_eq_true h.symm⟩
  · rintro ⟨u, v, hcu, hav, huv⟩
    have h := hadj u v
    exact ⟨u.val, u.isLt, hcu, v.val, v.isLt, hav, by simpa [h]⟩

private lemma foldl_tripleExtendStep_complete {n budget : ℕ} (sMask : List Bool)
    (A B : Finset (Fin n)) (hA_sub : ∀ v ∈ A, sMask.getD v.val false = true)
    (hB_sub : ∀ v ∈ B, sMask.getD v.val false = true) (hdisj : Disjoint A B)
    (hbound : 3 ^ ((List.range n).countP fun i ↦ sMask.getD i false) ≤ budget) :
    ∃ p ∈ allTriples n budget sMask,
      p.1.length = n ∧ p.2.length = n ∧
      (∀ v : Fin n, p.1.getD v.val false = true ↔ v ∈ A) ∧
      (∀ v : Fin n, p.2.getD v.val false = true ↔ v ∈ B) := by
  let z := List.replicate n false
  let Matches : ℕ → List Bool × List Bool → Prop := fun k p ↦
    p.1.length = n ∧ p.2.length = n ∧
    (∀ (j : ℕ) (hj : j < n),
      (j < k → (p.1.getD j false = true ↔ ⟨j, hj⟩ ∈ A) ∧
        (p.2.getD j false = true ↔ ⟨j, hj⟩ ∈ B)) ∧
      (k ≤ j → p.1.getD j false = false ∧ p.2.getD j false = false))
  have hcount_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      (List.range k₁).countP (fun i ↦ sMask.getD i false) ≤
      (List.range k₂).countP (fun i ↦ sMask.getD i false) := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      exact ih.trans (Nat.le_add_right _ _)
  have hinv : ∀ k ≤ n,
      let acc := (List.range k).foldl (tripleExtendStep n budget sMask) [(z, z)]
      acc.length ≤ 3 ^ ((List.range k).countP fun i ↦ sMask.getD i false) ∧
      ∃ p ∈ acc, Matches k p := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, List.length_singleton, List.countP_nil,
        pow_zero, le_refl, true_and]
      refine ⟨(z, z), List.mem_singleton_self _, List.length_replicate, List.length_replicate,
        fun j hj ↦ ⟨fun h ↦ by omega, fun _ ↦ ?_⟩⟩
      simp [z, List.getD_eq_getElem?_getD, hj]
    | succ k ih =>
      intro hk
      obtain ⟨hlen, p, hp_mem, hp1l, hp2l, hp_m⟩ := ih (Nat.le_of_lt hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.countP_append, List.countP_singleton]
      dsimp only [tripleExtendStep]
      let acc_k := (List.range k).foldl (tripleExtendStep n budget sMask) [(z, z)]
      by_cases hs : sMask.getD k false = true
      · simp only [hs, ↓reduceIte]
        have hcnt_le : (List.range k).countP (fun i ↦ sMask.getD i false) + 1 ≤
            (List.range n).countP (fun i ↦ sMask.getD i false) := by
          have hcm := hcount_mono hk
          rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, hs] at hcm
          simpa using hcm
        have hpow_le : 3 ^ ((List.range k).countP (fun i ↦ sMask.getD i false) + 1) ≤ budget :=
          (Nat.pow_le_pow_right (by norm_num) hcnt_le).trans hbound
        have hflat_len : (acc_k.flatMap fun q ↦
            [(maskSetBit n q.1 k, q.2), (q.1, maskSetBit n q.2 k), q]).length ≤
            3 ^ ((List.range k).countP (fun i ↦ sMask.getD i false) + 1) := by
          rw [List.length_flatMap]
          have hsum : (acc_k.map fun q ↦
              [(maskSetBit n q.1 k, q.2), (q.1, maskSetBit n q.2 k), q].length).sum =
              acc_k.length * 3 := by
            induction acc_k with
            | nil => rfl
            | cons _ t iht =>
              rw [List.map_cons, List.sum_cons, iht, List.length_cons]
              change 3 + t.length * 3 = (t.length + 1) * 3
              omega
          rw [hsum, pow_succ]
          exact Nat.mul_le_mul_right 3 hlen
        have htake_eq : ((acc_k.flatMap fun q ↦
            [(maskSetBit n q.1 k, q.2), (q.1, maskSetBit n q.2 k), q]).take budget) =
            (acc_k.flatMap fun q ↦
              [(maskSetBit n q.1 k, q.2), (q.1, maskSetBit n q.2 k), q]) :=
          List.take_of_length_le (hflat_len.trans hpow_le)
        rw [htake_eq]
        refine ⟨hflat_len, ?_⟩
        by_cases hkA : (⟨k, hk⟩ : Fin n) ∈ A
        · have hkB : (⟨k, hk⟩ : Fin n) ∉ B := Finset.disjoint_left.mp hdisj hkA
          refine ⟨(maskSetBit n p.1 k, p.2), List.mem_flatMap.mpr ⟨p, hp_mem, by simp⟩,
            maskSetBit_length n p.1 k, hp2l, fun j hj ↦ ?_⟩
          constructor
          · intro hjk
            by_cases heq : j = k
            · subst heq
              refine ⟨by rw [maskSetBit_getD p.1 hk]; simp [hkA],
                ⟨fun h ↦ by have := ((hp_m j hj).2 le_rfl).2; rw [h] at this; contradiction,
                 fun h ↦ absurd h hkB⟩⟩
            · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) heq
              have hm := (hp_m j hj).1 hlt
              simp only [maskSetBit_getD p.1 hj, decide_eq_false heq, Bool.or_false]
              exact hm
          · intro hkj
            have hle : k ≤ j := Nat.le_of_succ_le hkj
            have hne : j ≠ k := by omega
            have hm := (hp_m j hj).2 hle
            simp only [maskSetBit_getD p.1 hj, decide_eq_false hne, Bool.or_false]
            exact hm
        · by_cases hkB : (⟨k, hk⟩ : Fin n) ∈ B
          · refine ⟨(p.1, maskSetBit n p.2 k), List.mem_flatMap.mpr ⟨p, hp_mem, by simp⟩,
              hp1l, maskSetBit_length n p.2 k, fun j hj ↦ ?_⟩
            constructor
            · intro hjk
              by_cases heq : j = k
              · subst heq
                refine ⟨⟨fun h ↦ by have := ((hp_m j hj).2 le_rfl).1; rw [h] at this; contradiction,
                  fun h ↦ absurd h hkA⟩, by rw [maskSetBit_getD p.2 hk]; simp [hkB]⟩
              · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) heq
                have hm := (hp_m j hj).1 hlt
                simp only [maskSetBit_getD p.2 hj, decide_eq_false heq, Bool.or_false]
                exact hm
            · intro hkj
              have hle : k ≤ j := Nat.le_of_succ_le hkj
              have hne : j ≠ k := by omega
              have hm := (hp_m j hj).2 hle
              simp only [maskSetBit_getD p.2 hj, decide_eq_false hne, Bool.or_false]
              exact hm
          · refine ⟨p, List.mem_flatMap.mpr ⟨p, hp_mem, by simp⟩, hp1l, hp2l, fun j hj ↦ ?_⟩
            constructor
            · intro hjk
              by_cases heq : j = k
              · subst heq
                have hm := (hp_m j hj).2 le_rfl
                exact ⟨⟨fun h ↦ by rw [hm.1] at h; contradiction, fun h ↦ absurd h hkA⟩,
                  ⟨fun h ↦ by rw [hm.2] at h; contradiction, fun h ↦ absurd h hkB⟩⟩
              · exact (hp_m j hj).1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) heq)
            · intro hkj
              exact (hp_m j hj).2 (Nat.le_of_succ_le hkj)
      · have hsf : sMask.getD k false = false := Bool.eq_false_of_not_eq_true hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hkA : (⟨k, hk⟩ : Fin n) ∉ A := fun h ↦ by
          have := hA_sub ⟨k, hk⟩ h; rw [hsf] at this; contradiction
        have hkB : (⟨k, hk⟩ : Fin n) ∉ B := fun h ↦ by
          have := hB_sub ⟨k, hk⟩ h; rw [hsf] at this; contradiction
        refine ⟨hlen, p, hp_mem, hp1l, hp2l, fun j hj ↦ ?_⟩
        constructor
        · intro hjk
          by_cases heq : j = k
          · subst heq
            have hm := (hp_m j hj).2 le_rfl
            exact ⟨⟨fun h ↦ by rw [hm.1] at h; contradiction, fun h ↦ absurd h hkA⟩,
              ⟨fun h ↦ by rw [hm.2] at h; contradiction, fun h ↦ absurd h hkB⟩⟩
          · exact (hp_m j hj).1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) heq)
        · intro hkj
          exact (hp_m j hj).2 (Nat.le_of_succ_le hkj)
  obtain ⟨_, p, hp_mem, hp1l, hp2l, hp_m⟩ := hinv n le_rfl
  exact ⟨p, hp_mem, hp1l, hp2l,
    fun v ↦ (hp_m v.val v.isLt).1 v.isLt |>.1,
    fun v ↦ (hp_m v.val v.isLt).1 v.isLt |>.2⟩

/-- Soundness and completeness of `findBalancedSep`. -/
theorem findBalancedSep_spec {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (wMask sMask : List Bool) (budget : ℕ)
    (hdisj : ∀ v : Fin n, !(wMask.getD v.val false && sMask.getD v.val false)) :
    (∀ s1 s2 srem yMask,
      findBalancedSep n w adj wMask sMask budget = some ((s1, s2), (srem, yMask)) →
        srem.length = n ∧ yMask.length = n ∧
        (∀ v : Fin n, s1.getD v.val false = true →
          sMask.getD v.val false = true ∧ s2.getD v.val false = false ∧
          srem.getD v.val false = false) ∧
        (∀ v : Fin n, s2.getD v.val false = true →
          sMask.getD v.val false = true ∧ s1.getD v.val false = false ∧
          srem.getD v.val false = false) ∧
        (∀ v : Fin n, sMask.getD v.val false = true →
          s1.getD v.val false = true ∨ s2.getD v.val false = true ∨
          srem.getD v.val false = true) ∧
        (∀ v : Fin n, srem.getD v.val false = true → sMask.getD v.val false = true) ∧
        (∀ v : Fin n, yMask.getD v.val false = true →
          wMask.getD v.val false = true ∧ sMask.getD v.val false = false) ∧
        (∃ v : Fin n, s1.getD v.val false = true) ∧
        (∃ v : Fin n, s2.getD v.val false = true) ∧
        maskCount n s1 ≤ 2 * w + 2 ∧ maskCount n s2 ≤ 2 * w + 2 ∧
        maskCount n srem + maskCount n yMask ≤ w + 1 ∧
        (∀ (u v : Fin n)
           (hu : (wMask.getD u.val false || sMask.getD u.val false) = true ∧
             srem.getD u.val false = false ∧ yMask.getD u.val false = false)
           (hv : (wMask.getD v.val false || sMask.getD v.val false) = true ∧
             srem.getD v.val false = false ∧ yMask.getD v.val false = false),
          s1.getD u.val false = true → s2.getD v.val false = true →
          ¬ (G.induce {i : Fin n | (wMask.getD i.val false || sMask.getD i.val false) = true ∧
            srem.getD i.val false = false ∧ yMask.getD i.val false = false}).Reachable
            ⟨u, hu⟩ ⟨v, hv⟩)) ∧
    (G.HasTreewidthLe w → maskCount n sMask = 3 * w + 3 → 3 ^ (3 * w + 3) ≤ budget →
      (findBalancedSep n w adj wMask sMask budget).isSome = true) := by
  have hstep_some : ∀ p res acc, acc = some res →
      findBalancedSepStep n w adj wMask sMask acc p = some res := by
    intro p res acc hacc; subst hacc; rfl
  have hstep_sound : ∀ p res,
      findBalancedSepStep n w adj wMask sMask none p = some res →
        let s1 := res.1.1; let s2 := res.1.2; let srem := res.2.1; let yMask := res.2.2
        srem.length = n ∧ yMask.length = n ∧
        (∀ v : Fin n, s1.getD v.val false = true →
          sMask.getD v.val false = true ∧ s2.getD v.val false = false ∧
          srem.getD v.val false = false) ∧
        (∀ v : Fin n, s2.getD v.val false = true →
          sMask.getD v.val false = true ∧ s1.getD v.val false = false ∧
          srem.getD v.val false = false) ∧
        (∀ v : Fin n, sMask.getD v.val false = true →
          s1.getD v.val false = true ∨ s2.getD v.val false = true ∨
          srem.getD v.val false = true) ∧
        (∀ v : Fin n, srem.getD v.val false = true → sMask.getD v.val false = true) ∧
        (∀ v : Fin n, yMask.getD v.val false = true →
          wMask.getD v.val false = true ∧ sMask.getD v.val false = false) ∧
        (∃ v : Fin n, s1.getD v.val false = true) ∧
        (∃ v : Fin n, s2.getD v.val false = true) ∧
        maskCount n s1 ≤ 2 * w + 2 ∧ maskCount n s2 ≤ 2 * w + 2 ∧
        maskCount n srem + maskCount n yMask ≤ w + 1 ∧
        (∀ (u v : Fin n)
           (hu : (wMask.getD u.val false || sMask.getD u.val false) = true ∧
             srem.getD u.val false = false ∧ yMask.getD u.val false = false)
           (hv : (wMask.getD v.val false || sMask.getD v.val false) = true ∧
             srem.getD v.val false = false ∧ yMask.getD v.val false = false),
          s1.getD u.val false = true → s2.getD v.val false = true →
          ¬ (G.induce {i : Fin n | (wMask.getD i.val false || sMask.getD i.val false) = true ∧
            srem.getD i.val false = false ∧ yMask.getD i.val false = false}).Reachable
            ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro p res hstep
    dsimp only [findBalancedSepStep] at hstep
    split_ifs at hstep with hcond hmv
    injection hstep with hres
    subst hres
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcond
    obtain ⟨⟨⟨⟨⟨⟨hdisj_b, hsub_b⟩, hc1_pos⟩, hc1_le⟩, hc2_pos⟩, hc2_le⟩, hcr_le⟩ := hcond
    let s1 := p.1; let s2 := p.2
    let srem := maskDiff n sMask (maskOr n s1 s2)
    let wSep := maskDiff n (maskOr n wMask sMask) srem
    have hwSep_get : ∀ v : Fin n, wSep.getD v.val false = true ↔
        (wMask.getD v.val false || sMask.getD v.val false) = true ∧
          srem.getD v.val false = false := by
      intro v
      dsimp only [wSep]
      rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt]
      simp
    have hs1_w : ∀ i < n, s1.getD i false = true → wSep.getD i false = true := by
      intro i hi h1
      have hsubi := hsub_b i hi
      change (!(s1.getD i false || s2.getD i false) || sMask.getD i false) = true at hsubi
      rw [h1, Bool.true_or, Bool.not_true, Bool.false_or] at hsubi
      have hsr : srem.getD i false = false := by
        dsimp only [srem]
        rw [maskDiff_getD _ _ hi, maskOr_getD _ _ hi, h1]
        simp
      rw [hwSep_get ⟨i, hi⟩]
      exact ⟨by rw [hsubi, Bool.or_true], hsr⟩
    have hs12 : ∀ i < n, !(s1.getD i false && s2.getD i false) := hdisj_b
    obtain ⟨hmv_s, _⟩ := minVertexSep_spec G adj hadj wSep sMask s1 s2
      (w + 1 - maskCount n srem) hs1_w hs12
    obtain ⟨hyl, hy_cond, hy_card, hy_sep⟩ := hmv_s hmv
    refine ⟨maskDiff_length n _ _, hyl, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_,
      fun v hv ↦ ?_, fun v hv ↦ ?_, ?_, ?_, hc1_le, hc2_le, ?_, ?_⟩
    · have hsubv : (!(s1.getD v.val false || s2.getD v.val false) || sMask.getD v.val false) =
          true := hsub_b v.val v.isLt
      have hdisjv : (!(s1.getD v.val false && s2.getD v.val false)) = true := hdisj_b v.val v.isLt
      have hv1 : s1.getD v.val false = true := hv
      rw [hv1, Bool.true_and, Bool.not_eq_true'] at hdisjv
      rw [hv1, Bool.true_or, Bool.not_true, Bool.false_or] at hsubv
      refine ⟨hsubv, hdisjv, ?_⟩
      dsimp only [srem]
      rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt, hv1]
      simp
    · have hsubv : (!(s1.getD v.val false || s2.getD v.val false) || sMask.getD v.val false) =
          true := hsub_b v.val v.isLt
      have hdisjv : (!(s1.getD v.val false && s2.getD v.val false)) = true := hdisj_b v.val v.isLt
      have hv2 : s2.getD v.val false = true := hv
      rw [hv2, Bool.and_true, Bool.not_eq_true'] at hdisjv
      rw [hv2, Bool.or_true, Bool.not_true, Bool.false_or] at hsubv
      refine ⟨hsubv, hdisjv, ?_⟩
      dsimp only [srem]
      rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt, hv2]
      simp
    · dsimp only [srem]
      rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt, hv]
      cases h1 : s1.getD v.val false <;> cases h2 : s2.getD v.val false <;> simp
    · dsimp only [srem] at hv
      rw [maskDiff_getD _ _ v.isLt, Bool.and_eq_true] at hv
      exact hv.1
    · obtain ⟨hyw, hys, _, _⟩ := hy_cond v.val v.isLt hv
      rw [hwSep_get v] at hyw
      have hvw : wMask.getD v.val false = true := by
        cases hw' : wMask.getD v.val false
        · rw [hw', hys] at hyw; simp at hyw
        · rfl
      exact ⟨hvw, hys⟩
    · rw [maskCount, List.length_pos_iff_exists_mem] at hc1_pos
      obtain ⟨i, hi⟩ := hc1_pos
      rw [List.mem_filter, List.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, hi.2⟩
    · rw [maskCount, List.length_pos_iff_exists_mem] at hc2_pos
      obtain ⟨i, hi⟩ := hc2_pos
      rw [List.mem_filter, List.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, hi.2⟩
    · have hmc_y : maskCount n (minVertexSep n adj wSep sMask s1 s2
          (w + 1 - maskCount n srem)).2 =
          ((Finset.range n).filter fun i ↦
            (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD i false =
              true).card :=
        maskCount_eq_finset_card _ _
      have hcr' : maskCount n srem ≤ w + 1 := hcr_le
      change maskCount n srem + maskCount n (minVertexSep n adj wSep sMask s1 s2
        (w + 1 - maskCount n srem)).2 ≤ w + 1
      omega
    · intro u v hu hv hu1 hv2 hreach
      have hu' : wSep.getD u.val false = true ∧
          (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD u.val false =
            false := ⟨(hwSep_get u).mpr ⟨hu.1, hu.2.1⟩, hu.2.2⟩
      have hv' : wSep.getD v.val false = true ∧
          (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD v.val false =
            false := ⟨(hwSep_get v).mpr ⟨hv.1, hv.2.1⟩, hv.2.2⟩
      refine hy_sep u v hu' hv' hu1 hv2 ?_
      have heq_set : {i : Fin n | (wMask.getD i.val false || sMask.getD i.val false) = true ∧
          srem.getD i.val false = false ∧
          (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD i.val false =
            false} =
          {i : Fin n | wSep.getD i.val false = true ∧
            (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD i.val false =
              false} := by
        ext i; simp only [Set.mem_ofPred_eq, hwSep_get i, and_assoc]
      obtain ⟨q⟩ := hreach
      let S₁ : Set (Fin n) := {i : Fin n | (wMask.getD i.val false || sMask.getD i.val false) =
          true ∧ srem.getD i.val false = false ∧
          (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD i.val false =
            false}
      let S₂ : Set (Fin n) := {i : Fin n | wSep.getD i.val false = true ∧
          (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).2.getD i.val false =
            false}
      let emb : G.induce S₁ →g G.induce S₂ :=
        ⟨fun x ↦ ⟨x.val, (Set.ext_iff.mp heq_set x.val).mp x.2⟩, fun h ↦ h⟩
      exact ⟨q.map emb⟩
  constructor
  · intro s1 s2 srem yMask hfind
    have hinv : ∀ (l : List (List Bool × List Bool))
        (init : Option ((List Bool × List Bool) × (List Bool × List Bool))),
        (∀ r, init = some r → ∃ p0,
          findBalancedSepStep n w adj wMask sMask none p0 = some r) →
        ∀ r, l.foldl (findBalancedSepStep n w adj wMask sMask) init = some r →
          ∃ p0, findBalancedSepStep n w adj wMask sMask none p0 = some r := by
      intro l
      induction l with
      | nil => intro init hi r hr; exact hi r hr
      | cons a t ih =>
        intro init hi r hr
        rw [List.foldl_cons] at hr
        refine ih (findBalancedSepStep n w adj wMask sMask init a) (fun r' hr' ↦ ?_) r hr
        cases hinit : init with
        | none => subst hinit; exact ⟨a, hr'⟩
        | some prev =>
          rw [hinit] at hr'
          have := hstep_some a prev (some prev) rfl
          rw [this] at hr'
          injection hr' with heq
          subst heq
          exact hi prev hinit
    obtain ⟨p0, hp0⟩ := hinv (allTriples n budget sMask) none (fun _ h ↦ by simp at h)
      ((s1, s2), (srem, yMask)) hfind
    exact hstep_sound p0 ((s1, s2), (srem, yMask)) hp0
  · intro hTW hScard hbudget
    let Wfin : Finset (Fin n) := Finset.univ.filter fun v ↦ wMask.getD v.val false = true
    let Sfin : Finset (Fin n) := Finset.univ.filter fun v ↦ sMask.getD v.val false = true
    have hWS_disj : Disjoint Wfin Sfin := by
      rw [Finset.disjoint_left]
      intro v hvW hvS
      rw [Finset.mem_filter] at hvW hvS
      have := hdisj v
      rw [hvW.2, hvS.2] at this
      simp at this
    have hSfin_card : Sfin.card = 3 * w + 3 := by
      rw [← maskCount_eq_fin_card]; exact hScard
    obtain ⟨A, B, Srem, Y, hABS, hAB_disj, hAS_disj, hBS_disj, hAne, hBne, hA_le, hB_le,
      hSr_le, hY_sub, hY_le, hsep⟩ :=
      exists_balanced_sep_triple_of_hasTreewidthLe hTW Wfin Sfin hWS_disj hSfin_card
    have hA_sub : ∀ v ∈ A, sMask.getD v.val false = true := fun v hv ↦ by
      have : v ∈ Sfin := hABS ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      exact (Finset.mem_filter.mp this).2
    have hB_sub : ∀ v ∈ B, sMask.getD v.val false = true := fun v hv ↦ by
      have : v ∈ Sfin := hABS ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      exact (Finset.mem_filter.mp this).2
    have hcount_sMask : 3 ^ ((List.range n).countP fun i ↦ sMask.getD i false) ≤ budget := by
      rw [← maskCount_eq_countP, hScard]; exact hbudget
    obtain ⟨p, hp_mem, _, _, hp1_iff, hp2_iff⟩ :=
      foldl_tripleExtendStep_complete sMask A B hA_sub hB_sub hAB_disj hcount_sMask
    have hp_step : (findBalancedSepStep n w adj wMask sMask none p).isSome = true := by
      let s1 := p.1; let s2 := p.2
      let srem := maskDiff n sMask (maskOr n s1 s2)
      have hs1_eq : (Finset.univ.filter fun v : Fin n ↦ s1.getD v.val false = true) = A := by
        ext v; rw [Finset.mem_filter]; simpa using hp1_iff v
      have hs2_eq : (Finset.univ.filter fun v : Fin n ↦ s2.getD v.val false = true) = B := by
        ext v; rw [Finset.mem_filter]; simpa using hp2_iff v
      have hsrem_eq : (Finset.univ.filter fun v : Fin n ↦ srem.getD v.val false = true) = Srem := by
        ext v
        rw [Finset.mem_filter]
        dsimp only [srem]
        rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt]
        simp only [Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨hvS, hv12⟩
          rw [Bool.or_eq_false_iff] at hv12
          have hvSf : v ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
          rw [← hABS, Finset.mem_union, Finset.mem_union] at hvSf
          rcases hvSf with (h | h) | h
          · have : s1.getD v.val false = true := (hp1_iff v).mpr h
            rw [this] at hv12; cases hv12.1
          · have : s2.getD v.val false = true := (hp2_iff v).mpr h
            rw [this] at hv12; cases hv12.2
          · exact h
        · intro hvSr
          have hvSf : v ∈ Sfin := hABS ▸ Finset.mem_union_right _ hvSr
          refine ⟨(Finset.mem_filter.mp hvSf).2, ?_⟩
          rw [Bool.or_eq_false_iff]
          exact ⟨Bool.eq_false_of_not_eq_true
              (fun h ↦ Finset.disjoint_right.mp hAS_disj hvSr ((hp1_iff v).mp h)),
            Bool.eq_false_of_not_eq_true
              (fun h ↦ Finset.disjoint_right.mp hBS_disj hvSr ((hp2_iff v).mp h))⟩
      have hc1_eq : maskCount n s1 = A.card := by rw [maskCount_eq_fin_card, hs1_eq]
      have hc2_eq : maskCount n s2 = B.card := by rw [maskCount_eq_fin_card, hs2_eq]
      have hcr_eq : maskCount n srem = Srem.card := by rw [maskCount_eq_fin_card, hsrem_eq]
      have hdisj_b : ((List.range n).all fun i ↦ !(s1.getD i false && s2.getD i false)) = true := by
        rw [List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        by_contra hnot
        cases h1 : s1.getD i false <;> cases h2 : s2.getD i false
        · rw [h1, h2] at hnot; simp at hnot
        · rw [h1, h2] at hnot; simp at hnot
        · rw [h1, h2] at hnot; simp at hnot
        · exact Finset.disjoint_left.mp hAB_disj ((hp1_iff ⟨i, hi⟩).mp h1)
            ((hp2_iff ⟨i, hi⟩).mp h2)
      have hsub_b : ((List.range n).all fun i ↦
          !(s1.getD i false || s2.getD i false) || sMask.getD i false) = true := by
        rw [List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        cases h1 : s1.getD i false <;> cases h2 : s2.getD i false
        · simp
        · rw [hB_sub ⟨i, hi⟩ ((hp2_iff ⟨i, hi⟩).mp h2)]; simp
        · rw [hA_sub ⟨i, hi⟩ ((hp1_iff ⟨i, hi⟩).mp h1)]; simp
        · rw [hA_sub ⟨i, hi⟩ ((hp1_iff ⟨i, hi⟩).mp h1)]; simp
      have hcond : ((((List.range n).all fun i ↦ !(s1.getD i false && s2.getD i false)) &&
          ((List.range n).all fun i ↦ !(s1.getD i false || s2.getD i false) ||
            sMask.getD i false)) &&
          decide (0 < maskCount n s1) && decide (maskCount n s1 ≤ 2 * w + 2) &&
          decide (0 < maskCount n s2) && decide (maskCount n s2 ≤ 2 * w + 2) &&
          decide (maskCount n srem ≤ w + 1)) = true := by
        rw [hdisj_b, hsub_b]
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by rw [hc1_eq]; exact hAne.card_pos,
          by rw [hc1_eq]; exact hA_le⟩, by rw [hc2_eq]; exact hBne.card_pos⟩,
          by rw [hc2_eq]; exact hB_le⟩, by rw [hcr_eq]; exact hSr_le⟩
      let wSep := maskDiff n (maskOr n wMask sMask) srem
      have hwSep_get : ∀ v : Fin n, wSep.getD v.val false = true ↔
          v ∈ (Wfin ∪ Sfin) \ Srem := by
        intro v
        dsimp only [wSep, Wfin, Sfin]
        rw [maskDiff_getD _ _ v.isLt, maskOr_getD _ _ v.isLt]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and, ← hsrem_eq]
        rw [Bool.or_eq_true, Bool.eq_false_iff]
      have hs1_w : ∀ i < n, s1.getD i false = true → wSep.getD i false = true := fun i hi h1 ↦ by
        rw [hwSep_get ⟨i, hi⟩, Finset.mem_sdiff, Finset.mem_union]
        have hiA : (⟨i, hi⟩ : Fin n) ∈ A := (hp1_iff ⟨i, hi⟩).mp h1
        exact ⟨Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_sub ⟨i, hi⟩ hiA⟩),
          Finset.disjoint_left.mp hAS_disj hiA⟩
      have hs12 : ∀ i < n, !(s1.getD i false && s2.getD i false) := fun i hi ↦
        List.all_eq_true.mp hdisj_b i (List.mem_range.mpr hi)
      have hmv_true := (minVertexSep_spec G adj hadj wSep sMask s1 s2
        (w + 1 - maskCount n srem) hs1_w hs12).2 Y (by omega) (fun y hy ↦ by
          have hyW : y ∈ Wfin := hY_sub hy
          have hyW_b : wMask.getD y.val false = true := (Finset.mem_filter.mp hyW).2
          have hyS_b : sMask.getD y.val false = false := by
            have := hdisj y; rw [hyW_b] at this; simpa using this
          have hySr : y ∉ Srem := fun h ↦ by
            have : y ∈ Sfin := hABS ▸ Finset.mem_union_right _ h
            exact Finset.disjoint_left.mp hWS_disj hyW this
          have hyw : wSep.getD y.val false = true := (hwSep_get y).mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hyW, hySr⟩)
          have hy1 : s1.getD y.val false = false := Bool.eq_false_of_not_eq_true fun h ↦ by
            have : y ∈ Sfin :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_sub y ((hp1_iff y).mp h)⟩
            exact Finset.disjoint_left.mp hWS_disj hyW this
          have hy2 : s2.getD y.val false = false := Bool.eq_false_of_not_eq_true fun h ↦ by
            have : y ∈ Sfin :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_sub y ((hp2_iff y).mp h)⟩
            exact Finset.disjoint_left.mp hWS_disj hyW this
          exact ⟨hyw, hyS_b, hy1, hy2⟩) (fun u v hu hv hu1 hv2 hreach ↦ by
          have heq_set : {i : Fin n | wSep.getD i.val false = true ∧ i ∉ Y} =
              ↑((Wfin ∪ Sfin) \ (Srem ∪ Y)) := by
            ext i
            simp only [Set.mem_ofPred_eq, hwSep_get i, Finset.mem_coe, Finset.mem_sdiff,
              Finset.mem_union, not_or]
            tauto
          obtain ⟨q⟩ := hreach
          let emb : G.induce {i : Fin n | wSep.getD i.val false = true ∧ i ∉ Y} →g
              G.induce ↑((Wfin ∪ Sfin) \ (Srem ∪ Y)) :=
            ⟨fun x ↦ ⟨x.val, (Set.ext_iff.mp heq_set x.val).mp x.2⟩, fun h ↦ h⟩
          exact hsep u v ((Set.ext_iff.mp heq_set u).mp hu) ((Set.ext_iff.mp heq_set v).mp hv)
            ((hp1_iff u).mp hu1) ((hp2_iff v).mp hv2) ⟨q.map emb⟩)
      dsimp only [findBalancedSepStep]
      change (if ((((List.range n).all fun i ↦ !(s1.getD i false && s2.getD i false)) &&
          ((List.range n).all fun i ↦ !(s1.getD i false || s2.getD i false) ||
            sMask.getD i false)) &&
          decide (0 < maskCount n s1) && decide (maskCount n s1 ≤ 2 * w + 2) &&
          decide (0 < maskCount n s2) && decide (maskCount n s2 ≤ 2 * w + 2) &&
          decide (maskCount n srem ≤ w + 1)) = true then
        if (minVertexSep n adj wSep sMask s1 s2 (w + 1 - maskCount n srem)).1 = true then
          some ((s1, s2), (srem, (minVertexSep n adj wSep sMask s1 s2
            (w + 1 - maskCount n srem)).2))
        else none
      else none).isSome = true
      rw [hcond, hmv_true]
      simp
    have hfold_some : ∀ (l : List (List Bool × List Bool))
        (init : Option ((List Bool × List Bool) × (List Bool × List Bool))),
        init.isSome = true ∨ p ∈ l →
        (l.foldl (findBalancedSepStep n w adj wMask sMask) init).isSome = true := by
      intro l
      induction l with
      | nil =>
        intro init h
        rcases h with hinit | hmem
        · exact hinit
        · simp at hmem
      | cons a t ih =>
        intro init h
        rw [List.foldl_cons]
        refine ih _ ?_
        cases hinit : init with
        | some r =>
          left
          rw [hstep_some a r (some r) rfl]
          rfl
        | none =>
          rcases h with h1 | hmem
          · rw [hinit] at h1
            exact absurd h1 Bool.false_ne_true
          · rcases List.mem_cons.mp hmem with rfl | ht
            · left; exact hp_step
            · right; exact ht
    exact hfold_some (allTriples n budget sMask) none (Or.inr hp_mem)

end FindBalancedSep

end Papers.arxiv_2111_06267
