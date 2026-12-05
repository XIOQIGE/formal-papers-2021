module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Xue Zhu, "Quasi-Stirling
   Polynomials on Multisets", arXiv:2106.04347, https://arxiv.org/abs/2106.04347, DOI:
   https://doi.org/10.1016/j.aam.2022.102415. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04347.Defs
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card

/-!
# Half-Edge Trees and Generating Function Bridge

Formalization of the half-edge insertion generating function bridge for
`\mathcal{T}^*_{\mathcal{M}, m}` from Sherry H. F. Yan and Xue Zhu, "Quasi-Stirling
Polynomials on Multisets" (`arXiv:2106.04347`, Section 2).

All declarations reside in `namespace Papers.arxiv_2106_04347` under standard Lean axioms.

## Main declarations

- `isTreeM_stripHalfEdges`: stripping half-edges from a half-edge tree in `\mathcal{T}^*`
  yields a valid tree in `\mathcal{T}_{\mathcal{M}}`.
- `evenSlotCount`, `evenSlotCount_false_eq_nodeCount`, `evenSlotCount_treeM`: recursive even-level
  half-edge insertion slot count, equaling `M.card + 1` on `TreeM M`.
- `isForcedSlot`, `card_isForcedSlot_eq_nodeCdes`: forced cyclic-descent slots at even vertices.
- `card_halfEdgeTree_eq_sum_treeM`, `gf_halfEdgeTree_eq_sum_treeM`: stars-and-bars enumeration of
  `HalfEdgeTree M m` over `TreeM M` and the `(1 - X) ^ (M.card + 1)` generating function bridge.

-/

namespace Papers.arxiv_2106_04347

public section

open scoped Polynomial PowerSeries

private lemma list_attach_map_congr {α β : Type*} {l : List α} {f : {a // a ∈ l} → β}
    {g : α → β} (h : ∀ x, f x = g x.1) : l.attach.map f = l.map g := by
  rw [List.map_congr_left fun x _ ↦ h x, List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma apply_le_sum_map {α : Type*} {xs : List α} {f : α → ℕ} {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)

private lemma coe_filterMap_id_flatten_map {α β : Type*} (f : α → List (Option β)) :
    ∀ xs : List α, (((xs.map f).flatten.filterMap id : List β) : Multiset β) =
      (xs.map fun x ↦ ((f x).filterMap id : Multiset β)).sum
  | [] => by simp
  | _ :: xs => by rw [List.map_cons, List.flatten_cons, List.filterMap_append,
    ← Multiset.coe_add, coe_filterMap_id_flatten_map f xs, List.map_cons, List.sum_cons]

private lemma length_le_sum_count_of_one_le {α : Type*} {xs : List α} {f : α → ℕ}
    (hf : ∀ x ∈ xs, 1 ≤ f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with | nil => simp | cons x _ ih =>
    have := hf x (.head _); have := ih fun d hd ↦ hf d (.tail x hd); simp; omega

private lemma list_sum_map_one_add {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x ↦ 1 + f x).sum = l.length + (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; omega

private lemma count_list_sum_multiset {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List (Multiset α), l.sum.count a = (l.map fun m ↦ m.count a).sum
  | [] => by simp | m :: ms => by simp [count_list_sum_multiset a ms]

private lemma orderedTree_grandchild_sizeOf_lt {α : Type*} [SizeOf α] {l v : α}
    {cs sub : List (OrderedTree α)} {c e : OrderedTree α}
    (hc : c ∈ cs) (hceq : c = .node v sub) (he : e ∈ sub) :
    sizeOf e < sizeOf (OrderedTree.node l cs) := by
  have h1 := List.sizeOf_lt_of_mem hc; have h2 := List.sizeOf_lt_of_mem he; subst hceq
  simp only [OrderedTree.node.sizeOf_spec] at h1 ⊢; omega

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i] = l₂[i] := by subst h; rfl

/-! ### 1. Stripping Half-Edges Preserves `IsTreeM` -/

private lemma flatten_filter_isSome_map_stripHalfEdges {cs : List (OrderedTree (Option ℕ))}
    (hNone : ∀ c ∈ cs, c.label = none → c = .node none [])
    (hSome : ∀ c ∈ cs, ∀ l : ℕ, c.label = some l →
      (stripHalfEdges c).preOrderLabels = c.preOrderLabels.filterMap id) :
    ((cs.filter (·.label.isSome)).map (OrderedTree.preOrderLabels ∘ stripHalfEdges)).flatten =
      (cs.map fun d ↦ d.preOrderLabels.filterMap id).flatten := by
  induction cs with | nil => rfl | cons c cs ih =>
    have hci := ih (fun d hd ↦ hNone d (.tail _ hd)) (fun d hd ↦ hSome d (.tail _ hd))
    cases hlbl : c.label with
    | none => rw [List.filter_cons_of_neg (by simp [hlbl]), List.map_cons, List.flatten_cons,
      hNone c (.head _) hlbl, OrderedTree.preOrderLabels_leaf, List.filterMap_cons_none rfl,
      List.filterMap_nil, List.nil_append, hci]
    | some l => rw [List.filter_cons_of_pos (by simp [hlbl]), List.map_cons, List.flatten_cons,
      List.map_cons, List.flatten_cons, Function.comp_apply, hSome c (.head _) l hlbl, hci]

private lemma stripHalfEdges_aux (M : Multiset ℕ) :
    ∀ (t : OrderedTree (Option ℕ)) (b : Bool), HasValidHalfEdgeLevels M b t →
      (b = true → t.label = none → t = .node none []) ∧
      (∀ l : ℕ, t.label = some l →
        (stripHalfEdges t).preOrderLabels = t.preOrderLabels.filterMap id ∧
        HasValidTreeLevels M b (stripHalfEdges t))
  | .node none cs, false, ht => False.elim ((hasValidHalfEdgeLevels_false_none M cs).mp ht)
  | .node (some u) cs, false, ht => by
    obtain ⟨_, hcs⟩ := (hasValidHalfEdgeLevels_false_some M u cs).mp ht
    refine ⟨(fun h _ ↦ by cases h), fun l hl ↦ ?_⟩
    rw [OrderedTree.label_node, Option.some.injEq] at hl; subst hl
    have ihc c (hc : c ∈ cs) := stripHalfEdges_aux M c true (hcs c hc)
    have hfl := flatten_filter_isSome_map_stripHalfEdges
      (fun c hc ↦ (ihc c hc).1 rfl) (fun c hc l hl ↦ ((ihc c hc).2 l hl).1)
    refine ⟨?_, ?_⟩
    · rw [stripHalfEdges_node, Option.getD_some, OrderedTree.preOrderLabels_node,
        OrderedTree.preOrderLabels_node, List.filterMap_cons_some (f := id) rfl,
        List.filterMap_flatten, List.map_map, List.map_map]; exact congrArg (u :: ·) hfl
    · rw [stripHalfEdges_node, Option.getD_some, hasValidTreeLevels_false_node]
      intro d hd; obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hc_mem', hc_some⟩ := List.mem_filter.mp hc_mem
      cases hcl : c.label with
      | none => simp [hcl] at hc_some | some v => exact ((ihc c hc_mem').2 v hcl).2
  | .node none [], true, _ => ⟨fun _ _ ↦ rfl, fun _ hl ↦ by simp at hl⟩
  | .node none (c :: cs'), true, ht =>
    False.elim ((hasValidHalfEdgeLevels_true_none_cons M c cs').mp ht)
  | .node (some i) cs, true, ht => by
    obtain ⟨hi, hlen, hcs⟩ := (hasValidHalfEdgeLevels_true_some M i cs).mp ht
    refine ⟨(fun _ h ↦ by simp at h), fun l hl ↦ ?_⟩
    rw [OrderedTree.label_node, Option.some.injEq] at hl; subst hl
    have hflt : cs.filter (·.label.isSome) = cs :=
      List.filter_eq_self.mpr fun c hc ↦ by simp [(hcs c hc).1]
    have ihc c (hc : c ∈ cs) := (stripHalfEdges_aux M c false (hcs c hc).2).2 i (hcs c hc).1
    have hfl := flatten_filter_isSome_map_stripHalfEdges (cs := cs)
      (fun c hc hn ↦ by simp [(hcs c hc).1] at hn) (fun c hc v hv ↦ by
        have hvi : v = i := Option.some.inj (hv.symm.trans (hcs c hc).1)
        subst hvi; exact (ihc c hc).1)
    rw [hflt] at hfl; refine ⟨?_, ?_⟩
    · rw [stripHalfEdges_node, Option.getD_some, hflt, OrderedTree.preOrderLabels_node,
        OrderedTree.preOrderLabels_node, List.filterMap_cons_some (f := id) rfl,
        List.filterMap_flatten, List.map_map, List.map_map]; exact congrArg (i :: ·) hfl
    · rw [stripHalfEdges_node, Option.getD_some, hflt, hasValidTreeLevels_true_node]
      refine ⟨hi, by simp [hlen], fun d hd ↦ ?_⟩; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have hstr : (stripHalfEdges c).label = i := by
        have hcl := (hcs c hc).1; cases c; rw [OrderedTree.label_node] at hcl; subst hcl; simp
      exact ⟨hstr, (ihc c hc).2⟩

/-- Stripping half-edges from a half-edge tree in `\mathcal{T}^*_{\mathcal{M}, m}` produces a
valid tree in `\mathcal{T}_{\mathcal{M}}`. -/
theorem isTreeM_stripHalfEdges {M : Multiset ℕ} {m : ℕ} {t : OrderedTree (Option ℕ)}
    (ht : IsHalfEdgeTree M m t) : IsTreeM M (stripHalfEdges t) := by
  obtain ⟨hM_pos, ht_lbl, ht_fm, _, ht_val⟩ := isHalfEdgeTree_iff.mp ht
  have haux := (stripHalfEdges_aux M t false ht_val).2 0 ht_lbl
  have h_lbl : (stripHalfEdges t).label = 0 := by
    cases t; rw [OrderedTree.label_node] at ht_lbl; subst ht_lbl; simp
  rw [isTreeM_iff]; exact ⟨hM_pos, h_lbl, by rw [haux.1, ht_fm], haux.2⟩

/-! ### 2. Even-Level Insertion Slots and Forced Cyclic-Descent Slots -/

/-- Number of half-edge insertion slots around all even-level vertices of `t`, indexed by parity
`b` (`false` at even level, `true` at odd level). -/
def evenSlotCount : Bool → OrderedTree ℕ → ℕ
  | false, .node _ cs => cs.length + 1 + (cs.attach.map fun ⟨c, _⟩ ↦ evenSlotCount true c).sum
  | true, .node _ cs => (cs.attach.map fun ⟨c, _⟩ ↦ evenSlotCount false c).sum
termination_by _ t => sizeOf t
decreasing_by
  all_goals
    have hc := List.sizeOf_lt_of_mem ‹_ ∈ cs›
    simp only [OrderedTree.node.sizeOf_spec]; omega

@[simp, grind =] theorem evenSlotCount_false_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    evenSlotCount false (.node l cs) = cs.length + 1 + (cs.map (evenSlotCount true)).sum := by
  rw [evenSlotCount, list_attach_map_congr (fun _ ↦ rfl)]

@[simp, grind =] theorem evenSlotCount_true_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    evenSlotCount true (.node l cs) = (cs.map (evenSlotCount false)).sum := by
  rw [evenSlotCount, list_attach_map_congr (fun _ ↦ rfl)]

private lemma evenSlotCount_nodeCount_aux (t : OrderedTree ℕ) :
    evenSlotCount false t = t.nodeCount ∧ 1 + evenSlotCount true t = t.nodeCount := by
  induction t with | node l cs ih =>
    have hsums : (cs.map (evenSlotCount true)).sum + cs.length =
          (cs.map OrderedTree.nodeCount).sum ∧
        (cs.map (evenSlotCount false)).sum = (cs.map OrderedTree.nodeCount).sum := by
      induction cs with | nil => simp | cons c cs' ihcs =>
        have h1 := ih c (.head _); have h2 := ihcs fun d hd ↦ ih d (.tail _ hd)
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [evenSlotCount_false_node, evenSlotCount_true_node, OrderedTree.nodeCount_node]; omega

/-- For every ordered tree `t`, `evenSlotCount false t = t.nodeCount`. -/
theorem evenSlotCount_false_eq_nodeCount (t : OrderedTree ℕ) :
    evenSlotCount false t = t.nodeCount := (evenSlotCount_nodeCount_aux t).1

/-- For every ordered tree `t`, `1 + evenSlotCount true t = t.nodeCount`. -/
theorem one_add_evenSlotCount_true_eq_nodeCount (t : OrderedTree ℕ) :
    1 + evenSlotCount true t = t.nodeCount := (evenSlotCount_nodeCount_aux t).2

/-- Every tree `T : TreeM M` has exactly `M.card + 1` even-level half-edge insertion slots. -/
theorem evenSlotCount_treeM {M : Multiset ℕ} (T : TreeM M) :
    evenSlotCount false T.1 = M.card + 1 := by
  rw [evenSlotCount_false_eq_nodeCount, ← OrderedTree.length_preOrderLabels, ← Multiset.coe_card,
    (isTreeM_iff.mp T.2).2.2.1, Multiset.card_cons]

/-- Indicator for whether the `j`-th gap around an even-level node labeled `u` with children `cs`
requires at least one half-edge under the cyclic-descent rules of `multis.tex` (L326-330). -/
def isForcedSlot (u : ℕ) : (cs : List (OrderedTree ℕ)) → Fin (cs.length + 1) → Bool
  | [], _ => false
  | c :: rest, j =>
    if hj0 : j.val = 0 then decide (c.label < u)
    else if hjl : j.val = rest.length + 1 then
      decide (u < ((c :: rest).getLast (List.cons_ne_nil c rest)).label)
    else decide (((c :: rest)[j.val]'(by simp only [List.length_cons]; omega)).label <
      ((c :: rest)[j.val - 1]'(by simp only [List.length_cons]; omega)).label)

@[simp, grind =] theorem isForcedSlot_nil (u : ℕ) (j : Fin 1) :
    isForcedSlot u [] j = false := by simp [isForcedSlot]

@[simp, grind =] theorem isForcedSlot_cons_zero (u : ℕ) (c : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) : isForcedSlot u (c :: cs) 0 = decide (c.label < u) := by
  simp [isForcedSlot]

theorem isForcedSlot_cons_last (u : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    isForcedSlot u (c :: cs) (Fin.last (cs.length + 1)) =
      decide (u < ((c :: cs).getLast (List.cons_ne_nil c cs)).label) := by simp [isForcedSlot]

private lemma isForcedSlot_cons_mid {u : ℕ} {c : OrderedTree ℕ} {cs : List (OrderedTree ℕ)}
    {j : Fin ((c :: cs).length + 1)} (hj0 : j.val ≠ 0) (hjl : j.val ≠ cs.length + 1) :
    isForcedSlot u (c :: cs) j =
      decide (((c :: cs)[j.val]'(by have := j.isLt; simp at *; omega)).label <
        ((c :: cs)[j.val - 1]'(by have := j.isLt; simp at *; omega)).label) := by
  rw [isForcedSlot]; split_ifs with h0 <;> [exact absurd h0 hj0; rfl]

/-- The number of forced half-edge slots around `.node u cs` equals `nodeCdes (.node u cs)`. -/
theorem card_isForcedSlot_eq_nodeCdes (u : ℕ) (cs : List (OrderedTree ℕ)) :
    (Finset.univ.filter (fun j : Fin (cs.length + 1) ↦ isForcedSlot u cs j = true)).card =
      nodeCdes (.node u cs) := by
  cases cs with | nil => simp [isForcedSlot] | cons c rest =>
    rw [Finset.card_filter, Fin.sum_univ_succ, isForcedSlot_cons_zero]
    change (if decide (c.label < u) = true then 1 else 0) + (∑ i : Fin (rest.length + 1),
      if isForcedSlot u (c :: rest) i.succ = true then 1 else 0) = _
    rw [Fin.sum_univ_castSucc, Fin.succ_last, isForcedSlot_cons_last]
    have hmid : (∑ k : Fin rest.length,
          if isForcedSlot u (c :: rest) (Fin.castSucc k).succ = true then 1 else 0) =
        ((c :: rest).map OrderedTree.label).strictDescentCount := by
      rw [List.strictDescentCount_eq_card_filter, Finset.card_filter]
      refine Finset.sum_equiv (finCongr (by simp :
        ((c :: rest).map OrderedTree.label).length - 1 = rest.length)).symm (by simp) fun k _ ↦ ?_
      have hk := k.isLt; rw [isForcedSlot_cons_mid (by simp) (by simp; omega)]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, finCongr_symm_apply,
        Fin.val_cast, List.getElem_map, decide_eq_true_eq]
    have hnd : nodeCdes (.node u (c :: rest)) = (if c.label < u then 1 else 0) +
        (c.label :: rest.map OrderedTree.label).strictDescentCount +
        if u < ((c :: rest).getLast (List.cons_ne_nil c rest)).label then 1 else 0 := by
      rw [nodeCdes_eq_of_ne_nil (t := .node u (c :: rest)) (by simp)]
      simp only [OrderedTree.label_node, OrderedTree.children_node, List.map_cons,
        List.strictDescentCount_cons_cons]; rfl
    rw [hmid, hnd, List.map_cons]; simp only [decide_eq_true_eq]; omega

/-- Every odd-level subtree of `TreeM M` has `nodeCdes w = 0`. -/
theorem nodeCdes_eq_zero_of_hasValidTreeLevels_true {M : Multiset ℕ} {w : OrderedTree ℕ}
    (hw : HasValidTreeLevels M true w) : nodeCdes w = 0 := by
  cases w with | node l cs =>
    obtain ⟨_, _, hcs⟩ := (hasValidTreeLevels_true_node M l cs).mp hw
    have hmap : cs.map OrderedTree.label = List.replicate cs.length l :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.getElem_map, List.getElem_replicate]
        have hi' : i < cs.length := by simpa using hi
        exact (hcs cs[i] (List.getElem_mem hi')).1
    rw [nodeCdes_node, hmap, ← List.replicate_succ, List.strictDescentCount_replicate, zero_add]
    cases cs with | nil => simp | cons c rest =>
      rw [wordLast_eq_coe_getLast (by simp : List.replicate (c :: rest).length l ≠ []),
        List.getLast_replicate]; simp

/-- For `M ≠ 0`, every `T : TreeM M` has `T.1.children ≠ []`, so `treeCdes T.1 = sumNodeCdes T.1`.
-/
theorem treeCdes_eq_sumNodeCdes_of_ne_zero {M : Multiset ℕ} (hM : M ≠ 0) (T : TreeM M) :
    treeCdes T.1 = sumNodeCdes T.1 := by
  apply treeCdes_of_children_ne_nil; intro hemp
  have hpre := (isTreeM_iff.mp T.2).2.2.1; have hlbl := (isTreeM_iff.mp T.2).2.1
  cases hT : T.1 with | node l cs =>
    rw [hT, OrderedTree.children_node] at hemp; subst hemp
    rw [hT, OrderedTree.label_node] at hlbl; subst hlbl
    rw [hT, OrderedTree.preOrderLabels_leaf] at hpre
    change (0 ::ₘ (0 : Multiset ℕ)) = 0 ::ₘ M at hpre
    exact hM ((Multiset.cons_inj_right 0).mp hpre).symm

/-! ### 3. Distinctness of Odd Children and Stars-and-Bars Fiber Bijection -/

private lemma coe_preOrderLabels_le_of_mem_children {α : Type*} {t c : OrderedTree α}
    (hc : c ∈ t.children) :
    (c.preOrderLabels : Multiset α) ≤ (t.preOrderLabels.tail : Multiset α) := by
  classical cases t with | node _ cs =>
    refine Multiset.le_iff_count.mpr fun a ↦ ?_
    rw [Multiset.coe_count, Multiset.coe_count, OrderedTree.preOrderLabels_node, List.tail_cons,
      List.count_flatten, List.map_map]
    exact apply_le_sum_map hc (f := fun d ↦ d.preOrderLabels.count a)

private lemma preOrderLabels_tail_le_coe {α : Type*} (t : OrderedTree α) :
    (t.preOrderLabels.tail : Multiset α) ≤ (t.preOrderLabels : Multiset α) := by
  cases t; rw [OrderedTree.preOrderLabels_node, List.tail_cons, ← Multiset.cons_coe]
  exact Multiset.le_cons_self _ _

private lemma mem_preOrderLabels_tail_iff {α : Type*} {x : α} {t : OrderedTree α} :
    x ∈ t.preOrderLabels.tail ↔ ∃ c ∈ t.children, x ∈ c.preOrderLabels := by
  cases t; simp [OrderedTree.preOrderLabels_node, List.mem_flatten]

private def IsRootedSubtreeValid (M : Multiset ℕ) : Bool → OrderedTree ℕ → Prop
  | false, .node u cs => HasValidTreeLevels M false (.node u cs) ∧
    ((OrderedTree.node u cs).preOrderLabels.tail : Multiset ℕ) ≤ M ∧ (∀ c ∈ cs, c.label ≠ u)
  | true, .node l cs => HasValidTreeLevels M true (.node l cs) ∧
    ((OrderedTree.node l cs).preOrderLabels : Multiset ℕ) ≤ M

private lemma isRootedSubtreeValid_treeM {M : Multiset ℕ} (T : TreeM M) :
    IsRootedSubtreeValid M false T.1 := by
  obtain ⟨_, hlbl, hpre, hval⟩ := isTreeM_iff.mp T.2
  cases hT : T.1 with | node u cs =>
    rw [hT, OrderedTree.label_node] at hlbl; subst hlbl; rw [hT] at hpre hval
    have htail : ((OrderedTree.node 0 cs).preOrderLabels.tail : Multiset ℕ) = M := by
      apply (Multiset.cons_inj_right 0).mp; rw [Multiset.cons_coe]
      simpa [OrderedTree.preOrderLabels_node] using hpre
    refine ⟨hval, htail.le, fun c hc ↦ Nat.ne_of_gt ?_⟩
    exact ((hasValidTreeLevels_true_iff M c).mp
      ((hasValidTreeLevels_false_node M 0 cs).mp hval c hc)).1

private lemma isRootedSubtreeValid_child_true {M : Multiset ℕ} {u : ℕ} {cs : List (OrderedTree ℕ)}
    (h : IsRootedSubtreeValid M false (.node u cs)) {c : OrderedTree ℕ} (hc : c ∈ cs) :
    IsRootedSubtreeValid M true c := by
  cases hc_eq : c with | node l ds =>
    dsimp only [IsRootedSubtreeValid]; rw [← hc_eq]
    exact ⟨(hasValidTreeLevels_false_node M u cs).mp h.1 c hc,
      (coe_preOrderLabels_le_of_mem_children (t := .node u cs) hc).trans h.2.1⟩

private lemma isRootedSubtreeValid_child_false {M : Multiset ℕ} {l : ℕ} {cs : List (OrderedTree ℕ)}
    (h : IsRootedSubtreeValid M true (.node l cs)) {d : OrderedTree ℕ} (hd : d ∈ cs) :
    IsRootedSubtreeValid M false d := by
  obtain ⟨_, _, hcs⟩ := (hasValidTreeLevels_true_node M l cs).mp h.1
  have hsum_gen : ∀ (es : List (OrderedTree ℕ)), (∀ e ∈ es, e.label = l) →
      es.length + (es.map fun e ↦ e.preOrderLabels.tail.count l).sum ≤
        ((es.map OrderedTree.preOrderLabels).flatten).count l := by
    intro es hes; induction es with | nil => simp | cons e es ih =>
      have he_lbl := hes e (.head _)
      have he_pre : e.preOrderLabels.count l = 1 + e.preOrderLabels.tail.count l := by
        cases e; rw [OrderedTree.label_node] at he_lbl; subst he_lbl
        rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.count_cons_self]; omega
      have hes' := ih fun x hx ↦ hes x (.tail _ hx)
      simp only [List.length_cons, List.map_cons, List.flatten_cons, List.count_append,
        List.sum_cons] at hes' ⊢; omega
  have hsum := hsum_gen cs fun e he ↦ (hcs e he).1; rw [List.count_flatten, List.map_map] at hsum
  have hcnt := Multiset.count_le_of_le l h.2
  rw [Multiset.coe_count, OrderedTree.preOrderLabels_node, List.count_cons_self,
    List.count_flatten, List.map_map] at hcnt
  have hd0 : d.preOrderLabels.tail.count l = 0 := by
    have := apply_le_sum_map hd (f := fun e : OrderedTree ℕ ↦ e.preOrderLabels.tail.count l); omega
  cases hd_eq : d with | node u ds =>
    have hres : IsRootedSubtreeValid M false (.node u ds) := by
      dsimp only [IsRootedSubtreeValid]; refine ⟨hd_eq ▸ (hcs d hd).2, ?_, fun c hc heq ↦ ?_⟩
      · rw [← hd_eq]; exact (preOrderLabels_tail_le_coe d).trans
          ((coe_preOrderLabels_le_of_mem_children (t := .node l cs) hd).trans
            ((preOrderLabels_tail_le_coe (.node l cs)).trans h.2))
      · have : 0 < d.preOrderLabels.tail.count l := List.count_pos_iff.mpr
          (mem_preOrderLabels_tail_iff.mpr ⟨c, hd_eq ▸ OrderedTree.children_node u ds ▸ hc,
            (heq.trans (hd_eq ▸ (hcs d hd).1)) ▸ c.label_mem_preOrderLabels⟩)
        omega
    exact hd_eq ▸ hres

private lemma nodup_map_label_aux (M : Multiset ℕ) : ∀ cs : List (OrderedTree ℕ),
    (∀ c ∈ cs, HasValidTreeLevels M true c) →
    ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) ≤ M →
    (cs.map OrderedTree.label).Nodup
  | [], _, _ => by simp
  | c :: rest, hval, hsub => by
    rw [List.map_cons, List.nodup_cons]
    have hle_r : ((rest.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) ≤ M := le_trans
      (by rw [List.map_cons, List.flatten_cons, ← Multiset.coe_add]; exact le_add_self) hsub
    refine ⟨fun hmem ↦ ?_, nodup_map_label_aux M rest (fun d hd ↦ hval d (.tail _ hd)) hle_r⟩
    obtain ⟨d, hd, hdl⟩ := List.mem_map.mp hmem
    have hs1 : HasValidTreeLevels M false (.node 0 [c]) :=
      (hasValidTreeLevels_false_node M 0 [c]).mpr fun _ h ↦
        (List.mem_singleton.mp h) ▸ hval c (.head _)
    have hs1_sub : ((OrderedTree.node 0 [c]).preOrderLabels.tail : Multiset ℕ) ≤ M := by
      refine le_trans ?_ hsub
      rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.map_singleton,
        List.flatten_singleton, List.map_cons, List.flatten_cons, ← Multiset.coe_add]
      exact le_self_add
    have hcnt_c := count_subtree_eq_of_hasValidTreeLevels hs1 hs1_sub (x := c.label)
      (mem_preOrderLabels_tail_iff.mpr ⟨c, .head _, c.label_mem_preOrderLabels⟩)
    rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.map_singleton,
      List.flatten_singleton] at hcnt_c
    have hd_le : (d.preOrderLabels : Multiset ℕ) ≤
        ((rest.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) := by
      simpa [OrderedTree.preOrderLabels_node] using
        coe_preOrderLabels_le_of_mem_children (t := .node 0 rest) hd
    have hd_pos : 1 ≤ (d.preOrderLabels : Multiset ℕ).count c.label :=
      Multiset.count_pos.mpr (Multiset.mem_coe.mpr (hdl ▸ d.label_mem_preOrderLabels))
    have := Multiset.count_le_of_le c.label hd_le
    have hm := Multiset.count_le_of_le c.label hsub
    rw [List.map_cons, List.flatten_cons, ← Multiset.coe_add, Multiset.count_add] at hm; omega

private lemma nodup_map_label_of_isRootedSubtreeValid {M : Multiset ℕ} {u : ℕ}
    {cs : List (OrderedTree ℕ)} (h : IsRootedSubtreeValid M false (.node u cs)) :
    (cs.map OrderedTree.label).Nodup :=
  nodup_map_label_aux M cs ((hasValidTreeLevels_false_node M u cs).mp h.1)
    (by simpa [OrderedTree.preOrderLabels_node] using h.2.1)

private lemma label_eq_some_stripHalfEdges {c : OrderedTree (Option ℕ)} (hc : c.label.isSome) :
    c.label = some (stripHalfEdges c).label := by
  cases c with | node lbl _ => cases lbl <;> simp_all [stripHalfEdges_node]

private lemma map_label_stripHalfEdges {cs' : List (OrderedTree (Option ℕ))}
    (hSome : ∀ c ∈ cs', c.label.isSome) :
    cs'.filterMap OrderedTree.label = (cs'.map stripHalfEdges).map OrderedTree.label := by
  induction cs' with | nil => rfl | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.filterMap_cons,
      label_eq_some_stripHalfEdges (hSome c (.head _))]
    exact congrArg (_ :: ·) (ih fun d hd ↦ hSome d (.tail _ hd))

private def interleaveHalfEdges :
    List (OrderedTree (Option ℕ)) → List ℕ → List (OrderedTree (Option ℕ))
  | [], [n0] => List.replicate n0 (.node none [])
  | c :: cs, n0 :: ns => List.replicate n0 (.node none []) ++ c :: interleaveHalfEdges cs ns
  | _, _ => []

private def extractGapCounts : List (OrderedTree (Option ℕ)) → List ℕ
  | [] => [0]
  | .node none _ :: rest => match extractGapCounts rest with
    | [] => [1] | k :: ks => (k + 1) :: ks
  | .node (some _) _ :: rest => 0 :: extractGapCounts rest

private lemma extractGapCounts_length : ∀ cs : List (OrderedTree (Option ℕ)),
    (extractGapCounts cs).length = (cs.filter (·.label.isSome)).length + 1
  | [] => rfl
  | .node none _ :: rest => by
    rw [List.filter_cons_of_neg (by simp), extractGapCounts]
    have ih := extractGapCounts_length rest; cases h : extractGapCounts rest <;> simp_all
  | .node (some _) _ :: rest => by
    rw [List.filter_cons_of_pos (by simp), extractGapCounts, List.length_cons,
      extractGapCounts_length rest, List.length_cons]

private lemma filter_isSome_interleaveHalfEdges :
    ∀ (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ),
      (∀ c ∈ cs, c.label.isSome) → ns.length = cs.length + 1 →
      (interleaveHalfEdges cs ns).filter (·.label.isSome) = cs
  | [], [n0], _, _ => by simp [interleaveHalfEdges]
  | c :: cs, n0 :: ns, hSome, hlen => by
    rw [interleaveHalfEdges, List.filter_append, List.filter_replicate,
      ite_eq_right_iff.mpr (by simp), List.nil_append,
      List.filter_cons_of_pos (by simpa using hSome c (.head _)),
      filter_isSome_interleaveHalfEdges cs ns (fun d hd ↦ hSome d (.tail _ hd)) (by simp_all)]

private lemma mem_interleaveHalfEdges {cs : List (OrderedTree (Option ℕ))} {ns : List ℕ}
    {x : OrderedTree (Option ℕ)} (hx : x ∈ interleaveHalfEdges cs ns) :
    x = .node none [] ∨ x ∈ cs := by
  induction cs generalizing ns with
  | nil =>
    rcases ns with _ | ⟨n0, _ | _⟩ <;> simp only [interleaveHalfEdges, List.not_mem_nil] at hx
    exact Or.inl (List.mem_replicate.mp hx).2
  | cons c rest ih =>
    rcases ns with _ | ⟨n0, ns'⟩ <;> [simp [interleaveHalfEdges] at hx; skip]
    rw [interleaveHalfEdges, List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with ⟨_, rfl⟩ | rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (.head _)
    · exact (ih hrest).imp id (.tail _)

private lemma sum_halfEdgeCount_interleaveHalfEdges :
    ∀ (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ), ns.length = cs.length + 1 →
      ((interleaveHalfEdges cs ns).map halfEdgeCount).sum = ns.sum + (cs.map halfEdgeCount).sum
  | [], [n0], _ => by simp [interleaveHalfEdges]
  | c :: cs, n0 :: ns, hlen => by
    rw [interleaveHalfEdges, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, halfEdgeCount_none_leaf, smul_eq_mul, mul_one, List.map_cons,
      List.sum_cons, sum_halfEdgeCount_interleaveHalfEdges cs ns (by simp_all), List.sum_cons,
      List.map_cons, List.sum_cons]; omega

private lemma interleave_extractGapCounts : ∀ cs : List (OrderedTree (Option ℕ)),
    (∀ c ∈ cs, c.label = none → c.children = []) →
    interleaveHalfEdges (cs.filter (·.label.isSome)) (extractGapCounts cs) = cs
  | [], _ => rfl
  | .node none sub :: rest, hNone => by
    have hsub : sub = [] := hNone (.node none sub) (.head _) rfl; subst hsub
    have ih := interleave_extractGapCounts rest (fun d hd ↦ hNone d (.tail _ hd))
    rw [List.filter_cons_of_neg (by simp), extractGapCounts]
    cases hrest : extractGapCounts rest with
    | nil => have := extractGapCounts_length rest; rw [hrest] at this; simp at this
    | cons k ks =>
      rw [hrest] at ih; cases hflt : rest.filter (·.label.isSome) with
      | nil =>
        have hlen := extractGapCounts_length rest; rw [hrest, hflt] at hlen
        have hks : ks = [] := by simp_all
        subst hks; rw [hflt] at ih
        simp only [interleaveHalfEdges, List.replicate_succ] at ih ⊢; exact congrArg _ ih
      | cons c ys =>
        rw [hflt] at ih
        simp only [interleaveHalfEdges, List.replicate_succ, List.cons_append] at ih ⊢
        exact congrArg _ ih
  | .node (some v) sub :: rest, hNone => by
    have ih := interleave_extractGapCounts rest (fun d hd ↦ hNone d (.tail _ hd))
    rw [List.filter_cons_of_pos (by simp), extractGapCounts, interleaveHalfEdges,
      List.replicate_zero, List.nil_append, ih]

private lemma extractGapCounts_replicate_append (k : ℕ) (xs : List (OrderedTree (Option ℕ))) :
    extractGapCounts (List.replicate k (.node none []) ++ xs) =
      match extractGapCounts xs with | [] => [k] | a :: as => (k + a) :: as := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append]; cases h : extractGapCounts xs with
    | nil => have := extractGapCounts_length xs; rw [h] at this; simp at this | cons _ _ => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, extractGapCounts, ih]
    cases extractGapCounts xs with | nil => rfl | cons a as => simp [Nat.add_right_comm]

private lemma extractGapCounts_interleaveHalfEdges :
    ∀ (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ),
      (∀ c ∈ cs, c.label.isSome) → ns.length = cs.length + 1 →
      extractGapCounts (interleaveHalfEdges cs ns) = ns
  | [], [n0], _, _ => by
    simpa [interleaveHalfEdges, extractGapCounts] using extractGapCounts_replicate_append n0 []
  | c :: cs, n0 :: ns, hSome, hlen => by
    cases hc : c with | node lbl sub =>
      have hlbl : lbl.isSome = true := by simpa [hc] using hSome c (.head _)
      cases lbl with | none => simp at hlbl | some v =>
        rw [interleaveHalfEdges, extractGapCounts_replicate_append, extractGapCounts,
          extractGapCounts_interleaveHalfEdges cs ns (fun d hd ↦ hSome d (.tail _ hd))
            (by simp_all)]; simp

private lemma halfEdgeCompartments_replicate_none_append (k : ℕ)
    (xs : List (OrderedTree (Option ℕ))) :
    halfEdgeCompartments (List.replicate k (.node none []) ++ xs) =
      List.replicate k [] ++ halfEdgeCompartments xs := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, List.cons_append, halfEdgeCompartments_none_leaf_cons, ih,
      List.replicate_succ, List.cons_append]

private lemma halfEdgeCompartments_interleave_cons_zero (c : OrderedTree (Option ℕ))
    (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ) (v : ℕ) (hv : c.label = some v) :
    ∃ comp0 restComps,
      halfEdgeCompartments (interleaveHalfEdges (c :: cs) (0 :: ns)) = comp0 :: restComps ∧
        ∃ tailVs, comp0.filterMap OrderedTree.label = v :: tailVs := by
  cases c with | node lbl sub =>
    rw [OrderedTree.label_node] at hv; subst hv
    rw [interleaveHalfEdges, List.replicate_zero, List.nil_append, halfEdgeCompartments_some_cons]
    cases hcomp : halfEdgeCompartments (interleaveHalfEdges cs ns) with
    | nil => exact False.elim (halfEdgeCompartments_ne_nil _ hcomp)
    | cons comp0 restComps =>
      exact ⟨.node (some v) sub :: comp0, restComps, rfl, comp0.filterMap OrderedTree.label,
        by simp⟩

private lemma pairwise_compartments_interleave_iff :
    ∀ (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ),
      (∀ c ∈ cs, c.label.isSome) → (cs.filterMap OrderedTree.label).Nodup →
      (hlen : ns.length = cs.length + 1) →
      (∀ comp ∈ halfEdgeCompartments (interleaveHalfEdges cs ns),
        (comp.filterMap OrderedTree.label).Pairwise (· < ·)) ↔
      (∀ (k : Fin (cs.length - 1)),
        (cs[k.val + 1]'(by have := k.isLt; omega)).label <
          (cs[k.val]'(by have := k.isLt; omega)).label →
          1 ≤ ns[k.val + 1]'(by have := k.isLt; omega))
  | [], [n0], _, _, _ => by
    rw [interleaveHalfEdges, ← List.append_nil (List.replicate n0 _),
      halfEdgeCompartments_replicate_none_append, halfEdgeCompartments_nil]
    refine ⟨fun _ k ↦ Fin.elim0 k, fun _ comp hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hr | hn
    · rw [List.mem_replicate] at hr; simp [hr.2]
    · simp [List.mem_singleton.mp hn]
  | [c], [n0, n1], hSome, _, _ => by
    cases hc : c with | node lbl sub =>
      have hlbl : lbl.isSome = true := by simpa [hc] using hSome c (.head _)
      cases lbl with | none => simp at hlbl | some v =>
        rw [interleaveHalfEdges, halfEdgeCompartments_replicate_none_append,
          halfEdgeCompartments_some_cons, interleaveHalfEdges,
          ← List.append_nil (List.replicate n1 (OrderedTree.node none [])),
          halfEdgeCompartments_replicate_none_append, halfEdgeCompartments_nil]
        refine ⟨fun _ k ↦ Fin.elim0 k, fun _ comp hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hr | hcons
        · rw [List.mem_replicate] at hr; simp [hr.2]
        · cases n1 with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.mem_singleton] at hcons
            subst hcons; simp
          | succ k =>
            simp only [List.replicate_succ, List.cons_append, List.mem_cons] at hcons
            rcases hcons with rfl | h2
            · simp
            · rcases List.mem_append.mp h2 with h1 | h3
              · rw [List.mem_replicate] at h1; simp [h1.2]
              · simp [List.mem_singleton.mp h3]
  | c0 :: c1 :: rest, n0 :: n1 :: ns, hSome, hNodup, hlen => by
    have hc0_some : c0.label.isSome = true := hSome c0 (.head _)
    cases hlbl0 : c0.label with | none => simp [hlbl0] at hc0_some | some v0 =>
      have hc1_some : c1.label.isSome = true := hSome c1 (.tail _ (.head _))
      cases hlbl1 : c1.label with | none => simp [hlbl1] at hc1_some | some v1 =>
        have hNodup_tail : ((c1 :: rest).filterMap OrderedTree.label).Nodup := by
          rw [List.filterMap_cons_some (f := OrderedTree.label) hlbl0, List.nodup_cons] at hNodup
          exact hNodup.2
        have hv01 : v0 ≠ v1 := by
          rw [List.filterMap_cons_some (f := OrderedTree.label) hlbl0,
            List.filterMap_cons_some (f := OrderedTree.label) hlbl1, List.nodup_cons] at hNodup
          exact fun h ↦ hNodup.1 (h ▸ .head _)
        have ih := pairwise_compartments_interleave_iff (c1 :: rest) (n1 :: ns)
          (fun d hd ↦ hSome d (.tail _ hd)) hNodup_tail (by simp_all)
        have hcomp_eq : halfEdgeCompartments (interleaveHalfEdges (c0 :: c1 :: rest)
            (n0 :: n1 :: ns)) = List.replicate n0 [] ++
              halfEdgeCompartments (c0 :: interleaveHalfEdges (c1 :: rest) (n1 :: ns)) := by
          rw [interleaveHalfEdges, halfEdgeCompartments_replicate_none_append]
        have h_split : (∀ comp ∈ halfEdgeCompartments (interleaveHalfEdges (c0 :: c1 :: rest)
              (n0 :: n1 :: ns)), (comp.filterMap OrderedTree.label).Pairwise (· < ·)) ↔
            (v1 < v0 → 1 ≤ n1) ∧ ∀ comp ∈ halfEdgeCompartments
              (interleaveHalfEdges (c1 :: rest) (n1 :: ns)),
                (comp.filterMap OrderedTree.label).Pairwise (· < ·) := by
          rw [hcomp_eq]; simp only [List.mem_append, List.mem_replicate]
          by_cases hn1 : 1 ≤ n1
          · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn1
            let ys := List.replicate m (.node none []) ++ c1 :: interleaveHalfEdges rest ns
            have hys : interleaveHalfEdges (c1 :: rest) (n1 :: ns) = .node none [] :: ys := by
              rw [interleaveHalfEdges, hm, List.replicate_succ, List.cons_append]
            have hys2 : halfEdgeCompartments (c0 :: .node none [] :: ys) =
                [c0] :: halfEdgeCompartments ys := by
              cases hc0 : c0 with | node _ _ =>
                rw [hc0, OrderedTree.label_node] at hlbl0; subst hlbl0
                rw [halfEdgeCompartments_some_cons, halfEdgeCompartments_none_leaf_cons]
            rw [hys, hys2, halfEdgeCompartments_none_leaf_cons]; constructor
            · intro H; refine ⟨fun _ ↦ hn1, fun comp hc ↦ ?_⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp
              · exact H comp (Or.inr (.tail _ hc'))
            · rintro ⟨_, H⟩ comp (⟨_, rfl⟩ | hc)
              · simp
              · rcases List.mem_cons.mp hc with rfl | hc'
                · simp [hlbl0]
                · exact H comp (.tail _ hc')
          · have hn1_zero : n1 = 0 := by omega
            subst hn1_zero; obtain ⟨comp0, restComps, hcs1, _, hcomp0⟩ :=
              halfEdgeCompartments_interleave_cons_zero c1 rest ns v1 hlbl1
            cases hc0 : c0 with | node lbl0 sub0 =>
              rw [hc0, OrderedTree.label_node] at hlbl0; subst hlbl0
              rw [halfEdgeCompartments_some_cons, hcs1]; constructor
              · intro H; have H0 := H (.node (some v0) sub0 :: comp0) (Or.inr (.head _))
                rw [List.filterMap_cons_some (f := OrderedTree.label) rfl, hcomp0,
                  List.pairwise_cons] at H0
                refine ⟨fun hlt ↦ absurd (lt_trans (H0.1 v1 (.head _)) hlt) (lt_irrefl v0),
                  fun comp hc ↦ ?_⟩
                rcases List.mem_cons.mp hc with rfl | hr
                · rw [hcomp0]; exact H0.2
                · exact H comp (Or.inr (.tail _ hr))
              · rintro ⟨Himp, H⟩ comp (⟨_, rfl⟩ | hc)
                · simp
                · rcases List.mem_cons.mp hc with rfl | hr
                  · have Hc := H comp0 (.head _); rw [hcomp0, List.pairwise_cons] at Hc
                    rw [List.filterMap_cons_some (f := OrderedTree.label) rfl, hcomp0,
                      List.pairwise_cons]
                    have hv01' : v0 < v1 := by
                      have : ¬ v1 < v0 := fun h ↦ by have := Himp h; omega
                      omega
                    refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hv01')
                      (fun hxt ↦ lt_trans hv01' (Hc.1 x hxt)), List.pairwise_cons.mpr Hc⟩
                  · exact H comp (.tail _ hr)
        rw [h_split, ih]
        refine ⟨fun ⟨h1, hr⟩ k ↦ Fin.cases (fun hlt ↦ h1 (by
          simp only [Fin.val_zero, zero_add, List.getElem_cons_succ, List.getElem_cons_zero,
            hlbl0, hlbl1, Option.some_lt_some] at hlt; exact hlt)) hr k,
          fun H ↦ ⟨fun hlt ↦ H ⟨0, by simp⟩ (by simp [hlbl0, hlbl1, hlt]), fun k ↦ H k.succ⟩⟩

private lemma head?_interleaveHalfEdges {cs : List (OrderedTree (Option ℕ))} {ns : List ℕ}
    (hc : cs ≠ []) (hlen : ns.length = cs.length + 1) :
    (interleaveHalfEdges cs ns).head? =
      if 1 ≤ ns.head (List.ne_nil_of_length_pos (by omega)) then some (.node none [])
      else some (cs.head hc) := by
  cases cs with | nil => contradiction | cons c rest => cases ns with
  | nil => simp at hlen | cons n0 ns' =>
    rw [interleaveHalfEdges, List.head_cons]; by_cases hn : 1 ≤ n0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hk, List.replicate_succ, List.cons_append,
        List.head?_cons]
    · have hn0 : n0 = 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), hn0, List.replicate_zero,
        List.nil_append, List.head?_cons, List.head_cons]

private lemma getLast?_interleaveHalfEdges :
    ∀ (cs : List (OrderedTree (Option ℕ))) (ns : List ℕ) (hc : cs ≠ [])
      (hlen : ns.length = cs.length + 1),
      (interleaveHalfEdges cs ns).getLast? =
        if 1 ≤ ns.getLast (List.ne_nil_of_length_pos (by omega)) then some (.node none [])
        else some (cs.getLast hc)
  | [], _, hc, _ => absurd rfl hc
  | [c], [n0, n1], _, _ => by
    rw [interleaveHalfEdges, interleaveHalfEdges, List.getLast_singleton,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
    by_cases hn : 1 ≤ n1
    · have hne : (List.replicate n1 (OrderedTree.node none []) : List (OrderedTree (Option ℕ)))
          ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
        show List.replicate n0 (OrderedTree.node none []) ++
            c :: List.replicate n1 (OrderedTree.node none []) =
          (List.replicate n0 (OrderedTree.node none []) ++ [c]) ++
            List.replicate n1 (OrderedTree.node none []) by simp,
        List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate,
        ite_eq_right_iff.mpr (by omega)]
    · have hn1 : n1 = 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), hn1, List.replicate_zero,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
  | c0 :: c1 :: rest, n0 :: n1 :: ns, _, hlen => by
    have ih := getLast?_interleaveHalfEdges (c1 :: rest) (n1 :: ns) (List.cons_ne_nil c1 rest)
      (by simp_all)
    have hne : c0 :: interleaveHalfEdges (c1 :: rest) (n1 :: ns) ≠ [] := List.cons_ne_nil _ _
    have hne_sub : interleaveHalfEdges (c1 :: rest) (n1 :: ns) ≠ [] := by
      rw [interleaveHalfEdges]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [interleaveHalfEdges, List.getLast?_append_of_ne_nil _ hne,
      show c0 :: interleaveHalfEdges (c1 :: rest) (n1 :: ns) =
        [c0] ++ interleaveHalfEdges (c1 :: rest) (n1 :: ns) from rfl,
      List.getLast?_append_of_ne_nil _ hne_sub]
    simpa [List.getLast_cons (List.cons_ne_nil c1 rest),
      List.getLast_cons (List.cons_ne_nil n1 ns)] using ih

private lemma isValidHalfEdgeChildren_interleave_iff
    {u : ℕ} {cs : List (OrderedTree ℕ)} {cs' : List (OrderedTree (Option ℕ))} {ns : List ℕ}
    (hSome : ∀ c ∈ cs', c.label.isSome) (hMap : cs'.map stripHalfEdges = cs)
    (hNodup : (cs.map OrderedTree.label).Nodup) (hNeU : ∀ c ∈ cs, c.label ≠ u)
    (hlen : ns.length = cs.length + 1) :
    IsValidHalfEdgeChildren u (interleaveHalfEdges cs' ns) ↔
      ∀ j : Fin (cs.length + 1), isForcedSlot u cs j = true → 1 ≤ ns[j.val] := by
  have hNodup' : (cs'.filterMap OrderedTree.label).Nodup :=
    map_label_stripHalfEdges hSome ▸ hMap ▸ hNodup
  rw [isValidHalfEdgeChildren_iff]
  have hNone : ∀ c ∈ interleaveHalfEdges cs' ns, c.label = none → c.children = [] :=
    fun c hc hcl ↦ (mem_interleaveHalfEdges hc).elim (fun h ↦ by rw [h]; rfl)
      fun hc' ↦ by have := hSome c hc'; simp [hcl] at this
  cases cs' with
  | nil =>
    have hcs : cs = [] := by simpa using hMap.symm
    subst hcs; cases ns with | nil => simp at hlen | cons n0 ns0 =>
      have hns0 : ns0 = [] := by simp_all
      subst hns0; refine ⟨fun _ j hj ↦ by simp at hj, fun _ ↦ ⟨hNone, ?_, ?_, ?_⟩⟩
      · exact (pairwise_compartments_interleave_iff [] [n0] hSome hNodup' hlen).mpr
          fun k ↦ Fin.elim0 k
      · cases n0 <;> simp [interleaveHalfEdges, List.head?_replicate]
      · cases n0 <;> simp [interleaveHalfEdges, List.getLast?_replicate]
  | cons c0 rest =>
    have hcs_ne : cs ≠ [] := fun h ↦ by rw [h] at hMap; simp at hMap
    obtain ⟨s0, srest, rfl⟩ := List.exists_cons_of_ne_nil hcs_ne
    have hlen_s : srest.length = rest.length := by
      have := congrArg List.length hMap
      simp only [List.length_map, List.length_cons] at this; omega
    have hcs_lbl : ∀ (i : ℕ) (hi : i < (c0 :: rest).length), (c0 :: rest)[i].label =
        some ((s0 :: srest)[i]'(by simp only [List.length_cons] at hi ⊢; omega)).label := by
      intro i hi; have hget := getElem_eq_of_eq hMap (i := i) (by simpa using hi)
        (by simp only [List.length_cons] at hi ⊢; omega)
      rw [List.getElem_map] at hget; rw [← hget]
      exact label_eq_some_stripHalfEdges (hSome (c0 :: rest)[i] (List.getElem_mem hi))
    have hlbl0 := hcs_lbl 0 (by simp); have hlbl_last := hcs_lbl rest.length (by simp)
    have hne0 : (s0 :: srest)[0].label ≠ u := hNeU s0 (.head _)
    have hne_last : ((s0 :: srest)[rest.length]'(by simp; omega)).label ≠ u :=
      hNeU _ (List.getElem_mem (by simp; omega))
    have hlen' : ns.length = rest.length + 2 := by simp only [List.length_cons] at hlen; omega
    have hns_pos : 0 < ns.length := by omega
    have hns_last_lt : rest.length + 1 < ns.length := by omega
    have hhead : (∀ c ∈ (interleaveHalfEdges (c0 :: rest) ns).head?,
        ∀ v : ℕ, c.label = some v → u < v) ↔ ((s0 :: srest)[0].label < u → 1 ≤ ns[0]) := by
      rw [head?_interleaveHalfEdges (List.cons_ne_nil c0 rest) (by simp [hlen']),
        List.head_eq_getElem]
      by_cases hn0 : 1 ≤ ns[0]
      · simp [hn0]
      · simp only [hn0, ↓reduceIte, Option.mem_def, Option.some.injEq, forall_eq',
          List.head_eq_getElem, hlbl0]
        exact ⟨fun hu hlt ↦ absurd (lt_trans hu hlt) (lt_irrefl _),
          fun h ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ h hlt) hne0.symm⟩
    have hlast : (∀ c ∈ (interleaveHalfEdges (c0 :: rest) ns).getLast?,
        ∀ v : ℕ, c.label = some v → v < u) ↔
        (u < ((s0 :: srest)[rest.length]'(by simp; omega)).label →
          1 ≤ ns[rest.length + 1]'hns_last_lt) := by
      rw [getLast?_interleaveHalfEdges (c0 :: rest) ns (List.cons_ne_nil c0 rest)
        (by simp [hlen']), List.getLast_eq_getElem]
      have hlen_m : ns.length - 1 = rest.length + 1 := by omega
      simp only [hlen_m]; by_cases hnl : 1 ≤ ns[rest.length + 1]'hns_last_lt
      · simp [hnl]
      · simp only [hnl, ↓reduceIte, Option.mem_def, Option.some.injEq, forall_eq',
          List.getLast_eq_getElem, List.length_cons, Nat.add_sub_cancel, hlbl_last]
        exact ⟨fun hu hlt ↦ absurd (lt_trans hu hlt) (lt_irrefl _),
          fun h ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ h hlt) hne_last⟩
    rw [and_iff_right hNone, pairwise_compartments_interleave_iff (c0 :: rest) ns hSome hNodup'
      (by simp [hlen']), hhead, hlast]; constructor
    · rintro ⟨hcomp, hhd, hlt⟩ j hj; by_cases hj0 : j.val = 0
      · simp only [hj0]; apply hhd
        rw [show j = 0 from Fin.ext hj0, isForcedSlot_cons_zero, decide_eq_true_eq] at hj; exact hj
      · by_cases hjl : j.val = srest.length + 1
        · simp only [hjl, hlen_s]; apply hlt
          rw [show j = Fin.last (srest.length + 1) from Fin.ext hjl, isForcedSlot_cons_last,
            List.getLast_eq_getElem, decide_eq_true_eq] at hj
          simp only [List.length_cons, Nat.add_sub_cancel, hlen_s] at hj; exact hj
        · have hjlt : j.val < srest.length + 2 := j.isLt
          have hjb : j.val - 1 < (c0 :: rest).length - 1 := by simp; omega
          have hj_forced : ((s0 :: srest)[j.val]'(by simp; omega)).label <
              ((s0 :: srest)[j.val - 1]'(by simp; omega)).label := by
            rw [isForcedSlot_cons_mid hj0 hjl, decide_eq_true_eq] at hj; exact hj
          have h1 := hcs_lbl j.val (by simp; omega); have h2 := hcs_lbl (j.val - 1) (by simp; omega)
          have hk := hcomp ⟨j.val - 1, hjb⟩ (by
            simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            rw [h1, h2, Option.some_lt_some]; exact hj_forced)
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hk
    · intro H; refine ⟨fun k hk ↦ ?_, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · have hk_lt := k.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at hk_lt
        have h1 := hcs_lbl (k.val + 1) (by simp only [List.length_cons]; omega)
        have h2 := hcs_lbl k.val (by simp only [List.length_cons]; omega)
        rw [h1, h2, Option.some_lt_some] at hk
        have hk_lt2 : k.val + 1 < (s0 :: srest).length + 1 := by simp; omega
        have hk0 : (⟨k.val + 1, hk_lt2⟩ : Fin ((s0 :: srest).length + 1)).val ≠ 0 := by simp
        have hkl : (⟨k.val + 1, hk_lt2⟩ : Fin ((s0 :: srest).length + 1)).val ≠
            srest.length + 1 := by simp; omega
        exact H ⟨k.val + 1, hk_lt2⟩
          (by rw [isForcedSlot_cons_mid hk0 hkl, decide_eq_true_eq]; exact hk)
      · exact H 0 (by rw [isForcedSlot_cons_zero, decide_eq_true_eq]; exact hlt)
      · have hl := H (Fin.last (srest.length + 1)) (by
          rw [isForcedSlot_cons_last, List.getLast_eq_getElem, decide_eq_true_eq]
          simp only [List.length_cons, Nat.add_sub_cancel, hlen_s]; exact hlt)
        simp only [Fin.val_last, hlen_s] at hl; exact hl

private lemma halfEdge_label_of_strip {M : Multiset ℕ} {b : Bool} {t : OrderedTree (Option ℕ)}
    {s : OrderedTree ℕ} (hval : HasValidHalfEdgeLevels M b t) (hstr : stripHalfEdges t = s)
    (hpos : b = true → 0 < s.label) : t.label = some s.label := by
  cases t with | node lbl ds => cases lbl with
  | none => cases b with
    | false => exact False.elim ((hasValidHalfEdgeLevels_false_none M ds).mp hval)
    | true =>
      have hleaf := (stripHalfEdges_aux M (.node none ds) true hval).1 rfl rfl
      rw [hleaf] at hstr; have : (stripHalfEdges (.node none [])).label = 0 := by
        simp [stripHalfEdges_node]
      rw [hstr] at this; have := hpos rfl; omega
  | some u =>
    rw [stripHalfEdges_node, Option.getD_some] at hstr
    rw [← hstr, OrderedTree.label_node, OrderedTree.label_node]

private lemma forall₂_of_map_strip {Q : OrderedTree (Option ℕ) → Prop}
    {cs : List (OrderedTree ℕ)} {ds : List (OrderedTree (Option ℕ))}
    (hq : ∀ d ∈ ds, Q d) (hmap : ds.map stripHalfEdges = cs) :
    List.Forall₂ (fun c d ↦ Q d ∧ stripHalfEdges d = c) cs ds := by
  subst hmap; induction ds with | nil => exact .nil | cons d rest ih =>
    exact .cons ⟨hq d (.head _), rfl⟩ (ih fun x hx ↦ hq x (.tail _ hx))

private lemma map_strip_of_forall₂ {Q : OrderedTree (Option ℕ) → Prop}
    {cs : List (OrderedTree ℕ)} {ds : List (OrderedTree (Option ℕ))}
    (h : List.Forall₂ (fun c d ↦ Q d ∧ stripHalfEdges d = c) cs ds) :
    (∀ d ∈ ds, Q d) ∧ ds.map stripHalfEdges = cs := by
  induction h with
  | nil => exact ⟨(fun _ h ↦ False.elim (by cases h)), rfl⟩
  | cons h1 _ ih =>
    exact ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ h1.1) (ih.1 d), by simp [h1.2, ih.2]⟩

private lemma isSome_of_forall₂_strip {M : Multiset ℕ} {cs : List (OrderedTree ℕ)}
    {cs' : List (OrderedTree (Option ℕ))} (hpos : ∀ c ∈ cs, 0 < c.label)
    (h : List.Forall₂ (fun c d ↦ HasValidHalfEdgeLevels M true d ∧ stripHalfEdges d = c) cs cs') :
    ∀ d ∈ cs', d.label.isSome := by
  intro d hd; obtain ⟨hval, hmap⟩ := map_strip_of_forall₂ h
  have hd_mem : stripHalfEdges d ∈ cs := hmap ▸ List.mem_map.mpr ⟨d, hd, rfl⟩
  simp [halfEdge_label_of_strip (hval d hd) rfl fun _ ↦ hpos _ hd_mem]

private lemma sum_arrowCongr_fin {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℕ) : (∑ i : β, Equiv.arrowCongr e (Equiv.refl ℕ) f i) = ∑ j : α, f j := by
  refine (Fintype.sum_equiv e f _ fun j ↦ ?_).symm; simp [Equiv.arrowCongr_apply]

private lemma sum_sumArrow_finSumFin {m n : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ) :
    (∑ i : Fin (m + n), Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℕ)
      ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) ℕ).symm (f, g)) i) =
    (∑ i : Fin m, f i) + ∑ j : Fin n, g j := by
  rw [sum_arrowCongr_fin finSumFinEquiv, Fintype.sum_sum_type]; rfl

private noncomputable def listLiftEquiv (f : OrderedTree ℕ → ℕ)
    (P : OrderedTree ℕ → OrderedTree (Option ℕ) → Prop) :
    ∀ cs : List (OrderedTree ℕ),
      (∀ c ∈ cs, {d : OrderedTree (Option ℕ) // P c d} ≃ (Fin (f c) → ℕ)) →
      {ds : List (OrderedTree (Option ℕ)) // List.Forall₂ P cs ds} ≃ (Fin (cs.map f).sum → ℕ)
  | [], _ =>
    { toFun := fun _ i ↦ Fin.elim0 i, invFun := fun _ ↦ ⟨[], .nil⟩
      left_inv := fun ⟨_, h⟩ ↦ Subtype.ext (List.forall₂_nil_left_iff.mp h).symm
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | c :: cs, he =>
    let eSplit : {ds : List (OrderedTree (Option ℕ)) // List.Forall₂ P (c :: cs) ds} ≃
        {d : OrderedTree (Option ℕ) // P c d} ×
          {ds : List (OrderedTree (Option ℕ)) // List.Forall₂ P cs ds} :=
      { toFun := fun ⟨ds, h⟩ ↦ match ds with
          | [] => False.elim (by cases h)
          | d :: ds' => ⟨⟨d, (List.forall₂_cons.mp h).1⟩, ⟨ds', (List.forall₂_cons.mp h).2⟩⟩
        invFun := fun ⟨d, ds⟩ ↦ ⟨d.1 :: ds.1, .cons d.2 ds.2⟩
        left_inv := fun ⟨ds, h⟩ ↦ by cases ds with | nil => exact False.elim (by cases h) | _ => rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    Equiv.trans (eSplit.trans (Equiv.prodCongr (he c (.head _))
        (listLiftEquiv f P cs fun d hd ↦ he d (.tail _ hd))))
      ((Equiv.sumArrowEquivProdArrow (Fin (f c)) (Fin (cs.map f).sum) ℕ).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℕ)))

private lemma sum_listLiftEquiv (f g : OrderedTree ℕ → ℕ)
    (P : OrderedTree ℕ → OrderedTree (Option ℕ) → Prop) :
    ∀ (cs : List (OrderedTree ℕ))
      (he : ∀ c ∈ cs, {d : OrderedTree (Option ℕ) // P c d} ≃ (Fin (f c) → ℕ)),
      (∀ (c : OrderedTree ℕ) (hc : c ∈ cs) (d : {d : OrderedTree (Option ℕ) // P c d}),
        halfEdgeCount d.1 = (∑ i, he c hc d i) + g c) →
      ∀ (ds : {ds : List (OrderedTree (Option ℕ)) // List.Forall₂ P cs ds}),
        (ds.1.map halfEdgeCount).sum = (∑ i, listLiftEquiv f P cs he ds i) + (cs.map g).sum
  | [], _, _, ⟨[], .nil⟩ => by simp
  | c :: cs, he, hcnt, ⟨d :: ds', .cons h1 h2⟩ => by
    have ih := sum_listLiftEquiv f g P cs (fun x hx ↦ he x (.tail _ hx))
      (fun x hx ↦ hcnt x (.tail _ hx)) ⟨ds', h2⟩
    have hsum_eq : ∑ i : Fin ((c :: cs).map f).sum,
          listLiftEquiv f P (c :: cs) he ⟨d :: ds', .cons h1 h2⟩ i =
        (∑ i, he c (.head _) ⟨d, h1⟩ i) +
          ∑ i, listLiftEquiv f P cs (fun x hx ↦ he x (.tail _ hx)) ⟨ds', h2⟩ i := by
      rw [listLiftEquiv]; exact sum_sumArrow_finSumFin _ _
    simp only [List.map_cons, List.sum_cons, hcnt c (.head _) ⟨d, h1⟩, ih, hsum_eq]; omega

private lemma strip_extractGapCounts {M : Multiset ℕ} {u : ℕ}
    {cs : List (OrderedTree ℕ)} {ds : List (OrderedTree (Option ℕ))}
    (hs : IsRootedSubtreeValid M false (.node u cs))
    (ht_val : HasValidHalfEdgeLevels M false (.node (some u) ds))
    (ht_str : stripHalfEdges (.node (some u) ds) = .node u cs) :
    (ds.filter (·.label.isSome)).map stripHalfEdges = cs ∧
    interleaveHalfEdges (ds.filter (·.label.isSome)) (extractGapCounts ds) = ds ∧
    (extractGapCounts ds).length = cs.length + 1 ∧
    ∀ j : Fin (cs.length + 1), ∀ (hj : j.val < (extractGapCounts ds).length),
      isForcedSlot u cs j = true → 1 ≤ (extractGapCounts ds)[j.val]'hj := by
  have hval_ds := (hasValidHalfEdgeLevels_false_some M u ds).mp ht_val
  have hstr_ds : (ds.filter (·.label.isSome)).map stripHalfEdges = cs := by
    rw [stripHalfEdges_node, Option.getD_some, OrderedTree.node.injEq] at ht_str; exact ht_str.2
  have hinter : interleaveHalfEdges (ds.filter (·.label.isSome)) (extractGapCounts ds) = ds :=
    interleave_extractGapCounts ds (isValidHalfEdgeChildren_iff.mp hval_ds.1).1
  have hlen_ns : (extractGapCounts ds).length = cs.length + 1 := by
    rw [extractGapCounts_length, ← hstr_ds, List.length_map]
  have hforced := (isValidHalfEdgeChildren_interleave_iff
    (fun _ hc ↦ (List.mem_filter.mp hc).2) hstr_ds
    (nodup_map_label_of_isRootedSubtreeValid hs) hs.2.2 hlen_ns).mp
    (by have h := hval_ds.1; rwa [← hinter] at h)
  exact ⟨hstr_ds, hinter, hlen_ns, fun j _ hj ↦ hforced j hj⟩

private lemma forall₂_strip_true_props {M : Multiset ℕ} {l : ℕ} :
    ∀ (es : List (OrderedTree ℕ)) (fs : List (OrderedTree (Option ℕ))),
      List.Forall₂ (fun c d ↦ HasValidHalfEdgeLevels M false d ∧ stripHalfEdges d = c) es fs →
      (∀ c ∈ es, c.label = l) →
      fs.length = es.length ∧ fs.filter (·.label.isSome) = fs ∧ fs.map stripHalfEdges = es ∧
      ∀ d ∈ fs, d.label = some l ∧ HasValidHalfEdgeLevels M false d
  | _, _, .nil, _ => ⟨rfl, rfl, rfl, (fun _ h ↦ False.elim (by cases h))⟩
  | _, _, .cons h1 hrest, hes => by
    have ih := forall₂_strip_true_props _ _ hrest fun x hx ↦ hes x (.tail _ hx)
    have hdl := halfEdge_label_of_strip h1.1 h1.2 (fun h ↦ by cases h)
    rw [hes _ (.head _)] at hdl
    exact ⟨by simp [ih.1], by simp [hdl, ih.2.1], by simp [h1.2, ih.2.2.1],
      fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ ⟨hdl, h1.1⟩) (ih.2.2.2 d)⟩

private noncomputable def halfEdgeLiftEquivAux (M : Multiset ℕ) :
    ∀ (b : Bool) (s : OrderedTree ℕ), IsRootedSubtreeValid M b s →
      {t : OrderedTree (Option ℕ) // HasValidHalfEdgeLevels M b t ∧ stripHalfEdges t = s} ≃
        (Fin (evenSlotCount b s) → ℕ)
  | false, .node u cs, hs =>
    let hNodup := nodup_map_label_of_isRootedSubtreeValid hs
    let hpos_cs : ∀ c ∈ cs, 0 < c.label := fun c hc ↦
      ((hasValidTreeLevels_true_iff M c).mp
        ((hasValidTreeLevels_false_node M u cs).mp hs.1 c hc)).1
    let P := fun c d ↦ HasValidHalfEdgeLevels M true d ∧ stripHalfEdges d = c
    let eList := listLiftEquiv (evenSlotCount true) P cs
      fun c hc ↦ halfEdgeLiftEquivAux M true c (isRootedSubtreeValid_child_true hs hc)
    let eNode :
        {t : OrderedTree (Option ℕ) //
          HasValidHalfEdgeLevels M false t ∧ stripHalfEdges t = .node u cs} ≃
        ((Fin (cs.length + 1) → ℕ) ×
          {cs' : List (OrderedTree (Option ℕ)) // List.Forall₂ P cs cs'}) :=
      { toFun := fun ⟨t, ht_val, ht_str⟩ ↦ by
          have hlbl := halfEdge_label_of_strip ht_val ht_str (fun h ↦ by cases h)
          cases t with | node lbl ds =>
            rw [OrderedTree.label_node] at hlbl; subst hlbl
            have hval_ds := (hasValidHalfEdgeLevels_false_some M u ds).mp ht_val
            obtain ⟨hstr_ds, _, hlen_ns, _⟩ := strip_extractGapCounts hs ht_val ht_str
            exact (fun j : Fin (cs.length + 1) ↦
                (extractGapCounts ds)[j.val]'(by omega) - if isForcedSlot u cs j then 1 else 0,
              ⟨ds.filter (·.label.isSome),
                forall₂_of_map_strip (fun c hc ↦ hval_ds.2 c (List.mem_filter.mp hc).1) hstr_ds⟩)
        invFun := fun ⟨v0, ⟨cs', hcs'⟩⟩ ↦ by
          obtain ⟨hval_cs', hstr_ds⟩ := map_strip_of_forall₂ hcs'
          have hsome := isSome_of_forall₂_strip hpos_cs hcs'
          let ns := List.ofFn fun j : Fin (cs.length + 1) ↦
            v0 j + if isForcedSlot u cs j then 1 else 0
          have hlen_ns : ns.length = cs.length + 1 := by simp [ns]
          have hforced : ∀ j : Fin (cs.length + 1), isForcedSlot u cs j = true → 1 ≤ ns[j.val] :=
            fun j hj ↦ by simp only [ns, List.getElem_ofFn, hj, ↓reduceIte]; omega
          have hvis := (isValidHalfEdgeChildren_interleave_iff
            hsome hstr_ds hNodup hs.2.2 hlen_ns).mpr hforced
          have hval_ds : ∀ c ∈ interleaveHalfEdges cs' ns, HasValidHalfEdgeLevels M true c :=
            fun c hc ↦ (mem_interleaveHalfEdges hc).elim
              (· ▸ hasValidHalfEdgeLevels_true_none_leaf M) (hval_cs' c)
          have hstr : stripHalfEdges (.node (some u) (interleaveHalfEdges cs' ns)) =
              .node u cs := by
            rw [stripHalfEdges_node, Option.getD_some, filter_isSome_interleaveHalfEdges cs' ns
              hsome (by rw [hlen_ns, ← hstr_ds, List.length_map]), hstr_ds]
          exact ⟨.node (some u) (interleaveHalfEdges cs' ns),
            (hasValidHalfEdgeLevels_false_some M u _).mpr ⟨hvis, hval_ds⟩, hstr⟩
        left_inv := fun ⟨t, ht_val, ht_str⟩ ↦ by
          ext : 1; have hlbl := halfEdge_label_of_strip ht_val ht_str (fun h ↦ by cases h)
          cases t with | node lbl ds =>
            rw [OrderedTree.label_node] at hlbl; subst hlbl
            obtain ⟨_, hinter, hlen_ns, hforced⟩ := strip_extractGapCounts hs ht_val ht_str
            have hns_eq : List.ofFn (fun j : Fin (cs.length + 1) ↦
                ((extractGapCounts ds)[j.val]'(by omega) - if isForcedSlot u cs j then 1 else 0) +
                if isForcedSlot u cs j then 1 else 0) = extractGapCounts ds := by
              refine List.ext_getElem (by simp [hlen_ns]) fun i hi _ ↦ ?_
              have hi' : i < cs.length + 1 := by simp only [List.length_ofFn] at hi; exact hi
              simp only [List.getElem_ofFn]; split_ifs with hif
              · have := hforced ⟨i, hi'⟩ (by omega) hif; dsimp only at this; omega
              · omega
            change OrderedTree.node (some u) (interleaveHalfEdges (ds.filter (·.label.isSome)) _) =
              OrderedTree.node (some u) ds
            rw [hns_eq, hinter]
        right_inv := fun ⟨v0, ⟨cs', hcs'⟩⟩ ↦ by
          have hsome := isSome_of_forall₂_strip hpos_cs hcs'
          have hstr_ds := (map_strip_of_forall₂ hcs').2
          have hlen_ns : (List.ofFn fun j : Fin (cs.length + 1) ↦
              v0 j + if isForcedSlot u cs j then 1 else 0).length = cs'.length + 1 := by
            rw [List.length_ofFn, ← hstr_ds, List.length_map]
          refine Prod.ext ?_ (Subtype.ext (filter_isSome_interleaveHalfEdges cs' _ hsome hlen_ns))
          ext j
          have heq := extractGapCounts_interleaveHalfEdges cs'
            (List.ofFn fun k : Fin (cs.length + 1) ↦
              v0 k + if isForcedSlot u cs k then 1 else 0) hsome hlen_ns
          have hj := getElem_eq_of_eq heq (i := j.val)
            (by rw [heq, List.length_ofFn]; exact j.isLt) (by rw [List.length_ofFn]; exact j.isLt)
          rw [List.getElem_ofFn] at hj; dsimp only; rw [hj, Fin.eta]; omega }
    Equiv.trans (eNode.trans (Equiv.prodCongr (Equiv.refl _) eList))
      (Equiv.trans ((Equiv.sumArrowEquivProdArrow (Fin (cs.length + 1))
        (Fin (cs.map (evenSlotCount true)).sum) ℕ).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℕ)))
        (Equiv.arrowCongr (finCongr (evenSlotCount_false_node u cs).symm) (Equiv.refl ℕ)))
  | true, .node l cs, hs =>
    let hl_pos := ((hasValidTreeLevels_true_node M l cs).mp hs.1).1
    let P := fun c d ↦ HasValidHalfEdgeLevels M false d ∧ stripHalfEdges d = c
    let eList := listLiftEquiv (evenSlotCount false) P cs
      fun c hc ↦ halfEdgeLiftEquivAux M false c (isRootedSubtreeValid_child_false hs hc)
    let eNode :
        {t : OrderedTree (Option ℕ) //
          HasValidHalfEdgeLevels M true t ∧ stripHalfEdges t = .node l cs} ≃
        {ds : List (OrderedTree (Option ℕ)) // List.Forall₂ P cs ds} :=
      { toFun := fun ⟨t, ht_val, ht_str⟩ ↦ by
          have hlbl := halfEdge_label_of_strip ht_val ht_str (fun _ ↦ by simpa using hl_pos)
          cases t with | node lbl ds =>
            rw [OrderedTree.label_node] at hlbl; subst hlbl
            obtain ⟨_, _, hds'⟩ := (hasValidHalfEdgeLevels_true_some M l ds).mp ht_val
            have hflt : ds.filter (·.label.isSome) = ds :=
              List.filter_eq_self.mpr fun c hc ↦ by simp [(hds' c hc).1]
            have hmap : ds.map stripHalfEdges = cs := by
              rw [stripHalfEdges_node, Option.getD_some, hflt, OrderedTree.node.injEq] at ht_str
              exact ht_str.2
            exact ⟨ds, forall₂_of_map_strip (fun c hc ↦ (hds' c hc).2) hmap⟩
        invFun := fun ⟨ds, hds⟩ ↦ by
          obtain ⟨_, hlen_cs, hcs⟩ := (hasValidTreeLevels_true_node M l cs).mp hs.1
          have ha := forall₂_strip_true_props cs ds hds fun c hc ↦ (hcs c hc).1
          exact ⟨.node (some l) ds, (hasValidHalfEdgeLevels_true_some M l ds).mpr
            ⟨hl_pos, by omega, ha.2.2.2⟩,
            by rw [stripHalfEdges_node, Option.getD_some, ha.2.1, ha.2.2.1]⟩
        left_inv := fun ⟨t, ht_val, ht_str⟩ ↦ by
          ext : 1
          have hlbl := halfEdge_label_of_strip ht_val ht_str (fun _ ↦ by simpa using hl_pos)
          cases t with | node lbl ds => rw [OrderedTree.label_node] at hlbl; subst hlbl; rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    (eNode.trans eList).trans
      (Equiv.arrowCongr (finCongr (evenSlotCount_true_node l cs).symm) (Equiv.refl ℕ))
termination_by _ s _ => sizeOf s
decreasing_by
  all_goals
    have hc := List.sizeOf_lt_of_mem ‹_ ∈ cs›
    simp only [OrderedTree.node.sizeOf_spec]; omega

private lemma halfEdgeCount_liftEquivAux (M : Multiset ℕ) :
    ∀ (b : Bool) (s : OrderedTree ℕ) (hs : IsRootedSubtreeValid M b s)
      (t : {t : OrderedTree (Option ℕ) // HasValidHalfEdgeLevels M b t ∧ stripHalfEdges t = s}),
      halfEdgeCount t.1 = (∑ i, halfEdgeLiftEquivAux M b s hs t i) + sumNodeCdes s
  | false, .node u cs, hs, ⟨t, ht_val, ht_str⟩ => by
    have hlbl := halfEdge_label_of_strip ht_val ht_str (fun h ↦ by cases h)
    rw [OrderedTree.label_node] at hlbl
    cases t with | node lbl ds =>
      rw [OrderedTree.label_node] at hlbl; subst hlbl
      have hval_ds := (hasValidHalfEdgeLevels_false_some M u ds).mp ht_val
      let cs' := ds.filter (·.label.isSome)
      obtain ⟨hstr_ds, hinter, hlen_ns, hforced⟩ := strip_extractGapCounts hs ht_val ht_str
      have heq_ds_sum : halfEdgeCount (.node (some u) ds) =
          (extractGapCounts ds).sum + (cs'.map halfEdgeCount).sum := by
        rw [halfEdgeCount_node, ite_eq_right_iff.mpr (by simp), zero_add]
        conv_lhs => rw [← hinter]
        rw [sum_halfEdgeCount_interleaveHalfEdges cs' _
          (by rw [hlen_ns, ← hstr_ds, List.length_map])]
      have hv0_sum : (∑ j : Fin (cs.length + 1),
          ((extractGapCounts ds)[j.val]'(by omega) - if isForcedSlot u cs j then 1 else 0)) +
          nodeCdes (.node u cs) = (extractGapCounts ds).sum := by
        rw [← card_isForcedSlot_eq_nodeCdes u cs, Finset.card_filter,
          ← Finset.sum_add_distrib, ← Fin.sum_univ_getElem (l := extractGapCounts ds)]
        refine Fintype.sum_equiv (finCongr hlen_ns).symm
          (fun j : Fin (cs.length + 1) ↦
            ((extractGapCounts ds)[j.val]'(by omega) -
              if isForcedSlot u cs j = true then 1 else 0) +
            if isForcedSlot u cs j = true then 1 else 0)
          (fun i ↦ (extractGapCounts ds)[i.val]) fun j ↦ ?_
        by_cases hj : isForcedSlot u cs j = true
        · have hj1 := hforced j (by omega) hj
          simp only [hj, ↓reduceIte, finCongr_symm_apply, Fin.val_cast]; omega
        · simp [hj]
      have hfa := forall₂_of_map_strip (fun c hc ↦ hval_ds.2 c (List.mem_filter.mp hc).1) hstr_ds
      have ih_children := sum_listLiftEquiv (evenSlotCount true) sumNodeCdes _ cs
        (fun c hc ↦ halfEdgeLiftEquivAux M true c (isRootedSubtreeValid_child_true hs hc))
        (fun c hc d ↦ halfEdgeCount_liftEquivAux M true c (isRootedSubtreeValid_child_true hs hc) d)
        ⟨cs', hfa⟩
      have h_all_sum :
          ∑ i : Fin (evenSlotCount false (.node u cs)),
            halfEdgeLiftEquivAux M false (.node u cs) hs ⟨.node (some u) ds, ht_val, ht_str⟩ i =
          (∑ j : Fin (cs.length + 1),
            ((extractGapCounts ds)[j.val]'(by omega) - if isForcedSlot u cs j then 1 else 0)) +
            ∑ i, listLiftEquiv (evenSlotCount true) _ cs
              (fun c hc ↦ halfEdgeLiftEquivAux M true c (isRootedSubtreeValid_child_true hs hc))
              ⟨cs', hfa⟩ i := by
        rw [halfEdgeLiftEquivAux]
        dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
        rw [sum_arrowCongr_fin, sum_sumArrow_finSumFin]; rfl
      change halfEdgeCount (.node (some u) ds) = _
      rw [heq_ds_sum, h_all_sum, sumNodeCdes_node, ih_children, ← hv0_sum]; omega
  | true, .node l cs, hs, ⟨t, ht_val, ht_str⟩ => by
    have hl_pos := ((hasValidTreeLevels_true_node M l cs).mp hs.1).1
    have hlbl := halfEdge_label_of_strip ht_val ht_str (fun _ ↦ by simpa using hl_pos)
    rw [OrderedTree.label_node] at hlbl
    cases t with | node lbl ds =>
      rw [OrderedTree.label_node] at hlbl; subst hlbl
      obtain ⟨_, _, hds'⟩ := (hasValidHalfEdgeLevels_true_some M l ds).mp ht_val
      have hflt : ds.filter (·.label.isSome) = ds :=
        List.filter_eq_self.mpr fun c hc ↦ by simp [(hds' c hc).1]
      have hmap : ds.map stripHalfEdges = cs := by
        rw [stripHalfEdges_node, Option.getD_some, hflt, OrderedTree.node.injEq] at ht_str
        exact ht_str.2
      have hfa := forall₂_of_map_strip (fun c hc ↦ (hds' c hc).2) hmap
      have h_all_sum :
          ∑ i : Fin (evenSlotCount true (.node l cs)),
            halfEdgeLiftEquivAux M true (.node l cs) hs ⟨.node (some l) ds, ht_val, ht_str⟩ i =
          ∑ i, listLiftEquiv (evenSlotCount false) _ cs
            (fun c hc ↦ halfEdgeLiftEquivAux M false c (isRootedSubtreeValid_child_false hs hc))
            ⟨ds, hfa⟩ i := by
        rw [halfEdgeLiftEquivAux]; dsimp only [Equiv.trans_apply]; rw [sum_arrowCongr_fin]; rfl
      have ih_children := sum_listLiftEquiv (evenSlotCount false) sumNodeCdes _ cs
        (fun c hc ↦ halfEdgeLiftEquivAux M false c (isRootedSubtreeValid_child_false hs hc))
        (fun c hc d ↦ halfEdgeCount_liftEquivAux M false c
          (isRootedSubtreeValid_child_false hs hc) d) ⟨ds, hfa⟩
      change halfEdgeCount (.node (some l) ds) = _
      rw [halfEdgeCount_node, ite_eq_right_iff.mpr (by simp), zero_add, ih_children, ← h_all_sum,
        sumNodeCdes_node, nodeCdes_eq_zero_of_hasValidTreeLevels_true hs.1, zero_add]

private noncomputable def halfEdgeFiberEquiv {M : Multiset ℕ} (hM_pos : ∀ x ∈ M, 0 < x)
    (hM_ne : M ≠ 0) (m : ℕ) (T : TreeM M) :
    {t : HalfEdgeTree M m // stripHalfEdges t.1 = T.1} ≃
      {v : Fin (M.card + 1) → ℕ // ∑ i, v i + treeCdes T.1 = m} :=
  let hs := isRootedSubtreeValid_treeM T
  let hslots : evenSlotCount false T.1 = M.card + 1 := evenSlotCount_treeM T
  let hcdes : treeCdes T.1 = sumNodeCdes T.1 := treeCdes_eq_sumNodeCdes_of_ne_zero hM_ne T
  let eSub : {t : HalfEdgeTree M m // stripHalfEdges t.1 = T.1} ≃
      {t : {t : OrderedTree (Option ℕ) //
        HasValidHalfEdgeLevels M false t ∧ stripHalfEdges t = T.1} // halfEdgeCount t.1 = m} :=
    { toFun := fun ⟨⟨t, ht⟩, hstr⟩ ↦
        ⟨⟨t, (isHalfEdgeTree_iff.mp ht).2.2.2.2, hstr⟩, (isHalfEdgeTree_iff.mp ht).2.2.2.1⟩
      invFun := fun ⟨⟨t, hval, hstr⟩, hcnt⟩ ↦
        have hlbl : t.label = some 0 := by
          have := halfEdge_label_of_strip hval hstr (fun h ↦ by cases h)
          rwa [(isTreeM_iff.mp T.2).2.1] at this
        have haux := (stripHalfEdges_aux M t false hval).2 0 hlbl
        ⟨⟨t, isHalfEdgeTree_iff.mpr ⟨hM_pos, hlbl, by rw [← haux.1, hstr]; exact
          (isTreeM_iff.mp T.2).2.2.1, hcnt, hval⟩⟩, hstr⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eLift := halfEdgeLiftEquivAux M false T.1 hs
  let eFin := Equiv.arrowCongr (finCongr hslots) (Equiv.refl ℕ)
  eSub.trans
    { toFun := fun t ↦ ⟨eFin (eLift t.1), by
        have h1 := halfEdgeCount_liftEquivAux M false T.1 hs t.1
        rw [sum_arrowCongr_fin, hcdes, ← h1, t.2]⟩
      invFun := fun v ↦ ⟨eLift.symm (eFin.symm v.1), by
        have h1 := halfEdgeCount_liftEquivAux M false T.1 hs (eLift.symm (eFin.symm v.1))
        have h2 : ∑ i, eLift (eLift.symm (eFin.symm v.1)) i = ∑ i, v.1 i := by
          rw [Equiv.apply_symm_apply]; exact (sum_arrowCongr_fin (finCongr hslots) _).symm
        rw [h1, h2, ← hcdes, v.2]⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }

private def weakCompEquivSym (d r : ℕ) :
    {v : Fin d → ℕ // ∑ i, v i = r} ≃ Sym (Fin d) r where
  toFun v := ⟨∑ i : Fin d, Multiset.replicate (v.1 i) i, by rw [Multiset.card_sum]; simp [v.2]⟩
  invFun s := ⟨fun i ↦ s.1.count i, by
    rw [← Finset.sum_subset (Finset.subset_univ s.1.toFinset) fun x _ hx ↦
      Multiset.count_eq_zero.mpr (by simpa using hx), Multiset.toFinset_sum_count_eq, s.2]⟩
  left_inv v := by ext i; dsimp only; rw [Multiset.count_sum']; simp [Multiset.count_replicate]
  right_inv s := by
    ext j; dsimp only [Sym.val_eq_coe, Sym.coe_mk]
    rw [Multiset.count_sum']; simp [Multiset.count_replicate]

/-- Stars-and-bars formula for `Fintype.card (HalfEdgeTree M m)` summed over `T : TreeM M`. -/
theorem card_halfEdgeTree_eq_sum_treeM (R : Type*) [Semiring R] {M : Multiset ℕ}
    (hM_pos : ∀ x ∈ M, 0 < x) (hM_ne : M ≠ 0) (m : ℕ) :
    (Fintype.card (HalfEdgeTree M m) : R) =
      ∑ t : TreeM M,
        if treeCdes t.1 ≤ m then ((M.card + m - treeCdes t.1).choose M.card : R) else 0 := by
  have hfib :
      HalfEdgeTree M m ≃ Σ T : TreeM M, {t : HalfEdgeTree M m // stripHalfEdges t.1 = T.1} :=
    (Equiv.sigmaFiberEquiv (fun t : HalfEdgeTree M m ↦
      (⟨stripHalfEdges t.1, isTreeM_stripHalfEdges t.2⟩ : TreeM M))).symm.trans
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
  have hcard_nat : Fintype.card (HalfEdgeTree M m) =
      ∑ t : TreeM M, if treeCdes t.1 ≤ m then (M.card + m - treeCdes t.1).choose M.card else 0 := by
    rw [Fintype.card_congr hfib, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs with hle
    · have hsub : {t : HalfEdgeTree M m // stripHalfEdges t.1 = T.1} ≃
          Sym (Fin (M.card + 1)) (m - treeCdes T.1) :=
        (halfEdgeFiberEquiv hM_pos hM_ne m T).trans
          ((Equiv.subtypeEquivRight fun v ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩).trans
            (weakCompEquivSym (M.card + 1) (m - treeCdes T.1)))
      rw [Fintype.card_congr hsub, Sym.card_sym_eq_choose, Fintype.card_fin]
      have hadd : M.card + 1 + (m - treeCdes T.1) - 1 = M.card + (m - treeCdes T.1) := by omega
      rw [hadd, add_comm M.card (m - treeCdes T.1), Nat.choose_symm_add]; congr 1; omega
    · have hemp : IsEmpty {t : HalfEdgeTree M m // stripHalfEdges t.1 = T.1} :=
        ⟨fun t ↦ let ⟨_, hv⟩ := halfEdgeFiberEquiv hM_pos hM_ne m T t; hle (by omega)⟩
      exact Fintype.card_eq_zero
  rw [hcard_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp

/-- Generating function bridge for `\mathcal{T}^*_{\mathcal{M}, m}` over `TreeM M` (`multis.tex`
L333-334). -/
theorem gf_halfEdgeTree_eq_sum_treeM (R : Type*) [CommRing R] {M : Multiset ℕ}
    (hM_pos : ∀ x ∈ M, 0 < x) (hM_ne : M ≠ 0) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (M.card + 1) *
        PowerSeries.mk (fun m ↦ (Fintype.card (HalfEdgeTree M m) : R)) =
      ((∑ t : TreeM M, Polynomial.X ^ treeCdes t.1 : R[X]) : R⟦X⟧) := by
  have hmk : PowerSeries.mk (fun m ↦ (Fintype.card (HalfEdgeTree M m) : R)) =
      (∑ t : TreeM M, (PowerSeries.X : R⟦X⟧) ^ treeCdes t.1) *
        (PowerSeries.invOneSubPow R (M.card + 1)).val := by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext m
    rw [PowerSeries.coeff_mk, card_halfEdgeTree_eq_sum_treeM R hM_pos hM_ne m, Finset.sum_mul,
      map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk]; congr 2; omega
    · rfl
  rw [hmk, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, mul_left_comm, Units.inv_val, mul_one,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]


end
end Papers.arxiv_2106_04347
