module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2106_04348.TreeDefs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Rotate

/-!
# Local Subtree-Editing Operations on Ordered Labeled Trees

This module provides subtree-editing combinators (`modifyAt`, `replaceAt`, `dropLastChildAt`,
`appendChildAt`) at Dewey addresses on `OrderedTree`, together with their position, subtree,
label-multiset, even-level leaf, and additive cyclic-statistic identities under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_04348.modifyAt`, `Papers.arxiv_2106_04348.replaceAt`,
  `Papers.arxiv_2106_04348.dropLastChildAt`, `Papers.arxiv_2106_04348.appendChildAt`: local
  subtree-editing operations at Dewey addresses.
* `Papers.arxiv_2106_04348.subtreeAt_modifyAt_prefix`,
  `Papers.arxiv_2106_04348.mem_positions_modifyAt_append_iff`,
  `Papers.arxiv_2106_04348.subtreeAt_modifyAt_append`,
  `Papers.arxiv_2106_04348.mem_positions_modifyAt_of_not_prefix`,
  `Papers.arxiv_2106_04348.subtreeAt_modifyAt_of_incomp`: position and subtree preservation under
  `modifyAt`.
* `Papers.arxiv_2106_04348.labels_modifyAt`, `Papers.arxiv_2106_04348.eleaf_modifyAt_odd`,
  `Papers.arxiv_2106_04348.treeStat_modifyAt_of_pres`,
  `Papers.arxiv_2106_04348.treeStat_modifyAt_of_ne_nil`: label-multiset, even-level leaf, and
  general additive vertex-statistic transfer lemmas.
* `Papers.arxiv_2106_04348.mem_positions_dropLastChildAt_iff`,
  `Papers.arxiv_2106_04348.mem_positions_appendChildAt_iff`,
  `Papers.arxiv_2106_04348.dropLastChildAt_appendChildAt`,
  `Papers.arxiv_2106_04348.appendChildAt_dropLastChildAt`: specialized position and inverse
  lemmas for `dropLastChildAt` and `appendChildAt`.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`), Section 2:
  subtree removal, relabeling, and reattachment infrastructure for the bijections $\psi_j$ and
  $\Psi$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### List, Prefix, and Parity Helpers -/

/-- Replacing one element of a list shifts the mapped `ℕ`-sum by the difference at that index. -/
theorem list_sum_set_add {β : Type*} (L : List β) (f : β → ℕ) {i : ℕ}
    (hi : i < L.length) (x : β) :
    ((L.set i x).map f).sum + f L[i] = (L.map f).sum + f x := by
  induction L generalizing i with
  | nil => nomatch hi
  | cons a as ih =>
    rcases i with _ | i'
    · simp; omega
    · simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih (Nat.lt_of_succ_lt_succ hi); omega

/-- Replacing one element of a list shifts the mapped `Multiset`-sum accordingly. -/
theorem multiset_listSum_set_add {α β : Type*} (L : List β) (f : β → Multiset α)
    {i : ℕ} (hi : i < L.length) (x : β) :
    ((L.set i x).map f).sum + f L[i] = (L.map f).sum + f x := by
  induction L generalizing i with
  | nil => nomatch hi
  | cons a as ih =>
    rcases i with _ | i'
    · simp [add_comm, add_left_comm]
    · simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [add_assoc, ih (Nat.lt_of_succ_lt_succ hi), ← add_assoc]

/-- Splitting a list at a valid index `l` into prefix, singleton, and suffix. -/
theorem list_split_at {α : Type*} (cs : List α) {l : ℕ} (hl : l < cs.length) :
    cs.take l ++ [cs[l]] ++ cs.drop (l + 1) = cs := by
  simp only [List.append_assoc, List.singleton_append, List.getElem_cons_drop,
    List.take_append_drop]

/-- Rotating `a :: (L ++ [b] ++ K)` by `L.length + 1` produces `b :: (K ++ [a] ++ L)`. -/
theorem list_rotate_split (a b : ℕ) (L K : List ℕ) :
    (a :: (L ++ [b] ++ K)).rotate (L.length + 1) = b :: (K ++ [a] ++ L) := by
  have h1 : a :: (L ++ [b] ++ K) = (a :: L) ++ (b :: K) := by simp [List.append_assoc]
  have h2 : b :: (K ++ [a] ++ L) = (b :: K) ++ (a :: L) := by simp [List.append_assoc]
  have hlen : (a :: L).length = L.length + 1 := by simp
  rw [h1, h2, ← hlen, List.rotate_append_length_eq]

/-- Recovering a list from a prefix `u <+: v` via `v.drop u.length`. -/
theorem prefix_eq_append_drop {α : Type*} {u v : List α} (h : u <+: v) :
    u ++ v.drop u.length = v := by
  rcases h with ⟨q, rfl⟩; simp

/-- Left cancellation of a common prefix under `<+:`. -/
theorem append_prefix_append_left_iff {α : Type*} (u a b : List α) :
    u ++ a <+: u ++ b ↔ a <+: b :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [List.append_assoc] at hw; exact List.append_cancel_left hw⟩,
   fun ⟨w, hw⟩ ↦ ⟨w, by rw [List.append_assoc, hw]⟩⟩

/-- Every prefix of a valid position in an ordered tree is a valid position. -/
theorem mem_positions_prefix {α : Type*} {T : OrderedTree α} {u p : List ℕ}
    (h : u <+: p) (hp : p ∈ T.positions) : u ∈ T.positions :=
  OrderedTree.mem_positions_of_prefix h hp

/-- If every child in `cs` has root label `r`, then `r :: cs.map OrderedTree.label` is a constant
list. -/
theorem map_rootLabel_eq_replicate_of_all {r : ℕ} {cs : List (OrderedTree ℕ)}
    (h : ∀ c ∈ cs, c.label = r) :
    r :: cs.map OrderedTree.label = List.replicate (cs.length + 1) r := by
  simp only [List.replicate_succ, List.cons.injEq, true_and]
  apply List.ext_getElem (by simp); intro i h₁ _
  simp [h (cs[i]'(by simpa using h₁)) (List.getElem_mem _)]

/-- If some element of `L` satisfies `P`, then `L.find? P` returns `some p` satisfying `P`. -/
theorem list_find?_exists {α : Type*} (L : List α) (P : α → Bool)
    (h : ∃ u ∈ L, P u = true) : ∃ p, L.find? P = some p ∧ p ∈ L ∧ P p = true := by
  induction L with
  | nil => rcases h with ⟨_, hm, _⟩; nomatch hm
  | cons x xs ih =>
    by_cases hx : P x = true
    · exact ⟨x, by simp [List.find?, hx], List.mem_cons_self, hx⟩
    · have hfx : P x = false := Bool.eq_false_iff.mpr hx
      rcases h with ⟨u, hu, hpu⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact absurd hpu hx
      · rcases ih ⟨u, hu', hpu⟩ with ⟨p, hfp, hpm, hpp⟩
        exact ⟨p, by simp [List.find?, hfx, hfp], List.mem_cons_of_mem x hpm, hpp⟩

/-- Parity deduction: if `a` and `a + (b + 1)` are odd, then `b` is odd. -/
theorem odd_of_odd_add_succ {a b : ℕ} (ha : Odd a) (hab : Odd (a + (b + 1))) : Odd b := by
  rcases ha with ⟨x, hx⟩; rcases hab with ⟨y, hy⟩; exact ⟨y - x - 1, by omega⟩

/-- Parity addition: if `a` and `b` are odd, then `a + (b + 1)` is odd. -/
theorem odd_add_succ_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (a + (b + 1)) := by
  rcases ha with ⟨x, hx⟩; rcases hb with ⟨y, hy⟩; exact ⟨x + y + 1, by omega⟩

/-! ### Local Subtree-Editing Combinators -/

/-- Applies `f` to the subtree at Dewey address `p` (leaving `T` unchanged if `p` is absent). -/
def modifyAt {α : Type*} (f : OrderedTree α → OrderedTree α) :
    List ℕ → OrderedTree α → OrderedTree α
  | [], T => f T
  | i :: p, .node lbl cs =>
    .node lbl (match cs[i]? with | some c => cs.set i (modifyAt f p c) | none => cs)

/-- Evaluation of `modifyAt` at the root address `[]`. -/
@[simp, grind =]
theorem modifyAt_nil {α : Type*} (f : OrderedTree α → OrderedTree α) (T : OrderedTree α) :
    modifyAt f [] T = f T := by rfl

/-- Evaluation of `modifyAt` at a valid child address `i :: p`. -/
theorem modifyAt_cons_of_lt {α : Type*} (f : OrderedTree α → OrderedTree α)
    {T : OrderedTree α} {i : ℕ} (hi : i < T.children.length) (p : List ℕ) :
    modifyAt f (i :: p) T =
      .node T.label (T.children.set i (modifyAt f p T.children[i])) := by
  rcases T with ⟨lbl, cs⟩; simp only [OrderedTree.children_node] at hi
  simp [modifyAt, List.getElem?_eq_getElem hi]

/-- Replaces the subtree at Dewey address `p` with `S`. -/
def replaceAt {α : Type*} (p : List ℕ) (S : OrderedTree α) (T : OrderedTree α) : OrderedTree α :=
  modifyAt (fun _ ↦ S) p T

/-- Definitional unfolding of `replaceAt`. -/
theorem replaceAt_def {α : Type*} (p : List ℕ) (S : OrderedTree α) (T : OrderedTree α) :
    replaceAt p S T = modifyAt (fun _ ↦ S) p T := by rfl

/-- Drops the rightmost child of the vertex at Dewey address `p`. -/
def dropLastChildAt {α : Type*} (p : List ℕ) (T : OrderedTree α) : OrderedTree α :=
  modifyAt (fun t ↦ .node t.label t.children.dropLast) p T

/-- Definitional unfolding of `dropLastChildAt`. -/
theorem dropLastChildAt_def {α : Type*} (p : List ℕ) (T : OrderedTree α) :
    dropLastChildAt p T = modifyAt (fun t ↦ .node t.label t.children.dropLast) p T := by rfl

/-- Appends `S` as the rightmost child of the vertex at Dewey address `p`. -/
def appendChildAt {α : Type*} (p : List ℕ) (S : OrderedTree α) (T : OrderedTree α) :
    OrderedTree α :=
  modifyAt (fun t ↦ .node t.label (t.children ++ [S])) p T

/-- Definitional unfolding of `appendChildAt`. -/
theorem appendChildAt_def {α : Type*} (p : List ℕ) (S : OrderedTree α) (T : OrderedTree α) :
    appendChildAt p S T = modifyAt (fun t ↦ .node t.label (t.children ++ [S])) p T := by rfl

/-! ### Algebraic, Position, and Subtree Laws for `modifyAt` -/

private theorem cons_mem_positions_node_iff {α : Type*} {lbl : α} {cs : List (OrderedTree α)}
    {i : ℕ} {p : List ℕ} :
    (i :: p) ∈ (OrderedTree.node lbl cs).positions ↔
      ∃ hi : i < cs.length, p ∈ cs[i].positions :=
  OrderedTree.cons_mem_positions_iff (.node lbl cs) i p

private theorem modifyAt_node_cons_of_lt {α : Type*} (f : OrderedTree α → OrderedTree α)
    (lbl : α) (cs : List (OrderedTree α)) {i : ℕ} (hi : i < cs.length) (p : List ℕ) :
    modifyAt f (i :: p) (.node lbl cs) = .node lbl (cs.set i (modifyAt f p cs[i])) := by
  simp [modifyAt, List.getElem?_eq_getElem hi]

private theorem subtreeAtPos_node_cons_of_lt {α : Type*} (lbl : α) (cs : List (OrderedTree α))
    {i : ℕ} (hi : i < cs.length) (p : List ℕ) :
    (OrderedTree.node lbl cs).subtreeAtPos (i :: p) = cs[i].subtreeAtPos p :=
  OrderedTree.subtreeAtPos_cons_of_lt (.node lbl cs) hi p

private theorem labelAtPos_node_cons_of_lt {α : Type*} (lbl : α) (cs : List (OrderedTree α))
    {i : ℕ} (hi : i < cs.length) (p : List ℕ) :
    (OrderedTree.node lbl cs).labelAtPos (i :: p) = cs[i].labelAtPos p :=
  OrderedTree.labelAtPos_cons_of_lt (.node lbl cs) hi p

/-- Applying `modifyAt id` leaves a tree unchanged. -/
theorem modifyAt_id {α : Type*} : ∀ (p : List ℕ) (T : OrderedTree α),
    modifyAt id p T = T
  | [], _ => rfl
  | i :: p, .node lbl cs => by
    simp only [modifyAt]
    cases hget : cs[i]? with
    | none => rfl
    | some c =>
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
      simp only [modifyAt_id p cs[i], List.set_getElem_self]

/-- `modifyAt` depends only on the value of `f` on `T.subtreeAtPos u`. -/
theorem modifyAt_congr_at {α : Type*} {f g : OrderedTree α → OrderedTree α}
    {u : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions)
    (hfg : f (T.subtreeAtPos u) = g (T.subtreeAtPos u)) :
    modifyAt f u T = modifyAt g u T := by
  induction u generalizing T with
  | nil => simpa [modifyAt] using hfg
  | cons i u' ih =>
    rcases (OrderedTree.cons_mem_positions_iff T i u').mp hu with ⟨hi, hu'⟩
    rw [modifyAt_cons_of_lt f hi, modifyAt_cons_of_lt g hi]
    rw [OrderedTree.subtreeAtPos_cons_of_lt T hi] at hfg
    rw [ih hu' hfg]

/-- Sequential `modifyAt` applications at the same valid address compose. -/
theorem modifyAt_modifyAt {α : Type*} (f g : OrderedTree α → OrderedTree α) :
    ∀ {u : List ℕ} {T : OrderedTree α}, u ∈ T.positions →
      modifyAt g u (modifyAt f u T) = modifyAt (g ∘ f) u T
  | [], _, _ => rfl
  | i :: u', .node lbl cs, hu => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, hu'⟩
    have hi' : i < (cs.set i (modifyAt f u' cs[i])).length := by simp [hi]
    rw [modifyAt_node_cons_of_lt f lbl cs hi, modifyAt_node_cons_of_lt (g ∘ f) lbl cs hi,
      modifyAt_node_cons_of_lt g lbl _ hi']
    simp only [List.getElem_set_self, List.set_set, modifyAt_modifyAt f g hu']

/-- `modifyAt` at a nonempty address preserves the root label. -/
theorem rootLabel_modifyAt_of_ne_nil {α : Type*} (f : OrderedTree α → OrderedTree α)
    {u : List ℕ} (hu : u ≠ []) (T : OrderedTree α) :
    (modifyAt f u T).label = T.label := by
  rcases u with _ | ⟨i, u'⟩
  · exact absurd rfl hu
  · rcases T with ⟨lbl, cs⟩; simp [modifyAt]

/-- If `f` preserves root labels, then `modifyAt f u` preserves the root label for all `u`. -/
theorem rootLabel_modifyAt_of_pres {α : Type*} {f : OrderedTree α → OrderedTree α}
    (hf : ∀ t, (f t).label = t.label) (u : List ℕ) (T : OrderedTree α) :
    (modifyAt f u T).label = T.label := by
  rcases u with _ | ⟨i, u'⟩
  · exact hf T
  · exact rootLabel_modifyAt_of_ne_nil f (List.cons_ne_nil i u') T

/-- `replaceAt` at a nonempty address commutes with `relabelRoot`. -/
theorem replaceAt_relabelRoot_of_ne_nil {α : Type*} {q : List ℕ} (hq : q ≠ [])
    (S T : OrderedTree α) (b : α) :
    replaceAt q S (T.relabelRoot b) = (replaceAt q S T).relabelRoot b := by
  rcases q with _ | ⟨i, q'⟩
  · exact absurd rfl hq
  · rcases T with ⟨lbl, cs⟩; simp [replaceAt, modifyAt]

/-- Subtree at an ancestor `p` of the modified address `p ++ q`. -/
theorem subtreeAt_modifyAt_prefix {α : Type*} (f : OrderedTree α → OrderedTree α) :
    ∀ {p q : List ℕ} {T : OrderedTree α}, p ∈ T.positions → p ++ q ∈ T.positions →
      p ∈ (modifyAt f (p ++ q) T).positions ∧
        (modifyAt f (p ++ q) T).subtreeAtPos p = modifyAt f q (T.subtreeAtPos p)
  | [], q, T, _, _ => ⟨OrderedTree.nil_mem_positions _, by simp⟩
  | i :: p', q, .node lbl cs, hp, hpq => by
    rcases cons_mem_positions_node_iff.mp hp with ⟨hi, hp'⟩
    rcases cons_mem_positions_node_iff.mp hpq with ⟨_, hpq'⟩
    rcases subtreeAt_modifyAt_prefix f hp' hpq' with ⟨hm, hsub⟩
    rw [List.cons_append, modifyAt_node_cons_of_lt f lbl cs hi]
    have hi' : i < (cs.set i (modifyAt f (p' ++ q) cs[i])).length := by simp [hi]
    refine ⟨cons_mem_positions_node_iff.mpr ⟨hi', by simpa [hi] using hm⟩, ?_⟩
    rw [subtreeAtPos_node_cons_of_lt lbl _ hi', subtreeAtPos_node_cons_of_lt lbl cs hi]
    simpa [hi] using hsub

/-- A modified valid position remains a valid position. -/
theorem mem_positions_modifyAt_self {α : Type*} (f : OrderedTree α → OrderedTree α)
    {u : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions) :
    u ∈ (modifyAt f u T).positions := by
  simpa using (subtreeAt_modifyAt_prefix f (q := []) hu (by simpa using hu)).1

/-- The subtree at the modified address `u` equals `f (T.subtreeAtPos u)`. -/
theorem subtreeAt_modifyAt_self {α : Type*} (f : OrderedTree α → OrderedTree α)
    {u : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions) :
    (modifyAt f u T).subtreeAtPos u = f (T.subtreeAtPos u) := by
  simpa [modifyAt] using (subtreeAt_modifyAt_prefix f (q := []) hu (by simpa using hu)).2

/-- Positions below `u` after `modifyAt f u` correspond to positions in `f (T.subtreeAtPos u)`. -/
theorem mem_positions_modifyAt_append_iff {α : Type*} (f : OrderedTree α → OrderedTree α)
    {u : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions) (q : List ℕ) :
    u ++ q ∈ (modifyAt f u T).positions ↔ q ∈ (f (T.subtreeAtPos u)).positions := by
  rw [OrderedTree.mem_positions_append_iff (mem_positions_modifyAt_self f hu),
    subtreeAt_modifyAt_self f hu]

/-- Subtree at `u ++ q` after `modifyAt f u`. -/
theorem subtreeAt_modifyAt_append {α : Type*} (f : OrderedTree α → OrderedTree α)
    {u : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions) (q : List ℕ) :
    (modifyAt f u T).subtreeAtPos (u ++ q) = (f (T.subtreeAtPos u)).subtreeAtPos q := by
  rw [OrderedTree.subtreeAtPos_append (mem_positions_modifyAt_self f hu),
    subtreeAt_modifyAt_self f hu]

/-- Positions not descending from `u` are preserved under `modifyAt f u`. -/
theorem mem_positions_modifyAt_of_not_prefix {α : Type*}
    (f : OrderedTree α → OrderedTree α) :
    ∀ {u p : List ℕ} {T : OrderedTree α}, u ∈ T.positions → ¬ (u <+: p) →
      (p ∈ (modifyAt f u T).positions ↔ p ∈ T.positions)
  | [], p, _, _, hnp => absurd (List.nil_prefix (l := p)) hnp
  | _ :: _, [], _, _, _ => by simp [OrderedTree.nil_mem_positions]
  | i :: u', j :: p', T, hu, hnp => by
    rcases (OrderedTree.cons_mem_positions_iff T i u').mp hu with ⟨hi, hu'⟩
    rw [modifyAt_cons_of_lt f hi, OrderedTree.cons_mem_positions_iff,
      OrderedTree.cons_mem_positions_iff]
    simp only [OrderedTree.children_node, List.length_set]
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self]
      exact exists_congr fun _ ↦
        mem_positions_modifyAt_of_not_prefix f hu' fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
    · exact exists_congr fun _ ↦ by rw [List.getElem_set_ne (Ne.symm hji)]

/-- Subtrees at positions incomparable with `u` are unchanged by `modifyAt f u`. -/
theorem subtreeAt_modifyAt_of_incomp {α : Type*} (f : OrderedTree α → OrderedTree α) :
    ∀ {u p : List ℕ} {T : OrderedTree α}, u ∈ T.positions → p ∈ T.positions →
      ¬ (u <+: p) → ¬ (p <+: u) → (modifyAt f u T).subtreeAtPos p = T.subtreeAtPos p
  | [], p, _, _, _, h1, _ => absurd (List.nil_prefix (l := p)) h1
  | _ :: _, [], _, _, _, _, h2 => absurd List.nil_prefix h2
  | i :: u', j :: p', T, hu, hp, h1, h2 => by
    rcases (OrderedTree.cons_mem_positions_iff T i u').mp hu with ⟨hi, hu'⟩
    rcases (OrderedTree.cons_mem_positions_iff T j p').mp hp with ⟨hj, hp'⟩
    rw [modifyAt_cons_of_lt f hi]
    have hj' : j < (OrderedTree.node T.label
        (T.children.set i (modifyAt f u' T.children[i]))).children.length := by simpa using hj
    rw [OrderedTree.subtreeAtPos_cons_of_lt _ hj', OrderedTree.subtreeAtPos_cons_of_lt T hj]
    by_cases hji : j = i
    · subst hji
      simp only [OrderedTree.children_node, List.getElem_set_self]
      exact subtreeAt_modifyAt_of_incomp f hu' hp'
        (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
    · simp [List.getElem_set_ne (Ne.symm hji)]

/-- If `f` preserves root labels, then `modifyAt f u` preserves the label and child-label list at
every position `p` not descending from `u`. -/
theorem children_map_rootLabel_modifyAt_of_pres {α : Type*}
    {f : OrderedTree α → OrderedTree α} (hf : ∀ t, (f t).label = t.label)
    {u p : List ℕ} {T : OrderedTree α} (hu : u ∈ T.positions) (hp : p ∈ T.positions)
    (hnp : ¬ (u <+: p)) :
    (modifyAt f u T).labelAtPos p = T.labelAtPos p ∧
      ((modifyAt f u T).subtreeAtPos p).children.map OrderedTree.label =
        (T.subtreeAtPos p).children.map OrderedTree.label := by
  by_cases hpu : p <+: u
  · rcases hpu with ⟨q, rfl⟩
    rcases q with _ | ⟨k, w⟩
    · exact absurd (by simp : p ++ [] <+: p) hnp
    · have hsub := (subtreeAt_modifyAt_prefix f hp hu).2
      have hkw := (OrderedTree.mem_positions_append_iff hp _).mp hu
      rcases (OrderedTree.cons_mem_positions_iff _ k w).mp hkw with ⟨hk, _⟩
      rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub, modifyAt_cons_of_lt f hk]
      refine ⟨by simp, ?_⟩
      simp only [OrderedTree.children_node, List.map_set, rootLabel_modifyAt_of_pres hf]
      have hrl : (T.subtreeAtPos p).children[k].label =
          ((T.subtreeAtPos p).children.map OrderedTree.label)[k]'(by simpa using hk) := by simp
      rw [hrl, List.set_getElem_self]
  · have hsub := subtreeAt_modifyAt_of_incomp f hu hp hnp hpu
    rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def]
    exact ⟨congrArg OrderedTree.label hsub, by rw [hsub]⟩

/-- When `p` and `u` are both odd-level positions with `p` a strict prefix of `u`, replacing the
subtree at `u` preserves `labelAtPos p` and `(subtreeAtPos p).children.map OrderedTree.label`. -/
theorem replaceAt_pres_of_odd_ancestor {α : Type*} {u p : List ℕ} {S T : OrderedTree α}
    (hu : u ∈ T.positions) (hp : p ∈ T.positions) (huo : Odd u.length) (hpo : Odd p.length)
    (hpu : p <+: u) (hne : p ≠ u) :
    (replaceAt u S T).labelAtPos p = T.labelAtPos p ∧
      ((replaceAt u S T).subtreeAtPos p).children.map OrderedTree.label =
        (T.subtreeAtPos p).children.map OrderedTree.label := by
  rcases hpu with ⟨q, rfl⟩
  rcases q with _ | ⟨k, w⟩
  · exact absurd (by simp) hne
  · have hw_ne : w ≠ [] := by
      rintro rfl; simp only [List.length_append, List.length_singleton] at huo
      rcases huo with ⟨x, hx⟩; rcases hpo with ⟨y, hy⟩; omega
    have hsub := (subtreeAt_modifyAt_prefix (fun _ ↦ S) hp hu).2
    have hkw := (OrderedTree.mem_positions_append_iff hp _).mp hu
    rcases (OrderedTree.cons_mem_positions_iff _ k w).mp hkw with ⟨hk, _⟩
    rw [replaceAt, OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub,
      modifyAt_cons_of_lt _ hk]
    refine ⟨by simp, ?_⟩
    simp only [OrderedTree.children_node, List.map_set, rootLabel_modifyAt_of_ne_nil _ hw_ne]
    have hrl : (T.subtreeAtPos p).children[k].label =
        ((T.subtreeAtPos p).children.map OrderedTree.label)[k]'(by simpa using hk) := by simp
    rw [hrl, List.set_getElem_self]

/-! ### Multiset, `eleaf`, and Additive Statistic Transfer under `modifyAt` -/

/-- Effect of `modifyAt f u` on the multiset of all vertex labels. -/
theorem labels_modifyAt {α : Type*} (f : OrderedTree α → OrderedTree α) :
    ∀ {u : List ℕ} {T : OrderedTree α}, u ∈ T.positions →
      (modifyAt f u T).labels + (T.subtreeAtPos u).labels = T.labels + (f (T.subtreeAtPos u)).labels
  | [], T, _ => by rw [modifyAt, OrderedTree.subtreeAtPos_nil, add_comm]
  | i :: u', .node lbl cs, hu => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, hu'⟩
    rw [modifyAt_node_cons_of_lt f lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi]
    rw [OrderedTree.labels_node_listSum, OrderedTree.labels_node_listSum,
      Multiset.cons_add, Multiset.cons_add]
    congr 1
    have hset := multiset_listSum_set_add cs OrderedTree.labels hi (modifyAt f u' cs[i])
    have hih := labels_modifyAt f hu'
    exact add_right_cancel (by
      calc ((cs.set i (modifyAt f u' cs[i])).map OrderedTree.labels).sum +
            (cs[i].subtreeAtPos u').labels + cs[i].labels
          = ((cs.set i (modifyAt f u' cs[i])).map OrderedTree.labels).sum + cs[i].labels +
              (cs[i].subtreeAtPos u').labels := by rw [add_right_comm]
        _ = (cs.map OrderedTree.labels).sum + (modifyAt f u' cs[i]).labels +
              (cs[i].subtreeAtPos u').labels := by rw [hset]
        _ = (cs.map OrderedTree.labels).sum +
              ((modifyAt f u' cs[i]).labels + (cs[i].subtreeAtPos u').labels) := by rw [add_assoc]
        _ = (cs.map OrderedTree.labels).sum +
              (cs[i].labels + (f (cs[i].subtreeAtPos u')).labels) := by rw [hih]
        _ = (cs.map OrderedTree.labels).sum + (f (cs[i].subtreeAtPos u')).labels +
              cs[i].labels := by rw [← add_assoc, add_right_comm])

/-- Effect of `modifyAt f u` at an odd-level address `u` on `eleaf`. -/
theorem eleaf_modifyAt_odd {α : Type*} (f : OrderedTree α → OrderedTree α) :
    ∀ {u : List ℕ} {T : OrderedTree α}, u ∈ T.positions → Odd u.length →
      eleaf (modifyAt f u T) + ((T.subtreeAtPos u).children.map eleaf).sum =
        eleaf T + ((f (T.subtreeAtPos u)).children.map eleaf).sum
  | [], _, _, hodd => by simp at hodd
  | [i], .node lbl cs, hu, _ => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, _⟩
    rw [modifyAt_node_cons_of_lt f lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi,
      OrderedTree.subtreeAtPos_nil, modifyAt_nil]
    have hcs_ne : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hset_ne : cs.set i (f cs[i]) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [eleaf_node_of_ne_nil lbl hset_ne, eleaf_node_of_ne_nil lbl hcs_ne]
    exact list_sum_set_add cs (fun c ↦ (c.children.map eleaf).sum) hi (f cs[i])
  | i :: j :: u', .node lbl cs, hu, hodd => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, hju⟩
    rcases (OrderedTree.cons_mem_positions_iff cs[i] j u').mp hju with ⟨hj, hu'⟩
    have hu'_odd : Odd u'.length := by
      simp only [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even,
        Nat.not_even_iff_odd] at hodd; exact hodd
    have hih := eleaf_modifyAt_odd f hu' hu'_odd
    rw [modifyAt_node_cons_of_lt f lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi,
      OrderedTree.subtreeAtPos_cons_of_lt _ hj]
    have hcs_ne : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hset_ne : cs.set i (modifyAt f (j :: u') cs[i]) ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    rw [eleaf_node_of_ne_nil lbl hset_ne, eleaf_node_of_ne_nil lbl hcs_ne]
    have hset1 := list_sum_set_add cs (fun c ↦ (c.children.map eleaf).sum) hi
      (modifyAt f (j :: u') cs[i])
    have hset2 : ((modifyAt f (j :: u') cs[i]).children.map eleaf).sum +
        eleaf cs[i].children[j] =
        (cs[i].children.map eleaf).sum + eleaf (modifyAt f u' cs[i].children[j]) := by
      rw [modifyAt_cons_of_lt f hj]; simp only [OrderedTree.children_node]
      exact list_sum_set_add cs[i].children eleaf hj (modifyAt f u' cs[i].children[j])
    omega

/-- Effect of root-label-preserving `modifyAt f u` on any additive vertex-sequence statistic. -/
theorem treeStat_modifyAt_of_pres (seqF : List ℕ → ℕ) (treeF : OrderedTree ℕ → ℕ)
    (htree : ∀ lbl cs, treeF (.node lbl cs) =
      seqF (lbl :: cs.map OrderedTree.label) + (cs.map treeF).sum)
    {f : OrderedTree ℕ → OrderedTree ℕ} (hf : ∀ t, (f t).label = t.label) :
    ∀ {u : List ℕ} {T : OrderedTree ℕ}, u ∈ T.positions →
      treeF (modifyAt f u T) + treeF (T.subtreeAtPos u) = treeF T + treeF (f (T.subtreeAtPos u))
  | [], T, _ => by simp [modifyAt]; omega
  | i :: u', .node lbl cs, hu => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, hu'⟩
    rw [modifyAt_node_cons_of_lt f lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi]
    rw [htree, htree]
    have hmap : (cs.set i (modifyAt f u' cs[i])).map OrderedTree.label =
        cs.map OrderedTree.label := by
      rw [List.map_set, rootLabel_modifyAt_of_pres hf]
      have hrl : cs[i].label = (cs.map OrderedTree.label)[i]'(by simp [hi]) := by simp
      rw [hrl, List.set_getElem_self]
    rw [hmap]
    have hset := list_sum_set_add cs treeF hi (modifyAt f u' cs[i])
    have hih := treeStat_modifyAt_of_pres seqF treeF htree hf hu'
    omega

/-- Effect of general `modifyAt f u` at a nonempty address `u` on an additive vertex-sequence
statistic, accounting for the single updated child at the parent `u.dropLast`. -/
theorem treeStat_modifyAt_of_ne_nil (seqF : List ℕ → ℕ) (treeF : OrderedTree ℕ → ℕ)
    (htree : ∀ lbl cs, treeF (.node lbl cs) =
      seqF (lbl :: cs.map OrderedTree.label) + (cs.map treeF).sum)
    (f : OrderedTree ℕ → OrderedTree ℕ) :
    ∀ {u : List ℕ} {T : OrderedTree ℕ}, u ∈ T.positions → (hu : u ≠ []) →
      let par := u.dropLast
      let idx := u.getLast hu
      treeF (modifyAt f u T) +
          seqF (T.labelAtPos par :: (T.subtreeAtPos par).children.map OrderedTree.label) +
          treeF (T.subtreeAtPos u) =
        treeF T +
          seqF (T.labelAtPos par ::
            ((T.subtreeAtPos par).children.set idx (f (T.subtreeAtPos u))).map OrderedTree.label) +
          treeF (f (T.subtreeAtPos u))
  | [], _, _, hu => absurd rfl hu
  | [i], .node lbl cs, hu, _ => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, _⟩
    dsimp only
    rw [List.dropLast_singleton, List.getLast_singleton, modifyAt_node_cons_of_lt f lbl cs hi,
      subtreeAtPos_node_cons_of_lt lbl cs hi, OrderedTree.subtreeAtPos_nil,
      OrderedTree.labelAtPos_nil]
    simp only [OrderedTree.children_node, OrderedTree.label_node, modifyAt_nil,
      OrderedTree.subtreeAtPos_nil]
    rw [htree, htree]
    have hset := list_sum_set_add cs treeF hi (f cs[i])
    omega
  | i :: j :: u', .node lbl cs, hu, _ => by
    rcases cons_mem_positions_node_iff.mp hu with ⟨hi, hju⟩
    have hju_ne : j :: u' ≠ [] := List.cons_ne_nil j u'
    have hih := treeStat_modifyAt_of_ne_nil seqF treeF htree f hju hju_ne
    dsimp only at hih ⊢
    rw [List.dropLast_cons_of_ne_nil hju_ne, List.getLast_cons hju_ne,
      modifyAt_node_cons_of_lt f lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi,
      labelAtPos_node_cons_of_lt lbl cs hi, subtreeAtPos_node_cons_of_lt lbl cs hi]
    rw [htree, htree]
    have hmap : (cs.set i (modifyAt f (j :: u') cs[i])).map OrderedTree.label =
        cs.map OrderedTree.label := by
      rw [List.map_set, rootLabel_modifyAt_of_ne_nil f hju_ne]
      have hrl : cs[i].label = (cs.map OrderedTree.label)[i]'(by simp [hi]) := by simp
      rw [hrl, List.set_getElem_self]
    rw [hmap]
    have hset := list_sum_set_add cs treeF hi (modifyAt f (j :: u') cs[i])
    omega

/-! ### Specialized Lemmas for `dropLastChildAt` and `appendChildAt` -/

/-- Valid positions after `dropLastChildAt u T` are those of `T` outside the dropped last child. -/
theorem mem_positions_dropLastChildAt_iff {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (hcs : (T.subtreeAtPos u).children ≠ []) (p : List ℕ) :
    p ∈ (dropLastChildAt u T).positions ↔
      p ∈ T.positions ∧ ¬ IsTreeDescendant (u ++ [(T.subtreeAtPos u).children.length - 1]) p := by
  by_cases hup : u <+: p
  · rcases hup with ⟨q, rfl⟩
    rw [dropLastChildAt, mem_positions_modifyAt_append_iff _ hu,
      OrderedTree.mem_positions_append_iff hu]
    rcases q with _ | ⟨i, q'⟩
    · simp only [OrderedTree.nil_mem_positions, isTreeDescendant_iff_prefix, true_and, true_iff]
      intro hpre; have := hpre.length_le; simp at this; omega
    · rw [OrderedTree.cons_mem_positions_iff, OrderedTree.cons_mem_positions_iff]
      simp only [OrderedTree.children_node, List.length_dropLast, isTreeDescendant_iff_prefix,
        append_prefix_append_left_iff]
      have hpos : 0 < (T.subtreeAtPos u).children.length := List.length_pos_of_ne_nil hcs
      constructor
      · rintro ⟨hi, hq'⟩
        have hilt : i < (T.subtreeAtPos u).children.length := by omega
        have hidl : i < (T.subtreeAtPos u).children.dropLast.length := by
          rw [List.length_dropLast]; exact hi
        rw [List.getElem_dropLast hidl] at hq'
        refine ⟨⟨hilt, hq'⟩, fun ⟨_, heq⟩ ↦ ?_⟩; injection heq with hi_eq _; omega
      · rintro ⟨⟨hi, hq'⟩, hnp⟩
        have hne : i ≠ (T.subtreeAtPos u).children.length - 1 := fun heq ↦ hnp ⟨q', by simp [heq]⟩
        have hilt : i < (T.subtreeAtPos u).children.length - 1 := by omega
        have hidl : i < (T.subtreeAtPos u).children.dropLast.length := by
          rw [List.length_dropLast]; exact hilt
        exact ⟨hilt, by simpa [List.getElem_dropLast hidl] using hq'⟩
  · have hne : ¬ IsTreeDescendant (u ++ [(T.subtreeAtPos u).children.length - 1]) p := fun h ↦
      hup ((List.prefix_append u _).trans ((isTreeDescendant_iff_prefix _ _).mp h))
    rw [dropLastChildAt, mem_positions_modifyAt_of_not_prefix _ hu hup]
    exact ⟨fun hp ↦ ⟨hp, hne⟩, fun h ↦ h.1⟩

/-- Valid positions after `appendChildAt u S T` are those of `T` plus shifted positions of `S`. -/
theorem mem_positions_appendChildAt_iff {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (S : OrderedTree α) (p : List ℕ) :
    p ∈ (appendChildAt u S T).positions ↔
      p ∈ T.positions ∨ ∃ w ∈ S.positions, p = u ++ [(T.subtreeAtPos u).children.length] ++ w := by
  by_cases hup : u <+: p
  · rcases hup with ⟨q, rfl⟩
    rw [appendChildAt, mem_positions_modifyAt_append_iff _ hu,
      OrderedTree.mem_positions_append_iff hu]
    rcases q with _ | ⟨i, q'⟩
    · simp [OrderedTree.nil_mem_positions]
    · rw [OrderedTree.cons_mem_positions_iff, OrderedTree.cons_mem_positions_iff]
      simp only [OrderedTree.children_node, List.length_append, List.length_singleton,
        List.append_assoc, List.singleton_append, List.append_cancel_left_eq]
      constructor
      · rintro ⟨hi, hq'⟩
        by_cases hilt : i < (T.subtreeAtPos u).children.length
        · left; exact ⟨hilt, by rwa [List.getElem_append_left hilt] at hq'⟩
        · right; have heq : i = (T.subtreeAtPos u).children.length := by omega
          subst heq; exact ⟨q', by simpa using hq', rfl⟩
      · rintro (⟨hilt, hq'⟩ | ⟨w, hw, heq⟩)
        · exact ⟨by omega, by simpa [List.getElem_append_left hilt] using hq'⟩
        · injection heq with hi hqw; subst hi hqw; exact ⟨by omega, by simpa using hw⟩
  · rw [appendChildAt, mem_positions_modifyAt_of_not_prefix _ hu hup]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨w, _, heq⟩ ↦ ?_⟩
    exfalso; apply hup; rw [heq, List.append_assoc]; exact List.prefix_append u _

/-- Dropping the last child after appending `S` recovers `T`. -/
theorem dropLastChildAt_appendChildAt {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (S : OrderedTree α) :
    dropLastChildAt u (appendChildAt u S T) = T := by
  rw [dropLastChildAt, appendChildAt, modifyAt_modifyAt _ _ hu]
  have hfn : ((fun t : OrderedTree α ↦ OrderedTree.node t.label t.children.dropLast) ∘
      fun t : OrderedTree α ↦ OrderedTree.node t.label (t.children ++ [S])) = id := by
    funext t; simp [OrderedTree.node_label_children]
  rw [hfn, modifyAt_id]

/-- Re-appending the dropped last child recovers `T`. -/
theorem appendChildAt_dropLastChildAt {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (hcs : (T.subtreeAtPos u).children ≠ []) :
    appendChildAt u ((T.subtreeAtPos u).children.getLast hcs) (dropLastChildAt u T) = T := by
  rw [appendChildAt, dropLastChildAt, modifyAt_modifyAt _ _ hu]
  refine (modifyAt_congr_at (g := id) hu ?_).trans (modifyAt_id u T)
  simp [List.dropLast_append_getLast hcs, OrderedTree.node_label_children]

/-- `dropLastChildAt u` preserves the label and child-label list at every remaining position
`p ≠ u`. -/
theorem dropLastChildAt_pres_of_ne {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (hcs : (T.subtreeAtPos u).children ≠ []) {p : List ℕ}
    (hp : p ∈ (dropLastChildAt u T).positions) (hne : p ≠ u) :
    (dropLastChildAt u T).labelAtPos p = T.labelAtPos p ∧
      ((dropLastChildAt u T).subtreeAtPos p).children.map OrderedTree.label =
        (T.subtreeAtPos p).children.map OrderedTree.label := by
  rcases (mem_positions_dropLastChildAt_iff hu hcs p).mp hp with ⟨hpT, hndesc⟩
  by_cases hup : u <+: p
  · rcases hup with ⟨q, rfl⟩
    rcases q with _ | ⟨k, w⟩
    · exact absurd (by simp) hne
    · have hk : k < (T.subtreeAtPos u).children.dropLast.length := by
        have hkw := (OrderedTree.mem_positions_append_iff hu _).mp hpT
        rcases (OrderedTree.cons_mem_positions_iff _ k w).mp hkw with ⟨hkT, _⟩
        have hkne : k ≠ (T.subtreeAtPos u).children.length - 1 := fun heq ↦
          hndesc ((isTreeDescendant_iff_prefix _ _).mpr ⟨w, by simp [heq]⟩)
        rw [List.length_dropLast]; omega
      have hsub : (dropLastChildAt u T).subtreeAtPos (u ++ (k :: w)) =
          T.subtreeAtPos (u ++ (k :: w)) := by
        rw [dropLastChildAt, subtreeAt_modifyAt_append _ hu, OrderedTree.subtreeAtPos_append hu]
        have hkT : k < (T.subtreeAtPos u).children.length := by
          rw [List.length_dropLast] at hk; omega
        rw [OrderedTree.subtreeAtPos_cons_of_lt _ (by simpa using hk),
          OrderedTree.subtreeAtPos_cons_of_lt _ hkT]
        simp [List.getElem_dropLast hk]
      rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def]
      exact ⟨congrArg OrderedTree.label hsub, by rw [hsub]⟩
  · exact children_map_rootLabel_modifyAt_of_pres (fun _ ↦ by simp) hu hpT hup

/-- `appendChildAt u S` preserves the label and child-label list at every existing position
`p ≠ u`. -/
theorem appendChildAt_pres_of_ne {α : Type*} {T : OrderedTree α} {u : List ℕ}
    (hu : u ∈ T.positions) (S : OrderedTree α) {p : List ℕ} (hp : p ∈ T.positions) (hne : p ≠ u) :
    (appendChildAt u S T).labelAtPos p = T.labelAtPos p ∧
      ((appendChildAt u S T).subtreeAtPos p).children.map OrderedTree.label =
        (T.subtreeAtPos p).children.map OrderedTree.label := by
  by_cases hup : u <+: p
  · rcases hup with ⟨q, rfl⟩
    rcases q with _ | ⟨k, w⟩
    · exact absurd (by simp) hne
    · have hkw := (OrderedTree.mem_positions_append_iff hu _).mp hp
      rcases (OrderedTree.cons_mem_positions_iff _ k w).mp hkw with ⟨hkT, _⟩
      have hsub : (appendChildAt u S T).subtreeAtPos (u ++ (k :: w)) =
          T.subtreeAtPos (u ++ (k :: w)) := by
        rw [appendChildAt, subtreeAt_modifyAt_append _ hu, OrderedTree.subtreeAtPos_append hu]
        rw [OrderedTree.subtreeAtPos_cons_of_lt _ (by simp; omega),
          OrderedTree.subtreeAtPos_cons_of_lt _ hkT]
        simp [List.getElem_append_left hkT]
      rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def]
      exact ⟨congrArg OrderedTree.label hsub, by rw [hsub]⟩
  · exact children_map_rootLabel_modifyAt_of_pres (fun _ ↦ by simp) hu hp hup

end Papers.arxiv_2106_04348
