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

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Bijection Between Ordered Labeled Trees and Quasi-Stirling Permutations

Formalizes Section 2 (Theorem `\ref{thphi}`, eq `(\ref{tree})`, Figure `\ref{T}`) of
Sherry H. F. Yan and Xue Zhu, "Quasi-Stirling Polynomials on Multisets" (`arXiv:2106.04347`).
All declarations reside in `namespace Papers.arxiv_2106_04347` under standard Lean axioms.

## Main declarations

- `phiTree`, `phiTree_def`, `phiTree_leaf`, `phiTree_node_cons`: recursive bijection mapping
  ordered labeled trees in `\mathcal{T}_{\mathcal{M}}` to quasi-Stirling permutations.
- `coe_phiTree_eq_of_isTreeM`, `isQuasiStirlingWord_phiTree`, `treeFirst_eq_wordFirst_phiTree`,
  `treeLast_eq_wordLast_phiTree`, `treeCdes_eq_stirlingDes_phiTree`: preservation of multiset,
  `1212`-avoidance, boundary labels, and cyclic descents (`Theorem \ref{thphi}`).
- `invPhiTree`, `isTreeM_invPhiTree`, `invPhiTree_phiTree`, `phiTree_invPhiTree`: explicit
  inverse splitting at all occurrences of the leftmost child label.
- `phiEquiv`, `phiEquiv_apply_val`, `treeCdes_eq_stirlingDes_phiEquiv`,
  `treeFirst_eq_wordFirst_phiEquiv`, `treeLast_eq_wordLast_phiEquiv`,
  `quasiStirlingPoly_eq_sum_treeM`, `phiTree_figureT`: equivalence, polynomial reformulation
  `(\ref{tree})`, and Figure `\ref{T}` witness.
-/

namespace Papers.arxiv_2106_04347

public section

open scoped Polynomial

/-! ### 1. Forward Map `phiTree` -/

private lemma list_attach_flatMap_congr {α β : Type*} {l : List α}
    {f : {a // a ∈ l} → List β} {g : α → List β} (h : ∀ x, f x = g x.1) :
    l.attach.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun x _ ↦ h x,
    List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma list_attach_map_congr {α β : Type*} {l : List α}
    {f : {a // a ∈ l} → β} {g : α → β} (h : ∀ x, f x = g x.1) :
    l.attach.map f = l.map g := by
  rw [List.map_congr_left fun x _ ↦ h x, List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma nodeCount_relabel_zero_children (d : OrderedTree ℕ) :
    (OrderedTree.node 0 d.children).nodeCount = d.nodeCount := by
  cases d; simp [OrderedTree.nodeCount_node]

private lemma nodeCount_child_child_lt (l r : ℕ) (sub cs : List (OrderedTree ℕ))
    {d : OrderedTree ℕ} (hd : d ∈ sub) :
    (OrderedTree.node 0 d.children).nodeCount <
      (OrderedTree.node l (OrderedTree.node r sub :: cs)).nodeCount := by
  have h1 := nodeCount_relabel_zero_children d
  have h2 : d.nodeCount < (OrderedTree.node r sub).nodeCount :=
    OrderedTree.nodeCount_child_lt (l := r) hd
  have h3 : (OrderedTree.node r sub).nodeCount <
      (OrderedTree.node l (OrderedTree.node r sub :: cs)).nodeCount :=
    OrderedTree.nodeCount_child_lt (l := l) List.mem_cons_self
  omega

private lemma nodeCount_tail_lt (l : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    (OrderedTree.node 0 cs).nodeCount < (OrderedTree.node l (c :: cs)).nodeCount := by
  have hc := c.one_le_nodeCount
  simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons]
  omega

/-- Recursive bijection `\phi` from ordered labeled trees `\mathcal{T}_{\mathcal{M}}` to
words over `ℕ`. -/
def phiTree : OrderedTree ℕ → List ℕ
  | .node _ [] => []
  | .node _ (.node r sub :: cs) =>
    r :: (sub.attach.flatMap fun ⟨d, _⟩ ↦ phiTree (.node 0 d.children) ++ [r]) ++
      phiTree (.node 0 cs)
termination_by t => t.nodeCount
decreasing_by
  · exact nodeCount_child_child_lt _ r sub cs ‹d ∈ sub›
  · exact nodeCount_tail_lt _ (.node r sub) cs

/-- Definitional characterization of `phiTree`. -/
theorem phiTree_def (t : OrderedTree ℕ) :
    phiTree t = match t with
      | .node _ [] => []
      | .node _ (.node r sub :: cs) =>
        r :: (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) ++
          phiTree (.node 0 cs) := by
  cases t with
  | node l cs =>
    cases cs with
    | nil => rw [phiTree]
    | cons c cs' =>
      cases c with
      | node r sub =>
        rw [phiTree]
        congr 2
        exact list_attach_flatMap_congr fun _ ↦ rfl

@[simp, grind =]
theorem phiTree_leaf (l : ℕ) : phiTree (.node l []) = [] := by
  rw [phiTree_def]

@[simp, grind =]
theorem phiTree_node_cons (l r : ℕ) (sub cs : List (OrderedTree ℕ)) :
    phiTree (.node l (.node r sub :: cs)) =
      r :: (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) ++
        phiTree (.node 0 cs) := by
  rw [phiTree_def]

/-- `phiTree` depends only on the root's children, not on its label. -/
theorem phiTree_node_label (l l' : ℕ) (cs : List (OrderedTree ℕ)) :
    phiTree (.node l cs) = phiTree (.node l' cs) := by
  cases cs with
  | nil => simp
  | cons c _ => cases c; simp

/-- Witness for Figure `\ref{T}` of `multis.tex`: `\phi(T) = 27175633545`. -/
theorem phiTree_figureT : phiTree figureT = [2, 7, 1, 7, 5, 6, 3, 3, 5, 4, 5] := by
  rw [figureT_def]
  simp

/-! ### 2. Preservation of Boundary Statistics, Multiset, and Quasi-Stirling Property -/

/-- `phiTree` preserves `first`: `treeFirst t = wordFirst (phiTree t)`. -/
theorem treeFirst_eq_wordFirst_phiTree (t : OrderedTree ℕ) :
    treeFirst t = wordFirst (phiTree t) := by
  cases t with
  | node l cs =>
    cases cs with
    | nil => simp [treeFirst_leaf, phiTree_leaf, wordFirst_nil]
    | cons c cs' =>
      cases c with
      | node r sub =>
        rw [treeFirst_node_cons, OrderedTree.label_node, phiTree_node_cons, List.cons_append,
          wordFirst_cons]

private lemma cons_flatMap_append_singleton_ne_nil (r : ℕ) (sub : List (OrderedTree ℕ)) :
    r :: (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) ≠ [] :=
  List.cons_ne_nil _ _

private lemma wordLast_cons_flatMap_append_singleton (r : ℕ) :
    ∀ sub : List (OrderedTree ℕ),
      wordLast (r :: (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r])) = r
  | [] => by simp [wordLast_singleton]
  | d :: ds => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, ← List.cons_append]
    exact (wordLast_append_of_ne_nil (r :: phiTree (.node 0 d.children))
      (cons_flatMap_append_singleton_ne_nil r ds)).trans
        (wordLast_cons_flatMap_append_singleton r ds)

private lemma phiTree_ne_nil_of_children_ne_nil {l : ℕ} {cs : List (OrderedTree ℕ)}
    (h : cs ≠ []) : phiTree (.node l cs) ≠ [] := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs' =>
    cases c with
    | node r sub =>
      rw [phiTree_node_cons, List.cons_append]
      exact List.cons_ne_nil _ _

/-- `phiTree` preserves `last`: `treeLast t = wordLast (phiTree t)`. -/
theorem treeLast_eq_wordLast_phiTree (t : OrderedTree ℕ) :
    treeLast t = wordLast (phiTree t) := by
  cases t with
  | node l cs =>
    induction cs generalizing l with
    | nil => simp [treeLast_leaf, phiTree_leaf, wordLast_nil]
    | cons c cs ih =>
      cases c with
      | node r sub =>
        cases cs with
        | nil =>
          simp only [treeLast_node_singleton, OrderedTree.label_node, phiTree_node_cons,
            phiTree_leaf, List.append_nil]
          exact (wordLast_cons_flatMap_append_singleton r sub).symm
        | cons c' cs' =>
          rw [treeLast_node_cons_cons, treeLast_node, ← treeLast_node 0, phiTree_node_cons,
            wordLast_append_of_ne_nil _
              (phiTree_ne_nil_of_children_ne_nil (List.cons_ne_nil _ _))]
          exact ih 0

private lemma coe_flatten_eq_sum_map {α : Type*} (ls : List (List α)) :
    (ls.flatten : Multiset α) = (ls.map Multiset.ofList).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

private lemma coe_flatMap_eq_sum_map {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f : Multiset β) = (l.map fun x ↦ Multiset.ofList (f x)).sum := by
  rw [List.flatMap_def, coe_flatten_eq_sum_map, List.map_map]
  rfl

private lemma mem_list_sum_multiset {α : Type*} {x : α} :
    ∀ {l : List (Multiset α)}, x ∈ l.sum ↔ ∃ m ∈ l, x ∈ m
  | [] => by simp
  | _ :: _ => by simp [mem_list_sum_multiset]

private lemma preOrderLabels_tail_eq_of_isTreeM' {M : Multiset ℕ} {t : OrderedTree ℕ}
    (ht : IsTreeM M t) : (t.preOrderLabels.tail : Multiset ℕ) = M := by
  have h0 : t.preOrderLabels = 0 :: t.preOrderLabels.tail := by
    cases t with
    | node l _ =>
      have hl : l = 0 := (isTreeM_iff.mp ht).2.1
      subst hl; rfl
  exact (Multiset.cons_inj_right 0).mp (by
    rw [Multiset.cons_coe, ← h0]; exact (isTreeM_iff.mp ht).2.2.1)

private lemma treeM_ind (P : Multiset ℕ → OrderedTree ℕ → Prop)
    (hleaf : ∀ M : Multiset ℕ, IsTreeM M (.node 0 []) → P M (.node 0 []))
    (hcons : ∀ (M : Multiset ℕ) (r : ℕ) (sub cs : List (OrderedTree ℕ)),
      IsTreeM M (.node 0 (.node r sub :: cs)) →
      (∀ d ∈ sub, P (d.preOrderLabels.tail : Multiset ℕ) (.node 0 d.children)) →
      P ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) (.node 0 cs) →
      P M (.node 0 (.node r sub :: cs)))
    {M : Multiset ℕ} {t : OrderedTree ℕ} (ht : IsTreeM M t) : P M t := by
  suffices h : ∀ (n : ℕ) (M : Multiset ℕ) (t : OrderedTree ℕ),
      t.nodeCount ≤ n → IsTreeM M t → P M t from
    h t.nodeCount M t le_rfl ht
  intro n
  induction n with
  | zero => intro M t hn _; have := t.one_le_nodeCount; omega
  | succ n ih =>
    intro M t hn ht
    cases t with
    | node l cs =>
      have hl0 : l = 0 := (isTreeM_iff.mp ht).2.1
      subst hl0
      cases cs with
      | nil => exact hleaf M ht
      | cons c cs' =>
        cases c with
        | node r sub =>
          refine hcons M r sub cs' ht (fun d hd ↦ ?_) (ih _ (.node 0 cs') ?_
            (treeM_tail_children ht))
          · exact ih _ (.node 0 d.children)
              (by have := nodeCount_child_child_lt 0 r sub cs' hd; omega)
              (treeM_relabel_child ht List.mem_cons_self hd)
          · have := nodeCount_tail_lt 0 (.node r sub) cs'; omega

/-- For `t ∈ \mathcal{T}_{\mathcal{M}}`, `phiTree t` is a permutation of `M`. -/
theorem coe_phiTree_eq_of_isTreeM {M : Multiset ℕ} {t : OrderedTree ℕ} (ht : IsTreeM M t) :
    (phiTree t : Multiset ℕ) = M := by
  refine treeM_ind (fun M t ↦ (phiTree t : Multiset ℕ) = M) ?_ ?_ ht
  · intro M ht0
    have htail := preOrderLabels_tail_eq_of_isTreeM' ht0
    rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.map_nil, List.flatten_nil,
      Multiset.coe_nil] at htail
    rw [phiTree_leaf, Multiset.coe_nil, htail]
  · intro M r sub cs' ht0 ihsub ihcs
    have hval : HasValidTreeLevels M true (.node r sub) :=
      (hasValidTreeLevels_false_node M 0 (.node r sub :: cs')).mp
        (isTreeM_iff.mp ht0).2.2.2 (.node r sub) List.mem_cons_self
    have hsub_val := (hasValidTreeLevels_true_node M r sub).mp hval
    have hsub_sum : ((sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) :
        Multiset ℕ) = ((sub.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) := by
      rw [coe_flatMap_eq_sum_map, coe_flatten_eq_sum_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun d hd ↦ ?_)
      have ihd := ihsub d hd
      have hdl : d.label = r := (hsub_val.2.2 d hd).1
      cases d with
      | node dl dcs =>
        rw [OrderedTree.label_node] at hdl
        subst hdl
        change ((phiTree (.node 0 dcs) ++ [dl] : List ℕ) : Multiset ℕ) =
          ((OrderedTree.node dl dcs).preOrderLabels : Multiset ℕ)
        rw [OrderedTree.children_node] at ihd
        rw [← Multiset.coe_add, Multiset.coe_singleton, ihd, add_comm,
          OrderedTree.preOrderLabels_node, List.tail_cons, ← Multiset.cons_coe,
          ← Multiset.singleton_add]
    rw [phiTree_node_cons, List.cons_append, ← Multiset.cons_coe, ← Multiset.coe_add,
      hsub_sum, ihcs]
    rw [← preOrderLabels_tail_eq_of_isTreeM' ht0, OrderedTree.preOrderLabels_node,
      List.tail_cons, List.map_cons, List.flatten_cons, OrderedTree.preOrderLabels_node,
      List.cons_append, ← Multiset.cons_coe, ← Multiset.coe_add]

private lemma isQuasiStirlingWord_cons_of_notMem {α : Type*} {r : α} {w : List α}
    (hw : IsQuasiStirlingWord w) (hr : r ∉ w) : IsQuasiStirlingWord (r :: w) := by
  rw [isQuasiStirlingWord_iff] at hw ⊢
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  cases i with
  | zero =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hik
      exact absurd (hik ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hk)) hr
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' =>
        cases l with
        | zero => omega
        | succ l' =>
          exact hw (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hl)
            (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk)
            (Nat.lt_of_succ_lt_succ hkl) hik hjl

private lemma isQuasiStirlingWord_cons_append_cons {α : Type*} {r : α} {w v : List α}
    (hw : IsQuasiStirlingWord w) (hrw : r ∉ w) (hv : IsQuasiStirlingWord (r :: v))
    (hdisj : ∀ x ∈ w, x ∉ r :: v) : IsQuasiStirlingWord ((r :: w) ++ (r :: v)) := by
  rw [isQuasiStirlingWord_iff] at hv ⊢
  have hu := (isQuasiStirlingWord_iff).mp (isQuasiStirlingWord_cons_of_notMem hw hrw)
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  set n := (r :: w).length
  have hmem_w : ∀ {p : ℕ} (hp : p < n), 0 < p → ((r :: w) ++ (r :: v))[p]'(by
      rw [List.length_append]; omega) ∈ w := by
    intro p hp hp0
    rw [List.getElem_append_left hp]
    cases p with
    | zero => omega
    | succ p' => exact List.getElem_mem (Nat.lt_of_succ_lt_succ hp)
  have hnot_eq : ∀ {p q : ℕ} (hp : p < n) (hp0 : 0 < p) (hq : n ≤ q)
      (hqb : q < ((r :: w) ++ (r :: v)).length),
      ((r :: w) ++ (r :: v))[p]'(by rw [List.length_append]; omega) ≠
        ((r :: w) ++ (r :: v))[q] := by
    intro p q hp hp0 hq hqb heq
    have h1 := hmem_w hp hp0
    have h2 : ((r :: w) ++ (r :: v))[q] ∈ r :: v := by
      rw [List.getElem_append_right hq]
      exact List.getElem_mem (by simp only [List.length_append] at hqb; omega)
    exact hdisj _ h1 (heq ▸ h2)
  by_cases hln : l < n
  · have hi' : i < n := by omega
    have hj' : j < n := by omega
    have hk' : k < n := by omega
    simp only [List.getElem_append_left hi', List.getElem_append_left hj',
      List.getElem_append_left hk', List.getElem_append_left hln] at hik hjl ⊢
    exact hu hi' hj' hk' hln hij hjk hkl hik hjl
  · by_cases hni : n ≤ i
    · have hnj : n ≤ j := by omega
      have hnk : n ≤ k := by omega
      have hnl : n ≤ l := by omega
      simp only [List.getElem_append_right hni, List.getElem_append_right hnj,
        List.getElem_append_right hnk, List.getElem_append_right hnl] at hik hjl ⊢
      exact hv (by simp only [List.length_append] at hi; omega)
        (by simp only [List.length_append] at hj; omega)
        (by simp only [List.length_append] at hk; omega)
        (by simp only [List.length_append] at hl; omega)
        (by omega) (by omega) (by omega) hik hjl
    · have hin : i < n := by omega
      have hnl : n ≤ l := by omega
      have hnj : n ≤ j := by
        by_contra hjn
        exact hnot_eq (by omega) (by omega) hnl hl hjl
      have hnk : n ≤ k := by omega
      have hi0 : i = 0 := by
        by_contra hi0
        exact hnot_eq hin (Nat.pos_of_ne_zero hi0) hnk hk hik
      subst hi0
      have hpi : ((r :: w) ++ (r :: v))[0] = r := rfl
      rw [hpi] at hik ⊢
      by_cases hjn : j = n
      · subst hjn
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
      · have hjgt : n < j := by omega
        have hk' : k - n < (r :: v).length := by simp only [List.length_append] at hk; omega
        have hj' : j - n < (r :: v).length := by simp only [List.length_append] at hj; omega
        have hl' : l - n < (r :: v).length := by simp only [List.length_append] at hl; omega
        rw [List.getElem_append_right hnk] at hik
        rw [List.getElem_append_right hnj, List.getElem_append_right hnl] at hjl
        rw [List.getElem_append_right hnj]
        have h0 : (r :: v)[0] = r := rfl
        exact hv (Nat.zero_lt_succ _) hj' hk' hl' (by omega) (by omega) (by omega)
          (h0.trans hik) hjl

private lemma isQuasiStirlingWord_cons_flatMap_append {α : Type*} {r : α}
    (segs : List (List α)) (suffix : List α)
    (hsegs : ∀ w ∈ segs, IsQuasiStirlingWord w ∧ r ∉ w)
    (hsuf : IsQuasiStirlingWord suffix ∧ r ∉ suffix)
    (hpair : segs.Pairwise fun w₁ w₂ ↦ ∀ x ∈ w₁, x ∉ w₂)
    (hdisj : ∀ w ∈ segs, ∀ x ∈ w, x ∉ suffix) :
    IsQuasiStirlingWord (r :: (segs.flatMap fun w ↦ w ++ [r]) ++ suffix) := by
  induction segs with
  | nil =>
    simpa using isQuasiStirlingWord_cons_of_notMem hsuf.1 hsuf.2
  | cons w segs' ih =>
    have hrew : r :: (w :: segs').flatMap (fun w ↦ w ++ [r]) ++ suffix =
        (r :: w) ++ (r :: segs'.flatMap (fun w ↦ w ++ [r]) ++ suffix) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [hrew]
    have hw := hsegs w List.mem_cons_self
    have ih' := ih (fun u hu ↦ hsegs u (List.mem_cons_of_mem w hu))
      (List.pairwise_cons.mp hpair).2 (fun u hu ↦ hdisj u (List.mem_cons_of_mem w hu))
    refine isQuasiStirlingWord_cons_append_cons hw.1 hw.2 ih' fun x hxw hxin ↦ ?_
    change x ∈ r :: (segs'.flatMap (fun w ↦ w ++ [r]) ++ suffix) at hxin
    rw [List.mem_cons, List.mem_append, List.mem_flatMap] at hxin
    rcases hxin with rfl | (⟨u, hu, hxu⟩ | hxsuf)
    · exact hw.2 hxw
    · rw [List.mem_append, List.mem_singleton] at hxu
      rcases hxu with hxu | rfl
      · exact (List.pairwise_cons.mp hpair).1 u hu x hxw hxu
      · exact hw.2 hxw
    · exact hdisj w List.mem_cons_self x hxw hxsuf

private lemma sum_map_preOrderLabels_eq_replicate_add (r : ℕ) :
    ∀ ds : List (OrderedTree ℕ), (∀ d ∈ ds, d.label = r) →
      (ds.map fun d ↦ Multiset.ofList d.preOrderLabels).sum =
        Multiset.replicate ds.length r +
          (ds.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum
  | [], _ => by simp
  | d :: ds, h => by
    have hd : d.label = r := h d List.mem_cons_self
    have ih := sum_map_preOrderLabels_eq_replicate_add r ds fun e he ↦
      h e (List.mem_cons_of_mem d he)
    cases d with
    | node dl dcs =>
      rw [OrderedTree.label_node] at hd
      subst hd
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        OrderedTree.preOrderLabels_node, List.tail_cons, List.length_cons,
        Multiset.replicate_succ]
      change (dl ::ₘ Multiset.ofList _) + _ = _
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      ac_rfl

private lemma multiset_disjoint_of_count_eq_and_add_le {A B M : Multiset ℕ}
    (hle : A + B ≤ M) (hcnt : ∀ x ∈ A, A.count x = M.count x) :
    ∀ x ∈ A, x ∉ B := by
  intro x hxA hxB
  have h1 := Multiset.count_le_of_le x hle
  rw [Multiset.count_add, hcnt x hxA] at h1
  have h2 : 1 ≤ B.count x := Multiset.count_pos.mpr hxB
  omega

private lemma list_multiset_pairwise_disjoint {M : Multiset ℕ} {R : Multiset ℕ} :
    ∀ ds : List (OrderedTree ℕ),
      (ds.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum + R ≤ M →
      (∀ d ∈ ds, HasValidTreeLevels M false d) →
      ds.Pairwise (fun d₁ d₂ ↦ ∀ x ∈ d₁.preOrderLabels.tail, x ∉ d₂.preOrderLabels.tail) ∧
      (∀ d ∈ ds, ∀ x ∈ d.preOrderLabels.tail, x ∉ R)
  | [], _, _ => ⟨.nil, fun _ h ↦ nomatch h⟩
  | d :: ds, hle, hval => by
    have hd_val := hval d List.mem_cons_self
    have hle' : Multiset.ofList d.preOrderLabels.tail +
        ((ds.map fun e ↦ Multiset.ofList e.preOrderLabels.tail).sum + R) ≤ M := by
      rwa [List.map_cons, List.sum_cons, add_assoc] at hle
    have hd_le : (d.preOrderLabels.tail : Multiset ℕ) ≤ M := le_self_add.trans hle'
    have hcnt : ∀ x ∈ (d.preOrderLabels.tail : Multiset ℕ),
        (d.preOrderLabels.tail : Multiset ℕ).count x = M.count x := fun x hx ↦
      count_subtree_eq_of_hasValidTreeLevels hd_val hd_le (Multiset.mem_coe.mp hx)
    have hdisj_all := multiset_disjoint_of_count_eq_and_add_le hle' hcnt
    have hds_le : (ds.map fun e ↦ Multiset.ofList e.preOrderLabels.tail).sum + R ≤ M :=
      le_add_self.trans hle'
    obtain ⟨hpw, hR⟩ := list_multiset_pairwise_disjoint ds hds_le fun e he ↦
      hval e (List.mem_cons_of_mem d he)
    refine ⟨List.pairwise_cons.mpr ⟨fun e he x hx ↦ ?_, hpw⟩, fun e he x hx ↦ ?_⟩
    · have hnot := hdisj_all x (Multiset.mem_coe.mpr hx)
      intro hxe
      apply hnot
      rw [Multiset.mem_add]
      left
      exact mem_list_sum_multiset.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, Multiset.mem_coe.mpr hxe⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · have hnot := hdisj_all x (Multiset.mem_coe.mpr hx)
        intro hxR
        exact hnot (Multiset.mem_add.mpr (Or.inr hxR))
      · exact hR e he' x hx

private lemma list_pairwise_map_of_mem {α β : Type*} {f : α → β} {R : α → α → Prop}
    {S : β → β → Prop} {l : List α} (hl : l.Pairwise R)
    (h : ∀ x ∈ l, ∀ y ∈ l, R x y → S (f x) (f y)) : (l.map f).Pairwise S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, ih hl.2 fun x hx y hy ↦
      h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact h a List.mem_cons_self c (List.mem_cons_of_mem a hc) (hl.1 c hc)

private lemma treeM_child_disjoint_data {M : Multiset ℕ} {l r : ℕ}
    {sub cs : List (OrderedTree ℕ)} (ht : IsTreeM M (.node l (.node r sub :: cs))) :
    (∀ d ∈ sub, r ∉ d.preOrderLabels.tail) ∧
    (r ∉ (cs.map OrderedTree.preOrderLabels).flatten) ∧
    (sub.Pairwise fun d₁ d₂ ↦ ∀ x ∈ d₁.preOrderLabels.tail, x ∉ d₂.preOrderLabels.tail) ∧
    (∀ d ∈ sub, ∀ x ∈ d.preOrderLabels.tail,
      x ∉ (cs.map OrderedTree.preOrderLabels).flatten) := by
  have hval := (hasValidTreeLevels_true_node M r sub).mp
    ((hasValidTreeLevels_false_node M l (.node r sub :: cs)).mp
      (isTreeM_iff.mp ht).2.2.2 (.node r sub) List.mem_cons_self)
  have hM_eq : M = (r ::ₘ Multiset.replicate sub.length r) +
      (sub.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum +
      ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) := by
    rw [← preOrderLabels_tail_eq_of_isTreeM' ht, OrderedTree.preOrderLabels_node, List.tail_cons,
      List.map_cons, List.flatten_cons, OrderedTree.preOrderLabels_node, List.cons_append,
      ← Multiset.cons_coe, ← Multiset.coe_add, coe_flatten_eq_sum_map, List.map_map]
    have hsum := sum_map_preOrderLabels_eq_replicate_add r sub fun d hd ↦ (hval.2.2 d hd).1
    change r ::ₘ ((sub.map (Multiset.ofList ∘ OrderedTree.preOrderLabels)).sum + _) = _
    rw [show (Multiset.ofList ∘ OrderedTree.preOrderLabels) =
      (fun d : OrderedTree ℕ ↦ Multiset.ofList d.preOrderLabels) from rfl, hsum,
      ← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]
    ac_rfl
  have hr_mem : r ∈ M := by
    rw [hM_eq]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_cons_self _ _))))
  have hr_pos : 0 < M.count r := Multiset.count_pos.mpr hr_mem
  have hcnt_r : M.count r = M.count r +
      (sub.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum.count r +
      ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ).count r := by
    conv_lhs => rw [hM_eq]
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_cons_self,
      Multiset.count_replicate_self, hval.2.1]
    omega
  have hsub_r : (sub.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum.count r = 0 := by
    omega
  have hcs_r : ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ).count r = 0 := by
    omega
  have hle_sub : (sub.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum +
      ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ) ≤ M := by
    rw [hM_eq, add_assoc]
    exact le_add_self
  obtain ⟨hpw, hR⟩ := list_multiset_pairwise_disjoint sub hle_sub fun d hd ↦ (hval.2.2 d hd).2
  refine ⟨fun d hd hrd ↦ ?_, fun hrcs ↦ ?_, hpw, fun d hd x hx hxcs ↦ ?_⟩
  · have hpos : 0 < (sub.map fun d ↦ Multiset.ofList d.preOrderLabels.tail).sum.count r :=
      Multiset.count_pos.mpr (mem_list_sum_multiset.mpr ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩,
        Multiset.mem_coe.mpr hrd⟩)
    omega
  · have hpos : 0 < ((cs.map OrderedTree.preOrderLabels).flatten : Multiset ℕ).count r :=
      Multiset.count_pos.mpr (Multiset.mem_coe.mpr hrcs)
    omega
  · exact hR d hd x hx (Multiset.mem_coe.mpr hxcs)

/-- For `t ∈ \mathcal{T}_{\mathcal{M}}`, `phiTree t` is a quasi-Stirling word. -/
theorem isQuasiStirlingWord_phiTree {M : Multiset ℕ} {t : OrderedTree ℕ} (ht : IsTreeM M t) :
    IsQuasiStirlingWord (phiTree t) := by
  refine treeM_ind (fun _ t ↦ IsQuasiStirlingWord (phiTree t)) ?_ ?_ ht
  · intro _ _
    rw [phiTree_leaf]
    exact isQuasiStirlingWord_nil
  · intro M r sub cs' ht0 ihsub ihcs
    obtain ⟨hsub_r, hcs_r, hpw, hdisj⟩ := treeM_child_disjoint_data ht0
    have hmem_d : ∀ d ∈ sub, ∀ x,
        x ∈ phiTree (.node 0 d.children) ↔ x ∈ d.preOrderLabels.tail := by
      intro d hd x
      have hd_tree := treeM_relabel_child ht0 (t := .node 0 (.node r sub :: cs'))
        List.mem_cons_self hd
      have hd_coe := coe_phiTree_eq_of_isTreeM hd_tree
      rw [← Multiset.mem_coe, hd_coe, Multiset.mem_coe]
    have hmem_cs : ∀ x,
        x ∈ phiTree (.node 0 cs') ↔ x ∈ (cs'.map OrderedTree.preOrderLabels).flatten := by
      intro x
      have hcs_tree := treeM_tail_children ht0
      have hcs_coe := coe_phiTree_eq_of_isTreeM hcs_tree
      rw [← Multiset.mem_coe, hcs_coe, Multiset.mem_coe]
    rw [phiTree_node_cons]
    have hsegs_eq : (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) =
        (sub.map fun d ↦ phiTree (.node 0 d.children)).flatMap fun w ↦ w ++ [r] := by
      rw [List.flatMap_def, List.flatMap_def, List.map_map]; rfl
    rw [hsegs_eq]
    refine isQuasiStirlingWord_cons_flatMap_append
      (sub.map fun d ↦ phiTree (.node 0 d.children)) (phiTree (.node 0 cs')) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
      exact ⟨ihsub d hd, fun hr ↦ hsub_r d hd ((hmem_d d hd r).mp hr)⟩
    · exact ⟨ihcs, fun hr ↦ hcs_r ((hmem_cs r).mp hr)⟩
    · exact list_pairwise_map_of_mem hpw fun d₁ hd₁ d₂ hd₂ hd₁₂ x hx₁ hx₂ ↦
        hd₁₂ x ((hmem_d d₁ hd₁ x).mp hx₁) ((hmem_d d₂ hd₂ x).mp hx₂)
    · intro w hw x hxw hxcs
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
      exact hdisj d hd x ((hmem_d d hd x).mp hxw) ((hmem_cs x).mp hxcs)

/-! ### 3. Cyclic Descent Preservation (`cdes T = des (\phi(T))`) -/

private lemma pos_of_mem_preOrderLabels_tail {M : Multiset ℕ} {t : OrderedTree ℕ}
    (ht : IsTreeM M t) {x : ℕ} (hx : x ∈ t.preOrderLabels.tail) : 0 < x := by
  have hxM : x ∈ M := by
    rw [← preOrderLabels_tail_eq_of_isTreeM' ht]
    exact Multiset.mem_coe.mpr hx
  exact (isTreeM_iff.mp ht).1 x hxM

private lemma zero_lt_treeLast_of_pos {l : ℕ} {c : OrderedTree ℕ} {cs : List (OrderedTree ℕ)}
    (hpos : ∀ d ∈ c :: cs, 0 < d.label) :
    ((0 : ℕ) : WithBot ℕ) < treeLast (.node l (c :: cs)) := by
  have hne : (OrderedTree.node l (c :: cs)).children ≠ [] := List.cons_ne_nil _ _
  rw [treeLast_eq_coe_getLast hne]
  exact WithBot.coe_lt_coe.mpr (hpos _ (List.getLast_mem (List.cons_ne_nil _ _)))

private lemma nodeCdes_node_zero_cons_add (r : ℕ) (sub cs : List (OrderedTree ℕ))
    (hr : 0 < r) (hpos : ∀ d ∈ cs, 0 < d.label) :
    nodeCdes (.node 0 (.node r sub :: cs)) + (cs.map sumNodeCdes).sum =
      treeCdes (.node 0 cs) + if treeFirst (.node 0 cs) < (r : WithTop ℕ) then 1 else 0 := by
  have hlt : ((0 : ℕ) : WithBot ℕ) < treeLast (.node 0 (.node r sub :: cs)) :=
    zero_lt_treeLast_of_pos fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hr
      · exact hpos d hd'
  rw [nodeCdes_def, OrderedTree.label_node, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  cases cs with
  | nil =>
    simp only [OrderedTree.children_node, List.map_cons, List.map_nil, OrderedTree.label_node,
      List.strictDescentCount_cons_cons, not_lt.mpr hr.le, ↓reduceIte,
      List.strictDescentCount_singleton, zero_add, List.sum_nil, add_zero, treeCdes_leaf,
      treeFirst_leaf]
    have hnot : ¬ ((⊤ : WithTop ℕ) < (r : WithTop ℕ)) := not_lt.mpr le_top
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]
  | cons c cs' =>
    have hc : 0 < c.label := hpos c List.mem_cons_self
    have hlt' : ((0 : ℕ) : WithBot ℕ) < treeLast (.node 0 (c :: cs')) :=
      zero_lt_treeLast_of_pos hpos
    simp only [OrderedTree.children_node, List.map_cons, OrderedTree.label_node,
      List.strictDescentCount_cons_cons, not_lt.mpr hr.le, ↓reduceIte, zero_add,
      not_lt.mpr hc.le, treeCdes_node_cons, sumNodeCdes_node, nodeCdes_def, hlt',
      treeFirst_node_cons, Nat.cast_lt]
    omega

private lemma map_label_eq_replicate (r : ℕ) :
    ∀ ds : List (OrderedTree ℕ), (∀ d ∈ ds, d.label = r) →
      ds.map OrderedTree.label = List.replicate ds.length r
  | [], _ => rfl
  | d :: ds, h => by
    rw [List.map_cons, List.length_cons, List.replicate_succ, h d List.mem_cons_self,
      map_label_eq_replicate r ds fun e he ↦ h e (List.mem_cons_of_mem d he)]

private lemma nodeCdes_eq_zero_of_all_eq (r : ℕ) (sub : List (OrderedTree ℕ))
    (h : ∀ d ∈ sub, d.label = r) : nodeCdes (.node r sub) = 0 := by
  cases sub with
  | nil => exact nodeCdes_leaf r
  | cons d ds =>
    have hrep := map_label_eq_replicate r (d :: ds) h
    have hne : (OrderedTree.node r (d :: ds)).children ≠ [] := List.cons_ne_nil _ _
    have hlast : ((OrderedTree.node r (d :: ds)).children.getLast hne).label = r :=
      h _ (List.getLast_mem (List.cons_ne_nil d ds))
    rw [nodeCdes_eq_of_ne_nil hne, hlast, OrderedTree.label_node, OrderedTree.children_node,
      hrep, ← List.replicate_succ, List.strictDescentCount_replicate, zero_add,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl r))]

private lemma sumNodeCdes_eq_treeCdes_of_label (r : ℕ) (d : OrderedTree ℕ) (hdl : d.label = r)
    (hpos : ∀ c ∈ d.children, 0 < c.label) :
    sumNodeCdes d = (treeCdes (.node 0 d.children) - 1) +
      (if treeFirst (.node 0 d.children) < (r : WithTop ℕ) then 1 else 0) +
      (if (r : WithBot ℕ) < treeLast (.node 0 d.children) then 1 else 0) := by
  cases d with
  | node dl cs =>
    rw [OrderedTree.label_node] at hdl
    subst hdl
    rw [OrderedTree.children_node] at hpos ⊢
    cases cs with
    | nil =>
      simp only [sumNodeCdes_node, nodeCdes_leaf, List.map_nil, List.sum_nil, add_zero,
        treeCdes_leaf, Nat.sub_self, treeFirst_leaf, treeLast_leaf]
      have h1 : ¬ ((⊤ : WithTop ℕ) < (dl : WithTop ℕ)) := not_lt.mpr le_top
      have h2 : ¬ ((dl : WithBot ℕ) < (⊥ : WithBot ℕ)) := not_lt.mpr bot_le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    | cons c cs' =>
      have hc : 0 < c.label := hpos c List.mem_cons_self
      have hlt : ((0 : ℕ) : WithBot ℕ) < treeLast (.node 0 (c :: cs')) :=
        zero_lt_treeLast_of_pos hpos
      have hlast : treeLast (.node dl (c :: cs')) = treeLast (.node 0 (c :: cs')) := by
        rw [treeLast_node, ← treeLast_node 0]
      simp only [sumNodeCdes_node, nodeCdes_def, OrderedTree.label_node,
        OrderedTree.children_node, List.map_cons, List.strictDescentCount_cons_cons,
        not_lt.mpr hc.le, ↓reduceIte, zero_add, treeCdes_node_cons, hlt,
        treeFirst_node_cons, Nat.cast_lt, hlast]
      omega

private lemma getLast_cons_flatMap (r : ℕ) :
    ∀ ds : List (OrderedTree ℕ),
      (r :: (ds.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r])).getLast
        (cons_flatMap_append_singleton_ne_nil r ds) = r
  | [] => by simp
  | d :: ds => by
    have hrew : r :: ((d :: ds).flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) =
        (r :: phiTree (.node 0 d.children)) ++
          (r :: (ds.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r])) := by
      rw [List.flatMap_cons, List.append_assoc, List.singleton_append, ← List.cons_append]
    simp_rw [hrew]
    rw [List.getLast_append_of_ne_nil _ (cons_flatMap_append_singleton_ne_nil r ds)]
    exact getLast_cons_flatMap r ds

private lemma strictDescentCount_cons_flatMap (r : ℕ) :
    ∀ ds : List (OrderedTree ℕ),
      (r :: (ds.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r])).strictDescentCount =
        (ds.map fun d ↦
          ((phiTree (.node 0 d.children)).stirlingDes - 1) +
            (if wordFirst (phiTree (.node 0 d.children)) < (r : WithTop ℕ) then 1 else 0) +
            (if (r : WithBot ℕ) < wordLast (phiTree (.node 0 d.children)) then 1 else 0)).sum
  | [] => by simp
  | d :: ds => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, ← List.cons_append,
      List.strictDescentCount_append (List.cons_ne_nil r _)
        (cons_flatMap_append_singleton_ne_nil r ds),
      strictDescentCount_cons_flatMap r ds, List.map_cons, List.sum_cons, List.head_cons]
    cases hw : phiTree (.node 0 d.children) with
    | nil =>
      simp only [List.strictDescentCount_singleton, List.getLast_singleton, lt_self_iff_false,
        ↓reduceIte, zero_add, List.stirlingDes_nil, Nat.sub_self, wordFirst_nil, wordLast_nil]
      have h1 : ¬ ((⊤ : WithTop ℕ) < (r : WithTop ℕ)) := not_lt.mpr le_top
      have h2 : ¬ ((r : WithBot ℕ) < (⊥ : WithBot ℕ)) := not_lt.mpr bot_le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      omega
    | cons a w' =>
      have hne : a :: w' ≠ [] := List.cons_ne_nil a w'
      have hu : (r :: a :: w') = [r] ++ (a :: w') := rfl
      have hlast_lt : ((r : WithBot ℕ) < wordLast (a :: w')) ↔ r < (a :: w').getLast hne := by
        rw [wordLast_eq_coe_getLast hne]
        exact WithBot.coe_lt_coe
      rw [List.getLast_cons hne, hu, List.strictDescentCount_append (List.cons_ne_nil r []) hne,
        List.strictDescentCount_singleton, zero_add, List.head_cons, List.getLast_singleton,
        List.stirlingDes_def, wordFirst_cons]
      simp only [Nat.cast_lt, hlast_lt]
      omega

/-- `phiTree` converts cyclic descents of `t ∈ \mathcal{T}_{\mathcal{M}}` to word descents. -/
theorem treeCdes_eq_stirlingDes_phiTree {M : Multiset ℕ} {t : OrderedTree ℕ} (ht : IsTreeM M t) :
    treeCdes t = (phiTree t).stirlingDes := by
  refine treeM_ind (fun _ t ↦ treeCdes t = (phiTree t).stirlingDes) ?_ ?_ ht
  · intro _ _
    rw [treeCdes_leaf, phiTree_leaf, List.stirlingDes_nil]
  · intro M r sub cs' ht0 ihsub ihcs
    have hval : HasValidTreeLevels M true (.node r sub) :=
      (hasValidTreeLevels_false_node M 0 (.node r sub :: cs')).mp
        (isTreeM_iff.mp ht0).2.2.2 (.node r sub) List.mem_cons_self
    have hsub_val := (hasValidTreeLevels_true_node M r sub).mp hval
    have hr_pos : 0 < r := hsub_val.1
    have hcs_pos : ∀ d ∈ cs', 0 < d.label := fun d hd ↦
      pos_of_mem_preOrderLabels_tail ht0 (by
        rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.mem_flatten]
        exact ⟨d.preOrderLabels, List.mem_map.mpr ⟨d, List.mem_cons_of_mem _ hd, rfl⟩,
          d.label_mem_preOrderLabels⟩)
    have hcdes_lhs : treeCdes (.node 0 (.node r sub :: cs')) =
        treeCdes (.node 0 cs') +
          (if treeFirst (.node 0 cs') < (r : WithTop ℕ) then 1 else 0) +
          (sub.map fun d ↦ (treeCdes (.node 0 d.children) - 1) +
            (if treeFirst (.node 0 d.children) < (r : WithTop ℕ) then 1 else 0) +
            (if (r : WithBot ℕ) < treeLast (.node 0 d.children) then 1 else 0)).sum := by
      rw [treeCdes_node_cons, sumNodeCdes_node, List.map_cons, List.sum_cons,
        sumNodeCdes_node, nodeCdes_eq_zero_of_all_eq r sub fun d hd ↦ (hsub_val.2.2 d hd).1,
        zero_add]
      have h1 := nodeCdes_node_zero_cons_add r sub cs' hr_pos hcs_pos
      have h2 : (sub.map sumNodeCdes).sum =
          (sub.map fun d ↦ (treeCdes (.node 0 d.children) - 1) +
            (if treeFirst (.node 0 d.children) < (r : WithTop ℕ) then 1 else 0) +
            (if (r : WithBot ℕ) < treeLast (.node 0 d.children) then 1 else 0)).sum := by
        refine congrArg List.sum (List.map_congr_left fun d hd ↦ ?_)
        refine sumNodeCdes_eq_treeCdes_of_label r d (hsub_val.2.2 d hd).1 fun e he ↦ ?_
        exact pos_of_mem_preOrderLabels_tail ht0 (by
          rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.mem_flatten]
          refine ⟨(OrderedTree.node r sub).preOrderLabels,
            List.mem_map.mpr ⟨OrderedTree.node r sub, List.mem_cons_self, rfl⟩, ?_⟩
          exact OrderedTree.mem_preOrderLabels_of_mem_children (t := .node r sub) hd
            (OrderedTree.mem_preOrderLabels_of_mem_children he e.label_mem_preOrderLabels))
      omega
    have hcdes_rhs : (phiTree (.node 0 (.node r sub :: cs'))).stirlingDes =
        (phiTree (.node 0 cs')).stirlingDes +
          (if wordFirst (phiTree (.node 0 cs')) < (r : WithTop ℕ) then 1 else 0) +
          (sub.map fun d ↦
            ((phiTree (.node 0 d.children)).stirlingDes - 1) +
              (if wordFirst (phiTree (.node 0 d.children)) < (r : WithTop ℕ)
                then 1 else 0) +
              (if (r : WithBot ℕ) < wordLast (phiTree (.node 0 d.children))
                then 1 else 0)).sum := by
      rw [phiTree_node_cons, List.stirlingDes_def]
      have hu_cnt := strictDescentCount_cons_flatMap r sub
      cases hv : phiTree (.node 0 cs') with
      | nil =>
        simp only [List.append_nil, List.stirlingDes_nil, wordFirst_nil]
        have hnot : ¬ ((⊤ : WithTop ℕ) < (r : WithTop ℕ)) := not_lt.mpr le_top
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hu_cnt]
        omega
      | cons b v' =>
        have hne : b :: v' ≠ [] := List.cons_ne_nil b v'
        rw [List.strictDescentCount_append (cons_flatMap_append_singleton_ne_nil r sub) hne,
          getLast_cons_flatMap r sub, List.head_cons, List.stirlingDes_def, wordFirst_cons,
          hu_cnt]
        simp only [Nat.cast_lt]
        omega
    rw [hcdes_lhs, hcdes_rhs, ihcs, treeFirst_eq_wordFirst_phiTree (.node 0 cs')]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun d hd ↦ ?_)
    rw [ihsub d hd, treeFirst_eq_wordFirst_phiTree (.node 0 d.children),
      treeLast_eq_wordLast_phiTree (.node 0 d.children)]

/-! ### 4. Inverse Map `invPhiTree` and Two-Sided Inversion -/

private def splitAtVal (r : ℕ) : List ℕ → List (List ℕ) × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let p := splitAtVal r xs
    if x = r then ([] :: p.1, p.2)
    else match p.1 with
      | [] => ([], x :: p.2)
      | w :: segs => ((x :: w) :: segs, p.2)

private lemma splitAtVal_spec (r : ℕ) : ∀ xs : List ℕ,
    xs = ((splitAtVal r xs).1.flatMap fun w ↦ w ++ [r]) ++ (splitAtVal r xs).2 ∧
    (∀ w ∈ (splitAtVal r xs).1, r ∉ w) ∧ r ∉ (splitAtVal r xs).2
  | [] => by simp [splitAtVal]
  | x :: xs => by
    obtain ⟨heq, hsegs, hsuf⟩ := splitAtVal_spec r xs
    rw [splitAtVal]
    by_cases hxr : x = r
    · subst hxr
      simp only [↓reduceIte, List.flatMap_cons, List.nil_append, List.cons_append, List.mem_cons]
      refine ⟨congrArg (x :: ·) heq, fun w hw ↦ ?_, hsuf⟩
      rcases hw with rfl | hw'
      · exact List.not_mem_nil
      · exact hsegs w hw'
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxr]
      cases h1 : (splitAtVal r xs).1 with
      | nil =>
        rw [h1, List.flatMap_nil, List.nil_append] at heq
        simp only [List.flatMap_nil, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, List.mem_cons, not_or, true_and]
        exact ⟨congrArg (x :: ·) heq, Ne.symm hxr, hsuf⟩
      | cons w segs =>
        rw [h1] at heq hsegs
        simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.mem_cons] at heq ⊢
        refine ⟨congrArg (x :: ·) heq, fun u hu ↦ ?_, hsuf⟩
        rcases hu with rfl | hu'
        · rw [List.mem_cons, not_or]
          exact ⟨Ne.symm hxr, hsegs w List.mem_cons_self⟩
        · exact hsegs u (List.mem_cons_of_mem w hu')

private lemma length_le_length_flatMap_append_singleton {r : ℕ} {w : List ℕ} :
    ∀ {segs : List (List ℕ)}, w ∈ segs → w.length < (segs.flatMap fun u ↦ u ++ [r]).length
  | u :: us, h => by
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_singleton]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := length_le_length_flatMap_append_singleton (r := r) h'
      omega

private lemma splitAtVal_length_lt {r : ℕ} {xs : List ℕ} :
    (∀ w ∈ (splitAtVal r xs).1, w.length < (r :: xs).length) ∧
    (splitAtVal r xs).2.length < (r :: xs).length := by
  have heq := (splitAtVal_spec r xs).1
  have hlen : xs.length = ((splitAtVal r xs).1.flatMap fun w ↦ w ++ [r]).length +
      (splitAtVal r xs).2.length := by
    conv_lhs => rw [heq, List.length_append]
  rw [List.length_cons]
  refine ⟨fun w hw ↦ ?_, by omega⟩
  have := length_le_length_flatMap_append_singleton (r := r) hw
  omega

private lemma eq_of_append_cons_eq {α : Type*} {r : α} :
    ∀ {w₁ w₂ t₁ t₂ : List α}, r ∉ w₁ → r ∉ w₂ →
      w₁ ++ r :: t₁ = w₂ ++ r :: t₂ → w₁ = w₂ ∧ t₁ = t₂
  | [], [], t₁, t₂, _, _, heq => by
    simp only [List.nil_append, List.cons.injEq] at heq
    exact ⟨rfl, heq.2⟩
  | [], b :: w₂, t₁, t₂, _, hr₂, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd (heq.1 ▸ List.mem_cons_self) hr₂
  | a :: w₁, [], t₁, t₂, hr₁, _, heq => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact absurd (heq.1.symm ▸ List.mem_cons_self) hr₁
  | a :: w₁, b :: w₂, t₁, t₂, hr₁, hr₂, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    rw [List.mem_cons, not_or] at hr₁ hr₂
    have ih := eq_of_append_cons_eq hr₁.2 hr₂.2 heq.2
    exact ⟨congrArg₂ (· :: ·) heq.1 ih.1, ih.2⟩

private lemma splitAtVal_unique_aux {r : ℕ} :
    ∀ {segs₁ segs₂ : List (List ℕ)} {suf₁ suf₂ : List ℕ},
      (∀ w ∈ segs₁, r ∉ w) → r ∉ suf₁ → (∀ w ∈ segs₂, r ∉ w) → r ∉ suf₂ →
      (segs₁.flatMap fun w ↦ w ++ [r]) ++ suf₁ =
        (segs₂.flatMap fun w ↦ w ++ [r]) ++ suf₂ →
      segs₁ = segs₂ ∧ suf₁ = suf₂
  | [], [], suf₁, suf₂, _, _, _, _, heq => ⟨rfl, by simpa using heq⟩
  | [], w :: _, suf₁, _, _, hs₁, _, _, heq => by
    have hr : r ∈ (([] : List (List ℕ)).flatMap fun u ↦ u ++ [r]) ++ suf₁ := by
      rw [heq]; simp
    simp only [List.flatMap_nil, List.nil_append] at hr
    exact absurd hr hs₁
  | w :: _, [], _, suf₂, _, _, _, hs₂, heq => by
    have hr : r ∈ (([] : List (List ℕ)).flatMap fun u ↦ u ++ [r]) ++ suf₂ := by
      rw [← heq]; simp
    simp only [List.flatMap_nil, List.nil_append] at hr
    exact absurd hr hs₂
  | w₁ :: s₁, w₂ :: s₂, suf₁, suf₂, h₁, hs₁, h₂, hs₂, heq => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at heq
    obtain ⟨rfl, heq'⟩ := eq_of_append_cons_eq (h₁ w₁ List.mem_cons_self)
      (h₂ w₂ List.mem_cons_self) heq
    obtain ⟨rfl, rfl⟩ := splitAtVal_unique_aux
      (fun u hu ↦ h₁ u (List.mem_cons_of_mem _ hu)) hs₁
      (fun u hu ↦ h₂ u (List.mem_cons_of_mem _ hu)) hs₂ heq'
    exact ⟨rfl, rfl⟩

private lemma splitAtVal_unique {r : ℕ} {segs : List (List ℕ)} {suffix xs : List ℕ}
    (heq : xs = (segs.flatMap fun w ↦ w ++ [r]) ++ suffix)
    (hsegs : ∀ w ∈ segs, r ∉ w) (hsuf : r ∉ suffix) :
    splitAtVal r xs = (segs, suffix) := by
  have hsp := splitAtVal_spec r xs
  have huniq := splitAtVal_unique_aux hsp.2.1 hsp.2.2 hsegs hsuf (hsp.1.symm.trans heq)
  exact Prod.ext huniq.1 huniq.2

/-- Explicit inverse `\phi^{-1}` of `phiTree`, splitting recursively at all occurrences of the
leading entry `r`. -/
def invPhiTree : List ℕ → OrderedTree ℕ
  | [] => .node 0 []
  | r :: rest =>
    let p := splitAtVal r rest
    let sub := p.1.attach.map fun ⟨w, _⟩ ↦ .node r (invPhiTree w).children
    let cs := (invPhiTree p.2).children
    .node 0 (.node r sub :: cs)
termination_by π => π.length
decreasing_by
  · exact splitAtVal_length_lt.1 _ ‹_›
  · exact splitAtVal_length_lt.2

@[simp, grind =]
theorem invPhiTree_nil : invPhiTree [] = .node 0 [] := by
  rw [invPhiTree]

private lemma invPhiTree_cons (r : ℕ) (rest : List ℕ) :
    invPhiTree (r :: rest) =
      let p := splitAtVal r rest
      .node 0 (.node r (p.1.map fun w ↦ .node r (invPhiTree w).children) ::
        (invPhiTree p.2).children) := by
  rw [invPhiTree]
  dsimp only
  congr 3
  exact list_attach_map_congr fun _ ↦ rfl

/-- The root label of `invPhiTree π` is always `0`. -/
@[simp]
theorem invPhiTree_label (π : List ℕ) : (invPhiTree π).label = 0 := by
  cases π with
  | nil => rw [invPhiTree_nil, OrderedTree.label_node]
  | cons r rest => rw [invPhiTree_cons, OrderedTree.label_node]

/-- Right-inverse property `phiTree (invPhiTree π) = π` for all words `π`. -/
theorem phiTree_invPhiTree (π : List ℕ) : phiTree (invPhiTree π) = π := by
  suffices h : ∀ (n : ℕ) (π : List ℕ), π.length ≤ n → phiTree (invPhiTree π) = π from
    h π.length π le_rfl
  intro n
  induction n with
  | zero =>
    intro π hn
    cases π with
    | nil => rw [invPhiTree_nil, phiTree_leaf]
    | cons _ _ => simp at hn
  | succ n ih =>
    intro π hn
    cases π with
    | nil => rw [invPhiTree_nil, phiTree_leaf]
    | cons r rest =>
      rw [invPhiTree_cons]
      dsimp only
      rw [phiTree_node_cons]
      have hspec := splitAtVal_spec r rest
      have hlen := splitAtVal_length_lt (r := r) (xs := rest)
      have hflat : ((splitAtVal r rest).1.map fun w ↦
          OrderedTree.node r (invPhiTree w).children).flatMap
            (fun d ↦ phiTree (.node 0 d.children) ++ [r]) =
          (splitAtVal r rest).1.flatMap fun w ↦ w ++ [r] := by
        rw [List.flatMap_map]
        refine congrArg List.flatten (List.map_congr_left fun w hw ↦ ?_)
        have hw_lt : w.length ≤ n := by
          have := hlen.1 w hw; rw [List.length_cons] at this hn; omega
        have hroot : OrderedTree.node 0 (invPhiTree w).children = invPhiTree w := by
          rw [← invPhiTree_label w, OrderedTree.node_label_children]
        rw [OrderedTree.children_node, hroot, ih w hw_lt]
      have hsuf_lt : (splitAtVal r rest).2.length ≤ n := by
        have := hlen.2; rw [List.length_cons] at this hn; omega
      have hroot_suf : OrderedTree.node 0 (invPhiTree (splitAtVal r rest).2).children =
          invPhiTree (splitAtVal r rest).2 := by
        rw [← invPhiTree_label (splitAtVal r rest).2, OrderedTree.node_label_children]
      rw [hflat, hroot_suf, ih _ hsuf_lt, List.cons_append, ← hspec.1]

/-- Multiplicity preservation of `invPhiTree`: `(invPhiTree π).preOrderLabels` adds `0` to `π`. -/
theorem preOrderLabels_invPhiTree_coe (π : List ℕ) :
    ((invPhiTree π).preOrderLabels : Multiset ℕ) = 0 ::ₘ (π : Multiset ℕ) := by
  suffices h : ∀ (n : ℕ) (π : List ℕ), π.length ≤ n →
      ((invPhiTree π).preOrderLabels : Multiset ℕ) = 0 ::ₘ (π : Multiset ℕ) from
    h π.length π le_rfl
  intro n
  induction n with
  | zero =>
    intro π hn
    cases π with
    | nil => simp [invPhiTree_nil, OrderedTree.preOrderLabels_node]
    | cons _ _ => simp at hn
  | succ n ih =>
    intro π hn
    cases π with
    | nil => simp [invPhiTree_nil, OrderedTree.preOrderLabels_node]
    | cons r rest =>
      have hspec := splitAtVal_spec r rest
      have hlen := splitAtVal_length_lt (r := r) (xs := rest)
      rw [invPhiTree_cons]
      dsimp only
      rw [OrderedTree.preOrderLabels_node, List.map_cons, List.flatten_cons,
        OrderedTree.preOrderLabels_node, List.cons_append, ← Multiset.cons_coe,
        ← Multiset.cons_coe, ← Multiset.coe_add, coe_flatten_eq_sum_map,
        coe_flatten_eq_sum_map, List.map_map, List.map_map]
      have hsub : ((splitAtVal r rest).1.map
          ((Multiset.ofList ∘ OrderedTree.preOrderLabels) ∘
            fun w ↦ OrderedTree.node r (invPhiTree w).children)).sum =
          ((splitAtVal r rest).1.flatMap fun w ↦ w ++ [r] : Multiset ℕ) := by
        rw [coe_flatMap_eq_sum_map]
        refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
        have hw_lt : w.length ≤ n := by
          have := hlen.1 w hw; rw [List.length_cons] at this hn; omega
        have ihw := ih w hw_lt
        have htail : ((invPhiTree w).preOrderLabels.tail : Multiset ℕ) = (w : Multiset ℕ) := by
          have h0 : (invPhiTree w).preOrderLabels = 0 :: (invPhiTree w).preOrderLabels.tail := by
            have hl := invPhiTree_label w
            cases htree : invPhiTree w with
            | node wl wcs => rw [htree, OrderedTree.label_node] at hl; subst hl; rfl
          exact (Multiset.cons_inj_right 0).mp (by rw [Multiset.cons_coe, ← h0]; exact ihw)
        have htail_eq : ((invPhiTree w).children.map OrderedTree.preOrderLabels).flatten =
            (invPhiTree w).preOrderLabels.tail := by
          cases htree : invPhiTree w with
          | node wl wcs => simp [OrderedTree.preOrderLabels_node]
        change Multiset.ofList (OrderedTree.node r (invPhiTree w).children).preOrderLabels =
          Multiset.ofList (w ++ [r])
        rw [OrderedTree.preOrderLabels_node, htail_eq, ← Multiset.cons_coe, htail,
          ← Multiset.coe_add, Multiset.coe_singleton, add_comm, ← Multiset.singleton_add]
      have hsuf_lt : (splitAtVal r rest).2.length ≤ n := by
        have := hlen.2; rw [List.length_cons] at this hn; omega
      have ihsuf := ih _ hsuf_lt
      have hsuf_tail : (((invPhiTree (splitAtVal r rest).2).children.map
          OrderedTree.preOrderLabels).flatten : Multiset ℕ) =
          ((splitAtVal r rest).2 : Multiset ℕ) := by
        have h0 : (invPhiTree (splitAtVal r rest).2).preOrderLabels =
            0 :: ((invPhiTree (splitAtVal r rest).2).children.map
              OrderedTree.preOrderLabels).flatten := by
          have hl := invPhiTree_label (splitAtVal r rest).2
          cases htree : invPhiTree (splitAtVal r rest).2 with
          | node wl wcs =>
            rw [htree, OrderedTree.label_node] at hl
            subst hl
            simp [OrderedTree.preOrderLabels_node]
        exact (Multiset.cons_inj_right 0).mp (by rw [Multiset.cons_coe, ← h0]; exact ihsuf)
      have hxs_eq : (List.map Multiset.ofList
          ((invPhiTree (splitAtVal r rest).2).children.map OrderedTree.preOrderLabels)).sum =
          ((splitAtVal r rest).2 : Multiset ℕ) := by
        rw [← coe_flatten_eq_sum_map]
        exact hsuf_tail
      rw [hsub, hxs_eq, Multiset.coe_add, ← hspec.1, Multiset.cons_coe]

private lemma invPhiTree_preOrderLabels_tail_coe (π : List ℕ) :
    ((invPhiTree π).preOrderLabels.tail : Multiset ℕ) = (π : Multiset ℕ) := by
  have h0 : (invPhiTree π).preOrderLabels = 0 :: (invPhiTree π).preOrderLabels.tail := by
    have hl := invPhiTree_label π
    cases h : invPhiTree π with
    | node l cs => rw [h, OrderedTree.label_node] at hl; subst hl; rfl
  exact (Multiset.cons_inj_right 0).mp (by
    rw [Multiset.cons_coe, ← h0]; exact preOrderLabels_invPhiTree_coe π)

private lemma mem_preOrderLabels_of_mem_tail {t : OrderedTree ℕ} {x : ℕ}
    (hx : x ∈ t.preOrderLabels.tail) : x ∈ t.preOrderLabels := by
  cases t; exact List.mem_cons_of_mem _ hx

private lemma notMem_of_isQuasiStirlingWord_split {r : ℕ} {a b : List ℕ}
    (hqs : IsQuasiStirlingWord (r :: (a ++ [r] ++ b))) {x : ℕ} (hx : x ≠ r) (hxa : x ∈ a) :
    x ∉ b := by
  intro hxb
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hxa
  obtain ⟨l', hl', hbl⟩ := List.getElem_of_mem hxb
  set π := r :: (a ++ [r] ++ b)
  set j := j' + 1
  set k := a.length + 1
  set l := a.length + 1 + l' + 1
  have hi : 0 < π.length := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
  have hj : j < π.length := by simp only [π, List.length_cons, List.length_append]; omega
  have hk : k < π.length := by simp only [π, List.length_cons, List.length_append]; omega
  have hl : l < π.length := by simp only [π, List.length_cons, List.length_append]; omega
  have hpi : π[0] = r := rfl
  have hpk : π[k] = r := by
    have h1 : π[k] = ((a ++ [r]) ++ b)[a.length]'(by simp) := rfl
    rw [h1, List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
    simp
  have hpj : π[j] = a[j'] := by
    have h1 : π[j] = ((a ++ [r]) ++ b)[j']'(by simp; omega) := rfl
    rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  have hpl : π[l] = b[l'] := by
    have h1 : π[l] = ((a ++ [r]) ++ b)[a.length + 1 + l']'(by simp; omega) := rfl
    rw [h1, List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left]
  have heq := (isQuasiStirlingWord_iff.mp hqs) hi hj hk hl (by omega) (by omega) (by omega)
    (hpi.trans hpk.symm) (hpj.trans (hpl.trans hbl).symm)
  exact hx (hpi.symm.trans (heq.trans hpj)).symm

private lemma split_count_eq_of_isQuasiStirlingWord {r : ℕ} :
    ∀ {segs : List (List ℕ)} {suffix : List ℕ},
      IsQuasiStirlingWord (r :: ((segs.flatMap fun w ↦ w ++ [r]) ++ suffix)) →
      (∀ w ∈ segs, r ∉ w) → r ∉ suffix →
      (∀ w ∈ segs, ∀ x ∈ w,
        (r :: ((segs.flatMap fun u ↦ u ++ [r]) ++ suffix)).count x = w.count x) ∧
      (∀ x ∈ suffix,
        (r :: ((segs.flatMap fun u ↦ u ++ [r]) ++ suffix)).count x = suffix.count x)
  | [], suffix, _, _, hsuf =>
    ⟨fun _ h ↦ absurd h List.not_mem_nil, fun x hx ↦ by
      have hxr : x ≠ r := fun h ↦ hsuf (h ▸ hx)
      rw [List.flatMap_nil, List.nil_append, List.count_cons_of_ne hxr.symm]⟩
  | w :: segs', suffix, hqs, hsegs, hsuf => by
    set tail := (segs'.flatMap fun u ↦ u ++ [r]) ++ suffix
    have hpi : r :: (((w :: segs').flatMap fun u ↦ u ++ [r]) ++ suffix) =
        r :: ((w ++ [r]) ++ tail) := by
      rw [List.flatMap_cons, List.append_assoc]
    rw [hpi] at hqs ⊢
    have hw_r : r ∉ w := hsegs w List.mem_cons_self
    have hw_not_tail : ∀ x ∈ w, x ∉ tail := fun x hxw ↦
      notMem_of_isQuasiStirlingWord_split hqs (fun h ↦ hw_r (h ▸ hxw)) hxw
    have htail_sub : List.Sublist (r :: tail) (r :: ((w ++ [r]) ++ tail)) :=
      (List.sublist_append_right (w ++ [r]) tail).cons_cons r
    have hqs_tail : IsQuasiStirlingWord (r :: tail) := hqs.sublist htail_sub
    obtain ⟨ih_segs, ih_suf⟩ := split_count_eq_of_isQuasiStirlingWord hqs_tail
      (fun u hu ↦ hsegs u (List.mem_cons_of_mem w hu)) hsuf
    have hcnt_w : ∀ x ∈ w, (r :: ((w ++ [r]) ++ tail)).count x = w.count x := by
      intro x hxw
      have hxr : x ≠ r := fun h ↦ hw_r (h ▸ hxw)
      rw [List.count_cons_of_ne hxr.symm, List.count_append, List.count_append,
        List.count_eq_zero.mpr (by simp [hxr] : x ∉ [r]),
        List.count_eq_zero.mpr (hw_not_tail x hxw)]
      omega
    have hcnt_tail : ∀ x ∈ tail, x ≠ r →
        (r :: ((w ++ [r]) ++ tail)).count x = (r :: tail).count x := by
      intro x hxt hxr
      have hxnw : x ∉ w := fun hxw ↦ hw_not_tail x hxw hxt
      rw [List.count_cons_of_ne hxr.symm, List.count_cons_of_ne hxr.symm, List.count_append,
        List.count_append, List.count_eq_zero.mpr hxnw,
        List.count_eq_zero.mpr (by simp [hxr] : x ∉ [r])]
      omega
    refine ⟨fun u hu x hxu ↦ ?_, fun x hxs ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcnt_w x hxu
      · have hxr : x ≠ r := fun h ↦ hsegs u hu (h ▸ hxu)
        have hxt : x ∈ tail := List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
          ⟨u, hu', List.mem_append.mpr (Or.inl hxu)⟩))
        exact (hcnt_tail x hxt hxr).trans (ih_segs u hu' x hxu)
    · have hxr : x ≠ r := fun h ↦ hsuf (h ▸ hxs)
      have hxt : x ∈ tail := List.mem_append.mpr (Or.inr hxs)
      exact (hcnt_tail x hxt hxr).trans (ih_suf x hxs)

private lemma count_flatMap_append_singleton_self (r : ℕ) :
    ∀ (segs : List (List ℕ)), (∀ w ∈ segs, r ∉ w) →
      (segs.flatMap fun w ↦ w ++ [r]).count r = segs.length
  | [], _ => by simp
  | w :: segs, h => by
    rw [List.flatMap_cons, List.count_append, List.count_append,
      List.count_eq_zero.mpr (h w List.mem_cons_self), List.count_singleton_self,
      count_flatMap_append_singleton_self r segs fun u hu ↦ h u (List.mem_cons_of_mem w hu),
      List.length_cons]
    omega

/-- Image of quasi-Stirling permutations under `invPhiTree` lies in
`\mathcal{T}_{\mathcal{M}}`. -/
theorem isTreeM_invPhiTree {M : Multiset ℕ} {π : List ℕ}
    (hM : (π : Multiset ℕ) = M) (hqs : IsQuasiStirlingWord π) (hpos : ∀ x ∈ M, 0 < x) :
    IsTreeM M (invPhiTree π) := by
  suffices hval : ∀ (n : ℕ) (π : List ℕ), π.length ≤ n →
      IsQuasiStirlingWord π → (∀ x ∈ π, 0 < x) →
      HasValidTreeLevels (π : Multiset ℕ) false (invPhiTree π) by
    rw [isTreeM_iff, invPhiTree_label, preOrderLabels_invPhiTree_coe, hM]
    refine ⟨hpos, rfl, rfl, ?_⟩
    exact hM ▸ hval π.length π le_rfl hqs fun x hx ↦ hpos x (hM ▸ Multiset.mem_coe.mpr hx)
  intro n
  induction n with
  | zero =>
    intro π hn _ _
    cases π with
    | nil => simp [invPhiTree_nil]
    | cons _ _ => simp at hn
  | succ n ih =>
    intro π hn hqs hπpos
    cases π with
    | nil => simp [invPhiTree_nil]
    | cons r rest =>
      have hspec := splitAtVal_spec r rest
      have hlen := splitAtVal_length_lt (r := r) (xs := rest)
      have hcnt_eq := split_count_eq_of_isQuasiStirlingWord
        (hspec.1 ▸ hqs) hspec.2.1 hspec.2.2
      rw [invPhiTree_cons]
      dsimp only
      rw [hasValidTreeLevels_false_node]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [hasValidTreeLevels_true_node]
        have hr_pos : 0 < r := hπpos r List.mem_cons_self
        have hr_cnt : ((r :: rest : List ℕ) : Multiset ℕ).count r - 1 =
            (splitAtVal r rest).1.length := by
          rw [Multiset.coe_count, List.count_cons_self]
          conv_lhs => rw [hspec.1]
          rw [List.count_append, count_flatMap_append_singleton_self r _ hspec.2.1,
            List.count_eq_zero.mpr hspec.2.2]
          omega
        refine ⟨hr_pos, by rw [List.length_map, hr_cnt], fun d hd ↦ ?_⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
        refine ⟨rfl, ?_⟩
        have hw_sub : List.Sublist w (r :: rest) := by
          conv_rhs => rw [hspec.1]
          refine .cons _ (List.Sublist.trans ?_ (List.sublist_append_left _ _))
          have hmem_sub : ∀ segs : List (List ℕ),
              w ∈ segs → List.Sublist w (segs.flatMap fun u ↦ u ++ [r]) := by
            intro segs hw'
            induction segs with
            | nil => exact absurd hw' List.not_mem_nil
            | cons u us ihu =>
              rw [List.flatMap_cons]
              rcases List.mem_cons.mp hw' with rfl | hwu
              · exact (List.sublist_append_left w [r]).trans
                  (List.sublist_append_left (w ++ [r]) _)
              · exact (ihu hwu).trans (List.sublist_append_right _ _)
          exact hmem_sub _ hw
        have hw_qs : IsQuasiStirlingWord w := hqs.sublist hw_sub
        have hw_pos : ∀ x ∈ w, 0 < x := fun x hx ↦ hπpos x (hw_sub.mem hx)
        have hw_lt : w.length ≤ n := by
          have := hlen.1 w hw; rw [List.length_cons] at this hn; omega
        have ihw := ih w hw_lt hw_qs hw_pos
        have hw_val_r : HasValidTreeLevels (w : Multiset ℕ) false
            (.node r (invPhiTree w).children) := by
          rw [hasValidTreeLevels_false_node]
          cases htw : invPhiTree w with
          | node wl wcs =>
            rw [htw] at ihw
            exact (hasValidTreeLevels_false_node _ wl wcs).mp ihw
        refine hw_val_r.congr_count (fun h ↦ by cases h) fun x hx ↦ ?_
        have hx_in_w : x ∈ w := by
          have htail' : (OrderedTree.node r (invPhiTree w).children).preOrderLabels.tail =
              (invPhiTree w).preOrderLabels.tail := by
            cases htw : invPhiTree w with
            | node wl wcs => simp [OrderedTree.preOrderLabels_node]
          rw [htail'] at hx
          exact Multiset.mem_coe.mp
            (invPhiTree_preOrderLabels_tail_coe w ▸ Multiset.mem_coe.mpr hx)
        rw [Multiset.coe_count, Multiset.coe_count]
        have := hcnt_eq.1 w hw x hx_in_w
        conv_lhs at this => rw [← hspec.1]
        exact this
      · have hsuf_sub : List.Sublist (splitAtVal r rest).2 (r :: rest) := by
          conv_rhs => rw [hspec.1]
          exact .cons _ (List.sublist_append_right _ _)
        have hsuf_qs : IsQuasiStirlingWord (splitAtVal r rest).2 := hqs.sublist hsuf_sub
        have hsuf_pos : ∀ x ∈ (splitAtVal r rest).2, 0 < x :=
          fun x hx ↦ hπpos x (hsuf_sub.mem hx)
        have hsuf_lt : (splitAtVal r rest).2.length ≤ n := by
          have := hlen.2; rw [List.length_cons] at this hn; omega
        have ihsuf := ih _ hsuf_lt hsuf_qs hsuf_pos
        have hc_val_suf : HasValidTreeLevels ((splitAtVal r rest).2 : Multiset ℕ) true c :=
          (hasValidTreeLevels_false_iff _ _).mp ihsuf c hc'
        have htail_suf : ∀ y ∈ (invPhiTree (splitAtVal r rest).2).preOrderLabels.tail,
            y ∈ (splitAtVal r rest).2 := fun y hy ↦
          Multiset.mem_coe.mp (invPhiTree_preOrderLabels_tail_coe _ ▸ Multiset.mem_coe.mpr hy)
        refine hc_val_suf.congr_count (fun _ ↦ ?_) (fun x hx ↦ ?_)
        · have hc_mem : c.label ∈ (splitAtVal r rest).2 := htail_suf c.label (by
            cases hts : invPhiTree (splitAtVal r rest).2 with
            | node sl scs =>
              rw [hts, OrderedTree.children_node] at hc'
              rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.mem_flatten]
              exact ⟨c.preOrderLabels, List.mem_map.mpr ⟨c, hc', rfl⟩,
                c.label_mem_preOrderLabels⟩)
          rw [Multiset.coe_count, Multiset.coe_count]
          have := hcnt_eq.2 c.label hc_mem
          conv_lhs at this => rw [← hspec.1]
          exact this
        · have hx_in_suf : x ∈ (splitAtVal r rest).2 := htail_suf x (by
            cases hts : invPhiTree (splitAtVal r rest).2 with
            | node sl scs =>
              rw [hts, OrderedTree.children_node] at hc'
              rw [OrderedTree.preOrderLabels_node, List.tail_cons, List.mem_flatten]
              exact ⟨c.preOrderLabels, List.mem_map.mpr ⟨c, hc', rfl⟩,
                mem_preOrderLabels_of_mem_tail hx⟩)
          rw [Multiset.coe_count, Multiset.coe_count]
          have := hcnt_eq.2 x hx_in_suf
          conv_lhs at this => rw [← hspec.1]
          exact this

/-- Left-inverse property `invPhiTree (phiTree t) = t` for `t ∈ \mathcal{T}_{\mathcal{M}}`. -/
theorem invPhiTree_phiTree {M : Multiset ℕ} {t : OrderedTree ℕ} (ht : IsTreeM M t) :
    invPhiTree (phiTree t) = t := by
  refine treeM_ind (fun _ t ↦ invPhiTree (phiTree t) = t) ?_ ?_ ht
  · intro _ _
    rw [phiTree_leaf, invPhiTree_nil]
  · intro M r sub cs' ht0 ihsub ihcs
    obtain ⟨hsub_r, hcs_r, _, _⟩ := treeM_child_disjoint_data ht0
    have hval : HasValidTreeLevels M true (.node r sub) :=
      (hasValidTreeLevels_false_node M 0 (.node r sub :: cs')).mp
        (isTreeM_iff.mp ht0).2.2.2 (.node r sub) List.mem_cons_self
    have hsub_val := (hasValidTreeLevels_true_node M r sub).mp hval
    have hmem_d : ∀ d ∈ sub, r ∉ phiTree (.node 0 d.children) := by
      intro d hd hr
      have hd_tree := treeM_relabel_child ht0 (t := .node 0 (.node r sub :: cs'))
        List.mem_cons_self hd
      have hd_coe := coe_phiTree_eq_of_isTreeM hd_tree
      exact hsub_r d hd (Multiset.mem_coe.mp (hd_coe ▸ Multiset.mem_coe.mpr hr))
    have hmem_cs : r ∉ phiTree (.node 0 cs') := by
      intro hr
      have hcs_tree := treeM_tail_children ht0
      have hcs_coe := coe_phiTree_eq_of_isTreeM hcs_tree
      exact hcs_r (Multiset.mem_coe.mp (hcs_coe ▸ Multiset.mem_coe.mpr hr))
    have hsegs : (sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) =
        (sub.map fun d ↦ phiTree (.node 0 d.children)).flatMap fun w ↦ w ++ [r] := by
      rw [List.flatMap_def, List.flatMap_def, List.map_map]; rfl
    have hsplit : splitAtVal r ((sub.flatMap fun d ↦ phiTree (.node 0 d.children) ++ [r]) ++
        phiTree (.node 0 cs')) =
        (sub.map fun d ↦ phiTree (.node 0 d.children), phiTree (.node 0 cs')) := by
      refine splitAtVal_unique (by rw [hsegs]) ?_ hmem_cs
      intro w hw
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
      exact hmem_d d hd
    rw [phiTree_node_cons, List.cons_append, invPhiTree_cons]
    dsimp only
    rw [hsplit]
    dsimp only
    have hsub_eq : (sub.map fun d ↦ phiTree (.node 0 d.children)).map
        (fun w ↦ OrderedTree.node r (invPhiTree w).children) = sub := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id sub]
      refine List.map_congr_left fun d hd ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      rw [ihsub d hd, OrderedTree.children_node, ← (hsub_val.2.2 d hd).1,
        OrderedTree.node_label_children]
    rw [ihcs, OrderedTree.children_node, hsub_eq]

/-! ### 5. Bijection `phiEquiv` (Theorem `\ref{thphi}`) and Equation `(\ref{tree})` -/

/-- Theorem `\ref{thphi}`: explicit bijection between `\mathcal{T}_{\mathcal{M}}` and
quasi-Stirling permutations `\overline{\mathcal{Q}}_{\mathcal{M}}`. -/
def phiEquiv {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) :
    TreeM M ≃ {π : List ℕ // π ∈ quasiStirlingPerms M} where
  toFun t := ⟨phiTree t.1, mem_quasiStirlingPerms.mpr
    ⟨coe_phiTree_eq_of_isTreeM t.2, isQuasiStirlingWord_phiTree t.2⟩⟩
  invFun π :=
    have hπ := mem_quasiStirlingPerms.mp π.2
    ⟨invPhiTree π.1, isTreeM_invPhiTree hπ.1 hπ.2 hM⟩
  left_inv t := Subtype.ext (invPhiTree_phiTree t.2)
  right_inv π := Subtype.ext (phiTree_invPhiTree π.1)

@[simp]
theorem phiEquiv_apply_val {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) (t : TreeM M) :
    (phiEquiv hM t).1 = phiTree t.1 := by
  rw [phiEquiv]; rfl

@[simp]
theorem phiEquiv_symm_apply_val {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x)
    (π : {π : List ℕ // π ∈ quasiStirlingPerms M}) :
    ((phiEquiv hM).symm π).1 = invPhiTree π.1 := by
  rw [phiEquiv]; rfl

/-- `phiEquiv` sends cyclic descents `cdes(T)` to `des(\phi(T))`. -/
theorem treeCdes_eq_stirlingDes_phiEquiv {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) (t : TreeM M) :
    treeCdes t.1 = (phiEquiv hM t).1.stirlingDes :=
  treeCdes_eq_stirlingDes_phiTree t.2

/-- `phiEquiv` preserves `first`. -/
theorem treeFirst_eq_wordFirst_phiEquiv {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) (t : TreeM M) :
    treeFirst t.1 = wordFirst (phiEquiv hM t).1 :=
  treeFirst_eq_wordFirst_phiTree t.1

/-- `phiEquiv` preserves `last`. -/
theorem treeLast_eq_wordLast_phiEquiv {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) (t : TreeM M) :
    treeLast t.1 = wordLast (phiEquiv hM t).1 :=
  treeLast_eq_wordLast_phiTree t.1

/-- Equation `(\ref{tree})` of `multis.tex`:
`\overline{Q}_{\mathcal{M}}(X) = \sum_{T \in \mathcal{T}_{\mathcal{M}}} X^{cdes(T)}`. -/
theorem quasiStirlingPoly_eq_sum_treeM (R : Type*) [Semiring R] {M : Multiset ℕ}
    (hM : ∀ x ∈ M, 0 < x) :
    quasiStirlingPoly R M = ∑ t : TreeM M, Polynomial.X ^ treeCdes t.1 := by
  rw [quasiStirlingPoly_eq_sum R inferInstance inferInstance M,
    ← Finset.sum_coe_sort (quasiStirlingPerms M) (fun π ↦ Polynomial.X ^ π.stirlingDes)]
  symm
  exact Fintype.sum_equiv (phiEquiv hM) _ _ fun t ↦
    congrArg (Polynomial.X ^ ·) (treeCdes_eq_stirlingDes_phiEquiv hM t)

end
end Papers.arxiv_2106_04347
