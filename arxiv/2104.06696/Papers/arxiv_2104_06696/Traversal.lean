module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.FrontierBDD
public import Cslib.Algorithms.Lean.TimeM

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottom-Up BDD Reduction and Top-`k` BFS Traversal Complexity (Theorems 2–3)

This module formalizes:
- Bottom-up dead-node BDD reduction (`main.tex:746-752`): `canReachOne`, `reduceBDD`,
  `reduceBDD_eval_eq`, `reduceBDD_size_le`, and `reduceBDD_no_dead_nodes`.
- Top-`k` BFS BDD traversal (`main.tex:755-820`) in `Cslib.Algorithms.Lean.TimeM` using
  `Cslib.Algorithms.Lean.TimeM.mergeSort`:
  - **Theorem 2 (`topKTraversal_time_bound`, `main.tex:802-808`)**:
    `(topKTraversal D w θ k).time ≤ 14 * k * D.bddSize * (Nat.clog 2 k + 1)` (`O(k |N| log k)`).
  - **Theorem 3 (`topKTraversal_space_bound`, `main.tex:811-818`)**:
    `topKPeakMemory D w θ k ≤ 3 * k * D.maxLayerSize` (`O(k |N_m|)`).

Exact semantic correctness and end-to-end joint non-vacuity witnesses are proved in
`Papers.arxiv_2104_06696.TraversalCorrectness`.

## Main definitions

* `Papers.arxiv_2104_06696.canReachOne`, `Papers.arxiv_2104_06696.reduceBDD`
* `Papers.arxiv_2104_06696.topK`, `Papers.arxiv_2104_06696.topKTraversal`,
  `Papers.arxiv_2104_06696.topKPeakMemory`

## Main results

* `Papers.arxiv_2104_06696.reduceBDD_eval_eq`
* `Papers.arxiv_2104_06696.reduceBDD_size_le`
* `Papers.arxiv_2104_06696.reduceBDD_no_dead_nodes`
* `Papers.arxiv_2104_06696.topKTraversal_time_bound` (Theorem 2)
* `Papers.arxiv_2104_06696.topKTraversal_space_bound` (Theorem 3)
-/

public section

namespace Papers.arxiv_2104_06696

open Cslib.Algorithms.Lean

/-! ### Section 1: Bottom-Up BDD Reduction (`main.tex:746-752`) -/

section BDDReduction

variable {m : ℕ}

/-- Whether node `u` at layer `i` can reach `.oneSink` (or an accepting final-layer node)
(`main.tex:747-751`). Computed bottom-up from layer `m` down to layer `0`. -/
def canReachOne (D : LayeredBDD m) :
    (i : ℕ) → (hi : i ≤ m) → Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩) → Bool
  | i, hi, u =>
    if hlt : i < m then
      let check : BDDTarget (D.layerSize ⟨i + 1, Nat.succ_lt_succ hlt⟩) → Bool
        | .zeroSink => false
        | .oneSink => true
        | .node v => canReachOne D (i + 1) hlt v
      check (D.zeroArc ⟨i, hlt⟩ u) || check (D.oneArc ⟨i, hlt⟩ u)
    else
      have heq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (le_antisymm hi (Nat.le_of_not_lt hlt))
      D.lastAccept (heq ▸ u)
termination_by i => m - i

/-- At the final layer `m`, `canReachOne` coincides with `lastAccept`. -/
theorem canReachOne_last (D : LayeredBDD m) (u : Fin (D.layerSize (Fin.last m))) :
    canReachOne D m le_rfl u = D.lastAccept u := by
  rw [canReachOne]; simp

/-- Recursive unfolding of `canReachOne` at layer `i < m`. -/
theorem canReachOne_step (D : LayeredBDD m) {i : ℕ} (hlt : i < m)
    (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hlt.le⟩)) :
    canReachOne D i hlt.le u =
      ((match D.zeroArc ⟨i, hlt⟩ u with
        | .zeroSink => false | .oneSink => true | .node v => canReachOne D (i + 1) hlt v) ||
       (match D.oneArc ⟨i, hlt⟩ u with
        | .zeroSink => false | .oneSink => true | .node v => canReachOne D (i + 1) hlt v)) := by
  rw [canReachOne]; simp only [hlt, dite_true]; rfl

/-- Any node with `canReachOne = false` evaluates to `false` on every assignment. -/
theorem evalFrom_eq_false_of_canReachOne_false (D : LayeredBDD m) (x : Fin m → Bool) :
    ∀ (i : ℕ) (hi : i ≤ m) (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
      canReachOne D i hi u = false → D.evalFrom x i hi u = false := by
  intro i hi
  induction hd : m - i generalizing i with
  | zero =>
    intro u hfalse
    have him : i = m := by omega
    subst i
    rw [canReachOne_last] at hfalse
    rw [LayeredBDD.evalFrom_last]
    exact hfalse
  | succ d ih =>
    intro u hfalse
    have hlt : i < m := by omega
    rw [canReachOne_step D hlt] at hfalse
    rw [Bool.or_eq_false_iff] at hfalse
    rw [LayeredBDD.evalFrom_step D x hlt]
    cases hx : x ⟨i, hlt⟩
    · simp only [LayeredBDD.arc_false]
      rcases h0 : D.zeroArc ⟨i, hlt⟩ u with _ | _ | v
      · rfl
      · simp [h0] at hfalse
      · exact ih (i + 1) hlt (by omega) v (by simpa [h0] using hfalse.1)
    · simp only [LayeredBDD.arc_true]
      rcases h1 : D.oneArc ⟨i, hlt⟩ u with _ | _ | v
      · rfl
      · simp [h1] at hfalse
      · exact ih (i + 1) hlt (by omega) v (by simpa [h1] using hfalse.2)

private def keepNode (D : LayeredBDD m) (i : Fin (m + 1)) (u : Fin (D.layerSize i)) : Bool :=
  if i.val = 0 then true else canReachOne D i.val (Nat.le_of_lt_succ i.is_lt) u

private def keptFinset (D : LayeredBDD m) (i : Fin (m + 1)) : Finset (Fin (D.layerSize i)) :=
  Finset.univ.filter fun u => keepNode D i u = true

private noncomputable def mapReducedTarget (D : LayeredBDD m) (i : Fin m) :
    BDDTarget (D.layerSize i.succ) → BDDTarget (keptFinset D i.succ).card
  | .zeroSink => .zeroSink
  | .oneSink => .oneSink
  | .node v =>
    if hv : v ∈ keptFinset D i.succ then .node ((keptFinset D i.succ).equivFin ⟨v, hv⟩)
    else .zeroSink

/-- Bottom-up dead-node elimination (`main.tex:746-752`): removes every non-root node whose
descendants can never reach `.oneSink` and redirects arcs to pruned nodes to `.zeroSink`. -/
noncomputable def reduceBDD (D : LayeredBDD m) : LayeredBDD m where
  layerSize i := (keptFinset D i).card
  root_unique := by
    have hall : keptFinset D 0 = Finset.univ := by
      ext u; simp [keptFinset, keepNode]
    rw [hall, Finset.card_univ, Fintype.card_fin, D.root_unique]
  zeroArc i idx :=
    mapReducedTarget D i (D.zeroArc i (((keptFinset D i.castSucc).equivFin).symm idx).1)
  oneArc i idx :=
    mapReducedTarget D i (D.oneArc i (((keptFinset D i.castSucc).equivFin).symm idx).1)
  lastAccept idx := D.lastAccept (((keptFinset D (Fin.last m)).equivFin).symm idx).1

/-- `reduceBDD` preserves evaluation on every Boolean assignment `x` (`main.tex:752`). -/
theorem reduceBDD_eval_eq (D : LayeredBDD m) (x : Fin m → Bool) :
    (reduceBDD D).eval x = D.eval x := by
  suffices h : ∀ (i : ℕ) (hi : i ≤ m)
      (idx : Fin ((reduceBDD D).layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
      (reduceBDD D).evalFrom x i hi idx =
        D.evalFrom x i hi (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1 by
    have hroot :
        (((keptFinset D ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩).equivFin).symm
          (reduceBDD D).rootNode).1 = D.rootNode := by
      apply Fin.ext
      have h1 :=
        (((keptFinset D ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩).equivFin).symm
          (reduceBDD D).rootNode).1.isLt
      have h2 : D.layerSize ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ = 1 := D.root_unique
      change _ = 0
      omega
    rw [LayeredBDD.eval_eq, LayeredBDD.eval_eq, h 0 (Nat.zero_le m) (reduceBDD D).rootNode, hroot]
  intro i hi
  induction hd : m - i generalizing i with
  | zero =>
    intro idx
    have him : i = m := by omega
    subst i
    rw [LayeredBDD.evalFrom_last, LayeredBDD.evalFrom_last]
    rfl
  | succ d ih =>
    intro idx
    have hlt : i < m := by omega
    rw [LayeredBDD.evalFrom_step (reduceBDD D) x hlt idx,
      LayeredBDD.evalFrom_step D x hlt]
    let fi : Fin m := ⟨i, hlt⟩
    let u : Fin (D.layerSize fi.castSucc) :=
      (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1
    have harc : (reduceBDD D).arc fi idx (x fi) = mapReducedTarget D fi (D.arc fi u (x fi)) := by
      cases x fi <;> rfl
    rw [show (reduceBDD D).arc ⟨i, hlt⟩ idx (x ⟨i, hlt⟩) =
        mapReducedTarget D fi (D.arc fi u (x fi)) from harc]
    cases hd_arc : D.arc fi u (x fi) with
    | zeroSink => simp [mapReducedTarget]
    | oneSink => simp [mapReducedTarget]
    | node v =>
      simp only [mapReducedTarget]
      split_ifs with hv
      · exact (ih (i + 1) hlt (by omega) ((keptFinset D fi.succ).equivFin ⟨v, hv⟩)).trans
          (by
            change D.evalFrom x (i + 1) hlt
              (((keptFinset D fi.succ).equivFin).symm
                ((keptFinset D fi.succ).equivFin ⟨v, hv⟩)).1 = _
            rw [Equiv.symm_apply_apply])
      · have hnot : canReachOne D (i + 1) hlt v = false := by
          have : keepNode D fi.succ v ≠ true := fun h =>
            hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp only [keepNode, fi, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at this
          exact Bool.eq_false_iff.mpr this
        exact (evalFrom_eq_false_of_canReachOne_false D x (i + 1) hlt v hnot).symm

/-- `reduceBDD` never increases any layer size or the total BDD size (`main.tex:752`). -/
theorem reduceBDD_size_le (D : LayeredBDD m) :
    (∀ i : Fin (m + 1), (reduceBDD D).layerSize i ≤ D.layerSize i) ∧
    (reduceBDD D).bddSize ≤ D.bddSize := by
  have hlayer : ∀ i : Fin (m + 1), (reduceBDD D).layerSize i ≤ D.layerSize i := fun i => by
    change (keptFinset D i).card ≤ D.layerSize i
    exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨hlayer, ?_⟩
  rw [LayeredBDD.bddSize_eq, LayeredBDD.bddSize_eq,
    LayeredBDD.totalNonSinkNodes_eq_sum, LayeredBDD.totalNonSinkNodes_eq_sum]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hlayer i) 2

/-- Every non-root surviving node of `reduceBDD D` can reach `.oneSink` (`main.tex:747-751`). -/
theorem reduceBDD_no_dead_nodes (D : LayeredBDD m) :
    ∀ (i : ℕ) (hi : i ≤ m), 0 < i →
      ∀ (idx : Fin ((reduceBDD D).layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
        canReachOne (reduceBDD D) i hi idx = true := by
  suffices h : ∀ (i : ℕ) (hi : i ≤ m)
      (idx : Fin ((reduceBDD D).layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
      canReachOne (reduceBDD D) i hi idx =
        canReachOne D i hi (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1 by
    intro i hi hipos idx
    rw [h i hi idx]
    have hmem := (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).2
    have hk := (Finset.mem_filter.mp hmem).2
    simpa [keepNode, hipos.ne'] using hk
  intro i hi
  induction hd : m - i generalizing i with
  | zero =>
    intro idx
    have him : i = m := by omega
    subst i
    rw [canReachOne_last, canReachOne_last]; rfl
  | succ d ih =>
    intro idx
    have hlt : i < m := by omega
    rw [canReachOne_step (reduceBDD D) hlt idx, canReachOne_step D hlt]
    let fi : Fin m := ⟨i, hlt⟩
    let u : Fin (D.layerSize fi.castSucc) :=
      (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1
    have hside : ∀ (tRed : BDDTarget ((reduceBDD D).layerSize ⟨i + 1, Nat.succ_lt_succ hlt⟩))
        (tOrig : BDDTarget (D.layerSize ⟨i + 1, Nat.succ_lt_succ hlt⟩)),
        tRed = mapReducedTarget D ⟨i, hlt⟩ tOrig →
        (match tRed with
          | .zeroSink => false
          | .oneSink => true
          | .node v => canReachOne (reduceBDD D) (i + 1) hlt v) =
        (match tOrig with
          | .zeroSink => false
          | .oneSink => true
          | .node v => canReachOne D (i + 1) hlt v) := by
      intro tRed tOrig hEq
      cases tOrig with
      | zeroSink => rw [hEq]; rfl
      | oneSink => rw [hEq]; rfl
      | node v =>
        by_cases hv : v ∈ keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩
        · have ht : tRed = .node ((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin ⟨v, hv⟩) :=
            hEq.trans (by
              change (if h : v ∈ keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩ then
                BDDTarget.node ((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin ⟨v, h⟩)
                else BDDTarget.zeroSink) = _
              simp only [hv, ↓reduceDIte]; rfl)
          rw [ht]
          exact (ih (i + 1) hlt (by omega)
            ((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin ⟨v, hv⟩)).trans
            (by
              change canReachOne D (i + 1) hlt
                (((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin).symm
                  ((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin ⟨v, hv⟩)).1 = _
              rw [Equiv.symm_apply_apply])
        · have ht : tRed = .zeroSink :=
            hEq.trans (by
              change (if h : v ∈ keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩ then
                BDDTarget.node ((keptFinset D ⟨i + 1, Nat.succ_lt_succ hlt⟩).equivFin ⟨v, h⟩)
                else BDDTarget.zeroSink) = _
              simp only [hv, ↓reduceDIte]; rfl)
          rw [ht]
          have : keepNode D ⟨i + 1, Nat.succ_lt_succ hlt⟩ v ≠ true := fun h =>
            hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp only [keepNode, Nat.succ_ne_zero, ↓reduceIte] at this
          exact (Bool.eq_false_iff.mpr this).symm
    refine congrArg₂ (· || ·) ?_ ?_
    · have h := hside ((reduceBDD D).zeroArc ⟨i, hlt⟩ idx)
        (D.zeroArc ⟨i, hlt⟩ (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1) rfl
      generalize (reduceBDD D).zeroArc ⟨i, hlt⟩ idx = a at h ⊢
      generalize D.zeroArc ⟨i, hlt⟩
        (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1 = b at h ⊢
      cases a <;> cases b <;> exact h
    · have h := hside ((reduceBDD D).oneArc ⟨i, hlt⟩ idx)
        (D.oneArc ⟨i, hlt⟩ (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1) rfl
      generalize (reduceBDD D).oneArc ⟨i, hlt⟩ idx = a at h ⊢
      generalize D.oneArc ⟨i, hlt⟩
        (((keptFinset D ⟨i, Nat.lt_succ_of_le hi⟩).equivFin).symm idx).1 = b at h ⊢
      cases a <;> cases b <;> exact h

end BDDReduction

/-! ### Section 2: Top-`k` BFS Traversal and Theorems 2–3 (`main.tex:755-820`) -/

section TopKTraversal

/-- The `k` smallest natural numbers in `xs`, sorted in non-decreasing order. -/
@[expose] def topK (k : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).take k

theorem topK_eq_take_mergeSort (k : ℕ) (xs : List ℕ) :
    topK k xs = (xs.mergeSort (fun a b => decide (a ≤ b))).take k :=
  rfl

@[simp] theorem topK_nil (k : ℕ) : topK k [] = [] := by
  simp [topK]

@[simp] theorem topK_singleton (k a : ℕ) : topK k [a] = [a].take k := by
  simp [topK]

/-- `topK k xs` has length at most `k`. -/
theorem topK_length_le (k : ℕ) (xs : List ℕ) : (topK k xs).length ≤ k := by
  unfold topK
  exact List.length_take_le k _

private lemma sort_sorted (xs : List ℕ) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) xs

private lemma sort_perm (xs : List ℕ) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Perm xs :=
  List.mergeSort_perm xs _

/-- `topK k xs` is sorted in non-decreasing order. -/
theorem topK_sorted (k : ℕ) (xs : List ℕ) : (topK k xs).Pairwise (· ≤ ·) := by
  unfold topK
  exact (sort_sorted xs).take

private lemma eq_of_sorted_perm : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => absurd hp.length_eq (by simp)
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | a :: as, b :: bs, h₁, h₂, hp => by
    have ha_le : ∀ x ∈ as, a ≤ x := (List.pairwise_cons.mp h₁).1
    have hb_le : ∀ x ∈ bs, b ≤ x := (List.pairwise_cons.mp h₂).1
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hp.symm.subset (List.mem_cons_self ..)) with rfl | hbmem
      · exact le_rfl
      · exact ha_le b hbmem
    have hba : b ≤ a := by
      rcases List.mem_cons.mp (hp.subset (List.mem_cons_self ..)) with rfl | hamem
      · exact le_rfl
      · exact hb_le a hamem
    have hEq : a = b := le_antisymm hab hba
    subst hEq
    exact congrArg (a :: ·)
      (eq_of_sorted_perm (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
        (hp.cons_inv))

/-- `topK` is invariant under list permutations. -/
theorem topK_perm {k : ℕ} {xs ys : List ℕ} (h : xs.Perm ys) : topK k xs = topK k ys := by
  unfold topK
  congr 1
  exact eq_of_sorted_perm (sort_sorted xs) (sort_sorted ys)
    ((sort_perm xs).trans (h.trans (sort_perm ys).symm))

/-- `topK` is idempotent on already-sorted lists of length at most `k`. -/
theorem topK_of_sorted_length_le {k : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hl : xs.length ≤ k) : topK k xs = xs := by
  unfold topK
  have hEq : xs.mergeSort (fun a b => decide (a ≤ b)) = xs :=
    eq_of_sorted_perm (sort_sorted xs) hs (sort_perm xs)
  rw [hEq, List.take_of_length_le hl]

private lemma merge_take_take : ∀ (k n₁ n₂ : ℕ) (l₁ l₂ : List ℕ),
    k ≤ n₁ → k ≤ n₂ →
    ((l₁.take n₁).merge (l₂.take n₂)).take k = (l₁.merge l₂).take k
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, n₁, n₂, l₁, l₂, hn₁, hn₂ => by
    cases n₁ with
    | zero => omega
    | succ m₁ =>
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        cases l₁ with
        | nil =>
          simp only [List.take_nil, List.nil_merge, List.take_take]
          rw [Nat.min_eq_left (by omega)]
        | cons a as =>
          cases l₂ with
          | nil =>
            simp only [List.take_nil, List.merge_right, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          | cons b bs =>
            simp only [List.take_succ_cons, List.cons_merge_cons]
            by_cases hab : a ≤ b
            · simp only [hab, decide_true, ↓reduceIte, List.take_succ_cons]
              congr 1
              have ih := merge_take_take k m₁ (m₂ + 1) as (b :: bs) (by omega) (by omega)
              simpa [List.take_succ_cons] using ih
            · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
              congr 1
              have ih := merge_take_take k (m₁ + 1) m₂ (a :: as) bs (by omega) (by omega)
              simpa [List.take_succ_cons] using ih

private lemma sort_append_eq_merge {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) :
    (l₁ ++ l₂).mergeSort (fun a b => decide (a ≤ b)) = l₁.merge l₂ := by
  have hms : (l₁.merge l₂).Pairwise (· ≤ ·) := by
    rw [← TimeM.ret_merge]; exact TimeM.sorted_merge h₁ h₂
  have hmp : (l₁.merge l₂).Perm (l₁ ++ l₂) := by
    rw [← TimeM.ret_merge]; exact TimeM.merge_perm l₁ l₂
  exact eq_of_sorted_perm (sort_sorted (l₁ ++ l₂)) hms ((sort_perm (l₁ ++ l₂)).trans hmp.symm)

/-- Merging two `topK` lists yields the exact `topK` of their concatenation. -/
theorem topK_append (k : ℕ) (xs ys : List ℕ) :
    topK k (topK k xs ++ topK k ys) = topK k (xs ++ ys) := by
  let s₁ := xs.mergeSort (fun a b => decide (a ≤ b))
  let s₂ := ys.mergeSort (fun a b => decide (a ≤ b))
  have hs₁ : s₁.Pairwise (· ≤ ·) := sort_sorted xs
  have hs₂ : s₂.Pairwise (· ≤ ·) := sort_sorted ys
  have h1 : topK k (topK k xs ++ topK k ys) = ((s₁.take k).merge (s₂.take k)).take k := by
    unfold topK
    rw [sort_append_eq_merge hs₁.take hs₂.take]
  have h2 : topK k (xs ++ ys) = (s₁.merge s₂).take k := by
    have hp : (xs ++ ys).Perm (s₁ ++ s₂) :=
      (sort_perm xs).symm.append (sort_perm ys).symm
    rw [topK_perm hp]
    unfold topK
    rw [sort_append_eq_merge hs₁ hs₂]
  rw [h1, h2]
  exact merge_take_take k k k s₁ s₂ le_rfl le_rfl

/-- Shifting by a constant commutes with `topK`. -/
theorem topK_map_add (k c : ℕ) (xs : List ℕ) :
    (topK k xs).map (· + c) = topK k (xs.map (· + c)) := by
  let s := xs.mergeSort (fun a b => decide (a ≤ b))
  have hs : (s.map (· + c)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (sort_sorted xs).imp fun h => Nat.add_le_add_right h c
  have hp : (s.map (· + c)).Perm (xs.map (· + c)) := (sort_perm xs).map _
  have hEq : (xs.map (· + c)).mergeSort (fun a b => decide (a ≤ b)) = s.map (· + c) :=
    eq_of_sorted_perm (sort_sorted _) hs ((sort_perm _).trans hp.symm)
  unfold topK
  rw [hEq, List.map_take]

private lemma sorted_take_filter_le : ∀ {l : List ℕ} (k θ : ℕ),
    l.Pairwise (· ≤ ·) →
    (l.take k).filter (fun x => decide (x ≤ θ)) =
      (l.filter (fun x => decide (x ≤ θ))).take k
  | [], _, _, _ => by simp
  | a :: as, 0, _, _ => by simp
  | a :: as, k + 1, θ, h => by
    have ⟨ha, has⟩ := List.pairwise_cons.mp h
    by_cases haθ : a ≤ θ
    · simp only [List.take_succ_cons, List.filter_cons, haθ, decide_true, ↓reduceIte]
      exact congrArg (a :: ·) (sorted_take_filter_le k θ has)
    · have hnil1 : (as.take k).filter (fun x => decide (x ≤ θ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hba : a ≤ b := ha b (List.mem_of_mem_take hb)
        simp only [decide_eq_true_eq]
        omega
      have hnil2 : as.filter (fun x => decide (x ≤ θ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hba : a ≤ b := ha b hb
        simp only [decide_eq_true_eq]
        omega
      simp [List.take_succ_cons, haθ, hnil1, hnil2]

/-- Threshold filtering `≤ θ` commutes with `topK`. -/
theorem topK_filter_le (k θ : ℕ) (xs : List ℕ) :
    (topK k xs).filter (fun x => decide (x ≤ θ)) =
      topK k (xs.filter (fun x => decide (x ≤ θ))) := by
  let s := xs.mergeSort (fun a b => decide (a ≤ b))
  have hs : (s.filter (fun x => decide (x ≤ θ))).Pairwise (· ≤ ·) :=
    (sort_sorted xs).filter _
  have hp : (s.filter (fun x => decide (x ≤ θ))).Perm (xs.filter (fun x => decide (x ≤ θ))) :=
    (sort_perm xs).filter _
  have hEq : (xs.filter (fun x => decide (x ≤ θ))).mergeSort (fun a b => decide (a ≤ b)) =
      s.filter (fun x => decide (x ≤ θ)) :=
    eq_of_sorted_perm (sort_sorted _) hs ((sort_perm _).trans hp.symm)
  unfold topK
  rw [hEq]
  exact sorted_take_filter_le k θ (sort_sorted xs)

/-- Timed shift-and-threshold filter: adds edge weight `c` and keeps entries `≤ θ`, charging
`xs.length + 1` time units. -/
@[expose] def shiftFilterM (c θ : ℕ) (xs : List ℕ) : TimeM ℕ (List ℕ) := do
  TimeM.tick (xs.length + 1)
  return (xs.map (· + c)).filter (fun x => decide (x ≤ θ))

/-- Timed top-`k` merge using `Cslib.Algorithms.Lean.TimeM.mergeSort`, charging `|xs| + |ys| + 1`
plus all merge-sort comparisons (`main.tex:806`). -/
def mergeTopKM (k : ℕ) (xs ys : List ℕ) : TimeM ℕ (List ℕ) := do
  TimeM.tick (xs.length + ys.length + 1)
  let sorted ← TimeM.mergeSort (xs ++ ys)
  return sorted.take k

/-- Return value of `shiftFilterM`. -/
theorem shiftFilterM_ret (c θ : ℕ) (xs : List ℕ) :
    (shiftFilterM c θ xs).ret = (xs.map (· + c)).filter (fun x => decide (x ≤ θ)) := rfl

private lemma shiftFilterM_time (c θ : ℕ) (xs : List ℕ) :
    (shiftFilterM c θ xs).time = xs.length + 1 := by
  simp [shiftFilterM]

/-- Return value of `mergeTopKM` equals `topK k (xs ++ ys)`. -/
theorem mergeTopKM_ret (k : ℕ) (xs ys : List ℕ) :
    (mergeTopKM k xs ys).ret = topK k (xs ++ ys) := by
  simp only [mergeTopKM, topK, TimeM.ret_bind, TimeM.ret_pure, TimeM.ret_mergeSortM]

private lemma clog2_two_mul_le (k : ℕ) : Nat.clog 2 (2 * k) ≤ Nat.clog 2 k + 1 := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2), Nat.pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega : 1 < 2) k)

private lemma mergeTopKM_time_le {k : ℕ} (hk : 1 ≤ k) {xs ys : List ℕ}
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    (mergeTopKM k xs ys).time ≤ 5 * k * (Nat.clog 2 k + 1) := by
  have hms := TimeM.mergeSort_time (xs ++ ys)
  simp only [List.length_append] at hms
  have htime : (mergeTopKM k xs ys).time =
      xs.length + ys.length + 1 + (TimeM.mergeSort (xs ++ ys)).time := by
    simp [mergeTopKM]
  rw [htime]
  have hn : xs.length + ys.length ≤ 2 * k := by omega
  have hclog : Nat.clog 2 (xs.length + ys.length) ≤ Nat.clog 2 k + 1 :=
    (Nat.clog_monotone 2 hn).trans (clog2_two_mul_le k)
  have hmul : (xs.length + ys.length) * Nat.clog 2 (xs.length + ys.length) ≤
      (2 * k) * (Nat.clog 2 k + 1) :=
    Nat.mul_le_mul hn hclog
  have hlin : xs.length + ys.length + 1 ≤ 3 * k * (Nat.clog 2 k + 1) := by
    have h1 : xs.length + ys.length + 1 ≤ 3 * k := by omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  calc xs.length + ys.length + 1 + (TimeM.mergeSort (xs ++ ys)).time
      ≤ xs.length + ys.length + 1 + (2 * k) * (Nat.clog 2 k + 1) :=
        Nat.add_le_add_left (hms.trans hmul) _
    _ ≤ 3 * k * (Nat.clog 2 k + 1) + 2 * k * (Nat.clog 2 k + 1) := Nat.add_le_add_right hlin _
    _ = 5 * k * (Nat.clog 2 k + 1) := by ring

/-- Active BFS memory state at layer `i`: at most `k` stored costs per node at layer `i`, plus
at most `k` costs already routed to `.oneSink`. -/
structure BFSState {m : ℕ} (D : LayeredBDD m) (i : Fin (m + 1)) where
  /-- Sorted top-`k` costs reaching each node at layer `i`. -/
  nodeCosts : Fin (D.layerSize i) → List ℕ
  /-- Sorted top-`k` costs of paths that already reached `.oneSink`. -/
  sinkCosts : List ℕ

/-- Timed transition along a single outgoing BDD arc. -/
@[expose] def stepArcM {n : ℕ} (k c θ : ℕ) (src : List ℕ) (t : BDDTarget n)
    (acc : (Fin n → List ℕ) × List ℕ) : TimeM ℕ ((Fin n → List ℕ) × List ℕ) :=
  match t with
  | .zeroSink => do
    TimeM.tick 1
    return acc
  | .oneSink => do
    let shifted ← shiftFilterM c θ src
    let merged ← mergeTopKM k acc.2 shifted
    return (acc.1, merged)
  | .node v => do
    let shifted ← shiftFilterM c θ src
    let merged ← mergeTopKM k (acc.1 v) shifted
    return (Function.update acc.1 v merged, acc.2)

theorem stepArcM_zeroSink_ret {n : ℕ} (k c θ : ℕ) (src : List ℕ)
    (acc : (Fin n → List ℕ) × List ℕ) :
    (stepArcM k c θ src .zeroSink acc).ret = acc := by
  simp [stepArcM]

theorem stepArcM_oneSink_ret {n : ℕ} (k c θ : ℕ) (src : List ℕ)
    (acc : (Fin n → List ℕ) × List ℕ) :
    (stepArcM k c θ src .oneSink acc).ret =
      (acc.1, topK k (acc.2 ++ (src.map (· + c)).filter (fun x => decide (x ≤ θ)))) := by
  simp [stepArcM, shiftFilterM_ret, mergeTopKM_ret]

theorem stepArcM_node_ret {n : ℕ} (k c θ : ℕ) (src : List ℕ) (v : Fin n)
    (acc : (Fin n → List ℕ) × List ℕ) :
    (stepArcM k c θ src (.node v) acc).ret =
      (Function.update acc.1 v
        (topK k (acc.1 v ++ (src.map (· + c)).filter (fun x => decide (x ≤ θ)))), acc.2) := by
  simp [stepArcM, shiftFilterM_ret, mergeTopKM_ret]

private lemma stepArcM_time_le {n : ℕ} {k : ℕ} (c θ : ℕ) (hk : 1 ≤ k) {src : List ℕ}
    (hsrc : src.length ≤ k) (t : BDDTarget n) {acc : (Fin n → List ℕ) × List ℕ}
    (hacc1 : ∀ v, (acc.1 v).length ≤ k) (hacc2 : acc.2.length ≤ k) :
    (stepArcM k c θ src t acc).time ≤ 7 * k * (Nat.clog 2 k + 1) := by
  have h1 : 1 ≤ 7 * k * (Nat.clog 2 k + 1) := by
    have hpos : 1 ≤ k * (Nat.clog 2 k + 1) := Nat.mul_pos hk (Nat.succ_pos _)
    have hmul : 7 * k * (Nat.clog 2 k + 1) = 7 * (k * (Nat.clog 2 k + 1)) := by ring
    omega
  cases t with
  | zeroSink =>
    simpa [stepArcM] using h1
  | oneSink =>
    have hsh_len : (shiftFilterM c θ src).ret.length ≤ k := by
      rw [shiftFilterM_ret]
      exact (List.length_filter_le _ _).trans (by simpa using hsrc)
    have hms := mergeTopKM_time_le hk hacc2 hsh_len
    simp only [stepArcM, TimeM.time_bind, TimeM.time_pure, add_zero, shiftFilterM_time]
    have h2 : src.length + 1 ≤ 2 * k * (Nat.clog 2 k + 1) := by
      have : src.length + 1 ≤ 2 * k := by omega
      exact this.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    linarith
  | node v =>
    have hsh_len : (shiftFilterM c θ src).ret.length ≤ k := by
      rw [shiftFilterM_ret]
      exact (List.length_filter_le _ _).trans (by simpa using hsrc)
    have hms := mergeTopKM_time_le hk (hacc1 v) hsh_len
    simp only [stepArcM, TimeM.time_bind, TimeM.time_pure, add_zero, shiftFilterM_time]
    have h2 : src.length + 1 ≤ 2 * k * (Nat.clog 2 k + 1) := by
      have : src.length + 1 ≤ 2 * k := by omega
      exact this.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    linarith

private lemma stepArcM_len_le {n : ℕ} (k c θ : ℕ) (src : List ℕ) (t : BDDTarget n)
    {acc : (Fin n → List ℕ) × List ℕ}
    (hacc1 : ∀ v, (acc.1 v).length ≤ k) (hacc2 : acc.2.length ≤ k) :
    (∀ v, ((stepArcM k c θ src t acc).ret.1 v).length ≤ k) ∧
    (stepArcM k c θ src t acc).ret.2.length ≤ k := by
  cases t with
  | zeroSink => exact ⟨hacc1, hacc2⟩
  | oneSink =>
    refine ⟨hacc1, ?_⟩
    simp only [stepArcM, TimeM.ret_bind, TimeM.ret_pure, mergeTopKM_ret]
    exact topK_length_le k _
  | node v =>
    refine ⟨fun w => ?_, hacc2⟩
    simp only [stepArcM, TimeM.ret_bind, TimeM.ret_pure, mergeTopKM_ret]
    by_cases hwv : w = v
    · subst hwv; simp [topK_length_le]
    · simp [Function.update_of_ne hwv, hacc1 w]

/-- Timed expansion of a single node `u` at layer `i` across its `0`-arc and `1`-arc. -/
@[expose] def stepNodeM {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) (u : Fin (D.layerSize fi.castSucc))
    (acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ) :
    TimeM ℕ ((Fin (D.layerSize fi.succ) → List ℕ) × List ℕ) := do
  let acc₁ ← stepArcM k 0 θ (st.nodeCosts u) (D.zeroArc fi u) acc
  stepArcM k (w fi) θ (st.nodeCosts u) (D.oneArc fi u) acc₁

theorem stepNodeM_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) (u : Fin (D.layerSize fi.castSucc))
    (acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ) :
    (stepNodeM D w θ k fi st u acc).ret =
      (stepArcM k (w fi) θ (st.nodeCosts u) (D.oneArc fi u)
        (stepArcM k 0 θ (st.nodeCosts u) (D.zeroArc fi u) acc).ret).ret :=
  rfl

/-- Timed fold over a list of nodes at layer `i`. -/
@[expose] def stepNodesM {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) :
    List (Fin (D.layerSize fi.castSucc)) →
    (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ →
    TimeM ℕ ((Fin (D.layerSize fi.succ) → List ℕ) × List ℕ)
  | [], acc => pure acc
  | u :: us, acc => do
    let acc' ← stepNodeM D w θ k fi st u acc
    stepNodesM D w θ k fi st us acc'

theorem stepNodesM_nil_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) (acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ) :
    (stepNodesM D w θ k fi st [] acc).ret = acc :=
  rfl

theorem stepNodesM_cons_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) (u : Fin (D.layerSize fi.castSucc))
    (us : List (Fin (D.layerSize fi.castSucc)))
    (acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ) :
    (stepNodesM D w θ k fi st (u :: us) acc).ret =
      (stepNodesM D w θ k fi st us (stepNodeM D w θ k fi st u acc).ret).ret :=
  rfl

/-- Timed BFS transition from layer `i` to layer `i + 1`. -/
@[expose] def stepLayerM {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) : TimeM ℕ (BFSState D fi.succ) := do
  let res ← stepNodesM D w θ k fi st (List.finRange (D.layerSize fi.castSucc))
    (fun _ => [], st.sinkCosts)
  return { nodeCosts := res.1, sinkCosts := res.2 }

theorem stepLayerM_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) (fi : Fin m)
    (st : BFSState D fi.castSucc) :
    let res := (stepNodesM D w θ k fi st (List.finRange (D.layerSize fi.castSucc))
      (fun _ => [], st.sinkCosts)).ret
    (stepLayerM D w θ k fi st).ret = { nodeCosts := res.1, sinkCosts := res.2 } :=
  rfl

/-- Timed BFS sweep computing the active layer state at layer `i ≤ m`. -/
@[expose] def runLayersM {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    (i : ℕ) → (hi : i ≤ m) → TimeM ℕ (BFSState D ⟨i, Nat.lt_succ_of_le hi⟩)
  | 0, _ => pure { nodeCosts := fun _ => [0].take k, sinkCosts := [] }
  | i + 1, hi => do
    let prev ← runLayersM D w θ k i (Nat.le_of_succ_le hi)
    stepLayerM D w θ k ⟨i, hi⟩ prev

theorem runLayersM_zero_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ)
    (hi : 0 ≤ m) :
    (runLayersM D w θ k 0 hi).ret = { nodeCosts := fun _ => [0].take k, sinkCosts := [] } :=
  rfl

theorem runLayersM_succ_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ)
    {i : ℕ} (hi : i + 1 ≤ m) :
    (runLayersM D w θ k (i + 1) hi).ret =
      (stepLayerM D w θ k ⟨i, hi⟩ (runLayersM D w θ k i (Nat.le_of_succ_le hi)).ret).ret :=
  rfl

/-- Timed collection over a list of final-layer nodes. -/
@[expose] def collectNodesM {m : ℕ} (D : LayeredBDD m) (k : ℕ) (st : BFSState D (Fin.last m)) :
    List (Fin (D.layerSize (Fin.last m))) → List ℕ → TimeM ℕ (List ℕ)
  | [], acc => pure acc
  | u :: us, acc =>
    if D.lastAccept u then do
      let acc' ← mergeTopKM k acc (st.nodeCosts u)
      collectNodesM D k st us acc'
    else do
      TimeM.tick 1
      collectNodesM D k st us acc

theorem collectNodesM_nil_ret {m : ℕ} (D : LayeredBDD m) (k : ℕ) (st : BFSState D (Fin.last m))
    (acc : List ℕ) :
    (collectNodesM D k st [] acc).ret = acc :=
  rfl

theorem collectNodesM_cons_ret {m : ℕ} (D : LayeredBDD m) (k : ℕ) (st : BFSState D (Fin.last m))
    (u : Fin (D.layerSize (Fin.last m))) (us : List (Fin (D.layerSize (Fin.last m))))
    (acc : List ℕ) :
    (collectNodesM D k st (u :: us) acc).ret =
      if D.lastAccept u then
        (collectNodesM D k st us (topK k (acc ++ st.nodeCosts u))).ret
      else
        (collectNodesM D k st us acc).ret := by
  by_cases ha : D.lastAccept u = true
  · simp [collectNodesM, ha, mergeTopKM_ret]
  · simp [collectNodesM, ha]

/-- Top-`k` BFS BDD traversal algorithm (`main.tex:755-820`) in `TimeM`: traverses layers `0`
through `m` keeping at most `k` smallest prefix costs per active node and discarding each layer
after computing the next, then merges accepting final-layer costs with `.oneSink`. -/
@[expose] def topKTraversal {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    TimeM ℕ (List ℕ) := do
  let st ← runLayersM D w θ k m le_rfl
  collectNodesM D k st (List.finRange (D.layerSize (Fin.last m))) st.sinkCosts

theorem topKTraversal_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    let st := (runLayersM D w θ k m le_rfl).ret
    (topKTraversal D w θ k).ret =
      (collectNodesM D k st (List.finRange (D.layerSize (Fin.last m))) st.sinkCosts).ret :=
  rfl

/-! #### Length Invariants and Theorem 2 (Time Bound, `main.tex:802-808`) -/

private lemma stepNodesM_len_and_time {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ)
    (fi : Fin m) (st : BFSState D fi.castSucc)
    (hst : ∀ u, (st.nodeCosts u).length ≤ k) :
    ∀ (us : List (Fin (D.layerSize fi.castSucc)))
      (acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ),
      (∀ v, (acc.1 v).length ≤ k) → acc.2.length ≤ k →
      ((∀ v, ((stepNodesM D w θ k fi st us acc).ret.1 v).length ≤ k) ∧
       (stepNodesM D w θ k fi st us acc).ret.2.length ≤ k) ∧
      (1 ≤ k → (stepNodesM D w θ k fi st us acc).time ≤
        us.length * (14 * k * (Nat.clog 2 k + 1))) := by
  intro us
  induction us with
  | nil =>
    intro acc h1 h2
    exact ⟨⟨h1, h2⟩, fun _ => by simp [stepNodesM]⟩
  | cons u us ih =>
    intro acc h1 h2
    have h0len := stepArcM_len_le k 0 θ (st.nodeCosts u) (D.zeroArc fi u) h1 h2
    have h1len := stepArcM_len_le k (w fi) θ (st.nodeCosts u) (D.oneArc fi u) h0len.1 h0len.2
    have hrec := ih (stepNodeM D w θ k fi st u acc).ret h1len.1 h1len.2
    refine ⟨hrec.1, fun hk => ?_⟩
    have ht0 := stepArcM_time_le 0 θ hk (hst u) (D.zeroArc fi u) h1 h2
    have ht1 := stepArcM_time_le (w fi) θ hk (hst u) (D.oneArc fi u) h0len.1 h0len.2
    have ht_node : (stepNodeM D w θ k fi st u acc).time ≤ 14 * k * (Nat.clog 2 k + 1) := by
      simp only [stepNodeM, TimeM.time_bind]
      linarith
    have ht_tail := hrec.2 hk
    simp only [stepNodesM, TimeM.time_bind, List.length_cons]
    have : (us.length + 1) * (14 * k * (Nat.clog 2 k + 1)) =
        14 * k * (Nat.clog 2 k + 1) + us.length * (14 * k * (Nat.clog 2 k + 1)) := by ring
    omega

private lemma runLayersM_len_and_time {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    ∀ (i : ℕ) (hi : i ≤ m),
      ((∀ u, ((runLayersM D w θ k i hi).ret.nodeCosts u).length ≤ k) ∧
       (runLayersM D w θ k i hi).ret.sinkCosts.length ≤ k) ∧
      (1 ≤ k → (runLayersM D w θ k i hi).time ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), D.layerSize j.castSucc) *
          (14 * k * (Nat.clog 2 k + 1))) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨⟨fun _ => by simp [runLayersM], by simp [runLayersM]⟩, fun _ => by
      simp [runLayersM]⟩
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hstep := stepNodesM_len_and_time D w θ k ⟨i, hi⟩
      (runLayersM D w θ k i (Nat.le_of_succ_le hi)).ret hprev.1.1
      (List.finRange (D.layerSize (⟨i, hi⟩ : Fin m).castSucc))
      (fun _ => [], (runLayersM D w θ k i (Nat.le_of_succ_le hi)).ret.sinkCosts)
      (fun _ => by simp) hprev.1.2
    refine ⟨hstep.1, fun hk => ?_⟩
    have hflt : Finset.univ.filter (fun j : Fin m => j.val < i + 1) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin m => j.val < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt hlt
    have hnotmem : (⟨i, hi⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.val < i) := by
      simp
    have hsum :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i + 1), D.layerSize j.castSucc =
          D.layerSize (⟨i, hi⟩ : Fin m).castSucc +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), D.layerSize j.castSucc := by
      rw [hflt, Finset.sum_insert hnotmem]
    have htime_prev := hprev.2 hk
    have htime_step := hstep.2 hk
    rw [List.length_finRange] at htime_step
    simp only [runLayersM, stepLayerM, TimeM.time_bind, TimeM.time_pure, add_zero]
    rw [hsum, Nat.add_mul]
    omega

private lemma collectNodesM_len_and_time {m : ℕ} (D : LayeredBDD m) (k : ℕ)
    (st : BFSState D (Fin.last m)) (hst : ∀ u, (st.nodeCosts u).length ≤ k) :
    ∀ (us : List (Fin (D.layerSize (Fin.last m)))) (acc : List ℕ),
      acc.length ≤ k →
      (collectNodesM D k st us acc).ret.length ≤ k ∧
      (1 ≤ k → (collectNodesM D k st us acc).time ≤
        us.length * (14 * k * (Nat.clog 2 k + 1))) := by
  intro us
  induction us with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun _ => by simp [collectNodesM]⟩
  | cons u us ih =>
    intro acc hacc
    by_cases ha : D.lastAccept u = true
    · have hlen' : (mergeTopKM k acc (st.nodeCosts u)).ret.length ≤ k := by
        rw [mergeTopKM_ret]; exact topK_length_le k _
      have hrec := ih (mergeTopKM k acc (st.nodeCosts u)).ret hlen'
      refine ⟨by simpa [collectNodesM, ha] using hrec.1, fun hk => ?_⟩
      have ht1 := mergeTopKM_time_le hk hacc (hst u)
      have ht2 := hrec.2 hk
      simp only [collectNodesM, ha, ↓reduceIte, TimeM.time_bind, List.length_cons]
      have h5 : 5 * k * (Nat.clog 2 k + 1) ≤ 14 * k * (Nat.clog 2 k + 1) := by
        exact Nat.mul_le_mul_right _ (by omega)
      have hmul : (us.length + 1) * (14 * k * (Nat.clog 2 k + 1)) =
          14 * k * (Nat.clog 2 k + 1) + us.length * (14 * k * (Nat.clog 2 k + 1)) := by ring
      omega
    · have hrec := ih acc hacc
      refine ⟨by simpa [collectNodesM, ha] using hrec.1, fun hk => ?_⟩
      have ht2 := hrec.2 hk
      simp only [collectNodesM, ha, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.time_tick, List.length_cons]
      have h1 : 1 ≤ 14 * k * (Nat.clog 2 k + 1) := by
        have hpos : 1 ≤ k * (Nat.clog 2 k + 1) := Nat.mul_pos hk (Nat.succ_pos _)
        have hmul' : 14 * k * (Nat.clog 2 k + 1) = 14 * (k * (Nat.clog 2 k + 1)) := by ring
        omega
      have hmul : (us.length + 1) * (14 * k * (Nat.clog 2 k + 1)) =
          14 * k * (Nat.clog 2 k + 1) + us.length * (14 * k * (Nat.clog 2 k + 1)) := by ring
      omega

/-- **Theorem 2 (`main.tex:802-808`)**: The time complexity of the Top-`k` BFS BDD traversal
algorithm is `O(k |N| log k)`: for `1 ≤ k`,
`(topKTraversal D w θ k).time ≤ 14 * k * D.bddSize * (Nat.clog 2 k + 1)`. -/
theorem topKTraversal_time_bound {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ)
    (hk : 1 ≤ k) :
    (topKTraversal D w θ k).time ≤ 14 * k * D.bddSize * (Nat.clog 2 k + 1) := by
  have hrun := runLayersM_len_and_time D w θ k m le_rfl
  have hcol := collectNodesM_len_and_time D k (runLayersM D w θ k m le_rfl).ret hrun.1.1
    (List.finRange (D.layerSize (Fin.last m))) (runLayersM D w θ k m le_rfl).ret.sinkCosts
    hrun.1.2
  have hflt : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
    ext j; simp
  have htrun := hrun.2 hk
  rw [hflt] at htrun
  have htcol := hcol.2 hk
  rw [List.length_finRange] at htcol
  have hsum : (∑ j : Fin m, D.layerSize j.castSucc) + D.layerSize (Fin.last m) =
      D.totalNonSinkNodes := by
    rw [LayeredBDD.totalNonSinkNodes_eq_sum, Fin.sum_univ_castSucc]
  have hle_size : D.totalNonSinkNodes ≤ D.bddSize := by
    rw [LayeredBDD.bddSize_eq]; omega
  simp only [topKTraversal, TimeM.time_bind]
  calc (runLayersM D w θ k m le_rfl).time +
        (collectNodesM D k (runLayersM D w θ k m le_rfl).ret
          (List.finRange (D.layerSize (Fin.last m)))
          (runLayersM D w θ k m le_rfl).ret.sinkCosts).time
      ≤ (∑ j : Fin m, D.layerSize j.castSucc) * (14 * k * (Nat.clog 2 k + 1)) +
          D.layerSize (Fin.last m) * (14 * k * (Nat.clog 2 k + 1)) := Nat.add_le_add htrun htcol
    _ = D.totalNonSinkNodes * (14 * k * (Nat.clog 2 k + 1)) := by rw [← Nat.add_mul, hsum]
    _ ≤ D.bddSize * (14 * k * (Nat.clog 2 k + 1)) := Nat.mul_le_mul_right _ hle_size
    _ = 14 * k * D.bddSize * (Nat.clog 2 k + 1) := by ring

/-! #### Theorem 3 (Space Bound, `main.tex:811-818`) -/

/-- Number of cost entries stored across all nodes in a single BFS layer state. -/
def layerEntryCount {m : ℕ} {D : LayeredBDD m} {i : Fin (m + 1)} (st : BFSState D i) : ℕ :=
  ∑ u : Fin (D.layerSize i), (st.nodeCosts u).length

/-- Peak number of cost entries stored simultaneously during the BFS sweep (`main.tex:760, 815`),
keeping only layers `i` and `i + 1` (plus `.oneSink`) live at each step `i` and discarding layer
`i` once layer `i + 1` is computed. -/
def topKPeakMemory {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) : ℕ :=
  let stageMem (i : Fin m) : ℕ :=
    let stPrev := (runLayersM D w θ k i.val (Nat.le_of_lt i.is_lt)).ret
    let stNext := (runLayersM D w θ k (i.val + 1) i.is_lt).ret
    layerEntryCount stPrev + layerEntryCount stNext +
      max stPrev.sinkCosts.length stNext.sinkCosts.length
  let finalMem : ℕ :=
    let stLast := (runLayersM D w θ k m le_rfl).ret
    layerEntryCount stLast + max stLast.sinkCosts.length (topKTraversal D w θ k).ret.length
  max ((Finset.univ : Finset (Fin m)).sup stageMem) finalMem

/-- **Theorem 3 (`main.tex:811-818`)**: The space complexity of the Top-`k` BFS BDD traversal
algorithm is `O(k |N_m|)`: `topKPeakMemory D w θ k ≤ 3 * k * D.maxLayerSize`, where
`D.maxLayerSize` is the maximum width across all layers. -/
theorem topKTraversal_space_bound {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    topKPeakMemory D w θ k ≤ 3 * k * D.maxLayerSize := by
  have hlayer_le : ∀ (i : ℕ) (hi : i ≤ m),
      layerEntryCount (runLayersM D w θ k i hi).ret ≤ k * D.maxLayerSize := fun i hi => by
    have hlen := (runLayersM_len_and_time D w θ k i hi).1.1
    calc layerEntryCount (runLayersM D w θ k i hi).ret
        = ∑ u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩),
            ((runLayersM D w θ k i hi).ret.nodeCosts u).length := rfl
      _ ≤ ∑ _u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩), k :=
          Finset.sum_le_sum fun u _ => hlen u
      _ = D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩ * k := by simp
      _ = k * D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩ := Nat.mul_comm _ _
      _ ≤ k * D.maxLayerSize := Nat.mul_le_mul_left k (D.layerSize_le_maxLayerSize _)
  have hk_le : k ≤ k * D.maxLayerSize :=
    Nat.le_mul_of_pos_right k (Nat.lt_of_lt_of_le Nat.zero_lt_one D.one_le_maxLayerSize)
  unfold topKPeakMemory
  apply max_le
  · apply Finset.sup_le
    intro i _
    have h1 := hlayer_le i.val (Nat.le_of_lt i.is_lt)
    have h2 := hlayer_le (i.val + 1) i.is_lt
    have hs1 := (runLayersM_len_and_time D w θ k i.val (Nat.le_of_lt i.is_lt)).1.2
    have hs2 := (runLayersM_len_and_time D w θ k (i.val + 1) i.is_lt).1.2
    have hmax : max (runLayersM D w θ k i.val (Nat.le_of_lt i.is_lt)).ret.sinkCosts.length
        (runLayersM D w θ k (i.val + 1) i.is_lt).ret.sinkCosts.length ≤ k := max_le hs1 hs2
    linarith
  · have hm := hlayer_le m le_rfl
    have hsm := (runLayersM_len_and_time D w θ k m le_rfl).1.2
    have hfin : (topKTraversal D w θ k).ret.length ≤ k := by
      have hrun := runLayersM_len_and_time D w θ k m le_rfl
      exact (collectNodesM_len_and_time D k (runLayersM D w θ k m le_rfl).ret hrun.1.1
        (List.finRange (D.layerSize (Fin.last m)))
        (runLayersM D w θ k m le_rfl).ret.sinkCosts hrun.1.2).1
    have hmax : max (runLayersM D w θ k m le_rfl).ret.sinkCosts.length
        (topKTraversal D w θ k).ret.length ≤ k := max_le hsm hfin
    linarith

end TopKTraversal

end Papers.arxiv_2104_06696

end
