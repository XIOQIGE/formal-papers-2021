module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy McMahan, "A $D$-competitive
   algorithm for the Multilevel Aggregation Problem with Deadlines", arXiv:2108.04422,
   https://arxiv.org/abs/2108.04422. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04422.WaterfallAnalysis

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2108_04422.IncreasingTrees

/-!
# Section 4 Counterexample to Literal Lemma 4.6 and Non-Vacuity Witness

This module provides a concrete 4-node branching weighted rooted tree of depth `D = 3` with
4 requests that simultaneously serves as:

1. **`lemma_construction_counterexample`**: a disproof of the literal subset-sum equality
   `∃ U ⊆ CO, ∑_{q ∈ U} I_v^t(q) = c(v)` of Lemma 4.6 (`lemma: construction`, `main.tex:417-438`)
   under canonical path-sum investments `I_p(q)` (`main.tex:361, 363, 388`), illustrating the
   multi-path investment diamond repaired via stopped investments in
   `waterfall_exists_criticallyOverdue_charge`.
2. **`waterfall_nonvacuity_witness`**: an unconditional non-degenerate witness on a genuinely
   branching (non-path) depth-3 tree for `waterfallSchedule_isFeasible` and Theorem 4.1
   (`waterfall_isCompetitive`).

## Main results

- `lemma_construction_counterexample`: concrete counterexample to literal Lemma 4.6 under
  path-sum investments (`c = (10, 7, 5, 100)`, `I_{(r,0)}(x,0) = 7`, `I_{(r,0)}(y,0) = 5`,
  subset sums `{0, 5, 7, 12} ∌ 10`).
- `waterfall_nonvacuity_witness`: non-degenerate branching depth-3 witness for `Waterfall`.
-/

public section

namespace Papers.arxiv_2108_04422

open SimpleGraph

/-! ### 4-Node Branching Tree Construction (`0-1-2` and `0-3`) -/

private lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

private lemma list_eq_singleton_of_nodup {α : Type*} {L : List α} {a : α}
    (hn : L.Nodup) (hm : ∀ x, x ∈ L ↔ x = a) : L = [a] := by
  match L with
  | [] => exact absurd ((hm a).mpr rfl) (by simp)
  | [x] => simp [(hm x).mp (by simp)]
  | x :: y :: rest =>
    have hx : x = a := (hm x).mp (by simp)
    have hy : y = a := (hm y).mp (by simp)
    subst hx hy
    simp at hn

private lemma list_eq_pair_or_of_nodup {α : Type*} {L : List α} {a b : α}
    (hab : a ≠ b) (hn : L.Nodup) (hm : ∀ x, x ∈ L ↔ x = a ∨ x = b) :
    L = [a, b] ∨ L = [b, a] := by
  match L with
  | [] => exact absurd ((hm a).mpr (Or.inl rfl)) (by simp)
  | [x] =>
    rcases (hm x).mp (by simp) with rfl | rfl
    · have hb := (hm b).mpr (Or.inr rfl); simp [hab.symm] at hb
    · have ha := (hm a).mpr (Or.inl rfl); simp [hab] at ha
  | [x, y] =>
    rcases (hm x).mp (by simp) with rfl | rfl <;>
    rcases (hm y).mp (by simp) with rfl | rfl
    · simp at hn
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hn
  | x :: y :: z :: rest =>
    rcases (hm x).mp (by simp) with rfl | rfl <;>
    rcases (hm y).mp (by simp) with rfl | rfl <;>
    rcases (hm z).mp (by simp) with rfl | rfl <;>
      simp at hn

private lemma list_eq_of_pairwise_lt_of_mem_iff {L M : List (Request (Fin 4) ℕ)}
    (hL : L.Pairwise (fun a b ↦ a.deadline < b.deadline))
    (hM : M.Pairwise (fun a b ↦ a.deadline < b.deadline))
    (hm : ∀ x, x ∈ L ↔ x ∈ M) : L = M := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons b M' => exact absurd ((hm b).mpr (by simp)) (by simp)
  | cons a L' ih =>
    cases M with
    | nil => exact absurd ((hm a).mp (by simp)) (by simp)
    | cons b M' =>
      rw [List.pairwise_cons] at hL hM
      have hab : a = b := by
        have haM : a ∈ b :: M' := (hm a).mp (by simp)
        have hbL : b ∈ a :: L' := (hm b).mpr (by simp)
        rcases List.mem_cons.mp haM with rfl | haM'
        · rfl
        · rcases List.mem_cons.mp hbL with rfl | hbL'
          · rfl
          · exact absurd (hM.1 a haM') (lt_asymm (hL.1 b hbL'))
      subst hab
      congr 1
      refine ih hL.2 hM.2 fun x ↦ ?_
      have hx := hm x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxL'
        have hne : x ≠ a := fun h ↦ by subst h; exact lt_irrefl _ (hL.1 x hxL')
        exact (hx.mp (Or.inr hxL')).resolve_left hne
      · intro hxM'
        have hne : x ≠ a := fun h ↦ by subst h; exact lt_irrefl _ (hM.1 x hxM')
        exact (hx.mpr (Or.inr hxM')).resolve_left hne

private def branchGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      exact absurd h (by decide)⟩

private instance : DecidableRel branchGraph.Adj := fun u v ↦ by
  unfold branchGraph
  infer_instance

private lemma branchGraph_isTree : branchGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, branchGraph.Reachable 0 w := by
      intro w
      rcases fin4_cases w with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 4)) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h0 u).symm.trans (h0 v)
  · have hedge : Nat.card branchGraph.edgeSet = 3 := by
      rw [← SimpleGraph.coe_edgeFinset branchGraph, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    omega

private def branchCost : Fin 4 → ℝ
  | 0 => 10
  | 1 => 7
  | 2 => 5
  | 3 => 100

private lemma branchCost_pos (v : Fin 4) : 0 < branchCost v := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [branchCost]

private def branchTree : WeightedRootedTree (Fin 4) where
  graph := branchGraph
  isTree := branchGraph_isTree
  root := 0
  cost := branchCost
  cost_pos := branchCost_pos

private lemma branchGraph_dist_zero (v : Fin 4) :
    branchGraph.dist 0 v = match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  · apply le_antisymm
    · let hw : branchGraph.Walk 0 2 :=
        SimpleGraph.Walk.cons (by decide : branchGraph.Adj 0 1)
          (SimpleGraph.Walk.cons (by decide : branchGraph.Adj 1 2) SimpleGraph.Walk.nil)
      simpa [hw] using branchGraph.dist_le hw
    · by_contra hlt
      push Not at hlt
      have hne0 : branchGraph.dist 0 2 ≠ 0 := by
        intro h0
        have := (branchGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (branchGraph_isTree.connected 0 2))
        exact absurd this (by decide)
      have hne1 : branchGraph.dist 0 2 ≠ 1 := by
        intro h1
        exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp h1) (by decide)
      omega
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma branchTree_isAncestor_iff (u v : Fin 4) :
    branchTree.IsAncestor u v ↔
      (u = 0) ∨ (u = v) ∨ (u = 1 ∧ v = 2) := by
  have hadj01 : branchGraph.Adj 0 1 := by decide
  have hadj12 : branchGraph.Adj 1 2 := by decide
  have hadj03 : branchGraph.Adj 0 3 := by decide
  have hp0 : (SimpleGraph.Walk.nil : branchGraph.Walk 0 0).IsPath := SimpleGraph.Walk.IsPath.nil
  have hp1 : (SimpleGraph.Walk.cons hadj01 SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.isPath_def]
  have hp2 : (SimpleGraph.Walk.cons hadj01
      (SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.isPath_def]
  have hp3 : (SimpleGraph.Walk.cons hadj03 SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.isPath_def]
  have hmem : branchTree.IsAncestor u v ↔ u ∈ (branchTree.isTree.uniquePath 0 v).support := by
    rw [branchTree.isAncestor_iff_dist_add_dist_eq]
    exact branchTree.isTree.isAncestor_iff_dist_add_dist_eq.symm.trans
      (branchTree.isTree.isAncestor_def 0 u v)
  rw [hmem]
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · rw [← branchTree.isTree.uniquePath_eq_of_isPath hp0]
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> simp [SimpleGraph.Walk.support]
  · rw [← branchTree.isTree.uniquePath_eq_of_isPath hp1]
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> simp [SimpleGraph.Walk.support]
  · rw [← branchTree.isTree.uniquePath_eq_of_isPath hp2]
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> simp [SimpleGraph.Walk.support]
  · rw [← branchTree.isTree.uniquePath_eq_of_isPath hp3]
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> simp [SimpleGraph.Walk.support]

private lemma branchTree_pathTo (v : Fin 4) :
    branchTree.pathTo v = match v with
      | 0 => {0}
      | 1 => {0, 1}
      | 2 => {0, 1, 2}
      | 3 => {0, 3} := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
  · ext u
    rw [branchTree.mem_pathTo_iff, branchTree_isAncestor_iff]
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> decide

private lemma branchTree_depth : branchTree.depth = 3 := by
  apply le_antisymm
  · rw [branchTree.depth_le_iff]
    intro v
    rw [branchTree.level_eq_dist_add_one]
    change branchGraph.dist 0 v + 1 ≤ 3
    rw [branchGraph_dist_zero]
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;> decide
  · have h2 := branchTree.level_le_depth (2 : Fin 4)
    rw [branchTree.level_eq_dist_add_one] at h2
    change branchGraph.dist 0 2 + 1 ≤ branchTree.depth at h2
    rw [branchGraph_dist_zero] at h2
    exact h2

/-! ### Counterexample to Literal Lemma 4.6 (`main.tex:417-438`) -/

/-- **Counterexample to literal Lemma 4.6 (`lemma: construction`, `main.tex:417-438`) under
canonical path-sum investments (`main.tex:361, 363, 388`)**: on the 4-node branching tree
`r(10), x(7), y(5), z(100)` (`edges 0-1, 1-2, 0-3`) of depth `3` with 4 requests
`(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4)` and globally optimal schedule `[({0,1,2,3}, 1)]`
(`c = 122`), node `r = 0` is late in service `0` (`({0, 1, 2}, 1)`), yet NO set `U` of
critically overdue pairs satisfies `∑ q ∈ U, waterfallTotalInv I p₀ q = c(r)` (the critically
overdue pairs with positive investment from `p₀ = (0, 0)` are `(1, 0)` with `I = 7` and `(2, 0)`
with `I = 3 + (7/7) * 2 = 5`, whose subset sums are `{0, 5, 7, 12} ∌ 10`).

See `waterfall_exists_criticallyOverdue_charge` (repaired Lemma 4.6 via stopped investments) and
`Papers/arxiv_2108_04422/README.md` (`## Formalization Notes`). -/
theorem lemma_construction_counterexample :
    ∃ (I : MLAPDInstance (Fin 4) ℕ) (opt : Schedule I.tree ℕ) (p₀ : WaterfallPair I),
      I.tree.depth = 3 ∧
      (∃ u v : Fin 4, u ≠ v ∧ I.tree.IsChild I.tree.root u ∧ I.tree.IsChild I.tree.root v) ∧
      I.IsOptimalSchedule opt ∧
      I.IsLate (waterfallSchedule I) opt p₀.node p₀.time ∧
      ¬ ∃ U : Finset (WaterfallPair I),
          (∀ q ∈ U, I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
            I.tree.IsAncestor p₀.node q.node) ∧
          ∑ q ∈ U, waterfallTotalInv I p₀ q = I.tree.cost p₀.node := by
  let ρ₁ : Request (Fin 4) ℕ := ⟨0, 0, 1, by omega⟩
  let ρ₂ : Request (Fin 4) ℕ := ⟨1, 0, 2, by omega⟩
  let ρ₃ : Request (Fin 4) ℕ := ⟨2, 0, 3, by omega⟩
  let ρ₄ : Request (Fin 4) ℕ := ⟨3, 0, 4, by omega⟩
  let reqList : List (Request (Fin 4) ℕ) := [ρ₁, ρ₂, ρ₃, ρ₄]
  have hdist : (reqList.toFinset : Set (Request (Fin 4) ℕ)).InjOn Request.deadline := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, List.mem_toFinset, reqList, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [ρ₁, ρ₂, ρ₃, ρ₄] at hab)
  let I : MLAPDInstance (Fin 4) ℕ := ⟨branchTree, reqList.toFinset, hdist⟩
  have hsorted : I.sortedReqs = [ρ₁, ρ₂, ρ₃, ρ₄] := by
    have hnodup : reqList.Nodup := by
      simp [reqList, ρ₁, ρ₂, ρ₃, ρ₄, Request.ext_iff]
    have hlen : I.sortedReqs.length = 4 := by
      rw [I.length_sortedReqs]
      change reqList.toFinset.card = 4
      rw [List.toFinset_card_of_nodup hnodup]
      rfl
    have hperm : ∀ x, x ∈ I.sortedReqs ↔ x ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := fun x ↦ by
      rw [I.mem_sortedReqs_iff]
      simp [I, reqList]
    have hpw := I.sortedReqs_pairwise_lt
    match hL : I.sortedReqs with
    | [a, b, c, d] =>
      rw [hL] at hpw hperm
      have ha : a ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := (hperm a).mp (by simp)
      have hb : b ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := (hperm b).mp (by simp)
      have hc : c ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := (hperm c).mp (by simp)
      have hd : d ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := (hperm d).mp (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd
      rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [ρ₁, ρ₂, ρ₃, ρ₄] at hpw)
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hL] at hlen
  -- Optimal schedule `opt = [O₁]` with `O₁ = ({0,1,2,3}, 1)`, cost `122`.
  have hO₁_sub : branchTree.IsSubtree ({0, 1, 2, 3} : Finset (Fin 4)) := by
    rw [branchTree.isSubtree_iff]
    refine ⟨by decide, fun u v _ _ ↦ by fin_cases u <;> decide⟩
  let O₁ : Service I.tree ℕ := ⟨{0, 1, 2, 3}, hO₁_sub, 1⟩
  let opt : Schedule I.tree ℕ := [O₁]
  have hopt_feas : I.IsFeasibleSchedule opt := by
    rw [I.isFeasibleSchedule_iff]
    intro ρ hρ
    simp only [I, reqList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rw [isSatisfiedBySchedule_iff]
    refine ⟨O₁, List.mem_cons_self, ?_⟩
    rw [Request.isSatisfiedBy_iff]
    rcases hρ with rfl | rfl | rfl | rfl <;> simp [O₁, ρ₁, ρ₂, ρ₃, ρ₄]
  have hopt_opt : I.IsOptimalSchedule opt := by
    rw [I.isOptimalSchedule_iff]
    refine ⟨hopt_feas, fun sched hsched ↦ ?_⟩
    have hex : ∀ v : Fin 4, ∃ j : Fin sched.length, v ∈ sched[j].nodes := by
      intro v
      have hρv : (match v with | 0 => ρ₁ | 1 => ρ₂ | 2 => ρ₃ | 3 => ρ₄) ∈ I.reqs := by
        fin_cases v <;> simp [I, reqList]
      rcases isSatisfiedBySchedule_iff.mp (I.isFeasibleSchedule_iff.mp hsched _ hρv) with
        ⟨s, hs, hsat⟩
      rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      have hn := (Request.isSatisfiedBy_iff.mp hsat).1
      fin_cases v <;> simpa [ρ₁, ρ₂, ρ₃, ρ₄] using hn
    let srv : Fin 4 → Fin sched.length := fun v ↦ (hex v).choose
    have hmem : ∀ v : Fin 4, v ∈ sched[srv v].nodes := fun v ↦ (hex v).choose_spec
    have hinj : Function.Injective fun v : Fin 4 ↦ (srv v, v) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hlb := sum_cost_le_scheduleCost_of_inj sched id srv hmem hinj
    simp only [id_eq] at hlb
    have hcost_opt : scheduleCost opt = ∑ v : Fin 4, I.tree.cost v := by
      rw [scheduleCost_cons, scheduleCost_nil, add_zero, I.tree.nodeSetCost_eq_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [O₁]
    linarith
  -- Compute `waterfallRun I` explicitly step by step!
  have hsubDiff : ∀ (v w : Fin 4) (S : Finset (Fin 4)),
      branchTree.subpathDiff v w S =
        (Finset.univ.filter fun u : Fin 4 ↦
          (v = 0 ∨ v = u ∨ (v = 1 ∧ u = 2)) ∧
          (u = 0 ∨ u = w ∨ (u = 1 ∧ w = 2)) ∧ u ∉ S) := by
    intro v w S
    ext u
    simp only [branchTree.mem_subpathDiff_iff, branchTree_isAncestor_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hsubList_nil : ∀ {v w : Fin 4} {S : Finset (Fin 4)},
      branchTree.subpathDiff v w S = ∅ → subpathDiffList branchTree v w S = [] := by
    intro v w S h
    rw [List.eq_nil_iff_forall_not_mem]
    intro u hu
    rw [mem_subpathDiffList_iff, h] at hu
    exact Finset.notMem_empty u hu
  have hsubList_single : ∀ {v w a : Fin 4} {S : Finset (Fin 4)},
      branchTree.subpathDiff v w S = {a} → subpathDiffList branchTree v w S = [a] := by
    intro v w a S h
    refine list_eq_singleton_of_nodup (subpathDiffList_nodup branchTree v w S) fun u ↦ ?_
    rw [mem_subpathDiffList_iff, h, Finset.mem_singleton]
  have hpw_all : ([ρ₁, ρ₂, ρ₃, ρ₄] : List (Request (Fin 4) ℕ)).Pairwise
      (fun a b ↦ a.deadline < b.deadline) := by
    simp [ρ₁, ρ₂, ρ₃, ρ₄]
  -- Initial state
  let st0 : WaterfallState I := ⟨[], waterfallInitPrice I.tree⟩
  -- Step 1 (`ρ₁` at `t = 1`): compute `sr0 = waterfallService I ρ₁ [ρ₁, ρ₂, ρ₃, ρ₄] branchCost`.
  have hact0 : waterfallActiveList I st0.schedule 1 = [ρ₁, ρ₂, ρ₃, ρ₄] := by
    have hnot : ∀ x : Request (Fin 4) ℕ, ¬ IsSatisfiedBySchedule st0.schedule x := by
      intro x h
      rcases isSatisfiedBySchedule_iff.mp h with ⟨s, hs, _⟩
      rw [WaterfallState.schedule_eq] at hs
      simp [st0] at hs
    refine list_eq_of_pairwise_lt_of_mem_iff
      (waterfallActiveList_pairwise I st0.schedule 1) hpw_all fun γ ↦ ?_
    rw [mem_waterfallActiveList_iff]
    simp only [hnot, not_false_eq_true, and_true, I, reqList, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rcases h with rfl | rfl | rfl | rfl <;> simp [ρ₁, ρ₂, ρ₃, ρ₄]
  let sr0 := waterfallService I ρ₁ [ρ₁, ρ₂, ρ₃, ρ₄] (waterfallInitPrice I.tree)
  have hst1 : waterfallStep I st0 ρ₁ = ⟨[sr0], sr0.priceOut⟩ := by
    have hunsat : ¬ IsSatisfiedBySchedule st0.schedule ρ₁ := by
      intro h
      rcases isSatisfiedBySchedule_iff.mp h with ⟨s, hs, _⟩
      rw [WaterfallState.schedule_eq] at hs
      simp [st0] at hs
    have hs := waterfallStep_of_not_satisfied (I := I) hunsat
    simpa [st0, sr0, hact0, ρ₁] using hs
  -- Compute the 3 falls inside `sr0`:
  have hp_init : waterfallInitPrice I.tree = branchCost := by
    funext u; exact waterfallInitPrice_apply I.tree u
  -- Fall at `v = 0` in `sr0`:
  let p_after0 : Fin 4 → ℝ := fun u ↦ if u ∈ ({2} : Finset (Fin 4)) then
    branchCost u * (1 - 3 / 5) else branchCost u
  let da0 : Fin 4 → ℝ := fun u ↦ if u ∈ ({1} : Finset (Fin 4)) then branchCost u else 0
  let ovf0 : Fin 4 → ℝ := fun u ↦ if u ∈ ({2} : Finset (Fin 4)) then (3 / 5) * branchCost u else 0
  have hfall0 : vfall branchTree 0 (subtreeReqFilter branchTree 0 [ρ₁, ρ₂, ρ₃, ρ₄])
      {0} branchCost =
      ⟨[1], {1}, {0, 1}, p_after0, 3, da0, ovf0, some ρ₃, {2}⟩ := by
    have hL0 : subtreeReqFilter branchTree 0 [ρ₁, ρ₂, ρ₃, ρ₄] = [ρ₁, ρ₂, ρ₃, ρ₄] := by
      refine list_eq_of_pairwise_lt_of_mem_iff
        (subtreeReqFilter_pairwise branchTree hpw_all) hpw_all fun γ ↦ ?_
      rw [mem_subtreeReqFilter_iff, branchTree_isAncestor_iff]
      simp
    rw [hL0, vfall_eq]
    have hP00 : branchTree.subpathDiff 0 0 {0} = ∅ := by rw [hsubDiff]; decide
    have hSL00 : subpathDiffList branchTree 0 0 {0} = [] := hsubList_nil hP00
    have hle00 : ∑ u ∈ branchTree.subpathDiff 0 ρ₁.node {0}, branchCost u ≤ branchTree.cost 0 := by
      change ∑ u ∈ branchTree.subpathDiff 0 0 {0}, branchCost u ≤ 10
      rw [hP00]; simp
    rw [vfallLoop_cons_le branchTree 0 ρ₁ [ρ₂, ρ₃, ρ₄] [] {0} branchCost (branchTree.cost 0)
      (fun _ ↦ 0) hle00]
    simp only [ρ₁, hP00, hSL00, List.nil_append, Finset.union_empty, Finset.sum_empty, sub_zero,
      Finset.notMem_empty, ↓reduceIte]
    have hP01 : branchTree.subpathDiff 0 1 {0} = {1} := by rw [hsubDiff]; decide
    have hSL01 : subpathDiffList branchTree 0 1 {0} = [1] := hsubList_single hP01
    have hcost0 : branchTree.cost 0 = 10 := rfl
    rw [hcost0]
    have hle01 : ∑ u ∈ branchTree.subpathDiff 0 ρ₂.node {0}, branchCost u ≤ 10 := by
      change ∑ u ∈ branchTree.subpathDiff 0 1 {0}, branchCost u ≤ 10
      rw [hP01]; simp [branchCost]; norm_num
    rw [vfallLoop_cons_le branchTree 0 ρ₂ [ρ₃, ρ₄] [] {0} branchCost 10 (fun _ ↦ 0) hle01]
    simp only [ρ₂, hP01, hSL01, List.nil_append, Finset.sum_singleton]
    have hp_eq : (fun u : Fin 4 ↦ if u ∈ ({1} : Finset (Fin 4)) then branchTree.cost u
        else branchCost u) = branchCost := by
      funext u; split_ifs <;> rfl
    have hU01 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    have h10_7 : (10 : ℝ) - branchCost 1 = 3 := by simp [branchCost]; norm_num
    rw [hp_eq, hU01, h10_7]
    have hP02 : branchTree.subpathDiff 0 2 {0, 1} = {2} := by rw [hsubDiff]; decide
    have hgt02 : ∑ u ∈ branchTree.subpathDiff 0 ρ₃.node {0, 1}, branchCost u > 3 := by
      change ∑ u ∈ branchTree.subpathDiff 0 2 {0, 1}, branchCost u > 3
      rw [hP02]; simp [branchCost]; norm_num
    rw [vfallLoop_cons_gt branchTree 0 ρ₃ [ρ₄] [1] {0, 1} branchCost 3 da0 hgt02]
    simp only [ρ₃, hP02, Finset.sum_singleton]
    have hc2 : branchCost 2 = 5 := rfl
    rw [hc2]
    rfl
  -- Fall at `v = 1` in `sr0`:
  let da1 : Fin 4 → ℝ := fun u ↦ if u ∈ ({2} : Finset (Fin 4)) then p_after0 u else 0
  have hp_after0_2 : p_after0 2 = 2 := by
    simp [p_after0, branchCost]; norm_num
  have hfall1 : vfall branchTree 1 (subtreeReqFilter branchTree 1 [ρ₁, ρ₂, ρ₃, ρ₄])
      {0, 1} p_after0 =
      ⟨[2], {2}, {0, 1, 2}, branchCost, 5, da1, fun _ ↦ 0, none, ∅⟩ := by
    have hL1 : subtreeReqFilter branchTree 1 [ρ₁, ρ₂, ρ₃, ρ₄] = [ρ₂, ρ₃] := by
      refine list_eq_of_pairwise_lt_of_mem_iff
        (subtreeReqFilter_pairwise branchTree hpw_all) (by simp [ρ₂, ρ₃]) fun γ ↦ ?_
      rw [mem_subtreeReqFilter_iff, branchTree_isAncestor_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hanc⟩
        · exact absurd hanc (by simp [ρ₁])
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hanc (by simp [ρ₄])
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [ρ₂]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [ρ₃]⟩
    rw [hL1, vfall_eq]
    have hP11 : branchTree.subpathDiff 1 1 {0, 1} = ∅ := by rw [hsubDiff]; decide
    have hSL11 : subpathDiffList branchTree 1 1 {0, 1} = [] := hsubList_nil hP11
    have hcost1 : branchTree.cost 1 = 7 := rfl
    rw [hcost1]
    have hle11 : ∑ u ∈ branchTree.subpathDiff 1 ρ₂.node {0, 1}, p_after0 u ≤ 7 := by
      change ∑ u ∈ branchTree.subpathDiff 1 1 {0, 1}, p_after0 u ≤ 7
      rw [hP11]; simp
    rw [vfallLoop_cons_le branchTree 1 ρ₂ [ρ₃] [] {0, 1} p_after0 7 (fun _ ↦ 0) hle11]
    simp only [ρ₂, hP11, hSL11, List.nil_append, Finset.union_empty, Finset.sum_empty, sub_zero,
      Finset.notMem_empty, ↓reduceIte]
    have hP12 : branchTree.subpathDiff 1 2 {0, 1} = {2} := by rw [hsubDiff]; decide
    have hSL12 : subpathDiffList branchTree 1 2 {0, 1} = [2] := hsubList_single hP12
    have hle12 : ∑ u ∈ branchTree.subpathDiff 1 ρ₃.node {0, 1}, p_after0 u ≤ 7 := by
      change ∑ u ∈ branchTree.subpathDiff 1 2 {0, 1}, p_after0 u ≤ 7
      rw [hP12]; simp [hp_after0_2]; norm_num
    rw [vfallLoop_cons_le branchTree 1 ρ₃ [] [] {0, 1} p_after0 7 (fun _ ↦ 0) hle12]
    simp only [ρ₃, hP12, hSL12, List.nil_append, Finset.sum_singleton, hp_after0_2]
    rw [vfallLoop_nil]
    have hU012 : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2} := by decide
    have hp_reset : (fun u : Fin 4 ↦ if u ∈ ({2} : Finset (Fin 4)) then branchTree.cost u
        else p_after0 u) = branchCost := by
      funext u
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;> simp [branchTree, p_after0, branchCost]
    have h7_2 : (7 : ℝ) - 2 = 5 := by norm_num
    rw [hU012, hp_reset, h7_2]
    rfl
  -- Fall at `v = 2` in `sr0`:
  have hfall2 : vfall branchTree 2 (subtreeReqFilter branchTree 2 [ρ₁, ρ₂, ρ₃, ρ₄])
      {0, 1, 2} branchCost =
      ⟨[], ∅, {0, 1, 2}, branchCost, 5, fun _ ↦ 0, fun _ ↦ 0, none, ∅⟩ := by
    have hL2 : subtreeReqFilter branchTree 2 [ρ₁, ρ₂, ρ₃, ρ₄] = [ρ₃] := by
      refine list_eq_of_pairwise_lt_of_mem_iff
        (subtreeReqFilter_pairwise branchTree hpw_all) (by simp) fun γ ↦ ?_
      rw [mem_subtreeReqFilter_iff, branchTree_isAncestor_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hanc⟩
        · exact absurd hanc (by simp [ρ₁])
        · exact absurd hanc (by simp [ρ₂])
        · rfl
        · exact absurd hanc (by simp [ρ₄])
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [ρ₃]⟩
    rw [hL2, vfall_eq]
    have hP22 : branchTree.subpathDiff 2 2 {0, 1, 2} = ∅ := by rw [hsubDiff]; decide
    have hSL22 : subpathDiffList branchTree 2 2 {0, 1, 2} = [] := hsubList_nil hP22
    have hcost2 : branchTree.cost 2 = 5 := rfl
    rw [hcost2]
    have hle22 : ∑ u ∈ branchTree.subpathDiff 2 ρ₃.node {0, 1, 2}, branchCost u ≤ 5 := by
      change ∑ u ∈ branchTree.subpathDiff 2 2 {0, 1, 2}, branchCost u ≤ 5
      rw [hP22]; simp
    rw [vfallLoop_cons_le branchTree 2 ρ₃ [] [] {0, 1, 2} branchCost 5 (fun _ ↦ 0) hle22]
    simp only [ρ₃, hP22, hSL22, List.nil_append, Finset.union_empty, Finset.sum_empty, sub_zero,
      Finset.notMem_empty, ↓reduceIte]
    rw [vfallLoop_nil]
    rfl
  -- Unroll `waterfallQueueLoop` for `sr0`:
  let res0 : VFallResult (Fin 4) ℕ := ⟨[1], {1}, {0, 1}, p_after0, 3, da0, ovf0, some ρ₃, {2}⟩
  let res1 : VFallResult (Fin 4) ℕ := ⟨[2], {2}, {0, 1, 2}, branchCost, 5, da1, fun _ ↦ 0, none, ∅⟩
  let res2 : VFallResult (Fin 4) ℕ :=
    ⟨[], ∅, {0, 1, 2}, branchCost, 5, fun _ ↦ 0, fun _ ↦ 0, none, ∅⟩
  let fm0 : Fin 4 → Option (VFallResult (Fin 4) ℕ) :=
    Function.update (Function.update (Function.update (fun _ ↦ none) 0 (some res0)) 1 (some res1))
      2 (some res2)
  have hsr0_eq : sr0.service.nodes = {0, 1, 2} ∧ sr0.service.time = 1 ∧
      sr0.priceOut = branchCost ∧ sr0.fallOf = fm0 := by
    have hq := waterfallService_eq_queueLoop I ρ₁ [ρ₁, ρ₂, ρ₃, ρ₄] (waterfallInitPrice I.tree)
    have hP0 : I.tree.pathTo ρ₁.node = {0} := branchTree_pathTo 0
    have hq0 : pathToList I.tree ρ₁.node = [0] := by
      refine list_eq_singleton_of_nodup (pathToList_nodup I.tree ρ₁.node) fun u ↦ ?_
      rw [mem_pathToList_iff, hP0, Finset.mem_singleton]
    have hp0 : (fun u : Fin 4 ↦ if u ∈ ({0} : Finset (Fin 4)) then I.tree.cost u
        else waterfallInitPrice I.tree u) = branchCost := by
      funext u; rw [hp_init]; split_ifs <;> rfl
    have hcard : Fintype.card (Fin 4) = 4 := by decide
    have hloop : waterfallQueueLoop I.tree [ρ₁, ρ₂, ρ₃, ρ₄] 4 {0} ∅ [0] branchCost (fun _ ↦ none) =
        ({0, 1, 2}, branchCost, fm0) := by
      rw [waterfallQueueLoop_cons]
      change waterfallQueueLoop branchTree [ρ₁, ρ₂, ρ₃, ρ₄] 3 _ _ _ _ _ = _
      rw [hfall0]
      dsimp only
      rw [List.nil_append, waterfallQueueLoop_cons]
      rw [hfall1]
      dsimp only
      rw [List.nil_append, waterfallQueueLoop_cons]
      rw [hfall2]
      dsimp only
      rw [List.nil_append, waterfallQueueLoop_nil]
    rcases hq with ⟨hn, ht, _, hp, hf⟩
    rw [hP0, hq0, hp0, hcard, hloop] at hn hp hf
    exact ⟨hn, ht, hp, hf⟩
  -- Steps 2 and 3 (`ρ₂` and `ρ₃`): already satisfied by `sr0`!
  let st1 : WaterfallState I := ⟨[sr0], sr0.priceOut⟩
  have hst2 : waterfallStep I st1 ρ₂ = st1 := by
    apply waterfallStep_of_satisfied
    rw [isSatisfiedBySchedule_iff]
    refine ⟨sr0.service, by rw [WaterfallState.schedule_eq]; simp [st1], ?_⟩
    rw [Request.isSatisfiedBy_iff, hsr0_eq.1, hsr0_eq.2.1]
    simp [ρ₂]
  have hst3 : waterfallStep I st1 ρ₃ = st1 := by
    apply waterfallStep_of_satisfied
    rw [isSatisfiedBySchedule_iff]
    refine ⟨sr0.service, by rw [WaterfallState.schedule_eq]; simp [st1], ?_⟩
    rw [Request.isSatisfiedBy_iff, hsr0_eq.1, hsr0_eq.2.1]
    simp [ρ₃]
  -- Step 4 (`ρ₄` at `t = 4`): unsatisfied by `st1`, produces `sr1` with `S₁ = {0, 3}`, `t₁ = 4`.
  have hunsat4 : ¬ IsSatisfiedBySchedule st1.schedule ρ₄ := by
    intro h
    rcases isSatisfiedBySchedule_iff.mp h with ⟨s, hs, hsat⟩
    rw [WaterfallState.schedule_eq] at hs
    simp only [st1, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs
    have hmem := (Request.isSatisfiedBy_iff.mp hsat).1
    rw [hsr0_eq.1] at hmem
    exact absurd hmem (by decide)
  have hact1 : waterfallActiveList I st1.schedule 4 = [ρ₄] := by
    have hsat1 : IsSatisfiedBySchedule st1.schedule ρ₁ := by
      rw [isSatisfiedBySchedule_iff]
      refine ⟨sr0.service, by rw [WaterfallState.schedule_eq]; simp [st1], ?_⟩
      rw [Request.isSatisfiedBy_iff, hsr0_eq.1, hsr0_eq.2.1]; simp [ρ₁]
    have hsat2 : IsSatisfiedBySchedule st1.schedule ρ₂ := by
      rw [isSatisfiedBySchedule_iff]
      refine ⟨sr0.service, by rw [WaterfallState.schedule_eq]; simp [st1], ?_⟩
      rw [Request.isSatisfiedBy_iff, hsr0_eq.1, hsr0_eq.2.1]; simp [ρ₂]
    have hsat3 : IsSatisfiedBySchedule st1.schedule ρ₃ := by
      rw [isSatisfiedBySchedule_iff]
      refine ⟨sr0.service, by rw [WaterfallState.schedule_eq]; simp [st1], ?_⟩
      rw [Request.isSatisfiedBy_iff, hsr0_eq.1, hsr0_eq.2.1]; simp [ρ₃]
    refine list_eq_of_pairwise_lt_of_mem_iff
      (waterfallActiveList_pairwise I st1.schedule 4) (by simp) fun γ ↦ ?_
    rw [mem_waterfallActiveList_iff]
    simp only [I, reqList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, _, hunsat⟩
      · exact absurd hsat1 hunsat
      · exact absurd hsat2 hunsat
      · exact absurd hsat3 hunsat
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [ρ₄], hunsat4⟩
  let sr1 := waterfallService I ρ₄ [ρ₄] st1.price
  have hst4 : waterfallStep I st1 ρ₄ = ⟨[sr0, sr1], sr1.priceOut⟩ := by
    have hs := waterfallStep_of_not_satisfied (I := I) hunsat4
    simpa [st1, sr1, hact1, ρ₄] using hs
  have hsr1_eq : sr1.service.nodes = {0, 3} ∧ sr1.service.time = 4 := by
    have hq := waterfallService_eq_queueLoop I ρ₄ [ρ₄] st1.price
    have hP1 : I.tree.pathTo ρ₄.node = {0, 3} := branchTree_pathTo 3
    have hq1 : pathToList I.tree ρ₄.node = [0, 3] ∨ pathToList I.tree ρ₄.node = [3, 0] := by
      refine list_eq_pair_or_of_nodup (by decide) (pathToList_nodup I.tree ρ₄.node) fun u ↦ ?_
      rw [mem_pathToList_iff, hP1]
      simp
    have hp1 : (fun u : Fin 4 ↦ if u ∈ ({0, 3} : Finset (Fin 4)) then I.tree.cost u
        else st1.price u) = branchCost := by
      funext u; change (if u ∈ ({0, 3} : Finset (Fin 4)) then branchCost u else sr0.priceOut u) = _
      rw [hsr0_eq.2.2.1]; split_ifs <;> rfl
    have hcard : Fintype.card (Fin 4) = 4 := by decide
    have hf1_0 : vfall branchTree 0 (subtreeReqFilter branchTree 0 [ρ₄]) {0, 3} branchCost =
        ⟨[], ∅, {0, 3}, branchCost, 10, fun _ ↦ 0, fun _ ↦ 0, none, ∅⟩ := by
      have hL : subtreeReqFilter branchTree 0 [ρ₄] = [ρ₄] := by
        refine list_eq_of_pairwise_lt_of_mem_iff
          (subtreeReqFilter_pairwise branchTree (by simp)) (by simp) fun γ ↦ ?_
        rw [mem_subtreeReqFilter_iff, branchTree_isAncestor_iff]
        simp
      rw [hL, vfall_eq]
      have hP : branchTree.subpathDiff 0 3 {0, 3} = ∅ := by rw [hsubDiff]; decide
      have hSL : subpathDiffList branchTree 0 3 {0, 3} = [] := hsubList_nil hP
      have hc0 : branchTree.cost 0 = 10 := rfl
      have hle : ∑ u ∈ branchTree.subpathDiff 0 ρ₄.node {0, 3}, branchCost u ≤ 10 := by
        change ∑ u ∈ branchTree.subpathDiff 0 3 {0, 3}, branchCost u ≤ 10
        rw [hP]; simp
      rw [hc0, vfallLoop_cons_le branchTree 0 ρ₄ [] [] {0, 3} branchCost 10 (fun _ ↦ 0) hle]
      simp only [ρ₄, hP, hSL, List.nil_append, Finset.union_empty, Finset.sum_empty, sub_zero,
        Finset.notMem_empty, ↓reduceIte]
      rw [vfallLoop_nil]
      rfl
    have hf1_3 : vfall branchTree 3 (subtreeReqFilter branchTree 3 [ρ₄]) {0, 3} branchCost =
        ⟨[], ∅, {0, 3}, branchCost, 100, fun _ ↦ 0, fun _ ↦ 0, none, ∅⟩ := by
      have hL : subtreeReqFilter branchTree 3 [ρ₄] = [ρ₄] := by
        refine list_eq_of_pairwise_lt_of_mem_iff
          (subtreeReqFilter_pairwise branchTree (by simp)) (by simp) fun γ ↦ ?_
        rw [mem_subtreeReqFilter_iff, branchTree_isAncestor_iff]
        simp only [List.mem_singleton]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      rw [hL, vfall_eq]
      have hP : branchTree.subpathDiff 3 3 {0, 3} = ∅ := by rw [hsubDiff]; decide
      have hSL : subpathDiffList branchTree 3 3 {0, 3} = [] := hsubList_nil hP
      have hc3 : branchTree.cost 3 = 100 := rfl
      have hle : ∑ u ∈ branchTree.subpathDiff 3 ρ₄.node {0, 3}, branchCost u ≤ 100 := by
        change ∑ u ∈ branchTree.subpathDiff 3 3 {0, 3}, branchCost u ≤ 100
        rw [hP]; simp
      rw [hc3, vfallLoop_cons_le branchTree 3 ρ₄ [] [] {0, 3} branchCost 100 (fun _ ↦ 0) hle]
      simp only [ρ₄, hP, hSL, List.nil_append, Finset.union_empty, Finset.sum_empty, sub_zero,
        Finset.notMem_empty, ↓reduceIte]
      rw [vfallLoop_nil]
      rfl
    have hloop : (waterfallQueueLoop I.tree [ρ₄] 4 {0, 3} ∅ (pathToList I.tree ρ₄.node)
        branchCost (fun _ ↦ none)).1 = {0, 3} := by
      rcases hq1 with hq03 | hq30
      · rw [hq03, waterfallQueueLoop_cons]
        change (waterfallQueueLoop branchTree [ρ₄] 3 _ _ _ _ _).1 = _
        rw [hf1_0]
        dsimp only
        rw [List.append_nil, waterfallQueueLoop_cons]
        rw [hf1_3]
        dsimp only
        rw [List.nil_append, waterfallQueueLoop_nil]
      · rw [hq30, waterfallQueueLoop_cons]
        change (waterfallQueueLoop branchTree [ρ₄] 3 _ _ _ _ _).1 = _
        rw [hf1_3]
        dsimp only
        rw [List.append_nil, waterfallQueueLoop_cons]
        rw [hf1_0]
        dsimp only
        rw [List.nil_append, waterfallQueueLoop_nil]
    rcases hq with ⟨hn, ht, _, _, _⟩
    rw [hP1, hp1, hcard, hloop] at hn
    exact ⟨hn, ht⟩
  -- Complete run of `Waterfall`:
  have hrun_eq : (waterfallRun I).records = [sr0, sr1] := by
    have hfull : waterfallRun I = ⟨[sr0, sr1], sr1.priceOut⟩ := by
      rw [waterfallRun_eq, hsorted]
      simp only [List.foldl_cons, List.foldl_nil]
      change waterfallStep I
        (waterfallStep I (waterfallStep I (waterfallStep I st0 ρ₁) ρ₂) ρ₃) ρ₄ = _
      rw [hst1]
      change waterfallStep I (waterfallStep I (waterfallStep I st1 ρ₂) ρ₃) ρ₄ = _
      rw [hst2, hst3, hst4]
    rw [hfull]
  have hlen_run : (waterfallRun I).records.length = 2 := by rw [hrun_eq]; rfl
  let idx0 : Fin (waterfallRun I).records.length := ⟨0, by omega⟩
  let idx1 : Fin (waterfallRun I).records.length := ⟨1, by omega⟩
  have hrec0 : (waterfallRun I).records[idx0] = sr0 := by
    simp [idx0, hrun_eq]
  have hrec1 : (waterfallRun I).records[idx1] = sr1 := by
    simp [idx1, hrun_eq]
  have h0_in_0 : (0 : Fin 4) ∈ (waterfallRun I).records[idx0].service.nodes := by
    rw [hrec0, hsr0_eq.1]; decide
  have h1_in_0 : (1 : Fin 4) ∈ (waterfallRun I).records[idx0].service.nodes := by
    rw [hrec0, hsr0_eq.1]; decide
  have h2_in_0 : (2 : Fin 4) ∈ (waterfallRun I).records[idx0].service.nodes := by
    rw [hrec0, hsr0_eq.1]; decide
  have h0_in_1 : (0 : Fin 4) ∈ (waterfallRun I).records[idx1].service.nodes := by
    rw [hrec1, hsr1_eq.1]; decide
  have h3_in_1 : (3 : Fin 4) ∈ (waterfallRun I).records[idx1].service.nodes := by
    rw [hrec1, hsr1_eq.1]; decide
  let p00 : WaterfallPair I := ⟨idx0, 0, h0_in_0⟩
  let p01 : WaterfallPair I := ⟨idx0, 1, h1_in_0⟩
  let p02 : WaterfallPair I := ⟨idx0, 2, h2_in_0⟩
  let p10 : WaterfallPair I := ⟨idx1, 0, h0_in_1⟩
  let p13 : WaterfallPair I := ⟨idx1, 3, h3_in_1⟩
  -- Enumerate all 5 elements of `WaterfallPair I`:
  have hall_pairs : ∀ q : WaterfallPair I, q = p00 ∨ q = p01 ∨ q = p02 ∨ q = p10 ∨ q = p13 := by
    intro q
    have hi : q.idx = idx0 ∨ q.idx = idx1 := by
      have hqlt : q.idx.1 < 2 := hlen_run ▸ q.idx.2
      have hcases : q.idx.1 = 0 ∨ q.idx.1 = 1 := by omega
      rcases hcases with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hi with h0 | h1
    · have hmem : q.node ∈ ({0, 1, 2} : Finset (Fin 4)) := by
        have := q.mem; rw [h0, hrec0, hsr0_eq.1] at this; exact this
      rcases fin4_cases q.node with hn | hn | hn | hn
      · exact Or.inl (WaterfallPair.ext h0 hn)
      · exact Or.inr (Or.inl (WaterfallPair.ext h0 hn))
      · exact Or.inr (Or.inr (Or.inl (WaterfallPair.ext h0 hn)))
      · rw [hn] at hmem; exact absurd hmem (by decide)
    · have hmem : q.node ∈ ({0, 3} : Finset (Fin 4)) := by
        have := q.mem; rw [h1, hrec1, hsr1_eq.1] at this; exact this
      rcases fin4_cases q.node with hn | hn | hn | hn
      · exact Or.inr (Or.inr (Or.inr (Or.inl (WaterfallPair.ext h1 hn))))
      · rw [hn] at hmem; exact absurd hmem (by decide)
      · rw [hn] at hmem; exact absurd hmem (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (WaterfallPair.ext h1 hn))))
  -- Compute exact `waterfallDirectInv` values from `p00` and `p01`:
  have hnext0_2 : waterfallNextInclFrom I idx0 2 = some idx0 := by
    rw [waterfallNextInclFrom_eq_some_iff]
    exact ⟨le_rfl, h2_in_0, fun m h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩
  have hdir_00_01 : waterfallDirectInv I p00 p01 = 7 := by
    rw [waterfallDirectInv_eq]
    simp only [p00, p01, ↓reduceIte, waterfallDirectAdded_eq, hrec0, hsr0_eq.2.2.2]
    have hfm0_0 : fm0 0 = some res0 := by
      simp [fm0, Function.update_of_ne]
    rw [hfm0_0]
    have hovf0_1 : waterfallOverflowAmt I idx0 0 1 = 0 := by
      rw [waterfallOverflowAmt_eq, hrec0, hsr0_eq.2.2.2, hfm0_0]
      simp [res0, ovf0]
    rw [hovf0_1]
    simp [res0, da0, branchCost]
  have hdir_00_02 : waterfallDirectInv I p00 p02 = 3 := by
    rw [waterfallDirectInv_eq]
    simp only [p00, p02, ↓reduceIte, hnext0_2, waterfallDirectAdded_eq, waterfallOverflowAmt_eq,
      hrec0, hsr0_eq.2.2.2]
    have hfm0_0 : fm0 0 = some res0 := by
      simp [fm0, Function.update_of_ne]
    rw [hfm0_0]
    simp [res0, da0, ovf0, branchCost]
  have hdir_00_10 : waterfallDirectInv I p00 p10 = 0 :=
    waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p00, p10])
  have hdir_00_13 : waterfallDirectInv I p00 p13 = 0 := by
    rw [waterfallDirectInv_eq]
    have hne : idx0 ≠ idx1 := fun h ↦ by
      have hv := congrArg Fin.val h; simp [idx0, idx1] at hv
    simp only [p00, p13, hne, ↓reduceIte, zero_add]
    have hovf0_3 : waterfallOverflowAmt I idx0 0 3 = 0 := by
      rw [waterfallOverflowAmt_eq, hrec0, hsr0_eq.2.2.2]
      have hfm0_0 : fm0 0 = some res0 := by simp [fm0, Function.update_of_ne]
      rw [hfm0_0]
      simp [res0, ovf0]
    rw [hovf0_3]
    simp
  have hdir_01_02 : waterfallDirectInv I p01 p02 = 2 := by
    rw [waterfallDirectInv_eq]
    simp only [p01, p02, ↓reduceIte, waterfallDirectAdded_eq, waterfallOverflowAmt_eq,
      hrec0, hsr0_eq.2.2.2]
    have hfm0_1 : fm0 1 = some res1 := by
      simp [fm0, Function.update_of_ne]
    rw [hfm0_1]
    simp [res1, da1, hp_after0_2]
  -- Compute exact `waterfallTotalInv I p00 q` for `q ∈ {p01, p02, p10, p13}`:
  have hne_00_01 : p00 ≠ p01 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p00, p01] at this
  have hne_00_02 : p00 ≠ p02 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p00, p02] at this
  have hne_00_10 : p00 ≠ p10 := fun h ↦ by
    have := congrArg (fun x ↦ x.idx.1) h; simp [p00, p10, idx0, idx1] at this
  have hne_00_13 : p00 ≠ p13 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p00, p13] at this
  have hne_01_02 : p01 ≠ p02 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p01, p02] at this
  have hne_01_13 : p01 ≠ p13 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p01, p13] at this
  have hne_02_13 : p02 ≠ p13 := fun h ↦ by
    have := congrArg WaterfallPair.node h; simp [p02, p13] at this
  have hlev : ∀ v : Fin 4,
      branchTree.level v = match v with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 := by
    intro v
    rw [branchTree.level_eq_dist_add_one]
    change branchGraph.dist 0 v + 1 = _
    rw [branchGraph_dist_zero]
    fin_cases v <;> decide
  have htot_00_10 : waterfallTotalInv I p00 p10 = 0 :=
    waterfallTotalInv_eq_zero_of_level_ge_ne I (by simp [p00, p10]) hne_00_10
  have htot_00_13 : waterfallTotalInv I p00 p13 = 0 := by
    rw [waterfallTotalInv_ne I hne_00_13]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases hall_pairs u with rfl | rfl | rfl | rfl | rfl
    · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p00])]; simp
    · rw [waterfallTotalInv_eq_zero_of_level_ge_ne I (by simp [p01, p13, I, hlev]) hne_01_13]; simp
    · rw [waterfallTotalInv_eq_zero_of_level_ge_ne I (by simp [p02, p13, I, hlev]) hne_02_13]; simp
    · rw [hdir_00_10]; simp
    · rw [hdir_00_13]; simp
  have htot_00_01 : waterfallTotalInv I p00 p01 = 7 := by
    rw [waterfallTotalInv_ne I hne_00_01]
    rw [Finset.sum_eq_single p01]
    · rw [hdir_00_01, waterfallTotalInv_self]
      change (7 / branchCost 1) * branchCost 1 = 7
      simp [branchCost]
    · intro u _ hne
      rcases hall_pairs u with rfl | rfl | rfl | rfl | rfl
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p00])]; simp
      · exact absurd rfl hne
      · rw [waterfallTotalInv_eq_zero_of_level_ge_ne I (by simp [p02, p01, I, hlev]) hne_01_02.symm]
        simp
      · rw [hdir_00_10]; simp
      · rw [hdir_00_13]; simp
    · intro hnot; exact absurd (Finset.mem_univ p01) hnot
  have htot_01_02 : waterfallTotalInv I p01 p02 = 2 := by
    rw [waterfallTotalInv_ne I hne_01_02]
    rw [Finset.sum_eq_single p02]
    · rw [hdir_01_02, waterfallTotalInv_self]
      change (2 / branchCost 2) * branchCost 2 = 2
      simp [branchCost]
    · intro u _ hne
      rcases hall_pairs u with rfl | rfl | rfl | rfl | rfl
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p01, p00, I, hlev])]; simp
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p01])]; simp
      · exact absurd rfl hne
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p01, p10, I, hlev])]; simp
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p01, p13, I, hlev])]; simp
    · intro hnot; exact absurd (Finset.mem_univ p02) hnot
  have htot_00_02 : waterfallTotalInv I p00 p02 = 5 := by
    rw [waterfallTotalInv_ne I hne_00_02]
    have hsum : ∑ u : WaterfallPair I,
        (waterfallDirectInv I p00 u / I.tree.cost u.node) * waterfallTotalInv I u p02 =
        (waterfallDirectInv I p00 p01 / I.tree.cost p01.node) * waterfallTotalInv I p01 p02 +
        (waterfallDirectInv I p00 p02 / I.tree.cost p02.node) * waterfallTotalInv I p02 p02 := by
      have hsub : ∑ u ∈ ({p01, p02} : Finset (WaterfallPair I)),
          (waterfallDirectInv I p00 u / I.tree.cost u.node) * waterfallTotalInv I u p02 =
          ∑ u : WaterfallPair I,
            (waterfallDirectInv I p00 u / I.tree.cost u.node) * waterfallTotalInv I u p02 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rcases hall_pairs u with rfl | rfl | rfl | rfl | rfl
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I (by simp [p00])]; simp
        · exact absurd rfl hu.1
        · exact absurd rfl hu.2
        · rw [hdir_00_10]; simp
        · rw [hdir_00_13]; simp
      rw [← hsub, Finset.sum_pair hne_01_02]
    rw [hsum, hdir_00_01, hdir_00_02, htot_01_02, waterfallTotalInv_self]
    change (7 / branchCost 1) * 2 + (3 / branchCost 2) * branchCost 2 = 5
    simp [branchCost]
    norm_num
  -- Show `p00` is late, AND `p00` is NOT critically overdue (because `p10` is late at `t = 4`)!
  have hp00_late : I.IsLate (waterfallSchedule I) opt p00.node p00.time := by
    rw [WaterfallPair.time_eq]
    exact waterfall_root_isLate I opt idx0
  have hp00_not_co : ¬ I.IsCriticallyOverdue (waterfallSchedule I) opt p00.node p00.time := by
    intro hco
    have hp10_late : I.IsLate (waterfallSchedule I) opt p10.node p10.time := by
      rw [WaterfallPair.time_eq]
      exact waterfall_root_isLate I opt idx1
    have hnos_top : nos opt 0 1 = ⊤ := by
      refine nos_eq_top_of_forall_le fun s hs _ ↦ ?_
      simp only [opt, List.mem_singleton] at hs
      subst hs
      exact le_rfl
    have hlt_time : p00.time < p10.time := by
      rw [WaterfallPair.time_eq, WaterfallPair.time_eq, hrec0, hrec1, hsr0_eq.2.1, hsr1_eq.2]
      decide
    have ht0 : p00.time = 1 := by rw [WaterfallPair.time_eq, hrec0, hsr0_eq.2.1]
    have hlt_nos : (p10.time : WithTop ℕ) < nos opt p00.node p00.time := by
      change (p10.time : WithTop ℕ) < nos opt 0 p00.time
      rw [ht0, hnos_top]
      exact WithTop.coe_lt_top _
    exact (I.isCriticallyOverdue_iff.mp hco).2
      (waterfallRun I).records[idx1].service
      ((mem_waterfallSchedule_iff I).mpr ⟨idx1, rfl⟩)
      h0_in_1 (WaterfallPair.time_eq p10 ▸ hlt_time)
      (WaterfallPair.time_eq p10 ▸ hlt_nos) (WaterfallPair.time_eq p10 ▸ hp10_late)
  -- Assemble the counterexample!
  refine ⟨I, opt, p00, branchTree_depth, ?_, hopt_opt, hp00_late, ?_⟩
  · refine ⟨1, 3, by decide, ?_, ?_⟩
    · rw [branchTree.isChild_iff_adj_and_dist_eq]
      refine ⟨by change branchGraph.Adj 0 1; decide, ?_⟩
      change branchGraph.dist 0 1 = branchGraph.dist 0 0 + 1
      rw [branchGraph_dist_zero, branchGraph_dist_zero]
    · rw [branchTree.isChild_iff_adj_and_dist_eq]
      refine ⟨by change branchGraph.Adj 0 3; decide, ?_⟩
      change branchGraph.dist 0 3 = branchGraph.dist 0 0 + 1
      rw [branchGraph_dist_zero, branchGraph_dist_zero]
  · rintro ⟨U, hU_co, hU_sum⟩
    have hp00_not_U : p00 ∉ U := fun h ↦ hp00_not_co (hU_co p00 h).1
    have hsum_split : ∑ q ∈ U, waterfallTotalInv I p00 q =
        (if p01 ∈ U then (7 : ℝ) else 0) + (if p02 ∈ U then (5 : ℝ) else 0) := by
      have h1 : ∑ q ∈ U, waterfallTotalInv I p00 q =
          ∑ q : WaterfallPair I, if q ∈ U then waterfallTotalInv I p00 q else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      have h2 : ∑ q ∈ ({p01, p02} : Finset (WaterfallPair I)),
          (if q ∈ U then waterfallTotalInv I p00 q else 0) =
          ∑ q : WaterfallPair I, if q ∈ U then waterfallTotalInv I p00 q else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rcases hall_pairs q with rfl | rfl | rfl | rfl | rfl
        · simp [hp00_not_U]
        · exact absurd rfl hq.1
        · exact absurd rfl hq.2
        · simp [htot_00_10]
        · simp [htot_00_13]
      rw [← h2, Finset.sum_pair hne_01_02, htot_00_01, htot_00_02]
    have hc0 : I.tree.cost p00.node = 10 := rfl
    rw [hsum_split, hc0] at hU_sum
    split_ifs at hU_sum <;> norm_num at hU_sum

/-- **Unconditional non-degenerate branching-tree witness for Theorem 4.1
(`waterfall_isCompetitive`)**: exhibits a depth-3 branching (non-path) weighted rooted tree with
4 requests, a globally optimal schedule `opt`, and feasibility + `D`-competitiveness of
`Waterfall`. -/
theorem waterfall_nonvacuity_witness :
    ∃ (I : MLAPDInstance (Fin 4) ℕ) (opt : Schedule I.tree ℕ),
      I.tree.depth = 3 ∧
      (∃ u v : Fin 4, u ≠ v ∧ I.tree.IsChild I.tree.root u ∧ I.tree.IsChild I.tree.root v) ∧
      I.IsOptimalSchedule opt ∧
      I.IsFeasibleSchedule (waterfallSchedule I) ∧
      scheduleCost (waterfallSchedule I) ≤ (I.tree.depth : ℝ) * scheduleCost opt := by
  rcases lemma_construction_counterexample with ⟨I, opt, _, hdepth, hbranch, hopt, _, _⟩
  exact ⟨I, opt, hdepth, hbranch, hopt, waterfallSchedule_isFeasible I,
    waterfall_isCompetitive I opt (I.isOptimalSchedule_iff.mp hopt).1⟩

end Papers.arxiv_2108_04422
