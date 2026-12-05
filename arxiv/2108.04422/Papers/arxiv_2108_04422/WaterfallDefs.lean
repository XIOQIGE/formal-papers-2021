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

public import Papers.arxiv_2108_04422.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waterfall Algorithm Definitions and Execution Ledger

This module formalizes Algorithms 2 (`Initialization`), 3 (`Waterfall`), and 4 (`v-fall`) from
Section 4 (`main.tex:249-305`) of Jeremy McMahan, *"A $D$-competitive algorithm for the Multilevel
Aggregation Problem with Deadlines"* (`arXiv:2108.04422`), together with the execution invariants
and feasibility proof.

## Main definitions

- `VFallResult`, `vfallLoop`, `vfall`: Algorithm 4 (`v-fall`, `F_v(S)`, `main.tex:282-305`).
- `WaterfallServiceRecord`, `waterfallQueueLoop`, `waterfallService`: Algorithm 3 (`Waterfall`,
  `main.tex:265-278`).
- `waterfallInitPrice`, `WaterfallState`, `waterfallRun`, `waterfallSchedule`: Algorithm 2
  (`Initialization`, `main.tex:249-255`) and the full online execution ledger over `I.sortedReqs`.

## Main results

- `vfall_spec`: structural, budget, price-conservation, and deadline-ordering invariants of
  Algorithm 4.
- `waterfallRun_spec`: full execution invariant of `Waterfall` across all transmitted services.
- `waterfallSchedule_isFeasible`: `Waterfall` produces a feasible schedule for every MLAPD instance.
-/

public section

namespace Papers.arxiv_2108_04422

open SimpleGraph

/-! ### Path Support Helpers -/

section PathSupport

variable {V : Type*} (T : WeightedRootedTree V)

/-- Canonical nodup list of vertices along the unique path from `T.root` to `w`. -/
noncomputable def pathToList (w : V) : List V :=
  (T.isTree.uniquePath T.root w).support

theorem pathToList_nodup (w : V) : (pathToList T w).Nodup :=
  (T.isTree.uniquePath_isPath T.root w).support_nodup

theorem mem_pathToList_iff [DecidableEq V] {u w : V} : u ∈ pathToList T w ↔ u ∈ T.pathTo w := by
  rw [pathToList, T.mem_pathTo_iff, T.isAncestor_iff_dist_add_dist_eq]
  exact (T.isTree.isAncestor_def T.root u w).symm.trans T.isTree.isAncestor_iff_dist_add_dist_eq

theorem pathToList_toFinset [DecidableEq V] (w : V) : (pathToList T w).toFinset = T.pathTo w := by
  ext u
  rw [List.mem_toFinset, mem_pathToList_iff]

/-- Canonical nodup list of vertices in `T.subpathDiff v w S`, ordered along the root-to-`w`
path. -/
noncomputable def subpathDiffList [DecidableEq V] (v w : V) (S : Finset V) : List V :=
  (pathToList T w).filter fun u ↦ decide (u ∈ T.subpathDiff v w S)

theorem subpathDiffList_nodup [DecidableEq V] (v w : V) (S : Finset V) :
    (subpathDiffList T v w S).Nodup :=
  (pathToList_nodup T w).filter _

theorem mem_subpathDiffList_iff [DecidableEq V] {u v w : V} {S : Finset V} :
    u ∈ subpathDiffList T v w S ↔ u ∈ T.subpathDiff v w S := by
  simp only [subpathDiffList, List.mem_filter, decide_eq_true_eq, mem_pathToList_iff,
    and_iff_right_iff_imp]
  intro hu
  exact T.mem_pathTo_iff.mpr (T.mem_subpathDiff_iff.mp hu).2.1

theorem subpathDiffList_toFinset [DecidableEq V] (v w : V) (S : Finset V) :
    (subpathDiffList T v w S).toFinset = T.subpathDiff v w S := by
  ext u
  rw [List.mem_toFinset, mem_subpathDiffList_iff]

/-- Subtree filter of a request list to requests issued in `T_v`. -/
noncomputable def subtreeReqFilter {Time : Type*} [LinearOrder Time]
    (v : V) (reqs : List (Request V Time)) : List (Request V Time) := by
  classical
  exact reqs.filter fun γ ↦ decide (T.IsAncestor v γ.node)

theorem mem_subtreeReqFilter_iff {Time : Type*} [LinearOrder Time]
    {v : V} {reqs : List (Request V Time)} {γ : Request V Time} :
    γ ∈ subtreeReqFilter T v reqs ↔ γ ∈ reqs ∧ T.IsAncestor v γ.node := by
  classical
  simp [subtreeReqFilter]

theorem subtreeReqFilter_pairwise {Time : Type*} [LinearOrder Time]
    {v : V} {reqs : List (Request V Time)}
    (hpw : reqs.Pairwise (fun a b ↦ a.deadline < b.deadline)) :
    (subtreeReqFilter T v reqs).Pairwise (fun a b ↦ a.deadline < b.deadline) := by
  classical
  exact hpw.filter _

end PathSupport

/-! ### Algorithm 4: `v`-fall (`main.tex:282-305`) -/

/-- Output and accounting ledger of a single `v`-fall `F_v(S)` (Algorithm 4,
`main.tex:282-305`). -/
structure VFallResult (V Time : Type*) [LinearOrder Time] where
  /-- Newly added nodes in addition order. -/
  addedList : List V
  /-- Newly added node set `A_v`. -/
  addedSet : Finset V
  /-- Updated tentative service subtree `S' = S ∪ A_v`. -/
  nodes : Finset V
  /-- Updated node price vector `p'`. -/
  price : V → ℝ
  /-- Remaining budget `rb(v, t)` at the end of the fall. -/
  remBudget : ℝ
  /-- Direct investment `p(u)` paid to each accepted node `u ∈ A_v` (0 outside `A_v`). -/
  directAdded : V → ℝ
  /-- Direct overflow investment `(rb / p(v → ρ | S)) * p(u)` paid to each overflow node
  `u ∈ P(v → ρ | S)` (0 outside the overflow path or when no overflow occurs). -/
  overflowAmt : V → ℝ
  /-- Earliest active request `ρ` in `T_v` that caused overflow, or `none` if all active requests
  in `T_v` were satisfied. -/
  overflowReq : Option (Request V Time)
  /-- Overflow node set `P(v → ρ | S)` at the moment of overflow (`∅` if no overflow). -/
  overflowNodes : Finset V

section VFall

variable {V Time : Type*} [DecidableEq V] [LinearOrder Time]

/-- Inner loop of Algorithm 4 (`v-fall`, `main.tex:289-304`) processing active subtree requests
in increasing deadline order. -/
noncomputable def vfallLoop (T : WeightedRootedTree V) (v : V) :
    List (Request V Time) → List V → Finset V → (V → ℝ) → ℝ → (V → ℝ) → VFallResult V Time
  | [], addedList, S, p, b, directAdded =>
    { addedList := addedList
      addedSet := addedList.toFinset
      nodes := S
      price := p
      remBudget := b
      directAdded := directAdded
      overflowAmt := fun _ ↦ 0
      overflowReq := none
      overflowNodes := ∅ }
  | ρ :: rest, addedList, S, p, b, directAdded =>
    let P := T.subpathDiff v ρ.node S
    let pSum := ∑ u ∈ P, p u
    if pSum > b then
      let ovf : V → ℝ := fun u ↦ if u ∈ P then (b / pSum) * p u else 0
      let p' : V → ℝ := fun u ↦ if u ∈ P then p u * (1 - b / pSum) else p u
      { addedList := addedList
        addedSet := addedList.toFinset
        nodes := S
        price := p'
        remBudget := b
        directAdded := directAdded
        overflowAmt := ovf
        overflowReq := some ρ
        overflowNodes := P }
    else
      let addL := subpathDiffList T v ρ.node S
      let p' : V → ℝ := fun u ↦ if u ∈ P then T.cost u else p u
      let da' : V → ℝ := fun u ↦ if u ∈ P then p u else directAdded u
      vfallLoop T v rest (addedList ++ addL) (S ∪ P) p' (b - pSum) da'

/-- Algorithm 4 (`v-fall`, `F_v(S)`, `main.tex:282-305`): given tentative service subtree `S`
containing `v`, current prices `p`, and the list `reqs` of active requests in `T_v` sorted by
increasing deadline, greedily adds paths within budget `c(v)` and discounts any overflow path. -/
noncomputable def vfall (T : WeightedRootedTree V) (v : V) (reqs : List (Request V Time))
    (S : Finset V) (p : V → ℝ) : VFallResult V Time :=
  vfallLoop T v reqs [] S p (T.cost v) (fun _ ↦ 0)

/-- Loop invariant bundle for `vfall`, capturing all structural, budget, price-conservation,
and deadline-ordering guarantees of Algorithm 4. -/
structure VFallSpec (T : WeightedRootedTree V) (v : V) (reqs : List (Request V Time))
    (S₀ : Finset V) (p₀ : V → ℝ) (res : VFallResult V Time) : Prop where
  /-- `addedSet` equals `addedList.toFinset`. -/
  addedSet_eq : res.addedSet = res.addedList.toFinset
  /-- `addedList` has no duplicates. -/
  addedList_nodup : res.addedList.Nodup
  /-- Added nodes are disjoint from the initial subtree `S₀`. -/
  disjoint_init : Disjoint S₀ res.addedSet
  /-- Updated subtree is `S₀ ∪ addedSet`. -/
  nodes_eq : res.nodes = S₀ ∪ res.addedSet
  /-- Updated node set is a valid subtree. -/
  isSubtree : T.IsSubtree res.nodes
  /-- Remaining budget is nonnegative. -/
  remBudget_nonneg : 0 ≤ res.remBudget
  /-- All updated prices remain strictly positive. -/
  price_pos : ∀ u, 0 < res.price u
  /-- All updated prices remain at most node cost. -/
  price_le_cost : ∀ u, res.price u ≤ T.cost u
  /-- Every node in the updated subtree has price reset to its cost. -/
  price_eq_cost_of_mem : ∀ u ∈ res.nodes, res.price u = T.cost u
  /-- Every added node is a proper descendant of `v`. -/
  added_proper : ∀ u ∈ res.addedSet, T.IsProperAncestor v u
  /-- Every overflow node is a proper descendant of `v` outside `res.nodes`. -/
  overflow_proper : ∀ u ∈ res.overflowNodes, T.IsProperAncestor v u ∧ u ∉ res.nodes
  /-- Direct added investments are nonnegative. -/
  directAdded_nonneg : ∀ u, 0 ≤ res.directAdded u
  /-- Direct added investments vanish outside `addedSet`. -/
  directAdded_zero_of_not_mem : ∀ u, u ∉ res.addedSet → res.directAdded u = 0
  /-- Overflow investments are nonnegative. -/
  overflowAmt_nonneg : ∀ u, 0 ≤ res.overflowAmt u
  /-- Overflow investments vanish outside `overflowNodes`. -/
  overflowAmt_zero_of_not_mem : ∀ u, u ∉ res.overflowNodes → res.overflowAmt u = 0
  /-- Price accounting for nodes accepted by this fall. -/
  acct_mem : ∀ u ∈ res.addedSet,
    res.price u = T.cost u ∧ res.directAdded u = p₀ u ∧ res.overflowAmt u = 0
  /-- Price accounting for nodes not accepted by this fall. -/
  acct_not_mem : ∀ u, u ∉ res.addedSet →
    res.directAdded u = 0 ∧ res.price u + res.overflowAmt u = p₀ u
  /-- Budget conservation across accepted nodes and remaining budget. -/
  budget_added : ∑ u ∈ res.addedSet, res.directAdded u + res.remBudget = T.cost v
  /-- Case when no overflow occurred: zero overflow and all active requests in `reqs` satisfied. -/
  none_spec : res.overflowReq = none →
    res.overflowNodes = ∅ ∧ (∀ u, res.overflowAmt u = 0) ∧ ∀ ρ ∈ reqs, ρ.node ∈ res.nodes
  /-- Case when overflow occurred on `ρ`: overflow path, exact overflow sum, and prefix
  satisfaction. -/
  some_spec : ∀ ρ, res.overflowReq = some ρ →
    ρ ∈ reqs ∧ res.overflowNodes = T.subpathDiff v ρ.node res.nodes ∧
      ρ.node ∉ res.nodes ∧
      ∑ u ∈ res.overflowNodes, res.overflowAmt u = res.remBudget ∧
      ∀ γ ∈ reqs, γ.deadline < ρ.deadline → γ.node ∈ res.nodes
  /-- Every added node was added on the path to some request in `reqs` with strictly earlier
  deadline than every request in `reqs` left unsatisfied by `res.nodes`. -/
  added_witness : ∀ u ∈ res.addedSet, ∃ β ∈ reqs,
    T.IsAncestor u β.node ∧ ∀ γ ∈ reqs, γ.node ∉ res.nodes → β.deadline < γ.deadline

private theorem vfallLoop_spec (T : WeightedRootedTree V) (v : V)
    (S₀ : Finset V) (p₀ : V → ℝ) (_hS₀ : T.IsSubtree S₀) (hv₀ : v ∈ S₀)
    (hp₀_pos : ∀ u, 0 < p₀ u) (hp₀_le : ∀ u, p₀ u ≤ T.cost u)
    (hp₀_mem : ∀ u ∈ S₀, p₀ u = T.cost u)
    (reqs : List (Request V Time)) :
    ∀ (seen : List (Request V Time)) (addedList : List V) (S : Finset V) (p : V → ℝ)
      (b : ℝ) (da : V → ℝ),
      (∀ ρ ∈ reqs, T.IsAncestor v ρ.node) →
      reqs.Pairwise (fun a b ↦ a.deadline < b.deadline) →
      (∀ β ∈ seen, β.node ∈ S) →
      (∀ β ∈ seen, ∀ γ ∈ reqs, β.deadline < γ.deadline) →
      addedList.Nodup →
      Disjoint S₀ addedList.toFinset →
      S = S₀ ∪ addedList.toFinset →
      T.IsSubtree S →
      0 ≤ b →
      (∀ u ∈ S, p u = T.cost u) →
      (∀ u, u ∉ S → p u = p₀ u) →
      (∀ u ∈ addedList.toFinset, T.IsProperAncestor v u) →
      (∀ u ∈ addedList.toFinset, da u = p₀ u) →
      (∀ u, u ∉ addedList.toFinset → da u = 0) →
      ∑ u ∈ addedList.toFinset, da u + b = T.cost v →
      (∀ u ∈ addedList.toFinset, ∃ β ∈ seen, T.IsAncestor u β.node) →
      VFallSpec T v (seen ++ reqs) S₀ p₀ (vfallLoop T v reqs addedList S p b da) := by
  induction reqs with
  | nil =>
    intro seen addedList S p b da _ _ hseen_S _ hnodup hdisj hS_eq hS_sub hb
      hp_mem hp_notmem hadd_prop hda_mem hda_zero hbud hadd_wit
    simp only [vfallLoop, List.append_nil]
    have hp_pos : ∀ u, 0 < p u := fun u ↦ by
      by_cases hu : u ∈ S
      · rw [hp_mem u hu]; exact T.cost_pos u
      · rw [hp_notmem u hu]; exact hp₀_pos u
    have hp_le : ∀ u, p u ≤ T.cost u := fun u ↦ by
      by_cases hu : u ∈ S
      · rw [hp_mem u hu]
      · rw [hp_notmem u hu]; exact hp₀_le u
    refine
      { addedSet_eq := rfl
        addedList_nodup := hnodup
        disjoint_init := hdisj
        nodes_eq := hS_eq
        isSubtree := hS_sub
        remBudget_nonneg := hb
        price_pos := hp_pos
        price_le_cost := hp_le
        price_eq_cost_of_mem := hp_mem
        added_proper := hadd_prop
        overflow_proper := by simp
        directAdded_nonneg := fun u ↦ by
          dsimp only
          by_cases hu : u ∈ addedList.toFinset
          · rw [hda_mem u hu]; exact (hp₀_pos u).le
          · rw [hda_zero u hu]
        directAdded_zero_of_not_mem := hda_zero
        overflowAmt_nonneg := fun _ ↦ le_rfl
        overflowAmt_zero_of_not_mem := fun _ _ ↦ rfl
        acct_mem := fun u hu ↦
          ⟨hp_mem u (hS_eq ▸ Finset.mem_union_right _ hu), hda_mem u hu, rfl⟩
        acct_not_mem := fun u hu ↦ by
          refine ⟨hda_zero u hu, ?_⟩
          dsimp only
          rw [add_zero]
          by_cases huS : u ∈ S
          · have hu₀ : u ∈ S₀ := by
              rw [hS_eq, Finset.mem_union] at huS
              exact huS.resolve_right hu
            rw [hp_mem u huS, hp₀_mem u hu₀]
          · exact hp_notmem u huS
        budget_added := hbud
        none_spec := fun _ ↦ ⟨rfl, fun _ ↦ rfl, hseen_S⟩
        some_spec := fun _ h ↦ by cases h
        added_witness := fun u hu ↦ by
          rcases hadd_wit u hu with ⟨β, hβ, huβ⟩
          exact ⟨β, hβ, huβ, fun γ hγ hγnot ↦ absurd (hseen_S γ hγ) hγnot⟩ }
  | cons ρ rest ih =>
    intro seen addedList S p b da hanc hpw hseen_S hseen_lt hnodup hdisj hS_eq hS_sub hb
      hp_mem hp_notmem hadd_prop hda_mem hda_zero hbud hadd_wit
    have hρ_anc : T.IsAncestor v ρ.node := hanc ρ List.mem_cons_self
    have hrest_anc : ∀ γ ∈ rest, T.IsAncestor v γ.node :=
      fun γ hγ ↦ hanc γ (List.mem_cons_of_mem ρ hγ)
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hρ_lt_rest, hrest_pw⟩
    have hvS : v ∈ S := hS_eq ▸ Finset.mem_union_left _ hv₀
    have hp_pos : ∀ u, 0 < p u := fun u ↦ by
      by_cases hu : u ∈ S
      · rw [hp_mem u hu]; exact T.cost_pos u
      · rw [hp_notmem u hu]; exact hp₀_pos u
    have hp_le : ∀ u, p u ≤ T.cost u := fun u ↦ by
      by_cases hu : u ∈ S
      · rw [hp_mem u hu]
      · rw [hp_notmem u hu]; exact hp₀_le u
    dsimp only [vfallLoop]
    set P := T.subpathDiff v ρ.node S
    set pSum := ∑ u ∈ P, p u
    have hP_disj_S : Disjoint S P := T.subpathDiff_disjoint v ρ.node S
    split_ifs with hovf
    · have hpSum_pos : 0 < pSum := lt_of_le_of_lt hb hovf
      have hfrac_nonneg : 0 ≤ b / pSum := div_nonneg hb hpSum_pos.le
      have hfrac_lt_one : b / pSum < 1 := (div_lt_one hpSum_pos).mpr hovf
      have hP_ne : P.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : pSum = 0 := by simp [pSum, hempty]
        linarith
      have hρ_not_S : ρ.node ∉ S := by
        intro hρS
        exact hP_ne.ne_empty (T.subpathDiff_eq_empty_of_mem hS_sub hρS)
      refine
        { addedSet_eq := rfl
          addedList_nodup := hnodup
          disjoint_init := hdisj
          nodes_eq := hS_eq
          isSubtree := hS_sub
          remBudget_nonneg := hb
          price_pos := fun u ↦ by
            dsimp only
            split_ifs
            · exact mul_pos (hp_pos u) (sub_pos.mpr hfrac_lt_one)
            · exact hp_pos u
          price_le_cost := fun u ↦ by
            dsimp only
            split_ifs
            · calc p u * (1 - b / pSum) ≤ p u * 1 :=
                    mul_le_mul_of_nonneg_left (by linarith) (hp_pos u).le
                _ = p u := mul_one _
                _ ≤ T.cost u := hp_le u
            · exact hp_le u
          price_eq_cost_of_mem := fun u hu ↦ by
            have huP : u ∉ P := Finset.disjoint_left.mp hP_disj_S hu
            dsimp only
            simp only [huP, ↓reduceIte]
            exact hp_mem u hu
          added_proper := hadd_prop
          overflow_proper := fun u hu ↦
            ⟨T.isProperAncestor_of_mem_subpathDiff hvS hu,
              Finset.disjoint_right.mp hP_disj_S hu⟩
          directAdded_nonneg := fun u ↦ by
            dsimp only
            by_cases hu : u ∈ addedList.toFinset
            · rw [hda_mem u hu]; exact (hp₀_pos u).le
            · rw [hda_zero u hu]
          directAdded_zero_of_not_mem := hda_zero
          overflowAmt_nonneg := fun u ↦ by
            dsimp only
            split_ifs
            · exact mul_nonneg hfrac_nonneg (hp_pos u).le
            · exact le_rfl
          overflowAmt_zero_of_not_mem := fun u hu ↦ by simp [hu]
          acct_mem := fun u hu ↦ by
            have huS : u ∈ S := hS_eq ▸ Finset.mem_union_right _ hu
            have huP : u ∉ P := Finset.disjoint_left.mp hP_disj_S huS
            refine ⟨?_, hda_mem u hu, ?_⟩
            · dsimp only; simp only [huP, ↓reduceIte]; exact hp_mem u huS
            · dsimp only; simp only [huP, ↓reduceIte]
          acct_not_mem := fun u hu ↦ by
            refine ⟨hda_zero u hu, ?_⟩
            dsimp only
            by_cases huP : u ∈ P
            · have huS : u ∉ S := Finset.disjoint_right.mp hP_disj_S huP
              simp only [huP, ↓reduceIte]
              rw [← hp_notmem u huS]
              ring
            · simp only [huP, ↓reduceIte, add_zero]
              by_cases huS : u ∈ S
              · have hu₀ : u ∈ S₀ := by
                  rw [hS_eq, Finset.mem_union] at huS
                  exact huS.resolve_right hu
                rw [hp_mem u huS, hp₀_mem u hu₀]
              · exact hp_notmem u huS
          budget_added := hbud
          none_spec := fun h ↦ by cases h
          some_spec := fun ρ' hρ' ↦ by
            cases hρ'
            refine ⟨List.mem_append_right _ List.mem_cons_self, rfl, hρ_not_S, ?_, ?_⟩
            · dsimp only
              calc ∑ u ∈ P, (if u ∈ P then b / pSum * p u else 0)
                  = ∑ u ∈ P, (b / pSum) * p u :=
                    Finset.sum_congr rfl fun u hu ↦ by simp [hu]
                _ = (b / pSum) * pSum := by rw [← Finset.mul_sum]
                _ = b := div_mul_cancel₀ b hpSum_pos.ne'
            · intro γ hγ hγlt
              rcases List.mem_append.mp hγ with hγs | hγr
              · exact hseen_S γ hγs
              · rcases List.mem_cons.mp hγr with rfl | hγrest
                · exact absurd hγlt (lt_irrefl _)
                · exact absurd (hγlt.trans (hρ_lt_rest γ hγrest)) (lt_irrefl _)
          added_witness := fun u hu ↦ by
            rcases hadd_wit u hu with ⟨β, hβ, huβ⟩
            refine ⟨β, List.mem_append_left _ hβ, huβ, ?_⟩
            intro γ hγ hγnot
            rcases List.mem_append.mp hγ with hγs | hγr
            · exact absurd (hseen_S γ hγs) hγnot
            · exact hseen_lt β hβ γ hγr }
    · push Not at hovf
      set addL := subpathDiffList T v ρ.node S
      set p' : V → ℝ := fun u ↦ if u ∈ P then T.cost u else p u
      set da' : V → ℝ := fun u ↦ if u ∈ P then p u else da u
      have haddL_fin : addL.toFinset = P := subpathDiffList_toFinset T v ρ.node S
      have haddL_nodup : addL.Nodup := subpathDiffList_nodup T v ρ.node S
      have hdisj_add_P : Disjoint addedList.toFinset P :=
        Finset.disjoint_of_subset_left (hS_eq ▸ Finset.subset_union_right) hP_disj_S
      have hdisj_S0_P : Disjoint S₀ P :=
        Finset.disjoint_of_subset_left (hS_eq ▸ Finset.subset_union_left) hP_disj_S
      have hnew_nodup : (addedList ++ addL).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, haddL_nodup, fun a ha b hb heq ↦ ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hdisj_add_P (List.mem_toFinset.mpr ha)
          (haddL_fin ▸ List.mem_toFinset.mpr hb)
      have hnew_toFin : (addedList ++ addL).toFinset = addedList.toFinset ∪ P := by
        rw [List.toFinset_append, haddL_fin]
      have hρ_in_SP : ρ.node ∈ S ∪ P := by
        by_cases hρS : ρ.node ∈ S
        · exact Finset.mem_union_left _ hρS
        · exact Finset.mem_union_right _ (T.mem_subpathDiff_self hρ_anc hρS)
      have hseen'_S : ∀ β ∈ seen ++ [ρ], β.node ∈ S ∪ P := by
        intro β hβ
        rcases List.mem_append.mp hβ with hβs | hβρ
        · exact Finset.mem_union_left _ (hseen_S β hβs)
        · rw [List.mem_singleton.mp hβρ]; exact hρ_in_SP
      have hseen'_lt : ∀ β ∈ seen ++ [ρ], ∀ γ ∈ rest, β.deadline < γ.deadline := by
        intro β hβ γ hγ
        rcases List.mem_append.mp hβ with hβs | hβρ
        · exact hseen_lt β hβs γ (List.mem_cons_of_mem ρ hγ)
        · rw [List.mem_singleton.mp hβρ]; exact hρ_lt_rest γ hγ
      have hnew_disj : Disjoint S₀ (addedList ++ addL).toFinset := by
        rw [hnew_toFin]
        exact Finset.disjoint_union_right.mpr ⟨hdisj, hdisj_S0_P⟩
      have hnew_S_eq : S ∪ P = S₀ ∪ (addedList ++ addL).toFinset := by
        rw [hnew_toFin, hS_eq, Finset.union_assoc]
      have hnew_sub : T.IsSubtree (S ∪ P) := T.isSubtree_union_subpathDiff hS_sub hvS
      have hp'_mem : ∀ u ∈ S ∪ P, p' u = T.cost u := by
        intro u hu
        dsimp only [p']
        rcases Finset.mem_union.mp hu with huS | huP
        · have huP' : u ∉ P := Finset.disjoint_left.mp hP_disj_S huS
          simp only [huP', ↓reduceIte]; exact hp_mem u huS
        · simp only [huP, ↓reduceIte]
      have hp'_notmem : ∀ u, u ∉ S ∪ P → p' u = p₀ u := by
        intro u hu
        rw [Finset.mem_union, not_or] at hu
        dsimp only [p']
        simp only [hu.2, ↓reduceIte]
        exact hp_notmem u hu.1
      have hnew_prop : ∀ u ∈ (addedList ++ addL).toFinset, T.IsProperAncestor v u := by
        rw [hnew_toFin]
        intro u hu
        rcases Finset.mem_union.mp hu with hua | huP
        · exact hadd_prop u hua
        · exact T.isProperAncestor_of_mem_subpathDiff hvS huP
      have hda'_mem : ∀ u ∈ (addedList ++ addL).toFinset, da' u = p₀ u := by
        rw [hnew_toFin]
        intro u hu
        dsimp only [da']
        rcases Finset.mem_union.mp hu with hua | huP
        · have huP' : u ∉ P := Finset.disjoint_left.mp hdisj_add_P hua
          simp only [huP', ↓reduceIte]; exact hda_mem u hua
        · simp only [huP, ↓reduceIte]
          exact hp_notmem u (Finset.disjoint_right.mp hP_disj_S huP)
      have hda'_zero : ∀ u, u ∉ (addedList ++ addL).toFinset → da' u = 0 := by
        intro u hu
        rw [hnew_toFin, Finset.mem_union, not_or] at hu
        dsimp only [da']
        simp only [hu.2, ↓reduceIte]
        exact hda_zero u hu.1
      have hnew_bud : ∑ u ∈ (addedList ++ addL).toFinset, da' u + (b - pSum) = T.cost v := by
        rw [hnew_toFin, Finset.sum_union hdisj_add_P]
        have hsum1 : ∑ u ∈ addedList.toFinset, da' u = ∑ u ∈ addedList.toFinset, da u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huP : u ∉ P := Finset.disjoint_left.mp hdisj_add_P hu
          simp [da', huP]
        have hsum2 : ∑ u ∈ P, da' u = pSum :=
          Finset.sum_congr rfl fun u hu ↦ by simp [da', hu]
        rw [hsum1, hsum2]
        linarith
      have hnew_wit : ∀ u ∈ (addedList ++ addL).toFinset,
          ∃ β ∈ seen ++ [ρ], T.IsAncestor u β.node := by
        rw [hnew_toFin]
        intro u hu
        rcases Finset.mem_union.mp hu with hua | huP
        · rcases hadd_wit u hua with ⟨β, hβ, huβ⟩
          exact ⟨β, List.mem_append_left _ hβ, huβ⟩
        · exact ⟨ρ, List.mem_append_right _ List.mem_cons_self,
            (T.mem_subpathDiff_iff.mp huP).2.1⟩
      have hrec := ih (seen ++ [ρ]) (addedList ++ addL) (S ∪ P) p' (b - pSum) da'
        hrest_anc hrest_pw hseen'_S hseen'_lt hnew_nodup hnew_disj hnew_S_eq hnew_sub
        (sub_nonneg.mpr hovf) hp'_mem hp'_notmem hnew_prop hda'_mem hda'_zero hnew_bud hnew_wit
      simpa only [List.append_assoc, List.singleton_append] using hrec

/-- Full specification of `vfall` (Algorithm 4, `main.tex:282-305`). -/
theorem vfall_spec (T : WeightedRootedTree V) (v : V) (reqs : List (Request V Time))
    (S₀ : Finset V) (p₀ : V → ℝ) (hS₀ : T.IsSubtree S₀) (hv₀ : v ∈ S₀)
    (hp₀_pos : ∀ u, 0 < p₀ u) (hp₀_le : ∀ u, p₀ u ≤ T.cost u)
    (hp₀_mem : ∀ u ∈ S₀, p₀ u = T.cost u)
    (hanc : ∀ ρ ∈ reqs, T.IsAncestor v ρ.node)
    (hpw : reqs.Pairwise (fun a b ↦ a.deadline < b.deadline)) :
    VFallSpec T v reqs S₀ p₀ (vfall T v reqs S₀ p₀) := by
  have h := vfallLoop_spec T v S₀ p₀ hS₀ hv₀ hp₀_pos hp₀_le hp₀_mem reqs
    [] [] S₀ p₀ (T.cost v) (fun _ ↦ 0) hanc hpw
    (by simp) (by simp) List.nodup_nil (by simp) (by simp) hS₀ (T.cost_pos v).le
    hp₀_mem (fun _ _ ↦ rfl) (by simp) (by simp) (fun _ _ ↦ rfl) (by simp) (by simp)
  simpa only [List.nil_append, vfall] using h

end VFall

/-! ### Algorithm 3: Single-Service `Waterfall` Execution (`main.tex:265-278`) -/

/-- Accounting ledger of a single service transmitted by Algorithm 3 (`Waterfall`). -/
structure WaterfallServiceRecord {V Time : Type*} [LinearOrder Time]
    (I : MLAPDInstance V Time) where
  /-- The transmitted service `(S, t)`. -/
  service : Service I.tree Time
  /-- The triggering request `ρ` whose deadline is `service.time`. -/
  trigger : Request V Time
  /-- The `v`-fall record executed for each `v ∈ service.nodes` (`none` outside
  `service.nodes`). -/
  fallOf : V → Option (VFallResult V Time)
  /-- Node price vector immediately after this service finishes. -/
  priceOut : V → ℝ

section WaterfallQueue

variable {V Time : Type*} [DecidableEq V] [LinearOrder Time]

/-- Fuel-bounded BFS/queue loop of Algorithm 3 (`main.tex:272-276`). When initialized with fuel
`Fintype.card V`, the queue always drains completely before fuel hits zero. -/
noncomputable def waterfallQueueLoop (T : WeightedRootedTree V)
    (activeReqs : List (Request V Time)) :
    ℕ → Finset V → Finset V → List V → (V → ℝ) → (V → Option (VFallResult V Time)) →
      Finset V × (V → ℝ) × (V → Option (VFallResult V Time))
  | 0, S, _, _, p, fm => (S, p, fm)
  | _ + 1, S, _, [], p, fm => (S, p, fm)
  | fuel + 1, S, processed, v :: rest, p, fm =>
    let vReqs := subtreeReqFilter T v activeReqs
    let res := vfall T v vReqs S p
    waterfallQueueLoop T activeReqs fuel res.nodes (insert v processed)
      (rest ++ res.addedList) res.price (Function.update fm v (some res))

/-- Sum of `directAdded u` over a finite set of processed nodes `processed`. -/
noncomputable def sumDirectAdded (fm : V → Option (VFallResult V Time))
    (processed : Finset V) (u : V) : ℝ :=
  ∑ w ∈ processed, match fm w with | some r => r.directAdded u | none => 0

/-- Sum of `overflowAmt u` over a finite set of processed nodes `processed`. -/
noncomputable def sumOverflowAmt (fm : V → Option (VFallResult V Time))
    (processed : Finset V) (u : V) : ℝ :=
  ∑ w ∈ processed, match fm w with | some r => r.overflowAmt u | none => 0

/-- Full invariant of `waterfallQueueLoop` at termination. -/
structure QueueLoopSpec (T : WeightedRootedTree V) (activeReqs : List (Request V Time))
    (S₀ : Finset V) (pStart : V → ℝ) (S : Finset V) (pOut : V → ℝ)
    (fm : V → Option (VFallResult V Time)) : Prop where
  /-- Initial subtree `S₀` is contained in final service `S`. -/
  init_subset : S₀ ⊆ S
  /-- Final node set `S` is a valid subtree. -/
  isSubtree : T.IsSubtree S
  /-- Every output price is strictly positive. -/
  price_pos : ∀ u, 0 < pOut u
  /-- Every output price is at most node cost. -/
  price_le_cost : ∀ u, pOut u ≤ T.cost u
  /-- Every node in `S` has output price reset to its cost. -/
  price_eq_cost_of_mem : ∀ u ∈ S, pOut u = T.cost u
  /-- Every node in `S` ran `v-fall` and recorded a `VFallSpec`-valid result with
  `res.nodes ⊆ S`. -/
  fall_mem : ∀ v ∈ S, ∃ res, fm v = some res ∧
    res.nodes ⊆ S ∧
    ∃ (S_before : Finset V) (p_before : V → ℝ),
      S₀ ⊆ S_before ∧ v ∈ S_before ∧ T.IsSubtree S_before ∧
      (∀ u, 0 < p_before u) ∧ (∀ u, p_before u ≤ T.cost u) ∧
      (∀ u ∈ S_before, p_before u = T.cost u) ∧
      VFallSpec T v (subtreeReqFilter T v activeReqs) S_before p_before res
  /-- Nodes outside `S` never ran `v-fall`. -/
  fall_not_mem : ∀ v, v ∉ S → fm v = none
  /-- Price accounting for nodes not included in `S`: price drop equals total overflow into `u`. -/
  acct_not_mem : ∀ u, u ∉ S →
    pOut u + sumOverflowAmt fm S u = pStart u ∧ sumDirectAdded fm S u = 0
  /-- Price accounting for nodes on the trigger path `S₀`: no fall invests into `u`. -/
  acct_init : ∀ u ∈ S₀,
    pOut u = T.cost u ∧ sumDirectAdded fm S u = 0 ∧ sumOverflowAmt fm S u = 0
  /-- Price accounting for nodes added by falls (`S \ S₀`): total fall investments into `u` equal
  `pStart u`. -/
  acct_added : ∀ u ∈ S, u ∉ S₀ →
    pOut u = T.cost u ∧ sumDirectAdded fm S u + sumOverflowAmt fm S u = pStart u
  /-- Every node in `S` was either on the initial trigger path `S₀` or added by some fall in
  `S`. -/
  mem_init_or_added : ∀ x ∈ S, x ∈ S₀ ∨ ∃ u ∈ S, ∃ res, fm u = some res ∧ x ∈ res.addedSet

private theorem waterfallQueueLoop_spec [Fintype V] (T : WeightedRootedTree V)
    (activeReqs : List (Request V Time))
    (hpw : activeReqs.Pairwise (fun a b ↦ a.deadline < b.deadline))
    (S₀ : Finset V) (pStart : V → ℝ) (_hS₀ : T.IsSubtree S₀)
    (_hpStart_pos : ∀ u, 0 < pStart u) (_hpStart_le : ∀ u, pStart u ≤ T.cost u)
    (fuel : ℕ) :
    ∀ (S processed : Finset V) (queue : List V) (p : V → ℝ)
      (fm : V → Option (VFallResult V Time)),
      Fintype.card V ≤ processed.card + fuel →
      S₀ ⊆ S →
      T.IsSubtree S →
      queue.Nodup →
      Disjoint processed queue.toFinset →
      processed ∪ queue.toFinset = S →
      (∀ u, 0 < p u) →
      (∀ u, p u ≤ T.cost u) →
      (∀ u ∈ S, p u = T.cost u) →
      (∀ v ∈ processed, ∃ res, fm v = some res ∧ res.nodes ⊆ S ∧
        ∃ (S_before : Finset V) (p_before : V → ℝ),
          S₀ ⊆ S_before ∧ v ∈ S_before ∧ T.IsSubtree S_before ∧
          (∀ u, 0 < p_before u) ∧ (∀ u, p_before u ≤ T.cost u) ∧
          (∀ u ∈ S_before, p_before u = T.cost u) ∧
          VFallSpec T v (subtreeReqFilter T v activeReqs) S_before p_before res) →
      (∀ v, v ∉ processed → fm v = none) →
      (∀ u, u ∉ S → p u + sumOverflowAmt fm processed u = pStart u ∧
        sumDirectAdded fm processed u = 0) →
      (∀ u ∈ S₀, p u = T.cost u ∧ sumDirectAdded fm processed u = 0 ∧
        sumOverflowAmt fm processed u = 0) →
      (∀ u ∈ S, u ∉ S₀ → p u = T.cost u ∧
        sumDirectAdded fm processed u + sumOverflowAmt fm processed u = pStart u) →
      (∀ x ∈ S, x ∈ S₀ ∨ ∃ u ∈ processed, ∃ r, fm u = some r ∧ x ∈ r.addedSet) →
      let out := waterfallQueueLoop T activeReqs fuel S processed queue p fm
      QueueLoopSpec T activeReqs S₀ pStart out.1 out.2.1 out.2.2 := by
  induction fuel with
  | zero =>
    intro S processed queue p fm hfuel hS₀S hSsub _ hdisj hunion hp_pos hp_le hp_mem
      hfm_mem hfm_none hacct_out hacct_init hacct_add hmem_src
    have hproc_eq_univ : processed = Finset.univ := by
      apply Finset.eq_univ_of_card
      exact le_antisymm (Finset.card_le_univ _) (by simpa using hfuel)
    have hq_empty : queue.toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact Finset.disjoint_left.mp hdisj (hproc_eq_univ ▸ Finset.mem_univ x) hx
    have hproc_eq_S : processed = S := by
      rw [← hunion, hq_empty, Finset.union_empty]
    subst hproc_eq_S
    exact
      { init_subset := hS₀S
        isSubtree := hSsub
        price_pos := hp_pos
        price_le_cost := hp_le
        price_eq_cost_of_mem := hp_mem
        fall_mem := hfm_mem
        fall_not_mem := hfm_none
        acct_not_mem := hacct_out
        acct_init := hacct_init
        acct_added := hacct_add
        mem_init_or_added := hmem_src }
  | succ fuel ih =>
    intro S processed queue p fm hfuel hS₀S hSsub hqnodup hdisj hunion hp_pos hp_le hp_mem
      hfm_mem hfm_none hacct_out hacct_init hacct_add hmem_src
    cases queue with
    | nil =>
      have hproc_eq_S : processed = S := by simpa using hunion
      subst hproc_eq_S
      exact
        { init_subset := hS₀S
          isSubtree := hSsub
          price_pos := hp_pos
          price_le_cost := hp_le
          price_eq_cost_of_mem := hp_mem
          fall_mem := hfm_mem
          fall_not_mem := hfm_none
          acct_not_mem := hacct_out
          acct_init := hacct_init
          acct_added := hacct_add
          mem_init_or_added := hmem_src }
    | cons v rest =>
      rw [List.nodup_cons] at hqnodup
      rcases hqnodup with ⟨hv_not_rest, hrest_nodup⟩
      have hv_in_q : v ∈ (v :: rest).toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have hv_not_proc : v ∉ processed := Finset.disjoint_right.mp hdisj hv_in_q
      have hvS : v ∈ S := hunion ▸ Finset.mem_union_right _ hv_in_q
      set vReqs := subtreeReqFilter T v activeReqs
      have hvReqs_anc : ∀ ρ ∈ vReqs, T.IsAncestor v ρ.node :=
        fun ρ hρ ↦ ((mem_subtreeReqFilter_iff T).mp hρ).2
      have hvReqs_pw : vReqs.Pairwise (fun a b ↦ a.deadline < b.deadline) :=
        subtreeReqFilter_pairwise T hpw
      set res := vfall T v vReqs S p
      have hspec : VFallSpec T v vReqs S p res :=
        vfall_spec T v vReqs S p hSsub hvS hp_pos hp_le hp_mem hvReqs_anc hvReqs_pw
      have hS_sub_res : S ⊆ res.nodes := hspec.nodes_eq ▸ Finset.subset_union_left
      set proc' := insert v processed
      set q' := rest ++ res.addedList
      set fm' := Function.update fm v (some res)
      have hfuel' : Fintype.card V ≤ proc'.card + fuel := by
        rw [Finset.card_insert_of_notMem hv_not_proc]
        omega
      have hrest_disj_proc : Disjoint processed rest.toFinset := by
        refine Finset.disjoint_of_subset_right ?_ hdisj
        intro x hx
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hx))
      have hadd_disj_S : Disjoint S res.addedSet := hspec.disjoint_init
      have hadd_disj_proc : Disjoint processed res.addedSet :=
        Finset.disjoint_of_subset_left (hunion ▸ Finset.subset_union_left) hadd_disj_S
      have hadd_disj_rest : Disjoint rest.toFinset res.addedSet := by
        refine Finset.disjoint_of_subset_left ?_ hadd_disj_S
        intro x hx
        rw [← hunion]
        exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hx)))
      have hv_not_add : v ∉ res.addedSet := Finset.disjoint_left.mp hadd_disj_S hvS
      have hq'_nodup : q'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hrest_nodup, hspec.addedList_nodup, fun a ha b hb heq ↦ ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hadd_disj_rest (List.mem_toFinset.mpr ha)
          (hspec.addedSet_eq ▸ List.mem_toFinset.mpr hb)
      have hq'_fin : q'.toFinset = rest.toFinset ∪ res.addedSet := by
        rw [List.toFinset_append, ← hspec.addedSet_eq]
      have hdisj' : Disjoint proc' q'.toFinset := by
        rw [hq'_fin, Finset.disjoint_insert_left, Finset.mem_union, not_or]
        refine ⟨⟨fun h ↦ hv_not_rest (List.mem_toFinset.mp h), hv_not_add⟩,
          Finset.disjoint_union_right.mpr ⟨hrest_disj_proc, hadd_disj_proc⟩⟩
      have hunion' : proc' ∪ q'.toFinset = res.nodes := by
        rw [hq'_fin, hspec.nodes_eq, ← hunion]
        ext x
        simp only [proc', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      have hfm'_mem : ∀ w ∈ proc', ∃ r, fm' w = some r ∧ r.nodes ⊆ res.nodes ∧
          ∃ (S_before : Finset V) (p_before : V → ℝ),
            S₀ ⊆ S_before ∧ w ∈ S_before ∧ T.IsSubtree S_before ∧
            (∀ u, 0 < p_before u) ∧ (∀ u, p_before u ≤ T.cost u) ∧
            (∀ u ∈ S_before, p_before u = T.cost u) ∧
            VFallSpec T w (subtreeReqFilter T w activeReqs) S_before p_before r := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_old
        · refine ⟨res, Function.update_self w (some res) fm, Finset.Subset.rfl,
            S, p, hS₀S, hvS, hSsub, hp_pos, hp_le, hp_mem, hspec⟩
        · have hne : w ≠ v := fun heq ↦ hv_not_proc (heq ▸ hw_old)
          rcases hfm_mem w hw_old with ⟨r, hfmw, hrsub, hrest⟩
          exact ⟨r, by dsimp only [fm']; rwa [Function.update_of_ne hne],
            hrsub.trans hS_sub_res, hrest⟩
      have hfm'_none : ∀ w, w ∉ proc' → fm' w = none := by
        intro w hw
        rw [Finset.mem_insert, not_or] at hw
        dsimp only [fm']
        rw [Function.update_of_ne hw.1]
        exact hfm_none w hw.2
      have hsumAdd' : ∀ u, sumDirectAdded fm' proc' u =
          sumDirectAdded fm processed u + res.directAdded u := by
        intro u
        unfold sumDirectAdded
        rw [Finset.sum_insert hv_not_proc]
        have hself : fm' v = some res := Function.update_self v (some res) fm
        rw [hself]
        have hcongr : ∑ w ∈ processed,
            (match fm' w with | some r => r.directAdded u | none => 0) =
            ∑ w ∈ processed, (match fm w with | some r => r.directAdded u | none => 0) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hne : w ≠ v := fun heq ↦ hv_not_proc (heq ▸ hw)
          simp [fm', Function.update_of_ne hne]
        rw [hcongr, add_comm]
      have hsumOvf' : ∀ u, sumOverflowAmt fm' proc' u =
          sumOverflowAmt fm processed u + res.overflowAmt u := by
        intro u
        unfold sumOverflowAmt
        rw [Finset.sum_insert hv_not_proc]
        have hself : fm' v = some res := Function.update_self v (some res) fm
        rw [hself]
        have hcongr : ∑ w ∈ processed,
            (match fm' w with | some r => r.overflowAmt u | none => 0) =
            ∑ w ∈ processed, (match fm w with | some r => r.overflowAmt u | none => 0) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hne : w ≠ v := fun heq ↦ hv_not_proc (heq ▸ hw)
          simp [fm', Function.update_of_ne hne]
        rw [hcongr, add_comm]
      have hacct_out' : ∀ u, u ∉ res.nodes →
          res.price u + sumOverflowAmt fm' proc' u = pStart u ∧
          sumDirectAdded fm' proc' u = 0 := by
        intro u hu
        rw [hspec.nodes_eq, Finset.mem_union, not_or] at hu
        have h1 := hacct_out u hu.1
        have h2 := hspec.acct_not_mem u hu.2
        rw [hsumOvf' u, hsumAdd' u]
        constructor <;> linarith
      have hacct_init' : ∀ u ∈ S₀, res.price u = T.cost u ∧
          sumDirectAdded fm' proc' u = 0 ∧ sumOverflowAmt fm' proc' u = 0 := by
        intro u hu
        have huS : u ∈ S := hS₀S hu
        have hu_not_add : u ∉ res.addedSet := Finset.disjoint_left.mp hadd_disj_S huS
        have hu_not_ovf : u ∉ res.overflowNodes := fun h ↦
          (hspec.overflow_proper u h).2 (hS_sub_res huS)
        have h1 := hacct_init u hu
        have h2 := hspec.acct_not_mem u hu_not_add
        have hovf0 : res.overflowAmt u = 0 := hspec.overflowAmt_zero_of_not_mem u hu_not_ovf
        rw [hsumAdd' u, hsumOvf' u]
        refine ⟨hspec.price_eq_cost_of_mem u (hS_sub_res huS), ?_, ?_⟩ <;> linarith
      have hacct_add' : ∀ u ∈ res.nodes, u ∉ S₀ → res.price u = T.cost u ∧
          sumDirectAdded fm' proc' u + sumOverflowAmt fm' proc' u = pStart u := by
        intro u hu hu₀
        rw [hspec.nodes_eq, Finset.mem_union] at hu
        rw [hsumAdd' u, hsumOvf' u]
        rcases hu with huS | huAdd
        · have hu_not_add : u ∉ res.addedSet := Finset.disjoint_left.mp hadd_disj_S huS
          have hu_not_ovf : u ∉ res.overflowNodes := fun h ↦
            (hspec.overflow_proper u h).2 (hS_sub_res huS)
          have h1 := hacct_add u huS hu₀
          have h2 := hspec.acct_not_mem u hu_not_add
          have hovf0 : res.overflowAmt u = 0 := hspec.overflowAmt_zero_of_not_mem u hu_not_ovf
          refine ⟨hspec.price_eq_cost_of_mem u (hS_sub_res huS), ?_⟩
          linarith
        · have hu_not_S : u ∉ S := Finset.disjoint_right.mp hadd_disj_S huAdd
          have h1 := hacct_out u hu_not_S
          have h2 := hspec.acct_mem u huAdd
          refine ⟨h2.1, ?_⟩
          linarith
      have hmem_src' : ∀ x ∈ res.nodes,
          x ∈ S₀ ∨ ∃ u ∈ proc', ∃ r, fm' u = some r ∧ x ∈ r.addedSet := by
        intro x hx
        rw [hspec.nodes_eq, Finset.mem_union] at hx
        rcases hx with hxS | hxAdd
        · rcases hmem_src x hxS with hx0 | ⟨u, hu, r, hfmu, hxr⟩
          · exact Or.inl hx0
          · have hne : u ≠ v := fun heq ↦ hv_not_proc (heq ▸ hu)
            exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, r,
              by dsimp only [fm']; rwa [Function.update_of_ne hne], hxr⟩
        · exact Or.inr ⟨v, Finset.mem_insert_self v processed, res,
            Function.update_self v (some res) fm, hxAdd⟩
      exact ih res.nodes proc' q' res.price fm' hfuel' (hS₀S.trans hS_sub_res) hspec.isSubtree
        hq'_nodup hdisj' hunion' hspec.price_pos hspec.price_le_cost hspec.price_eq_cost_of_mem
        hfm'_mem hfm'_none hacct_out' hacct_init' hacct_add' hmem_src'

private theorem vfallLoop_preserves_isSubtree (T : WeightedRootedTree V) (v : V) :
    ∀ (L : List (Request V Time)) (aL : List V) (S : Finset V) (p : V → ℝ) (b : ℝ) (da : V → ℝ),
      T.IsSubtree S → v ∈ S → (∀ x ∈ aL, x ∈ S) →
      T.IsSubtree (vfallLoop T v L aL S p b da).nodes ∧
      S ⊆ (vfallLoop T v L aL S p b da).nodes ∧
      ∀ x ∈ (vfallLoop T v L aL S p b da).addedList,
        x ∈ (vfallLoop T v L aL S p b da).nodes := by
  intro L
  induction L with
  | nil => intro aL S p b da hS _ haL; exact ⟨hS, Finset.Subset.rfl, haL⟩
  | cons r rs ih =>
    intro aL S p b da hS hvS haL
    dsimp only [vfallLoop]
    split_ifs
    · exact ⟨hS, Finset.Subset.rfl, haL⟩
    · have hS' : T.IsSubtree (S ∪ T.subpathDiff v r.node S) :=
        T.isSubtree_union_subpathDiff (w := r.node) hS hvS
      have haL' : ∀ x ∈ aL ++ subpathDiffList T v r.node S,
          x ∈ S ∪ T.subpathDiff v r.node S := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (haL x hx1)
        · exact Finset.mem_union_right _ ((mem_subpathDiffList_iff T).mp hx2)
      rcases ih _ _ _ _ _ hS' (Finset.mem_union_left _ hvS) haL' with ⟨h1, h2, h3⟩
      exact ⟨h1, Finset.subset_union_left.trans h2, h3⟩

private theorem waterfallQueueLoop_preserves_isSubtree (T : WeightedRootedTree V)
    (activeReqs : List (Request V Time)) :
    ∀ (n : ℕ) (S proc : Finset V) (q : List V) (p : V → ℝ)
      (fm : V → Option (VFallResult V Time)),
      T.IsSubtree S → (∀ v ∈ q, v ∈ S) →
      T.IsSubtree (waterfallQueueLoop T activeReqs n S proc q p fm).1 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hS _; exact hS
  | succ n ih =>
    intro S proc q p fm hS hq
    cases q with
    | nil => exact hS
    | cons v rest =>
      have hvS : v ∈ S := hq v List.mem_cons_self
      rcases vfallLoop_preserves_isSubtree T v (subtreeReqFilter T v activeReqs) [] S p (T.cost v)
        (fun _ ↦ 0) hS hvS (by simp) with ⟨hS1, hsub1, hadd1⟩
      refine ih _ _ _ _ _ hS1 ?_
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hsub1 (hq x (List.mem_cons_of_mem v hx1))
      · exact hadd1 x hx2

/-- Execute Algorithm 3 (`Waterfall`, `main.tex:265-278`) for a single triggering request `ρ` at
time `ρ.deadline`, given the currently active requests `activeReqs` (sorted by deadline) and the
current node price vector `pStart`. -/
noncomputable def waterfallService [Fintype V] (I : MLAPDInstance V Time)
    (ρ : Request V Time) (activeReqs : List (Request V Time)) (pStart : V → ℝ) :
    WaterfallServiceRecord I :=
  let P₀ := I.tree.pathTo ρ.node
  let p₀ : V → ℝ := fun u ↦ if u ∈ P₀ then I.tree.cost u else pStart u
  let q₀ := pathToList I.tree ρ.node
  let out := waterfallQueueLoop I.tree activeReqs (Fintype.card V) P₀ ∅ q₀ p₀ (fun _ ↦ none)
  let hsub : I.tree.IsSubtree out.1 :=
    waterfallQueueLoop_preserves_isSubtree I.tree activeReqs (Fintype.card V)
      P₀ ∅ q₀ p₀ (fun _ ↦ none) (I.tree.isSubtree_pathTo ρ.node)
      (fun _ hx ↦ (mem_pathToList_iff I.tree).mp hx)
  { service := ⟨out.1, hsub, ρ.deadline⟩
    trigger := ρ
    fallOf := out.2.2
    priceOut := out.2.1 }

theorem waterfallService_spec [Fintype V] (I : MLAPDInstance V Time)
    (ρ : Request V Time) (activeReqs : List (Request V Time)) (pStart : V → ℝ)
    (hpw : activeReqs.Pairwise (fun a b ↦ a.deadline < b.deadline))
    (hpos : ∀ u, 0 < pStart u) (hle : ∀ u, pStart u ≤ I.tree.cost u) :
    let sr := waterfallService I ρ activeReqs pStart
    sr.trigger = ρ ∧
    sr.service.time = ρ.deadline ∧
    QueueLoopSpec I.tree activeReqs (I.tree.pathTo ρ.node) pStart
      sr.service.nodes sr.priceOut sr.fallOf := by
  let P₀ := I.tree.pathTo ρ.node
  let p₀ : V → ℝ := fun u ↦ if u ∈ P₀ then I.tree.cost u else pStart u
  have hp₀_pos : ∀ u, 0 < p₀ u := fun u ↦ by
    dsimp only [p₀]
    split_ifs
    · exact I.tree.cost_pos u
    · exact hpos u
  have hp₀_le : ∀ u, p₀ u ≤ I.tree.cost u := fun u ↦ by
    dsimp only [p₀]
    split_ifs
    · exact le_rfl
    · exact hle u
  have hp₀_mem : ∀ u ∈ P₀, p₀ u = I.tree.cost u := fun u hu ↦ by simp [p₀, hu]
  refine ⟨rfl, rfl, ?_⟩
  exact waterfallQueueLoop_spec I.tree activeReqs hpw P₀ pStart
    (I.tree.isSubtree_pathTo ρ.node) hpos hle (Fintype.card V) P₀ ∅
    (pathToList I.tree ρ.node) p₀ (fun _ ↦ none)
    (by simp) Finset.Subset.rfl (I.tree.isSubtree_pathTo ρ.node)
    (pathToList_nodup I.tree ρ.node) (by simp)
    (by rw [Finset.empty_union, pathToList_toFinset])
    hp₀_pos hp₀_le hp₀_mem (by simp) (fun _ _ ↦ rfl)
    (fun u hu ↦ by simp [p₀, hu, sumOverflowAmt, sumDirectAdded])
    (fun u hu ↦ by simp [p₀, hu, sumOverflowAmt, sumDirectAdded])
    (fun u hu hnot ↦ absurd hu hnot)
    (fun _ hx ↦ Or.inl hx)

end WaterfallQueue

/-! ### Full Online Execution of `Waterfall` (Algorithms 2–4) -/

section WaterfallActive

variable {V Time : Type*} [LinearOrder Time]

/-- Algorithm 2 (`Initialization`, `main.tex:249-255`): initial price `p(v) = c(v)`. -/
def waterfallInitPrice (T : WeightedRootedTree V) : V → ℝ :=
  T.cost

/-- Running state of the online `Waterfall` algorithm as it sweeps `I.sortedReqs`. -/
structure WaterfallState (I : MLAPDInstance V Time) where
  /-- Records of all services transmitted so far, in chronological order. -/
  records : List (WaterfallServiceRecord I)
  /-- Current node price vector `p`. -/
  price : V → ℝ

/-- The schedule extracted from a `WaterfallState`. -/
def WaterfallState.schedule {I : MLAPDInstance V Time} (st : WaterfallState I) :
    Schedule I.tree Time :=
  st.records.map WaterfallServiceRecord.service

/-- Price vector entering service `i` (`waterfallInitPrice` for `i = 0`, and
`records[i-1].priceOut` for `i > 0`). -/
noncomputable def WaterfallState.priceBefore {I : MLAPDInstance V Time}
    (st : WaterfallState I) (i : Fin st.records.length) : V → ℝ :=
  if h : i.1 = 0 then waterfallInitPrice I.tree
  else st.records[i.1 - 1].priceOut

/-- Active requests at time `t` with respect to services emitted so far in `sched`, in strictly
increasing deadline order. -/
noncomputable def waterfallActiveList (I : MLAPDInstance V Time)
    (sched : Schedule I.tree Time) (t : Time) : List (Request V Time) := by
  classical
  exact I.sortedReqs.filter fun γ ↦ decide (γ.arrival ≤ t ∧ ¬ IsSatisfiedBySchedule sched γ)

theorem waterfallActiveList_pairwise (I : MLAPDInstance V Time)
    (sched : Schedule I.tree Time) (t : Time) :
    (waterfallActiveList I sched t).Pairwise (fun a b ↦ a.deadline < b.deadline) := by
  classical
  exact I.sortedReqs_pairwise_lt.filter _

theorem mem_waterfallActiveList_iff (I : MLAPDInstance V Time)
    (sched : Schedule I.tree Time) (t : Time) {γ : Request V Time} :
    γ ∈ waterfallActiveList I sched t ↔
      γ ∈ I.reqs ∧ γ.arrival ≤ t ∧ ¬ IsSatisfiedBySchedule sched γ := by
  classical
  simp [waterfallActiveList, I.mem_sortedReqs_iff]

/-- Active requests of `I` with respect to a schedule `sched` at time `t`, sorted by increasing
deadline. -/
noncomputable def sortedActiveReqs (I : MLAPDInstance V Time)
    (sched : Schedule I.tree Time) (t : Time) : List (Request V Time) := by
  classical
  exact I.sortedReqs.filter fun γ ↦ decide (γ ∈ I.activeRequests sched t)

theorem mem_sortedActiveReqs_iff (I : MLAPDInstance V Time)
    (sched : Schedule I.tree Time) (t : Time) {γ : Request V Time} :
    γ ∈ sortedActiveReqs I sched t ↔ γ ∈ I.activeRequests sched t := by
  classical
  simp only [sortedActiveReqs, List.mem_filter, decide_eq_true_eq, I.mem_sortedReqs_iff,
    and_iff_right_iff_imp]
  intro h
  exact (I.mem_activeRequests_iff.mp h).1

end WaterfallActive

section WaterfallExecution

variable {V Time : Type*} [Fintype V] [LinearOrder Time]

/-- One step of `Waterfall` upon encountering request `ρ` at its deadline `ρ.deadline`. -/
noncomputable def waterfallStep (I : MLAPDInstance V Time)
    (st : WaterfallState I) (ρ : Request V Time) : WaterfallState I := by
  classical
  exact if IsSatisfiedBySchedule st.schedule ρ then st
  else
    let act := waterfallActiveList I st.schedule ρ.deadline
    let sr := waterfallService I ρ act st.price
    { records := st.records ++ [sr]
      price := sr.priceOut }

/-- Complete execution ledger of `Waterfall` on an MLAPD instance `I`. -/
noncomputable def waterfallRun (I : MLAPDInstance V Time) : WaterfallState I :=
  I.sortedReqs.foldl (waterfallStep I) ⟨[], waterfallInitPrice I.tree⟩

/-- The schedule produced by `Waterfall` (Algorithms 2, 3, and 4, `main.tex:249-305`). -/
noncomputable def waterfallSchedule (I : MLAPDInstance V Time) : Schedule I.tree Time :=
  (waterfallRun I).schedule

/-- Full execution invariant of `waterfallRun`. -/
structure WaterfallRunSpec (I : MLAPDInstance V Time) [DecidableEq V]
    (st : WaterfallState I) : Prop where
  /-- Every request in `I` is satisfied by `st.schedule`. -/
  feasible : I.IsFeasibleSchedule st.schedule
  /-- Service times are strictly increasing. -/
  times_strictMono : ∀ (i j : Fin st.records.length), i < j →
    st.records[i].service.time < st.records[j].service.time
  /-- Triggering request of each service belongs to `I.reqs`. -/
  trigger_mem : ∀ (i : Fin st.records.length), st.records[i].trigger ∈ I.reqs
  /-- Service time equals trigger deadline. -/
  time_eq_trigger_deadline : ∀ (i : Fin st.records.length),
    st.records[i].service.time = st.records[i].trigger.deadline
  /-- Triggering request is active at its service time. -/
  trigger_active : ∀ (i : Fin st.records.length),
    st.records[i].trigger ∈ I.activeRequests st.schedule st.records[i].service.time
  /-- Every request active at service `i`'s time has deadline at least `service.time`. -/
  active_deadline_ge : ∀ (i : Fin st.records.length), ∀ ρ ∈ I.activeRequests st.schedule
      st.records[i].service.time, st.records[i].service.time ≤ ρ.deadline
  /-- Input price vector before each service is strictly positive. -/
  priceBefore_pos : ∀ (i : Fin st.records.length) (u : V), 0 < st.priceBefore i u
  /-- Input price vector before each service is at most node cost. -/
  priceBefore_le : ∀ (i : Fin st.records.length) (u : V), st.priceBefore i u ≤ I.tree.cost u
  /-- Every service record satisfies `QueueLoopSpec` with the active requests of the full schedule
  at its service time and input price `st.priceBefore i`. -/
  service_spec : ∀ (i : Fin st.records.length),
    QueueLoopSpec I.tree
      (sortedActiveReqs I st.schedule st.records[i].service.time)
      (I.tree.pathTo st.records[i].trigger.node)
      (st.priceBefore i)
      st.records[i].service.nodes
      st.records[i].priceOut
      st.records[i].fallOf

private def WaterfallFoldPost (I : MLAPDInstance V Time) [DecidableEq V]
    (stF : WaterfallState I) : Prop :=
  (∀ ρ ∈ I.reqs, IsSatisfiedBySchedule stF.schedule ρ) ∧
  (∀ r ∈ stF.records, r.trigger ∈ I.reqs ∧ r.service.time = r.trigger.deadline) ∧
  stF.records.Pairwise (fun r₁ r₂ ↦ r₁.service.time < r₂.service.time) ∧
  (∀ (i : Fin stF.records.length) (u : V), 0 < stF.priceBefore i u ∧
    stF.priceBefore i u ≤ I.tree.cost u) ∧
  (∀ (i : Fin stF.records.length),
    let prevSched := (stF.records.take i.1).map WaterfallServiceRecord.service
    QueueLoopSpec I.tree
      (waterfallActiveList I prevSched stF.records[i].service.time)
      (I.tree.pathTo stF.records[i].trigger.node)
      (stF.priceBefore i)
      stF.records[i].service.nodes
      stF.records[i].priceOut
      stF.records[i].fallOf ∧
    ¬ IsSatisfiedBySchedule prevSched stF.records[i].trigger)

private theorem waterfallRun_fold_inv (I : MLAPDInstance V Time) [DecidableEq V] :
    ∀ (reqs seen : List (Request V Time)) (st : WaterfallState I),
      I.sortedReqs = seen ++ reqs →
      (∀ ρ ∈ seen, IsSatisfiedBySchedule st.schedule ρ) →
      (∀ r ∈ st.records, r.trigger ∈ seen ∧ r.service.time = r.trigger.deadline) →
      st.records.Pairwise (fun r₁ r₂ ↦ r₁.service.time < r₂.service.time) →
      (∀ u, 0 < st.price u) →
      (∀ u, st.price u ≤ I.tree.cost u) →
      (∀ (i : Fin st.records.length),
        let prevSched := (st.records.take i.1).map WaterfallServiceRecord.service
        QueueLoopSpec I.tree
          (waterfallActiveList I prevSched st.records[i].service.time)
          (I.tree.pathTo st.records[i].trigger.node)
          (st.priceBefore i)
          st.records[i].service.nodes
          st.records[i].priceOut
          st.records[i].fallOf ∧
        ¬ IsSatisfiedBySchedule prevSched st.records[i].trigger) →
      (∀ hne : st.records.length > 0,
        st.price = st.records[st.records.length - 1].priceOut) →
      (st.records = [] → st.price = waterfallInitPrice I.tree) →
      WaterfallFoldPost I (reqs.foldl (waterfallStep I) st) := by
  intro reqs
  induction reqs with
  | nil =>
    intro seen st hsplit hsat htrig hpw hp_pos hp_le hrec _ _
    simp only [List.foldl_nil]
    have hseen_eq : I.sortedReqs = seen := by simpa using hsplit
    refine ⟨fun ρ hρ ↦ hsat ρ (hseen_eq ▸ I.mem_sortedReqs_iff.mpr hρ),
      fun r hr ↦ ⟨I.mem_sortedReqs_iff.mp (hseen_eq ▸ (htrig r hr).1), (htrig r hr).2⟩,
      hpw, ?_, hrec⟩
    intro i u
    unfold WaterfallState.priceBefore
    split_ifs with h0
    · exact ⟨I.tree.cost_pos u, le_rfl⟩
    · have hprev_lt : i.1 - 1 < st.records.length := by omega
      have hspec := (hrec ⟨i.1 - 1, hprev_lt⟩).1
      exact ⟨hspec.price_pos u, hspec.price_le_cost u⟩
  | cons ρ rest ih =>
    intro seen st hsplit hsat htrig hpw hp_pos hp_le hrec hlast hnil
    have hsplit' : I.sortedReqs = (seen ++ [ρ]) ++ rest := by
      simpa [List.append_assoc] using hsplit
    have hpw_all := I.sortedReqs_pairwise_lt
    rw [hsplit, List.pairwise_append] at hpw_all
    have hseen_lt_ρ : ∀ γ ∈ seen, γ.deadline < ρ.deadline :=
      fun γ hγ ↦ hpw_all.2.2 γ hγ ρ List.mem_cons_self
    simp only [List.foldl_cons]
    by_cases hρsat : IsSatisfiedBySchedule st.schedule ρ
    · have hstep : waterfallStep I st ρ = st := by
        unfold waterfallStep
        simp [hρsat]
      rw [hstep]
      exact ih (seen ++ [ρ]) st hsplit'
        (fun γ hγ ↦ by
          rcases List.mem_append.mp hγ with hγs | hγρ
          · exact hsat γ hγs
          · rw [List.mem_singleton.mp hγρ]; exact hρsat)
        (fun r hr ↦ ⟨List.mem_append_left _ (htrig r hr).1, (htrig r hr).2⟩)
        hpw hp_pos hp_le hrec hlast hnil
    · set act := waterfallActiveList I st.schedule ρ.deadline
      have hstep_eq : ∃ sr : WaterfallServiceRecord I,
          waterfallStep I st ρ = ⟨st.records ++ [sr], sr.priceOut⟩ ∧
          sr.trigger = ρ ∧ sr.service.time = ρ.deadline ∧
          QueueLoopSpec I.tree act (I.tree.pathTo ρ.node) st.price
            sr.service.nodes sr.priceOut sr.fallOf := by
        unfold waterfallStep
        simp only [hρsat, ↓reduceIte]
        set sr := @waterfallService V Time (Classical.decEq V) _ _ I ρ act st.price
        refine ⟨sr, rfl, ?_⟩
        have heq_inst : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
        have hspec := waterfallService_spec I ρ act st.price
          (waterfallActiveList_pairwise I st.schedule ρ.deadline) hp_pos hp_le
        have hsr_eq : sr = waterfallService I ρ act st.price := by
          dsimp only [sr]; rw [heq_inst]
        rw [hsr_eq]
        exact hspec
      rcases hstep_eq with ⟨newRec, hstep, htrig_new, htime_new, hq_new⟩
      rw [hstep]
      set st' : WaterfallState I := ⟨st.records ++ [newRec], newRec.priceOut⟩
      have hsat' : ∀ γ ∈ seen ++ [ρ], IsSatisfiedBySchedule st'.schedule γ := by
        intro γ hγ
        rcases List.mem_append.mp hγ with hγs | hγρ
        · rcases isSatisfiedBySchedule_iff.mp (hsat γ hγs) with ⟨s, hs, hgs⟩
          rw [isSatisfiedBySchedule_iff]
          refine ⟨s, ?_, hgs⟩
          rw [WaterfallState.schedule, List.mem_map] at hs ⊢
          rcases hs with ⟨r, hr, rfl⟩
          exact ⟨r, List.mem_append_left _ hr, rfl⟩
        · rw [List.mem_singleton.mp hγρ, isSatisfiedBySchedule_iff]
          refine ⟨newRec.service, by simp [WaterfallState.schedule, st'], ?_⟩
          rw [Request.isSatisfiedBy_iff]
          refine ⟨hq_new.init_subset (I.tree.self_mem_pathTo ρ.node), ?_, ?_⟩
          · rw [htime_new]; exact ρ.arrival_le_deadline
          · rw [htime_new]
      have htrig' : ∀ r ∈ st'.records,
          r.trigger ∈ seen ++ [ρ] ∧ r.service.time = r.trigger.deadline := by
        intro r hr
        rcases List.mem_append.mp hr with hrold | hrnew
        · exact ⟨List.mem_append_left _ (htrig r hrold).1, (htrig r hrold).2⟩
        · rw [List.mem_singleton.mp hrnew, htrig_new, htime_new]
          exact ⟨List.mem_append_right _ List.mem_cons_self, rfl⟩
      have hpw' : st'.records.Pairwise (fun r₁ r₂ ↦ r₁.service.time < r₂.service.time) := by
        rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
        rw [List.mem_singleton.mp hr₂, htime_new, (htrig r₁ hr₁).2]
        exact hseen_lt_ρ r₁.trigger (htrig r₁ hr₁).1
      have hrec' : ∀ (i : Fin st'.records.length),
          let prevSched := (st'.records.take i.1).map WaterfallServiceRecord.service
          QueueLoopSpec I.tree
            (waterfallActiveList I prevSched st'.records[i].service.time)
            (I.tree.pathTo st'.records[i].trigger.node)
            (st'.priceBefore i)
            st'.records[i].service.nodes
            st'.records[i].priceOut
            st'.records[i].fallOf ∧
          ¬ IsSatisfiedBySchedule prevSched st'.records[i].trigger := by
        intro i
        have hlen : st'.records.length = st.records.length + 1 := by simp [st']
        by_cases hilt : i.1 < st.records.length
        · let j : Fin st.records.length := ⟨i.1, hilt⟩
          have hget : st'.records[i] = st.records[j] := by
            simp [st', j, List.getElem_append_left hilt]
          have htake : st'.records.take i.1 = st.records.take j.1 := by
            simp [st', j, List.take_append_of_le_length hilt.le]
          have hpb : st'.priceBefore i = st.priceBefore j := by
            unfold WaterfallState.priceBefore
            split_ifs with h0
            · rfl
            · have hlt1 : i.1 - 1 < st.records.length := by omega
              simp [st', j, List.getElem_append_left hlt1]
          simpa only [hget, htake, hpb] using hrec j
        · have hieq : i.1 = st.records.length := by omega
          have hget : st'.records[i] = newRec := by simp [st', hieq]
          have htake : st'.records.take i.1 = st.records := by simp [st', hieq]
          have hpb : st'.priceBefore i = st.price := by
            unfold WaterfallState.priceBefore
            split_ifs with h0
            · have hemp : st.records = [] := List.eq_nil_of_length_eq_zero (by omega)
              exact (hnil hemp).symm
            · have hgt : st.records.length > 0 := by omega
              have hlt2 : st.records.length - 1 < st.records.length := by omega
              have heq1 : i.1 - 1 = st.records.length - 1 := by omega
              rw [hlast hgt]
              simp only [st', heq1, List.getElem_append_left hlt2]
          simpa only [hget, htake, hpb, htrig_new, htime_new, WaterfallState.schedule] using
            ⟨hq_new, hρsat⟩
      have hlast' : ∀ _ : st'.records.length > 0,
          st'.price = st'.records[st'.records.length - 1].priceOut := by
        intro _
        simp [st']
      have hnil' : st'.records = [] → st'.price = waterfallInitPrice I.tree := by
        intro h; simp [st'] at h
      exact ih (seen ++ [ρ]) st' hsplit' hsat' htrig' hpw'
        hq_new.price_pos hq_new.price_le_cost hrec' hlast' hnil'

/-- Full execution specification of `waterfallRun` on any MLAPD instance `I`. -/
theorem waterfallRun_spec (I : MLAPDInstance V Time) [DecidableEq V] :
    WaterfallRunSpec I (waterfallRun I) := by
  have hfold := waterfallRun_fold_inv I I.sortedReqs [] ⟨[], waterfallInitPrice I.tree⟩
    rfl (by simp) (by simp) List.Pairwise.nil I.tree.cost_pos (fun _ ↦ le_rfl)
    (fun i ↦ Fin.elim0 i) (by simp) (fun _ ↦ rfl)
  rcases hfold with ⟨hfeas, htrig, hpw, hpb, hrec⟩
  set st := waterfallRun I
  have htimes : ∀ (i j : Fin st.records.length), i < j →
      st.records[i].service.time < st.records[j].service.time := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 i.2 j.2 hij
  have hprev_iff : ∀ (i : Fin st.records.length) (γ : Request V Time),
      IsSatisfiedBySchedule ((st.records.take i.1).map WaterfallServiceRecord.service) γ ↔
      ∃ s ∈ st.schedule, s.time < st.records[i].service.time ∧ γ.IsSatisfiedBy s := by
    intro i γ
    constructor
    · intro h
      rcases isSatisfiedBySchedule_iff.mp h with ⟨s, hs, hgs⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, hr, rfl⟩
      rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨k, hk, rfl⟩
      have hki : k < i.1 := by
        rw [List.length_take] at hk
        exact lt_of_lt_of_le hk (min_le_left _ _)
      have hkl : k < st.records.length := hki.trans i.2
      rw [List.getElem_take] at hgs
      exact ⟨st.records[k].service, List.mem_map_of_mem (List.getElem_mem hkl),
        htimes ⟨k, hkl⟩ i hki, hgs⟩
    · rintro ⟨s, hs, hlt, hgs⟩
      rw [WaterfallState.schedule, List.mem_map] at hs
      rcases hs with ⟨r, hr, rfl⟩
      rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨k, hk, rfl⟩
      have hki : k < i.1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hik
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (htimes i ⟨k, hk⟩ hik)
      have hmem_take : st.records[k] ∈ st.records.take i.1 := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by rw [List.length_take]; exact lt_min hki hk, by rw [List.getElem_take]⟩
      exact isSatisfiedBySchedule_iff.mpr
        ⟨st.records[k].service, List.mem_map_of_mem hmem_take, hgs⟩
  have hact_eq : ∀ (i : Fin st.records.length),
      waterfallActiveList I ((st.records.take i.1).map WaterfallServiceRecord.service)
        st.records[i].service.time =
      sortedActiveReqs I st.schedule st.records[i].service.time := by
    intro i
    classical
    unfold waterfallActiveList sortedActiveReqs
    refine List.filter_congr fun γ hγ ↦ ?_
    have hγI : γ ∈ I.reqs := I.mem_sortedReqs_iff.mp hγ
    simp only [I.mem_activeRequests_iff, hγI, true_and, hprev_iff i γ, not_exists, not_and]
  refine
    { feasible := I.isFeasibleSchedule_iff.mpr hfeas
      times_strictMono := htimes
      trigger_mem := fun i ↦ (htrig st.records[i] (List.getElem_mem i.2)).1
      time_eq_trigger_deadline := fun i ↦ (htrig st.records[i] (List.getElem_mem i.2)).2
      trigger_active := fun i ↦ by
        rw [I.mem_activeRequests_iff]
        have hti := htrig st.records[i] (List.getElem_mem i.2)
        refine ⟨hti.1, ?_, ?_⟩
        · rw [hti.2]; exact st.records[i].trigger.arrival_le_deadline
        · intro s hs hlt hsat
          exact (hrec i).2 ((hprev_iff i _).mpr ⟨s, hs, hlt, hsat⟩)
      active_deadline_ge := fun i ρ hρ ↦ by
        rcases I.mem_activeRequests_iff.mp hρ with ⟨hρI, _, hunsat⟩
        rcases isSatisfiedBySchedule_iff.mp (hfeas ρ hρI) with ⟨s, hs, hρs⟩
        have hsd : s.time ≤ ρ.deadline := (Request.isSatisfiedBy_iff.mp hρs).2.2
        by_contra hlt
        push Not at hlt
        exact hunsat s hs (lt_of_le_of_lt hsd hlt) hρs
      priceBefore_pos := fun i u ↦ (hpb i u).1
      priceBefore_le := fun i u ↦ (hpb i u).2
      service_spec := fun i ↦ by
        rw [← hact_eq i]
        exact (hrec i).1 }

/-- `Waterfall` always produces a feasible schedule (`main.tex:269`). -/
theorem waterfallSchedule_isFeasible (I : MLAPDInstance V Time) :
    I.IsFeasibleSchedule (waterfallSchedule I) := by
  classical
  exact (waterfallRun_spec I).feasible

theorem waterfallSchedule_eq (I : MLAPDInstance V Time) :
    waterfallSchedule I = (waterfallRun I).schedule := by
  rfl

theorem waterfallRun_eq (I : MLAPDInstance V Time) :
    waterfallRun I = I.sortedReqs.foldl (waterfallStep I) ⟨[], waterfallInitPrice I.tree⟩ := by
  rfl

theorem waterfallStep_of_satisfied {I : MLAPDInstance V Time} {st : WaterfallState I}
    {ρ : Request V Time} (hsat : IsSatisfiedBySchedule st.schedule ρ) :
    waterfallStep I st ρ = st := by
  unfold waterfallStep
  simp [hsat]

theorem waterfallStep_of_not_satisfied {I : MLAPDInstance V Time} [DecidableEq V]
    {st : WaterfallState I} {ρ : Request V Time} (hunsat : ¬ IsSatisfiedBySchedule st.schedule ρ) :
    let act := waterfallActiveList I st.schedule ρ.deadline
    let sr := waterfallService I ρ act st.price
    waterfallStep I st ρ = ⟨st.records ++ [sr], sr.priceOut⟩ := by
  unfold waterfallStep
  simp only [hunsat, ↓reduceIte]
  have heq : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  have hsr : @waterfallService V Time (Classical.decEq V) _ _ I ρ
      (waterfallActiveList I st.schedule ρ.deadline) st.price =
      waterfallService I ρ (waterfallActiveList I st.schedule ρ.deadline) st.price := by
    rw [heq]
  rw [hsr]

theorem waterfallService_eq_queueLoop [DecidableEq V] (I : MLAPDInstance V Time)
    (ρ : Request V Time) (act : List (Request V Time)) (pStart : V → ℝ) :
    let P₀ := I.tree.pathTo ρ.node
    let p₀ : V → ℝ := fun u ↦ if u ∈ P₀ then I.tree.cost u else pStart u
    let out := waterfallQueueLoop I.tree act (Fintype.card V) P₀ ∅
      (pathToList I.tree ρ.node) p₀ (fun _ ↦ none)
    let sr := waterfallService I ρ act pStart
    sr.service.nodes = out.1 ∧ sr.service.time = ρ.deadline ∧
      sr.trigger = ρ ∧ sr.priceOut = out.2.1 ∧ sr.fallOf = out.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end WaterfallExecution

section WaterfallAPI

variable {V Time : Type*} [LinearOrder Time]

theorem waterfallInitPrice_apply (T : WeightedRootedTree V) (u : V) :
    waterfallInitPrice T u = T.cost u := by
  rfl

theorem WaterfallState.schedule_eq {I : MLAPDInstance V Time} (st : WaterfallState I) :
    st.schedule = st.records.map WaterfallServiceRecord.service := by
  rfl

theorem WaterfallState.priceBefore_zero {I : MLAPDInstance V Time} (st : WaterfallState I)
    {i : Fin st.records.length} (h : i.1 = 0) :
    st.priceBefore i = waterfallInitPrice I.tree := by
  unfold WaterfallState.priceBefore
  simp [h]

theorem WaterfallState.priceBefore_of_pos {I : MLAPDInstance V Time} (st : WaterfallState I)
    {i : Fin st.records.length} (h : 0 < i.1) :
    st.priceBefore i = st.records[i.1 - 1].priceOut := by
  unfold WaterfallState.priceBefore
  have hne : i.1 ≠ 0 := Nat.ne_of_gt h
  simp [hne]

theorem sumDirectAdded_eq (fm : V → Option (VFallResult V Time))
    (processed : Finset V) (u : V) :
    sumDirectAdded fm processed u =
      ∑ w ∈ processed, match fm w with | some r => r.directAdded u | none => 0 := by
  rfl

theorem sumOverflowAmt_eq (fm : V → Option (VFallResult V Time))
    (processed : Finset V) (u : V) :
    sumOverflowAmt fm processed u =
      ∑ w ∈ processed, match fm w with | some r => r.overflowAmt u | none => 0 := by
  rfl

theorem vfall_eq [DecidableEq V] (T : WeightedRootedTree V) (v : V) (reqs : List (Request V Time))
    (S : Finset V) (p : V → ℝ) :
    vfall T v reqs S p = vfallLoop T v reqs [] S p (T.cost v) (fun _ ↦ 0) := by
  rfl

theorem vfallLoop_nil [DecidableEq V] (T : WeightedRootedTree V) (v : V) (aL : List V)
    (S : Finset V) (p : V → ℝ) (b : ℝ) (da : V → ℝ) :
    vfallLoop T v ([] : List (Request V Time)) aL S p b da =
      ⟨aL, aL.toFinset, S, p, b, da, fun _ ↦ 0, none, ∅⟩ := by
  rfl

theorem vfallLoop_cons_gt [DecidableEq V] (T : WeightedRootedTree V) (v : V)
    (ρ : Request V Time) (rest : List (Request V Time)) (aL : List V)
    (S : Finset V) (p : V → ℝ) (b : ℝ) (da : V → ℝ)
    (hgt : ∑ u ∈ T.subpathDiff v ρ.node S, p u > b) :
    let P := T.subpathDiff v ρ.node S
    let pSum := ∑ u ∈ P, p u
    vfallLoop T v (ρ :: rest) aL S p b da =
      ⟨aL, aL.toFinset, S,
        fun u ↦ if u ∈ P then p u * (1 - b / pSum) else p u,
        b, da,
        fun u ↦ if u ∈ P then (b / pSum) * p u else 0,
        some ρ, P⟩ := by
  dsimp only [vfallLoop]
  simp only [hgt, ↓reduceIte]

theorem vfallLoop_cons_le [DecidableEq V] (T : WeightedRootedTree V) (v : V)
    (ρ : Request V Time) (rest : List (Request V Time)) (aL : List V)
    (S : Finset V) (p : V → ℝ) (b : ℝ) (da : V → ℝ)
    (hle : ∑ u ∈ T.subpathDiff v ρ.node S, p u ≤ b) :
    let P := T.subpathDiff v ρ.node S
    let pSum := ∑ u ∈ P, p u
    vfallLoop T v (ρ :: rest) aL S p b da =
      vfallLoop T v rest (aL ++ subpathDiffList T v ρ.node S) (S ∪ P)
        (fun u ↦ if u ∈ P then T.cost u else p u) (b - pSum)
        (fun u ↦ if u ∈ P then p u else da u) := by
  have hnot : ¬ ∑ u ∈ T.subpathDiff v ρ.node S, p u > b := not_lt_of_ge hle
  dsimp only [vfallLoop]
  simp only [hnot, ↓reduceIte]

theorem waterfallQueueLoop_nil [DecidableEq V] (T : WeightedRootedTree V)
    (act : List (Request V Time)) (n : ℕ) (S proc : Finset V) (p : V → ℝ)
    (fm : V → Option (VFallResult V Time)) :
    waterfallQueueLoop T act (n + 1) S proc [] p fm = (S, p, fm) := by
  rfl

theorem waterfallQueueLoop_cons [DecidableEq V] (T : WeightedRootedTree V)
    (act : List (Request V Time)) (n : ℕ) (S proc : Finset V) (v : V) (rest : List V)
    (p : V → ℝ) (fm : V → Option (VFallResult V Time)) :
    let res := vfall T v (subtreeReqFilter T v act) S p
    waterfallQueueLoop T act (n + 1) S proc (v :: rest) p fm =
      waterfallQueueLoop T act n res.nodes (insert v proc)
        (rest ++ res.addedList) res.price (Function.update fm v (some res)) := by
  rfl

end WaterfallAPI

end Papers.arxiv_2108_04422
