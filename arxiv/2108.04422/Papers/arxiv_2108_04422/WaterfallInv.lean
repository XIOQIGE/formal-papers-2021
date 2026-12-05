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

public import Papers.arxiv_2108_04422.WaterfallDefs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waterfall Investments and Stopped Charging Weights

This module defines the service-node pairs `WaterfallPair I`, the direct investments
`waterfallDirectInv` (`main.tex:345`), the recursive path-sum investments `waterfallTotalInv`
(`I_p(q)`, `main.tex:361`), the total investment into a pair `waterfallTotalInvestedIn` (`I(q)`,
`main.tex:363`), the total investment made by a pair `waterfallTotalInvestmentMade` (`IM(p)`,
`main.tex:388`), and the stopped late/early charging weights `waterfallStoppedLateInv` and
`waterfallStoppedEarlyInv` used in the repaired Lemma 4.6, Lemma 4.7, and Theorem 4.1.

## Main definitions

- `WaterfallPair`: service-node pair `(v, i)` with `v ∈ S_i`.
- `waterfallDirectInv`, `waterfallTotalInv`, `waterfallTotalInvestedIn`,
  `waterfallTotalInvestmentMade`: direct and recursive investments on the `Waterfall` DAG.
- `waterfallStoppedLateInv`, `waterfallStoppedEarlyInv`: stopped investments terminating at
  critically overdue pairs (`J_late(p, q)` and `J_early(q, e)`).

## Main results

- `waterfallDirectInv_pos_imp_isProperAncestor`: every positive direct investment strictly
  increases tree level.
- `waterfallTotalInv_ne` and `waterfallTotalInv_ne_backward`: forward and backward recursive
  identities for `I_p(q)`.
- `waterfallTotalInvestedIn_eq` and `waterfallTotalInvestmentMade_eq`: direct-investment
  recurrences for `I(q)` and `IM(p)`.
- `waterfallStoppedLateInv_le_totalInv` and `waterfallStoppedEarlyInv_le_totalInv`: pointwise
  domination of stopped charging weights by `I_p(q)`.
-/

public section

namespace Papers.arxiv_2108_04422

section Investments

variable {V Time : Type*} [Fintype V] [LinearOrder Time]

/-- A service-node pair `(v, i)` appearing in the execution of `Waterfall`, representing the
inclusion of node `v` in service `i` (`main.tex:345`). -/
@[ext]
structure WaterfallPair (I : MLAPDInstance V Time) where
  /-- Index of the service in `(waterfallRun I).records`. -/
  idx : Fin (waterfallRun I).records.length
  /-- Node included in that service. -/
  node : V
  /-- Proof that `node` belongs to service `idx`. -/
  mem : node ∈ (waterfallRun I).records[idx].service.nodes

/-- Decidable equality on `WaterfallPair I`. -/
noncomputable instance WaterfallPair.instDecidableEq (I : MLAPDInstance V Time) :
    DecidableEq (WaterfallPair I) := by
  classical
  intro a b
  exact if h1 : a.idx = b.idx then
    if h2 : a.node = b.node then
      isTrue (WaterfallPair.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg WaterfallPair.node h)
  else isFalse fun h ↦ h1 (congrArg WaterfallPair.idx h)

/-- Fintype instance on `WaterfallPair I`. -/
noncomputable instance WaterfallPair.instFintype (I : MLAPDInstance V Time) :
    Fintype (WaterfallPair I) := by
  classical
  exact Fintype.ofEquiv
    { p : Fin (waterfallRun I).records.length × V //
      p.2 ∈ (waterfallRun I).records[p.1].service.nodes }
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun p ↦ ⟨⟨p.idx, p.node⟩, p.mem⟩
      left_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _⟩; rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Transmission time `t_i` of the service in a `WaterfallPair`. -/
noncomputable def WaterfallPair.time {I : MLAPDInstance V Time} (p : WaterfallPair I) : Time :=
  (waterfallRun I).records[p.idx].service.time

/-- Direct-added investment from `(v, i)` into `u` during service `i`. -/
noncomputable def waterfallDirectAdded (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) : ℝ :=
  match (waterfallRun I).records[i].fallOf v with
  | some r => r.directAdded u
  | none => 0

/-- Overflow investment amount from `(v, i)` into `u` during service `i`. -/
noncomputable def waterfallOverflowAmt (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) : ℝ :=
  match (waterfallRun I).records[i].fallOf v with
  | some r => r.overflowAmt u
  | none => 0

/-- The earliest service index `j ≥ i` whose service contains node `u`, or `none` if no such
service exists. When `(v, i)` overflows on `u`, `u` is not yet in `S` at the end of `v`'s fall,
so this index is the exact next inclusion of `u` (either later in service `i`, or in the first
subsequent service containing `u`). -/
noncomputable def waterfallNextInclFrom (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (u : V) :
    Option (Fin (waterfallRun I).records.length) := by
  classical
  let S := (Finset.univ : Finset (Fin (waterfallRun I).records.length)).filter
    fun j ↦ i ≤ j ∧ u ∈ (waterfallRun I).records[j].service.nodes
  exact if h : S.Nonempty then some (S.min' h) else none

theorem waterfallNextInclFrom_eq_some_iff (I : MLAPDInstance V Time)
    (i j : Fin (waterfallRun I).records.length) (u : V) :
    waterfallNextInclFrom I i u = some j ↔
      i ≤ j ∧ u ∈ (waterfallRun I).records[j].service.nodes ∧
        ∀ m : Fin (waterfallRun I).records.length,
          i ≤ m → m < j → u ∉ (waterfallRun I).records[m].service.nodes := by
  classical
  unfold waterfallNextInclFrom
  dsimp only
  set S := (Finset.univ : Finset (Fin (waterfallRun I).records.length)).filter
    fun m ↦ i ≤ m ∧ u ∈ (waterfallRun I).records[m].service.nodes
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨hmem.1, hmem.2, fun m him hm hm_mem ↦ ?_⟩
      have hmS : m ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨him, hm_mem⟩
      exact not_le_of_gt hm (Finset.min'_le S m hmS)
    · simp only [hne, ↓reduceDIte] at h
      cases h
  · rintro ⟨hij, huj, hmin⟩
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij, huj⟩
    have hne : S.Nonempty := ⟨j, hjS⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    apply le_antisymm
    · exact Finset.min'_le S j hjS
    · by_contra hlt
      push Not at hlt
      have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmin (S.min' hne) hmem.1 hlt hmem.2

/-- Direct investment `D(p, q)` from pair `p = (v, i)` into pair `q = (w, j)`
(`main.tex:345`). -/
noncomputable def waterfallDirectInv (I : MLAPDInstance V Time)
    (p q : WaterfallPair I) : ℝ :=
  (if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) +
  (if waterfallNextInclFrom I p.idx q.node = some q.idx then
    waterfallOverflowAmt I p.idx p.node q.node else 0)

theorem waterfallDirectAdded_nonneg (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) :
    0 ≤ waterfallDirectAdded I i v u := by
  classical
  unfold waterfallDirectAdded
  have hspec := (waterfallRun_spec I).service_spec i
  by_cases hv : v ∈ (waterfallRun I).records[i].service.nodes
  · rcases hspec.fall_mem v hv with ⟨res, hfm, _, _, _, _, _, _, _, _, _, hvs⟩
    rw [hfm]
    exact hvs.directAdded_nonneg u
  · rw [hspec.fall_not_mem v hv]

theorem waterfallOverflowAmt_nonneg (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) :
    0 ≤ waterfallOverflowAmt I i v u := by
  classical
  unfold waterfallOverflowAmt
  have hspec := (waterfallRun_spec I).service_spec i
  by_cases hv : v ∈ (waterfallRun I).records[i].service.nodes
  · rcases hspec.fall_mem v hv with ⟨res, hfm, _, _, _, _, _, _, _, _, _, hvs⟩
    rw [hfm]
    exact hvs.overflowAmt_nonneg u
  · rw [hspec.fall_not_mem v hv]

theorem waterfallDirectInv_nonneg (I : MLAPDInstance V Time) (p q : WaterfallPair I) :
    0 ≤ waterfallDirectInv I p q := by
  unfold waterfallDirectInv
  apply add_nonneg
  · split_ifs
    · exact waterfallDirectAdded_nonneg I p.idx p.node q.node
    · exact le_rfl
  · split_ifs
    · exact waterfallOverflowAmt_nonneg I p.idx p.node q.node
    · exact le_rfl

theorem waterfallDirectInv_pos_imp_isProperAncestor (I : MLAPDInstance V Time)
    {p q : WaterfallPair I} (h : 0 < waterfallDirectInv I p q) :
    I.tree.IsProperAncestor p.node q.node := by
  classical
  have hspec := (waterfallRun_spec I).service_spec p.idx
  rcases hspec.fall_mem p.node p.mem with ⟨res, hfm, _, _, _, _, _, _, _, _, _, hvs⟩
  unfold waterfallDirectInv at h
  have h1 : (if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) > 0 ∨
      (if waterfallNextInclFrom I p.idx q.node = some q.idx then
        waterfallOverflowAmt I p.idx p.node q.node else 0) > 0 := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases h1 with hda | hovf
  · split_ifs at hda with heq
    · unfold waterfallDirectAdded at hda
      rw [hfm] at hda
      have hmem : q.node ∈ res.addedSet := by
        by_contra hnot
        linarith [hvs.directAdded_zero_of_not_mem q.node hnot]
      exact hvs.added_proper q.node hmem
    · linarith
  · split_ifs at hovf with heq
    · unfold waterfallOverflowAmt at hovf
      rw [hfm] at hovf
      have hmem : q.node ∈ res.overflowNodes := by
        by_contra hnot
        linarith [hvs.overflowAmt_zero_of_not_mem q.node hnot]
      exact (hvs.overflow_proper q.node hmem).1
    · linarith

theorem waterfallDirectInv_eq_zero_of_not_level_lt (I : MLAPDInstance V Time)
    {p q : WaterfallPair I} (h : ¬ I.tree.level p.node < I.tree.level q.node) :
    waterfallDirectInv I p q = 0 := by
  by_contra hne
  have hpos : 0 < waterfallDirectInv I p q :=
    lt_of_le_of_ne (waterfallDirectInv_nonneg I p q) (Ne.symm hne)
  exact h (I.tree.level_lt_of_isProperAncestor
    (waterfallDirectInv_pos_imp_isProperAncestor I hpos))

/-- Whenever `(v, i)` has positive overflow amount into `u`, `u` is included in some service
`j ≥ i` (so `waterfallNextInclFrom I i u` is `some j`). -/
theorem exists_nextInclFrom_of_overflowAmt_pos (I : MLAPDInstance V Time)
    {i : Fin (waterfallRun I).records.length} {v u : V}
    (hv : v ∈ (waterfallRun I).records[i].service.nodes)
    (hpos : 0 < waterfallOverflowAmt I i v u) :
    ∃ j : Fin (waterfallRun I).records.length, waterfallNextInclFrom I i u = some j := by
  classical
  have hrun := waterfallRun_spec I
  have hspec := hrun.service_spec i
  rcases hspec.fall_mem v hv with ⟨res, hfm, _, _, _, _, _, _, _, _, _, hvs⟩
  unfold waterfallOverflowAmt at hpos
  rw [hfm] at hpos
  have hu_ovf : u ∈ res.overflowNodes := by
    by_contra hnot
    linarith [hvs.overflowAmt_zero_of_not_mem u hnot]
  cases hovf : res.overflowReq with
  | none =>
    have hemp := (hvs.none_spec hovf).1
    rw [hemp] at hu_ovf
    exact absurd hu_ovf (Finset.notMem_empty _)
  | some ρ =>
    rcases hvs.some_spec ρ hovf with ⟨hρ_mem, hP_eq, _, _, _⟩
    have hρ_act : ρ ∈ I.activeRequests (waterfallSchedule I)
        (waterfallRun I).records[i].service.time := by
      rw [waterfallSchedule_eq]
      exact (mem_sortedActiveReqs_iff I _ _).mp ((mem_subtreeReqFilter_iff I.tree).mp hρ_mem).1
    have hρ_reqs : ρ ∈ I.reqs := (I.mem_activeRequests_iff.mp hρ_act).1
    have hu_anc_ρ : I.tree.IsAncestor u ρ.node := by
      rw [hP_eq] at hu_ovf
      exact (I.tree.mem_subpathDiff_iff.mp hu_ovf).2.1
    rcases isSatisfiedBySchedule_iff.mp (I.isFeasibleSchedule_iff.mp hrun.feasible ρ hρ_reqs) with
      ⟨s, hs, hρs⟩
    rw [WaterfallState.schedule_eq, List.mem_map] at hs
    rcases hs with ⟨r, hr, rfl⟩
    rw [List.mem_iff_getElem] at hr
    rcases hr with ⟨k, hk, rfl⟩
    have hu_in_k : u ∈ (waterfallRun I).records[k].service.nodes :=
      (I.tree.isSubtree_iff.mp (waterfallRun I).records[k].service.isSubtree).2
        (Request.isSatisfiedBy_iff.mp hρs).1 hu_anc_ρ
    have hik : i ≤ ⟨k, hk⟩ := by
      by_contra hlt
      push Not at hlt
      have htk_lt : (waterfallRun I).records[k].service.time <
          (waterfallRun I).records[i].service.time :=
        hrun.times_strictMono ⟨k, hk⟩ i hlt
      exact (I.mem_activeRequests_iff.mp hρ_act).2.2
        (waterfallRun I).records[k].service
        (by rw [waterfallSchedule_eq, WaterfallState.schedule_eq];
            exact List.mem_map_of_mem (List.getElem_mem hk)) htk_lt hρs
    unfold waterfallNextInclFrom
    dsimp only
    set S := (Finset.univ : Finset (Fin (waterfallRun I).records.length)).filter
      fun m ↦ i ≤ m ∧ u ∈ (waterfallRun I).records[m].service.nodes
    have hne : S.Nonempty := ⟨⟨k, hk⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hik, hu_in_k⟩⟩
    exact ⟨S.min' hne, by simp [hne]⟩

/-- Recursive path-sum investment `I_p(q)` from pair `p` to pair `q` (`main.tex:361, 364`), with
`I_p(p) = c(p)` and `I_p(q) = ∑_u (D(p, u) / c(u)) * I_u(q)` for `p ≠ q`. -/
noncomputable def waterfallTotalInv (I : MLAPDInstance V Time)
    (p q : WaterfallPair I) : ℝ :=
  if p = q then I.tree.cost p.node
  else
    ∑ u : WaterfallPair I,
      if _h : I.tree.level p.node < I.tree.level u.node then
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q
      else 0
termination_by I.tree.depth - I.tree.level p.node
decreasing_by
  have hu := I.tree.level_le_depth u.node
  omega

theorem waterfallTotalInv_self (I : MLAPDInstance V Time) (p : WaterfallPair I) :
    waterfallTotalInv I p p = I.tree.cost p.node := by
  rw [waterfallTotalInv]
  simp

theorem waterfallTotalInv_ne (I : MLAPDInstance V Time) {p q : WaterfallPair I} (h : p ≠ q) :
    waterfallTotalInv I p q =
      ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q := by
  rw [waterfallTotalInv]
  simp only [h, ↓reduceIte]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
    simp

theorem waterfallTotalInv_nonneg (I : MLAPDInstance V Time) (p q : WaterfallPair I) :
    0 ≤ waterfallTotalInv I p q := by
  suffices h : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d → 0 ≤ waterfallTotalInv I p q from
    h (I.tree.depth - I.tree.level p.node) p le_rfl
  intro d
  induction d with
  | zero =>
    intro p hd
    by_cases hpq : p = q
    · subst hpq; rw [waterfallTotalInv_self]; exact (I.tree.cost_pos p.node).le
    · rw [waterfallTotalInv_ne I hpq]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      have hnot : ¬ I.tree.level p.node < I.tree.level u.node := by
        have h1 := I.tree.level_le_depth p.node
        have h2 := I.tree.level_le_depth u.node
        omega
      rw [waterfallDirectInv_eq_zero_of_not_level_lt I hnot]
      simp
  | succ d ih =>
    intro p hd
    by_cases hpq : p = q
    · subst hpq; rw [waterfallTotalInv_self]; exact (I.tree.cost_pos p.node).le
    · rw [waterfallTotalInv_ne I hpq]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      by_cases hlt : I.tree.level p.node < I.tree.level u.node
      · have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
          have := I.tree.level_le_depth u.node
          omega
        exact mul_nonneg (div_nonneg (waterfallDirectInv_nonneg I p u) (I.tree.cost_pos u.node).le)
          (ih u hdu)
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
        simp

private lemma sum_directInv_mul_eq_zero_of_depth_le (I : MLAPDInstance V Time)
    {p : WaterfallPair I} (hd : I.tree.depth - I.tree.level p.node ≤ 0)
    (f : WaterfallPair I → ℝ) :
    ∑ u : WaterfallPair I, (waterfallDirectInv I p u / I.tree.cost u.node) * f u = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hnot : ¬ I.tree.level p.node < I.tree.level u.node := by
    have h1 := I.tree.level_le_depth p.node
    have h2 := I.tree.level_le_depth u.node
    omega
  rw [waterfallDirectInv_eq_zero_of_not_level_lt I hnot]
  simp

theorem waterfallTotalInv_pos_imp_isAncestor (I : MLAPDInstance V Time)
    {p q : WaterfallPair I} (h : 0 < waterfallTotalInv I p q) :
    I.tree.IsAncestor p.node q.node := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d →
      0 < waterfallTotalInv I p q → I.tree.IsAncestor p.node q.node from
    H (I.tree.depth - I.tree.level p.node) p le_rfl h
  intro d
  induction d with
  | zero =>
    intro p hd hpos
    by_cases hpq : p = q
    · subst hpq; exact I.tree.isAncestor_refl p.node
    · rw [waterfallTotalInv_ne I hpq,
        sum_directInv_mul_eq_zero_of_depth_le I hd (fun u ↦ waterfallTotalInv I u q)] at hpos
      linarith
  | succ d ih =>
    intro p hd hpos
    by_cases hpq : p = q
    · subst hpq; exact I.tree.isAncestor_refl p.node
    · rw [waterfallTotalInv_ne I hpq] at hpos
      have hex : ∃ u ∈ (Finset.univ : Finset (WaterfallPair I)),
          0 < (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q := by
        by_contra hnot
        push Not at hnot
        have hle : ∑ u : WaterfallPair I,
            (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q ≤ 0 :=
          Finset.sum_nonpos fun u hu ↦ hnot u hu
        linarith
      rcases hex with ⟨u, _, hu_pos⟩
      have hd_pos : 0 < waterfallDirectInv I p u := by
        by_contra hle
        push Not at hle
        have hd0 : waterfallDirectInv I p u = 0 :=
          le_antisymm hle (waterfallDirectInv_nonneg I p u)
        rw [hd0] at hu_pos
        simp at hu_pos
      have ht_pos : 0 < waterfallTotalInv I u q := by
        by_contra hle
        push Not at hle
        have ht0 : waterfallTotalInv I u q = 0 :=
          le_antisymm hle (waterfallTotalInv_nonneg I u q)
        rw [ht0] at hu_pos
        simp at hu_pos
      have hpu : I.tree.IsProperAncestor p.node u.node :=
        waterfallDirectInv_pos_imp_isProperAncestor I hd_pos
      have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
        have hlt := I.tree.level_lt_of_isProperAncestor hpu
        have := I.tree.level_le_depth u.node
        omega
      exact I.tree.isAncestor_trans (I.tree.isProperAncestor_iff.mp hpu).1 (ih u hdu ht_pos)

theorem waterfallTotalInv_eq_zero_of_level_ge_ne (I : MLAPDInstance V Time)
    {p q : WaterfallPair I} (hge : I.tree.level q.node ≤ I.tree.level p.node) (hne : p ≠ q) :
    waterfallTotalInv I p q = 0 := by
  rw [waterfallTotalInv_ne I hne]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hlt : I.tree.level p.node < I.tree.level u.node
  · have h0 : waterfallTotalInv I u q = 0 := by
      by_contra hne'
      have hpos : 0 < waterfallTotalInv I u q :=
        lt_of_le_of_ne (waterfallTotalInv_nonneg I u q) (Ne.symm hne')
      have hle := I.tree.level_le_of_isAncestor (waterfallTotalInv_pos_imp_isAncestor I hpos)
      omega
    rw [h0, mul_zero]
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
    simp

/-- Backward recursive identity for `I_p(q)` (`main.tex:361`):
`I_p(q) = ∑_w (I_p(w) / c(w)) * D(w, q)` for `p ≠ q`. -/
theorem waterfallTotalInv_ne_backward (I : MLAPDInstance V Time)
    {p q : WaterfallPair I} (h : p ≠ q) :
    waterfallTotalInv I p q =
      ∑ w : WaterfallPair I,
        (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d → p ≠ q →
      waterfallTotalInv I p q =
        ∑ w : WaterfallPair I,
          (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q from
    H (I.tree.depth - I.tree.level p.node) p le_rfl h
  intro d
  induction d with
  | zero =>
    intro p hd hpq
    have hno_out : ∀ u : WaterfallPair I, waterfallDirectInv I p u = 0 := fun u ↦
      waterfallDirectInv_eq_zero_of_not_level_lt I (by
        have h1 := I.tree.level_le_depth p.node
        have h2 := I.tree.level_le_depth u.node
        omega)
    rw [waterfallTotalInv_ne I hpq]
    have hL : ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [hno_out u]; simp
    have hR : ∑ w : WaterfallPair I,
        (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwp : w = p
      · subst hwp; rw [hno_out q, mul_zero]
      · have h0 : waterfallTotalInv I p w = 0 := by
          rw [waterfallTotalInv_ne I (Ne.symm hwp)]
          exact Finset.sum_eq_zero fun u _ ↦ by rw [hno_out u]; simp
        rw [h0]; simp
    rw [hL, hR]
  | succ d ih =>
    intro p hd hpq
    rw [waterfallTotalInv_ne I hpq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    have hq_term : (waterfallDirectInv I p q / I.tree.cost q.node) * waterfallTotalInv I q q =
        (waterfallTotalInv I p p / I.tree.cost p.node) * waterfallDirectInv I p q := by
      rw [waterfallTotalInv_self, waterfallTotalInv_self,
        div_mul_cancel₀ _ (I.tree.cost_pos q.node).ne',
        div_self (I.tree.cost_pos p.node).ne', one_mul]
    rw [hq_term]
    have hrest : ∑ u ∈ Finset.univ.erase q,
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q =
        ∑ w ∈ Finset.univ.erase p,
          (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q := by
      have hexp : ∑ u ∈ Finset.univ.erase q,
          (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q =
          ∑ u ∈ Finset.univ.erase q, ∑ w : WaterfallPair I,
            ((waterfallDirectInv I p u / I.tree.cost u.node) *
              (waterfallTotalInv I u w / I.tree.cost w.node)) * waterfallDirectInv I w q := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huq : u ≠ q := (Finset.mem_erase.mp hu).1
        by_cases hlt : I.tree.level p.node < I.tree.level u.node
        · have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
            have := I.tree.level_le_depth u.node
            omega
          rw [ih u hdu huq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
          simp
      rw [hexp, Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hp_zero : ∑ u ∈ Finset.univ.erase q,
          ((waterfallDirectInv I p u / I.tree.cost u.node) *
            (waterfallTotalInv I u p / I.tree.cost p.node)) * waterfallDirectInv I p q = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hlt : I.tree.level p.node < I.tree.level u.node
        · have hup : u ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hlt
          rw [waterfallTotalInv_eq_zero_of_level_ge_ne I hlt.le hup]
          simp
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
          simp
      rw [hp_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwp : w ≠ p := (Finset.mem_erase.mp hw).1
      rw [← Finset.sum_mul, waterfallTotalInv_ne I hwp.symm, Finset.sum_div]
      have hrew : ∀ u : WaterfallPair I,
          (waterfallDirectInv I p u / I.tree.cost u.node) *
            (waterfallTotalInv I u w / I.tree.cost w.node) =
          (waterfallDirectInv I p u / I.tree.cost u.node) *
            waterfallTotalInv I u w / I.tree.cost w.node := fun _ ↦ by ring
      simp_rw [hrew]
      rw [← Finset.add_sum_erase (Finset.univ : Finset (WaterfallPair I))
        (fun u ↦ (waterfallDirectInv I p u / I.tree.cost u.node) *
          waterfallTotalInv I u w / I.tree.cost w.node) (Finset.mem_univ q), add_mul]
      have hq_zero : (waterfallDirectInv I p q / I.tree.cost q.node) *
          waterfallTotalInv I q w / I.tree.cost w.node * waterfallDirectInv I w q = 0 := by
        by_cases hlt : I.tree.level w.node < I.tree.level q.node
        · have hqw : q ≠ w := fun h ↦ by subst h; exact lt_irrefl _ hlt
          rw [waterfallTotalInv_eq_zero_of_level_ge_ne I hlt.le hqw]
          simp
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
          simp
      rw [hq_zero, zero_add]
    rw [hrest]
    exact Finset.add_sum_erase Finset.univ
      (fun w ↦ (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q)
      (Finset.mem_univ p)

/-- Total investment `I(q) = ∑_p I_p(q)` into a pair `q` (`main.tex:363`). -/
noncomputable def waterfallTotalInvestedIn (I : MLAPDInstance V Time)
    (q : WaterfallPair I) : ℝ :=
  ∑ p : WaterfallPair I, waterfallTotalInv I p q

/-- Direct-investment recurrence for `I(q)` (`main.tex:363`):
`I(q) = c(q) + ∑_w (I(w) / c(w)) * D(w, q)`. -/
theorem waterfallTotalInvestedIn_eq (I : MLAPDInstance V Time) (q : WaterfallPair I) :
    waterfallTotalInvestedIn I q =
      I.tree.cost q.node +
        ∑ w : WaterfallPair I,
          (waterfallTotalInvestedIn I w / I.tree.cost w.node) * waterfallDirectInv I w q := by
  unfold waterfallTotalInvestedIn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), waterfallTotalInv_self]
  congr 1
  have hexp : ∑ p ∈ Finset.univ.erase q, waterfallTotalInv I p q =
      ∑ p ∈ Finset.univ.erase q, ∑ w : WaterfallPair I,
        (waterfallTotalInv I p w / I.tree.cost w.node) * waterfallDirectInv I w q := by
    refine Finset.sum_congr rfl fun p hp ↦
      waterfallTotalInv_ne_backward I (Finset.mem_erase.mp hp).1
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  by_cases hlt : I.tree.level w.node < I.tree.level q.node
  · have hqw : q ≠ w := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have h0 : waterfallTotalInv I q w = 0 :=
      waterfallTotalInv_eq_zero_of_level_ge_ne I hlt.le hqw
    have hsum : ∑ p ∈ Finset.univ.erase q, waterfallTotalInv I p w =
        ∑ p : WaterfallPair I, waterfallTotalInv I p w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), h0, zero_add]
    rw [hsum]
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero, mul_zero]

/-- Total investment made `IM(p) = ∑_{q ≠ p} I_p(q)` by a pair `p` (`main.tex:388`). -/
noncomputable def waterfallTotalInvestmentMade (I : MLAPDInstance V Time)
    (p : WaterfallPair I) : ℝ :=
  ∑ q ∈ Finset.univ.erase p, waterfallTotalInv I p q

/-- Direct-investment recurrence for `IM(p)` (`main.tex:388`):
`IM(p) = ∑_u (D(p, u) + (D(p, u) / c(u)) * IM(u))`. -/
theorem waterfallTotalInvestmentMade_eq (I : MLAPDInstance V Time) (p : WaterfallPair I) :
    waterfallTotalInvestmentMade I p =
      ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u +
          (waterfallDirectInv I p u / I.tree.cost u.node) *
            waterfallTotalInvestmentMade I u) := by
  unfold waterfallTotalInvestmentMade
  have hexp : ∑ q ∈ Finset.univ.erase p, waterfallTotalInv I p q =
      ∑ q ∈ Finset.univ.erase p, ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallTotalInv I u q := by
    refine Finset.sum_congr rfl fun q hq ↦
      waterfallTotalInv_ne I (Finset.mem_erase.mp hq).1.symm
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hlt : I.tree.level p.node < I.tree.level u.node
  · have hup : u ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hu_mem : u ∈ (Finset.univ : Finset (WaterfallPair I)).erase p :=
      Finset.mem_erase.mpr ⟨hup, Finset.mem_univ u⟩
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ hu_mem, waterfallTotalInv_self,
      mul_add, div_mul_cancel₀ _ (I.tree.cost_pos u.node).ne']
    congr 2
    have h0 : waterfallTotalInv I u p = 0 :=
      waterfallTotalInv_eq_zero_of_level_ge_ne I hlt.le hup
    have hp_mem : p ∈ (Finset.univ : Finset (WaterfallPair I)).erase u :=
      Finset.mem_erase.mpr ⟨hup.symm, Finset.mem_univ p⟩
    rw [← Finset.add_sum_erase _ _ hp_mem, h0, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
    simp

/-! ### Stopped Late and Early Charging Weights -/

/-- Stopped late investment `J_late(p, q)` terminating at critically overdue pairs: equals `c(p)`
if `p = q` is critically overdue, `0` if `p ≠ q` is critically overdue, and otherwise distributes
along direct investments `∑_u (D(p, u) / c(u)) * J_late(u, q)`. -/
noncomputable def waterfallStoppedLateInv (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (p q : WaterfallPair I) : ℝ := by
  classical
  exact if I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time then
    if p = q then I.tree.cost p.node else 0
  else
    ∑ u : WaterfallPair I,
      if _h : I.tree.level p.node < I.tree.level u.node then
        (waterfallDirectInv I p u / I.tree.cost u.node) * waterfallStoppedLateInv I opt u q
      else 0
termination_by I.tree.depth - I.tree.level p.node
decreasing_by
  have hu := I.tree.level_le_depth u.node
  omega

theorem waterfallStoppedLateInv_of_co (I : MLAPDInstance V Time) (opt : Schedule I.tree Time)
    {p q : WaterfallPair I}
    (hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time) :
    waterfallStoppedLateInv I opt p q = if p = q then I.tree.cost p.node else 0 := by
  rw [waterfallStoppedLateInv]
  simp [hco]

theorem waterfallStoppedLateInv_of_not_co (I : MLAPDInstance V Time) (opt : Schedule I.tree Time)
    {p q : WaterfallPair I}
    (hnot : ¬ I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time) :
    waterfallStoppedLateInv I opt p q =
      ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u / I.tree.cost u.node) *
          waterfallStoppedLateInv I opt u q := by
  rw [waterfallStoppedLateInv]
  simp only [hnot, ↓reduceIte]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
    simp

theorem waterfallStoppedLateInv_nonneg (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (p q : WaterfallPair I) :
    0 ≤ waterfallStoppedLateInv I opt p q := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d → 0 ≤ waterfallStoppedLateInv I opt p q from
    H (I.tree.depth - I.tree.level p.node) p le_rfl
  intro d
  induction d with
  | zero =>
    intro p hd
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco]
      split_ifs
      · exact (I.tree.cost_pos p.node).le
      · exact le_rfl
    · rw [waterfallStoppedLateInv_of_not_co I opt hco]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      have hnot : ¬ I.tree.level p.node < I.tree.level u.node := by
        have h1 := I.tree.level_le_depth p.node
        have h2 := I.tree.level_le_depth u.node
        omega
      rw [waterfallDirectInv_eq_zero_of_not_level_lt I hnot]
      simp
  | succ d ih =>
    intro p hd
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco]
      split_ifs
      · exact (I.tree.cost_pos p.node).le
      · exact le_rfl
    · rw [waterfallStoppedLateInv_of_not_co I opt hco]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      by_cases hlt : I.tree.level p.node < I.tree.level u.node
      · have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
          have := I.tree.level_le_depth u.node
          omega
        exact mul_nonneg (div_nonneg (waterfallDirectInv_nonneg I p u) (I.tree.cost_pos u.node).le)
          (ih u hdu)
      · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
        simp

theorem waterfallStoppedLateInv_pos_imp (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) {p q : WaterfallPair I}
    (hpos : 0 < waterfallStoppedLateInv I opt p q) :
    I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
      I.tree.IsAncestor p.node q.node := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d →
      0 < waterfallStoppedLateInv I opt p q →
      I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
        I.tree.IsAncestor p.node q.node from
    H (I.tree.depth - I.tree.level p.node) p le_rfl hpos
  intro d
  induction d with
  | zero =>
    intro p hd hp
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco] at hp
      split_ifs at hp with hpq
      · subst hpq; exact ⟨hco, I.tree.isAncestor_refl p.node⟩
      · linarith
    · rw [waterfallStoppedLateInv_of_not_co I opt hco,
        sum_directInv_mul_eq_zero_of_depth_le I hd
          (fun u ↦ waterfallStoppedLateInv I opt u q)] at hp
      linarith
  | succ d ih =>
    intro p hd hp
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco] at hp
      split_ifs at hp with hpq
      · subst hpq; exact ⟨hco, I.tree.isAncestor_refl p.node⟩
      · linarith
    · rw [waterfallStoppedLateInv_of_not_co I opt hco] at hp
      have hex : ∃ u ∈ (Finset.univ : Finset (WaterfallPair I)),
          0 < (waterfallDirectInv I p u / I.tree.cost u.node) *
            waterfallStoppedLateInv I opt u q := by
        by_contra hnot
        push Not at hnot
        have hle : ∑ u : WaterfallPair I,
            (waterfallDirectInv I p u / I.tree.cost u.node) *
              waterfallStoppedLateInv I opt u q ≤ 0 :=
          Finset.sum_nonpos fun u hu ↦ hnot u hu
        linarith
      rcases hex with ⟨u, _, hu_pos⟩
      have hd_pos : 0 < waterfallDirectInv I p u := by
        by_contra hle
        push Not at hle
        have hd0 := le_antisymm hle (waterfallDirectInv_nonneg I p u)
        rw [hd0] at hu_pos; simp at hu_pos
      have hs_pos : 0 < waterfallStoppedLateInv I opt u q := by
        by_contra hle
        push Not at hle
        have hs0 := le_antisymm hle (waterfallStoppedLateInv_nonneg I opt u q)
        rw [hs0] at hu_pos; simp at hu_pos
      have hpu := waterfallDirectInv_pos_imp_isProperAncestor I hd_pos
      have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
        have hlt := I.tree.level_lt_of_isProperAncestor hpu
        have := I.tree.level_le_depth u.node
        omega
      rcases ih u hdu hs_pos with ⟨hqco, huq⟩
      exact ⟨hqco, I.tree.isAncestor_trans (I.tree.isProperAncestor_iff.mp hpu).1 huq⟩

theorem waterfallStoppedLateInv_le_totalInv (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (p q : WaterfallPair I) :
    waterfallStoppedLateInv I opt p q ≤ waterfallTotalInv I p q := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d →
      waterfallStoppedLateInv I opt p q ≤ waterfallTotalInv I p q from
    H (I.tree.depth - I.tree.level p.node) p le_rfl
  intro d
  induction d with
  | zero =>
    intro p hd
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco]
      split_ifs with hpq
      · subst hpq; rw [waterfallTotalInv_self]
      · exact waterfallTotalInv_nonneg I p q
    · rw [waterfallStoppedLateInv_of_not_co I opt hco,
        sum_directInv_mul_eq_zero_of_depth_le I hd (fun u ↦ waterfallStoppedLateInv I opt u q)]
      exact waterfallTotalInv_nonneg I p q
  | succ d ih =>
    intro p hd
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · rw [waterfallStoppedLateInv_of_co I opt hco]
      split_ifs with hpq
      · subst hpq; rw [waterfallTotalInv_self]
      · exact waterfallTotalInv_nonneg I p q
    · rw [waterfallStoppedLateInv_of_not_co I opt hco]
      by_cases hpq : p = q
      · subst hpq
        have h0 : ∑ u : WaterfallPair I,
            (waterfallDirectInv I p u / I.tree.cost u.node) *
              waterfallStoppedLateInv I opt u p = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hlt : I.tree.level p.node < I.tree.level u.node
          · have hs0 : waterfallStoppedLateInv I opt u p = 0 := by
              by_contra hne
              have hpos := lt_of_le_of_ne (waterfallStoppedLateInv_nonneg I opt u p) (Ne.symm hne)
              have hle := I.tree.level_le_of_isAncestor
                (waterfallStoppedLateInv_pos_imp I opt hpos).2
              omega
            rw [hs0, mul_zero]
          · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]; simp
        rw [h0, waterfallTotalInv_self]
        exact (I.tree.cost_pos p.node).le
      · rw [waterfallTotalInv_ne I hpq]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases hlt : I.tree.level p.node < I.tree.level u.node
        · have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
            have := I.tree.level_le_depth u.node
            omega
          exact mul_le_mul_of_nonneg_left (ih u hdu)
            (div_nonneg (waterfallDirectInv_nonneg I p u) (I.tree.cost_pos u.node).le)
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]
          simp

/-- Stopped early investment `J_early(q, e)` originating from a critically overdue pair `q` and
passing only through early intermediate pairs into an early pair `e`. -/
noncomputable def waterfallStoppedEarlyInv (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (q e : WaterfallPair I) : ℝ := by
  classical
  exact if I.IsLate (waterfallSchedule I) opt e.node e.time then 0
  else
    (if I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time then
      waterfallDirectInv I q e
    else 0) +
    ∑ u : WaterfallPair I,
      if _h : I.tree.level u.node < I.tree.level e.node then
        (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
          waterfallDirectInv I u e
      else 0
termination_by I.tree.level e.node
decreasing_by
  exact _h

theorem waterfallStoppedEarlyInv_of_late (I : MLAPDInstance V Time) (opt : Schedule I.tree Time)
    {q e : WaterfallPair I}
    (hlate : I.IsLate (waterfallSchedule I) opt e.node e.time) :
    waterfallStoppedEarlyInv I opt q e = 0 := by
  rw [waterfallStoppedEarlyInv]
  simp [hlate]

theorem waterfallStoppedEarlyInv_of_early_co (I : MLAPDInstance V Time) (opt : Schedule I.tree Time)
    {q e : WaterfallPair I}
    (hearly : ¬ I.IsLate (waterfallSchedule I) opt e.node e.time)
    (hco : I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time) :
    waterfallStoppedEarlyInv I opt q e =
      waterfallDirectInv I q e +
      ∑ u : WaterfallPair I,
        (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
          waterfallDirectInv I u e := by
  classical
  rw [waterfallStoppedEarlyInv]
  simp only [hearly, hco, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero]

theorem waterfallStoppedEarlyInv_of_early_not_co (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) {q e : WaterfallPair I}
    (hearly : ¬ I.IsLate (waterfallSchedule I) opt e.node e.time)
    (hnotco : ¬ I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time) :
    waterfallStoppedEarlyInv I opt q e =
      ∑ u : WaterfallPair I,
        (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
          waterfallDirectInv I u e := by
  classical
  rw [waterfallStoppedEarlyInv]
  simp only [hearly, hnotco, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero]

theorem waterfallStoppedEarlyInv_nonneg (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (q e : WaterfallPair I) :
    0 ≤ waterfallStoppedEarlyInv I opt q e := by
  suffices H : ∀ (L : ℕ) (e : WaterfallPair I),
      I.tree.level e.node ≤ L → 0 ≤ waterfallStoppedEarlyInv I opt q e from
    H (I.tree.level e.node) e le_rfl
  intro L
  induction L with
  | zero =>
    intro e hL
    have := I.tree.one_le_level e.node
    omega
  | succ L ih =>
    intro e hL
    by_cases hlate : I.IsLate (waterfallSchedule I) opt e.node e.time
    · rw [waterfallStoppedEarlyInv_of_late I opt hlate]
    · have hsum_nn : 0 ≤ ∑ u : WaterfallPair I,
          (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
            waterfallDirectInv I u e := by
        refine Finset.sum_nonneg fun u _ ↦ ?_
        by_cases hlt : I.tree.level u.node < I.tree.level e.node
        · exact mul_nonneg (div_nonneg (ih u (by omega)) (I.tree.cost_pos u.node).le)
            (waterfallDirectInv_nonneg I u e)
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero]
      by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time
      · rw [waterfallStoppedEarlyInv_of_early_co I opt hlate hco]
        exact add_nonneg (waterfallDirectInv_nonneg I q e) hsum_nn
      · rw [waterfallStoppedEarlyInv_of_early_not_co I opt hlate hco]
        exact hsum_nn

theorem waterfallStoppedEarlyInv_pos_imp (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) {q e : WaterfallPair I}
    (hpos : 0 < waterfallStoppedEarlyInv I opt q e) :
    I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
      ¬ I.IsLate (waterfallSchedule I) opt e.node e.time ∧
      I.tree.IsProperAncestor q.node e.node := by
  suffices H : ∀ (L : ℕ) (e : WaterfallPair I),
      I.tree.level e.node ≤ L →
      0 < waterfallStoppedEarlyInv I opt q e →
      I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
        ¬ I.IsLate (waterfallSchedule I) opt e.node e.time ∧
        I.tree.IsProperAncestor q.node e.node from
    H (I.tree.level e.node) e le_rfl hpos
  intro L
  induction L with
  | zero =>
    intro e hL _
    have := I.tree.one_le_level e.node
    omega
  | succ L ih =>
    intro e hL hp
    by_cases hlate : I.IsLate (waterfallSchedule I) opt e.node e.time
    · rw [waterfallStoppedEarlyInv_of_late I opt hlate] at hp
      linarith
    · have hfrom_sum :
          (0 < ∑ u : WaterfallPair I,
            (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
              waterfallDirectInv I u e) →
          I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
            ¬ I.IsLate (waterfallSchedule I) opt e.node e.time ∧
            I.tree.IsProperAncestor q.node e.node := by
        intro hsum_pos
        have hex : ∃ u ∈ (Finset.univ : Finset (WaterfallPair I)),
            0 < (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
              waterfallDirectInv I u e := by
          by_contra hnot
          push Not at hnot
          have hle : ∑ u : WaterfallPair I,
              (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
                waterfallDirectInv I u e ≤ 0 :=
            Finset.sum_nonpos fun u hu ↦ hnot u hu
          linarith
        rcases hex with ⟨u, _, hu_pos⟩
        have hd_pos : 0 < waterfallDirectInv I u e := by
          by_contra hle
          push Not at hle
          have hd0 := le_antisymm hle (waterfallDirectInv_nonneg I u e)
          rw [hd0] at hu_pos; simp at hu_pos
        have hs_pos : 0 < waterfallStoppedEarlyInv I opt q u := by
          by_contra hle
          push Not at hle
          have hs0 := le_antisymm hle (waterfallStoppedEarlyInv_nonneg I opt q u)
          rw [hs0] at hu_pos; simp at hu_pos
        have hue := waterfallDirectInv_pos_imp_isProperAncestor I hd_pos
        have huL : I.tree.level u.node ≤ L := by
          have := I.tree.level_lt_of_isProperAncestor hue
          omega
        rcases ih u huL hs_pos with ⟨hqco, _, hqu⟩
        refine ⟨hqco, hlate, I.tree.isProperAncestor_iff.mpr ⟨?_, ?_⟩⟩
        · exact I.tree.isAncestor_trans (I.tree.isProperAncestor_iff.mp hqu).1
            (I.tree.isProperAncestor_iff.mp hue).1
        · intro heq
          have h1 := I.tree.level_lt_of_isProperAncestor hqu
          have h2 := I.tree.level_lt_of_isProperAncestor hue
          rw [heq] at h1
          omega
      by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time
      · rw [waterfallStoppedEarlyInv_of_early_co I opt hlate hco] at hp
        by_cases hdir : 0 < waterfallDirectInv I q e
        · exact ⟨hco, hlate, waterfallDirectInv_pos_imp_isProperAncestor I hdir⟩
        · push Not at hdir
          have hdir0 := le_antisymm hdir (waterfallDirectInv_nonneg I q e)
          rw [hdir0, zero_add] at hp
          exact hfrom_sum hp
      · rw [waterfallStoppedEarlyInv_of_early_not_co I opt hlate hco] at hp
        exact hfrom_sum hp

theorem waterfallStoppedEarlyInv_le_totalInv (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (q e : WaterfallPair I) :
    waterfallStoppedEarlyInv I opt q e ≤ waterfallTotalInv I q e := by
  suffices H : ∀ (L : ℕ) (e : WaterfallPair I),
      I.tree.level e.node ≤ L →
      waterfallStoppedEarlyInv I opt q e ≤ waterfallTotalInv I q e from
    H (I.tree.level e.node) e le_rfl
  intro L
  induction L with
  | zero =>
    intro e hL
    have := I.tree.one_le_level e.node
    omega
  | succ L ih =>
    intro e hL
    by_cases hlate : I.IsLate (waterfallSchedule I) opt e.node e.time
    · rw [waterfallStoppedEarlyInv_of_late I opt hlate]
      exact waterfallTotalInv_nonneg I q e
    · by_cases hqe : q = e
      · subst hqe
        have h0 : waterfallStoppedEarlyInv I opt q q = 0 := by
          by_contra hne
          have hpos := lt_of_le_of_ne (waterfallStoppedEarlyInv_nonneg I opt q q) (Ne.symm hne)
          exact (I.tree.isProperAncestor_iff.mp
            (waterfallStoppedEarlyInv_pos_imp I opt hpos).2.2).2 rfl
        rw [h0]
        exact waterfallTotalInv_nonneg I q q
      · have hq0 : waterfallStoppedEarlyInv I opt q q = 0 := by
          by_contra hne
          have hpos := lt_of_le_of_ne (waterfallStoppedEarlyInv_nonneg I opt q q) (Ne.symm hne)
          exact (I.tree.isProperAncestor_iff.mp
            (waterfallStoppedEarlyInv_pos_imp I opt hpos).2.2).2 rfl
        have hsum_le : ∑ u : WaterfallPair I,
            (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
              waterfallDirectInv I u e ≤
            ∑ u ∈ Finset.univ.erase q,
              (waterfallTotalInv I q u / I.tree.cost u.node) * waterfallDirectInv I u e := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hq0, zero_div, zero_mul, zero_add]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hlt : I.tree.level u.node < I.tree.level e.node
          · exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (ih u (by omega)) (I.tree.cost_pos u.node).le)
              (waterfallDirectInv_nonneg I u e)
          · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero, mul_zero]
        rw [waterfallTotalInv_ne_backward I hqe, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          waterfallTotalInv_self, div_self (I.tree.cost_pos q.node).ne', one_mul]
        by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time
        · rw [waterfallStoppedEarlyInv_of_early_co I opt hlate hco]
          exact add_le_add le_rfl hsum_le
        · rw [waterfallStoppedEarlyInv_of_early_not_co I opt hlate hco]
          linarith [waterfallDirectInv_nonneg I q e]

theorem waterfallDirectInv_eq (I : MLAPDInstance V Time) (p q : WaterfallPair I) :
    waterfallDirectInv I p q =
      (if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) +
      (if waterfallNextInclFrom I p.idx q.node = some q.idx then
        waterfallOverflowAmt I p.idx p.node q.node else 0) := by
  rfl

theorem waterfallDirectAdded_eq (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) :
    waterfallDirectAdded I i v u =
      match (waterfallRun I).records[i].fallOf v with
      | some r => r.directAdded u
      | none => 0 := by
  rfl

theorem waterfallOverflowAmt_eq (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (v u : V) :
    waterfallOverflowAmt I i v u =
      match (waterfallRun I).records[i].fallOf v with
      | some r => r.overflowAmt u
      | none => 0 := by
  rfl

theorem WaterfallPair.time_eq {I : MLAPDInstance V Time} (p : WaterfallPair I) :
    p.time = (waterfallRun I).records[p.idx].service.time := by
  rfl

theorem waterfallTotalInvestedIn_eq_sum (I : MLAPDInstance V Time) (q : WaterfallPair I) :
    waterfallTotalInvestedIn I q = ∑ p : WaterfallPair I, waterfallTotalInv I p q := by
  rfl

theorem waterfallTotalInvestmentMade_eq_sum (I : MLAPDInstance V Time) (p : WaterfallPair I) :
    waterfallTotalInvestmentMade I p =
      ∑ q ∈ Finset.univ.erase p, waterfallTotalInv I p q := by
  rfl

end Investments

end Papers.arxiv_2108_04422
