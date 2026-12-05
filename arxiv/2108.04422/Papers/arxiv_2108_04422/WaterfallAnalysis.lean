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

public import Papers.arxiv_2108_04422.WaterfallInv

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_04422.IncreasingTrees

/-!
# Section 4: Analysis of `Waterfall` and `D`-Competitiveness (Theorem 4.1)

This module formalizes Sections 4.1–4.2 (`main.tex:308-481`) of Jeremy McMahan, *"A $D$-competitive
algorithm for the Multilevel Aggregation Problem with Deadlines"* (`arXiv:2108.04422`).

## Main results

- `waterfall_isLate_of_mem_path_earliest` and `waterfall_isCriticallyOverdue_of_early_mem_vfall`
  (Lemma 4.2, `lemma: latepaths`, `main.tex:329-331`).
- `waterfall_directInvOut_le`, `waterfall_directInvOut_lt_imp_all_satisfied`,
  `waterfall_directInvIn_le`, and `waterfall_directInvIn_lt_iff` (Lemma 4.3, `lemma: direct`,
  `main.tex:347-349`).
- `waterfall_totalInvestedIn_le` (Lemma 4.4, `lemma: investedin`, `main.tex:367-369`).
- `waterfall_totalInvestmentMade_le` (Lemma 4.5, `lemma: investmentmade`, `main.tex:390-392`).
- `waterfall_exists_criticallyOverdue_charge` (repaired Lemma 4.6, `lemma: construction`,
  `main.tex:417-419`): every late pair `(v, t)` is paid for exactly by stopped investments into a
  subset `U` of critically overdue pairs in `T_v` (with `∑_{q ∈ U} I_v^t(q) ≥ c(v)`).
- `waterfall_charging_covers_service` (Lemma 4.7, `lemma: coverage`, `main.tex:444-446`).
- `waterfall_isCompetitive` (Theorem 4.1, `theorem: main`, `main.tex:308-310`): `Waterfall` is
  `D`-competitive on every finite weighted rooted tree of depth `D`.
-/

public section

namespace Papers.arxiv_2108_04422

section PhaseAndLatePaths

variable {V Time : Type*} [LinearOrder Time]

/-- **Lemma 4.2, Part 1 (`lemma: latepaths`, `main.tex:329-331`)**: if `v` is late at time `t` and
`ρ` is the earliest-due active request in `T_v^t`, then every node `u ∈ P(v → ρ)` is late at
time `t`. -/
theorem waterfall_isLate_of_mem_path_earliest [DecidableEq V]
    (I : MLAPDInstance V Time) (alg opt : Schedule I.tree Time)
    {v u : V} {t : Time} {ρ : Request V Time}
    (hlate : I.IsLate alg opt v t)
    (hρ : ρ ∈ I.activeSubtreeRequests alg v t)
    (hmin : I.nodeDeadline alg v t = (ρ.deadline : WithTop Time))
    (hu : u ∈ I.tree.subpath v ρ.node) :
    I.IsLate alg opt u t := by
  rcases I.tree.mem_subpath_iff.mp hu with ⟨hvu, huρ⟩
  have hρu : ρ ∈ I.activeSubtreeRequests alg u t :=
    I.mem_activeSubtreeRequests_iff.mpr ⟨(I.mem_activeSubtreeRequests_iff.mp hρ).1, huρ⟩
  have hdu_le : I.nodeDeadline alg u t ≤ (ρ.deadline : WithTop Time) :=
    I.nodeDeadline_le_of_mem hρu
  have hnos_le : nos opt v t ≤ nos opt u t := nos_le_of_isAncestor opt hvu t
  rw [MLAPDInstance.isLate_iff] at hlate ⊢
  rw [hmin] at hlate
  exact lt_of_le_of_lt hdu_le (lt_of_lt_of_le hlate hnos_le)

variable [Fintype V]

/-- Helper: membership of a service in `waterfallSchedule I` corresponds to an index in
`(waterfallRun I).records`. -/
theorem mem_waterfallSchedule_iff (I : MLAPDInstance V Time) {s : Service I.tree Time} :
    s ∈ waterfallSchedule I ↔
      ∃ i : Fin (waterfallRun I).records.length, (waterfallRun I).records[i].service = s := by
  rw [waterfallSchedule_eq, WaterfallState.schedule_eq, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(waterfallRun I).records[i], List.getElem_mem i.2, rfl⟩

/-- Every service index `i` has the root `r` late at time `t_i` (`main.tex:323, 452`). -/
theorem waterfall_root_isLate (I : MLAPDInstance V Time) (opt : Schedule I.tree Time)
    (i : Fin (waterfallRun I).records.length) :
    I.IsLate (waterfallSchedule I) opt I.tree.root (waterfallRun I).records[i].service.time := by
  classical
  have hrun := waterfallRun_spec I
  set ρ := (waterfallRun I).records[i].trigger
  set t := (waterfallRun I).records[i].service.time
  have hρ_act : ρ ∈ I.activeRequests (waterfallSchedule I) t := by
    rw [waterfallSchedule_eq]
    exact hrun.trigger_active i
  have hρ_sub : ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) I.tree.root t :=
    I.mem_activeSubtreeRequests_iff.mpr ⟨hρ_act, I.tree.isAncestor_root ρ.node⟩
  have hd_le : I.nodeDeadline (waterfallSchedule I) I.tree.root t ≤ (t : WithTop Time) := by
    calc I.nodeDeadline (waterfallSchedule I) I.tree.root t
        ≤ (ρ.deadline : WithTop Time) := I.nodeDeadline_le_of_mem hρ_sub
      _ = (t : WithTop Time) := by rw [← hrun.time_eq_trigger_deadline i]
  rw [MLAPDInstance.isLate_iff]
  exact lt_of_le_of_lt hd_le (lt_nos_of_le opt I.tree.root t)

/-- Every node on the triggering path `P_{ρ_i}` of service `i` is late at time `t_i`
(`main.tex:450`). -/
theorem waterfall_isLate_of_mem_trigger_path (I : MLAPDInstance V Time) [DecidableEq V]
    (opt : Schedule I.tree Time) (i : Fin (waterfallRun I).records.length)
    {u : V} (hu : u ∈ I.tree.pathTo (waterfallRun I).records[i].trigger.node) :
    I.IsLate (waterfallSchedule I) opt u (waterfallRun I).records[i].service.time := by
  have hrun := waterfallRun_spec I
  set ρ := (waterfallRun I).records[i].trigger
  set t := (waterfallRun I).records[i].service.time
  have hρ_act : ρ ∈ I.activeRequests (waterfallSchedule I) t := by
    rw [waterfallSchedule_eq]
    exact hrun.trigger_active i
  have hρ_sub : ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) I.tree.root t :=
    I.mem_activeSubtreeRequests_iff.mpr ⟨hρ_act, I.tree.isAncestor_root ρ.node⟩
  have hmin : I.nodeDeadline (waterfallSchedule I) I.tree.root t = (ρ.deadline : WithTop Time) := by
    apply le_antisymm
    · exact I.nodeDeadline_le_of_mem hρ_sub
    · by_contra hlt
      push Not at hlt
      rcases I.exists_earliest_of_nodeDeadline_lt hlt with ⟨γ, hγ, _, hγlt⟩
      have hγ_act : γ ∈ I.activeRequests (waterfallRun I).schedule t := by
        rw [← waterfallSchedule_eq]
        exact (I.mem_activeSubtreeRequests_iff.mp hγ).1
      have hge := hrun.active_deadline_ge i γ hγ_act
      rw [hrun.time_eq_trigger_deadline i] at hge
      exact not_lt_of_ge (WithTop.coe_le_coe.mpr hge) hγlt
  refine waterfall_isLate_of_mem_path_earliest I (waterfallSchedule I) opt
    (waterfall_root_isLate I opt i) hρ_sub hmin ?_
  rw [I.tree.subpath_root]
  exact hu

/-- Any active request at `t' ∈ (t, nos_v^t)` in `T_v^{t'}` with deadline `< nos_v^t` must have
already arrived by time `t` and been active (and unsatisfied at `t`) in `T_v^t`
(`main.tex:322, 339`). -/
private lemma waterfall_active_earlier_of_lt_nos (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {v : V} {i j : Fin (waterfallRun I).records.length}
    (hij : i < j)
    (_hj_nos : ((waterfallRun I).records[j].service.time : WithTop Time) <
      nos opt v (waterfallRun I).records[i].service.time)
    {γ : Request V Time}
    (hγ : γ ∈ I.activeSubtreeRequests (waterfallSchedule I) v
      (waterfallRun I).records[j].service.time)
    (hγ_lt : (γ.deadline : WithTop Time) < nos opt v (waterfallRun I).records[i].service.time) :
    γ ∈ I.activeSubtreeRequests (waterfallSchedule I) v
      (waterfallRun I).records[i].service.time ∧
    γ.node ∉ (waterfallRun I).records[i].service.nodes := by
  classical
  have hrun := waterfallRun_spec I
  set ti := (waterfallRun I).records[i].service.time
  set tj := (waterfallRun I).records[j].service.time
  have htitj : ti < tj := hrun.times_strictMono i j hij
  rcases I.mem_activeSubtreeRequests_iff.mp hγ with ⟨hγ_act_j, hvγ⟩
  rcases I.mem_activeRequests_iff.mp hγ_act_j with ⟨hγI, _, hγ_unsat_j⟩
  have hγ_arr : γ.arrival ≤ ti := by
    by_contra hgt
    push Not at hgt
    rcases isSatisfiedBySchedule_iff.mp (I.isFeasibleSchedule_iff.mp hopt γ hγI) with
      ⟨o, ho, hγo⟩
    rcases Request.isSatisfiedBy_iff.mp hγo with ⟨hγon, hγoa, hγod⟩
    have hvo : v ∈ o.nodes := (I.tree.isSubtree_iff.mp o.isSubtree).2 hγon hvγ
    have hnos_le : nos opt v ti ≤ (o.time : WithTop Time) :=
      nos_le_of_mem ho hvo (lt_of_lt_of_le hgt hγoa)
    exact not_lt_of_ge (hnos_le.trans (WithTop.coe_le_coe.mpr hγod)) hγ_lt
  have hγ_act_i : γ ∈ I.activeRequests (waterfallSchedule I) ti := by
    rw [I.mem_activeRequests_iff]
    exact ⟨hγI, hγ_arr, fun s hs hlt ↦ hγ_unsat_j s hs (hlt.trans htitj)⟩
  have hγ_sub_i : γ ∈ I.activeSubtreeRequests (waterfallSchedule I) v ti :=
    I.mem_activeSubtreeRequests_iff.mpr ⟨hγ_act_i, hvγ⟩
  have hγ_not_Si : γ.node ∉ (waterfallRun I).records[i].service.nodes := by
    intro hmem
    have hge_d : ti ≤ γ.deadline := by
      have hact' : γ ∈ I.activeRequests (waterfallRun I).schedule ti := by
        rwa [← waterfallSchedule_eq]
      exact hrun.active_deadline_ge i γ hact'
    have hsat_i : γ.IsSatisfiedBy (waterfallRun I).records[i].service :=
      Request.isSatisfiedBy_iff.mpr ⟨hmem, hγ_arr, hge_d⟩
    exact hγ_unsat_j (waterfallRun I).records[i].service
      ((mem_waterfallSchedule_iff I).mpr ⟨i, rfl⟩) htitj hsat_i
  exact ⟨hγ_sub_i, hγ_not_Si⟩

/-- Phase monotonicity (`main.tex:322`): if `i < j`, `t_j < nos_v^{t_i}`, and `v` is late at `t_j`,
then `v` is late at `t_i`. -/
theorem waterfall_isLate_of_later_isLate_in_phase (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {v : V} {i j : Fin (waterfallRun I).records.length}
    (hij : i < j)
    (hj_nos : ((waterfallRun I).records[j].service.time : WithTop Time) <
      nos opt v (waterfallRun I).records[i].service.time)
    (hlate_j : I.IsLate (waterfallSchedule I) opt v (waterfallRun I).records[j].service.time) :
    I.IsLate (waterfallSchedule I) opt v (waterfallRun I).records[i].service.time := by
  classical
  have hrun := waterfallRun_spec I
  have htitj := hrun.times_strictMono i j hij
  have hnos_eq : nos opt v (waterfallRun I).records[j].service.time =
      nos opt v (waterfallRun I).records[i].service.time :=
    nos_eq_of_lt_nos opt v htitj hj_nos
  rcases I.exists_earliest_of_nodeDeadline_lt (I.isLate_iff.mp hlate_j) with ⟨γ, hγ, _, hγlt⟩
  rw [hnos_eq] at hγlt
  have hγ_i := (waterfall_active_earlier_of_lt_nos I opt hopt hij hj_nos hγ hγlt).1
  rw [MLAPDInstance.isLate_iff]
  exact lt_of_le_of_lt (I.nodeDeadline_le_of_mem hγ_i) hγlt

private lemma idx_lt_of_time_lt (I : MLAPDInstance V Time)
    {i j : Fin (waterfallRun I).records.length}
    (hlt : (waterfallRun I).records[i].service.time < (waterfallRun I).records[j].service.time) :
    i < j := by
  classical
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hji
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt ((waterfallRun_spec I).times_strictMono j i hji)

/-- If `(v, i)` is late and every active request in `T_v^{t_i}` is satisfied by service `i`, then
`(v, i)` is critically overdue (`main.tex:327`). -/
theorem waterfall_isCriticallyOverdue_of_all_satisfied (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {v : V} {i : Fin (waterfallRun I).records.length}
    (hlate : I.IsLate (waterfallSchedule I) opt v (waterfallRun I).records[i].service.time)
    (hall : ∀ ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) v
      (waterfallRun I).records[i].service.time,
      ρ.node ∈ (waterfallRun I).records[i].service.nodes) :
    I.IsCriticallyOverdue (waterfallSchedule I) opt v
      (waterfallRun I).records[i].service.time := by
  classical
  rw [MLAPDInstance.isCriticallyOverdue_iff]
  refine ⟨hlate, fun s hs _ hlt hnos hlate_s ↦ ?_⟩
  rcases (mem_waterfallSchedule_iff I).mp hs with ⟨j, rfl⟩
  have hij : i < j := idx_lt_of_time_lt I hlt
  have hnos_eq := nos_eq_of_lt_nos opt v hlt hnos
  rcases I.exists_earliest_of_nodeDeadline_lt (I.isLate_iff.mp hlate_s) with ⟨γ, hγ, _, hγlt⟩
  rw [hnos_eq] at hγlt
  rcases waterfall_active_earlier_of_lt_nos I opt hopt hij hnos hγ hγlt with ⟨hγ_i, hγ_not⟩
  exact hγ_not (hall γ hγ_i)

/-- **Lemma 4.2, Part 2 (`lemma: latepaths`, `main.tex:329-331`)**: if `v` is late at service `i`
and some node `u ∈ F_v^{t_i}` added by `v`'s fall is early at `t_i`, then `v` is critically
overdue at `t_i`. -/
theorem waterfall_isCriticallyOverdue_of_early_mem_vfall (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {v u : V} {i : Fin (waterfallRun I).records.length} {res : VFallResult V Time}
    (hlate : I.IsLate (waterfallSchedule I) opt v (waterfallRun I).records[i].service.time)
    (hfm : (waterfallRun I).records[i].fallOf v = some res)
    (hu : u ∈ res.addedSet)
    (hearly : ¬ I.IsLate (waterfallSchedule I) opt u (waterfallRun I).records[i].service.time) :
    I.IsCriticallyOverdue (waterfallSchedule I) opt v
      (waterfallRun I).records[i].service.time := by
  classical
  have hspec := (waterfallRun_spec I).service_spec i
  have hv_mem : v ∈ (waterfallRun I).records[i].service.nodes := by
    by_contra hnot
    have hnone := hspec.fall_not_mem v hnot
    rw [hfm] at hnone
    cases hnone
  rcases hspec.fall_mem v hv_mem with
    ⟨res', hfm', hres_sub, _, _, _, _, _, _, _, _, hvs⟩
  rw [hfm] at hfm'
  cases hfm'
  rw [MLAPDInstance.isCriticallyOverdue_iff]
  refine ⟨hlate, fun s hs _ hlt hnos hlate_s ↦ ?_⟩
  rcases (mem_waterfallSchedule_iff I).mp hs with ⟨j, rfl⟩
  have hij : i < j := idx_lt_of_time_lt I hlt
  have hnos_eq : nos opt v (waterfallRun I).records[j].service.time =
      nos opt v (waterfallRun I).records[i].service.time :=
    nos_eq_of_lt_nos opt v hlt hnos
  rcases I.exists_earliest_of_nodeDeadline_lt (I.isLate_iff.mp hlate_s) with ⟨γ, hγ, _, hγlt⟩
  rw [hnos_eq] at hγlt
  rcases waterfall_active_earlier_of_lt_nos I opt hopt hij hnos hγ hγlt with ⟨hγ_i, hγ_not_Si⟩
  have hγ_in_vreqs : γ ∈ subtreeReqFilter I.tree v
      (sortedActiveReqs I (waterfallRun I).schedule (waterfallRun I).records[i].service.time) := by
    rw [mem_subtreeReqFilter_iff, mem_sortedActiveReqs_iff, ← waterfallSchedule_eq]
    exact I.mem_activeSubtreeRequests_iff.mp hγ_i
  have hγ_not_res : γ.node ∉ res.nodes := fun h ↦ hγ_not_Si (hres_sub h)
  rcases hvs.added_witness u hu with ⟨β, hβ_in, huβ, hβ_lt⟩
  have hβ_lt_γ : β.deadline < γ.deadline := hβ_lt γ hγ_in_vreqs hγ_not_res
  have hβ_act : β ∈ I.activeRequests (waterfallSchedule I)
      (waterfallRun I).records[i].service.time := by
    rw [waterfallSchedule_eq]
    exact (mem_sortedActiveReqs_iff I _ _).mp ((mem_subtreeReqFilter_iff I.tree).mp hβ_in).1
  have hβ_sub_u : β ∈ I.activeSubtreeRequests (waterfallSchedule I) u
      (waterfallRun I).records[i].service.time :=
    I.mem_activeSubtreeRequests_iff.mpr ⟨hβ_act, huβ⟩
  have hvu : I.tree.IsAncestor v u := (I.tree.isProperAncestor_iff.mp (hvs.added_proper u hu)).1
  have hu_late : I.IsLate (waterfallSchedule I) opt u (waterfallRun I).records[i].service.time := by
    rw [MLAPDInstance.isLate_iff]
    calc I.nodeDeadline (waterfallSchedule I) u (waterfallRun I).records[i].service.time
        ≤ (β.deadline : WithTop Time) := I.nodeDeadline_le_of_mem hβ_sub_u
      _ < (γ.deadline : WithTop Time) := WithTop.coe_lt_coe.mpr hβ_lt_γ
      _ < nos opt v (waterfallRun I).records[i].service.time := hγlt
      _ ≤ nos opt u (waterfallRun I).records[i].service.time :=
        nos_le_of_isAncestor opt hvu _
  exact hearly hu_late

end PhaseAndLatePaths

/-! ### Lemma 4.3: Direct Investment Bounds (`main.tex:347-349`) -/

section DirectInvestmentBounds

variable {V Time : Type*} [Fintype V] [LinearOrder Time]

private lemma sum_filter_idx_eq (I : MLAPDInstance V Time)
    (i : Fin (waterfallRun I).records.length) (f : V → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = i), f p.node) =
      ∑ v ∈ (waterfallRun I).records[i].service.nodes, f v := by
  classical
  refine Finset.sum_nbij' (fun p ↦ p.node)
    (fun v ↦ if hv : v ∈ (waterfallRun I).records[i].service.nodes then ⟨i, v, hv⟩
      else ⟨i, I.tree.root,
        (I.tree.isSubtree_iff.mp (waterfallRun I).records[i].service.isSubtree).1⟩)
    (fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2]; exact p.mem)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hv' : v ∈ (waterfallRun I).records[i.1].service.nodes := hv
      simp [hv'])
    (fun p hp ↦ by
      have hi : p.idx = i := (Finset.mem_filter.mp hp).2
      have hmem : p.node ∈ (waterfallRun I).records[i].service.nodes := hi ▸ p.mem
      simp only [hmem, ↓reduceDIte]
      exact WaterfallPair.ext hi.symm rfl)
    (fun v hv ↦ by
      have hv' : v ∈ (waterfallRun I).records[i.1].service.nodes := hv
      simp [hv'])
    (fun _ _ ↦ rfl)

private lemma waterfall_directInvOut_eq (I : MLAPDInstance V Time)
    (p : WaterfallPair I) {res : VFallResult V Time}
    (hfm : (waterfallRun I).records[p.idx].fallOf p.node = some res) :
    ∑ q : WaterfallPair I, waterfallDirectInv I p q =
      (∑ u ∈ res.addedSet, res.directAdded u) +
      (∑ u ∈ res.overflowNodes, res.overflowAmt u) := by
  classical
  have hrun := waterfallRun_spec I
  have hspec := hrun.service_spec p.idx
  rcases hspec.fall_mem p.node p.mem with
    ⟨res', hfm', hres_sub, _, _, _, _, _, _, _, _, hvs⟩
  rw [hfm] at hfm'
  cases hfm'
  simp_rw [waterfallDirectInv_eq]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := WaterfallPair.node) (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ u : V,
        (∑ q ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun q ↦ q.node = u),
          if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) =
        res.directAdded u := by
      intro u
      by_cases hu : u ∈ res.addedSet
      · let q₀ : WaterfallPair I :=
          ⟨p.idx, u, hres_sub (hvs.nodes_eq ▸ Finset.mem_union_right _ hu)⟩
        rw [Finset.sum_eq_single q₀]
        · simp only [q₀, ↓reduceIte, waterfallDirectAdded_eq, hfm]
        · intro q hq hne
          have hidx_ne : p.idx ≠ q.idx := fun heq ↦
            hne (WaterfallPair.ext heq.symm (Finset.mem_filter.mp hq).2)
          simp [hidx_ne]
        · intro hnot; exact absurd (by simp [q₀]) hnot
      · rw [hvs.directAdded_zero_of_not_mem u hu]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        split_ifs
        · rw [waterfallDirectAdded_eq, hfm]
          dsimp only
          rw [(Finset.mem_filter.mp hq).2, hvs.directAdded_zero_of_not_mem u hu]
        · rfl
    simp_rw [hinner]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
      hvs.directAdded_zero_of_not_mem u hu
  · rw [← Finset.sum_fiberwise_of_maps_to (g := WaterfallPair.node) (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ u : V,
        (∑ q ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun q ↦ q.node = u),
          if waterfallNextInclFrom I p.idx q.node = some q.idx then
            waterfallOverflowAmt I p.idx p.node q.node else 0) =
        res.overflowAmt u := by
      intro u
      by_cases hpos : 0 < res.overflowAmt u
      · have hpos' : 0 < waterfallOverflowAmt I p.idx p.node u := by
          rw [waterfallOverflowAmt_eq, hfm]; exact hpos
        rcases exists_nextInclFrom_of_overflowAmt_pos I p.mem hpos' with ⟨j, hj⟩
        let q₀ : WaterfallPair I :=
          ⟨j, u, ((waterfallNextInclFrom_eq_some_iff I p.idx j u).mp hj).2.1⟩
        rw [Finset.sum_eq_single q₀]
        · simp only [q₀, hj, ↓reduceIte, waterfallOverflowAmt_eq, hfm]
        · intro q hq hne
          have hqn := (Finset.mem_filter.mp hq).2
          have hidx_ne : j ≠ q.idx := fun heq ↦ hne (WaterfallPair.ext heq.symm hqn)
          rw [hqn, hj]
          simp [Option.some.injEq, hidx_ne]
        · intro hnot; exact absurd (by simp [q₀]) hnot
      · have h0 : res.overflowAmt u = 0 :=
          le_antisymm (not_lt.mp hpos) (hvs.overflowAmt_nonneg u)
        rw [h0]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        split_ifs
        · rw [waterfallOverflowAmt_eq, hfm]
          dsimp only
          rw [(Finset.mem_filter.mp hq).2, h0]
        · rfl
    simp_rw [hinner]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
      hvs.overflowAmt_zero_of_not_mem u hu

/-- **Lemma 4.3, Part 1a (`lemma: direct`, `main.tex:347-349`)**: the total direct investment made
by any pair `p = (v, i)` is at most `c(v)`. -/
theorem waterfall_directInvOut_le (I : MLAPDInstance V Time) (p : WaterfallPair I) :
    ∑ q : WaterfallPair I, waterfallDirectInv I p q ≤ I.tree.cost p.node := by
  classical
  rcases ((waterfallRun_spec I).service_spec p.idx).fall_mem p.node p.mem with
    ⟨res, hfm, _, _, _, _, _, _, _, _, _, hvs⟩
  rw [waterfall_directInvOut_eq I p hfm]
  cases hovf : res.overflowReq with
  | none =>
    rw [(hvs.none_spec hovf).1, Finset.sum_empty, add_zero]
    linarith [hvs.budget_added, hvs.remBudget_nonneg]
  | some ρ =>
    rw [(hvs.some_spec ρ hovf).2.2.2.1, hvs.budget_added]

/-- **Lemma 4.3, Part 1b (`lemma: direct`, `main.tex:347-349`)**: if the total direct investment
made by `p = (v, i)` is strictly less than `c(v)`, then `F_v^{t_i}` satisfied all active requests
in `T_v^{t_i}`. -/
theorem waterfall_directInvOut_lt_imp_all_satisfied (I : MLAPDInstance V Time)
    {p : WaterfallPair I}
    (hlt : ∑ q : WaterfallPair I, waterfallDirectInv I p q < I.tree.cost p.node) :
    ∀ ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) p.node p.time,
      ρ.node ∈ (waterfallRun I).records[p.idx].service.nodes := by
  classical
  rcases ((waterfallRun_spec I).service_spec p.idx).fall_mem p.node p.mem with
    ⟨res, hfm, hres_sub, _, _, _, _, _, _, _, _, hvs⟩
  rw [waterfall_directInvOut_eq I p hfm] at hlt
  cases hovf : res.overflowReq with
  | some ρ =>
    rw [(hvs.some_spec ρ hovf).2.2.2.1, hvs.budget_added] at hlt
    exact absurd hlt (lt_irrefl _)
  | none =>
    intro ρ hρ
    rw [WaterfallPair.time_eq] at hρ
    have hρ_in : ρ ∈ subtreeReqFilter I.tree p.node
        (sortedActiveReqs I (waterfallRun I).schedule
          (waterfallRun I).records[p.idx].service.time) := by
      rw [mem_subtreeReqFilter_iff, mem_sortedActiveReqs_iff, ← waterfallSchedule_eq]
      exact I.mem_activeSubtreeRequests_iff.mp hρ
    exact hres_sub ((hvs.none_spec hovf).2.2 ρ hρ_in)

/-- Exact telescoping identity for the total direct investment into any pair `q = (u, j)`. -/
private lemma waterfall_directInvIn_eq (I : MLAPDInstance V Time) (q : WaterfallPair I) :
    ∑ p : WaterfallPair I, waterfallDirectInv I p q =
      (I.tree.cost q.node - (waterfallRun I).priceBefore q.idx q.node) +
        sumDirectAdded (waterfallRun I).records[q.idx].fallOf
          (waterfallRun I).records[q.idx].service.nodes q.node +
        sumOverflowAmt (waterfallRun I).records[q.idx].fallOf
          (waterfallRun I).records[q.idx].service.nodes q.node := by
  classical
  have hrun := waterfallRun_spec I
  set st := waterfallRun I
  set j := q.idx
  set u := q.node
  have hfib : ∑ p : WaterfallPair I, waterfallDirectInv I p q =
      ∑ m : Fin st.records.length,
        ∑ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = m),
          waterfallDirectInv I p q := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hfib]
  have hinner : ∀ m : Fin st.records.length,
      (∑ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = m),
        waterfallDirectInv I p q) =
      (if m = j then sumDirectAdded st.records[m].fallOf st.records[m].service.nodes u else 0) +
      (if waterfallNextInclFrom I m u = some j then
        sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u else 0) := by
    intro m
    simp_rw [waterfallDirectInv_eq]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte]
        have hcongr : ∀ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = j),
            (if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) =
            (match st.records[j].fallOf p.node with | some r => r.directAdded u | none => 0) := by
          intro p hp
          have hpj : p.idx = j := (Finset.mem_filter.mp hp).2
          have hpq : p.idx = q.idx := hpj
          simp only [hpq, ↓reduceIte, waterfallDirectAdded_eq]
          rfl
        rw [Finset.sum_congr rfl hcongr, sum_filter_idx_eq I j
          (fun v ↦ match st.records[j].fallOf v with | some r => r.directAdded u | none => 0),
          sumDirectAdded_eq]; rfl
      · simp only [hmj, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpm : p.idx = m := (Finset.mem_filter.mp hp).2
        have hne : p.idx ≠ q.idx := hpm.symm ▸ hmj
        simp only [hne, ↓reduceIte]
    · by_cases hnext : waterfallNextInclFrom I m u = some j
      · simp only [hnext, ↓reduceIte]
        have hcongr : ∀ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = m),
            (if waterfallNextInclFrom I p.idx q.node = some q.idx then
              waterfallOverflowAmt I p.idx p.node q.node else 0) =
            (match st.records[m].fallOf p.node with | some r => r.overflowAmt u | none => 0) := by
          intro p hp
          have hpm : p.idx = m := (Finset.mem_filter.mp hp).2
          have hpn : waterfallNextInclFrom I p.idx q.node = some q.idx := hpm.symm ▸ hnext
          simp only [hpn, ↓reduceIte, waterfallOverflowAmt_eq]
          rw [hpm]
          rfl
        rw [Finset.sum_congr rfl hcongr, sum_filter_idx_eq I m
          (fun v ↦ match st.records[m].fallOf v with | some r => r.overflowAmt u | none => 0),
          sumOverflowAmt_eq]
        rfl
      · simp only [hnext, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpm : p.idx = m := (Finset.mem_filter.mp hp).2
        have hne : waterfallNextInclFrom I p.idx q.node ≠ some q.idx := hpm.symm ▸ hnext
        simp only [hne, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hsum_add : (∑ m : Fin st.records.length,
      if m = j then sumDirectAdded st.records[m].fallOf st.records[m].service.nodes u else 0) =
      sumDirectAdded st.records[j].fallOf st.records[j].service.nodes u := by
    simp
  rw [hsum_add]
  have hnext_j : waterfallNextInclFrom I j u = some j := by
    rw [waterfallNextInclFrom_eq_some_iff]
    exact ⟨le_rfl, q.mem, fun m hjm hmj ↦ absurd (lt_of_le_of_lt hjm hmj) (lt_irrefl _)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [hnext_j, ↓reduceIte]
  -- Telescoping lemma over a contiguous interval `[k₀, j)` where `u ∉ S_m`:
  have htelescope : ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ j.1),
      st.priceBefore ⟨k₀, lt_of_le_of_lt hk₀ j.2⟩ u = I.tree.cost u →
      (∀ m : Fin st.records.length, k₀ ≤ m.1 → m < j → u ∉ st.records[m].service.nodes) →
      (∀ m : Fin st.records.length, m ≠ j →
        (waterfallNextInclFrom I m u = some j ↔ k₀ ≤ m.1 ∧ m < j)) →
      (∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).erase j,
        if waterfallNextInclFrom I m u = some j then
          sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u else 0) =
      I.tree.cost u - st.priceBefore j u := by
    intro k₀ hk₀ hstart hnotmem hiff
    have hstep : ∀ (t : ℕ) (ht : k₀ ≤ t) (htj : t ≤ j.1),
        st.priceBefore ⟨t, lt_of_le_of_lt htj j.2⟩ u +
          ∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).filter
            (fun m ↦ k₀ ≤ m.1 ∧ m.1 < t),
            sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u =
        I.tree.cost u := by
      intro t
      induction t with
      | zero =>
        intro ht htj
        have hk0 : k₀ = 0 := by omega
        subst hk0
        have hemp : ((Finset.univ : Finset (Fin st.records.length)).filter
            (fun m ↦ 0 ≤ m.1 ∧ m.1 < 0)) = ∅ := by
          ext m; simp
        rw [hemp, Finset.sum_empty, add_zero]
        exact hstart
      | succ t ih =>
        intro ht htj
        by_cases hkt : k₀ = t + 1
        · subst hkt
          have hemp : ((Finset.univ : Finset (Fin st.records.length)).filter
              (fun m ↦ t + 1 ≤ m.1 ∧ m.1 < t + 1)) = ∅ := by
            ext m; simp
          rw [hemp, Finset.sum_empty, add_zero]
          exact hstart
        · have hk_le_t : k₀ ≤ t := by omega
          have ht_lt_j : t < j.1 := by omega
          have ht_len : t < st.records.length := ht_lt_j.trans j.2
          let mt : Fin st.records.length := ⟨t, ht_len⟩
          have hfilt_eq :
              (Finset.univ : Finset (Fin st.records.length)).filter
                (fun m ↦ k₀ ≤ m.1 ∧ m.1 < t + 1) =
              insert mt ((Finset.univ : Finset (Fin st.records.length)).filter
                (fun m ↦ k₀ ≤ m.1 ∧ m.1 < t)) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, mt]
            omega
          have hmt_not : mt ∉ (Finset.univ : Finset (Fin st.records.length)).filter
              (fun m ↦ k₀ ≤ m.1 ∧ m.1 < t) := by
            simp [mt]
          rw [hfilt_eq, Finset.sum_insert hmt_not]
          have hpb_succ : st.priceBefore ⟨t + 1, lt_of_le_of_lt htj j.2⟩ u =
              st.records[mt].priceOut u := by
            rw [st.priceBefore_of_pos (Nat.succ_pos t)]
            rfl
          have hnot_mt : u ∉ st.records[mt].service.nodes :=
            hnotmem mt hk_le_t (Fin.mk_lt_mk.mpr ht_lt_j)
          have hacct := (hrun.service_spec mt).acct_not_mem u hnot_mt
          have hih := ih hk_le_t ht_lt_j.le
          rw [hpb_succ]
          linarith [hacct.1, hih]
    have hfin := hstep j.1 hk₀ le_rfl
    have hsum_eq : (∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).erase j,
        if waterfallNextInclFrom I m u = some j then
          sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u else 0) =
        ∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).filter
          (fun m ↦ k₀ ≤ m.1 ∧ m.1 < j.1),
          sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hmj, hmnext⟩
        have h := (hiff m hmj).mp hmnext
        exact ⟨h.1, h.2⟩
      · rintro ⟨hk, hlt⟩
        have hmj : m ≠ j := Fin.ne_of_lt hlt
        exact ⟨hmj, (hiff m hmj).mpr ⟨hk, hlt⟩⟩
    rw [hsum_eq]
    have hfin' : st.priceBefore j u +
        ∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).filter
          (fun m ↦ k₀ ≤ m.1 ∧ m.1 < j.1),
          sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u = I.tree.cost u := by
      simpa using hfin
    linarith
  set S_prev := (Finset.univ : Finset (Fin st.records.length)).filter
    (fun m ↦ m < j ∧ u ∈ st.records[m].service.nodes)
  have hprev_sum : (∑ m ∈ (Finset.univ : Finset (Fin st.records.length)).erase j,
      if waterfallNextInclFrom I m u = some j then
        sumOverflowAmt st.records[m].fallOf st.records[m].service.nodes u else 0) =
      I.tree.cost u - st.priceBefore j u := by
    by_cases hne : S_prev.Nonempty
    · let m₀ := S_prev.max' hne
      have hm₀_mem : m₀ ∈ S_prev := Finset.max'_mem S_prev hne
      simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hm₀_mem
      have hm₀_lt : m₀ < j := hm₀_mem.1
      have hu_m₀ : u ∈ st.records[m₀].service.nodes := hm₀_mem.2
      have hnot_after : ∀ m : Fin st.records.length,
          m₀.1 + 1 ≤ m.1 → m < j → u ∉ st.records[m].service.nodes := by
        intro m hm1 hmj hum
        have hmS : m ∈ S_prev := by
          simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hmj, hum⟩
        have hle := Finset.le_max' S_prev m hmS
        exact not_le_of_gt (show m₀ < m by exact Fin.mk_lt_mk.mpr (by omega)) hle
      refine htelescope (m₀.1 + 1) (Nat.succ_le_of_lt hm₀_lt) ?_ hnot_after ?_
      · rw [st.priceBefore_of_pos (Nat.succ_pos m₀.1)]
        exact (hrun.service_spec m₀).price_eq_cost_of_mem u hu_m₀
      · intro m hmj
        rw [waterfallNextInclFrom_eq_some_iff]
        constructor
        · rintro ⟨hmle, _, hmin⟩
          have hmlt : m < j := lt_of_le_of_ne hmle hmj
          refine ⟨?_, hmlt⟩
          by_contra hlt'
          push Not at hlt'
          have hm_le_m0 : m ≤ m₀ := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt')
          exact hmin m₀ hm_le_m0 hm₀_lt hu_m₀
        · rintro ⟨hm1, hmlt⟩
          refine ⟨hmlt.le, q.mem, fun l hml hlj ↦ hnot_after l (le_trans hm1 hml) hlj⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hnot_any : ∀ m : Fin st.records.length, m < j → u ∉ st.records[m].service.nodes := by
        intro m hmj hum
        have hmS : m ∈ S_prev := by
          simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hmj, hum⟩
        rw [hne] at hmS
        exact Finset.notMem_empty _ hmS
      refine htelescope 0 (Nat.zero_le _) ?_ (fun m _ hmj ↦ hnot_any m hmj) ?_
      · rw [st.priceBefore_zero rfl, waterfallInitPrice_apply]
      · intro m hmj
        rw [waterfallNextInclFrom_eq_some_iff]
        constructor
        · rintro ⟨hmle, _, _⟩
          exact ⟨Nat.zero_le _, lt_of_le_of_ne hmle hmj⟩
        · rintro ⟨_, hmlt⟩
          exact ⟨hmlt.le, q.mem, fun l _ hlj ↦ hnot_any l hlj⟩
  linarith

/-- **Lemma 4.3, Part 2a (`lemma: direct`, `main.tex:347-349`)**: the total direct investment made
into any pair `q = (u, j)` is at most `c(u)`. -/
theorem waterfall_directInvIn_le (I : MLAPDInstance V Time) (q : WaterfallPair I) :
    ∑ p : WaterfallPair I, waterfallDirectInv I p q ≤ I.tree.cost q.node := by
  classical
  have hrun := waterfallRun_spec I
  have hspec := hrun.service_spec q.idx
  rw [waterfall_directInvIn_eq I q]
  by_cases hu : q.node ∈ I.tree.pathTo (waterfallRun I).records[q.idx].trigger.node
  · rcases hspec.acct_init q.node hu with ⟨_, hda0, hovf0⟩
    have hpos := hrun.priceBefore_pos q.idx q.node
    linarith
  · rcases hspec.acct_added q.node q.mem hu with ⟨_, hsum⟩
    linarith

/-- **Lemma 4.3, Part 2b (`lemma: direct`, `main.tex:347-349`)**: the total direct investment into
a pair `q = (u, j)` is strictly less than `c(u)` if and only if `u` lies on the path `P_{ρ_j}`
to the triggering request of service `j`. -/
theorem waterfall_directInvIn_lt_iff (I : MLAPDInstance V Time) [DecidableEq V]
    (q : WaterfallPair I) :
    ∑ p : WaterfallPair I, waterfallDirectInv I p q < I.tree.cost q.node ↔
      q.node ∈ I.tree.pathTo (waterfallRun I).records[q.idx].trigger.node := by
  have hrun := waterfallRun_spec I
  have hspec := hrun.service_spec q.idx
  rw [waterfall_directInvIn_eq I q]
  by_cases hu : q.node ∈ I.tree.pathTo (waterfallRun I).records[q.idx].trigger.node
  · rcases hspec.acct_init q.node hu with ⟨_, hda0, hovf0⟩
    have hpos := hrun.priceBefore_pos q.idx q.node
    simp only [hu, iff_true]
    linarith
  · rcases hspec.acct_added q.node q.mem hu with ⟨_, hsum⟩
    simp only [hu, iff_false]
    linarith

end DirectInvestmentBounds

/-! ### Lemmas 4.4 and 4.5: Bounds on `I(v, t)` and `IM(v, t)` (`main.tex:367-410`) -/

section TotalInvestmentBounds

variable {V Time : Type*} [Fintype V] [LinearOrder Time]

/-- **Lemma 4.4 (`lemma: investedin`, `main.tex:367-369`)**: for any service-node pair `q = (v, t)`,
the total investment into `q` satisfies `I(v, t) ≤ L_v · c(v)`. -/
theorem waterfall_totalInvestedIn_le (I : MLAPDInstance V Time) (q : WaterfallPair I) :
    waterfallTotalInvestedIn I q ≤ (I.tree.level q.node : ℝ) * I.tree.cost q.node := by
  suffices H : ∀ (L : ℕ) (q : WaterfallPair I),
      I.tree.level q.node ≤ L →
      waterfallTotalInvestedIn I q ≤ (I.tree.level q.node : ℝ) * I.tree.cost q.node from
    H (I.tree.level q.node) q le_rfl
  intro L
  induction L with
  | zero =>
    intro q hL
    have := I.tree.one_le_level q.node
    omega
  | succ L ih =>
    intro q hL
    rw [waterfallTotalInvestedIn_eq I q]
    have hsum_le : ∑ w : WaterfallPair I,
        (waterfallTotalInvestedIn I w / I.tree.cost w.node) * waterfallDirectInv I w q ≤
        ((I.tree.level q.node - 1 : ℕ) : ℝ) * I.tree.cost q.node := by
      calc ∑ w : WaterfallPair I,
            (waterfallTotalInvestedIn I w / I.tree.cost w.node) * waterfallDirectInv I w q
          ≤ ∑ w : WaterfallPair I,
              ((I.tree.level q.node - 1 : ℕ) : ℝ) * waterfallDirectInv I w q := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            by_cases hlt : I.tree.level w.node < I.tree.level q.node
            · have hdiv : waterfallTotalInvestedIn I w / I.tree.cost w.node ≤
                  (I.tree.level w.node : ℝ) :=
                (div_le_iff₀ (I.tree.cost_pos w.node)).mpr (ih w (by omega))
              have hlev : (I.tree.level w.node : ℝ) ≤ ((I.tree.level q.node - 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_sub_one_of_lt hlt
              exact mul_le_mul_of_nonneg_right (hdiv.trans hlev)
                (waterfallDirectInv_nonneg I w q)
            · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero, mul_zero]
        _ = ((I.tree.level q.node - 1 : ℕ) : ℝ) *
              ∑ w : WaterfallPair I, waterfallDirectInv I w q := (Finset.mul_sum _ _ _).symm
        _ ≤ ((I.tree.level q.node - 1 : ℕ) : ℝ) * I.tree.cost q.node :=
            mul_le_mul_of_nonneg_left (waterfall_directInvIn_le I q) (Nat.cast_nonneg _)
    have hcast : ((I.tree.level q.node - 1 : ℕ) : ℝ) + 1 = (I.tree.level q.node : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (I.tree.one_le_level q.node)
    nlinarith [I.tree.cost_pos q.node]

/-- **Lemma 4.5 (`lemma: investmentmade`, `main.tex:390-392`)**: for any service-node pair
`p = (v, t)`, the total investment made by `p` to proper descendants satisfies
`IM(v, t) ≤ (D - L_v) · c(v)`. -/
theorem waterfall_totalInvestmentMade_le (I : MLAPDInstance V Time) (p : WaterfallPair I) :
    waterfallTotalInvestmentMade I p ≤
      ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) * I.tree.cost p.node := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d →
      waterfallTotalInvestmentMade I p ≤
        ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) * I.tree.cost p.node from
    H (I.tree.depth - I.tree.level p.node) p le_rfl
  intro d
  induction d with
  | zero =>
    intro p hd
    rw [waterfallTotalInvestmentMade_eq I p]
    have h0 : ∑ u : WaterfallPair I,
        (waterfallDirectInv I p u +
          (waterfallDirectInv I p u / I.tree.cost u.node) *
            waterfallTotalInvestmentMade I u) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hnot : ¬ I.tree.level p.node < I.tree.level u.node := by
        have := I.tree.level_le_depth p.node; have := I.tree.level_le_depth u.node; omega
      rw [waterfallDirectInv_eq_zero_of_not_level_lt I hnot]; simp
    rw [h0]
    exact mul_nonneg (Nat.cast_nonneg _) (I.tree.cost_pos p.node).le
  | succ d ih =>
    intro p hd
    rw [waterfallTotalInvestmentMade_eq I p]
    calc ∑ u : WaterfallPair I,
          (waterfallDirectInv I p u +
            (waterfallDirectInv I p u / I.tree.cost u.node) *
              waterfallTotalInvestmentMade I u)
        ≤ ∑ u : WaterfallPair I,
            ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) * waterfallDirectInv I p u := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hlt : I.tree.level p.node < I.tree.level u.node
          · have hih := ih u (by have := I.tree.level_le_depth u.node; omega)
            have h1 : (waterfallDirectInv I p u / I.tree.cost u.node) *
                waterfallTotalInvestmentMade I u ≤
                ((I.tree.depth - I.tree.level u.node : ℕ) : ℝ) * waterfallDirectInv I p u := by
              calc (waterfallDirectInv I p u / I.tree.cost u.node) *
                    waterfallTotalInvestmentMade I u
                  ≤ (waterfallDirectInv I p u / I.tree.cost u.node) *
                      (((I.tree.depth - I.tree.level u.node : ℕ) : ℝ) * I.tree.cost u.node) :=
                    mul_le_mul_of_nonneg_left hih
                      (div_nonneg (waterfallDirectInv_nonneg I p u) (I.tree.cost_pos u.node).le)
                _ = ((I.tree.depth - I.tree.level u.node : ℕ) : ℝ) *
                      ((waterfallDirectInv I p u / I.tree.cost u.node) * I.tree.cost u.node) := by
                    ring
                _ = ((I.tree.depth - I.tree.level u.node : ℕ) : ℝ) * waterfallDirectInv I p u := by
                    rw [div_mul_cancel₀ _ (I.tree.cost_pos u.node).ne']
            have hlev : ((I.tree.depth - I.tree.level u.node : ℕ) : ℝ) + 1 ≤
                ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) := by
              have := I.tree.level_le_depth u.node
              exact_mod_cast (show (I.tree.depth - I.tree.level u.node) + 1 ≤
                I.tree.depth - I.tree.level p.node by omega)
            have h2 := mul_le_mul_of_nonneg_right hlev (waterfallDirectInv_nonneg I p u)
            linarith
          · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt]; simp
      _ = ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) *
            ∑ u : WaterfallPair I, waterfallDirectInv I p u := (Finset.mul_sum _ _ _).symm
      _ ≤ ((I.tree.depth - I.tree.level p.node : ℕ) : ℝ) * I.tree.cost p.node :=
          mul_le_mul_of_nonneg_left (waterfall_directInvOut_le I p) (Nat.cast_nonneg _)

end TotalInvestmentBounds

/-! ### Direct-Target Lateness, Repaired Lemma 4.6, Lemma 4.7, and Theorem 4.1 -/

section ChargingAndMainTheorem

variable {V Time : Type*} [Fintype V] [LinearOrder Time]

private lemma record_time_eq (I : MLAPDInstance V Time)
    {i j : Fin (waterfallRun I).records.length} (h : i = j) :
    (waterfallRun I).records[i].service.time = (waterfallRun I).records[j].service.time :=
  congrArg (fun idx : Fin (waterfallRun I).records.length ↦
    (waterfallRun I).records[idx].service.time) h

/-- Subcase 2b of direct-target lateness: future-time overflow (`p.idx < q.idx`). -/
private lemma waterfall_isLate_of_future_overflow (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {p q : WaterfallPair I} {res : VFallResult V Time} {ρ : Request V Time}
    {l : Fin (waterfallRun I).records.length}
    (hres_sub : res.nodes ⊆ (waterfallRun I).records[p.idx].service.nodes)
    (hρ_prefix : ∀ γ ∈ subtreeReqFilter I.tree p.node
      (sortedActiveReqs I (waterfallRun I).schedule (waterfallRun I).records[p.idx].service.time),
      γ.deadline < ρ.deadline → γ.node ∈ res.nodes)
    (hρ_act_p : ρ ∈ I.activeRequests (waterfallSchedule I)
      (waterfallRun I).records[p.idx].service.time)
    (hpw_anc : I.tree.IsAncestor p.node q.node)
    (hwρ_anc : I.tree.IsAncestor q.node ρ.node)
    (hpl : p.idx < l) (hv_l : p.node ∈ (waterfallRun I).records[l].service.nodes)
    (hl_nos : ((waterfallRun I).records[l].service.time : WithTop Time) <
      nos opt p.node (waterfallRun I).records[p.idx].service.time)
    (hlate_l : I.IsLate (waterfallSchedule I) opt p.node (waterfallRun I).records[l].service.time)
    (hpq_lt : p.idx < q.idx)
    (hq_min : ∀ m : Fin (waterfallRun I).records.length,
      p.idx ≤ m → m < q.idx → q.node ∉ (waterfallRun I).records[m].service.nodes) :
    I.IsLate (waterfallSchedule I) opt q.node (waterfallRun I).records[q.idx].service.time := by
  classical
  have hrun := waterfallRun_spec I
  set Sv := (Finset.univ : Finset (Fin (waterfallRun I).records.length)).filter
    (fun m ↦ p.idx < m ∧ p.node ∈ (waterfallRun I).records[m].service.nodes)
  have hl_Sv : l ∈ Sv := by
    simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpl, hv_l⟩
  have hSv_ne : Sv.Nonempty := ⟨l, hl_Sv⟩
  let k := Sv.min' hSv_ne
  have hk_mem : k ∈ Sv := Finset.min'_mem Sv hSv_ne
  simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
  have hpk : p.idx < k := hk_mem.1
  have hv_k : p.node ∈ (waterfallRun I).records[k].service.nodes := hk_mem.2
  have hkl : k ≤ l := Finset.min'_le Sv l hl_Sv
  have hkq : k ≤ q.idx := by
    have hq_in_Sv : q.idx ∈ Sv := by
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpq_lt,
        (I.tree.isSubtree_iff.mp (waterfallRun I).records[q.idx].service.isSubtree).2
          q.mem hpw_anc⟩
    exact Finset.min'_le Sv q.idx hq_in_Sv
  have hk_nos : ((waterfallRun I).records[k].service.time : WithTop Time) <
      nos opt p.node (waterfallRun I).records[p.idx].service.time := by
    rcases eq_or_lt_of_le hkl with hkle | hkl'
    · rw [record_time_eq I hkle]; exact hl_nos
    · exact lt_trans (WithTop.coe_lt_coe.mpr (hrun.times_strictMono k l hkl')) hl_nos
  have hlate_k : I.IsLate (waterfallSchedule I) opt p.node
      (waterfallRun I).records[k].service.time := by
    rcases eq_or_lt_of_le hkl with hkle | hkl'
    · rw [record_time_eq I hkle]; exact hlate_l
    · have hnos_k : nos opt p.node (waterfallRun I).records[k].service.time =
          nos opt p.node (waterfallRun I).records[p.idx].service.time :=
        nos_eq_of_lt_nos opt p.node (hrun.times_strictMono p.idx k hpk) hk_nos
      exact waterfall_isLate_of_later_isLate_in_phase I opt hopt hkl'
        (hnos_k ▸ hl_nos) hlate_l
  have hq_not_Sp : q.node ∉ (waterfallRun I).records[p.idx].service.nodes :=
    hq_min p.idx le_rfl hpq_lt
  have hρ_sub_k : ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) p.node
      (waterfallRun I).records[k].service.time := by
    rw [I.mem_activeSubtreeRequests_iff]
    refine ⟨?_, I.tree.isAncestor_trans hpw_anc hwρ_anc⟩
    rw [I.mem_activeRequests_iff]
    rcases I.mem_activeRequests_iff.mp hρ_act_p with ⟨hρI, hρ_arr, hρ_unsat_p⟩
    refine ⟨hρI, hρ_arr.trans (hrun.times_strictMono p.idx k hpk).le, ?_⟩
    intro s hs hlt_k hsat
    rcases (mem_waterfallSchedule_iff I).mp hs with ⟨m, rfl⟩
    have hmk : m < k := idx_lt_of_time_lt I hlt_k
    rcases lt_trichotomy m p.idx with hmp | rfl | hpm
    · exact hρ_unsat_p _ ((mem_waterfallSchedule_iff I).mpr ⟨m, rfl⟩)
        (hrun.times_strictMono m p.idx hmp) hsat
    · have hq_in_Sp : q.node ∈ (waterfallRun I).records[p.idx].service.nodes :=
        (I.tree.isSubtree_iff.mp (waterfallRun I).records[p.idx].service.isSubtree).2
          (Request.isSatisfiedBy_iff.mp hsat).1 hwρ_anc
      exact hq_not_Sp hq_in_Sp
    · have hv_m : p.node ∈ (waterfallRun I).records[m].service.nodes :=
        (I.tree.isSubtree_iff.mp (waterfallRun I).records[m].service.isSubtree).2
          (Request.isSatisfiedBy_iff.mp hsat).1 (I.tree.isAncestor_trans hpw_anc hwρ_anc)
      have hm_in_Sv : m ∈ Sv := by
        simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpm, hv_m⟩
      exact not_le_of_gt hmk (Finset.min'_le Sv m hm_in_Sv)
  have hρ_min_k : I.nodeDeadline (waterfallSchedule I) p.node
      (waterfallRun I).records[k].service.time = (ρ.deadline : WithTop Time) := by
    have hnos_k : nos opt p.node (waterfallRun I).records[k].service.time =
        nos opt p.node (waterfallRun I).records[p.idx].service.time :=
      nos_eq_of_lt_nos opt p.node (hrun.times_strictMono p.idx k hpk) hk_nos
    rcases I.exists_earliest_of_nodeDeadline_lt (I.isLate_iff.mp hlate_k) with
      ⟨γ, hγ, hγ_min, hγ_lt⟩
    rw [hnos_k] at hγ_lt
    rcases waterfall_active_earlier_of_lt_nos I opt hopt hpk hk_nos hγ hγ_lt with
      ⟨hγ_p, hγ_not_Sp⟩
    have hγ_in_vreqs : γ ∈ subtreeReqFilter I.tree p.node
        (sortedActiveReqs I (waterfallRun I).schedule
          (waterfallRun I).records[p.idx].service.time) := by
      rw [mem_subtreeReqFilter_iff, mem_sortedActiveReqs_iff, ← waterfallSchedule_eq]
      exact I.mem_activeSubtreeRequests_iff.mp hγ_p
    have hρ_le_γ : ρ.deadline ≤ γ.deadline := by
      by_contra hlt_γ
      push Not at hlt_γ
      exact hγ_not_Sp (hres_sub (hρ_prefix γ hγ_in_vreqs hlt_γ))
    have hγ_le_ρ : γ.deadline ≤ ρ.deadline := by
      have hle := I.nodeDeadline_le_of_mem hρ_sub_k
      rw [hγ_min] at hle
      exact WithTop.coe_le_coe.mp hle
    rw [hγ_min, le_antisymm hγ_le_ρ hρ_le_γ]
  have hρ_in_Sk : ρ.node ∈ (waterfallRun I).records[k].service.nodes := by
    have hspec_k := hrun.service_spec k
    by_cases hv_trig : p.node ∈ I.tree.pathTo (waterfallRun I).records[k].trigger.node
    · set ρk := (waterfallRun I).records[k].trigger
      have hρk_sub : ρk ∈ I.activeSubtreeRequests (waterfallSchedule I) p.node
          (waterfallRun I).records[k].service.time := by
        rw [I.mem_activeSubtreeRequests_iff]
        refine ⟨by rw [waterfallSchedule_eq]; exact hrun.trigger_active k,
          I.tree.mem_pathTo_iff.mp hv_trig⟩
      have hρ_le_ρk : ρ.deadline ≤ ρk.deadline := by
        have hle := I.nodeDeadline_le_of_mem hρk_sub
        rw [hρ_min_k] at hle
        exact WithTop.coe_le_coe.mp hle
      have hρk_le_ρ : ρk.deadline ≤ ρ.deadline := by
        rw [← hrun.time_eq_trigger_deadline k]
        have hρ_act_k : ρ ∈ I.activeRequests (waterfallRun I).schedule
            (waterfallRun I).records[k].service.time := by
          rw [← waterfallSchedule_eq]
          exact (I.mem_activeSubtreeRequests_iff.mp hρ_sub_k).1
        exact hrun.active_deadline_ge k ρ hρ_act_k
      have heq_ρ : ρ = ρk := I.eq_of_deadline_eq
        (I.mem_activeRequests_iff.mp (I.mem_activeSubtreeRequests_iff.mp hρ_sub_k).1).1
        (hrun.trigger_mem k) (le_antisymm hρ_le_ρk hρk_le_ρ)
      rw [heq_ρ]
      exact hspec_k.init_subset (I.tree.self_mem_pathTo ρk.node)
    · have hex_adder := (hspec_k.mem_init_or_added p.node hv_k).resolve_left hv_trig
      rcases hex_adder with ⟨u, hu_k, res_u, hfm_u, hv_added⟩
      rcases hspec_k.fall_mem u hu_k with
        ⟨res_u', hfm_u', hres_u_sub, _, _, _, _, _, _, _, _, hvs_u⟩
      rw [hfm_u] at hfm_u'
      cases hfm_u'
      have huv : I.tree.IsAncestor u p.node :=
        (I.tree.isProperAncestor_iff.mp (hvs_u.added_proper p.node hv_added)).1
      have hρ_in_ureqs : ρ ∈ subtreeReqFilter I.tree u
          (sortedActiveReqs I (waterfallRun I).schedule
            (waterfallRun I).records[k].service.time) := by
        rw [mem_subtreeReqFilter_iff, mem_sortedActiveReqs_iff, ← waterfallSchedule_eq]
        exact ⟨(I.mem_activeSubtreeRequests_iff.mp hρ_sub_k).1,
          I.tree.isAncestor_trans huv (I.tree.isAncestor_trans hpw_anc hwρ_anc)⟩
      by_contra hρ_not_Sk
      have hρ_not_res : ρ.node ∉ res_u.nodes := fun h ↦ hρ_not_Sk (hres_u_sub h)
      rcases hvs_u.added_witness p.node hv_added with ⟨β, hβ_in, hvβ, hβ_lt⟩
      have hβ_lt_ρ : β.deadline < ρ.deadline := hβ_lt ρ hρ_in_ureqs hρ_not_res
      have hβ_act : β ∈ I.activeRequests (waterfallSchedule I)
          (waterfallRun I).records[k].service.time := by
        rw [waterfallSchedule_eq]
        exact (mem_sortedActiveReqs_iff I _ _).mp ((mem_subtreeReqFilter_iff I.tree).mp hβ_in).1
      have hβ_sub_k : β ∈ I.activeSubtreeRequests (waterfallSchedule I) p.node
          (waterfallRun I).records[k].service.time :=
        I.mem_activeSubtreeRequests_iff.mpr ⟨hβ_act, hvβ⟩
      have hle := I.nodeDeadline_le_of_mem hβ_sub_k
      rw [hρ_min_k] at hle
      exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hβ_lt_ρ
  have hq_in_Sk : q.node ∈ (waterfallRun I).records[k].service.nodes :=
    (I.tree.isSubtree_iff.mp (waterfallRun I).records[k].service.isSubtree).2 hρ_in_Sk hwρ_anc
  have hq_eq_k : q.idx = k := le_antisymm
    (by by_contra hlt; push Not at hlt; exact hq_min k hpk.le hlt hq_in_Sk) hkq
  rw [record_time_eq I hq_eq_k]
  exact waterfall_isLate_of_mem_path_earliest I (waterfallSchedule I) opt hlate_k
    hρ_sub_k hρ_min_k (I.tree.mem_subpath_iff.mpr ⟨hpw_anc, hwρ_anc⟩)

/-- Unified direct-target lateness lemma: if `p = (v, i)` is late and NOT critically overdue,
and `p` makes a positive direct investment into `q = (w, j)` (whether via `v-fall` acceptance,
same-service overflow, or future-service overflow), then `q` is late. -/
theorem waterfall_isLate_of_directInv_pos (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    {p q : WaterfallPair I}
    (hpos : 0 < waterfallDirectInv I p q)
    (hlate : I.IsLate (waterfallSchedule I) opt p.node p.time)
    (hnotco : ¬ I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time) :
    I.IsLate (waterfallSchedule I) opt q.node q.time := by
  classical
  rw [WaterfallPair.time_eq] at hlate hnotco ⊢
  have hrun := waterfallRun_spec I
  have hspec_p := hrun.service_spec p.idx
  rcases hspec_p.fall_mem p.node p.mem with
    ⟨res, hfm, hres_sub, _, _, _, _, _, _, _, _, hvs⟩
  rw [waterfallDirectInv_eq] at hpos
  have hsplit : (if p.idx = q.idx then waterfallDirectAdded I p.idx p.node q.node else 0) > 0 ∨
      (if waterfallNextInclFrom I p.idx q.node = some q.idx then
        waterfallOverflowAmt I p.idx p.node q.node else 0) > 0 := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hsplit with hda | hovf
  · split_ifs at hda with heq
    · rw [waterfallDirectAdded_eq, hfm] at hda
      have hq_added : q.node ∈ res.addedSet := by
        by_contra hnot
        linarith [hvs.directAdded_zero_of_not_mem q.node hnot]
      rw [record_time_eq I heq.symm]
      by_contra hearly
      exact hnotco (waterfall_isCriticallyOverdue_of_early_mem_vfall I opt hopt hlate hfm
        hq_added hearly)
    · linarith
  · split_ifs at hovf with hnext
    · rw [waterfallOverflowAmt_eq, hfm] at hovf
      have hq_ovf : q.node ∈ res.overflowNodes := by
        by_contra hnot
        linarith [hvs.overflowAmt_zero_of_not_mem q.node hnot]
      cases hreq : res.overflowReq with
      | none =>
        rw [(hvs.none_spec hreq).1] at hq_ovf
        exact absurd hq_ovf (Finset.notMem_empty _)
      | some ρ =>
        rcases hvs.some_spec ρ hreq with ⟨hρ_in, hP_eq, _, _, hρ_prefix⟩
        have hρ_act_p : ρ ∈ I.activeRequests (waterfallSchedule I)
            (waterfallRun I).records[p.idx].service.time := by
          rw [waterfallSchedule_eq]
          exact (mem_sortedActiveReqs_iff I _ _).mp ((mem_subtreeReqFilter_iff I.tree).mp hρ_in).1
        have hP_mem := I.tree.mem_subpathDiff_iff.mp (hP_eq ▸ hq_ovf)
        have hpw_anc : I.tree.IsAncestor p.node q.node := hP_mem.1
        have hwρ_anc : I.tree.IsAncestor q.node ρ.node := hP_mem.2.1
        have hex_later : ∃ l : Fin (waterfallRun I).records.length,
            p.idx < l ∧ p.node ∈ (waterfallRun I).records[l].service.nodes ∧
            ((waterfallRun I).records[l].service.time : WithTop Time) <
              nos opt p.node (waterfallRun I).records[p.idx].service.time ∧
            I.IsLate (waterfallSchedule I) opt p.node (waterfallRun I).records[l].service.time := by
          by_contra hno
          push Not at hno
          apply hnotco
          rw [MLAPDInstance.isCriticallyOverdue_iff]
          refine ⟨hlate, fun s hs hv hlt hnos hlate_s ↦ ?_⟩
          rcases (mem_waterfallSchedule_iff I).mp hs with ⟨l, rfl⟩
          exact hno l (idx_lt_of_time_lt I hlt) hv hnos hlate_s
        rcases hex_later with ⟨l, hpl, hv_l, hl_nos, hlate_l⟩
        rcases (waterfallNextInclFrom_eq_some_iff I p.idx q.idx q.node).mp hnext with
          ⟨hpq_le, _, hq_min⟩
        rcases eq_or_lt_of_le hpq_le with heq_idx | hpq_lt
        · have hnos_eq : nos opt p.node (waterfallRun I).records[l].service.time =
              nos opt p.node (waterfallRun I).records[p.idx].service.time :=
            nos_eq_of_lt_nos opt p.node (hrun.times_strictMono p.idx l hpl) hl_nos
          rcases I.exists_earliest_of_nodeDeadline_lt (I.isLate_iff.mp hlate_l) with
            ⟨γ, hγ, _, hγlt⟩
          rw [hnos_eq] at hγlt
          rcases waterfall_active_earlier_of_lt_nos I opt hopt hpl hl_nos hγ hγlt with
            ⟨hγ_p, hγ_not_Sp⟩
          have hγ_in_vreqs : γ ∈ subtreeReqFilter I.tree p.node
              (sortedActiveReqs I (waterfallRun I).schedule
                (waterfallRun I).records[p.idx].service.time) := by
            rw [mem_subtreeReqFilter_iff, mem_sortedActiveReqs_iff, ← waterfallSchedule_eq]
            exact I.mem_activeSubtreeRequests_iff.mp hγ_p
          have hρ_le_γ : ρ.deadline ≤ γ.deadline := by
            by_contra hlt_γ
            push Not at hlt_γ
            exact hγ_not_Sp (hres_sub (hρ_prefix γ hγ_in_vreqs hlt_γ))
          have hρ_sub_q : ρ ∈ I.activeSubtreeRequests (waterfallSchedule I) q.node
              (waterfallRun I).records[p.idx].service.time :=
            I.mem_activeSubtreeRequests_iff.mpr ⟨hρ_act_p, hwρ_anc⟩
          rw [record_time_eq I heq_idx.symm, MLAPDInstance.isLate_iff]
          calc I.nodeDeadline (waterfallSchedule I) q.node
                (waterfallRun I).records[p.idx].service.time
              ≤ (ρ.deadline : WithTop Time) := I.nodeDeadline_le_of_mem hρ_sub_q
            _ ≤ (γ.deadline : WithTop Time) := WithTop.coe_le_coe.mpr hρ_le_γ
            _ < nos opt p.node (waterfallRun I).records[p.idx].service.time := hγlt
            _ ≤ nos opt q.node (waterfallRun I).records[p.idx].service.time :=
                nos_le_of_isAncestor opt hpw_anc _
        · exact waterfall_isLate_of_future_overflow I opt hopt hres_sub hρ_prefix hρ_act_p
            hpw_anc hwρ_anc hpl hv_l hl_nos hlate_l hpq_lt hq_min
    · linarith

/-- Exact total stopped late investment emitted by any late pair `p` equals `c(p)`. -/
theorem waterfall_sum_stoppedLateInv_eq (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    (p : WaterfallPair I)
    (hlate : I.IsLate (waterfallSchedule I) opt p.node p.time) :
    ∑ q : WaterfallPair I, waterfallStoppedLateInv I opt p q = I.tree.cost p.node := by
  suffices H : ∀ (d : ℕ) (p : WaterfallPair I),
      I.tree.depth - I.tree.level p.node ≤ d →
      I.IsLate (waterfallSchedule I) opt p.node p.time →
      ∑ q : WaterfallPair I, waterfallStoppedLateInv I opt p q = I.tree.cost p.node from
    H (I.tree.depth - I.tree.level p.node) p le_rfl hlate
  intro d
  induction d with
  | zero =>
    intro p hd hlp
    have hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time := by
      rw [WaterfallPair.time_eq] at hlp ⊢
      refine waterfall_isCriticallyOverdue_of_all_satisfied I opt hopt hlp fun ρ hρ ↦ ?_
      have hanc := (I.mem_activeSubtreeRequests_iff.mp hρ).2
      have heq : ρ.node = p.node := by
        by_contra hne
        have hlt := I.tree.level_lt_of_isProperAncestor
          (I.tree.isProperAncestor_iff.mpr ⟨hanc, Ne.symm hne⟩)
        have h1 := I.tree.level_le_depth p.node
        have h2 := I.tree.level_le_depth ρ.node
        omega
      rw [heq]
      exact p.mem
    have hcongr : ∀ q : WaterfallPair I,
        waterfallStoppedLateInv I opt p q = if p = q then I.tree.cost p.node else 0 :=
      fun _ ↦ waterfallStoppedLateInv_of_co I opt hco
    simp_rw [hcongr]
    simp
  | succ d ih =>
    intro p hd hlp
    by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt p.node p.time
    · have hcongr : ∀ q : WaterfallPair I,
          waterfallStoppedLateInv I opt p q = if p = q then I.tree.cost p.node else 0 :=
        fun _ ↦ waterfallStoppedLateInv_of_co I opt hco
      simp_rw [hcongr]
      simp
    · have hcongr : ∀ q : WaterfallPair I,
          waterfallStoppedLateInv I opt p q =
            ∑ u : WaterfallPair I,
              (waterfallDirectInv I p u / I.tree.cost u.node) *
                waterfallStoppedLateInv I opt u q :=
        fun _ ↦ waterfallStoppedLateInv_of_not_co I opt hco
      simp_rw [hcongr]
      rw [Finset.sum_comm]
      have hinner : ∀ u : WaterfallPair I,
          (∑ q : WaterfallPair I,
            (waterfallDirectInv I p u / I.tree.cost u.node) *
              waterfallStoppedLateInv I opt u q) =
          waterfallDirectInv I p u := by
        intro u
        rw [← Finset.mul_sum]
        by_cases hpos : 0 < waterfallDirectInv I p u
        · have hpu := waterfallDirectInv_pos_imp_isProperAncestor I hpos
          have hdu : I.tree.depth - I.tree.level u.node ≤ d := by
            have hlt := I.tree.level_lt_of_isProperAncestor hpu
            have := I.tree.level_le_depth u.node
            omega
          have hlu := waterfall_isLate_of_directInv_pos I opt hopt hpos hlp hco
          rw [ih u hdu hlu, div_mul_cancel₀ _ (I.tree.cost_pos u.node).ne']
        · have h0 := le_antisymm (not_lt.mp hpos) (waterfallDirectInv_nonneg I p u)
          rw [h0, zero_div, zero_mul]
      simp_rw [hinner]
      apply le_antisymm (waterfall_directInvOut_le I p)
      by_contra hlt
      push Not at hlt
      have hall := waterfall_directInvOut_lt_imp_all_satisfied I hlt
      rw [WaterfallPair.time_eq] at hco hlp hall
      exact hco (waterfall_isCriticallyOverdue_of_all_satisfied I opt hopt hlp hall)

/-- **Repaired Lemma 4.6 (`lemma: construction`, `main.tex:417-419`)**: for every late pair
`p = (v, t)`, there exists a set `U` of critically overdue pairs in `T_v` whose stopped
investments from `p` sum to `c(v)` exactly (and hence whose path-sum investments `I_p(q)` sum to
at least `c(v)`).

See `lemma_construction_counterexample` in `WaterfallWitness.lean` and
`Papers/arxiv_2108_04422/README.md` (`## Formalization Notes`) for why exact equality
`∑_{q ∈ U} I_p(q) = c(v)` fails under path-sum investments in general due to multi-path
investment diamonds. -/
theorem waterfall_exists_criticallyOverdue_charge (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    (p : WaterfallPair I)
    (hlate : I.IsLate (waterfallSchedule I) opt p.node p.time) :
    ∃ U : Finset (WaterfallPair I),
      (∀ q ∈ U, I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time ∧
        I.tree.IsAncestor p.node q.node) ∧
      ∑ q ∈ U, waterfallStoppedLateInv I opt p q = I.tree.cost p.node ∧
      I.tree.cost p.node ≤ ∑ q ∈ U, waterfallTotalInv I p q := by
  classical
  let U : Finset (WaterfallPair I) :=
    Finset.univ.filter fun q ↦ 0 < waterfallStoppedLateInv I opt p q
  have hsum_U : ∑ q ∈ U, waterfallStoppedLateInv I opt p q = I.tree.cost p.node := by
    have hsub : ∑ q ∈ U, waterfallStoppedLateInv I opt p q =
        ∑ q : WaterfallPair I, waterfallStoppedLateInv I opt p q := by
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      exact le_antisymm hq (waterfallStoppedLateInv_nonneg I opt p q)
    rw [hsub]
    exact waterfall_sum_stoppedLateInv_eq I opt hopt p hlate
  refine ⟨U, fun q hq ↦ waterfallStoppedLateInv_pos_imp I opt (Finset.mem_filter.mp hq).2,
    hsum_U, ?_⟩
  calc I.tree.cost p.node = ∑ q ∈ U, waterfallStoppedLateInv I opt p q := hsum_U.symm
    _ ≤ ∑ q ∈ U, waterfallTotalInv I p q :=
      Finset.sum_le_sum fun q _ ↦ waterfallStoppedLateInv_le_totalInv I opt p q

/-- Exact total stopped early investment into any early pair `e` equals `c(e)`. -/
theorem waterfall_sum_stoppedEarlyInv_eq (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    (e : WaterfallPair I)
    (hearly : ¬ I.IsLate (waterfallSchedule I) opt e.node e.time) :
    ∑ q : WaterfallPair I, waterfallStoppedEarlyInv I opt q e = I.tree.cost e.node := by
  classical
  suffices H : ∀ (L : ℕ) (e : WaterfallPair I),
      I.tree.level e.node ≤ L →
      ¬ I.IsLate (waterfallSchedule I) opt e.node e.time →
      ∑ q : WaterfallPair I, waterfallStoppedEarlyInv I opt q e = I.tree.cost e.node from
    H (I.tree.level e.node) e le_rfl hearly
  intro L
  induction L with
  | zero =>
    intro e hL _
    have := I.tree.one_le_level e.node
    omega
  | succ L ih =>
    intro e hL he
    have hexp : ∀ q : WaterfallPair I,
        waterfallStoppedEarlyInv I opt q e =
          (if I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time then
            waterfallDirectInv I q e else 0) +
          ∑ u : WaterfallPair I,
            (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
              waterfallDirectInv I u e := by
      intro q
      by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt q.node q.time
      · simp only [hco, ↓reduceIte]
        exact waterfallStoppedEarlyInv_of_early_co I opt he hco
      · simp only [hco, ↓reduceIte, zero_add]
        exact waterfallStoppedEarlyInv_of_early_not_co I opt he hco
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hsecond : (∑ u : WaterfallPair I, ∑ q : WaterfallPair I,
        (waterfallStoppedEarlyInv I opt q u / I.tree.cost u.node) *
          waterfallDirectInv I u e) =
        ∑ u : WaterfallPair I,
          if ¬ I.IsLate (waterfallSchedule I) opt u.node u.time then
            waterfallDirectInv I u e else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_div]
      by_cases hlu : I.IsLate (waterfallSchedule I) opt u.node u.time
      · simp only [hlu, not_true_eq_false, ↓reduceIte]
        have h0 : ∑ q : WaterfallPair I, waterfallStoppedEarlyInv I opt q u = 0 :=
          Finset.sum_eq_zero fun q _ ↦ waterfallStoppedEarlyInv_of_late I opt hlu
        rw [h0, zero_div, zero_mul]
      · simp only [hlu, not_false_eq_true, ↓reduceIte]
        by_cases hlt : I.tree.level u.node < I.tree.level e.node
        · rw [ih u (by omega) hlu, div_self (I.tree.cost_pos u.node).ne', one_mul]
        · rw [waterfallDirectInv_eq_zero_of_not_level_lt I hlt, mul_zero]
    rw [hsecond, ← Finset.sum_add_distrib]
    have hcombine : ∀ u : WaterfallPair I,
        (if I.IsCriticallyOverdue (waterfallSchedule I) opt u.node u.time then
          waterfallDirectInv I u e else 0) +
        (if ¬ I.IsLate (waterfallSchedule I) opt u.node u.time then
          waterfallDirectInv I u e else 0) =
        waterfallDirectInv I u e := by
      intro u
      by_cases hlu : I.IsLate (waterfallSchedule I) opt u.node u.time
      · simp only [hlu, not_true_eq_false, ↓reduceIte, add_zero]
        by_cases hco : I.IsCriticallyOverdue (waterfallSchedule I) opt u.node u.time
        · simp only [hco, ↓reduceIte]
        · simp only [hco, ↓reduceIte]
          by_contra hne
          have hpos := lt_of_le_of_ne (waterfallDirectInv_nonneg I u e) hne
          exact he (waterfall_isLate_of_directInv_pos I opt hopt hpos hlu hco)
      · have hnotco : ¬ I.IsCriticallyOverdue (waterfallSchedule I) opt u.node u.time :=
          fun hco ↦ hlu (I.isCriticallyOverdue_iff.mp hco).1
        simp [hlu, hnotco]
    simp_rw [hcombine]
    apply le_antisymm (waterfall_directInvIn_le I e)
    by_contra hlt
    push Not at hlt
    have hon_path := (waterfall_directInvIn_lt_iff I e).mp hlt
    rw [WaterfallPair.time_eq] at he
    exact he (waterfall_isLate_of_mem_trigger_path I opt e.idx hon_path)

/-- **Lemma 4.7 (`lemma: coverage`, `main.tex:444-446`)**: for every service `i` of `Waterfall`,
the stopped charging scheme pays for the exact cost `c(S_i)` of every node in `S_i`. -/
theorem waterfall_charging_covers_service (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt)
    (i : Fin (waterfallRun I).records.length) :
    let chargeOf : WaterfallPair I → ℝ := fun p ↦
      by
        classical
        exact if I.IsLate (waterfallSchedule I) opt p.node p.time then
          ∑ q : WaterfallPair I, waterfallStoppedLateInv I opt p q
        else
          ∑ q : WaterfallPair I, waterfallStoppedEarlyInv I opt q p
    ∑ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = i), chargeOf p =
      I.tree.nodeSetCost (waterfallRun I).records[i].service.nodes := by
  classical
  dsimp only
  have hterm : ∀ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = i),
      (if I.IsLate (waterfallSchedule I) opt p.node p.time then
        ∑ q : WaterfallPair I, waterfallStoppedLateInv I opt p q
      else
        ∑ q : WaterfallPair I, waterfallStoppedEarlyInv I opt q p) =
      I.tree.cost p.node := by
    intro p _
    split_ifs with hlate
    · exact waterfall_sum_stoppedLateInv_eq I opt hopt p hlate
    · exact waterfall_sum_stoppedEarlyInv_eq I opt hopt p hlate
  rw [Finset.sum_congr rfl hterm, I.tree.nodeSetCost_eq_sum]
  exact sum_filter_idx_eq I i I.tree.cost

/-- **Theorem 4.1 (`theorem: main`, `main.tex:308-310`)**: `Waterfall` is `D`-competitive on every
finite weighted rooted tree of depth `D`. Holds unconditionally against every feasible schedule
`opt`. -/
theorem waterfall_isCompetitive (I : MLAPDInstance V Time)
    (opt : Schedule I.tree Time) (hopt : I.IsFeasibleSchedule opt) :
    scheduleCost (waterfallSchedule I) ≤ (I.tree.depth : ℝ) * scheduleCost opt := by
  classical
  have hrun := waterfallRun_spec I
  set alg := waterfallSchedule I
  set CO : Finset (WaterfallPair I) :=
    Finset.univ.filter fun q ↦ I.IsCriticallyOverdue alg opt q.node q.time
  -- Step 1: Rewrite `scheduleCost alg` as the sum of node costs over all `WaterfallPair I`.
  have hcost_alg : scheduleCost alg = ∑ p : WaterfallPair I, I.tree.cost p.node := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := WaterfallPair.idx) (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ i : Fin (waterfallRun I).records.length,
        (∑ p ∈ (Finset.univ : Finset (WaterfallPair I)).filter (fun p ↦ p.idx = i),
          I.tree.cost p.node) =
        I.tree.nodeSetCost (waterfallRun I).records[i].service.nodes := fun i ↦ by
      rw [I.tree.nodeSetCost_eq_sum]
      exact sum_filter_idx_eq I i I.tree.cost
    simp_rw [hinner]
    rw [scheduleCost_eq_sum, show alg = (waterfallRun I).records.map WaterfallServiceRecord.service
      from (waterfallSchedule_eq I).trans (waterfallRun I).schedule_eq, List.map_map]
    symm
    rw [← List.sum_ofFn (f := fun i : Fin (waterfallRun I).records.length ↦
      I.tree.nodeSetCost (waterfallRun I).records[i].service.nodes)]
    congr 1
    exact List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
  -- Step 2: Partition pairs into late and early, expand via Lemmas 4.6 and 4.7.
  set Late : Finset (WaterfallPair I) :=
    Finset.univ.filter fun p ↦ I.IsLate alg opt p.node p.time
  set Early : Finset (WaterfallPair I) :=
    Finset.univ.filter fun e ↦ ¬ I.IsLate alg opt e.node e.time
  have hpart : ∑ p : WaterfallPair I, I.tree.cost p.node =
      (∑ p ∈ Late, I.tree.cost p.node) + (∑ e ∈ Early, I.tree.cost e.node) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (WaterfallPair I))
      (fun p ↦ I.IsLate alg opt p.node p.time) (fun p ↦ I.tree.cost p.node)
    exact h.symm
  -- Step 3: Bound late sum by `∑_{q ∈ CO} I(q)` and early sum by `∑_{q ∈ CO} IM(q)`.
  have hlate_le : ∑ p ∈ Late, I.tree.cost p.node ≤
      ∑ q ∈ CO, waterfallTotalInvestedIn I q := by
    have h1 : ∑ p ∈ Late, I.tree.cost p.node =
        ∑ p ∈ Late, ∑ q ∈ CO, waterfallStoppedLateInv I opt p q := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← waterfall_sum_stoppedLateInv_eq I opt hopt p (Finset.mem_filter.mp hp).2]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      by_contra hne
      have hpos := lt_of_le_of_ne (waterfallStoppedLateInv_nonneg I opt p q) (Ne.symm hne)
      have hqco := (waterfallStoppedLateInv_pos_imp I opt hpos).1
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqco⟩)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [waterfallTotalInvestedIn_eq_sum]
    calc ∑ p ∈ Late, waterfallStoppedLateInv I opt p q
        ≤ ∑ p ∈ Late, waterfallTotalInv I p q :=
          Finset.sum_le_sum fun p _ ↦ waterfallStoppedLateInv_le_totalInv I opt p q
      _ ≤ ∑ p : WaterfallPair I, waterfallTotalInv I p q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun p _ _ ↦ waterfallTotalInv_nonneg I p q
  have hearly_le : ∑ e ∈ Early, I.tree.cost e.node ≤
      ∑ q ∈ CO, waterfallTotalInvestmentMade I q := by
    have h1 : ∑ e ∈ Early, I.tree.cost e.node =
        ∑ e ∈ Early, ∑ q ∈ CO, waterfallStoppedEarlyInv I opt q e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← waterfall_sum_stoppedEarlyInv_eq I opt hopt e (Finset.mem_filter.mp he).2]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      by_contra hne
      have hpos := lt_of_le_of_ne (waterfallStoppedEarlyInv_nonneg I opt q e) (Ne.symm hne)
      have hqco := (waterfallStoppedEarlyInv_pos_imp I opt hpos).1
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqco⟩)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [waterfallTotalInvestmentMade_eq_sum]
    have hq_not_early : q ∉ Early := by
      simp only [Early, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact (I.isCriticallyOverdue_iff.mp (Finset.mem_filter.mp hq).2).1
    have hsub : Early ⊆ Finset.univ.erase q := fun e he ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hq_not_early (heq ▸ he), Finset.mem_univ e⟩
    calc ∑ e ∈ Early, waterfallStoppedEarlyInv I opt q e
        ≤ ∑ e ∈ Early, waterfallTotalInv I q e :=
          Finset.sum_le_sum fun e _ ↦ waterfallStoppedEarlyInv_le_totalInv I opt q e
      _ ≤ ∑ e ∈ Finset.univ.erase q, waterfallTotalInv I q e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun e _ _ ↦ waterfallTotalInv_nonneg I q e
  -- Step 4: Combine via Lemmas 4.4 and 4.5 (`L_q + (D - L_q) = D`).
  have hco_charge : ∑ q ∈ CO,
      (waterfallTotalInvestedIn I q + waterfallTotalInvestmentMade I q) ≤
      (I.tree.depth : ℝ) * ∑ q ∈ CO, I.tree.cost q.node := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h1 := waterfall_totalInvestedIn_le I q
    have h2 := waterfall_totalInvestmentMade_le I q
    have hD : (I.tree.level q.node : ℝ) + ((I.tree.depth - I.tree.level q.node : ℕ) : ℝ) =
        (I.tree.depth : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (I.tree.level_le_depth q.node)
    calc waterfallTotalInvestedIn I q + waterfallTotalInvestmentMade I q
        ≤ (I.tree.level q.node : ℝ) * I.tree.cost q.node +
            ((I.tree.depth - I.tree.level q.node : ℕ) : ℝ) * I.tree.cost q.node :=
          add_le_add h1 h2
      _ = ((I.tree.level q.node : ℝ) + ((I.tree.depth - I.tree.level q.node : ℕ) : ℝ)) *
            I.tree.cost q.node := by ring
      _ = (I.tree.depth : ℝ) * I.tree.cost q.node := by rw [hD]
  -- Step 5: Injectively charge critically overdue pairs to `pos_v^t` in `opt`.
  have hco_le_opt : ∑ q ∈ CO, I.tree.cost q.node ≤ scheduleCost opt := by
    have hpos_ex : ∀ q : { x : WaterfallPair I // x ∈ CO },
        ∃ j : Fin opt.length,
          q.1.node ∈ opt[j].nodes ∧ pos opt q.1.node q.1.time = (opt[j].time : WithBot Time) := by
      intro q
      have hlate_q := (I.isCriticallyOverdue_iff.mp (Finset.mem_filter.mp q.2).2).1
      rcases I.exists_pos_of_isLate hopt hlate_q with ⟨s, hs, hv, _, hpos_eq⟩
      rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, hv, hpos_eq⟩
    let srv : { x : WaterfallPair I // x ∈ CO } → Fin opt.length := fun q ↦ (hpos_ex q).choose
    have hsrv_mem : ∀ q, q.1.node ∈ opt[srv q].nodes := fun q ↦ (hpos_ex q).choose_spec.1
    have hsrv_pos : ∀ q, pos opt q.1.node q.1.time = (opt[srv q].time : WithBot Time) :=
      fun q ↦ (hpos_ex q).choose_spec.2
    have hinj : Function.Injective
        fun q : { x : WaterfallPair I // x ∈ CO } ↦ (srv q, q.1.node) := by
      intro q₁ q₂ heq
      have hs_eq : srv q₁ = srv q₂ := (Prod.mk.inj heq).1
      have hv_eq : q₁.1.node = q₂.1.node := (Prod.mk.inj heq).2
      have htime_opt : opt[srv q₁].time = opt[srv q₂].time :=
        congrArg (fun idx : Fin opt.length ↦ opt[idx].time) hs_eq
      have hpos_eq : pos opt q₁.1.node q₁.1.time = pos opt q₁.1.node q₂.1.time := by
        rw [hsrv_pos q₁, htime_opt, hv_eq, ← hsrv_pos q₂]
      have hidx_eq : q₁.1.idx = q₂.1.idx := by
        rcases lt_trichotomy q₁.1.idx q₂.1.idx with h12 | h12 | h21
        · exfalso
          have hco1 := (Finset.mem_filter.mp q₁.2).2
          have hlate2 := (I.isCriticallyOverdue_iff.mp (Finset.mem_filter.mp q₂.2).2).1
          rw [← hv_eq] at hlate2
          rw [WaterfallPair.time_eq, WaterfallPair.time_eq] at hpos_eq
          rw [WaterfallPair.time_eq] at hco1 hlate2
          exact I.pos_ne_of_criticallyOverdue_lt
            ((mem_waterfallSchedule_iff I).mpr ⟨q₂.1.idx, rfl⟩)
            (hv_eq ▸ q₂.1.mem) rfl (hrun.times_strictMono q₁.1.idx q₂.1.idx h12)
            hco1 hlate2 hpos_eq
        · exact h12
        · exfalso
          have hco2 := (Finset.mem_filter.mp q₂.2).2
          have hlate1 := (I.isCriticallyOverdue_iff.mp (Finset.mem_filter.mp q₁.2).2).1
          rw [← hv_eq] at hco2
          rw [WaterfallPair.time_eq, WaterfallPair.time_eq] at hpos_eq
          rw [WaterfallPair.time_eq] at hco2 hlate1
          exact I.pos_ne_of_criticallyOverdue_lt
            ((mem_waterfallSchedule_iff I).mpr ⟨q₁.1.idx, rfl⟩)
            q₁.1.mem rfl (hrun.times_strictMono q₂.1.idx q₁.1.idx h21)
            hco2 hlate1 hpos_eq.symm
      exact Subtype.ext (WaterfallPair.ext hidx_eq hv_eq)
    have hsum_sub : ∑ q ∈ CO, I.tree.cost q.node =
        ∑ q : { x : WaterfallPair I // x ∈ CO }, I.tree.cost q.1.node := by
      rw [← Finset.sum_attach CO (fun q ↦ I.tree.cost q.node)]
      rfl
    rw [hsum_sub]
    exact sum_cost_le_scheduleCost_of_inj opt (fun q ↦ q.1.node) srv hsrv_mem hinj
  calc scheduleCost alg
      = (∑ p ∈ Late, I.tree.cost p.node) + (∑ e ∈ Early, I.tree.cost e.node) := by
        rw [hcost_alg, hpart]
    _ ≤ (∑ q ∈ CO, waterfallTotalInvestedIn I q) +
          (∑ q ∈ CO, waterfallTotalInvestmentMade I q) := add_le_add hlate_le hearly_le
    _ = ∑ q ∈ CO, (waterfallTotalInvestedIn I q + waterfallTotalInvestmentMade I q) :=
        Finset.sum_add_distrib.symm
    _ ≤ (I.tree.depth : ℝ) * ∑ q ∈ CO, I.tree.cost q.node := hco_charge
    _ ≤ (I.tree.depth : ℝ) * scheduleCost opt :=
        mul_le_mul_of_nonneg_left hco_le_opt (Nat.cast_nonneg _)

end ChargingAndMainTheorem

end Papers.arxiv_2108_04422
