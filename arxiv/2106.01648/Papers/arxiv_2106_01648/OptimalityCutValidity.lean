module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mina Roohnavazfar, Seyed Hamid Reza
   Pasandideh, "Decomposition Algorithm for the Multi-Trip Single Vehicle Routing Problem with
   AND-type Precedence Constraints", arXiv:2106.01648, https://arxiv.org/abs/2106.01648.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2106_01648.OptimalityCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal Cut Counterexamples and Global Detour Optimality Cut Validity

This module establishes the quantitative Iteration-1 counterexamples on `circleInstance` refuting
the unscaled simple cut `literalSimpleCut`, the unguarded `min₁ + min₂` shortcut bounds, and the
literal proposed cut `literalProposedCut`, together with the global Benders optimality-cut validity
theorem for the repaired detour cut `detourOptimalityCutFn` on every metric routing instance, under
standard Lean axioms. Dominance hierarchy comparisons, `fachiniArmentanoCut`/`twoMaxOptimalityCut`/
`scaledSimpleCut` validity, and LBBD finite-convergence instantiations appear in
`LbbdCutConvergence`.

## Main declarations

- `Papers.arxiv_2106_01648.clusterOptimalCost_circleIter1_trip0`,
  `Papers.arxiv_2106_01648.clusterOptimalCost_circleIter1_trip1`:
  exact Iteration-1 subproblem optima (`240` and `248`) on `circleInstance`.
- `Papers.arxiv_2106_01648.not_isTripOptimalityCut_literalSimpleCut_circleInstance`,
  `Papers.arxiv_2106_01648.not_shortcut_min12_bound_circleInstance`,
  `Papers.arxiv_2106_01648.circleSchedule_excluded_by_iter1_literalProposedCut`,
  `Papers.arxiv_2106_01648.not_isTripOptimalityCut_literalProposedCut_circleInstance`:
  refutations of `literalSimpleCut`, the `min₁ + min₂` deletion/lower-bound inequalities, and
  `literalProposedCut` on `circleInstance`.
- `Papers.arxiv_2106_01648.sum_minDetour_erase_zero_le_clusterOptimalCost`,
  `Papers.arxiv_2106_01648.sum_minDetour_le_clusterOptimalCost`:
  detour lower bounds over customer sets (`n ≥ 0`) and full clusters including depot (`2 ≤ n`).
- `Papers.arxiv_2106_01648.isBendersCut_detourOptimalityCutFn`,
  `Papers.arxiv_2106_01648.isTripOptimalityCut_detourOptimalityCut`:
  global Benders optimality-cut validity of `detourOptimalityCut` on every metric instance.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`, Section 4.3
  (``, lines 713–894):
  - Literal cuts `\eqref{cut0}` (`literalSimpleCut`) and `\eqref{cut2}` (`literalProposedCut`).
  - Theorem 2 (``–``), empty and nonempty
    intersection cases (`φ₂ = ∅` and `φ₂ ≠ ∅`).

## Formalization Notes

- Equation `\eqref{cut0}` (`literalSimpleCut`) fails validity on `circleInstance` at Iteration 1
  Trip `1` (`246 > 168`).
- Equations `\eqref{theorem2-cut4}` and `\eqref{theorem2-cut6}` in the proof of Theorem 2 fail on
  `circleInstance` (`240 < 480` and `68 < 160`), causing `\eqref{cut2}` (`literalProposedCut`) at
  Iteration 1 Trip `0` to exclude the globally optimal schedule `circleSchedule` (`276 > 264`).
- Replacing the unguarded `max₁ + max₂` and `min₁ + min₂` terms with `twoMaxBound` and
  `minDetour` yields globally valid cuts across all metric routing instances.
-/

public section

namespace Papers.arxiv_2106_01648

open PaperLib
open scoped List

/-! ### 1. Exact Iteration-1 Evaluations and Literal Cut Counterexamples on `circleInstance` -/

private lemma masterCluster_circleIter1X_0 :
    masterCluster circleIter1X (0 : Fin 2) = ({0, 3, 4} : Finset (Fin 6)) := by
  ext i
  rw [mem_masterCluster_iff, circleIter1X_apply]
  fin_cases i <;> simp

private lemma masterCluster_circleIter1X_1 :
    masterCluster circleIter1X (1 : Fin 2) = ({0, 1, 2, 5} : Finset (Fin 6)) := by
  ext i
  rw [mem_masterCluster_iff, circleIter1X_apply]
  fin_cases i <;> simp

private lemma masterCluster_circleSchedule_0 :
    masterCluster (scheduleAssignment circleSchedule)
        ⟨0, by rw [circleInstance_maxTrips]; decide⟩ =
      ({0, 1, 3, 5} : Finset (Fin 6)) := by
  ext i
  rw [mem_masterCluster_iff, scheduleAssignment_apply, circleSchedule_zero]
  fin_cases i <;> simp

private lemma masterCluster_circleSchedule_1 :
    masterCluster (scheduleAssignment circleSchedule)
        ⟨1, by rw [circleInstance_maxTrips]; decide⟩ =
      ({0, 2, 4} : Finset (Fin 6)) := by
  ext i
  rw [mem_masterCluster_iff, scheduleAssignment_apply, circleSchedule_one]
  fin_cases i <;> simp

private lemma clusterOptimalCost_eq_of_bounds {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {w : List (Fin (n + 1))} {v : ℝ}
    (hw : IsClusterTour I H w) (hwCost : tripCost I.cost w = v)
    (hLb : ∀ r, IsClusterTour I H r → v ≤ tripCost I.cost r) :
    clusterOptimalCost I H = v := by
  refine le_antisymm (hwCost ▸ clusterOptimalCost_le_of_isClusterTour hw) ?_
  rw [clusterOptimalCost_apply]
  refine le_csInf ⟨tripCost I.cost w, w, hw, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hLb r hr

private lemma route_length_eq_card_erase {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {r : List (Fin (n + 1))} (hr : IsClusterTour I H r)
    (hNe : H ≠ ∅) : r.length = (H.erase 0).card := by
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, hNd, hMem, _⟩
  · exact (hNe hE).elim
  · rw [← List.toFinset_card_of_nodup hNd]
    congr 1
    ext v
    rw [List.mem_toFinset]
    exact hMem v

/-- Exact optimal travel cost `240` for Iteration-1 Trip `0` cluster `{0, 3, 4}` on
`circleInstance`. -/
theorem clusterOptimalCost_circleIter1_trip0 :
    clusterOptimalCost circleInstance (masterCluster circleIter1X (0 : Fin 2)) = 240 := by
  rw [masterCluster_circleIter1X_0]
  have hw : IsClusterTour circleInstance {0, 3, 4} [3, 4] := by
    refine Or.inr ⟨by decide, by decide, by decide, by decide, fun v ↦ by fin_cases v <;> decide,
      fun e s he hs hes ↦ ?_⟩
    rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
    fin_cases e <;> fin_cases s <;> simp at he hs hes
  have hwCost : tripCost circleInstance.cost [3, 4] = 240 := by
    rw [circleInstance_cost, tripCost_cons_cons, chainCost_singleton, circleDist_def]
    norm_num
  refine clusterOptimalCost_eq_of_bounds hw hwCost fun r hr ↦ ?_
  have hLen : r.length = 2 := by simpa using route_length_eq_card_erase hr (by decide)
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, hNd, hMem, _⟩
  · exact absurd hE (by decide)
  · match r with
    | [a, b] =>
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have ha : a = 3 ∨ a = 4 := by
        have := (hMem a).mp (by simp)
        simpa using this
      have hb : b = 3 ∨ b = 4 := by
        have := (hMem b).mp (by simp)
        simpa using this
      rw [circleInstance_cost, tripCost_cons_cons, chainCost_singleton, circleDist_def]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · norm_num
      · norm_num
      · exact (hab rfl).elim
    | [] | [_] | _ :: _ :: _ :: _ => simp at hLen

/-- Exact optimal travel cost `248` for Iteration-1 Trip `1` cluster `{0, 1, 2, 5}` on
`circleInstance` (attained by `[5, 1, 2]`). -/
theorem clusterOptimalCost_circleIter1_trip1 :
    clusterOptimalCost circleInstance (masterCluster circleIter1X (1 : Fin 2)) = 248 := by
  rw [masterCluster_circleIter1X_1]
  have hw : IsClusterTour circleInstance {0, 1, 2, 5} [5, 1, 2] := by
    refine Or.inr ⟨by decide, by decide, by decide, by decide, fun v ↦ by fin_cases v <;> decide,
      fun e s he hs hes ↦ ?_⟩
    rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
    fin_cases e <;> fin_cases s <;> simp at he hs hes ⊢
  have hwCost : tripCost circleInstance.cost [5, 1, 2] = 248 := by
    rw [circleInstance_cost, tripCost_cons_cons, chainCost_cons_cons, chainCost_singleton,
      circleDist_def]
    norm_num
  refine clusterOptimalCost_eq_of_bounds hw hwCost fun r hr ↦ ?_
  have hLen : r.length = 3 := by simpa using route_length_eq_card_erase hr (by decide)
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, hNd, hMem, hResp⟩
  · exact absurd hE (by decide)
  · match r with
    | [a, b, c] =>
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 (by simp [h])
      have ha : a = 1 ∨ a = 2 ∨ a = 5 := by simpa using (hMem a).mp (by simp)
      have hb : b = 1 ∨ b = 2 ∨ b = 5 := by simpa using (hMem b).mp (by simp)
      have hc : c = 1 ∨ c = 2 ∨ c = 5 := by simpa using (hMem c).mp (by simp)
      have h12 : ([a, b, c] : List (Fin 6)).idxOf 1 < ([a, b, c] : List (Fin 6)).idxOf 2 := by
        refine hResp ((hMem 1).mpr (by decide)) ((hMem 2).mpr (by decide)) ?_
        rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply]
        simp
      rw [circleInstance_cost, tripCost_cons_cons, chainCost_cons_cons, chainCost_singleton,
        circleDist_def]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        (try exact (hab rfl).elim) <;> (try exact (hac rfl).elim) <;>
        (try exact (hbc rfl).elim) <;> (try exact absurd h12 (by decide)) <;>
        (simp; norm_num)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen

private lemma clusterOptimalCost_circle_03 :
    clusterOptimalCost circleInstance ({0, 3} : Finset (Fin 6)) = 160 := by
  have hw : IsClusterTour circleInstance {0, 3} [3] := by
    refine Or.inr ⟨by decide, by decide, by decide, by decide, fun v ↦ by fin_cases v <;> decide,
      fun e s he hs hes ↦ ?_⟩
    rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
    fin_cases e <;> fin_cases s <;> simp at he hs hes
  have hwCost : tripCost circleInstance.cost [3] = 160 := by
    rw [circleInstance_cost, tripCost_singleton, circleDist_def]
    norm_num
  refine clusterOptimalCost_eq_of_bounds hw hwCost fun r hr ↦ ?_
  have hLen : r.length = 1 := by simpa using route_length_eq_card_erase hr (by decide)
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, _, hMem, _⟩
  · exact absurd hE (by decide)
  · match r with
    | [a] =>
      have ha : a = 3 := by simpa using (hMem a).mp (by simp)
      subst ha
      linarith [hwCost]
    | [] | _ :: _ :: _ => simp at hLen

private lemma clusterOptimalCost_circle_0135 :
    clusterOptimalCost circleInstance ({0, 1, 3, 5} : Finset (Fin 6)) = 264 := by
  have hw : IsClusterTour circleInstance {0, 1, 3, 5} [3, 1, 5] := by
    refine Or.inr ⟨by decide, by decide, by decide, by decide, fun v ↦ by fin_cases v <;> decide,
      fun e s he hs hes ↦ ?_⟩
    rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
    fin_cases e <;> fin_cases s <;> simp at he hs hes ⊢
  have hwCost : tripCost circleInstance.cost [3, 1, 5] = 264 := by
    rw [circleInstance_cost, tripCost_cons_cons, chainCost_cons_cons, chainCost_singleton,
      circleDist_def]
    norm_num
  refine clusterOptimalCost_eq_of_bounds hw hwCost fun r hr ↦ ?_
  have hLen : r.length = 3 := by simpa using route_length_eq_card_erase hr (by decide)
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, hNd, hMem, hResp⟩
  · exact absurd hE (by decide)
  · match r with
    | [a, b, c] =>
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 (by simp [h])
      have ha : a = 1 ∨ a = 3 ∨ a = 5 := by simpa using (hMem a).mp (by simp)
      have hb : b = 1 ∨ b = 3 ∨ b = 5 := by simpa using (hMem b).mp (by simp)
      have hc : c = 1 ∨ c = 3 ∨ c = 5 := by simpa using (hMem c).mp (by simp)
      have h35 : ([a, b, c] : List (Fin 6)).idxOf 3 < ([a, b, c] : List (Fin 6)).idxOf 5 := by
        refine hResp ((hMem 3).mpr (by decide)) ((hMem 5).mpr (by decide)) ?_
        rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply]
        simp
      rw [circleInstance_cost, tripCost_cons_cons, chainCost_cons_cons, chainCost_singleton,
        circleDist_def]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        (try exact (hab rfl).elim) <;> (try exact (hac rfl).elim) <;>
        (try exact (hbc rfl).elim) <;> (try exact absurd h35 (by decide)) <;>
        (simp; norm_num)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen

private lemma clusterOptimalCost_circle_024 :
    clusterOptimalCost circleInstance ({0, 2, 4} : Finset (Fin 6)) = 168 := by
  have hw : IsClusterTour circleInstance {0, 2, 4} [2, 4] := by
    refine Or.inr ⟨by decide, by decide, by decide, by decide, fun v ↦ by fin_cases v <;> decide,
      fun e s he hs hes ↦ ?_⟩
    rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
    fin_cases e <;> fin_cases s <;> simp at he hs hes
  have hwCost : tripCost circleInstance.cost [2, 4] = 168 := by
    rw [circleInstance_cost, tripCost_cons_cons, chainCost_singleton, circleDist_def]
    norm_num
  refine clusterOptimalCost_eq_of_bounds hw hwCost fun r hr ↦ ?_
  have hLen : r.length = 2 := by simpa using route_length_eq_card_erase hr (by decide)
  rcases hr with ⟨hE, _⟩ | ⟨_, _, _, hNd, hMem, _⟩
  · exact absurd hE (by decide)
  · match r with
    | [a, b] =>
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hNd).1 (by simp [h])
      have ha : a = 2 ∨ a = 4 := by simpa using (hMem a).mp (by simp)
      have hb : b = 2 ∨ b = 4 := by simpa using (hMem b).mp (by simp)
      rw [circleInstance_cost, tripCost_cons_cons, chainCost_singleton, circleDist_def]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · norm_num
      · norm_num
      · exact (hab rfl).elim
    | [] | [_] | _ :: _ :: _ :: _ => simp at hLen

private lemma circle_max1_eval {S : Finset (Fin 6)} (hNe : S.Nonempty) (i : Fin 6) (v : ℝ)
    (hLe : ∀ j ∈ S, circleDist i j ≤ v) (hEx : ∃ j ∈ S, circleDist i j = v) :
    max1ArcCost circleInstance.cost S i = v := by
  refine le_antisymm ?_ ?_
  · rw [max1ArcCost_of_nonempty _ hNe i]
    exact Finset.sup'_le hNe _ fun j hj ↦ (circleInstance_cost ▸ hLe j hj)
  · rcases hEx with ⟨j, hj, hjEq⟩
    exact hjEq ▸ circleInstance_cost ▸ le_max1ArcCost circleInstance.cost hj

private lemma circle_max12_eval {S : Finset (Fin 6)} (hCard : 2 ≤ S.card) (i : Fin 6) (v : ℝ)
    (hLe : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → circleDist i a + circleDist i b ≤ v)
    (hEx : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ circleDist i a + circleDist i b = v) :
    max1ArcCost circleInstance.cost S i + max2ArcCost circleInstance.cost S i = v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hOff, hEq⟩ := max1ArcCost_add_max2ArcCost_of_two_le_card circleInstance.cost hCard i
    rw [hEq]
    refine Finset.sup'_le hOff _ fun p hp ↦ ?_
    rcases Finset.mem_offDiag.mp hp with ⟨ha, hb, hab⟩
    exact circleInstance_cost ▸ hLe p.1 ha p.2 hb hab
  · rcases hEx with ⟨a, ha, b, hb, hab, hEq⟩
    exact hEq ▸ circleInstance_cost ▸
      add_le_max1ArcCost_add_max2ArcCost circleInstance.cost ha hb hab

private lemma circle_min12_eval {S : Finset (Fin 6)} (hCard : 2 ≤ S.card) (i : Fin 6) (v : ℝ)
    (hGe : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → v ≤ circleDist i a + circleDist i b)
    (hEx : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ circleDist i a + circleDist i b = v) :
    min1ArcCost circleInstance.cost S i + min2ArcCost circleInstance.cost S i = v := by
  refine le_antisymm ?_ ?_
  · rcases hEx with ⟨a, ha, b, hb, hab, hEq⟩
    exact hEq ▸ circleInstance_cost ▸
      min1ArcCost_add_min2ArcCost_le_add circleInstance.cost ha hb hab
  · obtain ⟨hOff, hEq⟩ := min1ArcCost_add_min2ArcCost_of_two_le_card circleInstance.cost hCard i
    rw [hEq]
    refine Finset.le_inf' hOff _ fun p hp ↦ ?_
    rcases Finset.mem_offDiag.mp hp with ⟨ha, hb, hab⟩
    exact circleInstance_cost ▸ hGe p.1 ha p.2 hb hab

/-- The unscaled simple cut `literalSimpleCut` from Iteration 1 Trip `1` on `circleInstance` is
violated by the globally optimal schedule `circleSchedule` (`246 > 168`). -/
theorem not_isTripOptimalityCut_literalSimpleCut_circleInstance :
    ¬ IsTripOptimalityCut circleInstance
      (literalSimpleCut circleInstance circleIter1X (1 : Fin 2)) := by
  intro hCut
  obtain ⟨_, σ, ⟨hM, hRel, _⟩, hSigEq, hTour⟩ :=
    schedule_induces_masterWithCutsFeasible (cuts := ∅) (fun _ h ↦ False.elim h)
      isFeasibleSchedule_circleSchedule.2.1
  have hAct : ∀ r, scheduleTripActive circleSchedule r = 1 →
      2 ≤ (masterCluster (scheduleAssignment circleSchedule) r).card := fun r hu1 ↦
    (hRel.two_le_card_masterCluster_of_active hM r).2 hu1 |>.2.2
  have hCost : ∀ r, clusterOptimalCost circleInstance
      (masterCluster (scheduleAssignment circleSchedule) r) ≤ σ r := fun r ↦ by
    rw [hSigEq r]
    exact clusterOptimalCost_le_of_isClusterTour (hTour r)
  have hSat := literalSimpleCut_iff.mp (hCut (scheduleAssignment circleSchedule)
    (scheduleTripActive circleSchedule) σ hM hAct hCost)
  let r₁ : Fin circleInstance.maxTrips := ⟨1, by rw [circleInstance_maxTrips]; decide⟩
  change clusterOptimalCost circleInstance (masterCluster circleIter1X (1 : Fin 2)) -
      ∑ i ∈ masterCluster circleIter1X (1 : Fin 2),
        (1 - scheduleAssignment circleSchedule i r₁) ≤ σ r₁ at hSat
  have hZ1 : clusterOptimalCost circleInstance (masterCluster circleIter1X (1 : Fin 2)) = 248 := by
    simpa using clusterOptimalCost_circleIter1_trip1
  rw [hZ1, masterCluster_circleIter1X_1, hSigEq r₁] at hSat
  have hSig1 : tripCost circleInstance.cost (circleSchedule r₁) = 168 := by
    rw [circleSchedule_one, circleInstance_cost, tripCost_cons_cons, chainCost_singleton,
      circleDist_def]
    norm_num
  have hSum : ∑ i ∈ ({0, 1, 2, 5} : Finset (Fin 6)),
      (1 - scheduleAssignment circleSchedule i r₁) = 2 := by
    have hx0 : scheduleAssignment circleSchedule 0 r₁ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_one]; simp
    have hx1 : scheduleAssignment circleSchedule 1 r₁ = 0 := by
      rw [scheduleAssignment_apply, circleSchedule_one]; simp
    have hx2 : scheduleAssignment circleSchedule 2 r₁ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_one]; simp
    have hx5 : scheduleAssignment circleSchedule 5 r₁ = 0 := by
      rw [scheduleAssignment_apply, circleSchedule_one]; simp
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx1, hx2, hx5]
    norm_num
  rw [hSum, hSig1] at hSat
  norm_num at hSat

/-- Concrete counterexamples on `circleInstance` refuting both `min₁ + min₂` lower/shortcut bounds
in the literal proof of Theorem 2 (`240 < 480` when `φ₂ = ∅`, and `68 < 160` when `φ₂ ≠ ∅`). -/
theorem not_shortcut_min12_bound_circleInstance :
    let H : Finset (Fin 6) := {0, 3, 4}
    let HStar : Finset (Fin 6) := {0, 1, 3, 5}
    let φ₁ := HStar \ H
    let φ₂ := HStar ∩ H
    (clusterOptimalCost circleInstance H = 240 ∧
      ∑ i ∈ H, (min1ArcCost circleInstance.cost (H.erase i) i +
        min2ArcCost circleInstance.cost (H.erase i) i) = 480 ∧
      clusterOptimalCost circleInstance H <
        ∑ i ∈ H, (min1ArcCost circleInstance.cost (H.erase i) i +
          min2ArcCost circleInstance.cost (H.erase i) i)) ∧
      (φ₁ = {1, 5} ∧ φ₂ = {0, 3} ∧
        clusterOptimalCost circleInstance HStar = 264 ∧
        clusterOptimalCost circleInstance φ₂ = 160 ∧
        clusterOptimalCost circleInstance HStar -
          ∑ i ∈ φ₁, (min1ArcCost circleInstance.cost (HStar.erase i) i +
            min2ArcCost circleInstance.cost (HStar.erase i) i) = 68 ∧
        clusterOptimalCost circleInstance HStar -
          ∑ i ∈ φ₁, (min1ArcCost circleInstance.cost (HStar.erase i) i +
            min2ArcCost circleInstance.cost (HStar.erase i) i) <
          clusterOptimalCost circleInstance φ₂) := by
  intro H HStar φ₁ φ₂
  have hCostH : clusterOptimalCost circleInstance H = 240 := by
    simpa [H, masterCluster_circleIter1X_0] using clusterOptimalCost_circleIter1_trip0
  have hM0 : min1ArcCost circleInstance.cost (H.erase 0) 0 +
      min2ArcCost circleInstance.cost (H.erase 0) 0 = 140 := by
    refine circle_min12_eval (by decide) 0 140 ?_ ⟨3, by decide, 4, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 3 ∨ a = 4 := by fin_cases a <;> simp [H] at ha ⊢
      have hb' : b = 3 ∨ b = 4 := by fin_cases b <;> simp [H] at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        (try exact (hab rfl).elim) <;> norm_num
    · rw [circleDist_def]; norm_num
  have hM3 : min1ArcCost circleInstance.cost (H.erase 3) 3 +
      min2ArcCost circleInstance.cost (H.erase 3) 3 = 180 := by
    refine circle_min12_eval (by decide) 3 180 ?_ ⟨0, by decide, 4, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 4 := by fin_cases a <;> simp [H] at ha ⊢
      have hb' : b = 0 ∨ b = 4 := by fin_cases b <;> simp [H] at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        (try exact (hab rfl).elim) <;> norm_num
    · rw [circleDist_def]; norm_num
  have hM4 : min1ArcCost circleInstance.cost (H.erase 4) 4 +
      min2ArcCost circleInstance.cost (H.erase 4) 4 = 160 := by
    refine circle_min12_eval (by decide) 4 160 ?_ ⟨0, by decide, 3, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 3 := by fin_cases a <;> simp [H] at ha ⊢
      have hb' : b = 0 ∨ b = 3 := by fin_cases b <;> simp [H] at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        (try exact (hab rfl).elim) <;> norm_num
    · rw [circleDist_def]; norm_num
  have hSumH : ∑ i ∈ H, (min1ArcCost circleInstance.cost (H.erase i) i +
      min2ArcCost circleInstance.cost (H.erase i) i) = 480 := by
    simp only [H, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    linarith
  have hφ₁ : φ₁ = {1, 5} := by decide
  have hφ₂ : φ₂ = {0, 3} := by decide
  have hMin1 : min1ArcCost circleInstance.cost (HStar.erase 1) 1 +
      min2ArcCost circleInstance.cost (HStar.erase 1) 1 = 88 := by
    refine circle_min12_eval (by decide) 1 88 ?_ ⟨3, by decide, 5, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 3 ∨ a = 5 := by fin_cases a <;> simp [HStar] at ha ⊢
      have hb' : b = 0 ∨ b = 3 ∨ b = 5 := by fin_cases b <;> simp [HStar] at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
        (try exact (hab rfl).elim) <;> (simp; norm_num)
    · rw [circleDist_def]; norm_num
  have hMin5 : min1ArcCost circleInstance.cost (HStar.erase 5) 5 +
      min2ArcCost circleInstance.cost (HStar.erase 5) 5 = 108 := by
    refine circle_min12_eval (by decide) 5 108 ?_ ⟨1, by decide, 3, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 ∨ a = 3 := by fin_cases a <;> simp [HStar] at ha ⊢
      have hb' : b = 0 ∨ b = 1 ∨ b = 3 := by fin_cases b <;> simp [HStar] at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
        (try exact (hab rfl).elim) <;> (simp; norm_num)
    · rw [circleDist_def]; norm_num
  have hSumφ₁ : ∑ i ∈ φ₁, (min1ArcCost circleInstance.cost (HStar.erase i) i +
      min2ArcCost circleInstance.cost (HStar.erase i) i) = 196 := by
    rw [hφ₁]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    linarith
  have hCostHStar : clusterOptimalCost circleInstance HStar = 264 :=
    clusterOptimalCost_circle_0135
  have hCostφ₂ : clusterOptimalCost circleInstance φ₂ = 160 := by
    rw [hφ₂]; exact clusterOptimalCost_circle_03
  refine ⟨⟨hCostH, hSumH, by linarith⟩,
    ⟨hφ₁, hφ₂, hCostHStar, hCostφ₂, by linarith, by linarith⟩⟩

/-- At Iteration 1 Trip `0` on `circleInstance`, the literal proposed cut evaluates to `276` at
`circleSchedule` while the true Trip `0` cost is `264`, so `literalProposedCut` excludes the
globally optimal schedule. -/
theorem circleSchedule_excluded_by_iter1_literalProposedCut :
    276 = literalProposedCutFn circleInstance (masterCluster circleIter1X (0 : Fin 2))
        (0 : Fin 2)
        (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule) ∧
      clusterOptimalCost circleInstance
        (masterCluster (scheduleAssignment circleSchedule) (0 : Fin 2)) = 264 ∧
      ¬ literalProposedCut circleInstance circleIter1X (0 : Fin 2)
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule)
        (fun r ↦ tripCost circleDist (circleSchedule r)) := by
  let r₀ : Fin circleInstance.maxTrips := ⟨0, by rw [circleInstance_maxTrips]; decide⟩
  have hNot := not_shortcut_min12_bound_circleInstance
  have hMax4 : max1ArcCost circleInstance.cost
      (({0, 3, 4} : Finset (Fin 6)).erase 4) 4 +
      max2ArcCost circleInstance.cost (({0, 3, 4} : Finset (Fin 6)).erase 4) 4 = 160 := by
    refine circle_max12_eval (by decide) 4 160 ?_ ⟨0, by decide, 3, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 3 := by fin_cases a <;> simp at ha ⊢
      have hb' : b = 0 ∨ b = 3 := by fin_cases b <;> simp at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        (try exact (hab rfl).elim) <;> norm_num
    · rw [circleDist_def]; norm_num
  have hS1 : ∑ i ∈ ({0, 3, 4} : Finset (Fin 6)),
      (1 - scheduleAssignment circleSchedule i r₀) *
        (max1ArcCost circleInstance.cost (({0, 3, 4} : Finset (Fin 6)).erase i) i +
          max2ArcCost circleInstance.cost (({0, 3, 4} : Finset (Fin 6)).erase i) i) = 160 := by
    have hx0 : scheduleAssignment circleSchedule 0 r₀ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    have hx3 : scheduleAssignment circleSchedule 3 r₀ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    have hx4 : scheduleAssignment circleSchedule 4 r₀ = 0 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx3, hx4]
    linarith
  have hS2 : ∑ i ∈ Finset.univ \ ({0, 3, 4} : Finset (Fin 6)),
      scheduleAssignment circleSchedule i r₀ *
        (min1ArcCost circleInstance.cost (({0, 1, 3, 5} : Finset (Fin 6)).erase i) i +
          min2ArcCost circleInstance.cost (({0, 1, 3, 5} : Finset (Fin 6)).erase i) i) = 196 := by
    have hDiff : Finset.univ \ ({0, 3, 4} : Finset (Fin 6)) = {1, 2, 5} := by decide
    have hx1 : scheduleAssignment circleSchedule 1 r₀ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    have hx2 : scheduleAssignment circleSchedule 2 r₀ = 0 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    have hx5 : scheduleAssignment circleSchedule 5 r₀ = 1 := by
      rw [scheduleAssignment_apply, circleSchedule_zero]; simp
    rw [hDiff]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx1, hx2, hx5, zero_mul, one_mul]
    have hSum196 := hNot.2.2.2.2.2.1
    have hHStarOpt : clusterOptimalCost circleInstance ({0, 1, 3, 5} : Finset (Fin 6)) = 264 :=
      clusterOptimalCost_circle_0135
    have hSdiff : ({0, 1, 3, 5} : Finset (Fin 6)) \ {0, 3, 4} = {1, 5} := by decide
    rw [hHStarOpt, hSdiff] at hSum196
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton] at hSum196
    linarith
  have hClust0 : masterCluster (scheduleAssignment circleSchedule) r₀ =
      ({0, 1, 3, 5} : Finset (Fin 6)) := masterCluster_circleSchedule_0
  have hVal276 : 276 = literalProposedCutFn circleInstance
      (masterCluster circleIter1X (0 : Fin 2)) r₀
      (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule) := by
    have hZ0 : clusterOptimalCost circleInstance ({0, 3, 4} : Finset (Fin 6)) = 240 := by
      simpa [masterCluster_circleIter1X_0] using clusterOptimalCost_circleIter1_trip0
    rw [masterCluster_circleIter1X_0, literalProposedCutFn_apply, hZ0, hClust0, hS1, hS2]
    norm_num
  have hCost264 : clusterOptimalCost circleInstance
      (masterCluster (scheduleAssignment circleSchedule) r₀) = 264 := by
    rw [hClust0]
    exact clusterOptimalCost_circle_0135
  have hTrip0 : tripCost circleDist (circleSchedule r₀) = 264 := by
    rw [circleSchedule_zero, tripCost_cons_cons, chainCost_cons_cons, chainCost_singleton,
      circleDist_def]
    norm_num
  refine ⟨hVal276, hCost264, fun hCut ↦ ?_⟩
  have hCut' := literalProposedCut_iff.mp hCut
  change literalProposedCutFn circleInstance (masterCluster circleIter1X (0 : Fin 2)) r₀
    (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule) ≤
    tripCost circleDist (circleSchedule r₀) at hCut'
  rw [← hVal276, hTrip0] at hCut'
  norm_num at hCut'

/-- The literal proposed cut `literalProposedCut` from Iteration 1 Trip `0` fails to be a valid
trip optimality cut on `circleInstance`. -/
theorem not_isTripOptimalityCut_literalProposedCut_circleInstance :
    ¬ IsTripOptimalityCut circleInstance
      (literalProposedCut circleInstance circleIter1X (0 : Fin 2)) := by
  intro hCut
  let r₀ : Fin circleInstance.maxTrips := ⟨0, by rw [circleInstance_maxTrips]; decide⟩
  obtain ⟨_, σ, ⟨hM, hRel, _⟩, hSigEq, hTour⟩ :=
    schedule_induces_masterWithCutsFeasible (cuts := ∅) (fun _ h ↦ False.elim h)
      isFeasibleSchedule_circleSchedule.2.1
  have hAct : ∀ r, scheduleTripActive circleSchedule r = 1 →
      2 ≤ (masterCluster (scheduleAssignment circleSchedule) r).card := fun r hu1 ↦
    (hRel.two_le_card_masterCluster_of_active hM r).2 hu1 |>.2.2
  have hCost : ∀ r, clusterOptimalCost circleInstance
      (masterCluster (scheduleAssignment circleSchedule) r) ≤ σ r := fun r ↦ by
    rw [hSigEq r]
    exact clusterOptimalCost_le_of_isClusterTour (hTour r)
  have hSat := literalProposedCut_iff.mp (hCut (scheduleAssignment circleSchedule)
    (scheduleTripActive circleSchedule) σ hM hAct hCost)
  have hEx := circleSchedule_excluded_by_iter1_literalProposedCut.2.2
  change literalProposedCutFn circleInstance (masterCluster circleIter1X (0 : Fin 2)) r₀
    (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule) ≤ σ r₀ at hSat
  refine hEx (literalProposedCut_iff.mpr ?_)
  change literalProposedCutFn circleInstance (masterCluster circleIter1X (0 : Fin 2)) r₀
    (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule) ≤
    tripCost circleDist (circleSchedule r₀)
  simpa [hSigEq r₀] using hSat

/-! ### 2. Global Benders Optimality Cut Validity, Hierarchy, and Non-Vacuity -/

private lemma sum_toFinset_minDetour_le_tripCost {n : ℕ} {I : RoutingInstance n}
    (hCost0 : I.cost 0 0 = 0) :
    ∀ route : List (Fin (n + 1)), route.Nodup → (∀ v ∈ route, v ≠ 0) →
      ∑ i ∈ route.toFinset, minDetour I i ≤ tripCost I.cost route
  | [], _, _ => by simp
  | [v], _, hNo0 => by
    have hv0 : v ≠ 0 := hNo0 v (by simp)
    have hDet : minDetour I v ≤ I.cost 0 v + I.cost v 0 - I.cost 0 0 :=
      minDetour_le I hv0.symm hv0.symm
    rw [hCost0, sub_zero] at hDet
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty v),
      Finset.sum_empty, add_zero, tripCost_singleton]
    exact hDet
  | v :: w :: rest, hNd, hNo0 => by
    have hvNot : v ∉ (w :: rest).toFinset := by
      simpa using (List.nodup_cons.mp hNd).1
    have ih := sum_toFinset_minDetour_le_tripCost hCost0 (w :: rest)
      (List.nodup_cons.mp hNd).2 fun u hu ↦ hNo0 u (List.mem_cons_of_mem v hu)
    have hv0 : v ≠ 0 := hNo0 v List.mem_cons_self
    have hvw : v ≠ w := fun hEq ↦ hvNot (by simp [hEq])
    have hDet := minDetour_le I hv0.symm hvw.symm
    have hIns := tripCost_insert_identity I.cost [] (w :: rest) (by simp) v
    simp only [List.nil_append, List.getLast_singleton, List.cons_append,
      List.head_cons] at hIns
    rw [List.toFinset_cons, Finset.sum_insert hvNot]
    linarith

/-- For every routing instance and every well-formed cluster `H = ∅` or `0 ∈ H ∧ 2 ≤ H.card`,
the sum of minimum insertion detours over all customer nodes `H.erase 0` bounds
`clusterOptimalCost I H` from below (valid for all `n : ℕ`, including `n = 1`). -/
theorem sum_minDetour_erase_zero_le_clusterOptimalCost {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {H : Finset (Fin (n + 1))}
    (hH : H = ∅ ∨ (0 ∈ H ∧ 2 ≤ H.card)) :
    ∑ i ∈ H.erase 0, minDetour I i ≤ clusterOptimalCost I H := by
  rcases hH with rfl | ⟨h0H, hCard⟩
  · simp
  · obtain ⟨route, hTour, hOpt, _⟩ :=
      exists_optimal_clusterTour (exists_isClusterTour_of_acyclic hWF.2.2.2.2.2.2 h0H hCard)
    rcases hTour with ⟨hE, _⟩ | ⟨_, _, hNo0, hNd, hMem, _⟩
    · simp [hE] at hCard
    · have hFin : route.toFinset = H.erase 0 := by
        ext v; rw [List.mem_toFinset]; exact hMem v
      rw [← hOpt, ← hFin]
      exact sum_toFinset_minDetour_le_tripCost (hWF.2.2.2.2.1 0) route hNd hNo0

private lemma minDetour_zero_add_sum_toFinset_le_tripCost {n : ℕ} (hn : 2 ≤ n)
    (I : RoutingInstance n) :
    ∀ route : List (Fin (n + 1)), route ≠ [] → route.Nodup → (∀ v ∈ route, v ≠ 0) →
      minDetour I 0 + ∑ i ∈ route.toFinset, minDetour I i ≤ tripCost I.cost route
  | [], hNe, _, _ => (hNe rfl).elim
  | [v], _, _, hNo0 => by
    have hv0 : v ≠ 0 := hNo0 v (by simp)
    have hSubCard : ({0, v} : Finset (Fin (n + 1))).card <
        (Finset.univ : Finset (Fin (n + 1))).card := by
      have h2 : ({0, v} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hSubCard
    have hw0 : w ≠ 0 := fun h ↦ hwNot (by simp [h])
    have hwv : w ≠ v := fun h ↦ hwNot (by simp [h])
    have hDet0 := minDetour_le I hv0 hw0
    have hDetV := minDetour_le I hv0.symm hwv
    simp [tripCost_singleton]
    linarith
  | v :: w :: rest, _, hNd, hNo0 => by
    have hvNot : v ∉ (w :: rest).toFinset := by
      simpa using (List.nodup_cons.mp hNd).1
    have ih := minDetour_zero_add_sum_toFinset_le_tripCost hn I (w :: rest) (by simp)
      (List.nodup_cons.mp hNd).2 fun u hu ↦ hNo0 u (List.mem_cons_of_mem v hu)
    have hv0 : v ≠ 0 := hNo0 v List.mem_cons_self
    have hvw : v ≠ w := fun hEq ↦ hvNot (by simp [hEq])
    have hDet := minDetour_le I hv0.symm hvw.symm
    have hIns := tripCost_insert_identity I.cost [] (w :: rest) (by simp) v
    simp only [List.nil_append, List.getLast_singleton, List.cons_append,
      List.head_cons] at hIns
    rw [List.toFinset_cons, Finset.sum_insert hvNot]
    linarith

/-- Whenever `2 ≤ n` and `I` is well-formed, the sum of `minDetour I i` over the entire cluster
`H` (including depot `0`) bounds `clusterOptimalCost I H` from below whenever `H = ∅` or
`0 ∈ H ∧ 2 ≤ H.card`. (Fails when `n = 1` and `H = {0, 1}` because `minDetour I 0 =
minDetour I 1 = I.cost 0 1 + I.cost 1 0`.) -/
theorem sum_minDetour_le_clusterOptimalCost {n : ℕ} (hn : 2 ≤ n) {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {H : Finset (Fin (n + 1))}
    (hH : H = ∅ ∨ (0 ∈ H ∧ 2 ≤ H.card)) :
    ∑ i ∈ H, minDetour I i ≤ clusterOptimalCost I H := by
  rcases hH with rfl | ⟨h0H, hCard⟩
  · simp
  · obtain ⟨route, hTour, hOpt, _⟩ :=
      exists_optimal_clusterTour (exists_isClusterTour_of_acyclic hWF.2.2.2.2.2.2 h0H hCard)
    rcases hTour with ⟨hE, _⟩ | ⟨_, _, hNo0, hNd, hMem, _⟩
    · simp [hE] at hCard
    · have hFin : route.toFinset = H.erase 0 := by
        ext v; rw [List.mem_toFinset]; exact hMem v
      have hRouteNe : route ≠ [] := by
        intro hNil
        have hErEmpty : H.erase 0 = ∅ := by rw [← hFin, hNil]; simp
        have := Finset.card_erase_of_mem h0H
        rw [hErEmpty, Finset.card_empty] at this
        omega
      have hSplit : ∑ i ∈ H, minDetour I i = minDetour I 0 + ∑ i ∈ H.erase 0, minDetour I i := by
        rw [← Finset.add_sum_erase H (minDetour I) h0H]
      rw [hSplit, ← hFin, ← hOpt]
      exact minDetour_zero_add_sum_toFinset_le_tripCost hn I route hRouteNe hNd hNo0

private lemma sublist_erase_of_notMem {α : Type*} {sub L₁ L₂ : List α} {x : α}
    (hx : x ∉ sub) (hsub : sub <+ L₁ ++ x :: L₂) : sub <+ L₁ ++ L₂ := by
  induction L₁ generalizing sub with
  | nil =>
    simp only [List.nil_append] at hsub ⊢
    cases hsub with
    | cons _ hs => exact hs
    | cons_cons _ _ => exact (hx List.mem_cons_self).elim
  | cons a as ih =>
    simp only [List.cons_append] at hsub ⊢
    cases hsub with
    | cons _ hs => exact List.Sublist.cons a (ih hx hs)
    | cons_cons _ hs =>
      exact List.Sublist.cons_cons a (ih (fun h ↦ hx (List.mem_cons_of_mem a h)) hs)

private lemma list_split_of_mem {α : Type*} :
    ∀ {L : List α} {x : α}, x ∈ L → ∃ L₁ L₂, L = L₁ ++ x :: L₂
  | [], _, hx => by simp at hx
  | a :: as, x, hx => by
    classical
    by_cases hax : a = x
    · subst hax; exact ⟨[], as, rfl⟩
    · have hxas : x ∈ as := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      obtain ⟨L₁, L₂, rfl⟩ := list_split_of_mem hxas
      exact ⟨a :: L₁, L₂, rfl⟩

private lemma tripCost_sublist_add_sdiff_minDetour_le {n : ℕ} (I : RoutingInstance n) :
    ∀ (k : ℕ) (sub L : List (Fin (n + 1))),
      L.length = k → sub <+ L → sub ≠ [] → L.Nodup → (∀ v ∈ L, v ≠ 0) →
      tripCost I.cost sub + ∑ i ∈ L.toFinset \ sub.toFinset, minDetour I i ≤ tripCost I.cost L := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro sub L hLen hsub hSubNe hNd hNo0
    by_cases hDiffEmpty : L.toFinset \ sub.toFinset = ∅
    · have hSubFin : L.toFinset ⊆ sub.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hDiffEmpty
      have hLenLe : L.length ≤ sub.length := by
        rw [← List.toFinset_card_of_nodup hNd, ← List.toFinset_card_of_nodup (hNd.sublist hsub)]
        exact Finset.card_le_card hSubFin
      have hEq : sub = L := hsub.eq_of_length_le hLenLe
      rw [hDiffEmpty, Finset.sum_empty, add_zero, hEq]
    · obtain ⟨x, hxDiff⟩ := Finset.nonempty_iff_ne_empty.mpr hDiffEmpty
      rcases Finset.mem_sdiff.mp hxDiff with ⟨hxLFin, hxSubFin⟩
      have hxL : x ∈ L := List.mem_toFinset.mp hxLFin
      have hxSub : x ∉ sub := fun h ↦ hxSubFin (List.mem_toFinset.mpr h)
      obtain ⟨L₁, L₂, rfl⟩ := list_split_of_mem hxL
      have hSub' : sub <+ L₁ ++ L₂ := sublist_erase_of_notMem hxSub hsub
      have hL'Ne : L₁ ++ L₂ ≠ [] := fun hNil ↦ hSubNe (List.sublist_nil.mp (hNil ▸ hSub'))
      have hL'Nd : (L₁ ++ L₂).Nodup := hNd.sublist
        (List.Sublist.append (List.Sublist.refl L₁) (List.sublist_cons_self x L₂))
      have hL'No0 : ∀ v ∈ L₁ ++ L₂, v ≠ 0 := fun v hv ↦ by
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hNo0 v (List.mem_append_left _ hv1)
        · exact hNo0 v (List.mem_append_right _ (List.mem_cons_of_mem x hv2))
      have hLt : (L₁ ++ L₂).length < k := by
        rw [← hLen]
        simp
      have hIH := ih (L₁ ++ L₂).length hLt sub (L₁ ++ L₂) rfl hSub' hSubNe hL'Nd hL'No0
      have hxNot1 : x ∉ L₁ := by
        intro h1
        have hNd' := List.nodup_append.mp hNd
        exact hNd'.2.2 x h1 x List.mem_cons_self rfl
      have hxNot2 : x ∉ L₂ := by
        intro h2
        have hNd' := (List.nodup_append.mp hNd).2.1
        exact (List.nodup_cons.mp hNd').1 h2
      have hL'ToFin : (L₁ ++ L₂).toFinset \ sub.toFinset =
          ((L₁ ++ x :: L₂).toFinset \ sub.toFinset).erase x := by
        ext v
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_cons,
          Finset.mem_erase]
        constructor
        · rintro ⟨hv, hvNot⟩
          refine ⟨fun hvx ↦ ?_, Or.elim hv Or.inl fun h ↦ Or.inr (Or.inr h), hvNot⟩
          subst hvx
          exact hv.elim hxNot1 hxNot2
        · rintro ⟨hvx, hv, hvNot⟩
          refine ⟨hv.elim Or.inl fun h ↦ Or.inr (h.resolve_left hvx), hvNot⟩
      have hSplitSum : ∑ i ∈ (L₁ ++ x :: L₂).toFinset \ sub.toFinset, minDetour I i =
          minDetour I x + ∑ i ∈ (L₁ ++ L₂).toFinset \ sub.toFinset, minDetour I i := by
        rw [hL'ToFin, ← Finset.add_sum_erase _ (minDetour I) hxDiff]
      have hx0 : x ≠ 0 := hNo0 x hxL
      let g := (0 :: L₁).getLast (by simp)
      let o := (L₂ ++ [0]).head (by simp)
      have hgNe : g ≠ x := by
        have hgMem : g ∈ 0 :: L₁ := List.getLast_mem (by simp)
        rcases List.mem_cons.mp hgMem with hg0 | hg1
        · exact hg0 ▸ hx0.symm
        · exact fun h ↦ hxNot1 (h ▸ hg1)
      have hoNe : o ≠ x := by
        have hoMem : o ∈ L₂ ++ [0] := List.head_mem (by simp)
        rcases List.mem_append.mp hoMem with ho2 | ho0
        · exact fun h ↦ hxNot2 (h ▸ ho2)
        · rw [List.mem_singleton] at ho0
          exact ho0 ▸ hx0.symm
      have hDet := minDetour_le I hgNe hoNe
      have hIns := tripCost_insert_identity I.cost L₁ L₂ hL'Ne x
      dsimp only at hIns
      change tripCost I.cost (L₁ ++ x :: L₂) + I.cost g o =
        tripCost I.cost (L₁ ++ L₂) + I.cost g x + I.cost x o at hIns
      linarith

private lemma isClusterTour_to_transGen_respect {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hM : IsMasterAssignment I x u) (r : Fin I.maxTrips)
    {route : List (Fin (n + 1))} (hTour : IsClusterTour I (masterCluster x r) route)
    (hAcyc : IsAcyclicAndPred I.andPred) :
    ∀ ⦃a b : Fin (n + 1)⦄, a ∈ route → b ∈ route →
      Relation.TransGen (fun u v ↦ u ∈ I.andPred v) a b → route.idxOf a < route.idxOf b := by
  have hNoZeroEdge : ∀ u v, u ∈ I.andPred v → u ≠ 0 ∧ v ≠ 0 := fun u v huv ↦ by
    refine ⟨fun hu0 ↦ hAcyc.2.1 v (hu0 ▸ huv), fun hv0 ↦ ?_⟩
    rw [hv0, hAcyc.1] at huv
    exact Finset.notMem_empty u huv
  have hTripMono : ∀ ⦃a b : Fin (n + 1)⦄,
      Relation.TransGen (fun u v ↦ u ∈ I.andPred v) a b →
      ∀ r_a r_b, a ∈ masterCluster x r_a → b ∈ masterCluster x r_b → r_a ≤ r_b := by
    intro a b hab
    induction hab with
    | @single b hab =>
      intro r_a r_b ha hb
      have hb0 := (hNoZeroEdge a b hab).2
      have ha0 := (hNoZeroEdge a b hab).1
      have hSum := hM.2.2.2.2.2.2.2 b (mem_customerFinset_iff.mpr hb0) a hab r_b
      rw [mem_masterCluster_iff.mp hb] at hSum
      by_contra hNotLe
      obtain ⟨_, _, hUniq⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr ha0)
      have hZero : ∑ k ∈ Finset.univ.filter (· ≤ r_b), x a k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (hM.1 a k).resolve_right fun h1 ↦ by
          have hkEq := (hUniq k (mem_masterCluster_iff.mpr h1)).trans (hUniq r_a ha).symm
          exact hNotLe (hkEq ▸ (Finset.mem_filter.mp hk).2)
      linarith
    | @tail b c hbc hab ih =>
      intro r_a r_c ha hc
      have hb0 := (hNoZeroEdge b c hab).1
      obtain ⟨r_b, hb, _⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr hb0)
      have hc0 := (hNoZeroEdge b c hab).2
      have hSum := hM.2.2.2.2.2.2.2 c (mem_customerFinset_iff.mpr hc0) b hab r_c
      rw [mem_masterCluster_iff.mp hc] at hSum
      have hbcLe : r_b ≤ r_c := by
        by_contra hNotLe
        obtain ⟨_, _, hUniq⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr hb0)
        have hZero : ∑ k ∈ Finset.univ.filter (· ≤ r_c), x b k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ (hM.1 b k).resolve_right fun h1 ↦ by
            have hkEq := (hUniq k (mem_masterCluster_iff.mpr h1)).trans (hUniq r_b hb).symm
            exact hNotLe (hkEq ▸ (Finset.mem_filter.mp hk).2)
        linarith
      exact le_trans (ih r_a r_b ha hb) hbcLe
  rcases hTour with ⟨_, rfl⟩ | ⟨_, _, hNo0, _, hMem, hResp⟩
  · intro a _ ha; simp at ha
  · have hMemCluster : ∀ ⦃v⦄, v ∈ route → v ∈ masterCluster x r := fun v hv ↦
      Finset.mem_of_mem_erase ((hMem v).mp hv)
    intro a b ha hb hab
    induction hab with
    | @single b hab => exact hResp ha hb hab
    | @tail c b hac hcb ih =>
      have hc0 : c ≠ 0 := (hNoZeroEdge c b hcb).1
      obtain ⟨r_c, hcMem, _⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr hc0)
      have hrc1 := hTripMono hac r r_c (hMemCluster ha) hcMem
      have hrc2 := hTripMono (Relation.TransGen.single hcb) r_c r hcMem (hMemCluster hb)
      have hrcEq : r_c = r := le_antisymm hrc2 hrc1
      have hcRoute : c ∈ route := (hMem c).mpr (Finset.mem_erase.mpr ⟨hc0, hrcEq ▸ hcMem⟩)
      exact lt_trans (ih hcRoute) (hResp hcRoute hb hcb)

private lemma idxOf_lt_of_sublist_nodup' {α : Type*} [DecidableEq α]
    {sub L : List α} (hsub : sub <+ L) (hnodup : L.Nodup) {e s : α}
    (he : e ∈ sub) (hs : s ∈ sub) (hlt : L.idxOf e < L.idxOf s) :
    sub.idxOf e < sub.idxOf s := by
  induction hsub with
  | slnil => simp at he
  | @cons l₁ l₂ a hsub ih =>
    rcases List.nodup_cons.mp hnodup with ⟨haL₂, hnodup₂⟩
    have hene : e ≠ a := fun h ↦ haL₂ (h ▸ hsub.subset he)
    have hsne : s ≠ a := fun h ↦ haL₂ (h ▸ hsub.subset hs)
    rw [List.idxOf_cons_ne _ hene.symm, List.idxOf_cons_ne _ hsne.symm] at hlt
    exact ih hnodup₂ he hs (Nat.lt_of_succ_lt_succ hlt)
  | @cons_cons l₁ l₂ a hsub ih =>
    rcases List.nodup_cons.mp hnodup with ⟨haL₂, hnodup₂⟩
    by_cases hea : e = a
    · subst hea
      have hsne : s ≠ e := by
        intro hse
        subst hse
        exact Nat.lt_irrefl _ hlt
      rcases List.mem_cons.mp hs with rfl | hs₁
      · exact (hsne rfl).elim
      · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hsne.symm]
        exact Nat.zero_lt_succ _
    · rcases List.mem_cons.mp he with rfl | he₁
      · exact (hea rfl).elim
      · by_cases hsa : s = a
        · subst hsa
          rw [List.idxOf_cons_self] at hlt
          exact (Nat.not_lt_zero _ hlt).elim
        · rcases List.mem_cons.mp hs with rfl | hs₁
          · exact (hsa rfl).elim
          · rw [List.idxOf_cons_ne _ (Ne.symm hea), List.idxOf_cons_ne _ (Ne.symm hsa)] at hlt ⊢
            exact Nat.succ_lt_succ (ih hnodup₂ he₁ hs₁ (Nat.lt_of_succ_lt_succ hlt))

private lemma trip_window_sum_le {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) {H : Finset (Fin (n + 1))} (h3 : 3 ≤ H.card) (h0H : 0 ∈ H) :
    ∀ (prev : Fin (n + 1)) (L : List (Fin (n + 1))) (hNe : L ≠ []),
      L.Nodup → prev ≠ 0 → prev ∉ L → prev ∈ H →
      (∀ v ∈ L, v ∈ H.erase 0) →
      I.cost prev (L.head hNe) + chainCost I.cost L + I.cost (L.getLast hNe) 0 ≤
        ∑ v ∈ L.toFinset, twoMaxBound I.cost H v
  | _, [], hNe, _, _, _, _, _ => (hNe rfl).elim
  | prev, [v], _, _, hPrev0, hPrevNot, hPrevH, hvH => by
    have hvEr := hvH v List.mem_cons_self
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hvEr).1
    have hPrevNeV : prev ≠ v := fun h ↦ hPrevNot (by simp [h])
    have h0Mem : (0 : Fin (n + 1)) ∈ H.erase v := Finset.mem_erase.mpr ⟨hv0.symm, h0H⟩
    have hPrevMem : prev ∈ H.erase v := Finset.mem_erase.mpr ⟨hPrevNeV, hPrevH⟩
    have hBound := add_le_max1ArcCost_add_max2ArcCost I.cost (i := v) hPrevMem h0Mem hPrev0
    rw [← twoMaxBound_eq_max1_add_max2 I.cost h3 v] at hBound
    have hSymm : I.cost prev v = I.cost v prev := hMet.2.1 prev v
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty v),
      Finset.sum_empty, add_zero]
    simp only [List.head_cons, chainCost_singleton, List.getLast_singleton, add_zero]
    linarith
  | prev, x :: y :: rest, _, hNd, _, hPrevNot, hPrevH, hvH => by
    rcases List.nodup_cons.mp hNd with ⟨hxNotTail, hNdTail⟩
    have hxEr := hvH x List.mem_cons_self
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxEr).1
    have hxH : x ∈ H := (Finset.mem_erase.mp hxEr).2
    have hyEr := hvH y (List.mem_cons_of_mem x List.mem_cons_self)
    have hyH : y ∈ H := (Finset.mem_erase.mp hyEr).2
    have hPrevNeX : prev ≠ x := fun h ↦ hPrevNot (by simp [h])
    have hPrevNeY : prev ≠ y := fun h ↦ hPrevNot (by simp [h])
    have hyNeX : y ≠ x := fun h ↦ hxNotTail (by simp [h])
    have hPrevMem : prev ∈ H.erase x := Finset.mem_erase.mpr ⟨hPrevNeX, hPrevH⟩
    have hyMem : y ∈ H.erase x := Finset.mem_erase.mpr ⟨hyNeX, hyH⟩
    have hBoundX := add_le_max1ArcCost_add_max2ArcCost I.cost (i := x) hPrevMem hyMem hPrevNeY
    rw [← twoMaxBound_eq_max1_add_max2 I.cost h3 x] at hBoundX
    have hSymm : I.cost prev x = I.cost x prev := hMet.2.1 prev x
    have hCostNN : 0 ≤ I.cost x y := hMet.1.2.2.2.2.2.1 x y
    have ih := trip_window_sum_le hMet h3 h0H x (y :: rest) (List.cons_ne_nil y rest)
      hNdTail hx0 hxNotTail hxH fun u hu ↦ hvH u (List.mem_cons_of_mem x hu)
    have hxNotFin : x ∉ (y :: rest).toFinset := by simpa using hxNotTail
    rw [List.toFinset_cons, Finset.sum_insert hxNotFin]
    simp only [List.head_cons, chainCost_cons_cons,
      List.getLast_cons (List.cons_ne_nil y rest)] at ih ⊢
    linarith

private lemma tripCost_le_sum_twoMaxBound_erase_zero {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) {H : Finset (Fin (n + 1))} (h0H : 0 ∈ H) (hCard : 2 ≤ H.card)
    {route : List (Fin (n + 1))} (hTour : IsClusterTour I H route) :
    tripCost I.cost route ≤ ∑ v ∈ H.erase 0, twoMaxBound I.cost H v := by
  rcases hTour with ⟨hE, _⟩ | ⟨_, _, hNo0, hNd, hMem, _⟩
  · subst hE; simp at hCard
  · have hFin : route.toFinset = H.erase 0 := by ext v; rw [List.mem_toFinset]; exact hMem v
    have hLen : route.length = (H.erase 0).card := by
      rw [← List.toFinset_card_of_nodup hNd, hFin]
    rw [← hFin]
    by_cases h3 : 3 ≤ H.card
    · have hEr2 : 2 ≤ route.length := by rw [hLen, Finset.card_erase_of_mem h0H]; omega
      match route with
      | [] | [_] => simp at hEr2
      | x :: y :: rest =>
        rcases List.nodup_cons.mp hNd with ⟨hxNotTail, hNdTail⟩
        have hxEr := (hMem x).mp List.mem_cons_self
        have hyEr := (hMem y).mp (List.mem_cons_of_mem x List.mem_cons_self)
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxEr).1
        have hxH : x ∈ H := (Finset.mem_erase.mp hxEr).2
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyEr).1
        have hyH : y ∈ H := (Finset.mem_erase.mp hyEr).2
        have hyNeX : y ≠ x := fun h ↦ hxNotTail (by simp [h])
        have h0Mem : (0 : Fin (n + 1)) ∈ H.erase x := Finset.mem_erase.mpr ⟨hx0.symm, h0H⟩
        have hyMem : y ∈ H.erase x := Finset.mem_erase.mpr ⟨hyNeX, hyH⟩
        have hBoundX :=
          add_le_max1ArcCost_add_max2ArcCost I.cost (i := x) h0Mem hyMem hy0.symm
        rw [← twoMaxBound_eq_max1_add_max2 I.cost h3 x] at hBoundX
        have hSymm : I.cost 0 x = I.cost x 0 := hMet.2.1 0 x
        have hCostNN : 0 ≤ I.cost x y := hMet.1.2.2.2.2.2.1 x y
        have hTail := trip_window_sum_le hMet h3 h0H x (y :: rest) (List.cons_ne_nil y rest)
          hNdTail hx0 hxNotTail hxH fun u hu ↦ (hMem u).mp (List.mem_cons_of_mem x hu)
        simp only [List.head_cons] at hTail
        have hxNotFin : x ∉ (y :: rest).toFinset := by simpa using hxNotTail
        rw [tripCost_cons_cons, List.toFinset_cons, Finset.sum_insert hxNotFin]
        linarith
    · have hLt3 : H.card < 3 := not_le.mp h3
      have hLen1 : route.length = 1 := by rw [hLen, Finset.card_erase_of_mem h0H]; omega
      match route with
      | [v] =>
        have hvEr := (hMem v).mp List.mem_cons_self
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hvEr).1
        have h0Mem : (0 : Fin (n + 1)) ∈ H.erase v := Finset.mem_erase.mpr ⟨hv0.symm, h0H⟩
        have hMax1 := le_max1ArcCost I.cost (i := v) h0Mem
        have hSymm : I.cost 0 v = I.cost v 0 := hMet.2.1 0 v
        have hTW := twoMaxBound_eq_two_mul_max1 I.cost hLt3 v
        rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty v),
          Finset.sum_empty, add_zero, tripCost_singleton, hTW]
        linarith
      | [] | _ :: _ :: _ => simp at hLen1

private lemma exists_minimal_in_finset' {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} (hAcyc : IsAcyclicAndPred andPred)
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ Relation.TransGen (fun a b ↦ a ∈ andPred b) x m := by
  classical
  by_contra hNoMin
  push Not at hNoMin
  let R := fun a b : Fin (n + 1) ↦ Relation.TransGen (fun u v ↦ u ∈ andPred v) a b
  have hStep : ∀ y : S, ∃ x : S, R x.1 y.1 := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, hxy⟩ := hNoMin y hy
    exact ⟨⟨x, hx⟩, hxy⟩
  choose f hf using hStep
  rcases hS with ⟨s₀, hs₀⟩
  let g : ℕ → S := fun k ↦ f^[k] ⟨s₀, hs₀⟩
  have hIter : ∀ d k, d ≠ 0 → R (g (k + d)).1 (g k).1 := fun d ↦ by
    induction d with
    | zero => intro _ hd; exact (hd rfl).elim
    | succ d ih =>
      intro k _
      by_cases hd0 : d = 0
      · subst hd0
        change R (f^[k + 1] ⟨s₀, hs₀⟩).1 (f^[k] ⟨s₀, hs₀⟩).1
        rw [Function.iterate_succ_apply']
        exact hf (f^[k] ⟨s₀, hs₀⟩)
      · have h1 : R (g (k + d + 1)).1 (g (k + d)).1 := by
          change R (f^[k + d + 1] ⟨s₀, hs₀⟩).1 (f^[k + d] ⟨s₀, hs₀⟩).1
          rw [Function.iterate_succ_apply']
          exact hf (f^[k + d] ⟨s₀, hs₀⟩)
        have h2 : R (g (k + d)).1 (g k).1 := ih k hd0
        rw [show k + (d + 1) = k + d + 1 by omega]
        exact Relation.TransGen.trans h1 h2
  let gFin : Fin (Fintype.card S + 1) → S := fun t ↦ g t.1
  have hNotInj : ¬ Function.Injective gFin := fun hInj ↦ by
    have hle := Fintype.card_le_of_injective gFin hInj
    simp at hle
  rw [Function.Injective] at hNotInj
  push Not at hNotInj
  obtain ⟨t₁, t₂, hEq, hNe⟩ := hNotInj
  have hValNe : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hNe
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · exact this t₂ t₁ hEq.symm hNe.symm hValNe.symm
      (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hValNe.symm)
  have hd : t₂.1 - t₁.1 ≠ 0 := by omega
  have hCycle : R (g t₂.1).1 (g t₁.1).1 := by
    rw [show t₂.1 = t₁.1 + (t₂.1 - t₁.1) by omega]
    exact hIter (t₂.1 - t₁.1) t₁.1 hd
  rw [congrArg Subtype.val hEq.symm] at hCycle
  exact hAcyc.2.2 (g t₁.1).1 hCycle

private lemma prepend_minimal_ok {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} {S : Finset (Fin (n + 1))}
    {m : Fin (n + 1)} {L' : List (Fin (n + 1))}
    (hmS : m ∈ S) (hNd' : L'.Nodup) (hMem' : ∀ v, v ∈ L' ↔ v ∈ S.erase m)
    (hmMin : ∀ x ∈ S, ¬ Relation.TransGen (fun u v ↦ u ∈ andPred v) x m)
    (hOrd' : ∀ a ∈ L', ∀ b ∈ L',
      Relation.TransGen (fun u v ↦ u ∈ andPred v) a b → L'.idxOf a < L'.idxOf b) :
    (m :: L').Nodup ∧ (∀ v, v ∈ m :: L' ↔ v ∈ S) ∧
      ∀ a ∈ m :: L', ∀ b ∈ m :: L',
        Relation.TransGen (fun u v ↦ u ∈ andPred v) a b →
        (m :: L').idxOf a < (m :: L').idxOf b := by
  have hmNotL' : m ∉ L' := by rw [hMem']; exact Finset.notMem_erase m S
  refine ⟨List.nodup_cons.mpr ⟨hmNotL', hNd'⟩, fun v ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [List.mem_cons, hMem', Finset.mem_erase]
    by_cases hvm : v = m
    · subst hvm; simp [hmS]
    · simp [hvm]
  · have haS : a ∈ S := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hmS
      · exact Finset.mem_of_mem_erase ((hMem' a).mp ha')
    have hbm : b ≠ m := fun hEq ↦ hmMin a haS (hEq ▸ hab)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hbm rfl).elim
    · by_cases ham : a = m
      · subst ham
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbm.symm]
        exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact (ham rfl).elim
        · rw [List.idxOf_cons_ne _ (Ne.symm ham), List.idxOf_cons_ne _ (Ne.symm hbm)]
          exact Nat.succ_lt_succ (hOrd' a ha' b hb' hab)

private lemma exists_tour_extending_sublist {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} (hAcyc : IsAcyclicAndPred andPred) :
    ∀ k : ℕ, ∀ (S : Finset (Fin (n + 1))) (sub : List (Fin (n + 1))),
      S.card = k → sub.Nodup → sub.toFinset ⊆ S →
      (∀ a ∈ sub, ∀ b ∈ sub,
        Relation.TransGen (fun u v ↦ u ∈ andPred v) a b → sub.idxOf a < sub.idxOf b) →
      ∃ L : List (Fin (n + 1)),
        L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧ sub <+ L ∧
        ∀ a ∈ L, ∀ b ∈ L,
          Relation.TransGen (fun u v ↦ u ∈ andPred v) a b → L.idxOf a < L.idxOf b := by
  classical
  intro k
  induction k with
  | zero =>
    intro S sub hCard _ hSub _
    have hSE : S = ∅ := Finset.card_eq_zero.mp hCard
    subst hSE
    cases sub with
    | nil => exact ⟨[], List.nodup_nil, by simp, List.Sublist.slnil, fun _ ha ↦ by simp at ha⟩
    | cons a _ => exact absurd (hSub (by simp)) (Finset.notMem_empty a)
  | succ k ih =>
    intro S sub hCard hSubNd hSubSet hSubOrd
    cases sub with
    | nil =>
      have hSNe : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmMin⟩ := exists_minimal_in_finset' hAcyc hSNe
      have hCard' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS, hCard]; omega
      obtain ⟨L', hNd', hMem', _, hOrd'⟩ := ih (S.erase m) [] hCard' List.nodup_nil
        (Finset.empty_subset _) (fun _ ha ↦ by simp at ha)
      obtain ⟨hNd, hMem, hOrd⟩ := prepend_minimal_ok hmS hNd' hMem' hmMin hOrd'
      exact ⟨m :: L', hNd, hMem, List.nil_sublist _, hOrd⟩
    | cons s sub' =>
      let R := S \ (s :: sub').toFinset
      let P := R.filter fun r ↦ Relation.TransGen (fun u v ↦ u ∈ andPred v) r s
      by_cases hP : P.Nonempty
      · obtain ⟨m, hmP, hmMinP⟩ := exists_minimal_in_finset' hAcyc hP
        have hmR : m ∈ R := (Finset.mem_filter.mp hmP).1
        have hms : Relation.TransGen (fun u v ↦ u ∈ andPred v) m s :=
          (Finset.mem_filter.mp hmP).2
        have hmS : m ∈ S := (Finset.mem_sdiff.mp hmR).1
        have hmNotSub : m ∉ (s :: sub').toFinset := (Finset.mem_sdiff.mp hmR).2
        have hmMinS : ∀ x ∈ S, ¬ Relation.TransGen (fun u v ↦ u ∈ andPred v) x m := by
          intro x hxS hxm
          by_cases hxSub : x ∈ (s :: sub').toFinset
          · have hIdx := hSubOrd x (List.mem_toFinset.mp hxSub) s List.mem_cons_self
              (Relation.TransGen.trans hxm hms)
            simp at hIdx
          · exact hmMinP x (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hxS, hxSub⟩, Relation.TransGen.trans hxm hms⟩) hxm
        have hCard' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS, hCard]; omega
        have hSubSet' : (s :: sub').toFinset ⊆ S.erase m := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun hvm ↦ hmNotSub (hvm ▸ hv), hSubSet hv⟩
        obtain ⟨L', hNd', hMem', hSubL', hOrd'⟩ :=
          ih (S.erase m) (s :: sub') hCard' hSubNd hSubSet' hSubOrd
        obtain ⟨hNd, hMem, hOrd⟩ := prepend_minimal_ok hmS hNd' hMem' hmMinS hOrd'
        exact ⟨m :: L', hNd, hMem, List.Sublist.cons m hSubL', hOrd⟩
      · have hsS : s ∈ S := hSubSet (by simp)
        have hsMinS : ∀ x ∈ S, ¬ Relation.TransGen (fun u v ↦ u ∈ andPred v) x s := by
          intro x hxS hxs
          by_cases hxSub : x ∈ (s :: sub').toFinset
          · have hIdx := hSubOrd x (List.mem_toFinset.mp hxSub) s List.mem_cons_self hxs
            simp at hIdx
          · exact hP ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxSub⟩, hxs⟩⟩
        rcases List.nodup_cons.mp hSubNd with ⟨hsNotTail, hTailNd⟩
        have hCard' : (S.erase s).card = k := by rw [Finset.card_erase_of_mem hsS, hCard]; omega
        have hSubSet' : sub'.toFinset ⊆ S.erase s := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun hvs ↦ hsNotTail (hvs ▸ List.mem_toFinset.mp hv),
            hSubSet (by simp [List.mem_toFinset.mp hv])⟩
        have hTailOrd : ∀ a ∈ sub', ∀ b ∈ sub',
            Relation.TransGen (fun u v ↦ u ∈ andPred v) a b → sub'.idxOf a < sub'.idxOf b :=
          fun a ha b hb hab ↦ idxOf_lt_of_sublist_nodup' (List.sublist_cons_self s sub') hSubNd
            ha hb (hSubOrd a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb) hab)
        obtain ⟨L', hNd', hMem', hSubL', hOrd'⟩ :=
          ih (S.erase s) sub' hCard' hTailNd hSubSet' hTailOrd
        obtain ⟨hNd, hMem, hOrd⟩ := prepend_minimal_ok hsS hNd' hMem' hsMinS hOrd'
        exact ⟨s :: L', hNd, hMem, List.Sublist.cons_cons s hSubL', hOrd⟩

private lemma tripCost_insert_sublist_le_sum_twoMaxBound {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) {H : Finset (Fin (n + 1))} (h0H : 0 ∈ H) :
    ∀ (k : ℕ) (sub L : List (Fin (n + 1))),
      L.length = k → sub <+ L → sub ≠ [] → L.Nodup → (∀ v ∈ L, v ∈ H.erase 0) →
      tripCost I.cost L ≤
        tripCost I.cost sub + ∑ i ∈ L.toFinset \ sub.toFinset, twoMaxBound I.cost H i := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro sub L hLen hsub hSubNe hNd hMemH
    by_cases hDiffEmpty : L.toFinset \ sub.toFinset = ∅
    · have hSubFin : L.toFinset ⊆ sub.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hDiffEmpty
      have hLenLe : L.length ≤ sub.length := by
        rw [← List.toFinset_card_of_nodup hNd, ← List.toFinset_card_of_nodup (hNd.sublist hsub)]
        exact Finset.card_le_card hSubFin
      have hEq : sub = L := hsub.eq_of_length_le hLenLe
      rw [hDiffEmpty, Finset.sum_empty, add_zero, hEq]
    · obtain ⟨x, hxDiff⟩ := Finset.nonempty_iff_ne_empty.mpr hDiffEmpty
      rcases Finset.mem_sdiff.mp hxDiff with ⟨hxLFin, hxSubFin⟩
      have hxL : x ∈ L := List.mem_toFinset.mp hxLFin
      have hxSub : x ∉ sub := fun h ↦ hxSubFin (List.mem_toFinset.mpr h)
      obtain ⟨L₁, L₂, rfl⟩ := list_split_of_mem hxL
      have hSub' : sub <+ L₁ ++ L₂ := sublist_erase_of_notMem hxSub hsub
      have hL'Ne : L₁ ++ L₂ ≠ [] := fun hNil ↦ hSubNe (List.sublist_nil.mp (hNil ▸ hSub'))
      have hL'Nd : (L₁ ++ L₂).Nodup := hNd.sublist
        (List.Sublist.append (List.Sublist.refl L₁) (List.sublist_cons_self x L₂))
      have hL'MemH : ∀ v ∈ L₁ ++ L₂, v ∈ H.erase 0 := fun v hv ↦ by
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hMemH v (List.mem_append_left _ hv1)
        · exact hMemH v (List.mem_append_right _ (List.mem_cons_of_mem x hv2))
      have hLt : (L₁ ++ L₂).length < k := by rw [← hLen]; simp
      have hIH := ih (L₁ ++ L₂).length hLt sub (L₁ ++ L₂) rfl hSub' hSubNe hL'Nd hL'MemH
      have hxNot1 : x ∉ L₁ := fun h1 ↦ (List.nodup_append.mp hNd).2.2 x h1 x List.mem_cons_self rfl
      have hxNot2 : x ∉ L₂ := fun h2 ↦
        (List.nodup_cons.mp (List.nodup_append.mp hNd).2.1).1 h2
      have hL'ToFin : (L₁ ++ L₂).toFinset \ sub.toFinset =
          ((L₁ ++ x :: L₂).toFinset \ sub.toFinset).erase x := by
        ext v
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_cons,
          Finset.mem_erase]
        constructor
        · rintro ⟨hv, hvNot⟩
          refine ⟨fun hvx ↦ ?_, Or.elim hv Or.inl fun h ↦ Or.inr (Or.inr h), hvNot⟩
          subst hvx; exact hv.elim hxNot1 hxNot2
        · rintro ⟨hvx, hv, hvNot⟩
          exact ⟨hv.elim Or.inl fun h ↦ Or.inr (h.resolve_left hvx), hvNot⟩
      have hSplitSum : ∑ i ∈ (L₁ ++ x :: L₂).toFinset \ sub.toFinset, twoMaxBound I.cost H i =
          twoMaxBound I.cost H x +
            ∑ i ∈ (L₁ ++ L₂).toFinset \ sub.toFinset, twoMaxBound I.cost H i := by
        rw [hL'ToFin, ← Finset.add_sum_erase _ (twoMaxBound I.cost H) hxDiff]
      have hxEr := hMemH x hxL
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxEr).1
      have hxH : x ∈ H := (Finset.mem_erase.mp hxEr).2
      let g := (0 :: L₁).getLast (by simp)
      let o := (L₂ ++ [0]).head (by simp)
      have hgNe : g ≠ x := by
        rcases List.mem_cons.mp (List.getLast_mem (by simp : 0 :: L₁ ≠ [])) with hg0 | hg1
        · rw [show g = 0 from hg0]; exact hx0.symm
        · exact fun h ↦ hxNot1 (h ▸ hg1)
      have hoNe : o ≠ x := by
        rcases List.mem_append.mp (List.head_mem (by simp : L₂ ++ [0] ≠ [])) with ho2 | ho0
        · exact fun h ↦ hxNot2 (h ▸ ho2)
        · rw [List.mem_singleton] at ho0; rw [show o = 0 from ho0]; exact hx0.symm
      have hgH : g ∈ H := by
        rcases List.mem_cons.mp (List.getLast_mem (by simp : 0 :: L₁ ≠ [])) with hg0 | hg1
        · rw [show g = 0 from hg0]; exact h0H
        · exact (Finset.mem_erase.mp (hMemH g (List.mem_append_left _ hg1))).2
      have hoH : o ∈ H := by
        rcases List.mem_append.mp (List.head_mem (by simp : L₂ ++ [0] ≠ [])) with ho2 | ho0
        · exact (Finset.mem_erase.mp
            (hMemH o (List.mem_append_right _ (List.mem_cons_of_mem x ho2)))).2
        · rw [List.mem_singleton] at ho0; rw [show o = 0 from ho0]; exact h0H
      have hgoNe : g ≠ o := by
        by_cases hL₁Nil : L₁ = []
        · have hL₂Ne : L₂ ≠ [] := by simpa [hL₁Nil] using hL'Ne
          have hg0 : g = 0 := by simp [g, hL₁Nil]
          have ho2 : o ∈ L₂ := by
            obtain ⟨b, bs, hEq⟩ := List.exists_cons_of_ne_nil hL₂Ne
            simp [o, hEq]
          have ho0 : o ≠ 0 := (Finset.mem_erase.mp
            (hMemH o (List.mem_append_right _ (List.mem_cons_of_mem x ho2)))).1
          exact hg0 ▸ ho0.symm
        · by_cases hL₂Nil : L₂ = []
          · have ho0 : o = 0 := by simp [o, hL₂Nil]
            have hg1 : g ∈ L₁ := by
              have hMem := List.getLast_mem (by simp : 0 :: L₁ ≠ [])
              have hEqLast : g = L₁.getLast hL₁Nil := List.getLast_cons hL₁Nil
              rw [hEqLast]
              exact List.getLast_mem hL₁Nil
            have hg0 : g ≠ 0 := (Finset.mem_erase.mp (hMemH g (List.mem_append_left _ hg1))).1
            exact ho0 ▸ hg0
          · have hg1 : g ∈ L₁ := by
              change (0 :: L₁).getLast _ ∈ L₁
              rw [List.getLast_cons hL₁Nil]
              exact List.getLast_mem hL₁Nil
            have ho2 : o ∈ L₂ := by
              obtain ⟨b, bs, hEq⟩ := List.exists_cons_of_ne_nil hL₂Nil
              simp [o, hEq]
            intro hEq
            exact (List.nodup_append.mp hNd).2.2 g hg1 o (List.mem_cons_of_mem x ho2) hEq
      have hgMem : g ∈ H.erase x := Finset.mem_erase.mpr ⟨hgNe, hgH⟩
      have hoMem : o ∈ H.erase x := Finset.mem_erase.mpr ⟨hoNe, hoH⟩
      have hErCard2 : 2 ≤ (H.erase x).card := by
        have hSubPair : ({g, o} : Finset (Fin (n + 1))) ⊆ H.erase x := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hgMem
          · exact Finset.mem_singleton.mp hv' ▸ hoMem
        linarith [Finset.card_le_card hSubPair, Finset.card_pair hgoNe]
      have hCard3 : 3 ≤ H.card := by rw [Finset.card_erase_of_mem hxH] at hErCard2; omega
      have hBoundX :=
        add_le_max1ArcCost_add_max2ArcCost I.cost (i := x) hgMem hoMem hgoNe
      rw [← twoMaxBound_eq_max1_add_max2 I.cost hCard3 x] at hBoundX
      have hSymm : I.cost g x = I.cost x g := hMet.2.1 g x
      have hCostNN : 0 ≤ I.cost g o := hMet.1.2.2.2.2.2.1 g o
      have hIns := tripCost_insert_identity I.cost L₁ L₂ hL'Ne x
      dsimp only at hIns
      change tripCost I.cost (L₁ ++ x :: L₂) + I.cost g o =
        tripCost I.cost (L₁ ++ L₂) + I.cost g x + I.cost x o at hIns
      linarith

private lemma two_le_n_of_inactive_active {n : ℕ} {I : RoutingInstance n}
    {xBar x : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar u : Fin I.maxTrips → ℝ}
    (hBar : (xBar, uBar) ∈ masterActiveDomain I) (hDom : (x, u) ∈ masterActiveDomain I)
    {r : Fin I.maxTrips} (huBar0 : uBar r = 0) (hu1 : u r = 1) : 2 ≤ n := by
  rw [mem_masterActiveDomain_iff] at hBar hDom
  dsimp only at hBar hDom
  by_contra hLt
  have hLe1 : n ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hLt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLe1 with rfl | hn1
  · have hCard := hDom.2 r hu1
    have hLeCard : (masterCluster x r).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hLeCard
    omega
  · subst hn1
    have hc1 : (1 : Fin 2) ∈ customerFinset 1 := by
      rw [mem_customerFinset_iff]; decide
    obtain ⟨k, hkBar, _⟩ := hBar.1.existsUnique_trip_of_customer hc1
    have huk1 : uBar k = 1 := by
      have hx1 : xBar 1 k = 1 := mem_masterCluster_iff.mp hkBar
      have hLe := hBar.1.2.2.2.1 1 k
      rcases hBar.1.2.1 k with hk0 | hk1 <;> linarith
    have hkr : k ≠ r := fun hEq ↦ by rw [hEq, huBar0] at huk1; norm_num at huk1
    have hltKR : k < r := by
      rcases lt_or_gt_of_ne hkr with h | h
      · exact h
      · have := (isMasterAssignment_iff.mp hBar.1).2.2.2.2.2.2.1 r k h; linarith
    have huk : u k = 1 := by
      have := (isMasterAssignment_iff.mp hDom.1).2.2.2.2.2.2.1 k r hltKR
      rcases (isMasterAssignment_iff.mp hDom.1).2.1 k with hk0 | hk1 <;> linarith
    have h0k : 0 ∈ masterCluster x k := mem_masterCluster_iff.mpr ((hDom.1.2.2.1 k).trans huk)
    have h0r : 0 ∈ masterCluster x r := mem_masterCluster_iff.mpr ((hDom.1.2.2.1 r).trans hu1)
    have hErK : 1 ≤ ((masterCluster x k).erase 0).card := by
      rw [Finset.card_erase_of_mem h0k]; have := hDom.2 k huk; omega
    have hErR : 1 ≤ ((masterCluster x r).erase 0).card := by
      rw [Finset.card_erase_of_mem h0r]; have := hDom.2 r hu1; omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hErK
    obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hErR
    rcases Finset.mem_erase.mp hc₁ with ⟨hc₁0, hc₁K⟩
    rcases Finset.mem_erase.mp hc₂ with ⟨hc₂0, hc₂R⟩
    have hc₁Eq : c₁ = 1 := by fin_cases c₁ <;> [exact (hc₁0 rfl).elim; rfl]
    have hc₂Eq : c₂ = 1 := by fin_cases c₂ <;> [exact (hc₂0 rfl).elim; rfl]
    obtain ⟨_, _, hUniq⟩ := hDom.1.existsUnique_trip_of_customer hc1
    exact hkr ((hUniq k (hc₁Eq ▸ hc₁K)).trans (hUniq r (hc₂Eq ▸ hc₂R)).symm)

private lemma detourOptimalityCutFn_eq_sdiff {n : ℕ} (I : RoutingInstance n)
    {xBar x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hM : IsMasterAssignment I x u) (r : Fin I.maxTrips) :
    let Hbar := masterCluster xBar r
    let H := masterCluster x r
    detourOptimalityCutFn I Hbar r (x, u) =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar \ H, twoMaxBound I.cost Hbar i +
        ∑ i ∈ H \ Hbar, minDetour I i := by
  intro Hbar H
  have hSub1 : ∑ i ∈ Hbar, (1 - x i r) * twoMaxBound I.cost Hbar i =
      ∑ i ∈ Hbar \ H, twoMaxBound I.cost Hbar i := by
    rw [← Finset.sum_subset (Finset.sdiff_subset : Hbar \ H ⊆ Hbar)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiNot : i ∉ H := (Finset.mem_sdiff.mp hi).2
      rw [hM.apply_eq_ite_mem_masterCluster i r]; simp [H, hiNot]
    · intro i hiBar hiNotSdiff
      have hiH : i ∈ H := by_contra fun hiNot ↦ hiNotSdiff (Finset.mem_sdiff.mpr ⟨hiBar, hiNot⟩)
      rw [hM.apply_eq_ite_mem_masterCluster i r]; simp [H, hiH]
  have hSub2 : ∑ i ∈ Finset.univ \ Hbar, x i r * minDetour I i =
      ∑ i ∈ H \ Hbar, minDetour I i := by
    have hDiffSub : H \ Hbar ⊆ Finset.univ \ Hbar :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ H) (Finset.Subset.refl _)
    rw [← Finset.sum_subset hDiffSub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiH : i ∈ H := (Finset.mem_sdiff.mp hi).1
      rw [hM.apply_eq_ite_mem_masterCluster i r]; simp [H, hiH]
    · intro i hiU hiNotSdiff
      have hiNotH : i ∉ H := fun hiH ↦
        hiNotSdiff (Finset.mem_sdiff.mpr ⟨hiH, (Finset.mem_sdiff.mp hiU).2⟩)
      rw [hM.apply_eq_ite_mem_masterCluster i r]; simp [H, hiNotH]
  rw [detourOptimalityCutFn_apply, hSub1, hSub2]

/-- Global Benders optimality-cut validity of `detourOptimalityCutFn` on every metric routing
instance `I` and every generating allocation `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isBendersCut_detourOptimalityCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    Optimization.IsBendersCut (masterActiveDomain I)
      (fun p ↦ clusterOptimalCost I (masterCluster p.1 r))
      (detourOptimalityCutFn I (masterCluster xBar r) r) := by
  rw [Optimization.isBendersCut_iff]
  rintro ⟨x, u⟩ hDom
  dsimp only
  have hDomBar' := mem_masterActiveDomain_iff.mp hDomBar
  have hDom' := mem_masterActiveDomain_iff.mp hDom
  dsimp only at hDomBar' hDom'
  have hWF := hMet.1
  let Hbar := masterCluster xBar r
  let H := masterCluster x r
  rw [detourOptimalityCutFn_eq_sdiff I hDom'.1 r]
  change clusterOptimalCost I Hbar - ∑ i ∈ Hbar \ H, twoMaxBound I.cost Hbar i +
    ∑ i ∈ H \ Hbar, minDetour I i ≤ clusterOptimalCost I H
  rcases hDomBar'.1.2.1 r with huBar0 | huBar1
  · have hBarEmpty : Hbar = ∅ := by
      ext i; simp only [Hbar, mem_masterCluster_iff, Finset.notMem_empty, iff_false]
      linarith [hDomBar'.1.2.2.2.1 i r, hDomBar'.1.nonneg_x i r]
    rw [hBarEmpty, clusterOptimalCost_empty, Finset.empty_sdiff, Finset.sum_empty, sub_zero,
      Finset.sdiff_empty]
    rcases hDom'.1.2.1 r with hu0 | hu1
    · have hEmpty : H = ∅ := by
        ext i; simp only [H, mem_masterCluster_iff, Finset.notMem_empty, iff_false]
        linarith [hDom'.1.2.2.2.1 i r, hDom'.1.nonneg_x i r]
      simp [hEmpty]
    · have hn2 : 2 ≤ n := two_le_n_of_inactive_active hDomBar hDom huBar0 hu1
      have h0H : 0 ∈ H := mem_masterCluster_iff.mpr ((hDom'.1.2.2.1 r).trans hu1)
      rw [zero_add]
      exact sum_minDetour_le_clusterOptimalCost hn2 hWF (Or.inr ⟨h0H, hDom'.2 r hu1⟩)
  · have h0Bar : 0 ∈ Hbar := mem_masterCluster_iff.mpr ((hDomBar'.1.2.2.1 r).trans huBar1)
    have hCardBar : 2 ≤ Hbar.card := hDomBar'.2 r huBar1
    obtain ⟨routeBar, hTourBar, hOptBar, _⟩ := exists_optimal_clusterTour
      (exists_isClusterTour_of_acyclic hWF.2.2.2.2.2.2 h0Bar hCardBar)
    have hSumTwoMax := tripCost_le_sum_twoMaxBound_erase_zero hMet h0Bar hCardBar hTourBar
    rw [hOptBar] at hSumTwoMax
    rcases hDom'.1.2.1 r with hu0 | hu1
    · have hEmpty : H = ∅ := by
        ext i; simp only [H, mem_masterCluster_iff, Finset.notMem_empty, iff_false]
        linarith [hDom'.1.2.2.2.1 i r, hDom'.1.nonneg_x i r]
      rw [hEmpty, Finset.sdiff_empty, Finset.empty_sdiff, Finset.sum_empty, add_zero,
        clusterOptimalCost_empty, ← Finset.add_sum_erase Hbar (twoMaxBound I.cost Hbar) h0Bar]
      linarith [twoMaxBound_nonneg hWF.2.2.2.2.2.1 Hbar 0]
    · have h0H : 0 ∈ H := mem_masterCluster_iff.mpr ((hDom'.1.2.2.1 r).trans hu1)
      have hCardH : 2 ≤ H.card := hDom'.2 r hu1
      let φ₂ := H ∩ Hbar
      by_cases hPhi2Er : (φ₂.erase 0).Nonempty
      · obtain ⟨routeStar, hTourStar, hOptStar, _⟩ := exists_optimal_clusterTour
          (exists_isClusterTour_of_acyclic hWF.2.2.2.2.2.2 h0H hCardH)
        rcases hTourStar with ⟨hE, _⟩ | ⟨_, _, hStarNo0, hStarNd, hStarMem, hStarResp⟩
        · rw [hE] at hCardH; simp at hCardH
        · have hStarTour : IsClusterTour I H routeStar :=
            Or.inr ⟨h0H, hCardH, hStarNo0, hStarNd, hStarMem, hStarResp⟩
          let sub := routeStar.filter (· ∈ φ₂.erase 0)
          have hSubList : sub <+ routeStar := List.filter_sublist
          have hSubNd : sub.Nodup := hStarNd.sublist hSubList
          have hSubToFin : sub.toFinset = φ₂.erase 0 := by
            ext v; simp only [sub, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h ↦ h.2, fun hv ↦
              ⟨(hStarMem v).mpr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
                (Finset.mem_inter.mp (Finset.mem_erase.mp hv).2).1⟩), hv⟩⟩
          have hSubNe : sub ≠ [] := fun hNil ↦ by
            have hE : φ₂.erase 0 = ∅ := by rw [← hSubToFin, hNil]; simp
            exact hPhi2Er.ne_empty hE
          have hStarToFin : routeStar.toFinset = H.erase 0 := by
            ext v; rw [List.mem_toFinset]; exact hStarMem v
          have hDiff1 : routeStar.toFinset \ sub.toFinset = H \ Hbar := by
            rw [hStarToFin, hSubToFin]
            ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter, φ₂]
            exact ⟨fun ⟨⟨hv0, hvH⟩, hNot⟩ ↦ ⟨hvH, fun hvBar ↦ hNot ⟨hv0, hvH, hvBar⟩⟩,
              fun ⟨hvH, hvNotBar⟩ ↦
                ⟨⟨fun h0 ↦ hvNotBar (h0 ▸ h0Bar), hvH⟩, fun ⟨_, _, hvBar⟩ ↦ hvNotBar hvBar⟩⟩
          have hCutDown := tripCost_sublist_add_sdiff_minDetour_le I routeStar.length sub routeStar
            rfl hSubList hSubNe hStarNd hStarNo0
          rw [hDiff1, hOptStar] at hCutDown
          have hStarTrans := isClusterTour_to_transGen_respect hDom'.1 r hStarTour hWF.2.2.2.2.2.2
          have hSubTrans : ∀ a ∈ sub, ∀ b ∈ sub,
              Relation.TransGen (fun u v ↦ u ∈ I.andPred v) a b →
              sub.idxOf a < sub.idxOf b := fun a ha b hb hab ↦
            idxOf_lt_of_sublist_nodup' hSubList hStarNd ha hb
              (hStarTrans (hSubList.subset ha) (hSubList.subset hb) hab)
          have hSubSubBar : sub.toFinset ⊆ Hbar.erase 0 := by
            rw [hSubToFin]; intro v hv
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hv).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hv).2).2⟩
          obtain ⟨routeExt, hExtNd, hExtMem, hSubExt, hExtTrans⟩ :=
            exists_tour_extending_sublist hWF.2.2.2.2.2.2 (Hbar.erase 0).card (Hbar.erase 0) sub rfl
              hSubNd hSubSubBar hSubTrans
          have hExtNo0 : ∀ v ∈ routeExt, v ≠ 0 :=
            fun v hv ↦ (Finset.mem_erase.mp ((hExtMem v).mp hv)).1
          have hExtResp : RespectsPrecedenceOnList I.andPred routeExt := fun e s he hs hes ↦
            hExtTrans e he s hs (Relation.TransGen.single hes)
          have hExtTour : IsClusterTour I Hbar routeExt :=
            Or.inr ⟨h0Bar, hCardBar, hExtNo0, hExtNd, hExtMem, hExtResp⟩
          have hCostBarLe : clusterOptimalCost I Hbar ≤ tripCost I.cost routeExt :=
            clusterOptimalCost_le_of_isClusterTour hExtTour
          have hExtToFin : routeExt.toFinset = Hbar.erase 0 := by
            ext v; rw [List.mem_toFinset]; exact hExtMem v
          have hDiff3 : routeExt.toFinset \ sub.toFinset = Hbar \ H := by
            rw [hExtToFin, hSubToFin]
            ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter, φ₂]
            exact ⟨fun ⟨⟨hv0, hvBar⟩, hNot⟩ ↦ ⟨hvBar, fun hvH ↦ hNot ⟨hv0, hvH, hvBar⟩⟩,
              fun ⟨hvBar, hvNotH⟩ ↦
                ⟨⟨fun h0 ↦ hvNotH (h0 ▸ h0H), hvBar⟩, fun ⟨_, hvH, _⟩ ↦ hvNotH hvH⟩⟩
          have hCutUp := tripCost_insert_sublist_le_sum_twoMaxBound hMet h0Bar routeExt.length sub
            routeExt rfl hSubExt hSubNe hExtNd fun v hv ↦ (hExtMem v).mp hv
          rw [hDiff3] at hCutUp
          linarith
      · have hPhi2Sub : φ₂ ⊆ {0} := fun v hv ↦ by
          by_contra hv0
          exact hPhi2Er ⟨v, Finset.mem_erase.mpr ⟨by simpa using hv0, hv⟩⟩
        have hDiff1 : H \ Hbar = H.erase 0 := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
          refine ⟨fun ⟨hvH, hvNot⟩ ↦ ⟨fun h0 ↦ hvNot (h0 ▸ h0Bar), hvH⟩, fun ⟨hv0, hvH⟩ ↦
            ⟨hvH, fun hvBar ↦ hv0 (by simpa using hPhi2Sub (Finset.mem_inter.mpr ⟨hvH, hvBar⟩))⟩⟩
        have hDiff3 : Hbar \ H = Hbar.erase 0 := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
          refine ⟨fun ⟨hvBar, hvNot⟩ ↦ ⟨fun h0 ↦ hvNot (h0 ▸ h0H), hvBar⟩, fun ⟨hv0, hvBar⟩ ↦
            ⟨hvBar, fun hvH ↦ hv0 (by simpa using hPhi2Sub (Finset.mem_inter.mpr ⟨hvH, hvBar⟩))⟩⟩
        have hSumDet := sum_minDetour_erase_zero_le_clusterOptimalCost hWF (Or.inr ⟨h0H, hCardH⟩)
        rw [hDiff1, hDiff3]
        linarith

/-- On every metric routing instance `I`, `detourOptimalityCut I xBar r` is a valid per-trip Benders
optimality cut for every `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isTripOptimalityCut_detourOptimalityCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    IsTripOptimalityCut I (detourOptimalityCut I xBar r) := by
  rw [isTripOptimalityCut_iff]
  intro x u σ hM hAct hCost
  rw [detourOptimalityCut_iff]
  exact isTripOptimalityCut_of_isBendersCut r
    (isBendersCut_detourOptimalityCutFn hMet hDomBar r) x u σ hM hAct hCost

end Papers.arxiv_2106_01648
