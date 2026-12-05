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
public import Papers.arxiv_2106_01648.BendersConvergence
public import Papers.arxiv_2106_01648.OptimalityCutValidity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cut Dominance Hierarchy, `LBBD1`/`LBBD2` Finite Convergence, and Iteration-2 Improvement

This module establishes the global validity and strength hierarchy across the valid Benders
optimality cuts (`scaledSimpleCut ≤ fachiniArmentanoCut ≤ twoMaxOptimalityCut ≤
detourOptimalityCut`) on every metric routing instance, proves their strict separation on
`circleInstance` (`0 < 40 < 80 < 96 ≤ 264`), instantiates `IsValidTightCutScheme` and exact
finite LBBD convergence (`t ≤ 2 ^ ((n + 1) * I.maxTrips)`) for `LBBD1` (`fachiniArmentanoCut`),
repaired `LBBD2` (`detourOptimalityCut`), `twoMaxOptimalityCut`, and `scaledSimpleCut`, and proves
strict Iteration-1 to Iteration-2 lower-bound improvement (`352 < zMaster`) on `circleInstance`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.two_mul_max1ArcCost_le_clusterOptimalCost`,
  `Papers.arxiv_2106_01648.scaledSimpleCutFn_le_fachiniArmentanoCutFn`,
  `Papers.arxiv_2106_01648.fachiniArmentanoCutFn_le_twoMaxOptimalityCutFn`,
  `Papers.arxiv_2106_01648.twoMaxOptimalityCutFn_le_detourOptimalityCutFn`: pointwise cut-strength
  dominance hierarchy on metric routing instances.
- `Papers.arxiv_2106_01648.isBendersCut_twoMaxOptimalityCutFn`,
  `Papers.arxiv_2106_01648.isTripOptimalityCut_twoMaxOptimalityCut`,
  `Papers.arxiv_2106_01648.isBendersCut_fachiniArmentanoCutFn`,
  `Papers.arxiv_2106_01648.isTripOptimalityCut_fachiniArmentanoCut`,
  `Papers.arxiv_2106_01648.isBendersCut_scaledSimpleCutFn`,
  `Papers.arxiv_2106_01648.isTripOptimalityCut_scaledSimpleCut`: global `IsBendersCut` and
  `IsTripOptimalityCut` validity of the cut hierarchy on every metric instance.
- `Papers.arxiv_2106_01648.circleInstance_cut_hierarchy_strict`: strict numerical separation
  `0 < 40 < 80 < 96 ≤ 264` at Iteration 1 Trip `0` on `circleInstance`.
- `Papers.arxiv_2106_01648.isValidTightCutScheme_detourOptimalityCut`,
  `Papers.arxiv_2106_01648.isValidTightCutScheme_twoMaxOptimalityCut`,
  `Papers.arxiv_2106_01648.isValidTightCutScheme_fachiniArmentanoCut`,
  `Papers.arxiv_2106_01648.isValidTightCutScheme_scaledSimpleCut`: valid tight cut-scheme
  instantiations.
- `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_detourOptimalityCut_converges`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_twoMaxOptimalityCut_converges`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_fachiniArmentanoCut_converges`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_scaledSimpleCut_converges`: existence,
  monotonicity, and finite global convergence of exact LBBD trajectories for `LBBD1`, repaired
  `LBBD2`, `twoMaxOptimalityCut`, and `scaledSimpleCut`.
- `Papers.arxiv_2106_01648.circleInstance_iter2_cut_improvement`,
  `Papers.arxiv_2106_01648.exists_nontrivial_lbbd1_lbbd2_trajectories_circleInstance`:
  Iteration-1 cut exclusion forcing `352 < zMaster` while keeping `circleSchedule` (`432`)
  feasible, and converging `LBBD1`/`LBBD2` trajectories on `circleInstance`.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`:
  - Section 4 (``): LBBD convergence and cut-induced improvement.
  - Section 4.3 (``): cut dominance `\eqref{cut0}`, `\eqref{cut1}`,
    `\eqref{cut2}`, `\eqref{relation-cut-max}`, `\eqref{relation-cut-min}`, and Theorem 2.
  - Section 5 (``): exact `LBBD1` and `LBBD2` algorithms.

## Formalization Notes

- Replacing the unguarded `literalProposedCut` (`\eqref{cut2}`) with `detourOptimalityCut` yields
  a universally valid, tight cut scheme dominating `twoMaxOptimalityCut`, `fachiniArmentanoCut`,
  and `scaledSimpleCut`, completing the exact `LBBD2` convergence proof on metric instances.
-/

public section

namespace Papers.arxiv_2106_01648

open PaperLib
open scoped List

/-! ### 1. Cut Dominance Hierarchy and Global Validity -/

private lemma sublist_pair_of_mem_of_ne {α : Type*} :
    ∀ {L : List α} {a b : α}, a ∈ L → b ∈ L → a ≠ b → [a, b] <+ L ∨ [b, a] <+ L
  | [], _, _, ha, _, _ => by simp at ha
  | x :: xs, a, b, ha, hb, hab => by
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact Or.inl (List.Sublist.cons_cons a (List.singleton_sublist.mpr hb'))
    · exact Or.inr (List.Sublist.cons_cons b (List.singleton_sublist.mpr ha'))
    · rcases sublist_pair_of_mem_of_ne ha' hb' hab with h | h
      · exact Or.inl (List.Sublist.cons x h)
      · exact Or.inr (List.Sublist.cons x h)

/-- On any metric routing instance and well-formed cluster `H`, twice the largest incident arc cost
from any `i ∈ H` to `H.erase i` is bounded above by `clusterOptimalCost I H`. -/
theorem two_mul_max1ArcCost_le_clusterOptimalCost {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) {H : Finset (Fin (n + 1))}
    (hH : H = ∅ ∨ (0 ∈ H ∧ 2 ≤ H.card)) {i : Fin (n + 1)} (hi : i ∈ H) :
    2 * max1ArcCost I.cost (H.erase i) i ≤ clusterOptimalCost I H := by
  rcases hH with rfl | ⟨h0H, hCard⟩
  · simp at hi
  · have hErNe : (H.erase i).Nonempty := by
      have : 1 ≤ (H.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      exact Finset.card_pos.mp this
    rw [max1ArcCost_of_nonempty I.cost hErNe i]
    obtain ⟨j, hjEr, hjEq⟩ := Finset.exists_mem_eq_sup' hErNe (I.cost i)
    rw [hjEq]
    rcases Finset.mem_erase.mp hjEr with ⟨hji, hjH⟩
    obtain ⟨route, hTour, hOpt, _⟩ :=
      exists_optimal_clusterTour (exists_isClusterTour_of_acyclic hMet.1.2.2.2.2.2.2 h0H hCard)
    rw [← hOpt]
    rcases hTour with ⟨hE, _⟩ | ⟨_, _, _, _, hMem, _⟩
    · subst hE; simp at hCard
    · have hCostNN := hMet.1.2.2.2.2.2.1
      have hTri := hMet.2.2
      have hSymm := hMet.2.1
      by_cases hi0 : i = 0
      · subst hi0
        have hjRoute : j ∈ route := (hMem j).mpr (Finset.mem_erase.mpr ⟨hji, hjH⟩)
        have hLe := tripCost_sublist_le hCostNN hTri (List.singleton_sublist.mpr hjRoute)
        rw [tripCost_singleton, hSymm j 0] at hLe
        linarith
      · by_cases hj0 : j = 0
        · subst hj0
          have hiRoute : i ∈ route := (hMem i).mpr (Finset.mem_erase.mpr ⟨hi0, hi⟩)
          have hLe := tripCost_sublist_le hCostNN hTri (List.singleton_sublist.mpr hiRoute)
          rw [tripCost_singleton, hSymm 0 i] at hLe
          linarith
        · have hiRoute : i ∈ route := (hMem i).mpr (Finset.mem_erase.mpr ⟨hi0, hi⟩)
          have hjRoute : j ∈ route := (hMem j).mpr (Finset.mem_erase.mpr ⟨hj0, hjH⟩)
          rcases sublist_pair_of_mem_of_ne hiRoute hjRoute hji.symm with hSub | hSub
          · have hLe := tripCost_sublist_le hCostNN hTri hSub
            rw [tripCost_cons_cons, chainCost_singleton, List.getLast_singleton] at hLe
            have hT := hTri i 0 j
            have hS1 := hSymm i 0
            have hS2 := hSymm j 0
            linarith
          · have hLe := tripCost_sublist_le hCostNN hTri hSub
            rw [tripCost_cons_cons, chainCost_singleton, List.getLast_singleton] at hLe
            have hT := hTri j 0 i
            have hS1 := hSymm i 0
            have hS2 := hSymm j 0
            have hSij := hSymm i j
            linarith

/-- On any metric routing instance and generating active master pair `(xBar, uBar)`,
`scaledSimpleCutFn ≤ fachiniArmentanoCutFn` whenever `x i r ≤ 1` for all `i ∈ Hbar`. -/
theorem scaledSimpleCutFn_le_fachiniArmentanoCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar x : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar u : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips)
    (hxLe1 : ∀ i ∈ masterCluster xBar r, x i r ≤ 1) :
    scaledSimpleCutFn I (masterCluster xBar r) r (x, u) ≤
      fachiniArmentanoCutFn I (masterCluster xBar r) r (x, u) := by
  have hDomBar' := mem_masterActiveDomain_iff.mp hDomBar
  have hH : masterCluster xBar r = ∅ ∨
      (0 ∈ masterCluster xBar r ∧ 2 ≤ (masterCluster xBar r).card) := by
    rcases (isMasterAssignment_iff.mp hDomBar'.1).2.1 r with hu0 | hu1
    · left
      ext i; simp only [mem_masterCluster_iff, Finset.notMem_empty, iff_false]
      linarith [(isMasterAssignment_iff.mp hDomBar'.1).2.2.2.1 i r, hDomBar'.1.nonneg_x i r]
    · exact Or.inr
        ⟨mem_masterCluster_iff.mpr (((isMasterAssignment_iff.mp hDomBar'.1).2.2.1 r).trans hu1),
          hDomBar'.2 r hu1⟩
  rw [scaledSimpleCutFn_apply, fachiniArmentanoCutFn_apply, Finset.mul_sum]
  have hSum : ∑ i ∈ masterCluster xBar r,
      (1 - x i r) * (2 * max1ArcCost I.cost ((masterCluster xBar r).erase i) i) ≤
      ∑ i ∈ masterCluster xBar r,
        clusterOptimalCost I (masterCluster xBar r) * (1 - x i r) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm (clusterOptimalCost I (masterCluster xBar r)) (1 - x i r)]
    exact mul_le_mul_of_nonneg_left
      (two_mul_max1ArcCost_le_clusterOptimalCost hMet hH hi) (sub_nonneg.mpr (hxLe1 i hi))
  linarith

/-- Pointwise dominance `fachiniArmentanoCutFn ≤ twoMaxOptimalityCutFn` whenever `x i r ≤ 1` for
all `i ∈ Hbar`. -/
theorem fachiniArmentanoCutFn_le_twoMaxOptimalityCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hxLe1 : ∀ i ∈ Hbar, x i r ≤ 1) :
    fachiniArmentanoCutFn I Hbar r (x, u) ≤ twoMaxOptimalityCutFn I Hbar r (x, u) := by
  rw [fachiniArmentanoCutFn_apply, twoMaxOptimalityCutFn_apply]
  have hSum : ∑ i ∈ Hbar, (1 - x i r) * twoMaxBound I.cost Hbar i ≤
      ∑ i ∈ Hbar, (1 - x i r) * (2 * max1ArcCost I.cost (Hbar.erase i) i) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (twoMaxBound_le_two_mul_max1ArcCost I.cost hi) (sub_nonneg.mpr (hxLe1 i hi))
  linarith

/-- On any metric routing instance, `twoMaxOptimalityCutFn ≤ detourOptimalityCutFn` whenever
`0 ≤ x i r` for all `i ∉ Hbar`. -/
theorem twoMaxOptimalityCutFn_le_detourOptimalityCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hxNN : ∀ i ∈ Finset.univ \ Hbar, 0 ≤ x i r) :
    twoMaxOptimalityCutFn I Hbar r (x, u) ≤ detourOptimalityCutFn I Hbar r (x, u) := by
  rw [twoMaxOptimalityCutFn_apply, detourOptimalityCutFn_apply]
  have hDetNN : 0 ≤ ∑ i ∈ Finset.univ \ Hbar, x i r * minDetour I i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hxNN i hi) (minDetour_nonneg hMet i)
  linarith

private lemma binary_le_one {v : ℝ} (hv : v = 0 ∨ v = 1) : v ≤ 1 := by
  rcases hv with rfl | rfl <;> norm_num

/-- Global Benders optimality-cut validity of `twoMaxOptimalityCutFn` on every metric routing
instance and every generating allocation `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isBendersCut_twoMaxOptimalityCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    Optimization.IsBendersCut (masterActiveDomain I)
      (fun p ↦ clusterOptimalCost I (masterCluster p.1 r))
      (twoMaxOptimalityCutFn I (masterCluster xBar r) r) := by
  have hDet := Optimization.isBendersCut_iff.mp
    (isBendersCut_detourOptimalityCutFn hMet hDomBar r)
  rw [Optimization.isBendersCut_iff]
  rintro ⟨x, u⟩ hDom
  have hxNN : ∀ i ∈ Finset.univ \ masterCluster xBar r, 0 ≤ x i r := fun i _ ↦
    (mem_masterActiveDomain_iff.mp hDom).1.nonneg_x i r
  exact (twoMaxOptimalityCutFn_le_detourOptimalityCutFn hMet _ r hxNN).trans (hDet ⟨x, u⟩ hDom)

/-- On every metric routing instance `I`, `twoMaxOptimalityCut I xBar r` is a valid per-trip
Benders optimality cut for every `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isTripOptimalityCut_twoMaxOptimalityCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    IsTripOptimalityCut I (twoMaxOptimalityCut I xBar r) := by
  rw [isTripOptimalityCut_iff]
  intro x u σ hM hAct hCost
  rw [twoMaxOptimalityCut_iff]
  exact isTripOptimalityCut_of_isBendersCut r
    (isBendersCut_twoMaxOptimalityCutFn hMet hDomBar r) x u σ hM hAct hCost

/-- Global Benders optimality-cut validity of `fachiniArmentanoCutFn` (`LBBD1` cut `\eqref{cut1}`)
on every metric routing instance and every generating allocation in `masterActiveDomain I`. -/
theorem isBendersCut_fachiniArmentanoCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    Optimization.IsBendersCut (masterActiveDomain I)
      (fun p ↦ clusterOptimalCost I (masterCluster p.1 r))
      (fachiniArmentanoCutFn I (masterCluster xBar r) r) := by
  have hTwo := Optimization.isBendersCut_iff.mp
    (isBendersCut_twoMaxOptimalityCutFn hMet hDomBar r)
  rw [Optimization.isBendersCut_iff]
  rintro ⟨x, u⟩ hDom
  have hxLe1 : ∀ i ∈ masterCluster xBar r, x i r ≤ 1 := fun i _ ↦
    binary_le_one ((isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDom).1).1 i r)
  exact (fachiniArmentanoCutFn_le_twoMaxOptimalityCutFn I _ r hxLe1).trans (hTwo ⟨x, u⟩ hDom)

/-- On every metric routing instance `I`, `fachiniArmentanoCut I xBar r` (`\eqref{cut1}`) is a
valid per-trip Benders optimality cut for every `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isTripOptimalityCut_fachiniArmentanoCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    IsTripOptimalityCut I (fachiniArmentanoCut I xBar r) := by
  rw [isTripOptimalityCut_iff]
  intro x u σ hM hAct hCost
  rw [fachiniArmentanoCut_iff]
  exact isTripOptimalityCut_of_isBendersCut r
    (isBendersCut_fachiniArmentanoCutFn hMet hDomBar r) x u σ hM hAct hCost

/-- Global Benders optimality-cut validity of `scaledSimpleCutFn` on every metric routing instance
and every generating allocation in `masterActiveDomain I`. -/
theorem isBendersCut_scaledSimpleCutFn {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    Optimization.IsBendersCut (masterActiveDomain I)
      (fun p ↦ clusterOptimalCost I (masterCluster p.1 r))
      (scaledSimpleCutFn I (masterCluster xBar r) r) := by
  have hFach := Optimization.isBendersCut_iff.mp
    (isBendersCut_fachiniArmentanoCutFn hMet hDomBar r)
  rw [Optimization.isBendersCut_iff]
  rintro ⟨x, u⟩ hDom
  have hxLe1 : ∀ i ∈ masterCluster xBar r, x i r ≤ 1 := fun i _ ↦
    binary_le_one ((isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDom).1).1 i r)
  exact (scaledSimpleCutFn_le_fachiniArmentanoCutFn hMet hDomBar r hxLe1).trans
    (hFach ⟨x, u⟩ hDom)

/-- On every metric routing instance `I`, `scaledSimpleCut I xBar r` is a valid per-trip Benders
optimality cut for every `(xBar, uBar) ∈ masterActiveDomain I`. -/
theorem isTripOptimalityCut_scaledSimpleCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {uBar : Fin I.maxTrips → ℝ}
    (hDomBar : (xBar, uBar) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    IsTripOptimalityCut I (scaledSimpleCut I xBar r) := by
  rw [isTripOptimalityCut_iff]
  intro x u σ hM hAct hCost
  rw [scaledSimpleCut_def]
  exact isTripOptimalityCut_of_isBendersCut r
    (isBendersCut_scaledSimpleCutFn hMet hDomBar r) x u σ hM hAct hCost

/-! ### 2. Strict Cut Hierarchy on `circleInstance` -/

private lemma masterCluster_circleIter1X_0' :
    masterCluster circleIter1X (0 : Fin 2) = ({0, 3, 4} : Finset (Fin 6)) := by
  ext i
  rw [mem_masterCluster_iff, circleIter1X_apply]
  fin_cases i <;> simp

private lemma circle_max1_eval' {S : Finset (Fin 6)} (hNe : S.Nonempty) (i : Fin 6) (v : ℝ)
    (hLe : ∀ j ∈ S, circleDist i j ≤ v) (hEx : ∃ j ∈ S, circleDist i j = v) :
    max1ArcCost circleInstance.cost S i = v := by
  refine le_antisymm ?_ ?_
  · rw [max1ArcCost_of_nonempty _ hNe i]
    exact Finset.sup'_le hNe _ fun j hj ↦ (circleInstance_cost ▸ hLe j hj)
  · rcases hEx with ⟨j, hj, hjEq⟩
    exact hjEq ▸ circleInstance_cost ▸ le_max1ArcCost circleInstance.cost hj

private lemma circle_max12_eval' {S : Finset (Fin 6)} (hCard : 2 ≤ S.card) (i : Fin 6) (v : ℝ)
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

/-- Strict cut-dominance separation at Iteration 1 Trip `0` (`{0, 3, 4}`) evaluated at the
globally optimal schedule `circleSchedule` (`{0, 1, 3, 5}`):
`0 (scaledSimpleCutFn) < 40 (fachiniArmentanoCutFn) < 80 (twoMaxOptimalityCutFn) < 96
(detourOptimalityCutFn) ≤ 264 (clusterOptimalCost)`. -/
theorem circleInstance_cut_hierarchy_strict :
    let r₀ : Fin circleInstance.maxTrips := ⟨0, by rw [circleInstance_maxTrips]; decide⟩
    let Hbar := masterCluster circleIter1X r₀
    let p := (scheduleAssignment circleSchedule, scheduleTripActive circleSchedule)
    scaledSimpleCutFn circleInstance Hbar r₀ p = 0 ∧
      fachiniArmentanoCutFn circleInstance Hbar r₀ p = 40 ∧
      twoMaxOptimalityCutFn circleInstance Hbar r₀ p = 80 ∧
      detourOptimalityCutFn circleInstance Hbar r₀ p = 96 ∧
      clusterOptimalCost circleInstance (masterCluster p.1 r₀) = 264 ∧
      scaledSimpleCutFn circleInstance Hbar r₀ p <
        fachiniArmentanoCutFn circleInstance Hbar r₀ p ∧
      fachiniArmentanoCutFn circleInstance Hbar r₀ p <
        twoMaxOptimalityCutFn circleInstance Hbar r₀ p ∧
      twoMaxOptimalityCutFn circleInstance Hbar r₀ p <
        detourOptimalityCutFn circleInstance Hbar r₀ p ∧
      detourOptimalityCutFn circleInstance Hbar r₀ p ≤
        clusterOptimalCost circleInstance (masterCluster p.1 r₀) := by
  intro r₀ Hbar p
  have hHbar : Hbar = ({0, 3, 4} : Finset (Fin 6)) := masterCluster_circleIter1X_0'
  have hZ0 : clusterOptimalCost circleInstance Hbar = 240 := by
    simpa [r₀, Hbar] using clusterOptimalCost_circleIter1_trip0
  have hOpt0 : clusterOptimalCost circleInstance (masterCluster p.1 r₀) = 264 := by
    simpa [r₀, p] using circleSchedule_excluded_by_iter1_literalProposedCut.2.1
  have hx0 : p.1 0 r₀ = 1 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hx1 : p.1 1 r₀ = 1 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hx2 : p.1 2 r₀ = 0 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hx3 : p.1 3 r₀ = 1 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hx4 : p.1 4 r₀ = 0 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hx5 : p.1 5 r₀ = 1 := by
    dsimp only [p, r₀]; rw [scheduleAssignment_apply, circleSchedule_zero]; simp
  have hM1_4 : max1ArcCost circleInstance.cost (({0, 3, 4} : Finset (Fin 6)).erase 4) 4 = 100 := by
    refine circle_max1_eval' (by decide) 4 100 ?_ ⟨3, by decide, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 3 := by fin_cases j <;> simp at hj ⊢
      rw [circleDist_def]
      rcases hj' with rfl | rfl <;> norm_num
    · rw [circleDist_def]; norm_num
  have hTW_4 : twoMaxBound circleInstance.cost ({0, 3, 4} : Finset (Fin 6)) 4 = 160 := by
    rw [twoMaxBound_eq_max1_add_max2 _ (by decide)]
    refine circle_max12_eval' (by decide) 4 160 ?_ ⟨0, by decide, 3, by decide, by decide, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 3 := by fin_cases a <;> simp at ha ⊢
      have hb' : b = 0 ∨ b = 3 := by fin_cases b <;> simp at hb ⊢
      rw [circleDist_def]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        (try exact (hab rfl).elim) <;> norm_num
    · rw [circleDist_def]; norm_num
  have hDet := minDetour_circleInstance_pos
  have hDiff : Finset.univ \ ({0, 3, 4} : Finset (Fin 6)) = {1, 2, 5} := by decide
  have hScaled : scaledSimpleCutFn circleInstance Hbar r₀ p = 0 := by
    rw [scaledSimpleCutFn_apply, hZ0, hHbar]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx3, hx4]
    norm_num
  have hFach : fachiniArmentanoCutFn circleInstance Hbar r₀ p = 40 := by
    rw [fachiniArmentanoCutFn_apply, hZ0, hHbar]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx3, hx4, hM1_4]
    norm_num
  have hTwo : twoMaxOptimalityCutFn circleInstance Hbar r₀ p = 80 := by
    rw [twoMaxOptimalityCutFn_apply, hZ0, hHbar]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx3, hx4, hTW_4]
    norm_num
  have hDetour : detourOptimalityCutFn circleInstance Hbar r₀ p = 96 := by
    rw [detourOptimalityCutFn_apply, hZ0, hHbar, hDiff]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hx0, hx1, hx2, hx3, hx4, hx5, hTW_4, hDet.1,
      hDet.2.2.2.2.1]
    norm_num
  exact ⟨hScaled, hFach, hTwo, hDetour, hOpt0,
    by linarith, by linarith, by linarith, by linarith⟩

/-! ### 3. Valid Tight Cut Schemes and `LBBD1`/`LBBD2` Finite Convergence -/

/-- On any metric routing instance `I`, `detourOptimalityCut I` (`LBBD2`) forms a valid tight
trip-cut scheme on `masterActiveDomain I`. -/
theorem isValidTightCutScheme_detourOptimalityCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) :
    IsValidTightCutScheme I (detourOptimalityCut I) := by
  rw [isValidTightCutScheme_iff]
  intro xBar uBar hDomBar r
  refine ⟨isTripOptimalityCut_detourOptimalityCut hMet hDomBar r, fun u σ hCut ↦ ?_⟩
  have hxBin := (isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDomBar).1).1
  exact (optimalityCuts_self_tight I (hxBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.2.2.2.2 hCut

/-- On any metric routing instance `I`, `twoMaxOptimalityCut I` forms a valid tight trip-cut
scheme on `masterActiveDomain I`. -/
theorem isValidTightCutScheme_twoMaxOptimalityCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) :
    IsValidTightCutScheme I (twoMaxOptimalityCut I) := by
  rw [isValidTightCutScheme_iff]
  intro xBar uBar hDomBar r
  refine ⟨isTripOptimalityCut_twoMaxOptimalityCut hMet hDomBar r, fun u σ hCut ↦ ?_⟩
  have hxBin := (isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDomBar).1).1
  exact (optimalityCuts_self_tight I (hxBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.2.2.2.1 hCut

/-- On any metric routing instance `I`, `fachiniArmentanoCut I` (`LBBD1`, `\eqref{cut1}`) forms
a valid tight trip-cut scheme on `masterActiveDomain I`. -/
theorem isValidTightCutScheme_fachiniArmentanoCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) :
    IsValidTightCutScheme I (fachiniArmentanoCut I) := by
  rw [isValidTightCutScheme_iff]
  intro xBar uBar hDomBar r
  refine ⟨isTripOptimalityCut_fachiniArmentanoCut hMet hDomBar r, fun u σ hCut ↦ ?_⟩
  have hxBin := (isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDomBar).1).1
  exact (optimalityCuts_self_tight I (hxBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.2.1 hCut

/-- On any metric routing instance `I`, `scaledSimpleCut I` forms a valid tight trip-cut scheme on
`masterActiveDomain I`. -/
theorem isValidTightCutScheme_scaledSimpleCut {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) :
    IsValidTightCutScheme I (scaledSimpleCut I) := by
  rw [isValidTightCutScheme_iff]
  intro xBar uBar hDomBar r
  refine ⟨isTripOptimalityCut_scaledSimpleCut hMet hDomBar r, fun u σ hCut ↦ ?_⟩
  have hxBin := (isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDomBar).1).1
  exact (optimalityCuts_self_tight I (hxBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.1 hCut

private lemma exists_exactLbbdTrajectory_of_cutFn_eq_converges {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    {genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop}
    (cutFn : Finset (Fin (n + 1)) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) → ℝ)
    (hEq : ∀ xBar r x u σ, genCut xBar r x u σ = (cutFn (masterCluster xBar r) r (x, u) ≤ σ r))
    (hScheme : IsValidTightCutScheme I genCut) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq ∧
      Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
        incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
        ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I := by
  have hFunEq : genCut = fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r := by
    funext xBar r x u σ
    exact hEq xBar r x u σ
  rw [hFunEq] at hScheme ⊢
  obtain ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hTraj⟩ :=
    exists_exactLbbdTrajectory_of_cutFn hNe cutFn
  obtain ⟨hMono, hAnti, _⟩ := exactLbbd_bounds_and_monotone hMet.1 hScheme hTraj
  obtain ⟨t, htLe, hzEq, hIncEq, hEx⟩ := exactLbbd_finite_convergence hMet.1 hScheme hTraj
  exact ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hTraj, hMono, hAnti, t, htLe, hzEq, hIncEq, hEx⟩

/-- Existence and finite exact global convergence (`t ≤ 2 ^ ((n + 1) * I.maxTrips)`) of repaired
`LBBD2` (`detourOptimalityCut`) on every feasible metric routing instance. -/
theorem exists_exactLbbdTrajectory_detourOptimalityCut_converges {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I (detourOptimalityCut I) xSeq uSeq ySeq σSeq zSeq ∧
      Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
        incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
        ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I :=
  exists_exactLbbdTrajectory_of_cutFn_eq_converges hMet hNe (detourOptimalityCutFn I)
    (detourOptimalityCut_def I) (isValidTightCutScheme_detourOptimalityCut hMet)

/-- Existence and finite exact global convergence (`t ≤ 2 ^ ((n + 1) * I.maxTrips)`) of
`twoMaxOptimalityCut` on every feasible metric routing instance. -/
theorem exists_exactLbbdTrajectory_twoMaxOptimalityCut_converges {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I (twoMaxOptimalityCut I) xSeq uSeq ySeq σSeq zSeq ∧
      Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
        incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
        ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I :=
  exists_exactLbbdTrajectory_of_cutFn_eq_converges hMet hNe (twoMaxOptimalityCutFn I)
    (twoMaxOptimalityCut_def I) (isValidTightCutScheme_twoMaxOptimalityCut hMet)

/-- Existence and finite exact global convergence (`t ≤ 2 ^ ((n + 1) * I.maxTrips)`) of
`LBBD1` (`fachiniArmentanoCut`, `\eqref{cut1}`) on every feasible metric routing instance. -/
theorem exists_exactLbbdTrajectory_fachiniArmentanoCut_converges {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I (fachiniArmentanoCut I) xSeq uSeq ySeq σSeq zSeq ∧
      Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
        incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
        ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I :=
  exists_exactLbbdTrajectory_of_cutFn_eq_converges hMet hNe (fachiniArmentanoCutFn I)
    (fachiniArmentanoCut_def I) (isValidTightCutScheme_fachiniArmentanoCut hMet)

/-- Existence and finite exact global convergence (`t ≤ 2 ^ ((n + 1) * I.maxTrips)`) of
`scaledSimpleCut` on every feasible metric routing instance. -/
theorem exists_exactLbbdTrajectory_scaledSimpleCut_converges {n : ℕ} {I : RoutingInstance n}
    (hMet : IsMetricInstance I) (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I (scaledSimpleCut I) xSeq uSeq ySeq σSeq zSeq ∧
      Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
        incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
        ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I :=
  exists_exactLbbdTrajectory_of_cutFn_eq_converges hMet hNe (scaledSimpleCutFn I)
    (scaledSimpleCut_def I) (isValidTightCutScheme_scaledSimpleCut hMet)

/-! ### 4. Iteration-1 to Iteration-2 Cut Improvement on `circleInstance` -/

private lemma circleIter1_cut_improvement_of_scheme
    {genCut : (Fin 6 → Fin circleInstance.maxTrips → ℝ) → Fin circleInstance.maxTrips →
      (Fin 6 → Fin circleInstance.maxTrips → ℝ) → (Fin circleInstance.maxTrips → ℝ) →
      (Fin circleInstance.maxTrips → ℝ) → Prop}
    (hScheme : IsValidTightCutScheme circleInstance genCut) :
    (∃ y σ, IsMasterWithCutsFeasible circleInstance (Set.range (genCut circleIter1X))
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y σ 432) ∧
      (¬ ∀ r, genCut circleIter1X r circleIter1X circleIter1U circleIter1Sigma) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance (Set.range (genCut circleIter1X))
          x u y σ zMaster → 352 < zMaster) := by
  have hOpt0 := circleInstance_iter1_master_optimal
  have hDom0 := hOpt0.1.mem_masterActiveDomain
  have hValid : ∀ cut ∈ Set.range (genCut circleIter1X),
      IsTripOptimalityCut circleInstance cut := by
    rintro cut ⟨r, rfl⟩
    exact (isValidTightCutScheme_iff.mp hScheme hDom0 r).1
  have hCirc := isFeasibleSchedule_circleSchedule.2
  obtain ⟨yS, σS, hFeasS, _, _⟩ := schedule_induces_masterWithCutsFeasible hValid hCirc.1
  rw [hCirc.2] at hFeasS
  have hIterSub : iterSubproblemBound circleInstance circleIter1X = 488 := by
    refine (iterSubproblemBound_def circleInstance circleIter1X).trans ?_
    change ∑ r : Fin 2, clusterOptimalCost circleInstance (masterCluster circleIter1X r) = 488
    rw [Fin.sum_univ_two]
    have h0 := clusterOptimalCost_circleIter1_trip0
    have h1 := clusterOptimalCost_circleIter1_trip1
    linarith
  have hExcl : ¬ ∀ r, genCut circleIter1X r circleIter1X circleIter1U circleIter1Sigma := by
    intro hAll
    have hSumLe : iterSubproblemBound circleInstance circleIter1X ≤
        ∑ r : Fin circleInstance.maxTrips, circleIter1Sigma r := by
      refine le_trans (le_of_eq (iterSubproblemBound_def circleInstance circleIter1X)) ?_
      exact Finset.sum_le_sum fun r _ ↦
        (isValidTightCutScheme_iff.mp hScheme hDom0 r).2 circleIter1U circleIter1Sigma (hAll r)
    have hSigSum : ∑ r : Fin circleInstance.maxTrips, circleIter1Sigma r = 352 := by
      change ∑ r : Fin 2, circleIter1Sigma r = 352
      rw [Fin.sum_univ_two, circleIter1Sigma_apply, circleIter1Sigma_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      norm_num
    linarith
  refine ⟨⟨yS, σS, hFeasS⟩, hExcl, ?_⟩
  intro x u y σ zMaster hFeas
  have hFeasEmpty : IsMasterWithCutsFeasible circleInstance ∅ x u y σ zMaster :=
    isMasterWithCutsFeasible_iff.mpr
      ⟨(isMasterWithCutsFeasible_iff.mp hFeas).1,
        (isMasterWithCutsFeasible_iff.mp hFeas).2.1, fun _ h ↦ False.elim h⟩
  have h352 : 352 ≤ zMaster := hOpt0.2.1 x u y σ zMaster hFeasEmpty
  refine lt_of_le_of_ne h352 fun hzEq ↦ ?_
  subst hzEq
  obtain ⟨hxEq, _⟩ := hOpt0.2.2 x u y σ hFeasEmpty
  subst hxEq
  have hSumLe : iterSubproblemBound circleInstance circleIter1X ≤ ∑ r, σ r := by
    refine le_trans (le_of_eq (iterSubproblemBound_def circleInstance circleIter1X)) ?_
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact (isValidTightCutScheme_iff.mp hScheme hDom0 r).2 u σ
      ((isMasterWithCutsFeasible_iff.mp hFeas).2.2 _ ⟨r, rfl⟩)
  have hRel := isRelaxedSubproblemFeasible_iff.mp (isMasterWithCutsFeasible_iff.mp hFeas).2.1
  linarith [hRel.2.2.2.2.2]

/-- On `circleInstance`, adding Iteration-1 cuts generated at `circleIter1X` (under any of
`scaledSimpleCut`, `fachiniArmentanoCut`, `twoMaxOptimalityCut`, or `detourOptimalityCut`) keeps
the optimal schedule `circleSchedule` (`432`) master-feasible, eliminates the Iteration-1 solution
`(circleIter1X, circleIter1U, circleIter1Sigma)` (`352 < 488`), and strictly raises every
Iteration-2 master objective (`352 < zMaster`). -/
theorem circleInstance_iter2_cut_improvement :
    (∃ y σ, IsMasterWithCutsFeasible circleInstance
        (Set.range (scaledSimpleCut circleInstance circleIter1X))
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y σ 432) ∧
      (¬ ∀ r, scaledSimpleCut circleInstance circleIter1X r
          circleIter1X circleIter1U circleIter1Sigma) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance
          (Set.range (scaledSimpleCut circleInstance circleIter1X))
          x u y σ zMaster → 352 < zMaster) ∧
      (∃ y σ, IsMasterWithCutsFeasible circleInstance
          (Set.range (fachiniArmentanoCut circleInstance circleIter1X))
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y σ 432) ∧
      (¬ ∀ r, fachiniArmentanoCut circleInstance circleIter1X r
          circleIter1X circleIter1U circleIter1Sigma) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance
          (Set.range (fachiniArmentanoCut circleInstance circleIter1X))
          x u y σ zMaster → 352 < zMaster) ∧
      (∃ y σ, IsMasterWithCutsFeasible circleInstance
          (Set.range (twoMaxOptimalityCut circleInstance circleIter1X))
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y σ 432) ∧
      (¬ ∀ r, twoMaxOptimalityCut circleInstance circleIter1X r
          circleIter1X circleIter1U circleIter1Sigma) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance
          (Set.range (twoMaxOptimalityCut circleInstance circleIter1X))
          x u y σ zMaster → 352 < zMaster) ∧
      (∃ y σ, IsMasterWithCutsFeasible circleInstance
          (Set.range (detourOptimalityCut circleInstance circleIter1X))
        (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y σ 432) ∧
      (¬ ∀ r, detourOptimalityCut circleInstance circleIter1X r
          circleIter1X circleIter1U circleIter1Sigma) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance
          (Set.range (detourOptimalityCut circleInstance circleIter1X))
          x u y σ zMaster → 352 < zMaster) := by
  have hMet := isMetricInstance_circleInstance
  obtain ⟨hS1, hS2, hS3⟩ :=
    circleIter1_cut_improvement_of_scheme (isValidTightCutScheme_scaledSimpleCut hMet)
  obtain ⟨hF1, hF2, hF3⟩ :=
    circleIter1_cut_improvement_of_scheme (isValidTightCutScheme_fachiniArmentanoCut hMet)
  obtain ⟨hT1, hT2, hT3⟩ :=
    circleIter1_cut_improvement_of_scheme (isValidTightCutScheme_twoMaxOptimalityCut hMet)
  obtain ⟨hD1, hD2, hD3⟩ :=
    circleIter1_cut_improvement_of_scheme (isValidTightCutScheme_detourOptimalityCut hMet)
  exact ⟨hS1, hS2, hS3, hF1, hF2, hF3, hT1, hT2, hT3, hD1, hD2, hD3⟩

private lemma exists_nontrivial_circle_traj_of_cutFn
    {genCut : (Fin 6 → Fin circleInstance.maxTrips → ℝ) → Fin circleInstance.maxTrips →
      (Fin 6 → Fin circleInstance.maxTrips → ℝ) → (Fin circleInstance.maxTrips → ℝ) →
      (Fin circleInstance.maxTrips → ℝ) → Prop}
    (cutFn : Finset (Fin 6) → Fin circleInstance.maxTrips →
      (Fin 6 → Fin circleInstance.maxTrips → ℝ) × (Fin circleInstance.maxTrips → ℝ) → ℝ)
    (hEq : ∀ xBar r x u σ, genCut xBar r x u σ = (cutFn (masterCluster xBar r) r (x, u) ≤ σ r))
    (hScheme : IsValidTightCutScheme circleInstance genCut) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      xSeq 0 = circleIter1X ∧ uSeq 0 = circleIter1U ∧ zSeq 0 = 352 ∧
      IsExactLbbdTrajectory circleInstance genCut xSeq uSeq ySeq σSeq zSeq ∧
      352 < zSeq 1 ∧
      ∃ t, 1 ≤ t ∧ t ≤ 2 ^ 12 ∧ zSeq 0 < zSeq t ∧
        zSeq t = 432 ∧ incumbentUpperBound circleInstance xSeq t = 432 := by
  have hFunEq : genCut = fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r := by
    funext xBar r x u σ
    exact hEq xBar r x u σ
  rw [hFunEq] at hScheme ⊢
  have hOpt0 := circleInstance_iter1_master_optimal
  have hNe : {trips | IsFeasibleSchedule circleInstance trips}.Nonempty :=
    ⟨circleSchedule, isFeasibleSchedule_circleSchedule.2.1⟩
  obtain ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hx0, hu0, hz0, hTraj⟩ :=
    exists_exactLbbdTrajectory_of_cutFn_from_step0 hNe cutFn circleIter1X circleIter1U
      circleIter1Y circleIter1Sigma 352 hOpt0.1 hOpt0.2.1
  have hWF := (isMetricInstance_iff.mp isMetricInstance_circleInstance).1
  have hStep1 := (isExactLbbdTrajectory_iff.mp hTraj 1).1
  have hFeasRange : IsMasterWithCutsFeasible circleInstance
      (Set.range (fun (r : Fin circleInstance.maxTrips) x u σ ↦
        cutFn (masterCluster (xSeq 0) r) r (x, u) ≤ σ r))
      (xSeq 1) (uSeq 1) (ySeq 1) (σSeq 1) (zSeq 1) := by
    rw [isMasterWithCutsFeasible_iff] at hStep1 ⊢
    refine ⟨hStep1.1, hStep1.2.1, ?_⟩
    rintro cut ⟨r, rfl⟩
    exact hStep1.2.2 _ (mem_accumulatedCuts_iff.mpr ⟨0, by decide, r, rfl⟩)
  rw [hx0] at hFeasRange
  have hz1Gt : 352 < zSeq 1 :=
    (circleIter1_cut_improvement_of_scheme hScheme).2.2 _ _ _ _ _ hFeasRange
  obtain ⟨t, htBound, hzEq, hIncEq, _⟩ := exactLbbd_finite_convergence hWF hScheme hTraj
  rw [optimalRoutingCost_circleInstance] at hzEq hIncEq
  have htBound12 : t ≤ 2 ^ 12 := by simpa [circleInstance_maxTrips] using htBound
  have htPos : 1 ≤ t := by
    by_contra hZero
    have htEq0 : t = 0 := by omega
    subst htEq0; linarith
  exact ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hx0, hu0, hz0, hTraj, hz1Gt,
    t, htPos, htBound12, by linarith, hzEq, hIncEq⟩

/-- Concrete multi-iteration exact trajectories for `LBBD1` (`fachiniArmentanoCut`) and repaired
`LBBD2` (`detourOptimalityCut`) on `circleInstance`, starting from `(circleIter1X, 352)`, strictly
improving at step `1` (`352 < zSeq 1`), and converging in `1 ≤ t ≤ 2 ^ 12` steps to `432`. -/
theorem exists_nontrivial_lbbd1_lbbd2_trajectories_circleInstance :
    (∃ xSeq uSeq ySeq σSeq zSeq,
      xSeq 0 = circleIter1X ∧ uSeq 0 = circleIter1U ∧ zSeq 0 = 352 ∧
      IsExactLbbdTrajectory circleInstance (fachiniArmentanoCut circleInstance)
        xSeq uSeq ySeq σSeq zSeq ∧
      352 < zSeq 1 ∧
      ∃ t, 1 ≤ t ∧ t ≤ 2 ^ 12 ∧ zSeq 0 < zSeq t ∧
        zSeq t = 432 ∧ incumbentUpperBound circleInstance xSeq t = 432) ∧
    (∃ xSeq uSeq ySeq σSeq zSeq,
      xSeq 0 = circleIter1X ∧ uSeq 0 = circleIter1U ∧ zSeq 0 = 352 ∧
      IsExactLbbdTrajectory circleInstance (detourOptimalityCut circleInstance)
        xSeq uSeq ySeq σSeq zSeq ∧
      352 < zSeq 1 ∧
      ∃ t, 1 ≤ t ∧ t ≤ 2 ^ 12 ∧ zSeq 0 < zSeq t ∧
        zSeq t = 432 ∧ incumbentUpperBound circleInstance xSeq t = 432) := by
  have hMet := isMetricInstance_circleInstance
  exact ⟨exists_nontrivial_circle_traj_of_cutFn (fachiniArmentanoCutFn circleInstance)
      (fachiniArmentanoCut_def circleInstance) (isValidTightCutScheme_fachiniArmentanoCut hMet),
    exists_nontrivial_circle_traj_of_cutFn (detourOptimalityCutFn circleInstance)
      (detourOptimalityCut_def circleInstance) (isValidTightCutScheme_detourOptimalityCut hMet)⟩

end Papers.arxiv_2106_01648
