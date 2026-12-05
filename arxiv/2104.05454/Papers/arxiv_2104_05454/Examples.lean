module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_05454.BranchAndPrice
public import Papers.arxiv_2104_05454.Defs
public import Papers.arxiv_2104_05454.MasterProblem
public import Papers.arxiv_2104_05454.Matheuristic
public import Papers.arxiv_2104_05454.PricingFlow
public import Papers.arxiv_2104_05454.PricingMTZ
public import Papers.arxiv_2104_05454.RandomShrink
public import Papers.arxiv_2104_05454.Relaxations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Intended-Domain Instances on the Path Graph and Paw Graph

This module instantiates the GCCP formulations, pricing subproblems, connectivity cuts, contraction
trajectories, and Ryan–Foster branch-and-price relaxations on two non-degenerate connected graphs
strictly between `⊥` and `⊤` under standard Lean axioms in `namespace Papers.arxiv_2104_05454`.

## Main declarations

- `pathGraph3`, `pathCost3`, `isOptimalGCCPPartition_pathGraph3_top`,
  `pathGraph3_master_and_dual_optimality`, `pathGraph3_pricing_all_formulations`,
  `pathGraph3_connectivity_cut_separation`, `pathGraph3_shrink_and_matheuristic_trajectory`:
  path graph `0 - 1 - 2` on `Fin 3` exhibiting a strict connectivity gap (`-10 < -6`), simultaneous
  primal/dual master and pricing optimality across `(MP)`, `(Relaxed MP)`, `(DP)`, `(F_{flow})`,
  `(F^0_{flow})`, `(F_{MTZ})`, and `(F^0_{MTZ})`, connectivity-cut separation on `{0, 2}`, and a
  two-step `ShrinkGraph` trajectory where `multiStartRS` strictly improves upon `greedyShrink`.
- `pawGraph4`, `pawCost4`, `pawPool4`, `pawGraph4_fractional_branching_and_integrality_gap`:
  paw graph on `Fin 4` (triangle `{0, 1, 2}` plus pendant edge `{2, 3}`) exhibiting a fractional
  `(Relaxed MP)_S` optimum (`-6`), fractional Ryan–Foster pair weight `1 / 2` on `(0, 1)` with
  compatible child nodes, and an integral restricted master optimum of `-4 > -6`.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`): concrete instances inhabiting
  Sections 2–5, Section 6.2 Remark, Appendix A, and Appendix B simultaneously.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section PathGraph3

/-- Path graph `0 - 1 - 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> nomatch h⟩

/-- Adjacency characterization for `pathGraph3`. -/
@[simp]
theorem pathGraph3_adj_iff (i j : Fin 3) :
    pathGraph3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rw [pathGraph3]

/-- Decidability of adjacency in `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun i j ↦ decidable_of_iff _ (pathGraph3_adj_iff i j).symm

/-- `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected := by
  have hr1 : ∀ v : Fin 3, pathGraph3.Reachable v 1 := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by simp)
    · exact Reachable.refl 1
    · exact Adj.reachable (by simp)
  exact ⟨fun u v ↦ (hr1 u).trans (hr1 v).symm⟩

/-- `pathGraph3` has at least one edge (`⊥ < pathGraph3`). -/
theorem bot_lt_pathGraph3 : (⊥ : SimpleGraph (Fin 3)) < pathGraph3 :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have hadj : pathGraph3.Adj 0 1 := by simp
    rw [← h] at hadj; exact hadj

/-- `pathGraph3` omits the non-edge `{0, 2}` (`pathGraph3 < ⊤`). -/
theorem pathGraph3_lt_top : pathGraph3 < (⊤ : SimpleGraph (Fin 3)) :=
  lt_of_le_of_ne le_top fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    rw [← h] at hadj; simp at hadj

/-- The edge set of `pathGraph3` is nonempty. -/
theorem pathGraph3_edgeFinset_nonempty : pathGraph3.edgeFinset.Nonempty :=
  ⟨s(0, 1), mem_edgeFinset.2 (by simp)⟩

/-- Symmetric zero-diagonal cost matrix on `Fin 3` setting `c 0 2 = c 2 0 = -10` and `+2` on
incident edges `{0, 1}` and `{1, 2}`. -/
def pathCost3 (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -10 else if i = j then 0 else 2

/-- Definitional unfolding of `pathCost3`. -/
theorem pathCost3_def (i j : Fin 3) :
    pathCost3 i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -10 else if i = j then 0 else 2 := by
  rfl

/-- `pathCost3` vanishes on the diagonal. -/
theorem pathCost3_diag (i : Fin 3) : pathCost3 i i = 0 := by
  fin_cases i <;> norm_num [pathCost3]

/-- `pathCost3` is symmetric. -/
theorem pathCost3_symm (i j : Fin 3) : pathCost3 i j = pathCost3 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [pathCost3]

private lemma not_reachable_zero_two_induce :
    ¬(pathGraph3.induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Reachable
      ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  have hno_adj : ∀ x y : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)),
      ¬(pathGraph3.induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Adj x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    change pathGraph3.Adj x y at hadj
    fin_cases x <;> fin_cases y <;> simp at hx hy hadj
  rintro ⟨w⟩
  cases w with
  | cons hadj _ => exact hno_adj _ _ hadj

private lemma not_connected_induce_zero_two :
    ¬(pathGraph3.induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Connected :=
  fun hc ↦ not_reachable_zero_two_induce (hc ⟨0, by decide⟩ ⟨2, by decide⟩)

/-- Disconnected two-part partition `{{0, 2}, {1}}` of `Fin 3`. -/
def disconnectedPairPartition3 : Finpartition (Finset.univ : Finset (Fin 3)) :=
  mergeParts (⊥ : Finpartition (Finset.univ : Finset (Fin 3)))
    (by simp : ({0} : Finset (Fin 3)) ∈ (⊥ : Finpartition _).parts)
    (by simp : ({2} : Finset (Fin 3)) ∈ (⊥ : Finpartition _).parts)
    (by decide)

/-- The parts of `disconnectedPairPartition3` are `{0, 2}` and `{1}`. -/
@[simp]
theorem disconnectedPairPartition3_parts :
    disconnectedPairPartition3.parts = {{0, 2}, {1}} := by
  rw [disconnectedPairPartition3, mergeParts_parts]; decide

/-- `disconnectedPairPartition3` is not a connected partition of `pathGraph3`. -/
theorem not_isConnectedPartition_disconnectedPairPartition3 :
    ¬IsConnectedPartition pathGraph3 disconnectedPairPartition3 := by
  intro hc
  have hmem : ({0, 2} : Finset (Fin 3)) ∈ disconnectedPairPartition3.parts := by
    rw [disconnectedPairPartition3_parts]; decide
  exact not_connected_induce_zero_two ((isConnectedPartition_iff _ _).1 hc {0, 2} hmem)

/-- `disconnectedPairPartition3` achieves unconstrained clique-partitioning cost `-10`. -/
theorem gccpCost_disconnectedPairPartition3 :
    gccpCost pathCost3 disconnectedPairPartition3 = -10 := by
  rw [gccpCost_def, disconnectedPairPartition3_parts, Finset.sum_pair (by decide),
    clusterCost_pair pathCost3 (by decide : (0 : Fin 3) < 2), clusterCost_singleton]
  norm_num [pathCost3]

private lemma clusterCost_pathGraph3_univ :
    clusterCost pathCost3 (Finset.univ : Finset (Fin 3)) = -6 := by
  rw [clusterCost_def]
  simp [Fin.sum_univ_three, Finset.sum_filter, pathCost3]
  norm_num

private lemma neg_six_le_clusterCost_of_connected {S : Finset (Fin 3)}
    (hS : (pathGraph3.induce (S : Set (Fin 3))).Connected) :
    -6 ≤ clusterCost pathCost3 S := by
  by_cases h02 : (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
  · have h1 : (1 : Fin 3) ∈ S := by
      by_contra h1not
      have hSeq : S = {0, 2} := by ext x; fin_cases x <;> simp [h02.1, h02.2, h1not]
      exact not_connected_induce_zero_two (hSeq ▸ hS)
    have hSu : S = Finset.univ := by ext x; fin_cases x <;> simp [h02.1, h1, h02.2]
    rw [hSu, clusterCost_pathGraph3_univ]
  · have hnn : 0 ≤ clusterCost pathCost3 S := by
      rw [clusterCost_def]
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      obtain ⟨hjS, hij⟩ := Finset.mem_filter.1 hj
      fin_cases i <;> fin_cases j <;> simp_all [pathCost3]
    linarith

private lemma parts_top_fin3 :
    (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts = {Finset.univ} := by
  ext S; simp only [Finset.mem_singleton]
  refine ⟨fun h ↦ Finset.mem_singleton.1 (Finpartition.parts_top_subset Finset.univ h),
    fun h ↦ ?_⟩
  subst h
  obtain ⟨T, hT, _⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).exists_mem
    (Finset.mem_univ (0 : Fin 3))
  rwa [Finset.mem_singleton.1 (Finpartition.parts_top_subset Finset.univ hT)] at hT

/-- The indiscrete 1-cluster partition `⊤` is a connected partition of `pathGraph3` with cost `-6`.
-/
theorem isConnectedPartition_and_gccpCost_pathGraph3_top :
    IsConnectedPartition pathGraph3 (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) ∧
      gccpCost pathCost3 (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) = -6 := by
  have hne : Nonempty ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨1, Finset.mem_univ 1⟩⟩
  have hconn_univ : (pathGraph3.induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).Connected :=
    ⟨fun ⟨u, _⟩ ⟨v, _⟩ ↦ by
      have hr : ∀ x : Fin 3,
          (pathGraph3.induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).Reachable
            ⟨x, Finset.mem_univ x⟩ ⟨1, Finset.mem_univ 1⟩ := fun x ↦ by
        fin_cases x
        · exact Adj.reachable (by simp)
        · exact Reachable.refl _
        · exact Adj.reachable (by simp)
      exact (hr u).trans (hr v).symm⟩
  refine ⟨(isConnectedPartition_iff _ _).2 fun S hS ↦ ?_, ?_⟩
  · rw [parts_top_fin3, Finset.mem_singleton] at hS; exact hS ▸ hconn_univ
  · rw [gccpCost_def, parts_top_fin3, Finset.sum_singleton, clusterCost_pathGraph3_univ]

/-- Every connected partition `P` of `pathGraph3` satisfies `-6 ≤ gccpCost pathCost3 P`. -/
theorem neg_six_le_gccpCost_of_isConnectedPartition
    {P : Finpartition (Finset.univ : Finset (Fin 3))} (hP : IsConnectedPartition pathGraph3 P) :
    -6 ≤ gccpCost pathCost3 P := by
  by_cases hex : ∃ S ∈ P.parts, (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
  · obtain ⟨S₀, hS₀, h0, h2⟩ := hex
    have h1 : (1 : Fin 3) ∈ S₀ := by
      by_contra h1not
      have hSeq : S₀ = {0, 2} := by ext x; fin_cases x <;> simp [h0, h2, h1not]
      exact not_connected_induce_zero_two (hSeq ▸ (isConnectedPartition_iff _ _).1 hP S₀ hS₀)
    have hSu : S₀ = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hparts : P.parts = {Finset.univ} := by
      ext T; simp only [Finset.mem_singleton]
      refine ⟨fun hT ↦ ?_, fun hT ↦ by subst hT; exact hSu ▸ hS₀⟩
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hT
      exact P.eq_of_mem_parts hT hS₀ hv (hSu.symm ▸ Finset.mem_univ v) ▸ hSu
    rw [gccpCost_def, hparts, Finset.sum_singleton, clusterCost_pathGraph3_univ]
  · push Not at hex
    have hnn : 0 ≤ gccpCost pathCost3 P := by
      rw [gccpCost_def]
      refine Finset.sum_nonneg fun S hS ↦ ?_
      rw [clusterCost_def]
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      obtain ⟨hjS, hij⟩ := Finset.mem_filter.1 hj
      have hnot02 : ¬(i = 0 ∧ j = 2) := fun ⟨hi0, hj2⟩ ↦ hex S hS (hi0 ▸ hi) (hj2 ▸ hjS)
      fin_cases i <;> fin_cases j <;> simp_all [pathCost3]
    linarith

/-- `⊤` is an optimal connected GCCP partition on `(pathGraph3, pathCost3)`, with a strict
connectivity gap `gccpCost pathCost3 disconnectedPairPartition3 = -10 < -6 = gccpCost pathCost3 ⊤`.
-/
theorem isOptimalGCCPPartition_pathGraph3_top :
    IsOptimalGCCPPartition pathGraph3 pathCost3
      (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) ∧
      gccpCost pathCost3 disconnectedPairPartition3 <
        gccpCost pathCost3 (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) := by
  obtain ⟨hconn, hcost⟩ := isConnectedPartition_and_gccpCost_pathGraph3_top
  refine ⟨(isOptimalGCCPPartition_iff _ _ _).2 ⟨hconn, fun Q hQ ↦ ?_⟩, ?_⟩
  · rw [hcost]; exact neg_six_le_gccpCost_of_isConnectedPartition hQ
  · rw [gccpCost_disconnectedPairPartition3, hcost]; norm_num

/-- Master, relaxed master, dual `(DP)`, and `rootLowerBound` joint optimality on `pathGraph3`. -/
theorem pathGraph3_master_and_dual_optimality :
    IsMPOptimal pathGraph3 pathCost3 (partitionToMP pathGraph3 ⊤) ∧
      ∃ (y : ↥(Finset.univ : Finset (connectedClusters pathGraph3)) → ℝ) (γ : Fin 3 → ℝ),
        IsRelaxedMPOptimal pathGraph3 Finset.univ pathCost3 y ∧
          IsDPOptimal pathGraph3 Finset.univ pathCost3 γ ∧
          relaxedMPObj pathCost3 Finset.univ y = -6 ∧
          rootLowerBound pathGraph3 pathCost3 γ ≤ gccpCost pathCost3 ⊤ := by
  obtain ⟨hopt_top, -⟩ := isOptimalGCCPPartition_pathGraph3_top
  obtain ⟨hconn_top, hcost_top⟩ := isConnectedPartition_and_gccpCost_pathGraph3_top
  have hmp : IsMPOptimal pathGraph3 pathCost3 (partitionToMP pathGraph3 ⊤) :=
    (isOptimalGCCPPartition_iff_isMPOptimal pathGraph3 pathCost3 ⊤).1 hopt_top
  let y : ↥(Finset.univ : Finset (connectedClusters pathGraph3)) → ℝ :=
    fun S ↦ partitionToMP pathGraph3 ⊤ S.1
  let γ : Fin 3 → ℝ := fun _ ↦ -2
  have hy_feas : IsRelaxedMPFeasible pathGraph3 Finset.univ y :=
    isRelaxedMPFeasible_univ_of_isMPFeasible ((isMPOptimal_iff _ _ _).1 hmp).1
  have hy_obj : relaxedMPObj pathCost3 Finset.univ y = -6 := by
    have hbij : relaxedMPObj pathCost3 Finset.univ y =
        mpObj pathGraph3 pathCost3 (partitionToMP pathGraph3 ⊤) := by
      rw [relaxedMPObj_eq_dotProduct, mpObj_def]
      simp only [dotProduct, mpCostVec_apply, y]
      exact Finset.sum_bij (fun S _ ↦ S.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b _ ↦ ⟨⟨b, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbij, mpObj_partitionToMP pathGraph3 pathCost3 ⊤ hconn_top, hcost_top]
  have hγ_feas : IsDPFeasible pathGraph3 Finset.univ pathCost3 γ := by
    rw [isDPFeasible_iff]; intro S
    have hconn := (mem_connectedClusters_iff pathGraph3 S.1.1).1 S.1.2
    have hsum : ∑ _i ∈ S.1.1, γ _i = -2 * (S.1.1.card : ℝ) := by simp [γ]; ring
    rw [hsum]
    by_cases h02 : (0 : Fin 3) ∈ S.1.1 ∧ (2 : Fin 3) ∈ S.1.1
    · have h1 : (1 : Fin 3) ∈ S.1.1 := by
        by_contra h1not
        have hSeq : S.1.1 = {0, 2} := by ext x; fin_cases x <;> simp [h02.1, h02.2, h1not]
        exact not_connected_induce_zero_two (hSeq ▸ hconn)
      have hSu : S.1.1 = Finset.univ := by ext x; fin_cases x <;> simp [h02.1, h1, h02.2]
      rw [hSu, clusterCost_pathGraph3_univ]; norm_num
    · have hnn : 0 ≤ clusterCost pathCost3 S.1.1 := by
        rw [clusterCost_def]
        refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
        obtain ⟨hjS, hij⟩ := Finset.mem_filter.1 hj
        fin_cases i <;> fin_cases j <;> simp_all [pathCost3]
      have hcard : (0 : ℝ) ≤ S.1.1.card := Nat.cast_nonneg _
      linarith
  have hγ_sum : ∑ i : Fin 3, γ i = -6 := by simp [γ]; norm_num
  have hy_opt : IsRelaxedMPOptimal pathGraph3 Finset.univ pathCost3 y :=
    (isRelaxedMPOptimal_iff _ _ _ _).2 ⟨hy_feas, fun y' hy' ↦ by
      rw [hy_obj, ← hγ_sum]; exact relaxedMP_weak_duality hy' hγ_feas⟩
  have hγ_opt : IsDPOptimal pathGraph3 Finset.univ pathCost3 γ :=
    (isDPOptimal_iff _ _ _ _).2 ⟨hγ_feas, fun γ' hγ' ↦ by
      rw [hγ_sum, ← hy_obj]; exact relaxedMP_weak_duality hy_feas hγ'⟩
  have hmin := inf'_reducedCost_nonpos_of_optimal hy_opt hγ_opt (hy_obj.trans hγ_sum.symm)
  exact ⟨hmp, y, γ, hy_opt, hγ_opt, hy_obj, rootLowerBound_le_gccpCost hmin hconn_top⟩

/-- `{0, 1, 2}` is optimal for `MGCSC` on `(pathGraph3, pathCost3)` at `γ = 0`, and simultaneously
inhabits `(F_{flow})`, `(F^0_{flow})`, `(F_{MTZ})`, and `(F^0_{MTZ})` with all valid inequalities
and repaired symmetry breaking. -/
theorem pathGraph3_pricing_all_formulations :
    let S : Finset (Fin 3) := {0, 1, 2}
    let x := clusterIndicator S
    let z := fun i j : Fin 3 ↦ x i * x j
    IsMGCSCOptimal pathGraph3 pathCost3 0 S ∧
      (∃ f, IsFlowSol pathGraph3 x z f ∧ SatisfiesFlowValidIneqs pathGraph3 x z f) ∧
      (∃ z0 f0, IsAuxFlowSol pathGraph3 x z z0 f0) ∧
      (∃ zm tm ℓm, IsMTZOptimal pathGraph3 pathCost3 0 (mtzIndicator S) zm tm ℓm ∧
        SatisfiesMTZValidIneqs pathGraph3 (mtzIndicator S) zm tm ℓm) ∧
      ∃ za t0a ta ℓ0a ℓa, IsAuxMTZOptimal pathGraph3 pathCost3 0 (mtzIndicator S) za t0a ta ℓ0a ℓa ∧
        SatisfiesAuxMTZLabelBounds (mtzIndicator S) t0a ℓa ∧
        SatisfiesRepairedAuxMTZSymBreak (mtzIndicator S) za t0a := by
  dsimp only
  set S : Finset (Fin 3) := {0, 1, 2}
  have hSu : S = Finset.univ := by decide
  have hconnS : (pathGraph3.induce (S : Set (Fin 3))).Connected := by
    obtain ⟨hc, -⟩ := isConnectedPartition_and_gccpCost_pathGraph3_top
    have hmem : (Finset.univ : Finset (Fin 3)) ∈
        (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts := by
      rw [parts_top_fin3]; simp
    exact hSu ▸ (isConnectedPartition_iff _ _).1 hc Finset.univ hmem
  have hmgcsc : IsMGCSCOptimal pathGraph3 pathCost3 0 S := by
    rw [isMGCSCOptimal_iff]
    refine ⟨hconnS, fun T hT ↦ ?_⟩
    rw [mgcscObj_def, mgcscObj_def]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    rw [hSu, clusterCost_pathGraph3_univ]
    exact neg_six_le_clusterCost_of_connected hT
  have hz_eq : ∀ z' : Fin 3 → Fin 3 → ℝ,
      (∀ i j, i < j → 0 ≤ z' i j) →
      (∀ i j, i < j → z' i j ≤ clusterIndicator S i) →
      (∀ i j, i < j → z' i j ≤ clusterIndicator S j) →
      (∀ i j, i < j → clusterIndicator S i + clusterIndicator S j - 1 ≤ z' i j) →
      ∀ i j, i < j → z' i j = clusterIndicator S i * clusterIndicator S j := by
    intro z' hz0 h1 h2 h3 i j hij
    have := hz0 i j hij; have := h1 i j hij; have := h2 i j hij; have := h3 i j hij
    have hx := clusterIndicator_zero_or_one S
    rcases hx i with hi | hi <;> rcases hx j with hj | hj <;>
      simp only [hi, hj, mul_zero, mul_one] at * <;> linarith
  refine ⟨hmgcsc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z', f, hsol, hval⟩ := bfsTreeFlow_isFlowSol_and_validIneqs hconnS
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (isFlowSol_iff _ _ _ _).1 hsol
    obtain ⟨hv1, hv2, hv3⟩ := (satisfiesFlowValidIneqs_iff _ _ _ _).1 hval
    have heq := hz_eq z' h6 h1 h2 h3
    have hsum_lt : ∀ i : Fin 3, (∑ j with j < i, z' j i) =
        ∑ j with j < i, clusterIndicator S j * clusterIndicator S i :=
      fun i ↦ Finset.sum_congr rfl fun j hj ↦ heq j i (Finset.mem_filter.1 hj).2
    have hsum_gt : ∀ i : Fin 3, (∑ j with i < j, z' i j) =
        ∑ j with i < j, clusterIndicator S i * clusterIndicator S j :=
      fun i ↦ Finset.sum_congr rfl fun j hj ↦ heq i j (Finset.mem_filter.1 hj).2
    refine ⟨f, (isFlowSol_iff _ _ _ _).2
      ⟨fun i j h ↦ heq i j h ▸ h1 i j h, fun i j h ↦ heq i j h ▸ h2 i j h,
       fun i j h ↦ heq i j h ▸ h3 i j h, h4,
       fun i ↦ by rw [← hsum_lt i, ← hsum_gt i]; exact h5 i,
       fun i j h ↦ heq i j h ▸ h6 i j h, h7, h8⟩,
      (satisfiesFlowValidIneqs_iff _ _ _ _).2
      ⟨fun i ↦ by rw [← hsum_gt i]; exact hv1 i,
       fun i j h hadj ↦ heq i j h ▸ hv2 i j h hadj,
       fun i j h hadj ↦ by rw [← heq i j h, ← hsum_gt i]; exact hv3 i j h hadj⟩⟩
  · obtain ⟨z', z0, f0, hsol⟩ := bfsTreeFlow_isAuxFlowSol hconnS
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      (isAuxFlowSol_iff _ _ _ _ _).1 hsol
    have heq := hz_eq z' h11 h1 h2 h3
    exact ⟨z0, f0, (isAuxFlowSol_iff _ _ _ _ _).2
      ⟨fun i j h ↦ heq i j h ▸ h1 i j h, fun i j h ↦ heq i j h ▸ h2 i j h,
       fun i j h ↦ heq i j h ▸ h3 i j h, fun i j h hadj ↦ heq i j h ▸ h4 i j h hadj,
       h5, h6, h7, h8, h9, h10, fun i j h ↦ heq i j h ▸ h11 i j h, h12, h13⟩⟩
  · obtain ⟨zm, tm, ℓm, hmtz, hvalid⟩ := exists_isMTZSol_and_validIneqs_of_connected hconnS
    obtain ⟨zs, ts, ls, hopt⟩ :=
      (isMGCSCOptimal_iff_exists_isMTZOptimal pathGraph3 pathCost3 0 S).1 hmgcsc
    obtain ⟨hms, hexs, hmins⟩ := (isMTZOptimal_iff _ _ _ _ _ _ _).1 hopt
    refine ⟨zm, tm, ℓm,
      (isMTZOptimal_iff _ _ _ _ _ _ _).2 ⟨hmtz, hexs, fun x' z' t' ℓ' hm' hx' ↦ ?_⟩, hvalid⟩
    rw [mtzObj_eq_mgcscObj_of_isMTZSol hmtz, ← mtzObj_eq_mgcscObj_of_isMTZSol hms]
    exact hmins x' z' t' ℓ' hm' hx'
  · obtain ⟨za, t0a, ta, ℓ0a, ℓa, haux, hbounds, hsym⟩ :=
      exists_isAuxMTZSol_and_validIneqs_of_connected hconnS
    obtain ⟨zs, t0s, ts, l0s, ls, hopt⟩ :=
      (isMGCSCOptimal_iff_exists_isAuxMTZOptimal pathGraph3 pathCost3 0 S).1 hmgcsc
    obtain ⟨has, hmins⟩ := (isAuxMTZOptimal_iff _ _ _ _ _ _ _ _ _).1 hopt
    refine ⟨za, t0a, ta, ℓ0a, ℓa,
      (isAuxMTZOptimal_iff _ _ _ _ _ _ _ _ _).2 ⟨haux, fun x' z' t0' t' ℓ0' ℓ' ha' ↦ ?_⟩,
      hbounds, hsym⟩
    rw [mtzObj_eq_mgcscObj_of_isAuxMTZSol haux, ← mtzObj_eq_mgcscObj_of_isAuxMTZSol has]
    exact hmins x' z' t0' t' ℓ0' ℓ' ha'

/-- Connectivity-cut separation on the disconnected candidate `S_bad = {0, 2}` of `pathGraph3`:
its binary indicator satisfies `SatisfiesCliqueIneqs`, has `lspDist = 1` between `0` and `2`, and
violates the connectivity cut with `connCutLHS = -1 < 0`. -/
theorem pathGraph3_connectivity_cut_separation :
    let S_bad : Finset (Fin 3) := {0, 2}
    let x := clusterIndicator S_bad
    let z := fun i j : Fin 3 ↦ x i * x j
    SatisfiesCliqueIneqs x z ∧
      lspDist pathGraph3 S_bad ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 ∧
      connCutLHS z S_bad 0 2 = -1 := by
  dsimp only
  set S_bad : Finset (Fin 3) := {0, 2}
  refine ⟨(satisfiesCliqueIneqs_iff_eq_mul (clusterIndicator_zero_or_one S_bad) _).2
      (fun _ _ _ ↦ rfl),
    (lspDist_eq_one_iff pathGraph3 S_bad ⟨0, by decide⟩ ⟨2, by decide⟩).2
      not_reachable_zero_two_induce,
    connCutLHS_eq_neg_one_of_mem (clusterIndicator_zero_or_one S_bad)
      (fun k ↦ (clusterIndicator_eq_one_iff S_bad k).symm) (fun _ _ _ ↦ rfl)
      (by decide) (by decide) (by decide)⟩

/-- Two-step `ShrinkGraph` contraction trajectory `{0}, {1}, {2} → {0, 1}, {2} → {0, 1, 2}` on
`pathGraph3`, together with edge-selection probability normalization and `multiStartRS` reaching
the global optimum `-6` while `greedyShrink` stalls at `0`. -/
theorem pathGraph3_shrink_and_matheuristic_trajectory :
    (∑ e ∈ pathGraph3.edgeFinset, edgeSelectProb pathGraph3 (fun _ ↦ 1) e = 1) ∧
      gccpCost pathCost3 (greedyShrink pathGraph3 pathCost3).partition = 0 ∧
      ∃ sg₁ sg₂ : ShrinkGraph (Fin 3),
        IsValidShrinkStep pathGraph3 (initShrinkGCCP pathCost3) sg₁ ∧
        IsValidShrinkStep pathGraph3 sg₁ sg₂ ∧
        shrinkGCCPObj sg₂ = -6 ∧
        gccpCost pathCost3 sg₂.partition = -6 ∧
        gccpCost pathCost3 (multiStartRS pathGraph3 pathCost3 [sg₁, sg₂]).partition = -6 := by
  have hprob : ∑ e ∈ pathGraph3.edgeFinset, edgeSelectProb pathGraph3 (fun _ ↦ 1) e = 1 :=
    sum_edgeSelectProb_eq_one pathGraph3_edgeFinset_nonempty (fun _ _ ↦ zero_lt_one)
  let sg₀ := initShrinkGCCP pathCost3
  have hgreedy_fix : greedyOneStep pathGraph3 sg₀ = sg₀ := by
    rw [greedyOneStep_eq_self_iff]
    intro A hA B hB hne ⟨a, ha, b, hb, hadj⟩
    rw [initShrinkGCCP_partition, Finpartition.mem_bot_iff] at hA hB
    obtain ⟨u, -, rfl⟩ := hA; obtain ⟨v, -, rfl⟩ := hB
    rcases Finset.mem_singleton.1 ha with rfl; rcases Finset.mem_singleton.1 hb with rfl
    rw [initShrinkGCCP_edgeCost, crossClusterCost_def, Finset.sum_singleton, Finset.sum_singleton]
    fin_cases a <;> fin_cases b <;> simp_all [symPairCost_def, pathCost3]
  have hgreedy_cost : gccpCost pathCost3 (greedyShrink pathGraph3 pathCost3).partition = 0 := by
    have hit : (greedyOneStep pathGraph3)^[3] sg₀ = sg₀ := by
      simp [Function.iterate_succ_apply', hgreedy_fix]
    rw [greedyShrink_def, Fintype.card_fin, hit, initShrinkGCCP_partition, gccpCost_bot]
  have h0 : ({0} : Finset (Fin 3)) ∈ sg₀.partition.parts := by simp [sg₀]
  have h1 : ({1} : Finset (Fin 3)) ∈ sg₀.partition.parts := by simp [sg₀]
  let sg₁ := shrinkStep sg₀ h0 h1 (by decide)
  have hstep1 : IsValidShrinkStep pathGraph3 sg₀ sg₁ :=
    (isValidShrinkStep_iff _ _ _).2 ⟨{0}, {1}, h0, h1, by decide,
      ⟨0, by decide, 1, by decide, by simp⟩, rfl⟩
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ sg₁.partition.parts := by
    rw [shrinkStep_partition, mem_mergeParts_parts_iff]; exact Or.inl (by decide)
  have h2 : ({2} : Finset (Fin 3)) ∈ sg₁.partition.parts := by
    rw [shrinkStep_partition, mem_mergeParts_parts_iff]
    exact Or.inr ⟨by simp [sg₀], by decide, by decide⟩
  let sg₂ := shrinkStep sg₁ h01 h2 (by decide)
  have hstep2 : IsValidShrinkStep pathGraph3 sg₁ sg₂ :=
    (isValidShrinkStep_iff _ _ _).2 ⟨{0, 1}, {2}, h01, h2, by decide,
      ⟨1, by decide, 2, by decide, by simp⟩, rfl⟩
  have hcons2 : IsGCCPConsistent pathCost3 sg₂ :=
    hstep2.isGCCPConsistent (hstep1.isGCCPConsistent (initShrinkGCCP_isGCCPConsistent pathCost3))
  have hobj2 : shrinkGCCPObj sg₂ = -6 := by
    have hu : ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} := by decide
    have hedge1 : sg₁.edgeCost {0, 1} {2} =
        sg₀.edgeCost {0} {2} + sg₀.edgeCost {1} {2} := by
      rw [hu]; exact shrinkStep_edgeCost_union_left sg₀ h0 h1 (by decide) (by decide)
    rw [shrinkGCCPObj_shrinkStep sg₁ h01 h2 (by decide),
      shrinkGCCPObj_shrinkStep sg₀ h0 h1 (by decide), shrinkGCCPObj_initShrinkGCCP, hedge1,
      initShrinkGCCP_edgeCost, initShrinkGCCP_edgeCost, initShrinkGCCP_edgeCost]
    simp [crossClusterCost_def, symPairCost_def, pathCost3]; norm_num
  have hcost2 : gccpCost pathCost3 sg₂.partition = -6 := by
    rw [← hcons2.shrinkGCCPObj_eq, hobj2]
  have hreach1 : Relation.ReflTransGen (IsValidShrinkStep pathGraph3) sg₀ sg₁ :=
    Relation.ReflTransGen.single hstep1
  have hreach2 : Relation.ReflTransGen (IsValidShrinkStep pathGraph3) sg₀ sg₂ :=
    Relation.ReflTransGen.tail hreach1 hstep2
  have hseeds : ∀ s ∈ ([sg₁, sg₂] : List (ShrinkGraph (Fin 3))),
      Relation.ReflTransGen (IsValidShrinkStep pathGraph3) sg₀ s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl; exacts [hreach1, hreach2]
  have hm_le :
      gccpCost pathCost3 (multiStartRS pathGraph3 pathCost3 [sg₁, sg₂]).partition ≤ -6 := by
    have hle1 := multiStartRS_gccpCost_le_finishGreedy hseeds sg₂ (by simp)
    have hcons_fg := (finishGreedy_of_reachable hreach2).2.2.1
    have hle2 : gccpCost pathCost3 (finishGreedy pathGraph3 sg₂).partition ≤ -6 := by
      rw [← hcons_fg.shrinkGCCPObj_eq, ← hobj2]
      exact finishGreedy_shrinkGCCPObj_le pathGraph3 sg₂
    exact hle1.trans hle2
  have hm_ge :
      -6 ≤ gccpCost pathCost3 (multiStartRS pathGraph3 pathCost3 [sg₁, sg₂]).partition :=
    neg_six_le_gccpCost_of_isConnectedPartition (multiStartRS_isConnectedPartition hseeds)
  exact ⟨hprob, hgreedy_cost, sg₁, sg₂, hstep1, hstep2, hobj2, hcost2, le_antisymm hm_le hm_ge⟩

end PathGraph3

section PawGraph4

/-- Paw graph on `Fin 4` consisting of the triangle `{0, 1, 2}` and pendant edge `{2, 3}`. -/
def pawGraph4 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((i.val ≤ 2 ∧ j.val ≤ 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `pawGraph4`. -/
@[simp]
theorem pawGraph4_adj_iff (i j : Fin 4) :
    pawGraph4.Adj i j ↔
      i ≠ j ∧ ((i.val ≤ 2 ∧ j.val ≤ 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
  rw [pawGraph4]

/-- Decidability of adjacency in `pawGraph4`. -/
instance instDecidableRelPawGraph4Adj : DecidableRel pawGraph4.Adj :=
  fun i j ↦ decidable_of_iff _ (pawGraph4_adj_iff i j).symm

/-- `pawGraph4` is connected. -/
theorem pawGraph4_connected : pawGraph4.Connected := by
  have hr2 : ∀ v : Fin 4, pawGraph4.Reachable v 2 := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (hr2 u).trans (hr2 v).symm⟩

/-- `pawGraph4` has at least one edge (`⊥ < pawGraph4`). -/
theorem bot_lt_pawGraph4 : (⊥ : SimpleGraph (Fin 4)) < pawGraph4 :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have hadj : pawGraph4.Adj 0 1 := by decide
    rw [← h] at hadj; exact hadj

/-- `pawGraph4` omits `{0, 3}` (`pawGraph4 < ⊤`). -/
theorem pawGraph4_lt_top : pawGraph4 < (⊤ : SimpleGraph (Fin 4)) :=
  lt_of_le_of_ne le_top fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 3 := by decide
    rw [← h] at hadj; exact absurd hadj (by decide)

/-- Symmetric zero-diagonal cost matrix on `Fin 4` assigning `-4` to triangle edges on `{0, 1, 2}`
and `+10` to all incident/non-incident pairs involving `3`. -/
def pawCost4 (i j : Fin 4) : ℝ :=
  if i = j then 0 else if i.val ≤ 2 ∧ j.val ≤ 2 then -4 else 10

/-- Definitional unfolding of `pawCost4`. -/
theorem pawCost4_def (i j : Fin 4) :
    pawCost4 i j = if i = j then 0 else if i.val ≤ 2 ∧ j.val ≤ 2 then -4 else 10 := by rfl

/-- `pawCost4` vanishes on the diagonal and is symmetric. -/
theorem pawCost4_diag_and_symm :
    (∀ i : Fin 4, pawCost4 i i = 0) ∧ ∀ i j : Fin 4, pawCost4 i j = pawCost4 j i :=
  ⟨fun i ↦ by simp [pawCost4], fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [pawCost4]⟩

/-- Column pool on `pawGraph4` consisting of all connected clusters of size at most `2` (all four
singletons plus the four connected pairs `{0, 1}`, `{1, 2}`, `{0, 2}`, `{2, 3}`). -/
noncomputable def pawPool4 : Finset (connectedClusters pawGraph4) :=
  singletonPairPool pawGraph4

/-- Definitional unfolding of `pawPool4`. -/
theorem pawPool4_def : pawPool4 = singletonPairPool pawGraph4 := by rfl

private lemma pair_mem_connectedClusters_paw {u v : Fin 4} (hadj : pawGraph4.Adj u v) :
    ({u, v} : Finset (Fin 4)) ∈ connectedClusters pawGraph4 := by
  have hu : ({u} : Finset (Fin 4)) ∪ {v} = {u, v} := by ext x; simp
  refine (mem_connectedClusters_iff _ _).2 (hu ▸ connected_induce_union
    (connected_induce_singleton pawGraph4 u) (connected_induce_singleton pawGraph4 v)
    ⟨u, by simp, v, by simp, hadj⟩)

private noncomputable def pawPair (u v : Fin 4) (hadj : pawGraph4.Adj u v) : pawPool4 :=
  ⟨⟨{u, v}, pair_mem_connectedClusters_paw hadj⟩,
    (mem_singletonPairPool_iff pawGraph4 _).2 Finset.card_le_two⟩

private noncomputable def pawSing (u : Fin 4) : pawPool4 :=
  ⟨⟨{u}, singleton_mem_connectedClusters pawGraph4 u⟩,
    (mem_singletonPairPool_iff pawGraph4 _).2 (by simp)⟩

@[simp] private lemma pawPair_val (u v : Fin 4) (h : pawGraph4.Adj u v) :
    (pawPair u v h).1.1 = {u, v} := rfl

@[simp] private lemma pawSing_val (u : Fin 4) : (pawSing u).1.1 = {u} := rfl

private lemma paw_ne_of_val {a b : pawPool4} (h : a.1.1 ≠ b.1.1) : a ≠ b :=
  fun e ↦ h (congrArg (fun x : pawPool4 ↦ x.1.1) e)

private lemma pawPair_ne {u₁ v₁ u₂ v₂ : Fin 4} {h₁ : pawGraph4.Adj u₁ v₁}
    {h₂ : pawGraph4.Adj u₂ v₂} (hne : ({u₁, v₁} : Finset (Fin 4)) ≠ {u₂, v₂}) :
    pawPair u₁ v₁ h₁ ≠ pawPair u₂ v₂ h₂ :=
  paw_ne_of_val hne

/-- Fractional `(Relaxed MP)_S` vector on `pawPool4` assigning `1 / 2` to `{0, 1}`, `{1, 2}`,
`{0, 2}`, `1` to `{3}`, and `0` to all other columns. -/
noncomputable def pawFracY (S : pawPool4) : ℝ :=
  if S.1.1 = {0, 1} ∨ S.1.1 = {1, 2} ∨ S.1.1 = {0, 2} then 1 / 2
  else if S.1.1 = {3} then 1 else 0

/-- Definitional unfolding of `pawFracY`. -/
theorem pawFracY_def (S : pawPool4) :
    pawFracY S =
      if S.1.1 = {0, 1} ∨ S.1.1 = {1, 2} ∨ S.1.1 = {0, 2} then 1 / 2
      else if S.1.1 = {3} then 1 else 0 := by rfl

/-- Integral restricted master vector on `pawPool4` selecting `{0, 1}`, `{2}`, and `{3}`. -/
noncomputable def pawIntY (S : pawPool4) : ℝ :=
  if S.1.1 = {0, 1} ∨ S.1.1 = {2} ∨ S.1.1 = {3} then 1 else 0

/-- Definitional unfolding of `pawIntY`. -/
theorem pawIntY_def (S : pawPool4) :
    pawIntY S = if S.1.1 = {0, 1} ∨ S.1.1 = {2} ∨ S.1.1 = {3} then 1 else 0 := by rfl

private lemma eq_pair_of_mem_pawPool4 {S : pawPool4} {u v : Fin 4} (hne : u ≠ v)
    (hu : u ∈ S.1.1) (hv : v ∈ S.1.1) : S.1.1 = {u, v} := by
  have hsub : ({u, v} : Finset (Fin 4)) ⊆ S.1.1 := fun x hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hu
    · exact Finset.mem_singleton.1 hx' ▸ hv
  have hle : S.1.1.card ≤ ({u, v} : Finset (Fin 4)).card := by
    rw [Finset.card_pair hne]; exact (mem_singletonPairPool_iff pawGraph4 S.1).1 S.2
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

private lemma sum_filter_pawPool4_pair {p : pawPool4 → Prop} [DecidablePred p]
    {a b : pawPool4} (f : pawPool4 → ℝ) (hab : a ≠ b) (ha : p a) (hb : p b)
    (hz : ∀ S : pawPool4, p S → S ≠ a → S ≠ b → f S = 0) :
    (∑ S : pawPool4 with p S, f S) = f a + f b := by
  rw [← Finset.sum_subset (s₁ := {a, b})
    (fun S hS ↦ by
      rcases Finset.mem_insert.1 hS with rfl | hS'
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
      · rw [Finset.mem_singleton.1 hS']; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
    (fun S hS hnot ↦ hz S (Finset.mem_filter.1 hS).2
      (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))),
    Finset.sum_pair hab]

private lemma sum_pawPool4_three {a b d : pawPool4} {f : pawPool4 → ℝ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hz : ∀ S : pawPool4, S ≠ a → S ≠ b → S ≠ d → f S = 0) :
    (∑ S : pawPool4, f S) = f a + f b + f d := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset pawPool4))
    (fun S _ hnot ↦ hz S (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))
      (fun h ↦ hnot (by simp [h]))),
    Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd, add_assoc]

private lemma pawFracY_feasible_and_obj :
    IsRelaxedMPFeasible pawGraph4 pawPool4 pawFracY ∧
      relaxedMPObj pawCost4 pawPool4 pawFracY = -6 := by
  let C01 := pawPair 0 1 (by decide)
  let C12 := pawPair 1 2 (by decide)
  let C02 := pawPair 0 2 (by decide)
  let C3 := pawSing 3
  have hfeas : IsRelaxedMPFeasible pawGraph4 pawPool4 pawFracY := by
    rw [isRelaxedMPFeasible_iff]
    refine ⟨fun i ↦ ?_, fun S ↦ by dsimp [pawFracY]; split_ifs <;> norm_num⟩
    fin_cases i
    · change (∑ S : pawPool4 with (0 : Fin 4) ∈ S.1.1, pawFracY S) = 1
      rw [sum_filter_pawPool4_pair pawFracY (a := C01) (b := C02)
        (pawPair_ne (by decide)) (by simp [C01]) (by simp [C02])]
      · simp [pawFracY, C01, C02]; norm_num
      · intro S hm h1 h2; dsimp [pawFracY]; split_ifs with htr h3
        · rcases htr with h | h | h
          exacts [absurd (Subtype.ext (Subtype.ext h)) h1,
            absurd (h ▸ hm) (by decide), absurd (Subtype.ext (Subtype.ext h)) h2]
        · exact absurd (h3 ▸ hm) (by decide)
        · rfl
    · change (∑ S : pawPool4 with (1 : Fin 4) ∈ S.1.1, pawFracY S) = 1
      rw [sum_filter_pawPool4_pair pawFracY (a := C01) (b := C12)
        (pawPair_ne (by decide)) (by simp [C01]) (by simp [C12])]
      · simp [pawFracY, C01, C12]; norm_num
      · intro S hm h1 h2; dsimp [pawFracY]; split_ifs with htr h3
        · rcases htr with h | h | h
          exacts [absurd (Subtype.ext (Subtype.ext h)) h1,
            absurd (Subtype.ext (Subtype.ext h)) h2, absurd (h ▸ hm) (by decide)]
        · exact absurd (h3 ▸ hm) (by decide)
        · rfl
    · change (∑ S : pawPool4 with (2 : Fin 4) ∈ S.1.1, pawFracY S) = 1
      rw [sum_filter_pawPool4_pair pawFracY (a := C12) (b := C02)
        (pawPair_ne (by decide)) (by simp [C12]) (by simp [C02])]
      · simp [pawFracY, C12, C02]; norm_num
      · intro S hm h1 h2; dsimp [pawFracY]; split_ifs with htr h3
        · rcases htr with h | h | h
          exacts [absurd (h ▸ hm) (by decide),
            absurd (Subtype.ext (Subtype.ext h)) h1, absurd (Subtype.ext (Subtype.ext h)) h2]
        · exact absurd (h3 ▸ hm) (by decide)
        · rfl
    · change (∑ S : pawPool4 with (3 : Fin 4) ∈ S.1.1, pawFracY S) = 1
      rw [Finset.sum_eq_single C3]
      · have hnot : ¬(({3} : Finset (Fin 4)) = {0, 1} ∨ ({3} : Finset (Fin 4)) = {1, 2} ∨
            ({3} : Finset (Fin 4)) = {0, 2}) := by decide
        simp [pawFracY, C3, hnot]
      · intro S hS hne; have hm := (Finset.mem_filter.1 hS).2
        dsimp [pawFracY]; split_ifs with htr h3
        · rcases htr with h | h | h <;> exact absurd (h ▸ hm) (by decide)
        · exact absurd (Subtype.ext (Subtype.ext h3)) hne
        · rfl
      · exact fun hnot ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ C3, by simp [C3]⟩) hnot
  have hobj : relaxedMPObj pawCost4 pawPool4 pawFracY = -6 := by
    rw [relaxedMPObj_eq_dotProduct]
    simp only [dotProduct, mpCostVec_apply]
    rw [sum_pawPool4_three (a := C01) (b := C12) (d := C02)
      (pawPair_ne (by decide)) (pawPair_ne (by decide)) (pawPair_ne (by decide))]
    · simp only [C01, C12, C02, pawPair_val, pawFracY]
      rw [clusterCost_pair pawCost4 (by decide : (0 : Fin 4) < 1),
        clusterCost_pair pawCost4 (by decide : (1 : Fin 4) < 2),
        clusterCost_pair pawCost4 (by decide : (0 : Fin 4) < 2)]
      norm_num [pawCost4]
    · intro S h1 h2 h3; dsimp [pawFracY]; split_ifs with htr hs3
      · rcases htr with h | h | h
        · exact absurd (Subtype.ext (Subtype.ext h)) h1
        · exact absurd (Subtype.ext (Subtype.ext h)) h2
        · exact absurd (Subtype.ext (Subtype.ext h)) h3
      · rw [hs3, clusterCost_singleton, zero_mul]
      · ring
  exact ⟨hfeas, hobj⟩

private lemma paw_gamma_pair_le {u v : Fin 4} (hlt : u < v) :
    (if u = 3 then (0 : ℝ) else -2) + (if v = 3 then 0 else -2) ≤ pawCost4 u v := by
  have hne : u ≠ v := hlt.ne
  by_cases htri : u.val ≤ 2 ∧ v.val ≤ 2
  · have hu3 : u ≠ 3 := fun h ↦ by subst h; omega
    have hv3 : v ≠ 3 := fun h ↦ by subst h; omega
    simp [pawCost4, hne, htri, hu3, hv3]; norm_num
  · simp only [pawCost4, hne, htri, ↓reduceIte]
    split_ifs <;> norm_num

private lemma pawFracY_isRelaxedMPOptimal :
    IsRelaxedMPOptimal pawGraph4 pawPool4 pawCost4 pawFracY := by
  obtain ⟨hfeas, hobj⟩ := pawFracY_feasible_and_obj
  let γ4 : Fin 4 → ℝ := fun i ↦ if i = 3 then 0 else -2
  have hγ4_feas : IsDPFeasible pawGraph4 pawPool4 pawCost4 γ4 := by
    rw [isDPFeasible_iff]; intro S
    have hcard : S.1.1.card ≤ 2 := (mem_singletonPairPool_iff pawGraph4 S.1).1 S.2
    have hp : 1 ≤ S.1.1.card := Finset.card_pos.2 (nonempty_of_mem_connectedClusters S.1.2)
    have hcases : S.1.1.card = 1 ∨ S.1.1.card = 2 := by omega
    rcases hcases with hc1 | hc2
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc1
      rw [hv, Finset.sum_singleton, clusterCost_singleton]
      dsimp [γ4]; split_ifs <;> norm_num
    · obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.1 hc2
      rw [hSuv, Finset.sum_pair huv]
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [clusterCost_pair pawCost4 hlt]; exact paw_gamma_pair_le hlt
      · rw [Finset.pair_comm u v, clusterCost_pair pawCost4 hgt, add_comm]
        exact paw_gamma_pair_le hgt
  have hγ4_sum : ∑ i : Fin 4, γ4 i = -6 := by
    rw [Fin.sum_univ_four]; norm_num [γ4]
  exact (isRelaxedMPOptimal_iff _ _ _ _).2 ⟨hfeas, fun y' hy' ↦ by
    rw [hobj, ← hγ4_sum]; exact relaxedMP_weak_duality hy' hγ4_feas⟩

private lemma nonneg_clusterCost_paw_of_ne {S : Finset (Fin 4)}
    (hcard : S.card ≤ 2) (hne : S.Nonempty)
    (h01 : S ≠ {0, 1}) (h12 : S ≠ {1, 2}) (h02 : S ≠ {0, 2}) :
    0 ≤ clusterCost pawCost4 S := by
  have hp : 1 ≤ S.card := Finset.card_pos.2 hne
  have hcases : S.card = 1 ∨ S.card = 2 := by omega
  have hlt_case : ∀ {a b : Fin 4}, a < b → ({a, b} : Finset (Fin 4)) ≠ {0, 1} →
      ({a, b} : Finset (Fin 4)) ≠ {1, 2} → ({a, b} : Finset (Fin 4)) ≠ {0, 2} →
      0 ≤ pawCost4 a b := by
    intro a b hab n01 n12 n02
    have hne_ab : a ≠ b := hab.ne
    simp only [pawCost4, hne_ab, ↓reduceIte]
    split_ifs with htri
    · exfalso
      have hlt_val : a.val < b.val := hab
      have hcases_ab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
        rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
        simp only [Fin.ext_iff] at *; omega
      rcases hcases_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n01 rfl
      · exact n12 rfl
      · exact n02 rfl
    · norm_num
  rcases hcases with hc1 | hc2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc1; rw [hv, clusterCost_singleton]
  · obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.1 hc2
    rw [hSuv] at h01 h12 h02 ⊢
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [clusterCost_pair pawCost4 hlt]; exact hlt_case hlt h01 h12 h02
    · rw [Finset.pair_comm u v] at h01 h12 h02 ⊢
      rw [clusterCost_pair pawCost4 hgt]; exact hlt_case hgt h01 h12 h02

private lemma sum_pawIntY_vertex {v : Fin 4} {C : pawPool4} (hvC : v ∈ C.1.1)
    (hC1 : pawIntY C = 1) (hz : ∀ S : pawPool4, v ∈ S.1.1 → S ≠ C → pawIntY S = 0) :
    (∑ S : pawPool4 with v ∈ S.1.1, pawIntY S) = 1 := by
  rw [Finset.sum_eq_single C]
  · exact hC1
  · exact fun S hS hne ↦ hz S (Finset.mem_filter.1 hS).2 hne
  · exact fun hnot ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ C, hvC⟩) hnot

private lemma pawIntY_isRestrictedMPOptimal :
    IsRestrictedMPOptimal pawGraph4 pawPool4 pawCost4 pawIntY ∧
      relaxedMPObj pawCost4 pawPool4 pawIntY = -4 := by
  let C01 := pawPair 0 1 (by decide)
  let C12 := pawPair 1 2 (by decide)
  let C02 := pawPair 0 2 (by decide)
  let C2 := pawSing 2
  let C3 := pawSing 3
  have hint_feas : IsRestrictedMPFeasible pawGraph4 pawPool4 pawIntY := by
    rw [isRestrictedMPFeasible_iff]
    refine ⟨fun S ↦ by dsimp [pawIntY]; split_ifs <;> simp, fun i ↦ ?_⟩
    fin_cases i
    · refine sum_pawIntY_vertex (v := 0) (C := C01) (by simp [C01]) (by simp [pawIntY, C01])
        fun S hm hne ↦ ?_
      dsimp [pawIntY]; split_ifs with h; swap; · rfl
      rcases h with h | h | h
      · exact absurd (Subtype.ext (Subtype.ext h)) hne
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
    · refine sum_pawIntY_vertex (v := 1) (C := C01) (by simp [C01]) (by simp [pawIntY, C01])
        fun S hm hne ↦ ?_
      dsimp [pawIntY]; split_ifs with h; swap; · rfl
      rcases h with h | h | h
      · exact absurd (Subtype.ext (Subtype.ext h)) hne
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
    · refine sum_pawIntY_vertex (v := 2) (C := C2) (by simp [C2]) (by simp [pawIntY, C2])
        fun S hm hne ↦ ?_
      dsimp [pawIntY]; split_ifs with h; swap; · rfl
      rcases h with h | h | h
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
      · exact absurd (Subtype.ext (Subtype.ext h)) hne
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
    · refine sum_pawIntY_vertex (v := 3) (C := C3) (by simp [C3]) (by simp [pawIntY, C3])
        fun S hm hne ↦ ?_
      dsimp [pawIntY]; split_ifs with h; swap; · rfl
      rcases h with h | h | h
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
      · exfalso; rw [h] at hm; exact absurd hm (by decide)
      · exact absurd (Subtype.ext (Subtype.ext h)) hne
  have hint_obj : relaxedMPObj pawCost4 pawPool4 pawIntY = -4 := by
    rw [relaxedMPObj_eq_dotProduct]
    simp only [dotProduct, mpCostVec_apply]
    rw [Finset.sum_eq_single C01]
    · simp only [C01, pawPair_val, pawIntY, true_or, ↓reduceIte, mul_one]
      rw [clusterCost_pair pawCost4 (by decide : (0 : Fin 4) < 1)]; norm_num [pawCost4]
    · intro S _ hne; dsimp [pawIntY]; split_ifs with h
      · rcases h with h | h | h
        · exact absurd (Subtype.ext (Subtype.ext h)) hne
        · rw [h, clusterCost_singleton, zero_mul]
        · rw [h, clusterCost_singleton, zero_mul]
      · ring
    · intro hnot; exact absurd (Finset.mem_univ C01) hnot
  refine ⟨(isRestrictedMPOptimal_iff _ _ _ _).2 ⟨hint_feas, fun y' hy' ↦ ?_⟩, hint_obj⟩
  obtain ⟨hy'01, hy'cov⟩ := (isRestrictedMPFeasible_iff _ _ _).1 hy'
  have hy'nn : ∀ S : pawPool4, 0 ≤ y' S := fun S ↦ by rcases hy'01 S with h | h <;> linarith
  have hle_pair : ∀ (a b : pawPool4) (v : Fin 4), a ≠ b → v ∈ a.1.1 → v ∈ b.1.1 →
      y' a + y' b ≤ 1 := fun a b v hab hva hvb ↦ by
    rw [← hy'cov v, ← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun S hS ↦ by
        rcases Finset.mem_insert.1 hS with rfl | hS'
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hva⟩
        · rw [Finset.mem_singleton.1 hS']; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvb⟩)
      (fun S _ _ ↦ hy'nn S)
  have h0 : y' C01 + y' C02 ≤ 1 :=
    hle_pair C01 C02 0 (pawPair_ne (by decide)) (by simp [C01]) (by simp [C02])
  have h1 : y' C01 + y' C12 ≤ 1 :=
    hle_pair C01 C12 1 (pawPair_ne (by decide)) (by simp [C01]) (by simp [C12])
  have h2 : y' C12 + y' C02 ≤ 1 :=
    hle_pair C12 C02 2 (pawPair_ne (by decide)) (by simp [C12]) (by simp [C02])
  have htri_le : y' C01 + y' C12 + y' C02 ≤ 1 := by
    rcases hy'01 C01 with h01 | h01 <;> rcases hy'01 C12 with h12 | h12 <;>
      rcases hy'01 C02 with h02 | h02 <;> linarith
  have hterm_ge : ∀ S : pawPool4,
      (if S = C01 ∨ S = C12 ∨ S = C02 then -4 * y' S else 0) ≤
        clusterCost pawCost4 S.1.1 * y' S := by
    intro S; split_ifs with htr
    · rcases htr with rfl | rfl | rfl
      · simp only [C01, pawPair_val]
        rw [clusterCost_pair pawCost4 (by decide : (0 : Fin 4) < 1)]; norm_num [pawCost4]
      · simp only [C12, pawPair_val]
        rw [clusterCost_pair pawCost4 (by decide : (1 : Fin 4) < 2)]; norm_num [pawCost4]
      · simp only [C02, pawPair_val]
        rw [clusterCost_pair pawCost4 (by decide : (0 : Fin 4) < 2)]; norm_num [pawCost4]
    · exact mul_nonneg (nonneg_clusterCost_paw_of_ne
        ((mem_singletonPairPool_iff pawGraph4 S.1).1 S.2)
        (nonempty_of_mem_connectedClusters S.1.2)
        (fun h ↦ htr (Or.inl (Subtype.ext (Subtype.ext h))))
        (fun h ↦ htr (Or.inr (Or.inl (Subtype.ext (Subtype.ext h)))))
        (fun h ↦ htr (Or.inr (Or.inr (Subtype.ext (Subtype.ext h)))))) (hy'nn S)
  rw [hint_obj, relaxedMPObj_eq_dotProduct]
  simp only [dotProduct, mpCostVec_apply]
  have hsum_lb := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) ↦ hterm_ge S
  rw [sum_pawPool4_three (a := C01) (b := C12) (d := C02)
    (pawPair_ne (by decide)) (pawPair_ne (by decide)) (pawPair_ne (by decide))] at hsum_lb
  · simp only [true_or, or_true, ↓reduceIte] at hsum_lb; linarith
  · intro S e1 e2 e3; simp [e1, e2, e3]

/-- **Fractional LP optimum, Ryan–Foster branching trigger, and strict integrality gap on
`pawGraph4`**:
1. `pawFracY` is optimal for `(Relaxed MP)_{pawPool4}` with objective `-6` (certified by dual
   `γ = ![-2, -2, -2, 0]`),
2. `pairWeight pawPool4 pawFracY 0 1 = 1 / 2` triggers Ryan–Foster branching into compatible left
   and right child nodes, and
3. `pawIntY` is optimal for the integral restricted master `IsRestrictedMPOptimal` on `pawPool4`
   with strictly larger objective `-4 > -6`. -/
theorem pawGraph4_fractional_branching_and_integrality_gap :
    IsRelaxedMPOptimal pawGraph4 pawPool4 pawCost4 pawFracY ∧
      relaxedMPObj pawCost4 pawPool4 pawFracY = -6 ∧
      pairWeight pawPool4 pawFracY 0 1 = 1 / 2 ∧
      (0 < pairWeight pawPool4 pawFracY 0 1 ∧ pairWeight pawPool4 pawFracY 0 1 < 1) ∧
      IsRFCompatible ((RFNode.root : RFNode (Fin 4)).leftBranch 0 1) ∧
      IsRFCompatible ((RFNode.root : RFNode (Fin 4)).rightBranch 0 1) ∧
      IsRestrictedMPOptimal pawGraph4 pawPool4 pawCost4 pawIntY ∧
      relaxedMPObj pawCost4 pawPool4 pawIntY = -4 := by
  let C01 := pawPair 0 1 (by decide)
  have hpw01 : pairWeight pawPool4 pawFracY 0 1 = 1 / 2 := by
    rw [pairWeight_def, Finset.sum_eq_single C01]
    · simp [pawFracY, C01]
    · intro S hS hne
      obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hS
      exact absurd (Subtype.ext (Subtype.ext (eq_pair_of_mem_pawPool4 (by decide) h0 h1))) hne
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ C01, by simp [C01]⟩) hnot
  have hcomp_left : IsRFCompatible ((RFNode.root : RFNode (Fin 4)).leftBranch 0 1) := by
    refine (isRFCompatible_iff _).2
      ⟨⊥, (respectsRFNode_leftBranch_iff _ 0 1 ⊥).2 ⟨respectsRFNode_root ⊥, fun S hS ↦ ?_⟩⟩
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hS
    rintro ⟨h0, h1⟩; rw [Finset.mem_singleton] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hcomp_right : IsRFCompatible ((RFNode.root : RFNode (Fin 4)).rightBranch 0 1) :=
    (isRFCompatible_iff_eqvGen _).2 (by simp)
  exact ⟨pawFracY_isRelaxedMPOptimal, pawFracY_feasible_and_obj.2, hpw01,
    ⟨by linarith, by linarith⟩, hcomp_left, hcomp_right, pawIntY_isRestrictedMPOptimal.1,
    pawIntY_isRestrictedMPOptimal.2⟩

end PawGraph4

end Papers.arxiv_2104_05454
