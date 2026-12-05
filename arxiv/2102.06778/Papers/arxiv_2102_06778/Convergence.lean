module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Themistoklis
   Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis, "Distributed Event-Triggered
   Algorithms for Finite-Time Privacy-Preserving Quantized Average Consensus", arXiv:2102.06778
   (v1), https://arxiv.org/abs/2102.06778. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06778.LeadingMass

import Papers.arxiv_2102_06778.Privacy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite-Time Convergence Theorems and Smart Grid Application (`arXiv:2102.06778v1`)

This module formalizes the repaired finite-time quantized average consensus theorems for the
non-privacy baseline, Algorithm 1, and Algorithm 2 (Theorems 1–3), together with the Appendix A
eight-household smart grid power-request application (Fig. 1), using canonical `Digraph` carriers
and standard Lean axioms.

## Source correspondence

- Theorem 1: repaired finite-time and eventual quantized average consensus
  `conver_quant_av_repaired` and `conver_quant_av_eventual` for `baselineRun`.
- Theorem 2: repaired finite-time and eventual quantized average consensus
  `privacy_conver_quant_av_repaired` and `privacy_conver_quant_av_eventual` for Algorithm 1
  (`alg1Run`).
- Theorem 3: repaired finite-time and eventual quantized average consensus
  `privacy_conver_quant_av_alg2_repaired` and `privacy_conver_quant_av_alg2_eventual` for
  Algorithm 2 (`alg2Run`), reusing `alg2YInit_sum`.
- Appendix A (Fig. 1): eight-household strongly connected digraph `smartGridDigraph`, initial
  daily demands `smartGridDemand` (sum `252`), Algorithm 1 distorted demand
  `smartGridAlg1Distorted` (`smartGridAlg1_realizable`), Algorithm 2 distorted demand
  `smartGridAlg2Distorted` (`smartGridAlg2_realizable`), and exact consensus / total power demand
  recovery `smartGrid_alg1_total_demand` and `smartGrid_alg2_total_demand`.

The quadratic `m^2`-based worst-case step bounds stated for Theorems 1–3 are replaced by the
finite-state cover bound `coverStepBound D (fun _ ↦ 0)` (Theorems 1 and 3) and
`coverStepBound D L` (Theorem 2); explicit counterexamples to the quadratic bounds are proved in
`Counterexamples.lean` and summarized in `README.md`.
-/

public section

namespace Papers.arxiv_2102_06778

/-! ### Repaired Finite-Time Convergence Theorems (Theorems 1–3) -/

section ConvergenceTheorems

/-- Repaired Theorem 1: on any strongly connected finite digraph with at least two vertices, the
non-privacy quantized mass-summation baseline achieves quantized average consensus within
`coverStepBound D (fun _ ↦ 0)` steps. -/
theorem conver_quant_av_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering) (y₀ : V → ℤ) :
    AchievesQuantizedConsensusWithin y₀ (baselineRun D P hD.outDegree_pos y₀)
      (coverStepBound D (fun _ ↦ 0)) := by
  have hrun : baselineRun D P hD.outDegree_pos y₀ =
      runIter D P hD.outDegree_pos (fun _ _ ↦ 0) y₀ :=
    funext (baselineRun_def D P hD.outDegree_pos y₀)
  rw [hrun]
  exact runIter_achievesQuantizedConsensusWithin hD P (fun _ _ ↦ le_rfl) (fun _ ↦ 0)
    (fun _ _ _ ↦ rfl) y₀ y₀ (by simp)

/-- Eventual quantized average consensus for the non-privacy baseline (Theorem 1). -/
theorem conver_quant_av_eventual {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering) (y₀ : V → ℤ) :
    AchievesQuantizedConsensus y₀ (baselineRun D P hD.outDegree_pos y₀) :=
  (conver_quant_av_repaired hD P y₀).achievesQuantizedConsensus

/-- Repaired Theorem 2: under admissible Algorithm 1 offset schedules `(L, uSeq)`, `alg1Run`
achieves quantized average consensus within `coverStepBound D L` steps on any strongly connected
digraph with at least two vertices. -/
theorem privacy_conver_quant_av_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ}
    (hvalid : IsValidAlg1Offsets D Vp L uSeq) (y₀ : V → ℤ) :
    AchievesQuantizedConsensusWithin y₀ (alg1Run D P hD.outDegree_pos Vp L uSeq y₀)
      (coverStepBound D L) := by
  classical
  have hrun : alg1Run D P hD.outDegree_pos Vp L uSeq y₀ =
      runIter D P hD.outDegree_pos (alg1StepOffset Vp uSeq) (alg1YInit Vp L uSeq y₀) :=
    funext (alg1Run_def D P hD.outDegree_pos Vp L uSeq y₀)
  have hnonneg : ∀ v l, 0 ≤ alg1StepOffset Vp uSeq v l := by
    intro v l
    by_cases hv : v ∈ Vp
    · rw [alg1StepOffset_mem Vp uSeq hv l]
      rcases le_or_gt l (L v) with hl | hl
      · exact ((isValidAlg1Offsets_iff D Vp L uSeq).mp hvalid v hv).2.1 l hl
      · rw [((isValidAlg1Offsets_iff D Vp L uSeq).mp hvalid v hv).2.2.1 l hl]
    · rw [alg1StepOffset_notMem Vp uSeq hv l]
  have hzero : ∀ v l, L v < l → alg1StepOffset Vp uSeq v l = 0 := by
    intro v l hl
    by_cases hv : v ∈ Vp
    · rw [alg1StepOffset_mem Vp uSeq hv l]
      exact ((isValidAlg1Offsets_iff D Vp L uSeq).mp hvalid v hv).2.2.1 l hl
    · exact alg1StepOffset_notMem Vp uSeq hv l
  have hsum : ∑ v : V,
      (alg1YInit Vp L uSeq y₀ v + ∑ l ∈ Finset.range (L v + 1), alg1StepOffset Vp uSeq v l) =
      ∑ v : V, y₀ v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ Vp
    · rw [alg1YInit_mem Vp L uSeq y₀ hv, alg1UInit_def]
      have h1 : ∑ l ∈ Finset.range (L v + 1), alg1StepOffset Vp uSeq v l =
          ∑ l ∈ Finset.range (L v + 1), uSeq v l :=
        Finset.sum_congr rfl fun l _ ↦ alg1StepOffset_mem Vp uSeq hv l
      rw [h1]
      ring
    · rw [alg1YInit_notMem Vp L uSeq y₀ hv,
        Finset.sum_eq_zero fun l _ ↦ alg1StepOffset_notMem Vp uSeq hv l, add_zero]
  rw [hrun]
  exact runIter_achievesQuantizedConsensusWithin hD P hnonneg L hzero
    (alg1YInit Vp L uSeq y₀) y₀ hsum

/-- Eventual quantized average consensus for Algorithm 1 (Theorem 2). -/
theorem privacy_conver_quant_av_eventual {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ}
    (hvalid : IsValidAlg1Offsets D Vp L uSeq) (y₀ : V → ℤ) :
    AchievesQuantizedConsensus y₀ (alg1Run D P hD.outDegree_pos Vp L uSeq y₀) :=
  (privacy_conver_quant_av_repaired hD P hvalid y₀).achievesQuantizedConsensus

/-- Repaired Theorem 3: for any edge-offset assignment `uEdge`, Algorithm 2 achieves quantized
average consensus within `coverStepBound D (fun _ ↦ 0)` steps on any strongly connected digraph
with at least two vertices. -/
theorem privacy_conver_quant_av_alg2_repaired {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) :
    AchievesQuantizedConsensusWithin y₀ (alg2Run D P hD.outDegree_pos uEdge y₀)
      (coverStepBound D (fun _ ↦ 0)) := by
  have hrun : alg2Run D P hD.outDegree_pos uEdge y₀ =
      runIter D P hD.outDegree_pos (fun _ _ ↦ 0) (alg2YInit D uEdge y₀) :=
    funext (alg2Run_def D P hD.outDegree_pos uEdge y₀)
  have hsum : ∑ v : V, (alg2YInit D uEdge y₀ v + ∑ _ ∈ Finset.range (0 + 1), (0 : ℤ)) =
      ∑ v : V, y₀ v := by
    simpa only [Finset.sum_const_zero, add_zero] using alg2YInit_sum D uEdge y₀
  rw [hrun]
  exact runIter_achievesQuantizedConsensusWithin hD P (fun _ _ ↦ le_rfl) (fun _ ↦ 0)
    (fun _ _ _ ↦ rfl) (alg2YInit D uEdge y₀) y₀ hsum

/-- Eventual quantized average consensus for Algorithm 2 (Theorem 3). -/
theorem privacy_conver_quant_av_alg2_eventual {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) :
    AchievesQuantizedConsensus y₀ (alg2Run D P hD.outDegree_pos uEdge y₀) :=
  (privacy_conver_quant_av_alg2_repaired hD P uEdge y₀).achievesQuantizedConsensus

end ConvergenceTheorems

/-! ### Appendix A: Smart Grid Power-Request Application -/

section SmartGridApplication

/-- Eight-household smart grid communication digraph from Appendix A (Fig. 1), indexing
`b₁, ..., b₈` as `0, ..., 7` with symmetric links
`0-1, 0-3, 1-4, 2-3, 2-6, 3-4, 3-6, 4-5, 4-7, 5-7`. -/
def smartGridDigraph : Digraph (Fin 8) :=
  Digraph.ofArcSet
    {(0, 1), (1, 0), (0, 3), (3, 0), (1, 4), (4, 1), (2, 3), (3, 2), (2, 6), (6, 2),
     (3, 4), (4, 3), (3, 6), (6, 3), (4, 5), (5, 4), (4, 7), (7, 4), (5, 7), (7, 5)}

/-- Definitional expansion of `smartGridDigraph`. -/
theorem smartGridDigraph_def :
    smartGridDigraph = Digraph.ofArcSet
      {(0, 1), (1, 0), (0, 3), (3, 0), (1, 4), (4, 1), (2, 3), (3, 2), (2, 6), (6, 2),
       (3, 4), (4, 3), (3, 6), (6, 3), (4, 5), (5, 4), (4, 7), (7, 4), (5, 7), (7, 5)} := by
  rfl

/-- Characterization of adjacency in `smartGridDigraph`. -/
@[simp] theorem smartGridDigraph_adj (u v : Fin 8) :
    smartGridDigraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3)) ∨ (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
        (u = 2 ∧ (v = 3 ∨ v = 6)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6)) ∨
        (u = 4 ∧ (v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7)) ∨ (u = 5 ∧ (v = 4 ∨ v = 7)) ∨
        (u = 6 ∧ (v = 2 ∨ v = 3)) ∨ (u = 7 ∧ (v = 4 ∨ v = 5)) := by
  rw [smartGridDigraph_def, Digraph.ofArcSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
  fin_cases u <;> fin_cases v <;> simp

/-- `smartGridDigraph` has no self-loops. -/
theorem smartGridDigraph_isLoopless : smartGridDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v
  fin_cases v <;> simp

/-- `smartGridDigraph` is strongly connected. -/
theorem smartGridDigraph_isStronglyConnected : smartGridDigraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : smartGridDigraph.Adj 0 1 := by simp
  have h10 : smartGridDigraph.Adj 1 0 := by simp
  have h03 : smartGridDigraph.Adj 0 3 := by simp
  have h30 : smartGridDigraph.Adj 3 0 := by simp
  have h14 : smartGridDigraph.Adj 1 4 := by simp
  have h41 : smartGridDigraph.Adj 4 1 := by simp
  have h23 : smartGridDigraph.Adj 2 3 := by simp
  have h32 : smartGridDigraph.Adj 3 2 := by simp
  have h36 : smartGridDigraph.Adj 3 6 := by simp
  have h63 : smartGridDigraph.Adj 6 3 := by simp
  have h45 : smartGridDigraph.Adj 4 5 := by simp
  have h54 : smartGridDigraph.Adj 5 4 := by simp
  have h47 : smartGridDigraph.Adj 4 7 := by simp
  have h74 : smartGridDigraph.Adj 7 4 := by simp
  have toZero : ∀ u : Fin 8, Relation.ReflTransGen smartGridDigraph.Adj u 0 := by
    intro u
    fin_cases u
    · exact .refl
    · exact .single h10
    · exact (Relation.ReflTransGen.single h23).trans (.single h30)
    · exact .single h30
    · exact (Relation.ReflTransGen.single h41).trans (.single h10)
    · exact (Relation.ReflTransGen.single h54).trans
        ((Relation.ReflTransGen.single h41).trans (.single h10))
    · exact (Relation.ReflTransGen.single h63).trans (.single h30)
    · exact (Relation.ReflTransGen.single h74).trans
        ((Relation.ReflTransGen.single h41).trans (.single h10))
  have fromZero : ∀ v : Fin 8, Relation.ReflTransGen smartGridDigraph.Adj 0 v := by
    intro v
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact (Relation.ReflTransGen.single h03).trans (.single h32)
    · exact .single h03
    · exact (Relation.ReflTransGen.single h01).trans (.single h14)
    · exact ((Relation.ReflTransGen.single h01).trans (.single h14)).trans (.single h45)
    · exact (Relation.ReflTransGen.single h03).trans (.single h36)
    · exact ((Relation.ReflTransGen.single h01).trans (.single h14)).trans (.single h47)
  intro u v
  exact (toZero u).trans (fromZero v)

/-- Every household vertex in `smartGridDigraph` has positive out-degree. -/
theorem smartGrid_outDegree_pos (v : Fin 8) : 0 < smartGridDigraph.outDegree v := by
  rw [Digraph.outDegree_pos_iff]
  fin_cases v
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨4, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨4, by simp⟩

/-- There exists a valid round-robin port ordering on `smartGridDigraph`. -/
theorem smartGrid_portOrder_nonempty : Nonempty smartGridDigraph.OutNeighborOrdering := by
  classical
  refine ⟨fun v ↦ ?_⟩
  have hcard :
      Fintype.card (smartGridDigraph.outNeighborSet v) = smartGridDigraph.outDegree v := by
    rw [Digraph.outDegree_eq_card_filter, Fintype.card_ofFinset]
    simp [Digraph.mem_outNeighborSet_iff]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Daily household power demands `C = {30, 35, 28, 34, 27, 37, 29, 32}` in Appendix A. -/
def smartGridDemand : Fin 8 → ℤ :=
  ![30, 35, 28, 34, 27, 37, 29, 32]

/-- Definitional expansion of `smartGridDemand`. -/
theorem smartGridDemand_def :
    smartGridDemand = ![30, 35, 28, 34, 27, 37, 29, 32] := by
  rfl

/-- Pointwise evaluation of `smartGridDemand`. -/
@[simp] theorem smartGridDemand_apply (j : Fin 8) :
    smartGridDemand j = ![30, 35, 28, 34, 27, 37, 29, 32] j := by
  rfl

/-- Total daily power demand across the eight Appendix A households is `252`. -/
theorem smartGridDemand_sum : ∑ j : Fin 8, smartGridDemand j = 252 := by
  rw [Fin.sum_univ_eight]
  simp only [smartGridDemand_apply]
  norm_num

/-- Distorted initial demands `\widetilde{C} = {15, 16, 15, 17, 15, 17, 15, 16}` for
Algorithm 1 in Appendix A. -/
def smartGridAlg1Distorted : Fin 8 → ℤ :=
  ![15, 16, 15, 17, 15, 17, 15, 16]

/-- Definitional expansion of `smartGridAlg1Distorted`. -/
theorem smartGridAlg1Distorted_def :
    smartGridAlg1Distorted = ![15, 16, 15, 17, 15, 17, 15, 16] := by
  rfl

/-- Pointwise evaluation of `smartGridAlg1Distorted`. -/
@[simp] theorem smartGridAlg1Distorted_apply (j : Fin 8) :
    smartGridAlg1Distorted j = ![15, 16, 15, 17, 15, 17, 15, 16] j := by
  rfl

/-- Distorted initial demands `\widetilde{C} = {28, 30, 25, 32, 36, 34, 33, 34}` for
Algorithm 2 in Appendix A. -/
def smartGridAlg2Distorted : Fin 8 → ℤ :=
  ![28, 30, 25, 32, 36, 34, 33, 34]

/-- Definitional expansion of `smartGridAlg2Distorted`. -/
theorem smartGridAlg2Distorted_def :
    smartGridAlg2Distorted = ![28, 30, 25, 32, 36, 34, 33, 34] := by
  rfl

/-- Pointwise evaluation of `smartGridAlg2Distorted`. -/
@[simp] theorem smartGridAlg2Distorted_apply (j : Fin 8) :
    smartGridAlg2Distorted j = ![28, 30, 25, 32, 36, 34, 33, 34] j := by
  rfl

/-- Realizability witness showing that the Appendix A Algorithm 2 distorted demand vector
`smartGridAlg2Distorted` arises from an edge-offset assignment supported on `smartGridDigraph`. -/
theorem smartGridAlg2_realizable :
    ∃ uEdge : Fin 8 → Fin 8 → ℤ,
      alg2YInit smartGridDigraph uEdge smartGridDemand = smartGridAlg2Distorted := by
  classical
  let uEdge : Fin 8 → Fin 8 → ℤ
    | 0, 1 => 2 | 1, 4 => 7 | 2, 6 => 4 | 3, 2 => 1 | 3, 4 => 1 | 5, 4 => 3 | 4, 7 => 2
    | _, _ => 0
  refine ⟨uEdge, funext fun j ↦ ?_⟩
  rw [alg2YInit_def, alg2UInit_def]
  simp only [Fin.sum_univ_eight, smartGridDigraph_adj]
  fin_cases j <;> simp [uEdge, smartGridDemand_apply, smartGridAlg2Distorted_apply]

private theorem smartGrid_outDegree_le_four (j : Fin 8) :
    smartGridDigraph.outDegree j ≤ 4 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hle : ∀ S : Finset (Fin 8), S.card ≤ 4 →
      Finset.filter (fun w : Fin 8 ↦ smartGridDigraph.Adj j w) Finset.univ ⊆ S →
      (Finset.filter (fun w : Fin 8 ↦ smartGridDigraph.Adj j w) Finset.univ).card ≤ 4 :=
    fun S hSc hsub ↦ (Finset.card_le_card hsub).trans hSc
  fin_cases j
  · refine hle {1, 3} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {0, 4} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {3, 6} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {0, 2, 4, 6} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {1, 3, 5, 7} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {4, 7} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {2, 3} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢
  · refine hle {4, 5} (by decide) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smartGridDigraph_adj] at hw
    fin_cases w <;> simp at hw ⊢

/-- Realizability witness showing that the Appendix A Algorithm 1 distorted demand vector
`smartGridAlg1Distorted` arises from a strict (hence valid) Algorithm 1 offset schedule on
`smartGridDigraph`. -/
theorem smartGridAlg1_realizable :
    ∃ (L : Fin 8 → ℕ) (uSeq : Fin 8 → ℕ → ℤ),
      IsStrictAlg1Offsets smartGridDigraph Set.univ L uSeq ∧
        alg1YInit Set.univ L uSeq smartGridDemand = smartGridAlg1Distorted := by
  let L : Fin 8 → ℕ := fun _ ↦ 4
  let uSeq : Fin 8 → ℕ → ℤ := fun j l ↦
    if l < 4 then 1 else if l = 4 then smartGridDemand j - smartGridAlg1Distorted j - 4 else 0
  have hsum_j : ∀ j : Fin 8, ∑ l ∈ Finset.range (L j + 1), uSeq j l =
      smartGridDemand j - smartGridAlg1Distorted j := by
    intro j
    dsimp only [L]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [uSeq]
    norm_num
  refine ⟨L, uSeq, ?_, ?_⟩
  · rw [isStrictAlg1Offsets_iff]
    intro j _
    refine ⟨smartGrid_outDegree_le_four j, ?_, ?_⟩
    · intro l hl
      dsimp only [L] at hl
      by_cases hlt : l < 4
      · simp [uSeq, hlt]
      · have heq : l = 4 := by omega
        subst heq
        simp only [uSeq, lt_self_iff_false, ↓reduceIte]
        fin_cases j <;> simp [smartGridDemand_apply, smartGridAlg1Distorted_apply]
    · intro l hl
      dsimp only [L] at hl
      have h1 : ¬ l < 4 := by omega
      have h2 : l ≠ 4 := by omega
      simp [uSeq, h1, h2]
  · funext j
    rw [alg1YInit_mem _ _ _ _ (Set.mem_univ j), alg1UInit_def, hsum_j j]
    ring

/-- Under Algorithm 1 on `smartGridDigraph` with any valid offset schedule and any port ordering,
every household recovers the exact average demand `63 / 2` (`31.5`) and total neighborhood demand
`252` within `coverStepBound smartGridDigraph L` steps. -/
theorem smartGrid_alg1_total_demand (P : smartGridDigraph.OutNeighborOrdering)
    {Vp : Set (Fin 8)} {L : Fin 8 → ℕ} {uSeq : Fin 8 → ℕ → ℤ}
    (hvalid : IsValidAlg1Offsets smartGridDigraph Vp L uSeq) :
    ∃ k₀ ≤ coverStepBound smartGridDigraph L,
      ∀ k ≥ k₀,
        ConsensusAtStep smartGridDemand
          (alg1Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
            Vp L uSeq smartGridDemand k) ∧
          ∀ j : Fin 8,
            ((alg1Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                Vp L uSeq smartGridDemand k).stateY j : ℚ) /
              ((alg1Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                  Vp L uSeq smartGridDemand k).stateZ j : ℚ) = 63 / 2 ∧
            (Fintype.card (Fin 8) : ℚ) *
              (((alg1Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                  Vp L uSeq smartGridDemand k).stateY j : ℚ) /
                ((alg1Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                    Vp L uSeq smartGridDemand k).stateZ j : ℚ)) = 252 := by
  obtain ⟨k₀, hk₀, hcons⟩ := (achievesQuantizedConsensusWithin_iff _ _ _).mp
    (privacy_conver_quant_av_repaired smartGridDigraph_isStronglyConnected P
      hvalid smartGridDemand)
  refine ⟨k₀, hk₀, fun k hk ↦ ⟨hcons k hk, fun j ↦ ?_⟩⟩
  have hrat := (hcons k hk).rat_eq j
  rw [smartGridDemand_sum] at hrat
  simp only [Fintype.card_fin] at hrat
  norm_num at hrat
  refine ⟨hrat, ?_⟩
  rw [hrat]
  simp only [Fintype.card_fin]
  norm_num

/-- Under Algorithm 2 on `smartGridDigraph` with any edge-offset assignment `uEdge` and any port
ordering, every household recovers the exact average demand `63 / 2` (`31.5`) and total
neighborhood demand `252` within `coverStepBound smartGridDigraph (fun _ ↦ 0)` steps. -/
theorem smartGrid_alg2_total_demand (P : smartGridDigraph.OutNeighborOrdering)
    (uEdge : Fin 8 → Fin 8 → ℤ) :
    ∃ k₀ ≤ coverStepBound smartGridDigraph (fun _ ↦ 0),
      ∀ k ≥ k₀,
        ConsensusAtStep smartGridDemand
          (alg2Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
            uEdge smartGridDemand k) ∧
          ∀ j : Fin 8,
            ((alg2Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                uEdge smartGridDemand k).stateY j : ℚ) /
              ((alg2Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                  uEdge smartGridDemand k).stateZ j : ℚ) = 63 / 2 ∧
            (Fintype.card (Fin 8) : ℚ) *
              (((alg2Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                  uEdge smartGridDemand k).stateY j : ℚ) /
                ((alg2Run smartGridDigraph P smartGridDigraph_isStronglyConnected.outDegree_pos
                    uEdge smartGridDemand k).stateZ j : ℚ)) = 252 := by
  obtain ⟨k₀, hk₀, hcons⟩ := (achievesQuantizedConsensusWithin_iff _ _ _).mp
    (privacy_conver_quant_av_alg2_repaired smartGridDigraph_isStronglyConnected P
      uEdge smartGridDemand)
  refine ⟨k₀, hk₀, fun k hk ↦ ⟨hcons k hk, fun j ↦ ?_⟩⟩
  have hrat := (hcons k hk).rat_eq j
  rw [smartGridDemand_sum] at hrat
  simp only [Fintype.card_fin] at hrat
  norm_num at hrat
  refine ⟨hrat, ?_⟩
  rw [hrat]
  simp only [Fintype.card_fin]
  norm_num

end SmartGridApplication

end Papers.arxiv_2102_06778
