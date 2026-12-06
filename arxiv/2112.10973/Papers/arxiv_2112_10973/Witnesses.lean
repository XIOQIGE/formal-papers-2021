module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.BNPFPT
public import Papers.arxiv_2112_10973.BNPHardnessSAT
public import Papers.arxiv_2112_10973.GreedyDomSet
public import Papers.arxiv_2112_10973.MCDSHardness
public import Papers.arxiv_2112_10973.PrtLayer
public import Papers.arxiv_2112_10973.PrtWeightAndQP
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses on Non-Degenerate Graphs

Exhibits concrete, non-degenerate (`|V| ≥ 4`, `|L| = 2`, positive degrees, nonempty equidistant
sets) instances simultaneously satisfying the joint hypotheses of the paper's definitions,
structures, algorithms, ILP/QP formulations, and decision problems:

* `cycle4_joint_nonvacuous`: 4-cycle `C₄` on `Fin 4` with `L = {0, 2}` witnessing
  `IsRDominatingSet`, `IsDomILPFeasible`, `IsAlgDegreeTrace`, `IsAlgRatioTrace`,
  `IsLandmarkSet`, `IsNeighborhoodPartition`, `IsOptimalBNP`, `CompactNeighborhoodKernel`,
  `equidistantVerts` (`card = 2`), `IsPrtQPFeasible`, `prtWeight`, and `prtLayer`.
* `path4_perfectCode_nonvacuous`: 4-path `P₄` on `Fin 4` with `D = {0, 3}` witnessing
  `IsRPerfectCode` (`mac = 1`, `pce = 0`).
* `sba_joint_nonvacuous`: non-degenerate 2-item, 2-bin `SBAInstance` witnessing
  `IsValidSBAAssign` and `IsOptimalSBA` (matching `solveSBA`).
* `decisionProblems_nonvacuous`: concrete 4- and 5-vertex YES instances of `RegularDominatingSet`,
  `MCDSRadiusOne`, `MCDS`, `BNP`, `BNPTwoLandmarks`, `BNPBoundedDeg 2` (with
  `bnpEquidistantCount = 2`), `BNPMaxDistEqTwo`, and `BNPMaxDistLeTwo`.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph Cslib.Complexity

/-! ### Non-Degenerate Concrete Graphs `C₄` and `P₄` -/

/-- The 4-cycle `C₄` on `Fin 4` with edges `{0, 1}, {1, 2}, {2, 3}, {3, 0}`. -/
private def cycle4 : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩

private instance instDecidableRelCycle4 : DecidableRel cycle4.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1))

/-- The 4-path `P₄` on `Fin 4` with edges `{0, 1}, {1, 2}, {2, 3}`. -/
private def path4 : SimpleGraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩

private instance instDecidableRelPath4 : DecidableRel path4.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

private theorem cycle4_edist_le_one {u v : Fin 4} (h : u = v ∨ cycle4.Adj u v) :
    cycle4.edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

private theorem cycle4_closedBall_one (v : Fin 4) :
    closedBall cycle4 1 v = Finset.univ.filter fun u ↦ u = v ∨ cycle4.Adj v u := by
  ext u
  rw [mem_closedBall_one_iff, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩

/-- Joint non-vacuity on the 4-cycle `C₄` (`Fin 4`) with landmark/dominating set `L = {0, 2}`:
every vertex has degree `2 > 0`, `L` is a `1`-dominating set, `IsDomILPFeasible`, `IsLandmarkSet`,
`IsAlgDegreeTrace` & `IsAlgRatioTrace` witness `[0, 2]`, `equidistantVerts` has cardinality `2`,
`assign = (0 ↦ 0, 1 ↦ 0, 2 ↦ 2, 3 ↦ 2)` is an optimal balanced neighborhood partitioning
(`pieceSquareSum = 8`), `IsPrtQPFeasible` holds on the canonical compact kernel, and `prtLayer`
computes an optimal partitioning. -/
theorem cycle4_joint_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (L : Finset (Fin 4)) (assign : Fin 4 → Fin 4),
      L.card = 2 ∧
      (∀ v : Fin 4, 0 < G.degree v) ∧
      G.IsRegularOfDegree 2 ∧
      IsRDominatingSet G 1 L ∧
      IsDomILPFeasible G 1 (indicatorVec L) ∧
      IsAlgDegreeTrace G 1 [0, 2] ∧
      IsAlgRatioTrace G 1 [0, 2] ∧
      IsLandmarkSet G L ∧
      (equidistantVerts G L).card = 2 ∧
      IsOptimalBNP G L assign ∧
      ∃ K : CompactNeighborhoodKernel G L,
        IsPrtQPFeasible K (qpIndicatorOfAssign assign) ∧
        prtQPObjective K (qpIndicatorOfAssign assign) = 8 := by
  classical
  let L : Finset (Fin 4) := {0, 2}
  let assign : Fin 4 → Fin 4 := fun v ↦ if v = 0 ∨ v = 1 then 0 else 2
  refine ⟨cycle4, instDecidableRelCycle4, L, assign, by decide, ?_⟩
  have hdeg : ∀ v : Fin 4, cycle4.degree v = 2 := by
    intro v; fin_cases v <;> decide
  have hdom : IsRDominatingSet cycle4 1 L := by
    rw [isRDominatingSet_iff]
    intro v
    fin_cases v
    · exact ⟨0, by simp [L], mem_closedBall.mpr (by simp)⟩
    · exact ⟨0, by simp [L], mem_closedBall.mpr (cycle4_edist_le_one (Or.inr (by decide)))⟩
    · exact ⟨2, by simp [L], mem_closedBall.mpr (by simp)⟩
    · exact ⟨2, by simp [L], mem_closedBall.mpr (cycle4_edist_le_one (Or.inr (by decide)))⟩
  have hILP : IsDomILPFeasible cycle4 1 (indicatorVec L) := by
    rw [isDomILPFeasible_iff cycle4 1 (indicatorVec_zero_or_one L), ilpSupport_indicatorVec]
    exact hdom
  have hball_card : ∀ v : Fin 4, (closedBall cycle4 1 v).card = 3 := by
    intro v; rw [cycle4_closedBall_one]; fin_cases v <;> decide
  have huncov_empty : uncoveredVerts cycle4 1 ∅ = Finset.univ := by
    ext v; rw [mem_uncoveredVerts]; simp
  have huncov_zero : uncoveredVerts cycle4 1 {0} = {2} := by
    ext v
    rw [mem_uncoveredVerts]
    simp only [Finset.mem_singleton, forall_eq, cycle4_closedBall_one,
      Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases v <;> decide
  have htrace_deg : IsAlgDegreeTrace cycle4 1 [0, 2] := by
    rw [isAlgDegreeTrace_iff]
    refine IsAlgDegreeTraceFrom.step ⟨(0 : Fin 4), by rw [huncov_empty]; exact Finset.mem_univ 0⟩
      (fun w ↦ ?_) ?_
    · rw [huncov_empty, Finset.inter_univ, Finset.inter_univ, hball_card w, hball_card 0]
    · have h0 : insert (0 : Fin 4) (∅ : Finset (Fin 4)) = {0} := by ext x; simp
      rw [h0]
      refine IsAlgDegreeTraceFrom.step
        ⟨(2 : Fin 4), by rw [huncov_zero]; exact Finset.mem_singleton_self 2⟩ (fun w ↦ ?_) ?_
      · rw [huncov_zero]
        have hle1 : (closedBall cycle4 1 w ∩ {2}).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        have h2in : (2 : Fin 4) ∈ closedBall cycle4 1 2 ∩ {2} :=
          Finset.mem_inter.mpr ⟨self_mem_closedBall cycle4 1 2, Finset.mem_singleton_self 2⟩
        exact hle1.trans (Finset.card_pos.mpr ⟨2, h2in⟩)
      · have hEq : insert (2 : Fin 4) {0} = L := by ext v; fin_cases v <;> simp [L]
        rw [hEq]
        exact IsAlgDegreeTraceFrom.done hdom
  have htrace_ratio : IsAlgRatioTrace cycle4 1 [0, 2] := by
    rw [isAlgRatioTrace_iff]
    refine IsAlgRatioTraceFrom.step ⟨(0 : Fin 4), by rw [huncov_empty]; exact Finset.mem_univ 0⟩
      (fun w ↦ ?_) ?_
    · rw [huncov_empty, Finset.inter_univ, Finset.inter_univ, hball_card w, hball_card 0]
    · have h0 : insert (0 : Fin 4) (∅ : Finset (Fin 4)) = {0} := by ext x; simp
      rw [h0]
      refine IsAlgRatioTraceFrom.step
        ⟨(2 : Fin 4), by rw [huncov_zero]; exact Finset.mem_singleton_self 2⟩ (fun w ↦ ?_) ?_
      · rw [huncov_zero, hball_card w, hball_card 2]
        have hle1 : (closedBall cycle4 1 w ∩ {2}).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        have h2in : (2 : Fin 4) ∈ closedBall cycle4 1 2 ∩ {2} :=
          Finset.mem_inter.mpr ⟨self_mem_closedBall cycle4 1 2, Finset.mem_singleton_self 2⟩
        have hge1 : 1 ≤ (closedBall cycle4 1 2 ∩ {2}).card := Finset.card_pos.mpr ⟨2, h2in⟩
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle1.trans hge1) (by positivity)
      · have hEq : insert (2 : Fin 4) {0} = L := by ext v; fin_cases v <;> simp [L]
        rw [hEq]
        exact IsAlgRatioTraceFrom.done hdom
  have hL : IsLandmarkSet cycle4 L := by
    rw [isLandmarkSet_iff]
    intro v
    obtain ⟨u, huL, hle⟩ := (isRDominatingSet_iff.mp hdom) v
    refine ⟨u, huL, SimpleGraph.edist_ne_top_iff_reachable.mp ?_⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top 1) (mem_closedBall.mp hle)
  have hdist : ∀ v : Fin 4,
      distToLandmarks cycle4 L v = if v = 0 ∨ v = 2 then 0 else 1 := by
    intro v
    fin_cases v
    · simp [L, distToLandmarks_eq_zero_iff]
    · have hne0 : distToLandmarks cycle4 L 1 ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff]; simp [L]
      have hle1 : distToLandmarks cycle4 L 1 ≤ 1 :=
        (distToLandmarks_le_edist (u := 0) (by simp [L])).trans
          (cycle4_edist_le_one (Or.inr (by decide)))
      cases hd : distToLandmarks cycle4 L 1 with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        change distToLandmarks cycle4 L 1 = 1
        rw [hd, hk]; rfl
    · simp [L, distToLandmarks_eq_zero_iff]
    · have hne0 : distToLandmarks cycle4 L 3 ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff]; simp [L]
      have hle1 : distToLandmarks cycle4 L 3 ≤ 1 :=
        (distToLandmarks_le_edist (u := 2) (by simp [L])).trans
          (cycle4_edist_le_one (Or.inr (by decide)))
      cases hd : distToLandmarks cycle4 L 3 with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        change distToLandmarks cycle4 L 3 = 1
        rw [hd, hk]; rfl
  have heqVerts : equidistantVerts cycle4 L = {1, 3} := by
    ext v
    rw [mem_equidistantVerts]
    fin_cases v
    · change 2 ≤ (L.filter fun l ↦ cycle4.edist 0 l = distToLandmarks cycle4 L 0).card ↔
        (0 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))
      have hsub : (L.filter fun l ↦ cycle4.edist 0 l = distToLandmarks cycle4 L 0) ⊆ {0} := by
        intro l hl
        rw [Finset.mem_filter, hdist 0] at hl
        simp only [true_or, ↓reduceIte, SimpleGraph.edist_eq_zero_iff] at hl
        exact Finset.mem_singleton.mpr hl.2.symm
      have hle : (L.filter fun l ↦ cycle4.edist 0 l = distToLandmarks cycle4 L 0).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩
    · have h0 : cycle4.edist 1 0 = distToLandmarks cycle4 L 1 := by
        rw [hdist 1]; simp only [Fin.reduceEq, or_self, ↓reduceIte]
        exact SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
      have h2 : cycle4.edist 1 2 = distToLandmarks cycle4 L 1 := by
        rw [hdist 1]; simp only [Fin.reduceEq, or_self, ↓reduceIte]
        exact SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
      have hge2 : 2 ≤ (L.filter fun l ↦ cycle4.edist 1 l = distToLandmarks cycle4 L 1).card := by
        calc 2 = ({0, 2} : Finset (Fin 4)).card := by decide
          _ ≤ _ := Finset.card_le_card (Finset.insert_subset
              (Finset.mem_filter.mpr ⟨by simp [L], h0⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨by simp [L], h2⟩)))
      simp [hge2]
    · change 2 ≤ (L.filter fun l ↦ cycle4.edist 2 l = distToLandmarks cycle4 L 2).card ↔
        (2 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))
      have hsub : (L.filter fun l ↦ cycle4.edist 2 l = distToLandmarks cycle4 L 2) ⊆ {2} := by
        intro l hl
        rw [Finset.mem_filter, hdist 2] at hl
        simp only [or_true, ↓reduceIte, SimpleGraph.edist_eq_zero_iff] at hl
        exact Finset.mem_singleton.mpr hl.2.symm
      have hle : (L.filter fun l ↦ cycle4.edist 2 l = distToLandmarks cycle4 L 2).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩
    · have h0 : cycle4.edist 3 0 = distToLandmarks cycle4 L 3 := by
        rw [hdist 3]; simp only [Fin.reduceEq, or_self, ↓reduceIte]
        exact SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
      have h2 : cycle4.edist 3 2 = distToLandmarks cycle4 L 3 := by
        rw [hdist 3]; simp only [Fin.reduceEq, or_self, ↓reduceIte]
        exact SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
      have hge2 : 2 ≤ (L.filter fun l ↦ cycle4.edist 3 l = distToLandmarks cycle4 L 3).card := by
        calc 2 = ({0, 2} : Finset (Fin 4)).card := by decide
          _ ≤ _ := Finset.card_le_card (Finset.insert_subset
              (Finset.mem_filter.mpr ⟨by simp [L], h0⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨by simp [L], h2⟩)))
      simp [hge2]
  have hpart : IsNeighborhoodPartition cycle4 L assign := by
    rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
    refine ⟨fun v ↦ by fin_cases v <;> simp [assign, L],
      fun u hu ↦ by fin_cases u <;> simp [assign, L] at hu ⊢, fun v hv ↦ ?_⟩
    fin_cases v
    · exact absurd (by simp [L]) hv
    · refine ⟨0, neighborhoodKernelAdj_iff.mpr ⟨by decide, ?_⟩, by simp [assign]⟩
      change distToLandmarks cycle4 L 0 + 1 = distToLandmarks cycle4 L 1
      rw [hdist 0, hdist 1]; simp
    · exact absurd (by simp [L]) hv
    · refine ⟨2, neighborhoodKernelAdj_iff.mpr ⟨by decide, ?_⟩, by simp [assign]⟩
      change distToLandmarks cycle4 L 2 + 1 = distToLandmarks cycle4 L 3
      rw [hdist 2, hdist 3]; simp
  have hsq : pieceSquareSum L assign = 8 := by
    rw [pieceSquareSum_eq_sum]
    have h0 : (piece assign 0).card = 2 := by
      have : piece assign 0 = {0, 1} := by ext v; fin_cases v <;> simp [mem_piece, assign]
      rw [this]; decide
    have h2 : (piece assign 2).card = 2 := by
      have : piece assign 2 = {2, 3} := by ext v; fin_cases v <;> simp [mem_piece, assign]
      rw [this]; decide
    rw [show L = {0, 2} from rfl, Finset.sum_pair (by decide), h0, h2]
    norm_num
  have hopt : IsOptimalBNP cycle4 L assign := by
    rw [isOptimalBNP_iff_min_pieceSquareSum ⟨0, by simp [L]⟩]
    refine ⟨hpart, fun assign' hpart' ↦ ?_⟩
    have hsum' : (piece assign' 0).card + (piece assign' 2).card = 4 := by
      have hs := sum_card_piece hpart'.assign_mem
      rw [show L = {0, 2} from rfl, Finset.sum_pair (by decide), Fintype.card_fin] at hs
      exact hs
    rw [hsq, pieceSquareSum_eq_sum, show L = {0, 2} from rfl, Finset.sum_pair (by decide)]
    have hsq_ge : 8 ≤ (piece assign' 0).card ^ 2 + (piece assign' 2).card ^ 2 := by
      have : ((piece assign' 0).card : ℤ) + ((piece assign' 2).card : ℤ) = 4 := by
        exact_mod_cast hsum'
      have hZ : (8 : ℤ) ≤ ((piece assign' 0).card : ℤ) ^ 2 + ((piece assign' 2).card : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (((piece assign' 0).card : ℤ) - ((piece assign' 2).card : ℤ))]
      exact_mod_cast hZ
    exact hsq_ge
  have hK :=
    isPrtQPFeasible_of_isNeighborhoodPartition hL (canonicalCompactKernel cycle4 L hL) hpart
  refine ⟨fun v ↦ by rw [hdeg v]; omega, hdeg, hdom, hILP, htrace_deg, htrace_ratio, hL,
    by rw [heqVerts]; decide, hopt, canonicalCompactKernel cycle4 L hL, hK.1, hK.2.trans hsq⟩

/-- Concrete non-degenerate `1`-perfect code on the 4-path `P₄` (`Fin 4`, `D = {0, 3}`):
`IsRPerfectCode path4 1 {0, 3}`, `mac path4 1 = 1`, and `pce path4 = 0`. -/
theorem path4_perfectCode_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (D : Finset (Fin 4)),
      D.card = 2 ∧ IsRPerfectCode G 1 D ∧ mac G 1 = 1 ∧ pce G = 0 := by
  classical
  let D : Finset (Fin 4) := {0, 3}
  have hball : ∀ v : Fin 4,
      closedBall path4 1 v = Finset.univ.filter fun u ↦ u = v ∨ path4.Adj v u := fun v ↦ by
    ext u; rw [mem_closedBall_one_iff, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩
  have hpc : IsRPerfectCode path4 1 D := by
    rw [isRPerfectCode_iff]
    intro v
    rw [rCongestion_eq_card_inter, hball v]
    fin_cases v <;> decide
  have hmac : mac path4 1 = 1 := (exists_isRPerfectCode_iff_mac_eq_one path4 1).mp ⟨D, hpc⟩
  have hpce : pce path4 = 0 := by
    have hbd := (pce_nat_bounds path4).1
    have hmin : minTotalRCongestion path4 1 = 4 := by
      have h1 : (minTotalRCongestion path4 1 : ℝ) / (4 : ℝ) = 1 := by
        simpa [mac_eq_div, Fintype.card_fin] using hmac
      have h2 : (minTotalRCongestion path4 1 : ℝ) = 4 := by linarith
      exact_mod_cast h2
    rw [Fintype.card_fin, hmin] at hbd
    omega
  exact ⟨path4, D, by decide, hpc, hmac, hpce⟩

/-- Concrete non-degenerate 2-item, 2-bin `SBAInstance` witnessing `IsValidSBAAssign`,
`IsOptimalSBA`, and optimality of `solveSBA`. -/
theorem sba_joint_nonvacuous :
    let inst : SBAInstance (Fin 2) (Fin 2) :=
      ⟨fun _ ↦ 1, fun _ ↦ Finset.univ, fun _ ↦ ⟨0, Finset.mem_univ _⟩⟩
    IsValidSBAAssign inst id ∧
    IsOptimalSBA inst id ∧
    IsOptimalSBA inst (solveSBA inst).val ∧
    sbaSquareSum inst (solveSBA inst).val = 8 := by
  intro inst
  have hval : IsValidSBAAssign inst id := isValidSBAAssign_iff.mpr fun _ ↦ Finset.mem_univ _
  have hsq : sbaSquareSum inst id = 8 := by
    rw [sbaSquareSum_eq_sum, Fin.sum_univ_two]
    simp only [sbaBinLoad_eq_add, sbaBinCount_eq_card, inst, id_eq]
    have hc0 : (Finset.univ.filter fun v : Fin 2 ↦ v = 0).card = 1 := by decide
    have hc1 : (Finset.univ.filter fun v : Fin 2 ↦ v = 1).card = 1 := by decide
    rw [hc0, hc1]; norm_num
  have hopt : IsOptimalSBA inst id := by
    rw [isOptimalSBA_iff]
    refine ⟨hval, fun g _ ↦ ?_⟩
    have hsum : sbaBinCount g 0 + sbaBinCount g 1 = 2 := by
      have h01 : (Finset.univ.filter fun v : Fin 2 ↦ g v = 0).card +
          (Finset.univ.filter fun v : Fin 2 ↦ g v = 1).card = 2 := by
        have hdisj : Disjoint (Finset.univ.filter fun v : Fin 2 ↦ g v = 0)
            (Finset.univ.filter fun v : Fin 2 ↦ g v = 1) := by
          rw [Finset.disjoint_left]; intro v h0 h1
          simp only [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact Fin.zero_ne_one h1.2
        have hunion : (Finset.univ.filter fun v : Fin 2 ↦ g v = 0) ∪
            (Finset.univ.filter fun v : Fin 2 ↦ g v = 1) = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize hg : g v = y
          fin_cases y <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      simpa [sbaBinCount_eq_card] using h01
    rw [hsq, sbaSquareSum_eq_sum, Fin.sum_univ_two]
    simp only [sbaBinLoad_eq_add, inst]
    have hsumZ : (sbaBinCount g 0 : ℤ) + (sbaBinCount g 1 : ℤ) = 2 := by exact_mod_cast hsum
    have hZ : (8 : ℤ) ≤ (1 + (sbaBinCount g 0 : ℤ)) ^ 2 + (1 + (sbaBinCount g 1 : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((sbaBinCount g 0 : ℤ) - (sbaBinCount g 1 : ℤ))]
    exact_mod_cast hZ
  have hsolve : IsOptimalSBA inst (solveSBA inst).val := solveSBA_optimal inst
  have hsq_solve : sbaSquareSum inst (solveSBA inst).val = 8 :=
    le_antisymm (((isOptimalSBA_iff.mp hsolve).2 id hval).trans hsq.le)
      (hsq ▸ (isOptimalSBA_iff.mp hopt).2 _ (solveSBA_valid inst))
  exact ⟨hval, hopt, hsolve, hsq_solve⟩

/-- Concrete 4- and 5-vertex YES instances witnessing non-vacuity of all decision problems in the
paper: `RegularDominatingSet`, `MCDSRadiusOne`, `MCDS`, `BNP`, `BNPTwoLandmarks`, `BNPBoundedDeg 2`
(with `bnpEquidistantCount = 2`), `BNPMaxDistEqTwo`, and `BNPMaxDistLeTwo`. -/
theorem decisionProblems_nonvacuous :
    let gC4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩
    let gP5 : Graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4)]⟩
    let xC4 : BNPInstance := ⟨gC4, [0, 2], 8⟩
    let xP5 : BNPInstance := ⟨gP5, [0, 4], 13⟩
    (⟨gC4, 2⟩ : DominatingSetInstance) ∈ RegularDominatingSet ∧
    (⟨gC4, 1, 3, 2⟩ : MCDSInstance) ∈ MCDSRadiusOne ∧
    (⟨gC4, 1, 3, 2⟩ : MCDSInstance) ∈ MCDS ∧
    xC4 ∈ BNPTwoLandmarks ∧
    xC4 ∈ BNPBoundedDeg 2 ∧
    bnpEquidistantCount xC4 = 2 ∧
    xP5 ∈ BNPMaxDistEqTwo ∧
    xP5 ∈ BNPMaxDistLeTwo := by
  classical
  intro gC4 gP5 xC4 xP5
  have hC4_memV : ∀ u, u ∈ gC4.vertices ↔ u < 4 := fun u ↦ by
    simp only [gC4, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hC4_adj : ∀ a b : {v // v ∈ gC4.vertices},
      gC4.induced.Adj a b ↔ (a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    simp only [gC4, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  let eC4 : gC4.induced ≃g cycle4 :=
    { toFun := fun v ↦ ⟨v.1, (hC4_memV v.1).mp v.2⟩
      invFun := fun v ↦ ⟨v.1, (hC4_memV v.1).mpr v.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by intro a b; exact (hC4_adj a b).symm }
  have hC4_deg : ∀ v : {u // u ∈ gC4.vertices}, gC4.induced.degree v = 2 := by
    intro v
    have hdeg : cycle4.degree (eC4 v) = gC4.induced.degree v := eC4.degree_eq v
    have hc4 : cycle4.degree (eC4 v) = 2 := by
      generalize eC4 v = w; fin_cases w <;> decide
    omega
  let v0 : {u // u ∈ gC4.vertices} := ⟨0, (hC4_memV 0).mpr (by omega)⟩
  let v1 : {u // u ∈ gC4.vertices} := ⟨1, (hC4_memV 1).mpr (by omega)⟩
  let v2 : {u // u ∈ gC4.vertices} := ⟨2, (hC4_memV 2).mpr (by omega)⟩
  let v3 : {u // u ∈ gC4.vertices} := ⟨3, (hC4_memV 3).mpr (by omega)⟩
  have hv02 : v0 ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; simp [v0, v2] at this
  have hv01 : v0 ≠ v1 := fun h ↦ by have := congrArg Subtype.val h; simp [v0, v1] at this
  have hv23 : v2 ≠ v3 := fun h ↦ by have := congrArg Subtype.val h; simp [v2, v3] at this
  have hv13 : v1 ≠ v3 := fun h ↦ by have := congrArg Subtype.val h; simp [v1, v3] at this
  have hC4_dom : gC4.induced.IsDominatingSet (({v0, v2} : Finset _) : Set _) := by
    rw [SimpleGraph.isDominatingSet_iff]
    intro ⟨u, hu⟩
    have hult := (hC4_memV u).mp hu
    match u, hult with
    | 0, _ => exact Or.inl (by simp [v0])
    | 1, _ => exact Or.inr ⟨v0, by simp, (hC4_adj _ _).mpr (by dsimp [v0]; omega)⟩
    | 2, _ => exact Or.inl (by simp [v2])
    | 3, _ => exact Or.inr ⟨v2, by simp, (hC4_adj _ _).mpr (by dsimp [v2]; omega)⟩
  have hregDom : (⟨gC4, 2⟩ : DominatingSetInstance) ∈ RegularDominatingSet := by
    rw [mem_RegularDominatingSet_iff]
    exact ⟨by simp [gC4], ⟨2, hC4_deg⟩, {v0, v2}, hC4_dom, by rw [Finset.card_pair hv02]⟩
  have hmcds1 : (⟨gC4, 1, 3, 2⟩ : MCDSInstance) ∈ MCDSRadiusOne := by
    rw [mem_MCDSRadiusOne_iff, mem_MCDS_iff]
    refine ⟨rfl, by simp [gC4], by dsimp; omega, {v0, v2},
      isRDominatingSet_one_iff_isDominatingSet.mpr hC4_dom, ?_⟩
    rw [avgRCongestion_one_of_isRegularOfDegree hC4_deg]
    have hcardV : Fintype.card {u // u ∈ gC4.vertices} = 4 := by
      rw [Fintype.card_congr eC4.toEquiv, Fintype.card_fin]
    rw [hcardV, Finset.card_pair hv02]; norm_num
  have hLC4 : bnpLandmarkFinset xC4 = {v0, v2} := by
    ext ⟨u, hu⟩; rw [mem_bnpLandmarkFinset]
    simp only [xC4, v0, v2, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      List.mem_cons, List.not_mem_nil, or_false]
  have hC4_dL : ∀ v : {u // u ∈ gC4.vertices},
      distToLandmarks gC4.induced (bnpLandmarkFinset xC4) v =
        if v.1 = 0 ∨ v.1 = 2 then 0 else 1 := by
    rintro ⟨u, hu⟩
    have hult := (hC4_memV u).mp hu
    match u, hult with
    | 0, _ => simp [hLC4, v0, distToLandmarks_eq_zero_iff]
    | 2, _ => simp [hLC4, v2, distToLandmarks_eq_zero_iff]
    | 1, _ =>
      have hne0 : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨1, hu⟩ ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff, mem_bnpLandmarkFinset]; simp [xC4]
      have hle1 : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨1, hu⟩ ≤ 1 :=
        (distToLandmarks_le_edist (u := v0) (by simp [hLC4])).trans
          (SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v0]; omega))).le
      cases hd : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨1, hu⟩ with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        simp [hk]
    | 3, _ =>
      have hne0 : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨3, hu⟩ ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff, mem_bnpLandmarkFinset]; simp [xC4]
      have hle1 : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨3, hu⟩ ≤ 1 :=
        (distToLandmarks_le_edist (u := v2) (by simp [hLC4])).trans
          (SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v2]; omega))).le
      cases hd : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) ⟨3, hu⟩ with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        simp [hk]
  have hLC4_ne : (bnpLandmarkFinset xC4).Nonempty := ⟨v0, by rw [hLC4]; simp⟩
  have hC4_Lset : IsLandmarkSet gC4.induced (bnpLandmarkFinset xC4) := by
    rw [isLandmarkSet_iff]
    intro v
    have hne : distToLandmarks gC4.induced (bnpLandmarkFinset xC4) v ≠ ⊤ := by
      rw [hC4_dL v]; split_ifs <;> exact ENat.natCast_ne_top _
    obtain ⟨u, hu, hueq⟩ := exists_mem_distToLandmarks_eq hLC4_ne v
    exact ⟨u, hu, SimpleGraph.edist_ne_top_iff_reachable.mp (hueq ▸ hne)⟩
  have hxC4_BNP : xC4 ∈ BNP := by
    rw [mem_BNP_iff]
    let f : {u // u ∈ gC4.vertices} → {u // u ∈ gC4.vertices} :=
      fun v ↦ if v.1 = 0 ∨ v.1 = 1 then v0 else v2
    refine ⟨by simp [xC4, gC4], fun u hu ↦ by simp [xC4, gC4] at hu ⊢; omega,
      ⟨v0, by simp [hLC4]⟩, hC4_Lset, f, ?_, ?_⟩
    · rw [isNeighborhoodPartition_iff_kernelInNeighbor hC4_Lset]
      refine ⟨fun v ↦ by dsimp [f]; split_ifs <;> simp [hLC4],
        fun u hu ↦ by
          rw [hLC4] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp [f, v0, v2],
        fun ⟨u, hu⟩ hv ↦ ?_⟩
      have hult := (hC4_memV u).mp hu
      match u, hult with
      | 0, _ => exact absurd (by simp [hLC4, v0]) hv
      | 2, _ => exact absurd (by simp [hLC4, v2]) hv
      | 1, _ =>
        exact ⟨v0, neighborhoodKernelAdj_iff.mpr
          ⟨(hC4_adj _ _).mpr (by dsimp [v0]; omega), by rw [hC4_dL v0, hC4_dL ⟨1, hu⟩]; simp [v0]⟩,
          by simp [f, v0]⟩
      | 3, _ =>
        exact ⟨v2, neighborhoodKernelAdj_iff.mpr
          ⟨(hC4_adj _ _).mpr (by dsimp [v2]; omega), by rw [hC4_dL v2, hC4_dL ⟨3, hu⟩]; simp [v2]⟩,
          by simp [f, v2]⟩
    · rw [pieceSquareSum_eq_sum, hLC4, Finset.sum_pair hv02]
      have h0 : (piece f v0).card = 2 := by
        have hEq : piece f v0 = {v0, v1} := by
          ext ⟨u, hu⟩; have hult := (hC4_memV u).mp hu
          interval_cases u <;> simp [mem_piece, f, v0, v1, v2]
        rw [hEq, Finset.card_pair hv01]
      have h2 : (piece f v2).card = 2 := by
        have hEq : piece f v2 = {v2, v3} := by
          ext ⟨u, hu⟩; have hult := (hC4_memV u).mp hu
          interval_cases u <;> simp [mem_piece, f, v0, v2, v3]
        rw [hEq, Finset.card_pair hv23]
      rw [h0, h2]; simp [xC4]
  have hxC4_eqCount : bnpEquidistantCount xC4 = 2 := by
    rw [bnpEquidistantCount_of_isLandmarkSet hC4_Lset]
    have hEq : equidistantVerts gC4.induced (bnpLandmarkFinset xC4) = {v1, v3} := by
      ext ⟨u, hu⟩
      rw [mem_equidistantVerts]
      have hult := (hC4_memV u).mp hu
      match u, hult with
      | 0, _ =>
        have hsub : ((bnpLandmarkFinset xC4).filter fun l ↦
            gC4.induced.edist ⟨0, hu⟩ l = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
              ⟨0, hu⟩) ⊆ {v0} := by
          intro l hl; rw [Finset.mem_filter, hC4_dL ⟨0, hu⟩] at hl
          simp only [true_or, ↓reduceIte, SimpleGraph.edist_eq_zero_iff] at hl
          exact Finset.mem_singleton.mpr hl.2.symm
        have hle := (Finset.card_le_card hsub).trans (by simp : ({v0} : Finset _).card ≤ 1)
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, v1, v3]
        exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩
      | 2, _ =>
        have hsub : ((bnpLandmarkFinset xC4).filter fun l ↦
            gC4.induced.edist ⟨2, hu⟩ l = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
              ⟨2, hu⟩) ⊆ {v2} := by
          intro l hl; rw [Finset.mem_filter, hC4_dL ⟨2, hu⟩] at hl
          simp only [or_true, ↓reduceIte, SimpleGraph.edist_eq_zero_iff] at hl
          exact Finset.mem_singleton.mpr hl.2.symm
        have hle := (Finset.card_le_card hsub).trans (by simp : ({v2} : Finset _).card ≤ 1)
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, v1, v3]
        exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩
      | 1, _ =>
        have h0 : gC4.induced.edist ⟨1, hu⟩ v0 = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
            ⟨1, hu⟩ := by
          rw [hC4_dL ⟨1, hu⟩]
          change gC4.induced.edist ⟨1, hu⟩ v0 = (if (1 : ℕ) = 0 ∨ 1 = 2 then 0 else 1)
          simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
          exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v0]; omega))
        have h2 : gC4.induced.edist ⟨1, hu⟩ v2 = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
            ⟨1, hu⟩ := by
          rw [hC4_dL ⟨1, hu⟩]
          change gC4.induced.edist ⟨1, hu⟩ v2 = (if (1 : ℕ) = 0 ∨ 1 = 2 then 0 else 1)
          simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
          exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v2]; omega))
        have hge2 : 2 ≤ ((bnpLandmarkFinset xC4).filter fun l ↦
            gC4.induced.edist ⟨1, hu⟩ l = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
              ⟨1, hu⟩).card := by
          calc 2 = ({v0, v2} : Finset _).card := (Finset.card_pair hv02).symm
            _ ≤ _ := Finset.card_le_card (Finset.insert_subset
                (Finset.mem_filter.mpr ⟨by simp [hLC4], h0⟩)
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨by simp [hLC4], h2⟩)))
        simp [v1, hge2]
      | 3, _ =>
        have h0 : gC4.induced.edist ⟨3, hu⟩ v0 = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
            ⟨3, hu⟩ := by
          rw [hC4_dL ⟨3, hu⟩]
          simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte]
          exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v0]; omega))
        have h2 : gC4.induced.edist ⟨3, hu⟩ v2 = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
            ⟨3, hu⟩ := by
          rw [hC4_dL ⟨3, hu⟩]
          simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte]
          exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hC4_adj _ _).mpr (by dsimp [v2]; omega))
        have hge2 : 2 ≤ ((bnpLandmarkFinset xC4).filter fun l ↦
            gC4.induced.edist ⟨3, hu⟩ l = distToLandmarks gC4.induced (bnpLandmarkFinset xC4)
              ⟨3, hu⟩).card := by
          calc 2 = ({v0, v2} : Finset _).card := (Finset.card_pair hv02).symm
            _ ≤ _ := Finset.card_le_card (Finset.insert_subset
                (Finset.mem_filter.mpr ⟨by simp [hLC4], h0⟩)
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨by simp [hLC4], h2⟩)))
        simp [v3, hge2]
    rw [hEq, Finset.card_pair hv13]
  have hP5_memV : ∀ u, u ∈ gP5.vertices ↔ u < 5 := fun u ↦ by
    simp only [gP5, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hP5_adj : ∀ a b : {v // v ∈ gP5.vertices},
      gP5.induced.Adj a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    simp only [gP5, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  let p0 : {u // u ∈ gP5.vertices} := ⟨0, (hP5_memV 0).mpr (by omega)⟩
  let p1 : {u // u ∈ gP5.vertices} := ⟨1, (hP5_memV 1).mpr (by omega)⟩
  let p2 : {u // u ∈ gP5.vertices} := ⟨2, (hP5_memV 2).mpr (by omega)⟩
  let p3 : {u // u ∈ gP5.vertices} := ⟨3, (hP5_memV 3).mpr (by omega)⟩
  let p4 : {u // u ∈ gP5.vertices} := ⟨4, (hP5_memV 4).mpr (by omega)⟩
  have hp04 : p0 ≠ p4 := fun h ↦ by have := congrArg Subtype.val h; simp [p0, p4] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := congrArg Subtype.val h; simp [p1, p2] at this
  have hp34 : p3 ≠ p4 := fun h ↦ by have := congrArg Subtype.val h; simp [p3, p4] at this
  have hLP5 : bnpLandmarkFinset xP5 = {p0, p4} := by
    ext ⟨u, hu⟩; rw [mem_bnpLandmarkFinset]
    simp only [xP5, p0, p4, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      List.mem_cons, List.not_mem_nil, or_false]
  have hLP5_ne : (bnpLandmarkFinset xP5).Nonempty := ⟨p0, by rw [hLP5]; simp⟩
  have hP5_dL : ∀ v : {u // u ∈ gP5.vertices},
      distToLandmarks gP5.induced (bnpLandmarkFinset xP5) v =
        if v.1 = 0 ∨ v.1 = 4 then 0 else if v.1 = 1 ∨ v.1 = 3 then 1 else 2 := by
    rintro ⟨u, hu⟩
    have hult := (hP5_memV u).mp hu
    match u, hult with
    | 0, _ => simp [hLP5, p0, distToLandmarks_eq_zero_iff]
    | 4, _ => simp [hLP5, p4, distToLandmarks_eq_zero_iff]
    | 1, _ =>
      have hne0 : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨1, hu⟩ ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff, mem_bnpLandmarkFinset]; simp [xP5]
      have hle1 : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨1, hu⟩ ≤ 1 :=
        (distToLandmarks_le_edist (u := p0) (by simp [hLP5])).trans
          (SimpleGraph.edist_eq_one_iff_adj.mpr ((hP5_adj _ _).mpr (by dsimp [p0]; omega))).le
      cases hd : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨1, hu⟩ with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        simp [hk]
    | 3, _ =>
      have hne0 : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨3, hu⟩ ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff, mem_bnpLandmarkFinset]; simp [xP5]
      have hle1 : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨3, hu⟩ ≤ 1 :=
        (distToLandmarks_le_edist (u := p4) (by simp [hLP5])).trans
          (SimpleGraph.edist_eq_one_iff_adj.mpr ((hP5_adj _ _).mpr (by dsimp [p4]; omega))).le
      cases hd : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨3, hu⟩ with
      | top => simp [hd] at hle1
      | coe k =>
        rw [hd] at hle1 hne0
        have hk1 : k ≤ 1 := by exact_mod_cast hle1
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hk : k = 1 := by omega
        simp [hk]
    | 2, _ =>
      have hle2 : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨2, hu⟩ ≤ 2 := by
        let w : gP5.induced.Walk ⟨2, hu⟩ p0 :=
          SimpleGraph.Walk.cons ((hP5_adj _ p1).mpr (by dsimp [p1]; omega))
            (SimpleGraph.Walk.cons ((hP5_adj p1 p0).mpr (by dsimp [p1, p0]; omega))
              SimpleGraph.Walk.nil)
        exact (distToLandmarks_le_edist (u := p0) (by simp [hLP5])).trans
          ((SimpleGraph.edist_le w).trans (by simp [w]))
      have hge2 : 2 ≤ distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨2, hu⟩ := by
        obtain ⟨l, hl, hleq⟩ := exists_mem_distToLandmarks_eq hLP5_ne ⟨2, hu⟩
        rw [← hleq]
        by_contra hlt; push Not at hlt
        cases hd : gP5.induced.edist ⟨2, hu⟩ l with
        | top => simp [hd] at hlt
        | coe k =>
          rw [hd] at hlt
          have hk : k < 2 := by exact_mod_cast hlt
          have hl' : l = p0 ∨ l = p4 := by simpa [hLP5] using hl
          interval_cases k
          · have hEq := SimpleGraph.edist_eq_zero_iff.mp hd
            rcases hl' with rfl | rfl <;>
              exact absurd (congrArg Subtype.val hEq) (by dsimp [p0, p4]; omega)
          · have hadj := SimpleGraph.edist_eq_one_iff_adj.mp hd
            rw [hP5_adj] at hadj
            rcases hl' with rfl | rfl <;> (dsimp [p0, p4] at hadj; omega)
      change distToLandmarks gP5.induced (bnpLandmarkFinset xP5) ⟨2, hu⟩ = 2
      exact le_antisymm hle2 hge2
  have hP5_Lset : IsLandmarkSet gP5.induced (bnpLandmarkFinset xP5) := by
    rw [isLandmarkSet_iff]
    intro v
    have hne : distToLandmarks gP5.induced (bnpLandmarkFinset xP5) v ≠ ⊤ := by
      rw [hP5_dL v]; split_ifs <;> exact ENat.natCast_ne_top _
    obtain ⟨u, hu, hueq⟩ := exists_mem_distToLandmarks_eq hLP5_ne v
    exact ⟨u, hu, SimpleGraph.edist_ne_top_iff_reachable.mp (hueq ▸ hne)⟩
  have hP5_maxDist : maxDistToLandmarks gP5.induced (bnpLandmarkFinset xP5) = 2 := by
    apply le_antisymm
    · rw [maxDistToLandmarks_le_iff_isRDominatingSet hP5_Lset 2, isRDominatingSet_iff]
      intro v
      obtain ⟨u, hu, hueq⟩ :=
        exists_mem_distToLandmarks_eq (G := gP5.induced) hLP5_ne v
      refine ⟨u, hu, mem_closedBall.mpr ?_⟩
      rw [hueq, hP5_dL v]
      split_ifs <;> norm_num
    · have h2 : natDistToLandmarks gP5.induced (bnpLandmarkFinset xP5) p2 = 2 := by
        have hnat := coe_natDistToLandmarks hP5_Lset p2
        rw [hP5_dL p2] at hnat
        change (natDistToLandmarks gP5.induced (bnpLandmarkFinset xP5) p2 : ℕ∞) = (2 : ℕ) at hnat
        exact_mod_cast hnat
      exact h2 ▸ natDistToLandmarks_le_maxDist gP5.induced (bnpLandmarkFinset xP5) p2
  have hxP5_BNP : xP5 ∈ BNP := by
    rw [mem_BNP_iff]
    let f : {u // u ∈ gP5.vertices} → {u // u ∈ gP5.vertices} :=
      fun v ↦ if v.1 ≤ 2 then p0 else p4
    refine ⟨by simp [xP5, gP5], fun u hu ↦ by simp [xP5, gP5] at hu ⊢; omega,
      ⟨p0, by simp [hLP5]⟩, hP5_Lset, f, ?_, ?_⟩
    · rw [isNeighborhoodPartition_iff_kernelInNeighbor hP5_Lset]
      refine ⟨fun v ↦ by dsimp [f]; split_ifs <;> simp [hLP5],
        fun u hu ↦ by
          rw [hLP5] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp [f, p0, p4],
        fun ⟨u, hu⟩ hv ↦ ?_⟩
      have hult := (hP5_memV u).mp hu
      match u, hult with
      | 0, _ => exact absurd (by simp [hLP5, p0]) hv
      | 4, _ => exact absurd (by simp [hLP5, p4]) hv
      | 1, _ =>
        exact ⟨p0, neighborhoodKernelAdj_iff.mpr
          ⟨(hP5_adj _ _).mpr (by dsimp [p0]; omega), by rw [hP5_dL p0, hP5_dL ⟨1, hu⟩]; simp [p0]⟩,
          by simp [f, p0]⟩
      | 2, _ =>
        exact ⟨p1, neighborhoodKernelAdj_iff.mpr
          ⟨(hP5_adj _ _).mpr (by dsimp [p1]; omega),
            by rw [hP5_dL p1, hP5_dL ⟨2, hu⟩]; simp [p1]; norm_num⟩,
          by simp [f, p1]⟩
      | 3, _ =>
        exact ⟨p4, neighborhoodKernelAdj_iff.mpr
          ⟨(hP5_adj _ _).mpr (by dsimp [p4]; omega), by rw [hP5_dL p4, hP5_dL ⟨3, hu⟩]; simp [p4]⟩,
          by simp [f, p4]⟩
    · rw [pieceSquareSum_eq_sum, hLP5, Finset.sum_pair hp04]
      have h0 : (piece f p0).card = 3 := by
        have hEq : piece f p0 = {p0, p1, p2} := by
          ext ⟨u, hu⟩; have hult := (hP5_memV u).mp hu
          interval_cases u <;> simp [mem_piece, f, p0, p1, p2, p4]
        rw [hEq, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p0, p1, p2]
              omega),
          Finset.card_pair hp12]
      have h4 : (piece f p4).card = 2 := by
        have hEq : piece f p4 = {p3, p4} := by
          ext ⟨u, hu⟩; have hult := (hP5_memV u).mp hu
          interval_cases u <;> simp [mem_piece, f, p0, p3, p4]
        rw [hEq, Finset.card_pair hp34]
      rw [h0, h4]; simp [xP5]
  refine ⟨hregDom, hmcds1, (mem_MCDSRadiusOne_iff.mp hmcds1).2,
    mem_BNPTwoLandmarks_iff.mpr ⟨hxC4_BNP, by rw [hLC4, Finset.card_pair hv02]⟩,
    mem_BNPBoundedDeg_iff.mpr ⟨hxC4_BNP, (maxDegree_le_iff).mpr fun v ↦ by rw [hC4_deg v]⟩,
    hxC4_eqCount,
    mem_BNPMaxDistEqTwo_iff.mpr ⟨hxP5_BNP, hP5_maxDist⟩,
    mem_BNPMaxDistLeTwo_iff.mpr ⟨hxP5_BNP, hP5_maxDist.le⟩⟩

end Papers.arxiv_2112_10973
