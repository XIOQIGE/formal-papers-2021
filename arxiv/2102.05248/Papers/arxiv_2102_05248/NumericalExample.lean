module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05248.Iteration1

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix D Worked Example: Iterations 2 and 3, Potential Erratum, and Global Optimality

Iterations 2 and 3 of the three-iteration worked numerical example in Appendix D of Hemanshu Kaul
and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2`
(*European Journal of Operational Research* 302(2):781–797, 2022), proved under standard Lean
axioms:

- **Iteration 2** (`basis2`, `x₂_isLidBFeasible`, `basis2_D_submatrix_eq`, `basis2_reducedCosts`,
  `x₂_ray_isLidBFeasible_iff`): valid basis after merging forest components `T₁` and `T₃`, `6 × 6`
  basis matrix `D`, corrected potentials `(π₂_tilde_V, π₂_tilde_I)`, entering arc `(10, 9)` (`22`)
  with reduced cost `-2`, perturbed system `D x̃(θ) = b̃(θ)`, and exact blocking step `θ* = 1` at
  leaving arc `(8, 9)` (`21`).
- **Iteration 3, potential erratum, and global optimality** (`basis3`, `x₃`, `s₃`,
  `basis3_isValidBasis`,
  `x₃_isLidBFeasible`, `basis3_D_submatrix_eq`, `π₃_tilde_V`, `π₃_tilde_I_printed`,
  `π₃_tilde_I_corr`, `x₃_isOptimal`): valid terminal basis with objective `757 / 4` (`189.25`),
  proof that the printed interdependence potential `-19/2` leaves basic arc `(1, 2)` with nonzero
  reduced cost `3 ≠ 0`, and proof that the corrected potential `-13/2` satisfies all simplex
  optimality conditions and certifies global optimality of `x₃` across all feasible flows.

## Main declarations

- `basis2`, `basis2_isValidBasis`, `x₂_isLidBFeasible`, `basis2Comp`, `basis2PaperD`,
  `basis2RowIdx`, `basis2ColIdx`, `basis2_D_submatrix_eq`, `π₂_tilde_V`, `π₂_tilde_I`,
  `basis2_reducedCosts`, `x₂_ray`, `s₂_ray`, `x₃`, `s₃`, `x₂_ray_isLidBFeasible_iff`.
- `basis3`, `basis3_isValidBasis`, `x₃_isLidBFeasible`, `basis3Comp`, `basis3RowIdx`,
  `basis3ColIdx`, `basis3_D_submatrix_eq`, `π₃_tilde_V`, `π₃_tilde_I_printed`, `π₃_tilde_I_corr`,
  `basis3_printed_potential_nonzero_basic_reducedCost`,
  `basis3_corrected_potential_reducedCost_conditions`, `x₃_isOptimal`.

## Source correspondence

- `app_example.tex` (`\label{app:byhand}`, Figure `\ref{subfig:ex4}`, lines 133–205):
  `basis2`, `basis2PaperD`, `π₂_tilde_V`, `π₂_tilde_I`, `x₂_ray`, `s₂_ray`, `basis3`, `x₃`, `s₃`,
  `π₃_tilde_V`, `π₃_tilde_I_corr`, `x₃_isOptimal`.

## Formalization notes

- `app_example.tex`, line 199: in Iteration 3, the corrected potential vector prints the third
  interdependence entry `\tilde{\pi}_{(3,5)}^{(1,2)}` as `-19/2`, under which the basic child arc
  `(1, 2)` (`Sum.inl 0 ∈ basis3.B`) has reduced cost `5 - (13 - 3/2 + (-19/2)) = 3 ≠ 0`
  (`basis3_printed_potential_nonzero_basic_reducedCost`). Retaining
  `\tilde{\pi}_{(3,5)}^{(1,2)} = -13/2` (`π₃_tilde_I_corr`) restores zero reduced cost on all `14`
  basic variables and certifies the claimed optimal objective `189.25 = 757 / 4`
  (`basis3_corrected_potential_reducedCost_conditions`, `x₃_isOptimal`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

open LidNetwork LidNetwork.BasisPartition

/-! ### 1. Iteration 2 Basis, Potentials, and Pivot -/

/-- Iteration 2 basis partition `(B₂, L₂, U₂)` obtained by replacing `(3, 5)` (`7`) with
`(1, 5)` (`2`). -/
@[expose]
def basis2 : exampleNetwork.BasisPartition where
  B := {.inl 0, .inl 1, .inl 2, .inl 6, .inl 8, .inl 11, .inl 14, .inl 17, .inl 19, .inl 20,
        .inl 21, .inr 0, .inr 1, .inr 3}
  L := {.inl 3, .inl 4, .inl 7, .inl 9, .inl 10, .inl 12, .inl 15, .inl 16, .inl 18, .inl 22,
        .inl 23, .inr 2}
  U := {.inl 5, .inl 13}
  disjoint_BL := by decide
  disjoint_BU := by decide
  disjoint_LU := by decide
  cover := by
    rintro (e | t)
    · fin_cases e <;> decide
    · fin_cases t <;> decide
  slack_notMem_U := by decide
  uncap_notMem_U := fun e htop ↦ absurd htop (WithTop.coe_ne_top (a := (15 : ℝ)))

/-- `basis2` is a valid simplex basis (`|B₂| = 14` and `rank(B₂) = 14`). -/
theorem basis2_isValidBasis : basis2.IsValidBasis := by
  refine isValidBasis_of_example_superset basis2 (by decide) (fun e he ↦ ?_) (by decide)
    fun x hx0 hxB hflow hl2 ↦ ?_
  · fin_cases e <;> simp at he <;> decide
  · have hx3 := hx0 3 (by decide); have hx4 := hx0 4 (by decide)
    have hx7 := hxB 7 (by decide); have hx10 := hx0 10 (by decide)
    have hx12 := hx0 12 (by decide); have hx13 := hx0 13 (by decide)
    have hx22 := hxB 22 (by decide)
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := exampleNetwork_incMatrix_eq_tuple hflow
    have h21 : x 21 = 0 := by linarith
    have h11 : x 11 = 0 := by linarith
    have h1 : x 1 = 0 := by linarith
    have h0 : x 0 = 0 := by linarith
    exact ⟨h0, hx7, h21, hx22⟩

/-- `(x₂, s₂)` satisfies `basis2.IsBasicAssignment`, is `LIDM-B`-feasible, and has objective value
`765 / 4` (`191.25`). -/
theorem x₂_isLidBFeasible :
    basis2.IsBasicAssignment x₂ s₂ ∧ exampleNetwork.IsLidBFeasible x₂ s₂ ∧
      exampleNetwork.obj x₂ = 765 / 4 := by
  refine ⟨?_, ?_, by rw [exampleNetwork_obj_eq]; norm_num⟩
  · rw [basis2.isBasicAssignment_iff]
    refine ⟨?_, fun e he ↦ ?_⟩
    · rintro (e | t) hv
      · fin_cases e <;> simp [basis2] at hv <;> norm_num
      · fin_cases t <;> simp [basis2] at hv; norm_num
    · rw [basis2.mem_upperArcs] at he
      fin_cases e <;> simp [basis2] at he <;> norm_num [exampleNetwork_finCap]
  · rw [← (x₁_ray_isLidBFeasible_iff (11 / 2)).2.2.2.2.2]
    exact (x₁_ray_isLidBFeasible_iff (11 / 2)).2.2.1.mpr ⟨by norm_num, le_rfl⟩

private lemma basis2_sets :
    basis2.basicIndepArcs = {1, 2, 6, 8, 17, 19, 20, 21} ∧
      basis2.basicInterdepArcs = {0, 11, 14} ∧
      basis2.basicSlacks = {0, 1, 3} ∧
      basis2.upperArcs = {5, 13} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e; rw [basis2.mem_basicIndepArcs, exampleNetwork_isIndepArc_iff]; revert e; decide
  · ext e; rw [basis2.mem_basicInterdepArcs, LidNetwork.isInterdepArc_iff,
      ← not_not (a := exampleNetwork.IsParentArc e ∨ exampleNetwork.IsChildArc e),
      ← LidNetwork.isInterdepArc_iff, ← LidNetwork.isIndepArc_iff, exampleNetwork_isIndepArc_iff]
    revert e; decide
  · ext t; rw [basis2.mem_basicSlacks]; revert t; decide
  · ext e; rw [basis2.mem_upperArcs]; revert e; decide

private def compId2 : Fin 11 → Fin 3 := ![0, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1]

private def roots2 : Fin 3 → Fin 11 := ![0, 1, 7]

/-- The three connected components `T₁ = {0, 3, 4}`, `T₂ = {1, 2, 5, 6, 9, 10}`, and `T₃ = {7, 8}`
of `exampleNetwork.arcSubgraph basis2.basicIndepArcs`. -/
noncomputable def basis2Comp (j : Fin 3) :
    (exampleNetwork.arcSubgraph basis2.basicIndepArcs).ConnectedComponent :=
  (exampleNetwork.arcSubgraph basis2.basicIndepArcs).connectedComponentOf (roots2 j)
    (Set.mem_univ _)

private lemma basis2Comp_mem_iff (j : Fin 3) (v : Fin 11) :
    v ∈ V((basis2Comp j).1) ↔ compId2 v = j := by
  apply mem_component_iff_of_compId basis2.basicIndepArcs compId2 roots2
  · intro e he; rw [basis2_sets.1] at he; revert e; decide
  · decide
  · intro w
    have r51 : (exampleNetwork.arcSubgraph basis2.basicIndepArcs).Reachable 5 1 :=
      (arc_reachable (e := 6) (basis2_sets.1.symm ▸ by decide)).symm
    have r61 : (exampleNetwork.arcSubgraph basis2.basicIndepArcs).Reachable 6 1 :=
      (arc_reachable (e := 19) (basis2_sets.1.symm ▸ by decide)).trans r51
    fin_cases w
    exacts [Graph.Reachable.refl (Set.mem_univ _), Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 8) (basis2_sets.1.symm ▸ by decide)).trans r51,
      (arc_reachable (e := 1) (basis2_sets.1.symm ▸ by decide)).symm,
      (arc_reachable (e := 2) (basis2_sets.1.symm ▸ by decide)).symm, r51, r61,
      Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 21) (basis2_sets.1.symm ▸ by decide)).symm,
      (arc_reachable (e := 17) (basis2_sets.1.symm ▸ by decide)).symm.trans r51,
      (arc_reachable (e := 20) (basis2_sets.1.symm ▸ by decide)).symm.trans r61]

private lemma basis2Comp_inj {i j : Fin 3} (h : basis2Comp i = basis2Comp j) : i = j := by
  have hm : roots2 i ∈ V((basis2Comp j).1) :=
    h ▸ Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ _)
  have hi : compId2 (roots2 i) = i := by fin_cases i <;> decide
  exact hi.symm.trans ((basis2Comp_mem_iff j (roots2 i)).mp hm)

private lemma basis2_treeDelta (j : Fin 3) (e : Fin 24) :
    exampleNetwork.treeDelta basis2.basicIndepArcs (basis2Comp j) e =
      (if compId2 (exampleSrc e) = j then (1 : ℝ) else 0) -
        (if compId2 (exampleTgt e) = j then (1 : ℝ) else 0) := by
  classical
  rw [exampleNetwork.treeDelta_apply]
  change (if exampleSrc e ∈ V((basis2Comp j).1) then (1 : ℝ) else 0) -
      (if exampleTgt e ∈ V((basis2Comp j).1) then (1 : ℝ) else 0) = _
  simp only [basis2Comp_mem_iff]

/-- Explicit `6 × 6` matrix `D` for Iterations 2 and 3 under the ordering `(T₁, T₂ | t = 0..3)`
and `((4,8), (1,2), (5,10) | s₀, s₁, s₃)`. -/
noncomputable def basis2PaperD : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 1, 0, 0, 0;
     0, -1, -1, 0, 0, 0;
     -1 / 2, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 1]

/-- Ordered row map from `Fin 6` into `basis2.otherComponents (basis2Comp 2) ⊕ Fin 4`. -/
noncomputable def basis2RowIdx : Fin 6 → basis2.otherComponents (basis2Comp 2) ⊕ Fin 4
  | 0 => .inl ⟨basis2Comp 0, (basis2.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis2Comp_inj h) (by decide)⟩
  | 1 => .inl ⟨basis2Comp 1, (basis2.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis2Comp_inj h) (by decide)⟩
  | 2 => .inr 0 | 3 => .inr 1 | 4 => .inr 2 | 5 => .inr 3

/-- Ordered column map from `Fin 6` into `basis2.basicInterdepArcs ⊕ basis2.basicSlacks`. -/
noncomputable def basis2ColIdx : Fin 6 → basis2.basicInterdepArcs ⊕ basis2.basicSlacks
  | 0 => .inl ⟨11, basis2_sets.2.1.symm ▸ by decide⟩
  | 1 => .inl ⟨0, basis2_sets.2.1.symm ▸ by decide⟩
  | 2 => .inl ⟨14, basis2_sets.2.1.symm ▸ by decide⟩
  | 3 => .inr ⟨0, basis2_sets.2.2.1.symm ▸ by decide⟩
  | 4 => .inr ⟨1, basis2_sets.2.2.1.symm ▸ by decide⟩
  | 5 => .inr ⟨3, basis2_sets.2.2.1.symm ▸ by decide⟩

private lemma basis2_treeNetReq (j : Fin 3) :
    basis2.treeNetReq (basis2Comp j) = match j with | 0 => 10 | 1 => -6 | 2 => -4 := by
  classical
  rw [basis2.treeNetReq_def]
  have hV : Finset.univ.filter (fun v ↦ v ∈ V((basis2Comp j).1)) =
      Finset.univ.filter (fun v ↦ compId2 v = j) := by ext v; simp [basis2Comp_mem_iff]
  have hEplus : basis2.upperEnteringArcs (basis2Comp j) =
      ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ j ∧ compId2 (exampleTgt e) = j) := by
    ext e; rw [basis2.mem_upperEnteringArcs, basis2_sets.2.2.2]
    change (e ∈ ({5, 13} : Finset (Fin 24)) ∧
      exampleSrc e ∉ V((basis2Comp j).1) ∧ exampleTgt e ∈ V((basis2Comp j).1)) ↔ _
    simp only [basis2Comp_mem_iff, Finset.mem_filter]
  have hEminus : basis2.upperExitingArcs (basis2Comp j) =
      ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = j ∧ compId2 (exampleTgt e) ≠ j) := by
    ext e; rw [basis2.mem_upperExitingArcs, basis2_sets.2.2.2]
    change (e ∈ ({5, 13} : Finset (Fin 24)) ∧
      exampleSrc e ∈ V((basis2Comp j).1) ∧ exampleTgt e ∉ V((basis2Comp j).1)) ↔ _
    simp only [basis2Comp_mem_iff, Finset.mem_filter]
  rw [hV, hEplus, hEminus]
  fin_cases j
  · have s1 : Finset.univ.filter (fun v ↦ compId2 v = (0 : Fin 3)) = {0, 3, 4} := by decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (0 : Fin 3) ∧ compId2 (exampleTgt e) = 0) = {5} := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (0 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 0) = {13} := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId2 v = (0 : Fin 3)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (0 : Fin 3) ∧ compId2 (exampleTgt e) = 0),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (0 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 0),
        exampleNetwork.finCap e = 10
    rw [s1, s2, s3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, exampleNetwork_finCap]
    norm_num
  · have s1 : Finset.univ.filter (fun v ↦ compId2 v = (1 : Fin 3)) = {1, 2, 5, 6, 9, 10} := by
      decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (1 : Fin 3) ∧ compId2 (exampleTgt e) = 1) = ∅ := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (1 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 1) = {5} := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId2 v = (1 : Fin 3)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (1 : Fin 3) ∧ compId2 (exampleTgt e) = 1),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (1 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 1),
        exampleNetwork.finCap e = -6
    rw [s1, s2, s3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, add_zero,
      exampleNetwork_finCap]
    norm_num
  · have s1 : Finset.univ.filter (fun v ↦ compId2 v = (2 : Fin 3)) = {7, 8} := by decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (2 : Fin 3) ∧ compId2 (exampleTgt e) = 2) = {13} := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (2 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 2) = ∅ := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId2 v = (2 : Fin 3)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) ≠ (2 : Fin 3) ∧ compId2 (exampleTgt e) = 2),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId2 (exampleSrc e) = (2 : Fin 3) ∧ compId2 (exampleTgt e) ≠ 2),
        exampleNetwork.finCap e = -4
    rw [s1, s2, s3]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton, Finset.sum_empty, sub_zero, exampleNetwork_finCap]
    norm_num

/-- The `6 × 6` matrix `basis2.basisDMatrix (basis2Comp 2)` matches `basis2PaperD` and net
requirements equal `[10, -6 | 1, 2, 1/2, 15/2]`. -/
theorem basis2_D_submatrix_eq :
    (basis2.basisDMatrix (basis2Comp 2)).submatrix basis2RowIdx basis2ColIdx = basis2PaperD ∧
      (basis2.netReqVec (basis2Comp 2) ∘ basis2RowIdx) = ![10, -6, 1, 2, 1 / 2, 15 / 2] ∧
      (basis2.basisDMatrix (basis2Comp 2)) *ᵥ (basis2.basicInterdepVec x₂ s₂) =
        basis2.netReqVec (basis2Comp 2) := by
  refine ⟨?_, ?_, basis2.mulVec_basicInterdepVec_eq_netReqVec (basis2Comp 2)
    x₂_isLidBFeasible.1 ((exampleNetwork.isLidBFeasible_iff x₂ s₂).mp x₂_isLidBFeasible.2.1).1⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, basis2RowIdx, basis2ColIdx, basis2PaperD,
        basis2.basisDMatrix_apply₁₁, basis2.basisDMatrix_apply₁₂,
        basis2.basisDMatrix_apply₂₁, basis2.basisDMatrix_apply₂₂,
        basis2_treeDelta, exampleNetwork.linkingMatrix_apply] <;>
      norm_num [compId2]
  · ext i
    fin_cases i
    · simpa [basis2RowIdx, basis2.netReqVec_inl] using basis2_treeNetReq 0
    · simpa [basis2RowIdx, basis2.netReqVec_inl] using basis2_treeNetReq 1
    · classical
      simp only [Function.comp_apply, basis2RowIdx, basis2.netReqVec_inr,
        basis2.interdepNetReq_apply, basis2_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis2RowIdx, basis2.netReqVec_inr,
        basis2.interdepNetReq_apply, basis2_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis2RowIdx, basis2.netReqVec_inr,
        basis2.interdepNetReq_apply, basis2_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis2RowIdx, basis2.netReqVec_inr,
        basis2.interdepNetReq_apply, basis2_sets.2.2.2, exampleNetwork_finCap]
      norm_num

/-- Iteration 2 corrected node potentials `[13, 3/2, 1, 5, 1, 1/2, 11/2, 0, -4, 0, 3/2]`. -/
noncomputable def π₂_tilde_V : Fin 11 → ℝ :=
  ![13, 3 / 2, 1, 5, 1, 1 / 2, 11 / 2, 0, -4, 0, 3 / 2]

/-- Iteration 2 corrected interdependence potentials `[0, 0, -13/2, 0]`. -/
noncomputable def π₂_tilde_I : Fin 4 → ℝ := ![0, 0, -13 / 2, 0]

/-- Under `(π₂_tilde_V, π₂_tilde_I)`, every basic variable in `basis2.B` has zero reduced cost and
entering arc `(10, 9)` (`Sum.inl 22 ∈ basis2.L`) has negative reduced cost `-2`. -/
theorem basis2_reducedCosts :
    (∀ v ∈ basis2.B, exampleNetwork.reducedCost π₂_tilde_V π₂_tilde_I v = 0) ∧
      Sum.inl 22 ∈ basis2.L ∧ exampleNetwork.reducedCost π₂_tilde_V π₂_tilde_I (.inl 22) = -2 := by
  refine ⟨?_, by decide, ?_⟩
  · rintro (e | t) hv
    · fin_cases e <;> simp [basis2] at hv <;>
        norm_num [exampleNetwork_reducedCost_inl, π₂_tilde_V, π₂_tilde_I]
    · fin_cases t <;> simp [basis2] at hv <;>
        norm_num [exampleNetwork.reducedCost_inr, π₂_tilde_I]
  · norm_num [exampleNetwork_reducedCost_inl, π₂_tilde_V, π₂_tilde_I]

/-- Primal arc ray `x₂_ray θ` in Iteration 2 as entering arc `(10, 9)` (`22`) increases by `θ`. -/
noncomputable def x₂_ray (θ : ℝ) : Fin 24 → ℝ :=
  ![1 / 2, 8 - θ, 11 / 2 + θ, 0, 0, 15, 1 / 2, 0, 6, 0, 0, 4 - θ, 0, 15, 11 / 2 + θ, 0, 0,
    13 / 2, 0, 0, 0, 1 - θ, θ, 0]

/-- Slack ray `s₂_ray θ = [3 - θ/2, 2, 0, 2 - θ]` in Iteration 2. -/
noncomputable def s₂_ray (θ : ℝ) : Fin 4 → ℝ := ![3 - θ / 2, 2, 0, 2 - θ]

/-- Terminal optimal primal arc flows `x₃` after Iteration 2 (`θ* = 1`). -/
noncomputable def x₃ : Fin 24 → ℝ :=
  ![1 / 2, 7, 13 / 2, 0, 0, 15, 1 / 2, 0, 6, 0, 0, 3, 0, 15, 13 / 2, 0, 0, 13 / 2, 0, 0, 0, 0,
    1, 0]

/-- Terminal slack vector `s₃ = [5/2, 2, 0, 1]`. -/
noncomputable def s₃ : Fin 4 → ℝ := ![5 / 2, 2, 0, 1]

private lemma x₂_ray_flow_eq (θ : ℝ) :
    exampleNetwork.incMatrix *ᵥ x₂_ray θ = exampleNetwork.supply := by
  ext i
  fin_cases i
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 0 = exampleNetwork.supply 0
    rw [exampleNetwork_incMatrix_mulVec_0]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 1 = exampleNetwork.supply 1
    rw [exampleNetwork_incMatrix_mulVec_1]; simp [x₂_ray]
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 2 = exampleNetwork.supply 2
    rw [exampleNetwork_incMatrix_mulVec_2]; simp [x₂_ray]
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 3 = exampleNetwork.supply 3
    rw [exampleNetwork_incMatrix_mulVec_3]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 4 = exampleNetwork.supply 4
    rw [exampleNetwork_incMatrix_mulVec_4]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 5 = exampleNetwork.supply 5
    rw [exampleNetwork_incMatrix_mulVec_5]; simp [x₂_ray]; norm_num
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 6 = exampleNetwork.supply 6
    rw [exampleNetwork_incMatrix_mulVec_6]; simp [x₂_ray]
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 7 = exampleNetwork.supply 7
    rw [exampleNetwork_incMatrix_mulVec_7]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 8 = exampleNetwork.supply 8
    rw [exampleNetwork_incMatrix_mulVec_8]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 9 = exampleNetwork.supply 9
    rw [exampleNetwork_incMatrix_mulVec_9]; simp [x₂_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₂_ray θ) 10 = exampleNetwork.supply 10
    rw [exampleNetwork_incMatrix_mulVec_10]; simp [x₂_ray]

/-- Exact verification of the Iteration 2 simplex ray: perturbed `D` system
`[10, -6 - θ, 1, 2, 1/2, 15/2]`, equality feasibility for all `θ : ℝ`, exact feasibility interval
`0 ≤ θ ≤ 1` blocked by `x_{(8,9)} = 0` (`x₂_ray 1 21 = 0`), objective decrease
`obj x₂ - 2 * θ`, and endpoint `(x₂_ray 1, s₂_ray 1) = (x₃, s₃)`. -/
theorem x₂_ray_isLidBFeasible_iff (θ : ℝ) :
    ((basis2.basisDMatrix (basis2Comp 2) *ᵥ basis2.basicInterdepVec (x₂_ray θ) (s₂_ray θ)) ∘
        basis2RowIdx = ![10, -6 - θ, 1, 2, 1 / 2, 15 / 2]) ∧
      exampleNetwork.constraintMatrix *ᵥ Sum.elim (x₂_ray θ) (s₂_ray θ) = exampleNetwork.rhs ∧
      (exampleNetwork.IsLidBFeasible (x₂_ray θ) (s₂_ray θ) ↔ 0 ≤ θ ∧ θ ≤ 1) ∧
      exampleNetwork.obj (x₂_ray θ) = exampleNetwork.obj x₂ - 2 * θ ∧
      x₂_ray 1 21 = 0 ∧ x₂_ray 1 = x₃ ∧ s₂_ray 1 = s₃ := by
  have hAx : exampleNetwork.constraintMatrix *ᵥ Sum.elim (x₂_ray θ) (s₂_ray θ) =
      exampleNetwork.rhs := by
    rw [exampleNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff, exampleNetwork_linking_iff]
    refine ⟨x₂_ray_flow_eq θ, ?_⟩
    norm_num [x₂_ray, s₂_ray]
    exact ⟨by ring, by ring⟩
  refine ⟨?_, hAx, ?_, ?_, by norm_num [x₂_ray], ?_, ?_⟩
  · ext i
    have hcols : (Finset.univ : Finset (basis2.basicInterdepArcs ⊕ basis2.basicSlacks)) =
        Finset.univ.image basis2ColIdx := by
      ext (⟨e, he⟩ | ⟨s, hs⟩) <;> simp only [Finset.mem_univ, true_iff]
      · have he3 := basis2_sets.2.1 ▸ he
        fin_cases e <;> simp at he3
        · exact Finset.mem_image.mpr ⟨(1 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(0 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(2 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
      · have hs3 := basis2_sets.2.2.1 ▸ hs
        fin_cases s <;> simp at hs3
        · exact Finset.mem_image.mpr ⟨(3 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(4 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(5 : Fin 6), Finset.mem_univ _, by simp [basis2ColIdx]⟩
    have hinj : Function.Injective basis2ColIdx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [basis2ColIdx] at hab ⊢
    change ∑ c, basis2.basisDMatrix (basis2Comp 2) (basis2RowIdx i) c *
      basis2.basicInterdepVec (x₂_ray θ) (s₂_ray θ) c = _
    rw [hcols, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    have hmat := basis2_D_submatrix_eq.1
    have hentry (k : Fin 6) : basis2.basisDMatrix (basis2Comp 2) (basis2RowIdx i) (basis2ColIdx k) =
        basis2PaperD i k := congrFun (congrFun hmat i) k
    simp_rw [hentry]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
    have hvec (k : Fin 6) : basis2.basicInterdepVec (x₂_ray θ) (s₂_ray θ) (basis2ColIdx k) =
        ![4 - θ, 1 / 2, 11 / 2 + θ, 3 - θ / 2, 2, 2 - θ] k := by
      fin_cases k <;> simp [basis2ColIdx, x₂_ray, s₂_ray]
    simp_rw [hvec]
    fin_cases i
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num; ring
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num; ring
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num; ring
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis2PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
  · rw [exampleNetwork.isLidBFeasible_iff]
    constructor
    · rintro ⟨_, hbds, _⟩
      exact ⟨(hbds 22).1, by have h21 := (hbds 21).1; dsimp [x₂_ray] at h21; linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨hAx, fun e ↦ ?_, fun t ↦ by fin_cases t <;> (dsimp [s₂_ray]; linarith)⟩
      fin_cases e <;> refine ⟨by dsimp [x₂_ray]; linarith, WithTop.coe_le_coe.mpr ?_⟩ <;>
        (dsimp [x₂_ray]; linarith)
  · rw [exampleNetwork_obj_eq, exampleNetwork_obj_eq]
    simp only [x₂_ray, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  · ext e; fin_cases e <;> norm_num [x₂_ray, x₃]
  · ext t; fin_cases t <;> norm_num [s₂_ray, s₃]

/-! ### 2. Iteration 3 Basis, Potential Erratum, and Global Optimality -/

/-- Terminal basis partition `(B₃, L₃, U₃)` obtained by replacing `(8, 9)` (`21`) with
`(10, 9)` (`22`). -/
def basis3 : exampleNetwork.BasisPartition where
  B := {.inl 0, .inl 1, .inl 2, .inl 6, .inl 8, .inl 11, .inl 14, .inl 17, .inl 19, .inl 20,
        .inl 22, .inr 0, .inr 1, .inr 3}
  L := {.inl 3, .inl 4, .inl 7, .inl 9, .inl 10, .inl 12, .inl 15, .inl 16, .inl 18, .inl 21,
        .inl 23, .inr 2}
  U := {.inl 5, .inl 13}
  disjoint_BL := by decide
  disjoint_BU := by decide
  disjoint_LU := by decide
  cover := by
    rintro (e | t)
    · fin_cases e <;> decide
    · fin_cases t <;> decide
  slack_notMem_U := by decide
  uncap_notMem_U := fun e htop ↦ absurd htop (WithTop.coe_ne_top (a := (15 : ℝ)))

/-- `basis3` is a valid simplex basis (`|B₃| = 14` and `rank(B₃) = 14`). -/
theorem basis3_isValidBasis : basis3.IsValidBasis := by
  refine isValidBasis_of_example_superset basis3 (by decide) (fun e he ↦ ?_) (by decide)
    fun x hx0 hxB hflow hl2 ↦ ?_
  · fin_cases e <;> simp at he <;> decide
  · have hx3 := hx0 3 (by decide); have hx4 := hx0 4 (by decide)
    have hx7 := hxB 7 (by decide); have hx10 := hx0 10 (by decide)
    have hx12 := hx0 12 (by decide); have hx13 := hx0 13 (by decide)
    have hx21 := hxB 21 (by decide)
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := exampleNetwork_incMatrix_eq_tuple hflow
    have h11 : x 11 = 0 := by linarith
    have h22 : x 22 = 0 := by linarith
    have h1 : x 1 = 0 := by linarith
    have h0 : x 0 = 0 := by linarith
    exact ⟨h0, hx7, hx21, h22⟩

/-- `(x₃, s₃)` satisfies `basis3.IsBasicAssignment`, is `LIDM-B`-feasible, and has objective value
`757 / 4` (`189.25`). -/
theorem x₃_isLidBFeasible :
    basis3.IsBasicAssignment x₃ s₃ ∧ exampleNetwork.IsLidBFeasible x₃ s₃ ∧
      exampleNetwork.obj x₃ = 757 / 4 := by
  refine ⟨?_, ?_, by rw [exampleNetwork_obj_eq]; norm_num [x₃]⟩
  · rw [basis3.isBasicAssignment_iff]
    refine ⟨?_, fun e he ↦ ?_⟩
    · rintro (e | t) hv
      · fin_cases e <;> simp [basis3] at hv <;> norm_num [x₃]
      · fin_cases t <;> simp [basis3] at hv; norm_num [s₃]
    · rw [basis3.mem_upperArcs] at he
      fin_cases e <;> simp [basis3] at he <;> norm_num [x₃, exampleNetwork_finCap]
  · rw [← (x₂_ray_isLidBFeasible_iff 1).2.2.2.2.2.1, ← (x₂_ray_isLidBFeasible_iff 1).2.2.2.2.2.2]
    exact (x₂_ray_isLidBFeasible_iff 1).2.2.1.mpr ⟨by norm_num, le_rfl⟩

private lemma basis3_sets :
    basis3.basicIndepArcs = {1, 2, 6, 8, 17, 19, 20, 22} ∧
      basis3.basicInterdepArcs = {0, 11, 14} ∧
      basis3.basicSlacks = {0, 1, 3} := by
  refine ⟨?_, ?_, ?_⟩
  · ext e; rw [basis3.mem_basicIndepArcs, exampleNetwork_isIndepArc_iff]; revert e; decide
  · ext e; rw [basis3.mem_basicInterdepArcs, LidNetwork.isInterdepArc_iff,
      ← not_not (a := exampleNetwork.IsParentArc e ∨ exampleNetwork.IsChildArc e),
      ← LidNetwork.isInterdepArc_iff, ← LidNetwork.isIndepArc_iff, exampleNetwork_isIndepArc_iff]
    revert e; decide
  · ext t; rw [basis3.mem_basicSlacks]; revert t; decide

private def compId3 : Fin 11 → Fin 3 := ![0, 1, 1, 0, 0, 1, 1, 2, 1, 1, 1]

/-- The three connected components `T₁ = {0, 3, 4}`, `T₂ = {1, 2, 5, 6, 8, 9, 10}`, and `T₃ = {7}`
of `exampleNetwork.arcSubgraph basis3.basicIndepArcs`. -/
noncomputable def basis3Comp (j : Fin 3) :
    (exampleNetwork.arcSubgraph basis3.basicIndepArcs).ConnectedComponent :=
  (exampleNetwork.arcSubgraph basis3.basicIndepArcs).connectedComponentOf (roots2 j)
    (Set.mem_univ _)

private lemma basis3Comp_mem_iff (j : Fin 3) (v : Fin 11) :
    v ∈ V((basis3Comp j).1) ↔ compId3 v = j := by
  apply mem_component_iff_of_compId basis3.basicIndepArcs compId3 roots2
  · intro e he; rw [basis3_sets.1] at he; revert e; decide
  · decide
  · intro w
    have r51 : (exampleNetwork.arcSubgraph basis3.basicIndepArcs).Reachable 5 1 :=
      (arc_reachable (e := 6) (basis3_sets.1.symm ▸ by decide)).symm
    have r91 : (exampleNetwork.arcSubgraph basis3.basicIndepArcs).Reachable 9 1 :=
      (arc_reachable (e := 17) (basis3_sets.1.symm ▸ by decide)).symm.trans r51
    have r61 : (exampleNetwork.arcSubgraph basis3.basicIndepArcs).Reachable 6 1 :=
      (arc_reachable (e := 19) (basis3_sets.1.symm ▸ by decide)).trans r51
    fin_cases w
    exacts [Graph.Reachable.refl (Set.mem_univ _), Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 8) (basis3_sets.1.symm ▸ by decide)).trans r51,
      (arc_reachable (e := 1) (basis3_sets.1.symm ▸ by decide)).symm,
      (arc_reachable (e := 2) (basis3_sets.1.symm ▸ by decide)).symm, r51, r61,
      Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 22) (basis3_sets.1.symm ▸ by decide)).symm.trans r91, r91,
      (arc_reachable (e := 20) (basis3_sets.1.symm ▸ by decide)).symm.trans r61]

private lemma basis3Comp_inj {i j : Fin 3} (h : basis3Comp i = basis3Comp j) : i = j := by
  have hm : roots2 i ∈ V((basis3Comp j).1) :=
    h ▸ Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ _)
  have hi : compId3 (roots2 i) = i := by fin_cases i <;> decide
  exact hi.symm.trans ((basis3Comp_mem_iff j (roots2 i)).mp hm)

/-- Ordered row map from `Fin 6` into `basis3.otherComponents (basis3Comp 2) ⊕ Fin 4`. -/
noncomputable def basis3RowIdx : Fin 6 → basis3.otherComponents (basis3Comp 2) ⊕ Fin 4
  | 0 => .inl ⟨basis3Comp 0, (basis3.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis3Comp_inj h) (by decide)⟩
  | 1 => .inl ⟨basis3Comp 1, (basis3.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis3Comp_inj h) (by decide)⟩
  | 2 => .inr 0 | 3 => .inr 1 | 4 => .inr 2 | 5 => .inr 3

/-- Ordered column map from `Fin 6` into `basis3.basicInterdepArcs ⊕ basis3.basicSlacks`. -/
noncomputable def basis3ColIdx : Fin 6 → basis3.basicInterdepArcs ⊕ basis3.basicSlacks
  | 0 => .inl ⟨11, basis3_sets.2.1.symm ▸ by decide⟩
  | 1 => .inl ⟨0, basis3_sets.2.1.symm ▸ by decide⟩
  | 2 => .inl ⟨14, basis3_sets.2.1.symm ▸ by decide⟩
  | 3 => .inr ⟨0, basis3_sets.2.2.symm ▸ by decide⟩
  | 4 => .inr ⟨1, basis3_sets.2.2.symm ▸ by decide⟩
  | 5 => .inr ⟨3, basis3_sets.2.2.symm ▸ by decide⟩

/-- In Iteration 3, the `6 × 6` matrix `D` remains identical to `basis2PaperD` because all basic
interdependent arcs still bridge the same component indices. -/
theorem basis3_D_submatrix_eq :
    (basis3.basisDMatrix (basis3Comp 2)).submatrix basis3RowIdx basis3ColIdx = basis2PaperD := by
  classical
  have htd (j : Fin 3) (e : Fin 24) :
      exampleNetwork.treeDelta basis3.basicIndepArcs (basis3Comp j) e =
        (if compId3 (exampleSrc e) = j then (1 : ℝ) else 0) -
          (if compId3 (exampleTgt e) = j then (1 : ℝ) else 0) := by
    rw [exampleNetwork.treeDelta_apply]
    change (if exampleSrc e ∈ V((basis3Comp j).1) then (1 : ℝ) else 0) -
        (if exampleTgt e ∈ V((basis3Comp j).1) then (1 : ℝ) else 0) = _
    simp only [basis3Comp_mem_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, basis3RowIdx, basis3ColIdx, basis2PaperD,
      basis3.basisDMatrix_apply₁₁, basis3.basisDMatrix_apply₁₂,
      basis3.basisDMatrix_apply₂₁, basis3.basisDMatrix_apply₂₂,
      htd, exampleNetwork.linkingMatrix_apply] <;>
    norm_num [compId3]

/-- Iteration 3 node potentials `[13, 3/2, 1, 5, 1, 1/2, 11/2, 0, -2, 0, 3/2]`. -/
noncomputable def π₃_tilde_V : Fin 11 → ℝ :=
  ![13, 3 / 2, 1, 5, 1, 1 / 2, 11 / 2, 0, -2, 0, 3 / 2]

/-- Printed Iteration 3 interdependence potentials `[0, 0, -19/2, 0]`, containing a clerical error
in the third interdependence entry. -/
noncomputable def π₃_tilde_I_printed : Fin 4 → ℝ := ![0, 0, -19 / 2, 0]

/-- Corrected Iteration 3 interdependence potentials `[0, 0, -13/2, 0]`. -/
noncomputable def π₃_tilde_I_corr : Fin 4 → ℝ := ![0, 0, -13 / 2, 0]

/-- Under the printed interdependence potential `π₃_tilde_I_printed` (`-19/2` in coordinate `2`),
the basic child arc `(1, 2)` (`Sum.inl 0 ∈ basis3.B`) has nonzero reduced cost `3 ≠ 0`. -/
theorem basis3_printed_potential_nonzero_basic_reducedCost :
    Sum.inl 0 ∈ basis3.B ∧ exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_printed (.inl 0) = 3 ∧
      exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_printed (.inl 0) ≠ 0 := by
  have hrc : exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_printed (.inl 0) = 3 := by
    norm_num [exampleNetwork_reducedCost_inl, π₃_tilde_V, π₃_tilde_I_printed]
  exact ⟨by decide, hrc, by rw [hrc]; norm_num⟩

/-- Under `(π₃_tilde_V, π₃_tilde_I_corr)`, every basic variable in `basis3.B` has zero reduced cost,
every lower-bound nonbasic variable in `basis3.L` has nonnegative reduced cost, and every
upper-bound nonbasic variable in `basis3.U` has nonpositive reduced cost. -/
theorem basis3_corrected_potential_reducedCost_conditions :
    (∀ v ∈ basis3.B, exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_corr v = 0) ∧
      (∀ v ∈ basis3.L, 0 ≤ exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_corr v) ∧
      (∀ v ∈ basis3.U, exampleNetwork.reducedCost π₃_tilde_V π₃_tilde_I_corr v ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | t) hv
    · fin_cases e <;> simp [basis3] at hv <;>
        norm_num [exampleNetwork_reducedCost_inl, π₃_tilde_V, π₃_tilde_I_corr]
    · fin_cases t <;> simp [basis3] at hv <;>
        norm_num [exampleNetwork.reducedCost_inr, π₃_tilde_I_corr]
  · rintro (e | t) hv
    · fin_cases e <;> simp [basis3] at hv <;>
        norm_num [exampleNetwork_reducedCost_inl, π₃_tilde_V, π₃_tilde_I_corr]
    · fin_cases t <;> simp [basis3] at hv
      norm_num [exampleNetwork.reducedCost_inr, π₃_tilde_I_corr]
  · have hU : basis3.U = {Sum.inl 5, Sum.inl 13} := rfl
    rintro v hv
    rw [hU, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      norm_num [exampleNetwork_reducedCost_inl, π₃_tilde_V, π₃_tilde_I_corr]

/-- Global optimality of `x₃` on `exampleNetwork`: `x₃` is `LIDM`-feasible with objective value
`757 / 4` (`189.25`), and every `LIDM`-feasible flow `x'` satisfies
`757 / 4 ≤ exampleNetwork.obj x'`. -/
theorem x₃_isOptimal :
    exampleNetwork.IsLidFeasible x₃ ∧ exampleNetwork.obj x₃ = 757 / 4 ∧
      ∀ x' : Fin 24 → ℝ, exampleNetwork.IsLidFeasible x' → 757 / 4 ≤ exampleNetwork.obj x' := by
  obtain ⟨hbasic, hfeasB, hobj⟩ := x₃_isLidBFeasible
  obtain ⟨hrcB, hrcL, hrcU⟩ := basis3_corrected_potential_reducedCost_conditions
  have hfeas : exampleNetwork.IsLidFeasible x₃ :=
    (exampleNetwork.isLidFeasible_iff_exists_isLidBFeasible x₃).mpr ⟨s₃, hfeasB⟩
  refine ⟨hfeas, hobj, fun x' hx' ↦ ?_⟩
  rw [← hobj]
  exact basis3.isOptimal_of_reducedCost_conditions hfeasB
    ((basis3.isBasicAssignment_iff x₃ s₃).mp hbasic).1
    ((basis3.isBasicAssignment_iff x₃ s₃).mp hbasic).2
    hrcB hrcL hrcU hx'

end Papers.arxiv_2102_05248
