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

public import Papers.arxiv_2102_05248.ExampleNetwork

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix D Worked Example: Initial Basis and Iteration 1

Initial basis `(B₁, L₁, U₁)`, initial `LIDM-B`-feasible flow `(x₁, s₁)`, `7 × 7` basis matrix `D`,
initial and corrected dual potentials `(π₁_tilde_V, π₁_tilde_I)`, entering arc `(1, 5)` (`2`) with
reduced cost `-7/2`, and Iteration 1 simplex ray `x₁_ray θ` blocking at `(3, 5)` (`θ* = 11/2`) from
Appendix D of Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent
Networks*, `arXiv:2102.05248v2` (*EJOR* 302(2):781–797, 2022), formalized under standard Lean
axioms.

## Main declarations

- `basis1`, `x₁`, `s₁`, `basis1_isValidBasis`, `x₁_isLidBFeasible`.
- `basis1Comp`, `basis1PaperD`, `basis1RowIdx`, `basis1ColIdx`, `basis1_D_submatrix_eq`.
- `π₁_V`, `σ₁`, `π₁_tilde_V`, `π₁_tilde_I`, `basis1_correctedPotentials`.
- `x₁_ray`, `x₂`, `x₂_def`, `s₂`, `s₂_def`, `x₁_ray_isLidBFeasible_iff`.

## Source correspondence

- `app_example.tex` (`\label{app:byhand}`, Figure `\ref{subfig:ex2}`–`\ref{subfig:ex3}`,
  lines 35–131): `basis1`, `x₁`, `s₁`, `basis1PaperD`, `π₁_V`, `σ₁`, `π₁_tilde_V`, `π₁_tilde_I`,
  `x₁_ray`, `x₂`, `s₂`, `x₁_ray_isLidBFeasible_iff`.

## Formalization notes

None in this module.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

open LidNetwork LidNetwork.BasisPartition

/-! ### 1. Initial Basis and Iteration 1 -/

/-- Initial basis partition `(B₁, L₁, U₁)` with `11` basic arcs
`{0, 1, 6, 7, 8, 11, 14, 17, 19, 20, 21}`, `3` basic slacks `{0, 1, 3}`, and upper-bound nonbasic
arcs `{(2, 5), (5, 9)}` (`{5, 13}`). -/
@[expose]
def basis1 : exampleNetwork.BasisPartition where
  B := {.inl 0, .inl 1, .inl 6, .inl 7, .inl 8, .inl 11, .inl 14, .inl 17, .inl 19, .inl 20,
        .inl 21, .inr 0, .inr 1, .inr 3}
  L := {.inl 2, .inl 3, .inl 4, .inl 9, .inl 10, .inl 12, .inl 15, .inl 16, .inl 18, .inl 22,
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

/-- Initial primal arc flows `x₁`. -/
@[expose]
noncomputable def x₁ : Fin 24 → ℝ :=
  ![6, 8, 0, 0, 0, 15, 6, 11 / 2, 1 / 2, 0, 0, 4, 0, 15, 11 / 2, 0, 0, 13 / 2, 0, 0, 0, 1, 0, 0]

/-- Initial slack values `s₁ = [3, 2, 0, 2]` (basic slacks `0, 1, 3` equal `3, 2, 2`; nonbasic
slack `2` equals `0`). -/
@[expose]
noncomputable def s₁ : Fin 4 → ℝ := ![3, 2, 0, 2]

/-- `basis1` is a valid simplex basis (`|B₁| = 14` and `rank(B₁) = 14`). -/
theorem basis1_isValidBasis : basis1.IsValidBasis := by
  refine isValidBasis_of_example_superset basis1 (by decide) (fun e he ↦ ?_) (by decide)
    fun x hx0 hxB hflow hl2 ↦ ?_
  · fin_cases e <;> simp at he <;> decide
  · have hx2 := hxB 2 (by decide); have hx3 := hx0 3 (by decide)
    have hx4 := hx0 4 (by decide); have hx10 := hx0 10 (by decide)
    have hx12 := hx0 12 (by decide); have hx13 := hx0 13 (by decide)
    have hx22 := hxB 22 (by decide)
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := exampleNetwork_incMatrix_eq_tuple hflow
    have h21 : x 21 = 0 := by linarith
    have h11 : x 11 = 0 := by linarith
    have h1 : x 1 = 0 := by linarith
    have h0 : x 0 = 0 := by linarith
    have h7 : x 7 = 0 := by linarith
    exact ⟨h0, h7, h21, hx22⟩

private lemma x₁_flow_eq : exampleNetwork.incMatrix *ᵥ x₁ = exampleNetwork.supply := by
  ext i
  fin_cases i
  · change (exampleNetwork.incMatrix *ᵥ x₁) 0 = exampleNetwork.supply 0
    rw [exampleNetwork_incMatrix_mulVec_0]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 1 = exampleNetwork.supply 1
    rw [exampleNetwork_incMatrix_mulVec_1]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 2 = exampleNetwork.supply 2
    rw [exampleNetwork_incMatrix_mulVec_2]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 3 = exampleNetwork.supply 3
    rw [exampleNetwork_incMatrix_mulVec_3]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 4 = exampleNetwork.supply 4
    rw [exampleNetwork_incMatrix_mulVec_4]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 5 = exampleNetwork.supply 5
    rw [exampleNetwork_incMatrix_mulVec_5]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 6 = exampleNetwork.supply 6
    rw [exampleNetwork_incMatrix_mulVec_6]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 7 = exampleNetwork.supply 7
    rw [exampleNetwork_incMatrix_mulVec_7]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 8 = exampleNetwork.supply 8
    rw [exampleNetwork_incMatrix_mulVec_8]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 9 = exampleNetwork.supply 9
    rw [exampleNetwork_incMatrix_mulVec_9]; norm_num [x₁]
  · change (exampleNetwork.incMatrix *ᵥ x₁) 10 = exampleNetwork.supply 10
    rw [exampleNetwork_incMatrix_mulVec_10]; norm_num [x₁]

/-- `(x₁, s₁)` satisfies the nonbasic boundary assignment of `basis1` and is `LIDM-B`-feasible
with objective `421 / 2` (`210.5`). -/
theorem x₁_isLidBFeasible :
    basis1.IsBasicAssignment x₁ s₁ ∧ exampleNetwork.IsLidBFeasible x₁ s₁ ∧
      exampleNetwork.obj x₁ = 421 / 2 := by
  refine ⟨?_, ?_, by rw [exampleNetwork_obj_eq]; norm_num [x₁]⟩
  · rw [basis1.isBasicAssignment_iff]
    refine ⟨?_, fun e he ↦ ?_⟩
    · rintro (e | t) hv
      · fin_cases e <;> simp [basis1] at hv <;> norm_num [x₁]
      · fin_cases t <;> simp [basis1] at hv; norm_num [s₁]
    · rw [basis1.mem_upperArcs] at he
      fin_cases e <;> simp [basis1] at he <;> norm_num [x₁, exampleNetwork_finCap]
  · rw [exampleNetwork.isLidBFeasible_iff, exampleNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff,
      exampleNetwork_linking_iff]
    refine ⟨⟨x₁_flow_eq, by norm_num [x₁, s₁]⟩, fun e ↦ ?_,
      fun t ↦ by fin_cases t <;> norm_num [s₁]⟩
    fin_cases e <;> exact ⟨by norm_num [x₁], WithTop.coe_le_coe.mpr (by norm_num [x₁])⟩

private lemma basis1_sets :
    basis1.basicIndepArcs = {1, 6, 8, 17, 19, 20, 21} ∧
      basis1.basicInterdepArcs = {0, 7, 11, 14} ∧
      basis1.basicSlacks = {0, 1, 3} ∧
      basis1.upperArcs = {5, 13} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e; rw [basis1.mem_basicIndepArcs, exampleNetwork_isIndepArc_iff]; revert e; decide
  · ext e; rw [basis1.mem_basicInterdepArcs, LidNetwork.isInterdepArc_iff,
      ← not_not (a := exampleNetwork.IsParentArc e ∨ exampleNetwork.IsChildArc e),
      ← LidNetwork.isInterdepArc_iff, ← LidNetwork.isIndepArc_iff, exampleNetwork_isIndepArc_iff]
    revert e; decide
  · ext t; rw [basis1.mem_basicSlacks]; revert t; decide
  · ext e; rw [basis1.mem_upperArcs]; revert e; decide

private def compId1 : Fin 11 → Fin 4 := ![0, 1, 1, 0, 2, 1, 1, 3, 3, 1, 1]

private def roots1 : Fin 4 → Fin 11 := ![0, 1, 4, 7]

/-- The four connected components `T₁ = {0, 3}`, `T₂ = {1, 2, 5, 6, 9, 10}`, `T₃ = {4}`, and
`T₄ = {7, 8}` of `exampleNetwork.arcSubgraph basis1.basicIndepArcs`. -/
noncomputable def basis1Comp (j : Fin 4) :
    (exampleNetwork.arcSubgraph basis1.basicIndepArcs).ConnectedComponent :=
  (exampleNetwork.arcSubgraph basis1.basicIndepArcs).connectedComponentOf (roots1 j)
    (Set.mem_univ _)

private lemma basis1Comp_mem_iff (j : Fin 4) (v : Fin 11) :
    v ∈ V((basis1Comp j).1) ↔ compId1 v = j := by
  apply mem_component_iff_of_compId basis1.basicIndepArcs compId1 roots1
  · intro e he; rw [basis1_sets.1] at he; revert e; decide
  · decide
  · intro w
    have r51 : (exampleNetwork.arcSubgraph basis1.basicIndepArcs).Reachable 5 1 :=
      (arc_reachable (e := 6) (basis1_sets.1.symm ▸ by decide)).symm
    have r61 : (exampleNetwork.arcSubgraph basis1.basicIndepArcs).Reachable 6 1 :=
      (arc_reachable (e := 19) (basis1_sets.1.symm ▸ by decide)).trans r51
    fin_cases w
    exacts [Graph.Reachable.refl (Set.mem_univ _), Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 8) (basis1_sets.1.symm ▸ by decide)).trans r51,
      (arc_reachable (e := 1) (basis1_sets.1.symm ▸ by decide)).symm,
      Graph.Reachable.refl (Set.mem_univ _), r51, r61, Graph.Reachable.refl (Set.mem_univ _),
      (arc_reachable (e := 21) (basis1_sets.1.symm ▸ by decide)).symm,
      (arc_reachable (e := 17) (basis1_sets.1.symm ▸ by decide)).symm.trans r51,
      (arc_reachable (e := 20) (basis1_sets.1.symm ▸ by decide)).symm.trans r61]

private lemma basis1Comp_inj {i j : Fin 4} (h : basis1Comp i = basis1Comp j) : i = j := by
  have hm : roots1 i ∈ V((basis1Comp j).1) :=
    h ▸ Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ _)
  have hi : compId1 (roots1 i) = i := by fin_cases i <;> decide
  exact hi.symm.trans ((basis1Comp_mem_iff j (roots1 i)).mp hm)

private lemma basis1_treeDelta (j : Fin 4) (e : Fin 24) :
    exampleNetwork.treeDelta basis1.basicIndepArcs (basis1Comp j) e =
      (if compId1 (exampleSrc e) = j then (1 : ℝ) else 0) -
        (if compId1 (exampleTgt e) = j then (1 : ℝ) else 0) := by
  classical
  rw [exampleNetwork.treeDelta_apply]
  change (if exampleSrc e ∈ V((basis1Comp j).1) then (1 : ℝ) else 0) -
      (if exampleTgt e ∈ V((basis1Comp j).1) then (1 : ℝ) else 0) = _
  simp only [basis1Comp_mem_iff]

/-- Explicit `7 × 7` matrix `D` of the initial basis under the ordering
`(T₁, T₂, T₃ | t = 0..3)` and `((4,8), (3,5), (1,2), (5,10) | s₀, s₁, s₃)`. -/
noncomputable def basis1PaperD : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 1, 0, 0, 0, 0;
     0, 1, -1, -1, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0;
     -1 / 2, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 1]

/-- Ordered row map from `Fin 7` into `basis1.otherComponents (basis1Comp 3) ⊕ Fin 4`. -/
noncomputable def basis1RowIdx : Fin 7 → basis1.otherComponents (basis1Comp 3) ⊕ Fin 4
  | 0 => .inl ⟨basis1Comp 0, (basis1.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis1Comp_inj h) (by decide)⟩
  | 1 => .inl ⟨basis1Comp 1, (basis1.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis1Comp_inj h) (by decide)⟩
  | 2 => .inl ⟨basis1Comp 2, (basis1.mem_otherComponents _ _).mpr fun h ↦
      absurd (basis1Comp_inj h) (by decide)⟩
  | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2 | 6 => .inr 3

/-- Ordered column map from `Fin 7` into `basis1.basicInterdepArcs ⊕ basis1.basicSlacks`. -/
noncomputable def basis1ColIdx : Fin 7 → basis1.basicInterdepArcs ⊕ basis1.basicSlacks
  | 0 => .inl ⟨11, basis1_sets.2.1.symm ▸ by decide⟩
  | 1 => .inl ⟨7, basis1_sets.2.1.symm ▸ by decide⟩
  | 2 => .inl ⟨0, basis1_sets.2.1.symm ▸ by decide⟩
  | 3 => .inl ⟨14, basis1_sets.2.1.symm ▸ by decide⟩
  | 4 => .inr ⟨0, basis1_sets.2.2.1.symm ▸ by decide⟩
  | 5 => .inr ⟨1, basis1_sets.2.2.1.symm ▸ by decide⟩
  | 6 => .inr ⟨3, basis1_sets.2.2.1.symm ▸ by decide⟩

private lemma basis1_treeNetReq (j : Fin 4) :
    basis1.treeNetReq (basis1Comp j) = match j with | 0 => 10 | 1 => -6 | 2 => 0 | 3 => -4 := by
  classical
  rw [basis1.treeNetReq_def]
  have hV : Finset.univ.filter (fun v ↦ v ∈ V((basis1Comp j).1)) =
      Finset.univ.filter (fun v ↦ compId1 v = j) := by ext v; simp [basis1Comp_mem_iff]
  have hEplus : basis1.upperEnteringArcs (basis1Comp j) =
      ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ j ∧ compId1 (exampleTgt e) = j) := by
    ext e; rw [basis1.mem_upperEnteringArcs, basis1_sets.2.2.2]
    change (e ∈ ({5, 13} : Finset (Fin 24)) ∧
      exampleSrc e ∉ V((basis1Comp j).1) ∧ exampleTgt e ∈ V((basis1Comp j).1)) ↔ _
    simp only [basis1Comp_mem_iff, Finset.mem_filter]
  have hEminus : basis1.upperExitingArcs (basis1Comp j) =
      ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = j ∧ compId1 (exampleTgt e) ≠ j) := by
    ext e; rw [basis1.mem_upperExitingArcs, basis1_sets.2.2.2]
    change (e ∈ ({5, 13} : Finset (Fin 24)) ∧
      exampleSrc e ∈ V((basis1Comp j).1) ∧ exampleTgt e ∉ V((basis1Comp j).1)) ↔ _
    simp only [basis1Comp_mem_iff, Finset.mem_filter]
  rw [hV, hEplus, hEminus]
  fin_cases j
  · have s1 : Finset.univ.filter (fun v ↦ compId1 v = (0 : Fin 4)) = {0, 3} := by decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (0 : Fin 4) ∧ compId1 (exampleTgt e) = 0) = ∅ := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (0 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 0) = ∅ := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId1 v = (0 : Fin 4)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (0 : Fin 4) ∧ compId1 (exampleTgt e) = 0),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (0 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 0),
        exampleNetwork.finCap e = 10
    rw [s1, s2, s3]; norm_num [exampleNetwork_finCap]
  · have s1 : Finset.univ.filter (fun v ↦ compId1 v = (1 : Fin 4)) = {1, 2, 5, 6, 9, 10} := by
      decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (1 : Fin 4) ∧ compId1 (exampleTgt e) = 1) = ∅ := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (1 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 1) = {5} := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId1 v = (1 : Fin 4)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (1 : Fin 4) ∧ compId1 (exampleTgt e) = 1),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (1 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 1),
        exampleNetwork.finCap e = -6
    rw [s1, s2, s3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, add_zero,
      exampleNetwork_finCap]
    norm_num
  · have s1 : Finset.univ.filter (fun v ↦ compId1 v = (2 : Fin 4)) = {4} := by decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (2 : Fin 4) ∧ compId1 (exampleTgt e) = 2) = {5} := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (2 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 2) = {13} := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId1 v = (2 : Fin 4)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (2 : Fin 4) ∧ compId1 (exampleTgt e) = 2),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (2 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 2),
        exampleNetwork.finCap e = 0
    rw [s1, s2, s3]
    simp only [Finset.sum_singleton, exampleNetwork_finCap]
    norm_num
  · have s1 : Finset.univ.filter (fun v ↦ compId1 v = (3 : Fin 4)) = {7, 8} := by decide
    have s2 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (3 : Fin 4) ∧ compId1 (exampleTgt e) = 3) = {13} := by
      decide
    have s3 : ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (3 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 3) = ∅ := by
      decide
    change (∑ i ∈ Finset.univ.filter (fun v ↦ compId1 v = (3 : Fin 4)),
        exampleNetwork.supply i) +
      (∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) ≠ (3 : Fin 4) ∧ compId1 (exampleTgt e) = 3),
        exampleNetwork.finCap e) -
      ∑ e ∈ ({5, 13} : Finset (Fin 24)).filter
        (fun e ↦ compId1 (exampleSrc e) = (3 : Fin 4) ∧ compId1 (exampleTgt e) ≠ 3),
        exampleNetwork.finCap e = -4
    rw [s1, s2, s3]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton, Finset.sum_empty, sub_zero, exampleNetwork_finCap]
    norm_num

/-- The `7 × 7` basis matrix `basis1.basisDMatrix (basis1Comp 3)` matches `basis1PaperD`, the net
requirement vector equals `[10, -6, 0 | 1, 2, 1/2, 15/2]`, and `(x₁, s₁)` solves `D x̃ = b̃`. -/
theorem basis1_D_submatrix_eq :
    (basis1.basisDMatrix (basis1Comp 3)).submatrix basis1RowIdx basis1ColIdx = basis1PaperD ∧
      (basis1.netReqVec (basis1Comp 3) ∘ basis1RowIdx) = ![10, -6, 0, 1, 2, 1 / 2, 15 / 2] ∧
      (basis1.basisDMatrix (basis1Comp 3)) *ᵥ (basis1.basicInterdepVec x₁ s₁) =
        basis1.netReqVec (basis1Comp 3) := by
  refine ⟨?_, ?_, basis1.mulVec_basicInterdepVec_eq_netReqVec (basis1Comp 3)
    x₁_isLidBFeasible.1 ((exampleNetwork.isLidBFeasible_iff x₁ s₁).mp x₁_isLidBFeasible.2.1).1⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, basis1RowIdx, basis1ColIdx, basis1PaperD,
        basis1.basisDMatrix_apply₁₁, basis1.basisDMatrix_apply₁₂,
        basis1.basisDMatrix_apply₂₁, basis1.basisDMatrix_apply₂₂,
        basis1_treeDelta, exampleNetwork.linkingMatrix_apply] <;>
      norm_num [compId1]
  · ext i
    fin_cases i
    · simpa [basis1RowIdx, basis1.netReqVec_inl] using basis1_treeNetReq 0
    · simpa [basis1RowIdx, basis1.netReqVec_inl] using basis1_treeNetReq 1
    · simpa [basis1RowIdx, basis1.netReqVec_inl] using basis1_treeNetReq 2
    · classical
      simp only [Function.comp_apply, basis1RowIdx, basis1.netReqVec_inr,
        basis1.interdepNetReq_apply, basis1_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis1RowIdx, basis1.netReqVec_inr,
        basis1.interdepNetReq_apply, basis1_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis1RowIdx, basis1.netReqVec_inr,
        basis1.interdepNetReq_apply, basis1_sets.2.2.2]
      norm_num [exampleNetwork_finCap]
    · classical
      simp only [Function.comp_apply, basis1RowIdx, basis1.netReqVec_inr,
        basis1.interdepNetReq_apply, basis1_sets.2.2.2, exampleNetwork_finCap]
      norm_num

/-- Initial tree node potentials `[0, 0, -1/2, -8, 0, -1, 4, 0, -4, -3/2, 0]`. -/
noncomputable def π₁_V : Fin 11 → ℝ :=
  ![0, 0, -1 / 2, -8, 0, -1, 4, 0, -4, -3 / 2, 0]

/-- Dual potential correction vector `σ₁` assigning `[13, -2, -5/2]` to `(T₁, T₂, T₃)` and
`[0, 0, -10, 0]` to the four interdependencies. -/
noncomputable def σ₁ : (basis1.otherComponents (basis1Comp 3) ⊕ Fin 4) → ℝ
  | .inl C =>
      match compId1 (Classical.choose C.1.property.nonempty) with
      | 0 => 13 | 1 => -2 | 2 => -5 / 2 | 3 => 0
  | .inr 2 => -10
  | .inr _ => 0

/-- Corrected node potentials `[13, -2, -5/2, 5, -5/2, -3, 2, 0, -4, -7/2, -2]`. -/
noncomputable def π₁_tilde_V : Fin 11 → ℝ :=
  ![13, -2, -5 / 2, 5, -5 / 2, -3, 2, 0, -4, -7 / 2, -2]

/-- Corrected interdependence potentials `[0, 0, -10, 0]`. -/
noncomputable def π₁_tilde_I : Fin 4 → ℝ := ![0, 0, -10, 0]

private lemma σ₁_inl (j : Fin 4) (hj : basis1Comp j ∈ basis1.otherComponents (basis1Comp 3)) :
    σ₁ (.inl ⟨basis1Comp j, hj⟩) = match j with | 0 => 13 | 1 => -2 | 2 => -5 / 2 | 3 => 0 := by
  have hmem : Classical.choose (basis1Comp j).property.nonempty ∈ V((basis1Comp j).1) :=
    Classical.choose_spec (basis1Comp j).property.nonempty
  have hcid : compId1 (Classical.choose (basis1Comp j).property.nonempty) = j :=
    (basis1Comp_mem_iff j _).mp hmem
  simp only [σ₁]
  fin_cases j <;> rw [hcid]

/-- Verification of Iteration 1 potential calculation, `Dᵀ σ₁ = c^π`, corrected potentials
`(π₁_tilde_V, π₁_tilde_I)`, zero reduced cost on all `14` basic variables, and negative reduced cost
`-7/2` on entering arc `(1, 5)` (`Sum.inl 2 ∈ basis1.L`). -/
theorem basis1_correctedPotentials :
    (∀ e ∈ basis1.basicIndepArcs, exampleNetwork.reducedCost π₁_V 0 (.inl e) = 0) ∧
      (basis1.basicInterdepReducedCost π₁_V 0 ∘ basis1ColIdx) =
        ![13, 21 / 2, 5, -1 / 2, 0, 0, 0] ∧
      (basis1.basisDMatrix (basis1Comp 3))ᵀ *ᵥ σ₁ = basis1.basicInterdepReducedCost π₁_V 0 ∧
      basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ = π₁_tilde_V ∧
      basis1.correctedInterdepPotential 0 σ₁ = π₁_tilde_I ∧
      (∀ v ∈ basis1.B, exampleNetwork.reducedCost π₁_tilde_V π₁_tilde_I v = 0) ∧
      Sum.inl 2 ∈ basis1.L ∧
      exampleNetwork.reducedCost π₁_tilde_V π₁_tilde_I (.inl 2) = -7 / 2 := by
  classical
  have hindep : ∀ e ∈ basis1.basicIndepArcs, exampleNetwork.reducedCost π₁_V 0 (.inl e) = 0 := by
    intro e he; rw [basis1_sets.1] at he
    fin_cases e <;> simp at he <;>
      norm_num [exampleNetwork_reducedCost_inl, π₁_V]
  have hother : basis1.otherComponents (basis1Comp 3) =
      {basis1Comp 0, basis1Comp 1, basis1Comp 2} := by
    ext C
    rw [basis1.mem_otherComponents]
    obtain ⟨v, rfl⟩ := exampleNetwork.connectedComponentOf_surjective basis1.basicIndepArcs C
    have hvc : (exampleNetwork.arcSubgraph basis1.basicIndepArcs).connectedComponentOf v
        (Set.mem_univ v) = basis1Comp (compId1 v) :=
      (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr
        ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mp
          ((basis1Comp_mem_iff (compId1 v) v).mpr rfl)).symm
    change (exampleNetwork.arcSubgraph basis1.basicIndepArcs).connectedComponentOf v
        (Set.mem_univ v) ≠ basis1Comp 3 ↔
      (exampleNetwork.arcSubgraph basis1.basicIndepArcs).connectedComponentOf v
        (Set.mem_univ v) ∈ ({basis1Comp 0, basis1Comp 1, basis1Comp 2} : Finset _)
    rw [hvc]
    constructor
    · intro hne
      have hj : compId1 v ≠ 3 := fun h3 ↦ hne (congrArg basis1Comp h3)
      fin_cases v <;> simp [compId1] at hj ⊢
    · intro hm h3
      rcases Finset.mem_insert.mp hm with h0 | hm1
      · exact absurd (basis1Comp_inj (h3.symm.trans h0)) (by decide)
      · rcases Finset.mem_insert.mp hm1 with h1 | h2
        · exact absurd (basis1Comp_inj (h3.symm.trans h1)) (by decide)
        · exact absurd (basis1Comp_inj (h3.symm.trans (Finset.mem_singleton.mp h2))) (by decide)
  have hDσ : (basis1.basisDMatrix (basis1Comp 3))ᵀ *ᵥ σ₁ =
      basis1.basicInterdepReducedCost π₁_V 0 := by
    ext (⟨e, he⟩ | ⟨s, hs⟩)
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        basis1.basisDMatrix_apply₁₁, basis1.basisDMatrix_apply₂₁,
        basis1.basicInterdepReducedCost_inl]
      have h01 : basis1Comp 0 ≠ basis1Comp 1 := fun h ↦ absurd (basis1Comp_inj h) (by decide)
      have h02 : basis1Comp 0 ≠ basis1Comp 2 := fun h ↦ absurd (basis1Comp_inj h) (by decide)
      have h12 : basis1Comp 1 ≠ basis1Comp 2 := fun h ↦ absurd (basis1Comp_inj h) (by decide)
      have hm0 : basis1Comp 0 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
      have hm1 : basis1Comp 1 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
      have hm2 : basis1Comp 2 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
      have hcoe : (∑ C : basis1.otherComponents (basis1Comp 3),
          exampleNetwork.treeDelta basis1.basicIndepArcs C.1 e * σ₁ (.inl C)) =
          ∑ C ∈ basis1.otherComponents (basis1Comp 3),
            exampleNetwork.treeDelta basis1.basicIndepArcs C e *
              if h : C ∈ basis1.otherComponents (basis1Comp 3) then σ₁ (.inl ⟨C, h⟩) else 0 := by
        rw [← Finset.sum_coe_sort (basis1.otherComponents (basis1Comp 3))]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        simp [C.2]
      have hlink_sum : (∑ t : Fin 4, exampleNetwork.linkingMatrix t e * σ₁ (.inr t)) =
          ((fun t ↦ σ₁ (.inr t)) ᵥ* exampleNetwork.linkingMatrix) e := by
        simp only [Matrix.vecMul, dotProduct, mul_comm]
      change (∑ C : basis1.otherComponents (basis1Comp 3),
          exampleNetwork.treeDelta basis1.basicIndepArcs C.1 e * σ₁ (.inl C)) +
        ∑ t : Fin 4, exampleNetwork.linkingMatrix t e * σ₁ (.inr t) = _
      rw [hcoe, hlink_sum, exampleNetwork_vecMul_linkingMatrix]
      nth_rw 1 [hother]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      simp only [hm0, hm1, hm2, ↓reduceDIte, σ₁_inl, Fin.isValue]
      have he4 := basis1_sets.2.1 ▸ he
      fin_cases e <;> simp at he4 <;>
        norm_num [basis1_treeDelta, compId1, σ₁, exampleNetwork_reducedCost_inl, π₁_V]
    · rw [basis1.basisDMatrix_transpose_mulVec_inr, basis1.basicInterdepReducedCost_inr,
        exampleNetwork.reducedCost_inr]
      have hs3 := basis1_sets.2.2.1 ▸ hs
      fin_cases s <;> simp at hs3 <;> norm_num [σ₁]
  have hcorrV : basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ = π₁_tilde_V := by
    ext v
    have hm0 : basis1Comp 0 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
    have hm1 : basis1Comp 1 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
    have hm2 : basis1Comp 2 ∈ basis1.otherComponents (basis1Comp 3) := hother ▸ by simp
    fin_cases v
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 0 = π₁_tilde_V 0
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 0, hm0⟩
        ((basis1Comp_mem_iff 0 0).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 1 = π₁_tilde_V 1
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 1).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 2 = π₁_tilde_V 2
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 2).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 3 = π₁_tilde_V 3
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 0, hm0⟩
        ((basis1Comp_mem_iff 0 3).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 4 = π₁_tilde_V 4
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 2, hm2⟩
        ((basis1Comp_mem_iff 2 4).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 5 = π₁_tilde_V 5
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 5).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 6 = π₁_tilde_V 6
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 6).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 7 = π₁_tilde_V 7
      rw [basis1.correctedNodePotential_of_mem_omitted _ _ _ ((basis1Comp_mem_iff 3 7).mpr rfl)]
      norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 8 = π₁_tilde_V 8
      rw [basis1.correctedNodePotential_of_mem_omitted _ _ _ ((basis1Comp_mem_iff 3 8).mpr rfl)]
      norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 9 = π₁_tilde_V 9
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 9).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
    · change basis1.correctedNodePotential (basis1Comp 3) π₁_V σ₁ 10 = π₁_tilde_V 10
      rw [basis1.correctedNodePotential_of_mem_otherComponents _ _ _ ⟨basis1Comp 1, hm1⟩
        ((basis1Comp_mem_iff 1 10).mpr rfl), σ₁_inl]; norm_num [π₁_V, π₁_tilde_V]
  have hcorrI : basis1.correctedInterdepPotential 0 σ₁ = π₁_tilde_I := by
    ext t; fin_cases t <;> simp [σ₁, π₁_tilde_I]
  refine ⟨hindep, ?_, hDσ, hcorrV, hcorrI, ?_, by decide, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [basis1ColIdx, exampleNetwork_reducedCost_inl, exampleNetwork.reducedCost_inr, π₁_V]
  · rw [← hcorrV, ← hcorrI]
    exact basis1.reducedCost_correctedPotential_eq_zero_of_mulVec_eq (basis1Comp 3) hindep hDσ
  · norm_num [exampleNetwork_reducedCost_inl, π₁_tilde_V, π₁_tilde_I]

/-- Primal ray `x₁_ray θ` in Iteration 1 as entering arc `(1, 5)` (`2`) increases by `θ`:
`x_{(1,5)} = θ`, `x_{(1,2)} = 6 - θ`, `x_{(3,5)} = 11/2 - θ`, `x_{(2,6)} = 6 - θ`, and
`x_{(3,6)} = 1/2 + θ`. -/
noncomputable def x₁_ray (θ : ℝ) : Fin 24 → ℝ :=
  ![6 - θ, 8, θ, 0, 0, 15, 6 - θ, 11 / 2 - θ, 1 / 2 + θ, 0, 0, 4, 0, 15, 11 / 2, 0, 0, 13 / 2,
    0, 0, 0, 1, 0, 0]

/-- Primal basic arc flows `x₂` after the Iteration 1 pivot (`θ* = 11 / 2`). -/
@[expose]
noncomputable def x₂ : Fin 24 → ℝ :=
  ![1 / 2, 8, 11 / 2, 0, 0, 15, 1 / 2, 0, 6, 0, 0, 4, 0, 15, 11 / 2, 0, 0, 13 / 2, 0, 0, 0, 1,
    0, 0]

/-- Slack vector `s₂ = [3, 2, 0, 2]` after Iteration 1. -/
@[expose]
noncomputable def s₂ : Fin 4 → ℝ := s₁
theorem s₂_def : s₂ = ![3, 2, 0, 2] := rfl
@[simp] theorem s₂_apply (t : Fin 4) : s₂ t = ![3, 2, 0, 2] t := rfl

/-- Primal basic arc flows `x₂` after the Iteration 1 pivot (`θ* = 11 / 2`). -/
theorem x₂_def :
    x₂ = ![1 / 2, 8, 11 / 2, 0, 0, 15, 1 / 2, 0, 6, 0, 0, 4, 0, 15, 11 / 2, 0, 0, 13 / 2, 0, 0, 0,
      1, 0, 0] := rfl
@[simp] theorem x₂_apply (e : Fin 24) :
    x₂ e = ![1 / 2, 8, 11 / 2, 0, 0, 15, 1 / 2, 0, 6, 0, 0, 4, 0, 15, 11 / 2, 0, 0, 13 / 2, 0, 0,
      0, 1, 0, 0] e := rfl

private lemma x₁_ray_flow_eq (θ : ℝ) :
    exampleNetwork.incMatrix *ᵥ x₁_ray θ = exampleNetwork.supply := by
  ext i
  fin_cases i
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 0 = exampleNetwork.supply 0
    rw [exampleNetwork_incMatrix_mulVec_0]; simp [x₁_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 1 = exampleNetwork.supply 1
    rw [exampleNetwork_incMatrix_mulVec_1]; simp [x₁_ray]
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 2 = exampleNetwork.supply 2
    rw [exampleNetwork_incMatrix_mulVec_2]; simp [x₁_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 3 = exampleNetwork.supply 3
    rw [exampleNetwork_incMatrix_mulVec_3]; simp [x₁_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 4 = exampleNetwork.supply 4
    rw [exampleNetwork_incMatrix_mulVec_4]; simp [x₁_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 5 = exampleNetwork.supply 5
    rw [exampleNetwork_incMatrix_mulVec_5]; simp [x₁_ray]; norm_num
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 6 = exampleNetwork.supply 6
    rw [exampleNetwork_incMatrix_mulVec_6]; simp [x₁_ray]
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 7 = exampleNetwork.supply 7
    rw [exampleNetwork_incMatrix_mulVec_7]; simp [x₁_ray]; norm_num
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 8 = exampleNetwork.supply 8
    rw [exampleNetwork_incMatrix_mulVec_8]; simp [x₁_ray]; ring
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 9 = exampleNetwork.supply 9
    rw [exampleNetwork_incMatrix_mulVec_9]; simp [x₁_ray]; norm_num
  · change (exampleNetwork.incMatrix *ᵥ x₁_ray θ) 10 = exampleNetwork.supply 10
    rw [exampleNetwork_incMatrix_mulVec_10]; simp [x₁_ray]

/-- Exact verification of the Iteration 1 simplex ray: perturbed `D` system
`[10 - θ, -6, θ, 1, 2, 1/2, 15/2]`, equality feasibility for all `θ : ℝ`, exact feasibility
interval `0 ≤ θ ≤ 11 / 2` blocked by `x_{(3,5)} = 0` (`x₁_ray (11 / 2) 7 = 0`), objective
decrease `obj x₁ - (7 / 2) * θ`, and endpoint `x₁_ray (11 / 2) = x₂`. -/
theorem x₁_ray_isLidBFeasible_iff (θ : ℝ) :
    ((basis1.basisDMatrix (basis1Comp 3) *ᵥ basis1.basicInterdepVec (x₁_ray θ) s₁) ∘
        basis1RowIdx = ![10 - θ, -6, θ, 1, 2, 1 / 2, 15 / 2]) ∧
      exampleNetwork.constraintMatrix *ᵥ Sum.elim (x₁_ray θ) s₁ = exampleNetwork.rhs ∧
      (exampleNetwork.IsLidBFeasible (x₁_ray θ) s₁ ↔ 0 ≤ θ ∧ θ ≤ 11 / 2) ∧
      exampleNetwork.obj (x₁_ray θ) = exampleNetwork.obj x₁ - (7 / 2) * θ ∧
      x₁_ray (11 / 2) 7 = 0 ∧ x₁_ray (11 / 2) = x₂ := by
  have hAx : exampleNetwork.constraintMatrix *ᵥ Sum.elim (x₁_ray θ) s₁ = exampleNetwork.rhs := by
    rw [exampleNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff, exampleNetwork_linking_iff]
    refine ⟨x₁_ray_flow_eq θ, ?_⟩
    norm_num [x₁_ray, s₁]
  refine ⟨?_, hAx, ?_, ?_, by norm_num [x₁_ray], ?_⟩
  · ext i
    have hcols : (Finset.univ : Finset (basis1.basicInterdepArcs ⊕ basis1.basicSlacks)) =
        Finset.univ.image basis1ColIdx := by
      ext (⟨e, he⟩ | ⟨s, hs⟩) <;> simp only [Finset.mem_univ, true_iff]
      · have he4 := basis1_sets.2.1 ▸ he
        fin_cases e <;> simp at he4
        · exact Finset.mem_image.mpr ⟨(2 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(1 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(0 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(3 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
      · have hs3 := basis1_sets.2.2.1 ▸ hs
        fin_cases s <;> simp at hs3
        · exact Finset.mem_image.mpr ⟨(4 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(5 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
        · exact Finset.mem_image.mpr ⟨(6 : Fin 7), Finset.mem_univ _, by simp [basis1ColIdx]⟩
    have hinj : Function.Injective basis1ColIdx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [basis1ColIdx] at hab ⊢
    change ∑ c, basis1.basisDMatrix (basis1Comp 3) (basis1RowIdx i) c *
      basis1.basicInterdepVec (x₁_ray θ) s₁ c = _
    rw [hcols, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    have hmat := basis1_D_submatrix_eq.1
    have hentry (k : Fin 7) : basis1.basisDMatrix (basis1Comp 3) (basis1RowIdx i) (basis1ColIdx k) =
        basis1PaperD i k := congrFun (congrFun hmat i) k
    simp_rw [hentry]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
    have hvec (k : Fin 7) : basis1.basicInterdepVec (x₁_ray θ) s₁ (basis1ColIdx k) =
        ![4, 11 / 2 - θ, 6 - θ, 11 / 2, 3, 2, 2] k := by
      fin_cases k <;> simp [basis1ColIdx, x₁_ray, s₁]
    simp_rw [hvec]
    fin_cases i
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num; ring
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num; ring
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
    · simp only [basis1PaperD, Matrix.of_apply, Matrix.cons_val, Fin.isValue]; norm_num
  · rw [exampleNetwork.isLidBFeasible_iff]
    constructor
    · rintro ⟨_, hbds, _⟩
      exact ⟨(hbds 2).1, by have h7 := (hbds 7).1; dsimp [x₁_ray] at h7; linarith⟩
    · rintro ⟨h0, h11⟩
      refine ⟨hAx, fun e ↦ ?_, fun t ↦ by fin_cases t <;> norm_num [s₁]⟩
      fin_cases e <;> refine ⟨by dsimp [x₁_ray]; linarith, WithTop.coe_le_coe.mpr ?_⟩ <;>
        (dsimp [x₁_ray]; linarith)
  · rw [exampleNetwork_obj_eq, exampleNetwork_obj_eq]
    simp only [x₁_ray, x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · ext e; fin_cases e <;> norm_num [x₁_ray, x₂]

end Papers.arxiv_2102_05248
