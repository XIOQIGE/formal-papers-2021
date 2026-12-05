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

public import Papers.arxiv_2102_05248.BasicValues
public import Papers.arxiv_2102_05248.ReducedCosts

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Appendix D Numerical Example Network (`m = 11`, `n = 24`, `p = 4`)

Network definition, standing assumptions verification, and shared incidence/linking/basis-rank
helpers for the worked numerical example in Appendix D of Hemanshu Kaul and Adam Rumpf, *A Linear
Input Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2` (*European Journal of
Operational Research* 302(2):781–797, 2022), formalized under standard Lean axioms.

## Main declarations

- `exampleSrc`, `exampleTgt`, `exampleSupply`, `exampleCost`, `exampleParent`, `exampleChild`,
  `exampleNetwork`, `exampleIndepTreeArcs`, `exampleNetwork_standing_assumptions`.
- Shared example helpers: `exampleNetwork_finCap`, `exampleNetwork_isIndepArc_iff`,
  `exampleNetwork_obj_eq`, `exampleNetwork_incMatrix_mulVec_0`–`10`,
  `exampleNetwork_incMatrix_eq_tuple`, `exampleNetwork_linking_iff`,
  `exampleNetwork_vecMul_linkingMatrix`, `exampleNetwork_reducedCost_inl`, `arc_reachable`,
  `mem_component_iff_of_compId`, `isValidBasis_of_example_superset`.

## Source correspondence

- `app_example.tex` (`\label{app:byhand}`, Figure `\ref{fig:exbase}`, lines 4–23):
  `exampleNetwork`, `exampleNetwork_standing_assumptions`.

## Formalization notes

None in this module (the Iteration 3 potential erratum on `app_example.tex`, line 199 is
formalized in `Papers.«arxiv-2102.05248».NumericalExample` and `README.md#formalization-notes`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

open LidNetwork LidNetwork.BasisPartition

/-! ### 1. Example Network Carrier and Shared Structural Helpers -/

/-- Source endpoint of each of the `24` arcs (`0`-indexed vertices `0..10` for paper nodes
`1..11`). -/
@[expose]
def exampleSrc : Fin 24 → Fin 11 :=
  ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10]
theorem exampleSrc_def :
    exampleSrc = ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] := rfl
@[simp] theorem exampleSrc_apply (e : Fin 24) :
    exampleSrc e =
      ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] e := rfl

/-- Target endpoint of each of the `24` arcs (`0`-indexed vertices `0..10` for paper nodes
`1..11`). -/
@[expose]
def exampleTgt : Fin 24 → Fin 11 :=
  ![1, 3, 4, 2, 3, 4, 5, 4, 5, 6, 4, 7, 7, 8, 9, 10, 4, 9, 10, 5, 10, 8, 8, 9]
theorem exampleTgt_def :
    exampleTgt = ![1, 3, 4, 2, 3, 4, 5, 4, 5, 6, 4, 7, 7, 8, 9, 10, 4, 9, 10, 5, 10, 8, 8, 9] := rfl
@[simp] theorem exampleTgt_apply (e : Fin 24) :
    exampleTgt e =
      ![1, 3, 4, 2, 3, 4, 5, 4, 5, 6, 4, 7, 7, 8, 9, 10, 4, 9, 10, 5, 10, 8, 8, 9] e := rfl

/-- Node supply vector `[14, 15, 6, -4, 0, 0, 0, -3, -16, -12, 0]` on `Fin 11`. -/
@[expose]
noncomputable def exampleSupply : Fin 11 → ℝ :=
  ![14, 15, 6, -4, 0, 0, 0, -3, -16, -12, 0]
theorem exampleSupply_def :
    exampleSupply = ![14, 15, 6, -4, 0, 0, 0, -3, -16, -12, 0] := rfl
@[simp] theorem exampleSupply_apply (i : Fin 11) :
    exampleSupply i = ![14, 15, 6, -4, 0, 0, 0, -3, -16, -12, 0] i := rfl

/-- Unit flow cost on each of the `24` arcs. -/
@[expose]
noncomputable def exampleCost : Fin 24 → ℝ :=
  ![5, 8, 12, 1 / 2, 1 / 2, 1 / 2, 1, 10, 1 / 2, 3, 8, 5, 1, 1, 1, 3, 3, 1 / 2, 1 / 2, 5, 4, 4,
    2, 6]
theorem exampleCost_def :
    exampleCost =
      ![5, 8, 12, 1 / 2, 1 / 2, 1 / 2, 1, 10, 1 / 2, 3, 8, 5, 1, 1, 1, 3, 3, 1 / 2, 1 / 2, 5, 4, 4,
        2, 6] := rfl
@[simp] theorem exampleCost_apply (e : Fin 24) :
    exampleCost e =
      ![5, 8, 12, 1 / 2, 1 / 2, 1 / 2, 1, 10, 1 / 2, 3, 8, 5, 1, 1, 1, 3, 3, 1 / 2, 1 / 2, 5, 4, 4,
        2, 6] e := rfl

/-- Parent arc of each interdependence (`Fin 4 → Fin 24`). -/
@[expose]
def exampleParent : Fin 4 → Fin 24 := ![11, 9, 7, 13]
theorem exampleParent_def : exampleParent = ![11, 9, 7, 13] := rfl
@[simp] theorem exampleParent_apply (t : Fin 4) : exampleParent t = ![11, 9, 7, 13] t := rfl

/-- Child arc of each interdependence (`Fin 4 → Fin 24`). -/
@[expose]
def exampleChild : Fin 4 → Fin 24 := ![23, 15, 0, 14]
theorem exampleChild_def : exampleChild = ![23, 15, 0, 14] := rfl
@[simp] theorem exampleChild_apply (t : Fin 4) : exampleChild t = ![23, 15, 0, 14] t := rfl

/-- The `11`-node, `24`-arc, `4`-interdependence directed network with uniform capacity `15`. -/
@[expose]
noncomputable def exampleNetwork : LidNetwork (Fin 11) (Fin 24) (Fin 4) where
  graph := { src := exampleSrc, tgt := exampleTgt }
  supply := exampleSupply
  sum_supply_eq_zero := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, exampleSupply]
    norm_num
  cost := exampleCost
  cap := fun _ ↦ (15 : ℝ)
  cap_nonneg := fun _ ↦ WithTop.coe_le_coe.mpr (by norm_num)
  parent := exampleParent
  child := exampleChild
  parent_injective := by rw [exampleParent_def]; decide
  child_injective := by rw [exampleChild_def]; decide
  parent_ne_child := by rw [exampleParent_def, exampleChild_def]; decide
  alpha := ![1 / 2, 1 / 2, 1, 1 / 2]
  beta := ![1, 2, 1 / 2, 0]
  bound_nonneg := fun t x hx _ ↦ by fin_cases t <;> dsimp only <;> norm_num <;> linarith

@[simp] theorem exampleNetwork_supply (i : Fin 11) :
    exampleNetwork.supply i = exampleSupply i := rfl
@[simp] theorem exampleNetwork_cost (e : Fin 24) : exampleNetwork.cost e = exampleCost e := rfl
@[simp] theorem exampleNetwork_parent (t : Fin 4) :
    exampleNetwork.parent t = exampleParent t := rfl
@[simp] theorem exampleNetwork_child (t : Fin 4) : exampleNetwork.child t = exampleChild t := rfl
@[simp] theorem exampleNetwork_alpha (t : Fin 4) :
    exampleNetwork.alpha t = ![1 / 2, 1 / 2, 1, 1 / 2] t := rfl
@[simp] theorem exampleNetwork_beta (t : Fin 4) :
    exampleNetwork.beta t = ![1, 2, 1 / 2, 0] t := rfl
@[simp] theorem exampleNetwork_cap (e : Fin 24) : exampleNetwork.cap e = (15 : ℝ) := rfl
@[simp] theorem exampleNetwork_src (e : Fin 24) : exampleNetwork.graph.src e = exampleSrc e := rfl
@[simp] theorem exampleNetwork_tgt (e : Fin 24) : exampleNetwork.graph.tgt e = exampleTgt e := rfl

/-- Uniform finite capacity `15` on every arc of `exampleNetwork`. -/
theorem exampleNetwork_finCap (e : Fin 24) : exampleNetwork.finCap e = 15 :=
  exampleNetwork.finCap_of_cap_eq_coe rfl

/-- Characterization of the `16` independent arcs of `exampleNetwork`. -/
theorem exampleNetwork_isIndepArc_iff (e : Fin 24) :
    exampleNetwork.IsIndepArc e ↔
      e ∉ ({0, 7, 9, 11, 13, 14, 15, 23} : Finset (Fin 24)) := by
  rw [LidNetwork.isIndepArc_iff, LidNetwork.isInterdepArc_iff,
    LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
  change (¬((∃ t, exampleParent t = e) ∨ (∃ t, exampleChild t = e))) ↔ _
  fin_cases e <;> decide

/-- Explicit linear objective formula on `exampleNetwork`. -/
theorem exampleNetwork_obj_eq (x : Fin 24 → ℝ) :
    exampleNetwork.obj x =
      5 * x 0 + 8 * x 1 + 12 * x 2 + (1 / 2) * x 3 + (1 / 2) * x 4 + (1 / 2) * x 5 + x 6 +
        10 * x 7 + (1 / 2) * x 8 + 3 * x 9 + 8 * x 10 + 5 * x 11 + x 12 + x 13 + x 14 +
        3 * x 15 + 3 * x 16 + (1 / 2) * x 17 + (1 / 2) * x 18 + 5 * x 19 + 4 * x 20 +
        4 * x 21 + 2 * x 22 + 6 * x 23 := by
  rw [exampleNetwork.obj_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, exampleNetwork, exampleCost]
  norm_num; ring

/-- Net outflow formula at node `0` (paper node `1`). -/
theorem exampleNetwork_incMatrix_mulVec_0 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 0 = x 0 + x 1 + x 2 := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 0) = {0, 1, 2} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 0) = ∅ := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `1` (paper node `2`). -/
theorem exampleNetwork_incMatrix_mulVec_1 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 1 = (x 3 + x 4 + x 5 + x 6) - x 0 := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 1) =
      {3, 4, 5, 6} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 1) = {0} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `2` (paper node `3`). -/
theorem exampleNetwork_incMatrix_mulVec_2 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 2 = (x 7 + x 8 + x 9) - x 3 := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 2) = {7, 8, 9} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 2) = {3} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `3` (paper node `4`). -/
theorem exampleNetwork_incMatrix_mulVec_3 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 3 = (x 10 + x 11) - (x 1 + x 4) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 3) = {10, 11} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 3) = {1, 4} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]

/-- Net outflow formula at node `4` (paper node `5`). -/
theorem exampleNetwork_incMatrix_mulVec_4 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 4 =
      (x 12 + x 13 + x 14 + x 15) - (x 2 + x 5 + x 7 + x 10 + x 16) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 4) =
      {12, 13, 14, 15} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 4) =
      {2, 5, 7, 10, 16} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `5` (paper node `6`). -/
theorem exampleNetwork_incMatrix_mulVec_5 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 5 = (x 16 + x 17 + x 18) - (x 6 + x 8 + x 19) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 5) =
      {16, 17, 18} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 5) =
      {6, 8, 19} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `6` (paper node `7`). -/
theorem exampleNetwork_incMatrix_mulVec_6 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 6 = (x 19 + x 20) - x 9 := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 6) = {19, 20} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 6) = {9} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]

/-- Net outflow formula at node `7` (paper node `8`). -/
theorem exampleNetwork_incMatrix_mulVec_7 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 7 = x 21 - (x 11 + x 12) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 7) = {21} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 7) = {11, 12} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]

/-- Net outflow formula at node `8` (paper node `9`). -/
theorem exampleNetwork_incMatrix_mulVec_8 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 8 = -(x 13 + x 21 + x 22) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 8) = ∅ := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 8) =
      {13, 21, 22} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `9` (paper node `10`). -/
theorem exampleNetwork_incMatrix_mulVec_9 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 9 = x 22 - (x 14 + x 17 + x 23) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 9) = {22} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 9) =
      {14, 17, 23} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Net outflow formula at node `10` (paper node `11`). -/
theorem exampleNetwork_incMatrix_mulVec_10 (x : Fin 24 → ℝ) :
    (exampleNetwork.incMatrix *ᵥ x) 10 = x 23 - (x 15 + x 18 + x 20) := by
  rw [exampleNetwork.incMatrix_mulVec_apply]
  have hs : Finset.univ.filter (fun e ↦ exampleNetwork.graph.src e = 10) = {23} := by decide
  have ht : Finset.univ.filter (fun e ↦ exampleNetwork.graph.tgt e = 10) =
      {15, 18, 20} := by decide
  rw [hs, ht]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

/-- Tuple expansion of homogeneous flow conservation `exampleNetwork.incMatrix *ᵥ x = 0`. -/
theorem exampleNetwork_incMatrix_eq_tuple {x : Fin 24 → ℝ}
    (hflow : ∀ i : Fin 11, (exampleNetwork.incMatrix *ᵥ x) i = 0) :
    x 0 + x 1 + x 2 = 0 ∧
      (x 3 + x 4 + x 5 + x 6) - x 0 = 0 ∧
      (x 7 + x 8 + x 9) - x 3 = 0 ∧
      (x 10 + x 11) - (x 1 + x 4) = 0 ∧
      (x 12 + x 13 + x 14 + x 15) - (x 2 + x 5 + x 7 + x 10 + x 16) = 0 ∧
      (x 16 + x 17 + x 18) - (x 6 + x 8 + x 19) = 0 ∧
      (x 19 + x 20) - x 9 = 0 ∧
      x 21 - (x 11 + x 12) = 0 ∧
      -(x 13 + x 21 + x 22) = 0 ∧
      x 22 - (x 14 + x 17 + x 23) = 0 ∧
      x 23 - (x 15 + x 18 + x 20) = 0 :=
  ⟨(exampleNetwork_incMatrix_mulVec_0 x).symm.trans (hflow 0),
   (exampleNetwork_incMatrix_mulVec_1 x).symm.trans (hflow 1),
   (exampleNetwork_incMatrix_mulVec_2 x).symm.trans (hflow 2),
   (exampleNetwork_incMatrix_mulVec_3 x).symm.trans (hflow 3),
   (exampleNetwork_incMatrix_mulVec_4 x).symm.trans (hflow 4),
   (exampleNetwork_incMatrix_mulVec_5 x).symm.trans (hflow 5),
   (exampleNetwork_incMatrix_mulVec_6 x).symm.trans (hflow 6),
   (exampleNetwork_incMatrix_mulVec_7 x).symm.trans (hflow 7),
   (exampleNetwork_incMatrix_mulVec_8 x).symm.trans (hflow 8),
   (exampleNetwork_incMatrix_mulVec_9 x).symm.trans (hflow 9),
   (exampleNetwork_incMatrix_mulVec_10 x).symm.trans (hflow 10)⟩

/-- Componentwise expansion of the four linking equations on `exampleNetwork`. -/
theorem exampleNetwork_linking_iff (x : Fin 24 → ℝ) (s : Fin 4 → ℝ) :
    (∀ t : Fin 4, x (exampleNetwork.child t) -
        exampleNetwork.alpha t * x (exampleNetwork.parent t) + s t = exampleNetwork.beta t) ↔
      (x 23 - (1 / 2) * x 11 + s 0 = 1 ∧ x 15 - (1 / 2) * x 9 + s 1 = 2 ∧
        x 0 - x 7 + s 2 = 1 / 2 ∧ x 14 - (1 / 2) * x 13 + s 3 = 0) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [exampleNetwork, exampleParent, exampleChild, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ t
    fin_cases t <;> simp only [exampleNetwork, exampleParent, exampleChild, Fin.isValue] <;>
      norm_num <;> linarith

private lemma exampleNetwork_homog_linking_iff (x : Fin 24 → ℝ) (s : Fin 4 → ℝ) :
    (∀ t : Fin 4, x (exampleNetwork.child t) -
        exampleNetwork.alpha t * x (exampleNetwork.parent t) + s t = 0) ↔
      (x 23 - (1 / 2) * x 11 + s 0 = 0 ∧ x 15 - (1 / 2) * x 9 + s 1 = 0 ∧
        x 0 - x 7 + s 2 = 0 ∧ x 14 - (1 / 2) * x 13 + s 3 = 0) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [exampleNetwork, exampleParent, exampleChild, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ t
    fin_cases t <;> simp only [exampleNetwork, exampleParent, exampleChild, Fin.isValue] <;>
      norm_num <;> linarith

/-- Explicit evaluation of `(π_I ᵥ* exampleNetwork.linkingMatrix) e`. -/
theorem exampleNetwork_vecMul_linkingMatrix (π_I : Fin 4 → ℝ) (e : Fin 24) :
    (π_I ᵥ* exampleNetwork.linkingMatrix) e =
      match e with
      | 0 => π_I 2 | 7 => -π_I 2 | 9 => -(1 / 2) * π_I 1 | 11 => -(1 / 2) * π_I 0
      | 13 => -(1 / 2) * π_I 3 | 14 => π_I 3 | 15 => π_I 1 | 23 => π_I 0 | _ => 0 := by
  have hp0 := exampleNetwork.vecMul_linkingMatrix_parent π_I 0
  have hp1 := exampleNetwork.vecMul_linkingMatrix_parent π_I 1
  have hp2 := exampleNetwork.vecMul_linkingMatrix_parent π_I 2
  have hp3 := exampleNetwork.vecMul_linkingMatrix_parent π_I 3
  have hc0 := exampleNetwork.vecMul_linkingMatrix_child π_I 0
  have hc1 := exampleNetwork.vecMul_linkingMatrix_child π_I 1
  have hc2 := exampleNetwork.vecMul_linkingMatrix_child π_I 2
  have hc3 := exampleNetwork.vecMul_linkingMatrix_child π_I 3
  simp only [exampleNetwork, exampleParent, exampleChild, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3 hc0 hc1 hc2 hc3
  fin_cases e
  · exact hc2
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 1).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 2).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 3).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 4).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 5).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 6).mpr (by decide))
  · change (π_I ᵥ* exampleNetwork.linkingMatrix) 7 = -π_I 2
    rw [show -π_I 2 = -(1 : ℝ) * π_I 2 from by ring]; exact hp2
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 8).mpr (by decide))
  · exact hp1
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 10).mpr (by decide))
  · exact hp0
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 12).mpr (by decide))
  · exact hp3
  · exact hc3
  · exact hc1
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 16).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 17).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 18).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 19).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 20).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 21).mpr (by decide))
  · exact exampleNetwork.vecMul_linkingMatrix_of_isIndepArc π_I
      ((exampleNetwork_isIndepArc_iff 22).mpr (by decide))
  · exact hc0

/-- Explicit formula for arc reduced cost `exampleNetwork.reducedCost π_V π_I (.inl e)`. -/
theorem exampleNetwork_reducedCost_inl (π_V : Fin 11 → ℝ) (π_I : Fin 4 → ℝ) (e : Fin 24) :
    exampleNetwork.reducedCost π_V π_I (.inl e) =
      exampleCost e - (π_V (exampleSrc e) - π_V (exampleTgt e) +
        match e with
        | 0 => π_I 2 | 7 => -π_I 2 | 9 => -(1 / 2) * π_I 1 | 11 => -(1 / 2) * π_I 0
        | 13 => -(1 / 2) * π_I 3 | 14 => π_I 3 | 15 => π_I 1 | 23 => π_I 0 | _ => 0) := by
  rw [exampleNetwork.reducedCost_inl, exampleNetwork_vecMul_linkingMatrix]
  rfl

/-- General criterion reducing `P.IsValidBasis` on `exampleNetwork` to triviality of homogeneous
basic solutions `(x, s)` supported on `P.B`. -/
private lemma isValidBasis_of_homogeneous_zero (P : exampleNetwork.BasisPartition)
    (hcard : P.B.card = 14)
    (hzero : ∀ (x : Fin 24 → ℝ) (s : Fin 4 → ℝ),
      (∀ e, Sum.inl e ∉ P.B → x e = 0) → (∀ t, Sum.inr t ∉ P.B → s t = 0) →
      (∀ i : Fin 11, (exampleNetwork.incMatrix *ᵥ x) i = 0) →
      (∀ t : Fin 4,
        x (exampleNetwork.child t) - exampleNetwork.alpha t * x (exampleNetwork.parent t) + s t =
          0) →
      (∀ e, x e = 0) ∧ (∀ t, s t = 0)) :
    P.IsValidBasis := by
  rw [P.isValidBasis_iff]
  have h14 : Fintype.card (Fin 11) + Fintype.card (Fin 4) - 1 = 14 := by decide
  rw [h14]
  refine ⟨hcard, ?_⟩
  trans Fintype.card P.B
  · rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
      LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
    intro y hy
    let x : Fin 24 → ℝ := fun e ↦ if h : Sum.inl e ∈ P.B then y ⟨.inl e, h⟩ else 0
    let s : Fin 4 → ℝ := fun t ↦ if h : Sum.inr t ∈ P.B then y ⟨.inr t, h⟩ else 0
    have helim (v : Var (Fin 24) (Fin 4)) :
        Sum.elim x s v = if h : v ∈ P.B then y ⟨v, h⟩ else 0 := by
      rcases v with e | t <;> rfl
    have hmul (r : Fin 11 ⊕ Fin 4) :
        (exampleNetwork.constraintMatrix *ᵥ Sum.elim x s) r = (P.basisMatrix *ᵥ y) r := by
      simp only [Matrix.mulVec, dotProduct, helim, P.basisMatrix_apply]
      rw [← Finset.sum_subset (Finset.subset_univ P.B)]
      · rw [← Finset.sum_coe_sort P.B]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [v.2]
      · intro v _ hv; simp [hv]
    have hAx0 : exampleNetwork.constraintMatrix *ᵥ Sum.elim x s = 0 := by
      ext r; rw [hmul r]; exact congrFun hy r
    have hflow0 (i : Fin 11) : (exampleNetwork.incMatrix *ᵥ x) i = 0 := by
      have hi := congrFun hAx0 (.inl i)
      simpa [exampleNetwork.constraintMatrix_def, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr] using hi
    have hlink0 (t : Fin 4) :
        x (exampleNetwork.child t) - exampleNetwork.alpha t * x (exampleNetwork.parent t) + s t =
          0 := by
      have ht := congrFun hAx0 (.inr t)
      simpa [exampleNetwork.constraintMatrix_def, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, exampleNetwork.linkingMatrix_mulVec_apply] using ht
    obtain ⟨hx0, hs0⟩ := hzero x s
      (fun e he ↦ by simp [x, he]) (fun t ht ↦ by simp [s, ht]) hflow0 hlink0
    ext ⟨e | t, hv⟩
    · have hxe := hx0 e; simp only [x, hv, ↓reduceDIte] at hxe; exact hxe
    · have hst := hs0 t; simp only [s, hv, ↓reduceDIte] at hst; exact hst
  · rw [Fintype.card_coe, hcard]

/-- Undirected reachability across any arc `e ∈ S` in `exampleNetwork.arcSubgraph S`. -/
theorem arc_reachable {S : Finset (Fin 24)} {e : Fin 24} (he : e ∈ S) :
    (exampleNetwork.arcSubgraph S).Reachable (exampleSrc e) (exampleTgt e) :=
  ((exampleNetwork.graph.restrictGraph_isLink S e _ _).mpr ⟨he, .inl ⟨rfl, rfl⟩⟩).reachable

/-- Membership characterization for connected components labeled by `compId` and `roots`. -/
theorem mem_component_iff_of_compId {k : ℕ} (S : Finset (Fin 24))
    (compId : Fin 11 → Fin k) (roots : Fin k → Fin 11)
    (harc : ∀ e ∈ S, compId (exampleSrc e) = compId (exampleTgt e))
    (hroots : ∀ j : Fin k, compId (roots j) = j)
    (hreach : ∀ v : Fin 11,
      (exampleNetwork.arcSubgraph S).Reachable v (roots (compId v)))
    (j : Fin k) (v : Fin 11) :
    v ∈ V(((exampleNetwork.arcSubgraph S).connectedComponentOf (roots j) (Set.mem_univ _)).1) ↔
      compId v = j := by
  rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
  constructor
  · intro hr
    have hreal : ((compId (roots j) : ℕ) : ℝ) = ((compId v : ℕ) : ℝ) :=
      exampleNetwork.eq_of_reachable_arcSubgraph (π := fun (u : Fin 11) ↦ ((compId u : ℕ) : ℝ))
        (fun e he ↦ congrArg (fun (c : Fin k) ↦ ((c : ℕ) : ℝ)) (harc e he)) hr
    have hfin : compId (roots j) = compId v := Fin.ext (Nat.cast_injective hreal)
    exact hfin.symm.trans (hroots j)
  · rintro rfl
    exact (hreach v).symm

/-- Shared homogeneous triviality helper for bases `basis1`, `basis2`, and `basis3`, where all
arcs outside `{0, 1, 2, 6, 7, 8, 11, 14, 17, 19, 20, 21, 22}` are nonbasic and all interdependent
slacks except `2` are basic. -/
theorem isValidBasis_of_example_superset (P : exampleNetwork.BasisPartition)
    (hcard : P.B.card = 14)
    (hnonB_arcs : ∀ e : Fin 24,
      e ∉ ({0, 1, 2, 6, 7, 8, 11, 14, 17, 19, 20, 21, 22} : Finset (Fin 24)) → Sum.inl e ∉ P.B)
    (hnonB_s2 : Sum.inr 2 ∉ P.B)
    (hzero_arc : ∀ x : Fin 24 → ℝ,
      (∀ e : Fin 24,
        e ∉ ({0, 1, 2, 6, 7, 8, 11, 14, 17, 19, 20, 21, 22} : Finset (Fin 24)) → x e = 0) →
      (∀ e : Fin 24, Sum.inl e ∉ P.B → x e = 0) →
      (∀ i : Fin 11, (exampleNetwork.incMatrix *ᵥ x) i = 0) →
      x 0 - x 7 = 0 →
      x 0 = 0 ∧ x 7 = 0 ∧ x 21 = 0 ∧ x 22 = 0) :
    P.IsValidBasis := by
  apply isValidBasis_of_homogeneous_zero P hcard
  intro x s hxB hsB hflow hlink
  have hx0_nonB : ∀ e : Fin 24,
      e ∉ ({0, 1, 2, 6, 7, 8, 11, 14, 17, 19, 20, 21, 22} : Finset (Fin 24)) → x e = 0 :=
    fun e he ↦ hxB e (hnonB_arcs e he)
  have hx3 := hx0_nonB 3 (by decide); have hx4 := hx0_nonB 4 (by decide)
  have hx5 := hx0_nonB 5 (by decide); have hx9 := hx0_nonB 9 (by decide)
  have hx10 := hx0_nonB 10 (by decide); have hx12 := hx0_nonB 12 (by decide)
  have hx13 := hx0_nonB 13 (by decide); have hx15 := hx0_nonB 15 (by decide)
  have hx16 := hx0_nonB 16 (by decide); have hx18 := hx0_nonB 18 (by decide)
  have hx23 := hx0_nonB 23 (by decide); have hs2 := hsB 2 hnonB_s2
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := exampleNetwork_incMatrix_eq_tuple hflow
  obtain ⟨l0, l1, l2, l3⟩ := (exampleNetwork_homog_linking_iff x s).mp hlink
  have hl2 : x 0 - x 7 = 0 := by linarith
  obtain ⟨h0, h7, h21, h22⟩ := hzero_arc x hx0_nonB hxB hflow hl2
  have h11 : x 11 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith
  have h2 : x 2 = 0 := by linarith
  have h8 : x 8 = 0 := by linarith
  have h6 : x 6 = 0 := by linarith
  have h14 : x 14 = 0 := by linarith
  have h17 : x 17 = 0 := by linarith
  have h20 : x 20 = 0 := by linarith
  have h19 : x 19 = 0 := by linarith
  refine ⟨fun e ↦ ?_, fun t ↦ ?_⟩
  · fin_cases e <;>
      first | exact h0 | exact h1 | exact h2 | exact h6 | exact h7 | exact h8 | exact h11 |
        exact h14 | exact h17 | exact h19 | exact h20 | exact h21 | exact h22 | assumption
  · fin_cases t
    · change s 0 = 0; linarith
    · change s 1 = 0; linarith
    · exact hs2
    · change s 3 = 0; linarith

/-- Indep spanning tree `{1, 2, 5, 6, 8, 12, 17, 19, 20, 22}` on `exampleNetwork`. -/
def exampleIndepTreeArcs : Finset (Fin 24) := {1, 2, 5, 6, 8, 12, 17, 19, 20, 22}

private lemma connected_of_superset_indepTree {S : Finset (Fin 24)}
    (hsub : exampleIndepTreeArcs ⊆ S) :
    (exampleNetwork.arcSubgraph S).Connected := by
  classical
  let _ : Fintype (exampleNetwork.arcSubgraph S).ConnectedComponent := Fintype.ofFinite _
  have r03 : (exampleNetwork.arcSubgraph S).Reachable 0 3 :=
    arc_reachable (e := 1) (hsub (by decide))
  have r04 : (exampleNetwork.arcSubgraph S).Reachable 0 4 :=
    arc_reachable (e := 2) (hsub (by decide))
  have r01 : (exampleNetwork.arcSubgraph S).Reachable 0 1 :=
    r04.trans (arc_reachable (e := 5) (hsub (by decide))).symm
  have r05 : (exampleNetwork.arcSubgraph S).Reachable 0 5 :=
    r01.trans (arc_reachable (e := 6) (hsub (by decide)))
  have r02 : (exampleNetwork.arcSubgraph S).Reachable 0 2 :=
    r05.trans (arc_reachable (e := 8) (hsub (by decide))).symm
  have r07 : (exampleNetwork.arcSubgraph S).Reachable 0 7 :=
    r04.trans (arc_reachable (e := 12) (hsub (by decide)))
  have r09 : (exampleNetwork.arcSubgraph S).Reachable 0 9 :=
    r05.trans (arc_reachable (e := 17) (hsub (by decide)))
  have r08 : (exampleNetwork.arcSubgraph S).Reachable 0 8 :=
    r09.trans (arc_reachable (e := 22) (hsub (by decide)))
  have r06 : (exampleNetwork.arcSubgraph S).Reachable 0 6 :=
    r05.trans (arc_reachable (e := 19) (hsub (by decide))).symm
  have r010 : (exampleNetwork.arcSubgraph S).Reachable 0 10 :=
    r06.trans (arc_reachable (e := 20) (hsub (by decide)))
  let c0 := (exampleNetwork.arcSubgraph S).connectedComponentOf 0 (Set.mem_univ 0)
  have hall (v : Fin 11) :
      (exampleNetwork.arcSubgraph S).connectedComponentOf v (Set.mem_univ v) = c0 := by
    refine (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr ?_
    fin_cases v
    exacts [Graph.Reachable.refl (Set.mem_univ 0), r01.symm, r02.symm, r03.symm, r04.symm,
      r05.symm, r06.symm, r07.symm, r08.symm, r09.symm, r010.symm]
  have hle : Finset.univ ⊆ ({c0} : Finset _) := fun C _ ↦ by
    obtain ⟨v, rfl⟩ := exampleNetwork.connectedComponentOf_surjective S C
    exact Finset.mem_singleton.mpr (hall v)
  refine Graph.componentCount_eq_one_iff.mp (le_antisymm ?_ ?_) <;>
    rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
  exacts [(Finset.card_le_card hle).trans (by simp), Fintype.card_pos_iff.mpr ⟨c0⟩]

/-- `exampleNetwork` satisfies `24 > 11 > 4`, possesses an independent spanning tree
`exampleIndepTreeArcs`, and is connected. -/
theorem exampleNetwork_standing_assumptions :
    Fintype.card (Fin 24) > Fintype.card (Fin 11) ∧
      Fintype.card (Fin 11) > Fintype.card (Fin 4) ∧
      (∀ e ∈ exampleIndepTreeArcs, exampleNetwork.IsIndepArc e) ∧
      (exampleNetwork.arcSubgraph exampleIndepTreeArcs).IsTree ∧
      (exampleNetwork.arcSubgraph Finset.univ).Connected := by
  refine ⟨by decide, by decide, fun e he ↦ ?_, ?_,
    connected_of_superset_indepTree (Finset.subset_univ _)⟩
  · rw [exampleNetwork_isIndepArc_iff]
    revert e; decide
  · have : Finite V(exampleNetwork.arcSubgraph exampleIndepTreeArcs) := by
      rw [LidNetwork.vertexSet_arcSubgraph]; infer_instance
    have : Finite E(exampleNetwork.arcSubgraph exampleIndepTreeArcs) := by
      rw [LidNetwork.edgeSet_arcSubgraph]; infer_instance
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨connected_of_superset_indepTree Subset.rfl, ?_⟩
    rw [LidNetwork.vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card,
      LidNetwork.edgeSet_arcSubgraph, Set.ncard_coe_finset]
    decide

end Papers.arxiv_2102_05248
