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

public import Papers.arxiv_2102_05248.BasisCharacterization

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Variable Values via Net Requirements (`D \tilde{x} = \tilde{b}`)

Primal basic-variable calculation for the modified network simplex algorithm of Hemanshu Kaul and
Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2`
(*European Journal of Operational Research* 302(2):781–797, 2022), formalized under standard Lean
axioms:
- Nonbasic boundary assignment predicate `IsBasicAssignment`, fixing all variables in `L` at `0`
  and all nonbasic upper-bound arcs in `U` at their finite capacity `finCap`.
- Node flow-conservation reduction to `modifiedSupply` (`\hat{b}_i`), component aggregation
  `∑_{i ∈ C} \hat{b}_i = treeNetReq C`, global balance `∑_C treeNetReq C = 0`, and cut-flow
  aggregation via `treeDelta`.
- Linking-constraint reduction `x (child t) - α_t x (parent t) + s_t = β_t ↔
  (D *ᵥ \tilde{x}) (.inr t) = interdepNetReq t`.
- Equivalence between full basic primal solutions `(x, s)` and solutions `\tilde{x}` of
  `D *ᵥ \tilde{x} = \tilde{b}`, unique tree-flow reconstruction on basic independent forests, and
  unique full basic primal solutions on every valid basis.

## Main declarations

In `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition`: `IsBasicAssignment`,
`isBasicAssignment_iff`, `isBasicAssignment_iff_lower_upper`,
`incMatrix_mulVec_eq_supply_iff_modifiedSupply`,
`incMatrix_mulVec_eq_supply_iff_submatrix_mulVec`,
`sum_modifiedSupply_component_eq_treeNetReq`, `sum_treeNetReq_eq_zero`,
`sum_basicInterdepArcs_mulVec_component_eq_sum_treeDelta`, `linking_eq_beta_iff_interdepNetReq`,
`mulVec_basicInterdepVec_eq_netReqVec`, `existsUnique_basicIndepFlows_of_mulVec_eq_netReqVec`,
`basicInterdepVec_eq_iff_mulVec_eq_netReqVec`, `existsUnique_basicSolution_of_isValidBasis`.

## Source correspondence

- `sec_simplex.tex` (`\label{subsubsec:basicvalues}`): `IsBasicAssignment`; eqs.
  `\ref{eqn:bhatdef}`, `\ref{eqn:bhat}`, `\ref{eqn:bhatsum}`
  (`incMatrix_mulVec_eq_supply_iff_modifiedSupply`, `sum_modifiedSupply_component_eq_treeNetReq`,
  `sum_treeNetReq_eq_zero`, `sum_basicInterdepArcs_mulVec_component_eq_sum_treeDelta`); eq.
  `\ref{eqn:btdef}` (`interdepNetReq_of_notMem_notMem`, `interdepNetReq_of_mem_notMem`,
  `interdepNetReq_of_notMem_mem`, `interdepNetReq_of_mem_mem`,
  `linking_eq_beta_iff_interdepNetReq`); `\label{prop:basicvar}`
  (`mulVec_basicInterdepVec_eq_netReqVec`, `existsUnique_basicIndepFlows_of_mulVec_eq_netReqVec`,
  `basicInterdepVec_eq_iff_mulVec_eq_netReqVec`, `existsUnique_basicSolution_of_isValidBasis`).

## Formalization notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- Node outflow-minus-inflow evaluation of an arc-subset column submatrix of `N.incMatrix`. -/
theorem incMatrix_submatrix_mulVec_val_apply [DecidableEq V] (N : LidNetwork V E I)
    (S : Finset E) (x : E → ℝ) (i : V) :
    ((N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ (fun e ↦ x e.1)) i =
      (∑ e ∈ S.filter (fun e ↦ N.graph.src e = i), x e) -
        (∑ e ∈ S.filter (fun e ↦ N.graph.tgt e = i), x e) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort S (fun e ↦ N.incMatrix i e * x e)]
  simp only [N.incMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Summing `((N.incMatrix.submatrix id Subtype.val) *ᵥ y) i` over all vertices `i` in a connected
component `C` of `N.arcSubgraph T` produces `∑ e : S, N.treeDelta T C e.1 * y e`. -/
theorem sum_indicator_incMatrix_submatrix_mulVec (N : LidNetwork V E I) (T S : Finset E)
    (C : (N.arcSubgraph T).ConnectedComponent) (y : S → ℝ) :
    (∑ i : V, Set.indicator V(C.1)
        ((N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ y) i) =
      ∑ e : S, N.treeDelta T C e.1 * y e := by
  have hpt (i : V) :
      Set.indicator V(C.1) ((N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ y) i =
        ∑ e : S, Set.indicator V(C.1) (fun w ↦ N.incMatrix w e.1) i * y e := by
    by_cases hi : i ∈ V(C.1) <;> simp [hi, Matrix.mulVec, dotProduct]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_mul, N.sum_incMatrix_component_eq_treeDelta T C e.1]

namespace BasisPartition

variable {N : LidNetwork V E I}

/-! ### 1. Nonbasic Boundary Assignment Predicate (`IsBasicAssignment`) -/

/-- `P.basicArcs` and `P.lowerArcs` are disjoint. -/
theorem disjoint_basicArcs_lowerArcs (P : N.BasisPartition) : Disjoint P.basicArcs P.lowerArcs :=
  Finset.disjoint_left.mpr fun e heB heL ↦ Finset.disjoint_left.mp P.disjoint_BL
    ((P.mem_basicArcs e).mp heB) ((P.mem_lowerArcs e).mp heL)

/-- `P.basicArcs` and `P.upperArcs` are disjoint. -/
theorem disjoint_basicArcs_upperArcs (P : N.BasisPartition) : Disjoint P.basicArcs P.upperArcs :=
  Finset.disjoint_left.mpr fun e heB heU ↦ Finset.disjoint_left.mp P.disjoint_BU
    ((P.mem_basicArcs e).mp heB) ((P.mem_upperArcs e).mp heU)

/-- `P.lowerArcs` and `P.upperArcs` are disjoint. -/
theorem disjoint_lowerArcs_upperArcs (P : N.BasisPartition) : Disjoint P.lowerArcs P.upperArcs :=
  Finset.disjoint_left.mpr fun e heL heU ↦ Finset.disjoint_left.mp P.disjoint_LU
    ((P.mem_lowerArcs e).mp heL) ((P.mem_upperArcs e).mp heU)

/-- `P.basicIndepArcs` and `P.basicInterdepArcs` are disjoint. -/
theorem disjoint_basicIndepArcs_basicInterdepArcs (P : N.BasisPartition) :
    Disjoint P.basicIndepArcs P.basicInterdepArcs :=
  Finset.disjoint_left.mpr fun e heInd heInt ↦
    (N.isIndepArc_iff e).mp ((P.mem_basicIndepArcs e).mp heInd).2
      ((P.mem_basicInterdepArcs e).mp heInt).2

/-- `P.basicArcs` decomposes into `P.basicIndepArcs ∪ P.basicInterdepArcs`. -/
theorem basicIndepArcs_union_basicInterdepArcs [DecidableEq E] (P : N.BasisPartition) :
    P.basicIndepArcs ∪ P.basicInterdepArcs = P.basicArcs := by
  ext e
  simp only [Finset.mem_union, mem_basicIndepArcs, mem_basicInterdepArcs, mem_basicArcs,
    isIndepArc_iff]
  tauto

/-- Every arc `e : E` belongs to `P.basicArcs`, `P.lowerArcs`, or `P.upperArcs`. -/
theorem mem_basicArcs_or_lowerArcs_or_upperArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.basicArcs ∨ e ∈ P.lowerArcs ∨ e ∈ P.upperArcs := by
  simp only [mem_basicArcs, mem_lowerArcs, mem_upperArcs]; exact P.cover (.inl e)

/-- A slack variable `Sum.inr t` belongs to `P.L` if and only if `t ∉ P.basicSlacks`. -/
@[simp, grind =]
theorem inr_mem_L_iff_notMem_basicSlacks (P : N.BasisPartition) (t : I) :
    Sum.inr t ∈ P.L ↔ t ∉ P.basicSlacks := by
  rw [P.mem_basicSlacks]
  refine ⟨fun hL hB ↦ Finset.disjoint_left.mp P.disjoint_BL hB hL, fun hnotB ↦ ?_⟩
  rcases P.cover (.inr t) with hB | hL | hU
  · exact absurd hB hnotB
  · exact hL
  · exact absurd hU (P.slack_notMem_U t)

/-- Boundary assignment condition of a simplex basis partition `(B, L, U)`: every nonbasic
variable in `L` is fixed at `0`, and every nonbasic upper-bound arc in `U` is fixed at its finite
capacity `N.finCap e`. -/
def IsBasicAssignment (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ) : Prop :=
  (∀ v ∈ P.L, Sum.elim x s v = 0) ∧ ∀ e ∈ P.upperArcs, x e = N.finCap e

theorem isBasicAssignment_def (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ) :
    P.IsBasicAssignment x s =
      ((∀ v ∈ P.L, Sum.elim x s v = 0) ∧ ∀ e ∈ P.upperArcs, x e = N.finCap e) := by rfl

@[simp, grind =]
theorem isBasicAssignment_iff (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ) :
    P.IsBasicAssignment x s ↔
      (∀ v ∈ P.L, Sum.elim x s v = 0) ∧ ∀ e ∈ P.upperArcs, x e = N.finCap e := by rfl

/-- Equivalent decomposition of `P.IsBasicAssignment x s` into lower-bound arcs, lower-bound
slacks, and upper-bound arcs. -/
theorem isBasicAssignment_iff_lower_upper (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ) :
    P.IsBasicAssignment x s ↔ (∀ e ∈ P.lowerArcs, x e = 0) ∧
      (∀ t : I, Sum.inr t ∈ P.L → s t = 0) ∧ ∀ e ∈ P.upperArcs, x e = N.finCap e := by
  rw [isBasicAssignment_iff]
  refine ⟨fun ⟨hL, hU⟩ ↦ ⟨fun e he ↦ hL (.inl e) ((P.mem_lowerArcs e).mp he),
    fun t ht ↦ hL (.inr t) ht, hU⟩, fun ⟨hLa, hLs, hU⟩ ↦ ⟨?_, hU⟩⟩
  rintro (e | t) hv
  · exact hLa e ((P.mem_lowerArcs e).mpr hv)
  · exact hLs t hv

/-- Every arc `e` with `Sum.inl e ∈ P.L` has zero flow under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.flow_eq_zero_of_mem_L {P : N.BasisPartition} {x : E → ℝ} {s : I → ℝ}
    (h : P.IsBasicAssignment x s) {e : E} (he : Sum.inl e ∈ P.L) : x e = 0 := h.1 (.inl e) he

/-- Every arc `e ∈ P.lowerArcs` has zero flow under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.flow_eq_zero_of_mem_lowerArcs {P : N.BasisPartition} {x : E → ℝ}
    {s : I → ℝ} (h : P.IsBasicAssignment x s) {e : E} (he : e ∈ P.lowerArcs) : x e = 0 :=
  h.flow_eq_zero_of_mem_L ((P.mem_lowerArcs e).mp he)

/-- Every slack variable `t` with `Sum.inr t ∈ P.L` vanishes under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.slack_eq_zero_of_mem_L {P : N.BasisPartition} {x : E → ℝ} {s : I → ℝ}
    (h : P.IsBasicAssignment x s) {t : I} (ht : Sum.inr t ∈ P.L) : s t = 0 := h.1 (.inr t) ht

/-- Every nonbasic slack variable `t ∉ P.basicSlacks` vanishes under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.slack_eq_zero_of_notMem_basicSlacks {P : N.BasisPartition} {x : E → ℝ}
    {s : I → ℝ} (h : P.IsBasicAssignment x s) {t : I} (ht : t ∉ P.basicSlacks) : s t = 0 :=
  h.slack_eq_zero_of_mem_L ((P.inr_mem_L_iff_notMem_basicSlacks t).mpr ht)

/-- Every arc `e` with `Sum.inl e ∈ P.U` equals `N.finCap e` under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.flow_eq_finCap_of_mem_U {P : N.BasisPartition} {x : E → ℝ} {s : I → ℝ}
    (h : P.IsBasicAssignment x s) {e : E} (he : Sum.inl e ∈ P.U) : x e = N.finCap e :=
  h.2 e ((P.mem_upperArcs e).mpr he)

/-- Every arc `e ∈ P.upperArcs` equals `N.finCap e` under `P.IsBasicAssignment x s`. -/
theorem IsBasicAssignment.flow_eq_finCap_of_mem_upperArcs {P : N.BasisPartition} {x : E → ℝ}
    {s : I → ℝ} (h : P.IsBasicAssignment x s) {e : E} (he : e ∈ P.upperArcs) : x e = N.finCap e :=
  h.2 e he

/-- Under `P.IsBasicAssignment x s`, any nonbasic arc `e ∉ P.basicArcs` takes value `N.finCap e`
if `e ∈ P.upperArcs` and `0` otherwise. -/
theorem IsBasicAssignment.flow_of_notMem_basicArcs {P : N.BasisPartition} {x : E → ℝ} {s : I → ℝ}
    (h : P.IsBasicAssignment x s) [DecidablePred (· ∈ P.upperArcs)] {e : E}
    (he : e ∉ P.basicArcs) : x e = if e ∈ P.upperArcs then N.finCap e else 0 := by
  rcases P.mem_basicArcs_or_lowerArcs_or_upperArcs e with hB | hL | hU
  · exact absurd hB he
  · have hnotU : e ∉ P.upperArcs := Finset.disjoint_left.mp P.disjoint_lowerArcs_upperArcs hL
    rw [ite_eq_right_iff.mpr fun hu ↦ absurd hu hnotU]
    exact h.flow_eq_zero_of_mem_lowerArcs hL
  · rw [ite_eq_left_iff.mpr fun hu ↦ absurd hU hu]
    exact h.flow_eq_finCap_of_mem_upperArcs hU

/-! ### 2. Modified Supply Decomposition and Component Net-Requirement Identities -/

private lemma sum_filter_eq_sum_indicator (s : Set V) [DecidablePred (· ∈ s)] (f : V → ℝ) :
    (∑ i ∈ Finset.univ.filter (· ∈ s), f i) = ∑ i : V, Set.indicator s f i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

private lemma sum_indicator_sub (s : Set V) (f g : V → ℝ) :
    (∑ i : V, Set.indicator s (fun j ↦ f j - g j) i) =
      (∑ i : V, Set.indicator s f i) - ∑ i : V, Set.indicator s g i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

private lemma sum_filter_univ_of_isBasicAssignment {P : N.BasisPartition}
    {x : E → ℝ} {s : I → ℝ} (h : P.IsBasicAssignment x s) (p : E → Prop) [DecidablePred p] :
    (∑ e ∈ Finset.univ.filter p, x e) = (∑ e ∈ P.basicIndepArcs.filter p, x e) +
      (∑ e ∈ P.basicInterdepArcs.filter p, x e) + (∑ e ∈ P.upperArcs.filter p, N.finCap e) := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  have h1 : Disjoint (P.basicIndepArcs.filter p) (P.basicInterdepArcs.filter p) :=
    P.disjoint_basicIndepArcs_basicInterdepArcs.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have h2 : Disjoint (P.lowerArcs.filter p) (P.upperArcs.filter p) :=
    P.disjoint_lowerArcs_upperArcs.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h3 : Disjoint (P.basicArcs.filter p) (P.lowerArcs.filter p ∪ P.upperArcs.filter p) :=
    Finset.disjoint_union_right.mpr
      ⟨P.disjoint_basicArcs_lowerArcs.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
       P.disjoint_basicArcs_upperArcs.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
  have huniv : (Finset.univ : Finset E) = P.basicArcs ∪ (P.lowerArcs ∪ P.upperArcs) := by
    ext e; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    exact P.mem_basicArcs_or_lowerArcs_or_upperArcs e
  have hBfilt :
      P.basicArcs.filter p = P.basicIndepArcs.filter p ∪ P.basicInterdepArcs.filter p := by
    rw [← Finset.filter_union, P.basicIndepArcs_union_basicInterdepArcs]
  have hunion : Finset.univ.filter p =
      P.basicArcs.filter p ∪ (P.lowerArcs.filter p ∪ P.upperArcs.filter p) := by
    rw [huniv, Finset.filter_union, Finset.filter_union]
  rw [hunion, Finset.sum_union h3, hBfilt, Finset.sum_union h1, Finset.sum_union h2]
  have hlow : (∑ e ∈ P.lowerArcs.filter p, x e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ h.flow_eq_zero_of_mem_lowerArcs (Finset.mem_filter.mp he).1
  have hupp : (∑ e ∈ P.upperArcs.filter p, x e) = ∑ e ∈ P.upperArcs.filter p, N.finCap e :=
    Finset.sum_congr rfl fun e he ↦ h.flow_eq_finCap_of_mem_upperArcs (Finset.mem_filter.mp he).1
  rw [hlow, hupp, zero_add]

/-- Matrix representation of `P.modifiedSupply`: node supply minus net outflow along
`P.upperArcs`. -/
theorem modifiedSupply_eq_supply_sub_submatrix_mulVec (P : N.BasisPartition) (i : V) :
    P.modifiedSupply i =
      N.supply i -
        ((N.incMatrix.submatrix id (Subtype.val : P.upperArcs → E)) *ᵥ
          (fun e ↦ N.finCap e.1)) i := by
  classical
  rw [P.modifiedSupply_apply, N.incMatrix_submatrix_mulVec_val_apply P.upperArcs N.finCap i]
  ring

/-- Under `P.IsBasicAssignment x s`, node flow conservation `N.incMatrix *ᵥ x = N.supply` holds if
and only if at every node `i : V`, the net outflow carried by basic independent and basic
interdependent arcs equals `P.modifiedSupply i`. -/
theorem incMatrix_mulVec_eq_supply_iff_modifiedSupply [DecidableEq V] (P : N.BasisPartition)
    {x : E → ℝ} {s : I → ℝ} (h : P.IsBasicAssignment x s) :
    N.incMatrix *ᵥ x = N.supply ↔
      ∀ i : V,
        (∑ e ∈ P.basicIndepArcs.filter (fun e ↦ N.graph.src e = i), x e) -
          (∑ e ∈ P.basicIndepArcs.filter (fun e ↦ N.graph.tgt e = i), x e) +
          (∑ e ∈ P.basicInterdepArcs.filter (fun e ↦ N.graph.src e = i), x e) -
          (∑ e ∈ P.basicInterdepArcs.filter (fun e ↦ N.graph.tgt e = i), x e) =
          P.modifiedSupply i := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [N.incMatrix_mulVec_apply,
    sum_filter_univ_of_isBasicAssignment h (fun e ↦ N.graph.src e = i),
    sum_filter_univ_of_isBasicAssignment h (fun e ↦ N.graph.tgt e = i),
    P.modifiedSupply_apply]
  constructor <;> intro hi <;> linarith

/-- Matrix-form node flow conservation equivalence under `P.IsBasicAssignment x s`. -/
theorem incMatrix_mulVec_eq_supply_iff_submatrix_mulVec (P : N.BasisPartition) {x : E → ℝ}
    {s : I → ℝ} (h : P.IsBasicAssignment x s) :
    N.incMatrix *ᵥ x = N.supply ↔
      (N.incMatrix.submatrix id (Subtype.val : P.basicIndepArcs → E)) *ᵥ (fun e ↦ x e.1) =
        fun i ↦ P.modifiedSupply i -
          ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
            (fun e ↦ x e.1)) i := by
  classical
  rw [P.incMatrix_mulVec_eq_supply_iff_modifiedSupply h, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [N.incMatrix_submatrix_mulVec_val_apply P.basicIndepArcs x i,
    N.incMatrix_submatrix_mulVec_val_apply P.basicInterdepArcs x i]
  constructor <;> intro hi <;> linarith

/-- Indicator sum of `P.modifiedSupply` over any connected component `C` of
`N.arcSubgraph P.basicIndepArcs` equals the component net requirement `P.treeNetReq C`. -/
theorem sum_indicator_modifiedSupply_eq_treeNetReq (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (∑ i : V, Set.indicator V(C.1) P.modifiedSupply i) = P.treeNetReq C := by
  classical
  have hmod : P.modifiedSupply = fun i ↦ N.supply i -
      ((N.incMatrix.submatrix id (Subtype.val : P.upperArcs → E)) *ᵥ (fun e ↦ N.finCap e.1)) i :=
    funext P.modifiedSupply_eq_supply_sub_submatrix_mulVec
  rw [hmod, sum_indicator_sub,
    N.sum_indicator_incMatrix_submatrix_mulVec P.basicIndepArcs P.upperArcs C
      (fun e ↦ N.finCap e.1),
    Finset.sum_coe_sort P.upperArcs (fun e ↦ N.treeDelta P.basicIndepArcs C e * N.finCap e),
    ← sum_filter_eq_sum_indicator V(C.1) N.supply]
  have hupper : (∑ e ∈ P.upperArcs, N.treeDelta P.basicIndepArcs C e * N.finCap e) =
      (∑ e ∈ P.upperExitingArcs C, N.finCap e) - (∑ e ∈ P.upperEnteringArcs C, N.finCap e) := by
    have hexit : (∑ e ∈ P.upperExitingArcs C, N.finCap e) =
        ∑ e ∈ P.upperArcs,
          if N.graph.src e ∈ V(C.1) ∧ N.graph.tgt e ∉ V(C.1) then N.finCap e else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp [mem_upperExitingArcs]
    have henter : (∑ e ∈ P.upperEnteringArcs C, N.finCap e) =
        ∑ e ∈ P.upperArcs,
          if N.graph.src e ∉ V(C.1) ∧ N.graph.tgt e ∈ V(C.1) then N.finCap e else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp [mem_upperEnteringArcs]
    rw [hexit, henter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [N.treeDelta_apply]
    by_cases hs : N.graph.src e ∈ V(C.1) <;> by_cases ht : N.graph.tgt e ∈ V(C.1) <;>
      simp [hs, ht]
  rw [hupper, P.treeNetReq_def C]
  ring

/-- Filtered sum of `P.modifiedSupply` over all nodes in a connected component `C` of
`N.arcSubgraph P.basicIndepArcs` equals `P.treeNetReq C`. -/
theorem sum_modifiedSupply_component_eq_treeNetReq (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) [DecidablePred (· ∈ V(C.1))] :
    (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ V(C.1)), P.modifiedSupply i) = P.treeNetReq C := by
  rw [sum_filter_eq_sum_indicator, P.sum_indicator_modifiedSupply_eq_treeNetReq C]

/-- Sum of `P.treeNetReq C` across all connected components `C` of
`N.arcSubgraph P.basicIndepArcs` equals `0`. -/
@[simp]
theorem sum_treeNetReq_eq_zero (P : N.BasisPartition)
    [Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent] :
    (∑ C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent, P.treeNetReq C) = 0 := by
  simp_rw [← P.sum_indicator_modifiedSupply_eq_treeNetReq]
  rw [Finset.sum_comm]
  have hpart (i : V) :
      (∑ C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
        Set.indicator V(C.1) P.modifiedSupply i) = P.modifiedSupply i := by
    let Cᵢ := (N.arcSubgraph P.basicIndepArcs).connectedComponentOf i (Set.mem_univ i)
    rw [Finset.sum_eq_single Cᵢ]
    · have hi : i ∈ V(Cᵢ.1) := Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ i)
      simp [Set.indicator_of_mem hi]
    · intro C _ hC
      have hnot : i ∉ V(C.1) := fun hi ↦ hC (Graph.ConnectedComponent.eq_connectedComponentOf hi)
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact (h (Finset.mem_univ Cᵢ)).elim
  simp_rw [hpart, P.modifiedSupply_eq_supply_sub_submatrix_mulVec, Finset.sum_sub_distrib,
    N.sum_supply_eq_zero, zero_sub, neg_eq_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ ↦ by rw [← Finset.sum_mul, N.sum_incMatrix_col e.1, zero_mul]

/-- Net requirement of the omitted component `C₀` equals the negated sum of `P.treeNetReq` over
`P.otherComponents C₀`. -/
theorem treeNetReq_eq_neg_sum_otherComponents (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    P.treeNetReq C₀ = -∑ C : P.otherComponents C₀, P.treeNetReq C.1 := by
  classical
  let _ : Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent := Fintype.ofFinite _
  have hsum := P.sum_treeNetReq_eq_zero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)] at hsum
  have herase : Finset.univ.erase C₀ = P.otherComponents C₀ := by ext C; simp
  rw [herase, ← Finset.sum_coe_sort (P.otherComponents C₀)] at hsum
  linarith

/-- Indicator sum of basic interdependent arc net outflows over component `C` equals
`∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C e.1 * x e.1`. -/
theorem sum_indicator_basicInterdepArcs_mulVec_eq_sum_treeDelta (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (x : E → ℝ) :
    (∑ i : V, Set.indicator V(C.1) ((N.incMatrix.submatrix id
      (Subtype.val : P.basicInterdepArcs → E)) *ᵥ (fun e ↦ x e.1)) i) =
      ∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C e.1 * x e.1 :=
  N.sum_indicator_incMatrix_submatrix_mulVec P.basicIndepArcs P.basicInterdepArcs C
    (fun e ↦ x e.1)

/-- Filtered sum of basic interdependent arc net outflows over all nodes in component `C` equals
`∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C e.1 * x e.1`. -/
theorem sum_basicInterdepArcs_mulVec_component_eq_sum_treeDelta (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) [DecidablePred (· ∈ V(C.1))]
    (x : E → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ V(C.1)), ((N.incMatrix.submatrix id
      (Subtype.val : P.basicInterdepArcs → E)) *ᵥ (fun e ↦ x e.1)) i) =
      ∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C e.1 * x e.1 := by
  rw [sum_filter_eq_sum_indicator, P.sum_indicator_basicInterdepArcs_mulVec_eq_sum_treeDelta C x]

/-! ### 3. Matrix `D *ᵥ ·` Row Evaluation and Linking Constraint Reduction -/

/-- Interdependence net requirement when neither `parent t` nor `child t` is in `P.upperArcs`. -/
theorem interdepNetReq_of_notMem_notMem (P : N.BasisPartition) {t : I}
    (hp : N.parent t ∉ P.upperArcs) (hc : N.child t ∉ P.upperArcs) :
    P.interdepNetReq t = N.beta t := by classical simp [P.interdepNetReq_apply, hp, hc]

/-- Interdependence net requirement when `parent t ∈ P.upperArcs` and `child t ∉ P.upperArcs`. -/
theorem interdepNetReq_of_mem_notMem (P : N.BasisPartition) {t : I}
    (hp : N.parent t ∈ P.upperArcs) (hc : N.child t ∉ P.upperArcs) :
    P.interdepNetReq t = N.beta t + N.alpha t * N.finCap (N.parent t) := by
  classical simp [P.interdepNetReq_apply, hp, hc]

/-- Interdependence net requirement when `parent t ∉ P.upperArcs` and `child t ∈ P.upperArcs`. -/
theorem interdepNetReq_of_notMem_mem (P : N.BasisPartition) {t : I}
    (hp : N.parent t ∉ P.upperArcs) (hc : N.child t ∈ P.upperArcs) :
    P.interdepNetReq t = N.beta t - N.finCap (N.child t) := by
  classical simp [P.interdepNetReq_apply, hp, hc]

/-- Interdependence net requirement when both `parent t` and `child t` lie in `P.upperArcs`. -/
theorem interdepNetReq_of_mem_mem (P : N.BasisPartition) {t : I}
    (hp : N.parent t ∈ P.upperArcs) (hc : N.child t ∈ P.upperArcs) :
    P.interdepNetReq t =
      N.beta t + N.alpha t * N.finCap (N.parent t) - N.finCap (N.child t) := by
  classical simp [P.interdepNetReq_apply, hp, hc]

/-- Component row `.inl C` of `(P.basisDMatrix C₀) *ᵥ x_tilde`. -/
@[simp]
theorem basisDMatrix_mulVec_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ) (C : P.otherComponents C₀) :
    ((P.basisDMatrix C₀) *ᵥ x_tilde) (.inl C) =
      ∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C.1 e.1 * x_tilde (.inl e) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma sum_subtype_ite_eq {α : Type*} [DecidableEq α] (S : Finset α)
    [DecidablePred (· ∈ S)] (a₀ : α) (f : S → ℝ) :
    (∑ a : S, if a.1 = a₀ then f a else 0) = if h : a₀ ∈ S then f ⟨a₀, h⟩ else 0 := by
  by_cases h : a₀ ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single ⟨a₀, h⟩]
    · simp
    · intro a _ ha; simp [show a.1 ≠ a₀ from fun heq ↦ ha (Subtype.ext heq)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [show a.1 ≠ a₀ from fun heq ↦ h (heq ▸ a.2)]

/-- Interdependence row `.inr t` of `(P.basisDMatrix C₀) *ᵥ x_tilde`. -/
theorem basisDMatrix_mulVec_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    [DecidablePred (· ∈ P.basicInterdepArcs)] [DecidablePred (· ∈ P.basicSlacks)]
    (x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ) (t : I) :
    ((P.basisDMatrix C₀) *ᵥ x_tilde) (.inr t) =
      (if hc : N.child t ∈ P.basicInterdepArcs then x_tilde (.inl ⟨N.child t, hc⟩) else 0) -
        (if hp : N.parent t ∈ P.basicInterdepArcs then
          N.alpha t * x_tilde (.inl ⟨N.parent t, hp⟩) else 0) +
        (if hs : t ∈ P.basicSlacks then x_tilde (.inr ⟨t, hs⟩) else 0) := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let _ : DecidableEq I := Classical.typeDecidableEq I
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, basisDMatrix_apply₂₁,
    basisDMatrix_apply₂₂, N.linkingMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul]
  simp_rw [eq_comm (a := t)]
  rw [sum_subtype_ite_eq P.basicInterdepArcs (N.child t) (fun e ↦ x_tilde (.inl e)),
    sum_subtype_ite_eq P.basicInterdepArcs (N.parent t) (fun e ↦ N.alpha t * x_tilde (.inl e)),
    sum_subtype_ite_eq P.basicSlacks t (fun s ↦ x_tilde (.inr s))]

private lemma interdep_flow_decomp {P : N.BasisPartition} {x : E → ℝ} {s : I → ℝ}
    (h : P.IsBasicAssignment x s) [DecidablePred (· ∈ P.basicInterdepArcs)]
    [DecidablePred (· ∈ P.upperArcs)] {e : E} (he : N.IsInterdepArc e) :
    x e = (if e ∈ P.basicInterdepArcs then x e else 0) +
      (if e ∈ P.upperArcs then N.finCap e else 0) := by
  by_cases hb : e ∈ P.basicInterdepArcs
  · have heB : e ∈ P.basicArcs :=
      (P.mem_basicArcs e).mpr ((P.mem_basicInterdepArcs e).mp hb).1
    have hnotU : e ∉ P.upperArcs := Finset.disjoint_left.mp P.disjoint_basicArcs_upperArcs heB
    simp only [hb, hnotU, ↓reduceIte, add_zero]
  · have hnotB : e ∉ P.basicArcs := fun heB ↦
      hb ((P.mem_basicInterdepArcs e).mpr ⟨(P.mem_basicArcs e).mp heB, he⟩)
    simp only [hb, ↓reduceIte, zero_add, h.flow_of_notMem_basicArcs hnotB]

/-- Under `P.IsBasicAssignment x s`, the residual of linking constraint `t` equals the residual of
row `.inr t` of `(P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s = P.netReqVec C₀`. -/
theorem linking_sub_beta_eq_basisDMatrix_mulVec_sub_interdepNetReq (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x : E → ℝ} {s : I → ℝ} (h : P.IsBasicAssignment x s) (t : I) :
    x (N.child t) - N.alpha t * x (N.parent t) + s t - N.beta t =
      ((P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s) (.inr t) - P.interdepNetReq t := by
  classical
  rw [P.basisDMatrix_mulVec_inr C₀ (P.basicInterdepVec x s) t, P.interdepNetReq_apply]
  have hc := interdep_flow_decomp h (N.isInterdepArc_child t)
  have hp : N.alpha t * x (N.parent t) =
      N.alpha t * (if N.parent t ∈ P.basicInterdepArcs then x (N.parent t) else 0) +
        (if N.parent t ∈ P.upperArcs then N.alpha t * N.finCap (N.parent t) else 0) := by
    have hmul := congrArg (N.alpha t * ·) (interdep_flow_decomp h (N.isInterdepArc_parent t))
    rw [hmul, mul_add]
    congr 1
    rw [mul_ite, mul_zero]
  have hs : s t = if t ∈ P.basicSlacks then s t else 0 := by
    by_cases hst : t ∈ P.basicSlacks
    · simp only [hst, ↓reduceIte]
    · simp only [hst, ↓reduceIte, h.slack_eq_zero_of_notMem_basicSlacks hst]
  have hc' : (if hct : N.child t ∈ P.basicInterdepArcs then
      P.basicInterdepVec x s (.inl ⟨N.child t, hct⟩) else 0) =
      if N.child t ∈ P.basicInterdepArcs then x (N.child t) else 0 := by split_ifs <;> simp
  have hp' : (if hpt : N.parent t ∈ P.basicInterdepArcs then
      N.alpha t * P.basicInterdepVec x s (.inl ⟨N.parent t, hpt⟩) else 0) =
      N.alpha t * if N.parent t ∈ P.basicInterdepArcs then x (N.parent t) else 0 := by
    split_ifs <;> simp
  have hs' : (if hst : t ∈ P.basicSlacks then P.basicInterdepVec x s (.inr ⟨t, hst⟩) else 0) =
      if t ∈ P.basicSlacks then s t else 0 := by split_ifs <;> simp
  rw [hc', hp', hs']
  linarith

/-- Under `P.IsBasicAssignment x s`, linking equation `t` holds if and only if row `.inr t` of
`(P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s` equals `P.interdepNetReq t`. -/
theorem linking_eq_beta_iff_interdepNetReq (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x : E → ℝ} {s : I → ℝ} (h : P.IsBasicAssignment x s) (t : I) :
    x (N.child t) - N.alpha t * x (N.parent t) + s t = N.beta t ↔
      ((P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s) (.inr t) = P.interdepNetReq t := by
  have hdiff := P.linking_sub_beta_eq_basisDMatrix_mulVec_sub_interdepNetReq C₀ h t
  constructor <;> intro heq <;> linarith

/-! ### 4. Basic Variable Determination (`D \tilde{x} = \tilde{b}`) and Unique Basic Solutions -/

/-- Whenever `(x, s)` satisfies `P.IsBasicAssignment x s` and node flow conservation
`N.incMatrix *ᵥ x = N.supply`, the cut-incidence combination of basic interdependent arc flows on
every component `C` of `N.arcSubgraph P.basicIndepArcs` equals `P.treeNetReq C`. -/
theorem sum_treeDelta_basicInterdepArcs_eq_treeNetReq (P : N.BasisPartition)
    {x : E → ℝ} {s : I → ℝ} (hbasic : P.IsBasicAssignment x s)
    (hflow : N.incMatrix *ᵥ x = N.supply)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C e.1 * x e.1) = P.treeNetReq C := by
  have hsub := (P.incMatrix_mulVec_eq_supply_iff_submatrix_mulVec hbasic).mp hflow
  have hind0 : (∑ i : V, Set.indicator V(C.1)
      ((N.incMatrix.submatrix id (Subtype.val : P.basicIndepArcs → E)) *ᵥ
        (fun e ↦ x e.1)) i) = 0 := by
    rw [N.sum_indicator_incMatrix_submatrix_mulVec P.basicIndepArcs P.basicIndepArcs C]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [N.treeDelta_eq_zero_of_mem C e.2, zero_mul]
  rw [hsub, sum_indicator_sub, P.sum_indicator_modifiedSupply_eq_treeNetReq C,
    P.sum_indicator_basicInterdepArcs_mulVec_eq_sum_treeDelta C x] at hind0
  linarith

/-- Necessity of `D *ᵥ \tilde{x} = \tilde{b}`: for any basis partition `P`, any omitted component
`C₀`, and any primal pair `(x, s)` satisfying `P.IsBasicAssignment x s` and
`N.constraintMatrix *ᵥ Sum.elim x s = N.rhs`, the basic interdependent subvector
`P.basicInterdepVec x s` satisfies `(P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s =
P.netReqVec C₀`. -/
theorem mulVec_basicInterdepVec_eq_netReqVec (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x : E → ℝ} {s : I → ℝ} (hbasic : P.IsBasicAssignment x s)
    (hfeas : N.constraintMatrix *ᵥ Sum.elim x s = N.rhs) :
    (P.basisDMatrix C₀) *ᵥ P.basicInterdepVec x s = P.netReqVec C₀ := by
  rcases (N.constraintMatrix_mulVec_elim_eq_rhs_iff x s).mp hfeas with ⟨hflow, hlink⟩
  ext (C | t)
  · simp only [basisDMatrix_mulVec_inl, basicInterdepVec_inl, netReqVec_inl]
    exact P.sum_treeDelta_basicInterdepArcs_eq_treeNetReq hbasic hflow C.1
  · rw [netReqVec_inr]
    exact (P.linking_eq_beta_iff_interdepNetReq C₀ hbasic t).mp (hlink t)

/-- Whenever `x_tilde` solves `(P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀`, the residual node
supply `modifiedSupply i - (Â_{basicInterdepArcs} *ᵥ x_tilde) i` sums to `0` on every connected
component `C` of `N.arcSubgraph P.basicIndepArcs` (including the omitted component `C₀`). -/
theorem sum_indicator_residualSupply_eq_zero (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ}
    (hsol : (P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (∑ i : V, Set.indicator V(C.1)
        (fun i ↦ P.modifiedSupply i -
          ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
            (fun e ↦ x_tilde (.inl e))) i) i) = 0 := by
  classical
  rw [sum_indicator_sub, P.sum_indicator_modifiedSupply_eq_treeNetReq C,
    N.sum_indicator_incMatrix_submatrix_mulVec P.basicIndepArcs P.basicInterdepArcs C
      (fun e ↦ x_tilde (.inl e))]
  have hother (C' : P.otherComponents C₀) :
      (∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C'.1 e.1 * x_tilde (.inl e)) =
        P.treeNetReq C'.1 := by
    simpa [basisDMatrix_mulVec_inl, netReqVec_inl] using congrFun hsol (.inl C')
  by_cases hC : C = C₀
  · subst hC
    let _ : Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent := Fintype.ofFinite _
    have htot : (∑ C' : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
        ∑ e : P.basicInterdepArcs,
          N.treeDelta P.basicIndepArcs C' e.1 * x_tilde (.inl e)) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [← Finset.sum_mul, N.sum_treeDelta_eq_zero, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C)] at htot
    have herase : Finset.univ.erase C = P.otherComponents C := by ext C'; simp
    rw [herase, ← Finset.sum_coe_sort (P.otherComponents C),
      Finset.sum_congr rfl fun C' _ ↦ hother C'] at htot
    linarith [P.treeNetReq_eq_neg_sum_otherComponents C]
  · linarith [hother ⟨C, (P.mem_otherComponents C₀ C).mpr hC⟩]

/-- Sufficiency of `D *ᵥ \tilde{x} = \tilde{b}` and unique basic independent tree-flow
reconstruction: whenever `N.arcSubgraph P.basicIndepArcs` is a forest and `x_tilde` solves
`(P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀`, there exists a unique primal pair `(x, s)`
satisfying `P.IsBasicAssignment x s`, `P.basicInterdepVec x s = x_tilde`, and
`N.constraintMatrix *ᵥ Sum.elim x s = N.rhs`. -/
theorem existsUnique_basicIndepFlows_of_mulVec_eq_netReqVec (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ}
    (hsol : (P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀) :
    ∃! xs : (E → ℝ) × (I → ℝ),
      P.IsBasicAssignment xs.1 xs.2 ∧
        P.basicInterdepVec xs.1 xs.2 = x_tilde ∧
        N.constraintMatrix *ᵥ Sum.elim xs.1 xs.2 = N.rhs := by
  classical
  let d : V → ℝ := fun i ↦ P.modifiedSupply i -
    ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
      (fun e ↦ x_tilde (.inl e))) i
  obtain ⟨y, hy, hy_uniq⟩ := N.existsUnique_flows_of_isForest hforest d
    (P.sum_indicator_residualSupply_eq_zero C₀ hsol)
  let x₀ : E → ℝ := fun e ↦
    if h₁ : e ∈ P.basicIndepArcs then y ⟨e, h₁⟩
    else if h₂ : e ∈ P.basicInterdepArcs then x_tilde (.inl ⟨e, h₂⟩)
    else if e ∈ P.upperArcs then N.finCap e else 0
  let s₀ : I → ℝ := fun t ↦ if ht : t ∈ P.basicSlacks then x_tilde (.inr ⟨t, ht⟩) else 0
  have hx₀_indep (e : P.basicIndepArcs) : x₀ e.1 = y e := by simp only [x₀, e.2, ↓reduceDIte]
  have hx₀_interdep (e : P.basicInterdepArcs) : x₀ e.1 = x_tilde (.inl e) := by
    have hnot : e.1 ∉ P.basicIndepArcs :=
      Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs e.2
    simp only [x₀, hnot, e.2, ↓reduceDIte]
  have hx₀_nonbasic {e : E} (hnotB : e ∉ P.basicArcs) :
      x₀ e = if e ∈ P.upperArcs then N.finCap e else 0 := by
    have hnotInd : e ∉ P.basicIndepArcs := fun h ↦
      hnotB (P.basicIndepArcs_union_basicInterdepArcs ▸ Finset.mem_union_left _ h)
    have hnotInt : e ∉ P.basicInterdepArcs := fun h ↦
      hnotB (P.basicIndepArcs_union_basicInterdepArcs ▸ Finset.mem_union_right _ h)
    simp only [x₀, hnotInd, hnotInt, ↓reduceDIte]
  have hbasic₀ : P.IsBasicAssignment x₀ s₀ := by
    rw [P.isBasicAssignment_iff_lower_upper]
    refine ⟨fun e he ↦ ?_, fun t ht ↦ ?_, fun e he ↦ ?_⟩
    · rw [hx₀_nonbasic (Finset.disjoint_right.mp P.disjoint_basicArcs_lowerArcs he)]
      simp only [Finset.disjoint_left.mp P.disjoint_lowerArcs_upperArcs he, ↓reduceIte]
    · simp only [s₀, (P.inr_mem_L_iff_notMem_basicSlacks t).mp ht, ↓reduceDIte]
    · rw [hx₀_nonbasic (Finset.disjoint_right.mp P.disjoint_basicArcs_upperArcs he)]
      simp only [he, ↓reduceIte]
  have hvec₀ : P.basicInterdepVec x₀ s₀ = x_tilde := by
    ext (e | t)
    · rw [P.basicInterdepVec_inl]; exact hx₀_interdep e
    · rw [P.basicInterdepVec_inr]; simp only [s₀, t.2, ↓reduceDIte]
  have hfeas₀ : N.constraintMatrix *ᵥ Sum.elim x₀ s₀ = N.rhs := by
    rw [N.constraintMatrix_mulVec_elim_eq_rhs_iff]
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [P.incMatrix_mulVec_eq_supply_iff_submatrix_mulVec hbasic₀]
      rw [show (fun e : P.basicIndepArcs ↦ x₀ e.1) = y from funext hx₀_indep,
        show (fun e : P.basicInterdepArcs ↦ x₀ e.1) = fun e ↦ x_tilde (.inl e) from
          funext hx₀_interdep, hy]
    · rw [P.linking_eq_beta_iff_interdepNetReq C₀ hbasic₀ t, hvec₀]
      simpa [netReqVec_inr] using congrFun hsol (.inr t)
  refine ⟨(x₀, s₀), ⟨hbasic₀, hvec₀, hfeas₀⟩, ?_⟩
  rintro ⟨x, s⟩ ⟨hbasic, hvec, hfeas⟩
  dsimp only at hbasic hvec hfeas ⊢
  rcases (N.constraintMatrix_mulVec_elim_eq_rhs_iff x s).mp hfeas with ⟨hflow, _⟩
  have hx_interdep (e : P.basicInterdepArcs) : x e.1 = x_tilde (.inl e) := by
    simpa [basicInterdepVec_inl] using congrFun hvec (.inl e)
  have hy_eq : (fun e : P.basicIndepArcs ↦ x e.1) = y := by
    apply hy_uniq
    rw [(P.incMatrix_mulVec_eq_supply_iff_submatrix_mulVec hbasic).mp hflow,
      show (fun e : P.basicInterdepArcs ↦ x e.1) = fun e ↦ x_tilde (.inl e) from
        funext hx_interdep]
  refine Prod.ext (funext fun e ↦ ?_) (funext fun t ↦ ?_)
  · dsimp only
    by_cases h₁ : e ∈ P.basicIndepArcs
    · rw [hx₀_indep ⟨e, h₁⟩]; exact congrFun hy_eq ⟨e, h₁⟩
    · by_cases h₂ : e ∈ P.basicInterdepArcs
      · exact (hx_interdep ⟨e, h₂⟩).trans (hx₀_interdep ⟨e, h₂⟩).symm
      · have hnotB : e ∉ P.basicArcs := fun heB ↦ by
          rw [← P.basicIndepArcs_union_basicInterdepArcs, Finset.mem_union] at heB
          exact heB.elim h₁ h₂
        rw [hbasic.flow_of_notMem_basicArcs hnotB, hx₀_nonbasic hnotB]
  · dsimp only
    by_cases ht : t ∈ P.basicSlacks
    · have heq : s t = x_tilde (.inr ⟨t, ht⟩) := by
        simpa [basicInterdepVec_inr] using congrFun hvec (.inr ⟨t, ht⟩)
      simp only [s₀, ht, ↓reduceDIte]; exact heq
    · rw [hbasic.slack_eq_zero_of_notMem_basicSlacks ht]
      simp only [s₀, ht, ↓reduceDIte]

/-- On any valid basis `P.IsValidBasis` (with `Nonempty V`), the `r × r` linear system
`(P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀` has a unique solution `x_tilde`. -/
theorem existsUnique_mulVec_basisDMatrix_eq_netReqVec (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    ∃! x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ,
      (P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀ :=
  (P.bijective_mulVec_basisDMatrix hvalid C₀).existsUnique (P.netReqVec C₀)

/-- On any valid basis `P.IsValidBasis` (with `Nonempty V`), for any basic primal solution
`(x, s)` and any vector `x_tilde`, `P.basicInterdepVec x s = x_tilde` if and only if
`(P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀`. -/
theorem basicInterdepVec_eq_iff_mulVec_eq_netReqVec (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {x : E → ℝ} {s : I → ℝ} (hbasic : P.IsBasicAssignment x s)
    (hfeas : N.constraintMatrix *ᵥ Sum.elim x s = N.rhs)
    (x_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ) :
    P.basicInterdepVec x s = x_tilde ↔ (P.basisDMatrix C₀) *ᵥ x_tilde = P.netReqVec C₀ :=
  ⟨fun h ↦ h ▸ P.mulVec_basicInterdepVec_eq_netReqVec C₀ hbasic hfeas, fun hsol ↦
    (P.bijective_mulVec_basisDMatrix hvalid C₀).injective
      ((P.mulVec_basicInterdepVec_eq_netReqVec C₀ hbasic hfeas).trans hsol.symm)⟩

/-- Existence and uniqueness of the full basic primal solution `(x, s)` on every valid basis
`P.IsValidBasis` (with `Nonempty V`). -/
theorem existsUnique_basicSolution_of_isValidBasis (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) :
    ∃! xs : (E → ℝ) × (I → ℝ),
      P.IsBasicAssignment xs.1 xs.2 ∧ N.constraintMatrix *ᵥ Sum.elim xs.1 xs.2 = N.rhs := by
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C₀ := (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v₀ (Set.mem_univ v₀)
  obtain ⟨x_tilde, hx_tilde, hx_tilde_uniq⟩ :=
    P.existsUnique_mulVec_basisDMatrix_eq_netReqVec hvalid C₀
  obtain ⟨xs₀, ⟨hbasic₀, _, hfeas₀⟩, hxs₀_uniq⟩ :=
    P.existsUnique_basicIndepFlows_of_mulVec_eq_netReqVec hforest C₀ hx_tilde
  refine ⟨xs₀, ⟨hbasic₀, hfeas₀⟩, fun xs ⟨hbasic, hfeas⟩ ↦ ?_⟩
  have hvec : P.basicInterdepVec xs.1 xs.2 = x_tilde :=
    hx_tilde_uniq _ (P.mulVec_basicInterdepVec_eq_netReqVec C₀ hbasic hfeas)
  exact hxs₀_uniq xs ⟨hbasic, hvec, hfeas⟩

end BasisPartition

end LidNetwork

end Papers.arxiv_2102_05248
