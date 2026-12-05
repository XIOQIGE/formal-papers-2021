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

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced Cost Calculation, Potential Correction, and Simplex Optimality

Dual potential calculation, reduced dual linear systems, incremental component-merge updates, and
global simplex optimality for `LIDM` / `LIDM-B` from Hemanshu Kaul and Adam Rumpf, *A Linear Input
Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2` (*EJOR* 302(2):781–797, 2022),
formalized under standard Lean axioms.

## Main declarations

- `LidNetwork`: `shiftComponentPotential`, `reducedCost_shiftTargetComponent_insert_eq_zero`,
  `reducedCost_shiftSourceComponent_insert_eq_zero`, `reducedCost_eq_zero_of_subset`,
  `obj_sub_obj_eq_reducedCost_dotProduct`.
- `LidNetwork.BasisPartition`: `existsUnique_initialNodePotentials_of_isForest`,
  `basicInterdepReducedCost`, `correctedNodePotential`, `correctedInterdepPotential`,
  `literalCorrectedInterdepPotential`, `reducedCost_correctedPotential_eq_zero_of_mulVec_eq`,
  `reducedCost_literalCorrected_eq_zero_of_zero_interdep`,
  `existsUnique_correction_of_isValidBasis`, `exists_zero_basic_reducedCost_of_isValidBasis`,
  `basisDMatrix_transpose_mulVec_eq_iff_reducedDMatrix`,
  `existsUnique_reducedCorrection_of_isValidBasis`, `isOptimal_of_reducedCost_conditions`.
- Counterexample: `counterexampleLidNetwork`, `counterexampleBasis`,
  `exists_nonzero_reducedCost_literalCorrected`.

## Source correspondence & errata

- `sec_simplex.tex` (`\label{subsec:reducedcosts}`, lines 20–44, eqs. `\ref{eqn:corrected1}`–
  `\ref{eqn:corrected3}`, `\label{prop:dsigma}`) and `app_basis.tex` (`\label{app:dhat}`).
- Erratum: `sec_simplex.tex` line 20 allows arbitrary initial `\pi_{ij}^{kl}` on nonbasic slacks,
  while eq. `\ref{eqn:corrected3}` writes `\tilde{\pi}_{ij}^{kl} := \sigma_{ij}^{kl}` instead of
  `\pi_{ij}^{kl} + \sigma_{ij}^{kl}`. Both agree when `\pi_I = 0`, whereas nonzero `\pi_I` on a
  nonbasic slack leaves a nonzero basic reduced cost under literal replacement
  (`exists_nonzero_reducedCost_literalCorrected` on `counterexampleLidNetwork`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-! ### 1. Incremental Component-Shift Node Potentials and Reduced-Cost Decomposition -/

/-- Node potential adding `δ` to every vertex in component `C` of `N.arcSubgraph S`. -/
noncomputable def shiftComponentPotential (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (π_V : V → ℝ) (δ : ℝ) (v : V) : ℝ := by
  classical exact π_V v + if v ∈ V(C.1) then δ else 0
theorem shiftComponentPotential_apply (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) [DecidablePred (· ∈ V(C.1))]
    (π_V : V → ℝ) (δ : ℝ) (v : V) :
    N.shiftComponentPotential S C π_V δ v = π_V v + if v ∈ V(C.1) then δ else 0 := by
  classical simp only [shiftComponentPotential]; split_ifs <;> rfl
@[simp] theorem shiftComponentPotential_of_mem (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (π_V : V → ℝ) (δ : ℝ) {v : V} (hv : v ∈ V(C.1)) :
    N.shiftComponentPotential S C π_V δ v = π_V v + δ := by
  classical simp [shiftComponentPotential_apply, hv]
@[simp] theorem shiftComponentPotential_of_notMem (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (π_V : V → ℝ) (δ : ℝ) {v : V} (hv : v ∉ V(C.1)) :
    N.shiftComponentPotential S C π_V δ v = π_V v := by
  classical simp [shiftComponentPotential_apply, hv]

private lemma shiftComponentPotential_sub_eq (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (π_V : V → ℝ) (δ : ℝ) (e : E) :
    N.shiftComponentPotential S C π_V δ (N.graph.src e) -
        N.shiftComponentPotential S C π_V δ (N.graph.tgt e) =
      (π_V (N.graph.src e) - π_V (N.graph.tgt e)) + δ * N.treeDelta S C e := by
  classical simp only [shiftComponentPotential_apply, treeDelta_apply]; split_ifs <;> ring

/-- Shifting potentials on a component `C` of `N.arcSubgraph S` preserves reduced costs on `S`. -/
theorem reducedCost_shiftComponentPotential_of_mem (N : LidNetwork V E I) {S : Finset E}
    (C : (N.arcSubgraph S).ConnectedComponent) (π_V : V → ℝ) (π_I : I → ℝ) (δ : ℝ)
    {e : E} (he : e ∈ S) :
    N.reducedCost (N.shiftComponentPotential S C π_V δ) π_I (.inl e) =
      N.reducedCost π_V π_I (.inl e) := by
  rw [N.reducedCost_inl, N.reducedCost_inl, N.shiftComponentPotential_sub_eq,
    N.treeDelta_eq_zero_of_mem C he, mul_zero, add_zero]

/-- Shifting potentials on target component `C_tgt` by `(π_V (src e₀) - cost e₀) - π_V (tgt e₀)`
when independent arc `e₀` merges `C_src ≠ C_tgt` yields zero reduced cost on `insert e₀ S`. -/
theorem reducedCost_shiftTargetComponent_insert_eq_zero [DecidableEq E] (N : LidNetwork V E I)
    {S : Finset E} {e₀ : E} (he₀ : N.IsIndepArc e₀)
    {C_src C_tgt : (N.arcSubgraph S).ConnectedComponent} (hne : C_src ≠ C_tgt)
    (hsrc : N.graph.src e₀ ∈ V(C_src.1)) (htgt : N.graph.tgt e₀ ∈ V(C_tgt.1))
    {π_V : V → ℝ} {π_I : I → ℝ} (hS : ∀ e ∈ S, N.reducedCost π_V π_I (.inl e) = 0) :
    ∀ e ∈ insert e₀ S, N.reducedCost (N.shiftComponentPotential S C_tgt π_V
      ((π_V (N.graph.src e₀) - N.cost e₀) - π_V (N.graph.tgt e₀))) π_I (.inl e) = 0 := by
  have hnot : N.graph.src e₀ ∉ V(C_tgt.1) := fun hm ↦
    hne ((Graph.ConnectedComponent.eq_connectedComponentOf hsrc).trans
      (Graph.ConnectedComponent.eq_connectedComponentOf hm).symm)
  intro e he; rcases Finset.mem_insert.mp he with rfl | heS
  · rw [N.reducedCost_of_isIndepArc _ _ he₀,
      N.shiftComponentPotential_of_notMem S C_tgt π_V _ hnot,
      N.shiftComponentPotential_of_mem S C_tgt π_V _ htgt]; ring
  · rw [N.reducedCost_shiftComponentPotential_of_mem C_tgt π_V π_I _ heS]; exact hS e heS

/-- Shifting potentials on source component `C_src` by `(π_V (tgt e₀) + cost e₀) - π_V (src e₀)`
when independent arc `e₀` merges `C_src ≠ C_tgt` yields zero reduced cost on `insert e₀ S`. -/
theorem reducedCost_shiftSourceComponent_insert_eq_zero [DecidableEq E] (N : LidNetwork V E I)
    {S : Finset E} {e₀ : E} (he₀ : N.IsIndepArc e₀)
    {C_src C_tgt : (N.arcSubgraph S).ConnectedComponent} (hne : C_src ≠ C_tgt)
    (hsrc : N.graph.src e₀ ∈ V(C_src.1)) (htgt : N.graph.tgt e₀ ∈ V(C_tgt.1))
    {π_V : V → ℝ} {π_I : I → ℝ} (hS : ∀ e ∈ S, N.reducedCost π_V π_I (.inl e) = 0) :
    ∀ e ∈ insert e₀ S, N.reducedCost (N.shiftComponentPotential S C_src π_V
      ((π_V (N.graph.tgt e₀) + N.cost e₀) - π_V (N.graph.src e₀))) π_I (.inl e) = 0 := by
  have hnot : N.graph.tgt e₀ ∉ V(C_src.1) := fun hm ↦
    hne ((Graph.ConnectedComponent.eq_connectedComponentOf hm).trans
      (Graph.ConnectedComponent.eq_connectedComponentOf htgt).symm)
  intro e he; rcases Finset.mem_insert.mp he with rfl | heS
  · rw [N.reducedCost_of_isIndepArc _ _ he₀,
      N.shiftComponentPotential_of_mem S C_src π_V _ hsrc,
      N.shiftComponentPotential_of_notMem S C_src π_V _ hnot]; ring
  · rw [N.reducedCost_shiftComponentPotential_of_mem C_src π_V π_I _ heS]; exact hS e heS

/-- Deleting arcs (`S' ⊆ S`) preserves zero reduced costs without recomputing node potentials. -/
theorem reducedCost_eq_zero_of_subset (N : LidNetwork V E I) {S' S : Finset E} (hsub : S' ⊆ S)
    {π_V : V → ℝ} {π_I : I → ℝ} (hS : ∀ e ∈ S, N.reducedCost π_V π_I (.inl e) = 0) :
    ∀ e ∈ S', N.reducedCost π_V π_I (.inl e) = 0 :=
  fun e he ↦ hS e (hsub he)

/-- Along any right-nullspace vector `z` of `N.constraintMatrix`, extended-cost and reduced-cost
inner products coincide for arbitrary potentials `(π_V, π_I)`. -/
theorem extCost_dotProduct_eq_reducedCost_dotProduct_of_mulVec_eq_zero (N : LidNetwork V E I)
    (π_V : V → ℝ) (π_I : I → ℝ) {z : Var E I → ℝ} (hz : N.constraintMatrix *ᵥ z = 0) :
    N.extCost ⬝ᵥ z = N.reducedCost π_V π_I ⬝ᵥ z := by
  rw [N.reducedCost_def, sub_dotProduct, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero,
    sub_zero]

/-- Fundamental reduced-cost objective decomposition for any pairs `(x, s)` and `(x', s')`
satisfying the equality constraints of `LIDM-B`. -/
theorem obj_sub_obj_eq_reducedCost_dotProduct (N : LidNetwork V E I) {x x' : E → ℝ} {s s' : I → ℝ}
    (hx : N.constraintMatrix *ᵥ Sum.elim x s = N.rhs)
    (hx' : N.constraintMatrix *ᵥ Sum.elim x' s' = N.rhs) (π_V : V → ℝ) (π_I : I → ℝ) :
    N.obj x' - N.obj x = N.reducedCost π_V π_I ⬝ᵥ (Sum.elim x' s' - Sum.elim x s) := by
  have hz : N.constraintMatrix *ᵥ (Sum.elim x' s' - Sum.elim x s) = 0 := by
    rw [Matrix.mulVec_sub, hx', hx, sub_self]
  rw [← N.extCost_dotProduct_eq_reducedCost_dotProduct_of_mulVec_eq_zero π_V π_I hz,
    dotProduct_sub, N.extCost_dotProduct_elim, N.extCost_dotProduct_elim]

namespace BasisPartition

variable {N : LidNetwork V E I}

/-! ### 2. Initial Tree Potentials and Potential Correction via `Dᵀ *ᵥ σ = c^π` -/

/-- Whenever `N.arcSubgraph P.basicIndepArcs` is a forest, prescribed component root potentials
`π_root` and initial interdependence potentials `π_I` vanishing on `P.basicSlacks` uniquely
determine `π_V` achieving zero reduced cost on all basic independent arcs and basic slacks. -/
theorem existsUnique_initialNodePotentials_of_isForest (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    {root : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ V(C.1))
    (π_root : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent → ℝ)
    (π_I : I → ℝ) (hπ_I : ∀ t ∈ P.basicSlacks, π_I t = 0) :
    ∃! π_V : V → ℝ, (∀ C, π_V (root C) = π_root C) ∧
      (∀ e ∈ P.basicIndepArcs, N.reducedCost π_V π_I (.inl e) = 0) ∧
      (∀ t ∈ P.basicSlacks, N.reducedCost π_V π_I (.inr t) = 0) := by
  obtain ⟨π_V, ⟨hπ_root, hπ_diff⟩, huniq⟩ := N.existsUnique_potentials_of_isForest hforest hroot
    π_root fun e : P.basicIndepArcs ↦ N.cost e.1
  refine ⟨π_V, ⟨hπ_root, fun e he ↦ ?_, fun t ht ↦ ?_⟩,
    fun π' ⟨hπ'_root, hπ'_indep, _⟩ ↦ huniq π' ⟨hπ'_root, fun ⟨e, he⟩ ↦ ?_⟩⟩
  · rw [N.reducedCost_of_isIndepArc π_V π_I (((P.mem_basicIndepArcs e).mp he).2),
      hπ_diff ⟨e, he⟩, sub_self]
  · rw [N.reducedCost_inr, hπ_I t ht, neg_zero]
  · have hrc := hπ'_indep e he
    rw [N.reducedCost_of_isIndepArc π' π_I (((P.mem_basicIndepArcs e).mp he).2)] at hrc; linarith

/-- Subvector `c^π` of initial reduced costs on basic interdependent arcs and basic slacks. -/
noncomputable def basicInterdepReducedCost (P : N.BasisPartition) (π_V : V → ℝ) (π_I : I → ℝ) :
    P.basicInterdepArcs ⊕ P.basicSlacks → ℝ :=
  Sum.elim (fun e ↦ N.reducedCost π_V π_I (.inl e.1)) (fun s ↦ N.reducedCost π_V π_I (.inr s.1))
theorem basicInterdepReducedCost_def (P : N.BasisPartition) (π_V : V → ℝ) (π_I : I → ℝ) :
    P.basicInterdepReducedCost π_V π_I = Sum.elim (fun e ↦ N.reducedCost π_V π_I (.inl e.1))
      (fun s ↦ N.reducedCost π_V π_I (.inr s.1)) := by rfl
@[simp] theorem basicInterdepReducedCost_inl (P : N.BasisPartition) (π_V : V → ℝ) (π_I : I → ℝ)
    (e : P.basicInterdepArcs) :
    P.basicInterdepReducedCost π_V π_I (.inl e) = N.reducedCost π_V π_I (.inl e.1) := by rfl
@[simp] theorem basicInterdepReducedCost_inr (P : N.BasisPartition) (π_V : V → ℝ) (π_I : I → ℝ)
    (s : P.basicSlacks) :
    P.basicInterdepReducedCost π_V π_I (.inr s) = N.reducedCost π_V π_I (.inr s.1) := by rfl

/-- Corrected node potential adding `σ (.inl C)` on every component `C ≠ C₀` and `0` on `C₀`. -/
noncomputable def correctedNodePotential (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (v : V) : ℝ := by
  classical
  exact π_V v +
    if h : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∈
        P.otherComponents C₀ then
      σ (.inl ⟨(N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v), h⟩)
    else 0

theorem correctedNodePotential_apply (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    [DecidablePred (· ∈ P.otherComponents C₀)]
    (π_V : V → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (v : V) :
    P.correctedNodePotential C₀ π_V σ v = π_V v +
      if h : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∈
          P.otherComponents C₀ then
        σ (.inl ⟨(N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v), h⟩)
      else 0 := by
  classical simp only [correctedNodePotential]; split_ifs <;> rfl

@[simp] theorem correctedNodePotential_of_mem_omitted (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) {v : V} (hv : v ∈ V(C₀.1)) :
    P.correctedNodePotential C₀ π_V σ v = π_V v := by
  classical
  have hcomp : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) = C₀ :=
    (Graph.ConnectedComponent.eq_connectedComponentOf hv).symm
  have hnot : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∉
      P.otherComponents C₀ := by rw [hcomp, P.mem_otherComponents]; exact not_not.mpr rfl
  simp only [correctedNodePotential, dite_eq_right hnot, add_zero]

theorem correctedNodePotential_of_mem_otherComponents (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ)
    (C : P.otherComponents C₀) {v : V} (hv : v ∈ V(C.1.1)) :
    P.correctedNodePotential C₀ π_V σ v = π_V v + σ (.inl C) := by
  classical
  have hcomp : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) = C.1 :=
    (Graph.ConnectedComponent.eq_connectedComponentOf hv).symm
  have hmem : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∈
      P.otherComponents C₀ := hcomp ▸ C.2
  simp only [correctedNodePotential, dite_eq_left hmem]
  exact congrArg (fun x ↦ π_V v + σ (.inl x)) (Subtype.ext hcomp)

section ImplicitComponent

variable (P : N.BasisPartition) {C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}

/-- Additive corrected interdependence potential `t ↦ π_I t + σ (.inr t)`. -/
def correctedInterdepPotential (π_I : I → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (t : I) : ℝ :=
  π_I t + σ (.inr t)
theorem correctedInterdepPotential_def (π_I : I → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    P.correctedInterdepPotential π_I σ = fun t ↦ π_I t + σ (.inr t) := by rfl
@[simp, grind =] theorem correctedInterdepPotential_apply (π_I : I → ℝ)
    (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (t : I) :
    P.correctedInterdepPotential π_I σ t = π_I t + σ (.inr t) := by rfl

/-- Literal replacement interdependence potential `t ↦ σ (.inr t)`. -/
def literalCorrectedInterdepPotential (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (t : I) : ℝ :=
  σ (.inr t)
theorem literalCorrectedInterdepPotential_def (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    P.literalCorrectedInterdepPotential σ = fun t ↦ σ (.inr t) := by rfl
@[simp, grind =] theorem literalCorrectedInterdepPotential_apply
    (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (t : I) :
    P.literalCorrectedInterdepPotential σ t = σ (.inr t) := by rfl
@[simp] theorem correctedInterdepPotential_zero (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    P.correctedInterdepPotential 0 σ = P.literalCorrectedInterdepPotential σ := by ext t; simp

end ImplicitComponent

private lemma correctedNodePotential_sub_eq (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (e : E) :
    P.correctedNodePotential C₀ π_V σ (N.graph.src e) -
        P.correctedNodePotential C₀ π_V σ (N.graph.tgt e) =
      (π_V (N.graph.src e) - π_V (N.graph.tgt e)) +
        ∑ C : P.otherComponents C₀, N.treeDelta P.basicIndepArcs C.1 e * σ (.inl C) := by
  classical
  have hpt (v : V) :
      (if h : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∈
          P.otherComponents C₀ then
        σ (.inl ⟨(N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v), h⟩)
      else 0) =
        ∑ C : P.otherComponents C₀, (if v ∈ V(C.1.1) then (1 : ℝ) else 0) * σ (.inl C) := by
    by_cases hv : (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v) ∈
        P.otherComponents C₀
    · rw [dite_eq_left hv, Finset.sum_eq_single ⟨_, hv⟩]
      · have hmem :
            v ∈ V(((N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v)).1) :=
          Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ v)
        simp [hmem]
      · rintro ⟨C, hC⟩ _ hne
        simp [show v ∉ V(C.1) from fun hm ↦
          hne (Subtype.ext (Graph.ConnectedComponent.eq_connectedComponentOf hm))]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hv, eq_comm]
      refine Finset.sum_eq_zero fun ⟨C, hC⟩ _ ↦ ?_
      have hnot : v ∉ V(C.1) := fun hm ↦ by
        rw [← Graph.ConnectedComponent.eq_connectedComponentOf hm] at hv; exact hv hC
      simp [hnot]
  simp only [correctedNodePotential, treeDelta_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← hpt (N.graph.src e), ← hpt (N.graph.tgt e)]; ring

private lemma basisDMatrix_transpose_mulVec_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (e : P.basicInterdepArcs) :
    ((P.basisDMatrix C₀)ᵀ *ᵥ σ) (.inl e) =
      (∑ C : P.otherComponents C₀, N.treeDelta P.basicIndepArcs C.1 e.1 * σ (.inl C)) +
        ((fun t ↦ σ (.inr t)) ᵥ* N.linkingMatrix) e.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    basisDMatrix_apply₁₁, basisDMatrix_apply₂₁, Matrix.vecMul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Row of `(P.basisDMatrix C₀)ᵀ *ᵥ σ` indexed by a basic slack `s` equals `σ (.inr s.1)`. -/
@[simp] theorem basisDMatrix_transpose_mulVec_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (σ : (P.otherComponents C₀ ⊕ I) → ℝ) (s : P.basicSlacks) :
    ((P.basisDMatrix C₀)ᵀ *ᵥ σ) (.inr s) = σ (.inr s.1) := by
  classical simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    basisDMatrix_apply₁₂, zero_mul, Finset.sum_const_zero, zero_add, basisDMatrix_apply₂₂,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- When `π_I` vanishes on `P.basicSlacks`, solving `Dᵀ *ᵥ σ = c^π` yields `σ (.inr s.1) = 0` on
all basic slacks `s : P.basicSlacks`. -/
theorem sigma_inr_eq_zero_of_mulVec_eq (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {π_V : V → ℝ} {π_I : I → ℝ} {σ : (P.otherComponents C₀ ⊕ I) → ℝ}
    (hSlacks : ∀ t ∈ P.basicSlacks, π_I t = 0)
    (hD : (P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V π_I) (s : P.basicSlacks) :
    σ (.inr s.1) = 0 := by
  have hs := congrFun hD (.inr s)
  rw [P.basisDMatrix_transpose_mulVec_inr, P.basicInterdepReducedCost_inr, N.reducedCost_inr,
    hSlacks s.1 s.2, neg_zero] at hs; exact hs

/-- If `π_V` and `π_I` give zero reduced cost on `P.basicIndepArcs` and `σ` solves
`(P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V π_I`, then the corrected potentials
yield zero reduced cost on every basic variable `v ∈ P.B`. -/
theorem reducedCost_correctedPotential_eq_zero_of_mulVec_eq (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {π_V : V → ℝ} {π_I : I → ℝ} {σ : (P.otherComponents C₀ ⊕ I) → ℝ}
    (hIndep : ∀ e ∈ P.basicIndepArcs, N.reducedCost π_V π_I (.inl e) = 0)
    (hD : (P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V π_I) :
    ∀ v ∈ P.B,
      N.reducedCost (P.correctedNodePotential C₀ π_V σ) (P.correctedInterdepPotential π_I σ) v =
        0 := by
  rintro (e | t) hv
  · by_cases he : N.IsIndepArc e
    · have heB : e ∈ P.basicIndepArcs := (P.mem_basicIndepArcs e).mpr ⟨hv, he⟩
      rw [N.reducedCost_of_isIndepArc _ _ he, P.correctedNodePotential_sub_eq,
        Finset.sum_eq_zero fun C _ ↦ by rw [N.treeDelta_eq_zero_of_mem C.1 heB, zero_mul],
        add_zero, ← N.reducedCost_of_isIndepArc _ π_I he]
      exact hIndep e heB
    · have hinter : N.IsInterdepArc e := by rwa [N.isIndepArc_iff, not_not] at he
      let eB : P.basicInterdepArcs := ⟨e, (P.mem_basicInterdepArcs e).mpr ⟨hv, hinter⟩⟩
      have heD := congrFun hD (.inl eB)
      have hvec : (P.correctedInterdepPotential π_I σ ᵥ* N.linkingMatrix) e =
          (π_I ᵥ* N.linkingMatrix) e + ((fun t ↦ σ (.inr t)) ᵥ* N.linkingMatrix) e := by
        change ((π_I + fun t ↦ σ (.inr t)) ᵥ* N.linkingMatrix) e = _
        rw [Matrix.add_vecMul, Pi.add_apply]
      rw [P.basicInterdepReducedCost_inl, N.reducedCost_inl, P.basisDMatrix_transpose_mulVec_inl]
        at heD
      rw [N.reducedCost_inl, P.correctedNodePotential_sub_eq, hvec]; change _ = _ at heD; linarith
  · let sB : P.basicSlacks := ⟨t, (P.mem_basicSlacks t).mpr hv⟩
    have hsD := congrFun hD (.inr sB)
    rw [P.basisDMatrix_transpose_mulVec_inr, P.basicInterdepReducedCost_inr,
      N.reducedCost_inr] at hsD
    rw [N.reducedCost_inr, P.correctedInterdepPotential_apply]
    change -(π_I t + σ (.inr sB.1)) = 0; linarith

/-- Under zero initial interdependence potentials (`π_I = 0`), solving `Dᵀ *ᵥ σ = c^π` makes the
literal replacement `P.literalCorrectedInterdepPotential σ` yield zero reduced cost on `P.B`. -/
theorem reducedCost_literalCorrected_eq_zero_of_zero_interdep (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {π_V : V → ℝ} {σ : (P.otherComponents C₀ ⊕ I) → ℝ}
    (hIndep : ∀ e ∈ P.basicIndepArcs, N.reducedCost π_V 0 (.inl e) = 0)
    (hD : (P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V 0) :
    ∀ v ∈ P.B, N.reducedCost (P.correctedNodePotential C₀ π_V σ)
      (P.literalCorrectedInterdepPotential σ) v = 0 := by
  rw [← P.correctedInterdepPotential_zero σ]
  exact P.reducedCost_correctedPotential_eq_zero_of_mulVec_eq C₀ hIndep hD

/-- Existence and uniqueness of `σ` solving `Dᵀ *ᵥ σ = c^π` on any valid basis. -/
theorem existsUnique_correction_of_isValidBasis (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (π_I : I → ℝ) :
    ∃! σ : (P.otherComponents C₀ ⊕ I) → ℝ,
      (P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V π_I :=
  (P.bijective_mulVec_transpose_basisDMatrix hvalid C₀).existsUnique _

/-- On any valid basis `P.IsValidBasis` (with `Nonempty V`), there exist potentials `(π_V, π_I)`
yielding zero reduced cost on every basic variable `v ∈ P.B`. -/
theorem exists_zero_basic_reducedCost_of_isValidBasis (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) :
    ∃ (π_V : V → ℝ) (π_I : I → ℝ), ∀ v ∈ P.B, N.reducedCost π_V π_I v = 0 := by
  classical
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  obtain ⟨π_V₀, ⟨_, hIndep, _⟩, _⟩ := P.existsUnique_initialNodePotentials_of_isForest
    (P.isForest_basicIndepArcs_of_rank_eq hcard hrank)
    (fun C ↦ Classical.choose_spec C.property.nonempty) 0 0 (fun _ _ ↦ rfl)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C₀ := (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v₀ (Set.mem_univ v₀)
  obtain ⟨σ, hσ, _⟩ := P.existsUnique_correction_of_isValidBasis hvalid C₀ π_V₀ 0
  exact ⟨P.correctedNodePotential C₀ π_V₀ σ, P.correctedInterdepPotential 0 σ,
    P.reducedCost_correctedPotential_eq_zero_of_mulVec_eq C₀ hIndep hσ⟩

/-! ### 3. Reduced Dual System over `\hat{D}` and Global Simplex Optimality -/

section ReducedSubvectors

variable (P : N.BasisPartition) {C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}

/-- Subvector `\hat{σ}` retaining `P.otherComponents C₀` and `P.tightInterdeps`. -/
def reducedCorrectionSubvec (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ :=
  Sum.elim (fun C ↦ σ (.inl C)) (fun t ↦ σ (.inr t.1))
theorem reducedCorrectionSubvec_def (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    P.reducedCorrectionSubvec σ = Sum.elim (fun C ↦ σ (.inl C)) (fun t ↦ σ (.inr t.1)) := by rfl
@[simp] theorem reducedCorrectionSubvec_inl (σ : (P.otherComponents C₀ ⊕ I) → ℝ)
    (C : P.otherComponents C₀) : P.reducedCorrectionSubvec σ (.inl C) = σ (.inl C) := by rfl
@[simp] theorem reducedCorrectionSubvec_inr (σ : (P.otherComponents C₀ ⊕ I) → ℝ)
    (t : P.tightInterdeps) : P.reducedCorrectionSubvec σ (.inr t) = σ (.inr t.1) := by rfl

/-- Zero-extension of `σ_hat` setting `0` on `P.basicSlacks`. -/
noncomputable def extendReducedCorrection
    (σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ) :
    (P.otherComponents C₀ ⊕ I) → ℝ := by
  classical exact Sum.elim (fun C ↦ σ_hat (.inl C)) fun t ↦
    if ht : t ∈ P.basicSlacks then 0 else σ_hat (.inr ⟨t, (P.mem_tightInterdeps t).mpr ht⟩)
@[simp] theorem extendReducedCorrection_inl
    (σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ) (C : P.otherComponents C₀) :
    P.extendReducedCorrection σ_hat (.inl C) = σ_hat (.inl C) := by
  classical simp only [extendReducedCorrection, Sum.elim_inl]
@[simp] theorem extendReducedCorrection_inr_of_mem_basicSlacks
    (σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ) {t : I} (ht : t ∈ P.basicSlacks) :
    P.extendReducedCorrection σ_hat (.inr t) = 0 := by
  classical simp only [extendReducedCorrection, Sum.elim_inr, dite_eq_left ht]
@[simp] theorem extendReducedCorrection_inr_tight
    (σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ) (t : P.tightInterdeps) :
    P.extendReducedCorrection σ_hat (.inr t.1) = σ_hat (.inr t) := by
  classical simp only [extendReducedCorrection, Sum.elim_inr,
    dite_eq_right ((P.mem_tightInterdeps t.1).mp t.2)]
@[simp] theorem reducedCorrectionSubvec_extendReducedCorrection
    (σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ) :
    P.reducedCorrectionSubvec (P.extendReducedCorrection σ_hat) = σ_hat := by ext (C | t) <;> simp

end ReducedSubvectors

/-- Equivalence between `Dᵀ *ᵥ σ = c^π` and `\hat{D}ᵀ *ᵥ \hat{σ} = \hat{c}^π` with zero
corrections on `P.basicSlacks` whenever `π_I` vanishes on `P.basicSlacks`. -/
theorem basisDMatrix_transpose_mulVec_eq_iff_reducedDMatrix (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {π_V : V → ℝ} {π_I : I → ℝ} (hSlacks : ∀ t ∈ P.basicSlacks, π_I t = 0)
    (σ : (P.otherComponents C₀ ⊕ I) → ℝ) :
    (P.basisDMatrix C₀)ᵀ *ᵥ σ = P.basicInterdepReducedCost π_V π_I ↔
      (∀ s : P.basicSlacks, σ (.inr s.1) = 0) ∧
        (P.reducedDMatrix C₀)ᵀ *ᵥ P.reducedCorrectionSubvec σ =
          fun e : P.basicInterdepArcs ↦ N.reducedCost π_V π_I (.inl e.1) := by
  classical
  have hsum_eq (h0 : ∀ s : P.basicSlacks, σ (.inr s.1) = 0) (e : P.basicInterdepArcs) :
      ((P.basisDMatrix C₀)ᵀ *ᵥ σ) (.inl e) =
        ((P.reducedDMatrix C₀)ᵀ *ᵥ P.reducedCorrectionSubvec σ) e := by
    rw [P.basisDMatrix_transpose_mulVec_inl]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      reducedDMatrix_apply_inl, reducedDMatrix_apply_inr, reducedCorrectionSubvec_inl,
      reducedCorrectionSubvec_inr, Matrix.vecMul]
    congr 1
    have huniv : (Finset.univ : Finset I) = P.tightInterdeps ∪ P.basicSlacks := by
      ext t; simp [mem_tightInterdeps]; tauto
    have hdisj : Disjoint P.tightInterdeps P.basicSlacks :=
      Finset.disjoint_left.mpr fun t ht ↦ (P.mem_tightInterdeps t).mp ht
    have hslack0 : ∑ t ∈ P.basicSlacks, σ (.inr t) * N.linkingMatrix t e.1 = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by rw [h0 ⟨t, ht⟩, zero_mul]
    rw [huniv, Finset.sum_union hdisj, hslack0, add_zero, ← Finset.sum_coe_sort P.tightInterdeps]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun hD ↦ ?_, fun ⟨h0, hred⟩ ↦ ?_⟩
  · have h0 := P.sigma_inr_eq_zero_of_mulVec_eq C₀ hSlacks hD
    exact ⟨h0, funext fun e ↦ by rw [← hsum_eq h0 e]; simpa using congrFun hD (.inl e)⟩
  · ext (e | s)
    · rw [hsum_eq h0 e, P.basicInterdepReducedCost_inl]; exact congrFun hred e
    · rw [P.basisDMatrix_transpose_mulVec_inr, h0 s, P.basicInterdepReducedCost_inr,
        N.reducedCost_inr, hSlacks s.1 s.2, neg_zero]

/-- Solving `\hat{D}ᵀ *ᵥ σ_hat = \hat{c}^π` and extending `σ_hat` by `0` on `P.basicSlacks`
yields zero reduced cost on every basic variable `v ∈ P.B`. -/
theorem reducedCost_extendReducedCorrection_eq_zero (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {π_V : V → ℝ} {π_I : I → ℝ} {σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ}
    (hIndep : ∀ e ∈ P.basicIndepArcs, N.reducedCost π_V π_I (.inl e) = 0)
    (hSlacks : ∀ t ∈ P.basicSlacks, π_I t = 0)
    (hred : (P.reducedDMatrix C₀)ᵀ *ᵥ σ_hat =
      fun e : P.basicInterdepArcs ↦ N.reducedCost π_V π_I (.inl e.1)) :
    ∀ v ∈ P.B, N.reducedCost (P.correctedNodePotential C₀ π_V (P.extendReducedCorrection σ_hat))
      (P.correctedInterdepPotential π_I (P.extendReducedCorrection σ_hat)) v = 0 := by
  apply P.reducedCost_correctedPotential_eq_zero_of_mulVec_eq C₀ hIndep
  rw [P.basisDMatrix_transpose_mulVec_eq_iff_reducedDMatrix C₀ hSlacks]
  exact ⟨fun s ↦ P.extendReducedCorrection_inr_of_mem_basicSlacks σ_hat s.2,
    by rwa [P.reducedCorrectionSubvec_extendReducedCorrection]⟩

/-- Existence and uniqueness of `σ_hat` solving `\hat{D}ᵀ *ᵥ σ_hat = \hat{c}^π` on valid bases. -/
theorem existsUnique_reducedCorrection_of_isValidBasis (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (π_V : V → ℝ) (π_I : I → ℝ) :
    ∃! σ_hat : (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ,
      (P.reducedDMatrix C₀)ᵀ *ᵥ σ_hat =
        fun e : P.basicInterdepArcs ↦ N.reducedCost π_V π_I (.inl e.1) :=
  (P.bijective_mulVec_transpose_reducedDMatrix hvalid C₀).existsUnique _

/-- Global optimality in `LIDM`: if `(x, s)` is a `LIDM-B`-feasible basic solution at `P` and
potentials `(π_V, π_I)` satisfy zero reduced cost on `P.B`, nonnegative reduced cost on `P.L`, and
nonpositive reduced cost on `P.U`, then `N.obj x ≤ N.obj x'` for every `LIDM`-feasible `x'`. -/
theorem isOptimal_of_reducedCost_conditions (P : N.BasisPartition)
    {x : E → ℝ} {s : I → ℝ} (hfeas : N.IsLidBFeasible x s)
    (hL : ∀ v ∈ P.L, Sum.elim x s v = 0) (hU : ∀ e ∈ P.upperArcs, x e = N.finCap e)
    {π_V : V → ℝ} {π_I : I → ℝ} (hrcB : ∀ v ∈ P.B, N.reducedCost π_V π_I v = 0)
    (hrcL : ∀ v ∈ P.L, 0 ≤ N.reducedCost π_V π_I v)
    (hrcU : ∀ v ∈ P.U, N.reducedCost π_V π_I v ≤ 0)
    {x' : E → ℝ} (hfeas' : N.IsLidFeasible x') : N.obj x ≤ N.obj x' := by
  obtain ⟨s', hs'_feas⟩ := (N.isLidFeasible_iff_exists_isLidBFeasible x').mp hfeas'
  rcases (N.isLidBFeasible_iff x s).mp hfeas with ⟨hAx, _, _⟩
  rcases (N.isLidBFeasible_iff x' s').mp hs'_feas with ⟨hAx', hbds', hs'⟩
  have hdiff := N.obj_sub_obj_eq_reducedCost_dotProduct hAx hAx' π_V π_I
  have hnonneg : 0 ≤ N.reducedCost π_V π_I ⬝ᵥ (Sum.elim x' s' - Sum.elim x s) := by
    rw [dotProduct]; refine Finset.sum_nonneg fun v _ ↦ ?_; rw [Pi.sub_apply]
    rcases P.cover v with hvB | hvL | hvU
    · rw [hrcB v hvB, zero_mul]
    · rw [hL v hvL, sub_zero]
      exact mul_nonneg (hrcL v hvL) (by rcases v with e | t; exacts [(hbds' e).1, hs' t])
    · rcases v with e | t
      · have hx'le : x' e ≤ N.finCap e :=
          (N.coe_le_cap_iff_of_ne_top (P.cap_ne_top_of_mem_U hvU) (x' e)).mp (hbds' e).2
        change 0 ≤ N.reducedCost π_V π_I (.inl e) * (x' e - x e)
        rw [hU e ((P.mem_upperArcs e).mpr hvU)]
        exact mul_nonneg_of_nonpos_of_nonpos (hrcU (.inl e) hvU) (sub_nonpos.mpr hx'le)
      · exact (P.slack_notMem_U t hvU).elim
  linarith

end BasisPartition

end LidNetwork

/-! ### 4. Genuine-Carrier Counterexample for Nonzero Nonbasic-Slack Initial Potential -/

/-- Concrete `4`-node, `5`-arc, `1`-interdependence network (`5 > 4 > 1`) with balanced supply
`![3, 1, -1, -3]`, capacities `10`, unit costs `1`, independent spanning tree `{0, 1, 2}`, parent
arc `3 : 0 → 2`, and child arc `4 : 1 → 3` linked by `x 4 ≤ 1 * x 3 + 0`. -/
def counterexampleLidNetwork : LidNetwork (Fin 4) (Fin 5) (Fin 1) where
  graph := { src := ![0, 1, 2, 0, 1], tgt := ![1, 2, 3, 2, 3] }
  supply := ![3, 1, -1, -3]
  sum_supply_eq_zero := by simp [Fin.sum_univ_four]
  cost := fun _ ↦ 1
  cap := fun _ ↦ (10 : ℝ)
  cap_nonneg := fun _ ↦ WithTop.coe_le_coe.mpr (by norm_num)
  parent := fun _ ↦ 3
  child := fun _ ↦ 4
  parent_injective := fun i j _ ↦ Subsingleton.elim i j
  child_injective := fun i j _ ↦ Subsingleton.elim i j
  parent_ne_child := fun _ _ ↦ by decide
  alpha := fun _ ↦ 1
  beta := fun _ ↦ 0
  bound_nonneg := fun _ _ hx _ ↦ by linarith

theorem counterexampleLidNetwork_src :
    counterexampleLidNetwork.graph.src = ![0, 1, 2, 0, 1] := by rfl
theorem counterexampleLidNetwork_tgt :
    counterexampleLidNetwork.graph.tgt = ![1, 2, 3, 2, 3] := by rfl
theorem counterexampleLidNetwork_supply :
    counterexampleLidNetwork.supply = ![3, 1, -1, -3] := by rfl
theorem counterexampleLidNetwork_cap (e : Fin 5) :
    counterexampleLidNetwork.cap e = (10 : ℝ) := by rfl
@[simp] theorem counterexampleLidNetwork_parent (t : Fin 1) :
    counterexampleLidNetwork.parent t = 3 := by rfl
@[simp] theorem counterexampleLidNetwork_child (t : Fin 1) :
    counterexampleLidNetwork.child t = 4 := by rfl
@[simp] theorem counterexampleLidNetwork_alpha (t : Fin 1) :
    counterexampleLidNetwork.alpha t = 1 := by rfl
@[simp] theorem counterexampleLidNetwork_beta (t : Fin 1) :
    counterexampleLidNetwork.beta t = 0 := by rfl

/-- Valid simplex basis on `counterexampleLidNetwork` with `B = {.inl 0, .inl 2, .inl 3, .inl 4}`,
`L = {.inl 1, .inr 0}` (nonbasic slack `0 : Fin 1`), and `U = ∅`. -/
def counterexampleBasis : counterexampleLidNetwork.BasisPartition where
  B := {.inl 0, .inl 2, .inl 3, .inl 4}
  L := {.inl 1, .inr 0}
  U := ∅
  disjoint_BL := by decide
  disjoint_BU := by decide
  disjoint_LU := by decide
  cover := by
    rintro (e | t)
    · fin_cases e <;> decide
    · fin_cases t; decide
  slack_notMem_U := fun _ ↦ by simp
  uncap_notMem_U := fun _ _ ↦ by simp

theorem counterexampleBasis_B :
    counterexampleBasis.B = {.inl 0, .inl 2, .inl 3, .inl 4} := by rfl
theorem counterexampleBasis_L : counterexampleBasis.L = {.inl 1, .inr 0} := by rfl
theorem counterexampleBasis_U : counterexampleBasis.U = ∅ := by rfl

private lemma counterexample_indep_arc (e : Fin 5) :
    counterexampleLidNetwork.IsIndepArc e ↔ (e = 0 ∨ e = 1 ∨ e = 2) := by
  rw [LidNetwork.isIndepArc_iff, LidNetwork.isInterdepArc_iff,
    LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
  fin_cases e <;> simp [counterexampleLidNetwork]

private lemma counterexample_basicIndepArcs_eq :
    counterexampleBasis.basicIndepArcs = ({0, 2} : Finset (Fin 5)) := by
  ext e; rw [LidNetwork.BasisPartition.mem_basicIndepArcs, counterexample_indep_arc]
  fin_cases e <;> decide

private lemma counterexample_basicSlacks_eq : counterexampleBasis.basicSlacks = ∅ := by
  ext t; rw [LidNetwork.BasisPartition.mem_basicSlacks]; fin_cases t; decide

private lemma counterexample_connected_of_path {S : Finset (Fin 5)}
    (h0 : (0 : Fin 5) ∈ S) (h1 : (1 : Fin 5) ∈ S) (h2 : (2 : Fin 5) ∈ S) :
    (counterexampleLidNetwork.arcSubgraph S).Connected := by
  classical
  let _ : Fintype (counterexampleLidNetwork.arcSubgraph S).ConnectedComponent :=
    Fintype.ofFinite _
  have hr {e : Fin 5} (he : e ∈ S) : (counterexampleLidNetwork.arcSubgraph S).Reachable
      (counterexampleLidNetwork.graph.src e) (counterexampleLidNetwork.graph.tgt e) :=
    ((counterexampleLidNetwork.graph.restrictGraph_isLink S e _ _).mpr
      ⟨he, .inl ⟨rfl, rfl⟩⟩).reachable
  let c0 := (counterexampleLidNetwork.arcSubgraph S).connectedComponentOf 0 (Set.mem_univ 0)
  have hall (v : Fin 4) :
      (counterexampleLidNetwork.arcSubgraph S).connectedComponentOf v (Set.mem_univ v) = c0 := by
    fin_cases v
    · rfl
    · exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr (hr h0).symm
    · exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr
        ((hr h0).trans (hr h1)).symm
    · exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr
        (((hr h0).trans (hr h1)).trans (hr h2)).symm
  have hsub : Finset.univ ⊆ ({c0} : Finset _) := fun C _ ↦ by
    obtain ⟨v, rfl⟩ := counterexampleLidNetwork.connectedComponentOf_surjective S C
    exact Finset.mem_singleton.mpr (hall v)
  refine Graph.componentCount_eq_one_iff.mp (le_antisymm ?_ ?_) <;>
    rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
  exacts [(Finset.card_le_card hsub).trans (by simp), Fintype.card_pos_iff.mpr ⟨c0⟩]

/-- `counterexampleLidNetwork` satisfies `5 > 4 > 1`, contains an independent spanning tree
`{0, 1, 2}` (so the network is connected), and is `LIDM-B`-feasible. -/
theorem counterexampleLidNetwork_standing_assumptions :
    Fintype.card (Fin 5) > Fintype.card (Fin 4) ∧ Fintype.card (Fin 4) > Fintype.card (Fin 1) ∧
      (∀ e ∈ ({0, 1, 2} : Finset (Fin 5)), counterexampleLidNetwork.IsIndepArc e) ∧
      (counterexampleLidNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))).IsTree ∧
      (counterexampleLidNetwork.arcSubgraph Finset.univ).Connected ∧
      counterexampleLidNetwork.IsLidBFeasible ![1, 0, 1, 2, 2] ![0] := by
  refine ⟨by decide, by decide, fun e he ↦ ?_, ?_,
    counterexample_connected_of_path (Finset.mem_univ 0) (Finset.mem_univ 1) (Finset.mem_univ 2),
    ?_⟩
  · rw [counterexample_indep_arc]; fin_cases e <;> simp at he ⊢
  · have : Finite V(counterexampleLidNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))) := by
      rw [LidNetwork.vertexSet_arcSubgraph]; infer_instance
    have : Finite E(counterexampleLidNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))) := by
      rw [LidNetwork.edgeSet_arcSubgraph]; infer_instance
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨counterexample_connected_of_path (by decide) (by decide) (by decide), ?_⟩
    rw [LidNetwork.vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card,
      LidNetwork.edgeSet_arcSubgraph, Set.ncard_coe_finset]; decide
  · rw [LidNetwork.isLidBFeasible_iff, LidNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff]
    refine ⟨⟨?_, fun t ↦ by fin_cases t; simp [counterexampleLidNetwork]⟩, fun e ↦ ?_,
      fun t ↦ by fin_cases t; norm_num⟩
    · ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply]
      fin_cases i <;> simp [counterexampleLidNetwork] <;> norm_num
    · change 0 ≤ ![1, 0, 1, 2, 2] e ∧ ((![1, 0, 1, 2, 2] e : ℝ) : WithTop ℝ) ≤ (10 : ℝ)
      fin_cases e <;> exact ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num)⟩

/-- `counterexampleBasis` is a valid simplex basis of `counterexampleLidNetwork`. -/
theorem counterexampleBasis_isValidBasis : counterexampleBasis.IsValidBasis := by
  rw [counterexampleBasis.isValidBasis_iff]
  have hBcard : counterexampleBasis.B.card = 4 := by decide
  refine ⟨hBcard, ?_⟩; trans Fintype.card counterexampleBasis.B
  · rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
      LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
    intro y hy
    let b0 : counterexampleBasis.B := ⟨.inl 0, by decide⟩
    let b2 : counterexampleBasis.B := ⟨.inl 2, by decide⟩
    let b3 : counterexampleBasis.B := ⟨.inl 3, by decide⟩
    let b4 : counterexampleBasis.B := ⟨.inl 4, by decide⟩
    have huniv : (Finset.univ : Finset counterexampleBasis.B) = {b0, b2, b3, b4} := by decide
    have hsum (r : Fin 4 ⊕ Fin 1) : (counterexampleBasis.basisMatrix *ᵥ y) r =
        counterexampleBasis.basisMatrix r b0 * y b0 + (counterexampleBasis.basisMatrix r b2 *
          y b2 + (counterexampleBasis.basisMatrix r b3 * y b3 +
            counterexampleBasis.basisMatrix r b4 * y b4)) := by
      simp only [Matrix.mulVec, dotProduct, huniv]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
    have hr0 := (hsum (.inl 0)).symm.trans (congrFun hy (.inl 0))
    have hr1 := (hsum (.inl 1)).symm.trans (congrFun hy (.inl 1))
    have hr2 := (hsum (.inl 2)).symm.trans (congrFun hy (.inl 2))
    have hri := (hsum (.inr 0)).symm.trans (congrFun hy (.inr 0))
    simp only [LidNetwork.BasisPartition.basisMatrix_apply, b0, b2, b3, b4,
      LidNetwork.constraintMatrix_inl_inl, LidNetwork.incMatrix_apply,
      LidNetwork.constraintMatrix_inr_inl, LidNetwork.linkingMatrix_apply] at hr0 hr1 hr2 hri
    have hst : counterexampleLidNetwork.graph.src = ![0, 1, 2, 0, 1] ∧
        counterexampleLidNetwork.graph.tgt = ![1, 2, 3, 2, 3] := ⟨rfl, rfl⟩
    have hpca : counterexampleLidNetwork.parent 0 = 3 ∧ counterexampleLidNetwork.child 0 = 4 ∧
        counterexampleLidNetwork.alpha 0 = 1 := ⟨rfl, rfl, rfl⟩
    rw [hst.1, hst.2] at hr0 hr1 hr2; rw [hpca.1, hpca.2.1, hpca.2.2] at hri
    norm_num at hr0 hr1 hr2 hri
    have hy0 : y b0 = 0 := by linarith
    have hy2 : y b2 = 0 := by linarith
    have hy3 : y b3 = 0 := by linarith
    have hy4 : y b4 = 0 := by linarith
    ext ⟨e | t, hv⟩
    · fin_cases e <;> first | exact hy0 | exact hy2 | exact hy3 | exact hy4 |
        (simp [counterexampleBasis] at hv)
    · fin_cases t; simp [counterexampleBasis] at hv
  · rw [Fintype.card_coe, hBcard]; decide

/-- On `counterexampleLidNetwork` at `counterexampleBasis` (where slack `0` is nonbasic),
assigning initial potential `![1]` alongside valid tree potentials `![0, -1, 0, -1]` makes the
literal update `literalCorrectedInterdepPotential σ` leave a nonzero basic reduced cost on
`(.inl 3) ∈ counterexampleBasis.B` (whereas `correctedInterdepPotential ![1] σ` gives `0`). -/
theorem exists_nonzero_reducedCost_literalCorrected
    (C₀ : (counterexampleLidNetwork.arcSubgraph
      counterexampleBasis.basicIndepArcs).ConnectedComponent) :
    (∀ e ∈ counterexampleBasis.basicIndepArcs,
      counterexampleLidNetwork.reducedCost ![0, -1, 0, -1] ![1] (.inl e) = 0) ∧
    (∀ t ∈ counterexampleBasis.basicSlacks, (![1] : Fin 1 → ℝ) t = 0) ∧
    ∃ σ : (counterexampleBasis.otherComponents C₀ ⊕ Fin 1) → ℝ,
      (counterexampleBasis.basisDMatrix C₀)ᵀ *ᵥ σ =
        counterexampleBasis.basicInterdepReducedCost ![0, -1, 0, -1] ![1] ∧
      (∀ σ', (counterexampleBasis.basisDMatrix C₀)ᵀ *ᵥ σ' =
        counterexampleBasis.basicInterdepReducedCost ![0, -1, 0, -1] ![1] → σ' = σ) ∧
      (∃ v ∈ counterexampleBasis.B, counterexampleLidNetwork.reducedCost
        (counterexampleBasis.correctedNodePotential C₀ ![0, -1, 0, -1] σ)
        (counterexampleBasis.literalCorrectedInterdepPotential σ) v ≠ 0) ∧
      (∀ v ∈ counterexampleBasis.B, counterexampleLidNetwork.reducedCost
        (counterexampleBasis.correctedNodePotential C₀ ![0, -1, 0, -1] σ)
        (counterexampleBasis.correctedInterdepPotential ![1] σ) v = 0) := by
  have hIndep : ∀ e ∈ counterexampleBasis.basicIndepArcs,
      counterexampleLidNetwork.reducedCost ![0, -1, 0, -1] ![1] (.inl e) = 0 := fun e he ↦ by
    rw [counterexampleLidNetwork.reducedCost_of_isIndepArc _ _
      (((counterexampleBasis.mem_basicIndepArcs e).mp he).2)]
    rw [counterexample_basicIndepArcs_eq] at he
    rcases Finset.mem_insert.mp he with rfl | he2
    · simp [counterexampleLidNetwork]
    · rw [Finset.mem_singleton.mp he2]; simp [counterexampleLidNetwork]
  have hSlacks : ∀ t ∈ counterexampleBasis.basicSlacks, (![1] : Fin 1 → ℝ) t = 0 := fun t ht ↦ by
    rw [counterexample_basicSlacks_eq] at ht; exact (Finset.notMem_empty t ht).elim
  obtain ⟨σ, hσ, huniq⟩ := counterexampleBasis.existsUnique_correction_of_isValidBasis
    counterexampleBasis_isValidBasis C₀ ![0, -1, 0, -1] ![1]
  refine ⟨hIndep, hSlacks, σ, hσ, huniq, ⟨.inl 3, by decide, ?_⟩,
    counterexampleBasis.reducedCost_correctedPotential_eq_zero_of_mulVec_eq C₀ hIndep hσ⟩
  have hadd0 := counterexampleBasis.reducedCost_correctedPotential_eq_zero_of_mulVec_eq C₀
    hIndep hσ (.inl 3) (by decide)
  have h3p : (3 : Fin 5) = counterexampleLidNetwork.parent 0 := rfl
  have halpha : counterexampleLidNetwork.alpha 0 = 1 := rfl
  rw [h3p, counterexampleLidNetwork.reducedCost_parent,
    counterexampleBasis.correctedInterdepPotential_apply, halpha] at hadd0
  rw [h3p, counterexampleLidNetwork.reducedCost_parent,
    counterexampleBasis.literalCorrectedInterdepPotential_apply, halpha]
  have hpi0 : (![1] : Fin 1 → ℝ) 0 = 1 := rfl
  rw [hpi0] at hadd0; intro hlit0; linarith

end Papers.arxiv_2102_05248
