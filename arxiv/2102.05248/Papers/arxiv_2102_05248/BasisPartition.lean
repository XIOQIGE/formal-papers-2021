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

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2102_05248.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplex Basis Partitions, Matrix `D`, Reduced Matrix `\hat{D}`, and Net Requirements

Shared basis-level carriers and structural definitions for the modified network simplex algorithm
of Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*,
`arXiv:2102.05248v2` (*European Journal of Operational Research* 302(2):781–797, 2022), formalized
under standard Lean axioms:

- `BasisPartition`: simplex partition `(B, L, U)` of `Var E I` into basic variables `B`, nonbasic
  variables at lower bound `L`, and nonbasic finite-capacity arc variables at upper bound `U`,
  together with basic/nonbasic finsets, cardinality decompositions, and dimension bounds
  (`r_a ≤ 2 p`, `r ≤ 3 p`, `r^2 ≤ 9 p^2`, `r^3 ≤ 27 p^3`).
- `basisMatrix`, `IsValidBasis`, `arcSubgraph`, cut-incidence coefficients `treeDelta` (`\delta`),
  `r × r` basis characterization matrix `basisDMatrix` (`\mathbf{D}`), `IsGoodForest`, tight
  interdependence predicate `IsTightInterdep`, and `r_a × r_a` reduced matrix `reducedDMatrix`
  (`\mathbf{\hat{D}}`).
- Dual `reducedCost` (`\mathbf{c^{\pi}}`) and primal net-requirement vectors `upperExitingArcs`
  (`E_h^-`), `upperEnteringArcs` (`E_h^+`), `treeNetReq` (`b(T_h)`), `interdepNetReq` (`b(t)`),
  `netReqVec` (`\mathbf{\tilde{b}}`), and `modifiedSupply` (`\hat{b}_i`).

## Main declarations

- `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.IsValidBasis`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.card_interdepArcs_le_two_mul`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.card_interdep_le_three_mul`.
- `Papers.«arxiv-2102.05248».LidNetwork.arcSubgraph`,
  `Papers.«arxiv-2102.05248».LidNetwork.treeDelta`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.basisDMatrix`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.IsGoodForest`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.reducedDMatrix`.
- `Papers.«arxiv-2102.05248».LidNetwork.reducedCost`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.treeNetReq`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.interdepNetReq`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.netReqVec`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.modifiedSupply`.

## Source correspondence

- `sec_structure.tex` (`\label{subsec:notation}`): `BasisPartition`, `basicArcs`, `basicSlacks`,
  `basicIndepArcs`, `basicInterdepArcs`, `basicInterdepVars`, `upperArcs`, `lowerArcs`,
  `basisMatrix`.
- `sec_basis.tex` (`\label{sec:basis}`, eqs. `\ref{eqn:ddef}`, `\ref{eqn:deltadef}`,
  `\label{thm:basisdef}`): `IsValidBasis`, `arcSubgraph`, `treeDelta`, `basisDMatrix`,
  `IsGoodForest`.
- `sec_simplex.tex` (`\label{subsec:reducedcosts}`, eqs. `\ref{eqn:rcindependent}`–
  `\ref{eqn:rcslack}`; `\label{subsubsec:basicvalues}`, eqs. `\ref{eqn:btdef}`,
  `\ref{eqn:bhatdef}`; `\label{subsec:complexity}`): `reducedCost`, `upperExitingArcs`,
  `upperEnteringArcs`, `treeNetReq`, `interdepNetReq`, `netReqVec`, `modifiedSupply`,
  `card_interdepArcs_le_two_mul`, `card_interdep_le_three_mul`, `sq_card_interdep_le`,
  `cube_card_interdep_le`.
- `app_basis.tex` (`\label{app:dhat}`, eq. `\ref{eqn:dhatdef}`): `IsTightInterdep`,
  `reducedDMatrix`.

## Formalization notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-! ### 1. Spanning Arc Subgraphs and Cut-Incidence Coefficients (`treeDelta`) -/

/-- Undirected spanning subgraph obtained by restricting `N.graph.toGraph` to an arc finset
`S : Finset E`. Has vertex set `Set.univ` and edge set `(S : Set E)`. -/
@[expose]
def arcSubgraph (N : LidNetwork V E I) (S : Finset E) : Graph V E :=
  N.graph.restrictGraph S

theorem arcSubgraph_def (N : LidNetwork V E I) (S : Finset E) :
    N.arcSubgraph S = N.graph.restrictGraph S := rfl

@[simp, grind =]
theorem vertexSet_arcSubgraph (N : LidNetwork V E I) (S : Finset E) :
    V(N.arcSubgraph S) = Set.univ := rfl

@[simp, grind =]
theorem edgeSet_arcSubgraph (N : LidNetwork V E I) (S : Finset E) :
    E(N.arcSubgraph S) = (S : Set E) := by
  simp [arcSubgraph_def]

/-- Surjectivity of `connectedComponentOf` on `N.arcSubgraph S`. -/
theorem connectedComponentOf_surjective (N : LidNetwork V E I) (S : Finset E) :
    Function.Surjective
      fun v : V ↦ (N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v) := by
  intro C
  obtain ⟨v, hv⟩ := C.property.nonempty
  exact ⟨v, (Graph.ConnectedComponent.eq_connectedComponentOf hv).symm⟩

/-- Connected components of `N.arcSubgraph S` form a finite type. -/
instance instFiniteConnectedComponentArcSubgraph {N : LidNetwork V E I} {S : Finset E} :
    Finite (N.arcSubgraph S).ConnectedComponent :=
  Finite.of_surjective _ (N.connectedComponentOf_surjective S)

/-- Cut-incidence coefficient `δ_e^C` of arc `e` with respect to a connected component `C` of
`N.arcSubgraph S`: equals `1` if `src e ∈ C` and `tgt e ∉ C`, `-1` if `src e ∉ C` and
`tgt e ∈ C`, and `0` otherwise. -/
noncomputable def treeDelta (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (e : E) : ℝ := by
  classical
  exact (if N.graph.src e ∈ V(C.1) then (1 : ℝ) else 0) -
    (if N.graph.tgt e ∈ V(C.1) then (1 : ℝ) else 0)

/-- Evaluation of `N.treeDelta S C e`. -/
theorem treeDelta_apply (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) [DecidablePred (· ∈ V(C.1))] (e : E) :
    N.treeDelta S C e =
      (if N.graph.src e ∈ V(C.1) then (1 : ℝ) else 0) -
        (if N.graph.tgt e ∈ V(C.1) then (1 : ℝ) else 0) := by
  classical
  simp only [treeDelta]
  congr 1 <;> split_ifs <;> rfl

/-- Sum of `N.incMatrix v e` over all vertices `v` in component `C` equals `N.treeDelta S C e`. -/
theorem sum_incMatrix_component_eq_treeDelta (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (e : E) :
    (∑ v : V, Set.indicator V(C.1) (fun w ↦ N.incMatrix w e) v) = N.treeDelta S C e := by
  classical
  simp only [treeDelta_apply, incMatrix_apply, Set.indicator_apply]
  have hsub : ∀ v : V,
      (if v ∈ V(C.1) then
        (if N.graph.src e = v then (1 : ℝ) else 0) - (if N.graph.tgt e = v then (1 : ℝ) else 0)
      else 0) =
      (if v ∈ V(C.1) then (if N.graph.src e = v then (1 : ℝ) else 0) else 0) -
        (if v ∈ V(C.1) then (if N.graph.tgt e = v then (1 : ℝ) else 0) else 0) := by
    intro v; split_ifs <;> ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  have hsrc : (∑ v : V, if v ∈ V(C.1) then (if N.graph.src e = v then (1 : ℝ) else 0) else 0) =
      if N.graph.src e ∈ V(C.1) then 1 else 0 := by
    rw [Finset.sum_eq_single (N.graph.src e)]
    · by_cases h : N.graph.src e ∈ V(C.1) <;> simp [h]
    · intro v _ hv; simp [hv.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htgt : (∑ v : V, if v ∈ V(C.1) then (if N.graph.tgt e = v then (1 : ℝ) else 0) else 0) =
      if N.graph.tgt e ∈ V(C.1) then 1 else 0 := by
    rw [Finset.sum_eq_single (N.graph.tgt e)]
    · by_cases h : N.graph.tgt e ∈ V(C.1) <;> simp [h]
    · intro v _ hv; simp [hv.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsrc, htgt]

/-- For every arc `e ∈ S`, `N.treeDelta S C e = 0` because both endpoints lie in the same
connected component of `N.arcSubgraph S`. -/
@[simp]
theorem treeDelta_eq_zero_of_mem (N : LidNetwork V E I) {S : Finset E}
    (C : (N.arcSubgraph S).ConnectedComponent) {e : E} (he : e ∈ S) :
    N.treeDelta S C e = 0 := by
  classical
  have hisLink : (N.arcSubgraph S).IsLink e (N.graph.src e) (N.graph.tgt e) := by
    rw [arcSubgraph_def]
    exact (N.graph.restrictGraph_isLink S e _ _).mpr ⟨he, .inl ⟨rfl, rfl⟩⟩
  have hiff : N.graph.src e ∈ V(C.1) ↔ N.graph.tgt e ∈ V(C.1) := by
    have hcomp :
        (N.arcSubgraph S).connectedComponentOf (N.graph.src e) (Set.mem_univ _) =
          (N.arcSubgraph S).connectedComponentOf (N.graph.tgt e) (Set.mem_univ _) :=
      (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hisLink.reachable
    constructor <;> intro h
    · have hC := Graph.ConnectedComponent.eq_connectedComponentOf h
      rw [hC, hcomp]
      exact Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ _)
    · have hC := Graph.ConnectedComponent.eq_connectedComponentOf h
      rw [hC, ← hcomp]
      exact Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ _)
  simp [treeDelta_apply, hiff]

/-- Across all connected components `C` of `N.arcSubgraph S`, `∑ C, N.treeDelta S C e = 0`. -/
@[simp]
theorem sum_treeDelta_eq_zero (N : LidNetwork V E I) (S : Finset E) (e : E)
    [Fintype (N.arcSubgraph S).ConnectedComponent] :
    ∑ C : (N.arcSubgraph S).ConnectedComponent, N.treeDelta S C e = 0 := by
  classical
  simp_rw [← N.sum_incMatrix_component_eq_treeDelta S _ e]
  rw [Finset.sum_comm]
  have hpart (v : V) :
      (∑ C : (N.arcSubgraph S).ConnectedComponent,
        Set.indicator V(C.1) (fun w ↦ N.incMatrix w e) v) =
        N.incMatrix v e := by
    let C₀ := (N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)
    rw [Finset.sum_eq_single C₀]
    · have hvC₀ : v ∈ V(C₀.1) := Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ v)
      simp [Set.indicator_of_mem hvC₀]
    · intro C _ hC
      have hnot : v ∉ V(C.1) := fun hv ↦ hC (Graph.ConnectedComponent.eq_connectedComponentOf hv)
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact (h (Finset.mem_univ C₀)).elim
  simp_rw [hpart]
  exact N.sum_incMatrix_col e

/-! ### 2. Reduced Costs (`reducedCost`) -/

/-- Reduced cost vector `c^π = c - πᵀ A : Var E I → ℝ` associated with node potentials
`π_V : V → ℝ` and interdependence potentials `π_I : I → ℝ`. -/
noncomputable def reducedCost (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) :
    Var E I → ℝ :=
  N.extCost - (Sum.elim π_V π_I ᵥ* N.constraintMatrix)

theorem reducedCost_def (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) :
    N.reducedCost π_V π_I = N.extCost - (Sum.elim π_V π_I ᵥ* N.constraintMatrix) := by rfl

/-- Reduced cost of an arbitrary arc `e`:
`cost e - (π_V (src e) - π_V (tgt e) + (π_I ᵥ* linkingMatrix) e)`. -/
theorem reducedCost_inl (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) (e : E) :
    N.reducedCost π_V π_I (.inl e) =
      N.cost e - (π_V (N.graph.src e) - π_V (N.graph.tgt e) + (π_I ᵥ* N.linkingMatrix) e) := by
  classical
  simp [reducedCost_def, N.constraintMatrix_def, Matrix.vecMul_fromBlocks]

/-- Reduced cost of an independent arc `e`: `cost e - (π_V (src e) - π_V (tgt e))`. -/
theorem reducedCost_of_isIndepArc (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) {e : E}
    (h : N.IsIndepArc e) :
    N.reducedCost π_V π_I (.inl e) = N.cost e - (π_V (N.graph.src e) - π_V (N.graph.tgt e)) := by
  rw [N.reducedCost_inl, N.vecMul_linkingMatrix_of_isIndepArc π_I h, add_zero]

/-- Reduced cost of parent arc `N.parent t`:
`cost (parent t) - (π_V (src (parent t)) - π_V (tgt (parent t)) - alpha t * π_I t)`. -/
@[simp]
theorem reducedCost_parent (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) (t : I) :
    N.reducedCost π_V π_I (.inl (N.parent t)) =
      N.cost (N.parent t) -
        (π_V (N.graph.src (N.parent t)) - π_V (N.graph.tgt (N.parent t)) -
          N.alpha t * π_I t) := by
  rw [N.reducedCost_inl, N.vecMul_linkingMatrix_parent]
  ring

/-- Reduced cost of child arc `N.child t`:
`cost (child t) - (π_V (src (child t)) - π_V (tgt (child t)) + π_I t)`. -/
@[simp]
theorem reducedCost_child (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) (t : I) :
    N.reducedCost π_V π_I (.inl (N.child t)) =
      N.cost (N.child t) -
        (π_V (N.graph.src (N.child t)) - π_V (N.graph.tgt (N.child t)) + π_I t) := by
  rw [N.reducedCost_inl, N.vecMul_linkingMatrix_child]

/-- Reduced cost of slack variable `t`: `-π_I t`. -/
@[simp]
theorem reducedCost_inr (N : LidNetwork V E I) (π_V : V → ℝ) (π_I : I → ℝ) (t : I) :
    N.reducedCost π_V π_I (.inr t) = -π_I t := by
  classical
  rw [reducedCost_def, Pi.sub_apply, N.extCost_inr, N.constraintMatrix_def,
    Matrix.vecMul_fromBlocks, Sum.elim_inr]
  simp

/-! ### 3. Basis Partition `(B, L, U)`, Valid Bases, and Dimension Bounds -/

/-- A simplex partition `(B, L, U)` of the `LIDM-B` variables `Var E I` into basic variables `B`,
nonbasic variables fixed at their lower bound `L`, and nonbasic arc variables fixed at their
finite upper bound `U`. Neither slack variables nor infinite-capacity arcs belong to `U`. -/
@[ext]
structure BasisPartition (N : LidNetwork V E I) where
  /-- Set of basic variables. -/
  B : Finset (Var E I)
  /-- Set of nonbasic variables fixed at their lower bound `0`. -/
  L : Finset (Var E I)
  /-- Set of nonbasic arc variables fixed at their finite upper capacity. -/
  U : Finset (Var E I)
  /-- `B` and `L` are disjoint. -/
  disjoint_BL : Disjoint B L
  /-- `B` and `U` are disjoint. -/
  disjoint_BU : Disjoint B U
  /-- `L` and `U` are disjoint. -/
  disjoint_LU : Disjoint L U
  /-- `B`, `L`, and `U` cover all variables `Var E I`. -/
  cover : ∀ v : Var E I, v ∈ B ∨ v ∈ L ∨ v ∈ U
  /-- Slack variables have no upper bound and never belong to `U`. -/
  slack_notMem_U : ∀ t : I, Sum.inr t ∉ U
  /-- Uncapacitated arcs (`cap e = ⊤`) have no finite upper bound and never belong to `U`. -/
  uncap_notMem_U : ∀ e : E, N.cap e = ⊤ → Sum.inl e ∉ U

namespace BasisPartition

variable {N : LidNetwork V E I}

/-- Finset of basic arc variables `e : E` with `Sum.inl e ∈ P.B`. -/
noncomputable def basicArcs (P : N.BasisPartition) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ Sum.inl e ∈ P.B

/-- Finset of basic slack variables `t : I` with `Sum.inr t ∈ P.B`. -/
noncomputable def basicSlacks (P : N.BasisPartition) : Finset I := by
  classical
  exact Finset.univ.filter fun t ↦ Sum.inr t ∈ P.B

/-- Finset of basic independent arcs. -/
noncomputable def basicIndepArcs (P : N.BasisPartition) : Finset E := by
  classical
  exact P.basicArcs.filter fun e ↦ N.IsIndepArc e

/-- Finset of basic interdependent arcs (`r_a`). -/
noncomputable def basicInterdepArcs (P : N.BasisPartition) : Finset E := by
  classical
  exact P.basicArcs.filter fun e ↦ N.IsInterdepArc e

/-- Finset of basic interdependent variables (`S` of cardinality `r = r_a + r_s`). -/
noncomputable def basicInterdepVars (P : N.BasisPartition) : Finset (Var E I) := by
  classical
  exact P.B.filter fun v ↦ N.IsInterdepVar v

/-- Finset of nonbasic arcs fixed at their finite upper bound `U`. -/
noncomputable def upperArcs (P : N.BasisPartition) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ Sum.inl e ∈ P.U

/-- Finset of nonbasic arcs fixed at their lower bound `L`. -/
noncomputable def lowerArcs (P : N.BasisPartition) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ Sum.inl e ∈ P.L

@[simp, grind =]
theorem mem_basicArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.basicArcs ↔ Sum.inl e ∈ P.B := by classical simp [basicArcs]

@[simp, grind =]
theorem mem_basicSlacks (P : N.BasisPartition) (t : I) :
    t ∈ P.basicSlacks ↔ Sum.inr t ∈ P.B := by classical simp [basicSlacks]

@[simp, grind =]
theorem mem_basicIndepArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.basicIndepArcs ↔ Sum.inl e ∈ P.B ∧ N.IsIndepArc e := by
  classical simp [basicIndepArcs]

@[simp, grind =]
theorem mem_basicInterdepArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.basicInterdepArcs ↔ Sum.inl e ∈ P.B ∧ N.IsInterdepArc e := by
  classical simp [basicInterdepArcs]

@[simp, grind =]
theorem mem_basicInterdepVars (P : N.BasisPartition) (v : Var E I) :
    v ∈ P.basicInterdepVars ↔ v ∈ P.B ∧ N.IsInterdepVar v := by
  classical simp [basicInterdepVars]

@[simp, grind =]
theorem mem_upperArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.upperArcs ↔ Sum.inl e ∈ P.U := by classical simp [upperArcs]

@[simp, grind =]
theorem mem_lowerArcs (P : N.BasisPartition) (e : E) :
    e ∈ P.lowerArcs ↔ Sum.inl e ∈ P.L := by classical simp [lowerArcs]

/-- Every arc in `P.U` has finite capacity `N.cap e ≠ ⊤`. -/
theorem cap_ne_top_of_mem_U (P : N.BasisPartition) {e : E} (h : Sum.inl e ∈ P.U) :
    N.cap e ≠ ⊤ :=
  fun htop ↦ P.uncap_notMem_U e htop h

/-- Every arc in `P.upperArcs` has finite capacity `N.cap e ≠ ⊤`. -/
theorem cap_ne_top_of_mem_upperArcs (P : N.BasisPartition) {e : E} (h : e ∈ P.upperArcs) :
    N.cap e ≠ ⊤ :=
  P.cap_ne_top_of_mem_U ((P.mem_upperArcs e).mp h)

/-- Cardinality decomposition `|B| = |basicIndepArcs| + |basicInterdepVars|`. -/
theorem card_B_eq_indep_add_interdep (P : N.BasisPartition) :
    P.B.card = P.basicIndepArcs.card + P.basicInterdepVars.card := by
  classical
  have hdisj : Disjoint (P.basicIndepArcs.image Sum.inl) P.basicInterdepVars := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨e, he, rfl⟩
    have hind := (P.mem_basicIndepArcs e).mp he |>.2
    rw [isIndepArc_iff] at hind
    exact hind ((N.isInterdepVar_inl e).mp ((P.mem_basicInterdepVars (.inl e)).mp hv2).2)
  have hunion : P.B = P.basicIndepArcs.image Sum.inl ∪ P.basicInterdepVars := by
    ext (e | t)
    · simp only [Finset.mem_union, Finset.mem_image, mem_basicIndepArcs, Sum.inl.injEq,
        exists_eq_right, mem_basicInterdepVars, isInterdepVar_inl, isIndepArc_iff]
      by_cases h : N.IsInterdepArc e
      · exact ⟨fun hb ↦ .inr ⟨hb, h⟩, fun h' ↦ h'.elim And.left And.left⟩
      · exact ⟨fun hb ↦ .inl ⟨hb, h⟩, fun h' ↦ h'.elim And.left And.left⟩
    · simp [mem_basicInterdepVars]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective]

/-- Cardinality decomposition `r = r_a + r_s`, i.e.
`|basicInterdepVars| = |basicInterdepArcs| + |basicSlacks|`. -/
theorem card_basicInterdepVars_eq_arcs_add_slacks (P : N.BasisPartition) :
    P.basicInterdepVars.card = P.basicInterdepArcs.card + P.basicSlacks.card := by
  classical
  have hdisj : Disjoint (P.basicInterdepArcs.image Sum.inl) (P.basicSlacks.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨t, _, h⟩
    cases h
  have hunion : P.basicInterdepVars =
      P.basicInterdepArcs.image Sum.inl ∪ P.basicSlacks.image Sum.inr := by
    ext (e | t)
    · simp [mem_basicInterdepVars, mem_basicInterdepArcs]
    · simp [mem_basicInterdepVars, mem_basicSlacks]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Upper bound `r_a ≤ 2 p` on the number of basic interdependent arcs: each of the `p = |I|`
interdependencies contributes at most one parent arc and one child arc. -/
theorem card_interdepArcs_le_two_mul (P : N.BasisPartition) :
    P.basicInterdepArcs.card ≤ 2 * Fintype.card I := by
  classical
  have hsub : P.basicInterdepArcs ⊆
      (Finset.univ.image N.parent) ∪ (Finset.univ.image N.child) := by
    intro e he
    have hinter := (P.mem_basicInterdepArcs e).mp he |>.2
    rw [isInterdepArc_iff, isParentArc_iff, isChildArc_iff] at hinter
    rcases hinter with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  calc
    P.basicInterdepArcs.card
      ≤ ((Finset.univ.image N.parent) ∪ (Finset.univ.image N.child)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image N.parent).card + (Finset.univ.image N.child).card :=
        Finset.card_union_le _ _
    _ = Fintype.card I + Fintype.card I := by
        rw [Finset.card_image_of_injective _ N.parent_injective,
          Finset.card_image_of_injective _ N.child_injective, Finset.card_univ]
    _ = 2 * Fintype.card I := by omega

/-- Upper bound `r ≤ 3 p` on the total number of basic interdependent variables. -/
theorem card_interdep_le_three_mul (P : N.BasisPartition) :
    P.basicInterdepVars.card ≤ 3 * Fintype.card I := by
  rw [P.card_basicInterdepVars_eq_arcs_add_slacks]
  have ha := P.card_interdepArcs_le_two_mul
  have hs : P.basicSlacks.card ≤ Fintype.card I := by
    calc P.basicSlacks.card ≤ (Finset.univ : Finset I).card := Finset.card_le_univ _
      _ = Fintype.card I := Finset.card_univ
  omega

/-- Storage bound `r^2 ≤ 9 p^2` on the number of entries of the `r × r` basis matrix `D`. -/
theorem sq_card_interdep_le (P : N.BasisPartition) :
    P.basicInterdepVars.card ^ 2 ≤ 9 * Fintype.card I ^ 2 := by
  have h := P.card_interdep_le_three_mul
  nlinarith

/-- Cubic elimination bound `r^3 ≤ 27 p^3` on the dimension `r` of linear systems over `D`. -/
theorem cube_card_interdep_le (P : N.BasisPartition) :
    P.basicInterdepVars.card ^ 3 ≤ 27 * Fintype.card I ^ 3 := by
  have h := P.card_interdep_le_three_mul
  have h2 := P.sq_card_interdep_le
  nlinarith

/-- Basic column submatrix `B` of `N.constraintMatrix`, with columns indexed by `P.B`. -/
noncomputable def basisMatrix (P : N.BasisPartition) : Matrix (V ⊕ I) P.B ℝ :=
  N.constraintMatrix.submatrix id Subtype.val

theorem basisMatrix_def (P : N.BasisPartition) :
    P.basisMatrix = N.constraintMatrix.submatrix id Subtype.val := by rfl

@[simp, grind =]
theorem basisMatrix_apply (P : N.BasisPartition) (row : V ⊕ I) (col : P.B) :
    P.basisMatrix row col = N.constraintMatrix row col.1 := by rfl

/-- A partition `(B, L, U)` is a valid simplex basis of `LIDM-B` if `B` contains `m + p - 1`
variables whose columns in `N.constraintMatrix` have full rank `m + p - 1`. -/
def IsValidBasis (P : N.BasisPartition) : Prop :=
  P.B.card = Fintype.card V + Fintype.card I - 1 ∧
    P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1

theorem isValidBasis_def (P : N.BasisPartition) :
    P.IsValidBasis =
      (P.B.card = Fintype.card V + Fintype.card I - 1 ∧
        P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1) := by rfl

@[simp, grind =]
theorem isValidBasis_iff (P : N.BasisPartition) :
    P.IsValidBasis ↔
      P.B.card = Fintype.card V + Fintype.card I - 1 ∧
        P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1 := by rfl

/-! ### 4. Basis Matrices `D` and `\hat{D}` and Good `(r - p + 1)`-Forests -/

/-- Finset of connected components of `N.arcSubgraph P.basicIndepArcs` distinct from the omitted
component `C₀`. Indexing rows by `P.otherComponents C₀` provides unconditional `Fintype`
synthesis via `Finset.fintypeCoeSort`. -/
noncomputable def otherComponents (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Finset (N.arcSubgraph P.basicIndepArcs).ConnectedComponent := by
  classical
  let _ : Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.erase C₀

@[simp, grind =]
theorem mem_otherComponents (P : N.BasisPartition)
    (C₀ C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    C ∈ P.otherComponents C₀ ↔ C ≠ C₀ := by
  classical
  simp [otherComponents]

/-- Finset of tight interdependencies `t : I` whose slack variable is nonbasic
(`t ∉ P.basicSlacks`). -/
noncomputable def tightInterdeps (P : N.BasisPartition) : Finset I := by
  classical
  exact Finset.univ \ P.basicSlacks

@[simp, grind =]
theorem mem_tightInterdeps (P : N.BasisPartition) (t : I) :
    t ∈ P.tightInterdeps ↔ t ∉ P.basicSlacks := by
  classical
  simp [tightInterdeps]

/-- The `r × r` basis characterization matrix `D`, indexed by rows
`(P.otherComponents C₀ ⊕ I)` (one row per forest component except the omitted component `C₀`,
followed by one row per interdependence `I`) and columns `(P.basicInterdepArcs ⊕ P.basicSlacks)`. -/
noncomputable def basisDMatrix (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Matrix (P.otherComponents C₀ ⊕ I) (P.basicInterdepArcs ⊕ P.basicSlacks) ℝ := by
  classical
  exact Matrix.fromBlocks
    (Matrix.of fun C e ↦ N.treeDelta P.basicIndepArcs C.1 e.1)
    0
    (Matrix.of fun t e ↦ N.linkingMatrix t e.1)
    (Matrix.of fun t s ↦ if t = s.1 then (1 : ℝ) else 0)

@[simp]
theorem basisDMatrix_apply₁₁ (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (C : P.otherComponents C₀) (e : P.basicInterdepArcs) :
    P.basisDMatrix C₀ (.inl C) (.inl e) = N.treeDelta P.basicIndepArcs C.1 e.1 := by
  classical simp [basisDMatrix]

@[simp]
theorem basisDMatrix_apply₁₂ (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (C : P.otherComponents C₀) (s : P.basicSlacks) :
    P.basisDMatrix C₀ (.inl C) (.inr s) = 0 := by
  classical simp [basisDMatrix]

@[simp]
theorem basisDMatrix_apply₂₁ (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (t : I) (e : P.basicInterdepArcs) :
    P.basisDMatrix C₀ (.inr t) (.inl e) = N.linkingMatrix t e.1 := by
  classical simp [basisDMatrix]

@[simp]
theorem basisDMatrix_apply₂₂ [DecidableEq I] (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (t : I) (s : P.basicSlacks) :
    P.basisDMatrix C₀ (.inr t) (.inr s) = if t = s.1 then 1 else 0 := by
  classical
  simp only [basisDMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  split_ifs <;> rfl

/-- The subgraph of basic independent arcs forms a *good* `(r - p + 1)`-forest verified by
`P.basicInterdepVars` if `P.basicIndepArcs` is acyclic and `P.basisDMatrix C₀` has full rank
`r = P.basicInterdepVars.card` for some omitted component `C₀`. -/
def IsGoodForest (P : N.BasisPartition) : Prop :=
  (N.arcSubgraph P.basicIndepArcs).IsForest ∧
    ∃ C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
      (P.basisDMatrix C₀).rank = P.basicInterdepVars.card

theorem isGoodForest_def (P : N.BasisPartition) :
    P.IsGoodForest =
      ((N.arcSubgraph P.basicIndepArcs).IsForest ∧
        ∃ C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
          (P.basisDMatrix C₀).rank = P.basicInterdepVars.card) := by rfl

@[simp, grind =]
theorem isGoodForest_iff (P : N.BasisPartition) :
    P.IsGoodForest ↔
      (N.arcSubgraph P.basicIndepArcs).IsForest ∧
        ∃ C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
          (P.basisDMatrix C₀).rank = P.basicInterdepVars.card := by rfl

/-- An interdependence `t : I` is tight if its slack variable is nonbasic (`t ∉ P.basicSlacks`). -/
def IsTightInterdep (P : N.BasisPartition) (t : I) : Prop :=
  t ∉ P.basicSlacks

theorem isTightInterdep_def (P : N.BasisPartition) (t : I) :
    P.IsTightInterdep t = (t ∉ P.basicSlacks) := by rfl

@[simp, grind =]
theorem isTightInterdep_iff (P : N.BasisPartition) (t : I) :
    P.IsTightInterdep t ↔ t ∉ P.basicSlacks := by rfl

/-- Reduced `r_a × r_a` matrix `\hat{D}` obtained by dropping from `D` all columns corresponding
to basic slack variables and all rows corresponding to interdependencies whose slack variable is
basic. When `r_a = 0`, `\hat{D}` is the `0 × 0` empty matrix of rank `0`. -/
noncomputable def reducedDMatrix (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Matrix (P.otherComponents C₀ ⊕ P.tightInterdeps) P.basicInterdepArcs ℝ := by
  classical
  exact Matrix.of fun row col ↦
    match row with
    | .inl C => N.treeDelta P.basicIndepArcs C.1 col.1
    | .inr t => N.linkingMatrix t.1 col.1

@[simp, grind =]
theorem reducedDMatrix_apply_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (C : P.otherComponents C₀) (e : P.basicInterdepArcs) :
    P.reducedDMatrix C₀ (.inl C) e = N.treeDelta P.basicIndepArcs C.1 e.1 := by
  classical simp [reducedDMatrix]

@[simp, grind =]
theorem reducedDMatrix_apply_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (t : P.tightInterdeps) (e : P.basicInterdepArcs) :
    P.reducedDMatrix C₀ (.inr t) e = N.linkingMatrix t.1 e.1 := by
  classical simp [reducedDMatrix]

/-! ### 5. Primal Net-Requirement Definitions (`E_h^-`, `E_h^+`, `b(T_h)`, `b(t)`, `\hat{b}_i`) -/

/-- Nonbasic upper-bound arcs exiting forest component `C`:
`E_C^- = {e ∈ upperArcs | src e ∈ C ∧ tgt e ∉ C}`. -/
noncomputable def upperExitingArcs (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) : Finset E := by
  classical
  exact P.upperArcs.filter fun e ↦ N.graph.src e ∈ V(C.1) ∧ N.graph.tgt e ∉ V(C.1)

/-- Nonbasic upper-bound arcs entering forest component `C`:
`E_C^+ = {e ∈ upperArcs | src e ∉ C ∧ tgt e ∈ C}`. -/
noncomputable def upperEnteringArcs (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) : Finset E := by
  classical
  exact P.upperArcs.filter fun e ↦ N.graph.src e ∉ V(C.1) ∧ N.graph.tgt e ∈ V(C.1)

@[simp, grind =]
theorem mem_upperExitingArcs (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (e : E) :
    e ∈ P.upperExitingArcs C ↔
      e ∈ P.upperArcs ∧ N.graph.src e ∈ V(C.1) ∧ N.graph.tgt e ∉ V(C.1) := by
  classical simp [upperExitingArcs]

@[simp, grind =]
theorem mem_upperEnteringArcs (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (e : E) :
    e ∈ P.upperEnteringArcs C ↔
      e ∈ P.upperArcs ∧ N.graph.src e ∉ V(C.1) ∧ N.graph.tgt e ∈ V(C.1) := by
  classical simp [upperEnteringArcs]

/-- Net requirement `b(C)` of forest component `C`:
`∑_{i ∈ C} b_i + ∑_{e ∈ E_C^+} u_e - ∑_{e ∈ E_C^-} u_e`. -/
noncomputable def treeNetReq (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) : ℝ := by
  classical
  exact (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ V(C.1)), N.supply i) +
    (∑ e ∈ P.upperEnteringArcs C, N.finCap e) -
    (∑ e ∈ P.upperExitingArcs C, N.finCap e)

theorem treeNetReq_def (P : N.BasisPartition)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) [DecidablePred (· ∈ V(C.1))] :
    P.treeNetReq C =
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ V(C.1)), N.supply i) +
        (∑ e ∈ P.upperEnteringArcs C, N.finCap e) -
        (∑ e ∈ P.upperExitingArcs C, N.finCap e) := by
  classical
  simp only [treeNetReq]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp

/-- Net requirement `b(t)` of interdependence `t : I` after substituting nonbasic upper-bound
flows on `parent t` and `child t`. -/
noncomputable def interdepNetReq (P : N.BasisPartition) (t : I) : ℝ := by
  classical
  exact N.beta t +
    (if N.parent t ∈ P.upperArcs then N.alpha t * N.finCap (N.parent t) else 0) -
    (if N.child t ∈ P.upperArcs then N.finCap (N.child t) else 0)

theorem interdepNetReq_apply (P : N.BasisPartition) [DecidablePred (· ∈ P.upperArcs)] (t : I) :
    P.interdepNetReq t =
      N.beta t +
        (if N.parent t ∈ P.upperArcs then N.alpha t * N.finCap (N.parent t) else 0) -
        (if N.child t ∈ P.upperArcs then N.finCap (N.child t) else 0) := by
  classical
  simp only [interdepNetReq]
  split_ifs <;> rfl

/-- Combined `r`-dimensional net-requirement vector `\tilde{b}` for the system `D \tilde{x} =
\tilde{b}`, indexed identically to the rows of `P.basisDMatrix C₀`. -/
noncomputable def netReqVec (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (P.otherComponents C₀ ⊕ I) → ℝ :=
  Sum.elim (fun C ↦ P.treeNetReq C.1) P.interdepNetReq

@[simp]
theorem netReqVec_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (C : P.otherComponents C₀) :
    P.netReqVec C₀ (.inl C) = P.treeNetReq C.1 := by rfl

@[simp]
theorem netReqVec_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (t : I) :
    P.netReqVec C₀ (.inr t) = P.interdepNetReq t := by rfl

/-- Modified node supply `\hat{b}_i` remaining at node `i : V` after subtracting net outflow from
all nonbasic upper-bound arcs `P.upperArcs`. -/
noncomputable def modifiedSupply (P : N.BasisPartition) (i : V) : ℝ := by
  classical
  exact N.supply i -
    (∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.src e = i), N.finCap e) +
    (∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.tgt e = i), N.finCap e)

theorem modifiedSupply_apply [DecidableEq V] (P : N.BasisPartition) (i : V) :
    P.modifiedSupply i =
      N.supply i -
        (∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.src e = i), N.finCap e) +
        (∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.tgt e = i), N.finCap e) := by
  classical
  simp only [modifiedSupply]
  have h1 : (∑ e ∈ @Finset.filter E (fun e ↦ N.graph.src e = i) (Classical.decPred _) P.upperArcs,
      N.finCap e) = ∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.src e = i), N.finCap e := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext e; simp
  have h2 : (∑ e ∈ @Finset.filter E (fun e ↦ N.graph.tgt e = i) (Classical.decPred _) P.upperArcs,
      N.finCap e) = ∑ e ∈ P.upperArcs.filter (fun e ↦ N.graph.tgt e = i), N.finCap e := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext e; simp
  rw [h1, h2]

/-- Subvector `\tilde{x}` of basic interdependent arc flows and basic slack values extracted from
full primal vectors `(x, s)`. -/
def basicInterdepVec (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ) :
    P.basicInterdepArcs ⊕ P.basicSlacks → ℝ :=
  Sum.elim (fun e ↦ x e.1) (fun t ↦ s t.1)

@[simp]
theorem basicInterdepVec_inl (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ)
    (e : P.basicInterdepArcs) :
    P.basicInterdepVec x s (.inl e) = x e.1 := by rfl

@[simp]
theorem basicInterdepVec_inr (P : N.BasisPartition) (x : E → ℝ) (s : I → ℝ)
    (t : P.basicSlacks) :
    P.basicInterdepVec x s (.inr t) = s t.1 := by rfl

end BasisPartition

end LidNetwork

end Papers.arxiv_2102_05248
