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

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2102_05248.BasisPartition

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Incidence Matrix Rank, Spanning Forests, and Tree Linear Solvers

Graph-theoretic rank identities and forest incidence invertibility for the linear input dependence
model (`LIDM-B`) from Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for
Interdependent Networks*, `arXiv:2102.05248v2` (*European Journal of Operational Research*
302(2):781–797, 2022), formalized under standard Lean axioms:

- Exact oriented incidence matrix rank formula `(N.incMatrix.submatrix id Subtype.val).rank =
  Fintype.card V - (N.arcSubgraph S).componentCount`, yielding `N.incMatrix.rank = |V| - 1` and
  `N.constraintMatrix.rank = |V| + |I| - 1` when `G` is connected.
- Connectivity of the basic-arc subgraph `N.arcSubgraph P.basicArcs` whenever
  `P.basisMatrix.rank = |V| + |I| - 1`.
- Acyclicity (`IsForest`) of the basic independent-arc subgraph `N.arcSubgraph P.basicIndepArcs`
  whenever the columns of `P.basisMatrix` are linearly independent, and the `(r - p + 1)`-spanning
  forest component count formula when `|B| = |V| + |I| - 1`.
- Invertibility of the non-root incidence matrix of any forest `N.arcSubgraph S`, yielding unique
  component-rooted node potentials (`existsUnique_potentials_of_isForest`) and unique component-
  balanced tree arc flows (`existsUnique_flows_of_isForest`).

## Main declarations

- `Papers.«arxiv-2102.05248».LidNetwork.rank_incMatrix_submatrix_eq`,
  `Papers.«arxiv-2102.05248».LidNetwork.rank_incMatrix_eq_sub_one`,
  `Papers.«arxiv-2102.05248».LidNetwork.rank_constraintMatrix_eq`,
  `Papers.«arxiv-2102.05248».LidNetwork.rank_constraintMatrix_eq_of_connected`.
- `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.connected_basicArcs_of_rank_eq`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.isForest_basicIndepArcs_of_rank_eq`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.card_interdep_ge_and_componentCount_eq`,
  `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition.isSpanningForest_of_isForest`.
- `Papers.«arxiv-2102.05248».LidNetwork.existsUnique_potentials_of_isForest`,
  `Papers.«arxiv-2102.05248».LidNetwork.existsUnique_flows_of_isForest`.

## Source correspondence

- `sec_basis.tex`: `\label{obs:rankofa}` (`rank_constraintMatrix_eq_of_connected`),
  `\label{obs:onecomponent}` (`connected_basicArcs_of_rank_eq`),
  `\label{obs:nocycles}` (`isForest_basicIndepArcs_of_rank_eq`),
  `\label{lemma:forest}` (`card_interdep_ge_and_componentCount_eq`, `isSpanningForest_of_isForest`).
- `sec_simplex.tex`: `\label{subsec:reducedcosts}` tree potential determination
  (`existsUnique_potentials_of_isForest`) and `\label{subsubsec:basicvalues}` tree flow
  determination (`existsUnique_flows_of_isForest`).

## Formalization notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-! ### 1. Incidence Matrix and Constraint Matrix Rank -/

/-- A vector `π : V → ℝ` lies in the left nullspace of `N.incMatrix.submatrix id Subtype.val` on
arc finset `S` iff `π` is constant along every arc in `S`. -/
theorem vecMul_incMatrix_submatrix_eq_zero_iff (N : LidNetwork V E I) (S : Finset E)
    (π : V → ℝ) :
    π ᵥ* (N.incMatrix.submatrix id (Subtype.val : S → E)) = 0 ↔
      ∀ e ∈ S, π (N.graph.src e) = π (N.graph.tgt e) := by
  constructor
  · intro h e he
    have h0 := congrFun h ⟨e, he⟩
    change (π ᵥ* N.incMatrix) e = 0 at h0
    rw [N.vecMul_incMatrix_apply] at h0
    linarith
  · intro h
    ext ⟨e, he⟩
    change (π ᵥ* N.incMatrix) e = 0
    rw [N.vecMul_incMatrix_apply, h e he, sub_self]

/-- Any `π : V → ℝ` constant on every arc in `S` is constant along each walk of
`N.arcSubgraph S`. -/
theorem eq_of_walk_arcSubgraph (N : LidNetwork V E I) {S : Finset E} {π : V → ℝ}
    (hπ : ∀ e ∈ S, π (N.graph.src e) = π (N.graph.tgt e)) {u v : V}
    (w : (N.arcSubgraph S).Walk u v) :
    π u = π v := by
  induction w with
  | nil => rfl
  | @cons x y _ e hadj _ ih =>
    have heS : e ∈ S := by simpa [edgeSet_arcSubgraph] using hadj.edge_mem
    have hlink : (N.graph.src e = x ∧ N.graph.tgt e = y) ∨
        (N.graph.src e = y ∧ N.graph.tgt e = x) :=
      ((N.graph.restrictGraph_isLink S e x y).mp hadj).2
    have hxy : π x = π y := by
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hπ e heS
      · exact (hπ e heS).symm
    exact hxy.trans ih

/-- Any `π : V → ℝ` constant on every arc in `S` is constant on each connected component of
`N.arcSubgraph S`. -/
theorem eq_of_reachable_arcSubgraph (N : LidNetwork V E I) {S : Finset E} {π : V → ℝ}
    (hπ : ∀ e ∈ S, π (N.graph.src e) = π (N.graph.tgt e)) {u v : V}
    (huv : (N.arcSubgraph S).Reachable u v) :
    π u = π v :=
  huv.elim fun w ↦ N.eq_of_walk_arcSubgraph hπ w

/-- Left nullspace characterization: `π ᵥ* A_S = 0` iff `π` factors through
`(N.arcSubgraph S).ConnectedComponent`. -/
theorem vecMul_incMatrix_submatrix_eq_zero_iff_connectedComponent (N : LidNetwork V E I)
    (S : Finset E) (π : V → ℝ) :
    π ᵥ* (N.incMatrix.submatrix id (Subtype.val : S → E)) = 0 ↔
      ∃ f : (N.arcSubgraph S).ConnectedComponent → ℝ,
        ∀ v : V, π v = f ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)) := by
  rw [N.vecMul_incMatrix_submatrix_eq_zero_iff]
  constructor
  · intro hπ
    classical
    refine ⟨fun C ↦ π (Classical.choose C.property.nonempty), fun v ↦ ?_⟩
    let w := Classical.choose
      ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)).property.nonempty
    have hw_mem : w ∈ V(((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)).1) :=
      Classical.choose_spec
        ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)).property.nonempty
    have hreach : (N.arcSubgraph S).Reachable v w :=
      (Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ v)).mp hw_mem
    exact N.eq_of_reachable_arcSubgraph hπ hreach
  · rintro ⟨f, hf⟩ e he
    have hisLink : (N.arcSubgraph S).IsLink e (N.graph.src e) (N.graph.tgt e) :=
      (N.graph.restrictGraph_isLink S e _ _).mpr ⟨he, .inl ⟨rfl, rfl⟩⟩
    have hcomp :
        (N.arcSubgraph S).connectedComponentOf (N.graph.src e) (Set.mem_univ _) =
          (N.arcSubgraph S).connectedComponentOf (N.graph.tgt e) (Set.mem_univ _) := by
      classical
      exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hisLink.reachable
    rw [hf, hf, hcomp]

/-- Exact rank formula for the oriented incidence matrix on any arc subset `S : Finset E`:
`rank(Â_S) = |V| - componentCount(V, S)`. -/
theorem rank_incMatrix_submatrix_eq (N : LidNetwork V E I) (S : Finset E) :
    (N.incMatrix.submatrix id (Subtype.val : S → E)).rank =
      Fintype.card V - (N.arcSubgraph S).componentCount := by
  classical
  let G := N.arcSubgraph S
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let M : Matrix V S ℝ := N.incMatrix.submatrix id (Subtype.val : S → E)
  let Φ : (G.ConnectedComponent → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v ↦ f (G.connectedComponentOf v (Set.mem_univ v))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    ext C
    obtain ⟨v, rfl⟩ := N.connectedComponentOf_surjective S C
    exact congrFun hfg v
  have hΦ_range : LinearMap.range Φ = LinearMap.ker Mᵀ.mulVecLin := by
    ext π
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]
    change (∃ f : G.ConnectedComponent → ℝ,
      (fun v ↦ f (G.connectedComponentOf v (Set.mem_univ v))) = π) ↔ π ᵥ* M = 0
    have hcc := N.vecMul_incMatrix_submatrix_eq_zero_iff_connectedComponent S π
    constructor
    · rintro ⟨f, hf⟩
      exact hcc.mpr ⟨f, fun v ↦ congrFun hf.symm v⟩
    · intro h
      obtain ⟨f, hf⟩ := hcc.mp h
      exact ⟨f, funext fun v ↦ (hf v).symm⟩
  have hker : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = G.componentCount := by
    rw [← hΦ_range, LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fintype_fun_eq_card,
      Graph.componentCount_def, Nat.card_eq_fintype_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← Matrix.rank_transpose M]; rfl
  change M.rank = Fintype.card V - G.componentCount
  rw [← hrank, hker, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- For a connected flow network `G` on `m = |V|` nodes, the full incidence matrix `Â` has rank
`m - 1`. -/
theorem rank_incMatrix_eq_sub_one (N : LidNetwork V E I)
    (hconn : (N.arcSubgraph Finset.univ).Connected) :
    N.incMatrix.rank = Fintype.card V - 1 := by
  let eUniv : (Finset.univ : Finset E) ≃ E :=
    { toFun := Subtype.val
      invFun := fun e ↦ ⟨e, Finset.mem_univ e⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : N.incMatrix.rank =
      (N.incMatrix.submatrix id (Subtype.val : Finset.univ → E)).rank := by
    have hr := Matrix.rank_submatrix N.incMatrix (Equiv.refl V) eUniv
    simpa [eUniv] using hr.symm
  rw [hsub, N.rank_incMatrix_submatrix_eq Finset.univ, Graph.componentCount_eq_one_iff.mpr hconn]

/-- For any network `N`, `rank(constraintMatrix) = rank(incMatrix) + |I|`. -/
theorem rank_constraintMatrix_eq (N : LidNetwork V E I) :
    N.constraintMatrix.rank = N.incMatrix.rank + Fintype.card I := by
  classical
  have hrank := Matrix.rank_fromBlocks_eq_add_card_of_isUnit₂₂
    N.incMatrix (0 : Matrix V I ℝ) N.linkingMatrix (D := (1 : Matrix I I ℝ)) isUnit_one
  rw [N.constraintMatrix_def, hrank]
  simp

/-- For a connected network `G` (`|V| ≥ 1`), the constraint matrix `A` of `LIDM-B` has rank
`|V| + |I| - 1`. -/
theorem rank_constraintMatrix_eq_of_connected (N : LidNetwork V E I)
    (hconn : (N.arcSubgraph Finset.univ).Connected) :
    N.constraintMatrix.rank = Fintype.card V + Fintype.card I - 1 := by
  have hm : 1 ≤ Fintype.card V := by
    obtain ⟨v, _⟩ := hconn.nonempty
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  rw [N.rank_constraintMatrix_eq, N.rank_incMatrix_eq_sub_one hconn]
  omega

/-! ### 2. Forest Non-Root Incidence Invertibility and Unique Tree Linear Solvers -/

private noncomputable def nonrootRowEquiv (N : LidNetwork V E I) {S : Finset E}
    {root : (N.arcSubgraph S).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ V(C.1)) :
    {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))} ⊕
      (N.arcSubgraph S).ConnectedComponent ≃ V := by
  classical
  let comp : V → (N.arcSubgraph S).ConnectedComponent :=
    fun v ↦ (N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v)
  have hroot_comp (C : (N.arcSubgraph S).ConnectedComponent) : comp (root C) = C :=
    (Graph.ConnectedComponent.eq_connectedComponentOf (hroot C)).symm
  exact
    { toFun := fun | .inl v => v.1 | .inr C => root C
      invFun := fun v ↦ if hv : v = root (comp v) then .inr (comp v) else .inl ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | C)
        · dsimp only
          exact dite_eq_right hv
        · dsimp only
          rw [dite_eq_left (by rw [hroot_comp C]), hroot_comp C]
      right_inv := fun v ↦ by
        by_cases hv : v = root (comp v)
        · dsimp only; rw [dite_eq_left hv]; exact hv.symm
        · dsimp only; rw [dite_eq_right hv] }

@[simp]
private lemma nonrootRowEquiv_inl (N : LidNetwork V E I) {S : Finset E}
    {root : (N.arcSubgraph S).ConnectedComponent → V} (hroot : ∀ C, root C ∈ V(C.1))
    (v : {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))}) :
    N.nonrootRowEquiv hroot (.inl v) = v.1 := rfl

@[simp]
private lemma nonrootRowEquiv_inr (N : LidNetwork V E I) {S : Finset E}
    {root : (N.arcSubgraph S).ConnectedComponent → V} (hroot : ∀ C, root C ∈ V(C.1))
    (C : (N.arcSubgraph S).ConnectedComponent) :
    N.nonrootRowEquiv hroot (.inr C) = root C := rfl

/-- For any forest `G = N.arcSubgraph S` and any choice of component roots `root C ∈ V(C.1)`, the
number of non-root vertices `{v : V // v ≠ root (comp v)}` equals `S.card`. -/
theorem card_nonroot_eq_card_of_isForest (N : LidNetwork V E I) {S : Finset E}
    (hforest : (N.arcSubgraph S).IsForest)
    {root : (N.arcSubgraph S).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ V(C.1)) [DecidableEq V] :
    Fintype.card
      {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))} =
        S.card := by
  classical
  let _ : Fintype (N.arcSubgraph S).ConnectedComponent :=
    Fintype.ofFinite (N.arcSubgraph S).ConnectedComponent
  have hVsum : Fintype.card V =
      Fintype.card
        {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))} +
        Fintype.card (N.arcSubgraph S).ConnectedComponent := by
    simpa [Fintype.card_sum] using Fintype.card_congr (N.nonrootRowEquiv hroot).symm
  have hfinV : Finite V(N.arcSubgraph S) := by rw [vertexSet_arcSubgraph]; infer_instance
  have hid : V(N.arcSubgraph S).ncard =
      E(N.arcSubgraph S).ncard + (N.arcSubgraph S).componentCount :=
    hforest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hE : E(N.arcSubgraph S).ncard = S.card := by
    rw [edgeSet_arcSubgraph, Set.ncard_coe_finset]
  have hV : V(N.arcSubgraph S).ncard = Fintype.card V := by
    rw [vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcomp_card : (N.arcSubgraph S).componentCount =
      Fintype.card (N.arcSubgraph S).ConnectedComponent := by
    rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
  omega

/-- Invertibility of the square non-root incidence matrix of `N.arcSubgraph S` whenever the
non-root vertices are equinumerous with `S`. -/
theorem isUnit_nonrootIncMatrix_of_isForest (N : LidNetwork V E I) {S : Finset E}
    {root : (N.arcSubgraph S).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ V(C.1)) [DecidableEq V]
    (eArc : {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))} ≃ S) :
    IsUnit (Matrix.of fun
      (v : {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))})
      (e : {v : V // v ≠ root ((N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v))}) ↦
      N.incMatrix v.1 (eArc e).1) := by
  classical
  let G := N.arcSubgraph S
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let comp : V → G.ConnectedComponent := fun v ↦ G.connectedComponentOf v (Set.mem_univ v)
  have hroot_comp (C : G.ConnectedComponent) : comp (root C) = C :=
    (Graph.ConnectedComponent.eq_connectedComponentOf (hroot C)).symm
  let Vnonroot := {v : V // v ≠ root (comp v)}
  let T_tilde : Matrix Vnonroot Vnonroot ℝ :=
    Matrix.of fun (v : Vnonroot) (e : Vnonroot) ↦ N.incMatrix v.1 (eArc e).1
  rw [← Matrix.vecMul_injective_iff_isUnit, ← Matrix.coe_vecMulLinear,
    LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
  intro y hy
  let π : V → ℝ := fun v ↦ if hv : v = root (comp v) then 0 else y ⟨v, hv⟩
  have hπ_zero : π ᵥ* (N.incMatrix.submatrix id (Subtype.val : S → E)) = 0 := by
    ext ⟨e, he⟩
    have h0 := congrFun hy (eArc.symm ⟨e, he⟩)
    change (y ᵥ* T_tilde) (eArc.symm ⟨e, he⟩) = 0 at h0
    have hvec : (π ᵥ* (N.incMatrix.submatrix id (Subtype.val : S → E))) ⟨e, he⟩ =
        (y ᵥ* T_tilde) (eArc.symm ⟨e, he⟩) := by
      simp only [Matrix.vecMul, dotProduct, T_tilde, Matrix.of_apply, eArc.apply_symm_apply,
        Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp (N.nonrootRowEquiv hroot)]
      simp only [Fintype.sum_sum_type, nonrootRowEquiv_inl, nonrootRowEquiv_inr]
      have hroot0 : ∑ C : G.ConnectedComponent, π (root C) * N.incMatrix (root C) e = 0 :=
        Finset.sum_eq_zero fun C _ ↦ by
          have hrc : root C = root (comp (root C)) := by rw [hroot_comp C]
          dsimp only [π]
          rw [dite_eq_left hrc, zero_mul]
      have hroot0' : ∑ C : (N.arcSubgraph S).ConnectedComponent,
          π (root C) * N.incMatrix (root C) e = 0 := by
        convert hroot0
      rw [hroot0', add_zero]
      refine Fintype.sum_congr _ _ fun ⟨v, hv⟩ ↦ ?_
      dsimp only [π]
      rw [dite_eq_right hv]
    change _ = (0 : S → ℝ) ⟨e, he⟩
    rw [hvec, h0, Pi.zero_apply]
  obtain ⟨f, hf⟩ := (N.vecMul_incMatrix_submatrix_eq_zero_iff_connectedComponent S π).mp hπ_zero
  have hf0 (C : G.ConnectedComponent) : f C = 0 := by
    have hrc := hf (root C)
    change π (root C) = f (comp (root C)) at hrc
    rw [hroot_comp C] at hrc
    have hpi0 : π (root C) = 0 := by
      dsimp only [π]; exact dite_eq_left (by rw [hroot_comp C])
    linarith
  ext ⟨v, hv⟩
  have hv' := hf v
  change π v = f (comp v) at hv'
  rw [hf0 (comp v)] at hv'
  dsimp only [π] at hv'
  rwa [dite_eq_right hv] at hv'

/-- Given any forest `G = N.arcSubgraph S`, root selection `root C ∈ V(C.1)`, prescribed root
potentials `π_root`, and prescribed arc potential differences `w : S → ℝ`, there exists a unique
node potential vector `π : V → ℝ` matching `π_root` at every component root and satisfying
`π (src e) - π (tgt e) = w e` on every forest arc `e ∈ S`. -/
theorem existsUnique_potentials_of_isForest (N : LidNetwork V E I) {S : Finset E}
    (hforest : (N.arcSubgraph S).IsForest)
    {root : (N.arcSubgraph S).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ V(C.1))
    (π_root : (N.arcSubgraph S).ConnectedComponent → ℝ) (w : S → ℝ) :
    ∃! π : V → ℝ,
      (∀ C, π (root C) = π_root C) ∧
        ∀ e : S, π (N.graph.src e.1) - π (N.graph.tgt e.1) = w e := by
  classical
  let G := N.arcSubgraph S
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let comp : V → G.ConnectedComponent := fun v ↦ G.connectedComponentOf v (Set.mem_univ v)
  have hroot_comp (C : G.ConnectedComponent) : comp (root C) = C :=
    (Graph.ConnectedComponent.eq_connectedComponentOf (hroot C)).symm
  let Vnonroot := {v : V // v ≠ root (comp v)}
  have hcard : Fintype.card Vnonroot = Fintype.card S := by
    rw [Fintype.card_coe]; exact N.card_nonroot_eq_card_of_isForest hforest hroot
  let eArc : Vnonroot ≃ S := Fintype.equivOfCardEq hcard
  let T_tilde : Matrix Vnonroot Vnonroot ℝ :=
    Matrix.of fun v e ↦ N.incMatrix v.1 (eArc e).1
  have hunit : IsUnit T_tilde := N.isUnit_nonrootIncMatrix_of_isForest hroot eArc
  have hdecomp (π : V → ℝ) (hπr : ∀ C, π (root C) = π_root C) (k : Vnonroot) :
      π (N.graph.src (eArc k).1) - π (N.graph.tgt (eArc k).1) =
        ((fun v : Vnonroot ↦ π v.1) ᵥ* T_tilde) k +
          ∑ C : G.ConnectedComponent, π_root C * N.incMatrix (root C) (eArc k).1 := by
    rw [← N.vecMul_incMatrix_apply π (eArc k).1]
    simp only [Matrix.vecMul, dotProduct, T_tilde, Matrix.of_apply]
    rw [← Equiv.sum_comp (N.nonrootRowEquiv hroot), Fintype.sum_sum_type]
    simp only [nonrootRowEquiv_inl, nonrootRowEquiv_inr, hπr]
    congr 1
  let rhsVec : Vnonroot → ℝ := fun k ↦
    w (eArc k) - ∑ C : G.ConnectedComponent, π_root C * N.incMatrix (root C) (eArc k).1
  let y₀ : Vnonroot → ℝ := rhsVec ᵥ* T_tilde⁻¹
  have hy₀ : y₀ ᵥ* T_tilde = rhsVec := by
    simp [y₀, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  let π₀ : V → ℝ := fun v ↦ if hv : v = root (comp v) then π_root (comp v) else y₀ ⟨v, hv⟩
  have hπ₀_root (C : G.ConnectedComponent) : π₀ (root C) = π_root C := by
    dsimp only [π₀]
    rw [dite_eq_left (by rw [hroot_comp C]), hroot_comp C]
  have hπ₀_nonroot : (fun v : Vnonroot ↦ π₀ v.1) = y₀ := by
    ext ⟨v, hv⟩; dsimp only [π₀]; rw [dite_eq_right hv]
  refine ⟨π₀, ⟨hπ₀_root, fun e ↦ ?_⟩, fun π ⟨hπr, hπw⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := eArc.surjective e
    rw [hdecomp π₀ hπ₀_root k, hπ₀_nonroot, hy₀]
    simp [rhsVec]
  · have hy_eq : (fun v : Vnonroot ↦ π v.1) ᵥ* T_tilde = rhsVec := by
      ext k
      have hk := hπw (eArc k)
      rw [hdecomp π hπr k] at hk
      dsimp only [rhsVec]
      linarith
    have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hunit
    have hy : (fun v : Vnonroot ↦ π v.1) = y₀ := hinj (hy_eq.trans hy₀.symm)
    ext v
    by_cases hv : v = root (comp v)
    · rw [hv, hπr (comp v), hπ₀_root (comp v)]
    · have hv_eq : π v = y₀ ⟨v, hv⟩ := congrFun hy ⟨v, hv⟩
      dsimp only [π₀]
      rw [dite_eq_right hv, hv_eq]

/-- Given any forest `G = N.arcSubgraph S` and node supplies `d : V → ℝ` whose indicator sum over
every connected component of `G` is `0`, there exists a unique arc flow `y : S → ℝ` on `S`
satisfying `(N.incMatrix.submatrix id Subtype.val) *ᵥ y = d`. -/
theorem existsUnique_flows_of_isForest (N : LidNetwork V E I) {S : Finset E}
    (hforest : (N.arcSubgraph S).IsForest) (d : V → ℝ)
    (hd : ∀ C : (N.arcSubgraph S).ConnectedComponent,
      ∑ v : V, Set.indicator V(C.1) d v = 0) :
    ∃! y : S → ℝ, (N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ y = d := by
  classical
  let G := N.arcSubgraph S
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let root : G.ConnectedComponent → V := fun C ↦ Classical.choose C.property.nonempty
  have hroot (C : G.ConnectedComponent) : root C ∈ V(C.1) :=
    Classical.choose_spec C.property.nonempty
  let comp : V → G.ConnectedComponent := fun v ↦ G.connectedComponentOf v (Set.mem_univ v)
  have hroot_comp (C : G.ConnectedComponent) : comp (root C) = C :=
    (Graph.ConnectedComponent.eq_connectedComponentOf (hroot C)).symm
  let Vnonroot := {v : V // v ≠ root (comp v)}
  have hcard : Fintype.card Vnonroot = Fintype.card S := by
    rw [Fintype.card_coe]; exact N.card_nonroot_eq_card_of_isForest hforest hroot
  let eArc : Vnonroot ≃ S := Fintype.equivOfCardEq hcard
  let T_tilde : Matrix Vnonroot Vnonroot ℝ :=
    Matrix.of fun v e ↦ N.incMatrix v.1 (eArc e).1
  have hunit : IsUnit T_tilde := N.isUnit_nonrootIncMatrix_of_isForest hroot eArc
  let M : Matrix V S ℝ := N.incMatrix.submatrix id Subtype.val
  have hmul_nonroot (y : S → ℝ) (v : Vnonroot) :
      (M *ᵥ y) v.1 = (T_tilde *ᵥ (y ∘ eArc)) v := by
    simp only [M, T_tilde, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, Function.comp_apply]
    exact (Equiv.sum_comp eArc fun e ↦ N.incMatrix v.1 e.1 * y e).symm
  have hsum_comp_M (y : S → ℝ) (C : G.ConnectedComponent) :
      ∑ v : V, Set.indicator V(C.1) (M *ᵥ y) v = 0 := by
    have hpt (v : V) :
        Set.indicator V(C.1) (M *ᵥ y) v =
          ∑ e : S, Set.indicator V(C.1) (fun w ↦ N.incMatrix w e.1) v * y e := by
      by_cases hv : v ∈ V(C.1)
      · simp only [Set.indicator_of_mem hv, M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          id_eq]
      · simp [Set.indicator_of_notMem hv]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.sum_mul, N.sum_incMatrix_component_eq_treeDelta S C e.1,
      N.treeDelta_eq_zero_of_mem C e.2, zero_mul]
  let z₀ : Vnonroot → ℝ := T_tilde⁻¹ *ᵥ (fun v : Vnonroot ↦ d v.1)
  have hz₀ : T_tilde *ᵥ z₀ = fun v : Vnonroot ↦ d v.1 := by
    simp [z₀, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  let y₀ : S → ℝ := z₀ ∘ eArc.symm
  have hy₀_comp : y₀ ∘ eArc = z₀ := by ext k; simp [y₀]
  refine ⟨y₀, ?_, fun y hy ↦ ?_⟩
  · have hnonroot (v : V) (hv : v ≠ root (comp v)) : (M *ᵥ y₀) v = d v := by
      have hk := congrFun hz₀ ⟨v, hv⟩
      rw [hmul_nonroot y₀ ⟨v, hv⟩, hy₀_comp]
      exact hk
    ext v
    by_cases hv : v = root (comp v)
    · let C := comp v
      have hsum1 := hsum_comp_M y₀ C
      have hsum2 := hd C
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (root C))] at hsum1 hsum2
      rw [Set.indicator_of_mem (hroot C)] at hsum1 hsum2
      have herase :
          (∑ w ∈ Finset.univ.erase (root C), Set.indicator V(C.1) (M *ᵥ y₀) w) =
            ∑ w ∈ Finset.univ.erase (root C), Set.indicator V(C.1) d w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne : w ≠ root C := (Finset.mem_erase.mp hw).1
        by_cases hwC : w ∈ V(C.1)
        · have hcomp_w : comp w = C := (Graph.ConnectedComponent.eq_connectedComponentOf hwC).symm
          rw [Set.indicator_of_mem hwC, Set.indicator_of_mem hwC]
          exact hnonroot w (by rwa [hcomp_w])
        · simp [Set.indicator_of_notMem hwC]
      rw [hv]
      linarith
    · exact hnonroot v hv
  · have hz_eq : T_tilde *ᵥ (y ∘ eArc) = fun v : Vnonroot ↦ d v.1 := by
      ext v; rw [← hmul_nonroot y v, hy]
    have hinj := Matrix.mulVec_injective_of_isUnit hunit
    have hcomp_eq : y ∘ eArc = z₀ := hinj (hz_eq.trans hz₀.symm)
    ext e
    obtain ⟨k, rfl⟩ := eArc.surjective e
    simpa [y₀] using congrFun hcomp_eq k

/-! ### 3. Basis Connectivity, Acyclicity, and `(r - p + 1)`-Spanning Forest -/

namespace BasisPartition

variable {N : LidNetwork V E I}

/-- Given any basis partition `(B, L, U)` whose basis matrix `B` has rank `|V| + |I| - 1` (with
`Nonempty V`), the subgraph `N.arcSubgraph P.basicArcs` of all basic arcs is connected. -/
theorem connected_basicArcs_of_rank_eq (P : N.BasisPartition) [Nonempty V]
    (hrank : P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1) :
    (N.arcSubgraph P.basicArcs).Connected := by
  classical
  let G := N.arcSubgraph P.basicArcs
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let Ψ : (G.ConnectedComponent → ℝ) →ₗ[ℝ] (V ⊕ I → ℝ) :=
    { toFun := fun f ↦ Sum.elim (fun v ↦ f (G.connectedComponentOf v (Set.mem_univ v))) 0
      map_add' := fun f g ↦ by ext (v | t) <;> simp
      map_smul' := fun c f ↦ by ext (v | t) <;> simp }
  have hΨ_inj : Function.Injective Ψ := by
    intro f g hfg
    ext C
    obtain ⟨v, rfl⟩ := N.connectedComponentOf_surjective P.basicArcs C
    exact congrFun hfg (.inl v)
  have hΨ_ker : LinearMap.range Ψ ≤ LinearMap.ker P.basisMatrixᵀ.mulVecLin := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, P.basisMatrix_def]
    ext ⟨col, hcol⟩
    change (Ψ f ᵥ* N.constraintMatrix) col = 0
    have hcomp_eq : (Ψ f ᵥ* N.constraintMatrix) =
        Sum.elim ((fun v ↦ f (G.connectedComponentOf v (Set.mem_univ v))) ᵥ* N.incMatrix) 0 := by
      rw [N.constraintMatrix_def, Matrix.vecMul_fromBlocks]
      change Sum.elim
        ((fun v ↦ f (G.connectedComponentOf v (Set.mem_univ v))) ᵥ* N.incMatrix +
          (0 : I → ℝ) ᵥ* N.linkingMatrix)
        ((fun v ↦ f (G.connectedComponentOf v (Set.mem_univ v))) ᵥ* (0 : Matrix V I ℝ) +
          (0 : I → ℝ) ᵥ* (1 : Matrix I I ℝ)) = _
      simp
    rw [hcomp_eq]
    rcases col with e | t
    · have heB : e ∈ P.basicArcs := (P.mem_basicArcs e).mpr hcol
      have hisLink : G.IsLink e (N.graph.src e) (N.graph.tgt e) :=
        (N.graph.restrictGraph_isLink P.basicArcs e _ _).mpr ⟨heB, .inl ⟨rfl, rfl⟩⟩
      have hcomp :
          G.connectedComponentOf (N.graph.src e) (Set.mem_univ _) =
            G.connectedComponentOf (N.graph.tgt e) (Set.mem_univ _) :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hisLink.reachable
      simp [N.vecMul_incMatrix_apply, hcomp]
    · simp
  have hfin : G.componentCount ≤ Module.finrank ℝ (LinearMap.ker P.basisMatrixᵀ.mulVecLin) := by
    calc G.componentCount
        = Nat.card G.ConnectedComponent := Graph.componentCount_def
      _ = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
      _ = Module.finrank ℝ (G.ConnectedComponent → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
      _ = Module.finrank ℝ (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hΨ_inj).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker P.basisMatrixᵀ.mulVecLin) :=
            Submodule.finrank_mono hΨ_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker P.basisMatrixᵀ.mulVecLin
  have hrankT : Module.finrank ℝ (LinearMap.range P.basisMatrixᵀ.mulVecLin) =
      Fintype.card V + Fintype.card I - 1 := by
    change P.basisMatrixᵀ.rank = _
    rw [Matrix.rank_transpose P.basisMatrix, hrank]
  have hdom : Module.finrank ℝ (V ⊕ I → ℝ) = Fintype.card V + Fintype.card I := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  have hker_le : Module.finrank ℝ (LinearMap.ker P.basisMatrixᵀ.mulVecLin) ≤ 1 := by
    have hm : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  have hpos : 1 ≤ G.componentCount := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨G.connectedComponentOf v (Set.mem_univ v)⟩
  have hle1 : G.componentCount ≤ 1 := hfin.trans hker_le
  exact Graph.componentCount_eq_one_iff.mp (le_antisymm hle1 hpos)

/-- If the columns of `P.basisMatrix` are linearly independent, then the subgraph of basic
independent arcs `N.arcSubgraph P.basicIndepArcs` is a forest (cycle-free). -/
theorem isForest_basicIndepArcs_of_linearIndependent (P : N.BasisPartition)
    (hli : LinearIndependent ℝ P.basisMatrix.col) :
    (N.arcSubgraph P.basicIndepArcs).IsForest := by
  classical
  let Gind := N.arcSubgraph P.basicIndepArcs
  let Mind : Matrix V P.basicIndepArcs ℝ := N.incMatrix.submatrix id Subtype.val
  have hcol_inj : Function.Injective
      (fun e : P.basicIndepArcs ↦
        (⟨Sum.inl e.1, (P.mem_basicIndepArcs e.1).mp e.2 |>.1⟩ : P.B)) := by
    intro e₁ e₂ h
    simp only [Subtype.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext h
  have hli_sub : LinearIndependent ℝ
      (fun e : P.basicIndepArcs ↦
        P.basisMatrix.col ⟨Sum.inl e.1, (P.mem_basicIndepArcs e.1).mp e.2 |>.1⟩) :=
    hli.comp _ hcol_inj
  have hinj_mulVec : Function.Injective Mind.mulVec := by
    rw [← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
    intro y hy
    have hsum : ∑ e : P.basicIndepArcs, y e •
        P.basisMatrix.col ⟨Sum.inl e.1, (P.mem_basicIndepArcs e.1).mp e.2 |>.1⟩ = 0 := by
      ext (v | t)
      · have hv := congrFun hy v
        change (Mind *ᵥ y) v = 0 at hv
        simp only [Mind, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hv
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.col_apply, basisMatrix_apply, constraintMatrix_def,
          Matrix.fromBlocks_apply₁₁]
        simpa [mul_comm] using hv
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.col_apply, basisMatrix_apply, constraintMatrix_def,
          Matrix.fromBlocks_apply₂₁]
        exact Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ by
          have heInd : N.IsIndepArc e := (P.mem_basicIndepArcs e).mp he |>.2
          rw [N.linkingMatrix_apply_of_isIndepArc heInd, mul_zero]
    exact funext fun e ↦ linearIndependent_iff'.mp hli_sub Finset.univ y
      (by simpa using hsum) e (Finset.mem_univ e)
  have hrank_ind : Mind.rank = P.basicIndepArcs.card := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective Mind).mpr hinj_mulVec, Fintype.card_coe]
  have hcycl0 : Gind.cyclomaticNumber = 0 := by
    have hcyc_def := Graph.cyclomaticNumber_def Gind
    have hE : E(Gind).ncard = P.basicIndepArcs.card := by
      rw [edgeSet_arcSubgraph, Set.ncard_coe_finset]
    have hV : V(Gind).ncard = Fintype.card V := by
      rw [vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hle : V(Gind).ncard ≤ E(Gind).ncard + Gind.componentCount := by
      have : Finite V(Gind) := by rw [vertexSet_arcSubgraph]; infer_instance
      have : Finite E(Gind) := by rw [edgeSet_arcSubgraph]; infer_instance
      exact Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount (G := Gind)
    have hrank_formula := N.rank_incMatrix_submatrix_eq P.basicIndepArcs
    change Mind.rank = Fintype.card V - Gind.componentCount at hrank_formula
    have hcomp_le : Gind.componentCount ≤ Fintype.card V := by
      have : Finite V(Gind) := by rw [vertexSet_arcSubgraph]; infer_instance
      simpa [hV] using Graph.componentCount_le_ncard_vertexSet (G := Gind)
    omega
  have : Finite V(Gind) := by rw [vertexSet_arcSubgraph]; infer_instance
  have : Finite E(Gind) := by rw [edgeSet_arcSubgraph]; infer_instance
  exact Graph.cyclomaticNumber_eq_zero_iff_isForest.mp hcycl0

/-- Given any basis partition `(B, L, U)` with `|B| = |V| + |I| - 1` and
`rank(B) = |V| + |I| - 1`, the subgraph of basic independent arcs is free of cycles (a forest). -/
theorem isForest_basicIndepArcs_of_rank_eq (P : N.BasisPartition)
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hrank : P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1) :
    (N.arcSubgraph P.basicIndepArcs).IsForest := by
  apply P.isForest_basicIndepArcs_of_linearIndependent
  have hinj : Function.Injective P.basisMatrix.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective P.basisMatrix).mp
      (by rw [hrank, ← hcard, Fintype.card_coe])
  exact Matrix.mulVec_injective_iff.mp hinj

/-- If `|B| = |V| + |I| - 1` (with `Nonempty V`) and the basic independent arcs form a forest
`F = N.arcSubgraph P.basicIndepArcs`, then `r = |basicInterdepVars|` satisfies `|I| ≤ r` and `F`
has `r - |I| + 1` connected components. -/
theorem card_interdep_ge_and_componentCount_eq (P : N.BasisPartition) [Nonempty V]
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest) :
    Fintype.card I ≤ P.basicInterdepVars.card ∧
      (N.arcSubgraph P.basicIndepArcs).componentCount =
        P.basicInterdepVars.card - Fintype.card I + 1 := by
  classical
  let _ : Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent :=
    Fintype.ofFinite (N.arcSubgraph P.basicIndepArcs).ConnectedComponent
  have hfinV : Finite V(N.arcSubgraph P.basicIndepArcs) := by
    rw [vertexSet_arcSubgraph]; infer_instance
  have hid := hforest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hE : E(N.arcSubgraph P.basicIndepArcs).ncard = P.basicIndepArcs.card := by
    rw [edgeSet_arcSubgraph, Set.ncard_coe_finset]
  have hV : V(N.arcSubgraph P.basicIndepArcs).ncard = Fintype.card V := by
    rw [vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hB := P.card_B_eq_indep_add_interdep
  have hcomp_pos : 1 ≤ (N.arcSubgraph P.basicIndepArcs).componentCount := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr
      ⟨(N.arcSubgraph P.basicIndepArcs).connectedComponentOf v (Set.mem_univ v)⟩
  have hm : 1 ≤ Fintype.card V := Fintype.card_pos
  have hid' : Fintype.card V =
      P.basicIndepArcs.card + (N.arcSubgraph P.basicIndepArcs).componentCount := by
    rw [← hV, ← hE]; exact hid
  exact ⟨by omega, by omega⟩

/-- Whenever `N.arcSubgraph P.basicIndepArcs` is a forest, it is a spanning forest of
`N.graph.toGraph`. -/
theorem isSpanningForest_of_isForest (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest) :
    (N.arcSubgraph P.basicIndepArcs).IsForest ∧
      V(N.arcSubgraph P.basicIndepArcs) = V(N.graph.toGraph) ∧
      N.arcSubgraph P.basicIndepArcs ≤s N.graph.toGraph := by
  refine ⟨hforest, ?_, ?_⟩
  · simp
  · exact ⟨Graph.restrict_le, rfl⟩

end BasisPartition

end LidNetwork

end Papers.arxiv_2102_05248
