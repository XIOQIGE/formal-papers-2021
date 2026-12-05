module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.FaceIntersections
public import Papers.arxiv_2112_09028.OuterTriangulations
public import Papers.arxiv_2112_09028.Wavefunction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2112_09028.AmplitudeExamples
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# One-Loop Triangle Graph Wavefunction Representations (Appendix B)

This module formalizes the one-loop triangle (`triangleGraph`) cosmological-polytope analysis and
physical wavefunction representations from Appendix B (`CP_CR.tex:3410-3719`) of Benincasa and
Torres Bobadilla (`arXiv:2112.09028v2`):

1. **Triangle polytope face geometry**: explicit coordinates of the `9` polytope vertices
   `triVertex` and `10` connected subgraph facet covectors `triSubgraph` (`triG1`--`triG3`,
   `triGa`--`triGc`, `triG12`, `triG23`, `triG31`, `triangleGraph`), integer LU determinant
   verification (`abs_det_eq_of_intLU`), and exact codimension-2/3 face characterizations.
2. **OFPT representation (`eq:1L3sOFPT`, `eq:1L3sGcOFPT`, `eq:1L3sOFPTf`)**: exact
   characterization of the `6` compatible codimension-2 boundaries outside
   `{triangleGraph, triG1, triG2, triG3}`, non-degeneracy (`|det| = 8`), and 6-cone dual
   triangulation of `canonicalFunction triangleGraph` and `wavefunctionIntegrand triangleGraph`.
3. **Repaired mixed representations (`eq:1l3sRa`, `eq:1L3sGcRa`, `eq:1l3sRaF`, cyclic
   relabellings)**: exact classification of the `10` valid codimension-3 boundaries (the `8`
   reported in `eq:1L3sGcRa` plus `{triG1, triG2, triG23}` and `{triG1, triG2, triG31}`),
   `|det| = 8`, complementary markings (`fig:Zeros`), and the repaired 10-term representations for
   all three cyclic anchors `{triGa, triG12, triG3}`, `{triGb, triG23, triG1}`, and
   `{triGc, triG31, triG2}`.
4. **Two-site outer representation (`eq:1l3sRij`, `eq:1l3sGcRij`, `eq:1l3sRijF`)**: exact
   classification of all `10` codimension-3 boundaries outside `{triG12, triG23, triG31}`
   (`finrank = 3`, `|det| = 8`) and exact 10-term `canonicalFunction` / `wavefunctionIntegrand`
   identities.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory
open scoped Matrix

section PolytopeHelpers

/-- Coordinate equivalence `Fin 3 ⊕ Fin 3 ≃ Fin 6` matching `(x_0, x_1, x_2, y_0, y_1, y_2)`. -/
def triCoordEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
    | .inr 0 => 3 | .inr 1 => 4 | .inr 2 => 5
  invFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2
    | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2
  left_inv x := by rcases x with x | x <;> fin_cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem triCoordEquiv_apply (x : Fin 3 ⊕ Fin 3) :
    triCoordEquiv x = match x with
      | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
      | .inr 0 => 3 | .inr 1 => 4 | .inr 2 => 5 := by
  unfold triCoordEquiv; rfl

/-- Exact absolute determinant computation over `ℝ` from a permuted integer `LU` factorization. -/
theorem abs_det_eq_of_intLU {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq (V ⊕ E)] (e : V ⊕ E ≃ Fin n) (B : (V ⊕ E) → (V ⊕ E → ℝ))
    (M L U : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    (hM : ∀ i j, (M (e i) (e j) : ℝ) = B i j)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hLU : ∀ i j : Fin n, (∑ k : Fin n, L i k * U k j) = M (σ i) j)
    (d : ℕ) (hd : |(∏ i : Fin n, L i i * U i i : ℤ)| = (d : ℤ)) :
    |Matrix.det (Matrix.of B)| = (d : ℝ) := by
  let MR := Matrix.of fun i j ↦ (M i j : ℝ)
  let LR := Matrix.of fun i j ↦ (L i j : ℝ)
  let UR := Matrix.of fun i j ↦ (U i j : ℝ)
  have hre : Matrix.reindex e e (Matrix.of B) = MR :=
    Matrix.ext fun i j ↦ by simpa [MR] using (hM (e.symm i) (e.symm j)).symm
  have hperm : MR.submatrix σ id = LR * UR := Matrix.ext fun i j ↦ by
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.mul_apply, LR, UR, MR]
    exact_mod_cast (hLU i j).symm
  have hdet_LU : (LR * UR).det = ((∏ i : Fin n, L i i * U i i : ℤ) : ℝ) := by
    rw [Matrix.det_mul,
      Matrix.det_of_isLowerTriangular LR (fun i j hij ↦ by simp [LR, hL i j hij]),
      Matrix.det_of_isUpperTriangular (fun i j hij ↦ by simp [UR, hU i j hij])]
    simp [LR, UR, Finset.prod_mul_distrib]
  have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h_abs := congrArg abs (show ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of B).det =
      ((∏ i : Fin n, L i i * U i i : ℤ) : ℝ) by
    rw [← hdet_LU, ← hperm, Matrix.det_permute, ← hre, Matrix.det_reindex_self])
  rw [abs_mul, hsign, one_mul] at h_abs
  exact h_abs.trans (by exact_mod_cast hd)

/-- Evaluates `facetVec G H` from boolean membership predicates `pS` on sites and `pES` on edges. -/
theorem facetVec_of_bool {V E : Type*} {G H : Graph V E} {pS : V → Bool}
    {pES : E → Bool} {u v : E → V} (hV : ∀ s, s ∈ V(H) ↔ pS s = true)
    (hE : ∀ f, f ∈ E(H) ↔ pES f = true) (hl : ∀ f, G.IsLink f (u f) (v f)) :
    ∀ idx, facetVec G H idx = Sum.elim (fun s ↦ if pS s then (1 : ℝ) else 0)
      (fun f ↦ if pES f then 0 else
        (if pS (u f) then 1 else 0) + (if pS (v f) then 1 else 0)) idx
  | .inl s => by classical simp [hV]
  | .inr f => by
    classical
    by_cases hf : pES f = true
    · simp [facetVec_inr_of_mem G H ((hE f).2 hf), hf]
    · simp [facetVec_inr_of_isLink (hl f) (mt (hE f).1 hf), hV, hf]

/-- Rank-3 span identity from a 3-element linearly independent vector family. -/
theorem finrank_span_triple_eq_three {V E : Type*} {v₀ v₁ v₂ : V ⊕ E → ℝ}
    (hli : LinearIndependent ℝ ![v₀, v₁, v₂]) :
    Module.finrank ℝ (Submodule.span ℝ ({v₀, v₁, v₂} : Set (V ⊕ E → ℝ))) = 3 := by
  rw [show ({v₀, v₁, v₂} : Set (V ⊕ E → ℝ)) = Set.range ![v₀, v₁, v₂] from by
      ext z; exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩,
    finrank_span_eq_card hli, Fintype.card_fin]

private theorem triangleGraph_vertexSet : V(triangleGraph) = Set.univ :=
  triangleGraph_def ▸ mkGraph_vertexSet _ _
private theorem triangleGraph_edgeSet : E(triangleGraph) = Set.univ :=
  triangleGraph_def ▸ mkGraph_edgeSet _ _
private theorem triangleGraph_isLink (e : Fin 3) : triangleGraph.IsLink e e (e + 1) := by
  rw [triangleGraph_def, mkGraph_isLink]; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩
private theorem triangleGraph_isLink_iff (e u v : Fin 3) :
    triangleGraph.IsLink e u v ↔
      (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
      (e = 2 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))) := by
  rw [triangleGraph_def, mkGraph_isLink]; fin_cases e <;> simp

private theorem triPair_edgeSet (e f : Fin 3) :
    f ∈ E(triangleGraph.induce ({e, e + 1} : Set (Fin 3))) ↔ f = e := by
  rw [Graph.edgeSet_induce, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, v, hl, hu, hv⟩ ↦ ?_,
    fun h ↦ by subst f; exact ⟨e, e + 1, triangleGraph_isLink e, by simp, by simp⟩⟩
  rw [triangleGraph_isLink_iff] at hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  fin_cases e <;> fin_cases f <;> rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl <;> simp_all

/-- Enumeration of the `10` connected subgraphs of `triangleGraph`: `0 ↦ G`, `1..3 ↦ g_1..g_3`,
`4..6 ↦ g_a..g_c`, `7..9 ↦ g_{12}, g_{23}, g_{31}`. -/
def triSubgraph : Fin 10 → Graph (Fin 3) (Fin 3)
  | 0 => triangleGraph
  | 1 => triG1 | 2 => triG2 | 3 => triG3
  | 4 => triGa | 5 => triGb | 6 => triGc
  | 7 => triG12 | 8 => triG23 | 9 => triG31

@[simp] theorem triSubgraph_zero : triSubgraph 0 = triangleGraph := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_one : triSubgraph 1 = triG1 := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_two : triSubgraph 2 = triG2 := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_three : triSubgraph 3 = triG3 := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_four : triSubgraph 4 = triGa := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_five : triSubgraph 5 = triGb := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_six : triSubgraph 6 = triGc := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_seven : triSubgraph 7 = triG12 := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_eight : triSubgraph 8 = triG23 := by unfold triSubgraph; rfl
@[simp] theorem triSubgraph_nine : triSubgraph 9 = triG31 := by unfold triSubgraph; rfl

/-- Integer facet covectors of the `10` connected subgraphs of `triangleGraph` in coordinates
`(x_0, x_1, x_2, y_0, y_1, y_2)`. -/
def triFacetInt : Fin 10 → Fin 6 → ℤ :=
  ![ ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1], ![0, 1, 0, 1, 1, 0], ![0, 0, 1, 0, 1, 1],
     ![1, 1, 1, 2, 0, 0], ![1, 1, 1, 0, 2, 0], ![1, 1, 1, 0, 0, 2],
     ![1, 1, 0, 0, 1, 1], ![0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 1, 0] ]

theorem triFacetInt_def : triFacetInt =
    ![ ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1], ![0, 1, 0, 1, 1, 0], ![0, 0, 1, 0, 1, 1],
       ![1, 1, 1, 2, 0, 0], ![1, 1, 1, 0, 2, 0], ![1, 1, 1, 0, 0, 2],
       ![1, 1, 0, 0, 1, 1], ![0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 1, 0] ] := by
  unfold triFacetInt; rfl

theorem triSubgraph_le : ∀ k : Fin 10, triSubgraph k ≤ triangleGraph
  | 0 => le_rfl
  | 1 => triG1_le | 2 => triG2_le | 3 => triG3_le
  | 4 => triGa_le | 5 => triGb_le | 6 => triGc_le
  | 7 => triG12_le | 8 => triG23_le | 9 => triG31_le

theorem triSubgraph_connected : ∀ k : Fin 10, (triSubgraph k).Connected
  | 0 => triangleGraph_connected
  | 1 => triG1_connected | 2 => triG2_connected | 3 => triG3_connected
  | 4 => triGa_connected | 5 => triGb_connected | 6 => triGc_connected
  | 7 => triG12_connected | 8 => triG23_connected | 9 => triG31_connected

theorem triSubgraph_facetVec (k : Fin 10) (idx : Fin 3 ⊕ Fin 3) :
    (triFacetInt k (triCoordEquiv idx) : ℝ) = facetVec triangleGraph (triSubgraph k) idx := by
  have hG := facetVec_of_bool (G := triangleGraph) (H := triangleGraph) (pS := fun _ ↦ true)
    (pES := fun _ ↦ true) (fun _ ↦ by simp [triangleGraph_vertexSet])
    (fun _ ↦ by simp [triangleGraph_edgeSet]) triangleGraph_isLink idx
  have hs (s₀ : Fin 3) := facetVec_of_bool (G := triangleGraph)
    (H := singleSiteSubgraphs triangleGraph s₀) (pS := fun s ↦ decide (s = s₀))
    (pES := fun _ ↦ false) (fun _ ↦ by simp [singleSiteSubgraphs_def])
    (fun _ ↦ by simp [singleSiteSubgraphs_def]) triangleGraph_isLink idx
  have hco (e₀ : Fin 3) := facetVec_of_bool (G := triangleGraph)
    (H := coEdgeSubgraphs triangleGraph e₀) (pS := fun _ ↦ true)
    (pES := fun f ↦ decide (f ≠ e₀))
    (fun _ ↦ by simp [coEdgeSubgraphs_def, triangleGraph_vertexSet])
    (fun _ ↦ by simp [coEdgeSubgraphs_def, triangleGraph_edgeSet]) triangleGraph_isLink idx
  have hp (e₀ : Fin 3) := facetVec_of_bool (G := triangleGraph)
    (H := triangleGraph.induce {e₀, e₀ + 1}) (pS := fun s ↦ decide (s = e₀ ∨ s = e₀ + 1))
    (pES := fun f ↦ decide (f = e₀)) (fun _ ↦ by simp) (fun _ ↦ by simp [triPair_edgeSet])
    triangleGraph_isLink idx
  fin_cases k <;> unfold triSubgraph <;>
    simp only [triG1_def, triG2_def, triG3_def, triGa_def, triGb_def, triGc_def,
      triG12_def, triG23_def, triG31_def]
  all_goals first
    | rw [hG] | rw [hs] | rw [hco]
    | rw [show ({0, 1} : Set (Fin 3)) = {(0 : Fin 3), 0 + 1} from rfl, hp]
    | rw [show ({1, 2} : Set (Fin 3)) = {(1 : Fin 3), 1 + 1} from rfl, hp]
    | rw [show ({2, 0} : Set (Fin 3)) = {(2 : Fin 3), 2 + 1} from rfl, hp]
  all_goals (rcases idx with s | f <;> [fin_cases s; fin_cases f] <;>
    dsimp [triFacetInt, triCoordEquiv] <;> norm_num)

theorem subgraphEnergy_triSubgraph (k : Fin 10) (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph (triSubgraph k) (Sum.elim x y) =
      ∑ m : Fin 6, (triFacetInt k m : ℝ) * (Sum.elim x y) (triCoordEquiv.symm m) := by
  rw [subgraphEnergy_def, ← triCoordEquiv.symm.sum_comp]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← triSubgraph_facetVec k (triCoordEquiv.symm m), Equiv.apply_symm_apply]

theorem subgraphEnergy_triSubgraph_pos {x y : Fin 3 → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e)
    (k : Fin 10) : 0 < subgraphEnergy triangleGraph (triSubgraph k) (Sum.elim x y) := by
  rw [subgraphEnergy_triSubgraph, Fin.sum_univ_six]
  have _ := hx 0; have _ := hx 1; have _ := hx 2
  have _ := hy 0; have _ := hy 1; have _ := hy 2
  fin_cases k <;> dsimp [triFacetInt, triCoordEquiv] <;> norm_num <;> positivity

theorem triSubgraph_injective : Function.Injective triSubgraph := by
  intro a b h
  have hvec : triFacetInt a = triFacetInt b := by
    ext j
    have h1 := congrFun (congrArg (facetVec triangleGraph) h) (triCoordEquiv.symm j)
    rw [← triSubgraph_facetVec a, ← triSubgraph_facetVec b, Equiv.apply_symm_apply] at h1
    exact Int.cast_injective h1
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hvec; decide)

/-- Self subgraph energy of `triangleGraph`: `x 0 + x 1 + x 2`. -/
theorem subgraphEnergy_triangle_self (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph triangleGraph (Sum.elim x y) = x 0 + x 1 + x 2 := by
  have h := subgraphEnergy_triSubgraph 0 x y
  dsimp [triSubgraph, triFacetInt, triCoordEquiv] at h
  rw [h, Fin.sum_univ_six]; norm_num

/-- Enumeration of the `9` polytope vertices of `triangleGraph`. -/
noncomputable def triVertex : Fin 9 → Fin 3 ⊕ Fin 3 → ℝ
  | 0 => edgeMidVertex 0 0 1 | 1 => edgeMidVertex 1 1 2 | 2 => edgeMidVertex 2 2 0
  | 3 => edgeEndVertex 0 0 1 | 4 => edgeEndVertex 0 1 0 | 5 => edgeEndVertex 1 1 2
  | 6 => edgeEndVertex 1 2 1 | 7 => edgeEndVertex 2 2 0 | 8 => edgeEndVertex 2 0 2

/-- Integer coordinates of the `9` polytope vertices of `triangleGraph` under `triCoordEquiv`. -/
def triVertexInt : Fin 9 → Fin 6 → ℤ :=
  ![ ![1, 1, 0, -1, 0, 0], ![0, 1, 1, 0, -1, 0], ![1, 0, 1, 0, 0, -1],
     ![1, -1, 0, 1, 0, 0], ![-1, 1, 0, 1, 0, 0], ![0, 1, -1, 0, 1, 0],
     ![0, -1, 1, 0, 1, 0], ![-1, 0, 1, 0, 0, 1], ![1, 0, -1, 0, 0, 1] ]

theorem triVertex_zero : triVertex 0 = edgeMidVertex 0 0 1 := by unfold triVertex; rfl
theorem triVertex_one : triVertex 1 = edgeMidVertex 1 1 2 := by unfold triVertex; rfl
theorem triVertex_two : triVertex 2 = edgeMidVertex 2 2 0 := by unfold triVertex; rfl
theorem triVertex_three : triVertex 3 = edgeEndVertex 0 0 1 := by unfold triVertex; rfl
theorem triVertex_four : triVertex 4 = edgeEndVertex 0 1 0 := by unfold triVertex; rfl
theorem triVertex_five : triVertex 5 = edgeEndVertex 1 1 2 := by unfold triVertex; rfl
theorem triVertex_six : triVertex 6 = edgeEndVertex 1 2 1 := by unfold triVertex; rfl
theorem triVertex_seven : triVertex 7 = edgeEndVertex 2 2 0 := by unfold triVertex; rfl
theorem triVertex_eight : triVertex 8 = edgeEndVertex 2 0 2 := by unfold triVertex; rfl

theorem triVertexInt_def : triVertexInt =
    ![ ![1, 1, 0, -1, 0, 0], ![0, 1, 1, 0, -1, 0], ![1, 0, 1, 0, 0, -1],
       ![1, -1, 0, 1, 0, 0], ![-1, 1, 0, 1, 0, 0], ![0, 1, -1, 0, 1, 0],
       ![0, -1, 1, 0, 1, 0], ![-1, 0, 1, 0, 0, 1], ![1, 0, -1, 0, 0, 1] ] := by
  unfold triVertexInt; rfl

theorem triVertex_apply (m : Fin 9) (idx : Fin 3 ⊕ Fin 3) :
    triVertex m idx = (triVertexInt m (triCoordEquiv idx) : ℝ) := by
  fin_cases m <;> (rcases idx with s | e <;> [fin_cases s; fin_cases e]) <;>
    simp [triVertex, triVertexInt, triCoordEquiv]

theorem polytopeVertices_triangleGraph_eq_range :
    polytopeVertices triangleGraph = Set.range triVertex := by
  ext z; simp only [mem_polytopeVertices_iff, Set.mem_range]
  refine ⟨fun ⟨e, u, v, hl, hz⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [triangleGraph_isLink_iff] at hl
    rcases hz with rfl | rfl <;> rcases hl with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨0, rfl⟩, ⟨0, edgeMidVertex_comm _ _ _⟩, ⟨1, rfl⟩, ⟨1, edgeMidVertex_comm _ _ _⟩,
      ⟨2, rfl⟩, ⟨2, edgeMidVertex_comm _ _ _⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩,
      ⟨7, rfl⟩, ⟨8, rfl⟩]
  · rw [← hm]; fin_cases m <;> dsimp [triVertex] <;> first
      | exact ⟨_, _, _, triangleGraph_isLink _, .inl rfl⟩
      | exact ⟨_, _, _, triangleGraph_isLink _, .inr rfl⟩
      | exact ⟨_, _, _, (triangleGraph_isLink _).symm, .inr rfl⟩

/-- Linear independence of any finite family `ms : Fin r → Fin 9` of `triangleGraph` vertices
certified by an integer dual family `D : Fin r → Fin 6 → ℤ`. -/
theorem triVertex_linearIndependent_of_intDual {r : ℕ} (ms : Fin r → Fin 9)
    (D : Fin r → Fin 6 → ℤ)
    (hD : ∀ i j : Fin r, ((∑ k : Fin 6, triVertexInt (ms i) k * D j k) = 0) ↔ i ≠ j) :
    LinearIndependent ℝ (fun i ↦ triVertex (ms i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hsum : ∑ idx : Fin 3 ⊕ Fin 3, (D j (triCoordEquiv idx) : ℝ) *
      (∑ i : Fin r, c i • triVertex (ms i)) idx = 0 := by
    simp only [hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hterm (i : Fin r) : (∑ idx : Fin 3 ⊕ Fin 3,
      (D j (triCoordEquiv idx) : ℝ) * (c i * triVertex (ms i) idx)) =
      c i * ((∑ k : Fin 6, triVertexInt (ms i) k * D j k : ℤ) : ℝ) := by
    rw [← triCoordEquiv.symm.sum_comp]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Equiv.apply_symm_apply, triVertex_apply, Equiv.apply_symm_apply]
    ring
  simp_rw [hterm] at hsum
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [((hD i j).2 hij), Int.cast_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h)] at hsum
  have hne : ((∑ k : Fin 6, triVertexInt (ms j) k * D j k : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast mt (hD j j).1 (not_not.2 rfl)
  exact (mul_eq_zero.1 hsum).resolve_right hne

/-- Computes `interFaceVertices triangleGraph (fun i ↦ triSubgraph (ks i))` from an integer
orthogonal-membership decidability check on `triFacetInt` and `triVertexInt`. -/
theorem triInterFaceVertices_eq_image {ι : Type*} (ks : ι → Fin 10)
    (S : Finset (Fin 9))
    (h : ∀ m : Fin 9, (∀ i, (∑ j : Fin 6, triFacetInt (ks i) j * triVertexInt m j) = 0) ↔
      m ∈ S) :
    interFaceVertices triangleGraph (fun i ↦ triSubgraph (ks i)) =
      triVertex '' (S : Set (Fin 9)) := by
  have he (k : Fin 10) (m : Fin 9) :
      subgraphEnergy triangleGraph (triSubgraph k) (triVertex m) = 0 ↔
        (∑ j : Fin 6, triFacetInt k j * triVertexInt m j) = 0 := by
    rw [subgraphEnergy_def, ← triCoordEquiv.symm.sum_comp]
    simp only [← triSubgraph_facetVec, triVertex_apply, Equiv.apply_symm_apply]
    exact_mod_cast Iff.rfl
  ext z; simp only [mem_interFaceVertices_iff, polytopeVertices_triangleGraph_eq_range,
    Set.mem_range, Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, rfl⟩, hm⟩
    exact ⟨m, (h m).1 fun i ↦ (he (ks i) m).1 (hm i), rfl⟩
  · rintro ⟨m, hmS, rfl⟩
    exact ⟨⟨m, rfl⟩, fun i ↦ (he (ks i) m).2 ((h m).2 hmS i)⟩

private theorem forall_fin3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Exact vertex set of a codimension-3 intersection on `triangleGraph` from integer checks. -/
theorem triInterFaceVertices_triple (a b c : Fin 10) (m₀ m₁ m₂ : Fin 9)
    (h : ∀ m : Fin 9, ((∑ j : Fin 6, triFacetInt a j * triVertexInt m j) = 0 ∧
        (∑ j : Fin 6, triFacetInt b j * triVertexInt m j) = 0 ∧
        (∑ j : Fin 6, triFacetInt c j * triVertexInt m j) = 0) ↔
        m = m₀ ∨ m = m₁ ∨ m = m₂) :
    interFaceVertices triangleGraph ![triSubgraph a, triSubgraph b, triSubgraph c] =
      {triVertex m₀, triVertex m₁, triVertex m₂} := by
  have himg := triInterFaceVertices_eq_image ![a, b, c] {m₀, m₁, m₂} fun m ↦ by
    simpa only [forall_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] using h m
  rw [show ![triSubgraph a, triSubgraph b, triSubgraph c] = fun i ↦ triSubgraph (![a, b, c] i)
      from funext fun i ↦ by fin_cases i <;> rfl,
    himg]
  ext z
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨m, rfl | rfl | rfl, rfl⟩; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)],
    by rintro (rfl | rfl | rfl); exacts [⟨m₀, .inl rfl, rfl⟩, ⟨m₁, .inr (.inl rfl), rfl⟩,
      ⟨m₂, .inr (.inr rfl), rfl⟩]⟩

/-- Exact vertex set of a codimension-2 scattering intersection on `triangleGraph`. -/
theorem triScatteringFaceVertices_pair (a b : Fin 10) (m₀ m₁ m₂ : Fin 9)
    (h : ∀ m : Fin 9, ((∑ j : Fin 6, triFacetInt 0 j * triVertexInt m j) = 0 ∧
        (∑ j : Fin 6, triFacetInt a j * triVertexInt m j) = 0 ∧
        (∑ j : Fin 6, triFacetInt b j * triVertexInt m j) = 0) ↔
        m = m₀ ∨ m = m₁ ∨ m = m₂) :
    scatteringFaceVertices triangleGraph ![triSubgraph a, triSubgraph b] =
      {triVertex m₀, triVertex m₁, triVertex m₂} := by
  rw [scatteringFaceVertices_eq_interFaceVertices,
    ← triInterFaceVertices_triple 0 a b m₀ m₁ m₂ h]
  ext z; simp only [mem_interFaceVertices_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Unique.forall_iff, Fin.forall_fin_two, forall_fin3, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rfl

/-- Computes `|det (Matrix.of fun k ↦ facetVec triangleGraph (F k))| = 8` from a permuted
integer `LU` factorization on `triSubgraph` rows. -/
theorem triDet_eq_eight (r : Fin 6 → Fin 10) (F : Fin 3 ⊕ Fin 3 → Graph (Fin 3) (Fin 3))
    (hF : ∀ i, F i = triSubgraph (r (triCoordEquiv i))) (L U : Fin 6 → Fin 6 → ℤ)
    (σ : Equiv.Perm (Fin 6)) (hL : ∀ i j : Fin 6, i < j → L i j = 0)
    (hU : ∀ i j : Fin 6, j < i → U i j = 0)
    (hLU : ∀ i j : Fin 6, (∑ k : Fin 6, L i k * U k j) = triFacetInt (r (σ i)) j)
    (hd : |(∏ i : Fin 6, L i i * U i i : ℤ)| = (8 : ℤ)) :
    |Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (F k))| = 8 :=
  abs_det_eq_of_intLU triCoordEquiv _ (fun a b ↦ triFacetInt (r a) b) L U σ
    (fun i j ↦ by rw [hF i, ← triSubgraph_facetVec]) hL hU hLU 8 hd

private def mkLU6 (a b c d r4 r5 : Fin 6 → ℤ) : Fin 6 → Fin 6 → ℤ := ![a, b, c, d, r4, r5]

private def permOf (p q : Fin 6 → Fin 6) (h : ∀ i : Fin 6, q (p i) = i ∧ p (q i) = i) :
    Equiv.Perm (Fin 6) where
  toFun := p
  invFun := q
  left_inv i := (h i).1
  right_inv i := (h i).2

private def dot6 (u v : Fin 6 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5

private theorem sum_fin6_mul_eq_dot6 (u v : Fin 6 → ℤ) :
    (∑ j : Fin 6, u j * v j) = dot6 u v := by
  simp only [Fin.sum_univ_six, dot6]

private theorem triDet_eq_eight_fast (r : Fin 6 → Fin 10)
    (F : Fin 3 ⊕ Fin 3 → Graph (Fin 3) (Fin 3))
    (hF : ∀ i, F i = triSubgraph (r (triCoordEquiv i))) (L U : Fin 6 → Fin 6 → ℤ)
    (σ : Equiv.Perm (Fin 6)) (hL : ∀ i j : Fin 6, i < j → L i j = 0)
    (hU : ∀ i j : Fin 6, j < i → U i j = 0)
    (hLU : ∀ i j : Fin 6, dot6 (L i) (fun k ↦ U k j) = triFacetInt (r (σ i)) j)
    (hd : |L 0 0 * U 0 0 * (L 1 1 * U 1 1) * (L 2 2 * U 2 2) *
        (L 3 3 * U 3 3) * (L 4 4 * U 4 4) * (L 5 5 * U 5 5)| = (8 : ℤ)) :
    |Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (F k))| = 8 :=
  triDet_eq_eight r F hF L U σ hL hU
    (fun i j ↦ by rw [sum_fin6_mul_eq_dot6 (L i) (fun k ↦ U k j), hLU i j])
    (by rw [Fin.prod_univ_six]; convert hd using 2)

private theorem triInterFace_finrank_le_list {ι : Type*} (F : ι → Graph (Fin 3) (Fin 3))
    (ks : ι → Fin 10) (hF : ∀ i, F i = triSubgraph (ks i)) (L : List (Fin 9))
    (h : ∀ m : Fin 9, (∀ i, dot6 (triFacetInt (ks i)) (triVertexInt m) = 0) → m ∈ L) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices triangleGraph F)) ≤ L.length := by
  classical
  have himg : interFaceVertices triangleGraph F ⊆ ↑(L.toFinset.image triVertex) := by
    intro z hz
    rw [mem_interFaceVertices_iff, polytopeVertices_triangleGraph_eq_range] at hz
    rcases hz with ⟨⟨m, rfl⟩, hm⟩
    simp only [Finset.coe_image, List.coe_toFinset, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨m, h m fun i ↦ ?_, rfl⟩
    have hi := hm i
    rw [hF i, subgraphEnergy_def, ← triCoordEquiv.symm.sum_comp] at hi
    simp only [← triSubgraph_facetVec, triVertex_apply, Equiv.apply_symm_apply] at hi
    rw [← sum_fin6_mul_eq_dot6]
    exact_mod_cast hi
  refine (Submodule.finrank_mono (Submodule.span_mono himg)).trans ?_
  refine (finrank_span_le_card _).trans ?_
  refine (Finset.card_le_card (t := L.toFinset.image triVertex) fun z hz ↦ ?_).trans
    (Finset.card_image_le.trans (List.toFinset_card_le L))
  simpa only [Set.mem_toFinset, Finset.mem_coe] using hz

private theorem triInterFace_finrank_eq_fast {ι : Type*} {r : ℕ} (ks : ι → Fin 10)
    (ms : Fin r → Fin 9) (D : Fin r → Fin 6 → ℤ)
    (hD : ∀ i j : Fin r, (dot6 (triVertexInt (ms i)) (D j) = 0) ↔ i ≠ j)
    (h : ∀ m : Fin 9, (∀ i, dot6 (triFacetInt (ks i)) (triVertexInt m) = 0) ↔ ∃ i, m = ms i) :
    Module.finrank ℝ
        (Submodule.span ℝ (interFaceVertices triangleGraph (fun i ↦ triSubgraph (ks i)))) =
      r := by
  have himg := triInterFaceVertices_eq_image ks (Finset.univ.image ms) (fun m ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine (Iff.trans ?_ (h m)).trans (exists_congr fun i ↦ eq_comm)
    simp only [sum_fin6_mul_eq_dot6])
  rw [himg, show triVertex '' ↑(Finset.univ.image ms) = Set.range (fun i ↦ triVertex (ms i)) from
      by ext z; simp,
    finrank_span_eq_card (triVertex_linearIndependent_of_intDual ms D (fun i j ↦ by
      simpa only [sum_fin6_mul_eq_dot6] using hD i j)),
    Fintype.card_fin]

end PolytopeHelpers

section OFPTRepresentation

/-- The `6` compatible `6 × 6` simplex index rows for the `triangleGraph` OFPT representation. -/
def triOfptIdx : Fin 6 → Fin 6 → Fin 10 :=
  ![ ![0, 1, 2, 3, 4, 8], ![0, 1, 2, 3, 4, 9], ![0, 1, 2, 3, 5, 9],
     ![0, 1, 2, 3, 5, 7], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 6, 8] ]

theorem triOfptIdx_def : triOfptIdx =
    ![ ![0, 1, 2, 3, 4, 8], ![0, 1, 2, 3, 4, 9], ![0, 1, 2, 3, 5, 9],
       ![0, 1, 2, 3, 5, 7], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 6, 8] ] := by
  unfold triOfptIdx; rfl

/-- The `6` compatible outer subgraph pairs in `eq:1L3sGcOFPT`. -/
def triOfptPairs : Fin 6 → Fin 2 → Fin 10 :=
  ![ ![4, 8], ![4, 9], ![5, 9], ![5, 7], ![6, 7], ![6, 8] ]

theorem triOfptPairs_def : triOfptPairs =
    ![ ![4, 8], ![4, 9], ![5, 9], ![5, 7], ![6, 7], ![6, 8] ] := by
  unfold triOfptPairs; rfl

private def triOfptVerts : Fin 6 → Fin 4 → Fin 9 :=
  ![ ![0, 5, 6, 8], ![0, 5, 7, 8], ![1, 4, 7, 8],
     ![1, 3, 4, 7], ![2, 3, 4, 6], ![2, 3, 5, 6] ]

private def triOfptDualV : Fin 6 → Fin 4 → Fin 6 → ℤ :=
  ![ ![ ![2,2,2,0,0,0], ![-1,1,-1,0,2,0], ![1,-1,1,0,2,0], ![2,-2,-2,0,0,0] ],
     ![ ![2,2,2,0,0,0], ![-2,2,-2,0,0,0], ![-1,1,1,0,0,2], ![1,-1,-1,0,0,2] ],
     ![ ![2,2,2,0,0,0], ![-2,2,-2,0,0,0], ![-1,-1,1,0,0,2], ![1,1,-1,0,0,2] ],
     ![ ![2,2,2,0,0,0], ![1,-1,1,2,0,0], ![-1,1,-1,2,0,0], ![-2,-2,2,0,0,0] ],
     ![ ![2,2,2,0,0,0], ![1,-1,-1,2,0,0], ![-1,1,1,2,0,0], ![-2,-2,2,0,0,0] ],
     ![ ![2,2,2,0,0,0], ![2,-2,-2,0,0,0], ![1,1,-1,0,2,0], ![-1,-1,1,0,2,0] ] ]

private def triOfptD : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  ![ ![ ![1, 1, 0, -1, 0, 0], ![1, 0, -1, 0, 0, 1], ![0, 1, -1, 0, 1, 0],
        ![0, -1, 1, 0, 1, 0], ![0, -1, 1, 1, 0, -1], ![-1, 1, 0, 0, -1, 1] ],
     ![ ![1, 1, 0, -1, 0, 0], ![1, 0, -1, 0, 0, 1], ![0, 1, -1, 0, 1, 0],
        ![-1, 0, 1, 0, 0, 1], ![-1, 0, 1, 1, -1, 0], ![1, -1, 0, 0, 1, -1] ],
     ![ ![0, 1, 1, 0, -1, 0], ![1, 0, -1, 0, 0, 1], ![-1, 1, 0, 1, 0, 0],
        ![-1, 0, 1, 0, 0, 1], ![1, 0, -1, -1, 1, 0], ![0, -1, 1, 1, 0, -1] ],
     ![ ![0, 1, 1, 0, -1, 0], ![1, -1, 0, 1, 0, 0], ![-1, 1, 0, 1, 0, 0],
        ![-1, 0, 1, 0, 0, 1], ![1, -1, 0, 0, 1, -1], ![0, 1, -1, -1, 0, 1] ],
     ![ ![1, 0, 1, 0, 0, -1], ![1, -1, 0, 1, 0, 0], ![-1, 1, 0, 1, 0, 0],
        ![0, -1, 1, 0, 1, 0], ![-1, 1, 0, 0, -1, 1], ![1, 0, -1, -1, 1, 0] ],
     ![ ![1, 0, 1, 0, 0, -1], ![1, -1, 0, 1, 0, 0], ![0, 1, -1, 0, 1, 0],
        ![0, -1, 1, 0, 1, 0], ![0, 1, -1, -1, 0, 1], ![-1, 0, 1, 1, -1, 0] ] ]

private def triOfptL : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,0,0,0,0,0] ![1,1,0,0,0,0] ![0,-1,1,0,0,0] ![0,0,-1,1,0,0]
  ![f ![1,0,0,1,1,0] ![0,-1,0,1,1,1], f ![1,0,0,1,1,0] ![1,1,-1,1,0,1],
    f ![1,0,0,0,1,0] ![1,1,-1,1,0,1], f ![1,0,0,0,1,0] ![1,0,1,-1,1,1],
    f ![1,0,1,-1,1,0] ![1,0,0,0,0,1], f ![0,-1,0,1,1,0] ![1,0,0,0,0,1]]

private def triOfptU : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,1,1,0,0,0] ![0,-1,-1,1,0,1] ![0,0,-1,2,1,1] ![0,0,0,2,2,2]
  ![f ![0,0,0,0,-2,-2] ![0,0,0,0,0,2], f ![0,0,0,0,-2,-2] ![0,0,0,0,0,-2],
    f ![0,0,0,0,2,0] ![0,0,0,0,0,-2], f ![0,0,0,0,2,0] ![0,0,0,0,0,2],
    f ![0,0,0,0,2,2] ![0,0,0,0,0,2], f ![0,0,0,0,-2,0] ![0,0,0,0,0,2]]

private def triOfptPerm : Fin 6 → Equiv.Perm (Fin 6) | 4 | 5 => Equiv.swap 4 5 | _ => 1

private theorem triOfpt_det (j : Fin 6) :
    |Matrix.det (Matrix.of fun k : Fin 3 ⊕ Fin 3 ↦
      facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k))))| = 8 :=
  triDet_eq_eight_fast (triOfptIdx j) _ (fun _ ↦ rfl) (triOfptL j) (triOfptU j) (triOfptPerm j)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private theorem triOfpt_finrank (j : Fin 6) :
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph (fun i ↦ triSubgraph (triOfptPairs j i)))) = 4 :=
  triInterFace_finrank_eq_fast (triOfptPairs j) (triOfptVerts j) (triOfptDualV j)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private def triOrtho2 (x y : Fin 10) (m : Fin 9) : Bool :=
  (dot6 (triFacetInt x) (triVertexInt m) == 0) &&
  (dot6 (triFacetInt y) (triVertexInt m) == 0)

private theorem triOfpt_classify :
    ∀ a b : Fin 10, 4 ≤ a → 4 ≤ b → a < b →
      ((a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 5 ∧ b = 9) ∨
       (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 8)) ∨
      ((List.finRange 9).filter (triOrtho2 a b)).length ≤ 3 := by
  decide

/-- **Classification of `eq:1L3sGcOFPT` (`CP_CR.tex:3443-3454`)**: among pairs `{triSubgraph a,
triSubgraph b}` from `{triGa, triGb, triGc, triG12, triG23, triG31}` (`4 ≤ a < b ≤ 9`), the
intersection cuts out a genuine codimension-2 face of `cosmologicalPolytope triangleGraph`
(`finrank = 4`) if and only if `{a, b}` is one of the six compatible pairs `{4,8}`, `{4,9}`,
`{5,9}`, `{5,7}`, `{6,7}`, `{6,8}`. -/
theorem triangle_ofpt_compatible_pairs_iff (a b : Fin 10)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hab : a < b) :
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph ![triSubgraph a, triSubgraph b])) =
        Fintype.card (Fin 3) + Fintype.card (Fin 3) - 2 ↔
      (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 5 ∧ b = 9) ∨
      (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 8) := by
  have hrow {x y : Fin 10} (j : Fin 6) (hx : triOfptPairs j 0 = x) (hy : triOfptPairs j 1 = y) :
      Module.finrank ℝ (Submodule.span ℝ
        (interFaceVertices triangleGraph ![triSubgraph x, triSubgraph y])) = 4 := by
    rw [show ![triSubgraph x, triSubgraph y] = fun i ↦ triSubgraph (triOfptPairs j i) from
      funext fun i ↦ by fin_cases i <;> simp [hx, hy]]
    exact triOfpt_finrank j
  rw [Fintype.card_fin]
  rcases triOfpt_classify a b ha hb hab with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hbad
  · exact iff_of_true (hrow 0 rfl rfl) (by decide)
  · exact iff_of_true (hrow 1 rfl rfl) (by decide)
  · exact iff_of_true (hrow 2 rfl rfl) (by decide)
  · exact iff_of_true (hrow 3 rfl rfl) (by decide)
  · exact iff_of_true (hrow 4 rfl rfl) (by decide)
  · exact iff_of_true (hrow 5 rfl rfl) (by decide)
  · have hle := (triInterFace_finrank_le_list ![triSubgraph a, triSubgraph b] ![a, b]
        (fun i ↦ by fin_cases i <;> rfl) ((List.finRange 9).filter (triOrtho2 a b))
      fun m hm ↦ by
        simp only [List.mem_filter, List.mem_finRange, true_and, triOrtho2, Bool.and_eq_true,
          beq_iff_eq]
        exact ⟨hm 0, hm 1⟩).trans hbad
    refine iff_of_false (by omega) ?_
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact absurd hbad (by decide)

/-- Every compatible pair in `eq:1L3sGcOFPT` defines a codimension-2 face (`finrank = 4`) of
`triangleGraph` and forms a non-degenerate `6 × 6` simplex (`|det| = 8`) with
`{triangleGraph, triG1, triG2, triG3}`. -/
theorem triangle_ofpt_compatible_faces (j : Fin 6) :
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph (fun i ↦ triSubgraph (triOfptPairs j i)))) = 4 ∧
    |Matrix.det (Matrix.of fun k : Fin 3 ⊕ Fin 3 ↦
      facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k))))| = 8 :=
  ⟨triOfpt_finrank j, triOfpt_det j⟩

private theorem triOfpt_dual : ∀ j i k : Fin 6,
    (∑ m : Fin 6, triOfptD j i m * triFacetInt (triOfptIdx j k) m) = if i = k then 2 else 0 := by
  simp_rw [sum_fin6_mul_eq_dot6]; decide
private theorem triOfpt_rep : ∀ j m n : Fin 6,
    (∑ i : Fin 6, triOfptD j i n * triFacetInt (triOfptIdx j i) m) = if n = m then 2 else 0 := by
  simp_rw [Fin.sum_univ_six]; decide

private theorem sum_div_two_mul_comm {n : ℕ} (a : Fin n → Fin n → ℤ)
    (b : Fin n → ℝ) (c : Fin n → ℤ) :
    (∑ i : Fin n, ((∑ k : Fin n, (a i k : ℝ) * b k) / 2) * (c i : ℝ)) =
      (∑ k : Fin n, ((∑ i : Fin n, a i k * c i : ℤ) : ℝ) * b k) / 2 := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact congrArg (· / 2) <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def triDotInt (c : Fin 6 → ℤ) : (Fin 3 ⊕ Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun W := ∑ m : Fin 6, (c m : ℝ) * W (triCoordEquiv.symm m)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

private theorem triDotInt_apply (c : Fin 6 → ℤ) (W : Fin 3 ⊕ Fin 3 → ℝ) :
    triDotInt c W = ∑ m : Fin 6, (c m : ℝ) * W (triCoordEquiv.symm m) := rfl

private def triHyper : Fin 12 → Fin 6 → ℤ :=
  ![ ![1, 1, 0, -1, 0, 0], ![1, -1, 0, 1, 0, 0], ![-1, 1, 0, 1, 0, 0],
     ![0, 1, 1, 0, -1, 0], ![0, 1, -1, 0, 1, 0], ![0, -1, 1, 0, 1, 0],
     ![1, 0, 1, 0, 0, -1], ![1, 0, -1, 0, 0, 1], ![-1, 0, 1, 0, 0, 1],
     ![0, -1, 1, 1, 0, -1], ![-1, 1, 0, 0, -1, 1], ![-1, 0, 1, 1, -1, 0] ]

private theorem triOfpt_dot_basis (j i : Fin 6) (W c : Fin 3 ⊕ Fin 3 → ℝ)
    (hW : W = ∑ k, c k • facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k)))) :
    triDotInt (triOfptD j i) W = 2 * c (triCoordEquiv.symm i) := by
  have hdot (k : Fin 3 ⊕ Fin 3) : triDotInt (triOfptD j i)
      (facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k)))) =
      if i = triCoordEquiv k then 2 else 0 := by
    rw [triDotInt_apply]; simp_rw [← triSubgraph_facetVec]
    exact_mod_cast triOfpt_dual j i (triCoordEquiv k)
  rw [hW, map_sum]; simp_rw [map_smul, smul_eq_mul, hdot]
  rw [Finset.sum_eq_single (triCoordEquiv.symm i) (fun k _ hk ↦ by
      simp [show i ≠ triCoordEquiv k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [mul_comm]

private theorem triOfpt_cones_disjoint :
    (Set.univ : Set (Fin 6)).Pairwise (AEDisjoint volume on fun j ↦
      simplicialCone fun k ↦
        facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k)))) := by
  intro j _ k _ hjk; refine (Set.disjoint_left.2 fun W hj hk ↦ ?_).aedisjoint
  rcases mem_simplicialCone_iff.1 hj with ⟨c₁, hc₁, hW₁⟩
  rcases mem_simplicialCone_iff.1 hk with ⟨c₂, hc₂, hW₂⟩
  have hj4 := triOfpt_dot_basis j 4 W c₁ hW₁ ▸ mul_pos two_pos (hc₁ _)
  have hj5 := triOfpt_dot_basis j 5 W c₁ hW₁ ▸ mul_pos two_pos (hc₁ _)
  have hk4 := triOfpt_dot_basis k 4 W c₂ hW₂ ▸ mul_pos two_pos (hc₂ _)
  have hk5 := triOfpt_dot_basis k 5 W c₂ hW₂ ▸ mul_pos two_pos (hc₂ _)
  simp only [triDotInt_apply, Fin.sum_univ_six, triCoordEquiv, Equiv.coe_fn_symm_mk]
    at hj4 hj5 hk4 hk5
  fin_cases j <;> fin_cases k <;> dsimp only [triOfptD, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hj4 hj5 hk4 hk5 <;> norm_num at hj4 hj5 hk4 hk5 <;>
    first | exact absurd rfl hjk | linarith

private theorem triOfpt_cones_cover :
    volume (dualCone triangleGraph \ ⋃ j : Fin 6,
      simplicialCone fun k ↦
        facetVec triangleGraph (triSubgraph (triOfptIdx j (triCoordEquiv k)))) = 0 := by
  have hker_null : volume (⋃ r : Fin 12,
      (LinearMap.ker (triDotInt (triHyper r)) : Set (Fin 3 ⊕ Fin 3 → ℝ))) = 0 :=
    measure_iUnion_null fun r ↦ Measure.addHaar_submodule _ _ fun htop ↦ by
      have hne0 : (0 : ℤ) < ∑ m : Fin 6, triHyper r m ^ 2 := by fin_cases r <;> decide
      have h0 := LinearMap.mem_ker.1 (htop.symm ▸ Submodule.mem_top :
        (fun idx ↦ (triHyper r (triCoordEquiv idx) : ℝ)) ∈
          LinearMap.ker (triDotInt (triHyper r)))
      rw [triDotInt_apply] at h0
      simp_rw [Equiv.apply_symm_apply, ← sq, ← Int.cast_pow, ← Int.cast_sum] at h0
      exact (Int.cast_pos (R := ℝ).2 hne0).ne' h0
  refine measure_mono_null (fun W ⟨hW, hnot⟩ ↦ ?_) hker_null
  by_contra hnk; simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, not_exists] at hnk
  have ⟨_, hl⟩ := (mem_dualCone_iff triangleGraph triangleGraph_noIso W).1 hW
  have h01 := hl 0 0 1 (triangleGraph_isLink 0); have h12 := hl 1 1 2 (triangleGraph_isLink 1)
  have h20 := hl 2 2 0 (triangleGraph_isLink 2)
  have ha0 := abs_le.1 h01.1; have ha1 := abs_le.1 h12.1; have ha2 := abs_le.1 h20.1
  have b (r : Fin 9) : 0 < triDotInt (triHyper (Fin.castAdd 3 r)) W := by
    refine lt_of_le_of_ne ?_ (Ne.symm (hnk (Fin.castAdd 3 r)))
    rw [triDotInt_apply, Fin.sum_univ_six]
    fin_cases r <;> dsimp [triCoordEquiv, Fin.castAdd, triHyper] <;> norm_num <;>
      linarith [h01.2, h12.2, h20.2, ha0.1, ha0.2, ha1.1, ha1.2, ha2.1, ha2.2]
  have p {j i : Fin 6} {r : Fin 12} (hr : 0 < triDotInt (triHyper r) W)
      (h : ∀ m, triOfptD j i m = triHyper r m) : 0 < triDotInt (triOfptD j i) W :=
    (funext h : triOfptD j i = triHyper r) ▸ hr
  have n {j i : Fin 6} {r : Fin 12} (hr : triDotInt (triHyper r) W < 0)
      (h : ∀ m, triOfptD j i m = -triHyper r m) : 0 < triDotInt (triOfptD j i) W := by
    have : triDotInt (triOfptD j i) W = -triDotInt (triHyper r) W := by
      simp only [triDotInt_apply, h, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    linarith
  have h6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
      (h5 : P 5) : ∀ i, P i | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5
  have hcone : ∃ j : Fin 6, ∀ i : Fin 6, 0 < triDotInt (triOfptD j i) W := by
    rcases lt_or_gt_of_ne (hnk 9) with hAB | hAB <;>
      rcases lt_or_gt_of_ne (hnk 10) with hCA | hCA <;>
      rcases lt_or_gt_of_ne (hnk 11) with hCB | hCB <;> first
      | exact ⟨3, h6 (b 3) (b 1) (b 2) (b 8) (n hCA (by decide)) (n hAB (by decide))⟩
      | exact ⟨4, h6 (b 6) (b 1) (b 2) (b 5) (p hCA (by decide)) (n hCB (by decide))⟩
      | exact ⟨5, h6 (b 6) (b 1) (b 4) (b 5) (n hAB (by decide)) (p hCB (by decide))⟩
      | exact ⟨2, h6 (b 3) (b 7) (b 2) (b 8) (n hCB (by decide)) (p hAB (by decide))⟩
      | exact ⟨1, h6 (b 0) (b 7) (b 4) (b 8) (p hCB (by decide)) (n hCA (by decide))⟩
      | exact ⟨0, h6 (b 0) (b 7) (b 4) (b 5) (p hAB (by decide)) (p hCA (by decide))⟩
  obtain ⟨j, hj⟩ := hcone
  refine hnot (Set.mem_iUnion.2 ⟨j, mem_simplicialCone_iff.2
    ⟨fun k ↦ triDotInt (triOfptD j (triCoordEquiv k)) W / 2, fun k ↦ half_pos (hj _), ?_⟩⟩)
  ext idx; rw [Finset.sum_apply, ← triCoordEquiv.symm.sum_comp]
  simp only [Pi.smul_apply, smul_eq_mul, triDotInt_apply, Equiv.apply_symm_apply,
    ← triSubgraph_facetVec]
  rw [sum_div_two_mul_comm (triOfptD j) (fun n ↦ W (triCoordEquiv.symm n))
      (fun i ↦ triFacetInt (triOfptIdx j i) (triCoordEquiv idx)),
    Finset.sum_eq_single (triCoordEquiv idx) (fun n _ hn ↦ by
      have h0 := triOfpt_rep j (triCoordEquiv idx) n
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)] at h0; rw [h0, Int.cast_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h2 := triOfpt_rep j (triCoordEquiv idx) (triCoordEquiv idx)
  simp only [↓reduceIte] at h2; rw [h2, Equiv.symm_apply_apply]; norm_num

/-- Exact 6-term OFPT representation (`eq:1L3sOFPTf`) of the canonical function for `triangleGraph`
with `x > 0, y > 0`. -/
theorem canonicalFunction_triangleGraph_ofpt {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction triangleGraph (Sum.elim x y) =
      (subgraphEnergy triangleGraph triangleGraph (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹)) := by
  let B : Fin 6 → (Fin 3 ⊕ Fin 3) → Graph (Fin 3) (Fin 3) :=
    fun j k ↦ triSubgraph (triOfptIdx j (triCoordEquiv k))
  rw [canonicalFunction_eq_sum_simplicialCones B (Sum.elim x y) (fun j k ↦ triSubgraph_le _)
    (fun j ↦ abs_pos.1 (by rw [triOfpt_det j]; norm_num))
    (fun j k ↦ subgraphEnergy_triSubgraph_pos hx hy _) triOfpt_cones_disjoint triOfpt_cones_cover,
    Fintype.card_fin]
  have hterm (j : Fin 6) :
      |Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (B j k))| /
        ∏ k : Fin 3 ⊕ Fin 3, subgraphEnergy triangleGraph (B j k) (Sum.elim x y) =
      8 * (∏ m : Fin 6,
        subgraphEnergy triangleGraph (triSubgraph (triOfptIdx j m)) (Sum.elim x y))⁻¹ := by
    rw [triOfpt_det j, div_eq_mul_inv, ← triCoordEquiv.symm.prod_comp]; congr 1
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, show ((2 : ℝ) ^ 3)⁻¹ * 8 = 1 by norm_num, one_mul]
  simp only [Fin.sum_univ_six, Fin.prod_univ_six, triOfptIdx_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, triSubgraph_zero, triSubgraph_one, triSubgraph_two,
    triSubgraph_three, triSubgraph_four, triSubgraph_five, triSubgraph_six, triSubgraph_seven,
    triSubgraph_eight, triSubgraph_nine, triG1_def, triG2_def, triG3_def, triGa_def, triGb_def,
    triGc_def, triG12_def, triG23_def, triG31_def]
  ring

/-- Exact 6-term OFPT representation (`eq:1L3sOFPTf`) of `wavefunctionIntegrand triangleGraph x y`
for `x > 0, y > 0`. -/
theorem wavefunctionIntegrand_triangleGraph_ofpt {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand triangleGraph x y =
      (subgraphEnergy triangleGraph triangleGraph (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹)) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction triangleGraph_edgeSet triangleGraph_noIso hx hy,
    canonicalFunction_triangleGraph_ofpt hx hy]

end OFPTRepresentation

section RepairedRaAndCyclicRepresentations

private theorem tri_energy_pairs (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) =
        x 0 + x 1 + y 1 + y 2 ∧
      subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) =
        x 1 + x 2 + y 2 + y 0 ∧
      subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) =
        x 2 + x 0 + y 0 + y 1 :=
  ⟨subgraphEnergy_triangle_pair 0 x y, subgraphEnergy_triangle_pair 1 x y, by
    simpa [Set.pair_comm] using subgraphEnergy_triangle_pair 2 x y⟩

/-- The `10` valid codimension-3 boundary triples anchored at `{triGa, triG12, triG3}`
(`eq:1L3sGcRa` plus `{triG1, triG2, triG23}` and `{triG1, triG2, triG31}`). -/
def triRaTriples : Fin 10 → Fin 3 → Fin 10 :=
  ![ ![0, 5, 9], ![0, 5, 2], ![0, 6, 8], ![0, 6, 1], ![0, 8, 2],
     ![0, 9, 1], ![5, 9, 2], ![6, 8, 1], ![1, 2, 8], ![1, 2, 9] ]

theorem triRaTriples_def : triRaTriples =
    ![ ![0, 5, 9], ![0, 5, 2], ![0, 6, 8], ![0, 6, 1], ![0, 8, 2],
       ![0, 9, 1], ![5, 9, 2], ![6, 8, 1], ![1, 2, 8], ![1, 2, 9] ] := by
  unfold triRaTriples; rfl

private def triRaVerts : Fin 10 → Fin 3 → Fin 9 :=
  ![ ![4, 7, 8], ![3, 7, 8], ![3, 5, 6], ![4, 5, 6], ![3, 6, 8],
     ![4, 5, 7], ![1, 7, 8], ![2, 5, 6], ![0, 2, 6], ![0, 1, 7] ]

private def triRaDualV : Fin 10 → Fin 3 → Fin 6 → ℤ :=
  ![ ![ ![0,2,0,0,0,0], ![-1,-1,0,0,0,1], ![1,1,0,0,0,1] ],
     ![ ![0,-2,0,0,0,0], ![-1,-1,0,0,0,1], ![1,1,0,0,0,1] ],
     ![ ![2,0,0,0,0,0], ![1,1,0,0,1,0], ![-1,-1,0,0,1,0] ],
     ![ ![-2,0,0,0,0,0], ![1,1,0,0,1,0], ![-1,-1,0,0,1,0] ],
     ![ ![0,0,0,1,0,0], ![0,-1,0,-1,0,0], ![1,0,0,-1,0,0] ],
     ![ ![0,0,0,1,0,0], ![0,1,0,-1,0,0], ![-1,0,0,-1,0,0] ],
     ![ ![0,2,0,0,0,0], ![-1,0,0,0,0,1], ![1,0,0,0,0,1] ],
     ![ ![2,0,0,0,0,0], ![0,1,0,0,1,0], ![0,-1,0,0,1,0] ],
     ![ ![0,0,0,-1,0,0], ![1,0,0,1,0,0], ![0,-1,0,-1,0,0] ],
     ![ ![0,0,0,-1,0,0], ![0,1,0,1,0,0], ![-1,0,0,-1,0,0] ] ]

private def triRaL : Fin 10 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,0,0,0,0,0]
  ![f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,0,0,1,0,1],
    f ![0,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,0,0,1,0,1],
    f ![0,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,0,0,1,1,1],
    f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,0,0,1,1,1],
    f ![0,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![0,1,1,-1,-1,1],
    f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,1,1,-1,0,1],
    f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![0,-1,0,0,1,0] ![1,0,0,1,0,1],
    f ![0,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![1,0,0,1,1,0] ![1,-1,0,0,0,1],
    f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![0,-1,1,-1,1,0] ![0,-1,0,0,0,1],
    f ![1,1,0,0,0,0] ![1,0,1,0,0,0] ![0,0,-1,1,0,0] ![0,-1,1,-1,1,0] ![1,1,-1,1,0,1]]

private def triRaU : Fin 10 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,1,1,2,0,0]
  ![f ![0,-1,0,-1,1,0] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,-2],
    f ![0,1,0,1,1,0] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,-2],
    f ![0,1,1,1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,2],
    f ![0,-1,-1,-1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,2],
    f ![0,1,1,1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,-2],
    f ![0,-1,0,-1,1,0] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,2],
    f ![0,-1,0,-1,1,0] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,2,0] ![0,0,0,0,0,-2],
    f ![0,1,1,1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,-2,0] ![0,0,0,0,0,2],
    f ![0,-1,-1,-1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,2,2] ![0,0,0,0,0,2],
    f ![0,-1,-1,-1,0,1] ![0,0,-1,-2,1,1] ![0,0,0,-2,2,2] ![0,0,0,0,2,2] ![0,0,0,0,0,-2]]

private def triRaPerm (j : Fin 10) : Equiv.Perm (Fin 6) :=
  match j with
  | 0 | 1 | 2 | 3 => permOf ![0, 5, 1, 2, 3, 4] ![0, 2, 3, 4, 5, 1] (by decide)
  | 4 | 5 | 7 => permOf ![0, 4, 1, 2, 3, 5] ![0, 2, 3, 4, 1, 5] (by decide)
  | 6 => permOf ![0, 4, 1, 2, 5, 3] ![0, 2, 3, 5, 1, 4] (by decide)
  | 8 | 9 => permOf ![0, 3, 1, 2, 4, 5] ![0, 2, 3, 1, 4, 5] (by decide)

/-- Every one of the `10` valid triples for `{triGa, triG12, triG3}` (`8` from `eq:1L3sGcRa` plus
the `2` missing triples `{triG1, triG2, triG23}` and `{triG1, triG2, triG31}`) cuts out a genuine
codimension-3 face (`finrank = 3`) of `cosmologicalPolytope triangleGraph` and has nonvanishing
`6 × 6` simplex determinant `|det| = 8`. -/
theorem triangle_ra_valid_faces (j : Fin 10) :
    let rows : Fin 6 → Fin 10 :=
      ![4, 7, 3, triRaTriples j 0, triRaTriples j 1, triRaTriples j 2]
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph (fun i ↦ triSubgraph (triRaTriples j i)))) = 3 ∧
    |Matrix.det (Matrix.of fun k : Fin 3 ⊕ Fin 3 ↦
      facetVec triangleGraph (triSubgraph (rows (triCoordEquiv k))))| = 8 := by
  intro rows
  refine ⟨triInterFace_finrank_eq_fast (triRaTriples j) (triRaVerts j) (triRaDualV j)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide),
    triDet_eq_eight_fast rows _ (fun _ ↦ rfl) (triRaL j) (triRaU j) (triRaPerm j)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide)⟩

private theorem isComplementaryMarking_tri_of_table (ks : Fin 3 → Fin 10)
    (hk : ∀ i, triSubgraph (ks i) ≤ triangleGraph ∧ (triSubgraph (ks i)).Connected)
    (mark : Fin 9 → Fin 3)
    (htab : ∀ m : Fin 9, ∀ i : Fin 3,
      decide (dot6 (triFacetInt (ks i)) (triVertexInt m) ≠ 0) = decide (i = mark m)) :
    IsComplementaryMarking triangleGraph (fun i ↦ triSubgraph (ks i)) := by
  classical
  rw [isComplementaryMarking_def]
  refine ⟨hk, fun z hz ↦ ?_⟩
  rw [polytopeVertices_triangleGraph_eq_range] at hz
  rcases hz with ⟨m, rfl⟩
  have he (i : Fin 3) : IsMarked triangleGraph (triSubgraph (ks i)) (triVertex m) ↔
      i = mark m := by
    have hnonneg := subgraphEnergy_nonneg_of_mem_polytopeVertices (triSubgraph_le (ks i))
      (z := triVertex m) (polytopeVertices_triangleGraph_eq_range.symm ▸ ⟨m, rfl⟩)
    have hne : IsMarked triangleGraph (triSubgraph (ks i)) (triVertex m) ↔
        subgraphEnergy triangleGraph (triSubgraph (ks i)) (triVertex m) ≠ 0 :=
      ⟨fun h ↦ (isMarked_iff.1 h).ne', fun h ↦ isMarked_iff.2 (hnonneg.lt_of_ne' h)⟩
    rw [hne, subgraphEnergy_def, ← triCoordEquiv.symm.sum_comp]
    simp only [← triSubgraph_facetVec, triVertex_apply, Equiv.apply_symm_apply]
    have hd : (dot6 (triFacetInt (ks i)) (triVertexInt m) ≠ 0) ↔ i = mark m := by
      simpa only [decide_eq_decide] using htab m i
    rw [← sum_fin6_mul_eq_dot6] at hd
    exact_mod_cast hd
  exact ⟨mark m, (he (mark m)).2 rfl, fun i hi ↦ (he i).1 hi⟩

/-- Complementary marking for the second cyclic anchor `{triGb, triG23, triG1}` (`fig:Zeros`, row
4). -/
theorem isComplementaryMarking_triangle_coEdge_pair_site_b :
    IsComplementaryMarking triangleGraph ![triGb, triG23, triG1] := by
  convert isComplementaryMarking_tri_of_table ![5, 8, 1]
    (fun i ↦ ⟨triSubgraph_le _, triSubgraph_connected _⟩) ![0, 1, 0, 2, 1, 0, 0, 1, 2]
    (by decide) using 1
  funext i; fin_cases i <;> simp

/-- Complementary marking for the third cyclic anchor `{triGc, triG31, triG2}` (`fig:Zeros`, row
3). -/
theorem isComplementaryMarking_triangle_coEdge_pair_site_c :
    IsComplementaryMarking triangleGraph ![triGc, triG31, triG2] := by
  convert isComplementaryMarking_tri_of_table ![6, 9, 2]
    (fun i ↦ ⟨triSubgraph_le _, triSubgraph_connected _⟩) ![0, 0, 1, 1, 2, 2, 1, 0, 0]
    (by decide) using 1
  funext i; fin_cases i <;> simp

/-- Cyclic 10-term repaired `eq:1l3sRaF` expression (`CP_CR.tex:3633-3659`) anchored at
`{triSubgraph (k + 4), triSubgraph (k + 7), triSubgraph (k + 1 + 2)}`, i.e.
`{triGa, triG12, triG3}` (`k = 0`), `{triGb, triG23, triG1}` (`k = 1`), and
`{triGc, triG31, triG2}` (`k = 2`). -/
noncomputable def triangleWfRa (k : Fin 3) (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  let gSite (i : Fin 3) := singleSiteSubgraphs triangleGraph i
  let gCo (i : Fin 3) := coEdgeSubgraphs triangleGraph i
  let gPair : Fin 3 → Graph (Fin 3) (Fin 3) :=
    ![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2}, triangleGraph.induce {2, 0}]
  (q (gCo k) * q (gPair k) * q (gSite (k + 2)))⁻¹ *
    ((q triangleGraph)⁻¹ * ((q (gCo (k + 1)))⁻¹ *
        ((q (gPair (k + 2)))⁻¹ + (q (gSite (k + 1)))⁻¹) +
      (q (gCo (k + 2)))⁻¹ *
        ((q (gPair (k + 1)))⁻¹ + (q (gSite k))⁻¹) +
      (q (gPair (k + 1)) * q (gSite (k + 1)))⁻¹ +
      (q (gPair (k + 2)) * q (gSite k))⁻¹) +
     (q (gCo (k + 1)) * q (gPair (k + 2)) * q (gSite (k + 1)))⁻¹ +
     (q (gCo (k + 2)) * q (gPair (k + 1)) * q (gSite k))⁻¹ +
     (q (gSite k) * q (gSite (k + 1)) * q (gPair (k + 1)))⁻¹ +
     (q (gSite k) * q (gSite (k + 1)) * q (gPair (k + 2)))⁻¹)

theorem triangleWfRa_def (k : Fin 3) (x y : Fin 3 → ℝ) :
    triangleWfRa k x y =
      (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph k) (Sum.elim x y) *
        subgraphEnergy triangleGraph
          (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
            triangleGraph.induce {2, 0}] k) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 2))
          (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph triangleGraph (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph (k + 1))
              (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph
                (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
                  triangleGraph.induce {2, 0}] (k + 2)) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 1))
                (Sum.elim x y))⁻¹) +
           (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph (k + 2))
              (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph
                (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
                  triangleGraph.induce {2, 0}] (k + 1)) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph k)
                (Sum.elim x y))⁻¹) +
           (subgraphEnergy triangleGraph
              (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
                triangleGraph.induce {2, 0}] (k + 1)) (Sum.elim x y) *
            subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 1))
              (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph
              (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
                triangleGraph.induce {2, 0}] (k + 2)) (Sum.elim x y) *
            subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph k)
              (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph (k + 1)) (Sum.elim x y) *
          subgraphEnergy triangleGraph
            (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
              triangleGraph.induce {2, 0}] (k + 2)) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 1))
            (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph (k + 2)) (Sum.elim x y) *
          subgraphEnergy triangleGraph
            (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
              triangleGraph.induce {2, 0}] (k + 1)) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph k) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph k) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 1)) (Sum.elim x y) *
          subgraphEnergy triangleGraph
            (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
              triangleGraph.induce {2, 0}] (k + 1)) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph k) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph (k + 1)) (Sum.elim x y) *
          subgraphEnergy triangleGraph
            (![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2},
              triangleGraph.induce {2, 0}] (k + 2)) (Sum.elim x y))⁻¹) := by
  unfold triangleWfRa; rfl

private theorem tri_ra_half (G s₀ s₁ a₀ p₀ a p : ℝ)
    (hG : G ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (ha : a ≠ 0) (hp : p ≠ 0)
    (h₁ : p₀ + p = a + s₀) (h₂ : a₀ + p₀ = G + s₀ + s₁) :
    (p₀ / p + a₀ / a + a₀ * p₀ / (a * p)) / (G * s₀ * s₁) =
      (G * a * p)⁻¹ + (G * a * s₁)⁻¹ + (a * p * s₁)⁻¹ + (G * p * s₀)⁻¹ + (s₀ * s₁ * p)⁻¹ := by
  have ha₀ : a₀ = G + s₀ + s₁ - p₀ := by linarith
  have ha' : a = p₀ + p - s₀ := by linarith
  rw [ha₀]; field_simp; rw [ha']; ring

private theorem tri_ra_alg {G s₀ s₁ s₂ a₀ a₁ a₂ p₀ p₁ p₂ : ℝ}
    (hG : G ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hR₀ : a₀ + p₀ = G + s₀ + s₁) (hR₁ : p₀ + p₂ = a₁ + s₀) (hR₂ : p₀ + p₁ = a₂ + s₁) :
    (G * s₀ * s₁ * s₂)⁻¹ * (a₀⁻¹ * (p₁⁻¹ + p₂⁻¹) + a₁⁻¹ * (p₂⁻¹ + p₀⁻¹) +
        a₂⁻¹ * (p₀⁻¹ + p₁⁻¹)) =
      (a₀ * p₀ * s₂)⁻¹ *
        (G⁻¹ * (a₁⁻¹ * (p₂⁻¹ + s₁⁻¹) + a₂⁻¹ * (p₁⁻¹ + s₀⁻¹) + (p₁ * s₁)⁻¹ + (p₂ * s₀)⁻¹) +
         (a₁ * p₂ * s₁)⁻¹ + (a₂ * p₁ * s₀)⁻¹ + (s₀ * s₁ * p₁)⁻¹ + (s₀ * s₁ * p₂)⁻¹) := by
  have hA := tri_ra_half G s₀ s₁ a₀ p₀ a₁ p₂ hG hs₀ hs₁ ha₁ hp₂ hR₁ hR₀
  have hB := tri_ra_half G s₁ s₀ a₀ p₀ a₂ p₁ hG hs₁ hs₀ ha₂ hp₁ hR₂ (by linarith)
  rw [show G * s₁ * s₀ = G * s₀ * s₁ from by ring] at hB
  have hsum := congrArg ((a₀ * p₀ * s₂)⁻¹ * ·) (congrArg₂ (· + ·) hA hB)
  have hL : (G * s₀ * s₁ * s₂)⁻¹ * (a₀⁻¹ * (p₁⁻¹ + p₂⁻¹) + a₁⁻¹ * (p₂⁻¹ + p₀⁻¹) +
      a₂⁻¹ * (p₀⁻¹ + p₁⁻¹)) =
      (a₀ * p₀ * s₂)⁻¹ * ((p₀ / p₂ + a₀ / a₁ + a₀ * p₀ / (a₁ * p₂)) / (G * s₀ * s₁) +
        (p₀ / p₁ + a₀ / a₂ + a₀ * p₀ / (a₂ * p₁)) / (G * s₀ * s₁)) := by
    field_simp; ring
  have hR : (a₀ * p₀ * s₂)⁻¹ *
      (((G * a₁ * p₂)⁻¹ + (G * a₁ * s₁)⁻¹ + (a₁ * p₂ * s₁)⁻¹ + (G * p₂ * s₀)⁻¹ +
          (s₀ * s₁ * p₂)⁻¹) +
       ((G * a₂ * p₁)⁻¹ + (G * a₂ * s₀)⁻¹ + (a₂ * p₁ * s₀)⁻¹ + (G * p₁ * s₁)⁻¹ +
          (s₁ * s₀ * p₁)⁻¹)) =
      (a₀ * p₀ * s₂)⁻¹ *
        (G⁻¹ * (a₁⁻¹ * (p₂⁻¹ + s₁⁻¹) + a₂⁻¹ * (p₁⁻¹ + s₀⁻¹) + (p₁ * s₁)⁻¹ + (p₂ * s₀)⁻¹) +
         (a₁ * p₂ * s₁)⁻¹ + (a₂ * p₁ * s₀)⁻¹ + (s₀ * s₁ * p₁)⁻¹ + (s₀ * s₁ * p₂)⁻¹) := by
    congr 1; field_simp; ring
  exact hL.trans (hsum.trans hR)

/-- All three cyclic 10-term repaired `eq:1l3sRaF` representations (`CP_CR.tex:3633-3659`)
evaluate identically to `canonicalFunction triangleGraph (Sum.elim x y)` for `x > 0, y > 0`. -/
theorem canonicalFunction_triangleGraph_repaired_ra_cyclic (k : Fin 3) {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction triangleGraph (Sum.elim x y) = triangleWfRa k x y := by
  have hpos (i : Fin 10) : 0 < subgraphEnergy triangleGraph (triSubgraph i) (Sum.elim x y) :=
    subgraphEnergy_triSubgraph_pos hx hy i
  have hG := (hpos 0).ne'
  have hs0 := (hpos 1).ne'; have hs1 := (hpos 2).ne'; have hs2 := (hpos 3).ne'
  have ha0 := (hpos 4).ne'; have ha1 := (hpos 5).ne'; have ha2 := (hpos 6).ne'
  have hp0 := (hpos 7).ne'; have hp1 := (hpos 8).ne'; have hp2 := (hpos 9).ne'
  have ⟨e0, e1, e2⟩ := tri_energy_pairs x y
  have eG := subgraphEnergy_triangle_self x y
  have es0 := subgraphEnergy_triangle_singleSite 0 x y
  have es1 := subgraphEnergy_triangle_singleSite 1 x y
  have es2 := subgraphEnergy_triangle_singleSite 2 x y
  rw [show (0 + 2 : Fin 3) = 2 from rfl] at es0
  rw [show (1 + 2 : Fin 3) = 0 from rfl] at es1
  rw [show (2 + 2 : Fin 3) = 1 from rfl] at es2
  have ea0 := subgraphEnergy_triangle_coEdge 0 x y
  have ea1 := subgraphEnergy_triangle_coEdge 1 x y
  have ea2 := subgraphEnergy_triangle_coEdge 2 x y
  simp only [triSubgraph_zero, triSubgraph_one, triSubgraph_two, triSubgraph_three,
    triSubgraph_four, triSubgraph_five, triSubgraph_six, triSubgraph_seven, triSubgraph_eight,
    triSubgraph_nine, triG1_def, triG2_def, triG3_def, triGa_def, triGb_def, triGc_def,
    triG12_def, triG23_def, triG31_def] at hG hs0 hs1 hs2 ha0 ha1 ha2 hp0 hp1 hp2
  rw [canonicalFunction_triangleGraph_ofpt hx hy, triangleWfRa_def]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 + 2 : Fin 3) = 2 from rfl]
    exact tri_ra_alg hG hs0 hs1 hs2 ha0 ha1 ha2 hp0 hp1 hp2
      (by linarith) (by linarith) (by linarith)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]
    exact (congrArg₂ (· * ·) (congrArg (·⁻¹) (by ring)) (by ring)).trans
      (tri_ra_alg hG hs1 hs2 hs0 ha1 ha2 ha0 hp1 hp2 hp0
        (by linarith) (by linarith) (by linarith))
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
    exact (congrArg₂ (· * ·) (congrArg (·⁻¹) (by ring)) (by ring)).trans
      (tri_ra_alg hG hs2 hs0 hs1 ha2 ha0 ha1 hp2 hp0 hp1
        (by linarith) (by linarith) (by linarith))

/-- Explicit 10-term repaired `eq:1l3sRaF` identity (`CP_CR.tex:3633-3652`) anchored at
`{triGa, triG12, triG3}`. -/
theorem canonicalFunction_triangleGraph_repaired_ra {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction triangleGraph (Sum.elim x y) = triangleWfRa 0 x y :=
  canonicalFunction_triangleGraph_repaired_ra_cyclic 0 hx hy

/-- Explicit wavefunction-integrand identity for all three cyclic repaired `eq:1l3sRaF`
representations (`k = 0, 1, 2`). -/
theorem wavefunctionIntegrand_triangleGraph_repaired_ra_cyclic (k : Fin 3) {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand triangleGraph x y = triangleWfRa k x y := by
  rw [wavefunctionIntegrand_eq_canonicalFunction triangleGraph_edgeSet triangleGraph_noIso hx hy,
    canonicalFunction_triangleGraph_repaired_ra_cyclic k hx hy]

end RepairedRaAndCyclicRepresentations

section RijRepresentation

/-- The `10` codimension-3 boundary triples in `eq:1l3sGcRij` (`CP_CR.tex:3672-3688`). -/
def triRijTriples : Fin 10 → Fin 3 → Fin 10 :=
  ![ ![0, 4, 1], ![0, 4, 2], ![0, 5, 2], ![0, 5, 3], ![0, 6, 3],
     ![0, 6, 1], ![4, 1, 2], ![5, 2, 3], ![6, 3, 1], ![1, 2, 3] ]

theorem triRijTriples_def : triRijTriples =
    ![ ![0, 4, 1], ![0, 4, 2], ![0, 5, 2], ![0, 5, 3], ![0, 6, 3],
       ![0, 6, 1], ![4, 1, 2], ![5, 2, 3], ![6, 3, 1], ![1, 2, 3] ] := by
  unfold triRijTriples; rfl

private def triRijVerts : Fin 10 → Fin 3 → Fin 9 :=
  ![ ![5, 6, 7], ![6, 7, 8], ![3, 7, 8], ![3, 4, 8], ![3, 4, 5],
     ![4, 5, 6], ![0, 6, 7], ![1, 3, 8], ![2, 4, 5], ![0, 1, 2] ]

private def triRijDualV : Fin 10 → Fin 3 → Fin 6 → ℤ :=
  ![ ![ ![0,1,0,0,1,0], ![0,-1,0,0,1,0], ![-2,0,0,0,0,0] ],
     ![ ![0,-2,0,0,0,0], ![-1,0,0,0,0,1], ![1,0,0,0,0,1] ],
     ![ ![0,-2,0,0,0,0], ![-1,-1,0,0,0,1], ![1,1,0,0,0,1] ],
     ![ ![0,-1,0,1,0,0], ![0,1,0,1,0,0], ![2,2,0,0,0,0] ],
     ![ ![1,0,0,1,0,0], ![-1,0,0,1,0,0], ![2,2,0,0,0,0] ],
     ![ ![-2,0,0,0,0,0], ![1,1,0,0,1,0], ![-1,-1,0,0,1,0] ],
     ![ ![1,1,1,0,0,0], ![1,-1,1,0,0,0], ![-1,1,1,0,0,0] ],
     ![ ![1,1,1,0,0,0], ![1,-1,1,0,0,0], ![1,1,-1,0,0,0] ],
     ![ ![1,1,1,0,0,0], ![-1,1,1,0,0,0], ![1,1,-1,0,0,0] ],
     ![ ![1,1,-1,0,0,0], ![-1,1,1,0,0,0], ![1,-1,1,0,0,0] ] ]

private def triRijL : Fin 10 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,0,0,0,0,0] ![0,1,0,0,0,0]
  ![f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![1,0,1,1,1,0] ![1,-1,1,1,1,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![1,0,1,1,1,0] ![0,1,-1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![1,0,1,0,1,0] ![0,1,-1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![1,0,1,0,1,0] ![0,0,1,0,1,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![0,0,1,0,1,0] ![1,0,1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![1,-1,1,1,1,0] ![1,0,1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![0,1,-1,-1,1,0] ![1,-1,1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![0,1,-1,0,1,0] ![0,0,1,0,0,1],
    f ![1,0,1,0,0,0] ![1,-1,2,1,0,0] ![0,0,1,0,1,0] ![1,-1,1,1,-1,1],
    f ![1,-1,1,0,0,0] ![1,-1,2,1,0,0] ![0,1,-1,-1,1,0] ![0,0,1,1,0,1]]

private def triRijU : Fin 10 → Fin 6 → Fin 6 → ℤ :=
  let f := mkLU6 ![1,1,0,0,1,1] ![0,1,1,1,0,1]
  ![f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,2],
    f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,-2,-2] ![0,0,0,0,0,-2],
    f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,2,0] ![0,0,0,0,0,-2],
    f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,2,0] ![0,0,0,0,0,2],
    f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,2,2] ![0,0,0,0,0,2],
    f ![0,0,1,0,-1,-1] ![0,0,0,2,2,2] ![0,0,0,0,-2,0] ![0,0,0,0,0,2],
    f ![0,0,1,2,-1,-1] ![0,0,0,-2,2,2] ![0,0,0,0,2,0] ![0,0,0,0,0,2],
    f ![0,0,1,0,1,-1] ![0,0,0,2,-2,2] ![0,0,0,0,2,-2] ![0,0,0,0,0,2],
    f ![0,0,1,0,-1,1] ![0,0,0,2,2,-2] ![0,0,0,0,2,0] ![0,0,0,0,0,2],
    f ![0,0,1,2,-1,1] ![0,0,0,-2,2,-2] ![0,0,0,0,2,-2] ![0,0,0,0,0,2]]

private def triRijPerm (j : Fin 10) : Equiv.Perm (Fin 6) :=
  match j with
  | 4 | 5 | 6 => permOf ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide)
  | _ => permOf ![0, 1, 3, 2, 4, 5] ![0, 1, 3, 2, 4, 5] (by decide)

private theorem triRij_finrank (j : Fin 10) :
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph (fun i ↦ triSubgraph (triRijTriples j i)))) = 3 :=
  triInterFace_finrank_eq_fast (triRijTriples j) (triRijVerts j) (triRijDualV j)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private def triOrtho3 (a b c : Fin 10) (m : Fin 9) : Bool :=
  (dot6 (triFacetInt a) (triVertexInt m) == 0) &&
  (dot6 (triFacetInt b) (triVertexInt m) == 0) &&
  (dot6 (triFacetInt c) (triVertexInt m) == 0)

private theorem triRij_classify :
    ∀ a b c : Fin 10, a ≤ 6 → b ≤ 6 → c ≤ 6 → a < b → b < c →
      ((a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
       (a = 0 ∧ b = 2 ∧ c = 5) ∨ (a = 0 ∧ b = 3 ∧ c = 5) ∨
       (a = 0 ∧ b = 3 ∧ c = 6) ∨ (a = 0 ∧ b = 1 ∧ c = 6) ∨
       (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 5) ∨
       (a = 1 ∧ b = 3 ∧ c = 6) ∨ (a = 1 ∧ b = 2 ∧ c = 3)) ∨
      ((List.finRange 9).filter (triOrtho3 a b c)).length ≤ 2 := by
  decide

/-- **Classification of `eq:1l3sGcRij` (`CP_CR.tex:3672-3688`)**: among triples
`![triSubgraph a, triSubgraph b, triSubgraph c]` from `{triangleGraph, triG1, triG2, triG3,
triGa, triGb, triGc}` (`a < b < c ≤ 6`), the intersection cuts out a genuine codimension-3 face
(`finrank = 3`) of `cosmologicalPolytope triangleGraph` if and only if `(a, b, c)` is one of the
exact `10` triples listed in `eq:1l3sGcRij`. -/
theorem triangle_rij_compatible_triples_iff (a b c : Fin 10)
    (ha : a ≤ 6) (hb : b ≤ 6) (hc : c ≤ 6) (hab : a < b) (hbc : b < c) :
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph ![triSubgraph a, triSubgraph b, triSubgraph c])) =
        Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 ↔
      (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
      (a = 0 ∧ b = 2 ∧ c = 5) ∨ (a = 0 ∧ b = 3 ∧ c = 5) ∨
      (a = 0 ∧ b = 3 ∧ c = 6) ∨ (a = 0 ∧ b = 1 ∧ c = 6) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 5) ∨
      (a = 1 ∧ b = 3 ∧ c = 6) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by
  have hswap {x y z : Fin 10} (j : Fin 10)
      (hp : ∀ m : Fin 9,
        (dot6 (triFacetInt x) (triVertexInt m) = 0 ∧
         dot6 (triFacetInt y) (triVertexInt m) = 0 ∧
         dot6 (triFacetInt z) (triVertexInt m) = 0) ↔
        (∀ i : Fin 3, dot6 (triFacetInt (triRijTriples j i)) (triVertexInt m) = 0)) :
      Module.finrank ℝ (Submodule.span ℝ
        (interFaceVertices triangleGraph ![triSubgraph x, triSubgraph y, triSubgraph z])) = 3 := by
    have heq : interFaceVertices triangleGraph ![triSubgraph x, triSubgraph y, triSubgraph z] =
        interFaceVertices triangleGraph (fun i ↦ triSubgraph (triRijTriples j i)) := by
      have he (k : Fin 10) (m : Fin 9) :
          subgraphEnergy triangleGraph (triSubgraph k) (triVertex m) = 0 ↔
            dot6 (triFacetInt k) (triVertexInt m) = 0 := by
        rw [subgraphEnergy_def, ← triCoordEquiv.symm.sum_comp]
        simp only [← triSubgraph_facetVec, triVertex_apply, Equiv.apply_symm_apply]
        rw [← sum_fin6_mul_eq_dot6]; exact_mod_cast Iff.rfl
      ext w; simp only [mem_interFaceVertices_iff, polytopeVertices_triangleGraph_eq_range,
        Set.mem_range, forall_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨⟨m, rfl⟩, hx, hy, hz⟩
        have h' := (hp m).1 ⟨(he _ _).1 hx, (he _ _).1 hy, (he _ _).1 hz⟩
        exact ⟨⟨m, rfl⟩, (he _ _).2 (h' 0), (he _ _).2 (h' 1), (he _ _).2 (h' 2)⟩
      · rintro ⟨⟨m, rfl⟩, h0, h1, h2⟩
        have h' := (hp m).2 fun i ↦ by
          fin_cases i; exacts [(he _ _).1 h0, (he _ _).1 h1, (he _ _).1 h2]
        exact ⟨⟨m, rfl⟩, (he _ _).2 h'.1, (he _ _).2 h'.2.1, (he _ _).2 h'.2.2⟩
    rw [heq]; exact triRij_finrank j
  rw [Fintype.card_fin]
  rcases triRij_classify a b c ha hb hc hab hbc with
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
       ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
       ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | hbad
  · exact iff_of_true (hswap 0 (by decide)) (by decide)
  · exact iff_of_true (hswap 1 (by decide)) (by decide)
  · exact iff_of_true (hswap 2 (by decide)) (by decide)
  · exact iff_of_true (hswap 3 (by decide)) (by decide)
  · exact iff_of_true (hswap 4 (by decide)) (by decide)
  · exact iff_of_true (hswap 5 (by decide)) (by decide)
  · exact iff_of_true (hswap 6 (by decide)) (by decide)
  · exact iff_of_true (hswap 7 (by decide)) (by decide)
  · exact iff_of_true (hswap 8 (by decide)) (by decide)
  · exact iff_of_true (hswap 9 (by decide)) (by decide)
  · have hle := (triInterFace_finrank_le_list ![triSubgraph a, triSubgraph b, triSubgraph c]
        ![a, b, c] (fun i ↦ by fin_cases i <;> rfl)
        ((List.finRange 9).filter (triOrtho3 a b c)) fun m hm ↦ by
        simp only [List.mem_filter, List.mem_finRange, true_and, triOrtho3, Bool.and_eq_true,
          beq_iff_eq]
        exact ⟨⟨hm 0, hm 1⟩, hm 2⟩).trans hbad
    refine iff_of_false (by omega) ?_
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact absurd hbad (by decide)

/-- Every triple in `eq:1l3sGcRij` (`CP_CR.tex:3672-3688`) defines a codimension-3 face
(`finrank = 3`) of `triangleGraph` and forms a non-degenerate `6 × 6` simplex (`|det| = 8`) with
`{triG12, triG23, triG31}`. -/
theorem triangle_rij_faces (j : Fin 10) :
    let rows : Fin 6 → Fin 10 :=
      ![7, 8, 9, triRijTriples j 0, triRijTriples j 1, triRijTriples j 2]
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices triangleGraph (fun i ↦ triSubgraph (triRijTriples j i)))) = 3 ∧
    |Matrix.det (Matrix.of fun k : Fin 3 ⊕ Fin 3 ↦
      facetVec triangleGraph (triSubgraph (rows (triCoordEquiv k))))| = 8 := by
  intro rows
  exact ⟨triRij_finrank j,
    triDet_eq_eight_fast rows _ (fun _ ↦ rfl) (triRijL j) (triRijU j) (triRijPerm j)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide)⟩

/-- Explicit 10-term outer-triangulation representation (`eq:1l3sRijF`, `CP_CR.tex:3692-3715`)
anchored at `{triG12, triG23, triG31}` for the canonical function of `triangleGraph`. -/
noncomputable def triangleWfRij (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (triangleGraph.induce {0, 1}) * q (triangleGraph.induce {1, 2}) *
      q (triangleGraph.induce {2, 0}))⁻¹ *
    ((q triangleGraph)⁻¹ *
        ((q (coEdgeSubgraphs triangleGraph 0))⁻¹ *
            ((q (singleSiteSubgraphs triangleGraph 0))⁻¹ +
             (q (singleSiteSubgraphs triangleGraph 1))⁻¹) +
         (q (coEdgeSubgraphs triangleGraph 1))⁻¹ *
            ((q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
             (q (singleSiteSubgraphs triangleGraph 2))⁻¹) +
         (q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
            ((q (singleSiteSubgraphs triangleGraph 2))⁻¹ +
             (q (singleSiteSubgraphs triangleGraph 0))⁻¹)) +
     (q (coEdgeSubgraphs triangleGraph 0) * q (singleSiteSubgraphs triangleGraph 0) *
       q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
     (q (coEdgeSubgraphs triangleGraph 1) * q (singleSiteSubgraphs triangleGraph 1) *
       q (singleSiteSubgraphs triangleGraph 2))⁻¹ +
     (q (coEdgeSubgraphs triangleGraph 2) * q (singleSiteSubgraphs triangleGraph 2) *
       q (singleSiteSubgraphs triangleGraph 0))⁻¹ +
     (q (singleSiteSubgraphs triangleGraph 0) * q (singleSiteSubgraphs triangleGraph 1) *
       q (singleSiteSubgraphs triangleGraph 2))⁻¹)

theorem triangleWfRij_def (x y : Fin 3 → ℝ) :
    triangleWfRij x y =
      (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph triangleGraph (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ *
                ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0)
                    (Sum.elim x y))⁻¹ +
                 (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1)
                    (Sum.elim x y))⁻¹) +
             (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
                ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1)
                    (Sum.elim x y))⁻¹ +
                 (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2)
                    (Sum.elim x y))⁻¹) +
             (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
                ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2)
                    (Sum.elim x y))⁻¹ +
                 (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0)
                    (Sum.elim x y))⁻¹)) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2)
            (Sum.elim x y))⁻¹) := by
  unfold triangleWfRij; rfl

private theorem tri_rij_third {G s₀ s₁ s₂ a₀ p₁ p₂ : ℝ}
    (hG : G ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (ha₀ : a₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (h : p₁ + p₂ = a₀ + s₂) :
    (G * s₀ * s₁ * s₂)⁻¹ * (a₀⁻¹ * (p₁⁻¹ + p₂⁻¹)) =
      (G * a₀ * s₀ * s₁ * p₁ * p₂)⁻¹ + (G * s₀ * s₁ * s₂ * p₁ * p₂)⁻¹ := by
  have ha' : a₀ = p₁ + p₂ - s₂ := by linarith
  field_simp; rw [ha']; ring

private theorem tri_rij_alg {G s₀ s₁ s₂ a₀ a₁ a₂ p₀ p₁ p₂ : ℝ}
    (hG : G ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (h₀ : p₁ + p₂ = a₀ + s₂) (h₁ : p₂ + p₀ = a₁ + s₀) (h₂ : p₀ + p₁ = a₂ + s₁)
    (hS : p₀ + p₁ + p₂ = G + s₀ + s₁ + s₂) :
    (G * s₀ * s₁ * s₂)⁻¹ * (a₀⁻¹ * (p₁⁻¹ + p₂⁻¹) + a₁⁻¹ * (p₂⁻¹ + p₀⁻¹) +
        a₂⁻¹ * (p₀⁻¹ + p₁⁻¹)) =
      (p₀ * p₁ * p₂)⁻¹ *
        (G⁻¹ * (a₀⁻¹ * (s₀⁻¹ + s₁⁻¹) + a₁⁻¹ * (s₁⁻¹ + s₂⁻¹) + a₂⁻¹ * (s₂⁻¹ + s₀⁻¹)) +
         (a₀ * s₀ * s₁)⁻¹ + (a₁ * s₁ * s₂)⁻¹ + (a₂ * s₂ * s₀)⁻¹ + (s₀ * s₁ * s₂)⁻¹) := by
  have t0 := tri_rij_third hG hs₀ hs₁ hs₂ ha₀ hp₁ hp₂ h₀
  have t1 := tri_rij_third hG hs₁ hs₂ hs₀ ha₁ hp₂ hp₀ h₁
  have t2 := tri_rij_third hG hs₂ hs₀ hs₁ ha₂ hp₀ hp₁ h₂
  rw [show (G * s₁ * s₂ * s₀)⁻¹ = (G * s₀ * s₁ * s₂)⁻¹ from congrArg (·⁻¹) (by ring)] at t1
  rw [show (G * s₂ * s₀ * s₁)⁻¹ = (G * s₀ * s₁ * s₂)⁻¹ from congrArg (·⁻¹) (by ring)] at t2
  have hL : (G * s₀ * s₁ * s₂)⁻¹ * (a₀⁻¹ * (p₁⁻¹ + p₂⁻¹) + a₁⁻¹ * (p₂⁻¹ + p₀⁻¹) +
      a₂⁻¹ * (p₀⁻¹ + p₁⁻¹)) =
      (p₀ * p₁ * p₂)⁻¹ *
        ((p₀ / (G * s₀ * s₁ * a₀) + p₁ / (G * s₁ * s₂ * a₁) + p₂ / (G * s₂ * s₀ * a₂)) +
         (p₀ + p₁ + p₂) / (G * s₀ * s₁ * s₂)) := by
    rw [mul_add, mul_add, t0, t1, t2]; field_simp; ring
  have hp : p₀ + p₁ + p₂ = G + s₀ + s₁ + s₂ := hS
  have hr₀ : p₀ = G + s₀ + s₁ - a₀ := by linarith
  have hr₁ : p₁ = G + s₁ + s₂ - a₁ := by linarith
  have hr₂ : p₂ = G + s₂ + s₀ - a₂ := by linarith
  rw [hL]; congr 1
  rw [hp, hr₀, hr₁, hr₂]; field_simp; ring

/-- Exact 10-term outer-triangulation representation (`eq:1l3sRijF`, `CP_CR.tex:3692-3715`) of
`canonicalFunction triangleGraph (Sum.elim x y)` anchored at `{triG12, triG23, triG31}` for
`x > 0, y > 0`. -/
theorem canonicalFunction_triangleGraph_rij {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction triangleGraph (Sum.elim x y) = triangleWfRij x y := by
  have hpos (i : Fin 10) : 0 < subgraphEnergy triangleGraph (triSubgraph i) (Sum.elim x y) :=
    subgraphEnergy_triSubgraph_pos hx hy i
  have hG := (hpos 0).ne'
  have hs0 := (hpos 1).ne'; have hs1 := (hpos 2).ne'; have hs2 := (hpos 3).ne'
  have ha0 := (hpos 4).ne'; have ha1 := (hpos 5).ne'; have ha2 := (hpos 6).ne'
  have hp0 := (hpos 7).ne'; have hp1 := (hpos 8).ne'; have hp2 := (hpos 9).ne'
  have ⟨e0, e1, e2⟩ := tri_energy_pairs x y
  have eG := subgraphEnergy_triangle_self x y
  have es0 := subgraphEnergy_triangle_singleSite 0 x y
  have es1 := subgraphEnergy_triangle_singleSite 1 x y
  have es2 := subgraphEnergy_triangle_singleSite 2 x y
  rw [show (0 + 2 : Fin 3) = 2 from rfl] at es0
  rw [show (1 + 2 : Fin 3) = 0 from rfl] at es1
  rw [show (2 + 2 : Fin 3) = 1 from rfl] at es2
  have ea0 := subgraphEnergy_triangle_coEdge 0 x y
  have ea1 := subgraphEnergy_triangle_coEdge 1 x y
  have ea2 := subgraphEnergy_triangle_coEdge 2 x y
  simp only [triSubgraph_zero, triSubgraph_one, triSubgraph_two, triSubgraph_three,
    triSubgraph_four, triSubgraph_five, triSubgraph_six, triSubgraph_seven, triSubgraph_eight,
    triSubgraph_nine, triG1_def, triG2_def, triG3_def, triGa_def, triGb_def, triGc_def,
    triG12_def, triG23_def, triG31_def] at hG hs0 hs1 hs2 ha0 ha1 ha2 hp0 hp1 hp2
  rw [canonicalFunction_triangleGraph_ofpt hx hy, triangleWfRij_def]
  exact tri_rij_alg hG hs0 hs1 hs2 ha0 ha1 ha2 hp0 hp1 hp2
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact 10-term outer-triangulation representation (`eq:1l3sRijF`) of
`wavefunctionIntegrand triangleGraph x y` for `x > 0, y > 0`. -/
theorem wavefunctionIntegrand_triangleGraph_rij {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand triangleGraph x y = triangleWfRij x y := by
  rw [wavefunctionIntegrand_eq_canonicalFunction triangleGraph_edgeSet triangleGraph_noIso hx hy,
    canonicalFunction_triangleGraph_rij hx hy]

end RijRepresentation

end Papers.arxiv_2112_09028
