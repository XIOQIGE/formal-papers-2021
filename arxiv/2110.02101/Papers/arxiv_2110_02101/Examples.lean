module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Examples of Edge-Regular and Pseudo Strongly Regular Graphs

Formalizes Section 2 ("Examples of edge-regular and pseudo strongly regular graphs") of
Jeepamol J. Palathingal, Aparna Lakshmanan S., and Greg Markowsky, *The transformation of
edge-regular and pseudo strongly regular graphs under graph operations* (`arXiv:2110.02101`).

## Main declarations

- `Papers.arxiv_2110_02101.triangleFree_regular_commonNeighbors_eq_zero`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_of_cliqueFree_three`,
  `Papers.arxiv_2110_02101.isEdgeRegular_of_cliqueFree_three`: every finite nonempty
  triangle-free `k`-regular graph is `(Fintype.card V, k, 0)`-edge-regular.
- `Papers.arxiv_2110_02101.cycleFourJoinTwoKOneIsoOctahedron`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_cycleFourJoinTwoKOne`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_octahedronGraph`,
  `Papers.arxiv_2110_02101.threeKTwoGraphIsoComplOctahedron`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_compl_octahedronGraph`: isomorphism of
  `C₄ ∨ 2K₁` with `octahedronGraph`, `(6, 4, 2)`-edge-regularity, and its complement `3K₂`
  with `(6, 1, 0)`-pseudo strong regularity.
- `Papers.arxiv_2110_02101.SemiTotalVertex`,
  `Papers.arxiv_2110_02101.semiTotalVertexEquiv`,
  `Papers.arxiv_2110_02101.semiTotalPointGraph`,
  `Papers.arxiv_2110_02101.semiTotalPointGraph_degree_inl`,
  `Papers.arxiv_2110_02101.semiTotalPointGraph_degree_inr`,
  `Papers.arxiv_2110_02101.semiTotalPointGraph_cycleGraph_degree_eq_two_iff`: the semi-total
  point graph `R(G)` on `SemiTotalVertex G` and identification of its degree-2 vertices.
- `Papers.arxiv_2110_02101.MergedDoubleSemiTotalVertex`,
  `Papers.arxiv_2110_02101.mergedDoubleSemiTotalVertexEquiv`,
  `Papers.arxiv_2110_02101.mergedDoubleSemiTotal`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_mergedDoubleSemiTotal`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_compl_mergedDoubleSemiTotal`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_mergedDoubleSemiTotalCycle`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_compl_mergedDoubleSemiTotalCycle`,
  `Papers.arxiv_2110_02101.not_isEdgeRegular_mergedDoubleSemiTotalCycle_three`: merging two
  copies of `R(Cₙ)` along their degree-2 vertices yields a `(3n, 4, 1)`-edge-regular graph and
  `(3n, 3n - 5, 3n - 7)`-pseudo strongly regular complement for `4 ≤ n` (while failing
  edge-regularity at `n = 3`).

## Source correspondence

- Section 2, Observation 1: `triangleFree_regular_commonNeighbors_eq_zero`,
  `isEdgeRegularWith_of_cliqueFree_three`, `isEdgeRegular_of_cliqueFree_three`.
- Section 2, Observation 2 and complement remark: `cycleFourJoinTwoKOneIsoOctahedron`,
  `isEdgeRegularWith_cycleFourJoinTwoKOne`, `isEdgeRegularWith_octahedronGraph`,
  `threeKTwoGraphIsoComplOctahedron`, `isPseudoSRGWith_compl_octahedronGraph`.
- Section 2, Observation 3 and complement remark: `SemiTotalVertex`, `semiTotalPointGraph`,
  `MergedDoubleSemiTotalVertex`, `mergedDoubleSemiTotal`,
  `isEdgeRegularWith_mergedDoubleSemiTotal`, `isPseudoSRGWith_compl_mergedDoubleSemiTotal`,
  `isEdgeRegularWith_mergedDoubleSemiTotalCycle`,
  `isPseudoSRGWith_compl_mergedDoubleSemiTotalCycle`,
  `not_isEdgeRegular_mergedDoubleSemiTotalCycle_three`.

## Formalization Notes

See `README.md#formalization-notes` for source documentation.
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Triangle-Free Regular Graphs -/

section TriangleFree

/-- In a triangle-free (`CliqueFree 3`) graph, any pair of adjacent vertices has `0` common
neighbors. -/
theorem triangleFree_regular_commonNeighbors_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) : Fintype.card (G.commonNeighbors u v) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hwu, hwv⟩ ↦ ?_⟩
  exact (isIndepSet_neighborSet_of_triangleFree G hcf u) huv hwu hwv.ne hwv

/-- Every nonempty finite triangle-free `k`-regular graph is edge-regular with parameters
`(Fintype.card V, k, 0)`. -/
theorem isEdgeRegularWith_of_cliqueFree_three {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcf : G.CliqueFree 3) (hreg : G.IsRegularOfDegree k) :
    G.IsEdgeRegularWith (Fintype.card V) k 0 :=
  ⟨rfl, Fintype.card_pos, hreg,
    fun _ _ huv ↦ triangleFree_regular_commonNeighbors_eq_zero hcf huv⟩

/-- Every nonempty finite triangle-free regular graph is edge-regular. -/
theorem isEdgeRegular_of_cliqueFree_three {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcf : G.CliqueFree 3) (hreg : G.IsRegularOfDegree k) :
    G.IsEdgeRegular :=
  (isEdgeRegularWith_of_cliqueFree_three hcf hreg).isEdgeRegular

end TriangleFree

/-! ### 2. The Octahedral Graph `C₄ ∨ 2K₁` and Its Complement `3K₂` -/

section Octahedron

/-- Explicit graph isomorphism from `C₄ ∨ 2K₁` (`(cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))`)
to `octahedronGraph`. -/
def cycleFourJoinTwoKOneIsoOctahedron :
    (cycleGraph 4).join (⊥ : SimpleGraph (Fin 2)) ≃g octahedronGraph where
  toFun
    | .inl 0 => 1
    | .inl 1 => 2
    | .inl 2 => 4
    | .inl 3 => 3
    | .inr 0 => 0
    | .inr 1 => 5
  invFun
    | 0 => .inr 0
    | 1 => .inl 0
    | 2 => .inl 1
    | 3 => .inl 3
    | 4 => .inl 2
    | 5 => .inr 1
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by revert x y; decide

/-- Explicit isomorphism evaluation on `.inl 0`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inl_zero :
    cycleFourJoinTwoKOneIsoOctahedron (.inl 0) = 1 := rfl

/-- Explicit isomorphism evaluation on `.inl 1`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inl_one :
    cycleFourJoinTwoKOneIsoOctahedron (.inl 1) = 2 := rfl

/-- Explicit isomorphism evaluation on `.inl 2`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inl_two :
    cycleFourJoinTwoKOneIsoOctahedron (.inl 2) = 4 := rfl

/-- Explicit isomorphism evaluation on `.inl 3`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inl_three :
    cycleFourJoinTwoKOneIsoOctahedron (.inl 3) = 3 := rfl

/-- Explicit isomorphism evaluation on `.inr 0`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inr_zero :
    cycleFourJoinTwoKOneIsoOctahedron (.inr 0) = 0 := rfl

/-- Explicit isomorphism evaluation on `.inr 1`. -/
@[simp] theorem cycleFourJoinTwoKOneIsoOctahedron_inr_one :
    cycleFourJoinTwoKOneIsoOctahedron (.inr 1) = 5 := rfl

/-- The octahedral graph `octahedronGraph` is edge-regular with parameters `(6, 4, 2)`. -/
theorem isEdgeRegularWith_octahedronGraph : octahedronGraph.IsEdgeRegularWith 6 4 2 := by
  refine ⟨rfl, by decide, isRegularOfDegree_octahedronGraph, fun u v huv ↦ ?_⟩
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
  revert u v huv
  decide

/-- The join `C₄ ∨ 2K₁` is edge-regular with parameters `(6, 4, 2)`. -/
theorem isEdgeRegularWith_cycleFourJoinTwoKOne :
    ((cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))).IsEdgeRegularWith 6 4 2 :=
  cycleFourJoinTwoKOneIsoOctahedron.isEdgeRegularWith_iff.mpr isEdgeRegularWith_octahedronGraph

/-- Explicit graph isomorphism from the disjoint union of three copies of `K₂` to the complement
`octahedronGraphᶜ`. -/
def threeKTwoGraphIsoComplOctahedron :
    (⊤ : SimpleGraph (Fin 2)) ⊕g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ≃g
      octahedronGraphᶜ where
  toFun
    | .inl 0 => 0
    | .inl 1 => 5
    | .inr (.inl 0) => 1
    | .inr (.inl 1) => 4
    | .inr (.inr 0) => 2
    | .inr (.inr 1) => 3
  invFun
    | 0 => .inl 0
    | 1 => .inr (.inl 0)
    | 2 => .inr (.inr 0)
    | 3 => .inr (.inr 1)
    | 4 => .inr (.inl 1)
    | 5 => .inl 1
  left_inv x := by
    rcases x with a | (b | c)
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · fin_cases c <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with a | (b | c) <;> rcases y with a' | (b' | c') <;>
      first
        | (fin_cases a <;> fin_cases a' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases a <;> fin_cases b' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases a <;> fin_cases c' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases b <;> fin_cases a' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases b <;> fin_cases b' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases b <;> fin_cases c' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases c <;> fin_cases a' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases c <;> fin_cases b' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])
        | (fin_cases c <;> fin_cases c' <;>
            simp [compl_adj, octahedronGraph_adj, sum_adj])

/-- The complement of `octahedronGraph` is pseudo strongly regular with parameters `(6, 1, 0)`. -/
theorem isPseudoSRGWith_compl_octahedronGraph : octahedronGraphᶜ.IsPseudoSRGWith 6 1 0 := by
  simpa using isEdgeRegularWith_octahedronGraph.compl_isPseudoSRGWith

end Octahedron

/-! ### 3. Semi-Total Point Graph and Merged Copies of `R(Cₙ)` -/

section SemiTotalPoint

/-- Vertex type of the semi-total point graph `R(G)` of a simple graph `G`, consisting of
original vertices `.inl v` (`v : V`) and edge-subdivision vertices `.inr e` (`e : G.edgeSet`). -/
inductive SemiTotalVertex {V : Type*} (G : SimpleGraph V) : Type _
  | inl (v : V)
  | inr (e : G.edgeSet)
  deriving DecidableEq

/-- Canonical equivalence between `SemiTotalVertex G` and `V ⊕ G.edgeSet`. -/
def semiTotalVertexEquiv {V : Type*} (G : SimpleGraph V) :
    SemiTotalVertex G ≃ V ⊕ G.edgeSet where
  toFun
    | .inl v => .inl v
    | .inr e => .inr e
  invFun
    | .inl v => .inl v
    | .inr e => .inr e
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp]
theorem semiTotalVertexEquiv_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    semiTotalVertexEquiv G (.inl v) = .inl v := rfl

@[simp]
theorem semiTotalVertexEquiv_inr {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    semiTotalVertexEquiv G (.inr e) = .inr e := rfl

@[simp]
theorem semiTotalVertexEquiv_symm_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    (semiTotalVertexEquiv G).symm (.inl v) = .inl v := rfl

@[simp]
theorem semiTotalVertexEquiv_symm_inr {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (semiTotalVertexEquiv G).symm (.inr e) = .inr e := rfl

/-- Finite vertex-type instance for `SemiTotalVertex G`, built directly via `instFintypeSum` so it
never conflicts with external `OneSubdivVertex` instances on `V ⊕ G.edgeSet`. -/
instance instFintypeSemiTotalVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype (SemiTotalVertex G) :=
  @Fintype.ofEquiv (SemiTotalVertex G) (V ⊕ G.edgeSet)
    (@instFintypeSum V G.edgeSet inferInstance inferInstance)
    (semiTotalVertexEquiv G).symm

/-- Cardinality of `SemiTotalVertex G` equals `Fintype.card V + Fintype.card G.edgeSet`. -/
theorem card_semiTotalVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card (SemiTotalVertex G) = Fintype.card V + Fintype.card G.edgeSet := by
  rw [@Fintype.card_congr _ _ _ (@instFintypeSum V G.edgeSet inferInstance inferInstance)
    (semiTotalVertexEquiv G), @Fintype.card_sum V G.edgeSet inferInstance inferInstance]

/-- The **semi-total point graph** `R(G)` of a simple graph `G : SimpleGraph V` on
`SemiTotalVertex G`, obtained by adding one new vertex for each edge of `G` and joining it to both
endpoints of that edge. -/
def semiTotalPointGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (SemiTotalVertex G) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr e => v ∈ (e : Sym2 V)
    | .inr e, .inl v => v ∈ (e : Sym2 V)
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => False.elim
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => False.elim

/-- Definitional unfolding of adjacency in `semiTotalPointGraph`. -/
theorem semiTotalPointGraph_def {V : Type*} (G : SimpleGraph V) :
    (semiTotalPointGraph G).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inr e => v ∈ (e : Sym2 V)
      | .inr e, .inl v => v ∈ (e : Sym2 V)
      | .inr _, .inr _ => False := rfl

/-- Adjacency between two original vertices in `semiTotalPointGraph G`. -/
@[simp, grind =]
theorem semiTotalPointGraph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (semiTotalPointGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency between an original vertex and an edge vertex in `semiTotalPointGraph G`. -/
@[simp, grind =]
theorem semiTotalPointGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} : (semiTotalPointGraph G).Adj (.inl v) (.inr e) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

/-- Adjacency between an edge vertex and an original vertex in `semiTotalPointGraph G`. -/
@[simp, grind =]
theorem semiTotalPointGraph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {v : V} : (semiTotalPointGraph G).Adj (.inr e) (.inl v) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

/-- Edge vertices are never adjacent to each other in `semiTotalPointGraph G`. -/
@[simp]
theorem semiTotalPointGraph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    ¬ (semiTotalPointGraph G).Adj (.inr e₁) (.inr e₂) := id

/-- Full case-split characterization of adjacency in `semiTotalPointGraph G`. -/
@[grind =]
theorem semiTotalPointGraph_adj {V : Type*} {G : SimpleGraph V} {x y : SemiTotalVertex G} :
    (semiTotalPointGraph G).Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ G.Adj u v) ∨
      (∃ v : V, ∃ e : G.edgeSet, x = .inl v ∧ y = .inr e ∧ v ∈ (e : Sym2 V)) ∨
      (∃ e : G.edgeSet, ∃ v : V, x = .inr e ∧ y = .inl v ∧ v ∈ (e : Sym2 V)) := by
  cases x <;> cases y <;> simp

/-- Decidability of adjacency in `semiTotalPointGraph G`. -/
instance instDecidableRelSemiTotalPointGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (semiTotalPointGraph G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl v, .inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inr e, .inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inr _, .inr _ => isFalse id

/-- Every original vertex `v` has degree `2 * G.degree v` in `semiTotalPointGraph G`. -/
theorem semiTotalPointGraph_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (semiTotalPointGraph G).degree (.inl v) = 2 * G.degree v := by
  let eqv : (semiTotalPointGraph G).neighborSet (.inl v) ≃ G.neighborSet v ⊕ G.incidenceSet v :=
    { toFun := fun x ↦ match x with
        | ⟨.inl w, hw⟩ => .inl ⟨w, hw⟩
        | ⟨.inr ed, hed⟩ => .inr ⟨ed.1, ed.2, hed⟩
      invFun := fun y ↦ match y with
        | .inl ⟨w, hw⟩ => ⟨.inl w, hw⟩
        | .inr ⟨s, hs, hvs⟩ => ⟨.inr ⟨s, hs⟩, hvs⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  have hcard := Fintype.card_congr eqv
  rw [card_neighborSet_eq_degree, Fintype.card_sum, card_neighborSet_eq_degree,
    card_incidenceSet_eq_degree, ← two_mul] at hcard
  exact hcard

private lemma card_subtype_mem_edge_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (e : G.edgeSet) :
    Fintype.card {v : V // v ∈ (e : Sym2 V)} = 2 := by
  let eqv : {v : V // v ∈ (e : Sym2 V)} ≃ {v : V // v ∈ (e : Sym2 V).toFinset} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Sym2.mem_toFinset.mpr hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, Sym2.mem_toFinset.mp hv⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe]
  exact Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)

/-- Every edge-subdivision vertex `.inr e` has degree `2` in `semiTotalPointGraph G`. -/
theorem semiTotalPointGraph_degree_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G.edgeSet) :
    (semiTotalPointGraph G).degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree]
  let eqv : (semiTotalPointGraph G).neighborSet (.inr e) ≃ {v : V // v ∈ (e : Sym2 V)} :=
    { toFun := fun x ↦ match x with
        | ⟨.inl v, hv⟩ => ⟨v, hv⟩
        | ⟨.inr _, h⟩ => False.elim h
      invFun := fun ⟨v, hv⟩ ↦ ⟨.inl v, hv⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => exact False.elim hx
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard := Fintype.card_congr eqv
  rw [hcard]
  exact card_subtype_mem_edge_eq_two e

/-- For `3 ≤ n`, the vertices of degree `2` in `semiTotalPointGraph (cycleGraph n)` are
precisely the edge-subdivision vertices `.inr e`. -/
theorem semiTotalPointGraph_cycleGraph_degree_eq_two_iff {n : ℕ} (hn : 3 ≤ n)
    (x : SemiTotalVertex (cycleGraph n)) :
    (semiTotalPointGraph (cycleGraph n)).degree x = 2 ↔ ∃ e, x = .inr e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases x with
  | inl v =>
    rw [semiTotalPointGraph_degree_inl, cycleGraph_degree_three_le]
    simp
  | inr e =>
    rw [semiTotalPointGraph_degree_inr]
    exact ⟨fun _ ↦ ⟨e, rfl⟩, fun _ ↦ rfl⟩

end SemiTotalPoint

section MergedDoubleSemiTotal

/-- Vertex type of `mergedDoubleSemiTotal G`, obtained from two copies of `R(G)` merged along
their edge-subdivision vertices: first-copy vertices `.inl v`, second-copy vertices `.inrInl v`,
and shared edge vertices `.inrInr e`. -/
inductive MergedDoubleSemiTotalVertex {V : Type*} (G : SimpleGraph V) : Type _
  | inl (v : V)
  | inrInl (v : V)
  | inrInr (e : G.edgeSet)
  deriving DecidableEq

/-- Canonical equivalence between `MergedDoubleSemiTotalVertex G` and `(V ⊕ V) ⊕ G.edgeSet`. -/
def mergedDoubleSemiTotalVertexEquiv {V : Type*} (G : SimpleGraph V) :
    MergedDoubleSemiTotalVertex G ≃ (V ⊕ V) ⊕ G.edgeSet where
  toFun
    | .inl v => .inl (.inl v)
    | .inrInl v => .inl (.inr v)
    | .inrInr e => .inr e
  invFun
    | .inl (.inl v) => .inl v
    | .inl (.inr v) => .inrInl v
    | .inr e => .inrInr e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v) | e <;> rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    mergedDoubleSemiTotalVertexEquiv G (.inl v) = .inl (.inl v) := rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_inrInl {V : Type*} (G : SimpleGraph V) (v : V) :
    mergedDoubleSemiTotalVertexEquiv G (.inrInl v) = .inl (.inr v) := rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_inrInr {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    mergedDoubleSemiTotalVertexEquiv G (.inrInr e) = .inr e := rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_symm_inl_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    (mergedDoubleSemiTotalVertexEquiv G).symm (.inl (.inl v)) = .inl v := rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_symm_inl_inr {V : Type*} (G : SimpleGraph V) (v : V) :
    (mergedDoubleSemiTotalVertexEquiv G).symm (.inl (.inr v)) = .inrInl v := rfl

@[simp]
theorem mergedDoubleSemiTotalVertexEquiv_symm_inr {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) :
    (mergedDoubleSemiTotalVertexEquiv G).symm (.inr e) = .inrInr e := rfl

/-- Finite vertex-type instance for `MergedDoubleSemiTotalVertex G`, routed through
`(V ⊕ V) ⊕ G.edgeSet` to stay independent of `V ⊕ G.edgeSet` instances. -/
instance instFintypeMergedDoubleSemiTotalVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype (MergedDoubleSemiTotalVertex G) :=
  Fintype.ofEquiv ((V ⊕ V) ⊕ G.edgeSet) (mergedDoubleSemiTotalVertexEquiv G).symm

/-- The graph formed from two copies of `semiTotalPointGraph G` by merging the edge-subdivision
vertices `.inr e` of the first copy with the corresponding `.inr e` vertices of the second copy,
on the vertex type `MergedDoubleSemiTotalVertex G`. -/
def mergedDoubleSemiTotal {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (MergedDoubleSemiTotalVertex G) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inrInr e => v ∈ (e : Sym2 V)
    | .inrInr e, .inl v => v ∈ (e : Sym2 V)
    | .inrInl u, .inrInl v => G.Adj u v
    | .inrInl v, .inrInr e => v ∈ (e : Sym2 V)
    | .inrInr e, .inrInl v => v ∈ (e : Sym2 V)
    | _, _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inrInr _ => id
    | .inrInr _, .inl _ => id
    | .inrInl _, .inrInl _ => G.adj_symm
    | .inrInl _, .inrInr _ => id
    | .inrInr _, .inrInl _ => id
    | .inl _, .inrInl _ | .inrInl _, .inl _ | .inrInr _, .inrInr _ => False.elim
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inrInl u => G.loopless.irrefl u
    | .inrInr _ => False.elim

/-- Definitional unfolding of adjacency in `mergedDoubleSemiTotal`. -/
theorem mergedDoubleSemiTotal_def {V : Type*} (G : SimpleGraph V) :
    (mergedDoubleSemiTotal G).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inrInr e => v ∈ (e : Sym2 V)
      | .inrInr e, .inl v => v ∈ (e : Sym2 V)
      | .inrInl u, .inrInl v => G.Adj u v
      | .inrInl v, .inrInr e => v ∈ (e : Sym2 V)
      | .inrInr e, .inrInl v => v ∈ (e : Sym2 V)
      | _, _ => False := rfl

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (mergedDoubleSemiTotal G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem mergedDoubleSemiTotal_adj_inl_inr_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    ¬ (mergedDoubleSemiTotal G).Adj (.inl u) (.inrInl v) := id

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inl_inr_inr {V : Type*} {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} :
    (mergedDoubleSemiTotal G).Adj (.inl v) (.inrInr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp]
theorem mergedDoubleSemiTotal_adj_inr_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    ¬ (mergedDoubleSemiTotal G).Adj (.inrInl u) (.inl v) := id

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inr_inl_inr_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (mergedDoubleSemiTotal G).Adj (.inrInl u) (.inrInl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inr_inl_inr_inr {V : Type*} {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} :
    (mergedDoubleSemiTotal G).Adj (.inrInl v) (.inrInr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inr_inr_inl {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {v : V} :
    (mergedDoubleSemiTotal G).Adj (.inrInr e) (.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem mergedDoubleSemiTotal_adj_inr_inr_inr_inl {V : Type*} {G : SimpleGraph V}
    {e : G.edgeSet} {v : V} :
    (mergedDoubleSemiTotal G).Adj (.inrInr e) (.inrInl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp]
theorem mergedDoubleSemiTotal_adj_inr_inr_inr_inr {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} :
    ¬ (mergedDoubleSemiTotal G).Adj (.inrInr e₁) (.inrInr e₂) := id

/-- Decidability of adjacency in `mergedDoubleSemiTotal G`. -/
instance instDecidableRelMergedDoubleSemiTotalAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mergedDoubleSemiTotal G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl _, .inrInl _ => isFalse id
  | .inl v, .inrInr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inrInl _, .inl _ => isFalse id
  | .inrInl u, .inrInl v => ‹DecidableRel G.Adj› u v
  | .inrInl v, .inrInr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inrInr e, .inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inrInr e, .inrInl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inrInr _, .inrInr _ => isFalse id

/-- Canonical induced embedding of the first copy of `semiTotalPointGraph G` into
`mergedDoubleSemiTotal G`. -/
def mergedDoubleSemiTotal_copyOneEmbedding {V : Type*} (G : SimpleGraph V) :
    semiTotalPointGraph G ↪g mergedDoubleSemiTotal G where
  toFun
    | .inl v => .inl v
    | .inr e => .inrInr e
  inj' x y h := by cases x <;> cases y <;> simp_all
  map_rel_iff' {x y} := by cases x <;> cases y <;> rfl

/-- Canonical induced embedding of the second copy of `semiTotalPointGraph G` into
`mergedDoubleSemiTotal G`. -/
def mergedDoubleSemiTotal_copyTwoEmbedding {V : Type*} (G : SimpleGraph V) :
    semiTotalPointGraph G ↪g mergedDoubleSemiTotal G where
  toFun
    | .inl v => .inrInl v
    | .inr e => .inrInr e
  inj' x y h := by cases x <;> cases y <;> simp_all
  map_rel_iff' {x y} := by cases x <;> cases y <;> rfl

/-- Automorphism of `mergedDoubleSemiTotal G` exchanging the two copies of `G` while fixing all
merged edge-subdivision vertices. -/
def mergedDoubleSemiTotal_swapIso {V : Type*} (G : SimpleGraph V) :
    mergedDoubleSemiTotal G ≃g mergedDoubleSemiTotal G where
  toFun
    | .inl v => .inrInl v
    | .inrInl v => .inl v
    | .inrInr e => .inrInr e
  invFun
    | .inl v => .inrInl v
    | .inrInl v => .inl v
    | .inrInr e => .inrInr e
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

/-- In any finite `2`-regular graph `G`, the number of edges equals the number of vertices. -/
theorem card_edgeSet_eq_card_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    Fintype.card G.edgeSet = Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ v : V, G.degree v = 2 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ ↦ hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  rw [hreg_sum] at hsum
  rw [G.card_edgeSet]
  omega

/-- For any finite `2`-regular graph `G`, `mergedDoubleSemiTotal G` has `3 * Fintype.card V`
vertices. -/
theorem card_mergedDoubleSemiTotal_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    Fintype.card (MergedDoubleSemiTotalVertex G) = 3 * Fintype.card V := by
  rw [Fintype.card_congr (mergedDoubleSemiTotalVertexEquiv G), Fintype.card_sum,
    Fintype.card_sum, card_edgeSet_eq_card_of_isRegularOfDegree_two hreg]
  omega

/-- Degree of a first-copy vertex `.inl v` in `mergedDoubleSemiTotal G`. -/
theorem mergedDoubleSemiTotal_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (mergedDoubleSemiTotal G).degree (.inl v) = 2 * G.degree v := by
  rw [← card_neighborSet_eq_degree]
  let eqv : (mergedDoubleSemiTotal G).neighborSet (.inl v) ≃
      G.neighborSet v ⊕ G.incidenceSet v :=
    { toFun := fun x ↦ match x with
        | ⟨.inl w, hw⟩ => .inl ⟨w, hw⟩
        | ⟨.inrInl _, h⟩ => False.elim h
        | ⟨.inrInr e, he⟩ => .inr ⟨e.1, e.2, he⟩
      invFun := fun y ↦ match y with
        | .inl ⟨w, hw⟩ => ⟨.inl w, hw⟩
        | .inr ⟨s, hs, hvs⟩ => ⟨.inrInr ⟨s, hs⟩, hvs⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => rfl
        | inrInl _ => exact False.elim hx
        | inrInr _ => rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.card_congr eqv, Fintype.card_sum, card_neighborSet_eq_degree,
    card_incidenceSet_eq_degree, two_mul]

/-- Degree of a second-copy vertex `.inrInl v` in `mergedDoubleSemiTotal G`. -/
theorem mergedDoubleSemiTotal_degree_inr_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (mergedDoubleSemiTotal G).degree (.inrInl v) = 2 * G.degree v := by
  have h := (mergedDoubleSemiTotal_swapIso G).degree_eq (.inl v)
  change (mergedDoubleSemiTotal G).degree (.inrInl v) =
    (mergedDoubleSemiTotal G).degree (.inl v) at h
  rw [h, mergedDoubleSemiTotal_degree_inl]

/-- Every merged edge-subdivision vertex `.inrInr e` has degree `4` in
`mergedDoubleSemiTotal G`. -/
theorem mergedDoubleSemiTotal_degree_inr_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G.edgeSet) :
    (mergedDoubleSemiTotal G).degree (.inrInr e) = 4 := by
  rw [← card_neighborSet_eq_degree]
  let eqv : (mergedDoubleSemiTotal G).neighborSet (.inrInr e) ≃
      {v : V // v ∈ (e : Sym2 V)} ⊕ {v : V // v ∈ (e : Sym2 V)} :=
    { toFun := fun x ↦ match x with
        | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
        | ⟨.inrInl v, hv⟩ => .inr ⟨v, hv⟩
        | ⟨.inrInr _, h⟩ => False.elim h
      invFun := fun y ↦ match y with
        | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩
        | .inr ⟨v, hv⟩ => ⟨.inrInl v, hv⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => rfl
        | inrInl _ => rfl
        | inrInr _ => exact False.elim hx
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.card_congr eqv, Fintype.card_sum, card_subtype_mem_edge_eq_two e]

/-- For any finite `2`-regular graph `G`, `mergedDoubleSemiTotal G` is `4`-regular. -/
theorem isRegularOfDegree_mergedDoubleSemiTotal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    (mergedDoubleSemiTotal G).IsRegularOfDegree 4 := by
  rintro (v | v | e)
  · rw [mergedDoubleSemiTotal_degree_inl, hreg v]
  · rw [mergedDoubleSemiTotal_degree_inr_inl, hreg v]
  · exact mergedDoubleSemiTotal_degree_inr_inr e

/-- In a triangle-free graph `G`, adjacent first-copy vertices `.inl u` and `.inl v` have `1`
common neighbor in `mergedDoubleSemiTotal G`. -/
theorem mergedDoubleSemiTotal_commonNeighbors_inl_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) :
    Fintype.card ((mergedDoubleSemiTotal G).commonNeighbors (.inl u) (.inl v)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨.inrInr ⟨s(u, v), huv⟩, ?_⟩, ?_⟩
  · exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩
  · rintro ⟨z, hzu, hzv⟩
    cases z with
    | inl w =>
      exfalso
      exact (isIndepSet_neighborSet_of_triangleFree G hcf u) huv hzu hzv.ne hzv
    | inrInl _ => exact False.elim hzu
    | inrInr e =>
      simp only [mem_neighborSet, mergedDoubleSemiTotal_adj_inl_inr_inr] at hzu hzv
      have heq : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv.ne).mp ⟨hzu, hzv⟩
      exact Subtype.ext (congrArg MergedDoubleSemiTotalVertex.inrInr (Subtype.ext heq))

/-- In `mergedDoubleSemiTotal G` (for any graph `G`), an original vertex `.inl v` adjacent to an
edge vertex `.inrInr e` shares exactly `1` common neighbor with `.inrInr e`. -/
theorem mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {e : G.edgeSet}
    (hv : v ∈ (e : Sym2 V)) :
    Fintype.card ((mergedDoubleSemiTotal G).commonNeighbors (.inl v) (.inrInr e)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨.inl (Sym2.Mem.other hv), ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · change G.Adj v (Sym2.Mem.other hv)
      have he : s(v, Sym2.Mem.other hv) ∈ G.edgeSet := by
        rw [Sym2.other_spec hv]
        exact e.2
      exact he
    · change Sym2.Mem.other hv ∈ (e : Sym2 V)
      exact Sym2.other_mem hv
  · rintro ⟨z, hzv, hze⟩
    cases z with
    | inl w =>
      simp only [mem_neighborSet, mergedDoubleSemiTotal_adj_inl_inl,
        mergedDoubleSemiTotal_adj_inr_inr_inl] at hzv hze
      rw [← Sym2.other_spec hv, Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact False.elim (G.loopless.irrefl w hzv)
      · rfl
    | inrInl _ => exact False.elim hzv
    | inrInr _ => exact False.elim hze

private lemma card_commonNeighbors_comm {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (x y : W) :
    Fintype.card (H.commonNeighbors x y) = Fintype.card (H.commonNeighbors y x) :=
  Fintype.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z, hz.2, hz.1⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z, hz.2, hz.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For any nonempty finite triangle-free `2`-regular graph `G`, `mergedDoubleSemiTotal G` is
edge-regular with parameters `(3 * Fintype.card V, 4, 1)`. -/
theorem isEdgeRegularWith_mergedDoubleSemiTotal {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hreg : G.IsRegularOfDegree 2) :
    (mergedDoubleSemiTotal G).IsEdgeRegularWith (3 * Fintype.card V) 4 1 := by
  refine ⟨card_mergedDoubleSemiTotal_eq hreg, Nat.mul_pos (by decide) Fintype.card_pos,
    isRegularOfDegree_mergedDoubleSemiTotal hreg, ?_⟩
  rintro (u | u | e) (v | v | e') hadj
  · exact mergedDoubleSemiTotal_commonNeighbors_inl_inl hcf hadj
  · exact False.elim hadj
  · exact mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr hadj
  · exact False.elim hadj
  · have hswap := (mergedDoubleSemiTotal_swapIso G).card_commonNeighbors_eq (.inl u) (.inl v)
    change Fintype.card ((mergedDoubleSemiTotal G).commonNeighbors (.inrInl u)
      (.inrInl v)) = _ at hswap
    rw [hswap]
    exact mergedDoubleSemiTotal_commonNeighbors_inl_inl hcf hadj
  · have hswap := (mergedDoubleSemiTotal_swapIso G).card_commonNeighbors_eq
      (.inl u) (.inrInr e')
    change Fintype.card ((mergedDoubleSemiTotal G).commonNeighbors (.inrInl u)
      (.inrInr e')) = _ at hswap
    rw [hswap]
    exact mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr hadj
  · rw [card_commonNeighbors_comm]
    exact mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr hadj
  · rw [card_commonNeighbors_comm]
    have hswap := (mergedDoubleSemiTotal_swapIso G).card_commonNeighbors_eq (.inl v) (.inrInr e)
    change Fintype.card ((mergedDoubleSemiTotal G).commonNeighbors (.inrInl v)
      (.inrInr e)) = _ at hswap
    rw [hswap]
    exact mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr hadj
  · exact False.elim hadj

/-- Complement corollary for `mergedDoubleSemiTotal G`: for any nonempty finite triangle-free
`2`-regular graph `G`, `(mergedDoubleSemiTotal G)ᶜ` is pseudo strongly regular with parameters
`(3 * Fintype.card V, 3 * Fintype.card V - 5, 3 * Fintype.card V - 7)`. -/
theorem isPseudoSRGWith_compl_mergedDoubleSemiTotal {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hreg : G.IsRegularOfDegree 2) :
    (mergedDoubleSemiTotal G)ᶜ.IsPseudoSRGWith (3 * Fintype.card V)
      (3 * Fintype.card V - 5) (3 * Fintype.card V - 7) := by
  have hc := (isEdgeRegularWith_mergedDoubleSemiTotal hcf hreg).compl_isPseudoSRGWith
  have h1 : 3 * Fintype.card V - 4 - 1 = 3 * Fintype.card V - 5 := by omega
  have h2 : 3 * Fintype.card V + 1 - 2 * 4 = 3 * Fintype.card V - 7 := by omega
  rwa [h1, h2] at hc

/-- Every cycle graph `cycleGraph n` with `4 ≤ n` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_cycleGraph {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).CliqueFree 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hcl := ht.isClique
  have hab_adj : (cycleGraph (m + 4)).Adj a b := hcl (by simp) (by simp) hab
  have hac_adj : (cycleGraph (m + 4)).Adj a c := hcl (by simp) (by simp) hac
  have hbc_adj : (cycleGraph (m + 4)).Adj b c := hcl (by simp) (by simp) hbc
  have hnb : b ∈ (cycleGraph (m + 4)).neighborFinset a := (mem_neighborFinset _ _ _).mpr hab_adj
  have hnc : c ∈ (cycleGraph (m + 4)).neighborFinset a := (mem_neighborFinset _ _ _).mpr hac_adj
  rw [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hnb hnc
  have hadj1 : (cycleGraph (m + 4)).Adj (a - 1) (a + 1) := by
    rcases hnb with rfl | rfl <;> rcases hnc with rfl | rfl
    · exact False.elim (hbc rfl)
    · exact hbc_adj
    · exact hbc_adj.symm
    · exact False.elim (hbc rfl)
  rw [cycleGraph_adj] at hadj1
  rcases hadj1 with hneg | hpos
  · have h3 : (1 + 1 + 1 : Fin (m + 4)) = 0 := by
      calc
        (1 + 1 + 1 : Fin (m + 4)) = 1 - ((a - 1) - (a + 1)) := by abel
        _ = 1 - 1 := by rw [hneg]
        _ = 0 := sub_self 1
    have hv := congrArg Fin.val h3
    change ((1 : Fin (m + 4)).val + 1 + 1) % (m + 4) = 0 at hv
    simp only [Fin.val_one] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h1 : (1 : Fin (m + 4)) = 0 := by
      calc
        (1 : Fin (m + 4)) = (a + 1) - (a - 1) - 1 := by abel
        _ = 1 - 1 := by rw [hpos]
        _ = 0 := sub_self 1
    have hv := congrArg Fin.val h1
    simp only [Fin.val_one, Fin.val_zero] at hv
    omega

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is `2`-regular. -/
theorem isRegularOfDegree_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `4 ≤ n`, merging two copies of `R(Cₙ)` along their degree-`2` vertices produces an
edge-regular graph with parameters `(3 * n, 4, 1)`. -/
theorem isEdgeRegularWith_mergedDoubleSemiTotalCycle {n : ℕ} (hn : 4 ≤ n) :
    (mergedDoubleSemiTotal (cycleGraph n)).IsEdgeRegularWith (3 * n) 4 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using isEdgeRegularWith_mergedDoubleSemiTotal (cliqueFree_three_cycleGraph hn)
    (isRegularOfDegree_two_cycleGraph (by omega))

/-- For `4 ≤ n`, the complement of `mergedDoubleSemiTotal (cycleGraph n)` is pseudo strongly
regular with parameters `(3 * n, 3 * n - 5, 3 * n - 7)`. -/
theorem isPseudoSRGWith_compl_mergedDoubleSemiTotalCycle {n : ℕ} (hn : 4 ≤ n) :
    (mergedDoubleSemiTotal (cycleGraph n))ᶜ.IsPseudoSRGWith (3 * n) (3 * n - 5) (3 * n - 7) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using isPseudoSRGWith_compl_mergedDoubleSemiTotal (cliqueFree_three_cycleGraph hn)
    (isRegularOfDegree_two_cycleGraph (by omega))

/-- At `n = 3`, `mergedDoubleSemiTotal (cycleGraph 3)` is `4`-regular on `9` vertices, yet it is
not edge-regular (edges inside `C₃` have `2` common neighbors while incident original-edge pairs
have `1`). -/
theorem not_isEdgeRegular_mergedDoubleSemiTotalCycle_three :
    ¬ (mergedDoubleSemiTotal (cycleGraph 3)).IsEdgeRegular := by
  rintro ⟨_, _, l, h⟩
  let e₀₁ : (cycleGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
  have he₀₁ : (0 : Fin 3) ∈ (e₀₁ : Sym2 (Fin 3)) := by simp [e₀₁]
  have h1 : Fintype.card ((mergedDoubleSemiTotal (cycleGraph 3)).commonNeighbors
      (.inl (0 : Fin 3)) (.inrInr e₀₁)) = l :=
    h.card_commonNeighbors_eq he₀₁
  rw [mergedDoubleSemiTotal_commonNeighbors_inl_inr_inr he₀₁] at h1
  have hadj₀₁ :
      (mergedDoubleSemiTotal (cycleGraph 3)).Adj (.inl (0 : Fin 3)) (.inl (1 : Fin 3)) := by
    decide
  have h2 : Fintype.card ((mergedDoubleSemiTotal (cycleGraph 3)).commonNeighbors
      (.inl (0 : Fin 3)) (.inl (1 : Fin 3))) = l :=
    h.card_commonNeighbors_eq hadj₀₁
  let x₁ : (mergedDoubleSemiTotal (cycleGraph 3)).commonNeighbors
      (.inl (0 : Fin 3)) (.inl (1 : Fin 3)) :=
    ⟨.inl (2 : Fin 3), by decide, by decide⟩
  let x₂ : (mergedDoubleSemiTotal (cycleGraph 3)).commonNeighbors
      (.inl (0 : Fin 3)) (.inl (1 : Fin 3)) :=
    ⟨.inrInr e₀₁, by simp [e₀₁], by simp [e₀₁]⟩
  have hne : x₁ ≠ x₂ := by
    intro heq
    have hv := congrArg Subtype.val heq
    cases hv
  have hge : 2 ≤ Fintype.card ((mergedDoubleSemiTotal (cycleGraph 3)).commonNeighbors
      (.inl (0 : Fin 3)) (.inl (1 : Fin 3))) :=
    Fintype.one_lt_card_iff.mpr ⟨x₁, x₂, hne⟩
  omega

end MergedDoubleSemiTotal

end Papers.arxiv_2110_02101

end
