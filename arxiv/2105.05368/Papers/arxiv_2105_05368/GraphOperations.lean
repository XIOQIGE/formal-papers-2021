module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar T K, Chithra A V (Chithra A),
   "Normalized Laplacian spectra of central vertex join and central edge join of graphs",
   arXiv:2105.05368 (v1), https://arxiv.org/abs/2105.05368. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# Central Graph, Central Vertex Join, and Central Edge Join Constructions

This module formalizes under standard Lean axioms the graph-theoretic and block-matrix
foundations for the central graph, central vertex join, and central edge join of finite simple
graphs, together with the edge-set incidence matrix $I(G)$ of order $n \times m$, vertex and edge
cardinalities, vertex degrees, connectivity criteria, and block-partitioned adjacency, degree, and
normalized Laplacian matrices.

## Main declarations

- **Edge-set incidence matrix (`Papers.arxiv_2105_05368`)**: `edgeIncMatrix`, `edgeIncMatrix_def`,
  `edgeIncMatrix_apply`, `sum_edgeIncMatrix_row`, `sum_edgeIncMatrix_col`,
  `edgeIncMatrix_mulVec_one`, `edgeIncMatrix_transpose_mulVec_one`, `edgeIncMatrix_mul_transpose`,
  `two_mul_card_edgeFinset_of_isRegularOfDegree`, `adjMatrix_eq_smul_one_sub_normLapMatrix`,
  `compl_adjMatrix_of_isRegularOfDegree`,
  `edgeIncMatrix_mul_transpose_of_isRegularOfDegree`,
  `edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree`,
  `edgeIncMatrix_mul_allOnes_mul_transpose`,
  `edgeIncMatrix_mul_allOnes_mul_transpose_of_isRegularOfDegree`.
- **Central graph (`Papers.arxiv_2105_05368`)**: `centralGraph`, `centralGraph_def`,
  `centralGraph_adj_inl_inl`, `centralGraph_adj_inl_inl_iff_compl`, `centralGraph_adj_inl_inr`,
  `centralGraph_adj_inr_inl`, `centralGraph_adj_inr_inr`, `card_verts_centralGraph`,
  `degree_centralGraph_inl`, `degree_centralGraph_inr`, `two_mul_card_edgeFinset_centralGraph`,
  `card_edgeFinset_centralGraph`, `connected_centralGraph_of_nonempty`, `connected_centralGraph`,
  `adjMatrix_centralGraph`, `degMatrix_centralGraph`, `normLapMatrix_centralGraph`.
- **Central vertex join (`Papers.arxiv_2105_05368`)**: `centralVertexJoin`,
  `centralVertexJoin_def`, `centralVertexJoin_adj_inl_inl`, `centralVertexJoin_adj_inl_inl_inr`,
  `centralVertexJoin_adj_inr_inl_inl`, `centralVertexJoin_adj_inl_inr_inr`,
  `centralVertexJoin_adj_inr_inl_inr`, `centralVertexJoin_adj_inr_inr`,
  `card_verts_centralVertexJoin`, `degree_centralVertexJoin_inl_inl`,
  `degree_centralVertexJoin_inl_inr`, `degree_centralVertexJoin_inr`,
  `degree_centralVertexJoin_inr_of_isRegularOfDegree`,
  `two_mul_card_edgeFinset_centralVertexJoin`, `card_edgeFinset_centralVertexJoin`,
  `connected_centralVertexJoin`, `adjMatrix_centralVertexJoin`, `degMatrix_centralVertexJoin`,
  `normLapMatrix_centralVertexJoin`, `normLapMatrix_hadamard_centralVertexJoin`,
  `normLapMatrix_centralVertexJoin_hadamard`.
- **Central edge join (`Papers.arxiv_2105_05368`)**: `centralEdgeJoin`, `centralEdgeJoin_def`,
  `centralEdgeJoin_adj_inl_inl`, `centralEdgeJoin_adj_inl_inl_inr`,
  `centralEdgeJoin_adj_inr_inl_inl`, `centralEdgeJoin_adj_inl_inr_inr`,
  `centralEdgeJoin_adj_inr_inl_inr`, `centralEdgeJoin_adj_inr_inr`, `card_verts_centralEdgeJoin`,
  `degree_centralEdgeJoin_inl_inl`, `degree_centralEdgeJoin_inl_inr`,
  `degree_centralEdgeJoin_inr`, `degree_centralEdgeJoin_inr_of_isRegularOfDegree`,
  `two_mul_card_edgeFinset_centralEdgeJoin`, `card_edgeFinset_centralEdgeJoin`,
  `connected_centralEdgeJoin_of_nonempty_edgeSet`, `connected_centralEdgeJoin_of_edgeFinset_pos`,
  `connected_centralEdgeJoin`, `adjMatrix_centralEdgeJoin`, `degMatrix_centralEdgeJoin`,
  `normLapMatrix_centralEdgeJoin`, `normLapMatrix_hadamard_centralEdgeJoin`,
  `normLapMatrix_centralEdgeJoin_hadamard`.
- **Concrete benchmark examples (`Papers.arxiv_2105_05368`)**:
  `card_verts_centralGraph_top_fin_two`, `card_edgeFinset_centralGraph_top_fin_two`,
  `isRegularOfDegree_centralVertexJoin_top_fin_two_bot_fin_one`,
  `not_isRegularOfDegree_centralVertexJoin_top_fin_three_top_fin_two`,
  `not_isRegularOfDegree_centralEdgeJoin_top_fin_three_top_fin_two`.

## Source correspondence

Corresponds to `normalisedcentralfinal.tex` (arXiv:2105.05368v1):
- Section 1, lines 109–111 ($n \times m$ incidence matrix $I(G)$ and transpose product identities):
  `edgeIncMatrix`, `sum_edgeIncMatrix_row`, `sum_edgeIncMatrix_col`, `edgeIncMatrix_mul_transpose`,
  `edgeIncMatrix_mul_transpose_of_isRegularOfDegree`,
  `edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree`,
  `edgeIncMatrix_mul_allOnes_mul_transpose_of_isRegularOfDegree`.
- Section 1, Definition 1.1 (lines 112–114) and Section 3, Theorem 3.1 proof (lines 174–188):
  `centralGraph`, `card_verts_centralGraph`, `card_edgeFinset_centralGraph`,
  `degree_centralGraph_inl`, `degree_centralGraph_inr`, `connected_centralGraph`,
  `adjMatrix_centralGraph`, `degMatrix_centralGraph`, `normLapMatrix_centralGraph`.
- Section 2, Definition 2.2 (lines 159–161) and Section 4, Theorem 4.1 proof (lines 225–263):
  `centralVertexJoin`, `card_verts_centralVertexJoin`, `card_edgeFinset_centralVertexJoin`,
  `degree_centralVertexJoin_inl_inl`, `degree_centralVertexJoin_inl_inr`,
  `degree_centralVertexJoin_inr`, `connected_centralVertexJoin`, `adjMatrix_centralVertexJoin`,
  `degMatrix_centralVertexJoin`, `normLapMatrix_centralVertexJoin`,
  `normLapMatrix_hadamard_centralVertexJoin`, `normLapMatrix_centralVertexJoin_hadamard`.
- Section 2, Definition 2.3 (lines 162–164) and Section 4, Theorem 4.3 proof (lines 362–400):
  `centralEdgeJoin`, `card_verts_centralEdgeJoin`, `card_edgeFinset_centralEdgeJoin`,
  `degree_centralEdgeJoin_inl_inl`, `degree_centralEdgeJoin_inl_inr`,
  `degree_centralEdgeJoin_inr`, `connected_centralEdgeJoin`, `adjMatrix_centralEdgeJoin`,
  `degMatrix_centralEdgeJoin`, `normLapMatrix_centralEdgeJoin`,
  `normLapMatrix_hadamard_centralEdgeJoin`, `normLapMatrix_centralEdgeJoin_hadamard`.

-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2105_05368

/-! ### 1. Edge-Set Incidence Matrix $I(G)$ and Regular Graph Matrix Identities -/

section EdgeIncMatrix

/-- The $n \times m$ unoriented vertex-edge incidence matrix $I(G)$ of a simple graph $G$, with
rows indexed by vertices $v : V$ and columns indexed by edges $e : G.\mathrm{edgeSet}$, whose
$(v, e)$-entry is $1$ if $v \in e$ and $0$ otherwise. -/
def edgeIncMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Matrix V G.edgeSet ℝ :=
  Matrix.of fun v (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then 1 else 0

/-- Definitional expansion of `edgeIncMatrix`. -/
theorem edgeIncMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    edgeIncMatrix G = Matrix.of fun v (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then 1 else 0 := rfl

@[simp, grind =]
theorem edgeIncMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (e : G.edgeSet) :
    edgeIncMatrix G v e = if v ∈ (e : Sym2 V) then 1 else 0 := rfl

private lemma card_edgeSet_mem_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #{e : G.edgeSet | v ∈ (e : Sym2 V)} = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v]
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V)) ?_
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro e he; simp only [mem_filter, mem_univ, true_and] at he
    exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.2, he⟩
  · intro e he; rcases mem_filter.mp he with ⟨heG, hv⟩
    exact ⟨⟨e, G.mem_edgeFinset.mp heG⟩, by simp [hv], rfl⟩

private lemma card_verts_mem_edge_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    #{v : V | v ∈ (e : Sym2 V)} = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u w =>
    have hset : ({v : V | v ∈ s(u, w)} : Finset V) = {u, w} := by ext v; simp
    rw [hset, Finset.card_pair (G.ne_of_adj (G.mem_edgeSet.mp he))]

/-- Each row `v` of `edgeIncMatrix G` sums to the vertex degree `G.degree v`. -/
theorem sum_edgeIncMatrix_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ e : G.edgeSet, edgeIncMatrix G v e = G.degree v := by
  simp only [edgeIncMatrix_apply, sum_boole, card_edgeSet_mem_eq_degree]

/-- Each column `e` of `edgeIncMatrix G` sums to `2`. -/
theorem sum_edgeIncMatrix_col {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    ∑ v : V, edgeIncMatrix G v e = 2 := by
  simp only [edgeIncMatrix_apply, sum_boole, card_verts_mem_edge_eq_two, Nat.cast_ofNat]

/-- Multiplying `edgeIncMatrix G` by the all-ones vector yields the degree vector. -/
theorem edgeIncMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeIncMatrix G *ᵥ (fun _ ↦ 1) = fun v ↦ (G.degree v : ℝ) := by
  ext v; simpa [Matrix.mulVec, dotProduct] using sum_edgeIncMatrix_row G v

/-- Multiplying `(edgeIncMatrix G)ᵀ` by the all-ones vector yields the constant vector `2`. -/
theorem edgeIncMatrix_transpose_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (edgeIncMatrix G)ᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 2 := by
  ext e; simpa [Matrix.mulVec, dotProduct] using sum_edgeIncMatrix_col G e

/-- The unoriented incidence transpose product satisfies $I(G) I(G)^T = A(G) + D(G)$. -/
theorem edgeIncMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeIncMatrix G * (edgeIncMatrix G)ᵀ = G.adjMatrix ℝ + G.degMatrix ℝ := by
  ext u v; rw [Matrix.mul_apply, Matrix.add_apply]
  by_cases huv : u = v
  · subst huv
    have hsq : ∀ e : G.edgeSet,
        edgeIncMatrix G u e * (edgeIncMatrix G)ᵀ e u = edgeIncMatrix G u e := fun e ↦ by
      by_cases hm : u ∈ (e : Sym2 V) <;> simp [hm]
    simp_rw [hsq, sum_edgeIncMatrix_row]; simp [SimpleGraph.degMatrix]
  · simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, add_zero]
    by_cases hadj : G.Adj u v
    · simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
      let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      refine (Finset.sum_eq_single e₀ ?_ (fun h ↦ absurd (mem_univ e₀) h)).trans (by simp [e₀])
      intro e _ he; simp only [Matrix.transpose_apply, edgeIncMatrix_apply]
      by_cases hu : u ∈ (e : Sym2 V)
      · by_cases hv : v ∈ (e : Sym2 V)
        · exact absurd (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩)) he
        · simp [hu, hv]
      · simp [hu]
    · simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp only [Matrix.transpose_apply, edgeIncMatrix_apply]
      by_cases hu : u ∈ (e : Sym2 V)
      · by_cases hv : v ∈ (e : Sym2 V)
        · exact absurd (G.mem_edgeSet.mp (((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩) ▸ e.2)) hadj
        · simp [hu, hv]
      · simp [hu]

/-- Twice the number of edges of an `r`-regular finite simple graph equals `|V| * r`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    2 * G.edgeFinset.card = Fintype.card V * r := by
  rw [← G.sum_degrees_eq_twice_card_edges]; simp [hG.degree_eq]

/-- For any `r`-regular graph `G` (including `r = 0`), $A(G) = r I - r \mathcal{L}(G)$. -/
theorem adjMatrix_eq_smul_one_sub_normLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.adjMatrix ℝ = (r : ℝ) • (1 : Matrix V V ℝ) - (r : ℝ) • G.normLapMatrix := by
  ext u v
  rcases eq_or_ne r 0 with rfl | hr
  · have hno : ¬ G.Adj u v := fun hadj ↦ by
      have hpos := hadj.degree_pos_left; rw [hG.degree_eq u] at hpos; exact Nat.lt_irrefl 0 hpos
    simp [SimpleGraph.adjMatrix_apply, hno]
  · by_cases huv : u = v
    · subst huv; simp [SimpleGraph.adjMatrix_apply, show G.degree u ≠ 0 from hG.degree_eq u ▸ hr]
    · by_cases hadj : G.Adj u v
      · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
        simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, zero_sub,
          G.normLapMatrix_apply_of_adj hadj, hG.degree_eq u, hG.degree_eq v,
          Real.sqrt_mul_self hr_pos.le, mul_neg, neg_neg]
        exact (mul_inv_cancel₀ hr_pos.ne').symm
      · simp [SimpleGraph.adjMatrix_apply, huv, hadj]

private lemma normLapMatrix_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.normLapMatrix = 1 - (r : ℝ)⁻¹ • G.adjMatrix ℝ := by
  rw [adjMatrix_eq_smul_one_sub_normLapMatrix hG, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_smul, one_smul, sub_sub_cancel]

/-- For any `r`-regular graph `G` (including `r = 0`), the complement adjacency matrix satisfies
$A(\overline{G}) = J - (1 + r) I + r \mathcal{L}(G)$. -/
theorem compl_adjMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    Gᶜ.adjMatrix ℝ =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) - (1 + (r : ℝ)) • 1 + (r : ℝ) • G.normLapMatrix := by
  have hall : Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) =
      Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by ext; simp [Matrix.vecMulVec_apply]
  rw [G.adjMatrix_compl ℝ, hall, adjMatrix_eq_smul_one_sub_normLapMatrix hG]
  ext; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- For an `r`-regular graph `G`, $I(G) I(G)^T = A(G) + r I$. -/
theorem edgeIncMatrix_mul_transpose_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    edgeIncMatrix G * (edgeIncMatrix G)ᵀ = G.adjMatrix ℝ + (r : ℝ) • 1 := by
  rw [edgeIncMatrix_mul_transpose]; congr 1; ext u v
  by_cases huv : u = v <;> simp [SimpleGraph.degMatrix, huv, hG.degree_eq]

/-- For any `r`-regular graph `G` (including `r = 0`),
$I(G) I(G)^T = 2 r I - r \mathcal{L}(G)$. -/
theorem edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) :
    edgeIncMatrix G * (edgeIncMatrix G)ᵀ = (2 * (r : ℝ)) • 1 - (r : ℝ) • G.normLapMatrix := by
  rw [edgeIncMatrix_mul_transpose_of_isRegularOfDegree hG,
    adjMatrix_eq_smul_one_sub_normLapMatrix hG]
  ext; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- For any finite simple graph `G`, the $(u, v)$-entry of $I(G) J_m I(G)^T$ equals
$\mathrm{deg}_G(u) \cdot \mathrm{deg}_G(v)$. -/
theorem edgeIncMatrix_mul_allOnes_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeIncMatrix G * Matrix.of (fun _ _ ↦ (1 : ℝ)) * (edgeIncMatrix G)ᵀ =
      Matrix.of fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ) := by
  ext u v; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, mul_one]
  simp_rw [sum_edgeIncMatrix_row, ← Finset.mul_sum, sum_edgeIncMatrix_row]

/-- For an `r`-regular graph `G`, $I(G) J_m I(G)^T = r^2 J_n$. -/
theorem edgeIncMatrix_mul_allOnes_mul_transpose_of_isRegularOfDegree {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) :
    edgeIncMatrix G * Matrix.of (fun _ _ ↦ (1 : ℝ)) * (edgeIncMatrix G)ᵀ =
      ((r : ℝ) ^ 2) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [edgeIncMatrix_mul_allOnes_mul_transpose]; ext; simp [hG.degree_eq, sq]

end EdgeIncMatrix

/-! ### 2. The Central Graph $C(G)$ -/

section CentralGraph

/-- The central graph $C(G)$ of a simple graph $G$, with vertex type $V \oplus G.\mathrm{edgeSet}$,
obtained by subdividing each edge of $G$ exactly once and joining every pair of distinct
non-adjacent vertices of $G$. -/
def centralGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj := Sum.elim
    (fun u ↦ Sum.elim (fun v ↦ u ≠ v ∧ ¬ G.Adj u v) (fun e ↦ u ∈ (e : Sym2 V)))
    (fun e ↦ Sum.elim (fun u ↦ u ∈ (e : Sym2 V)) (fun _ ↦ False))
  symm := ⟨by rintro (u | e₁) (v | e₂) h; exacts [⟨h.1.symm, (h.2 ·.symm)⟩, h, h, h]⟩
  loopless := ⟨by rintro (u | e) h; exacts [h.1 rfl, h]⟩

/-- Definitional expansion of `centralGraph`. -/
theorem centralGraph_def {V : Type*} (G : SimpleGraph V) :
    centralGraph G =
      { Adj := Sum.elim
          (fun u ↦ Sum.elim (fun v ↦ u ≠ v ∧ ¬ G.Adj u v) (fun e ↦ u ∈ (e : Sym2 V)))
          (fun e ↦ Sum.elim (fun u ↦ u ∈ (e : Sym2 V)) (fun _ ↦ False))
        symm := (centralGraph G).symm, loopless := (centralGraph G).loopless } := rfl

@[simp, grind =]
theorem centralGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (centralGraph G).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ ¬ G.Adj u v := Iff.rfl

/-- Two original vertices are adjacent in `centralGraph G` if and only if they are adjacent in
the complement `Gᶜ`. -/
theorem centralGraph_adj_inl_inl_iff_compl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (centralGraph G).Adj (.inl u) (.inl v) ↔ Gᶜ.Adj u v := by
  rw [centralGraph_adj_inl_inl, SimpleGraph.compl_adj]

@[simp, grind =]
theorem centralGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V) (e : G.edgeSet) :
    (centralGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    (centralGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind .]
theorem centralGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    ¬ (centralGraph G).Adj (.inr e₁) (.inr e₂) := not_false

instance instDecidableRelCentralGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (centralGraph G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  | .inl u, .inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e, .inl u => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr _, .inr _ => isFalse not_false

/-- The central graph $C(G)$ has $m + n$ vertices. -/
theorem card_verts_centralGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card (V ⊕ G.edgeSet) = G.edgeFinset.card + Fintype.card V := by
  rw [Fintype.card_sum, G.card_edgeSet, add_comm]

private lemma degree_eq_card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph (α ⊕ β)) [DecidableRel H.Adj] (x : α ⊕ β) :
    H.degree x = #{a : α | H.Adj x (.inl a)} + #{b : β | H.Adj x (.inr b)} := by
  classical
  rw [← H.card_neighborFinset_eq_degree x, SimpleGraph.neighborFinset_eq_filter]
  have huniv : (univ : Finset (α ⊕ β)) =
      (univ.map Function.Embedding.inl).disjUnion (univ.map Function.Embedding.inr)
        (Finset.disjoint_left.mpr fun z h₁ h₂ ↦ by
          rcases mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases mem_map.mp h₂ with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm) := by
    ext (_ | _) <;> simp
  rw [huniv, filter_disjUnion, card_disjUnion]
  exact congr_arg₂ (· + ·) (by rw [filter_map, card_map]; rfl) (by rw [filter_map, card_map]; rfl)

/-- Every original vertex `v : V` has degree `|V| - 1` in `centralGraph G`. -/
@[simp, grind =]
theorem degree_centralGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (centralGraph G).degree (.inl v) = Fintype.card V - 1 := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{u : V | (centralGraph G).Adj (.inl v) (.inl u)} = Gᶜ.degree v := by
    rw [← Gᶜ.card_neighborFinset_eq_degree v, SimpleGraph.neighborFinset_eq_filter]
    exact congrArg Finset.card (by ext u; simp [SimpleGraph.compl_adj])
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  rw [hleft, show #{e : G.edgeSet | (centralGraph G).Adj (.inl v) (.inr e)} = G.degree v from
    card_edgeSet_mem_eq_degree G v, G.degree_compl v]; omega

/-- Every subdivision vertex `e : G.edgeSet` has degree `2` in `centralGraph G`. -/
@[simp, grind =]
theorem degree_centralGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    (centralGraph G).degree (.inr e) = 2 := by
  rw [degree_eq_card_filter_sum, show #{u : V | (centralGraph G).Adj (.inr e) (.inl u)} = 2 from
    card_verts_mem_edge_eq_two G e]; simp

/-- Twice the number of edges of `centralGraph G` equals `2 m + n (n - 1)`. -/
theorem two_mul_card_edgeFinset_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (centralGraph G).edgeFinset.card =
      2 * G.edgeFinset.card + Fintype.card V * (Fintype.card V - 1) := by
  rw [← (centralGraph G).sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
  simp only [degree_centralGraph_inl, degree_centralGraph_inr, sum_const, card_univ, smul_eq_mul,
    G.card_edgeSet]; ring

private lemma eq_add_mul_pred_div_two {k a n : ℕ} (h : 2 * k = 2 * a + n * (n - 1)) :
    k = a + n * (n - 1) / 2 := by obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n; omega

/-- The central graph $C(G)$ has $m + \frac{n(n - 1)}{2}$ edges. -/
theorem card_edgeFinset_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (centralGraph G).edgeFinset.card =
      G.edgeFinset.card + Fintype.card V * (Fintype.card V - 1) / 2 :=
  eq_add_mul_pred_div_two (two_mul_card_edgeFinset_centralGraph G)

/-- Whenever `V` is nonempty, `centralGraph G` is connected. -/
theorem connected_centralGraph_of_nonempty {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    (centralGraph G).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hreachV : ∀ v : V, (centralGraph G).Reachable (.inl v₀) (.inl v) := fun v ↦ by
    by_cases hv : v₀ = v
    · subst hv; exact SimpleGraph.Reachable.rfl
    · by_cases hadj : G.Adj v₀ v
      · let e : G.edgeSet := ⟨s(v₀, v), G.mem_edgeSet.mpr hadj⟩
        exact (SimpleGraph.Adj.reachable (G := centralGraph G) (v := .inr e) (by simp [e])).trans
          (SimpleGraph.Adj.reachable (by simp [e]))
      · exact SimpleGraph.Adj.reachable ⟨hv, hadj⟩
  refine ⟨.inl v₀, fun x ↦ ?_⟩; rcases x with v | ⟨e, he⟩
  · exact hreachV v
  · induction e using Sym2.ind with | _ u w =>
      exact (hreachV u).trans (SimpleGraph.Adj.reachable (by simp))

/-- When `2 ≤ Fintype.card V`, `centralGraph G` is connected. -/
theorem connected_centralGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : (centralGraph G).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact connected_centralGraph_of_nonempty G

/-- Block decomposition of the adjacency matrix of `centralGraph G`:
$A(C(G)) = \begin{pmatrix} A(\overline{G}) & I(G) \\ I(G)^T & 0 \end{pmatrix}$. -/
theorem adjMatrix_centralGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (centralGraph G).adjMatrix ℝ =
      Matrix.fromBlocks (Gᶜ.adjMatrix ℝ) (edgeIncMatrix G) (edgeIncMatrix G)ᵀ 0 := by
  ext (_ | _) (_ | _) <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]

/-- Block decomposition of the degree matrix of `centralGraph G`:
$D(C(G)) = \begin{pmatrix} (n - 1) I_n & 0 \\ 0 & 2 I_m \end{pmatrix}$. -/
theorem degMatrix_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (centralGraph G).degMatrix ℝ =
      Matrix.fromBlocks (((Fintype.card V : ℝ) - 1) • 1) 0 0 ((2 : ℝ) • 1) := by
  ext (u | e) (v | f)
  · by_cases huv : u = v
    · subst huv; simp [SimpleGraph.degMatrix, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u⟩)]
    · simp [SimpleGraph.degMatrix, huv]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases hef : e = f <;> simp [SimpleGraph.degMatrix, hef]

private lemma normLapMatrix_eq_of_degree_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (d : W → ℝ)
    (hd_pos : ∀ w, 0 < d w) (hdeg : ∀ w, (H.degree w : ℝ) = d w) :
    H.normLapMatrix = Matrix.of fun u v ↦
      if u = v then 1 else -(Real.sqrt (d u * d v))⁻¹ * H.adjMatrix ℝ u v := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hne : H.degree u ≠ 0 := fun h0 ↦ by
      have h1 := hd_pos u; rw [← hdeg u, h0, Nat.cast_zero] at h1; exact lt_irrefl 0 h1
    simp [hne]
  · simp only [Matrix.of_apply, huv, ↓reduceIte]
    by_cases hadj : H.Adj u v
    · rw [H.normLapMatrix_apply_of_adj hadj, hdeg u, hdeg v]
      simp [SimpleGraph.adjMatrix_apply, hadj]
    · rw [H.normLapMatrix_apply_of_ne_not_adj huv hadj]; simp [SimpleGraph.adjMatrix_apply, hadj]

private lemma normLap_diag_block {W : Type*} [DecidableEq W] (A : Matrix W W ℝ)
    (hdiag : ∀ w, A w w = 0) {c : ℝ} (hc : 0 ≤ c) (u v : W) :
    (if u = v then (1 : ℝ) else -(Real.sqrt (c * c))⁻¹ * A u v) = (1 - c⁻¹ • A) u v := by
  by_cases huv : u = v
  · subst huv; simp [hdiag]
  · simp [huv, Real.sqrt_mul_self hc]

private lemma fromBlocks_normLap_three {V₁ E₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype E₁] [DecidableEq E₁] [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph ((V₁ ⊕ E₁) ⊕ V₂)) [DecidableRel H.Adj]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ E₁ ℝ) (B₁ : Matrix V₁ V₂ ℝ) (B₂ : Matrix E₁ V₂ ℝ)
    (A₂₂ : Matrix V₂ V₂ ℝ) (hA : H.adjMatrix ℝ = Matrix.fromBlocks
      (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ 0) (Matrix.fromRows B₁ B₂) (Matrix.fromCols B₁ᵀ B₂ᵀ) A₂₂)
    (hA₁₁ : ∀ u, A₁₁ u u = 0) (hA₂₂ : ∀ u, A₂₂ u u = 0)
    {d₁ d₂ d₃ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hdeg : ∀ w, (H.degree w : ℝ) =
      Sum.elim (Sum.elim (fun _ ↦ d₁) (fun _ ↦ d₂)) (fun _ ↦ d₃) w) :
    H.normLapMatrix = Matrix.fromBlocks
      (Matrix.fromBlocks (1 - d₁⁻¹ • A₁₁) (-(Real.sqrt (d₁ * d₂))⁻¹ • A₁₂)
        (-(Real.sqrt (d₁ * d₂))⁻¹ • A₁₂ᵀ) 1)
      (Matrix.fromRows (-(Real.sqrt (d₁ * d₃))⁻¹ • B₁) (-(Real.sqrt (d₂ * d₃))⁻¹ • B₂))
      (Matrix.fromCols (-(Real.sqrt (d₁ * d₃))⁻¹ • B₁ᵀ) (-(Real.sqrt (d₂ * d₃))⁻¹ • B₂ᵀ))
      (1 - d₃⁻¹ • A₂₂) := by
  let d : (V₁ ⊕ E₁) ⊕ V₂ → ℝ := Sum.elim (Sum.elim (fun _ ↦ d₁) (fun _ ↦ d₂)) (fun _ ↦ d₃)
  have hd_pos : ∀ w, 0 < d w := by rintro ((_ | _) | _) <;> assumption
  rw [normLapMatrix_eq_of_degree_eq H d hd_pos hdeg, hA]
  ext ((u₁ | e₁) | u₂) ((v₁ | f₁) | v₂)
  · simpa [d] using normLap_diag_block A₁₁ hA₁₁ hd₁.le u₁ v₁
  · simp [d]
  · simp [d]
  · simp only [Matrix.of_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, d, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
      smul_eq_mul, neg_mul]; rw [mul_comm d₂ d₁]
  · by_cases hef : e₁ = f₁ <;> simp [d, hef]
  · simp [d]
  · simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte, d, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₂₁, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul,
      neg_mul]; rw [mul_comm d₃ d₁]
  · simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte, d, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₂₁, Matrix.fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul,
      neg_mul]; rw [mul_comm d₃ d₂]
  · simpa [d] using normLap_diag_block A₂₂ hA₂₂ hd₃.le u₂ v₂

/-- Block decomposition of the normalized Laplacian matrix of `centralGraph G` when
`2 ≤ Fintype.card V`. -/
theorem normLapMatrix_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    (centralGraph G).normLapMatrix =
      Matrix.fromBlocks
        (1 - ((Fintype.card V : ℝ) - 1)⁻¹ • Gᶜ.adjMatrix ℝ)
        (-(Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)))⁻¹ • edgeIncMatrix G)
        (-(Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)))⁻¹ • (edgeIncMatrix G)ᵀ)
        1 := by
  let d : V ⊕ G.edgeSet → ℝ := Sum.elim (fun _ ↦ (Fintype.card V : ℝ) - 1) (fun _ ↦ 2)
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hd_pos : ∀ w, 0 < d w := by rintro (_ | _) <;> dsimp [d] <;> linarith
  have hdeg : ∀ w, ((centralGraph G).degree w : ℝ) = d w := by
    rintro (_ | _); exacts [by simp [d, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)], by simp [d]]
  rw [normLapMatrix_eq_of_degree_eq (centralGraph G) d hd_pos hdeg, adjMatrix_centralGraph]
  ext (u | e) (v | f)
  · simp only [Matrix.of_apply, Sum.inl.injEq, d, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
    exact normLap_diag_block (Gᶜ.adjMatrix ℝ) (by simp [SimpleGraph.adjMatrix_apply])
      (by linarith) u v
  · simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte, d, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, neg_mul]
    rw [mul_comm ((Fintype.card V : ℝ) - 1) 2]
  · simp [d]
  · by_cases hef : e = f <;> simp [d, hef]

end CentralGraph

/-! ### 3. The Central Vertex Join $G_1 \dot{\vee} G_2$ -/

section CentralVertexJoin

/-- The central vertex join $G_1 \dot{\vee} G_2$ of two simple graphs $G_1$ and $G_2$, on vertex
type $(V_1 \oplus G_1.\mathrm{edgeSet}) \oplus V_2$, obtained from the disjoint union of
`centralGraph G₁` and `G₂` by joining every original vertex in `V₁` to every vertex in `V₂`. -/
def centralVertexJoin {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) where
  Adj := Sum.elim
    (fun a ↦ Sum.elim
      (fun b ↦ (centralGraph G₁).Adj a b)
      (fun _ ↦ Sum.elim (fun _ ↦ True) (fun _ ↦ False) a))
    (fun u₂ ↦ Sum.elim
      (Sum.elim (fun _ ↦ True) (fun _ ↦ False))
      (fun v₂ ↦ G₂.Adj u₂ v₂))
  symm := ⟨by
    rintro ((_ | _) | _) ((_ | _) | _) h
    exacts [(centralGraph G₁).symm.symm _ _ h, (centralGraph G₁).symm.symm _ _ h, h,
      (centralGraph G₁).symm.symm _ _ h, h, h, h, h, G₂.symm.symm _ _ h]⟩
  loopless := ⟨by rintro (a | u₂) h; exacts [(centralGraph G₁).loopless.irrefl a h,
    G₂.loopless.irrefl u₂ h]⟩

/-- Definitional expansion of `centralVertexJoin`. -/
theorem centralVertexJoin_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    centralVertexJoin G₁ G₂ =
      { Adj := Sum.elim
          (fun a ↦ Sum.elim
            (fun b ↦ (centralGraph G₁).Adj a b)
            (fun _ ↦ Sum.elim (fun _ ↦ True) (fun _ ↦ False) a))
          (fun u₂ ↦ Sum.elim
            (Sum.elim (fun _ ↦ True) (fun _ ↦ False))
            (fun v₂ ↦ G₂.Adj u₂ v₂))
        symm := (centralVertexJoin G₁ G₂).symm
        loopless := (centralVertexJoin G₁ G₂).loopless } := rfl

@[simp, grind =]
theorem centralVertexJoin_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : V₁ ⊕ G₁.edgeSet) :
    (centralVertexJoin G₁ G₂).Adj (.inl a) (.inl b) ↔ (centralGraph G₁).Adj a b := Iff.rfl

@[simp, grind .]
theorem centralVertexJoin_adj_inl_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    (centralVertexJoin G₁ G₂).Adj (.inl (.inl v₁)) (.inr v₂) := trivial

@[simp, grind .]
theorem centralVertexJoin_adj_inr_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (v₁ : V₁) :
    (centralVertexJoin G₁ G₂).Adj (.inr v₂) (.inl (.inl v₁)) := trivial

@[simp, grind .]
theorem centralVertexJoin_adj_inl_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (e : G₁.edgeSet) (v₂ : V₂) :
    ¬ (centralVertexJoin G₁ G₂).Adj (.inl (.inr e)) (.inr v₂) := not_false

@[simp, grind .]
theorem centralVertexJoin_adj_inr_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (e : G₁.edgeSet) :
    ¬ (centralVertexJoin G₁ G₂).Adj (.inr v₂) (.inl (.inr e)) := not_false

@[simp, grind =]
theorem centralVertexJoin_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₂ v₂ : V₂) :
    (centralVertexJoin G₁ G₂).Adj (.inr u₂) (.inr v₂) ↔ G₂.Adj u₂ v₂ := Iff.rfl

instance instDecidableRelCentralVertexJoinAdj {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (centralVertexJoin G₁ G₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((centralGraph G₁).Adj a b))
  | .inl (.inl _), .inr _ => isTrue trivial
  | .inl (.inr _), .inr _ => isFalse not_false
  | .inr _, .inl (.inl _) => isTrue trivial
  | .inr _, .inl (.inr _) => isFalse not_false
  | .inr u₂, .inr v₂ => inferInstanceAs (Decidable (G₂.Adj u₂ v₂))

/-- The central vertex join $G_1 \dot{\vee} G_2$ has $m_1 + n_1 + n_2$ vertices. -/
theorem card_verts_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] :
    Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) =
      G₁.edgeFinset.card + Fintype.card V₁ + Fintype.card V₂ := by
  let _ := G₂; rw [Fintype.card_sum, card_verts_centralGraph]

/-- Every original vertex `v₁ : V₁` has degree `|V₁| + |V₂| - 1` in `centralVertexJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralVertexJoin_inl_inl {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₁ : V₁) :
    (centralVertexJoin G₁ G₂).degree (.inl (.inl v₁)) =
      Fintype.card V₁ + Fintype.card V₂ - 1 := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralVertexJoin G₁ G₂).Adj (.inl (.inl v₁)) (.inl a)} =
      (centralGraph G₁).degree (.inl v₁) := by
    rw [← (centralGraph G₁).card_neighborFinset_eq_degree (.inl v₁),
      SimpleGraph.neighborFinset_eq_filter]; rfl
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v₁⟩
  rw [hleft, degree_centralGraph_inl]; simp; omega

/-- Every subdivision vertex `e : G₁.edgeSet` has degree `2` in `centralVertexJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralVertexJoin_inl_inr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁.edgeSet) :
    (centralVertexJoin G₁ G₂).degree (.inl (.inr e)) = 2 := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralVertexJoin G₁ G₂).Adj (.inl (.inr e)) (.inl a)} =
      (centralGraph G₁).degree (.inr e) := by
    rw [← (centralGraph G₁).card_neighborFinset_eq_degree (.inr e),
      SimpleGraph.neighborFinset_eq_filter]; rfl
  rw [hleft, degree_centralGraph_inr]; simp

/-- Every vertex `v₂ : V₂` has degree `G₂.degree v₂ + |V₁|` in `centralVertexJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralVertexJoin_inr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₂ : V₂) :
    (centralVertexJoin G₁ G₂).degree (.inr v₂) = G₂.degree v₂ + Fintype.card V₁ := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralVertexJoin G₁ G₂).Adj (.inr v₂) (.inl a)} =
      Fintype.card V₁ := by
    have heq : ({a : V₁ ⊕ G₁.edgeSet | (centralVertexJoin G₁ G₂).Adj (.inr v₂) (.inl a)} :
        Finset (V₁ ⊕ G₁.edgeSet)) = (univ : Finset V₁).map Function.Embedding.inl := by
      ext (_ | _) <;> simp
    rw [heq, card_map, card_univ]
  have hright : #{u₂ : V₂ | (centralVertexJoin G₁ G₂).Adj (.inr v₂) (.inr u₂)} =
      G₂.degree v₂ := by
    rw [← G₂.card_neighborFinset_eq_degree v₂, SimpleGraph.neighborFinset_eq_filter]; rfl
  rw [hleft, hright, add_comm]

/-- When `G₂` is `r₂`-regular, every vertex `v₂ : V₂` has degree `r₂ + |V₁|` in
`centralVertexJoin G₁ G₂`. -/
theorem degree_centralVertexJoin_inr_of_isRegularOfDegree {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (v₂ : V₂) :
    (centralVertexJoin G₁ G₂).degree (.inr v₂) = r₂ + Fintype.card V₁ := by
  rw [degree_centralVertexJoin_inr, hG₂.degree_eq v₂]

/-- Twice the number of edges of `centralVertexJoin G₁ G₂` equals
`2 m₁ + 2 m₂ + 2 n₁ n₂ + n₁ (n₁ - 1)`. -/
theorem two_mul_card_edgeFinset_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    2 * (centralVertexJoin G₁ G₂).edgeFinset.card =
      2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
        2 * (Fintype.card V₁ * Fintype.card V₂) +
        Fintype.card V₁ * (Fintype.card V₁ - 1) := by
  rw [← (centralVertexJoin G₁ G₂).sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [degree_centralVertexJoin_inl_inl, degree_centralVertexJoin_inl_inr,
    degree_centralVertexJoin_inr, sum_add_distrib, G₂.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, smul_eq_mul, G₁.card_edgeSet]
  rcases Nat.eq_zero_or_pos (Fintype.card V₁) with h0 | hpos
  · simp [h0]; ring
  · rw [show Fintype.card V₁ + Fintype.card V₂ - 1 = (Fintype.card V₁ - 1) + Fintype.card V₂ by
      omega, Nat.left_distrib]; ring

/-- The central vertex join $G_1 \dot{\vee} G_2$ has
$m_1 + m_2 + n_1 n_2 + \frac{n_1 (n_1 - 1)}{2}$ edges. -/
theorem card_edgeFinset_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (centralVertexJoin G₁ G₂).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card +
        Fintype.card V₁ * Fintype.card V₂ +
        Fintype.card V₁ * (Fintype.card V₁ - 1) / 2 := by
  have h := two_mul_card_edgeFinset_centralVertexJoin G₁ G₂
  exact eq_add_mul_pred_div_two (by linarith)

/-- Whenever both `V₁` and `V₂` are nonempty, `centralVertexJoin G₁ G₂` is connected. -/
theorem connected_centralVertexJoin {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (centralVertexJoin G₁ G₂).Connected := by
  obtain ⟨v₁₀⟩ := ‹Nonempty V₁›; obtain ⟨v₂₀⟩ := ‹Nonempty V₂›
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hV₁ : ∀ v₁ : V₁,
      (centralVertexJoin G₁ G₂).Reachable (.inl (.inl v₁₀)) (.inl (.inl v₁)) := fun v₁ ↦
    (SimpleGraph.Adj.reachable (centralVertexJoin_adj_inl_inl_inr G₁ G₂ v₁₀ v₂₀)).trans
      (SimpleGraph.Adj.reachable (centralVertexJoin_adj_inr_inl_inl G₁ G₂ v₂₀ v₁))
  refine ⟨.inl (.inl v₁₀), fun x ↦ ?_⟩; rcases x with (v₁ | ⟨e, he⟩) | v₂
  · exact hV₁ v₁
  · induction e using Sym2.ind with | _ u₁ w₁ =>
      exact (hV₁ u₁).trans (SimpleGraph.Adj.reachable (by simp))
  · exact SimpleGraph.Adj.reachable (centralVertexJoin_adj_inl_inl_inr G₁ G₂ v₁₀ v₂)

/-- Nested `Matrix.fromBlocks` decomposition of the adjacency matrix of
`centralVertexJoin G₁ G₂`. -/
theorem adjMatrix_centralVertexJoin {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (centralVertexJoin G₁ G₂).adjMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (G₁ᶜ.adjMatrix ℝ) (edgeIncMatrix G₁) (edgeIncMatrix G₁)ᵀ 0)
        (Matrix.fromRows (Matrix.of fun _ _ ↦ 1) 0)
        (Matrix.fromCols (Matrix.of fun _ _ ↦ 1) 0)
        (G₂.adjMatrix ℝ) := by
  ext ((_ | _) | _) ((_ | _) | _) <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]

/-- Nested `Matrix.fromBlocks` decomposition of the degree matrix of `centralVertexJoin G₁ G₂`
when `G₂` is `r₂`-regular. -/
theorem degMatrix_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoin G₁ G₂).degMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) • 1) 0 0 ((2 : ℝ) • 1))
        0 0 (((r₂ + Fintype.card V₁ : ℝ)) • 1) := by
  ext ((u₁ | e₁) | u₂) ((v₁ | f₁) | v₂)
  · by_cases huv : u₁ = v₁
    · subst huv
      have hpos : 1 ≤ Fintype.card V₁ + Fintype.card V₂ := by
        have := Fintype.card_pos_iff.mpr ⟨u₁⟩; omega
      simp [SimpleGraph.degMatrix, Nat.cast_sub hpos, Nat.cast_add]
    · simp [SimpleGraph.degMatrix, huv]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases hef : e₁ = f₁ <;> simp [SimpleGraph.degMatrix, hef]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases huv : u₂ = v₂ <;> simp [SimpleGraph.degMatrix, huv, hG₂.degree_eq]

/-- Nested `Matrix.fromBlocks` decomposition of the normalized Laplacian matrix of
`centralVertexJoin G₁ G₂` for any `r₂`-regular graph `G₂` (including `r₂ = 0`) when
`1 ≤ Fintype.card V₁` and `2 ≤ Fintype.card V₁ + Fintype.card V₂`. -/
theorem normLapMatrix_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 1 ≤ Fintype.card V₁) (hV₁₂ : 2 ≤ Fintype.card V₁ + Fintype.card V₂) :
    (centralVertexJoin G₁ G₂).normLapMatrix =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (1 - ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)⁻¹ • G₁ᶜ.adjMatrix ℝ)
          (-(Real.sqrt (2 * ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)))⁻¹ •
            edgeIncMatrix G₁)
          (-(Real.sqrt (2 * ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)))⁻¹ •
            (edgeIncMatrix G₁)ᵀ)
          1)
        (Matrix.fromRows
          (-(Real.sqrt (((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) *
            (Fintype.card V₁ + r₂)))⁻¹ • Matrix.of fun _ _ ↦ 1) 0)
        (Matrix.fromCols
          (-(Real.sqrt (((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) *
            (Fintype.card V₁ + r₂)))⁻¹ • Matrix.of fun _ _ ↦ 1) 0)
        (1 - ((Fintype.card V₁ + r₂ : ℝ))⁻¹ • G₂.adjMatrix ℝ) := by
  have hn₁ : (1 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast hV₁
  have hn₁₂ : (2 : ℝ) ≤ (Fintype.card V₁ : ℝ) + Fintype.card V₂ := by exact_mod_cast hV₁₂
  have hr₂_nn : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have h := fromBlocks_normLap_three (centralVertexJoin G₁ G₂) (G₁ᶜ.adjMatrix ℝ) (edgeIncMatrix G₁)
    (Matrix.of fun _ _ ↦ 1) 0 (G₂.adjMatrix ℝ)
    (adjMatrix_centralVertexJoin G₁ G₂)
    (by simp [SimpleGraph.adjMatrix_apply]) (by simp [SimpleGraph.adjMatrix_apply])
    (d₁ := (Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) (d₂ := 2) (d₃ := Fintype.card V₁ + r₂)
    (by linarith) (by linarith) (by linarith) (by
      rintro ((_ | _) | _)
      · simp only [degree_centralVertexJoin_inl_inl, Sum.elim_inl]
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V₁ + Fintype.card V₂), Nat.cast_add,
          Nat.cast_one]
      · simp
      · simp [degree_centralVertexJoin_inr_of_isRegularOfDegree G₁ hG₂, add_comm])
  have htr : (Matrix.of fun (_ : V₁) (_ : V₂) ↦ (1 : ℝ))ᵀ = Matrix.of fun _ _ ↦ 1 := rfl
  rw [htr, Matrix.transpose_zero, smul_zero, smul_zero,
    mul_comm ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) 2] at h
  exact h

private lemma normLapMatrix_hadamard_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 0 < r)
    {s : ℝ} (hs : 0 ≤ s) :
    G.normLapMatrix ⊙ (((r : ℝ) / ((r : ℝ) + s)) • Matrix.of (fun _ _ ↦ 1) +
        (s / ((r : ℝ) + s)) • 1) =
      1 - (s + (r : ℝ))⁻¹ • G.adjMatrix ℝ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum_ne : (r : ℝ) + s ≠ 0 := by linarith
  rw [normLapMatrix_eq_of_isRegularOfDegree hG hr]; ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, smul_eq_mul, mul_zero,
      sub_zero, Matrix.add_apply, Matrix.of_apply, mul_one, one_mul]
    field_simp [hsum_ne]
  · simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.one_apply_ne huv, zero_sub,
      Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.of_apply, mul_one, mul_zero, add_zero]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, mul_one]; field_simp [hr_pos.ne', hsum_ne]; ring
    · simp [hadj]

/-- Hadamard product representation of the `(V₂, V₂)` normalized Laplacian block of
`centralVertexJoin G₁ G₂` when `G₂` is `r₂`-regular with `0 < r₂`:
$\mathcal{L}(G_2) \odot \left(\frac{r_2}{r_2 + n_1} J + \frac{n_1}{r_2 + n_1} I\right) =
I - (n_1 + r_2)^{-1} A(G_2)$. -/
theorem normLapMatrix_hadamard_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂) (hr₂ : 0 < r₂) :
    G₂.normLapMatrix ⊙
        (((r₂ : ℝ) / (r₂ + Fintype.card V₁)) • Matrix.of (fun _ _ ↦ 1) +
          ((Fintype.card V₁ : ℝ) / (r₂ + Fintype.card V₁)) • 1) =
      1 - ((Fintype.card V₁ + r₂ : ℝ))⁻¹ • G₂.adjMatrix ℝ := by
  let _ := G₁; exact normLapMatrix_hadamard_aux hG₂ hr₂ (Nat.cast_nonneg _)

/-- Hadamard-product form of `normLapMatrix_centralVertexJoin` when `0 < r₂`. -/
theorem normLapMatrix_centralVertexJoin_hadamard {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 1 ≤ Fintype.card V₁) (hV₁₂ : 2 ≤ Fintype.card V₁ + Fintype.card V₂) (hr₂ : 0 < r₂) :
    (centralVertexJoin G₁ G₂).normLapMatrix =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (1 - ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)⁻¹ • G₁ᶜ.adjMatrix ℝ)
          (-(Real.sqrt (2 * ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)))⁻¹ •
            edgeIncMatrix G₁)
          (-(Real.sqrt (2 * ((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1)))⁻¹ •
            (edgeIncMatrix G₁)ᵀ)
          1)
        (Matrix.fromRows
          (-(Real.sqrt (((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) *
            (Fintype.card V₁ + r₂)))⁻¹ • Matrix.of fun _ _ ↦ 1) 0)
        (Matrix.fromCols
          (-(Real.sqrt (((Fintype.card V₁ + Fintype.card V₂ : ℝ) - 1) *
            (Fintype.card V₁ + r₂)))⁻¹ • Matrix.of fun _ _ ↦ 1) 0)
        (G₂.normLapMatrix ⊙
          (((r₂ : ℝ) / (r₂ + Fintype.card V₁)) • Matrix.of (fun _ _ ↦ 1) +
            ((Fintype.card V₁ : ℝ) / (r₂ + Fintype.card V₁)) • 1)) := by
  rw [normLapMatrix_centralVertexJoin G₁ hG₂ hV₁ hV₁₂,
    normLapMatrix_hadamard_centralVertexJoin G₁ hG₂ hr₂]

end CentralVertexJoin

/-! ### 4. The Central Edge Join $G_1 \veebar G_2$ -/

section CentralEdgeJoin

/-- The central edge join $G_1 \veebar G_2$ of two simple graphs $G_1$ and $G_2$, on vertex type
$(V_1 \oplus G_1.\mathrm{edgeSet}) \oplus V_2$, obtained from the disjoint union of
`centralGraph G₁` and `G₂` by joining every subdivision vertex in `G₁.edgeSet` to every vertex
in `V₂`. -/
def centralEdgeJoin {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) where
  Adj := Sum.elim
    (fun a ↦ Sum.elim
      (fun b ↦ (centralGraph G₁).Adj a b)
      (fun _ ↦ Sum.elim (fun _ ↦ False) (fun _ ↦ True) a))
    (fun u₂ ↦ Sum.elim
      (Sum.elim (fun _ ↦ False) (fun _ ↦ True))
      (fun v₂ ↦ G₂.Adj u₂ v₂))
  symm := ⟨by
    rintro ((_ | _) | _) ((_ | _) | _) h
    exacts [(centralGraph G₁).symm.symm _ _ h, (centralGraph G₁).symm.symm _ _ h, h,
      (centralGraph G₁).symm.symm _ _ h, h, h, h, h, G₂.symm.symm _ _ h]⟩
  loopless := ⟨by rintro (a | u₂) h; exacts [(centralGraph G₁).loopless.irrefl a h,
    G₂.loopless.irrefl u₂ h]⟩

/-- Definitional expansion of `centralEdgeJoin`. -/
theorem centralEdgeJoin_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    centralEdgeJoin G₁ G₂ =
      { Adj := Sum.elim
          (fun a ↦ Sum.elim
            (fun b ↦ (centralGraph G₁).Adj a b)
            (fun _ ↦ Sum.elim (fun _ ↦ False) (fun _ ↦ True) a))
          (fun u₂ ↦ Sum.elim
            (Sum.elim (fun _ ↦ False) (fun _ ↦ True))
            (fun v₂ ↦ G₂.Adj u₂ v₂))
        symm := (centralEdgeJoin G₁ G₂).symm
        loopless := (centralEdgeJoin G₁ G₂).loopless } := rfl

@[simp, grind =]
theorem centralEdgeJoin_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : V₁ ⊕ G₁.edgeSet) :
    (centralEdgeJoin G₁ G₂).Adj (.inl a) (.inl b) ↔ (centralGraph G₁).Adj a b := Iff.rfl

@[simp, grind .]
theorem centralEdgeJoin_adj_inl_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    ¬ (centralEdgeJoin G₁ G₂).Adj (.inl (.inl v₁)) (.inr v₂) := not_false

@[simp, grind .]
theorem centralEdgeJoin_adj_inr_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (v₁ : V₁) :
    ¬ (centralEdgeJoin G₁ G₂).Adj (.inr v₂) (.inl (.inl v₁)) := not_false

@[simp, grind .]
theorem centralEdgeJoin_adj_inl_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (e : G₁.edgeSet) (v₂ : V₂) :
    (centralEdgeJoin G₁ G₂).Adj (.inl (.inr e)) (.inr v₂) := trivial

@[simp, grind .]
theorem centralEdgeJoin_adj_inr_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (e : G₁.edgeSet) :
    (centralEdgeJoin G₁ G₂).Adj (.inr v₂) (.inl (.inr e)) := trivial

@[simp, grind =]
theorem centralEdgeJoin_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₂ v₂ : V₂) :
    (centralEdgeJoin G₁ G₂).Adj (.inr u₂) (.inr v₂) ↔ G₂.Adj u₂ v₂ := Iff.rfl

instance instDecidableRelCentralEdgeJoinAdj {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (centralEdgeJoin G₁ G₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((centralGraph G₁).Adj a b))
  | .inl (.inl _), .inr _ => isFalse not_false
  | .inl (.inr _), .inr _ => isTrue trivial
  | .inr _, .inl (.inl _) => isFalse not_false
  | .inr _, .inl (.inr _) => isTrue trivial
  | .inr u₂, .inr v₂ => inferInstanceAs (Decidable (G₂.Adj u₂ v₂))

/-- The central edge join $G_1 \veebar G_2$ has $m_1 + n_1 + n_2$ vertices. -/
theorem card_verts_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] :
    Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) =
      G₁.edgeFinset.card + Fintype.card V₁ + Fintype.card V₂ := by
  let _ := G₂; rw [Fintype.card_sum, card_verts_centralGraph]

/-- Every original vertex `v₁ : V₁` has degree `|V₁| - 1` in `centralEdgeJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralEdgeJoin_inl_inl {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₁ : V₁) :
    (centralEdgeJoin G₁ G₂).degree (.inl (.inl v₁)) = Fintype.card V₁ - 1 := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralEdgeJoin G₁ G₂).Adj (.inl (.inl v₁)) (.inl a)} =
      (centralGraph G₁).degree (.inl v₁) := by
    rw [← (centralGraph G₁).card_neighborFinset_eq_degree (.inl v₁),
      SimpleGraph.neighborFinset_eq_filter]; rfl
  rw [hleft, degree_centralGraph_inl]; simp

/-- Every subdivision vertex `e : G₁.edgeSet` has degree `|V₂| + 2` in `centralEdgeJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralEdgeJoin_inl_inr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁.edgeSet) :
    (centralEdgeJoin G₁ G₂).degree (.inl (.inr e)) = Fintype.card V₂ + 2 := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralEdgeJoin G₁ G₂).Adj (.inl (.inr e)) (.inl a)} =
      (centralGraph G₁).degree (.inr e) := by
    rw [← (centralGraph G₁).card_neighborFinset_eq_degree (.inr e),
      SimpleGraph.neighborFinset_eq_filter]; rfl
  rw [hleft, degree_centralGraph_inr]; simp [add_comm]

/-- Every vertex `v₂ : V₂` has degree `G₂.degree v₂ + G₁.edgeFinset.card` in
`centralEdgeJoin G₁ G₂`. -/
@[simp, grind =]
theorem degree_centralEdgeJoin_inr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₂ : V₂) :
    (centralEdgeJoin G₁ G₂).degree (.inr v₂) = G₂.degree v₂ + G₁.edgeFinset.card := by
  rw [degree_eq_card_filter_sum]
  have hleft : #{a : V₁ ⊕ G₁.edgeSet | (centralEdgeJoin G₁ G₂).Adj (.inr v₂) (.inl a)} =
      G₁.edgeFinset.card := by
    have heq : ({a : V₁ ⊕ G₁.edgeSet | (centralEdgeJoin G₁ G₂).Adj (.inr v₂) (.inl a)} :
        Finset (V₁ ⊕ G₁.edgeSet)) = (univ : Finset G₁.edgeSet).map Function.Embedding.inr := by
      ext (_ | _) <;> simp
    rw [heq, card_map, card_univ, G₁.card_edgeSet]
  have hright : #{u₂ : V₂ | (centralEdgeJoin G₁ G₂).Adj (.inr v₂) (.inr u₂)} =
      G₂.degree v₂ := by
    rw [← G₂.card_neighborFinset_eq_degree v₂, SimpleGraph.neighborFinset_eq_filter]; rfl
  rw [hleft, hright, add_comm]

/-- When `G₂` is `r₂`-regular, every vertex `v₂ : V₂` has degree `r₂ + G₁.edgeFinset.card` in
`centralEdgeJoin G₁ G₂`. -/
theorem degree_centralEdgeJoin_inr_of_isRegularOfDegree {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (v₂ : V₂) :
    (centralEdgeJoin G₁ G₂).degree (.inr v₂) = r₂ + G₁.edgeFinset.card := by
  rw [degree_centralEdgeJoin_inr, hG₂.degree_eq v₂]

/-- Twice the number of edges of `centralEdgeJoin G₁ G₂` equals
`2 m₁ + 2 m₂ + 2 m₁ n₂ + n₁ (n₁ - 1)`. -/
theorem two_mul_card_edgeFinset_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    2 * (centralEdgeJoin G₁ G₂).edgeFinset.card =
      2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
        2 * (G₁.edgeFinset.card * Fintype.card V₂) +
        Fintype.card V₁ * (Fintype.card V₁ - 1) := by
  rw [← (centralEdgeJoin G₁ G₂).sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inl_inr,
    degree_centralEdgeJoin_inr, sum_add_distrib, G₂.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, smul_eq_mul, G₁.card_edgeSet]; ring

/-- The central edge join $G_1 \veebar G_2$ has
$m_1 + m_2 + m_1 n_2 + \frac{n_1 (n_1 - 1)}{2}$ edges. -/
theorem card_edgeFinset_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (centralEdgeJoin G₁ G₂).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card +
        G₁.edgeFinset.card * Fintype.card V₂ +
        Fintype.card V₁ * (Fintype.card V₁ - 1) / 2 := by
  have h := two_mul_card_edgeFinset_centralEdgeJoin G₁ G₂
  exact eq_add_mul_pred_div_two (by linarith)

/-- Whenever `G₁.edgeSet` is nonempty, `centralEdgeJoin G₁ G₂` is connected. -/
theorem connected_centralEdgeJoin_of_nonempty_edgeSet {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Nonempty G₁.edgeSet] :
    (centralEdgeJoin G₁ G₂).Connected := by
  obtain ⟨e₀⟩ := ‹Nonempty G₁.edgeSet›
  have : Nonempty V₁ := by
    rcases e₀ with ⟨e, _⟩; induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  have hC := connected_centralGraph_of_nonempty G₁
  let ι : centralGraph G₁ →g centralEdgeJoin G₁ G₂ := ⟨Sum.inl, fun h ↦ h⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl (.inr e₀), fun x ↦ ?_⟩; rcases x with a | v₂
  · exact (hC (.inr e₀) a).map ι
  · exact SimpleGraph.Adj.reachable (centralEdgeJoin_adj_inl_inr_inr G₁ G₂ e₀ v₂)

/-- When `0 < G₁.edgeFinset.card`, `centralEdgeJoin G₁ G₂` is connected. -/
theorem connected_centralEdgeJoin_of_edgeFinset_pos {V₁ V₂ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hm₁ : 0 < G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).Connected := by
  have : Nonempty G₁.edgeSet := Fintype.card_pos_iff.mp (G₁.card_edgeSet.symm ▸ hm₁)
  exact connected_centralEdgeJoin_of_nonempty_edgeSet G₁ G₂

/-- When `2 ≤ Fintype.card V₁` and either `0 < G₁.edgeFinset.card` or `IsEmpty V₂`,
`centralEdgeJoin G₁ G₂` is connected. -/
theorem connected_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hV₁ : 2 ≤ Fintype.card V₁) (h : 0 < G₁.edgeFinset.card ∨ IsEmpty V₂) :
    (centralEdgeJoin G₁ G₂).Connected := by
  rcases h with hm₁ | hempty
  · exact connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂ hm₁
  · refine (connected_centralGraph G₁ hV₁).map ⟨Sum.inl, fun hadj ↦ hadj⟩ ?_
    rintro (a | v₂); exacts [⟨a, rfl⟩, hempty.elim v₂]

/-- Nested `Matrix.fromBlocks` decomposition of the adjacency matrix of
`centralEdgeJoin G₁ G₂`. -/
theorem adjMatrix_centralEdgeJoin {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (centralEdgeJoin G₁ G₂).adjMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (G₁ᶜ.adjMatrix ℝ) (edgeIncMatrix G₁) (edgeIncMatrix G₁)ᵀ 0)
        (Matrix.fromRows 0 (Matrix.of fun _ _ ↦ 1))
        (Matrix.fromCols 0 (Matrix.of fun _ _ ↦ 1))
        (G₂.adjMatrix ℝ) := by
  ext ((_ | _) | _) ((_ | _) | _) <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]

/-- Nested `Matrix.fromBlocks` decomposition of the degree matrix of `centralEdgeJoin G₁ G₂`
when `G₂` is `r₂`-regular. -/
theorem degMatrix_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralEdgeJoin G₁ G₂).degMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (((Fintype.card V₁ : ℝ) - 1) • 1) 0 0 (((Fintype.card V₂ + 2 : ℝ)) • 1))
        0 0 (((r₂ + G₁.edgeFinset.card : ℝ)) • 1) := by
  ext ((u₁ | e₁) | u₂) ((v₁ | f₁) | v₂)
  · by_cases huv : u₁ = v₁
    · subst huv; simp [SimpleGraph.degMatrix, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u₁⟩)]
    · simp [SimpleGraph.degMatrix, huv]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases hef : e₁ = f₁ <;> simp [SimpleGraph.degMatrix, hef]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases huv : u₂ = v₂ <;> simp [SimpleGraph.degMatrix, huv, hG₂.degree_eq]

/-- Nested `Matrix.fromBlocks` decomposition of the normalized Laplacian matrix of
`centralEdgeJoin G₁ G₂` when `G₂` is `r₂`-regular, `2 ≤ Fintype.card V₁`, and
`0 < r₂ + G₁.edgeFinset.card`. -/
theorem normLapMatrix_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).normLapMatrix =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (1 - ((Fintype.card V₁ : ℝ) - 1)⁻¹ • G₁ᶜ.adjMatrix ℝ)
          (-(Real.sqrt (((Fintype.card V₁ : ℝ) - 1) * (Fintype.card V₂ + 2)))⁻¹ •
            edgeIncMatrix G₁)
          (-(Real.sqrt (((Fintype.card V₁ : ℝ) - 1) * (Fintype.card V₂ + 2)))⁻¹ •
            (edgeIncMatrix G₁)ᵀ)
          1)
        (Matrix.fromRows 0
          (-(Real.sqrt ((Fintype.card V₂ + 2 : ℝ) * (r₂ + G₁.edgeFinset.card)))⁻¹ •
            Matrix.of fun _ _ ↦ 1))
        (Matrix.fromCols 0
          (-(Real.sqrt ((Fintype.card V₂ + 2 : ℝ) * (r₂ + G₁.edgeFinset.card)))⁻¹ •
            Matrix.of fun _ _ ↦ 1))
        (1 - ((r₂ + G₁.edgeFinset.card : ℝ))⁻¹ • G₂.adjMatrix ℝ) := by
  have hn₁ : (2 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast hV₁
  have hn₂ : (0 : ℝ) ≤ Fintype.card V₂ := Nat.cast_nonneg _
  have hmr_pos : (0 : ℝ) < (r₂ : ℝ) + G₁.edgeFinset.card := by exact_mod_cast hmr
  have h := fromBlocks_normLap_three (centralEdgeJoin G₁ G₂) (G₁ᶜ.adjMatrix ℝ) (edgeIncMatrix G₁)
    0 (Matrix.of fun _ _ ↦ 1) (G₂.adjMatrix ℝ)
    (adjMatrix_centralEdgeJoin G₁ G₂)
    (by simp [SimpleGraph.adjMatrix_apply]) (by simp [SimpleGraph.adjMatrix_apply])
    (d₁ := (Fintype.card V₁ : ℝ) - 1) (d₂ := (Fintype.card V₂ : ℝ) + 2)
    (d₃ := (r₂ : ℝ) + G₁.edgeFinset.card)
    (by linarith) (by linarith) hmr_pos (by
      rintro ((_ | _) | _)
      · simp only [degree_centralEdgeJoin_inl_inl, Sum.elim_inl]
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V₁), Nat.cast_one]
      · simp
      · simp [degree_centralEdgeJoin_inr_of_isRegularOfDegree G₁ hG₂])
  have htr : (Matrix.of fun (_ : G₁.edgeSet) (_ : V₂) ↦ (1 : ℝ))ᵀ = Matrix.of fun _ _ ↦ 1 := rfl
  rw [htr, Matrix.transpose_zero, smul_zero, smul_zero] at h
  exact h

/-- Hadamard product representation of the `(V₂, V₂)` normalized Laplacian block of
`centralEdgeJoin G₁ G₂` when `G₂` is `r₂`-regular with `0 < r₂`:
$\mathcal{L}(G_2) \odot \left(\frac{r_2}{r_2 + m_1} J + \frac{m_1}{r_2 + m_1} I\right) =
I - (r_2 + m_1)^{-1} A(G_2)$. -/
theorem normLapMatrix_hadamard_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (hr₂ : 0 < r₂) :
    G₂.normLapMatrix ⊙
        (((r₂ : ℝ) / (r₂ + G₁.edgeFinset.card)) • Matrix.of (fun _ _ ↦ 1) +
          ((G₁.edgeFinset.card : ℝ) / (r₂ + G₁.edgeFinset.card)) • 1) =
      1 - ((r₂ + G₁.edgeFinset.card : ℝ))⁻¹ • G₂.adjMatrix ℝ := by
  simpa [add_comm] using normLapMatrix_hadamard_aux hG₂ hr₂ (Nat.cast_nonneg G₁.edgeFinset.card)

/-- Hadamard-product form of `normLapMatrix_centralEdgeJoin` when `0 < r₂`. -/
theorem normLapMatrix_centralEdgeJoin_hadamard {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) (hr₂ : 0 < r₂) :
    (centralEdgeJoin G₁ G₂).normLapMatrix =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (1 - ((Fintype.card V₁ : ℝ) - 1)⁻¹ • G₁ᶜ.adjMatrix ℝ)
          (-(Real.sqrt (((Fintype.card V₁ : ℝ) - 1) * (Fintype.card V₂ + 2)))⁻¹ •
            edgeIncMatrix G₁)
          (-(Real.sqrt (((Fintype.card V₁ : ℝ) - 1) * (Fintype.card V₂ + 2)))⁻¹ •
            (edgeIncMatrix G₁)ᵀ)
          1)
        (Matrix.fromRows 0
          (-(Real.sqrt ((Fintype.card V₂ + 2 : ℝ) * (r₂ + G₁.edgeFinset.card)))⁻¹ •
            Matrix.of fun _ _ ↦ 1))
        (Matrix.fromCols 0
          (-(Real.sqrt ((Fintype.card V₂ + 2 : ℝ) * (r₂ + G₁.edgeFinset.card)))⁻¹ •
            Matrix.of fun _ _ ↦ 1))
        (G₂.normLapMatrix ⊙
          (((r₂ : ℝ) / (r₂ + G₁.edgeFinset.card)) • Matrix.of (fun _ _ ↦ 1) +
            ((G₁.edgeFinset.card : ℝ) / (r₂ + G₁.edgeFinset.card)) • 1)) := by
  rw [normLapMatrix_centralEdgeJoin G₁ hG₂ hV₁ (by omega),
    normLapMatrix_hadamard_centralEdgeJoin G₁ hG₂ hr₂]

end CentralEdgeJoin

/-! ### 5. Concrete Benchmark Examples -/

section Benchmarks

/-- The central graph of $K_2$ (`⊤ : SimpleGraph (Fin 2)`) has `3` vertices. -/
theorem card_verts_centralGraph_top_fin_two :
    Fintype.card (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) = 3 := by
  rw [card_verts_centralGraph, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; norm_num

/-- The central graph of $K_2$ (`⊤ : SimpleGraph (Fin 2)`) has `2` edges (forming the path $P_3$).
-/
theorem card_edgeFinset_centralGraph_top_fin_two :
    (centralGraph (⊤ : SimpleGraph (Fin 2))).edgeFinset.card = 2 := by
  rw [card_edgeFinset_centralGraph, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; norm_num

/-- The central vertex join $K_2 \dot{\vee} K_1$ is `2`-regular (isomorphic to the 4-cycle $C_4$).
-/
theorem isRegularOfDegree_centralVertexJoin_top_fin_two_bot_fin_one :
    (centralVertexJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1))).IsRegularOfDegree 2 :=
  by rintro ((_ | _) | _) <;> simp

/-- The central vertex join $K_3 \dot{\vee} K_2$ is non-regular (original vertices have degree `4`
whereas subdivision vertices have degree `2`). -/
theorem not_isRegularOfDegree_centralVertexJoin_top_fin_three_top_fin_two (d : ℕ) :
    ¬ (centralVertexJoin (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree
      d := by
  intro hreg
  have h₁ := hreg (.inl (.inl 0)); have h₂ := hreg (.inl (.inr ⟨s(0, 1), by decide⟩))
  simp only [degree_centralVertexJoin_inl_inl, degree_centralVertexJoin_inl_inr,
    Fintype.card_fin] at h₁ h₂; omega

/-- The central edge join $K_3 \veebar K_2$ is non-regular (original vertices have degree `2`
whereas subdivision vertices have degree `4`). -/
theorem not_isRegularOfDegree_centralEdgeJoin_top_fin_three_top_fin_two (d : ℕ) :
    ¬ (centralEdgeJoin (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree
      d := by
  intro hreg
  have h₁ := hreg (.inl (.inl 0)); have h₂ := hreg (.inl (.inr ⟨s(0, 1), by decide⟩))
  simp only [degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inl_inr,
    Fintype.card_fin] at h₁ h₂; omega

end Benchmarks

end Papers.arxiv_2105_05368
