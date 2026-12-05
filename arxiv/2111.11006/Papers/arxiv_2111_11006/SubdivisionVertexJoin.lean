module

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import Papers.arxiv_2111_11006.Products

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Topological Indices of the Subdivision-Vertex Join Graph

This module formalizes under standard Lean axioms the exact formulas and path–cycle evaluations
for the forgotten topological index $F(G_1 \dotplus G_2)$, the first hyper-Zagreb index
$HM_1(G_1 \dotplus G_2)$, and the reduced second Zagreb index $RM_2(G_1 \dotplus G_2)$ of the
subdivision-vertex join graph $G_1 \dotplus G_2$ (`Papers.arxiv_2111_11006.subdivisionVertexJoin`)
from Section 2 (Theorems 4, 6, and 8 and their accompanying examples) of Rao Tabish, Muhammad
Kamran Jamil, and Muhammad Waheed, *Further Results on Topological Indices of Two Corona Variants
of Graph Products* (`arXiv:2111.11006v1`, `tabish.tex`, lines 269–293, 329–359, and 401–429).

## Main declarations

* **`1`-subdivision degree-moment identities**:
  `Papers.arxiv_2111_11006.sum_oneSubdivision_edgeSet_degree_origVert`,
  `Papers.arxiv_2111_11006.sum_oneSubdivision_edgeSet_degree_origVert_sq`.
* **Forgotten topological index of $G_1 \dotplus G_2$**:
  `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin_pathGraph_cycleGraph`.
* **First hyper-Zagreb index of $G_1 \dotplus G_2$**:
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_closed`,
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph`,
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed`.
* **Reduced second Zagreb index of $G_1 \dotplus G_2$**:
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_closed`,
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph`,
  `reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed`.
* **Intended-domain joint witness on $P_4 \dotplus C_4$**:
  `Papers.arxiv_2111_11006.subdivisionVertexJoin_pathGraph_four_cycleGraph_four_witness`.

## Source correspondence

* Theorem 4 (`tabish.tex`, lines 269–288):
  `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin`.
* Example following Theorem 4 (`tabish.tex`, lines 290–293):
  `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin_pathGraph_cycleGraph`.
* Theorem 6 (`tabish.tex`, lines 329–353):
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin` (exact source
  subdivision-edge sum formula) and
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_closed` (closed-form
  evaluation in terms of $F(G_1)$ and $M_1(G_1)$).
* Example following Theorem 6 (`tabish.tex`, lines 355–359):
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph` and
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed`.
* Theorem 8 (`tabish.tex`, lines 401–424):
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin` (exact source
  subdivision-edge sum formula) and
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_closed` (closed-form
  evaluation in terms of $M_1(G_1)$).
* Example following Theorem 8 (`tabish.tex`, lines 426–429):
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph` and
  `reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed`.

## Formalization notes

* All index formulas in Theorems 4, 6, and 8 hold unconditionally for arbitrary finite simple
  graphs without requiring connectedness of $G_1$ or $G_2$; joint connectedness and numerical
  evaluations on the paper's intended connected-graph domain ($P_4 \dotplus C_4$) are verified in
  `Papers.arxiv_2111_11006.subdivisionVertexJoin_pathGraph_four_cycleGraph_four_witness`.
* In Theorems 6 and 8 and their accompanying examples (`tabish.tex`, lines 331–332, 358–359,
  404–405, and 428–429), the sums over $E(S(G_1))$ of original-endpoint degrees are left
  unexpanded in the displayed formulas; we provide both the exact source expressions and their
  closed-form evaluations via $|E(S(G_1))| = 2|E(G_1)|$,
  $\sum_{e \in E(S(G_1))} d_{G_1}(u_e) = M_1(G_1)$, and
  $\sum_{e \in E(S(G_1))} d_{G_1}(u_e)^2 = F(G_1)$. In line 413 of the proof of Theorem 8, the
  intermediate factor $(2 + n_2)$ omits $- 1$, which is restored as $(n_2 + 1)$ on line 416, so
  the theorem statement itself is unaffected.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2111_11006

open SimpleGraph

/-! ### 1. Degree-Sum and `1`-Subdivision Endpoint-Moment Helpers -/

section Helpers

private lemma sum_degree_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_pathGraph_real {l : ℕ} (hl : 2 ≤ l) :
    (#(pathGraph l).edgeFinset : ℝ) = (l : ℝ) - 1 := by
  rw [card_edgeFinset_pathGraph, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]

private lemma card_edgeFinset_oneSubdivision_pathGraph_real {l : ℕ} (hl : 2 ≤ l) :
    (#(pathGraph l).oneSubdivision.edgeFinset : ℝ) = 2 * ((l : ℝ) - 1) := by
  rw [card_edgeFinset_oneSubdivision, Nat.cast_mul, Nat.cast_ofNat,
    card_edgeFinset_pathGraph_real hl]

private lemma card_edgeFinset_cycleGraph_real {m : ℕ} (hm : 3 ≤ m) :
    (#(cycleGraph m).edgeFinset : ℝ) = (m : ℝ) := by
  rw [card_edgeFinset_cycleGraph hm]

private lemma edgeWeightSum_shift {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} {w₁ : ℕ → ℕ → ℝ} (hw : ∀ u v, w u v = w v u)
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (c d : ℝ)
    (h : ∀ u v, G.Adj u v →
      w u v = w₁ (G.degree u) (G.degree v) + (c * ((G.degree u : ℝ) + (G.degree v : ℝ)) + d)) :
    G.edgeWeightSum w hw =
      G.edgeDegreeSum w₁ hw₁ + c * G.firstZagrebIndex + (#G.edgeFinset : ℝ) * d := by
  let f₁ : V → V → ℝ := fun u v ↦ w₁ (G.degree u) (G.degree v)
  let w₂ : V → V → ℝ := fun u v ↦ c * ((G.degree u : ℝ) + (G.degree v : ℝ))
  let w₃ : V → V → ℝ := fun _ _ ↦ d
  have hf₁ : ∀ u v, f₁ u v = f₁ v u := fun u v ↦ hw₁ _ _
  have hw₂ : ∀ u v, w₂ u v = w₂ v u := fun u v ↦ by dsimp [w₂]; rw [add_comm]
  have hw₃ : ∀ u v, w₃ u v = w₃ v u := fun _ _ ↦ rfl
  have hw₂₃ : ∀ u v, w₂ u v + w₃ u v = w₂ v u + w₃ v u := fun u v ↦ by rw [hw₂ u v, hw₃ u v]
  have hw₁₂₃ : ∀ u v, f₁ u v + (w₂ u v + w₃ u v) = f₁ v u + (w₂ v u + w₃ v u) := fun u v ↦ by
    rw [hf₁ u v, hw₂₃ u v]
  rw [G.edgeWeightSum_congr hw hw₁₂₃ h, G.edgeWeightSum_add hf₁ hw₂₃,
    G.edgeWeightSum_add hw₂ hw₃, G.edgeWeightSum_mul_left c (fun _ _ ↦ add_comm _ _),
    G.edgeWeightSum_const d, firstZagrebIndex_def, edgeDegreeSum_def, edgeDegreeSum_def,
    ← add_assoc]

/-- Summing the base-graph degree `G₁.degree (oneSubdivisionOrigVert e)` over all edges `e` of
the `1`-subdivision `G₁.oneSubdivision` recovers the first Zagreb index `G₁.firstZagrebIndex`:
$\sum_{e \in E(S(G_1))} d_{G_1}(u_e) = \sum_{u \in V_1} d_{G_1}(u)^2 = M_1(G_1)$. -/
theorem sum_oneSubdivision_edgeSet_degree_origVert {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] :
    (∑ e : G₁.oneSubdivision.edgeSet, (G₁.degree (oneSubdivisionOrigVert e) : ℝ)) =
      G₁.firstZagrebIndex := by
  rw [sum_oneSubdivision_edgeSet_origVert G₁ (fun u ↦ (G₁.degree u : ℝ)),
    G₁.firstZagrebIndex_eq_sum_degree_sq]
  exact Finset.sum_congr rfl fun u _ ↦ (sq (G₁.degree u : ℝ)).symm

/-- Summing the squared base-graph degree `(G₁.degree (oneSubdivisionOrigVert e)) ^ 2` over all
edges `e` of `G₁.oneSubdivision` recovers the forgotten topological index `G₁.forgottenIndex`:
$\sum_{e \in E(S(G_1))} d_{G_1}(u_e)^2 = \sum_{u \in V_1} d_{G_1}(u)^3 = F(G_1)$. -/
theorem sum_oneSubdivision_edgeSet_degree_origVert_sq {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] :
    (∑ e : G₁.oneSubdivision.edgeSet, (G₁.degree (oneSubdivisionOrigVert e) : ℝ) ^ 2) =
      G₁.forgottenIndex := by
  rw [sum_oneSubdivision_edgeSet_origVert G₁ (fun u ↦ (G₁.degree u : ℝ) ^ 2),
    G₁.forgottenIndex_eq_sum_degree_cube]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

end Helpers

/-! ### 2. Forgotten Topological Index of $G_1 \dotplus G_2$ (Theorem 4) -/

section ForgottenIndex

/-- Exact formula for the forgotten topological index $F(G_1 \dotplus G_2)$ of the
subdivision-vertex join `subdivisionVertexJoin G₁ G₂` of two finite simple graphs `G₁` and `G₂`:
$$F(G_1 \dotplus G_2) = F(G_1) + F(G_2) + 3 m_1 M_1(G_2) + m_1 (2 + n_2)^3 + 6 m_2 m_1^2
  + m_1^3 n_2,$$
where $m_1 = |E(G_1)|$, $m_2 = |E(G_2)|$, and $n_2 = |V(G_2)|$. -/
theorem forgottenIndex_subdivisionVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (subdivisionVertexJoin G₁ G₂).forgottenIndex =
      G₁.forgottenIndex + G₂.forgottenIndex +
      3 * (#G₁.edgeFinset : ℝ) * G₂.firstZagrebIndex +
      (#G₁.edgeFinset : ℝ) * (2 + (Fintype.card V₂ : ℝ)) ^ 3 +
      6 * (#G₂.edgeFinset : ℝ) * (#G₁.edgeFinset : ℝ) ^ 2 +
      (#G₁.edgeFinset : ℝ) ^ 3 * (Fintype.card V₂ : ℝ) := by
  rw [forgottenIndex_eq_sum_degree_cube, sum_subdivisionVertexJoin_verts]
  have horig :
      (∑ u : V₁, ((subdivisionVertexJoin G₁ G₂).degree (.inl (.inl u)) : ℝ) ^ 3) =
        G₁.forgottenIndex := by
    rw [G₁.forgottenIndex_eq_sum_degree_cube]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [degree_subdivisionVertexJoin_orig]
  have hsubdiv :
      (∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet},
          ((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) ^ 3) =
        (#G₁.edgeFinset : ℝ) * (2 + (Fintype.card V₂ : ℝ)) ^ 3 := by
    simp_rw [degree_subdivisionVertexJoin_subdiv, Nat.cast_add, Nat.cast_ofNat]
    rw [Finset.sum_const, Finset.card_univ, card_edgeSet_subtype, nsmul_eq_mul]
  have hright :
      (∑ v : V₂, ((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ) ^ 3) =
        G₂.forgottenIndex + 3 * (#G₁.edgeFinset : ℝ) * G₂.firstZagrebIndex +
          3 * (#G₁.edgeFinset : ℝ) ^ 2 * (2 * (#G₂.edgeFinset : ℝ)) +
          (Fintype.card V₂ : ℝ) * (#G₁.edgeFinset : ℝ) ^ 3 := by
    have hexp :
        (∑ v : V₂, ((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ) ^ 3) =
          ∑ v : V₂,
            ((G₂.degree v : ℝ) ^ 3 +
              (3 * (#G₁.edgeFinset : ℝ) * (G₂.degree v : ℝ) ^ 2 +
                (3 * (#G₁.edgeFinset : ℝ) ^ 2 * (G₂.degree v : ℝ) +
                  (#G₁.edgeFinset : ℝ) ^ 3))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [degree_subdivisionVertexJoin_right, Nat.cast_add]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← G₂.forgottenIndex_eq_sum_degree_cube, ← G₂.firstZagrebIndex_eq_sum_degree_sq,
      sum_degree_real G₂]
    ring
  rw [horig, hsubdiv, hright]
  ring

/-- Forgotten topological index of `subdivisionVertexJoin (pathGraph l) (cycleGraph m)` for
`2 ≤ l` and `3 ≤ m`. -/
theorem forgottenIndex_subdivisionVertexJoin_pathGraph_cycleGraph {l m : ℕ}
    (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (subdivisionVertexJoin (pathGraph l) (cycleGraph m)).forgottenIndex =
      8 * (l : ℝ) - 14 + 8 * (m : ℝ) + 12 * (m : ℝ) * ((l : ℝ) - 1) +
      ((l : ℝ) - 1) * (2 + (m : ℝ)) ^ 3 +
      6 * (m : ℝ) * ((l : ℝ) - 1) ^ 2 + (m : ℝ) * ((l : ℝ) - 1) ^ 3 := by
  rw [forgottenIndex_subdivisionVertexJoin, forgottenIndex_pathGraph hl,
    forgottenIndex_cycleGraph hm, firstZagrebIndex_cycleGraph hm,
    card_edgeFinset_pathGraph_real hl, card_edgeFinset_cycleGraph_real hm, Fintype.card_fin]
  ring

end ForgottenIndex

/-! ### 3. First Hyper-Zagreb Index of $G_1 \dotplus G_2$ (Theorem 6) -/

section FirstHyperZagrebIndex

/-- Exact formula for the first hyper-Zagreb index $HM_1(G_1 \dotplus G_2)$ of the
subdivision-vertex join `subdivisionVertexJoin G₁ G₂` retaining the explicit subdivision-edge sum
over `G₁.oneSubdivision.edgeSet`. -/
theorem firstHyperZagrebIndex_subdivisionVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (subdivisionVertexJoin G₁ G₂).firstHyperZagrebIndex =
      (#G₁.edgeFinset : ℝ) *
        (5 * G₂.firstZagrebIndex + 4 * (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ)) +
      G₂.firstHyperZagrebIndex +
      (#G₁.oneSubdivision.edgeFinset : ℝ) * (2 + (Fintype.card V₂ : ℝ)) ^ 2 +
      (#G₁.edgeFinset : ℝ) * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) *
        ((Fintype.card V₂ : ℝ) * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) +
          4 * (#G₂.edgeFinset : ℝ)) +
      ∑ e : G₁.oneSubdivision.edgeSet,
        ((G₁.degree (oneSubdivisionOrigVert e) : ℝ) ^ 2 +
          (4 + 2 * (Fintype.card V₂ : ℝ)) * (G₁.degree (oneSubdivisionOrigVert e) : ℝ)) := by
  rw [firstHyperZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_subdivisionVertexJoin]
  have hsub :
      (∑ e : G₁.oneSubdivision.edgeSet,
          (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inl (oneSubdivisionOrigVert e))) : ℝ) +
            ((subdivisionVertexJoin G₁ G₂).degree
              (.inl (.inr (oneSubdivisionSubdivVert e))) : ℝ)) ^ 2) =
        (∑ e : G₁.oneSubdivision.edgeSet,
          ((G₁.degree (oneSubdivisionOrigVert e) : ℝ) ^ 2 +
            (4 + 2 * (Fintype.card V₂ : ℝ)) * (G₁.degree (oneSubdivisionOrigVert e) : ℝ))) +
        (#G₁.oneSubdivision.edgeFinset : ℝ) * (2 + (Fintype.card V₂ : ℝ)) ^ 2 := by
    have hexp :
        (∑ e : G₁.oneSubdivision.edgeSet,
            (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inl (oneSubdivisionOrigVert e))) : ℝ) +
              ((subdivisionVertexJoin G₁ G₂).degree
                (.inl (.inr (oneSubdivisionSubdivVert e))) : ℝ)) ^ 2) =
          ∑ e : G₁.oneSubdivision.edgeSet,
            (((G₁.degree (oneSubdivisionOrigVert e) : ℝ) ^ 2 +
                (4 + 2 * (Fintype.card V₂ : ℝ)) * (G₁.degree (oneSubdivisionOrigVert e) : ℝ)) +
              (2 + (Fintype.card V₂ : ℝ)) ^ 2) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [degree_subdivisionVertexJoin_orig, degree_subdivisionVertexJoin_subdiv,
        Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      G₁.oneSubdivision.card_edgeSet, nsmul_eq_mul]
  have hG₂ :
      G₂.edgeWeightSum
        (fun v₁ v₂ ↦
          (((subdivisionVertexJoin G₁ G₂).degree (.inr v₁) : ℝ) +
            ((subdivisionVertexJoin G₁ G₂).degree (.inr v₂) : ℝ)) ^ 2)
        (fun _ _ ↦ by rw [add_comm]) =
        G₂.firstHyperZagrebIndex + 4 * (#G₁.edgeFinset : ℝ) * G₂.firstZagrebIndex +
          (#G₂.edgeFinset : ℝ) * (4 * (#G₁.edgeFinset : ℝ) ^ 2) := by
    rw [firstHyperZagrebIndex_def,
      edgeWeightSum_shift G₂ _ (w₁ := fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2)
        (fun _ _ ↦ by rw [add_comm]) (4 * (#G₁.edgeFinset : ℝ)) (4 * (#G₁.edgeFinset : ℝ) ^ 2)
        (fun u v _ ↦ by
          rw [degree_subdivisionVertexJoin_right, degree_subdivisionVertexJoin_right,
            Nat.cast_add, Nat.cast_add]
          ring)]
  have hjoin :
      (∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}, ∑ v : V₂,
          (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) +
            ((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ)) ^ 2) =
        (#G₁.edgeFinset : ℝ) *
          (G₂.firstZagrebIndex +
            2 * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) *
              (2 * (#G₂.edgeFinset : ℝ)) +
            (Fintype.card V₂ : ℝ) *
              ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) ^ 2) := by
    have Dinner : ∀ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet},
        (∑ v : V₂,
            (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) +
              ((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ)) ^ 2) =
          G₂.firstZagrebIndex +
            2 * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) *
              (2 * (#G₂.edgeFinset : ℝ)) +
            (Fintype.card V₂ : ℝ) *
              ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) ^ 2 := fun e ↦ by
      have hexp :
          (∑ v : V₂,
              (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) +
                ((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ)) ^ 2) =
            ∑ v : V₂,
              ((G₂.degree v : ℝ) ^ 2 +
                (2 * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) * (G₂.degree v : ℝ) +
                  ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) ^ 2)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [degree_subdivisionVertexJoin_subdiv, degree_subdivisionVertexJoin_right,
          Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← G₂.firstZagrebIndex_eq_sum_degree_sq, sum_degree_real G₂, ← add_assoc]
    simp_rw [Dinner]
    rw [Finset.sum_const, Finset.card_univ, card_edgeSet_subtype, nsmul_eq_mul]
  rw [hsub, hG₂, hjoin]
  ring

/-- Closed-form formula for the first hyper-Zagreb index $HM_1(G_1 \dotplus G_2)$ of
`subdivisionVertexJoin G₁ G₂`, evaluating the `1`-subdivision edge count and degree-moment sum in
terms of `G₁.forgottenIndex` and `G₁.firstZagrebIndex`. -/
theorem firstHyperZagrebIndex_subdivisionVertexJoin_closed {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (subdivisionVertexJoin G₁ G₂).firstHyperZagrebIndex =
      (#G₁.edgeFinset : ℝ) *
        (5 * G₂.firstZagrebIndex + 4 * (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ)) +
      G₂.firstHyperZagrebIndex +
      2 * (#G₁.edgeFinset : ℝ) * (2 + (Fintype.card V₂ : ℝ)) ^ 2 +
      (#G₁.edgeFinset : ℝ) * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) *
        ((Fintype.card V₂ : ℝ) * ((#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) + 2) +
          4 * (#G₂.edgeFinset : ℝ)) +
      G₁.forgottenIndex + (4 + 2 * (Fintype.card V₂ : ℝ)) * G₁.firstZagrebIndex := by
  rw [firstHyperZagrebIndex_subdivisionVertexJoin, card_edgeFinset_oneSubdivision,
    Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_oneSubdivision_edgeSet_degree_origVert_sq, sum_oneSubdivision_edgeSet_degree_origVert]
  ring

/-- First hyper-Zagreb index of `subdivisionVertexJoin (pathGraph l) (cycleGraph m)` for `2 ≤ l`
and `3 ≤ m`, retaining the explicit subdivision-edge sum over
`(pathGraph l).oneSubdivision.edgeSet`. -/
theorem firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph {l m : ℕ}
    (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (subdivisionVertexJoin (pathGraph l) (cycleGraph m)).firstHyperZagrebIndex =
      ((l : ℝ) - 1) * (20 * (m : ℝ) + 4 * (m : ℝ) * ((l : ℝ) - 1)) +
      16 * (m : ℝ) +
      2 * ((l : ℝ) - 1) * (2 + (m : ℝ)) ^ 2 +
      ((l : ℝ) - 1) * (((l : ℝ) - 1) + (m : ℝ) + 2) *
        ((m : ℝ) * (((l : ℝ) - 1) + (m : ℝ) + 2) + 4 * (m : ℝ)) +
      ∑ e : (pathGraph l).oneSubdivision.edgeSet,
        (((pathGraph l).degree (oneSubdivisionOrigVert e) : ℝ) ^ 2 +
          (4 + 2 * (m : ℝ)) * ((pathGraph l).degree (oneSubdivisionOrigVert e) : ℝ)) := by
  rw [firstHyperZagrebIndex_subdivisionVertexJoin, firstZagrebIndex_cycleGraph hm,
    firstHyperZagrebIndex_cycleGraph hm, card_edgeFinset_pathGraph_real hl,
    card_edgeFinset_oneSubdivision_pathGraph_real hl, card_edgeFinset_cycleGraph_real hm,
    Fintype.card_fin]
  ring

/-- Closed polynomial formula for the first hyper-Zagreb index of
`subdivisionVertexJoin (pathGraph l) (cycleGraph m)` for `2 ≤ l` and `3 ≤ m`. -/
theorem firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed {l m : ℕ}
    (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (subdivisionVertexJoin (pathGraph l) (cycleGraph m)).firstHyperZagrebIndex =
      ((l : ℝ) - 1) * (20 * (m : ℝ) + 4 * (m : ℝ) * ((l : ℝ) - 1)) +
      16 * (m : ℝ) +
      2 * ((l : ℝ) - 1) * (2 + (m : ℝ)) ^ 2 +
      ((l : ℝ) - 1) * (((l : ℝ) - 1) + (m : ℝ) + 2) *
        ((m : ℝ) * (((l : ℝ) - 1) + (m : ℝ) + 2) + 4 * (m : ℝ)) +
      (8 * (l : ℝ) - 14) + (4 + 2 * (m : ℝ)) * (4 * (l : ℝ) - 6) := by
  rw [firstHyperZagrebIndex_subdivisionVertexJoin_closed, firstZagrebIndex_cycleGraph hm,
    firstHyperZagrebIndex_cycleGraph hm, forgottenIndex_pathGraph hl,
    firstZagrebIndex_pathGraph hl, card_edgeFinset_pathGraph_real hl,
    card_edgeFinset_cycleGraph_real hm, Fintype.card_fin]
  ring

end FirstHyperZagrebIndex

/-! ### 4. Reduced Second Zagreb Index of $G_1 \dotplus G_2$ (Theorem 8) -/

section ReducedSecondZagrebIndex

/-- Exact formula for the reduced second Zagreb index $RM_2(G_1 \dotplus G_2)$ of the
subdivision-vertex join `subdivisionVertexJoin G₁ G₂` retaining the explicit subdivision-edge sum
over `G₁.oneSubdivision.edgeSet`. -/
theorem reducedSecondZagrebIndex_subdivisionVertexJoin {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (subdivisionVertexJoin G₁ G₂).reducedSecondZagrebIndex =
      G₂.reducedSecondZagrebIndex +
      (#G₁.edgeFinset : ℝ) *
        (G₂.firstZagrebIndex + (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ) -
          2 * (#G₂.edgeFinset : ℝ)) -
      (#G₁.oneSubdivision.edgeFinset : ℝ) * ((Fintype.card V₂ : ℝ) + 1) +
      (#G₁.edgeFinset : ℝ) * ((Fintype.card V₂ : ℝ) + 1) *
        (2 * (#G₂.edgeFinset : ℝ) + (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ) -
          (Fintype.card V₂ : ℝ)) +
      ((Fintype.card V₂ : ℝ) + 1) *
        ∑ e : G₁.oneSubdivision.edgeSet, (G₁.degree (oneSubdivisionOrigVert e) : ℝ) := by
  rw [reducedSecondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_subdivisionVertexJoin]
  have hsub :
      (∑ e : G₁.oneSubdivision.edgeSet,
          (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inl (oneSubdivisionOrigVert e))) : ℝ) -
              1) *
            (((subdivisionVertexJoin G₁ G₂).degree
                (.inl (.inr (oneSubdivisionSubdivVert e))) : ℝ) - 1)) =
        ((Fintype.card V₂ : ℝ) + 1) *
          (∑ e : G₁.oneSubdivision.edgeSet, (G₁.degree (oneSubdivisionOrigVert e) : ℝ)) -
        (#G₁.oneSubdivision.edgeFinset : ℝ) * ((Fintype.card V₂ : ℝ) + 1) := by
    have hexp :
        (∑ e : G₁.oneSubdivision.edgeSet,
            (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inl (oneSubdivisionOrigVert e))) : ℝ) -
                1) *
              (((subdivisionVertexJoin G₁ G₂).degree
                  (.inl (.inr (oneSubdivisionSubdivVert e))) : ℝ) - 1)) =
          ∑ e : G₁.oneSubdivision.edgeSet,
            (((Fintype.card V₂ : ℝ) + 1) * (G₁.degree (oneSubdivisionOrigVert e) : ℝ) +
              (-((Fintype.card V₂ : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [degree_subdivisionVertexJoin_orig, degree_subdivisionVertexJoin_subdiv,
        Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      G₁.oneSubdivision.card_edgeSet, nsmul_eq_mul]
    ring
  have hG₂ :
      G₂.edgeWeightSum
        (fun v₁ v₂ ↦
          (((subdivisionVertexJoin G₁ G₂).degree (.inr v₁) : ℝ) - 1) *
            (((subdivisionVertexJoin G₁ G₂).degree (.inr v₂) : ℝ) - 1))
        (fun _ _ ↦ mul_comm _ _) =
        G₂.reducedSecondZagrebIndex + (#G₁.edgeFinset : ℝ) * G₂.firstZagrebIndex +
          (#G₂.edgeFinset : ℝ) * ((#G₁.edgeFinset : ℝ) ^ 2 - 2 * (#G₁.edgeFinset : ℝ)) := by
    rw [reducedSecondZagrebIndex_def,
      edgeWeightSum_shift G₂ _ (w₁ := fun x y ↦ ((x : ℝ) - 1) * ((y : ℝ) - 1))
        (fun _ _ ↦ mul_comm _ _) (#G₁.edgeFinset : ℝ)
        ((#G₁.edgeFinset : ℝ) ^ 2 - 2 * (#G₁.edgeFinset : ℝ))
        (fun u v _ ↦ by
          rw [degree_subdivisionVertexJoin_right, degree_subdivisionVertexJoin_right,
            Nat.cast_add, Nat.cast_add]
          ring)]
  have hjoin :
      (∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}, ∑ v : V₂,
          (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) - 1) *
            (((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ) - 1)) =
        (#G₁.edgeFinset : ℝ) *
          (((Fintype.card V₂ : ℝ) + 1) * (2 * (#G₂.edgeFinset : ℝ)) +
            (Fintype.card V₂ : ℝ) *
              (((Fintype.card V₂ : ℝ) + 1) * ((#G₁.edgeFinset : ℝ) - 1))) := by
    have Dinner : ∀ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet},
        (∑ v : V₂,
            (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) - 1) *
              (((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ) - 1)) =
          ((Fintype.card V₂ : ℝ) + 1) * (2 * (#G₂.edgeFinset : ℝ)) +
            (Fintype.card V₂ : ℝ) *
              (((Fintype.card V₂ : ℝ) + 1) * ((#G₁.edgeFinset : ℝ) - 1)) := fun e ↦ by
      have hexp :
          (∑ v : V₂,
              (((subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) : ℝ) - 1) *
                (((subdivisionVertexJoin G₁ G₂).degree (.inr v) : ℝ) - 1)) =
            ∑ v : V₂,
              (((Fintype.card V₂ : ℝ) + 1) * (G₂.degree v : ℝ) +
                ((Fintype.card V₂ : ℝ) + 1) * ((#G₁.edgeFinset : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [degree_subdivisionVertexJoin_subdiv, degree_subdivisionVertexJoin_right,
          Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        ring
      rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sum_degree_real G₂]
    simp_rw [Dinner]
    rw [Finset.sum_const, Finset.card_univ, card_edgeSet_subtype, nsmul_eq_mul]
  rw [hsub, hG₂, hjoin]
  ring

/-- Closed-form formula for the reduced second Zagreb index $RM_2(G_1 \dotplus G_2)$ of
`subdivisionVertexJoin G₁ G₂`, evaluating the `1`-subdivision edge count and degree-moment sum in
terms of `G₁.firstZagrebIndex`. -/
theorem reducedSecondZagrebIndex_subdivisionVertexJoin_closed {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (subdivisionVertexJoin G₁ G₂).reducedSecondZagrebIndex =
      G₂.reducedSecondZagrebIndex +
      (#G₁.edgeFinset : ℝ) *
        (G₂.firstZagrebIndex + (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ) -
          2 * (#G₂.edgeFinset : ℝ)) -
      2 * (#G₁.edgeFinset : ℝ) * ((Fintype.card V₂ : ℝ) + 1) +
      (#G₁.edgeFinset : ℝ) * ((Fintype.card V₂ : ℝ) + 1) *
        (2 * (#G₂.edgeFinset : ℝ) + (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ) -
          (Fintype.card V₂ : ℝ)) +
      ((Fintype.card V₂ : ℝ) + 1) * G₁.firstZagrebIndex := by
  rw [reducedSecondZagrebIndex_subdivisionVertexJoin, card_edgeFinset_oneSubdivision,
    Nat.cast_mul, Nat.cast_ofNat, sum_oneSubdivision_edgeSet_degree_origVert]

/-- Reduced second Zagreb index of `subdivisionVertexJoin (pathGraph l) (cycleGraph m)` for
`2 ≤ l` and `3 ≤ m`, retaining the explicit subdivision-edge sum over
`(pathGraph l).oneSubdivision.edgeSet`. -/
theorem reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph {l m : ℕ}
    (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (subdivisionVertexJoin (pathGraph l) (cycleGraph m)).reducedSecondZagrebIndex =
      (m : ℝ) +
      ((l : ℝ) - 1) * (4 * (m : ℝ) + (m : ℝ) * ((l : ℝ) - 1) - 2 * (m : ℝ)) -
      2 * ((l : ℝ) - 1) * ((m : ℝ) + 1) +
      ((l : ℝ) - 1) * ((m : ℝ) + 1) *
        (2 * (m : ℝ) + (m : ℝ) * ((l : ℝ) - 1) - (m : ℝ)) +
      ((m : ℝ) + 1) *
        ∑ e : (pathGraph l).oneSubdivision.edgeSet,
          ((pathGraph l).degree (oneSubdivisionOrigVert e) : ℝ) := by
  rw [reducedSecondZagrebIndex_subdivisionVertexJoin, reducedSecondZagrebIndex_cycleGraph hm,
    firstZagrebIndex_cycleGraph hm, card_edgeFinset_pathGraph_real hl,
    card_edgeFinset_oneSubdivision_pathGraph_real hl, card_edgeFinset_cycleGraph_real hm,
    Fintype.card_fin]
  ring

/-- Closed polynomial formula for the reduced second Zagreb index of
`subdivisionVertexJoin (pathGraph l) (cycleGraph m)` for `2 ≤ l` and `3 ≤ m`. -/
theorem reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed {l m : ℕ}
    (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (subdivisionVertexJoin (pathGraph l) (cycleGraph m)).reducedSecondZagrebIndex =
      (m : ℝ) +
      ((l : ℝ) - 1) * (4 * (m : ℝ) + (m : ℝ) * ((l : ℝ) - 1) - 2 * (m : ℝ)) -
      2 * ((l : ℝ) - 1) * ((m : ℝ) + 1) +
      ((l : ℝ) - 1) * ((m : ℝ) + 1) *
        (2 * (m : ℝ) + (m : ℝ) * ((l : ℝ) - 1) - (m : ℝ)) +
      ((m : ℝ) + 1) * (4 * (l : ℝ) - 6) := by
  rw [reducedSecondZagrebIndex_subdivisionVertexJoin_closed,
    reducedSecondZagrebIndex_cycleGraph hm, firstZagrebIndex_cycleGraph hm,
    firstZagrebIndex_pathGraph hl, card_edgeFinset_pathGraph_real hl,
    card_edgeFinset_cycleGraph_real hm, Fintype.card_fin]
  ring

end ReducedSecondZagrebIndex

/-! ### 5. Joint Connectedness and Numerical Witness on $P_4 \dotplus C_4$ -/

section Witness

/-- Joint intended-domain witness on `pathGraph 4` ($P_4$) and `cycleGraph 4` ($C_4$): both factor
graphs and their subdivision-vertex join $P_4 \dotplus C_4$ are connected, with exact values
$F(P_4 \dotplus C_4) = 1166$, $HM_1(P_4 \dotplus C_4) = 2206$, and
$RM_2(P_4 \dotplus C_4) = 324$. -/
theorem subdivisionVertexJoin_pathGraph_four_cycleGraph_four_witness :
    (pathGraph 4).Connected ∧
    (cycleGraph 4).Connected ∧
    (subdivisionVertexJoin (pathGraph 4) (cycleGraph 4)).Connected ∧
    (subdivisionVertexJoin (pathGraph 4) (cycleGraph 4)).forgottenIndex = 1166 ∧
    (subdivisionVertexJoin (pathGraph 4) (cycleGraph 4)).firstHyperZagrebIndex = 2206 ∧
    (subdivisionVertexJoin (pathGraph 4) (cycleGraph 4)).reducedSecondZagrebIndex = 324 := by
  have hP : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hC : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hl : 2 ≤ 4 := by decide
  have hm : 3 ≤ 4 := by decide
  refine ⟨hP, hC, Connected.subdivisionVertexJoin hP hC, ?_, ?_, ?_⟩
  · rw [forgottenIndex_subdivisionVertexJoin_pathGraph_cycleGraph hl hm]
    norm_num
  · rw [firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed hl hm]
    norm_num
  · rw [reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed hl hm]
    norm_num

end Witness

end Papers.arxiv_2111_11006
