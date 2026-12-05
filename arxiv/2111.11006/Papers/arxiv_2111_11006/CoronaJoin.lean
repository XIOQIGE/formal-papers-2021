module

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import Papers.arxiv_2111_11006.Products

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Topological Indices of the Corona Join Product of Graphs

This module formalizes under standard Lean axioms the exact closed-form identities for the
forgotten topological index $F(G_1 \oplus G_2)$, the first hyper-Zagreb index
$HM_1(G_1 \oplus G_2)$, and the reduced second Zagreb index $RM_2(G_1 \oplus G_2)$ of the corona
join product $G_1 \oplus G_2$ (`Papers.arxiv_2111_11006.coronaJoin`), together with their
path–cycle specializations on $P_l \oplus C_m$ and a joint connected witness on $P_4 \oplus C_4$,
from Section 2 (Theorems 3, 5, and 7 and their accompanying examples) of Rao Tabish, Muhammad
Kamran Jamil, and Muhammad Waheed, *Further Results on Topological Indices of Two Corona Variants
of Graph Products* (`arXiv:2111.11006v1`, `tabish.tex`, lines 238–267, 295–326, and 364–397).

## Main declarations

* **Forgotten topological index of $G_1 \oplus G_2$**:
  `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin`,
  `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin_pathGraph_cycleGraph`.
* **First hyper-Zagreb index of $G_1 \oplus G_2$**:
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin`,
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin_pathGraph_cycleGraph`.
* **Reduced second Zagreb index of $G_1 \oplus G_2$**:
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin`,
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin_pathGraph_cycleGraph`.
* **Joint intended-domain witness on $P_4 \oplus C_4$**:
  `Papers.arxiv_2111_11006.coronaJoin_pathGraph_four_cycleGraph_four_witness`.

## Source correspondence

* Theorem 3 (`tabish.tex`, lines 238–261):
  `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin`.
* Inline example after Theorem 3 (`tabish.tex`, lines 263–266):
  `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin_pathGraph_cycleGraph`.
* Theorem 5 (`tabish.tex`, lines 295–320):
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin`.
* Inline example after Theorem 5 (`tabish.tex`, lines 322–325):
  `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin_pathGraph_cycleGraph`.
* Theorem 7 (`tabish.tex`, lines 364–391):
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin`.
* Inline example after Theorem 7 (`tabish.tex`, lines 393–396):
  `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin_pathGraph_cycleGraph`.

## Formalization notes

The general corona-join formulas in Theorems 3, 5, and 7 hold unconditionally for all finite
simple graphs `G₁` and `G₂` without requiring connectedness, and the inline $P_l \oplus C_m$
specializations hold under the standard non-degeneracy thresholds (`2 ≤ l` for $F$, `3 ≤ l` for
$HM_1$ and $RM_2$, and `3 ≤ m` for $C_m$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2111_11006

open SimpleGraph

/-! ### Shifted Degree-Moment and Edge-Weight Sum Helpers -/

section PrivateHelpers

private lemma sum_degree_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

private lemma sum_degree_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    (∑ u : V, ((G.degree u : ℝ) + c)) =
      2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) * c := by
  rw [Finset.sum_add_distrib, sum_degree_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_degree_add_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    (∑ u : V, ((G.degree u : ℝ) + c) ^ 2) =
      G.firstZagrebIndex + 4 * c * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) * c ^ 2 := by
  have h : (∑ u : V, ((G.degree u : ℝ) + c) ^ 2) =
      ∑ u : V, ((G.degree u : ℝ) ^ 2 + (2 * c * (G.degree u : ℝ) + c ^ 2)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← G.firstZagrebIndex_eq_sum_degree_sq,
    ← Finset.mul_sum, sum_degree_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma sum_degree_add_cube {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    (∑ u : V, ((G.degree u : ℝ) + c) ^ 3) =
      G.forgottenIndex + 3 * c * G.firstZagrebIndex +
        6 * c ^ 2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) * c ^ 3 := by
  have h : (∑ u : V, ((G.degree u : ℝ) + c) ^ 3) =
      ∑ u : V, ((G.degree u : ℝ) ^ 3 + (3 * c * (G.degree u : ℝ) ^ 2 +
        (3 * c ^ 2 * (G.degree u : ℝ) + c ^ 3))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← G.forgottenIndex_eq_sum_degree_cube, ← Finset.mul_sum,
    ← G.firstZagrebIndex_eq_sum_degree_sq, ← Finset.mul_sum, sum_degree_real,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma edgeWeightSum_degree_add_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ)
    (hw : ∀ u v : V, (((G.degree u : ℝ) + c) + ((G.degree v : ℝ) + c)) ^ 2 =
      (((G.degree v : ℝ) + c) + ((G.degree u : ℝ) + c)) ^ 2) :
    G.edgeWeightSum (fun u v ↦ (((G.degree u : ℝ) + c) + ((G.degree v : ℝ) + c)) ^ 2) hw =
      G.firstHyperZagrebIndex + 4 * c * G.firstZagrebIndex +
        (#G.edgeFinset : ℝ) * (4 * c ^ 2) := by
  have hcongr :
      G.edgeWeightSum (fun u v ↦ (((G.degree u : ℝ) + c) + ((G.degree v : ℝ) + c)) ^ 2) hw =
      G.edgeWeightSum
        (fun u v ↦ ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 +
          (4 * c * ((G.degree u : ℝ) + (G.degree v : ℝ)) + 4 * c ^ 2))
        (fun _ _ ↦ by ring) :=
    G.edgeWeightSum_congr _ _ fun _ _ _ ↦ by ring
  rw [hcongr,
    G.edgeWeightSum_add (fun _ _ ↦ by rw [add_comm])
      (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]),
    G.edgeWeightSum_add (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]) (fun _ _ ↦ rfl),
    G.edgeWeightSum_mul_left (4 * c) (fun _ _ ↦ add_comm _ _),
    G.edgeWeightSum_const (4 * c ^ 2),
    ← G.edgeDegreeSum_def (fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2) (fun _ _ ↦ by rw [add_comm]),
    ← G.firstHyperZagrebIndex_def,
    ← G.edgeDegreeSum_def (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _),
    ← G.firstZagrebIndex_def, ← add_assoc]

private lemma edgeWeightSum_degree_add_sub_one_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ)
    (hw : ∀ u v : V, (((G.degree u : ℝ) + c) - 1) * (((G.degree v : ℝ) + c) - 1) =
      (((G.degree v : ℝ) + c) - 1) * (((G.degree u : ℝ) + c) - 1)) :
    G.edgeWeightSum
      (fun u v ↦ (((G.degree u : ℝ) + c) - 1) * (((G.degree v : ℝ) + c) - 1)) hw =
      G.reducedSecondZagrebIndex + c * G.firstZagrebIndex +
        (#G.edgeFinset : ℝ) * (c * (c - 2)) := by
  have hcongr :
      G.edgeWeightSum
        (fun u v ↦ (((G.degree u : ℝ) + c) - 1) * (((G.degree v : ℝ) + c) - 1)) hw =
      G.edgeWeightSum
        (fun u v ↦ ((G.degree u : ℝ) - 1) * ((G.degree v : ℝ) - 1) +
          (c * ((G.degree u : ℝ) + (G.degree v : ℝ)) + c * (c - 2)))
        (fun _ _ ↦ by ring) :=
    G.edgeWeightSum_congr _ _ fun _ _ _ ↦ by ring
  rw [hcongr,
    G.edgeWeightSum_add (fun _ _ ↦ mul_comm _ _)
      (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]),
    G.edgeWeightSum_add (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]) (fun _ _ ↦ rfl),
    G.edgeWeightSum_mul_left c (fun _ _ ↦ add_comm _ _),
    G.edgeWeightSum_const (c * (c - 2)),
    ← G.edgeDegreeSum_def (fun x y ↦ ((x : ℝ) - 1) * ((y : ℝ) - 1)) (fun _ _ ↦ mul_comm _ _),
    ← G.reducedSecondZagrebIndex_def,
    ← G.edgeDegreeSum_def (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _),
    ← G.firstZagrebIndex_def, ← add_assoc]

private lemma sum_add_sq_prod {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (f : V₁ → ℝ) (g : V₂ → ℝ) :
    (∑ u : V₁, ∑ v : V₂, (f u + g v) ^ 2) =
      (Fintype.card V₂ : ℝ) * (∑ u : V₁, f u ^ 2) +
        2 * (∑ u : V₁, f u) * (∑ v : V₂, g v) +
        (Fintype.card V₁ : ℝ) * (∑ v : V₂, g v ^ 2) := by
  have h : (∑ u : V₁, ∑ v : V₂, (f u + g v) ^ 2) =
      ∑ u : V₁, ∑ v : V₂, (f u ^ 2 + (2 * f u * g v + g v ^ 2)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sum_mul_prod {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (f : V₁ → ℝ) (g : V₂ → ℝ) :
    (∑ u : V₁, ∑ v : V₂, f u * g v) = (∑ u : V₁, f u) * (∑ v : V₂, g v) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

end PrivateHelpers

/-! ### 1. Forgotten Topological Index of $G_1 \oplus G_2$ (Theorem 3) -/

section ForgottenCoronaJoin

-- Source: Theorem 3 (tabish.tex, lines 238–261)
/-- Exact formula for the forgotten topological index $F(G_1 \oplus G_2)$ of the corona join
product of two finite simple graphs `G₁` and `G₂` in terms of $F(G_i)$, $M_1(G_i)$, orders
$|V_i|$, and sizes $|E(G_i)|$. -/
theorem forgottenIndex_coronaJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (coronaJoin G₁ G₂).forgottenIndex =
      G₁.forgottenIndex + (Fintype.card V₁ : ℝ) * G₂.forgottenIndex +
      3 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) * G₁.firstZagrebIndex +
      3 * (Fintype.card V₁ : ℝ) ^ 2 * G₂.firstZagrebIndex +
      6 * (#G₁.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2 +
      6 * (#G₂.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) ^ 3 +
      (Fintype.card V₁ : ℝ) ^ 4 * (Fintype.card V₂ : ℝ) * ((Fintype.card V₂ : ℝ) ^ 2 + 1) := by
  rw [forgottenIndex_eq_sum_degree_cube, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [degree_coronaJoin_inl, degree_coronaJoin_inr, Nat.cast_add, Nat.cast_mul]
  rw [sum_degree_add_cube G₁ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))]
  simp_rw [sum_degree_add_cube G₂ (Fintype.card V₁ : ℝ)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

-- Source: Example after Theorem 3 (tabish.tex, lines 263–266)
/-- Closed-form forgotten topological index of the corona join product
`coronaJoin (pathGraph l) (cycleGraph m)` ($P_l \oplus C_m$) for `2 ≤ l` and `3 ≤ m`. -/
theorem forgottenIndex_coronaJoin_pathGraph_cycleGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (coronaJoin (pathGraph l) (cycleGraph m)).forgottenIndex =
      8 * (l : ℝ) - 14 + 8 * (l : ℝ) * (m : ℝ) +
      3 * (l : ℝ) * (m : ℝ) * (4 * (l : ℝ) - 6) +
      12 * (m : ℝ) * (l : ℝ) ^ 2 +
      6 * (l : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((l : ℝ) - 1) +
      6 * (m : ℝ) * (l : ℝ) ^ 3 +
      (l : ℝ) ^ 4 * (m : ℝ) * ((m : ℝ) ^ 2 + 1) := by
  rw [forgottenIndex_coronaJoin, forgottenIndex_pathGraph hl, forgottenIndex_cycleGraph hm,
    firstZagrebIndex_pathGraph hl, firstZagrebIndex_cycleGraph hm, card_edgeFinset_pathGraph,
    card_edgeFinset_cycleGraph hm, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  ring

end ForgottenCoronaJoin

/-! ### 2. First Hyper-Zagreb Index of $G_1 \oplus G_2$ (Theorem 5) -/

section FirstHyperZagrebCoronaJoin

-- Source: Theorem 5 (tabish.tex, lines 295–320)
/-- Exact formula for the first hyper-Zagreb index $HM_1(G_1 \oplus G_2)$ of the corona join
product of two finite simple graphs `G₁` and `G₂` in terms of $HM_1(G_i)$, $M_1(G_i)$, orders
$|V_i|$, and sizes $|E(G_i)|$. -/
theorem firstHyperZagrebIndex_coronaJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (coronaJoin G₁ G₂).firstHyperZagrebIndex =
      G₁.firstHyperZagrebIndex + (Fintype.card V₁ : ℝ) * G₂.firstHyperZagrebIndex +
      5 * (Fintype.card V₁ : ℝ) *
        ((Fintype.card V₂ : ℝ) * G₁.firstZagrebIndex +
          (Fintype.card V₁ : ℝ) * G₂.firstZagrebIndex) +
      4 * (Fintype.card V₁ : ℝ) *
        ((#G₁.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) ^ 2 +
          (#G₂.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) ^ 2 +
          2 * (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ)) +
      (Fintype.card V₁ : ℝ) ^ 2 * ((Fintype.card V₂ : ℝ) + 1) *
        (4 * (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ) +
          4 * (#G₂.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) +
          (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) *
            ((Fintype.card V₂ : ℝ) + 1)) := by
  rw [firstHyperZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_coronaJoin]
  simp_rw [degree_coronaJoin_inl, degree_coronaJoin_inr, Nat.cast_add, Nat.cast_mul]
  rw [edgeWeightSum_degree_add_sq G₁ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))]
  simp_rw [edgeWeightSum_degree_add_sq G₂ (Fintype.card V₁ : ℝ),
    sum_add_sq_prod (fun u ↦ (G₁.degree u : ℝ) + (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))
      (fun v ↦ (G₂.degree v : ℝ) + (Fintype.card V₁ : ℝ)),
    sum_degree_add_sq, sum_degree_add]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

-- Source: Example after Theorem 5 (tabish.tex, lines 322–325)
/-- Closed-form first hyper-Zagreb index of the corona join product
`coronaJoin (pathGraph l) (cycleGraph m)` ($P_l \oplus C_m$) for `3 ≤ l` and `3 ≤ m`. -/
theorem firstHyperZagrebIndex_coronaJoin_pathGraph_cycleGraph {l m : ℕ}
    (hl : 3 ≤ l) (hm : 3 ≤ m) :
    (coronaJoin (pathGraph l) (cycleGraph m)).firstHyperZagrebIndex =
      16 * (l : ℝ) - 30 + 16 * (l : ℝ) * (m : ℝ) +
      5 * (l : ℝ) * ((m : ℝ) * (4 * (l : ℝ) - 6) + 4 * (l : ℝ) * (m : ℝ)) +
      4 * (l : ℝ) * ((l : ℝ) * (m : ℝ) ^ 2 * ((l : ℝ) - 1) +
        (m : ℝ) * (l : ℝ) ^ 2 + 2 * (m : ℝ) * ((l : ℝ) - 1)) +
      (l : ℝ) ^ 2 * ((m : ℝ) + 1) *
        (4 * (m : ℝ) * ((l : ℝ) - 1) + 4 * (m : ℝ) * (l : ℝ) +
          (l : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  rw [firstHyperZagrebIndex_coronaJoin, firstHyperZagrebIndex_pathGraph hl,
    firstHyperZagrebIndex_cycleGraph hm, firstZagrebIndex_pathGraph (by omega : 2 ≤ l),
    firstZagrebIndex_cycleGraph hm, card_edgeFinset_pathGraph, card_edgeFinset_cycleGraph hm,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  ring

end FirstHyperZagrebCoronaJoin

/-! ### 3. Reduced Second Zagreb Index of $G_1 \oplus G_2$ (Theorem 7) -/

section ReducedSecondZagrebCoronaJoin

-- Source: Theorem 7 (tabish.tex, lines 364–391)
/-- Exact formula for the reduced second Zagreb index $RM_2(G_1 \oplus G_2)$ of the corona join
product of two finite simple graphs `G₁` and `G₂` in terms of $RM_2(G_i)$, $M_1(G_i)$, orders
$|V_i|$, and sizes $|E(G_i)|$. -/
theorem reducedSecondZagrebIndex_coronaJoin {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (coronaJoin G₁ G₂).reducedSecondZagrebIndex =
      G₁.reducedSecondZagrebIndex + (Fintype.card V₁ : ℝ) * G₂.reducedSecondZagrebIndex +
      (Fintype.card V₁ : ℝ) *
        ((Fintype.card V₂ : ℝ) * G₁.firstZagrebIndex +
          (Fintype.card V₁ : ℝ) * G₂.firstZagrebIndex) +
      (#G₁.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) - 2) +
      (#G₂.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) ^ 2 * ((Fintype.card V₁ : ℝ) - 2) +
      2 * (Fintype.card V₁ : ℝ) *
        (2 * (#G₁.edgeFinset : ℝ) * (#G₂.edgeFinset : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) +
          (#G₂.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) *
            ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) - 1)) +
      (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) *
        ((Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) -
          (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) - (Fintype.card V₁ : ℝ) + 1) := by
  rw [reducedSecondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_coronaJoin]
  simp_rw [degree_coronaJoin_inl, degree_coronaJoin_inr, Nat.cast_add, Nat.cast_mul]
  rw [edgeWeightSum_degree_add_sub_one_mul G₁ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))]
  simp_rw [edgeWeightSum_degree_add_sub_one_mul G₂ (Fintype.card V₁ : ℝ),
    sum_mul_prod
      (fun u ↦ ((G₁.degree u : ℝ) + (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) - 1)
      (fun v ↦ ((G₂.degree v : ℝ) + (Fintype.card V₁ : ℝ)) - 1),
    add_sub_assoc, sum_degree_add]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

-- Source: Example after Theorem 7 (tabish.tex, lines 393–396)
/-- Closed-form reduced second Zagreb index of the corona join product
`coronaJoin (pathGraph l) (cycleGraph m)` ($P_l \oplus C_m$) for `3 ≤ l` and `3 ≤ m`. -/
theorem reducedSecondZagrebIndex_coronaJoin_pathGraph_cycleGraph {l m : ℕ}
    (hl : 3 ≤ l) (hm : 3 ≤ m) :
    (coronaJoin (pathGraph l) (cycleGraph m)).reducedSecondZagrebIndex =
      ((l : ℝ) - 3) + (l : ℝ) * (m : ℝ) +
      (l : ℝ) * ((m : ℝ) * (4 * (l : ℝ) - 6) + 4 * (l : ℝ) * (m : ℝ)) +
      (l : ℝ) * (m : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) * (m : ℝ) - 2) +
      (m : ℝ) * (l : ℝ) ^ 2 * ((l : ℝ) - 2) +
      2 * (l : ℝ) * (2 * (m : ℝ) * ((l : ℝ) - 1) +
        (m : ℝ) * ((l : ℝ) - 1) ^ 2 +
        (m : ℝ) * (l : ℝ) * ((l : ℝ) * (m : ℝ) - 1)) +
      (l : ℝ) ^ 2 * (m : ℝ) *
        ((l : ℝ) ^ 2 * (m : ℝ) - (l : ℝ) * (m : ℝ) - (l : ℝ) + 1) := by
  rw [reducedSecondZagrebIndex_coronaJoin, reducedSecondZagrebIndex_pathGraph hl,
    reducedSecondZagrebIndex_cycleGraph hm, firstZagrebIndex_pathGraph (by omega : 2 ≤ l),
    firstZagrebIndex_cycleGraph hm, card_edgeFinset_pathGraph, card_edgeFinset_cycleGraph hm,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  ring

end ReducedSecondZagrebCoronaJoin

/-! ### 4. Intended-Domain Joint Witness on $P_4 \oplus C_4$ -/

section Witness

/-- Joint intended-domain witness on `pathGraph 4` ($P_4$) and `cycleGraph 4` ($C_4$): both factor
graphs and their corona join product `coronaJoin (pathGraph 4) (cycleGraph 4)` are connected, with
exact topological indices $F(P_4 \oplus C_4) = 24946$, $HM_1(P_4 \oplus C_4) = 41410$, and
$RM_2(P_4 \oplus C_4) = 6513$. -/
theorem coronaJoin_pathGraph_four_cycleGraph_four_witness :
    (pathGraph 4).Connected ∧
      (cycleGraph 4).Connected ∧
      (coronaJoin (pathGraph 4) (cycleGraph 4)).Connected ∧
      (coronaJoin (pathGraph 4) (cycleGraph 4)).forgottenIndex = 24946 ∧
      (coronaJoin (pathGraph 4) (cycleGraph 4)).firstHyperZagrebIndex = 41410 ∧
      (coronaJoin (pathGraph 4) (cycleGraph 4)).reducedSecondZagrebIndex = 6513 := by
  have hl2 : 2 ≤ 4 := by decide
  have hl3 : 3 ≤ 4 := by decide
  have hm : 3 ≤ 4 := by decide
  refine ⟨connected_pathGraph_add_one 3, connected_cycleGraph_add_one,
    Connected.coronaJoin (connected_pathGraph_add_one 3) (cycleGraph 4), ?_, ?_, ?_⟩
  · rw [forgottenIndex_coronaJoin_pathGraph_cycleGraph hl2 hm]
    norm_num
  · rw [firstHyperZagrebIndex_coronaJoin_pathGraph_cycleGraph hl3 hm]
    norm_num
  · rw [reducedSecondZagrebIndex_coronaJoin_pathGraph_cycleGraph hl3 hm]
    norm_num

end Witness

end Papers.arxiv_2111_11006
