module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, "Lower Bounds and properties for the average number of colors in the
   non-equivalent colorings of a graph", arXiv:2104.14172 (v1),
   https://arxiv.org/abs/2104.14172, DOI: https://doi.org/10.1016/j.dam.2022.08.011. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Complements
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations

/-!
# Lower Bounds and Properties for the Average Number of Colors (Sections 1–4)

Formalization of Sections 1–4 of Alain Hertz, Hadrien Mélot, Sébastien Bonte, and Gauvain
Devillez, *Lower Bounds and properties for the average number of colors in the non-equivalent
colorings of a graph* (`avcolLB.tex`, `arXiv:2104.14172v1`).

## Main declarations

* **Section 1 (Introduction — Upper bound & path log-convexity)**:
  `Papers.«arxiv-2104.14172».avgColorCount_le_order`,
  `Papers.«arxiv-2104.14172».avgColorCount_completeGraph`,
  `Papers.«arxiv-2104.14172».avgColorCount_eq_order_iff`.
* **Section 2 (Notation — $\overline{P_5}$ worked example)**:
  `Papers.«arxiv-2104.14172».graphicalBell_compl_pathGraph_five`,
  `Papers.«arxiv-2104.14172».graphicalTwoBell_compl_pathGraph_five`,
  `Papers.«arxiv-2104.14172».avgColorCount_compl_pathGraph_five`,
  `Papers.«arxiv-2104.14172».colorPartitionCount_compl_pathGraph_five_three`,
  `Papers.«arxiv-2104.14172».colorPartitionCount_compl_pathGraph_five_four`,
  `Papers.«arxiv-2104.14172».colorPartitionCount_compl_pathGraph_five_five`.
* **Section 3 (Basic properties of $\mathcal{A}(G)$)**:
  * Deletion-contraction recurrences (Equations (1)–(4)):
    `Papers.«arxiv-2104.14172».recs_minus`, `Papers.«arxiv-2104.14172».recs_plus`,
    `Papers.«arxiv-2104.14172».rec_minus_bell`, `Papers.«arxiv-2104.14172».rec_minus_twoBell`,
    `Papers.«arxiv-2104.14172».rec_minus`, `Papers.«arxiv-2104.14172».rec_plus_bell`,
    `Papers.«arxiv-2104.14172».rec_plus_twoBell`, `Papers.«arxiv-2104.14172».rec_plus`.
  * Complete joins & dominant vertices:
    `Papers.«arxiv-2104.14172».thm_avColJoin`, `Papers.«arxiv-2104.14172».cor_pro_dominant`.
  * Single-vertex addition & strict monotonicity:
    `Papers.«arxiv-2104.14172».lem_AddNode_bell`,
    `Papers.«arxiv-2104.14172».lem_AddNode_twoBell`,
    `Papers.«arxiv-2104.14172».lem_AddNode_twoBell_of_two_le`,
    `Papers.«arxiv-2104.14172».lem_AddNode_twoBell_one_counterexample`,
    `Papers.«arxiv-2104.14172».thm_xhi`, `Papers.«arxiv-2104.14172».thm_xhi_int`,
    `Papers.«arxiv-2104.14172».cor_deg_le_four`,
    `Papers.«arxiv-2104.14172».cor_ncard_neighborSet_le_four`,
    `Papers.«arxiv-2104.14172».cor_addLinkedToClique`,
    `Papers.«arxiv-2104.14172».thm_removeSimplicialEdge`.
  * Disjoint unions, Stirling cross-product comparison, and linear-combination criteria:
    `Papers.«arxiv-2104.14172».lem_colUnion_bell`,
    `Papers.«arxiv-2104.14172».lem_colUnion_bell_range`,
    `Papers.«arxiv-2104.14172».lem_colUnion_twoBell`,
    `Papers.«arxiv-2104.14172».lem_colUnion_twoBell_range`,
    `Papers.«arxiv-2104.14172».thm_crossProductAvCol`,
    `Papers.«arxiv-2104.14172».thm_crossProductAvCol_of_one_le`,
    `Papers.«arxiv-2104.14172».thm_pro_avcolInfSum`.
* **Section 4 (Closed-form values for $\mathcal{A}(G)$)**:
  `Papers.«arxiv-2104.14172».prop_avcol_empty_graph`,
  `Papers.«arxiv-2104.14172».prop_avcol_tree_sum_empty`,
  `Papers.«arxiv-2104.14172».prop_avcol_cycle_sum_empty`,
  `Papers.«arxiv-2104.14172».prop_avcol_pathGraph`,
  `Papers.«arxiv-2104.14172».avgColorCount_pathGraph_lt_succ`,
  `Papers.«arxiv-2104.14172».bell_sq_lt_mul_succ`,
  `Papers.«arxiv-2104.14172».prop_KnpK1`, `Papers.«arxiv-2104.14172».prop_totColFibo`,
  `Papers.«arxiv-2104.14172».prop_avcol_compl_cycleGraph`,
  `Papers.«arxiv-2104.14172».prop_avcol_compl_cycleGraph_lucasV`.

## Source correspondence

* Section 1 (`sec_intro`, upper bound): `avgColorCount_le_order`, `avgColorCount_completeGraph`,
  `avgColorCount_eq_order_iff`; Bell log-convexity remark: `avgColorCount_pathGraph_lt_succ`,
  `bell_sq_lt_mul_succ`.
* Section 2 (`sec_nota`, $\overline{P_5}$ example):
  `graphicalBell_compl_pathGraph_five`, `graphicalTwoBell_compl_pathGraph_five`,
  `avgColorCount_compl_pathGraph_five`, `colorPartitionCount_compl_pathGraph_five_three`,
  `colorPartitionCount_compl_pathGraph_five_four`,
  `colorPartitionCount_compl_pathGraph_five_five`.
* Section 3 (`sec_prop`):
  * `\eqref{recs_minus}`, `\eqref{recs_plus}`: `recs_minus`, `recs_plus`.
  * `\eqref{rec_minus}`, `\eqref{rec_plus}`: `rec_minus_bell`, `rec_minus_twoBell`, `rec_minus`,
    `rec_plus_bell`, `rec_plus_twoBell`, `rec_plus`.
  * `\label{thm:avColJoin}`: `thm_avColJoin`.
  * `\label{pro_dominant}`: `cor_pro_dominant`.
  * `\label{lem:AddNode}`: `lem_AddNode_bell`, `lem_AddNode_twoBell`,
    `lem_AddNode_twoBell_of_two_le`, `lem_AddNode_twoBell_one_counterexample`.
  * `\label{thm:xhi}`: `thm_xhi`, `thm_xhi_int`.
  * `\label{cor:5}`: `cor_deg_le_four`, `cor_ncard_neighborSet_le_four`.
  * `\label{cor:addLinkedToClique}`: `cor_addLinkedToClique`.
  * `\label{thm:removeSimplicialEdge}`: `thm_removeSimplicialEdge`.
  * `\label{lem:colUnion}`: `lem_colUnion_bell`, `lem_colUnion_bell_range`, `lem_colUnion_twoBell`,
    `lem_colUnion_twoBell_range`.
  * `\label{thm:crossProductAvCol}`: `thm_crossProductAvCol`, `thm_crossProductAvCol_of_one_le`.
  * `\label{thm:pro_avcolInfSum}`: `thm_pro_avcolInfSum`.
* Section 4 (`sec:values`):
  * `\label{avcol-kn}`: `prop_avcol_empty_graph`, `prop_avcol_tree_sum_empty`,
    `prop_avcol_cycle_sum_empty`.
  * `\label{prop:KnpK1}`: `prop_KnpK1`.
  * `\label{prop:totColFibo}`: `prop_totColFibo`.
  * Unlabelled $\overline{C_n}$ proposition: `prop_avcol_compl_cycleGraph`,
    `prop_avcol_compl_cycleGraph_lucasV`.

## Formalization notes

* **`\label{lem:AddNode}` ($\mathcal{T}(G)$ identity at order $n = 1$)**: In
  `avcolLB.tex` (Section 3, line 384), the second identity states
  $\mathcal{T}(G) = \mathcal{T}(G - v) + \sum_{k=1}^{n-1} \sum_{i=0}^{|N(v)|}
  (k(k - i) + 1) S_{N(v), i}(G - v, k)$ for any graph $G$ of order $n$ and vertex $v$. When
  $n = 1$ ($G \simeq K_1$), $G - v$ is the empty graph of order $0$, so $\mathcal{T}(G) = 1$,
  $\mathcal{T}(G - v) = 0$, and the $k = 1 \dots 0$ sum is empty ($0 \ne 1$). In the proof
  (line 402), reindexing $\sum_{k=1}^{n} k S_{N(v),i}(G-v, k-1)$ drops the $k = 0$ term
  $S_{\emptyset, 0}(\emptyset, 0) = 1$. The identity holds unconditionally for all $n \ge 1$ when
  summed over $k = 0 \dots n - 1$ (`lem_AddNode_twoBell`), and with lower limit $k = 1$ under the
  additional assumption $2 \le n$ (`lem_AddNode_twoBell_of_two_le`); the $n = 1$ discrepancy is
  witnessed by `lem_AddNode_twoBell_one_counterexample`.
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Nat Finset

section Section1

variable {V : Type*}

/-- Universal upper bound on the average number of colors: $\mathcal{A}(G) \le |V|$ for every
finite graph `G`. -/
theorem avgColorCount_le_order [Finite V] (G : SimpleGraph V) :
    G.avgColorCount ≤ (Nat.card V : ℚ) :=
  G.avgColorCount_le_card

/-- Average color count of the complete graph: $\mathcal{A}(K_n) = n$. -/
theorem avgColorCount_completeGraph [Finite V] :
    (completeGraph V).avgColorCount = (Nat.card V : ℚ) :=
  avgColorCount_top

/-- Rigidity of the upper bound: $\mathcal{A}(G) = |V|$ if and only if `G` is complete. -/
theorem avgColorCount_eq_order_iff [Finite V] (G : SimpleGraph V) :
    G.avgColorCount = (Nat.card V : ℚ) ↔ G = completeGraph V :=
  G.avgColorCount_eq_card_iff

end Section1

section Section2

private lemma not_colorable_compl_pathGraph_five_of_le_two {k : ℕ} (hk : k ≤ 2) :
    ¬ (pathGraph 5)ᶜ.Colorable k := by
  intro hc
  let c := hc.some
  let f : Fin 3 → Fin 5 := ![0, 2, 4]
  have hadj : ∀ i j : Fin 3, i ≠ j → (pathGraph 5)ᶜ.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · decide
    · decide
    · decide
    · exact False.elim (hij rfl)
    · decide
    · decide
    · decide
    · exact False.elim (hij rfl)
  have hinj : Function.Injective (fun i : Fin 3 ↦ c (f i)) := fun i j h ↦ by
    by_contra hne
    exact c.valid (hadj i j hne) h
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Graphical Bell number of the $5$-path complement: $\mathcal{B}(\overline{P_5}) = 8$. -/
theorem graphicalBell_compl_pathGraph_five : (pathGraph 5)ᶜ.graphicalBell = 8 := by
  rw [graphicalBell_compl_pathGraph 5]
  decide

/-- Graphical $2$-Bell number of the $5$-path complement: $\mathcal{T}(\overline{P_5}) = 30$. -/
theorem graphicalTwoBell_compl_pathGraph_five : (pathGraph 5)ᶜ.graphicalTwoBell = 30 := by
  have h5 := five_mul_graphicalTwoBell_compl_pathGraph (n := 5) (by omega)
  have hfib6 : Nat.fib 6 = 8 := by decide
  have hfib7 : Nat.fib 7 = 13 := by decide
  rw [show 5 + 2 = 7 by omega, show 5 + 1 = 6 by omega, show 2 * 5 - 1 = 9 by omega,
    hfib6, hfib7] at h5
  omega

/-- Average color count of the $5$-path complement:
$\mathcal{A}(\overline{P_5}) = 30 / 8 = 15 / 4$. -/
theorem avgColorCount_compl_pathGraph_five : (pathGraph 5)ᶜ.avgColorCount = 15 / 4 := by
  rw [avgColorCount_def, graphicalBell_compl_pathGraph_five, graphicalTwoBell_compl_pathGraph_five]
  norm_num

private lemma compl_pathGraph_five_three_four_eq :
    (pathGraph 5)ᶜ.colorPartitionCount 3 = 3 ∧
      (pathGraph 5)ᶜ.colorPartitionCount 4 = 4 := by
  have h0 : (pathGraph 5)ᶜ.colorPartitionCount 0 = 0 := colorPartitionCount_zero_of_nonempty
  have h1 : (pathGraph 5)ᶜ.colorPartitionCount 1 = 0 :=
    colorPartitionCount_eq_zero_of_not_colorable
      (not_colorable_compl_pathGraph_five_of_le_two (by omega))
  have h2 : (pathGraph 5)ᶜ.colorPartitionCount 2 = 0 :=
    colorPartitionCount_eq_zero_of_not_colorable
      (not_colorable_compl_pathGraph_five_of_le_two (by omega))
  have h5 : (pathGraph 5)ᶜ.colorPartitionCount 5 = 1 := by
    simpa [Nat.card_fin] using (pathGraph 5)ᶜ.colorPartitionCount_card_self
  have hB := (pathGraph 5)ᶜ.graphicalBell_eq_sum_colorPartitionCount
  have hT := (pathGraph 5)ᶜ.graphicalTwoBell_eq_sum_mul_colorPartitionCount
  rw [graphicalBell_compl_pathGraph_five, Nat.card_fin] at hB
  rw [graphicalTwoBell_compl_pathGraph_five, Nat.card_fin] at hT
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h5] at hB hT
  omega

/-- There are `3` non-equivalent $3$-colorings of $\overline{P_5}$: $S(\overline{P_5}, 3) = 3$. -/
theorem colorPartitionCount_compl_pathGraph_five_three :
    (pathGraph 5)ᶜ.colorPartitionCount 3 = 3 :=
  compl_pathGraph_five_three_four_eq.1

/-- There are `4` non-equivalent $4$-colorings of $\overline{P_5}$: $S(\overline{P_5}, 4) = 4$. -/
theorem colorPartitionCount_compl_pathGraph_five_four :
    (pathGraph 5)ᶜ.colorPartitionCount 4 = 4 :=
  compl_pathGraph_five_three_four_eq.2

/-- There is `1` non-equivalent $5$-coloring of $\overline{P_5}$: $S(\overline{P_5}, 5) = 1$. -/
theorem colorPartitionCount_compl_pathGraph_five_five :
    (pathGraph 5)ᶜ.colorPartitionCount 5 = 1 := by
  simpa [Nat.card_fin] using (pathGraph 5)ᶜ.colorPartitionCount_card_self

end Section2

section Section3

variable {V W W₁ W₂ : Type*}

/-- Edge deletion-contraction recurrence for $S(G, k)$ (Equation (1)):
for $uv \in E(G)$, $S(G, k) = S(G - uv, k) - S(G_{\mid uv}, k)$. -/
theorem recs_minus [Finite V] (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G.deleteEdges {s(u, v)}).colorPartitionCount k -
        (G.mergeVertices u v).colorPartitionCount k :=
  colorPartitionCount_eq_deleteEdges_sub_mergeVertices G hadj k

/-- Non-edge addition-contraction recurrence for $S(G, k)$ (Equation (2)):
for distinct non-adjacent $u, v$, $S(G, k) = S(G + uv, k) + S(G_{\mid uv}, k)$. -/
theorem recs_plus [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (k : ℕ) :
    G.colorPartitionCount k =
      (G ⊔ edge u v).colorPartitionCount k + (G.mergeVertices u v).colorPartitionCount k :=
  colorPartitionCount_eq_sup_edge_add_mergeVertices G huv hnadj k

/-- Edge deletion-contraction recurrence for $\mathcal{B}(G)$ (Equation (3), first part):
for $uv \in E(G)$, $\mathcal{B}(G) = \mathcal{B}(G - uv) - \mathcal{B}(G_{\mid uv})$. -/
theorem rec_minus_bell [Finite V] (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.graphicalBell =
      (G.deleteEdges {s(u, v)}).graphicalBell - (G.mergeVertices u v).graphicalBell :=
  graphicalBell_eq_deleteEdges_sub_mergeVertices G hadj

/-- Edge deletion-contraction recurrence for $\mathcal{T}(G)$ (Equation (3), second part):
for $uv \in E(G)$, $\mathcal{T}(G) = \mathcal{T}(G - uv) - \mathcal{T}(G_{\mid uv})$. -/
theorem rec_minus_twoBell [Finite V] (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.graphicalTwoBell =
      (G.deleteEdges {s(u, v)}).graphicalTwoBell - (G.mergeVertices u v).graphicalTwoBell :=
  graphicalTwoBell_eq_deleteEdges_sub_mergeVertices G hadj

/-- Edge deletion-contraction recurrences for $\mathcal{B}(G)$ and $\mathcal{T}(G)$
(Equation (3)). -/
theorem rec_minus [Finite V] (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.graphicalBell =
        (G.deleteEdges {s(u, v)}).graphicalBell - (G.mergeVertices u v).graphicalBell ∧
      G.graphicalTwoBell =
        (G.deleteEdges {s(u, v)}).graphicalTwoBell -
          (G.mergeVertices u v).graphicalTwoBell :=
  ⟨rec_minus_bell G hadj, rec_minus_twoBell G hadj⟩

/-- Non-edge addition-contraction recurrence for $\mathcal{B}(G)$ (Equation (4), first part):
for distinct non-adjacent $u, v$,
$\mathcal{B}(G) = \mathcal{B}(G + uv) + \mathcal{B}(G_{\mid uv})$. -/
theorem rec_plus_bell [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    G.graphicalBell = (G ⊔ edge u v).graphicalBell + (G.mergeVertices u v).graphicalBell :=
  graphicalBell_eq_sup_edge_add_mergeVertices G huv hnadj

/-- Non-edge addition-contraction recurrence for $\mathcal{T}(G)$ (Equation (4), second part):
for distinct non-adjacent $u, v$,
$\mathcal{T}(G) = \mathcal{T}(G + uv) + \mathcal{T}(G_{\mid uv})$. -/
theorem rec_plus_twoBell [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    G.graphicalTwoBell =
      (G ⊔ edge u v).graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell :=
  graphicalTwoBell_eq_sup_edge_add_mergeVertices G huv hnadj

/-- Non-edge addition-contraction recurrences for $\mathcal{B}(G)$ and $\mathcal{T}(G)$
(Equation (4)). -/
theorem rec_plus [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalBell = (G ⊔ edge u v).graphicalBell + (G.mergeVertices u v).graphicalBell ∧
      G.graphicalTwoBell =
        (G ⊔ edge u v).graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell :=
  ⟨rec_plus_bell G huv hnadj, rec_plus_twoBell G huv hnadj⟩

/-- Additivity of the average color count under complete join:
$\mathcal{A}(G_1 + G_2) = \mathcal{A}(G_1) + \mathcal{A}(G_2)$. -/
theorem thm_avColJoin [Finite V] [Finite W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁.join G₂).avgColorCount = G₁.avgColorCount + G₂.avgColorCount :=
  avgColorCount_join G₁ G₂

/-- Dominant-vertex recurrence: if `v` is universal (dominant) in `G`, then
$\mathcal{A}(G) = \mathcal{A}(G - v) + 1$. -/
theorem cor_pro_dominant [Finite V] (G : SimpleGraph V) {v : V} (hv : G.IsUniversal v) :
    G.avgColorCount = (G.induce ({v}ᶜ : Set V)).avgColorCount + 1 :=
  avgColorCount_of_isUniversal G hv

/-- Single-vertex addition formula for $\mathcal{B}(G)$ (valid for all orders $n \ge 1$):
$\mathcal{B}(G) = \mathcal{B}(G - v) +
\sum_{k=1}^{n - 1} \sum_{i=0}^{|N(v)|} (k - i) S_{N(v), i}(G - v, k)$. -/
theorem lem_AddNode_bell [Finite V] (G : SimpleGraph V) (v : V) :
    G.graphicalBell =
      (G.induce ({v}ᶜ : Set V)).graphicalBell +
        ∑ k ∈ Finset.Icc 1 (Nat.card V - 1),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k - i) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < Nat.card V := Nat.card_pos
  have h := graphicalBell_eq_induce_compl_add_sum G v
  have hsplit : Nat.card V = (Nat.card V - 1) + 1 := by omega
  have hsum :
      ∑ k ∈ Finset.range (Nat.card V),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k - i) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k =
        ∑ k ∈ Finset.Icc 1 (Nat.card V - 1),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k - i) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    have hzero :
        ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
          (0 - i) *
            (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
              (Subtype.val ⁻¹' G.neighborSet v) i 0 = 0 := by simp
    have hIco : Finset.Ico 1 (Nat.card V - 1 + 1) = Finset.Icc 1 (Nat.card V - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hzero, zero_add, hIco]
  rw [h, hsum]

/-- Repaired single-vertex addition formula for $\mathcal{T}(G)$ (summing $k = 0 \dots n - 1$,
valid for all orders $n \ge 1$):
$\mathcal{T}(G) = \mathcal{T}(G - v) +
\sum_{k=0}^{n - 1} \sum_{i=0}^{|N(v)|} (k(k - i) + 1) S_{N(v), i}(G - v, k)$. -/
theorem lem_AddNode_twoBell [Finite V] (G : SimpleGraph V) (v : V) :
    G.graphicalTwoBell =
      (G.induce ({v}ᶜ : Set V)).graphicalTwoBell +
        ∑ k ∈ Finset.range (Nat.card V),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k * (k - i) + 1) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k :=
  graphicalTwoBell_eq_induce_compl_add_sum G v

/-- Single-vertex addition formula for $\mathcal{T}(G)$ starting at $k = 1$, valid for graphs of
order $n \ge 2$. -/
theorem lem_AddNode_twoBell_of_two_le [Finite V] (G : SimpleGraph V) (v : V)
    (hn : 2 ≤ Nat.card V) :
    G.graphicalTwoBell =
      (G.induce ({v}ᶜ : Set V)).graphicalTwoBell +
        ∑ k ∈ Finset.Icc 1 (Nat.card V - 1),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k * (k - i) + 1) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k := by
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  have hcard_compl : 1 ≤ Nat.card ({v}ᶜ : Set V) := by
    classical
    have : Fintype V := Fintype.ofFinite V
    have : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set ({v} : Set V)]
    have h1 : Fintype.card ({v} : Set V) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨v, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    rw [h1, ← Nat.card_eq_fintype_card]
    omega
  have : Nonempty ({v}ᶜ : Set V) := (Nat.card_pos_iff.1 hcard_compl).1
  have hzero_tot : Gv.colorPartitionCount 0 = 0 := colorPartitionCount_zero_of_nonempty
  have hzero_sub : ∀ i, Gv.colorPartitionSubsetCount Nv i 0 = 0 := fun i ↦ by
    have hsum := Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount Nv 0
    rw [hzero_tot] at hsum
    by_cases hi : i ∈ Finset.range (Nat.card Nv + 1)
    · exact Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (f := fun j ↦ Gv.colorPartitionSubsetCount Nv j 0)
          (fun _ _ ↦ Nat.zero_le _) hi) hsum.symm.le)
    · exact Gv.colorPartitionSubsetCount_eq_zero_of_card_lt
        (by rw [Finset.mem_range, not_lt] at hi; omega)
  have h := lem_AddNode_twoBell G v
  have hsplit : Nat.card V = (Nat.card V - 1) + 1 := by omega
  have hsum :
      ∑ k ∈ Finset.range (Nat.card V),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k * (k - i) + 1) * Gv.colorPartitionSubsetCount Nv i k =
        ∑ k ∈ Finset.Icc 1 (Nat.card V - 1),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k * (k - i) + 1) * Gv.colorPartitionSubsetCount Nv i k := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    have h0 :
        ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
          (0 * (0 - i) + 1) * Gv.colorPartitionSubsetCount Nv i 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero_sub i, mul_zero]
    have hIco : Finset.Ico 1 (Nat.card V - 1 + 1) = Finset.Icc 1 (Nat.card V - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h0, zero_add, hIco]
  rw [h]
  exact congrArg (_ + ·) hsum

/-- Counterexample at order $n = 1$ showing that the $k = 1 \dots n - 1$ form of the
single-vertex $\mathcal{T}(G)$ formula in `lem:AddNode` fails on $K_1$. -/
theorem lem_AddNode_twoBell_one_counterexample :
    (⊤ : SimpleGraph (Fin 1)).graphicalTwoBell ≠
      ((⊤ : SimpleGraph (Fin 1)).induce ({(0 : Fin 1)}ᶜ : Set (Fin 1))).graphicalTwoBell +
        ∑ k ∈ Finset.Icc 1 (Nat.card (Fin 1) - 1),
          ∑ i ∈ Finset.range (Nat.card ((⊤ : SimpleGraph (Fin 1)).neighborSet 0) + 1),
            (k * (k - i) + 1) *
              ((⊤ : SimpleGraph (Fin 1)).induce
                ({(0 : Fin 1)}ᶜ : Set (Fin 1))).colorPartitionSubsetCount
                (Subtype.val ⁻¹' (⊤ : SimpleGraph (Fin 1)).neighborSet 0) i k := by
  have : IsEmpty ({(0 : Fin 1)}ᶜ : Set (Fin 1)) := ⟨fun ⟨x, hx⟩ ↦ hx (Fin.eq_zero x)⟩
  have hL : (⊤ : SimpleGraph (Fin 1)).graphicalTwoBell = 1 := graphicalTwoBell_unique _
  have hR1 : ((⊤ : SimpleGraph (Fin 1)).induce ({(0 : Fin 1)}ᶜ : Set (Fin 1))).graphicalTwoBell =
      0 := graphicalTwoBell_of_isEmpty
  have hIcc : Finset.Icc 1 (Nat.card (Fin 1) - 1) = ∅ := by
    rw [Nat.card_fin]
    decide
  rw [hL, hR1, hIcc, Finset.sum_empty]
  decide

/-- Strict vertex-deletion monotonicity (`ℕ` truncated subtraction form): if
`((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤ (G.induce (G.neighborSet v)).chromaticNumber`,
then $\mathcal{A}(G - v) < \mathcal{A}(G)$. -/
theorem thm_xhi [Finite V] (G : SimpleGraph V) (v : V)
    (hchi : ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤
      (G.induce (G.neighborSet v)).chromaticNumber) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount :=
  avgColorCount_induce_compl_lt_of_le_chromaticNumber G v hchi

/-- Strict vertex-deletion monotonicity (`ℤ` integer subtraction form): if
`(Nat.card (G.neighborSet v) : ℤ) - 3 ≤ ((G.induce (G.neighborSet v)).chromaticNumber.toNat : ℤ)`,
then $\mathcal{A}(G - v) < \mathcal{A}(G)$. -/
theorem thm_xhi_int [Finite V] (G : SimpleGraph V) (v : V)
    (hchi : (Nat.card (G.neighborSet v) : ℤ) - 3 ≤
      ((G.induce (G.neighborSet v)).chromaticNumber.toNat : ℤ)) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount := by
  classical
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  have hcol : (G.induce (G.neighborSet v)).Colorable (Fintype.card (G.neighborSet v)) :=
    (G.induce (G.neighborSet v)).colorable_of_fintype
  have hne : (G.induce (G.neighborSet v)).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.2 ⟨_, hcol⟩
  have hnat : Nat.card (G.neighborSet v) - 3 ≤
      (G.induce (G.neighborSet v)).chromaticNumber.toNat := by omega
  have hle : ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤
      (G.induce (G.neighborSet v)).chromaticNumber := by
    calc
      ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞)
          ≤ ((G.induce (G.neighborSet v)).chromaticNumber.toNat : ℕ∞) := Nat.cast_le.2 hnat
      _ = (G.induce (G.neighborSet v)).chromaticNumber := ENat.natCast_toNat hne
  exact thm_xhi G v hle

/-- Deleting a vertex `v` of degree at most `4` strictly decreases $\mathcal{A}(G)$. -/
theorem cor_deg_le_four [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V)
    (hdeg : G.degree v ≤ 4) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount :=
  avgColorCount_induce_compl_lt_of_degree_le_four G v hdeg

/-- Deleting a vertex `v` with $|N(v)| \le 4$ strictly decreases $\mathcal{A}(G)$
(without requiring `DecidableRel G.Adj`). -/
theorem cor_ncard_neighborSet_le_four [Finite V] (G : SimpleGraph V) (v : V)
    (hdeg : Nat.card (G.neighborSet v) ≤ 4) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount :=
  avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four G v hdeg

/-- Deleting a simplicial vertex `v` strictly decreases $\mathcal{A}(G)$. -/
theorem cor_addLinkedToClique [Finite V] (G : SimpleGraph V) (v : V) (hv : G.IsSimplicial v) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount :=
  avgColorCount_induce_compl_lt_of_isSimplicial G v hv

/-- Deleting an edge `vw` incident to a simplicial vertex `v` strictly decreases
$\mathcal{A}(G)$. -/
theorem thm_removeSimplicialEdge [Finite V] (G : SimpleGraph V) {v w : V}
    (hv : G.IsSimplicial v) (hadj : G.Adj v w) :
    (G.deleteEdges {s(v, w)}).avgColorCount < G.avgColorCount :=
  avgColorCount_deleteEdges_lt_of_isSimplicial G v hv hadj

/-- Clique-basis expansion of $\mathcal{B}(G \oplus_g H)$ over $k = 1 \dots |W|$ when
`[Nonempty W]`. -/
theorem lem_colUnion_bell [Finite V] [Finite W] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).graphicalBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card W),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell := by
  have h := graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top G H
  have h0 : H.colorPartitionCount 0 = 0 := colorPartitionCount_zero_of_nonempty
  have hIco : Finset.Ico 1 (Nat.card W + 1) = Finset.Icc 1 (Nat.card W) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), h0, zero_mul, zero_add, hIco] at h
  exact h

/-- General clique-basis expansion of $\mathcal{B}(G \oplus_g H)$ over $k = 0 \dots |W|$
(including empty $H$). -/
theorem lem_colUnion_bell_range [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).graphicalBell =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell :=
  graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top G H

/-- Clique-basis expansion of $\mathcal{T}(G \oplus_g H)$ over $k = 1 \dots |W|$ when
`[Nonempty W]`. -/
theorem lem_colUnion_twoBell [Finite V] [Finite W] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).graphicalTwoBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card W),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell := by
  have h := graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top G H
  have h0 : H.colorPartitionCount 0 = 0 := colorPartitionCount_zero_of_nonempty
  have hIco : Finset.Ico 1 (Nat.card W + 1) = Finset.Icc 1 (Nat.card W) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), h0, zero_mul, zero_add, hIco] at h
  exact h

/-- General clique-basis expansion of $\mathcal{T}(G \oplus_g H)$ over $k = 0 \dots |W|$
(including empty $H$). -/
theorem lem_colUnion_twoBell_range [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell :=
  graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top G H

/-- Stirling cross-product comparison criterion for disjoint unions (`k' ≥ 0`):
if $S(H_1, k)\,S(H_2, k') \ge S(H_2, k)\,S(H_1, k')$ for all $k > k' \ge 0$ with at least one
strict pair, then $\mathcal{A}(G \oplus_g H_1) > \mathcal{A}(G \oplus_g H_2)$. -/
theorem thm_crossProductAvCol [Finite V] [Finite W₁] [Finite W₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hle : ∀ ⦃k k' : ℕ⦄, k' < k →
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' ≤
        H₁.colorPartitionCount k * H₂.colorPartitionCount k')
    (hlt : ∃ k k' : ℕ, k' < k ∧
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' <
        H₁.colorPartitionCount k * H₂.colorPartitionCount k') :
    (G ⊕g H₂).avgColorCount < (G ⊕g H₁).avgColorCount :=
  avgColorCount_sum_lt_of_stirling_cross G H₁ H₂ hle hlt

/-- Stirling cross-product comparison criterion restricted to `1 ≤ k' < k` when both `W₁` and
`W₂` are nonempty (which is also forced by the strict-pair hypothesis). -/
theorem thm_crossProductAvCol_of_one_le [Finite V] [Finite W₁] [Finite W₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hle : ∀ ⦃k k' : ℕ⦄, 1 ≤ k' → k' < k →
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' ≤
        H₁.colorPartitionCount k * H₂.colorPartitionCount k')
    (hlt : ∃ k k' : ℕ, 1 ≤ k' ∧ k' < k ∧
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' <
        H₁.colorPartitionCount k * H₂.colorPartitionCount k') :
    (G ⊕g H₂).avgColorCount < (G ⊕g H₁).avgColorCount := by
  obtain ⟨k₀, k₀', hk₀', hlt₀, hstrict⟩ := hlt
  have hpos_prod : 0 < H₁.colorPartitionCount k₀ * H₂.colorPartitionCount k₀' :=
    lt_of_le_of_lt (Nat.zero_le _) hstrict
  have hpos1 : 0 < H₁.colorPartitionCount k₀ := Nat.pos_of_mul_pos_right hpos_prod
  have hpos2 : 0 < H₂.colorPartitionCount k₀' := Nat.pos_of_mul_pos_left hpos_prod
  have hne1 : Nonempty W₁ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : H₁.colorPartitionCount k₀ = 0 :=
      colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_of_isEmpty]; omega)
    omega
  have hne2 : Nonempty W₂ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : H₂.colorPartitionCount k₀' = 0 :=
      colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_of_isEmpty]; omega)
    omega
  refine thm_crossProductAvCol G H₁ H₂ (fun k k' hkk' ↦ ?_) ⟨k₀, k₀', hlt₀, hstrict⟩
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · have : Nonempty W₁ := hne1
    have : Nonempty W₂ := hne2
    simp
  · exact hle hk' hkk'

/-- Positive linear-combination comparison criterion for $\mathcal{A}$ over any linearly ordered
field `𝕜` (such as `ℚ` or `ℝ`) for a nonempty finite family `F : ∀ i : Fin r, SimpleGraph (U i)`. -/
theorem thm_pro_avcolInfSum {V W 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Finite V] [Finite W] {r : ℕ} [NeZero r] {U : Fin r → Type*} [∀ i, Finite (U i)]
    (G : SimpleGraph V) (H : SimpleGraph W) (F : ∀ i : Fin r, SimpleGraph (U i))
    (α : Fin r → 𝕜) (hα : ∀ i, 0 < α i)
    (hB : (G.graphicalBell : 𝕜) =
      (H.graphicalBell : 𝕜) + ∑ i : Fin r, α i * ((F i).graphicalBell : 𝕜))
    (hT : (G.graphicalTwoBell : 𝕜) =
      (H.graphicalTwoBell : 𝕜) + ∑ i : Fin r, α i * ((F i).graphicalTwoBell : 𝕜))
    (hlt : ∀ i, (F i).avgColorCount < H.avgColorCount) :
    G.avgColorCount < H.avgColorCount :=
  avgColorCount_lt_of_eq_add_sum (s := Finset.univ) (fun i _ ↦ hα i) Finset.univ_nonempty
    hB hT (fun i _ ↦ Rat.cast_lt.2 (hlt i))

end Section3

section Section4

variable {V W : Type*}

/-- Average color count of an empty (edgeless) graph $\overline{K_n}$:
$\mathcal{A}(\overline{K_n}) = (B_{n + 1} - B_n) / B_n$. -/
theorem prop_avcol_empty_graph [Finite V] :
    (⊥ : SimpleGraph V).avgColorCount =
      (((Nat.card V + 1).bell : ℚ) - ((Nat.card V).bell : ℚ)) / ((Nat.card V).bell : ℚ) := by
  have hle : (Nat.card V).bell ≤ (Nat.card V + 1).bell := by
    rw [Nat.bell_succ]
    have h0 : 0 ∈ Finset.Iic (Nat.card V) := by simp
    have hle' := Finset.single_le_sum (f := fun k ↦ (Nat.card V).choose k *
        (Nat.card V - k).bell) (fun _ _ ↦ Nat.zero_le _) h0
    simpa using hle'
  rw [avgColorCount_bot, Nat.cast_sub hle]

/-- Average color count of a tree disjoint-unioned with an edgeless graph:
$\mathcal{A}(T \oplus_g p K_1) =
\left(\sum_{i=0}^{p} \binom{p}{i} B_{n + i}\right) /
\left(\sum_{i=0}^{p} \binom{p}{i} B_{n + i - 1}\right)$. -/
theorem prop_avcol_tree_sum_empty [Finite V] [Finite W] {T : SimpleGraph V} (hT : T.IsTree) :
    (T ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (Nat.card V + i).bell : ℕ) : ℚ) /
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (Nat.card V + i - 1).bell : ℕ) : ℚ) :=
  hT.avgColorCount_sum_bot

/-- Average color count of a cycle $C_n$ ($n \ge 3$) disjoint-unioned with an edgeless graph:
$\mathcal{A}(C_n \oplus_g p K_1) =
\left(\sum_{j=1}^{n - 1} (-1)^{j + 1} \sum_{i=0}^{p} \binom{p}{i} B_{n + i - j + 1}\right) /
\left(\sum_{j=1}^{n - 1} (-1)^{j + 1} \sum_{i=0}^{p} \binom{p}{i} B_{n + i - j}\right)$. -/
theorem prop_avcol_cycle_sum_empty [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j + 1).bell : ℤ) : ℤ) : ℚ) /
      ((∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j).bell : ℤ) : ℤ) : ℚ) :=
  avgColorCount_cycleGraph_sum_bot hn

/-- Average color count of the path graph $P_n$ ($n \ge 1$):
$\mathcal{A}(P_n) = B_n / B_{n - 1}$. -/
theorem prop_avcol_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).avgColorCount = (n.bell : ℚ) / ((n - 1).bell : ℚ) :=
  avgColorCount_pathGraph hn

private def isoPathGraphSuccComplLast (n : ℕ) :
    ((pathGraph (n + 1)).induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))) ≃g pathGraph n where
  toFun x := ⟨x.1.val, by
    have hlt := x.1.isLt
    have hne : x.1.val ≠ n := fun h ↦ x.2 (Fin.ext (h.trans (Fin.val_last n).symm))
    omega⟩
  invFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    simp [pathGraph_adj]

/-- Strict monotonicity of the average color count of path graphs:
$\mathcal{A}(P_n) < \mathcal{A}(P_{n + 1})$ for all $n \in \mathbb{N}$. -/
theorem avgColorCount_pathGraph_lt_succ (n : ℕ) :
    (pathGraph n).avgColorCount < (pathGraph (n + 1)).avgColorCount := by
  have hsim : (pathGraph (n + 1)).IsSimplicial (Fin.last n) := by
    intro x hx y hy hne
    rw [mem_neighborSet, pathGraph_adj, Fin.val_last] at hx hy
    have hxn : x.val + 1 = n := by omega
    have hyn : y.val + 1 = n := by omega
    exact False.elim (hne (Fin.ext (by omega)))
  have hlt := cor_addLinkedToClique (pathGraph (n + 1)) (Fin.last n) hsim
  rwa [(isoPathGraphSuccComplLast n).avgColorCount_eq] at hlt

/-- Strict log-convexity of Bell numbers (Section 1):
$B_n^2 < B_{n - 1} B_{n + 1}$ for all $n \ge 1$. -/
theorem bell_sq_lt_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    n.bell ^ 2 < (n - 1).bell * (n + 1).bell := by
  have hlt := avgColorCount_pathGraph_lt_succ n
  rw [prop_avcol_pathGraph hn, prop_avcol_pathGraph (by omega : 1 ≤ n + 1),
    Nat.add_sub_cancel] at hlt
  have hB1 : 0 < (n - 1).bell := by
    rw [← graphicalBell_pathGraph hn]
    exact graphicalBell_pos
  have hB2 : 0 < n.bell := by
    rw [← Nat.add_sub_cancel n 1, ← graphicalBell_pathGraph (n := n + 1) (by omega)]
    exact graphicalBell_pos
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 hB1) (Nat.cast_pos.2 hB2)] at hlt
  have hnat : n.bell * n.bell < (n + 1).bell * (n - 1).bell := by exact_mod_cast hlt
  nlinarith

/-- Average color count of a clique disjoint-unioned with an edgeless graph:
$\mathcal{A}(K_n \oplus_g p K_1) =
\left(\sum_{k=n}^{n+p} k \sum_{j=0}^{n} \binom{k-j}{n-j}\binom{n}{j}(n-j)!
\stirlings{p}{k-j}\right) /
\left(\sum_{k=n}^{n+p} \sum_{j=0}^{n} \binom{k-j}{n-j}\binom{n}{j}(n-j)!
\stirlings{p}{k-j}\right)$. -/
theorem prop_KnpK1 [Finite V] [Finite W] :
    (completeGraph V ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        k * ∑ j ∈ Finset.range (Nat.card V + 1),
          (k - j).choose (Nat.card V - j) * (Nat.card V).choose j * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) : ℕ) : ℚ) /
      ((∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        ∑ j ∈ Finset.range (Nat.card V + 1),
          (k - j).choose (Nat.card V - j) * (Nat.card V).choose j * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) : ℕ) : ℚ) := by
  rw [completeGraph_eq_top, avgColorCount_top_sum_bot]
  congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Average color count of the path complement $\overline{P_n}$ ($n \ge 1$):
$\mathcal{A}(\overline{P_n}) = \frac{(n + 1) F_{n + 2} + (2 n - 1) F_{n + 1}}{5 F_{n + 1}}$. -/
theorem prop_totColFibo {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n)ᶜ.avgColorCount =
      (((n + 1) * Nat.fib (n + 2) + (2 * n - 1) * Nat.fib (n + 1) : ℕ) : ℚ) /
        (5 * (Nat.fib (n + 1) : ℚ)) :=
  avgColorCount_compl_pathGraph hn

/-- Average color count of the cycle complement $\overline{C_n}$ ($n \ge 4$) in Fibonacci form:
$\mathcal{A}(\overline{C_n}) = \frac{n F_{n + 1}}{F_{n + 1} + F_{n - 1}}$. -/
theorem prop_avcol_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.avgColorCount =
      ((n * Nat.fib (n + 1) : ℕ) : ℚ) / ((Nat.fib (n + 1) + Nat.fib (n - 1) : ℕ) : ℚ) :=
  avgColorCount_compl_cycleGraph hn

/-- Average color count of the cycle complement $\overline{C_n}$ ($n \ge 4$) in Lucas form:
$\mathcal{A}(\overline{C_n}) = \frac{n F_{n + 1}}{L_n}$, where $L_n = V_n(1, -1)$. -/
theorem prop_avcol_compl_cycleGraph_lucasV {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.avgColorCount =
      ((n * Nat.fib (n + 1) : ℕ) : ℚ) / ((LinearRecurrence.lucasV (1 : ℤ) (-1) n : ℤ) : ℚ) :=
  avgColorCount_compl_cycleGraph_eq_lucasV hn

end Section4

end Papers.arxiv_2104_14172
