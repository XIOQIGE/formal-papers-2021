module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Anaelle Hertz, Hadrien Mélot,
   "Using Graph Theory to Derive Inequalities for the Bell Numbers", arXiv:2104.00552,
   https://arxiv.org/abs/2104.00552. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Dobinski
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations and Graphical Bell Identities for `arXiv:2104.00552`

This module formalizes Sections 1 and 2 of Hertz–Hertz–Mélot (*Using Graph Theory to Derive
Inequalities for the Bell Numbers*, `arXiv:2104.00552`): the Bell, $2$-Bell, and average-block
sequences (including Dobiński's formula), graphical Stirling/Bell/average-color formulas for empty
graphs and $C_5$, the deletion-contraction recurrences, and the seven structural propositions.

## Main declarations

* `Papers.arxiv_2104_00552.seqTwoBell`, `Papers.arxiv_2104_00552.seqAvgBell`: the
  $2$-Bell sequence $T_n = \sum_{k=0}^{n+1} k \genfrac{\{}{\}}{0pt}{}{n+1}{k}$ and the
  Odlyzko–Richmond average block count $A_n = T_{n-1} / B_n$.
* `Papers.arxiv_2104_00552.hasSum_bell_div_factorial`,
  `Papers.arxiv_2104_00552.dobinski_bell`: Dobiński's series representation of $B_n$.
* `Papers.arxiv_2104_00552.graphicalBell_bot_fin`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_bot_fin`,
  `Papers.arxiv_2104_00552.avgColorCount_bot_fin`,
  `Papers.arxiv_2104_00552.colorPartitionCount_cycleGraph_five`,
  `Papers.arxiv_2104_00552.graphicalBell_cycleGraph_five`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_cycleGraph_five`,
  `Papers.arxiv_2104_00552.avgColorCount_cycleGraph_five`: empty-graph and $C_5$ evaluations.
* `Papers.arxiv_2104_00552.prop_one`, `Papers.arxiv_2104_00552.duncan_tree_colorPartitionCount`,
  `Papers.arxiv_2104_00552.prop_two`, `Papers.arxiv_2104_00552.prop_three`,
  `Papers.arxiv_2104_00552.prop_four`, `Papers.arxiv_2104_00552.prop_five`,
  `Papers.arxiv_2104_00552.prop_six`, `Papers.arxiv_2104_00552.prop_seven`,
  `Papers.arxiv_2104_00552.section_two_joint_nonvacuity`: Section 2 propositions,
  deletion-contraction identities, and non-degenerate joint-hypothesis witness.

## Source correspondence

* Section 1 (`arXiv:2104.00552`): `seqTwoBell`, `seqTwoBell_eq_bell_sub`, `seqAvgBell`,
  `hasSum_bell_div_factorial`, `dobinski_bell`, `bell_values`, `seqTwoBell_values`,
  `graphicalBell_eq_sum_chromaticNumber`, `graphicalTwoBell_eq_sum_mul_chromaticNumber`,
  `graphicalBell_bot_fin`, `graphicalTwoBell_bot_fin`, `avgColorCount_bot_fin`,
  `colorPartitionCount_cycleGraph_five`, `graphicalBell_cycleGraph_five`,
  `graphicalTwoBell_cycleGraph_five`, `avgColorCount_cycleGraph_five`.
* `rec_minusk`–`rec_plus`: `colorPartitionCount_edge_deletion_contraction`,
  `colorPartitionCount_nonedge_deletion_contraction`, `graphicalBell_edge_deletion_contraction`,
  `graphicalTwoBell_edge_deletion_contraction`, `graphicalBell_nonedge_deletion_contraction`,
  `graphicalTwoBell_nonedge_deletion_contraction`.
* `prop:1`–`prop:7`: `prop_one`, `duncan_tree_colorPartitionCount`, `prop_two`, `prop_three`,
  `prop_four`, `prop_five`, `prop_six`, `prop_seven`.

## Formalization Notes

* Section 2 notes $S(T, k) = \genfrac{\{}{\}}{0pt}{}{n-1}{k}$ in prose before writing
  $\genfrac{\{}{\}}{0pt}{}{n-1}{k-1}$ in the proof; `duncan_tree_colorPartitionCount` proves the
  valid index-shifted formula $\genfrac{\{}{\}}{0pt}{}{n-1}{k-1}$ for $k \ge 1$ (see `Errata`).
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2104_00552

section Section1

/-- The `n`-th $2$-Bell number $T_n = \sum_{k=0}^{n+1} k \genfrac{\{}{\}}{0pt}{}{n+1}{k}$. -/
def seqTwoBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2), k * (n + 1).stirlingSecond k

/-- Definitional unfolding of `seqTwoBell`. -/
theorem seqTwoBell_def (n : ℕ) :
    seqTwoBell n = ∑ k ∈ Finset.range (n + 2), k * (n + 1).stirlingSecond k :=
  rfl

/-- Difference identity for the $2$-Bell numbers: $T_n = B_{n+2} - B_{n+1}$. -/
theorem seqTwoBell_eq_bell_sub (n : ℕ) :
    seqTwoBell n = (n + 2).bell - (n + 1).bell := by
  rw [seqTwoBell_def]
  exact SimpleGraph.sum_range_mul_stirlingSecond (n + 1)

/-- The average number of blocks $A_n = T_{n-1} / B_n$ in a partition of `n` elements
(intended for $n \ge 1$; returns $T_0 / B_0 = 1$ at `n = 0` by truncated subtraction). -/
def seqAvgBell (n : ℕ) : ℚ :=
  (seqTwoBell (n - 1) : ℚ) / (n.bell : ℚ)

/-- Definitional unfolding of `seqAvgBell`. -/
theorem seqAvgBell_def (n : ℕ) :
    seqAvgBell n = (seqTwoBell (n - 1) : ℚ) / (n.bell : ℚ) :=
  rfl

/-- Small Bell numbers $B_0, \dots, B_6$: $1, 1, 2, 5, 15, 52, 203$. -/
theorem bell_values :
    Nat.bell 0 = 1 ∧ Nat.bell 1 = 1 ∧ Nat.bell 2 = 2 ∧ Nat.bell 3 = 5 ∧
      Nat.bell 4 = 15 ∧ Nat.bell 5 = 52 ∧ Nat.bell 6 = 203 := by
  have hb3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, show Finset.Iic 2 = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Nat.bell_zero, Nat.bell_one, Nat.bell_two]
    decide
  have hb4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, show Finset.Iic 3 = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Nat.bell_zero, Nat.bell_one, Nat.bell_two, hb3]
    decide
  have hb5 : Nat.bell 5 = 52 := by
    rw [Nat.bell_succ, show Finset.Iic 4 = {0, 1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Nat.bell_zero, Nat.bell_one, Nat.bell_two, hb3, hb4]
    decide
  have hb6 : Nat.bell 6 = 203 := by
    rw [Nat.bell_succ, show Finset.Iic 5 = {0, 1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Nat.bell_zero, Nat.bell_one, Nat.bell_two, hb3, hb4, hb5]
    decide
  exact ⟨Nat.bell_zero, Nat.bell_one, Nat.bell_two, hb3, hb4, hb5, hb6⟩

/-- Small $2$-Bell numbers $T_0, \dots, T_5$: $1, 3, 10, 37, 151, 674$. -/
theorem seqTwoBell_values :
    seqTwoBell 0 = 1 ∧ seqTwoBell 1 = 3 ∧ seqTwoBell 2 = 10 ∧
      seqTwoBell 3 = 37 ∧ seqTwoBell 4 = 151 ∧ seqTwoBell 5 = 674 := by
  have ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have h7 : Nat.bell 7 = 877 := by
    rw [Nat.bell_succ, show Finset.Iic 6 = {0, 1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    decide
  simp only [seqTwoBell_eq_bell_sub, Nat.zero_add, Nat.reduceAdd,
    hb1, hb2, hb3, hb4, hb5, hb6, h7]
  decide

/-- Dobiński's series (`HasSum` form): $\sum_{k=0}^{\infty} k^n / k! = e\,B_n$. -/
theorem hasSum_bell_div_factorial (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n / (k ! : ℝ)) (Real.exp 1 * (n.bell : ℝ)) := by
  have hs := SimpleGraph.hasSum_card_coloring_div_factorial (⊥ : SimpleGraph (Fin n))
  simp only [SimpleGraph.card_coloring_bot, SimpleGraph.graphicalBell_bot, Nat.card_fin] at hs
  push_cast at hs
  exact hs

/-- Dobiński's formula: $B_n = \frac{1}{e} \sum_{k=0}^{\infty} \frac{k^n}{k!}$. -/
theorem dobinski_bell (n : ℕ) :
    (n.bell : ℝ) = (Real.exp 1)⁻¹ * ∑' k : ℕ, (k : ℝ) ^ n / (k ! : ℝ) := by
  have htsum := (hasSum_bell_div_factorial n).tsum_eq
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [htsum, ← mul_assoc, inv_mul_cancel₀ hexp, one_mul]

/-- Graphical Bell number as a sum over $k \ge \chi(G)$ up to $|V|$. -/
theorem graphicalBell_eq_sum_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.graphicalBell =
      ∑ k ∈ (Finset.range (Nat.card V + 1)).filter (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞)),
        G.colorPartitionCount k :=
  G.graphicalBell_eq_sum_colorPartitionCount_chromaticNumber

/-- Graphical $2$-Bell number as a sum over $k \ge \chi(G)$ up to $|V|$. -/
theorem graphicalTwoBell_eq_sum_mul_chromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.graphicalTwoBell =
      ∑ k ∈ (Finset.range (Nat.card V + 1)).filter (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞)),
        k * G.colorPartitionCount k :=
  G.graphicalTwoBell_eq_sum_mul_colorPartitionCount_chromaticNumber

/-- Graphical Bell number of the empty graph $\overline{K_n}$: $\mathcal{B}(\overline{K_n}) = B_n$.
-/
theorem graphicalBell_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).graphicalBell = n.bell := by
  rw [SimpleGraph.graphicalBell_bot, Nat.card_fin]

/-- Graphical $2$-Bell number of $\overline{K_n}$:
$\mathcal{T}(\overline{K_n}) = B_{n+1} - B_n$. -/
theorem graphicalTwoBell_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).graphicalTwoBell = (n + 1).bell - n.bell := by
  rw [SimpleGraph.graphicalTwoBell_bot, Nat.card_fin]

/-- For $n \ge 1$, $\mathcal{T}(\overline{K_n}) = T_{n-1}$. -/
theorem graphicalTwoBell_bot_fin_eq_seqTwoBell {n : ℕ} (hn : 1 ≤ n) :
    (⊥ : SimpleGraph (Fin n)).graphicalTwoBell = seqTwoBell (n - 1) := by
  rw [graphicalTwoBell_bot_fin, seqTwoBell_eq_bell_sub, show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega]

/-- Average color count of $\overline{K_n}$:
$\mathcal{A}(\overline{K_n}) = (B_{n+1} - B_n) / B_n$. -/
theorem avgColorCount_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).avgColorCount =
      (((n + 1).bell - n.bell : ℕ) : ℚ) / (n.bell : ℚ) := by
  rw [SimpleGraph.avgColorCount_bot, Nat.card_fin]

/-- For $n \ge 1$, $\mathcal{A}(\overline{K_n}) = A_n$. -/
theorem avgColorCount_bot_fin_eq_seqAvgBell {n : ℕ} (hn : 1 ≤ n) :
    (⊥ : SimpleGraph (Fin n)).avgColorCount = seqAvgBell n := by
  rw [SimpleGraph.avgColorCount_def, graphicalBell_bot_fin,
    graphicalTwoBell_bot_fin_eq_seqTwoBell hn, seqAvgBell_def]

/-- Graphical Stirling numbers of the $5$-cycle $C_5$: $S(C_5, 3) = 5$, $S(C_5, 4) = 5$,
$S(C_5, 5) = 1$, and $0$ otherwise. -/
theorem colorPartitionCount_cycleGraph_five (k : ℕ) :
    (SimpleGraph.cycleGraph 5).colorPartitionCount k =
      if k = 3 then 5 else if k = 4 then 5 else if k = 5 then 1 else 0 := by
  have h5 := SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (n := 5) (by omega) k
  have h4 := SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (n := 4) (by omega) k
  have h3 := SimpleGraph.colorPartitionCount_cycleGraph_three_sum (⊥ : SimpleGraph (Fin 0)) k
  have he : ∀ a : ℕ, (SimpleGraph.cycleGraph a ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      SimpleGraph.cycleGraph a := fun a ↦
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro (x | i) <;> rintro (y | j)
        · rfl
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  have hp : ∀ a : ℕ, (SimpleGraph.pathGraph a ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      SimpleGraph.pathGraph a := fun a ↦
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro (x | i) <;> rintro (y | j)
        · rfl
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  rw [(he 3).colorPartitionCount_eq, (hp 2).colorPartitionCount_eq,
    (hp 3).colorPartitionCount_eq] at h3
  rw [show 5 - 1 = 4 by omega] at h5
  rw [show 4 - 1 = 3 by omega] at h4
  rw [h4] at h5
  rw [SimpleGraph.colorPartitionCount_pathGraph (by omega : 1 ≤ 5) k,
    SimpleGraph.colorPartitionCount_pathGraph (by omega : 1 ≤ 4) k] at h5
  rw [SimpleGraph.colorPartitionCount_pathGraph (by omega : 1 ≤ 3) k,
    SimpleGraph.colorPartitionCount_pathGraph (by omega : 1 ≤ 2) k] at h3
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [h5]
  · simp only [hk0, ↓reduceIte] at h3 h5
    have hc3 : (SimpleGraph.cycleGraph 3).colorPartitionCount k =
        (3 - 1).stirlingSecond (k - 1) - (2 - 1).stirlingSecond (k - 1) := by omega
    rw [hc3] at h5
    rcases le_or_gt k 5 with hle5 | hgt5
    · rw [h5]
      obtain rfl | rfl | rfl | rfl | rfl :
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals decide
    · have h0 := (SimpleGraph.cycleGraph 5).colorPartitionCount_eq_zero_of_lt
        (by rw [Nat.card_fin]; exact hgt5)
      simp [h0, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega]

/-- Graphical Bell number of $C_5$: $\mathcal{B}(C_5) = 11$. -/
theorem graphicalBell_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).graphicalBell = 11 := by
  rw [SimpleGraph.graphicalBell_eq_sum_colorPartitionCount, Nat.card_fin]
  simp_rw [colorPartitionCount_cycleGraph_five]
  decide

/-- Graphical $2$-Bell number of $C_5$: $\mathcal{T}(C_5) = 40$. -/
theorem graphicalTwoBell_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).graphicalTwoBell = 40 := by
  rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_fin]
  simp_rw [colorPartitionCount_cycleGraph_five]
  decide

/-- Average color count of $C_5$: $\mathcal{A}(C_5) = 40 / 11$. -/
theorem avgColorCount_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).avgColorCount = 40 / 11 := by
  rw [SimpleGraph.avgColorCount_def, graphicalBell_cycleGraph_five,
    graphicalTwoBell_cycleGraph_five]
  norm_num

end Section1

section Section2

/-- Edge deletion-contraction recurrence for $S(G, k)$:
for adjacent `u, v`, $S(G, k) = S(G - uv, k) - S(G_{|uv}, k)$. -/
theorem colorPartitionCount_edge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G.deleteEdges {s(u, v)}).colorPartitionCount k -
        (G.mergeVertices u v).colorPartitionCount k :=
  SimpleGraph.colorPartitionCount_eq_deleteEdges_sub_mergeVertices G hadj k

/-- Non-edge deletion-contraction recurrence for $S(G, k)$:
for distinct non-adjacent `u, v`, $S(G, k) = S(G + uv, k) + S(G_{|uv}, k)$. -/
theorem colorPartitionCount_nonedge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G ⊔ SimpleGraph.edge u v).colorPartitionCount k +
        (G.mergeVertices u v).colorPartitionCount k :=
  SimpleGraph.colorPartitionCount_eq_sup_edge_add_mergeVertices G huv hnadj k

/-- Edge deletion-contraction recurrence for $\mathcal{B}(G)$:
for adjacent `u, v`, $\mathcal{B}(G) = \mathcal{B}(G - uv) - \mathcal{B}(G_{|uv})$. -/
theorem graphicalBell_edge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.graphicalBell =
      (G.deleteEdges {s(u, v)}).graphicalBell - (G.mergeVertices u v).graphicalBell :=
  SimpleGraph.graphicalBell_eq_deleteEdges_sub_mergeVertices G hadj

/-- Edge deletion-contraction recurrence for $\mathcal{T}(G)$:
for adjacent `u, v`, $\mathcal{T}(G) = \mathcal{T}(G - uv) - \mathcal{T}(G_{|uv})$. -/
theorem graphicalTwoBell_edge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.graphicalTwoBell =
      (G.deleteEdges {s(u, v)}).graphicalTwoBell - (G.mergeVertices u v).graphicalTwoBell :=
  SimpleGraph.graphicalTwoBell_eq_deleteEdges_sub_mergeVertices G hadj

/-- Non-edge deletion-contraction recurrence for $\mathcal{B}(G)$:
for distinct non-adjacent `u, v`, $\mathcal{B}(G) = \mathcal{B}(G + uv) + \mathcal{B}(G_{|uv})$. -/
theorem graphicalBell_nonedge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalBell =
      (G ⊔ SimpleGraph.edge u v).graphicalBell + (G.mergeVertices u v).graphicalBell :=
  SimpleGraph.graphicalBell_eq_sup_edge_add_mergeVertices G huv hnadj

/-- Non-edge deletion-contraction recurrence for $\mathcal{T}(G)$:
for distinct non-adjacent `u, v`, $\mathcal{T}(G) = \mathcal{T}(G + uv) + \mathcal{T}(G_{|uv})$. -/
theorem graphicalTwoBell_nonedge_deletion_contraction {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalTwoBell =
      (G ⊔ SimpleGraph.edge u v).graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell :=
  SimpleGraph.graphicalTwoBell_eq_sup_edge_add_mergeVertices G huv hnadj

/-- If a finite graph `G` has a dominating vertex `v` (`G.IsUniversal v`), then
$\mathcal{A}(G) = 1 + \mathcal{A}(G - v)$. -/
theorem prop_one {V : Type*} [Finite V] (G : SimpleGraph V) {v : V} (hv : G.IsUniversal v) :
    G.avgColorCount = 1 + (G.induce ({v}ᶜ : Set V)).avgColorCount := by
  rw [SimpleGraph.avgColorCount_of_isUniversal G hv, add_comm]

/-- For any finite tree `T` of order `n` and any $k \ge 1$,
$S(T, k) = \genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}$. -/
theorem duncan_tree_colorPartitionCount {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) :
    T.colorPartitionCount k = (Nat.card V - 1).stirlingSecond (k - 1) := by
  rw [hT.colorPartitionCount_eq k, ite_eq_right (by omega)]

/-- For any finite tree `T` of order `n`, $\mathcal{B}(T) = B_{n-1}$ and $\mathcal{T}(T) = B_n$. -/
theorem prop_two {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.graphicalBell = (Nat.card V - 1).bell ∧ T.graphicalTwoBell = (Nat.card V).bell :=
  ⟨hT.graphicalBell_eq, hT.graphicalTwoBell_eq⟩

/-- For any finite tree `T` of order $n \ge 1$ and $p$ isolated vertices,
$\mathcal{B}(T \oplus_g p K_1) = \sum_{i=0}^{p} \binom{p}{i} B_{n + i - 1}$ and
$\mathcal{T}(T \oplus_g p K_1) = \sum_{i=0}^{p} \binom{p}{i} B_{n + i}$. -/
theorem prop_three {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V} (hT : T.IsTree) :
    (T ⊕g (⊥ : SimpleGraph W)).graphicalBell =
        ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (Nat.card V + i - 1).bell ∧
      (T ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
        ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (Nat.card V + i).bell :=
  ⟨hT.graphicalBell_sum_bot, hT.graphicalTwoBell_sum_bot⟩

/-- For a cycle $C_n$ of order $n \ge 3$,
$\mathcal{B}(C_n) = \sum_{j=1}^{n-1} (-1)^{j+1} B_{n-j}$ and
$\mathcal{T}(C_n) = \sum_{j=1}^{n-1} (-1)^{j+1} B_{n-j+1}$. -/
theorem prop_four {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).graphicalBell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ) ∧
      ((SimpleGraph.cycleGraph n).graphicalTwoBell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ) := by
  have he : SimpleGraph.cycleGraph n ≃g (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 0))) :=
    { toFun := Sum.inl
      invFun := Sum.elim id Fin.elim0
      left_inv := fun _ ↦ rfl
      right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
      map_rel_iff' := by
        rintro x y
        rfl }
  have hB := SimpleGraph.graphicalBell_cycleGraph_sum_bot (W := Fin 0) hn
  have hT := SimpleGraph.graphicalTwoBell_cycleGraph_sum_bot (W := Fin 0) hn
  rw [← he.graphicalBell_eq, Nat.card_fin] at hB
  rw [← he.graphicalTwoBell_eq, Nat.card_fin] at hT
  simpa using And.intro hB hT

/-- For a cycle $C_n$ ($n \ge 3$) and $p$ isolated vertices,
$\mathcal{B}(C_n \oplus_g p K_1) = \sum_{j=1}^{n-1}(-1)^{j+1}\sum_{i=0}^p \binom{p}{i} B_{n+i-j}$
and
$\mathcal{T}(C_n \oplus_g p K_1) =
\sum_{j=1}^{n-1}(-1)^{j+1}\sum_{i=0}^p \binom{p}{i} B_{n+i-j+1}$. -/
theorem prop_five {W : Type*} [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range (Nat.card W + 1),
              ((Nat.card W).choose i * (n + i - j).bell : ℤ) ∧
      ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range (Nat.card W + 1),
              ((Nat.card W).choose i * (n + i - j + 1).bell : ℤ) :=
  ⟨SimpleGraph.graphicalBell_cycleGraph_sum_bot hn,
    SimpleGraph.graphicalTwoBell_cycleGraph_sum_bot hn⟩

/-- If `v` is a simplicial vertex of a finite graph `G`, then $\mathcal{A}(G) > \mathcal{A}(G - v)$.
-/
theorem prop_six {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) (hv : G.IsSimplicial v) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount :=
  SimpleGraph.avgColorCount_induce_compl_lt_of_isSimplicial G v hv

/-- Positive linear-combination comparison criterion: if
$\mathcal{B}(G) = \mathcal{B}(H) + \sum_{i} \alpha_i \mathcal{B}(F_i)$ and
$\mathcal{T}(G) = \mathcal{T}(H) + \sum_{i} \alpha_i \mathcal{T}(F_i)$ with $r \ge 1$,
$\alpha_i > 0$, and $\mathcal{A}(F_i) < \mathcal{A}(H)$ for all `i`, then
$\mathcal{A}(G) < \mathcal{A}(H)$. -/
theorem prop_seven {V W 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Finite V] [Finite W] {r : ℕ} (hr : 1 ≤ r) {U : Fin r → Type*} [∀ i, Finite (U i)]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : ∀ i, SimpleGraph (U i)} {α : Fin r → 𝕜}
    (hα : ∀ i, 0 < α i)
    (hB : (G.graphicalBell : 𝕜) =
      (H.graphicalBell : 𝕜) + ∑ i : Fin r, α i * ((F i).graphicalBell : 𝕜))
    (hT : (G.graphicalTwoBell : 𝕜) =
      (H.graphicalTwoBell : 𝕜) + ∑ i : Fin r, α i * ((F i).graphicalTwoBell : 𝕜))
    (hlt : ∀ i, (F i).avgColorCount < H.avgColorCount) :
    G.avgColorCount < H.avgColorCount :=
  SimpleGraph.avgColorCount_lt_of_eq_add_sum (𝕜 := 𝕜) (fun i _ ↦ hα i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    hB hT (fun i _ ↦ Rat.cast_lt.2 (hlt i))

end Section2

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for the Section 2 propositions
`prop_one`, `prop_two`, `prop_three`, `prop_six`, and `prop_seven` on non-complete graphs of
order `≥ 3` (`P_3`, `P_4`, and `P_3 ⊕_g K_1`). -/
theorem section_two_joint_nonvacuity :
    (3 ≤ Nat.card (Fin 3) ∧ SimpleGraph.pathGraph 3 ≠ ⊤ ∧
        (SimpleGraph.pathGraph 3).IsUniversal (1 : Fin 3)) ∧
      (3 ≤ Nat.card (Fin 3) ∧ (SimpleGraph.pathGraph 3).IsTree) ∧
      (3 ≤ Nat.card (Fin 3) ∧ SimpleGraph.pathGraph 3 ≠ ⊤ ∧
        (SimpleGraph.pathGraph 3).IsSimplicial (0 : Fin 3)) ∧
      (∃ (r : ℕ) (U : Fin r → Type) (_ : ∀ i, Finite (U i))
          (G : SimpleGraph (Fin 3 ⊕ Fin 1)) (H : SimpleGraph (Fin 4))
          (F : ∀ i, SimpleGraph (U i)) (α : Fin r → ℚ),
        1 ≤ r ∧ 3 ≤ Nat.card (Fin 3 ⊕ Fin 1) ∧ 3 ≤ Nat.card (Fin 4) ∧
          (∀ i, 3 ≤ Nat.card (U i)) ∧ (∀ i, 0 < α i) ∧
          (G.graphicalBell : ℚ) =
            (H.graphicalBell : ℚ) + ∑ i : Fin r, α i * ((F i).graphicalBell : ℚ) ∧
          (G.graphicalTwoBell : ℚ) =
            (H.graphicalTwoBell : ℚ) + ∑ i : Fin r, α i * ((F i).graphicalTwoBell : ℚ) ∧
          (∀ i, (F i).avgColorCount < H.avgColorCount)) := by
  have ⟨_, _, hb2, hb3, hb4, _⟩ := bell_values
  have hne : SimpleGraph.pathGraph 3 ≠ ⊤ := by
    intro h
    have hadj : (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [h]; decide
    revert hadj
    decide
  have huniv : (SimpleGraph.pathGraph 3).IsUniversal (1 : Fin 3) := by
    intro w hw
    fin_cases w
    · decide
    · exact False.elim (hw rfl)
    · decide
  have htree : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.2 (by omega)
  have hsimp : (SimpleGraph.pathGraph 3).IsSimplicial (0 : Fin 3) := by
    intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;>
      simp_all [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj]
  refine ⟨⟨by simp, hne, huniv⟩, ⟨by simp, htree⟩, ⟨by simp, hne, hsimp⟩,
    1, fun _ ↦ Fin 3, fun _ ↦ inferInstance,
    SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)),
    SimpleGraph.pathGraph 4, fun _ ↦ SimpleGraph.pathGraph 3, fun _ ↦ 1,
    le_rfl, by simp, by simp, fun _ ↦ by simp, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · have hGB := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin 1) (by omega : 1 ≤ 3)
    have hHB := SimpleGraph.graphicalBell_pathGraph (by omega : 1 ≤ 4)
    have hFB := SimpleGraph.graphicalBell_pathGraph (by omega : 1 ≤ 3)
    simp only [Nat.card_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, one_mul, hb2, hb3] at hGB hHB hFB
    simp [hGB, hHB, hFB]
    norm_num
  · have hGT := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin 1) (by omega : 1 ≤ 3)
    have hHT := SimpleGraph.graphicalTwoBell_pathGraph (by omega : 1 ≤ 4)
    have hFT := SimpleGraph.graphicalTwoBell_pathGraph (by omega : 1 ≤ 3)
    simp only [Nat.card_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, one_mul, hb3, hb4] at hGT hHT hFT
    simp [hGT, hHT, hFT]
    norm_num
  · intro i
    fin_cases i
    rw [SimpleGraph.avgColorCount_pathGraph (by omega : 1 ≤ 3),
      SimpleGraph.avgColorCount_pathGraph (by omega : 1 ≤ 4), hb2, hb3, hb4]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2104_00552
