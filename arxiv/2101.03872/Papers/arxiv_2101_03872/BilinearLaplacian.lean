module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03872.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bilinear Laplacian–Distance Formulations (`F1Q`, `F1Q^\urcorner`) and Weighted Extension

Formalizes Section 4.1.2 (`sect_LD`, Eq. (4), Proposition 1 in Eq. (5), Problem `F1Q` in
Eqs. (6a)–(6e), the upper-triangular refinement `F1Q^\urcorner`, and the weighted OCSTP extension in
Eqs. (6b)' and (6e)') together with arbitrary (non-monotone) objective validity from Section 6
(Table 4) of Veremyev and Goubko (`arXiv:2101.03872v1`).

## Main declarations

- **Matrix equation & Proposition 1**: `lapMatrix_mul_distanceMatrix_eq_tree`, `prop_LD_dir`,
  `tree_edge_dist_step_or`, `eq_LD_printed_counterexample`, `prop_LD_dir_diag_counterexample`.
- **Problem `F1Q`**: `f1qObj`, `f1qObj_def`, `f1qObj_dist`, `f1qObj_eq_sum_univ_of_diag_zero`,
  `IsF1QFeasible`, `isF1QFeasible_def`, `isF1QFeasible_iff`, `IsF1QIntFeasible`,
  `isF1QIntFeasible_def`, `isF1QIntFeasible_iff`, `IsF1QIntFeasible.toIsF1QFeasible`,
  `IsF1QFeasible.isAdmissibleTree_and_eq_dist`, `IsAdmissibleTree.isF1QIntFeasible`,
  `IsAdmissibleTree.isF1QFeasible`, `isF1QFeasible_iff_isF1QIntFeasible`,
  `isF1QFeasible_iff_tree_and_dist`, `IsF1QOptimal`, `isF1QOptimal_def`, `isF1QOptimal_iff`,
  `isF1QOptimal_iff_tree`, `isF1QOptimal_iff_isOptimalTree`,
  `isF1QOptimal_maxDiameter_iff_isOptimalTree`.
- **Upper-triangular `F1Q^\urcorner`**: `isTree_and_eq_dist_of_laplacian_dist_upper`,
  `IsF1QCornerFeasible`, `isF1QCornerFeasible_def`, `isF1QCornerFeasible_iff`,
  `isF1QCornerFeasible_iff_isF1QFeasible`, `IsF1QCornerOptimal`, `isF1QCornerOptimal_def`,
  `isF1QCornerOptimal_iff`, `isF1QCornerOptimal_iff_tree`, `isF1QCornerOptimal_iff_isOptimalTree`.
- **Weighted OCSTP extension & witness**: `walkWeight`, `walkWeight_nil`, `walkWeight_cons`,
  `walkWeight_append`, `walkWeight_reverse`, `walkWeight_one`, `walkWeight_nonneg`,
  `weightedTreeDist`, `weightedTreeDist_def`, `weightedTreeDist_eq_walkWeight`,
  `weightedTreeDist_self`, `weightedTreeDist_of_adj`, `weightedTreeDist_comm`,
  `weightedTreeDist_one`, `weightedTreeDist_nonneg`, `weighted_laplacian_dist_eq_of_isTree`,
  `isTree_and_eq_weightedTreeDist_of_weighted_eq`, `IsWeightedF1QFeasible`,
  `isWeightedF1QFeasible_def`, `isWeightedF1QFeasible_iff`,
  `isWeightedF1QFeasible_iff_tree_and_dist`, `weighted_f1q_printed_eq_counterexample`,
  `weighted_f1q_printed_lb_counterexample`, `pathGraph_three_f1q_witness`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`): Section 4 line 204 (`tree_edge_dist_step_or`), ``,
`` (Eq. (4)), `` and `` (Proposition 1,
Eq. (5)), `` and ``–`` (Problem F1Q,
Eqs. (6a)–(6e)), `F1Q^\urcorner`, weighted Eqs. `(6b)'`/`(6e)'`, and Section 6 (``,
Table 4).

## Formalization Notes

- Eq. (4) (``): printed RHS `2(\mathbbm{1} - 2d)\mathbbm{1}^T` disagrees with Bapat's
  identity `(2\mathbbm{1} - d)\mathbbm{1}^T`; on `K₂` at `(0, 0)`, LHS is `1` while
  `2(1 - 2 d_0) = -2` (`eq_LD_printed_counterexample`).
- Proposition 1 (``, Eq. (5)): `i ≠ j` is omitted; on `K₂` at `(0, 0)`, LHS is
  `1` while `d_0 - 2 = -1` (`prop_LD_dir_diag_counterexample`).
- Weighted Eq. `(6b)'`: excluding `k = j` from the second sum drops `-x_{ij} d_{ij} / t_{ij}` on
  tree edges; on `K₂` with `t = 1` at `(0, 1)`, printed `(6b)'` gives `0 ≠ -1 = d_0 - 2`
  (`weighted_f1q_printed_eq_counterexample`). Retaining `k = j` in the second sum repairs it.
- Weighted Eq. `(6e)'`: imposing `d_{ij} ≥ t_{ij}` for all `i < j` can exclude spanning trees when
  `t` fails the triangle inequality; on `K₃` with `t_{01} = t_{12} = 1`, `t_{02} = 10`,
  `pathGraph 3` has weighted distance `2 < 10` (`weighted_f1q_printed_lb_counterexample`).
  Imposing `t_{ij} x_{ij} ≤ d_{ij}` on edges of `G` suffices for all positive symmetric edge
  lengths (`isWeightedF1QFeasible_iff_tree_and_dist`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Laplacian–Distance Identity (Eq. (4)), Proposition 1, and Errata Witnesses -/

section LaplacianDistanceEq

/-- Corrected Laplacian–distance matrix identity for any finite tree `T` over `ℝ`:
`T.lapMatrix ℝ * T.distanceMatrix ℝ + 2 • 1 = Matrix.of (fun i _ ↦ 2 - (T.degree i : ℝ))`. -/
theorem lapMatrix_mul_distanceMatrix_eq_tree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.lapMatrix ℝ * T.distanceMatrix ℝ + 2 • (1 : Matrix V V ℝ) =
      Matrix.of (fun i _ ↦ 2 - (T.degree i : ℝ)) :=
  hT.lapMatrix_mul_distanceMatrix_add_two_one ℝ

/-- Off-diagonal neighbor-distance equation for any finite tree `T` and distinct vertices `i ≠ j`:
`∑ k ∈ T.neighborFinset i, (T.dist k j : ℝ) - (T.degree i : ℝ) * (T.dist i j : ℝ) =
  (T.degree i : ℝ) - 2`. -/
theorem prop_LD_dir {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {i j : V} (hij : i ≠ j) :
    ∑ k ∈ T.neighborFinset i, (T.dist k j : ℝ) - (T.degree i : ℝ) * (T.dist i j : ℝ) =
      (T.degree i : ℝ) - 2 :=
  hT.sum_neighbor_dist_sub_degree_mul_dist ℝ hij

/-- For any edge `s(i, j)` of a tree `T` and any vertex `k`, either `T.dist i k = T.dist j k + 1`
and the unique path from `i` to `k` traverses `s(i, j)`, or `T.dist j k = T.dist i k + 1` and the
unique path from `j` to `k` traverses `s(i, j)`. -/
theorem tree_edge_dist_step_or {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {i j : V}
    (hadj : T.Adj i j) (k : V) :
    (T.dist i k = T.dist j k + 1 ∧ s(i, j) ∈ (hT.existsUnique_path i k).choose.edges) ∨
      (T.dist j k = T.dist i k + 1 ∧ s(i, j) ∈ (hT.existsUnique_path j k).choose.edges) := by
  have hmem : ∀ {u v : V} (huv : T.Adj u v), T.dist u k = T.dist v k + 1 →
      s(u, v) ∈ (hT.existsUnique_path u k).choose.edges := fun {u v} huv hd ↦ by
    let p := (hT.existsUnique_path v k).choose
    obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist v k
    have hp_eq : q = p := (hT.existsUnique_path v k).choose_spec.2 q hq_path
    have hp_len : p.length = T.dist v k := hp_eq ▸ hq_len
    let w : T.Walk u k := Walk.cons huv p
    have hw_path : w.IsPath := w.isPath_of_length_eq_dist (by simp [w, hp_len, hd])
    rw [← (hT.existsUnique_path u k).choose_spec.2 w hw_path]
    simp [w]
  rcases hT.dist_eq_dist_add_one_of_adj k hadj with h1 | h2
  · rw [T.dist_comm (u := k) (v := i), T.dist_comm (u := k) (v := j)] at h1
    exact Or.inl ⟨h1, hmem hadj h1⟩
  · rw [T.dist_comm (u := k) (v := j), T.dist_comm (u := k) (v := i)] at h2
    exact Or.inr ⟨h2, Sym2.eq_swap ▸ hmem hadj.symm h2⟩

private lemma isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  have heq : (⊤ : SimpleGraph (Fin 2)) = pathGraph 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [heq]; exact isTree_pathGraph_add_one 1

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) showing that the expression `2(1 - 2 d_i)`
disagrees with `(L D + 2 I)_{0, 0} = 1` (yielding `-2 ≠ 1`). -/
theorem eq_LD_printed_counterexample :
    (⊤ : SimpleGraph (Fin 2)).IsTree ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ * (⊤ : SimpleGraph (Fin 2)).distanceMatrix ℝ +
          2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 1 ∧
      2 * (1 - 2 * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ)) = -2 ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ * (⊤ : SimpleGraph (Fin 2)).distanceMatrix ℝ +
          2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ≠
        2 * (1 - 2 * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ)) := by
  have hT := isTree_top_fin_two
  have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by simp [complete_graph_degree]
  have hlhs : ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *
      (⊤ : SimpleGraph (Fin 2)).distanceMatrix ℝ +
      2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 1 := by
    rw [lapMatrix_mul_distanceMatrix_eq_tree hT, Matrix.of_apply, hdeg0]; norm_num
  have hrhs : 2 * (1 - 2 * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ)) = -2 := by
    rw [hdeg0]; norm_num
  exact ⟨hT, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) at `(0, 0)` showing that `i ≠ j` is
necessary in `prop_LD_dir` (LHS equals `1` whereas `d_0 - 2 = -1`). -/
theorem prop_LD_dir_diag_counterexample :
    (⊤ : SimpleGraph (Fin 2)).IsTree ∧
      ∑ k ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
          ((⊤ : SimpleGraph (Fin 2)).dist k 0 : ℝ) -
        ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) *
          ((⊤ : SimpleGraph (Fin 2)).dist 0 0 : ℝ) = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) - 2 = -1 ∧
      ∑ k ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
          ((⊤ : SimpleGraph (Fin 2)).dist k 0 : ℝ) -
        ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) *
          ((⊤ : SimpleGraph (Fin 2)).dist 0 0 : ℝ) ≠
        ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) - 2 := by
  have hT := isTree_top_fin_two
  have hnbr0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext k; fin_cases k <;> simp
  have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by simp [complete_graph_degree]
  have hdist10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hlhs : ∑ k ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
        ((⊤ : SimpleGraph (Fin 2)).dist k 0 : ℝ) -
      ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) *
        ((⊤ : SimpleGraph (Fin 2)).dist 0 0 : ℝ) = 1 := by
    rw [hnbr0, Finset.sum_singleton, hdist10, SimpleGraph.dist_self, hdeg0]; norm_num
  have hrhs : ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) - 2 = -1 := by rw [hdeg0]; norm_num
  exact ⟨hT, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end LaplacianDistanceEq

/-! ### 2. Bilinear MIQCP Formulation `F1Q` (Eqs. (6a)–(6e)) -/

section BinSumHelpers

private lemma sum_erase_mul_eq_sum_of_zero {V : Type*} [DecidableEq V]
    (s : Finset V) (j : V) (f g : V → ℝ) (hg : g j = 0) :
    ∑ k ∈ s.erase j, f k * g k = ∑ k ∈ s, f k * g k := by
  by_cases hj : j ∈ s
  · have h := Finset.add_sum_erase s (fun k ↦ f k * g k) hj
    rw [hg, mul_zero, zero_add] at h; exact h
  · rw [Finset.erase_eq_of_notMem hj]

private lemma degree_graphOfBin_eq_of_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} {x : V → V → ℝ}
    (hx : ∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1))
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ))
    [DecidableRel (graphOfBin G x (fun i j h ↦ (hx i j h).1)).Adj] (i : V) :
    (graphOfBin G x (fun i j h ↦ (hx i j h).1)).degree i = d i :=
  Nat.cast_injective <| by
    rw [degree_graphOfBin_eq_sum G x (fun i j h ↦ (hx i j h).1) (fun i j h ↦ (hx i j h).2) i,
      hsum i]

private lemma sum_erase_eq_sum_neighbor_graphOfBin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → V → ℝ)
    (hx : ∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1))
    [DecidableRel (graphOfBin G x (fun i j h ↦ (hx i j h).1)).Adj] (D : V → V → ℝ)
    (hdiag : ∀ i, D i i = 0) (i j : V) :
    ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j =
      ∑ k ∈ (graphOfBin G x (fun i j h ↦ (hx i j h).1)).neighborFinset i, D k j := by
  rw [sum_erase_mul_eq_sum_of_zero _ j (x i) (fun k ↦ D k j) (hdiag j),
    sum_neighbor_eq_sum_mul_bin G x (fun i j h ↦ (hx i j h).1) (fun i j h ↦ (hx i j h).2)]

private lemma sum_neighbor_edgeInd_mul {V : Type*} [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hle : T ≤ G) (f : V → ℝ) (i : V) :
    ∑ k ∈ G.neighborFinset i, edgeInd T i k * f k = ∑ k ∈ T.neighborFinset i, f k := by
  simp only [edgeInd_def, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, mem_neighborFinset]; exact ⟨And.right, fun h ↦ ⟨hle h, h⟩⟩

private lemma sum_erase_edgeInd {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hle : T ≤ G) (f : V → ℝ) (i j : V) (hfj : f j = 0) :
    ∑ k ∈ (G.neighborFinset i).erase j, edgeInd T i k * f k = ∑ k ∈ T.neighborFinset i, f k := by
  rw [sum_erase_mul_eq_sum_of_zero _ _ _ _ hfj, sum_neighbor_edgeInd_mul hle]

end BinSumHelpers

section ProblemF1Q

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Objective function of Problem `F1Q`: weighted sum `∑_{i ≠ j} μ i j * D i j`. -/
def f1qObj (μ D : V → V → ℝ) : ℝ := ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D i j

theorem f1qObj_def (μ D : V → V → ℝ) :
    f1qObj μ D = ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D i j := rfl

/-- Evaluating `f1qObj μ` on the distance matrix of a graph `T` recovers `commCost μ T`. -/
@[simp]
theorem f1qObj_dist (μ : V → V → ℝ) (T : SimpleGraph V) :
    f1qObj μ (fun i j ↦ (T.dist i j : ℝ)) = commCost μ T := rfl

/-- When `D` vanishes on the diagonal, `f1qObj μ D` equals the unrestricted double sum. -/
theorem f1qObj_eq_sum_univ_of_diag_zero (μ : V → V → ℝ) {D : V → V → ℝ} (hdiag : ∀ i, D i i = 0) :
    f1qObj μ D = ∑ i : V, ∑ j : V, μ i j * D i j := by
  rw [f1qObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ μ i j * D i j) (Finset.mem_univ i)
  rw [hdiag i, mul_zero, zero_add] at h; exact h

/-- Continuous-distance feasible predicate for Problem `F1Q`. -/
def IsF1QFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
  (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
  (∀ i j, i ≠ j →
    ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j = (d i : ℝ) - 2)

theorem isF1QFeasible_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QFeasible G d L x D =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
        (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
        (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
          (d i : ℝ) - 2)) := rfl

@[simp, grind =]
theorem isF1QFeasible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QFeasible G d L x D ↔
      (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
      (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
        (d i : ℝ) - 2) := Iff.rfl

/-- Integral-distance feasible predicate for Problem `F1Q` (`D i j ∈ {1, ..., L}` for `i ≠ j`). -/
def IsF1QIntFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
  (∀ i j, i ≠ j → D i j = D j i ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)) ∧
  (∀ i j, i ≠ j →
    ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j = (d i : ℝ) - 2)

theorem isF1QIntFeasible_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QIntFeasible G d L x D =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
        (∀ i j, i ≠ j → D i j = D j i ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)) ∧
        (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
          (d i : ℝ) - 2)) := rfl

@[simp, grind =]
theorem isF1QIntFeasible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QIntFeasible G d L x D ↔
      (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)) ∧
      (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
        (d i : ℝ) - 2) := Iff.rfl

/-- Every integral feasible solution of `F1Q` is continuously feasible. -/
theorem IsF1QIntFeasible.toIsF1QFeasible {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ}
    {L : ℕ} {x D : V → V → ℝ} (h : IsF1QIntFeasible G d L x D) : IsF1QFeasible G d L x D := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i j hij ↦ ?_, h.2.2.2.2⟩
  obtain ⟨hsymm, m, hm1, hmL, hD⟩ := h.2.2.2.1 i j hij
  exact ⟨hsymm, hD ▸ Nat.one_le_cast.mpr hm1, hD ▸ Nat.cast_le.mpr hmL⟩

/-- **Soundness of `F1Q`**: any continuously feasible `(x, D)` induces an admissible spanning tree
`T := graphOfBin G x hx_symm` whose exact distances coincide with `D`. -/
theorem IsF1QFeasible.isAdmissibleTree_and_eq_dist [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} {L : ℕ} {x D : V → V → ℝ} (h : IsF1QFeasible G d L x D) :
    let hx_symm : ∀ i j, G.Adj i j → x i j = x j i := fun i j hij ↦ (h.1 i j hij).1
    IsAdmissibleTree G d (graphOfBin G x hx_symm) ∧
      ∀ i j : V, D i j = ((graphOfBin G x hx_symm).dist i j : ℝ) := by
  classical
  let T : SimpleGraph V := graphOfBin G x (fun i j hij ↦ (h.1 i j hij).1)
  have hdeg : ∀ i : V, T.degree i = d i := degree_graphOfBin_eq_of_sum h.1 h.2.1
  have heq : ∀ i j, i ≠ j →
      ∑ k ∈ T.neighborFinset i, D k j - (T.degree i : ℝ) * D i j = (T.degree i : ℝ) - 2 :=
    fun i j hij ↦ by
      rw [← sum_erase_eq_sum_neighbor_graphOfBin G x h.1 D h.2.2.1 i j, hdeg i]
      exact h.2.2.2.2 i j hij
  obtain ⟨hTree, hD⟩ := isTree_and_eq_dist_of_laplacian_dist_eq h.2.2.1
    (fun i j hij ↦ (h.2.2.2.1 i j (T.ne_of_adj hij)).2.1) heq
  exact ⟨(isAdmissibleTree_iff_degree G d T).mpr ⟨graphOfBin_le G x _, hTree, hdeg⟩, hD⟩

/-- **Completeness of `F1Q`**: every admissible spanning tree `T` with distances bounded by `L`
yields an integral feasible solution `(edgeInd T, fun i j ↦ (T.dist i j : ℝ))`. -/
theorem IsAdmissibleTree.isF1QIntFeasible {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ}
    {L : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsAdmissibleTree G d T)
    (hL : ∀ i j, T.dist i j ≤ L) :
    IsF1QIntFeasible G d L (edgeInd T) (fun i j ↦ (T.dist i j : ℝ)) := by
  obtain ⟨hle, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  refine ⟨fun i j _ ↦ ⟨edgeInd_symm T i j, edgeInd_eq_zero_or_one T i j⟩,
    fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], fun i ↦ by simp,
    fun i j hij ↦ ⟨by simp [T.dist_comm], T.dist i j, htree.connected.pos_dist_of_ne hij, hL i j,
      rfl⟩,
    fun i j hij ↦ by
      rw [sum_erase_edgeInd hle (fun k ↦ (T.dist k j : ℝ)) i j (by simp), ← hdeg i]
      exact htree.sum_neighbor_dist_sub_degree_mul_dist ℝ hij⟩

/-- Every admissible spanning tree `T` with distances bounded by `L` is `F1Q`-feasible. -/
theorem IsAdmissibleTree.isF1QFeasible {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ}
    {L : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsAdmissibleTree G d T)
    (hL : ∀ i j, T.dist i j ≤ L) :
    IsF1QFeasible G d L (edgeInd T) (fun i j ↦ (T.dist i j : ℝ)) :=
  (hT.isF1QIntFeasible hL).toIsF1QFeasible

/-- **Automatic integrality of `F1Q`**: relaxing `D i j ∈ {1, ..., L}` to `1 ≤ D i j ≤ L` leaves
the `F1Q` feasible set unchanged. -/
theorem isF1QFeasible_iff_isF1QIntFeasible [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} {x D : V → V → ℝ} :
    IsF1QFeasible G d L x D ↔ IsF1QIntFeasible G d L x D := by
  refine ⟨fun h ↦ ?_, IsF1QIntFeasible.toIsF1QFeasible⟩
  obtain ⟨-, hD⟩ := h.isAdmissibleTree_and_eq_dist
  refine ⟨h.1, h.2.1, h.2.2.1, fun i j hij ↦ ?_, h.2.2.2.2⟩
  obtain ⟨hsymm, h1, hL⟩ := h.2.2.2.1 i j hij
  exact ⟨hsymm, (graphOfBin G x (fun a b hab ↦ (h.1 a b hab).1)).dist i j,
    Nat.one_le_cast.mp (hD i j ▸ h1), Nat.cast_le.mp (hD i j ▸ hL), hD i j⟩

private lemma isF1QFeasible_congr_x {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {L : ℕ}
    {x₁ x₂ D : V → V → ℝ} (hx : ∀ i j, G.Adj i j → x₁ i j = x₂ i j)
    (h : IsF1QFeasible G d L x₁ D) : IsF1QFeasible G d L x₂ D := by
  refine ⟨fun i j hij ↦ by rw [← hx i j hij, ← hx j i hij.symm]; exact h.1 i j hij,
    fun i ↦ by
      rw [← h.2.1 i]
      exact Finset.sum_congr rfl fun j hj ↦ (hx i j ((G.mem_neighborFinset i j).mp hj)).symm,
    h.2.2.1, h.2.2.2.1, fun i j hij ↦ ?_⟩
  rw [← h.2.2.2.2 i j hij]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hx i k ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)]

/-- **Feasibility characterization of `F1Q`**: when `L` upper-bounds pairwise distances of all
admissible spanning trees, `(x, D)` is `F1Q`-feasible iff `x` encodes an admissible spanning tree
`T` on edges of `G` and `D` is its exact distance matrix. -/
theorem isF1QFeasible_iff_tree_and_dist [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    {x D : V → V → ℝ} :
    IsF1QFeasible G d L x D ↔
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) := by
  classical
  constructor
  · intro h; obtain ⟨hT, hD⟩ := h.isAdmissibleTree_and_eq_dist
    exact ⟨graphOfBin G x (fun i j hij ↦ (h.1 i j hij).1), hT,
      fun i j hij ↦ ⟨fun hTA ↦ hTA.2, fun hTA ↦ (h.1 i j hij).2.resolve_right fun h1 ↦
        hTA ⟨hij, h1⟩⟩, hD⟩
  · rintro ⟨T, hT, hx, hD⟩
    rw [show D = fun i j ↦ (T.dist i j : ℝ) from funext fun i ↦ funext fun j ↦ hD i j]
    refine isF1QFeasible_congr_x (x₁ := edgeInd T) (fun i j hij ↦ ?_) (hT.isF1QFeasible (hL T hT))
    by_cases hTA : T.Adj i j
    · rw [edgeInd_of_adj hTA, (hx i j hij).1 hTA]
    · rw [edgeInd_of_not_adj hTA, (hx i j hij).2 hTA]

/-- `IsF1QOptimal G d L f x D` states that `(x, D)` minimizes an arbitrary (not necessarily
monotone) distance-matrix objective `f : (V → V → ℝ) → ℝ` over the `F1Q` feasible region. -/
def IsF1QOptimal (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) : Prop :=
  IsF1QFeasible G d L x D ∧ ∀ x' D', IsF1QFeasible G d L x' D' → f D ≤ f D'

theorem isF1QOptimal_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) :
    IsF1QOptimal G d L f x D =
      (IsF1QFeasible G d L x D ∧ ∀ x' D', IsF1QFeasible G d L x' D' → f D ≤ f D') := rfl

@[simp, grind =]
theorem isF1QOptimal_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) :
    IsF1QOptimal G d L f x D ↔
      IsF1QFeasible G d L x D ∧ ∀ x' D', IsF1QFeasible G d L x' D' → f D ≤ f D' := Iff.rfl

/-- **Exact validity of `F1Q` for arbitrary (not necessarily monotone) objectives**: minimizing any
`f : (V → V → ℝ) → ℝ` over `F1Q` is equivalent to minimizing over admissible spanning trees. -/
theorem isF1QOptimal_iff_tree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ}
    {L : ℕ} (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L) (f : (V → V → ℝ) → ℝ)
    {x D : V → V → ℝ} :
    IsF1QOptimal G d L f x D ↔
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧
        (∀ T', IsAdmissibleTree G d T' →
          f (fun i j ↦ (T.dist i j : ℝ)) ≤ f (fun i j ↦ (T'.dist i j : ℝ))) ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) := by
  classical
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨T, hT, hx, hD⟩ := (isF1QFeasible_iff_tree_and_dist hL).mp hfeas
    have hD_eq : D = fun i j ↦ (T.dist i j : ℝ) := funext fun i ↦ funext fun j ↦ hD i j
    exact ⟨T, hT, fun T' hT' ↦ hD_eq ▸ hmin (edgeInd T') _ (hT'.isF1QFeasible (hL T' hT')), hx, hD⟩
  · rintro ⟨T, hT, hmin, hx, hD⟩
    have hD_eq : D = fun i j ↦ (T.dist i j : ℝ) := funext fun i ↦ funext fun j ↦ hD i j
    refine ⟨(isF1QFeasible_iff_tree_and_dist hL).mpr ⟨T, hT, hx, hD⟩, fun x' D' hfeas' ↦ ?_⟩
    obtain ⟨T', hT', -, hD'⟩ := (isF1QFeasible_iff_tree_and_dist hL).mp hfeas'
    rw [hD_eq, show D' = fun i j ↦ (T'.dist i j : ℝ) from funext fun i ↦ funext fun j ↦ hD' i j]
    exact hmin T' hT'

/-- **Exact validity of `F1Q` for `IsOptimalTree`**: for arbitrary (not necessarily nonnegative)
weights `μ`, `(x, D)` minimizes `f1qObj μ` over `F1Q` iff it encodes an `IsOptimalTree G d μ`. -/
theorem isF1QOptimal_iff_isOptimalTree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (μ : V → V → ℝ) {x D : V → V → ℝ} :
    IsF1QOptimal G d L (f1qObj μ) x D ↔
      ∃ T : SimpleGraph V, IsOptimalTree G d μ T ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) := by
  rw [isF1QOptimal_iff_tree hL (f1qObj μ)]; simp only [isOptimalTree_iff, f1qObj_dist, and_assoc]

/-- Instantiation of `isF1QOptimal_iff_isOptimalTree` with `L = maxDiameter d`. -/
theorem isF1QOptimal_maxDiameter_iff_isOptimalTree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} (μ : V → V → ℝ) {x D : V → V → ℝ} :
    IsF1QOptimal G d (maxDiameter d) (f1qObj μ) x D ↔
      ∃ T : SimpleGraph V, IsOptimalTree G d μ T ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) :=
  isF1QOptimal_iff_isOptimalTree (fun _ hT ↦ hT.dist_le_maxDiameter) μ

end ProblemF1Q

/-! ### 3. Refined Upper-Triangular Formulation `F1Q^\urcorner` -/

section SharedComponentHelpers

private lemma sum_weighted_neighbor_diff_eq_zero_of_closed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S) (w : V → V → ℝ)
    (hw_symm : ∀ i k, G.Adj i k → w i k = w k i) (f : V → ℝ) :
    ∑ i ∈ S, ∑ k ∈ G.neighborFinset i, w i k * (f k - f i) = 0 := by
  classical
  have h1 : ∀ i ∈ S, ∑ k ∈ G.neighborFinset i, w i k * (f k - f i) =
      (∑ k ∈ S, if G.Adj i k then w i k * f k else 0) -
        (∑ k ∈ S, if G.Adj i k then w i k * f i else 0) := fun i hi ↦ by
    have hset : S.filter (fun k ↦ G.Adj i k) = G.neighborFinset i := by
      ext k; simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨And.right, fun h ↦ ⟨hclosed i hi k h, h⟩⟩
    rw [← Finset.sum_filter, ← Finset.sum_filter, hset, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hswap : ∑ i ∈ S, ∑ k ∈ S, (if G.Adj i k then w i k * f k else 0) =
      ∑ i ∈ S, ∑ k ∈ S, (if G.Adj i k then w i k * f i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj i k
    · simp only [h, h.symm, ↓reduceIte, hw_symm i k h]
    · simp only [h, show ¬G.Adj k i from fun hki ↦ h hki.symm, ↓reduceIte]
  rw [hswap, sub_self]

private lemma sum_neighbor_sub_degree_mul_eq_zero_of_closed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S) (f : V → ℝ) :
    ∑ i ∈ S, (∑ k ∈ G.neighborFinset i, f k - (G.degree i : ℝ) * f i) = 0 := by
  rw [show ∑ i ∈ S, (∑ k ∈ G.neighborFinset i, f k - (G.degree i : ℝ) * f i) =
      ∑ i ∈ S, ∑ k ∈ G.neighborFinset i, (1 : ℝ) * (f k - f i) from
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const,
          G.card_neighborFinset_eq_degree, nsmul_eq_mul]]
  exact sum_weighted_neighbor_diff_eq_zero_of_closed G S hclosed (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl) f

private lemma connectedComponent_isTree_and_deg_sum_of_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [DecidablePred (· ∈ C.supp)]
    (hle : ∑ i ∈ C.supp.toFinset, (G.degree i : ℝ) ≤ 2 * ((C.supp.toFinset.card : ℝ) - 1)) :
    C.toSimpleGraph.IsTree ∧
      ∑ i ∈ C.supp.toFinset, (G.degree i : ℝ) = 2 * ((C.supp.toFinset.card : ℝ) - 1) := by
  classical
  have hcard_S : C.supp.toFinset.card = Nat.card C := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdeg_nat : ∑ i ∈ C.supp.toFinset, G.degree i = 2 * C.toSimpleGraph.edgeSet.ncard := by
    have hdeg_eq : ∀ x : C, C.toSimpleGraph.degree x = G.degree x.1 := fun x ↦ by
      rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ (G.mem_neighborFinset _ _).mpr ((C.toSimpleGraph.mem_neighborFinset _ _).mp hy))
        (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
      have hadj : G.Adj x.1 u := (G.mem_neighborFinset _ _).mp hu
      exact ⟨⟨u, C.mem_supp_of_adj_mem_supp x.2 hadj⟩,
        (C.toSimpleGraph.mem_neighborFinset _ _).mpr hadj, rfl⟩
    have hbij : ∑ i ∈ C.supp.toFinset, G.degree i = ∑ x : C, C.toSimpleGraph.degree x :=
      (Finset.sum_bij (fun (x : C) _ ↦ x.1) (fun x _ ↦ Set.mem_toFinset.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, Set.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ hdeg_eq x)).symm
    rw [hbij, C.toSimpleGraph.sum_degrees_eq_twice_card_edges, ← C.toSimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]
  have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [← hcard_S, Nat.card_coe_set_eq] at hconn
  have h1 : (C.supp.toFinset.card : ℝ) ≤ (C.toSimpleGraph.edgeSet.ncard : ℝ) + 1 := by
    exact_mod_cast hconn
  have h2 : ∑ i ∈ C.supp.toFinset, (G.degree i : ℝ) =
      2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) := by exact_mod_cast hdeg_nat
  have hce : C.toSimpleGraph.edgeSet.ncard + 1 = C.supp.toFinset.card := by
    have : (C.toSimpleGraph.edgeSet.ncard : ℝ) + 1 = (C.supp.toFinset.card : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨isTree_iff_connected_and_card.mpr ⟨C.connected_toSimpleGraph, ?_⟩, by linarith⟩
  rw [← hcard_S, Nat.card_coe_set_eq]; exact hce

end SharedComponentHelpers

section ProblemF1QCorner

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Upper-triangular bilinear characterization of trees**: on a nonempty finite linearly ordered
vertex set, if `D : V → V → ℝ` is symmetric, vanishes on the diagonal, satisfies `1 ≤ D i j` on all
edges of `G`, and satisfies `∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j =
(G.degree i : ℝ) - 2` only on the strict upper triangle `i < j`, then `G` is a tree and
`D i j = (G.dist i j : ℝ)` for all `i, j : V`. -/
theorem isTree_and_eq_dist_of_laplacian_dist_upper [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : V → V → ℝ}
    (hsymm : ∀ i j, D i j = D j i)
    (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → 1 ≤ D i j)
    (heq : ∀ i j, i < j →
      ∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j = (G.degree i : ℝ) - 2) :
    G.IsTree ∧ ∀ i j : V, D i j = (G.dist i j : ℝ) := by
  classical
  have hcomp_deg : ∀ C : G.ConnectedComponent,
      ∑ i ∈ C.supp.toFinset, (G.degree i : ℝ) = 2 * ((C.supp.toFinset.card : ℝ) - 1) := by
    intro C; let S : Finset V := C.supp.toFinset
    have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
      Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
    have hS_ne : S.Nonempty := by
      obtain ⟨v, hv⟩ := C.nonempty_supp; exact ⟨v, Set.mem_toFinset.mpr hv⟩
    let j₀ : V := S.max' hS_ne
    have hj₀ : j₀ ∈ S := S.max'_mem hS_ne
    have hzero := sum_neighbor_sub_degree_mul_eq_zero_of_closed G S hclosed (fun i ↦ D i j₀)
    rw [← Finset.add_sum_erase S _ hj₀, hdiag j₀, mul_zero, sub_zero] at hzero
    have herase : ∑ i ∈ S.erase j₀,
        (∑ k ∈ G.neighborFinset i, D k j₀ - (G.degree i : ℝ) * D i j₀) =
        (∑ i ∈ S, (G.degree i : ℝ)) - (G.degree j₀ : ℝ) - 2 * ((S.card : ℝ) - 1) := by
      have hcongr : ∑ i ∈ S.erase j₀,
          (∑ k ∈ G.neighborFinset i, D k j₀ - (G.degree i : ℝ) * D i j₀) =
          ∑ i ∈ S.erase j₀, ((G.degree i : ℝ) - 2) :=
        Finset.sum_congr rfl fun i hi ↦ heq i j₀ <|
          lt_of_le_of_ne (S.le_max' i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
      have hsub := eq_sub_of_add_eq' (Finset.add_sum_erase S (fun i ↦ (G.degree i : ℝ) - 2) hj₀)
      rw [hcongr, hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hj₀_ge : (G.degree j₀ : ℝ) ≤ ∑ k ∈ G.neighborFinset j₀, D k j₀ := by
      calc (G.degree j₀ : ℝ) = ∑ _k ∈ G.neighborFinset j₀, (1 : ℝ) := by
            simp [G.card_neighborFinset_eq_degree]
        _ ≤ ∑ k ∈ G.neighborFinset j₀, D k j₀ :=
            Finset.sum_le_sum fun k hk ↦ hge k j₀ ((G.mem_neighborFinset j₀ k).mp hk).symm
    exact (connectedComponent_isTree_and_deg_sum_of_le G C (by linarith)).2
  let vmax : V := Finset.univ.max' Finset.univ_nonempty
  have hreach : ∀ u : V, G.Reachable vmax u := fun u ↦ by
    by_contra hnot
    let C := G.connectedComponentMk u; let S : Finset V := C.supp.toFinset
    have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
      Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
    have hvmax_not : vmax ∉ S := fun hv ↦ by
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv
      exact hnot (ConnectedComponent.exact hv)
    have hzero := sum_neighbor_sub_degree_mul_eq_zero_of_closed G S hclosed (fun i ↦ D i vmax)
    have hcongr : ∑ i ∈ S, (∑ k ∈ G.neighborFinset i, D k vmax - (G.degree i : ℝ) * D i vmax) =
        ∑ i ∈ S, ((G.degree i : ℝ) - 2) :=
      Finset.sum_congr rfl fun i hi ↦ heq i vmax <|
        lt_of_le_of_ne (Finset.le_max' _ i (Finset.mem_univ i)) fun h ↦ hvmax_not (h ▸ hi)
    rw [hzero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcomp_deg C] at hcongr
    linarith
  have hconn : G.Connected := ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have harb : IsArborescent (fun v ↦ G.degree v) := by
    let C := G.connectedComponentMk vmax
    have hSuniv : C.supp.toFinset = Finset.univ := by
      ext w
      simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, Finset.mem_univ, iff_true]
      exact ConnectedComponent.sound (hreach w).symm
    have hreal := hcomp_deg C; rw [hSuniv, Finset.card_univ] at hreal; rw [isArborescent_iff]
    have hcast : (∑ i : V, (G.degree i : ℝ)) = (2 * (Fintype.card V - 1) : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      exact hreal
    exact_mod_cast hcast
  have hT : G.IsTree := isTree_of_connected_of_isArborescent hconn harb
  refine ⟨hT, ?_⟩
  let E : V → V → ℝ := fun i j ↦ D i j - (G.dist i j : ℝ)
  have hE_symm : ∀ i j, E i j = E j i := fun i j ↦ by simp [E, hsymm i j, G.dist_comm]
  have hE_diag : ∀ i, E i i = 0 := fun i ↦ by simp [E, hdiag i]
  have hE_upper : ∀ i j, i < j → (G.lapMatrix ℝ *ᵥ (fun k ↦ E k j)) i = 0 := fun i j hij ↦ by
    rw [G.lapMatrix_mulVec_apply]; simp only [E, mul_sub, Finset.sum_sub_distrib]
    linarith [heq i j hij, hT.sum_neighbor_dist_sub_degree_mul_dist ℝ (ne_of_lt hij)]
  have hE_zero : ∀ r : ℕ, ∀ j : V,
      (Finset.univ.filter (fun u : V ↦ j < u)).card = r → ∀ i : V, E i j = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j hr
      have hgt : ∀ j' : V, j < j' → ∀ i : V, E i j' = 0 := fun j' hj' ↦ by
        have hlt_card : (Finset.univ.filter (fun u : V ↦ j' < u)).card < r := by
          rw [← hr]
          refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hj'.trans hu
          · have hmem' := hsub <| by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hmem'
        exact ih _ hlt_card j' rfl
      let v : V → ℝ := fun i ↦ E i j
      have hquad : (G.lapMatrix ℝ).toLinearMap₂' ℝ v v = 0 := by
        rw [Matrix.toLinearMap₂'_apply', dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [hE_upper i j hij, mul_zero]
        · rw [show v i = 0 from hE_diag i, zero_mul]
        · rw [show v i = 0 from (hE_symm i j).trans (hgt i hji j), zero_mul]
      have hconst := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ v).mp hquad
      exact fun i ↦ (hconst i j (hT.connected i j)).trans (hE_diag j)
  exact fun i j ↦ sub_eq_zero.mp (hE_zero _ j rfl i)

/-- Feasible predicate for the upper-triangular formulation `F1Q^\urcorner` (imposing the bilinear
neighbor-distance equation only for `i < j`). -/
def IsF1QCornerFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
  (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
  (∀ i j, i < j →
    ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j = (d i : ℝ) - 2)

theorem isF1QCornerFeasible_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QCornerFeasible G d L x D =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
        (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
        (∀ i j, i < j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
          (d i : ℝ) - 2)) := rfl

@[simp, grind =]
theorem isF1QCornerFeasible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (x D : V → V → ℝ) :
    IsF1QCornerFeasible G d L x D ↔
      (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
      (∀ i j, i < j → ∑ k ∈ (G.neighborFinset i).erase j, x i k * D k j - (d i : ℝ) * D i j =
        (d i : ℝ) - 2) := Iff.rfl

/-- **Equivalence of `F1Q^\urcorner` and `F1Q` feasible regions**. -/
theorem isF1QCornerFeasible_iff_isF1QFeasible [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} {x D : V → V → ℝ} :
    IsF1QCornerFeasible G d L x D ↔ IsF1QFeasible G d L x D := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun i j hij ↦ h.2.2.2.2 i j (ne_of_lt hij)⟩⟩
  let T : SimpleGraph V := graphOfBin G x (fun i j hij ↦ (h.1 i j hij).1)
  have hdeg : ∀ i : V, T.degree i = d i := degree_graphOfBin_eq_of_sum h.1 h.2.1
  have hD_symm : ∀ i j, D i j = D j i := fun i j ↦
    if hij : i = j then hij ▸ rfl else (h.2.2.2.1 i j hij).1
  have heq : ∀ i j, i < j →
      ∑ k ∈ T.neighborFinset i, D k j - (T.degree i : ℝ) * D i j = (T.degree i : ℝ) - 2 :=
    fun i j hij ↦ by
      rw [← sum_erase_eq_sum_neighbor_graphOfBin G x h.1 D h.2.2.1 i j, hdeg i]
      exact h.2.2.2.2 i j hij
  obtain ⟨hTree, hD⟩ := isTree_and_eq_dist_of_laplacian_dist_upper hD_symm h.2.2.1
    (fun i j hij ↦ (h.2.2.2.1 i j (T.ne_of_adj hij)).2.1) heq
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j hij ↦ ?_⟩
  rw [sum_erase_eq_sum_neighbor_graphOfBin G x h.1 D h.2.2.1 i j, ← hdeg i,
    Finset.sum_congr rfl fun k _ ↦ hD k j, hD i j]
  exact hTree.sum_neighbor_dist_sub_degree_mul_dist ℝ hij

/-- `IsF1QCornerOptimal G d L f x D` states that `(x, D)` minimizes an arbitrary objective
`f : (V → V → ℝ) → ℝ` over the `F1Q^\urcorner` feasible region. -/
def IsF1QCornerOptimal (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) : Prop :=
  IsF1QCornerFeasible G d L x D ∧ ∀ x' D', IsF1QCornerFeasible G d L x' D' → f D ≤ f D'

theorem isF1QCornerOptimal_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) :
    IsF1QCornerOptimal G d L f x D =
      (IsF1QCornerFeasible G d L x D ∧ ∀ x' D', IsF1QCornerFeasible G d L x' D' → f D ≤ f D') := rfl

@[simp, grind =]
theorem isF1QCornerOptimal_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)
    (f : (V → V → ℝ) → ℝ) (x D : V → V → ℝ) :
    IsF1QCornerOptimal G d L f x D ↔
      IsF1QCornerFeasible G d L x D ∧ ∀ x' D', IsF1QCornerFeasible G d L x' D' → f D ≤ f D' :=
  Iff.rfl

/-- **Exact validity of `F1Q^\urcorner` for arbitrary objectives**. -/
theorem isF1QCornerOptimal_iff_tree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (f : (V → V → ℝ) → ℝ) {x D : V → V → ℝ} :
    IsF1QCornerOptimal G d L f x D ↔
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧
        (∀ T', IsAdmissibleTree G d T' →
          f (fun i j ↦ (T.dist i j : ℝ)) ≤ f (fun i j ↦ (T'.dist i j : ℝ))) ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) := by
  rw [← isF1QOptimal_iff_tree hL f, isF1QCornerOptimal_iff, isF1QOptimal_iff]
  simp only [isF1QCornerFeasible_iff_isF1QFeasible]

/-- **Exact validity of `F1Q^\urcorner` for `IsOptimalTree`**. -/
theorem isF1QCornerOptimal_iff_isOptimalTree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V → ℕ} {L : ℕ} (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (μ : V → V → ℝ) {x D : V → V → ℝ} :
    IsF1QCornerOptimal G d L (f1qObj μ) x D ↔
      ∃ T : SimpleGraph V, IsOptimalTree G d μ T ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = (T.dist i j : ℝ)) := by
  rw [isF1QCornerOptimal_iff_tree hL (f1qObj μ)]
  simp only [isOptimalTree_iff, f1qObj_dist, and_assoc]

end ProblemF1QCorner

/-! ### 4. Weighted OCSTP Extension (`\eqref{f1q_dij_2}'` and `\eqref{f1q_dij_var}'`) -/

section WeightedTreeDist

variable {V : Type*}

/-- Total edge length of a walk `p` with respect to edge-length weights `t : V → V → ℝ`. -/
def walkWeight {G : SimpleGraph V} (t : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => t u w + walkWeight t p

/-- `walkWeight` of the empty walk vanishes. -/
@[simp, grind =]
theorem walkWeight_nil {G : SimpleGraph V} (t : V → V → ℝ) (u : V) :
    walkWeight t (.nil : G.Walk u u) = 0 := rfl

/-- `walkWeight` of a cons step adds the first edge's weight to the tail weight. -/
@[simp, grind =]
theorem walkWeight_cons {G : SimpleGraph V} (t : V → V → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) : walkWeight t (.cons h p) = t u v + walkWeight t p := rfl

/-- `walkWeight` is additive under walk concatenation. -/
theorem walkWeight_append {G : SimpleGraph V} (t : V → V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkWeight t (p.append q) = walkWeight t p + walkWeight t q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

/-- Reversing a walk preserves `walkWeight` when edge lengths are symmetric on edges of `G`. -/
theorem walkWeight_reverse {G : SimpleGraph V} {t : V → V → ℝ}
    (ht_symm : ∀ a b, G.Adj a b → t a b = t b a) {u v : V} (p : G.Walk u v) :
    walkWeight t p.reverse = walkWeight t p := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [Walk.reverse_cons, walkWeight_append, ih, walkWeight_cons, walkWeight_cons, walkWeight_nil,
      add_zero, ht_symm _ _ h, add_comm]

/-- For unit edge lengths `t = 1`, `walkWeight` equals the combinatorial walk length. -/
theorem walkWeight_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkWeight (fun _ _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, add_comm]

/-- If `t` is nonnegative on edges of `G`, then `walkWeight t p` is nonnegative. -/
theorem walkWeight_nonneg {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 ≤ t a b) {u v : V} (p : G.Walk u v) : 0 ≤ walkWeight t p := by
  induction p with | nil => simp | cons h _ ih => exact add_nonneg (ht _ _ h) ih

/-- Weighted tree distance between `i` and `j` in a tree `T` with edge lengths `t : V → V → ℝ`,
defined as the sum of edge lengths along the unique simple path from `i` to `j`. -/
noncomputable def weightedTreeDist (T : SimpleGraph V) (hT : T.IsTree)
    (t : V → V → ℝ) (i j : V) : ℝ := walkWeight t (hT.existsUnique_path i j).choose

theorem weightedTreeDist_def (T : SimpleGraph V) (hT : T.IsTree) (t : V → V → ℝ) (i j : V) :
    weightedTreeDist T hT t i j = walkWeight t (hT.existsUnique_path i j).choose := rfl

/-- Evaluating `weightedTreeDist` along any simple path `p` from `i` to `j`. -/
theorem weightedTreeDist_eq_walkWeight {T : SimpleGraph V} (hT : T.IsTree) (t : V → V → ℝ)
    {i j : V} {p : T.Walk i j} (hp : p.IsPath) :
    weightedTreeDist T hT t i j = walkWeight t p := by
  rw [weightedTreeDist_def, (hT.existsUnique_path i j).choose_spec.2 p hp]

/-- Diagonal weighted tree distance vanishes. -/
@[simp, grind =]
theorem weightedTreeDist_self (T : SimpleGraph V) (hT : T.IsTree) (t : V → V → ℝ) (i : V) :
    weightedTreeDist T hT t i i = 0 := by
  rw [weightedTreeDist_eq_walkWeight hT t Walk.IsPath.nil, walkWeight_nil]

/-- Along any edge `T.Adj i j`, `weightedTreeDist` equals the edge length `t i j`. -/
theorem weightedTreeDist_of_adj {T : SimpleGraph V} (hT : T.IsTree) (t : V → V → ℝ) {i j : V}
    (h : T.Adj i j) : weightedTreeDist T hT t i j = t i j := by
  rw [weightedTreeDist_eq_walkWeight hT t (Walk.IsPath.nil.cons (by simpa using h.ne) (h := h)),
    walkWeight_cons, walkWeight_nil, add_zero]

/-- Symmetry of `weightedTreeDist` when edge lengths are symmetric on edges of `T`. -/
theorem weightedTreeDist_comm {T : SimpleGraph V} (hT : T.IsTree) {t : V → V → ℝ}
    (ht_symm : ∀ a b, T.Adj a b → t a b = t b a) (i j : V) :
    weightedTreeDist T hT t i j = weightedTreeDist T hT t j i := by
  let p := (hT.existsUnique_path i j).choose
  have hp : p.IsPath := (hT.existsUnique_path i j).choose_spec.1
  rw [weightedTreeDist_eq_walkWeight hT t hp, weightedTreeDist_eq_walkWeight hT t hp.reverse,
    walkWeight_reverse ht_symm p]

/-- For unit edge lengths `t = 1`, `weightedTreeDist` agrees with combinatorial tree distance. -/
theorem weightedTreeDist_one {T : SimpleGraph V} (hT : T.IsTree) (i j : V) :
    weightedTreeDist T hT (fun _ _ ↦ 1) i j = (T.dist i j : ℝ) := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist i j
  rw [weightedTreeDist_eq_walkWeight hT _ hp, walkWeight_one, hlen]

/-- `weightedTreeDist` is nonnegative whenever edge lengths are nonnegative on edges of `T`. -/
theorem weightedTreeDist_nonneg {T : SimpleGraph V} (hT : T.IsTree) {t : V → V → ℝ}
    (ht : ∀ a b, T.Adj a b → 0 ≤ t a b) (i j : V) : 0 ≤ weightedTreeDist T hT t i j :=
  walkWeight_nonneg ht _

end WeightedTreeDist

section WeightedLaplacian

variable {V : Type*} [Fintype V]

/-- **Repaired weighted forward identity**: for any finite tree `T`, positive symmetric edge
lengths `t`, and distinct vertices `i ≠ j`,
`∑ k ∈ T.neighborFinset i, (1 / t i k) * (weightedTreeDist T hT t k j -
  weightedTreeDist T hT t i j) = (T.degree i : ℝ) - 2`. -/
theorem weighted_laplacian_dist_eq_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {t : V → V → ℝ} (ht : ∀ a b, T.Adj a b → 0 < t a b ∧ t a b = t b a)
    {i j : V} (hij : i ≠ j) :
    ∑ k ∈ T.neighborFinset i, (1 / t i k) *
        (weightedTreeDist T hT t k j - weightedTreeDist T hT t i j) =
      (T.degree i : ℝ) - 2 := by
  classical
  let p := (hT.existsUnique_path i j).choose
  have hp : p.IsPath := (hT.existsUnique_path i j).choose_spec.1
  cases hpeq : p with
  | nil => exact absurd rfl hij
  | @cons _ q _ hadj_iq p_tail =>
    have hp_cons : (Walk.cons hadj_iq p_tail).IsPath := hpeq ▸ hp
    have hq_mem : q ∈ T.neighborFinset i := (T.mem_neighborFinset i q).mpr hadj_iq
    have hdeg_pos : 1 ≤ T.degree i := by
      rw [← T.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨q, hq_mem⟩
    have hq_term : (1 / t i q) * (weightedTreeDist T hT t q j - weightedTreeDist T hT t i j) =
        -1 := by
      rw [weightedTreeDist_eq_walkWeight hT t hp_cons,
        weightedTreeDist_eq_walkWeight hT t hp_cons.of_cons, walkWeight_cons]
      have hpos : t i q ≠ 0 := ne_of_gt (ht i q hadj_iq).1; field_simp [hpos]; ring
    have hrest : ∀ k ∈ (T.neighborFinset i).erase q,
        (1 / t i k) * (weightedTreeDist T hT t k j - weightedTreeDist T hT t i j) = 1 := by
      intro k hk; obtain ⟨hkq, hk_mem⟩ := Finset.mem_erase.mp hk
      have hadj_ik : T.Adj i k := (T.mem_neighborFinset i k).mp hk_mem
      have hk_not_supp : k ∉ (Walk.cons hadj_iq p_tail).support := fun hsupp ↦
        hkq ((hT.isAcyclic.eq_snd_of_adj_start hp_cons hadj_ik hsupp).trans
          (Walk.snd_cons p_tail hadj_iq))
      rw [weightedTreeDist_eq_walkWeight hT t (hp_cons.cons hk_not_supp (h := hadj_ik.symm)),
        weightedTreeDist_eq_walkWeight hT t hp_cons, walkWeight_cons, (ht k i hadj_ik.symm).2]
      have hpos : t i k ≠ 0 := ne_of_gt (ht i k hadj_ik).1; field_simp [hpos]; ring
    rw [← Finset.add_sum_erase (T.neighborFinset i) _ hq_mem, hq_term, Finset.sum_congr rfl hrest,
      Finset.sum_const, Finset.card_erase_of_mem hq_mem, T.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one, Nat.cast_sub hdeg_pos, Nat.cast_one]; ring

private lemma connectedComponent_weighted_isTree_and_deg {G : SimpleGraph V} [DecidableRel G.Adj]
    {t D : V → V → ℝ} (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a) (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → t i j ≤ D i j)
    (heq : ∀ i j, i ≠ j →
      ∑ k ∈ G.neighborFinset i, (1 / t i k) * (D k j - D i j) = (G.degree i : ℝ) - 2)
    (C : G.ConnectedComponent) [DecidablePred (· ∈ C.supp)] :
    C.toSimpleGraph.IsTree ∧
      ∑ i ∈ C.supp.toFinset, (G.degree i : ℝ) = 2 * ((C.supp.toFinset.card : ℝ) - 1) := by
  classical
  let S : Finset V := C.supp.toFinset
  have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
    Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr <| by
    obtain ⟨v, hv⟩ := C.nonempty_supp; exact Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
  have hrow : ∀ j ∈ S, (∑ k ∈ G.neighborFinset j, (1 / t j k) * D k j) +
      ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) = 0 := fun j hj ↦ by
    have hzero := sum_weighted_neighbor_diff_eq_zero_of_closed G S hclosed
      (fun a b ↦ 1 / t a b) (fun a b hab ↦ by rw [(ht a b hab).2]) (fun i ↦ D i j)
    rw [← Finset.add_sum_erase S _ hj] at hzero
    have hdiag_t : ∑ k ∈ G.neighborFinset j, (1 / t j k) * (D k j - D j j) =
        ∑ k ∈ G.neighborFinset j, (1 / t j k) * D k j := by simp only [hdiag j, sub_zero]
    have hcongr : ∑ i ∈ S.erase j, ∑ k ∈ G.neighborFinset i, (1 / t i k) * (D k j - D i j) =
        ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) :=
      Finset.sum_congr rfl fun i hi ↦ heq i j (Finset.mem_erase.mp hi).1
    rw [← hdiag_t, ← hcongr, hzero]
  have htot := Finset.sum_congr (s₁ := S) rfl hrow
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at htot
  have hsecond : ∑ j ∈ S, ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) =
      ((S.card : ℝ) - 1) * ((∑ i ∈ S, (G.degree i : ℝ)) - 2 * (S.card : ℝ)) := by
    have hcongr : ∑ j ∈ S, ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) =
        ∑ j ∈ S, ((∑ i ∈ S, ((G.degree i : ℝ) - 2)) - ((G.degree j : ℝ) - 2)) :=
      Finset.sum_congr rfl fun j hj ↦
        eq_sub_of_add_eq' (Finset.add_sum_erase S (fun i ↦ (G.degree i : ℝ) - 2) hj)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hge_sum : ∑ j ∈ S, (G.degree j : ℝ) ≤
      ∑ j ∈ S, ∑ k ∈ G.neighborFinset j, (1 / t j k) * D k j :=
    Finset.sum_le_sum fun j _ ↦ by
      calc (G.degree j : ℝ) = ∑ _k ∈ G.neighborFinset j, (1 : ℝ) := by
            simp [G.card_neighborFinset_eq_degree]
        _ ≤ ∑ k ∈ G.neighborFinset j, (1 / t j k) * D k j := Finset.sum_le_sum fun k hk ↦ by
            have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
            obtain ⟨hpos, hsym⟩ := ht j k hadj
            have hmul := mul_le_mul_of_nonneg_left (hsym ▸ hge k j hadj.symm)
              (le_of_lt (one_div_pos.mpr hpos))
            rwa [one_div_mul_cancel (ne_of_gt hpos)] at hmul
  rw [hsecond] at htot
  exact connectedComponent_isTree_and_deg_sum_of_le G C (by nlinarith)

private lemma weighted_dirichlet_eq_zero_imp_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ a b, G.Adj a b → 0 < w a b ∧ w a b = w b a) {x : V → ℝ}
    (hzero : ∑ i : V, x i * ∑ k ∈ G.neighborFinset i, w i k * (x i - x k) = 0) :
    ∀ i k, G.Adj i k → x i = x k := by
  classical
  have hquad : ∑ i : V, ∑ k : V, (if G.Adj i k then w i k * (x i - x k) ^ 2 else 0) = 0 := by
    have h1 : ∑ i : V, x i * ∑ k ∈ G.neighborFinset i, w i k * (x i - x k) =
        ∑ i : V, ∑ k : V, if G.Adj i k then w i k * x i * (x i - x k) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter,
          show Finset.univ.filter (fun k ↦ G.Adj i k) = G.neighborFinset i from
            Finset.ext fun k ↦ by simp [mem_neighborFinset]]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ i : V, ∑ k : V, (if G.Adj i k then w i k * x i * (x i - x k) else 0) =
        ∑ i : V, ∑ k : V, if G.Adj i k then -(w i k * x k * (x i - x k)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : G.Adj i k
      · simp only [h, h.symm, ↓reduceIte, (hw i k h).2]; ring
      · simp only [h, show ¬G.Adj k i from fun hki ↦ h hki.symm, ↓reduceIte]
    have hsum : ∑ i : V, ∑ k : V, (if G.Adj i k then w i k * (x i - x k) ^ 2 else 0) =
        (∑ i : V, ∑ k : V, if G.Adj i k then w i k * x i * (x i - x k) else 0) +
          (∑ i : V, ∑ k : V, if G.Adj i k then -(w i k * x k * (x i - x k)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hsum, ← h2, ← h1, hzero, add_zero]
  have hnn : ∀ i k, 0 ≤ if G.Adj i k then w i k * (x i - x k) ^ 2 else 0 := fun i k ↦ by
    split_ifs with h
    · exact mul_nonneg (le_of_lt (hw i k h).1) (sq_nonneg _)
    · exact le_rfl
  intro i k hik
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hnn a b).mp hquad i (Finset.mem_univ i)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn i b).mp hi k (Finset.mem_univ k)
  simp only [hik, ↓reduceIte] at hk
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hk).resolve_left (ne_of_gt (hw i k hik).1)))

/-- **Repaired weighted bilinear converse**: on any nonempty finite graph `G` with positive
symmetric edge lengths `t`, if `D : V → V → ℝ` vanishes on the diagonal, satisfies `t i j ≤ D i j`
on edges of `G`, and satisfies `∑ k ∈ G.neighborFinset i, (1 / t i k) * (D k j - D i j) =
(G.degree i : ℝ) - 2` for all `i ≠ j`, then `G` is a tree and `D = weightedTreeDist G hT t`. -/
theorem isTree_and_eq_weightedTreeDist_of_weighted_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t D : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a) (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → t i j ≤ D i j)
    (heq : ∀ i j, i ≠ j →
      ∑ k ∈ G.neighborFinset i, (1 / t i k) * (D k j - D i j) = (G.degree i : ℝ) - 2) :
    ∃ hT : G.IsTree, ∀ i j : V, D i j = weightedTreeDist G hT t i j := by
  classical
  have hcomp := fun C ↦ connectedComponent_weighted_isTree_and_deg ht hdiag hge heq C
  have hacyc : G.IsAcyclic := fun v c hc ↦ by
    let C := G.connectedComponentMk v
    have hsub : ∀ x ∈ c.support, x ∈ C.supp := fun x hx ↦
      ConnectedComponent.sound (c.takeUntil x hx).reachable.symm
    exact (hcomp C).1.isAcyclic (c.induce C.supp hsub) <|
      Walk.IsCycle.of_map (f := (Embedding.induce C.supp).toHom)
        (by simpa [Walk.map_induce] using hc)
  have hw_symm : ∀ a b, G.Adj a b → (1 / t a b) = (1 / t b a) := fun a b hab ↦ by
    rw [(ht a b hab).2]
  have hpre : G.Preconnected := by
    let u : V := Classical.arbitrary V; let C := G.connectedComponentMk u
    let S : Finset V := C.supp.toFinset
    have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
      Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
    have hall : ∀ j : V, G.Reachable u j := fun j ↦ by
      by_contra hnot
      have hj_not : j ∉ S := fun hj ↦ by
        rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hj
        exact hnot (ConnectedComponent.exact hj.symm)
      have hzero := sum_weighted_neighbor_diff_eq_zero_of_closed G S hclosed
        (fun a b ↦ 1 / t a b) hw_symm (fun i ↦ D i j)
      have hcongr : ∑ i ∈ S, ∑ k ∈ G.neighborFinset i, (1 / t i k) * (D k j - D i j) =
          ∑ i ∈ S, ((G.degree i : ℝ) - 2) :=
        Finset.sum_congr rfl fun i hi ↦ heq i j (fun hij ↦ hj_not (hij ▸ hi))
      rw [hzero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, (hcomp C).2] at hcongr
      linarith
    exact fun a b ↦ (hall a).symm.trans (hall b)
  have hT : G.IsTree := ⟨⟨hpre⟩, hacyc⟩
  refine ⟨hT, fun i j ↦ ?_⟩
  let x : V → ℝ := fun k ↦ D k j - weightedTreeDist G hT t k j
  have hxj : x j = 0 := by simp [x, hdiag j]
  have hrow_zero : ∀ k : V, k ≠ j →
      ∑ r ∈ G.neighborFinset k, (1 / t k r) * (x k - x r) = 0 := fun k hkj ↦ by
    have hdiff : ∑ r ∈ G.neighborFinset k, (1 / t k r) * (x k - x r) =
        (∑ r ∈ G.neighborFinset k,
            (1 / t k r) * (weightedTreeDist G hT t r j - weightedTreeDist G hT t k j)) -
          (∑ r ∈ G.neighborFinset k, (1 / t k r) * (D r j - D k j)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by simp only [x]; ring
    rw [hdiff, weighted_laplacian_dist_eq_of_isTree hT ht hkj, heq k j hkj, sub_self]
  have hdirichlet : ∑ k : V, x k * ∑ r ∈ G.neighborFinset k, (1 / t k r) * (x k - x r) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ if hkj : k = j then by rw [hkj, hxj, zero_mul]
      else by rw [hrow_zero k hkj, mul_zero]
  have hadj_eq : ∀ a b, G.Adj a b → x a = x b :=
    weighted_dirichlet_eq_zero_imp_eq
      (fun a b hab ↦ ⟨one_div_pos.mpr (ht a b hab).1, hw_symm a b hab⟩) hdirichlet
  have hwalk_eq : ∀ {a b : V} (w : G.Walk a b), x a = x b := fun w ↦ by
    induction w with | nil => rfl | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  obtain ⟨w⟩ := hT.connected i j; exact sub_eq_zero.mp ((hwalk_eq w).trans hxj)

/-- Repaired feasible predicate for weighted `F1Q`, retaining `k = j` in the coefficient of `D i j`
and imposing `t i j * x i j ≤ D i j` on edges of `G`. -/
def IsWeightedF1QFeasible [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ)
    (t x D : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
  (∀ i j, i ≠ j → D i j = D j i) ∧ (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
  (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j -
    (∑ k ∈ G.neighborFinset i, x i k / t i k) * D i j = (d i : ℝ) - 2)

theorem isWeightedF1QFeasible_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) (t x D : V → V → ℝ) :
    IsWeightedF1QFeasible G d t x D =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
        (∀ i j, i ≠ j → D i j = D j i) ∧ (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
        (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j -
          (∑ k ∈ G.neighborFinset i, x i k / t i k) * D i j = (d i : ℝ) - 2)) := rfl

@[simp, grind =]
theorem isWeightedF1QFeasible_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) (t x D : V → V → ℝ) :
    IsWeightedF1QFeasible G d t x D ↔
      (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i) ∧ (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
      (∀ i j, i ≠ j → ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j -
        (∑ k ∈ G.neighborFinset i, x i k / t i k) * D i j = (d i : ℝ) - 2) := Iff.rfl

private lemma weighted_diff_split {T : SimpleGraph V} [DecidableRel T.Adj] (t D : V → V → ℝ)
    (i j : V) :
    ∑ k ∈ T.neighborFinset i, (1 / t i k) * (D k j - D i j) =
      (∑ k ∈ T.neighborFinset i, (1 / t i k) * D k j) -
        (∑ k ∈ T.neighborFinset i, 1 / t i k) * D i j := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact characterization of repaired weighted `F1Q`**: for positive symmetric edge lengths `t`,
`(x, D)` is feasible for repaired weighted `F1Q` iff `x` encodes an admissible spanning tree `T` on
edges of `G` and `D` equals `weightedTreeDist T hT t`. -/
theorem isWeightedF1QFeasible_iff_tree_and_dist [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} {t : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a) {x D : V → V → ℝ} :
    IsWeightedF1QFeasible G d t x D ↔
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧ ∃ hT : T.IsTree,
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, D i j = weightedTreeDist T hT t i j) := by
  classical
  constructor
  · intro h
    let T : SimpleGraph V := graphOfBin G x (fun i j hij ↦ (h.1 i j hij).1)
    have hdeg : ∀ i : V, T.degree i = d i := degree_graphOfBin_eq_of_sum h.1 h.2.1
    have heq : ∀ i j, i ≠ j →
        ∑ k ∈ T.neighborFinset i, (1 / t i k) * (D k j - D i j) = (T.degree i : ℝ) - 2 := by
      intro i j hij
      have h1 : ∑ k ∈ T.neighborFinset i, (1 / t i k) * D k j =
          ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j := by
        rw [sum_neighbor_eq_sum_mul_bin G x (fun a b hab ↦ (h.1 a b hab).1)
            (fun a b hab ↦ (h.1 a b hab).2) i (fun k ↦ (1 / t i k) * D k j),
          Finset.sum_congr rfl fun k _ ↦ show x i k * ((1 / t i k) * D k j) =
            (x i k / t i k) * D k j by ring,
          ← sum_erase_mul_eq_sum_of_zero _ j (fun k ↦ x i k / t i k) (fun k ↦ D k j) (h.2.2.1 j)]
      have h2 : ∑ k ∈ T.neighborFinset i, 1 / t i k = ∑ k ∈ G.neighborFinset i, x i k / t i k := by
        rw [sum_neighbor_eq_sum_mul_bin G x (fun a b hab ↦ (h.1 a b hab).1)
          (fun a b hab ↦ (h.1 a b hab).2) i (fun k ↦ 1 / t i k)]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [weighted_diff_split, h1, h2, hdeg i]; exact h.2.2.2.2.2 i j hij
    obtain ⟨hTree, hD⟩ := isTree_and_eq_weightedTreeDist_of_weighted_eq (G := T)
      (fun a b hab ↦ ht a b hab.1) h.2.2.1
      (fun i j hij ↦ by simpa [hij.2] using h.2.2.2.2.1 i j hij.1) heq
    exact ⟨T, (isAdmissibleTree_iff_degree G d T).mpr ⟨graphOfBin_le G x _, hTree, hdeg⟩, hTree,
      fun i j hij ↦ ⟨fun hTA ↦ hTA.2, fun hTA ↦ (h.1 i j hij).2.resolve_right fun h1 ↦
        hTA ⟨hij, h1⟩⟩, hD⟩
  · rintro ⟨T, hT, htree, hx, hD⟩
    obtain ⟨hle, -, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
    have hx_eq : ∀ i j, G.Adj i j → x i j = edgeInd T i j := fun i j hij ↦ by
      by_cases hTA : T.Adj i j
      · rw [(hx i j hij).1 hTA, edgeInd_of_adj hTA]
      · rw [(hx i j hij).2 hTA, edgeInd_of_not_adj hTA]
    have htT : ∀ a b, T.Adj a b → 0 < t a b ∧ t a b = t b a := fun a b hab ↦ ht a b (hle hab)
    refine ⟨fun i j hij ↦ by
        rw [hx_eq i j hij, hx_eq j i hij.symm]
        exact ⟨edgeInd_symm T i j, edgeInd_eq_zero_or_one T i j⟩,
      fun i ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ hx_eq i j ((G.mem_neighborFinset i j).mp hj),
          sum_edgeInd_eq_degree hle i, hdeg i],
      fun i ↦ by rw [hD i i, weightedTreeDist_self],
      fun i j _ ↦ by
        rw [hD i j, hD j i, weightedTreeDist_comm htree (fun a b hab ↦ (htT a b hab).2)],
      fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hD i j]
      by_cases hTA : T.Adj i j
      · rw [(hx i j hij).1 hTA, mul_one, weightedTreeDist_of_adj htree t hTA]
      · rw [(hx i j hij).2 hTA, mul_zero]
        exact weightedTreeDist_nonneg htree (fun a b hab ↦ le_of_lt (htT a b hab).1) i j
    · have h1 : ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j =
          ∑ k ∈ T.neighborFinset i, (1 / t i k) * weightedTreeDist T htree t k j := by
        have hcongr : ∑ k ∈ (G.neighborFinset i).erase j, (x i k / t i k) * D k j =
            ∑ k ∈ (G.neighborFinset i).erase j,
              edgeInd T i k * ((1 / t i k) * weightedTreeDist T htree t k j) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hx_eq i k ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2), hD k j]
            ring
        rw [hcongr, sum_erase_edgeInd hle (fun k ↦ (1 / t i k) * weightedTreeDist T htree t k j)
          i j (by simp)]
      have h2 : ∑ k ∈ G.neighborFinset i, x i k / t i k = ∑ k ∈ T.neighborFinset i, 1 / t i k := by
        have hcongr : ∑ k ∈ G.neighborFinset i, x i k / t i k =
            ∑ k ∈ G.neighborFinset i, edgeInd T i k * (1 / t i k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hx_eq i k ((G.mem_neighborFinset i k).mp hk)]; ring
        rw [hcongr, sum_neighbor_edgeInd_mul hle]
      rw [h1, h2, hD i j, ← weighted_diff_split, ← hdeg i]
      exact weighted_laplacian_dist_eq_of_isTree htree htT hij

end WeightedLaplacian

section WeightedErrata

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with `t = 1` and `d = ![1, 1]` showing that
excluding `k = j` from the second sum in the weighted neighbor-distance equation evaluates to
`0 ≠ -1 = d_0 - 2` at `(0, 1)`. -/
theorem weighted_f1q_printed_eq_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let d : Fin 2 → ℕ := ![1, 1]
    let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → Fin 2 → ℝ := edgeInd G
    let D : Fin 2 → Fin 2 → ℝ := fun i j ↦ (G.dist i j : ℝ)
    IsAdmissibleTree G d G ∧
      (∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a) ∧
      (∑ k ∈ (G.neighborFinset 0).erase 1, (x 0 k / t 0 k) * D k 1 -
          (∑ k ∈ (G.neighborFinset 0).erase 1, x 0 k / t 0 k) * D 0 1 = 0) ∧
      ((d 0 : ℝ) - 2 = -1) ∧
      (∑ k ∈ (G.neighborFinset 0).erase 1, (x 0 k / t 0 k) * D k 1 -
          (∑ k ∈ (G.neighborFinset 0).erase 1, x 0 k / t 0 k) * D 0 1 ≠ (d 0 : ℝ) - 2) := by
  let G : SimpleGraph (Fin 2) := ⊤; let d : Fin 2 → ℕ := ![1, 1]
  have hadm : IsAdmissibleTree G d G := (isAdmissibleTree_iff_degree G d G).mpr
    ⟨le_rfl, isTree_top_fin_two, fun v ↦ by fin_cases v <;> simp [G, d, complete_graph_degree]⟩
  have hempty : (G.neighborFinset 0).erase 1 = ∅ := by ext k; fin_cases k <;> simp [G]
  have hlhs : ∑ k ∈ (G.neighborFinset 0).erase 1,
        (edgeInd G 0 k / (1 : ℝ)) * (G.dist k 1 : ℝ) -
      (∑ k ∈ (G.neighborFinset 0).erase 1, edgeInd G 0 k / (1 : ℝ)) * (G.dist 0 1 : ℝ) = 0 := by
    rw [hempty]; simp
  have hrhs : (d 0 : ℝ) - 2 = -1 := by norm_num [d]
  exact ⟨hadm, fun _ _ _ ↦ ⟨by norm_num, rfl⟩, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Counterexample on `K₃` (`⊤ : SimpleGraph (Fin 3)`) with `t 0 1 = t 1 2 = 1` and `t 0 2 = 10`
showing that `pathGraph 3` (`0 - 1 - 2`) has `weightedTreeDist = 2 < 10 = t 0 2`, refuting a
universal non-tree-edge lower bound `d_{02} ≥ t_{02}`. -/
theorem weighted_f1q_printed_lb_counterexample :
    let t : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10 else 1
    IsAdmissibleTree (⊤ : SimpleGraph (Fin 3)) ![1, 2, 1] (pathGraph 3) ∧
      (∀ a b, (⊤ : SimpleGraph (Fin 3)).Adj a b → 0 < t a b ∧ t a b = t b a) ∧
      weightedTreeDist (pathGraph 3) (isTree_pathGraph_add_one 2) t 0 2 = 2 ∧
      t 0 2 = 10 ∧
      weightedTreeDist (pathGraph 3) (isTree_pathGraph_add_one 2) t 0 2 < t 0 2 := by
  let t : Fin 3 → Fin 3 → ℝ :=
    fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10 else 1
  have ht : ∀ a b, (⊤ : SimpleGraph (Fin 3)).Adj a b → 0 < t a b ∧ t a b = t b a := by
    intro a b _; fin_cases a <;> fin_cases b <;> norm_num [t]
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hp : p.IsPath :=
    (Walk.IsPath.nil.cons (by decide) (h := h12)).cons
      (by simp [Walk.support_cons, Walk.support_nil]) (h := h01)
  have hw : weightedTreeDist (pathGraph 3) (isTree_pathGraph_add_one 2) t 0 2 = 2 := by
    rw [weightedTreeDist_eq_walkWeight (isTree_pathGraph_add_one 2) t hp]
    simp only [p, walkWeight_cons, walkWeight_nil, add_zero, t]; norm_num
  have ht02 : t 0 2 = 10 := by norm_num [t]
  exact ⟨pathGraph_three_hub_leaf_neighbors.1, ht, hw, ht02, by linarith⟩

end WeightedErrata

/-! ### 5. Intended-Domain Non-Vacuity Witness (`pathGraph 3`, `d = ![1, 2, 1]`) -/

section F1QWitness

private lemma eq_pathGraph_three_of_isAdmissibleTree {T : SimpleGraph (Fin 3)}
    (hT : IsAdmissibleTree ⊤ ![1, 2, 1] T) : T = pathGraph 3 := by
  classical
  obtain ⟨-, -, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ ![1, 2, 1] T).mp hT
  have hsub : T.neighborFinset 1 ⊆ {0, 2} := fun v hv ↦ by
    have hne : v ≠ 1 := (T.ne_of_adj ((T.mem_neighborFinset 1 v).mp hv)).symm
    fin_cases v <;> simp at hne ⊢
  have h1 : T.neighborFinset 1 = {0, 2} := Finset.eq_of_subset_of_card_le hsub <| by
    rw [T.card_neighborFinset_eq_degree, hdeg 1]; decide
  have hadj10 : T.Adj 1 0 := (T.mem_neighborFinset 1 0).mp (by rw [h1]; decide)
  have hadj12 : T.Adj 1 2 := (T.mem_neighborFinset 1 2).mp (by rw [h1]; decide)
  have hna02 : ¬T.Adj 0 2 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  have hna20 : ¬T.Adj 2 0 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pathGraph_adj,
      hadj10, hadj10.symm, hadj12, hadj12.symm, hna02, hna20, T.loopless.irrefl] <;>
    decide

/-- Concrete witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`) with arborescent degree sequence
`d = ![1, 2, 1]` verifying joint satisfiability and exact optimality of `pathGraph 3` across
`IsOptimalTree`, `IsF1QOptimal`, `IsF1QCornerOptimal`, and `IsWeightedF1QFeasible`, with optimal
objective value `44`. -/
theorem pathGraph_three_f1q_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let d : Fin 3 → ℕ := ![1, 2, 1]
    let μ : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ if (pathGraph 3).Adj i j then 10 else if i = j then 0 else 1
    let x : Fin 3 → Fin 3 → ℝ := edgeInd (pathGraph 3)
    let D : Fin 3 → Fin 3 → ℝ := fun i j ↦ ((pathGraph 3).dist i j : ℝ)
    IsOptimalTree G d μ (pathGraph 3) ∧
      IsF1QOptimal G d (maxDiameter d) (f1qObj μ) x D ∧
      IsF1QCornerOptimal G d (maxDiameter d) (f1qObj μ) x D ∧
      IsWeightedF1QFeasible G d (fun _ _ ↦ 1) x D ∧
      f1qObj μ D = 44 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let d : Fin 3 → ℕ := ![1, 2, 1]
  let μ : Fin 3 → Fin 3 → ℝ :=
    fun i j ↦ if (pathGraph 3).Adj i j then 10 else if i = j then 0 else 1
  let x : Fin 3 → Fin 3 → ℝ := edgeInd (pathGraph 3)
  let D : Fin 3 → Fin 3 → ℝ := fun i j ↦ ((pathGraph 3).dist i j : ℝ)
  have hadm : IsAdmissibleTree G d (pathGraph 3) := pathGraph_three_hub_leaf_neighbors.1
  have hopt : IsOptimalTree G d μ (pathGraph 3) :=
    ⟨hadm, fun T' hT' ↦ by rw [eq_pathGraph_three_of_isAdmissibleTree hT']⟩
  have hx : ∀ i j, G.Adj i j → ((pathGraph 3).Adj i j → x i j = 1) ∧
      (¬(pathGraph 3).Adj i j → x i j = 0) :=
    fun _ _ _ ↦ ⟨edgeInd_of_adj, edgeInd_of_not_adj⟩
  have hf1q : IsF1QOptimal G d (maxDiameter d) (f1qObj μ) x D :=
    (isF1QOptimal_maxDiameter_iff_isOptimalTree μ).mpr ⟨pathGraph 3, hopt, hx, fun _ _ ↦ rfl⟩
  have hf1qc : IsF1QCornerOptimal G d (maxDiameter d) (f1qObj μ) x D :=
    (isF1QCornerOptimal_iff_isOptimalTree (fun _ hT ↦ hT.dist_le_maxDiameter) μ).mpr
      ⟨pathGraph 3, hopt, hx, fun _ _ ↦ rfl⟩
  have hwf1q : IsWeightedF1QFeasible G d (fun _ _ ↦ 1) x D :=
    (isWeightedF1QFeasible_iff_tree_and_dist (fun _ _ _ ↦ ⟨by norm_num, rfl⟩)).mpr
      ⟨pathGraph 3, hadm, isTree_pathGraph_add_one 2, hx,
        fun i j ↦ (weightedTreeDist_one (isTree_pathGraph_add_one 2) i j).symm⟩
  have hval : f1qObj μ D = 44 := by
    have hD_eval : ∀ i j : Fin 3, D i j = (((i : ℤ) - (j : ℤ)).natAbs : ℝ) := fun i j ↦
      (goubko_pathGraph_three_witness.2 i j).symm
    rw [f1qObj_eq_sum_univ_of_diag_zero μ (fun i ↦ by simp [D])]
    simp_rw [hD_eval, Fin.sum_univ_three]
    norm_num [μ, pathGraph_adj]
  exact ⟨hopt, hf1q, hf1qc, hwf1q, hval⟩

end F1QWitness

end Papers.arxiv_2101_03872
