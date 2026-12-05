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

/-!
# Binary Distance-Based MIQCP and MILP Formulations (Problems F2Q and F2L)

This module formalizes the binary distance-based mixed-integer quadratic formulation **F2Q**
(Section 4.1.3, Eq. (7), Eqs. (8a)–(8i), Proposition 2), its exact linearization **F2L**
(Section 4.2.3, Eqs. (13a)–(13k)), and their extension to connected subgraphs with cycles for
non-arborescent degree sequences (Conclusion, bullet 1) from Veremyev and Goubko
(`arXiv:2101.03872v1`).

## Main declarations

- **Connected-subgraph generalization**: `IsAdmissibleConnected`, `isAdmissibleConnected_def`,
  `isAdmissibleConnected_iff`, `isAdmissibleConnected_iff_degree`, `IsOptimalConnected`,
  `isOptimalConnected_def`, `isOptimalConnected_iff`,
  `isAdmissibleConnected_iff_isAdmissibleTree`, `isOptimalConnected_iff_isOptimalTree`.
- **Problem F2Q (Eqs. (8a)–(8i))**: `f2qObj`, `f2qObj_def`, `f2qObj_distIndicator_eq_commCost`,
  `IsF2QRelaxedFeasible`, `isF2QRelaxedFeasible_def`, `IsF2QBinaryFeasible`,
  `isF2QBinaryFeasible_def`, `IsF2QBinaryFeasible.toRelaxed`, `IsF2QRelaxedFeasible.hx_symm`,
  `IsF2QRelaxedFeasible.graph`, `IsF2QRelaxedFeasible.graph_def`, `IsF2QRelaxedOptimal`,
  `isF2QRelaxedOptimal_def`, `IsF2QBinaryOptimal`, `isF2QBinaryOptimal_def`.
- **Proposition 2 and connected-subgraph validity for F2Q**:
  `IsF2QRelaxedFeasible.dist_le_of_pos`, `IsF2QRelaxedFeasible.connected_and_dist_le`,
  `IsF2QRelaxedFeasible.connected`, `IsF2QRelaxedFeasible.isAdmissibleConnected`,
  `IsF2QRelaxedFeasible.isAdmissibleTree`, `isF2QBinaryFeasible_of_connected`,
  `IsF2QRelaxedFeasible.le_distIndicator`, `IsF2QRelaxedFeasible.commCost_le_f2qObj`,
  `f2q_connected_exists`, `f2q_connected_forall`, `f2q_binary_connected_forall`,
  `prop_validity_F2Q_exists`, `prop_validity_F2Q_forall`, `prop_validity_F2Q_binary_forall`.
- **Problem F2L (Eqs. (13a)–(13k)) & projection equivalence**: `IsF2LRelaxedFeasible`,
  `isF2LRelaxedFeasible_def`, `IsF2LBinaryFeasible`, `isF2LBinaryFeasible_def`,
  `IsF2LBinaryFeasible.toRelaxed`, `IsF2LRelaxedFeasible.hx_symm`, `IsF2LRelaxedFeasible.graph`,
  `IsF2LRelaxedFeasible.graph_def`, `IsF2LRelaxedOptimal`, `isF2LRelaxedOptimal_def`,
  `IsF2LBinaryOptimal`, `isF2LBinaryOptimal_def`, `IsF2LRelaxedFeasible.toF2Q`,
  `isF2QRelaxedFeasible_iff_exists_f2l`, `isF2QBinaryFeasible_iff_exists_f2l`,
  `isF2LRelaxedOptimal_iff_f2q`, `isF2LBinaryOptimal_iff_f2q`,
  `f2l_connected_exists`, `f2l_connected_forall`, `f2l_binary_connected_forall`,
  `f2l_validity_exists`, `f2l_validity_forall`, `f2l_binary_validity_forall`.
- **Concrete intended-domain witnesses**: `pathFourDeg`, `pathFourDeg_def`, `pathFourReq`,
  `pathFourReq_def`, `pathGraph_four_isOptimalTree`, `pathGraph_four_f2q_f2l_witness`,
  `cycleFourDeg`, `cycleFourDeg_def`, `cycleFour_connected_f2q_witness`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`):
- Section 4.1.3 (``, Eq. (7), Problem F2Q ``,
  Eqs. (8a)–(8i)): `f2qObj`, `IsF2QRelaxedFeasible`, `IsF2QBinaryFeasible`, `IsF2QRelaxedOptimal`,
  `IsF2QBinaryOptimal`.
- Proposition 2 (``, Eq. (9)): `IsF2QRelaxedFeasible.dist_le_of_pos`,
  `IsF2QRelaxedFeasible.isAdmissibleTree`, `isF2QBinaryFeasible_of_connected`,
  `IsF2QRelaxedFeasible.commCost_le_f2qObj`, `prop_validity_F2Q_exists`,
  `prop_validity_F2Q_forall`, `prop_validity_F2Q_binary_forall`.
- Section 4.2.3 (``, Problem F2L ``, Eqs. (13a)–(13k)):
  `IsF2LRelaxedFeasible`, `IsF2LBinaryFeasible`, `IsF2LRelaxedOptimal`, `IsF2LBinaryOptimal`,
  `isF2QRelaxedFeasible_iff_exists_f2l`, `isF2QBinaryFeasible_iff_exists_f2l`,
  `f2l_validity_exists`, `f2l_validity_forall`, `f2l_binary_validity_forall`.
- Section 6 (Conclusion, bullet 1, extension to connected graphs with cycles):
  `IsAdmissibleConnected`, `IsOptimalConnected`, `isAdmissibleConnected_iff_isAdmissibleTree`,
  `isOptimalConnected_iff_isOptimalTree`, `f2q_connected_exists`, `f2q_connected_forall`,
  `f2l_connected_exists`, `f2l_connected_forall`, `cycleFour_connected_f2q_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Connected-Subgraph Generalization -/

section AdmissibleConnected

variable {V : Type*}

/-- `IsAdmissibleConnected G d H` holds when `H` is a connected spanning subgraph of `G` whose
vertex degrees realize the prescribed sequence `d : V → ℕ` (allowing cycles when `d` is not
arborescent). -/
def IsAdmissibleConnected (G : SimpleGraph V) (d : V → ℕ) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ H.Connected ∧ ∀ v : V, (H.neighborSet v).ncard = d v

theorem isAdmissibleConnected_def (G : SimpleGraph V) (d : V → ℕ) (H : SimpleGraph V) :
    IsAdmissibleConnected G d H =
      (H ≤ G ∧ H.Connected ∧ ∀ v : V, (H.neighborSet v).ncard = d v) := rfl

@[simp, grind =]
theorem isAdmissibleConnected_iff (G : SimpleGraph V) (d : V → ℕ) (H : SimpleGraph V) :
    IsAdmissibleConnected G d H ↔
      H ≤ G ∧ H.Connected ∧ ∀ v : V, (H.neighborSet v).ncard = d v := Iff.rfl

/-- Characterization of `IsAdmissibleConnected G d H` using `H.degree v`. -/
theorem isAdmissibleConnected_iff_degree [Fintype V] (G : SimpleGraph V) (d : V → ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsAdmissibleConnected G d H ↔ H ≤ G ∧ H.Connected ∧ ∀ v : V, H.degree v = d v := by
  simp only [isAdmissibleConnected_iff, H.ncard_neighborSet]

/-- `IsOptimalConnected G d μ H` states that `H` is an admissible connected spanning subgraph of `G`
with degree sequence `d` minimizing `commCost μ` over all admissible connected spanning subgraphs.
-/
def IsOptimalConnected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (H : SimpleGraph V) : Prop :=
  IsAdmissibleConnected G d H ∧
    ∀ H', IsAdmissibleConnected G d H' → commCost μ H ≤ commCost μ H'

theorem isOptimalConnected_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (H : SimpleGraph V) :
    IsOptimalConnected G d μ H =
      (IsAdmissibleConnected G d H ∧
        ∀ H', IsAdmissibleConnected G d H' → commCost μ H ≤ commCost μ H') := rfl

@[simp, grind =]
theorem isOptimalConnected_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (H : SimpleGraph V) :
    IsOptimalConnected G d μ H ↔
      IsAdmissibleConnected G d H ∧
        ∀ H', IsAdmissibleConnected G d H' → commCost μ H ≤ commCost μ H' := Iff.rfl

/-- When the degree sequence `d` is arborescent, connected spanning subgraphs with degree sequence
`d` coincide with admissible spanning trees. -/
theorem isAdmissibleConnected_iff_isAdmissibleTree [Fintype V] {G : SimpleGraph V} {d : V → ℕ}
    (harb : IsArborescent d) (H : SimpleGraph V) :
    IsAdmissibleConnected G d H ↔ IsAdmissibleTree G d H := by
  classical
  rw [isAdmissibleConnected_iff_degree, isAdmissibleTree_iff_degree]
  exact ⟨fun ⟨hle, hconn, hdeg⟩ ↦ ⟨hle, isTree_of_connected_of_isArborescent hconn
      (by simpa only [isArborescent_iff, hdeg] using harb), hdeg⟩,
    fun ⟨hle, htree, hdeg⟩ ↦ ⟨hle, htree.connected, hdeg⟩⟩

/-- When `d` is arborescent, optimality over connected subgraphs with degree sequence `d` coincides
with `IsOptimalTree`. -/
theorem isOptimalConnected_iff_isOptimalTree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : V → ℕ} (harb : IsArborescent d) (μ : V → V → ℝ) (H : SimpleGraph V) :
    IsOptimalConnected G d μ H ↔ IsOptimalTree G d μ H := by
  simp only [isOptimalConnected_iff, isOptimalTree_iff,
    isAdmissibleConnected_iff_isAdmissibleTree harb]

end AdmissibleConnected

/-! ### 2. Problem F2Q: Binary Distance-Based MIQCP Formulation -/

section ProblemF2QObj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Objective function of Problems **F2Q** and **F2L**:
`∑ i, ∑ j ≠ i, μ i j * (L - ∑ ℓ ∈ [1, L), w ℓ i j)`. -/
def f2qObj (μ : V → V → ℝ) (L : ℕ) (w : ℕ → V → V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * ((L : ℝ) - ∑ ℓ ∈ Finset.Ico 1 L, w ℓ i j)

theorem f2qObj_def (μ : V → V → ℝ) (L : ℕ) (w : ℕ → V → V → ℝ) :
    f2qObj μ L w =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * ((L : ℝ) - ∑ ℓ ∈ Finset.Ico 1 L, w ℓ i j) :=
  rfl

/-- For any connected graph `H` of diameter at most `L`, the **F2Q** objective at
`distIndicator H` equals `commCost μ H`. -/
theorem f2qObj_distIndicator_eq_commCost (μ : V → V → ℝ) {H : SimpleGraph V} (hconn : H.Connected)
    {L : ℕ} (hdiam : ∀ i j, H.dist i j ≤ L) :
    f2qObj μ L (distIndicator H) = commCost μ H :=
  (commCost_eq_binary_form μ hconn fun i j _ ↦ hdiam i j).symm

private lemma exists_optimalConnected_of_exists {G : SimpleGraph V} {d : V → ℕ}
    (μ : V → V → ℝ) (hex : ∃ H, IsAdmissibleConnected G d H) :
    ∃ H, IsOptimalConnected G d μ H := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter (IsAdmissibleConnected G d)
  obtain ⟨H₀, hH₀⟩ := hex
  obtain ⟨H, hH_mem, hH_min⟩ := S.exists_min_image (commCost μ)
    ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩⟩
  exact ⟨H, (Finset.mem_filter.mp hH_mem).2,
    fun H' hH' ↦ hH_min H' (Finset.mem_filter.mpr ⟨Finset.mem_univ H', hH'⟩)⟩

end ProblemF2QObj

section ProblemF2Q

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)

/-- Feasible set of Problem **F2Q** with continuous relaxed distance variables `w ℓ i j ∈ [0, 1]`
and binary symmetric edge variables `x i j ∈ {0, 1}`. -/
def IsF2QRelaxedFeasible (x : V → V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = w ℓ j i) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → 0 ≤ w ℓ i j ∧ w ℓ i j ≤ 1) ∧
  (∀ i j, G.Adj i j → w 1 i j = x i j) ∧
  (∀ i j, i < j → ¬G.Adj i j → w 1 i j = 0) ∧
  (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → G.Adj i j →
    w ℓ i j ≤ x i j + ∑ k ∈ (G.neighborFinset i).erase j, x i k * w (ℓ - 1) k j) ∧
  (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ¬G.Adj i j →
    w ℓ i j ≤ ∑ k ∈ (G.neighborFinset i).erase j, x i k * w (ℓ - 1) k j) ∧
  (∀ i j, i < j → w L i j = 1)

theorem isF2QRelaxedFeasible_def (x : V → V → ℝ) (w : ℕ → V → V → ℝ) :
    IsF2QRelaxedFeasible G d L x w =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = w ℓ j i) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → 0 ≤ w ℓ i j ∧ w ℓ i j ≤ 1) ∧
      (∀ i j, G.Adj i j → w 1 i j = x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → w 1 i j = 0) ∧
      (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → G.Adj i j →
        w ℓ i j ≤ x i j + ∑ k ∈ (G.neighborFinset i).erase j, x i k * w (ℓ - 1) k j) ∧
      (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ¬G.Adj i j →
        w ℓ i j ≤ ∑ k ∈ (G.neighborFinset i).erase j, x i k * w (ℓ - 1) k j) ∧
      (∀ i j, i < j → w L i j = 1)) := rfl

/-- Binary feasible set of Problem **F2Q**: relaxed feasibility together with `w ℓ i j ∈ {0, 1}`. -/
def IsF2QBinaryFeasible (x : V → V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  IsF2QRelaxedFeasible G d L x w ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = 0 ∨ w ℓ i j = 1

theorem isF2QBinaryFeasible_def (x : V → V → ℝ) (w : ℕ → V → V → ℝ) :
    IsF2QBinaryFeasible G d L x w =
      (IsF2QRelaxedFeasible G d L x w ∧
        ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = 0 ∨ w ℓ i j = 1) := rfl

/-- Optimality predicate for relaxed **F2Q**. -/
def IsF2QRelaxedOptimal (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  IsF2QRelaxedFeasible G d L x w ∧
    ∀ x' w', IsF2QRelaxedFeasible G d L x' w' → f2qObj μ L w ≤ f2qObj μ L w'

theorem isF2QRelaxedOptimal_def (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ) :
    IsF2QRelaxedOptimal G d L μ x w =
      (IsF2QRelaxedFeasible G d L x w ∧
        ∀ x' w', IsF2QRelaxedFeasible G d L x' w' → f2qObj μ L w ≤ f2qObj μ L w') := rfl

/-- Optimality predicate for binary **F2Q**. -/
def IsF2QBinaryOptimal (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  IsF2QBinaryFeasible G d L x w ∧
    ∀ x' w', IsF2QBinaryFeasible G d L x' w' → f2qObj μ L w ≤ f2qObj μ L w'

theorem isF2QBinaryOptimal_def (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ) :
    IsF2QBinaryOptimal G d L μ x w =
      (IsF2QBinaryFeasible G d L x w ∧
        ∀ x' w', IsF2QBinaryFeasible G d L x' w' → f2qObj μ L w ≤ f2qObj μ L w') := rfl

end ProblemF2Q

section F2QTheory

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {L : ℕ} {μ : V → V → ℝ}
  {x : V → V → ℝ} {w : ℕ → V → V → ℝ}

/-- Every binary feasible solution of **F2Q** is relaxed feasible. -/
theorem IsF2QBinaryFeasible.toRelaxed (h : IsF2QBinaryFeasible G d L x w) :
    IsF2QRelaxedFeasible G d L x w := h.1

/-- Symmetry of edge variables extracted from `IsF2QRelaxedFeasible`. -/
theorem IsF2QRelaxedFeasible.hx_symm (h : IsF2QRelaxedFeasible G d L x w) :
    ∀ i j, G.Adj i j → x i j = x j i := fun i j hij ↦ (h.1 i j hij).1

/-- Subgraph `H = graphOfBin G x` induced by a relaxed feasible solution of **F2Q**. -/
def IsF2QRelaxedFeasible.graph (h : IsF2QRelaxedFeasible G d L x w) : SimpleGraph V :=
  graphOfBin G x h.hx_symm

theorem IsF2QRelaxedFeasible.graph_def (h : IsF2QRelaxedFeasible G d L x w) :
    h.graph = graphOfBin G x h.hx_symm := rfl

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hpos : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra! hall; linarith [Finset.sum_nonpos fun a ha ↦ hall a ha]

private lemma dist_le_succ_of_adj_of_reachable {W : Type*} {H : SimpleGraph W} {i k j : W}
    (hadj : H.Adj i k) (hreach : H.Reachable k j) : H.dist i j ≤ H.dist k j + 1 := by
  obtain ⟨p, -, hlen⟩ := hreach.exists_path_of_dist
  exact (H.dist_le (Walk.cons hadj p)).trans (by rw [Walk.length_cons, hlen])

/-- In any relaxed feasible solution `(x, w)` of **F2Q**, `0 < w ℓ i j` implies that `i` and `j`
are reachable in `h.graph` at graph distance at most `ℓ`. -/
theorem IsF2QRelaxedFeasible.dist_le_of_pos (h : IsF2QRelaxedFeasible G d L x w) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → 0 < w ℓ i j →
      h.graph.Reachable i j ∧ h.graph.dist i j ≤ ℓ := by
  let H : SimpleGraph V := h.graph
  obtain ⟨hx_bin, -, hw_symm, -, hw1_adj, hw1_not, hw_rec_adj, hw_rec_not, -⟩ := id h
  intro ℓ; induction ℓ with
  | zero => intro h1; omega
  | succ m ih =>
    intro h1 hmL
    suffices hlt : ∀ i j, i < j → 0 < w (m + 1) i j →
        H.Reachable i j ∧ H.dist i j ≤ m + 1 by
      intro i j hij hpos
      rcases lt_or_gt_of_ne hij with h_ij | h_ji
      · exact hlt i j h_ij hpos
      · obtain ⟨hr, hd⟩ := hlt j i h_ji (by rwa [← hw_symm (m + 1) h1 hmL i j hij])
        exact ⟨hr.symm, by rwa [H.dist_comm]⟩
    intro i j hij hpos
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · by_cases hadj : G.Adj i j
      · have hw1 := hw1_adj i j hadj
        have hadjH : H.Adj i j := ⟨hadj, (hx_bin i j hadj).2.elim (fun h0 ↦ by linarith) id⟩
        exact ⟨hadjH.reachable, by rw [H.dist_eq_one_iff_adj.mpr hadjH]⟩
      · linarith [hw1_not i j hij hadj]
    · have hstep : 0 < ∑ k ∈ (G.neighborFinset i).erase j, x i k * w m k j →
          H.Reachable i j ∧ H.dist i j ≤ m + 1 := fun hsum_pos ↦ by
        obtain ⟨k, hk, hmul_pos⟩ := exists_pos_of_sum_pos hsum_pos
        have ⟨hkj, hkg⟩ := Finset.mem_erase.mp hk
        have hadj_ik := (G.mem_neighborFinset i k).mp hkg
        have hx1 : x i k = 1 :=
          (hx_bin i k hadj_ik).2.elim (fun h0 ↦ by rw [h0, zero_mul] at hmul_pos; linarith) id
        obtain ⟨hr, hd⟩ := ih (by omega) (by omega) k j hkj (by rwa [hx1, one_mul] at hmul_pos)
        have hadjH : H.Adj i k := ⟨hadj_ik, hx1⟩
        exact ⟨hadjH.reachable.trans hr,
          (dist_le_succ_of_adj_of_reachable hadjH hr).trans (Nat.succ_le_succ hd)⟩
      by_cases hadj : G.Adj i j
      · have hrec := hw_rec_adj (m + 1) (by omega) hmL i j hij hadj
        simp only [Nat.add_sub_cancel] at hrec
        rcases (hx_bin i j hadj).2 with h0 | h1'
        · exact hstep (by linarith)
        · have hadjH : H.Adj i j := ⟨hadj, h1'⟩
          exact ⟨hadjH.reachable, by rw [H.dist_eq_one_iff_adj.mpr hadjH]; omega⟩
      · have hrec := hw_rec_not (m + 1) (by omega) hmL i j hij hadj
        simp only [Nat.add_sub_cancel] at hrec
        exact hstep (by linarith)

/-- Every relaxed feasible solution of **F2Q** with `1 ≤ L` on a nonempty vertex set induces a
connected graph of diameter at most `L`. -/
theorem IsF2QRelaxedFeasible.connected_and_dist_le [Nonempty V] (hL : 1 ≤ L)
    (h : IsF2QRelaxedFeasible G d L x w) : h.graph.Connected ∧ ∀ i j, h.graph.dist i j ≤ L := by
  have hpair : ∀ i j, h.graph.Reachable i j ∧ h.graph.dist i j ≤ L := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact ⟨Reachable.refl _, by rw [h.graph.dist_self]; omega⟩
    · have hwL_eq : w L i j = 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact h.2.2.2.2.2.2.2.2 i j hlt
        · rw [h.2.2.1 L hL le_rfl i j hij]; exact h.2.2.2.2.2.2.2.2 j i hgt
      exact h.dist_le_of_pos L hL le_rfl i j hij (by linarith)
  exact ⟨⟨fun i j ↦ (hpair i j).1⟩, fun i j ↦ (hpair i j).2⟩

/-- Every relaxed feasible solution of **F2Q** with `1 ≤ L` induces a connected subgraph. -/
theorem IsF2QRelaxedFeasible.connected [Nonempty V] (hL : 1 ≤ L)
    (h : IsF2QRelaxedFeasible G d L x w) : h.graph.Connected := (h.connected_and_dist_le hL).1

/-- Every relaxed feasible solution of **F2Q** with `1 ≤ L` induces an admissible connected
spanning subgraph of `G` with degree sequence `d`. -/
theorem IsF2QRelaxedFeasible.isAdmissibleConnected [Nonempty V] (hL : 1 ≤ L)
    (h : IsF2QRelaxedFeasible G d L x w) : IsAdmissibleConnected G d h.graph := by
  refine ⟨graphOfBin_le G x h.hx_symm, h.connected hL, fun i ↦ ?_⟩
  have hreal : ((h.graph.neighborSet i).ncard : ℝ) = (d i : ℝ) := by
    rw [h.graph_def, ncard_neighborSet_graphOfBin_eq_sum G x h.hx_symm
      (fun u v huv ↦ (h.1 u v huv).2), h.2.1 i]
  exact_mod_cast hreal

/-- When `d` is arborescent, every relaxed feasible solution of **F2Q** with `1 ≤ L` induces an
admissible spanning tree of `G`. -/
theorem IsF2QRelaxedFeasible.isAdmissibleTree [Nonempty V] (hL : 1 ≤ L) (harb : IsArborescent d)
    (h : IsF2QRelaxedFeasible G d L x w) : IsAdmissibleTree G d h.graph :=
  (isAdmissibleConnected_iff_isAdmissibleTree harb h.graph).mp (h.isAdmissibleConnected hL)

private lemma distIndicator_rec_le_sum {H : SimpleGraph V} [DecidableRel H.Adj]
    (hle : H ≤ G) (hconn : H.Connected) {ℓ : ℕ} {i j : V} (hij : i ≠ j) (hnotH : ¬H.Adj i j) :
    distIndicator H ℓ i j ≤
      ∑ k ∈ (G.neighborFinset i).erase j, edgeInd H i k * distIndicator H (ℓ - 1) k j := by
  have hnonneg : ∀ k ∈ (G.neighborFinset i).erase j,
      0 ≤ edgeInd H i k * distIndicator H (ℓ - 1) k j := fun k _ ↦ mul_nonneg
    (by rcases edgeInd_eq_zero_or_one H i k with h0 | h1 <;> linarith)
    (by rcases distIndicator_eq_zero_or_one H (ℓ - 1) k j with h0 | h1 <;> linarith)
  by_cases hd : H.dist i j ≤ ℓ
  · rw [distIndicator_of_le hd]
    obtain ⟨p, -, hlen⟩ := hconn.exists_path_of_dist i j
    have hp_nil : ¬p.Nil := Walk.not_nil_of_ne hij
    have hadj_ik : H.Adj i p.snd := p.adj_snd hp_nil
    have hk_mem : p.snd ∈ (G.neighborFinset i).erase j := Finset.mem_erase.mpr
      ⟨fun h_eq ↦ hnotH (h_eq ▸ hadj_ik), (G.mem_neighborFinset i p.snd).mpr (hle hadj_ik)⟩
    have hdist_kj : H.dist p.snd j ≤ ℓ - 1 := by
      have htail := p.length_tail_add_one hp_nil; have hle_tail := H.dist_le p.tail; omega
    have h1 : (1 : ℝ) ≤ edgeInd H i p.snd * distIndicator H (ℓ - 1) p.snd j := by
      rw [edgeInd_of_adj hadj_ik, distIndicator_of_le hdist_kj, one_mul]
    exact h1.trans (Finset.single_le_sum hnonneg hk_mem)
  · rw [distIndicator_of_gt (lt_of_not_ge hd)]; exact Finset.sum_nonneg hnonneg

/-- Any admissible connected spanning subgraph `H` of diameter at most `L` yields a binary feasible
solution `(edgeInd H, distIndicator H)` of **F2Q**. -/
theorem isF2QBinaryFeasible_of_connected {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : IsAdmissibleConnected G d H) (hdiam : ∀ i j, H.dist i j ≤ L) :
    IsF2QBinaryFeasible G d L (edgeInd H) (distIndicator H) := by
  obtain ⟨hle, hconn, hdeg⟩ := (isAdmissibleConnected_iff_degree G d H).mp hH
  have hw1_not : ∀ i j, i ≠ j → ¬H.Adj i j → distIndicator H 1 i j = 0 := fun i j hij hnotH ↦ by
    have hpos := hconn.pos_dist_of_ne hij
    have hne1 : H.dist i j ≠ 1 := mt H.dist_eq_one_iff_adj.mp hnotH
    exact distIndicator_of_gt (by omega)
  refine ⟨⟨fun i j _ ↦ ⟨edgeInd_symm H i j, edgeInd_eq_zero_or_one H i j⟩,
    fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i],
    fun ℓ _ _ i j _ ↦ distIndicator_comm H ℓ i j,
    fun ℓ _ _ i j _ ↦ by
      rcases distIndicator_eq_zero_or_one H ℓ i j with h0 | h1 <;> constructor <;> linarith,
    fun i j hadj ↦ by
      by_cases hadjH : H.Adj i j
      · rw [edgeInd_of_adj hadjH, distIndicator_of_le (by rw [H.dist_eq_one_iff_adj.mpr hadjH])]
      · rw [edgeInd_of_not_adj hadjH, hw1_not i j (G.ne_of_adj hadj) hadjH],
    fun i j hij hnotG ↦ hw1_not i j (ne_of_lt hij) (fun h' ↦ hnotG (hle h')),
    fun ℓ _ _ i j hij _ ↦ by
      by_cases hadjH : H.Adj i j
      · have hsum_nonneg : 0 ≤ ∑ k ∈ (G.neighborFinset i).erase j,
            edgeInd H i k * distIndicator H (ℓ - 1) k j :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg
            (by rcases edgeInd_eq_zero_or_one H i k with h0 | h1 <;> linarith)
            (by rcases distIndicator_eq_zero_or_one H (ℓ - 1) k j with h0 | h1 <;> linarith)
        have hle1 : distIndicator H ℓ i j ≤ 1 := by
          rcases distIndicator_eq_zero_or_one H ℓ i j with h0 | h1 <;> linarith
        rw [edgeInd_of_adj hadjH]; linarith
      · rw [edgeInd_of_not_adj hadjH, zero_add]
        exact distIndicator_rec_le_sum hle hconn (ne_of_lt hij) hadjH,
    fun ℓ _ _ i j hij hnotG ↦
      distIndicator_rec_le_sum hle hconn (ne_of_lt hij) (fun h' ↦ hnotG (hle h')),
    fun i j _ ↦ distIndicator_of_le (hdiam i j)⟩,
    fun ℓ _ _ i j _ ↦ distIndicator_eq_zero_or_one H ℓ i j⟩

/-- Every relaxed feasible solution `(x, w)` of **F2Q** is dominated entrywise by the canonical
distance indicator `distIndicator h.graph`. -/
theorem IsF2QRelaxedFeasible.le_distIndicator (h : IsF2QRelaxedFeasible G d L x w)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ L) {i j : V} (hij : i ≠ j) :
    w ℓ i j ≤ distIndicator h.graph ℓ i j := by
  by_cases hpos : 0 < w ℓ i j
  · rw [distIndicator_of_le (h.dist_le_of_pos ℓ h1 hL i j hij hpos).2]
    exact (h.2.2.2.1 ℓ h1 hL i j hij).2
  · rw [le_antisymm (not_lt.mp hpos) (h.2.2.2.1 ℓ h1 hL i j hij).1]
    rcases distIndicator_eq_zero_or_one h.graph ℓ i j with h0 | h1' <;> linarith

/-- Under nonnegative off-diagonal weights `μ`, the **F2Q** objective of any relaxed feasible
solution `(x, w)` upper-bounds the true communication cost `commCost μ h.graph`. -/
theorem IsF2QRelaxedFeasible.commCost_le_f2qObj [Nonempty V] (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hL : 1 ≤ L) (h : IsF2QRelaxedFeasible G d L x w) :
    commCost μ h.graph ≤ f2qObj μ L w := by
  obtain ⟨hconn, hdiam⟩ := h.connected_and_dist_le hL
  rw [← f2qObj_distIndicator_eq_commCost μ hconn hdiam, f2qObj_def, f2qObj_def]
  refine sum_mul_mono_dist hμ fun i j hij ↦ sub_le_sub_left (Finset.sum_le_sum fun ℓ hℓ ↦ ?_) _
  rw [Finset.mem_Ico] at hℓ
  exact h.le_distIndicator hℓ.1 (le_of_lt hℓ.2) hij

/-- Connected-subgraph existential validity of **F2Q** (Conclusion, bullet 1): when an admissible
connected spanning subgraph exists and all admissible connected subgraphs have diameter at most
`L`, there exists a binary (and relaxed) optimal solution `(x*, w*)` of **F2Q** whose induced
graph is optimal and whose objective equals `commCost μ`. -/
theorem f2q_connected_exists [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hex : ∃ H, IsAdmissibleConnected G d H) :
    ∃ x w, ∃ hopt : IsF2QRelaxedOptimal G d L μ x w, IsF2QBinaryOptimal G d L μ x w ∧
      IsOptimalConnected G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph := by
  classical
  obtain ⟨H, hH_adm, hH_min⟩ := exists_optimalConnected_of_exists μ hex
  have hfeasB := isF2QBinaryFeasible_of_connected hH_adm (hdiam H hH_adm)
  have hobj := f2qObj_distIndicator_eq_commCost μ hH_adm.2.1 (hdiam H hH_adm)
  have hoptR : IsF2QRelaxedOptimal G d L μ (edgeInd H) (distIndicator H) :=
    ⟨hfeasB.toRelaxed, fun x' w' h' ↦ hobj.symm ▸
      (hH_min h'.graph (h'.isAdmissibleConnected hL)).trans (h'.commCost_le_f2qObj hμ hL)⟩
  have hgraph : hoptR.1.graph = H := graphOfBin_edgeInd hH_adm.1 hoptR.1.hx_symm
  exact ⟨edgeInd H, distIndicator H, hoptR, ⟨hfeasB, fun x' w' h' ↦ hoptR.2 x' w' h'.toRelaxed⟩,
    hgraph.symm ▸ ⟨hH_adm, hH_min⟩, by rw [hgraph, hobj]⟩

/-- Connected-subgraph universal validity of relaxed **F2Q**: every relaxed optimal solution
`(x*, w*)` induces an optimal connected spanning subgraph `hopt.1.graph` with exact objective
`f2qObj μ L w* = commCost μ hopt.1.graph`. -/
theorem f2q_connected_forall [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hopt : IsF2QRelaxedOptimal G d L μ x w) :
    IsOptimalConnected G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph := by
  classical
  have hH_adm := hopt.1.isAdmissibleConnected hL
  have heq : f2qObj μ L w = commCost μ hopt.1.graph := le_antisymm
    ((hopt.2 _ _ (isF2QBinaryFeasible_of_connected hH_adm (hdiam _ hH_adm)).toRelaxed).trans_eq
      (f2qObj_distIndicator_eq_commCost μ hH_adm.2.1 (hdiam _ hH_adm)))
    (hopt.1.commCost_le_f2qObj hμ hL)
  refine ⟨⟨hH_adm, fun H' hH' ↦ ?_⟩, heq⟩
  rw [← heq, ← f2qObj_distIndicator_eq_commCost μ hH'.2.1 (hdiam H' hH')]
  exact hopt.2 _ _ (isF2QBinaryFeasible_of_connected hH' (hdiam H' hH')).toRelaxed

/-- Connected-subgraph universal validity of binary **F2Q**: every binary optimal solution
`(x*, w*)` induces an optimal connected spanning subgraph with exact objective value. -/
theorem f2q_binary_connected_forall [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hopt : IsF2QBinaryOptimal G d L μ x w) :
    IsOptimalConnected G d μ hopt.1.toRelaxed.graph ∧
      f2qObj μ L w = commCost μ hopt.1.toRelaxed.graph := by
  classical
  have hH_adm := hopt.1.toRelaxed.isAdmissibleConnected hL
  have heq : f2qObj μ L w = commCost μ hopt.1.toRelaxed.graph := le_antisymm
    ((hopt.2 _ _ (isF2QBinaryFeasible_of_connected hH_adm (hdiam _ hH_adm))).trans_eq
      (f2qObj_distIndicator_eq_commCost μ hH_adm.2.1 (hdiam _ hH_adm)))
    (hopt.1.toRelaxed.commCost_le_f2qObj hμ hL)
  refine ⟨⟨hH_adm, fun H' hH' ↦ ?_⟩, heq⟩
  rw [← heq, ← f2qObj_distIndicator_eq_commCost μ hH'.2.1 (hdiam H' hH')]
  exact hopt.2 _ _ (isF2QBinaryFeasible_of_connected hH' (hdiam H' hH'))

/-- Existential validity of **F2Q**: under an arborescent degree sequence `d` admitting a spanning
tree in `G` and a diameter upper bound `L ≥ 1` (e.g. `L = maxDiameter d`), there exists an optimal
solution `(x*, w*)` of relaxed (and binary) **F2Q** defining an optimal spanning tree
`T* = hopt.1.graph` with exact objective value `f2qObj μ L w* = commCost μ T*`. -/
theorem prop_validity_F2Q_exists [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hex : ∃ T, IsAdmissibleTree G d T) :
    ∃ x w, ∃ hopt : IsF2QRelaxedOptimal G d L μ x w, IsF2QBinaryOptimal G d L μ x w ∧
      IsOptimalTree G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph := by
  obtain ⟨x, w, hopt, hoptB, hoptC, hobj⟩ := f2q_connected_exists hL hμ
    (fun H hH ↦ hdiam H ((isAdmissibleConnected_iff_isAdmissibleTree harb H).mp hH))
    (hex.imp fun T hT ↦ (isAdmissibleConnected_iff_isAdmissibleTree harb T).mpr hT)
  exact ⟨x, w, hopt, hoptB, (isOptimalConnected_iff_isOptimalTree harb μ _).mp hoptC, hobj⟩

/-- Universal validity of relaxed **F2Q**: every relaxed optimal solution `(x*, w*)` of **F2Q**
under an arborescent degree sequence `d` defines an optimal spanning tree `hopt.1.graph` with
`f2qObj μ L w* = commCost μ hopt.1.graph`. -/
theorem prop_validity_F2Q_forall [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hopt : IsF2QRelaxedOptimal G d L μ x w) :
    IsOptimalTree G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph :=
  let ⟨hoptC, hobj⟩ := f2q_connected_forall hL hμ
    (fun H hH ↦ hdiam H ((isAdmissibleConnected_iff_isAdmissibleTree harb H).mp hH)) hopt
  ⟨(isOptimalConnected_iff_isOptimalTree harb μ _).mp hoptC, hobj⟩

/-- Universal validity of binary **F2Q**: every binary optimal solution `(x*, w*)` of **F2Q**
under an arborescent degree sequence `d` defines an optimal spanning tree with exact objective
value. -/
theorem prop_validity_F2Q_binary_forall [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hopt : IsF2QBinaryOptimal G d L μ x w) :
    IsOptimalTree G d μ hopt.1.toRelaxed.graph ∧
      f2qObj μ L w = commCost μ hopt.1.toRelaxed.graph :=
  let ⟨hoptC, hobj⟩ := f2q_binary_connected_forall hL hμ
    (fun H hH ↦ hdiam H ((isAdmissibleConnected_iff_isAdmissibleTree harb H).mp hH)) hopt
  ⟨(isOptimalConnected_iff_isOptimalTree harb μ _).mp hoptC, hobj⟩

end F2QTheory

/-! ### 3. Problem F2L: Linearized Binary Distance-Based MILP Formulation -/

section ProblemF2L

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℕ) (L : ℕ)

/-- Feasible set of Problem **F2L** with relaxed continuous distance and linearization variables
`w ℓ i j ∈ [0, 1]`, `y ℓ i k j ∈ [0, 1]`. -/
def IsF2LRelaxedFeasible (x : V → V → ℝ) (w : ℕ → V → V → ℝ) (y : ℕ → V → V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
  (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = w ℓ j i) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → 0 ≤ w ℓ i j ∧ w ℓ i j ≤ 1) ∧
  (∀ i j, G.Adj i j → w 1 i j = x i j) ∧
  (∀ i j, i < j → ¬G.Adj i j → w 1 i j = 0) ∧
  (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → G.Adj i j →
    w ℓ i j ≤ x i j + ∑ k ∈ (G.neighborFinset i).erase j, y ℓ i k j) ∧
  (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ¬G.Adj i j →
    w ℓ i j ≤ ∑ k ∈ (G.neighborFinset i).erase j, y ℓ i k j) ∧
  (∀ i j, i < j → w L i j = 1) ∧
  (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ∀ k, G.Adj i k → k ≠ j →
    0 ≤ y ℓ i k j ∧ y ℓ i k j ≤ x i k ∧ y ℓ i k j ≤ w (ℓ - 1) k j)

theorem isF2LRelaxedFeasible_def (x : V → V → ℝ) (w : ℕ → V → V → ℝ) (y : ℕ → V → V → V → ℝ) :
    IsF2LRelaxedFeasible G d L x w y =
      ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = w ℓ j i) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → 0 ≤ w ℓ i j ∧ w ℓ i j ≤ 1) ∧
      (∀ i j, G.Adj i j → w 1 i j = x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → w 1 i j = 0) ∧
      (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → G.Adj i j →
        w ℓ i j ≤ x i j + ∑ k ∈ (G.neighborFinset i).erase j, y ℓ i k j) ∧
      (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ¬G.Adj i j →
        w ℓ i j ≤ ∑ k ∈ (G.neighborFinset i).erase j, y ℓ i k j) ∧
      (∀ i j, i < j → w L i j = 1) ∧
      (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ∀ k, G.Adj i k → k ≠ j →
        0 ≤ y ℓ i k j ∧ y ℓ i k j ≤ x i k ∧ y ℓ i k j ≤ w (ℓ - 1) k j)) := rfl

/-- Binary feasible set of Problem **F2L**: relaxed feasibility together with `w ℓ i j ∈ {0, 1}`
and `y ℓ i k j ∈ {0, 1}`. -/
def IsF2LBinaryFeasible (x : V → V → ℝ) (w : ℕ → V → V → ℝ) (y : ℕ → V → V → V → ℝ) : Prop :=
  IsF2LRelaxedFeasible G d L x w y ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = 0 ∨ w ℓ i j = 1) ∧
    (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ∀ k, G.Adj i k → k ≠ j →
      y ℓ i k j = 0 ∨ y ℓ i k j = 1)

theorem isF2LBinaryFeasible_def (x : V → V → ℝ) (w : ℕ → V → V → ℝ) (y : ℕ → V → V → V → ℝ) :
    IsF2LBinaryFeasible G d L x w y =
      (IsF2LRelaxedFeasible G d L x w y ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ∀ i j, i ≠ j → w ℓ i j = 0 ∨ w ℓ i j = 1) ∧
        (∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j → ∀ k, G.Adj i k → k ≠ j →
          y ℓ i k j = 0 ∨ y ℓ i k j = 1)) := rfl

/-- Optimality predicate for relaxed **F2L**. -/
def IsF2LRelaxedOptimal (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ)
    (y : ℕ → V → V → V → ℝ) : Prop :=
  IsF2LRelaxedFeasible G d L x w y ∧
    ∀ x' w' y', IsF2LRelaxedFeasible G d L x' w' y' → f2qObj μ L w ≤ f2qObj μ L w'

theorem isF2LRelaxedOptimal_def (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ)
    (y : ℕ → V → V → V → ℝ) :
    IsF2LRelaxedOptimal G d L μ x w y =
      (IsF2LRelaxedFeasible G d L x w y ∧
        ∀ x' w' y', IsF2LRelaxedFeasible G d L x' w' y' → f2qObj μ L w ≤ f2qObj μ L w') := rfl

/-- Optimality predicate for binary **F2L**. -/
def IsF2LBinaryOptimal (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ)
    (y : ℕ → V → V → V → ℝ) : Prop :=
  IsF2LBinaryFeasible G d L x w y ∧
    ∀ x' w' y', IsF2LBinaryFeasible G d L x' w' y' → f2qObj μ L w ≤ f2qObj μ L w'

theorem isF2LBinaryOptimal_def (μ : V → V → ℝ) (x : V → V → ℝ) (w : ℕ → V → V → ℝ)
    (y : ℕ → V → V → V → ℝ) :
    IsF2LBinaryOptimal G d L μ x w y =
      (IsF2LBinaryFeasible G d L x w y ∧
        ∀ x' w' y', IsF2LBinaryFeasible G d L x' w' y' → f2qObj μ L w ≤ f2qObj μ L w') := rfl

end ProblemF2L

section F2LTheory

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {L : ℕ} {μ : V → V → ℝ}
  {x : V → V → ℝ} {w : ℕ → V → V → ℝ} {y : ℕ → V → V → V → ℝ}

/-- Every binary feasible solution of **F2L** is relaxed feasible. -/
theorem IsF2LBinaryFeasible.toRelaxed (h : IsF2LBinaryFeasible G d L x w y) :
    IsF2LRelaxedFeasible G d L x w y := h.1

/-- Symmetry of edge variables extracted from `IsF2LRelaxedFeasible`. -/
theorem IsF2LRelaxedFeasible.hx_symm (h : IsF2LRelaxedFeasible G d L x w y) :
    ∀ i j, G.Adj i j → x i j = x j i := fun i j hij ↦ (h.1 i j hij).1

/-- Subgraph `H = graphOfBin G x` induced by a relaxed feasible solution of **F2L**. -/
def IsF2LRelaxedFeasible.graph (h : IsF2LRelaxedFeasible G d L x w y) : SimpleGraph V :=
  graphOfBin G x h.hx_symm

theorem IsF2LRelaxedFeasible.graph_def (h : IsF2LRelaxedFeasible G d L x w y) :
    h.graph = graphOfBin G x h.hx_symm := rfl

private lemma le_mul_of_bin_bounds {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hca : c ≤ a) (hcb : c ≤ b) :
    c ≤ a * b := by rcases ha with rfl | rfl <;> linarith

/-- Projection of a relaxed feasible solution of **F2L** onto `(x, w)` is relaxed feasible for
**F2Q**. -/
theorem IsF2LRelaxedFeasible.toF2Q (h : IsF2LRelaxedFeasible G d L x w y) :
    IsF2QRelaxedFeasible G d L x w := by
  obtain ⟨hx_bin, hx_deg, hw_symm, hw_bnd, hw1_adj, hw1_not, hw_ra, hw_rn, hwL, hy_bnd⟩ := h
  have hsum : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → ∀ i j, i < j →
      ∑ k ∈ (G.neighborFinset i).erase j, y ℓ i k j ≤
        ∑ k ∈ (G.neighborFinset i).erase j, x i k * w (ℓ - 1) k j := fun ℓ h2 hℓL i j hij ↦
    Finset.sum_le_sum fun k hk ↦ by
      have ⟨hkj, hkg⟩ := Finset.mem_erase.mp hk
      have hadj_ik := (G.mem_neighborFinset i k).mp hkg
      have hy := hy_bnd ℓ h2 hℓL i j hij k hadj_ik hkj
      exact le_mul_of_bin_bounds (hx_bin i k hadj_ik).2 hy.2.1 hy.2.2
  exact ⟨hx_bin, hx_deg, hw_symm, hw_bnd, hw1_adj, hw1_not,
    fun ℓ h2 hℓL i j hij ha ↦ (hw_ra ℓ h2 hℓL i j hij ha).trans
      (add_le_add_right (hsum ℓ h2 hℓL i j hij) _),
    fun ℓ h2 hℓL i j hij hn ↦ (hw_rn ℓ h2 hℓL i j hij hn).trans (hsum ℓ h2 hℓL i j hij), hwL⟩

private lemma isF2LRelaxedFeasible_of_f2q (h : IsF2QRelaxedFeasible G d L x w) :
    IsF2LRelaxedFeasible G d L x w (fun ℓ i k j ↦ x i k * w (ℓ - 1) k j) := by
  obtain ⟨hx_bin, hx_deg, hw_symm, hw_bnd, hw1_adj, hw1_not, hw_ra, hw_rn, hwL⟩ := h
  refine ⟨hx_bin, hx_deg, hw_symm, hw_bnd, hw1_adj, hw1_not, hw_ra, hw_rn, hwL, ?_⟩
  intro ℓ h2 hℓL i j _ k hadj_ik hkj
  have hw := hw_bnd (ℓ - 1) (by omega) (by omega) k j hkj
  rcases (hx_bin i k hadj_ik).2 with h0 | h1
  · simp only [h0, zero_mul]; exact ⟨le_rfl, le_rfl, hw.1⟩
  · simp only [h1, one_mul]; exact ⟨hw.1, hw.2, le_rfl⟩

/-- Exact projection equivalence (relaxed): `(x, w)` is relaxed feasible for **F2Q** if and only
if there exists `y` making `(x, w, y)` relaxed feasible for **F2L**. -/
theorem isF2QRelaxedFeasible_iff_exists_f2l :
    IsF2QRelaxedFeasible G d L x w ↔ ∃ y, IsF2LRelaxedFeasible G d L x w y :=
  ⟨fun h ↦ ⟨_, isF2LRelaxedFeasible_of_f2q h⟩, fun ⟨_, hy⟩ ↦ hy.toF2Q⟩

/-- Exact projection equivalence (binary): `(x, w)` is binary feasible for **F2Q** if and only if
there exists `y` making `(x, w, y)` binary feasible for **F2L**. -/
theorem isF2QBinaryFeasible_iff_exists_f2l :
    IsF2QBinaryFeasible G d L x w ↔ ∃ y, IsF2LBinaryFeasible G d L x w y := by
  refine ⟨fun ⟨hR, hw_bin⟩ ↦ ⟨fun ℓ i k j ↦ x i k * w (ℓ - 1) k j,
    isF2LRelaxedFeasible_of_f2q hR, hw_bin, ?_⟩, fun ⟨_, hR, hw_bin, _⟩ ↦ ⟨hR.toF2Q, hw_bin⟩⟩
  intro ℓ h2 hℓL i j _ k hadj_ik hkj
  dsimp only
  rcases (hR.1 i k hadj_ik).2 with h0 | h1
  · left; rw [h0, zero_mul]
  · rw [h1, one_mul]; exact hw_bin (ℓ - 1) (by omega) (by omega) k j hkj

/-- Relaxed optimality of `(x, w, y)` in **F2L** is equivalent to **F2L** feasibility plus
relaxed optimality of `(x, w)` in **F2Q**. -/
theorem isF2LRelaxedOptimal_iff_f2q :
    IsF2LRelaxedOptimal G d L μ x w y ↔
      IsF2LRelaxedFeasible G d L x w y ∧ IsF2QRelaxedOptimal G d L μ x w :=
  ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, hf.toF2Q, fun x' w' h' ↦ by
      obtain ⟨y', hy'⟩ := isF2QRelaxedFeasible_iff_exists_f2l.mp h'; exact hm x' w' y' hy'⟩,
   fun ⟨hf, _, hm⟩ ↦ ⟨hf, fun x' w' _ hy' ↦ hm x' w' hy'.toF2Q⟩⟩

/-- Binary optimality of `(x, w, y)` in **F2L** is equivalent to binary **F2L** feasibility plus
binary optimality of `(x, w)` in **F2Q**. -/
theorem isF2LBinaryOptimal_iff_f2q :
    IsF2LBinaryOptimal G d L μ x w y ↔
      IsF2LBinaryFeasible G d L x w y ∧ IsF2QBinaryOptimal G d L μ x w :=
  ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, ⟨hf.1.toF2Q, hf.2.1⟩, fun x' w' h' ↦ by
      obtain ⟨y', hy'⟩ := isF2QBinaryFeasible_iff_exists_f2l.mp h'; exact hm x' w' y' hy'⟩,
   fun ⟨hf, _, hm⟩ ↦ ⟨hf, fun x' w' _ hy' ↦ hm x' w' ⟨hy'.1.toF2Q, hy'.2.1⟩⟩⟩

/-- Connected-subgraph existential validity of **F2L** (Conclusion, bullet 1). -/
theorem f2l_connected_exists [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hex : ∃ H, IsAdmissibleConnected G d H) :
    ∃ x w y, ∃ hopt : IsF2LRelaxedOptimal G d L μ x w y, IsF2LBinaryOptimal G d L μ x w y ∧
      IsOptimalConnected G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph := by
  obtain ⟨x, w, hoptQ, hoptQB, hoptC, hobj⟩ := f2q_connected_exists hL hμ hdiam hex
  obtain ⟨y, hyB⟩ := isF2QBinaryFeasible_iff_exists_f2l.mp hoptQB.1
  exact ⟨x, w, y, isF2LRelaxedOptimal_iff_f2q.mpr ⟨hyB.toRelaxed, hoptQ⟩,
    isF2LBinaryOptimal_iff_f2q.mpr ⟨hyB, hoptQB⟩, hoptC, hobj⟩

/-- Connected-subgraph universal validity of relaxed **F2L**. -/
theorem f2l_connected_forall [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hopt : IsF2LRelaxedOptimal G d L μ x w y) :
    IsOptimalConnected G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph :=
  f2q_connected_forall hL hμ hdiam (isF2LRelaxedOptimal_iff_f2q.mp hopt).2

/-- Connected-subgraph universal validity of binary **F2L**. -/
theorem f2l_binary_connected_forall [Nonempty V] (hL : 1 ≤ L) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ H, IsAdmissibleConnected G d H → ∀ i j, H.dist i j ≤ L)
    (hopt : IsF2LBinaryOptimal G d L μ x w y) :
    IsOptimalConnected G d μ hopt.1.toRelaxed.graph ∧
      f2qObj μ L w = commCost μ hopt.1.toRelaxed.graph :=
  f2q_binary_connected_forall hL hμ hdiam (isF2LBinaryOptimal_iff_f2q.mp hopt).2

/-- Existential validity of **F2L** for constrained spanning trees: under an arborescent degree
sequence `d` admitting a spanning tree in `G` and diameter bound `L ≥ 1`, there exists a binary
(and relaxed) optimal solution `(x*, w*, y*)` of **F2L** defining an optimal spanning tree with
exact objective value. -/
theorem f2l_validity_exists [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hex : ∃ T, IsAdmissibleTree G d T) :
    ∃ x w y, ∃ hopt : IsF2LRelaxedOptimal G d L μ x w y, IsF2LBinaryOptimal G d L μ x w y ∧
      IsOptimalTree G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph := by
  obtain ⟨x, w, y, hopt, hoptB, hoptC, hobj⟩ := f2l_connected_exists hL hμ
    (fun H hH ↦ hdiam H ((isAdmissibleConnected_iff_isAdmissibleTree harb H).mp hH))
    (hex.imp fun T hT ↦ (isAdmissibleConnected_iff_isAdmissibleTree harb T).mpr hT)
  exact ⟨x, w, y, hopt, hoptB, (isOptimalConnected_iff_isOptimalTree harb μ _).mp hoptC, hobj⟩

/-- Universal validity of relaxed **F2L** for constrained spanning trees. -/
theorem f2l_validity_forall [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hopt : IsF2LRelaxedOptimal G d L μ x w y) :
    IsOptimalTree G d μ hopt.1.graph ∧ f2qObj μ L w = commCost μ hopt.1.graph :=
  prop_validity_F2Q_forall harb hL hμ hdiam (isF2LRelaxedOptimal_iff_f2q.mp hopt).2

/-- Universal validity of binary **F2L** for constrained spanning trees. -/
theorem f2l_binary_validity_forall [Nonempty V] (harb : IsArborescent d) (hL : 1 ≤ L)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hdiam : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hopt : IsF2LBinaryOptimal G d L μ x w y) :
    IsOptimalTree G d μ hopt.1.toRelaxed.graph ∧
      f2qObj μ L w = commCost μ hopt.1.toRelaxed.graph :=
  prop_validity_F2Q_binary_forall harb hL hμ hdiam (isF2LBinaryOptimal_iff_f2q.mp hopt).2

end F2LTheory

/-! ### 4. Concrete Intended-Domain Witnesses on `Fin 4` -/

section ConcreteWitness

/-- Degree sequence `(1, 2, 2, 1)` on `Fin 4` (two leaves and two internal vertices). -/
def pathFourDeg : Fin 4 → ℕ := ![1, 2, 2, 1]

theorem pathFourDeg_def : pathFourDeg = ![1, 2, 2, 1] := rfl

/-- Symmetric nonnegative requirement weights on `Fin 4` strongly favoring edges `(0, 1)`, `(1, 2)`,
and `(2, 3)` while keeping non-adjacent weights positive. -/
def pathFourReq (i j : Fin 4) : ℝ :=
  if (pathGraph 4).Adj i j then 10 else if i = j then 0 else 1

theorem pathFourReq_def (i j : Fin 4) :
    pathFourReq i j = if (pathGraph 4).Adj i j then 10 else if i = j then 0 else 1 := rfl

private lemma pathFourDeg_isArborescent : IsArborescent pathFourDeg := by
  rw [isArborescent_iff]; decide

private lemma pathGraph_four_isAdmissibleTree : IsAdmissibleTree ⊤ pathFourDeg (pathGraph 4) := by
  rw [isAdmissibleTree_iff_degree]
  refine ⟨le_top, isTree_pathGraph_add_one 3, fun v ↦ ?_⟩
  rw [← (pathGraph 4).card_neighborFinset_eq_degree]; fin_cases v <;> decide

private lemma pathFourReq_nonneg : ∀ i j : Fin 4, i ≠ j → 0 ≤ pathFourReq i j := fun i j _ ↦ by
  rw [pathFourReq_def]; split_ifs <;> norm_num

private lemma dist_pathGraph_four_eq (i j : Fin 4) :
    (pathGraph 4).dist i j = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have htree := isTree_pathGraph_add_one 3
  have hpath : ∀ a b : Fin 4, a.1 ≤ b.1 → (pathGraph 4).dist a b = b.1 - a.1 := fun a b hab ↦ by
    have hge : b.1 - a.1 ≤ (pathGraph 4).dist a b := by
      obtain ⟨p, -, hlen⟩ := htree.connected.exists_path_of_dist a b; rw [← hlen]
      have hwalk : ∀ {u v : Fin 4} (q : (pathGraph 4).Walk u v), v.1 ≤ u.1 + q.length := by
        intro u v q; induction q with
        | nil => omega
        | @cons _ _ _ hadj _ ih => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega
      have := hwalk p; omega
    have hle : (pathGraph 4).dist a b ≤ b.1 - a.1 := by
      suffices ∀ k (u v : Fin 4), v.1 = u.1 + k → (pathGraph 4).dist u v ≤ k from
        this (b.1 - a.1) a b (by omega)
      intro k; induction k with
      | zero => intro u v h; cases Fin.ext (by omega : u.1 = v.1); simp
      | succ k ih =>
        intro u v h
        have hadj : (pathGraph 4).Adj u ⟨u.1 + 1, by omega⟩ := by rw [pathGraph_adj]; left; rfl
        have hwv := ih ⟨u.1 + 1, by omega⟩ v (by change v.1 = u.1 + 1 + k; omega)
        exact (dist_le_succ_of_adj_of_reachable hadj (htree.connected _ _)).trans (by omega)
    omega
  rcases le_total i.1 j.1 with hij | hji
  · rw [hpath i j hij]; omega
  · rw [(pathGraph 4).dist_comm, hpath j i hji]; omega

private lemma dist_ge_two_of_not_adj {W : Type*} {T : SimpleGraph W} (hconn : T.Connected)
    {u v : W} (hne : u ≠ v) (hnot : ¬T.Adj u v) : (2 : ℝ) ≤ (T.dist u v : ℝ) := by
  have hpos := hconn.pos_dist_of_ne hne
  have hne1 : T.dist u v ≠ 1 := mt T.dist_eq_one_iff_adj.mp hnot
  exact_mod_cast (by omega : 2 ≤ T.dist u v)

private lemma not_three_neighbors_of_deg_two {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    {u a b c : Fin 4} (hdeg : T.degree u = 2) (hcard3 : ({a, b, c} : Finset (Fin 4)).card = 3)
    (ha : T.Adj u a) (hb : T.Adj u b) (hc : T.Adj u c) : False := by
  have hle := Finset.card_le_card (s := ({a, b, c} : Finset (Fin 4))) (t := T.neighborFinset u)
    fun v hv ↦ by
      rw [T.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
  rw [T.card_neighborFinset_eq_degree, hdeg, hcard3] at hle; omega

/-- On `Fin 4` with degree sequence `(1, 2, 2, 1)` and weights `pathFourReq`, `pathGraph 4` is an
optimal spanning tree of `⊤` with communication cost `74`. -/
theorem pathGraph_four_isOptimalTree :
    IsOptimalTree (⊤ : SimpleGraph (Fin 4)) pathFourDeg pathFourReq (pathGraph 4) ∧
      commCost pathFourReq (pathGraph 4) = 74 := by
  classical
  have hcost_path : commCost pathFourReq (pathGraph 4) = 74 := by
    rw [commCost_eq_sum_univ]
    simp only [Fin.sum_univ_four, pathFourReq_def, dist_pathGraph_four_eq]; norm_num [pathGraph_adj]
  refine ⟨⟨pathGraph_four_isAdmissibleTree, fun T hT ↦ ?_⟩, hcost_path⟩
  rw [hcost_path]
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ pathFourDeg T).mp hT
  have hnot03 : ¬T.Adj 0 3 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  have h12 : T.Adj 1 2 := by
    have hleaf1 := hT.card_leaf_neighbors_le_one (by decide) (i := 1) (by decide)
    by_contra hnot
    have hcard := Finset.card_le_card (s := T.neighborFinset 1)
      (t := (T.neighborFinset 1).filter (fun j ↦ pathFourDeg j = 1)) fun j hj ↦
        Finset.mem_filter.mpr ⟨hj, by
          have hadj := (T.mem_neighborFinset 1 j).mp hj
          fin_cases j <;> first | rfl | exact absurd hadj (T.loopless.irrefl 1) |
            exact absurd hadj hnot⟩
    rw [T.card_neighborFinset_eq_degree, hdeg 1] at hcard; change 2 ≤ _ at hcard; omega
  have h0_nbr : T.Adj 0 1 ∨ T.Adj 0 2 := by
    obtain ⟨j, hadj, -⟩ := degree_eq_one_iff_existsUnique_adj.mp (hdeg 0)
    fin_cases j <;> first | exact Or.inl hadj | exact Or.inr hadj |
      exact absurd hadj (T.loopless.irrefl 0) | exact absurd hadj hnot03
  rcases h0_nbr with h01 | h02
  · have h23 : T.Adj 2 3 := by
      obtain ⟨j, hadj, -⟩ := degree_eq_one_iff_existsUnique_adj.mp (hdeg 3)
      fin_cases j <;> first | exact hadj.symm | exact absurd hadj.symm hnot03 |
        exact absurd hadj (T.loopless.irrefl 3) |
        exact absurd (not_three_neighbors_of_deg_two (hdeg 1) (by decide)
          h01.symm h12 hadj.symm) id
    have hle_path : pathGraph 4 ≤ T := fun u v huv ↦ by
      rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
          exact h23 | exact h23.symm | exact absurd huv (by decide)
    have hT_eq : T = pathGraph 4 := le_antisymm (fun u v huv ↦ by
      by_contra hnot
      have hlt := Finset.card_lt_card
        ⟨fun w hw ↦ (T.mem_neighborFinset u w).mpr
          (hle_path (((pathGraph 4).mem_neighborFinset u w).mp hw)),
         fun hsub ↦ hnot (((pathGraph 4).mem_neighborFinset u v).mp
          (hsub ((T.mem_neighborFinset u v).mpr huv)))⟩
      rw [(pathGraph 4).card_neighborFinset_eq_degree, T.card_neighborFinset_eq_degree, hdeg u,
        ((isAdmissibleTree_iff_degree ⊤ pathFourDeg _).mp
          pathGraph_four_isAdmissibleTree).2.2 u] at hlt
      omega) hle_path
    rw [hT_eq, hcost_path]
  · have h13 : T.Adj 1 3 := by
      obtain ⟨j, hadj, -⟩ := degree_eq_one_iff_existsUnique_adj.mp (hdeg 3)
      fin_cases j <;> first | exact hadj.symm | exact absurd hadj.symm hnot03 |
        exact absurd hadj (T.loopless.irrefl 3) |
        exact absurd (not_three_neighbors_of_deg_two (hdeg 2) (by decide)
          h02.symm h12.symm hadj.symm) id
    have hnot01 : ¬T.Adj 0 1 := fun h01 ↦ by
      obtain ⟨_, -, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp (hdeg 0)
      exact absurd ((hz 1 h01).trans (hz 2 h02).symm) (by decide)
    have hnot23 : ¬T.Adj 2 3 := fun h23 ↦ by
      obtain ⟨_, -, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp (hdeg 3)
      exact absurd ((hz 2 h23.symm).trans (hz 1 h13.symm).symm) (by decide)
    have h01 := dist_ge_two_of_not_adj htree.connected (by decide) hnot01
    have h23 := dist_ge_two_of_not_adj htree.connected (by decide) hnot23
    have h03 := dist_ge_two_of_not_adj htree.connected (by decide) hnot03
    have hpos : ∀ u v : Fin 4, u ≠ v → (1 : ℝ) ≤ (T.dist u v : ℝ) := fun u v huv ↦ by
      exact_mod_cast htree.connected.pos_dist_of_ne huv
    have h12' := hpos 1 2 (by decide); have h02' := hpos 0 2 (by decide)
    have h13' := hpos 1 3 (by decide)
    rw [commCost_eq_sum_univ]
    simp only [Fin.sum_univ_four, pathFourReq_def, T.dist_self, T.dist_comm (u := 1) (v := 0),
      T.dist_comm (u := 2) (v := 0), T.dist_comm (u := 3) (v := 0), T.dist_comm (u := 2) (v := 1),
      T.dist_comm (u := 3) (v := 1), T.dist_comm (u := 3) (v := 2)]
    norm_num [pathGraph_adj]; linarith

/-- Intended-domain witness on `Fin 4` (`d = (1, 2, 2, 1)`, `L = maxDiameter pathFourDeg = 4`):
the canonical edge/distance indicators of `pathGraph 4` attain both `IsF2QRelaxedOptimal` and
`IsF2LRelaxedOptimal` with exact objective value `74`. -/
theorem pathGraph_four_f2q_f2l_witness :
    let x := edgeInd (pathGraph 4)
    let w := distIndicator (pathGraph 4)
    let y : ℕ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun ℓ i k j ↦ x i k * w (ℓ - 1) k j
    IsF2QRelaxedOptimal (⊤ : SimpleGraph (Fin 4)) pathFourDeg (maxDiameter pathFourDeg)
      pathFourReq x w ∧
    IsF2LRelaxedOptimal (⊤ : SimpleGraph (Fin 4)) pathFourDeg (maxDiameter pathFourDeg)
      pathFourReq x w y ∧
    f2qObj pathFourReq (maxDiameter pathFourDeg) w = 74 := by
  let x := edgeInd (pathGraph 4); let w := distIndicator (pathGraph 4)
  have hL : 1 ≤ maxDiameter pathFourDeg := by rw [maxDiameter_def]; omega
  have hoptT := pathGraph_four_isOptimalTree
  have hconn := (isAdmissibleConnected_iff_isAdmissibleTree pathFourDeg_isArborescent _).mpr
    hoptT.1.1
  have hdiam : ∀ i j, (pathGraph 4).dist i j ≤ maxDiameter pathFourDeg :=
    fun i j ↦ hoptT.1.1.dist_le_maxDiameter i j
  have hfeasB := isF2QBinaryFeasible_of_connected hconn hdiam
  have hobj : f2qObj pathFourReq (maxDiameter pathFourDeg) w = 74 := by
    rw [f2qObj_distIndicator_eq_commCost pathFourReq hconn.2.1 hdiam, hoptT.2]
  have hoptQ : IsF2QRelaxedOptimal (⊤ : SimpleGraph (Fin 4)) pathFourDeg
      (maxDiameter pathFourDeg) pathFourReq x w :=
    ⟨hfeasB.toRelaxed, fun x' w' h' ↦ by
      rw [hobj, ← hoptT.2]
      exact (hoptT.1.2 _ (h'.isAdmissibleTree hL pathFourDeg_isArborescent)).trans
        (h'.commCost_le_f2qObj pathFourReq_nonneg hL)⟩
  exact ⟨hoptQ, isF2LRelaxedOptimal_iff_f2q.mpr ⟨isF2LRelaxedFeasible_of_f2q hfeasB.1, hoptQ⟩, hobj⟩

/-- Non-arborescent degree sequence `(3, 3, 3, 3)` on `Fin 4` realized uniquely by `K₄` (`⊤`),
witnessing the connected-subgraph (graphs with cycles) generalization of **F2Q** and **F2L**. -/
def cycleFourDeg : Fin 4 → ℕ := fun _ ↦ 3

theorem cycleFourDeg_def (v : Fin 4) : cycleFourDeg v = 3 := rfl

/-- Non-arborescent cycle witness on `Fin 4` (`K₄`, `d = (3, 3, 3, 3)`): `¬IsArborescent`,
yet **F2Q** and **F2L** remain valid and recover `K₄` as the unique optimal connected graph. -/
theorem cycleFour_connected_f2q_witness :
    ¬IsArborescent cycleFourDeg ∧
    IsF2QRelaxedOptimal (⊤ : SimpleGraph (Fin 4)) cycleFourDeg 2 pathFourReq
      (edgeInd (⊤ : SimpleGraph (Fin 4))) (distIndicator (⊤ : SimpleGraph (Fin 4))) ∧
    IsOptimalConnected (⊤ : SimpleGraph (Fin 4)) cycleFourDeg pathFourReq
      (⊤ : SimpleGraph (Fin 4)) := by
  classical
  have htop_adm : IsAdmissibleConnected (⊤ : SimpleGraph (Fin 4)) cycleFourDeg ⊤ := by
    rw [isAdmissibleConnected_iff_degree]
    refine ⟨le_rfl, connected_top, fun v ↦ ?_⟩
    rw [← (⊤ : SimpleGraph (Fin 4)).card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have huniq : ∀ H, IsAdmissibleConnected (⊤ : SimpleGraph (Fin 4)) cycleFourDeg H → H = ⊤ :=
    fun H hH ↦ by
      obtain ⟨-, -, hdeg⟩ := (isAdmissibleConnected_iff_degree ⊤ cycleFourDeg H).mp hH
      ext u v; refine ⟨fun huv ↦ H.ne_of_adj huv, fun huv ↦ ?_⟩
      have hcard : (H.neighborFinset u).card = ((Finset.univ : Finset (Fin 4)).erase u).card := by
        rw [H.card_neighborFinset_eq_degree, hdeg u, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]; rfl
      have hsub : H.neighborFinset u ⊆ (Finset.univ : Finset (Fin 4)).erase u := fun w hw ↦
        Finset.mem_erase.mpr
          ⟨(H.ne_of_adj ((H.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
      exact (H.mem_neighborFinset u v).mp ((Finset.eq_of_subset_of_card_le hsub hcard.ge) ▸
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  have hdiam : ∀ i j : Fin 4, (⊤ : SimpleGraph (Fin 4)).dist i j ≤ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [(⊤ : SimpleGraph (Fin 4)).dist_eq_one_iff_adj.mpr hij]; omega
  have hopt_conn : IsOptimalConnected (⊤ : SimpleGraph (Fin 4)) cycleFourDeg pathFourReq ⊤ :=
    ⟨htop_adm, fun H hH ↦ by rw [huniq H hH]⟩
  exact ⟨by rw [isArborescent_iff]; decide,
    ⟨(isF2QBinaryFeasible_of_connected htop_adm hdiam).toRelaxed, fun x' w' h' ↦ by
      rw [f2qObj_distIndicator_eq_commCost pathFourReq connected_top hdiam]
      exact (hopt_conn.2 _ (h'.isAdmissibleConnected (by omega))).trans
        (h'.commCost_le_f2qObj pathFourReq_nonneg (by omega))⟩, hopt_conn⟩

end ConcreteWitness

end Papers.arxiv_2101_03872
