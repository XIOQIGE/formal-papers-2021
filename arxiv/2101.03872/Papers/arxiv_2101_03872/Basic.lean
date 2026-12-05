module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.DistanceSpectrum.TreeLaplacian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared Core Definitions and Search-Space Bounds for Constrained OCSTP

This module develops the shared mathematical foundation for constrained optimum communication
spanning tree problems (OCSTP / ORSTP) with fixed vertex degree sequences on finite simple graphs,
following Sections 1, 4, and 6 of Veremyev and Goubko (`arXiv:2101.03872v1`).

## Main declarations

- **Communication cost & binary hop indicators**: `commCost`, `commCost_def`,
  `commCost_eq_sum_univ`, `commCost_nonneg`, `sum_mul_mono_dist`, `commCost_mono_dist`,
  `distIndicator`, `distIndicator_def`, `distIndicator_of_le`, `distIndicator_of_gt`,
  `distIndicator_comm`, `distIndicator_eq_zero_or_one`, `dist_eq_sub_sum_distIndicator`,
  `commCost_eq_binary_form`.
- **Admissible trees, valid search-space inequalities & diameter bounds**: `IsAdmissibleTree`,
  `isAdmissibleTree_def`, `isAdmissibleTree_iff`, `isAdmissibleTree_iff_degree`, `IsOptimalTree`,
  `isOptimalTree_def`, `isOptimalTree_iff`, `internalCount`, `internalCount_def`, `maxDiameter`,
  `maxDiameter_def`, `adaptiveDiameter`, `adaptiveDiameter_def`,
  `IsAdmissibleTree.isArborescent`, `IsAdmissibleTree.degree_le`, `IsAdmissibleTree.one_le_deg`,
  `IsAdmissibleTree.not_adj_leaves`, `IsAdmissibleTree.exists_adj_internal`,
  `IsAdmissibleTree.existsUnique_adj_internal_of_leaf`,
  `IsAdmissibleTree.card_leaf_neighbors_le_one`,
  `IsAdmissibleTree.card_leaf_neighbors_le_one_of_two_le_internalCount`,
  `pathGraph_three_hub_leaf_neighbors`, `IsAdmissibleTree.dist_le_internalCount_add_one`,
  `IsAdmissibleTree.dist_lt_maxDiameter`, `IsAdmissibleTree.dist_le_maxDiameter`,
  `IsAdmissibleTree.dist_le_internalCount_sub_one_of_internal`,
  `IsAdmissibleTree.dist_le_internalCount_of_internal_or`,
  `IsAdmissibleTree.dist_le_adaptiveDiameter`.
- **Binary edge-indicator graph bridge**: `graphOfBin`, `graphOfBin_def`, `graphOfBin_adj`,
  `graphOfBin_le`, `edgeInd`, `edgeInd_def`, `edgeInd_of_adj`, `edgeInd_of_not_adj`,
  `edgeInd_symm`, `edgeInd_self`, `edgeInd_eq_zero_or_one`, `edgeInd_eq_one_iff`,
  `graphOfBin_edgeInd`, `sum_edgeInd_eq_degree`, `neighborFinset_graphOfBin`,
  `sum_neighbor_eq_sum_mul_bin`, `degree_graphOfBin_eq_sum`,
  `ncard_neighborSet_graphOfBin_eq_sum`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`):
- `` (Section 1): `commCost`, `commCost_eq_sum_univ`, `commCost_nonneg`,
  `commCost_mono_dist`.
- Section 4 search-space inequalities & diameter bound (lines 200–208) and Section 6 adaptive
  diameter bound (line 1235): `IsAdmissibleTree`, `IsOptimalTree`, `internalCount`, `maxDiameter`,
  `adaptiveDiameter`, `IsAdmissibleTree.not_adj_leaves`, `IsAdmissibleTree.exists_adj_internal`,
  `IsAdmissibleTree.card_leaf_neighbors_le_one`, `IsAdmissibleTree.dist_le_maxDiameter`,
  `IsAdmissibleTree.dist_le_adaptiveDiameter`, `distIndicator`, `commCost_eq_binary_form`,
  `graphOfBin`, `edgeInd`.

## Formalization Notes

- In Section 4 (line 202 of `arXiv:2101.03872v1`), the search-space inequalities
  `∑_{j : d_j > 1} x_{ij} ≥ 1` and `∑_{j : d_j = 1} x_{ij} ≤ 1` (for `d_i = 2`) require at least
  two internal vertices (`2 ≤ internalCount d`, or `4 ≤ |V|` for the `d_i = 2` bound); on the
  3-vertex star (`pathGraph 3`, `|V| = 3`, `internalCount d = 1`) the unique hub of degree `2` has
  zero internal neighbors and two leaf neighbors (`pathGraph_three_hub_leaf_neighbors`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Communication Cost and Binary Distance Indicators -/

section CommCost

/-- Communication cost of a finite graph `T` with respect to requirement weights `μ : V → V → ℝ`,
summing `μ i j * T.dist i j` over all ordered pairs `i ≠ j`. -/
noncomputable def commCost {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → V → ℝ) (T : SimpleGraph V) : ℝ :=
  ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * (T.dist i j : ℝ)

theorem commCost_def {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → V → ℝ) (T : SimpleGraph V) :
    commCost μ T = ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * (T.dist i j : ℝ) := rfl

/-- Because `T.dist i i = 0`, the communication cost equals the unrestricted double sum over all
pairs `(i, j) ∈ V × V`. -/
@[simp, grind =]
theorem commCost_eq_sum_univ {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → V → ℝ) (T : SimpleGraph V) :
    commCost μ T = ∑ i : V, ∑ j : V, μ i j * (T.dist i j : ℝ) := by
  rw [commCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ μ i j * (T.dist i j : ℝ)) (Finset.mem_univ i)
  rw [T.dist_self, Nat.cast_zero, mul_zero, zero_add] at h
  exact h

/-- Nonnegativity of `commCost μ T` when off-diagonal requirement weights are nonnegative. -/
theorem commCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {μ : V → V → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) (T : SimpleGraph V) :
    0 ≤ commCost μ T := by
  rw [commCost_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  exact mul_nonneg (hμ i j (Finset.mem_erase.mp hj).1.symm) (Nat.cast_nonneg _)

/-- Monotonicity of weighted distance sums with respect to off-diagonal distance bounds under
nonnegative requirement weights. -/
theorem sum_mul_mono_dist {V : Type*} [Fintype V] [DecidableEq V]
    {μ D₁ D₂ : V → V → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hD : ∀ i j, i ≠ j → D₁ i j ≤ D₂ i j) :
    ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D₁ i j ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D₂ i j := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact mul_le_mul_of_nonneg_left (hD i j hij) (hμ i j hij)

/-- Monotonicity of `commCost μ` when off-diagonal graph distances increase. -/
theorem commCost_mono_dist {V : Type*} [Fintype V] [DecidableEq V]
    {μ : V → V → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) {T₁ T₂ : SimpleGraph V}
    (hdist : ∀ i j, i ≠ j → T₁.dist i j ≤ T₂.dist i j) :
    commCost μ T₁ ≤ commCost μ T₂ := by
  rw [commCost_def, commCost_def]
  exact sum_mul_mono_dist hμ fun i j hij ↦ by exact_mod_cast hdist i j hij

/-- Binary indicator `w_{ij}^{(ℓ)}` equal to `1` if `T.dist i j ≤ ℓ` and `0` otherwise. -/
noncomputable def distIndicator {V : Type*} (T : SimpleGraph V) (ℓ : ℕ) (i j : V) : ℝ :=
  if T.dist i j ≤ ℓ then 1 else 0

theorem distIndicator_def {V : Type*} (T : SimpleGraph V) (ℓ : ℕ) (i j : V) :
    distIndicator T ℓ i j = if T.dist i j ≤ ℓ then 1 else 0 := rfl

@[simp, grind =]
theorem distIndicator_of_le {V : Type*} {T : SimpleGraph V} {ℓ : ℕ} {i j : V}
    (h : T.dist i j ≤ ℓ) : distIndicator T ℓ i j = 1 := by
  simp [distIndicator_def, h]

@[simp, grind =]
theorem distIndicator_of_gt {V : Type*} {T : SimpleGraph V} {ℓ : ℕ} {i j : V}
    (h : ℓ < T.dist i j) : distIndicator T ℓ i j = 0 := by
  simp [distIndicator_def, not_le.mpr h]

theorem distIndicator_comm {V : Type*} (T : SimpleGraph V) (ℓ : ℕ) (i j : V) :
    distIndicator T ℓ i j = distIndicator T ℓ j i := by
  simp only [distIndicator_def, T.dist_comm]

theorem distIndicator_eq_zero_or_one {V : Type*} (T : SimpleGraph V) (ℓ : ℕ) (i j : V) :
    distIndicator T ℓ i j = 0 ∨ distIndicator T ℓ i j = 1 := by
  by_cases h : T.dist i j ≤ ℓ
  · exact Or.inr (distIndicator_of_le h)
  · exact Or.inl (distIndicator_of_gt (lt_of_not_ge h))

/-- Telescoping representation of a positive bounded graph distance in terms of binary hop
indicators: if `1 ≤ T.dist i j ≤ L`, then
`T.dist i j = L - ∑ ℓ ∈ Finset.Ico 1 L, distIndicator T ℓ i j`. -/
theorem dist_eq_sub_sum_distIndicator {V : Type*} {T : SimpleGraph V} {L : ℕ} {i j : V}
    (hpos : 1 ≤ T.dist i j) (hle : T.dist i j ≤ L) :
    (T.dist i j : ℝ) = (L : ℝ) - ∑ ℓ ∈ Finset.Ico 1 L, distIndicator T ℓ i j := by
  have hfilter : ∑ ℓ ∈ Finset.Ico 1 L, distIndicator T ℓ i j =
      ((Finset.Ico (T.dist i j) L).card : ℝ) := by
    simp only [distIndicator_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext ℓ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilter, Nat.card_Ico, Nat.cast_sub hle]; ring

/-- Binary-indicator reformulation of the communication cost for any connected graph `T` of
diameter at most `L`. -/
theorem commCost_eq_binary_form {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → V → ℝ) {T : SimpleGraph V} (hconn : T.Connected) {L : ℕ}
    (hdiam : ∀ i j, i ≠ j → T.dist i j ≤ L) :
    commCost μ T = ∑ i : V, ∑ j ∈ Finset.univ.erase i,
      μ i j * ((L : ℝ) - ∑ ℓ ∈ Finset.Ico 1 L, distIndicator T ℓ i j) := by
  rw [commCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [dist_eq_sub_sum_distIndicator (hconn.pos_dist_of_ne hij) (hdiam i j hij)]

end CommCost

/-! ### 2. Admissible Spanning Trees, Search-Space Inequalities, and Diameter Bounds -/

section AdmissibleTrees

/-- `IsAdmissibleTree G d T` holds when `T` is a spanning tree of `G` whose vertex degrees realize
the prescribed sequence `d : V → ℕ`. -/
def IsAdmissibleTree {V : Type*} (G : SimpleGraph V) (d : V → ℕ) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard = d v

theorem isAdmissibleTree_def {V : Type*} (G : SimpleGraph V) (d : V → ℕ) (T : SimpleGraph V) :
    IsAdmissibleTree G d T = (T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard = d v) := rfl

@[simp, grind =]
theorem isAdmissibleTree_iff {V : Type*} (G : SimpleGraph V) (d : V → ℕ) (T : SimpleGraph V) :
    IsAdmissibleTree G d T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard = d v := Iff.rfl

/-- Characterization of `IsAdmissibleTree G d T` using `T.degree v`. -/
theorem isAdmissibleTree_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (d : V → ℕ)
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsAdmissibleTree G d T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.degree v = d v := by
  simp only [isAdmissibleTree_iff, T.ncard_neighborSet]

/-- `IsOptimalTree G d μ T` states that `T` is an admissible spanning tree of `G` with degree
sequence `d` minimizing `commCost μ` among all admissible spanning trees. -/
def IsOptimalTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (T : SimpleGraph V) : Prop :=
  IsAdmissibleTree G d T ∧ ∀ T', IsAdmissibleTree G d T' → commCost μ T ≤ commCost μ T'

theorem isOptimalTree_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (T : SimpleGraph V) :
    IsOptimalTree G d μ T =
      (IsAdmissibleTree G d T ∧ ∀ T', IsAdmissibleTree G d T' → commCost μ T ≤ commCost μ T') :=
  rfl

@[simp, grind =]
theorem isOptimalTree_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → ℕ) (μ : V → V → ℝ) (T : SimpleGraph V) :
    IsOptimalTree G d μ T ↔
      IsAdmissibleTree G d T ∧ ∀ T', IsAdmissibleTree G d T' → commCost μ T ≤ commCost μ T' :=
  Iff.rfl

/-- Number of internal vertices (vertices with prescribed degree strictly greater than `1`). -/
def internalCount {V : Type*} [Fintype V] (d : V → ℕ) : ℕ :=
  (Finset.univ.filter (fun v : V ↦ 1 < d v)).card

theorem internalCount_def {V : Type*} [Fintype V] (d : V → ℕ) :
    internalCount d = (Finset.univ.filter (fun v : V ↦ 1 < d v)).card := rfl

/-- Maximum tree-diameter upper bound `L := m + 2`, where `m = internalCount d` is the number of
internal vertices. -/
def maxDiameter {V : Type*} [Fintype V] (d : V → ℕ) : ℕ :=
  internalCount d + 2

theorem maxDiameter_def {V : Type*} [Fintype V] (d : V → ℕ) :
    maxDiameter d = internalCount d + 2 := rfl

/-- Adaptive pair-specific distance upper bound `L_{ij}`: `L - 2` if both `i, j` are internal
(`1 < d i ∧ 1 < d j`), `L - 1` if at least one is internal, and `L = maxDiameter d` otherwise. -/
def adaptiveDiameter {V : Type*} [Fintype V] (d : V → ℕ) (i j : V) : ℕ :=
  if 1 < d i ∧ 1 < d j then maxDiameter d - 2
  else if 1 < d i ∨ 1 < d j then maxDiameter d - 1
  else maxDiameter d

theorem adaptiveDiameter_def {V : Type*} [Fintype V] (d : V → ℕ) (i j : V) :
    adaptiveDiameter d i j =
      if 1 < d i ∧ 1 < d j then maxDiameter d - 2
      else if 1 < d i ∨ 1 < d j then maxDiameter d - 1
      else maxDiameter d := rfl

/-- Every admissible tree on a finite vertex set forces `d` to be arborescent. -/
theorem IsAdmissibleTree.isArborescent {V : Type*} [Fintype V] {G : SimpleGraph V} {d : V → ℕ}
    {T : SimpleGraph V} (hT : IsAdmissibleTree G d T) : IsArborescent d := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  simpa only [isArborescent_iff, hdeg] using htree.isArborescent_degree

/-- In any admissible spanning tree of `G`, `d v ≤ G.degree v` for all `v`. -/
theorem IsAdmissibleTree.degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} {T : SimpleGraph V}
    (hT : IsAdmissibleTree G d T) (v : V) : d v ≤ G.degree v := by
  classical
  obtain ⟨hle, -, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  exact (hdeg v) ▸ T.degree_le_of_le hle

/-- In any admissible tree on at least `2` vertices, every vertex has positive prescribed degree. -/
theorem IsAdmissibleTree.one_le_deg {V : Type*} [Fintype V] {G : SimpleGraph V} {d : V → ℕ}
    {T : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hT : IsAdmissibleTree G d T) (v : V) :
    1 ≤ d v := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := htree.connected v w
  rw [← hdeg v, ← T.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr
    ⟨p.snd, (T.mem_neighborFinset v p.snd).mpr (p.adj_snd (Walk.not_nil_of_ne hvw.symm))⟩

/-- Every strictly intermediate vertex of a simple path has degree strictly greater than `1`. -/
theorem path_intermediate_one_lt_degree {V : Type*} {T : SimpleGraph V}
    [Fintype V] [DecidableRel T.Adj] {i j : V} {p : T.Walk i j} (hp : p.IsPath)
    {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < p.length) :
    1 < T.degree (p.getVert k) := by
  have ha : T.Adj (p.getVert k) (p.getVert (k - 1)) := by
    have h := p.adj_getVert_succ (i := k - 1) (by omega)
    rw [Nat.sub_add_cancel hk_pos] at h; exact h.symm
  have hb : T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
  have hab : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq; omega
  rw [← T.card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr
    ⟨_, (T.mem_neighborFinset _ _).mpr ha, _, (T.mem_neighborFinset _ _).mpr hb, hab⟩

private lemma path_not_degree_one_snd {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {i w : V} {p : T.Walk i w} (hp : p.IsPath) (hp_nil : ¬p.Nil)
    (htail_nil : ¬p.tail.Nil) (hdeg_snd : T.degree p.snd = 1) : False := by
  have h1 : p.tail.length + 1 = p.length := p.length_tail_add_one hp_nil
  have h2 : p.tail.length ≠ 0 := mt Walk.length_eq_zero_iff.mp htail_nil
  have hgt : 1 < T.degree (p.getVert 1) := path_intermediate_one_lt_degree hp (by omega) (by omega)
  change 1 < T.degree p.snd at hgt; omega

/-- On a vertex set of cardinality at least `3`, two leaves (`d i = 1`, `d j = 1`) cannot be
adjacent in any admissible tree `T`. -/
theorem IsAdmissibleTree.not_adj_leaves {V : Type*} [Fintype V] {G : SimpleGraph V} {d : V → ℕ}
    {T : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hT : IsAdmissibleTree G d T)
    {i j : V} (hi : d i = 1) (hj : d j = 1) : ¬T.Adj i j := by
  classical
  intro hadj
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  have hex : ∃ w : V, w ≠ i ∧ w ≠ j := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ {i, j} := fun w _ ↦ by
      by_cases hwi : w = i
      · simp [hwi]
      · simp [hall w hwi]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le i {j})
    rw [Finset.card_univ, Finset.card_singleton] at hle; omega
  obtain ⟨w, hwi, hwj⟩ := hex
  obtain ⟨p, hp, -⟩ := htree.connected.exists_path_of_dist i w
  have hp_nil : ¬p.Nil := Walk.not_nil_of_ne hwi.symm
  obtain ⟨z, _, hz_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hdeg i).trans hi)
  have hui : p.snd = j := (hz_uniq p.snd (p.adj_snd hp_nil)).trans (hz_uniq j hadj).symm
  exact path_not_degree_one_snd hp hp_nil
    (Walk.not_nil_of_ne (by rw [hui]; exact hwj.symm)) (by rw [hui, hdeg j, hj])

/-- In any admissible tree with `2 ≤ internalCount d`, every vertex `i` is adjacent to at least one
internal vertex (`1 < d j`). -/
theorem IsAdmissibleTree.exists_adj_internal {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} (hm : 2 ≤ internalCount d)
    (hT : IsAdmissibleTree G d T) (i : V) :
    ∃ j : V, 1 < d j ∧ T.Adj i j := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  have hcard_two : 2 ≤ Fintype.card V := hm.trans (Finset.card_le_univ _)
  have hex_other : ∃ w : V, 1 < d w ∧ w ≠ i := by
    have hlt : 1 < (Finset.univ.filter (fun v : V ↦ 1 < d v)).card := by
      rw [← internalCount_def]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_filter] at ha hb
    by_cases hai : a = i
    · exact ⟨b, hb.2, fun hbi ↦ hab (hai.trans hbi.symm)⟩
    · exact ⟨a, ha.2, hai⟩
  obtain ⟨w, hw_int, hwi⟩ := hex_other
  obtain ⟨p, hp, -⟩ := htree.connected.exists_path_of_dist i w
  have hp_nil : ¬p.Nil := Walk.not_nil_of_ne hwi.symm
  refine ⟨p.snd, ?_, p.adj_snd hp_nil⟩
  have hge : 1 ≤ d p.snd := hT.one_le_deg hcard_two p.snd
  by_contra hnot
  have hsnd_one : d p.snd = 1 := by omega
  by_cases hwsnd : p.snd = w
  · rw [hwsnd] at hsnd_one; omega
  · exact path_not_degree_one_snd hp hp_nil (Walk.not_nil_of_ne hwsnd)
      ((hdeg p.snd).trans hsnd_one)

/-- On `|V| ≥ 3`, every leaf (`d i = 1`) in an admissible tree has a unique neighbor, which is
internal (`1 < d j`). -/
theorem IsAdmissibleTree.existsUnique_adj_internal_of_leaf {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : V → ℕ} {T : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hT : IsAdmissibleTree G d T) {i : V} (hi : d i = 1) :
    ∃! j : V, 1 < d j ∧ T.Adj i j := by
  classical
  obtain ⟨-, -, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  obtain ⟨j, hadj, hj_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hdeg i).trans hi)
  have hj_ge : 1 ≤ d j := hT.one_le_deg (by omega) j
  have hj_ne : d j ≠ 1 := fun hj1 ↦ hT.not_adj_leaves hcard hi hj1 hadj
  exact ⟨j, ⟨by omega, hadj⟩, fun k hk ↦ hj_uniq k hk.2⟩

/-- On a vertex set of cardinality at least `4`, any vertex `i` with `d i = 2` in an admissible
tree is adjacent to at most one leaf (`d j = 1`). -/
theorem IsAdmissibleTree.card_leaf_neighbors_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] (hcard : 4 ≤ Fintype.card V)
    (hT : IsAdmissibleTree G d T) {i : V} (hi : d i = 2) :
    ((T.neighborFinset i).filter (fun j ↦ d j = 1)).card ≤ 1 := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  by_contra hgt
  have hle : ((T.neighborFinset i).filter (fun j ↦ d j = 1)).card ≤ (T.neighborFinset i).card :=
    Finset.card_filter_le _ _
  have hcard_i : (T.neighborFinset i).card = 2 := by
    rw [T.card_neighborFinset_eq_degree, hdeg i, hi]
  have hall_one : ∀ j ∈ T.neighborFinset i, d j = 1 := Finset.filter_card_eq (by omega)
  have hsub : (Finset.univ : Finset V) ⊆ insert i (T.neighborFinset i) := fun w _ ↦ by
    rw [Finset.mem_insert]
    by_cases hwi : w = i
    · exact Or.inl hwi
    · obtain ⟨p, hp, -⟩ := htree.connected.exists_path_of_dist i w
      have hp_nil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hwi)
      have hu_mem : p.snd ∈ T.neighborFinset i :=
        (T.mem_neighborFinset i p.snd).mpr (p.adj_snd hp_nil)
      by_cases hwu : w = p.snd
      · exact Or.inr (hwu ▸ hu_mem)
      · exact absurd (path_not_degree_one_snd hp hp_nil (Walk.not_nil_of_ne (Ne.symm hwu))
          ((hdeg p.snd).trans (hall_one p.snd hu_mem))) id
  have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le i (T.neighborFinset i))
  rw [Finset.card_univ, hcard_i] at hcard_le; omega

/-- Search-space bound under `2 ≤ internalCount d`: any vertex `i` with `d i = 2` in an admissible
tree has at most one leaf neighbor. -/
theorem IsAdmissibleTree.card_leaf_neighbors_le_one_of_two_le_internalCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : V → ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
    (hm : 2 ≤ internalCount d) (hT : IsAdmissibleTree G d T) {i : V} (hi : d i = 2) :
    ((T.neighborFinset i).filter (fun j ↦ d j = 1)).card ≤ 1 := by
  obtain ⟨j, hj_int, hadj⟩ := hT.exists_adj_internal hm i
  have hj_mem : j ∈ T.neighborFinset i := (T.mem_neighborFinset i j).mpr hadj
  have hj_not : j ∉ (T.neighborFinset i).filter (fun k ↦ d k = 1) := by
    rw [Finset.mem_filter]; omega
  have hlt : ((T.neighborFinset i).filter (fun k ↦ d k = 1)).card < (T.neighborFinset i).card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ hj_not (hsub hj_mem)⟩
  obtain ⟨-, -, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  rw [T.card_neighborFinset_eq_degree, hdeg i, hi] at hlt; omega

/-- Sharp `n = 3` witness (`pathGraph 3`, `d = ![1, 2, 1]`): when `internalCount d = 1`, the hub
`1` of degree `2` has zero internal neighbors and `2` leaf neighbors. -/
theorem pathGraph_three_hub_leaf_neighbors :
    let d : Fin 3 → ℕ := ![1, 2, 1]
    IsAdmissibleTree ⊤ d (pathGraph 3) ∧
      internalCount d = 1 ∧
      (¬∃ j : Fin 3, 1 < d j ∧ (pathGraph 3).Adj 1 j) ∧
      (((pathGraph 3).neighborFinset 1).filter (fun j ↦ d j = 1)).card = 2 := by
  let d : Fin 3 → ℕ := ![1, 2, 1]
  have hadm : IsAdmissibleTree ⊤ d (pathGraph 3) := by
    rw [isAdmissibleTree_iff_degree]
    refine ⟨le_top, isTree_pathGraph_add_one 2, fun v ↦ ?_⟩
    rw [← (pathGraph 3).card_neighborFinset_eq_degree]; fin_cases v <;> decide
  refine ⟨hadm, by decide, ?_, by decide⟩
  rintro ⟨j, hj, hadj⟩
  fin_cases j
  · exact absurd hj (by decide)
  · exact (pathGraph 3).loopless.irrefl 1 hadj
  · exact absurd hj (by decide)

/-- Every pairwise distance in an admissible tree is bounded by `internalCount d + 1`. -/
theorem IsAdmissibleTree.dist_le_internalCount_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T) (i j : V) :
    T.dist i j ≤ internalCount d + 1 := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  have hle := htree.dist_le_card_internal_add_one i j
  have heq : Finset.univ.filter (fun w : V ↦ 1 < T.degree w) =
      Finset.univ.filter (fun w : V ↦ 1 < d w) := by
    ext w; simp only [Finset.mem_filter, hdeg w]
  rwa [heq, ← internalCount_def] at hle

/-- In any admissible tree `T`, all pairwise distances are strictly below `maxDiameter d`. -/
theorem IsAdmissibleTree.dist_lt_maxDiameter {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T) (i j : V) :
    T.dist i j < maxDiameter d :=
  Nat.lt_succ_of_le (hT.dist_le_internalCount_add_one i j)

theorem IsAdmissibleTree.dist_le_maxDiameter {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T) (i j : V) :
    T.dist i j ≤ maxDiameter d :=
  (hT.dist_lt_maxDiameter i j).le

/-- When both `i` and `j` are internal vertices, `T.dist i j ≤ internalCount d - 1`. -/
theorem IsAdmissibleTree.dist_le_internalCount_sub_one_of_internal {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T)
    {i j : V} (hi : 1 < d i) (hj : 1 < d j) :
    T.dist i j ≤ internalCount d - 1 := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  obtain ⟨p, hp, hlen⟩ := htree.connected.exists_path_of_dist i j
  rw [← hlen, internalCount_def]
  have hcard : p.length + 1 ≤ (Finset.univ.filter (fun w : V ↦ 1 < d w)).card := by
    rw [← Fintype.card_fin (p.length + 1)]
    refine Finset.card_le_card_of_injOn (fun k : Fin (p.length + 1) ↦ p.getVert k.1)
      (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ Fin.ext <|
        hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) heq)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hk_pos
    · rw [← hk0, Walk.getVert_zero]; exact hi
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk_lt | hk_end
      · rw [← hdeg]; exact path_intermediate_one_lt_degree hp hk_pos hk_lt
      · rw [hk_end, Walk.getVert_length]; exact hj
  omega

/-- When at least one of `i` or `j` is internal, `T.dist i j ≤ internalCount d`. -/
theorem IsAdmissibleTree.dist_le_internalCount_of_internal_or {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T)
    {i j : V} (hij : 1 < d i ∨ 1 < d j) :
    T.dist i j ≤ internalCount d := by
  classical
  have haux : ∀ u v : V, 1 < d u → T.dist u v ≤ internalCount d := fun u v hu ↦ by
    obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
    obtain ⟨p, hp, hlen⟩ := htree.connected.exists_path_of_dist u v
    rw [← hlen, internalCount_def, ← Fintype.card_fin p.length]
    refine Finset.card_le_card_of_injOn (fun k : Fin p.length ↦ p.getVert k.1)
      (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ Fin.ext <|
        hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) heq)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hk_pos
    · rw [← hk0, Walk.getVert_zero]; exact hu
    · rw [← hdeg]; exact path_intermediate_one_lt_degree hp hk_pos k.2
  rcases hij with hi | hj
  · exact haux i j hi
  · rw [T.dist_comm]; exact haux j i hj

/-- In any admissible tree `T`, every pairwise distance satisfies
`T.dist i j ≤ adaptiveDiameter d i j`. -/
theorem IsAdmissibleTree.dist_le_adaptiveDiameter {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} (hT : IsAdmissibleTree G d T) (i j : V) :
    T.dist i j ≤ adaptiveDiameter d i j := by
  rw [adaptiveDiameter_def, maxDiameter_def]
  split_ifs with hboth hor
  · exact (hT.dist_le_internalCount_sub_one_of_internal hboth.1 hboth.2).trans (by omega)
  · exact (hT.dist_le_internalCount_of_internal_or hor).trans (by omega)
  · exact hT.dist_le_maxDiameter i j

end AdmissibleTrees

/-! ### 3. Graphs from Binary Edge Indicators -/

section BinaryEdgeIndicators

/-- Subgraph of `G` formed by retaining the edges `(i, j)` of `G` with `x i j = 1`. -/
def graphOfBin {V : Type*} (G : SimpleGraph V) (x : V → V → ℝ)
    (hx_symm : ∀ i j, G.Adj i j → x i j = x j i) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ x i j = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hx_symm _ _ h.1).symm.trans h.2⟩⟩
  loopless := ⟨fun i h ↦ G.loopless.irrefl i h.1⟩

theorem graphOfBin_def {V : Type*} (G : SimpleGraph V) (x : V → V → ℝ)
    (hx_symm : ∀ i j, G.Adj i j → x i j = x j i) :
    graphOfBin G x hx_symm =
      { Adj := fun i j ↦ G.Adj i j ∧ x i j = 1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hx_symm _ _ h.1).symm.trans h.2⟩⟩
        loopless := ⟨fun i h ↦ G.loopless.irrefl i h.1⟩ } := rfl

@[simp, grind =]
theorem graphOfBin_adj {V : Type*} (G : SimpleGraph V) (x : V → V → ℝ)
    (hx_symm : ∀ i j, G.Adj i j → x i j = x j i) (i j : V) :
    (graphOfBin G x hx_symm).Adj i j ↔ G.Adj i j ∧ x i j = 1 := Iff.rfl

/-- `graphOfBin G x hx_symm` is always a spanning subgraph of `G`. -/
theorem graphOfBin_le {V : Type*} (G : SimpleGraph V) (x : V → V → ℝ)
    (hx_symm : ∀ i j, G.Adj i j → x i j = x j i) :
    graphOfBin G x hx_symm ≤ G :=
  fun _ _ h ↦ h.1

/-- `{0, 1}`-valued adjacency indicator `x_{ij}` of a graph `T`. -/
def edgeInd {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) : ℝ :=
  if T.Adj i j then 1 else 0

theorem edgeInd_def {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    edgeInd T i j = if T.Adj i j then 1 else 0 := rfl

@[simp, grind =]
theorem edgeInd_of_adj {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj] {i j : V}
    (h : T.Adj i j) : edgeInd T i j = 1 := by
  simp [edgeInd_def, h]

@[simp, grind =]
theorem edgeInd_of_not_adj {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj] {i j : V}
    (h : ¬T.Adj i j) : edgeInd T i j = 0 := by
  simp [edgeInd_def, h]

theorem edgeInd_symm {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    edgeInd T i j = edgeInd T j i := by
  by_cases h : T.Adj i j
  · rw [edgeInd_of_adj h, edgeInd_of_adj h.symm]
  · rw [edgeInd_of_not_adj h, edgeInd_of_not_adj fun h' ↦ h h'.symm]

/-- Diagonal entries of `edgeInd` vanish since simple graphs are loopless. -/
theorem edgeInd_self {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i : V) :
    edgeInd T i i = 0 :=
  edgeInd_of_not_adj (T.loopless.irrefl i)

theorem edgeInd_eq_zero_or_one {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    edgeInd T i j = 0 ∨ edgeInd T i j = 1 := by
  by_cases h : T.Adj i j
  · exact Or.inr (edgeInd_of_adj h)
  · exact Or.inl (edgeInd_of_not_adj h)

theorem edgeInd_eq_one_iff {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    edgeInd T i j = 1 ↔ T.Adj i j := by
  by_cases h : T.Adj i j <;> simp [h]

/-- Reconstructing `graphOfBin G (edgeInd T)` recovers `T` whenever `T ≤ G`. -/
@[simp]
theorem graphOfBin_edgeInd {V : Type*} {G T : SimpleGraph V} [DecidableRel T.Adj]
    (hle : T ≤ G) (hx_symm : ∀ i j, G.Adj i j → edgeInd T i j = edgeInd T j i) :
    graphOfBin G (edgeInd T) hx_symm = T := by
  ext i j
  rw [graphOfBin_adj, edgeInd_eq_one_iff]
  exact ⟨And.right, fun h ↦ ⟨hle h, h⟩⟩

/-- For `T ≤ G`, summing `edgeInd T i j` over `j ∈ G.neighborFinset i` yields `(T.degree i : ℝ)`. -/
theorem sum_edgeInd_eq_degree {V : Type*} [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hle : T ≤ G) (i : V) :
    ∑ j ∈ G.neighborFinset i, edgeInd T i j = (T.degree i : ℝ) := by
  simp only [edgeInd_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← T.card_neighborFinset_eq_degree]; congr 1
  ext j; simp only [Finset.mem_filter, mem_neighborFinset]
  exact ⟨And.right, fun h ↦ ⟨hle h, h⟩⟩

/-- Neighbor finset of `graphOfBin G x hx_symm` expressed as a filter of `G.neighborFinset i`. -/
theorem neighborFinset_graphOfBin {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → V → ℝ) (hx_symm : ∀ i j, G.Adj i j → x i j = x j i)
    [DecidableRel (graphOfBin G x hx_symm).Adj] (i : V) [DecidablePred (fun j ↦ x i j = 1)] :
    (graphOfBin G x hx_symm).neighborFinset i =
      (G.neighborFinset i).filter (fun j ↦ x i j = 1) := by
  ext j; simp only [mem_neighborFinset, graphOfBin_adj, Finset.mem_filter]

/-- When `x i k ∈ {0, 1}` on edges of `G`, summing `x i k * f k` over `G.neighborFinset i` equals
summing `f k` over the active neighbors `(graphOfBin G x hx_symm).neighborFinset i`. -/
theorem sum_neighbor_eq_sum_mul_bin {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → V → ℝ) (hx_symm : ∀ i j, G.Adj i j → x i j = x j i)
    (hx_bin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1)
    [DecidableRel (graphOfBin G x hx_symm).Adj] (i : V) (f : V → ℝ) :
    ∑ k ∈ (graphOfBin G x hx_symm).neighborFinset i, f k =
      ∑ k ∈ G.neighborFinset i, x i k * f k := by
  classical
  rw [neighborFinset_graphOfBin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases hx_bin i k ((G.mem_neighborFinset i k).mp hk) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- When `x i j ∈ {0, 1}` on edges of `G`, summing `x i j` over `G.neighborFinset i` equals the
degree of `i` in `graphOfBin G x hx_symm`. -/
theorem degree_graphOfBin_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → V → ℝ) (hx_symm : ∀ i j, G.Adj i j → x i j = x j i)
    (hx_bin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1)
    [DecidableRel (graphOfBin G x hx_symm).Adj] (i : V) :
    ((graphOfBin G x hx_symm).degree i : ℝ) = ∑ j ∈ G.neighborFinset i, x i j := by
  have h := sum_neighbor_eq_sum_mul_bin G x hx_symm hx_bin i (fun _ ↦ 1)
  simp only [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one] at h
  exact h

/-- `Set.ncard`-based degree identity for `graphOfBin G x hx_symm`. -/
theorem ncard_neighborSet_graphOfBin_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → V → ℝ) (hx_symm : ∀ i j, G.Adj i j → x i j = x j i)
    (hx_bin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1) (i : V) :
    (((graphOfBin G x hx_symm).neighborSet i).ncard : ℝ) = ∑ j ∈ G.neighborFinset i, x i j := by
  classical
  rw [(graphOfBin G x hx_symm).ncard_neighborSet]
  exact degree_graphOfBin_eq_sum G x hx_symm hx_bin i

end BinaryEdgeIndicators

end Papers.arxiv_2101_03872
