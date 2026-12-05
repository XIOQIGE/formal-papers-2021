module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Mari E. Ortega, Rolito G. Eballe,
   "Harmonic Centrality in Some Graph Families", arXiv:2111.12239 (v2),
   https://arxiv.org/abs/2111.12239, DOI: https://doi.org/10.5281/zenodo.6396942. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12239.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Bounds and Completeness Characterizations for Harmonic Centrality

This file formalizes the general properties of vertex harmonic centrality on finite simple graphs:
the universal range $0 \le \mathcal{H}_G(u) \le 1$ decomposed into the empty-neighborhood and
nonempty-neighborhood cases, the characterization $\mathcal{H}_G(u) = 1 \iff \deg_G(u) = m - 1$ via
the closed-neighborhood distance sum decomposition, and the global characterization that every
vertex has harmonic centrality $1$ if and only if $G$ is complete, all under standard Lean axioms.

## Main declarations

- **Bounds and neighborhood cases**: `not_connected_of_neighborSet_eq_empty`,
  `rawHarmonic_eq_zero_of_neighborSet_eq_empty`,
  `harmonicCentrality_eq_zero_of_neighborSet_eq_empty`,
  `rawHarmonic_ge_one_of_neighborSet_nonempty`, `rawHarmonic_pos_of_neighborSet_nonempty`,
  `harmonicCentrality_pos_of_neighborSet_nonempty`, `harmonicCentrality_bounds`,
  `harmonicCentrality_bounds_of_fintype`, `exists_neighborSet_nonempty_not_connected`.
- **Unit harmonic centrality characterization**: `inv_dist_lt_one_of_ne_of_not_adj`,
  `rawHarmonic_lt_card_sub_one_of_degree_ne`, `harmonicCentrality_lt_one_of_degree_ne`,
  `harmonicCentrality_eq_one_iff_degree_eq_card_sub_one`,
  `harmonicCentrality_eq_one_iff_degree_eq_sub_one`.
- **Completeness characterization**: `forall_harmonicCentrality_eq_one_iff_complete`,
  `connected_of_forall_harmonicCentrality_eq_one`,
  `forall_harmonicCentrality_eq_one_iff_iso_completeGraph`,
  `harmonicCentrality_top_fin_one`.

## Source correspondence

- Theorem 3.1: `harmonicCentrality_eq_zero_of_neighborSet_eq_empty` ($N_G(u) = \emptyset$),
  `harmonicCentrality_pos_of_neighborSet_nonempty` ($N_G(u) \neq \emptyset$, holding even on
  disconnected graphs as witnessed by `exists_neighborSet_nonempty_not_connected`), and
  `harmonicCentrality_bounds`.
- Theorem 3.2: `rawHarmonic_lt_card_sub_one_of_degree_ne`,
  `harmonicCentrality_lt_one_of_degree_ne`,
  `harmonicCentrality_eq_one_iff_degree_eq_card_sub_one`, and
  `harmonicCentrality_eq_one_iff_degree_eq_sub_one`.
- Corollary 3.3: `forall_harmonicCentrality_eq_one_iff_complete` and
  `forall_harmonicCentrality_eq_one_iff_iso_completeGraph`.
-/

public section

namespace Papers.arxiv_2111_12239

open SimpleGraph

/-! ### Closed-Neighborhood Decomposition Helpers -/

/-- For any vertex `x` outside the closed neighborhood $N_G[u] = \{u\} \cup N_G(u)$, the
reciprocal shortest-path distance $d_G(u, x)^{-1}$ is strictly less than `1` (either $d_G(u, x) = 0$
when `x` is unreachable from `u`, or $d_G(u, x) \ge 2$). -/
theorem inv_dist_lt_one_of_ne_of_not_adj {V : Type*} (G : SimpleGraph V) {u x : V}
    (hx_ne : x ≠ u) (hx_nadj : ¬ G.Adj u x) :
    ((G.dist u x : ℝ))⁻¹ < 1 := by
  by_cases hreach : G.Reachable u x
  · have hgt : 1 < G.dist u x := hreach.one_lt_dist_of_ne_of_not_adj hx_ne.symm hx_nadj
    have hgt_real : (1 : ℝ) < (G.dist u x : ℝ) := by exact_mod_cast hgt
    exact inv_lt_one_of_one_lt₀ hgt_real
  · rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hreach)]
    norm_num

private theorem rawHarmonic_closedNeighborhood_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.rawHarmonic u =
      (G.degree u : ℝ) +
        ∑ x ∈ Finset.univ \ insert u (G.neighborFinset u), ((G.dist u x : ℝ))⁻¹ := by
  have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
  rw [rawHarmonic_comm_dist,
    ← Finset.sum_sdiff (f := fun x : V ↦ ((G.dist u x : ℝ))⁻¹) hsub, add_comm]
  congr 1
  have hnotMem : u ∉ G.neighborFinset u := by simp
  rw [Finset.sum_insert hnotMem, dist_self, Nat.cast_zero, inv_zero, zero_add]
  have hones : ∑ x ∈ G.neighborFinset u, ((G.dist u x : ℝ))⁻¹ =
      ∑ _x ∈ G.neighborFinset u, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hx
    rw [dist_eq_one_iff_adj.mpr hadj]
    norm_num
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]

private theorem card_compl_closedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (Finset.univ \ insert u (G.neighborFinset u)).card = Fintype.card V - 1 - G.degree u := by
  have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
  have hnotMem : u ∉ G.neighborFinset u := by simp
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_insert_of_notMem hnotMem,
    G.card_neighborFinset_eq_degree]
  omega

/-! ### General Bounds (`0 ≤ H_G(u) ≤ 1`) and Neighborhood Cases -/

/-- On a nontrivial vertex type, if $N_G(u) = \emptyset$, then $G$ is disconnected. -/
theorem not_connected_of_neighborSet_eq_empty {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    {u : V} (hu : G.neighborSet u = ∅) : ¬ G.Connected := by
  intro hG
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨w⟩ := hG.preconnected u v
  cases w with
  | nil => exact hvu rfl
  | @cons _ z _ hadj _ =>
    have hz : z ∈ G.neighborSet u := hadj
    rw [hu] at hz
    exact hz

/-- If $N_G(u) = \emptyset$, then the unnormalized harmonic centrality $\mathcal{R}_G(u)$ is `0`. -/
theorem rawHarmonic_eq_zero_of_neighborSet_eq_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} (hu : G.neighborSet u = ∅) : G.rawHarmonic u = 0 := by
  have hiso : G.IsIsolated u := fun v hv ↦ by
    have hv_mem : v ∈ G.neighborSet u := hv
    rw [hu] at hv_mem
    exact hv_mem
  exact rawHarmonic_eq_zero_of_isIsolated hiso

/-- If $N_G(u) = \emptyset$, then the normalized harmonic centrality $\mathcal{H}_G(u)$ is `0`. -/
theorem harmonicCentrality_eq_zero_of_neighborSet_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} (hu : G.neighborSet u = ∅) :
    G.harmonicCentrality u = 0 := by
  rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_eq_zero_of_neighborSet_eq_empty hu,
    zero_div]

/-- If $N_G(u)$ is nonempty, then $\mathcal{R}_G(u) \ge 1$. -/
theorem rawHarmonic_ge_one_of_neighborSet_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} (hu : (G.neighborSet u).Nonempty) : 1 ≤ G.rawHarmonic u := by
  obtain ⟨v, hv⟩ := hu
  have hadj : G.Adj v u := (G.mem_neighborSet u v).mp hv |>.symm
  rw [rawHarmonic_eq_sum_inv_dist]
  have hle : ((G.dist v u : ℝ))⁻¹ ≤ ∑ x : V, ((G.dist x u : ℝ))⁻¹ :=
    Finset.single_le_sum (f := fun x : V ↦ ((G.dist x u : ℝ))⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.mem_univ v)
  simpa [dist_eq_one_iff_adj.mpr hadj] using hle

/-- If $N_G(u)$ is nonempty, then $\mathcal{R}_G(u) > 0$ (without assuming $G$ is connected). -/
theorem rawHarmonic_pos_of_neighborSet_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} (hu : (G.neighborSet u).Nonempty) : 0 < G.rawHarmonic u :=
  lt_of_lt_of_le zero_lt_one (rawHarmonic_ge_one_of_neighborSet_nonempty hu)

/-- On a nontrivial finite graph, if $N_G(u)$ is nonempty, then $\mathcal{H}_G(u) > 0$
(holding even when $G$ is disconnected). -/
theorem harmonicCentrality_pos_of_neighborSet_nonempty {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {u : V} (hu : (G.neighborSet u).Nonempty) :
    0 < G.harmonicCentrality u := by
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [harmonicCentrality_eq_rawHarmonic_div]
  exact div_pos (rawHarmonic_pos_of_neighborSet_nonempty hu) (sub_pos.mpr hlt)

private theorem rawHarmonic_le_card_sub_one_via_closedNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) :
    G.rawHarmonic u ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  rw [rawHarmonic_closedNeighborhood_split G u]
  have hsum_le :
      ∑ x ∈ Finset.univ \ insert u (G.neighborFinset u), ((G.dist u x : ℝ))⁻¹ ≤
        ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) := by
    calc ∑ x ∈ Finset.univ \ insert u (G.neighborFinset u), ((G.dist u x : ℝ))⁻¹
        ≤ ∑ _x ∈ Finset.univ \ insert u (G.neighborFinset u), (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, mem_neighborFinset,
            true_and, not_or] at hx
          exact (inv_dist_lt_one_of_ne_of_not_adj G hx.1 hx.2).le
      _ = ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_compl_closedNeighborhood G u]
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hdeg : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hcast :
      (G.degree u : ℝ) + ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hdeg, Nat.cast_sub hV, Nat.cast_one]
    ring
  linarith

/-- On any nontrivial finite simple graph $G$, every vertex $u$ satisfies
$0 \le \mathcal{H}_G(u) \le 1$, proved by splitting into the empty-neighborhood and
nonempty-neighborhood cases. -/
theorem harmonicCentrality_bounds {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    (u : V) : 0 ≤ G.harmonicCentrality u ∧ G.harmonicCentrality u ≤ 1 := by
  rcases (G.neighborSet u).eq_empty_or_nonempty with hempty | hnonempty
  · rw [harmonicCentrality_eq_zero_of_neighborSet_eq_empty hempty]
    exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(harmonicCentrality_pos_of_neighborSet_nonempty hnonempty).le, ?_⟩
    have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [harmonicCentrality_eq_rawHarmonic_div, div_le_one (sub_pos.mpr hlt)]
    exact rawHarmonic_le_card_sub_one_via_closedNeighborhood G u

/-- Universal range $0 \le \mathcal{H}_G(u) \le 1$ on any finite simple graph (including
subsingleton vertex types). -/
theorem harmonicCentrality_bounds_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) : 0 ≤ G.harmonicCentrality u ∧ G.harmonicCentrality u ≤ 1 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [harmonicCentrality_of_subsingleton]
    exact ⟨le_rfl, zero_le_one⟩
  · exact harmonicCentrality_bounds G u

private def singleEdgeFin3 : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- Concrete $3$-vertex counterexample showing that $N_G(u) \neq \emptyset$ does not imply $G$ is
connected, while $0 < \mathcal{H}_G(u) = 1 / 2 \le 1$ still holds. -/
theorem exists_neighborSet_nonempty_not_connected :
    ∃ (G : SimpleGraph (Fin 3)) (u : Fin 3),
      (G.neighborSet u).Nonempty ∧ ¬ G.Connected ∧ G.harmonicCentrality u = 1 / 2 := by
  refine ⟨singleEdgeFin3, 0, ?_, ?_, ?_⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · have hnreach : ¬ singleEdgeFin3.Reachable 2 0 := by
      rintro ⟨w⟩
      cases w with
      | @cons _ b _ hadj _ =>
        rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact absurd ha (by decide)
    exact fun hconn ↦ hnreach (hconn.preconnected 2 0)
  · have hd0 : singleEdgeFin3.dist 0 0 = 0 := dist_self
    have hd1 : singleEdgeFin3.dist 1 0 = 1 :=
      dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)
    have hd2 : singleEdgeFin3.dist 2 0 = 0 := by
      refine dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr ?_)
      rintro ⟨w⟩
      cases w with
      | @cons _ b _ hadj _ =>
        rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact absurd ha (by decide)
    rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_eq_sum_inv_dist,
      Fin.sum_univ_three, hd0, hd1, hd2]
    norm_num

/-! ### Characterization of Unit Harmonic Centrality (`H_G(u) = 1`) -/

/-- If $\deg_G(u) \neq |V(G)| - 1$, then $\mathcal{R}_G(u) < |V(G)| - 1$. -/
theorem rawHarmonic_lt_card_sub_one_of_degree_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (hdeg : G.degree u ≠ Fintype.card V - 1) :
    G.rawHarmonic u < (Fintype.card V : ℝ) - 1 := by
  classical
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hdeg_le : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hdeg_lt : G.degree u < Fintype.card V - 1 := lt_of_le_of_ne hdeg_le hdeg
  have hcard_pos : 0 < (Finset.univ \ insert u (G.neighborFinset u)).card := by
    rw [card_compl_closedNeighborhood G u]
    omega
  have hnonempty : (Finset.univ \ insert u (G.neighborFinset u)).Nonempty :=
    Finset.card_pos.mp hcard_pos
  have hsum_lt :
      ∑ x ∈ Finset.univ \ insert u (G.neighborFinset u), ((G.dist u x : ℝ))⁻¹ <
        ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) := by
    calc ∑ x ∈ Finset.univ \ insert u (G.neighborFinset u), ((G.dist u x : ℝ))⁻¹
        < ∑ _x ∈ Finset.univ \ insert u (G.neighborFinset u), (1 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty hnonempty fun x hx ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, mem_neighborFinset,
            true_and, not_or] at hx
          exact inv_dist_lt_one_of_ne_of_not_adj G hx.1 hx.2
      _ = ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_compl_closedNeighborhood G u]
  rw [rawHarmonic_closedNeighborhood_split G u]
  have hcast :
      (G.degree u : ℝ) + ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hdeg_le, Nat.cast_sub hV, Nat.cast_one]
    ring
  linarith

/-- On a nontrivial finite graph, if $\deg_G(u) \neq |V(G)| - 1$, then $\mathcal{H}_G(u) < 1$. -/
theorem harmonicCentrality_lt_one_of_degree_ne {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (hdeg : G.degree u ≠ Fintype.card V - 1) :
    G.harmonicCentrality u < 1 := by
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [harmonicCentrality_eq_rawHarmonic_div, div_lt_one (sub_pos.mpr hlt)]
  exact rawHarmonic_lt_card_sub_one_of_degree_ne hdeg

/-- On a nontrivial finite graph $G$, a vertex $u$ satisfies $\mathcal{H}_G(u) = 1$ if and only if
$\deg_G(u) = |V(G)| - 1$. -/
theorem harmonicCentrality_eq_one_iff_degree_eq_card_sub_one {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.harmonicCentrality u = 1 ↔ G.degree u = Fintype.card V - 1 := by
  refine ⟨fun h1 ↦ ?_, fun hdeg ↦ ?_⟩
  · by_contra hne
    exact (harmonicCentrality_lt_one_of_degree_ne hne).ne h1
  · classical
    have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    have hempty : Finset.univ \ insert u (G.neighborFinset u) = ∅ := by
      rw [← Finset.card_eq_zero, card_compl_closedNeighborhood G u, hdeg, tsub_self]
    rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_closedNeighborhood_split G u,
      hempty, Finset.sum_empty, add_zero, hdeg, Nat.cast_sub hV, Nat.cast_one,
      div_self (sub_ne_zero.mpr hlt.ne')]

/-- On a nontrivial finite graph $G$ of order $m$, a vertex $u$ satisfies $\mathcal{H}_G(u) = 1$
if and only if $\deg_G(u) = m - 1$. -/
theorem harmonicCentrality_eq_one_iff_degree_eq_sub_one {V : Type*} [Fintype V] [Nontrivial V]
    {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hm : Fintype.card V = m) (u : V) :
    G.harmonicCentrality u = 1 ↔ G.degree u = m - 1 := by
  rw [harmonicCentrality_eq_one_iff_degree_eq_card_sub_one, hm]

/-! ### Characterization of Complete Graphs (`∀ u, H_G(u) = 1`) -/

/-- On a nontrivial finite vertex type, $\mathcal{H}_G(u) = 1$ for every $u \in V(G)$ if and only
if $G$ is the complete graph `⊤` (derived from the degree characterization without needing to
assume connectedness in advance). -/
theorem forall_harmonicCentrality_eq_one_iff_complete {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    (∀ u : V, G.harmonicCentrality u = 1) ↔ G = ⊤ := by
  classical
  refine ⟨fun hall ↦ ?_, fun htop u ↦ ?_⟩
  · rw [eq_top_iff_forall_isUniversal]
    intro u
    rw [← degree_eq_card_sub_one_iff_isUniversal]
    exact (harmonicCentrality_eq_one_iff_degree_eq_card_sub_one G u).mp (hall u)
  · subst htop
    rw [harmonicCentrality_eq_one_iff_degree_eq_card_sub_one,
      degree_eq_card_sub_one_iff_isUniversal]
    intro _ hne
    simp [hne]

/-- Every nontrivial finite graph satisfying $\mathcal{H}_G(u) = 1$ at all vertices is
automatically connected. -/
theorem connected_of_forall_harmonicCentrality_eq_one {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hall : ∀ u : V, G.harmonicCentrality u = 1) : G.Connected := by
  rw [(forall_harmonicCentrality_eq_one_iff_complete G).mp hall]
  exact connected_top

/-- On a nontrivial finite graph $G$ of order $m$, $\mathcal{H}_G(u) = 1$ for every $u \in V(G)$
if and only if $G$ is isomorphic to the complete graph $K_m$ on `Fin m`. -/
theorem forall_harmonicCentrality_eq_one_iff_iso_completeGraph {V : Type*} [Fintype V]
    [Nontrivial V] {m : ℕ} (G : SimpleGraph V) (hm : Fintype.card V = m) :
    (∀ u : V, G.harmonicCentrality u = 1) ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin m))) := by
  rw [forall_harmonicCentrality_eq_one_iff_complete]
  refine ⟨fun htop ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · subst htop
    let e : V ≃ Fin m := Fintype.equivFinOfCardEq hm
    exact ⟨{ toEquiv := e, map_rel_iff' := by simp }⟩
  · ext u v
    rw [← iso.map_rel_iff, top_adj, top_adj, iso.injective.ne_iff]

/-- Sharpness of nontriviality: on the $1$-vertex complete graph $K_1$, harmonic centrality is `0`
rather than `1`. -/
theorem harmonicCentrality_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).harmonicCentrality 0 = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).harmonicCentrality 0 ≠ 1 := by
  rw [harmonicCentrality_of_subsingleton]
  exact ⟨rfl, zero_ne_one⟩

end Papers.arxiv_2111_12239
