module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianMinDegree
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Classical Hamiltonian Criteria and Moon–Moser Bipartite Theorem

This module formalizes the classical Hamiltonian cycle background results cited in Section 1 and
the balanced bipartite Hamiltonian theorem and extremal construction from Section 5 of Yongtao Li
and Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or
$k$-Hamiltonian* (`arXiv:2109.01973`). All declarations live inside
`namespace Papers.arxiv_2109_01973`.

## Main declarations

* `isHamiltonian_or_iso_of_card_edgeFinset_ge_choose`:
  Ore (1961) / Bondy (1972) edge-count classification for Hamiltonicity on `n ≥ 3` vertices.
* `isHamiltonian_of_minDegree_and_card_edgeFinset_gt`:
  Erdős (1962) edge-count threshold for Hamiltonicity with prescribed minimum degree.
* `adjSpectralRadius_k2WithThreeIndep`:
  exact adjacency spectral radius `3` for `k2WithThreeIndep` ($K_2 \vee I_3$).
* `fiedler_nikiforov_isHamiltonian_or_iso`:
  Fiedler–Nikiforov (2010) adjacency spectral radius criterion for Hamiltonicity.
* `yu_fan_isHamiltonian_or_iso`:
  Yu–Fan (2013) signless Laplacian spectral radius criterion for Hamiltonicity (including the
  exceptional 5-vertex graph $K_2 \vee I_3$).
* `IsBalancedBipartite`, `isBalancedBipartite_def`, `isBalancedBipartite_iff`,
  `IsBalancedBipartite.symm`, `IsBalancedBipartite.isBipartiteWith`,
  `IsBalancedBipartite.isBipartite`, `IsBalancedBipartite.card_univ`:
  balanced bipartite graph predicate and API.
* `isHamiltonian_of_moon_moser`:
  Moon–Moser (1963) sufficient edge-count condition for balanced bipartite graphs with prescribed
  minimum degree.
* `bipartiteExtremal`, `bipartiteExtremal_def`, `bipartiteExtremal_adj`,
  `instDecidableRelBipartiteExtremal`, `bipartiteExtremal_isBalancedBipartite`,
  `card_edgeFinset_bipartiteExtremal`, `minDegree_bipartiteExtremal`,
  `not_isHamiltonian_bipartiteExtremal`:
  extremal non-Hamiltonian balanced bipartite graph $B_{n,\delta}$ witnessing sharpness of the
  Moon–Moser bound.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`:
* Section 1.1: `isHamiltonian_or_iso_of_card_edgeFinset_ge_choose`.
* Section 1.1: `isHamiltonian_of_minDegree_and_card_edgeFinset_gt`.
* Section 1.2 (Fiedler–Nikiforov 2010): `adjSpectralRadius_k2WithThreeIndep`,
  `fiedler_nikiforov_isHamiltonian_or_iso`.
* Section 1.2 (Yu–Fan 2013): `yu_fan_isHamiltonian_or_iso`.
* Section 5 (`\label{thmmm}` and $B_{n,\delta}$): `IsBalancedBipartite`,
  `isHamiltonian_of_moon_moser`, `bipartiteExtremal`,
  `bipartiteExtremal_isBalancedBipartite`, `card_edgeFinset_bipartiteExtremal`,
  `minDegree_bipartiteExtremal`, `not_isHamiltonian_bipartiteExtremal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph
open scoped Matrix

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]
  omega

/-! ### 1. Classical Combinatorial Hamiltonicity Criteria (Ore–Bondy and Erdős) -/

section ClassicalCriteria

/-- **Ore (1961) / Bondy (1972) edge-count classification for Hamiltonicity**: every graph `G` on
`n ≥ 3` vertices with at least `(n - 1).choose 2 + 1` edges is either Hamiltonian, isomorphic to
`cliqueWithPendant n` ($K_1 \vee (K_1 \cup K_{n-2})$), or satisfies `n = 5` and is isomorphic to
`k2WithThreeIndep` ($K_2 \vee I_3$). -/
theorem isHamiltonian_or_iso_of_card_edgeFinset_ge_choose {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hedge : (Fintype.card V - 1).choose 2 + 1 ≤ G.edgeFinset.card) :
    G.IsHamiltonian ∨ Nonempty (G ≃g cliqueWithPendant (Fintype.card V)) ∨
      (Fintype.card V = 5 ∧ Nonempty (G ≃g k2WithThreeIndep)) := by
  by_cases hH : G.IsHamiltonian
  · exact .inl hH
  · have hle : G.edgeFinset.card ≤ (Fintype.card V - 1).choose 2 + 1 :=
      card_edgeFinset_le_of_not_isHamiltonian hn hH
    have heq : G.edgeFinset.card = (Fintype.card V - 1).choose 2 + 1 := le_antisymm hle hedge
    exact .inr ((not_isHamiltonian_and_card_edgeFinset_eq_iff rfl hn).mp ⟨hH, heq⟩)

private lemma maxEdgesNoHamiltonCycle_le_erdos_max {n δ δ' : ℕ} (hδ1 : 1 ≤ δ)
    (hδδ' : δ ≤ δ') (hδ'n : 2 * δ' < n) :
    maxEdgesNoHamiltonCycle n δ' ≤
      max ((n - δ).choose 2 + δ ^ 2)
        ((n - (n - 1) / 2).choose 2 + ((n - 1) / 2) ^ 2) := by
  set k := (n - 1) / 2
  have hδ'pos : δ' ≠ 0 := by omega
  rw [maxEdgesNoHamiltonCycle_def]
  split_ifs with h0
  · exact absurd h0 hδ'pos
  · dsimp only
    have hδ'k : δ' ≤ k := by omega
    have hδk : δ ≤ k := hδδ'.trans hδ'k
    refine max_le ?_ ?_
    · have hchδ' := two_mul_choose_two_eq (n - δ')
      have hchδ := two_mul_choose_two_eq (n - δ)
      have hchk := two_mul_choose_two_eq (n - k)
      by_cases hmid : 3 * (δ + δ') ≤ 2 * n - 1
      · refine le_trans ?_ (le_max_left _ _)
        have hmidZ : (3 : ℤ) * ((δ : ℤ) + δ') ≤ 2 * n - 1 := by omega
        have hδδ'Z : (δ : ℤ) ≤ δ' := by omega
        zify [show δ ≤ n by omega, show 1 ≤ n - δ by omega, show δ' ≤ n by omega,
          show 1 ≤ n - δ' by omega] at hchδ hchδ' ⊢
        nlinarith
      · refine le_trans ?_ (le_max_right _ _)
        have hmidZ : (2 : ℤ) * n - 1 < 3 * ((δ : ℤ) + δ') := by omega
        have hδkZ : (δ : ℤ) ≤ k := by omega
        have hδ'kZ : (δ' : ℤ) ≤ k := by omega
        zify [show k ≤ n by omega, show 1 ≤ n - k by omega, show δ' ≤ n by omega,
          show 1 ≤ n - δ' by omega] at hchk hchδ' ⊢
        nlinarith
    · refine le_trans ?_ (le_max_right _ _)
      have hk_sq : k ≤ (n - k).choose 2 + k ^ 2 := by
        have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
        omega
      change (n - k).choose 2 + k ^ 2 - k + δ' ≤ (n - k).choose 2 + k ^ 2
      omega

/-- **Erdős (1962) edge-count theorem for Hamiltonicity with minimum degree**: if `G` has minimum
degree at least `δ` (`1 ≤ δ` and `2 * δ ≤ Fintype.card V - 1`) and strictly more than
`max ((n - δ).choose 2 + δ ^ 2) ((n - (n - 1) / 2).choose 2 + ((n - 1) / 2) ^ 2)` edges, then `G`
is Hamiltonian. -/
theorem isHamiltonian_of_minDegree_and_card_edgeFinset_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδn : 2 * δ ≤ Fintype.card V - 1) (hmin : δ ≤ G.minDegree)
    (hedge :
      max ((Fintype.card V - δ).choose 2 + δ ^ 2)
        ((Fintype.card V - (Fintype.card V - 1) / 2).choose 2 +
          ((Fintype.card V - 1) / 2) ^ 2) < G.edgeFinset.card) :
    G.IsHamiltonian := by
  set n := Fintype.card V
  have hn : 3 ≤ n := by omega
  set δ' := G.minDegree
  by_cases hdir : n ≤ 2 * δ'
  · exact isHamiltonian_of_dirac hn fun v ↦
      hdir.trans (Nat.mul_le_mul_left 2 (G.minDegree_le_degree v))
  · have hδ'lt : 2 * δ' < n := by omega
    by_contra hnot
    have hle1 :=
      card_edgeFinset_le_maxEdgesNoHamiltonCycle (n := n) (δ := δ') rfl hδ'lt hn rfl hnot
    have hle2 := maxEdgesNoHamiltonCycle_le_erdos_max hδ1 hmin hδ'lt
    omega

end ClassicalCriteria

/-! ### 2. Classical Spectral Criteria (Fiedler–Nikiforov 2010 and Yu–Fan 2013) -/

section ClassicalSpectralCriteria

private lemma k2WithThreeIndep_connected : k2WithThreeIndep.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases u with i | j <;> rcases v with i' | j'
  · by_cases h : i = i'
    · subst h; exact Reachable.refl _
    · exact Adj.reachable (by simp [k2WithThreeIndep_adj, h])
  · exact Adj.reachable (by simp [k2WithThreeIndep_adj])
  · exact Adj.reachable (by simp [k2WithThreeIndep_adj])
  · exact (Adj.reachable (by simp [k2WithThreeIndep_adj] :
      k2WithThreeIndep.Adj (.inr j) (.inl 0))).trans
      (Adj.reachable (by simp [k2WithThreeIndep_adj]))

/-- Exact adjacency spectral radius of `k2WithThreeIndep` ($K_2 \vee I_3$):
`k2WithThreeIndep.adjSpectralRadius = 3`. -/
theorem adjSpectralRadius_k2WithThreeIndep : k2WithThreeIndep.adjSpectralRadius = 3 := by
  let v : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 3) (fun _ ↦ 2)
  have hv_nn : ∀ x, 0 ≤ v x := by
    rintro (i | j) <;> norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (.inl 0)
    norm_num [v] at hval
  have heig : k2WithThreeIndep.adjMatrix ℝ *ᵥ v = (3 : ℝ) • v := by
    ext x
    rcases x with i | j
    · fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, adjMatrix_apply,
          k2WithThreeIndep_adj, v] <;> norm_num
    · fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
          k2WithThreeIndep_adj, v] <;> norm_num
  exact (k2WithThreeIndep_connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

/-- **Fiedler–Nikiforov (2010) adjacency spectral radius theorem for Hamiltonicity**: if `G` is a
graph on `n ≥ 3` vertices with `(n : ℝ) - 2 < G.adjSpectralRadius`, then either `G` is Hamiltonian
or `G` is isomorphic to `cliqueWithPendant n` ($K_1 \vee (K_1 \cup K_{n-2})$). -/
theorem fiedler_nikiforov_isHamiltonian_or_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hρ : (Fintype.card V : ℝ) - 2 < G.adjSpectralRadius) :
    G.IsHamiltonian ∨ Nonempty (G ≃g cliqueWithPendant (Fintype.card V)) := by
  set n := Fintype.card V
  have hhsf := G.adjSpectralRadius_le_hongShuFang (r := 0) fun _ ↦ Nat.zero_le _
  have hlt_sqrt : 2 * (n : ℝ) - 3 < Real.sqrt (1 + 8 * (G.edgeFinset.card : ℝ)) := by
    have hhsf' :
        G.adjSpectralRadius ≤ (-1 + Real.sqrt (1 + 8 * (G.edgeFinset.card : ℝ))) / 2 := by
      simpa [show (1 : ℝ) + 4 * (2 * (G.edgeFinset.card : ℝ)) =
        1 + 8 * (G.edgeFinset.card : ℝ) by ring] using hhsf
    linarith
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos_lhs : 0 ≤ 2 * (n : ℝ) - 3 := by linarith
  have hsq_lt : (2 * (n : ℝ) - 3) ^ 2 < 1 + 8 * (G.edgeFinset.card : ℝ) := by
    have hnn : 0 ≤ 1 + 8 * (G.edgeFinset.card : ℝ) := by positivity
    have hmul := mul_self_lt_mul_self hpos_lhs hlt_sqrt
    simpa [pow_two, Real.mul_self_sqrt hnn] using hmul
  have hch_nat : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    have h := two_mul_choose_two_eq (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rwa [hsub] at h
  have hch_real : 8 * (((n - 1).choose 2 : ℕ) : ℝ) = 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hcast : (2 * (((n - 1).choose 2 : ℕ) : ℝ)) = (((n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast
    linarith
  have hm_lt_real : (((n - 1).choose 2 : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by linarith
  have hm_lt : (n - 1).choose 2 < G.edgeFinset.card := by exact_mod_cast hm_lt_real
  rcases isHamiltonian_or_iso_of_card_edgeFinset_ge_choose hn hm_lt with hH | hiso | ⟨h5, ⟨e⟩⟩
  · exact .inl hH
  · exact .inr hiso
  · have hρ3 : G.adjSpectralRadius = 3 :=
      e.adjSpectralRadius_eq.trans adjSpectralRadius_k2WithThreeIndep
    have hn5 : (n : ℝ) = 5 := by exact_mod_cast h5
    linarith

/-- **Yu–Fan (2013) signless Laplacian spectral radius theorem for Hamiltonicity**: if `G` is a
graph on `n ≥ 3` vertices with `2 * ((n : ℝ) - 2) < G.signlessLapSpectralRadius`, then either `G`
is Hamiltonian, isomorphic to `cliqueWithPendant n` ($K_1 \vee (K_1 \cup K_{n-2})$), or `n = 5` and
`G` is isomorphic to `k2WithThreeIndep` ($K_2 \vee I_3$). -/
theorem yu_fan_isHamiltonian_or_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hq : 2 * ((Fintype.card V : ℝ) - 2) < G.signlessLapSpectralRadius) :
    G.IsHamiltonian ∨ Nonempty (G ≃g cliqueWithPendant (Fintype.card V)) ∨
      (Fintype.card V = 5 ∧ Nonempty (G ≃g k2WithThreeIndep)) := by
  set n := Fintype.card V
  have hdas :=
    G.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add (by omega)
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiv_lt : (n : ℝ) - 2 < 2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) := by linarith
  have hmul_lt : ((n : ℝ) - 2) * ((n : ℝ) - 1) < 2 * (G.edgeFinset.card : ℝ) := by
    rwa [lt_div_iff₀ hn1_pos] at hdiv_lt
  have hch_nat : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    have h := two_mul_choose_two_eq (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rwa [hsub] at h
  have hch_real : 2 * (((n - 1).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hcast : (2 * (((n - 1).choose 2 : ℕ) : ℝ)) = (((n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast
    exact hcast
  have hm_lt_real : (((n - 1).choose 2 : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by linarith
  have hm_lt : (n - 1).choose 2 < G.edgeFinset.card := by exact_mod_cast hm_lt_real
  exact isHamiltonian_or_iso_of_card_edgeFinset_ge_choose hn hm_lt

end ClassicalSpectralCriteria

/-! ### 3. Balanced Bipartite Graphs and the Moon–Moser Theorem -/

section MoonMoser

/-- A finite simple graph `G` is *balanced bipartite* with parts `(X, Y)` if `X` and `Y` are
disjoint finsets of equal cardinality partitioning `Finset.univ` such that every edge of `G` has
one endpoint in `X` and the other in `Y`. -/
def IsBalancedBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = Y.card ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

/-- Definitional expansion of `IsBalancedBipartite`. -/
theorem isBalancedBipartite_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) :
    IsBalancedBipartite G X Y = (Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = Y.card ∧
      ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :=
  rfl

/-- Logical characterization of `IsBalancedBipartite`. -/
@[simp, grind =]
theorem isBalancedBipartite_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) :
    IsBalancedBipartite G X Y ↔ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = Y.card ∧
      ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) :=
  Iff.rfl

/-- Symmetry of the parts in `IsBalancedBipartite`. -/
theorem IsBalancedBipartite.symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (h : IsBalancedBipartite G X Y) :
    IsBalancedBipartite G Y X :=
  ⟨h.1.symm, (union_comm Y X).trans h.2.1, h.2.2.1.symm, fun _ _ huv ↦ (h.2.2.2 huv).symm⟩

/-- Every balanced bipartite graph `IsBalancedBipartite G X Y` satisfies Mathlib's
`G.IsBipartiteWith (X : Set V) (Y : Set V)`. -/
theorem IsBalancedBipartite.isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (h : IsBalancedBipartite G X Y) :
    G.IsBipartiteWith (X : Set V) (Y : Set V) where
  disjoint := Finset.disjoint_coe.mpr h.1
  mem_of_adj _ _ huv := by simpa only [Finset.mem_coe] using h.2.2.2 huv

/-- Every balanced bipartite graph is bipartite (`G.IsBipartite`). -/
theorem IsBalancedBipartite.isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (h : IsBalancedBipartite G X Y) : G.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- In a balanced bipartite graph `IsBalancedBipartite G X Y`, the total vertex count equals
`2 * X.card`. -/
theorem IsBalancedBipartite.card_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (h : IsBalancedBipartite G X Y) :
    Fintype.card V = 2 * X.card := by
  have htot := congrArg Finset.card h.2.1
  rw [Finset.card_union_of_disjoint h.1, Finset.card_univ, ← h.2.2.1] at htot
  omega

private lemma IsBalancedBipartite.sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (h : IsBalancedBipartite G X Y)
    {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    IsBalancedBipartite (G ⊔ edge x y) X Y := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun u v huv ↦ ?_⟩
  rw [sup_adj, edge_adj] at huv
  rcases huv with hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact h.2.2.2 hadj
  · exact .inl ⟨hx, hy⟩
  · exact .inr ⟨hy, hx⟩

private lemma edges_subset_of_notMem_edge {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : (G ⊔ edge u v).Walk x y) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep; exact (he hep).elim

private lemma isHamiltonian_or_exists_walk_of_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hn : 3 ≤ Fintype.card V)
    (hH : (G ⊔ edge u v).IsHamiltonian) :
    G.IsHamiltonian ∨ ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨a, c, hc⟩ := hH (by omega)
  by_cases he : s(u, v) ∈ c.edges
  · right
    have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem
    have he' : s(v, u) ∈ c'.edges := by
      rw [Sym2.eq_swap]; exact (c.rotate_edges v hv_mem).mem_iff.mpr he
    rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
      hsnd | hpen
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
      have hnotmem : s(u, v) ∉ c'.tail.edges :=
        (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c'.snd)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.tail.copy hsnd.symm rfl
      have htr := edges_subset_of_notMem_edge p₀ (by rwa [Walk.edges_copy])
      exact ⟨p₀.transfer G htr, (hc'.isHamiltonian_tail.copy hsnd.symm rfl).transfer htr⟩
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
        List.nodup_concat] at hnd
      have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
        (by rw [← hpen] : s(u, v) = s(c'.penultimate, v)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
      have htr := edges_subset_of_notMem_edge p₀
        (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
      exact ⟨p₀.transfer G htr,
        (hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl).transfer htr⟩
  · exact .inl ((hc.transfer (edges_subset_of_notMem_edge c he)).isHamiltonian)

private lemma isHamiltonian_of_bipartite_walk_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n : ℕ} (hn : 2 ≤ n)
    (hbip : IsBalancedBipartite G X Y) (hXn : X.card = n) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (hdeg : n + 1 ≤ G.degree x + G.degree y) (p : G.Walk x y) (hp : p.IsHamiltonian) :
    G.IsHamiltonian := by
  have hYn : Y.card = n := hbip.2.2.1.symm.trans hXn
  have hVcard : Fintype.card V = 2 * n := hbip.card_univ.trans (by omega)
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = 2 * n - 1 := by rw [hp.length_eq, hVcard]
  have hparity : ∀ k ≤ p.length,
      (k % 2 = 0 → p.getVert k ∈ X) ∧ (k % 2 = 1 → p.getVert k ∈ Y) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ by simpa using hx, fun h ↦ by omega⟩
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
      have hmem := hbip.2.2.2 hadj
      constructor
      · intro hev
        have hkY : p.getVert k ∈ Y := hk'.2 (by omega)
        rcases hmem with ⟨hkX, _⟩ | ⟨_, hk1X⟩
        · exact absurd hkX (Finset.disjoint_right.mp hbip.1 hkY)
        · exact hk1X
      · intro hodd
        have hkX : p.getVert k ∈ X := hk'.1 (by omega)
        rcases hmem with ⟨_, hk1Y⟩ | ⟨hkY, _⟩
        · exact hk1Y
        · exact absurd hkX (Finset.disjoint_right.mp hbip.1 hkY)
  have heven_of_X : ∀ k ≤ p.length, p.getVert k ∈ X → k % 2 = 0 := fun k hk hkX ↦ by
    by_contra hne
    have hkY : p.getVert k ∈ Y := (hparity k hk).2 (by omega)
    exact Finset.disjoint_left.mp hbip.1 hkX hkY
  have hodd_of_Y : ∀ k ≤ p.length, p.getVert k ∈ Y → k % 2 = 1 := fun k hk hkY ↦ by
    by_contra hne
    have hkX : p.getVert k ∈ X := (hparity k hk).1 (by omega)
    exact Finset.disjoint_left.mp hbip.1 hkX hkY
  let A : Finset (Fin n) := univ.filter fun i ↦ G.Adj x (p.getVert (2 * i.val + 1))
  let B : Finset (Fin n) := univ.filter fun i ↦ G.Adj (p.getVert (2 * i.val)) y
  have hcardA : G.degree x = #A := by
    rw [← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (2 * i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have h1 : 2 * i.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have h2 : 2 * j.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have heq := hpath.getVert_injOn h1 h2 hij
      exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      have hwY : w ∈ Y := hbip.isBipartiteWith.mem_of_mem_adj hx hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have hk_odd : k % 2 = 1 := hodd_of_Y k hk hwY
      refine ⟨⟨k / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa [show 2 * (k / 2) + 1 = k by omega] using hw
      · dsimp; congr 1; omega
  have hcardB : G.degree y = #B := by
    rw [← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (2 * i.val))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have h1 : 2 * i.val ∈ {k | k ≤ p.length} := by dsimp; omega
      have h2 : 2 * j.val ∈ {k | k ≤ p.length} := by dsimp; omega
      have heq := hpath.getVert_injOn h1 h2 hij
      exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      have hwX : w ∈ X := hbip.isBipartiteWith.mem_of_mem_adj' hy hw.symm
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have hk_even : k % 2 = 0 := heven_of_X k hk hwX
      refine ⟨⟨k / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa [show 2 * (k / 2) = k by omega] using hw.symm
      · dsimp; congr 1; omega
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ n := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin n)
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨i, hiAB⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hiAB
  set k := 2 * i.val
  have hk_le : k ≤ p.length := by dsimp [k]; omega
  have hkp1_le : k + 1 ≤ p.length := by dsimp [k]; omega
  have hdisj : (p.take k).support.Disjoint (p.drop (k + 1)).support := by
    have hnd := hpath.support_nodup
    rw [← List.take_append_drop (k + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ
    rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hkp1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(x, p.getVert (k + 1)) ≠ s(y, p.getVert k) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨hxy_eq, _⟩ | ⟨hx_eq, hy_eq⟩
    · exact Finset.disjoint_left.mp hbip.1 hx (hxy_eq ▸ hy)
    · have hk0 := (hpath.getVert_eq_start_iff hk_le).mp hx_eq.symm
      have hkp1 := (hpath.getVert_eq_end_iff hkp1_le).mp hy_eq
      omega
  let cyc : G.Walk x x := Walk.cons hiAB.1.2
    ((p.drop (k + 1)).append (Walk.cons hiAB.2.2.symm (p.take k).reverse))
  have hcyc : cyc.IsCycle :=
    (hpath.take k).isCycle_cons_append_cons_reverse (hpath.drop (k + 1)) hdisj
      hiAB.1.2 hiAB.2.2.symm hne_sym
  have hcyc_len : cyc.length = Fintype.card V := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have hmin : k ⊓ p.length = k := Nat.min_eq_left hk_le
    omega
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩).isHamiltonian

private lemma isHamiltonian_sup_edge_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n : ℕ} (hn : 2 ≤ n)
    (hbip : IsBalancedBipartite G X Y) (hXn : X.card = n) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (hdeg : n + 1 ≤ G.degree x + G.degree y) (hH : (G ⊔ edge x y).IsHamiltonian) :
    G.IsHamiltonian := by
  have hV3 : 3 ≤ Fintype.card V := by rw [hbip.card_univ, hXn]; omega
  rcases isHamiltonian_or_exists_walk_of_sup_edge hV3 hH with hG | ⟨p, hp⟩
  · exact hG
  · exact isHamiltonian_of_bipartite_walk_degree_sum hn hbip hXn hx hy hdeg p hp

private lemma isHamiltonian_of_complete_between_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {n : ℕ} (hn : 2 ≤ n)
    (hbip : IsBalancedBipartite G X Y) (hXn : X.card = n)
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    G.IsHamiltonian := by
  have hYn : Y.card = n := hbip.2.2.1.symm.trans hXn
  have hVcard : Fintype.card V = 2 * n := hbip.card_univ.trans (by omega)
  have hV3 : 3 ≤ Fintype.card V := by omega
  rw [isHamiltonian_iff_cycleGraph_isContained hV3, hVcard]
  let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXn])).symm
  let eY : Fin n ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYn])).symm
  let f : Fin (2 * n) → V := fun k ↦
    if k.val % 2 = 0 then (eX ⟨k.val / 2, by omega⟩).1 else (eY ⟨k.val / 2, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq : (⟨i.val / 2, by omega⟩ : Fin n) = ⟨j.val / 2, by omega⟩ :=
        eX.injective (Subtype.ext hij)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij ▸ (eX ⟨i.val / 2, by omega⟩).2)
        (Finset.disjoint_right.mp hbip.1 (eY ⟨j.val / 2, by omega⟩).2)
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij.symm ▸ (eX ⟨j.val / 2, by omega⟩).2)
        (Finset.disjoint_right.mp hbip.1 (eY ⟨i.val / 2, by omega⟩).2)
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq : (⟨i.val / 2, by omega⟩ : Fin n) = ⟨j.val / 2, by omega⟩ :=
        eY.injective (Subtype.ext hij)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  refine ⟨⟨f, fun {i j} hadj ↦ ?_⟩, hf_inj⟩
  rw [cycleGraph_adj'] at hadj
  have hparity : i.val % 2 ≠ j.val % 2 := by
    rcases hadj with h | h
    · by_cases hle : j ≤ i
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h; omega
    · by_cases hle : i ≤ j
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h; omega
  dsimp [f]
  by_cases hi : i.val % 2 = 0
  · have hj : j.val % 2 ≠ 0 := by omega
    simp only [hi, hj, ↓reduceIte]
    exact hcomp _ (eX ⟨i.val / 2, by omega⟩).2 _ (eY ⟨j.val / 2, by omega⟩).2
  · have hj : j.val % 2 = 0 := by omega
    simp only [hi, hj, ↓reduceIte]
    exact (hcomp _ (eX ⟨j.val / 2, by omega⟩).2 _ (eY ⟨i.val / 2, by omega⟩).2).symm

private lemma edgeFinset_card_le_of_bipartite_not_adj_degree_sum_le {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V} {n δ : ℕ}
    (hbip : IsBalancedBipartite H X Y) (hXn : X.card = n) (hmin : δ ≤ H.minDegree)
    {x y : V} (hy : y ∈ Y) (hsum_le : H.degree x + H.degree y ≤ n)
    (hdeg_le : H.degree x ≤ H.degree y)
    (hmax : ∀ u ∈ X, ∀ v ∈ Y, ¬ H.Adj u v → H.degree u + H.degree v ≤ H.degree x + H.degree y) :
    H.edgeFinset.card ≤ n * (n - δ) + δ ^ 2 := by
  have hYn : Y.card = n := hbip.2.2.1.symm.trans hXn
  have hdeg_x_ge : δ ≤ H.degree x := hmin.trans (H.minDegree_le_degree x)
  let Ny : Finset V := H.neighborFinset y
  have hNy_sub : Ny ⊆ X := isBipartiteWith_neighborFinset_subset' hbip.isBipartiteWith hy
  have hNy_card : Ny.card = H.degree y := H.card_neighborFinset_eq_degree y
  have hX_split : H.edgeFinset.card =
      (∑ u ∈ X \ Ny, H.degree u) + (∑ u ∈ Ny, H.degree u) := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip.isBipartiteWith,
      ← sum_sdiff hNy_sub, add_comm]
  have hsum1 : ∑ u ∈ X \ Ny, H.degree u ≤ (n - H.degree y) * H.degree x := by
    calc ∑ u ∈ X \ Ny, H.degree u
        ≤ ∑ _u ∈ X \ Ny, H.degree x := sum_le_sum fun u hu ↦ by
          rw [mem_sdiff] at hu
          have hnot : ¬ H.Adj u y := fun hadj ↦ hu.2 ((mem_neighborFinset H y u).mpr hadj.symm)
          have hm := hmax u hu.1 y hy hnot
          omega
      _ = (X \ Ny).card * H.degree x := by rw [sum_const, smul_eq_mul]
      _ = (n - H.degree y) * H.degree x := by
          rw [card_sdiff_of_subset hNy_sub, hXn, hNy_card]
  have hsum2 : ∑ u ∈ Ny, H.degree u ≤ H.degree y * n := by
    calc ∑ u ∈ Ny, H.degree u
        ≤ ∑ _u ∈ Ny, n := sum_le_sum fun u hu ↦ by
          simpa only [hYn] using isBipartiteWith_degree_le hbip.isBipartiteWith (hNy_sub hu)
      _ = H.degree y * n := by rw [sum_const, hNy_card, smul_eq_mul]
  rw [hX_split]
  have hbound : (n - H.degree y) * H.degree x + H.degree y * n ≤ n * (n - δ) + δ ^ 2 := by
    zify [show H.degree y ≤ n by omega, show δ ≤ n by omega]
    nlinarith
  omega

/-- **Moon–Moser (1963) Hamiltonian theorem for balanced bipartite graphs**: if `G` is a balanced
bipartite graph on `2 * n` vertices (`X.card = Y.card = n`) with `1 ≤ δ`, `2 * δ ≤ n`,
`δ ≤ G.minDegree`, and `n * (n - δ) + δ ^ 2 < G.edgeFinset.card`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_moon_moser {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδn : 2 * δ ≤ n) (hbip : IsBalancedBipartite G X Y) (hXn : X.card = n)
    (hmin : δ ≤ G.minDegree) (hedge : n * (n - δ) + δ ^ 2 < G.edgeFinset.card) :
    G.IsHamiltonian := by
  have hn : 2 ≤ n := by omega
  have hVcard : Fintype.card V = 2 * n := by rw [hbip.card_univ, hXn]
  suffices haux : ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      IsBalancedBipartite H X Y → δ ≤ H.minDegree → n * (n - δ) + δ ^ 2 < H.edgeSet.ncard →
      (Fintype.card V).choose 2 - H.edgeSet.ncard ≤ k → H.IsHamiltonian by
    have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← coe_edgeFinset G, Set.ncard_coe_finset]
    exact haux _ G hbip hmin (by omega) le_rfl
  intro k
  induction k with
  | zero =>
    intro H _ _ _ _ hdiff
    have hnc : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← coe_edgeFinset H, Set.ncard_coe_finset]
    have hle_top : (Fintype.card V).choose 2 ≤ H.edgeFinset.card := by omega
    have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 :=
      card_edgeFinset_top_eq_card_choose_two
    have heq_set : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)
    have htop : H = ⊤ := edgeFinset_inj.mp heq_set
    exact htop ▸ isHamiltonian_top (by omega)
  | succ k ih =>
    intro H _ hHbip hHmin hHedge hdiff
    have hnc : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← coe_edgeFinset H, Set.ncard_coe_finset]
    by_cases hex : ∃ x ∈ X, ∃ y ∈ Y, ¬ H.Adj x y ∧ n + 1 ≤ H.degree x + H.degree y
    · obtain ⟨x, hx, y, hy, hnot, hdeg⟩ := hex
      let H' := H ⊔ edge x y
      let _ : DecidableRel H'.Adj := Classical.decRel H'.Adj
      have hxny : x ≠ y := fun h ↦ Finset.disjoint_left.mp hHbip.1 hx (h ▸ hy)
      have hlt : H < H' := H.lt_sup_edge x y hxny hnot
      have hlt_ncard : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr hlt)
      have hmax_ncard : H'.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
        rw [← coe_edgeFinset H', Set.ncard_coe_finset]
        exact H'.card_edgeFinset_le_card_choose_two
      have hH' : H'.IsHamiltonian := ih H' (hHbip.sup_edge hx hy)
        (hHmin.trans (minDegree_le_minDegree le_sup_left)) (hHedge.trans hlt_ncard) (by omega)
      exact isHamiltonian_sup_edge_of_bipartite hn hHbip hXn hx hy hdeg hH'
    · push Not at hex
      by_cases hcomp : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y
      · exact isHamiltonian_of_complete_between_bipartite hn hHbip hXn hcomp
      · push Not at hcomp
        obtain ⟨x₀, hx₀, y₀, hy₀, hnot₀⟩ := hcomp
        let P : Finset (V × V) := (X ×ˢ Y).filter fun p ↦ ¬ H.Adj p.1 p.2
        have hPne : P.Nonempty := ⟨(x₀, y₀), mem_filter.mpr ⟨mem_product.mpr ⟨hx₀, hy₀⟩, hnot₀⟩⟩
        obtain ⟨p, hpP, hp_max⟩ := P.exists_max_image (fun p ↦ H.degree p.1 + H.degree p.2) hPne
        rw [mem_filter, mem_product] at hpP
        have hmax_all : ∀ u ∈ X, ∀ v ∈ Y, ¬ H.Adj u v →
            H.degree u + H.degree v ≤ H.degree p.1 + H.degree p.2 :=
          fun u hu v hv hnot ↦ hp_max (u, v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hnot⟩)
        have hsum_le : H.degree p.1 + H.degree p.2 ≤ n := by
          have := hex p.1 hpP.1.1 p.2 hpP.1.2 hpP.2
          omega
        have hle_edge : H.edgeFinset.card ≤ n * (n - δ) + δ ^ 2 := by
          rcases le_total (H.degree p.1) (H.degree p.2) with hdeg_le | hdeg_le
          · exact edgeFinset_card_le_of_bipartite_not_adj_degree_sum_le hHbip hXn hHmin
              hpP.1.2 hsum_le hdeg_le hmax_all
          · have hYn : Y.card = n := hHbip.2.2.1.symm.trans hXn
            refine edgeFinset_card_le_of_bipartite_not_adj_degree_sum_le hHbip.symm hYn hHmin
              hpP.1.1 (by omega) hdeg_le fun u hu v hv hnot ↦ ?_
            have := hmax_all v hv u hu (fun h ↦ hnot h.symm)
            omega
        omega

/-- The extremal balanced bipartite graph $B_{n,\delta}$ on `2 * n` vertices (for `δ ≤ n`),
with bipartition `(V₁ ∪ V₂, U₁ ∪ U₂)` where `|V₁| = |U₁| = δ` and `|V₂| = |U₂| = n - δ`,
joining all pairs between `V₁ ∪ V₂` and `U₁ ∪ U₂` except those between `V₁` and `U₂`. -/
def bipartiteExtremal (n δ : ℕ) :
    SimpleGraph ((Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr y => x.isRight ∨ y.isLeft
    | Sum.inr y, Sum.inl x => x.isRight ∨ y.isLeft
    | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> simp
  loopless.irrefl u := by cases u <;> simp

/-- Definitional expansion of `bipartiteExtremal`. -/
theorem bipartiteExtremal_def (n δ : ℕ) :
    bipartiteExtremal n δ =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl x, Sum.inr y => x.isRight ∨ y.isLeft
          | Sum.inr y, Sum.inl x => x.isRight ∨ y.isLeft
          | _, _ => False
        symm.symm := fun u v ↦ by cases u <;> cases v <;> simp
        loopless.irrefl := fun u ↦ by cases u <;> simp } :=
  rfl

/-- Adjacency characterization of `bipartiteExtremal`. -/
@[simp, grind =]
theorem bipartiteExtremal_adj (n δ : ℕ)
    (u v : (Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) :
    (bipartiteExtremal n δ).Adj u v ↔ match u, v with
      | Sum.inl x, Sum.inr y => x.isRight ∨ y.isLeft
      | Sum.inr y, Sum.inl x => x.isRight ∨ y.isLeft
      | _, _ => False :=
  Iff.rfl

/-- Decidable adjacency instance for `bipartiteExtremal`. -/
instance instDecidableRelBipartiteExtremal (n δ : ℕ) :
    DecidableRel (bipartiteExtremal n δ).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [bipartiteExtremal] <;> infer_instance

/-- `bipartiteExtremal n δ` is balanced bipartite with parts `univ.image Sum.inl` and
`univ.image Sum.inr`. -/
theorem bipartiteExtremal_isBalancedBipartite (n δ : ℕ) :
    IsBalancedBipartite (bipartiteExtremal n δ) (univ.image Sum.inl) (univ.image Sum.inr) := by
  refine ⟨?_, ?_, ?_, fun u v huv ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, h⟩ := mem_image.mp hb
    exact Sum.inr_ne_inl h
  · ext a
    cases a with
    | inl x => simp
    | inr y => simp
  · rw [card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]
  · cases u <;> cases v <;> simp_all [bipartiteExtremal_adj]

/-- For `δ ≤ n`, `bipartiteExtremal n δ` has exactly `n * (n - δ) + δ ^ 2` edges. -/
theorem card_edgeFinset_bipartiteExtremal {n δ : ℕ} (hδ : δ ≤ n) :
    (bipartiteExtremal n δ).edgeFinset.card = n * (n - δ) + δ ^ 2 := by
  have hbip := bipartiteExtremal_isBalancedBipartite n δ
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip.isBipartiteWith,
    sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h), Fintype.sum_sum_type]
  have hdeg1 : ∀ i : Fin δ, (bipartiteExtremal n δ).degree (Sum.inl (Sum.inl i)) = δ := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hnb : (bipartiteExtremal n δ).neighborFinset (Sum.inl (Sum.inl i)) =
        univ.image (Sum.inr ∘ Sum.inl) := by
      ext v
      rcases v with (a | a) | (b | b) <;> simp [bipartiteExtremal_adj]
    rw [hnb, card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
      card_univ, Fintype.card_fin]
  have hdeg2 : ∀ i : Fin (n - δ), (bipartiteExtremal n δ).degree (Sum.inl (Sum.inr i)) = n := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hnb : (bipartiteExtremal n δ).neighborFinset (Sum.inl (Sum.inr i)) =
        univ.image Sum.inr := by
      ext v
      rcases v with (a | a) | (b | b) <;> simp [bipartiteExtremal_adj]
    rw [hnb, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  simp_rw [hdeg1, hdeg2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- For `1 ≤ δ` and `2 * δ ≤ n`, `bipartiteExtremal n δ` has minimum degree `δ`. -/
theorem minDegree_bipartiteExtremal {n δ : ℕ} (hδ1 : 1 ≤ δ) (hδn : 2 * δ ≤ n) :
    (bipartiteExtremal n δ).minDegree = δ := by
  have hdeg_v1 : (bipartiteExtremal n δ).degree (Sum.inl (Sum.inl ⟨0, hδ1⟩)) = δ := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (bipartiteExtremal n δ).neighborFinset (Sum.inl (Sum.inl ⟨0, hδ1⟩)) =
        univ.image (Sum.inr ∘ Sum.inl) := by
      ext v
      rcases v with (a | a) | (b | b) <;> simp [bipartiteExtremal_adj]
    rw [hnb, card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
      card_univ, Fintype.card_fin]
  apply le_antisymm
  · calc (bipartiteExtremal n δ).minDegree
        ≤ (bipartiteExtremal n δ).degree (Sum.inl (Sum.inl ⟨0, hδ1⟩)) := minDegree_le_degree _ _
      _ = δ := hdeg_v1
  · have : Nonempty ((Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) :=
      ⟨Sum.inl (Sum.inl ⟨0, hδ1⟩)⟩
    refine le_minDegree_of_forall_le_degree _ δ fun v ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    rcases v with (i | i) | (j | j)
    · have hsub : univ.image (Sum.inr ∘ Sum.inl) ⊆
          (bipartiteExtremal n δ).neighborFinset (Sum.inl (Sum.inl i)) := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hw
        simp [bipartiteExtremal_adj]
      have hc := card_le_card hsub
      rwa [card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
        card_univ, Fintype.card_fin] at hc
    · have hsub : univ.image (Sum.inr ∘ Sum.inl) ⊆
          (bipartiteExtremal n δ).neighborFinset (Sum.inl (Sum.inr i)) := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hw
        simp [bipartiteExtremal_adj]
      have hc := card_le_card hsub
      rwa [card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
        card_univ, Fintype.card_fin] at hc
    · have hsub : univ.image (Sum.inl ∘ Sum.inl) ⊆
          (bipartiteExtremal n δ).neighborFinset (Sum.inr (Sum.inl j)) := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hw
        simp [bipartiteExtremal_adj]
      have hc := card_le_card hsub
      rwa [card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
        card_univ, Fintype.card_fin] at hc
    · have hsub : univ.image (Sum.inl ∘ Sum.inr) ⊆
          (bipartiteExtremal n δ).neighborFinset (Sum.inr (Sum.inr j)) := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hw
        simp [bipartiteExtremal_adj]
      have hc := card_le_card hsub
      rw [card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective),
        card_univ, Fintype.card_fin] at hc
      omega

/-- For `1 ≤ δ` and `2 * δ ≤ n`, `bipartiteExtremal n δ` is not Hamiltonian, witnessing the
sharpness of the Moon–Moser edge bound. -/
theorem not_isHamiltonian_bipartiteExtremal {n δ : ℕ} (hδ1 : 1 ≤ δ) (hδn : 2 * δ ≤ n) :
    ¬ (bipartiteExtremal n δ).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card ((Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let S : Finset ((Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) :=
    univ.image (Sum.inl ∘ Sum.inl)
  let T : Finset ((Fin δ ⊕ Fin (n - δ)) ⊕ (Fin δ ⊕ Fin (n - δ))) :=
    univ.image (Sum.inr ∘ Sum.inl)
  refine not_isHamiltonian_of_neighbor_subset hcard (S := S) (T := T)
    ⟨Sum.inl (Sum.inl ⟨0, hδ1⟩), mem_image_of_mem _ (mem_univ _)⟩ ?_ ?_
  · intro u hu v huv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    rcases v with (a | a) | (b | b)
    · simp [bipartiteExtremal_adj] at huv
    · simp [bipartiteExtremal_adj] at huv
    · exact mem_image_of_mem _ (mem_univ b)
    · simp [bipartiteExtremal_adj] at huv
  · right
    have hST : T.card = S.card := by
      simp only [S, T]
      rw [card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
        card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
        card_univ, Fintype.card_fin]
    refine ⟨hST, Sum.inl (Sum.inr ⟨0, by omega⟩), ?_, ?_⟩
    · simp [S]
    · simp [T]

end MoonMoser

end Papers.arxiv_2109_01973
