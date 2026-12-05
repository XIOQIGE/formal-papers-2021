module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2104_01288.Polynomials
public import Papers.arxiv_2104_01288.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster-Join Graphs, Extremal Families, and Equitable Quotient Spectra

This module develops the core graph family `K_s ∨ (K_{a_0} ∪ ⋯ ∪ K_{a_{q-1}})`, the extremal
Section 3 graph families `G''`, `G'''`, `G''''`, `G'''''`, and their equitable quotient matrices
and spectral radii from Chang Liu and Jianping Li, *Distance signless Laplacian spectral radius
and perfect matching in graphs and bipartite graphs* (`arXiv:2104.01288`).

## Main declarations

- **Disjoint cliques and cluster-join graphs**: `disjointCliques`, `disjointCliques_def`,
  `disjointCliques_adj`, `clusterJoin`, `clusterJoin_def`, `clusterJoin_adj_inl`,
  `clusterJoin_adj_inr`, `clusterJoin_adj_inl_inr`, `clusterJoin_adj_inr_inl`, `clusterJoin_adj`,
  `card_clusterJoinVert`, `clusterJoinIsoOfEq`, `connected_clusterJoin`, `dist_clusterJoin`,
  `dist_le_two_clusterJoin`, `transmission_clusterJoin_inl`, `transmission_clusterJoin_inr`.
- **Section 3 extremal families**: `doublePrimeSizes`, `doublePrimeGraph`, `triplePrimeGraph`,
  `fourPrimeGraph`, `fivePrimeGraph`, `triplePrimeIsoFivePrime`.
- **Equitable partitions and exact spectra**: `doublePrimePartition`,
  `isEquitablePartition_doublePrimeGraph`,
  `rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph`,
  `charpoly_doublePrimeQuotient_triple`, `isGreatest_cubicThetaPoly_triplePrimeGraph`,
  `distSignlessLapSpectralRadius_triplePrimeGraph_eq_sSup`,
  `theta_lt_distSignlessLapSpectralRadius_triplePrimeGraph`,
  `distSignlessLapSpectralRadius_fourPrimeGraph`, `fivePrimePartition`, `fivePrimeQuotient`,
  `isEquitablePartition_fivePrimeGraph`, `charpoly_fivePrimeQuotient`,
  `distSignlessLapSpectralRadius_fivePrimeGraph`.

## Source correspondence

Corresponds to the cluster-join definitions and quotient spectral radius calculations in
Section 3 (``) of `main.tex`:
- Cluster-join graph `G' = K_s ∨ (K_{n_1} ∪ ⋯ ∪ K_{n_q})`: `clusterJoin`.
- Extremal graph `G'' = K_s ∨ (K_{n-s-q+1} ∪ \overline{K_{q-1}})`, quotient matrix, and
  determinant bound at `2n - s - 4 + rLower`: `doublePrimeGraph`,
  `isEquitablePartition_doublePrimeGraph`,
  `rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph`.
- Extremal graphs `G'''`, `G''''`, `G'''''` and their spectral radii against `θ(n)` and
  `bipartiteCliqueThreshold n`: `triplePrimeGraph`, `fourPrimeGraph`, `fivePrimeGraph`,
  `theta_lt_distSignlessLapSpectralRadius_triplePrimeGraph`,
  `distSignlessLapSpectralRadius_fourPrimeGraph`,
  `distSignlessLapSpectralRadius_fivePrimeGraph`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Polynomial

namespace Papers.arxiv_2104_01288

open SimpleGraph

/-! ### 1. Disjoint Cliques and Cluster-Join Graphs -/

section ClusterJoinCore

/-- Disjoint union of cliques `K_{a_0} ∪ ⋯ ∪ K_{a_{q-1}}` on `Σ i : Fin q, Fin (a i)`. -/
def disjointCliques {q : ℕ} (a : Fin q → ℕ) : SimpleGraph (Σ i : Fin q, Fin (a i)) where
  Adj x y := x.1 = y.1 ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of adjacency in `disjointCliques`. -/
theorem disjointCliques_def {q : ℕ} (a : Fin q → ℕ) :
    (disjointCliques a).Adj = fun x y ↦ x.1 = y.1 ∧ x ≠ y := rfl

/-- Adjacency characterization in `disjointCliques`. -/
@[simp, grind =]
theorem disjointCliques_adj {q : ℕ} (a : Fin q → ℕ) (x y : Σ i : Fin q, Fin (a i)) :
    (disjointCliques a).Adj x y ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

/-- Decidability of adjacency in `disjointCliques`. -/
instance instDecidableRelDisjointCliquesAdj {q : ℕ} (a : Fin q → ℕ) :
    DecidableRel (disjointCliques a).Adj :=
  fun x y ↦ decidable_of_iff' (x.1 = y.1 ∧ x ≠ y) (disjointCliques_adj a x y)

/-- The cluster-join graph `K_s ∨ (K_{a_0} ∪ ⋯ ∪ K_{a_{q-1}})` on
`Fin s ⊕ Σ i : Fin q, Fin (a i)`. -/
def clusterJoin (s : ℕ) {q : ℕ} (a : Fin q → ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : Fin q, Fin (a i)) :=
  (⊤ : SimpleGraph (Fin s)).join (disjointCliques a)

/-- Definitional unfolding of `clusterJoin`. -/
theorem clusterJoin_def (s : ℕ) {q : ℕ} (a : Fin q → ℕ) :
    clusterJoin s a = (⊤ : SimpleGraph (Fin s)).join (disjointCliques a) := rfl

/-- Adjacency between two left-summand vertices in `clusterJoin`. -/
@[simp, grind =]
theorem clusterJoin_adj_inl {s q : ℕ} {a : Fin q → ℕ} {u v : Fin s} :
    (clusterJoin s a).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

/-- Adjacency between two right-summand vertices in `clusterJoin`. -/
@[simp, grind =]
theorem clusterJoin_adj_inr {s q : ℕ} {a : Fin q → ℕ} {x y : Σ i : Fin q, Fin (a i)} :
    (clusterJoin s a).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

/-- Every left-summand vertex is adjacent to every right-summand vertex in `clusterJoin`. -/
@[simp, grind .]
theorem clusterJoin_adj_inl_inr {s q : ℕ} {a : Fin q → ℕ} (u : Fin s)
    (x : Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).Adj (.inl u) (.inr x) := trivial

/-- Every right-summand vertex is adjacent to every left-summand vertex in `clusterJoin`. -/
@[simp, grind .]
theorem clusterJoin_adj_inr_inl {s q : ℕ} {a : Fin q → ℕ} (x : Σ i : Fin q, Fin (a i))
    (u : Fin s) :
    (clusterJoin s a).Adj (.inr x) (.inl u) := trivial

/-- Full case-split adjacency characterization for `clusterJoin`. -/
@[grind =]
theorem clusterJoin_adj {s q : ℕ} {a : Fin q → ℕ}
    {x y : Fin s ⊕ Σ i : Fin q, Fin (a i)} :
    (clusterJoin s a).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v
      | .inr a, .inr b => a.1 = b.1 ∧ a ≠ b
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True := by
  cases x <;> cases y <;> simp

/-- Vertex cardinality of `clusterJoin s a`. -/
theorem card_clusterJoinVert (s : ℕ) {q : ℕ} (a : Fin q → ℕ) :
    Fintype.card (Fin s ⊕ Σ i : Fin q, Fin (a i)) = s + ∑ i : Fin q, a i := by
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

/-- Equal component-size functions induce isomorphic cluster-join graphs. -/
def clusterJoinIsoOfEq {s q : ℕ} {a b : Fin q → ℕ} (h : a = b) :
    clusterJoin s a ≃g clusterJoin s b where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin s))
    (Equiv.sigmaCongrRight fun i ↦ finCongr (congrFun h i))
  map_rel_iff' {x y} := by subst h; cases x <;> cases y <;> simp

/-- Whenever `1 ≤ s`, the cluster-join graph `clusterJoin s a` is connected. -/
theorem connected_clusterJoin {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s) :
    (clusterJoin s a).Connected := by
  let w₀ : Fin s ⊕ Σ i : Fin q, Fin (a i) := .inl ⟨0, hs⟩
  have hreach : ∀ x : Fin s ⊕ Σ i : Fin q, Fin (a i), (clusterJoin s a).Reachable w₀ x := by
    intro x
    cases x with
    | inl u =>
        by_cases hu : u = ⟨0, hs⟩
        · subst hu; exact Reachable.rfl
        · exact Adj.reachable (by simp [w₀, ne_comm.mp hu])
    | inr z => exact Adj.reachable (by simp [w₀])
  have : Nonempty (Fin s ⊕ Σ i : Fin q, Fin (a i)) := ⟨w₀⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Distance between two left-summand vertices in `clusterJoin s a`. -/
theorem dist_clusterJoin_inl_inl {s q : ℕ} {a : Fin q → ℕ} (u v : Fin s) :
    (clusterJoin s a).dist (.inl u) (.inl v) = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : (clusterJoin s a).Adj (.inl u) (.inl v) := by simp [huv]
    simp [huv, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

/-- Distance from a left-summand vertex to a right-summand vertex in `clusterJoin s a`. -/
theorem dist_clusterJoin_inl_inr {s q : ℕ} {a : Fin q → ℕ} (u : Fin s)
    (x : Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).dist (.inl u) (.inr x) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)

/-- Distance from a right-summand vertex to a left-summand vertex in `clusterJoin s a`. -/
theorem dist_clusterJoin_inr_inl {s q : ℕ} {a : Fin q → ℕ}
    (x : Σ i : Fin q, Fin (a i)) (u : Fin s) :
    (clusterJoin s a).dist (.inr x) (.inl u) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)

/-- Distance between two right-summand vertices in `clusterJoin s a` (`1 ≤ s`). -/
theorem dist_clusterJoin_inr_inr {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    (x y : Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).dist (.inr x) (.inr y) =
      if x.1 = y.1 then (if x = y then 0 else 1) else 2 := by
  have hconn := connected_clusterJoin (a := a) hs
  by_cases hij : x.1 = y.1
  · by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hij, ↓reduceIte, hxy]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [hij, hxy])
  · simp only [hij, ↓reduceIte]
    have hne : (.inr x : Fin s ⊕ Σ i : Fin q, Fin (a i)) ≠ .inr y := fun h ↦
      hij (congrArg Sigma.fst (Sum.inr.inj h))
    have hgt1 : 1 < (clusterJoin s a).dist (.inr x) (.inr y) :=
      hconn.one_lt_dist_of_ne_of_not_adj hne (by simp [hij])
    let hwalk : (clusterJoin s a).Walk (.inr x) (.inr y) :=
      Walk.cons (clusterJoin_adj_inr_inl x ⟨0, hs⟩)
        (Walk.cons (clusterJoin_adj_inl_inr ⟨0, hs⟩ y) Walk.nil)
    have hle2 : (clusterJoin s a).dist (.inr x) (.inr y) ≤ 2 := (clusterJoin s a).dist_le hwalk
    omega

/-- Complete case-split distance formula in `clusterJoin s a` when `1 ≤ s`. -/
theorem dist_clusterJoin {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    (u v : Fin s ⊕ Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).dist u v =
      match u, v with
      | .inl a, .inl b => if a = b then 0 else 1
      | .inl _, .inr _ => 1
      | .inr _, .inl _ => 1
      | .inr x, .inr y => if x.1 = y.1 then (if x = y then 0 else 1) else 2 := by
  cases u with
  | inl a => cases v with
    | inl b => exact dist_clusterJoin_inl_inl a b
    | inr y => exact dist_clusterJoin_inl_inr a y
  | inr x => cases v with
    | inl b => exact dist_clusterJoin_inr_inl x b
    | inr y => exact dist_clusterJoin_inr_inr hs x y

/-- Every pairwise distance in `clusterJoin s a` (`1 ≤ s`) is at most `2`. -/
theorem dist_le_two_clusterJoin {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    (u v : Fin s ⊕ Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).dist u v ≤ 2 := by
  rw [dist_clusterJoin hs]
  cases u <;> cases v <;> dsimp only <;> first | omega | (split_ifs <;> omega)

/-- Distance `2` between right-summand vertices in distinct cliques of `clusterJoin s a`. -/
theorem dist_clusterJoin_inr_inr_of_ne {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    {x y : Σ i : Fin q, Fin (a i)} (h : x.1 ≠ y.1) :
    (clusterJoin s a).dist (.inr x) (.inr y) = 2 := by
  rw [dist_clusterJoin_inr_inr hs]; simp [h]

/-- Distance `1` between distinct right-summand vertices in the same clique of `clusterJoin s a`. -/
theorem dist_clusterJoin_inr_inr_of_eq_ne {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    {x y : Σ i : Fin q, Fin (a i)} (h1 : x.1 = y.1) (h2 : x ≠ y) :
    (clusterJoin s a).dist (.inr x) (.inr y) = 1 := by
  rw [dist_clusterJoin_inr_inr hs]; simp [h1, h2]

private lemma dsl_clusterJoin_inl_inl {s q : ℕ} {a : Fin q → ℕ} {u v : Fin s} (h : u ≠ v) :
    (clusterJoin s a).distSignlessLapMatrix ℝ (.inl u) (.inl v) = 1 := by
  rw [distSignlessLapMatrix_apply_ne _ ℝ (by simp [h])]
  change ((clusterJoin s a).dist (.inl u) (.inl v) : ℝ) = 1
  rw [dist_clusterJoin_inl_inl]; simp [h]

private lemma dsl_clusterJoin_inl_inr {s q : ℕ} {a : Fin q → ℕ} (u : Fin s)
    (x : Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).distSignlessLapMatrix ℝ (.inl u) (.inr x) = 1 := by
  rw [distSignlessLapMatrix_apply_ne _ ℝ (by simp)]
  change ((clusterJoin s a).dist (.inl u) (.inr x) : ℝ) = 1
  rw [dist_clusterJoin_inl_inr]; simp

private lemma dsl_clusterJoin_inr_inl {s q : ℕ} {a : Fin q → ℕ}
    (x : Σ i : Fin q, Fin (a i)) (u : Fin s) :
    (clusterJoin s a).distSignlessLapMatrix ℝ (.inr x) (.inl u) = 1 := by
  rw [distSignlessLapMatrix_apply_ne _ ℝ (by simp)]
  change ((clusterJoin s a).dist (.inr x) (.inl u) : ℝ) = 1
  rw [dist_clusterJoin_inr_inl]; simp

private lemma dsl_clusterJoin_inr_inr_same {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    {x y : Σ i : Fin q, Fin (a i)} (h1 : x.1 = y.1) (h2 : x ≠ y) :
    (clusterJoin s a).distSignlessLapMatrix ℝ (.inr x) (.inr y) = 1 := by
  rw [distSignlessLapMatrix_apply_ne _ ℝ (by simp [h2])]
  change ((clusterJoin s a).dist (.inr x) (.inr y) : ℝ) = 1
  rw [dist_clusterJoin_inr_inr_of_eq_ne hs h1 h2]; simp

private lemma dsl_clusterJoin_inr_inr_ne {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    {x y : Σ i : Fin q, Fin (a i)} (h : x.1 ≠ y.1) :
    (clusterJoin s a).distSignlessLapMatrix ℝ (.inr x) (.inr y) = 2 := by
  have hne : (.inr x : Fin s ⊕ Σ i : Fin q, Fin (a i)) ≠ .inr y := fun heq ↦
    h (congrArg Sigma.fst (Sum.inr.inj heq))
  rw [distSignlessLapMatrix_apply_ne _ ℝ hne]
  change ((clusterJoin s a).dist (.inr x) (.inr y) : ℝ) = 2
  rw [dist_clusterJoin_inr_inr_of_ne hs h]; simp

/-- Transmission of a left-summand vertex in `clusterJoin s a` (`1 ≤ s`). -/
theorem transmission_clusterJoin_inl {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s) (u : Fin s) :
    (clusterJoin s a).transmission (.inl u) = s + ∑ i : Fin q, a i - 1 := by
  classical
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hL : ∑ v : Fin s, (clusterJoin s a).dist (.inl u) (.inl v) = s - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), dist_self, zero_add]
    have hcongr : ∑ v ∈ Finset.univ.erase u, (clusterJoin s a).dist (.inl u) (.inl v) =
        ∑ _v ∈ Finset.univ.erase u, 1 := Finset.sum_congr rfl fun v hv ↦ by
      rw [dist_clusterJoin_inl_inl]; simp [(Finset.mem_erase.mp hv).1.symm]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hR : ∑ x : Σ i : Fin q, Fin (a i), (clusterJoin s a).dist (.inl u) (.inr x) =
      ∑ i : Fin q, a i := by
    simp only [dist_clusterJoin_inl_inr, Finset.sum_const, Finset.card_univ, Fintype.card_sigma,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hL, hR]; omega

/-- Transmission of a right-summand vertex in `clusterJoin s a` (`1 ≤ s`). -/
theorem transmission_clusterJoin_inr {s q : ℕ} {a : Fin q → ℕ} (hs : 1 ≤ s)
    (x : Σ i : Fin q, Fin (a i)) :
    (clusterJoin s a).transmission (.inr x) =
      s + (a x.1 - 1) + 2 * ((∑ i : Fin q, a i) - a x.1) := by
  classical
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hL : ∑ u : Fin s, (clusterJoin s a).dist (.inr x) (.inl u) = s := by
    simp [dist_clusterJoin_inr_inl]
  rcases x with ⟨i, x₀⟩
  have hi_term :
      ∑ z : Fin (a i), (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr ⟨i, z⟩) = a i - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), dist_self, zero_add]
    have hcongr : ∑ z ∈ Finset.univ.erase x₀,
        (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr ⟨i, z⟩) =
        ∑ _z ∈ Finset.univ.erase x₀, 1 := Finset.sum_congr rfl fun z hz ↦ by
      have hxz : x₀ ≠ z := (Finset.mem_erase.mp hz).1.symm
      exact dist_clusterJoin_inr_inr_of_eq_ne hs rfl (fun h ↦ hxz (eq_of_heq (Sigma.mk.inj h).2))
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hother :
      ∑ j ∈ Finset.univ.erase i,
          ∑ z : Fin (a j), (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr ⟨j, z⟩) =
        2 * ((∑ j : Fin q, a j) - a i) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        ∑ z : Fin (a j), (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr ⟨j, z⟩) =
        ∑ j ∈ Finset.univ.erase i, 2 * a j := Finset.sum_congr rfl fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hinner : ∑ z : Fin (a j), (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr ⟨j, z⟩) =
          ∑ _z : Fin (a j), 2 :=
        Finset.sum_congr rfl fun z _ ↦ dist_clusterJoin_inr_inr_of_ne hs hij
      rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hcongr, ← Finset.mul_sum]
    congr 1
    have hsum_er := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) a (Finset.mem_univ i)
    omega
  have hR : ∑ y : Σ j : Fin q, Fin (a j), (clusterJoin s a).dist (.inr ⟨i, x₀⟩) (.inr y) =
      (a i - 1) + 2 * ((∑ j : Fin q, a j) - a i) := by
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      hi_term, hother]
  have hi1 : 1 ≤ a i := Fin.pos x₀
  have hle : a i ≤ ∑ j : Fin q, a j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [hL, hR]
  dsimp only
  omega

end ClusterJoinCore

/-! ### 2. Named Section 3 Graph Families -/

section ExtremalFamilies

/-- Block sizes for `doublePrimeGraph n s q`: block `0` has size `n - s - q + 1`, and all
remaining `q - 1` blocks have size `1`. -/
def doublePrimeSizes (n s q : ℕ) (i : Fin q) : ℕ :=
  if i.1 = 0 then n - s - q + 1 else 1

/-- Definitional unfolding of `doublePrimeSizes`. -/
theorem doublePrimeSizes_def (n s q : ℕ) (i : Fin q) :
    doublePrimeSizes n s q i = if i.1 = 0 then n - s - q + 1 else 1 := rfl

/-- Pointwise evaluation of `doublePrimeSizes`. -/
@[grind =]
theorem doublePrimeSizes_apply (n s q : ℕ) (i : Fin q) :
    doublePrimeSizes n s q i = if i.1 = 0 then n - s - q + 1 else 1 := rfl

/-- Value of `doublePrimeSizes` at index `0`. -/
theorem doublePrimeSizes_zero (n s : ℕ) {q : ℕ} (hq : 0 < q) :
    doublePrimeSizes n s q ⟨0, hq⟩ = n - s - q + 1 := rfl

/-- Value of `doublePrimeSizes` at nonzero indices. -/
theorem doublePrimeSizes_of_ne_zero (n s q : ℕ) {i : Fin q} (hi : i.1 ≠ 0) :
    doublePrimeSizes n s q i = 1 := ite_eq_right (fun h0 ↦ absurd h0 hi)

/-- Sum of `doublePrimeSizes` when `1 ≤ q` and `s + q ≤ n`. -/
theorem sum_doublePrimeSizes {n s q : ℕ} (hq : 1 ≤ q) (hn : s + q ≤ n) :
    ∑ i : Fin q, doublePrimeSizes n s q i = n - s := by
  let i₀ : Fin q := ⟨0, hq⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀ : doublePrimeSizes n s q i₀ = n - s - q + 1 := rfl
  have hrest : ∑ i ∈ Finset.univ.erase i₀, doublePrimeSizes n s q i = q - 1 := by
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, doublePrimeSizes n s q i =
        ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_congr rfl fun i hi ↦ by
      have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      exact doublePrimeSizes_of_ne_zero n s q hne
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hi₀, hrest]; omega

/-- Extremal cluster-join graph `G'' = K_s ∨ (K_{n - s - q + 1} ∪ \overline{K_{q - 1}})`. -/
def doublePrimeGraph (n s q : ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) :=
  clusterJoin s (doublePrimeSizes n s q)

/-- Definitional unfolding of `doublePrimeGraph`. -/
theorem doublePrimeGraph_def (n s q : ℕ) :
    doublePrimeGraph n s q = clusterJoin s (doublePrimeSizes n s q) := rfl

/-- Vertex count of `doublePrimeGraph n s q` when `1 ≤ q` and `s + q ≤ n`. -/
theorem card_doublePrimeVert {n s q : ℕ} (hq : 1 ≤ q) (hn : s + q ≤ n) :
    Fintype.card (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) = n := by
  rw [card_clusterJoinVert, sum_doublePrimeSizes hq hn]; omega

/-- Whenever `1 ≤ s`, `doublePrimeGraph n s q` is connected. -/
theorem connected_doublePrimeGraph {n s q : ℕ} (hs : 1 ≤ s) :
    (doublePrimeGraph n s q).Connected :=
  connected_clusterJoin hs

/-- Extremal cluster-join graph `G''' = K_s ∨ (K_{n - 2s - 1} ∪ \overline{K_{s + 1}})`. -/
def triplePrimeGraph (n s : ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i)) :=
  doublePrimeGraph n s (s + 2)

/-- Definitional unfolding of `triplePrimeGraph`. -/
theorem triplePrimeGraph_def (n s : ℕ) :
    triplePrimeGraph n s = doublePrimeGraph n s (s + 2) := rfl

/-- Whenever `1 ≤ s`, `triplePrimeGraph n s` is connected. -/
theorem connected_triplePrimeGraph {n s : ℕ} (hs : 1 ≤ s) :
    (triplePrimeGraph n s).Connected :=
  connected_doublePrimeGraph hs

/-- Extremal cluster-join graph `G'''' = K_1 ∨ (K_{n - 3} ∪ \overline{K_2})`. -/
def fourPrimeGraph (n : ℕ) :
    SimpleGraph (Fin 1 ⊕ Σ i : Fin 3, Fin (doublePrimeSizes n 1 3 i)) :=
  triplePrimeGraph n 1

/-- Definitional unfolding of `fourPrimeGraph`. -/
theorem fourPrimeGraph_def (n : ℕ) : fourPrimeGraph n = triplePrimeGraph n 1 := rfl

/-- `fourPrimeGraph n` is connected for all `n`. -/
theorem connected_fourPrimeGraph (n : ℕ) : (fourPrimeGraph n).Connected :=
  connected_triplePrimeGraph (by omega)

/-- Extremal complete-bipartite-join graph `G''''' = K_s ∨ \overline{K_{s + 2}}` of order
`2 * s + 2`. -/
def fivePrimeGraph (s : ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i)) :=
  clusterJoin s (fun _ : Fin (s + 2) ↦ 1)

/-- Definitional unfolding of `fivePrimeGraph`. -/
theorem fivePrimeGraph_def (s : ℕ) :
    fivePrimeGraph s = clusterJoin s (fun _ : Fin (s + 2) ↦ 1) := rfl

/-- Whenever `1 ≤ s`, `fivePrimeGraph s` is connected. -/
theorem connected_fivePrimeGraph {s : ℕ} (hs : 1 ≤ s) :
    (fivePrimeGraph s).Connected :=
  connected_clusterJoin hs

/-- At `n = 2 * s + 2`, `triplePrimeGraph (2 * s + 2) s` is isomorphic to `fivePrimeGraph s`. -/
def triplePrimeIsoFivePrime (s : ℕ) :
    triplePrimeGraph (2 * s + 2) s ≃g fivePrimeGraph s :=
  clusterJoinIsoOfEq <| funext fun i ↦ by
    by_cases hi : i.1 = 0 <;> simp [doublePrimeSizes, hi]
    omega

end ExtremalFamilies

/-! ### 3. Equitable Partitions, Quotient Spectra, and Exact Radii -/

section EquitableQuotients

private lemma sum_fin_eq_zero_of_eq_one {m : ℕ} (hm : m = 1) (f : Fin m → ℝ) :
    ∑ y : Fin m, f y = f ⟨0, hm ▸ Nat.zero_lt_one⟩ := by subst hm; simp

/-- Three-block equitable partition of `doublePrimeGraph n s q`:
block `0` is `\overline{K_{q - 1}}`, block `1` is `K_{n - s - q + 1}`, block `2` is `K_s`. -/
def doublePrimePartition (n s q : ℕ) :
    (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) → Fin 3
  | .inl _ => 2
  | .inr ⟨i, _⟩ => if i.1 = 0 then 1 else 0

/-- Definitional unfolding of `doublePrimePartition`. -/
theorem doublePrimePartition_def (n s q : ℕ) :
    doublePrimePartition n s q = fun v ↦
      match v with
      | .inl _ => 2
      | .inr ⟨i, _⟩ => if i.1 = 0 then 1 else 0 := rfl

/-- `doublePrimePartition n s q` is surjective when `1 ≤ s` and `2 ≤ q`. -/
theorem doublePrimePartition_surjective {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) :
    Function.Surjective (doublePrimePartition n s q) := by
  intro b
  fin_cases b
  · exact ⟨.inr ⟨⟨1, by omega⟩, ⟨0, by simp [doublePrimeSizes]⟩⟩, by simp [doublePrimePartition]⟩
  · exact ⟨.inr ⟨⟨0, by omega⟩, ⟨0, by simp [doublePrimeSizes]⟩⟩, by simp [doublePrimePartition]⟩
  · exact ⟨.inl ⟨0, hs⟩, by simp [doublePrimePartition]⟩

private lemma doublePrime_transmission_inl {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hn : s + q ≤ n) (u : Fin s) :
    ((doublePrimeGraph n s q).transmission (.inl u) : ℝ) = (n : ℝ) - 1 := by
  rw [doublePrimeGraph_def, transmission_clusterJoin_inl hs, sum_doublePrimeSizes (by omega) hn]
  have hcast : ((s + (n - s) - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : _ = n)
  linarith

private lemma doublePrime_transmission_inr_zero {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hn : s + q ≤ n) (x : Fin (doublePrimeSizes n s q ⟨0, by omega⟩)) :
    ((doublePrimeGraph n s q).transmission (.inr ⟨⟨0, by omega⟩, x⟩) : ℝ) =
      (n : ℝ) + (q : ℝ) - 2 := by
  rw [doublePrimeGraph_def, transmission_clusterJoin_inr hs, sum_doublePrimeSizes (by omega) hn]
  simp only [doublePrimeSizes_apply, ↓reduceIte]
  have hcast :
      ((s + (n - s - q + 1 - 1) + 2 * (n - s - (n - s - q + 1)) : ℕ) : ℝ) + 2 = n + q := by
    exact_mod_cast (by omega : _ = n + q)
  linarith

private lemma doublePrime_transmission_inr_ne_zero {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hn : s + q ≤ n) {i : Fin q} (hi : i.1 ≠ 0) (x : Fin (doublePrimeSizes n s q i)) :
    ((doublePrimeGraph n s q).transmission (.inr ⟨i, x⟩) : ℝ) =
      2 * (n : ℝ) - (s : ℝ) - 2 := by
  rw [doublePrimeGraph_def, transmission_clusterJoin_inr hs, sum_doublePrimeSizes (by omega) hn]
  simp only [doublePrimeSizes_apply, hi, ↓reduceIte]
  have hcast : ((s + (1 - 1) + 2 * (n - s - 1) : ℕ) : ℝ) + s + 2 = 2 * n := by
    exact_mod_cast (by omega : _ = 2 * n)
  linarith

private lemma sum_filter_doublePrimePartition {n s q : ℕ} (hq : 1 ≤ q)
    (f : (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) → ℝ) (b : Fin 3) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ doublePrimePartition n s q v = b), f v =
      match b with
      | 0 => ∑ i ∈ Finset.univ.erase ⟨0, hq⟩, ∑ x, f (.inr ⟨i, x⟩)
      | 1 => ∑ x, f (.inr ⟨⟨0, hq⟩, x⟩)
      | 2 => ∑ u, f (.inl u) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  let i₀ : Fin q := ⟨0, hq⟩
  fin_cases b <;> dsimp
  · have hL : (∑ u : Fin s, if doublePrimePartition n s q (.inl u) = 0 then f (.inl u) else 0) =
        0 := Finset.sum_eq_zero fun u _ ↦ by simp [doublePrimePartition]
    rw [hL, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (∑ x : Fin (doublePrimeSizes n s q i₀),
        if doublePrimePartition n s q (.inr ⟨i₀, x⟩) = 0 then f (.inr ⟨i₀, x⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [doublePrimePartition, i₀]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    have hne : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
    simp [doublePrimePartition, hne]
  · have hL : (∑ u : Fin s, if doublePrimePartition n s q (.inl u) = 1 then f (.inl u) else 0) =
        0 := Finset.sum_eq_zero fun u _ ↦ by simp [doublePrimePartition]
    rw [hL, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (∑ i ∈ Finset.univ.erase i₀, ∑ x : Fin (doublePrimeSizes n s q i),
        if doublePrimePartition n s q (.inr ⟨i, x⟩) = 1 then f (.inr ⟨i, x⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun x _ ↦ by
        have hne : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
        simp [doublePrimePartition, hne]
    rw [hrest, add_zero]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [doublePrimePartition, i₀]
  · have hR : (∑ i : Fin q, ∑ x : Fin (doublePrimeSizes n s q i),
        if doublePrimePartition n s q (.inr ⟨i, x⟩) = 2 then f (.inr ⟨i, x⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        by_cases hi : i.1 = 0 <;> simp [doublePrimePartition, hi]
    rw [hR, add_zero]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [doublePrimePartition]

private lemma sum_doublePrime_row_inl {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hn : s + q ≤ n)
    (u : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) :
    ∑ v : Fin s, (doublePrimeGraph n s q).distSignlessLapMatrix ℝ u (.inl v) =
      match u with | .inl _ => (n : ℝ) + s - 2 | .inr _ => (s : ℝ) := by
  classical
  cases u with
  | inl u₀ =>
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), distSignlessLapMatrix_apply_eq,
        doublePrime_transmission_inl hs hq hn u₀]
      have hcongr : ∑ v ∈ Finset.univ.erase u₀,
          (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inl u₀) (.inl v) =
          ∑ _v ∈ Finset.univ.erase u₀, (1 : ℝ) := Finset.sum_congr rfl fun v hv ↦
        dsl_clusterJoin_inl_inl (Finset.mem_erase.mp hv).1.symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hs, Nat.cast_one]
      ring
  | inr x₀ =>
      have hcongr : ∑ v : Fin s,
          (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr x₀) (.inl v) =
          ∑ _v : Fin s, (1 : ℝ) := Finset.sum_congr rfl fun v _ ↦ dsl_clusterJoin_inr_inl x₀ v
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_doublePrime_row_inr0 {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hn : s + q ≤ n)
    (u : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) :
    ∑ y : Fin (doublePrimeSizes n s q ⟨0, by omega⟩),
        (doublePrimeGraph n s q).distSignlessLapMatrix ℝ u (.inr ⟨⟨0, by omega⟩, y⟩) =
      match u with
      | .inl _ => (n : ℝ) - s - q + 1
      | .inr ⟨i, _⟩ => if i.1 = 0 then 2 * (n : ℝ) - s - 2 else 2 * ((n : ℝ) - s - q + 1) := by
  classical
  let i₀ : Fin q := ⟨0, by omega⟩
  have hsize : ((doublePrimeSizes n s q i₀ : ℕ) : ℝ) = (n : ℝ) - s - q + 1 := by
    simp only [i₀, doublePrimeSizes_apply, ↓reduceIte]
    have hcast : ((n - s - q + 1 : ℕ) : ℝ) + s + q = n + 1 := by
      exact_mod_cast (by omega : _ = n + 1)
    linarith
  cases u with
  | inl u₀ =>
      have hcongr : ∑ y : Fin (doublePrimeSizes n s q i₀),
          (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inl u₀) (.inr ⟨i₀, y⟩) =
          ∑ _y : Fin (doublePrimeSizes n s q i₀), (1 : ℝ) :=
        Finset.sum_congr rfl fun y _ ↦ dsl_clusterJoin_inl_inr u₀ ⟨i₀, y⟩
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hsize]
  | inr x₀ =>
      rcases x₀ with ⟨i, x₀⟩
      by_cases hi : i.1 = 0
      · have hieq : i = i₀ := Fin.ext hi
        subst hieq
        have hself : (doublePrimeGraph n s q).distSignlessLapMatrix ℝ
            (.inr ⟨i₀, x₀⟩) (.inr ⟨i₀, x₀⟩) = (n : ℝ) + q - 2 := by
          rw [distSignlessLapMatrix_apply_eq]; exact doublePrime_transmission_inr_zero hs hq hn x₀
        have hcongr : ∑ y ∈ Finset.univ.erase x₀,
            (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr ⟨i₀, x₀⟩) (.inr ⟨i₀, y⟩) =
            ∑ _y ∈ Finset.univ.erase x₀, (1 : ℝ) := Finset.sum_congr rfl fun y hy ↦ by
          have hxy : x₀ ≠ y := (Finset.mem_erase.mp hy).1.symm
          exact dsl_clusterJoin_inr_inr_same hs rfl fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2)
        have hsize_ge : 1 ≤ doublePrimeSizes n s q i₀ := by
          change 1 ≤ if i₀.1 = 0 then n - s - q + 1 else 1
          simp [i₀]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), hself, hcongr,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hsize_ge, Nat.cast_one, hsize]
        simp [i₀]; ring
      · have hii₀ : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
        have hcongr : ∑ y : Fin (doublePrimeSizes n s q i₀),
            (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr ⟨i, x₀⟩) (.inr ⟨i₀, y⟩) =
            ∑ _y : Fin (doublePrimeSizes n s q i₀), (2 : ℝ) :=
          Finset.sum_congr rfl fun y _ ↦ dsl_clusterJoin_inr_inr_ne hs hii₀
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsize]
        simp [hi]; ring

private lemma sum_doublePrime_row_inrNe {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hn : s + q ≤ n)
    (u : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) :
    ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ y : Fin (doublePrimeSizes n s q j),
        (doublePrimeGraph n s q).distSignlessLapMatrix ℝ u (.inr ⟨j, y⟩) =
      match u with
      | .inl _ => (q : ℝ) - 1
      | .inr ⟨i, _⟩ => if i.1 = 0 then 2 * ((q : ℝ) - 1) else 2 * (n : ℝ) - s + 2 * q - 6 := by
  classical
  let i₀ : Fin q := ⟨0, by omega⟩
  have hcardNe : ((Finset.univ.erase i₀ : Finset (Fin q)).card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  cases u with
  | inl u₀ =>
      have hcongr : ∑ j ∈ Finset.univ.erase i₀, ∑ y : Fin (doublePrimeSizes n s q j),
          (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inl u₀) (.inr ⟨j, y⟩) =
          ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
        have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        rw [sum_fin_eq_zero_of_eq_one (doublePrimeSizes_of_ne_zero n s q hj0)]
        exact dsl_clusterJoin_inl_inr u₀ ⟨j, _⟩
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hcardNe]
  | inr x₀ =>
      rcases x₀ with ⟨i, x₀⟩
      by_cases hi : i.1 = 0
      · have hieq : i = i₀ := Fin.ext hi
        subst hieq
        have hcongr : ∑ j ∈ Finset.univ.erase i₀, ∑ y : Fin (doublePrimeSizes n s q j),
            (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr ⟨i₀, x₀⟩) (.inr ⟨j, y⟩) =
            ∑ _j ∈ Finset.univ.erase i₀, (2 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          rw [sum_fin_eq_zero_of_eq_one (doublePrimeSizes_of_ne_zero n s q hj0)]
          exact dsl_clusterJoin_inr_inr_ne hs (Finset.mem_erase.mp hj).1.symm
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardNe]; simp [i₀]; ring
      · have hi_mem : i ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨fun h ↦ hi (congrArg Fin.val h), Finset.mem_univ i⟩
        have heq1 : doublePrimeSizes n s q i = 1 := doublePrimeSizes_of_ne_zero n s q hi
        have hdiag : ∑ y : Fin (doublePrimeSizes n s q i),
            (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr ⟨i, x₀⟩) (.inr ⟨i, y⟩) =
            2 * (n : ℝ) - s - 2 := by
          rw [sum_fin_eq_zero_of_eq_one heq1]
          have hx1 := Nat.lt_of_lt_of_eq x₀.2 heq1
          have hx_eq : (⟨0, heq1 ▸ Nat.zero_lt_one⟩ : Fin (doublePrimeSizes n s q i)) = x₀ :=
            Fin.ext (by omega)
          rw [hx_eq, distSignlessLapMatrix_apply_eq]
          exact doublePrime_transmission_inr_ne_zero hs hq hn hi x₀
        have hcongr : ∑ j ∈ (Finset.univ.erase i₀).erase i, ∑ y : Fin (doublePrimeSizes n s q j),
            (doublePrimeGraph n s q).distSignlessLapMatrix ℝ (.inr ⟨i, x₀⟩) (.inr ⟨j, y⟩) =
            ∑ _j ∈ (Finset.univ.erase i₀).erase i, (2 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj_er := Finset.mem_erase.mp hj
            have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj_er.2).1 (Fin.ext h0)
            rw [sum_fin_eq_zero_of_eq_one (doublePrimeSizes_of_ne_zero n s q hj0)]
            exact dsl_clusterJoin_inr_inr_ne hs hj_er.1.symm
        rw [← Finset.add_sum_erase _ _ hi_mem, hdiag, hcongr, Finset.sum_const,
          Finset.card_erase_of_mem hi_mem, nsmul_eq_mul,
          Nat.cast_sub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            omega),
          Nat.cast_one, hcardNe]
        simp [hi]; ring

/-- `doublePrimePartition n s q` is an equitable partition of
`(doublePrimeGraph n s q).distSignlessLapMatrix ℝ` with quotient matrix
`doublePrimeQuotient n s q` when `1 ≤ s`, `2 ≤ q`, and `s + q ≤ n`. -/
theorem isEquitablePartition_doublePrimeGraph {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hn : s + q ≤ n) :
    Matrix.IsEquitablePartition (doublePrimePartition n s q) (doublePrimeQuotient n s q)
      ((doublePrimeGraph n s q).distSignlessLapMatrix ℝ) := by
  intro u b
  rw [sum_filter_doublePrimePartition (by omega)]
  fin_cases b
  · rw [sum_doublePrime_row_inrNe hs hq hn]
    rcases u with u₀ | ⟨i, _⟩
    · simp [doublePrimePartition, doublePrimeQuotient_apply]
    · by_cases hi : i.1 = 0 <;> simp [doublePrimePartition, doublePrimeQuotient_apply, hi]
  · rw [sum_doublePrime_row_inr0 hs hq hn]
    rcases u with u₀ | ⟨i, _⟩
    · simp [doublePrimePartition, doublePrimeQuotient_apply]
    · by_cases hi : i.1 = 0 <;> simp [doublePrimePartition, doublePrimeQuotient_apply, hi]
  · rw [sum_doublePrime_row_inl hs hq hn]
    rcases u with u₀ | ⟨i, _⟩
    · simp [doublePrimePartition, doublePrimeQuotient_apply]
    · by_cases hi : i.1 = 0 <;> simp [doublePrimePartition, doublePrimeQuotient_apply, hi]

/-- Strict spectral radius lower bound for `doublePrimeGraph n s q` via `rLower (n - s - q)`. -/
theorem rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 ≤ q) (hn : s + q + 4 ≤ n) :
    2 * (n : ℝ) - s - 4 + rLower (n - s - q) <
      (doublePrimeGraph n s q).distSignlessLapSpectralRadius :=
  lt_distSignlessLapSpectralRadius_of_det_smul_one_sub_lt_zero
    (connected_doublePrimeGraph hs)
    (doublePrimePartition_surjective hs (by omega))
    (isEquitablePartition_doublePrimeGraph hs (by omega) (by omega))
    (det_rLower_sub_doublePrimeQuotient_lt_zero hs hq hn)

/-- Exact identification of `(doublePrimeQuotient n s (s + 2)).charpoly` with
`cubicThetaPoly n s`. -/
theorem charpoly_doublePrimeQuotient_triple (n s : ℕ) :
    (doublePrimeQuotient n s (s + 2)).charpoly = cubicThetaPoly n s := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, eval_cubicThetaPoly, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    doublePrimeQuotient_apply]
  norm_num [Fin.isValue]
  ring

/-- For `1 ≤ s` and `2 * s + 2 ≤ n`, the spectral radius of `triplePrimeGraph n s` is the
greatest real root of `cubicThetaPoly n s`. -/
theorem isGreatest_cubicThetaPoly_triplePrimeGraph {n s : ℕ} (hs : 1 ≤ s)
    (hn : 2 * s + 2 ≤ n) :
    IsGreatest {x : ℝ | (cubicThetaPoly n s).IsRoot x}
      (triplePrimeGraph n s).distSignlessLapSpectralRadius := by
  have hG := connected_triplePrimeGraph (n := n) hs
  have : Nonempty (Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i)) := hG.nonempty
  have hgreat :
      IsGreatest {μ : ℝ | (doublePrimeQuotient n s (s + 2)).charpoly.IsRoot μ}
        (triplePrimeGraph n s).distSignlessLapSpectralRadius := by
    rw [triplePrimeGraph_def, SimpleGraph.distSignlessLapSpectralRadius_def]
    exact equitable_isGreatest_isRoot_charpoly
      (doublePrimePartition_surjective hs (by omega))
      (isEquitablePartition_doublePrimeGraph hs (by omega) (by omega))
      ((doublePrimeGraph n s (s + 2)).isSymm_distSignlessLapMatrix ℝ)
      (SimpleGraph.distSignlessLapMatrix_nonneg (doublePrimeGraph n s (s + 2)))
  rwa [charpoly_doublePrimeQuotient_triple] at hgreat

/-- Supremum characterization of `(triplePrimeGraph n s).distSignlessLapSpectralRadius` when
`1 ≤ s` and `2 * s + 2 ≤ n`. -/
theorem distSignlessLapSpectralRadius_triplePrimeGraph_eq_sSup {n s : ℕ} (hs : 1 ≤ s)
    (hn : 2 * s + 2 ≤ n) :
    (triplePrimeGraph n s).distSignlessLapSpectralRadius =
      sSup {x : ℝ | (cubicThetaPoly n s).IsRoot x} :=
  (isGreatest_cubicThetaPoly_triplePrimeGraph hs hn).csSup_eq.symm

/-- For `2 ≤ s` and `2 * s + 4 ≤ n`, `theta n < ρ_Q(triplePrimeGraph n s)`. -/
theorem theta_lt_distSignlessLapSpectralRadius_triplePrimeGraph {n s : ℕ}
    (hs : 2 ≤ s) (hn : 2 * s + 4 ≤ n) :
    theta n < (triplePrimeGraph n s).distSignlessLapSpectralRadius := by
  refine lt_distSignlessLapSpectralRadius_of_eval_charpoly_lt_zero
    (connected_triplePrimeGraph (n := n) (by omega))
    (doublePrimePartition_surjective (by omega) (by omega))
    (isEquitablePartition_doublePrimeGraph (by omega) (by omega) (by omega)) ?_
  rw [charpoly_doublePrimeQuotient_triple]
  exact eval_cubicThetaPoly_theta_lt_zero hs hn

/-- For `4 ≤ n`, `ρ_Q(fourPrimeGraph n) = theta n`. -/
theorem distSignlessLapSpectralRadius_fourPrimeGraph {n : ℕ} (hn : 4 ≤ n) :
    (fourPrimeGraph n).distSignlessLapSpectralRadius = theta n := by
  have hgreat : IsGreatest {x : ℝ | (doublePrimeQuotient n 1 (1 + 2)).charpoly.IsRoot x}
      (theta n) := by
    rw [charpoly_doublePrimeQuotient_triple]
    exact isGreatest_theta hn
  exact distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot
    (connected_fourPrimeGraph n)
    (doublePrimePartition_surjective (by omega) (by omega))
    (isEquitablePartition_doublePrimeGraph (by omega) (by omega) (by omega))
    hgreat

/-- Two-block equitable partition of `fivePrimeGraph s` into `K_s` (`0`) and
`\overline{K_{s + 2}}` (`1`). -/
def fivePrimePartition (s : ℕ) :
    (Fin s ⊕ Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i)) → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Definitional unfolding of `fivePrimePartition`. -/
theorem fivePrimePartition_def (s : ℕ) :
    fivePrimePartition s = fun v ↦ match v with | .inl _ => 0 | .inr _ => 1 := rfl

/-- `fivePrimePartition s` is surjective when `1 ≤ s`. -/
theorem fivePrimePartition_surjective {s : ℕ} (hs : 1 ≤ s) :
    Function.Surjective (fivePrimePartition s) := by
  intro b
  fin_cases b
  · exact ⟨.inl ⟨0, hs⟩, rfl⟩
  · exact ⟨.inr ⟨⟨0, by omega⟩, ⟨0, Nat.zero_lt_one⟩⟩, rfl⟩

/-- The `2 × 2` equitable quotient matrix of `fivePrimeGraph s`. -/
def fivePrimeQuotient (s : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 * (s : ℝ)
    | 0, 1 => (s : ℝ) + 2
    | 1, 0 => (s : ℝ)
    | 1, 1 => 5 * (s : ℝ) + 4

/-- Definitional unfolding of `fivePrimeQuotient`. -/
theorem fivePrimeQuotient_def (s : ℕ) :
    fivePrimeQuotient s =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 3 * (s : ℝ)
        | 0, 1 => (s : ℝ) + 2
        | 1, 0 => (s : ℝ)
        | 1, 1 => 5 * (s : ℝ) + 4 := rfl

/-- Entrywise evaluation of `fivePrimeQuotient`. -/
@[simp, grind =]
theorem fivePrimeQuotient_apply (s : ℕ) (i j : Fin 2) :
    fivePrimeQuotient s i j =
      match i, j with
      | 0, 0 => 3 * (s : ℝ)
      | 0, 1 => (s : ℝ) + 2
      | 1, 0 => (s : ℝ)
      | 1, 1 => 5 * (s : ℝ) + 4 := rfl

/-- `fivePrimePartition s` is an equitable partition of
`(fivePrimeGraph s).distSignlessLapMatrix ℝ` with quotient `fivePrimeQuotient s` when `1 ≤ s`. -/
theorem isEquitablePartition_fivePrimeGraph {s : ℕ} (hs : 1 ≤ s) :
    Matrix.IsEquitablePartition (fivePrimePartition s) (fivePrimeQuotient s)
      ((fivePrimeGraph s).distSignlessLapMatrix ℝ) := by
  classical
  have htr0 : ∀ u : Fin s, ((fivePrimeGraph s).transmission (.inl u) : ℝ) = 2 * (s : ℝ) + 1 :=
    fun u ↦ by
      rw [fivePrimeGraph_def, transmission_clusterJoin_inl hs]
      have hcast : ((s + (∑ _i : Fin (s + 2), 1) - 1 : ℕ) : ℝ) + 1 = 2 * s + 2 := by
        exact_mod_cast (by simp; omega : _ = 2 * s + 2)
      linarith
  have htr1 : ∀ x : Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i),
      ((fivePrimeGraph s).transmission (.inr x) : ℝ) = 3 * (s : ℝ) + 2 := fun x ↦ by
    rw [fivePrimeGraph_def, transmission_clusterJoin_inr hs]
    have hsum : ∑ i : Fin (s + 2), (fun _ : Fin (s + 2) ↦ 1) i = s + 2 := by simp
    change ((s + (1 - 1) + 2 * ((∑ i : Fin (s + 2), (fun _ : Fin (s + 2) ↦ 1) i) - 1) : ℕ) : ℝ) =
      3 * (s : ℝ) + 2
    rw [hsum, show s + (1 - 1) + 2 * (s + 2 - 1) = 3 * s + 2 by omega]; push_cast; ring
  have hfilt : ∀ (f : (Fin s ⊕ Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i)) → ℝ)
      (b : Fin 2),
      ∑ v ∈ Finset.univ.filter (fun v ↦ fivePrimePartition s v = b), f v =
        match b with | 0 => ∑ u, f (.inl u) | 1 => ∑ x, f (.inr x) := fun f b ↦ by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    fin_cases b <;> dsimp
    · have h0 : (∑ x : Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i),
          if fivePrimePartition s (.inr x) = 0 then f (.inr x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [fivePrimePartition]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [fivePrimePartition]
    · have h0 : (∑ u : Fin s, if fivePrimePartition s (.inl u) = 1 then f (.inl u) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by simp [fivePrimePartition]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [fivePrimePartition]
  intro u b
  rw [hfilt]
  cases u with
  | inl u₀ =>
      fin_cases b
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
          distSignlessLapMatrix_apply_eq, htr0 u₀]
        have hcongr : ∑ v ∈ Finset.univ.erase u₀,
            (fivePrimeGraph s).distSignlessLapMatrix ℝ (.inl u₀) (.inl v) =
            ∑ _v ∈ Finset.univ.erase u₀, (1 : ℝ) := Finset.sum_congr rfl fun v hv ↦
          dsl_clusterJoin_inl_inl (Finset.mem_erase.mp hv).1.symm
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hs, Nat.cast_one]
        simp [fivePrimePartition]; ring
      · have hcongr : ∑ x : Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i),
            (fivePrimeGraph s).distSignlessLapMatrix ℝ (.inl u₀) (.inr x) =
            ∑ _x : Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i), (1 : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ dsl_clusterJoin_inl_inr u₀ x
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
        simp [fivePrimePartition]
  | inr x₀ =>
      fin_cases b
      · have hcongr : ∑ v : Fin s,
            (fivePrimeGraph s).distSignlessLapMatrix ℝ (.inr x₀) (.inl v) =
            ∑ _v : Fin s, (1 : ℝ) :=
          Finset.sum_congr rfl fun v _ ↦ dsl_clusterJoin_inr_inl x₀ v
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp [fivePrimePartition]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
          distSignlessLapMatrix_apply_eq, htr1 x₀]
        have hcongr : ∑ x ∈ Finset.univ.erase x₀,
            (fivePrimeGraph s).distSignlessLapMatrix ℝ (.inr x₀) (.inr x) =
            ∑ _x ∈ Finset.univ.erase x₀, (2 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
          have hxx₀ : x₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
          have hfst : x₀.1 ≠ x.1 := fun h1 ↦ hxx₀ (Sigma.ext h1 (heq_of_eq (Subsingleton.elim _ _)))
          exact dsl_clusterJoin_inr_inr_ne hs hfst
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
          Finset.card_univ, Fintype.card_sigma]
        simp [fivePrimePartition]; ring

/-- Characteristic polynomial of `fivePrimeQuotient s` equals `gPoly (2 * s + 2) s`. -/
theorem charpoly_fivePrimeQuotient (s : ℕ) :
    (fivePrimeQuotient s).charpoly = gPoly (2 * s + 2) s := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, eval_gPoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, fivePrimeQuotient_apply]
  norm_num [Fin.isValue]
  ring

/-- For `1 ≤ s`, `ρ_Q(fivePrimeGraph s) = bipartiteCliqueThreshold (2 * s + 2)`. -/
theorem distSignlessLapSpectralRadius_fivePrimeGraph {s : ℕ} (hs : 1 ≤ s) :
    (fivePrimeGraph s).distSignlessLapSpectralRadius = bipartiteCliqueThreshold (2 * s + 2) := by
  have hgreat : IsGreatest {x : ℝ | (fivePrimeQuotient s).charpoly.IsRoot x}
      (bipartiteCliqueThreshold (2 * s + 2)) := by
    rw [charpoly_fivePrimeQuotient]
    exact isGreatest_gPoly rfl
  exact distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot
    (connected_fivePrimeGraph hs)
    (fivePrimePartition_surjective hs)
    (isEquitablePartition_fivePrimeGraph hs)
    hgreat

end EquitableQuotients

end Papers.arxiv_2104_01288
