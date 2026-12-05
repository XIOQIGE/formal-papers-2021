module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng,
   "Sharp bounds of the $A_\alpha$-spectral radii of mixed trees", arXiv:2112.01721,
   https://arxiv.org/abs/2112.01721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.Basic
public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Multiset.Sort

import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import PaperLib.Probability.Queueing.HypoexponentialRate
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Core Definitions for $A_\alpha$-Spectral Radii of Mixed Trees

This module defines the mixed-graph invariants, $A_\alpha$-matrices, $A_\alpha$-spectral radii,
mixed trees, mixed stars, mixed paths $P_k$, and mixed-graph Kelmans transformations $G_b^a$
studied in Yen-Jen Cheng, Louis Kao, and Chih-Wen Weng,
*Sharp bounds of the $A_\alpha$-spectral radii of mixed trees* (`arXiv:2112.01721`).

All definitions are built directly on canonical shared carriers (`MixedGraph`, `SimpleGraph.IsTree`,
`SimpleGraph.ediam`, `SimpleGraph.pathGraph`, `Matrix.perronRoot`, and
`SimpleGraph.convexAdjSpectralRadius`) under standard Lean axioms.

## Main declarations

* Neighborhoods, degrees, size, and descending degree sequence:
  `outNeighbors`, `inNeighbors`, `allNeighbors`, `outDeg`, `inDeg`, `totalDeg`, `maxOutDeg`,
  `mixedSize`, `degSeq`.
* $A_\alpha$-matrix and spectral radius:
  `mixedAdjMatrix`, `outDegMatrix`, `aAlphaMatrix`, `aAlphaRadius`,
  `aAlphaMatrix_ofSimpleGraph`, `aAlphaRadius_ofSimpleGraph`, `aAlphaRadius_eq_of_iso`.
* Mixed trees, stars, and paths:
  `IsMixedTree`, `IsMixedStar`, `isMixedStar_iff_diam_le_two`, `mixedPath`,
  `isMixedStar_iff_exists_center`, `IsMixedTree.size_identities`.
* Mixed-graph Kelmans transformation:
  `NoArcBetween`, `kelmansDirRel`, `kelmansGraph`, `kelmansGraph_toDigraph_adj`,
  `kelmansGraph_mixedSize`.

## Source correspondence

Corresponds to the definitions in Section `\label{s1}` and Section `\label{s2}` of
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_01721

open scoped Matrix BigOperators
open Finset

/-! ### 1. Neighborhoods, degrees, size, and degree sequence -/

section GraphInvariants

variable {V : Type*} [Fintype V]

/-- Out-neighborhood $N^+_G(u) = \{v : \overrightarrow{uv} \in E(G) \text{ or } uv \in E(G)\}$. -/
def outNeighbors (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    Finset V :=
  Finset.univ.filter fun v ↦ G.toDigraph.Adj u v

/-- Definitional expansion of `outNeighbors`. -/
theorem outNeighbors_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (u : V) :
    outNeighbors G u = Finset.univ.filter fun v ↦ G.toDigraph.Adj u v := by
  rfl

/-- Membership characterization for `outNeighbors`. -/
@[simp]
theorem mem_outNeighbors (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (u v : V) :
    v ∈ outNeighbors G u ↔ G.toDigraph.Adj u v := by
  simp [outNeighbors]

/-- In-neighborhood $N^-_G(u) = \{v : \overrightarrow{vu} \in E(G) \text{ or } uv \in E(G)\}$. -/
def inNeighbors (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    Finset V :=
  Finset.univ.filter fun v ↦ G.toDigraph.Adj v u

/-- Definitional expansion of `inNeighbors`. -/
theorem inNeighbors_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (u : V) :
    inNeighbors G u = Finset.univ.filter fun v ↦ G.toDigraph.Adj v u := by
  rfl

/-- Membership characterization for `inNeighbors`. -/
@[simp]
theorem mem_inNeighbors (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (u v : V) :
    v ∈ inNeighbors G u ↔ G.toDigraph.Adj v u := by
  simp [inNeighbors]

/-- Full neighborhood $N_G(u) = N^+_G(u) \cup N^-_G(u)$ in the underlying simple graph. -/
def allNeighbors [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u : V) : Finset V :=
  outNeighbors G u ∪ inNeighbors G u

/-- Definitional expansion of `allNeighbors`. -/
theorem allNeighbors_def [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u : V) :
    allNeighbors G u = outNeighbors G u ∪ inNeighbors G u := by
  rfl

/-- Membership characterization for `allNeighbors`: coincides with underlying adjacency. -/
@[simp]
theorem mem_allNeighbors [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u v : V) :
    v ∈ allNeighbors G u ↔ G.underlyingGraph.Adj u v := by
  simp only [allNeighbors, Finset.mem_union, mem_outNeighbors, mem_inNeighbors,
    MixedGraph.toDigraph_adj, MixedGraph.underlyingGraph_adj]
  constructor
  · rintro ((hd | ha) | (hd | ha))
    · exact Or.inl hd
    · exact Or.inr (Or.inl ha)
    · exact Or.inl hd.symm
    · exact Or.inr (Or.inr ha)
  · rintro (hd | ha | ha)
    · exact Or.inl (Or.inl hd)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr (Or.inr ha)

/-- `allNeighbors G u` equals the Mathlib neighbor finset of `G.underlyingGraph`. -/
theorem allNeighbors_eq_neighborFinset [DecidableEq V] (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    allNeighbors G u = G.underlyingGraph.neighborFinset u := by
  ext v
  simp

/-- Out-degree $d^+_G(u) = |N^+_G(u)|$. -/
def outDeg (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) : ℕ :=
  (outNeighbors G u).card

/-- Definitional expansion of `outDeg`. -/
theorem outDeg_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    outDeg G u = (outNeighbors G u).card := by
  rfl

/-- In-degree $d^-_G(u) = |N^-_G(u)|$. -/
def inDeg (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) : ℕ :=
  (inNeighbors G u).card

/-- Definitional expansion of `inDeg`. -/
theorem inDeg_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    inDeg G u = (inNeighbors G u).card := by
  rfl

/-- Paper degree $d_G(u) = |N^+_G(u)| + |N^-_G(u)|$ (counting each incident digon twice). -/
def totalDeg (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) : ℕ :=
  outDeg G u + inDeg G u

/-- Definitional expansion of `totalDeg`. -/
theorem totalDeg_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] (u : V) :
    totalDeg G u = outDeg G u + inDeg G u := by
  rfl

/-- Out-degree decomposes as digon degree plus outgoing-arc degree. -/
theorem outDeg_eq_digonDegree_add_outArcDegree (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u : V) :
    outDeg G u = G.digonDegree u + G.outArcDegree u := by
  classical
  rw [outDeg_def, outNeighbors_def, MixedGraph.digonDegree_def, MixedGraph.outArcDegree_def,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.digon.neighborFinset u) (Finset.univ.filter (G.arc u)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact G.disjoint_digon_arc ((SimpleGraph.mem_neighborFinset _ _ _).mp hv1)
      (Finset.mem_filter.mp hv2).2
  have hunion :
      Finset.univ.filter (fun v ↦ G.toDigraph.Adj u v) =
        G.digon.neighborFinset u ∪ Finset.univ.filter (G.arc u) := by
    ext v
    simp [MixedGraph.toDigraph_adj]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- In-degree decomposes as digon degree plus incoming-arc degree. -/
theorem inDeg_eq_digonDegree_add_inArcDegree (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u : V) :
    inDeg G u = G.digonDegree u + G.inArcDegree u := by
  classical
  rw [inDeg_def, inNeighbors_def, MixedGraph.digonDegree_def, MixedGraph.inArcDegree_def,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.digon.neighborFinset u) (Finset.univ.filter (fun v ↦ G.arc v u)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact G.disjoint_digon_arc_symm ((SimpleGraph.mem_neighborFinset _ _ _).mp hv1)
      (Finset.mem_filter.mp hv2).2
  have hunion :
      Finset.univ.filter (fun v ↦ G.toDigraph.Adj v u) =
        G.digon.neighborFinset u ∪ Finset.univ.filter (fun v ↦ G.arc v u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MixedGraph.toDigraph_adj,
      Finset.mem_union, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.elim (fun hd ↦ Or.inl hd.symm) Or.inr,
      fun h ↦ h.elim (fun hd ↦ Or.inl hd.symm) Or.inr⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Maximum out-degree $\max_{u \in V(G)} d^+_G(u)$. -/
def maxOutDeg (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] : ℕ :=
  Finset.univ.sup (outDeg G)

/-- Definitional expansion of `maxOutDeg`. -/
theorem maxOutDeg_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    maxOutDeg G = Finset.univ.sup (outDeg G) := by
  rfl

/-- Every vertex out-degree is bounded above by `maxOutDeg`. -/
theorem outDeg_le_maxOutDeg (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (u : V) :
    outDeg G u ≤ maxOutDeg G :=
  Finset.le_sup (f := outDeg G) (Finset.mem_univ u)

/-- `maxOutDeg G ≤ k` iff every vertex has `outDeg G u ≤ k`. -/
theorem maxOutDeg_le_iff (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (k : ℕ) :
    maxOutDeg G ≤ k ↔ ∀ u : V, outDeg G u ≤ k := by
  simp [maxOutDeg, Finset.sup_le_iff]

/-- On a nonempty vertex set, some vertex attains `maxOutDeg G`. -/
theorem exists_outDeg_eq_maxOutDeg [Nonempty V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] :
    ∃ u : V, outDeg G u = maxOutDeg G := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (outDeg G)
  exact ⟨u, hu.symm⟩

/-- The size $m$ of a mixed graph: number of arcs plus twice the number of undirected digons. -/
def mixedSize (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] : ℕ :=
  2 * G.digonCount + G.arcCount

/-- Definitional expansion of `mixedSize`. -/
theorem mixedSize_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    mixedSize G = 2 * G.digonCount + G.arcCount := by
  rfl

/-- `mixedSize G` coincides with `G.toDigraph.arcCount`. -/
theorem mixedSize_eq_toDigraph_arcCount (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] :
    mixedSize G = G.toDigraph.arcCount := by
  rw [mixedSize_def, MixedGraph.arcCount_toDigraph]

/-- `mixedSize G` equals the sum of all out-degrees. -/
theorem sum_outDeg_eq_mixedSize (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] :
    ∑ u : V, outDeg G u = mixedSize G := by
  simp_rw [outDeg_eq_digonDegree_add_outArcDegree, Finset.sum_add_distrib,
    MixedGraph.sum_digonDegree_eq_two_mul_digonCount, MixedGraph.sum_outArcDegree_eq_arcCount,
    mixedSize_def]

/-- `mixedSize G` equals the sum of all in-degrees. -/
theorem sum_inDeg_eq_mixedSize (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] :
    ∑ u : V, inDeg G u = mixedSize G := by
  simp_rw [inDeg_eq_digonDegree_add_inArcDegree, Finset.sum_add_distrib,
    MixedGraph.sum_digonDegree_eq_two_mul_digonCount, MixedGraph.sum_inArcDegree_eq_arcCount,
    mixedSize_def]

/-- The descending degree sequence $d(G) = (d_G(u))_{u \in V(G)}$ ordered by `≥`. -/
def degSeq (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] : List ℕ :=
  (Finset.univ.val.map (totalDeg G)).sort (· ≥ ·)

/-- Definitional expansion of `degSeq`. -/
theorem degSeq_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    degSeq G = (Finset.univ.val.map (totalDeg G)).sort (· ≥ ·) := by
  rfl

/-- `degSeq G` is sorted in descending order. -/
theorem degSeq_pairwise (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    (degSeq G).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- The multiset of entries of `degSeq G` is the multiset of `totalDeg G` values. -/
theorem degSeq_coe_multiset (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    ((degSeq G : List ℕ) : Multiset ℕ) = Finset.univ.val.map (totalDeg G) :=
  Multiset.sort_eq _ _

/-- `outDeg` is invariant under mixed-graph isomorphism. -/
theorem outDeg_eq_of_iso {W : Type*} [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) (u : V) :
    outDeg H (φ u) = outDeg G u := by
  rw [outDeg_def, outDeg_def]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [mem_outNeighbors, MixedGraph.toDigraph_adj] at hw ⊢
    rcases hw with hd | ha
    · left
      rw [← φ.map_digon_iff]
      simpa using hd
    · right
      rw [← φ.map_arc_iff]
      simpa using ha
  · exact φ.symm.injective h
  · refine ⟨φ v, ?_, by simp⟩
    simp only [mem_outNeighbors, MixedGraph.toDigraph_adj] at hv ⊢
    rcases hv with hd | ha
    · exact Or.inl (φ.map_digon_iff.mpr hd)
    · exact Or.inr (φ.map_arc_iff.mpr ha)

/-- `inDeg` is invariant under mixed-graph isomorphism. -/
theorem inDeg_eq_of_iso {W : Type*} [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) (u : V) :
    inDeg H (φ u) = inDeg G u := by
  rw [inDeg_def, inDeg_def]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [mem_inNeighbors, MixedGraph.toDigraph_adj] at hw ⊢
    rcases hw with hd | ha
    · left
      rw [← φ.map_digon_iff]
      simpa using hd
    · right
      rw [← φ.map_arc_iff]
      simpa using ha
  · exact φ.symm.injective h
  · refine ⟨φ v, ?_, by simp⟩
    simp only [mem_inNeighbors, MixedGraph.toDigraph_adj] at hv ⊢
    rcases hv with hd | ha
    · exact Or.inl (φ.map_digon_iff.mpr hd)
    · exact Or.inr (φ.map_arc_iff.mpr ha)

/-- `totalDeg` is invariant under mixed-graph isomorphism. -/
theorem totalDeg_eq_of_iso {W : Type*} [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) (u : V) :
    totalDeg H (φ u) = totalDeg G u := by
  rw [totalDeg_def, totalDeg_def, outDeg_eq_of_iso φ u, inDeg_eq_of_iso φ u]

/-- `mixedSize` is invariant under mixed-graph isomorphism. -/
theorem mixedSize_eq_of_iso {W : Type*} [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) :
    mixedSize H = mixedSize G := by
  rw [← sum_outDeg_eq_mixedSize, ← sum_outDeg_eq_mixedSize]
  exact (Fintype.sum_equiv φ.toEquiv (outDeg G) (outDeg H)
    (fun u ↦ (outDeg_eq_of_iso φ u).symm)).symm

/-- `degSeq` is invariant under mixed-graph isomorphism. -/
theorem degSeq_eq_of_iso {W : Type*} [Fintype W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) :
    degSeq H = degSeq G := by
  rw [degSeq_def, degSeq_def]
  congr 1
  have hfin : Finset.univ.map φ.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext w
    simp
  have hmap : Finset.univ.val.map (fun u : V ↦ φ u) = (Finset.univ : Finset W).val := by
    have hval := congrArg Finset.val hfin
    rw [Finset.map_val] at hval
    exact hval
  rw [← hmap, Multiset.map_map]
  refine Multiset.map_congr rfl fun u _ ↦ ?_
  exact totalDeg_eq_of_iso φ u

end GraphInvariants

/-! ### 2. The $A_\alpha$-matrix and $A_\alpha$-spectral radius -/

section AAlphaMatrix

variable {V : Type*}

/-- The $01$-adjacency matrix $A(G)$ of a mixed graph $G$, with $(i, j)$ entry $1$ iff
$\overrightarrow{ij} \in E(G)$ or $ij \in E(G)$. -/
def mixedAdjMatrix (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.toDigraph.Adj i j then 1 else 0

/-- Definitional expansion of `mixedAdjMatrix`. -/
theorem mixedAdjMatrix_def (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    mixedAdjMatrix G = Matrix.of fun i j ↦ if G.toDigraph.Adj i j then 1 else 0 := by
  rfl

/-- Entry evaluation of `mixedAdjMatrix`. -/
@[simp]
theorem mixedAdjMatrix_apply (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (i j : V) :
    mixedAdjMatrix G i j = if G.toDigraph.Adj i j then 1 else 0 := by
  rfl

/-- Diagonal entries of `mixedAdjMatrix` vanish (mixed graphs are loopless). -/
theorem mixedAdjMatrix_apply_self (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (i : V) :
    mixedAdjMatrix G i i = 0 := by
  simp [MixedGraph.toDigraph_adj]

variable [Fintype V]

/-- The diagonal out-degree matrix $D^+(G) = \mathrm{diag}(d^+_G(u))$. -/
def outDegMatrix [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ (outDeg G u : ℝ)

/-- Definitional expansion of `outDegMatrix`. -/
theorem outDegMatrix_def [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] :
    outDegMatrix G = Matrix.diagonal fun u ↦ (outDeg G u : ℝ) := by
  rfl

/-- Diagonal entry of `outDegMatrix`. -/
@[simp]
theorem outDegMatrix_apply_self [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (u : V) :
    outDegMatrix G u u = (outDeg G u : ℝ) := by
  simp [outDegMatrix]

/-- Off-diagonal entry of `outDegMatrix`. -/
@[simp]
theorem outDegMatrix_apply_ne [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] {u v : V} (h : u ≠ v) :
    outDegMatrix G u v = 0 := by
  simp [outDegMatrix, h]

/-- The $A_\alpha$-matrix $A_\alpha(G) = \alpha D^+(G) + (1 - \alpha) A(G)$ of a mixed graph. -/
def aAlphaMatrix [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) : Matrix V V ℝ :=
  α • outDegMatrix G + (1 - α) • mixedAdjMatrix G

/-- Definitional expansion of `aAlphaMatrix`. -/
theorem aAlphaMatrix_def [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) :
    aAlphaMatrix G α = α • outDegMatrix G + (1 - α) • mixedAdjMatrix G := by
  rfl

/-- Diagonal entry of `aAlphaMatrix G α`. -/
@[simp]
theorem aAlphaMatrix_apply_self [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) (u : V) :
    aAlphaMatrix G α u u = α * (outDeg G u : ℝ) := by
  simp [aAlphaMatrix]

/-- Off-diagonal entry of `aAlphaMatrix G α`. -/
@[simp]
theorem aAlphaMatrix_apply_ne [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) {u v : V} (h : u ≠ v) :
    aAlphaMatrix G α u v = if G.toDigraph.Adj u v then 1 - α else 0 := by
  rw [aAlphaMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    outDegMatrix_apply_ne G h, mixedAdjMatrix_apply]
  split_ifs <;> simp

/-- For `α ∈ [0, 1]`, `aAlphaMatrix G α` is entrywise nonnegative. -/
theorem aAlphaMatrix_nonneg [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : V) :
    0 ≤ aAlphaMatrix G α u v := by
  by_cases huv : u = v
  · subst huv
    rw [aAlphaMatrix_apply_self]
    exact mul_nonneg hα0 (Nat.cast_nonneg _)
  · rw [aAlphaMatrix_apply_ne G α huv]
    split_ifs <;> linarith

/-- The $A_\alpha$-spectral radius $\rho_\alpha(G) = \rho(A_\alpha(G))$ of a mixed graph. -/
noncomputable def aAlphaRadius [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) : ℝ :=
  (aAlphaMatrix G α).perronRoot

/-- Definitional expansion of `aAlphaRadius`. -/
theorem aAlphaRadius_def [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) :
    aAlphaRadius G α = (aAlphaMatrix G α).perronRoot := by
  rfl

/-- `aAlphaRadius G α` is always nonnegative. -/
theorem aAlphaRadius_nonneg [DecidableEq V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] (α : ℝ) :
    0 ≤ aAlphaRadius G α :=
  Matrix.perronRoot_nonneg _

/-- For an undirected simple graph embedded as a mixed graph, `aAlphaMatrix` agrees with
`SimpleGraph.convexAdjMatrix`. -/
theorem aAlphaMatrix_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) :
    aAlphaMatrix (MixedGraph.ofSimpleGraph H) α = H.convexAdjMatrix α := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [aAlphaMatrix_apply_self, SimpleGraph.convexAdjMatrix_apply_self,
      outDeg_eq_digonDegree_add_outArcDegree]
    have harc : (MixedGraph.ofSimpleGraph H).outArcDegree u = 0 := by
      rw [MixedGraph.outArcDegree_def]
      simp
    have hdig : (MixedGraph.ofSimpleGraph H).digonDegree u = H.degree u := by
      rw [MixedGraph.digonDegree_def]
      rfl
    rw [harc, add_zero, hdig]
  · rw [aAlphaMatrix_apply_ne _ α huv, SimpleGraph.convexAdjMatrix_apply_ne H α huv]
    simp

/-- For an undirected simple graph embedded as a mixed graph, `aAlphaRadius` agrees with
`SimpleGraph.convexAdjSpectralRadius`. -/
theorem aAlphaRadius_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) :
    aAlphaRadius (MixedGraph.ofSimpleGraph H) α = H.convexAdjSpectralRadius α := by
  rw [aAlphaRadius_def, aAlphaMatrix_ofSimpleGraph, SimpleGraph.convexAdjSpectralRadius_def,
    Matrix.perronRoot_def, Matrix.realSpectralRadius_def]
  rfl

/-- Mixed-graph isomorphism conjugates `aAlphaMatrix` by the vertex equivalence. -/
theorem aAlphaMatrix_submatrix_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) (α : ℝ) :
    (aAlphaMatrix H α).submatrix φ φ = aAlphaMatrix G α := by
  ext u v
  rw [Matrix.submatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [aAlphaMatrix_apply_self, aAlphaMatrix_apply_self, outDeg_eq_of_iso φ u]
  · have hφuv : φ u ≠ φ v := fun h ↦ huv (φ.injective h)
    rw [aAlphaMatrix_apply_ne H α hφuv, aAlphaMatrix_apply_ne G α huv]
    simp

/-- For `α ∈ [0, 1]`, isomorphic mixed graphs have equal $A_\alpha$-spectral radii. -/
theorem aAlphaRadius_eq_of_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius G α = aAlphaRadius H α := by
  by_cases hne : Nonempty V
  · have hneW : Nonempty W := ⟨φ (Classical.arbitrary V)⟩
    have hGnn : (aAlphaMatrix G α).IsEntrywiseNonneg := aAlphaMatrix_nonneg G hα0 hα1
    have hHnn : (aAlphaMatrix H α).IsEntrywiseNonneg := aAlphaMatrix_nonneg H hα0 hα1
    rw [aAlphaRadius_def, aAlphaRadius_def,
      ← (Matrix.spectralBound_eq_perronRoot_of_nonneg hGnn).1,
      ← (Matrix.spectralBound_eq_perronRoot_of_nonneg hHnn).1,
      ← aAlphaMatrix_submatrix_iso φ α]
    exact Matrix.spectralBound_submatrix_equiv (aAlphaMatrix H α) φ.toEquiv
  · have hV : IsEmpty V := not_nonempty_iff.mp hne
    have hW : IsEmpty W := φ.toEquiv.symm.isEmpty
    rw [aAlphaRadius_def, aAlphaRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def]
    have h1 : (aAlphaMatrix G α).map Complex.ofReal = (aAlphaMatrix G α).map Complex.ofRealHom :=
      rfl
    have h2 : (aAlphaMatrix H α).map Complex.ofReal = (aAlphaMatrix H α).map Complex.ofRealHom :=
      rfl
    rw [h1, h2, ← Matrix.realSpectralRadius_def, ← Matrix.realSpectralRadius_def,
      Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]

end AAlphaMatrix

/-! ### 3. Mixed trees, mixed stars, and mixed paths -/

section TreesStarsPaths

variable {V : Type*}

/-- A mixed tree is a mixed graph whose underlying undirected graph is a tree. -/
def IsMixedTree (T : MixedGraph V) : Prop :=
  T.underlyingGraph.IsTree

/-- Definitional expansion of `IsMixedTree`. -/
theorem isMixedTree_def (T : MixedGraph V) :
    IsMixedTree T ↔ T.underlyingGraph.IsTree := by
  rfl

/-- Characterization of `IsMixedTree`. -/
@[simp]
theorem isMixedTree_iff (T : MixedGraph V) :
    IsMixedTree T ↔ T.underlyingGraph.IsTree := by
  rfl

/-- A mixed star is a mixed tree whose underlying tree has extended diameter at most `2`
(using `SimpleGraph.ediam` in `ℕ∞` avoids the totalization `diam = 0` when `ediam = ⊤`). -/
def IsMixedStar (S : MixedGraph V) : Prop :=
  IsMixedTree S ∧ S.underlyingGraph.ediam ≤ 2

/-- Definitional expansion of `IsMixedStar`. -/
theorem isMixedStar_def (S : MixedGraph V) :
    IsMixedStar S ↔ IsMixedTree S ∧ S.underlyingGraph.ediam ≤ 2 := by
  rfl

/-- Characterization of `IsMixedStar`. -/
@[simp]
theorem isMixedStar_iff (S : MixedGraph V) :
    IsMixedStar S ↔ IsMixedTree S ∧ S.underlyingGraph.ediam ≤ 2 := by
  rfl

/-- On a finite vertex set, `IsMixedStar S` is equivalent to `IsMixedTree S` together with
`S.underlyingGraph.diam ≤ 2`. -/
theorem isMixedStar_iff_diam_le_two [Finite V] (S : MixedGraph V) :
    IsMixedStar S ↔ IsMixedTree S ∧ S.underlyingGraph.diam ≤ 2 := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [isMixedStar_iff]
  constructor
  · rintro ⟨hT, hed⟩
    have : Nonempty V := hT.connected.nonempty
    have hlt_top : S.underlyingGraph.ediam ≠ ⊤ :=
      SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
    have hcast : (S.underlyingGraph.diam : ℕ∞) = S.underlyingGraph.ediam :=
      SimpleGraph.natCast_diam_eq_ediam_iff.mpr hlt_top
    have hle_cast : (S.underlyingGraph.diam : ℕ∞) ≤ (2 : ℕ) := by simpa [hcast] using hed
    exact ⟨hT, Nat.cast_le.mp hle_cast⟩
  · rintro ⟨hT, hd⟩
    have : Nonempty V := hT.connected.nonempty
    have hlt_top : S.underlyingGraph.ediam ≠ ⊤ :=
      SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
    have hcast : (S.underlyingGraph.diam : ℕ∞) = S.underlyingGraph.ediam :=
      SimpleGraph.natCast_diam_eq_ediam_iff.mpr hlt_top
    exact ⟨hT, by simpa [hcast] using (Nat.cast_le (α := ℕ∞).mpr hd)⟩

/-- The mixed path $P_k$ of order $k$ and size $2k - 2$ (purely undirected path graph). -/
def mixedPath (k : ℕ) : MixedGraph (Fin k) :=
  MixedGraph.ofSimpleGraph (SimpleGraph.pathGraph k)

/-- Definitional expansion of `mixedPath`. -/
theorem mixedPath_def (k : ℕ) :
    mixedPath k = MixedGraph.ofSimpleGraph (SimpleGraph.pathGraph k) := by
  rfl

/-- Digon adjacency of `mixedPath k` is `SimpleGraph.pathGraph k`. -/
@[simp]
theorem mixedPath_digon_adj (k : ℕ) (u v : Fin k) :
    (mixedPath k).digon.Adj u v ↔ (SimpleGraph.pathGraph k).Adj u v := by
  rw [mixedPath_def, MixedGraph.ofSimpleGraph_digon]

/-- `mixedPath k` has no oriented arcs. -/
@[simp]
theorem mixedPath_arc (k : ℕ) (u v : Fin k) :
    (mixedPath k).arc u v ↔ False := by
  rw [mixedPath_def, MixedGraph.ofSimpleGraph_arc]

/-- Decidability of digon adjacency in `mixedPath k`. -/
scoped instance instDecidableRelMixedPathDigonAdj (k : ℕ) :
    DecidableRel (mixedPath k).digon.Adj := fun u v ↦
  decidable_of_iff _ (mixedPath_digon_adj k u v).symm

/-- Decidability of oriented arcs in `mixedPath k`. -/
scoped instance instDecidableRelMixedPathArc (k : ℕ) :
    DecidableRel (mixedPath k).arc := fun u v ↦
  decidable_of_iff _ (mixedPath_arc k u v).symm

/-- `mixedPath k` has `aAlphaRadius` equal to `(SimpleGraph.pathGraph k).convexAdjSpectralRadius`.
-/
theorem aAlphaRadius_mixedPath (k : ℕ) (α : ℝ) :
    aAlphaRadius (mixedPath k) α = (SimpleGraph.pathGraph k).convexAdjSpectralRadius α := by
  have hmat : aAlphaMatrix (mixedPath k) α = (SimpleGraph.pathGraph k).convexAdjMatrix α := by
    ext u v
    by_cases huv : u = v
    · subst huv
      rw [aAlphaMatrix_apply_self, SimpleGraph.convexAdjMatrix_apply_self,
        outDeg_def, outNeighbors_def, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : Finset.univ.filter (fun w ↦ (mixedPath k).toDigraph.Adj u w) =
          (SimpleGraph.pathGraph k).neighborFinset u := by
        ext w
        simp [MixedGraph.toDigraph_adj]
      rw [hset]
    · rw [aAlphaMatrix_apply_ne _ α huv, SimpleGraph.convexAdjMatrix_apply_ne _ α huv]
      simp [MixedGraph.toDigraph_adj]
  rw [aAlphaRadius_def, hmat, SimpleGraph.convexAdjSpectralRadius_def,
    Matrix.perronRoot_def, Matrix.realSpectralRadius_def]
  rfl

/-- `mixedPath k` is a mixed tree whenever `k ≠ 0`. -/
theorem isMixedTree_mixedPath {k : ℕ} (hk : k ≠ 0) :
    IsMixedTree (mixedPath k) := by
  rw [isMixedTree_iff, mixedPath_def, MixedGraph.underlyingGraph_ofSimpleGraph]
  exact SimpleGraph.isTree_pathGraph.mpr hk

/-- A mixed tree on a finite vertex set satisfies `T.edgeCount + 1 = n`,
`n - 1 ≤ m ≤ 2n - 2`, `T.digonCount + (n - 1) = m`, and `T.arcCount + m = 2n - 2`. -/
theorem IsMixedTree.size_identities [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    T.edgeCount + 1 = Fintype.card V ∧
    Fintype.card V - 1 ≤ mixedSize T ∧
    mixedSize T ≤ 2 * Fintype.card V - 2 ∧
    T.digonCount + (Fintype.card V - 1) = mixedSize T ∧
    T.arcCount + mixedSize T = 2 * Fintype.card V - 2 ∧
    1 ≤ 2 * Fintype.card V - mixedSize T - 1 := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hedge : T.edgeCount + 1 = Fintype.card V := by
    rw [MixedGraph.edgeCount_def]
    exact hT.card_edgeFinset
  have hsum : T.digonCount + T.arcCount = T.edgeCount :=
    MixedGraph.digonCount_add_arcCount_eq_edgeCount T
  have hsize : mixedSize T = 2 * T.digonCount + T.arcCount := mixedSize_def T
  omega

/-- For a mixed tree `S` on a finite type `V`, `IsMixedStar S` holds iff `S` is a mixed tree with
a universal center vertex `c` adjacent to every other vertex (and no other edges). -/
theorem isMixedStar_iff_exists_center [Finite V] {S : MixedGraph V} :
    IsMixedStar S ↔
      IsMixedTree S ∧
        ∃ c : V, ∀ u v : V, S.underlyingGraph.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
  have _ : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨hT, hdiam⟩
    refine ⟨hT, ?_⟩
    have hne : Nonempty V := hT.connected.nonempty
    by_cases hsub : Subsingleton V
    · refine ⟨Classical.arbitrary V, fun u v ↦ ?_⟩
      have hu : u = Classical.arbitrary V := Subsingleton.elim _ _
      have hv : v = Classical.arbitrary V := Subsingleton.elim _ _
      subst hu; subst hv
      simp
    · rw [not_subsingleton_iff_nontrivial] at hsub
      classical
      obtain ⟨c, _, hc_max⟩ :=
        Finset.exists_max_image Finset.univ (fun v : V ↦ S.underlyingGraph.degree v)
          Finset.univ_nonempty
      have hediam_ne_top : S.underlyingGraph.ediam ≠ ⊤ :=
        SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
      have hdiam_nat : S.underlyingGraph.diam ≤ 2 := by
        have hcast : (S.underlyingGraph.diam : ℕ∞) = S.underlyingGraph.ediam :=
          SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam_ne_top
        have hle : (S.underlyingGraph.diam : ℕ∞) ≤ (2 : ℕ) := by simpa [hcast] using hdiam
        exact Nat.cast_le.mp hle
      have hdist_le : ∀ u v : V, S.underlyingGraph.dist u v ≤ 2 := fun u v ↦
        (SimpleGraph.dist_le_diam hediam_ne_top).trans hdiam_nat
      have hc_adj : ∀ w : V, w ≠ c → S.underlyingGraph.Adj c w := fun w hwc ↦ by
        by_contra hnot
        have h1_lt : 1 < S.underlyingGraph.dist c w :=
          hT.connected.one_lt_dist_of_ne_of_not_adj hwc.symm hnot
        have hd2 : S.underlyingGraph.dist c w = 2 := by
          have := hdist_le c w
          omega
        obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist c w
        rw [hd2] at hp_len
        cases p with
        | nil => simp at hp_len
        | @cons _ x _ hcx p1 =>
          cases p1 with
          | nil => simp at hp_len
          | @cons _ y _ hxy p2 =>
            cases p2 with
            | nil =>
              have hcy : c ≠ w := hwc.symm
              have hdeg_x : 2 ≤ S.underlyingGraph.degree x := by
                have hmem1 : c ∈ S.underlyingGraph.neighborFinset x :=
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hcx.symm
                have hmem2 : w ∈ S.underlyingGraph.neighborFinset x :=
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
                have hsub2 : ({c, w} : Finset V) ⊆ S.underlyingGraph.neighborFinset x := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have hcard2 : ({c, w} : Finset V).card = 2 := Finset.card_pair hcy
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact hcard2 ▸ Finset.card_le_card hsub2
              have hdeg_c : 2 ≤ S.underlyingGraph.degree c :=
                hdeg_x.trans (hc_max x (Finset.mem_univ x))
              have hcard_er : 1 ≤ ((S.underlyingGraph.neighborFinset c).erase x).card := by
                rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hcx),
                  SimpleGraph.card_neighborFinset_eq_degree]
                omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
              have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
              have hcz : S.underlyingGraph.Adj c z :=
                (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hz).2
              have hzw : z ≠ w := fun h ↦ by
                subst h
                exact hnot hcz
              have hpath :
                  (SimpleGraph.Walk.cons hcz.symm
                    (SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxy .nil))).IsPath := by
                rw [SimpleGraph.Walk.isPath_def]
                simp [hcz.ne.symm, hzx, hzw, hcx.ne, hcy, hxy.ne]
              have hdist3 : S.underlyingGraph.dist z w = 3 := by
                obtain ⟨q, hq_len⟩ := hT.connected.exists_walk_length_eq_dist z w
                have hq_path : q.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist q hq_len
                have heq := (hT.existsUnique_path z w).unique hq_path hpath
                rw [← hq_len, heq]
                rfl
              have := hdist_le z w
              omega
            | cons _ _ => simp at hp_len
      refine ⟨c, fun u v ↦ ⟨fun huv ↦ ?_, fun h ↦ ?_⟩⟩
      · by_cases huc : u = c
        · exact Or.inl ⟨huc, fun hvc ↦ huv.ne (huc.trans hvc.symm)⟩
        · by_cases hvc : v = c
          · exact Or.inr ⟨hvc, huc⟩
          · have hcu := hc_adj u huc
            have hcv := hc_adj v hvc
            have hpath_cu : (SimpleGraph.Walk.cons hcu .nil).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp [hcu.ne]
            have hpath_cvu :
                (SimpleGraph.Walk.cons hcv (SimpleGraph.Walk.cons huv.symm .nil)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp [hcv.ne, hcu.ne, huv.ne.symm]
            have heq := (hT.existsUnique_path c u).unique hpath_cu hpath_cvu
            have hlen := congrArg SimpleGraph.Walk.length heq
            simp at hlen
      · rcases h with ⟨rfl, hvc⟩ | ⟨rfl, huc⟩
        · exact hc_adj v hvc
        · exact (hc_adj u huc).symm
  · rintro ⟨hT, c, hc⟩
    refine ⟨hT, ?_⟩
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases huc : u = c
      · subst huc
        have hadj : S.underlyingGraph.Adj u v := (hc u v).mpr (Or.inl ⟨rfl, Ne.symm huv⟩)
        have h1 : S.underlyingGraph.edist u v ≤ 1 :=
          SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)
        exact h1.trans (by norm_num)
      · by_cases hvc : v = c
        · subst hvc
          have hadj : S.underlyingGraph.Adj u v := (hc u v).mpr (Or.inr ⟨rfl, huc⟩)
          have h1 : S.underlyingGraph.edist u v ≤ 1 :=
            SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)
          exact h1.trans (by norm_num)
        · have h1 : S.underlyingGraph.Adj u c := (hc u c).mpr (Or.inr ⟨rfl, huc⟩)
          have h2 : S.underlyingGraph.Adj c v := (hc c v).mpr (Or.inl ⟨rfl, hvc⟩)
          let hw : S.underlyingGraph.Walk u v :=
            SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)
          have hle := SimpleGraph.edist_le hw
          have hlen : (hw.length : ℕ∞) = 2 := by simp [hw]
          rwa [hlen] at hle

end TreesStarsPaths

/-! ### 4. Mixed-graph Kelmans transformation -/

section KelmansGraph

variable {V : Type*}

/-- Hypothesis that distinct vertices `a, b` have no oriented arc between them
(`a ≠ b`, `¬ G.arc a b`, `¬ G.arc b a`). -/
def NoArcBetween (G : MixedGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.arc a b ∧ ¬ G.arc b a

/-- Definitional expansion of `NoArcBetween`. -/
theorem noArcBetween_def (G : MixedGraph V) (a b : V) :
    NoArcBetween G a b ↔ a ≠ b ∧ ¬ G.arc a b ∧ ¬ G.arc b a := by
  rfl

/-- Symmetry of `NoArcBetween`. -/
theorem NoArcBetween.symm {G : MixedGraph V} {a b : V} (h : NoArcBetween G a b) :
    NoArcBetween G b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

variable [DecidableEq V]

/-- The directed adjacency relation of the mixed-graph Kelmans transformation $G_b^a$. -/
def kelmansDirRel (G : MixedGraph V) (a b : V) (i j : V) : Prop :=
  if i = j then False
  else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then G.toDigraph.Adj i j
  else if j = a then G.toDigraph.Adj i a ∨ G.toDigraph.Adj i b
  else if j = b then G.toDigraph.Adj i a ∧ G.toDigraph.Adj i b
  else if i = a then G.toDigraph.Adj a j ∨ G.toDigraph.Adj b j
  else if i = b then G.toDigraph.Adj a j ∧ G.toDigraph.Adj b j
  else G.toDigraph.Adj i j

/-- Definitional expansion of `kelmansDirRel`. -/
theorem kelmansDirRel_def (G : MixedGraph V) (a b i j : V) :
    kelmansDirRel G a b i j ↔
      if i = j then False
      else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then G.toDigraph.Adj i j
      else if j = a then G.toDigraph.Adj i a ∨ G.toDigraph.Adj i b
      else if j = b then G.toDigraph.Adj i a ∧ G.toDigraph.Adj i b
      else if i = a then G.toDigraph.Adj a j ∨ G.toDigraph.Adj b j
      else if i = b then G.toDigraph.Adj a j ∧ G.toDigraph.Adj b j
      else G.toDigraph.Adj i j := by
  rfl

/-- `kelmansDirRel G a b` is irreflexive. -/
@[simp]
theorem kelmansDirRel_self (G : MixedGraph V) (a b v : V) :
    ¬ kelmansDirRel G a b v v := by
  simp [kelmansDirRel]

/-- Decidability of `kelmansDirRel`. -/
scoped instance instDecidableRelKelmansDirRel (G : MixedGraph V) (a b : V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    DecidableRel (kelmansDirRel G a b) := fun i j ↦
  decidable_of_iff _ (kelmansDirRel_def G a b i j).symm

/-- The digraph associated with `kelmansDirRel G a b` is loopless. -/
theorem isLoopless_kelmansDirRel (G : MixedGraph V) (a b : V) :
    ({ Adj := kelmansDirRel G a b } : Digraph V).IsLoopless :=
  fun v ↦ kelmansDirRel_self G a b v

/-- The mixed-graph Kelmans transformation $G_b^a$ from $b$ to $a$. -/
def kelmansGraph (G : MixedGraph V) (a b : V) : MixedGraph V :=
  MixedGraph.ofLooplessDigraph ⟨kelmansDirRel G a b⟩ (isLoopless_kelmansDirRel G a b)

/-- Definitional expansion of `kelmansGraph`. -/
theorem kelmansGraph_def (G : MixedGraph V) (a b : V) :
    kelmansGraph G a b =
      MixedGraph.ofLooplessDigraph ⟨kelmansDirRel G a b⟩ (isLoopless_kelmansDirRel G a b) := by
  rfl

/-- Digon adjacency characterization for `kelmansGraph G a b`. -/
@[simp]
theorem kelmansGraph_digon_adj (G : MixedGraph V) (a b u v : V) :
    (kelmansGraph G a b).digon.Adj u v ↔
      u ≠ v ∧ kelmansDirRel G a b u v ∧ kelmansDirRel G a b v u := by
  rw [kelmansGraph_def, MixedGraph.ofLooplessDigraph_digon]
  rfl

/-- Oriented arc characterization for `kelmansGraph G a b`. -/
@[simp]
theorem kelmansGraph_arc (G : MixedGraph V) (a b u v : V) :
    (kelmansGraph G a b).arc u v ↔
      kelmansDirRel G a b u v ∧ ¬ kelmansDirRel G a b v u := by
  rw [kelmansGraph_def, MixedGraph.ofLooplessDigraph_arc]

/-- Decidability of digon adjacency in `kelmansGraph G a b`. -/
scoped instance instDecidableRelKelmansGraphDigonAdj (G : MixedGraph V) (a b : V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    DecidableRel (kelmansGraph G a b).digon.Adj := fun u v ↦
  decidable_of_iff _ (kelmansGraph_digon_adj G a b u v).symm

/-- Decidability of oriented arcs in `kelmansGraph G a b`. -/
scoped instance instDecidableRelKelmansGraphArc (G : MixedGraph V) (a b : V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    DecidableRel (kelmansGraph G a b).arc := fun u v ↦
  decidable_of_iff _ (kelmansGraph_arc G a b u v).symm

/-- Directed adjacency in `kelmansGraph G a b` is exactly `kelmansDirRel G a b`. -/
theorem kelmansGraph_toDigraph_adj (G : MixedGraph V) (a b i j : V) :
    (kelmansGraph G a b).toDigraph.Adj i j ↔ kelmansDirRel G a b i j := by
  rw [kelmansGraph_def, MixedGraph.toDigraph_ofLooplessDigraph]

/-- For `a ≠ b`, directed adjacency between `a` and `b` is unchanged in `kelmansGraph G a b`. -/
theorem kelmansGraph_toDigraph_adj_ab (G : MixedGraph V) {a b : V} (hab : a ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj a b ↔ G.toDigraph.Adj a b := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hab]

/-- For `a ≠ b`, directed adjacency between `b` and `a` is unchanged in `kelmansGraph G a b`. -/
theorem kelmansGraph_toDigraph_adj_ba (G : MixedGraph V) {a b : V} (hab : a ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj b a ↔ G.toDigraph.Adj b a := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hab.symm]

/-- For `i ∉ {a, b}`, `(i, a)` is an edge of `G_b^a` iff `(i, a)` or `(i, b)` is in `G`. -/
theorem kelmansGraph_toDigraph_adj_ia (G : MixedGraph V) (a b : V) {i : V}
    (hia : i ≠ a) (hib : i ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj i a ↔ G.toDigraph.Adj i a ∨ G.toDigraph.Adj i b := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hia, hib]

/-- For `a ≠ b` and `i ∉ {a, b}`, `(i, b)` is an edge of `G_b^a` iff both `(i, a)` and `(i, b)`
are in `G`. -/
theorem kelmansGraph_toDigraph_adj_ib (G : MixedGraph V) {a b : V} (hab : a ≠ b) {i : V}
    (hia : i ≠ a) (hib : i ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj i b ↔ G.toDigraph.Adj i a ∧ G.toDigraph.Adj i b := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hab.symm, hia, hib]

/-- For `j ∉ {a, b}`, `(a, j)` is an edge of `G_b^a` iff `(a, j)` or `(b, j)` is in `G`. -/
theorem kelmansGraph_toDigraph_adj_aj (G : MixedGraph V) (a b : V) {j : V}
    (hja : j ≠ a) (hjb : j ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj a j ↔ G.toDigraph.Adj a j ∨ G.toDigraph.Adj b j := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hja, hjb, hja.symm]

/-- For `a ≠ b` and `j ∉ {a, b}`, `(b, j)` is an edge of `G_b^a` iff both `(a, j)` and `(b, j)`
are in `G`. -/
theorem kelmansGraph_toDigraph_adj_bj (G : MixedGraph V) {a b : V} (hab : a ≠ b) {j : V}
    (hja : j ≠ a) (hjb : j ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj b j ↔ G.toDigraph.Adj a j ∧ G.toDigraph.Adj b j := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  simp [hab.symm, hja, hjb, hjb.symm]

/-- For `i, j ∉ {a, b}`, `(i, j)` is unchanged in `kelmansGraph G a b`. -/
theorem kelmansGraph_toDigraph_adj_other (G : MixedGraph V) (a b : V) {i j : V}
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    (kelmansGraph G a b).toDigraph.Adj i j ↔ G.toDigraph.Adj i j := by
  rw [kelmansGraph_toDigraph_adj, kelmansDirRel_def]
  by_cases hij : i = j
  · subst hij
    simp [MixedGraph.toDigraph_adj]
  · simp [hij, hia, hib, hja, hjb]

/-- The mixed-graph Kelmans transformation preserves `mixedSize` whenever `a ≠ b`. -/
theorem kelmansGraph_mixedSize [Fintype V] (G : MixedGraph V) [DecidableRel G.digon.Adj]
    [DecidableRel G.arc] {a b : V} (hab : a ≠ b) :
    mixedSize (kelmansGraph G a b) = mixedSize G := by
  rw [← sum_outDeg_eq_mixedSize, ← sum_outDeg_eq_mixedSize]
  have hsplit : ∀ f : V → ℕ,
      ∑ u : V, f u = f a + f b + ∑ u ∈ (Finset.univ.erase a).erase b, f u := fun f ↦ by
    have ha : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
    have hb : b ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]
  rw [hsplit (outDeg (kelmansGraph G a b)), hsplit (outDeg G)]
  have hother : ∀ u ∈ (Finset.univ.erase a).erase b,
      outDeg (kelmansGraph G a b) u = outDeg G u := fun u hu ↦ by
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [outDeg_def, outDeg_def, outNeighbors_def, outNeighbors_def]
    simp_rw [Finset.card_filter]
    rw [hsplit, hsplit]
    have hsum_eq :
        ∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph G a b).toDigraph.Adj u v then 1 else 0) =
          ∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj u v then 1 else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp only [kelmansGraph_toDigraph_adj_other G a b hua hub hva hvb]
    rw [hsum_eq]
    simp only [kelmansGraph_toDigraph_adj_ia G a b hua hub,
      kelmansGraph_toDigraph_adj_ib G hab hua hub]
    by_cases h1 : G.toDigraph.Adj u a <;> by_cases h2 : G.toDigraph.Adj u b <;>
      simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]
  have hsum_other :
      ∑ u ∈ (Finset.univ.erase a).erase b, outDeg (kelmansGraph G a b) u =
        ∑ u ∈ (Finset.univ.erase a).erase b, outDeg G u :=
    Finset.sum_congr rfl hother
  have hab_sum :
      outDeg (kelmansGraph G a b) a + outDeg (kelmansGraph G a b) b =
        outDeg G a + outDeg G b := by
    rw [outDeg_def, outDeg_def, outDeg_def, outDeg_def,
      outNeighbors_def, outNeighbors_def, outNeighbors_def, outNeighbors_def]
    simp_rw [Finset.card_filter]
    rw [hsplit, hsplit, hsplit, hsplit]
    have hirr : ∀ (H : MixedGraph V) (u : V), ¬ H.toDigraph.Adj u u := fun H u ↦ by
      simp [MixedGraph.toDigraph_adj]
    simp only [hirr, ↓reduceIte, zero_add, add_zero,
      kelmansGraph_toDigraph_adj_ab G hab, kelmansGraph_toDigraph_adj_ba G hab]
    have hpair :
        (∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph G a b).toDigraph.Adj a v then 1 else 0)) +
          (∑ v ∈ (Finset.univ.erase a).erase b,
            (if (kelmansGraph G a b).toDigraph.Adj b v then 1 else 0)) =
        (∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj a v then 1 else 0)) +
          (∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj b v then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
      have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp only [kelmansGraph_toDigraph_adj_aj G a b hva hvb,
        kelmansGraph_toDigraph_adj_bj G hab hva hvb]
      by_cases h1 : G.toDigraph.Adj a v <;> by_cases h2 : G.toDigraph.Adj b v <;>
        simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]
    omega
  omega

end KelmansGraph

end Papers.arxiv_2112_01721
