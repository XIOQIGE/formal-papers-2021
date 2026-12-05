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

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2112_01721.Defs

import PaperLib.Analysis.Matrix.SpectralSpread
import PaperLib.Combinatorics.SpectralGraph.TreeConvexRadius
import PaperLib.LinearAlgebra.Matrix.NonnegEquitable

/-!
# Sharp Lower Bound on the $A_\alpha$-Spectral Radius of Mixed Trees

This module formalizes the digon-component decomposition of mixed trees and the sharp lower bound
for the $A_\alpha$-spectral radius of a mixed tree from Yen-Jen Cheng, Louis Kao, and
Chih-Wen Weng, *Sharp bounds of the $A_\alpha$-spectral radii of mixed trees*
(`arXiv:2112.01721`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Digon components of a mixed tree:
  `IsMixedTree.digon_isAcyclic`, `IsMixedTree.isTree_digon_component`,
  `IsMixedTree.natCard_digon_components`, `IsMixedTree.card_digon_components`,
  `IsMixedTree.exists_digon_component_ncard_ge_ceil`,
  `IsMixedTree.exists_digon_component_card_ge_ceil`.
* Undirected tree path lower bound (Nikiforov--Pastén--Rojo--Soto):
  `theorem_tnprs_lower_bound`, `theorem_tnprs_eq_iff_mixedIso`.
* Sharp lower bound for mixed trees and attainment by $P_n$:
  `theorem_lwr_real_div_eq`, `theorem_lwr_lower_bound`, `mixedSize_mixedPath`,
  `theorem_lwr_attainment`.

## Source correspondence

Corresponds to Theorem `\label{lwr}` (Section `\label{s1}`) and Section `\label{s4}`
(`\label{tnprs}` and the proof of Theorem `\label{lwr}`) of
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_01721

open scoped BigOperators

/-! ### 1. Digon components of a mixed tree -/

section DigonComponents

variable {V : Type*}

/-- Removing all oriented arcs from a mixed tree leaves an acyclic undirected digon graph. -/
theorem IsMixedTree.digon_isAcyclic {T : MixedGraph V} (hT : IsMixedTree T) :
    T.digon.IsAcyclic :=
  ((isMixedTree_iff T).mp hT).isAcyclic.anti T.digon_le_underlyingGraph

/-- Every connected component of the digon graph of a mixed tree is a tree. -/
theorem IsMixedTree.isTree_digon_component {T : MixedGraph V} (hT : IsMixedTree T)
    (c : T.digon.ConnectedComponent) :
    c.toSimpleGraph.IsTree :=
  hT.digon_isAcyclic.isTree_connectedComponent c

/-- A finite mixed tree of order $n$ and size $m$ has exactly $2n - m - 1$ digon components. -/
theorem IsMixedTree.natCard_digon_components [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    Nat.card T.digon.ConnectedComponent = 2 * Fintype.card V - mixedSize T - 1 := by
  have hforest : T.digon.edgeSet.ncard + Nat.card T.digon.ConnectedComponent = Nat.card V :=
    hT.digon_isAcyclic.ncard_edgeSet_add_card_connectedComponent
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hdig : T.digon.edgeSet.ncard = T.digonCount := by
    rw [MixedGraph.digonCount_def, MixedGraph.digonFinset_def, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset]
  have hid := hT.size_identities
  omega

/-- `Fintype.card` version of `IsMixedTree.natCard_digon_components`: a finite mixed tree of
order $n$ and size $m$ has $2n - m - 1$ connected components after deleting all oriented arcs. -/
theorem IsMixedTree.card_digon_components [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    [Fintype T.digon.ConnectedComponent] (hT : IsMixedTree T) :
    Fintype.card T.digon.ConnectedComponent = 2 * Fintype.card V - mixedSize T - 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact hT.natCard_digon_components

/-- On a finite mixed tree, the real quotient $n / (2n - m - 1)$ agrees with the quotient by the
natural-number subtraction $(2n - m - 1 : \mathbb{N})$. -/
theorem theorem_lwr_real_div_eq [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    (Fintype.card V : ℝ) / ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) / (2 * (Fintype.card V : ℝ) - (mixedSize T : ℝ) - 1) := by
  congr 1
  have hid := hT.size_identities
  have hle1 : mixedSize T ≤ 2 * Fintype.card V := by omega
  have hle2 : 1 ≤ 2 * Fintype.card V - mixedSize T := by omega
  rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- Pigeonhole bound (`Set.ncard` form): a finite mixed tree of order $n$ and size $m$ has a
digon component of order at least $\lceil n / (2n - m - 1) \rceil$. -/
theorem IsMixedTree.exists_digon_component_ncard_ge_ceil [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc] (hT : IsMixedTree T) :
    ∃ c : T.digon.ConnectedComponent,
      Nat.ceil ((Fintype.card V : ℝ) / ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ)) ≤
        c.supp.ncard := by
  classical
  have hcard_c :
      Fintype.card T.digon.ConnectedComponent = 2 * Fintype.card V - mixedSize T - 1 :=
    hT.card_digon_components
  have hpos_nat : 0 < Fintype.card T.digon.ConnectedComponent := by
    have hid := hT.size_identities
    omega
  have hne : (Finset.univ : Finset T.digon.ConnectedComponent).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos_nat)
  obtain ⟨c, _, hc_max⟩ :=
    Finset.exists_max_image Finset.univ (fun c' : T.digon.ConnectedComponent ↦ c'.supp.ncard) hne
  refine ⟨c, Nat.ceil_le.mpr ?_⟩
  have hsum : ∑ c' : T.digon.ConnectedComponent, c'.supp.ncard = Fintype.card V := by
    rw [SimpleGraph.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  have hle_mul :
      Fintype.card V ≤ Fintype.card T.digon.ConnectedComponent * c.supp.ncard := by
    calc
      Fintype.card V = ∑ c' : T.digon.ConnectedComponent, c'.supp.ncard := hsum.symm
      _ ≤ ∑ _c' : T.digon.ConnectedComponent, c.supp.ncard :=
        Finset.sum_le_sum fun c' _ ↦ hc_max c' (Finset.mem_univ c')
      _ = Fintype.card T.digon.ConnectedComponent * c.supp.ncard := by
        simp
  have hpos_real : (0 : ℝ) < ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ) := by
    have hpos_sub : 0 < 2 * Fintype.card V - mixedSize T - 1 := by omega
    exact_mod_cast hpos_sub
  rw [div_le_iff₀ hpos_real]
  have hle_real :
      (Fintype.card V : ℝ) ≤
        ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ) * (c.supp.ncard : ℝ) := by
    rw [← hcard_c]
    exact_mod_cast hle_mul
  linarith

/-- Pigeonhole bound (`Fintype.card` form): a finite mixed tree of order $n$ and size $m$ has a
digon component of order at least $\lceil n / (2n - m - 1) \rceil$. -/
theorem IsMixedTree.exists_digon_component_card_ge_ceil [Fintype V] {T : MixedGraph V}
    [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    [∀ c : T.digon.ConnectedComponent, Fintype c.supp] (hT : IsMixedTree T) :
    ∃ c : T.digon.ConnectedComponent,
      Nat.ceil ((Fintype.card V : ℝ) / ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ)) ≤
        Fintype.card c.supp := by
  obtain ⟨c, hc⟩ := hT.exists_digon_component_ncard_ge_ceil
  refine ⟨c, ?_⟩
  simpa [SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] using hc

end DigonComponents

/-! ### 2. Path lower bound for undirected trees -/

section UndirectedTreeLowerBound

/-- For any finite tree $T$ of order $n$ and any $\alpha \in [0, 1]$, the $A_\alpha$-spectral
radius satisfies $\rho_\alpha(T) \ge \rho_\alpha(P_n)$, with equality if and only if $T$ is
isomorphic to the path $P_n$. -/
theorem theorem_tnprs_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius (mixedPath (Fintype.card V)) α ≤
      aAlphaRadius (MixedGraph.ofSimpleGraph T) α ∧
    (aAlphaRadius (MixedGraph.ofSimpleGraph T) α =
        aAlphaRadius (mixedPath (Fintype.card V)) α ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  rw [aAlphaRadius_ofSimpleGraph, aAlphaRadius_mixedPath]
  exact ⟨hT.convexAdjSpectralRadius_pathGraph_le hα0 hα1,
    hT.convexAdjSpectralRadius_eq_pathGraph_iff_nonempty_iso hα0 hα1⟩

/-- Mixed-graph isomorphism form of the equality characterization for undirected trees:
$\rho_\alpha(T) = \rho_\alpha(P_n)$ if and only if `MixedGraph.ofSimpleGraph T` is isomorphic
as a mixed graph to `mixedPath n`. -/
theorem theorem_tnprs_eq_iff_mixedIso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius (MixedGraph.ofSimpleGraph T) α =
        aAlphaRadius (mixedPath (Fintype.card V)) α ↔
      Nonempty ((MixedGraph.ofSimpleGraph T).Iso (mixedPath (Fintype.card V))) := by
  rw [(theorem_tnprs_lower_bound hT hα0 hα1).2]
  constructor
  · rintro ⟨φ⟩
    exact ⟨{
      toEquiv := φ.toEquiv
      map_digon_iff' := by
        intro u v
        simp [mixedPath_digon_adj, φ.map_rel_iff]
      map_arc_iff' := by
        intro u v
        simp [mixedPath_arc]
    }⟩
  · rintro ⟨ψ⟩
    exact ⟨{
      toEquiv := ψ.toEquiv
      map_rel_iff' := by
        intro u v
        have h := ψ.map_digon_iff (u := u) (v := v)
        simpa [mixedPath_digon_adj] using h
    }⟩

end UndirectedTreeLowerBound

/-! ### 3. Sharp lower bound for mixed trees and attainment -/

section MixedTreeLowerBound

private theorem digon_component_degree_le_outDeg {V : Type*} [Fintype V]
    (T : MixedGraph V) [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (c : T.digon.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj]
    (u : c) :
    c.toSimpleGraph.degree u ≤ outDeg T u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, outDeg_def]
  have hsub :
      (c.toSimpleGraph.neighborFinset u).map (Function.Embedding.subtype _) ⊆
        outNeighbors T u.1 := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    have hadj : c.toSimpleGraph.Adj u v :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hdig : T.digon.Adj u.1 v.1 :=
      (c.toSimpleGraph_adj u.2 v.2).mp hadj
    exact (mem_outNeighbors T u.1 v.1).mpr ((MixedGraph.toDigraph_adj T u.1 v.1).mpr (.inl hdig))
  calc
    (c.toSimpleGraph.neighborFinset u).card =
        ((c.toSimpleGraph.neighborFinset u).map (Function.Embedding.subtype _)).card := by
      rw [Finset.card_map]
    _ ≤ (outNeighbors T u.1).card := Finset.card_le_card hsub

private theorem digon_component_convexAdjMatrix_nonneg {V : Type*} [DecidableEq V]
    (T : MixedGraph V) (c : T.digon.ConnectedComponent)
    [Fintype c] [DecidableRel c.toSimpleGraph.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : c) :
    0 ≤ c.toSimpleGraph.convexAdjMatrix α u v := by
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.convexAdjMatrix_apply_self]
    exact mul_nonneg hα0 (Nat.cast_nonneg _)
  · rw [SimpleGraph.convexAdjMatrix_apply_ne _ α huv]
    split_ifs <;> linarith

private theorem digon_component_convexAdjMatrix_le_submatrix {V : Type*} [Fintype V]
    [DecidableEq V] (T : MixedGraph V) [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (c : T.digon.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : c) :
    c.toSimpleGraph.convexAdjMatrix α u v ≤
      (aAlphaMatrix T α).submatrix Subtype.val Subtype.val u v := by
  rw [Matrix.submatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.convexAdjMatrix_apply_self, aAlphaMatrix_apply_self]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (digon_component_degree_le_outDeg T c u)) hα0
  · have hval : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    rw [SimpleGraph.convexAdjMatrix_apply_ne _ α huv, aAlphaMatrix_apply_ne T α hval]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hdig : T.digon.Adj u.1 v.1 := (c.toSimpleGraph_adj u.2 v.2).mp h1
      exact h2 ((MixedGraph.toDigraph_adj T u.1 v.1).mpr (.inl hdig))
    · linarith
    · exact le_rfl

/-- Sharp lower bound on the $A_\alpha$-spectral radius of a mixed tree: if $T$ is a finite mixed
tree of order $n$ and size $m$ and $\alpha \in [0, 1]$, then
$\rho_\alpha(P_k) \le \rho_\alpha(T)$ where $k = \lceil n / (2n - m - 1) \rceil$. -/
theorem theorem_lwr_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : MixedGraph V) [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius
        (mixedPath
          (Nat.ceil
            ((Fintype.card V : ℝ) / (2 * (Fintype.card V : ℝ) - (mixedSize T : ℝ) - 1)))) α ≤
      aAlphaRadius T α := by
  classical
  rw [← theorem_lwr_real_div_eq hT]
  obtain ⟨c, hc_ge⟩ := hT.exists_digon_component_ncard_ge_ceil
  have hc_card :
      Nat.ceil ((Fintype.card V : ℝ) / ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ)) ≤
        Fintype.card c := by
    simpa [SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] using hc_ge
  have htree : c.toSimpleGraph.IsTree := hT.isTree_digon_component c
  let k : ℕ :=
    Nat.ceil ((Fintype.card V : ℝ) / ((2 * Fintype.card V - mixedSize T - 1 : ℕ) : ℝ))
  calc
    aAlphaRadius (mixedPath k) α
      = (SimpleGraph.pathGraph k).convexAdjSpectralRadius α :=
      aAlphaRadius_mixedPath k α
    _ ≤ (SimpleGraph.pathGraph (Fintype.card c)).convexAdjSpectralRadius α :=
      SimpleGraph.convexAdjSpectralRadius_pathGraph_mono hc_card hα0 hα1
    _ ≤ c.toSimpleGraph.convexAdjSpectralRadius α :=
      htree.convexAdjSpectralRadius_pathGraph_le hα0 hα1
    _ = (c.toSimpleGraph.convexAdjMatrix α).perronRoot := by
      rw [SimpleGraph.convexAdjSpectralRadius_def, Matrix.perronRoot_eq_realSpectralRadius]
    _ ≤ ((aAlphaMatrix T α).submatrix Subtype.val Subtype.val).perronRoot :=
      Matrix.perronRoot_mono_of_nonneg
        (digon_component_convexAdjMatrix_nonneg T c hα0 hα1)
        (digon_component_convexAdjMatrix_le_submatrix T c hα0 hα1)
    _ ≤ (aAlphaMatrix T α).perronRoot :=
      Matrix.perronRoot_submatrix_inj_le (aAlphaMatrix_nonneg T hα0 hα1) Subtype.val_injective
    _ = aAlphaRadius T α := (aAlphaRadius_def T α).symm

/-- The mixed path $P_n$ of order $n$ has size $2n - 2$. -/
theorem mixedSize_mixedPath (n : ℕ) :
    mixedSize (mixedPath n) = 2 * n - 2 := by
  by_cases hn : n = 0
  · subst hn
    rw [← sum_outDeg_eq_mixedSize]
    simp
  · have hT : IsMixedTree (mixedPath n) := isMixedTree_mixedPath hn
    have hid := hT.size_identities
    have harc : (mixedPath n).arcCount = 0 := by
      rw [MixedGraph.arcCount_def, MixedGraph.arcFinset_def]
      simp
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    omega

/-- Attainment of the lower bound by $P_n$: for every $n \ge 1$ and $\alpha \in \mathbb{R}$,
`mixedPath n` is a mixed tree of size $2n - 2$, satisfies
$\lceil n / (2n - m - 1) \rceil = n$, and attains the lower bound with equality. -/
theorem theorem_lwr_attainment {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    IsMixedTree (mixedPath n) ∧
    mixedSize (mixedPath n) = 2 * n - 2 ∧
    Nat.ceil ((n : ℝ) / (2 * (n : ℝ) - (mixedSize (mixedPath n) : ℝ) - 1)) = n ∧
    aAlphaRadius (mixedPath n) α =
      aAlphaRadius
        (mixedPath
          (Nat.ceil ((n : ℝ) / (2 * (n : ℝ) - (mixedSize (mixedPath n) : ℝ) - 1)))) α := by
  have htree : IsMixedTree (mixedPath n) := isMixedTree_mixedPath hn
  have hsize : mixedSize (mixedPath n) = 2 * n - 2 := mixedSize_mixedPath n
  have hceil :
      Nat.ceil ((n : ℝ) / (2 * (n : ℝ) - (mixedSize (mixedPath n) : ℝ) - 1)) = n := by
    rw [hsize]
    have h2le : 2 ≤ 2 * n := by omega
    have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    have hden : 2 * (n : ℝ) - (2 * (n : ℝ) - 2) - 1 = 1 := by ring
    rw [hden, div_one, Nat.ceil_natCast]
  refine ⟨htree, hsize, hceil, ?_⟩
  rw [hceil]

end MixedTreeLowerBound

end Papers.arxiv_2112_01721
