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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure

/-!
# Lower Bound Conjectures, Triangulated Graphs, and Section 5.1 Remarks

Formalization of Section 5.1 (lower bounds, conjectures, and the three Section 5.1 remarks) and
the Section 2 triangulated-graph characterization of Alain Hertz, Hadrien Mélot, Sébastien Bonte,
and Gauvain Devillez, *Lower Bounds and properties for the average number of colors in the
non-equivalent colorings of a graph* (`arXiv:2104.14172v1`), proved under standard Lean axioms.

## Source correspondence (`avcolLB.tex`, `arXiv:2104.14172v1`)

- Section 2 (line 209): `isSimplicial_iff_induce_neighborSet_eq_top`, `IsTriangulated`,
  `isTriangulated_iff_forall_induce_neighborSet_eq_top`, `isTriangulated_iff_isChordal`.
- Section 5.1 (lines 668–731): `lowerBoundEmpty`, `lowerBoundClique`, `lowerBoundStar`, closed
  forms, simplicial edge-deletion chain, `ConjChiFor`, `ConjDeltaFor`, `ConjEmptyFor`, `ConjChi`,
  `ConjDelta`, `ConjEmpty`, invariance, and implications.
- Section 5.1 (lines 750–755): `conjDeltaFor_iff_conjEmptyFor_induce_compl_of_isUniversal`,
  `conjDelta_maxDegree_eq_iff_conjEmpty`, `completeBipartiteGraph_two_three_vs_clique_sum_bot`,
  `completeBipartiteGraph_two_four_deleteEdges_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Finset Nat

section LowerBounds

/-- The empty-graph lower bound $L_1(n) := \mathcal{A}(\overline{K_n})$ on `n` vertices. -/
noncomputable def lowerBoundEmpty (n : ℕ) : ℚ := (⊥ : SimpleGraph (Fin n)).avgColorCount
/-- Definitional unfolding of `lowerBoundEmpty`. -/
lemma lowerBoundEmpty_def (n : ℕ) :
    lowerBoundEmpty n = (⊥ : SimpleGraph (Fin n)).avgColorCount := by rfl

private lemma bell_le_bell_succ (n : ℕ) : n.bell ≤ (n + 1).bell := by
  rw [Nat.bell_succ]
  simpa using Finset.single_le_sum (f := fun i ↦ n.choose i * (n - i).bell)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))

/-- Closed-form Bell-number formula $L_1(n) = (B_{n+1} - B_n) / B_n$. -/
theorem lowerBoundEmpty_eq (n : ℕ) :
    lowerBoundEmpty n = (((n + 1).bell : ℚ) - (n.bell : ℚ)) / (n.bell : ℚ) := by
  rw [lowerBoundEmpty_def, avgColorCount_bot, Nat.card_fin, Nat.cast_sub (bell_le_bell_succ n)]

/-- The clique-plus-isolates lower bound $L_2(n, r) := \mathcal{A}(K_r \oplus_g (n - r) K_1)$. -/
noncomputable def lowerBoundClique (n r : ℕ) : ℚ :=
  ((⊤ : SimpleGraph (Fin r)) ⊕g (⊥ : SimpleGraph (Fin (n - r)))).avgColorCount
/-- Definitional unfolding of `lowerBoundClique`. -/
lemma lowerBoundClique_def (n r : ℕ) : lowerBoundClique n r =
    ((⊤ : SimpleGraph (Fin r)) ⊕g (⊥ : SimpleGraph (Fin (n - r)))).avgColorCount := by rfl

/-- Closed-form Stirling formula for $L_2(n, r)$ when $r \le n$. -/
theorem lowerBoundClique_eq {n r : ℕ} (hrn : r ≤ n) :
    lowerBoundClique n r =
      ((∑ k ∈ Finset.Icc r n, k * ∑ i ∈ Finset.range (r + 1),
          (k - i).choose (r - i) * r.choose i * (r - i)! *
            (n - r).stirlingSecond (k - i) : ℕ) : ℚ) /
      ((∑ k ∈ Finset.Icc r n, ∑ i ∈ Finset.range (r + 1),
          (k - i).choose (r - i) * r.choose i * (r - i)! *
            (n - r).stirlingSecond (k - i) : ℕ) : ℚ) := by
  rw [lowerBoundClique_def, avgColorCount_top_sum_bot, Nat.card_fin, Nat.card_fin,
    Nat.add_sub_cancel' hrn]
  congr 2
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg (k * ·) <|
      Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The star-plus-isolates lower bound
$L_3(n, r) := \mathcal{A}(K_{1, r - 1} \oplus_g (n - r) K_1)$. -/
noncomputable def lowerBoundStar (n r : ℕ) : ℚ :=
  (completeBipartiteGraph Unit (Fin (r - 1)) ⊕g (⊥ : SimpleGraph (Fin (n - r)))).avgColorCount
/-- Definitional unfolding of `lowerBoundStar`. -/
lemma lowerBoundStar_def (n r : ℕ) : lowerBoundStar n r =
    (completeBipartiteGraph Unit (Fin (r - 1)) ⊕g (⊥ : SimpleGraph (Fin (n -
      r)))).avgColorCount := by
  rfl

/-- Closed-form Bell-number formula for $L_3(n, r)$ when $1 \le r$. -/
theorem lowerBoundStar_eq {n r : ℕ} (hr1 : 1 ≤ r) :
    lowerBoundStar n r =
      ((∑ i ∈ Finset.range (n - r + 1), (n - r).choose i * (r + i).bell : ℕ) : ℚ) /
      ((∑ i ∈ Finset.range (n - r + 1), (n - r).choose i * (r + i - 1).bell : ℕ) : ℚ) := by
  rw [lowerBoundStar_def, avgColorCount_completeBipartiteGraph_unique_sum_bot,
    Nat.card_fin, Nat.card_fin, show 1 + (r - 1) = r by omega]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [show r - 1 + i = r + i - 1 by omega]

end LowerBounds

section SimplicialEdgeDeletionAndChain

private lemma card_edgeFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {v w : V} (hvw : H.Adj v w) :
    #(H.deleteEdges {s(v, w)}).edgeFinset < #H.edgeFinset := by
  have hsub : (H.deleteEdges {s(v, w)}).edgeFinset = H.edgeFinset.erase s(v, w) := by
    ext e; simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  exact hsub ▸ Finset.card_erase_lt_of_mem ((H.mem_edgeFinset).mpr hvw)

private lemma isChordal_avgColorCount_bot_aux {V : Type*} [Fintype V] :
    ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], #H.edgeFinset = m → H.IsChordal →
      (H = ⊥ ∧ (⊥ : SimpleGraph V).avgColorCount = H.avgColorCount) ∨
        (H ≠ ⊥ ∧ (⊥ : SimpleGraph V).avgColorCount < H.avgColorCount) := by
  classical
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H _ hm hH
    by_cases hbot : H = ⊥
    · exact Or.inl ⟨hbot, by subst hbot; rfl⟩
    · refine Or.inr ⟨hbot, ?_⟩
      obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hbot
      have : Nonempty H.support := ⟨⟨a, b, hab⟩⟩
      obtain ⟨v, hv_simp⟩ := (hH.induce H.support).exists_isSimplicial
      obtain ⟨w, hvw⟩ := v.2
      have hv_simp_H : H.IsSimplicial v.1 := by
        rw [isSimplicial_iff]; intro x hx y hy hxy
        exact hv_simp (x := ⟨x, H.neighborSet_subset_support v.1 hx⟩) hx
          (y := ⟨y, H.neighborSet_subset_support v.1 hy⟩) hy (Subtype.coe_ne_coe.mp hxy)
      let H' := H.deleteEdges {s(v.1, w)}
      have hlt_avg := avgColorCount_deleteEdges_lt_of_isSimplicial H v.1 hv_simp_H hvw
      rcases ih #H'.edgeFinset (hm ▸ card_edgeFinset_deleteEdges_singleton H hvw)
          H' rfl (hH.deleteEdges_singleton_of_isSimplicial hv_simp_H) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.symm ▸ hlt_avg
      · exact h.trans hlt_avg

/-- Every finite chordal graph `G` satisfies $\mathcal{A}(\overline{K_n}) \le \mathcal{A}(G)$. -/
theorem avgColorCount_bot_le_of_isChordal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : (⊥ : SimpleGraph V).avgColorCount ≤ G.avgColorCount := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  rcases isChordal_avgColorCount_bot_aux #G.edgeFinset G rfl hG with ⟨_, h⟩ | ⟨_, h⟩
  · exact le_of_eq h
  · exact le_of_lt h
/-- Every non-edgeless finite chordal graph `G` satisfies
$\mathcal{A}(\overline{K_n}) < \mathcal{A}(G)$. -/
theorem avgColorCount_bot_lt_of_isChordal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hne : G ≠ ⊥) : (⊥ : SimpleGraph V).avgColorCount < G.avgColorCount := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  rcases isChordal_avgColorCount_bot_aux #G.edgeFinset G rfl hG with ⟨hbot, _⟩ | ⟨_, h⟩
  · exact False.elim (hne hbot)
  · exact h
private lemma lowerBoundEmpty_eq_bot_avgColorCount {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) : lowerBoundEmpty n = (⊥ : SimpleGraph V).avgColorCount :=
  (Iso.avgColorCount_eq (⟨Fintype.equivFinOfCardEq hcard, by simp⟩ :
    (⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin n)))).symm
/-- For $r \le n$, $L_1(n) \le L_2(n, r)$ via simplicial edge deletion down to $\overline{K_n}$. -/
theorem lowerBoundEmpty_le_lowerBoundClique {n r : ℕ} (hrn : r ≤ n) :
    lowerBoundEmpty n ≤ lowerBoundClique n r := by
  have hcard : Fintype.card (Fin r ⊕ Fin (n - r)) = n := by simp [Fintype.card_sum]; omega
  rw [lowerBoundClique_def, lowerBoundEmpty_eq_bot_avgColorCount hcard]
  exact avgColorCount_bot_le_of_isChordal (isChordal_top.sum isChordal_bot)
/-- For $2 \le r \le n$, $L_1(n) < L_2(n, r)$. -/
theorem lowerBoundEmpty_lt_lowerBoundClique {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    lowerBoundEmpty n < lowerBoundClique n r := by
  let H := (⊤ : SimpleGraph (Fin r)) ⊕g (⊥ : SimpleGraph (Fin (n - r)))
  have hne : H ≠ ⊥ := fun h ↦ by
    have hadj : H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) := by simp [H, Fin.ext_iff]
    rwa [h] at hadj
  have hcard : Fintype.card (Fin r ⊕ Fin (n - r)) = n := by simp [Fintype.card_sum]; omega
  rw [lowerBoundClique_def, lowerBoundEmpty_eq_bot_avgColorCount hcard]
  exact avgColorCount_bot_lt_of_isChordal (isChordal_top.sum isChordal_bot) hne
/-- For $1 \le r \le n$, $L_1(n) \le L_3(n, r)$ via simplicial edge deletion down to
$\overline{K_n}$. -/
theorem lowerBoundEmpty_le_lowerBoundStar {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    lowerBoundEmpty n ≤ lowerBoundStar n r := by
  have hH := (isTree_completeBipartiteGraph_unique (α := Unit)
    (Fin (r - 1))).isAcyclic.isChordal.sum (isChordal_bot (V := Fin (n - r)))
  have hcard : Fintype.card ((Unit ⊕ Fin (r - 1)) ⊕ Fin (n - r)) = n := by
    simp [Fintype.card_sum]; omega
  rw [lowerBoundStar_def, lowerBoundEmpty_eq_bot_avgColorCount hcard]
  exact avgColorCount_bot_le_of_isChordal hH
/-- For $2 \le r \le n$, $L_1(n) < L_3(n, r)$. -/
theorem lowerBoundEmpty_lt_lowerBoundStar {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    lowerBoundEmpty n < lowerBoundStar n r := by
  let H := completeBipartiteGraph Unit (Fin (r - 1)) ⊕g (⊥ : SimpleGraph (Fin (n - r)))
  have hH : H.IsChordal :=
    (isTree_completeBipartiteGraph_unique (Fin (r - 1))).isAcyclic.isChordal.sum isChordal_bot
  have hne : H ≠ ⊥ := fun h ↦ by
    have hadj : H.Adj (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr ⟨0, by omega⟩)) := by simp [H]
    rwa [h] at hadj
  have hcard : Fintype.card ((Unit ⊕ Fin (r - 1)) ⊕ Fin (n - r)) = n := by
    simp [Fintype.card_sum]; omega
  rw [lowerBoundStar_def, lowerBoundEmpty_eq_bot_avgColorCount hcard]
  exact avgColorCount_bot_lt_of_isChordal hH hne
private lemma one_le_toNat_chromaticNumber {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.chromaticNumber.toNat ∧ G.chromaticNumber.toNat ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have hcol := G.colorable_of_fintype
  have hle : G.chromaticNumber ≤ Fintype.card V := hcol.chromaticNumber_le
  have hcoe : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
  exact ⟨by have h := hcol.chromaticNumber_pos; rwa [← hcoe, Nat.cast_pos] at h,
    by rwa [← hcoe, Nat.cast_le, ← Nat.card_eq_fintype_card] at hle⟩
/-- For any nonempty finite graph `G` of order `n`,
$L_1(n) \le \min\{L_2(n, \chi(G)), L_3(n, \Delta(G) + 1)\}$. -/
theorem lowerBoundEmpty_le_min_lowerBoundClique_lowerBoundStar {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerBoundEmpty (Fintype.card V) ≤
      min (lowerBoundClique (Fintype.card V) G.chromaticNumber.toNat)
        (lowerBoundStar (Fintype.card V) (G.maxDegree + 1)) := by
  obtain ⟨_, hchin⟩ := one_le_toNat_chromaticNumber G
  rw [Nat.card_eq_fintype_card] at hchin
  exact le_min (lowerBoundEmpty_le_lowerBoundClique hchin)
    (lowerBoundEmpty_le_lowerBoundStar (Nat.succ_pos _) G.maxDegree_lt_card_verts)
/-- Chain of lower-bound inequalities:
$L_1(n) \le \min\{L_2(n, \chi(G)), L_3(n, \Delta(G) + 1)\} \le \max\{\dots\}$. -/
theorem lowerBoundEmpty_le_min_le_max {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let l2 := lowerBoundClique (Fintype.card V) G.chromaticNumber.toNat
    let l3 := lowerBoundStar (Fintype.card V) (G.maxDegree + 1)
    lowerBoundEmpty (Fintype.card V) ≤ min l2 l3 ∧ min l2 l3 ≤ max l2 l3 :=
  ⟨lowerBoundEmpty_le_min_lowerBoundClique_lowerBoundStar G, min_le_max⟩

end SimplicialEdgeDeletionAndChain

section Conjectures

/-- Graph-wise chromatic lower-bound conjecture predicate: $\mathcal{A}(G) \ge L_2(n, \chi(G))$
with equality iff $G \simeq K_{\chi(G)} \cup (n - \chi(G)) K_1$. -/
def ConjChiFor {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  lowerBoundClique (Nat.card V) G.chromaticNumber.toNat ≤ G.avgColorCount ∧
    (G.avgColorCount = lowerBoundClique (Nat.card V) G.chromaticNumber.toNat ↔
      Nonempty (G ≃g ((⊤ : SimpleGraph (Fin G.chromaticNumber.toNat)) ⊕g
        (⊥ : SimpleGraph (Fin (Nat.card V - G.chromaticNumber.toNat))))))
/-- Definitional unfolding of `ConjChiFor`. -/
lemma conjChiFor_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    ConjChiFor G = (lowerBoundClique (Nat.card V) G.chromaticNumber.toNat ≤ G.avgColorCount ∧
      (G.avgColorCount = lowerBoundClique (Nat.card V) G.chromaticNumber.toNat ↔
        Nonempty (G ≃g ((⊤ : SimpleGraph (Fin G.chromaticNumber.toNat)) ⊕g
          (⊥ : SimpleGraph (Fin (Nat.card V - G.chromaticNumber.toNat))))))) := by rfl
/-- Graph-wise maximum-degree lower-bound conjecture predicate:
$\mathcal{A}(G) \ge L_3(n, \Delta(G) + 1)$ with equality iff
$G \simeq K_{1, \Delta(G)} \cup (n - \Delta(G) - 1) K_1$. -/
@[nolint unusedArguments]
def ConjDeltaFor {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ≤ G.avgColorCount ∧
    (G.avgColorCount = lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ↔
      Nonempty (G ≃g (completeBipartiteGraph Unit (Fin G.maxDegree) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1)))))))
/-- Definitional unfolding of `ConjDeltaFor`. -/
lemma conjDeltaFor_def {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ConjDeltaFor G = (lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ≤ G.avgColorCount ∧
      (G.avgColorCount = lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ↔
        Nonempty (G ≃g (completeBipartiteGraph Unit (Fin G.maxDegree) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1)))))))) := by rfl
/-- Graph-wise empty-graph lower-bound conjecture predicate:
$\mathcal{A}(G) \ge L_1(n)$ with equality iff $G \simeq \overline{K_n}$. -/
def ConjEmptyFor {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  lowerBoundEmpty (Nat.card V) ≤ G.avgColorCount ∧
    (G.avgColorCount = lowerBoundEmpty (Nat.card V) ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin (Nat.card V)))))
/-- Definitional unfolding of `ConjEmptyFor`. -/
lemma conjEmptyFor_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    ConjEmptyFor G = (lowerBoundEmpty (Nat.card V) ≤ G.avgColorCount ∧
      (G.avgColorCount = lowerBoundEmpty (Nat.card V) ↔
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin (Nat.card V)))))) := by rfl

/-- Universal chromatic-number lower-bound conjecture for $\mathcal{A}(G)$. -/
def ConjChi : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ConjChiFor G
/-- Definitional unfolding of `ConjChi`. -/
lemma conjChi_def : ConjChi = ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ConjChiFor G := by rfl

/-- Universal maximum-degree lower-bound conjecture for $\mathcal{A}(G)$. -/
def ConjDelta : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj], ConjDeltaFor G
/-- Definitional unfolding of `ConjDelta`. -/
lemma conjDelta_def :
    ConjDelta = ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
      ConjDeltaFor G := by rfl

/-- Universal empty-graph lower-bound conjecture for $\mathcal{A}(G)$. -/
def ConjEmpty : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ConjEmptyFor G
/-- Definitional unfolding of `ConjEmpty`. -/
lemma conjEmpty_def : ConjEmpty = ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ConjEmptyFor G := by rfl

private lemma iso_bot_fin_iff_eq_bot {V : Type*} [Finite V] {G : SimpleGraph V} :
    Nonempty (G ≃g (⊥ : SimpleGraph (Fin (Nat.card V)))) ↔ G = ⊥ := by
  classical
  have := Fintype.ofFinite V
  exact ⟨fun ⟨e⟩ ↦ by ext u v; simpa using e.map_rel_iff,
    fun h ↦ by subst h; exact ⟨⟨Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm, by simp⟩⟩⟩

private lemma conjEmptyFor_of_isEmpty {V : Type*} [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    ConjEmptyFor G := by
  rw [conjEmptyFor_def, Nat.card_of_isEmpty, avgColorCount_of_isEmpty, lowerBoundEmpty_def,
    avgColorCount_of_isEmpty]
  exact ⟨le_rfl, ⟨fun _ ↦ ⟨⟨Equiv.equivOfIsEmpty V (Fin 0), fun {u} ↦ IsEmpty.elim ‹_› u⟩⟩,
    fun _ ↦ rfl⟩⟩

/-- Isomorphism invariance of `ConjEmptyFor`. -/
theorem Iso.conjEmptyFor_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : ConjEmptyFor G ↔ ConjEmptyFor H := by
  rw [conjEmptyFor_def, conjEmptyFor_def, Nat.card_congr e.toEquiv, e.avgColorCount_eq]
  exact and_congr_right fun _ ↦ iff_congr Iff.rfl ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩,
    fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Isomorphism invariance of `ConjChiFor`. -/
theorem Iso.conjChiFor_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : ConjChiFor G ↔ ConjChiFor H := by
  rw [conjChiFor_def, conjChiFor_def, Nat.card_congr e.toEquiv, e.avgColorCount_eq,
    chromaticNumber_congr e]
  exact and_congr_right fun _ ↦ iff_congr Iff.rfl ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩,
    fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Isomorphism invariance of `ConjDeltaFor`. -/
theorem Iso.conjDeltaFor_iff {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : ConjDeltaFor G ↔ ConjDeltaFor H := by
  rw [conjDeltaFor_def, conjDeltaFor_def, Fintype.card_congr e.toEquiv, e.avgColorCount_eq,
    e.maxDegree_eq]
  exact and_congr_right fun _ ↦ iff_congr Iff.rfl ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩,
    fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

universe u

/-- Universe-polymorphic characterization of `ConjEmpty` over arbitrary finite vertex types. -/
theorem conjEmpty_iff_forall_finite :
    ConjEmpty ↔ ∀ {V : Type u} [Finite V] (G : SimpleGraph V), ConjEmptyFor G := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ (Iso.conjEmptyFor_iff
    (isoMapEquiv G Equiv.ulift.{u}.symm)).mpr (h (G.map Equiv.ulift.{u}.symm.toEmbedding))⟩
  have := Fintype.ofFinite V
  exact (Iso.conjEmptyFor_iff (isoMapEquiv G (Fintype.equivFin V))).mpr
    (h (Fintype.card V) (G.map (Fintype.equivFin V).toEmbedding))

/-- Universe-polymorphic characterization of `ConjChi` over arbitrary finite vertex types. -/
theorem conjChi_iff_forall_finite :
    ConjChi ↔ ∀ {V : Type u} [Finite V] (G : SimpleGraph V), ConjChiFor G := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ (Iso.conjChiFor_iff
    (isoMapEquiv G Equiv.ulift.{u}.symm)).mpr (h (G.map Equiv.ulift.{u}.symm.toEmbedding))⟩
  have := Fintype.ofFinite V
  exact (Iso.conjChiFor_iff (isoMapEquiv G (Fintype.equivFin V))).mpr
    (h (Fintype.card V) (G.map (Fintype.equivFin V).toEmbedding))

/-- Universe-polymorphic characterization of `ConjDelta` over nonempty finite vertex types. -/
theorem conjDelta_iff_forall_fintype :
    ConjDelta ↔ ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ConjDeltaFor G := by
  refine ⟨fun h V _ _ G _ ↦ ?_, fun h n G _ ↦ ?_⟩
  · classical
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
    let e : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    exact (Iso.conjDeltaFor_iff (isoMapEquiv G e)).mpr (h m (G.map e.toEmbedding))
  · classical
    let e : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)) := Equiv.ulift.{u}.symm
    exact (Iso.conjDeltaFor_iff (isoMapEquiv G e)).mpr
      (h (V := ULift.{u} (Fin (n + 1))) (G.map e.toEmbedding))

/-- `ConjChi` implies `ConjEmpty` at the graph level. -/
theorem conjEmptyFor_of_conjChiFor {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ConjChiFor G) : ConjEmptyFor G := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · exact conjEmptyFor_of_isEmpty G
  · rw [conjChiFor_def] at h; rw [conjEmptyFor_def]
    obtain ⟨hchi1, hchin⟩ := one_le_toNat_chromaticNumber G
    refine ⟨(lowerBoundEmpty_le_lowerBoundClique hchin).trans h.1,
      ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.avgColorCount_eq⟩⟩
    have hchi_eq1 : G.chromaticNumber.toNat = 1 := by
      by_contra hne1
      linarith [lowerBoundEmpty_lt_lowerBoundClique (by omega : 2 ≤ G.chromaticNumber.toNat) hchin,
        h.1]
    have hcol : G.Colorable 1 := by
      have := Fintype.ofFinite V
      have hne_top : G.chromaticNumber ≠ ⊤ :=
        (lt_of_le_of_lt G.colorable_of_fintype.chromaticNumber_le (ENat.natCast_lt_top _)).ne
      rw [← chromaticNumber_le_iff_colorable, ← ENat.natCast_toNat hne_top, hchi_eq1]
    exact iso_bot_fin_iff_eq_bot.mpr (colorable_one_iff.mp hcol)

/-- `ConjDelta` implies `ConjEmpty` at the graph level. -/
theorem conjEmptyFor_of_conjDeltaFor {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ConjDeltaFor G) : ConjEmptyFor G := by
  rw [conjDeltaFor_def] at h; rw [conjEmptyFor_def, Nat.card_eq_fintype_card]
  have hdeltan : G.maxDegree + 1 ≤ Fintype.card V := G.maxDegree_lt_card_verts
  refine ⟨(lowerBoundEmpty_le_lowerBoundStar (Nat.succ_pos _) hdeltan).trans h.1,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.avgColorCount_eq⟩⟩
  have hdeg0 : G.maxDegree = 0 := by
    by_contra hne0
    linarith [lowerBoundEmpty_lt_lowerBoundStar (by omega : 2 ≤ G.maxDegree + 1) hdeltan, h.1]
  rw [← Nat.card_eq_fintype_card]
  exact iso_bot_fin_iff_eq_bot.mpr (maxDegree_eq_zero_iff.mp hdeg0)

/-- The universal chromatic-number conjecture implies the universal empty-graph conjecture. -/
theorem conjEmpty_of_conjChi (h : ConjChi) : ConjEmpty :=
  fun n G ↦ conjEmptyFor_of_conjChiFor (h n G)

/-- The universal maximum-degree conjecture implies the universal empty-graph conjecture. -/
theorem conjEmpty_of_conjDelta (h : ConjDelta) : ConjEmpty := fun n G ↦ by
  cases n with
  | zero => exact conjEmptyFor_of_isEmpty G
  | succ m => classical exact conjEmptyFor_of_conjDeltaFor (h m G)

end Conjectures

section Triangulated

/-- A vertex `v` is simplicial in `G` if and only if `G[N(v)]` is complete. -/
theorem isSimplicial_iff_induce_neighborSet_eq_top {V : Type*} {G : SimpleGraph V} {v : V} :
    G.IsSimplicial v ↔ G.induce (G.neighborSet v) = ⊤ := by
  rw [isSimplicial_iff, induce_eq_top]

/-- A graph `G` is triangulated if every nonempty induced subgraph contains a simplicial vertex. -/
def IsTriangulated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSimplicial s
/-- Definitional unfolding of `IsTriangulated`. -/
lemma isTriangulated_def {V : Type*} (G : SimpleGraph V) :
    IsTriangulated G = (∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSimplicial s) := by rfl

/-- Characterization of `IsTriangulated` via completeness of induced neighbor graphs `G[N(v)]`. -/
theorem isTriangulated_iff_forall_induce_neighborSet_eq_top {V : Type*} {G : SimpleGraph V} :
    IsTriangulated G ↔
      ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).induce ((G.induce S).neighborSet s) = ⊤ := by
  simp only [isTriangulated_def, isSimplicial_iff_induce_neighborSet_eq_top]

/-- On finite vertex types, being triangulated is equivalent to being chordal. -/
theorem isTriangulated_iff_isChordal {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsTriangulated G ↔ G.IsChordal := by
  have := Fintype.ofFinite V; exact (tfae_isChordal (G := G)).out 3 1

end Triangulated

section Remarks

private def botFinIso {a b : ℕ} (h : a = b) :
    (⊥ : SimpleGraph (Fin a)) ≃g (⊥ : SimpleGraph (Fin b)) :=
  ⟨Equiv.cast (congrArg Fin h), by simp⟩

private def starSumZeroIsoJoinBotTop (m : ℕ) :
    (completeBipartiteGraph Unit (Fin m) ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      (⊥ : SimpleGraph (Fin m)).join (⊤ : SimpleGraph Unit) where
  toEquiv :=
    { toFun
        | Sum.inl (Sum.inl ()) => Sum.inr ()
        | Sum.inl (Sum.inr i) => Sum.inl i
        | Sum.inr j => j.elim0
      invFun | Sum.inl i => Sum.inl (Sum.inr i) | Sum.inr () => Sum.inl (Sum.inl ())
      left_inv | Sum.inl (Sum.inl ()) => rfl | Sum.inl (Sum.inr _) => rfl | Sum.inr j => j.elim0
      right_inv | Sum.inl _ => rfl | Sum.inr () => rfl }
  map_rel_iff' := by
    rintro ((⟨⟩ | i) | j) ((⟨⟩ | i') | j') <;>
      first | exact j.elim0 | exact j'.elim0 | simp [join_adj_inl, join_adj_inl_inr,
        join_adj_inr_inl]

private lemma maxDegree_eq_card_sub_one_of_isUniversal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    G.maxDegree = Fintype.card V - 1 := by
  classical
  have hnb : G.neighborFinset v = Finset.univ.erase v := by
    ext w; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ (G.ne_of_adj h).symm, fun h ↦ hv h.symm⟩
  have hdeg : G.degree v = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  exact le_antisymm (Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts)
    (hdeg ▸ G.degree_le_maxDegree v)

private lemma isUniversal_of_degree_eq_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = Fintype.card V - 1) :
    G.IsUniversal v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
  have heq : G.neighborFinset v = Finset.univ.erase v := Finset.eq_of_subset_of_card_le hsub <| by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      card_neighborFinset_eq_degree, hdeg]
  intro w hvw
  exact (G.mem_neighborFinset v w).mp (heq ▸ Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)

private lemma card_compl_singleton {V : Type*} [Fintype V] (v : V) :
    Nat.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.erase v) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- For a graph `G` with a universal vertex `v`, `ConjDeltaFor G ↔ ConjEmptyFor (G - v)`. -/
theorem conjDeltaFor_iff_conjEmptyFor_induce_compl_of_isUniversal {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    ConjDeltaFor G ↔ ConjEmptyFor (G.induce ({v}ᶜ : Set V)) := by
  have hΔ := maxDegree_eq_card_sub_one_of_isUniversal G hv
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsub0 : Fintype.card V - (G.maxDegree + 1) = 0 := by omega
  have hcard_c := card_compl_singleton v
  have havg := avgColorCount_of_isUniversal G hv
  have hL3 : lowerBoundStar (Fintype.card V) (G.maxDegree + 1) =
      lowerBoundEmpty (Nat.card ({v}ᶜ : Set V)) + 1 := by
    rw [lowerBoundStar_def, show G.maxDegree + 1 = Fintype.card V by omega, Nat.sub_self, hcard_c,
      (starSumZeroIsoJoinBotTop (Fintype.card V - 1)).avgColorCount_eq,
      avgColorCount_join, avgColorCount_unique (H := (⊤ : SimpleGraph Unit)), lowerBoundEmpty_def]
  rw [conjDeltaFor_def, conjEmptyFor_def, havg, hL3]
  refine ⟨fun ⟨hle, heq⟩ ↦ ⟨by linarith, ?_⟩, fun ⟨hle, heq⟩ ↦ ⟨by linarith, ?_⟩⟩
  · refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ by rw [e.avgColorCount_eq, lowerBoundEmpty_def]⟩
    obtain ⟨e⟩ := heq.mp (by linarith)
    let e' := (e.trans (Iso.sumCongr Iso.refl (botFinIso hsub0))).trans
      (starSumZeroIsoJoinBotTop G.maxDegree)
    refine iso_bot_fin_iff_eq_bot.mpr ?_
    ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [induce_adj, bot_adj, iff_false]; intro hxy
    have h1 := e'.map_rel_iff.mpr (hv (Ne.symm hx))
    have h2 := e'.map_rel_iff.mpr (hv (Ne.symm hy))
    have h3 := e'.map_rel_iff.mpr hxy
    rcases hv' : e' v with _ | ⟨⟩ <;> rcases hx' : e' x with _ | ⟨⟩ <;>
      rcases hy' : e' y with _ | ⟨⟩ <;> simp [hv', hx', hy', join_adj_inl] at h1 h2 h3
  · refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ by
        rw [← havg, e.avgColorCount_eq, ← hL3, lowerBoundStar_def, Nat.add_sub_cancel]⟩
    obtain ⟨e⟩ := heq.mp (by linarith)
    exact ⟨((Iso.induceComplJoinTopUnitOfIsUniversal G hv).symm.trans
      (Iso.joinCongr (e.trans (botFinIso (by omega))) Iso.refl)).trans
      ((starSumZeroIsoJoinBotTop G.maxDegree).symm.trans
        (Iso.sumCongr Iso.refl (botFinIso hsub0.symm)))⟩

/-- Proving `ConjDelta` when $\Delta(G) = n$ on $n + 1$ vertices is equivalent to `ConjEmpty` on
$n$ vertices. -/
theorem conjDelta_maxDegree_eq_iff_conjEmpty (n : ℕ) :
    (∀ (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
        G.maxDegree = n → ConjDeltaFor G) ↔
      (∀ (H : SimpleGraph (Fin n)), ConjEmptyFor H) := by
  classical
  refine ⟨fun hΔ H ↦ ?_, fun hE G _ hdeg ↦ ?_⟩
  · let G₀ : SimpleGraph (Fin n ⊕ Unit) := H.join (⊤ : SimpleGraph Unit)
    let eG := isoMapEquiv G₀ (Fintype.equivFinOfCardEq (by simp) : Fin n ⊕ Unit ≃ Fin (n + 1))
    have hv₀ : G₀.IsUniversal (Sum.inr ()) := fun x hx ↦ by
      rcases x with i | ⟨⟩
      · exact join_adj_inr_inl () i
      · exact False.elim (hx rfl)
    have hCG₀ : ConjDeltaFor G₀ := (Iso.conjDeltaFor_iff eG).mpr
      (hΔ _ (eG.maxDegree_eq.symm.trans
        (by simpa using maxDegree_eq_card_sub_one_of_isUniversal G₀ hv₀)))
    let f : H ≃g G₀.induce ({Sum.inr ()}ᶜ : Set (Fin n ⊕ Unit)) :=
      ⟨⟨fun i ↦ ⟨Sum.inl i, by simp⟩,
        fun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr (), h⟩ => False.elim (h rfl), fun _ ↦ rfl,
        fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr (), h⟩ => False.elim (h rfl)⟩,
        by simp [G₀, join_adj_inl]⟩
    exact (Iso.conjEmptyFor_iff f).mpr
      ((conjDeltaFor_iff_conjEmptyFor_induce_compl_of_isUniversal G₀ hv₀).mp hCG₀)
  · obtain ⟨v, hv_deg⟩ := G.exists_maximal_degree_vertex
    have hv := isUniversal_of_degree_eq_card_sub_one G (by rw [← hv_deg, hdeg]; simp)
    rw [conjDeltaFor_iff_conjEmptyFor_induce_compl_of_isUniversal G hv]
    have hcard : Fintype.card ({v}ᶜ : Set (Fin (n + 1))) = n := by
      have := card_compl_singleton v
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_sub_cancel] at this
    let e : ({v}ᶜ : Set (Fin (n + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard
    exact (Iso.conjEmptyFor_iff (isoMapEquiv (G.induce ({v}ᶜ : Set (Fin (n + 1)))) e)).mpr
      (hE ((G.induce ({v}ᶜ : Set (Fin (n + 1)))).map e.toEmbedding))

private def completeBipartiteGraphIsoJoinBot (α β : Type*) :
    completeBipartiteGraph α β ≃g (⊥ : SimpleGraph α).join (⊥ : SimpleGraph β) :=
  ⟨Equiv.refl _, by
    rintro (a | b) (a' | b') <;> simp [join_adj_inl, join_adj_inr, join_adj_inl_inr,
      join_adj_inr_inl]⟩

private lemma bell_vals :
    (2 : ℕ).bell = 2 ∧ (3 : ℕ).bell = 5 ∧ (4 : ℕ).bell = 15 ∧ (5 : ℕ).bell = 52 := by
  have hrec (n : ℕ) : (n + 1).bell = ∑ i ∈ Finset.range (n + 1), n.choose i * (n - i).bell := by
    rw [Nat.bell_succ]; congr 1; ext i; simp
  have h2 : (2 : ℕ).bell = 2 := Nat.bell_two
  have h3 : (3 : ℕ).bell = 5 := by
    simp only [hrec 2, Finset.sum_range_succ, Nat.reduceSub, Nat.bell_zero, Nat.bell_one, h2]
    decide
  have h4 : (4 : ℕ).bell = 15 := by
    simp only [hrec 3, Finset.sum_range_succ, Nat.reduceSub, Nat.bell_zero, Nat.bell_one, h2, h3]
    decide
  have h5 : (5 : ℕ).bell = 52 := by
    simp only [hrec 4, Finset.sum_range_succ, Nat.reduceSub, Nat.bell_zero, Nat.bell_one, h2, h3,
      h4]; decide
  exact ⟨h2, h3, h4, h5⟩

private lemma graphicalBell_and_twoBell_k2 (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).graphicalBell = a.bell * b.bell ∧
      (completeBipartiteGraph (Fin a) (Fin b)).graphicalTwoBell =
        ((a + 1).bell - a.bell) * b.bell + a.bell * ((b + 1).bell - b.bell) :=
  ⟨by rw [(completeBipartiteGraphIsoJoinBot (Fin a) (Fin b)).graphicalBell_eq,
      graphicalBell_join, graphicalBell_bot, graphicalBell_bot, Nat.card_fin, Nat.card_fin],
    by rw [(completeBipartiteGraphIsoJoinBot (Fin a) (Fin b)).graphicalTwoBell_eq,
      graphicalTwoBell_join, graphicalBell_bot, graphicalBell_bot, graphicalTwoBell_bot,
      graphicalTwoBell_bot, Nat.card_fin, Nat.card_fin]⟩

/-- Component non-monotonicity: for $G_1 = K_{2,3}$ and $G_2 = K_3 \cup 2 K_1$,
$\mathcal{A}(G_1) = 7/2 < 60/17 = \mathcal{A}(G_2)$ while
$\mathcal{A}(G_2 \cup K_1) = 295/77 < 58/15 = \mathcal{A}(G_1 \cup K_1)$. -/
theorem completeBipartiteGraph_two_three_vs_clique_sum_bot :
    let G₁ := completeBipartiteGraph (Fin 2) (Fin 3)
    let G₂ := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))
    G₁.avgColorCount = 7 / 2 ∧ G₂.avgColorCount = 60 / 17 ∧
      (G₁ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount = 58 / 15 ∧
      (G₂ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount = 295 / 77 ∧
      G₁.avgColorCount < G₂.avgColorCount ∧
      (G₂ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount <
        (G₁ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount := by
  intro G₁ G₂
  have ⟨hb2, hb3, hb4, _⟩ := bell_vals
  obtain ⟨hB1, hT1⟩ := graphicalBell_and_twoBell_k2 2 3
  rw [hb2, hb3] at hB1; rw [hb2, hb3, hb4] at hT1
  have hG1 : G₁.avgColorCount = 7 / 2 := by rw [avgColorCount_def, hB1, hT1]; norm_num
  have hG2 : G₂.avgColorCount = 60 / 17 := by
    rw [avgColorCount_top_sum_bot, Nat.card_fin, Nat.card_fin]
    have ⟨hn, hd⟩ : (∑ k ∈ Finset.Icc 3 (3 + 2), k * ∑ j ∈ Finset.range (3 + 1),
        Nat.choose 3 j * (k - j).choose (3 - j) * (3 - j)! * Nat.stirlingSecond 2 (k - j)) = 60 ∧
        (∑ k ∈ Finset.Icc 3 (3 + 2), ∑ j ∈ Finset.range (3 + 1), Nat.choose 3 j *
        (k - j).choose (3 - j) * (3 - j)! * Nat.stirlingSecond 2 (k - j)) = 17 := by decide
    rw [hn, hd]; norm_num
  have hG1_sum : (G₁ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount = 58 / 15 := by
    have hk23 (k : ℕ) : G₁.colorPartitionCount k =
        ∑ i ∈ Finset.range (k + 1), (2 : ℕ).stirlingSecond i * (3 : ℕ).stirlingSecond (k - i) := by
      rw [(completeBipartiteGraphIsoJoinBot (Fin 2) (Fin 3)).colorPartitionCount_eq,
        colorPartitionCount_join]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [colorPartitionCount_bot, colorPartitionCount_bot, Nat.card_fin, Nat.card_fin]
    rw [avgColorCount_def, graphicalBell_sum_unique, hB1, hT1,
      graphicalTwoBell_eq_sum_mul_colorPartitionCount,
      show Nat.card ((Fin 2 ⊕ Fin 3) ⊕ Fin 1) = 6 by simp]
    have htwo : ∑ k ∈ Finset.range 7,
        k * (G₁ ⊕g (⊥ : SimpleGraph (Fin 1))).colorPartitionCount k = 174 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_mul, zero_add,
        colorPartitionCount_sum_unique_succ, hk23]; decide
    rw [htwo]; norm_num
  have hG2_sum : (G₂ ⊕g (⊥ : SimpleGraph (Fin 1))).avgColorCount = 295 / 77 := by
    let e : (((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))) ⊕g
        (⊥ : SimpleGraph (Fin 1))) ≃g ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 3))) :=
      ⟨(Equiv.sumAssoc (Fin 3) (Fin 2) (Fin 1)).trans
        (Equiv.sumCongr (Equiv.refl (Fin 3)) (Fintype.equivFinOfCardEq (by simp))),
        by rintro ((a | b) | c) ((a' | b') | c') <;> simp⟩
    rw [e.avgColorCount_eq, avgColorCount_top_sum_bot, Nat.card_fin]
    have ⟨hn, hd⟩ : (∑ k ∈ Finset.Icc 3 (3 + 3), k * ∑ j ∈ Finset.range (3 + 1),
        Nat.choose 3 j * (k - j).choose (3 - j) * (3 - j)! * Nat.stirlingSecond 3 (k - j)) = 295 ∧
        (∑ k ∈ Finset.Icc 3 (3 + 3), ∑ j ∈ Finset.range (3 + 1), Nat.choose 3 j *
        (k - j).choose (3 - j) * (3 - j)! * Nat.stirlingSecond 3 (k - j)) = 77 := by decide
    rw [hn, hd]; norm_num
  exact ⟨hG1, hG2, hG1_sum, hG2_sum, by rw [hG1, hG2]; norm_num, by rw [hG1_sum, hG2_sum]; norm_num⟩

private def k24MergeIso :
    ((completeBipartiteGraph (Fin 2) (Fin 4)).mergeVertices
        (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 4))) ≃g
      (completeBipartiteGraph Unit (Fin 3)).join (⊤ : SimpleGraph Unit) where
  toEquiv :=
    { toFun
        | ⟨Sum.inl 0, _⟩ => Sum.inr () | ⟨Sum.inl 1, _⟩ => Sum.inl (Sum.inl ())
        | ⟨Sum.inr 0, hx⟩ => False.elim (hx rfl) | ⟨Sum.inr 1, _⟩ => Sum.inl (Sum.inr 0)
        | ⟨Sum.inr 2, _⟩ => Sum.inl (Sum.inr 1) | ⟨Sum.inr 3, _⟩ => Sum.inl (Sum.inr 2)
      invFun
        | Sum.inr () => ⟨Sum.inl 0, by simp⟩ | Sum.inl (Sum.inl ()) => ⟨Sum.inl 1, by simp⟩
        | Sum.inl (Sum.inr 0) => ⟨Sum.inr 1, by simp⟩
        | Sum.inl (Sum.inr 1) => ⟨Sum.inr 2, by simp⟩
        | Sum.inl (Sum.inr 2) => ⟨Sum.inr 3, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with a | b
        · fin_cases a <;> rfl
        · fin_cases b <;> first | exact False.elim (hx rfl) | rfl
      right_inv := fun y ↦ by
        rcases y with (⟨⟩ | j) | ⟨⟩
        · rfl
        · fin_cases j <;> rfl
        · rfl }
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩; rw [mergeVertices_adj]
    rcases x with a | b <;> rcases y with a' | b'
    · fin_cases a <;> fin_cases a' <;> simp [join_adj_inl_inr, join_adj_inr_inl]
    · fin_cases a <;> fin_cases b' <;>
        first | exact False.elim (hy rfl) | simp [join_adj_inl, join_adj_inr_inl]
    · fin_cases b <;> fin_cases a' <;>
        first | exact False.elim (hx rfl) | simp [join_adj_inl, join_adj_inl_inr]
    · fin_cases b <;> fin_cases b' <;>
        first | exact False.elim (hx rfl) | exact False.elim (hy rfl) | simp [join_adj_inl]

private def k24DeleteEdgeIso (a : Fin 2) (b : Fin 4) :
    ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges {s(Sum.inl a, Sum.inr b)}) ≃g
      ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges
        {s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 4))}) :=
  ⟨Equiv.sumCongr (Equiv.swap a 0) (Equiv.swap b 0), fun {x y} ↦ by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    rcases x with i | j <;> rcases y with i' | j' <;> simp [Equiv.swap_apply_eq_iff]⟩

/-- Edge-deletion non-monotonicity: $\mathcal{A}(K_{2,4}) = 119/30$, and deleting any edge of
$K_{2,4}$ strictly increases the average color count to $139/35$. -/
theorem completeBipartiteGraph_two_four_deleteEdges_gt :
    (completeBipartiteGraph (Fin 2) (Fin 4)).avgColorCount = 119 / 30 ∧
      ∀ u v, (completeBipartiteGraph (Fin 2) (Fin 4)).Adj u v →
        ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges {s(u, v)}).avgColorCount =
            139 / 35 ∧
          (completeBipartiteGraph (Fin 2) (Fin 4)).avgColorCount <
            ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges {s(u, v)}).avgColorCount := by
  have ⟨hb2, hb3, hb4, hb5⟩ := bell_vals
  obtain ⟨hB, hT⟩ := graphicalBell_and_twoBell_k2 2 4
  rw [hb2, hb4] at hB; rw [hb2, hb3, hb4, hb5] at hT
  have hk24 : (completeBipartiteGraph (Fin 2) (Fin 4)).avgColorCount = 119 / 30 := by
    rw [avgColorCount_def, hB, hT]; norm_num
  have hdel0 : ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges
      {s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 4))}).avgColorCount = 139 / 35 := by
    have hadj0 : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
    have htree := isTree_completeBipartiteGraph_unique (α := Unit) (Fin 3)
    rw [avgColorCount_def, ← graphicalBell_add_mergeVertices_eq_deleteEdges _ hadj0,
      ← graphicalTwoBell_add_mergeVertices_eq_deleteEdges _ hadj0, hB, hT,
      k24MergeIso.graphicalBell_eq, k24MergeIso.graphicalTwoBell_eq, graphicalBell_join,
      graphicalTwoBell_join, htree.graphicalBell_eq, htree.graphicalTwoBell_eq,
      graphicalBell_unique, graphicalTwoBell_unique,
      show Nat.card (Unit ⊕ Fin 3) = 4 by simp, hb3, hb4]; norm_num
  refine ⟨hk24, fun u v huv ↦ ?_⟩
  have hdel : ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges {s(u, v)}).avgColorCount =
      139 / 35 := by
    rcases u with a | b <;> rcases v with a' | b'
    · simp at huv
    · rw [(k24DeleteEdgeIso a b').avgColorCount_eq, hdel0]
    · rw [Sym2.eq_swap, (k24DeleteEdgeIso a' b).avgColorCount_eq, hdel0]
    · simp at huv
  exact ⟨hdel, by rw [hk24, hdel]; norm_num⟩

end Remarks

end Papers.arxiv_2104_14172
