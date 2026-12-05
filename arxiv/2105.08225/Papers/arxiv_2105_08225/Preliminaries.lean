module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gomathi C S, Mohanapriya N, Vernold Vivin
   J, "On $r$-dynamic coloring on lexicographic product of star graphs", arXiv:2105.08225,
   https://arxiv.org/abs/2105.08225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LexProductColoring
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Star Families, Paths, and Background Lemmas

This module constructs the double-star and triple-star graph families of Section 2 of
`arXiv:2105.08225` alongside degree, edge-count, connectivity, and bipartiteness APIs for
`pathGraph`, `starGraph`, `doubleStarGraph`, and `tripleStarGraph`, and formalizes the
preliminary results (Lemma 1, Theorem 1, and Lemmas 2–4) on canonical `Mathlib` and
`PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2105_08225.doubleStarGraph`, `Papers.arxiv_2105_08225.tripleStarGraph`
- `Papers.arxiv_2105_08225.pathGraph_degree_zero`,
  `Papers.arxiv_2105_08225.pathGraph_degree_last`,
  `Papers.arxiv_2105_08225.pathGraph_degree_bounds`,
  `Papers.arxiv_2105_08225.minDegree_pathGraph`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_two`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_of_three_le`,
  `Papers.arxiv_2105_08225.minDegree_starGraph`, `Papers.arxiv_2105_08225.maxDegree_starGraph`,
  `Papers.arxiv_2105_08225.minDegree_doubleStarGraph`,
  `Papers.arxiv_2105_08225.maxDegree_doubleStarGraph`,
  `Papers.arxiv_2105_08225.minDegree_tripleStarGraph`,
  `Papers.arxiv_2105_08225.maxDegree_tripleStarGraph`
- `Papers.arxiv_2105_08225.paper_lexProd_card_edgeFinset`,
  `Papers.arxiv_2105_08225.paper_lemma_1`,
  `Papers.arxiv_2105_08225.paper_theorem_1_complete`,
  `Papers.arxiv_2105_08225.paper_theorem_1_cycle`,
  `Papers.arxiv_2105_08225.paper_lemma_2`,
  `Papers.arxiv_2105_08225.paper_lemma_3`,
  `Papers.arxiv_2105_08225.paper_lemma_4`

## Source correspondence

Corresponds to Sections 1–2 of `main.tex` (`arXiv:2105.08225`):
- Definitions of $K_{1,m}$, $K_{1,m,m}$, $K_{1,m,m,m}$, and $G_1[G_2]$ edge count (lines 113–115).
- Lemma 1 (lines 116–122): `paper_lemma_1`.
- Theorem 1 (lines 123–135): `paper_theorem_1_complete`, `paper_theorem_1_cycle`.
- Lemma 2 (lines 136–139, Geller–Stahl): `paper_lemma_2`.
- Lemma 3 (lines 140–142, Klavžar): `paper_lemma_3`.
- Lemma 4 (lines 143–146, Klavžar): `paper_lemma_4`.

## Formalization Notes

- Double star `K_{1,m,m}` and triple star `K_{1,m,m,m}` have `2m + 1` and `3m + 1` vertices
  (`2m` and `3m` edges) with maximum degree `m`, matching lines 113, 271, and 367 (the prose
  on line 113 writes `1 ≤ i ≤ m - 1` while adding `m` pendant vertices).
- Theorem 1(ii) states positive integers `p`, whereas `cycleGraph` requires `p ≥ 3`.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2105_08225

/-! ### 1. Path Graph Neighborhoods, Degrees, and Chromatic Number -/

section PathGraphAPI

/-- Neighbors of endpoint `0` in `pathGraph l` for `l ≥ 2`. -/
theorem pathGraph_neighborFinset_zero {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
  omega

/-- Endpoint `0` of `pathGraph l` (`l ≥ 2`) has degree `1`. -/
theorem pathGraph_degree_zero {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨0, by omega⟩ = 1 := by
  rw [degree, pathGraph_neighborFinset_zero hl, Finset.card_singleton]

/-- Endpoint `l - 1` of `pathGraph l` (`l ≥ 2`) has degree `1`. -/
theorem pathGraph_degree_last {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨l - 1, by omega⟩ = 1 := by
  have hnb : (pathGraph l).neighborFinset ⟨l - 1, by omega⟩ = {⟨l - 2, by omega⟩} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
    omega
  rw [degree, hnb, Finset.card_singleton]

/-- Neighbors of an interior vertex `j` (`0 < j`, `j + 1 < l`) in `pathGraph l`. -/
theorem pathGraph_neighborFinset_interior {l j : ℕ} (hj0 : 0 < j) (hjl : j + 1 < l) :
    (pathGraph l).neighborFinset ⟨j, by omega⟩ =
      {⟨j - 1, by omega⟩, ⟨j + 1, by omega⟩} := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, pathGraph_adj,
    Fin.ext_iff]
  omega

/-- Every interior vertex `j` (`0 < j`, `j + 1 < l`) of `pathGraph l` has degree `2`. -/
theorem pathGraph_degree_interior {l j : ℕ} (hj0 : 0 < j) (hjl : j + 1 < l) :
    (pathGraph l).degree ⟨j, by omega⟩ = 2 := by
  rw [degree, pathGraph_neighborFinset_interior hj0 hjl, Finset.card_pair]
  simp [Fin.ext_iff]

/-- Every vertex of `pathGraph l` (`l ≥ 2`) has degree at least `1` and at most `2`. -/
theorem pathGraph_degree_bounds {l : ℕ} (hl : 2 ≤ l) (j : Fin l) :
    1 ≤ (pathGraph l).degree j ∧ (pathGraph l).degree j ≤ 2 := by
  by_cases hj0 : j.val = 0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, pathGraph_degree_zero hl]
    omega
  · by_cases hjlast : j.val = l - 1
    · have hj : j = ⟨l - 1, by omega⟩ := Fin.ext hjlast
      rw [hj, pathGraph_degree_last hl]
      omega
    · have hj : j = ⟨j.val, j.isLt⟩ := Fin.ext rfl
      rw [hj, pathGraph_degree_interior (by omega) (by omega)]
      omega

/-- Every vertex of `pathGraph l` (`l ≥ 2`) has positive degree. -/
theorem degree_pos_pathGraph {l : ℕ} (hl : 2 ≤ l) (j : Fin l) :
    1 ≤ (pathGraph l).degree j :=
  (pathGraph_degree_bounds hl j).1

/-- Minimum degree of `pathGraph l` for `l ≥ 2` is `1`. -/
theorem minDegree_pathGraph {l : ℕ} (hl : 2 ≤ l) : (pathGraph l).minDegree = 1 := by
  have _ : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ (degree_pos_pathGraph hl))
  calc (pathGraph l).minDegree
      ≤ (pathGraph l).degree ⟨0, by omega⟩ := minDegree_le_degree _ _
    _ = 1 := pathGraph_degree_zero hl

/-- Maximum degree of `pathGraph 2` is `1`. -/
theorem maxDegree_pathGraph_two : (pathGraph 2).maxDegree = 1 := by
  refine le_antisymm ?_ ?_
  · have hlt := (pathGraph 2).maxDegree_lt_card_verts
    rw [Fintype.card_fin] at hlt
    omega
  · calc 1 = (pathGraph 2).degree ⟨0, by omega⟩ := (pathGraph_degree_zero (by omega)).symm
      _ ≤ (pathGraph 2).maxDegree := degree_le_maxDegree _ _

/-- Maximum degree of `pathGraph l` for `l ≥ 3` is `2`. -/
theorem maxDegree_pathGraph_of_three_le {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · exact maxDegree_le_of_forall_degree_le _ _ fun j ↦
      (pathGraph_degree_bounds (by omega) j).2
  · calc 2 = (pathGraph l).degree ⟨1, by omega⟩ :=
        (pathGraph_degree_interior (l := l) (j := 1) (by omega) (by omega)).symm
      _ ≤ (pathGraph l).maxDegree := degree_le_maxDegree _ _

/-- `pathGraph l` is not edgeless when `l ≥ 2`. -/
theorem pathGraph_ne_bot {l : ℕ} (hl : 2 ≤ l) : pathGraph l ≠ ⊥ :=
  ne_bot_iff_exists_adj.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl)⟩

/-- `pathGraph l` is connected whenever `1 ≤ l`. -/
theorem connected_pathGraph {l : ℕ} (hl : 1 ≤ l) : (pathGraph l).Connected := by
  have _ : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin l, (pathGraph l).Reachable ⟨0, by omega⟩ w from
    (h0 u).symm.trans (h0 v)
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    exact (ih (by omega)).trans (Adj.reachable (pathGraph_adj.mpr (Or.inl rfl)))

end PathGraphAPI

/-! ### 2. Star Graph `K_{1,m}` Degree, Edge-Count, and Chromatic API -/

section StarGraphAPI

/-- Minimum degree of `starGraph (⟨0, _⟩ : Fin m)` for `m ≥ 2` is `1`. -/
theorem minDegree_starGraph {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (⟨0, by omega⟩ : Fin m)).minDegree = 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun w ↦ ?_)
  · have hdeg := degree_starGraph_of_ne_center (r := (⟨0, by omega⟩ : Fin m))
      (v := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    calc (starGraph (⟨0, by omega⟩ : Fin m)).minDegree
        ≤ (starGraph (⟨0, by omega⟩ : Fin m)).degree ⟨1, by omega⟩ := minDegree_le_degree _ _
      _ = 1 := hdeg
  · by_cases hw : w = ⟨0, by omega⟩
    · rw [hw, degree_starGraph_center, Fintype.card_fin]
      omega
    · rw [degree_starGraph_of_ne_center hw]

/-- Maximum degree of `starGraph (⟨0, _⟩ : Fin m)` for `m ≥ 2` is `m - 1`. -/
theorem maxDegree_starGraph {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (⟨0, by omega⟩ : Fin m)).maxDegree = m - 1 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_
    by_cases hw : w = ⟨0, by omega⟩
    · rw [hw, degree_starGraph_center, Fintype.card_fin]
    · rw [degree_starGraph_of_ne_center hw]
      omega
  · calc m - 1 = (starGraph (⟨0, by omega⟩ : Fin m)).degree ⟨0, by omega⟩ :=
        (by rw [degree_starGraph_center, Fintype.card_fin])
      _ ≤ (starGraph (⟨0, by omega⟩ : Fin m)).maxDegree := degree_le_maxDegree _ _

/-- Edge count of `starGraph (⟨0, _⟩ : Fin m)`: `m - 1` edges on `m` vertices (`m ≥ 1`). -/
theorem card_edgeFinset_starGraph {m : ℕ} (hm : 1 ≤ m) :
    (starGraph (⟨0, by omega⟩ : Fin m)).edgeFinset.card = m - 1 := by
  have htree : (starGraph (⟨0, by omega⟩ : Fin m)).IsTree :=
    isTree_starGraph (⟨0, by omega⟩ : Fin m)
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  omega

/-- Chromatic number of `starGraph (⟨0, _⟩ : Fin m)` is `2` for `m ≥ 2`. -/
theorem chromaticNumber_starGraph {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (⟨0, by omega⟩ : Fin m)).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨IsBipartite.starGraph (⟨0, by omega⟩ : Fin m), ne_bot_iff_exists_adj.mpr ?_⟩
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, starGraph_center_adj (by simp [Fin.ext_iff])⟩

/-- Every vertex of `starGraph (⟨0, _⟩ : Fin m)` (`m ≥ 2`) has degree at least `1`. -/
theorem degree_pos_starGraph {m : ℕ} (hm : 2 ≤ m) (w : Fin m) :
    1 ≤ (starGraph (⟨0, by omega⟩ : Fin m)).degree w := by
  calc 1 = (starGraph (⟨0, by omega⟩ : Fin m)).minDegree := (minDegree_starGraph hm).symm
    _ ≤ (starGraph (⟨0, by omega⟩ : Fin m)).degree w := minDegree_le_degree _ w

/-- Vertex `1` of `starGraph (⟨0, _⟩ : Fin m)` (`m ≥ 2`) is a leaf of degree `1`. -/
theorem degree_starGraph_one {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (⟨0, by omega⟩ : Fin m)).degree ⟨1, by omega⟩ = 1 :=
  degree_starGraph_of_ne_center (by simp [Fin.ext_iff])

end StarGraphAPI

/-! ### 3. Double Star `K_{1,m,m}` and Triple Star `K_{1,m,m,m}` -/

section DoubleAndTripleStars

/-- The double star graph `K_{1,m,m}` on `2 * m + 1` vertices: center `0` is adjacent to layer-1
vertices `1..m`, and each layer-1 vertex `k` is adjacent to the pendant vertex `k + m`. -/
def doubleStarGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj a b :=
    (a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ m) ∨
    (b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ m) ∨
    (1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m) ∨
    (1 ≤ b.val ∧ b.val ≤ m ∧ a.val = b.val + m)
  symm.symm _ _ h := by tauto
  loopless := ⟨fun a h ↦ by omega⟩

@[simp, grind =]
theorem doubleStarGraph_adj {m : ℕ} {a b : Fin (2 * m + 1)} :
    (doubleStarGraph m).Adj a b ↔
      (a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ m) ∨
      (b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ m) ∨
      (1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m) ∨
      (1 ≤ b.val ∧ b.val ≤ m ∧ a.val = b.val + m) := by
  rw [doubleStarGraph]

/-- Decidability of adjacency in `doubleStarGraph m`. -/
instance instDecidableRelDoubleStarAdj (m : ℕ) : DecidableRel (doubleStarGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ doubleStarGraph_adj

/-- Neighbor finset of the center `0` in `doubleStarGraph m`. -/
theorem doubleStarGraph_neighborFinset_zero (m : ℕ) :
    (doubleStarGraph m).neighborFinset 0 =
      Finset.univ.image (fun i : Fin m ↦ ⟨i.val + 1, by omega⟩) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
    doubleStarGraph_adj, Fin.val_zero, Fin.ext_iff]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, h0⟩
    · exact ⟨⟨w.val - 1, by omega⟩, by dsimp; omega⟩
    · omega
    · omega
    · omega
  · rintro ⟨i, hi⟩
    left
    refine ⟨by omega, by omega⟩

/-- Degree formula for any vertex `v` of `doubleStarGraph m`. -/
theorem degree_doubleStarGraph (m : ℕ) (v : Fin (2 * m + 1)) :
    (doubleStarGraph m).degree v =
      if v.val = 0 then m else if v.val ≤ m then 2 else 1 := by
  by_cases hv0 : v.val = 0
  · have hv : v = 0 := Fin.ext hv0
    rw [hv, degree, doubleStarGraph_neighborFinset_zero, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Fin.ext_iff] at hab
      ext
      omega
  · by_cases hvm : v.val ≤ m
    · have hnb : (doubleStarGraph m).neighborFinset v =
          {0, ⟨v.val + m, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          doubleStarGraph_adj, Fin.ext_iff, Fin.val_zero]
        omega
      rw [degree, hnb, Finset.card_pair]
      · simp [hv0, hvm]
      · simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
        omega
    · have hnb : (doubleStarGraph m).neighborFinset v = {⟨v.val - m, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_singleton, doubleStarGraph_adj, Fin.ext_iff]
        omega
      rw [degree, hnb, Finset.card_singleton]
      simp [hv0, hvm]

/-- `doubleStarGraph m` has `2 * m` edges. -/
theorem card_edgeFinset_doubleStarGraph (m : ℕ) :
    (doubleStarGraph m).edgeFinset.card = 2 * m := by
  have hsum := (doubleStarGraph m).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (2 * m + 1), (doubleStarGraph m).degree v = 4 * m := by
    simp_rw [degree_doubleStarGraph]
    rw [Fin.sum_univ_succ]
    have hzero : (if (0 : Fin (2 * m + 1)).val = 0 then m else if (0 : Fin (2 * m + 1)).val ≤ m
        then 2 else 1) = m := by simp
    rw [hzero]
    have hrest : ∑ x : Fin (2 * m), (if x.succ.val = 0 then m else if x.succ.val ≤ m then 2 else 1)
        = ∑ x : Fin (m + m), if x.val < m then 2 else 1 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + m) → ℕ) h))
        (fun y _ ↦ ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun x _ ↦ ?_)
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.succ_le_iff]
    rw [hrest, Fin.sum_univ_add]
    have hleft : ∑ i : Fin m, (if (Fin.castAdd m i).val < m then 2 else 1) = 2 * m := by
      simp [mul_comm]
    have hright : ∑ i : Fin m, (if (Fin.natAdd m i).val < m then 2 else 1) = m := by
      simp
    rw [hleft, hright]
    omega
  rw [hdeg] at hsum
  omega

/-- `doubleStarGraph m` is bipartite. -/
theorem isBipartite_doubleStarGraph (m : ℕ) : (doubleStarGraph m).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if v.val = 0 ∨ m + 1 ≤ v.val then (0 : Fin 2) else 1) ?_⟩
  intro a b hadj
  rw [doubleStarGraph_adj] at hadj
  split_ifs with ha hb <;> intro hcol
  · rcases hadj with h | h | h | h <;> omega
  · simp at hcol
  · simp at hcol
  · rcases hadj with h | h | h | h <;> omega

/-- Every vertex of `doubleStarGraph m` (`m ≥ 1`) has degree at least `1`. -/
theorem degree_pos_doubleStarGraph {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1)) :
    1 ≤ (doubleStarGraph m).degree v := by
  rw [degree_doubleStarGraph]
  split_ifs <;> omega

/-- Minimum degree of `doubleStarGraph m` (`m ≥ 1`) is `1`. -/
theorem minDegree_doubleStarGraph {m : ℕ} (hm : 1 ≤ m) :
    (doubleStarGraph m).minDegree = 1 := by
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ (degree_pos_doubleStarGraph hm))
  calc (doubleStarGraph m).minDegree
      ≤ (doubleStarGraph m).degree ⟨m + 1, by omega⟩ := minDegree_le_degree _ _
    _ = 1 := by rw [degree_doubleStarGraph]; simp [show ¬ m + 1 ≤ m by omega]

/-- Maximum degree of `doubleStarGraph m` (`m ≥ 2`) is `m`. -/
theorem maxDegree_doubleStarGraph {m : ℕ} (hm : 2 ≤ m) :
    (doubleStarGraph m).maxDegree = m := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [degree_doubleStarGraph]
    split_ifs <;> omega
  · calc m = (doubleStarGraph m).degree 0 := by rw [degree_doubleStarGraph]; simp
      _ ≤ (doubleStarGraph m).maxDegree := degree_le_maxDegree _ _

/-- Degree of the leaf `m + 1` in `doubleStarGraph m` (`m ≥ 1`) is `1`. -/
theorem degree_doubleStarGraph_leaf {m : ℕ} (hm : 1 ≤ m) :
    (doubleStarGraph m).degree ⟨m + 1, by omega⟩ = 1 := by
  rw [degree_doubleStarGraph]
  simp [show ¬ m + 1 ≤ m by omega]

/-- `doubleStarGraph m` is connected for all `m : ℕ`. -/
theorem connected_doubleStarGraph (m : ℕ) : (doubleStarGraph m).Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin (2 * m + 1), (doubleStarGraph m).Reachable 0 w from
    (h0 u).symm.trans (h0 v)
  intro w
  have hw := w.isLt
  by_cases hw0 : w.val = 0
  · rw [show w = 0 from Fin.ext hw0]
  · by_cases hwm : w.val ≤ m
    · exact Adj.reachable (doubleStarGraph_adj.mpr (Or.inl ⟨rfl, by omega, hwm⟩))
    · have h1 : (doubleStarGraph m).Adj 0 ⟨w.val - m, by omega⟩ := by
        rw [doubleStarGraph_adj]
        dsimp
        exact Or.inl ⟨rfl, by omega, by omega⟩
      have h2 : (doubleStarGraph m).Adj ⟨w.val - m, by omega⟩ w := by
        rw [doubleStarGraph_adj]
        dsimp
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      exact h1.reachable.trans h2.reachable

/-- `doubleStarGraph m` is a tree for all `m : ℕ`. -/
theorem isTree_doubleStarGraph (m : ℕ) : (doubleStarGraph m).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_doubleStarGraph m, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_doubleStarGraph,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Chromatic number of `doubleStarGraph m` is `2` whenever `1 ≤ m`. -/
theorem chromaticNumber_doubleStarGraph {m : ℕ} (hm : 1 ≤ m) :
    (doubleStarGraph m).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨isBipartite_doubleStarGraph m, ne_bot_iff_exists_adj.mpr ?_⟩
  exact ⟨0, ⟨1, by omega⟩, doubleStarGraph_adj.mpr (Or.inl ⟨rfl, le_rfl, hm⟩)⟩

/-- The triple star graph `K_{1,m,m,m}` on `3 * m + 1` vertices: center `0` is adjacent to
layer-1 vertices `1..m`, and each `k` (`1 ≤ k ≤ 2 * m`) is adjacent to `k + m`. -/
def tripleStarGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 1)) where
  Adj a b :=
    (a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ m) ∨
    (b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ m) ∨
    (1 ≤ a.val ∧ a.val ≤ 2 * m ∧ b.val = a.val + m) ∨
    (1 ≤ b.val ∧ b.val ≤ 2 * m ∧ a.val = b.val + m)
  symm.symm _ _ h := by tauto
  loopless := ⟨fun a h ↦ by omega⟩

@[simp, grind =]
theorem tripleStarGraph_adj {m : ℕ} {a b : Fin (3 * m + 1)} :
    (tripleStarGraph m).Adj a b ↔
      (a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ m) ∨
      (b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ m) ∨
      (1 ≤ a.val ∧ a.val ≤ 2 * m ∧ b.val = a.val + m) ∨
      (1 ≤ b.val ∧ b.val ≤ 2 * m ∧ a.val = b.val + m) := by
  rw [tripleStarGraph]

/-- Decidability of adjacency in `tripleStarGraph m`. -/
instance instDecidableRelTripleStarAdj (m : ℕ) : DecidableRel (tripleStarGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ tripleStarGraph_adj

/-- Neighbor finset of the center `0` in `tripleStarGraph m`. -/
theorem tripleStarGraph_neighborFinset_zero (m : ℕ) :
    (tripleStarGraph m).neighborFinset 0 =
      Finset.univ.image (fun i : Fin m ↦ ⟨i.val + 1, by omega⟩) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
    tripleStarGraph_adj, Fin.val_zero, Fin.ext_iff]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, h0⟩
    · exact ⟨⟨w.val - 1, by omega⟩, by dsimp; omega⟩
    · omega
    · omega
    · omega
  · rintro ⟨i, hi⟩
    left
    refine ⟨by omega, by omega⟩

/-- Degree formula for any vertex `v` of `tripleStarGraph m`. -/
theorem degree_tripleStarGraph (m : ℕ) (v : Fin (3 * m + 1)) :
    (tripleStarGraph m).degree v =
      if v.val = 0 then m else if v.val ≤ 2 * m then 2 else 1 := by
  by_cases hv0 : v.val = 0
  · have hv : v = 0 := Fin.ext hv0
    rw [hv, degree, tripleStarGraph_neighborFinset_zero, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Fin.ext_iff] at hab
      ext
      omega
  · by_cases hvm1 : v.val ≤ m
    · have hnb : (tripleStarGraph m).neighborFinset v =
          {0, ⟨v.val + m, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          tripleStarGraph_adj, Fin.ext_iff, Fin.val_zero]
        omega
      rw [degree, hnb, Finset.card_pair]
      · simp [hv0, show v.val ≤ 2 * m by omega]
      · simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
        omega
    · by_cases hvm2 : v.val ≤ 2 * m
      · have hnb : (tripleStarGraph m).neighborFinset v =
            {⟨v.val - m, by omega⟩, ⟨v.val + m, by omega⟩} := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            tripleStarGraph_adj, Fin.ext_iff]
          omega
        rw [degree, hnb, Finset.card_pair]
        · simp [hv0, hvm2]
        · simp only [ne_eq, Fin.ext_iff]
          omega
      · have hnb : (tripleStarGraph m).neighborFinset v = {⟨v.val - m, by omega⟩} := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_singleton, tripleStarGraph_adj, Fin.ext_iff]
          omega
        rw [degree, hnb, Finset.card_singleton]
        simp [hv0, hvm2]

/-- `tripleStarGraph m` has `3 * m` edges. -/
theorem card_edgeFinset_tripleStarGraph (m : ℕ) :
    (tripleStarGraph m).edgeFinset.card = 3 * m := by
  have hsum := (tripleStarGraph m).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (3 * m + 1), (tripleStarGraph m).degree v = 6 * m := by
    simp_rw [degree_tripleStarGraph]
    rw [Fin.sum_univ_succ]
    have hzero : (if (0 : Fin (3 * m + 1)).val = 0 then m
        else if (0 : Fin (3 * m + 1)).val ≤ 2 * m then 2 else 1) = m := by simp
    rw [hzero]
    have hrest : ∑ x : Fin (3 * m),
        (if x.succ.val = 0 then m else if x.succ.val ≤ 2 * m then 2 else 1) =
        ∑ x : Fin (2 * m + m), if x.val < 2 * m then 2 else 1 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * m + m) → ℕ) h))
        (fun y _ ↦ ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun x _ ↦ ?_)
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.succ_le_iff]
    rw [hrest, Fin.sum_univ_add]
    have hleft : ∑ i : Fin (2 * m), (if (Fin.castAdd m i).val < 2 * m then 2 else 1) =
        2 * (2 * m) := by
      simp
      omega
    have hright : ∑ i : Fin m, (if (Fin.natAdd (2 * m) i).val < 2 * m then 2 else 1) = m := by
      simp
    rw [hleft, hright]
    omega
  rw [hdeg] at hsum
  omega

/-- `tripleStarGraph m` is bipartite. -/
theorem isBipartite_tripleStarGraph (m : ℕ) : (tripleStarGraph m).IsBipartite := by
  refine ⟨Coloring.mk
    (fun v ↦ if v.val = 0 ∨ (m + 1 ≤ v.val ∧ v.val ≤ 2 * m) then (0 : Fin 2) else 1) ?_⟩
  intro a b hadj
  rw [tripleStarGraph_adj] at hadj
  split_ifs with ha hb <;> intro hcol
  · rcases hadj with h | h | h | h <;> omega
  · simp at hcol
  · simp at hcol
  · rcases hadj with h | h | h | h <;> omega

/-- Every vertex of `tripleStarGraph m` (`m ≥ 1`) has degree at least `1`. -/
theorem degree_pos_tripleStarGraph {m : ℕ} (hm : 1 ≤ m) (v : Fin (3 * m + 1)) :
    1 ≤ (tripleStarGraph m).degree v := by
  rw [degree_tripleStarGraph]
  split_ifs <;> omega

/-- Minimum degree of `tripleStarGraph m` (`m ≥ 1`) is `1`. -/
theorem minDegree_tripleStarGraph {m : ℕ} (hm : 1 ≤ m) :
    (tripleStarGraph m).minDegree = 1 := by
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ (degree_pos_tripleStarGraph hm))
  calc (tripleStarGraph m).minDegree
      ≤ (tripleStarGraph m).degree ⟨2 * m + 1, by omega⟩ := minDegree_le_degree _ _
    _ = 1 := by rw [degree_tripleStarGraph]; simp [show ¬ 2 * m + 1 ≤ 2 * m by omega]

/-- Maximum degree of `tripleStarGraph m` (`m ≥ 2`) is `m`. -/
theorem maxDegree_tripleStarGraph {m : ℕ} (hm : 2 ≤ m) :
    (tripleStarGraph m).maxDegree = m := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [degree_tripleStarGraph]
    split_ifs <;> omega
  · calc m = (tripleStarGraph m).degree 0 := by rw [degree_tripleStarGraph]; simp
      _ ≤ (tripleStarGraph m).maxDegree := degree_le_maxDegree _ _

/-- Degree of the leaf `2 * m + 1` in `tripleStarGraph m` (`m ≥ 1`) is `1`. -/
theorem degree_tripleStarGraph_leaf {m : ℕ} (hm : 1 ≤ m) :
    (tripleStarGraph m).degree ⟨2 * m + 1, by omega⟩ = 1 := by
  rw [degree_tripleStarGraph]
  simp [show ¬ 2 * m + 1 ≤ 2 * m by omega]

/-- `tripleStarGraph m` is connected for all `m : ℕ`. -/
theorem connected_tripleStarGraph (m : ℕ) : (tripleStarGraph m).Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin (3 * m + 1), (tripleStarGraph m).Reachable 0 w from
    (h0 u).symm.trans (h0 v)
  intro w
  have hw := w.isLt
  by_cases hw0 : w.val = 0
  · rw [show w = 0 from Fin.ext hw0]
  · by_cases hwm1 : w.val ≤ m
    · exact Adj.reachable (tripleStarGraph_adj.mpr (Or.inl ⟨rfl, by omega, hwm1⟩))
    · by_cases hwm2 : w.val ≤ 2 * m
      · have h1 : (tripleStarGraph m).Adj 0 ⟨w.val - m, by omega⟩ := by
          rw [tripleStarGraph_adj]
          dsimp
          exact Or.inl ⟨rfl, by omega, by omega⟩
        have h2 : (tripleStarGraph m).Adj ⟨w.val - m, by omega⟩ w := by
          rw [tripleStarGraph_adj]
          dsimp
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        exact h1.reachable.trans h2.reachable
      · have h1 : (tripleStarGraph m).Adj 0 ⟨w.val - 2 * m, by omega⟩ := by
          rw [tripleStarGraph_adj]
          dsimp
          exact Or.inl ⟨rfl, by omega, by omega⟩
        have h2 : (tripleStarGraph m).Adj ⟨w.val - 2 * m, by omega⟩ ⟨w.val - m, by omega⟩ := by
          rw [tripleStarGraph_adj]
          dsimp
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        have h3 : (tripleStarGraph m).Adj ⟨w.val - m, by omega⟩ w := by
          rw [tripleStarGraph_adj]
          dsimp
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        exact (h1.reachable.trans h2.reachable).trans h3.reachable

/-- `tripleStarGraph m` is a tree for all `m : ℕ`. -/
theorem isTree_tripleStarGraph (m : ℕ) : (tripleStarGraph m).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_tripleStarGraph m, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_tripleStarGraph,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Chromatic number of `tripleStarGraph m` is `2` whenever `1 ≤ m`. -/
theorem chromaticNumber_tripleStarGraph {m : ℕ} (hm : 1 ≤ m) :
    (tripleStarGraph m).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨isBipartite_tripleStarGraph m, ne_bot_iff_exists_adj.mpr ?_⟩
  exact ⟨0, ⟨1, by omega⟩, tripleStarGraph_adj.mpr (Or.inl ⟨rfl, le_rfl, hm⟩)⟩

end DoubleAndTripleStars

/-! ### 4. Background Results on $r$-Dynamic and Lexicographic Product Colorings -/

section SectionTwoResults

variable {V W : Type*}

/-- Edge count of the lexicographic product `G₁.lexProd G₂` of two finite simple graphs:
`|E(G₁[G₂])| = |V(G₂)|^2 * |E(G₁)| + |V(G₁)| * |E(G₂)|`. -/
theorem paper_lexProd_card_edgeFinset (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [Fintype V] [Fintype W] [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    [Fintype (G₁.lexProd G₂).edgeSet] :
    (G₁.lexProd G₂).edgeFinset.card =
      Fintype.card W ^ 2 * G₁.edgeFinset.card + Fintype.card V * G₂.edgeFinset.card :=
  card_edgeFinset_lexProd G₁ G₂

/-- On any nonempty finite graph `G`, `min r Δ(G) + 1 ≤ χ_r(G) ≤ χ_{r+1}(G)`, `χ(G) = χ_1(G)`,
and `χ_s(G) ≤ χ_t(G)` for all `1 ≤ s ≤ t ≤ Δ(G)`. -/
theorem paper_lemma_1 (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (r : ℕ) :
    (((min r G.maxDegree + 1 : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r ∧
      G.rDynamicChromaticNumber r ≤ G.rDynamicChromaticNumber (r + 1)) ∧
    (G.chromaticNumber = G.rDynamicChromaticNumber 1 ∧
      ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t → t ≤ G.maxDegree →
        G.rDynamicChromaticNumber s ≤ G.rDynamicChromaticNumber t) :=
  ⟨⟨min_maxDegree_add_one_le_rDynamicChromaticNumber G r,
    G.rDynamicChromaticNumber_mono (Nat.le_succ r)⟩,
   ⟨(rDynamicChromaticNumber_one G).symm, fun _ _ _ hst _ ↦ G.rDynamicChromaticNumber_mono hst⟩⟩

/-- For any `t, r : ℕ`, the `r`-dynamic chromatic number of the complete graph on `Fin t`
equals `t`. -/
theorem paper_theorem_1_complete (t r : ℕ) :
    (⊤ : SimpleGraph (Fin t)).rDynamicChromaticNumber r = t := by
  rw [rDynamicChromaticNumber_top, Fintype.card_fin]

/-- For `3 ≤ p` and `2 ≤ r`, the `r`-dynamic chromatic number of `cycleGraph p` equals `5`
when `p = 5`, `3` when `3 ∣ p`, and `4` otherwise. -/
theorem paper_theorem_1_cycle {p r : ℕ} (hp : 3 ≤ p) (hr : 2 ≤ r) :
    (cycleGraph p).rDynamicChromaticNumber r =
      if p = 5 then 5 else if 3 ∣ p then 3 else 4 :=
  rDynamicChromaticNumber_cycleGraph hp hr

/-- Geller–Stahl lower bound on the chromatic number of `G₁.lexProd G₂`: whenever `G₁ ≠ ⊥` and
`W` is nonempty, `χ(G₁) + 2 * χ(G₂) - 2 ≤ χ(G₁.lexProd G₂)` (with `4 ≤ χ(G₁) + 2 * χ(G₂)`). -/
theorem paper_lemma_2 {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hG₁ : G₁ ≠ ⊥) [Nonempty W] :
    G₁.chromaticNumber + 2 * G₂.chromaticNumber - 2 ≤ (G₁.lexProd G₂).chromaticNumber :=
  tsub_le_iff_right.mpr (chromaticNumber_add_two_mul_le_lexProd_add_two hG₁)

/-- Klavžar complete-fiber reduction: whenever `χ(G₂) = n`,
`χ(G₁.lexProd G₂) = χ(G₁.lexProd K_n)`. -/
theorem paper_lemma_3 (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) {n : ℕ}
    (hG₂ : G₂.chromaticNumber = n) :
    (G₁.lexProd G₂).chromaticNumber = (G₁.lexProd (⊤ : SimpleGraph (Fin n))).chromaticNumber :=
  chromaticNumber_lexProd_eq_complete_of_chromaticNumber_eq G₁ G₂ hG₂

/-- Klavžar submultiplicative upper bound: `χ(G₁.lexProd G₂) ≤ χ(G₁) * χ(G₂)`. -/
theorem paper_lemma_4 (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁.lexProd G₂).chromaticNumber ≤ G₁.chromaticNumber * G₂.chromaticNumber :=
  chromaticNumber_lexProd_le_mul G₁ G₂

end SectionTwoResults

end Papers.arxiv_2105_08225
