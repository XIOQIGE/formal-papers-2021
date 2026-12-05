module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle-Free Sequential-Sum Necklace Graphs and Sharpness

This module formalizes the sequential-sum toolkit over edgeless blocks, the literal unreversed and
repaired symmetric $4k$-block triangle-free necklace constructions $G_{\delta, k}$ from Dankelmann
and Mafunda (`arXiv:2106.02500v1`), their exact invariants (order, minimum degree, diameter,
radius, median/margin vertices, proximity, and remoteness), and the additive-constant sharpness
bounds for remoteness minus proximity, diameter minus proximity, and radius minus proximity under
standard Lean axioms.

## Main declarations
* Sequential-sum edgeless-block toolkit: `seqSumBot_adj`, `seqSumBot_cliqueFree_three`,
  `seqSumBot_degree`, `seqSumBot_connected`, `seqSumBot_dist`, `seqSumBot_transmission`,
  `periodicNecklaceBlock`, `periodicNecklaceBlock_def`, `sum_periodicNecklaceBlock`.
* Literal unreversed necklace construction and source-discrepancy counterexamples:
  `literalNecklaceBlockSize`, `literalNecklaceBlockSize_def`, `one_le_literalNecklaceBlockSize`,
  `literalNecklaceGraph`, `literalNecklaceGraph_def`, `instDecidableRelLiteralNecklaceGraphAdj`,
  `literalNecklaceGraph_connected`, `literalNecklaceGraph_cliqueFree_three`,
  `card_literalNecklaceGraph_verts`, `literalNecklaceGraph_last_degree`,
  `literalNecklaceGraph_minDegree`, `literalNecklaceGraph_minDegree_ne`,
  `literalNecklaceGraph_three_two_transmissions`.
* Repaired symmetric necklace construction and sharpness: `necklaceBlockSize`,
  `necklaceBlockSize_def`, `one_le_necklaceBlockSize`, `necklaceBlockSize_center_left`,
  `necklaceBlockSize_center_right`, `extremalNecklaceGraph`, `extremalNecklaceGraph_def`,
  `instDecidableRelExtremalNecklaceGraphAdj`, `extremalNecklaceGraph_connected`,
  `extremalNecklaceGraph_cliqueFree_three`, `card_extremalNecklaceGraph_verts`,
  `extremalNecklaceGraph_zero_degree`, `extremalNecklaceGraph_minDegree`,
  `extremalNecklaceGraph_diam`, `extremalNecklaceGraph_graphRadius`,
  `isMedianVertex_extremalNecklaceGraph_iff`, `transmission_median_extremalNecklaceGraph`,
  `isMarginVertex_extremalNecklaceGraph_iff`, `transmission_margin_extremalNecklaceGraph`,
  `transmission_margin_extremalNecklaceGraph_real`, `proximity_extremalNecklaceGraph`,
  `remoteness_extremalNecklaceGraph`, `remoteness_sub_proximity_extremalNecklaceGraph`,
  `remoteness_sub_proximity_extremalNecklaceGraph_sharpness`,
  `diam_sub_proximity_extremalNecklaceGraph_sharpness`,
  `radius_sub_proximity_extremalNecklaceGraph`,
  `radius_sub_proximity_extremalNecklaceGraph_three_two_gt_four`,
  `radius_sub_proximity_extremalNecklaceGraph_sharpness`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2106.02500v1`):
* Section 3, Example 3.1 (``, lines 359–378): `literalNecklaceGraph`,
  `extremalNecklaceGraph`, `proximity_extremalNecklaceGraph`, `remoteness_extremalNecklaceGraph`,
  `remoteness_sub_proximity_extremalNecklaceGraph`,
  `remoteness_sub_proximity_extremalNecklaceGraph_sharpness`.
* Section 4, Corollary 4.3 sharpness remark (``, lines 649–650):
  `diam_sub_proximity_extremalNecklaceGraph_sharpness`.
* Section 5, Corollary 5.2 sharpness remark (``, lines 895–903):
  `radius_sub_proximity_extremalNecklaceGraph`,
  `radius_sub_proximity_extremalNecklaceGraph_three_two_gt_four`,
  `radius_sub_proximity_extremalNecklaceGraph_sharpness`.

## Formalization Notes
* In Example 3.1 (``, lines 362–364 of `arXiv:2106.02500v1`), the final four-block
  group of $G_{\delta, k}$ is written in unreversed order
  $\overline{K}_1 + \overline{K}_\delta + \overline{K}_{\delta - 1} + \overline{K}_1$ rather than
  $\overline{K}_1 + \overline{K}_{\delta - 1} + \overline{K}_\delta + \overline{K}_1$. In the
  literal unreversed graph (`literalNecklaceGraph`), the vertex in the final $\overline{K}_1$ block
  has degree $\delta - 1$, yielding minimum degree $\delta - 1 \ne \delta$
  (`literalNecklaceGraph_minDegree`, `literalNecklaceGraph_minDegree_ne`), and at $\delta = 3,
  k = 2$ the minimum and maximum transmissions are $28$ and $50$ rather than $29$ and $49$
  (`literalNecklaceGraph_three_two_transmissions`). Reversing the final group
  (`extremalNecklaceGraph`) restores minimum degree $\delta$ and all stated metric formulas.
* In the sharpness remark following Corollary 5.2 (``, lines 899–902 of
  `arXiv:2106.02500v1`), $\frac{n - 2}{\delta} - \frac{n + 1}{2\delta} +
  \frac{6\delta + 3}{2\delta(n - 1)}$ is simplified to $\frac{n - 1}{2\delta} +
  \frac{6\delta + 5}{2\delta(n - 1)}$ rather than $\frac{n - 5}{2\delta} +
  \frac{6\delta + 3}{2\delta(n - 1)}$, and the gap to $\frac{n - 1}{2\delta} + \frac{11}{2}$ is
  stated as less than $4$ (at $\delta = 3, k = 2$, $n = 14$, the gap is $\frac{230}{39} > 4$; see
  `radius_sub_proximity_extremalNecklaceGraph_three_two_gt_four`). The exact gap is strictly less
  than $\frac{37}{6}$ (`radius_sub_proximity_extremalNecklaceGraph_sharpness`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Metric and Degree Toolkit for Sequential Sums of Edgeless Blocks -/
section SeqSumBotToolkit
/-- Adjacency in a sequential sum of edgeless blocks holds iff the block indices differ by $1$. -/
theorem seqSumBot_adj {m : ℕ} {b : Fin m → ℕ} (x y : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).Adj x y ↔
      x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val := by rw [seqSumGraph_def]; simp
/-- Any sequential sum of edgeless blocks is triangle-free (`CliqueFree 3`). -/
theorem seqSumBot_cliqueFree_three {m : ℕ} {b : Fin m → ℕ} :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).CliqueFree 3 := fun _ hs ↦ by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  rw [seqSumBot_adj] at hxy hxz hyz; omega
/-- Exact vertex degree in a sequential sum of edgeless blocks as the sum of adjacent block
sizes. -/
theorem seqSumBot_degree {m : ℕ} {b : Fin m → ℕ} (x : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).degree x =
      (if h0 : 0 < x.1.val then b ⟨x.1.val - 1, by omega⟩ else 0) +
        (if h1 : x.1.val + 1 < m then b ⟨x.1.val + 1, h1⟩ else 0) := by
  classical
  rw [← (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).card_neighborFinset_eq_degree]
  have hnb : (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).neighborFinset x =
      (Finset.univ.filter fun j : Fin m ↦ x.1.val + 1 = j.val ∨ j.val + 1 = x.1.val).sigma
        fun _ ↦ Finset.univ := by ext ⟨j, v⟩; simp [SimpleGraph.mem_neighborFinset, seqSumBot_adj]
  rw [hnb, Finset.card_sigma]; simp only [Finset.card_univ, Fintype.card_fin]
  let S1 : Finset (Fin m) := if h0 : 0 < x.1.val then {⟨x.1.val - 1, by omega⟩} else ∅
  let S2 : Finset (Fin m) := if h1 : x.1.val + 1 < m then {⟨x.1.val + 1, h1⟩} else ∅
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    dsimp only [S1, S2] at hj1 hj2; split_ifs at hj1 hj2 with h0 h1 <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hj1 hj2
    have hv := congrArg Fin.val (hj1.symm.trans hj2); dsimp only at hv; omega
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ x.1.val + 1 = j.val ∨ j.val + 1 = x.1.val) =
      S1 ∪ S2 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hsucc | hpred
      · have h1 : x.1.val + 1 < m := by omega
        exact Or.inr (by simp [h1, Fin.ext_iff, hsucc.symm])
      · have h0 : 0 < x.1.val := by omega
        exact Or.inl (by simp [h0, Fin.ext_iff]; omega)
    · rcases h with hj1 | hj2
      · split_ifs at hj1 with h0 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hj1
        subst hj1; right; dsimp only; omega
      · split_ifs at hj2 with h1 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hj2
        subst hj2; left; rfl
  rw [hfilt, Finset.sum_union hdisj]
  congr 1 <;> [dsimp only [S1]; dsimp only [S2]] <;> split_ifs <;> simp
private lemma seqSumBot_walk_of_lt {m : ℕ} {b : Fin m → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (i j : Fin m) (_hij : j.val = i.val + d) (u : Fin (b i))
      (v : Fin (b j)),
      ∃ q : (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).Walk ⟨i, u⟩ ⟨j, v⟩, q.length = d
  | 0, hd, _, _, _, _, _ => absurd hd (by omega)
  | 1, _, i, j, hij, u, v =>
    ⟨SimpleGraph.Walk.cons ((seqSumBot_adj ⟨i, u⟩ ⟨j, v⟩).mpr (Or.inl hij.symm)) .nil, rfl⟩
  | d + 2, _, i, j, hij, u, v => by
    let mid : Fin m := ⟨i.val + (d + 1), by omega⟩
    obtain ⟨q, hq⟩ := seqSumBot_walk_of_lt hb (d + 1) (by omega) i mid rfl u ⟨0, hb mid⟩
    exact ⟨q.concat ((seqSumBot_adj ⟨mid, ⟨0, hb mid⟩⟩ ⟨j, v⟩).mpr
      (Or.inl (by dsimp only [mid]; omega))), by simp [hq]⟩
private lemma seqSumBot_walk_same {m : ℕ} {b : Fin m → ℕ} (hm : 2 ≤ m) (hb : ∀ i, 1 ≤ b i)
    (i : Fin m) (u v : Fin (b i)) :
    ∃ q : (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).Walk ⟨i, u⟩ ⟨i, v⟩, q.length = 2 := by
  by_cases h1 : i.val + 1 < m
  · let j : Fin m := ⟨i.val + 1, h1⟩; let w : Fin (b j) := ⟨0, hb j⟩
    exact ⟨SimpleGraph.Walk.cons ((seqSumBot_adj ⟨i, u⟩ ⟨j, w⟩).mpr (Or.inl rfl))
      (SimpleGraph.Walk.cons ((seqSumBot_adj ⟨j, w⟩ ⟨i, v⟩).mpr (Or.inr rfl)) .nil), rfl⟩
  · let j : Fin m := ⟨i.val - 1, by omega⟩; let w : Fin (b j) := ⟨0, hb j⟩
    have hij : j.val + 1 = i.val := by dsimp only [j]; omega
    exact ⟨SimpleGraph.Walk.cons ((seqSumBot_adj ⟨i, u⟩ ⟨j, w⟩).mpr (Or.inr hij))
      (SimpleGraph.Walk.cons ((seqSumBot_adj ⟨j, w⟩ ⟨i, v⟩).mpr (Or.inl hij)) .nil), rfl⟩
/-- A sequential sum of $m \ge 2$ nonempty edgeless blocks is connected. -/
theorem seqSumBot_connected {m : ℕ} {b : Fin m → ℕ} (hm : 2 ≤ m) (hb : ∀ i, 1 ≤ b i) :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).Connected := by
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨⟨⟨0, by omega⟩, ⟨0, hb _⟩⟩⟩⟩
  rcases lt_trichotomy x.1.val y.1.val with hlt | heq | hgt
  · exact (seqSumBot_walk_of_lt hb (y.1.val - x.1.val) (by omega) x.1 y.1 (by omega)
      x.2 y.2).choose.reachable
  · rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; obtain rfl : i = j := Fin.ext heq
    exact (seqSumBot_walk_same hm hb i u v).choose.reachable
  · exact (seqSumBot_walk_of_lt hb (x.1.val - y.1.val) (by omega) y.1 x.1 (by omega)
      y.2 x.2).choose.reachable.symm
private lemma seqSumBot_walk_natAbs_le {m : ℕ} {b : Fin m → ℕ} {x y : Σ i : Fin m, Fin (b i)}
    (p : (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).Walk x y) :
    Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih => rw [seqSumBot_adj] at hadj; rw [SimpleGraph.Walk.length_cons]; omega
/-- Closed-form pairwise distance in a sequential sum of $m \ge 2$ nonempty edgeless blocks. -/
theorem seqSumBot_dist {m : ℕ} {b : Fin m → ℕ} (hm : 2 ≤ m) (hb : ∀ i, 1 ≤ b i)
    (x y : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).dist x y =
      if x = y then 0 else if x.1 = y.1 then 2 else Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) := by
  have hconn := seqSumBot_connected hm hb; split_ifs with hxy hfst
  · subst hxy; exact SimpleGraph.dist_self
  · rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; obtain rfl : i = j := hfst
    obtain ⟨q, hq⟩ := seqSumBot_walk_same hm hb i u v
    have hle : (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).dist ⟨i, u⟩ ⟨i, v⟩ ≤ 2 :=
      hq ▸ SimpleGraph.dist_le q
    have hpos := hconn.pos_dist_of_ne hxy
    have hne1 : (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).dist ⟨i, u⟩ ⟨i, v⟩ ≠ 1 := by
      intro h1
      have hadj := (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).dist_eq_one_iff_adj.mp h1
      rw [seqSumBot_adj] at hadj; dsimp only at hadj; omega
    omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    have hlow := hp ▸ seqSumBot_walk_natAbs_le p
    rcases lt_or_gt_of_ne (fun h : x.1.val = y.1.val ↦ hfst (Fin.ext h)) with hlt | hgt
    · obtain ⟨q, hq⟩ := seqSumBot_walk_of_lt hb (y.1.val - x.1.val) (by omega)
        x.1 y.1 (by omega) x.2 y.2
      exact le_antisymm ((SimpleGraph.dist_le q).trans_eq (by rw [hq]; omega)) hlow
    · obtain ⟨q, hq⟩ := seqSumBot_walk_of_lt hb (x.1.val - y.1.val) (by omega)
        y.1 x.1 (by omega) y.2 x.2
      exact le_antisymm ((SimpleGraph.dist_le q.reverse).trans_eq (by simp [hq]; omega)) hlow
/-- Exact vertex transmission in a sequential sum of $m \ge 2$ nonempty edgeless blocks. -/
theorem seqSumBot_transmission {m : ℕ} {b : Fin m → ℕ} (hm : 2 ≤ m) (hb : ∀ i, 1 ≤ b i)
    (x : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).transmission x =
      2 * (b x.1 - 1) + ∑ j : Fin m, b j * Int.natAbs ((x.1.val : ℤ) - (j.val : ℤ)) := by
  classical
  rw [(seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (b i)))).transmission_def]
  have huniv : (Finset.univ : Finset (Σ j : Fin m, Fin (b j))) =
      Finset.univ.sigma fun _ ↦ Finset.univ := rfl
  rw [huniv, Finset.sum_sigma]; rcases x with ⟨i, u⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := Finset.univ) (a := i)
      (f := fun j : Fin m ↦ b j * Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) (Finset.mem_univ i)]
  simp only [sub_self, Int.natAbs_zero, mul_zero, zero_add]; congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), SimpleGraph.dist_self, zero_add]
    have hsame : ∀ v ∈ Finset.univ.erase u,
        (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).dist ⟨i, u⟩ ⟨i, v⟩ = 2 := fun v hv ↦ by
      have hne : (⟨i, u⟩ : Σ j : Fin m, Fin (b j)) ≠ ⟨i, v⟩ := fun h ↦
        (Finset.ne_of_mem_erase hv) (eq_of_heq (Sigma.mk.inj h).2).symm
      rw [seqSumBot_dist hm hb]; simp [hne]
    rw [Finset.sum_congr rfl hsame, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hdiff : ∀ v : Fin (b j),
        (seqSumGraph fun k ↦ (⊥ : SimpleGraph (Fin (b k)))).dist ⟨i, u⟩ ⟨j, v⟩ =
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := fun v ↦ by
      have hne : (⟨i, u⟩ : Σ l : Fin m, Fin (b l)) ≠ ⟨j, v⟩ := fun h ↦ hji (congrArg Sigma.fst h)
      rw [seqSumBot_dist hm hb]; simp [hne, hji]
    simp [hdiff]
/-- Periodic four-block size pattern $(1, \delta - 1, \delta - 1, 1)$ used in triangle-free
necklace constructions. -/
def periodicNecklaceBlock (δ m : ℕ) : ℕ := if m % 4 = 0 ∨ m % 4 = 3 then 1 else δ - 1
/-- Definitional expansion of `periodicNecklaceBlock`. -/
theorem periodicNecklaceBlock_def (δ m : ℕ) :
    periodicNecklaceBlock δ m = if m % 4 = 0 ∨ m % 4 = 3 then 1 else δ - 1 := by rfl
/-- The sum of `periodicNecklaceBlock δ` over $4k$ consecutive indices equals $2k\delta$. -/
theorem sum_periodicNecklaceBlock (δ : ℕ) (hδ : 1 ≤ δ) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (4 * k), periodicNecklaceBlock δ m = 2 * k * δ
  | 0 => by simp [periodicNecklaceBlock]
  | k + 1 => by
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, sum_periodicNecklaceBlock δ hδ k]
    have h0 : periodicNecklaceBlock δ (4 * k) = 1 := by simp [periodicNecklaceBlock]
    have h1 : periodicNecklaceBlock δ (4 * k + 1) = δ - 1 := by
      dsimp [periodicNecklaceBlock]; split_ifs <;> omega
    have h2 : periodicNecklaceBlock δ (4 * k + 2) = δ - 1 := by
      dsimp [periodicNecklaceBlock]; split_ifs <;> omega
    have h3 : periodicNecklaceBlock δ (4 * k + 3) = 1 := by
      dsimp [periodicNecklaceBlock]; split_ifs <;> omega
    rw [h0, h1, h2, h3]; zify [hδ]; ring
private lemma card_twoPointNecklace {δ k p₁ p₂ : ℕ} {b : Fin (4 * k) → ℕ}
    (hδ : 3 ≤ δ) (hp₁ : p₁ < 4 * k) (hp₂ : p₂ < 4 * k)
    (hb : ∀ i : Fin (4 * k), b i = periodicNecklaceBlock δ i.val +
      (if i.val = p₁ then 1 else 0) + (if i.val = p₂ then 1 else 0)) :
    Fintype.card (Σ i : Fin (4 * k), Fin (b i)) = 2 * k * δ + 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; simp_rw [hb, Finset.sum_add_distrib]
  have hper : ∑ i : Fin (4 * k), periodicNecklaceBlock δ i.val = 2 * k * δ := by
    rw [Fin.sum_univ_eq_sum_range (periodicNecklaceBlock δ) (4 * k)]
    exact sum_periodicNecklaceBlock δ (by omega) k
  have h1 : (∑ i : Fin (4 * k), if i.val = p₁ then 1 else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m = p₁ then 1 else 0) (4 * k)]
    simp [Finset.mem_range, hp₁]
  have h2 : (∑ i : Fin (4 * k), if i.val = p₂ then 1 else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m = p₂ then 1 else 0) (4 * k)]
    simp [Finset.mem_range, hp₂]
  omega
end SeqSumBotToolkit

/-! ### 2. Literal Unreversed Necklace Construction and Source-Discrepancy Counterexamples -/
section LiteralNecklace
/-- Block sizes of the literal unreversed $4k$-block sequential sum. -/
def literalNecklaceBlockSize (δ k : ℕ) (i : Fin (4 * k)) : ℕ :=
  if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else if i.val = 1 ∨ i.val = 4 * k - 3 then δ else δ - 1
/-- Definitional expansion of `literalNecklaceBlockSize`. -/
theorem literalNecklaceBlockSize_def (δ k : ℕ) (i : Fin (4 * k)) :
    literalNecklaceBlockSize δ k i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1
      else if i.val = 1 ∨ i.val = 4 * k - 3 then δ else δ - 1 := by rfl
/-- For $\delta \ge 3$, every block of `literalNecklaceBlockSize δ k` is nonempty. -/
theorem one_le_literalNecklaceBlockSize {δ k : ℕ} (hδ : 3 ≤ δ) (i : Fin (4 * k)) :
    1 ≤ literalNecklaceBlockSize δ k i := by rw [literalNecklaceBlockSize_def]; split_ifs <;> omega
/-- The literal unreversed $4k$-block necklace graph of edgeless blocks. -/
def literalNecklaceGraph (δ k : ℕ) :
    SimpleGraph (Σ i : Fin (4 * k), Fin (literalNecklaceBlockSize δ k i)) :=
  seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (literalNecklaceBlockSize δ k i)))
/-- Definitional expansion of `literalNecklaceGraph`. -/
theorem literalNecklaceGraph_def (δ k : ℕ) :
    literalNecklaceGraph δ k =
      seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (literalNecklaceBlockSize δ k i))) := by rfl
/-- Computable decidability of adjacency in `literalNecklaceGraph δ k`. -/
instance instDecidableRelLiteralNecklaceGraphAdj (δ k : ℕ) :
    DecidableRel (literalNecklaceGraph δ k).Adj := by rw [literalNecklaceGraph_def]; infer_instance
/-- For $\delta \ge 3$ and $k \ge 2$, `literalNecklaceGraph δ k` is connected. -/
theorem literalNecklaceGraph_connected {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (literalNecklaceGraph δ k).Connected := by
  rw [literalNecklaceGraph_def]
  exact seqSumBot_connected (by omega) (one_le_literalNecklaceBlockSize hδ)
/-- For all $\delta, k \in \mathbb{N}$, `literalNecklaceGraph δ k` is triangle-free. -/
theorem literalNecklaceGraph_cliqueFree_three (δ k : ℕ) :
    (literalNecklaceGraph δ k).CliqueFree 3 := by
  rw [literalNecklaceGraph_def]; exact seqSumBot_cliqueFree_three
/-- For $\delta \ge 3$ and $k \ge 2$, `literalNecklaceGraph δ k` has order $2k\delta + 2$. -/
theorem card_literalNecklaceGraph_verts {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    Fintype.card (Σ i : Fin (4 * k), Fin (literalNecklaceBlockSize δ k i)) = 2 * k * δ + 2 :=
  card_twoPointNecklace hδ (p₁ := 1) (p₂ := 4 * k - 3) (by omega) (by omega) fun i ↦ by
    rw [literalNecklaceBlockSize_def, periodicNecklaceBlock_def]; split_ifs <;> omega
/-- In `literalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$), the unique vertex in block
`4 * k - 1` has degree $\delta - 1$. -/
theorem literalNecklaceGraph_last_degree {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (literalNecklaceGraph δ k).degree
      ⟨⟨4 * k - 1, by omega⟩, ⟨0, one_le_literalNecklaceBlockSize hδ _⟩⟩ = δ - 1 := by
  change (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (literalNecklaceBlockSize δ k i)))).degree _ = _
  rw [seqSumBot_degree]; dsimp only
  split_ifs <;> try omega
  rw [literalNecklaceBlockSize_def, add_zero]; dsimp only; split_ifs <;> omega
/-- For $\delta \ge 3$ and $k \ge 2$, `literalNecklaceGraph δ k` has minimum degree $\delta - 1$. -/
theorem literalNecklaceGraph_minDegree {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (literalNecklaceGraph δ k).minDegree = δ - 1 := by
  let vLast : Σ i : Fin (4 * k), Fin (literalNecklaceBlockSize δ k i) :=
    ⟨⟨4 * k - 1, by omega⟩, ⟨0, one_le_literalNecklaceBlockSize hδ _⟩⟩
  have : Nonempty (Σ i : Fin (4 * k), Fin (literalNecklaceBlockSize δ k i)) := ⟨vLast⟩
  refine le_antisymm (((literalNecklaceGraph δ k).minDegree_le_degree vLast).trans_eq
    (literalNecklaceGraph_last_degree hδ hk))
    ((literalNecklaceGraph δ k).le_minDegree_of_forall_le_degree (δ - 1) fun ⟨i, u⟩ ↦ ?_)
  change δ - 1 ≤
    (seqSumGraph fun j ↦ (⊥ : SimpleGraph (Fin (literalNecklaceBlockSize δ k j)))).degree ⟨i, u⟩
  have := i.isLt; rw [seqSumBot_degree]; dsimp only
  split_ifs <;> first | omega |
    (simp only [literalNecklaceBlockSize_def, zero_add, add_zero]; split_ifs <;> omega)
/-- For $\delta \ge 3$ and $k \ge 2$, `literalNecklaceGraph δ k` does not have minimum degree
$\delta$. -/
theorem literalNecklaceGraph_minDegree_ne {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (literalNecklaceGraph δ k).minDegree ≠ δ := by rw [literalNecklaceGraph_minDegree hδ hk]; omega
/-- On `literalNecklaceGraph 3 2`, the minimum transmission is $28 \ne 29$ and the maximum
transmission is $50 \ne 49$. -/
theorem literalNecklaceGraph_three_two_transmissions :
    (∃ u, IsMedianVertex (literalNecklaceGraph 3 2) u ∧
      (literalNecklaceGraph 3 2).transmission u = 28 ∧
      (literalNecklaceGraph 3 2).transmission u ≠ 2 * 3 * 2 ^ 2 + 4 * 2 - 3) ∧
    (∃ v, IsMarginVertex (literalNecklaceGraph 3 2) v ∧
      (literalNecklaceGraph 3 2).transmission v = 50 ∧
      (literalNecklaceGraph 3 2).transmission v ≠ 4 * 3 * 2 ^ 2 - 3 * 2 + 4 * 2 - 1) := by
  have htr := seqSumBot_transmission (m := 8) (b := literalNecklaceBlockSize 3 2)
    (by decide) (one_le_literalNecklaceBlockSize (δ := 3) (k := 2) (by decide))
  have hbnd : ∀ i : Fin 8,
      28 ≤ 2 * (literalNecklaceBlockSize 3 2 i - 1) +
          ∑ j : Fin 8, literalNecklaceBlockSize 3 2 j * Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ∧
        2 * (literalNecklaceBlockSize 3 2 i - 1) +
          ∑ j : Fin 8, literalNecklaceBlockSize 3 2 j * Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤
            50 := fun i ↦ by fin_cases i <;> decide
  let u₀ : Σ i : Fin (4 * 2), Fin (literalNecklaceBlockSize 3 2 i) :=
    ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  let v₀ : Σ i : Fin (4 * 2), Fin (literalNecklaceBlockSize 3 2 i) :=
    ⟨⟨7, by decide⟩, ⟨0, by decide⟩⟩
  have hu₀ : (literalNecklaceGraph 3 2).transmission u₀ = 28 := by
    rw [literalNecklaceGraph_def, htr u₀]; decide
  have hv₀ : (literalNecklaceGraph 3 2).transmission v₀ = 50 := by
    rw [literalNecklaceGraph_def, htr v₀]; decide
  exact ⟨⟨u₀, isMedianVertex_iff.mpr fun w ↦ by
      rw [hu₀, literalNecklaceGraph_def, htr w]; exact (hbnd w.1).1, hu₀, by omega⟩,
    ⟨v₀, isMarginVertex_iff.mpr fun w ↦ by
      rw [hv₀, literalNecklaceGraph_def, htr w]; exact (hbnd w.1).2, hv₀, by omega⟩⟩
end LiteralNecklace

/-! ### 3. Repaired Symmetric Necklace Graph `extremalNecklaceGraph` and Sharpness -/
section ExtremalNecklace
/-- Block sizes of the symmetric $4k$-block necklace graph $G_{\delta, k}$. -/
def necklaceBlockSize (δ k : ℕ) (i : Fin (4 * k)) : ℕ :=
  if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else if i.val = 1 ∨ i.val = 4 * k - 2 then δ else δ - 1
/-- Definitional expansion of `necklaceBlockSize`. -/
theorem necklaceBlockSize_def (δ k : ℕ) (i : Fin (4 * k)) :
    necklaceBlockSize δ k i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1
      else if i.val = 1 ∨ i.val = 4 * k - 2 then δ else δ - 1 := by rfl
/-- For $\delta \ge 3$, every block of `necklaceBlockSize δ k` is nonempty. -/
theorem one_le_necklaceBlockSize {δ k : ℕ} (hδ : 3 ≤ δ) (i : Fin (4 * k)) :
    1 ≤ necklaceBlockSize δ k i := by rw [necklaceBlockSize_def]; split_ifs <;> omega
/-- For $k \ge 1$ even, the left central block $2k - 1$ has size $1$. -/
theorem necklaceBlockSize_center_left {δ k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    necklaceBlockSize δ k ⟨2 * k - 1, by omega⟩ = 1 := by
  obtain ⟨m, rfl⟩ := heven; rw [necklaceBlockSize_def]; dsimp only; split_ifs <;> omega
/-- For $k \ge 1$ even, the right central block $2k$ has size $1$. -/
theorem necklaceBlockSize_center_right {δ k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    necklaceBlockSize δ k ⟨2 * k, by omega⟩ = 1 := by
  obtain ⟨m, rfl⟩ := heven; rw [necklaceBlockSize_def]; dsimp only; split_ifs <;> omega
/-- The symmetric triangle-free extremal necklace graph $G_{\delta, k}$. -/
def extremalNecklaceGraph (δ k : ℕ) :
    SimpleGraph (Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) :=
  seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (necklaceBlockSize δ k i)))
/-- Definitional expansion of `extremalNecklaceGraph`. -/
theorem extremalNecklaceGraph_def (δ k : ℕ) : extremalNecklaceGraph δ k =
    seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (necklaceBlockSize δ k i))) := by rfl
/-- Computable decidability of adjacency in `extremalNecklaceGraph δ k`. -/
instance instDecidableRelExtremalNecklaceGraphAdj (δ k : ℕ) :
    DecidableRel (extremalNecklaceGraph δ k).Adj := by
  rw [extremalNecklaceGraph_def]; infer_instance
private lemma necklaceBlockSize_le_delta {δ k : ℕ} (hδ : 3 ≤ δ) (i : Fin (4 * k)) :
    necklaceBlockSize δ k i ≤ δ := by rw [necklaceBlockSize_def]; split_ifs <;> omega
private def revFin {m : ℕ} (i : Fin m) : Fin m := ⟨m - 1 - i.val, by omega⟩
private lemma revFin_involutive {m : ℕ} (i : Fin m) : revFin (revFin i) = i :=
  Fin.ext (by dsimp only [revFin]; omega)
private lemma necklaceBlockSize_rev {δ k : ℕ} (hk : 1 ≤ k) (i : Fin (4 * k)) :
    necklaceBlockSize δ k (revFin i) = necklaceBlockSize δ k i := by
  have hi := i.isLt; rw [necklaceBlockSize_def, necklaceBlockSize_def]
  split_ifs <;> first | rfl | (dsimp only [revFin] at *; omega)
/-- For $\delta \ge 3$ and $k \ge 2$, `extremalNecklaceGraph δ k` is connected. -/
theorem extremalNecklaceGraph_connected {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (extremalNecklaceGraph δ k).Connected := by
  rw [extremalNecklaceGraph_def]; exact seqSumBot_connected (by omega) (one_le_necklaceBlockSize hδ)
/-- For all $\delta, k \in \mathbb{N}$, `extremalNecklaceGraph δ k` is triangle-free. -/
theorem extremalNecklaceGraph_cliqueFree_three (δ k : ℕ) :
    (extremalNecklaceGraph δ k).CliqueFree 3 := by
  rw [extremalNecklaceGraph_def]; exact seqSumBot_cliqueFree_three
/-- For $\delta \ge 3$ and $k \ge 2$, `extremalNecklaceGraph δ k` has order $2k\delta + 2$. -/
theorem card_extremalNecklaceGraph_verts {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    Fintype.card (Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) = 2 * k * δ + 2 :=
  card_twoPointNecklace hδ (p₁ := 1) (p₂ := 4 * k - 2) (by omega) (by omega) fun i ↦ by
    rw [necklaceBlockSize_def, periodicNecklaceBlock_def]; split_ifs <;> omega
/-- In `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$), the unique vertex in block `0`
has degree $\delta$. -/
theorem extremalNecklaceGraph_zero_degree {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (extremalNecklaceGraph δ k).degree
      ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩ = δ := by
  change (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (necklaceBlockSize δ k i)))).degree _ = δ
  rw [seqSumBot_degree]; dsimp only
  split_ifs <;> try omega
  rw [zero_add, necklaceBlockSize_def]; simp
/-- For $\delta \ge 3$ and $k \ge 2$, `extremalNecklaceGraph δ k` has minimum degree $\delta$. -/
theorem extremalNecklaceGraph_minDegree {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (extremalNecklaceGraph δ k).minDegree = δ := by
  let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
  have : Nonempty (Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) := ⟨v₀⟩
  refine le_antisymm (((extremalNecklaceGraph δ k).minDegree_le_degree v₀).trans_eq
    (extremalNecklaceGraph_zero_degree hδ hk))
    ((extremalNecklaceGraph δ k).le_minDegree_of_forall_le_degree δ fun ⟨i, u⟩ ↦ ?_)
  change δ ≤ (seqSumGraph fun j ↦ (⊥ : SimpleGraph (Fin (necklaceBlockSize δ k j)))).degree ⟨i, u⟩
  have := i.isLt; rw [seqSumBot_degree]; dsimp only
  split_ifs <;> first | omega |
    (simp only [necklaceBlockSize_def, zero_add, add_zero]; split_ifs <;> omega)
private lemma extremalNecklaceGraph_dist_of_ne_val {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    {x y : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)} (hne : x.1.val ≠ y.1.val) :
    (extremalNecklaceGraph δ k).dist x y = Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) := by
  have hfst : x.1 ≠ y.1 := fun h ↦ hne (congrArg Fin.val h)
  have hxy : x ≠ y := fun h ↦ hfst (congrArg Sigma.fst h)
  rw [extremalNecklaceGraph_def, seqSumBot_dist (by omega) (one_le_necklaceBlockSize hδ)]
  simp [hxy, hfst]
/-- For $\delta \ge 3$ and $k \ge 2$, `extremalNecklaceGraph δ k` has diameter $4k - 1$. -/
theorem extremalNecklaceGraph_diam {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (extremalNecklaceGraph δ k).diam = 4 * k - 1 := by
  have hconn := extremalNecklaceGraph_connected hδ hk
  refine le_antisymm
    (ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.mpr fun x y ↦ ?_)) ?_
  · rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le, extremalNecklaceGraph_def,
      seqSumBot_dist (by omega) (one_le_necklaceBlockSize hδ)]
    split_ifs <;> [omega; omega; (have := x.1.isLt; have := y.1.isLt; omega)]
  · let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
      ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
    let vEnd : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
      ⟨⟨4 * k - 1, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
    have hv : (extremalNecklaceGraph δ k).dist v₀ vEnd = 4 * k - 1 := by
      rw [extremalNecklaceGraph_dist_of_ne_val hδ hk (by dsimp only [v₀, vEnd]; omega)]
      dsimp only [v₀, vEnd]; omega
    exact hv ▸ (extremalNecklaceGraph δ k).dist_le_diam hconn.ediam_ne_top
/-- For $\delta \ge 3$ and $k \ge 2$, `extremalNecklaceGraph δ k` has radius $2k$. -/
theorem extremalNecklaceGraph_graphRadius {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    graphRadius (extremalNecklaceGraph δ k) = 2 * k := by
  have hconn := extremalNecklaceGraph_connected hδ hk
  let u₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨2 * k - 1, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
  refine le_antisymm (graphRadius_le_of_forall_dist_le hconn (u := u₀) fun y ↦ ?_) ?_
  · rw [extremalNecklaceGraph_def, seqSumBot_dist (by omega) (one_le_necklaceBlockSize hδ)]
    split_ifs <;> [omega; omega; (dsimp only [u₀]; have := y.1.isLt; omega)]
  · rw [le_graphRadius_iff_of_connected hconn]; intro x
    by_cases hx : x.1.val < 2 * k
    · let vEnd : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
        ⟨⟨4 * k - 1, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
      have hd : 2 * k ≤ (extremalNecklaceGraph δ k).dist x vEnd := by
        rw [extremalNecklaceGraph_dist_of_ne_val hδ hk (by dsimp only [vEnd]; omega)]
        dsimp only [vEnd]; omega
      exact (Nat.cast_le.mpr hd).trans
        ((hconn x vEnd).coe_dist_eq_edist.trans_le (extremalNecklaceGraph δ k).edist_le_eccent)
    · let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
        ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
      have hd : 2 * k ≤ (extremalNecklaceGraph δ k).dist x v₀ := by
        rw [extremalNecklaceGraph_dist_of_ne_val hδ hk (by dsimp only [v₀]; omega)]
        dsimp only [v₀]; omega
      exact (Nat.cast_le.mpr hd).trans
        ((hconn x v₀).coe_dist_eq_edist.trans_le (extremalNecklaceGraph δ k).edist_le_eccent)
private def necklaceBlockDistSum (δ k r : ℕ) : ℕ :=
  ∑ j : Fin (4 * k), necklaceBlockSize δ k j * Int.natAbs ((r : ℤ) - (j.val : ℤ))
private lemma necklaceBlockDistSum_rev {δ k : ℕ} (hk : 1 ≤ k) (i : Fin (4 * k)) :
    necklaceBlockDistSum δ k (revFin i).val = necklaceBlockDistSum δ k i.val := by
  unfold necklaceBlockDistSum
  refine Finset.sum_bij' (fun j _ ↦ revFin j) (fun j _ ↦ revFin j)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ revFin_involutive j) (fun j _ ↦ revFin_involutive j) fun j _ ↦ ?_
  rw [necklaceBlockSize_rev hk j]; congr 1
  dsimp only [revFin]; have := i.isLt; have := j.isLt; omega
private lemma sum_necklaceBlockSize_univ {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
     ∑ j : Fin (4 * k), necklaceBlockSize δ k j = 2 * k * δ + 2 := by
  simpa [Fintype.card_sigma] using card_extremalNecklaceGraph_verts hδ hk
private lemma sum_necklaceBlockSize_half {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < 2 * k),
      necklaceBlockSize δ k j = k * δ + 1 := by
  have htot := sum_necklaceBlockSize_univ hδ hk
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (4 * k) ↦ j.val < 2 * k),
    Nat.mul_assoc] at htot
  have hLR : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < 2 * k),
        necklaceBlockSize δ k j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ ¬ j.val < 2 * k),
        necklaceBlockSize δ k j :=
    Finset.sum_bij' (fun j _ ↦ revFin j) (fun j _ ↦ revFin j)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only [revFin]; omega⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; dsimp only [revFin]; have := j.isLt; omega⟩)
      (fun j _ ↦ revFin_involutive j) (fun j _ ↦ revFin_involutive j)
      fun j _ ↦ (necklaceBlockSize_rev (by omega) j).symm
  omega
private lemma necklaceBlockDistSum_step {δ k r : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    (necklaceBlockDistSum δ k (r + 1) : ℤ) - (necklaceBlockDistSum δ k r : ℤ) =
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < r + 1),
        (necklaceBlockSize δ k j : ℤ)) - (2 * (k : ℤ) * (δ : ℤ) + 2) := by
  unfold necklaceBlockDistSum
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (4 * k) ↦ j.val < r + 1)]
  have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < r + 1),
      ((necklaceBlockSize δ k j * Int.natAbs (((r + 1 : ℕ) : ℤ) - (j.val : ℤ)) : ℕ) -
        ((necklaceBlockSize δ k j * Int.natAbs ((r : ℤ) - (j.val : ℤ)) : ℕ) : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < r + 1),
        (necklaceBlockSize δ k j : ℤ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [show Int.natAbs (((r + 1 : ℕ) : ℤ) - (j.val : ℤ)) = r + 1 - j.val by
          rw [Nat.cast_add, Nat.cast_one]; omega,
        show Int.natAbs ((r : ℤ) - (j.val : ℤ)) = r - j.val by omega]
      push_cast; zify [show j.val ≤ r by omega, show j.val ≤ r + 1 by omega]; ring
  have hB : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ ¬ j.val < r + 1),
      ((necklaceBlockSize δ k j * Int.natAbs (((r + 1 : ℕ) : ℤ) - (j.val : ℤ)) : ℕ) -
        ((necklaceBlockSize δ k j * Int.natAbs ((r : ℤ) - (j.val : ℤ)) : ℕ) : ℤ)) =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ ¬ j.val < r + 1),
        (necklaceBlockSize δ k j : ℤ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [show Int.natAbs (((r + 1 : ℕ) : ℤ) - (j.val : ℤ)) = j.val - (r + 1) by
        rw [Nat.cast_add, Nat.cast_one]; omega,
      show Int.natAbs ((r : ℤ) - (j.val : ℤ)) = j.val - r by omega]
    push_cast; zify [show r + 1 ≤ j.val by omega, show r ≤ j.val by omega]; ring
  have htot : (∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < r + 1),
        (necklaceBlockSize δ k j : ℤ)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ ¬ j.val < r + 1),
        (necklaceBlockSize δ k j : ℤ)) = 2 * (k : ℤ) * (δ : ℤ) + 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    have hu : ((∑ j : Fin (4 * k), necklaceBlockSize δ k j : ℕ) : ℤ) =
        ((2 * k * δ + 2 : ℕ) : ℤ) := by exact_mod_cast sum_necklaceBlockSize_univ hδ hk
    push_cast at hu; exact hu
  rw [hA, hB]; linarith
private lemma necklaceBlockDistSum_strict_decr {δ k r : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (hr : r < 2 * k - 1) :
    necklaceBlockDistSum δ k (r + 1) + 2 ≤ necklaceBlockDistSum δ k r := by
  have hstep := necklaceBlockDistSum_step hδ hk (r := r)
  let A : Finset (Fin (4 * k)) := Finset.univ.filter fun j ↦ j.val < r + 1
  let H : Finset (Fin (4 * k)) := Finset.univ.filter fun j ↦ j.val < 2 * k
  let mid : Fin (4 * k) := ⟨2 * k - 1, by omega⟩
  have hsub : insert mid A ⊆ H := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hjA
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [mid]; omega⟩
    · rw [Finset.mem_filter] at hjA ⊢; exact ⟨Finset.mem_univ _, by omega⟩
  have hnotMem : mid ∉ A := fun hm ↦ by
    have := (Finset.mem_filter.mp hm).2; dsimp only [mid] at this; omega
  have hsum_le : ∑ j ∈ A, necklaceBlockSize δ k j + 1 ≤ k * δ + 1 := by
    calc ∑ j ∈ A, necklaceBlockSize δ k j + 1
        ≤ necklaceBlockSize δ k mid + ∑ j ∈ A, necklaceBlockSize δ k j := by
          have := one_le_necklaceBlockSize hδ mid; omega
      _ = ∑ j ∈ insert mid A, necklaceBlockSize δ k j := (Finset.sum_insert hnotMem).symm
      _ ≤ k * δ + 1 :=
          (Finset.sum_le_sum_of_subset hsub).trans_eq (sum_necklaceBlockSize_half hδ hk)
  have hA_z : ∑ j ∈ A, (necklaceBlockSize δ k j : ℤ) ≤ (k : ℤ) * (δ : ℤ) := by
    have hcast : ((∑ j ∈ A, necklaceBlockSize δ k j + 1 : ℕ) : ℤ) ≤ ((k * δ + 1 : ℕ) : ℤ) := by
      exact_mod_cast hsum_le
    push_cast at hcast; linarith
  change _ - _ = 2 * (∑ j ∈ A, (necklaceBlockSize δ k j : ℤ)) - _ at hstep
  exact_mod_cast (by nlinarith :
    (necklaceBlockDistSum δ k (r + 1) : ℤ) + 2 ≤ (necklaceBlockDistSum δ k r : ℤ))
private lemma necklaceBlockDistSum_le_of_le_center {δ k a b : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (hab : a ≤ b) (hb : b ≤ 2 * k - 1) :
    necklaceBlockDistSum δ k b ≤ necklaceBlockDistSum δ k a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hstep := necklaceBlockDistSum_strict_decr hδ hk (r := a + d) (by omega)
    rw [← Nat.add_assoc]; omega
private lemma necklaceBlockDistSum_center_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    necklaceBlockDistSum δ k (2 * k) = necklaceBlockDistSum δ k (2 * k - 1) := by
  have hstep := necklaceBlockDistSum_step hδ hk (r := 2 * k - 1)
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at hstep
  have hhalf : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < 2 * k),
      (necklaceBlockSize δ k j : ℤ) = (k : ℤ) * (δ : ℤ) + 1 := by
    have h : ((∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) ↦ j.val < 2 * k),
        necklaceBlockSize δ k j : ℕ) : ℤ) = ((k * δ + 1 : ℕ) : ℤ) := by
      exact_mod_cast sum_necklaceBlockSize_half hδ hk
    push_cast at h; exact h
  rw [hhalf] at hstep
  exact_mod_cast (by nlinarith :
    (necklaceBlockDistSum δ k (2 * k) : ℤ) = (necklaceBlockDistSum δ k (2 * k - 1) : ℤ))
private lemma necklaceBlockDistSum_zero_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    necklaceBlockDistSum δ k 0 = 4 * δ * k ^ 2 - δ * k + 4 * k - 1 := by
  have h0 : necklaceBlockDistSum δ k 0 = ∑ j : Fin (4 * k), necklaceBlockSize δ k j * j.val := by
    unfold necklaceBlockDistSum; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  have hrefl : ∑ j : Fin (4 * k), necklaceBlockSize δ k j * j.val =
      ∑ j : Fin (4 * k), necklaceBlockSize δ k j * (4 * k - 1 - j.val) :=
    Finset.sum_bij' (fun j _ ↦ revFin j) (fun j _ ↦ revFin j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ revFin_involutive j) (fun j _ ↦ revFin_involutive j) fun j _ ↦ by
        rw [necklaceBlockSize_rev (by omega) j]; congr 1
        dsimp only [revFin]; have := j.isLt; omega
  have hsum_univ := sum_necklaceBlockSize_univ hδ hk
  have hdouble : 2 * necklaceBlockDistSum δ k 0 = (4 * k - 1) * (2 * k * δ + 2) := by
    calc 2 * necklaceBlockDistSum δ k 0
        = (∑ j : Fin (4 * k), necklaceBlockSize δ k j * j.val) +
            (∑ j : Fin (4 * k), necklaceBlockSize δ k j * (4 * k - 1 - j.val)) := by
          rw [h0, two_mul, ← hrefl]
      _ = ∑ j : Fin (4 * k), necklaceBlockSize δ k j * (4 * k - 1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.mul_add]; congr 1; have := j.isLt; omega
      _ = (4 * k - 1) * (2 * k * δ + 2) := by rw [← Finset.sum_mul, hsum_univ, mul_comm]
  have hge1 : δ * k ≤ 4 * δ * k ^ 2 := by
    rw [sq, show 4 * δ * (k * k) = (δ * k) * (4 * k) by ring]
    exact Nat.le_mul_of_pos_right _ (by omega)
  zify [hge1, show 1 ≤ 4 * δ * k ^ 2 - δ * k + 4 * k by omega, show 1 ≤ 4 * k by omega]
    at hdouble ⊢
  nlinarith
private lemma necklaceBlockDistSum_one_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) :
    necklaceBlockDistSum δ k 1 + 2 * k * δ = necklaceBlockDistSum δ k 0 := by
  have hstep := necklaceBlockDistSum_step hδ hk (r := 0)
  have hfilt : (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 0 + 1) = {⟨0, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (by dsimp only; omega), fun h ↦ by subst h; simp⟩
  rw [Nat.zero_add, hfilt, Finset.sum_singleton] at hstep
  have hb0 : necklaceBlockSize δ k ⟨0, by omega⟩ = 1 := by rw [necklaceBlockSize_def]; simp
  rw [hb0, Nat.cast_one] at hstep
  exact_mod_cast (by push_cast; linarith :
    ((necklaceBlockDistSum δ k 1 + 2 * k * δ : ℕ) : ℤ) = (necklaceBlockDistSum δ k 0 : ℤ))
private lemma necklaceBlockDistSum_two_mul_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) :
    necklaceBlockDistSum δ k (2 * k) = 2 * δ * k ^ 2 + 4 * k - 3 := by
  obtain ⟨m, rfl⟩ := heven; have hm1 : 1 ≤ m := by omega
  rw [show 2 * (m + m) = 4 * m by ring]; unfold necklaceBlockDistSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m)]
  have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m),
        necklaceBlockSize δ (m + m) j * Int.natAbs (((4 * m : ℕ) : ℤ) - (j.val : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m),
        necklaceBlockSize δ (m + m) j * (4 * m - j.val) :=
    Finset.sum_congr rfl fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; congr 1; omega
  have hR : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ ¬ j.val < 4 * m),
        necklaceBlockSize δ (m + m) j * Int.natAbs (((4 * m : ℕ) : ℤ) - (j.val : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m),
        necklaceBlockSize δ (m + m) j * (4 * m - 1 - j.val) :=
    Finset.sum_bij' (fun j _ ↦ revFin j) (fun j _ ↦ revFin j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; dsimp only [revFin]; have := j.isLt; omega⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; dsimp only [revFin]; have := j.isLt; omega⟩)
      (fun j _ ↦ revFin_involutive j) (fun j _ ↦ revFin_involutive j) fun j hj ↦ by
        rw [necklaceBlockSize_rev (by omega) j]; congr 1
        dsimp only [revFin]; have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega
  rw [hL, hR, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m),
        (necklaceBlockSize δ (m + m) j * (4 * m - j.val) +
          necklaceBlockSize δ (m + m) j * (4 * m - 1 - j.val)) =
      ∑ r ∈ Finset.range (4 * m),
        (periodicNecklaceBlock δ r + (if r = 1 then 1 else 0)) * (8 * m - 1 - 2 * r) := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * (m + m)) ↦ j.val < 4 * m),
          (necklaceBlockSize δ (m + m) j * (4 * m - j.val) +
            necklaceBlockSize δ (m + m) j * (4 * m - 1 - j.val)) =
        ∑ i : Fin (4 * m),
          necklaceBlockSize δ (m + m) ⟨i.val, by omega⟩ * (8 * m - 1 - 2 * i.val) :=
      Finset.sum_bij' (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun j hj ↦ by
          dsimp only; have := (Finset.mem_filter.mp hj).2; rw [← Nat.mul_add]; congr 1; omega
    have hcongr : ∑ i : Fin (4 * m),
          necklaceBlockSize δ (m + m) ⟨i.val, by omega⟩ * (8 * m - 1 - 2 * i.val) =
        ∑ i : Fin (4 * m),
          (periodicNecklaceBlock δ i.val + (if i.val = 1 then 1 else 0)) *
            (8 * m - 1 - 2 * i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have := i.isLt; congr 1; rw [necklaceBlockSize_def, periodicNecklaceBlock_def]
        dsimp only; split_ifs <;> omega
    rw [hbij, hcongr, Fin.sum_univ_eq_sum_range
      (fun r ↦ (periodicNecklaceBlock δ r + (if r = 1 then 1 else 0)) * (8 * m - 1 - 2 * r))]
  have hadd : ∑ r ∈ Finset.range (4 * m),
      (periodicNecklaceBlock δ r + (if r = 1 then 1 else 0)) * (8 * m - 1 - 2 * r) =
      (∑ r ∈ Finset.range (4 * m), periodicNecklaceBlock δ r * (8 * m - 1 - 2 * r)) +
        (8 * m - 3) := by
    simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < 4 * m))]
    have hrest : ∑ x ∈ (Finset.range (4 * m)).erase 1,
        (if x = 1 then 1 else 0) * (8 * m - 1 - 2 * x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    rw [hrest, add_zero]; simp only [↓reduceIte, one_mul]; omega
  have hper_weighted : ∀ (N p : ℕ), p ≤ N →
      ∑ r ∈ Finset.range (4 * p), periodicNecklaceBlock δ r * (8 * N - 1 - 2 * r) =
        8 * δ * p * (2 * N - p) := fun N p hpN ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show 4 * (p + 1) = 4 * p + 4 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have h0 : periodicNecklaceBlock δ (4 * p) = 1 := by simp [periodicNecklaceBlock]
      have h1 : periodicNecklaceBlock δ (4 * p + 1) = δ - 1 := by
        dsimp [periodicNecklaceBlock]; split_ifs <;> omega
      have h2 : periodicNecklaceBlock δ (4 * p + 2) = δ - 1 := by
        dsimp [periodicNecklaceBlock]; split_ifs <;> omega
      have h3 : periodicNecklaceBlock δ (4 * p + 3) = 1 := by
        dsimp [periodicNecklaceBlock]; split_ifs <;> omega
      rw [h0, h1, h2, h3]
      zify [show 1 ≤ δ by omega, show 2 * (4 * p) ≤ 8 * N - 1 by omega,
        show 2 * (4 * p + 1) ≤ 8 * N - 1 by omega, show 2 * (4 * p + 2) ≤ 8 * N - 1 by omega,
        show 2 * (4 * p + 3) ≤ 8 * N - 1 by omega, show 1 ≤ 8 * N by omega,
        show p ≤ 2 * N by omega, show p + 1 ≤ 2 * N by omega]; ring
  rw [hcomb, hadd, hper_weighted m m le_rfl, show 2 * m - m = m by omega]
  zify [show 3 ≤ 8 * m by omega, show 3 ≤ 2 * δ * (m + m) ^ 2 + 4 * (m + m) by nlinarith]; ring
private lemma transmission_extremalNecklaceGraph_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (x : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) :
    (extremalNecklaceGraph δ k).transmission x =
      2 * (necklaceBlockSize δ k x.1 - 1) + necklaceBlockDistSum δ k x.1.val := by
  rw [extremalNecklaceGraph_def]
  exact seqSumBot_transmission (by omega) (one_le_necklaceBlockSize hδ) x
private lemma transmission_center_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) (heven : Even k)
    {x : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hx : x.1.val = 2 * k - 1 ∨ x.1.val = 2 * k) :
    (extremalNecklaceGraph δ k).transmission x = necklaceBlockDistSum δ k (2 * k) := by
  rw [transmission_extremalNecklaceGraph_eq hδ hk x]; rcases hx with hx1 | hx2
  · have hi : x.1 = ⟨2 * k - 1, by omega⟩ := Fin.ext hx1
    rw [hi, necklaceBlockSize_center_left (by omega) heven]; dsimp only
    rw [necklaceBlockDistSum_center_eq hδ hk]; omega
  · have hi : x.1 = ⟨2 * k, by omega⟩ := Fin.ext hx2
    rw [hi, necklaceBlockSize_center_right (by omega) heven]; simp
private lemma transmission_end_eq {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    {x : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hx : x.1.val = 0 ∨ x.1.val = 4 * k - 1) :
    (extremalNecklaceGraph δ k).transmission x = necklaceBlockDistSum δ k 0 := by
  rw [transmission_extremalNecklaceGraph_eq hδ hk x]; rcases hx with hx0 | hxLast
  · have hi : x.1 = ⟨0, by omega⟩ := Fin.ext hx0
    have hb0 : necklaceBlockSize δ k ⟨0, by omega⟩ = 1 := by rw [necklaceBlockSize_def]; simp
    rw [hi, hb0]; simp
  · have hrev0 : (revFin x.1).val = 0 := by dsimp only [revFin]; omega
    have hsym := necklaceBlockDistSum_rev (δ := δ) (by omega) x.1; rw [hrev0, hxLast] at hsym
    have hi : x.1 = ⟨4 * k - 1, by omega⟩ := Fin.ext hxLast
    have hbL : necklaceBlockSize δ k ⟨4 * k - 1, by omega⟩ = 1 := by
      rw [necklaceBlockSize_def]; dsimp only; split_ifs <;> omega
    rw [hi, hbL]; dsimp only; omega
/-- Median vertices of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$ even) are precisely
the central singleton blocks $2k - 1$ and $2k$. -/
theorem isMedianVertex_extremalNecklaceGraph_iff {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) (x : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) :
    IsMedianVertex (extremalNecklaceGraph δ k) x ↔ x.1.val = 2 * k - 1 ∨ x.1.val = 2 * k := by
  let u₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨2 * k, by omega⟩, ⟨0, by rw [necklaceBlockSize_center_right (by omega) heven]; decide⟩⟩
  have hu₀_tr := transmission_center_eq hδ hk heven (x := u₀) (Or.inr rfl)
  have hmin_all : ∀ y : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i),
      necklaceBlockDistSum δ k (2 * k) ≤ (extremalNecklaceGraph δ k).transmission y ∧
        ((extremalNecklaceGraph δ k).transmission y ≤ necklaceBlockDistSum δ k (2 * k) →
          y.1.val = 2 * k - 1 ∨ y.1.val = 2 * k) := fun y ↦ by
    rcases lt_or_ge y.1.val (2 * k - 1) with hlt | hge
    · rw [transmission_extremalNecklaceGraph_eq hδ hk y]
      have hle := necklaceBlockDistSum_le_of_le_center hδ hk (a := y.1.val + 1) (b := 2 * k - 1)
        (by omega) le_rfl
      have hst := necklaceBlockDistSum_strict_decr hδ hk hlt
      have hc := necklaceBlockDistSum_center_eq hδ hk; exact ⟨by omega, fun _ ↦ by omega⟩
    · rcases le_or_gt y.1.val (2 * k) with hmid | hgt
      · have hcase : y.1.val = 2 * k - 1 ∨ y.1.val = 2 * k := by omega
        rw [transmission_center_eq hδ hk heven hcase]; exact ⟨le_rfl, fun _ ↦ hcase⟩
      · rw [transmission_extremalNecklaceGraph_eq hδ hk y]
        have hrev_lt : (revFin y.1).val < 2 * k - 1 := by
          dsimp only [revFin]; have := y.1.isLt; omega
        have hle := necklaceBlockDistSum_le_of_le_center hδ hk
          (a := (revFin y.1).val + 1) (b := 2 * k - 1) (by omega) le_rfl
        have hst := necklaceBlockDistSum_strict_decr hδ hk hrev_lt
        have hsym := necklaceBlockDistSum_rev (δ := δ) (by omega) y.1
        have hc := necklaceBlockDistSum_center_eq hδ hk; exact ⟨by omega, fun _ ↦ by omega⟩
  rw [isMedianVertex_iff]
  exact ⟨fun hmed ↦ (hmin_all x).2 (hu₀_tr ▸ hmed u₀),
    fun hx w ↦ (transmission_center_eq hδ hk heven hx).symm ▸ (hmin_all w).1⟩
/-- Every median vertex of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$ even) has
transmission $2\delta k^2 + 4k - 3$. -/
theorem transmission_median_extremalNecklaceGraph {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) {u : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hu : IsMedianVertex (extremalNecklaceGraph δ k) u) :
    (extremalNecklaceGraph δ k).transmission u = 2 * δ * k ^ 2 + 4 * k - 3 := by
  rw [transmission_center_eq hδ hk heven
    ((isMedianVertex_extremalNecklaceGraph_iff hδ hk heven u).mp hu),
    necklaceBlockDistSum_two_mul_eq hδ hk heven]
/-- Margin vertices of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$) are precisely the
endpoint blocks $0$ and $4k - 1$. -/
theorem isMarginVertex_extremalNecklaceGraph_iff {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (x : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) :
    IsMarginVertex (extremalNecklaceGraph δ k) x ↔ x.1.val = 0 ∨ x.1.val = 4 * k - 1 := by
  let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
  have hv₀_tr := transmission_end_eq hδ hk (x := v₀) (Or.inl rfl)
  have hmax_all : ∀ y : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i),
      (extremalNecklaceGraph δ k).transmission y ≤ necklaceBlockDistSum δ k 0 ∧
        (necklaceBlockDistSum δ k 0 ≤ (extremalNecklaceGraph δ k).transmission y →
          y.1.val = 0 ∨ y.1.val = 4 * k - 1) := fun y ↦ by
    by_cases hend : y.1.val = 0 ∨ y.1.val = 4 * k - 1
    · rw [transmission_end_eq hδ hk hend]; exact ⟨le_rfl, fun _ ↦ hend⟩
    · push Not at hend; rw [transmission_extremalNecklaceGraph_eq hδ hk y]
      have h2kδ : 2 * δ < 2 * k * δ := by
        rw [show 2 * k * δ = k * (2 * δ) by ring]; exact lt_mul_of_one_lt_left (by omega) hk
      have hb_le := necklaceBlockSize_le_delta hδ y.1
      have h1_eq := necklaceBlockDistSum_one_eq hδ hk
      rcases le_or_gt y.1.val (2 * k - 1) with hleft | hright
      · have hle1 := necklaceBlockDistSum_le_of_le_center hδ hk
          (a := 1) (b := y.1.val) (by omega) hleft
        exact ⟨by omega, fun _ ↦ by omega⟩
      · have hle1 := necklaceBlockDistSum_le_of_le_center hδ hk
          (a := 1) (b := (revFin y.1).val)
          (by dsimp only [revFin]; have := y.1.isLt; omega)
          (by dsimp only [revFin]; have := y.1.isLt; omega)
        have hsym := necklaceBlockDistSum_rev (δ := δ) (by omega) y.1
        exact ⟨by omega, fun _ ↦ by omega⟩
  rw [isMarginVertex_iff]
  exact ⟨fun hmar ↦ (hmax_all x).2 (hv₀_tr ▸ hmar v₀),
    fun hx w ↦ (transmission_end_eq hδ hk hx).symm ▸ (hmax_all w).1⟩
/-- Every margin vertex of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$) has
transmission $4\delta k^2 - \delta k + 4k - 1$. -/
theorem transmission_margin_extremalNecklaceGraph {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    {v : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hv : IsMarginVertex (extremalNecklaceGraph δ k) v) :
    (extremalNecklaceGraph δ k).transmission v = 4 * δ * k ^ 2 - δ * k + 4 * k - 1 := by
  rw [transmission_end_eq hδ hk ((isMarginVertex_extremalNecklaceGraph_iff hδ hk v).mp hv),
    necklaceBlockDistSum_zero_eq hδ hk]
/-- Factored real-valued form $(2\delta k + 2)(2k - 1/2)$ of the margin vertex transmission. -/
theorem transmission_margin_extremalNecklaceGraph_real {δ k : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    {v : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hv : IsMarginVertex (extremalNecklaceGraph δ k) v) :
    ((extremalNecklaceGraph δ k).transmission v : ℝ) =
      (2 * (δ : ℝ) * (k : ℝ) + 2) * (2 * (k : ℝ) - 1 / 2) := by
  rw [transmission_margin_extremalNecklaceGraph hδ hk hv]
  have hge1 : δ * k ≤ 4 * δ * k ^ 2 := by
    rw [sq, show 4 * δ * (k * k) = (δ * k) * (4 * k) by ring]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 4 * δ * k ^ 2 - δ * k + 4 * k), Nat.cast_add,
    Nat.cast_sub hge1]
  push_cast; ring
/-- Exact proximity of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$ even,
$n = 2k\delta + 2$). -/
theorem proximity_extremalNecklaceGraph {δ k n : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k) (heven : Even k)
    (hn : n = 2 * k * δ + 2) :
    proximity (extremalNecklaceGraph δ k) =
      ((n : ℝ) + 1) / (2 * (δ : ℝ)) - (6 * (δ : ℝ) + 3) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) := by
  have hcard := card_extremalNecklaceGraph_verts hδ hk
  let u₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨2 * k, by omega⟩, ⟨0, by rw [necklaceBlockSize_center_right (by omega) heven]; decide⟩⟩
  have hmed := (isMedianVertex_extremalNecklaceGraph_iff hδ hk heven u₀).mpr (Or.inr rfl)
  rw [← (isMedianVertex_iff_avgDist_eq_proximity (by omega) u₀).mp hmed, avgDist_def, hcard, ← hn,
    transmission_median_extremalNecklaceGraph hδ hk heven hmed,
    Nat.cast_sub (by nlinarith : 3 ≤ 2 * δ * k ^ 2 + 4 * k)]
  have hn_r : (n : ℝ) = 2 * (k : ℝ) * (δ : ℝ) + 2 := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  push_cast; field_simp [show (δ : ℝ) ≠ 0 by positivity, hn1_ne]; rw [hn_r]; ring
/-- Exact remoteness of `extremalNecklaceGraph δ k` ($\delta \ge 3$, $k \ge 2$,
$n = 2k\delta + 2$). -/
theorem remoteness_extremalNecklaceGraph {δ k n : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (hn : n = 2 * k * δ + 2) :
    remoteness (extremalNecklaceGraph δ k) =
      ((n : ℝ) - (δ : ℝ) / 2 - 1) / (δ : ℝ) - ((δ : ℝ) + 2) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) := by
  have hcard := card_extremalNecklaceGraph_verts hδ hk
  let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
  have hmar := (isMarginVertex_extremalNecklaceGraph_iff hδ hk v₀).mpr (Or.inl rfl)
  rw [← (isMarginVertex_iff_avgDist_eq_remoteness (by omega) v₀).mp hmar, avgDist_def, hcard, ← hn,
    transmission_margin_extremalNecklaceGraph_real hδ hk hmar]
  have hn_r : (n : ℝ) = 2 * (k : ℝ) * (δ : ℝ) + 2 := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  field_simp [show (δ : ℝ) ≠ 0 by positivity, hn1_ne]; rw [hn_r]; ring
/-- Exact formula for $\rho(G_{\delta, k}) - \pi(G_{\delta, k})$ ($\delta \ge 3$, $k \ge 2$ even,
$n = 2k\delta + 2$). -/
theorem remoteness_sub_proximity_extremalNecklaceGraph {δ k n : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) (hn : n = 2 * k * δ + 2) :
    remoteness (extremalNecklaceGraph δ k) - proximity (extremalNecklaceGraph δ k) =
      ((n : ℝ) - (δ : ℝ) - 3) / (2 * (δ : ℝ)) +
        (5 * (δ : ℝ) + 1) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) := by
  rw [remoteness_extremalNecklaceGraph hδ hk hn, proximity_extremalNecklaceGraph hδ hk heven hn]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  field_simp [show (δ : ℝ) ≠ 0 by positivity, hn1_ne]; ring
/-- Additive-constant sharpness of the triangle-free $\rho(G) - \pi(G)$ upper bound
`((n : ℝ) + 1) / (2 * δ) + 4` on `extremalNecklaceGraph δ k`. -/
theorem remoteness_sub_proximity_extremalNecklaceGraph_sharpness {δ k n : ℕ} (hδ : 3 ≤ δ)
    (hk : 2 ≤ k) (heven : Even k) (hn : n = 2 * k * δ + 2) :
    (((n : ℝ) + 1) / (2 * (δ : ℝ)) + 4) -
        (remoteness (extremalNecklaceGraph δ k) - proximity (extremalNecklaceGraph δ k)) ≤
      31 / 6 := by
  rw [remoteness_sub_proximity_extremalNecklaceGraph hδ hk heven hn]
  have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_r : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 14 ≤ n)
  have hpos : 0 ≤ (5 * (δ : ℝ) + 1) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  have hmain : (((n : ℝ) + 1) / (2 * (δ : ℝ)) + 4) -
      (((n : ℝ) - (δ : ℝ) - 3) / (2 * (δ : ℝ))) = 9 / 2 + 2 / (δ : ℝ) := by field_simp; ring
  have h2div : 2 / (δ : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith
/-- Additive-constant sharpness of the triangle-free $\mathrm{diam}(G) - \pi(G)$ upper bound
`(3 * (n - 1)) / (2 * δ) + 5 / 2` on `extremalNecklaceGraph δ k`. -/
theorem diam_sub_proximity_extremalNecklaceGraph_sharpness {δ k n : ℕ} (hδ : 3 ≤ δ)
    (hk : 2 ≤ k) (heven : Even k) (hn : n = 2 * k * δ + 2) :
    ((3 * ((n : ℝ) - 1)) / (2 * (δ : ℝ)) + 5 / 2) -
        (((extremalNecklaceGraph δ k).diam : ℝ) - proximity (extremalNecklaceGraph δ k)) ≤
      9 / 2 := by
  rw [extremalNecklaceGraph_diam hδ hk, proximity_extremalNecklaceGraph hδ hk heven hn,
    Nat.cast_sub (by omega : 1 ≤ 4 * k)]; push_cast
  have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_eq : (n : ℝ) = 2 * (k : ℝ) * (δ : ℝ) + 2 := by exact_mod_cast hn
  have hn_r : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 14 ≤ n)
  have hpos : 0 ≤ (6 * (δ : ℝ) + 3) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  have hid : ((3 * ((n : ℝ) - 1)) / (2 * (δ : ℝ)) + 5 / 2) -
      ((4 * (k : ℝ) - 1) - ((n : ℝ) + 1) / (2 * (δ : ℝ))) = 7 / 2 + 3 / (δ : ℝ) := by
    rw [hn_eq]; field_simp; ring
  have h3div : 3 / (δ : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith
/-- Exact formula for $\mathrm{rad}(G_{\delta, k}) - \pi(G_{\delta, k})$ ($\delta \ge 3$,
$k \ge 2$ even, $n = 2k\delta + 2$). -/
theorem radius_sub_proximity_extremalNecklaceGraph {δ k n : ℕ} (hδ : 3 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) (hn : n = 2 * k * δ + 2) :
    (graphRadius (extremalNecklaceGraph δ k) : ℝ) - proximity (extremalNecklaceGraph δ k) =
      ((n : ℝ) - 5) / (2 * (δ : ℝ)) + (6 * (δ : ℝ) + 3) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) := by
  rw [extremalNecklaceGraph_graphRadius hδ hk, proximity_extremalNecklaceGraph hδ hk heven hn]
  have hn_eq : (n : ℝ) = 2 * (k : ℝ) * (δ : ℝ) + 2 := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  push_cast; field_simp [show (δ : ℝ) ≠ 0 by positivity, hn1_ne]; rw [hn_eq]; ring
/-- Counterexample at $\delta = 3, k = 2$ ($n = 14$) showing that the additive gap between
$\frac{n - 1}{2\delta} + \frac{11}{2}$ and $\mathrm{rad}(G_{3, 2}) - \pi(G_{3, 2})$ exceeds $4$. -/
theorem radius_sub_proximity_extremalNecklaceGraph_three_two_gt_four :
    (((14 : ℝ) - 1) / (2 * 3) + 11 / 2) -
        ((graphRadius (extremalNecklaceGraph 3 2) : ℝ) - proximity (extremalNecklaceGraph 3 2)) >
      4 := by
  rw [radius_sub_proximity_extremalNecklaceGraph (δ := 3) (k := 2) (n := 14)
    (by decide) (by decide) (by decide) rfl]; norm_num
/-- Repaired additive-constant sharpness of `((n : ℝ) - 1) / (2 * δ) + 11 / 2` on
`extremalNecklaceGraph δ k`: the gap is strictly less than $37 / 6$. -/
theorem radius_sub_proximity_extremalNecklaceGraph_sharpness {δ k n : ℕ} (hδ : 3 ≤ δ)
    (hk : 2 ≤ k) (heven : Even k) (hn : n = 2 * k * δ + 2) :
    (((n : ℝ) - 1) / (2 * (δ : ℝ)) + 11 / 2) -
        ((graphRadius (extremalNecklaceGraph δ k) : ℝ) - proximity (extremalNecklaceGraph δ k)) <
      37 / 6 := by
  rw [radius_sub_proximity_extremalNecklaceGraph hδ hk heven hn]
  have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_r : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 14 ≤ n)
  have hpos : 0 < (6 * (δ : ℝ) + 3) / (2 * (δ : ℝ) * ((n : ℝ) - 1)) :=
    div_pos (by positivity) (mul_pos (by positivity) (by linarith))
  have hid : (((n : ℝ) - 1) / (2 * (δ : ℝ)) + 11 / 2) - (((n : ℝ) - 5) / (2 * (δ : ℝ))) =
      11 / 2 + 2 / (δ : ℝ) := by field_simp; ring
  have h2div : 2 / (δ : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith
end ExtremalNecklace

end Papers.arxiv_2106_02500
