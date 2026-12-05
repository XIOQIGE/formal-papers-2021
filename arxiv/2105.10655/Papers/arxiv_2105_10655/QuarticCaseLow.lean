module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernandez, Štefko Miklavič, Safet
   Penjić, "On certain regular nicely distance-balanced graphs", arXiv:2105.10655,
   https://arxiv.org/abs/2105.10655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10655.ValencyDiam

import Mathlib.Tactic.IntervalCases

/-!
# Quartic Regular Nicely Distance-Balanced Graphs: Diameter Four Obstruction

This module formalizes shared counting helpers (`quartic_ncard_nb_four`, `quartic_ncard_triple`,
`quartic_ncard_quad`) and Section 6.1 (Lemma 6.1 and Proposition 6.2) of Blas Fernández,
Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced graphs*,
`arXiv:2105.10655` (v1), under standard Lean axioms; Section 6.2 lives in
`Papers.arxiv_2105_10655.QuarticCase`.

## Main declarations

- `Papers.arxiv_2105_10655.lemma_6_1_ell_eq_two_and_adj`
- `Papers.arxiv_2105_10655.prop_6_2_diam_ne_four`

## Source correspondence

- Lemma 6.1 (``): `lemma_6_1_ell_eq_two_and_adj`.
- Proposition 6.2 (``) and Figure 3(b) (``):
  `prop_6_2_diam_ne_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

/-! ### 0. Shared Layer, Geodesic, and Closer-Set Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices in distinct distance layers relative to `(u, v)` are distinct. -/
theorem quartic_ne_of_layer {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : a ≠ b :=
  fun heq ↦ Set.disjoint_left.mp (disjoint_distLayer hne) ha (heq ▸ hb)

/-- A vertex cannot belong to two distinct distance layers relative to `(u, v)`. -/
theorem quartic_false_of_layer {u v a : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : a ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : False := (quartic_ne_of_layer ha hb hne) rfl

/-- Strict distance inequality implies membership in `G.closerSet a b` on a connected graph. -/
theorem quartic_mem_closer_lt (hconn : G.Connected) {a b w : V}
    (hlt : G.dist w a < G.dist w b) : w ∈ G.closerSet a b := hconn.mem_closerSet_iff.mpr hlt

/-- Distinct non-adjacent vertices on a connected graph are at distance at least `2`. -/
theorem quartic_dist_gt_one_of_not_adj (hconn : G.Connected) {a b : V} (hne : a ≠ b)
    (hnadj : ¬ G.Adj a b) : 2 ≤ G.dist a b := by
  by_contra hlt2; interval_cases hd : G.dist a b
  exacts [hne (hconn.dist_eq_zero_iff.mp hd), hnadj (dist_eq_one_iff_adj.mp hd)]

/-- Distance across two consecutive edges is at most `2`. -/
theorem quartic_dist_le_two_of_adj (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 := by
  have h := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at h; omega

/-- Triangle-inequality bounds on distances from adjacent vertices `a ~ b` to any `c`. -/
theorem quartic_dist_adj_bounds (hconn : G.Connected) {a b : V} (hab : G.Adj a b) (c : V) :
    G.dist a c ≤ G.dist b c + 1 ∧ G.dist b c ≤ G.dist a c + 1 := by
  have h1 := hconn.dist_triangle (u := a) (v := b) (w := c)
  have h2 := hconn.dist_triangle (u := b) (v := a) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab] at h1; rw [dist_eq_one_iff_adj.mpr hab.symm] at h2; omega

/-- Predecessor along a shortest path when `G.dist a b = n + 1`. -/
theorem quartic_exists_pred_dist (hconn : G.Connected) {a b : V} {n : ℕ}
    (hd : G.dist a b = n + 1) : ∃ p : V, G.Adj a p ∧ G.dist p b = n := by
  obtain ⟨y, hy, hy0, hyb⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  exact ⟨y 1, hy0 ▸ hy.adj (by omega), by rw [← hyb, hy.dist_eq (by omega) le_rfl]; omega⟩

/-- Common neighbor of two vertices at distance `2`. -/
theorem quartic_exists_common_neighbor_of_dist_two (hconn : G.Connected) {a b : V}
    (hd : G.dist a b = 2) : ∃ c : V, G.Adj a c ∧ G.Adj c b := by
  obtain ⟨y, hy, hy0, hy2⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  exact ⟨y 1, hy0 ▸ hy.adj (by omega), hy2 ▸ hy.adj (by omega)⟩

/-- Closure principle for `G.closerSet a b` under neighbor steps inside `G.closerSet a b`. -/
theorem quartic_closerSet_subset_of_closed (hconn : G.Connected) {a b : V} {S : Set V}
    (ha : a ∈ S) (hclosed : ∀ s ∈ S, G.neighborSet s ∩ G.closerSet a b ⊆ S) :
    G.closerSet a b ⊆ S := fun t ht ↦ by
  obtain ⟨y, hy, hy0, hyt⟩ :=
    exists_isGeodesicOfLength_of_dist_eq hconn (rfl : G.dist a t = G.dist a t)
  have hmem : ∀ k ≤ G.dist a t, y k ∈ S := fun k hk ↦ by
    induction k with
    | zero => simpa [hy0] using ha
    | succ k ih =>
      have h0k : G.dist a (y (k + 1)) = k + 1 := by
        simpa [hy0] using hy.dist_eq (Nat.zero_le (k + 1)) hk
      have hkt : G.dist (y (k + 1)) t = G.dist a t - (k + 1) := by
        simpa [hyt] using hy.dist_eq hk le_rfl
      exact hclosed _ (ih (by omega))
        ⟨hy.adj hk, mem_closerSet_of_shortest_path hconn ht (by omega)⟩
  simpa [hyt] using hmem (G.dist a t) le_rfl

/-- Equality `G.closerSet a b = S` from inclusion and lower bound `γ ≤ S.ncard`. -/
theorem quartic_closerSet_eq_of_subset [Finite V] {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : S ⊆ G.closerSet a b) (hcard : γ ≤ S.ncard) : G.closerSet a b = S :=
  (Set.eq_of_subset_of_ncard_le hsub ((hndb.ncard_closerSet_eq hab).symm ▸ hcard)
    (Set.toFinite _)).symm

/-- Contradiction from a subset `S ⊆ G.closerSet a b` with `γ < S.ncard`. -/
theorem quartic_false_of_subset_closerSet [Finite V] {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : S ⊆ G.closerSet a b) (hgt : γ < S.ncard) : False := by
  have := Set.ncard_le_ncard hsub (Set.toFinite _); rw [hndb.ncard_closerSet_eq hab] at this; omega

/-- Contradiction from `G.closerSet a b ⊆ S` with `S.ncard < γ`. -/
theorem quartic_false_of_closerSet_subset [Finite V] {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : G.closerSet a b ⊆ S) (hlt : S.ncard < γ) : False := by
  have := Set.ncard_le_ncard hsub (Set.toFinite _); rw [hndb.ncard_closerSet_eq hab] at this; omega

/-- Cardinality of `G.neighborSet v` in a `4`-regular graph. -/
theorem quartic_ncard_nb_four [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (v : V) : (G.neighborSet v).ncard = 4 := by
  rw [G.ncard_neighborSet, hreg v]

/-- If `G.neighborSet v ⊆ {a, b, c} ∪ R` in a `4`-regular graph, then `0 < R.ncard`. -/
theorem quartic_pos_of_nb_subset_triple [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (v : V) {a b c : V} (R : Set V)
    (hsub : G.neighborSet v ⊆ {a, b, c} ∪ R) : 0 < R.ncard := by
  have h3 : ({a, b, c} : Set V).ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
    (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [quartic_ncard_nb_four hreg] at this; omega

/-- If `G.neighborSet v ⊆ {a, b} ∪ R` in a `4`-regular graph and `R.ncard ≤ 1`, contradiction. -/
theorem quartic_false_of_nb_subset_pair [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (v a b : V) (R : Set V)
    (hsub : G.neighborSet v ⊆ {a, b} ∪ R) (hR : R.ncard ≤ 1) : False := by
  have h2 : ({a, b} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [quartic_ncard_nb_four hreg] at this; omega

/-- Cardinality of a `3`-element set of pairwise distinct elements. -/
theorem quartic_ncard_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set V).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- Cardinality of a `4`-element set of pairwise distinct elements. -/
theorem quartic_ncard_quad {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]), quartic_ncard_triple hbc hbd hcd]

/-- Cardinality of a `5`-element set of pairwise distinct elements. -/
theorem quartic_ncard_five {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Set V).ncard = 5 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had, hae]),
    quartic_ncard_quad hbc hbd hbe hcd hce hde]

/-- Cardinality of a `5`-element set residing in pairwise distinct distance layers. -/
theorem quartic_ncard_five_layers {u v a b c d e : V} {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ i₅ j₅ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hc : c ∈ distLayer G u v i₃ j₃) (hd : d ∈ distLayer G u v i₄ j₄)
    (he : e ∈ distLayer G u v i₅ j₅)
    (hp : ([(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄), (i₅, j₅)] : List (ℤ × ℤ)).Nodup := by
      decide) : ({a, b, c, d, e} : Set V).ncard = 5 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hp
  exact quartic_ncard_five (quartic_ne_of_layer ha hb hp.1.1) (quartic_ne_of_layer ha hc hp.1.2.1)
    (quartic_ne_of_layer ha hd hp.1.2.2.1) (quartic_ne_of_layer ha he hp.1.2.2.2)
    (quartic_ne_of_layer hb hc hp.2.1.1) (quartic_ne_of_layer hb hd hp.2.1.2.1)
    (quartic_ne_of_layer hb he hp.2.1.2.2) (quartic_ne_of_layer hc hd hp.2.2.1.1)
    (quartic_ne_of_layer hc he hp.2.2.1.2) (quartic_ne_of_layer hd he hp.2.2.2)

/-- Explicit `4`-element neighbor set in a `4`-regular graph. -/
theorem quartic_nb_eq_quad [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a b c d : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    G.neighborSet v = {a, b, c, d} :=
  (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl | rfl | rfl) <;> assumption)
    (by rw [quartic_ncard_nb_four hreg, quartic_ncard_quad hab hac had hbc hbd hcd])
    (Set.toFinite _)).symm

/-- Distinct indices along a geodesic yield distinct vertices. -/
theorem quartic_geodesic_ne {d : ℕ} {x : ℕ → V} (hx : IsGeodesicOfLength G d x) (i j : ℕ)
    (hi : i ≤ d := by omega) (hj : j ≤ d := by omega) (hij : i ≠ j := by decide) :
    x i ≠ x j := fun h ↦ hij ((hx.injOn hi hj).mp h)

/-- Along an edge `u ~ v`, `u ∈ distLayer G u v 0 1`. -/
theorem quartic_mem_distLayer_zero_one (hconn : G.Connected) {u v : V} (huv : G.Adj u v) :
    u ∈ distLayer G u v 0 1 := by rw [distLayer_zero_one hconn huv]; exact Set.mem_singleton u

/-- Along an edge `u ~ v`, `v ∈ distLayer G u v 1 0`. -/
theorem quartic_mem_distLayer_one_zero (hconn : G.Connected) {u v : V} (huv : G.Adj u v) :
    v ∈ distLayer G u v 1 0 := by rw [distLayer_one_zero hconn huv]; exact Set.mem_singleton v

end Helpers

/-! ### 1. Diameter Four Obstruction (Lemma 6.1 and Proposition 6.2) -/

section DiamFour
section DiamFourSetup

variable {V : Type*} {G : SimpleGraph V}

private lemma diam4_base_layers (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) : x 0 ∈ distLayer G (x 1) (x 0) 1 0 ∧
      x 1 ∈ distLayer G (x 1) (x 0) 0 1 ∧ x 2 ∈ distLayer G (x 1) (x 0) 1 2 ∧
      x 3 ∈ distLayer G (x 1) (x 0) 2 3 ∧ x 4 ∈ distLayer G (x 1) (x 0) 3 4 :=
  ⟨quartic_mem_distLayer_one_zero hconn (hx.adj (by decide : 0 < 4)).symm,
    quartic_mem_distLayer_zero_one hconn (hx.adj (by decide : 0 < 4)).symm,
    by simpa using hx.mem_distLayer_one_zero (i := 2) (by decide) (by decide),
    by simpa using hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide),
    by simpa using hx.mem_distLayer_one_zero (i := 4) (by decide) (by decide)⟩

private lemma diam4_closer_x34_pred {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) :
    {x 3, x 2, x 1, x 0} ⊆ G.closerSet (x 3) (x 4) := by
  rintro q (rfl | rfl | rfl | rfl) <;> exact hx.mem_closerSet_pred_diam (by decide) (by omega)

private lemma diam4_w_closer_x34 (hconn : G.Connected) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    {w : V} (hw2 : w ∈ G.neighborSet (x 2)) (hw11 : w ∈ distLayer G (x 1) (x 0) 1 1) :
    w ∈ G.closerSet (x 3) (x 4) := by
  have hw0 : G.dist w (x 0) = 1 := by have := mem_distLayer.mp hw11; omega
  have := quartic_dist_le_two_of_adj hconn hw2.symm (by simpa using hx.adj (by decide : 2 < 4))
  have ht := hconn.dist_triangle (u := x 0) (v := w) (w := x 4)
  rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := w), hw0] at ht
  exact quartic_mem_closer_lt hconn (by omega)

private lemma diam4_closer_ax1_four (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) {a z : V} (ha1 : G.Adj a (x 1)) (ha3 : G.Adj a (x 3))
    (hz3 : G.Adj (x 3) z) (hz33 : z ∈ distLayer G (x 1) (x 0) 3 3) :
    {a, x 3, x 4, z} ⊆ G.closerSet a (x 1) := by
  obtain ⟨-, -, -, hx3L, hx4L⟩ := diam4_base_layers hconn hx
  have h3 := mem_distLayer.mp hx3L; have h4 := mem_distLayer.mp hx4L
  have hz := mem_distLayer.mp hz33; have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide : 3 < 4)
  have := quartic_dist_le_two_of_adj hconn h34.symm ha3.symm
  have := quartic_dist_le_two_of_adj hconn hz3.symm ha3.symm
  rintro q (rfl | rfl | rfl | hqz)
  exacts [self_mem_closerSet_of_ne ha1.ne,
    quartic_mem_closer_lt hconn (by rw [dist_eq_one_iff_adj.mpr ha3.symm]; omega),
    quartic_mem_closer_lt hconn (by omega),
    by rw [Set.mem_singleton_iff.mp hqz]; exact quartic_mem_closer_lt hconn (by omega)]

private lemma diam4_mid_dist (hconn : G.Connected) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    {a b : V} (ha : G.dist a (x 0) = 2 ∧ G.dist a (x 1) ≤ 2) (hab : G.Adj a b)
    (hb4 : G.Adj b (x 4)) : G.dist b (x 0) = 3 ∧ (G.dist b (x 1) = 2 ∨ G.dist b (x 1) = 3) := by
  have := quartic_dist_adj_bounds hconn hab.symm (x 1)
  have := quartic_dist_adj_bounds hconn hb4 (x 1)
  have := quartic_dist_adj_bounds hconn hab.symm (x 0)
  have := quartic_dist_adj_bounds hconn hb4 (x 0)
  have h40 : G.dist (x 4) (x 0) = 4 := by rw [G.dist_comm, hx.dist_endpoints]
  have h41 : G.dist (x 4) (x 1) = 3 := by
    rw [G.dist_comm, hx.dist_eq (i := 1) (j := 4) (by decide) (by decide)]
  omega

variable [Finite V]

private lemma diam4_closer_four_nb_false (hndb : G.IsNicelyDistanceBalancedWith 5)
    {a b c₁ c₂ c₃ : V} (hab : G.Adj a b) (hnb : G.neighborSet a = {c₁, c₂, b, c₃})
    (hc₁ : G.dist c₁ b ≤ G.dist c₁ a) (hc₂ : G.dist c₂ b ≤ G.dist c₂ a)
    (hc₃ : G.dist c₃ b ≤ G.dist c₃ a) : False := by
  refine quartic_false_of_closerSet_subset hndb hab (S := {a}) (fun q hq ↦ ?_)
    (by rw [Set.ncard_singleton]; decide)
  rw [closerSet_eq_singleton_of_neighborSet_disjoint hndb.connected hab.ne (by
    ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hqn hcl; rw [hnb] at hqn; rw [hndb.connected.mem_closerSet_iff] at hcl
    rcases hqn with rfl | rfl | rfl | rfl <;> first | (simp at hcl) | omega)] at hq; exact hq

private lemma diam4_mem_layer_sub (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    (i : ℕ) (hi1 : 1 ≤ i := by decide) (hi4 : i ≤ 4 := by decide) {z : V}
    (hz : z ∈ distLayer G (x 1) (x 0) ((i : ℤ) - 1) (i : ℤ)) :
    z = x i ∨ z = geodesicExtraVert G 4 x := by
  by_cases hiℓ : i = geodesicExtraLevel G 4 x
  · rw [hiℓ, distLayer_geodesicExtraLevel hndb hdiam hx] at hz
    rcases hz with rfl | rfl <;> [exact .inr rfl; exact .inl (by rw [hiℓ])]
  · rw [distLayer_ne_geodesicExtraLevel hndb hdiam hx hi1 hi4 hiℓ] at hz; exact .inl hz

private lemma diam4_x3_nb_subset (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) :
    G.neighborSet (x 3) ⊆ {x 2, x 4, geodesicExtraVert G 4 x} ∪
      (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3) := fun q hq ↦ by
  have hx3L : x 3 ∈ distLayer G (x 1) (x 0) ((3 : ℤ) - 1) 3 := by
    simpa using hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide)
  have hnb := lemma_2_1_iii hndb.connected (hx.adj (by decide : 0 < 4)).symm (i := 3) hx3L hq
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
  rcases hnb with ((((h | h) | h) | h) | h) | h
  · rcases diam4_mem_layer_sub hdiam hndb hx 2 (hz := h) with rfl | rfl <;> simp
  · exact absurd hq (prop_3_1_i_not_adj hndb hdiam hx (by decide) (by decide) (.inr h))
  · rcases diam4_mem_layer_sub hdiam hndb hx 3 (hz := h) with rfl | rfl
    exacts [absurd hq (G.loopless.irrefl _), by simp]
  · exact absurd hq (prop_3_1_i_not_adj hndb hdiam hx (by decide) (by decide) (.inl h))
  · exact .inr ⟨hq, h⟩
  · rcases diam4_mem_layer_sub hdiam hndb hx 4 (hz := h) with rfl | rfl <;> simp

private lemma diam4_layer12_nb_cases (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    {a : V} (haL : a ∈ distLayer G (x 1) (x 0) 1 2) {q : V} (hq : q ∈ G.neighborSet a) :
    q = x 1 ∨ q = x 3 ∨ (q ≠ a ∧ (q = x 2 ∨ q = geodesicExtraVert G 4 x)) ∨
      q ∈ distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1 ∨
      q ∈ distLayer G (x 1) (x 0) 2 2 := by
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 4)).symm
  have hnb := lemma_2_1_iii hndb.connected h10 (i := 2) haL hq
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
  have hne : q ≠ a := fun heq ↦ G.loopless.irrefl a (heq ▸ hq)
  rcases hnb with ((((h | h) | h) | h) | h) | h
  · rw [distLayer_zero_one hndb.connected h10, Set.mem_singleton_iff] at h; exact .inl h
  · exact .inr (.inr (.inr (.inl (.inl h))))
  · exact .inr (.inr (.inl ⟨hne, diam4_mem_layer_sub hdiam hndb hx 2 (hz := h)⟩))
  · exact .inr (.inr (.inr (.inl (.inr h))))
  · exact .inr (.inr (.inr (.inr h)))
  · rcases diam4_mem_layer_sub hdiam hndb hx 3 (hz := h) with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr (.inl ⟨hne, .inr rfl⟩))]

end DiamFourSetup

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma diam4_x3_adj_u_and_z (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    (h33_le1 : (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard ≤ 1) :
    ∃ z : V, G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 = {z} ∧
      G.Adj (x 3) (geodesicExtraVert G 4 x) := by
  have := quartic_pos_of_nb_subset_triple hreg (x 3) _ (diam4_x3_nb_subset hdiam hndb hx)
  obtain ⟨z, hz33⟩ := Set.ncard_eq_one.mp (by omega :
    (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard = 1)
  refine ⟨z, hz33, ?_⟩; by_contra hnu
  refine quartic_false_of_nb_subset_pair hreg (x 3) (x 2) (x 4) {z} (fun q hq ↦ ?_)
    (by rw [Set.ncard_singleton])
  rcases diam4_x3_nb_subset hdiam hndb hx hq with (rfl | rfl | rfl) | hq33
  exacts [.inl (.inl rfl), .inl (.inr rfl), absurd hq hnu, .inr (by simpa [hz33] using hq33)]

private lemma diam4_ell_ne_four (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    (hℓ4 : geodesicExtraLevel G 4 x = 4) : False := by
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 4)
  obtain ⟨z, hz3, hz33⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (quartic_pos_of_nb_subset_triple hreg (x 3) _ (diam4_x3_nb_subset hdiam hndb hx))
  obtain ⟨-, -, hx2L, hx3L, hx4L⟩ := diam4_base_layers hndb.connected hx
  have huL : geodesicExtraVert G 4 x ∈ distLayer G (x 1) (x 0) 3 4 := by
    simpa [hℓ4] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hW21 : G.closerSet (x 2) (x 1) = {x 2, x 3, x 4, geodesicExtraVert G 4 x, z} := by
    refine quartic_closerSet_eq_of_subset hndb h12.symm ?_ (quartic_ncard_five
      (quartic_geodesic_ne hx 2 3) (quartic_geodesic_ne hx 2 4) (quartic_ne_of_layer hx2L huL)
      (quartic_ne_of_layer hx2L hz33) (quartic_geodesic_ne hx 3 4) (quartic_ne_of_layer hx3L huL)
      (quartic_ne_of_layer hx3L hz33) (geodesicExtraVert_ne_x hndb hdiam hx le_rfl).symm
      (quartic_ne_of_layer hx4L hz33) (quartic_ne_of_layer huL hz33)).symm.le
    rintro q (rfl | rfl | rfl | rfl | rfl) <;> first
      | exact hx.mem_closerSet_two_one (by omega) (by omega)
      | exact geodesicExtraVert_mem_closerSet_two_one_of_three_le hndb hdiam hx (by omega)
      | exact geodesicSetA_union_B_subset_closerSet_two_one hndb.connected (by decide) hx
          (.inl (mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz3, hz33⟩))
  have hnot_in : ∀ {q : V} {j : ℤ}, j = 1 ∨ j = 2 →
      q ∈ distLayer G (x 1) (x 0) 2 j → q ∈ G.neighborSet (x 2) → False := fun {q j} hj hqL hq ↦ by
    have hqW := geodesicSetA_union_B_subset_closerSet_two_one hndb.connected (by decide) hx (by
      rcases hj with rfl | rfl; exacts [.inr (mem_geodesicSetB.mpr (.inl ⟨hq, hqL⟩)),
        .inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hq, hqL⟩)])
    rw [hW21] at hqW; rcases hqW with rfl | rfl | rfl | rfl | rfl
    exacts [quartic_false_of_layer hqL hx2L (by simp),
      quartic_false_of_layer hqL hx3L (by rcases hj with rfl | rfl <;> decide),
      quartic_false_of_layer hqL hx4L (by simp), quartic_false_of_layer hqL huL (by simp),
      quartic_false_of_layer hqL hz33 (by simp)]
  refine quartic_false_of_nb_subset_pair hreg (x 2) (x 1) (x 3)
    (G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1))
    (fun q hq ↦ ?_) (prop_3_1_ii hndb hdiam (by decide) hx)
  rcases diam4_layer12_nb_cases hdiam hndb hx hx2L hq with
    rfl | rfl | ⟨hne, rfl | rfl⟩ | (h11 | h21) | h22
  exacts [.inl (.inl rfl), .inl (.inr rfl), absurd rfl hne,
    by have := quartic_dist_le_two_of_adj hndb.connected hq.symm h12.symm
       have := mem_distLayer.mp huL; omega,
    .inr ⟨hq, .inl h11⟩, absurd hq (hnot_in (.inl rfl) h21), absurd hq (hnot_in (.inr rfl) h22)]

private lemma diam4_ell_ne_three (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    (hℓ3 : geodesicExtraLevel G 4 x = 3) : False := by
  let u := geodesicExtraVert G 4 x
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 4)).symm
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide : 2 < 4)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide : 3 < 4)
  have hu2 : G.Adj u (x 2) := by
    simpa [u, show geodesicExtraLevel G 4 x - 1 = 2 by omega] using
      adj_geodesicExtraVert_pred_level hndb hdiam hx
  obtain ⟨hx0L, hx1L, hx2L, hx3L, hx4L⟩ := diam4_base_layers hndb.connected hx
  have huL : u ∈ distLayer G (x 1) (x 0) 2 3 := by
    simpa [u, hℓ3] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hu_ne3 := geodesicExtraVert_ne_x hndb hdiam hx (i := 3) (by decide)
  set S_ABu : Set V := geodesicSetA G 4 x ∪ geodesicSetB G 4 x ∪
    (G.neighborSet u ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2))
  have hp2 : S_ABu.ncard = 1 := by
    have h := prop_3_2_ii hndb hdiam hx (by omega); rw [hℓ3] at h; simpa [S_ABu, u] using h
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hp2
  have h33_le : (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard ≤ 1 := by
    have hsub : G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 ⊆ S_ABu := fun q ⟨hq1, hq2⟩ ↦
      .inl (.inl (mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq1, hq2⟩))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hp2
  obtain ⟨z, hz33, hx3u⟩ := diam4_x3_adj_u_and_z hreg hdiam hndb hx h33_le
  have hz_mem : z ∈ G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 := hz33 ▸ Set.mem_singleton z
  have hz_eq_c : z = c := Set.mem_singleton_iff.mp (hc ▸ (.inl (.inl (mem_geodesicSetA.mpr
    ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz_mem.1, hz_mem.2⟩)) : z ∈ S_ABu))
  have hx3_nb : G.neighborSet (x 3) = {x 2, x 4, u, z} :=
    quartic_nb_eq_quad hreg h23.symm h34 hx3u hz_mem.1 (quartic_geodesic_ne hx 2 4)
      (quartic_ne_of_layer hx2L huL) (quartic_ne_of_layer hx2L hz_mem.2)
      (quartic_ne_of_layer hx4L huL) (quartic_ne_of_layer hx4L hz_mem.2)
      (quartic_ne_of_layer huL hz_mem.2)
  have hnot_AB : ∀ {q : V} {j : ℤ}, j = 1 ∨ j = 2 →
      q ∈ distLayer G (x 1) (x 0) 2 j → q ∈ G.neighborSet (x 2) → False := fun {q j} hj hqL hq ↦ by
    have hqAB : q ∈ S_ABu := by
      rcases hj with rfl | rfl; exacts [.inl (.inr (mem_geodesicSetB.mpr (.inl ⟨hq, hqL⟩))),
        .inl (.inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hq, hqL⟩))]
    exact quartic_false_of_layer ((Set.mem_singleton_iff.mp (hc ▸ hqAB)).trans hz_eq_c.symm ▸ hqL)
      hz_mem.2 (by rintro ⟨⟩)
  obtain ⟨w, hw2, hw11⟩ := (Set.ncard_pos (Set.toFinite _)).mp (quartic_pos_of_nb_subset_triple hreg
    (x 2) (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 1) fun q hq ↦ by
      rcases diam4_layer12_nb_cases hdiam hndb hx hx2L hq with
        rfl | rfl | ⟨hne, rfl | rfl⟩ | (h11 | h21) | h22
      exacts [.inl (.inl rfl), .inl (.inr (.inl rfl)), absurd rfl hne, .inl (.inr (.inr rfl)),
        .inr ⟨hq, h11⟩, absurd hq (hnot_AB (.inl rfl) h21), absurd hq (hnot_AB (.inr rfl) h22)])
  have hw0 : G.dist w (x 0) = 1 := by have := mem_distLayer.mp hw11; omega
  have hW34 : G.closerSet (x 3) (x 4) = {x 3, x 2, x 1, x 0, w} := by
    refine quartic_closerSet_eq_of_subset hndb h34 ?_
      (quartic_ncard_five_layers hx3L hx2L hx1L hx0L hw11).symm.le
    have hp := diam4_closer_x34_pred hx; rintro q (rfl | rfl | rfl | rfl | hqw)
    exacts [hp (by simp), hp (by simp), hp (by simp), hp (by simp),
      hqw ▸ diam4_w_closer_x34 hndb.connected hx hw2 hw11]
  have hux4 : G.Adj u (x 4) := by
    by_contra hnu; have := quartic_dist_gt_one_of_not_adj hndb.connected
      (show u ≠ x 4 from geodesicExtraVert_ne_x hndb hdiam hx le_rfl) hnu
    have hcl : u ∈ G.closerSet (x 3) (x 4) :=
      quartic_mem_closer_lt hndb.connected (by rw [dist_eq_one_iff_adj.mpr hx3u.symm]; omega)
    rw [hW34] at hcl; rcases hcl with h | h | h | h | h
    exacts [hu_ne3 h, quartic_false_of_layer (h ▸ huL) hx2L, quartic_false_of_layer (h ▸ huL) hx1L,
      quartic_false_of_layer (h ▸ huL) hx0L, quartic_false_of_layer (h ▸ huL) hw11]
  have hWu4 : G.closerSet u (x 4) = {u, x 2, x 1, x 0, w} := by
    refine quartic_closerSet_eq_of_subset hndb hux4 ?_
      (quartic_ncard_five_layers huL hx2L hx1L hx0L hw11).symm.le
    have := mem_distLayer.mp huL; have := dist_eq_one_iff_adj.mpr hu2.symm
    have := quartic_dist_le_two_of_adj hndb.connected hw2.symm hu2.symm
    have ht := hndb.connected.dist_triangle (u := x 0) (v := w) (w := x 4)
    rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := w), hw0] at ht
    have := hx.dist_eq (i := 2) (j := 4) (by omega) le_rfl
    have := hx.dist_eq (i := 1) (j := 4) (by omega) le_rfl; have := hx.dist_endpoints
    rintro q (rfl | rfl | rfl | rfl | hqw)
    exacts [self_mem_closerSet_of_ne hux4.ne, quartic_mem_closer_lt hndb.connected (by omega),
      quartic_mem_closer_lt hndb.connected (by rw [G.dist_comm (u := x 1)]; omega),
      quartic_mem_closer_lt hndb.connected (by rw [G.dist_comm (u := x 0)]; omega),
      by rw [Set.mem_singleton_iff.mp hqw]; exact quartic_mem_closer_lt hndb.connected (by omega)]
  have hu_sub : G.neighborSet u ⊆ {x 2, x 3, x 4} ∪
      (G.neighborSet u ∩ distLayer G (x 1) (x 0) 3 3) := fun q hq ↦ by
    have hnb := lemma_2_1_iii hndb.connected h10 (i := 3) huL hq
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
    have hnot : q ∈ distLayer G (x 1) (x 0) 2 2 ∪ distLayer G (x 1) (x 0) 3 2 → False := fun hL ↦ by
      have hqd : G.dist q (x 0) = 2 ∧ (G.dist q (x 1) = 2 ∨ G.dist q (x 1) = 3) := by
        rcases hL with h | h <;> { have := mem_distLayer.mp h; omega }
      have := hndb.connected.dist_triangle (u := x 0) (v := q) (w := x 4)
      rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := q)] at this
      have hq_cl : q ∈ G.closerSet u (x 4) :=
        quartic_mem_closer_lt hndb.connected (by rw [dist_eq_one_iff_adj.mpr hq.symm]; omega)
      have := mem_distLayer.mp huL; have := mem_distLayer.mp hx2L
      have := mem_distLayer.mp hx1L; have := mem_distLayer.mp hx0L; have := mem_distLayer.mp hw11
      rw [hWu4] at hq_cl; rcases hq_cl with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hnb with ((((h | h) | h) | h) | h) | h
    · rcases diam4_mem_layer_sub hdiam hndb hx 2 (hz := h) with rfl | rfl <;>
        [simp; exact (quartic_false_of_layer h huL).elim]
    · exact (hnot (.inl h)).elim
    · rcases diam4_mem_layer_sub hdiam hndb hx 3 (hz := h) with rfl | rfl <;>
        [simp; exact absurd hq (G.loopless.irrefl _)]
    · exact (hnot (.inr h)).elim
    · exact .inr ⟨hq, h⟩
    · rcases diam4_mem_layer_sub hdiam hndb hx 4 (hz := h) with rfl | rfl <;>
        [simp; exact (quartic_false_of_layer h huL).elim]
  obtain ⟨z', hz'u, hz'33⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (quartic_pos_of_nb_subset_triple hreg u _ hu_sub)
  have hz'_in : z' ∈ S_ABu := .inr ⟨hz'u, .inl hz'33⟩
  have huz : G.Adj u z := ((Set.mem_singleton_iff.mp (hc ▸ hz'_in)).trans hz_eq_c.symm) ▸ hz'u
  exact diam4_closer_four_nb_false hndb hx3u hx3_nb
    (by rw [dist_eq_one_iff_adj.mpr h23, dist_eq_one_iff_adj.mpr hu2.symm])
    (by rw [dist_eq_one_iff_adj.mpr h34.symm, dist_eq_one_iff_adj.mpr hux4.symm])
    (by rw [dist_eq_one_iff_adj.mpr hz_mem.1.symm, dist_eq_one_iff_adj.mpr huz.symm])

private lemma diam4_h33_ne_two (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    (hℓ2 : geodesicExtraLevel G 4 x = 2) :
    (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard ≠ 2 := by
  intro h33_2; let u := geodesicExtraVert G 4 x
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide : 2 < 4)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide : 3 < 4)
  obtain ⟨hx0L, hx1L, hx2L, hx3L, hx4L⟩ := diam4_base_layers hndb.connected hx
  have huL : u ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa [u, hℓ2] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hu_ne4 := geodesicExtraVert_ne_x hndb hdiam hx (i := 4) (by decide)
  have hx3_nadj_u : ¬ G.Adj (x 3) u := fun h3u ↦ by
    have hdisj : Disjoint ({x 2, x 4, u} : Set V)
        (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3) := Set.disjoint_left.mpr fun q h1 h2 ↦
      by rcases h1 with rfl | rfl | rfl; exacts [quartic_false_of_layer hx2L h2.2,
        quartic_false_of_layer hx4L h2.2, quartic_false_of_layer huL h2.2]
    have hsub : {x 2, x 4, u} ∪
        (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3) ⊆ G.neighborSet (x 3) := by
      rintro q ((rfl | rfl | rfl) | ⟨hq, _⟩); exacts [h23.symm, h34, h3u, hq]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj, quartic_ncard_triple (quartic_geodesic_ne hx 2 4)
      (geodesicExtraVert_ne_x hndb hdiam hx (i := 2) (by decide)).symm
      (quartic_ne_of_layer hx4L huL), h33_2, quartic_ncard_nb_four hreg] at this; omega
  have hAB_sub : geodesicSetA G 4 x ∪ geodesicSetB G 4 x ⊆
      G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 := by
    have hsub : G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 ⊆
        geodesicSetA G 4 x ∪ geodesicSetB G 4 x := fun q hq ↦ .inl (mem_geodesicSetA.mpr
      ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq.1, hq.2⟩)
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [h33_2]; exact prop_3_2_i hndb hdiam hx) (Set.toFinite _)).superset
  have hx2_sub' : G.neighborSet (x 2) ⊆
      {x 1, x 3, u} ∪ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 1) := fun q hq ↦ by
    rcases diam4_layer12_nb_cases hdiam hndb hx hx2L hq with
      rfl | rfl | ⟨hne, rfl | rfl⟩ | (h11 | h21) | h22
    exacts [.inl (.inl rfl), .inl (.inr (.inl rfl)), absurd rfl hne, .inl (.inr (.inr rfl)),
      .inr ⟨hq, h11⟩,
      (quartic_false_of_layer h21 (hAB_sub (.inr (mem_geodesicSetB.mpr (.inl ⟨hq, h21⟩)))).2).elim,
      (quartic_false_of_layer h22 (hAB_sub (.inl (mem_geodesicSetA.mpr
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hq, h22⟩))).2).elim]
  obtain ⟨w, hw2, hw11⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (quartic_pos_of_nb_subset_triple hreg (x 2) _ hx2_sub')
  have hu2 : G.Adj u (x 2) := by
    by_contra hnu; refine quartic_false_of_nb_subset_pair hreg (x 2) (x 1) (x 3)
      (G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1))
      (fun q hq ↦ ?_) (prop_3_1_ii hndb hdiam (by decide) hx)
    rcases hx2_sub' hq with (rfl | rfl | rfl) | ⟨hq1, hq2⟩
    exacts [.inl (.inl rfl), .inl (.inr rfl), absurd hq.symm hnu, .inr ⟨hq1, .inl hq2⟩]
  have hu_x4_3 : 3 ≤ G.dist u (x 4) := by
    by_contra hlt3; interval_cases hd : G.dist u (x 4)
    · exact hu_ne4 (hndb.connected.dist_eq_zero_iff.mp hd)
    · have ht := hndb.connected.dist_triangle (u := x 0) (v := u) (w := x 4)
      rw [hx.dist_endpoints, G.dist_comm (u := x 0), geodesicExtraVert_dist_zero] at ht; omega
    · obtain ⟨v, huv, hv4⟩ := quartic_exists_common_neighbor_of_dist_two hndb.connected hd
      have := mem_distLayer.mp huL; have := quartic_dist_adj_bounds hndb.connected huv (x 1)
      obtain ⟨hv0, hv1⟩ := diam4_mid_dist hndb.connected hx (by omega) huv hv4
      have hv23 : v ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
      rcases diam4_mem_layer_sub hdiam hndb hx 3 (hz := hv23) with rfl | rfl
      exacts [hx3_nadj_u huv.symm, G.loopless.irrefl _ huv]
  have h6_sub : {u, x 3, x 2, x 1, x 0, w} ⊆ G.closerSet (x 3) (x 4) := by
    have hp := diam4_closer_x34_pred hx; rintro q (rfl | rfl | rfl | rfl | rfl | hqw)
    · exact quartic_mem_closer_lt hndb.connected
        (by have := quartic_dist_le_two_of_adj hndb.connected hu2 h23; omega)
    exacts [hp (by simp), hp (by simp), hp (by simp), hp (by simp),
      hqw ▸ diam4_w_closer_x34 hndb.connected hx hw2 hw11]
  have h6_card : ({u, x 3, x 2, x 1, x 0, w} : Set V).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem (by simp [quartic_ne_of_layer huL hx3L,
        show u ≠ x 2 from geodesicExtraVert_ne_x hndb hdiam hx (i := 2) (by decide),
        quartic_ne_of_layer huL hx1L, quartic_ne_of_layer huL hx0L,
        quartic_ne_of_layer huL hw11]),
      quartic_ncard_five_layers hx3L hx2L hx1L hx0L hw11]
  exact quartic_false_of_subset_closerSet hndb h34 h6_sub (by omega)

private lemma diam4_struct (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) :
    geodesicExtraLevel G 4 x = 2 ∧ G.Adj (geodesicExtraVert G 4 x) (x 2) ∧
      G.Adj (geodesicExtraVert G 4 x) (x 3) ∧
      G.closerSet (x 3) (x 4) = {x 3, x 2, x 1, x 0, geodesicExtraVert G 4 x} ∧
      (∃ z : V, z ∈ distLayer G (x 1) (x 0) 3 3 ∧ G.Adj (x 3) z ∧ G.Adj (x 4) z) ∧
      (∃ v₁ : V, v₁ ∈ distLayer G (x 1) (x 0) 2 2 ∧ G.Adj (geodesicExtraVert G 4 x) v₁ ∧
        G.neighborSet (geodesicExtraVert G 4 x) = {x 1, x 3, x 2, v₁}) ∧
      (∃ v₂ : V, v₂ ∈ distLayer G (x 1) (x 0) 2 2 ∧ G.Adj (x 2) v₂ ∧
        G.neighborSet (x 2) = {x 1, x 3, geodesicExtraVert G 4 x, v₂}) := by
  have hℓ2 : geodesicExtraLevel G 4 x = 2 := by
    have := two_le_geodesicExtraLevel hndb hdiam hx
    have := geodesicExtraLevel_le_diam hndb hdiam (x := x)
    rcases (by omega : geodesicExtraLevel G 4 x = 2 ∨ geodesicExtraLevel G 4 x = 3 ∨
        geodesicExtraLevel G 4 x = 4) with h | h | h
    exacts [h, absurd h (diam4_ell_ne_three hreg hdiam hndb hx),
      absurd h (diam4_ell_ne_four hreg hdiam hndb hx)]
  let u := geodesicExtraVert G 4 x
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 4)).symm
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 4)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide : 2 < 4)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide : 3 < 4)
  have hu1 : G.Adj u (x 1) := by simpa [hℓ2] using adj_geodesicExtraVert_pred_level hndb hdiam hx
  obtain ⟨hx0L, hx1L, hx2L, hx3L, hx4L⟩ := diam4_base_layers hndb.connected hx
  have huL : u ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa [hℓ2] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have h33_le2 : (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard ≤ 2 := by
    have hsub : G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 ⊆
        geodesicSetA G 4 x ∪ geodesicSetB G 4 x := fun q hq ↦ .inl (mem_geodesicSetA.mpr
      ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq.1, hq.2⟩)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (prop_3_2_i hndb hdiam hx)
  have h33_ne2 := diam4_h33_ne_two hreg hdiam hndb hx hℓ2
  obtain ⟨z, hz33, hx3u⟩ := diam4_x3_adj_u_and_z hreg hdiam hndb hx (by omega)
  have hz_mem : z ∈ G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3 := hz33 ▸ Set.mem_singleton z
  have hW34 : G.closerSet (x 3) (x 4) = {x 3, x 2, x 1, x 0, u} := by
    refine quartic_closerSet_eq_of_subset hndb h34 ?_ (quartic_ncard_five
      (quartic_geodesic_ne hx 3 2) (quartic_geodesic_ne hx 3 1) (quartic_geodesic_ne hx 3 0)
      (quartic_ne_of_layer hx3L huL) (quartic_geodesic_ne hx 2 1) (quartic_geodesic_ne hx 2 0)
      (geodesicExtraVert_ne_x hndb hdiam hx (i := 2) (by decide)).symm (quartic_geodesic_ne hx 1 0)
      (quartic_ne_of_layer hx1L huL) (quartic_ne_of_layer hx0L huL)).symm.le
    have hp := diam4_closer_x34_pred hx; rintro q (rfl | rfl | rfl | rfl | rfl)
    exacts [hp (by simp), hp (by simp), hp (by simp), hp (by simp),
      quartic_mem_closer_lt hndb.connected (by
        rw [dist_eq_one_iff_adj.mpr hx3u.symm]
        have ht := hndb.connected.dist_triangle (u := x 0) (v := u) (w := x 4)
        rw [hx.dist_endpoints, G.dist_comm (u := x 0), geodesicExtraVert_dist_zero] at ht; omega)]
  have hzx4 : G.Adj z (x 4) := by
    by_contra hnz
    have := quartic_dist_gt_one_of_not_adj hndb.connected (quartic_ne_of_layer hz_mem.2 hx4L) hnz
    have hcl : z ∈ G.closerSet (x 3) (x 4) :=
      quartic_mem_closer_lt hndb.connected (by rw [dist_eq_one_iff_adj.mpr hz_mem.1.symm]; omega)
    rw [hW34] at hcl; rcases hcl with rfl | rfl | rfl | rfl | rfl
    exacts [quartic_false_of_layer hz_mem.2 hx3L, quartic_false_of_layer hz_mem.2 hx2L,
      quartic_false_of_layer hz_mem.2 hx1L, quartic_false_of_layer hz_mem.2 hx0L,
      quartic_false_of_layer hz_mem.2 huL]
  have hnot11_21 : ∀ {a : V}, G.Adj a (x 3) →
      G.neighborSet a ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) = ∅ :=
    fun ha3 ↦ Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hqL⟩ ↦ by
      have hqd : G.dist q (x 0) = 1 ∧ (G.dist q (x 1) = 1 ∨ G.dist q (x 1) = 2) := by
        rcases hqL with h | h <;> { have := mem_distLayer.mp h; omega }
      have := hndb.connected.dist_triangle (u := x 0) (v := q) (w := x 4)
      rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := q)] at this
      have hq_cl : q ∈ G.closerSet (x 3) (x 4) := quartic_mem_closer_lt hndb.connected
        (by have := quartic_dist_le_two_of_adj hndb.connected hq.symm ha3; omega)
      have := mem_distLayer.mp hx3L; have := mem_distLayer.mp hx2L
      have := mem_distLayer.mp hx1L; have := mem_distLayer.mp hx0L; have := mem_distLayer.mp huL
      rw [hW34] at hq_cl; rcases hq_cl with rfl | rfl | rfl | rfl | rfl <;> omega
  have hnb_22 : ∀ {a a' : V}, (a = x 2 ∧ a' = u ∨ a = u ∧ a' = x 2) →
      ∃ v : V, v ∈ distLayer G (x 1) (x 0) 2 2 ∧ G.Adj a v ∧ G.Adj a a' ∧
        G.neighborSet a = {x 1, x 3, a', v} := fun {a a'} ha ↦ by
    have ⟨haL, ha'L, ha1, ha3⟩ : a ∈ distLayer G (x 1) (x 0) 1 2 ∧
        a' ∈ distLayer G (x 1) (x 0) 1 2 ∧ G.Adj a (x 1) ∧ G.Adj a (x 3) := by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hx2L, huL, h12.symm, h23⟩,
        ⟨huL, hx2L, hu1, hx3u.symm⟩]
    have ha_sub : G.neighborSet a ⊆
        {x 1, x 3, a'} ∪ (G.neighborSet a ∩ distLayer G (x 1) (x 0) 2 2) := fun q hq ↦ by
      rcases diam4_layer12_nb_cases hdiam hndb hx haL hq with rfl | rfl | ⟨hne, hq2u⟩ | h11 | h22
      exacts [.inl (.inl rfl), .inl (.inr (.inl rfl)),
        by rcases hq2u with rfl | rfl <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
             first | exact absurd rfl hne | exact .inl (.inr (.inr rfl)),
        absurd ⟨hq, h11⟩ (hnot11_21 ha3 ▸ Set.notMem_empty q), .inr ⟨hq, h22⟩]
    have h22_le1 : (G.neighborSet a ∩ distLayer G (x 1) (x 0) 2 2).ncard ≤ 1 := by
      have hdisj : Disjoint ({a, x 3, x 4, z} : Set V)
          (G.neighborSet a ∩ distLayer G (x 1) (x 0) 2 2) := Set.disjoint_left.mpr fun q h1 h2 ↦
        by rcases h1 with rfl | rfl | rfl | rfl; exacts [quartic_false_of_layer haL h2.2,
          quartic_false_of_layer hx3L h2.2, quartic_false_of_layer hx4L h2.2,
          quartic_false_of_layer hz_mem.2 h2.2]
      have h4 := quartic_ncard_quad (quartic_ne_of_layer haL hx3L) (quartic_ne_of_layer haL hx4L)
        (quartic_ne_of_layer haL hz_mem.2) (quartic_geodesic_ne hx 3 4)
        (quartic_ne_of_layer hx3L hz_mem.2) (quartic_ne_of_layer hx4L hz_mem.2)
      have ha22 : G.neighborSet a ∩ distLayer G (x 1) (x 0) 2 2 ⊆ G.closerSet a (x 1) :=
        fun q ⟨hq, hq22⟩ ↦ quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hq.symm]; have := mem_distLayer.mp hq22; omega)
      have hle := Set.ncard_le_ncard (Set.union_subset
        (diam4_closer_ax1_four hndb.connected hx ha1 ha3 hz_mem.1 hz_mem.2) ha22) (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj, h4, hndb.ncard_closerSet_eq ha1] at hle; omega
    have ha'_adj : G.Adj a a' := by
      by_contra hna'
      refine quartic_false_of_nb_subset_pair hreg a (x 1) (x 3) _ (fun q hq ↦ ?_) h22_le1
      rcases ha_sub hq with (rfl | rfl | rfl) | hq22
      exacts [.inl (.inl rfl), .inl (.inr rfl), absurd hq hna', .inr hq22]
    obtain ⟨v, hv, hv22⟩ :=
      (Set.ncard_pos (Set.toFinite _)).mp (quartic_pos_of_nb_subset_triple hreg a _ ha_sub)
    refine ⟨v, hv22, hv, ha'_adj, quartic_nb_eq_quad hreg ha1 ha3 ha'_adj hv
      (quartic_geodesic_ne hx 1 3) (quartic_ne_of_layer hx1L ha'L) (quartic_ne_of_layer hx1L hv22)
      (quartic_ne_of_layer hx3L ha'L) (quartic_ne_of_layer hx3L hv22)
      (quartic_ne_of_layer ha'L hv22)⟩
  obtain ⟨v₁, hv₁22, huv₁, hu2, hu_nb⟩ := hnb_22 (.inr ⟨rfl, rfl⟩)
  obtain ⟨v₂, hv₂22, hx2v₂, -, hx2_nb⟩ := hnb_22 (.inl ⟨rfl, rfl⟩)
  exact ⟨hℓ2, hu2, hx3u.symm, hW34, ⟨z, hz_mem.2, hz_mem.1, hzx4.symm⟩,
    ⟨v₁, hv₁22, huv₁, hu_nb⟩, ⟨v₂, hv₂22, hx2v₂, hx2_nb⟩⟩

/-- **Lemma 6.1 (``):** Along any diametral geodesic `x` of length `4`
in a finite `4`-regular nicely distance-balanced graph of diameter `4` and index `5`, we have
`geodesicExtraLevel G 4 x = 2`, `G.Adj (geodesicExtraVert G 4 x) (x 2)`, and
`G.Adj (geodesicExtraVert G 4 x) (x 3)`. -/
theorem lemma_6_1_ell_eq_two_and_adj (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) :
    geodesicExtraLevel G 4 x = 2 ∧
      G.Adj (geodesicExtraVert G 4 x) (x 2) ∧ G.Adj (geodesicExtraVert G 4 x) (x 3) := by
  obtain ⟨hℓ2, hu2, hu3, -⟩ := diam4_struct hreg hdiam hndb hx; exact ⟨hℓ2, hu2, hu3⟩

/-- **Proposition 6.2 (``):** A finite `4`-regular graph with diameter `d ≥ 3`
that is nicely distance-balanced with index `d + 1` cannot have diameter `4`. -/
theorem prop_6_2_diam_ne_four {d : ℕ} (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = d)
    (hd3 : 3 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : d ≠ 4 := by
  intro hd4; subst hd4
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  obtain ⟨hℓ2, hu2, hu3, hW34, ⟨z, hz33, hx3z, hx4z⟩, ⟨v₁, hv₁22, huv₁, hu_nb⟩,
    ⟨v₂, hv₂22, hx2v₂, hx2_nb⟩⟩ := diam4_struct hreg hdiam hndb hx
  let u := geodesicExtraVert G 4 x
  change G.Adj u (x 2) at hu2; change G.Adj u (x 3) at hu3; change G.Adj u v₁ at huv₁
  change G.neighborSet u = _ at hu_nb
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 4)).symm
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 4)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide : 2 < 4)
  have hu1 : G.Adj u (x 1) := by simpa [u, hℓ2] using adj_geodesicExtraVert_pred_level hndb hdiam hx
  obtain ⟨hx0L, hx1L, hx2L, hx3L, hx4L⟩ := diam4_base_layers hndb.connected hx
  have huL : u ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa [u, hℓ2] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hv_ne : v₁ ≠ v₂ := by
    rintro rfl; exact diam4_closer_four_nb_false hndb hu2 hu_nb
      (by rw [dist_eq_one_iff_adj.mpr hu1.symm, dist_eq_one_iff_adj.mpr h12])
      (by rw [dist_eq_one_iff_adj.mpr hu3.symm, dist_eq_one_iff_adj.mpr h23.symm])
      (by rw [dist_eq_one_iff_adj.mpr huv₁.symm, dist_eq_one_iff_adj.mpr hx2v₂.symm])
  have hv_dist4 : ∀ {a v : V}, G.Adj a (x 3) → G.Adj a v → v ∈ distLayer G (x 1) (x 0) 2 2 →
      G.dist v (x 4) = 2 := fun {a v} ha3 hav hv22 ↦ by
    have hv_not : v ∉ G.closerSet (x 3) (x 4) := fun h ↦ by
      rw [hW34] at h; rcases h with rfl | rfl | rfl | rfl | rfl
      exacts [quartic_false_of_layer hv22 hx3L, quartic_false_of_layer hv22 hx2L,
        quartic_false_of_layer hv22 hx1L, quartic_false_of_layer hv22 hx0L,
        quartic_false_of_layer hv22 huL]
    rw [hndb.connected.mem_closerSet_iff] at hv_not
    have := quartic_dist_le_two_of_adj hndb.connected hav.symm ha3
    have := hndb.connected.dist_triangle (u := x 0) (v := v) (w := x 4)
    have := mem_distLayer.mp hv22; rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := v)] at *
    omega
  have hv_common_z : ∀ {a v : V}, (a = u ∨ a = x 2) → G.Adj a (x 3) →
      G.Adj a v → v ∈ distLayer G (x 1) (x 0) 2 2 → G.Adj v z := fun {a v} ha ha3 hav hv22 ↦ by
    obtain ⟨z', hvz', hz'4⟩ := quartic_exists_common_neighbor_of_dist_two hndb.connected
      (hv_dist4 ha3 hav hv22)
    have := mem_distLayer.mp hv22
    obtain ⟨hz'0, hz'1⟩ := diam4_mid_dist hndb.connected hx (by omega) hvz' hz'4
    have hz'33 : z' ∈ distLayer G (x 1) (x 0) 3 3 := by
      rcases hz'1 with h2 | h3
      · exfalso; have hz'23 : z' ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
        rcases diam4_mem_layer_sub hdiam hndb hx 3 (hz := hz'23) with rfl | rfl
        · rcases diam4_x3_nb_subset hdiam hndb hx hvz'.symm with (rfl | rfl | rfl) | h33
          exacts [quartic_false_of_layer hv22 hx2L, quartic_false_of_layer hv22 hx4L,
            quartic_false_of_layer hv22 huL, quartic_false_of_layer hv22 h33.2]
        · exact quartic_false_of_layer huL hz'23
      · rw [mem_distLayer]; omega
    have ⟨ha1, haL⟩ : G.Adj a (x 1) ∧ a ∈ distLayer G (x 1) (x 0) 1 2 := by
      rcases ha with rfl | rfl; exacts [⟨hu1, huL⟩, ⟨h12.symm, hx2L⟩]
    have hWa : G.closerSet a (x 1) = {a, x 3, x 4, z, v} := by
      refine quartic_closerSet_eq_of_subset hndb ha1 ?_
        (quartic_ncard_five_layers haL hx3L hx4L hz33 hv22).symm.le
      have h4 := diam4_closer_ax1_four hndb.connected hx ha1 ha3 hx3z hz33
      rintro q (rfl | rfl | rfl | rfl | hqv)
      exacts [h4 (by simp), h4 (by simp), h4 (by simp), h4 (by simp),
        (Set.mem_singleton_iff.mp hqv) ▸ quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hav.symm]; omega)]
    have hz'_cl : z' ∈ G.closerSet a (x 1) := quartic_mem_closer_lt hndb.connected (by
      have := quartic_dist_le_two_of_adj hndb.connected hvz'.symm hav.symm
      have := mem_distLayer.mp hz'33; omega)
    rw [hWa] at hz'_cl; rcases hz'_cl with rfl | rfl | rfl | rfl | rfl
    exacts [(quartic_false_of_layer hz'33 haL).elim, (quartic_false_of_layer hz'33 hx3L).elim,
      (quartic_false_of_layer hz'33 hx4L).elim, hvz', (quartic_false_of_layer hz'33 hv22).elim]
  have hv₁z := hv_common_z (.inl rfl) hu3 huv₁ hv₁22
  have hv₂z := hv_common_z (.inr rfl) h23 hx2v₂ hv₂22
  have hex_w : ∀ {v : V}, v ∈ distLayer G (x 1) (x 0) 2 2 →
      ∃ w : V, G.Adj v w ∧ w ∈ distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1 :=
    fun {v} hv22 ↦ by
      obtain ⟨w, hvw, hw0⟩ := quartic_exists_pred_dist hndb.connected
        (by have := mem_distLayer.mp hv22; omega : G.dist v (x 0) = 2)
      have t1 := quartic_dist_adj_bounds hndb.connected h10 w
      have : G.dist w (x 1) ≠ 0 := fun h0 ↦ by
        have := dist_eq_one_iff_adj.mpr ((hndb.connected.dist_eq_zero_iff.mp h0) ▸ hvw)
        have := mem_distLayer.mp hv22; omega
      rw [G.dist_comm (u := x 0) (v := w), G.dist_comm (u := x 1) (v := w), hw0] at t1
      rcases (by omega : G.dist w (x 1) = 1 ∨ G.dist w (x 1) = 2) with h | h
      exacts [⟨w, hvw, .inl (by rw [mem_distLayer]; omega)⟩,
        ⟨w, hvw, .inr (by rw [mem_distLayer]; omega)⟩]
  obtain ⟨w₁, hv₁w₁, hw₁L⟩ := hex_w hv₁22; obtain ⟨w₂, hv₂w₂, hw₂L⟩ := hex_w hv₂22
  have hw_dist0 : ∀ {w : V}, w ∈ distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1 →
      G.dist w (x 0) = 1 :=
    fun h ↦ by rcases h with h1 | h1 <;> { have := mem_distLayer.mp h1; omega }
  have hw_eq : w₁ = w₂ := by
    by_contra hne
    have hcl_z4 : ∀ {w v : V}, G.Adj v w → G.Adj v z → w ∈ distLayer G (x 1) (x 0) 1 1 ∪
        distLayer G (x 1) (x 0) 2 1 → w ∈ G.closerSet z (x 4) := fun {w v} hvw hvz hwL ↦
      quartic_mem_closer_lt hndb.connected (by
        have := quartic_dist_le_two_of_adj hndb.connected hvw.symm hvz
        have ht := hndb.connected.dist_triangle (u := x 0) (v := w) (w := x 4)
        rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := w), hw_dist0 hwL] at ht; omega)
    have h6_sub : {z, v₁, v₂, w₁, w₂, x 0} ⊆ G.closerSet z (x 4) := by
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [self_mem_closerSet_of_ne hx4z.symm.ne,
        quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hv₁z, hv_dist4 hu3 huv₁ hv₁22]; decide),
        quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hv₂z, hv_dist4 h23 hx2v₂ hv₂22]; decide),
        hcl_z4 hv₁w₁ hv₁z hw₁L, hcl_z4 hv₂w₂ hv₂z hw₂L, quartic_mem_closer_lt hndb.connected (by
          have := mem_distLayer.mp hz33
          rw [G.dist_comm (u := x 0) (v := z), hx.dist_endpoints]; omega)]
    have := mem_distLayer.mp hz33; have := mem_distLayer.mp hv₁22; have := mem_distLayer.mp hv₂22
    have := hw_dist0 hw₁L; have := hw_dist0 hw₂L; have : G.dist (x 0) (x 0) = 0 := G.dist_self
    have hne0 : ∀ {a b : V}, G.dist a (x 0) ≠ G.dist b (x 0) → a ≠ b := fun h e ↦ h (e ▸ rfl)
    have h6_card : ({z, v₁, v₂, w₁, w₂, x 0} : Set V).ncard = 6 := by
      rw [Set.ncard_insert_of_notMem (by rintro (rfl | rfl | rfl | rfl | rfl) <;> omega),
        quartic_ncard_five hv_ne (hne0 (by omega)) (hne0 (by omega)) (hne0 (by omega))
          (hne0 (by omega)) (hne0 (by omega)) (hne0 (by omega)) hne (hne0 (by omega))
          (hne0 (by omega))]
    exact quartic_false_of_subset_closerSet hndb hx4z.symm h6_sub (by omega)
  subst hw_eq
  let y : ℕ → V := fun i ↦ match i with | 0 => x 0 | 1 => w₁ | 2 => v₁ | 3 => z | _ => x 4
  have hy_geo : IsGeodesicOfLength G 4 y := by
    rw [isGeodesicOfLength_iff]; refine ⟨fun i hi ↦ ?_, by simpa [y] using hx.dist_endpoints⟩
    interval_cases i
    exacts [(dist_eq_one_iff_adj.mp (hw_dist0 hw₁L)).symm, hv₁w₁.symm, hv₁z, hx4z.symm]
  obtain ⟨hy_ell, hy_u2, -⟩ := lemma_6_1_ell_eq_two_and_adj hreg hdiam hndb hy_geo
  have hv₂_in : v₂ ∈ distLayer G (y 1) (y 0) 1 2 := by
    rw [mem_distLayer]; have := mem_distLayer.mp hv₂22
    exact ⟨by simp [y, dist_eq_one_iff_adj.mpr hv₂w₂], by simp [y]; omega⟩
  rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hy_geo hy_ell,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hv₂_in
  have hv₁₂ : G.Adj v₁ v₂ := by rcases hv₂_in with rfl | h; exacts [hy_u2.symm, absurd h hv_ne.symm]
  have hu_dist2 : ∀ {q : V}, q ≠ x 1 → q ≠ x 3 → q ≠ x 2 → q ≠ v₁ → q ≠ u → 2 ≤ G.dist q u :=
    fun {q} h1 h3 h2 hv hne ↦ quartic_dist_gt_one_of_not_adj hndb.connected hne fun h ↦ by
      have hm : q ∈ G.neighborSet u := h.symm; rw [hu_nb] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> contradiction
  have hw1_ne : ∀ {q : V} {i j : ℤ}, q ∈ distLayer G (x 1) (x 0) i j → j ≠ 1 → w₁ ≠ q :=
    fun hq hj e ↦ by have := mem_distLayer.mp hq; have := hw_dist0 hw₁L; rw [← e] at *; omega
  have hw1_ne1 : w₁ ≠ x 1 := by rcases hw₁L with h | h <;> exact quartic_ne_of_layer h hx1L
  have hv₁_nb : G.neighborSet v₁ = {u, z, w₁, v₂} :=
    quartic_nb_eq_quad hreg huv₁.symm hv₁z hv₁w₁ hv₁₂ (quartic_ne_of_layer huL hz33)
      (hw1_ne huL (by decide)).symm (quartic_ne_of_layer huL hv₂22) (hw1_ne hz33 (by decide)).symm
      (quartic_ne_of_layer hz33 hv₂22) (hw1_ne hv₂22 (by decide))
  have hW_ux2 : G.closerSet u (x 2) ⊆ {u, v₁} := by
    refine quartic_closerSet_subset_of_closed hndb.connected (.inl rfl)
      fun s hs q ⟨hsq, hq_cl⟩ ↦ ?_
    rw [hndb.connected.mem_closerSet_iff] at hq_cl; rcases hs with hsu | hsv
    · rw [hsu, hu_nb] at hsq; rcases hsq with rfl | rfl | rfl | rfl
      exacts [by rw [dist_eq_one_iff_adj.mpr hu1.symm, dist_eq_one_iff_adj.mpr h12] at hq_cl; omega,
        by rw [dist_eq_one_iff_adj.mpr hu3.symm, dist_eq_one_iff_adj.mpr h23.symm] at hq_cl; omega,
        by simp at hq_cl, .inr rfl]
    · rw [hsv, hv₁_nb] at hsq; rcases hsq with rfl | rfl | rfl | hqv
      · exact .inl rfl
      · have := hu_dist2 (quartic_ne_of_layer hz33 hx1L) (quartic_ne_of_layer hz33 hx3L)
          (quartic_ne_of_layer hz33 hx2L) (quartic_ne_of_layer hz33 hv₁22)
          (quartic_ne_of_layer hz33 huL)
        have := quartic_dist_le_two_of_adj hndb.connected hx3z.symm h23.symm; omega
      · have := hu_dist2 hw1_ne1 (hw1_ne hx3L (by decide)) (hw1_ne hx2L (by decide))
          (hw1_ne hv₁22 (by decide)) (hw1_ne huL (by decide))
        have := quartic_dist_le_two_of_adj hndb.connected hv₂w₂.symm hx2v₂.symm; omega
      · have := hu_dist2 (quartic_ne_of_layer hv₂22 hx1L) (quartic_ne_of_layer hv₂22 hx3L)
          (quartic_ne_of_layer hv₂22 hx2L) hv_ne.symm (quartic_ne_of_layer hv₂22 huL)
        rw [hqv, dist_eq_one_iff_adj.mpr hx2v₂.symm] at hq_cl; omega
  exact quartic_false_of_closerSet_subset hndb hu2 hW_ux2
    ((Set.ncard_insert_le _ _).trans_lt (by rw [Set.ncard_singleton]; decide))

end DiamFour
end Papers.arxiv_2105_10655
