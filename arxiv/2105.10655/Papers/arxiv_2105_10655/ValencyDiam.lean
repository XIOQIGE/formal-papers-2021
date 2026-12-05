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

public import Papers.arxiv_2105_10655.Structure

import Mathlib.Tactic.IntervalCases

/-!
# Valency, Diameter, Eccentricity, and Layer Bounds for Regular NDB Graphs

This module formalizes Section 4 (``) of Blas Fernández, Štefko Miklavič, and
Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1), under
standard Lean axioms:

- `valency_le_four_of_four_le_ell`: helper bounding `k ≤ 4` when `4 ≤ geodesicExtraLevel G d x`.
- `thm_4_1_valency` (Theorem 4.1, ``): any finite `k`-regular graph with `G.diam = d`,
  `3 ≤ d`, and `G.IsNicelyDistanceBalancedWith (d + 1)` satisfies `k = 3 ∨ k = 4 ∨ k = 5`.
- `thm_4_2_i`, `thm_4_2_ii`, `thm_4_2_iii`, `thm_4_2_diameter` (Theorem 4.2,
  ``): diameter bounds `d ∈ {3, 4, 5}` for `k = 3`, `d ∈ {3, 4}` for `k = 4`,
  and `d = 3` for `k = 5`.
- `prop_4_3_eccentricity` (Proposition 4.3, ``): when `d = 3` and `γ = 4`, every vertex
  has eccentricity `3` (`G.eccent x = 3`, equivalently `∃ y, G.dist x y = 3`).
- `prop_4_4_distLayer_two_three_nonempty` (Proposition 4.4, ``): when `d = 3` and
  `γ = 4`, every edge `G.Adj x y` satisfies
  `(distLayer G x y 2 3).ncard = (distLayer G x y 3 2).ncard ∧ (distLayer G x y 2 3).Nonempty`.

## Main declarations

- `Papers.arxiv_2105_10655.valency_le_four_of_four_le_ell`
- `Papers.arxiv_2105_10655.thm_4_1_valency`
- `Papers.arxiv_2105_10655.thm_4_2_i`, `Papers.arxiv_2105_10655.thm_4_2_ii`,
  `Papers.arxiv_2105_10655.thm_4_2_iii`, `Papers.arxiv_2105_10655.thm_4_2_diameter`
- `Papers.arxiv_2105_10655.prop_4_3_eccentricity`,
  `Papers.arxiv_2105_10655.exists_dist_eq_three_of_diam_eq_three`
- `Papers.arxiv_2105_10655.prop_4_4_distLayer_two_three_nonempty`

## Source correspondence

- Theorem 4.1 (``): `thm_4_1_valency` (closing the `d = 3, ℓ = 2, x₂ ~ u` edge case
  via unique antipodes and the edge `x₁ ~ x₂`).
- Theorem 4.2 (``): `thm_4_2_i`, `thm_4_2_ii`, `thm_4_2_iii`,
  `thm_4_2_diameter` (completing `4 ≤ ℓ ≤ d - 2` by ruling out `u ~ x_ℓ` with `¬ u ~ x_{ℓ+1}`).
- Proposition 4.3 (``): `prop_4_3_eccentricity`,
  `exists_dist_eq_three_of_diam_eq_three`.
- Proposition 4.4 (``): `prop_4_4_distLayer_two_three_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

/-! ### 1. General Layer-Counting Helpers Along Diametral Geodesics -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma ncard_neighborSet_eq_deg [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (v : V) : (G.neighborSet v).ncard = k := by
  rw [G.ncard_neighborSet, hreg v]

private lemma ncard_union3_le {α : Type*} (A B C : Set α) :
    (A ∪ B ∪ C).ncard ≤ A.ncard + B.ncard + C.ncard :=
  (Set.ncard_union_le (A ∪ B) C).trans (Nat.add_le_add_right (Set.ncard_union_le A B) _)

private lemma ncard_union4_le {α : Type*} (A B C D : Set α) :
    (A ∪ B ∪ C ∪ D).ncard ≤ A.ncard + B.ncard + C.ncard + D.ncard :=
  (Set.ncard_union_le (A ∪ B ∪ C) D).trans (Nat.add_le_add_right (ncard_union3_le A B C) _)

private lemma mem_closerSet_of_dist_lt {a b w : V} (hconn : G.Connected)
    (hlt : G.dist w a < G.dist w b) : w ∈ G.closerSet a b :=
  hconn.mem_closerSet_iff.mpr hlt

private lemma dist_gt_one_of_not_adj {a b : V} (hconn : G.Connected) (hne : a ≠ b)
    (hnadj : ¬ G.Adj a b) : 2 ≤ G.dist a b := by
  by_contra hlt2
  interval_cases hd : G.dist a b
  · exact hne (hconn.dist_eq_zero_iff.mp hd)
  · exact hnadj (dist_eq_one_iff_adj.mp hd)

private lemma dist_le_diam_of_finite [Finite V] (hconn : G.Connected) (a b : V) :
    G.dist a b ≤ G.diam := by
  have : Nonempty V := ⟨a⟩
  exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

private lemma exists_adj_succ_of_ne {a b : V} (hconn : G.Connected) (hne : a ≠ b) :
    ∃ p : V, G.Adj a p ∧ 1 + G.dist p b = G.dist a b := by
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist a b
  cases q with
  | nil => exact absurd rfl hne
  | cons hadj q' =>
    rename_i p
    have hle : G.dist p b ≤ q'.length := dist_le q'
    have htri : G.dist a b ≤ G.dist a p + G.dist p b := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    rw [Walk.length_cons] at hq
    exact ⟨p, hadj, by omega⟩

private lemma geodesic_ncard_pair {d : ℕ} {x : ℕ → V} (hx : IsGeodesicOfLength G d x)
    {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (hij : i ≠ j) : ({x i, x j} : Set V).ncard = 2 :=
  Set.ncard_pair fun h ↦ hij ((hx.injOn hi hj).mp h)

private lemma distLayer_one_one_not_eq_two {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hd2 : 2 ≤ d) {q : V}
    (hq : q ∈ distLayer G (x 1) (x 0) 1 1) : q ≠ x 2 := by
  intro h; subst h; rw [mem_distLayer] at hq
  have := hx.dist_eq_of_ge (i := 2) (j := 0) (by omega) hd2; omega

private lemma x_two_subset_ell_two [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hx : IsGeodesicOfLength G d x) (hℓ : geodesicExtraLevel G d x = 2) :
    G.neighborSet (x 2) ⊆
      {x 1, x 3} ∪
        (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 2) ∪
        (G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)) ∪
        (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) := by
  intro z hz
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by omega : 0 < d)).symm
  have hx2L : x 2 ∈ distLayer G (x 1) (x 0) ((2 : ℤ) - 1) (2 : ℤ) :=
    hx.mem_distLayer_one_zero (i := 2) (by omega) (by omega)
  have h2 := lemma_2_1_iii hndb.connected h10 (i := (2 : ℤ)) hx2L hz
  rw [show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
    show (2 : ℤ) + 1 = 3 by norm_num] at h2
  have h01 : distLayer G (x 1) (x 0) 0 1 = {x 1} := by
    rw [← distLayer_comm]; exact distLayer_one_zero hndb.connected h10.symm
  have h23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) hd3 (by omega)
  rcases h2 with ((((h | h) | h) | h) | h) | h
  · rw [h01, Set.mem_singleton_iff] at h; simp [h]
  · exact .inl (.inr ⟨hz, .inl h⟩)
  · exact .inl (.inl (.inr ⟨hz, h⟩))
  · exact .inl (.inr ⟨hz, .inr h⟩)
  · exact .inr ⟨hz, h⟩
  · rw [h23, Set.mem_singleton_iff] at h; simp [h]

private lemma x_two_subset_three_le [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    G.neighborSet (x 2) ⊆
      {x 1} ∪
        (G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)) ∪
        (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) ∪
        distLayer G (x 1) (x 0) 2 3 := by
  intro z hz
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by omega : 0 < d)).symm
  have hx2L : x 2 ∈ distLayer G (x 1) (x 0) ((2 : ℤ) - 1) (2 : ℤ) :=
    hx.mem_distLayer_one_zero (i := 2) (by omega) (by omega)
  have h2 := lemma_2_1_iii hndb.connected h10 (i := (2 : ℤ)) hx2L hz
  rw [show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
    show (2 : ℤ) + 1 = 3 by norm_num] at h2
  have h01 : distLayer G (x 1) (x 0) 0 1 = {x 1} := by
    rw [← distLayer_comm]; exact distLayer_one_zero hndb.connected h10.symm
  have h12 : distLayer G (x 1) (x 0) 1 2 = {x 2} :=
    distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ
  rcases h2 with ((((h | h) | h) | h) | h) | h
  · rw [h01, Set.mem_singleton_iff] at h; exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr ⟨hz, .inl h⟩))
  · rw [h12, Set.mem_singleton_iff] at h; exact absurd (h ▸ hz) (G.loopless.irrefl (x 2))
  · exact .inl (.inl (.inr ⟨hz, .inr h⟩))
  · exact .inl (.inr ⟨hz, h⟩)
  · exact .inr h

private lemma mem_distLayer_one_zero_cases [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) {z : V}
    (hm : z ∈ distLayer G (x 1) (x 0) ((j : ℤ) - 1) (j : ℤ)) :
    z = x j ∨ z = geodesicExtraVert G d x := by
  by_cases hjℓ : j = geodesicExtraLevel G d x
  · rw [hjℓ, distLayer_geodesicExtraLevel hndb hdiam hx] at hm
    rcases hm with rfl | rfl <;> [exact .inr rfl; exact .inl (by rw [hjℓ])]
  · rw [distLayer_ne_geodesicExtraLevel hndb hdiam hx hj1 hjd hjℓ] at hm; exact .inl hm

private lemma x_mid_subset [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1) :
    G.neighborSet (x i) ⊆
      {x (i - 1), x (i + 1), geodesicExtraVert G d x} ∪
        (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)) := by
  intro z hz
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by omega : 0 < d)).symm
  have h2 := lemma_2_1_iii hndb.connected h10 (i := (i : ℤ))
    (hx.mem_distLayer_one_zero (by omega) (by omega)) hz
  rcases h2 with ((((h | h) | h) | h) | h) | h
  · rw [show (i : ℤ) - 2 = ((i - 1 : ℕ) : ℤ) - 1 by omega,
      show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega] at h
    rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) h with
      rfl | rfl <;> simp
  · exact absurd hz (prop_3_1_i_not_adj hndb hdiam hx hi3 hid (.inr h))
  · rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) h with hzx | hzu
    · exact absurd (hzx ▸ hz) (G.loopless.irrefl (x i))
    · simp [hzu]
  · exact absurd hz (prop_3_1_i_not_adj hndb hdiam hx hi3 hid (.inl h))
  · exact .inr ⟨hz, h⟩
  · have hm : z ∈ distLayer G (x 1) (x 0) (((i + 1 : ℕ) : ℤ) - 1) ((i + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_add] using h
    rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) hm with rfl | rfl <;>
      simp

private lemma x_mid_subset_no_extra [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1)
    (hne1 : i - 1 ≠ geodesicExtraLevel G d x) (hne2 : i ≠ geodesicExtraLevel G d x)
    (hne3 : i + 1 ≠ geodesicExtraLevel G d x) :
    G.neighborSet (x i) ⊆
      {x (i - 1), x (i + 1)} ∪
        (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)) := by
  intro z hz
  rcases x_mid_subset hndb hdiam hx hi3 hid hz with (h | h | hzu) | hz'
  · simp [h]
  · simp [h]
  · exfalso
    rw [Set.mem_singleton_iff] at hzu; subst hzu
    have htri : G.dist (geodesicExtraVert G d x) (x 0) ≤
        G.dist (geodesicExtraVert G d x) (x i) + G.dist (x i) (x 0) :=
      hndb.connected.dist_triangle
    have htri' : G.dist (x i) (x 0) ≤
        G.dist (x i) (geodesicExtraVert G d x) + G.dist (geodesicExtraVert G d x) (x 0) :=
      hndb.connected.dist_triangle
    have hdist_i : G.dist (x i) (x 0) = i :=
      hx.dist_eq_of_ge (i := i) (j := 0) (by omega) (by omega)
    rw [dist_eq_one_iff_adj.mpr hz.symm, hdist_i, geodesicExtraVert_dist_zero] at htri
    rw [dist_eq_one_iff_adj.mpr hz, hdist_i, geodesicExtraVert_dist_zero] at htri'
    omega
  · exact .inr hz'

private lemma ncard_diag_add_le_two [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i j : ℕ} (hi2 : 2 ≤ i) (hij : i < j) (hjd : j ≤ d) :
    (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard +
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)).ncard ≤ 2 := by
  have hsub : (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)) ∪
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)) ⊆
      geodesicSetA G d x ∪ geodesicSetB G d x := by
    rintro z (hz | hz)
    · exact .inl (mem_geodesicSetA.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, by omega⟩, hz.1, hz.2⟩)
    · exact .inl (mem_geodesicSetA.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjd⟩, hz.1, hz.2⟩)
  have hdisj : Disjoint (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ))
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)) :=
    (disjoint_distLayer (fun h ↦ by have := (Prod.mk.inj h).1; omega)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (prop_3_2_i hndb hdiam hx)
  rwa [Set.ncard_union_eq hdisj] at hle

private lemma ncard_diag_add_le_one_of_three_le [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x)
    {i j : ℕ} (hi2 : 2 ≤ i) (hij : i < j) (hjd : j ≤ d) :
    (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard +
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)).ncard ≤ 1 := by
  have hsub : (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)) ∪
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)) ⊆
      geodesicSetA G d x ∪ geodesicSetB G d x ∪
        (G.neighborSet (geodesicExtraVert G d x) ∩
          (distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ) (geodesicExtraLevel G d x : ℤ) ∪
            distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
              ((geodesicExtraLevel G d x : ℤ) - 1))) := by
    rintro z (hz | hz)
    · exact .inl (.inl (mem_geodesicSetA.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, by omega⟩, hz.1, hz.2⟩))
    · exact .inl (.inl (mem_geodesicSetA.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjd⟩, hz.1, hz.2⟩))
  have hdisj : Disjoint (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ))
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)) :=
    (disjoint_distLayer (fun h ↦ by have := (Prod.mk.inj h).1; omega)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_union_eq hdisj, prop_3_2_ii hndb hdiam hx hℓ] at hle

private lemma ncard_diag_le_one_of_three_le [Finite V] {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) {i : ℕ}
    (hi2 : 2 ≤ i) (hid : i ≤ d) :
    (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard ≤ 1 := by
  have hsub : G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ) ⊆
      geodesicSetA G d x ∪ geodesicSetB G d x ∪
        (G.neighborSet (geodesicExtraVert G d x) ∩
          (distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ) (geodesicExtraLevel G d x : ℤ) ∪
            distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
              ((geodesicExtraLevel G d x : ℤ) - 1))) := fun z hz ↦
    .inl (.inl (mem_geodesicSetA.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, hid⟩, hz.1, hz.2⟩))
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [prop_3_2_ii hndb hdiam hx hℓ] at hle

private lemma closerSet_center_eq_singleton_contradiction [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {a b c e : V}
    (hba : G.Adj b a) (hca : G.Adj c a) (hea : G.Adj e a) (hce : c ≠ e)
    (hcb : G.Adj c b) (heb : G.Adj e b) : False := by
  have hsub : {b, c, e} ⊆ G.neighborSet a := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> [exact hba.symm; exact hca.symm; exact hea.symm]
  have hcard : ({b, c, e} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hcb.ne', heb.ne']), Set.ncard_pair hce]
  have hEq : {b, c, e} = G.neighborSet a :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_neighborSet_eq_deg hreg, hcard])
  have hdisj : G.neighborSet a ∩ G.closerSet a b = ∅ := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw hcl
    rw [← hEq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rw [hndb.connected.mem_closerSet_iff] at hcl
    rcases hw with rfl | rfl | rfl
    · simp at hcl
    · rw [G.dist_comm (u := w) (v := a), G.dist_comm (u := w) (v := b),
        dist_eq_one_iff_adj.mpr hca.symm, dist_eq_one_iff_adj.mpr hcb.symm] at hcl; omega
    · rw [G.dist_comm (u := w) (v := a), G.dist_comm (u := w) (v := b),
        dist_eq_one_iff_adj.mpr hea.symm, dist_eq_one_iff_adj.mpr heb.symm] at hcl; omega
  have hsing := closerSet_eq_singleton_of_neighborSet_disjoint hndb.connected hba.symm.ne hdisj
  have hcl := hndb.ncard_closerSet_eq hba.symm
  rw [hsing, Set.ncard_singleton] at hcl; omega

private lemma extra_adj_three_consec_contradiction [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j + 1 ≤ d)
    (hprev : G.Adj (geodesicExtraVert G d x) (x (j - 1)))
    (hcurr : G.Adj (geodesicExtraVert G d x) (x j))
    (hnext : G.Adj (geodesicExtraVert G d x) (x (j + 1))) : False := by
  have hs1 : j - 1 + 1 = j := by omega
  exact closerSet_center_eq_singleton_contradiction hreg hd3 hndb hcurr.symm hprev.symm hnext.symm
    (fun h ↦ by have := (hx.injOn (by omega) hjd).mp h; omega)
    (hs1 ▸ hx.adj (by omega)) (hx.adj (by omega)).symm

/-- When `4 ≤ geodesicExtraLevel G d x`, any finite `k`-regular graph with `G.diam = d ≥ 3` and
`G.IsNicelyDistanceBalancedWith (d + 1)` satisfies `k ≤ 4`. -/
theorem valency_le_four_of_four_le_ell [Fintype V] [DecidableRel G.Adj] {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hℓ4 : 4 ≤ geodesicExtraLevel G d x) : k ≤ 4 := by
  have hsub := x_two_subset_three_le hndb hdiam hd3 hx (by omega)
  have h23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) hd3 (by omega)
  rw [h23] at hsub
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_union4_le _ _ _ _)
  have hp1 := prop_3_1_ii hndb hdiam hd3 hx
  have hp2 := ncard_diag_le_one_of_three_le hndb hdiam hx (by omega) (i := 2) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hp2
  rw [ncard_neighborSet_eq_deg hreg, Set.ncard_singleton, Set.ncard_singleton] at hle
  omega

end Helpers

/-! ### 2. Eccentricity at Diameter 3 (Proposition 4.3) and Valency Bound (Theorem 4.1) -/

section ValencyAndEccentricity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Proposition 4.3 (``):** In a finite `k`-regular graph with diameter `3` that is
nicely distance-balanced with index `4`, every vertex has eccentricity `3`. -/
theorem prop_4_3_eccentricity {k : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) (x : V) : G.eccent x = 3 := by
  have : Nonempty V := hndb.connected.nonempty
  have : Nontrivial V := hndb.nontrivial
  have hed : G.ediam = 3 := by
    simpa [hdiam] using (natCast_diam_eq_ediam_iff.mpr
      (connected_iff_ediam_ne_top.mp hndb.connected)).symm
  have hle3 : G.eccent x ≤ 3 := hed ▸ G.eccent_le_ediam
  by_contra hne3
  have hle2 : G.eccent x ≤ 2 := by
    cases h : G.eccent x with
    | top => simp [h] at hle3
    | coe n =>
      rw [h] at hle3 hne3
      have hn3 : n ≤ 3 := Nat.cast_le.mp hle3
      have hn3' : n ≠ 3 := fun hc ↦ hne3 (by rw [hc]; rfl)
      exact_mod_cast (by omega : n ≤ 2)
  obtain ⟨y₀, hy₀⟩ := G.exists_eccent_eq_ediam_of_finite
  rw [hed] at hy₀
  obtain ⟨p⟩ := hndb.connected x y₀
  have hex_edge : ∃ a b : V, G.Adj a b ∧ G.eccent a ≤ 2 ∧ G.eccent b = 3 := by
    suffices ∀ {u v : V} (q : G.Walk u v), G.eccent u ≤ 2 → G.eccent v = 3 →
        ∃ a b : V, G.Adj a b ∧ G.eccent a ≤ 2 ∧ G.eccent b = 3 from this p hle2 hy₀
    intro u v q hu hv
    induction q with
    | nil => rw [hv] at hu; exact absurd hu (by decide)
    | @cons a m b ham q' ih =>
      by_cases hm : G.eccent m ≤ 2
      · exact ih hm hv
      · have hm3 : G.eccent m = 3 := by
          have hm_le : G.eccent m ≤ 3 := hed ▸ G.eccent_le_ediam
          cases he : G.eccent m with
          | top => simp [he] at hm_le
          | coe n =>
            rw [he] at hm hm_le
            have hn2 : ¬ n ≤ 2 := fun h ↦ hm (Nat.cast_le.mpr h)
            have hn3 : n ≤ 3 := Nat.cast_le.mp hm_le
            exact congrArg Nat.cast (by omega : n = 3)
        exact ⟨a, m, ham, hu, hm3⟩
  obtain ⟨a, b, hab, ha2, hb3⟩ := hex_edge
  have ha_dist : ∀ w : V, G.dist w a ≤ 2 := fun w ↦ by
    have h1 : G.edist a w ≤ 2 := G.edist_le_eccent.trans ha2
    have h2 : (G.dist w a : ℕ∞) = G.edist a w := by
      rw [G.dist_comm (u := w) (v := a), (hndb.connected a w).coe_dist_eq_edist]
    exact Nat.cast_le.mp (h2.symm ▸ h1)
  have h32 : distLayer G a b 3 2 = ∅ := by
    ext w; simp only [mem_distLayer, Set.mem_empty_iff_false, iff_false]
    have := ha_dist w; omega
  have hcl_ba := ncard_closerSet_symm_of_diam_eq_three hndb.connected hdiam hab
  rw [hndb.ncard_closerSet_symm_eq hab, h32, Set.ncard_empty] at hcl_ba
  have h12 : (distLayer G a b 1 2).ncard = 3 := (lemma_2_2 hreg hab).trans (by omega)
  have hcl_ab := ncard_closerSet_of_diam_eq_three hndb.connected hdiam hab
  rw [hndb.ncard_closerSet_eq hab, h12] at hcl_ab
  have h23 : distLayer G a b 2 3 = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite b
  rw [hb3] at hz
  have hzb : G.dist z b = 3 := by rw [G.dist_comm (u := z) (v := b), SimpleGraph.dist, hz]; rfl
  have htri : G.dist z b ≤ G.dist z a + G.dist a b := hndb.connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hab] at htri
  have hza := ha_dist z
  have hz23 : z ∈ distLayer G a b 2 3 := by rw [mem_distLayer]; omega
  rw [h23] at hz23
  exact hz23

/-- Vertex-distance form of Proposition 4.3 (``): when `G.diam = 3` and
`G.IsNicelyDistanceBalancedWith 4`, every vertex `x` has some vertex `y` at distance `3`. -/
theorem exists_dist_eq_three_of_diam_eq_three {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hdiam : G.diam = 3) (hndb : G.IsNicelyDistanceBalancedWith 4) (x : V) :
    ∃ y : V, G.dist x y = 3 := by
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
  rw [prop_4_3_eccentricity hreg hdiam hndb x] at hy
  exact ⟨y, by rw [SimpleGraph.dist, hy]; rfl⟩

private lemma three_le_valency_of_ndb {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : 3 ≤ k := by
  by_contra hlt
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected
  rw [hdiam] at hx
  have hk2 : k = 2 := by
    have hsub : {x 0, x 2} ⊆ G.neighborSet (x 1) := by
      rintro w (rfl | rfl)
      · exact (hx.adj (by omega : 0 < d)).symm
      · exact hx.adj (by omega : 1 < d)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [geodesic_ncard_pair hx (by omega) (by omega) (by decide),
      ncard_neighborSet_eq_deg hreg] at hle
    omega
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have h2ℓ : 2 ≤ ℓ := two_le_geodesicExtraLevel hndb hdiam hx
  have hℓd : ℓ ≤ d := geodesicExtraLevel_le_diam hndb hdiam
  have hpred : G.Adj u (x (ℓ - 1)) := adj_geodesicExtraVert_pred_level hndb hdiam hx
  have hsub : {x (ℓ - 2), x ℓ} ⊆ G.neighborSet (x (ℓ - 1)) := by
    rintro w (rfl | rfl)
    · exact (show ℓ - 2 + 1 = ℓ - 1 by omega) ▸ (hx.adj (by omega)).symm
    · exact (show ℓ - 1 + 1 = ℓ by omega) ▸ hx.adj (by omega)
  have hEq : {x (ℓ - 2), x ℓ} = G.neighborSet (x (ℓ - 1)) :=
    Set.eq_of_subset_of_ncard_le hsub (by
      rw [ncard_neighborSet_eq_deg hreg,
        geodesic_ncard_pair hx (by omega) hℓd (by omega), hk2])
  have hu_mem : u ∈ G.neighborSet (x (ℓ - 1)) := hpred.symm
  rw [← hEq] at hu_mem
  rcases hu_mem with h1 | h2
  · exact geodesicExtraVert_ne_x hndb hdiam hx (by omega) h1
  · exact geodesicExtraVert_ne_x hndb hdiam hx hℓd h2

private lemma ncard_closerSet_pair_distLayer {x y : V} (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hxy : G.Adj x y) :
    (distLayer G x y 2 3).ncard = (distLayer G x y 3 2).ncard ∧
      1 + (distLayer G x y 1 2).ncard + (distLayer G x y 2 3).ncard = 4 := by
  have h1 := ncard_closerSet_of_diam_eq_three hndb.connected hdiam hxy
  have h2 := ncard_closerSet_symm_of_diam_eq_three hndb.connected hdiam hxy
  rw [hndb.ncard_closerSet_eq hxy] at h1
  rw [hndb.ncard_closerSet_symm_eq hxy] at h2
  have h12 := lemma_2_2 hreg hxy
  exact ⟨by omega, h1.symm⟩

private lemma valency_le_five_of_diam_ge_four_or_not_tight {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) :
    k ≤ 5 ∨ (d = 3 ∧ k = 6 ∧ geodesicExtraLevel G d x = 2 ∧
      (G.neighborSet (x 2) ∩
        (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)).ncard = 1) := by
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have h2ℓ : 2 ≤ ℓ := two_le_geodesicExtraLevel hndb hdiam hx
  rcases Nat.eq_or_lt_of_le h2ℓ with hℓ2 | hℓ3
  · have hsub := x_two_subset_ell_two hndb hdiam hd3 hx hℓ2.symm
    have hinter12 : G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 2 ⊆ {u} := by
      intro w ⟨hw, hL⟩
      rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ2.symm] at hL
      rcases hL with rfl | rfl <;> [rfl; exact absurd hw (G.loopless.irrefl (x 2))]
    have hc12 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 2).ncard ≤ 1 :=
      (Set.ncard_le_ncard hinter12 (Set.toFinite _)).trans (by simp)
    have hp1 := prop_3_1_ii hndb hdiam hd3 hx
    have hp2 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard ≤ 2 := by
      have hsubA : G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2 ⊆
          geodesicSetA G d x ∪ geodesicSetB G d x := fun z hz ↦
        .inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hz.1, hz.2⟩)
      exact (Set.ncard_le_ncard hsubA (Set.toFinite _)).trans (prop_3_2_i hndb hdiam hx)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_union4_le _ _ _ _)
    rw [ncard_neighborSet_eq_deg hreg,
      geodesic_ncard_pair hx (by omega) hd3 (by decide)] at hle
    by_cases hk5 : k ≤ 5
    · exact .inl hk5
    · have hk6 : k = 6 := by omega
      have hp1_eq : (G.neighborSet (x 2) ∩
          (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)).ncard = 1 := by omega
      have hp2_eq : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard = 2 := by omega
      by_cases hd4 : 4 ≤ d
      · exfalso
        have h3_sub := x_mid_subset hndb hdiam hx (i := 3) (by omega) (by omega)
        have h22_33 := ncard_diag_add_le_two hndb hdiam hx (i := 2) (j := 3) (by omega) (by omega)
          (by omega)
        simp only [Nat.cast_ofNat] at h22_33 h3_sub
        have hle3 := (Set.ncard_le_ncard h3_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        have hle_set : ({x (3 - 1), x (3 + 1), geodesicExtraVert G d x} : Set V).ncard ≤ 3 :=
          (Set.ncard_insert_le _ _).trans (by
            have := Set.ncard_insert_le (x (3 + 1)) {geodesicExtraVert G d x}
            rw [Set.ncard_singleton] at this; omega)
        rw [ncard_neighborSet_eq_deg hreg] at hle3; omega
      · exact .inr ⟨by omega, hk6, hℓ2.symm, hp1_eq⟩
  · left
    by_cases hℓ4 : 4 ≤ ℓ
    · exact (valency_le_four_of_four_le_ell hreg hdiam hd3 hndb hx hℓ4).trans (by decide)
    · have hℓ3' : geodesicExtraLevel G d x = 3 := by omega
      have hsub := x_two_subset_three_le hndb hdiam hd3 hx hℓ3
      have h23 : distLayer G (x 1) (x 0) 2 3 = {u, x 3} := by
        have h := distLayer_geodesicExtraLevel hndb hdiam hx
        rw [hℓ3'] at h; simpa using h
      have hc23 : (distLayer G (x 1) (x 0) 2 3).ncard = 2 := by
        rw [h23, Set.ncard_pair (geodesicExtraVert_ne_x hndb hdiam hx hd3)]
      have hp1 := prop_3_1_ii hndb hdiam hd3 hx
      have hp2 := ncard_diag_le_one_of_three_le hndb hdiam hx hℓ3 (i := 2) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at hp2
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_union4_le _ _ _ _)
      rw [ncard_neighborSet_eq_deg hreg, hc23, Set.ncard_singleton] at hle; omega

private lemma six_reg_x1_x2_setup (hreg : G.IsRegularOfDegree 6) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x : ℕ → V} (hx : IsGeodesicOfLength G 3 x)
    (hℓ2 : geodesicExtraLevel G 3 x = 2)
    (hp1_eq : (G.neighborSet (x 2) ∩
      (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)).ncard = 1) :
    ∃ z : V, z ∈ distLayer G (x 1) (x 0) 1 1 ∧ G.Adj (x 0) z ∧ G.Adj (x 2) z ∧
      G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) = {z} ∧
      G.closerSet (x 1) (x 2) = {x 0, x 1} ∪ (distLayer G (x 1) (x 0) 1 1 \ {z}) ∧
      3 ≤ (distLayer G (x 1) (x 2) 1 2).ncard := by
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by decide : 0 < 3)
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 3)
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hp1_eq
  have hz_mem : z ∈ G.neighborSet (x 2) ∩
      (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) := hz ▸ Set.mem_singleton z
  have hz_adj0 : G.Adj (x 0) z := (dist_eq_one_iff_adj.mp (by
    rcases hz_mem.2 with hL | hL <;> { rw [mem_distLayer] at hL; omega })).symm
  have hd12 := ncard_distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ2
  have hd11 : (distLayer G (x 1) (x 0) 1 1).ncard = 3 := by
    have := degree_eq_one_add_ncard_distLayer hreg h01.symm; omega
  have hstep : ∀ S ⊆ distLayer G (x 1) (x 0) 1 1, (∀ q ∈ S, ¬ G.Adj (x 2) q) →
      (∀ q ∈ S, q ∈ distLayer G (x 1) (x 2) 1 2) ∧
        {x 0, x 1} ∪ S ⊆ G.closerSet (x 1) (x 2) ∧ Disjoint ({x 0, x 1} : Set V) S := by
    intro S hS hnq
    have hq12 : ∀ q ∈ S, q ∈ distLayer G (x 1) (x 2) 1 2 := fun q hq ↦ by
      have hL := mem_distLayer.mp (hS hq)
      have h2le := dist_gt_one_of_not_adj hndb.connected
        (distLayer_one_one_not_eq_two hx (by decide) (hS hq)) (fun h ↦ hnq q hq h.symm)
      have htri : G.dist q (x 2) ≤ G.dist q (x 1) + G.dist (x 1) (x 2) :=
        hndb.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr h12] at htri; rw [mem_distLayer]; exact ⟨by omega, by omega⟩
    refine ⟨hq12, ?_, ?_⟩
    · rintro q ((rfl | rfl) | hq)
      · exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [dist_eq_one_iff_adj.mpr h01, hx.dist_eq (i := 0) (j := 2) (by decide) (by decide)]
          decide)
      · exact self_mem_closerSet_of_ne h12.ne
      · have hm := mem_distLayer.mp (hq12 q hq)
        exact mem_closerSet_of_dist_lt hndb.connected (by omega)
    · rw [Set.disjoint_left]; rintro q (rfl | rfl) hq <;>
        { have hL := mem_distLayer.mp (hS hq); simp at hL }
  have hz_in_11 : z ∈ distLayer G (x 1) (x 0) 1 1 := by
    by_contra hnot
    obtain ⟨_, hsub, hdisj⟩ := hstep _ le_rfl fun q hq hadj ↦ by
      have hmem : q ∈ G.neighborSet (x 2) ∩
          (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) := ⟨hadj, .inl hq⟩
      rw [hz, Set.mem_singleton_iff] at hmem; exact hnot (hmem ▸ hq)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj, Set.ncard_pair h01.ne, hd11, hndb.ncard_closerSet_eq h12] at hle
    omega
  obtain ⟨hdiff_12, hdiff_cl, hdiff_disj⟩ := hstep (distLayer G (x 1) (x 0) 1 1 \ {z})
    Set.sdiff_subset fun q ⟨hq, hqz⟩ hadj ↦ by
      have hmem : q ∈ G.neighborSet (x 2) ∩
          (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) := ⟨hadj, .inl hq⟩
      rw [hz] at hmem; exact hqz hmem
  have hsdiff : (distLayer G (x 1) (x 0) 1 1 \ {z}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hz_in_11), hd11, Set.ncard_singleton]
  have hcl_eq : G.closerSet (x 1) (x 2) = {x 0, x 1} ∪ (distLayer G (x 1) (x 0) 1 1 \ {z}) := by
    refine (Set.eq_of_subset_of_ncard_le hdiff_cl ?_).symm
    rw [Set.ncard_union_eq hdiff_disj, Set.ncard_pair h01.ne, hsdiff, hndb.ncard_closerSet_eq h12]
  have hsub12 : {x 0} ∪ (distLayer G (x 1) (x 0) 1 1 \ {z}) ⊆ distLayer G (x 1) (x 2) 1 2 := by
    rintro q (rfl | hq)
    · rw [mem_distLayer, dist_eq_one_iff_adj.mpr h01,
        hx.dist_eq (i := 0) (j := 2) (by decide) (by decide)]; norm_num
    · exact hdiff_12 q hq
  have hdisj0 : Disjoint ({x 0} : Set V) (distLayer G (x 1) (x 0) 1 1 \ {z}) := by
    rw [Set.disjoint_singleton_left]; rintro ⟨hq, _⟩; rw [mem_distLayer] at hq; simp at hq
  have hle12 := Set.ncard_le_ncard hsub12 (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj0, Set.ncard_singleton, hsdiff] at hle12
  exact ⟨z, hz_in_11, hz_adj0, hz_mem.1, hz, hcl_eq, hle12⟩

private lemma six_reg_geodesic_nb_dist_two (hreg : G.IsRegularOfDegree 6)
    (hdiam : G.diam = 3) (hndb : G.IsNicelyDistanceBalancedWith 4) {x₀ : V}
    (x' : ℕ → V) (hx' : IsGeodesicOfLength G 3 x') (hx0 : x' 0 = x₀) :
    ∀ a ∈ G.neighborSet x₀, G.dist a (x' 3) = 2 := by
  rcases valency_le_five_of_diam_ge_four_or_not_tight hreg hdiam (by decide) hndb hx' with
    hk5 | ⟨-, -, hℓ2, hp1_eq⟩
  · omega
  obtain ⟨z, hz_in_11, hz_adj0, hz_adj2, hz_eq, h12_eq, -⟩ :=
    six_reg_x1_x2_setup hreg hdiam hndb hx' hℓ2 hp1_eq
  have h01 : G.Adj (x' 0) (x' 1) := hx'.adj (by decide : 0 < 3)
  have h12 : G.Adj (x' 1) (x' 2) := hx'.adj (by decide : 1 < 3)
  have h23 : G.Adj (x' 2) (x' 3) := hx'.adj (by decide : 2 < 3)
  have hw23 : {x' 0, x' 1, x' 2, z} = G.closerSet (x' 2) (x' 3) := by
    have hsub : {x' 0, x' 1, x' 2, z} ⊆ G.closerSet (x' 2) (x' 3) := by
      rintro q (rfl | rfl | rfl | hqz)
      · exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [hx'.dist_eq (i := 0) (j := 2) (by decide) (by decide),
            hx'.dist_eq (i := 0) (j := 3) (by decide) (by decide)]; decide)
      · exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [hx'.dist_eq (i := 1) (j := 2) (by decide) (by decide),
            hx'.dist_eq (i := 1) (j := 3) (by decide) (by decide)]; decide)
      · exact self_mem_closerSet_of_ne h23.ne
      · rw [hqz]; exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [dist_eq_one_iff_adj.mpr hz_adj2.symm]
          have htri : G.dist (x' 0) (x' 3) ≤ G.dist (x' 0) z + G.dist z (x' 3) :=
            hndb.connected.dist_triangle
          rw [hx'.dist_endpoints, dist_eq_one_iff_adj.mpr hz_adj0] at htri; omega)
    have hz_ne1 : z ≠ x' 1 := fun h ↦ by rw [h, mem_distLayer] at hz_in_11; simp at hz_in_11
    have h02 : x' 0 ≠ x' 2 := fun h ↦ by have := (hx'.injOn (by omega) (by omega)).mp h; omega
    have hc4 : ({x' 0, x' 1, x' 2, z} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01.ne, h02, hz_adj0.ne]),
        Set.ncard_insert_of_notMem (by simp [h12.ne, hz_ne1.symm]), Set.ncard_pair hz_adj2.ne]
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hc4, hndb.ncard_closerSet_eq h23])
  intro a ha; rw [← hx0] at ha
  have ha_tri3 : 2 ≤ G.dist a (x' 3) := by
    have htri : G.dist (x' 0) (x' 3) ≤ G.dist (x' 0) a + G.dist a (x' 3) :=
      hndb.connected.dist_triangle
    rw [hx'.dist_endpoints, dist_eq_one_iff_adj.mpr ha] at htri; omega
  by_cases hax1 : a = x' 1
  · subst a; exact hx'.dist_eq (i := 1) (j := 3) (by decide) (by decide)
  by_cases haz : a = z
  · subst a
    have htri : G.dist z (x' 3) ≤ G.dist z (x' 2) + G.dist (x' 2) (x' 3) :=
      hndb.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hz_adj2.symm, dist_eq_one_iff_adj.mpr h23] at htri; omega
  have ha_part : a ∈ distLayer G (x' 1) (x' 0) 1 1 ∪ distLayer G (x' 1) (x' 0) 2 1 := by
    have ha_mem : a ∈ G.neighborSet (x' 0) := ha
    rw [neighborSet_eq_union_distLayer_left h01] at ha_mem
    rcases ha_mem with (ha_eq | ha11) | ha12
    · exact absurd (Set.mem_singleton_iff.mp ha_eq) hax1
    · exact .inl (by rwa [← distLayer_comm])
    · exact .inr (by rwa [← distLayer_comm])
  have hna_adj2 : ¬ G.Adj (x' 2) a := fun hadj ↦ haz (by
    have hmem : a ∈ G.neighborSet (x' 2) ∩
        (distLayer G (x' 1) (x' 0) 1 1 ∪ distLayer G (x' 1) (x' 0) 2 1) := ⟨hadj, ha_part⟩
    rwa [hz_eq, Set.mem_singleton_iff] at hmem)
  have ha_ne2 : a ≠ x' 2 := fun h ↦ by
    subst a; have h0 := hx'.dist_eq (i := 0) (j := 2) (by decide) (by decide)
    rw [dist_eq_one_iff_adj.mpr ha] at h0; omega
  have ha_2le := dist_gt_one_of_not_adj hndb.connected ha_ne2 (fun h ↦ hna_adj2 h.symm)
  have ha_dist2 : G.dist a (x' 2) = 2 := by
    rcases ha_part with ha11 | ha21
    · have ha1 : G.dist a (x' 1) = 1 := by rw [mem_distLayer] at ha11; omega
      have htri : G.dist a (x' 2) ≤ G.dist a (x' 1) + G.dist (x' 1) (x' 2) :=
        hndb.connected.dist_triangle
      rw [ha1, dist_eq_one_iff_adj.mpr h12] at htri; omega
    · have ha1 : G.dist a (x' 1) = 2 := by rw [mem_distLayer] at ha21; omega
      have ha_not_cl : a ∉ G.closerSet (x' 1) (x' 2) := by
        rw [h12_eq]; rintro ((rfl | rfl) | ⟨hq, _⟩)
        · exact ha.ne rfl
        · exact hax1 rfl
        · rw [mem_distLayer] at hq; omega
      rw [hndb.connected.mem_closerSet_iff] at ha_not_cl; omega
  have ha_not_cl23 : a ∉ G.closerSet (x' 2) (x' 3) := by
    rw [← hw23]; rintro (rfl | rfl | rfl | haz') <;> simp_all
  rw [hndb.connected.mem_closerSet_iff] at ha_not_cl23; omega

private lemma six_reg_diam_three_contradiction (hreg : G.IsRegularOfDegree 6)
    (hdiam : G.diam = 3) (hndb : G.IsNicelyDistanceBalancedWith 4) : False := by
  have : Nonempty V := hndb.connected.nonempty
  have huniq : ∀ v : V, ∃! w : V, G.dist v w = 3 := fun v ↦ by
    obtain ⟨w₀, hw₀⟩ := exists_dist_eq_three_of_diam_eq_three hreg hdiam hndb v
    obtain ⟨x, hx, hx0, hxd⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected hw₀
    rcases valency_le_five_of_diam_ge_four_or_not_tight hreg hdiam (by decide) hndb hx with
      hk5 | ⟨-, -, hℓ2, _⟩
    · omega
    have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 3)).symm
    have hd12 := ncard_distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ2
    have hd23 : (distLayer G (x 1) (x 0) 2 3).ncard = 1 := by
      have ⟨_, hcl⟩ := ncard_closerSet_pair_distLayer hdiam hndb hreg h10
      rw [hd12] at hcl; omega
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hd23
    refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
    obtain ⟨x', hx', hx'0, hx'd⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected hw
    have hdist_x1_w : G.dist (x 1) w = 2 := by
      simpa [hx'd] using six_reg_geodesic_nb_dist_two hreg hdiam hndb x' hx' hx'0 (x 1)
        (hx0 ▸ h10.symm)
    have hw_mem : w ∈ distLayer G (x 1) (x 0) 2 3 := by
      rw [mem_distLayer, hx0, G.dist_comm (u := w) (v := v), G.dist_comm (u := w) (v := x 1)]
      exact ⟨by exact_mod_cast hdist_x1_w, by exact_mod_cast hw⟩
    have hw0_mem : w₀ ∈ distLayer G (x 1) (x 0) 2 3 := by
      rw [mem_distLayer, ← hxd, hx.dist_eq_of_ge (i := 3) (j := 1) (by decide) (le_refl _),
        hx.dist_eq_of_ge (i := 3) (j := 0) (by decide) (le_refl _)]
      norm_num
    rw [hc, Set.mem_singleton_iff] at hw_mem hw0_mem; exact hw_mem.trans hw0_mem.symm
  let φ : V → V := fun v ↦ (huniq v).exists.choose
  have hφ_dist : ∀ v : V, G.dist v (φ v) = 3 := fun v ↦ (huniq v).exists.choose_spec
  have hφ_eq : ∀ {v w : V}, G.dist v w = 3 → w = φ v := fun h ↦ (huniq _).unique h (hφ_dist _)
  have hφ_invol : ∀ v : V, φ (φ v) = v := fun v ↦
    (hφ_eq (by rw [G.dist_comm (u := φ v) (v := v), hφ_dist v])).symm
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨x, hx, -, -⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected (hφ_dist v₀)
  rcases valency_le_five_of_diam_ge_four_or_not_tight hreg hdiam (by decide) hndb hx with
    hk5 | ⟨-, -, hℓ2, hp1_eq⟩
  · omega
  obtain ⟨-, -, -, -, -, -, h12_12⟩ := six_reg_x1_x2_setup hreg hdiam hndb hx hℓ2 hp1_eq
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 3)
  have hd23_empty : distLayer G (x 1) (x 2) 2 3 = ∅ := by
    have ⟨_, hcl⟩ := ncard_closerSet_pair_distLayer hdiam hndb hreg h12
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have hφ2_dist : G.dist (φ (x 2)) (x 2) = 3 :=
    G.dist_comm (u := φ (x 2)) (v := x 2) ▸ hφ_dist (x 2)
  have htri : G.dist (φ (x 2)) (x 2) ≤ G.dist (φ (x 2)) (x 1) + G.dist (x 1) (x 2) :=
    hndb.connected.dist_triangle
  rw [hφ2_dist, dist_eq_one_iff_adj.mpr h12] at htri
  have hφ2_le3 : G.dist (φ (x 2)) (x 1) ≤ 3 :=
    hdiam ▸ dist_le_diam_of_finite hndb.connected (φ (x 2)) (x 1)
  have hφ2_ne2 : G.dist (φ (x 2)) (x 1) ≠ 2 := fun h2 ↦ by
    have hmem : φ (x 2) ∈ distLayer G (x 1) (x 2) 2 3 := by
      rw [mem_distLayer]; exact ⟨by exact_mod_cast h2, by exact_mod_cast hφ2_dist⟩
    rw [hd23_empty] at hmem; exact hmem
  have hφ2_eq3 : G.dist (x 1) (φ (x 2)) = 3 := by
    rw [G.dist_comm (u := x 1) (v := φ (x 2))]; omega
  have hx21 : x 2 = x 1 := by
    calc x 2 = φ (φ (x 2)) := (hφ_invol (x 2)).symm
      _ = φ (φ (x 1)) := by rw [hφ_eq hφ2_eq3]
      _ = x 1 := hφ_invol (x 1)
  exact h12.ne hx21.symm

/-- **Theorem 4.1 (``):** Let `G` be a finite `k`-regular graph with diameter `d ≥ 3`
that is nicely distance-balanced with index `d + 1`. Then `k = 3 ∨ k = 4 ∨ k = 5`. -/
theorem thm_4_1_valency {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (hd3 : 3 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    k = 3 ∨ k = 4 ∨ k = 5 := by
  have hk3 : 3 ≤ k := three_le_valency_of_ndb hreg hdiam hd3 hndb
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  rcases valency_le_five_of_diam_ge_four_or_not_tight hreg hdiam hd3 hndb hx with hk5 |
    ⟨rfl, rfl, -, -⟩
  · omega
  · exact absurd hndb (fun h ↦ six_reg_diam_three_contradiction hreg hdiam h)

end ValencyAndEccentricity

/-! ### 3. Diameter Bounds (Theorem 4.2) -/

section DiameterBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma cubic_mid_diag_ge1 {d : ℕ} (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1)
    (h1 : i - 1 ≠ geodesicExtraLevel G d x) (h2 : i ≠ geodesicExtraLevel G d x)
    (h3 : i + 1 ≠ geodesicExtraLevel G d x) :
    1 ≤ (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard := by
  have hsub := x_mid_subset_no_extra hndb hdiam hx hi3 hid h1 h2 h3
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [ncard_neighborSet_eq_deg hreg,
    geodesic_ncard_pair hx (i := i - 1) (j := i + 1) (by omega) (by omega) (by omega)] at hle
  omega

private lemma cubic_mid_adj_or_diag {d : ℕ} (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1) :
    G.Adj (x i) (geodesicExtraVert G d x) ∨
      1 ≤ (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard := by
  by_cases hadj : G.Adj (x i) (geodesicExtraVert G d x)
  · exact .inl hadj
  · right
    have hsub : G.neighborSet (x i) ⊆ {x (i - 1), x (i + 1)} ∪
        (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)) := fun z hz ↦ by
      rcases x_mid_subset hndb hdiam hx hi3 hid hz with (h | h | hzu) | hz'
      · simp [h]
      · simp [h]
      · exact absurd (Set.mem_singleton_iff.mp hzu ▸ hz) hadj
      · exact .inr hz'
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [ncard_neighborSet_eq_deg hreg,
      geodesic_ncard_pair hx (i := i - 1) (j := i + 1) (by omega) (by omega) (by omega)] at hle
    omega

private lemma four_reg_mid_diag_ge1 {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 4 ≤ k)
    (hdiam : G.diam = d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1) :
    k - 3 ≤ (G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)).ncard := by
  have hsub := x_mid_subset hndb hdiam hx hi3 hid
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hle3 : ({x (i - 1), x (i + 1), geodesicExtraVert G d x} : Set V).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (by
      have := Set.ncard_insert_le (x (i + 1)) {geodesicExtraVert G d x}
      rw [Set.ncard_singleton] at this; omega)
  rw [ncard_neighborSet_eq_deg hreg] at hle; omega

private lemma x_two_diag_ge1_of_cubic_ell3 {d : ℕ}
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V} (hx : IsGeodesicOfLength G d x)
    (hℓ : 4 ≤ geodesicExtraLevel G d x)
    (hu_mem : geodesicExtraVert G d x ∈ G.closerSet (x (d - 1)) (x d)) :
    1 ≤ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard := by
  have hinter := neighborSet_x_two_inter_eq_empty_of_extraVert_mem_closerSet_pred_diam
    hndb hdiam hd3 hx hu_mem
  have hx2_sub := x_two_subset_three_le hndb hdiam hd3 hx (by omega)
  have h23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) hd3 (by omega)
  rw [hinter, h23] at hx2_sub
  have hx2_sub' : G.neighborSet (x 2) ⊆
      {x 1, x 3} ∪ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) := fun z hz ↦ by
    rcases hx2_sub hz with ((h | h) | h) | h
    · exact .inl (.inl h)
    · exact absurd h (Set.notMem_empty z)
    · exact .inr h
    · exact .inl (.inr h)
  have hle := (Set.ncard_le_ncard hx2_sub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [G.ncard_neighborSet, hreg (x 2),
    geodesic_ncard_pair hx (i := 1) (j := 3) (by omega) hd3 (by decide)] at hle; omega

private lemma thm_4_2_i_ell_eq_two {d : ℕ} (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = d) (hd6 : 6 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1))
    {x : ℕ → V} (hx : IsGeodesicOfLength G d x) (hℓ2 : geodesicExtraLevel G d x = 2) : False := by
  set u := geodesicExtraVert G d x
  have hc4 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc5 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 5)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hc4 hc5
  have hdiag_345 : ∀ {j : ℕ}, 2 ≤ j → j < 4 →
      (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)).ncard = 0 := by
    intro j hj2 hj4
    have hsub : (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ)) ∪
        ((G.neighborSet (x 4) ∩ distLayer G (x 1) (x 0) 4 4) ∪
          (G.neighborSet (x 5) ∩ distLayer G (x 1) (x 0) 5 5)) ⊆
        geodesicSetA G d x ∪ geodesicSetB G d x := by
      rintro z (hz | (hz | hz))
      · exact .inl (mem_geodesicSetA.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, by omega⟩, hz.1, hz.2⟩)
      · exact .inl (mem_geodesicSetA.mpr ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz.1, hz.2⟩)
      · exact .inl (mem_geodesicSetA.mpr ⟨5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz.1, hz.2⟩)
    have hdj : Disjoint (G.neighborSet (x j) ∩ distLayer G (x 1) (x 0) (j : ℤ) (j : ℤ))
        ((G.neighborSet (x 4) ∩ distLayer G (x 1) (x 0) 4 4) ∪
          (G.neighborSet (x 5) ∩ distLayer G (x 1) (x 0) 5 5)) :=
      Disjoint.union_right
        ((disjoint_distLayer (fun h ↦ by have := (Prod.mk.inj h).1; omega)).mono
          Set.inter_subset_right Set.inter_subset_right)
        ((disjoint_distLayer (fun h ↦ by have := (Prod.mk.inj h).1; omega)).mono
          Set.inter_subset_right Set.inter_subset_right)
    have hd45 : Disjoint (G.neighborSet (x 4) ∩ distLayer G (x 1) (x 0) 4 4)
        (G.neighborSet (x 5) ∩ distLayer G (x 1) (x 0) 5 5) :=
      (disjoint_distLayer (by decide)).mono Set.inter_subset_right Set.inter_subset_right
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (prop_3_2_i hndb hdiam hx)
    rw [Set.ncard_union_eq hdj, Set.ncard_union_eq hd45] at hle; omega
  have hc3_zero := hdiag_345 (j := 3) (by omega) (by omega)
  have hu3 : G.Adj (x 3) u := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := 3)
    (by omega) (by omega)).resolve_right (by simp only [Nat.cast_ofNat] at hc3_zero ⊢; omega)
  have hu_mem : u ∈ G.closerSet (x (d - 1)) (x d) := by
    rw [hndb.connected.mem_closerSet_iff]
    have h1 : G.dist u (x (d - 1)) ≤ G.dist u (x 3) + G.dist (x 3) (x (d - 1)) :=
      hndb.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hu3.symm, hx.dist_eq (by omega) (by omega)] at h1
    have h2 : G.dist (x 0) (x d) ≤ G.dist (x 0) u + G.dist u (x d) := hndb.connected.dist_triangle
    rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := u), geodesicExtraVert_dist_zero] at h2
    omega
  have hinter := neighborSet_x_two_inter_eq_empty_of_extraVert_mem_closerSet_pred_diam
    hndb hdiam (by omega) hx hu_mem
  have hc2_zero : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard = 0 := by
    simpa using hdiag_345 (j := 2) (by omega) (by omega)
  have hx2_sub := x_two_subset_ell_two hndb hdiam (by omega) hx hℓ2
  rw [hinter] at hx2_sub
  have h2u : G.Adj (x 2) u := by
    by_contra hn2u
    have hx2_sub' : G.neighborSet (x 2) ⊆
        {x 1, x 3} ∪ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) := fun z hz ↦ by
      rcases hx2_sub hz with ((h | h) | h) | h
      · exact .inl h
      · rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ2] at h
        rcases h.2 with rfl | rfl <;>
          [exact absurd h.1 hn2u; exact absurd h.1 (G.loopless.irrefl (x 2))]
      · exact absurd h (Set.notMem_empty z)
      · exact .inr h
    have hle := (Set.ncard_le_ncard hx2_sub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [ncard_neighborSet_eq_deg hreg, hc2_zero,
      geodesic_ncard_pair hx (i := 1) (j := 3) (by omega) (by omega) (by decide)] at hle; omega
  have hpred : G.Adj u (x 1) := by simpa [hℓ2] using adj_geodesicExtraVert_pred_level hndb hdiam hx
  exact extra_adj_three_consec_contradiction hreg (by omega) hndb hx (j := 2)
    (by omega) (by omega) hpred h2u.symm hu3.symm

private lemma thm_4_2_i_ell_mid {d : ℕ} (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = d) (hd6 : 6 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1))
    {x : ℕ → V} (hx : IsGeodesicOfLength G d x)
    (hℓ4 : 4 ≤ geodesicExtraLevel G d x) (hℓd2 : geodesicExtraLevel G d x ≤ d - 2) : False := by
  set u := geodesicExtraVert G d x; set ℓ := geodesicExtraLevel G d x
  have hℓ3 : 3 ≤ ℓ := by omega
  have hpred : G.Adj u (x (ℓ - 1)) := adj_geodesicExtraVert_pred_level hndb hdiam hx
  have hnot_both : ¬ (G.Adj (x ℓ) u ∧ G.Adj (x (ℓ + 1)) u) := fun ⟨h1, h2⟩ ↦
    extra_adj_three_consec_contradiction hreg (by omega) hndb hx (j := ℓ)
      (by omega) (by omega) hpred h1.symm h2.symm
  have hnot_neither : G.Adj (x ℓ) u ∨ G.Adj (x (ℓ + 1)) u := by
    by_contra hnone; rw [not_or] at hnone
    have hcℓ := (cubic_mid_adj_or_diag hreg hdiam hndb hx (by omega) (by omega)).resolve_left
      hnone.1
    have hcℓ1 := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := ℓ + 1)
      (by omega) (by omega)).resolve_left hnone.2
    have hle := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := ℓ) (j := ℓ + 1)
      (by omega) (by omega) (by omega)
    omega
  have hu_mem : u ∈ G.closerSet (x (d - 1)) (x d) := by
    rw [hndb.connected.mem_closerSet_iff]
    have hud_ge : d - ℓ ≤ G.dist u (x d) := by
      have htri : G.dist (x 0) (x d) ≤ G.dist (x 0) u + G.dist u (x d) :=
        hndb.connected.dist_triangle
      rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := u), geodesicExtraVert_dist_zero] at htri
      omega
    by_cases huℓ1 : G.Adj (x (ℓ + 1)) u
    · have htri : G.dist u (x (d - 1)) ≤ G.dist u (x (ℓ + 1)) + G.dist (x (ℓ + 1)) (x (d - 1)) :=
        hndb.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr huℓ1.symm, hx.dist_eq (by omega) (by omega)] at htri; omega
    · have huℓ : G.Adj (x ℓ) u := hnot_neither.resolve_right huℓ1
      have hcℓ1 := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := ℓ + 1)
        (by omega) (by omega)).resolve_left huℓ1
      have hu_layer_empty : G.neighborSet u ∩
          (distLayer G (x 1) (x 0) (ℓ : ℤ) (ℓ : ℤ) ∪
            distLayer G (x 1) (x 0) (ℓ : ℤ) ((ℓ : ℤ) - 1)) = ∅ := by
        by_contra hemp; rw [← Set.not_nonempty_iff_eq_empty, not_not] at hemp
        obtain ⟨z, hz_u, hz_L⟩ := hemp
        obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 <
          (G.neighborSet (x (ℓ + 1)) ∩
            distLayer G (x 1) (x 0) ((ℓ + 1 : ℕ) : ℤ) ((ℓ + 1 : ℕ) : ℤ)).ncard)
        have hzw : z ≠ w := fun h ↦ by
          subst h; have hwL := mem_distLayer.mp hw.2
          rcases hz_L with hL | hL <;> { have hL' := mem_distLayer.mp hL; omega }
        have hsub : {z, w} ⊆ geodesicSetA G d x ∪ geodesicSetB G d x ∪
            (G.neighborSet u ∩ (distLayer G (x 1) (x 0) (ℓ : ℤ) (ℓ : ℤ) ∪
              distLayer G (x 1) (x 0) (ℓ : ℤ) ((ℓ : ℤ) - 1))) := by
          rintro q (rfl | rfl)
          · exact .inr ⟨hz_u, hz_L⟩
          · exact .inl (.inl (mem_geodesicSetA.mpr ⟨ℓ + 1,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw.1, hw.2⟩))
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hzw, prop_3_2_ii hndb hdiam hx hℓ3] at hle; omega
      have h2_sub : G.neighborSet u ⊆ {x (ℓ - 1), x ℓ, x (ℓ + 1)} ∪
          (G.neighborSet u ∩ distLayer G (x 1) (x 0) ((ℓ : ℤ) - 1) ((ℓ : ℤ) - 1)) := by
        intro z hz
        have h10 : G.Adj (x 1) (x 0) := (hx.adj (by omega : 0 < d)).symm
        have h2 := lemma_2_1_iii hndb.connected h10 (i := (ℓ : ℤ))
          (geodesicExtraVert_mem_distLayer hndb hdiam hx) hz
        rcases h2 with ((((h | h) | h) | h) | h) | h
        · rw [show (ℓ : ℤ) - 2 = ((ℓ - 1 : ℕ) : ℤ) - 1 by omega,
            show (ℓ : ℤ) - 1 = ((ℓ - 1 : ℕ) : ℤ) by omega] at h
          rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) h with
            rfl | rfl <;> [simp; exact absurd hz (G.loopless.irrefl u)]
        · exact .inr ⟨hz, h⟩
        · rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) h with
            rfl | rfl <;> [simp; exact absurd hz (G.loopless.irrefl u)]
        · exfalso; exact (hu_layer_empty ▸ ⟨hz, .inr h⟩ : z ∈ (∅ : Set V))
        · exfalso; exact (hu_layer_empty ▸ ⟨hz, .inl h⟩ : z ∈ (∅ : Set V))
        · have hm : z ∈ distLayer G (x 1) (x 0) (((ℓ + 1 : ℕ) : ℤ) - 1) ((ℓ + 1 : ℕ) : ℤ) := by
            simpa [Nat.cast_add] using h
          rcases mem_distLayer_one_zero_cases hndb hdiam hx (by omega) (by omega) hm with
            rfl | rfl <;> [simp; exact absurd hz (G.loopless.irrefl u)]
      have hu_xd_ge : d - ℓ + 1 ≤ G.dist u (x d) := by
        obtain ⟨p, hadj, hp_dist⟩ :=
          exists_adj_succ_of_ne hndb.connected (geodesicExtraVert_ne_x hndb hdiam hx le_rfl)
        have hp_ge : d - ℓ ≤ G.dist p (x d) := by
          rcases h2_sub hadj with (rfl | rfl | rfl) | ⟨_, hpL⟩
          · have := hx.dist_eq (i := ℓ - 1) (j := d) (by omega) le_rfl; omega
          · have := hx.dist_eq (i := ℓ) (j := d) (by omega) le_rfl; omega
          · exact absurd hadj.symm huℓ1
          · have htri : G.dist (x 0) (x d) ≤ G.dist (x 0) p + G.dist p (x d) :=
              hndb.connected.dist_triangle
            rw [hx.dist_endpoints, G.dist_comm (u := x 0) (v := p)] at htri
            have hp0 : (G.dist p (x 0) : ℤ) = (ℓ : ℤ) - 1 := (mem_distLayer.mp hpL).2
            omega
        have hu_xd : 1 + G.dist p (x d) = G.dist u (x d) := hp_dist
        omega
      have htri : G.dist u (x (d - 1)) ≤ G.dist u (x ℓ) + G.dist (x ℓ) (x (d - 1)) :=
        hndb.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr huℓ.symm, hx.dist_eq (by omega) (by omega)] at htri; omega
  have hc2_ge1 := x_two_diag_ge1_of_cubic_ell3 hreg hdiam (by omega) hndb hx hℓ4 hu_mem
  by_cases h1 : G.Adj (x ℓ) u
  · have h2 : ¬ G.Adj (x (ℓ + 1)) u := fun h ↦ hnot_both ⟨h1, h⟩
    have hc := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := ℓ + 1)
      (by omega) (by omega)).resolve_left h2
    have hle := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 2) (j := ℓ + 1)
      (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hle; omega
  · have hc := (cubic_mid_adj_or_diag hreg hdiam hndb hx (by omega) (by omega)).resolve_left h1
    have hle := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 2) (j := ℓ)
      (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hle; omega

/-- **Theorem 4.2(i) (``):** If `G` is finite `3`-regular with `G.diam = d ≥ 3`
and `G.IsNicelyDistanceBalancedWith (d + 1)`, then `d = 3 ∨ d = 4 ∨ d = 5`. -/
theorem thm_4_2_i {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    d = 3 ∨ d = 4 ∨ d = 5 := by
  by_contra hnot; have hd6 : 6 ≤ d := by omega
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  set u := geodesicExtraVert G d x; set ℓ := geodesicExtraLevel G d x
  have h2ℓ : 2 ≤ ℓ := two_le_geodesicExtraLevel hndb hdiam hx
  have hpred : G.Adj u (x (ℓ - 1)) := adj_geodesicExtraVert_pred_level hndb hdiam hx
  rcases eq_or_lt_of_le h2ℓ with hℓ2 | hℓ3
  · exact thm_4_2_i_ell_eq_two hreg hdiam hd6 hndb hx hℓ2.symm
  · rcases eq_or_lt_of_le (by omega : 3 ≤ ℓ) with hℓ3' | hℓ4
    · have hc5 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 5)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hc3_0 : (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3).ncard = 0 := by
        have h := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 3) (j := 5)
          (by omega) (by omega) (by omega)
        simp only [Nat.cast_ofNat] at h hc5; omega
      have hc4_0 : (G.neighborSet (x 4) ∩ distLayer G (x 1) (x 0) 4 4).ncard = 0 := by
        have h := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 4) (j := 5)
          (by omega) (by omega) (by omega)
        simp only [Nat.cast_ofNat] at h hc5; omega
      have hu3 := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := 3)
        (by omega) (by omega)).resolve_right (by simp only [Nat.cast_ofNat]; omega)
      have hu4 := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := 4)
        (by omega) (by omega)).resolve_right (by simp only [Nat.cast_ofNat]; omega)
      have hu2 : G.Adj u (x 2) := by simpa [show ℓ - 1 = 2 by omega] using hpred
      exact extra_adj_three_consec_contradiction hreg hd3 hndb hx (j := 3)
        (by omega) (by omega) hu2 hu3.symm hu4.symm
    · by_cases hℓd1 : ℓ = d - 1
      · have hc3 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 3)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hcd1_0 : (G.neighborSet (x (d - 1)) ∩
            distLayer G (x 1) (x 0) ((d - 1 : ℕ) : ℤ) ((d - 1 : ℕ) : ℤ)).ncard = 0 := by
          have h := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 3) (j := d - 1)
            (by omega) (by omega) (by omega)
          simp only [Nat.cast_ofNat] at h hc3; omega
        have hud1 := (cubic_mid_adj_or_diag hreg hdiam hndb hx (i := d - 1)
          (by omega) (by omega)).resolve_right (by omega)
        have hc22_0 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard = 0 := by
          have h := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 2) (j := 3)
            (by omega) (by omega) (by omega)
          simp only [Nat.cast_ofNat] at h hc3; omega
        have hc21_0 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 1).ncard = 0 := by
          have hsub : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 1) ∪
              (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3) ⊆
              geodesicSetA G d x ∪ geodesicSetB G d x ∪
                (G.neighborSet u ∩ (distLayer G (x 1) (x 0) (ℓ : ℤ) (ℓ : ℤ) ∪
                  distLayer G (x 1) (x 0) (ℓ : ℤ) ((ℓ : ℤ) - 1))) := by
            rintro z (hz | hz)
            · exact .inl (.inr (mem_geodesicSetB.mpr (.inl hz)))
            · exact .inl (.inl (mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                hz.1, hz.2⟩))
          have hd : Disjoint (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 1)
              (G.neighborSet (x 3) ∩ distLayer G (x 1) (x 0) 3 3) :=
            (disjoint_distLayer (by decide)).mono Set.inter_subset_right Set.inter_subset_right
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_union_eq hd, prop_3_2_ii hndb hdiam hx hℓ3] at hle
          simp only [Nat.cast_ofNat] at hc3; omega
        have hx2_11 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 1).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hx2_sub := x_two_subset_three_le hndb hdiam hd3 hx hℓ3
          have h23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
            simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) hd3
              (by omega)
          have hinter : G.neighborSet (x 2) ∩
              (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) = ∅ := by
            rw [Set.inter_union_distrib_left, hemp, Set.empty_union,
              (Set.ncard_eq_zero (Set.toFinite _)).mp hc21_0]
          rw [hinter, h23, (Set.ncard_eq_zero (Set.toFinite _)).mp hc22_0] at hx2_sub
          have hx2_sub' : G.neighborSet (x 2) ⊆ {x 1, x 3} := fun z hz ↦ by
            rcases hx2_sub hz with ((h | h) | h) | h
            · exact .inl h
            · exact absurd h (Set.notMem_empty z)
            · exact absurd h (Set.notMem_empty z)
            · exact .inr h
          have hle := Set.ncard_le_ncard hx2_sub' (Set.toFinite _)
          rw [ncard_neighborSet_eq_deg hreg,
            geodesic_ncard_pair hx (i := 1) (j := 3) (by omega) hd3 (by decide)] at hle; omega
        obtain ⟨z, hz2, hz11⟩ := hx2_11
        have hz_cl := neighborSet_x_two_inter_subset_closerSet_pred_diam hndb.connected hd3 hx
          ⟨hz2, .inl hz11⟩
        have hud : G.Adj (x d) u := by
          by_contra hnud
          have hu_cl : u ∈ G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1)) := by
            refine ⟨?_, fun ⟨m, ⟨_, hmd⟩, hxm⟩ ↦
                geodesicExtraVert_ne_x hndb hdiam hx (by omega) hxm.symm⟩
            rw [hndb.connected.mem_closerSet_iff]
            have hud1_eq : G.dist u (x (d - 1)) = 1 := dist_eq_one_iff_adj.mpr hud1.symm
            have h2le : 2 ≤ G.dist u (x d) := dist_gt_one_of_not_adj hndb.connected
              (geodesicExtraVert_ne_x hndb hdiam hx le_rfl) (fun h ↦ hnud h.symm)
            omega
          obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (ncard_closerSet_pred_diam_sdiff hndb hdiam hx)
          have hzu : z = u := (by simpa [hw] using hz_cl : z = w).trans
            (by simpa [hw] using hu_cl : u = w).symm
          have hz0 : G.dist z (x 0) = 1 := by rw [mem_distLayer] at hz11; omega
          rw [hzu, geodesicExtraVert_dist_zero] at hz0; omega
        have hud2 : G.Adj u (x (d - 2)) := by
          simpa [show ℓ - 1 = d - 2 by omega] using hpred
        have hud' : G.Adj u (x (d - 1 + 1)) := (show d - 1 + 1 = d by omega) ▸ hud.symm
        exact extra_adj_three_consec_contradiction hreg hd3 hndb hx (j := d - 1)
          (by omega) (by omega) hud2 hud1.symm hud'
      · by_cases hℓd_eq : ℓ = d
        · have hc3 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 3)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have hc4 := cubic_mid_diag_ge1 hreg hdiam hndb hx (i := 4)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have hle := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 3) (j := 4)
            (by omega) (by omega) (by omega)
          simp only [Nat.cast_ofNat] at hc3 hc4 hle; omega
        · have hℓd2 : ℓ ≤ d - 2 := by
            have := geodesicExtraLevel_le_diam hndb hdiam (x := x); omega
          exact thm_4_2_i_ell_mid hreg hdiam hd6 hndb hx hℓ4 hℓd2

/-- **Theorem 4.2(ii) (``):** If `G` is finite `4`-regular with
`G.diam = d ≥ 3` and `G.IsNicelyDistanceBalancedWith (d + 1)`, then `d = 3 ∨ d = 4`. -/
theorem thm_4_2_ii {d : ℕ} (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : d = 3 ∨ d = 4 := by
  by_contra hnot; have hd5 : 5 ≤ d := by omega
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  have h2ℓ : 2 ≤ geodesicExtraLevel G d x := two_le_geodesicExtraLevel hndb hdiam hx
  have hc3 := four_reg_mid_diag_ge1 hreg le_rfl hdiam hndb hx (i := 3) (by omega) (by omega)
  rcases eq_or_lt_of_le h2ℓ with hℓ2 | hℓ3
  · have h4_sub := x_mid_subset_no_extra hndb hdiam hx (i := 4) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hle4 := (Set.ncard_le_ncard h4_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [ncard_neighborSet_eq_deg hreg,
      geodesic_ncard_pair hx (i := 4 - 1) (j := 4 + 1) (by omega) (by omega) (by decide)] at hle4
    have h34 := ncard_diag_add_le_two hndb hdiam hx (i := 3) (j := 4) (by omega) (by omega)
      (by omega)
    simp only [Nat.cast_ofNat] at hc3 hle4 h34; omega
  · have hc4 := four_reg_mid_diag_ge1 hreg le_rfl hdiam hndb hx (i := 4) (by omega) (by omega)
    have h34 := ncard_diag_add_le_one_of_three_le hndb hdiam hx hℓ3 (i := 3) (j := 4)
      (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hc3 hc4 h34; omega

/-- **Theorem 4.2(iii) (``):** If `G` is finite `5`-regular with
`G.diam = d ≥ 3` and `G.IsNicelyDistanceBalancedWith (d + 1)`, then `d = 3`. -/
theorem thm_4_2_iii {d : ℕ} (hreg : G.IsRegularOfDegree 5) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : d = 3 := by
  by_contra hnot; have hd4 : 4 ≤ d := by omega
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  have h2ℓ : 2 ≤ geodesicExtraLevel G d x := two_le_geodesicExtraLevel hndb hdiam hx
  have hℓlt4 : geodesicExtraLevel G d x < 4 := by
    by_contra h4le
    exact absurd (valency_le_four_of_four_le_ell hreg hdiam hd3 hndb hx (not_lt.mp h4le))
      (by omega)
  have hc3 := four_reg_mid_diag_ge1 hreg (by decide) hdiam hndb hx (i := 3) (by omega) (by omega)
  rcases eq_or_lt_of_le h2ℓ with hℓ2 | hℓ3
  · have hx2_sub := x_two_subset_ell_two hndb hdiam hd3 hx hℓ2.symm
    have hinter12 : G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 2 ⊆
        {geodesicExtraVert G d x} := by
      intro w ⟨hw, hL⟩
      rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ2.symm] at hL
      rcases hL with rfl | rfl <;> [rfl; exact absurd hw (G.loopless.irrefl (x 2))]
    have hc12 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 1 2).ncard ≤ 1 :=
      (Set.ncard_le_ncard hinter12 (Set.toFinite _)).trans (by simp)
    have hp1 := prop_3_1_ii hndb hdiam hd3 hx
    have hle := (Set.ncard_le_ncard hx2_sub (Set.toFinite _)).trans (ncard_union4_le _ _ _ _)
    rw [ncard_neighborSet_eq_deg hreg,
      geodesic_ncard_pair hx (i := 1) (j := 3) (by omega) hd3 (by decide)] at hle
    have h23 := ncard_diag_add_le_two hndb hdiam hx (i := 2) (j := 3) (by omega) (by omega)
      (by omega)
    simp only [Nat.cast_ofNat] at hc3 h23; omega
  · have h3_le := ncard_diag_le_one_of_three_le hndb hdiam hx hℓ3 (i := 3) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hc3 h3_le; omega

/-- **Theorem 4.2 (``):** Combined diameter bounds for finite `k`-regular graphs
with `G.diam = d ≥ 3` and `G.IsNicelyDistanceBalancedWith (d + 1)`:
- (i) `k = 3 → d = 3 ∨ d = 4 ∨ d = 5`,
- (ii) `k = 4 → d = 3 ∨ d = 4`,
- (iii) `k = 5 → d = 3`. -/
theorem thm_4_2_diameter {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (hd3 : 3 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    (k = 3 → d = 3 ∨ d = 4 ∨ d = 5) ∧ (k = 4 → d = 3 ∨ d = 4) ∧ (k = 5 → d = 3) :=
  ⟨fun h ↦ thm_4_2_i (h ▸ hreg) hdiam hd3 hndb,
   fun h ↦ thm_4_2_ii (h ▸ hreg) hdiam hd3 hndb,
   fun h ↦ thm_4_2_iii (h ▸ hreg) hdiam hd3 hndb⟩

end DiameterBounds

/-! ### 4. Nonemptiness of `D^2_3(x, y)` and `D^3_2(x, y)` at Diameter 3 (Proposition 4.4) -/

section NonemptyTwoThree

variable {V : Type*} {G : SimpleGraph V}

private lemma closerSet_two_two_adj_sub {x y z w : V} (hndb : G.IsNicelyDistanceBalancedWith 4)
    (hz : z ∈ distLayer G x y 3 3) (hw : w ∈ distLayer G x y 2 2) :
    {x, y, w} ⊆ G.closerSet w z := by
  have hzL := mem_distLayer.mp hz; have hwL := mem_distLayer.mp hw
  rintro v (rfl | rfl | rfl)
  · exact mem_closerSet_of_dist_lt hndb.connected (by
      rw [G.dist_comm (u := v) (v := w), G.dist_comm (u := v) (v := z)]; omega)
  · exact mem_closerSet_of_dist_lt hndb.connected (by
      rw [G.dist_comm (u := v) (v := w), G.dist_comm (u := v) (v := z)]; omega)
  · exact self_mem_closerSet_of_ne (fun h ↦ by subst h; omega)

private lemma mem_closerSet_of_adj_12_21 {x y z w p : V}
    (hndb : G.IsNicelyDistanceBalancedWith 4) (hz : z ∈ distLayer G x y 3 3)
    (hwp : G.Adj w p) (hp : p ∈ distLayer G x y 1 2 ∪ distLayer G x y 2 1) :
    p ∈ G.closerSet w z := by
  have hzL := mem_distLayer.mp hz
  rw [hndb.connected.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hwp.symm]
  rcases hp with hp12 | hp21
  · have hpL := mem_distLayer.mp hp12
    have htri : G.dist z x ≤ G.dist z p + G.dist p x := hndb.connected.dist_triangle
    rw [G.dist_comm (u := z) (v := p)] at htri; omega
  · have hpL := mem_distLayer.mp hp21
    have htri : G.dist z y ≤ G.dist z p + G.dist p y := hndb.connected.dist_triangle
    rw [G.dist_comm (u := z) (v := p)] at htri; omega

private lemma exists_adj_of_dist_two {x y w : V} (hconn : G.Connected) (hxy : G.Adj x y)
    (hw : w ∈ distLayer G x y 2 2) :
    (∃ p ∈ G.neighborSet w, p ∈ distLayer G x y 1 1 ∪ distLayer G x y 1 2) ∧
      (∃ q ∈ G.neighborSet w, q ∈ distLayer G x y 1 1 ∪ distLayer G x y 2 1) := by
  have hwL := mem_distLayer.mp hw
  have hw2x : G.dist w x = 2 := by omega
  have hw2y : G.dist w y = 2 := by omega
  have hex : ∀ {a b : V}, G.dist w a = 2 → G.dist w b = 2 → G.Adj a b →
      ∃ p ∈ G.neighborSet w, p ∈ distLayer G a b 1 1 ∪ distLayer G a b 1 2 := by
    intro a b hwa hwb hab
    obtain ⟨p, hadj, hp_dist⟩ := exists_adj_succ_of_ne hconn (a := w) (b := a)
      (fun h ↦ by rw [h] at hwa; simp at hwa)
    have hpa : G.dist p a = 1 := by omega
    have hpb_le : G.dist p b ≤ 2 := by
      have htri : G.dist p b ≤ G.dist p a + G.dist a b := hconn.dist_triangle
      rwa [hpa, dist_eq_one_iff_adj.mpr hab] at htri
    have hpb_ne0 : G.dist p b ≠ 0 := fun h0 ↦ by
      rw [← hconn.dist_eq_zero_iff.mp h0, G.dist_comm (u := w) (v := p),
        dist_eq_one_iff_adj.mpr hadj.symm] at hwb; omega
    refine ⟨p, hadj, ?_⟩
    interval_cases hpb : G.dist p b
    · contradiction
    · exact .inl (by rw [mem_distLayer]; exact ⟨by exact_mod_cast hpa, by exact_mod_cast hpb⟩)
    · exact .inr (by rw [mem_distLayer]; exact ⟨by exact_mod_cast hpa, by exact_mod_cast hpb⟩)
  refine ⟨hex hw2x hw2y hxy, ?_⟩
  obtain ⟨q, hqw, hq⟩ := hex hw2y hw2x hxy.symm
  rw [distLayer_comm G x y 1 1, distLayer_comm G x y 2 1] at hq
  exact ⟨q, hqw, hq⟩

private lemma five_distinct_in_closerSet_contradiction [Finite V] {x y z w p q : V}
    (hndb : G.IsNicelyDistanceBalancedWith 4) (hxy : G.Adj x y) (hz : z ∈ distLayer G x y 3 3)
    (hw : w ∈ distLayer G x y 2 2) (hwz : G.Adj w z) (hwp : G.Adj w p) (hwq : G.Adj w q)
    (hp12 : p ∈ distLayer G x y 1 2) (hq21 : q ∈ distLayer G x y 2 1) : False := by
  have hpq : p ≠ q := fun h ↦ Set.disjoint_left.mp
    (disjoint_distLayer (fun hd ↦ by cases hd)) hp12 (h ▸ hq21)
  have hsub : {x, y, w, p, q} ⊆ G.closerSet w z := by
    rintro v (rfl | rfl | hvw | hvp | hvq)
    · exact closerSet_two_two_adj_sub hndb hz hw (.inl rfl)
    · exact closerSet_two_two_adj_sub hndb hz hw (.inr (.inl rfl))
    · rw [hvw]; exact closerSet_two_two_adj_sub hndb hz hw (.inr (.inr rfl))
    · rw [hvp]; exact mem_closerSet_of_adj_12_21 hndb hz hwp (.inl hp12)
    · rw [hvq]; exact mem_closerSet_of_adj_12_21 hndb hz hwq (.inr hq21)
  have hwL := mem_distLayer.mp hw; have hpL := mem_distLayer.mp hp12
  have hqL := mem_distLayer.mp hq21
  have hw_ne_x : w ≠ x := fun h ↦ by subst h; simp at hwL
  have hw_ne_y : w ≠ y := fun h ↦ by subst h; simp at hwL
  have hp_not : p ∉ ({x, y, w} : Set V) := by
    rintro (rfl | rfl | hpw) <;> [simp at hpL; simp at hpL; exact hwp.ne hpw.symm]
  have hq_not : q ∉ ({x, y, w, p} : Set V) := by
    rintro (rfl | rfl | hqw | hqp) <;>
      [simp at hqL; simp at hqL; exact hwq.ne hqw.symm; exact hpq hqp.symm]
  have hcard : ({x, y, w, p, q} : Set V).ncard = 5 := by
    have hnot_w : w ∉ ({p, q} : Set V) := fun h ↦ by
      rcases h with rfl | rfl
      · exact hp_not (.inr (.inr rfl))
      · exact hq_not (.inr (.inr (.inl rfl)))
    have hnot_y : y ∉ ({w, p, q} : Set V) := fun h ↦ by
      rcases h with rfl | rfl | rfl
      · exact hw_ne_y rfl
      · exact hp_not (.inr (.inl rfl))
      · exact hq_not (.inr (.inl rfl))
    have hnot_x : x ∉ ({y, w, p, q} : Set V) := fun h ↦ by
      rcases h with rfl | rfl | rfl | rfl
      · exact hxy.ne rfl
      · exact hw_ne_x rfl
      · exact hp_not (.inl rfl)
      · exact hq_not (.inl rfl)
    rw [Set.ncard_insert_of_notMem hnot_x, Set.ncard_insert_of_notMem hnot_y,
      Set.ncard_insert_of_notMem hnot_w, Set.ncard_pair hpq]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, hndb.ncard_closerSet_eq hwz] at hle; omega

private lemma adj_unique_one_one_of_two_two_adj_z [Finite V] {x y z u w : V}
    (hndb : G.IsNicelyDistanceBalancedWith 4) (hxy : G.Adj x y)
    (hd11 : distLayer G x y 1 1 = {u}) (hz : z ∈ distLayer G x y 3 3)
    (hw : w ∈ distLayer G x y 2 2) (hwz : G.Adj w z) : G.Adj w u := by
  by_contra hnu
  obtain ⟨⟨p, hwp, hp⟩, ⟨q, hwq, hq⟩⟩ := exists_adj_of_dist_two hndb.connected hxy hw
  have hp12 : p ∈ distLayer G x y 1 2 := by
    rcases hp with hp11 | hp12
    · rw [hd11, Set.mem_singleton_iff] at hp11; exact absurd (hp11 ▸ hwp) hnu
    · exact hp12
  have hq21 : q ∈ distLayer G x y 2 1 := by
    rcases hq with hq11 | hq21
    · rw [hd11, Set.mem_singleton_iff] at hq11; exact absurd (hq11 ▸ hwq) hnu
    · exact hq21
  exact five_distinct_in_closerSet_contradiction hndb hxy hz hw hwz hwp hwq hp12 hq21

/-- **Proposition 4.4 (``):** In a finite `k`-regular graph with diameter `3` that
is nicely distance-balanced with index `4`, every edge `G.Adj x y` satisfies
`(distLayer G x y 2 3).ncard = (distLayer G x y 3 2).ncard` and
`(distLayer G x y 2 3).Nonempty`. -/
theorem prop_4_4_distLayer_two_three_nonempty [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x y : V} (hxy : G.Adj x y) :
    (distLayer G x y 2 3).ncard = (distLayer G x y 3 2).ncard ∧
      (distLayer G x y 2 3).Nonempty := by
  obtain ⟨hcard_eq, hcl_ab⟩ := ncard_closerSet_pair_distLayer hdiam hndb hreg hxy
  refine ⟨hcard_eq, ?_⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hemp_symm : distLayer G x y 3 2 = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (by rw [← hcard_eq, hemp, Set.ncard_empty])
  have h12_card : (distLayer G x y 1 2).ncard = 3 := by
    rw [hemp, Set.ncard_empty] at hcl_ab; omega
  have hdeg := degree_eq_one_add_ncard_distLayer hreg hxy; rw [h12_card] at hdeg
  have hk_vals := thm_4_1_valency hreg hdiam (by decide) hndb
  have hk45 : k = 4 ∨ k = 5 := by omega
  obtain ⟨z, hzx⟩ := exists_dist_eq_three_of_diam_eq_three hreg hdiam hndb x
  have hz_mem : z ∈ distLayer G x y 3 3 := by
    have htri : G.dist z x ≤ G.dist z y + G.dist y x := hndb.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxy.symm, G.dist_comm (u := z) (v := x)] at htri
    have hle3 : G.dist z y ≤ 3 := hdiam ▸ dist_le_diam_of_finite hndb.connected z y
    have hzy_ne2 : G.dist z y ≠ 2 := fun h2 ↦ by
      have hz32 : z ∈ distLayer G x y 3 2 := by
        rw [mem_distLayer, G.dist_comm (u := z) (v := x)]
        exact ⟨by exact_mod_cast hzx, by exact_mod_cast h2⟩
      rw [hemp_symm] at hz32; exact hz32
    rw [mem_distLayer, G.dist_comm (u := z) (v := x)]
    exact ⟨by exact_mod_cast hzx, by exact_mod_cast (by omega : G.dist z y = 3)⟩
  have hzL := mem_distLayer.mp hz_mem
  obtain ⟨w, hzw, hw_dist⟩ := exists_adj_succ_of_ne hndb.connected (a := z) (b := x)
    (fun h ↦ by rw [h] at hzx; simp at hzx)
  have hwz : G.Adj w z := hzw.symm
  have hwx : G.dist w x = 2 := by rw [G.dist_comm (u := z) (v := x)] at hw_dist; omega
  have hw_mem : w ∈ distLayer G x y 2 2 := by
    have htri1 : G.dist z y ≤ G.dist z w + G.dist w y := hndb.connected.dist_triangle
    have htri2 : G.dist w y ≤ G.dist w x + G.dist x y := hndb.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hzw] at htri1
    rw [hwx, dist_eq_one_iff_adj.mpr hxy] at htri2
    have hwy_ne3 : G.dist w y ≠ 3 := fun h3 ↦ by
      have hw23 : w ∈ distLayer G x y 2 3 := by
        rw [mem_distLayer]; exact ⟨by exact_mod_cast hwx, by exact_mod_cast h3⟩
      rw [hemp] at hw23; exact hw23
    rw [mem_distLayer]; exact ⟨by exact_mod_cast hwx, by omega⟩
  have hwL := mem_distLayer.mp hw_mem
  rcases hk45 with hk4 | hk5
  · have hd11_empty : distLayer G x y 1 1 = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    obtain ⟨⟨p, hwp, hp⟩, ⟨q, hwq, hq⟩⟩ := exists_adj_of_dist_two hndb.connected hxy hw_mem
    have hp12 : p ∈ distLayer G x y 1 2 := by
      rcases hp with hp11 | hp12 <;> [exact (hd11_empty ▸ hp11).elim; exact hp12]
    have hq21 : q ∈ distLayer G x y 2 1 := by
      rcases hq with hq11 | hq21 <;> [exact (hd11_empty ▸ hq11).elim; exact hq21]
    exact five_distinct_in_closerSet_contradiction hndb hxy hz_mem hw_mem hwz hwp hwq hp12 hq21
  · have hd11_card : (distLayer G x y 1 1).ncard = 1 := by omega
    obtain ⟨u, hu11⟩ := Set.ncard_eq_one.mp hd11_card
    have hwu : G.Adj w u := adj_unique_one_one_of_two_two_adj_z hndb hxy hu11 hz_mem hw_mem hwz
    have huL := mem_distLayer.mp (hu11 ▸ Set.mem_singleton u)
    have hux : G.Adj u x := dist_eq_one_iff_adj.mp (by omega)
    have hcl_wz_eq : G.closerSet w z = {x, y, u, w} := by
      have hu_cl : u ∈ G.closerSet w z := by
        rw [hndb.connected.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hwu.symm]
        have htri : G.dist z x ≤ G.dist z u + G.dist u x := hndb.connected.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hux, G.dist_comm (u := z) (v := u)] at htri; omega
      have hsub : {x, y, u, w} ⊆ G.closerSet w z := by
        rintro v (rfl | rfl | hvu | hvw)
        · exact closerSet_two_two_adj_sub hndb hz_mem hw_mem (.inl rfl)
        · exact closerSet_two_two_adj_sub hndb hz_mem hw_mem (.inr (.inl rfl))
        · rw [hvu]; exact hu_cl
        · rw [hvw]; exact closerSet_two_two_adj_sub hndb hz_mem hw_mem (.inr (.inr rfl))
      have hu_ne_y : u ≠ y := fun h ↦ by rw [h] at huL; simp at huL
      have hw_ne_x : w ≠ x := fun h ↦ by subst h; simp at hwL
      have hw_ne_y : w ≠ y := fun h ↦ by subst h; simp at hwL
      have hc4 : ({x, y, u, w} : Set V).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [hxy.ne, hux.ne', hw_ne_x.symm]),
          Set.ncard_insert_of_notMem (by simp [hu_ne_y.symm, hw_ne_y.symm]),
          Set.ncard_pair hwu.ne']
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hc4, hndb.ncard_closerSet_eq hwz])).symm
    have hw_layer_sub : G.neighborSet w \ {u, z} ⊆
        (distLayer G x y 2 2 ∪ distLayer G x y 3 3) ∩ G.neighborSet z := by
      intro v ⟨hwv, hv_not⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_not
      have hv_2 := lemma_2_1_ii hndb.connected hxy hw_mem hwv
      have hv_adj_z : G.Adj v z := by
        by_contra hnvz
        have hv_cl : v ∈ G.closerSet w z := by
          rw [hndb.connected.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hwv.symm]
          have := dist_gt_one_of_not_adj hndb.connected hv_not.2 hnvz; omega
        rw [hcl_wz_eq] at hv_cl
        rcases hv_cl with rfl | rfl | hvu | hvw
        · rw [dist_eq_one_iff_adj.mpr hwv] at hwL; omega
        · rw [dist_eq_one_iff_adj.mpr hwv] at hwL; omega
        · exact hv_not.1 hvu
        · exact hwv.ne (Set.mem_singleton_iff.mp hvw).symm
      have hv_not_12_21 : v ∉ distLayer G x y 1 2 ∪ distLayer G x y 2 1 := by
        intro hv12
        have htri1 : G.dist z x ≤ G.dist z v + G.dist v x := hndb.connected.dist_triangle
        have htri2 : G.dist z y ≤ G.dist z v + G.dist v y := hndb.connected.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hv_adj_z.symm] at htri1 htri2
        rcases hv12 with hv12 | hv21 <;> { have hvL := mem_distLayer.mp ‹_›; omega }
      refine ⟨?_, hv_adj_z.symm⟩
      rcases hv_2 with (((((h | h) | h) | h) | h) | h) | h
      · rw [show (2 : ℤ) - 1 = 1 by norm_num, hu11, Set.mem_singleton_iff] at h
        exact absurd h hv_not.1
      · exact absurd (.inl (by simpa using h)) hv_not_12_21
      · exact absurd (.inr (by simpa using h)) hv_not_12_21
      · exact .inl (by simpa using h)
      · rw [show (2 : ℤ) + 1 = 3 by norm_num, hemp] at h; exact absurd h id
      · rw [show (2 : ℤ) + 1 = 3 by norm_num, hemp_symm] at h; exact absurd h id
      · exact .inr (by simpa using h)
    have huz : u ≠ z := fun h ↦ by
      have hd := dist_eq_one_iff_adj.mpr hux; rw [h] at hd; omega
    have hrem_card : (G.neighborSet w \ {u, z}).ncard = 3 := by
      have hsub : {u, z} ⊆ G.neighborSet w := by
        rintro v (rfl | rfl) <;> [exact hwu; exact hwz]
      rw [Set.ncard_sdiff hsub, ncard_neighborSet_eq_deg hreg, Set.ncard_pair huz, hk5]
    have huwz_cl : {u, w, z} ⊆ G.closerSet u x := by
      rintro v (hvu | hvw | hvz)
      · rw [hvu]; exact self_mem_closerSet_of_ne hux.ne
      · rw [hvw]; exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := w) (v := u), dist_eq_one_iff_adj.mpr hwu.symm]; omega)
      · rw [hvz]; exact mem_closerSet_of_dist_lt hndb.connected (by
          have htri : G.dist z u ≤ G.dist z w + G.dist w u := hndb.connected.dist_triangle
          rw [dist_eq_one_iff_adj.mpr hwz.symm, dist_eq_one_iff_adj.mpr hwu] at htri; omega)
    have hcl_ux_sub : ∀ (S : Set V), S ⊆ G.neighborSet w \ {u, z} →
        S ⊆ G.closerSet u x → S.ncard ≤ 1 := fun S hS hS_cl ↦ by
      have hdisj : Disjoint ({u, w, z} : Set V) S := by
        rw [Set.disjoint_left]; rintro v (rfl | rfl | rfl) hv
        · exact (hS hv).2 (.inl rfl)
        · exact (hS hv).1.ne' rfl
        · exact (hS hv).2 (.inr rfl)
      have hc3 : ({u, w, z} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hwu.ne', huz]), Set.ncard_pair hwz.ne]
      have hle := Set.ncard_le_ncard (Set.union_subset huwz_cl hS_cl) (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj, hc3, hndb.ncard_closerSet_eq hux] at hle; omega
    have h33_le : ((G.neighborSet w \ {u, z}) ∩ distLayer G x y 3 3).ncard ≤ 1 :=
      hcl_ux_sub _ Set.inter_subset_left fun v ⟨hv_rem, hv33⟩ ↦
        mem_closerSet_of_dist_lt hndb.connected (by
          have htri : G.dist v u ≤ G.dist v w + G.dist w u := hndb.connected.dist_triangle
          rw [dist_eq_one_iff_adj.mpr hv_rem.1.symm, dist_eq_one_iff_adj.mpr hwu] at htri
          have hvL := mem_distLayer.mp hv33; omega)
    have h22_ge : 2 ≤ ((G.neighborSet w \ {u, z}) ∩ distLayer G x y 2 2).ncard := by
      have hsub_u : G.neighborSet w \ {u, z} ⊆
          ((G.neighborSet w \ {u, z}) ∩ distLayer G x y 2 2) ∪
            ((G.neighborSet w \ {u, z}) ∩ distLayer G x y 3 3) := fun v hv ↦ by
        rcases (hw_layer_sub hv).1 with h22 | h33
        · exact .inl ⟨hv, h22⟩
        · exact .inr ⟨hv, h33⟩
      have hle := (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [hrem_card] at hle; omega
    have h22_le : ((G.neighborSet w \ {u, z}) ∩ distLayer G x y 2 2).ncard ≤ 1 :=
      hcl_ux_sub _ Set.inter_subset_left fun v ⟨hv_rem, hv22⟩ ↦ by
        have hv_adj_z : G.Adj v z := ((hw_layer_sub hv_rem).2 : G.Adj z v).symm
        have hv_adj_u := adj_unique_one_one_of_two_two_adj_z hndb hxy hu11 hz_mem hv22 hv_adj_z
        exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := v) (v := u), dist_eq_one_iff_adj.mpr hv_adj_u.symm]
          have hvL := mem_distLayer.mp hv22; omega)
    omega

end NonemptyTwoThree

end Papers.arxiv_2105_10655
