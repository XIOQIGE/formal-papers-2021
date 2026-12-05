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

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dankelmann Minimum-Degree Background Bounds on Proximity Differences

This module formalizes the three Dankelmann minimum-degree background bounds on
$\rho(G) - \pi(G)$, $\mathrm{diam}(G) - \pi(G)$, and $\mathrm{rad}(G) - \pi(G)$ cited in
Section 1 of Dankelmann and Mafunda, *On the difference between proximity and other distance
parameters in triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`), under standard
Lean axioms.

## Main declarations

* `remoteness_sub_proximity_le_dankelmann`: upper bound on $\rho(G) - \pi(G)$ for connected
  graphs with minimum degree $\delta \ge 2$.
* `diam_sub_proximity_le_dankelmann`: upper bound on $\mathrm{diam}(G) - \pi(G)$ for connected
  graphs of order $n \ge 20$ and minimum degree $\delta \ge 2$.
* `radius_sub_proximity_le_dankelmann`: upper bound on $\mathrm{rad}(G) - \pi(G)$ for connected
  graphs with minimum degree $\delta < n / 4 - 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`), Section 1:
* `` (lines 170–174): `remoteness_sub_proximity_le_dankelmann`.
* `` (lines 176–180): `diam_sub_proximity_le_dankelmann`.
* `` (lines 182–186): `radius_sub_proximity_le_dankelmann`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Minimum-Degree Closed-Neighborhood Helper -/

section Helpers

private lemma exists_subset_closedNeighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ} (hmin : G.minDegree = δ) (x : V) :
    ∃ A : Finset V, (∀ w ∈ A, w ∈ G.closedNeighborSet x) ∧ #A = δ + 1 := by
  classical
  let S : Finset V := insert x (G.neighborFinset x)
  have hScard : δ + 1 ≤ #S := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree]
    have hx := hmin ▸ G.minDegree_le_degree x
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hScard
  refine ⟨A, fun w hw ↦ ?_, hAcard⟩
  rcases Finset.mem_insert.mp (hAsub hw) with rfl | hmem
  · exact G.self_mem_closedNeighborSet w
  · exact (G.mem_closedNeighborSet x w).mpr (Or.inr ((G.mem_neighborFinset x w).mp hmem))

end Helpers

/-! ### 2. Theorem 1.4: Remoteness minus Proximity with Minimum Degree (Dankelmann) -/

section RemotenessSubProximityDankelmann

/-- Upper bound for remoteness minus proximity on finite connected graphs with minimum degree
$\delta \ge 2$ (Dankelmann). -/
theorem remoteness_sub_proximity_le_dankelmann
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hdelta : 2 ≤ δ) (hconn : G.Connected)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    remoteness G - proximity G ≤ 3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3 := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := exists_avgDist_eq_remoteness G
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  let p : ℕ := G.dist v u
  have h1_le_n : 1 ≤ n := by rw [← hcard]; exact Fintype.card_pos
  have hden_pos : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  by_cases hp : p ≤ 2
  · have hdiff : avgDist G v - avgDist G u ≤ 2 := by
      rcases eq_or_lt_of_le h1_le_n with rfl | hn2
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        rw [Subsingleton.elim v u, sub_self]; norm_num
      · have hden : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        rw [avgDist_sub_avgDist, hcard, div_le_iff₀ hden]
        have hsum : (G.transmission v : ℤ) - G.transmission u ≤ 2 * ((n : ℤ) - 1) := by
          rw [SimpleGraph.transmission_def, SimpleGraph.transmission_def, Nat.cast_sum,
            Nat.cast_sum, ← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
          have hv0 : (G.dist v v : ℤ) - G.dist u v ≤ 0 := by simp
          have hrest : ∑ w ∈ Finset.univ.erase v, ((G.dist v w : ℤ) - G.dist u w) ≤
              ∑ _w ∈ Finset.univ.erase v, (2 : ℤ) :=
            Finset.sum_le_sum fun w _ ↦ by
              have := hconn.dist_triangle (u := v) (v := u) (w := w); dsimp [p] at hp; omega
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, hcard, nsmul_eq_mul] at hrest
          have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          linarith
        exact_mod_cast hsum
    have hnn : 0 ≤ 3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) := by positivity
    rw [← hv, ← hu]; linarith
  · obtain ⟨P, _, hPlen⟩ := hconn.exists_path_of_dist v u
    choose A hA_sub hA_card using fun i : Fin (p + 1) ↦
      exists_subset_closedNeighborSet G hmin (P.getVert i.val)
    let m : ℕ := (p - 3) / 6
    let I : Finset ℕ := Finset.range (m + 1)
    let f1 : ℕ → Finset V := fun i ↦ if hi : 3 * i ≤ p then A ⟨3 * i, by omega⟩ else ∅
    let f2 : ℕ → Finset V := fun i ↦ if hi : 3 * i ≤ p then A ⟨p - 3 * i, by omega⟩ else ∅
    have hf_disj_11 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f1 i) (f1 j) := fun i hi j hj hne ↦ by
      rw [Finset.mem_range] at hi hj
      have hi_le : 3 * i ≤ p := by omega
      have hj_le : 3 * j ≤ p := by omega
      dsimp only [f1]; split_ifs
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have hdp : G.dist (P.getVert (3 * i)) (P.getVert (3 * j)) =
            Int.natAbs ((3 * i : ℤ) - 3 * j) :=
          dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
        have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
        exact Set.disjoint_left.mp hdisj (hA_sub _ _ hx1) (hA_sub _ _ hx2)
    have hf_disj_22 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f2 i) (f2 j) := fun i hi j hj hne ↦ by
      rw [Finset.mem_range] at hi hj
      have hi_le : 3 * i ≤ p := by omega
      have hj_le : 3 * j ≤ p := by omega
      dsimp only [f2]; split_ifs
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have hdp : G.dist (P.getVert (p - 3 * i)) (P.getVert (p - 3 * j)) =
            Int.natAbs (((p - 3 * i : ℕ) : ℤ) - (p - 3 * j : ℕ)) :=
          dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
        have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
        exact Set.disjoint_left.mp hdisj (hA_sub _ _ hx1) (hA_sub _ _ hx2)
    have hf_disj_12 : ∀ i ∈ I, ∀ j ∈ I, Disjoint (f1 i) (f2 j) := fun i hi j hj ↦ by
      rw [Finset.mem_range] at hi hj
      have hi_le : 3 * i ≤ p := by omega
      have hj_le : 3 * j ≤ p := by omega
      dsimp only [f1, f2]; split_ifs
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have hdp : G.dist (P.getVert (3 * i)) (P.getVert (p - 3 * j)) =
            Int.natAbs ((3 * i : ℤ) - (p - 3 * j : ℕ)) :=
          dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
        have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
        exact Set.disjoint_left.mp hdisj (hA_sub _ _ hx1) (hA_sub _ _ hx2)
    let B₁ : Finset V := I.biUnion f1
    let B₂ : Finset V := I.biUnion f2
    have hB12_disj : Disjoint B₁ B₂ := by
      dsimp only [B₁, B₂]
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hf_disj_12 i hi j hj
    let B : Finset V := B₁ ∪ B₂
    have hB₁_card : #B₁ = (m + 1) * (δ + 1) := by
      rw [Finset.card_biUnion hf_disj_11]
      calc ∑ i ∈ I, #(f1 i) = ∑ _i ∈ I, (δ + 1) := Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_range] at hi
            have hi_le : 3 * i ≤ p := by omega
            dsimp only [f1]; split_ifs; exact hA_card _
        _ = (m + 1) * (δ + 1) := by simp [I]
    have hB₂_card : #B₂ = (m + 1) * (δ + 1) := by
      rw [Finset.card_biUnion hf_disj_22]
      calc ∑ i ∈ I, #(f2 i) = ∑ _i ∈ I, (δ + 1) := Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_range] at hi
            have hi_le : 3 * i ≤ p := by omega
            dsimp only [f2]; split_ifs; exact hA_card _
        _ = (m + 1) * (δ + 1) := by simp [I]
    have hB_card : #B = 2 * (m + 1) * (δ + 1) := by
      rw [Finset.card_union_of_disjoint hB12_disj, hB₁_card, hB₂_card]; ring
    have h2delta_le_n : 2 * (δ + 1) ≤ n := by
      have : #B ≤ n := hcard ▸ Finset.card_le_univ B
      rw [hB_card] at this; nlinarith [show 1 ≤ m + 1 by omega]
    have hB_lower : (p - 2) * (δ + 1) ≤ 3 * #B := by
      rw [hB_card]
      have hpm : p - 2 ≤ 6 * (m + 1) := by omega
      nlinarith only [hpm]
    have hdist_bnd : ∀ (k : Fin (p + 1)) (x : V), x ∈ A k →
        (G.dist v x : ℤ) ≤ k.val + 1 ∧ ((p - k.val : ℕ) : ℤ) - 1 ≤ G.dist u x := by
      intro k x hx
      have hdx : G.dist (P.getVert k.val) x ≤ 1 := by
        rcases (G.mem_closedNeighborSet _ _).mp (hA_sub k x hx) with rfl | hadj
        · simp
        · exact (G.dist_eq_one_iff_adj.mpr hadj).le
      have hvk : G.dist v (P.getVert k.val) = k.val :=
        dist_start_getVert_of_walk_length_eq_dist hPlen (by omega)
      have huk : G.dist u (P.getVert k.val) = p - k.val := by
        have := dist_end_getVert_of_walk_length_eq_dist hPlen (by omega : k.val ≤ P.length)
        rwa [hPlen] at this
      have htri_v := hconn.dist_triangle (u := v) (v := P.getVert k.val) (w := x)
      have htri_u := hconn.dist_triangle (u := P.getVert k.val) (v := x) (w := u)
      rw [G.dist_comm (u := P.getVert k.val) (v := u)] at htri_u
      rw [G.dist_comm (u := x) (v := u)] at htri_u
      omega
    have hB_sum_le : (totalDistOn G v B : ℤ) - totalDistOn G u B ≤ 2 * (#B : ℤ) := by
      rw [totalDistOn_union_disjoint G v hB12_disj (by simp [B]),
        totalDistOn_union_disjoint G u hB12_disj (by simp [B]),
        totalDistOn_biUnion_disjoint G v I f1 B₁ (fun i hi j hj hne ↦ hf_disj_11 i hi j hj hne)
          (by simp [B₁]),
        totalDistOn_biUnion_disjoint G v I f2 B₂ (fun i hi j hj hne ↦ hf_disj_22 i hi j hj hne)
          (by simp [B₂]),
        totalDistOn_biUnion_disjoint G u I f1 B₁ (fun i hi j hj hne ↦ hf_disj_11 i hi j hj hne)
          (by simp [B₁]),
        totalDistOn_biUnion_disjoint G u I f2 B₂ (fun i hi j hj hne ↦ hf_disj_22 i hi j hj hne)
          (by simp [B₂])]
      push_cast
      simp_rw [totalDistOn_def, Nat.cast_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hpair : ∀ i ∈ I,
          ((∑ x ∈ f1 i, (G.dist v x : ℤ)) + ∑ y ∈ f2 i, (G.dist v y : ℤ)) -
            ((∑ x ∈ f1 i, (G.dist u x : ℤ)) + ∑ y ∈ f2 i, (G.dist u y : ℤ)) ≤
              4 * ((δ : ℤ) + 1) := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hi_le : 3 * i ≤ p := by omega
        dsimp only [f1, f2]; split_ifs
        · have hv1 : (∑ x ∈ A ⟨3 * i, by omega⟩, (G.dist v x : ℤ)) ≤
              ((δ : ℤ) + 1) * (3 * i + 1) := by
            calc ∑ x ∈ A ⟨3 * i, by omega⟩, (G.dist v x : ℤ)
                ≤ ∑ _x ∈ A ⟨3 * i, by omega⟩, ((3 * (i : ℤ)) + 1) :=
                  Finset.sum_le_sum fun x hx ↦ by simpa using (hdist_bnd _ x hx).1
              _ = ((δ : ℤ) + 1) * (3 * i + 1) := by
                  simp [hA_card, mul_comm]
          have hv2 : (∑ y ∈ A ⟨p - 3 * i, by omega⟩, (G.dist v y : ℤ)) ≤
              ((δ : ℤ) + 1) * ((p - 3 * i : ℕ) + 1) := by
            calc ∑ y ∈ A ⟨p - 3 * i, by omega⟩, (G.dist v y : ℤ)
                ≤ ∑ _y ∈ A ⟨p - 3 * i, by omega⟩, (((p - 3 * i : ℕ) : ℤ) + 1) :=
                  Finset.sum_le_sum fun y hy ↦ by simpa using (hdist_bnd _ y hy).1
              _ = ((δ : ℤ) + 1) * ((p - 3 * i : ℕ) + 1) := by
                  simp [hA_card, mul_comm]
          have hu1 : ((δ : ℤ) + 1) * (((p - 3 * i : ℕ) : ℤ) - 1) ≤
              ∑ x ∈ A ⟨3 * i, by omega⟩, (G.dist u x : ℤ) := by
            calc ((δ : ℤ) + 1) * (((p - 3 * i : ℕ) : ℤ) - 1)
                = ∑ _x ∈ A ⟨3 * i, by omega⟩, (((p - 3 * i : ℕ) : ℤ) - 1) := by
                  simp [hA_card]; ring
              _ ≤ ∑ x ∈ A ⟨3 * i, by omega⟩, (G.dist u x : ℤ) :=
                  Finset.sum_le_sum fun x hx ↦ by simpa using (hdist_bnd _ x hx).2
          have hu2 : ((δ : ℤ) + 1) * (3 * (i : ℤ) - 1) ≤
              ∑ y ∈ A ⟨p - 3 * i, by omega⟩, (G.dist u y : ℤ) := by
            calc ((δ : ℤ) + 1) * (3 * (i : ℤ) - 1)
                = ∑ _y ∈ A ⟨p - 3 * i, by omega⟩, (3 * (i : ℤ) - 1) := by
                  simp [hA_card]; ring
              _ ≤ ∑ y ∈ A ⟨p - 3 * i, by omega⟩, (G.dist u y : ℤ) :=
                  Finset.sum_le_sum fun y hy ↦ by
                    have h := (hdist_bnd ⟨p - 3 * i, by omega⟩ y hy).2
                    dsimp only at h
                    rwa [show p - (p - 3 * i) = 3 * i by omega, Nat.cast_mul, Nat.cast_ofNat] at h
          zify [show 3 * i ≤ p by omega] at hv1 hv2 hu1 hu2 ⊢; linarith
      calc ∑ i ∈ I, ((∑ x ∈ f1 i, (G.dist v x : ℤ)) + ∑ x ∈ f2 i, (G.dist v x : ℤ) -
              (∑ x ∈ f1 i, (G.dist u x : ℤ) + ∑ x ∈ f2 i, (G.dist u x : ℤ)))
          ≤ ∑ _i ∈ I, (4 * ((δ : ℤ) + 1)) := Finset.sum_le_sum hpair
        _ = 2 * (#B : ℤ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hB_card]; push_cast; ring
    have hsplit_v := transmission_eq_totalDistOn_add_of_compl G v
      (X := B) (Y := Bᶜ) disjoint_compl_right (by simp)
    have hsplit_u := transmission_eq_totalDistOn_add_of_compl G u
      (X := B) (Y := Bᶜ) disjoint_compl_right (by simp)
    have hcompl_card : #Bᶜ = n - #B := by rw [Finset.card_compl, hcard]
    have hcompl_le : (totalDistOn G v Bᶜ : ℤ) - totalDistOn G u Bᶜ ≤
        (p : ℤ) * ((n : ℤ) - #B) := by
      rw [totalDistOn_def, totalDistOn_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      calc ∑ w ∈ Bᶜ, ((G.dist v w : ℤ) - G.dist u w)
          ≤ ∑ _w ∈ Bᶜ, (p : ℤ) := Finset.sum_le_sum fun w _ ↦ by
            have := hconn.dist_triangle (u := v) (v := u) (w := w); dsimp [p]; omega
        _ = (p : ℤ) * ((n : ℤ) - #B) := by
            rw [Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_comm,
              Nat.cast_sub (by rw [← hcard]; exact Finset.card_le_univ B)]
    have htr_z : 3 * ((G.transmission v : ℤ) - G.transmission u) ≤
        3 * (p : ℤ) * n - ((p : ℤ) - 2) ^ 2 * ((δ : ℤ) + 1) := by
      have h1 : (G.transmission v : ℤ) - G.transmission u ≤
          (p : ℤ) * n - ((p : ℤ) - 2) * #B := by linarith
      have h2 : ((p : ℤ) - 2) * ((δ : ℤ) + 1) ≤ 3 * (#B : ℤ) := by
        zify [show 2 ≤ p by omega] at hB_lower; exact hB_lower
      nlinarith only [h1, h2, show (0 : ℤ) ≤ (p : ℤ) - 2 by omega]
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      linarith
    rw [← hv, ← hu, avgDist_sub_avgDist, hcard, div_le_iff₀ hden]
    have hmul_z : 12 * ((δ : ℤ) + 1) * ((G.transmission v : ℤ) - G.transmission u) ≤
        9 * (n : ℤ) * (n - 1) + 36 * ((δ : ℤ) + 1) * (n - 1) := by
      have h2d : 2 * ((δ : ℤ) + 1) ≤ n := by exact_mod_cast h2delta_le_n
      have hd3 : (3 : ℤ) ≤ (δ : ℤ) + 1 := by exact_mod_cast (by omega : 3 ≤ δ + 1)
      have h6n : (6 : ℤ) ≤ n := by omega
      have hsq : 4 * ((δ : ℤ) + 1) * (3 * (p : ℤ) * n - ((p : ℤ) - 2) ^ 2 * ((δ : ℤ) + 1)) ≤
          24 * ((δ : ℤ) + 1) * n + 9 * n ^ 2 := by
        have h0 : 0 ≤ (2 * ((δ : ℤ) + 1) * ((p : ℤ) - 2) - 3 * n) ^ 2 := sq_nonneg _
        nlinarith only [h0]
      have hlin : 24 * ((δ : ℤ) + 1) * n + 9 * n ^ 2 ≤
          9 * n * (n - 1) + 36 * ((δ : ℤ) + 1) * (n - 1) := by
        nlinarith only [hd3, h6n]
      nlinarith only [htr_z, hd3, hsq, hlin]
    have hmul_r : 12 * ((δ : ℝ) + 1) * ((G.transmission v : ℝ) - G.transmission u) ≤
        12 * ((δ : ℝ) + 1) * ((3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3) * ((n : ℝ) - 1)) := by
      have hne : (δ : ℝ) + 1 ≠ 0 := hden_pos.ne'
      have heq : 12 * ((δ : ℝ) + 1) * ((3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3) * ((n : ℝ) - 1)) =
          9 * (n : ℝ) * ((n : ℝ) - 1) + 36 * ((δ : ℝ) + 1) * ((n : ℝ) - 1) := by
        field_simp; ring
      rw [heq]; exact_mod_cast hmul_z
    exact le_of_mul_le_mul_left hmul_r (by positivity)

end RemotenessSubProximityDankelmann

/-! ### 3. Theorem 1.5: Diameter minus Proximity with Minimum Degree (Dankelmann) -/

section DiamSubProximityDankelmann

/-- Upper bound for diameter minus proximity on finite connected graphs with order $n \ge 20$
and minimum degree $\delta \ge 2$ (Dankelmann). -/
theorem diam_sub_proximity_le_dankelmann
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hn : 20 ≤ n) (hdelta : 2 ≤ δ) (hconn : G.Connected)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (G.diam : ℝ) - proximity G ≤
      9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  let d : ℕ := G.diam
  obtain ⟨x₀, y₀, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨P, _, hPlen⟩ := hconn.exists_path_of_dist x₀ y₀
  have hPlen_d : P.length = d := hPlen.trans hxy
  choose A hA_sub hA_card using fun i : Fin (d + 1) ↦
    exists_subset_closedNeighborSet G hmin (P.getVert i.val)
  have hdelta_n : δ + 1 ≤ n := by
    rw [← hA_card ⟨0, Nat.zero_lt_succ d⟩, ← hcard]; exact Finset.card_le_univ _
  have hdiam_bnd : (d + 1) * (δ + 1) ≤ 3 * n := by
    let k : ℕ := d / 3
    let I : Finset ℕ := Finset.range (k + 1)
    let f : ℕ → Finset V := fun i ↦ if hi : 3 * i ≤ d then A ⟨3 * i, by omega⟩ else ∅
    have hf_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j) := fun i hi j hj hne ↦ by
      rw [Finset.mem_range] at hi hj
      have hi_le : 3 * i ≤ d := by omega
      have hj_le : 3 * j ≤ d := by omega
      dsimp only [f]; split_ifs
      · rw [Finset.disjoint_left]; intro w hw1 hw2
        have hdp : G.dist (P.getVert (3 * i)) (P.getVert (3 * j)) =
            Int.natAbs ((3 * i : ℤ) - 3 * j) :=
          dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
        have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
        exact Set.disjoint_left.mp hdisj (hA_sub _ _ hw1) (hA_sub _ _ hw2)
    have hcard_le : (k + 1) * (δ + 1) ≤ n := by
      have : #(I.biUnion f) ≤ n := hcard ▸ Finset.card_le_univ _
      rw [Finset.card_biUnion hf_disj] at this
      have hsum : ∑ i ∈ I, #(f i) = (k + 1) * (δ + 1) := by
        calc ∑ i ∈ I, #(f i) = ∑ _i ∈ I, (δ + 1) := Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.mem_range] at hi
              have hi_le : 3 * i ≤ d := by omega
              dsimp only [f]; split_ifs; exact hA_card _
          _ = (k + 1) * (δ + 1) := by simp [I]
      omega
    have hd3 : d + 1 ≤ 3 * (k + 1) := by omega
    nlinarith
  have htr_ge : ((δ : ℤ) + 1) * ((d : ℤ) - 2) * ((d : ℤ) + 4) ≤ 12 * (G.transmission u : ℤ) := by
    by_cases hd3 : d < 3
    · have : ((d : ℤ) - 2) * ((d : ℤ) + 4) ≤ 0 := by
        nlinarith [show (d : ℤ) ≤ 2 by omega, show (0 : ℤ) ≤ d by omega]
      nlinarith [show (0 : ℤ) ≤ (δ : ℤ) + 1 by omega, show (0 : ℤ) ≤ G.transmission u by omega]
    · push Not at hd3
      let m : ℕ := (d - 3) / 6
      let I : Finset ℕ := Finset.range (m + 1)
      let f1 : ℕ → Finset V := fun i ↦ if hi : 3 * i ≤ d then A ⟨3 * i, by omega⟩ else ∅
      let f2 : ℕ → Finset V := fun i ↦ if hi : 3 * i ≤ d then A ⟨d - 3 * i, by omega⟩ else ∅
      have hf_disj_11 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f1 i) (f1 j) := fun i hi j hj hne ↦ by
        rw [Finset.mem_range] at hi hj
        have hi_le : 3 * i ≤ d := by omega
        have hj_le : 3 * j ≤ d := by omega
        dsimp only [f1]; split_ifs
        · rw [Finset.disjoint_left]; intro w hw1 hw2
          have hdp : G.dist (P.getVert (3 * i)) (P.getVert (3 * j)) =
              Int.natAbs ((3 * i : ℤ) - 3 * j) :=
            dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
          have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
          exact Set.disjoint_left.mp hdisj (hA_sub _ _ hw1) (hA_sub _ _ hw2)
      have hf_disj_22 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f2 i) (f2 j) := fun i hi j hj hne ↦ by
        rw [Finset.mem_range] at hi hj
        have hi_le : 3 * i ≤ d := by omega
        have hj_le : 3 * j ≤ d := by omega
        dsimp only [f2]; split_ifs
        · rw [Finset.disjoint_left]; intro w hw1 hw2
          have hdp : G.dist (P.getVert (d - 3 * i)) (P.getVert (d - 3 * j)) =
              Int.natAbs (((d - 3 * i : ℕ) : ℤ) - (d - 3 * j : ℕ)) :=
            dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
          have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
          exact Set.disjoint_left.mp hdisj (hA_sub _ _ hw1) (hA_sub _ _ hw2)
      have hf_disj_12 : ∀ i ∈ I, ∀ j ∈ I, Disjoint (f1 i) (f2 j) := fun i hi j hj ↦ by
        rw [Finset.mem_range] at hi hj
        have hi_le : 3 * i ≤ d := by omega
        have hj_le : 3 * j ≤ d := by omega
        dsimp only [f1, f2]; split_ifs
        · rw [Finset.disjoint_left]; intro w hw1 hw2
          have hdp : G.dist (P.getVert (3 * i)) (P.getVert (d - 3 * j)) =
              Int.natAbs ((3 * i : ℤ) - (d - 3 * j : ℕ)) :=
            dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
          have hdisj := disjoint_closedNeighborSet_of_dist_ge_three hconn (by rw [hdp]; omega)
          exact Set.disjoint_left.mp hdisj (hA_sub _ _ hw1) (hA_sub _ _ hw2)
      let B₁ := I.biUnion f1
      let B₂ := I.biUnion f2
      have hB12 : Disjoint B₁ B₂ := by
        dsimp only [B₁, B₂]
        rw [Finset.disjoint_biUnion_left]
        intro i hi
        rw [Finset.disjoint_biUnion_right]
        exact fun j hj ↦ hf_disj_12 i hi j hj
      have htr_sub : ∑ i ∈ I, (totalDistOn G u (f1 i) + totalDistOn G u (f2 i)) ≤
          G.transmission u := by
        rw [Finset.sum_add_distrib,
          ← totalDistOn_biUnion_disjoint G u I f1 B₁ (fun i hi j hj hne ↦ hf_disj_11 i hi j hj hne)
            (by simp [B₁]),
          ← totalDistOn_biUnion_disjoint G u I f2 B₂ (fun i hi j hj hne ↦ hf_disj_22 i hi j hj hne)
            (by simp [B₂]),
          ← totalDistOn_union_disjoint G u (Z := B₁ ∪ B₂) hB12 (by simp [B₁, B₂])]
        exact totalDistOn_le_transmission G u _
      have hpair_ge : ∀ i ∈ I,
          ((δ : ℤ) + 1) * ((d : ℤ) - 6 * i - 2) ≤
            (totalDistOn G u (f1 i) : ℤ) + totalDistOn G u (f2 i) := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hi_le : 3 * i ≤ d := by omega
        dsimp only [f1, f2]; split_ifs
        · let S1 := A ⟨3 * i, by omega⟩
          let S2 := A ⟨d - 3 * i, by omega⟩
          have hmul : (((δ : ℤ) + 1) * (((δ : ℤ) + 1) * ((d : ℤ) - 6 * i - 2))) ≤
              ((δ : ℤ) + 1) * ((totalDistOn G u S1 : ℤ) + totalDistOn G u S2) := by
            have h1 : ∀ a ∈ S1, ∀ b ∈ S2, ((d : ℤ) - 6 * i - 2) ≤ G.dist u a + G.dist u b := by
              intro a ha b hb
              have hda : G.dist (P.getVert (3 * i)) a ≤ 1 := by
                rcases (G.mem_closedNeighborSet _ _).mp (hA_sub _ a ha) with rfl | hadj
                · simp
                · exact (G.dist_eq_one_iff_adj.mpr hadj).le
              have hdb : G.dist (P.getVert (d - 3 * i)) b ≤ 1 := by
                rcases (G.mem_closedNeighborSet _ _).mp (hA_sub _ b hb) with rfl | hadj
                · simp
                · exact (G.dist_eq_one_iff_adj.mpr hadj).le
              have hdp : G.dist (P.getVert (3 * i)) (P.getVert (d - 3 * i)) = d - 6 * i := by
                rw [dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)]; omega
              have ht1 := hconn.dist_triangle (u := P.getVert (3 * i)) (v := a) (w := b)
              have ht2 :=
                hconn.dist_triangle (u := P.getVert (3 * i)) (v := b) (w := P.getVert (d - 3 * i))
              have ht3 := hconn.dist_triangle (u := a) (v := u) (w := b)
              rw [G.dist_comm (u := b) (v := P.getVert (d - 3 * i))] at ht2
              rw [G.dist_comm (u := a) (v := u)] at ht3
              omega
            calc ((δ : ℤ) + 1) * (((δ : ℤ) + 1) * ((d : ℤ) - 6 * i - 2))
                = ∑ _a ∈ S1, ∑ _b ∈ S2, ((d : ℤ) - 6 * i - 2) := by
                  simp [S1, S2, hA_card]; ring
              _ ≤ ∑ a ∈ S1, ∑ b ∈ S2, ((G.dist u a : ℤ) + G.dist u b) :=
                  Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ h1 a ha b hb
              _ = ((δ : ℤ) + 1) * ((totalDistOn G u S1 : ℤ) + totalDistOn G u S2) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                    ← Finset.mul_sum, S1, S2, hA_card, totalDistOn_def, Nat.cast_sum]
                  push_cast; ring
          exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < (δ : ℤ) + 1)
      have hsum_I : ((δ : ℤ) + 1) * ((d : ℤ) - 2) * ((d : ℤ) + 4) ≤
          12 * ∑ i ∈ I, ((δ : ℤ) + 1) * ((d : ℤ) - 6 * i - 2) := by
        have hsum_lin : 2 * ∑ i ∈ I, ((d : ℤ) - 6 * (i : ℤ) - 2) =
            ((m : ℤ) + 1) * (2 * d - 6 * m - 4) := by
          have hconst : ∑ _i ∈ I, ((d : ℤ) - 2) = ((m : ℤ) + 1) * (d - 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          have hlin : ∑ i ∈ I, (i : ℤ) = (m * (m + 1) / 2 : ℕ) := by
            have h0 : ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) / 2 := by
              simpa [mul_comm] using Finset.sum_range_id (m + 1)
            change ∑ i ∈ Finset.range (m + 1), (i : ℤ) = _
            rw [← Nat.cast_sum, h0]
          have heven : 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = m * (m + 1) := by
            obtain ⟨p, hp⟩ := Nat.even_mul_succ_self m
            have hmul : m * (m + 1) = 2 * p := by rw [hp, two_mul]
            rw [hmul, Nat.mul_div_right _ (by decide)]; exact_mod_cast hmul.symm
          have hsplit : ∑ i ∈ I, ((d : ℤ) - 6 * (i : ℤ) - 2) =
              (∑ _i ∈ I, ((d : ℤ) - 2)) - 6 * ∑ i ∈ I, (i : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsplit, hconst, hlin]
          nlinarith only [heven]
        have hr_rem : (d : ℤ) - 3 = 6 * m + ((d - 3) % 6 : ℕ) := by
          have : d - 3 = 6 * m + (d - 3) % 6 := (Nat.div_add_mod (d - 3) 6).symm
          omega
        have hrem_bnd : (0 : ℤ) ≤ ((d - 3) % 6 : ℕ) ∧ (((d - 3) % 6 : ℕ) : ℤ) ≤ 5 := by
          exact ⟨by omega, by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt (d - 3) (by decide))⟩
        have h6 : ((d : ℤ) - 2) * ((d : ℤ) + 4) ≤ 6 * (((m : ℤ) + 1) * (2 * d - 6 * m - 4)) := by
          nlinarith
        rw [← Finset.mul_sum]
        nlinarith [show (0 : ℤ) ≤ (δ : ℤ) + 1 by omega]
      have htr_sum := Finset.sum_le_sum hpair_ge
      have htr_z : (∑ i ∈ I, (totalDistOn G u (f1 i) + totalDistOn G u (f2 i)) : ℤ) ≤
          G.transmission u := by exact_mod_cast htr_sub
      linarith
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← hu, avgDist_def, hcard, ← mul_div_cancel_right₀ (d : ℝ) hden.ne', ← sub_div,
    div_le_iff₀ hden]
  have hmul_r : 12 * ((δ : ℝ) + 1) * (((d : ℝ) * ((n : ℝ) - 1) - (G.transmission u : ℝ))) ≤
      12 * ((δ : ℝ) + 1) * ((9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ)) *
        ((n : ℝ) - 1)) := by
    have htr_r : ((δ : ℝ) + 1) * ((d : ℝ) - 2) * ((d : ℝ) + 4) ≤ 12 * (G.transmission u : ℝ) := by
      exact_mod_cast htr_ge
    have hc_r : (3 : ℝ) ≤ (δ : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ δ + 1)
    have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcn_r : (δ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hdelta_n
    have hcd_r : ((δ : ℝ) + 1) * ((d : ℝ) + 1) ≤ 3 * (n : ℝ) := by
      rw [mul_comm]; exact_mod_cast hdiam_bnd
    have heq : 12 * ((δ : ℝ) + 1) * ((9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) +
        (3 / 4 : ℝ) * (δ : ℝ)) * ((n : ℝ) - 1)) =
        27 * (n : ℝ) * ((n : ℝ) - 1) + 9 * ((δ : ℝ) + 1) * (δ : ℝ) * ((n : ℝ) - 1) := by
      have hne : (δ : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]
    let c : ℝ := (δ : ℝ) + 1
    let N : ℝ := (n : ℝ) - 1
    let D0 : ℝ := 3 * (n : ℝ) / c - 1
    have hD_le : (d : ℝ) ≤ D0 := by
      dsimp [D0, c]; rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
    have hD_nonneg : 0 ≤ (d : ℝ) := by positivity
    have hmono : 12 * N * (d : ℝ) - c * ((d : ℝ) - 2) * ((d : ℝ) + 4) ≤
        12 * N * D0 - c * (D0 - 2) * (D0 + 4) := by
      have hfac : (12 * N * D0 - c * (D0 - 2) * (D0 + 4)) -
          (12 * N * (d : ℝ) - c * ((d : ℝ) - 2) * ((d : ℝ) + 4)) =
          (D0 - d) * (12 * N - c * ((d : ℝ) + D0 + 2)) := by ring
      have hpos1 : 0 ≤ D0 - d := sub_nonneg.mpr hD_le
      have hpos2 : c * ((d : ℝ) + D0 + 2) ≤ 12 * N := by
        have h1 : c * (D0 + 1) = 3 * (n : ℝ) := by
          dsimp [D0]; have hne : c ≠ 0 := by linarith
          field_simp; ring
        have h2 : c * ((d : ℝ) + 1) ≤ 3 * (n : ℝ) := hcd_r
        linarith
      linarith [mul_nonneg hpos1 (sub_nonneg.mpr hpos2)]
    have hstep1 : 12 * c * ((d : ℝ) * N - (G.transmission u : ℝ)) ≤
        c * (12 * N * D0 - c * (D0 - 2) * (D0 + 4)) := by nlinarith
    have hstep2 : c * (12 * N * D0 - c * (D0 - 2) * (D0 + 4)) =
        36 * (n : ℝ) * N - 12 * c * N - 9 * (n : ℝ) ^ 2 + 9 * c ^ 2 := by
      dsimp [D0]; have hne : c ≠ 0 := by linarith
      field_simp; ring
    have hstep3 : 36 * (n : ℝ) * N - 12 * c * N - 9 * (n : ℝ) ^ 2 + 9 * c ^ 2 ≤
        27 * (n : ℝ) * N + 9 * c * (c - 1) * N := by
      have hN : N = (n : ℝ) - 1 := rfl
      have h1 : 9 * c ^ 2 ≤ 9 * c ^ 2 * N := by nlinarith only [hn_r, hc_r, hN]
      nlinarith only [h1, hN, hc_r, hn_r]
    linarith
  exact le_of_mul_le_mul_left hmul_r (by positivity)

end DiamSubProximityDankelmann

/-! ### 4. Theorem 1.6: Radius minus Proximity with Minimum Degree (Dankelmann) -/

section RadiusSubProximityDankelmann

private lemma exists_max_three_sep_layer {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Finset V) (x₀ : V) (hx₀ : x₀ ∈ S) :
    ∃ A : Finset V, A ⊆ S ∧ x₀ ∈ A ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 3 ≤ G.dist a b) ∧
      (∀ y ∈ S, ∃ a ∈ A, G.dist y a ≤ 2) := by
  classical
  have := Fintype.ofFinite V
  let fam : Finset (Finset V) :=
    S.powerset.filter (fun A ↦ x₀ ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 3 ≤ G.dist a b)
  have hmem0 : ({x₀} : Finset V) ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀),
      Finset.mem_singleton_self x₀, fun a ha b hb hne ↦ by
        rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne⟩
  obtain ⟨A, hAfam, hAmax⟩ := fam.exists_max_image Finset.card ⟨{x₀}, hmem0⟩
  have hA := Finset.mem_filter.mp hAfam
  refine ⟨A, Finset.mem_powerset.mp hA.1, hA.2.1, hA.2.2, fun y hyS ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hyA : y ∉ A := fun hy ↦ by have := hnone y hy; simp at this
  have hmem_ins : insert y A ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hyS, Finset.mem_powerset.mp hA.1⟩),
      Finset.mem_insert_of_mem hA.2.1, fun a ha b hb hne ↦ by
        rcases Finset.mem_insert.mp ha with rfl | haA <;>
          rcases Finset.mem_insert.mp hb with rfl | hbA
        · exact absurd rfl hne
        · exact hnone b hbA
        · rw [G.dist_comm]; exact hnone a haA
        · exact hA.2.2 a haA b hbA hne⟩
  have hcard_lt := hAmax (insert y A) hmem_ins
  rw [Finset.card_insert_of_notMem hyA] at hcard_lt
  omega

private lemma two_mul_sum_Icc_pred (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    2 * ∑ i ∈ Finset.Icc a b, (i - 1) = (b + 1 - a) * (a + b - 2) := by
  induction b with
  | zero =>
    have ha1 : a = 1 := by omega
    subst ha1; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt_b
      · rw [Finset.Icc_self, Finset.sum_singleton]
        have hb1 : b + 1 + 1 - (b + 1) = 1 := by omega
        have hb2 : b + 1 + (b + 1) - 2 = 2 * b := by omega
        rw [hb1, hb2]; omega
      · have ih' := ih (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), mul_add, ih']
        have h2ab : 2 ≤ a + b := by omega
        have hb1 : 2 * (b + 1 - 1) = 2 * b := by omega
        rw [hb1]
        zify [show 1 ≤ a by omega, show a ≤ b + 1 by omega, h2ab,
          show a ≤ b + 1 + 1 by omega, show 2 ≤ a + (b + 1) by omega]
        ring

/-- Upper bound for radius minus proximity on finite connected graphs with minimum degree
$\delta < n/4 - 1$ (Dankelmann). -/
theorem radius_sub_proximity_le_dankelmann
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hdelta_lt : (δ : ℝ) < (n : ℝ) / 4 - 1) (hconn : G.Connected)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (graphRadius G : ℝ) - proximity G ≤
      3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1)) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hn5 : 5 ≤ n := by
    have : (0 : ℝ) ≤ (δ : ℝ) := by positivity
    have : (4 : ℝ) < (n : ℝ) := by linarith
    by_contra hle; have h4 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
    linarith
  have h1_lt_n : 1 < Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1_lt_n
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  let r : ℕ := graphRadius G
  rcases le_or_gt r 1 with hr1 | hr2
  · have hprox : 1 ≤ proximity G := one_le_proximity_of_connected hconn (by omega)
    have hr_r : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
    have hpos : 0 ≤ 3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) +
        (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1)) := by positivity
    linarith
  · obtain ⟨uR, huR⟩ := G.exists_edist_eq_eccent_of_finite u
    let R : ℕ := G.dist u uR
    have hR_max : ∀ x : V, G.dist u x ≤ R := fun x ↦ by
      have h1 : (G.dist u x : ℕ∞) ≤ G.dist u uR := by
        rw [(hconn u x).coe_dist_eq_edist, (hconn u uR).coe_dist_eq_edist, huR]
        exact G.edist_le_eccent
      exact Nat.cast_le.mp h1
    have hrR : r ≤ R := by
      have h1 : (r : ℕ∞) ≤ G.eccent u := by
        rw [coe_graphRadius_of_connected hconn]; exact G.radius_le_eccent
      rw [← huR, ← (hconn u uR).coe_dist_eq_edist, Nat.cast_le] at h1
      exact h1
    obtain ⟨P, _, hPlen⟩ := hconn.exists_path_of_dist u uR
    let Nlay : ℕ → Finset V := fun i ↦ Finset.univ.filter (fun w ↦ G.dist u w = i)
    have hP_mem : ∀ i ≤ R, P.getVert i ∈ Nlay i := fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, dist_start_getVert_of_walk_length_eq_dist hPlen (hPlen ▸ hi)⟩
    choose A hA_sub hAx₀ hA_sep hA_max using fun i : Fin (R + 1) ↦
      exists_max_three_sep_layer G (Nlay i.val) (P.getVert i.val) (hP_mem i.val (by omega))
    let cN : V → Finset V := fun a ↦ insert a (G.neighborFinset a)
    have hcN_sub : ∀ a w, w ∈ cN a → w ∈ G.closedNeighborSet a := fun a w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · exact G.self_mem_closedNeighborSet w
      · exact (G.mem_closedNeighborSet a w).mpr (Or.inr ((G.mem_neighborFinset a w).mp hmem))
    have hcN_card : ∀ a : V, δ + 1 ≤ #(cN a) := fun a ↦ by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
        G.card_neighborFinset_eq_degree, ← hmin]
      have := G.minDegree_le_degree a; omega
    let cardA : ℕ → ℕ := fun i ↦ if hi : i ≤ R then #(A ⟨i, by omega⟩) else 0
    have hcardA_eq : ∀ (i : ℕ) (hi : i ≤ R), cardA i = #(A ⟨i, by omega⟩) := fun i hi ↦ by
      dsimp only [cardA]; split_ifs; rfl
    let B : ℕ → Finset V := fun i ↦ if hi : i ≤ R then (A ⟨i, by omega⟩).biUnion cN else ∅
    have hB_card : ∀ i ≤ R, (δ + 1) * cardA i ≤ #(B i) := fun i hi ↦ by
      dsimp only [B]; split_ifs
      rw [hcardA_eq i hi]
      have hdisj :
          ∀ a ∈ A ⟨i, by omega⟩, ∀ b ∈ A ⟨i, by omega⟩, a ≠ b → Disjoint (cN a) (cN b) :=
        fun a ha b hb hne ↦ Finset.disjoint_left.mpr fun w hwa hwb ↦ Set.disjoint_left.mp
          (disjoint_closedNeighborSet_of_dist_ge_three hconn (hA_sep _ a ha b hb hne))
          (hcN_sub a w hwa) (hcN_sub b w hwb)
      rw [Finset.card_biUnion hdisj]
      calc (δ + 1) * #(A ⟨i, by omega⟩)
          = ∑ _a ∈ A ⟨i, by omega⟩, (δ + 1) := by simp [mul_comm]
        _ ≤ ∑ a ∈ A ⟨i, by omega⟩, #(cN a) := Finset.sum_le_sum fun a _ ↦ hcN_card a
    have hB_dist : ∀ i ≤ R, ∀ w ∈ B i, i - 1 ≤ G.dist u w ∧ G.dist u w ≤ i + 1 := fun i hi w hw ↦ by
      dsimp only [B] at hw; split_ifs at hw
      rw [Finset.mem_biUnion] at hw
      obtain ⟨a, haA, hwa⟩ := hw
      have hda : G.dist u a = i := (Finset.mem_filter.mp (hA_sub _ haA)).2
      have hdw : G.dist a w ≤ 1 := by
        rcases (G.mem_closedNeighborSet a w).mp (hcN_sub a w hwa) with rfl | hadj
        · simp
        · exact (G.dist_eq_one_iff_adj.mpr hadj).le
      have ht1 := hconn.dist_triangle (u := u) (v := a) (w := w)
      have ht2 := hconn.dist_triangle (u := u) (v := w) (w := a)
      rw [G.dist_comm (u := w) (v := a)] at ht2
      omega
    have h3tr : (δ + 1) * ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i ≤ 3 * G.transmission u := by
      have hsum1 : (δ + 1) * ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i ≤
          ∑ i ∈ Finset.Icc 1 R, ∑ w ∈ B i, G.dist u w := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiR : i ≤ R := (Finset.mem_Icc.mp hi).2
        have hm := hB_card i hiR
        calc (δ + 1) * ((i - 1) * cardA i) = (i - 1) * ((δ + 1) * cardA i) := by ring
          _ ≤ (i - 1) * #(B i) := Nat.mul_le_mul_left (i - 1) hm
          _ = ∑ _w ∈ B i, (i - 1) := by simp [mul_comm]
          _ ≤ ∑ w ∈ B i, G.dist u w := Finset.sum_le_sum fun w hw ↦ (hB_dist i hiR w hw).1
      have hsum2 : ∑ i ∈ Finset.Icc 1 R, ∑ w ∈ B i, G.dist u w ≤ 3 * G.transmission u := by
        have hrew : ∑ i ∈ Finset.Icc 1 R, ∑ w ∈ B i, G.dist u w =
            ∑ w : V, (#((Finset.Icc 1 R).filter (fun i ↦ w ∈ B i))) * G.dist u w := by
          calc ∑ i ∈ Finset.Icc 1 R, ∑ w ∈ B i, G.dist u w
              = ∑ i ∈ Finset.Icc 1 R, ∑ w : V, (if w ∈ B i then G.dist u w else 0) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  have hfil : Finset.univ.filter (fun w ↦ w ∈ B i) = B i := by ext; simp
                  rw [← Finset.sum_filter (p := fun w ↦ w ∈ B i), hfil]
            _ = ∑ w : V, ∑ i ∈ Finset.Icc 1 R, (if w ∈ B i then G.dist u w else 0) :=
                Finset.sum_comm
            _ = ∑ w : V, (#((Finset.Icc 1 R).filter (fun i ↦ w ∈ B i))) * G.dist u w :=
                Finset.sum_congr rfl fun w _ ↦ by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rw [hrew, SimpleGraph.transmission_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        apply Nat.mul_le_mul_right
        let T3 : Finset ℕ := {G.dist u w - 1, G.dist u w, G.dist u w + 1}
        have hsub : (Finset.Icc 1 R).filter (fun i ↦ w ∈ B i) ⊆ T3 := fun i hi ↦ by
          obtain ⟨hiI, hwi⟩ := Finset.mem_filter.mp hi
          have hdi := hB_dist i (Finset.mem_Icc.mp hiI).2 w hwi
          simp only [T3, Finset.mem_insert, Finset.mem_singleton]; omega
        exact (Finset.card_le_card hsub).trans (by
          refine (Finset.card_insert_le _ _).trans ?_
          have h2 := Finset.card_insert_le (G.dist u w) ({G.dist u w + 1} : Finset ℕ)
          simp only [Finset.card_singleton] at h2; omega)
      exact hsum1.trans hsum2
    have hA_sum_ge : r ^ 2 + 5 - 4 * r ≤ ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i := by
      have hge1 : ∀ i ∈ Finset.Icc 1 R, 1 ≤ cardA i := fun i hi ↦ by
        rw [hcardA_eq i (Finset.mem_Icc.mp hi).2]; exact Finset.card_pos.mpr ⟨_, hAx₀ _⟩
      by_cases hcase : 3 * r ≤ 2 * R + 5
      · have h2sum : 2 * ∑ i ∈ Finset.Icc 1 R, (i - 1) = R * (R - 1) := by
          have := two_mul_sum_Icc_pred 1 R le_rfl (by omega)
          rw [Nat.add_sub_cancel, show 1 + R - 2 = R - 1 by omega] at this; exact this
        have h1 : ∑ i ∈ Finset.Icc 1 R, (i - 1) ≤ ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i :=
          Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_right _ (hge1 i hi)
        have h2 : 2 * (r ^ 2 + 5 - 4 * r) ≤ R * (R - 1) := by
          zify [show 4 * r ≤ r ^ 2 + 5 by nlinarith only [sq_nonneg ((r : ℤ) - 2)],
            show 1 ≤ R by omega]
          rcases le_or_gt r 4 with hr4 | hr5
          · interval_cases r <;> norm_num <;> nlinarith
          · nlinarith
        omega
      · push Not at hcase
        let c₁ : ℕ := R - r + 3
        let c₂ : ℕ := 2 * r - R - 3
        have hc1_le : 1 ≤ c₁ := by omega
        have hc2_le : c₂ ≤ R := by omega
        have hc12 : c₁ ≤ c₂ + 1 := by omega
        have hIsub : Finset.Icc c₁ c₂ ⊆ Finset.Icc 1 R := Finset.Icc_subset_Icc hc1_le hc2_le
        have hge2 : ∀ i ∈ Finset.Icc c₁ c₂, 2 ≤ cardA i := fun i hi ↦ by
          have hi1 : c₁ ≤ i := (Finset.mem_Icc.mp hi).1
          have hi2 : i ≤ c₂ := (Finset.mem_Icc.mp hi).2
          have hiR : i ≤ R := hi2.trans hc2_le
          rw [hcardA_eq i hiR]
          by_contra hlt2
          have hcard1 : #(A ⟨i, by omega⟩) = 1 := by
            have := hge1 i (hIsub hi); rw [hcardA_eq i hiR] at this; omega
          have hA_sing : A ⟨i, by omega⟩ = {P.getVert i} := by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            have hm := hAx₀ ⟨i, by omega⟩; rw [ha, Finset.mem_singleton] at hm; rw [ha, hm]
          have hmax_i : ∀ y ∈ Nlay i, G.dist y (P.getVert i) ≤ 2 := fun y hy ↦ by
            obtain ⟨a, ha, hda⟩ := hA_max ⟨i, by omega⟩ y hy
            rw [hA_sing, Finset.mem_singleton] at ha; rwa [← ha]
          have hc_le_R : c₁ ≤ R := by omega
          have hecc_lt : ∀ x : V, G.dist (P.getVert c₁) x ≤ r - 1 := fun x ↦ by
            by_cases hdx : G.dist u x ≤ i - 1
            · have huc : G.dist u (P.getVert c₁) = c₁ :=
                dist_start_getVert_of_walk_length_eq_dist hPlen (hPlen ▸ hc_le_R)
              have htri := hconn.dist_triangle (u := P.getVert c₁) (v := u) (w := x)
              rw [G.dist_comm (u := P.getVert c₁) (v := u)] at htri
              omega
            · push Not at hdx
              have hdx' : i ≤ G.dist u x := by omega
              obtain ⟨Q, _, hQlen⟩ := hconn.exists_path_of_dist u x
              let vi : V := Q.getVert i
              have hvi_lay : vi ∈ Nlay i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                dist_start_getVert_of_walk_length_eq_dist hQlen (by rw [hQlen]; exact hdx')⟩
              have hvi_close := hmax_i vi hvi_lay
              have hci : G.dist (P.getVert c₁) (P.getVert i) = i - c₁ := by
                rw [dist_getVert_natAbs_of_walk_length_eq_dist hPlen (hPlen ▸ hc_le_R)
                  (hPlen ▸ hiR)]; omega
              have hvix : G.dist vi x = G.dist u x - i := by
                have h := dist_end_getVert_of_walk_length_eq_dist (i := i) hQlen
                  (by rw [hQlen]; exact hdx')
                rw [hQlen, G.dist_comm] at h; exact h
              have hR_x := hR_max x
              have ht1 := hconn.dist_triangle (u := P.getVert c₁) (v := P.getVert i) (w := vi)
              have ht2 := hconn.dist_triangle (u := P.getVert c₁) (v := vi) (w := x)
              rw [G.dist_comm (u := P.getVert i) (v := vi)] at ht1
              omega
          have hrad_lt : r ≤ r - 1 := graphRadius_le_of_forall_dist_le hconn hecc_lt
          omega
        have hsum_split : ∑ i ∈ Finset.Icc 1 R, (i - 1) + ∑ i ∈ Finset.Icc c₁ c₂, (i - 1) ≤
            ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i := by
          have hsplit1 : ∑ i ∈ Finset.Icc 1 R, (i - 1) * cardA i =
              ∑ i ∈ Finset.Icc c₁ c₂, (i - 1) * cardA i +
                ∑ i ∈ (Finset.Icc 1 R) \ (Finset.Icc c₁ c₂), (i - 1) * cardA i :=
            (Finset.sum_sdiff hIsub).symm.trans (add_comm _ _)
          have hsplit2 : ∑ i ∈ Finset.Icc 1 R, (i - 1) =
              ∑ i ∈ Finset.Icc c₁ c₂, (i - 1) +
                ∑ i ∈ (Finset.Icc 1 R) \ (Finset.Icc c₁ c₂), (i - 1) :=
            (Finset.sum_sdiff hIsub).symm.trans (add_comm _ _)
          have ha1 : 2 * ∑ i ∈ Finset.Icc c₁ c₂, (i - 1) ≤
              ∑ i ∈ Finset.Icc c₁ c₂, (i - 1) * cardA i := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
              rw [mul_comm 2]; exact Nat.mul_le_mul_left (i - 1) (hge2 i hi)
          have ha2 : ∑ i ∈ (Finset.Icc 1 R) \ (Finset.Icc c₁ c₂), (i - 1) ≤
              ∑ i ∈ (Finset.Icc 1 R) \ (Finset.Icc c₁ c₂), (i - 1) * cardA i :=
            Finset.sum_le_sum fun i hi ↦
              Nat.le_mul_of_pos_right _ (hge1 i (Finset.sdiff_subset hi))
          omega
        have h2a : 2 * ∑ i ∈ Finset.Icc 1 R, (i - 1) = R * (R - 1) := by
          have := two_mul_sum_Icc_pred 1 R le_rfl (by omega)
          rw [Nat.add_sub_cancel, show 1 + R - 2 = R - 1 by omega] at this; exact this
        have h2b := two_mul_sum_Icc_pred c₁ c₂ hc1_le hc12
        have hquad_c2 : 2 * (r ^ 2 + 5 - 4 * r) ≤
            R * (R - 1) + (c₂ + 1 - c₁) * (c₁ + c₂ - 2) := by
          zify [show 1 ≤ R by omega, show c₁ ≤ c₂ + 1 by omega, show 2 ≤ c₁ + c₂ by omega,
            show 4 * r ≤ r ^ 2 + 5 by zify; nlinarith only [sq_nonneg ((r : ℤ) - 2)]]
          have hrR_z : (r : ℤ) ≤ R := by exact_mod_cast hrR
          have hc1_z : (c₁ : ℤ) = (R : ℤ) - r + 3 := by dsimp [c₁]; omega
          have hc2_z : (c₂ : ℤ) = 2 * (r : ℤ) - R - 3 := by dsimp [c₂]; omega
          rw [hc1_z, hc2_z]
          nlinarith [sq_nonneg ((R : ℤ) - r)]
        omega
    have htr_r_bnd : ((δ : ℝ) + 1) * ((r : ℝ) ^ 2 - 4 * (r : ℝ) + 5) ≤
        3 * (G.transmission u : ℝ) := by
      have h1 : (δ + 1) * (r ^ 2 + 5 - 4 * r) ≤ 3 * G.transmission u :=
        (Nat.mul_le_mul_left (δ + 1) hA_sum_ge).trans h3tr
      have hle4 : 4 * r ≤ r ^ 2 + 5 := by
        have : (4 : ℤ) * r ≤ (r : ℤ) ^ 2 + 5 := by nlinarith only [sq_nonneg ((r : ℤ) - 2)]
        exact_mod_cast this
      have hcast : (((δ + 1) * (r ^ 2 + 5 - 4 * r) : ℕ) : ℝ) =
          ((δ : ℝ) + 1) * ((r : ℝ) ^ 2 - 4 * (r : ℝ) + 5) := by
        rw [Nat.cast_mul, Nat.cast_sub hle4]
        push_cast; ring
      rw [← hcast]; exact_mod_cast h1
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith
    rw [← hu, avgDist_def, hcard, ← mul_div_cancel_right₀ (r : ℝ) hden.ne', ← sub_div,
      div_le_iff₀ hden]
    have hmul_r : 12 * ((δ : ℝ) + 1) * ((r : ℝ) * ((n : ℝ) - 1) - (G.transmission u : ℝ)) ≤
        12 * ((δ : ℝ) + 1) * ((3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) +
          (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1))) * ((n : ℝ) - 1)) := by
      let c : ℝ := (δ : ℝ) + 1
      let N : ℝ := (n : ℝ) - 1
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have heq : 12 * c * ((3 / (4 * c) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * c)) * N) =
          9 * (n : ℝ) * N + 3 * (8 * (δ : ℝ) + 5) * N := by
        have hne : c ≠ 0 := hc_pos.ne'
        field_simp; ring
      rw [heq]
      have hsq := sq_nonneg (2 * c * (r : ℝ) - 3 * N - 4 * c)
      nlinarith only [htr_r_bnd, hsq, show (n : ℝ) - 1 = N by rfl, show (δ : ℝ) + 1 = c by rfl]
    exact le_of_mul_le_mul_left hmul_r (by positivity)

end RadiusSubProximityDankelmann

end Papers.arxiv_2106_02500
