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
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remoteness, Diameter, and Proximity Bounds for Triangle-Free and $C_4$-Free Graphs

This module formalizes the Sections 3 and 4 bounds relating remoteness, diameter, and proximity
in finite connected triangle-free and $C_4$-free graphs in terms of order and minimum degree, from
Dankelmann and Mafunda, *On the difference between proximity and other distance parameters in
triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`), under standard Lean axioms.

## Main declarations

* `remoteness_sub_proximity_le_of_cliqueFree_three`: upper bound on $\rho(G) - \pi(G)$ for
  triangle-free graphs of order $n \ge 7$ and minimum degree $\delta \ge 3$.
* `remoteness_sub_proximity_le_of_cycleFour_free`: upper bound on $\rho(G) - \pi(G)$ for
  $C_4$-free graphs of order $n \ge 6$ and minimum degree $\delta \ge 3$.
* `proximity_ge_of_cliqueFree_three_diam`: lower bound on $\pi(G)$ in terms of order, minimum
  degree, and diameter for triangle-free graphs of order $n \ge 8$ and $\delta \ge 3$.
* `diam_sub_proximity_le_of_cliqueFree_three`: upper bound on $\mathrm{diam}(G) - \pi(G)$ for
  triangle-free graphs of order $n \ge 8$ and minimum degree $\delta \ge 3$.
* `proximity_ge_of_cycleFour_free_diam`: lower bound on $\pi(G)$ in terms of order, minimum
  degree, and diameter for $C_4$-free graphs of order $n \ge 8$ and $\delta \ge 3$.
* `diam_sub_proximity_le_of_cycleFour_free`: upper bound on $\mathrm{diam}(G) - \pi(G)$ for
  $C_4$-free graphs of order $n \ge 6$ and minimum degree $\delta \ge 3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`), Sections 3–4
(lines 247–746):
* Section 3, Theorem 3.1 (``, lines 253–257):
  `remoteness_sub_proximity_le_of_cliqueFree_three`.
* Section 3, Theorem 3.3 (``, lines 393–398):
  `remoteness_sub_proximity_le_of_cycleFour_free`.
* Section 4, Theorem 4.2 (``, lines 520–524):
  `proximity_ge_of_cliqueFree_three_diam`.
* Section 4, Corollary 4.3 (``, lines 623–628):
  `diam_sub_proximity_le_of_cliqueFree_three`.
* Section 4, Theorem 4.4 (``,
  lines 662–667): `proximity_ge_of_cycleFour_free_diam`.
* Section 4, Corollary 4.5 (``, lines 711–716):
  `diam_sub_proximity_le_of_cycleFour_free`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Distance, Transmission, and Diameter Helpers -/

section Helpers

-- Triangle inequality bound for transmission differences between two vertices.
private lemma transmission_sub_le_card_sub_one_mul_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v u : V) :
    G.transmission v ≤ G.transmission u + (Fintype.card V - 1) * G.dist v u := by
  classical
  rw [G.transmission_def, G.transmission_def]
  have hv_split :
      ∑ w : V, G.dist v w = G.dist v v + ∑ w ∈ Finset.univ.erase v, G.dist v w :=
    (Finset.add_sum_erase Finset.univ (fun w ↦ G.dist v w) (Finset.mem_univ v)).symm
  have hsum_erase :
      ∑ w ∈ Finset.univ.erase v, G.dist v w ≤
        ∑ w ∈ Finset.univ.erase v, (G.dist u w + G.dist v u) := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
    omega
  have hsum_add :
      ∑ w ∈ Finset.univ.erase v, (G.dist u w + G.dist v u) =
        (∑ w ∈ Finset.univ.erase v, G.dist u w) +
          (Finset.univ.erase v).card * G.dist v u := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hcard_erase : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hsub_u : ∑ w ∈ Finset.univ.erase v, G.dist u w ≤ ∑ w : V, G.dist u w :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset v Finset.univ)
  rw [hv_split, G.dist_self, zero_add]
  rw [hcard_erase] at hsum_add
  omega

-- When optimal remoteness and proximity vertices are within distance 4, ρ(G) - π(G) ≤ 4.
private lemma remoteness_sub_proximity_le_four_of_dist_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V)
    {u v : V} (hu : avgDist G u = proximity G) (hv : avgDist G v = remoteness G)
    (hdist : G.dist v u ≤ 4) : remoteness G - proximity G ≤ 4 := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
    linarith
  have htr : G.transmission v ≤ G.transmission u + (Fintype.card V - 1) * 4 := by
    have h1 := transmission_sub_le_card_sub_one_mul_dist hconn v u
    have h2 : (Fintype.card V - 1) * G.dist v u ≤ (Fintype.card V - 1) * 4 :=
      Nat.mul_le_mul_left _ hdist
    omega
  have hcast :
      (G.transmission v : ℝ) - (G.transmission u : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * 4 := by
    have htr' : ((G.transmission v : ℕ) : ℝ) ≤
        ((G.transmission u + (Fintype.card V - 1) * 4 : ℕ) : ℝ) := by exact_mod_cast htr
    have h1le : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one, Nat.cast_ofNat] at htr'
    linarith
  rw [← hv, ← hu, avgDist_sub_avgDist, div_le_iff₀ hpos]
  linarith

-- Splitting transmission difference over a subset B and its complement V \ B.
private lemma transmission_sub_le_of_packing {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v u : V) (B : Finset V) {r : ℤ}
    (hBdiff : |(totalDistOn G v B : ℤ) - (totalDistOn G u B : ℤ)| ≤ r * (#B : ℤ)) :
    (G.transmission v : ℝ) - (G.transmission u : ℝ) ≤
      (G.dist v u : ℝ) * (Fintype.card V : ℝ) - ((G.dist v u : ℝ) - (r : ℝ)) * (#B : ℝ) := by
  classical
  let C : Finset V := Finset.univ \ B
  have hdisj : Disjoint B C := disjoint_sdiff_self_right
  have huniv : (B : Set V) ∪ (C : Set V) = Set.univ := by
    ext x
    simp [C]
  have htr_v := transmission_eq_totalDistOn_add_of_compl G v hdisj huniv
  have htr_u := transmission_eq_totalDistOn_add_of_compl G u hdisj huniv
  have hcompl :
      (totalDistOn G v C : ℤ) - (totalDistOn G u C : ℤ) ≤
        (G.dist v u : ℤ) * ((Fintype.card V : ℤ) - (#B : ℤ)) := by
    rw [totalDistOn_def, totalDistOn_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ w ∈ C, (G.dist v w : ℤ) - (G.dist u w : ℤ) ≤ (G.dist v u : ℤ) :=
      fun w _ ↦ by
        have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
        omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : #C = Fintype.card V - #B := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    have hle : #B ≤ Fintype.card V := Finset.card_le_univ B
    have hcard_z : (#C : ℤ) = (Fintype.card V : ℤ) - (#B : ℤ) := by
      rw [hcard, Int.ofNat_sub hle]
    rw [hcard_z] at hsum
    linarith
  have h1 : (totalDistOn G v B : ℤ) - (totalDistOn G u B : ℤ) ≤ r * (#B : ℤ) :=
    (le_abs_self _).trans hBdiff
  have hz :
      (G.transmission v : ℤ) - (G.transmission u : ℤ) ≤
        (G.dist v u : ℤ) * (Fintype.card V : ℤ) - ((G.dist v u : ℤ) - r) * (#B : ℤ) := by
    rw [htr_v, htr_u, Nat.cast_add, Nat.cast_add]
    linarith
  have hr :
      ((G.transmission v : ℤ) - (G.transmission u : ℤ) : ℝ) ≤
        (((G.dist v u : ℤ) * (Fintype.card V : ℤ) - ((G.dist v u : ℤ) - r) * (#B : ℤ) : ℤ) :
          ℝ) := by
    exact_mod_cast hz
  push_cast at hr
  exact hr

-- Along a shortest walk P from v to u, vertices within distance r of P_j have d(v, x) near j.
private lemma dist_start_sub_abs_le_of_dist_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} {P : G.Walk v u} (hP : P.length = G.dist v u)
    {j r : ℕ} (hj : j ≤ P.length) {x : V} (hx : G.dist (P.getVert j) x ≤ r) :
    |(G.dist v x : ℤ) - (j : ℤ)| ≤ (r : ℤ) := by
  have hvj : G.dist v (P.getVert j) = j := dist_start_getVert_of_walk_length_eq_dist hP hj
  have h1 : G.dist v x ≤ G.dist v (P.getVert j) + G.dist (P.getVert j) x := hconn.dist_triangle
  have h2 : G.dist v (P.getVert j) ≤ G.dist v x + G.dist x (P.getVert j) := hconn.dist_triangle
  rw [G.dist_comm (u := x) (v := P.getVert j)] at h2
  rw [abs_le]
  omega

-- Symmetric bound for distance from the walk endpoint u = P_p.
private lemma dist_end_sub_abs_le_of_dist_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} {P : G.Walk v u} (hP : P.length = G.dist v u)
    {j r : ℕ} (hj : j ≤ P.length) {y : V} (hy : G.dist (P.getVert (P.length - j)) y ≤ r) :
    |(G.dist u y : ℤ) - (j : ℤ)| ≤ (r : ℤ) := by
  have hsub : P.length - j ≤ P.length := Nat.sub_le _ _
  have hu : G.dist u (P.getVert (P.length - j)) = j := by
    have h := dist_end_getVert_of_walk_length_eq_dist hP hsub
    omega
  have h1 : G.dist u y ≤
      G.dist u (P.getVert (P.length - j)) + G.dist (P.getVert (P.length - j)) y :=
    hconn.dist_triangle
  have h2 : G.dist u (P.getVert (P.length - j)) ≤
      G.dist u y + G.dist y (P.getVert (P.length - j)) := hconn.dist_triangle
  rw [G.dist_comm (u := y) (v := P.getVert (P.length - j))] at h2
  rw [abs_le]
  omega

-- Pairwise difference bound for totalDistOn between matched subsets X near P_j and Y near P_{p-j}.
private lemma totalDistOn_pair_diff_abs_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} {P : G.Walk v u} (hP : P.length = G.dist v u)
    {j r m : ℕ} (hj : j ≤ P.length) {X Y : Finset V} (hX : #X = m) (hY : #Y = m)
    (hX_dist : ∀ x ∈ X, G.dist (P.getVert j) x ≤ r)
    (hY_dist : ∀ y ∈ Y, G.dist (P.getVert (P.length - j)) y ≤ r) :
    |(totalDistOn G v X : ℤ) - (totalDistOn G u Y : ℤ)| ≤ 2 * (r : ℤ) * (m : ℤ) := by
  rw [totalDistOn_def, totalDistOn_def, Nat.cast_sum, Nat.cast_sum]
  have hX_sum : |∑ x ∈ X, ((G.dist v x : ℤ) - (j : ℤ))| ≤ (r : ℤ) * (m : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ X, |(G.dist v x : ℤ) - (j : ℤ)|
        ≤ ∑ _x ∈ X, (r : ℤ) :=
          Finset.sum_le_sum fun x hx ↦ dist_start_sub_abs_le_of_dist_le hconn hP hj (hX_dist x hx)
      _ = (r : ℤ) * (m : ℤ) := by rw [Finset.sum_const, hX, nsmul_eq_mul, mul_comm]
  have hY_sum : |∑ y ∈ Y, ((G.dist u y : ℤ) - (j : ℤ))| ≤ (r : ℤ) * (m : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y ∈ Y, |(G.dist u y : ℤ) - (j : ℤ)|
        ≤ ∑ _y ∈ Y, (r : ℤ) :=
          Finset.sum_le_sum fun y hy ↦ dist_end_sub_abs_le_of_dist_le hconn hP hj (hY_dist y hy)
      _ = (r : ℤ) * (m : ℤ) := by rw [Finset.sum_const, hY, nsmul_eq_mul, mul_comm]
  have hsum_eq :
      (∑ x ∈ X, (G.dist v x : ℤ)) - (∑ y ∈ Y, (G.dist u y : ℤ)) =
        (∑ x ∈ X, ((G.dist v x : ℤ) - (j : ℤ))) - (∑ y ∈ Y, ((G.dist u y : ℤ) - (j : ℤ))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hX, hY, nsmul_eq_mul]
    ring
  rw [hsum_eq]
  have htri :
      |(∑ x ∈ X, ((G.dist v x : ℤ) - (j : ℤ))) - (∑ y ∈ Y, ((G.dist u y : ℤ) - (j : ℤ)))| ≤
        |∑ x ∈ X, ((G.dist v x : ℤ) - (j : ℤ))| + |∑ y ∈ Y, ((G.dist u y : ℤ) - (j : ℤ))| :=
    abs_sub _ _
  linarith

-- Double-sum lower bound for totalDistOn G u X + totalDistOn G u Y without indexing bijections.
private lemma totalDistOn_pair_add_ge {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ v_d : V} {P : G.Walk v₀ v_d} (hP : P.length = G.dist v₀ v_d)
    {d j r m : ℕ} (hPlen : P.length = d) (hm : 0 < m) (h2j : 2 * j + 2 * r ≤ d)
    {X Y : Finset V} (hX : #X = m) (hY : #Y = m)
    (hX_dist : ∀ x ∈ X, G.dist (P.getVert j) x ≤ r)
    (hY_dist : ∀ y ∈ Y, G.dist (P.getVert (d - j)) y ≤ r) (u : V) :
    m * (d - 2 * j - 2 * r) ≤ totalDistOn G u X + totalDistOn G u Y := by
  have hpair : ∀ x ∈ X, ∀ y ∈ Y, d - 2 * j - 2 * r ≤ G.dist u x + G.dist u y := by
    intro x hx y hy
    have hjd : G.dist (P.getVert j) (P.getVert (d - j)) = d - 2 * j := by
      have h := dist_getVert_of_walk_length_eq_dist hP (by omega : j ≤ d - j) (by omega)
      omega
    have hdx : G.dist (P.getVert j) x ≤ r := hX_dist x hx
    have hdy : G.dist y (P.getVert (d - j)) ≤ r := by
      rw [G.dist_comm (u := y) (v := P.getVert (d - j))]
      exact hY_dist y hy
    have htri1 : G.dist (P.getVert j) (P.getVert (d - j)) ≤
        G.dist (P.getVert j) x + G.dist x (P.getVert (d - j)) := hconn.dist_triangle
    have htri2 : G.dist x (P.getVert (d - j)) ≤
        G.dist x y + G.dist y (P.getVert (d - j)) := hconn.dist_triangle
    have htri3 : G.dist x y ≤ G.dist x u + G.dist u y := hconn.dist_triangle
    rw [G.dist_comm (u := x) (v := u)] at htri3
    omega
  have hsum := Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair x hx y hy
  have hlhs :
      ∑ _x ∈ X, ∑ _y ∈ Y, (d - 2 * j - 2 * r) = m * (m * (d - 2 * j - 2 * r)) := by
    simp [Finset.sum_const, hX, hY, smul_eq_mul]
  have hrhs :
      ∑ x ∈ X, ∑ y ∈ Y, (G.dist u x + G.dist u y) =
        m * (totalDistOn G u X + totalDistOn G u Y) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hY, ← totalDistOn_def,
      ← Finset.mul_sum]
    rw [hX, mul_add]
  rw [hlhs, hrhs] at hsum
  exact Nat.le_of_mul_le_mul_left hsum hm

-- Arithmetic progression identity 2 * ∑ i < k + 1, i = (k + 1) * k in ℝ.
private lemma two_mul_sum_range_eq (k : ℕ) :
    (2 : ℝ) * ∑ i ∈ Finset.range (k + 1), (i : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
  have hid : 2 * ∑ i ∈ Finset.range (k + 1), i = (k + 1) * k := by
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hid_r : ((2 * ∑ i ∈ Finset.range (k + 1), i : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
    exact_mod_cast hid
  push_cast at hid_r
  exact hid_r

-- A connected finite graph of order at least 2 has diameter at least 1.
private lemma one_le_diam_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V) : 1 ≤ G.diam := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.pos_of_ne_zero (SimpleGraph.connected_iff_diam_ne_zero.mp hconn)

-- A C_4-free graph of order at least 4 cannot have diameter 1.
private lemma not_diam_eq_one_of_cycleFour_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hcard4 : 4 ≤ Fintype.card V) : G.diam ≠ 1 := by
  intro hdiam
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htop : G = ⊤ := SimpleGraph.diam_eq_one.mp hdiam
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ]; omega : 4 ≤ (Finset.univ : Finset V).card)
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hScard])
  let f : Fin 4 → V := fun i ↦ (e.symm i).1
  have hinj : Function.Injective f := Subtype.coe_injective.comp e.symm.injective
  have hadj : ∀ {a b : Fin 4}, (SimpleGraph.cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    rw [htop]
    exact hinj.ne (SimpleGraph.ne_of_adj _ hab)
  exact hc4 ⟨⟨⟨f, hadj⟩, hinj⟩⟩

-- For δ ≥ 3, δ^2 - 2 * ⌊δ / 2⌋ + 1 ≥ 8 and casts cleanly to ℝ.
private lemma c4BallBound_props {δ : ℕ} (hδ : 3 ≤ δ) :
    2 * (δ / 2) ≤ δ ^ 2 ∧ 8 ≤ δ ^ 2 - 2 * (δ / 2) + 1 ∧
      ((δ ^ 2 - 2 * (δ / 2) + 1 : ℕ) : ℝ) =
        (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1 := by
  have hdiv : 2 * (δ / 2) ≤ δ := Nat.mul_div_le δ 2
  have hsq : δ ≤ δ ^ 2 := by rw [sq]; exact Nat.le_mul_self δ
  have hle : 2 * (δ / 2) ≤ δ ^ 2 := hdiv.trans hsq
  have h8 : 8 ≤ δ ^ 2 - 2 * (δ / 2) + 1 := by
    rcases eq_or_lt_of_le hδ with rfl | h4
    · decide
    · have : 4 * δ ≤ δ * δ := Nat.mul_le_mul_right δ h4
      rw [sq]
      omega
  have hcast :
      ((δ ^ 2 - 2 * (δ / 2) + 1 : ℕ) : ℝ) = (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  exact ⟨hle, h8, hcast⟩

-- Shared symmetric geodesic packing B = (L ∪ (p - L)).biUnion A along a shortest walk P.
private lemma symmetric_packing_summary {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ v_p : V} {P : G.Walk v₀ v_p} (hP : P.length = G.dist v₀ v_p)
    {p r m : ℕ} (hPd : P.length = p) (L : Finset ℕ) (A : ℕ → Finset V)
    (hL_bound : ∀ j ∈ L, 2 * j + 3 ≤ p) (hA_card : ∀ j, #(A j) = m)
    (hA_dist : ∀ j x, x ∈ A j → G.dist (P.getVert j) x ≤ r)
    (hA_disj : ((L ∪ L.image fun j ↦ p - j : Finset ℕ) : Set ℕ).PairwiseDisjoint A) :
    ∃ B : Finset V,
      #B = 2 * #L * m ∧
      |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 2 * (r : ℤ) * (#B : ℤ) ∧
      ∀ u : V, totalDistOn G u B =
        ∑ j ∈ L, (totalDistOn G u (A j) + totalDistOn G u (A (p - j))) := by
  classical
  let R : Finset ℕ := L.image fun j ↦ p - j
  let I : Finset ℕ := L ∪ R
  have hL_disj_R : Disjoint L R := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
    rcases Finset.mem_image.mp hxR with ⟨j, hjL, rfl⟩
    have hx := hL_bound (p - j) hxL
    have hj := hL_bound j hjL
    omega
  have hR_inj : Set.InjOn (fun j ↦ p - j) (L : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 := hL_bound j₁ (Finset.mem_coe.mp hj₁)
    have h2 := hL_bound j₂ (Finset.mem_coe.mp hj₂)
    omega
  have hI_card : #I = 2 * #L := by
    rw [Finset.card_union_of_disjoint hL_disj_R, Finset.card_image_of_injOn hR_inj]
    omega
  have hI_le : ∀ j ∈ I, j ≤ p := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hjL | hjR
    · have := hL_bound j hjL; omega
    · rcases Finset.mem_image.mp hjR with ⟨a, -, rfl⟩; omega
  have hI_inv : ∀ j ∈ I, p - j ∈ I := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hjL | hjR
    · exact Finset.mem_union_right L (Finset.mem_image.mpr ⟨j, hjL, rfl⟩)
    · rcases Finset.mem_image.mp hjR with ⟨a, haL, rfl⟩
      have ha := hL_bound a haL
      rw [Nat.sub_sub_self (by omega)]
      exact Finset.mem_union_left R haL
  let B : Finset V := I.biUnion A
  have hB_card : #B = 2 * #L * m := by
    rw [Finset.card_biUnion hA_disj]
    calc ∑ j ∈ I, #(A j) = ∑ _j ∈ I, m := Finset.sum_congr rfl fun j _ ↦ hA_card j
      _ = #I * m := by simp
      _ = 2 * #L * m := by rw [hI_card]
  have hB_coe : (B : Set V) = ⋃ j ∈ I, (A j : Set V) := by simp [B, Finset.coe_biUnion]
  have hB_diff :
      |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 2 * (r : ℤ) * (#B : ℤ) := by
    rw [totalDistOn_biUnion_disjoint G v₀ I A B hA_disj hB_coe,
      totalDistOn_biUnion_disjoint G v_p I A B hA_disj hB_coe, Nat.cast_sum, Nat.cast_sum]
    have hbij :
        ∑ j ∈ I, (totalDistOn G v_p (A j) : ℤ) =
          ∑ j ∈ I, (totalDistOn G v_p (A (p - j)) : ℤ) := by
      refine Finset.sum_bij' (fun j _ ↦ p - j) (fun j _ ↦ p - j)
        (fun j hj ↦ hI_inv j hj) (fun j hj ↦ hI_inv j hj)
        (fun j hj ↦ Nat.sub_sub_self (hI_le j hj))
        (fun j hj ↦ Nat.sub_sub_self (hI_le j hj))
        (fun j hj ↦ by rw [Nat.sub_sub_self (hI_le j hj)])
    rw [hbij, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm :
        ∀ j ∈ I, |(totalDistOn G v₀ (A j) : ℤ) - (totalDistOn G v_p (A (p - j)) : ℤ)| ≤
          2 * (r : ℤ) * (m : ℤ) := fun j hj ↦ by
      have hjP : j ≤ P.length := by rw [hPd]; exact hI_le j hj
      exact totalDistOn_pair_diff_abs_le hconn hP hjP (hA_card j) (hA_card (p - j))
        (hA_dist j) (fun y hy ↦ by rw [hPd]; exact hA_dist (p - j) y hy)
    calc ∑ j ∈ I, |(totalDistOn G v₀ (A j) : ℤ) - (totalDistOn G v_p (A (p - j)) : ℤ)|
        ≤ ∑ _j ∈ I, (2 * (r : ℤ) * (m : ℤ)) := Finset.sum_le_sum hterm
      _ = (#I : ℤ) * (2 * (r : ℤ) * (m : ℤ)) := by simp
      _ = 2 * (r : ℤ) * (#B : ℤ) := by rw [hB_card, hI_card]; push_cast; ring
  have hB_split :
      ∀ u : V, totalDistOn G u B =
        ∑ j ∈ L, (totalDistOn G u (A j) + totalDistOn G u (A (p - j))) := fun u ↦ by
    rw [totalDistOn_biUnion_disjoint G u I A B hA_disj hB_coe,
      Finset.sum_union hL_disj_R, Finset.sum_image hR_inj, ← Finset.sum_add_distrib]
  exact ⟨B, hB_card, hB_diff, hB_split⟩

-- Monotonicity of x ↦ x - (x - a)(x - b)/D when x ≤ x₀ and x₀ + x ≤ a + b + D.
private lemma linear_minus_quad_mono {D a b d x₀ : ℝ} (hD : 0 < D) (hd : d ≤ x₀)
    (hsum : x₀ + d ≤ a + b + D) :
    d - (d - a) * (d - b) / D ≤ x₀ - (x₀ - a) * (x₀ - b) / D := by
  have hdiff : (x₀ - (x₀ - a) * (x₀ - b) / D) - (d - (d - a) * (d - b) / D) =
      (x₀ - d) * (D + a + b - x₀ - d) / D := by
    field_simp
    ring
  have hnum : 0 ≤ (x₀ - d) * (D + a + b - x₀ - d) := mul_nonneg (by linarith) (by linarith)
  linarith [div_nonneg hnum hD.le]

-- In a nonempty C4-free graph of minimum degree δ, δ^2 - 2⌊δ/2⌋ + 1 ≤ |V|.
private lemma c4BallBound_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} [Nonempty V] (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hmin : G.minDegree = δ) :
    δ ^ 2 - 2 * (δ / 2) + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 := ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge v₀
  have h2 : (G.metricBall v₀ 2).ncard ≤ Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_univ _
  omega

end Helpers

/-! ### 2. Shared Triangle-Free Geodesic Packing -/

section TriangleFreePacking

-- Disjoint 4(k+1)-block neighborhood packing B along a shortest walk of length p ≥ 5.
private lemma triangleFree_packing_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₀ v_p : V} {p δ : ℕ} (hδ : 3 ≤ δ) (hp5 : 5 ≤ p)
    (hconn : G.Connected) (htri : G.CliqueFree 3) (hmin : G.minDegree = δ)
    (hdist : G.dist v₀ v_p = p) :
    ∃ B : Finset V,
      ((p : ℝ) - 4) * (δ : ℝ) / 2 ≤ (#B : ℝ) ∧
      |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 2 * (#B : ℤ) ∧
      ∀ u : V, (δ : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 1) / 8 ≤ (totalDistOn G u B : ℝ) := by
  classical
  obtain ⟨P, hPlen⟩ := hconn.exists_walk_length_eq_dist v₀ v_p
  have hPd : P.length = p := hPlen.trans hdist
  have hA_ex : ∀ j : ℕ, ∃ S : Finset V, S ⊆ G.neighborFinset (P.getVert j) ∧ #S = δ := fun j ↦
    Finset.exists_subset_card_eq (by
      rw [G.card_neighborFinset_eq_degree, ← hmin]; exact G.minDegree_le_degree _)
  let A : ℕ → Finset V := fun j ↦ (hA_ex j).choose
  have hA_sub : ∀ j, A j ⊆ G.neighborFinset (P.getVert j) := fun j ↦ (hA_ex j).choose_spec.1
  have hA_card : ∀ j, #(A j) = δ := fun j ↦ (hA_ex j).choose_spec.2
  have hA_dist : ∀ j x, x ∈ A j → G.dist (P.getVert j) x ≤ 1 := fun j x hx ↦
    (G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp (hA_sub j hx))).le
  let k : ℕ := (p - 5) / 8
  have hk_mul : 8 * k ≤ p - 5 := Nat.mul_div_le (p - 5) 8
  let L : Finset ℕ := (Finset.range (k + 1)).biUnion fun i ↦ {4 * i, 4 * i + 1}
  let I : Finset ℕ := L ∪ L.image fun j ↦ p - j
  have hL_le : ∀ j ∈ L, j ≤ 4 * k + 1 := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨i, hi, hji⟩
    rw [Finset.mem_range] at hi; rw [Finset.mem_insert, Finset.mem_singleton] at hji; omega
  have hL_disj :
      (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint fun i ↦ ({4 * i, 4 * i + 1} : Finset ℕ) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂; omega
  have hL_card : #L = 2 * (k + 1) := by
    rw [Finset.card_biUnion hL_disj]
    calc ∑ i ∈ Finset.range (k + 1), #({4 * i, 4 * i + 1} : Finset ℕ)
        = ∑ _i ∈ Finset.range (k + 1), 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.card_pair (by omega)
      _ = 2 * (k + 1) := by simp [mul_comm]
  have hI_mem : ∀ x ∈ I, (∃ i ≤ k, x = 4 * i ∨ x = 4 * i + 1) ∨
      (∃ i ≤ k, x = p - 4 * i ∨ x = p - (4 * i + 1)) := fun x hxI ↦ by
    rcases Finset.mem_union.mp hxI with hxL | hxR
    · rcases Finset.mem_biUnion.mp hxL with ⟨i, hi, hxi⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_insert, Finset.mem_singleton] at hxi
      exact Or.inl ⟨i, by omega, hxi⟩
    · rcases Finset.mem_image.mp hxR with ⟨c, hcL, rfl⟩
      rcases Finset.mem_biUnion.mp hcL with ⟨i, hi, hci⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_insert, Finset.mem_singleton] at hci
      exact Or.inr ⟨i, by omega, hci.elim (fun h ↦ Or.inl (by rw [h])) (fun h ↦ Or.inr (by rw [h]))⟩
  have hI_le : ∀ j ∈ I, j ≤ p := fun j hj ↦ by
    rcases hI_mem j hj with ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ <;> omega
  have hA_disj_lt : ∀ {a b : ℕ}, a ∈ I → b ∈ I → a < b → Disjoint (A a) (A b) := by
    intro a b haI hbI hab
    have hgap : b = a + 1 ∨ a + 3 ≤ b := by
      rcases hI_mem a haI with ⟨i₁, hi₁, ha1⟩ | ⟨i₁, hi₁, ha2⟩ <;>
        rcases hI_mem b hbI with ⟨i₂, hi₂, hb1⟩ | ⟨i₂, hi₂, hb2⟩ <;> omega
    have hdisj_ns : Disjoint (G.neighborSet (P.getVert a)) (G.neighborSet (P.getVert b)) := by
      rcases hgap with rfl | h3
      · exact disjoint_neighborSet_of_cliqueFree_three_adj htri
          (P.adj_getVert_succ (by have := hI_le (a + 1) hbI; omega))
      · refine disjoint_neighborSet_of_dist_ge_three hconn ?_
        have hbd := hI_le b hbI
        have hd := dist_getVert_of_walk_length_eq_dist hPlen (by omega : a ≤ b) (by omega)
        omega
    refine Disjoint.mono (hA_sub a) (hA_sub b) ?_
    rw [← Finset.disjoint_coe, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
    exact hdisj_ns
  have hA_disj : (I : Set ℕ).PairwiseDisjoint A := fun a ha b hb hne ↦
    (lt_or_gt_of_ne hne).elim (hA_disj_lt ha hb) fun h ↦ (hA_disj_lt hb ha h).symm
  obtain ⟨B, hBcard_raw, hBdiff_raw, hBsplit⟩ :=
    symmetric_packing_summary hconn hPlen hPd L A (fun j hj ↦ by have := hL_le j hj; omega)
      hA_card hA_dist hA_disj
  have hBcard : #B = 4 * (k + 1) * δ := by rw [hBcard_raw, hL_card]; ring
  have hBdiff : |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 2 * (#B : ℤ) := by
    simpa using hBdiff_raw
  have hfac1 : ((p : ℝ) - 4) / 4 ≤ 2 * ((k : ℝ) + 1) := by
    have hdiv : p - 4 ≤ 8 * (k + 1) := by
      have hlt := Nat.lt_mul_div_succ (p - 5) (by omega : 0 < 8); omega
    have hreal : ((p - 4 : ℕ) : ℝ) ≤ ((8 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub (by omega : 4 ≤ p)] at hreal; push_cast at hreal; linarith
  have hB_size : ((p : ℝ) - 4) * (δ : ℝ) / 2 ≤ (#B : ℝ) := by
    have hB_r : (#B : ℝ) = 4 * ((k : ℝ) + 1) * (δ : ℝ) := by exact_mod_cast hBcard
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
    rw [hB_r]; nlinarith
  have hB_lower :
      ∀ u : V, (δ : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 1) / 8 ≤ (totalDistOn G u B : ℝ) := fun u ↦ by
    have hL_pair :
        ∀ j ∈ L, δ * (p - 2 * j - 2) ≤ totalDistOn G u (A j) + totalDistOn G u (A (p - j)) :=
      fun j hjL ↦ totalDistOn_pair_add_ge hconn hPlen hPd (by omega)
        (by have := hL_le j hjL; omega) (hA_card j) (hA_card (p - j))
        (hA_dist j) (hA_dist (p - j)) u
    have hL_bound :
        ∑ i ∈ Finset.range (k + 1), (δ * (p - 2 * (4 * i) - 2) + δ * (p - 2 * (4 * i + 1) - 2)) ≤
          totalDistOn G u B := by
      rw [hBsplit u]
      have hL_bi :
          ∑ j ∈ L, δ * (p - 2 * j - 2) =
            ∑ i ∈ Finset.range (k + 1),
              (δ * (p - 2 * (4 * i) - 2) + δ * (p - 2 * (4 * i + 1) - 2)) := by
        dsimp only [L]; rw [Finset.sum_biUnion hL_disj]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_pair (by omega)
      rw [← hL_bi]; exact Finset.sum_le_sum hL_pair
    have hcast :
        ∑ i ∈ Finset.range (k + 1),
            ((δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ)) - 2) +
              (δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ) + 1) - 2)) ≤
          (totalDistOn G u B : ℝ) := by
      have hnat :
          (((∑ i ∈ Finset.range (k + 1),
              (δ * (p - 2 * (4 * i) - 2) + δ * (p - 2 * (4 * i + 1) - 2))) : ℕ) : ℝ) ≤
            (totalDistOn G u B : ℝ) := by exact_mod_cast hL_bound
      refine le_trans (le_of_eq ?_) hnat
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 2 ≤ p - 2 * (4 * i)),
        Nat.cast_sub (by omega : 2 * (4 * i) ≤ p),
        Nat.cast_sub (by omega : 2 ≤ p - 2 * (4 * i + 1)),
        Nat.cast_sub (by omega : 2 * (4 * i + 1) ≤ p)]
      push_cast; ring
    have heval :
        ∑ i ∈ Finset.range (k + 1),
            ((δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ)) - 2) +
              (δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ) + 1) - 2)) =
          (2 : ℝ) * (δ : ℝ) * ((k : ℝ) + 1) * ((p : ℝ) - 3 - 4 * (k : ℝ)) := by
      have hterm_eq :
          ∀ i : ℕ, (δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ)) - 2) +
              (δ : ℝ) * ((p : ℝ) - 2 * (4 * (i : ℝ) + 1) - 2) =
            (δ : ℝ) * (2 * (p : ℝ) - 6) - 16 * (δ : ℝ) * (i : ℝ) := fun i ↦ by ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Finset.mul_sum, nsmul_eq_mul]
      push_cast; linear_combination -8 * (δ : ℝ) * two_mul_sum_range_eq k
    have hfac2 : ((p : ℝ) - 1) / 2 ≤ (p : ℝ) - 3 - 4 * (k : ℝ) := by
      have hnat : 8 * k + 5 ≤ p := by omega
      have hreal : ((8 * k + 5 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
      push_cast at hreal; linarith
    have hp1_nonneg : (0 : ℝ) ≤ ((p : ℝ) - 1) / 2 :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ p))) (by norm_num)
    have hprod :
        (((p : ℝ) - 4) / 4) * (((p : ℝ) - 1) / 2) ≤
          2 * ((k : ℝ) + 1) * ((p : ℝ) - 3 - 4 * (k : ℝ)) :=
      mul_le_mul hfac1 hfac2 hp1_nonneg (by positivity)
    calc (δ : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 1) / 8
        = (δ : ℝ) * ((((p : ℝ) - 4) / 4) * (((p : ℝ) - 1) / 2)) := by ring
      _ ≤ (δ : ℝ) * (2 * ((k : ℝ) + 1) * ((p : ℝ) - 3 - 4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg δ)
      _ = 2 * (δ : ℝ) * ((k : ℝ) + 1) * ((p : ℝ) - 3 - 4 * (k : ℝ)) := by ring
      _ ≤ (totalDistOn G u B : ℝ) := by linarith
  exact ⟨B, hB_size, hBdiff, hB_lower⟩

end TriangleFreePacking

/-! ### 3. Shared $C_4$-Free Geodesic Packing -/

section CycleFourFreePacking

-- Disjoint 2(k+1)-block closed-2-ball packing B along a shortest walk of length p ≥ 5.
private lemma cycleFour_free_packing_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₀ v_p : V} {p δ M : ℕ} (hδ : 3 ≤ δ) (hp5 : 5 ≤ p)
    (hconn : G.Connected) (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hmin : G.minDegree = δ)
    (hdist : G.dist v₀ v_p = p) (hM : M = δ ^ 2 - 2 * (δ / 2) + 1) :
    ∃ B : Finset V,
      ((p : ℝ) - 4) * (M : ℝ) / 5 ≤ (#B : ℝ) ∧
      |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 4 * (#B : ℤ) ∧
      ∀ u : V, (M : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 3) / 20 ≤ (totalDistOn G u B : ℝ) := by
  classical
  have hM_pos : 0 < M := by have := (c4BallBound_props hδ).2.1; omega
  obtain ⟨P, hPlen⟩ := hconn.exists_walk_length_eq_dist v₀ v_p
  have hPd : P.length = p := hPlen.trans hdist
  have hA_ex : ∀ j : ℕ, ∃ S : Finset V,
      S ⊆ (G.metricBall (P.getVert j) 2).toFinset ∧ #S = M := fun j ↦ by
    refine Finset.exists_subset_card_eq ?_
    rw [← Set.ncard_eq_toFinset_card', hM]
    exact ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge _
  let A : ℕ → Finset V := fun j ↦ (hA_ex j).choose
  have hA_sub : ∀ j, A j ⊆ (G.metricBall (P.getVert j) 2).toFinset :=
    fun j ↦ (hA_ex j).choose_spec.1
  have hA_card : ∀ j, #(A j) = M := fun j ↦ (hA_ex j).choose_spec.2
  have hA_dist : ∀ j x, x ∈ A j → G.dist (P.getVert j) x ≤ 2 := fun j x hx ↦ by
    have hmem : x ∈ G.metricBall (P.getVert j) 2 := Set.mem_toFinset.mp (hA_sub j hx)
    rw [SimpleGraph.mem_metricBall_iff, ← (hconn (P.getVert j) x).coe_dist_eq_edist] at hmem
    exact Nat.cast_le.mp hmem
  let k : ℕ := (p - 5) / 10
  have hk_mul : 10 * k ≤ p - 5 := Nat.mul_div_le (p - 5) 10
  let L : Finset ℕ := (Finset.range (k + 1)).image fun i ↦ 5 * i
  let I : Finset ℕ := L ∪ L.image fun j ↦ p - j
  have hL_le : ∀ j ∈ L, j ≤ 5 * k := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi; omega
  have hL_card : #L = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hI_mem : ∀ x ∈ I, (∃ i ≤ k, x = 5 * i) ∨ (∃ i ≤ k, x = p - 5 * i) := fun x hxI ↦ by
    rcases Finset.mem_union.mp hxI with hxL | hxR
    · rcases Finset.mem_image.mp hxL with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi; exact Or.inl ⟨i, by omega, rfl⟩
    · rcases Finset.mem_image.mp hxR with ⟨c, hcL, rfl⟩
      rcases Finset.mem_image.mp hcL with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi; exact Or.inr ⟨i, by omega, rfl⟩
  have hI_le : ∀ j ∈ I, j ≤ p := fun j hj ↦ by
    rcases hI_mem j hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  have hA_disj_lt : ∀ {a b : ℕ}, a ∈ I → b ∈ I → a < b → Disjoint (A a) (A b) := by
    intro a b haI hbI hab
    have hgap5 : a + 5 ≤ b := by
      rcases hI_mem a haI with ⟨i₁, hi₁, rfl⟩ | ⟨i₁, hi₁, rfl⟩ <;>
        rcases hI_mem b hbI with ⟨i₂, hi₂, rfl⟩ | ⟨i₂, hi₂, rfl⟩ <;> omega
    have hdisj_ball : Disjoint (G.metricBall (P.getVert a) 2) (G.metricBall (P.getVert b) 2) := by
      refine disjoint_metricBall_two_of_dist_ge_five hconn ?_
      have hbd := hI_le b hbI
      have hd := dist_getVert_of_walk_length_eq_dist hPlen (by omega : a ≤ b) (by omega)
      omega
    refine Disjoint.mono (hA_sub a) (hA_sub b) ?_
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact hdisj_ball
  have hA_disj : (I : Set ℕ).PairwiseDisjoint A := fun a ha b hb hne ↦
    (lt_or_gt_of_ne hne).elim (hA_disj_lt ha hb) fun h ↦ (hA_disj_lt hb ha h).symm
  obtain ⟨B, hBcard_raw, hBdiff_raw, hBsplit⟩ :=
    symmetric_packing_summary hconn hPlen hPd L A (fun j hj ↦ by have := hL_le j hj; omega)
      hA_card hA_dist hA_disj
  have hBcard : #B = 2 * (k + 1) * M := by rw [hBcard_raw, hL_card]
  have hBdiff : |(totalDistOn G v₀ B : ℤ) - (totalDistOn G v_p B : ℤ)| ≤ 4 * (#B : ℤ) := by
    simpa using hBdiff_raw
  have hfac1 : ((p : ℝ) - 4) / 10 ≤ (k : ℝ) + 1 := by
    have hdiv : p - 4 ≤ 10 * (k + 1) := by
      have hlt := Nat.lt_mul_div_succ (p - 5) (by omega : 0 < 10); omega
    have hreal : ((p - 4 : ℕ) : ℝ) ≤ ((10 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub (by omega : 4 ≤ p)] at hreal; push_cast at hreal; linarith
  have hB_size : ((p : ℝ) - 4) * (M : ℝ) / 5 ≤ (#B : ℝ) := by
    have hB_r : (#B : ℝ) = 2 * ((k : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hBcard
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rw [hB_r]; nlinarith
  have hB_lower :
      ∀ u : V, (M : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 3) / 20 ≤ (totalDistOn G u B : ℝ) := fun u ↦ by
    have hL_pair :
        ∀ j ∈ L, M * (p - 2 * j - 4) ≤ totalDistOn G u (A j) + totalDistOn G u (A (p - j)) :=
      fun j hjL ↦ totalDistOn_pair_add_ge hconn hPlen hPd hM_pos
        (by have := hL_le j hjL; omega) (hA_card j) (hA_card (p - j))
        (hA_dist j) (hA_dist (p - j)) u
    have hL_bound : ∑ i ∈ Finset.range (k + 1), M * (p - 2 * (5 * i) - 4) ≤ totalDistOn G u B := by
      rw [hBsplit u]
      have hL_im :
          ∑ j ∈ L, M * (p - 2 * j - 4) =
            ∑ i ∈ Finset.range (k + 1), M * (p - 2 * (5 * i) - 4) := by
        dsimp only [L]; rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
      rw [← hL_im]; exact Finset.sum_le_sum hL_pair
    have hcast :
        ∑ i ∈ Finset.range (k + 1), ((M : ℝ) * ((p : ℝ) - 2 * (5 * (i : ℝ)) - 4)) ≤
          (totalDistOn G u B : ℝ) := by
      have hnat :
          ((∑ i ∈ Finset.range (k + 1), M * (p - 2 * (5 * i) - 4) : ℕ) : ℝ) ≤
            (totalDistOn G u B : ℝ) := by exact_mod_cast hL_bound
      refine le_trans (le_of_eq ?_) hnat
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ p - 2 * (5 * i)),
        Nat.cast_sub (by omega : 2 * (5 * i) ≤ p)]
      push_cast; ring
    have heval :
        ∑ i ∈ Finset.range (k + 1), ((M : ℝ) * ((p : ℝ) - 2 * (5 * (i : ℝ)) - 4)) =
          (M : ℝ) * ((k : ℝ) + 1) * ((p : ℝ) - 4 - 5 * (k : ℝ)) := by
      have hterm_eq :
          ∀ i : ℕ, (M : ℝ) * ((p : ℝ) - 2 * (5 * (i : ℝ)) - 4) =
            (M : ℝ) * ((p : ℝ) - 4) - 10 * (M : ℝ) * (i : ℝ) := fun i ↦ by ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Finset.mul_sum, nsmul_eq_mul]
      push_cast; linear_combination -5 * (M : ℝ) * two_mul_sum_range_eq k
    have hfac2 : ((p : ℝ) - 3) / 2 ≤ (p : ℝ) - 4 - 5 * (k : ℝ) := by
      have hnat : 10 * k + 5 ≤ p := by omega
      have hreal : ((10 * k + 5 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
      push_cast at hreal; linarith
    have hp3_nonneg : (0 : ℝ) ≤ ((p : ℝ) - 3) / 2 :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 3 ≤ p))) (by norm_num)
    have hprod :
        (((p : ℝ) - 4) / 10) * (((p : ℝ) - 3) / 2) ≤
          ((k : ℝ) + 1) * ((p : ℝ) - 4 - 5 * (k : ℝ)) :=
      mul_le_mul hfac1 hfac2 hp3_nonneg (by positivity)
    calc (M : ℝ) * ((p : ℝ) - 4) * ((p : ℝ) - 3) / 20
        = (M : ℝ) * ((((p : ℝ) - 4) / 10) * (((p : ℝ) - 3) / 2)) := by ring
      _ ≤ (M : ℝ) * (((k : ℝ) + 1) * ((p : ℝ) - 4 - 5 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg M)
      _ = (M : ℝ) * ((k : ℝ) + 1) * ((p : ℝ) - 4 - 5 * (k : ℝ)) := by ring
      _ ≤ (totalDistOn G u B : ℝ) := by linarith
  exact ⟨B, hB_size, hBdiff, hB_lower⟩

end CycleFourFreePacking

/-! ### 4. Section 3 Main Theorems: Remoteness vs. Proximity -/

section RemotenessVsProximity

/-- Upper bound on the difference between remoteness and proximity for a finite connected
triangle-free graph of order $n \ge 7$ and minimum degree $\delta \ge 3$:
$\rho(G) - \pi(G) \le \frac{n + 1}{2\delta} + 4$. -/
theorem remoteness_sub_proximity_le_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 7 ≤ n) (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    remoteness G - proximity G ≤ ((n : ℝ) + 1) / (2 * (δ : ℝ)) + 4 := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  obtain ⟨v, hv⟩ := exists_avgDist_eq_remoteness G
  let p : ℕ := G.dist v u
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rcases le_or_gt p 4 with hp4 | hp5
  · have h4 := remoteness_sub_proximity_le_four_of_dist_le_four hconn (by omega) hu hv hp4
    have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1) / (2 * (δ : ℝ)) := by positivity
    linarith
  · obtain ⟨B, hBsize, hBdiff, -⟩ :=
      triangleFree_packing_bounds G hδ hp5 hconn htri hmin rfl
    have hpack := transmission_sub_le_of_packing hconn v u B hBdiff
    rw [hcard] at hpack
    have hp2_nonneg : (0 : ℝ) ≤ (p : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p))
    have hquad :
        (G.transmission v : ℝ) - (G.transmission u : ℝ) ≤
          (p : ℝ) * (n : ℝ) - ((p : ℝ) - 2) * ((p : ℝ) - 4) * (δ : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hBsize hp2_nonneg
      change _ ≤ (p : ℝ) * (n : ℝ) - ((p : ℝ) - 2) * (#B : ℝ) at hpack
      linarith
    have hmax :
        (p : ℝ) * (n : ℝ) - ((p : ℝ) - 2) * ((p : ℝ) - 4) * (δ : ℝ) / 2 ≤
          (n : ℝ) ^ 2 / (2 * (δ : ℝ)) + 3 * (n : ℝ) + (δ : ℝ) / 2 := by
      have hsq : 0 ≤ ((n : ℝ) - (δ : ℝ) * ((p : ℝ) - 3)) ^ 2 := sq_nonneg _
      have heq1 :
          (2 * (δ : ℝ)) * ((n : ℝ) ^ 2 / (2 * (δ : ℝ)) + 3 * (n : ℝ) + (δ : ℝ) / 2) =
            (n : ℝ) ^ 2 + 6 * (n : ℝ) * (δ : ℝ) + (δ : ℝ) ^ 2 := by field_simp; ring
      have hmul_le :
          (2 * (δ : ℝ)) * ((p : ℝ) * (n : ℝ) - ((p : ℝ) - 2) * ((p : ℝ) - 4) * (δ : ℝ) / 2) ≤
            (2 * (δ : ℝ)) * ((n : ℝ) ^ 2 / (2 * (δ : ℝ)) + 3 * (n : ℝ) + (δ : ℝ) / 2) := by
        rw [heq1]; nlinarith [hsq]
      exact le_of_mul_le_mul_left hmul_le (by positivity)
    have h2δ : 2 * δ ≤ n := by have := card_le_of_cliqueFree_three_minDegree G htri; omega
    have hrem1 : (δ : ℝ) / 2 + 1 / (2 * (δ : ℝ)) ≤ ((n : ℝ) - 1) / 2 := by
      have h2δ_r : (2 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2δ
      have hδ3_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
      have h1 : (2 * (δ : ℝ)) * ((δ : ℝ) / 2 + 1 / (2 * (δ : ℝ))) = (δ : ℝ) ^ 2 + 1 := by
        field_simp
      have h2 : (2 * (δ : ℝ)) * (((n : ℝ) - 1) / 2) = (δ : ℝ) * ((n : ℝ) - 1) := by ring
      exact le_of_mul_le_mul_left (by rw [h1, h2]; nlinarith) (by positivity)
    have hrem2 : (3 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hn7_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hid :
        (n : ℝ) ^ 2 / (2 * (δ : ℝ)) + 3 * (n : ℝ) + (δ : ℝ) / 2 =
          ((n : ℝ) - 1) * (((n : ℝ) + 1) / (2 * (δ : ℝ)) + 3) +
            3 + (δ : ℝ) / 2 + 1 / (2 * (δ : ℝ)) := by field_simp; ring
    rw [← hv, ← hu, avgDist_sub_avgDist, hcard, div_le_iff₀ hn1_pos]
    linarith [hquad, hmax, hid, hrem1, hrem2]

/-- Upper bound on the difference between remoteness and proximity for a finite connected
$C_4$-free graph of order $n \ge 6$ and minimum degree $\delta \ge 3$:
$\rho(G) - \pi(G) \le
\frac{5(n + 1)}{4(\delta^2 - 2\lfloor\delta/2\rfloor + 1)} + \frac{101}{20}$. -/
theorem remoteness_sub_proximity_le_of_cycleFour_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 6 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    remoteness G - proximity G ≤
      (5 * ((n : ℝ) + 1)) / (4 * ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)) + 101 / 20 := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  obtain ⟨v, hv⟩ := exists_avgDist_eq_remoteness G
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  obtain ⟨-, hM8, hMcast⟩ := c4BallBound_props hδ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 5 ≤ M)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rw [← hMcast]
  let p : ℕ := G.dist v u
  rcases le_or_gt p 4 with hp4 | hp5
  · have h4 := remoteness_sub_proximity_le_four_of_dist_le_four hconn (by omega) hu hv hp4
    have hnonneg : (0 : ℝ) ≤ 5 * ((n : ℝ) + 1) / (4 * (M : ℝ)) := by positivity
    linarith
  · obtain ⟨B, hBsize, hBdiff, -⟩ :=
      cycleFour_free_packing_bounds G hδ hp5 hconn hc4 hmin rfl rfl
    have hpack := transmission_sub_le_of_packing hconn v u B hBdiff
    rw [hcard] at hpack
    have hp4_nonneg : (0 : ℝ) ≤ (p : ℝ) - 4 := sub_nonneg.mpr (by exact_mod_cast (by omega : 4 ≤ p))
    have hquad :
        (G.transmission v : ℝ) - (G.transmission u : ℝ) ≤
          (p : ℝ) * (n : ℝ) - ((p : ℝ) - 4) ^ 2 * (M : ℝ) / 5 := by
      have hmul := mul_le_mul_of_nonneg_left hBsize hp4_nonneg
      change _ ≤ (p : ℝ) * (n : ℝ) - ((p : ℝ) - 4) * (#B : ℝ) at hpack
      linarith [sq ((p : ℝ) - 4)]
    have hmax :
        (p : ℝ) * (n : ℝ) - ((p : ℝ) - 4) ^ 2 * (M : ℝ) / 5 ≤
          (5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ)) := by
      have hsq : 0 ≤ (5 * (n : ℝ) - 2 * (M : ℝ) * ((p : ℝ) - 4)) ^ 2 := sq_nonneg _
      have heq1 :
          (20 * (M : ℝ)) * ((5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ))) =
            25 * (n : ℝ) ^ 2 + 80 * (n : ℝ) * (M : ℝ) := by field_simp; ring
      have hmul_le :
          (20 * (M : ℝ)) * ((p : ℝ) * (n : ℝ) - ((p : ℝ) - 4) ^ 2 * (M : ℝ) / 5) ≤
            (20 * (M : ℝ)) * ((5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ))) := by
        rw [heq1]; nlinarith [hsq]
      exact le_of_mul_le_mul_left hmul_le (by positivity)
    have hid :
        (5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ) * ((n : ℝ) - 1)) =
          5 * ((n : ℝ) + 1) / (4 * (M : ℝ)) + 4 +
            (16 * (M : ℝ) + 5) / (4 * (M : ℝ) * ((n : ℝ) - 1)) := by field_simp; ring
    have hrem : (16 * (M : ℝ) + 5) / (4 * (M : ℝ) * ((n : ℝ) - 1)) ≤ 21 / 20 := by
      have hn6_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [← hv, ← hu, avgDist_sub_avgDist, hcard]
    calc ((G.transmission v : ℝ) - (G.transmission u : ℝ)) / ((n : ℝ) - 1)
        ≤ ((5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ))) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right (hquad.trans hmax) hn1_pos.le
      _ = (5 * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (M : ℝ)) / (4 * (M : ℝ) * ((n : ℝ) - 1)) := by
          rw [div_div]
      _ ≤ 5 * ((n : ℝ) + 1) / (4 * (M : ℝ)) + 101 / 20 := by linarith [hid, hrem]

end RemotenessVsProximity

/-! ### 5. Section 4 Main Theorems and Corollaries: Diameter vs. Proximity -/

section DiameterVsProximity

/-- Lower bound on proximity in terms of order, minimum degree, and diameter for a finite
connected triangle-free graph of order $n \ge 8$ and minimum degree $\delta \ge 3$:
$\pi(G) \ge \frac{\delta(d - 4)(d - 1)}{8(n - 1)}$. -/
theorem proximity_ge_of_cliqueFree_three_diam
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ d : ℕ} (hδ : 3 ≤ δ) (hn : 8 ≤ n) (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) (hdiam : G.diam = d) :
    ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ proximity G := by
  classical
  have : Nonempty V := hconn.nonempty
  have hd_pos : 1 ≤ d := hdiam ▸ one_le_diam_of_connected hconn (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rcases le_or_gt d 4 with hd4 | hd5
  · have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd_pos)
    have h4 : (d : ℝ) - 4 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hd4)
    have h_lhs : ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg δ)
        (mul_nonpos_of_nonpos_of_nonneg h4 h1)
    exact h_lhs.trans (proximity_nonneg G)
  · obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
    obtain ⟨v₀, v_d, hv₀d⟩ := G.exists_dist_eq_diam
    obtain ⟨B, -, -, hBlower⟩ :=
      triangleFree_packing_bounds G hδ hd5 hconn htri hmin (hv₀d.trans hdiam)
    have htr_u : (totalDistOn G u B : ℝ) ≤ (G.transmission u : ℝ) := by
      exact_mod_cast totalDistOn_le_transmission G u B
    rw [← hu, avgDist_def, hcard]
    calc ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1))
        = ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1) / 8) / ((n : ℝ) - 1) := by rw [div_div]
      _ ≤ (G.transmission u : ℝ) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right ((hBlower u).trans htr_u) hn1_pos.le

/-- Upper bound on the difference between diameter and proximity for a finite connected
triangle-free graph of order $n \ge 8$ and minimum degree $\delta \ge 3$:
$\mathrm{diam}(G) - \pi(G) \le \frac{3(n - 1)}{2\delta} + \frac{5}{2}$. -/
theorem diam_sub_proximity_le_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 8 ≤ n) (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (G.diam : ℝ) - proximity G ≤ (3 * ((n : ℝ) - 1)) / (2 * (δ : ℝ)) + 5 / 2 := by
  have : Nonempty V := hconn.nonempty
  have hpi := proximity_ge_of_cliqueFree_three_diam G hδ hn hconn htri hcard hmin rfl
  have hdiam_ceil := diam_le_of_cliqueFree_three G hconn htri hcard hmin hδ
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hd_lt : (G.diam : ℝ) < 2 * ((n : ℝ) - 1) / (δ : ℝ) + 2 := by
    have hceil := Int.ceil_lt_add_one (((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ)))
    have hd_r : (G.diam : ℝ) ≤ 4 * (⌈((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ))⌉ : ℝ) := by
      exact_mod_cast hdiam_ceil
    have heq : 4 * (((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ)) + 1) =
        2 * ((n : ℝ) - 1) / (δ : ℝ) + 2 := by field_simp; ring
    linarith
  let x₀ : ℝ := 2 * ((n : ℝ) - 1) / (δ : ℝ) + 2
  let D : ℝ := 8 * ((n : ℝ) - 1) / (δ : ℝ)
  have hD_pos : 0 < D := by positivity
  have hsum : x₀ + (G.diam : ℝ) ≤ 4 + 1 + D := by
    have heq : 2 * x₀ = 4 * ((n : ℝ) - 1) / (δ : ℝ) + 4 := by dsimp only [x₀]; ring
    have hD2 : D = 2 * (4 * ((n : ℝ) - 1) / (δ : ℝ)) := by dsimp only [D]; ring
    have hpos_m : 0 < 4 * ((n : ℝ) - 1) / (δ : ℝ) := by positivity
    linarith [hd_lt]
  have hmono := linear_minus_quad_mono hD_pos hd_lt.le hsum
  have hrewrite_d :
      (G.diam : ℝ) - (δ : ℝ) * ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 1) / (8 * ((n : ℝ) - 1)) =
        (G.diam : ℝ) - ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 1) / D := by
    dsimp only [D]; field_simp
  have heval :
      x₀ - (x₀ - 4) * (x₀ - 1) / D =
        3 * ((n : ℝ) - 1) / (2 * (δ : ℝ)) + 9 / 4 + (δ : ℝ) / (4 * ((n : ℝ) - 1)) := by
    dsimp only [x₀, D]; field_simp; ring
  have hδ_le_n1 : δ ≤ n - 1 := by
    obtain ⟨w⟩ := ‹Nonempty V›
    have hss : G.neighborFinset w ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
      G.notMem_neighborFinset_self w (heq ▸ Finset.mem_univ w)
    have hlt : #(G.neighborFinset w) < Fintype.card V :=
      (Finset.card_lt_card hss).trans_eq Finset.card_univ
    rw [G.card_neighborFinset_eq_degree] at hlt
    have h1 := G.minDegree_le_degree w; omega
  have hrem : (δ : ℝ) / (4 * ((n : ℝ) - 1)) ≤ 1 / 4 := by
    have hreal : (δ : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((δ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hδ_le_n1
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith [hpi, hmono, hrewrite_d, heval, hrem]

/-- Lower bound on proximity in terms of order, minimum degree, and diameter for a finite
connected $C_4$-free graph of order $n \ge 8$ and minimum degree $\delta \ge 3$:
$\pi(G) \ge \frac{(\delta^2 - 2\lfloor\delta/2\rfloor + 1)(d - 4)(d - 3)}{20(n - 1)}$. -/
theorem proximity_ge_of_cycleFour_free_diam
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ d : ℕ} (hδ : 3 ≤ δ) (hn : 8 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) (hdiam : G.diam = d) :
    (((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1) * ((d : ℝ) - 4) * ((d : ℝ) - 3)) /
      (20 * ((n : ℝ) - 1)) ≤ proximity G := by
  classical
  have : Nonempty V := hconn.nonempty
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  obtain ⟨-, hM8, hMcast⟩ := c4BallBound_props hδ
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rw [← hMcast]
  have hd_pos : 1 ≤ d := hdiam ▸ one_le_diam_of_connected hconn (by omega)
  have hd_ne1 : d ≠ 1 := hdiam ▸ not_diam_eq_one_of_cycleFour_free hc4 (by omega)
  have hd2 : 2 ≤ d := by omega
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · have hM_le_n : M ≤ n := hcard ▸ c4BallBound_le_card G hc4 hmin
    have h1_le_pi : 1 ≤ proximity G := one_le_proximity_of_connected hconn (by omega)
    have hM_le_10 : (M : ℝ) * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) / (20 * ((n : ℝ) - 1)) ≤ 1 := by
      have hMn_r : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM_le_n
      have hn8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_one (by positivity)]; nlinarith
    linarith [hM_le_10, h1_le_pi]
  · rcases le_or_gt d 4 with hd4 | hd5
    · have h3 : (0 : ℝ) ≤ (d : ℝ) - 3 := sub_nonneg.mpr (by exact_mod_cast hd3)
      have h4 : (d : ℝ) - 4 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hd4)
      have h_lhs : (M : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 3) / (20 * ((n : ℝ) - 1)) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        rw [mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M)
          (mul_nonpos_of_nonpos_of_nonneg h4 h3)
      exact h_lhs.trans (proximity_nonneg G)
    · obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
      obtain ⟨v₀, v_d, hv₀d⟩ := G.exists_dist_eq_diam
      obtain ⟨B, -, -, hBlower⟩ :=
        cycleFour_free_packing_bounds G hδ hd5 hconn hc4 hmin (hv₀d.trans hdiam) rfl
      have htr_u : (totalDistOn G u B : ℝ) ≤ (G.transmission u : ℝ) := by
        exact_mod_cast totalDistOn_le_transmission G u B
      rw [← hu, avgDist_def, hcard]
      calc ((M : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 3)) / (20 * ((n : ℝ) - 1))
          = ((M : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 3) / 20) / ((n : ℝ) - 1) := by rw [div_div]
        _ ≤ (G.transmission u : ℝ) / ((n : ℝ) - 1) :=
            div_le_div_of_nonneg_right ((hBlower u).trans htr_u) hn1_pos.le

/-- Upper bound on the difference between diameter and proximity for a finite connected
$C_4$-free graph of order $n \ge 6$ and minimum degree $\delta \ge 3$:
$\mathrm{diam}(G) - \pi(G) \le
\frac{15n}{4(\delta^2 - 2\lfloor\delta/2\rfloor + 1)} + \frac{7}{4}$. -/
theorem diam_sub_proximity_le_of_cycleFour_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 6 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (G.diam : ℝ) - proximity G ≤
      (15 * (n : ℝ)) / (4 * ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)) + 7 / 4 := by
  classical
  have : Nonempty V := hconn.nonempty
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  obtain ⟨-, hM8, hMcast⟩ := c4BallBound_props hδ
  have hM_le_n : M ≤ n := hcard ▸ c4BallBound_le_card G hc4 hmin
  have hn8 : 8 ≤ n := hM8.trans hM_le_n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rw [← hMcast]
  rcases le_or_gt G.diam 2 with hd2 | hd3
  · have h1_le_pi : 1 ≤ proximity G := one_le_proximity_of_connected hconn (by omega)
    have hd2_r : (G.diam : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hnonneg : (0 : ℝ) ≤ 15 * (n : ℝ) / (4 * (M : ℝ)) := by positivity
    linarith
  · have hpi := proximity_ge_of_cycleFour_free_diam G hδ hn8 hconn hc4 hcard hmin rfl
    rw [← hMcast] at hpi
    have hprod_nonneg : 0 ≤ ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) := by
      rcases le_or_gt (G.diam : ℝ) 4 with hd4 | hd4
      · have hd_nat : G.diam ≤ 4 := by exact_mod_cast hd4
        have : G.diam = 3 ∨ G.diam = 4 := by omega
        rcases this with h3 | h4 <;> [simp [h3]; simp [h4]]
      · exact mul_nonneg (by linarith) (by linarith)
    have hpi_n : (M : ℝ) * ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) / (20 * (n : ℝ)) ≤
        proximity G := by
      have hden : 20 * ((n : ℝ) - 1) ≤ 20 * (n : ℝ) := by linarith
      have hdiv :
          (M : ℝ) * ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) / (20 * (n : ℝ)) ≤
            (M : ℝ) * ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) / (20 * ((n : ℝ) - 1)) := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_left (mul_nonneg hM_pos.le hprod_nonneg) (by positivity) hden
      exact hdiv.trans hpi
    have hd_le_x₀ : (G.diam : ℝ) ≤ 5 * (n : ℝ) / (M : ℝ) := by
      have hfl := diam_le_of_cycleFour_free G hconn hc4 hcard hmin
      have hfl_r : (G.diam : ℝ) ≤
          (⌊(5 * (n : ℝ)) / ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)⌋ : ℝ) := by
        exact_mod_cast hfl
      rw [← hMcast] at hfl_r
      exact hfl_r.trans (Int.floor_le _)
    let x₀ : ℝ := 5 * (n : ℝ) / (M : ℝ)
    let D : ℝ := 20 * (n : ℝ) / (M : ℝ)
    have hD_pos : 0 < D := by positivity
    have hsum : x₀ + (G.diam : ℝ) ≤ 4 + 3 + D := by
      have heq : 2 * x₀ = 10 * (n : ℝ) / (M : ℝ) := by dsimp only [x₀]; ring
      have hD2 : D = 2 * (10 * (n : ℝ) / (M : ℝ)) := by dsimp only [D]; ring
      have hpos_m : 0 < 10 * (n : ℝ) / (M : ℝ) := by positivity
      linarith [hd_le_x₀]
    have hmono := linear_minus_quad_mono hD_pos hd_le_x₀ hsum
    have hrewrite_d :
        (G.diam : ℝ) - (M : ℝ) * ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) / (20 * (n : ℝ)) =
          (G.diam : ℝ) - ((G.diam : ℝ) - 4) * ((G.diam : ℝ) - 3) / D := by
      dsimp only [D]; field_simp
    have heval :
        x₀ - (x₀ - 4) * (x₀ - 3) / D =
          15 * (n : ℝ) / (4 * (M : ℝ)) + 7 / 4 - 3 * (M : ℝ) / (5 * (n : ℝ)) := by
      dsimp only [x₀, D]; field_simp; ring
    have hrem : 0 ≤ 3 * (M : ℝ) / (5 * (n : ℝ)) := by positivity
    linarith [hpi_n, hmono, hrewrite_d, heval, hrem]

end DiameterVsProximity

end Papers.arxiv_2106_02500
