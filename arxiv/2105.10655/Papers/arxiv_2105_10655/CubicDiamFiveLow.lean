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

public import Papers.arxiv_2105_10655.CubicDiamFive

import Mathlib.Tactic.IntervalCases

/-!
# Cubic Diameter-Five Obstruction: Low-Level Cases and Main Proposition

This module completes Proposition 5.1 (``) in Section 5 (``) of
Blas Fernández, Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced
graphs*, `arXiv:2105.10655` (v1), under standard Lean axioms, refuting $\ell = 3$ and $\ell = 2$
and concluding `prop_5_1_diam_ne_five` ($d \ne 5$ for cubic regular NDB graphs with $d \ge 3$ and
$\gamma = d + 1$).

## Main declarations

- `Papers.arxiv_2105_10655.diam_five_ell_eq_three`
- `Papers.arxiv_2105_10655.diam_five_ell_eq_two`
- `Papers.arxiv_2105_10655.prop_5_1_diam_ne_five`

## Source correspondence

- Section 5 (``), Proposition 5.1 ($\ell = 3$) and Figure 2(b) (``):
  `diam_five_ell_eq_three`.
- Section 5, Proposition 5.1 ($\ell = 2$): `diam_five_ell_eq_two`.
- Section 5, Proposition 5.1 (``): `prop_5_1_diam_ne_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

section LowCases

variable {V : Type*}

private lemma ne_of_layer_diff {G : SimpleGraph V} {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : a ≠ b :=
  fun heq ↦ Set.disjoint_left.mp (disjoint_distLayer hne) ha (heq ▸ hb)

private lemma dist_comm_eq {G : SimpleGraph V} {a b : V} (n : ℕ) (h : G.dist b a = n) :
    G.dist a b = n := by rw [SimpleGraph.dist_comm]; exact h

private lemma dist_le_add_one {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    (hab : G.Adj a b) (c : V) : G.dist a c ≤ G.dist b c + 1 := (dist_adj_bounds hconn hab c).1

private lemma dist_le_two_of_adj_adj {G : SimpleGraph V} (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 := by
  have := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at this; omega

private lemma dist_adj_bounds_10 {G : SimpleGraph V} (hconn : G.Connected) {x : ℕ → V}
    {a b : V} (hab : G.Adj a b) :
    G.dist a (x 1) ≤ G.dist b (x 1) + 1 ∧ G.dist b (x 1) ≤ G.dist a (x 1) + 1 ∧
      G.dist a (x 0) ≤ G.dist b (x 0) + 1 ∧ G.dist b (x 0) ≤ G.dist a (x 0) + 1 :=
  ⟨(dist_adj_bounds hconn hab (x 1)).1, (dist_adj_bounds hconn hab (x 1)).2,
    (dist_adj_bounds hconn hab (x 0)).1, (dist_adj_bounds hconn hab (x 0)).2⟩

private lemma eq_x_of_layer_ne [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (i : ℕ) (hℓ : geodesicExtraLevel G 5 x ≠ i)
    {a b : ℤ} {z : V} (hz : z ∈ distLayer G (x 1) (x 0) a b) (hi1 : 1 ≤ i := by omega)
    (hi5 : i ≤ 5 := by omega) (ha : a = (i : ℤ) - 1 := by omega) (hb : b = i := by omega) :
    z = x i := by
  subst ha hb; simpa [distLayer_ne_geodesicExtraLevel hndb hdiam hx hi1 hi5 hℓ.symm] using hz

private lemma mem_pair_of_layer_eq [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (i : ℕ) (hℓ : geodesicExtraLevel G 5 x = i)
    {a b : ℤ} {z : V} (hz : z ∈ distLayer G (x 1) (x 0) a b) (ha : a = (i : ℤ) - 1 := by omega)
    (hb : b = i := by omega) : z = geodesicExtraVert G 5 x ∨ z = x i := by
  subst ha hb; have hL := distLayer_geodesicExtraLevel hndb hdiam hx
  rw [hℓ] at hL; rw [hL] at hz; exact hz

private lemma five_le_dist_x0_add_x5 {G : SimpleGraph V} (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (a : V) : 5 ≤ G.dist a (x 0) + G.dist a (x 5) := by
  have := hx.dist_endpoints; have := hconn.dist_triangle (u := x 0) (v := a) (w := x 5)
  rw [SimpleGraph.dist_comm (u := x 0) (v := a)] at this; omega

private lemma three_le_dist_x0_of_dist_x5_eq_two {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {a : V} (ha5 : G.dist a (x 5) = 2) :
    3 ≤ G.dist a (x 0) := by have := five_le_dist_x0_add_x5 hconn hx a; omega

private lemma geodesic_dist10 {G : SimpleGraph V} {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    (k : ℕ) (hk1 : 1 ≤ k := by omega) (hk5 : k ≤ 5 := by omega) :
    G.dist (x k) (x 1) = k - 1 ∧ G.dist (x k) (x 0) = k :=
  ⟨hx.dist_eq_of_ge hk1 hk5, hx.dist_eq_of_ge (Nat.zero_le k) hk5⟩

private lemma gne {G : SimpleGraph V} {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (i j : ℕ)
    (hi : i ≤ 5 := by omega) (hj : j ≤ 5 := by omega) (hij : i ≠ j := by omega) : x i ≠ x j :=
  geodesic_five_ne hx hi hj hij

private lemma notMem_neighborSet_x3_of_equidist [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    (hNx3 : G.neighborSet (x 3) = {x 2, x 4, geodesicExtraVert G 5 x})
    {a : V} {i : ℤ} (ha : a ∈ distLayer G (x 1) (x 0) i i) : a ∉ G.neighborSet (x 3) := by
  intro haN; rw [hNx3] at haN; obtain ⟨ha1, ha0⟩ := mem_distLayer.mp ha
  have := geodesicExtraVert_dist_one hndb hdiam hx
  have := geodesicExtraVert_dist_zero (G := G) (d := 5) (x := x)
  have := two_le_geodesicExtraLevel hndb hdiam hx
  have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 4
  rcases haN with rfl | rfl | rfl <;> omega

private lemma notMem_closerSet_45_of_layers {G : SimpleGraph V} {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) {u v : V}
    (hcl45 : G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1, x 0, u})
    {i j : ℤ} (hv : v ∈ distLayer G (x 1) (x 0) i j) (hvu : v ≠ u)
    (hij : 1 ≤ j ∧ j ≤ 3 ∧ j ≤ i) : v ∉ G.closerSet (x 4) (x 5) := by
  intro hmem; rw [hcl45] at hmem; obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv
  have := geodesic_dist10 hx 4; have := geodesic_dist10 hx 3
  have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 1
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | omega | { simp at hv0; omega } | exact hvu rfl

private lemma pred_layer_of_equidist {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {n : ℕ} {a : V}
    (ha1 : (G.dist a (x 1) : ℤ) = (n : ℤ) + 1) (ha0 : (G.dist a (x 0) : ℤ) = (n : ℤ) + 1) :
    ∃ p : V, G.Adj p a ∧ (p ∈ distLayer G (x 1) (x 0) (n : ℤ) (n : ℤ) ∨
      p ∈ distLayer G (x 1) (x 0) (n : ℤ) ((n : ℤ) + 1)) := by
  obtain ⟨p, hap, hp1⟩ := exists_pred_dist_right hconn (n := n) (a := x 1) (b := a)
    (by rw [SimpleGraph.dist_comm]; omega)
  have := dist_comm_eq n hp1; have := dist_adj_bounds hconn hap (x 0)
  have htri := hconn.dist_triangle (u := p) (v := x 1) (w := x 0)
  have hadj10 : G.Adj (x 1) (x 0) := by simpa using (hx.adj (by omega : 0 < 5)).symm
  rw [dist_eq_one_iff_adj.mpr hadj10] at htri; exact ⟨p, hap, by simp only [mem_distLayer]; omega⟩

private lemma mem_33_or_23_of_adj_22 {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {v a : V}
    (hv : v ∈ distLayer G (x 1) (x 0) 2 2) (hva : G.Adj v a) (ha0 : 3 ≤ G.dist a (x 0)) :
    a ∈ distLayer G (x 1) (x 0) 3 3 ∨ a ∈ distLayer G (x 1) (x 0) 2 3 := by
  have ha_in := lemma_2_1_ii hconn (by simpa using (hx.adj (by omega : 0 < 5)).symm) hv hva
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at ha_in
  rcases ha_in with (((((h | h) | h) | h) | h) | h) | h <;>
    first | exact .inl h | exact .inr h | { obtain ⟨_, h'⟩ := mem_distLayer.mp h; omega }

private lemma dist_x5_eq_two_of_dist33 {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    {u v : V} (hcl45 : G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1, x 0, u})
    (hu1 : G.dist u (x 1) ≤ 2) (hx3v : G.Adj (x 3) v)
    (hv_33 : v ∈ distLayer G (x 1) (x 0) 3 3) : G.dist v (x 5) = 2 := by
  obtain ⟨hv1, _⟩ := mem_distLayer.mp hv_33
  have hv_not45 := notMem_closerSet_45_of_layers hx hcl45 hv_33
    (fun h ↦ by rw [h] at hv1; omega) (by omega)
  have hx34 : G.Adj (x 3) (x 4) := by simpa using hx.adj (by omega : 3 < 5)
  have := dist_le_two_of_adj_adj hndb.connected hx3v.symm hx34
  have := five_le_dist_x0_add_x5 hndb.connected hx v
  have : G.dist v (x 5) ≤ G.dist v (x 4) := by
    rw [hndb.connected.mem_closerSet_iff] at hv_not45; omega
  omega

private lemma common_neighbor_44 [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (hℓ4 : geodesicExtraLevel G 5 x ≠ 4)
    {v c z₄ : V} (hv_33 : v ∈ distLayer G (x 1) (x 0) 3 3) (hvc : G.Adj v c)
    (hcx5 : G.Adj c (x 5)) (hNx4 : G.neighborSet (x 4) = {x 3, x 5, z₄}) (hvz : v ≠ z₄) :
    c ∈ distLayer G (x 1) (x 0) 4 4 := by
  obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv_33
  have := dist_adj_bounds_10 hndb.connected (x := x) hvc
  have := dist_adj_bounds_10 hndb.connected (x := x) hcx5
  have := geodesic_dist10 hx 5; have : G.dist (x 5) (x 0) = 5 := dist_comm_eq 5 hx.dist_endpoints
  by_cases h3 : G.dist c (x 1) = 3
  · have hv_in : v ∈ G.neighborSet (x 4) := eq_x_of_layer_ne hndb hdiam hx 4 hℓ4
      (mem_distLayer.mpr (by omega) : c ∈ distLayer G (x 1) (x 0) 3 4) ▸ hvc.symm
    have := geodesic_dist10 hx 3; rw [hNx4] at hv_in
    rcases hv_in with rfl | rfl | rfl <;> first | omega | exact absurd rfl hvz
  · exact mem_distLayer.mpr (by omega)

private lemma closerSet_eq_six_of_layers [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) {p q a b : V} (hpq : G.Adj p q)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ i₅ j₅ i₆ j₆ : ℤ}
    (hsub : ({v₁, v₂, v₃, v₄, v₅, v₆} : Set V) ⊆ G.closerSet p q)
    (hm1 : v₁ ∈ distLayer G a b i₁ j₁) (hm2 : v₂ ∈ distLayer G a b i₂ j₂)
    (hm3 : v₃ ∈ distLayer G a b i₃ j₃) (hm4 : v₄ ∈ distLayer G a b i₄ j₄)
    (hm5 : v₅ ∈ distLayer G a b i₅ j₅) (hm6 : v₆ ∈ distLayer G a b i₆ j₆)
    (hnd : [(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄), (i₅, j₅), (i₆, j₆)].Nodup) :
    G.closerSet p q = {v₁, v₂, v₃, v₄, v₅, v₆} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  rcases hnd with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
    ⟨h45, h46⟩, h56⟩
  refine closerSet_eq_of_subset_ncard hndb hpq hsub ?_
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_pair (ne_of_layer_diff hm5 hm6 h56)] <;>
    simp [ne_of_layer_diff hm4 hm5 h45, ne_of_layer_diff hm4 hm6 h46,
      ne_of_layer_diff hm3 hm4 h34, ne_of_layer_diff hm3 hm5 h35, ne_of_layer_diff hm3 hm6 h36,
      ne_of_layer_diff hm2 hm3 h23, ne_of_layer_diff hm2 hm4 h24, ne_of_layer_diff hm2 hm5 h25,
      ne_of_layer_diff hm2 hm6 h26, ne_of_layer_diff hm1 hm2 h12, ne_of_layer_diff hm1 hm3 h13,
      ne_of_layer_diff hm1 hm4 h14, ne_of_layer_diff hm1 hm5 h15, ne_of_layer_diff hm1 hm6 h16]

private lemma mem_closerSet_x2x1_of_dist33 {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {v : V} (hx3v : G.Adj (x 3) v)
    (hv1 : (G.dist v (x 1) : ℤ) = 3) : v ∈ G.closerSet (x 2) (x 1) := by
  have := dist_le_two_of_adj_adj hconn hx3v.symm (by simpa using (hx.adj (by omega : 2 < 5)).symm)
  exact mem_closerSet_of_dist_lt hconn (by omega)

private lemma mem_closerSet_x2x1_of_dist33_adj {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {v a : V} (hx3v : G.Adj (x 3) v)
    (ha1 : (G.dist a (x 1) : ℤ) = 4) (hva : G.Adj v a) : a ∈ G.closerSet (x 2) (x 1) := by
  have := dist_le_add_one hconn hva.symm (x 2)
  have := dist_le_two_of_adj_adj hconn hx3v.symm (by simpa using (hx.adj (by omega : 2 < 5)).symm)
  exact mem_closerSet_of_dist_lt hconn (by omega)

private lemma mem_closerSet_x2x1_of_x4_adj {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {z : V} (hx4z : G.Adj (x 4) z)
    (hz1 : (G.dist z (x 1) : ℤ) = 4) : z ∈ G.closerSet (x 2) (x 1) := by
  have htri := dist_le_add_one hconn hx4z.symm (x 2)
  rw [hx.dist_eq_of_ge (by omega : 2 ≤ 4) (by omega)] at htri
  exact mem_closerSet_of_dist_lt hconn (by omega)

private lemma contra_seven_x2x1_geodesic [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    {a b c : V} {ia ja ib jb ic jc : ℤ}
    (ha : a ∈ distLayer G (x 1) (x 0) ia ja) (hb : b ∈ distLayer G (x 1) (x 0) ib jb)
    (hc : c ∈ distLayer G (x 1) (x 0) ic jc)
    (hab : (ia, ja) ≠ (ib, jb)) (hac : (ia, ja) ≠ (ic, jc)) (hbc : (ib, jb) ≠ (ic, jc))
    (ha_eq : a ∈ G.equidistantSet (x 1) (x 0)) (hb_eq : b ∈ G.equidistantSet (x 1) (x 0))
    (hc_not : c ∈ G.equidistantSet (x 1) (x 0) ∨ c ∉ ({x 2, x 3, x 4, x 5} : Set V))
    (ha_cl : a ∈ G.closerSet (x 2) (x 1)) (hb_cl : b ∈ G.closerSet (x 2) (x 1))
    (hc_cl : c ∈ G.closerSet (x 2) (x 1)) : False := by
  have hsub10 : ({x 2, x 3, x 4, x 5} : Set V) ⊆ G.closerSet (x 1) (x 0) := by
    rintro t (rfl | rfl | rfl | rfl) <;> exact hx.mem_closerSet_one_zero (by omega) (by omega)
  have hsub21 : ({x 2, x 3, x 4, x 5} : Set V) ⊆ G.closerSet (x 2) (x 1) := by
    rintro t (rfl | rfl | rfl | rfl) <;> exact hx.mem_closerSet_two_one (by omega) (by omega)
  have hdisj : Disjoint ({x 2, x 3, x 4, x 5} : Set V) {a, b, c} := by
    rw [Set.disjoint_left]; intro t ht hmem
    have h10 := Set.disjoint_left.mp (G.disjoint_closerSet_equidistantSet (x 1) (x 0)) (hsub10 ht)
    rcases hmem with rfl | rfl | rfl <;>
      first | exact h10 ha_eq | exact h10 hb_eq | exact hc_not.elim h10 (· ht)
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (ne_of_layer_diff hb hc hbc)]
    rintro (h | h) <;>
      first | exact ne_of_layer_diff ha hb hab h | exact ne_of_layer_diff ha hc hac h
  have h4 : ({x 2, x 3, x 4, x 5} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair (gne hx 4 5)]
    · rintro (h | h) <;> first | exact (gne hx 3 4) h | exact (gne hx 3 5) h
    · rintro (h | h | h) <;>
        first | exact (gne hx 2 3) h | exact (gne hx 2 4) h | exact (gne hx 2 5) h
  have hU : ({x 2, x 3, x 4, x 5} ∪ {a, b, c} : Set V) ⊆ G.closerSet (x 2) (x 1) :=
    Set.union_subset hsub21 (by rintro t (rfl | rfl | rfl) <;> assumption)
  have : ({x 2, x 3, x 4, x 5} ∪ {a, b, c} : Set V).ncard = 7 := by
    rw [Set.ncard_union_eq hdisj, h4, h3]
  exact false_of_subset_closerSet_lt hndb (hx.adj (by omega : 1 < 5)).symm hU (by omega)

private lemma x_four_adj_mem_44_of_ell_le_three [Finite V] {G : SimpleGraph V}
    (hdiam : G.diam = 5) (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 2 ∨
      (geodesicExtraLevel G 5 x = 3 ∧ ¬ G.Adj (x 4) (geodesicExtraVert G 5 x)))
    {z : V} (hx4z : G.Adj (x 4) z) (hz_ne3 : z ≠ x 3) (hz_ne5 : z ≠ x 5) :
    z ∈ distLayer G (x 1) (x 0) 4 4 := by
  have hz_in := lemma_2_1_iii hndb.connected (by simpa using (hx.adj (by omega : 0 < 5)).symm)
    (hx.mem_distLayer_one_zero (i := 4) (by omega) (by omega)) hx4z
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at hz_in
  rcases hz_in with ((((h23 | h33) | h34) | h43) | h44) | h45
  · rcases hℓ with h2 | ⟨h3, hnu⟩
    · exact absurd (eq_x_of_layer_ne hndb hdiam hx 3 (by omega) h23) hz_ne3
    · rcases mem_pair_of_layer_eq hndb hdiam hx 3 h3 h23 with rfl | rfl <;>
        first | exact absurd hx4z hnu | exact absurd rfl hz_ne3
  · exact absurd hx4z (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inr h33))
  · refine absurd (eq_x_of_layer_ne hndb hdiam hx 4 ?_ h34) hx4z.ne.symm
    rcases hℓ with h | ⟨h, _⟩ <;> omega
  · exact absurd hx4z (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inl h43))
  · exact h44
  · refine absurd (eq_x_of_layer_ne hndb hdiam hx 5 ?_ h45) hz_ne5
    rcases hℓ with h | ⟨h, _⟩ <;> omega

private lemma adj_x_three_mem_33_or_u [Finite V] {G : SimpleGraph V}
    (hdiam : G.diam = 5) (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 2 ∨
      geodesicExtraLevel G 5 x = 3)
    {a : V} (hx3a : G.Adj (x 3) a) (ha2 : a ≠ x 2) (ha4 : a ≠ x 4) :
    a ∈ distLayer G (x 1) (x 0) 3 3 ∨ a = geodesicExtraVert G 5 x := by
  have ha_in := lemma_2_1_iii hndb.connected (by simpa using (hx.adj (by omega : 0 < 5)).symm)
    (hx.mem_distLayer_one_zero (i := 3) (by omega) (by omega)) hx3a
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at ha_in
  rcases ha_in with ((((h12 | h22) | h23) | h32) | h33) | h34
  · rcases hℓ with h2 | h3
    · rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx h2,
        Set.mem_insert_iff, Set.mem_singleton_iff] at h12
      rcases h12 with rfl | rfl <;> first | exact .inr rfl | exact absurd rfl ha2
    · rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega),
        Set.mem_singleton_iff] at h12; exact absurd h12 ha2
  · exact absurd hx3a (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inr h22))
  · rcases hℓ with h2 | h3
    · exact absurd (eq_x_of_layer_ne hndb hdiam hx 3 (by omega) h23) hx3a.ne.symm
    · rcases mem_pair_of_layer_eq hndb hdiam hx 3 h3 h23 with rfl | rfl <;>
        first | exact .inr rfl | exact absurd rfl hx3a.ne.symm
  · exact absurd hx3a (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inl h32))
  · exact .inl h33
  · refine absurd (eq_x_of_layer_ne hndb hdiam hx 4 ?_ h34) ha4; rcases hℓ with h | h <;> omega

private lemma adj_x_two_of_ell_eq_two [Finite V] {G : SimpleGraph V}
    (hdiam : G.diam = 5) (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 2)
    (h11_empty : distLayer G (x 1) (x 0) 1 1 = ∅)
    {a : V} (hx2a : G.Adj (x 2) a) (ha1 : a ≠ x 1) (ha3 : a ≠ x 3) :
    a = geodesicExtraVert G 5 x ∨ a ∈ distLayer G (x 1) (x 0) 2 1 ∨
      a ∈ distLayer G (x 1) (x 0) 2 2 := by
  have hadj10 : G.Adj (x 1) (x 0) := by simpa using (hx.adj (by omega : 0 < 5)).symm
  have ha_in := lemma_2_1_iii hndb.connected hadj10
    (hx.mem_distLayer_one_zero (i := 2) (by omega) (by omega)) hx2a
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at ha_in
  rcases ha_in with ((((h01 | h11) | h12) | h21) | h22) | h23
  · rw [distLayer_zero_one hndb.connected hadj10, Set.mem_singleton_iff] at h01
    exact absurd h01 ha1
  · rw [h11_empty] at h11; exact h11.elim
  · rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h12
    rcases h12 with rfl | rfl <;> first | exact .inl rfl | exact absurd rfl hx2a.ne.symm
  · exact .inr (.inl h21)
  · exact .inr (.inr h22)
  · exact absurd (eq_x_of_layer_ne hndb hdiam hx 3 (by omega) h23) ha3

private lemma contra_seven_u_34 [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (hℓ3 : 3 ≤ geodesicExtraLevel G 5 x)
    {a b : V} {ia ja ib jb : ℤ} (ha : a ∈ distLayer G (x 1) (x 0) ia ja)
    (hb : b ∈ distLayer G (x 1) (x 0) ib jb) (h1 : (ia, ja) ≠ (ib, jb))
    (h2 : (ia, ja) ≠ ((geodesicExtraLevel G 5 x : ℤ) - 1, (geodesicExtraLevel G 5 x : ℤ)))
    (h3 : (ib, jb) ≠ ((geodesicExtraLevel G 5 x : ℤ) - 1, (geodesicExtraLevel G 5 x : ℤ)))
    (ha_eq : a ∈ G.equidistantSet (x 1) (x 0)) (hb_eq : b ∈ G.equidistantSet (x 1) (x 0))
    (ha_cl : a ∈ G.closerSet (x 2) (x 1)) (hb_cl : b ∈ G.closerSet (x 2) (x 1)) : False :=
  contra_seven_x2x1_geodesic hndb hx ha hb (geodesicExtraVert_mem_distLayer hndb hdiam hx)
    h1 h2 h3 ha_eq hb_eq (.inr (by
      rintro (h | h | h | h) <;> exact geodesicExtraVert_ne_x hndb hdiam hx (by omega) h))
    ha_cl hb_cl (geodesicExtraVert_mem_closerSet_two_one_of_three_le hndb hdiam hx hℓ3)

private lemma not_adj_x_four_u_of_ell_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 5)
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    (hℓ : geodesicExtraLevel G 5 x = 3) : ¬ G.Adj (x 4) (geodesicExtraVert G 5 x) := by
  set u := geodesicExtraVert G 5 x; intro hx4u
  have hu1 : G.dist u (x 1) = 2 := by rw [geodesicExtraVert_dist_one hndb hdiam hx, hℓ]
  have hx2u : G.Adj (x 2) u := by
    simpa [u, hℓ] using (adj_geodesicExtraVert_pred_level hndb hdiam hx).symm
  have hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i := fun hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have hnx3u : ¬ G.Adj (x 3) u := fun hx3u ↦
    not_adj_of_common_two_neighbors hreg (by omega) hndb hx3u.symm hx2u.symm hx4u.symm
      (gne hx 3 2) (gne hx 3 4) (gne hx 2 4)
      (hx.adj (by omega : 2 < 5)) (hx.adj (by omega : 3 < 5)).symm
  obtain ⟨v₂, hx3v₂, hv₂_ne2, hv₂_ne4⟩ := exists_third_neighbor hreg (x 3) (x 2) (x 4)
  have hv₂_33 : v₂ ∈ distLayer G (x 1) (x 0) 3 3 := by
    rcases adj_x_three_mem_33_or_u hdiam hndb hx (.inr hℓ) hx3v₂ hv₂_ne2 hv₂_ne4 with h | rfl
    · exact h
    · exact absurd hx3v₂ hnx3u
  obtain ⟨hv₂1, _⟩ := mem_distLayer.mp hv₂_33
  have hu_cl45 : u ∈ G.closerSet (x 4) (x 5) := by
    have := five_le_dist_x0_add_x5 hndb.connected hx u
    have : G.dist u (x 0) = 3 := by rw [geodesicExtraVert_dist_zero, hℓ]
    have := dist_eq_one_iff_adj.mpr hx4u.symm
    exact mem_closerSet_of_dist_lt hndb.connected (by omega)
  have hcl45 := closerSet_four_five_eq_insert_u hndb hx hu_cl45 hu_ne
  obtain ⟨v₃, hv₂v₃, hv₃x₅⟩ := exists_common_neighbor_of_dist_eq_two hndb.connected
    (dist_x5_eq_two_of_dist33 hndb hx hcl45 (by omega) hx3v₂ hv₂_33)
  have hNx4 : G.neighborSet (x 4) = {x 3, x 5, u} := neighborSet_eq_triple hreg
    (hx.adj (by omega : 3 < 5)).symm (hx.adj (by omega : 4 < 5)) hx4u (gne hx 3 5)
    (hu_ne (by omega)).symm (hu_ne (by omega)).symm
  have hv₃_44 := common_neighbor_44 hndb hdiam hx (by omega) hv₂_33 hv₂v₃ hv₃x₅ hNx4
    (fun h ↦ by rw [h] at hv₂1; omega)
  obtain ⟨hv₃1, _⟩ := mem_distLayer.mp hv₃_44
  exact contra_seven_u_34 hndb hdiam hx (by omega) hv₂_33 hv₃_44 (by decide)
    (by rw [hℓ]; decide) (by rw [hℓ]; decide)
    (distLayer_sub_equidistantSet hndb.connected _ _ 3 hv₂_33)
    (distLayer_sub_equidistantSet hndb.connected _ _ 4 hv₃_44)
    (mem_closerSet_x2x1_of_dist33 hndb.connected hx hx3v₂ hv₂1)
    (mem_closerSet_x2x1_of_dist33_adj hndb.connected hx hx3v₂ hv₃1 hv₂v₃)

/-- Refutation of the case `geodesicExtraLevel G 5 x = 3` in a cubic diameter-`5` regular NDB
graph with `γ = 6`. -/
theorem diam_five_ell_eq_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 5)
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 3) : False := by
  set u := geodesicExtraVert G 5 x
  have hadj10 : G.Adj (x 1) (x 0) := by simpa using (hx.adj (by omega : 0 < 5)).symm
  have hx23 : G.Adj (x 2) (x 3) := by simpa using hx.adj (by omega : 2 < 5)
  have hx34 : G.Adj (x 3) (x 4) := by simpa using hx.adj (by omega : 3 < 5)
  obtain ⟨w, _, v, hw_sing, _, _, _, hNw, hv_mem, _, hNx1⟩ :=
    three_le_ell_setup hreg (by omega) hdiam hndb hx (by omega)
  have hu0 : G.dist u (x 0) = 3 := by rw [geodesicExtraVert_dist_zero, hℓ]
  have hu1 : G.dist u (x 1) = 2 := by rw [geodesicExtraVert_dist_one hndb hdiam hx, hℓ]
  have hx2u : G.Adj (x 2) u := by
    simpa [u, hℓ] using (adj_geodesicExtraVert_pred_level hndb hdiam hx).symm
  have hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i := fun hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have hnx4u : ¬ G.Adj (x 4) u := not_adj_x_four_u_of_ell_eq_three hreg hdiam hndb hx hℓ
  obtain ⟨z, hx4z, hz_ne3, hz_ne5⟩ := exists_third_neighbor hreg (x 4) (x 3) (x 5)
  have hz_44 :=
    x_four_adj_mem_44_of_ell_le_three hdiam hndb hx (.inr ⟨hℓ, hnx4u⟩) hx4z hz_ne3 hz_ne5
  have hNx4 : G.neighborSet (x 4) = {x 3, x 5, z} := neighborSet_eq_triple hreg hx34.symm
    (hx.adj (by omega : 4 < 5)) hx4z (gne hx 3 5) hz_ne3.symm hz_ne5.symm
  obtain ⟨s₀, hs₀⟩ := Set.ncard_eq_one.mp (prop_3_2_ii hndb hdiam hx (by omega))
  have hz_eq_s₀ : z = s₀ := by
    simpa using (hs₀ ▸ .inl (.inl (mem_geodesicSetA.mpr
      ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx4z, hz_44⟩)) : z ∈ ({s₀} : Set V))
  subst hz_eq_s₀
  have h_only_z : ∀ {a : V}, a ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x ∪
      (G.neighborSet u ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2)) →
      a = z := fun {a} ha ↦ by simpa using (hs₀ ▸ (by simpa [u, hℓ] using ha) : a ∈ ({z} : Set V))
  obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_44
  have hx3u : G.Adj (x 3) u := by
    obtain ⟨a, hx3a, ha_ne2, ha_ne4⟩ := exists_third_neighbor hreg (x 3) (x 2) (x 4)
    rcases adj_x_three_mem_33_or_u hdiam hndb hx (.inr hℓ) hx3a ha_ne2 ha_ne4 with h33 | rfl
    · obtain ⟨_, ha0⟩ := mem_distLayer.mp h33
      have ha_eq := h_only_z (.inl (.inl (mem_geodesicSetA.mpr
        ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx3a, h33⟩)))
      rw [ha_eq] at ha0; omega
    · exact hx3a
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} := neighborSet_eq_triple hreg hx23.symm hx34
    hx3u (gne hx 2 4) (hu_ne (by omega)).symm (hu_ne (by omega)).symm
  have hNx2 : G.neighborSet (x 2) = {x 1, x 3, u} := neighborSet_eq_triple hreg
    (hx.adj (by omega : 1 < 5)).symm hx23 hx2u (gne hx 1 3)
    (hu_ne (by omega)).symm (hu_ne (by omega)).symm
  have hD22 : distLayer G (x 1) (x 0) 2 2 = {v} := by
    ext a; simp only [Set.mem_singleton_iff]; refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ hv_mem⟩
    obtain ⟨ha1, ha0⟩ := mem_distLayer.mp ha
    obtain ⟨p, hx1p, hpa⟩ := exists_pred_dist_left hndb.connected (n := 1) (a := x 1) (b := a)
      (by rw [SimpleGraph.dist_comm]; omega)
    have hp_mem : p ∈ G.neighborSet (x 1) := hx1p; rw [hNx1] at hp_mem
    have hap : G.Adj p a := dist_eq_one_iff_adj.mp hpa
    rcases hp_mem with rfl | rfl | hpw
    · have := dist_eq_one_iff_adj.mpr hap; rw [SimpleGraph.dist_comm] at this; omega
    · have ha_in : a ∈ G.neighborSet (x 2) := hap; rw [hNx2] at ha_in
      have := geodesic_dist10 hx 3
      rcases ha_in with rfl | rfl | rfl <;> first | simp at ha1 | omega
    · have ha_in : a ∈ G.neighborSet w := (by simpa using hpw : p = w) ▸ hap; rw [hNw] at ha_in
      rcases ha_in with rfl | rfl | rfl <;> first | simp at ha0 | simp at ha1 | rfl
  have huv : G.Adj u v := by
    obtain ⟨a, hua, ha_ne2, ha_ne3⟩ := exists_third_neighbor hreg u (x 2) (x 3)
    have ha_in := lemma_2_1_iii hndb.connected hadj10
      (geodesicExtraVert_mem_distLayer hndb hdiam hx) hua
    simp only [hℓ, Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at ha_in
    rcases ha_in with ((((h12 | h22) | h23) | h32) | h33) | h34
    · rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega),
        Set.mem_singleton_iff] at h12; exact absurd h12 ha_ne2
    · rw [hD22, Set.mem_singleton_iff] at h22; exact h22 ▸ hua
    · rcases mem_pair_of_layer_eq hndb hdiam hx 3 hℓ h23 with rfl | rfl <;>
        first | exact absurd rfl hua.ne | exact absurd rfl ha_ne3
    · obtain ⟨ha1, _⟩ := mem_distLayer.mp h32
      have h_eq := h_only_z (.inr ⟨hua, .inr h32⟩); rw [h_eq] at ha1; omega
    · obtain ⟨ha1, _⟩ := mem_distLayer.mp h33
      have h_eq := h_only_z (.inr ⟨hua, .inl h33⟩); rw [h_eq] at ha1; omega
    · exact absurd (eq_x_of_layer_ne hndb hdiam hx 4 (by omega) h34 ▸ hua.symm) hnx4u
  have hu_cl45 : u ∈ G.closerSet (x 4) (x 5) := by
    by_contra hu_not
    have := dist_le_two_of_adj_adj hndb.connected hx3u.symm hx34
    have := five_le_dist_x0_add_x5 hndb.connected hx u
    have : G.dist u (x 5) ≤ G.dist u (x 4) := by
      rw [hndb.connected.mem_closerSet_iff] at hu_not; omega
    obtain ⟨q, huq, hqx₅⟩ := exists_common_neighbor_of_dist_eq_two hndb.connected
      (by omega : G.dist u (x 5) = 2)
    have := dist_adj_bounds_10 hndb.connected (x := x) huq
    have := dist_adj_bounds_10 hndb.connected (x := x) hqx₅; have := geodesic_dist10 hx 5
    have : G.dist (x 5) (x 0) = 5 := dist_comm_eq 5 hx.dist_endpoints
    exact hnx4u (eq_x_of_layer_ne hndb hdiam hx 4 (by omega)
      (mem_distLayer.mpr (by omega) : q ∈ distLayer G (x 1) (x 0) 3 4) ▸ huq.symm)
  have hcl45 := closerSet_four_five_eq_insert_u hndb hx hu_cl45 hu_ne
  have hw_mem : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  obtain ⟨hw1, hw0⟩ := mem_distLayer.mp hw_mem
  have hw_not45 := notMem_closerSet_45_of_layers hx hcl45 hw_mem
    (fun h ↦ by rw [h] at hw0; omega) (by omega)
  have hw_dist5 : G.dist w (x 5) = 4 := by
    have := hndb.connected.dist_triangle (u := w) (v := x 1) (w := x 4)
    have := hx.dist_eq (by omega : 1 ≤ 4) (by omega : 4 ≤ 5)
    have := five_le_dist_x0_add_x5 hndb.connected hx w
    have : G.dist w (x 5) ≤ G.dist w (x 4) := by
      rw [hndb.connected.mem_closerSet_iff] at hw_not45; omega
    omega
  obtain ⟨q, hq, hq0, hq5⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected hw_dist5
  have hv₁_eq : q 1 = v := by
    have hmem : q 1 ∈ G.neighborSet w := hq0 ▸ hq.adj (by omega); rw [hNw] at hmem
    have hq1_5 : G.dist (q 1) (x 5) = 3 := by
      simpa [hq5] using hq.dist_eq (by omega : 1 ≤ 4) (by omega)
    rcases hmem with h | h | h
    · rw [h, hx.dist_endpoints] at hq1_5; omega
    · rw [h, hx.dist_eq (by omega : 1 ≤ 5) (by omega)] at hq1_5; omega
    · exact h
  set v₂ := q 2; set v₃ := q 3
  have hvv₂ : G.Adj v v₂ := hv₁_eq ▸ hq.adj (by omega : 1 < 4)
  have hv₂v₃ : G.Adj v₂ v₃ := hq.adj (by omega : 2 < 4)
  have hv₃x₅ : G.Adj v₃ (x 5) := hq5 ▸ hq.adj (by omega : 3 < 4)
  have hv₂_33 : v₂ ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hq2_5 : G.dist v₂ (x 5) = 2 := by
      simpa [hq5] using hq.dist_eq (by omega : 2 ≤ 4) (by omega)
    rcases mem_33_or_23_of_adj_22 hndb.connected hx hv_mem hvv₂
        (three_le_dist_x0_of_dist_x5_eq_two hndb.connected hx hq2_5) with h33 | h23
    · exact h33
    · rcases mem_pair_of_layer_eq hndb hdiam hx 3 hℓ h23 with h | h
      · rw [show v₂ = u from h] at hq2_5; have := hndb.connected.mem_closerSet_iff.mp hu_cl45
        have : 0 < G.dist u (x 4) :=
          Nat.pos_of_ne_zero fun h0 ↦ hu_ne (by omega) (hndb.connected.dist_eq_zero_iff.mp h0)
        have : G.dist u (x 4) ≠ 1 := fun h1 ↦ hnx4u (dist_eq_one_iff_adj.mp h1).symm; omega
      · exact absurd (h ▸ hvv₂.symm) (notMem_neighborSet_x3_of_equidist hndb hdiam hx hNx3 hv_mem)
  obtain ⟨hv₂1, hv₂0⟩ := mem_distLayer.mp hv₂_33
  have hv₃_44 := common_neighbor_44 hndb hdiam hx (by omega) hv₂_33 hv₂v₃ hv₃x₅ hNx4
    (fun h ↦ by rw [h] at hv₂0; omega)
  have hwv : G.Adj w v := by change v ∈ G.neighborSet w; rw [hNw]; simp
  have hw0_adj : G.Adj w (x 0) := dist_eq_one_iff_adj.mp (by omega : G.dist w (x 0) = 1)
  obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv_mem
  have hNu : G.neighborSet u = {x 2, x 3, v} := neighborSet_eq_triple hreg hx2u.symm hx3u.symm huv
    (hx.adj (by omega : 2 < 5)).ne
    (fun h ↦ by rw [← h, hx.dist_eq_of_ge (by omega : 1 ≤ 2) (by omega)] at hv1; omega)
    (fun h ↦ by rw [← h, hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega)] at hv0; omega)
  have hNv : G.neighborSet v = {w, u, v₂} := neighborSet_eq_triple hreg hwv.symm huv.symm hvv₂
    (fun h ↦ by rw [h] at hw0; omega) (fun h ↦ by rw [h] at hw0; omega)
    (fun h ↦ by rw [show u = v₂ from h] at hu1; omega)
  have hD33 : distLayer G (x 1) (x 0) 3 3 = {v₂} := by
    ext a; simp only [Set.mem_singleton_iff]; refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ hv₂_33⟩
    obtain ⟨ha1, ha0⟩ := mem_distLayer.mp ha
    obtain ⟨p, hap, hp⟩ := pred_layer_of_equidist hndb.connected hx (n := 2) ha1 ha0
    simp only [Nat.cast_ofNat] at hp
    rcases hp with h22 | h23
    · rw [hD22, Set.mem_singleton_iff] at h22
      have ha_in : a ∈ G.neighborSet v := h22 ▸ hap; rw [hNv] at ha_in
      rcases ha_in with rfl | rfl | rfl <;> first | omega | rfl
    · rcases mem_pair_of_layer_eq hndb hdiam hx 3 hℓ h23 with rfl | rfl
      · have ha_in : a ∈ G.neighborSet u := hap; rw [hNu] at ha_in
        have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 3
        rcases ha_in with rfl | rfl | rfl <;> omega
      · exact absurd hap (notMem_neighborSet_x3_of_equidist hndb hdiam hx hNx3 ha)
  obtain ⟨hv₃1, hv₃0⟩ := mem_distLayer.mp hv₃_44
  have hWwx₀ : G.closerSet w (x 0) = {w, v, u, v₂, v₃, x 5} := by
    have hsub : ({w, v, u, v₂, v₃, x 5} : Set V) ⊆ G.closerSet w (x 0) := by
      have := dist_le_two_of_adj_adj hndb.connected hvv₂.symm hwv.symm
      have := dist_eq_one_iff_adj.mpr hwv.symm
      rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
        | exact self_mem_closerSet_of_ne hw0_adj.ne
        | exact mem_closerSet_of_dist_lt hndb.connected (by omega)
        | { have := dist_le_two_of_adj_adj hndb.connected huv hwv.symm
            exact mem_closerSet_of_dist_lt hndb.connected (by omega) }
        | { have := dist_le_add_one hndb.connected hv₂v₃.symm w
            exact mem_closerSet_of_dist_lt hndb.connected (by omega) }
        | exact mem_closerSet_of_dist_lt hndb.connected (by
            rw [SimpleGraph.dist_comm (u := x 5) (v := w), hw_dist5,
              SimpleGraph.dist_comm (u := x 5) (v := x 0), hx.dist_endpoints]; omega)
    exact closerSet_eq_six_of_layers hndb hw0_adj hsub hw_mem hv_mem
      (by simpa [u, hℓ] using geodesicExtraVert_mem_distLayer hndb hdiam hx) hv₂_33 hv₃_44
      (hx.mem_distLayer_one_zero (i := 5) (by omega) (by omega)) (by decide)
  obtain ⟨b', hx5b', hb'_ne4, hb'_nez⟩ := exists_third_neighbor hreg (x 5) (x 4) z
  have hb'_44 : b' ∈ distLayer G (x 1) (x 0) 4 4 := by
    have hb_in := lemma_2_1_iii hndb.connected hadj10
      (hx.mem_distLayer_one_zero (i := 5) (by omega) (by omega)) hx5b'
    simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at hb_in
    rcases hb_in with ((((h34 | h44) | h45) | h54) | h55) | h56
    · exact absurd (eq_x_of_layer_ne hndb hdiam hx 4 (by omega) h34) hb'_ne4
    · exact h44
    · exact absurd (eq_x_of_layer_ne hndb hdiam hx 5 (by omega) h45) hx5b'.ne.symm
    · obtain ⟨hb1, _⟩ := mem_distLayer.mp h54
      rw [h_only_z (.inl (.inr (mem_geodesicSetB.mpr (.inr ⟨hx5b', h54⟩))))] at hb1; omega
    · obtain ⟨hb1, _⟩ := mem_distLayer.mp h55
      rw [h_only_z (.inl (.inl (mem_geodesicSetA.mpr
        ⟨5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx5b', h55⟩)))] at hb1; omega
    · rw [distLayer_eq_empty_of_gt_diam_right hndb.connected (by omega)] at h56; exact h56.elim
  have hD44_sub : distLayer G (x 1) (x 0) 4 4 ⊆ {v₃, z} := by
    intro a ha; obtain ⟨ha1, ha0⟩ := mem_distLayer.mp ha
    obtain ⟨p, hap, hp⟩ := pred_layer_of_equidist hndb.connected hx (n := 3) ha1 ha0
    simp only [Nat.cast_ofNat] at hp
    rcases hp with h33 | h34
    · rw [hD33, Set.mem_singleton_iff] at h33
      have ha_cl : a ∈ G.closerSet w (x 0) := mem_closerSet_of_dist_lt hndb.connected (by
        have := dist_le_add_one hndb.connected (h33 ▸ hap).symm w
        have := dist_le_two_of_adj_adj hndb.connected hvv₂.symm hwv.symm; omega)
      have := geodesic_dist10 hx 5; rw [hWwx₀] at ha_cl
      rcases ha_cl with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | exact .inl rfl
    · have ha_in : a ∈ G.neighborSet (x 4) :=
        eq_x_of_layer_ne hndb hdiam hx 4 (by omega) h34 ▸ hap
      have := geodesic_dist10 hx 3; have := geodesic_dist10 hx 5; rw [hNx4] at ha_in
      rcases ha_in with rfl | rfl | rfl <;> first | omega | exact .inr rfl
  have hge2 : 2 ≤ (distLayer G (x 1) (x 0) 4 4).ncard := by
    simpa [Set.ncard_pair hb'_nez] using Set.ncard_le_ncard
      (by rintro a (rfl | rfl) <;> assumption : ({b', z} : Set V) ⊆ _) (Set.toFinite _)
  have hD44_eq : distLayer G (x 1) (x 0) 4 4 = {v₃, z} := Set.eq_of_subset_of_ncard_le hD44_sub
    ((Set.ncard_insert_le v₃ _ |>.trans (by simp)).trans hge2) (Set.toFinite _)
  have hD55_pos : 0 < (distLayer G (x 1) (x 0) 5 5).ncard := by
    have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet (x 1) (x 0)
    have := hndb.ncard_closerSet_eq hadj10; have := hndb.ncard_closerSet_symm_eq hadj10
    have := ncard_equidistantSet_of_diam_eq_five hndb.connected hdiam hadj10
    have := Set.ncard_le_ncard hD44_sub (Set.toFinite _)
    have : ({v₃, z} : Set V).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
    have : (distLayer G (x 1) (x 0) 1 1).ncard = 1 := by rw [hw_sing, Set.ncard_singleton]
    have : (distLayer G (x 1) (x 0) 2 2).ncard = 1 := by rw [hD22, Set.ncard_singleton]
    have : (distLayer G (x 1) (x 0) 3 3).ncard = 1 := by rw [hD33, Set.ncard_singleton]
    obtain ⟨m, hm⟩ := even_card_of_isRegularOfDegree_odd hreg (by decide : Odd 3)
    rw [Nat.card_eq_fintype_card, hm] at hpart; omega
  obtain ⟨t, ht_55⟩ := (Set.ncard_pos (Set.toFinite _)).mp hD55_pos
  obtain ⟨ht1, ht0⟩ := mem_distLayer.mp ht_55
  obtain ⟨p, hpt, hp⟩ := pred_layer_of_equidist hndb.connected hx (n := 4) ht1 ht0
  simp only [Nat.cast_ofNat] at hp
  rcases hp with h44 | h45
  · rw [hD44_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h44
    rcases h44 with hpv3 | hpz
    · have ht_cl : t ∈ G.closerSet w (x 0) := mem_closerSet_of_dist_lt hndb.connected (by
        have := dist_le_add_one hndb.connected (hpv3 ▸ hpt).symm w
        have := dist_le_add_one hndb.connected hv₂v₃.symm w
        have := dist_le_two_of_adj_adj hndb.connected hvv₂.symm hwv.symm; omega)
      have := geodesic_dist10 hx 5; rw [hWwx₀] at ht_cl
      rcases ht_cl with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact contra_seven_u_34 hndb hdiam hx (by omega) hz_44 ht_55 (by decide)
        (by rw [hℓ]; decide) (by rw [hℓ]; decide)
        (distLayer_sub_equidistantSet hndb.connected _ _ 4 hz_44)
        (distLayer_sub_equidistantSet hndb.connected _ _ 5 ht_55)
        (mem_closerSet_x2x1_of_x4_adj hndb.connected hx hx4z hz1)
        (mem_closerSet_of_dist_lt hndb.connected (by
          have := dist_le_add_one hndb.connected (hpz ▸ hpt).symm (x 2)
          have := dist_le_add_one hndb.connected hx4z.symm (x 2)
          rw [hx.dist_eq_of_ge (by omega : 2 ≤ 4) (by omega)] at *; omega))
  · have h5 := eq_x_of_layer_ne hndb hdiam hx 5 (by omega) h45
    have ht_eq := h_only_z (.inl (.inl (mem_geodesicSetA.mpr
      ⟨5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h5 ▸ hpt, ht_55⟩)))
    rw [ht_eq] at ht0; omega

private lemma contra_seven_v2z [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    {v₂ z : V} (hv₂_33 : v₂ ∈ distLayer G (x 1) (x 0) 3 3)
    (hz_44 : z ∈ distLayer G (x 1) (x 0) 4 4) (hx3v₂ : G.Adj (x 3) v₂) (hv₂z : G.Adj v₂ z)
    (hNx3 : G.neighborSet (x 3) = {x 2, x 4, v₂}) : False := by
  obtain ⟨hv₂1, hv₂0⟩ := mem_distLayer.mp hv₂_33; obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_44
  have hx12 : G.Adj (x 1) (x 2) := by simpa using hx.adj (by omega : 1 < 5)
  have hx23 : G.Adj (x 2) (x 3) := by simpa using hx.adj (by omega : 2 < 5)
  obtain ⟨y, hy, hy0, hy3⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected
    (dist_comm_eq 3 (by omega) : G.dist (x 0) v₂ = 3)
  have hy_cl : ∀ {j : ℕ}, j ≤ 2 → y j ∈ G.closerSet v₂ z := fun {j} hj ↦ by
    have := (by simpa [hy3] using hy.dist_eq (by omega : j ≤ 3) le_rfl : G.dist (y j) v₂ = 3 - j)
    have := (by simpa [hy0] using hy.dist_eq (Nat.zero_le j) (by omega) : G.dist (x 0) (y j) = j)
    have htri := hndb.connected.dist_triangle (u := x 0) (v := y j) (w := z)
    rw [SimpleGraph.dist_comm (u := x 0) (v := z)] at htri
    exact mem_closerSet_of_dist_lt hndb.connected (by omega)
  have hsub7 : ({x 1, x 2, x 3} ∪ {y 0, y 1, y 2, y 3} : Set V) ⊆ G.closerSet v₂ z := by
    rintro a ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> first
      | exact hy_cl (by omega) | { rw [hy3]; exact self_mem_closerSet_of_ne hv₂z.ne }
      | exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [SimpleGraph.dist_comm (u := x 1) (v := v₂),
            SimpleGraph.dist_comm (u := x 1) (v := z)]; omega)
      | exact mem_closerSet_of_dist_lt hndb.connected (by
          have := dist_le_two_of_adj_adj hndb.connected hx23 hx3v₂
          have := dist_le_add_one hndb.connected hx12 z
          have : G.dist (x 1) z = 4 := dist_comm_eq 4 (by omega); omega)
      | { refine mem_closerSet_of_dist_lt hndb.connected ?_
          rw [SimpleGraph.dist_comm (u := x 3) (v := v₂), dist_eq_one_iff_adj.mpr hx3v₂.symm]
          have hne : x 3 ≠ z := fun h ↦ by have := geodesic_dist10 hx 3; rw [← h] at hz0; omega
          have : 0 < G.dist (x 3) z :=
            Nat.pos_of_ne_zero fun h ↦ hne (hndb.connected.dist_eq_zero_iff.mp h)
          have : G.dist (x 3) z ≠ 1 := fun h ↦ by
            have hmem : z ∈ G.neighborSet (x 3) := dist_eq_one_iff_adj.mp h; rw [hNx3] at hmem
            have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 4
            rcases hmem with rfl | rfl | rfl <;> omega
          omega }
  have hdisj : Disjoint ({x 1, x 2, x 3} : Set V) {y 0, y 1, y 2, y 3} := by
    rw [Set.disjoint_left]; intro a ha hb
    have h4 : 4 ≤ G.dist a (x 0) + G.dist a v₂ := by
      have := dist_le_add_one hndb.connected hx12 v₂; have := dist_eq_one_iff_adj.mpr hx3v₂
      rcases ha with rfl | rfl | rfl
      · have := geodesic_dist10 hx 1; rw [SimpleGraph.dist_comm (u := x 1) (v := v₂)]; omega
      · have := geodesic_dist10 hx 2; rw [SimpleGraph.dist_comm (u := x 1) (v := v₂)] at *; omega
      · have := geodesic_dist10 hx 3; omega
    have h3 : G.dist a (x 0) + G.dist a v₂ = 3 := by
      have hy_s : ∀ {j : ℕ}, j ≤ 3 → G.dist (y j) (x 0) + G.dist (y j) v₂ = 3 := fun {j} hj ↦ by
        have : G.dist (y j) (x 0) = j := by
          rw [← hy0, SimpleGraph.dist_comm]; exact hy.dist_eq (Nat.zero_le j) hj
        have := (by simpa [hy3] using hy.dist_eq hj le_rfl : G.dist (y j) v₂ = 3 - j); omega
      rcases hb with rfl | rfl | rfl | rfl <;> exact hy_s (by omega)
    omega
  have hc3 : ({x 1, x 2, x 3} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (gne hx 2 3)]
    rintro (h | h) <;> first | exact (gne hx 1 2) h | exact (gne hx 1 3) h
  have hc4 : ({y 0, y 1, y 2, y 3} : Set V).ncard = 4 := by
    have hd : ∀ {a b : ℕ}, a ≤ 3 → b ≤ 3 → a ≠ b → y a ≠ y b :=
      fun ha hb hab h ↦ hab ((hy.injOn ha hb).mp h)
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair (hd (by omega) (by omega) (by omega))] <;>
      first | rintro (h | h) <;> exact hd (by omega) (by omega) (by omega) h
            | rintro (h | h | h) <;> exact hd (by omega) (by omega) (by omega) h
  have : ({x 1, x 2, x 3} ∪ {y 0, y 1, y 2, y 3} : Set V).ncard = 7 := by
    rw [Set.ncard_union_eq hdisj, hc3, hc4]
  exact false_of_subset_closerSet_lt hndb hv₂z hsub7 (by omega)

/-- Refutation of the case `geodesicExtraLevel G 5 x = 2` in a cubic diameter-`5` regular NDB
graph with `γ = 6`. -/
theorem diam_five_ell_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 5)
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 2) : False := by
  set u := geodesicExtraVert G 5 x
  have hadj10 : G.Adj (x 1) (x 0) := by simpa using (hx.adj (by omega : 0 < 5)).symm
  have hx23 : G.Adj (x 2) (x 3) := by simpa using hx.adj (by omega : 2 < 5)
  have hx34 : G.Adj (x 3) (x 4) := by simpa using hx.adj (by omega : 3 < 5)
  have hu0 : G.dist u (x 0) = 2 := by rw [geodesicExtraVert_dist_zero, hℓ]
  have hu1 : G.dist u (x 1) = 1 := by rw [geodesicExtraVert_dist_one hndb hdiam hx, hℓ]
  have hx1u : G.Adj (x 1) u := (adj_x_one_geodesicExtraVert_iff hndb hdiam hx).mpr hℓ
  have hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i := fun hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have h11_empty : distLayer G (x 1) (x 0) 1 1 = ∅ := by
    have := degree_eq_one_add_ncard_distLayer hreg hadj10
    have := ncard_distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  obtain ⟨z, hx4z, hz_ne3, hz_ne5⟩ := exists_third_neighbor hreg (x 4) (x 3) (x 5)
  have hz_44 := x_four_adj_mem_44_of_ell_le_three hdiam hndb hx (.inl hℓ) hx4z hz_ne3 hz_ne5
  obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_44
  have hNx4 : G.neighborSet (x 4) = {x 3, x 5, z} := neighborSet_eq_triple hreg hx34.symm
    (hx.adj (by omega : 4 < 5)) hx4z (gne hx 3 5) hz_ne3.symm hz_ne5.symm
  by_cases hx3u : G.Adj (x 3) u
  · have hnx2u : ¬ G.Adj (x 2) u := fun hx2u ↦
      not_adj_of_common_two_neighbors hreg (by omega) hndb hx2u.symm hx1u.symm hx3u.symm
        (gne hx 2 1) (gne hx 2 3) (gne hx 1 3) (hx.adj (by omega : 1 < 5)) hx23.symm
    have hcl45 := closerSet_four_five_eq_insert_u hndb hx (by
      have := dist_le_add_one hndb.connected hx3u.symm (x 4)
      rw [dist_eq_one_iff_adj.mpr hx34] at this
      have := five_le_dist_x0_add_x5 hndb.connected hx u
      exact mem_closerSet_of_dist_lt hndb.connected (by omega)) hu_ne
    obtain ⟨v, hx2v, hv_ne1, hv_ne3⟩ := exists_third_neighbor hreg (x 2) (x 1) (x 3)
    have hv_22 : v ∈ distLayer G (x 1) (x 0) 2 2 := by
      rcases adj_x_two_of_ell_eq_two hdiam hndb hx hℓ h11_empty hx2v hv_ne1 hv_ne3 with
        rfl | h21 | h22
      · exact absurd hx2v hnx2u
      · obtain ⟨hv1, _⟩ := mem_distLayer.mp h21
        have hv_cl45 : v ∈ G.closerSet (x 4) (x 5) := mem_closerSet_of_dist_lt hndb.connected (by
          have := dist_le_add_one hndb.connected hx2v.symm (x 4)
          rw [hx.dist_eq (by omega) (by omega)] at this
          have := five_le_dist_x0_add_x5 hndb.connected hx v; omega)
        exact absurd hv_cl45 (notMem_closerSet_45_of_layers hx hcl45 h21
          (fun h ↦ by rw [h] at hv1; omega) (by omega))
      · exact h22
    obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv_22
    have hv_no33 : ∀ v₂ : V, v₂ ∈ distLayer G (x 1) (x 0) 3 3 → ¬ G.Adj v v₂ := fun v₂ hv₂ hvv₂ ↦
      contra_seven_x2x1_geodesic hndb hx hv_22 hv₂ hz_44 (by decide) (by decide) (by decide)
        (distLayer_sub_equidistantSet hndb.connected _ _ 2 hv_22)
        (distLayer_sub_equidistantSet hndb.connected _ _ 3 hv₂)
        (.inl (distLayer_sub_equidistantSet hndb.connected _ _ 4 hz_44))
        (mem_closerSet_of_dist_lt hndb.connected (by
          rw [dist_eq_one_iff_adj.mpr hx2v.symm]; omega))
        (mem_closerSet_of_dist_lt hndb.connected (by
          have := dist_le_two_of_adj_adj hndb.connected hvv₂.symm hx2v.symm
          obtain ⟨_, _⟩ := mem_distLayer.mp hv₂; omega))
        (mem_closerSet_x2x1_of_x4_adj hndb.connected hx hx4z hz1)
    have hv_cl45 : v ∈ G.closerSet (x 4) (x 5) := by
      have := dist_le_add_one hndb.connected hx2v.symm (x 4)
      rw [hx.dist_eq (by omega) (by omega)] at this
      have := five_le_dist_x0_add_x5 hndb.connected hx v
      have : G.dist v (x 5) ≠ 3 := fun hv3 ↦ by
        obtain ⟨p, hvp, hp5⟩ := exists_pred_dist_left hndb.connected (n := 2) hv3
        rcases mem_33_or_23_of_adj_22 hndb.connected hx hv_22 hvp
            (three_le_dist_x0_of_dist_x5_eq_two hndb.connected hx hp5) with h33 | h23
        · exact hv_no33 p h33 hvp
        · have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} := neighborSet_eq_triple hreg hx23.symm
            hx34 hx3u (gne hx 2 4) (hu_ne (by omega)).symm (hu_ne (by omega)).symm
          exact absurd (eq_x_of_layer_ne hndb hdiam hx 3 (by omega) h23 ▸ hvp.symm)
            (notMem_neighborSet_x3_of_equidist hndb hdiam hx hNx3 hv_22)
      exact mem_closerSet_of_dist_lt hndb.connected (by omega)
    exact notMem_closerSet_45_of_layers hx hcl45 hv_22 (fun h ↦ by rw [h] at hv1; omega)
      (by omega) hv_cl45
  · obtain ⟨v₂, hx3v₂, hv₂_ne2, hv₂_ne4⟩ := exists_third_neighbor hreg (x 3) (x 2) (x 4)
    have hv₂_33 : v₂ ∈ distLayer G (x 1) (x 0) 3 3 := by
      rcases adj_x_three_mem_33_or_u hdiam hndb hx (.inl hℓ) hx3v₂ hv₂_ne2 hv₂_ne4 with h | rfl
      · exact h
      · exact absurd hx3v₂ hx3u
    obtain ⟨hv₂1, hv₂0⟩ := mem_distLayer.mp hv₂_33
    have hNx3 : G.neighborSet (x 3) = {x 2, x 4, v₂} :=
      neighborSet_eq_triple hreg hx23.symm hx34 hx3v₂ (gne hx 2 4) hv₂_ne2.symm hv₂_ne4.symm
    have hcl21 : G.closerSet (x 2) (x 1) = {x 2, x 3, x 4, x 5, v₂, z} :=
      closerSet_eq_six_of_layers hndb (hx.adj (by omega : 1 < 5)).symm (by
        have hv₂_cl := mem_closerSet_x2x1_of_dist33 hndb.connected hx hx3v₂ hv₂1
        have hz_cl := mem_closerSet_x2x1_of_x4_adj hndb.connected hx hx4z hz1
        rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
          | exact hx.mem_closerSet_two_one (by omega) (by omega) | exact hv₂_cl | exact hz_cl)
        (hx.mem_distLayer_one_zero (i := 2) (by omega) (by omega))
        (hx.mem_distLayer_one_zero (i := 3) (by omega) (by omega))
        (hx.mem_distLayer_one_zero (i := 4) (by omega) (by omega))
        (hx.mem_distLayer_one_zero (i := 5) (by omega) (by omega)) hv₂_33 hz_44 (by decide)
    have hx2u : G.Adj (x 2) u := by
      obtain ⟨a, hx2a, ha_ne1, ha_ne3⟩ := exists_third_neighbor hreg (x 2) (x 1) (x 3)
      rcases adj_x_two_of_ell_eq_two hdiam hndb hx hℓ h11_empty hx2a ha_ne1 ha_ne3 with
        rfl | h | h
      · exact hx2a
      all_goals
        obtain ⟨ha1, _⟩ := mem_distLayer.mp h
        have ha_cl : a ∈ G.closerSet (x 2) (x 1) := mem_closerSet_of_dist_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hx2a.symm]; omega)
        have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 4
        have := geodesic_dist10 hx 5; rw [hcl21] at ha_cl
        rcases ha_cl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | omega | exact absurd rfl ha_ne3
    have hu_cl45 : u ∈ G.closerSet (x 4) (x 5) := by
      have := dist_le_add_one hndb.connected hx2u.symm (x 4)
      rw [hx.dist_eq (by omega) (by omega)] at this
      have := five_le_dist_x0_add_x5 hndb.connected hx u
      have hu_ge4 : 4 ≤ G.dist u (x 5) := by
        by_contra hlt4
        obtain ⟨y, huy, hy5⟩ := exists_pred_dist_left hndb.connected (n := 2)
          (by omega : G.dist u (x 5) = 3)
        have hy_in := lemma_2_1_iii hndb.connected hadj10
          (geodesicExtraVert_mem_distLayer hndb hdiam hx) huy
        simp only [hℓ, Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at hy_in
        have := three_le_dist_x0_of_dist_x5_eq_two hndb.connected hx hy5
        rcases hy_in with ((((h | h) | h) | h) | h) | h23 <;> first
          | { obtain ⟨_, h'⟩ := mem_distLayer.mp h; omega }
          | exact hx3u (eq_x_of_layer_ne hndb hdiam hx 3 (by omega) h23 ▸ huy.symm)
      exact mem_closerSet_of_dist_lt hndb.connected (by omega)
    have hcl45 := closerSet_four_five_eq_insert_u hndb hx hu_cl45 hu_ne
    have := adj_x_five_of_adj_x_four_notMem_closer45 hndb.connected hx hcl45 hx4z hz0
      (fun h ↦ by rw [h] at hz0; omega)
    obtain ⟨c, hv₂c, hcx₅⟩ := exists_common_neighbor_of_dist_eq_two hndb.connected
      (dist_x5_eq_two_of_dist33 hndb hx hcl45 (by omega) hx3v₂ hv₂_33)
    have hc_44 := common_neighbor_44 hndb hdiam hx (by omega) hv₂_33 hv₂c hcx₅ hNx4
      (fun h ↦ by rw [h] at hv₂0; omega)
    have hcz : c = z := by
      obtain ⟨hc1, _⟩ := mem_distLayer.mp hc_44
      have hc_cl := mem_closerSet_x2x1_of_dist33_adj hndb.connected hx hx3v₂ hc1 hv₂c
      have := geodesic_dist10 hx 2; have := geodesic_dist10 hx 3
      have := geodesic_dist10 hx 4; have := geodesic_dist10 hx 5; rw [hcl21] at hc_cl
      rcases hc_cl with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
    exact contra_seven_v2z hndb hx hv₂_33 hz_44 hx3v₂ (hcz ▸ hv₂c) hNx3

/-- Proposition 5.1 (``): a regular nicely distance-balanced graph with
valency `k = 3`, diameter `d ≥ 3`, and `γ = d + 1` cannot have diameter `5`. -/
theorem prop_5_1_diam_ne_five [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = d) (_hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : d ≠ 5 := by
  intro hd5; subst hd5
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected; rw [hdiam] at hx
  have := two_le_geodesicExtraLevel hndb hdiam hx
  have := geodesicExtraLevel_le_diam (x := x) hndb hdiam
  interval_cases hℓ : geodesicExtraLevel G 5 x <;> first
    | exact diam_five_ell_eq_two hreg hdiam hndb hx hℓ
    | exact diam_five_ell_eq_three hreg hdiam hndb hx hℓ
    | exact diam_five_ell_eq_four hreg hdiam hndb hx hℓ
    | exact diam_five_ell_eq_five hreg hdiam hndb hx hℓ

end LowCases

end Papers.arxiv_2105_10655
