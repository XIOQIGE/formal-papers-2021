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

public import Papers.arxiv_2105_10655.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Structural Results Along Diametral Geodesics

This module formalizes Section 3 (``) of Blas Fernández, Štefko Miklavič, and
Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1), under
standard Lean axioms: geodesic star-convexity of closer sets, closer-set inclusions along diametral
geodesics, the auxiliary sets `geodesicSetA` ($A$) and `geodesicSetB` ($B$), and the structural
edge and cardinality bounds (`prop_3_1_i`, `prop_3_1_ii`, `prop_3_2_i`, `prop_3_2_ii`).

## Main declarations

- `Papers.arxiv_2105_10655.mem_closerSet_of_shortest_path`,
  `Papers.arxiv_2105_10655.closerSet_eq_singleton_of_neighborSet_disjoint`
- `Papers.arxiv_2105_10655.eq1_subset_closerSet_pred_diam`,
  `Papers.arxiv_2105_10655.eq2_subset_closerSet_two_one`,
  `Papers.arxiv_2105_10655.geodesicExtraVert_mem_closerSet_two_one_of_three_le`
- `Papers.arxiv_2105_10655.geodesicSetA`, `Papers.arxiv_2105_10655.geodesicSetB`
- `Papers.arxiv_2105_10655.prop_3_1_i`, `Papers.arxiv_2105_10655.prop_3_1_i_not_adj`,
  `Papers.arxiv_2105_10655.prop_3_1_ii`, `Papers.arxiv_2105_10655.prop_3_2_i`,
  `Papers.arxiv_2105_10655.prop_3_2_ii`

## Source correspondence

- Equation (2) (``): `eq1_subset_closerSet_pred_diam`.
- Equation (3) (``) and $\ell \ge 3 \implies u \in W_{x_2, x_1}$:
  `eq2_subset_closerSet_two_one`, `geodesicExtraVert_mem_closerSet_two_one_of_three_le`.
- Section 3 definitions ($A, B$): `geodesicSetA`, `geodesicSetB`.
- Proposition 3.1 (``): `prop_3_1_i`, `prop_3_1_i_not_adj`, `prop_3_1_ii`.
- Proposition 3.2 (``): `prop_3_2_i`, `prop_3_2_ii`,
  `geodesicSetA_union_B_union_extra_nonempty`, `geodesicSetA_union_B_nonempty_of_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

/-! ### 1. Geodesic Star-Convexity of Closer Sets and Geodesic Inclusions -/

section GeodesicStarConvexity

variable {V : Type*}

/-- Star-convexity of `G.closerSet a b` from `a`: on a connected graph, any vertex `p` lying on a
shortest path from `a` to `w ∈ G.closerSet a b` also belongs to `G.closerSet a b`. -/
theorem mem_closerSet_of_shortest_path {G : SimpleGraph V} (hconn : G.Connected) {a b w p : V}
    (hw : w ∈ G.closerSet a b) (hp : G.dist a p + G.dist p w = G.dist a w) :
    p ∈ G.closerSet a b := by
  rw [hconn.mem_closerSet_iff] at hw ⊢
  have htri : G.dist b w ≤ G.dist b p + G.dist p w := hconn.dist_triangle
  rw [G.dist_comm (u := w) (v := a), G.dist_comm (u := w) (v := b)] at hw
  rw [G.dist_comm (u := p) (v := a), G.dist_comm (u := p) (v := b)]
  omega

/-- Predecessor step along a shortest walk: on a connected graph, if `a ≠ w`, there exists a
neighbor `p` of `w` with `G.dist a p + 1 = G.dist a w`. -/
private lemma exists_adj_pred_of_ne {G : SimpleGraph V} (hconn : G.Connected) {a w : V}
    (hne : a ≠ w) : ∃ p : V, G.Adj w p ∧ G.dist a p + 1 = G.dist a w := by
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w a
  cases q with
  | nil => exact absurd rfl hne.symm
  | cons hadj q' =>
    rename_i p
    have hle : G.dist p a ≤ q'.length := dist_le q'
    have htri : G.dist w a ≤ G.dist w p + G.dist p a := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    rw [Walk.length_cons] at hq
    refine ⟨p, hadj, ?_⟩
    rw [G.dist_comm (u := a) (v := p), G.dist_comm (u := a) (v := w)]
    omega

/-- On a connected graph, if `a ≠ b` and no neighbor of `a` belongs to `G.closerSet a b`, then
`G.closerSet a b = {a}`. -/
theorem closerSet_eq_singleton_of_neighborSet_disjoint {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (hab : a ≠ b) (hdisj : G.neighborSet a ∩ G.closerSet a b = ∅) :
    G.closerSet a b = {a} := by
  ext w
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ by subst h; exact self_mem_closerSet_of_ne hab⟩
  by_contra hwa
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist a w
  cases q with
  | nil => exact hwa rfl
  | cons hadj q' =>
    rename_i p
    have hle : G.dist p w ≤ q'.length := dist_le q'
    have htri : G.dist a w ≤ G.dist a p + G.dist p w := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    rw [Walk.length_cons] at hq
    have hp_cl : p ∈ G.closerSet a b :=
      mem_closerSet_of_shortest_path hconn hw
        (by rw [dist_eq_one_iff_adj.mpr hadj]; omega)
    have hmem : p ∈ G.neighborSet a ∩ G.closerSet a b := ⟨hadj, hp_cl⟩
    rw [hdisj] at hmem
    exact hmem

private lemma geodesic_reachable_le {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) :
    ∀ {i k : ℕ}, i + k ≤ d → G.Reachable (x i) (x (i + k))
  | _, 0, _ => .refl _
  | i, k + 1, hik => by
    rw [← add_assoc]
    exact (geodesic_reachable_le hx (by omega)).trans (hx.adj (by omega)).reachable

/-- Along a geodesic `x` of length `d ≥ 1`, every `x i` with `i ≤ d - 1` belongs to
`G.closerSet (x (d - 1)) (x d)`. -/
theorem IsGeodesicOfLength.mem_closerSet_pred_diam {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hd1 : 1 ≤ d) {i : ℕ} (hid : i ≤ d - 1) :
    x i ∈ G.closerSet (x (d - 1)) (x d) := by
  have hrev := hx.reverse.mem_closerSet_one_zero (i := d - i) (by omega) (by omega)
  have hsub : d - (d - i) = i := by omega
  have h0 : d - 0 = d := by omega
  simpa only [hsub, h0] using hrev

/-- Along a geodesic `x` of length `d ≥ 1`, `x '' Set.Icc 0 (d - 1) ⊆ G.closerSet (x (d - 1))
(x d)`. -/
theorem eq1_subset_closerSet_pred_diam {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hd1 : 1 ≤ d) :
    x '' Set.Icc 0 (d - 1) ⊆ G.closerSet (x (d - 1)) (x d) := by
  rintro _ ⟨i, ⟨_, hid⟩, rfl⟩
  exact hx.mem_closerSet_pred_diam hd1 hid

/-- Along a geodesic `x` of length `d`, every `x i` with `2 ≤ i ≤ d` belongs to
`G.closerSet (x 2) (x 1)`. -/
theorem IsGeodesicOfLength.mem_closerSet_two_one {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ d) :
    x i ∈ G.closerSet (x 2) (x 1) := by
  have hr2i := geodesic_reachable_le hx (i := 2) (k := i - 2) (by omega)
  have hr1i := geodesic_reachable_le hx (i := 1) (k := i - 1) (by omega)
  have h2i : 2 + (i - 2) = i := by omega
  have h1i : 1 + (i - 1) = i := by omega
  rw [h2i] at hr2i; rw [h1i] at hr1i
  rw [Reachable.mem_closerSet_iff hr2i.symm hr1i.symm,
    hx.dist_eq_of_ge hi2 hid, hx.dist_eq_of_ge (by omega : 1 ≤ i) hid]
  omega

/-- Along a geodesic `x` of length `d`, `x '' Set.Icc 2 d ⊆ G.closerSet (x 2) (x 1)`. -/
theorem eq2_subset_closerSet_two_one {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) :
    x '' Set.Icc 2 d ⊆ G.closerSet (x 2) (x 1) := by
  rintro _ ⟨i, ⟨hi2, hid⟩, rfl⟩
  exact hx.mem_closerSet_two_one hi2 hid

/-- The extra vertex `geodesicExtraVert G d x` is adjacent to
`x (geodesicExtraLevel G d x - 1)`. -/
theorem adj_geodesicExtraVert_pred_level [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    G.Adj (geodesicExtraVert G d x) (x (geodesicExtraLevel G d x - 1)) := by
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have h2 : 2 ≤ ℓ := two_le_geodesicExtraLevel hndb hdiam hx
  have hle : ℓ ≤ d := geodesicExtraLevel_le_diam hndb hdiam
  have hu_ne : x 1 ≠ u := (geodesicExtraVert_ne_x hndb hdiam hx (by omega)).symm
  obtain ⟨p, hup, hp_dist⟩ := exists_adj_pred_of_ne hndb.connected hu_ne
  have h1u : G.dist (x 1) u = ℓ - 1 := by
    rw [SimpleGraph.dist_comm, geodesicExtraVert_dist_one hndb hdiam hx]
  have hp_cl : p ∈ G.closerSet (x 1) (x 0) :=
    mem_closerSet_of_shortest_path hndb.connected (geodesicExtraVert_mem_closerSet hndb hdiam hx)
      (by rw [dist_eq_one_iff_adj.mpr hup.symm]; omega)
  have hp1 : G.dist p (x 1) = ℓ - 2 := by rw [SimpleGraph.dist_comm]; omega
  have hp_lt := hndb.connected.mem_closerSet_iff.mp hp_cl
  have hp_tri : G.dist p (x 0) ≤ G.dist p (x 1) + G.dist (x 1) (x 0) :=
    hndb.connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr (hx.adj (by omega : 0 < d)).symm] at hp_tri
  have hp_layer : p ∈ distLayer G (x 1) (x 0) (((ℓ - 1 : ℕ) : ℤ) - 1) ((ℓ - 1 : ℕ) : ℤ) := by
    rw [mem_distLayer]; omega
  rw [distLayer_ne_geodesicExtraLevel hndb hdiam hx (by omega) (by omega) (by omega),
    Set.mem_singleton_iff] at hp_layer
  exact hp_layer ▸ hup

/-- When `3 ≤ geodesicExtraLevel G d x`, the distance from `geodesicExtraVert G d x` to `x 2`
equals `geodesicExtraLevel G d x - 2`. -/
theorem geodesicExtraVert_dist_two_of_three_le [Finite V] {G : SimpleGraph V} {d : ℕ}
    {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    G.dist (geodesicExtraVert G d x) (x 2) = geodesicExtraLevel G d x - 2 := by
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have hle : ℓ ≤ d := geodesicExtraLevel_le_diam hndb hdiam
  have hu1 : G.dist u (x 1) = ℓ - 1 := geodesicExtraVert_dist_one hndb hdiam hx
  have hne : u ≠ x 1 := geodesicExtraVert_ne_x hndb hdiam hx (by omega)
  obtain ⟨p, h1p, hp_dist⟩ := exists_adj_pred_of_ne hndb.connected hne
  have hp1 : G.dist p (x 1) = 1 := dist_eq_one_iff_adj.mpr h1p.symm
  have hp_cl : p ∈ G.closerSet (x 1) (x 0) :=
    mem_closerSet_of_shortest_path hndb.connected (geodesicExtraVert_mem_closerSet hndb hdiam hx)
      (by rw [G.dist_comm (u := x 1) (v := p), G.dist_comm (u := p) (v := u),
        G.dist_comm (u := x 1) (v := u)]; omega)
  have hp_lt := hndb.connected.mem_closerSet_iff.mp hp_cl
  have hp_tri : G.dist p (x 0) ≤ G.dist p (x 1) + G.dist (x 1) (x 0) :=
    hndb.connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr (hx.adj (by omega : 0 < d)).symm] at hp_tri
  have hp_mem : p ∈ distLayer G (x 1) (x 0) 1 2 := by rw [mem_distLayer]; omega
  rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ,
    Set.mem_singleton_iff] at hp_mem
  subst hp_mem
  omega

/-- When `3 ≤ geodesicExtraLevel G d x`, `geodesicExtraVert G d x` belongs to
`G.closerSet (x 2) (x 1)`. -/
theorem geodesicExtraVert_mem_closerSet_two_one_of_three_le [Finite V] {G : SimpleGraph V}
    {d : ℕ} {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    geodesicExtraVert G d x ∈ G.closerSet (x 2) (x 1) := by
  rw [hndb.connected.mem_closerSet_iff,
    geodesicExtraVert_dist_two_of_three_le hndb hdiam hx hℓ,
    geodesicExtraVert_dist_one hndb hdiam hx]
  omega

/-- When `geodesicExtraLevel G d x = 2`, `geodesicExtraVert G d x` does not belong to
`G.closerSet (x 2) (x 1)`. -/
theorem geodesicExtraVert_notMem_closerSet_two_one_of_eq_two [Finite V] {G : SimpleGraph V}
    {d : ℕ} {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : geodesicExtraLevel G d x = 2) :
    geodesicExtraVert G d x ∉ G.closerSet (x 2) (x 1) := by
  have hd2 : 2 ≤ d := two_le_diam_of_ndb_diam_add_one hdiam hndb
  rw [hndb.connected.mem_closerSet_iff, geodesicExtraVert_dist_one hndb hdiam hx, hℓ]
  intro hlt
  have h0 : G.dist (geodesicExtraVert G d x) (x 2) = 0 := by omega
  exact geodesicExtraVert_ne_x hndb hdiam hx hd2 (hndb.connected.dist_eq_zero_iff.mp h0)

end GeodesicStarConvexity

/-! ### 2. Auxiliary Sets and Structural Edge/Cardinality Bounds -/

section SetsABAndStructuralProps

variable {V : Type*}

/-- The auxiliary union $A = \bigcup_{i = 2}^d (\Gamma(x_i) \cap D^i_i(x_1, x_0))$ along a
geodesic `x` of length `d`. -/
def geodesicSetA (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) : Set V :=
  ⋃ i ∈ Finset.Icc 2 d, G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ)

theorem geodesicSetA_def (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    geodesicSetA G d x =
      ⋃ i ∈ Finset.Icc 2 d, G.neighborSet (x i) ∩ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ) := by
  rfl

@[simp, grind =]
theorem mem_geodesicSetA {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} {z : V} :
    z ∈ geodesicSetA G d x ↔
      ∃ i ∈ Finset.Icc 2 d,
        z ∈ G.neighborSet (x i) ∧ z ∈ distLayer G (x 1) (x 0) (i : ℤ) (i : ℤ) := by
  simp only [geodesicSetA_def, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]

/-- The auxiliary union $B = (\Gamma(x_2) \cap D^2_1(x_1, x_0)) \cup
(\Gamma(x_d) \cap D^d_{d - 1}(x_1, x_0))$ along a geodesic `x` of length `d`. -/
def geodesicSetB (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) : Set V :=
  (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 1) ∪
    (G.neighborSet (x d) ∩ distLayer G (x 1) (x 0) (d : ℤ) ((d : ℤ) - 1))

theorem geodesicSetB_def (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    geodesicSetB G d x =
      (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 1) ∪
        (G.neighborSet (x d) ∩ distLayer G (x 1) (x 0) (d : ℤ) ((d : ℤ) - 1)) := by rfl

@[simp, grind =]
theorem mem_geodesicSetB {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} {z : V} :
    z ∈ geodesicSetB G d x ↔
      (z ∈ G.neighborSet (x 2) ∧ z ∈ distLayer G (x 1) (x 0) 2 1) ∨
        (z ∈ G.neighborSet (x d) ∧ z ∈ distLayer G (x 1) (x 0) (d : ℤ) ((d : ℤ) - 1)) := .rfl

/-- Exact cardinality `(G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1))).ncard = 1`
along a diametral geodesic. -/
theorem ncard_closerSet_pred_diam_sdiff [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    (G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1))).ncard = 1 := by
  have hd1 : 1 ≤ d := hdiam ▸ hndb.one_le_diam
  have hadj : G.Adj (x (d - 1)) (x d) := by
    have heq : d - 1 + 1 = d := by omega
    simpa only [heq] using hx.adj (by omega : d - 1 < d)
  have hcl := hndb.ncard_closerSet_eq hadj
  have hsub := eq1_subset_closerSet_pred_diam hx hd1
  have hinj : Set.InjOn x (Set.Icc 0 (d - 1)) :=
    fun i ⟨_, hi⟩ j ⟨_, hj⟩ hij ↦ (hx.injOn (by omega) (by omega)).mp hij
  have him : (x '' Set.Icc 0 (d - 1)).ncard = d := by
    rw [hinj.ncard_image, ← Finset.coe_Icc 0 (d - 1), Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [Set.ncard_sdiff hsub, hcl, him]; omega

/-- For `3 ≤ i ≤ d - 1`, `x i` has no neighbors in `distLayer G (x 1) (x 0) i (i - 1) ∪
distLayer G (x 1) (x 0) (i - 1) (i - 1)`. -/
theorem prop_3_1_i [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1) :
    G.neighborSet (x i) ∩
      (distLayer G (x 1) (x 0) (i : ℤ) ((i : ℤ) - 1) ∪
        distLayer G (x 1) (x 0) ((i : ℤ) - 1) ((i : ℤ) - 1)) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_union, mem_distLayer,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hxz hlayer
  have hz0 : G.dist (x 0) z = i - 1 := by rw [SimpleGraph.dist_comm]; omega
  have hz1_ge : i - 1 ≤ G.dist z (x 1) := by omega
  obtain ⟨y, hy, hy0, hyd⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected hz0
  have hsub_y : y '' Set.Icc 1 (i - 1) ⊆
      G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1)) := by
    rintro _ ⟨j, ⟨hj1, hji⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hndb.connected.mem_closerSet_iff]
      have hyz : G.dist (y j) z = i - 1 - j := hyd ▸ hy.dist_eq hji (le_refl _)
      have hzx : G.dist z (x i) = 1 := dist_eq_one_iff_adj.mpr hxz.symm
      have hxd1 : G.dist (x i) (x (d - 1)) = d - 1 - i := hx.dist_eq hid (by omega)
      have ht1 : G.dist (y j) (x (d - 1)) ≤ G.dist (y j) z + G.dist z (x (d - 1)) :=
        hndb.connected.dist_triangle
      have ht2 : G.dist z (x (d - 1)) ≤ G.dist z (x i) + G.dist (x i) (x (d - 1)) :=
        hndb.connected.dist_triangle
      have hy0_dist : G.dist (x 0) (y j) = j := by
        simpa [hy0] using hy.dist_eq (Nat.zero_le j) hji
      have ht3 : G.dist (x 0) (x d) ≤ G.dist (x 0) (y j) + G.dist (y j) (x d) :=
        hndb.connected.dist_triangle
      have h0d := hx.dist_endpoints
      omega
    · rintro ⟨m, ⟨_, hmd⟩, hxm⟩
      have hm_dist : G.dist (y j) (x 0) = m := by
        rw [← hxm, hx.dist_eq_of_ge (Nat.zero_le m) (by omega)]; omega
      have hj_dist : G.dist (y j) (x 0) = j := by
        simpa [hy0] using hy.dist_eq_of_ge (Nat.zero_le j) hji
      have hmj : m = j := by omega
      subst hmj
      have h1m : G.dist (x m) (x 1) = m - 1 := hx.dist_eq_of_ge hj1 (by omega)
      have hzm : G.dist z (y m) = i - 1 - m := by
        rw [SimpleGraph.dist_comm, ← hyd]; exact hy.dist_eq hji (le_refl _)
      have htri : G.dist z (x 1) ≤ G.dist z (y m) + G.dist (y m) (x 1) :=
        hndb.connected.dist_triangle
      rw [← hxm] at htri hzm
      omega
  have hinj_y : Set.InjOn y (Set.Icc 1 (i - 1)) :=
    fun a ha b hb hab ↦ (hy.injOn ha.2 hb.2).mp hab
  have hcard_y : (y '' Set.Icc 1 (i - 1)).ncard = i - 1 := by
    rw [hinj_y.ncard_image, ← Finset.coe_Icc 1 (i - 1), Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hle := Set.ncard_le_ncard hsub_y (Set.toFinite _)
  rw [hcard_y, ncard_closerSet_pred_diam_sdiff hndb hdiam hx] at hle
  omega

/-- Pointwise non-adjacency form of `prop_3_1_i`. -/
theorem prop_3_1_i_not_adj [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d - 1) {z : V}
    (hz : z ∈ distLayer G (x 1) (x 0) (i : ℤ) ((i : ℤ) - 1) ∪
      distLayer G (x 1) (x 0) ((i : ℤ) - 1) ((i : ℤ) - 1)) :
    ¬ G.Adj (x i) z := by
  intro hadj
  have hmem : z ∈ G.neighborSet (x i) ∩
      (distLayer G (x 1) (x 0) (i : ℤ) ((i : ℤ) - 1) ∪
        distLayer G (x 1) (x 0) ((i : ℤ) - 1) ((i : ℤ) - 1)) := ⟨hadj, hz⟩
  rw [prop_3_1_i hndb hdiam hx hi3 hid] at hmem
  exact hmem

/-- When `3 ≤ d`, every neighbor of `x 2` in `D^1_1(x_1, x_0) ∪ D^2_1(x_1, x_0)` lies in
`G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1))`. -/
theorem neighborSet_x_two_inter_subset_closerSet_pred_diam {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} {x : ℕ → V} (hd3 : 3 ≤ d) (hx : IsGeodesicOfLength G d x) :
    G.neighborSet (x 2) ∩ (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) ⊆
      G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1)) := by
  rintro z ⟨hxz, hlayer⟩
  simp only [Set.mem_union, mem_distLayer] at hlayer
  have hz0 : G.dist (x 0) z = 1 := by
    rcases hlayer with ⟨_, h0⟩ | ⟨_, h0⟩ <;> { rw [SimpleGraph.dist_comm]; omega }
  have hz1_pos : 1 ≤ G.dist z (x 1) := by
    rcases hlayer with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  refine ⟨?_, ?_⟩
  · rw [hconn.mem_closerSet_iff]
    have hzx2 : G.dist z (x 2) = 1 := dist_eq_one_iff_adj.mpr hxz.symm
    have hx2d1 : G.dist (x 2) (x (d - 1)) = d - 3 := by
      have h := hx.dist_eq (i := 2) (j := d - 1) (by omega) (by omega); omega
    have ht1 : G.dist z (x (d - 1)) ≤ G.dist z (x 2) + G.dist (x 2) (x (d - 1)) :=
      hconn.dist_triangle
    have ht2 : G.dist (x 0) (x d) ≤ G.dist (x 0) z + G.dist z (x d) := hconn.dist_triangle
    have h0d := hx.dist_endpoints
    omega
  · rintro ⟨m, ⟨_, hmd⟩, rfl⟩
    have hm0 : G.dist (x 0) (x m) = m := hx.dist_eq (Nat.zero_le m) (by omega)
    have hm1 : m = 1 := by omega
    subst hm1
    simp at hz1_pos

/-- At most one neighbor of `x 2` belongs to `distLayer G (x 1) (x 0) 1 1 ∪
distLayer G (x 1) (x 0) 2 1`. -/
theorem prop_3_1_ii [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hx : IsGeodesicOfLength G d x) :
    (G.neighborSet (x 2) ∩
      (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1)).ncard ≤ 1 := by
  have hle := Set.ncard_le_ncard
    (neighborSet_x_two_inter_subset_closerSet_pred_diam hndb.connected hd3 hx) (Set.toFinite _)
  rwa [ncard_closerSet_pred_diam_sdiff hndb hdiam hx] at hle

/-- If `geodesicExtraVert G d x` belongs to `G.closerSet (x (d - 1)) (x d)`, then `x 2` has no
neighbors in `distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1`. -/
theorem neighborSet_x_two_inter_eq_empty_of_extraVert_mem_closerSet_pred_diam [Finite V]
    {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1))
    (hdiam : G.diam = d) (hd3 : 3 ≤ d) (hx : IsGeodesicOfLength G d x)
    (hu_mem : geodesicExtraVert G d x ∈ G.closerSet (x (d - 1)) (x d)) :
    G.neighborSet (x 2) ∩
      (distLayer G (x 1) (x 0) 1 1 ∪ distLayer G (x 1) (x 0) 2 1) = ∅ := by
  set u := geodesicExtraVert G d x
  have hu_sdiff : u ∈ G.closerSet (x (d - 1)) (x d) \ (x '' Set.Icc 0 (d - 1)) := by
    refine ⟨hu_mem, ?_⟩
    rintro ⟨m, ⟨_, hmd⟩, hxm⟩
    exact geodesicExtraVert_ne_x hndb hdiam hx (by omega) hxm.symm
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (ncard_closerSet_pred_diam_sdiff hndb hdiam hx)
  have huw : u = w := by simpa [hw] using hu_sdiff
  subst huw
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have hzu : z = u := by
    have hmem := neighborSet_x_two_inter_subset_closerSet_pred_diam hndb.connected hd3 hx hz
    simpa [hw] using hmem
  subst hzu
  have h2 := two_le_geodesicExtraLevel hndb hdiam hx
  have hz2 := hz.2
  simp only [Set.mem_union, mem_distLayer] at hz2
  rcases hz2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
    { rw [geodesicExtraVert_dist_zero] at h0; omega }

/-- Every element of `geodesicSetA G d x ∪ geodesicSetB G d x` belongs to
`G.closerSet (x 2) (x 1)`. -/
theorem geodesicSetA_union_B_subset_closerSet_two_one {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} {x : ℕ → V} (hd2 : 2 ≤ d) (hx : IsGeodesicOfLength G d x) :
    geodesicSetA G d x ∪ geodesicSetB G d x ⊆ G.closerSet (x 2) (x 1) := by
  rintro z (hzA | hzB)
  · obtain ⟨i, hiIcc, hxz, hzL⟩ := mem_geodesicSetA.mp hzA
    obtain ⟨hz1, -⟩ := mem_distLayer.mp hzL
    obtain ⟨hi2, hid⟩ := Finset.mem_Icc.mp hiIcc
    rw [hconn.mem_closerSet_iff]
    have hzx : G.dist z (x i) = 1 := dist_eq_one_iff_adj.mpr hxz.symm
    have hx2i : G.dist (x i) (x 2) = i - 2 := hx.dist_eq_of_ge hi2 hid
    have htri : G.dist z (x 2) ≤ G.dist z (x i) + G.dist (x i) (x 2) := hconn.dist_triangle
    omega
  · rcases mem_geodesicSetB.mp hzB with ⟨hxz, hzL⟩ | ⟨hxz, hzL⟩
    · obtain ⟨hz1, -⟩ := mem_distLayer.mp hzL
      rw [hconn.mem_closerSet_iff]
      have hzx : G.dist z (x 2) = 1 := dist_eq_one_iff_adj.mpr hxz.symm
      omega
    · obtain ⟨hz1, -⟩ := mem_distLayer.mp hzL
      rw [hconn.mem_closerSet_iff]
      have hzx : G.dist z (x d) = 1 := dist_eq_one_iff_adj.mpr hxz.symm
      have hx2d : G.dist (x d) (x 2) = d - 2 := hx.dist_eq_of_ge hd2 (le_refl _)
      have htri : G.dist z (x 2) ≤ G.dist z (x d) + G.dist (x d) (x 2) := hconn.dist_triangle
      omega

/-- `geodesicSetA G d x ∪ geodesicSetB G d x` is disjoint from `G.closerSet (x 1) (x 0)`. -/
theorem disjoint_geodesicSetA_union_B_closerSet_one_zero {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} {x : ℕ → V} :
    Disjoint (geodesicSetA G d x ∪ geodesicSetB G d x) (G.closerSet (x 1) (x 0)) := by
  rw [Set.disjoint_left]
  rintro z hz hcl
  rw [hconn.mem_closerSet_iff] at hcl
  rcases hz with hzA | hzB
  · obtain ⟨_, _, _, hzL⟩ := mem_geodesicSetA.mp hzA
    obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hzL; omega
  · rcases mem_geodesicSetB.mp hzB with ⟨_, hzL⟩ | ⟨_, hzL⟩ <;>
      { obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hzL; omega }

/-- `geodesicSetA G d x ∪ geodesicSetB G d x` is disjoint from `x '' Set.Icc 2 d`. -/
theorem disjoint_geodesicSetA_union_B_geodesic {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} {x : ℕ → V} (hx : IsGeodesicOfLength G d x) :
    Disjoint (geodesicSetA G d x ∪ geodesicSetB G d x) (x '' Set.Icc 2 d) := by
  refine (disjoint_geodesicSetA_union_B_closerSet_one_zero hconn).mono_right ?_
  rintro _ ⟨i, ⟨hi2, hid⟩, rfl⟩
  exact hx.mem_closerSet_one_zero (by omega) hid

/-- Cardinality upper bound `(geodesicSetA G d x ∪ geodesicSetB G d x).ncard ≤ 2`. -/
theorem prop_3_2_i [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    (geodesicSetA G d x ∪ geodesicSetB G d x).ncard ≤ 2 := by
  have hd2 : 2 ≤ d := two_le_diam_of_ndb_diam_add_one hdiam hndb
  have hadj21 : G.Adj (x 2) (x 1) := (hx.adj (by omega : 1 < d)).symm
  have hcl := hndb.ncard_closerSet_eq hadj21
  have hsub2 := eq2_subset_closerSet_two_one hx
  have hinj : Set.InjOn x (Set.Icc 2 d) :=
    fun i hi j hj hij ↦ (hx.injOn hi.2 hj.2).mp hij
  have him : (x '' Set.Icc 2 d).ncard = d - 1 := by
    rw [hinj.ncard_image, ← Finset.coe_Icc 2 d, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hsubAB : geodesicSetA G d x ∪ geodesicSetB G d x ⊆
      G.closerSet (x 2) (x 1) \ (x '' Set.Icc 2 d) :=
    Set.subset_sdiff.mpr ⟨geodesicSetA_union_B_subset_closerSet_two_one hndb.connected hd2 hx,
      disjoint_geodesicSetA_union_B_geodesic hndb.connected hx⟩
  have hle := Set.ncard_le_ncard hsubAB (Set.toFinite _)
  rw [Set.ncard_sdiff hsub2, hcl, him] at hle
  omega

private lemma exists_boundary_mem_by_dist [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    ∀ (n : ℕ) {w : V}, G.dist (x 2) w = n →
      w ∈ G.closerSet (x 2) (x 1) \ insert (geodesicExtraVert G d x) (x '' Set.Icc 2 d) →
      (geodesicSetA G d x ∪ geodesicSetB G d x ∪
        (G.neighborSet (geodesicExtraVert G d x) ∩
          (distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
              (geodesicExtraLevel G d x : ℤ) ∪
            distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
              ((geodesicExtraLevel G d x : ℤ) - 1)))).Nonempty := by
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have hd2 : 2 ≤ d := two_le_diam_of_ndb_diam_add_one hdiam hndb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hdist hw
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hw_eq : x 2 = w := hndb.connected.dist_eq_zero_iff.mp hdist
      exact absurd (.inr ⟨2, ⟨le_refl 2, hd2⟩, hw_eq⟩) hw.2
    · have hne2w : x 2 ≠ w := fun h ↦ by subst h; simp at hdist; omega
      obtain ⟨p, hwp, hp_dist⟩ := exists_adj_pred_of_ne hndb.connected hne2w
      have hp_cl : p ∈ G.closerSet (x 2) (x 1) :=
        mem_closerSet_of_shortest_path hndb.connected hw.1
          (by rw [dist_eq_one_iff_adj.mpr hwp.symm]; omega)
      by_cases hp_in : p ∈ insert u (x '' Set.Icc 2 d)
      · have hw_not_cl10 : w ∉ G.closerSet (x 1) (x 0) := by
          rw [closerSet_one_zero_eq_insert hndb hdiam hx]
          rintro (rfl | ⟨i, ⟨hi1, hid⟩, rfl⟩)
          · exact hw.2 (.inl rfl)
          · rcases eq_or_lt_of_le hi1 with rfl | hi2
            · exact right_notMem_closerSet hw.1
            · exact hw.2 (.inr ⟨i, ⟨hi2, hid⟩, rfl⟩)
        have hw0_le : G.dist w (x 0) ≤ G.dist w (x 1) := by
          rw [hndb.connected.mem_closerSet_iff] at hw_not_cl10; omega
        have hw2_lt : G.dist w (x 2) < G.dist w (x 1) :=
          hndb.connected.mem_closerSet_iff.mp hw.1
        rcases hp_in with rfl | ⟨i, ⟨hi2, hid⟩, rfl⟩
        · have hℓ3 : 3 ≤ ℓ := by
            have h2 := two_le_geodesicExtraLevel hndb hdiam hx
            by_contra hlt3
            have hℓ2 : ℓ = 2 := by omega
            exact geodesicExtraVert_notMem_closerSet_two_one_of_eq_two hndb hdiam hx hℓ2 hp_cl
          have hu2 : G.dist (x 2) u = ℓ - 2 := by
            rw [SimpleGraph.dist_comm, geodesicExtraVert_dist_two_of_three_le hndb hdiam hx hℓ3]
          have hw2_eq : G.dist w (x 2) = ℓ - 1 := by rw [SimpleGraph.dist_comm]; omega
          have hw1_le : G.dist w (x 1) ≤ G.dist w u + G.dist u (x 1) :=
            hndb.connected.dist_triangle
          have hu0_le : G.dist u (x 0) ≤ G.dist u w + G.dist w (x 0) :=
            hndb.connected.dist_triangle
          rw [dist_eq_one_iff_adj.mpr hwp, geodesicExtraVert_dist_one hndb hdiam hx] at hw1_le
          rw [dist_eq_one_iff_adj.mpr hwp.symm, geodesicExtraVert_dist_zero] at hu0_le
          refine ⟨w, .inr ⟨hwp.symm, ?_⟩⟩
          simp only [Set.mem_union, mem_distLayer]; omega
        · have h2i : G.dist (x 2) (x i) = i - 2 := hx.dist_eq hi2 hid
          have hw2_eq : G.dist w (x 2) = i - 1 := by rw [SimpleGraph.dist_comm]; omega
          have hw1_le : G.dist w (x 1) ≤ G.dist w (x i) + G.dist (x i) (x 1) :=
            hndb.connected.dist_triangle
          have hi0_le : G.dist (x i) (x 0) ≤ G.dist (x i) w + G.dist w (x 0) :=
            hndb.connected.dist_triangle
          rw [dist_eq_one_iff_adj.mpr hwp, hx.dist_eq_of_ge (by omega : 1 ≤ i) hid] at hw1_le
          rw [dist_eq_one_iff_adj.mpr hwp.symm, hx.dist_eq_of_ge (Nat.zero_le i) hid] at hi0_le
          have hw1_eq : G.dist w (x 1) = i := by omega
          have hw0_cases : G.dist w (x 0) = i ∨ G.dist w (x 0) = i - 1 := by omega
          rcases hw0_cases with hw0_eq | hw0_eq
          · refine ⟨w, .inl (.inl (mem_geodesicSetA.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, hid⟩,
              hwp.symm, ?_⟩))⟩
            rw [mem_distLayer]; omega
          · rcases eq_or_lt_of_le hi2 with rfl | hi3
            · refine ⟨w, .inl (.inr (mem_geodesicSetB.mpr (.inl ⟨hwp.symm, ?_⟩)))⟩
              rw [mem_distLayer]; omega
            · rcases eq_or_lt_of_le hid with rfl | hid1
              · refine ⟨w, .inl (.inr (mem_geodesicSetB.mpr (.inr ⟨hwp.symm, ?_⟩)))⟩
                rw [mem_distLayer]; omega
              · exfalso
                exact prop_3_1_i_not_adj hndb hdiam hx hi3 (by omega)
                  (.inl (mem_distLayer.mpr ⟨by omega, by omega⟩)) hwp.symm
      · exact ih (G.dist (x 2) p) (by omega) rfl ⟨hp_cl, hp_in⟩

/-- Whenever `G.closerSet (x 2) (x 1) \ insert (geodesicExtraVert G d x) (x '' Set.Icc 2 d)` is
nonempty, the union of `geodesicSetA`, `geodesicSetB`, and the neighbors of
`geodesicExtraVert G d x` in `D^ℓ_ℓ ∪ D^ℓ_{ℓ - 1}` is nonempty. -/
theorem geodesicSetA_union_B_union_extra_nonempty [Finite V] {G : SimpleGraph V} {d : ℕ}
    {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x)
    (hne : (G.closerSet (x 2) (x 1) \
      insert (geodesicExtraVert G d x) (x '' Set.Icc 2 d)).Nonempty) :
    (geodesicSetA G d x ∪ geodesicSetB G d x ∪
      (G.neighborSet (geodesicExtraVert G d x) ∩
        (distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
            (geodesicExtraLevel G d x : ℤ) ∪
          distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
            ((geodesicExtraLevel G d x : ℤ) - 1)))).Nonempty := by
  obtain ⟨w, hw⟩ := hne
  exact exists_boundary_mem_by_dist hndb hdiam hx (G.dist (x 2) w) rfl hw

/-- When `geodesicExtraLevel G d x = 2`, `geodesicSetA G d x ∪ geodesicSetB G d x` is nonempty. -/
theorem geodesicSetA_union_B_nonempty_of_eq_two [Finite V] {G : SimpleGraph V} {d : ℕ}
    {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : geodesicExtraLevel G d x = 2) :
    (geodesicSetA G d x ∪ geodesicSetB G d x).Nonempty := by
  set u := geodesicExtraVert G d x
  have hd2 : 2 ≤ d := two_le_diam_of_ndb_diam_add_one hdiam hndb
  have hadj21 : G.Adj (x 2) (x 1) := (hx.adj (by omega : 1 < d)).symm
  have hcl := hndb.ncard_closerSet_eq hadj21
  have hsub2 := eq2_subset_closerSet_two_one hx
  have hinj : Set.InjOn x (Set.Icc 2 d) :=
    fun i hi j hj hij ↦ (hx.injOn hi.2 hj.2).mp hij
  have him : (x '' Set.Icc 2 d).ncard = d - 1 := by
    rw [hinj.ncard_image, ← Finset.coe_Icc 2 d, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hsdiff_eq : G.closerSet (x 2) (x 1) \ insert u (x '' Set.Icc 2 d) =
      G.closerSet (x 2) (x 1) \ (x '' Set.Icc 2 d) := by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or]
    refine ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_, h2⟩⟩
    rintro rfl
    exact geodesicExtraVert_notMem_closerSet_two_one_of_eq_two hndb hdiam hx hℓ h1
  have hncard : (G.closerSet (x 2) (x 1) \ insert u (x '' Set.Icc 2 d)).ncard = 2 := by
    rw [hsdiff_eq, Set.ncard_sdiff hsub2, hcl, him]; omega
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hncard ▸ (by decide : 0 < 2))
  -- Walk back along a shortest path from `x 2` to `w`; `p = u` cannot occur since `ℓ = 2`.
  suffices ∀ (n : ℕ) {z : V}, G.dist (x 2) z = n →
      z ∈ G.closerSet (x 2) (x 1) \ insert u (x '' Set.Icc 2 d) →
      (geodesicSetA G d x ∪ geodesicSetB G d x).Nonempty from
    this (G.dist (x 2) w) rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hdist hz
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hz_eq : x 2 = z := hndb.connected.dist_eq_zero_iff.mp hdist
      exact absurd (.inr ⟨2, ⟨le_refl 2, hd2⟩, hz_eq⟩) hz.2
    · have hne2z : x 2 ≠ z := fun h ↦ by subst h; simp at hdist; omega
      obtain ⟨p, hzp, hp_dist⟩ := exists_adj_pred_of_ne hndb.connected hne2z
      have hp_cl : p ∈ G.closerSet (x 2) (x 1) :=
        mem_closerSet_of_shortest_path hndb.connected hz.1
          (by rw [dist_eq_one_iff_adj.mpr hzp.symm]; omega)
      by_cases hp_in : p ∈ insert u (x '' Set.Icc 2 d)
      · rcases hp_in with rfl | ⟨i, ⟨hi2, hid⟩, rfl⟩
        · exact absurd hp_cl
            (geodesicExtraVert_notMem_closerSet_two_one_of_eq_two hndb hdiam hx hℓ)
        · have hz_not_cl10 : z ∉ G.closerSet (x 1) (x 0) := by
            rw [closerSet_one_zero_eq_insert hndb hdiam hx]
            rintro (rfl | ⟨j, ⟨hj1, hjd⟩, rfl⟩)
            · exact hz.2 (.inl rfl)
            · rcases eq_or_lt_of_le hj1 with rfl | hj2
              · exact right_notMem_closerSet hz.1
              · exact hz.2 (.inr ⟨j, ⟨hj2, hjd⟩, rfl⟩)
          have hz0_le : G.dist z (x 0) ≤ G.dist z (x 1) := by
            rw [hndb.connected.mem_closerSet_iff] at hz_not_cl10; omega
          have hz2_lt : G.dist z (x 2) < G.dist z (x 1) :=
            hndb.connected.mem_closerSet_iff.mp hz.1
          have h2i : G.dist (x 2) (x i) = i - 2 := hx.dist_eq hi2 hid
          have hz2_eq : G.dist z (x 2) = i - 1 := by rw [SimpleGraph.dist_comm]; omega
          have hz1_le : G.dist z (x 1) ≤ G.dist z (x i) + G.dist (x i) (x 1) :=
            hndb.connected.dist_triangle
          have hi0_le : G.dist (x i) (x 0) ≤ G.dist (x i) z + G.dist z (x 0) :=
            hndb.connected.dist_triangle
          rw [dist_eq_one_iff_adj.mpr hzp, hx.dist_eq_of_ge (by omega : 1 ≤ i) hid] at hz1_le
          rw [dist_eq_one_iff_adj.mpr hzp.symm, hx.dist_eq_of_ge (Nat.zero_le i) hid] at hi0_le
          have hz1_eq : G.dist z (x 1) = i := by omega
          have hz0_cases : G.dist z (x 0) = i ∨ G.dist z (x 0) = i - 1 := by omega
          rcases hz0_cases with hz0_eq | hz0_eq
          · refine ⟨z, .inl (mem_geodesicSetA.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, hid⟩,
              hzp.symm, ?_⟩)⟩
            rw [mem_distLayer]; omega
          · rcases eq_or_lt_of_le hi2 with rfl | hi3
            · refine ⟨z, .inr (mem_geodesicSetB.mpr (.inl ⟨hzp.symm, ?_⟩))⟩
              rw [mem_distLayer]; omega
            · rcases eq_or_lt_of_le hid with rfl | hid1
              · refine ⟨z, .inr (mem_geodesicSetB.mpr (.inr ⟨hzp.symm, ?_⟩))⟩
                rw [mem_distLayer]; omega
              · exfalso
                exact prop_3_1_i_not_adj hndb hdiam hx hi3 (by omega)
                  (.inl (mem_distLayer.mpr ⟨by omega, by omega⟩)) hzp.symm
      · exact ih (G.dist (x 2) p) (by omega) rfl ⟨hp_cl, hp_in⟩

/-- When `3 ≤ geodesicExtraLevel G d x`, the union of `geodesicSetA`, `geodesicSetB`, and the
neighbors of `geodesicExtraVert G d x` in `D^ℓ_ℓ ∪ D^ℓ_{ℓ - 1}` has cardinality `1`. -/
theorem prop_3_2_ii [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    (geodesicSetA G d x ∪ geodesicSetB G d x ∪
      (G.neighborSet (geodesicExtraVert G d x) ∩
        (distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
            (geodesicExtraLevel G d x : ℤ) ∪
          distLayer G (x 1) (x 0) (geodesicExtraLevel G d x : ℤ)
            ((geodesicExtraLevel G d x : ℤ) - 1)))).ncard = 1 := by
  set u := geodesicExtraVert G d x
  set ℓ := geodesicExtraLevel G d x
  have hℓd : ℓ ≤ d := geodesicExtraLevel_le_diam hndb hdiam
  have hadj21 : G.Adj (x 2) (x 1) := (hx.adj (by omega : 1 < d)).symm
  have hcl := hndb.ncard_closerSet_eq hadj21
  have hsub_ins : insert u (x '' Set.Icc 2 d) ⊆ G.closerSet (x 2) (x 1) :=
    Set.insert_subset (geodesicExtraVert_mem_closerSet_two_one_of_three_le hndb hdiam hx hℓ)
      (eq2_subset_closerSet_two_one hx)
  have hu_not : u ∉ x '' Set.Icc 2 d := fun ⟨i, ⟨hi2, hid⟩, hxi⟩ ↦
    geodesicExtraVert_notMem_geodesic hndb hdiam hx ⟨i, ⟨by omega, hid⟩, hxi⟩
  have hinj : Set.InjOn x (Set.Icc 2 d) :=
    fun i hi j hj hij ↦ (hx.injOn hi.2 hj.2).mp hij
  have him : (insert u (x '' Set.Icc 2 d)).ncard = d := by
    rw [Set.ncard_insert_of_notMem hu_not, hinj.ncard_image,
      ← Finset.coe_Icc 2 d, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hsdiff_ncard : (G.closerSet (x 2) (x 1) \ insert u (x '' Set.Icc 2 d)).ncard = 1 := by
    rw [Set.ncard_sdiff hsub_ins, hcl, him]; omega
  have hsub_tot : geodesicSetA G d x ∪ geodesicSetB G d x ∪
      (G.neighborSet u ∩ (distLayer G (x 1) (x 0) (ℓ : ℤ) (ℓ : ℤ) ∪
        distLayer G (x 1) (x 0) (ℓ : ℤ) ((ℓ : ℤ) - 1))) ⊆
      G.closerSet (x 2) (x 1) \ insert u (x '' Set.Icc 2 d) := by
    rintro z (hzAB | ⟨huz, hzL⟩)
    · refine ⟨geodesicSetA_union_B_subset_closerSet_two_one hndb.connected (by omega) hx hzAB, ?_⟩
      intro hmem
      have hcl10 : z ∈ G.closerSet (x 1) (x 0) := by
        rw [closerSet_one_zero_eq_insert hndb hdiam hx]
        rcases hmem with rfl | ⟨i, ⟨hi2, hid⟩, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨i, ⟨by omega, hid⟩, rfl⟩
      exact Set.disjoint_left.mp
        (disjoint_geodesicSetA_union_B_closerSet_one_zero hndb.connected) hzAB hcl10
    · simp only [Set.mem_union, mem_distLayer] at hzL
      refine ⟨?_, ?_⟩
      · rw [hndb.connected.mem_closerSet_iff]
        have hzu : G.dist z u = 1 := dist_eq_one_iff_adj.mpr huz.symm
        have hu2 : G.dist u (x 2) = ℓ - 2 := geodesicExtraVert_dist_two_of_three_le hndb hdiam hx hℓ
        have htri : G.dist z (x 2) ≤ G.dist z u + G.dist u (x 2) := hndb.connected.dist_triangle
        rw [hzu, hu2] at htri
        rcases hzL with ⟨hz1, _⟩ | ⟨hz1, _⟩ <;> omega
      · intro hmem
        have hcl10 : z ∈ G.closerSet (x 1) (x 0) := by
          rw [closerSet_one_zero_eq_insert hndb hdiam hx]
          rcases hmem with rfl | ⟨i, ⟨hi2, hid⟩, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨i, ⟨by omega, hid⟩, rfl⟩
        rw [hndb.connected.mem_closerSet_iff] at hcl10
        rcases hzL with ⟨hz1, hz0⟩ | ⟨hz1, hz0⟩ <;> omega
  have hle := Set.ncard_le_ncard hsub_tot (Set.toFinite _)
  rw [hsdiff_ncard] at hle
  have hne := geodesicSetA_union_B_union_extra_nonempty hndb hdiam hx
    ((Set.ncard_pos (Set.toFinite _)).mp (by rw [hsdiff_ncard]; decide))
  exact le_antisymm hle ((Set.ncard_pos (Set.toFinite _)).mpr hne)

end SetsABAndStructuralProps

end Papers.arxiv_2105_10655
