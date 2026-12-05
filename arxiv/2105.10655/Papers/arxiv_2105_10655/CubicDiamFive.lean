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

/-!
# Cubic Diameter-Five Obstruction: Helpers and High-Level Cases

This module formalizes shared graph-theoretic helpers and the cases $\ell = 5$ and $\ell = 4$ of
Proposition 5.1 (``) in Section 5 (``) of Blas Fernández,
Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced graphs*,
`arXiv:2105.10655` (v1), under standard Lean axioms. The cases $\ell = 3$, $\ell = 2$, and the
concluding theorem `prop_5_1_diam_ne_five` live in `Papers.arxiv_2105_10655.CubicDiamFiveLow`.

## Main declarations

- `Papers.arxiv_2105_10655.three_le_ell_setup`
- `Papers.arxiv_2105_10655.diam_five_ell_eq_five`
- `Papers.arxiv_2105_10655.diam_five_ell_eq_four`

## Source correspondence

- Section 5 (``), Proposition 5.1 (``), setup for
  $\ell \ge 3$: `three_le_ell_setup`.
- Section 5, Proposition 5.1 ($\ell = 5$): `diam_five_ell_eq_five`.
- Section 5, Proposition 5.1 ($\ell = 4$) and Figure 2(a) (``): `diam_five_ell_eq_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

section Helpers

variable {V : Type*}

/-- If `a ∈ S` and `S` is closed under moving to neighbors in `G.closerSet a b`, then
`G.closerSet a b ⊆ S`. -/
theorem closerSet_subset_of_closed {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} {S : Set V} (ha : a ∈ S)
    (hclosed : ∀ s ∈ S, G.neighborSet s ∩ G.closerSet a b ⊆ S) :
    G.closerSet a b ⊆ S := by
  intro t ht
  obtain ⟨y, hy, hy0, hyt⟩ :=
    exists_isGeodesicOfLength_of_dist_eq hconn (rfl : G.dist a t = G.dist a t)
  have hmem : ∀ k ≤ G.dist a t, y k ∈ S := by
    intro k hk
    induction k with
    | zero => simpa [hy0] using ha
    | succ k ih =>
      have hk' : k < G.dist a t := by omega
      have h0k : G.dist a (y (k + 1)) = k + 1 := by
        simpa [hy0] using hy.dist_eq (Nat.zero_le (k + 1)) hk
      have hkt : G.dist (y (k + 1)) t = G.dist a t - (k + 1) := by
        simpa [hyt] using hy.dist_eq hk le_rfl
      exact hclosed _ (ih (by omega))
        ⟨hy.adj hk', mem_closerSet_of_shortest_path hconn ht (by omega)⟩
  simpa [hyt] using hmem (G.dist a t) le_rfl

/-- Membership in `G.closerSet a b` from strict distance inequality on a connected graph. -/
theorem mem_closerSet_of_dist_lt {G : SimpleGraph V} (hconn : G.Connected) {a b w : V}
    (h : G.dist w a < G.dist w b) : w ∈ G.closerSet a b := hconn.mem_closerSet_iff.mpr h

/-- Non-membership in `G.closerSet a b` from `G.dist w b ≤ G.dist w a` on a connected graph. -/
theorem notMem_closerSet_of_dist_le {G : SimpleGraph V} (hconn : G.Connected) {a b w : V}
    (h : G.dist w b ≤ G.dist w a) : w ∉ G.closerSet a b := by
  rw [hconn.mem_closerSet_iff]; omega

/-- Adjacent vertices differ in distance to any fixed vertex by at most `1`. -/
theorem dist_adj_bounds {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (huv : G.Adj u v) (w : V) :
    G.dist u w ≤ G.dist v w + 1 ∧ G.dist v w ≤ G.dist u w + 1 := by
  have h1 : G.dist u w ≤ G.dist u v + G.dist v w := hconn.dist_triangle
  have h2 : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr huv] at h1; rw [dist_eq_one_iff_adj.mpr huv.symm] at h2; omega

/-- A subset of `G.neighborSet a` of cardinality at least `k` equals `G.neighborSet a` in a
`k`-regular graph. -/
theorem neighborSet_eq_of_subset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) {a : V} {S : Set V}
    (hsub : S ⊆ G.neighborSet a) (hcard : k ≤ S.ncard) : G.neighborSet a = S := by
  have hdeg : (G.neighborSet a).ncard = k := G.ncard_neighborSet a ▸ hreg a
  exact (Set.eq_of_subset_of_ncard_le hsub (hdeg ▸ hcard) (Set.toFinite _)).symm

/-- Explicit three-element neighbor set `{b, c, e}` in a cubic (`3`-regular) graph. -/
theorem neighborSet_eq_triple [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {a b c e : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hae : G.Adj a e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    G.neighborSet a = {b, c, e} := by
  refine neighborSet_eq_of_subset hreg (by rintro z (rfl | rfl | rfl) <;> assumption) ?_
  rw [Set.ncard_insert_of_notMem (by simp [hbc, hbe]), Set.ncard_pair hce]

/-- In a `k`-regular graph, if `G.neighborSet a ∩ S` has fewer than `k` vertices, `a` has a
neighbor outside `S`. -/
theorem exists_neighbor_notMem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (a : V) {S : Set V}
    (hlt : (G.neighborSet a ∩ S).ncard < k) : ∃ b : V, G.Adj a b ∧ b ∉ S := by
  have hdeg : (G.neighborSet a).ncard = k := G.ncard_neighborSet a ▸ hreg a
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet a) S (Set.toFinite _)
  have hpos : 0 < (G.neighborSet a \ S).ncard := by omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact ⟨b, hb.1, hb.2⟩

/-- In a cubic graph, every vertex `a` has a neighbor distinct from any two given vertices. -/
theorem exists_third_neighbor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (a b c : V) : ∃ z : V, G.Adj a z ∧ z ≠ b ∧ z ≠ c := by
  have hlt : (G.neighborSet a ∩ {b, c}).ncard < 3 := by
    have hle := Set.ncard_le_ncard
      (Set.inter_subset_right : G.neighborSet a ∩ {b, c} ⊆ _) (Set.toFinite _)
    have hc : ({b, c} : Set V).ncard ≤ 2 := by simpa using Set.ncard_insert_le b ({c} : Set V)
    omega
  obtain ⟨z, haz, hz⟩ := exists_neighbor_notMem hreg a hlt
  exact ⟨z, haz, fun h ↦ hz (h ▸ Set.mem_insert _ _),
    fun h ↦ hz (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- One-step predecessor from the left when `G.dist a b = n + 1`. -/
theorem exists_pred_dist_left {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    {n : ℕ} (hd : G.dist a b = n + 1) : ∃ c : V, G.Adj a c ∧ G.dist c b = n := by
  obtain ⟨y, hy, hy0, hyb⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  refine ⟨y 1, hy0 ▸ hy.adj (by omega), ?_⟩
  rw [← hyb, hy.dist_eq (by omega) le_rfl]; omega

/-- One-step predecessor from the right when `G.dist a b = n + 1`. -/
theorem exists_pred_dist_right {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    {n : ℕ} (hd : G.dist a b = n + 1) : ∃ c : V, G.Adj c b ∧ G.dist a c = n := by
  obtain ⟨y, hy, hy0, hyb⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  refine ⟨y n, hyb ▸ hy.adj (by omega), ?_⟩
  rw [← hy0, hy.dist_eq (Nat.zero_le n) (by omega)]; simp

/-- Common neighbor witness for two vertices at distance `2` in a connected graph. -/
theorem exists_common_neighbor_of_dist_eq_two {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (hd : G.dist a b = 2) : ∃ c : V, G.Adj a c ∧ G.Adj c b := by
  obtain ⟨y, hy, hy0, hy2⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  exact ⟨y 1, hy0 ▸ hy.adj (by omega), hy2 ▸ hy.adj (by omega)⟩

/-- If `S ⊆ G.closerSet a b` has cardinality at least `γ`, then `G.closerSet a b = S`. -/
theorem closerSet_eq_of_subset_ncard [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : S ⊆ G.closerSet a b) (hcard : γ ≤ S.ncard) : G.closerSet a b = S := by
  have hcl : (G.closerSet a b).ncard = γ := hndb.ncard_closerSet_eq hab
  exact (Set.eq_of_subset_of_ncard_le hsub (hcl ▸ hcard) (Set.toFinite _)).symm

/-- Contradiction when a subset `S ⊆ G.closerSet a b` has strictly more than `γ` elements. -/
theorem false_of_subset_closerSet_lt [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : S ⊆ G.closerSet a b) (hgt : γ < S.ncard) : False := by
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hndb.ncard_closerSet_eq hab] at hle; omega

/-- Contradiction when `G.closerSet a b ⊆ S` with `S.ncard < γ`. -/
theorem false_of_closerSet_subset_lt [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b : V} (hab : G.Adj a b) {S : Set V}
    (hsub : G.closerSet a b ⊆ S) (hlt : S.ncard < γ) : False := by
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hndb.ncard_closerSet_eq hab] at hle; omega

/-- A vertex `a` of degree `3` cannot have neighbors `b, c, e` where both `c` and `e` are
adjacent to `b`, because then `G.closerSet a b = {a}`. -/
theorem not_adj_of_common_two_neighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {γ : ℕ} (hγ : 2 ≤ γ)
    (hndb : G.IsNicelyDistanceBalancedWith γ) {a b c e : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hae : G.Adj a e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hcb : G.Adj c b) (heb : G.Adj e b) : False := by
  have hNa := neighborSet_eq_triple hreg hab hac hae hbc hbe hce
  have hcl : G.closerSet a b = {a} := by
    refine closerSet_eq_singleton_of_neighborSet_disjoint hndb.connected hab.ne ?_
    rw [hNa, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl | rfl, hmem⟩
    · exact right_notMem_closerSet hmem
    · have h1 := dist_eq_one_iff_adj.mpr hac.symm; have h2 := dist_eq_one_iff_adj.mpr hcb
      rw [hndb.connected.mem_closerSet_iff] at hmem; omega
    · have h1 := dist_eq_one_iff_adj.mpr hae.symm; have h2 := dist_eq_one_iff_adj.mpr heb
      rw [hndb.connected.mem_closerSet_iff] at hmem; omega
  exact false_of_closerSet_subset_lt hndb hab (by rw [hcl])
    (by simp only [Set.ncard_singleton]; omega)

/-- Injective index difference inequality along a geodesic `x` of length `5`. -/
theorem geodesic_five_ne {G : SimpleGraph V} {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (hab : a ≠ b) : x a ≠ x b :=
  fun h ↦ hab ((hx.injOn ha hb).mp h)

/-- Set `{x 2, x 3, x 4, x 5, u}` is contained in `G.closerSet (x 1) (x 0)`. -/
theorem geodesic_two_to_five_insert_subset_one_zero [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) :
    ({x 2, x 3, x 4, x 5, geodesicExtraVert G 5 x} : Set V) ⊆ G.closerSet (x 1) (x 0) := by
  rintro a (rfl | rfl | rfl | rfl | rfl) <;>
    first | exact hx.mem_closerSet_one_zero (by omega) (by omega) |
      exact geodesicExtraVert_mem_closerSet hndb hdiam hx

/-- Set `{x 2, x 3, x 4, x 5, u}` is contained in `G.closerSet (x 2) (x 1)` when
`3 ≤ geodesicExtraLevel G 5 x`. -/
theorem geodesic_two_to_five_insert_subset_two_one [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (hℓ : 3 ≤ geodesicExtraLevel G 5 x) :
    ({x 2, x 3, x 4, x 5, geodesicExtraVert G 5 x} : Set V) ⊆ G.closerSet (x 2) (x 1) := by
  rintro a (rfl | rfl | rfl | rfl | rfl) <;>
    first | exact hx.mem_closerSet_two_one (by omega) (by omega) |
      exact geodesicExtraVert_mem_closerSet_two_one_of_three_le hndb hdiam hx hℓ

/-- Cardinality of `{x 2, x 3, x 4, x 5, u}` along a geodesic `x` of length `5` with `u` disjoint
from `x 0..5`. -/
theorem ncard_geodesic_two_to_five_insert {G : SimpleGraph V} {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) {u : V} (hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i) :
    ({x 2, x 3, x 4, x 5, u} : Set V).ncard = 5 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair (hu_ne (by omega)).symm]
  · rintro (h | h)
    · exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
    · exact hu_ne (by omega) h.symm
  · rintro (h | h | h) <;> first
      | exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
      | exact hu_ne (by omega) h.symm
  · rintro (h | h | h | h) <;> first
      | exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
      | exact hu_ne (by omega) h.symm

/-- Exact form of `G.closerSet (x 4) (x 5)` when `u ∈ G.closerSet (x 4) (x 5)` is outside
`x 0..5`. -/
theorem closerSet_four_five_eq_insert_u [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x)
    {u : V} (hu_cl : u ∈ G.closerSet (x 4) (x 5)) (hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i) :
    G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1, x 0, u} := by
  have hsub : ({x 4, x 3, x 2, x 1, x 0, u} : Set V) ⊆ G.closerSet (x 4) (x 5) := by
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact hu_cl | exact hx.mem_closerSet_pred_diam (by omega) (by omega)
  refine closerSet_eq_of_subset_ncard hndb (hx.adj (by omega : 4 < 5)) hsub ?_
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_pair (hu_ne (by omega)).symm]
  · rintro (h | h)
    · exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
    · exact hu_ne (by omega) h.symm
  · rintro (h | h | h) <;> first
      | exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
      | exact hu_ne (by omega) h.symm
  · rintro (h | h | h | h) <;> first
      | exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
      | exact hu_ne (by omega) h.symm
  · rintro (h | h | h | h | h) <;> first
      | exact geodesic_five_ne hx (by omega) (by omega) (by omega) h
      | exact hu_ne (by omega) h.symm

/-- Setup when `k = 3`, `3 ≤ d`, `G.diam = d`, `γ = d + 1`, and `3 ≤ geodesicExtraLevel G d x`:
unique `w ∈ D^1_1`, unique `y₂ ∈ D^2_1`, non-adjacency of `w` to `x 2` and `y₂`, and neighbor
`v ∈ D^2_2` of `w`. -/
theorem three_le_ell_setup [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {d : ℕ} (hd3 : 3 ≤ d) (hdiam : G.diam = d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    ∃ w y₂ v : V,
      distLayer G (x 1) (x 0) 1 1 = {w} ∧
      distLayer G (x 1) (x 0) 2 1 = {y₂} ∧
      ¬ G.Adj (x 2) w ∧
      ¬ G.Adj y₂ w ∧
      G.neighborSet w = {x 0, x 1, v} ∧
      v ∈ distLayer G (x 1) (x 0) 2 2 ∧
      G.neighborSet (x 0) = {x 1, w, y₂} ∧
      G.neighborSet (x 1) = {x 0, x 2, w} := by
  have hadj01 : G.Adj (x 0) (x 1) := hx.adj (by omega)
  have hadj12 : G.Adj (x 1) (x 2) := hx.adj (by omega)
  have h12_card : (distLayer G (x 1) (x 0) 1 2).ncard = 1 :=
    ncard_distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ
  have hdeg01 := degree_eq_one_add_ncard_distLayer hreg hadj01.symm
  have h11_card : (distLayer G (x 1) (x 0) 1 1).ncard = 1 := by omega
  have h21_card : (distLayer G (x 1) (x 0) 2 1).ncard = 1 := by omega
  obtain ⟨w, hw_sing⟩ := Set.ncard_eq_one.mp h11_card
  obtain ⟨y₂, hy₂_sing⟩ := Set.ncard_eq_one.mp h21_card
  have hw_mem : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  have hy₂_mem : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_sing ▸ Set.mem_singleton y₂
  obtain ⟨hw1_d, hw0_d⟩ := mem_distLayer.mp hw_mem
  obtain ⟨hy₂1_d, hy₂0_d⟩ := mem_distLayer.mp hy₂_mem
  have hw1 : G.Adj (x 1) w := dist_eq_one_iff_adj.mp (by rw [SimpleGraph.dist_comm]; omega)
  have hw0 : G.Adj (x 0) w := dist_eq_one_iff_adj.mp (by rw [SimpleGraph.dist_comm]; omega)
  have hy₂0 : G.Adj (x 0) y₂ := dist_eq_one_iff_adj.mp (by rw [SimpleGraph.dist_comm]; omega)
  have hx0_ne_x2 : x 0 ≠ x 2 := fun h ↦ by
    have := (hx.injOn (by omega) (by omega)).mp h; omega
  have hx2_ne_w : x 2 ≠ w := fun h ↦ by
    subst h; have := hx.dist_eq (by omega : 0 ≤ 2) (by omega)
    rw [SimpleGraph.dist_comm] at this; omega
  have hx1_ne_y₂ : x 1 ≠ y₂ := fun h ↦ by subst h; simp at hy₂1_d
  have hw_ne_y₂ : w ≠ y₂ := fun h ↦ by subst h; omega
  have hNx1 : G.neighborSet (x 1) = {x 0, x 2, w} :=
    neighborSet_eq_triple hreg hadj01.symm hadj12 hw1 hx0_ne_x2 hw0.ne hx2_ne_w
  have hNx0 : G.neighborSet (x 0) = {x 1, w, y₂} :=
    neighborSet_eq_triple hreg hadj01 hw0 hy₂0 hw1.ne hx1_ne_y₂ hw_ne_y₂
  have hnx2w : ¬ G.Adj (x 2) w := fun hadj ↦
    not_adj_of_common_two_neighbors hreg (by omega) hndb hw1 hadj01.symm hadj12
      hw0.ne.symm hx2_ne_w.symm hx0_ne_x2 hw0 hadj
  have hny₂w : ¬ G.Adj y₂ w := fun hadj ↦
    not_adj_of_common_two_neighbors hreg (by omega) hndb hw0 hadj01 hy₂0
      hw1.ne.symm hw_ne_y₂ hx1_ne_y₂ hw1 hadj
  obtain ⟨v, hwv, hv_ne0, hv_ne1⟩ := exists_third_neighbor hreg w (x 0) (x 1)
  have hv_in := lemma_2_1_ii hndb.connected hadj01.symm hw_mem hwv
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hv_in
  have h12_sing : distLayer G (x 1) (x 0) 1 2 = {x 2} :=
    distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ
  have hv_mem : v ∈ distLayer G (x 1) (x 0) 2 2 := by
    rcases hv_in with (((((h00 | h01) | h10) | h11) | h12) | h21) | h22
    · rw [distLayer_zero_zero hndb.connected hadj01.symm] at h00; exact h00.elim
    · rw [distLayer_zero_one hndb.connected hadj01.symm, Set.mem_singleton_iff] at h01
      exact absurd h01 hv_ne1
    · rw [distLayer_one_zero hndb.connected hadj01.symm, Set.mem_singleton_iff] at h10
      exact absurd h10 hv_ne0
    · rw [hw_sing, Set.mem_singleton_iff] at h11; subst h11; exact absurd rfl hwv.ne
    · rw [h12_sing, Set.mem_singleton_iff] at h12; subst h12; exact absurd hwv.symm hnx2w
    · rw [hy₂_sing, Set.mem_singleton_iff] at h21; subst h21; exact absurd hwv.symm hny₂w
    · exact h22
  have hNw : G.neighborSet w = {x 0, x 1, v} :=
    neighborSet_eq_triple hreg hw0.symm hw1.symm hwv hadj01.ne hv_ne0.symm hv_ne1.symm
  exact ⟨w, y₂, v, hw_sing, hy₂_sing, hnx2w, hny₂w, hNw, hv_mem, hNx0, hNx1⟩

private lemma exists_adj_x_two_mem_21_or_22 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {d : ℕ} (hd3 : 3 ≤ d) (hdiam : G.diam = d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) (hℓ : 4 ≤ geodesicExtraLevel G d x) {w : V}
    (hw_sing : distLayer G (x 1) (x 0) 1 1 = {w}) (hnx2w : ¬ G.Adj (x 2) w) :
    ∃ z₂ : V, G.Adj (x 2) z₂ ∧ z₂ ≠ x 1 ∧ z₂ ≠ x 3 ∧
      (z₂ ∈ distLayer G (x 1) (x 0) 2 1 ∨ z₂ ∈ distLayer G (x 1) (x 0) 2 2) := by
  obtain ⟨z₂, hx2z₂, hz₂_ne1, hz₂_ne3⟩ := exists_third_neighbor hreg (x 2) (x 1) (x 3)
  have hz₂_in := lemma_2_1_iii hndb.connected (hx.adj (by omega : 0 < d)).symm
    (hx.mem_distLayer_one_zero (by omega) (by omega)) hx2z₂
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at hz₂_in
  refine ⟨z₂, hx2z₂, hz₂_ne1, hz₂_ne3, ?_⟩
  rcases hz₂_in with ((((h01 | h11) | h12) | h21) | h22) | h23
  · rw [distLayer_zero_one hndb.connected (hx.adj (by omega)).symm, Set.mem_singleton_iff] at h01
    exact absurd h01 hz₂_ne1
  · rw [hw_sing, Set.mem_singleton_iff] at h11; subst h11; exact absurd hx2z₂ hnx2w
  · rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega),
      Set.mem_singleton_iff] at h12; subst h12; exact absurd rfl hx2z₂.ne
  · exact .inl h21
  · exact .inr h22
  · have h3 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
      (by omega)
    simp only [Nat.cast_ofNat, Int.reduceSub] at h3
    rw [h3, Set.mem_singleton_iff] at h23; exact absurd h23 hz₂_ne3

/-- If `v` in `D^3_3` has distance `2` to `x 5`, `4 ≠ geodesicExtraLevel G 5 x`, and `x 4` has
neighbor set `{x 3, x 5, z₄}`, then a common neighbor `c` of `v` and `x 5` lies in `D^4_4`. -/
theorem common_neighbor_dist44_of_dist33_x5 [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 6) (hdiam : G.diam = 5)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) (hℓ4 : geodesicExtraLevel G 5 x ≠ 4)
    {v c z₄ : V} (hv_33 : v ∈ distLayer G (x 1) (x 0) 3 3) (hvc : G.Adj v c)
    (hcx5 : G.Adj c (x 5)) (hNx4 : G.neighborSet (x 4) = {x 3, x 5, z₄})
    (hz40 : (G.dist z₄ (x 0) : ℤ) = 4) :
    c ∈ distLayer G (x 1) (x 0) 4 4 := by
  obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv_33
  have hbvc1 := dist_adj_bounds hndb.connected hvc (x 1)
  have hbvc0 := dist_adj_bounds hndb.connected hvc (x 0)
  have hbc51 := dist_adj_bounds hndb.connected hcx5 (x 1)
  have hbc50 := dist_adj_bounds hndb.connected hcx5 (x 0)
  have h15 : G.dist (x 5) (x 1) = 4 := hx.dist_eq_of_ge (by omega) (by omega)
  have h05 : G.dist (x 5) (x 0) = 5 := by rw [SimpleGraph.dist_comm]; exact hx.dist_endpoints
  have hd1 : G.dist c (x 1) = 3 ∨ G.dist c (x 1) = 4 := by omega
  have hd0 : G.dist c (x 0) = 4 := by omega
  rcases hd1 with h3 | h4
  · exfalso
    have h34 : c ∈ distLayer G (x 1) (x 0) 3 4 := mem_distLayer.mpr (by omega)
    have h4_eq := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 4) (by omega) (by omega)
      hℓ4.symm
    simp only [Nat.cast_ofNat, Int.reduceSub] at h4_eq
    rw [h4_eq, Set.mem_singleton_iff] at h34; subst c
    have hv_in : v ∈ G.neighborSet (x 4) := hvc.symm; rw [hNx4] at hv_in
    rcases hv_in with h | h | h
    · rw [h] at hv1; have := hx.dist_eq_of_ge (by omega : 1 ≤ 3) (by omega); omega
    · rw [h] at hv1; have := hx.dist_eq_of_ge (by omega : 1 ≤ 5) (by omega); omega
    · rw [h] at hv0; omega
  · exact mem_distLayer.mpr (by omega)

/-- If `z` is adjacent to `x 4`, in `D^4_4`, and `G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1,
x 0, u}` with `z ≠ u`, then `G.Adj z (x 5)`. -/
theorem adj_x_five_of_adj_x_four_notMem_closer45 {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 5 x) {u z : V}
    (hcl45 : G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1, x 0, u})
    (hx4z : G.Adj (x 4) z) (hz0 : (G.dist z (x 0) : ℤ) = 4) (hzu : z ≠ u) :
    G.Adj z (x 5) := by
  have hz_not45 : z ∉ G.closerSet (x 4) (x 5) := by
    rw [hcl45]; rintro (h | h | h | h | h | h)
    · exact hx4z.ne h.symm
    · rw [h] at hz0; have := hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega); omega
    · rw [h] at hz0; have := hx.dist_eq_of_ge (by omega : 0 ≤ 2) (by omega); omega
    · rw [h] at hz0; have := hx.dist_eq_of_ge (by omega : 0 ≤ 1) (by omega); omega
    · rw [h] at hz0; simp at hz0
    · exact hzu h
  have hz5_le : G.dist z (x 5) ≤ G.dist z (x 4) := by
    rw [hconn.mem_closerSet_iff] at hz_not45; omega
  have hz4 : G.dist z (x 4) = 1 := dist_eq_one_iff_adj.mpr hx4z.symm
  have hz_ne5 : z ≠ x 5 := fun h ↦ by
    rw [h] at hz0; have := hx.dist_eq_of_ge (by omega : 0 ≤ 5) (by omega); omega
  have hz5_pos : 0 < G.dist z (x 5) :=
    Nat.pos_of_ne_zero fun h ↦ hz_ne5 (hconn.dist_eq_zero_iff.mp h)
  exact dist_eq_one_iff_adj.mp (by omega)

end Helpers

section HighCases

variable {V : Type*}

/-- Refutation of the case `geodesicExtraLevel G 5 x = 5` in a cubic diameter-`5` regular NDB
graph with `γ = 6`. -/
theorem diam_five_ell_eq_five [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 5)
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 5) : False := by
  obtain ⟨w, _, _, hw_sing, _, hnx2w, _, _, _, _, _⟩ :=
    three_le_ell_setup hreg (by omega) hdiam hndb hx (by omega)
  obtain ⟨z₂, hx2z₂, _, _, hz₂_layers⟩ :=
    exists_adj_x_two_mem_21_or_22 hreg (by omega) hdiam hndb hx (by omega) hw_sing hnx2w
  have hz₂_AB : z₂ ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x := by
    rcases hz₂_layers with h21 | h22
    · exact .inr (mem_geodesicSetB.mpr (.inl ⟨hx2z₂, h21⟩))
    · exact .inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx2z₂, h22⟩)
  obtain ⟨z₃, hx3z₃, hz₃_ne2, hz₃_ne4⟩ := exists_third_neighbor hreg (x 3) (x 2) (x 4)
  have hz₃_in := lemma_2_1_iii hndb.connected (hx.adj (by omega : 0 < 5)).symm
    (hx.mem_distLayer_one_zero (by omega) (by omega)) hx3z₃
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at hz₃_in
  have hz₃_33 : z₃ ∈ distLayer G (x 1) (x 0) 3 3 := by
    rcases hz₃_in with ((((h12 | h22) | h23) | h32) | h33) | h34
    · rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega),
        Set.mem_singleton_iff] at h12
      exact absurd h12 hz₃_ne2
    · exact absurd hx3z₃ (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inr h22))
    · have h3 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h3
      rw [h3, Set.mem_singleton_iff] at h23; subst h23; exact absurd rfl hx3z₃.ne
    · exact absurd hx3z₃ (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inl h32))
    · exact h33
    · have h4 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 4) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h4
      rw [h4, Set.mem_singleton_iff] at h34; exact absurd h34 hz₃_ne4
  have hz₃_AB : z₃ ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x :=
    .inl (mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx3z₃, hz₃_33⟩)
  have hne : z₂ ≠ z₃ := by
    intro h; subst h
    rcases hz₂_layers with h21 | h22
    · exact Set.disjoint_left.mp (disjoint_distLayer (by intro h; simp at h :
        ((2 : ℤ), (1 : ℤ)) ≠ (3, 3))) h21 hz₃_33
    · exact Set.disjoint_left.mp (disjoint_distLayer (by intro h; simp at h :
        ((2 : ℤ), (2 : ℤ)) ≠ (3, 3))) h22 hz₃_33
  have hcard1 := prop_3_2_ii hndb hdiam hx (by omega)
  have hle := Set.ncard_le_ncard
    (show ({z₂, z₃} : Set V) ⊆ geodesicSetA G 5 x ∪ geodesicSetB G 5 x ∪
      (G.neighborSet (geodesicExtraVert G 5 x) ∩
        (distLayer G (x 1) (x 0) (geodesicExtraLevel G 5 x : ℤ)
            (geodesicExtraLevel G 5 x : ℤ) ∪
          distLayer G (x 1) (x 0) (geodesicExtraLevel G 5 x : ℤ)
            ((geodesicExtraLevel G 5 x : ℤ) - 1))) from by
    rintro t (rfl | rfl) <;> exact .inl (by assumption)) (Set.toFinite _)
  rw [Set.ncard_pair hne, hcard1] at hle; omega

/-- Refutation of the case `geodesicExtraLevel G 5 x = 4` in a cubic diameter-`5` regular NDB
graph with `γ = 6`. -/
theorem diam_five_ell_eq_four [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 5)
    (hndb : G.IsNicelyDistanceBalancedWith 6) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 5 x) (hℓ : geodesicExtraLevel G 5 x = 4) : False := by
  set u := geodesicExtraVert G 5 x
  obtain ⟨w, y₂, v, hw_sing, hy₂_sing, hnx2w, hny₂w, hNw, hv_mem, hNx0, hNx1⟩ :=
    three_le_ell_setup hreg (by omega) hdiam hndb hx (by omega)
  obtain ⟨z, hx2z, hz_ne1, hz_ne3, hz_layers⟩ :=
    exists_adj_x_two_mem_21_or_22 hreg (by omega) hdiam hndb hx (by omega) hw_sing hnx2w
  have hz_AB : z ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x := by
    rcases hz_layers with h21 | h22
    · exact .inr (mem_geodesicSetB.mpr (.inl ⟨hx2z, h21⟩))
    · exact .inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx2z, h22⟩)
  have hcard1 := prop_3_2_ii hndb hdiam hx (by omega)
  obtain ⟨s₀, hs₀⟩ := Set.ncard_eq_one.mp hcard1
  have hz_eq_s₀ : z = s₀ := by
    have : z ∈ ({s₀} : Set V) := hs₀ ▸ .inl hz_AB; simpa using this
  subst hz_eq_s₀
  have h_only_z : ∀ a ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x ∪
      (G.neighborSet u ∩ (distLayer G (x 1) (x 0) 4 4 ∪ distLayer G (x 1) (x 0) 4 3)),
      a = z := by
    intro a ha
    have ha' : a ∈ geodesicSetA G 5 x ∪ geodesicSetB G 5 x ∪
        (G.neighborSet (geodesicExtraVert G 5 x) ∩
          (distLayer G (x 1) (x 0) (geodesicExtraLevel G 5 x : ℤ)
              (geodesicExtraLevel G 5 x : ℤ) ∪
            distLayer G (x 1) (x 0) (geodesicExtraLevel G 5 x : ℤ)
              ((geodesicExtraLevel G 5 x : ℤ) - 1))) := by
      simpa [u, hℓ] using ha
    rw [hs₀] at ha'; simpa using ha'
  have hz_lt30 : (G.dist z (x 0) : ℤ) ≤ 2 := by
    rcases hz_layers with h | h <;> { obtain ⟨_, h0⟩ := mem_distLayer.mp h; omega }
  have hu0_eq : G.dist u (x 0) = 4 := by rw [geodesicExtraVert_dist_zero, hℓ]
  have hu1_eq : G.dist u (x 1) = 3 := by
    rw [geodesicExtraVert_dist_one hndb hdiam hx, hℓ]
  have hx3u : G.Adj (x 3) u := by
    simpa [u, hℓ] using (adj_geodesicExtraVert_pred_level hndb hdiam hx).symm
  have hx4u : G.Adj (x 4) u := by
    obtain ⟨a, hx4a, ha_ne3, ha_ne5⟩ := exists_third_neighbor hreg (x 4) (x 3) (x 5)
    have ha_in := lemma_2_1_iii hndb.connected (hx.adj (by omega : 0 < 5)).symm
      (hx.mem_distLayer_one_zero (i := 4) (by omega) (by omega)) hx4a
    simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceAdd, Set.mem_union] at ha_in
    rcases ha_in with ((((h23 | h33) | h34) | h43) | h44) | h45
    · have h3 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h3
      rw [h3, Set.mem_singleton_iff] at h23; exact absurd h23 ha_ne3
    · exact absurd hx4a (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inr h33))
    · have h4 := distLayer_geodesicExtraLevel hndb hdiam hx
      simp only [hℓ, Nat.cast_ofNat, Int.reduceSub] at h4
      rw [h4, Set.mem_insert_iff, Set.mem_singleton_iff] at h34
      rcases h34 with rfl | rfl
      · exact hx4a
      · exact absurd rfl hx4a.ne.symm
    · exact absurd hx4a (prop_3_1_i_not_adj hndb hdiam hx (by omega) (by omega) (.inl h43))
    · exfalso
      have ha_eq : a = z := h_only_z a (.inl (.inl (mem_geodesicSetA.mpr
        ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx4a, h44⟩)))
      subst ha_eq; obtain ⟨_, ha0⟩ := mem_distLayer.mp h44; omega
    · have h5 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 5) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h5
      rw [h5, Set.mem_singleton_iff] at h45; exact absurd h45 ha_ne5
  have hu_ne : ∀ {i : ℕ}, i ≤ 5 → u ≠ x i := fun hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have hux5 : ¬ G.Adj u (x 5) := fun hadj ↦
    not_adj_of_common_two_neighbors hreg (by omega) hndb hx4u.symm hx3u.symm hadj
      (geodesic_five_ne hx (by omega) (by omega) (by omega))
      (geodesic_five_ne hx (by omega) (by omega) (by omega))
      (geodesic_five_ne hx (by omega) (by omega) (by omega))
      (hx.adj (by omega : 3 < 5)) (hx.adj (by omega : 4 < 5)).symm
  have hu_cl45 : u ∈ G.closerSet (x 4) (x 5) := by
    rw [hndb.connected.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hx4u.symm]
    have hd_pos : 0 < G.dist u (x 5) :=
      Nat.pos_of_ne_zero fun h ↦ hu_ne (by omega) (hndb.connected.dist_eq_zero_iff.mp h)
    have hd_ne1 : G.dist u (x 5) ≠ 1 := fun h ↦ hux5 (dist_eq_one_iff_adj.mp h)
    omega
  have hcl45 : G.closerSet (x 4) (x 5) = {x 4, x 3, x 2, x 1, x 0, u} :=
    closerSet_four_five_eq_insert_u hndb hx hu_cl45 hu_ne
  obtain ⟨hw1, hw0⟩ := mem_distLayer.mp (hw_sing ▸ Set.mem_singleton w)
  have hw_not45 : w ∉ G.closerSet (x 4) (x 5) := by
    rw [hcl45]; rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · have := hx.dist_eq_of_ge (by omega : 0 ≤ 4) (by omega); omega
    · have := hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega); omega
    · have := hx.dist_eq_of_ge (by omega : 0 ≤ 2) (by omega); omega
    · simp at hw1
    · simp at hw0
    · omega
  have hw_dist5 : G.dist w (x 5) = 4 := by
    have := hndb.connected.dist_triangle (u := w) (v := x 1) (w := x 4)
    have h14 := hx.dist_eq (by omega : 1 ≤ 4) (by omega : 4 ≤ 5)
    have h05 := hx.dist_endpoints
    have htri := hndb.connected.dist_triangle (u := x 0) (v := w) (w := x 5)
    have h54 : G.dist w (x 5) ≤ G.dist w (x 4) := by
      rw [hndb.connected.mem_closerSet_iff] at hw_not45; omega
    rw [SimpleGraph.dist_comm (u := x 0) (v := w)] at htri; omega
  obtain ⟨q, hq, hq0, hq5⟩ := exists_isGeodesicOfLength_of_dist_eq hndb.connected hw_dist5
  have hv₁_eq : q 1 = v := by
    have hmem : q 1 ∈ G.neighborSet w := hq0 ▸ hq.adj (by omega)
    rw [hNw] at hmem
    have hq1_5 : G.dist (q 1) (x 5) = 3 := by
      simpa [hq5] using hq.dist_eq (by omega : 1 ≤ 4) (by omega)
    rcases hmem with h | h | h
    · rw [h, hx.dist_endpoints] at hq1_5; omega
    · rw [h, hx.dist_eq (by omega : 1 ≤ 5) (by omega)] at hq1_5; omega
    · exact h
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} :=
    neighborSet_eq_triple hreg (hx.adj (by omega : 2 < 5)).symm (hx.adj (by omega : 3 < 5)) hx3u
      (geodesic_five_ne hx (by omega) (by omega) (by omega))
      (hu_ne (by omega)).symm (hu_ne (by omega)).symm
  have hNx4 : G.neighborSet (x 4) = {x 3, x 5, u} :=
    neighborSet_eq_triple hreg (hx.adj (by omega : 3 < 5)).symm (hx.adj (by omega : 4 < 5)) hx4u
      (geodesic_five_ne hx (by omega) (by omega) (by omega))
      (hu_ne (by omega)).symm (hu_ne (by omega)).symm
  have hv₂_mem : q 2 ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hadj : G.Adj v (q 2) := hv₁_eq ▸ hq.adj (by omega : 1 < 4)
    have hq2_in := lemma_2_1_ii hndb.connected (hx.adj (by omega : 0 < 5)).symm hv_mem hadj
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hq2_in
    have hq2_5 : G.dist (q 2) (x 5) = 2 := by
      simpa [hq5] using hq.dist_eq (by omega : 2 ≤ 4) (by omega)
    have h05 := hx.dist_endpoints
    have htri := hndb.connected.dist_triangle (u := x 0) (v := q 2) (w := x 5)
    rw [SimpleGraph.dist_comm (u := x 0) (v := q 2)] at htri
    have hq2_ge3 : 3 ≤ G.dist (q 2) (x 0) := by omega
    rcases hq2_in with (((((h11 | h12) | h21) | h22) | h23) | h32) | h33
    · obtain ⟨_, h⟩ := mem_distLayer.mp h11; omega
    · obtain ⟨_, h⟩ := mem_distLayer.mp h12; omega
    · obtain ⟨_, h⟩ := mem_distLayer.mp h21; omega
    · obtain ⟨_, h⟩ := mem_distLayer.mp h22; omega
    · have h3 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h3
      rw [h3, Set.mem_singleton_iff] at h23
      have hv_in : v ∈ G.neighborSet (x 3) := h23 ▸ hadj.symm; rw [hNx3] at hv_in
      obtain ⟨hv1, hv0⟩ := mem_distLayer.mp hv_mem
      rcases hv_in with rfl | rfl | rfl
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 2) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 0 ≤ 4) (by omega); omega
      · omega
    · obtain ⟨_, h⟩ := mem_distLayer.mp h32; omega
    · exact h33
  have hv₃_mem : q 3 ∈ distLayer G (x 1) (x 0) 4 4 := by
    have hadj23 : G.Adj (q 2) (q 3) := hq.adj (by omega : 2 < 4)
    have hadj35 : G.Adj (q 3) (x 5) := hq5 ▸ hq.adj (by omega : 3 < 4)
    obtain ⟨hv2_1, hv2_0⟩ := mem_distLayer.mp hv₂_mem
    have hb23 := dist_adj_bounds hndb.connected hadj23 (x 1)
    have hb23_0 := dist_adj_bounds hndb.connected hadj23 (x 0)
    have hb35 := dist_adj_bounds hndb.connected hadj35 (x 1)
    have hb35_0 := dist_adj_bounds hndb.connected hadj35 (x 0)
    have h15 := hx.dist_eq_of_ge (by omega : 1 ≤ 5) (by omega)
    have h05 : G.dist (x 5) (x 0) = 5 := by rw [SimpleGraph.dist_comm]; exact hx.dist_endpoints
    have hq3_ne_u : q 3 ≠ u := fun h ↦ hux5 (h ▸ hadj35)
    have hq3_ne_x4 : q 3 ≠ x 4 := fun h ↦ by
      have hv2_in : q 2 ∈ G.neighborSet (x 4) := h ▸ hadj23.symm; rw [hNx4] at hv2_in
      rcases hv2_in with h2 | h2 | h2
      · rw [h2, hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega)] at hv2_0
        rw [h2, hx.dist_eq_of_ge (by omega : 1 ≤ 3) (by omega)] at hv2_1; omega
      · rw [h2, hx.dist_eq_of_ge (by omega : 0 ≤ 5) (by omega)] at hv2_0; omega
      · rw [h2] at hv2_0; omega
    have hd1_cases : G.dist (q 3) (x 1) = 3 ∨ G.dist (q 3) (x 1) = 4 := by omega
    have hd0_eq : G.dist (q 3) (x 0) = 4 := by omega
    rcases hd1_cases with hd1 | hd1
    · have h34 : q 3 ∈ distLayer G (x 1) (x 0) 3 4 := mem_distLayer.mpr (by omega)
      have h4 := distLayer_geodesicExtraLevel hndb hdiam hx
      simp only [hℓ, Nat.cast_ofNat, Int.reduceSub] at h4
      rw [h4, Set.mem_insert_iff, Set.mem_singleton_iff] at h34
      rcases h34 with h | h <;> first | exact absurd h hq3_ne_u | exact absurd h hq3_ne_x4
    · exact mem_distLayer.mpr (by omega)
  have hz_22 : z ∈ distLayer G (x 1) (x 0) 2 2 := by
    rcases hz_layers with h21 | h22
    · exfalso
      have hz_eq_y₂ : z = y₂ := by rw [hy₂_sing, Set.mem_singleton_iff] at h21; exact h21
      subst hz_eq_y₂
      have htri1 : G.dist z (x 4) ≤ G.dist z (x 2) + G.dist (x 2) (x 4) :=
        hndb.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hx2z.symm, hx.dist_eq (by omega) (by omega)] at htri1
      have htri2 : G.dist (x 0) (x 5) ≤ G.dist (x 0) z + G.dist z (x 5) :=
        hndb.connected.dist_triangle
      obtain ⟨hz1, hz0⟩ := mem_distLayer.mp h21
      rw [SimpleGraph.dist_comm (u := x 0) (v := z), hx.dist_endpoints] at htri2
      have hz_cl45 : z ∈ G.closerSet (x 4) (x 5) :=
        mem_closerSet_of_dist_lt hndb.connected (by omega)
      rw [hcl45] at hz_cl45
      rcases hz_cl45 with rfl | rfl | rfl | rfl | rfl | rfl
      · have := hx.dist_eq_of_ge (by omega : 0 ≤ 4) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 0 ≤ 2) (by omega); omega
      · simp at hz1
      · simp at hz0
      · omega
    · exact h22
  have hS5_card := ncard_geodesic_two_to_five_insert hx hu_ne
  have hS5_sub := geodesic_two_to_five_insert_subset_two_one hndb hdiam hx (by omega)
  have hS5_cl10 := geodesic_two_to_five_insert_subset_one_zero hndb hdiam hx
  have hz_ne_v : z ≠ v := by
    intro h; subst h
    have hv_cl : z ∈ G.closerSet (x 2) (x 1) := mem_closerSet_of_dist_lt hndb.connected (by
      rw [dist_eq_one_iff_adj.mpr hx2z.symm]; obtain ⟨hz1, _⟩ := mem_distLayer.mp hz_22; omega)
    have hq2_cl : q 2 ∈ G.closerSet (x 2) (x 1) := mem_closerSet_of_dist_lt hndb.connected (by
      have htri : G.dist (q 2) (x 2) ≤ G.dist (q 2) z + G.dist z (x 2) :=
        hndb.connected.dist_triangle
      have hadj12 : G.Adj z (q 2) := hv₁_eq ▸ hq.adj (by omega : 1 < 4)
      rw [dist_eq_one_iff_adj.mpr hadj12.symm, dist_eq_one_iff_adj.mpr hx2z.symm] at htri
      obtain ⟨hq2_1, _⟩ := mem_distLayer.mp hv₂_mem; omega)
    have hq3_cl : q 3 ∈ G.closerSet (x 2) (x 1) := mem_closerSet_of_dist_lt hndb.connected (by
      have htri1 : G.dist (q 3) (x 2) ≤ G.dist (q 3) (q 2) + G.dist (q 2) (x 2) :=
        hndb.connected.dist_triangle
      have htri2 : G.dist (q 2) (x 2) ≤ G.dist (q 2) z + G.dist z (x 2) :=
        hndb.connected.dist_triangle
      have hadj12 : G.Adj z (q 2) := hv₁_eq ▸ hq.adj (by omega : 1 < 4)
      have hadj23 : G.Adj (q 2) (q 3) := hq.adj (by omega : 2 < 4)
      rw [dist_eq_one_iff_adj.mpr hadj23.symm] at htri1
      rw [dist_eq_one_iff_adj.mpr hadj12.symm, dist_eq_one_iff_adj.mpr hx2z.symm] at htri2
      obtain ⟨hq3_1, _⟩ := mem_distLayer.mp hv₃_mem; omega)
    have hS3_eq : ({z, q 2, q 3} : Set V) ⊆ G.equidistantSet (x 1) (x 0) := by
      rintro a (rfl | rfl | rfl) <;> exact distLayer_sub_equidistantSet hndb.connected _ _ _
        (by assumption)
    have hdisj : Disjoint ({x 2, x 3, x 4, x 5, u} : Set V) {z, q 2, q 3} :=
      (G.disjoint_closerSet_equidistantSet (x 1) (x 0)).mono hS5_cl10 hS3_eq
    obtain ⟨hz1, _⟩ := mem_distLayer.mp hz_22
    obtain ⟨hq2_1, _⟩ := mem_distLayer.mp hv₂_mem
    obtain ⟨hq3_1, _⟩ := mem_distLayer.mp hv₃_mem
    have hS3_card : ({z, q 2, q 3} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
      · intro heq; rw [heq] at hq2_1; omega
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun heq ↦ by rw [heq] at hz1; omega, fun heq ↦ by rw [heq] at hz1; omega⟩
    have hU_sub : ({x 2, x 3, x 4, x 5, u} ∪ {z, q 2, q 3} : Set V) ⊆ G.closerSet (x 2) (x 1) :=
      Set.union_subset hS5_sub (by rintro a (rfl | rfl | rfl) <;> assumption)
    have hU_card : ({x 2, x 3, x 4, x 5, u} ∪ {z, q 2, q 3} : Set V).ncard = 8 := by
      rw [Set.ncard_union_eq hdisj, hS5_card, hS3_card]
    exact false_of_subset_closerSet_lt hndb (hx.adj (by omega : 1 < 5)).symm hU_sub (by omega)
  have hz_cl21 : z ∈ G.closerSet (x 2) (x 1) := mem_closerSet_of_dist_lt hndb.connected (by
    rw [dist_eq_one_iff_adj.mpr hx2z.symm]; obtain ⟨hz1, _⟩ := mem_distLayer.mp hz_22; omega)
  have hcl21 : G.closerSet (x 2) (x 1) = insert z {x 2, x 3, x 4, x 5, u} := by
    refine closerSet_eq_of_subset_ncard hndb (hx.adj (by omega : 1 < 5)).symm
      (Set.insert_subset hz_cl21 hS5_sub) ?_
    have hz_not5 : z ∉ ({x 2, x 3, x 4, x 5, u} : Set V) :=
      Set.disjoint_right.mp (G.disjoint_closerSet_equidistantSet (x 1) (x 0))
        (distLayer_sub_equidistantSet hndb.connected _ _ 2 hz_22) ∘ fun h ↦ hS5_cl10 h
    rw [Set.ncard_insert_of_notMem hz_not5, hS5_card]
  have hNx2 : G.neighborSet (x 2) = {x 1, x 3, z} :=
    neighborSet_eq_triple hreg (hx.adj (by omega : 1 < 5)).symm (hx.adj (by omega : 2 < 5)) hx2z
      (geodesic_five_ne hx (by omega) (by omega) (by omega)) hz_ne1.symm hz_ne3.symm
  have hD22 : distLayer G (x 1) (x 0) 2 2 = {v, z} := by
    ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · obtain ⟨ha1, ha0⟩ := mem_distLayer.mp ha
      obtain ⟨p, hx1p, hpa⟩ := exists_pred_dist_left hndb.connected (n := 1) (a := x 1) (b := a)
        (by rw [SimpleGraph.dist_comm]; omega)
      have hp_mem : p ∈ G.neighborSet (x 1) := hx1p; rw [hNx1] at hp_mem
      have hap : G.Adj p a := dist_eq_one_iff_adj.mp hpa
      rcases hp_mem with h | h | h
      · rw [h] at hap; have := dist_eq_one_iff_adj.mpr hap
        rw [SimpleGraph.dist_comm] at this; omega
      · rw [h] at hap; have ha_in : a ∈ G.neighborSet (x 2) := hap; rw [hNx2] at ha_in
        rcases ha_in with rfl | rfl | rfl
        · simp at ha1
        · have := hx.dist_eq_of_ge (by omega : 0 ≤ 3) (by omega); omega
        · exact .inr rfl
      · rw [h] at hap; have ha_in : a ∈ G.neighborSet w := hap; rw [hNw] at ha_in
        rcases ha_in with rfl | rfl | rfl <;> first | simp at ha0 | simp at ha1 | exact .inl rfl
    · rintro (rfl | rfl) <;> assumption
  have hzy₂ : G.Adj z y₂ := by
    obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_22
    obtain ⟨p, hp0, hpz⟩ := exists_pred_dist_right hndb.connected (n := 1) (a := z) (b := x 0)
      (by omega)
    have hp_mem : p ∈ G.neighborSet (x 0) := hp0.symm; rw [hNx0] at hp_mem
    have hzp : G.Adj z p := dist_eq_one_iff_adj.mp hpz
    rcases hp_mem with h | h | h
    · rw [h] at hzp; have := dist_eq_one_iff_adj.mpr hzp; omega
    · exfalso; rw [h] at hzp; have hz_in : z ∈ G.neighborSet w := hzp.symm; rw [hNw] at hz_in
      rcases hz_in with rfl | rfl | rfl <;> first | simp at hz0 | simp at hz1 | exact hz_ne_v rfl
    · exact h ▸ hzp
  have hzv : G.Adj z v := by
    have hx2_ne_y₂ : x 2 ≠ y₂ := fun h ↦ by
      obtain ⟨h1, _⟩ := mem_distLayer.mp (hy₂_sing ▸ Set.mem_singleton y₂)
      rw [← h] at h1; have := hx.dist_eq_of_ge (by omega : 1 ≤ 2) (by omega); omega
    obtain ⟨q₀, hzq₀, hq₀_ne_x2, hq₀_ne_y₂⟩ := exists_third_neighbor hreg z (x 2) y₂
    have hq₀_in := lemma_2_1_ii hndb.connected (hx.adj (by omega : 0 < 5)).symm hz_22 hzq₀
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hq₀_in
    have not_cl21 : ∀ {a : V}, a ∈ distLayer G (x 1) (x 0) 3 2 ∪ distLayer G (x 1) (x 0) 3 3 →
        G.Adj z a → False := by
      intro a ha hza
      have ha1 : G.dist a (x 1) = 3 := by
        rcases ha with h | h <;> { obtain ⟨h1, _⟩ := mem_distLayer.mp h; omega }
      have htri : G.dist a (x 2) ≤ G.dist a z + G.dist z (x 2) := hndb.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hza.symm, dist_eq_one_iff_adj.mpr hx2z.symm] at htri
      have ha_cl : a ∈ G.closerSet (x 2) (x 1) :=
        mem_closerSet_of_dist_lt hndb.connected (by omega)
      rw [hcl21] at ha_cl
      obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_22
      rcases ha_cl with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 2) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 3) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 0 ≤ 4) (by omega)
        rcases ha with h | h <;> { obtain ⟨_, h0⟩ := mem_distLayer.mp h; omega }
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 5) (by omega); omega
      · rcases ha with h | h <;> { obtain ⟨_, h0⟩ := mem_distLayer.mp h; omega }
    rcases hq₀_in with (((((h11 | h12) | h21) | h22) | h23) | h32) | h33
    · rw [hw_sing, Set.mem_singleton_iff] at h11; subst q₀
      have hz_in : z ∈ G.neighborSet w := hzq₀.symm; rw [hNw] at hz_in
      obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_22
      rcases hz_in with rfl | rfl | rfl
      · simp at hz0
      · simp at hz1
      · exact absurd rfl hz_ne_v
    · rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega),
        Set.mem_singleton_iff] at h12
      exact absurd h12 hq₀_ne_x2
    · rw [hy₂_sing, Set.mem_singleton_iff] at h21; exact absurd h21 hq₀_ne_y₂
    · rw [hD22, Set.mem_insert_iff, Set.mem_singleton_iff] at h22
      rcases h22 with rfl | rfl
      · exact hzq₀
      · exact absurd rfl hzq₀.ne.symm
    · have h3 := distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
        (by omega)
      simp only [Nat.cast_ofNat, Int.reduceSub] at h3
      rw [h3, Set.mem_singleton_iff] at h23; subst q₀
      have hz_in : z ∈ G.neighborSet (x 3) := hzq₀.symm; rw [hNx3] at hz_in
      obtain ⟨hz1, hz0⟩ := mem_distLayer.mp hz_22
      rcases hz_in with rfl | rfl | rfl
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 2) (by omega); omega
      · have := hx.dist_eq_of_ge (by omega : 1 ≤ 4) (by omega); omega
      · omega
    · exact absurd hzq₀ (not_cl21 (.inl h32))
    · exact absurd hzq₀ (not_cl21 (.inr h33))
  have hwv : G.Adj w v := by
    have : v ∈ G.neighborSet w := by rw [hNw]; simp
    exact this
  have hWwv : G.closerSet w v ⊆ {w, x 0, x 1} := by
    refine closerSet_subset_of_closed hndb.connected (by simp) fun s hs t ht ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with h | h | h
    · have htN : t ∈ G.neighborSet w := h ▸ ht.1; rw [hNw] at htN
      rcases htN with h' | h' | h'
      · simp [h']
      · simp [h']
      · exact absurd (Set.mem_singleton_iff.mp h' ▸ ht.2) right_notMem_closerSet
    · have htN : t ∈ G.neighborSet (x 0) := h ▸ ht.1; rw [hNx0] at htN
      rcases htN with h' | h' | h'
      · simp [h']
      · simp [h']
      · exfalso
        have htri : G.dist y₂ v ≤ G.dist y₂ z + G.dist z v := hndb.connected.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hzy₂.symm, dist_eq_one_iff_adj.mpr hzv] at htri
        obtain ⟨hy₂1, _⟩ := mem_distLayer.mp (hy₂_sing ▸ Set.mem_singleton y₂)
        have hne : y₂ ≠ w := fun heq ↦ by rw [heq] at hy₂1; omega
        have hpos : 0 < G.dist y₂ w :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (hndb.connected.dist_eq_zero_iff.mp h0)
        have hne1 : G.dist y₂ w ≠ 1 := fun h1 ↦ hny₂w (dist_eq_one_iff_adj.mp h1)
        exact notMem_closerSet_of_dist_le hndb.connected (by omega)
          (Set.mem_singleton_iff.mp h' ▸ ht.2)
    · have htN : t ∈ G.neighborSet (x 1) := h ▸ ht.1; rw [hNx1] at htN
      rcases htN with h' | h' | h'
      · simp [h']
      · exfalso
        have htri : G.dist (x 2) v ≤ G.dist (x 2) z + G.dist z v := hndb.connected.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hx2z, dist_eq_one_iff_adj.mpr hzv] at htri
        have hne : x 2 ≠ w := fun heq ↦ by
          have := hx.dist_eq_of_ge (by omega : 0 ≤ 2) (by omega); rw [heq] at this; omega
        have hpos : 0 < G.dist (x 2) w :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (hndb.connected.dist_eq_zero_iff.mp h0)
        have hne1 : G.dist (x 2) w ≠ 1 := fun h1 ↦ hnx2w (dist_eq_one_iff_adj.mp h1)
        exact notMem_closerSet_of_dist_le hndb.connected (by omega) (h' ▸ ht.2)
      · simp [Set.mem_singleton_iff.mp h']
  have hcard3 : ({w, x 0, x 1} : Set V).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  exact false_of_closerSet_subset_lt hndb hwv hWwv (by omega)

end HighCases

end Papers.arxiv_2105_10655
