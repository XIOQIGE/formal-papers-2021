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
# Impossibility of Diameter Four for Cubic NDB Graphs (`ell = 4` and `ell = 3`)

This module formalizes Propositions 5.2 and 5.3 of Section 5.1 of Blas Fernández, Štefko Miklavič,
and Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1),
under standard Lean axioms: for a finite 3-regular nicely distance-balanced graph of diameter 4
and index 5, the extra vertex level $\ell$ along any diametral geodesic of length 4 cannot equal
`4` (`prop_5_2_ell_ne_four`) or `3` (`prop_5_3_ell_ne_three`).

## Main declarations

- `Papers.arxiv_2105_10655.prop_5_2_ell_ne_four`
- `Papers.arxiv_2105_10655.prop_5_3_ell_ne_three`

## Source correspondence

- Proposition 5.2 (``): `prop_5_2_ell_ne_four`.
- Proposition 5.3 (``): `prop_5_3_ell_ne_three`.

## Formalization Notes

None. (In the proof of Proposition 5.2, the informal phrase "$u \sim z$" on line 808 refers to
$u \sim x_4$, which is the claim actually proved in that paragraph.)
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

section Helpers

variable {V : Type*}

private lemma adj_dist_le_add {G : SimpleGraph V} (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) : G.dist a c ≤ G.dist b c + 1 := by
  have h := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab] at h; omega

private lemma dist_le_two_of_adj_adj {G : SimpleGraph V} (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 := by
  have h := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at h; omega

private lemma geo_dist {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} (hx : IsGeodesicOfLength G d x)
    (i j : ℕ) (hji : j ≤ i) (hid : i ≤ d) : G.dist (x i) (x j) = i - j :=
  hx.dist_eq_of_ge hji hid

private lemma geo_ne {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} (hx : IsGeodesicOfLength G d x)
    {i j : ℕ} (hi : i ≤ d := by omega) (hj : j ≤ d := by omega) (hij : i ≠ j := by decide) :
    x i ≠ x j :=
  fun h ↦ hij ((hx.injOn hi hj).mp h)

private lemma geo_L0 {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) : x 0 ∈ distLayer G (x 1) (x 0) 1 0 :=
  distLayer_one_zero hconn (hx.adj hd).symm ▸ Set.mem_singleton (x 0)

private lemma geo_L1 {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d) {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) : x 1 ∈ distLayer G (x 1) (x 0) 0 1 :=
  distLayer_zero_one hconn (hx.adj hd).symm ▸ Set.mem_singleton (x 1)

private lemma geo4_adj {G : SimpleGraph V} {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) :
    G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧ G.Adj (x 2) (x 3) ∧ G.Adj (x 3) (x 4) :=
  ⟨hx.adj (by omega), hx.adj (by omega), hx.adj (by omega), hx.adj (by omega)⟩

private lemma geo4_layers {G : SimpleGraph V} (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) :
    x 0 ∈ distLayer G (x 1) (x 0) 1 0 ∧ x 1 ∈ distLayer G (x 1) (x 0) 0 1 ∧
    x 2 ∈ distLayer G (x 1) (x 0) 1 2 ∧ x 3 ∈ distLayer G (x 1) (x 0) 2 3 ∧
    x 4 ∈ distLayer G (x 1) (x 0) 3 4 :=
  ⟨geo_L0 hconn (by omega) hx, geo_L1 hconn (by omega) hx,
    by simpa using hx.mem_distLayer_one_zero (i := 2) (by decide) (by decide),
    by simpa using hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide),
    by simpa using hx.mem_distLayer_one_zero (i := 4) (by decide) (by decide)⟩

private lemma exists_adj_dist_sub_one {G : SimpleGraph V} (hconn : G.Connected) (a b : V)
    (hne : a ≠ b) : ∃ p : V, G.Adj a p ∧ G.dist p b + 1 = G.dist a b := by
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist a b
  cases q with
  | nil => exact absurd rfl hne
  | cons hadj q' =>
    rename_i p
    have hle := dist_le q'; have htri := hconn.dist_triangle (u := a) (v := p) (w := b)
    rw [dist_eq_one_iff_adj.mpr hadj] at htri; rw [Walk.length_cons] at hq
    exact ⟨p, hadj, by omega⟩

private lemma exists_commonNeighbor_of_dist_eq_two {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) (h2 : G.dist a b = 2) : ∃ p : V, G.Adj a p ∧ G.Adj b p := by
  obtain ⟨p, hap, hpb⟩ := exists_adj_dist_sub_one hconn a b (fun h ↦ by simp [h] at h2)
  exact ⟨p, hap, (dist_eq_one_iff_adj.mp (by omega)).symm⟩

private lemma three_le_dist_of_not_adj {G : SimpleGraph V} (hconn : G.Connected) (a b : V)
    (hne : a ≠ b) (hnot : ¬ G.Adj a b) (hno : ∀ p, G.Adj a p → ¬ G.Adj b p) :
    3 ≤ G.dist a b := by
  by_contra hlt
  have hpos : 0 < G.dist a b := Nat.pos_of_ne_zero fun h0 ↦ hne (hconn.dist_eq_zero_iff.mp h0)
  have h1 : G.dist a b ≠ 1 := fun h ↦ hnot (dist_eq_one_iff_adj.mp h)
  obtain ⟨p, hap, hbp⟩ := exists_commonNeighbor_of_dist_eq_two hconn a b (by omega)
  exact hno p hap hbp

private lemma exists_third_neighbor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) : ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ G.neighborSet v = {a, b, c} := by
  have hcard : (G.neighborSet v).ncard = 3 := G.ncard_neighborSet v ▸ hreg v
  have hsub : ({a, b} : Set V) ⊆ G.neighborSet v := by
    rintro x (rfl | rfl) <;> simpa [mem_neighborSet]
  have hsdiff : (G.neighborSet v \ {a, b}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hcard, Set.ncard_pair hab]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hsdiff
  have hcmem : c ∈ G.neighborSet v \ {a, b} := hc ▸ Set.mem_singleton c
  refine ⟨c, hcmem.1, fun h ↦ hcmem.2 (.inl h), fun h ↦ hcmem.2 (.inr h), ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxa : x = a; · exact .inl hxa
    by_cases hxb : x = b; · exact .inr (.inl hxb)
    exact .inr (.inr (Set.mem_singleton_iff.mp (hc ▸ ⟨hx, by simp [hxa, hxb]⟩)))
  · rcases h with rfl | rfl | rfl; exacts [ha, hb, hcmem.1]

private lemma neighborSet_eq_triple [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborSet v = {a, b, c} := by
  have hcard : (G.neighborSet v).ncard = 3 := G.ncard_neighborSet v ▸ hreg v
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    rintro x (rfl | rfl | rfl) <;> simpa [mem_neighborSet]
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, h3]) (Set.toFinite _)).symm

private lemma neighborSet_sdiff_eq_pair [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {a b c d : V} (hab : G.Adj a b)
    (hcd : c ≠ d) (hsub : G.neighborSet a \ {b} ⊆ {c, d}) : G.Adj a c ∧ G.Adj a d := by
  have hcard : (G.neighborSet a).ncard = 3 := G.ncard_neighborSet a ▸ hreg a
  have heq : G.neighborSet a \ {b} = {c, d} := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hab), hcard,
          Set.ncard_singleton, Set.ncard_pair hcd]) (Set.toFinite _)
  exact ⟨(heq ▸ Set.mem_insert c {d}).1, (heq ▸ Set.mem_insert_of_mem c rfl).1⟩

private lemma not_adj_of_two_commonNeighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b c₁ c₂ : V} (hab : G.Adj a b)
    (ha₁ : G.Adj a c₁) (hb₁ : G.Adj b c₁) (ha₂ : G.Adj a c₂) (hb₂ : G.Adj b c₂)
    (hne : c₁ ≠ c₂) : False := by
  have hdeg := (degree_eq_one_add_ncard_distLayer hreg hab).1
  have hsub : ({c₁, c₂} : Set V) ⊆ distLayer G a b 1 1 := by
    rintro x (rfl | rfl) <;> rw [mem_distLayer]
    exacts [⟨by exact_mod_cast dist_eq_one_iff_adj.mpr ha₁.symm,
        by exact_mod_cast dist_eq_one_iff_adj.mpr hb₁.symm⟩,
      ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr ha₂.symm,
        by exact_mod_cast dist_eq_one_iff_adj.mpr hb₂.symm⟩]
  have hle : 2 ≤ (distLayer G a b 1 1).ncard := by
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have h12_emp : distLayer G a b 1 2 = ∅ := by
    by_contra hne12; obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne12
    have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩; omega
  have h_emp : ∀ i : ℤ, (i = 2 ∨ i = 3) → distLayer G a b i (i + 1) = ∅ := fun i hi ↦ by
    by_contra hnei; obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hnei
    have hne12 := lemma_2_1_iv_left hndb.connected hab (i := i) (j := 1) ⟨w, hw⟩
      (by rcases hi with rfl | rfl <;> omega) (by omega)
    rw [show (1 + 1 : ℤ) = 2 from rfl, h12_emp] at hne12; exact hne12.ne_empty rfl
  have h23_emp := h_emp 2 (.inl rfl); have h34_emp := h_emp 3 (.inr rfl)
  simp only [Int.reduceAdd] at h23_emp h34_emp
  have hcl := ncard_closerSet_of_diam_eq_four hndb.connected hdiam hab
  rw [h12_emp, h23_emp, h34_emp, Set.ncard_empty] at hcl
  have hndb_cl := hndb.ncard_closerSet_eq hab; omega

private lemma ncard_four_eq {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]),
    Set.ncard_insert_of_notMem (by simp [*]), Set.ncard_pair hcd]

private lemma ncard_five_eq {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : ({a, b, c, d, e} : Set V).ncard = 5 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]), ncard_four_eq hbc hbd hbe hcd hce hde]

private lemma closerSet_add_one_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b)
    {S : Set V} (hS : S ⊆ G.closerSet a b) (hS5 : S.ncard = 5)
    {p : V} (hp : p ∈ G.closerSet a b) (hpS : p ∉ S) : False := by
  have hle := Set.ncard_le_ncard (Set.insert_subset hp hS) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hpS, hS5, hndb.ncard_closerSet_eq hab] at hle; omega

private lemma closerSet_add_two_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b)
    {S : Set V} (hS : S ⊆ G.closerSet a b) (hS4 : S.ncard = 4)
    {p q : V} (hp : p ∈ G.closerSet a b) (hq : q ∈ G.closerSet a b)
    (hpS : p ∉ S) (hqS : q ∉ S) (hpq : p ≠ q) : False :=
  closerSet_add_one_absurd hndb hab (Set.insert_subset hp hS)
    (by rw [Set.ncard_insert_of_notMem hpS, hS4]) hq (by simp [hqS, hpq.symm])

private lemma closerSet_six_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (h1 : v₁ ∈ G.closerSet a b) (h2 : v₂ ∈ G.closerSet a b)
    (h3 : v₃ ∈ G.closerSet a b) (h4 : v₄ ∈ G.closerSet a b) (h5 : v₅ ∈ G.closerSet a b)
    (h6 : v₆ ∈ G.closerSet a b)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆) : False :=
  closerSet_add_one_absurd hndb hab
    (by rintro v (rfl | rfl | rfl | rfl | rfl); exacts [h2, h3, h4, h5, h6])
    (ncard_five_eq h23 h24 h25 h26 h34 h35 h36 h45 h46 h56) h1 (by simp [*])

private lemma closerSet_eq_five_set [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ v₅ : V} (hmem : ∀ v ∈ ({v₁, v₂, v₃, v₄, v₅} : Set V), v ∈ G.closerSet a b)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h23 : v₂ ≠ v₃)
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅) :
    G.closerSet a b = {v₁, v₂, v₃, v₄, v₅} :=
  (Set.eq_of_subset_of_ncard_le hmem (by rw [ncard_five_eq h12 h13 h14 h15 h23 h24 h25
    h34 h35 h45, hndb.ncard_closerSet_eq hab]) (Set.toFinite _)).symm

private lemma ne_of_mem_distLayer {G : SimpleGraph V} {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : a ≠ b :=
  fun h ↦ Set.disjoint_left.mp (disjoint_distLayer hne) ha (h ▸ hb)

private lemma closerSet_w_x0_six_absurd [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x0 x1 w v a b c d : V}
    (hw0 : G.Adj x0 w) (hw_L : w ∈ distLayer G x1 x0 1 1)
    (hv_L : v ∈ distLayer G x1 x0 2 2) (hwv : G.Adj w v)
    (ha : a ∈ distLayer G x1 x0 3 3) (hb : b ∈ distLayer G x1 x0 3 3) (hab : a ≠ b)
    (hc0 : 4 ≤ G.dist c x0) (hd0 : 4 ≤ G.dist d x0) (hcd : c ≠ d)
    (haw : G.dist a w ≤ 2) (hbw : G.dist b w ≤ 2)
    (hcw : G.dist c w ≤ 3) (hdw : G.dist d w ≤ 3) : False := by
  have hwm := mem_distLayer.mp hw_L; have hvm := mem_distLayer.mp hv_L
  have ham := mem_distLayer.mp ha; have hbm := mem_distLayer.mp hb
  refine closerSet_six_absurd hndb hw0.symm (self_mem_closerSet_of_ne hw0.symm.ne)
    (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hwv.symm]; omega))
    (hconn.mem_closerSet_iff.mpr (by omega)) (hconn.mem_closerSet_iff.mpr (by omega))
    (hconn.mem_closerSet_iff.mpr (by omega)) (hconn.mem_closerSet_iff.mpr (by omega))
    (ne_of_mem_distLayer hw_L hv_L) (ne_of_mem_distLayer hw_L ha) (ne_of_mem_distLayer hw_L hb)
    (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
    (ne_of_mem_distLayer hv_L ha) (ne_of_mem_distLayer hv_L hb)
    (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega) hab
    (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
    (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega) hcd

private lemma even_ncard_distLayer_three_add_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b) :
    Even ((distLayer G a b 1 1).ncard + (distLayer G a b 2 2).ncard +
      (distLayer G a b 3 3).ncard + (distLayer G a b 4 4).ncard) := by
  have heven := even_card_of_isRegularOfDegree_odd hreg (by decide : Odd 3)
  have hsum := ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet G a b
  have heq := ncard_equidistantSet_of_diam_eq_four hndb.connected hdiam hab
  rw [hndb.ncard_closerSet_eq hab, hndb.ncard_closerSet_symm_eq hab, heq,
    Nat.card_eq_fintype_card] at hsum
  obtain ⟨m, hm⟩ := heven; rw [← hsum] at hm; exact ⟨m - 5, by omega⟩

private lemma exists_d44_of_d33_card_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b w v : V} (hab : G.Adj a b)
    (hw : distLayer G a b 1 1 = {w}) (hv : distLayer G a b 2 2 = {v})
    (h33 : (distLayer G a b 3 3).ncard = 3) : (distLayer G a b 4 4).Nonempty := by
  have heven := even_ncard_distLayer_three_add_four hreg hdiam hndb hab
  rw [hw, hv, Set.ncard_singleton, Set.ncard_singleton, h33] at heven
  have hpos : 0 < (distLayer G a b 4 4).ncard := by
    rcases Nat.even_or_odd (distLayer G a b 4 4).ncard with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      { obtain ⟨m, hm⟩ := heven; omega }
  exact (Set.ncard_pos (Set.toFinite _)).mp hpos

private lemma mem_sing_eq {a b : V} {s : Set V} (ha : a ∈ s) (hs : s = {b}) :
    a = b := by rwa [hs] at ha
private lemma mem_pair_or {a b c : V} {s : Set V} (ha : a ∈ s) (hs : s = {b, c}) :
    a = b ∨ a = c := by rwa [hs] at ha
private lemma mem_triple_or {a b c d : V} {s : Set V} (ha : a ∈ s) (hs : s = {b, c, d}) :
    a = b ∨ a = c ∨ a = d := by rwa [hs] at ha
private lemma mem_empty_false {a : V} {s : Set V} (ha : a ∈ s) (hs : s = ∅) :
    False := by rw [hs] at ha; exact ha

private lemma notMem_of_layers4 {G : SimpleGraph V} {u v a b c d p : V}
    {i j ia ja ib jb ic jc id jd : ℤ} (hp : p ∈ distLayer G u v i j)
    (ha : a ∈ distLayer G u v ia ja) (hb : b ∈ distLayer G u v ib jb)
    (hc : c ∈ distLayer G u v ic jc) (hd : d ∈ distLayer G u v id jd)
    (hne : (i, j) ≠ (ia, ja) ∧ (i, j) ≠ (ib, jb) ∧
      (i, j) ≠ (ic, jc) ∧ (i, j) ≠ (id, jd) := by decide) :
    p ∉ ({a, b, c, d} : Set V) := by
  rintro (rfl | rfl | rfl | rfl)
  exacts [ne_of_mem_distLayer hp ha hne.1 rfl, ne_of_mem_distLayer hp hb hne.2.1 rfl,
    ne_of_mem_distLayer hp hc hne.2.2.1 rfl, ne_of_mem_distLayer hp hd hne.2.2.2 rfl]

private lemma notMem_of_layers5 {G : SimpleGraph V} {u v a b c d e p : V}
    {i j ia ja ib jb ic jc id jd ie je : ℤ} (hp : p ∈ distLayer G u v i j)
    (ha : a ∈ distLayer G u v ia ja) (hb : b ∈ distLayer G u v ib jb)
    (hc : c ∈ distLayer G u v ic jc) (hd : d ∈ distLayer G u v id jd)
    (he : e ∈ distLayer G u v ie je)
    (hne : (i, j) ≠ (ia, ja) ∧ (i, j) ≠ (ib, jb) ∧ (i, j) ≠ (ic, jc) ∧
      (i, j) ≠ (id, jd) ∧ (i, j) ≠ (ie, je) := by decide) :
    p ∉ ({a, b, c, d, e} : Set V) := by
  rintro (rfl | rfl | rfl | rfl | rfl)
  exacts [ne_of_mem_distLayer hp ha hne.1 rfl, ne_of_mem_distLayer hp hb hne.2.1 rfl,
    ne_of_mem_distLayer hp hc hne.2.2.1 rfl, ne_of_mem_distLayer hp hd hne.2.2.2.1 rfl,
    ne_of_mem_distLayer hp he hne.2.2.2.2 rfl]

private lemma pred_diag_left {G : SimpleGraph V} (hconn : G.Connected) {u v a : V}
    (huv : G.Adj u v) (i j : ℤ) (hj : 0 ≤ j) (hij : j + 1 = i)
    (ha : a ∈ distLayer G u v i i) :
    ∃ p : V, G.Adj a p ∧ (p ∈ distLayer G u v j j ∨ p ∈ distLayer G u v j i) := by
  have ham := mem_distLayer.mp ha
  obtain ⟨p, hap, hp⟩ := exists_adj_dist_sub_one hconn a u
    (fun h ↦ by rw [h, SimpleGraph.dist_self] at ham; omega)
  have ht1 := adj_dist_le_add hconn hap (c := v)
  have ht2 := hconn.dist_triangle (u := p) (v := u) (w := v)
  rw [dist_eq_one_iff_adj.mpr huv] at ht2
  rcases (by omega : (G.dist p v : ℤ) = j ∨ (G.dist p v : ℤ) = i) with h1 | h2
  · exact ⟨p, hap, .inl (mem_distLayer.mpr ⟨by omega, h1⟩)⟩
  · exact ⟨p, hap, .inr (mem_distLayer.mpr ⟨by omega, h2⟩)⟩

private lemma pred_diag_right {G : SimpleGraph V} (hconn : G.Connected) {u v a : V}
    (huv : G.Adj u v) (i j : ℤ) (hj : 0 ≤ j) (hij : j + 1 = i)
    (ha : a ∈ distLayer G u v i i) :
    ∃ p : V, G.Adj a p ∧ (p ∈ distLayer G u v j j ∨ p ∈ distLayer G u v i j) := by
  rw [← distLayer_comm] at ha
  obtain ⟨p, hap, hp | hp⟩ := pred_diag_left hconn huv.symm i j hj hij ha <;>
    rw [distLayer_comm] at hp
  exacts [⟨p, hap, .inl hp⟩, ⟨p, hap, .inr hp⟩]

private lemma pred_off_diag_right {G : SimpleGraph V} (hconn : G.Connected) {u v a : V}
    (huv : G.Adj u v) (i j k : ℤ) (hk : 0 ≤ k) (hij : j + 1 = i) (hjk : k + 1 = j)
    (ha : a ∈ distLayer G u v i j) :
    ∃ p : V, G.Adj a p ∧ p ∈ distLayer G u v j k := by
  have ham := mem_distLayer.mp ha
  obtain ⟨p, hap, hp⟩ := exists_adj_dist_sub_one hconn a v
    (fun h ↦ by rw [h, SimpleGraph.dist_self] at ham; omega)
  have ht1 := adj_dist_le_add hconn hap (c := u)
  have ht2 := hconn.dist_triangle (u := p) (v := v) (w := u)
  rw [dist_eq_one_iff_adj.mpr huv.symm] at ht2
  exact ⟨p, hap, mem_distLayer.mpr ⟨by omega, by omega⟩⟩

private lemma not_adj_triple_layers {G : SimpleGraph V} {u a b c q u0 v0 : V}
    {iq jq ia ja ib jb ic jc : ℤ} (hN : G.neighborSet u = {a, b, c})
    (hq : q ∈ distLayer G u0 v0 iq jq) (ha : a ∈ distLayer G u0 v0 ia ja)
    (hb : b ∈ distLayer G u0 v0 ib jb) (hc : c ∈ distLayer G u0 v0 ic jc)
    (hne : (iq, jq) ≠ (ia, ja) ∧ (iq, jq) ≠ (ib, jb) ∧ (iq, jq) ≠ (ic, jc) := by decide) :
    ¬ G.Adj u q := fun huq ↦ by
  have hmem : q ∈ G.neighborSet u := huq; rw [hN] at hmem
  rcases hmem with rfl | rfl | rfl
  exacts [ne_of_mem_distLayer hq ha hne.1 rfl, ne_of_mem_distLayer hq hb hne.2.1 rfl,
    ne_of_mem_distLayer hq hc hne.2.2 rfl]

private lemma adj_eq_third_of_triple_layers {G : SimpleGraph V} {u a b c q u0 v0 : V}
    {iq jq ia ja ib jb : ℤ} (hN : G.neighborSet u = {a, b, c}) (huq : G.Adj u q)
    (hq : q ∈ distLayer G u0 v0 iq jq) (ha : a ∈ distLayer G u0 v0 ia ja)
    (hb : b ∈ distLayer G u0 v0 ib jb)
    (hne : (iq, jq) ≠ (ia, ja) ∧ (iq, jq) ≠ (ib, jb) := by decide) : q = c := by
  have hmem : q ∈ G.neighborSet u := huq; rw [hN] at hmem
  rcases hmem with rfl | rfl | rfl
  exacts [absurd rfl (ne_of_mem_distLayer hq ha hne.1),
    absurd rfl (ne_of_mem_distLayer hq hb hne.2), rfl]

private lemma ncard_distLayer_one_one_and_two_one_of_three_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : 3 ≤ geodesicExtraLevel G 4 x) :
    (distLayer G (x 1) (x 0) 1 1).ncard = 1 ∧ (distLayer G (x 1) (x 0) 2 1).ncard = 1 := by
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by omega)
  have hD12 := ncard_distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ
  have hdeg := degree_eq_one_add_ncard_distLayer hreg h01
  rw [distLayer_comm G (x 0) (x 1) 2 1] at hD12
  rw [distLayer_comm G (x 0) (x 1) 1 1, distLayer_comm G (x 0) (x 1) 1 2]; omega

private lemma not_adj_distLayer_one_one_two_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b w y : V} (hab : G.Adj a b)
    (hw : w ∈ distLayer G b a 1 1) (hy : y ∈ distLayer G b a 2 1) : ¬ G.Adj w y := by
  have hwm := mem_distLayer.mp hw; have hym := mem_distLayer.mp hy
  have hwb : G.Adj w b := dist_eq_one_iff_adj.mp (by omega)
  have hwa : G.Adj w a := dist_eq_one_iff_adj.mp (by omega)
  have hya : G.Adj y a := dist_eq_one_iff_adj.mp (by omega)
  exact fun hwy ↦ not_adj_of_two_commonNeighbors hreg hdiam hndb hwa hwb hab hwy hya.symm
    (fun hby ↦ by rw [← hby, SimpleGraph.dist_self] at hym; omega)

private lemma closerSet_x3_d34_eq [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    {c z : V} (hc : c ∈ distLayer G (x 1) (x 0) 3 4) (hx3c : G.Adj (x 3) c)
    (hz_cl : z ∈ G.closerSet (x 3) c) (hz3 : z ≠ x 3) (hz2 : z ≠ x 2) (hz1 : z ≠ x 1)
    (hz0 : z ≠ x 0) : G.closerSet (x 3) c = {x 3, x 2, x 1, x 0, z} := by
  have hcm := mem_distLayer.mp hc; have hconn := hndb.connected
  have hc1 : G.dist (x 1) c = 3 := by rw [G.dist_comm]; omega
  have hc0 : G.dist (x 0) c = 4 := by rw [G.dist_comm]; omega
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by omega)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by omega)
  refine closerSet_eq_five_set hndb hx3c (by
    rintro v (rfl | rfl | rfl | rfl | rfl)
    · exact self_mem_closerSet_of_ne hx3c.ne
    · rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr h23]
      have := adj_dist_le_add hconn h12 (c := c); omega
    · rw [hconn.mem_closerSet_iff, hx.dist_eq (i := 1) (j := 3) (by omega) (by omega)]; omega
    · rw [hconn.mem_closerSet_iff, SimpleGraph.dist_comm (u := x 0) (v := x 3),
        geo_dist hx 3 0 (by omega) (by omega)]; omega
    · exact hz_cl)
    (geo_ne hx) (geo_ne hx) (geo_ne hx) hz3.symm (geo_ne hx) (geo_ne hx) hz2.symm
    (geo_ne hx) hz1.symm hz0.symm

private def revGeodesic (a b c d e : V) : ℕ → V
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private lemma revGeodesic_isGeodesic {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (he : e ∈ distLayer G a b 4 3) : IsGeodesicOfLength G 4 (revGeodesic a b c d e) :=
  isGeodesicOfLength_iff.mpr ⟨fun i hi ↦ by interval_cases i <;> assumption,
    by have hm := (mem_distLayer.mp he).1; rw [SimpleGraph.dist_comm]; exact_mod_cast hm⟩

private lemma revGeodesic_extra [Finite V] {G : SimpleGraph V} {x : ℕ → V}
    {y₂ y₃ y₄ c : V} (hy : IsGeodesicOfLength G 4 (revGeodesic (x 1) (x 0) y₂ y₃ y₄))
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hdiam : G.diam = 4)
    (hc_cl : c ∈ G.closerSet (x 0) (x 1))
    (hc0 : c ≠ x 0) (hc2 : c ≠ y₂) (hc3 : c ≠ y₃) (hc4 : c ≠ y₄) :
    geodesicExtraVert G 4 (revGeodesic (x 1) (x 0) y₂ y₃ y₄) = c ∧
      geodesicExtraLevel G 4 (revGeodesic (x 1) (x 0) y₂ y₃ y₄) = G.dist c (x 1) := by
  have hnot : c ∉ revGeodesic (x 1) (x 0) y₂ y₃ y₄ '' Set.Icc 1 4 := by
    rintro ⟨i, ⟨hi1, hi4⟩, hii⟩
    interval_cases i; exacts [hc0 hii.symm, hc2 hii.symm, hc3 hii.symm, hc4 hii.symm]
  have hu := (eq_geodesicExtraVert_of_mem hndb hdiam hy hc_cl hnot).symm
  exact ⟨hu, by rw [geodesicExtraLevel_def, hu]; rfl⟩

private lemma adj_third_of_dist_v_eq_two {G : SimpleGraph V} (hconn : G.Connected)
    {x0 v c a b z : V} (hv0 : (G.dist v x0 : ℤ) = 2) (hvc2 : G.dist v c = 2)
    (hNc : G.neighborSet c = {a, b, z}) (hva : ¬ G.Adj v a) (hb0 : G.dist b x0 = 4) :
    G.Adj v z := by
  obtain ⟨p, hvp, hpc⟩ := exists_commonNeighbor_of_dist_eq_two hconn v c hvc2
  have hpN : p ∈ G.neighborSet c := hpc; rw [hNc] at hpN
  rcases hpN with rfl | rfl | rfl
  · exact absurd hvp hva
  · have := adj_dist_le_add hconn hvp.symm (c := x0); omega
  · exact hvp

private lemma not_closerSet_subset_four [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b p₁ p₂ p₃ p₄ : V} (hab : G.Adj a b)
    (hsub : G.closerSet a b ⊆ {p₁, p₂, p₃, p₄}) : False := by
  have h4 : ({p₁, p₂, p₃, p₄} : Set V).ncard ≤ 4 := (Set.ncard_insert_le _ _).trans
    (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))))
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hndb.ncard_closerSet_eq hab] at hle; omega

private lemma ell_ge_three_setup [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : 3 ≤ geodesicExtraLevel G 4 x) :
    ∃ w y₂ : V, distLayer G (x 1) (x 0) 1 1 = {w} ∧
      distLayer G (x 1) (x 0) 2 1 = {y₂} ∧ G.Adj (x 1) w ∧ G.Adj (x 0) w ∧
      G.Adj (x 0) y₂ ∧ ¬ G.Adj w y₂ ∧ distLayer G (x 1) (x 0) 1 2 = {x 2} ∧
      G.neighborSet (x 0) = {x 1, w, y₂} := by
  have hconn := hndb.connected; have h01 : G.Adj (x 0) (x 1) := hx.adj (by omega)
  have hD12 := distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ
  obtain ⟨hD11, hD21⟩ := ncard_distLayer_one_one_and_two_one_of_three_le hreg hdiam hndb hx hℓ
  obtain ⟨w, hw_s⟩ := Set.ncard_eq_one.mp hD11
  obtain ⟨y₂, hy₂_s⟩ := Set.ncard_eq_one.mp hD21
  have hwL : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_s ▸ Set.mem_singleton w
  have hy₂L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_s ▸ Set.mem_singleton y₂
  have hwm := mem_distLayer.mp hwL; have hym := mem_distLayer.mp hy₂L
  have hw1 : G.Adj (x 1) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hw0 : G.Adj (x 0) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hy₂0 : G.Adj (x 0) y₂ := (dist_eq_one_iff_adj.mp (by omega)).symm
  refine ⟨w, y₂, hw_s, hy₂_s, hw1, hw0, hy₂0,
    not_adj_distLayer_one_one_two_one hreg hdiam hndb h01 hwL hy₂L, hD12, ?_⟩
  exact neighborSet_eq_triple hreg h01 hw0 hy₂0
    (ne_of_mem_distLayer (geo_L1 hconn (by omega) hx) hwL)
    (ne_of_mem_distLayer (geo_L1 hconn (by omega) hx) hy₂L) (ne_of_mem_distLayer hwL hy₂L)

private lemma ell3_facts [Finite V] {G : SimpleGraph V} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hdiam : G.diam = 4)
    (hx : IsGeodesicOfLength G 4 x) (hℓ : geodesicExtraLevel G 4 x = 3) :
    G.Adj (geodesicExtraVert G 4 x) (x 2) ∧
    geodesicExtraVert G 4 x ∈ distLayer G (x 1) (x 0) 2 3 ∧
    distLayer G (x 1) (x 0) 2 3 = {geodesicExtraVert G 4 x, x 3} ∧
    distLayer G (x 1) (x 0) 3 4 = {x 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := adj_geodesicExtraVert_pred_level hndb hdiam hx; rw [hℓ] at h; exact h
  · have h := geodesicExtraVert_mem_distLayer hndb hdiam hx; rw [hℓ] at h; simpa using h
  · have h := distLayer_geodesicExtraLevel hndb hdiam hx; rw [hℓ] at h; simpa using h
  · simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 4)
      (by omega) (by omega) (by omega)

private lemma exists_v_d22 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hx : IsGeodesicOfLength G 4 x) {w y₂ : V}
    (hw_sing : distLayer G (x 1) (x 0) 1 1 = {w})
    (hy₂_sing : distLayer G (x 1) (x 0) 2 1 = {y₂})
    (hD12 : distLayer G (x 1) (x 0) 1 2 = {x 2}) (hw1 : G.Adj (x 1) w) (hw0 : G.Adj (x 0) w)
    (hwy₂ : ¬ G.Adj w y₂) (hwx2 : ¬ G.Adj w (x 2)) :
    ∃ v : V, G.Adj w v ∧ v ∈ distLayer G (x 1) (x 0) 2 2 ∧
      G.neighborSet w = {x 1, x 0, v} := by
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by omega)
  have hwL : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  obtain ⟨v, hwv, hvx1, hvx0, hNw⟩ :=
    exists_third_neighbor hreg hw1.symm hw0.symm (fun h ↦ G.ne_of_adj h01 h.symm)
  refine ⟨v, hwv, ?_, hNw⟩
  have hm := lemma_2_1_ii hconn h01.symm (i := 1) (w := w) hwL (hwv : v ∈ _)
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
  rcases hm with ((((((h | h) | h) | h) | h) | h) | h)
  · exact False.elim (mem_empty_false h (distLayer_zero_zero hconn h01.symm))
  · exact absurd (mem_sing_eq h (distLayer_zero_one hconn h01.symm)) hvx1
  · exact absurd (mem_sing_eq h (distLayer_one_zero hconn h01.symm)) hvx0
  · exact absurd (mem_sing_eq h hw_sing) hwv.ne.symm
  · exact absurd (mem_sing_eq h hD12 ▸ hwv) hwx2
  · exact absurd (mem_sing_eq h hy₂_sing ▸ hwv) hwy₂
  · exact h

private lemma prop_3_2_ii_eq_of_mem_A [Finite V] {G : SimpleGraph V} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hdiam : G.diam = 4)
    (hx : IsGeodesicOfLength G 4 x) (hℓ : 3 ≤ geodesicExtraLevel G 4 x)
    {z : V} (hzA : z ∈ geodesicSetA G 4 x) :
    (∀ v ∈ geodesicSetA G 4 x ∪ geodesicSetB G 4 x, v = z) ∧
    (∀ v ∈ G.neighborSet (geodesicExtraVert G 4 x) ∩
      (distLayer G (x 1) (x 0) (geodesicExtraLevel G 4 x : ℤ) (geodesicExtraLevel G 4 x : ℤ) ∪
        distLayer G (x 1) (x 0) (geodesicExtraLevel G 4 x : ℤ)
          ((geodesicExtraLevel G 4 x : ℤ) - 1)), v = z) := by
  have hsing : geodesicSetA G 4 x ∪ geodesicSetB G 4 x ∪
      (G.neighborSet (geodesicExtraVert G 4 x) ∩
        (distLayer G (x 1) (x 0) (geodesicExtraLevel G 4 x : ℤ) (geodesicExtraLevel G 4 x : ℤ) ∪
          distLayer G (x 1) (x 0) (geodesicExtraLevel G 4 x : ℤ)
            ((geodesicExtraLevel G 4 x : ℤ) - 1))) = {z} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (Or.inl (Or.inl hzA)))
      (by rw [prop_3_2_ii hndb hdiam hx hℓ, Set.ncard_singleton]) (Set.toFinite _)).symm
  exact ⟨fun v hv ↦ Set.mem_singleton_iff.mp (hsing ▸ (.inl hv)),
    fun v hv ↦ Set.mem_singleton_iff.mp (hsing ▸ (.inr hv))⟩

private lemma mem_closerSet_of_adj_not_adj {G : SimpleGraph V} (hconn : G.Connected)
    {a b c : V} (hba : G.Adj b a) (hac_ne : a ≠ c) (hac : ¬ G.Adj a c) :
    a ∈ G.closerSet b c := by
  rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hba.symm]
  have h1 : G.dist a c ≠ 0 := fun h ↦ hac_ne (hconn.dist_eq_zero_iff.mp h)
  have h2 : G.dist a c ≠ 1 := fun h ↦ hac (dist_eq_one_iff_adj.mp h)
  omega

private lemma dist_w_eq_three_of_notMem_closerSet {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) {w c : V}
    (hw1 : (G.dist w (x 1) : ℤ) = 1) (hw0 : (G.dist w (x 0) : ℤ) = 1) (hc0 : G.dist c (x 0) = 4)
    (hw_not : w ∉ G.closerSet (x 3) c) : G.dist w c = 3 := by
  rw [hconn.mem_closerSet_iff] at hw_not
  have hw3 : G.dist w (x 3) ≤ 3 := by
    calc G.dist w (x 3) ≤ G.dist w (x 1) + G.dist (x 1) (x 3) := hconn.dist_triangle
      _ = 1 + 2 := by rw [hx.dist_eq (by omega) (by omega)]; omega
  have ht := hconn.dist_triangle (u := c) (v := w) (w := x 0)
  rw [SimpleGraph.dist_comm (u := c) (v := w)] at ht; omega

private lemma dist_v_eq_two_of_w {G : SimpleGraph V} (hconn : G.Connected) {x0 x1 w v c : V}
    (hNw : G.neighborSet w = {x1, x0, v}) (hwc : w ≠ c) (hw3 : G.dist w c = 3)
    (h1c : G.dist x1 c = 3) (h0c : G.dist x0 c = 4) : G.dist v c = 2 := by
  obtain ⟨q, hwq, hqc⟩ := exists_adj_dist_sub_one hconn w c hwc
  have hqN : q ∈ G.neighborSet w := hwq; rw [hNw] at hqN
  rcases hqN with rfl | rfl | rfl <;> omega

private lemma ell3_common_d33_v_x4 {G : SimpleGraph V} (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) {w v : V}
    (hw_layer : w ∈ distLayer G (x 1) (x 0) 1 1)
    (hv_layer : v ∈ distLayer G (x 1) (x 0) 2 2)
    (hNw : G.neighborSet w = {x 1, x 0, v})
    (hD23 : distLayer G (x 1) (x 0) 2 3 = {geodesicExtraVert G 4 x, x 3})
    (hw_not : w ∉ G.closerSet (x 3) (x 4)) (hv_nx3 : ¬ G.Adj v (x 3))
    (h_u : ¬ G.Adj (geodesicExtraVert G 4 x) (x 4) ∨ ¬ G.Adj v (geodesicExtraVert G 4 x)) :
    G.dist w (x 4) = 3 ∧
      ∃ c ∈ distLayer G (x 1) (x 0) 3 3, G.Adj v c ∧ G.Adj (x 4) c := by
  have hwm := mem_distLayer.mp hw_layer; have hvm := mem_distLayer.mp hv_layer
  have hwx4_3 : G.dist w (x 4) = 3 := dist_w_eq_three_of_notMem_closerSet hconn hx hwm.1 hwm.2
    (geo_dist hx 4 0 (by omega) (by omega)) hw_not
  have h41 : G.dist (x 1) (x 4) = 3 := hx.dist_eq (by omega) (by omega)
  have h40 : G.dist (x 0) (x 4) = 4 := hx.dist_eq (by omega) (by omega)
  have hvx4_2 := dist_v_eq_two_of_w hconn hNw (fun h ↦ by rw [← h, G.dist_comm] at h41; omega)
    hwx4_3 h41 h40
  obtain ⟨c, hvc, hx4c⟩ := exists_commonNeighbor_of_dist_eq_two hconn v (x 4) hvx4_2
  have hc0 : (G.dist c (x 0) : ℤ) = 3 := by
    have := adj_dist_le_add hconn hvc.symm (c := x 0)
    have := adj_dist_le_add hconn hx4c.symm (c := x 0)
    have ht1 := hconn.dist_triangle (u := x 4) (v := c) (w := x 0)
    rw [dist_eq_one_iff_adj.mpr hx4c, SimpleGraph.dist_comm (u := x 4) (v := x 0)] at ht1
    have ht2 := hconn.dist_triangle (u := c) (v := v) (w := x 0)
    rw [dist_eq_one_iff_adj.mpr hvc.symm] at ht2; omega
  have hc33 : c ∈ distLayer G (x 1) (x 0) 3 3 := by
    have := adj_dist_le_add hconn hvc.symm (c := x 1)
    have ht := hconn.dist_triangle (u := x 4) (v := c) (w := x 1)
    rw [dist_eq_one_iff_adj.mpr hx4c, SimpleGraph.dist_comm (u := x 4) (v := x 1)] at ht
    by_contra hnot; rw [mem_distLayer] at hnot
    have hc23 : c ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
    rcases mem_pair_or hc23 hD23 with rfl | rfl
    · rcases h_u with hu4 | hvu; exacts [hu4 hx4c.symm, hvu hvc]
    · exact hv_nx3 hvc
  exact ⟨hwx4_3, c, hc33, hvc, hx4c⟩

private lemma ell3_z_not_adj_x4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) {x : ℕ → V} {u z : V}
    (h01 : G.Adj (x 0) (x 1)) (hx3z : G.Adj (x 3) z) (huz : G.Adj u z) (hu_ne3 : u ≠ x 3)
    (hx3_L : x 3 ∈ distLayer G (x 1) (x 0) 2 3) (hu_layer : u ∈ distLayer G (x 1) (x 0) 2 3)
    (hx4_L : x 4 ∈ distLayer G (x 1) (x 0) 3 4) (hz33 : z ∈ distLayer G (x 1) (x 0) 3 3) :
    ∃ pz : V, G.Adj z pz ∧
      (pz ∈ distLayer G (x 1) (x 0) 2 2 ∨ pz ∈ distLayer G (x 1) (x 0) 3 2) ∧
      G.neighborSet z = {x 3, u, pz} ∧ ¬ G.Adj z (x 4) := by
  obtain ⟨pz, hzpz, hpz_L⟩ := pred_diag_right hconn h01.symm 3 2 (by decide) rfl hz33
  have hpz0 : (G.dist pz (x 0) : ℤ) = 2 := by
    rcases hpz_L with h' | h' <;> exact (mem_distLayer.mp h').2
  have hNz : G.neighborSet z = {x 3, u, pz} :=
    neighborSet_eq_triple hreg hx3z.symm huz.symm hzpz hu_ne3.symm
      (fun h ↦ by rw [← h] at hpz0; have := (mem_distLayer.mp hx3_L).2; omega)
      (fun h ↦ by rw [← h] at hpz0; have := (mem_distLayer.mp hu_layer).2; omega)
  have hzx4 : ¬ G.Adj z (x 4) := by
    rcases hpz_L with hpz | hpz <;> exact not_adj_triple_layers hNz hx4_L hx3_L hu_layer hpz
  exact ⟨pz, hzpz, hpz_L, hNz, hzx4⟩

private lemma closerSet_two_one_four_sub [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hdiam : G.diam = 4) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) (hℓ : 3 ≤ geodesicExtraLevel G 4 x) :
    ({x 2, x 3, x 4, geodesicExtraVert G 4 x} : Set V) ⊆ G.closerSet (x 2) (x 1) ∧
    ({x 2, x 3, x 4, geodesicExtraVert G 4 x} : Set V).ncard = 4 := by
  have hu_ne : ∀ i ≤ 4, geodesicExtraVert G 4 x ≠ x i :=
    fun i hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  refine ⟨?_, ncard_four_eq (geo_ne hx) (geo_ne hx) (hu_ne 2 (by omega)).symm
    (geo_ne hx) (hu_ne 3 (by omega)).symm (hu_ne 4 le_rfl).symm⟩
  rintro a (rfl | rfl | rfl | rfl)
  exacts [hx.mem_closerSet_two_one (by omega) (by omega),
    hx.mem_closerSet_two_one (by omega) (by omega),
    hx.mem_closerSet_two_one (by omega) (by omega),
    geodesicExtraVert_mem_closerSet_two_one_of_three_le hndb hdiam hx hℓ]

private lemma closerSet_two_one_six_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hdiam : G.diam = 4) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) (hℓ : 3 ≤ geodesicExtraLevel G 4 x)
    {a b : V} (ha : a ∈ G.closerSet (x 2) (x 1)) (hb : b ∈ G.closerSet (x 2) (x 1))
    (ha4 : a ∉ ({x 2, x 3, x 4, geodesicExtraVert G 4 x} : Set V))
    (hb4 : b ∉ ({x 2, x 3, x 4, geodesicExtraVert G 4 x} : Set V)) (hab : a ≠ b) : False := by
  obtain ⟨hsub, hcard⟩ := closerSet_two_one_four_sub hndb hdiam hx hℓ
  exact closerSet_add_two_absurd hndb (hx.adj (by omega)).symm hsub hcard ha hb ha4 hb4 hab

end Helpers

/-- **Proposition 5.2** (``): In a finite `3`-regular nicely distance-balanced
graph of diameter `4` and index `5`, no diametral geodesic `x` of length `4` has extra level
`geodesicExtraLevel G 4 x = 4`. -/
theorem prop_5_2_ell_ne_four {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x) :
    geodesicExtraLevel G 4 x ≠ 4 := by
  intro hℓ
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected
  have hu_L : u ∈ distLayer G (x 1) (x 0) 3 4 := by
    simpa [hℓ] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hum := mem_distLayer.mp hu_L
  have hu0 : G.dist (x 0) u = 4 := by rw [G.dist_comm]; omega
  have hu1 : G.dist (x 1) u = 3 := by rw [G.dist_comm]; omega
  have hu3 : G.Adj u (x 3) := by simpa [hℓ] using adj_geodesicExtraVert_pred_level hndb hdiam hx
  have hu_ne : ∀ i ≤ 4, u ≠ x i := fun i hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  obtain ⟨h01, h12, h23, h34⟩ := geo4_adj hx
  obtain ⟨hx0_L, hx1_L, hx2_L, hx3_L, hx4_L⟩ := geo4_layers hconn hx
  have hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3)
      (by omega) (by omega) (by omega)
  have hD34 : distLayer G (x 1) (x 0) 3 4 = {u, x 4} := by
    simpa [hℓ] using distLayer_geodesicExtraLevel hndb hdiam hx
  obtain ⟨w, y₂, hw_sing, hy₂_sing, hw1, hw0, hy₂0, hwy₂, hD12, -⟩ :=
    ell_ge_three_setup hreg hdiam hndb hx (by omega)
  have hw_L : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  have hy₂_L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_sing ▸ Set.mem_singleton y₂
  have hw_m := mem_distLayer.mp hw_L
  obtain ⟨z, hz2, hzx1, hzx3, hNx2⟩ := exists_third_neighbor hreg h12.symm h23 (geo_ne hx)
  have hzw : z ≠ w := fun h ↦ not_adj_of_two_commonNeighbors hreg hdiam hndb hw1 h01.symm
    hw0.symm h12 (h ▸ hz2).symm (geo_ne hx)
  have hz_layers : z ∈ distLayer G (x 1) (x 0) 2 1 ∪ distLayer G (x 1) (x 0) 2 2 := by
    have hm :=
      lemma_2_1_iii hconn h01.symm (i := 2) (w := x 2) (by simpa using hx2_L) (hz2 : z ∈ _)
    simp only [Set.mem_union, Int.reduceSub, Int.reduceAdd] at hm
    rcases hm with (((((hz01 | hz11) | hz12) | hz21) | hz22) | hz23)
    · exact absurd (mem_sing_eq hz01 (distLayer_zero_one hconn h01.symm)) hzx1
    · exact absurd (mem_sing_eq hz11 hw_sing) hzw
    · exact absurd (mem_sing_eq hz12 hD12) hz2.ne.symm
    · exact .inl hz21
    · exact .inr hz22
    · exact absurd (mem_sing_eq hz23 hD23) hzx3
  have hz22 : z ∈ distLayer G (x 1) (x 0) 2 2 := by
    rcases hz_layers with hzy2 | hz22
    · rw [hy₂_sing, Set.mem_singleton_iff] at hzy2
      have hD32_sub : distLayer G (x 1) (x 0) 3 2 ⊆ G.closerSet (x 2) (x 1) := fun t ht ↦ by
        obtain ⟨a, hta, ha21⟩ := pred_off_diag_right hconn h01.symm 3 2 1 (by omega) rfl rfl ht
        have htm := mem_distLayer.mp ht; rw [hconn.mem_closerSet_iff]
        have := dist_le_two_of_adj_adj hconn hta (mem_sing_eq ha21 hy₂_sing ▸ hzy2 ▸ hz2.symm)
        omega
      have hD43_sub : distLayer G (x 1) (x 0) 4 3 ⊆ G.closerSet (x 2) (x 1) := fun t ht ↦ by
        obtain ⟨b, htb, hb32⟩ := pred_off_diag_right hconn h01.symm 4 3 2 (by omega) rfl rfl ht
        have hb_cl := hD32_sub hb32; have hbm := mem_distLayer.mp hb32
        have htm := mem_distLayer.mp ht; rw [hconn.mem_closerSet_iff] at hb_cl ⊢
        have := adj_dist_le_add hconn htb (c := x 2); omega
      have hD3243_card :
          (distLayer G (x 1) (x 0) 3 2 ∪ distLayer G (x 1) (x 0) 4 3).ncard = 3 := by
        rw [Set.ncard_union_eq (disjoint_distLayer (by decide))]
        have hcl01 := ncard_closerSet_symm_of_diam_eq_four hconn hdiam h01.symm
        rw [hndb.ncard_closerSet_symm_eq h01.symm, hy₂_sing, Set.ncard_singleton] at hcl01; omega
      obtain ⟨hsub4, hcard4⟩ := closerSet_two_one_four_sub hndb hdiam hx (by omega)
      have hy₂_cl : y₂ ∈ G.closerSet (x 2) (x 1) := by
        rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr (hzy2 ▸ hz2).symm]
        have := (mem_distLayer.mp hy₂_L).1; omega
      have hy₂_not : y₂ ∉ ({x 2, x 3, x 4, u} : Set V) :=
        notMem_of_layers4 hy₂_L hx2_L hx3_L hx4_L hu_L
      have hdisj : Disjoint (distLayer G (x 1) (x 0) 3 2 ∪ distLayer G (x 1) (x 0) 4 3)
          (insert y₂ {x 2, x 3, x 4, u}) := by
        rw [Set.disjoint_left]; rintro a (ha | ha) (rfl | rfl | rfl | rfl | rfl) <;>
          exact absurd rfl (ne_of_mem_distLayer ha
            (by first | exact hy₂_L | exact hx2_L | exact hx3_L | exact hx4_L | exact hu_L))
      have hle := Set.ncard_le_ncard (Set.union_subset (Set.union_subset hD32_sub hD43_sub)
        (Set.insert_subset hy₂_cl hsub4)) (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj, hD3243_card, Set.ncard_insert_of_notMem hy₂_not, hcard4,
        hndb.ncard_closerSet_eq h12.symm] at hle; omega
    · exact hz22
  have hzm := mem_distLayer.mp hz22
  have hux4 : G.Adj u (x 4) := by
    by_contra hnot
    have hx4_cl3u :=
      mem_closerSet_of_adj_not_adj hconn h34 (hu_ne 4 le_rfl).symm (fun h ↦ hnot h.symm)
    have hW3u := closerSet_x3_d34_eq hndb hx hu_L hu3.symm hx4_cl3u
      (geo_ne hx) (geo_ne hx) (geo_ne hx) (geo_ne hx)
    have hzu2 : G.dist z u = 2 := by
      have ht := hconn.dist_triangle (u := x 0) (v := z) (w := u)
      rw [G.dist_comm (u := x 0) (v := z)] at ht
      by_contra hne2
      have hz_cl3u : z ∈ G.closerSet (x 3) u := by
        rw [hconn.mem_closerSet_iff]; have := dist_le_two_of_adj_adj hconn hz2.symm h23; omega
      rw [hW3u] at hz_cl3u
      exact absurd hz_cl3u (notMem_of_layers5 hz22 hx3_L hx2_L hx1_L hx0_L hx4_L)
    obtain ⟨z₁, hzz₁, huz₁⟩ := exists_commonNeighbor_of_dist_eq_two hconn z u hzu2
    have hz₁0 : (G.dist z₁ (x 0) : ℤ) = 3 := by
      have := adj_dist_le_add hconn hzz₁.symm (c := x 0)
      have := adj_dist_le_add hconn huz₁ (c := x 0); omega
    have hz₁33 : z₁ ∈ distLayer G (x 1) (x 0) 3 3 := by
      have := adj_dist_le_add hconn huz₁ (c := x 1)
      have := adj_dist_le_add hconn hzz₁.symm (c := x 1)
      by_contra hne3; rw [mem_distLayer] at hne3
      have hz₁23 : z₁ ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
      rw [mem_sing_eq hz₁23 hD23] at hzz₁
      exact prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hz22) hzz₁.symm
    have hz₁1 := (mem_distLayer.mp hz₁33).1
    exact closerSet_two_one_six_absurd hndb hdiam hx (by omega)
      (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hz2.symm]; omega))
      (hconn.mem_closerSet_iff.mpr
        (by have := dist_le_two_of_adj_adj hconn hzz₁.symm hz2.symm; omega))
      (notMem_of_layers4 hz22 hx2_L hx3_L hx4_L hu_L)
      (notMem_of_layers4 hz₁33 hx2_L hx3_L hx4_L hu_L) (ne_of_mem_distLayer hz22 hz₁33)
  have hz_in_A : z ∈ geodesicSetA G 4 x :=
    mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz2, hz22⟩
  obtain ⟨h_eq_z_AB, h_eq_z_u⟩ := prop_3_2_ii_eq_of_mem_A hndb hdiam hx (by omega) hz_in_A
  have h_not_u4 : ∀ v ∈ G.neighborSet u ∩ (distLayer G (x 1) (x 0) 4 4 ∪
      distLayer G (x 1) (x 0) 4 3), False := fun v hv ↦ by
    have hvz : v = z :=
      h_eq_z_u v (by rw [show geodesicExtraVert G 4 x = u from rfl, hℓ]; simpa using hv)
    rw [hvz] at hv; rcases hv.2 with hv4 | hv4 <;> { have := mem_distLayer.mp hv4; omega }
  obtain ⟨z₁, huz₁, hz₁x3, hz₁x4, hNu⟩ := exists_third_neighbor hreg hu3 hux4 (geo_ne hx)
  have hz₁33 : z₁ ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hm :=
      lemma_2_1_iii hconn h01.symm (i := 4) (w := u) (by simpa using hu_L) (huz₁ : z₁ ∈ _)
    simp only [Set.mem_union, Int.reduceSub, Int.reduceAdd] at hm
    rcases hm with (((((hm23 | hm33) | hm34) | hm43) | hm44) | hm45)
    · exact absurd (mem_sing_eq hm23 hD23) hz₁x3
    · exact hm33
    · rcases mem_pair_or hm34 hD34 with rfl | rfl
      exacts [absurd rfl (G.ne_of_adj huz₁).symm, absurd rfl hz₁x4]
    · exact absurd ⟨huz₁, .inr hm43⟩ (h_not_u4 z₁)
    · exact absurd ⟨huz₁, .inl hm44⟩ (h_not_u4 z₁)
    · exact False.elim (mem_empty_false hm45
        (distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)))
  obtain ⟨z₂, hx4z₂, hz₂x3, hz₂u, hNx4⟩ :=
    exists_third_neighbor hreg h34.symm hux4.symm (hu_ne 3 (by omega)).symm
  have hz₂33 : z₂ ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hm :=
      lemma_2_1_iii hconn h01.symm (i := 4) (w := x 4) (by simpa using hx4_L) (hx4z₂ : z₂ ∈ _)
    simp only [Set.mem_union, Int.reduceSub, Int.reduceAdd] at hm
    rcases hm with (((((hm23 | hm33) | hm34) | hm43) | hm44) | hm45)
    · exact absurd (mem_sing_eq hm23 hD23) hz₂x3
    · exact hm33
    · rcases mem_pair_or hm34 hD34 with rfl | rfl
      exacts [absurd rfl hz₂u, absurd rfl (G.ne_of_adj hx4z₂).symm]
    · have := h_eq_z_AB z₂ (.inr (mem_geodesicSetB.mpr (.inr ⟨hx4z₂, by simpa using hm43⟩)))
      rw [this] at hm43; have := mem_distLayer.mp hm43; omega
    · have := h_eq_z_AB z₂ (.inl (mem_geodesicSetA.mpr
        ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx4z₂, by simpa using hm44⟩))
      rw [this] at hm44; have := mem_distLayer.mp hm44; omega
    · exact False.elim (mem_empty_false hm45
        (distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)))
  have hz₁z₂ : z₁ ≠ z₂ := fun heq ↦ not_adj_of_two_commonNeighbors hreg hdiam hndb hux4 hu3
    h34.symm (heq ▸ huz₁) hx4z₂ (ne_of_mem_distLayer hx3_L hz₂33)
  have hz_no_D33 : ∀ a ∈ distLayer G (x 1) (x 0) 3 3, ¬ G.Adj z a := fun a ha hza ↦ by
    have ham := mem_distLayer.mp ha
    exact closerSet_two_one_six_absurd hndb hdiam hx (by omega)
      (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hz2.symm]; omega))
      (hconn.mem_closerSet_iff.mpr
        (by have := dist_le_two_of_adj_adj hconn hza.symm hz2.symm; omega))
      (notMem_of_layers4 hz22 hx2_L hx3_L hx4_L hu_L)
      (notMem_of_layers4 ha hx2_L hx3_L hx4_L hu_L) hza.ne
  have hzx3' := prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hz22)
  have hzu' : ¬ G.Adj u z := fun huz ↦ by have := adj_dist_le_add hconn huz (c := x 0); omega
  have hzx4' : ¬ G.Adj (x 4) z := fun hx4z ↦ by
    have := adj_dist_le_add hconn hx4z (c := x 0)
    have := geo_dist hx 4 0 (by omega) (by omega); omega
  have hz_dist_u : 3 ≤ G.dist z u :=
    three_le_dist_of_not_adj hconn z u (ne_of_mem_distLayer hz22 hu_L) (fun h ↦ hzu' h.symm)
      fun p hzp hup ↦ by
        have hpN : p ∈ G.neighborSet u := hup; rw [hNu] at hpN
        rcases hpN with rfl | rfl | hpz1
        exacts [hzx3' hzp.symm, hzx4' hzp.symm, hz_no_D33 z₁ hz₁33 (hpz1 ▸ hzp)]
  have hz_dist_x4 : 3 ≤ G.dist z (x 4) :=
    three_le_dist_of_not_adj hconn z (x 4) (ne_of_mem_distLayer hz22 hx4_L) (fun h ↦ hzx4' h.symm)
      fun p hzp hp4 ↦ by
        have hpN : p ∈ G.neighborSet (x 4) := hp4; rw [hNx4] at hpN
        rcases hpN with rfl | rfl | hpz2
        exacts [hzx3' hzp.symm, hzu' hzp.symm, hz_no_D33 z₂ hz₂33 (hpz2 ▸ hzp)]
  have hz_dist_x3 := dist_le_two_of_adj_adj hconn hz2.symm h23
  have hz_cl34 : z ∈ G.closerSet (x 3) (x 4) := by rw [hconn.mem_closerSet_iff]; omega
  have hz_cl3u : z ∈ G.closerSet (x 3) u := by rw [hconn.mem_closerSet_iff]; omega
  have hW34 := closerSet_x3_d34_eq hndb hx hx4_L h34 hz_cl34 (ne_of_mem_distLayer hz22 hx3_L)
    (ne_of_mem_distLayer hz22 hx2_L) (ne_of_mem_distLayer hz22 hx1_L)
    (ne_of_mem_distLayer hz22 hx0_L)
  have hW3u := closerSet_x3_d34_eq hndb hx hu_L hu3.symm hz_cl3u (ne_of_mem_distLayer hz22 hx3_L)
    (ne_of_mem_distLayer hz22 hx2_L) (ne_of_mem_distLayer hz22 hx1_L)
    (ne_of_mem_distLayer hz22 hx0_L)
  have hw_not_W := notMem_of_layers5 hw_L hx3_L hx2_L hx1_L hx0_L hz22
  have hwu3 := dist_w_eq_three_of_notMem_closerSet hconn hx hw_m.1 hw_m.2
    (by rw [G.dist_comm]; exact hu0) (hW3u ▸ hw_not_W)
  have hwx4_3 := dist_w_eq_three_of_notMem_closerSet hconn hx hw_m.1 hw_m.2
    (geo_dist hx 4 0 (by omega) (by omega)) (hW34 ▸ hw_not_W)
  obtain ⟨v, hwv, hv22, hNw⟩ := exists_v_d22 hreg hconn hx hw_sing hy₂_sing hD12 hw1 hw0 hwy₂
    (fun h ↦ absurd h.symm (not_adj_triple_layers hNx2 hw_L hx1_L hx3_L hz22))
  have hvm := mem_distLayer.mp hv22
  have hvu2 := dist_v_eq_two_of_w hconn hNw (ne_of_mem_distLayer hw_L hu_L) hwu3 hu1 hu0
  have hvx4_2 := dist_v_eq_two_of_w hconn hNw (ne_of_mem_distLayer hw_L hx4_L) hwx4_3
    (hx.dist_eq (by omega) (by omega)) (hx.dist_eq (by omega) (by omega))
  have hvnx3 := prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hv22)
  have hvz₁ := adj_third_of_dist_v_eq_two hconn hvm.2 hvu2 hNu
    (fun h ↦ hvnx3 h.symm) (geo_dist hx 4 0 (by omega) (by omega))
  have hvz₂ := adj_third_of_dist_v_eq_two hconn hvm.2 hvx4_2 hNx4
    (fun h ↦ hvnx3 h.symm) (by rw [G.dist_comm]; exact hu0)
  exact closerSet_w_x0_six_absurd hconn hndb hw0 hw_L hv22 hwv hz₁33 hz₂33 hz₁z₂
    (by omega) (by have := geo_dist hx 4 0 (by omega) (by omega); omega) (hu_ne 4 le_rfl)
    (dist_le_two_of_adj_adj hconn hvz₁.symm hwv.symm)
    (dist_le_two_of_adj_adj hconn hvz₂.symm hwv.symm)
    (by rw [G.dist_comm (u := u) (v := w)]; exact hwu3.le)
    (by rw [G.dist_comm (u := x 4) (v := w)]; exact hwx4_3.le)

private lemma ell3_third_neighbor_x3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 3) :
    G.Adj (x 3) (geodesicExtraVert G 4 x) ∨
      ∃ z ∈ distLayer G (x 1) (x 0) 3 3, G.Adj (x 3) z := by
  have hconn := hndb.connected; obtain ⟨h01, _, h23, h34⟩ := geo4_adj hx
  obtain ⟨z, hz3, hzx2, hzx4, _⟩ := exists_third_neighbor hreg h23.symm h34 (geo_ne hx)
  have hD12 := distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega)
  obtain ⟨-, -, hD23, hD34⟩ := ell3_facts hndb hdiam hx hℓ
  have hx3_l' := hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide)
  have hm := lemma_2_1_iii hconn h01.symm (i := 3) (w := x 3) hx3_l' (hz3 : z ∈ _)
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
  rcases hm with (((((hm12 | hm22) | hm23) | hm32) | hm33) | hm34)
  · exact absurd (mem_sing_eq hm12 hD12) hzx2
  · exact absurd hz3 (prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hm22))
  · rcases mem_pair_or hm23 hD23 with rfl | rfl
    exacts [.inl hz3, absurd rfl hz3.ne.symm]
  · exact absurd hz3 (prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inl hm32))
  · exact .inr ⟨z, hm33, hz3⟩
  · exact absurd (mem_sing_eq hm34 hD34) hzx4

private lemma ell3_not_adj_extra_x4_of_adj_x3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 3)
    (hx3u : G.Adj (x 3) (geodesicExtraVert G 4 x)) :
    ¬ G.Adj (geodesicExtraVert G 4 x) (x 4) := by
  set u := geodesicExtraVert G 4 x; intro hux4; have hconn := hndb.connected
  obtain ⟨hu2, -, -, -⟩ := ell3_facts hndb hdiam hx hℓ
  obtain ⟨_, _, h23, h34⟩ := geo4_adj hx
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} :=
    neighborSet_eq_triple hreg h23.symm h34 hx3u (geo_ne hx)
      (geodesicExtraVert_ne_x hndb hdiam hx (by omega)).symm
      (geodesicExtraVert_ne_x hndb hdiam hx (by omega)).symm
  have hdisj : G.neighborSet (x 3) ∩ G.closerSet (x 3) u = ∅ := by
    ext a; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hcl; rw [hNx3] at ha; rw [hconn.mem_closerSet_iff] at hcl
    rcases ha with rfl | rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr h23, dist_eq_one_iff_adj.mpr hu2.symm] at hcl; omega
    · rw [dist_eq_one_iff_adj.mpr h34.symm, dist_eq_one_iff_adj.mpr hux4.symm] at hcl; omega
    · rw [SimpleGraph.dist_self] at hcl; omega
  have hsing := closerSet_eq_singleton_of_neighborSet_disjoint hconn hx3u.ne hdisj
  have h5 := hndb.ncard_closerSet_eq hx3u; rw [hsing, Set.ncard_singleton] at h5; omega

private lemma mem_closerSet_x1_w_mem_or_d33 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 3) {w y₂ v : V}
    (hw_layer : w ∈ distLayer G (x 1) (x 0) 1 1)
    (hy₂_sing : distLayer G (x 1) (x 0) 2 1 = {y₂})
    (hv_sing : distLayer G (x 1) (x 0) 2 2 = {v}) (hwv : G.Adj w v)
    (hwx4 : G.dist w (x 4) = 3) {a : V} (ha : a ∈ G.closerSet (x 1) w) :
    a ∈ ({x 1, x 2, geodesicExtraVert G 4 x, x 3} : Set V) ∨
      (a ∈ distLayer G (x 1) (x 0) 3 3 ∧ G.dist a w = 4) := by
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected; have : Nonempty V := ⟨x 1⟩
  obtain ⟨h01, h12, _, _⟩ := geo4_adj hx
  have hwm := mem_distLayer.mp hw_layer
  have hw1 : G.Adj (x 1) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hw0 : G.Adj (x 0) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hx0_L := geo_L0 hconn (by omega) hx
  have hx2_L : x 2 ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa using hx.mem_distLayer_one_zero (i := 2) (by decide) (by decide)
  have hNx1 : G.neighborSet (x 1) = {x 0, x 2, w} :=
    neighborSet_eq_triple hreg h01.symm h12 hw1 (ne_of_mem_distLayer hx0_L hx2_L)
      (ne_of_mem_distLayer hx0_L hw_layer) (ne_of_mem_distLayer hx2_L hw_layer)
  obtain ⟨-, -, hD23, hD34⟩ := ell3_facts hndb hdiam hx hℓ
  rw [hconn.mem_closerSet_iff] at ha
  have ha_le : G.dist a w ≤ 4 := hdiam ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
  have ha1_lt : G.dist a (x 1) ≤ 3 := by omega
  interval_cases h1 : G.dist a (x 1)
  · exact .inl (.inl (hconn.dist_eq_zero_iff.mp h1))
  · have haN : a ∈ G.neighborSet (x 1) :=
      show G.Adj (x 1) a from (dist_eq_one_iff_adj.mp h1).symm
    rw [hNx1] at haN
    rcases haN with rfl | rfl | rfl
    · rw [SimpleGraph.dist_comm, dist_eq_one_iff_adj.mpr hw0.symm] at ha; omega
    · exact .inl (.inr (.inl rfl))
    · rw [SimpleGraph.dist_self] at ha; omega
  · have hm := mem_distLayer_bounds hconn h01.symm (mem_distLayer.mpr ⟨by omega, rfl⟩ :
        a ∈ distLayer G (x 1) (x 0) 2 (G.dist a (x 0) : ℤ))
    rcases (by omega : G.dist a (x 0) = 1 ∨ G.dist a (x 0) = 2 ∨ G.dist a (x 0) = 3) with
      h0 | h0 | h0
    · have ha21 : a ∈ distLayer G (x 1) (x 0) 2 1 := by rw [mem_distLayer]; omega
      have hy₂L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_sing ▸ Set.mem_singleton y₂
      have ham := mem_distLayer.mp (mem_sing_eq ha21 hy₂_sing ▸ hy₂L)
      have := dist_le_two_of_adj_adj hconn (dist_eq_one_iff_adj.mp (by omega)) hw0; omega
    · have ha22 : a ∈ distLayer G (x 1) (x 0) 2 2 := by rw [mem_distLayer]; omega
      rw [mem_sing_eq ha22 hv_sing, dist_eq_one_iff_adj.mpr hwv.symm] at ha; omega
    · have ha23 : a ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
      rcases mem_pair_or ha23 hD23 with rfl | rfl
      exacts [.inl (.inr (.inr (.inl rfl))), .inl (.inr (.inr (.inr rfl)))]
  · have hm := mem_distLayer_bounds hconn h01.symm (mem_distLayer.mpr ⟨by omega, rfl⟩ :
        a ∈ distLayer G (x 1) (x 0) 3 (G.dist a (x 0) : ℤ))
    rcases (by omega : G.dist a (x 0) = 2 ∨ G.dist a (x 0) = 3 ∨ G.dist a (x 0) = 4) with
      h0 | h0 | h0
    · have htri := hconn.dist_triangle (u := a) (v := x 0) (w := w)
      rw [dist_eq_one_iff_adj.mpr hw0] at htri; omega
    · exact .inr ⟨by rw [mem_distLayer]; omega, by omega⟩
    · have ha34 : a ∈ distLayer G (x 1) (x 0) 3 4 := by rw [mem_distLayer]; omega
      rw [mem_sing_eq ha34 hD34, SimpleGraph.dist_comm] at ha; omega

private lemma prop_5_3_case1_absurd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 3) {w y₂ v y₃ u₁ y₄ z : V}
    (hw_sing : distLayer G (x 1) (x 0) 1 1 = {w})
    (hy₂_sing : distLayer G (x 1) (x 0) 2 1 = {y₂})
    (hv_sing : distLayer G (x 1) (x 0) 2 2 = {v})
    (hD43 : distLayer G (x 1) (x 0) 4 3 = {y₄})
    (hD32 : distLayer G (x 1) (x 0) 3 2 = {y₃, u₁})
    (hwv : G.Adj w v) (hy₃y₄ : G.Adj y₃ y₄) (hy₂y₃ : G.Adj y₂ y₃) (hy₂u₁ : G.Adj y₂ u₁)
    (hy₃u₁ : y₃ ≠ u₁) (hz33 : z ∈ distLayer G (x 1) (x 0) 3 3) (hx3z : G.Adj (x 3) z) :
    False := by
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected
  obtain ⟨h01, h12, h23, h34⟩ := geo4_adj hx
  obtain ⟨hx0_L, hx1_L, hx2_L, hx3_L, hx4_L⟩ := geo4_layers hconn hx
  obtain ⟨hu2, hu_L, hD23, hD34⟩ := ell3_facts hndb hdiam hx hℓ
  change G.Adj u (x 2) at hu2; change u ∈ distLayer G (x 1) (x 0) 2 3 at hu_L
  change distLayer G (x 1) (x 0) 2 3 = {u, x 3} at hD23
  have hu_ne : ∀ i ≤ 4, u ≠ x i := fun i hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have hw_L : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  have hy₂_L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_sing ▸ Set.mem_singleton y₂
  have hv_L : v ∈ distLayer G (x 1) (x 0) 2 2 := hv_sing ▸ Set.mem_singleton v
  have hy₄_L : y₄ ∈ distLayer G (x 1) (x 0) 4 3 := hD43 ▸ Set.mem_singleton y₄
  have hy₃_L : y₃ ∈ distLayer G (x 1) (x 0) 3 2 := hD32 ▸ Set.mem_insert y₃ {u₁}
  have hu₁_L : u₁ ∈ distLayer G (x 1) (x 0) 3 2 := hD32 ▸ Set.mem_insert_of_mem y₃ rfl
  have hwm := mem_distLayer.mp hw_L; have hvm := mem_distLayer.mp hv_L
  have hzm := mem_distLayer.mp hz33; have hum := mem_distLayer.mp hu_L
  have hw1 : G.Adj (x 1) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hw0 : G.Adj (x 0) w := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hD12 := distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx (by omega)
  have hNw : G.neighborSet w = {x 1, x 0, v} :=
    neighborSet_eq_triple hreg hw1.symm hw0.symm hwv (fun h ↦ G.ne_of_adj h01 h.symm)
      (ne_of_mem_distLayer hx1_L hv_L) (ne_of_mem_distLayer hx0_L hv_L)
  have hNx2 : G.neighborSet (x 2) = {x 1, x 3, u} :=
    neighborSet_eq_triple hreg h12.symm h23 hu2.symm (geo_ne hx)
      (hu_ne 1 (by omega)).symm (hu_ne 3 (by omega)).symm
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, z} :=
    neighborSet_eq_triple hreg h23.symm h34 hx3z (geo_ne hx)
      (ne_of_mem_distLayer hx2_L hz33) (ne_of_mem_distLayer hx4_L hz33)
  have hz_cl21 : z ∈ G.closerSet (x 2) (x 1) := by
    rw [hconn.mem_closerSet_iff]; have := dist_le_two_of_adj_adj hconn hx3z.symm h23.symm; omega
  have hx4_no_4344 : ∀ q ∈ distLayer G (x 1) (x 0) 4 3 ∪ distLayer G (x 1) (x 0) 4 4,
      ¬ G.Adj (x 4) q := fun q hq h4q ↦ by
    have hq1 : (G.dist q (x 1) : ℤ) = 4 := by
      rcases hq with h | h <;> exact (mem_distLayer.mp h).1
    have hq_cl : q ∈ G.closerSet (x 2) (x 1) := by
      rw [hconn.mem_closerSet_iff]; have := adj_dist_le_add hconn h4q.symm (c := x 2)
      have := geo_dist hx 4 2 (by omega) (by omega); omega
    rcases hq with h | h <;> exact closerSet_two_one_six_absurd hndb hdiam hx (by omega) hz_cl21
      hq_cl (notMem_of_layers4 hz33 hx2_L hx3_L hx4_L hu_L)
      (notMem_of_layers4 h hx2_L hx3_L hx4_L hu_L) (ne_of_mem_distLayer hz33 h)
  have hz_in_A : z ∈ geodesicSetA G 4 x :=
    mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx3z, hz33⟩
  have hu_in_33_32 : ∀ q ∈ G.neighborSet u ∩
      (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2), q = z := fun q hq ↦
    (prop_3_2_ii_eq_of_mem_A hndb hdiam hx (by omega) hz_in_A).2 q
      (by rw [show geodesicExtraVert G 4 x = u from rfl, hℓ]; simpa using hq)
  have hux3 : ¬ G.Adj u (x 3) := fun h ↦ by
    have hm : u ∈ G.neighborSet (x 3) := h.symm; rw [hNx3] at hm
    rcases hm with h' | h' | h'
    exacts [hu_ne 2 (by omega) h', hu_ne 4 le_rfl h', absurd h' (ne_of_mem_distLayer hu_L hz33)]
  have huz_third_excl : ∀ {q : V}, G.Adj u q → q ≠ x 2 → q ≠ x 4 → q = v ∨ q = z := by
    intro q huq hqx2 hqx4
    have hm :=
      lemma_2_1_iii hconn h01.symm (i := 3) (w := u) (by simpa using hu_L) (huq : q ∈ _)
    simp only [Set.mem_union, Int.reduceSub, Int.reduceAdd] at hm
    rcases hm with (((((hm12 | hm22) | hm23) | hm32) | hm33) | hm34)
    · exact absurd (mem_sing_eq hm12 hD12) hqx2
    · exact .inl (mem_sing_eq hm22 hv_sing)
    · rcases mem_pair_or hm23 hD23 with rfl | rfl
      exacts [absurd rfl (G.ne_of_adj huq).symm, absurd huq hux3]
    · have hqz := hu_in_33_32 q ⟨huq, .inr hm32⟩
      rw [hqz] at hm32; exact absurd rfl (ne_of_mem_distLayer hm32 hz33)
    · exact .inr (hu_in_33_32 q ⟨huq, .inl hm33⟩)
    · exact absurd (mem_sing_eq hm34 hD34) hqx4
  by_cases hux4 : G.Adj u (x 4)
  · have huv_or_z : v ∈ G.neighborSet u ∨ z ∈ G.neighborSet u := by
      have hcard : (G.neighborSet u \ {x 2, x 4}).ncard = 1 := by
        rw [Set.ncard_sdiff (by rintro q (rfl | rfl); exacts [hu2, hux4]),
          (G.ncard_neighborSet u).trans (hreg u), Set.ncard_pair (geo_ne hx)]
      obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard
      have hpm : p ∈ G.neighborSet u \ {x 2, x 4} := hp ▸ Set.mem_singleton p
      rcases huz_third_excl hpm.1 (fun h ↦ hpm.2 (.inl h)) (fun h ↦ hpm.2 (.inr h)) with rfl | rfl
      exacts [.inl hpm.1, .inr hpm.1]
    have huxv : ¬ G.Adj u v := fun huv ↦ by
      have h04 := geo_dist hx 4 0 (by omega) (by omega)
      have h14 := geo_dist hx 4 1 (by omega) (by omega)
      have h24 := geo_dist hx 4 2 (by omega) (by omega)
      have hv4 : 2 ≤ G.dist v (x 4) := by
        have := hconn.dist_triangle (u := x 0) (v := v) (w := x 4)
        rw [G.dist_comm (u := x 0) (v := v), G.dist_comm (u := x 0) (v := x 4)] at this; omega
      have hw4 : 3 ≤ G.dist w (x 4) := by
        have := hconn.dist_triangle (u := x 0) (v := w) (w := x 4)
        rw [G.dist_comm (u := x 0) (v := w), G.dist_comm (u := x 0) (v := x 4)] at this; omega
      have hwu2 := dist_le_two_of_adj_adj hconn hwv huv.symm
      exact closerSet_six_absurd hndb hux4
        (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := x 0) (v := u),
          G.dist_comm (u := x 0) (v := x 4)]; omega))
        (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := x 1) (v := u),
          G.dist_comm (u := x 1) (v := x 4)]; omega))
        (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hu2.symm,
          G.dist_comm (u := x 2) (v := x 4)]; omega))
        (self_mem_closerSet_of_ne hux4.ne)
        (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr huv.symm]; omega))
        (hconn.mem_closerSet_iff.mpr (by omega))
        (ne_of_mem_distLayer hx0_L hx1_L) (ne_of_mem_distLayer hx0_L hx2_L)
        (ne_of_mem_distLayer hx0_L hu_L) (ne_of_mem_distLayer hx0_L hv_L)
        (ne_of_mem_distLayer hx0_L hw_L) (ne_of_mem_distLayer hx1_L hx2_L)
        (ne_of_mem_distLayer hx1_L hu_L) (ne_of_mem_distLayer hx1_L hv_L)
        (ne_of_mem_distLayer hx1_L hw_L) (ne_of_mem_distLayer hx2_L hu_L)
        (ne_of_mem_distLayer hx2_L hv_L) (ne_of_mem_distLayer hx2_L hw_L)
        (ne_of_mem_distLayer hu_L hv_L) (ne_of_mem_distLayer hu_L hw_L)
        (ne_of_mem_distLayer hv_L hw_L)
    have huz := huv_or_z.resolve_left huxv
    have hNu : G.neighborSet u = {x 2, x 4, z} :=
      neighborSet_eq_triple hreg hu2 hux4 huz (geo_ne hx)
        (ne_of_mem_distLayer hx2_L hz33) (ne_of_mem_distLayer hx4_L hz33)
    obtain ⟨pz, hzpz, hpz_L, hNz, hzx4⟩ := ell3_z_not_adj_x4 hreg hconn h01 hx3z huz
      (hu_ne 3 (by omega)) hx3_L hu_L hx4_L hz33
    have hz_cl34 := mem_closerSet_of_adj_not_adj hconn hx3z (ne_of_mem_distLayer hz33 hx4_L) hzx4
    have hW34 := closerSet_x3_d34_eq hndb hx hx4_L h34 hz_cl34 (ne_of_mem_distLayer hz33 hx3_L)
      (ne_of_mem_distLayer hz33 hx2_L) (ne_of_mem_distLayer hz33 hx1_L)
      (ne_of_mem_distLayer hz33 hx0_L)
    obtain ⟨hwx4_3, v₁, hv₁33, hvv₁, hx4v₁⟩ := ell3_common_d33_v_x4 hconn hx hw_L hv_L hNw hD23
      (hW34 ▸ notMem_of_layers5 hw_L hx3_L hx2_L hx1_L hx0_L hz33)
      (fun h ↦ prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hv_L) h.symm)
      (.inr fun h ↦ huxv h.symm)
    have hv₁z : v₁ ≠ z := fun h ↦ hzx4 (h ▸ hx4v₁).symm
    have hNx4 : G.neighborSet (x 4) = {x 3, u, v₁} :=
      neighborSet_eq_triple hreg h34.symm hux4.symm hx4v₁ (hu_ne 3 (by omega)).symm
        (ne_of_mem_distLayer hx3_L hv₁33) (ne_of_mem_distLayer hu_L hv₁33)
    have hd33_adj_v : ∀ a ∈ distLayer G (x 1) (x 0) 3 3, a ≠ z → G.Adj v a := fun a ha haz ↦ by
      obtain ⟨q, haq, hq22 | hq23⟩ := pred_diag_left hconn h01.symm 3 2 (by decide) rfl ha
      · exact mem_sing_eq hq22 hv_sing ▸ haq.symm
      · rcases mem_pair_or hq23 hD23 with rfl | rfl
        · exact absurd (adj_eq_third_of_triple_layers hNu haq.symm ha hx2_L hx4_L) haz
        · exact absurd (adj_eq_third_of_triple_layers hNx3 haq.symm ha hx2_L hx4_L) haz
    have hz_no_4 : ∀ {q : V} {jq : ℤ}, q ∈ distLayer G (x 1) (x 0) 4 jq → ¬ G.Adj z q :=
      fun hq hzq ↦ by
        rcases hpz_L with h | h <;>
          exact absurd hzq (not_adj_triple_layers hNz hq hx3_L hu_L h (by simp [Prod.mk.injEq]))
    have hd44_adj_ne_z : ∀ t ∈ distLayer G (x 1) (x 0) 4 4,
        ∃ s ∈ distLayer G (x 1) (x 0) 3 3, s ≠ z ∧ G.Adj t s := fun t ht ↦ by
      obtain ⟨s, hts, hs33 | hs34⟩ := pred_diag_left hconn h01.symm 4 3 (by decide) rfl ht
      · exact ⟨s, hs33, fun hsz ↦ hz_no_4 ht (hsz ▸ hts).symm, hts⟩
      · rw [mem_sing_eq hs34 hD34] at hts
        exact absurd hts.symm (not_adj_triple_layers hNx4 ht hx3_L hu_L hv₁33)
    have hD33_pair : distLayer G (x 1) (x 0) 3 3 = {z, v₁} := by
      by_contra hne_pair
      have hsub2 : ({z, v₁} : Set V) ⊆ distLayer G (x 1) (x 0) 3 3 := by
        rintro a (rfl | rfl); exacts [hz33, hv₁33]
      obtain ⟨v₂, hv₂33, hv₂_not⟩ := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
        hne_pair (Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp) hsub2)
      have hv₂z : v₂ ≠ z := fun h ↦ hv₂_not (.inl h)
      have hv₂v₁ : v₂ ≠ v₁ := fun h ↦ hv₂_not (.inr h)
      have hvv₂ := hd33_adj_v v₂ hv₂33 hv₂z
      have hNv : G.neighborSet v = {w, v₁, v₂} :=
        neighborSet_eq_triple hreg hwv.symm hvv₁ hvv₂ (ne_of_mem_distLayer hw_L hv₁33)
          (ne_of_mem_distLayer hw_L hv₂33) hv₂v₁.symm
      have hD33_tri : distLayer G (x 1) (x 0) 3 3 = {z, v₁, v₂} := by
        refine Set.Subset.antisymm ?_ (by rintro a (rfl | rfl | rfl); exacts [hz33, hv₁33, hv₂33])
        intro a ha; by_cases haz : a = z; · exact .inl haz
        have hm : a ∈ G.neighborSet v := hd33_adj_v a ha haz; rw [hNv] at hm
        rcases hm with rfl | rfl | rfl
        exacts [absurd rfl (ne_of_mem_distLayer ha hw_L), .inr (.inl rfl), .inr (.inr rfl)]
      have h33_card : (distLayer G (x 1) (x 0) 3 3).ncard = 3 := by
        rw [hD33_tri, Set.ncard_insert_of_notMem (by simp [hv₁z.symm, hv₂z.symm]),
          Set.ncard_pair hv₂v₁.symm]
      obtain ⟨t, ht44⟩ :=
        exists_d44_of_d33_card_three hreg hdiam hndb h01.symm hw_sing hv_sing h33_card
      obtain ⟨s, hs33, hsz, hts⟩ := hd44_adj_ne_z t ht44
      have hv1w := dist_le_two_of_adj_adj hconn hvv₁.symm hwv.symm
      have hv2w := dist_le_two_of_adj_adj hconn hvv₂.symm hwv.symm
      have htw_le : G.dist t w ≤ 3 := by
        have hsw : G.dist s w ≤ 2 := by
          rcases mem_triple_or hs33 hD33_tri with rfl | rfl | rfl
          exacts [absurd rfl hsz, hv1w, hv2w]
        have := adj_dist_le_add hconn hts (c := w); omega
      exact closerSet_w_x0_six_absurd hconn hndb hw0 hw_L hv_L hwv hv₁33 hv₂33 hv₂v₁.symm
        (by have := geo_dist hx 4 0 (by omega) (by omega); omega)
        (by have := (mem_distLayer.mp ht44).2; omega) (ne_of_mem_distLayer hx4_L ht44)
        hv1w hv2w (by rw [G.dist_comm]; exact hwx4_3.le) htw_le
    have hD44_emp : distLayer G (x 1) (x 0) 4 4 = ∅ := by
      have heven := even_ncard_distLayer_three_add_four hreg hdiam hndb h01.symm
      rw [Set.ncard_eq_one.mpr ⟨w, hw_sing⟩, Set.ncard_eq_one.mpr ⟨v, hv_sing⟩,
        hD33_pair, Set.ncard_pair hv₁z.symm] at heven
      have hsub : distLayer G (x 1) (x 0) 4 4 ⊆ G.neighborSet v₁ \ {x 4, v} := fun t ht ↦ by
        obtain ⟨s, hs33, hsz, hts⟩ := hd44_adj_ne_z t ht
        rcases mem_pair_or hs33 hD33_pair with rfl | rfl
        · exact absurd rfl hsz
        · refine ⟨hts.symm, fun h ↦ ?_⟩
          rcases h with rfl | rfl <;>
            exact absurd rfl (ne_of_mem_distLayer ht (by first | exact hx4_L | exact hv_L))
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff (by rintro q (rfl | rfl); exacts [hx4v₁.symm, hvv₁.symm]),
        (G.ncard_neighborSet v₁).trans (hreg v₁),
        Set.ncard_pair (ne_of_mem_distLayer hx4_L hv_L)] at hle
      by_contra hne
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨m, hm⟩ := heven; omega
    have hy₄_adj : G.Adj y₄ u₁ ∧ G.Adj y₄ v₁ := by
      refine neighborSet_sdiff_eq_pair hreg hy₃y₄.symm (ne_of_mem_distLayer hu₁_L hv₁33) ?_
      intro q ⟨hy4q, hqy3⟩
      have hm :=
        lemma_2_1_i hconn h01.symm (i := 4) (w := y₄) (by simpa using hy₄_L) (hy4q : q ∈ _)
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
      rcases hm with (((((hm32 | hm33) | hm34) | hm43) | hm44) | hm54)
      · rcases mem_pair_or hm32 hD32 with rfl | rfl; exacts [absurd rfl hqy3, .inl rfl]
      · rcases mem_pair_or hm33 hD33_pair with rfl | rfl
        exacts [absurd hy4q.symm (hz_no_4 hy₄_L), .inr rfl]
      · exact absurd (mem_sing_eq hm34 hD34 ▸ hy4q).symm
          (not_adj_triple_layers hNx4 hy₄_L hx3_L hu_L hv₁33)
      · exact absurd (mem_sing_eq hm43 hD43) (G.ne_of_adj hy4q).symm
      · exact False.elim (mem_empty_false hm44 hD44_emp)
      · exact False.elim (mem_empty_false hm54
          (distLayer_eq_empty_of_gt_diam_left hconn (by rw [hdiam]; omega)))
    have hNv₁ : G.neighborSet v₁ = {x 4, v, y₄} :=
      neighborSet_eq_triple hreg hx4v₁.symm hvv₁.symm hy₄_adj.2.symm
        (ne_of_mem_distLayer hx4_L hv_L) (ne_of_mem_distLayer hx4_L hy₄_L)
        (ne_of_mem_distLayer hv_L hy₄_L)
    have hnzv : ¬ G.Adj z v := fun hzv ↦ by
      have hsub : G.closerSet (x 1) w ⊆ {x 1, x 2, u, x 3} := fun a ha ↦ by
        rcases mem_closerSet_x1_w_mem_or_d33 hreg hdiam hndb hx hℓ hw_L hy₂_sing hv_sing
            hwv hwx4_3 ha with ha4 | ⟨ha33, _⟩
        · exact ha4
        · rcases mem_pair_or ha33 hD33_pair with rfl | rfl
          · have := dist_le_two_of_adj_adj hconn hzv hwv.symm; omega
          · have := dist_le_two_of_adj_adj hconn hvv₁.symm hwv.symm; omega
      exact not_closerSet_subset_four hndb hw1 hsub
    have hpz_32 : pz ∈ distLayer G (x 1) (x 0) 3 2 := by
      rcases hpz_L with hpz22 | hpz32
      exacts [absurd (mem_sing_eq hpz22 hv_sing ▸ hzpz) hnzv, hpz32]
    have hpz_dist_x4 : 3 ≤ G.dist pz (x 4) := by
      refine three_le_dist_of_not_adj hconn pz (x 4) (ne_of_mem_distLayer hpz_32 hx4_L)
        (fun h ↦ absurd h.symm (not_adj_triple_layers hNx4 hpz_32 hx3_L hu_L hv₁33))
        fun q hqpz hq4 ↦ ?_
      have hqN : q ∈ G.neighborSet (x 4) := hq4; rw [hNx4] at hqN
      rcases hqN with rfl | rfl | rfl
      exacts [absurd hqpz.symm (not_adj_triple_layers hNx3 hpz_32 hx2_L hx4_L hz33),
        absurd hqpz.symm (not_adj_triple_layers hNu hpz_32 hx2_L hx4_L hz33),
        absurd hqpz.symm (not_adj_triple_layers hNv₁ hpz_32 hx4_L hv_L hy₄_L)]
    have hpz_cl34 : pz ∈ G.closerSet (x 3) (x 4) := by
      rw [hconn.mem_closerSet_iff]
      have := dist_le_two_of_adj_adj hconn hzpz.symm hx3z.symm; omega
    rw [hW34] at hpz_cl34
    exact absurd hpz_cl34 (notMem_of_layers5 hpz_32 hx3_L hx2_L hx1_L hx0_L hz33)
  · have hNu_sub : G.neighborSet u \ {x 2} ⊆ {v, z} := fun q ⟨huq, hqx2⟩ ↦ by
      rcases huz_third_excl huq hqx2 (fun h ↦ hux4 (h ▸ huq)) with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    obtain ⟨huv, huz⟩ :=
      neighborSet_sdiff_eq_pair hreg hu2 (ne_of_mem_distLayer hv_L hz33) hNu_sub
    have hNu : G.neighborSet u = {x 2, v, z} :=
      neighborSet_eq_triple hreg hu2 huv huz (ne_of_mem_distLayer hx2_L hv_L)
        (ne_of_mem_distLayer hx2_L hz33) (ne_of_mem_distLayer hv_L hz33)
    have hNv_card : (G.neighborSet v \ {w, u}).ncard = 1 := by
      rw [Set.ncard_sdiff (by rintro q (rfl | rfl); exacts [hwv.symm, huv.symm]),
        (G.ncard_neighborSet v).trans (hreg v), Set.ncard_pair (ne_of_mem_distLayer hw_L hu_L)]
    have hD33_sdiff_le : (distLayer G (x 1) (x 0) 3 3 \ {z}).ncard ≤ 1 := by
      have hsub : distLayer G (x 1) (x 0) 3 3 \ {z} ⊆ G.neighborSet v \ {w, u} := by
        intro a ⟨ha33, haz⟩
        obtain ⟨q, haq, hq22 | hq23⟩ := pred_diag_left hconn h01.symm 3 2 (by decide) rfl ha33
        · refine ⟨mem_sing_eq hq22 hv_sing ▸ haq.symm, fun h ↦ ?_⟩
          rcases h with rfl | rfl <;>
            exact absurd rfl (ne_of_mem_distLayer ha33 (by first | exact hw_L | exact hu_L))
        · exfalso; rcases mem_pair_or hq23 hD23 with rfl | rfl
          · exact haz (adj_eq_third_of_triple_layers hNu haq.symm ha33 hx2_L hv_L)
          · exact haz (adj_eq_third_of_triple_layers hNx3 haq.symm ha33 hx2_L hx4_L)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _); omega
    obtain ⟨_, _, _, _, hzx4⟩ := ell3_z_not_adj_x4 hreg hconn h01 hx3z huz
      (hu_ne 3 (by omega)) hx3_L hu_L hx4_L hz33
    have hNx4_sub : G.neighborSet (x 4) \ {x 3} ⊆ distLayer G (x 1) (x 0) 3 3 \ {z} := by
      intro q ⟨hq4, hqx3⟩
      have hm :=
        lemma_2_1_iii hconn h01.symm (i := 4) (w := x 4) (by simpa using hx4_L) (hq4 : q ∈ _)
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
      rcases hm with (((((hm23 | hm33) | hm34) | hm43) | hm44) | hm45)
      · rcases mem_pair_or hm23 hD23 with rfl | rfl
        exacts [absurd hq4.symm hux4, absurd rfl hqx3]
      · exact ⟨hm33, fun h ↦ hzx4 (h ▸ hq4).symm⟩
      · exact absurd (mem_sing_eq hm34 hD34) (G.ne_of_adj hq4).symm
      · exact absurd hq4 (hx4_no_4344 q (.inl hm43))
      · exact absurd hq4 (hx4_no_4344 q (.inr hm44))
      · exact False.elim (mem_empty_false hm45
          (distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)))
    have hle := Set.ncard_le_ncard hNx4_sub (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h34.symm),
      (G.ncard_neighborSet (x 4)).trans (hreg (x 4)), Set.ncard_singleton] at hle; omega

/-- **Proposition 5.3** (``): In a finite `3`-regular nicely distance-balanced
graph of diameter `4` and index `5`, no diametral geodesic `x` of length `4` has extra level
`geodesicExtraLevel G 4 x = 3`. -/
theorem prop_5_3_ell_ne_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x) :
    geodesicExtraLevel G 4 x ≠ 3 := by
  intro hℓ
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected
  obtain ⟨h01, h12, h23, h34⟩ := geo4_adj hx
  obtain ⟨hx0_L, hx1_L, hx2_L, hx3_L, hx4_L⟩ := geo4_layers hconn hx
  obtain ⟨hu2, hu_L, hD23, hD34⟩ := ell3_facts hndb hdiam hx hℓ
  change G.Adj u (x 2) at hu2; change u ∈ distLayer G (x 1) (x 0) 2 3 at hu_L
  change distLayer G (x 1) (x 0) 2 3 = {u, x 3} at hD23
  have hu_ne : ∀ i ≤ 4, u ≠ x i := fun i hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  obtain ⟨w, y₂, hw_sing, hy₂_sing, hw1, hw0, hy₂0, hwy₂, hD12, hNx0⟩ :=
    ell_ge_three_setup hreg hdiam hndb hx (by omega)
  have hw_L : w ∈ distLayer G (x 1) (x 0) 1 1 := hw_sing ▸ Set.mem_singleton w
  have hy₂_L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hy₂_sing ▸ Set.mem_singleton y₂
  have hNx2 : G.neighborSet (x 2) = {x 1, x 3, u} :=
    neighborSet_eq_triple hreg h12.symm h23 hu2.symm (geo_ne hx)
      (hu_ne 1 (by omega)).symm (hu_ne 3 (by omega)).symm
  have hD32_sub_Ny2 : distLayer G (x 1) (x 0) 3 2 ⊆ G.neighborSet y₂ \ {x 0} := fun a ha ↦ by
    obtain ⟨b, hab, hb21⟩ := pred_off_diag_right hconn h01.symm 3 2 1 (by omega) rfl rfl ha
    exact ⟨mem_sing_eq hb21 hy₂_sing ▸ hab.symm, fun h ↦ absurd h (ne_of_mem_distLayer ha hx0_L)⟩
  have hsum_32_43 :
      (distLayer G (x 1) (x 0) 3 2).ncard + (distLayer G (x 1) (x 0) 4 3).ncard = 3 := by
    have hcl01 := ncard_closerSet_symm_of_diam_eq_four hconn hdiam h01.symm
    rw [hndb.ncard_closerSet_symm_eq h01.symm, hy₂_sing, Set.ncard_singleton] at hcl01; omega
  have h32_le_2 : (distLayer G (x 1) (x 0) 3 2).ncard ≤ 2 := by
    have hle := Set.ncard_le_ncard hD32_sub_Ny2 (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy₂0.symm),
      (G.ncard_neighborSet y₂).trans (hreg y₂), Set.ncard_singleton] at hle; omega
  have h43_card1 : (distLayer G (x 1) (x 0) 4 3).ncard = 1 := by
    by_contra hne1
    obtain ⟨y₄, hy₄_L⟩ :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (distLayer G (x 1) (x 0) 4 3).ncard)
    obtain ⟨p, -, hp32⟩ := pred_off_diag_right hconn h01.symm 4 3 2 (by omega) rfl rfl hy₄_L
    have h32_pos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, hp32⟩
    have h43_2 : (distLayer G (x 1) (x 0) 4 3).ncard = 2 := by omega
    obtain ⟨y₃, hy₃_sing⟩ :=
      Set.ncard_eq_one.mp (by omega : (distLayer G (x 1) (x 0) 3 2).ncard = 1)
    have hy₃_L : y₃ ∈ distLayer G (x 1) (x 0) 3 2 := hy₃_sing ▸ Set.mem_singleton y₃
    have hy₂y₃ : G.Adj y₂ y₃ := (hD32_sub_Ny2 hy₃_L).1
    have hy₃y₄ : G.Adj y₃ y₄ := by
      obtain ⟨q, hqp, hq32⟩ := pred_off_diag_right hconn h01.symm 4 3 2 (by omega) rfl rfl hy₄_L
      exact mem_sing_eq hq32 hy₃_sing ▸ hqp.symm
    obtain ⟨y₄', hy₄'_sing⟩ := Set.ncard_eq_one.mp (show
        (distLayer G (x 1) (x 0) 4 3 \ {y₄}).ncard = 1 by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy₄_L), h43_2, Set.ncard_singleton])
    have hy₄'_mem : y₄' ∈ distLayer G (x 1) (x 0) 4 3 \ {y₄} :=
      hy₄'_sing ▸ Set.mem_singleton y₄'
    let y := revGeodesic (x 1) (x 0) y₂ y₃ y₄
    have hy := revGeodesic_isGeodesic h01.symm hy₂0 hy₂y₃ hy₃y₄ hy₄_L
    have hy₄'_cl : y₄' ∈ G.closerSet (x 0) (x 1) := by
      rw [hconn.mem_closerSet_iff]; have := mem_distLayer.mp hy₄'_mem.1; omega
    obtain ⟨-, h_ell4⟩ := revGeodesic_extra hy hndb hdiam hy₄'_cl
      (ne_of_mem_distLayer hx0_L hy₄'_mem.1).symm (ne_of_mem_distLayer hy₂_L hy₄'_mem.1).symm
      (ne_of_mem_distLayer hy₃_L hy₄'_mem.1).symm hy₄'_mem.2
    have h41 : G.dist y₄' (x 1) = 4 := by have := (mem_distLayer.mp hy₄'_mem.1).1; omega
    exact prop_5_2_ell_ne_four hreg hdiam hndb hy (h_ell4.trans h41)
  have h32_card2 : (distLayer G (x 1) (x 0) 3 2).ncard = 2 := by omega
  obtain ⟨y₄, hy₄_sing⟩ := Set.ncard_eq_one.mp h43_card1
  have hy₄_L : y₄ ∈ distLayer G (x 1) (x 0) 4 3 := hy₄_sing ▸ Set.mem_singleton y₄
  obtain ⟨y₃, hy₃y₄_rev, hy₃_L⟩ :=
    pred_off_diag_right hconn h01.symm 4 3 2 (by omega) rfl rfl hy₄_L
  obtain ⟨u₁, hu₁_sing⟩ := Set.ncard_eq_one.mp (show
      (distLayer G (x 1) (x 0) 3 2 \ {y₃}).ncard = 1 by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy₃_L), h32_card2, Set.ncard_singleton])
  have hu₁_mem : u₁ ∈ distLayer G (x 1) (x 0) 3 2 \ {y₃} := hu₁_sing ▸ Set.mem_singleton u₁
  have hu₁_L := hu₁_mem.1; have hy₃u₁ : y₃ ≠ u₁ := fun h ↦ hu₁_mem.2 h.symm
  have hD32_eq : distLayer G (x 1) (x 0) 3 2 = {y₃, u₁} :=
    (Set.eq_of_subset_of_ncard_le (by rintro a (rfl | rfl); exacts [hy₃_L, hu₁_L])
      (by rw [h32_card2, Set.ncard_pair hy₃u₁]) (Set.toFinite _)).symm
  have hy₂y₃ := (hD32_sub_Ny2 hy₃_L).1; have hy₂u₁ := (hD32_sub_Ny2 hu₁_L).1
  have hNy₂ : G.neighborSet y₂ = {x 0, y₃, u₁} :=
    neighborSet_eq_triple hreg hy₂0.symm hy₂y₃ hy₂u₁
      (ne_of_mem_distLayer hx0_L hy₃_L) (ne_of_mem_distLayer hx0_L hu₁_L) hy₃u₁
  obtain ⟨v, hwv, hv_L, hNw⟩ := exists_v_d22 hreg hconn hx hw_sing hy₂_sing hD12 hw1 hw0 hwy₂
    (fun h ↦ absurd h.symm (not_adj_triple_layers hNx2 hw_L hx1_L hx3_L hu_L))
  have hv_sing : distLayer G (x 1) (x 0) 2 2 = {v} := by
    refine Set.Subset.antisymm (fun v' hv' ↦ ?_) (Set.singleton_subset_iff.mpr hv_L)
    have hv'm := mem_distLayer.mp hv'
    obtain ⟨p, hv'p, hp0⟩ := exists_adj_dist_sub_one hconn v' (x 0)
      (fun h ↦ by rw [h, SimpleGraph.dist_self] at hv'm; omega)
    have hpN : p ∈ G.neighborSet (x 0) :=
      show G.Adj (x 0) p from (dist_eq_one_iff_adj.mp (by omega)).symm
    rw [hNx0] at hpN
    rcases hpN with rfl | hpw | rfl
    · have := adj_dist_le_add hconn hv'p (c := x 1); rw [SimpleGraph.dist_self] at this; omega
    · have hv'N : v' ∈ G.neighborSet w := (hpw ▸ hv'p).symm; rw [hNw] at hv'N
      rcases hv'N with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer hv' hx1_L),
        absurd rfl (ne_of_mem_distLayer hv' hx0_L), rfl]
    · exact absurd hv'p.symm (not_adj_triple_layers hNy₂ hv' hx0_L hy₃_L hu₁_L)
  have hx3u : G.Adj (x 3) u := by
    rcases ell3_third_neighbor_x3 hreg hdiam hndb hx hℓ with h | ⟨z, hz33, hx3z⟩
    · exact h
    · exact False.elim (prop_5_3_case1_absurd hreg hdiam hndb hx hℓ hw_sing hy₂_sing hv_sing
        hy₄_sing hD32_eq hwv hy₃y₄_rev.symm hy₂y₃ hy₂u₁ hy₃u₁ hz33 hx3z)
  have hux4 := ell3_not_adj_extra_x4_of_adj_x3 hreg hdiam hndb hx hℓ hx3u
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} :=
    neighborSet_eq_triple hreg h23.symm h34 hx3u (geo_ne hx)
      (hu_ne 2 (by omega)).symm (hu_ne 4 (by omega)).symm
  have hu_cl34 := mem_closerSet_of_adj_not_adj hconn hx3u (hu_ne 4 le_rfl) hux4
  have hW34 := closerSet_x3_d34_eq hndb hx hx4_L h34 hu_cl34 (hu_ne 3 (by omega))
    (hu_ne 2 (by omega)) (hu_ne 1 (by omega)) (hu_ne 0 (by omega))
  obtain ⟨hwx4_3, z, hz33, hvz, hx4z⟩ := ell3_common_d33_v_x4 hconn hx hw_L hv_L hNw hD23
    (hW34 ▸ notMem_of_layers5 hw_L hx3_L hx2_L hx1_L hx0_L hu_L)
    (fun h ↦ prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hv_L) h.symm)
    (.inl hux4)
  let y := revGeodesic (x 1) (x 0) y₂ y₃ y₄
  have hy := revGeodesic_isGeodesic h01.symm hy₂0 hy₂y₃ hy₃y₄_rev.symm hy₄_L
  have hu₁_cl_y : u₁ ∈ G.closerSet (x 0) (x 1) := by
    rw [hconn.mem_closerSet_iff]; have := mem_distLayer.mp hu₁_L; omega
  obtain ⟨hy_u, hy_ℓ⟩ := revGeodesic_extra hy hndb hdiam hu₁_cl_y
    (ne_of_mem_distLayer hx0_L hu₁_L).symm (ne_of_mem_distLayer hy₂_L hu₁_L).symm
    hy₃u₁.symm (ne_of_mem_distLayer hy₄_L hu₁_L).symm
  have h_u1_3 : G.dist u₁ (x 1) = 3 := by have := (mem_distLayer.mp hu₁_L).1; omega
  rw [h_u1_3] at hy_ℓ
  have hy₃u₁_adj : G.Adj y₃ u₁ := by
    rcases ell3_third_neighbor_x3 hreg hdiam hndb hy hy_ℓ with h | ⟨z', hz'33, hy3z'⟩
    · exact hy_u ▸ h
    · exact False.elim (prop_5_3_case1_absurd hreg hdiam hndb hy hy_ℓ
        ((distLayer_comm G (x 1) (x 0) 1 1).trans hw_sing)
        ((distLayer_comm G (x 1) (x 0) 1 2).trans hD12)
        ((distLayer_comm G (x 1) (x 0) 2 2).trans hv_sing)
        ((distLayer_comm G (x 1) (x 0) 3 4).trans hD34)
        ((distLayer_comm G (x 1) (x 0) 2 3).trans (hD23.trans (Set.pair_comm u (x 3))))
        hwv h34 h23 hu2.symm (hu_ne 3 (by omega)).symm hz'33 hy3z')
  have hNy₃ : G.neighborSet y₃ = {y₂, y₄, u₁} :=
    neighborSet_eq_triple hreg hy₂y₃.symm hy₃y₄_rev.symm hy₃u₁_adj
      (ne_of_mem_distLayer hy₂_L hy₄_L) (ne_of_mem_distLayer hy₂_L hu₁_L)
      (ne_of_mem_distLayer hy₄_L hu₁_L)
  obtain ⟨z₁, hz₁_cl, hz₁_not⟩ :
      ∃ z₁ ∈ G.closerSet (x 1) w, z₁ ∉ ({x 1, x 2, u, x 3} : Set V) := by
    by_contra hno; push Not at hno; exact not_closerSet_subset_four hndb hw1 hno
  rcases mem_closerSet_x1_w_mem_or_d33 hreg hdiam hndb hx hℓ hw_L hy₂_sing hv_sing hwv
      hwx4_3 hz₁_cl with h_in | ⟨hz₁33, _⟩
  · exact absurd h_in hz₁_not
  have hz₁v : ¬ G.Adj z₁ v := fun h ↦ by have := dist_le_two_of_adj_adj hconn h hwv.symm; omega
  have huz₁ : G.Adj u z₁ := by
    obtain ⟨p, hz₁p, hp22 | hp23⟩ := pred_diag_left hconn h01.symm 3 2 (by decide) rfl hz₁33
    · exact absurd (mem_sing_eq hp22 hv_sing ▸ hz₁p) hz₁v
    · rcases mem_pair_or hp23 hD23 with rfl | rfl
      exacts [hz₁p.symm, absurd hz₁p.symm (not_adj_triple_layers hNx3 hz₁33 hx2_L hx4_L hu_L)]
  have hNu : G.neighborSet u = {x 2, x 3, z₁} :=
    neighborSet_eq_triple hreg hu2 hx3u.symm huz₁ (geo_ne hx)
      (ne_of_mem_distLayer hx2_L hz₁33) (ne_of_mem_distLayer hx3_L hz₁33)
  have hz₁z : z₁ ≠ z := fun h ↦ hz₁v (h ▸ hvz.symm)
  have hz₁u₁ : G.Adj z₁ u₁ := by
    obtain ⟨q, hz₁q, hq22 | hq32⟩ := pred_diag_right hconn h01.symm 3 2 (by decide) rfl hz₁33
    · exact absurd (mem_sing_eq hq22 hv_sing ▸ hz₁q) hz₁v
    · rcases mem_pair_or hq32 hD32_eq with rfl | rfl
      exacts [absurd hz₁q.symm (not_adj_triple_layers hNy₃ hz₁33 hy₂_L hy₄_L hu₁_L), hz₁q]
  have hNu₁ : G.neighborSet u₁ = {y₂, y₃, z₁} :=
    neighborSet_eq_triple hreg hy₂u₁.symm hy₃u₁_adj.symm hz₁u₁.symm
      (ne_of_mem_distLayer hy₂_L hy₃_L) (ne_of_mem_distLayer hy₂_L hz₁33)
      (ne_of_mem_distLayer hy₃_L hz₁33)
  obtain ⟨z₂, hvz₂, hz₂w, hz₂z, hNv⟩ :=
    exists_third_neighbor hreg hwv.symm hvz (ne_of_mem_distLayer hw_L hz33)
  have hz₂33 : z₂ ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hm := lemma_2_1_ii hconn h01.symm (i := 2) (w := v) hv_L (hvz₂ : z₂ ∈ _)
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
    rcases hm with ((((((hm11 | hm12) | hm21) | hm22) | hm23) | hm32) | hm33)
    · exact absurd (mem_sing_eq hm11 hw_sing) hz₂w
    · exact absurd (mem_sing_eq hm12 hD12 ▸ hvz₂).symm
        (not_adj_triple_layers hNx2 hv_L hx1_L hx3_L hu_L)
    · exact absurd (mem_sing_eq hm21 hy₂_sing ▸ hvz₂).symm
        (not_adj_triple_layers hNy₂ hv_L hx0_L hy₃_L hu₁_L)
    · exact absurd (mem_sing_eq hm22 hv_sing) (G.ne_of_adj hvz₂).symm
    · rcases mem_pair_or hm23 hD23 with rfl | rfl
      exacts [absurd hvz₂.symm (not_adj_triple_layers hNu hv_L hx2_L hx3_L hz₁33),
        absurd hvz₂.symm (not_adj_triple_layers hNx3 hv_L hx2_L hx4_L hu_L)]
    · rcases mem_pair_or hm32 hD32_eq with rfl | rfl
      exacts [absurd hvz₂.symm (not_adj_triple_layers hNy₃ hv_L hy₂_L hy₄_L hu₁_L),
        absurd hvz₂.symm (not_adj_triple_layers hNu₁ hv_L hy₂_L hy₃_L hz₁33)]
    · exact hm33
  have hz₁z₂ : z₁ ≠ z₂ := fun h ↦ hz₁v (h ▸ hvz₂.symm)
  have hD33_tri : distLayer G (x 1) (x 0) 3 3 = {z, z₁, z₂} := by
    refine Set.Subset.antisymm ?_ (by rintro a (rfl | rfl | rfl); exacts [hz33, hz₁33, hz₂33])
    intro a ha
    obtain ⟨p, hap, hp22 | hp23⟩ := pred_diag_left hconn h01.symm 3 2 (by decide) rfl ha
    · have hmem : a ∈ G.neighborSet v := mem_sing_eq hp22 hv_sing ▸ hap.symm; rw [hNv] at hmem
      rcases hmem with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer ha hw_L), .inl rfl, .inr (.inr rfl)]
    · rcases mem_pair_or hp23 hD23 with rfl | rfl
      exacts [.inr (.inl (adj_eq_third_of_triple_layers hNu hap.symm ha hx2_L hx3_L)),
        absurd hap.symm (not_adj_triple_layers hNx3 ha hx2_L hx4_L hu_L)]
  have h33_card : (distLayer G (x 1) (x 0) 3 3).ncard = 3 := by
    rw [hD33_tri, Set.ncard_insert_of_notMem (by simp [hz₁z.symm, hz₂z.symm]),
      Set.ncard_pair hz₁z₂]
  obtain ⟨t, ht44⟩ :=
    exists_d44_of_d33_card_three hreg hdiam hndb h01.symm hw_sing hv_sing h33_card
  obtain ⟨s, hts, hs_in⟩ := pred_diag_left hconn h01.symm 4 3 (by decide) rfl ht44
  have h_branch : (G.Adj t (x 4) ∨ G.Adj t z₁) ∨ (G.Adj t z ∨ G.Adj t z₂) := by
    rcases hs_in with hs33 | hs34
    · rcases mem_triple_or hs33 hD33_tri with rfl | rfl | rfl
      exacts [.inr (.inl hts), .inl (.inr hts), .inr (.inr hts)]
    · exact .inl (.inl (mem_sing_eq hs34 hD34 ▸ hts))
  rcases h_branch with htx4_z1 | htz_z2
  · have hz₁_2 := dist_le_two_of_adj_adj hconn huz₁.symm hu2
    have ht_2 : G.dist t (x 2) ≤ 3 := by
      rcases htx4_z1 with htx4 | htz1
      · have := geo_dist hx 4 2 (by omega) (by omega)
        have := adj_dist_le_add hconn htx4 (c := x 2); omega
      · have := adj_dist_le_add hconn htz1 (c := x 2); omega
    exact closerSet_two_one_six_absurd hndb hdiam hx (by omega)
      (hconn.mem_closerSet_iff.mpr (by have := (mem_distLayer.mp hz₁33).1; omega))
      (hconn.mem_closerSet_iff.mpr (by have := (mem_distLayer.mp ht44).1; omega))
      (notMem_of_layers4 hz₁33 hx2_L hx3_L hx4_L hu_L)
      (notMem_of_layers4 ht44 hx2_L hx3_L hx4_L hu_L) (ne_of_mem_distLayer hz₁33 ht44)
  · have hvzw := dist_le_two_of_adj_adj hconn hvz.symm hwv.symm
    have hvz2w := dist_le_two_of_adj_adj hconn hvz₂.symm hwv.symm
    have ht_w : G.dist t w ≤ 3 := by
      rcases htz_z2 with htz | htz2
      · have := adj_dist_le_add hconn htz (c := w); omega
      · have := adj_dist_le_add hconn htz2 (c := w); omega
    exact closerSet_w_x0_six_absurd hconn hndb hw0 hw_L hv_L hwv hz33 hz₂33 hz₂z.symm
      (by have := geo_dist hx 4 0 (by omega) (by omega); omega)
      (by have := (mem_distLayer.mp ht44).2; omega) (ne_of_mem_distLayer hx4_L ht44)
      hvzw hvz2w (by rw [G.dist_comm]; exact hwx4_3.le) ht_w

end Papers.arxiv_2105_10655
