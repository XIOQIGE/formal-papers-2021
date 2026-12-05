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

public import Papers.arxiv_2105_10655.CubicDiamFour
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.IntervalCases

/-!
# Triangle-Freeness and Impossibility of Diameter Four for Cubic NDB Graphs

This module formalizes Propositions 5.4 and 5.5 of Section 5.1 of Blas Fernández, Štefko Miklavič,
and Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1),
under standard Lean axioms: every finite 3-regular nicely distance-balanced graph of diameter 4
and index 5 has empty `distLayer G a b 1 1` along every edge (`G.CliqueFree 3`), and therefore no
finite 3-regular nicely distance-balanced graph of diameter `d ≥ 3` and index `d + 1` can have
`d = 4`.

## Main declarations

- `Papers.arxiv_2105_10655.distLayer_one_one_eq_empty_of_diam_eq_four`
- `Papers.arxiv_2105_10655.prop_5_4_cliqueFree_three`
- `Papers.arxiv_2105_10655.prop_5_5_diam_ne_four`

## Source correspondence

- Proposition 5.4 (``): `distLayer_one_one_eq_empty_of_diam_eq_four` and
  `prop_5_4_cliqueFree_three`.
- Proposition 5.5 (``): `prop_5_5_diam_ne_four`.

## Formalization Notes

None. (In the proof of Proposition 5.5, `$u_2$` in `$W_{z_1, x_4} = \{z_1, w_1, v_1, u_2, x_0\}$`
on line 1050 of the source refers to `$u_1$`.)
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

private lemma geo4_layers {G : SimpleGraph V} (hconn : G.Connected) {x : ℕ → V}
    (hx : IsGeodesicOfLength G 4 x) :
    x 0 ∈ distLayer G (x 1) (x 0) 1 0 ∧ x 1 ∈ distLayer G (x 1) (x 0) 0 1 ∧
    x 2 ∈ distLayer G (x 1) (x 0) 1 2 ∧ x 3 ∈ distLayer G (x 1) (x 0) 2 3 ∧
    x 4 ∈ distLayer G (x 1) (x 0) 3 4 :=
  ⟨distLayer_one_zero hconn (hx.adj (i := 0) (by decide)).symm ▸ Set.mem_singleton (x 0),
   distLayer_zero_one hconn (hx.adj (i := 0) (by decide)).symm ▸ Set.mem_singleton (x 1),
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

private lemma ncard_four_eq {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]),
    Set.ncard_insert_of_notMem (by simp [*]), Set.ncard_pair hcd]

private lemma ncard_five_eq {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : ({a, b, c, d, e} : Set V).ncard = 5 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]), ncard_four_eq hbc hbd hbe hcd hce hde]

private lemma closerSet_six_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (h1 : v₁ ∈ G.closerSet a b) (h2 : v₂ ∈ G.closerSet a b)
    (h3 : v₃ ∈ G.closerSet a b) (h4 : v₄ ∈ G.closerSet a b) (h5 : v₅ ∈ G.closerSet a b)
    (h6 : v₆ ∈ G.closerSet a b)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆) : False := by
  have hsub : ({v₁, v₂, v₃, v₄, v₅, v₆} : Set V) ⊆ G.closerSet a b := by
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl); exacts [h1, h2, h3, h4, h5, h6]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [*]),
    ncard_five_eq h23 h24 h25 h26 h34 h35 h36 h45 h46 h56, hndb.ncard_closerSet_eq hab] at hle
  omega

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

private lemma mem_sing_eq {a b : V} {s : Set V} (ha : a ∈ s) (hs : s = {b}) :
    a = b := by rwa [hs] at ha
private lemma mem_pair_or {a b c : V} {s : Set V} (ha : a ∈ s) (hs : s = {b, c}) :
    a = b ∨ a = c := by rwa [hs] at ha
private lemma mem_empty_false {a : V} {s : Set V} (ha : a ∈ s) (hs : s = ∅) :
    False := by rw [hs] at ha; exact ha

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

private lemma not_adj_of_neighborSet_eq {G : SimpleGraph V} {u a b c q : V}
    (hN : G.neighborSet u = {a, b, c}) (hqa : q ≠ a) (hqb : q ≠ b) (hqc : q ≠ c) :
    ¬ G.Adj u q := fun huq ↦ by
  have hmem : q ∈ G.neighborSet u := huq; rw [hN] at hmem
  rcases hmem with rfl | rfl | rfl; exacts [hqa rfl, hqb rfl, hqc rfl]

private lemma not_adj_triple_layers {G : SimpleGraph V} {u a b c q u0 v0 : V}
    {iq jq ia ja ib jb ic jc : ℤ} (hN : G.neighborSet u = {a, b, c})
    (hq : q ∈ distLayer G u0 v0 iq jq) (ha : a ∈ distLayer G u0 v0 ia ja)
    (hb : b ∈ distLayer G u0 v0 ib jb) (hc : c ∈ distLayer G u0 v0 ic jc) (huq : G.Adj u q)
    (hne : (iq, jq) ≠ (ia, ja) ∧ (iq, jq) ≠ (ib, jb) ∧ (iq, jq) ≠ (ic, jc) := by decide) :
    False :=
  not_adj_of_neighborSet_eq hN (ne_of_mem_distLayer hq ha hne.1)
    (ne_of_mem_distLayer hq hb hne.2.1) (ne_of_mem_distLayer hq hc hne.2.2) huq

private lemma closerSet_six_distinct_layers_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b u0 v0 : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ i₅ j₅ i₆ j₆ : ℤ}
    (hv₁ : v₁ ∈ distLayer G u0 v0 i₁ j₁) (hv₂ : v₂ ∈ distLayer G u0 v0 i₂ j₂)
    (hv₃ : v₃ ∈ distLayer G u0 v0 i₃ j₃) (hv₄ : v₄ ∈ distLayer G u0 v0 i₄ j₄)
    (hv₅ : v₅ ∈ distLayer G u0 v0 i₅ j₅) (hv₆ : v₆ ∈ distLayer G u0 v0 i₆ j₆)
    (h1 : v₁ ∈ G.closerSet a b) (h2 : v₂ ∈ G.closerSet a b)
    (h3 : v₃ ∈ G.closerSet a b) (h4 : v₄ ∈ G.closerSet a b)
    (h5 : v₅ ∈ G.closerSet a b) (h6 : v₆ ∈ G.closerSet a b)
    (hne : (i₁, j₁) ≠ (i₂, j₂) ∧ (i₁, j₁) ≠ (i₃, j₃) ∧ (i₁, j₁) ≠ (i₄, j₄) ∧
      (i₁, j₁) ≠ (i₅, j₅) ∧ (i₁, j₁) ≠ (i₆, j₆) ∧ (i₂, j₂) ≠ (i₃, j₃) ∧
      (i₂, j₂) ≠ (i₄, j₄) ∧ (i₂, j₂) ≠ (i₅, j₅) ∧ (i₂, j₂) ≠ (i₆, j₆) ∧
      (i₃, j₃) ≠ (i₄, j₄) ∧ (i₃, j₃) ≠ (i₅, j₅) ∧ (i₃, j₃) ≠ (i₆, j₆) ∧
      (i₄, j₄) ≠ (i₅, j₅) ∧ (i₄, j₄) ≠ (i₆, j₆) ∧ (i₅, j₅) ≠ (i₆, j₆) := by decide) :
    False := by
  rcases hne with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  exact closerSet_six_absurd hndb hab h1 h2 h3 h4 h5 h6
    (ne_of_mem_distLayer hv₁ hv₂ h12) (ne_of_mem_distLayer hv₁ hv₃ h13)
    (ne_of_mem_distLayer hv₁ hv₄ h14) (ne_of_mem_distLayer hv₁ hv₅ h15)
    (ne_of_mem_distLayer hv₁ hv₆ h16) (ne_of_mem_distLayer hv₂ hv₃ h23)
    (ne_of_mem_distLayer hv₂ hv₄ h24) (ne_of_mem_distLayer hv₂ hv₅ h25)
    (ne_of_mem_distLayer hv₂ hv₆ h26) (ne_of_mem_distLayer hv₃ hv₄ h34)
    (ne_of_mem_distLayer hv₃ hv₅ h35) (ne_of_mem_distLayer hv₃ hv₆ h36)
    (ne_of_mem_distLayer hv₄ hv₅ h45) (ne_of_mem_distLayer hv₄ hv₆ h46)
    (ne_of_mem_distLayer hv₅ hv₆ h56)

private lemma ncard_eq_two_of_mem [Finite V] {S : Set V} (h2 : S.ncard = 2) {a : V}
    (ha : a ∈ S) : ∃ b : V, b ≠ a ∧ S = {a, b} := by
  have hs1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), h2, Set.ncard_singleton]
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hs1
  have hbm : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  refine ⟨b, hbm.2, Set.Subset.antisymm (fun x hx ↦ ?_) ?_⟩
  · by_cases hxa : x = a; · exact .inl hxa
    exact .inr (Set.mem_singleton_iff.mp (hb ▸ ⟨hx, hxa⟩))
  · rintro x (rfl | rfl); exacts [ha, hbm.1]

private lemma distLayer_one_one_eq_empty_of_four_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b p : V} (hab : G.Adj a b)
    (hp : p ∈ distLayer G a b 4 3) : distLayer G a b 1 1 = ∅ := by
  have hconn := hndb.connected; have hpm := mem_distLayer.mp hp
  have hbp : G.dist b p = 3 := by rw [G.dist_comm]; omega
  obtain ⟨z, hz, hz0, hz3⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hbp
  let x : ℕ → V := fun | 0 => a | i + 1 => z i
  have hx : IsGeodesicOfLength G 4 x := isGeodesicOfLength_iff.mpr ⟨fun i hi ↦ by
    cases i with | zero => simpa [x, hz0] using hab | succ k => exact hz.adj (by omega),
    by
      have h4 : G.dist a p = 4 := by rw [G.dist_comm]; exact_mod_cast hpm.1
      simpa [x, hz3] using h4⟩
  have h2 := two_le_geodesicExtraLevel hndb hdiam hx
  have hle := geodesicExtraLevel_le_diam hndb hdiam (x := x)
  have hne4 := prop_5_2_ell_ne_four hreg hdiam hndb hx
  have hne3 := prop_5_3_ell_ne_three hreg hdiam hndb hx
  have h12 := ncard_distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx (by omega)
  have hdeg := (degree_eq_one_add_ncard_distLayer hreg hab).2
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := hz0
  rw [hx0, hx1, distLayer_comm G a b 2 1] at h12
  exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)

end Helpers

/-- **Proposition 5.4 (layer form)** (``): In a finite `3`-regular nicely
distance-balanced graph of diameter `4` and index `5`, every edge `a ~ b` has no common
neighbors (`distLayer G a b 1 1 = ∅`). -/
theorem distLayer_one_one_eq_empty_of_diam_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = 4) (hndb : G.IsNicelyDistanceBalancedWith 5) {a b : V}
    (hab : G.Adj a b) : distLayer G a b 1 1 = ∅ := by
  by_cases h43 : (distLayer G a b 4 3).Nonempty ∨ (distLayer G a b 3 4).Nonempty
  · rcases h43 with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact distLayer_one_one_eq_empty_of_four_three hreg hdiam hndb hab hp
    · rw [← distLayer_comm] at hp ⊢
      exact distLayer_one_one_eq_empty_of_four_three hreg hdiam hndb hab.symm hp
  · push Not at h43; rcases h43 with ⟨h43_emp, h34_emp⟩
    by_contra h11_ne
    have hconn := hndb.connected
    have h11_pos : 0 < (distLayer G a b 1 1).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr h11_ne)
    have hdeg := (degree_eq_one_add_ncard_distLayer hreg hab).1
    have h23_le : (distLayer G a b 2 3).ncard ≤ 2 := by
      by_cases h12_emp : distLayer G a b 1 2 = ∅
      · have h23_emp : distLayer G a b 2 3 = ∅ := by
          ext w; simp only [Set.mem_empty_iff_false, iff_false]; intro hw
          rw [← distLayer_comm] at hw
          obtain ⟨y, -, hy⟩ := pred_off_diag_right hconn hab.symm 3 2 1 (by omega) rfl rfl hw
          rw [distLayer_comm, h12_emp] at hy; exact hy
        rw [h23_emp, Set.ncard_empty]; omega
      · have h12_pos : 0 < (distLayer G a b 1 2).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr h12_emp)
        obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (show (distLayer G a b 1 2).ncard = 1 by omega)
        have hy_L : y ∈ distLayer G a b 1 2 := hy ▸ Set.mem_singleton y
        have hay : G.Adj a y :=
          (dist_eq_one_iff_adj.mp (by have := (mem_distLayer.mp hy_L).1; omega)).symm
        have hsub : distLayer G a b 2 3 ⊆ G.neighborSet y \ {a} := fun w hw ↦ by
          rw [← distLayer_comm] at hw
          obtain ⟨p, hwp, hp⟩ := pred_off_diag_right hconn hab.symm 3 2 1 (by omega) rfl rfl hw
          rw [distLayer_comm] at hp
          exact ⟨mem_sing_eq hp hy ▸ hwp.symm, fun h ↦ by
            rw [← distLayer_comm] at hw; have hwm := mem_distLayer.mp hw; subst h
            rw [SimpleGraph.dist_self] at hwm; omega⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hay.symm),
          (G.ncard_neighborSet y).trans (hreg y), Set.ncard_singleton] at hle; omega
    have hcl := ncard_closerSet_of_diam_eq_four hconn hdiam hab
    rw [h34_emp, Set.ncard_empty, hndb.ncard_closerSet_eq hab] at hcl; omega

/-- **Proposition 5.4** (``): Every finite `3`-regular nicely distance-balanced
graph of diameter `4` and index `5` is triangle-free (`G.CliqueFree 3`). -/
theorem prop_5_4_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hc11 : c ∈ distLayer G a b 1 1 := by
    rw [mem_distLayer]
    exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr (hs.isClique (by simp) (by simp) hac).symm,
      by exact_mod_cast dist_eq_one_iff_adj.mpr (hs.isClique (by simp) (by simp) hbc).symm⟩
  rw [distLayer_one_one_eq_empty_of_diam_eq_four hreg hdiam hndb
    (hs.isClique (by simp) (by simp) hab)] at hc11
  exact hc11

section DiamFourImpossibility

variable {V : Type*}

private lemma triFree_of_diam_four [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := fun hbc ↦ by
  have hc11 : c ∈ distLayer G a b 1 1 := by
    rw [mem_distLayer]
    exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hac.symm,
      by exact_mod_cast dist_eq_one_iff_adj.mpr hbc.symm⟩
  rw [distLayer_one_one_eq_empty_of_diam_eq_four hreg hdiam hndb hab] at hc11; exact hc11

private lemma neighbor_d12_to_d22 {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} {a a' wa : V} (h01 : G.Adj (x 0) (x 1))
    (hD11 : distLayer G (x 1) (x 0) 1 1 = ∅) (hD12 : distLayer G (x 1) (x 0) 1 2 = {a, a'})
    (hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3}) (ha_L : a ∈ distLayer G (x 1) (x 0) 1 2)
    (ha' : ¬ G.Adj a a') (hd21 : ∀ {y : V}, y ∈ distLayer G (x 1) (x 0) 2 1 → ¬ G.Adj a y)
    (hwa : G.Adj a wa) (hwa1 : wa ≠ x 1) (hwa3 : wa ≠ x 3) :
    wa ∈ distLayer G (x 1) (x 0) 2 2 := by
  have hm := lemma_2_1_iii hconn h01.symm (i := 2) (w := a) (by simpa using ha_L) (hwa : wa ∈ _)
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
  rcases hm with (((((hm01 | hm11) | hm12) | hm21) | hm22) | hm23)
  · exact absurd (mem_sing_eq hm01 (distLayer_zero_one hconn h01.symm)) hwa1
  · exact False.elim (mem_empty_false hm11 hD11)
  · rcases mem_pair_or hm12 hD12 with rfl | rfl
    exacts [absurd rfl hwa.ne.symm, absurd hwa ha']
  · exact absurd hwa (hd21 hm21)
  · exact hm22
  · exact absurd (mem_sing_eq hm23 hD23) hwa3

private lemma common_d22_x4_d33 {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x) {u a wa : V}
    (hx0_L : x 0 ∈ distLayer G (x 1) (x 0) 1 0) (hx1_L : x 1 ∈ distLayer G (x 1) (x 0) 0 1)
    (hx2_L : x 2 ∈ distLayer G (x 1) (x 0) 1 2) (hx3_L : x 3 ∈ distLayer G (x 1) (x 0) 2 3)
    (hu_L : u ∈ distLayer G (x 1) (x 0) 1 2)
    (hW34 : G.closerSet (x 3) (x 4) = {x 3, x 2, x 1, x 0, u})
    (hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3}) (hwa_L : wa ∈ distLayer G (x 1) (x 0) 2 2)
    (hawa : G.Adj a wa) (ha3 : G.Adj a (x 3)) (hnw3 : ¬ G.Adj wa (x 3)) :
    ∃ c ∈ distLayer G (x 1) (x 0) 3 3, G.Adj wa c ∧ G.Adj (x 4) c := by
  have hwam := mem_distLayer.mp hwa_L
  have hwx4 : G.dist wa (x 4) = 2 := by
    have hw3 := dist_le_two_of_adj_adj hconn hawa.symm ha3
    have hnot : wa ∉ G.closerSet (x 3) (x 4) :=
      hW34 ▸ notMem_of_layers5 hwa_L hx3_L hx2_L hx1_L hx0_L hu_L
    rw [hconn.mem_closerSet_iff] at hnot
    have htri' := hconn.dist_triangle (u := x 0) (v := wa) (w := x 4)
    rw [G.dist_comm (u := x 0) (v := wa), G.dist_comm (u := x 0) (v := x 4),
      geo_dist hx 4 0 (by omega) (by omega)] at htri'; omega
  obtain ⟨c, hwac, hx4c⟩ := exists_commonNeighbor_of_dist_eq_two hconn wa (x 4) hwx4
  refine ⟨c, ?_, hwac, hx4c⟩
  have := adj_dist_le_add hconn hwac.symm (c := x 0)
  have := adj_dist_le_add hconn hwac.symm (c := x 1)
  have ht0 := hconn.dist_triangle (u := x 4) (v := c) (w := x 0)
  have ht1 := hconn.dist_triangle (u := x 4) (v := c) (w := x 1)
  rw [dist_eq_one_iff_adj.mpr hx4c] at ht0 ht1
  rw [geo_dist hx 4 0 (by omega) (by omega)] at ht0
  rw [geo_dist hx 4 1 (by omega) (by omega)] at ht1
  by_contra hnot; rw [mem_distLayer] at hnot
  have hc23 : c ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
  exact hnw3 (mem_sing_eq hc23 hD23 ▸ hwac)

private lemma closerSet_d33_x4_eq [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hndb : G.IsNicelyDistanceBalancedWith 5) {x : ℕ → V} (hx : IsGeodesicOfLength G 4 x)
    {c wc vc yc : V} (hc : c ∈ distLayer G (x 1) (x 0) 3 3)
    (hwc : wc ∈ distLayer G (x 1) (x 0) 2 2) (hvc : vc ∈ distLayer G (x 1) (x 0) 3 2)
    (hyc : yc ∈ distLayer G (x 1) (x 0) 2 1) (hx0 : x 0 ∈ distLayer G (x 1) (x 0) 1 0)
    (hx4c : G.Adj (x 4) c) (hcwc : G.Adj c wc) (hcvc : G.Adj c vc) (hwcyc : G.Adj wc yc) :
    G.closerSet c (x 4) = {c, wc, vc, yc, x 0} :=
  closerSet_eq_five_set hndb hx4c.symm (by
    have h04 := geo_dist hx 4 0 (by omega) (by omega)
    have hcm := mem_distLayer.mp hc; have hwcm := mem_distLayer.mp hwc
    have hvcm := mem_distLayer.mp hvc; have hycm := mem_distLayer.mp hyc
    rintro a (rfl | ha | ha | ha | rfl)
    · exact self_mem_closerSet_of_ne hx4c.symm.ne
    · rw [ha, hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hcwc.symm]
      have := hconn.dist_triangle (u := x 0) (v := wc) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := wc), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    · rw [ha, hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hcvc.symm]
      have := hconn.dist_triangle (u := x 0) (v := vc) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := vc), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    · rw [ha, hconn.mem_closerSet_iff]
      have := dist_le_two_of_adj_adj hconn hwcyc.symm hcwc.symm
      have := hconn.dist_triangle (u := x 0) (v := yc) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := yc), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    · rw [hconn.mem_closerSet_iff, G.dist_comm (u := x 0) (v := c),
        G.dist_comm (u := x 0) (v := x 4)]; omega)
    (ne_of_mem_distLayer hc hwc) (ne_of_mem_distLayer hc hvc) (ne_of_mem_distLayer hc hyc)
    (ne_of_mem_distLayer hc hx0) (ne_of_mem_distLayer hwc hvc) (ne_of_mem_distLayer hwc hyc)
    (ne_of_mem_distLayer hwc hx0) (ne_of_mem_distLayer hvc hyc) (ne_of_mem_distLayer hvc hx0)
    (ne_of_mem_distLayer hyc hx0)

private lemma prop_5_5_case1_absurd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 2)
    (hux3 : G.Adj (geodesicExtraVert G 4 x) (x 3)) : False := by
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected
  have htri := @triFree_of_diam_four V _ G _ hreg hdiam hndb
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by decide)
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide)
  obtain ⟨hx0_L, hx1_L, hx2_L, hx3_L, hx4_L⟩ := geo4_layers hconn hx
  have hu_L : u ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa [hℓ] using geodesicExtraVert_mem_distLayer hndb hdiam hx
  have hu1 : G.Adj (x 1) u := (adj_x_one_geodesicExtraVert_iff hndb hdiam hx).mpr hℓ
  have hu_ne : ∀ i ≤ 4, u ≠ x i := fun i hi ↦ geodesicExtraVert_ne_x hndb hdiam hx hi
  have hD11 : distLayer G (x 1) (x 0) 1 1 = ∅ :=
    distLayer_one_one_eq_empty_of_diam_eq_four hreg hdiam hndb h01.symm
  have hD12 := distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ
  have hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
      (by omega)
  have hD34 : distLayer G (x 1) (x 0) 3 4 = {x 4} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 4) (by omega) (by omega)
      (by omega)
  have hNx1 : G.neighborSet (x 1) = {x 0, x 2, u} :=
    neighborSet_eq_triple hreg h01.symm h12 hu1 (geo_ne hx)
      (hu_ne 0 (by omega)).symm (hu_ne 2 (by omega)).symm
  have hNx3 : G.neighborSet (x 3) = {x 2, x 4, u} :=
    neighborSet_eq_triple hreg h23.symm h34 hux3.symm (geo_ne hx)
      (hu_ne 2 (by omega)).symm (hu_ne 4 le_rfl).symm
  have hu_cl34 : u ∈ G.closerSet (x 3) (x 4) := by
    rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hux3]
    have := geo_dist hx 4 0 (by omega) (by omega)
    have htri' := hconn.dist_triangle (u := x 0) (v := u) (w := x 4)
    rw [G.dist_comm (u := x 0) (v := u), G.dist_comm (u := x 0) (v := x 4),
      geodesicExtraVert_dist_zero, hℓ] at htri'; omega
  have hW34 : G.closerSet (x 3) (x 4) = {x 3, x 2, x 1, x 0, u} :=
    closerSet_eq_five_set hndb h34 (by
      rintro v (rfl | rfl | rfl | rfl | rfl)
      exacts [self_mem_closerSet_of_ne h34.ne, hx.mem_closerSet_pred_diam (by omega) (by omega),
        hx.mem_closerSet_pred_diam (by omega) (by omega),
        hx.mem_closerSet_pred_diam (by omega) (by omega), hu_cl34])
      (geo_ne hx) (geo_ne hx) (geo_ne hx) (hu_ne 3 (by omega)).symm (geo_ne hx) (geo_ne hx)
      (hu_ne 2 (by omega)).symm (geo_ne hx) (hu_ne 1 (by omega)).symm (hu_ne 0 (by omega)).symm
  have hd21_props : ∀ {y : V}, y ∈ distLayer G (x 1) (x 0) 2 1 →
      ¬ G.Adj (x 2) y ∧ ¬ G.Adj u y ∧ 3 ≤ G.dist y (x 3) := fun {y} hy ↦ by
    have hym := mem_distLayer.mp hy; have h04 := geo_dist hx 4 0 (by omega) (by omega)
    have hnot : y ∉ G.closerSet (x 3) (x 4) :=
      hW34 ▸ notMem_of_layers5 hy hx3_L hx2_L hx1_L hx0_L hu_L
    have h2n : ∀ {a : V}, G.Adj a (x 3) → ¬ G.Adj a y := fun ha3 hay ↦ hnot (by
      rw [hconn.mem_closerSet_iff]
      have := dist_le_two_of_adj_adj hconn hay.symm ha3
      have := hconn.dist_triangle (u := x 0) (v := y) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := y), G.dist_comm (u := x 0) (v := x 4)] at this; omega)
    have hnx2 := h2n h23; have hnu := h2n hux3
    refine ⟨hnx2, hnu, three_le_dist_of_not_adj hconn y (x 3)
      (ne_of_mem_distLayer hy hx3_L) (fun hy3 ↦ by
        have := adj_dist_le_add hconn hy3.symm (c := x 0)
        have := geo_dist hx 3 0 (by omega) (by omega); omega) fun p hyp hp3 ↦ ?_⟩
    have hpN : p ∈ G.neighborSet (x 3) := hp3; rw [hNx3] at hpN
    rcases hpN with rfl | rfl | rfl
    · exact hnx2 hyp.symm
    · have := adj_dist_le_add hconn hyp.symm (c := x 0); omega
    · exact hnu hyp.symm
  obtain ⟨w, hx2w, hwx1, hwx3, hNx2⟩ := exists_third_neighbor hreg h12.symm h23 (geo_ne hx)
  have hw_L : w ∈ distLayer G (x 1) (x 0) 2 2 :=
    neighbor_d12_to_d22 hconn h01 hD11 (hD12.trans (Set.pair_comm u (x 2))) hD23 hx2_L
      (htri h12 hu1) (fun hy ↦ (hd21_props hy).1) hx2w hwx1 hwx3
  obtain ⟨y₂, hwy₂, hy₂0⟩ := exists_adj_dist_sub_one hconn w (x 0)
    (ne_of_mem_distLayer hw_L hx0_L)
  have hy₂_L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := by
    have hwm := mem_distLayer.mp hw_L
    have h0' := adj_dist_le_add hconn h01.symm (c := y₂)
    have h1_ne0 : G.dist y₂ (x 1) ≠ 0 := fun h ↦ by
      rw [hconn.dist_eq_zero_iff.mp h] at hwy₂
      rw [dist_eq_one_iff_adj.mpr hwy₂] at hwm; omega
    have h1_ne1 : G.dist y₂ (x 1) ≠ 1 := fun h ↦ by
      have hy₂11 : y₂ ∈ distLayer G (x 1) (x 0) 1 1 := mem_distLayer.mpr ⟨by omega, by omega⟩
      exact mem_empty_false hy₂11 hD11
    rw [G.dist_comm (u := x 1) (v := y₂), G.dist_comm (u := x 0) (v := y₂)] at h0'
    have := adj_dist_le_add hconn hwy₂.symm (c := x 1); rw [mem_distLayer]; omega
  have hD21_card : (distLayer G (x 1) (x 0) 2 1).ncard = 2 := by
    rw [← lemma_2_2 hreg h01.symm, hD12, Set.ncard_pair (hu_ne 2 (by omega))]
  obtain ⟨u₁, hu₁y₂, hD21⟩ := ncard_eq_two_of_mem hD21_card hy₂_L
  have hu₁_L : u₁ ∈ distLayer G (x 1) (x 0) 2 1 := hD21 ▸ Set.mem_insert_of_mem y₂ rfl
  have hy₂m := mem_distLayer.mp hy₂_L; have hu₁m := mem_distLayer.mp hu₁_L
  have hy₂0_adj : G.Adj (x 0) y₂ := (dist_eq_one_iff_adj.mp (by omega)).symm
  have hu₁0_adj : G.Adj (x 0) u₁ := (dist_eq_one_iff_adj.mp (by omega)).symm
  obtain ⟨z, hz_L, hwz, hx4z⟩ := common_d22_x4_d33 hconn hx hx0_L hx1_L hx2_L hx3_L hu_L hW34
    hD23 hw_L hx2w h23 (htri hx2w h23)
  have hNw : G.neighborSet w = {x 2, y₂, z} :=
    neighborSet_eq_triple hreg hx2w.symm hwy₂ hwz (ne_of_mem_distLayer hx2_L hy₂_L)
      (ne_of_mem_distLayer hx2_L hz_L) (ne_of_mem_distLayer hy₂_L hz_L)
  obtain ⟨w₁, huw₁, hw₁x1, hw₁x3, hNu⟩ :=
    exists_third_neighbor hreg hu1.symm hux3 (geo_ne hx)
  have hw₁_L : w₁ ∈ distLayer G (x 1) (x 0) 2 2 :=
    neighbor_d12_to_d22 hconn h01 hD11 hD12 hD23 hu_L (htri hu1 h12)
      (fun hy ↦ (hd21_props hy).2.1) huw₁ hw₁x1 hw₁x3
  have hw₁w : w₁ ≠ w := fun h ↦ not_adj_of_neighborSet_eq hNw (hu_ne 2 (by omega))
    (ne_of_mem_distLayer hu_L hy₂_L) (ne_of_mem_distLayer hu_L hz_L) (h ▸ huw₁).symm
  have hW23 : G.closerSet (x 2) (x 3) = {x 2, x 1, x 0, w, y₂} :=
    closerSet_eq_five_set hndb h23 (by
      rintro a (rfl | rfl | rfl | ha | ha)
      · exact self_mem_closerSet_of_ne h23.ne
      · rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr h12,
          hx.dist_eq (by omega) (by omega)]; omega
      · rw [hconn.mem_closerSet_iff, G.dist_comm (u := x 0) (v := x 2),
          G.dist_comm (u := x 0) (v := x 3), geo_dist hx 2 0 (by omega) (by omega),
          geo_dist hx 3 0 (by omega) (by omega)]; omega
      · rw [ha, hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hx2w.symm]
        have hpos : 0 < G.dist w (x 3) := Nat.pos_of_ne_zero fun h ↦
          ne_of_mem_distLayer hw_L hx3_L (by decide) (hconn.dist_eq_zero_iff.mp h)
        have hne1 : G.dist w (x 3) ≠ 1 := fun h ↦ htri hx2w h23 (dist_eq_one_iff_adj.mp h)
        omega
      · rw [ha, hconn.mem_closerSet_iff]
        have := dist_le_two_of_adj_adj hconn hwy₂.symm hx2w.symm
        have := (hd21_props hy₂_L).2.2; omega)
      (geo_ne hx) (geo_ne hx) (ne_of_mem_distLayer hx2_L hw_L) (ne_of_mem_distLayer hx2_L hy₂_L)
      (geo_ne hx) (ne_of_mem_distLayer hx1_L hw_L) (ne_of_mem_distLayer hx1_L hy₂_L)
      (ne_of_mem_distLayer hx0_L hw_L) (ne_of_mem_distLayer hx0_L hy₂_L)
      (ne_of_mem_distLayer hw_L hy₂_L)
  have hu₁_not_W23 : u₁ ∉ G.closerSet (x 2) (x 3) := fun h ↦ by
    rw [hW23] at h; rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [absurd rfl (ne_of_mem_distLayer hu₁_L hx2_L),
      absurd rfl (ne_of_mem_distLayer hu₁_L hx1_L),
      absurd rfl (ne_of_mem_distLayer hu₁_L hx0_L),
      absurd rfl (ne_of_mem_distLayer hu₁_L hw_L), hu₁y₂ rfl]
  have hu₁_dist3 : G.dist (x 3) u₁ = 3 := by
    have hnot := hu₁_not_W23; rw [hconn.mem_closerSet_iff] at hnot
    have := adj_dist_le_add hconn h12.symm (c := u₁)
    rw [G.dist_comm (u := x 2) (v := u₁), G.dist_comm (u := x 1) (v := u₁)] at this
    have := (hd21_props hu₁_L).2.2; rw [G.dist_comm (u := x 3) (v := u₁)]; omega
  have hu₁_u2 : G.dist u u₁ = 2 := by
    obtain ⟨p, hx3p, hpu⟩ := exists_adj_dist_sub_one hconn (x 3) u₁
      (ne_of_mem_distLayer hx3_L hu₁_L)
    have hpN : p ∈ G.neighborSet (x 3) := hx3p; rw [hNx3] at hpN
    rcases hpN with rfl | rfl | rfl
    · exact False.elim (hu₁_not_W23 (by
        rw [hconn.mem_closerSet_iff, G.dist_comm (u := u₁) (v := x 2),
          G.dist_comm (u := u₁) (v := x 3)]; omega))
    · have := hconn.dist_triangle (u := x 0) (v := u₁) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := u₁), G.dist_comm (u := x 0) (v := x 4),
        geo_dist hx 4 0 (by omega) (by omega)] at this
      rw [G.dist_comm (u := x 4) (v := u₁)] at hpu; omega
    · omega
  have hw₁u₁ : G.Adj w₁ u₁ := by
    obtain ⟨q, huq, hqu₁⟩ := exists_commonNeighbor_of_dist_eq_two hconn u u₁ hu₁_u2
    have hqN : q ∈ G.neighborSet u := huq; rw [hNu] at hqN
    rcases hqN with rfl | rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr hqu₁] at hu₁m; omega
    · rw [dist_eq_one_iff_adj.mpr hqu₁.symm] at hu₁_dist3; omega
    · exact hqu₁.symm
  obtain ⟨z₁, hz₁_L, hw₁z₁, hx4z₁⟩ := common_d22_x4_d33 hconn hx hx0_L hx1_L hx2_L hx3_L hu_L
    hW34 hD23 hw₁_L huw₁ hux3 (htri huw₁ hux3)
  have hNw₁ : G.neighborSet w₁ = {u, u₁, z₁} :=
    neighborSet_eq_triple hreg huw₁.symm hw₁u₁ hw₁z₁ (ne_of_mem_distLayer hu_L hu₁_L)
      (ne_of_mem_distLayer hu_L hz₁_L) (ne_of_mem_distLayer hu₁_L hz₁_L)
  have hwm := mem_distLayer.mp hw_L; have hw₁m := mem_distLayer.mp hw₁_L
  have common_ww1_absurd : ∀ {c : V}, c ∈ distLayer G (x 1) (x 0) 3 3 → G.Adj (x 4) c →
      G.Adj c w → G.Adj c w₁ → False := fun {c} hc hx4c hcw hcw₁ ↦ by
    have h04 := geo_dist hx 4 0 (by omega) (by omega)
    have hnw4 : 2 ≤ G.dist w (x 4) := by
      have := hconn.dist_triangle (u := x 0) (v := w) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := w), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    have hnw₁4 : 2 ≤ G.dist w₁ (x 4) := by
      have := hconn.dist_triangle (u := x 0) (v := w₁) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := w₁), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    have hny₂4 : 3 ≤ G.dist y₂ (x 4) := by
      have := hconn.dist_triangle (u := x 0) (v := y₂) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := y₂), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    have hnu₁4 : 3 ≤ G.dist u₁ (x 4) := by
      have := hconn.dist_triangle (u := x 0) (v := u₁) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := u₁), G.dist_comm (u := x 0) (v := x 4)] at this; omega
    have hcy₂ := dist_le_two_of_adj_adj hconn hcw hwy₂
    have hcu₁ := dist_le_two_of_adj_adj hconn hcw₁ hw₁u₁
    have hc0 := (mem_distLayer.mp hc).2
    exact closerSet_six_absurd hndb hx4c.symm (self_mem_closerSet_of_ne hx4c.symm.ne)
      (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hcw.symm]; omega))
      (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hcw₁.symm]; omega))
      (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := y₂) (v := c)]; omega))
      (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := u₁) (v := c)]; omega))
      (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := x 0) (v := c),
        G.dist_comm (u := x 0) (v := x 4)]; omega))
      (ne_of_mem_distLayer hc hw_L) (ne_of_mem_distLayer hc hw₁_L)
      (ne_of_mem_distLayer hc hy₂_L) (ne_of_mem_distLayer hc hu₁_L)
      (ne_of_mem_distLayer hc hx0_L) hw₁w.symm
      (ne_of_mem_distLayer hw_L hy₂_L) (ne_of_mem_distLayer hw_L hu₁_L)
      (ne_of_mem_distLayer hw_L hx0_L) (ne_of_mem_distLayer hw₁_L hy₂_L)
      (ne_of_mem_distLayer hw₁_L hu₁_L) (ne_of_mem_distLayer hw₁_L hx0_L)
      hu₁y₂.symm (ne_of_mem_distLayer hy₂_L hx0_L) (ne_of_mem_distLayer hu₁_L hx0_L)
  have hzz₁ : z ≠ z₁ := fun heq ↦ common_ww1_absurd hz_L hx4z hwz.symm (heq ▸ hw₁z₁.symm)
  have hzw₁ : ¬ G.Adj z w₁ := fun h ↦ common_ww1_absurd hz_L hx4z hwz.symm h
  have hz₁w : ¬ G.Adj z₁ w := fun h ↦ common_ww1_absurd hz₁_L hx4z₁ h hw₁z₁.symm
  have hNx4 : G.neighborSet (x 4) = {x 3, z, z₁} :=
    neighborSet_eq_triple hreg h34.symm hx4z hx4z₁ (ne_of_mem_distLayer hx3_L hz_L)
      (ne_of_mem_distLayer hx3_L hz₁_L) hzz₁
  have hD22 : distLayer G (x 1) (x 0) 2 2 = {w, w₁} := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (by rintro a (rfl | rfl); exacts [hw_L, hw₁_L])
    have ham := mem_distLayer.mp ha
    obtain ⟨p, hap, hp1⟩ := exists_adj_dist_sub_one hconn a (x 1) (ne_of_mem_distLayer ha hx1_L)
    have hpN : p ∈ G.neighborSet (x 1) :=
      show G.Adj (x 1) p from (dist_eq_one_iff_adj.mp (by omega)).symm
    rw [hNx1] at hpN
    rcases hpN with rfl | rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr hap] at ham; omega
    · have haN : a ∈ G.neighborSet (x 2) := hap.symm; rw [hNx2] at haN
      rcases haN with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer ha hx1_L),
        absurd rfl (ne_of_mem_distLayer ha hx3_L), .inl rfl]
    · have haN : a ∈ G.neighborSet u := hap.symm; rw [hNu] at haN
      rcases haN with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer ha hx1_L),
        absurd rfl (ne_of_mem_distLayer ha hx3_L), .inr rfl]
  have hD33 : distLayer G (x 1) (x 0) 3 3 = {z, z₁} := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (by rintro a (rfl | rfl); exacts [hz_L, hz₁_L])
    obtain ⟨p, hap, hp22 | hp23⟩ := pred_diag_left hconn h01.symm 3 2 (by decide) rfl ha
    · rcases mem_pair_or hp22 hD22 with hpw | hpw₁
      · have haN : a ∈ G.neighborSet w := (hpw ▸ hap).symm; rw [hNw] at haN
        rcases haN with rfl | rfl | rfl
        exacts [absurd rfl (ne_of_mem_distLayer ha hx2_L),
          absurd rfl (ne_of_mem_distLayer ha hy₂_L), .inl rfl]
      · have haN : a ∈ G.neighborSet w₁ := (hpw₁ ▸ hap).symm; rw [hNw₁] at haN
        rcases haN with rfl | rfl | rfl
        exacts [absurd rfl (ne_of_mem_distLayer ha hu_L),
          absurd rfl (ne_of_mem_distLayer ha hu₁_L), .inr rfl]
    · exfalso
      exact not_adj_triple_layers hNx3 ha hx2_L hx4_L hu_L (mem_sing_eq hp23 hD23 ▸ hap).symm
  have hD44_emp : distLayer G (x 1) (x 0) 4 4 = ∅ := by
    have d44_adj_absurd : ∀ {t c wc yc xc : V}, t ∈ distLayer G (x 1) (x 0) 4 4 →
        c ∈ distLayer G (x 1) (x 0) 3 3 → wc ∈ distLayer G (x 1) (x 0) 2 2 →
        yc ∈ distLayer G (x 1) (x 0) 2 1 → xc ∈ distLayer G (x 1) (x 0) 1 2 →
        G.Adj (x 4) c → G.Adj c t → G.Adj c wc → G.Adj wc yc → G.Adj wc xc →
        G.Adj (x 1) xc → G.Adj (x 0) yc → False :=
      fun {t c wc yc xc} ht hc hwc hyc hxc hx4c hct hcwc hwcyc hwcxc h1xc h0yc ↦ by
        have htm := mem_distLayer.mp ht; have hcm := mem_distLayer.mp hc
        have hcx := dist_le_two_of_adj_adj hconn hcwc hwcxc
        have hcy := dist_le_two_of_adj_adj hconn hcwc hwcyc
        have hxt : 3 ≤ G.dist xc t := by
          have := adj_dist_le_add hconn h1xc (c := t)
          rw [G.dist_comm (u := t) (v := x 1)] at htm; omega
        have hyt : 3 ≤ G.dist yc t := by
          have := adj_dist_le_add hconn h0yc (c := t)
          rw [G.dist_comm (u := t) (v := x 0)] at htm; omega
        have hwt : 2 ≤ G.dist wc t := by
          have hwcm := (mem_distLayer.mp hwc).2
          have := hconn.dist_triangle (u := x 0) (v := wc) (w := t)
          rw [G.dist_comm (u := x 0) (v := wc), G.dist_comm (u := x 0) (v := t)] at this
          omega
        have h4t : 2 ≤ G.dist (x 4) t := by
          have hne : x 4 ≠ t := ne_of_mem_distLayer hx4_L ht
          have h0 : G.dist (x 4) t ≠ 0 := fun h ↦ hne (hconn.dist_eq_zero_iff.mp h)
          have h1 : G.dist (x 4) t ≠ 1 := fun h ↦
            not_adj_triple_layers hNx4 ht hx3_L hz_L hz₁_L (dist_eq_one_iff_adj.mp h)
          omega
        exact closerSet_six_distinct_layers_absurd hndb hct hc hwc hx4_L hxc hyc hx0_L
          (self_mem_closerSet_of_ne hct.ne)
          (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hcwc.symm]; omega))
          (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hx4c]; omega))
          (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := xc) (v := c)]; omega))
          (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := yc) (v := c)]; omega))
          (hconn.mem_closerSet_iff.mpr (by rw [G.dist_comm (u := x 0) (v := c),
            G.dist_comm (u := x 0) (v := t)]; omega))
    ext t; simp only [Set.mem_empty_iff_false, iff_false]; intro ht
    obtain ⟨s, hts, hs33 | hs34⟩ := pred_diag_left hconn h01.symm 4 3 (by decide) rfl ht
    · rcases mem_pair_or hs33 hD33 with rfl | rfl
      · exact d44_adj_absurd ht hz_L hw_L hy₂_L hx2_L hx4z hts.symm hwz.symm hwy₂ hx2w.symm
          h12 hy₂0_adj
      · exact d44_adj_absurd ht hz₁_L hw₁_L hu₁_L hu_L hx4z₁ hts.symm hw₁z₁.symm hw₁u₁ huw₁.symm
          hu1 hu₁0_adj
    · exact not_adj_triple_layers hNx4 ht hx3_L hz_L hz₁_L (mem_sing_eq hs34 hD34 ▸ hts).symm
  have d33_no_d43 : ∀ {a wa za q : V}, a ∈ distLayer G (x 1) (x 0) 1 2 →
      wa ∈ distLayer G (x 1) (x 0) 2 2 → za ∈ distLayer G (x 1) (x 0) 3 3 →
      q ∈ distLayer G (x 1) (x 0) 4 3 → G.Adj (x 1) a → G.Adj a (x 3) → G.Adj a wa →
      G.Adj wa za → G.Adj za q → False :=
    fun {a wa za q} ha hwa hza hq h1a ha3 hawa hwaza hzaq ↦ by
      have h4a := dist_le_two_of_adj_adj hconn h34.symm ha3.symm
      have hza_d := dist_le_two_of_adj_adj hconn hwaza.symm hawa.symm
      have hqa : G.dist q a ≤ 3 := by
        have := adj_dist_le_add hconn hzaq.symm (c := a); omega
      have h31 := (mem_distLayer.mp hx3_L).1; have h41 := (mem_distLayer.mp hx4_L).1
      have hw1 := (mem_distLayer.mp hwa).1; have hz1 := (mem_distLayer.mp hza).1
      have hq1 := (mem_distLayer.mp hq).1
      exact closerSet_six_distinct_layers_absurd hndb h1a.symm ha hx3_L hx4_L hwa hza hq
        (self_mem_closerSet_of_ne h1a.symm.ne)
        (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr ha3.symm]; omega))
        (hconn.mem_closerSet_iff.mpr (by omega))
        (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hawa.symm]; omega))
        (hconn.mem_closerSet_iff.mpr (by omega)) (hconn.mem_closerSet_iff.mpr (by omega))
  obtain ⟨v, hzv, hvw, hvx4, hNz⟩ :=
    exists_third_neighbor hreg hwz.symm hx4z.symm (ne_of_mem_distLayer hw_L hx4_L)
  have hv_L : v ∈ distLayer G (x 1) (x 0) 3 2 := by
    have hm := lemma_2_1_ii hconn h01.symm (i := 3) (w := z) hz_L (hzv : v ∈ _)
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
    rcases hm with ((((((hm22 | hm23) | hm32) | hm33) | hm34) | hm43) | hm44)
    · rcases mem_pair_or hm22 hD22 with rfl | rfl
      exacts [absurd rfl hvw, absurd hzv hzw₁]
    · exact False.elim (htri hx4z h34.symm (mem_sing_eq hm23 hD23 ▸ hzv))
    · exact hm32
    · rcases mem_pair_or hm33 hD33 with rfl | rfl
      exacts [absurd rfl hzv.ne.symm, absurd hzv (htri hx4z hx4z₁)]
    · exact absurd (mem_sing_eq hm34 hD34) hvx4
    · exact False.elim (d33_no_d43 hx2_L hw_L hz_L hm43 h12 h23 hx2w hwz hzv)
    · exact False.elim (mem_empty_false hm44 hD44_emp)
  obtain ⟨v₁, hz₁v₁, hv₁w₁, hv₁x4, hNz₁⟩ :=
    exists_third_neighbor hreg hw₁z₁.symm hx4z₁.symm (ne_of_mem_distLayer hw₁_L hx4_L)
  have hv₁_L : v₁ ∈ distLayer G (x 1) (x 0) 3 2 := by
    have hm := lemma_2_1_ii hconn h01.symm (i := 3) (w := z₁) hz₁_L (hz₁v₁ : v₁ ∈ _)
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
    rcases hm with ((((((hm22 | hm23) | hm32) | hm33) | hm34) | hm43) | hm44)
    · rcases mem_pair_or hm22 hD22 with rfl | rfl
      exacts [absurd hz₁v₁ hz₁w, absurd rfl hv₁w₁]
    · exact False.elim (htri hx4z₁ h34.symm (mem_sing_eq hm23 hD23 ▸ hz₁v₁))
    · exact hm32
    · rcases mem_pair_or hm33 hD33 with rfl | rfl
      exacts [absurd hz₁v₁ (htri hx4z₁ hx4z), absurd rfl hz₁v₁.ne.symm]
    · exact absurd (mem_sing_eq hm34 hD34) hv₁x4
    · exact False.elim (d33_no_d43 hu_L hw₁_L hz₁_L hm43 hu1 hux3 huw₁ hw₁z₁ hz₁v₁)
    · exact False.elim (mem_empty_false hm44 hD44_emp)
  have hD43_emp : distLayer G (x 1) (x 0) 4 3 = ∅ := by
    by_contra hne
    have hcl01 := ncard_closerSet_symm_of_diam_eq_four hconn hdiam h01.symm
    rw [hndb.ncard_closerSet_symm_eq h01.symm, hD21_card] at hcl01
    have h43_pos : 0 < (distLayer G (x 1) (x 0) 4 3).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hne)
    have h32_pos : 0 < (distLayer G (x 1) (x 0) 3 2).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_L⟩
    obtain ⟨v', hv'_sing⟩ :=
      Set.ncard_eq_one.mp (by omega : (distLayer G (x 1) (x 0) 3 2).ncard = 1)
    have hv1_eq : v₁ = v := (mem_sing_eq hv₁_L hv'_sing).trans (mem_sing_eq hv_L hv'_sing).symm
    obtain ⟨y₄, hy₄_L⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨p₁, hy₄p₁, hp₁⟩ := pred_off_diag_right hconn h01.symm 4 3 2 (by omega) rfl rfl hy₄_L
    obtain ⟨p₂, hvp₂, hp₂⟩ := pred_off_diag_right hconn h01.symm 3 2 1 (by omega) rfl rfl hv_L
    have hp1_eq : p₁ = v := (mem_sing_eq hp₁ hv'_sing).trans (mem_sing_eq hv_L hv'_sing).symm
    have h4sub : ({z, z₁, y₄, p₂} : Set V) ⊆ G.neighborSet v := by
      rintro a (rfl | rfl | rfl | rfl)
      exacts [hzv.symm, (hv1_eq ▸ hz₁v₁).symm, (hp1_eq ▸ hy₄p₁).symm, hvp₂]
    have hle := Set.ncard_le_ncard h4sub (Set.toFinite _)
    rw [ncard_four_eq hzz₁ (ne_of_mem_distLayer hz_L hy₄_L) (ne_of_mem_distLayer hz_L hp₂)
      (ne_of_mem_distLayer hz₁_L hy₄_L) (ne_of_mem_distLayer hz₁_L hp₂)
      (ne_of_mem_distLayer hy₄_L hp₂), (G.ncard_neighborSet v).trans (hreg v)] at hle; omega
  have hWz4 :=
    closerSet_d33_x4_eq hconn hndb hx hz_L hw_L hv_L hy₂_L hx0_L hx4z hwz.symm hzv hwy₂
  have hWz₁4 := closerSet_d33_x4_eq hconn hndb hx hz₁_L hw₁_L hv₁_L hu₁_L hx0_L hx4z₁
    hw₁z₁.symm hz₁v₁ hw₁u₁
  have adj_d32_y : ∀ {c wc vc y₁ y₂ : V}, c ∈ distLayer G (x 1) (x 0) 3 3 →
      wc ∈ distLayer G (x 1) (x 0) 2 2 → vc ∈ distLayer G (x 1) (x 0) 3 2 →
      y₁ ∈ distLayer G (x 1) (x 0) 2 1 → y₂ ∈ distLayer G (x 1) (x 0) 2 1 →
      y₁ ≠ y₂ → distLayer G (x 1) (x 0) 2 1 = {y₁, y₂} →
      G.closerSet c (x 4) = {c, wc, vc, y₁, x 0} → G.Adj c vc → G.Adj vc y₁ :=
    fun {c wc vc y₁ y₂} hc hwc hvc hy₁ hy₂ hne h21 hW hcv ↦ by
      obtain ⟨p, hvp, hp⟩ := pred_off_diag_right hconn h01.symm 3 2 1 (by omega) rfl rfl hvc
      rcases mem_pair_or hp h21 with rfl | hpy₂
      · exact hvp
      · exfalso
        have hcl : y₂ ∈ G.closerSet c (x 4) := by
          rw [hconn.mem_closerSet_iff]
          have := dist_le_two_of_adj_adj hconn (hpy₂ ▸ hvp).symm hcv.symm
          have := hconn.dist_triangle (u := x 0) (v := y₂) (w := x 4)
          rw [G.dist_comm (u := x 0) (v := y₂), G.dist_comm (u := x 0) (v := x 4),
            geo_dist hx 4 0 (by omega) (by omega)] at this
          have := (mem_distLayer.mp hy₂).2; omega
        rw [hW] at hcl; rcases hcl with rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl (ne_of_mem_distLayer hy₂ hc),
          absurd rfl (ne_of_mem_distLayer hy₂ hwc),
          absurd rfl (ne_of_mem_distLayer hy₂ hvc), hne.symm rfl,
          absurd rfl (ne_of_mem_distLayer hy₂ hx0_L)]
  have hvy₂ : G.Adj v y₂ := adj_d32_y hz_L hw_L hv_L hy₂_L hu₁_L hu₁y₂.symm hD21 hWz4 hzv
  have hv₁u₁ : G.Adj v₁ u₁ := adj_d32_y hz₁_L hw₁_L hv₁_L hu₁_L hy₂_L hu₁y₂
    (hD21.trans (Set.pair_comm y₂ u₁)) hWz₁4 hz₁v₁
  have hvv₁ : v ≠ v₁ := fun h ↦ by
    have h4sub : ({z, z₁, y₂, u₁} : Set V) ⊆ G.neighborSet v := by
      rintro a (rfl | rfl | rfl | rfl); exacts [hzv.symm, (h ▸ hz₁v₁).symm, hvy₂, h ▸ hv₁u₁]
    have hle := Set.ncard_le_ncard h4sub (Set.toFinite _)
    rw [ncard_four_eq hzz₁ (ne_of_mem_distLayer hz_L hy₂_L) (ne_of_mem_distLayer hz_L hu₁_L)
      (ne_of_mem_distLayer hz₁_L hy₂_L) (ne_of_mem_distLayer hz₁_L hu₁_L) hu₁y₂.symm,
      (G.ncard_neighborSet v).trans (hreg v)] at hle; omega
  have hD32 : distLayer G (x 1) (x 0) 3 2 = {v, v₁} := by
    have hcl01 := ncard_closerSet_symm_of_diam_eq_four hconn hdiam h01.symm
    rw [hndb.ncard_closerSet_symm_eq h01.symm, hD21_card, hD43_emp, Set.ncard_empty] at hcl01
    exact (Set.eq_of_subset_of_ncard_le (by rintro a (rfl | rfl); exacts [hv_L, hv₁_L])
      (by rw [Set.ncard_pair hvv₁]; omega) (Set.toFinite _)).symm
  obtain ⟨q, hvq, hqz, hqy₂, _⟩ :=
    exists_third_neighbor hreg hzv.symm hvy₂ (ne_of_mem_distLayer hz_L hy₂_L)
  have hqv₁ : q = v₁ := by
    have hm := lemma_2_1_i hconn h01.symm (i := 3) (w := v) hv_L (hvq : q ∈ _)
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
    rcases hm with (((((hm21 | hm22) | hm23) | hm32) | hm33) | hm43)
    · rcases mem_pair_or hm21 hD21 with rfl | hqu₁
      · exact absurd rfl hqy₂
      · exfalso
        have hcl : u₁ ∈ G.closerSet z (x 4) := by
          rw [hconn.mem_closerSet_iff]
          have := dist_le_two_of_adj_adj hconn (hqu₁ ▸ hvq).symm hzv.symm
          have := hconn.dist_triangle (u := x 0) (v := u₁) (w := x 4)
          rw [G.dist_comm (u := x 0) (v := u₁), G.dist_comm (u := x 0) (v := x 4),
            geo_dist hx 4 0 (by omega) (by omega)] at this; omega
        rw [hWz4] at hcl; rcases hcl with rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl (ne_of_mem_distLayer hu₁_L hz_L),
          absurd rfl (ne_of_mem_distLayer hu₁_L hw_L),
          absurd rfl (ne_of_mem_distLayer hu₁_L hv_L), hu₁y₂ rfl,
          absurd rfl (ne_of_mem_distLayer hu₁_L hx0_L)]
    · rcases mem_pair_or hm22 hD22 with rfl | rfl
      · exact False.elim (not_adj_triple_layers hNw hv_L hx2_L hy₂_L hz_L hvq.symm)
      · exact False.elim (not_adj_triple_layers hNw₁ hv_L hu_L hu₁_L hz₁_L hvq.symm)
    · exact False.elim (not_adj_triple_layers hNx3 hv_L hx2_L hx4_L hu_L
        (mem_sing_eq hm23 hD23 ▸ hvq).symm)
    · exact (mem_pair_or hm32 hD32).elim (fun h ↦ absurd h hvq.ne.symm) id
    · rcases mem_pair_or hm33 hD33 with rfl | rfl
      exacts [absurd rfl hqz, False.elim (not_adj_of_neighborSet_eq hNz₁
        (ne_of_mem_distLayer hv_L hw₁_L) (ne_of_mem_distLayer hv_L hx4_L) hvv₁ hvq.symm)]
    · exact False.elim (mem_empty_false hm43 hD43_emp)
  have hvv₁_adj : G.Adj v v₁ := hqv₁ ▸ hvq
  have hNv : G.neighborSet v = {z, y₂, v₁} :=
    neighborSet_eq_triple hreg hzv.symm hvy₂ hvv₁_adj (ne_of_mem_distLayer hz_L hy₂_L)
      (ne_of_mem_distLayer hz_L hv₁_L) (ne_of_mem_distLayer hy₂_L hv₁_L)
  have hNv₁ : G.neighborSet v₁ = {z₁, u₁, v} :=
    neighborSet_eq_triple hreg hz₁v₁.symm hv₁u₁ hvv₁_adj.symm (ne_of_mem_distLayer hz₁_L hu₁_L)
      (ne_of_mem_distLayer hz₁_L hv_L) (ne_of_mem_distLayer hu₁_L hv_L)
  have dist_u_ge3 : ∀ {a : V}, a ≠ u → ¬ G.Adj u a → ¬ G.Adj a (x 1) →
      ¬ G.Adj a (x 3) → ¬ G.Adj a w₁ → 3 ≤ G.dist a u := fun {a} hau hua ha1 ha3 haw₁ ↦
    three_le_dist_of_not_adj hconn a u hau (fun h ↦ hua h.symm) fun p hap hup ↦ by
      have hpN : p ∈ G.neighborSet u := hup; rw [hNu] at hpN
      rcases hpN with rfl | rfl | hpw₁
      exacts [ha1 hap, ha3 hap, haw₁ (hpw₁ ▸ hap)]
  have hy₂_u3 : 3 ≤ G.dist y₂ u :=
    dist_u_ge3 (ne_of_mem_distLayer hy₂_L hu_L) (fun h ↦ (hd21_props hy₂_L).2.1 h)
      (fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hy₂m; omega)
      (fun h ↦ not_adj_triple_layers hNx3 hy₂_L hx2_L hx4_L hu_L h.symm)
      (fun h ↦ not_adj_of_neighborSet_eq hNw₁ (ne_of_mem_distLayer hy₂_L hu_L) hu₁y₂.symm
        (ne_of_mem_distLayer hy₂_L hz₁_L) h.symm)
  have hwu3 : 3 ≤ G.dist w u :=
    dist_u_ge3 (ne_of_mem_distLayer hw_L hu_L)
      (not_adj_of_neighborSet_eq hNu (ne_of_mem_distLayer hw_L hx1_L)
        (ne_of_mem_distLayer hw_L hx3_L) hw₁w.symm)
      (fun h ↦ not_adj_triple_layers hNw hx1_L hx2_L hy₂_L hz_L h)
      (fun h ↦ not_adj_triple_layers hNw hx3_L hx2_L hy₂_L hz_L h)
      (fun h ↦ not_adj_of_neighborSet_eq hNw (ne_of_mem_distLayer hw₁_L hx2_L)
        (ne_of_mem_distLayer hw₁_L hy₂_L) (ne_of_mem_distLayer hw₁_L hz_L) h)
  have hzu3 : 3 ≤ G.dist z u :=
    dist_u_ge3 (ne_of_mem_distLayer hz_L hu_L)
      (fun h ↦ not_adj_triple_layers hNu hz_L hx1_L hx3_L hw₁_L h)
      (fun h ↦ not_adj_triple_layers hNz hx1_L hw_L hx4_L hv_L h)
      (fun h ↦ not_adj_triple_layers hNz hx3_L hw_L hx4_L hv_L h)
      (fun h ↦ not_adj_of_neighborSet_eq hNz hw₁w (ne_of_mem_distLayer hw₁_L hx4_L)
        (ne_of_mem_distLayer hw₁_L hv_L) h)
  have hv₁_u3 : 3 ≤ G.dist v₁ u :=
    dist_u_ge3 (ne_of_mem_distLayer hv₁_L hu_L)
      (fun h ↦ not_adj_triple_layers hNu hv₁_L hx1_L hx3_L hw₁_L h)
      (fun h ↦ not_adj_triple_layers hNv₁ hx1_L hz₁_L hu₁_L hv_L h)
      (fun h ↦ not_adj_triple_layers hNv₁ hx3_L hz₁_L hu₁_L hv_L h)
      (fun h ↦ not_adj_triple_layers hNv₁ hw₁_L hz₁_L hu₁_L hv_L h)
  have hvu4 : 4 ≤ G.dist v u := by
    by_contra hlt
    obtain ⟨p, hvp, hpu⟩ := exists_adj_dist_sub_one hconn v u (ne_of_mem_distLayer hv_L hu_L)
    have hpN : p ∈ G.neighborSet v := hvp; rw [hNv] at hpN
    rcases hpN with rfl | rfl | rfl <;> omega
  have hx2u_2 : 2 ≤ G.dist (x 2) u := by
    have hne : x 2 ≠ u := (hu_ne 2 (by omega)).symm
    have h0 : G.dist (x 2) u ≠ 0 := fun h ↦ hne (hconn.dist_eq_zero_iff.mp h)
    have h1 : G.dist (x 2) u ≠ 1 := fun h ↦ htri h12 hu1 (dist_eq_one_iff_adj.mp h)
    omega
  have hx0_u : G.dist (x 0) u = 2 := by rw [G.dist_comm, geodesicExtraVert_dist_zero]; exact hℓ
  have hvm := mem_distLayer.mp hv_L
  exact closerSet_six_distinct_layers_absurd hndb hu1 hx1_L hx0_L hx2_L hw_L hy₂_L hv_L
    (self_mem_closerSet_of_ne hu1.ne)
    (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr h01]; omega))
    (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr h12.symm]; omega))
    (hconn.mem_closerSet_iff.mpr (by omega)) (hconn.mem_closerSet_iff.mpr (by omega))
    (hconn.mem_closerSet_iff.mpr (by omega))

private lemma prop_5_5_case2_absurd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : ℕ → V} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 4)
    (hndb : G.IsNicelyDistanceBalancedWith 5) (hx : IsGeodesicOfLength G 4 x)
    (hℓ : geodesicExtraLevel G 4 x = 2) {w : V}
    (hw_L : w ∈ distLayer G (x 1) (x 0) 3 3) (hx3w : G.Adj (x 3) w) : False := by
  set u := geodesicExtraVert G 4 x; have hconn := hndb.connected
  have htri := @triFree_of_diam_four V _ G _ hreg hdiam hndb
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by decide)
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide)
  obtain ⟨hx0_L, hx1_L, hx2_L, hx3_L, hx4_L⟩ := geo4_layers hconn hx
  have hu1 : G.Adj (x 1) u := (adj_x_one_geodesicExtraVert_iff hndb hdiam hx).mpr hℓ
  have hD11 : distLayer G (x 1) (x 0) 1 1 = ∅ :=
    distLayer_one_one_eq_empty_of_diam_eq_four hreg hdiam hndb h01.symm
  have hD12 := distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ
  have hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
      (by omega)
  have hnwx4 : ¬ G.Adj w (x 4) := fun h ↦ htri h34 hx3w h.symm
  have hw_cl34 : w ∈ G.closerSet (x 3) (x 4) := by
    rw [hconn.mem_closerSet_iff, dist_eq_one_iff_adj.mpr hx3w.symm]
    have hne : w ≠ x 4 := ne_of_mem_distLayer hw_L hx4_L
    have h0 : G.dist w (x 4) ≠ 0 := fun h ↦ hne (hconn.dist_eq_zero_iff.mp h)
    have h1 : G.dist w (x 4) ≠ 1 := fun h ↦ hnwx4 (dist_eq_one_iff_adj.mp h)
    omega
  obtain ⟨z, hx2z, hzx1, hzx3, _⟩ := exists_third_neighbor hreg h12.symm h23 (geo_ne hx)
  have hz_or : z ∈ distLayer G (x 1) (x 0) 2 1 ∨ z ∈ distLayer G (x 1) (x 0) 2 2 := by
    have hm := lemma_2_1_iii hconn h01.symm (i := 2) (w := x 2)
      (hx.mem_distLayer_one_zero (i := 2) (by decide) (by decide)) (hx2z : z ∈ _)
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
    rcases hm with (((((hm01 | hm11) | hm12) | hm21) | hm22) | hm23)
    · exact absurd (mem_sing_eq hm01 (distLayer_zero_one hconn h01.symm)) hzx1
    · exact False.elim (mem_empty_false hm11 hD11)
    · rcases mem_pair_or hm12 hD12 with rfl | rfl
      exacts [absurd hx2z (htri h12 hu1), absurd rfl hx2z.ne.symm]
    · exact .inl hm21
    · exact .inr hm22
    · exact absurd (mem_sing_eq hm23 hD23) hzx3
  have not_cl34_z : ∀ {iz jz : ℤ}, z ∈ distLayer G (x 1) (x 0) iz jz →
      (iz, jz) ≠ (1, 0) → (iz, jz) ≠ (0, 1) → (iz, jz) ≠ (1, 2) → (iz, jz) ≠ (2, 3) →
      (iz, jz) ≠ (3, 3) → ¬ 3 ≤ G.dist z (x 4) :=
    fun {iz jz} hz h1 h2 h3 h4 h5 hge ↦
      closerSet_six_absurd hndb h34 (hx.mem_closerSet_pred_diam (by omega) (by omega))
        (hx.mem_closerSet_pred_diam (by omega) (by omega))
        (hx.mem_closerSet_pred_diam (by omega) (by omega)) (self_mem_closerSet_of_ne h34.ne)
        (hconn.mem_closerSet_iff.mpr
          (by have := dist_le_two_of_adj_adj hconn hx2z.symm h23; omega))
        hw_cl34 (ne_of_mem_distLayer hx0_L hx1_L) (ne_of_mem_distLayer hx0_L hx2_L)
        (ne_of_mem_distLayer hx0_L hx3_L) (ne_of_mem_distLayer hx0_L hz h1.symm)
        (ne_of_mem_distLayer hx0_L hw_L) (ne_of_mem_distLayer hx1_L hx2_L)
        (ne_of_mem_distLayer hx1_L hx3_L) (ne_of_mem_distLayer hx1_L hz h2.symm)
        (ne_of_mem_distLayer hx1_L hw_L) (ne_of_mem_distLayer hx2_L hx3_L)
        (ne_of_mem_distLayer hx2_L hz h3.symm) (ne_of_mem_distLayer hx2_L hw_L)
        (ne_of_mem_distLayer hx3_L hz h4.symm) (ne_of_mem_distLayer hx3_L hw_L)
        (ne_of_mem_distLayer hz hw_L h5)
  have hz_L : z ∈ distLayer G (x 1) (x 0) 2 2 := by
    rcases hz_or with hz21 | hz22
    · exfalso
      have hzm := mem_distLayer.mp hz21
      have htri' := hconn.dist_triangle (u := x 0) (v := z) (w := x 4)
      rw [G.dist_comm (u := x 0) (v := z), G.dist_comm (u := x 0) (v := x 4),
        geo_dist hx 4 0 (by omega) (by omega)] at htri'
      exact not_cl34_z hz21 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact hz22
  have hzx4_2 : G.dist z (x 4) = 2 := by
    have hzm := mem_distLayer.mp hz_L
    have hlt3 := not_cl34_z hz_L (by decide) (by decide) (by decide) (by decide) (by decide)
    have htri' := hconn.dist_triangle (u := x 0) (v := z) (w := x 4)
    rw [G.dist_comm (u := x 0) (v := z), G.dist_comm (u := x 0) (v := x 4),
      geo_dist hx 4 0 (by omega) (by omega)] at htri'; omega
  obtain ⟨w₁, hzw₁, hx4w₁⟩ := exists_commonNeighbor_of_dist_eq_two hconn z (x 4) hzx4_2
  have hw₁_L : w₁ ∈ distLayer G (x 1) (x 0) 3 3 := by
    have hzm := mem_distLayer.mp hz_L
    have := adj_dist_le_add hconn hzw₁.symm (c := x 0)
    have := adj_dist_le_add hconn hzw₁.symm (c := x 1)
    have ht0 := hconn.dist_triangle (u := x 4) (v := w₁) (w := x 0)
    have ht1 := hconn.dist_triangle (u := x 4) (v := w₁) (w := x 1)
    rw [dist_eq_one_iff_adj.mpr hx4w₁] at ht0 ht1
    rw [geo_dist hx 4 0 (by omega) (by omega)] at ht0
    rw [geo_dist hx 4 1 (by omega) (by omega)] at ht1
    by_contra hnot; rw [mem_distLayer] at hnot
    have hw₁23 : w₁ ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
    exact htri hx2z h23 (mem_sing_eq hw₁23 hD23 ▸ hzw₁)
  have hw₁w : w₁ ≠ w := fun h ↦ hnwx4 (h ▸ hx4w₁).symm
  have hzm := mem_distLayer.mp hz_L; have hwm := mem_distLayer.mp hw_L
  have hw₁m := mem_distLayer.mp hw₁_L
  have hw2 := dist_le_two_of_adj_adj hconn hx3w.symm h23.symm
  have hw₁2 := dist_le_two_of_adj_adj hconn hzw₁.symm hx2z.symm
  exact closerSet_six_absurd hndb h12.symm (hx.mem_closerSet_two_one (by omega) (by omega))
    (hx.mem_closerSet_two_one (by omega) (by omega))
    (hx.mem_closerSet_two_one (by omega) (by omega))
    (hconn.mem_closerSet_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hx2z.symm]; omega))
    (hconn.mem_closerSet_iff.mpr (by omega)) (hconn.mem_closerSet_iff.mpr (by omega))
    (ne_of_mem_distLayer hx2_L hx3_L) (ne_of_mem_distLayer hx2_L hx4_L)
    (ne_of_mem_distLayer hx2_L hz_L) (ne_of_mem_distLayer hx2_L hw_L)
    (ne_of_mem_distLayer hx2_L hw₁_L) (ne_of_mem_distLayer hx3_L hx4_L)
    (ne_of_mem_distLayer hx3_L hz_L) (ne_of_mem_distLayer hx3_L hw_L)
    (ne_of_mem_distLayer hx3_L hw₁_L) (ne_of_mem_distLayer hx4_L hz_L)
    (ne_of_mem_distLayer hx4_L hw_L) (ne_of_mem_distLayer hx4_L hw₁_L)
    (ne_of_mem_distLayer hz_L hw_L) (ne_of_mem_distLayer hz_L hw₁_L) hw₁w.symm

end DiamFourImpossibility

/-- **Proposition 5.5** (``): No finite `3`-regular nicely distance-balanced graph
of diameter `d ≥ 3` and index `d + 1` can have `d = 4`. -/
theorem prop_5_5_diam_ne_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = d)
    (hd3 : 3 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) : d ≠ 4 := by
  intro hd4; subst hd4
  have hconn := hndb.connected
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hconn
  rw [hdiam] at hx
  have h2 := two_le_geodesicExtraLevel hndb hdiam hx
  have hle := geodesicExtraLevel_le_diam hndb hdiam (x := x)
  have hne4 := prop_5_2_ell_ne_four hreg hdiam hndb hx
  have hne3 := prop_5_3_ell_ne_three hreg hdiam hndb hx
  have hℓ : geodesicExtraLevel G 4 x = 2 := by omega
  have h01 : G.Adj (x 0) (x 1) := hx.adj (by decide)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide)
  have h34 : G.Adj (x 3) (x 4) := hx.adj (by decide)
  obtain ⟨z, hz3, hzx2, hzx4, _⟩ := exists_third_neighbor hreg h23.symm h34 (geo_ne hx)
  have hD12 := distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ
  have hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 3) (by omega) (by omega)
      (by omega)
  have hD34 : distLayer G (x 1) (x 0) 3 4 = {x 4} := by
    simpa using distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 4) (by omega) (by omega)
      (by omega)
  have hm := lemma_2_1_iii hconn h01.symm (i := 3) (w := x 3)
    (hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide)) (hz3 : z ∈ _)
  simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hm
  rcases hm with (((((hm12 | hm22) | hm23) | hm32) | hm33) | hm34)
  · rcases mem_pair_or hm12 hD12 with rfl | rfl
    · exact prop_5_5_case1_absurd hreg hdiam hndb hx hℓ hz3.symm
    · exact absurd rfl hzx2
  · exact absurd hz3 (prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inr hm22))
  · exact absurd (mem_sing_eq hm23 hD23) hz3.ne.symm
  · exact absurd hz3 (prop_3_1_i_not_adj hndb hdiam hx (i := 3) (by omega) (by omega) (.inl hm32))
  · exact prop_5_5_case2_absurd hreg hdiam hndb hx hℓ hm33 hz3
  · exact absurd (mem_sing_eq hm34 hD34) hzx4

end Papers.arxiv_2105_10655
