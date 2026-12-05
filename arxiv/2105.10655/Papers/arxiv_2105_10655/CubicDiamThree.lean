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

public import Papers.arxiv_2105_10655.CubicDiamThreeLow

import Mathlib.Tactic.IntervalCases

/-!
# Classification of Cubic Diameter-Three Regular NDB Graphs

This module completes Section 5.2 ("Case $d=3$") and Theorem 5.8 (``) of Blas
Fernández, Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced graphs*,
`arXiv:2105.10655` (v1), under standard Lean axioms, building on `CubicDiamThreeLow`:

1. **Direct elimination of the `10`-vertex antipodal configuration**
   (`card_ne_ten_of_cubic_diam_three_ndb`): a finite `3`-regular triangle-free graph of diameter
   `3` and index `4` cannot have `10` vertices.
2. **Theorem 5.8 (``)** (`thm_5_8_cubic_iso_hypercube_three`): every finite
   `3`-regular graph with `G.diam = d ≥ 3` and `G.IsNicelyDistanceBalancedWith (d + 1)` satisfies
   `Nonempty (G ≃g hypercubeGraph 3)`.

## Main declarations

- `Papers.arxiv_2105_10655.thm_5_8_cubic_iso_hypercube_three`

## Source correspondence

- Theorem 5.8 (``): `thm_5_8_cubic_iso_hypercube_three` (eliminating the `10`-vertex
  case directly from unique antipodes and triangle-freeness without external classification axioms).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph
open scoped Finset

section Helpers

variable {V : Type*}

private lemma not_adj_of_adj_cliqueFree_three {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) : ¬ G.Adj x y := by
  classical exact fun hxy ↦ htri {u, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

private lemma dist_le_two_of_adj_adj {G : SimpleGraph V} (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 := by
  have htri := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at htri; omega

private lemma dist_le_diam_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) : G.dist a b ≤ G.diam := by
  have : Nonempty V := ⟨a⟩
  exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

private lemma dist_gt_one_of_not_adj {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : 2 ≤ G.dist a b := by
  by_contra hlt2
  interval_cases hd : G.dist a b
  · exact hne (hconn.dist_eq_zero_iff.mp hd)
  · exact hnadj (dist_eq_one_iff_adj.mp hd)

private lemma ncard_eq_two_of_mem [Finite V] {S : Set V} (h2 : S.ncard = 2) {a : V}
    (ha : a ∈ S) : ∃ b : V, b ≠ a ∧ S = {a, b} := by
  have hs1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), h2, Set.ncard_singleton]
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hs1
  have hbm : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  refine ⟨b, hbm.2, Set.Subset.antisymm (fun x hx ↦ ?_) ?_⟩
  · by_cases hxa : x = a
    · exact .inl hxa
    · exact .inr (Set.mem_singleton_iff.mp (hb ▸ ⟨hx, hxa⟩))
  · rintro x (rfl | rfl); exacts [ha, hbm.1]

private lemma exists_pair_of_ncard_eq_two [Finite V] {S : Set V} (h2 : S.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ S = {a, b} := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  obtain ⟨b, hba, hS⟩ := ncard_eq_two_of_mem h2 ha
  exact ⟨a, b, hba.symm, ha, hS ▸ Set.mem_insert_of_mem a rfl, hS⟩

private lemma neighborFinset_le_two_absurd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u p q : V}
    (hsub : G.neighborFinset u ⊆ {p, q}) : False := by
  have hcard := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, hreg u] at hcard
  have := Finset.card_insert_le p ({q} : Finset V)
  rw [Finset.card_singleton] at this; omega

private lemma neighborFinset_eq_triple_of_subset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hsub : G.neighborFinset u ⊆ {p, q, r}) :
    G.neighborFinset u = {p, q, r} :=
  Finset.eq_of_subset_of_card_le hsub (by
    rw [card_neighborFinset_eq_degree, hreg u,
      Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr])

end Helpers

/-! ### 1. Direct Elimination of the Ten-Vertex Antipodal Configuration -/

section TenVertexElimination

variable {V : Type*}

private lemma antipode_case_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (φ : V → V) (hφ_invol : ∀ v, φ (φ v) = v) (hφ_nadj : ∀ v, ¬ G.Adj v (φ v))
    (hφ_disj : ∀ v w, G.Adj v w → ¬ G.Adj (φ v) w)
    {x₀ x₀s z₁ z₂ : V} {A B : Finset V}
    (hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂)
    (hA3 : #A = 3) (hB3 : #B = 3) (hdisjAB : Disjoint A B)
    (hφz : φ z₁ = z₂) (_hz12 : z₁ ≠ z₂)
    (hz1_nAB : z₁ ∉ A ∧ z₁ ∉ B ∧ z₁ ≠ x₀ ∧ z₁ ≠ x₀s)
    (hz2_nAB : z₂ ∉ A ∧ z₂ ∉ B ∧ z₂ ≠ x₀ ∧ z₂ ≠ x₀s)
    (hxA : ∀ a, G.Adj x₀ a ↔ a ∈ A) (hxB : ∀ b, G.Adj x₀s b ↔ b ∈ B)
    (hx0_nB : x₀ ∉ B) (hx0s_nA : x₀s ∉ A)
    (hφA : ∀ a ∈ A, φ a ∈ B)
    (hz_AB : ∀ z, z = z₁ ∨ z = z₂ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b))
    (hNz_sub : ∀ z, z = z₁ ∨ z = z₂ → ∀ w, G.Adj z w → w ∈ A ∪ B) : False := by
  have hNz_disj : Disjoint (G.neighborFinset z₁) (G.neighborFinset z₂) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      hφ_disj z₁ w ((G.mem_neighborFinset _ _).mp hw1)
        (hφz ▸ (G.mem_neighborFinset _ _).mp hw2)
  have hNz1_sub : G.neighborFinset z₁ ⊆ A ∪ B := fun w hw ↦
    hNz_sub z₁ (.inl rfl) w ((G.mem_neighborFinset _ _).mp hw)
  have hNz2_sub : G.neighborFinset z₂ ⊆ A ∪ B := fun w hw ↦
    hNz_sub z₂ (.inr rfl) w ((G.mem_neighborFinset _ _).mp hw)
  have hAB6 : #(A ∪ B) = 6 := by rw [Finset.card_union_of_disjoint hdisjAB, hA3, hB3]
  have hNz_union : G.neighborFinset z₁ ∪ G.neighborFinset z₂ = A ∪ B :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hNz1_sub hNz2_sub) (by
      rw [Finset.card_union_of_disjoint hNz_disj, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hreg z₁, hreg z₂, hAB6])
  have hAB_z : ∀ w ∈ A ∪ B, (G.Adj z₁ w ↔ ¬ G.Adj z₂ w) := fun w hw ↦ by
    have hmem : w ∈ G.neighborFinset z₁ ∪ G.neighborFinset z₂ := hNz_union.symm ▸ hw
    refine ⟨fun h1 h2 ↦ Finset.disjoint_left.mp hNz_disj
      ((G.mem_neighborFinset _ _).mpr h1) ((G.mem_neighborFinset _ _).mpr h2),
      fun hn2 ↦ ?_⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (G.mem_neighborFinset _ _).mp h1
    · exact absurd ((G.mem_neighborFinset _ _).mp h2) hn2
  have hA_one_B : ∀ a ∈ A, #(G.neighborFinset a ∩ B) = 1 := fun a ha ↦ by
    let za : V := if G.Adj z₁ a then z₁ else z₂
    have hza_adj : G.Adj a za := by
      dsimp only [za]; split_ifs with h1
      · exact h1.symm
      · by_contra hn; exact h1 ((hAB_z a (Finset.mem_union_left B ha)).mpr fun h ↦ hn h.symm)
    have hza_ne : x₀ ≠ za := by
      dsimp only [za]; split_ifs <;> [exact hz1_nAB.2.2.1.symm; exact hz2_nAB.2.2.1.symm]
    have hsub : ({x₀, za} : Finset V) ⊆ G.neighborFinset a := by
      rintro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (G.mem_neighborFinset _ _).mpr ((hxA a).mpr ha).symm
      · rw [Finset.mem_singleton.mp hw']; exact (G.mem_neighborFinset _ _).mpr hza_adj
    have heq : G.neighborFinset a ∩ B = G.neighborFinset a \ {x₀, za} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or, G.mem_neighborFinset]
      refine ⟨fun ⟨haw, hwB⟩ ↦ ⟨haw, fun h ↦ hx0_nB (h ▸ hwB), fun h ↦ ?_⟩,
        fun ⟨haw, hwx, hwz⟩ ↦ ⟨haw, ?_⟩⟩
      · dsimp only [za] at h; split_ifs at h <;> [exact hz1_nAB.2.1 (h ▸ hwB);
          exact hz2_nAB.2.1 (h ▸ hwB)]
      · rcases hV w with rfl | rfl | hwA | hwB | hzw1 | hzw2
        · exact absurd rfl hwx
        · exact absurd ((hxB a).mp haw.symm) (Finset.disjoint_left.mp hdisjAB ha)
        · exact absurd haw
            (not_adj_of_adj_cliqueFree_three htri ((hxA a).mpr ha) ((hxA w).mpr hwA))
        · exact hwB
        · by_cases h1 : G.Adj z₁ a
          · have hza : za = z₁ := ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn
            exact absurd (hzw1.trans hza.symm) hwz
          · exact absurd (hzw1 ▸ haw.symm) h1
        · by_cases h1 : G.Adj z₁ a
          · exact absurd (hzw2 ▸ haw.symm) ((hAB_z a (Finset.mem_union_left B ha)).mp h1)
          · have hza : za = z₂ := ite_eq_right_iff.mpr fun hp ↦ absurd hp h1
            exact absurd (hzw2.trans hza.symm) hwz
    rw [heq, Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hreg a,
      Finset.card_pair hza_ne]
  have hB_one_A : ∀ b ∈ B, #(G.neighborFinset b ∩ A) = 1 := fun b hb ↦ by
    let zb : V := if G.Adj z₁ b then z₁ else z₂
    have hzb_adj : G.Adj b zb := by
      dsimp only [zb]; split_ifs with h1
      · exact h1.symm
      · by_contra hn; exact h1 ((hAB_z b (Finset.mem_union_right A hb)).mpr fun h ↦ hn h.symm)
    have hzb_ne : x₀s ≠ zb := by
      dsimp only [zb]; split_ifs <;> [exact hz1_nAB.2.2.2.symm; exact hz2_nAB.2.2.2.symm]
    have hsub : ({x₀s, zb} : Finset V) ⊆ G.neighborFinset b := by
      rintro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (G.mem_neighborFinset _ _).mpr ((hxB b).mpr hb).symm
      · rw [Finset.mem_singleton.mp hw']; exact (G.mem_neighborFinset _ _).mpr hzb_adj
    have heq : G.neighborFinset b ∩ A = G.neighborFinset b \ {x₀s, zb} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or, G.mem_neighborFinset]
      refine ⟨fun ⟨hbw, hwA⟩ ↦ ⟨hbw, fun h ↦ hx0s_nA (h ▸ hwA), fun h ↦ ?_⟩,
        fun ⟨hbw, hwx, hwz⟩ ↦ ⟨hbw, ?_⟩⟩
      · dsimp only [zb] at h; split_ifs at h <;> [exact hz1_nAB.1 (h ▸ hwA);
          exact hz2_nAB.1 (h ▸ hwA)]
      · rcases hV w with rfl | rfl | hwA | hwB | hzw1 | hzw2
        · exact absurd ((hxA b).mp hbw.symm) (Finset.disjoint_right.mp hdisjAB hb)
        · exact absurd rfl hwx
        · exact hwA
        · exact absurd hbw
            (not_adj_of_adj_cliqueFree_three htri ((hxB b).mpr hb) ((hxB w).mpr hwB))
        · by_cases h1 : G.Adj z₁ b
          · have hzb : zb = z₁ := ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn
            exact absurd (hzw1.trans hzb.symm) hwz
          · exact absurd (hzw1 ▸ hbw.symm) h1
        · by_cases h1 : G.Adj z₁ b
          · exact absurd (hzw2 ▸ hbw.symm) ((hAB_z b (Finset.mem_union_right A hb)).mp h1)
          · have hzb : zb = z₂ := ite_eq_right_iff.mpr fun hp ↦ absurd hp h1
            exact absurd (hzw2.trans hzb.symm) hwz
    rw [heq, Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hreg b,
      Finset.card_pair hzb_ne]
  have huniq_B_in_A : ∀ b ∈ B, ∀ a₁ a₂ : V, a₁ ∈ A → a₂ ∈ A → G.Adj b a₁ → G.Adj b a₂ →
      a₁ = a₂ := fun b hb a₁ a₂ ha₁ ha₂ h1 h2 ↦ by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hB_one_A b hb)
    have hm1 : a₁ ∈ G.neighborFinset b ∩ A :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1, ha₁⟩
    have hm2 : a₂ ∈ G.neighborFinset b ∩ A :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h2, ha₂⟩
    rw [hc, Finset.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm
  have hcycle : ∀ {p₁ p₂ p₃ q₂ q₃ : V}, p₁ ∈ A → p₂ ∈ A → p₃ ∈ A →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → q₂ = φ p₂ → q₃ = φ p₃ →
      q₂ ∈ B → q₃ ∈ B → G.Adj p₁ q₂ → G.Adj p₂ q₃ → G.Adj z₁ p₁ → False :=
    fun {p₁ p₂ p₃ q₂ q₃} hp₁ hp₂ hp₃ h12 h13 h23 hq2 hq3 hq2B hq3B hp1q2 hp2q3 hz1p1 ↦ by
      have hnz1_q2 : ¬ G.Adj z₁ q₂ := not_adj_of_adj_cliqueFree_three htri hz1p1.symm hp1q2
      have hz2_q2 : G.Adj z₂ q₂ := by
        by_contra hn; exact hnz1_q2 ((hAB_z q₂ (Finset.mem_union_right A hq2B)).mpr hn)
      have hnz2_p2 : ¬ G.Adj z₂ p₂ := fun h ↦ hφ_disj p₂ z₂ h.symm (hq2 ▸ hz2_q2.symm)
      have hz1_p2 : G.Adj z₁ p₂ := (hAB_z p₂ (Finset.mem_union_left B hp₂)).mpr hnz2_p2
      have hnz1_q3 : ¬ G.Adj z₁ q₃ := not_adj_of_adj_cliqueFree_three htri hz1_p2.symm hp2q3
      have hz2_q3 : G.Adj z₂ q₃ := by
        by_contra hn; exact hnz1_q3 ((hAB_z q₃ (Finset.mem_union_right A hq3B)).mpr hn)
      have hnz2_p3 : ¬ G.Adj z₂ p₃ := fun h ↦ hφ_disj p₃ z₂ h.symm (hq3 ▸ hz2_q3.symm)
      have hz1_p3 : G.Adj z₁ p₃ := (hAB_z p₃ (Finset.mem_union_left B hp₃)).mpr hnz2_p3
      have hsub : ({p₁, p₂, p₃} : Finset V) ⊆ G.neighborFinset z₁ := by
        rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
      have h3 : #({p₁, p₂, p₃} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have heq : {p₁, p₂, p₃} = G.neighborFinset z₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg z₁, h3])
      obtain ⟨b, hbB, hzb⟩ := (hz_AB z₁ (.inl rfl)).2
      have hbin : b ∈ G.neighborFinset z₁ := (G.mem_neighborFinset _ _).mpr hzb
      rw [← heq] at hbin
      have hbA : b ∈ A := by
        rcases Finset.mem_insert.mp hbin with rfl | h'
        · exact hp₁
        · rcases Finset.mem_insert.mp h' with rfl | h''
          · exact hp₂
          · rw [Finset.mem_singleton.mp h'']; exact hp₃
      exact Finset.disjoint_left.mp hdisjAB hbA hbB
  have hmatching : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : V}, p₁ ∈ A → p₂ ∈ A → p₃ ∈ A →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → q₁ = φ p₁ → q₂ = φ p₂ → q₃ = φ p₃ →
      B = {q₁, q₂, q₃} → G.Adj p₁ q₂ → False :=
    fun {p₁ p₂ p₃ q₁ q₂ q₃} hp₁ hp₂ hp₃ h12 h13 h23 hq1 hq2 hq3 hBeq hp1q2 ↦ by
      have hq1B : q₁ ∈ B := hBeq ▸ Finset.mem_insert_self _ _
      have hq2B : q₂ ∈ B := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hq3B : q₃ ∈ B :=
        hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hex_B : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b := fun a ha ↦ by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hA_one_B a ha]; decide)
        exact ⟨b, (Finset.mem_inter.mp hb).2,
          (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb).1⟩
      have hp2_adj : G.Adj p₂ q₃ := by
        obtain ⟨b, hbB, hp2b⟩ := hex_B p₂ hp₂
        rcases Finset.mem_insert.mp (hBeq ▸ hbB) with rfl | h'
        · exfalso
          obtain ⟨b', hb'B, hp3b'⟩ := hex_B p₃ hp₃
          rcases Finset.mem_insert.mp (hBeq ▸ hb'B) with rfl | h''
          · exact h23 (huniq_B_in_A b' hb'B p₂ p₃ hp₂ hp₃ hp2b.symm hp3b'.symm)
          · rcases Finset.mem_insert.mp h'' with rfl | h'''
            · exact h13 (huniq_B_in_A b' hb'B p₁ p₃ hp₁ hp₃ hp1q2.symm hp3b'.symm)
            · rw [Finset.mem_singleton.mp h'''] at hp3b'
              exact hφ_nadj p₃ (hq3 ▸ hp3b')
        · rcases Finset.mem_insert.mp h' with rfl | h''
          · exact absurd (hq2 ▸ hp2b) (hφ_nadj p₂)
          · rw [Finset.mem_singleton.mp h''] at hp2b; exact hp2b
      have hp3_adj : G.Adj p₃ q₁ := by
        obtain ⟨b, hbB, hp3b⟩ := hex_B p₃ hp₃
        rcases Finset.mem_insert.mp (hBeq ▸ hbB) with rfl | h'
        · exact hp3b
        · rcases Finset.mem_insert.mp h' with rfl | h''
          · exact absurd (huniq_B_in_A b hbB p₁ p₃ hp₁ hp₃ hp1q2.symm hp3b.symm) h13
          · rw [Finset.mem_singleton.mp h''] at hp3b
            exact absurd (hq3 ▸ hp3b) (hφ_nadj p₃)
      obtain ⟨a, haA, hza⟩ := (hz_AB z₁ (.inl rfl)).1
      have hAeq : A = {p₁, p₂, p₃} := (Finset.eq_of_subset_of_card_le
        (by rintro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hp₁
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · exact hp₂
              · rw [Finset.mem_singleton.mp hw'']; exact hp₃)
        (by rw [hA3, Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23])).symm
      rcases Finset.mem_insert.mp (hAeq ▸ haA) with rfl | h'
      · exact hcycle hp₁ hp₂ hp₃ h12 h13 h23 hq2 hq3 hq2B hq3B hp1q2 hp2_adj hza
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact hcycle hp₂ hp₃ hp₁ h23 h12.symm h13.symm hq3 hq1 hq3B hq1B hp2_adj hp3_adj hza
        · rw [Finset.mem_singleton.mp h''] at hza
          exact hcycle hp₃ hp₁ hp₂ h13.symm h23.symm h12 hq1 hq2 hq1B hq2B hp3_adj hp1q2 hza
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hAeq⟩ := Finset.card_eq_three.mp hA3
  have ha1A : a₁ ∈ A := hAeq ▸ Finset.mem_insert_self _ _
  have ha2A : a₂ ∈ A := hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ha3A : a₃ ∈ A :=
    hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hφ_inj : Function.Injective φ := fun u v h ↦ by
    have := congrArg φ h; rwa [hφ_invol, hφ_invol] at this
  have hb12 : φ a₁ ≠ φ a₂ := hφ_inj.ne ha12
  have hb13 : φ a₁ ≠ φ a₃ := hφ_inj.ne ha13
  have hb23 : φ a₂ ≠ φ a₃ := hφ_inj.ne ha23
  have hBeq : B = {φ a₁, φ a₂, φ a₃} := (Finset.eq_of_subset_of_card_le
    (by rintro b hb; rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hφA a₁ ha1A
        · rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact hφA a₂ ha2A
          · rw [Finset.mem_singleton.mp hb'']; exact hφA a₃ ha3A)
    (by rw [hB3, Finset.card_insert_of_notMem (by simp [hb12, hb13]),
        Finset.card_pair hb23])).symm
  obtain ⟨b, hbB, ha1b⟩ := (by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hA_one_B a₁ ha1A]; decide)
    exact ⟨c, (Finset.mem_inter.mp hc).2,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hc).1⟩ : ∃ b ∈ B, G.Adj a₁ b)
  rcases Finset.mem_insert.mp (hBeq ▸ hbB) with rfl | h'
  · exact hφ_nadj a₁ ha1b
  · rcases Finset.mem_insert.mp h' with rfl | h''
    · exact hmatching ha1A ha2A ha3A ha12 ha13 ha23 rfl rfl rfl hBeq ha1b
    · rw [Finset.mem_singleton.mp h''] at ha1b
      have hBeq' : B = {φ a₁, φ a₃, φ a₂} := by
        rw [hBeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact hmatching ha1A ha3A ha2A ha13 ha12 ha23.symm rfl rfl rfl hBeq' ha1b

private lemma antipode_case_two_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (φ : V → V) (hφ_nadj : ∀ v, ¬ G.Adj v (φ v)) (hφ_disj : ∀ v w, G.Adj v w → ¬ G.Adj (φ v) w)
    {x₀ x₀s z₁ z₂ a₁ b₁ p₂ p₃ q₂ q₃ : V} {A B : Finset V}
    (hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂)
    (hdisjAB : Disjoint A B)
    (hA : A = {a₁, p₂, p₃}) (hB : B = {b₁, q₂, q₃})
    (hp2A : p₂ ∈ A) (hp3A : p₃ ∈ A) (hp23 : p₂ ≠ p₃)
    (hq2B : q₂ ∈ B) (_hq3B : q₃ ∈ B)
    (hq2 : q₂ = φ p₂) (hq3 : q₃ = φ p₃)
    (hφz1 : φ z₁ = a₁) (hφz2 : φ z₂ = b₁)
    (hz2_nB : z₂ ∉ B) (hz2_nA : z₂ ∉ A)
    (hA_indep : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y)
    (hAx0s_nadj : ∀ {a : V}, a ∈ A → ¬ G.Adj a x₀s)
    (hz_AB : ∀ z, z = z₁ ∨ z = z₂ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b))
    (hz12_adj : G.Adj z₁ z₂) (hz1p2 : G.Adj z₁ p₂) : False := by
  have hz1_nb1 : ¬ G.Adj z₁ b₁ := fun h ↦ hφ_disj z₂ z₁ hz12_adj.symm (hφz2 ▸ h.symm)
  have hz1_nq2 : ¬ G.Adj z₁ q₂ := fun h ↦ hφ_disj p₂ z₁ hz1p2.symm (hq2 ▸ h.symm)
  have hz1_np3 : ¬ G.Adj z₁ p₃ := fun hz1p3 ↦ by
    obtain ⟨b, hbB, hz1b⟩ := (hz_AB z₁ (.inl rfl)).2
    have hsub4 : ({z₂, p₂, p₃, b} : Finset V) ⊆ G.neighborFinset z₁ := by
      rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
    have hAB_mem : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b :=
      fun ha hb h ↦ Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
    have h4 : #({z₂, p₂, p₃, b} : Finset V) = 4 := by
      have hz2p2 : z₂ ≠ p₂ := fun h ↦ hz2_nA (h ▸ hp2A)
      have hz2p3 : z₂ ≠ p₃ := fun h ↦ hz2_nA (h ▸ hp3A)
      have hz2b : z₂ ≠ b := fun h ↦ hz2_nB (h ▸ hbB)
      rw [Finset.card_insert_of_notMem (by simp [hz2p2, hz2p3, hz2b]),
        Finset.card_insert_of_notMem (by simp [hp23, hAB_mem hp2A hbB]),
        Finset.card_pair (hAB_mem hp3A hbB)]
    have hle := Finset.card_le_card hsub4
    rw [card_neighborFinset_eq_degree, hreg z₁, h4] at hle; omega
  have hz1q3 : G.Adj z₁ q₃ := by
    obtain ⟨b, hbB, hz1b⟩ := (hz_AB z₁ (.inl rfl)).2
    rw [hB] at hbB
    rcases Finset.mem_insert.mp hbB with rfl | h'
    · exact absurd hz1b hz1_nb1
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact absurd hz1b hz1_nq2
      · rw [Finset.mem_singleton.mp h''] at hz1b; exact hz1b
  have hz2_na1 : ¬ G.Adj z₂ a₁ := fun h ↦ hφ_disj z₁ z₂ hz12_adj (hφz1 ▸ h.symm)
  have hz2_np2 : ¬ G.Adj z₂ p₂ := fun h ↦
    not_adj_of_adj_cliqueFree_three htri hz12_adj hz1p2 h
  have hz2p3 : G.Adj z₂ p₃ := by
    obtain ⟨a, haA, hz2a⟩ := (hz_AB z₂ (.inr rfl)).1
    rw [hA] at haA
    rcases Finset.mem_insert.mp haA with rfl | h'
    · exact absurd hz2a hz2_na1
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact absurd hz2a hz2_np2
      · rw [Finset.mem_singleton.mp h''] at hz2a; exact hz2a
  have hz2_nb1 : ¬ G.Adj z₂ b₁ := fun h ↦ hφ_nadj z₂ (hφz2 ▸ h)
  have hz2_nq3 : ¬ G.Adj z₂ q₃ := fun h ↦
    not_adj_of_adj_cliqueFree_three htri hz12_adj hz1q3 h
  have hz2q2 : G.Adj z₂ q₂ := by
    obtain ⟨b, hbB, hz2b⟩ := (hz_AB z₂ (.inr rfl)).2
    rw [hB] at hbB
    rcases Finset.mem_insert.mp hbB with rfl | h'
    · exact absurd hz2b hz2_nb1
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact hz2b
      · rw [Finset.mem_singleton.mp h''] at hz2b; exact absurd hz2b hz2_nq3
  refine neighborFinset_le_two_absurd hreg (u := p₃) (p := x₀) (q := z₂) fun w hw ↦ ?_
  have hp3w := (G.mem_neighborFinset _ _).mp hw
  rcases hV w with rfl | rfl | hwA | hwB | rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact absurd hp3w (hAx0s_nadj hp3A)
  · exact absurd hp3w (hA_indep hp3A hwA)
  · rw [hB] at hwB
    rcases Finset.mem_insert.mp hwB with rfl | h'
    · exact absurd hp3w (fun h ↦ hφ_disj z₂ p₃ hz2p3 (hφz2 ▸ h.symm))
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact absurd hp3w (not_adj_of_adj_cliqueFree_three htri hz2p3 hz2q2)
      · rw [Finset.mem_singleton.mp h''] at hp3w; exact absurd (hq3 ▸ hp3w) (hφ_nadj p₃)
  · exact absurd hp3w.symm hz1_np3
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma antipode_case_two_one_A [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (φ : V → V) (hφ_nadj : ∀ v, ¬ G.Adj v (φ v)) (hφ_disj : ∀ v w, G.Adj v w → ¬ G.Adj (φ v) w)
    {x₀ x₀s z₁ z₂ a₁ b₁ p₂ p₃ q₂ q₃ : V} {A B : Finset V}
    (hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂)
    (hdisjAB : Disjoint A B)
    (hA : A = {a₁, p₂, p₃}) (hB : B = {b₁, q₂, q₃})
    (hp2A : p₂ ∈ A) (hq3B : q₃ ∈ B) (hb1B : b₁ ∈ B)
    (hq2 : q₂ = φ p₂) (hq3 : q₃ = φ p₃) (hq31 : q₃ ≠ b₁) (hφz1 : φ z₁ = a₁)
    (hz1_n_x : ¬ G.Adj z₁ x₀ ∧ ¬ G.Adj z₁ x₀s) (hz12_nadj : ¬ G.Adj z₁ z₂)
    (hb_A : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hz1p2 : G.Adj z₁ p₂) (hz1np3 : ¬ G.Adj z₁ p₃) : False := by
  have hz1_nq2 : ¬ G.Adj z₁ q₂ := fun h ↦ hφ_disj p₂ z₁ hz1p2.symm (hq2 ▸ h.symm)
  have hsub3 : G.neighborFinset z₁ ⊆ {p₂, b₁, q₃} := fun w hw ↦ by
    have hz1w := (G.mem_neighborFinset _ _).mp hw
    rcases hV w with rfl | rfl | hwA | hwB | hwz1 | rfl
    · exact absurd hz1w hz1_n_x.1
    · exact absurd hz1w hz1_n_x.2
    · rw [hA] at hwA
      rcases Finset.mem_insert.mp hwA with rfl | h'
      · exact absurd hz1w (fun h ↦ hφ_nadj z₁ (hφz1 ▸ h))
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp h''] at hz1w; exact absurd hz1w hz1np3
    · rw [hB] at hwB
      rcases Finset.mem_insert.mp hwB with rfl | h'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact absurd hz1w hz1_nq2
        · rw [Finset.mem_singleton.mp h'']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact absurd (hwz1 ▸ hz1w) (G.loopless.irrefl z₁)
    · exact absurd hz1w hz12_nadj
  have hp2b1 : p₂ ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hdisjAB hp2A (h ▸ hb1B)
  have hp2q3 : p₂ ≠ q₃ := fun h ↦ Finset.disjoint_left.mp hdisjAB hp2A (h ▸ hq3B)
  have heq := neighborFinset_eq_triple_of_subset hreg hp2b1 hp2q3 hq31.symm hsub3
  have hz1q3 : G.Adj z₁ q₃ := (G.mem_neighborFinset _ _).mp
    (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  obtain ⟨a, haA, hq3a⟩ := hb_A q₃ hq3B
  rw [hA] at haA
  rcases Finset.mem_insert.mp haA with rfl | h'
  · exact hφ_disj z₁ q₃ hz1q3 (hφz1 ▸ hq3a.symm)
  · rcases Finset.mem_insert.mp h' with rfl | h''
    · exact not_adj_of_adj_cliqueFree_three htri hz1p2 hz1q3 hq3a.symm
    · rw [Finset.mem_singleton.mp h''] at hq3a; exact hφ_nadj p₃ (hq3 ▸ hq3a.symm)

private lemma antipode_case_two_both_A [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (φ : V → V) (hφ_invol : ∀ v, φ (φ v) = v) (hφ_nadj : ∀ v, ¬ G.Adj v (φ v))
    (hφ_disj : ∀ v w, G.Adj v w → ¬ G.Adj (φ v) w)
    {x₀ x₀s z₁ z₂ a₁ a₂ a₃ b₁ b₂ b₃ : V} {A B : Finset V}
    (hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂)
    (hdisjAB : Disjoint A B) (hz12 : z₁ ≠ z₂)
    (hA : A = {a₁, a₂, a₃}) (hB : B = {b₁, b₂, b₃})
    (ha1A : a₁ ∈ A) (ha2A : a₂ ∈ A) (ha3A : a₃ ∈ A) (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃)
    (hb1B : b₁ ∈ B) (hb2B : b₂ ∈ B) (hb3B : b₃ ∈ B)
    (hb2 : b₂ = φ a₂) (hb3 : b₃ = φ a₃) (hφz1 : φ z₁ = a₁) (hφz2 : φ z₂ = b₁)
    (hz1_nAB : z₁ ∉ A ∧ z₁ ∉ B ∧ z₁ ≠ x₀ ∧ z₁ ≠ x₀s)
    (hz2_nAB : z₂ ∉ A ∧ z₂ ∉ B ∧ z₂ ≠ x₀ ∧ z₂ ≠ x₀s)
    (hxA : ∀ a ∈ A, G.Adj x₀ a) (hx0_nB : x₀ ∉ B)
    (hA_indep : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y)
    (hAx0s_nadj : ∀ {a : V}, a ∈ A → ¬ G.Adj a x₀s)
    (hz_not_x : ∀ z, z = z₁ ∨ z = z₂ → ¬ G.Adj z x₀ ∧ ¬ G.Adj z x₀s)
    (hz12_nadj : ¬ G.Adj z₁ z₂)
    (ha_B : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hz_AB : ∀ z, z = z₁ ∨ z = z₂ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b))
    (hz1a2 : G.Adj z₁ a₂) (hz1a3 : G.Adj z₁ a₃) : False := by
  have hz1_nb2 : ¬ G.Adj z₁ b₂ := fun h ↦ hφ_disj a₂ z₁ hz1a2.symm (hb2 ▸ h.symm)
  have hz1_nb3 : ¬ G.Adj z₁ b₃ := fun h ↦ hφ_disj a₃ z₁ hz1a3.symm (hb3 ▸ h.symm)
  have hz1b1 : G.Adj z₁ b₁ := by
    obtain ⟨b, hbB, hz1b⟩ := (hz_AB z₁ (.inl rfl)).2
    rw [hB] at hbB
    rcases Finset.mem_insert.mp hbB with rfl | h'
    · exact hz1b
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact absurd hz1b hz1_nb2
      · rw [Finset.mem_singleton.mp h''] at hz1b; exact absurd hz1b hz1_nb3
  have h_one_B : ∀ {p₂ p₃ q₂ q₃ : V}, p₃ ∈ A → q₂ ∈ B → p₃ ≠ a₁ →
      A = {a₁, p₂, p₃} → B = {b₁, q₂, q₃} → q₂ = φ p₂ →
      G.Adj z₁ p₃ → G.Adj z₂ q₂ → ¬ G.Adj z₂ q₃ → False :=
    fun {p₂ p₃ q₂ q₃} hp3A hq2B hp31 hA' hB' hq2 hz1p3 hz2q2 hz2nq3 ↦ by
      have hz2_np2 : ¬ G.Adj z₂ p₂ := fun h ↦
        hφ_disj q₂ z₂ hz2q2.symm (by rw [hq2, hφ_invol]; exact h.symm)
      have hsub3 : G.neighborFinset z₂ ⊆ {q₂, a₁, p₃} := fun w hw ↦ by
        have hz2w := (G.mem_neighborFinset _ _).mp hw
        rcases hV w with rfl | rfl | hwA | hwB | rfl | hwz2
        · exact absurd hz2w (hz_not_x z₂ (.inr rfl)).1
        · exact absurd hz2w (hz_not_x z₂ (.inr rfl)).2
        · rw [hA'] at hwA
          rcases Finset.mem_insert.mp hwA with rfl | h'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact absurd hz2w hz2_np2
            · rw [Finset.mem_singleton.mp h'']
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rw [hB'] at hwB
          rcases Finset.mem_insert.mp hwB with rfl | h'
          · exact absurd hz2w (fun h ↦ hφ_nadj z₂ (hφz2 ▸ h))
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp h''] at hz2w; exact absurd hz2w hz2nq3
        · exact absurd hz2w.symm hz12_nadj
        · exact absurd (hwz2 ▸ hz2w) (G.loopless.irrefl z₂)
      have hq2a1 : q₂ ≠ a₁ := fun h ↦ Finset.disjoint_left.mp hdisjAB ha1A (h ▸ hq2B)
      have hq2p3 : q₂ ≠ p₃ := fun h ↦ Finset.disjoint_left.mp hdisjAB hp3A (h ▸ hq2B)
      have heq := neighborFinset_eq_triple_of_subset hreg hq2a1 hq2p3 hp31.symm hsub3
      have hz2p3 : G.Adj z₂ p₃ := (G.mem_neighborFinset _ _).mp
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub_p3 : ({x₀, z₁, z₂} : Finset V) ⊆ G.neighborFinset p₃ := by
        rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (hxA p₃ hp3A).symm
        · exact (G.mem_neighborFinset _ _).mpr hz1p3.symm
        · exact (G.mem_neighborFinset _ _).mpr hz2p3.symm
      have heq_p3 : G.neighborFinset p₃ = {x₀, z₁, z₂} :=
        (Finset.eq_of_subset_of_card_le hsub_p3 (by
          rw [card_neighborFinset_eq_degree, hreg p₃,
            Finset.card_insert_of_notMem (by simp [hz1_nAB.2.2.1.symm, hz2_nAB.2.2.1.symm]),
            Finset.card_pair hz12])).symm
      obtain ⟨b, hbB, hp3b⟩ := ha_B p₃ hp3A
      have hbin : b ∈ G.neighborFinset p₃ := (G.mem_neighborFinset _ _).mpr hp3b
      rw [heq_p3] at hbin
      rcases Finset.mem_insert.mp hbin with rfl | h'
      · exact hx0_nB hbB
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact hz1_nAB.2.1 hbB
        · exact hz2_nAB.2.1 (Finset.mem_singleton.mp h'' ▸ hbB)
  by_cases hbothB : G.Adj z₂ b₂ ∧ G.Adj z₂ b₃
  · have hz2_na2 : ¬ G.Adj z₂ a₂ := fun h ↦
      hφ_disj b₂ z₂ hbothB.1.symm (by rw [hb2, hφ_invol]; exact h.symm)
    have hz2_na3 : ¬ G.Adj z₂ a₃ := fun h ↦
      hφ_disj b₃ z₂ hbothB.2.symm (by rw [hb3, hφ_invol]; exact h.symm)
    have hz2a1 : G.Adj z₂ a₁ := by
      obtain ⟨a, haA, hz2a⟩ := (hz_AB z₂ (.inr rfl)).1
      rw [hA] at haA
      rcases Finset.mem_insert.mp haA with rfl | h'
      · exact hz2a
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact absurd hz2a hz2_na2
        · rw [Finset.mem_singleton.mp h''] at hz2a; exact absurd hz2a hz2_na3
    refine neighborFinset_le_two_absurd hreg (u := a₁) (p := x₀) (q := z₂) fun w hw ↦ ?_
    have ha1w := (G.mem_neighborFinset _ _).mp hw
    rcases hV w with rfl | rfl | hwA | hwB | hwz1 | rfl
    · exact Finset.mem_insert_self _ _
    · exact absurd ha1w (hAx0s_nadj ha1A)
    · exact absurd ha1w (hA_indep ha1A hwA)
    · rw [hB] at hwB
      rcases Finset.mem_insert.mp hwB with hwb1 | h'
      · exact absurd (hwb1 ▸ ha1w) (fun h ↦ hφ_disj z₁ b₁ hz1b1 (hφz1 ▸ h))
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact absurd ha1w (not_adj_of_adj_cliqueFree_three htri hz2a1 hbothB.1)
        · rw [Finset.mem_singleton.mp h''] at ha1w
          exact absurd ha1w (not_adj_of_adj_cliqueFree_three htri hz2a1 hbothB.2)
    · exact absurd (hwz1 ▸ ha1w) (fun h ↦ hφ_nadj z₁ (hφz1 ▸ h.symm))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain ⟨b, hbB, hz2b⟩ := (hz_AB z₂ (.inr rfl)).2
    rw [hB] at hbB
    rcases Finset.mem_insert.mp hbB with rfl | h'
    · exact hφ_nadj z₂ (hφz2 ▸ hz2b)
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact h_one_B ha3A hb2B ha13.symm hA hB hb2 hz1a3 hz2b (fun h ↦ hbothB ⟨hz2b, h⟩)
      · rw [Finset.mem_singleton.mp h''] at hz2b
        have hA' : A = {a₁, a₃, a₂} := by
          rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hB' : B = {b₁, b₃, b₂} := by
          rw [hB]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact h_one_B ha2A hb3B ha12.symm hA' hB' hb3 hz1a2 hz2b (fun h ↦ hbothB ⟨h, hz2b⟩)

private lemma antipode_case_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (φ : V → V) (hφ_invol : ∀ v, φ (φ v) = v) (hφ_nadj : ∀ v, ¬ G.Adj v (φ v))
    (hφ_disj : ∀ v w, G.Adj v w → ¬ G.Adj (φ v) w)
    {x₀ x₀s z₁ z₂ : V} {A B : Finset V}
    (hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂)
    (hA3 : #A = 3) (hB3 : #B = 3) (hdisjAB : Disjoint A B)
    (hz12 : z₁ ≠ z₂) (hφz1A : φ z₁ ∈ A) (hφz2B : φ z₂ ∈ B)
    (hz1_nAB : z₁ ∉ A ∧ z₁ ∉ B ∧ z₁ ≠ x₀ ∧ z₁ ≠ x₀s)
    (hz2_nAB : z₂ ∉ A ∧ z₂ ∉ B ∧ z₂ ≠ x₀ ∧ z₂ ≠ x₀s)
    (hxA : ∀ a, G.Adj x₀ a ↔ a ∈ A) (hxB : ∀ b, G.Adj x₀s b ↔ b ∈ B) (hx0_nB : x₀ ∉ B)
    (hφA_ne : ∀ a ∈ A, φ a ∉ A ∧ φ a ≠ x₀ ∧ φ a ≠ x₀s)
    (ha_B : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hb_A : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hz_AB : ∀ z, z = z₁ ∨ z = z₂ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b)) : False := by
  classical
  set a₁ := φ z₁; set b₁ := φ z₂
  have ha1A : a₁ ∈ A := hφz1A
  have hb1B : b₁ ∈ B := hφz2B
  obtain ⟨a₂, a₃, ha23, hAer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha1A, hA3])
  have ha2_mem : a₂ ∈ A.erase a₁ := hAer ▸ Finset.mem_insert_self _ _
  have ha3_mem : a₃ ∈ A.erase a₁ := hAer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha2A : a₂ ∈ A := Finset.mem_of_mem_erase ha2_mem
  have ha3A : a₃ ∈ A := Finset.mem_of_mem_erase ha3_mem
  have ha12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha2_mem).1.symm
  have ha13 : a₁ ≠ a₃ := (Finset.mem_erase.mp ha3_mem).1.symm
  have hAeq : A = {a₁, a₂, a₃} := (Finset.eq_of_subset_of_card_le
    (by rintro w hw; rcases Finset.mem_insert.mp hw with rfl | h'
        · exact ha1A
        · rcases Finset.mem_insert.mp h' with rfl | h''
          · exact ha2A
          · rw [Finset.mem_singleton.mp h'']; exact ha3A)
    (by rw [hA3, Finset.card_insert_of_notMem (by simp [ha12, ha13]),
        Finset.card_pair ha23])).symm
  have hφ_inj : Function.Injective φ := fun u v h ↦ by
    have := congrArg φ h; rwa [hφ_invol, hφ_invol] at this
  have hφ_to_B : ∀ {a : V}, a ∈ A → a ≠ a₁ → φ a ∈ B ∧ φ a ≠ b₁ := fun {a} ha hne ↦ by
    have hnot := hφA_ne a ha
    have hnz1 : φ a ≠ z₁ := fun h ↦ hne (by
      have h1 : φ (φ a) = φ z₁ := congrArg φ h
      rwa [hφ_invol] at h1)
    have hnz2 : φ a ≠ z₂ := fun h ↦
      Finset.disjoint_left.mp hdisjAB ha (by
        have h2 : φ (φ a) = φ z₂ := congrArg φ h
        rw [hφ_invol] at h2; exact h2 ▸ hb1B)
    rcases hV (φ a) with h | h | h | h | h | h
    · exact absurd h hnot.2.1
    · exact absurd h hnot.2.2
    · exact absurd h hnot.1
    · exact ⟨h, fun hb1 ↦ hz2_nAB.1 (hφ_inj hb1 ▸ ha)⟩
    · exact absurd h hnz1
    · exact absurd h hnz2
  set b₂ := φ a₂; set b₃ := φ a₃
  obtain ⟨hb2B, hb2_ne1⟩ := hφ_to_B ha2A ha12.symm
  obtain ⟨hb3B, hb3_ne1⟩ := hφ_to_B ha3A ha13.symm
  have hb23 : b₂ ≠ b₃ := hφ_inj.ne ha23
  have hBeq : B = {b₁, b₂, b₃} := (Finset.eq_of_subset_of_card_le
    (by rintro w hw; rcases Finset.mem_insert.mp hw with rfl | h'
        · exact hb1B
        · rcases Finset.mem_insert.mp h' with rfl | h''
          · exact hb2B
          · rw [Finset.mem_singleton.mp h'']; exact hb3B)
    (by have hb12 : b₁ ≠ b₂ := hb2_ne1.symm
        have hb13 : b₁ ≠ b₃ := hb3_ne1.symm
        rw [hB3, Finset.card_insert_of_notMem (by simp [hb12, hb13]),
          Finset.card_pair hb23])).symm
  have hA_indep : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y := fun hx hy ↦
    not_adj_of_adj_cliqueFree_three htri ((hxA _).mpr hx) ((hxA _).mpr hy)
  have hz_not_x : ∀ z, z = z₁ ∨ z = z₂ → ¬ G.Adj z x₀ ∧ ¬ G.Adj z x₀s := fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact ⟨fun h ↦ hz1_nAB.1 ((hxA _).mp h.symm), fun h ↦ hz1_nAB.2.1 ((hxB _).mp h.symm)⟩
    · exact ⟨fun h ↦ hz2_nAB.1 ((hxA _).mp h.symm), fun h ↦ hz2_nAB.2.1 ((hxB _).mp h.symm)⟩
  have hAx0s_nadj : ∀ {a : V}, a ∈ A → ¬ G.Adj a x₀s := fun {a} ha hadj ↦
    Finset.disjoint_left.mp hdisjAB ha ((hxB _).mp hadj.symm)
  by_cases hz12_adj : G.Adj z₁ z₂
  · obtain ⟨a, haA, hz1a⟩ := (hz_AB z₁ (.inl rfl)).1
    rw [hAeq] at haA
    rcases Finset.mem_insert.mp haA with rfl | h'
    · exact hφ_nadj z₁ hz1a
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · exact antipode_case_two_adj hreg htri φ hφ_nadj hφ_disj hV hdisjAB hAeq hBeq
          ha2A ha3A ha23 hb2B hb3B rfl rfl rfl rfl hz2_nAB.2.1 hz2_nAB.1 hA_indep hAx0s_nadj
          hz_AB hz12_adj hz1a
      · rw [Finset.mem_singleton.mp h''] at hz1a
        have hA' : A = {a₁, a₃, a₂} := by
          rw [hAeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hB' : B = {b₁, b₃, b₂} := by
          rw [hBeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact antipode_case_two_adj hreg htri φ hφ_nadj hφ_disj hV hdisjAB hA' hB'
          ha3A ha2A ha23.symm hb3B hb2B rfl rfl rfl rfl hz2_nAB.2.1 hz2_nAB.1 hA_indep
          hAx0s_nadj hz_AB hz12_adj hz1a
  · by_cases hbothA : G.Adj z₁ a₂ ∧ G.Adj z₁ a₃
    · exact antipode_case_two_both_A hreg htri φ hφ_invol hφ_nadj hφ_disj hV hdisjAB hz12 hAeq
        hBeq ha1A ha2A ha3A ha12 ha13 hb1B hb2B hb3B rfl rfl rfl rfl hz1_nAB hz2_nAB
        (fun a ha ↦ (hxA a).mpr ha) hx0_nB hA_indep hAx0s_nadj hz_not_x hz12_adj ha_B hz_AB
        hbothA.1 hbothA.2
    · obtain ⟨a, haA, hz1a⟩ := (hz_AB z₁ (.inl rfl)).1
      rw [hAeq] at haA
      rcases Finset.mem_insert.mp haA with rfl | h'
      · exact hφ_nadj z₁ hz1a
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact antipode_case_two_one_A hreg htri φ hφ_nadj hφ_disj hV hdisjAB hAeq hBeq
            ha2A hb3B hb1B rfl rfl hb3_ne1 rfl (hz_not_x z₁ (.inl rfl)) hz12_adj hb_A hz1a
            fun h ↦ hbothA ⟨hz1a, h⟩
        · rw [Finset.mem_singleton.mp h''] at hz1a
          have hA' : A = {a₁, a₃, a₂} := by
            rw [hAeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hB' : B = {b₁, b₃, b₂} := by
            rw [hBeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          exact antipode_case_two_one_A hreg htri φ hφ_nadj hφ_disj hV hdisjAB hA' hB'
            ha3A hb2B hb1B rfl rfl hb2_ne1 rfl (hz_not_x z₁ (.inl rfl)) hz12_adj hb_A hz1a
            fun h ↦ hbothA ⟨h, hz1a⟩

private lemma card_ne_ten_of_cubic_diam_three_ndb [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 10) (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam = 3) (hndb : G.IsNicelyDistanceBalancedWith 4) : False := by
  classical
  have hconn := hndb.connected
  obtain ⟨htri, h33⟩ := cor_5_7_cliqueFree_and_distLayer_three_three_empty hreg hdiam hndb
  have h23 : ∀ x y : V, G.Adj x y → (distLayer G x y 2 3).ncard = 1 := fun x y hxy ↦ by
    have h12 := (prop_5_6_ncard_distLayer_one_two hreg hdiam hndb hxy.symm).1
    have hcl := ncard_closerSet_of_diam_eq_three hconn hdiam hxy
    rw [hndb.ncard_closerSet_eq hxy, h12] at hcl; omega
  have huniq : ∀ v : V, ∃! w : V, G.dist v w = 3 := fun v ↦ by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree, hreg v]; decide : 0 < #(G.neighborFinset v))
    have hvy : G.Adj v y := (G.mem_neighborFinset _ _).mp hy
    have hS : distSphere G v 3 = distLayer G y v 2 3 := by
      ext w; simp only [mem_distSphere, mem_distLayer]
      refine ⟨fun h3 ↦ ⟨?_, h3⟩, fun ⟨_, h3⟩ ↦ h3⟩
      have hb := dist_adj_bounds hconn hvy w
      rw [G.dist_comm (u := v) (v := w), G.dist_comm (u := y) (v := w)] at hb
      have hle3 : G.dist w y ≤ 3 := hdiam ▸ dist_le_diam_of_finite hconn w y
      have hne3 : G.dist w y ≠ 3 := fun h3y ↦ by
        have hm : w ∈ distLayer G y v 3 3 := by
          rw [mem_distLayer]; exact ⟨by exact_mod_cast h3y, h3⟩
        rw [h33 y v hvy.symm] at hm; exact hm
      omega
    have hcard1 : (distSphere G v 3).ncard = 1 := by rw [hS]; exact h23 y v hvy.symm
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard1
    refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
    · have hm : w ∈ distSphere G v 3 := hw ▸ Set.mem_singleton w
      rw [mem_distSphere, G.dist_comm] at hm; exact_mod_cast hm
    · have hm : w' ∈ distSphere G v 3 := by rw [mem_distSphere, G.dist_comm]; exact_mod_cast hw'
      rw [hw, Set.mem_singleton_iff] at hm; exact hm
  let φ : V → V := fun v ↦ (huniq v).exists.choose
  have hφ_dist : ∀ v : V, G.dist v (φ v) = 3 := fun v ↦ (huniq v).exists.choose_spec
  have hφ_eq : ∀ {v w : V}, G.dist v w = 3 → w = φ v := fun h ↦ (huniq _).unique h (hφ_dist _)
  have hφ_invol : ∀ v : V, φ (φ v) = v :=
    fun v ↦ (hφ_eq (by rw [G.dist_comm, hφ_dist v])).symm
  have hφ_inj : Function.Injective φ := fun u v h ↦ by
    have := congrArg φ h; rwa [hφ_invol, hφ_invol] at this
  have hφ_nadj : ∀ v : V, ¬ G.Adj v (φ v) := fun v h ↦ by
    have := hφ_dist v; rw [dist_eq_one_iff_adj.mpr h] at this; omega
  have hφ_disj : ∀ v w : V, G.Adj v w → ¬ G.Adj (φ v) w := fun v w hv hw ↦ by
    have := dist_le_two_of_adj_adj hconn hv hw.symm; have := hφ_dist v; omega
  have hφ_dist_le2 : ∀ {v w : V}, w ≠ φ v → G.dist v w ≤ 2 := fun {v w} hne ↦ by
    have hle := hdiam ▸ dist_le_diam_of_finite hconn v w
    have hne3 : G.dist v w ≠ 3 := fun h3 ↦ hne (hφ_eq h3)
    omega
  obtain ⟨x₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set x₀s := φ x₀
  set A := G.neighborFinset x₀
  set B := G.neighborFinset x₀s
  have hA3 : #A = 3 := by rw [card_neighborFinset_eq_degree, hreg x₀]
  have hB3 : #B = 3 := by rw [card_neighborFinset_eq_degree, hreg x₀s]
  have hx0_ne : x₀ ≠ x₀s := fun h ↦ by
    have hd := hφ_dist x₀; change G.dist x₀ x₀s = 3 at hd
    rw [← h, SimpleGraph.dist_self] at hd; omega
  have hx0s_nA : x₀s ∉ A := fun h ↦ hφ_nadj x₀ ((G.mem_neighborFinset _ _).mp h)
  have hx0_nB : x₀ ∉ B := fun h ↦ hφ_nadj x₀ ((G.mem_neighborFinset _ _).mp h).symm
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦
    hφ_disj x₀ w ((G.mem_neighborFinset _ _).mp hwA) ((G.mem_neighborFinset _ _).mp hwB)
  set S₈ : Finset V := insert x₀ (insert x₀s (A ∪ B))
  have hS8_card : #S₈ = 8 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint hdisjAB, hA3, hB3]
    · simp only [Finset.mem_union, not_or]; exact ⟨hx0s_nA, G.notMem_neighborFinset_self x₀s⟩
    · simp only [Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨hx0_ne, G.notMem_neighborFinset_self x₀, hx0_nB⟩
  have hZ_card : #(Finset.univ \ S₈) = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₈), Finset.card_univ, hcard, hS8_card]
  obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ_card
  have hz1_S8 : z₁ ∉ S₈ := (Finset.mem_sdiff.mp (hZeq ▸ Finset.mem_insert_self _ _)).2
  have hz2_S8 : z₂ ∉ S₈ :=
    (Finset.mem_sdiff.mp (hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hz1_nAB : z₁ ∉ A ∧ z₁ ∉ B ∧ z₁ ≠ x₀ ∧ z₁ ≠ x₀s := by
    simp only [S₈, Finset.mem_insert, Finset.mem_union, not_or] at hz1_S8
    exact ⟨hz1_S8.2.2.1, hz1_S8.2.2.2, hz1_S8.1, hz1_S8.2.1⟩
  have hz2_nAB : z₂ ∉ A ∧ z₂ ∉ B ∧ z₂ ≠ x₀ ∧ z₂ ≠ x₀s := by
    simp only [S₈, Finset.mem_insert, Finset.mem_union, not_or] at hz2_S8
    exact ⟨hz2_S8.2.2.1, hz2_S8.2.2.2, hz2_S8.1, hz2_S8.2.1⟩
  have hV : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₁ ∨ v = z₂ := fun v ↦ by
    by_cases hv : v ∈ S₈
    · simp only [S₈, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | rfl | hv | hv <;> tauto
    · have hvZ : v ∈ Finset.univ \ S₈ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hZeq] at hvZ
      rcases Finset.mem_insert.mp hvZ with rfl | hv'
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · rw [Finset.mem_singleton.mp hv']; exact .inr (.inr (.inr (.inr (.inr rfl))))
  have hxA_iff : ∀ a, G.Adj x₀ a ↔ a ∈ A := fun a ↦ (G.mem_neighborFinset x₀ a).symm
  have hxB_iff : ∀ b, G.Adj x₀s b ↔ b ∈ B := fun b ↦ (G.mem_neighborFinset x₀s b).symm
  have hxA : ∀ a ∈ A, G.Adj x₀ a := fun a ha ↦ (hxA_iff a).mpr ha
  have hxB : ∀ b ∈ B, G.Adj x₀s b := fun b hb ↦ (hxB_iff b).mpr hb
  have ha_B : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b := fun a ha ↦ by
    have hne : a ≠ x₀s := fun h ↦ hx0s_nA (h ▸ ha)
    have hne' : a ≠ φ x₀s := fun h ↦ by
      have ha_x0 : a = x₀ := by rwa [hφ_invol] at h
      exact G.loopless.irrefl x₀ (ha_x0 ▸ hxA a ha)
    have hle := hφ_dist_le2 (v := x₀s) (w := a) hne'
    have hna : ¬ G.Adj x₀s a := fun h ↦
      Finset.disjoint_left.mp hdisjAB ha ((hxB_iff a).mp h)
    have h2 : G.dist x₀s a = 2 := by
      have := dist_gt_one_of_not_adj hconn hne.symm hna; omega
    obtain ⟨b, hxb, hab⟩ := exists_common_neighbor_of_dist_eq_two hconn h2
    exact ⟨b, (hxB_iff b).mp hxb, hab.symm⟩
  have hb_A : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a := fun b hb ↦ by
    have hne : b ≠ x₀ := fun h ↦ hx0_nB (h ▸ hb)
    have hne' : b ≠ φ x₀ := fun h ↦ by
      have hb' : b = x₀s := h
      exact G.loopless.irrefl x₀s (hb' ▸ hxB b hb)
    have hle := hφ_dist_le2 (v := x₀) (w := b) hne'
    have hna : ¬ G.Adj x₀ b := fun h ↦
      Finset.disjoint_right.mp hdisjAB hb ((hxA_iff b).mp h)
    have h2 : G.dist x₀ b = 2 := by
      have := dist_gt_one_of_not_adj hconn hne.symm hna; omega
    obtain ⟨a, hxa, hba⟩ := exists_common_neighbor_of_dist_eq_two hconn h2
    exact ⟨a, (hxA_iff a).mp hxa, hba.symm⟩
  have hz_AB : ∀ z, z = z₁ ∨ z = z₂ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b) :=
    fun z hz ↦ by
      have hn : z ∉ A ∧ z ∉ B ∧ z ≠ x₀ ∧ z ≠ x₀s := by
        rcases hz with rfl | rfl <;> [exact hz1_nAB; exact hz2_nAB]
      have h2x0 : G.dist x₀ z = 2 := by
        have hle := hφ_dist_le2 (v := x₀) (w := z) hn.2.2.2
        have hna : ¬ G.Adj x₀ z := fun h ↦ hn.1 ((hxA_iff z).mp h)
        have := dist_gt_one_of_not_adj hconn hn.2.2.1.symm hna; omega
      have h2x0s : G.dist x₀s z = 2 := by
        have hle := hφ_dist_le2 (v := x₀s) (w := z) (by rw [hφ_invol]; exact hn.2.2.1)
        have hna : ¬ G.Adj x₀s z := fun h ↦ hn.2.1 ((hxB_iff z).mp h)
        have := dist_gt_one_of_not_adj hconn hn.2.2.2.symm hna; omega
      obtain ⟨a, hxa, hza⟩ := exists_common_neighbor_of_dist_eq_two hconn h2x0
      obtain ⟨b, hxb, hzb⟩ := exists_common_neighbor_of_dist_eq_two hconn h2x0s
      exact ⟨⟨a, (hxA_iff a).mp hxa, hza.symm⟩, ⟨b, (hxB_iff b).mp hxb, hzb.symm⟩⟩
  have hφA_ne : ∀ a ∈ A, φ a ∉ A ∧ φ a ≠ x₀ ∧ φ a ≠ x₀s := fun a ha ↦
    ⟨fun hφaA ↦ by
      have := dist_le_two_of_adj_adj hconn (hxA a ha).symm (hxA (φ a) hφaA)
      have := hφ_dist a; omega,
     fun h ↦ hx0s_nA (by
      have h1 : φ (φ a) = φ x₀ := congrArg φ h
      rw [hφ_invol] at h1
      have h2 : a = x₀s := h1
      exact h2 ▸ ha),
     fun h ↦ G.loopless.irrefl x₀ (by
      have h1 : φ (φ a) = φ x₀s := congrArg φ h
      rw [hφ_invol, hφ_invol] at h1
      have h2 : a = x₀ := h1
      exact h2 ▸ hxA a ha)⟩
  have hφB_ne : ∀ b ∈ B, φ b ∉ B ∧ φ b ≠ x₀ ∧ φ b ≠ x₀s := fun b hb ↦
    ⟨fun hφbB ↦ by
      have := dist_le_two_of_adj_adj hconn (hxB b hb).symm (hxB (φ b) hφbB)
      have := hφ_dist b; omega,
     fun h ↦ G.loopless.irrefl x₀s (by
      have h1 : φ (φ b) = φ x₀ := congrArg φ h
      rw [hφ_invol] at h1
      have h2 : b = x₀s := h1
      exact h2 ▸ hxB b hb),
     fun h ↦ hx0_nB (by
      have h1 : φ (φ b) = φ x₀s := congrArg φ h
      rw [hφ_invol, hφ_invol] at h1
      have h2 : b = x₀ := h1
      exact h2 ▸ hb)⟩
  by_cases hφz : φ z₁ = z₂
  · refine antipode_case_one hreg htri φ hφ_invol hφ_nadj hφ_disj hV hA3 hB3 hdisjAB hφz hz12
      hz1_nAB hz2_nAB hxA_iff hxB_iff hx0_nB hx0s_nA (fun a ha ↦ ?_) hz_AB (fun z hz w hzw ↦ ?_)
    · have hnot := hφA_ne a ha
      have hnz1 : φ a ≠ z₁ := fun h ↦ hz2_nAB.1 (by
        have h1 : φ (φ a) = φ z₁ := congrArg φ h
        rw [hφ_invol, hφz] at h1; exact h1 ▸ ha)
      have hnz2 : φ a ≠ z₂ := fun h ↦ hz1_nAB.1 (by
        have h1 : φ (φ a) = φ z₂ := congrArg φ h
        rw [hφ_invol, ← hφz, hφ_invol] at h1; exact h1 ▸ ha)
      rcases hV (φ a) with h | h | h | h | h | h
      · exact absurd h hnot.2.1
      · exact absurd h hnot.2.2
      · exact absurd h hnot.1
      · exact h
      · exact absurd h hnz1
      · exact absurd h hnz2
    · have hnw1 : ¬ G.Adj z₁ z₂ := hφz ▸ hφ_nadj z₁
      have hzx : ¬ G.Adj z x₀ ∧ ¬ G.Adj z x₀s := by
        rcases hz with hzz | hzz
        · exact ⟨fun h ↦ hz1_nAB.1 ((hxA_iff z₁).mp (hzz ▸ h.symm)),
            fun h ↦ hz1_nAB.2.1 ((hxB_iff z₁).mp (hzz ▸ h.symm))⟩
        · exact ⟨fun h ↦ hz2_nAB.1 ((hxA_iff z₂).mp (hzz ▸ h.symm)),
            fun h ↦ hz2_nAB.2.1 ((hxB_iff z₂).mp (hzz ▸ h.symm))⟩
      rcases hV w with rfl | rfl | hwA | hwB | hwz1 | hwz2
      · exact absurd hzw hzx.1
      · exact absurd hzw hzx.2
      · exact Finset.mem_union_left B hwA
      · exact Finset.mem_union_right A hwB
      · rcases hz with rfl | rfl
        · have h1 : w = z := hwz1
          exact absurd (h1 ▸ hzw) (G.loopless.irrefl z)
        · exact absurd (hwz1 ▸ hzw).symm hnw1
      · rcases hz with rfl | rfl
        · exact absurd (hwz2 ▸ hzw) hnw1
        · have h2 : w = z := hwz2
          exact absurd (h2 ▸ hzw) (G.loopless.irrefl z)
  · have hφz_or : ∀ z, z = z₁ ∨ z = z₂ → φ z ∈ A ∨ φ z ∈ B := fun z hz ↦ by
      have hn : z ∉ A ∧ z ∉ B ∧ z ≠ x₀ ∧ z ≠ x₀s := by
        rcases hz with rfl | rfl <;> [exact hz1_nAB; exact hz2_nAB]
      have hnx0 : φ z ≠ x₀ := fun h ↦ hn.2.2.2 (by
        have h1 : φ (φ z) = φ x₀ := congrArg φ h
        rwa [hφ_invol] at h1)
      have hnx0s : φ z ≠ x₀s := fun h ↦ hn.2.2.1 (by
        have h1 : φ (φ z) = φ x₀s := congrArg φ h
        rwa [hφ_invol, hφ_invol] at h1)
      have hnz1 : φ z ≠ z₁ := by
        rcases hz with hzz | hzz
        · exact fun h ↦ by
            have hd := hφ_dist z
            rw [h, hzz, SimpleGraph.dist_self] at hd; omega
        · exact fun h ↦ hφz (by
            have h1 : φ (φ z) = φ z₁ := congrArg φ h
            rw [hφ_invol, hzz] at h1; exact h1.symm)
      have hnz2 : φ z ≠ z₂ := by
        rcases hz with hzz | hzz
        · exact fun h ↦ hφz (hzz ▸ h)
        · exact fun h ↦ by
            have hd := hφ_dist z
            rw [h, hzz, SimpleGraph.dist_self] at hd; omega
      rcases hV (φ z) with h | h | h | h | h | h
      · exact absurd h hnx0
      · exact absurd h hnx0s
      · exact .inl h
      · exact .inr h
      · exact absurd h hnz1
      · exact absurd h hnz2
    rcases hφz_or z₁ (.inl rfl) with hz1A | hz1B <;>
      rcases hφz_or z₂ (.inr rfl) with hz2A | hz2B
    · have hsub : B.image φ ⊆ A.erase (φ z₁) := fun w hw ↦ by
        obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hw
        have hnot := hφB_ne b hbB
        have hnz1 : φ b ≠ z₁ := fun h ↦ Finset.disjoint_left.mp hdisjAB (by
          have h1 : φ (φ b) = φ z₁ := congrArg φ h
          rw [hφ_invol] at h1; exact h1 ▸ hz1A) hbB
        have hnz2 : φ b ≠ z₂ := fun h ↦ Finset.disjoint_left.mp hdisjAB (by
          have h1 : φ (φ b) = φ z₂ := congrArg φ h
          rw [hφ_invol] at h1; exact h1 ▸ hz2A) hbB
        have hb_nez1 : φ b ≠ φ z₁ := fun h ↦ hz1_nAB.2.1 (hφ_inj h ▸ hbB)
        refine Finset.mem_erase.mpr ⟨hb_nez1, ?_⟩
        rcases hV (φ b) with h | h | h | h | h | h
        · exact absurd h hnot.2.1
        · exact absurd h hnot.2.2
        · exact h
        · exact absurd h hnot.1
        · exact absurd h hnz1
        · exact absurd h hnz2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem hz1A, hA3, hB3] at hle
      omega
    · exact antipode_case_two hreg htri φ hφ_invol hφ_nadj hφ_disj hV hA3 hB3 hdisjAB hz12
        hz1A hz2B hz1_nAB hz2_nAB hxA_iff hxB_iff hx0_nB hφA_ne ha_B hb_A hz_AB
    · have hV' : ∀ v : V, v = x₀ ∨ v = x₀s ∨ v ∈ A ∨ v ∈ B ∨ v = z₂ ∨ v = z₁ := fun v ↦ by
        rcases hV v with h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inr h))))
        · exact .inr (.inr (.inr (.inr (.inl h))))
      have hz_AB' : ∀ z, z = z₂ ∨ z = z₁ → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b) :=
        fun z hz ↦ hz_AB z hz.symm
      exact antipode_case_two hreg htri φ hφ_invol hφ_nadj hφ_disj hV' hA3 hB3 hdisjAB hz12.symm
        hz2A hz1B hz2_nAB hz1_nAB hxA_iff hxB_iff hx0_nB hφA_ne ha_B hb_A hz_AB'
    · have hsub : A.image φ ⊆ B.erase (φ z₁) := fun w hw ↦ by
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hw
        have hnot := hφA_ne a haA
        have hnz1 : φ a ≠ z₁ := fun h ↦ Finset.disjoint_left.mp hdisjAB haA (by
          have h1 : φ (φ a) = φ z₁ := congrArg φ h
          rw [hφ_invol] at h1; exact h1 ▸ hz1B)
        have hnz2 : φ a ≠ z₂ := fun h ↦ Finset.disjoint_left.mp hdisjAB haA (by
          have h1 : φ (φ a) = φ z₂ := congrArg φ h
          rw [hφ_invol] at h1; exact h1 ▸ hz2B)
        have ha_nez1 : φ a ≠ φ z₁ := fun h ↦ hz1_nAB.1 (hφ_inj h ▸ haA)
        refine Finset.mem_erase.mpr ⟨ha_nez1, ?_⟩
        rcases hV (φ a) with h | h | h | h | h | h
        · exact absurd h hnot.2.1
        · exact absurd h hnot.2.2
        · exact absurd h hnot.1
        · exact h
        · exact absurd h hnz1
        · exact absurd h hnz2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem hz1B, hA3, hB3] at hle
      omega

end TenVertexElimination

/-! ### 2. Characterization of Cubic Regular NDB Graphs of Diameter at Least Three (Theorem 5.8) -/

section MainTheorem

variable {V : Type*}

/-- **Theorem 5.8 (``):** Every finite `3`-regular nicely distance-balanced graph
`G` with diameter `G.diam = d ≥ 3` and index `d + 1` is isomorphic to the `3`-dimensional
hypercube `hypercubeGraph 3`. -/
theorem thm_5_8_cubic_iso_hypercube_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    Nonempty (G ≃g hypercubeGraph 3) := by
  have hd_eq : d = 3 := by
    have h42 := thm_4_2_i hreg hdiam hd3 hndb
    have hne5 := prop_5_1_diam_ne_five hreg hdiam hd3 hndb
    have hne4 := prop_5_5_diam_ne_four hreg hdiam hd3 hndb
    omega
  subst hd_eq
  have hconn := hndb.connected
  obtain ⟨htri, h33⟩ := cor_5_7_cliqueFree_and_distLayer_three_three_empty hreg hdiam hndb
  obtain ⟨x, y, hxy⟩ := hndb.exists_adj
  have h12 := (prop_5_6_ncard_distLayer_one_two hreg hdiam hndb hxy.symm).1
  have h11_emp := distLayer_one_one_eq_empty_of_diam_eq_three hreg hdiam hndb hxy
  have h33_emp := h33 x y hxy
  have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet x y
  have heq := ncard_equidistantSet_of_diam_eq_three hconn hdiam hxy
  rw [hndb.ncard_closerSet_eq hxy, hndb.ncard_closerSet_symm_eq hxy, heq,
    h11_emp, h33_emp, Set.ncard_empty, Nat.card_eq_fintype_card] at hpart
  have hcl_xy := ncard_closerSet_of_diam_eq_three hconn hdiam hxy
  rw [hndb.ncard_closerSet_eq hxy, h12] at hcl_xy
  obtain ⟨a₂₃, ha23_sing⟩ := Set.ncard_eq_one.mp (by omega : (distLayer G x y 2 3).ncard = 1)
  have ha23_mem : a₂₃ ∈ distLayer G x y 2 3 := ha23_sing ▸ Set.mem_singleton a₂₃
  obtain ⟨u₁, u₂, hu12, hu1_mem, hu2_mem, hD12⟩ := exists_pair_of_ncard_eq_two h12
  have hnbr_to_12 : ∀ {w : V}, G.dist w x = 2 → G.dist w y ≠ 1 →
      ∃ u ∈ distLayer G x y 1 2, G.Adj w u := fun {w} hwx hwy_ne1 ↦ by
    obtain ⟨u, hwu, hux⟩ := exists_common_neighbor_of_dist_eq_two hconn hwx
    refine ⟨u, ?_, hwu⟩
    have hb := dist_adj_bounds hconn hux.symm y
    rw [dist_eq_one_iff_adj.mpr hxy] at hb
    have hne0 : G.dist u y ≠ 0 := fun h0 ↦ by
      have h1 := dist_eq_one_iff_adj.mpr hwu
      rw [hconn.dist_eq_zero_iff.mp h0] at h1; exact hwy_ne1 h1
    have hne1 : G.dist u y ≠ 1 := fun h1 ↦ by
      have hmem : u ∈ distLayer G x y 1 1 := by
        rw [mem_distLayer]
        exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hux, by exact_mod_cast h1⟩
      rw [h11_emp] at hmem; exact hmem
    rw [mem_distLayer]
    exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hux, by omega⟩
  have h22_le3 : (distLayer G x y 2 2).ncard ≤ 3 := by
    have ha23_m := mem_distLayer.mp ha23_mem
    obtain ⟨u₀, hu0_12, ha23_u0⟩ :=
      hnbr_to_12 (by omega : G.dist a₂₃ x = 2) (by omega : G.dist a₂₃ y ≠ 1)
    have h12_sub : ∀ {u : V}, u ∈ distLayer G x y 1 2 → G.Adj u x := fun {u} hu ↦
      dist_eq_one_iff_adj.mp (by have := (mem_distLayer.mp hu).1; omega)
    have h22_sub : distLayer G x y 2 2 ⊆
        (G.neighborSet u₁ ∩ distLayer G x y 2 2) ∪
          (G.neighborSet u₂ ∩ distLayer G x y 2 2) := fun w hw ↦ by
      have hwm := mem_distLayer.mp hw
      obtain ⟨u, hu_12, hwu⟩ := hnbr_to_12 (by omega : G.dist w x = 2) (by omega : G.dist w y ≠ 1)
      rw [hD12, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_12
      rcases hu_12 with rfl | rfl
      exacts [.inl ⟨hwu.symm, hw⟩, .inr ⟨hwu.symm, hw⟩]
    have hcard_one_le : ∀ {u : V}, u ∈ distLayer G x y 1 2 → G.Adj u a₂₃ →
        (G.neighborSet u ∩ distLayer G x y 2 2).ncard ≤ 1 := fun {u} hu hua ↦ by
      have hsub : G.neighborSet u ∩ distLayer G x y 2 2 ⊆ G.neighborSet u \ {x, a₂₃} :=
        fun w ⟨hwu, hw22⟩ ↦ ⟨hwu, by
          have hwm := mem_distLayer.mp hw22
          rintro (rfl | rfl)
          · rw [SimpleGraph.dist_self] at hwm; omega
          · omega⟩
      have hsub2 : ({x, a₂₃} : Set V) ⊆ G.neighborSet u := by
        rintro w (rfl | rfl); exacts [h12_sub hu, hua]
      have hxa : x ≠ a₂₃ := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at ha23_m; omega
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff hsub2, G.ncard_neighborSet u, hreg u, Set.ncard_pair hxa] at hle
      exact hle
    have hcard_two_le : ∀ {u : V}, u ∈ distLayer G x y 1 2 →
        (G.neighborSet u ∩ distLayer G x y 2 2).ncard ≤ 2 := fun {u} hu ↦ by
      have hsub : G.neighborSet u ∩ distLayer G x y 2 2 ⊆ G.neighborSet u \ {x} :=
        fun w ⟨hwu, hw22⟩ ↦ ⟨hwu, fun h ↦ by
          have hwm := mem_distLayer.mp hw22; subst h; rw [SimpleGraph.dist_self] at hwm; omega⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (h12_sub hu)), G.ncard_neighborSet u,
        hreg u, Set.ncard_singleton] at hle
      exact hle
    have hle_sum := (Set.ncard_le_ncard h22_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hu0_or : u₀ = u₁ ∨ u₀ = u₂ := by
      simpa only [hD12, Set.mem_insert_iff, Set.mem_singleton_iff] using hu0_12
    rcases hu0_or with rfl | rfl
    · have h1 := hcard_one_le hu1_mem ha23_u0.symm
      have h2 := hcard_two_le hu2_mem
      omega
    · have h1 := hcard_two_le hu1_mem
      have h2 := hcard_one_le hu2_mem ha23_u0.symm
      omega
  obtain ⟨m, hm⟩ := even_card_of_isRegularOfDegree_odd hreg (by decide : Odd 3)
  have hcard_cases : Fintype.card V = 8 ∨ Fintype.card V = 10 := by omega
  rcases hcard_cases with h8 | h10
  · exact nonempty_iso_hypercubeGraph_three_of_cubic_cliqueFree_diam_three h8 hreg htri hdiam
  · exact False.elim (card_ne_ten_of_cubic_diam_three_ndb h10 hreg hdiam hndb)

end MainTheorem

end Papers.arxiv_2105_10655
