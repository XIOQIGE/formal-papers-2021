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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_02500.IntroductionAouchicheHansen

/-!
# Aouchiche–Hansen Radius minus Proximity Bound and Extremal Families

This module formalizes the sharp Aouchiche–Hansen upper bound on $\mathrm{rad}(G) - \pi(G)$ for
finite connected graphs of order $n \ge 3$, together with the extremal equality families $P_n$
($n \ge 4$ even), $C_n$ ($n \ge 4$ even), and the triangle-chord cycle $C_n + e$ ($n \ge 3$
odd), cited in Section 1 of Dankelmann and Mafunda, *On the difference between proximity and other
distance parameters in triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`), under
standard Lean axioms.

## Main declarations

* `radius_sub_proximity_le_aouchiche_hansen`: sharp upper bound on $\mathrm{rad}(G) - \pi(G)$.
* `radius_sub_proximity_pathGraph_even`: equality on even path graphs $P_n$.
* `radius_sub_proximity_cycleGraph_even`: equality on even cycle graphs $C_n$.
* `cycleWithTriangleChord`, `cycleWithTriangleChord_def`, `cycleWithTriangleChord_adj`,
  `radius_sub_proximity_cycleWithTriangleChord_odd`: cycle graph with a triangle chord and
  equality for odd $n \ge 3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`), Section 1:
* `` (lines 146–155): `radius_sub_proximity_le_aouchiche_hansen`,
  `radius_sub_proximity_pathGraph_even`, `radius_sub_proximity_cycleGraph_even`,
  `cycleWithTriangleChord`, `radius_sub_proximity_cycleWithTriangleChord_odd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Radius minus Proximity (Aouchiche–Hansen) -/

section RadiusSubProximityAH

private lemma exists_bfs_tree_of_connected {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (u : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x : V, T.dist u x = G.dist u x := by
  classical
  have := Fintype.ofFinite V
  have hpred : ∀ x : V, x ≠ u → ∃ y : V, G.Adj x y ∧ G.dist u y + 1 = G.dist u x := by
    intro x hne
    obtain ⟨P, hPlen⟩ := hconn.exists_walk_length_eq_dist x u
    cases P with
    | nil => exact False.elim (hne rfl)
    | @cons _ y _ hadj q =>
      have hq : G.dist u y ≤ q.length := G.dist_comm (u := u) (v := y) ▸ SimpleGraph.dist_le q
      have htri : G.dist u x ≤ G.dist u y + 1 :=
        (hconn.dist_triangle (u := u) (v := y) (w := x)).trans (by
          rw [G.dist_eq_one_iff_adj.mpr hadj.symm])
      rw [SimpleGraph.Walk.length_cons, G.dist_comm (u := x) (v := u)] at hPlen
      exact ⟨y, hadj, by omega⟩
  let parent (x : V) : V := if h : x = u then u else (hpred x h).choose
  have hpar_adj : ∀ x ≠ u, G.Adj x (parent x) := fun x hx ↦ by
    simpa [parent, hx] using (hpred x hx).choose_spec.1
  have hpar_dist : ∀ x ≠ u, G.dist u (parent x) + 1 = G.dist u x := fun x hx ↦ by
    simpa [parent, hx] using (hpred x hx).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun a b ↦ (a ≠ u ∧ b = parent a) ∨ (b ≠ u ∧ a = parent b)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨ha, hpa⟩ | ⟨ha, hpa⟩
        · have hadj := hpar_adj a ha; rw [← hpa] at hadj; exact G.loopless.irrefl a hadj
        · have hadj := hpar_adj a ha; rw [← hpa] at hadj; exact G.loopless.irrefl a hadj⟩ }
  have hTG : T ≤ G := fun a b h ↦ by
    rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact hpar_adj a ha
    · exact (hpar_adj b hb).symm
  have hwalk_root : ∀ d (x : V), G.dist u x = d → ∃ w : T.Walk x u, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro x hx
      obtain rfl : x = u := ((hconn u x).dist_eq_zero_iff.mp hx).symm
      exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro x hx
      have hne : x ≠ u := by rintro rfl; simp at hx
      obtain ⟨w, hw⟩ := ih (parent x) (by have := hpar_dist x hne; omega)
      exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨hne, rfl⟩) w, by simp [hw]⟩
  have hT_conn : T.Connected := by
    refine SimpleGraph.connected_iff _ |>.mpr ⟨fun a b ↦ ?_, ⟨u⟩⟩
    obtain ⟨wa, _⟩ := hwalk_root (G.dist u a) a rfl
    obtain ⟨wb, _⟩ := hwalk_root (G.dist u b) b rfl
    exact wa.reachable.trans wb.reachable.symm
  have hT_dist : ∀ x : V, T.dist u x = G.dist u x := fun x ↦ by
    obtain ⟨w, hw⟩ := hwalk_root (G.dist u x) x rfl
    have hle : T.dist u x ≤ G.dist u x :=
      T.dist_comm (u := u) (v := x) ▸ hw ▸ SimpleGraph.dist_le w
    exact le_antisymm hle ((hT_conn u x).dist_anti hTG)
  have hT_acyc : T.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v₀ C hC
    let S : Finset V := C.support.toFinset
    obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image (G.dist u) ⟨v₀, by simp [S]⟩
    have hvC : v ∈ C.support := List.mem_toFinset.mp hvS
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvC
    have h3 := hC.three_le_length
    have hex_pair :
        ∃ a b : V, a ≠ b ∧ a ∈ C.support ∧ b ∈ C.support ∧ T.Adj v a ∧ T.Adj v b := by
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · have hv0 : C.getVert 0 = v := hi_eq
        refine ⟨C.getVert 1, C.getVert (C.length - 1), ?_, C.getVert_mem_support 1,
          C.getVert_mem_support (C.length - 1),
          by rw [← hv0]; exact C.adj_getVert_succ (i := 0) (by omega), ?_⟩
        · intro heq
          have := hC.getVert_injOn (by simp; omega) (by simp; omega) heq
          omega
        · have h1 := C.adj_getVert_succ (i := C.length - 1) (by omega)
          have hv' : C.getVert C.length = v :=
            C.getVert_length.trans C.getVert_zero.symm |>.trans hv0
          rw [Nat.sub_add_cancel (by omega), hv'] at h1
          exact h1.symm
      · rcases eq_or_lt_of_le hi_le with rfl | hilt
        · have hv0 : C.getVert 0 = v := C.getVert_zero.trans C.getVert_length.symm |>.trans hi_eq
          refine ⟨C.getVert 1, C.getVert (C.length - 1), ?_, C.getVert_mem_support 1,
            C.getVert_mem_support (C.length - 1),
            by rw [← hv0]; exact C.adj_getVert_succ (i := 0) (by omega), ?_⟩
          · intro heq
            have := hC.getVert_injOn (by simp; omega) (by simp; omega) heq
            omega
          · have h1 := C.adj_getVert_succ (i := C.length - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega), hi_eq] at h1
            exact h1.symm
        · refine ⟨C.getVert (i - 1), C.getVert (i + 1),
            hC.getVert_sub_one_ne_getVert_add_one hi_le,
            C.getVert_mem_support (i - 1), C.getVert_mem_support (i + 1), ?_, ?_⟩
          · have h1 := C.adj_getVert_succ (i := i - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega), hi_eq] at h1
            exact h1.symm
          · rw [← hi_eq]; exact C.adj_getVert_succ (i := i) hilt
    obtain ⟨a, b, hab, haS, hbS, hva, hvb⟩ := hex_pair
    have hda : G.dist u a ≤ G.dist u v := hvmax a (List.mem_toFinset.mpr haS)
    have hdb : G.dist u b ≤ G.dist u v := hvmax b (List.mem_toFinset.mpr hbS)
    have hpa : a = parent v := by
      rcases hva with ⟨_, rfl⟩ | ⟨hb, hv⟩
      · rfl
      · exfalso; have := hpar_dist a hb; rw [← hv] at this; omega
    have hpb : b = parent v := by
      rcases hvb with ⟨_, rfl⟩ | ⟨hb, hv⟩
      · rfl
      · exfalso; have := hpar_dist b hb; rw [← hv] at this; omega
    exact hab (hpa.trans hpb.symm)
  exact ⟨T, hTG, ⟨hT_conn, hT_acyc⟩, hT_dist⟩

private lemma radius_sub_proximity_rhs_mul {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 1) *
        (if Odd n then ((n : ℝ) - 1) / 4 - 1 / ((n : ℝ) - 1)
         else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4)) =
      if Odd n then (((n / 2) ^ 2 - 1 : ℕ) : ℝ) else (((n / 2) ^ 2 - n / 2 : ℕ) : ℝ) := by
  split_ifs with hodd
  · obtain ⟨m, rfl⟩ := hodd
    have hm : 1 ≤ m := by omega
    rw [show (2 * m + 1) / 2 = m by omega, Nat.cast_sub (by nlinarith : 1 ≤ m ^ 2), Nat.cast_pow,
      Nat.cast_one]
    push_cast
    have hne : (2 : ℝ) * m ≠ 0 := by positivity
    field_simp; ring
  · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hm : 2 ≤ m := by omega
    rw [show (m + m) / 2 = m by omega, Nat.cast_sub (by nlinarith : m ≤ m ^ 2), Nat.cast_pow]
    push_cast
    have h2r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show (m : ℝ) + m = 2 * (m : ℝ) by ring]
    have hne : 4 * (2 * (m : ℝ)) - 4 ≠ 0 := by linarith
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring

/-- Upper bound for radius minus proximity on finite connected graphs of order $n \ge 3$
(Aouchiche–Hansen). -/
theorem radius_sub_proximity_le_aouchiche_hansen
    {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hcard : Fintype.card V = n) :
    (graphRadius G : ℝ) - proximity G ≤
      if Odd n then ((n : ℝ) - 1) / 4 - 1 / ((n : ℝ) - 1)
      else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  obtain ⟨T, hTG, hT, hTdist⟩ := exists_bfs_tree_of_connected G hconn u
  have htr_eq : T.transmission u = G.transmission u := by
    simp only [SimpleGraph.transmission_def, hTdist]
  have hr_le : graphRadius G ≤ (T.diam + 1) / 2 :=
    (graphRadius_le_of_le hTG hT.connected).trans (graphRadius_tree_le_diam_add_one_div_two T hT)
  obtain ⟨htr, hd_le⟩ := transmission_median_ge_of_diam T hn hT.connected hcard u
  have hd_pos : 1 ≤ T.diam := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have := (hT.connected x y).pos_dist_of_ne hxy
    have := T.dist_le_diam hT.connected.ediam_ne_top (u := x) (v := y)
    omega
  let k : ℕ := (T.diam + 1) / 2
  have hk_ge : 1 ≤ k := by omega
  have hk_le : 2 * k ≤ n := by omega
  have hquad : ((n : ℤ) - 1) * (graphRadius G : ℤ) - G.transmission u ≤
      -(k : ℤ) ^ 2 + ((n : ℤ) + 1) * k - n := by
    have hr_z : (graphRadius G : ℤ) ≤ k := by exact_mod_cast hr_le
    have hmul_le : ((n : ℤ) - 1) * (graphRadius G : ℤ) ≤ ((n : ℤ) - 1) * k :=
      mul_le_mul_of_nonneg_left hr_z (by omega)
    rcases Nat.even_or_odd (T.diam + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hkm : k = m := by dsimp [k]; omega
      have hdiv : (T.diam + 1) ^ 2 / 4 = k ^ 2 := by
        rw [hm, show (m + m) ^ 2 = 4 * m ^ 2 by ring, Nat.mul_div_right _ (by decide), hkm]
      have htr' : (k : ℤ) ^ 2 + n - 2 * k ≤ G.transmission u := by
        rw [htr_eq] at htr; rw [hdiv] at htr
        zify [show T.diam ≤ n - 1 from hd_le, show 1 ≤ n from by omega] at htr ⊢; omega
      linarith
    · have hkm : k = m := by dsimp [k]; omega
      have hd_eq : T.diam = 2 * k := by omega
      have hdiv : (T.diam + 1) ^ 2 / 4 = k * (k + 1) := by
        have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
        rw [hm, this]; have hq : (4 * (m * (m + 1)) + 1) / 4 = m * (m + 1) := by omega
        rw [hq, hkm]
      have htr' : (k : ℤ) ^ 2 - k + n - 1 ≤ G.transmission u := by
        rw [htr_eq, hdiv, hd_eq, Nat.sub_sub] at htr
        zify [show 2 * k + 1 ≤ n by omega] at htr ⊢; nlinarith
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrhs := radius_sub_proximity_rhs_mul hn
  rw [mul_comm ((n : ℝ) - 1)] at hrhs
  rw [← hu, avgDist_def, hcard, ← mul_div_cancel_right₀ (graphRadius G : ℝ) hden.ne',
    ← sub_div, div_le_iff₀ hden, hrhs]
  split_ifs with hodd
  · obtain ⟨m, hm⟩ := hodd
    have hkm : (k : ℤ) ≤ m := by omega
    have hcast : (((n / 2) ^ 2 - 1 : ℕ) : ℤ) = (m : ℤ) ^ 2 - 1 := by
      have hm1 : 1 ≤ m := by omega
      rw [hm, show (2 * m + 1) / 2 = m by omega]; zify [show 1 ≤ m ^ 2 by nlinarith]
    have hfinal : ((n : ℤ) - 1) * (graphRadius G : ℤ) - G.transmission u ≤
        (((n / 2) ^ 2 - 1 : ℕ) : ℤ) := by
      rw [hcast]; have hn_z : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hm
      nlinarith [sq_nonneg ((m : ℤ) - k)]
    rw [mul_comm (graphRadius G : ℝ)]
    exact_mod_cast hfinal
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
    have hkm : (k : ℤ) ≤ m := by omega
    have hcast : (((n / 2) ^ 2 - n / 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - m := by
      have hm1 : 2 ≤ m := by omega
      rw [hm, show (m + m) / 2 = m by omega]; zify [show m ≤ m ^ 2 by nlinarith]
    have hfinal : ((n : ℤ) - 1) * (graphRadius G : ℤ) - G.transmission u ≤
        (((n / 2) ^ 2 - n / 2 : ℕ) : ℤ) := by
      rw [hcast]; have hn_z : (n : ℤ) = m + m := by exact_mod_cast hm
      nlinarith [sq_nonneg ((m : ℤ) - k)]
    rw [mul_comm (graphRadius G : ℝ)]
    exact_mod_cast hfinal

/-- Equality in `radius_sub_proximity_le_aouchiche_hansen` is achieved by the even path graph
$P_n$ ($n \ge 4$ even). -/
theorem radius_sub_proximity_pathGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (graphRadius (SimpleGraph.pathGraph n) : ℝ) - proximity (SimpleGraph.pathGraph n) =
      ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
  have hconn : (SimpleGraph.pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hle := radius_sub_proximity_le_aouchiche_hansen (SimpleGraph.pathGraph n) (by omega)
    hconn (Fintype.card_fin n)
  split_ifs at hle with hodd'
  case pos => exact absurd heven (Nat.not_even_iff_odd.mpr hodd')
  obtain ⟨m, rfl⟩ := heven
  have hrad : m ≤ graphRadius (SimpleGraph.pathGraph (m + m)) := by
    rw [le_graphRadius_iff_of_connected hconn]
    intro u
    by_cases hu : u.val < m
    · have hdist : (SimpleGraph.pathGraph (m + m)).dist u ⟨m + m - 1, by omega⟩ ≥ m := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]; dsimp; omega
      calc (m : ℕ∞) ≤ ((SimpleGraph.pathGraph (m + m)).dist u ⟨m + m - 1, by omega⟩ : ℕ∞) :=
            Nat.cast_le.mpr hdist
        _ = (SimpleGraph.pathGraph (m + m)).edist u ⟨m + m - 1, by omega⟩ :=
            (hconn u ⟨m + m - 1, by omega⟩).coe_dist_eq_edist
        _ ≤ (SimpleGraph.pathGraph (m + m)).eccent u :=
            (SimpleGraph.pathGraph (m + m)).edist_le_eccent
    · have hdist : (SimpleGraph.pathGraph (m + m)).dist u ⟨0, by omega⟩ ≥ m := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]; dsimp; omega
      calc (m : ℕ∞) ≤ ((SimpleGraph.pathGraph (m + m)).dist u ⟨0, by omega⟩ : ℕ∞) :=
            Nat.cast_le.mpr hdist
        _ = (SimpleGraph.pathGraph (m + m)).edist u ⟨0, by omega⟩ :=
            (hconn u ⟨0, by omega⟩).coe_dist_eq_edist
        _ ≤ (SimpleGraph.pathGraph (m + m)).eccent u :=
            (SimpleGraph.pathGraph (m + m)).edist_le_eccent
  let u₀ : Fin (m + m) := ⟨(m + m) / 2, by omega⟩
  have htr : (SimpleGraph.pathGraph (m + m)).transmission u₀ = m ^ 2 := by
    rw [transmission_pathGraph_mid (by omega), show (m + m) ^ 2 = 4 * m ^ 2 by ring,
      Nat.mul_div_right _ (by decide)]
  have hden : (0 : ℝ) < ((m + m : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have havg_eq : (m : ℝ) - avgDist (SimpleGraph.pathGraph (m + m)) u₀ =
      (((m + m : ℕ) : ℝ) - 1) / 4 - 1 / (4 * ((m + m : ℕ) : ℝ) - 4) := by
    rw [avgDist_def, Fintype.card_fin, htr]
    apply mul_left_cancel₀ hden.ne'
    have h2r : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    rw [show ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    have h4 : 4 * (2 * (m : ℝ)) - 4 ≠ 0 := by linarith
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; push_cast; ring
  have hge' : (((m + m : ℕ) : ℝ) - 1) / 4 - 1 / (4 * ((m + m : ℕ) : ℝ) - 4) ≤
      (graphRadius (SimpleGraph.pathGraph (m + m)) : ℝ) -
        proximity (SimpleGraph.pathGraph (m + m)) := by
    have hrad_r : (m : ℝ) ≤ graphRadius (SimpleGraph.pathGraph (m + m)) := by exact_mod_cast hrad
    have hprox_r := proximity_le_avgDist (SimpleGraph.pathGraph (m + m)) u₀
    linarith
  exact le_antisymm hle hge'

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj v (v + ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]; right
  have h1 : (⟨1 % (m + 2), Nat.mod_lt 1 (by omega)⟩ : Fin (m + 2)) = 1 := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  rw [h1]; exact add_sub_cancel_left v 1

private lemma walk_cycleGraph_add {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    ∀ d : ℕ, ∃ q : (SimpleGraph.cycleGraph n).Walk x (x + ⟨d % n, Nat.mod_lt _ (by omega)⟩),
      q.length = d
  | 0 => by
    have : NeZero n := ⟨by omega⟩
    have h0 : x = x + ⟨0 % n, Nat.mod_lt 0 (by omega)⟩ := by simp
    exact ⟨SimpleGraph.Walk.nil.copy rfl h0, by simp⟩
  | d + 1 => by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨q, hq⟩ := walk_cycleGraph_add hn x d
    let y : Fin n := x + ⟨d % n, Nat.mod_lt _ (by omega)⟩
    have hadj : (SimpleGraph.cycleGraph n).Adj y (y + ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) :=
      cycleGraph_adj_add_one hn y
    have hsum : y + ⟨1 % n, Nat.mod_lt 1 (by omega)⟩ =
        x + ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [y]; apply Fin.ext; simp only [Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_add_mod, Nat.add_assoc]
      have h1 : (d % n + 1) % n = (d + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod x.val, h1, Nat.mod_add_mod]
    exact ⟨(q.concat hadj).copy rfl hsum, by simp [hq]⟩

private lemma dist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (SimpleGraph.cycleGraph n).dist x y = min (y - x).val (x - y).val := by
  have : NeZero n := ⟨by omega⟩
  have hup1 : (SimpleGraph.cycleGraph n).dist x y ≤ (y - x).val := by
    obtain ⟨q, hq⟩ := walk_cycleGraph_add hn x (y - x).val
    have hy : x + ⟨(y - x).val % n, Nat.mod_lt _ (by omega)⟩ = y := by
      have : (⟨(y - x).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = y - x :=
        Fin.ext (Nat.mod_eq_of_lt (y - x).isLt)
      rw [this]; abel
    exact (SimpleGraph.dist_le (q.copy rfl hy)).trans_eq (by simp [hq])
  have hup2 : (SimpleGraph.cycleGraph n).dist x y ≤ (x - y).val := by
    obtain ⟨q, hq⟩ := walk_cycleGraph_add hn y (x - y).val
    have hx : y + ⟨(x - y).val % n, Nat.mod_lt _ (by omega)⟩ = x := by
      have : (⟨(x - y).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x - y :=
        Fin.ext (Nat.mod_eq_of_lt (x - y).isLt)
      rw [this]; abel
    rw [SimpleGraph.dist_comm]
    exact (SimpleGraph.dist_le (q.copy rfl hx)).trans_eq (by simp [hq])
  let pot (z : Fin n) : ℕ := min (z - x).val (x - z).val
  have hstep : ∀ a b, (SimpleGraph.cycleGraph n).Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hadd1 : ∀ w : Fin (m + 2),
        (w + 1).val = if w.val + 1 < m + 2 then w.val + 1 else 0 := fun w ↦ by
      rw [Fin.val_add, Fin.val_one]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have := w.isLt; rw [show w.val + 1 = m + 2 by omega, Nat.mod_self]
    have hstep_unit : ∀ u : Fin (m + 2),
        pot (u + 1) ≤ pot u + 1 ∧ pot u ≤ pot (u + 1) + 1 := by
      intro u
      by_cases hux : u = x
      · subst hux; dsimp [pot]; rw [sub_self, Fin.val_zero]
        have h1 : (u + 1 - u).val = 1 := by rw [show u + 1 - u = 1 by abel, Fin.val_one]
        rw [h1]; omega
      · by_cases hvx : u + 1 = x
        · have hpu1 : pot (u + 1) = 0 := by simp [pot, hvx]
          have h1 : (x - u).val = 1 := by rw [← hvx, show u + 1 - u = 1 by abel, Fin.val_one]
          rw [hpu1]; dsimp [pot]; rw [h1]; omega
        · have h1 : (u + 1 - x).val = (u - x).val + 1 := by
            have hne : u - x + 1 ≠ 0 := by
              intro h; apply hvx; calc u + 1 = (u - x + 1) + x := by abel
                _ = x := by rw [h, zero_add]
            have hlt : (u - x).val + 1 < m + 2 := by
              by_contra hge
              have : (u - x).val = m + 1 := by have := (u - x).isLt; omega
              apply hne; apply Fin.ext; simp [Fin.val_add, this]
            rw [show u + 1 - x = (u - x) + 1 by abel, hadd1]; split_ifs; omega
          have h2 : (x - u).val = (x - (u + 1)).val + 1 := by
            have hne : x - (u + 1) + 1 ≠ 0 := by
              intro h; apply hux; calc u = x - (x - (u + 1) + 1) := by abel
                _ = x := by rw [h, sub_zero]
            have hlt : (x - (u + 1)).val + 1 < m + 2 := by
              by_contra hge
              have : (x - (u + 1)).val = m + 1 := by have := (x - (u + 1)).isLt; omega
              apply hne; apply Fin.ext; simp [Fin.val_add, this]
            rw [show x - u = (x - (u + 1)) + 1 by abel, hadd1]; split_ifs; omega
          dsimp [pot]; omega
    rcases SimpleGraph.cycleGraph_adj.mp hab with h | h
    · have ha : a = b + 1 := by rw [← h]; abel
      rw [ha]; exact (hstep_unit b).2
    · have hb : b = a + 1 := by rw [← h]; abel
      rw [hb]; exact (hstep_unit a).1
  have hwalk : ∀ u z (q : (SimpleGraph.cycleGraph n).Walk u z), pot z ≤ pot u + q.length := by
    intro u z q; induction q with
    | nil => omega
    | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
  obtain ⟨q, hq⟩ := (SimpleGraph.preconnected_cycleGraph x y).exists_walk_length_eq_dist
  have hpotx : pot x = 0 := by simp [pot]
  have hlow := hwalk x y q
  rw [hpotx, zero_add, hq] at hlow
  exact le_antisymm (le_min hup1 hup2) hlow

/-- Equality in `radius_sub_proximity_le_aouchiche_hansen` is achieved by the even cycle graph
$C_n$ ($n \ge 4$ even). -/
theorem radius_sub_proximity_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (graphRadius (SimpleGraph.cycleGraph n) : ℝ) - proximity (SimpleGraph.cycleGraph n) =
      ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  have : NeZero (m + m) := ⟨by omega⟩
  have hconn : (SimpleGraph.cycleGraph (m + m)).Connected := by
    rw [show m + m = (m + m - 1) + 1 by omega]
    exact SimpleGraph.connected_cycleGraph_add_one
  have hle := radius_sub_proximity_le_aouchiche_hansen (SimpleGraph.cycleGraph (m + m)) (by omega)
    hconn (Fintype.card_fin (m + m))
  split_ifs at hle with hodd'
  case pos => exact absurd ⟨m, rfl⟩ (Nat.not_even_iff_odd.mpr hodd')
  have hrad : m ≤ graphRadius (SimpleGraph.cycleGraph (m + m)) := by
    rw [le_graphRadius_iff_of_connected hconn]
    intro u
    let v : Fin (m + m) := u + ⟨m, by omega⟩
    have hvu : (v - u).val = m := by rw [show v - u = ⟨m, by omega⟩ by dsimp [v]; abel]
    have huv : (u - v).val = m := by
      have hneg : u - v = -(⟨m, by omega⟩ : Fin (m + m)) := by dsimp [v]; abel
      rw [hneg, Fin.val_neg']; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdist : (SimpleGraph.cycleGraph (m + m)).dist u v = m := by
      rw [dist_cycleGraph (by omega), hvu, huv, min_self]
    calc (m : ℕ∞) ≤ ((SimpleGraph.cycleGraph (m + m)).dist u v : ℕ∞) := Nat.cast_le.mpr hdist.ge
      _ = (SimpleGraph.cycleGraph (m + m)).edist u v := (hconn u v).coe_dist_eq_edist
      _ ≤ (SimpleGraph.cycleGraph (m + m)).eccent u :=
        (SimpleGraph.cycleGraph (m + m)).edist_le_eccent
  have htr : (SimpleGraph.cycleGraph (m + m)).transmission ⟨0, by omega⟩ = m ^ 2 := by
    rw [SimpleGraph.transmission_def]
    have hd : ∀ j : Fin (m + m), (SimpleGraph.cycleGraph (m + m)).dist ⟨0, by omega⟩ j =
        min j.val (m + m - j.val) := fun j ↦ by
      rw [dist_cycleGraph (by omega)]
      have h0 : (⟨0, by omega⟩ : Fin (m + m)) = 0 := rfl
      rw [h0, sub_zero, zero_sub, Fin.val_neg']
      rcases eq_or_ne j.val 0 with hj | hj
      · have hj0 : j = 0 := Fin.ext hj
        simp [hj0]
      · rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    simp_rw [hd]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ min j (m + m - j)) (m + m),
      ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ m + m)]
    have hleft : ∑ j ∈ Finset.range m, min j (m + m - j) = ∑ j ∈ Finset.range m, j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; omega
    have hright : ∑ j ∈ Finset.Ico m (m + m), min j (m + m - j) =
        ∑ x ∈ Finset.range m, (x + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show m + m - m = m by omega,
        ← Finset.sum_range_reflect (fun x ↦ x + 1) m]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [Finset.mem_range] at hx; omega
    rw [hleft, hright, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨p, hp⟩ := Nat.even_mul_pred_self m
    have hm_mul : m * (m - 1) = 2 * p := by rw [hp, two_mul]
    rw [hm_mul, Nat.mul_div_right _ (by decide)]
    have : 2 * p = m * (m - 1) := hm_mul.symm
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hden : (0 : ℝ) < ((m + m : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have havg_eq : (m : ℝ) - avgDist (SimpleGraph.cycleGraph (m + m)) ⟨0, by omega⟩ =
      (((m + m : ℕ) : ℝ) - 1) / 4 - 1 / (4 * ((m + m : ℕ) : ℝ) - 4) := by
    rw [avgDist_def, Fintype.card_fin, htr]
    apply mul_left_cancel₀ hden.ne'
    have h2r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    have h4 : 4 * (2 * (m : ℝ)) - 4 ≠ 0 := by linarith
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; push_cast; ring
  have hge : (((m + m : ℕ) : ℝ) - 1) / 4 - 1 / (4 * ((m + m : ℕ) : ℝ) - 4) ≤
      (graphRadius (SimpleGraph.cycleGraph (m + m)) : ℝ) -
        proximity (SimpleGraph.cycleGraph (m + m)) := by
    have hrad_r : (m : ℝ) ≤ graphRadius (SimpleGraph.cycleGraph (m + m)) := by exact_mod_cast hrad
    have hprox_r := proximity_le_avgDist (SimpleGraph.cycleGraph (m + m)) ⟨0, by omega⟩
    linarith
  exact le_antisymm hle hge

/-- Cycle graph on `Fin n` augmented with the triangle-forming chord `{0, 2}` (when `3 ≤ n`). -/
def cycleWithTriangleChord (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (SimpleGraph.cycleGraph n).Adj u v ∨
    (3 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hn, h02 | h20⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hn, Or.inr ⟨h02.2, h02.1⟩⟩
    · exact Or.inr ⟨hn, Or.inl ⟨h20.2, h20.1⟩⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨_, h02 | h20⟩
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl u h
    · omega
    · omega⟩

/-- Definitional expansion of `cycleWithTriangleChord`. -/
theorem cycleWithTriangleChord_def (n : ℕ) :
    cycleWithTriangleChord n =
      { Adj := fun u v ↦ (SimpleGraph.cycleGraph n).Adj u v ∨
          (3 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with h | ⟨hn, h02 | h20⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨hn, Or.inr ⟨h02.2, h02.1⟩⟩
          · exact Or.inr ⟨hn, Or.inl ⟨h20.2, h20.1⟩⟩⟩
        loopless := ⟨fun u h ↦ by
          rcases h with h | ⟨_, h02 | h20⟩
          · exact (SimpleGraph.cycleGraph n).loopless.irrefl u h
          · omega
          · omega⟩ } := rfl

/-- Adjacency characterization of `cycleWithTriangleChord`. -/
@[simp, grind =] theorem cycleWithTriangleChord_adj (n : ℕ) (u v : Fin n) :
    (cycleWithTriangleChord n).Adj u v ↔
      (SimpleGraph.cycleGraph n).Adj u v ∨
        (3 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0))) := Iff.rfl

private def cycleWithTriangleChordReflect {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    cycleWithTriangleChord n ≃g cycleWithTriangleChord n :=
  let two : Fin n := ⟨2 % n, Nat.mod_lt 2 (by omega)⟩
  { toFun := fun u ↦ two - u
    invFun := fun u ↦ two - u
    left_inv := fun u ↦ by dsimp only; rw [sub_eq_add_neg, neg_sub, add_comm, sub_add_cancel]
    right_inv := fun u ↦ by dsimp only; rw [sub_eq_add_neg, neg_sub, add_comm, sub_add_cancel]
    map_rel_iff' := fun {u v} ↦ by
      have h2 : two.val = 2 := Nat.mod_eq_of_lt (by omega)
      have hsub_0 : ∀ w : Fin n, (two - w).val = 0 ↔ w.val = 2 := fun w ↦ by
        constructor
        · intro hw; have hwe : two - w = 0 := Fin.ext hw
          have : w = two := (sub_eq_zero.mp hwe).symm
          rw [this, h2]
        · intro hw; have hwe : w = two := Fin.ext (by omega)
          rw [hwe, sub_self, Fin.val_zero]
      have hsub_2 : ∀ w : Fin n, (two - w).val = 2 ↔ w.val = 0 := fun w ↦ by
        constructor
        · intro hw; have hwe : two - w = two := Fin.ext (by omega)
          have : w = 0 := sub_eq_self.mp hwe
          rw [this, Fin.val_zero]
        · intro hw; have hwe : w = 0 := Fin.ext hw
          rw [hwe, sub_zero, h2]
      change (cycleWithTriangleChord n).Adj (two - u) (two - v) ↔
        (cycleWithTriangleChord n).Adj u v
      simp only [cycleWithTriangleChord_adj, SimpleGraph.cycleGraph_adj']
      rw [hsub_0 u, hsub_0 v, hsub_2 u, hsub_2 v]
      have hdiff : (two - u) - (two - v) = v - u := by abel
      have hdiff' : (two - v) - (two - u) = u - v := by abel
      rw [hdiff, hdiff']; tauto }

private lemma fin_sub_val_eq_one {n : ℕ} (_hn : 3 ≤ n) {a b : Fin n} (h : (a - b).val = 1) :
    a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  rcases lt_or_ge a.val b.val with hlt | hle
  · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := a.isLt; have := b.isLt; omega
  · rw [Fin.sub_val_of_le hle] at h; omega

private lemma cycleWithTriangleChord_mid_step (k x' a b : ℕ)
    (hk : 2 ≤ k) (hx1 : 2 ≤ x') (hx2 : x' ≤ k + 1) (ha : a < 2 * k + 1) (hb : b < 2 * k + 1)
    (hadj : a = b + 1 ∨ b = a + 1 ∨ (a = 0 ∧ b = 2 * k) ∨ (b = 0 ∧ a = 2 * k) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :
    min (if x' ≤ b then b - x' else b + (2 * k + 1) - x')
        (if b ≤ x' then (if b = 0 then x' - 1 else x' - b) else x' + (2 * k + 1) - b - 1) ≤
      min (if x' ≤ a then a - x' else a + (2 * k + 1) - x')
        (if a ≤ x' then (if a = 0 then x' - 1 else x' - a) else x' + (2 * k + 1) - a - 1) + 1 := by
  rcases hadj with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases eq_or_ne b 0 with rfl | hb0
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; split_ifs <;> omega
    · have hb1 : ¬ b + 1 = 0 := by omega
      simp only [hb1, hb0, ↓reduceIte]; split_ifs <;> omega
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; split_ifs <;> omega
    · have ha1 : ¬ a + 1 = 0 := by omega
      simp only [ha1, ha0, ↓reduceIte]; split_ifs <;> omega
  all_goals (split_ifs <;> omega)

private lemma cycleWithTriangleChord_zero_step (k a b : ℕ)
    (hk : 2 ≤ k) (ha : a < 2 * k + 1) (hb : b < 2 * k + 1)
    (hadj : a = b + 1 ∨ b = a + 1 ∨ (a = 0 ∧ b = 2 * k) ∨ (b = 0 ∧ a = 2 * k) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :
    (if b ≤ 1 then b else if b ≤ k + 1 then b - 1 else 2 * k + 1 - b) ≤
      (if a ≤ 1 then a else if a ≤ k + 1 then a - 1 else 2 * k + 1 - a) + 1 := by
  rcases hadj with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> omega

private lemma cycleWithTriangleChord_exists_dist_ge {k : ℕ} (hk : 2 ≤ k) (x : Fin (2 * k + 1)) :
    ∃ y : Fin (2 * k + 1), k ≤ (cycleWithTriangleChord (2 * k + 1)).dist x y := by
  let G := cycleWithTriangleChord (2 * k + 1)
  have hconn : G.Connected := by
    change (cycleWithTriangleChord ((2 * k) + 1)).Connected
    exact SimpleGraph.connected_cycleGraph_add_one.mono fun _ _ ↦ Or.inl
  have hstep_nat : ∀ a b : Fin (2 * k + 1), G.Adj a b →
      a.val = b.val + 1 ∨ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = 2 * k) ∨
        (b.val = 0 ∧ a.val = 2 * k) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) := by
    intro a b hab
    rcases hab with hcyc | ⟨_, ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩⟩
    · rcases SimpleGraph.cycleGraph_adj'.mp hcyc with h | h
      · rcases fin_sub_val_eq_one (by omega) h with hab' | ⟨ha, hb⟩
        · exact Or.inl hab'
        · exact Or.inr (Or.inr (Or.inl ⟨ha, by simpa using hb⟩))
      · rcases fin_sub_val_eq_one (by omega) h with hba' | ⟨hb, ha⟩
        · exact Or.inr (Or.inl hba')
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, by simpa using ha⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hb2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha2, hb0⟩))))
  have hmid_case : ∀ x' : Fin (2 * k + 1), 2 ≤ x'.val → x'.val ≤ k + 1 →
      ∃ y : Fin (2 * k + 1), k ≤ G.dist x' y := by
    intro x' hx1 hx2
    let fwd (z : Fin (2 * k + 1)) : ℕ :=
      if x'.val ≤ z.val then z.val - x'.val else z.val + (2 * k + 1) - x'.val
    let bwd (z : Fin (2 * k + 1)) : ℕ :=
      if z.val ≤ x'.val then (if z.val = 0 then x'.val - 1 else x'.val - z.val)
      else x'.val + (2 * k + 1) - z.val - 1
    let pot (z : Fin (2 * k + 1)) : ℕ := min (fwd z) (bwd z)
    have hstep : ∀ a b, G.Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦
      cycleWithTriangleChord_mid_step k x'.val a.val b.val hk hx1 hx2 a.isLt b.isLt
        (hstep_nat a b hab)
    have hwalk : ∀ u z (q : G.Walk u z), pot z ≤ pot u + q.length := fun u z q ↦ by
      induction q with
      | nil => omega
      | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
    let y : Fin (2 * k + 1) :=
      if h : x'.val + k < 2 * k + 1 then ⟨x'.val + k, h⟩ else ⟨0, by omega⟩
    obtain ⟨q, hq⟩ := (hconn x' y).exists_walk_length_eq_dist
    have hpotx : pot x' = 0 := by dsimp only [pot, fwd, bwd]; split_ifs <;> omega
    have hpoty : pot y = k := by
      have hy_val : y.val = if x'.val + k < 2 * k + 1 then x'.val + k else 0 := by
        dsimp [y]; split_ifs <;> rfl
      dsimp only [pot, fwd, bwd]; rw [hy_val]; split_ifs <;> omega
    have hres := hwalk x' y q
    rw [hpotx, hpoty, zero_add, hq] at hres
    exact ⟨y, hres⟩
  by_cases hx0 : x.val = 0
  · let pot (z : Fin (2 * k + 1)) : ℕ :=
      if z.val ≤ 1 then z.val else if z.val ≤ k + 1 then z.val - 1 else 2 * k + 1 - z.val
    have hstep : ∀ a b, G.Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦
      cycleWithTriangleChord_zero_step k a.val b.val hk a.isLt b.isLt (hstep_nat a b hab)
    have hwalk : ∀ u z (q : G.Walk u z), pot z ≤ pot u + q.length := fun u z q ↦ by
      induction q with
      | nil => omega
      | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
    let y : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
    obtain ⟨q, hq⟩ := (hconn x y).exists_walk_length_eq_dist
    have hpotx : pot x = 0 := by dsimp only [pot]; split_ifs <;> omega
    have hpoty : pot y = k := by
      have hy_val : y.val = k + 1 := rfl
      dsimp only [pot]; rw [hy_val]; split_ifs <;> omega
    have hres := hwalk x y q
    rw [hpotx, hpoty, zero_add, hq] at hres
    exact ⟨y, hres⟩
  · by_cases hx1 : x.val = 1
    · let pot (z : Fin (2 * k + 1)) : ℕ := (SimpleGraph.cycleGraph (2 * k + 1)).dist x z
      have hconnC : (SimpleGraph.cycleGraph (2 * k + 1)).Connected :=
        SimpleGraph.connected_cycleGraph_add_one
      have hx_eq : x = ⟨1, by omega⟩ := Fin.ext hx1
      have hd0 : pot ⟨0, by omega⟩ = 1 := by
        dsimp only [pot]; rw [hx_eq, dist_cycleGraph (by omega)]
        have h1 : ((⟨0, by omega⟩ : Fin (2 * k + 1)) - ⟨1, by omega⟩).val = 2 * k := by
          rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])]; dsimp
        have h2 : ((⟨1, by omega⟩ : Fin (2 * k + 1)) - ⟨0, by omega⟩).val = 1 := by
          rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]; dsimp
        omega
      have hd2 : pot ⟨2, by omega⟩ = 1 := by
        dsimp only [pot]; rw [hx_eq, dist_cycleGraph (by omega)]
        have h1 : ((⟨2, by omega⟩ : Fin (2 * k + 1)) - ⟨1, by omega⟩).val = 1 := by
          rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]; dsimp
        have h2 : ((⟨1, by omega⟩ : Fin (2 * k + 1)) - ⟨2, by omega⟩).val = 2 * k := by
          rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])]; dsimp; omega
        omega
      have hstep : ∀ a b, G.Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦ by
        rcases hab with hcyc | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact (hconnC.dist_triangle (u := x) (v := a) (w := b)).trans
            (by rw [(SimpleGraph.cycleGraph _).dist_eq_one_iff_adj.mpr hcyc])
        · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha
          have hb' : b = ⟨2, by omega⟩ := Fin.ext hb
          rw [ha', hb', hd0, hd2]; omega
        · have ha' : a = ⟨2, by omega⟩ := Fin.ext ha
          have hb' : b = ⟨0, by omega⟩ := Fin.ext hb
          rw [ha', hb', hd0, hd2]; omega
      have hwalk : ∀ u z (q : G.Walk u z), pot z ≤ pot u + q.length := fun u z q ↦ by
        induction q with
        | nil => omega
        | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
      let y : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
      obtain ⟨q, hq⟩ := (hconn x y).exists_walk_length_eq_dist
      have hpotx : pot x = 0 := (SimpleGraph.cycleGraph _).dist_self
      have hpoty : pot y = k := by
        dsimp only [pot]; rw [hx_eq, dist_cycleGraph (by omega)]
        have h1 : (y - ⟨1, by omega⟩).val = k := by
          rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [y]; omega))]; dsimp [y]
        have h2 : ((⟨1, by omega⟩ : Fin (2 * k + 1)) - y).val = k + 1 := by
          rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [y]; omega))]; dsimp [y]; omega
        omega
      have hres := hwalk x y q; rw [hpotx, hpoty, zero_add, hq] at hres; exact ⟨y, hres⟩
    · by_cases hxk : x.val ≤ k + 1
      · exact hmid_case x (by omega) hxk
      · let φ := cycleWithTriangleChordReflect (n := 2 * k + 1) (by omega)
        have h2mod : 2 % (2 * k + 1) = 2 := Nat.mod_eq_of_lt (by omega)
        have hφx : (φ x).val = 2 * k + 3 - x.val := by
          have h2 : (⟨2 % (2 * k + 1), Nat.mod_lt 2 (by omega)⟩ : Fin (2 * k + 1)) < x := by
            rw [Fin.lt_def]; dsimp; rw [h2mod]; omega
          have hφ_eq : φ x = ⟨2 % (2 * k + 1), Nat.mod_lt 2 (by omega)⟩ - x := rfl
          rw [hφ_eq, Fin.coe_sub_iff_lt.mpr h2]; dsimp; rw [h2mod]
        have hx_lt := x.isLt
        obtain ⟨y', hy'⟩ := hmid_case (φ x) (by omega) (by omega)
        refine ⟨φ.symm y', ?_⟩
        rw [← φ.dist_eq (u := x) (v := φ.symm y'), φ.apply_symm_apply]
        exact hy'

/-- Equality in `radius_sub_proximity_le_aouchiche_hansen` is achieved by the cycle with a
triangle chord `cycleWithTriangleChord n` for odd $n \ge 3$. -/
theorem radius_sub_proximity_cycleWithTriangleChord_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (graphRadius (cycleWithTriangleChord n) : ℝ) - proximity (cycleWithTriangleChord n) =
      ((n : ℝ) - 1) / 4 - 1 / ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  let G := cycleWithTriangleChord (2 * k + 1)
  have hconn : G.Connected := by
    change (cycleWithTriangleChord ((2 * k) + 1)).Connected
    exact SimpleGraph.connected_cycleGraph_add_one.mono fun _ _ ↦ Or.inl
  have hle := radius_sub_proximity_le_aouchiche_hansen G hn hconn (Fintype.card_fin (2 * k + 1))
  split_ifs at hle with hodd'
  case neg => exact absurd ⟨k, rfl⟩ hodd'
  have hrad : k ≤ graphRadius G := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact one_le_graphRadius_of_connected hconn
    · rw [le_graphRadius_iff_of_connected hconn]
      intro u
      obtain ⟨y, hy⟩ := cycleWithTriangleChord_exists_dist_ge hk2 u
      calc (k : ℕ∞) ≤ (G.dist u y : ℕ∞) := Nat.cast_le.mpr hy
        _ = G.edist u y := (hconn u y).coe_dist_eq_edist
        _ ≤ G.eccent u := G.edist_le_eccent
  have hdist_le : ∀ j : Fin (2 * k + 1), G.dist ⟨0, by omega⟩ j ≤
      if j.val ≤ 1 then j.val else if j.val ≤ k + 1 then j.val - 1 else 2 * k + 1 - j.val := by
    intro j
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj']; simp
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · have hadj : G.Adj ⟨0, by omega⟩ j := by
          left; rw [SimpleGraph.cycleGraph_adj']; right
          rw [show (j - ⟨0, by omega⟩).val = 1 by rw [Fin.sub_val_of_le (by simp)]; exact hj1]
        have h1 := G.dist_le (SimpleGraph.Walk.cons hadj .nil)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add] at h1
        simpa [hj1] using h1
      · by_cases hjk : j.val ≤ k + 1
        · have h02 : G.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            right; exact ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
          obtain ⟨q, hq⟩ :=
            walk_cycleGraph_add (n := 2 * k + 1) (by omega) ⟨2, by omega⟩ (j.val - 2)
          have hsum : (⟨2, by omega⟩ : Fin (2 * k + 1)) +
              ⟨(j.val - 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = j := by
            apply Fin.ext; rw [Fin.val_add]; dsimp
            rw [Nat.mod_eq_of_lt (by omega : j.val - 2 < 2 * k + 1),
              Nat.mod_eq_of_lt (by omega : 2 + (j.val - 2) < 2 * k + 1)]; omega
          let q' : G.Walk ⟨0, by omega⟩ j :=
            SimpleGraph.Walk.cons h02 ((q.map ⟨id, fun h ↦ Or.inl h⟩).copy rfl hsum)
          have hle1 := G.dist_le q'
          have hlen : q'.length = j.val - 1 := by
            simp only [q', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
              SimpleGraph.Walk.length_map, hq]
            omega
          rw [hlen] at hle1; split_ifs <;> omega
        · obtain ⟨q, hq⟩ :=
            walk_cycleGraph_add (n := 2 * k + 1) (by omega) j (2 * k + 1 - j.val)
          have hsum : j + ⟨(2 * k + 1 - j.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
              ⟨0, by omega⟩ := by
            apply Fin.ext; rw [Fin.val_add]; dsimp
            rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 - j.val < 2 * k + 1)]
            have := j.isLt; rw [show j.val + (2 * k + 1 - j.val) = 2 * k + 1 by omega, Nat.mod_self]
          let q' : G.Walk j ⟨0, by omega⟩ := (q.map ⟨id, fun h ↦ Or.inl h⟩).copy rfl hsum
          rw [G.dist_comm]; have hle1 := G.dist_le q'
          have hlen : q'.length = 2 * k + 1 - j.val := by
            simp only [q', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hq]
          rw [hlen] at hle1; split_ifs <;> omega
  have htr : G.transmission ⟨0, by omega⟩ ≤ k ^ 2 + 1 := by
    rw [SimpleGraph.transmission_def]
    calc ∑ j : Fin (2 * k + 1), G.dist ⟨0, by omega⟩ j
        ≤ ∑ j : Fin (2 * k + 1), (if j.val ≤ 1 then j.val
            else if j.val ≤ k + 1 then j.val - 1 else 2 * k + 1 - j.val) :=
          Finset.sum_le_sum fun j _ ↦ hdist_le j
      _ = ∑ j ∈ Finset.range (2 * k + 1),
            (if j ≤ 1 then j else if j ≤ k + 1 then j - 1 else 2 * k + 1 - j) :=
          Fin.sum_univ_eq_sum_range
            (fun j ↦ if j ≤ 1 then j else if j ≤ k + 1 then j - 1 else 2 * k + 1 - j)
            (2 * k + 1)
      _ = (∑ j ∈ Finset.range 2, j) + (∑ j ∈ Finset.Ico 2 (k + 2), (j - 1)) +
            (∑ j ∈ Finset.Ico (k + 2) (2 * k + 1), (2 * k + 1 - j)) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 2 ≤ 2 * k + 1),
            ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ k + 2)]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
            refine Finset.sum_congr rfl fun j hj ↦ ?_
          · rw [Finset.mem_range] at hj; split_ifs <;> omega
          · rw [Finset.mem_Ico] at hj; split_ifs <;> omega
          · rw [Finset.mem_Ico] at hj; split_ifs <;> omega
      _ = k ^ 2 + 1 := by
          have hs1 : ∑ j ∈ Finset.range 2, j = 1 := by decide
          have hs2 : ∑ j ∈ Finset.Ico 2 (k + 2), (j - 1) = k * (k + 1) / 2 := by
            rw [Finset.sum_Ico_eq_sum_range, show k + 2 - 2 = k by omega]
            have hcongr : ∑ x ∈ Finset.range k, (2 + x - 1) = ∑ x ∈ Finset.range k, (x + 1) :=
              Finset.sum_congr rfl fun x _ ↦ by omega
            rw [hcongr, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
              Finset.card_range, smul_eq_mul, mul_one]
            obtain ⟨p, hp⟩ := Nat.even_mul_pred_self k
            have h1 : k * (k - 1) = 2 * p := by rw [hp, two_mul]
            have h2 : (k + 1) * k = 2 * (p + k) := by nlinarith [Nat.sub_add_cancel hk]
            rw [h1, mul_comm k (k + 1), h2, Nat.mul_div_right _ (by decide),
              Nat.mul_div_right _ (by decide)]
          have hs3 : ∑ j ∈ Finset.Ico (k + 2) (2 * k + 1), (2 * k + 1 - j) = (k - 1) * k / 2 := by
            rw [Finset.sum_Ico_eq_sum_range, show 2 * k + 1 - (k + 2) = k - 1 by omega]
            have hcongr : ∑ x ∈ Finset.range (k - 1), (2 * k + 1 - (k + 2 + x)) =
                ∑ x ∈ Finset.range (k - 1), (x + 1) := by
              rw [← Finset.sum_range_reflect (fun x ↦ x + 1) (k - 1)]
              exact Finset.sum_congr rfl fun x hx ↦ by rw [Finset.mem_range] at hx; omega
            rw [hcongr, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
              Finset.card_range, smul_eq_mul, mul_one]
            rcases k with _ | _ | k'
            · omega
            · simp
            · obtain ⟨p, hp⟩ := Nat.even_mul_pred_self (k' + 1)
              have h1 : (k' + 1) * k' = 2 * p := by
                simpa [Nat.add_sub_cancel, two_mul] using hp
              have h2 : (k' + 1) * (k' + 2) = 2 * (p + k' + 1) := by nlinarith
              rw [show k' + 1 + 1 - 1 = k' + 1 by omega, show k' + 1 - 1 = k' by omega, h1, h2,
                Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; omega
          rw [hs1, hs2, hs3]
          obtain ⟨p, hp⟩ := Nat.even_mul_pred_self k
          have h1 : (k - 1) * k = 2 * p := by rw [mul_comm, hp, two_mul]
          have h2 : k * (k + 1) = 2 * (p + k) := by nlinarith [Nat.sub_add_cancel hk]
          rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
          have : (k - 1) * k = 2 * p := h1
          nlinarith [Nat.sub_add_cancel hk]
  have hden : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hge : (((2 * k + 1 : ℕ) : ℝ) - 1) / 4 - 1 / (((2 * k + 1 : ℕ) : ℝ) - 1) ≤
      (graphRadius G : ℝ) - proximity G := by
    have hrad_r : (k : ℝ) ≤ graphRadius G := by exact_mod_cast hrad
    have hprox_r : proximity G ≤ avgDist G ⟨0, by omega⟩ := proximity_le_avgDist G ⟨0, by omega⟩
    have htr_r : (G.transmission ⟨0, by omega⟩ : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by exact_mod_cast htr
    have havg_le : avgDist G ⟨0, by omega⟩ ≤ ((k : ℝ) ^ 2 + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      rw [avgDist_def, Fintype.card_fin]
      exact div_le_div_of_nonneg_right htr_r hden.le
    have hident : (((2 * k + 1 : ℕ) : ℝ) - 1) / 4 - 1 / (((2 * k + 1 : ℕ) : ℝ) - 1) =
        (k : ℝ) - ((k : ℝ) ^ 2 + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      have hk_ne : (2 : ℝ) * k ≠ 0 := by positivity
      push_cast; field_simp; ring
    linarith
  exact le_antisymm hle hge

end RadiusSubProximityAH

end Papers.arxiv_2106_02500
