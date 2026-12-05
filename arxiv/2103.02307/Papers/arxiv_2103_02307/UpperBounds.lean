module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Darabi, Yaser Alizadeh, Sandi
   Klavžar, Kinkar Chandra Das, "On the Relation Between Wiener Index and Eccentricity of a
   Graph", arXiv:2103.02307, https://arxiv.org/abs/2103.02307. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# General Upper Bounds Between Wiener Index and Total Eccentricity

This module formalizes the general upper bounds and Nordhaus–Gaddum corollary of Section 2
(``, lines 185–250) of `arXiv:2103.02307` (`arXiv:2103.02307v1`,
*On the Relation Between Wiener Index and Eccentricity of a Graph* by H. Darabi, Y. Alizadeh,
S. Klavžar, and K. C. Das). All results are proved unconditionally under standard Lean axioms,
in both cleared-denominator integer/natural forms and literal `ℚ`/`ℤ` forms.

## Main declarations

* `Papers.arxiv_2103_02307.two_mul_wienerIndex_le_card_sub_one_mul_totalEccentricity`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_eq_card_sub_one_mul_totalEccentricity_iff`
* `Papers.arxiv_2103_02307.wienerIndex_le_card_sub_one_div_two_mul_totalEccentricity_rat`
* `Papers.arxiv_2103_02307.wienerIndex_eq_card_sub_one_div_two_mul_totalEccentricity_rat_iff`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_le_eccentricConnectivity_bound`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_eq_eccentricConnectivity_bound_iff`
* `Papers.arxiv_2103_02307.ediam_le_two_iff_diam_le_two`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_le_eccentricConnectivity_bound_int`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff`
* `Papers.arxiv_2103_02307.two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff_diam_le_two`
* `Papers.arxiv_2103_02307.radius_eq_ediam_iff_isSelfCentered_toNat_radius`
* `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_even`
* `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd`
* `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_selfCentered_bound_iff`
* `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_even_rat`
* `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd_rat`
* `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_selfCentered_bound_rat_iff`
* `Papers.arxiv_2103_02307.selfCentered_eq_fin_one_witness`
* `Papers.arxiv_2103_02307.selfCentered_eq_fin_four_top_witness`
* `Papers.arxiv_2103_02307.selfCentered_eq_fin_five_top_witness`
* `Papers.arxiv_2103_02307.wienerIndex_add_compl_le`
* `Papers.arxiv_2103_02307.wienerIndex_add_compl_le_rat`

## Source correspondence

* Dankelmann's bound and equality remark (lines 185–186):
  `two_mul_wienerIndex_le_card_sub_one_mul_totalEccentricity`,
  `two_mul_wienerIndex_eq_card_sub_one_mul_totalEccentricity_iff`,
  `wienerIndex_le_card_sub_one_div_two_mul_totalEccentricity_rat`,
  `wienerIndex_eq_card_sub_one_div_two_mul_totalEccentricity_rat_iff`.
* ``(i) (lines 189–215):
  `two_mul_wienerIndex_le_eccentricConnectivity_bound`,
  `two_mul_wienerIndex_eq_eccentricConnectivity_bound_iff`,
  `ediam_le_two_iff_diam_le_two`,
  `two_mul_wienerIndex_le_eccentricConnectivity_bound_int`,
  `two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff`,
  `two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff_diam_le_two`.
* ``(ii) (lines 187, 194–238):
  `radius_eq_ediam_iff_isSelfCentered_toNat_radius`,
  `wienerIndex_le_totalEccentricity_add_selfCentered_bound_even`,
  `wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd`,
  `wienerIndex_eq_totalEccentricity_add_selfCentered_bound_iff`,
  `wienerIndex_le_totalEccentricity_add_selfCentered_bound_even_rat`,
  `wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd_rat`,
  `wienerIndex_eq_totalEccentricity_add_selfCentered_bound_rat_iff`,
  `selfCentered_eq_fin_one_witness`,
  `selfCentered_eq_fin_four_top_witness`,
  `selfCentered_eq_fin_five_top_witness`.
* Nordhaus–Gaddum corollary (lines 242–249):
  `wienerIndex_add_compl_le`, `wienerIndex_add_compl_le_rat`.

## Formalization Notes

1. In ``(ii) (line 201), the equality characterization states that equality
   holds if and only if `G` is an odd cycle, omitting `K₁`, `K₄`, and `K₅`, witnessed by
   `selfCentered_eq_fin_one_witness`, `selfCentered_eq_fin_four_top_witness`, and
   `selfCentered_eq_fin_five_top_witness`.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2103_02307

/-! ### 1. Dankelmann's Upper Bound and Complete-Graph Equality Characterization -/

section DankelmannBound

/-- Dankelmann's upper bound relating twice the Wiener index of a finite connected simple graph
to its order and total eccentricity. -/
theorem two_mul_wienerIndex_le_card_sub_one_mul_totalEccentricity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * G.wienerIndex ≤ (Fintype.card V - 1) * G.totalEccentricity := by
  classical
  rw [G.two_mul_wienerIndex, totalEccentricity_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [transmission_def,
    ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist v u) (Finset.mem_univ v),
    SimpleGraph.dist_self, zero_add]
  calc ∑ u ∈ Finset.univ.erase v, G.dist v u
      ≤ ∑ _u ∈ Finset.univ.erase v, (G.eccent v).toNat :=
        Finset.sum_le_sum fun u _ ↦ hG.dist_le_toNat_eccent v u
    _ = (Fintype.card V - 1) * (G.eccent v).toNat := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          smul_eq_mul]

/-- Equality holds in Dankelmann's upper bound for a finite connected simple graph if and only if
the graph is complete. -/
theorem two_mul_wienerIndex_eq_card_sub_one_mul_totalEccentricity_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * G.wienerIndex = (Fintype.card V - 1) * G.totalEccentricity ↔ G = ⊤ := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.wienerIndex_eq_zero_of_subsingleton, G.totalEccentricity_eq_zero_of_subsingleton]
    simp only [mul_zero, true_iff]
    ext u v
    simp [hsub.elim u v]
  · refine ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩
    · have htr_le : ∀ w : V,
          ∑ u ∈ Finset.univ.erase w, G.dist w u ≤ (Fintype.card V - 1) * (G.eccent w).toNat := by
        intro w
        calc ∑ u ∈ Finset.univ.erase w, G.dist w u
            ≤ ∑ _u ∈ Finset.univ.erase w, (G.eccent w).toNat :=
              Finset.sum_le_sum fun u _ ↦ hG.dist_le_toNat_eccent w u
          _ = (Fintype.card V - 1) * (G.eccent w).toNat := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
                Finset.card_univ, smul_eq_mul]
      have htr_eq : ∀ v : V,
          ∑ u ∈ Finset.univ.erase v, G.dist v u = (Fintype.card V - 1) * (G.eccent v).toNat := by
        intro v
        by_contra hne
        have hlt : ∑ u ∈ Finset.univ.erase v, G.dist v u <
            (Fintype.card V - 1) * (G.eccent v).toNat := by
          have := htr_le v; omega
        have hsum_lt := Finset.sum_lt_sum (fun w _ ↦ htr_le w) ⟨v, Finset.mem_univ v, hlt⟩
        have hlhs : ∑ w : V, ∑ u ∈ Finset.univ.erase w, G.dist w u = 2 * G.wienerIndex := by
          rw [G.two_mul_wienerIndex]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [transmission_def,
            ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist w u) (Finset.mem_univ w),
            SimpleGraph.dist_self, zero_add]
        have hrhs : ∑ w : V, (Fintype.card V - 1) * (G.eccent w).toNat =
            (Fintype.card V - 1) * G.totalEccentricity := by
          rw [totalEccentricity_def, Finset.mul_sum]
        omega
      ext v u
      rw [top_adj]
      refine ⟨Adj.ne, fun hvu ↦ ?_⟩
      have hdist_eq : ∀ z ∈ Finset.univ.erase v, G.dist v z = (G.eccent v).toNat := by
        intro z hz
        by_contra hne
        have hlt : G.dist v z < (G.eccent v).toNat := by
          have := hG.dist_le_toNat_eccent v z; omega
        have hstrict := Finset.sum_lt_sum
          (fun w _ ↦ hG.dist_le_toNat_eccent v w) ⟨z, hz, hlt⟩
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          smul_eq_mul] at hstrict
        have := htr_eq v
        omega
      obtain ⟨p⟩ := hG v u
      have hw_adj : G.Adj v p.snd := p.adj_snd (Walk.not_nil_of_ne hvu)
      have hecc1 : (G.eccent v).toNat = 1 := by
        rw [← hdist_eq p.snd (Finset.mem_erase.mpr ⟨hw_adj.ne.symm, Finset.mem_univ _⟩)]
        exact dist_eq_one_iff_adj.mpr hw_adj
      have hdu1 : G.dist v u = 1 := by
        rw [hdist_eq u (Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩), hecc1]
      exact dist_eq_one_iff_adj.mp hdu1
    · subst htop
      rw [wienerIndex_top, totalEccentricity_top]
      have hcard1 : 1 < Fintype.card V := Fintype.one_lt_card
      simp only [hcard1, ↓reduceIte]
      have heven : Even (Fintype.card V * (Fintype.card V - 1)) :=
        Nat.even_mul_pred_self (Fintype.card V)
      rw [Nat.two_mul_div_two_of_even heven]
      ring

/-- Rational form of Dankelmann's upper bound `W(G) ≤ ((|V| - 1) / 2) * ε(G)` for any finite
connected simple graph. -/
theorem wienerIndex_le_card_sub_one_div_two_mul_totalEccentricity_rat {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.wienerIndex : ℚ) ≤ ((Fintype.card V : ℚ) - 1) / 2 * (G.totalEccentricity : ℚ) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat := two_mul_wienerIndex_le_card_sub_one_mul_totalEccentricity hG
  have hq : ((2 * G.wienerIndex : ℕ) : ℚ) ≤
      (((Fintype.card V - 1) * G.totalEccentricity : ℕ) : ℚ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hq
  linarith

/-- Rational equality characterization for Dankelmann's upper bound: equality holds if and only
if the finite connected simple graph is complete. -/
theorem wienerIndex_eq_card_sub_one_div_two_mul_totalEccentricity_rat_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.wienerIndex : ℚ) = ((Fintype.card V : ℚ) - 1) / 2 * (G.totalEccentricity : ℚ) ↔ G = ⊤ := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [← two_mul_wienerIndex_eq_card_sub_one_mul_totalEccentricity_iff hG]
  have hcast : (((Fintype.card V - 1) * G.totalEccentricity : ℕ) : ℚ) =
      ((Fintype.card V : ℚ) - 1) * (G.totalEccentricity : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  constructor
  · intro hq
    have hq2 : ((2 * G.wienerIndex : ℕ) : ℚ) =
        (((Fintype.card V - 1) * G.totalEccentricity : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hcast]
      linarith
    exact Nat.cast_injective hq2
  · intro hnat
    have hq2 : ((2 * G.wienerIndex : ℕ) : ℚ) =
        (((Fintype.card V - 1) * G.totalEccentricity : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, hcast] at hq2
    linarith

end DankelmannBound

/-! ### 2. Upper Bound via Eccentric Connectivity -/

section EccentricConnectivityBound

private lemma transmission_le_eccentricConnectivity_term {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    G.transmission v + G.degree v * (G.eccent v).toNat ≤
      (Fintype.card V - 1) * (G.eccent v).toNat + G.degree v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have htr : G.transmission v =
      G.degree v + ∑ u ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v u := by
    rw [transmission_def,
      ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist v u) (Finset.mem_univ v),
      SimpleGraph.dist_self, zero_add, ← Finset.sum_sdiff hsub, add_comm]
    congr 1
    rw [Finset.sum_congr rfl fun u hu ↦
      dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v u).mp hu),
      Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
  have hnon_le : ∑ u ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v u ≤
      (Fintype.card V - 1 - G.degree v) * (G.eccent v).toNat := by
    calc ∑ u ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v u
        ≤ ∑ _u ∈ (Finset.univ.erase v) \ G.neighborFinset v, (G.eccent v).toNat :=
          Finset.sum_le_sum fun u _ ↦ hG.dist_le_toNat_eccent v u
      _ = (Fintype.card V - 1 - G.degree v) * (G.eccent v).toNat := by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            G.card_neighborFinset_eq_degree, smul_eq_mul]
  have hdeg_le : G.degree v ≤ Fintype.card V - 1 :=
    Nat.le_pred_of_lt (G.degree_lt_card_verts v)
  zify [hdeg_le] at htr hnon_le ⊢
  nlinarith

/-- Cleared-subtraction upper bound on `2 * W(G) + ξ^c(G)` for any finite connected simple graph
in terms of its order, total eccentricity, and edge count. -/
theorem two_mul_wienerIndex_le_eccentricConnectivity_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * G.wienerIndex + G.eccentricConnectivity ≤
      (Fintype.card V - 1) * G.totalEccentricity + 2 * #G.edgeFinset := by
  rw [G.two_mul_wienerIndex, eccentricConnectivity_def, totalEccentricity_def,
    ← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ transmission_le_eccentricConnectivity_term hG v

/-- Equality holds in the upper bound for `2 * W(G) + ξ^c(G)` if and only if the finite connected
simple graph has extended diameter at most `2`. -/
theorem two_mul_wienerIndex_eq_eccentricConnectivity_bound_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * G.wienerIndex + G.eccentricConnectivity =
      (Fintype.card V - 1) * G.totalEccentricity + 2 * #G.edgeFinset ↔ G.ediam ≤ 2 := by
  classical
  refine ⟨fun heq ↦ ?_, fun hdiam ↦ ?_⟩
  · have hvert_eq : ∀ v : V,
        G.transmission v + G.degree v * (G.eccent v).toNat =
          (Fintype.card V - 1) * (G.eccent v).toNat + G.degree v := by
      intro v
      by_contra hne
      have hlt : G.transmission v + G.degree v * (G.eccent v).toNat <
          (Fintype.card V - 1) * (G.eccent v).toNat + G.degree v := by
        have := transmission_le_eccentricConnectivity_term hG v; omega
      have hstrict := Finset.sum_lt_sum
        (fun w _ ↦ transmission_le_eccentricConnectivity_term hG w) ⟨v, Finset.mem_univ v, hlt⟩
      rw [Finset.sum_add_distrib, ← G.two_mul_wienerIndex, ← eccentricConnectivity_def,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← totalEccentricity_def,
        G.sum_degrees_eq_twice_card_edges] at hstrict
      omega
    rw [ediam_le_iff]
    intro v w
    have hv := hvert_eq v
    have hdeg_le : G.degree v ≤ Fintype.card V - 1 :=
      Nat.le_pred_of_lt (G.degree_lt_card_verts v)
    have hecc_le2 : (G.eccent v).toNat ≤ 2 := by
      by_contra hgt
      have he3 : 3 ≤ (G.eccent v).toNat := by omega
      obtain ⟨z, hz⟩ := hG.exists_dist_eq_toNat_eccent v
      obtain ⟨p, hp⟩ := (hG v z).exists_walk_length_eq_dist
      set u : V := p.getVert 2
      have hdu : G.dist v u = 2 := by
        have hle2 : 2 ≤ p.length := by omega
        have h1 : G.dist v u ≤ (p.take 2).length := dist_le (p.take 2)
        have h2 : G.dist u z ≤ (p.drop 2).length := dist_le (p.drop 2)
        have htri : G.dist v z ≤ G.dist v u + G.dist u z := hG.dist_triangle
        rw [Walk.take_length, Nat.min_eq_left hle2] at h1
        rw [Walk.drop_length] at h2
        omega
      have huv : u ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdu; omega
      have hnadj : ¬ G.Adj v u := fun hadj ↦ by
        have := dist_eq_one_iff_adj.mpr hadj; omega
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
      have hu_mem : u ∈ (Finset.univ.erase v) \ G.neighborFinset v :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩,
          by rwa [G.mem_neighborFinset]⟩
      have htr : G.transmission v =
          G.degree v + ∑ x ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v x := by
        rw [transmission_def,
          ← Finset.add_sum_erase Finset.univ (fun x ↦ G.dist v x) (Finset.mem_univ v),
          SimpleGraph.dist_self, zero_add, ← Finset.sum_sdiff hsub, add_comm]
        congr 1
        rw [Finset.sum_congr rfl fun x hx ↦
          dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v x).mp hx),
          Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
      have hstrict : ∑ x ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v x <
          (Fintype.card V - 1 - G.degree v) * (G.eccent v).toNat := by
        calc ∑ x ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v x
            < ∑ _x ∈ (Finset.univ.erase v) \ G.neighborFinset v, (G.eccent v).toNat :=
              Finset.sum_lt_sum (fun x _ ↦ hG.dist_le_toNat_eccent v x)
                ⟨u, hu_mem, by omega⟩
          _ = (Fintype.card V - 1 - G.degree v) * (G.eccent v).toNat := by
              rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub,
                Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                G.card_neighborFinset_eq_degree, smul_eq_mul]
      zify [hdeg_le] at hv htr hstrict
      rw [sub_mul] at hstrict
      linarith only [hv, htr, hstrict]
    have hecc_le2' : G.eccent v ≤ 2 := by
      rw [← hG.coe_toNat_eccent v]
      exact_mod_cast hecc_le2
    exact G.edist_le_eccent.trans hecc_le2'
  · rw [G.two_mul_wienerIndex, eccentricConnectivity_def, totalEccentricity_def,
      ← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hecc_le2 : G.eccent v ≤ 2 := G.eccent_le_ediam.trans hdiam
    have htr : G.transmission v = 2 * (Fintype.card V - 1) - G.degree v :=
      (hG.transmission_eq_two_mul_card_sub_two_sub_degree_iff v).mpr hecc_le2
    have hdeg_le : G.degree v ≤ Fintype.card V - 1 :=
      Nat.le_pred_of_lt (G.degree_lt_card_verts v)
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · obtain ⟨x⟩ := hG.nonempty
      have hcard1 : Fintype.card V = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ hsub.elim y x⟩
      simp [eccent_eq_zero_of_subsingleton, hcard1] at htr ⊢
      omega
    · have hecc_pos : 1 ≤ (G.eccent v).toNat := by
        have hne0 : G.eccent v ≠ 0 := G.eccent_ne_zero v
        have hcoe := hG.coe_toNat_eccent v
        have h0 : (G.eccent v).toNat ≠ 0 := fun h ↦ hne0 (by rw [← hcoe, h]; rfl)
        omega
      have hecc_le2' : (G.eccent v).toNat ≤ 2 := ENat.toNat_le_toNat hecc_le2 (by decide)
      rcases (by omega : (G.eccent v).toNat = 1 ∨ (G.eccent v).toNat = 2) with he1 | he2
      · have hecc1 : G.eccent v = 1 := by rw [← hG.coe_toNat_eccent v, he1]; rfl
        have huniv : G.IsUniversal v := (G.eccent_eq_one_iff v).mp hecc1
        have hdeg : G.degree v = Fintype.card V - 1 :=
          G.degree_eq_card_sub_one_iff_isUniversal.mpr huniv
        rw [he1, htr, hdeg]
        omega
      · rw [he2, htr]
        omega

/-- For any finite connected simple graph, `G.ediam ≤ 2` is equivalent to `G.diam ≤ 2`. -/
theorem ediam_le_two_iff_diam_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.ediam ≤ 2 ↔ G.diam ≤ 2 := by
  have : Nonempty V := hG.nonempty
  have hed_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hcast : (G.diam : ℕ∞) = G.ediam := G.natCast_diam_eq_ediam_iff.mpr hed_top
  constructor
  · intro h
    simpa [SimpleGraph.diam] using ENat.toNat_le_toNat h (by decide)
  · intro h
    rw [← hcast]
    exact_mod_cast h

/-- Integer subtraction upper bound `2 * W(G) ≤ (|V| - 1) * ε(G) - ξ^c(G) + 2 * |E(G)|` for any
finite connected simple graph. -/
theorem two_mul_wienerIndex_le_eccentricConnectivity_bound_int {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (G.wienerIndex : ℤ) ≤
      ((Fintype.card V : ℤ) - 1) * (G.totalEccentricity : ℤ) -
        (G.eccentricConnectivity : ℤ) + 2 * (#G.edgeFinset : ℤ) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat := two_mul_wienerIndex_le_eccentricConnectivity_bound hG
  zify [hn1] at hnat
  linarith

/-- Equality holds in the integer eccentric-connectivity upper bound if and only if
`G.ediam ≤ 2`. -/
theorem two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (G.wienerIndex : ℤ) =
      ((Fintype.card V : ℤ) - 1) * (G.totalEccentricity : ℤ) -
        (G.eccentricConnectivity : ℤ) + 2 * (#G.edgeFinset : ℤ) ↔ G.ediam ≤ 2 := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [← two_mul_wienerIndex_eq_eccentricConnectivity_bound_iff hG]
  zify [hn1]
  omega

/-- Equality holds in the integer eccentric-connectivity upper bound if and only if
`G.diam ≤ 2`. -/
theorem two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff_diam_le_two {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (G.wienerIndex : ℤ) =
      ((Fintype.card V : ℤ) - 1) * (G.totalEccentricity : ℤ) -
        (G.eccentricConnectivity : ℤ) + 2 * (#G.edgeFinset : ℤ) ↔ G.diam ≤ 2 := by
  rw [two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff hG,
    ediam_le_two_iff_diam_le_two hG]

end EccentricConnectivityBound

/-! ### 3. Upper Bound for Self-Centered Graphs -/

section SelfCenteredBound

private lemma IsSelfCentered.not_isCutVertex {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.Connected) (hsc : G.IsSelfCentered d) (x : V) : ¬ G.IsCutVertex x := by
  classical
  cases nonempty_fintype V
  intro hcut
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  obtain ⟨u, w, hux, hwx, _, hmust⟩ := hcut
  obtain ⟨z, hz⟩ := hG.exists_dist_eq_toNat_eccent x
  rw [hsc.eccent_eq x, ENat.toNat_natCast] at hz
  have hxz_pos : 0 < G.dist x z := by
    rcases eq_or_ne d 0 with rfl | hd0
    · have hsub : Subsingleton V := (G.eccent_eq_zero_iff x).mp (hsc.eccent_eq x)
      exact False.elim (hux (hsub.elim u x))
    · omega
  have hex_y : ∃ y : V, y ≠ x ∧ ∀ p : G.Walk y z, x ∈ p.support := by
    by_cases huz : ∀ p : G.Walk u z, x ∈ p.support
    · exact ⟨u, hux, huz⟩
    · push Not at huz
      obtain ⟨q, hq⟩ := huz
      refine ⟨w, hwx, fun p ↦ ?_⟩
      by_contra hxp
      have hqp := hmust (q.append p.reverse)
      rw [Walk.support_append, Walk.support_reverse] at hqp
      rcases List.mem_append.mp hqp with h | h
      · exact hq h
      · exact hxp (List.mem_reverse.mp (List.mem_of_mem_tail h))
  obtain ⟨y, hyx, hmust_y⟩ := hex_y
  obtain ⟨p, hp⟩ := (hG y z).exists_walk_length_eq_dist
  have hxmem : x ∈ p.support := hmust_y p
  have h1 : G.dist y x ≤ (p.takeUntil x hxmem).length := dist_le _
  have h2 : G.dist x z ≤ (p.dropUntil x hxmem).length := dist_le _
  have hlen : (p.takeUntil x hxmem).length + (p.dropUntil x hxmem).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hyx_pos : 0 < G.dist y x := hG.pos_dist_of_ne hyx
  have hyz_le : G.dist y z ≤ (G.eccent y).toNat := hG.dist_le_toNat_eccent y z
  rw [hsc.eccent_eq y, ENat.toNat_natCast] at hyz_le
  omega

private lemma transmission_le_of_isSelfCentered_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hsc : G.IsSelfCentered d) (hd : 2 ≤ d) (v : V) :
    2 * d ≤ Fintype.card V ∧
    G.transmission v ≤ 2 * d + d * (Fintype.card V - d - 2) ∧
    (G.transmission v = 2 * d + d * (Fintype.card V - d - 2) → G.degree v = 2) := by
  classical
  set n : ℕ := Fintype.card V with hn_def
  obtain ⟨w, hw⟩ := hG.exists_dist_eq_toNat_eccent v
  rw [hsc.eccent_eq v, ENat.toNat_natCast] at hw
  have hvw : v ≠ w := fun h ↦ by rw [h, SimpleGraph.dist_self] at hw; omega
  have hn3 : 3 ≤ n := by
    obtain ⟨p, hp⟩ := (hG v w).exists_walk_length_eq_dist
    have hd1 : G.dist v (p.getVert 1) = 1 := by
      have h1 : G.dist v (p.getVert 1) ≤ (p.take 1).length := dist_le _
      have h2 : G.dist (p.getVert 1) w ≤ (p.drop 1).length := dist_le _
      have htri : G.dist v w ≤ G.dist v (p.getVert 1) + G.dist (p.getVert 1) w :=
        hG.dist_triangle
      rw [Walk.take_length, Nat.min_eq_left (by omega)] at h1
      rw [Walk.drop_length] at h2
      omega
    have hv1 : v ≠ p.getVert 1 := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hd1; omega
    have hw1 : w ≠ p.getVert 1 := fun h ↦ by rw [← h] at hd1; omega
    have hcard3 : ({v, w, p.getVert 1} : Finset V).card ≤ n := by
      rw [hn_def]; exact Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hvw, hv1]), Finset.card_pair hw1] at hcard3
    omega
  have hvc2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff]
    refine ⟨?_, hG, fun x ↦ IsSelfCentered.not_isCutVertex hG hsc x⟩
    rw [ENat.card_eq_coe_fintype_card, ← hn_def]
    exact_mod_cast hn3
  have hnat3 : 2 < Nat.card V := by rw [Nat.card_eq_fintype_card, ← hn_def]; omega
  obtain ⟨P, _, hpath, hdisj⟩ :=
    (isVertexConnected_iff_forall_exists_paths hnat3).mp hvc2 v w hvw
  let p₀ : G.Walk v w := P 0
  let p₁ : G.Walk v w := P 1
  have hp₀_path : p₀.IsPath := hpath 0
  have hp₁_path : p₁.IsPath := hpath 1
  have hp₀_len : d ≤ p₀.length := by rw [← hw]; exact dist_le p₀
  have hp₁_len : d ≤ p₁.length := by rw [← hw]; exact dist_le p₁
  have hp_disj : p₀.InternallyDisjoint p₁ := hdisj (by decide : (0 : Fin 2) ≠ 1)
  let a : Fin (d - 1) → V := fun k ↦ p₀.getVert (k.val + 1)
  let b : Fin (d - 1) → V := fun k ↦ p₁.getVert (k.val + 1)
  have ha_inj : Function.Injective a := by
    intro i j hij
    have heq := hp₀_path.getVert_injOn
      (show i.val + 1 ≤ p₀.length by omega) (show j.val + 1 ≤ p₀.length by omega) hij
    exact Fin.ext (by omega)
  have hb_inj : Function.Injective b := by
    intro i j hij
    have heq := hp₁_path.getVert_injOn
      (show i.val + 1 ≤ p₁.length by omega) (show j.val + 1 ≤ p₁.length by omega) hij
    exact Fin.ext (by omega)
  have ha_ne_v : ∀ k : Fin (d - 1), a k ≠ v := by
    intro k h
    have heq := hp₀_path.getVert_injOn
      (show k.val + 1 ≤ p₀.length by omega) (Nat.zero_le _)
      (h.trans (Walk.getVert_zero p₀).symm)
    omega
  have ha_ne_w : ∀ k : Fin (d - 1), a k ≠ w := by
    intro k h
    have heq := hp₀_path.getVert_injOn
      (show k.val + 1 ≤ p₀.length by omega) (show p₀.length ≤ p₀.length from le_rfl)
      (h.trans (Walk.getVert_length p₀).symm)
    omega
  have hb_ne_v : ∀ k : Fin (d - 1), b k ≠ v := by
    intro k h
    have heq := hp₁_path.getVert_injOn
      (show k.val + 1 ≤ p₁.length by omega) (Nat.zero_le _)
      (h.trans (Walk.getVert_zero p₁).symm)
    omega
  have hb_ne_w : ∀ k : Fin (d - 1), b k ≠ w := by
    intro k h
    have heq := hp₁_path.getVert_injOn
      (show k.val + 1 ≤ p₁.length by omega) (show p₁.length ≤ p₁.length from le_rfl)
      (h.trans (Walk.getVert_length p₁).symm)
    omega
  let A : Finset V := Finset.univ.image a
  let B : Finset V := Finset.univ.image b
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hxB
    have hmem0 : a i ∈ p₀.support := Walk.getVert_mem_support p₀ _
    have hmem1 : a i ∈ p₁.support := heq ▸ Walk.getVert_mem_support p₁ _
    rcases (Walk.internallyDisjoint_def.mp hp_disj) (a i) hmem0 hmem1 with hv | hw'
    · exact ha_ne_v i hv
    · exact ha_ne_w i hw'
  let E : Finset V := {v, w}
  have hEA_disj : Disjoint E A := by
    rw [Finset.disjoint_left]
    intro x hxE hxA
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hxA
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
    rcases hxE with h | h
    · exact ha_ne_v k h
    · exact ha_ne_w k h
  have hEB_disj : Disjoint E B := by
    rw [Finset.disjoint_left]
    intro x hxE hxB
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hxB
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
    rcases hxE with h | h
    · exact hb_ne_v k h
    · exact hb_ne_w k h
  let U : Finset V := E ∪ (A ∪ B)
  have hU_card : #U = 2 * d := by
    have hEU : Disjoint E (A ∪ B) := Finset.disjoint_union_right.mpr ⟨hEA_disj, hEB_disj⟩
    rw [Finset.card_union_of_disjoint hEU, Finset.card_union_of_disjoint hAB_disj,
      Finset.card_pair hvw, Finset.card_image_of_injective _ ha_inj,
      Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have h2d_le_n : 2 * d ≤ n := by
    calc 2 * d = #U := hU_card.symm
      _ ≤ #(Finset.univ : Finset V) := Finset.card_le_univ U
      _ = n := by rw [Finset.card_univ, ← hn_def]
  have ha_dist : ∀ k : Fin (d - 1), G.dist v (a k) ≤ k.val + 1 := by
    intro k
    have h1 : G.dist v (a k) ≤ (p₀.take (k.val + 1)).length := dist_le _
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at h1
    exact h1
  have hb_dist : ∀ k : Fin (d - 1), G.dist v (b k) ≤ k.val + 1 := by
    intro k
    have h1 : G.dist v (b k) ≤ (p₁.take (k.val + 1)).length := dist_le _
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at h1
    exact h1
  have hsum_fin : ∀ m : ℕ, 2 * ∑ i : Fin m, (i.val + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih]
      ring
  have hsum_A : ∑ x ∈ A, G.dist v x ≤ ∑ k : Fin (d - 1), (k.val + 1) := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ ha_inj hij)]
    exact Finset.sum_le_sum fun k _ ↦ ha_dist k
  have hsum_B : ∑ x ∈ B, G.dist v x ≤ ∑ k : Fin (d - 1), (k.val + 1) := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hb_inj hij)]
    exact Finset.sum_le_sum fun k _ ↦ hb_dist k
  have hsum_U : ∑ x ∈ U, G.dist v x ≤ d * d := by
    have hEU : Disjoint E (A ∪ B) := Finset.disjoint_union_right.mpr ⟨hEA_disj, hEB_disj⟩
    rw [Finset.sum_union hEU, Finset.sum_union hAB_disj, Finset.sum_pair hvw,
      SimpleGraph.dist_self, zero_add, hw]
    have hfin := hsum_fin (d - 1)
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at hfin
    have hd1_le : 1 ≤ d := by omega
    zify [hd1_le] at hsum_A hsum_B hfin ⊢
    nlinarith
  have hrest_le : ∀ x ∈ Finset.univ \ U, G.dist v x ≤ d := by
    intro x _
    have := hG.dist_le_toNat_eccent v x
    rw [hsc.eccent_eq v, ENat.toNat_natCast] at this
    exact this
  have hsum_rest : ∑ x ∈ Finset.univ \ U, G.dist v x ≤ (n - 2 * d) * d := by
    calc ∑ x ∈ Finset.univ \ U, G.dist v x ≤ ∑ _x ∈ Finset.univ \ U, d :=
          Finset.sum_le_sum hrest_le
      _ = (n - 2 * d) * d := by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ U),
            Finset.card_univ, ← hn_def, hU_card, smul_eq_mul]
  have htr_split : G.transmission v = ∑ x ∈ U, G.dist v x + ∑ x ∈ Finset.univ \ U, G.dist v x := by
    rw [transmission_def, ← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
  have hbound_id : d * d + (n - 2 * d) * d = 2 * d + d * (n - d - 2) := by
    have hd_le_n : d ≤ n := by omega
    have hd2_le : 2 ≤ n - d := by omega
    zify [h2d_le_n, hd_le_n, hd2_le]
    ring
  refine ⟨h2d_le_n, by omega, fun heq ↦ ?_⟩
  have hU_eq : ∑ x ∈ U, G.dist v x = d * d := by omega
  have hrest_eq : ∑ x ∈ Finset.univ \ U, G.dist v x = (n - 2 * d) * d := by omega
  have hEU : Disjoint E (A ∪ B) := Finset.disjoint_union_right.mpr ⟨hEA_disj, hEB_disj⟩
  rw [Finset.sum_union hEU, Finset.sum_union hAB_disj, Finset.sum_pair hvw,
    SimpleGraph.dist_self, zero_add, hw] at hU_eq
  have hfin := hsum_fin (d - 1)
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1] at hfin
  have hd1_le : 1 ≤ d := by omega
  have hA_eq : ∑ x ∈ A, G.dist v x = ∑ k : Fin (d - 1), (k.val + 1) := by
    zify [hd1_le] at hsum_A hsum_B hU_eq hfin ⊢
    nlinarith
  have hB_eq : ∑ x ∈ B, G.dist v x = ∑ k : Fin (d - 1), (k.val + 1) := by
    zify [hd1_le] at hsum_A hsum_B hU_eq hfin ⊢
    nlinarith
  have ha_dist_eq : ∀ k : Fin (d - 1), G.dist v (a k) = k.val + 1 := by
    intro k
    by_contra hne
    have hlt : G.dist v (a k) < k.val + 1 := by have := ha_dist k; omega
    have hstrict := Finset.sum_lt_sum (fun i _ ↦ ha_dist i) ⟨k, Finset.mem_univ k, hlt⟩
    rw [← Finset.sum_image (fun i _ j _ hij ↦ ha_inj hij)] at hstrict
    change ∑ x ∈ A, G.dist v x < _ at hstrict
    omega
  have hb_dist_eq : ∀ k : Fin (d - 1), G.dist v (b k) = k.val + 1 := by
    intro k
    by_contra hne
    have hlt : G.dist v (b k) < k.val + 1 := by have := hb_dist k; omega
    have hstrict := Finset.sum_lt_sum (fun i _ ↦ hb_dist i) ⟨k, Finset.mem_univ k, hlt⟩
    rw [← Finset.sum_image (fun i _ j _ hij ↦ hb_inj hij)] at hstrict
    change ∑ x ∈ B, G.dist v x < _ at hstrict
    omega
  have hrest_dist_eq : ∀ x ∈ Finset.univ \ U, G.dist v x = d := by
    intro x hx
    by_contra hne
    have hlt : G.dist v x < d := by have := hrest_le x hx; omega
    have hstrict := Finset.sum_lt_sum hrest_le ⟨x, hx, hlt⟩
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, ← hn_def, hU_card, smul_eq_mul] at hstrict
    omega
  let k₀ : Fin (d - 1) := ⟨0, by omega⟩
  have hne_ab0 : a k₀ ≠ b k₀ := by
    intro h
    exact Finset.disjoint_left.mp hAB_disj (Finset.mem_image_of_mem a (Finset.mem_univ k₀))
      (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ k₀))
  have hneigh : G.neighborFinset v = {a k₀, b k₀} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
    · have hdx : G.dist v x = 1 := dist_eq_one_iff_adj.mpr hadj
      by_cases hxU : x ∈ U
      · simp only [U, E, A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at hxU
        rcases hxU with (rfl | rfl) | (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · rw [SimpleGraph.dist_self] at hdx; omega
        · omega
        · have hk := ha_dist_eq k
          have hk0 : k = k₀ := Fin.ext (by simp [k₀]; omega)
          exact Or.inl (by rw [hk0])
        · have hk := hb_dist_eq k
          have hk0 : k = k₀ := Fin.ext (by simp [k₀]; omega)
          exact Or.inr (by rw [hk0])
      · have hx_rest : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
        have hdx' := hrest_dist_eq x hx_rest
        omega
    · rcases hor with rfl | rfl
      · exact dist_eq_one_iff_adj.mp (ha_dist_eq k₀)
      · exact dist_eq_one_iff_adj.mp (hb_dist_eq k₀)
  rw [← G.card_neighborFinset_eq_degree, hneigh, Finset.card_pair hne_ab0]

private lemma two_mul_wienerIndex_cycleGraph_odd (k : ℕ) :
    2 * (cycleGraph (2 * k + 1)).wienerIndex = (2 * k + 1) * k * (k + 1) := by
  rw [(cycleGraph (2 * k + 1)).two_mul_wienerIndex]
  have htr : ∀ i : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).transmission i = k * (k + 1) := by
    intro i
    rw [transmission_def]
    simp_rw [dist_cycleGraph, cycleDist_def]
    let e : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
      { toFun := fun j ↦ j - i
        invFun := fun m ↦ m + i
        left_inv := fun j ↦ sub_add_cancel j i
        right_inv := fun m ↦ add_sub_cancel_right m i }
    rw [Fintype.sum_equiv e
      (fun j ↦ min (j - i).val (i - j).val)
      (fun m ↦ min m.val (-m).val)
      (fun j ↦ by simp [e, neg_sub])]
    have hterm : ∀ m : Fin (2 * k + 1),
        min m.val (-m).val = if m.val ≤ k then m.val else 2 * k + 1 - m.val := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hneg : (-m).val = 2 * k + 1 - m.val := by
          simp only [Fin.val_neg, hm0, ↓reduceIte]
        rw [hneg]
        have := m.isLt
        split_ifs <;> omega
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x ≤ k then x else 2 * k + 1 - x)]
    have hsplit : 2 * k + 1 = (k + 1) + k := by omega
    rw [hsplit, Finset.sum_range_add]
    have hs1 : ∑ x ∈ Finset.range (k + 1), (if x ≤ k then x else k + 1 + k - x) =
        ∑ x ∈ Finset.range (k + 1), x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [hx', ↓reduceIte]
    have hs2 :
        ∑ x ∈ Finset.range k, (if k + 1 + x ≤ k then k + 1 + x else k + 1 + k - (k + 1 + x)) =
          ∑ x ∈ Finset.range k, (k - x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hnot : ¬ k + 1 + x ≤ k := by omega
      simp only [hnot, ↓reduceIte]
      omega
    rw [hs1, hs2]
    have hgauss : ∀ m : ℕ,
        (∑ x ∈ Finset.range (m + 1), x) + (∑ x ∈ Finset.range m, (m - x)) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ (fun x ↦ x) (m + 1),
          Finset.sum_range_succ' (fun x ↦ m + 1 - x) m]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        calc (∑ x ∈ Finset.range (m + 1), x + (m + 1)) +
              (∑ x ∈ Finset.range m, (m - x) + (m + 1))
            = (∑ x ∈ Finset.range (m + 1), x + ∑ x ∈ Finset.range m, (m - x)) +
                2 * (m + 1) := by ring
          _ = m * (m + 1) + 2 * (m + 1) := by rw [ih]
          _ = (m + 1) * (m + 1 + 1) := by ring
    exact hgauss k
  simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma isOddCycle_iff_card_odd_and_iso {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsOddCycle ↔
      Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  rw [isOddCycle_iff]
  constructor
  · rintro ⟨m, hm3, hmodd, ⟨e⟩⟩
    have hc : Fintype.card V = m := by
      simpa using Fintype.card_congr e.toEquiv
    subst hc
    exact ⟨hmodd, hm3, ⟨e⟩⟩
  · rintro ⟨hodd, hn3, ⟨e⟩⟩
    exact ⟨Fintype.card V, hn3, hodd, ⟨e⟩⟩

private lemma mul_add_one_nonneg (x : ℤ) : 0 ≤ x * (x + 1) := by
  rcases le_or_gt 0 x with hx | hx
  · nlinarith
  · have : x + 1 ≤ 0 := by omega
    nlinarith

private lemma selfCentered_bound_int_aux {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.Connected) (hsc : G.IsSelfCentered d) :
    (Even (Fintype.card V) →
      8 * (G.wienerIndex : ℤ) ≤
        8 * (G.totalEccentricity : ℤ) + (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2) ∧
    (Odd (Fintype.card V) →
      8 * (G.wienerIndex : ℤ) ≤
        8 * (G.totalEccentricity : ℤ) +
          (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1)) ∧
    ((if Even (Fintype.card V) then
        8 * (G.wienerIndex : ℤ) =
          8 * (G.totalEccentricity : ℤ) + (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2
      else
        8 * (G.wienerIndex : ℤ) =
          8 * (G.totalEccentricity : ℤ) +
            (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1)) ↔
      G.IsOddCycle ∨ Fintype.card V = 1 ∨
        (Fintype.card V = 4 ∧ G = ⊤) ∨ (Fintype.card V = 5 ∧ G = ⊤)) := by
  classical
  have : Nonempty V := hG.nonempty
  set n : ℕ := Fintype.card V with hn_def
  rcases eq_or_ne d 0 with rfl | hd_pos
  · obtain ⟨x⟩ := hG.nonempty
    have hsub : Subsingleton V := (G.eccent_eq_zero_iff x).mp (hsc.eccent_eq x)
    have hn1 : n = 1 := by
      rw [hn_def]
      exact Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ hsub.elim y x⟩
    rw [G.wienerIndex_eq_zero_of_subsingleton, G.totalEccentricity_eq_zero_of_subsingleton]
    have hnot_ev : ¬ Even n := by rw [hn1]; decide
    refine ⟨fun hev ↦ False.elim (hnot_ev hev), fun _ ↦ by rw [hn1]; norm_num, ?_⟩
    simp only [hnot_ev, ↓reduceIte]
    refine ⟨fun _ ↦ Or.inr (Or.inl hn1), fun _ ↦ by rw [hn1]; norm_num⟩
  · have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨x⟩ := hG.nonempty
      have he0 := hsc.eccent_eq x
      rw [eccent_eq_zero_of_subsingleton] at he0
      exact hd_pos (Nat.cast_injective he0.symm)
    have hn2 : 2 ≤ n := Fintype.one_lt_card
    have hn1_le : 1 ≤ n := by omega
    rcases eq_or_ne d 1 with rfl | hd2
    · have hed1 : G.ediam = 1 := hsc.ediam_eq
      have htop : G = ⊤ := ediam_eq_one.mp hed1
      have h2W : 2 * G.wienerIndex = n * (n - 1) := by
        rw [htop, wienerIndex_top, ← hn_def]
        exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
      have hecc : G.totalEccentricity = n := by
        simpa [← hn_def] using hsc.totalEccentricity_eq
      have h2W_int : 2 * (G.wienerIndex : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        zify [hn1_le] at h2W; exact h2W
      have hecc_int : (G.totalEccentricity : ℤ) = n := by exact_mod_cast hecc
      have hid_ev :
          8 * (n : ℤ) + (n : ℤ) * ((n : ℤ) - 2) ^ 2 - 4 * ((n : ℤ) * ((n : ℤ) - 1)) =
            (n : ℤ) * ((n : ℤ) - 4) ^ 2 := by ring
      have hid_od :
          8 * (n : ℤ) + (n : ℤ) * (((n : ℤ) - 2) ^ 2 - 1) - 4 * ((n : ℤ) * ((n : ℤ) - 1)) =
            (n : ℤ) * (((n : ℤ) - 3) * ((n : ℤ) - 5)) := by ring
      refine ⟨fun _ ↦ ?_, fun hodd ↦ ?_, ?_⟩
      · have hnn : 0 ≤ (n : ℤ) * ((n : ℤ) - 4) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        rw [hecc_int]
        linarith only [h2W_int, hid_ev, hnn]
      · rcases id hodd with ⟨k, hnk⟩
        have hk1 : 1 ≤ k := by omega
        have hkn : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
        have hfac : ((n : ℤ) - 3) * ((n : ℤ) - 5) = 4 * (((k : ℤ) - 2) * ((k : ℤ) - 1)) := by
          rw [hkn]; ring
        have hconsec : 0 ≤ ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
          rcases le_or_gt k 1 with hk_le1 | hk_gt1
          · have hk_eq1 : (k : ℤ) = 1 := by omega
            rw [hk_eq1]; norm_num
          · exact mul_nonneg (by omega) (by omega)
        have hnn : 0 ≤ (n : ℤ) * (((n : ℤ) - 3) * ((n : ℤ) - 5)) := by
          rw [hfac]
          exact mul_nonneg (by omega) (mul_nonneg (by norm_num) hconsec)
        rw [hecc_int]
        linarith only [h2W_int, hid_od, hnn]
      · split_ifs with hev
        · constructor
          · intro heq
            rw [hecc_int] at heq
            have hsq0 : (n : ℤ) * ((n : ℤ) - 4) ^ 2 = 0 := by
              linarith only [heq, h2W_int, hid_ev]
            rcases mul_eq_zero.mp hsq0 with hn0 | h4
            · omega
            · have hn4 : n = 4 := by
                have := sq_eq_zero_iff.mp h4; omega
              exact Or.inr (Or.inr (Or.inl ⟨hn4, htop⟩))
          · rintro (hodd_cyc | hn1 | ⟨hn4, _⟩ | ⟨hn5, _⟩)
            · exfalso
              have hodd := hodd_cyc.card_odd_and_three_le.2
              rw [← hn_def] at hodd
              exact Nat.not_even_iff_odd.mpr hodd hev
            · omega
            · rw [hecc_int]
              have h4 : (n : ℤ) = 4 := by exact_mod_cast hn4
              rw [h4] at h2W_int ⊢
              linarith only [h2W_int]
            · rw [hn5] at hev
              exact absurd hev (by decide)
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          rcases id hodd with ⟨k, hnk⟩
          have hk1 : 1 ≤ k := by omega
          have hkn : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
          constructor
          · intro heq
            rw [hecc_int] at heq
            have hprod0 : (n : ℤ) * (((n : ℤ) - 3) * ((n : ℤ) - 5)) = 0 := by
              linarith only [heq, h2W_int, hid_od]
            have hfac : ((n : ℤ) - 3) * ((n : ℤ) - 5) = 4 * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
              rw [hkn]; ring
            rw [hfac] at hprod0
            have hk_or : k = 1 ∨ k = 2 := by
              rcases mul_eq_zero.mp hprod0 with hn0 | hprod
              · omega
              · rcases mul_eq_zero.mp hprod with h1 | hk2
                · left; omega
                · right; omega
            rcases hk_or with rfl | rfl
            · left
              rw [isOddCycle_iff_card_odd_and_iso, ← hn_def]
              refine ⟨⟨1, hnk⟩, by omega, ?_⟩
              have hreg2 : G.IsRegularOfDegree 2 := by
                intro v
                have huniv : G.IsUniversal v := by rw [htop]; exact fun _ hne ↦ hne
                rw [G.degree_eq_card_sub_one_iff_isUniversal.mpr huniv, ← hn_def]
                omega
              exact (nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG hreg2).2
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, htop⟩))
          · rintro (hodd_cyc | hn1 | ⟨hn4, _⟩ | ⟨hn5, _⟩)
            · obtain ⟨_, hn3, ⟨e⟩⟩ := isOddCycle_iff_card_odd_and_iso.mp hodd_cyc
              rw [← hn_def] at hn3 e
              obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
              have e' : G ≃g cycleGraph (m + 3) := hm ▸ e
              let v₀ : V := e'.symm ⟨0, by omega⟩
              have hdeg0 := e'.degree_eq v₀
              have huniv0 : G.IsUniversal v₀ := by rw [htop]; exact fun _ hne ↦ hne
              have hd_G : G.degree v₀ = n - 1 := by
                rw [G.degree_eq_card_sub_one_iff_isUniversal.mpr huniv0, ← hn_def]
              have hd_cyc : (cycleGraph (m + 3)).degree (e' v₀) = 2 :=
                cycleGraph_degree_three_le (n := m) (v := e' v₀)
              have hn3_eq : (n : ℤ) = 3 := by omega
              rw [hecc_int]
              rw [hn3_eq] at h2W_int ⊢
              linarith only [h2W_int]
            · omega
            · omega
            · have hn5_eq : (n : ℤ) = 5 := by exact_mod_cast hn5
              rw [hecc_int]
              rw [hn5_eq] at h2W_int ⊢
              linarith only [h2W_int]
    · have hd_ge2 : 2 ≤ d := by omega
      have hvert := fun v : V ↦ transmission_le_of_isSelfCentered_two_le hG hsc hd_ge2 v
      obtain ⟨v₀⟩ := hG.nonempty
      have h2d_le_n : 2 * d ≤ n := by simpa [← hn_def] using (hvert v₀).1
      have hd_le_n : d ≤ n := by omega
      have hd2_le : 2 ≤ n - d := by omega
      have h2W : 2 * G.wienerIndex ≤ n * (2 * d + d * (n - d - 2)) := by
        rw [G.two_mul_wienerIndex]
        calc ∑ v : V, G.transmission v ≤ ∑ _v : V, (2 * d + d * (n - d - 2)) :=
              Finset.sum_le_sum fun v _ ↦ by simpa [← hn_def] using (hvert v).2.1
          _ = n * (2 * d + d * (n - d - 2)) := by
              rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul]
      have h2W_int :
          2 * (G.wienerIndex : ℤ) ≤
            (n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2)) := by
        zify [hd_le_n, hd2_le] at h2W; exact h2W
      have hecc_int : (G.totalEccentricity : ℤ) = (n : ℤ) * (d : ℤ) := by
        have := hsc.totalEccentricity_eq
        rw [← hn_def] at this
        exact_mod_cast this
      have hcyc_of_eq :
          2 * G.wienerIndex = n * (2 * d + d * (n - d - 2)) →
            3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) ∧ d = n / 2 := by
        intro h2Weq
        have hreg2 : G.IsRegularOfDegree 2 := by
          intro v
          apply (hvert v).2.2
          rw [← hn_def]
          by_contra hne
          have hle_v : G.transmission v ≤ 2 * d + d * (n - d - 2) := by
            simpa [← hn_def] using (hvert v).2.1
          have hlt : G.transmission v < 2 * d + d * (n - d - 2) := by omega
          have hstrict := Finset.sum_lt_sum
            (fun w _ ↦ by simpa [← hn_def] using (hvert w).2.1)
            ⟨v, Finset.mem_univ v, hlt⟩
          rw [← G.two_mul_wienerIndex, Finset.sum_const, Finset.card_univ, ← hn_def,
            smul_eq_mul] at hstrict
          omega
        obtain ⟨hn3, ⟨e⟩⟩ :=
          nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG hreg2
        rw [← hn_def] at hn3 e
        have hsc_cyc : (cycleGraph n).IsSelfCentered d := (e.isSelfCentered_iff d).mp hsc
        have hd_eq : d = n / 2 := by
          have h1 := hsc_cyc.eccent_eq ⟨0, by omega⟩
          rw [eccent_cycleGraph] at h1
          exact Nat.cast_injective h1.symm
        exact ⟨hn3, ⟨e⟩, hd_eq⟩
      have hnot_top : G ≠ ⊤ := by
        intro htop
        have hed := hsc.ediam_eq
        rw [htop, ediam_top] at hed
        have : d = 1 := Nat.cast_injective hed.symm
        omega
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_, ?_⟩
      · rcases id hev with ⟨k, hnk⟩
        have hkn : (n : ℤ) = 2 * (k : ℤ) := by omega
        have hid :
            8 * ((n : ℤ) * (d : ℤ)) + (n : ℤ) * ((n : ℤ) - 2) ^ 2 -
              4 * ((n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2))) =
                4 * (n : ℤ) * ((d : ℤ) - ((k : ℤ) - 1)) ^ 2 := by
          rw [hkn]; ring
        have hnn : 0 ≤ 4 * (n : ℤ) * ((d : ℤ) - ((k : ℤ) - 1)) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        rw [hecc_int]
        linarith only [h2W_int, hid, hnn]
      · rcases id hodd with ⟨k, hnk⟩
        have hkn : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
        have hid :
            8 * ((n : ℤ) * (d : ℤ)) + (n : ℤ) * (((n : ℤ) - 2) ^ 2 - 1) -
              4 * ((n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2))) =
                4 * (n : ℤ) * (((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) + 1)) := by
          rw [hkn]; ring
        have hprod :
            0 ≤ 4 * (n : ℤ) * (((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) + 1)) :=
          mul_nonneg (by omega) (mul_add_one_nonneg ((d : ℤ) - (k : ℤ)))
        rw [hecc_int]
        linarith only [h2W_int, hid, hprod]
      · split_ifs with hev
        · rcases id hev with ⟨k, hnk⟩
          have hkn : (n : ℤ) = 2 * (k : ℤ) := by omega
          constructor
          · intro heq
            exfalso
            rw [hecc_int] at heq
            have hid :
                8 * ((n : ℤ) * (d : ℤ)) + (n : ℤ) * ((n : ℤ) - 2) ^ 2 -
                  4 * ((n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2))) =
                    4 * (n : ℤ) * ((d : ℤ) - ((k : ℤ) - 1)) ^ 2 := by
              rw [hkn]; ring
            have hsq_nonneg : 0 ≤ 4 * (n : ℤ) * ((d : ℤ) - ((k : ℤ) - 1)) ^ 2 :=
              mul_nonneg (by omega) (sq_nonneg _)
            have h2Weq_int :
                2 * (G.wienerIndex : ℤ) =
                  (n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2)) := by
              linarith only [heq, h2W_int, hid, hsq_nonneg]
            have hsq0 : 4 * (n : ℤ) * ((d : ℤ) - ((k : ℤ) - 1)) ^ 2 = 0 := by
              linarith only [heq, h2Weq_int, hid]
            have hdk1 : (d : ℤ) = (k : ℤ) - 1 := by
              rcases mul_eq_zero.mp hsq0 with h4n | hsq
              · omega
              · have := sq_eq_zero_iff.mp hsq; linarith only [this]
            have h2Weq : 2 * G.wienerIndex = n * (2 * d + d * (n - d - 2)) := by
              zify [hd_le_n, hd2_le]; exact h2Weq_int
            obtain ⟨_, _, hd_div⟩ := hcyc_of_eq h2Weq
            have hdiv : n / 2 = k := by omega
            omega
          · rintro (hodd_cyc | hn1 | ⟨_, htop⟩ | ⟨hn5, _⟩)
            · exfalso
              have hodd := hodd_cyc.card_odd_and_three_le.2
              rw [← hn_def] at hodd
              exact Nat.not_even_iff_odd.mpr hodd hev
            · omega
            · exact False.elim (hnot_top htop)
            · omega
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          rcases id hodd with ⟨k, hnk⟩
          have hkn : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
          constructor
          · intro heq
            rw [hecc_int] at heq
            have hid :
                8 * ((n : ℤ) * (d : ℤ)) + (n : ℤ) * (((n : ℤ) - 2) ^ 2 - 1) -
                  4 * ((n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2))) =
                    4 * (n : ℤ) * (((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) + 1)) := by
              rw [hkn]; ring
            have hprod :
                0 ≤ 4 * (n : ℤ) * (((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) + 1)) :=
              mul_nonneg (by omega) (mul_add_one_nonneg ((d : ℤ) - (k : ℤ)))
            have h2Weq_int :
                2 * (G.wienerIndex : ℤ) =
                  (n : ℤ) * (2 * (d : ℤ) + (d : ℤ) * ((n : ℤ) - (d : ℤ) - 2)) := by
              linarith only [heq, h2W_int, hid, hprod]
            have h2Weq : 2 * G.wienerIndex = n * (2 * d + d * (n - d - 2)) := by
              zify [hd_le_n, hd2_le]; exact h2Weq_int
            obtain ⟨hn3, hcyc, _⟩ := hcyc_of_eq h2Weq
            left
            rw [isOddCycle_iff_card_odd_and_iso, ← hn_def]
            exact ⟨hodd, hn3, hcyc⟩
          · rintro (hodd_cyc | hn1 | ⟨hn4, _⟩ | ⟨_, htop⟩)
            · obtain ⟨_, _, ⟨e⟩⟩ := isOddCycle_iff_card_odd_and_iso.mp hodd_cyc
              rw [← hn_def] at e
              have he_odd : G ≃g cycleGraph (2 * k + 1) := hnk ▸ e
              have h2W_eq : 2 * G.wienerIndex = (2 * k + 1) * k * (k + 1) := by
                rw [he_odd.wienerIndex_eq, two_mul_wienerIndex_cycleGraph_odd]
              have hsc_cyc : (cycleGraph (2 * k + 1)).IsSelfCentered d :=
                (he_odd.isSelfCentered_iff d).mp hsc
              have hdk : d = k := by
                have h1 := hsc_cyc.eccent_eq ⟨0, by omega⟩
                rw [eccent_cycleGraph] at h1
                have hdiv : (2 * k + 1) / 2 = k := by omega
                rw [hdiv] at h1
                exact Nat.cast_injective h1.symm
              have h2W_z : 2 * (G.wienerIndex : ℤ) =
                  (2 * (k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) + 1) := by
                exact_mod_cast h2W_eq
              have hid_cyc :
                  4 * ((2 * (k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) + 1)) =
                    8 * ((2 * (k : ℤ) + 1) * (k : ℤ)) +
                      (2 * (k : ℤ) + 1) * (((2 * (k : ℤ) + 1) - 2) ^ 2 - 1) := by ring
              rw [hecc_int, hdk, hkn]
              linarith only [h2W_z, hid_cyc]
            · omega
            · omega
            · exact False.elim (hnot_top htop)

/-- A finite connected simple graph satisfies `G.radius = G.ediam` if and only if it is
`d`-self-centered for `d = (G.radius).toNat`. -/
theorem radius_eq_ediam_iff_isSelfCentered_toNat_radius {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.radius = G.ediam ↔ G.IsSelfCentered (G.radius).toNat := by
  have : Nonempty V := hG.nonempty
  rw [isSelfCentered_iff_radius_eq_and_ediam_eq]
  have hr_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
  have hcoe : ((G.radius).toNat : ℕ∞) = G.radius := ENat.natCast_toNat_eq_self.mpr hr_top
  rw [hcoe]
  exact ⟨fun h ↦ ⟨rfl, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

/-- Cleared-denominator integer upper bound on the Wiener index of a finite connected
self-centered simple graph of even order. -/
theorem wienerIndex_le_totalEccentricity_add_selfCentered_bound_even {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam)
    (heven : Even (Fintype.card V)) :
    8 * (G.wienerIndex : ℤ) ≤
      8 * (G.totalEccentricity : ℤ) + (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2 :=
  (selfCentered_bound_int_aux hG ((radius_eq_ediam_iff_isSelfCentered_toNat_radius hG).mp hsc)).1
    heven

/-- Cleared-denominator integer upper bound on the Wiener index of a finite connected
self-centered simple graph of odd order. -/
theorem wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam)
    (hodd : Odd (Fintype.card V)) :
    8 * (G.wienerIndex : ℤ) ≤
      8 * (G.totalEccentricity : ℤ) +
        (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1) :=
  (selfCentered_bound_int_aux hG ((radius_eq_ediam_iff_isSelfCentered_toNat_radius hG).mp hsc)).2.1
    hodd

/-- Cleared-denominator integer equality characterization for the self-centered upper bound,
characterizing equality as odd cycles together with `K₁`, `K₄`, and `K₅`. -/
theorem wienerIndex_eq_totalEccentricity_add_selfCentered_bound_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam) :
    (if Even (Fintype.card V) then
      8 * (G.wienerIndex : ℤ) =
        8 * (G.totalEccentricity : ℤ) + (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2
    else
      8 * (G.wienerIndex : ℤ) =
        8 * (G.totalEccentricity : ℤ) +
          (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1)) ↔
      G.IsOddCycle ∨ Fintype.card V = 1 ∨
        (Fintype.card V = 4 ∧ G = ⊤) ∨ (Fintype.card V = 5 ∧ G = ⊤) :=
  (selfCentered_bound_int_aux hG ((radius_eq_ediam_iff_isSelfCentered_toNat_radius hG).mp hsc)).2.2

/-- Exact rational upper bound `W(G) ≤ ε(G) + |V| * (|V| - 2)^2 / 8` for any finite connected
self-centered simple graph of even order. -/
theorem wienerIndex_le_totalEccentricity_add_selfCentered_bound_even_rat {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam)
    (heven : Even (Fintype.card V)) :
    (G.wienerIndex : ℚ) ≤
      (G.totalEccentricity : ℚ) +
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 2) ^ 2 / 8 := by
  have hz := wienerIndex_le_totalEccentricity_add_selfCentered_bound_even hG hsc heven
  have hq : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) ≤
      ((8 * (G.totalEccentricity : ℤ) +
        (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2 : ℤ) : ℚ) :=
    Int.cast_le.mpr hz
  push_cast at hq
  linarith

/-- Exact rational upper bound `W(G) ≤ ε(G) + |V| * ((|V| - 2)^2 - 1) / 8` for any finite
connected self-centered simple graph of odd order. -/
theorem wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd_rat {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam)
    (hodd : Odd (Fintype.card V)) :
    (G.wienerIndex : ℚ) ≤
      (G.totalEccentricity : ℚ) +
        (Fintype.card V : ℚ) * (((Fintype.card V : ℚ) - 2) ^ 2 - 1) / 8 := by
  have hz := wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd hG hsc hodd
  have hq : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) ≤
      ((8 * (G.totalEccentricity : ℤ) +
        (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1) : ℤ) : ℚ) :=
    Int.cast_le.mpr hz
  push_cast at hq
  linarith

/-- Exact rational equality characterization for the self-centered upper bound, characterizing
equality as odd cycles together with `K₁`, `K₄`, and `K₅`. -/
theorem wienerIndex_eq_totalEccentricity_add_selfCentered_bound_rat_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hsc : G.radius = G.ediam) :
    (if Even (Fintype.card V) then
      (G.wienerIndex : ℚ) =
        (G.totalEccentricity : ℚ) +
          (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 2) ^ 2 / 8
    else
      (G.wienerIndex : ℚ) =
        (G.totalEccentricity : ℚ) +
          (Fintype.card V : ℚ) * (((Fintype.card V : ℚ) - 2) ^ 2 - 1) / 8) ↔
      G.IsOddCycle ∨ Fintype.card V = 1 ∨
        (Fintype.card V = 4 ∧ G = ⊤) ∨ (Fintype.card V = 5 ∧ G = ⊤) := by
  rw [← wienerIndex_eq_totalEccentricity_add_selfCentered_bound_iff hG hsc]
  split_ifs with hev
  · constructor
    · intro hq
      have hq8 : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) =
          ((8 * (G.totalEccentricity : ℤ) +
            (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2 : ℤ) : ℚ) := by
        push_cast; linarith
      exact Int.cast_injective hq8
    · intro hz
      have hq8 : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) =
          ((8 * (G.totalEccentricity : ℤ) +
            (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2 : ℤ) : ℚ) :=
        congrArg Int.cast hz
      push_cast at hq8
      linarith
  · constructor
    · intro hq
      have hq8 : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) =
          ((8 * (G.totalEccentricity : ℤ) +
            (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1) : ℤ) : ℚ) := by
        push_cast; linarith
      exact Int.cast_injective hq8
    · intro hz
      have hq8 : ((8 * (G.wienerIndex : ℤ) : ℤ) : ℚ) =
          ((8 * (G.totalEccentricity : ℤ) +
            (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 2) ^ 2 - 1) : ℤ) : ℚ) :=
        congrArg Int.cast hz
      push_cast at hq8
      linarith

/-- Witness on `K₁` (`Fin 1`) attaining equality in the rational self-centered upper bound despite
not being an odd cycle. -/
theorem selfCentered_eq_fin_one_witness :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).radius = (⊤ : SimpleGraph (Fin 1)).ediam ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsOddCycle ∧
      (((⊤ : SimpleGraph (Fin 1)).wienerIndex : ℚ) =
        ((⊤ : SimpleGraph (Fin 1)).totalEccentricity : ℚ) +
          (Fintype.card (Fin 1) : ℚ) * (((Fintype.card (Fin 1) : ℚ) - 2) ^ 2 - 1) / 8) := by
  have hsc : (⊤ : SimpleGraph (Fin 1)).IsSelfCentered 0 := fun x ↦ by
    simp [eccent_eq_zero_of_subsingleton]
  refine ⟨connected_top, hsc.radius_eq.trans hsc.ediam_eq.symm, fun hodd ↦ ?_, ?_⟩
  · have h3 := hodd.card_odd_and_three_le.1
    rw [Fintype.card_fin] at h3
    omega
  · rw [(⊤ : SimpleGraph (Fin 1)).wienerIndex_eq_zero_of_subsingleton,
      (⊤ : SimpleGraph (Fin 1)).totalEccentricity_eq_zero_of_subsingleton, Fintype.card_fin]
    norm_num

/-- Witness on `K₄` (`Fin 4`) attaining equality in the rational self-centered upper bound despite
not being an odd cycle. -/
theorem selfCentered_eq_fin_four_top_witness :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).radius = (⊤ : SimpleGraph (Fin 4)).ediam ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsOddCycle ∧
      (((⊤ : SimpleGraph (Fin 4)).wienerIndex : ℚ) =
        ((⊤ : SimpleGraph (Fin 4)).totalEccentricity : ℚ) +
          (Fintype.card (Fin 4) : ℚ) * ((Fintype.card (Fin 4) : ℚ) - 2) ^ 2 / 8) := by
  refine ⟨connected_top, by simp, fun hodd ↦ ?_, ?_⟩
  · have ho := hodd.card_odd_and_three_le.2
    rw [Fintype.card_fin] at ho
    exact Nat.not_even_iff_odd.mpr ho (by decide)
  · rw [wienerIndex_top, totalEccentricity_top, Fintype.card_fin]
    norm_num

/-- Witness on `K₅` (`Fin 5`) attaining equality in the rational self-centered upper bound despite
not being an odd cycle. -/
theorem selfCentered_eq_fin_five_top_witness :
    (⊤ : SimpleGraph (Fin 5)).Connected ∧
      (⊤ : SimpleGraph (Fin 5)).radius = (⊤ : SimpleGraph (Fin 5)).ediam ∧
      ¬ (⊤ : SimpleGraph (Fin 5)).IsOddCycle ∧
      (((⊤ : SimpleGraph (Fin 5)).wienerIndex : ℚ) =
        ((⊤ : SimpleGraph (Fin 5)).totalEccentricity : ℚ) +
          (Fintype.card (Fin 5) : ℚ) * (((Fintype.card (Fin 5) : ℚ) - 2) ^ 2 - 1) / 8) := by
  refine ⟨connected_top, by simp, fun hodd ↦ ?_, ?_⟩
  · rcases isOddCycle_iff.mp hodd with ⟨m, _, _, ⟨e⟩⟩
    have hc := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    subst hc
    have hdeg := e.degree_eq (0 : Fin 5)
    have hd_top : (⊤ : SimpleGraph (Fin 5)).degree (0 : Fin 5) = 4 := by decide
    have hd_cyc : (cycleGraph 5).degree (e (0 : Fin 5)) = 2 :=
      cycleGraph_degree_three_le (n := 2) (v := e (0 : Fin 5))
    omega
  · rw [wienerIndex_top, totalEccentricity_top, Fintype.card_fin]
    norm_num

end SelfCenteredBound

/-! ### 4. Nordhaus–Gaddum Type Upper Bound -/

section NordhausGaddum

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_edgeFinset] at he1 he2
    induction e using Sym2.ind with | _ a b =>
    exact he2.2 he1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp only [Finset.mem_union, mem_edgeFinset]
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, compl_adj, top_adj]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

/-- Cleared-denominator Nordhaus–Gaddum upper bound on
`2 * (W(G) + W(Gᶜ)) + ξ^c(G) + ξ^c(Gᶜ)` when both `G` and its complement `Gᶜ` are connected. -/
theorem wienerIndex_add_compl_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) :
    2 * (G.wienerIndex + Gᶜ.wienerIndex) + G.eccentricConnectivity + Gᶜ.eccentricConnectivity ≤
      (Fintype.card V - 1) * (G.totalEccentricity + Gᶜ.totalEccentricity) +
        2 * (Fintype.card V).choose 2 := by
  have h1 := two_mul_wienerIndex_le_eccentricConnectivity_bound hG
  have h2 := two_mul_wienerIndex_le_eccentricConnectivity_bound hGc
  have hedges : #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 :=
    card_edgeFinset_add_compl G
  simp only [mul_add]
  omega

/-- Rational Nordhaus–Gaddum upper bound relating `W(G) + W(Gᶜ)` to `(|V|).choose 2`, total
eccentricity, and eccentric connectivity when both `G` and its complement `Gᶜ` are connected. -/
theorem wienerIndex_add_compl_le_rat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) :
    (G.wienerIndex : ℚ) + (Gᶜ.wienerIndex : ℚ) ≤
      ((Fintype.card V).choose 2 : ℚ) +
        (1 / 2 : ℚ) *
          (((Fintype.card V : ℚ) - 1) *
              ((G.totalEccentricity : ℚ) + (Gᶜ.totalEccentricity : ℚ)) -
            (Gᶜ.eccentricConnectivity : ℚ) - (G.eccentricConnectivity : ℚ)) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat := wienerIndex_add_compl_le hG hGc
  have hq : ((2 * (G.wienerIndex + Gᶜ.wienerIndex) +
      G.eccentricConnectivity + Gᶜ.eccentricConnectivity : ℕ) : ℚ) ≤
    (((Fintype.card V - 1) * (G.totalEccentricity + Gᶜ.totalEccentricity) +
      2 * (Fintype.card V).choose 2 : ℕ) : ℚ) :=
    Nat.cast_le.mpr hnat
  push_cast [Nat.cast_sub hn1] at hq
  linarith

end NordhausGaddum

end Papers.arxiv_2103_02307
