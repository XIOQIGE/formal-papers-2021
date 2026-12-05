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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# General Lower Bounds Between Wiener Index and Total Eccentricity

This module formalizes the general lower bounds of Section 2 (``,
lines 111–183) of `arXiv:2103.02307` (`arXiv:2103.02307v1`, *On the Relation Between Wiener Index
and Eccentricity of a Graph* by H. Darabi, Y. Alizadeh, S. Klavžar, and K. C. Das). All results
are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_02307.wienerIndex_ge_totalEccentricity_add_edges_sub_card`
* `Papers.arxiv_2103_02307.wienerIndex_ge_totalEccentricity_add_ncard_edgeSet_sub_card`
* `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff`
* `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_ncard_edgeSet_sub_card_iff`
* `Papers.arxiv_2103_02307.not_wienerIndex_eq_of_subsingleton_fin_one`
* `Papers.arxiv_2103_02307.totalEccentricity_le_wienerIndex_of_four_le_card`
* `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_iff_of_four_le_card`
* `Papers.arxiv_2103_02307.totalEccentricity_lt_wienerIndex_of_five_le_card`

## Source correspondence

* `` (lines 111–157):
  `wienerIndex_ge_totalEccentricity_add_edges_sub_card`,
  `wienerIndex_ge_totalEccentricity_add_ncard_edgeSet_sub_card`,
  `wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff`,
  `wienerIndex_eq_totalEccentricity_add_ncard_edgeSet_sub_card_iff`,
  `not_wienerIndex_eq_of_subsingleton_fin_one`.
* `` and the remark at line 183 (lines 161–183):
  `totalEccentricity_le_wienerIndex_of_four_le_card`,
  `wienerIndex_eq_totalEccentricity_iff_of_four_le_card`,
  `totalEccentricity_lt_wienerIndex_of_five_le_card`.

## Formalization Notes

1. In `` (line 115), the equality characterization omits `n(G) ≥ 2`: for `K₁`
   (`Fin 1`), `W(K₁) = 0 ≠ 0 + 0 - 1 = ε(K₁) + m(K₁) - n(K₁)` even though `K₁` is obtained from
   `K₁` by deleting the empty matching, witnessed by `not_wienerIndex_eq_of_subsingleton_fin_one`.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2103_02307

/-! ### 1. Lower Bound in Terms of Total Eccentricity, Size, and Order -/

section LowerBoundSizeOrder

private lemma two_le_toNat_eccent_of_degree_lt {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v : V}
    (hv : G.degree v < Fintype.card V - 1) : 2 ≤ (G.eccent v).toNat := by
  have hne1 : G.eccent v ≠ 1 := by
    intro h1
    have huniv : G.IsUniversal v := (G.eccent_eq_one_iff v).mp h1
    have hdeg := G.degree_eq_card_sub_one_iff_isUniversal.mpr huniv
    omega
  have hne0 : G.eccent v ≠ 0 := G.eccent_ne_zero v
  have hcoe : (((G.eccent v).toNat : ℕ) : ℕ∞) = G.eccent v := hG.coe_toNat_eccent v
  have h0 : (G.eccent v).toNat ≠ 0 := fun h ↦ hne0 (by rw [← hcoe, h]; rfl)
  have h1 : (G.eccent v).toNat ≠ 1 := fun h ↦ hne1 (by rw [← hcoe, h]; rfl)
  omega

private lemma transmission_ge_two_eccent_add_card_sub_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (he : 2 ≤ (G.eccent v).toNat) :
    2 * (G.eccent v).toNat + Fintype.card V - 4 ≤ G.transmission v := by
  classical
  obtain ⟨u, hu⟩ := hG.exists_dist_eq_toNat_eccent v
  set e : ℕ := (G.eccent v).toNat
  obtain ⟨p, hp⟩ := (hG v u).exists_walk_length_eq_dist
  set w : V := p.getVert (e - 1)
  have hle_len : e - 1 ≤ p.length := by omega
  have hvw : G.dist v w = e - 1 := by
    have h1 : G.dist v w ≤ (p.take (e - 1)).length := dist_le (p.take (e - 1))
    have h2 : G.dist w u ≤ (p.drop (e - 1)).length := dist_le (p.drop (e - 1))
    have htri : G.dist v u ≤ G.dist v w + G.dist w u := hG.dist_triangle
    rw [Walk.take_length, Nat.min_eq_left hle_len] at h1
    rw [Walk.drop_length] at h2
    omega
  have hvu_ne : v ≠ u := fun h ↦ by rw [h, SimpleGraph.dist_self] at hu; omega
  have hvw_ne : v ≠ w := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hvw; omega
  have hwu_ne : w ≠ u := fun h ↦ by rw [h, hu] at hvw; omega
  let T : Finset V := {v, w, u}
  have hT_card : #T = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hvw_ne, hvu_ne]), Finset.card_pair hwu_ne]
  have hsum_T : ∑ x ∈ T, G.dist v x = e + (e - 1) := by
    rw [Finset.sum_insert (by simp [hvw_ne, hvu_ne]), Finset.sum_pair hwu_ne,
      SimpleGraph.dist_self, zero_add, hvw, hu]
    omega
  have hrest : ∀ x ∈ Finset.univ \ T, 1 ≤ G.dist v x := by
    intro x hx
    have hxv : x ≠ v := by
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hx
      exact hx.1
    exact hG.pos_dist_of_ne hxv.symm
  have hsum_rest : #(Finset.univ \ T) ≤ ∑ x ∈ Finset.univ \ T, G.dist v x := by
    calc #(Finset.univ \ T) = ∑ _x ∈ Finset.univ \ T, 1 := by simp
      _ ≤ ∑ x ∈ Finset.univ \ T, G.dist v x := Finset.sum_le_sum hrest
  have hcard_rest : #(Finset.univ \ T) = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT_card]
  have htr : G.transmission v = ∑ x ∈ T, G.dist v x + ∑ x ∈ Finset.univ \ T, G.dist v x := by
    rw [transmission_def, ← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
  omega

private lemma wienerIndex_lower_bound_aux {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.totalEccentricity : ℤ) + #G.edgeFinset - Fintype.card V ≤ G.wienerIndex ∧
    ((G.wienerIndex : ℤ) = (G.totalEccentricity : ℤ) + #G.edgeFinset - Fintype.card V ↔
      ∀ v : V, G.degree v = Fintype.card V - 1 ∨ G.degree v = Fintype.card V - 2) := by
  classical
  set n : ℕ := Fintype.card V with hn_def
  set m : ℕ := #G.edgeFinset with hm_def
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn1 : 1 ≤ n := by omega
  let S : Finset V := Finset.univ.filter fun u : V ↦ G.degree u = n - 1
  set k : ℕ := #S with hk_def
  have hk_le : k ≤ n := by
    calc k ≤ #(Finset.univ : Finset V) := Finset.card_le_univ S
      _ = n := by rw [Finset.card_univ, ← hn_def]
  have hhand : ∑ v : V, G.degree v = 2 * m := G.sum_degrees_eq_twice_card_edges
  have h2W : 2 * G.wienerIndex = ∑ v : V, G.transmission v := G.two_mul_wienerIndex
  by_cases hk : 1 ≤ k
  · have htr_ge : ∀ v : V, 2 * (n - 1) - G.degree v ≤ G.transmission v := by
      intro v
      simpa [← hn_def] using hG.two_mul_card_sub_two_sub_degree_le_transmission v
    have hecc_S : ∀ v ∈ S, (G.eccent v).toNat = 1 := by
      intro v hv
      have hdeg : G.degree v = Fintype.card V - 1 := by
        simpa [hn_def] using (Finset.mem_filter.mp hv).2
      have huniv : G.IsUniversal v := G.degree_eq_card_sub_one_iff_isUniversal.mp hdeg
      rw [huniv.eccent_eq_one, ENat.toNat_one]
    have hnot_mem_S : ∀ v ∈ Finset.univ \ S, G.degree v ≠ n - 1 := by
      intro v hv hdeg
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdeg⟩)
    have hecc_notS : ∀ v ∈ Finset.univ \ S, (G.eccent v).toNat = 2 := by
      intro v hv
      have hlt : G.degree v < Fintype.card V - 1 := by
        have h1 := hnot_mem_S v hv
        have h2 := G.degree_lt_card_verts v
        omega
      have hge2 : 2 ≤ (G.eccent v).toNat := two_le_toNat_eccent_of_degree_lt hG hlt
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      have hsuniv : G.IsUniversal s :=
        G.degree_eq_card_sub_one_iff_isUniversal.mp
          (by simpa [hn_def] using (Finset.mem_filter.mp hs).2)
      have hle2 : G.eccent v ≤ 2 := by
        rw [eccent_le_iff]
        intro w
        rcases eq_or_ne v w with rfl | hvw
        · simp
        · rcases eq_or_ne v s with rfl | hvs
          · exact (edist_eq_one_iff_adj.mpr (hsuniv hvw)).le.trans one_le_two
          · rcases eq_or_ne s w with rfl | hsw
            · exact (edist_eq_one_iff_adj.mpr (hsuniv (Ne.symm hvs)).symm).le.trans one_le_two
            · calc G.edist v w ≤ G.edist v s + G.edist s w := G.edist_triangle
                _ = 1 + 1 := by
                  rw [edist_eq_one_iff_adj.mpr (hsuniv (Ne.symm hvs)).symm,
                    edist_eq_one_iff_adj.mpr (hsuniv hsw)]
                _ = 2 := rfl
      have hle2' : (G.eccent v).toNat ≤ 2 := ENat.toNat_le_toNat hle2 (by decide)
      omega
    have hecc_sum : G.totalEccentricity + k = 2 * n := by
      rw [totalEccentricity_def, ← Finset.sum_sdiff (Finset.subset_univ S)]
      rw [Finset.sum_congr rfl hecc_notS, Finset.sum_congr rfl hecc_S]
      simp only [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, ← hn_def, ← hk_def, smul_eq_mul, mul_one]
      omega
    have hdeg_split : ∑ v : V, G.degree v = k * (n - 1) + ∑ v ∈ Finset.univ \ S, G.degree v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_congr rfl (fun v hv ↦
        (Finset.mem_filter.mp hv).2), Finset.sum_const, ← hk_def, smul_eq_mul, add_comm]
    have hdeg_notS : ∀ v ∈ Finset.univ \ S, G.degree v ≤ n - 2 := by
      intro v hv
      have h1 := hnot_mem_S v hv
      have h2 := G.degree_lt_card_verts v
      omega
    have hsum_notS_le : ∑ v ∈ Finset.univ \ S, G.degree v ≤ (n - k) * (n - 2) := by
      calc ∑ v ∈ Finset.univ \ S, G.degree v ≤ ∑ _v ∈ Finset.univ \ S, (n - 2) :=
            Finset.sum_le_sum hdeg_notS
        _ = (n - k) * (n - 2) := by
            simp [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              ← hn_def, ← hk_def]
    have htr_sum : n * (2 * (n - 1)) - 2 * m ≤ ∑ v : V, G.transmission v := by
      have h1 : ∑ v : V, (2 * (n - 1) - G.degree v) ≤ ∑ v : V, G.transmission v :=
        Finset.sum_le_sum fun v _ ↦ htr_ge v
      have h2 : ∑ v : V, (2 * (n - 1) - G.degree v) + ∑ v : V, G.degree v =
          ∑ _v : V, (2 * (n - 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hdv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
        omega
      rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, hhand] at h2
      omega
    have h2m_le_max : 2 * m ≤ n * (2 * (n - 1)) := by
      have hdv_le : ∑ v : V, G.degree v ≤ ∑ _v : V, (n - 1) :=
        Finset.sum_le_sum fun v _ ↦ by
          have := G.degree_lt_card_verts v; omega
      rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, hhand] at hdv_le
      nlinarith
    have h2m_bound : 2 * m + 2 * n ≤ n * n + k := by
      zify [hn1, hn2, hk_le] at hhand hdeg_split hsum_notS_le ⊢
      nlinarith
    have hineq_nat : G.totalEccentricity + m ≤ G.wienerIndex + n := by
      zify [hn1, hn2, hk_le, h2m_le_max] at h2W hecc_sum htr_sum h2m_bound ⊢
      nlinarith
    refine ⟨by omega, ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
    · have hsum_notS_eq : ∑ v ∈ Finset.univ \ S, G.degree v = (n - k) * (n - 2) := by
        zify [hn1, hn2, hk_le,
          h2m_le_max] at heq h2W hecc_sum htr_sum hhand hdeg_split hsum_notS_le ⊢
        nlinarith
      intro v
      by_cases hv : v ∈ S
      · left; exact (Finset.mem_filter.mp hv).2
      · right
        have hv' : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        by_contra hne
        have hlt : G.degree v < n - 2 := by have := hdeg_notS v hv'; omega
        have hstrict := Finset.sum_lt_sum (fun x hx ↦ hdeg_notS x hx) ⟨v, hv', hlt⟩
        rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, ← hn_def, ← hk_def, smul_eq_mul] at hstrict
        omega
    · have htr_eq : ∀ v : V, G.transmission v = 2 * (n - 1) - G.degree v := by
        intro v
        rw [hn_def, hG.transmission_eq_two_mul_card_sub_two_sub_degree_iff]
        have hcoe := hG.coe_toNat_eccent v
        by_cases hv : v ∈ S
        · rw [← hcoe, hecc_S v hv]; decide
        · have hv' : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          rw [← hcoe, hecc_notS v hv']
          rfl
      have htr_sum_eq : ∑ v : V, G.transmission v = n * (2 * (n - 1)) - 2 * m := by
        rw [Finset.sum_congr rfl fun v _ ↦ htr_eq v]
        have h2 : ∑ v : V, (2 * (n - 1) - G.degree v) + ∑ v : V, G.degree v =
            ∑ _v : V, (2 * (n - 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hdv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
          omega
        rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, hhand] at h2
        omega
      have hnotS_eq : ∀ v ∈ Finset.univ \ S, G.degree v = n - 2 := by
        intro v hv
        have hnot : G.degree v ≠ n - 1 := hnot_mem_S v hv
        rcases hall v with h1 | h2
        · exact (hnot h1).elim
        · exact h2
      have h2m_eq : 2 * m + 2 * n = n * n + k := by
        rw [← hhand, hdeg_split, Finset.sum_congr rfl hnotS_eq, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          ← hn_def, ← hk_def, smul_eq_mul]
        zify [hn1, hn2, hk_le]
        ring
      zify [hn1, hn2, hk_le, h2m_le_max] at h2W hecc_sum htr_sum_eq h2m_eq ⊢
      nlinarith
  · have hnotS : ∀ v : V, G.degree v ≠ n - 1 := by
      intro v hv
      have hmem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hpos : 0 < #S := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    have hdeg_le : ∀ v : V, G.degree v ≤ n - 2 := fun v ↦ by
      have h1 := hnotS v
      have h2 := G.degree_lt_card_verts v
      omega
    have hecc_ge2 : ∀ v : V, 2 ≤ (G.eccent v).toNat := fun v ↦
      two_le_toNat_eccent_of_degree_lt hG (by
        have h1 := hnotS v
        have h2 := G.degree_lt_card_verts v
        omega)
    have hn4 : 4 ≤ n := by
      by_contra hlt
      obtain ⟨v⟩ := hG.nonempty
      obtain ⟨u, hu⟩ := hG.exists_dist_eq_toNat_eccent v
      obtain ⟨p, hp⟩ := (hG v u).exists_walk_length_eq_dist
      set e : ℕ := (G.eccent v).toNat
      have he2 : 2 ≤ e := hecc_ge2 v
      set w : V := p.getVert (e - 1)
      have hvw : G.dist v w = e - 1 := by
        have h1 : G.dist v w ≤ (p.take (e - 1)).length := dist_le (p.take (e - 1))
        have h2 : G.dist w u ≤ (p.drop (e - 1)).length := dist_le (p.drop (e - 1))
        have htri : G.dist v u ≤ G.dist v w + G.dist w u := hG.dist_triangle
        rw [Walk.take_length, Nat.min_eq_left (by omega)] at h1
        rw [Walk.drop_length] at h2
        omega
      have hvu_ne : v ≠ u := fun h ↦ by rw [h, SimpleGraph.dist_self] at hu; omega
      have hvw_ne : v ≠ w := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hvw; omega
      have hwu_ne : w ≠ u := fun h ↦ by rw [h, hu] at hvw; omega
      have hn3 : 3 ≤ n := by
        have hc : ({v, w, u} : Finset V).card ≤ n := by
          rw [hn_def]; exact Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hvw_ne, hvu_ne]), Finset.card_pair hwu_ne] at hc
        omega
      have hn_eq3 : n = 3 := by omega
      have hd1 : ∀ x : V, 1 ≤ G.degree x := fun x ↦ by
        obtain ⟨z, hz⟩ := exists_ne x
        obtain ⟨q⟩ := hG x z
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr
          ⟨q.snd, (mem_neighborFinset ..).mpr (q.adj_snd (Walk.not_nil_of_ne hz.symm))⟩
      have hreg1 : ∀ x : V, G.degree x = 1 := fun x ↦ by
        have h1 := hd1 x; have h2 := hdeg_le x; omega
      have hsum3 : ∑ x : V, G.degree x = 3 := by
        rw [Finset.sum_congr rfl fun x _ ↦ hreg1 x, Finset.sum_const, Finset.card_univ,
          ← hn_def, smul_eq_mul, mul_one, hn_eq3]
      omega
    have htr_ge : ∀ v : V, 2 * (G.eccent v).toNat + n - 4 ≤ G.transmission v := fun v ↦ by
      simpa [← hn_def] using transmission_ge_two_eccent_add_card_sub_four hG v (hecc_ge2 v)
    have htr_sum : 2 * G.totalEccentricity + n * (n - 4) ≤ ∑ v : V, G.transmission v := by
      calc 2 * G.totalEccentricity + n * (n - 4)
          = ∑ v : V, (2 * (G.eccent v).toNat + n - 4) := by
            rw [totalEccentricity_def, Finset.mul_sum]
            have hconst : n * (n - 4) = ∑ _v : V, (n - 4) := by
              rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul]
            rw [hconst, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have := hecc_ge2 v
            omega
        _ ≤ ∑ v : V, G.transmission v := Finset.sum_le_sum fun v _ ↦ htr_ge v
    have h2m_le : 2 * m ≤ n * (n - 2) := by
      calc 2 * m = ∑ v : V, G.degree v := hhand.symm
        _ ≤ ∑ _v : V, (n - 2) := Finset.sum_le_sum fun v _ ↦ hdeg_le v
        _ = n * (n - 2) := by rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul]
    have hineq_nat : G.totalEccentricity + m ≤ G.wienerIndex + n := by
      zify [hn2, hn4] at h2W htr_sum h2m_le ⊢
      nlinarith
    refine ⟨by omega, ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
    · have h2m_eq : 2 * m = n * (n - 2) := by
        zify [hn2, hn4] at heq h2W htr_sum h2m_le ⊢
        nlinarith
      intro v
      right
      by_contra hne
      have hlt : G.degree v < n - 2 := by have := hdeg_le v; omega
      have hstrict := Finset.sum_lt_sum (fun x _ ↦ hdeg_le x) ⟨v, Finset.mem_univ v, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, hhand] at hstrict
      omega
    · have hall2 : ∀ v : V, G.degree v = n - 2 := fun v ↦
        (hall v).resolve_left (hnotS v)
      have hecc_eq2 : ∀ v : V, (G.eccent v).toNat = 2 := by
        intro v
        have hge2 := hecc_ge2 v
        have hle2 : (G.eccent v).toNat ≤ 2 := by
          have hecc_le : G.eccent v ≤ 2 := by
            rw [eccent_le_iff]
            intro w
            rcases eq_or_ne v w with rfl | hvw
            · simp
            · by_cases hadj : G.Adj v w
              · exact (edist_eq_one_iff_adj.mpr hadj).le.trans one_le_two
              · have hdisj : ¬ Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
                  intro hdisj
                  have hunion : G.neighborFinset v ∪ G.neighborFinset w ⊆
                      Finset.univ \ {v, w} := by
                    intro z hz
                    simp only [Finset.mem_union, mem_neighborFinset] at hz
                    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, not_or, true_and]
                    rcases hz with hzv | hzw
                    · exact ⟨hzv.ne', fun h ↦ hadj (h ▸ hzv)⟩
                    · exact ⟨fun h ↦ hadj (h ▸ hzw.symm), hzw.ne'⟩
                  have hcard_le := Finset.card_le_card hunion
                  rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
                    G.card_neighborFinset_eq_degree, hall2 v, hall2 w,
                    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                    ← hn_def, Finset.card_pair hvw] at hcard_le
                  omega
                rw [Finset.not_disjoint_iff] at hdisj
                obtain ⟨z, hzv, hzw⟩ := hdisj
                rw [mem_neighborFinset] at hzv hzw
                calc G.edist v w ≤ G.edist v z + G.edist z w := G.edist_triangle
                  _ = 1 + 1 := by
                    rw [edist_eq_one_iff_adj.mpr hzv, edist_eq_one_iff_adj.mpr hzw.symm]
                  _ = 2 := rfl
          exact ENat.toNat_le_toNat hecc_le (by decide)
        omega
      have htr_eq : ∀ v : V, G.transmission v = n := by
        intro v
        have h1 : G.transmission v = 2 * (n - 1) - G.degree v := by
          rw [hn_def, hG.transmission_eq_two_mul_card_sub_two_sub_degree_iff,
            ← hG.coe_toNat_eccent v, hecc_eq2 v]
          rfl
        rw [h1, hall2 v]
        omega
      have hecc_tot : G.totalEccentricity = 2 * n := by
        rw [totalEccentricity_def, Finset.sum_congr rfl fun v _ ↦ hecc_eq2 v,
          Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, mul_comm]
      have htr_tot : ∑ v : V, G.transmission v = n * n := by
        rw [Finset.sum_congr rfl fun v _ ↦ htr_eq v, Finset.sum_const, Finset.card_univ,
          ← hn_def, smul_eq_mul]
      have h2m_eq : 2 * m = n * (n - 2) := by
        rw [← hhand, Finset.sum_congr rfl fun v _ ↦ hall2 v, Finset.sum_const, Finset.card_univ,
          ← hn_def, smul_eq_mul]
      zify [hn2, hn4] at h2W hecc_tot htr_tot h2m_eq ⊢
      nlinarith

private lemma isMatchingSet_unique_endpoint {V : Type*} {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v w₁ w₂ : V} (h1 : s(v, w₁) ∈ M) (h2 : s(v, w₂) ∈ M) :
    w₁ = w₂ := by
  rw [G.isMatchingSet_iff] at hM
  by_contra hne
  have heq : s(v, w₁) ≠ s(v, w₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne rfl
  exact Set.disjoint_left.mp (hM.2 h1 h2 heq) (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)

private lemma forall_degree_eq_card_sub_one_or_two_iff_exists_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v : V, G.degree v = Fintype.card V - 1 ∨ G.degree v = Fintype.card V - 2) ↔
      ∃ M : Set (Sym2 V),
        (⊤ : SimpleGraph V).IsMatchingSet M ∧ G = (⊤ : SimpleGraph V).deleteEdges M := by
  classical
  set n : ℕ := Fintype.card V with hn_def
  refine ⟨fun hall ↦ ?_, fun ⟨M, hM, hG⟩ ↦ ?_⟩
  · refine ⟨Gᶜ.edgeSet, ?_, ?_⟩
    · rw [(⊤ : SimpleGraph V).isMatchingSet_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        simp only [mem_edgeSet, compl_adj, top_adj] at he ⊢
        exact he.1
      · intro e₁ he₁ e₂ he₂ hne
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d =>
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [mem_edgeSet, compl_adj] at he₁ he₂
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hx1 hx2
        obtain ⟨y, he1_eq, hxy, hnxy⟩ : ∃ y : V, s(a, b) = s(x, y) ∧ x ≠ y ∧ ¬ G.Adj x y := by
          rcases hx1 with rfl | rfl
          · exact ⟨b, rfl, he₁.1, he₁.2⟩
          · exact ⟨a, Sym2.eq_swap, he₁.1.symm, fun h ↦ he₁.2 h.symm⟩
        obtain ⟨z, he2_eq, hxz, hnxz⟩ : ∃ z : V, s(c, d) = s(x, z) ∧ x ≠ z ∧ ¬ G.Adj x z := by
          rcases hx2 with rfl | rfl
          · exact ⟨d, rfl, he₂.1, he₂.2⟩
          · exact ⟨c, Sym2.eq_swap, he₂.1.symm, fun h ↦ he₂.2 h.symm⟩
        have hyz : y ≠ z := fun h ↦ hne (by rw [he1_eq, he2_eq, h])
        have hsub : G.neighborFinset x ⊆ Finset.univ \ {x, y, z} := by
          intro w hw
          rw [mem_neighborFinset] at hw
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, not_or, true_and]
          exact ⟨hw.ne', fun h ↦ hnxy (h ▸ hw), fun h ↦ hnxz (h ▸ hw)⟩
        have h3_le_n : 3 ≤ n := by
          have hc : ({x, y, z} : Finset V).card ≤ n := by
            rw [hn_def]; exact Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at hc
          exact hc
        have hcard := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hn_def,
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at hcard
        rcases hall x with h1 | h2 <;> omega
    · ext u v
      simp only [deleteEdges_adj, top_adj, mem_edgeSet, compl_adj]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
  · intro v
    have hM' := ((⊤ : SimpleGraph V).isMatchingSet_iff M).mp hM
    by_cases hcov : ∃ w : V, s(v, w) ∈ M
    · right
      obtain ⟨w, hvw_mem⟩ := hcov
      have hvw_ne : w ≠ v := fun h ↦ by
        subst h
        have hedge := hM'.1 hvw_mem
        simp at hedge
      have hneigh : G.neighborFinset v = Finset.univ \ {v, w} := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and]
        rw [hG, deleteEdges_adj, top_adj]
        refine ⟨fun ⟨hvz, hnotM⟩ ↦ ⟨hvz.symm, fun hzw ↦ hnotM (hzw ▸ hvw_mem)⟩,
          fun ⟨hzv, hzw⟩ ↦
            ⟨Ne.symm hzv, fun hmem ↦ hzw (isMatchingSet_unique_endpoint hM hmem hvw_mem)⟩⟩
      rw [← G.card_neighborFinset_eq_degree, hneigh,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hn_def,
        Finset.card_pair hvw_ne.symm]
    · left
      have hneigh : G.neighborFinset v = Finset.univ.erase v := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        rw [hG, deleteEdges_adj, top_adj]
        exact ⟨fun h ↦ h.1.symm, fun hzv ↦ ⟨hzv.symm, fun hmem ↦ hcov ⟨z, hmem⟩⟩⟩
      rw [← G.card_neighborFinset_eq_degree, hneigh, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, ← hn_def]

/-- Lower bound relating the Wiener index, total eccentricity, edge count, and order of a finite
connected simple graph. -/
theorem wienerIndex_ge_totalEccentricity_add_edges_sub_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.totalEccentricity : ℤ) + #G.edgeFinset - Fintype.card V ≤ G.wienerIndex := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.wienerIndex_eq_zero_of_subsingleton, G.totalEccentricity_eq_zero_of_subsingleton]
    obtain ⟨x⟩ := hG.nonempty
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ hsub.elim y x⟩
    have hedge : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset] at he
      exact he.ne (hsub.elim a b)
    omega
  · exact (wienerIndex_lower_bound_aux hG).1

/-- Decidability-free lower bound relating the Wiener index, total eccentricity, edge-set
cardinality `G.edgeSet.ncard`, and order of a finite connected simple graph. -/
theorem wienerIndex_ge_totalEccentricity_add_ncard_edgeSet_sub_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.totalEccentricity : ℤ) + (G.edgeSet.ncard : ℤ) - Fintype.card V ≤ G.wienerIndex := by
  classical
  have hm : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hm]
  exact wienerIndex_ge_totalEccentricity_add_edges_sub_card hG

/-- Equality holds in the lower bound for a nontrivial finite connected simple graph if and only
if the graph is obtained from the complete graph on its vertex set by deleting a matching. -/
theorem wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.wienerIndex : ℤ) = (G.totalEccentricity : ℤ) + #G.edgeFinset - Fintype.card V ↔
      ∃ M : Set (Sym2 V),
        (⊤ : SimpleGraph V).IsMatchingSet M ∧ G = (⊤ : SimpleGraph V).deleteEdges M :=
  (wienerIndex_lower_bound_aux hG).2.trans
    (forall_degree_eq_card_sub_one_or_two_iff_exists_matching G)

/-- Decidability-free equality characterization for the lower bound on a nontrivial finite
connected simple graph using `G.edgeSet.ncard`. -/
theorem wienerIndex_eq_totalEccentricity_add_ncard_edgeSet_sub_card_iff {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.wienerIndex : ℤ) = (G.totalEccentricity : ℤ) + (G.edgeSet.ncard : ℤ) - Fintype.card V ↔
      ∃ M : Set (Sym2 V),
        (⊤ : SimpleGraph V).IsMatchingSet M ∧ G = (⊤ : SimpleGraph V).deleteEdges M := by
  classical
  have hm : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hm]
  exact wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff hG

/-- Counterexample on the single-vertex complete graph showing that nontriviality (`2 ≤ |V|`) is
required in the equality characterization of the Wiener–eccentricity lower bound. -/
theorem not_wienerIndex_eq_of_subsingleton_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (∃ M : Set (Sym2 (Fin 1)),
        (⊤ : SimpleGraph (Fin 1)).IsMatchingSet M ∧
        (⊤ : SimpleGraph (Fin 1)) = (⊤ : SimpleGraph (Fin 1)).deleteEdges M) ∧
      ¬ (((⊤ : SimpleGraph (Fin 1)).wienerIndex : ℤ) =
        ((⊤ : SimpleGraph (Fin 1)).totalEccentricity : ℤ) +
          #(⊤ : SimpleGraph (Fin 1)).edgeFinset - Fintype.card (Fin 1)) := by
  refine ⟨connected_top, ⟨∅, (⊤ : SimpleGraph (Fin 1)).isMatchingSet_empty, by simp⟩, ?_⟩
  rw [(⊤ : SimpleGraph (Fin 1)).wienerIndex_eq_zero_of_subsingleton,
    (⊤ : SimpleGraph (Fin 1)).totalEccentricity_eq_zero_of_subsingleton, Fintype.card_fin]
  have hedge : #(⊤ : SimpleGraph (Fin 1)).edgeFinset = 0 := by decide
  rw [hedge]
  omega

end LowerBoundSizeOrder

/-! ### 2. Comparison Between Wiener Index and Total Eccentricity for `|V| ≥ 4` -/

section WienerVsTotalEccentricity

private lemma wienerIndex_ge_totalEccentricity_of_four_le_card_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.totalEccentricity ≤ G.wienerIndex ∧
    (G.wienerIndex = G.totalEccentricity ↔
      Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g cycleGraph 4)) := by
  classical
  set n : ℕ := Fintype.card V with hn_def
  set m : ℕ := #G.edgeFinset with hm_def
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn_edges : n - 1 ≤ m := by
    have h1 := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      ← hn_def, ← hm_def] at h1
    omega
  have hthm1 : (G.totalEccentricity : ℤ) + m - n ≤ G.wienerIndex := by
    simpa [← hn_def, ← hm_def] using wienerIndex_ge_totalEccentricity_add_edges_sub_card hG
  by_cases hm_ge : n + 1 ≤ m
  · refine ⟨by omega, ⟨fun heq ↦ by omega, fun h ↦ ?_⟩⟩
    rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin, ← hn_def] at hc
      have he := e.card_edgeFinset_eq
      rw [← hm_def] at he
      have hp4 : #(pathGraph 4).edgeFinset = 3 := by decide
      omega
    · have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin, ← hn_def] at hc
      have he := e.card_edgeFinset_eq
      rw [← hm_def] at he
      have hc4 : #(cycleGraph 4).edgeFinset = 4 := by decide
      omega
  · by_cases hm_eq : m = n
    · refine ⟨by omega, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
      · have heq' : (G.wienerIndex : ℤ) = (G.totalEccentricity : ℤ) + #G.edgeFinset -
            Fintype.card V := by
          rw [← hn_def, ← hm_def]; omega
        obtain ⟨M, hM, hGdel⟩ :=
          (wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff hG).mp heq'
        have hdeg_ge : ∀ v : V, n - 2 ≤ G.degree v := by
          intro v
          rcases (forall_degree_eq_card_sub_one_or_two_iff_exists_matching G).mpr
            ⟨M, hM, hGdel⟩ v with h1 | h2
          · omega
          · omega
        have hhand : ∑ v : V, G.degree v = 2 * m := G.sum_degrees_eq_twice_card_edges
        have hsum_ge : n * (n - 2) ≤ 2 * m := by
          calc n * (n - 2) = ∑ _v : V, (n - 2) := by
                rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul]
            _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg_ge v
            _ = 2 * m := hhand
        have hn4 : n = 4 := by zify [hn2] at hsum_ge hm_eq ⊢; nlinarith
        have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by have := hdeg_ge v; omega
        have hreg : G.IsRegularOfDegree 2 := by
          intro v
          by_contra hne
          have hgt : 2 < G.degree v := by have := hdeg2 v; omega
          have hstrict := Finset.sum_lt_sum (fun w _ ↦ hdeg2 w) ⟨v, Finset.mem_univ v, hgt⟩
          rw [Finset.sum_const, Finset.card_univ, ← hn_def, smul_eq_mul, hhand] at hstrict
          omega
        obtain ⟨_, hcyc⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG hreg
        rw [← hn_def, hn4] at hcyc
        exact Or.inr hcyc
      · rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
        · have he := e.card_edgeFinset_eq
          rw [← hm_def] at he
          have hc := Fintype.card_congr e.toEquiv
          rw [Fintype.card_fin, ← hn_def] at hc
          have hp4 : #(pathGraph 4).edgeFinset = 3 := by decide
          omega
        · rw [e.wienerIndex_eq, e.totalEccentricity_eq, totalEccentricity_cycleGraph]
          have h2w4 : 2 * (cycleGraph 4).wienerIndex = 16 := by
            rw [(cycleGraph 4).two_mul_wienerIndex]
            simp_rw [transmission_def, dist_cycleGraph, cycleDist_def]
            decide
          omega
    · have hm_tree : m + 1 = n := by omega
      have htree : G.IsTree := by
        rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← edgeFinset_card, ← hn_def, ← hm_def]
        exact ⟨hG, hm_tree⟩
      by_cases hex1 : ∃ r : V, G.eccent r = 1
      · obtain ⟨r, hr⟩ := hex1
        have huniv : G.IsUniversal r := (G.eccent_eq_one_iff r).mp hr
        have hGstar : G = starGraph r := by
          ext u v
          rw [starGraph_adj]
          refine ⟨fun huv ↦ ⟨huv.ne, ?_⟩, fun ⟨huv, hor⟩ ↦ ?_⟩
          · by_contra! hne
            have hru : G.Adj r u := huniv hne.1.symm
            have hrv : G.Adj r v := huniv hne.2.symm
            have hbr : G.IsBridge s(u, v) :=
              isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic huv
            rw [isBridge_iff_forall_walk_mem_edges] at hbr
            have hmem := hbr (.cons hru.symm (.cons hrv .nil))
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false, Sym2.eq_iff] at hmem
            rcases hmem with (⟨_, hvr⟩ | ⟨hur, _⟩) | (⟨hur, _⟩ | ⟨_, hvr⟩)
            · exact hne.2 hvr
            · exact hne.1 hur
            · exact hne.1 hur
            · exact hne.2 hvr
          · rcases hor with rfl | rfl
            · exact huniv huv
            · exact (huniv huv.symm).symm
        have hecc_star : G.totalEccentricity = 2 * n - 1 := by
          rw [hGstar, totalEccentricity_def]
          have hecc_v : ∀ v : V, ((starGraph r).eccent v).toNat = if v = r then 1 else 2 := by
            intro v
            split_ifs with hvr
            · subst hvr; rw [isUniversal_starGraph_self.eccent_eq_one, ENat.toNat_one]
            · apply le_antisymm
              · have hle : (starGraph r).eccent v ≤ 2 := by
                  rw [eccent_le_iff]
                  intro w
                  rcases eq_or_ne v w with rfl | hvw
                  · simp
                  · rcases eq_or_ne w r with rfl | hwr
                    · exact (edist_eq_one_iff_adj.mpr
                        (starGraph_center_adj' (Ne.symm hvr))).le.trans one_le_two
                    · calc (starGraph r).edist v w
                          ≤ (starGraph r).edist v r + (starGraph r).edist r w :=
                            (starGraph r).edist_triangle
                        _ = 1 + 1 := by
                          rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hvr)),
                            edist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hwr))]
                        _ = 2 := rfl
                exact ENat.toNat_le_toNat hle (by decide)
              · obtain ⟨a, har⟩ := exists_ne r
                obtain ⟨b, hba, hbr⟩ : ∃ b : V, b ≠ a ∧ b ≠ r := by
                  have hlt : ({r, a} : Finset V).card < (Finset.univ : Finset V).card := by
                    rw [Finset.card_pair har.symm, Finset.card_univ]; omega
                  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
                  exact ⟨b, hb.2, hb.1⟩
                obtain ⟨w, hwr, hvw⟩ : ∃ w : V, w ≠ r ∧ w ≠ v := by
                  by_cases hvu : v = a
                  · exact ⟨b, hbr, by rwa [hvu]⟩
                  · exact ⟨a, har, Ne.symm hvu⟩
                have hd : (starGraph r).dist v w = 2 := by
                  have hed : (starGraph r).edist v w = 2 := by
                    rw [edist_eq_two_iff]
                    refine ⟨hvw.symm, ?_, ⟨r, ?_⟩⟩
                    · simp [starGraph_adj, hvr, hwr]
                    · simp [mem_commonNeighbors, starGraph_adj, hvr, hwr]
                  rw [SimpleGraph.dist, hed]; rfl
                rw [← hd]
                exact (connected_starGraph r).dist_le_toNat_eccent v w
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hecc_v r]
          simp only [↓reduceIte]
          have hecc_other :
              ∀ v ∈ Finset.univ.erase r, ((starGraph r).eccent v).toNat = 2 := by
            intro v hv
            rw [hecc_v v]
            simp [(Finset.mem_erase.mp hv).1]
          rw [Finset.sum_congr rfl hecc_other, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ← hn_def,
            smul_eq_mul]
          omega
        have hW_star : G.wienerIndex = (n - 1) ^ 2 := by
          have h2W : 2 * G.wienerIndex = 2 * (n - 1) ^ 2 := by
            rw [G.two_mul_wienerIndex,
              ← Finset.add_sum_erase Finset.univ (fun v ↦ G.transmission v) (Finset.mem_univ r)]
            have htr_r : G.transmission r = n - 1 := by
              rw [transmission_def,
                ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist r v) (Finset.mem_univ r),
                SimpleGraph.dist_self, zero_add]
              have h1 : ∀ v ∈ Finset.univ.erase r, G.dist r v = 1 := fun v hv ↦
                dist_eq_one_iff_adj.mpr (huniv (Finset.mem_erase.mp hv).1.symm)
              rw [Finset.sum_congr rfl h1, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ← hn_def,
                smul_eq_mul, mul_one]
            have htr_other : ∀ v ∈ Finset.univ.erase r, G.transmission v = 2 * n - 3 := by
              intro v hv
              have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
              rw [transmission_def,
                ← Finset.add_sum_erase Finset.univ (fun w ↦ G.dist v w) (Finset.mem_univ v),
                SimpleGraph.dist_self, zero_add,
                ← Finset.add_sum_erase (Finset.univ.erase v) (fun w ↦ G.dist v w)
                  (Finset.mem_erase.mpr ⟨hvr.symm, Finset.mem_univ r⟩)]
              have hvr_dist : G.dist v r = 1 := dist_eq_one_iff_adj.mpr (huniv hvr.symm).symm
              have h2_other : ∀ w ∈ (Finset.univ.erase v).erase r, G.dist v w = 2 := by
                intro w hw
                have hwr : w ≠ r := (Finset.mem_erase.mp hw).1
                have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                have hnot : ¬ G.Adj v w := by
                  rw [hGstar, starGraph_adj]; tauto
                have hed : G.edist v w = 2 := by
                  rw [edist_eq_two_iff]
                  exact ⟨hwv.symm, hnot, ⟨r, by simp [mem_commonNeighbors,
                    (huniv hvr.symm).symm, (huniv hwr.symm).symm]⟩⟩
                rw [SimpleGraph.dist, hed]; rfl
              rw [hvr_dist, Finset.sum_congr rfl h2_other, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvr.symm, Finset.mem_univ r⟩),
                Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, ← hn_def,
                smul_eq_mul]
              omega
            rw [htr_r, Finset.sum_congr rfl htr_other, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ← hn_def,
              smul_eq_mul]
            have hn3 : 3 ≤ 2 * n := by omega
            zify [hn1, hn3]
            ring
          exact Nat.mul_left_cancel zero_lt_two h2W
        have hstrict : G.totalEccentricity < G.wienerIndex := by
          have hn2n : 1 ≤ 2 * n := by omega
          zify [hn1, hn2n] at hecc_star hW_star ⊢
          nlinarith
        refine ⟨le_of_lt hstrict, ⟨fun heq ↦ by omega, fun h ↦ ?_⟩⟩
        rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
        · have heq' : G.totalEccentricity = G.wienerIndex := by
            rw [e.wienerIndex_eq, e.totalEccentricity_eq, totalEccentricity_pathGraph]
            have hw4 : (pathGraph 4).wienerIndex = 10 := wienerIndex_pathGraph_four_witness.2.1
            have he4 : ∑ i : Fin 4, max i.val (4 - 1 - i.val) = 10 := by decide
            omega
          omega
        · have he := e.card_edgeFinset_eq
          rw [← hm_def] at he
          have hc := Fintype.card_congr e.toEquiv
          rw [Fintype.card_fin, ← hn_def] at hc
          have hc4 : #(cycleGraph 4).edgeFinset = 4 := by decide
          omega
      · have hecc_ge2 : ∀ v : V, 2 ≤ (G.eccent v).toNat := by
          intro v
          have hne1 : G.eccent v ≠ 1 := fun h1 ↦ hex1 ⟨v, h1⟩
          have hne0 : G.eccent v ≠ 0 := G.eccent_ne_zero v
          have hcoe : (((G.eccent v).toNat : ℕ) : ℕ∞) = G.eccent v := hG.coe_toNat_eccent v
          have h0 : (G.eccent v).toNat ≠ 0 := fun h ↦ hne0 (by rw [← hcoe, h]; rfl)
          have h1 : (G.eccent v).toNat ≠ 1 := fun h ↦ hne1 (by rw [← hcoe, h]; rfl)
          omega
        have htr_bound : ∀ v : V,
            2 * (n - 1) + ((G.eccent v).toNat ^ 2 - (G.eccent v).toNat) ≤
              2 * G.transmission v := by
          intro v
          set e : ℕ := (G.eccent v).toNat
          obtain ⟨u, hu⟩ := hG.exists_dist_eq_toNat_eccent v
          obtain ⟨p, hp⟩ := (hG v u).exists_walk_length_eq_dist
          have hdist_i : ∀ i : Fin (e + 1), G.dist v (p.getVert i.val) = i.val := by
            intro i
            have hle : i.val ≤ p.length := by omega
            have h1 : G.dist v (p.getVert i.val) ≤ (p.take i.val).length :=
              dist_le (p.take i.val)
            have h2 : G.dist (p.getVert i.val) u ≤ (p.drop i.val).length :=
              dist_le (p.drop i.val)
            have htri : G.dist v u ≤ G.dist v (p.getVert i.val) + G.dist (p.getVert i.val) u :=
              hG.dist_triangle
            rw [Walk.take_length, Nat.min_eq_left hle] at h1
            rw [Walk.drop_length] at h2
            omega
          have hinj : Function.Injective fun i : Fin (e + 1) ↦ p.getVert i.val := by
            intro i j hij
            dsimp only at hij
            have h1 := hdist_i i
            have h2 := hdist_i j
            rw [hij] at h1
            exact Fin.ext (by omega)
          let P : Finset V := Finset.univ.image fun i : Fin (e + 1) ↦ p.getVert i.val
          have hP_card : #P = e + 1 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          have hsum_P : 2 * ∑ w ∈ P, G.dist v w = e * (e + 1) := by
            rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
            simp_rw [hdist_i]
            have hsum_fin : ∀ k : ℕ, 2 * ∑ i : Fin (k + 1), (i : ℕ) = k * (k + 1) := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [mul_add, ih]
                ring
            exact hsum_fin e
          have hrest_ge1 : ∀ w ∈ Finset.univ \ P, 1 ≤ G.dist v w := by
            intro w hw
            have hwv : w ≠ v := by
              intro hwv
              have hvP : w ∈ P := Finset.mem_image.mpr
                ⟨⟨0, Nat.zero_lt_succ e⟩, Finset.mem_univ _, (Walk.getVert_zero p).trans hwv.symm⟩
              exact (Finset.mem_sdiff.mp hw).2 hvP
            exact hG.pos_dist_of_ne hwv.symm
          have hsum_rest : #(Finset.univ \ P) ≤ ∑ w ∈ Finset.univ \ P, G.dist v w := by
            calc #(Finset.univ \ P) = ∑ _w ∈ Finset.univ \ P, 1 := by simp
              _ ≤ ∑ w ∈ Finset.univ \ P, G.dist v w := Finset.sum_le_sum hrest_ge1
          have hcard_rest : #(Finset.univ \ P) = n - (e + 1) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, ← hn_def,
              hP_card]
          have htr_split : G.transmission v =
              ∑ w ∈ P, G.dist v w + ∑ w ∈ Finset.univ \ P, G.dist v w := by
            rw [transmission_def, ← Finset.sum_sdiff (Finset.subset_univ P), add_comm]
          have he_le_n : e + 1 ≤ n := by
            calc e + 1 = #P := hP_card.symm
              _ ≤ #(Finset.univ : Finset V) := Finset.card_le_univ P
              _ = n := by rw [Finset.card_univ, ← hn_def]
          have he_sq : e ≤ e ^ 2 := by nlinarith
          zify [hn1, he_le_n, he_sq] at hsum_P hsum_rest hcard_rest htr_split ⊢
          nlinarith
        have hquad : ∀ v : V, 4 * (G.eccent v).toNat ≤
            2 * (n - 1) + ((G.eccent v).toNat ^ 2 - (G.eccent v).toNat) := by
          intro v
          set e : ℕ := (G.eccent v).toNat
          have he2 := hecc_ge2 v
          have he_le : e ≤ e ^ 2 := by nlinarith
          zify [hn1, he_le]
          have hsq : 0 ≤ ((e : ℤ) - 2) * ((e : ℤ) - 3) := by
            rcases eq_or_ne e 2 with heq2 | hne2
            · rw [heq2]; norm_num
            · have : (3 : ℤ) ≤ e := by omega
              nlinarith
          nlinarith
        have h2W : 2 * G.wienerIndex = ∑ v : V, G.transmission v := G.two_mul_wienerIndex
        have hsum_ge : 2 * G.totalEccentricity ≤ ∑ v : V, G.transmission v := by
          calc 2 * G.totalEccentricity = ∑ v : V, 2 * (G.eccent v).toNat := by
                rw [totalEccentricity_def, Finset.mul_sum]
            _ ≤ ∑ v : V, G.transmission v := Finset.sum_le_sum fun v _ ↦ by
                have h1 := htr_bound v; have h2 := hquad v; omega
        refine ⟨by omega, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
        · have hquad_eq : ∀ v : V,
              2 * (n - 1) + ((G.eccent v).toNat ^ 2 - (G.eccent v).toNat) =
                4 * (G.eccent v).toNat := by
            intro v
            by_contra hne
            have hlt : 4 * (G.eccent v).toNat <
                2 * (n - 1) + ((G.eccent v).toNat ^ 2 - (G.eccent v).toNat) := by
              have := hquad v; omega
            have hstrict : 2 * (G.eccent v).toNat < G.transmission v := by
              have := htr_bound v; omega
            have hsum_strict := Finset.sum_lt_sum
              (f := fun w ↦ 2 * (G.eccent w).toNat) (g := fun w ↦ G.transmission w)
              (fun w _ ↦ by have h1 := htr_bound w; have h2 := hquad w; omega)
              ⟨v, Finset.mem_univ v, hstrict⟩
            rw [← Finset.mul_sum, ← totalEccentricity_def] at hsum_strict
            omega
          obtain ⟨v₀⟩ := hG.nonempty
          have hq0 := hquad_eq v₀
          set e₀ : ℕ := (G.eccent v₀).toNat
          have he₀2 := hecc_ge2 v₀
          have he₀_le : e₀ ≤ e₀ ^ 2 := by nlinarith
          have hn4 : n = 4 := by
            zify [hn1, he₀_le] at hq0 ⊢
            have hsq : 0 ≤ ((e₀ : ℤ) - 2) * ((e₀ : ℤ) - 3) := by
              rcases eq_or_ne e₀ 2 with heq2 | hne2
              · rw [heq2]; norm_num
              · have : (3 : ℤ) ≤ e₀ := by omega
                nlinarith
            nlinarith
          have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := by
            intro v
            by_contra hgt
            have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
            have hdeg_eq : G.degree v = Fintype.card V - 1 := by omega
            have huniv : G.IsUniversal v := G.degree_eq_card_sub_one_iff_isUniversal.mp hdeg_eq
            exact hex1 ⟨v, huniv.eccent_eq_one⟩
          have hiso := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg_le2
          rw [← hn_def, hn4] at hiso
          exact Or.inl hiso
        · rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
          · rw [e.wienerIndex_eq, e.totalEccentricity_eq, totalEccentricity_pathGraph]
            have hw4 : (pathGraph 4).wienerIndex = 10 := wienerIndex_pathGraph_four_witness.2.1
            have he4 : ∑ i : Fin 4, max i.val (4 - 1 - i.val) = 10 := by decide
            omega
          · have he := e.card_edgeFinset_eq
            rw [← hm_def] at he
            have hc := Fintype.card_congr e.toEquiv
            rw [Fintype.card_fin, ← hn_def] at hc
            have hc4 : #(cycleGraph 4).edgeFinset = 4 := by decide
            omega

/-- For every finite connected simple graph of order at least `4`, its total eccentricity is at
most its Wiener index. -/
theorem totalEccentricity_le_wienerIndex_of_four_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.totalEccentricity ≤ G.wienerIndex :=
  (wienerIndex_ge_totalEccentricity_of_four_le_card_aux hG hn).1

/-- For a finite connected simple graph of order at least `4`, equality between Wiener index and
total eccentricity holds if and only if the graph is isomorphic to `P₄` or `C₄`. -/
theorem wienerIndex_eq_totalEccentricity_iff_of_four_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.wienerIndex = G.totalEccentricity ↔
      Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g cycleGraph 4) :=
  (wienerIndex_ge_totalEccentricity_of_four_le_card_aux hG hn).2

/-- For every finite connected simple graph of order at least `5`, its total eccentricity is
strictly less than its Wiener index. -/
theorem totalEccentricity_lt_wienerIndex_of_five_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 5 ≤ Fintype.card V) :
    G.totalEccentricity < G.wienerIndex := by
  have hle := totalEccentricity_le_wienerIndex_of_four_le_card hG (by omega)
  have hne : G.wienerIndex ≠ G.totalEccentricity := by
    intro heq
    rcases (wienerIndex_eq_totalEccentricity_iff_of_four_le_card hG (by omega)).mp heq with
      ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin] at hc
      omega
    · have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin] at hc
      omega
  omega

end WienerVsTotalEccentricity

end Papers.arxiv_2103_02307
