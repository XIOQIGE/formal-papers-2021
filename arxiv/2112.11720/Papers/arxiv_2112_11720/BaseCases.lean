module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2112_11720.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Base Cases for the Subcubic $C_4$-Free Independent Domination Weight Bound

Proves the base cases $14 i(G) \le w(G)$ required to establish that any minimal counterexample
to the subcubic $C_4$-free weight bound has at least five vertices and contains a vertex of
degree `3`:
1. Every finite subcubic $C_4$-free graph on at most `4` vertices satisfies $14 i(G) \le w(G)$
   (`fourteen_mul_indepDominationNumber_le_of_card_le_four`). Note that $C_4$-freeness is sharp
   here, since $14 i(C_4) = 28 > 24 = w(C_4)$.
2. Every finite connected graph with maximum degree at most `2` on at least `5` vertices
   (covering all paths $P_n$ and cycles $C_n$ for $n \ge 5$) satisfies $14 i(G) \le w(G)$
   (`fourteen_mul_indepDominationNumber_le_of_connected_degree_le_two`).

All declarations use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_of_card_le_four`
- `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_of_connected_degree_le_two`

## Source correspondence

Corresponds to `main.tex`:
- Section 2, lines 277–278: verification of $14 i(G) \le w(G)$ on all
  subcubic $C_4$-free graphs with $|V(G)| \le 4$ and all paths and cycles with $|V(G)| \ge 5$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

section BaseCases

variable {V : Type*}

private lemma degree_pos_of_adj {G : SimpleGraph V} [G.LocallyFinite] {v u : V}
    (hadj : G.Adj v u) : 0 < G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

private lemma degree_ge_three_of_adj {G : SimpleGraph V} [G.LocallyFinite] {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) : 3 ≤ G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr ‹_›
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact hcard ▸ Finset.card_le_card hsub

private lemma exists_two_adj_of_degree_eq_two {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    (hd : G.degree v = 2) : ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
  exact ⟨a, b, hab, (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb⟩

private lemma card_closedNeighborFinset_eq_degree_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    (G.closedNeighborFinset v).card = G.degree v + 1 := by
  rw [G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (by simp),
    G.card_neighborFinset_eq_degree]

private lemma indepDominationNumber_le_one_of_degree_add_one_eq_card [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {v : V} (hd : G.degree v + 1 = Fintype.card V) :
    G.indepDominationNumber ≤ 1 := by
  classical
  have huniv : G.closedNeighborFinset v = Finset.univ :=
    Finset.eq_univ_of_card _ ((card_closedNeighborFinset_eq_degree_add_one G v).trans hd)
  have hids : G.IsIndepDominatingSet (({v} : Finset V) : Set V) := by
    refine ⟨by simp [IsIndepSet], fun u hu ↦ ?_⟩
    have hu' : u ∈ G.closedNeighborFinset v := huniv ▸ Finset.mem_univ u
    rcases (G.mem_closedNeighborFinset v u).mp hu' with rfl | hadj
    · exact absurd (by simp) hu
    · exact ⟨v, by simp, hadj.symm⟩
  exact (G.indepDominationNumber_le_of_isIndepDominatingSet hids).trans_eq
    (Finset.card_singleton v)

private lemma not_forall_degree_eq_two_of_card_eq_four_of_isC4Free [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hfree : IsC4Free G) (hcard : Fintype.card V = 4)
    (hdeg2 : ∀ v : V, G.degree v = 2) : False := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨a, b, hab, hua, hub⟩ := exists_two_adj_of_degree_eq_two (hdeg2 u)
  have huab_card : ({u, a, b} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hua.ne, hub.ne]), Finset.card_pair hab]
  have hex_v : ∃ v : V, v ∉ ({u, a, b} : Finset V) := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ ({u, a, b} : Finset V).card :=
      Finset.card_le_card fun x _ ↦ hall x
    omega
  obtain ⟨v, hv_not⟩ := hex_v
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
  obtain ⟨hvu, hva_ne, hvb_ne⟩ := hv_not
  have huniv : ({u, v, a, b} : Finset V) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hvu, hua.ne, hub.ne]),
      Finset.card_insert_of_notMem (by simp [hva_ne, hvb_ne]), Finset.card_pair hab, hcard]
  have hnot_uv : ¬ G.Adj v u := by
    intro hvu_adj
    have h3 : 3 ≤ G.degree u :=
      degree_ge_three_of_adj hab (Ne.symm hva_ne) (Ne.symm hvb_ne) hua hub hvu_adj.symm
    have := hdeg2 u
    omega
  obtain ⟨x, y, hxy, hvx, hvy⟩ := exists_two_adj_of_degree_eq_two (hdeg2 v)
  have hx_mem : x = a ∨ x = b := by
    have hx4 : x ∈ ({u, v, a, b} : Finset V) := huniv.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · exact absurd hvx hnot_uv
    · exact absurd hvx (G.loopless.irrefl _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy_mem : y = a ∨ y = b := by
    have hy4 : y ∈ ({u, v, a, b} : Finset V) := huniv.symm ▸ Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy4
    rcases hy4 with rfl | rfl | rfl | rfl
    · exact absurd hvy hnot_uv
    · exact absurd hvy (G.loopless.irrefl _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hvab : G.Adj v a ∧ G.Adj v b := by
    rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨hvx, hvy⟩
    · exact ⟨hvy, hvx⟩
    · exact absurd rfl hxy
  exact not_two_common_neighbors_of_isC4Free hfree (Ne.symm hvu) hab hua hvab.1 hub hvab.2

private lemma degree_lt_card_of_locallyFinite [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) : G.degree v < Fintype.card V := by
  classical convert G.degree_lt_card_verts v

private lemma even_sum_degrees [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    Even (∑ v : V, G.degree v) := by
  classical
  have heq : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ by convert rfl
  exact heq ▸ even_two_mul _

/-- Every finite subcubic $C_4$-free graph on at most `4` vertices satisfies
$14 i(G) \le w(G)$. -/
theorem fourteen_mul_indepDominationNumber_le_of_card_le_four [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hsub : IsSubcubic G) (hfree : IsC4Free G)
    (hcard : Fintype.card V ≤ 4) :
    14 * G.indepDominationNumber ≤ graphWeight G := by
  classical
  have hsub_deg : ∀ v : V, G.degree v ≤ 3 := (isSubcubic_def G).mp hsub
  obtain ⟨S, hSids, hScard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  have hScard_le : S.card ≤ Fintype.card V := S.card_le_univ
  have hdeg_mem_S : ∀ s ∈ S, G.degree s ≤ Fintype.card V - S.card := by
    intro s hs
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_compl]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [Finset.mem_compl]
    intro huS
    exact hSids.isIndepSet (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr huS)
      ((G.mem_neighborFinset s u).mp hu).ne ((G.mem_neighborFinset s u).mp hu)
  have hminw : ∀ v : V, 5 ≤ vertexWeight G v := fun v ↦ by
    have hdv := hsub_deg v
    rcases (by omega : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3) with
      h | h | h | h <;> simp [h]
  have hcard_split : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcard_split with hs0 | hs1 | hs2 | hs3 | hs4
  · omega
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hn_cases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ 3 ≤ Fintype.card V := by omega
    rcases hn_cases with hn1 | hn2 | hn3
    · have hdv0 : G.degree v = 0 := by have := hdeg_mem_S v hv; omega
      have hw14 : 14 ≤ graphWeight G := by
        rw [graphWeight_def]
        calc 14 = vertexWeight G v := (vertexWeight_of_degree_zero hdv0).symm
          _ ≤ ∑ u : V, vertexWeight G u :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      omega
    · have hw9 : ∀ u : V, 9 ≤ vertexWeight G u := fun u ↦ by
        have hdu : G.degree u ≤ 1 := by have := degree_lt_card_of_locallyFinite G u; omega
        rcases (by omega : G.degree u = 0 ∨ G.degree u = 1) with h | h <;> simp [h]
      have hw18 : 18 ≤ graphWeight G := by
        rw [graphWeight_def]
        calc 18 = ∑ _u : V, 9 := by simp [Finset.sum_const, hn2]
          _ ≤ ∑ u : V, vertexWeight G u := Finset.sum_le_sum fun u _ ↦ hw9 u
      omega
    · have hw15 : 5 * Fintype.card V ≤ graphWeight G := by
        rw [graphWeight_def]
        calc 5 * Fintype.card V = ∑ _u : V, 5 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ u : V, vertexWeight G u := Finset.sum_le_sum fun u _ ↦ hminw u
      omega
  · -- Case `S.card = 2`, so `G.indepDominationNumber = 2` and `2 ≤ Fintype.card V ≤ 4`.
    have hn_cases : Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
    rcases hn_cases with hn2 | hn3 | hn4
    · have hunivS : S = Finset.univ := Finset.eq_univ_of_card S (hs2.trans hn2.symm)
      have hall0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
        have := hdeg_mem_S u (hunivS.symm ▸ Finset.mem_univ u); omega
      have hw28 : 28 ≤ graphWeight G := by
        rw [graphWeight_def]
        calc 28 = ∑ _u : V, 14 := by simp [Finset.sum_const, hn2]
          _ ≤ ∑ u : V, vertexWeight G u := Finset.sum_le_sum fun u _ ↦ by
            rw [vertexWeight_of_degree_zero (hall0 u)]
      omega
    · have hdeg_le1 : ∀ u : V, G.degree u ≤ 1 := by
        intro u
        have hlt := degree_lt_card_of_locallyFinite G u
        by_contra hgt1
        have hdu2 : G.degree u = 2 := by omega
        have hi1 :=
          indepDominationNumber_le_one_of_degree_add_one_eq_card (G := G) (v := u) (by omega)
        omega
      obtain ⟨m, hsum_deg⟩ := even_sum_degrees G
      have hsum_le3 : ∑ u : V, G.degree u ≤ 3 := by
        calc ∑ u : V, G.degree u ≤ ∑ _u : V, 1 := Finset.sum_le_sum fun u _ ↦ hdeg_le1 u
          _ = 3 := by simp [Finset.sum_const, hn3]
      have hstep14 : ∀ d ≤ 1, 14 ≤ vertexWeightOfDegree d + 5 * d := fun d hd ↦ by
        interval_cases d <;> simp
      have hsum_w : ∑ _u : V, 14 ≤ ∑ u : V, (vertexWeight G u + 5 * G.degree u) :=
        Finset.sum_le_sum fun u _ ↦ by
          rw [vertexWeight_def]
          exact hstep14 (G.degree u) (hdeg_le1 u)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hn3, ← graphWeight_def] at hsum_w
      omega
    · have hdeg_le2 : ∀ u : V, G.degree u ≤ 2 := by
        intro u
        have := hsub_deg u
        by_contra hgt2
        have hdu3 : G.degree u = 3 := by omega
        have hi1 :=
          indepDominationNumber_le_one_of_degree_add_one_eq_card (G := G) (v := u) (by omega)
        omega
      have hsum_deg_lt8 : ∑ v : V, G.degree v < 8 := by
        by_contra hge8
        have hall2 : ∀ v : V, G.degree v = 2 := by
          by_contra hnot_all2
          push Not at hnot_all2
          obtain ⟨v₀, hv₀⟩ := hnot_all2
          have hlt : ∑ v : V, G.degree v < ∑ _v : V, 2 :=
            Finset.sum_lt_sum (fun v _ ↦ hdeg_le2 v)
              ⟨v₀, Finset.mem_univ v₀, by have := hdeg_le2 v₀; omega⟩
          simp only [Finset.sum_const, Finset.card_univ, hn4, smul_eq_mul] at hlt
          omega
        exact not_forall_degree_eq_two_of_card_eq_four_of_isC4Free hfree hn4 hall2
      obtain ⟨m, hsum_even⟩ := even_sum_degrees G
      have hstep12 : ∀ d ≤ 2, 12 ≤ vertexWeightOfDegree d + 3 * d := fun d hd ↦ by
        interval_cases d <;> simp
      have hsum_w : ∑ _v : V, 12 ≤ ∑ v : V, (vertexWeight G v + 3 * G.degree v) :=
        Finset.sum_le_sum fun v _ ↦ by
          rw [vertexWeight_def]
          exact hstep12 (G.degree v) (hdeg_le2 v)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hn4, ← graphWeight_def] at hsum_w
      omega
  · -- Case `S.card = 3`, so `Fintype.card V` is `3` or `4`.
    rcases (by omega : Fintype.card V = 3 ∨ Fintype.card V = 4) with hn3 | hn4
    · have hunivS : S = Finset.univ := Finset.eq_univ_of_card S (hs3.trans hn3.symm)
      have hall0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
        have := hdeg_mem_S u (hunivS.symm ▸ Finset.mem_univ u); omega
      have hw42 : 42 ≤ graphWeight G := by
        rw [graphWeight_def]
        calc 42 = ∑ _u : V, 14 := by simp [Finset.sum_const, hn3]
          _ ≤ ∑ u : V, vertexWeight G u := Finset.sum_le_sum fun u _ ↦ by
            rw [vertexWeight_of_degree_zero (hall0 u)]
      omega
    · have hSc_card : Sᶜ.card = 1 := by rw [Finset.card_compl, hn4, hs3]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hSc_card
      have hz_not_S : z ∉ S := Finset.mem_compl.mp (hz_eq ▸ Finset.mem_singleton_self z)
      have hmem_S_of_ne : ∀ u : V, u ≠ z → u ∈ S := by
        intro u huz
        by_contra huS
        have huSc : u ∈ Sᶜ := Finset.mem_compl.mpr huS
        rw [hz_eq, Finset.mem_singleton] at huSc
        exact huz huSc
      have hNz_sub : G.neighborFinset z ⊆ S := fun u hu ↦
        hmem_S_of_ne u ((G.mem_neighborFinset z u).mp hu).ne'
      have hdz_le1 : G.degree z ≤ 1 := by
        by_contra hgt1
        let T : Finset V := insert z (S \ G.neighborFinset z)
        have hTids : G.IsIndepDominatingSet (T : Set V) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy hadjxy
            simp only [T, Finset.coe_insert, Finset.coe_sdiff, Set.mem_insert_iff,
              Set.mem_sdiff, Finset.mem_coe, mem_neighborFinset] at hx hy
            rcases hx with rfl | ⟨hxS, hxz⟩ <;> rcases hy with rfl | ⟨hyS, hyz⟩
            · exact hxy rfl
            · exact hyz hadjxy
            · exact hxz hadjxy.symm
            · exact hSids.isIndepSet hxS hyS hxy hadjxy
          · intro u hu
            simp only [T, Finset.coe_insert, Finset.coe_sdiff, Set.mem_insert_iff,
              Set.mem_sdiff, Finset.mem_coe, mem_neighborFinset, not_or, not_and,
              Classical.not_not] at hu
            have huS : u ∈ S := hmem_S_of_ne u hu.1
            exact ⟨z, by simp [T], (hu.2 huS).symm⟩
        have hTcard : T.card ≤ 2 := by
          have hz_not_sdiff : z ∉ S \ G.neighborFinset z := fun h ↦
            hz_not_S (Finset.sdiff_subset h)
          rw [Finset.card_insert_of_notMem hz_not_sdiff, Finset.card_sdiff_of_subset hNz_sub,
            G.card_neighborFinset_eq_degree, hs3]
          omega
        have := G.indepDominationNumber_le_of_isIndepDominatingSet hTids
        omega
      have hdeg_le1 : ∀ u : V, G.degree u ≤ 1 := by
        intro u
        by_cases huz : u = z
        · exact huz ▸ hdz_le1
        · have := hdeg_mem_S u (hmem_S_of_ne u huz); omega
      have hsum_S_le1 : ∑ s ∈ S, G.degree s ≤ 1 := by
        have hle_ind : ∀ s ∈ S, G.degree s ≤ if s ∈ G.neighborFinset z then 1 else 0 := by
          intro s hs
          rw [← G.card_neighborFinset_eq_degree]
          by_cases hsz : s ∈ G.neighborFinset z
          · simp only [hsz, ↓reduceIte]
            have := hdeg_mem_S s hs
            rw [G.card_neighborFinset_eq_degree]
            omega
          · simp only [hsz, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hwz : w = z := by
              by_contra hwz
              exact hSids.isIndepSet (Finset.mem_coe.mpr hs)
                (Finset.mem_coe.mpr (hmem_S_of_ne w hwz))
                ((G.mem_neighborFinset s w).mp hw).ne ((G.mem_neighborFinset s w).mp hw)
            rw [hwz] at hw
            exact hsz ((G.mem_neighborFinset z s).mpr ((G.mem_neighborFinset s z).mp hw).symm)
        calc ∑ s ∈ S, G.degree s
            ≤ ∑ s ∈ S, if s ∈ G.neighborFinset z then 1 else 0 := Finset.sum_le_sum hle_ind
          _ = (S.filter (· ∈ G.neighborFinset z)).card := by
              rw [Finset.sum_boole, Nat.cast_id]
          _ ≤ (G.neighborFinset z).card :=
              Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = G.degree z := G.card_neighborFinset_eq_degree (v := z)
          _ ≤ 1 := hdz_le1
      have hsum_le2 : ∑ u : V, G.degree u ≤ 2 := by
        have huniv_ins : (Finset.univ : Finset V) = insert z S := by
          ext u
          simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
          by_cases huz : u = z
          · exact Or.inl huz
          · exact Or.inr (hmem_S_of_ne u huz)
        rw [huniv_ins, Finset.sum_insert hz_not_S]
        omega
      have hstep14 : ∀ d ≤ 1, 14 ≤ vertexWeightOfDegree d + 5 * d := fun d hd ↦ by
        interval_cases d <;> simp
      have hsum_w : ∑ _u : V, 14 ≤ ∑ u : V, (vertexWeight G u + 5 * G.degree u) :=
        Finset.sum_le_sum fun u _ ↦ by
          rw [vertexWeight_def]
          exact hstep14 (G.degree u) (hdeg_le1 u)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hn4, ← graphWeight_def] at hsum_w
      omega
  · -- Case `S.card = 4`, so `Fintype.card V = 4` and every vertex has degree `0`.
    have hn4 : Fintype.card V = 4 := by omega
    have hunivS : S = Finset.univ := Finset.eq_univ_of_card S (hs4.trans hn4.symm)
    have hall0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
      have := hdeg_mem_S u (hunivS.symm ▸ Finset.mem_univ u); omega
    have hw56 : 56 ≤ graphWeight G := by
      rw [graphWeight_def]
      calc 56 = ∑ _u : V, 14 := by simp [Finset.sum_const, hn4]
        _ ≤ ∑ u : V, vertexWeight G u := Finset.sum_le_sum fun u _ ↦ by
          rw [vertexWeight_of_degree_zero (hall0 u)]
    omega

/-- Every finite connected graph with maximum degree at most `2` and at least `5` vertices
satisfies $14 i(G) \le w(G)$. -/
theorem fourteen_mul_indepDominationNumber_le_of_connected_degree_le_two [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    (hdeg2 : ∀ v : V, G.degree v ≤ 2) (hcard : 5 ≤ Fintype.card V) :
    14 * G.indepDominationNumber ≤ graphWeight G := by
  classical
  have hno0 : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    by_contra h0
    have hdv0 : G.degree v = 0 := by omega
    obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨w⟩ := hconn v u
    rcases w with _ | ⟨hadj, _⟩
    · exact huv rfl
    · have := degree_pos_of_adj hadj
      omega
  have hw_ge_6n : 6 * Fintype.card V ≤ graphWeight G := by
    rw [graphWeight_def]
    have hge6 : ∀ v : V, 6 ≤ vertexWeight G v := fun v ↦ by
      have h1 := hno0 v; have h2 := hdeg2 v
      rcases (by omega : G.degree v = 1 ∨ G.degree v = 2) with h | h <;> simp [h]
    calc 6 * Fintype.card V
        = ∑ _v : V, 6 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v : V, vertexWeight G v := Finset.sum_le_sum fun v _ ↦ hge6 v
  have hex_walk_bridge : ∀ (S : Finset V) {a b : V} (p : G.Walk a b),
      a ∉ S → b ∈ S → ∃ x ∉ S, ∃ z ∈ S, G.Adj x z := by
    intro S a b p ha hb
    induction p with
    | nil => exact absurd hb ha
    | @cons u v w huv _ ihp =>
      by_cases hv : v ∈ S
      · exact ⟨u, ha, v, hv, huv⟩
      · exact ihp hv hb
  let n := Fintype.card V
  have hn5 : 5 ≤ n := hcard
  have hham : ∃ f : Fin n ↪ V,
      ∀ i : Fin n, (h : i.val + 1 < n) → G.Adj (f i) (f ⟨i.val + 1, h⟩) := by
    suffices hstep : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∃ f : Fin k ↪ V, ∀ i : Fin k, (h : i.val + 1 < k) → G.Adj (f i) (f ⟨i.val + 1, h⟩) by
      exact hstep n (by omega) le_rfl
    intro k hk1 hkn
    induction k, hk1 using Nat.le_induction with
    | base =>
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      refine ⟨⟨fun _ ↦ v₀, fun a b _ ↦ Subsingleton.elim a b⟩, fun i hi ↦ by omega⟩
    | succ k hk ih =>
      obtain ⟨f, hadj⟩ := ih (by omega)
      let S : Finset V := Finset.univ.image f
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hex_out : ∃ u : V, u ∉ S := by
        by_contra hall
        push Not at hall
        have : Fintype.card V ≤ S.card := Finset.card_le_card fun x _ ↦ hall x
        omega
      obtain ⟨u₀, hu₀⟩ := hex_out
      obtain ⟨w⟩ := hconn u₀ (f ⟨0, by omega⟩)
      obtain ⟨x, hxS, z, hzS, hxz⟩ :=
        hex_walk_bridge S w hu₀ (Finset.mem_image_of_mem f (Finset.mem_univ _))
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hzS
      have hend : idx.val = 0 ∨ idx.val + 1 = k := by
        by_contra hmid
        push Not at hmid
        let prev : Fin k := ⟨idx.val - 1, by omega⟩
        let next : Fin k := ⟨idx.val + 1, by omega⟩
        have hprev_succ : (⟨prev.val + 1, by dsimp [prev]; omega⟩ : Fin k) = idx :=
          Fin.ext (by dsimp [prev]; omega)
        have hadj_prev : G.Adj (f idx) (f prev) := by
          have hp := hadj prev (by dsimp [prev]; omega)
          rw [hprev_succ] at hp
          exact hp.symm
        have hadj_next : G.Adj (f idx) (f next) := hadj idx (by omega)
        have hne_pn : f prev ≠ f next := fun h ↦ by
          have := congrArg Fin.val (f.injective h)
          dsimp [prev, next] at this
          omega
        have hne_xp : x ≠ f prev := fun h ↦
          hxS (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        have hne_xn : x ≠ f next := fun h ↦
          hxS (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        have := degree_ge_three_of_adj hne_xp hne_xn hne_pn hxz.symm hadj_prev hadj_next
        have := hdeg2 (f idx)
        omega
      rcases hend with h0 | hlast
      · let g : Fin (k + 1) → V := fun i ↦
          if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩
        have hginj : Function.Injective g := by
          intro i j hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (hi0.trans hj0.symm)
          · simp only [g, hi0, hj0, ↓reduceDIte] at hij
            exact absurd (hij ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hxS
          · simp only [g, hi0, hj0, ↓reduceDIte] at hij
            exact absurd (hij.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hxS
          · simp only [g, hi0, hj0, ↓reduceDIte] at hij
            have := Fin.mk.inj (f.injective hij)
            exact Fin.ext (by omega)
        refine ⟨⟨g, hginj⟩, fun i hi ↦ ?_⟩
        simp only [Function.Embedding.coeFn_mk]
        have hsucc_g : g ⟨i.val + 1, hi⟩ = f ⟨i.val, by omega⟩ := by simp [g]
        rw [hsucc_g]
        by_cases hi0 : i.val = 0
        · simp only [g, hi0, ↓reduceDIte]
          have hidx0 : (⟨0, by omega⟩ : Fin k) = idx := Fin.ext h0.symm
          rw [hidx0]
          exact hxz
        · simp only [g, hi0, ↓reduceDIte]
          have hp := hadj ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at hp
      · let g : Fin (k + 1) → V := fun i ↦
          if h : i.val < k then f ⟨i.val, h⟩ else x
        have hginj : Function.Injective g := by
          intro i j hij
          by_cases hik : i.val < k <;> by_cases hjk : j.val < k
          · simp only [g, hik, hjk, ↓reduceDIte] at hij
            exact Fin.ext (Fin.mk.inj (f.injective hij))
          · simp only [g, hik, hjk, ↓reduceDIte] at hij
            exact absurd (hij.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hxS
          · simp only [g, hik, hjk, ↓reduceDIte] at hij
            exact absurd (hij ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hxS
          · exact Fin.ext (by omega)
        refine ⟨⟨g, hginj⟩, fun i hi ↦ ?_⟩
        simp only [Function.Embedding.coeFn_mk]
        have hik : i.val < k := by omega
        have hgi : g i = f ⟨i.val, hik⟩ := by simp [g, hik]
        rw [hgi]
        by_cases hi1 : i.val + 1 < k
        · have hg1 : g ⟨i.val + 1, hi⟩ = f ⟨i.val + 1, hi1⟩ := by simp [g, hi1]
          rw [hg1]
          exact hadj ⟨i.val, hik⟩ hi1
        · have hg1 : g ⟨i.val + 1, hi⟩ = x := by simp [g, hi1]
          rw [hg1]
          have hidx_eq : (⟨i.val, hik⟩ : Fin k) = idx := Fin.ext (by dsimp; omega)
          rw [hidx_eq]
          exact hxz.symm
  obtain ⟨f, hadj⟩ := hham
  let idxSet : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ i.val % 3 = 1 ∨ (i.val + 1 = n ∧ i.val % 3 = 0)
  let S : Finset V := idxSet.image f
  have hSind : G.IsIndepSet (S : Set V) := by
    intro u hu v hv huv hadjuv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hij_ne : i.val ≠ j.val := fun h ↦ huv (congrArg f (Fin.ext h))
    have hnot0 : ∀ a ∈ idxSet, a.val ≠ 0 := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      omega
    have hdiff2 : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    have hno_jump : ∀ a b : Fin n, a.val ≠ 0 → a.val + 2 ≤ b.val → ¬ G.Adj (f a) (f b) := by
      intro a b ha0 hab hadjab
      let ap : Fin n := ⟨a.val - 1, by omega⟩
      let an : Fin n := ⟨a.val + 1, by omega⟩
      have hap_succ : (⟨ap.val + 1, by dsimp [ap]; omega⟩ : Fin n) = a :=
        Fin.ext (by dsimp [ap]; omega)
      have hadj_ap : G.Adj (f a) (f ap) := by
        have hp := hadj ap (by dsimp [ap]; omega)
        rw [hap_succ] at hp
        exact hp.symm
      have hadj_an : G.Adj (f a) (f an) := hadj a (by omega)
      have hne_pn : f ap ≠ f an := fun h ↦ by
        have := congrArg Fin.val (f.injective h); dsimp [ap, an] at this; omega
      have hne_bp : f b ≠ f ap := fun h ↦ by
        have := congrArg Fin.val (f.injective h); dsimp [ap] at this; omega
      have hne_bn : f b ≠ f an := fun h ↦ by
        have := congrArg Fin.val (f.injective h); dsimp [an] at this; omega
      have := degree_ge_three_of_adj hne_bp hne_bn hne_pn hadjab hadj_ap hadj_an
      have := hdeg2 (f a)
      omega
    rcases hdiff2 with h1 | h2
    · exact hno_jump i j (hnot0 i hi) h1 hadjuv
    · exact hno_jump j i (hnot0 j hj) h2 hadjuv.symm
  have hSdom : G.IsDominatingSet (S : Set V) := by
    intro u hu
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin n⟩
    obtain ⟨i, rfl⟩ := hf_bij.2 u
    have hi_not : i ∉ idxSet := fun h ↦ hu (Finset.mem_coe.mpr (Finset.mem_image_of_mem f h))
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi_not
    by_cases hmod0 : i.val % 3 = 0
    · have hlt : i.val + 1 < n := by omega
      let j : Fin n := ⟨i.val + 1, hlt⟩
      have hj : j ∈ idxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp [j]; omega)⟩
      exact ⟨f j, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hj), hadj i hlt⟩
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hj : j ∈ idxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp [j]; omega)⟩
      have hj_succ : (⟨j.val + 1, by dsimp [j]; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp [j]; omega)
      have hadj_ji : G.Adj (f j) (f i) := by
        have hp := hadj j (by dsimp [j]; omega)
        rwa [hj_succ] at hp
      exact ⟨f j, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hj), hadj_ji.symm⟩
  have hScard_le : 3 * S.card ≤ n + 2 := by
    have hScard : S.card = idxSet.card := Finset.card_image_of_injective _ f.injective
    rw [hScard]
    have hmap : idxSet.card ≤ (n + 2) / 3 := by
      calc idxSet.card
          = (idxSet.image fun i : Fin n ↦ i.val / 3).card := by
            refine (Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_).symm
            have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            have hab' : a.val / 3 = b.val / 3 := hab
            exact Fin.ext (by omega)
        _ ≤ (Finset.range ((n + 2) / 3)).card := by
            refine Finset.card_le_card fun m hm ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
            have hi' := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_range]
            omega
        _ = (n + 2) / 3 := Finset.card_range _
    omega
  have hi_le : G.indepDominationNumber ≤ S.card :=
    G.indepDominationNumber_le_of_isIndepDominatingSet ⟨hSind, hSdom⟩
  omega

end BaseCases

end Papers.arxiv_2112_11720
