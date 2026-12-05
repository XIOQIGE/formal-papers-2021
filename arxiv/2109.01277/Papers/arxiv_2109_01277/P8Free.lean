module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao and Songling Shan,
   "Erdős–Gyárfás Conjecture for P_8-free graphs", arXiv:2109.01277,
   https://arxiv.org/abs/2109.01277. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01277.P8FreeCycleFive

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced $6$- and $7$-Cycle Exclusion and the Erdős–Gyárfás Theorem for $P_8$-Free Graphs

This module completes the formalization of Section 3 and Theorem 1.2 of Gao and Shan
(`arXiv:2109.01277`):

1. **Consecutive $C_6$ neighbors (Claim 3.4, Case 1)**: in a finite
   $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3`, no two consecutive
   vertices on an induced $6$-cycle share a common neighbor.
2. **Exclusion of induced $6$-cycles (Claim 3.4, Case 2)**: every finite
   $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3` has no induced $6$-cycle,
   forcing any induced cycle of length at least `5` to have length `k = 7`.
3. **Exclusion of induced $7$-cycles (Section 3, final step)**: every finite
   $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3` has no induced $7$-cycle.
4. **Theorem 1.2**: every finite $P_8$-free simple graph with minimum degree at
   least `3` contains a `4`-cycle or an `8`-cycle (in particular, a $2^m$-cycle for some `m ≥ 2`).

## Main declarations

* `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_six`
* `Papers.arxiv_2109_01277.not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight`
* `Papers.arxiv_2109_01277.eq_seven_of_hasInducedCycle_of_five_le`
* `Papers.arxiv_2109_01277.not_hasInducedCycle_seven_of_isInducedSubgraphFree_pathGraph_eight`
* `isContained_cycleGraph_four_or_eight_of_isInducedSubgraphFree_pathGraph_eight`
* `exists_two_pow_cycleGraph_isContained_of_isInducedSubgraphFree_pathGraph_eight`

## Source correspondence

* `cycle.tex`:
  * Section 3, Claim 3.4 (lines 469–561):
    `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_six`,
    `Papers.arxiv_2109_01277.not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight`,
    `Papers.arxiv_2109_01277.eq_seven_of_hasInducedCycle_of_five_le`.
  * Section 3, final case $k = 7$ (lines 563–602):
    `Papers.arxiv_2109_01277.not_hasInducedCycle_seven_of_isInducedSubgraphFree_pathGraph_eight`.
  * Section 1 & Section 3, Theorem 1.2 (lines 118–119, 211–213, 563–602):
    `isContained_cycleGraph_four_or_eight_of_isInducedSubgraphFree_pathGraph_eight`,
    `exists_two_pow_cycleGraph_isContained_of_isInducedSubgraphFree_pathGraph_eight`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01277

open SimpleGraph

/-! ### 1. Private Cycle, Distinctness, and Neighbor-Extraction Helpers -/

private lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
  fun hvu ↦ h hvu.symm

private lemma not_adj_of_c4 {V : Type*} {G : SimpleGraph V} (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    {a b c d : V} (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ G.Adj a b :=
  fun hab ↦ hnoC4 (isContained_cycleGraph_four_of_adj hab hbc hcd hda hac hbd)

private lemma not_adj_of_c5 {V : Type*} {G : SimpleGraph V} (hnoC5 : ¬ cycleGraph 5 ⊑ G)
    {a b c d e : V} (hnd : [a, b, c, d, e].Nodup) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) : ¬ G.Adj a b :=
  fun hab ↦ hnoC5 (isContained_cycleGraph_five_of_adj hnd hab hbc hcd hde hea)

private lemma not_adj_of_c6 {V : Type*} {G : SimpleGraph V} (hnoC6 : ¬ cycleGraph 6 ⊑ G)
    {a b c d e f : V} (hnd : [a, b, c, d, e, f].Nodup) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : ¬ G.Adj a b :=
  fun hab ↦ hnoC6 (isContained_cycleGraph_six_of_adj hnd hab hbc hcd hde hef hfa)

private lemma not_adj_of_c8 {V : Type*} {G : SimpleGraph V} (hnoC8 : ¬ cycleGraph 8 ⊑ G)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} (hnd : [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀) :
    ¬ G.Adj v₀ v₁ :=
  fun h01 ↦ hnoC8 (isContained_cycleGraph_eight_of_adj hnd h01 h12 h23 h34 h45 h56 h67 h70)

private lemma nodup_append_singleton {V : Type*} {L : List V} {w : V}
    (hL : L.Nodup) (hw : w ∉ L) : (L ++ [w]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hL, List.nodup_singleton w, fun a ha b hb h ↦ ?_⟩
  rw [List.mem_singleton] at hb
  exact hw (hb ▸ h ▸ ha)

private lemma nodup_append_pair {V : Type*} {L : List V} {x y : V}
    (hL : L.Nodup) (hx : x ∉ L) (hy : y ∉ L) (hxy : x ≠ y) : (L ++ [x, y]).Nodup := by
  simpa [List.append_assoc] using nodup_append_singleton (nodup_append_singleton hL hx)
    fun h ↦ (List.mem_append.mp h).elim hy fun h' ↦ hxy.symm (List.mem_singleton.mp h')

private lemma ne_of_nodup {V : Type*} {L : List V} (hL : L.Nodup) (i j : ℕ)
    (hi : i < L.length := by simp) (hj : j < L.length := by simp) (hij : i ≠ j := by decide) :
    L[i] ≠ L[j] :=
  fun h ↦ hij (hL.getElem_inj_iff.mp h)

private lemma nodup5 {V : Type*} {L : List V} (hL : L.Nodup) (i₀ i₁ i₂ i₃ i₄ : ℕ)
    (h0 : i₀ < L.length := by simp) (h1 : i₁ < L.length := by simp)
    (h2 : i₂ < L.length := by simp) (h3 : i₃ < L.length := by simp)
    (h4 : i₄ < L.length := by simp) (hnd : [i₀, i₁, i₂, i₃, i₄].Nodup := by decide) :
    [L[i₀], L[i₁], L[i₂], L[i₃], L[i₄]].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
  rcases hnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  let n := @ne_of_nodup _ _ hL
  exact ⟨⟨n i₀ i₁ h0 h1 h01, n i₀ i₂ h0 h2 h02, n i₀ i₃ h0 h3 h03, n i₀ i₄ h0 h4 h04⟩,
    ⟨n i₁ i₂ h1 h2 h12, n i₁ i₃ h1 h3 h13, n i₁ i₄ h1 h4 h14⟩,
    ⟨n i₂ i₃ h2 h3 h23, n i₂ i₄ h2 h4 h24⟩, n i₃ i₄ h3 h4 h34⟩

private lemma nodup6 {V : Type*} {L : List V} (hL : L.Nodup) (i₀ i₁ i₂ i₃ i₄ i₅ : ℕ)
    (h0 : i₀ < L.length := by simp) (h1 : i₁ < L.length := by simp)
    (h2 : i₂ < L.length := by simp) (h3 : i₃ < L.length := by simp)
    (h4 : i₄ < L.length := by simp) (h5 : i₅ < L.length := by simp)
    (hnd : [i₀, i₁, i₂, i₃, i₄, i₅].Nodup := by decide) :
    [L[i₀], L[i₁], L[i₂], L[i₃], L[i₄], L[i₅]].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩,
    ⟨h34, h35⟩, h45⟩
  let n := @ne_of_nodup _ _ hL
  exact ⟨⟨n i₀ i₁ h0 h1 h01, n i₀ i₂ h0 h2 h02, n i₀ i₃ h0 h3 h03, n i₀ i₄ h0 h4 h04,
      n i₀ i₅ h0 h5 h05⟩,
    ⟨n i₁ i₂ h1 h2 h12, n i₁ i₃ h1 h3 h13, n i₁ i₄ h1 h4 h14, n i₁ i₅ h1 h5 h15⟩,
    ⟨n i₂ i₃ h2 h3 h23, n i₂ i₄ h2 h4 h24, n i₂ i₅ h2 h5 h25⟩,
    ⟨n i₃ i₄ h3 h4 h34, n i₃ i₅ h3 h5 h35⟩, n i₄ i₅ h4 h5 h45⟩

private lemma nodup8 {V : Type*} {L : List V} (hL : L.Nodup)
    (i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : ℕ)
    (h0 : i₀ < L.length := by simp) (h1 : i₁ < L.length := by simp)
    (h2 : i₂ < L.length := by simp) (h3 : i₃ < L.length := by simp)
    (h4 : i₄ < L.length := by simp) (h5 : i₅ < L.length := by simp)
    (h6 : i₆ < L.length := by simp) (h7 : i₇ < L.length := by simp)
    (hnd : [i₀, i₁, i₂, i₃, i₄, i₅, i₆, i₇].Nodup := by decide) :
    [L[i₀], L[i₁], L[i₂], L[i₃], L[i₄], L[i₅], L[i₆], L[i₇]].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  let n := @ne_of_nodup _ _ hL
  exact ⟨⟨n i₀ i₁ h0 h1 h01, n i₀ i₂ h0 h2 h02, n i₀ i₃ h0 h3 h03, n i₀ i₄ h0 h4 h04,
      n i₀ i₅ h0 h5 h05, n i₀ i₆ h0 h6 h06, n i₀ i₇ h0 h7 h07⟩,
    ⟨n i₁ i₂ h1 h2 h12, n i₁ i₃ h1 h3 h13, n i₁ i₄ h1 h4 h14, n i₁ i₅ h1 h5 h15,
      n i₁ i₆ h1 h6 h16, n i₁ i₇ h1 h7 h17⟩,
    ⟨n i₂ i₃ h2 h3 h23, n i₂ i₄ h2 h4 h24, n i₂ i₅ h2 h5 h25, n i₂ i₆ h2 h6 h26,
      n i₂ i₇ h2 h7 h27⟩,
    ⟨n i₃ i₄ h3 h4 h34, n i₃ i₅ h3 h5 h35, n i₃ i₆ h3 h6 h36, n i₃ i₇ h3 h7 h37⟩,
    ⟨n i₄ i₅ h4 h5 h45, n i₄ i₆ h4 h6 h46, n i₄ i₇ h4 h7 h47⟩,
    ⟨n i₅ i₆ h5 h6 h56, n i₅ i₇ h5 h7 h57⟩, n i₆ i₇ h6 h7 h67⟩

private lemma exists_adj_notMem_list {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (v : V) (L T : List V)
    (hsub : ∀ x ∈ L, H.Adj v x → x ∈ T) (hT : T.length ≤ 2) :
    ∃ w : V, H.Adj v w ∧ w ∉ L := by
  classical
  have hTcard : T.toFinset.card < H.degree v := by
    have h1 : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have h2 : 3 ≤ H.degree v := three_le_degree_of_three_le_minDegree hdeg v
    omega
  obtain ⟨w, hw, hwS⟩ := exists_adj_notMem_of_filter_le (S := L.toFinset) (T := T.toFinset)
    (fun x hxL hvx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hxL) hvx)) hTcard
  exact ⟨w, hw, fun hmem ↦ hwS (List.mem_toFinset.mpr hmem)⟩

private lemma exists_two_adj_notMem_list {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (v : V) (L T : List V)
    (hsub : ∀ x ∈ L, H.Adj v x → x ∈ T) (hT : T.length ≤ 1) :
    ∃ a b : V, H.Adj v a ∧ H.Adj v b ∧ a ≠ b ∧ a ∉ L ∧ b ∉ L := by
  classical
  have hTcard : T.toFinset.card + 1 < H.degree v := by
    have h1 : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have h2 : 3 ≤ H.degree v := three_le_degree_of_three_le_minDegree hdeg v
    omega
  obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := exists_two_adj_notMem_of_filter_le
    (S := L.toFinset) (T := T.toFinset)
    (fun x hxL hvx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hxL) hvx)) hTcard
  exact ⟨a, b, ha, hb, hab, fun h ↦ haS (List.mem_toFinset.mpr h),
    fun h ↦ hbS (List.mem_toFinset.mpr h)⟩

private lemma exists_adj_not_adj_notMem_list {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    {v p : V} (hvp : H.Adj v p) (L : List V) (hsub : ∀ x ∈ L, H.Adj v x → x = p) :
    ∃ w : V, H.Adj v w ∧ ¬ H.Adj w p ∧ w ∉ L := by
  obtain ⟨a, b, hva, hvb, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v L [p]
    (fun x hxL hvx ↦ List.mem_singleton.mpr (hsub x hxL hvx)) (by simp)
  by_cases hap : H.Adj a p
  · exact ⟨b, hvb, not_adj_of_c4 hnoC4 hap.symm hva.symm hvb hab.symm hvp.symm.ne, hbL⟩
  · exact ⟨a, hva, hap, haL⟩

private def cycleGraphSixEmbeddingOfAdj {V : Type*} {H : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : H.Adj v₀ v₁) (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃)
    (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅) (h50 : H.Adj v₅ v₀)
    (hn02 : ¬ H.Adj v₀ v₂) (hn03 : ¬ H.Adj v₀ v₃) (hn04 : ¬ H.Adj v₀ v₄)
    (hn13 : ¬ H.Adj v₁ v₃) (hn14 : ¬ H.Adj v₁ v₄) (hn15 : ¬ H.Adj v₁ v₅)
    (hn24 : ¬ H.Adj v₂ v₄) (hn25 : ¬ H.Adj v₂ v₅) (hn35 : ¬ H.Adj v₃ v₅) :
    cycleGraph 6 ↪g H := by
  let f : Fin 6 → V
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  have htwin : ∀ i j : Fin 6,
      (∀ k : Fin 6, (cycleGraph 6).Adj i k ↔ (cycleGraph 6).Adj j k) → i = j := by decide
  have hn20 := not_adj_symm hn02
  have hn30 := not_adj_symm hn03
  have hn40 := not_adj_symm hn04
  have hn31 := not_adj_symm hn13
  have hn41 := not_adj_symm hn14
  have hn51 := not_adj_symm hn15
  have hn42 := not_adj_symm hn24
  have hn52 := not_adj_symm hn25
  have hn53 := not_adj_symm hn35
  have hadj : ∀ i j : Fin 6, H.Adj (f i) (f j) ↔ (cycleGraph 6).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm, h34,
        h34.symm, h45, h45.symm, h50, h50.symm, hn02, hn20, hn03, hn30, hn04, hn40, hn13,
        hn31, hn14, hn41, hn15, hn51, hn24, hn42, hn25, hn52, hn35, hn53,
        true_iff, false_iff] <;> decide
  exact ⟨⟨f, fun i j hij ↦ htwin i j fun k ↦ by rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩

/-! ### 2. Claim 3.4: Common Neighbors on $C_6$ and Induced $6$-Cycle Exclusion -/

private lemma cycle6_edges {V : Type*} {H : SimpleGraph V} (f : cycleGraph 6 ↪g H) :
    H.Adj (f 0) (f 1) ∧ H.Adj (f 1) (f 2) ∧ H.Adj (f 2) (f 3) ∧
      H.Adj (f 3) (f 4) ∧ H.Adj (f 4) (f 5) ∧ H.Adj (f 5) (f 0) :=
  ⟨f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide)⟩

private lemma cycle6_chords {V : Type*} {H : SimpleGraph V} (f : cycleGraph 6 ↪g H) :
    ¬ H.Adj (f 0) (f 2) ∧ ¬ H.Adj (f 0) (f 3) ∧ ¬ H.Adj (f 0) (f 4) ∧
      ¬ H.Adj (f 1) (f 3) ∧ ¬ H.Adj (f 1) (f 4) ∧ ¬ H.Adj (f 1) (f 5) ∧
      ¬ H.Adj (f 2) (f 4) ∧ ¬ H.Adj (f 2) (f 5) ∧ ¬ H.Adj (f 3) (f 5) :=
  ⟨mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide)⟩

private lemma not_exists_common_neighbor_zero_one_cycleGraph_six {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC5 : ¬ cycleGraph 5 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H) (f : cycleGraph 6 ↪g H) :
    ¬ ∃ w : V, H.Adj (f 0) w ∧ H.Adj (f 1) w := by
  rintro ⟨v₇, h17, h27⟩
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4; let v₆ := f 5
  obtain ⟨h12, h23, h34, h45, h56, h61⟩ := cycle6_edges f
  obtain ⟨hn13, hn14, -, hn24, hn25, hn26, hn35, hn36, hn46⟩ := cycle6_chords f
  have hnd6 : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := by simp [v₁, v₂, v₃, v₄, v₅, v₆]
  have hv7 : v₇ ∉ [v₁, v₂, v₃, v₄, v₅, v₆] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h17.ne', h27.ne', fun (h : v₇ = f 2) ↦ hn13 (h ▸ h17),
      fun (h : v₇ = f 3) ↦ hn14 (h ▸ h17), fun (h : v₇ = f 4) ↦ hn25 (h ▸ h27),
      fun (h : v₇ = f 5) ↦ hn26 (h ▸ h27)⟩
  have hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := nodup_append_singleton hnd6 hv7
  have hn37 : ¬ H.Adj v₃ v₇ :=
    not_adj_of_c4 hnoC4 h17.symm h12 h23 (ne_of_nodup hnd7 2 0) (ne_of_nodup hnd7 6 1)
  have hn47 : ¬ H.Adj v₄ v₇ :=
    not_adj_of_c4 hnoC4 h27.symm h23 h34 (ne_of_nodup hnd7 3 1) (ne_of_nodup hnd7 6 2)
  have hn57 : ¬ H.Adj v₅ v₇ :=
    not_adj_of_c4 hnoC4 h17.symm h61.symm h56.symm (ne_of_nodup hnd7 4 0) (ne_of_nodup hnd7 6 5)
  have hn67 : ¬ H.Adj v₆ v₇ :=
    not_adj_of_c4 hnoC4 h27.symm h12.symm h61.symm (ne_of_nodup hnd7 5 1) (ne_of_nodup hnd7 6 0)
  obtain ⟨v₈, h78, hv8⟩ := exists_adj_notMem_list hdeg v₇ [v₁, v₂, v₃, v₄, v₅, v₆, v₇] [v₁, v₂]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun h ↦ absurd h.symm hn37,
        fun h ↦ absurd h.symm hn47, fun h ↦ absurd h.symm hn57, fun h ↦ absurd h.symm hn67,
        fun h ↦ absurd rfl h.ne⟩) (by simp)
  have hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup := nodup_append_singleton hnd7 hv8
  have hn18 : ¬ H.Adj v₁ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h27.symm h12.symm (ne_of_nodup hnd8 0 6) (ne_of_nodup hnd8 7 1)
  have hn28 : ¬ H.Adj v₂ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h17.symm h12 (ne_of_nodup hnd8 1 6) (ne_of_nodup hnd8 7 0)
  have hn38 : ¬ H.Adj v₃ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h27.symm h23 (ne_of_nodup hnd8 2 6) (ne_of_nodup hnd8 7 1)
  have hn48 : ¬ H.Adj v₄ v₈ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd8 3 7 6 1 2) h78.symm h27.symm h23 h34
  have hn58 : ¬ H.Adj v₅ v₈ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd8 4 7 6 0 5) h78.symm h17.symm h61.symm h56.symm
  have hn68 : ¬ H.Adj v₆ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h17.symm h61.symm (ne_of_nodup hnd8 5 6) (ne_of_nodup hnd8 7 0)
  obtain ⟨v₉, h89, hn97, hv9⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h78.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h.symm hn18, fun h ↦ absurd h.symm hn28,
        fun h ↦ absurd h.symm hn38, fun h ↦ absurd h.symm hn48,
        fun h ↦ absurd h.symm hn58, fun h ↦ absurd h.symm hn68,
        fun _ ↦ trivial, fun h ↦ absurd rfl h.ne⟩)
  have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup := nodup_append_singleton hnd8 hv9
  have hn19 : ¬ H.Adj v₁ v₉ :=
    not_adj_of_c4 hnoC4 h89.symm h78.symm h17.symm (ne_of_nodup hnd9 0 7) (ne_of_nodup hnd9 8 6)
  have hn29 : ¬ H.Adj v₂ v₉ :=
    not_adj_of_c4 hnoC4 h89.symm h78.symm h27.symm (ne_of_nodup hnd9 1 7) (ne_of_nodup hnd9 8 6)
  have hn39 : ¬ H.Adj v₃ v₉ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd9 2 8 7 6 1) h89.symm h78.symm h27.symm h23
  have hn49 : ¬ H.Adj v₄ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 3 4 5 0 1 6 7) h45 h56 h61 h12 h27 h78 h89)
  have hn59 : ¬ H.Adj v₅ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 4 3 2 1 0 6 7) h45.symm h34.symm h23.symm h12.symm h17 h78
      h89)
  have hn69 : ¬ H.Adj v₆ v₉ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd9 5 8 7 6 0) h89.symm h78.symm h17.symm h61.symm
  exact not_isInducedSubgraphFree_pathGraph_eight_of_adj (nodup8 hnd9 8 7 6 1 2 3 4 5)
    h89.symm h78.symm h27.symm h23 h34 h45 h56
    hn97 (not_adj_symm hn29) (not_adj_symm hn39) (not_adj_symm hn49) (not_adj_symm hn59)
    (not_adj_symm hn69) (not_adj_symm hn28) (not_adj_symm hn38) (not_adj_symm hn48)
    (not_adj_symm hn58) (not_adj_symm hn68) (not_adj_symm hn37) (not_adj_symm hn47)
    (not_adj_symm hn57) (not_adj_symm hn67) hn24 hn25 hn26 hn35 hn36 hn46 hfree

/-- In a finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3`, no two
consecutive vertices on an induced $6$-cycle share a common neighbor. -/
theorem not_exists_common_neighbor_consec_cycleGraph_six
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H)
    (f : cycleGraph 6 ↪g H) {i j : Fin 6} (hij : (cycleGraph 6).Adj i j) :
    ¬ ∃ w : V, H.Adj (f i) w ∧ H.Adj (f j) w := by
  have hnoIC5 : ¬ H.HasInducedCycle 5 :=
    not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight hdeg hfree hnoC4 hnoC8
  have hnoC5 : ¬ cycleGraph 5 ⊑ H :=
    not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle hnoC4 hnoIC5
  rintro ⟨w, hwi, hwj⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · exact not_exists_common_neighbor_zero_one_cycleGraph_six hdeg hfree hnoC4 hnoC5 hnoC8
      (f.comp (cycleGraphShift i).toEmbedding)
      ⟨w, by simpa using hwi, by simpa [add_comm] using hwj⟩
  · exact not_exists_common_neighbor_zero_one_cycleGraph_six hdeg hfree hnoC4 hnoC5 hnoC8
      (f.comp (cycleGraphShift j).toEmbedding)
      ⟨w, by simpa using hwj, by simpa [add_comm] using hwi⟩

private lemma claim23_choose_v8 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC5 : ¬ cycleGraph 5 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H) (f : cycleGraph 6 ↪g H) {v₇ : V}
    (hnd7 : [f 0, f 1, f 2, f 3, f 4, f 5, v₇].Nodup) (h17 : H.Adj (f 0) v₇)
    (hn27 : ¬ H.Adj (f 1) v₇) (hn37 : ¬ H.Adj (f 2) v₇) (hn47 : ¬ H.Adj (f 3) v₇)
    (hn57 : ¬ H.Adj (f 4) v₇) (hn67 : ¬ H.Adj (f 5) v₇) :
    ∃ v₈ : V, H.Adj v₇ v₈ ∧ v₈ ∉ [f 0, f 1, f 2, f 3, f 4, f 5, v₇] ∧
      ¬ H.Adj v₈ (f 0) ∧ ¬ H.Adj v₈ (f 3) := by
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4; let v₆ := f 5
  obtain ⟨h12, h23, h34, -, -, -⟩ := cycle6_edges f
  obtain ⟨hn13, hn14, -, hn24, -, -, -, -, -⟩ := cycle6_chords f
  let L7 := [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  obtain ⟨a, b, h7a, h7b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₇ L7 [v₁]
    (by
      simp only [L7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ by simp, fun h ↦ absurd h.symm hn27, fun h ↦ absurd h.symm hn37,
        fun h ↦ absurd h.symm hn47, fun h ↦ absurd h.symm hn57, fun h ↦ absurd h.symm hn67,
        fun h ↦ absurd rfl h.ne⟩) (by simp)
  have step14 : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y → H.Adj v₇ x → H.Adj v₇ y →
      H.Adj y v₁ → ¬ H.Adj x v₁ ∧ ¬ H.Adj x v₄ := fun x y hxL hyL hxy h7x h7y hy1 ↦ by
    have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, x, y].Nodup := nodup_append_pair hnd7 hxL hyL hxy
    have hn1x : ¬ H.Adj v₁ x :=
      not_adj_of_c4 hnoC4 h7x.symm h7y hy1 (ne_of_nodup hnd9 0 6) hxy
    have hnx1 : ¬ H.Adj x v₁ := not_adj_symm hn1x
    have hnx2 : ¬ H.Adj x v₂ :=
      not_adj_of_c4 hnoC4 h12.symm h17 h7x (ne_of_nodup hnd9 7 0) (ne_of_nodup hnd9 1 6)
    have hnx3 : ¬ H.Adj x v₃ :=
      not_adj_of_c5 hnoC5 (nodup5 hnd9 7 2 1 0 6) h23.symm h12.symm h17 h7x
    refine ⟨hnx1, fun hx4 ↦ ?_⟩
    let f' := cycleGraphSixEmbeddingOfAdj h7x.symm h17.symm h12 h23 h34 hx4.symm
      hnx1 hnx2 hnx3 (not_adj_symm hn27) (not_adj_symm hn37) (not_adj_symm hn47)
      hn13 hn14 hn24
    exact not_exists_common_neighbor_consec_cycleGraph_six hdeg hfree hnoC4 hnoC8 f'
      (by decide : (cycleGraph 6).Adj 1 2) ⟨y, h7y, hy1.symm⟩
  by_cases ha1 : H.Adj a v₁
  · obtain ⟨hb1, hb4⟩ := step14 b a hbL haL hab.symm h7b h7a ha1
    exact ⟨b, h7b, hbL, hb1, hb4⟩
  · by_cases hb1 : H.Adj b v₁
    · obtain ⟨ha1', ha4⟩ := step14 a b haL hbL hab h7a h7b hb1
      exact ⟨a, h7a, haL, ha1', ha4⟩
    · by_cases ha4 : H.Adj a v₄
      · exact ⟨b, h7b, hbL, hb1,
          not_adj_of_c4 hnoC4 ha4.symm h7a.symm h7b hab.symm (ne_of_nodup hnd7 3 6)⟩
      · exact ⟨a, h7a, haL, ha1, ha4⟩

private lemma claim23_choose_v10 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V}
    (hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h17 : H.Adj v₁ v₇)
    (hn81 : ¬ H.Adj v₈ v₁) (hn82 : ¬ H.Adj v₈ v₂) (hn83 : ¬ H.Adj v₈ v₃)
    (hn84 : ¬ H.Adj v₈ v₄) (hn85 : ¬ H.Adj v₈ v₅) (hn86 : ¬ H.Adj v₈ v₆) :
    ∃ v₁₀ : V, H.Adj v₈ v₁₀ ∧ v₁₀ ∉ [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] ∧
      ¬ H.Adj v₁₀ v₇ ∧ ¬ H.Adj v₁₀ v₄ := by
  let L8 := [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  obtain ⟨a, b, h8a, h8b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₈ L8 [v₇]
    (by
      simp only [L8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h hn81, fun h ↦ absurd h hn82, fun h ↦ absurd h hn83,
        fun h ↦ absurd h hn84, fun h ↦ absurd h hn85, fun h ↦ absurd h hn86,
        fun _ ↦ by simp, fun h ↦ absurd rfl h.ne⟩) (by simp)
  have step74 : ∀ x y : V, x ∉ L8 → y ∉ L8 → x ≠ y → H.Adj v₈ x → H.Adj v₈ y →
      H.Adj y v₇ → ¬ H.Adj x v₇ ∧ ¬ H.Adj x v₄ := fun x y hxL hyL hxy h8x h8y hy7 ↦ by
    have hnd10 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, x, y].Nodup :=
      nodup_append_pair hnd8 hxL hyL hxy
    exact ⟨not_adj_of_c4 hnoC4 hy7.symm h8y.symm h8x hxy (ne_of_nodup hnd10 6 7),
      not_adj_of_c8 hnoC8 (nodup8 hnd10 8 3 2 1 0 6 9 7)
        h34.symm h23.symm h12.symm h17 hy7.symm h8y.symm h8x⟩
  by_cases ha7 : H.Adj a v₇
  · obtain ⟨hb7, hb4⟩ := step74 b a hbL haL hab.symm h8b h8a ha7
    exact ⟨b, h8b, hbL, hb7, hb4⟩
  · by_cases hb7 : H.Adj b v₇
    · obtain ⟨ha7', ha4⟩ := step74 a b haL hbL hab h8a h8b hb7
      exact ⟨a, h8a, haL, ha7', ha4⟩
    · by_cases ha4 : H.Adj a v₄
      · exact ⟨b, h8b, hbL, hb7,
          not_adj_of_c4 hnoC4 ha4.symm h8a.symm h8b hab.symm (ne_of_nodup hnd8 3 7)⟩
      · exact ⟨a, h8a, haL, ha7, ha4⟩

/-- Every finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3` has no
induced $6$-cycle. -/
theorem not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H) :
    ¬ H.HasInducedCycle 6 := by
  intro h6
  obtain ⟨f⟩ := (hasInducedCycle_iff H 6).mp h6
  have hnoIC5 : ¬ H.HasInducedCycle 5 :=
    not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight hdeg hfree hnoC4 hnoC8
  have hnoC5 : ¬ cycleGraph 5 ⊑ H :=
    not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle hnoC4 hnoIC5
  have hconsec : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j →
      ¬ ∃ w : V, H.Adj (f i) w ∧ H.Adj (f j) w :=
    fun hij ↦ not_exists_common_neighbor_consec_cycleGraph_six hdeg hfree hnoC4 hnoC8 f hij
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4; let v₆ := f 5
  obtain ⟨h12, h23, h34, h45, h56, h61⟩ := cycle6_edges f
  obtain ⟨hn13, hn14, hn15, hn24, hn25, -, hn35, -, -⟩ := cycle6_chords f
  have hnd6 : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := by simp [v₁, v₂, v₃, v₄, v₅, v₆]
  obtain ⟨v₇, h17, hv7⟩ := exists_adj_notMem_list hdeg v₁ [v₁, v₂, v₃, v₄, v₅, v₆] [v₂, v₆]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd rfl h.ne, fun _ ↦ by simp, fun h ↦ absurd h hn13,
        fun h ↦ absurd h hn14, fun h ↦ absurd h hn15, fun _ ↦ by simp⟩) (by simp)
  have hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := nodup_append_singleton hnd6 hv7
  have hn27 : ¬ H.Adj v₂ v₇ := fun h27 ↦ hconsec (by decide : (cycleGraph 6).Adj 0 1) ⟨v₇, h17, h27⟩
  have hn67 : ¬ H.Adj v₆ v₇ := fun h67 ↦ hconsec (by decide : (cycleGraph 6).Adj 0 5) ⟨v₇, h17, h67⟩
  have hn37 : ¬ H.Adj v₃ v₇ :=
    not_adj_of_c4 hnoC4 h17.symm h12 h23 (ne_of_nodup hnd7 2 0) (ne_of_nodup hnd7 6 1)
  have hn47 : ¬ H.Adj v₄ v₇ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd7 3 6 0 1 2) h17.symm h12 h23 h34
  have hn57 : ¬ H.Adj v₅ v₇ :=
    not_adj_of_c4 hnoC4 h17.symm h61.symm h56.symm (ne_of_nodup hnd7 4 0) (ne_of_nodup hnd7 6 5)
  obtain ⟨v₈, h78, hv8, hn81, hn84⟩ :=
    claim23_choose_v8 hdeg hfree hnoC4 hnoC5 hnoC8 f hnd7 h17 hn27 hn37 hn47 hn57 hn67
  have hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup := nodup_append_singleton hnd7 hv8
  have hn82 : ¬ H.Adj v₈ v₂ :=
    not_adj_of_c4 hnoC4 h12.symm h17 h78 (ne_of_nodup hnd8 7 0) (ne_of_nodup hnd8 1 6)
  have hn83 : ¬ H.Adj v₈ v₃ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd8 7 2 1 0 6) h23.symm h12.symm h17 h78
  have hn85 : ¬ H.Adj v₈ v₅ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd8 7 4 5 0 6) h56 h61 h17 h78
  have hn86 : ¬ H.Adj v₈ v₆ :=
    not_adj_of_c4 hnoC4 h61 h17 h78 (ne_of_nodup hnd8 7 0) (ne_of_nodup hnd8 5 6)
  obtain ⟨v₁₀, h810, hv10, hn107, hn104⟩ :=
    claim23_choose_v10 hdeg hnoC4 hnoC8 hnd8 h12 h23 h34 h17 hn81 hn82 hn83 hn84 hn85 hn86
  have hnd10 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₁₀].Nodup := nodup_append_singleton hnd8 hv10
  have hn101 : ¬ H.Adj v₁₀ v₁ :=
    not_adj_of_c4 hnoC4 h17 h78 h810 (ne_of_nodup hnd10 8 6) (ne_of_nodup hnd10 0 7)
  have hn102 : ¬ H.Adj v₁₀ v₂ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd10 8 1 0 6 7) h12.symm h17 h78 h810
  have hn103 : ¬ H.Adj v₁₀ v₃ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 8 2 3 4 5 0 6 7) h34 h45 h56 h61 h17 h78 h810
  have hn105 : ¬ H.Adj v₁₀ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 8 4 3 2 1 0 6 7)
      h45.symm h34.symm h23.symm h12.symm h17 h78 h810
  exact not_isInducedSubgraphFree_pathGraph_eight_of_adj (nodup8 hnd10 8 7 6 0 1 2 3 4)
    h810.symm h78.symm h17.symm h12 h23 h34 h45
    hn107 hn101 hn102 hn103 hn104 hn105
    hn81 hn82 hn83 hn84 hn85
    (not_adj_symm hn27) (not_adj_symm hn37) (not_adj_symm hn47) (not_adj_symm hn57)
    hn13 hn14 hn15 hn24 hn25 hn35 hfree

/-- In a finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3`, every
induced cycle of length at least `5` has length `7`. -/
theorem eq_seven_of_hasInducedCycle_of_five_le
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H)
    {k : ℕ} (hk5 : 5 ≤ k) (hk : H.HasInducedCycle k) : k = 7 := by
  have hle7 : k ≤ 7 := hasInducedCycle_le_seven_of_isInducedSubgraphFree_pathGraph_eight
    hfree hnoC8 hk5 hk
  have hne5 : k ≠ 5 := by
    rintro rfl
    exact not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight
      hdeg hfree hnoC4 hnoC8 hk
  have hne6 : k ≠ 6 := by
    rintro rfl
    exact not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight
      hdeg hfree hnoC4 hnoC8 hk
  omega

/-! ### 3. Final Case ($k = 7$) and Theorem 1.2 -/

private lemma cycle7_edges {V : Type*} {H : SimpleGraph V} (f : cycleGraph 7 ↪g H) :
    H.Adj (f 0) (f 1) ∧ H.Adj (f 1) (f 2) ∧ H.Adj (f 2) (f 3) ∧ H.Adj (f 3) (f 4) ∧
      H.Adj (f 4) (f 5) ∧ H.Adj (f 5) (f 6) ∧ H.Adj (f 6) (f 0) :=
  ⟨f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide)⟩

private lemma cycle7_chords {V : Type*} {H : SimpleGraph V} (f : cycleGraph 7 ↪g H) :
    ¬ H.Adj (f 0) (f 2) ∧ ¬ H.Adj (f 0) (f 3) ∧ ¬ H.Adj (f 0) (f 4) ∧
      ¬ H.Adj (f 0) (f 5) ∧ ¬ H.Adj (f 1) (f 3) ∧ ¬ H.Adj (f 1) (f 4) ∧
      ¬ H.Adj (f 1) (f 5) ∧ ¬ H.Adj (f 2) (f 4) ∧ ¬ H.Adj (f 2) (f 5) ∧
      ¬ H.Adj (f 3) (f 5) :=
  ⟨mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩

/-- In a finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3`, there is no
induced $7$-cycle. -/
theorem not_hasInducedCycle_seven_of_isInducedSubgraphFree_pathGraph_eight
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H) :
    ¬ H.HasInducedCycle 7 := by
  intro h7
  obtain ⟨f⟩ := (hasInducedCycle_iff H 7).mp h7
  have hnoIC5 : ¬ H.HasInducedCycle 5 :=
    not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight hdeg hfree hnoC4 hnoC8
  have hnoC5 : ¬ cycleGraph 5 ⊑ H :=
    not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle hnoC4 hnoIC5
  have hnoIC6 : ¬ H.HasInducedCycle 6 :=
    not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight hdeg hfree hnoC4 hnoC8
  have hnoC6 : ¬ cycleGraph 6 ⊑ H :=
    not_isContained_cycleGraph_six_of_not_four_of_not_five_of_not_hasInducedCycle
      hnoC4 hnoC5 hnoIC6
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3
  let v₅ := f 4; let v₆ := f 5; let v₇ := f 6
  obtain ⟨h12, h23, h34, h45, h56, h67, h71⟩ := cycle7_edges f
  obtain ⟨hn13, hn14, hn15, hn16, hn24, hn25, hn26, hn35, hn36, hn46⟩ := cycle7_chords f
  have hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := by simp [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  obtain ⟨v₈, h18, hv8⟩ := exists_adj_notMem_list hdeg v₁ [v₁, v₂, v₃, v₄, v₅, v₆, v₇] [v₂, v₇]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd rfl h.ne, fun _ ↦ by simp, fun h ↦ absurd h hn13,
        fun h ↦ absurd h hn14, fun h ↦ absurd h hn15, fun h ↦ absurd h hn16,
        fun _ ↦ by simp⟩) (by simp)
  have hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup := nodup_append_singleton hnd7 hv8
  have hn28 : ¬ H.Adj v₂ v₈ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd8 7 1 2 3 4 5 6 0) h23 h34 h45 h56 h67 h71 h18)
  have hn38 : ¬ H.Adj v₃ v₈ :=
    not_adj_of_c4 hnoC4 h18.symm h12 h23 (ne_of_nodup hnd8 2 0) (ne_of_nodup hnd8 7 1)
  have hn48 : ¬ H.Adj v₄ v₈ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd8 3 7 0 1 2) h18.symm h12 h23 h34
  have hn58 : ¬ H.Adj v₅ v₈ :=
    not_adj_of_c6 hnoC6 (nodup6 hnd8 4 7 0 1 2 3) h18.symm h12 h23 h34 h45
  have hn68 : ¬ H.Adj v₆ v₈ :=
    not_adj_of_c4 hnoC4 h18.symm h71.symm h67.symm (ne_of_nodup hnd8 5 0) (ne_of_nodup hnd8 7 6)
  have hn78 : ¬ H.Adj v₇ v₈ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd8 7 6 5 4 3 2 1 0)
      h67.symm h56.symm h45.symm h34.symm h23.symm h12.symm h18)
  obtain ⟨v₉, h89, hn91, hv9⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h18.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ trivial, fun h ↦ absurd h.symm hn28, fun h ↦ absurd h.symm hn38,
        fun h ↦ absurd h.symm hn48, fun h ↦ absurd h.symm hn58, fun h ↦ absurd h.symm hn68,
        fun h ↦ absurd h.symm hn78, fun h ↦ absurd rfl h.ne⟩)
  have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup := nodup_append_singleton hnd8 hv9
  have hn29 : ¬ H.Adj v₂ v₉ :=
    not_adj_of_c4 hnoC4 h89.symm h18.symm h12 (ne_of_nodup hnd9 1 7) (ne_of_nodup hnd9 8 0)
  have hn39 : ¬ H.Adj v₃ v₉ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd9 2 8 7 0 1) h89.symm h18.symm h12 h23
  have hn49 : ¬ H.Adj v₄ v₉ :=
    not_adj_of_c6 hnoC6 (nodup6 hnd9 3 8 7 0 1 2) h89.symm h18.symm h12 h23 h34
  have hn59 : ¬ H.Adj v₅ v₉ :=
    not_adj_of_c6 hnoC6 (nodup6 hnd9 4 8 7 0 6 5) h89.symm h18.symm h71.symm h67.symm h56.symm
  have hn69 : ¬ H.Adj v₆ v₉ :=
    not_adj_of_c5 hnoC5 (nodup5 hnd9 5 8 7 0 6) h89.symm h18.symm h71.symm h67.symm
  exact not_isInducedSubgraphFree_pathGraph_eight_of_adj (nodup8 hnd9 8 7 0 1 2 3 4 5)
    h89.symm h18.symm h12 h23 h34 h45 h56
    hn91 (not_adj_symm hn29) (not_adj_symm hn39) (not_adj_symm hn49) (not_adj_symm hn59)
    (not_adj_symm hn69) (not_adj_symm hn28) (not_adj_symm hn38) (not_adj_symm hn48)
    (not_adj_symm hn58) (not_adj_symm hn68)
    hn13 hn14 hn15 hn16 hn24 hn25 hn26 hn35 hn36 hn46 hfree

/-- Every finite $P_8$-free simple graph with minimum degree at least `3` contains a `4`-cycle
or an `8`-cycle. -/
theorem isContained_cycleGraph_four_or_eight_of_isInducedSubgraphFree_pathGraph_eight
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.IsInducedSubgraphFree (pathGraph 8)) (hdeg : 3 ≤ G.minDegree) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  obtain ⟨v⟩ := nonempty_of_one_le_minDegree (by omega : 1 ≤ G.minDegree)
  let C := G.connectedComponentMk v
  have hfinC : Fintype C := Fintype.ofFinite C
  let H := C.toSimpleGraph
  have hdegH : 3 ≤ H.minDegree := ConnectedComponent.three_le_minDegree_toSimpleGraph hdeg C
  have hfreeH : H.IsInducedSubgraphFree (pathGraph 8) :=
    ConnectedComponent.isInducedSubgraphFree_toSimpleGraph hfree C
  by_contra hno
  rw [not_or] at hno
  have hnoC4 : ¬ cycleGraph 4 ⊑ H :=
    fun h ↦ hno.1 (ConnectedComponent.isContained_of_toSimpleGraph C h)
  have hnoC8 : ¬ cycleGraph 8 ⊑ H :=
    fun h ↦ hno.2 (ConnectedComponent.isContained_of_toSimpleGraph C h)
  obtain ⟨k, hk5, hk⟩ := exists_hasInducedCycle_five_le_of_not_isContained_cycleGraph_four
    hdegH hnoC4
  have hk7 : k = 7 := eq_seven_of_hasInducedCycle_of_five_le hdegH hfreeH hnoC4 hnoC8 hk5 hk
  subst hk7
  exact not_hasInducedCycle_seven_of_isInducedSubgraphFree_pathGraph_eight
    hdegH hfreeH hnoC4 hnoC8 hk

/-- **Erdős–Gyárfás Conjecture for $P_8$-free graphs**: Every finite $P_8$-free simple graph with
minimum degree at least `3` contains a cycle of length `2 ^ m` for some integer `m ≥ 2`. -/
theorem exists_two_pow_cycleGraph_isContained_of_isInducedSubgraphFree_pathGraph_eight
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.IsInducedSubgraphFree (pathGraph 8)) (hdeg : 3 ≤ G.minDegree) :
    ∃ m : ℕ, 2 ≤ m ∧ cycleGraph (2 ^ m) ⊑ G := by
  rcases isContained_cycleGraph_four_or_eight_of_isInducedSubgraphFree_pathGraph_eight hfree hdeg
    with h4 | h8
  · exact ⟨2, le_rfl, by simpa using h4⟩
  · exact ⟨3, by omega, by simpa using h8⟩

end Papers.arxiv_2109_01277
