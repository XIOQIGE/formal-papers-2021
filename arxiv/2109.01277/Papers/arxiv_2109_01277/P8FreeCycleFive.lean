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

public import Papers.arxiv_2109_01277.GraphTools

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced $5$-Cycle Exclusion for $\{P_8, C_4, C_8\}$-Free Graphs of Minimum Degree Three

This module formalizes the first part of Section 3 of Gao and Shan (`arXiv:2109.01277`):

1. **Existence of an induced cycle of length at least $5$ (Lemma 3.1)**: any
   finite $C_4$-free graph with minimum degree at least `3` contains an induced cycle of length
   `k ≥ 5` (by Dirac's simplicial-vertex theorem for chordal graphs).
2. **Rotational symmetry of `cycleGraph`**: the graph isomorphism `cycleGraphShift` rotating
   vertices of `cycleGraph n` by a fixed offset `i : Fin n`.
3. **No common neighbor for consecutive $C_5$ vertices (Claim 3.2)**: in a
   $\{P_8, C_4, C_8\}$-free graph of minimum degree at least `3`, no two consecutive vertices of
   an induced $5$-cycle share a common neighbor.
4. **Exclusion of induced $5$-cycles (Claim 3.3)**: every
   $\{P_8, C_4, C_8\}$-free graph of minimum degree at least `3` satisfies `¬ H.HasInducedCycle 5`.

## Main declarations

* `Papers.arxiv_2109_01277.exists_hasInducedCycle_five_le_of_not_isContained_cycleGraph_four`
* `Papers.arxiv_2109_01277.cycleGraphShift`, `Papers.arxiv_2109_01277.cycleGraphShift_apply`,
  `Papers.arxiv_2109_01277.cycleGraphShift_symm_apply`
* `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_five`
* `Papers.arxiv_2109_01277.not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight`

## Source correspondence

* `cycle.tex`:
  * Section 3, Lemma 3.1:
    `Papers.arxiv_2109_01277.exists_hasInducedCycle_five_le_of_not_isContained_cycleGraph_four`.
  * Section 3, Claim 3.2:
    `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_five` (via
    `Papers.arxiv_2109_01277.cycleGraphShift`).
  * Section 3, Claim 3.3:
    `Papers.arxiv_2109_01277.not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01277

open SimpleGraph

/-! ### 1. Induced Cycle of Length at Least Five (Lemma 3.1) -/

/-- Every finite $C_4$-free simple graph with minimum degree at least `3` contains an induced
cycle of length `k ≥ 5`. -/
theorem exists_hasInducedCycle_five_le_of_not_isContained_cycleGraph_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : 3 ≤ G.minDegree) (hnoC4 : ¬ cycleGraph 4 ⊑ G) :
    ∃ k : ℕ, 5 ≤ k ∧ G.HasInducedCycle k := by
  classical
  by_contra! hno5
  have hchord : G.IsChordal := by
    rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    intro m hm
    rw [← not_nonempty_iff, ← hasInducedCycle_iff]
    by_cases hm4 : m = 4
    · subst hm4
      exact fun h ↦ hnoC4 (cycleGraph_isContained_of_hasInducedCycle h)
    · exact hno5 m (by omega)
  have : Nonempty V := nonempty_of_one_le_minDegree (G := G) (Nat.le_trans (by decide) hdeg)
  obtain ⟨v, hv⟩ := hchord.exists_isSimplicial
  let s : Finset V := insert v (G.neighborFinset v)
  have hcl : G.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      mem_neighborFinset] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hb
    · exact ha.symm
    · exact (isSimplicial_iff.mp hv) ha hb hab
  have hcard : 4 ≤ s.card := by
    have hnot : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree]
    have hd := three_le_degree_of_three_le_minDegree hdeg v
    omega
  exact hnoC4 (isContained_cycleGraph_four_of_isNClique hcl hcard)

/-! ### 2. Rotational Shift on `cycleGraph` -/

/-- Rotational shift `k ↦ k + i` as a graph automorphism of `cycleGraph n`. -/
def cycleGraphShift {n : ℕ} (i : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun k := k + i
  invFun k := k - i
  left_inv k := by
    have : NeZero n := k.neZero
    exact add_sub_cancel_right k i
  right_inv k := by
    have : NeZero n := k.neZero
    exact sub_add_cancel k i
  map_rel_iff' {a b} := by
    have : NeZero n := a.neZero
    simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Evaluating `Papers.arxiv_2109_01277.cycleGraphShift` on a vertex index. -/
@[simp]
theorem cycleGraphShift_apply {n : ℕ} (i k : Fin n) :
    cycleGraphShift i k = k + i := rfl

/-- Evaluating the inverse of `Papers.arxiv_2109_01277.cycleGraphShift` on a vertex index. -/
@[simp]
theorem cycleGraphShift_symm_apply {n : ℕ} (i k : Fin n) :
    (cycleGraphShift i).symm k = k - i := rfl

/-! ### 3. Shared Cycle, Distinctness, and Neighbor-Extraction Helpers -/

private lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
  fun hvu ↦ h hvu.symm

private lemma not_adj_of_c4 {V : Type*} {G : SimpleGraph V} (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    {a b c d : V} (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ G.Adj a b :=
  fun hab ↦ hnoC4 (isContained_cycleGraph_four_of_adj hab hbc hcd hda hac hbd)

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

private lemma not_common_neighbor_of_c5_tuple {V : Type*} {H : SimpleGraph V}
    (hclaim : ∀ f : cycleGraph 5 ↪g H, ¬ ∃ w : V, H.Adj (f 0) w ∧ H.Adj (f 1) w)
    {v₀ v₁ v₂ v₃ v₄ w : V}
    (h01 : H.Adj v₀ v₁) (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃)
    (h34 : H.Adj v₃ v₄) (h40 : H.Adj v₄ v₀)
    (hn02 : ¬ H.Adj v₀ v₂) (hn03 : ¬ H.Adj v₀ v₃) (hn13 : ¬ H.Adj v₁ v₃)
    (hn14 : ¬ H.Adj v₁ v₄) (hn24 : ¬ H.Adj v₂ v₄)
    (hw0 : H.Adj v₀ w) (hw1 : H.Adj v₁ w) : False := by
  let f : Fin 5 → V
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have htwin : ∀ i j : Fin 5,
      (∀ k : Fin 5, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) → i = j := by decide
  have hn20 := not_adj_symm hn02
  have hn30 := not_adj_symm hn03
  have hn31 := not_adj_symm hn13
  have hn41 := not_adj_symm hn14
  have hn42 := not_adj_symm hn24
  have hadj : ∀ i j : Fin 5, H.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm, h34,
        h34.symm, h40, h40.symm, hn02, hn20, hn03, hn30, hn13, hn31, hn14, hn41, hn24, hn42,
        true_iff, false_iff] <;> decide
  exact hclaim ⟨⟨f, fun i j hij ↦ htwin i j fun k ↦ by rw [← hadj i k, ← hadj j k, hij]⟩,
    hadj _ _⟩ ⟨w, hw0, hw1⟩

/-! ### 4. Claim 3.2: Common Neighbors of Consecutive $C_5$ Vertices -/

private lemma claim21_case1_v9_p8_finish {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : V}
    (hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h26 : H.Adj v₂ v₆) (h67 : H.Adj v₆ v₇) (h47 : H.Adj v₄ v₇)
    (h78 : H.Adj v₇ v₈) (h89 : H.Adj v₈ v₉)
    (hn14 : ¬ H.Adj v₁ v₄) (hn24 : ¬ H.Adj v₂ v₄) (hn25 : ¬ H.Adj v₂ v₅)
    (hn17 : ¬ H.Adj v₁ v₇) (hn27 : ¬ H.Adj v₂ v₇) (hn57 : ¬ H.Adj v₅ v₇)
    (hn18 : ¬ H.Adj v₁ v₈) (hn28 : ¬ H.Adj v₂ v₈) (hn48 : ¬ H.Adj v₄ v₈)
    (hn58 : ¬ H.Adj v₅ v₈) (hn19 : ¬ H.Adj v₁ v₉) (hn29 : ¬ H.Adj v₂ v₉)
    (hn39 : ¬ H.Adj v₃ v₉) (hn49 : ¬ H.Adj v₄ v₉) (hn59 : ¬ H.Adj v₅ v₉)
    (hn69 : ¬ H.Adj v₆ v₉) (hn79 : ¬ H.Adj v₇ v₉) : False := by
  obtain ⟨w, h9w, hnw8, hw⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h89.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h.symm hn19, fun h ↦ absurd h.symm hn29,
        fun h ↦ absurd h.symm hn39, fun h ↦ absurd h.symm hn49,
        fun h ↦ absurd h.symm hn59, fun h ↦ absurd h.symm hn69,
        fun h ↦ absurd h.symm hn79, fun _ ↦ trivial, fun h ↦ absurd rfl h.ne⟩)
  have hnd10 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, w].Nodup := nodup_append_singleton hnd9 hw
  have hnw7 : ¬ H.Adj w v₇ :=
    not_adj_of_c4 hnoC4 h78 h89 h9w (ne_of_nodup hnd10 9 7) (ne_of_nodup hnd10 6 8)
  have hnw4 : ¬ H.Adj w v₄ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 3 2 1 5 6 7 8) h34.symm h23.symm h26 h67 h78 h89 h9w
  have hnw5 : ¬ H.Adj w v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 4 0 1 5 6 7 8) h51 h12 h26 h67 h78 h89 h9w
  have hnw1 : ¬ H.Adj w v₁ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 0 1 2 3 6 7 8) h12 h23 h34 h47 h78 h89 h9w
  have hnw2 : ¬ H.Adj w v₂ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 1 0 4 3 6 7 8) h12.symm h51.symm h45.symm h47 h78 h89 h9w
  exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
    (nodup8 hnd10 9 8 7 6 3 4 0 1) h9w.symm h89.symm h78.symm h47.symm h45 h51 h12
    hnw8 hnw7 hnw4 hnw5 hnw1 hnw2
    (not_adj_symm hn79) (not_adj_symm hn49) (not_adj_symm hn59)
    (not_adj_symm hn19) (not_adj_symm hn29)
    (not_adj_symm hn48) (not_adj_symm hn58) (not_adj_symm hn18) (not_adj_symm hn28)
    (not_adj_symm hn57) (not_adj_symm hn17) (not_adj_symm hn27)
    (not_adj_symm hn14) (not_adj_symm hn24) (not_adj_symm hn25) hfree

private lemma claim21_case1_v9_not_adj_one_to_six {V : Type*} {H : SimpleGraph V}
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : V}
    (hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h16 : H.Adj v₁ v₆) (h26 : H.Adj v₂ v₆) (h67 : H.Adj v₆ v₇)
    (h47 : H.Adj v₄ v₇) (h78 : H.Adj v₇ v₈) (h89 : H.Adj v₈ v₉) :
    ¬ H.Adj v₁ v₉ ∧ ¬ H.Adj v₂ v₉ ∧ ¬ H.Adj v₃ v₉ ∧
      ¬ H.Adj v₄ v₉ ∧ ¬ H.Adj v₅ v₉ ∧ ¬ H.Adj v₆ v₉ := by
  have hn19 : ¬ H.Adj v₁ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 0 5 1 2 3 6 7) h16 h26.symm h23 h34 h47 h78 h89)
  have hn29 : ¬ H.Adj v₂ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 1 5 0 4 3 6 7) h26 h16.symm h51.symm h45.symm h47 h78 h89)
  have hn39 : ¬ H.Adj v₃ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 2 1 0 4 3 6 7)
      h23.symm h12.symm h51.symm h45.symm h47 h78 h89)
  have hn49 : ¬ H.Adj v₄ v₉ :=
    not_adj_of_c4 hnoC4 h89.symm h78.symm h47.symm (ne_of_nodup hnd9 3 7) (ne_of_nodup hnd9 8 6)
  have hn59 : ¬ H.Adj v₅ v₉ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd9 8 4 3 2 1 5 6 7) h45.symm h34.symm h23.symm h26 h67 h78 h89)
  have hn69 : ¬ H.Adj v₆ v₉ :=
    not_adj_of_c4 hnoC4 h89.symm h78.symm h67.symm (ne_of_nodup hnd9 5 7) (ne_of_nodup hnd9 8 6)
  exact ⟨hn19, hn29, hn39, hn49, hn59, hn69⟩


private lemma claim21_subcase12b {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V}
    (hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h16 : H.Adj v₁ v₆) (h26 : H.Adj v₂ v₆)
    (h67 : H.Adj v₆ v₇) (h47 : H.Adj v₄ v₇) (h78 : H.Adj v₇ v₈) (hn68 : ¬ H.Adj v₆ v₈)
    (h48 : H.Adj v₄ v₈) (hn14 : ¬ H.Adj v₁ v₄) (hn24 : ¬ H.Adj v₂ v₄) (hn25 : ¬ H.Adj v₂ v₅)
    (hn56 : ¬ H.Adj v₅ v₆) (hn17 : ¬ H.Adj v₁ v₇) (hn57 : ¬ H.Adj v₅ v₇)
    (hn18 : ¬ H.Adj v₁ v₈) (hn28 : ¬ H.Adj v₂ v₈) (hn38 : ¬ H.Adj v₃ v₈)
    (hn58 : ¬ H.Adj v₅ v₈) : False := by
  obtain ⟨v₉, h89, hv9⟩ := exists_adj_notMem_list hdeg v₈ [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
    [v₇, v₄]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h.symm hn18, fun h ↦ absurd h.symm hn28,
        fun h ↦ absurd h.symm hn38, fun _ ↦ by simp, fun h ↦ absurd h.symm hn58,
        fun h ↦ absurd h.symm hn68, fun _ ↦ by simp, fun h ↦ absurd rfl h.ne⟩)
    (by simp)
  have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup := nodup_append_singleton hnd8 hv9
  obtain ⟨hn19, hn29, hn39, hn49, hn59, hn69⟩ :=
    claim21_case1_v9_not_adj_one_to_six hnoC4 hnoC8 hnd9 h12 h23 h34 h45 h51 h16 h26 h67 h47 h78 h89
  have hn97 : ¬ H.Adj v₉ v₇ :=
    not_adj_of_c4 hnoC4 h47.symm h48 h89 (ne_of_nodup hnd9 8 3) (ne_of_nodup hnd9 6 7)
  obtain ⟨v₁₀, h910, hn108, hv10⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h89.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h.symm hn19, fun h ↦ absurd h.symm hn29,
        fun h ↦ absurd h.symm hn39, fun h ↦ absurd h.symm hn49,
        fun h ↦ absurd h.symm hn59, fun h ↦ absurd h.symm hn69,
        fun h ↦ absurd h hn97, fun _ ↦ trivial, fun h ↦ absurd rfl h.ne⟩)
  have hnd10 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀].Nodup := nodup_append_singleton hnd9 hv10
  have hn101 : ¬ H.Adj v₁₀ v₁ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 0 1 2 3 6 7 8) h12 h23 h34 h47 h78 h89 h910
  have hn102 : ¬ H.Adj v₁₀ v₂ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 1 0 5 6 3 7 8) h12.symm h16 h67 h47.symm h48 h89 h910
  have hn103 : ¬ H.Adj v₁₀ v₃ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 2 1 0 5 6 7 8) h23.symm h12.symm h16 h67 h78 h89 h910
  have hn104 : ¬ H.Adj v₁₀ v₄ :=
    not_adj_of_c4 hnoC4 h48 h89 h910 (ne_of_nodup hnd10 9 7) (ne_of_nodup hnd10 3 8)
  have hn105 : ¬ H.Adj v₁₀ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 4 0 1 2 3 7 8) h51 h12 h23 h34 h48 h89 h910
  have hn106 : ¬ H.Adj v₁₀ v₆ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 9 5 1 2 3 6 7 8) h26.symm h23 h34 h47 h78 h89 h910
  have hn107 : ¬ H.Adj v₁₀ v₇ :=
    not_adj_of_c4 hnoC4 h78 h89 h910 (ne_of_nodup hnd10 9 7) (ne_of_nodup hnd10 6 8)
  obtain ⟨v₁₂, h1012, hn129, hv12⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h910.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h hn101, fun h ↦ absurd h hn102, fun h ↦ absurd h hn103,
        fun h ↦ absurd h hn104, fun h ↦ absurd h hn105, fun h ↦ absurd h hn106,
        fun h ↦ absurd h hn107, fun h ↦ absurd h hn108, fun _ ↦ trivial,
        fun h ↦ absurd rfl h.ne⟩)
  have hnd12 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₂].Nodup :=
    nodup_append_singleton hnd10 hv12
  have hn121 : ¬ H.Adj v₁₂ v₁ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd12 10 0 1 5 6 7 8 9) h12 h26 h67 h78 h89 h910 h1012
  have hn122 : ¬ H.Adj v₁₂ v₂ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd12 10 1 0 5 6 7 8 9) h12.symm h16 h67 h78 h89 h910 h1012
  have hn125 : ¬ H.Adj v₁₂ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd12 10 4 0 5 6 7 8 9) h51 h16 h67 h78 h89 h910 h1012
  have hn126 : ¬ H.Adj v₁₂ v₆ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd12 10 5 0 4 3 7 8 9)
      h16.symm h51.symm h45.symm h48 h89 h910 h1012
  have hn128 : ¬ H.Adj v₁₂ v₈ :=
    not_adj_of_c4 hnoC4 h89 h910 h1012 (ne_of_nodup hnd12 10 8) (ne_of_nodup hnd12 7 9)
  by_cases h127 : H.Adj v₁₂ v₇
  · have hn124 : ¬ H.Adj v₁₂ v₄ :=
      not_adj_of_c4 hnoC4 h48 h78.symm h127.symm (ne_of_nodup hnd12 10 7) (ne_of_nodup hnd12 3 6)
    exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd12 10 9 8 7 3 4 0 1) h1012.symm h910.symm h89.symm h48.symm h45 h51 h12
      hn129 hn128 hn124 hn125 hn121 hn122 hn108 hn104 hn105 hn101 hn102
      (not_adj_symm hn49) (not_adj_symm hn59) (not_adj_symm hn19) (not_adj_symm hn29)
      (not_adj_symm hn58) (not_adj_symm hn18) (not_adj_symm hn28)
      (not_adj_symm hn14) (not_adj_symm hn24) (not_adj_symm hn25) hfree
  · exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd12 10 9 8 7 6 5 0 4)
      h1012.symm h910.symm h89.symm h78.symm h67.symm h16.symm h51.symm
      hn129 hn128 h127 hn126 hn121 hn125 hn108 hn107 hn106 hn101 hn105
      hn97 (not_adj_symm hn69) (not_adj_symm hn19) (not_adj_symm hn59)
      (not_adj_symm hn68) (not_adj_symm hn18) (not_adj_symm hn58)
      (not_adj_symm hn17) (not_adj_symm hn57) (not_adj_symm hn56) hfree

private lemma claim21_case1 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h16 : H.Adj v₁ v₆) (h26 : H.Adj v₂ v₆)
    (h67 : H.Adj v₆ v₇) (h47 : H.Adj v₄ v₇)
    (hn14 : ¬ H.Adj v₁ v₄) (hn24 : ¬ H.Adj v₂ v₄) (hn25 : ¬ H.Adj v₂ v₅)
    (hn56 : ¬ H.Adj v₅ v₆)
    (hn17 : ¬ H.Adj v₁ v₇) (hn27 : ¬ H.Adj v₂ v₇) (hn37 : ¬ H.Adj v₃ v₇)
    (hn57 : ¬ H.Adj v₅ v₇) : False := by
  obtain ⟨v₈, h78, hv8⟩ := exists_adj_notMem_list hdeg v₇ [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
    [v₆, v₄]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h.symm hn17, fun h ↦ absurd h.symm hn27,
        fun h ↦ absurd h.symm hn37, fun _ ↦ by simp, fun h ↦ absurd h.symm hn57,
        fun _ ↦ by simp, fun h ↦ absurd rfl h.ne⟩)
    (by simp)
  have hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup := nodup_append_singleton hnd7 hv8
  have hn18 : ¬ H.Adj v₁ v₈ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd8 7 0 4 3 2 1 5 6)
      h51.symm h45.symm h34.symm h23.symm h26 h67 h78)
  have hn28 : ¬ H.Adj v₂ v₈ := not_adj_symm
    (not_adj_of_c8 hnoC8 (nodup8 hnd8 7 1 2 3 4 0 5 6) h23 h34 h45 h51 h16 h67 h78)
  have hn38 : ¬ H.Adj v₃ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h47.symm h34.symm (ne_of_nodup hnd8 2 6) (ne_of_nodup hnd8 7 3)
  have hn58 : ¬ H.Adj v₅ v₈ :=
    not_adj_of_c4 hnoC4 h78.symm h47.symm h45 (ne_of_nodup hnd8 4 6) (ne_of_nodup hnd8 7 3)
  by_cases h68 : H.Adj v₆ v₈
  · have hn48 : ¬ H.Adj v₄ v₈ :=
      not_adj_of_c4 hnoC4 h68.symm h67 h47.symm (ne_of_nodup hnd8 3 5) (ne_of_nodup hnd8 7 6)
    obtain ⟨v₉, h89, hv9⟩ := exists_adj_notMem_list hdeg v₈ [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
      [v₆, v₇]
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨fun h ↦ absurd h.symm hn18, fun h ↦ absurd h.symm hn28,
          fun h ↦ absurd h.symm hn38, fun h ↦ absurd h.symm hn48,
          fun h ↦ absurd h.symm hn58, fun _ ↦ by simp, fun _ ↦ by simp,
          fun h ↦ absurd rfl h.ne⟩) (by simp)
    have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup := nodup_append_singleton hnd8 hv9
    have hn19 : ¬ H.Adj v₁ v₉ :=
      not_adj_of_c4 hnoC4 h89.symm h68.symm h16.symm (ne_of_nodup hnd9 0 7) (ne_of_nodup hnd9 8 5)
    have hn29 : ¬ H.Adj v₂ v₉ :=
      not_adj_of_c4 hnoC4 h89.symm h68.symm h26.symm (ne_of_nodup hnd9 1 7) (ne_of_nodup hnd9 8 5)
    have hn39 : ¬ H.Adj v₃ v₉ :=
      not_adj_of_c8 hnoC8 (nodup8 hnd9 2 8 7 6 3 4 0 1) h89.symm h78.symm h47.symm h45 h51 h12 h23
    have hn49 : ¬ H.Adj v₄ v₉ :=
      not_adj_of_c4 hnoC4 h89.symm h78.symm h47.symm (ne_of_nodup hnd9 3 7) (ne_of_nodup hnd9 8 6)
    have hn59 : ¬ H.Adj v₅ v₉ :=
      not_adj_of_c8 hnoC8 (nodup8 hnd9 4 8 7 6 5 1 2 3)
        h89.symm h78.symm h67.symm h26.symm h23 h34 h45
    have hn69 : ¬ H.Adj v₆ v₉ :=
      not_adj_of_c4 hnoC4 h89.symm h78.symm h67.symm (ne_of_nodup hnd9 5 7) (ne_of_nodup hnd9 8 6)
    have hn79 : ¬ H.Adj v₇ v₉ :=
      not_adj_of_c4 hnoC4 h89.symm h68.symm h67 (ne_of_nodup hnd9 6 7) (ne_of_nodup hnd9 8 5)
    exact claim21_case1_v9_p8_finish hdeg hfree hnoC4 hnoC8 hnd9 h12 h23 h34 h45 h51 h26 h67 h47
      h78 h89 hn14 hn24 hn25 hn17 hn27 hn57 hn18 hn28 hn48 hn58 hn19 hn29 hn39 hn49 hn59 hn69 hn79
  · by_cases h48 : H.Adj v₄ v₈
    · exact claim21_subcase12b hdeg hfree hnoC4 hnoC8 hnd8 h12 h23 h34 h45 h51 h16 h26 h67 h47
        h78 h68 h48 hn14 hn24 hn25 hn56 hn17 hn57 hn18 hn28 hn38 hn58
    · obtain ⟨v₉, h89, hn97, hv9⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h78.symm
        [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨fun h ↦ absurd h.symm hn18, fun h ↦ absurd h.symm hn28,
            fun h ↦ absurd h.symm hn38, fun h ↦ absurd h.symm h48,
            fun h ↦ absurd h.symm hn58, fun h ↦ absurd h.symm h68,
            fun _ ↦ trivial, fun h ↦ absurd rfl h.ne⟩)
      have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].Nodup := nodup_append_singleton hnd8 hv9
      obtain ⟨hn19, hn29, hn39, hn49, hn59, hn69⟩ :=
        claim21_case1_v9_not_adj_one_to_six hnoC4 hnoC8 hnd9
          h12 h23 h34 h45 h51 h16 h26 h67 h47 h78 h89
      exact claim21_case1_v9_p8_finish hdeg hfree hnoC4 hnoC8 hnd9 h12 h23 h34 h45 h51 h26 h67 h47
        h78 h89 hn14 hn24 hn25 hn17 hn27 hn57 hn18 hn28 h48 hn58 hn19 hn29 hn39 hn49 hn59 hn69
        (not_adj_symm hn97)

private lemma claim21_case2 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h16 : H.Adj v₁ v₆) (h26 : H.Adj v₂ v₆) (h67 : H.Adj v₆ v₇)
    (hn13 : ¬ H.Adj v₁ v₃) (hn14 : ¬ H.Adj v₁ v₄) (hn24 : ¬ H.Adj v₂ v₄)
    (hn25 : ¬ H.Adj v₂ v₅) (hn35 : ¬ H.Adj v₃ v₅)
    (hn36 : ¬ H.Adj v₃ v₆) (hn46 : ¬ H.Adj v₄ v₆) (hn56 : ¬ H.Adj v₅ v₆)
    (hn17 : ¬ H.Adj v₁ v₇) (hn27 : ¬ H.Adj v₂ v₇) (hn37 : ¬ H.Adj v₃ v₇)
    (hn47 : ¬ H.Adj v₄ v₇) (hn57 : ¬ H.Adj v₅ v₇) : False := by
  let L7 := [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have hex8 : ∃ v₈ : V, H.Adj v₇ v₈ ∧ v₈ ∉ L7 ∧ ¬ H.Adj v₈ v₄ ∧ ¬ H.Adj v₈ v₆ := by
    obtain ⟨a, b, h7a, h7b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₇ L7 [v₆]
      (by
        simp only [L7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨fun h ↦ absurd h.symm hn17, fun h ↦ absurd h.symm hn27,
          fun h ↦ absurd h.symm hn37, fun h ↦ absurd h.symm hn47,
          fun h ↦ absurd h.symm hn57, fun _ ↦ by simp, fun h ↦ absurd rfl h.ne⟩)
      (by simp)
    have h46_step : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y → H.Adj v₇ x → H.Adj v₇ y →
        H.Adj y v₄ → ¬ H.Adj x v₄ ∧ ¬ H.Adj x v₆ := fun x y hxL hyL hxy h7x h7y hy4 ↦ by
      have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, x, y].Nodup :=
        nodup_append_pair hnd7 hxL hyL hxy
      exact ⟨not_adj_of_c4 hnoC4 hy4.symm h7y.symm h7x (ne_of_nodup hnd9 7 8)
          (ne_of_nodup hnd9 3 6),
        not_adj_of_c8 hnoC8 (nodup8 hnd9 7 5 1 0 4 3 8 6)
          h26.symm h12.symm h51.symm h45.symm hy4.symm h7y.symm h7x⟩
    by_cases ha4 : H.Adj a v₄
    · obtain ⟨hb4, hb6⟩ := h46_step b a hbL haL hab.symm h7b h7a ha4
      exact ⟨b, h7b, hbL, hb4, hb6⟩
    · by_cases hb4 : H.Adj b v₄
      · obtain ⟨ha4', ha6⟩ := h46_step a b haL hbL hab h7a h7b hb4
        exact ⟨a, h7a, haL, ha4', ha6⟩
      · by_cases ha6 : H.Adj a v₆
        · exact ⟨b, h7b, hbL, hb4,
            not_adj_of_c4 hnoC4 ha6.symm h7a.symm h7b hab.symm h67.ne⟩
        · exact ⟨a, h7a, haL, ha4, ha6⟩
  obtain ⟨v₈, h78, hv8, hn84, hn86⟩ := hex8
  have hnd8 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈].Nodup := nodup_append_singleton hnd7 hv8
  have hn81 : ¬ H.Adj v₈ v₁ :=
    not_adj_of_c4 hnoC4 h16 h67 h78 (ne_of_nodup hnd8 7 5) (ne_of_nodup hnd8 0 6)
  have hn82 : ¬ H.Adj v₈ v₂ :=
    not_adj_of_c4 hnoC4 h26 h67 h78 (ne_of_nodup hnd8 7 5) (ne_of_nodup hnd8 1 6)
  have hn83 : ¬ H.Adj v₈ v₃ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd8 7 2 3 4 0 1 5 6) h34 h45 h51 h12 h26 h67 h78
  have hn85 : ¬ H.Adj v₈ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd8 7 4 3 2 1 0 5 6)
      h45.symm h34.symm h23.symm h12.symm h16 h67 h78
  obtain ⟨v₁₀, h810, hn107, hv10⟩ := exists_adj_not_adj_notMem_list hdeg hnoC4 h78.symm
    [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h hn81, fun h ↦ absurd h hn82, fun h ↦ absurd h hn83,
        fun h ↦ absurd h hn84, fun h ↦ absurd h hn85, fun h ↦ absurd h hn86,
        fun _ ↦ trivial, fun h ↦ absurd rfl h.ne⟩)
  have hnd10 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₁₀].Nodup := nodup_append_singleton hnd8 hv10
  have hn103 : ¬ H.Adj v₁₀ v₃ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 8 2 3 4 0 5 6 7) h34 h45 h51 h16 h67 h78 h810
  have hn104 : ¬ H.Adj v₁₀ v₄ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 8 3 2 1 0 5 6 7) h34.symm h23.symm h12.symm h16 h67 h78 h810
  have hn105 : ¬ H.Adj v₁₀ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd10 8 4 3 2 1 5 6 7) h45.symm h34.symm h23.symm h26 h67 h78 h810
  have hn106 : ¬ H.Adj v₁₀ v₆ :=
    not_adj_of_c4 hnoC4 h67 h78 h810 (ne_of_nodup hnd10 8 6) (ne_of_nodup hnd10 5 7)
  by_cases h101 : H.Adj v₁₀ v₁
  · have hn102 : ¬ H.Adj v₁₀ v₂ :=
      not_adj_of_c4 hnoC4 h26 h16.symm h101.symm (ne_of_nodup hnd10 8 5) (ne_of_nodup hnd10 1 0)
    exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd10 8 7 6 5 1 2 3 4) h810.symm h78.symm h67.symm h26.symm h23 h34 h45
      hn107 hn106 hn102 hn103 hn104 hn105 hn86 hn82 hn83 hn84 hn85
      (not_adj_symm hn27) (not_adj_symm hn37) (not_adj_symm hn47) (not_adj_symm hn57)
      (not_adj_symm hn36) (not_adj_symm hn46) (not_adj_symm hn56) hn24 hn25 hn35 hfree
  · exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd10 8 7 6 5 0 4 3 2) h810.symm h78.symm h67.symm h16.symm h51.symm h45.symm h34.symm
      hn107 hn106 h101 hn105 hn104 hn103 hn86 hn81 hn85 hn84 hn83
      (not_adj_symm hn17) (not_adj_symm hn57) (not_adj_symm hn47) (not_adj_symm hn37)
      (not_adj_symm hn56) (not_adj_symm hn46) (not_adj_symm hn36)
      hn14 hn13 (not_adj_symm hn35) hfree

private lemma not_exists_common_neighbor_zero_one_cycleGraph_five {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) (f : cycleGraph 5 ↪g H) :
    ¬ ∃ w : V, H.Adj (f 0) w ∧ H.Adj (f 1) w := by
  rintro ⟨v₆, h16, h26⟩
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4
  have h12 : H.Adj v₁ v₂ := f.map_adj_iff.mpr (by decide)
  have h23 : H.Adj v₂ v₃ := f.map_adj_iff.mpr (by decide)
  have h34 : H.Adj v₃ v₄ := f.map_adj_iff.mpr (by decide)
  have h45 : H.Adj v₄ v₅ := f.map_adj_iff.mpr (by decide)
  have h51 : H.Adj v₅ v₁ := f.map_adj_iff.mpr (by decide)
  have hn13 : ¬ H.Adj v₁ v₃ := mt f.map_adj_iff.mp (by decide)
  have hn14 : ¬ H.Adj v₁ v₄ := mt f.map_adj_iff.mp (by decide)
  have hn24 : ¬ H.Adj v₂ v₄ := mt f.map_adj_iff.mp (by decide)
  have hn25 : ¬ H.Adj v₂ v₅ := mt f.map_adj_iff.mp (by decide)
  have hn35 : ¬ H.Adj v₃ v₅ := mt f.map_adj_iff.mp (by decide)
  have hnd5 : [v₁, v₂, v₃, v₄, v₅].Nodup := by simp [v₁, v₂, v₃, v₄, v₅]
  have hv6 : v₆ ∉ [v₁, v₂, v₃, v₄, v₅] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h16.ne', h26.ne', fun h ↦ hn13 (h ▸ h16), fun h ↦ hn14 (h ▸ h16),
      fun h ↦ hn25 (h ▸ h26)⟩
  have hnd6 : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := nodup_append_singleton hnd5 hv6
  have hn36 : ¬ H.Adj v₃ v₆ :=
    not_adj_of_c4 hnoC4 h16.symm h12 h23 (ne_of_nodup hnd6 2 0) (ne_of_nodup hnd6 5 1)
  have hn46 : ¬ H.Adj v₄ v₆ :=
    not_adj_of_c4 hnoC4 h16.symm h51.symm h45.symm (ne_of_nodup hnd6 3 0) (ne_of_nodup hnd6 5 4)
  have hn56 : ¬ H.Adj v₅ v₆ :=
    not_adj_of_c4 hnoC4 h26.symm h12.symm h51.symm (ne_of_nodup hnd6 4 1) (ne_of_nodup hnd6 5 0)
  obtain ⟨v₇, h67, hv7⟩ := exists_adj_notMem_list hdeg v₆ [v₁, v₂, v₃, v₄, v₅, v₆] [v₁, v₂]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun h ↦ absurd h.symm hn36,
        fun h ↦ absurd h.symm hn46, fun h ↦ absurd h.symm hn56, fun h ↦ absurd rfl h.ne⟩) (by simp)
  have hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := nodup_append_singleton hnd6 hv7
  have hn17 : ¬ H.Adj v₁ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h26.symm h12.symm (ne_of_nodup hnd7 0 5) (ne_of_nodup hnd7 6 1)
  have hn27 : ¬ H.Adj v₂ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h16.symm h12 (ne_of_nodup hnd7 1 5) (ne_of_nodup hnd7 6 0)
  have hn37 : ¬ H.Adj v₃ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h26.symm h23 (ne_of_nodup hnd7 2 5) (ne_of_nodup hnd7 6 1)
  have hn57 : ¬ H.Adj v₅ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h16.symm h51.symm (ne_of_nodup hnd7 4 5) (ne_of_nodup hnd7 6 0)
  by_cases h47 : H.Adj v₄ v₇
  · exact claim21_case1 hdeg hfree hnoC4 hnoC8 hnd7 h12 h23 h34 h45 h51 h16 h26 h67 h47
      hn14 hn24 hn25 hn56 hn17 hn27 hn37 hn57
  · exact claim21_case2 hdeg hfree hnoC4 hnoC8 hnd7 h12 h23 h34 h45 h51 h16 h26 h67
      hn13 hn14 hn24 hn25 hn35 hn36 hn46 hn56 hn17 hn27 hn37 h47 hn57

/-- In a finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3`, no two
consecutive vertices on an induced $5$-cycle share a common neighbor. -/
theorem not_exists_common_neighbor_consec_cycleGraph_five
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H)
    (f : cycleGraph 5 ↪g H) {i j : Fin 5} (hij : (cycleGraph 5).Adj i j) :
    ¬ ∃ w : V, H.Adj (f i) w ∧ H.Adj (f j) w := by
  rintro ⟨w, hwi, hwj⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · exact not_exists_common_neighbor_zero_one_cycleGraph_five hdeg hfree hnoC4 hnoC8
      (f.comp (cycleGraphShift i).toEmbedding)
      ⟨w, by simpa using hwi, by simpa [add_comm] using hwj⟩
  · exact not_exists_common_neighbor_zero_one_cycleGraph_five hdeg hfree hnoC4 hnoC8
      (f.comp (cycleGraphShift j).toEmbedding)
      ⟨w, by simpa using hwj, by simpa [add_comm] using hwi⟩

/-! ### 5. Claim 3.3: Exclusion of Induced $5$-Cycles -/

private lemma claim22_choose_v7 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    (hfree : H.IsInducedSubgraphFree (pathGraph 8)) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) (f : cycleGraph 5 ↪g H) {v₆ : V}
    (hnd6 : [f 0, f 1, f 2, f 3, f 4, v₆].Nodup)
    (h16 : H.Adj (f 0) v₆) (hn26 : ¬ H.Adj (f 1) v₆) (hn36 : ¬ H.Adj (f 2) v₆)
    (hn46 : ¬ H.Adj (f 3) v₆) (hn56 : ¬ H.Adj (f 4) v₆) :
    ∃ v₇ : V, H.Adj v₆ v₇ ∧ v₇ ∉ [f 0, f 1, f 2, f 3, f 4, v₆] ∧
      ¬ H.Adj v₇ (f 0) ∧ ¬ H.Adj v₇ (f 2) ∧ ¬ H.Adj v₇ (f 3) := by
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4
  have h12 : H.Adj v₁ v₂ := f.map_adj_iff.mpr (by decide)
  have h23 : H.Adj v₂ v₃ := f.map_adj_iff.mpr (by decide)
  have h45 : H.Adj v₄ v₅ := f.map_adj_iff.mpr (by decide)
  have h51 : H.Adj v₅ v₁ := f.map_adj_iff.mpr (by decide)
  have hn13 : ¬ H.Adj v₁ v₃ := mt f.map_adj_iff.mp (by decide)
  have hn14 : ¬ H.Adj v₁ v₄ := mt f.map_adj_iff.mp (by decide)
  have hclaim21 := not_exists_common_neighbor_zero_one_cycleGraph_five hdeg hfree hnoC4 hnoC8
  have hconsec : ∀ {i j : Fin 5}, (cycleGraph 5).Adj i j →
      ¬ ∃ w : V, H.Adj (f i) w ∧ H.Adj (f j) w :=
    fun hij ↦ not_exists_common_neighbor_consec_cycleGraph_five hdeg hfree hnoC4 hnoC8 f hij
  let L6 := [v₁, v₂, v₃, v₄, v₅, v₆]
  obtain ⟨a, b, h6a, h6b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₆ L6 [v₁]
    (by
      simp only [L6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ by simp, fun h ↦ absurd h.symm hn26, fun h ↦ absurd h.symm hn36,
        fun h ↦ absurd h.symm hn46, fun h ↦ absurd h.symm hn56, fun h ↦ absurd rfl h.ne⟩)
    (by simp)
  have hnd_pair : ∀ x y : V, x ∉ L6 → y ∉ L6 → x ≠ y →
      [v₁, v₂, v₃, v₄, v₅, v₆, x, y].Nodup := fun x y hxL hyL hxy ↦
    nodup_append_pair hnd6 hxL hyL hxy
  have no_both : ∀ p : V, p ≠ v₆ → H.Adj a p → H.Adj b p → False := fun p hp6 hap hbp ↦
    not_adj_of_c4 hnoC4 h6b hbp hap.symm hab hp6.symm h6a.symm
  have step34 : ∀ x y : V, x ∉ L6 → y ∉ L6 → x ≠ y → H.Adj v₆ x → H.Adj v₆ y →
      H.Adj x v₃ → H.Adj y v₄ → False := fun x y hxL hyL hxy h6x h6y hx3 hy4 ↦
    not_adj_of_c8 hnoC8 (nodup8 (hnd_pair x y hxL hyL hxy) 7 5 6 2 1 0 4 3)
      h6x hx3 h23.symm h12.symm h51.symm h45.symm hy4.symm h6y.symm
  have step13 : ∀ x y : V, x ∉ L6 → y ∉ L6 → x ≠ y → H.Adj v₆ x → H.Adj v₆ y →
      H.Adj x v₁ → H.Adj y v₃ → False := fun x y hxL hyL hxy h6x h6y hx1 hy3 ↦ by
    have hn1y : ¬ H.Adj v₁ y := not_adj_of_c4 hnoC4 h6y.symm h6x hx1
      (ne_of_nodup (hnd_pair x y hxL hyL hxy) 0 5) (ne_of_nodup (hnd_pair x y hxL hyL hxy) 7 6)
    have hn2y : ¬ H.Adj v₂ y := fun h2y ↦
      hconsec (by decide : (cycleGraph 5).Adj 1 2) ⟨y, h2y, hy3.symm⟩
    exact not_common_neighbor_of_c5_tuple hclaim21 h16 h6y hy3 h23.symm h12.symm
      hn1y hn13 (not_adj_symm hn36) (not_adj_symm hn26) (not_adj_symm hn2y) hx1.symm h6x
  have step14 : ∀ x y : V, x ∉ L6 → y ∉ L6 → x ≠ y → H.Adj v₆ x → H.Adj v₆ y →
      H.Adj x v₁ → H.Adj y v₄ → False := fun x y hxL hyL hxy h6x h6y hx1 hy4 ↦ by
    have hn1y : ¬ H.Adj v₁ y := not_adj_of_c4 hnoC4 h6y.symm h6x hx1
      (ne_of_nodup (hnd_pair x y hxL hyL hxy) 0 5) (ne_of_nodup (hnd_pair x y hxL hyL hxy) 7 6)
    have hn5y : ¬ H.Adj v₅ y := fun h5y ↦
      hconsec (by decide : (cycleGraph 5).Adj 3 4) ⟨y, hy4.symm, h5y⟩
    exact not_common_neighbor_of_c5_tuple hclaim21 h16 h6y hy4 h45 h51
      hn1y hn14 (not_adj_symm hn46) (not_adj_symm hn56) (not_adj_symm hn5y) hx1.symm h6x
  by_contra! hbad
  have ha_hit : H.Adj a v₁ ∨ H.Adj a v₃ ∨ H.Adj a v₄ := by have := hbad a h6a haL; tauto
  have hb_hit : H.Adj b v₁ ∨ H.Adj b v₃ ∨ H.Adj b v₄ := by have := hbad b h6b hbL; tauto
  rcases ha_hit with ha1 | ha3 | ha4 <;> rcases hb_hit with hb1 | hb3 | hb4
  · exact no_both v₁ (ne_of_nodup hnd6 0 5) ha1 hb1
  · exact step13 a b haL hbL hab h6a h6b ha1 hb3
  · exact step14 a b haL hbL hab h6a h6b ha1 hb4
  · exact step13 b a hbL haL hab.symm h6b h6a hb1 ha3
  · exact no_both v₃ (ne_of_nodup hnd6 2 5) ha3 hb3
  · exact step34 a b haL hbL hab h6a h6b ha3 hb4
  · exact step14 b a hbL haL hab.symm h6b h6a hb1 ha4
  · exact step34 b a hbL haL hab.symm h6b h6a hb3 ha4
  · exact no_both v₄ (ne_of_nodup hnd6 3 5) ha4 hb4

private lemma claim22_choose_v9 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (hnoC4 : ¬ cycleGraph 4 ⊑ H)
    (hnoC8 : ¬ cycleGraph 8 ⊑ H) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h12 : H.Adj v₁ v₂) (h23 : H.Adj v₂ v₃) (h34 : H.Adj v₃ v₄) (h45 : H.Adj v₄ v₅)
    (h51 : H.Adj v₅ v₁) (h16 : H.Adj v₁ v₆)
    (hn71 : ¬ H.Adj v₇ v₁) (hn27 : ¬ H.Adj v₂ v₇) (hn73 : ¬ H.Adj v₇ v₃)
    (hn74 : ¬ H.Adj v₇ v₄) (hn57 : ¬ H.Adj v₅ v₇) :
    ∃ v₉ : V, H.Adj v₇ v₉ ∧ v₉ ∉ [v₁, v₂, v₃, v₄, v₅, v₆, v₇] ∧
      ¬ H.Adj v₉ v₆ ∧ ¬ H.Adj v₉ v₃ ∧ ¬ H.Adj v₉ v₄ := by
  let L7 := [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  obtain ⟨a, b, h7a, h7b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₇ L7 [v₆]
    (by
      simp only [L7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd h hn71, fun h ↦ absurd h.symm hn27, fun h ↦ absurd h hn73,
        fun h ↦ absurd h hn74, fun h ↦ absurd h.symm hn57, fun _ ↦ by simp,
        fun h ↦ absurd rfl h.ne⟩) (by simp)
  have hnd_pair : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y →
      [v₁, v₂, v₃, v₄, v₅, v₆, v₇, x, y].Nodup := fun x y hxL hyL hxy ↦
    nodup_append_pair hnd7 hxL hyL hxy
  have no_both : ∀ p : V, p ≠ v₇ → H.Adj a p → H.Adj b p → False := fun p hp7 hap hbp ↦
    not_adj_of_c4 hnoC4 h7b hbp hap.symm hab hp7.symm h7a.symm
  have step63 : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y → H.Adj v₇ x → H.Adj v₇ y →
      H.Adj x v₆ → H.Adj y v₃ → False := fun x y hxL hyL hxy h7x h7y hx6 hy3 ↦
    not_adj_of_c8 hnoC8 (nodup8 (hnd_pair x y hxL hyL hxy) 8 6 7 5 0 4 3 2)
      h7x hx6 h16.symm h51.symm h45.symm h34.symm hy3.symm h7y.symm
  have step64 : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y → H.Adj v₇ x → H.Adj v₇ y →
      H.Adj x v₆ → H.Adj y v₄ → False := fun x y hxL hyL hxy h7x h7y hx6 hy4 ↦
    not_adj_of_c8 hnoC8 (nodup8 (hnd_pair x y hxL hyL hxy) 8 6 7 5 0 1 2 3)
      h7x hx6 h16.symm h12 h23 h34 hy4.symm h7y.symm
  have step34 : ∀ x y : V, x ∉ L7 → y ∉ L7 → x ≠ y → H.Adj v₇ x → H.Adj v₇ y →
      H.Adj x v₃ → H.Adj y v₄ → False := fun x y hxL hyL hxy h7x h7y hx3 hy4 ↦
    not_adj_of_c8 hnoC8 (nodup8 (hnd_pair x y hxL hyL hxy) 8 6 7 2 1 0 4 3)
      h7x hx3 h23.symm h12.symm h51.symm h45.symm hy4.symm h7y.symm
  by_contra! hbad
  have ha_hit : H.Adj a v₆ ∨ H.Adj a v₃ ∨ H.Adj a v₄ := by have := hbad a h7a haL; tauto
  have hb_hit : H.Adj b v₆ ∨ H.Adj b v₃ ∨ H.Adj b v₄ := by have := hbad b h7b hbL; tauto
  rcases ha_hit with ha6 | ha3 | ha4 <;> rcases hb_hit with hb6 | hb3 | hb4
  · exact no_both v₆ (ne_of_nodup hnd7 5 6) ha6 hb6
  · exact step63 a b haL hbL hab h7a h7b ha6 hb3
  · exact step64 a b haL hbL hab h7a h7b ha6 hb4
  · exact step63 b a hbL haL hab.symm h7b h7a hb6 ha3
  · exact no_both v₃ (ne_of_nodup hnd7 2 6) ha3 hb3
  · exact step34 a b haL hbL hab h7a h7b ha3 hb4
  · exact step64 b a hbL haL hab.symm h7b h7a hb6 ha4
  · exact step34 b a hbL haL hab.symm h7b h7a hb3 ha4
  · exact no_both v₄ (ne_of_nodup hnd7 3 6) ha4 hb4

/-- Every finite $\{P_8, C_4, C_8\}$-free simple graph with minimum degree at least `3` has no
induced $5$-cycle. -/
theorem not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : 3 ≤ H.minDegree) (hfree : H.IsInducedSubgraphFree (pathGraph 8))
    (hnoC4 : ¬ cycleGraph 4 ⊑ H) (hnoC8 : ¬ cycleGraph 8 ⊑ H) :
    ¬ H.HasInducedCycle 5 := by
  intro h5
  obtain ⟨f⟩ := (hasInducedCycle_iff H 5).mp h5
  have hclaim21 := not_exists_common_neighbor_zero_one_cycleGraph_five hdeg hfree hnoC4 hnoC8
  have hconsec : ∀ {i j : Fin 5}, (cycleGraph 5).Adj i j →
      ¬ ∃ w : V, H.Adj (f i) w ∧ H.Adj (f j) w :=
    fun hij ↦ not_exists_common_neighbor_consec_cycleGraph_five hdeg hfree hnoC4 hnoC8 f hij
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4
  have h12 : H.Adj v₁ v₂ := f.map_adj_iff.mpr (by decide)
  have h23 : H.Adj v₂ v₃ := f.map_adj_iff.mpr (by decide)
  have h34 : H.Adj v₃ v₄ := f.map_adj_iff.mpr (by decide)
  have h45 : H.Adj v₄ v₅ := f.map_adj_iff.mpr (by decide)
  have h51 : H.Adj v₅ v₁ := f.map_adj_iff.mpr (by decide)
  have hn13 : ¬ H.Adj v₁ v₃ := mt f.map_adj_iff.mp (by decide)
  have hn14 : ¬ H.Adj v₁ v₄ := mt f.map_adj_iff.mp (by decide)
  have hn24 : ¬ H.Adj v₂ v₄ := mt f.map_adj_iff.mp (by decide)
  have hn35 : ¬ H.Adj v₃ v₅ := mt f.map_adj_iff.mp (by decide)
  have hnd5 : [v₁, v₂, v₃, v₄, v₅].Nodup := by simp [v₁, v₂, v₃, v₄, v₅]
  obtain ⟨v₆, h16, hv6⟩ := exists_adj_notMem_list hdeg v₁ [v₁, v₂, v₃, v₄, v₅] [v₂, v₅]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ absurd rfl h.ne, fun _ ↦ by simp, fun h ↦ absurd h hn13,
        fun h ↦ absurd h hn14, fun _ ↦ by simp⟩)
    (by simp)
  have hnd6 : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := nodup_append_singleton hnd5 hv6
  have hn26 : ¬ H.Adj v₂ v₆ := fun h26 ↦ hconsec (by decide : (cycleGraph 5).Adj 0 1) ⟨v₆, h16, h26⟩
  have hn56 : ¬ H.Adj v₅ v₆ := fun h56 ↦ hconsec (by decide : (cycleGraph 5).Adj 0 4) ⟨v₆, h16, h56⟩
  have hn36 : ¬ H.Adj v₃ v₆ :=
    not_adj_of_c4 hnoC4 h16.symm h12 h23 (ne_of_nodup hnd6 2 0) (ne_of_nodup hnd6 5 1)
  have hn46 : ¬ H.Adj v₄ v₆ :=
    not_adj_of_c4 hnoC4 h16.symm h51.symm h45.symm (ne_of_nodup hnd6 3 0) (ne_of_nodup hnd6 5 4)
  obtain ⟨v₇, h67, hv7, hn71, hn73, hn74⟩ :=
    claim22_choose_v7 hdeg hfree hnoC4 hnoC8 f hnd6 h16 hn26 hn36 hn46 hn56
  have hnd7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := nodup_append_singleton hnd6 hv7
  have hn27 : ¬ H.Adj v₂ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h16.symm h12 (ne_of_nodup hnd7 1 5) (ne_of_nodup hnd7 6 0)
  have hn57 : ¬ H.Adj v₅ v₇ :=
    not_adj_of_c4 hnoC4 h67.symm h16.symm h51.symm (ne_of_nodup hnd7 4 5) (ne_of_nodup hnd7 6 0)
  obtain ⟨v₉, h79, hv9, hn96, hn93, hn94⟩ :=
    claim22_choose_v9 hdeg hnoC4 hnoC8 hnd7 h12 h23 h34 h45 h51 h16 hn71 hn27 hn73 hn74 hn57
  have hnd79 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₉].Nodup := nodup_append_singleton hnd7 hv9
  have hn91 : ¬ H.Adj v₉ v₁ :=
    not_adj_of_c4 hnoC4 h16 h67 h79 (ne_of_nodup hnd79 7 5) (ne_of_nodup hnd79 0 6)
  have hn92 : ¬ H.Adj v₉ v₂ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd79 7 1 2 3 4 0 5 6) h23 h34 h45 h51 h16 h67 h79
  have hn95 : ¬ H.Adj v₉ v₅ :=
    not_adj_of_c8 hnoC8 (nodup8 hnd79 7 4 3 2 1 0 5 6)
      h45.symm h34.symm h23.symm h12.symm h16 h67 h79
  let L79 := [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₉]
  have h634_of_v9 : ∀ w : V, w ∉ L79 → H.Adj v₉ w →
      ¬ H.Adj w v₆ ∧ ¬ H.Adj w v₃ ∧ ¬ H.Adj w v₄ := fun w hwL h9w ↦ by
    have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₉, w].Nodup := nodup_append_singleton hnd79 hwL
    exact ⟨not_adj_of_c4 hnoC4 h67 h79 h9w (ne_of_nodup hnd9 8 6) (ne_of_nodup hnd9 5 7),
      not_adj_of_c8 hnoC8 (nodup8 hnd9 8 2 3 4 0 5 6 7) h34 h45 h51 h16 h67 h79 h9w,
      not_adj_of_c8 hnoC8 (nodup8 hnd9 8 3 2 1 0 5 6 7)
        h34.symm h23.symm h12.symm h16 h67 h79 h9w⟩
  have hex11 : ∃ v₁₁ : V, H.Adj v₉ v₁₁ ∧ v₁₁ ∉ L79 ∧ ¬ H.Adj v₁₁ v₇ ∧ ¬ H.Adj v₁₁ v₁ := by
    obtain ⟨a, b, h9a, h9b, hab, haL, hbL⟩ := exists_two_adj_notMem_list hdeg v₉ L79 [v₇]
      (by
        simp only [L79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨fun h ↦ absurd h hn91, fun h ↦ absurd h hn92, fun h ↦ absurd h hn93,
          fun h ↦ absurd h hn94, fun h ↦ absurd h hn95, fun h ↦ absurd h hn96,
          fun _ ↦ by simp, fun h ↦ absurd rfl h.ne⟩) (by simp)
    have no_both : ∀ p : V, p ≠ v₉ → H.Adj a p → H.Adj b p → False := fun p hp9 hap hbp ↦
      not_adj_of_c4 hnoC4 h9b hbp hap.symm hab hp9.symm h9a.symm
    have step17 : ∀ x y : V, x ∉ L79 → y ∉ L79 → x ≠ y → H.Adj v₉ x → H.Adj v₉ y →
        H.Adj x v₁ → H.Adj y v₇ → False := fun x y hxL _ hxy h9x h9y hx1 hy7 ↦ by
      have hnx7 : ¬ H.Adj x v₇ :=
        not_adj_of_c4 hnoC4 hy7.symm h9y.symm h9x hxy (ne_of_nodup hnd79 6 7)
      have hnx6 : ¬ H.Adj x v₆ := (h634_of_v9 x hxL h9x).1
      exact not_common_neighbor_of_c5_tuple hclaim21 h79 h9x hx1 h16 h67
        (not_adj_symm hnx7) hn71 hn91 hn96 hnx6 hy7.symm h9y
    by_contra! hbad
    have ha_hit : H.Adj a v₇ ∨ H.Adj a v₁ := by have := hbad a h9a haL; tauto
    have hb_hit : H.Adj b v₇ ∨ H.Adj b v₁ := by have := hbad b h9b hbL; tauto
    rcases ha_hit with ha7 | ha1 <;> rcases hb_hit with hb7 | hb1
    · exact no_both v₇ (ne_of_nodup hnd79 6 7) ha7 hb7
    · exact step17 b a hbL haL hab.symm h9b h9a hb1 ha7
    · exact step17 a b haL hbL hab h9a h9b ha1 hb7
    · exact no_both v₁ (ne_of_nodup hnd79 0 7) ha1 hb1
  obtain ⟨v₁₁, h911, hv11, hn117, hn111⟩ := hex11
  obtain ⟨hn116, hn113, hn114⟩ := h634_of_v9 v₁₁ hv11 h911
  have hnd9 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₉, v₁₁].Nodup := nodup_append_singleton hnd79 hv11
  by_cases h115 : H.Adj v₁₁ v₅
  · have hn112 : ¬ H.Adj v₁₁ v₂ :=
      not_adj_of_c4 hnoC4 h12.symm h51.symm h115.symm (ne_of_nodup hnd9 8 0) (ne_of_nodup hnd9 1 4)
    exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd9 8 7 6 5 0 1 2 3) h911.symm h79.symm h67.symm h16.symm h12 h23 h34
      hn117 hn116 hn111 hn112 hn113 hn114 hn96 hn91 hn92 hn93 hn94
      hn71 (not_adj_symm hn27) hn73 hn74
      (not_adj_symm hn26) (not_adj_symm hn36) (not_adj_symm hn46) hn13 hn14 hn24 hfree
  · exact not_isInducedSubgraphFree_pathGraph_eight_of_adj
      (nodup8 hnd9 8 7 6 5 0 4 3 2) h911.symm h79.symm h67.symm h16.symm h51.symm h45.symm h34.symm
      hn117 hn116 hn111 h115 hn114 hn113 hn96 hn91 hn95 hn94 hn93
      hn71 (not_adj_symm hn57) hn74 hn73
      (not_adj_symm hn56) (not_adj_symm hn46) (not_adj_symm hn36)
      hn14 hn13 (not_adj_symm hn35) hfree

end Papers.arxiv_2109_01277
