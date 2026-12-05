module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Deviation estimates for
Eulerian edit numbers of random graphs", arXiv:2103.00770 (v1), https://arxiv.org/abs/2103.00770.
Original paper copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2103_00770.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Deterministic Eulerian Edit, Extension, and Reduction Bounds

This module proves deterministic formulas and two-sided bounds for Eulerian edit, extension, and
reduction numbers under structural common-neighbor and connectedness conditions, together with an
explicit six-vertex counterexample showing that the single-common-neighbor condition does not keep
the intermediate graph connected during the second phase of the reduction construction.

## Main declarations

- **Exact edit formula**: `Papers.arxiv_2103_00770.eulerianEditNum_eq_half_oddDegreeCount` and
  `Papers.arxiv_2103_00770.edgeEulerianEditNum_eq_half_oddDegreeCount`.
- **Extension bounds**: `Papers.arxiv_2103_00770.eulerianExtNum_bounds_of_events` and
  `Papers.arxiv_2103_00770.edgeEulerianExtNum_bounds_of_events`.
- **Reduction bounds**: `Papers.arxiv_2103_00770.eulerianRedNum_bounds_of_events` and
  `Papers.arxiv_2103_00770.edgeEulerianRedNum_bounds_of_events`.
- **Six-vertex reduction-step counterexample**:
  `Papers.arxiv_2103_00770.reductionStepCounterexample` and
  `Papers.arxiv_2103_00770.reductionStepCounterexample_disproves_single_common_neighbor_step`.

## Source correspondence

- `thm_proof` (`e_edit_def`, `e_one_est`):
  `Papers.arxiv_2103_00770.eulerianEditNum_eq_half_oddDegreeCount`,
  `Papers.arxiv_2103_00770.edgeEulerianEditNum_eq_half_oddDegreeCount`.
- `thm_proof` (`e_ext_def`, `e_two_est`):
  `Papers.arxiv_2103_00770.eulerianExtNum_bounds_of_events`,
  `Papers.arxiv_2103_00770.edgeEulerianExtNum_bounds_of_events`.
- `thm_proof` (`e_red_def`, `e_three_est`):
  `Papers.arxiv_2103_00770.eulerianRedNum_bounds_of_events`,
  `Papers.arxiv_2103_00770.edgeEulerianRedNum_bounds_of_events`.

## Formalization Notes

- In Section 3 (`thm_proof`, estimate for reduction), after deleting a maximal matching `M₁` on the
  odd-degree vertices to obtain `F_mod`, the proof claims that if `w₁, w₂` lie in the remaining
  independent set `I` with common neighbor `s₁₂` in `H`, then a common neighbor `b₁ ∉ I` of `w₁`
  and `s₁₂` in `H` retains both edges `{w₁, b₁}` and `{b₁, s₁₂}` in
  `F_new = F_mod \ {{w₁, s₁₂}, {w₂, s₁₂}}`. Because `b₁, s₁₂ ∉ I`, the edge `{b₁, s₁₂}` may
  already have been deleted in `M₁`. `Papers.arxiv_2103_00770.reductionStepCounterexample`
  exhibits a connected `6`-vertex graph satisfying all event hypotheses on which `F_new` is
  disconnected; assuming at least two common neighbors
  (`Papers.arxiv_2103_00770.twoCommonNeighborsEvent`) restores connectedness because
  `M₁` is a matching and can contain at most one of `{b₁, s₁₂}` and `{b₂, s₁₂}`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00770

open SimpleGraph

open scoped symmDiff

section Helpers

private def IsVertexDisjointEdgeFinset {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

private lemma reachable_of_adj_reachable {V : Type*} {G H : SimpleGraph V}
    (hadj : ∀ ⦃x y : V⦄, G.Adj x y → H.Reachable x y) {u v : V} (hr : G.Reachable u v) :
    H.Reachable u v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (hadj h).trans ih

private lemma connected_of_adj_reachable {V : Type*} {G H : SimpleGraph V}
    (hcon : G.Connected) (hadj : ∀ ⦃x y : V⦄, G.Adj x y → H.Reachable x y) :
    H.Connected :=
  { preconnected := fun u v ↦ reachable_of_adj_reachable hadj (hcon u v)
    nonempty := hcon.nonempty }

private def oddFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun v : V ↦ Odd (G.degree v)

private lemma oddFinset_card_and_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (oddFinset G).card = oddDegreeCount G ∧ Even (oddFinset G).card ∧
      ∀ v : V, v ∈ oddFinset G ↔ Odd (G.degree v) := by
  have hcard : (oddFinset G).card = oddDegreeCount G := (oddDegreeCount_eq_card_filter G).symm
  refine ⟨hcard, hcard ▸ even_oddDegreeCount G, fun v ↦ ?_⟩
  simp [oddFinset]

private lemma degree_symmDiff_parity {V : Type*} [Fintype V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    [DecidableRel (G ∆ F).Adj] (v : V) :
    Even ((G ∆ F).degree v) ↔ (Odd (G.degree v) ↔ Odd (F.degree v)) := by
  classical
  have hpart1 : G.neighborFinset v =
      (G.neighborFinset v \ F.neighborFinset v) ∪ (G.neighborFinset v ∩ F.neighborFinset v) :=
    (Finset.sdiff_union_inter _ _).symm
  have hdisj1 : Disjoint (G.neighborFinset v \ F.neighborFinset v)
      (G.neighborFinset v ∩ F.neighborFinset v) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hcardG : G.degree v =
      (G.neighborFinset v \ F.neighborFinset v).card +
        (G.neighborFinset v ∩ F.neighborFinset v).card := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj1, ← hpart1]
  have hpart2 : F.neighborFinset v =
      (F.neighborFinset v \ G.neighborFinset v) ∪ (G.neighborFinset v ∩ F.neighborFinset v) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter _ _).symm
  have hdisj2 : Disjoint (F.neighborFinset v \ G.neighborFinset v)
      (G.neighborFinset v ∩ F.neighborFinset v) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hcardF : F.degree v =
      (F.neighborFinset v \ G.neighborFinset v).card +
        (G.neighborFinset v ∩ F.neighborFinset v).card := by
    rw [← F.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj2, ← hpart2]
  have hsymm : (G ∆ F).neighborFinset v =
      (G.neighborFinset v \ F.neighborFinset v) ∪ (F.neighborFinset v \ G.neighborFinset v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
      mem_neighborFinset, mem_neighborFinset, symmDiff_def, sup_adj, sdiff_adj, sdiff_adj]
  have hdisj3 : Disjoint (G.neighborFinset v \ F.neighborFinset v)
      (F.neighborFinset v \ G.neighborFinset v) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcardSD : (G ∆ F).degree v =
      (G.neighborFinset v \ F.neighborFinset v).card +
        (F.neighborFinset v \ G.neighborFinset v).card := by
    rw [← (G ∆ F).card_neighborFinset_eq_degree, hsymm, Finset.card_union_of_disjoint hdisj3]
  have hsum : (G ∆ F).degree v + 2 * (G.neighborFinset v ∩ F.neighborFinset v).card =
      G.degree v + F.degree v := by omega
  have hev_iff : Even ((G ∆ F).degree v) ↔ Even (G.degree v + F.degree v) := by
    rw [← hsum, Nat.even_add]
    simp
  rw [hev_iff, Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
  tauto

private lemma degree_sup_of_disjoint {V : Type*} [Fintype V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    [DecidableRel (G ⊔ F).Adj] (hdisj : Disjoint G F) (v : V) :
    (G ⊔ F).degree v = G.degree v + F.degree v := by
  classical
  rw [← (G ⊔ F).card_neighborFinset_eq_degree, neighborFinset_sup,
    Finset.card_union_of_disjoint (disjoint_neighborFinset_of_disjoint G F v hdisj),
    G.card_neighborFinset_eq_degree, F.card_neighborFinset_eq_degree]

private lemma degree_deleteEdges_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hsub : (M : Set (Sym2 V)) ⊆ G.edgeSet) (v : V) :
    (G.deleteEdges (M : Set (Sym2 V))).degree v +
      ((fromEdgeSet (M : Set (Sym2 V))).degree v) = G.degree v := by
  have hpart : G.neighborFinset v =
      (G.deleteEdges (M : Set (Sym2 V))).neighborFinset v ∪
        (fromEdgeSet (M : Set (Sym2 V))).neighborFinset v := by
    ext w
    simp only [mem_neighborFinset, deleteEdges_adj, fromEdgeSet_adj, Finset.mem_coe,
      Finset.mem_union]
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · by_cases hwM : s(v, w) ∈ M
      · exact .inr ⟨hwM, hadj.ne⟩
      · exact .inl ⟨hadj, hwM⟩
    · rcases h with ⟨hadj, _⟩ | ⟨hwM, _⟩
      · exact hadj
      · exact G.mem_edgeSet.mp (hsub hwM)
  have hdisj : Disjoint ((G.deleteEdges (M : Set (Sym2 V))).neighborFinset v)
      ((fromEdgeSet (M : Set (Sym2 V))).neighborFinset v) := by
    refine Finset.disjoint_left.mpr fun w h1 h2 ↦ ?_
    rw [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe] at h1
    rw [mem_neighborFinset, fromEdgeSet_adj, Finset.mem_coe] at h2
    exact h1.2 h2.1
  rw [← G.card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]

private lemma degree_fromEdgeSet_matching {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (hM : IsVertexDisjointEdgeFinset M) (v : V) :
    (v ∈ ⋃ e ∈ M, (e : Set V) → (fromEdgeSet (M : Set (Sym2 V))).degree v = 1) ∧
      (v ∉ ⋃ e ∈ M, (e : Set V) → (fromEdgeSet (M : Set (Sym2 V))).degree v = 0) := by
  constructor
  · intro hv
    simp only [Set.mem_iUnion, exists_prop] at hv
    obtain ⟨e, heM, hve⟩ := hv
    let w : V := Sym2.Mem.other hve
    have he_eq : s(v, w) = e := Sym2.other_spec hve
    have hvw : v ≠ w := by
      intro hEq
      apply hM.1 e heM
      rw [← he_eq, Sym2.mk_isDiag_iff]
      exact hEq
    have hset : (fromEdgeSet (M : Set (Sym2 V))).neighborFinset v = {w} := by
      ext u
      simp only [mem_neighborFinset, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_singleton]
      refine ⟨fun ⟨huM, hvu⟩ ↦ ?_, fun hu ↦ ?_⟩
      · by_cases he2 : s(v, u) = e
        · have he2' : s(v, u) = s(v, w) := he2.trans he_eq.symm
          rcases Sym2.eq_iff.mp he2' with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact (hvu h.symm).elim
        · exact (hM.2 heM huM (Ne.symm he2) v hve (Sym2.mem_mk_left v u)).elim
      · subst hu
        exact ⟨he_eq.symm ▸ heM, hvw⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  · intro hv
    have hset : (fromEdgeSet (M : Set (Sym2 V))).neighborFinset v = ∅ := by
      ext u
      simp only [mem_neighborFinset, fromEdgeSet_adj, Finset.mem_coe, Finset.notMem_empty,
        iff_false, not_and]
      intro huM _
      apply hv
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨s(v, u), huM, Sym2.mem_mk_left v u⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_empty]

private lemma exists_perfect_matching_finset {V : Type*}
    (S : Finset V) (hev : Even S.card) :
    ∃ M : Finset (Sym2 V),
      IsVertexDisjointEdgeFinset M ∧
        M.card = S.card / 2 ∧
        (⋃ e ∈ M, (e : Set V)) = (S : Set V) := by
  classical
  obtain ⟨k, hk⟩ := hev
  induction k generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simp⟩
  | succ k ih =>
    have hcard2 : 1 < S.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard2
    let S' : Finset V := (S.erase u).erase v
    have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hcardS' : S'.card = k + k := by
      have hc1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
      have hc2 : S'.card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv'
      omega
    obtain ⟨M', hM', hM'card, hM'supp⟩ := ih S' hcardS'
    have hu_not_supp : u ∉ ⋃ e ∈ M', (e : Set V) := by
      rw [hM'supp, Finset.mem_coe, Finset.mem_erase]
      intro h
      exact Finset.notMem_erase u S h.2
    have hv_not_supp : v ∉ ⋃ e ∈ M', (e : Set V) := by
      rw [hM'supp, Finset.mem_coe]
      exact Finset.notMem_erase v (S.erase u)
    have he_not_M' : s(u, v) ∉ M' := by
      intro hmem
      apply hu_not_supp
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩
    refine ⟨insert s(u, v) M', ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using huv
        · exact hM'.1 e he'
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        rcases Finset.mem_insert.mp he₁ with rfl | he₁'
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact hne rfl
          · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
            · exact hu_not_supp (Set.mem_biUnion he₂' hx₂)
            · exact hv_not_supp (Set.mem_biUnion he₂' hx₂)
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
            · exact hu_not_supp (Set.mem_biUnion he₁' hx₁)
            · exact hv_not_supp (Set.mem_biUnion he₁' hx₁)
          · exact hM'.2 he₁' he₂' hne x hx₁ hx₂
    · rw [Finset.card_insert_of_notMem he_not_M', hM'card, hk]
      omega
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
      have hxS' : x ∈ (S' : Set V) ↔ x ∈ (S : Set V) ∧ x ≠ u ∧ x ≠ v := by
        simp only [S', Finset.mem_coe, Finset.mem_erase]
        tauto
      constructor
      · rintro ⟨e, rfl | he', hxe⟩
        · rcases Sym2.mem_iff.mp hxe with rfl | rfl
          exacts [hu, hv]
        · have hx_in : x ∈ ⋃ e' ∈ M', (e' : Set V) := Set.mem_biUnion he' hxe
          rw [hM'supp, hxS'] at hx_in
          exact hx_in.1
      · intro hxS
        by_cases hxu : x = u
        · subst hxu
          exact ⟨s(x, v), .inl rfl, Sym2.mem_mk_left x v⟩
        · by_cases hxv : x = v
          · subst hxv
            exact ⟨s(u, x), .inl rfl, Sym2.mem_mk_right u x⟩
          · have hx_in : x ∈ (S' : Set V) := hxS'.mpr ⟨hxS, hxu, hxv⟩
            rw [← hM'supp] at hx_in
            simp only [Set.mem_iUnion, exists_prop] at hx_in
            obtain ⟨e, he', hxe⟩ := hx_in
            exact ⟨e, .inr he', hxe⟩

private lemma exists_maximal_matching_on_finset {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hR_symm : ∀ ⦃x y : V⦄, R x y → R y x)
    (S : Finset V) (hev : Even S.card) :
    ∃ (M : Finset (Sym2 V)) (K : Finset V),
      K ⊆ S ∧
      Even K.card ∧
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → ¬ R x y) ∧
      IsVertexDisjointEdgeFinset M ∧
      (∀ ⦃x y : V⦄, s(x, y) ∈ M → R x y) ∧
      M.card + K.card / 2 = S.card / 2 ∧
      (⋃ e ∈ M, (e : Set V)) = ((S \ K : Finset V) : Set V) := by
  classical
  induction hm : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    subst hm
    by_cases hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ R x y
    · obtain ⟨u, hu, v, hv, huv, hRuv⟩ := hex
      let S' : Finset V := (S.erase u).erase v
      have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hc1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
      have hc2 : S'.card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv'
      have hcard_ge2 : 2 ≤ S.card := by
        have h1lt : 1 < S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
        omega
      have hlt : S'.card < S.card := by omega
      have hev' : Even S'.card := by
        obtain ⟨m, hm⟩ := hev
        exact ⟨m - 1, by omega⟩
      obtain ⟨M', K, hKS', hevK, hKnoR, hM', hM'R, hcardM', hsuppM'⟩ := ih S'.card hlt S' hev' rfl
      have hu_not_S' : u ∉ S' := fun h ↦ Finset.notMem_erase u S (Finset.mem_erase.mp h).2
      have hv_not_S' : v ∉ S' := Finset.notMem_erase v (S.erase u)
      have hu_not_K : u ∉ K := fun h ↦ hu_not_S' (hKS' h)
      have hv_not_K : v ∉ K := fun h ↦ hv_not_S' (hKS' h)
      have hu_not_supp : u ∉ ⋃ e ∈ M', (e : Set V) := by
        rw [hsuppM', Finset.mem_coe, Finset.mem_sdiff]
        exact fun h ↦ hu_not_S' h.1
      have hv_not_supp : v ∉ ⋃ e ∈ M', (e : Set V) := by
        rw [hsuppM', Finset.mem_coe, Finset.mem_sdiff]
        exact fun h ↦ hv_not_S' h.1
      have he_not_M' : s(u, v) ∉ M' := fun hmem ↦
        hu_not_supp (Set.mem_biUnion hmem (Sym2.mem_mk_left u v))
      have hKS : K ⊆ S := fun x hx ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hKS' hx))
      refine ⟨insert s(u, v) M', K, hKS, hevK, hKnoR, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · simpa [Sym2.mk_isDiag_iff] using huv
          · exact hM'.1 e he'
        · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
          rcases Finset.mem_insert.mp he₁ with rfl | he₁'
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
            · exact hne rfl
            · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
              · exact hu_not_supp (Set.mem_biUnion he₂' hx₂)
              · exact hv_not_supp (Set.mem_biUnion he₂' hx₂)
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
            · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
              · exact hu_not_supp (Set.mem_biUnion he₁' hx₁)
              · exact hv_not_supp (Set.mem_biUnion he₁' hx₁)
            · exact hM'.2 he₁' he₂' hne x hx₁ hx₂
      · intro x y hmem
        rcases Finset.mem_insert.mp hmem with heq | hmem'
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hRuv, hR_symm hRuv]
        · exact hM'R hmem'
      · rw [Finset.card_insert_of_notMem he_not_M']
        obtain ⟨m, hm⟩ := hev
        obtain ⟨r, hr⟩ := hevK
        omega
      · ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Finset.coe_sdiff,
          Set.mem_sdiff, Finset.mem_coe]
        have hxS' : x ∈ S' ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v := by
          simp only [S', Finset.mem_erase]
          tauto
        constructor
        · rintro ⟨e, rfl | he', hxe⟩
          · rcases Sym2.mem_iff.mp hxe with rfl | rfl
            exacts [⟨hu, hu_not_K⟩, ⟨hv, hv_not_K⟩]
          · have hx_in : x ∈ ⋃ e' ∈ M', (e' : Set V) := Set.mem_biUnion he' hxe
            rw [hsuppM', Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe,
              hxS'] at hx_in
            exact ⟨hx_in.1.1, hx_in.2⟩
        · rintro ⟨hxS, hxK⟩
          by_cases hxu : x = u
          · subst hxu
            exact ⟨s(x, v), .inl rfl, Sym2.mem_mk_left x v⟩
          · by_cases hxv : x = v
            · subst hxv
              exact ⟨s(u, x), .inl rfl, Sym2.mem_mk_right u x⟩
            · have hx_in : x ∈ ((S' \ K : Finset V) : Set V) := by
                rw [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe, hxS']
                exact ⟨⟨hxS, hxu, hxv⟩, hxK⟩
              rw [← hsuppM'] at hx_in
              simp only [Set.mem_iUnion, exists_prop] at hx_in
              obtain ⟨e, he', hxe⟩ := hx_in
              exact ⟨e, .inr he', hxe⟩
    · push Not at hex
      exact ⟨∅, S, Finset.Subset.refl S, hev,
        fun x hx y hy hne ↦ hex x hx y hy hne, ⟨by simp, by simp⟩,
        by simp, by simp, by simp⟩

end Helpers

section DeterministicEdit

/-- On a finite vertex type of cardinality at least `3`, every connected graph in which every pair
of distinct vertices shares a common neighbor is Eulerian editable and has Eulerian edit number
equal to half its odd-degree vertex count. -/
theorem eulerianEditNum_eq_half_oddDegreeCount {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgood : H ∈ commonNeighborEvent V) :
    IsEulerianEditable H ∧ eulerianEditNum H = oddDegreeCount H / 2 := by
  classical
  let T : Finset V := oddFinset H
  obtain ⟨hT_card, hT_even, hT_mem⟩ := oddFinset_card_and_even H
  obtain ⟨M, hM, hM_card, hM_supp⟩ := exists_perfect_matching_finset T hT_even
  let F : SimpleGraph V := fromEdgeSet (M : Set (Sym2 V))
  let H_mod : SimpleGraph V := H ∆ F
  have hH_mod_even : ∀ v : V, Even (H_mod.degree v) := by
    intro v
    rw [degree_symmDiff_parity H F v]
    by_cases hvT : v ∈ T
    · have hv_supp : v ∈ ⋃ e ∈ M, (e : Set V) := hM_supp.symm ▸ hvT
      have hdegF : F.degree v = 1 := (degree_fromEdgeSet_matching hM v).1 hv_supp
      rw [hdegF]
      exact ⟨fun _ ↦ odd_one, fun _ ↦ (hT_mem v).mp hvT⟩
    · have hv_supp : v ∉ ⋃ e ∈ M, (e : Set V) := by rwa [hM_supp]
      have hdegF : F.degree v = 0 := (degree_fromEdgeSet_matching hM v).2 hv_supp
      rw [hdegF]
      exact ⟨fun h ↦ (hvT ((hT_mem v).mpr h)).elim, fun h ↦ (Nat.not_odd_zero h).elim⟩
  have hH_mod_con : H_mod.Connected := by
    refine connected_of_adj_reachable hcon fun x y hxy ↦ ?_
    by_cases heM : s(x, y) ∈ M
    · obtain ⟨z, hxz, hyz⟩ := mem_commonNeighborEvent_iff.mp hgood hxy.ne
      have hxz_ne : x ≠ z := hxz.ne
      have hyz_ne : y ≠ z := hyz.ne
      have hxz_not_M : s(x, z) ∉ M := by
        intro hmem
        have hne_e : s(x, y) ≠ s(x, z) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, hyz_eq⟩ | ⟨_, hyx_eq⟩
          · exact hyz_ne hyz_eq
          · exact hxy.ne hyx_eq.symm
        exact hM.2 heM hmem hne_e x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)
      have hyz_not_M : s(y, z) ∉ M := by
        intro hmem
        have hne_e : s(x, y) ≠ s(y, z) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨hxy_eq, _⟩ | ⟨hxz_eq, _⟩
          · exact hxy.ne hxy_eq
          · exact hxz_ne hxz_eq
        exact hM.2 heM hmem hne_e y (Sym2.mem_mk_right x y) (Sym2.mem_mk_left y z)
      have hadj1 : H_mod.Adj x z := by
        simp only [H_mod, F, symmDiff_def, sup_adj, sdiff_adj, fromEdgeSet_adj, Finset.mem_coe]
        exact .inl ⟨hxz, fun ⟨hm, _⟩ ↦ hxz_not_M hm⟩
      have hadj2 : H_mod.Adj y z := by
        simp only [H_mod, F, symmDiff_def, sup_adj, sdiff_adj, fromEdgeSet_adj, Finset.mem_coe]
        exact .inl ⟨hyz, fun ⟨hm, _⟩ ↦ hyz_not_M hm⟩
      exact hadj1.reachable.trans hadj2.symm.reachable
    · have hadj : H_mod.Adj x y := by
        simp only [H_mod, F, symmDiff_def, sup_adj, sdiff_adj, fromEdgeSet_adj, Finset.mem_coe]
        exact .inl ⟨hxy, fun ⟨hm, _⟩ ↦ heM hm⟩
      exact hadj.reachable
  have hH_mod_eul : IsEulerianGraph H_mod :=
    (isEulerianGraph_iff_connected_and_even_degree (by omega)).mpr ⟨hH_mod_con, hH_mod_even⟩
  have hsymm_eq : (H ∆ H_mod).edgeSet = (M : Set (Sym2 V)) := by
    have h1 : H ∆ H_mod = F := symmDiff_symmDiff_cancel_left H F
    rw [h1, edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hM.1 e h⟩⟩
  have hk_edit : IsKEditGraph H M.card H_mod := by
    have hcard_sd : (H ∆ H_mod).edgeSet.ncard = M.card := by
      rw [hsymm_eq, Set.ncard_coe_finset]
    rw [← hcard_sd]
    exact isKEditGraph_of_ncard_symmDiff (Set.toFinite _)
  have hed : IsEulerianEditable H := ⟨M.card, H_mod, hk_edit, hH_mod_eul⟩
  have hle_up : eulerianEditNum H ≤ oddDegreeCount H / 2 := by
    calc
      eulerianEditNum H ≤ M.card := eulerianEditNum_le hk_edit hH_mod_eul
      _ = T.card / 2 := hM_card
      _ = oddDegreeCount H / 2 := by rw [hT_card]
  have hle_low : 2 * eulerianEditNum H ≥ oddDegreeCount H :=
    oddDegreeCount_le_two_mul_eulerianEditNum hed
  exact ⟨hed, by omega⟩

/-- On a finite vertex type of cardinality at least `3`, every connected graph in which every pair
of distinct vertices shares a common neighbor is edge-Eulerian editable and has edge-Eulerian edit
number equal to half its odd-degree vertex count. -/
theorem edgeEulerianEditNum_eq_half_oddDegreeCount {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgood : H ∈ commonNeighborEvent V) :
    IsEdgeEulerianEditable H ∧ edgeEulerianEditNum H = oddDegreeCount H / 2 := by
  obtain ⟨hed, heq⟩ := eulerianEditNum_eq_half_oddDegreeCount hV hcon hgood
  have hededge : IsEdgeEulerianEditable H := hed.isEdgeEulerianEditable
  obtain ⟨G', hk, hG'⟩ := eulerianEditNum_spec hed
  have hle_up : edgeEulerianEditNum H ≤ eulerianEditNum H :=
    edgeEulerianEditNum_le hk hG'.hasEdgeEulerianCircuit
  have hle_low : oddDegreeCount H ≤ 2 * edgeEulerianEditNum H :=
    oddDegreeCount_le_two_mul_edgeEulerianEditNum hededge
  exact ⟨hededge, by omega⟩

end DeterministicEdit

section StarPairs

private lemma exists_star_pairs_finset {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop)
    (hR_comm : ∀ ⦃u v : V⦄, u ≠ v → ∃ z : V, R u z ∧ R v z)
    (K : Finset V) (hev : Even K.card)
    (hK_noR : ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → ¬ R x y) :
    ∃ M₂ : Finset (Sym2 V),
      (∀ e ∈ M₂, ¬ e.IsDiag) ∧
      (∀ ⦃x y : V⦄, s(x, y) ∈ M₂ → (x ∈ K ∧ y ∉ K ∧ R x y) ∨ (y ∈ K ∧ x ∉ K ∧ R y x)) ∧
      M₂.card = K.card ∧
      (∀ v ∈ K, ∃! z : V, s(v, z) ∈ M₂) ∧
      (∀ w ∉ K, Even ((Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂).card)) := by
  obtain ⟨m, hm⟩ := hev
  induction m generalizing K with
  | zero =>
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hK0
    refine ⟨∅, by simp, by simp, by simp, by simp, fun w _ ↦ ?_⟩
    simp
  | succ m ih =>
    have hcard2 : 1 < K.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
    let K' : Finset V := (K.erase a).erase b
    have hb' : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hcardK' : K'.card = m + m := by
      have hc1 : (K.erase a).card = K.card - 1 := Finset.card_erase_of_mem ha
      have hc2 : K'.card = (K.erase a).card - 1 := Finset.card_erase_of_mem hb'
      omega
    have hK'_sub : K' ⊆ K := fun x hx ↦
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hK'_noR : ∀ ⦃x⦄, x ∈ K' → ∀ ⦃y⦄, y ∈ K' → x ≠ y → ¬ R x y :=
      fun x hx y hy hne ↦ hK_noR (hK'_sub hx) (hK'_sub hy) hne
    obtain ⟨M₂', hnd', hsep', hcard', huniq', heven'⟩ := ih K' hK'_noR hcardK'
    obtain ⟨z, hRaz, hRbz⟩ := hR_comm hab
    have hz_not_K : z ∉ K := fun hzK ↦ by
      by_cases hza : z = a
      · subst hza
        exact hK_noR hb ha hab.symm hRbz
      · exact hK_noR ha hzK (Ne.symm hza) hRaz
    have haz : a ≠ z := fun h ↦ hz_not_K (h ▸ ha)
    have hbz : b ≠ z := fun h ↦ hz_not_K (h ▸ hb)
    have ha_not_K' : a ∉ K' := fun h ↦
      Finset.notMem_erase a K (Finset.mem_erase.mp h).2
    have hb_not_K' : b ∉ K' := Finset.notMem_erase b (K.erase a)
    have hz_not_K' : z ∉ K' := fun h ↦ hz_not_K (hK'_sub h)
    have he1_not : s(a, z) ∉ M₂' := fun hmem ↦ by
      rcases hsep' hmem with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact ha_not_K' h
      · exact hz_not_K' h
    have he2_not : s(b, z) ∉ M₂' := fun hmem ↦ by
      rcases hsep' hmem with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hb_not_K' h
      · exact hz_not_K' h
    have he1_ne_e2 : s(a, z) ≠ s(b, z) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hab rfl
      · exact haz rfl
    let M₂ : Finset (Sym2 V) := insert s(a, z) (insert s(b, z) M₂')
    have hsepM₂ : ∀ ⦃x y : V⦄, s(x, y) ∈ M₂ →
        (x ∈ K ∧ y ∉ K ∧ R x y) ∨ (y ∈ K ∧ x ∉ K ∧ R y x) := by
      intro x y hmem
      rcases Finset.mem_insert.mp hmem with heq1 | hmem1
      · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl ⟨ha, hz_not_K, hRaz⟩, .inr ⟨ha, hz_not_K, hRaz⟩]
      · rcases Finset.mem_insert.mp hmem1 with heq2 | hmem2
        · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inl ⟨hb, hz_not_K, hRbz⟩, .inr ⟨hb, hz_not_K, hRbz⟩]
        · rcases hsep' hmem2 with ⟨hxK', hyK', hRxy⟩ | ⟨hyK', hxK', hRyx⟩
          · have hy_not_K : y ∉ K := fun hyK ↦ by
              by_cases hya : y = a
              · subst hya
                exact hK_noR (hK'_sub hxK') ha (fun h ↦ ha_not_K' (h ▸ hxK')) hRxy
              · by_cases hyb : y = b
                · subst hyb
                  exact hK_noR (hK'_sub hxK') hb (fun h ↦ hb_not_K' (h ▸ hxK')) hRxy
                · exact hyK' (Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hyK⟩⟩)
            exact .inl ⟨hK'_sub hxK', hy_not_K, hRxy⟩
          · have hx_not_K : x ∉ K := fun hxK ↦ by
              by_cases hxa : x = a
              · subst hxa
                exact hK_noR (hK'_sub hyK') ha (fun h ↦ ha_not_K' (h ▸ hyK')) hRyx
              · by_cases hxb : x = b
                · subst hxb
                  exact hK_noR (hK'_sub hyK') hb (fun h ↦ hb_not_K' (h ▸ hyK')) hRyx
                · exact hxK' (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxK⟩⟩)
            exact .inr ⟨hK'_sub hyK', hx_not_K, hRyx⟩
    refine ⟨M₂, ?_, hsepM₂, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · simpa [Sym2.mk_isDiag_iff] using haz
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · simpa [Sym2.mk_isDiag_iff] using hbz
        · exact hnd' e he2
    · have he1_not_ins : s(a, z) ∉ insert s(b, z) M₂' := by
        simp [he1_ne_e2, he1_not]
      rw [Finset.card_insert_of_notMem he1_not_ins, Finset.card_insert_of_notMem he2_not,
        hcard', hm]
      omega
    · intro v hvK
      by_cases hva : v = a
      · subst hva
        refine ⟨z, Finset.mem_insert_self _ _, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with heq1 | hu1
        · rcases Sym2.eq_iff.mp heq1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rfl
          · exact (haz rfl).elim
        · rcases Finset.mem_insert.mp hu1 with heq2 | hu2
          · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact (hab rfl).elim
            · exact (haz rfl).elim
          · rcases hsep' hu2 with ⟨hvK', _, _⟩ | ⟨huK', _, hRuv⟩
            · exact (ha_not_K' hvK').elim
            · exact (hK_noR (hK'_sub huK') hvK (fun h ↦ ha_not_K' (h ▸ huK')) hRuv).elim
      · by_cases hvb : v = b
        · subst hvb
          refine ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun u hu ↦ ?_⟩
          rcases Finset.mem_insert.mp hu with heq1 | hu1
          · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact (hab.symm rfl).elim
            · exact (hbz rfl).elim
          · rcases Finset.mem_insert.mp hu1 with heq2 | hu2
            · rcases Sym2.eq_iff.mp heq2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · rfl
              · exact (hbz rfl).elim
            · rcases hsep' hu2 with ⟨hvK', _, _⟩ | ⟨huK', _, hRuv⟩
              · exact (hb_not_K' hvK').elim
              · exact (hK_noR (hK'_sub huK') hvK (fun h ↦ hb_not_K' (h ▸ huK')) hRuv).elim
        · have hvK' : v ∈ K' :=
            Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvK⟩⟩
          obtain ⟨z₀, hz₀, hz₀_uniq⟩ := huniq' v hvK'
          refine ⟨z₀, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz₀), fun u hu ↦ ?_⟩
          rcases Finset.mem_insert.mp hu with heq1 | hu1
          · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (hva rfl).elim
            · exact (hz_not_K hvK).elim
          · rcases Finset.mem_insert.mp hu1 with heq2 | hu2
            · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact (hvb rfl).elim
              · exact (hz_not_K hvK).elim
            · exact hz₀_uniq u hu2
    · intro w hwK
      have hwK' : w ∉ K' := fun h ↦ hwK (hK'_sub h)
      have hev_w' := heven' w hwK'
      let S' : Finset V := Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂'
      by_cases hwz : w = z
      · subst hwz
        have ha_not_S' : a ∉ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_swap]
          exact he1_not
        have hb_not_S' : b ∉ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_swap]
          exact he2_not
        have hset : (Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂) = insert a (insert b S') := by
          ext u
          simp only [M₂, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with heq1 | heq2 | hu'
            · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (haz rfl).elim
              · exact .inl rfl
            · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (hbz rfl).elim
              · exact .inr (.inl rfl)
            · exact .inr (.inr hu')
          · rcases h with rfl | rfl | hu'
            · exact .inl Sym2.eq_swap
            · exact .inr (.inl Sym2.eq_swap)
            · exact .inr (.inr hu')
        have ha_not_ins : a ∉ insert b S' := by
          simp [hab, ha_not_S']
        have hcard_S' : S'.card = (Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂').card := rfl
        rw [hset, Finset.card_insert_of_notMem ha_not_ins,
          Finset.card_insert_of_notMem hb_not_S', hcard_S']
        obtain ⟨r, hr⟩ := hev_w'
        exact ⟨r + 1, by omega⟩
      · have hset : (Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂) = S' := by
          ext u
          simp only [M₂, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun h ↦ ?_, fun h ↦ .inr (.inr h)⟩
          rcases h with heq1 | heq2 | hu'
          · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact (hwK ha).elim
            · exact (hwz rfl).elim
          · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact (hwK hb).elim
            · exact (hwz rfl).elim
          · exact hu'
        rw [hset]
        exact hev_w'

private lemma degree_fromEdgeSet_star_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {K : Finset V} {M₂ : Finset (Sym2 V)}
    (hnd : ∀ e ∈ M₂, ¬ e.IsDiag)
    (huniq : ∀ v ∈ K, ∃! z : V, s(v, z) ∈ M₂)
    (heven : ∀ w ∉ K, Even ((Finset.univ.filter fun u : V ↦ s(w, u) ∈ M₂).card)) :
    (∀ v ∈ K, (fromEdgeSet (M₂ : Set (Sym2 V))).degree v = 1) ∧
      (∀ w ∉ K, Even ((fromEdgeSet (M₂ : Set (Sym2 V))).degree w)) := by
  have hdeg_eq : ∀ x : V,
      (fromEdgeSet (M₂ : Set (Sym2 V))).degree x =
        (Finset.univ.filter fun u : V ↦ s(x, u) ∈ M₂).card := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [mem_neighborFinset, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hEq ↦ hnd s(x, u) h (Sym2.mk_isDiag_iff.mpr hEq)⟩⟩
  refine ⟨fun v hvK ↦ ?_, fun w hwK ↦ ?_⟩
  · rw [hdeg_eq v]
    obtain ⟨z, hz, hz_u⟩ := huniq v hvK
    have hset : (Finset.univ.filter fun u : V ↦ s(v, u) ∈ M₂) = {z} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ hz_u u hu, fun h ↦ h ▸ hz⟩
    rw [hset, Finset.card_singleton]
  · rw [hdeg_eq w]
    exact heven w hwK

end StarPairs

section DeterministicExtAndRed

/-- On a finite vertex type of cardinality at least `3`, if `H` is connected and every pair of
distinct vertices has a common neighbor in the complement graph `Hᶜ`, then `H` is Eulerian
extendable and `eulerianExtNum H` lies between `oddDegreeCount H / 2` and
`oddDegreeCount H / 2 + H.cliqueNum`. -/
theorem eulerianExtNum_bounds_of_events {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgoodc : Hᶜ ∈ commonNeighborEvent V) :
    IsEulerianExtendable H ∧
      oddDegreeCount H / 2 ≤ eulerianExtNum H ∧
      eulerianExtNum H ≤ oddDegreeCount H / 2 + H.cliqueNum := by
  classical
  let T : Finset V := oddFinset H
  obtain ⟨hT_card, hT_even, hT_mem⟩ := oddFinset_card_and_even H
  obtain ⟨M₁, K, hKT, hK_even, hK_cliq_raw, hM₁_match, hM₁_adj, hM₁_card, hM₁_supp⟩ :=
    exists_maximal_matching_on_finset Hᶜ.Adj (fun _ _ h ↦ h.symm) T hT_even
  have hK_clique : H.IsClique (K : Set V) := by
    intro x hx y hy hne
    have hnot : ¬ Hᶜ.Adj x y := hK_cliq_raw hx hy hne
    rw [compl_adj] at hnot
    push Not at hnot
    exact hnot hne
  have hK_le_cliq : K.card ≤ H.cliqueNum := hK_clique.card_le_cliqueNum
  obtain ⟨M₂, hM₂_nd, hM₂_sep, hM₂_card, hM₂_uniq, hM₂_even⟩ :=
    exists_star_pairs_finset Hᶜ.Adj (mem_commonNeighborEvent_iff.mp hgoodc) K hK_even hK_cliq_raw
  have hM₁_disj_H : Disjoint H.edgeSet (M₁ : Set (Sym2 V)) := by
    refine Set.disjoint_left.mpr fun e heH heM₁ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    exact (hM₁_adj heM₁).2 (H.mem_edgeSet.mp heH)
  have hM₂_disj_H : Disjoint H.edgeSet (M₂ : Set (Sym2 V)) := by
    refine Set.disjoint_left.mpr fun e heH heM₂ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    rcases hM₂_sep heM₂ with ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · exact hc.2 (H.mem_edgeSet.mp heH)
    · exact hc.2 (H.mem_edgeSet.mp heH).symm
  have hM₁_disj_M₂ : Disjoint M₁ M₂ := by
    refine Finset.disjoint_left.mpr fun e heM₁ heM₂ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    have hx_supp : x ∈ ⋃ e' ∈ M₁, (e' : Set V) :=
      Set.mem_biUnion heM₁ (Sym2.mem_mk_left x y)
    have hy_supp : y ∈ ⋃ e' ∈ M₁, (e' : Set V) :=
      Set.mem_biUnion heM₁ (Sym2.mem_mk_right x y)
    rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe] at hx_supp
    rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe] at hy_supp
    rcases hM₂_sep heM₂ with ⟨hxK, _, _⟩ | ⟨hyK, _, _⟩
    · exact hx_supp.2 hxK
    · exact hy_supp.2 hyK
  let F₁ : SimpleGraph V := fromEdgeSet (M₁ : Set (Sym2 V))
  let F₂ : SimpleGraph V := fromEdgeSet (M₂ : Set (Sym2 V))
  let G_mod : SimpleGraph V := H ⊔ (F₁ ⊔ F₂)
  have hle : H ≤ G_mod := le_sup_left
  have hG_mod_con : G_mod.Connected :=
    { preconnected := hcon.preconnected.mono hle, nonempty := hcon.nonempty }
  have hdisj_F₁_F₂ : Disjoint F₁ F₂ := by
    rw [← disjoint_edgeSet, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet]
    exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (Finset.disjoint_coe.mpr hM₁_disj_M₂)
  have hdisj_H_F : Disjoint H (F₁ ⊔ F₂) := by
    rw [← disjoint_edgeSet, edgeSet_sup, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet]
    exact Disjoint.union_right
      (Disjoint.mono_right Set.sdiff_subset hM₁_disj_H)
      (Disjoint.mono_right Set.sdiff_subset hM₂_disj_H)
  obtain ⟨hdegF₂_K, hdegF₂_notK⟩ := degree_fromEdgeSet_star_pairs hM₂_nd hM₂_uniq hM₂_even
  have hG_mod_even : ∀ v : V, Even (G_mod.neighborSet v).ncard := by
    intro v
    have hdeg_tot : (G_mod.neighborSet v).ncard =
        H.degree v + (F₁.degree v + F₂.degree v) := by
      have hd1 : Disjoint (H.neighborSet v) ((F₁ ⊔ F₂).neighborSet v) :=
        disjoint_neighborSet.mpr hdisj_H_F v
      have hd2 : Disjoint (F₁.neighborSet v) (F₂.neighborSet v) :=
        disjoint_neighborSet.mpr hdisj_F₁_F₂ v
      change ((H ⊔ (F₁ ⊔ F₂)).neighborSet v).ncard = H.degree v + (F₁.degree v + F₂.degree v)
      rw [neighborSet_sup, Set.ncard_union_eq hd1, neighborSet_sup, Set.ncard_union_eq hd2,
        H.ncard_neighborSet, F₁.ncard_neighborSet, F₂.ncard_neighborSet]
    rw [hdeg_tot]
    by_cases hvK : v ∈ K
    · have hv_odd : Odd (H.degree v) := (hT_mem v).mp (hKT hvK)
      have hv_not_supp : v ∉ ⋃ e ∈ M₁, (e : Set V) := by
        rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe]
        exact fun h ↦ h.2 hvK
      have hdeg1 : F₁.degree v = 0 := (degree_fromEdgeSet_matching hM₁_match v).2 hv_not_supp
      have hdeg2 : F₂.degree v = 1 := hdegF₂_K v hvK
      rw [hdeg1, hdeg2]
      obtain ⟨r, hr⟩ := hv_odd
      exact ⟨r + 1, by omega⟩
    · have hev2 : Even (F₂.degree v) := hdegF₂_notK v hvK
      by_cases hvT : v ∈ T
      · have hv_odd : Odd (H.degree v) := (hT_mem v).mp hvT
        have hv_supp : v ∈ ⋃ e ∈ M₁, (e : Set V) := by
          rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe]
          exact ⟨hvT, hvK⟩
        have hdeg1 : F₁.degree v = 1 := (degree_fromEdgeSet_matching hM₁_match v).1 hv_supp
        rw [hdeg1]
        obtain ⟨r₁, hr₁⟩ := hv_odd
        obtain ⟨r₂, hr₂⟩ := hev2
        exact ⟨r₁ + r₂ + 1, by omega⟩
      · have hv_even : Even (H.degree v) :=
          Nat.not_odd_iff_even.mp fun hodd ↦ hvT ((hT_mem v).mpr hodd)
        have hv_not_supp : v ∉ ⋃ e ∈ M₁, (e : Set V) := by
          rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe]
          exact fun h ↦ hvT h.1
        have hdeg1 : F₁.degree v = 0 := (degree_fromEdgeSet_matching hM₁_match v).2 hv_not_supp
        rw [hdeg1, zero_add]
        exact hv_even.add hev2
  have hG_mod_eul : IsEulerianGraph G_mod :=
    (isEulerianGraph_iff_connected_and_even (by omega)).mpr ⟨hG_mod_con, hG_mod_even⟩
  have hsdiff_eq : G_mod.edgeSet \ H.edgeSet = ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
    have hF_edge : (F₁ ⊔ F₂).edgeSet = ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [edgeSet_sup, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet, Finset.coe_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ .inl h1.1) (fun h2 ↦ .inr h2.1), fun h ↦ ?_⟩
      rcases h with h1 | h2
      · exact .inl ⟨h1, hM₁_match.1 e h1⟩
      · exact .inr ⟨h2, hM₂_nd e h2⟩
    rw [show G_mod.edgeSet = H.edgeSet ∪ (F₁ ⊔ F₂).edgeSet from edgeSet_sup H (F₁ ⊔ F₂), hF_edge]
    have hdisj_union : Disjoint H.edgeSet ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [Finset.coe_union]
      exact Disjoint.union_right hM₁_disj_H hM₂_disj_H
    exact Set.union_sdiff_left.trans hdisj_union.symm.sdiff_eq_left
  have hext : IsEulerianExtendable H := ⟨G_mod, hle, Set.toFinite _, hG_mod_eul⟩
  have hlow : oddDegreeCount H ≤ 2 * eulerianExtNum H :=
    oddDegreeCount_le_two_mul_eulerianExtNum hext
  have hup_card : (G_mod.edgeSet \ H.edgeSet).ncard = M₁.card + M₂.card := by
    rw [hsdiff_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hM₁_disj_M₂]
  have hup : eulerianExtNum H ≤ M₁.card + M₂.card := by
    rw [← hup_card]
    exact eulerianExtNum_le hle (Set.toFinite _) hG_mod_eul
  obtain ⟨k_even, hk_even⟩ := hK_even
  have hT_div : T.card / 2 = oddDegreeCount H / 2 := by rw [hT_card]
  exact ⟨hext, by omega, by omega⟩

/-- On a finite vertex type of cardinality at least `3`, if `H` is connected and every pair of
distinct vertices has a common neighbor in the complement graph `Hᶜ`, then `H` is edge-Eulerian
extendable and `edgeEulerianExtNum H` lies between `oddDegreeCount H / 2` and
`oddDegreeCount H / 2 + H.cliqueNum`. -/
theorem edgeEulerianExtNum_bounds_of_events {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgoodc : Hᶜ ∈ commonNeighborEvent V) :
    IsEdgeEulerianExtendable H ∧
      oddDegreeCount H / 2 ≤ edgeEulerianExtNum H ∧
      edgeEulerianExtNum H ≤ oddDegreeCount H / 2 + H.cliqueNum := by
  obtain ⟨hext, _, hup_eul⟩ := eulerianExtNum_bounds_of_events hV hcon hgoodc
  have hextedge : IsEdgeEulerianExtendable H := hext.isEdgeEulerianExtendable
  obtain ⟨G', hle, hfin, hcard, hG'⟩ := eulerianExtNum_spec hext
  have hle_ext : edgeEulerianExtNum H ≤ eulerianExtNum H := by
    rw [← hcard]
    exact edgeEulerianExtNum_le hle hfin hG'.hasEdgeEulerianCircuit
  have hlow : oddDegreeCount H ≤ 2 * edgeEulerianExtNum H :=
    oddDegreeCount_le_two_mul_edgeEulerianExtNum hextedge
  exact ⟨hextedge, by omega, le_trans hle_ext hup_eul⟩

/-- On a finite vertex type of cardinality at least `3`, if `H` is connected and every pair of
distinct vertices has at least two common neighbors in `H`, then `H` is Eulerian reducible and
`eulerianRedNum H` lies between `oddDegreeCount H / 2` and `oddDegreeCount H / 2 + Hᶜ.cliqueNum`. -/
theorem eulerianRedNum_bounds_of_events {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgood2 : H ∈ twoCommonNeighborsEvent V) :
    IsEulerianReducible H ∧
      oddDegreeCount H / 2 ≤ eulerianRedNum H ∧
      eulerianRedNum H ≤ oddDegreeCount H / 2 + Hᶜ.cliqueNum := by
  classical
  have hgood : H ∈ commonNeighborEvent V :=
    twoCommonNeighborsEvent_subset_commonNeighborEvent V hgood2
  let T : Finset V := oddFinset H
  obtain ⟨hT_card, hT_even, hT_mem⟩ := oddFinset_card_and_even H
  obtain ⟨M₁, I, hIT, hI_even, hI_indep, hM₁_match, hM₁_adj, hM₁_card, hM₁_supp⟩ :=
    exists_maximal_matching_on_finset H.Adj (fun _ _ h ↦ h.symm) T hT_even
  have hI_clique_compl : Hᶜ.IsClique (I : Set V) := by
    intro x hx y hy hne
    exact compl_adj H x y |>.mpr ⟨hne, hI_indep hx hy hne⟩
  have hI_le_cliq : I.card ≤ Hᶜ.cliqueNum := hI_clique_compl.card_le_cliqueNum
  obtain ⟨M₂, hM₂_nd, hM₂_sep, hM₂_card, hM₂_uniq, hM₂_even⟩ :=
    exists_star_pairs_finset H.Adj (mem_commonNeighborEvent_iff.mp hgood) I hI_even hI_indep
  have hM₁_sub_H : (M₁ : Set (Sym2 V)) ⊆ H.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    exact hM₁_adj he
  have hM₂_sub_H : (M₂ : Set (Sym2 V)) ⊆ H.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rcases hM₂_sep he with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩
    exacts [hadj, hadj.symm]
  have hM₁_disj_M₂ : Disjoint M₁ M₂ := by
    refine Finset.disjoint_left.mpr fun e heM₁ heM₂ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    have hx_supp_I : x ∈ ((T \ I : Finset V) : Set V) :=
      hM₁_supp ▸ Set.mem_biUnion heM₁ (Sym2.mem_mk_left x y)
    have hy_supp_I : y ∈ ((T \ I : Finset V) : Set V) :=
      hM₁_supp ▸ Set.mem_biUnion heM₁ (Sym2.mem_mk_right x y)
    rcases hM₂_sep heM₂ with ⟨hxI, _, _⟩ | ⟨hyI, _, _⟩
    · exact (Finset.mem_sdiff.mp hx_supp_I).2 hxI
    · exact (Finset.mem_sdiff.mp hy_supp_I).2 hyI
  let M : Finset (Sym2 V) := M₁ ∪ M₂
  have hM_sub_H : (M : Set (Sym2 V)) ⊆ H.edgeSet := by
    rw [Finset.coe_union]
    exact Set.union_subset hM₁_sub_H hM₂_sub_H
  let F₁ : SimpleGraph V := fromEdgeSet (M₁ : Set (Sym2 V))
  let F₂ : SimpleGraph V := fromEdgeSet (M₂ : Set (Sym2 V))
  let F : SimpleGraph V := fromEdgeSet (M : Set (Sym2 V))
  have hF_eq : F = F₁ ⊔ F₂ := by
    simp only [F, F₁, F₂, M, Finset.coe_union, fromEdgeSet_union]
  have hdisj_F₁_F₂ : Disjoint F₁ F₂ := by
    rw [← disjoint_edgeSet, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet]
    exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (Finset.disjoint_coe.mpr hM₁_disj_M₂)
  let G_mod : SimpleGraph V := H.deleteEdges (M : Set (Sym2 V))
  have hle : G_mod ≤ H := H.deleteEdges_le _
  obtain ⟨hdegF₂_I, hdegF₂_notI⟩ := degree_fromEdgeSet_star_pairs hM₂_nd hM₂_uniq hM₂_even
  have hG_mod_even : ∀ v : V, Even (G_mod.neighborSet v).ncard := by
    intro v
    have hdeg_del : (G_mod.neighborSet v).ncard + F.degree v = H.degree v := by
      rw [G_mod.ncard_neighborSet]
      exact degree_deleteEdges_of_subset hM_sub_H v
    have hdegF : F.degree v = F₁.degree v + F₂.degree v := by
      rw [← F.ncard_neighborSet, hF_eq, (F₁ ⊔ F₂).ncard_neighborSet]
      exact degree_sup_of_disjoint hdisj_F₁_F₂ v
    by_cases hvI : v ∈ I
    · have hv_odd : Odd (H.degree v) := (hT_mem v).mp (hIT hvI)
      have hv_not_supp : v ∉ ⋃ e ∈ M₁, (e : Set V) := by
        rw [hM₁_supp]
        exact fun h ↦ (Finset.mem_sdiff.mp h).2 hvI
      have hdeg1 : F₁.degree v = 0 := (degree_fromEdgeSet_matching hM₁_match v).2 hv_not_supp
      have hdeg2 : F₂.degree v = 1 := hdegF₂_I v hvI
      obtain ⟨r, hr⟩ := hv_odd
      exact ⟨r, by omega⟩
    · have hev2 : Even (F₂.degree v) := hdegF₂_notI v hvI
      by_cases hvT : v ∈ T
      · have hv_odd : Odd (H.degree v) := (hT_mem v).mp hvT
        have hv_supp : v ∈ ⋃ e ∈ M₁, (e : Set V) := by
          rw [hM₁_supp]
          exact Finset.mem_sdiff.mpr ⟨hvT, hvI⟩
        have hdeg1 : F₁.degree v = 1 := (degree_fromEdgeSet_matching hM₁_match v).1 hv_supp
        obtain ⟨r₁, hr₁⟩ := hv_odd
        obtain ⟨r₂, hr₂⟩ := hev2
        exact ⟨r₁ - r₂, by omega⟩
      · have hv_even : Even (H.degree v) :=
          Nat.not_odd_iff_even.mp fun hodd ↦ hvT ((hT_mem v).mpr hodd)
        have hv_not_supp : v ∉ ⋃ e ∈ M₁, (e : Set V) := by
          rw [hM₁_supp]
          exact fun h ↦ hvT (Finset.mem_sdiff.mp h).1
        have hdeg1 : F₁.degree v = 0 := (degree_fromEdgeSet_matching hM₁_match v).2 hv_not_supp
        obtain ⟨r₁, hr₁⟩ := hv_even
        obtain ⟨r₂, hr₂⟩ := hev2
        exact ⟨r₁ - r₂, by omega⟩
  have hreach_M₂ : ∀ ⦃x y : V⦄, s(x, y) ∈ M₂ → G_mod.Reachable x y := by
    have hstep : ∀ ⦃w s : V⦄, w ∈ I → s ∉ I → H.Adj w s → s(w, s) ∈ M₂ → G_mod.Reachable w s := by
      intro w s hwI hsI hws he_ws
      have hws_ne : w ≠ s := hws.ne
      have h2 := mem_twoCommonNeighborsEvent_iff.mp hgood2 hws_ne
      have h2_fin : 1 < ({z : V | H.Adj w z ∧ H.Adj s z}.toFinset).card := by
        have hnc : ({z : V | H.Adj w z ∧ H.Adj s z}.toFinset).card =
            {z : V | H.Adj w z ∧ H.Adj s z}.ncard := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        omega
      obtain ⟨b₁, hb₁_mem, b₂, hb₂_mem, hb_ne⟩ := Finset.one_lt_card.mp h2_fin
      have hb₁ : H.Adj w b₁ ∧ H.Adj s b₁ := (Set.mem_toFinset.mp hb₁_mem)
      have hb₂ : H.Adj w b₂ ∧ H.Adj s b₂ := (Set.mem_toFinset.mp hb₂_mem)
      have hb_adj_w : ∀ b : V, (H.Adj w b ∧ H.Adj s b) → G_mod.Adj w b := by
        intro b ⟨hwb, hsb⟩
        have hb_not_I : b ∉ I := fun hbI ↦ hI_indep hwI hbI hwb.ne hwb
        have hbs_ne : b ≠ s := hsb.ne.symm
        have hw_not_M₁ : s(w, b) ∉ M₁ := fun hmem ↦ by
          have hw_supp : w ∈ ⋃ e ∈ M₁, (e : Set V) :=
            Set.mem_biUnion hmem (Sym2.mem_mk_left w b)
          rw [hM₁_supp, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe] at hw_supp
          exact hw_supp.2 hwI
        have hw_not_M₂ : s(w, b) ∉ M₂ := fun hmem ↦ by
          obtain ⟨z₀, hz₀, hz₀_u⟩ := hM₂_uniq w hwI
          have hbs_eq : b = s := (hz₀_u b hmem).trans (hz₀_u s he_ws).symm
          exact hbs_ne hbs_eq
        exact deleteEdges_adj.mpr ⟨hwb, by simp [M, hw_not_M₁, hw_not_M₂]⟩
      have hb_not_M₂ : ∀ b : V, (H.Adj w b ∧ H.Adj s b) → s(b, s) ∉ M₂ := by
        intro b ⟨hwb, _⟩ hmem
        have hb_not_I : b ∉ I := fun hbI ↦ hI_indep hwI hbI hwb.ne hwb
        rcases hM₂_sep hmem with ⟨hbI, _, _⟩ | ⟨hsI', _, _⟩
        exacts [hb_not_I hbI, hsI hsI']
      by_cases hb₁_M₁ : s(b₁, s) ∈ M₁
      · have hb₂_not_M₁ : s(b₂, s) ∉ M₁ := fun hb₂_M₁ ↦ by
          have hne_e : s(b₁, s) ≠ s(b₂, s) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact hb_ne rfl
            · exact hb₁.2.ne rfl
          exact hM₁_match.2 hb₁_M₁ hb₂_M₁ hne_e s
            (Sym2.mem_mk_right b₁ s) (Sym2.mem_mk_right b₂ s)
        have hadj_wb₂ : G_mod.Adj w b₂ := hb_adj_w b₂ hb₂
        have hadj_b₂s : G_mod.Adj b₂ s :=
          deleteEdges_adj.mpr ⟨hb₂.2.symm, by simp [M, hb₂_not_M₁, hb_not_M₂ b₂ hb₂]⟩
        exact hadj_wb₂.reachable.trans hadj_b₂s.reachable
      · have hadj_wb₁ : G_mod.Adj w b₁ := hb_adj_w b₁ hb₁
        have hadj_b₁s : G_mod.Adj b₁ s :=
          deleteEdges_adj.mpr ⟨hb₁.2.symm, by simp [M, hb₁_M₁, hb_not_M₂ b₁ hb₁]⟩
        exact hadj_wb₁.reachable.trans hadj_b₁s.reachable
    intro x y hmem
    rcases hM₂_sep hmem with ⟨hxI, hyI, hxy⟩ | ⟨hyI, hxI, hyx⟩
    · exact hstep hxI hyI hxy hmem
    · exact (hstep hyI hxI hyx (Sym2.eq_swap ▸ hmem)).symm
  have hreach_not_M₁ : ∀ ⦃a b : V⦄, H.Adj a b → s(a, b) ∉ M₁ → G_mod.Reachable a b := by
    intro a b hab hnot1
    by_cases h2 : s(a, b) ∈ M₂
    · exact hreach_M₂ h2
    · exact (deleteEdges_adj.mpr ⟨hab, by simp [M, hnot1, h2]⟩).reachable
  have hG_mod_con : G_mod.Connected := by
    refine connected_of_adj_reachable hcon fun x y hxy ↦ ?_
    by_cases heM₁ : s(x, y) ∈ M₁
    · obtain ⟨z, hxz, hyz⟩ := mem_commonNeighborEvent_iff.mp hgood hxy.ne
      have hxz_not_M₁ : s(x, z) ∉ M₁ := fun hmem ↦ by
        have hne_e : s(x, y) ≠ s(x, z) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, hyz_eq⟩ | ⟨_, hyx_eq⟩
          · exact hyz.ne hyz_eq
          · exact hxy.ne hyx_eq.symm
        exact hM₁_match.2 heM₁ hmem hne_e x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)
      have hyz_not_M₁ : s(y, z) ∉ M₁ := fun hmem ↦ by
        have hne_e : s(x, y) ≠ s(y, z) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨hxy_eq, _⟩ | ⟨hxz_eq, _⟩
          · exact hxy.ne hxy_eq
          · exact hxz.ne hxz_eq
        exact hM₁_match.2 heM₁ hmem hne_e y (Sym2.mem_mk_right x y) (Sym2.mem_mk_left y z)
      exact (hreach_not_M₁ hxz hxz_not_M₁).trans (hreach_not_M₁ hyz hyz_not_M₁).symm
    · exact hreach_not_M₁ hxy heM₁
  have hG_mod_eul : IsEulerianGraph G_mod :=
    (isEulerianGraph_iff_connected_and_even (by omega)).mpr ⟨hG_mod_con, hG_mod_even⟩
  have hsdiff_eq : H.edgeSet \ G_mod.edgeSet = (M : Set (Sym2 V)) := by
    rw [edgeSet_deleteEdges, Set.sdiff_sdiff_right_self]
    exact Set.inter_eq_self_of_subset_right hM_sub_H
  have hred : IsEulerianReducible H :=
    ⟨G_mod, hle, hG_mod_eul.nonempty_edgeSet, Set.toFinite _, hG_mod_eul⟩
  have hlow : oddDegreeCount H ≤ 2 * eulerianRedNum H :=
    oddDegreeCount_le_two_mul_eulerianRedNum hred
  have hup_card : (H.edgeSet \ G_mod.edgeSet).ncard = M₁.card + M₂.card := by
    rw [hsdiff_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hM₁_disj_M₂]
  have hup : eulerianRedNum H ≤ M₁.card + M₂.card := by
    rw [← hup_card]
    exact eulerianRedNum_le hle hG_mod_eul.nonempty_edgeSet (Set.toFinite _) hG_mod_eul
  obtain ⟨k_even, hk_even⟩ := hI_even
  have hT_div : T.card / 2 = oddDegreeCount H / 2 := by rw [hT_card]
  exact ⟨hred, by omega, by omega⟩

/-- On a finite vertex type of cardinality at least `3`, if `H` is connected and every pair of
distinct vertices has at least two common neighbors in `H`, then `H` is edge-Eulerian reducible and
`edgeEulerianRedNum H` lies between `oddDegreeCount H / 2` and
`oddDegreeCount H / 2 + Hᶜ.cliqueNum`. -/
theorem edgeEulerianRedNum_bounds_of_events {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {H : SimpleGraph V}
    (hcon : H.Connected) (hgood2 : H ∈ twoCommonNeighborsEvent V) :
    IsEdgeEulerianReducible H ∧
      oddDegreeCount H / 2 ≤ edgeEulerianRedNum H ∧
      edgeEulerianRedNum H ≤ oddDegreeCount H / 2 + Hᶜ.cliqueNum := by
  obtain ⟨hred, _, hup_eul⟩ := eulerianRedNum_bounds_of_events hV hcon hgood2
  have hrededge : IsEdgeEulerianReducible H := hred.isEdgeEulerianReducible
  obtain ⟨G', hle, hne, hfin, hcard, hG'⟩ := eulerianRedNum_spec hred
  have hle_red : edgeEulerianRedNum H ≤ eulerianRedNum H := by
    rw [← hcard]
    exact edgeEulerianRedNum_le hle hne hfin hG'.hasEdgeEulerianCircuit
  have hlow : oddDegreeCount H ≤ 2 * edgeEulerianRedNum H :=
    oddDegreeCount_le_two_mul_edgeEulerianRedNum hrededge
  exact ⟨hrededge, by omega, le_trans hle_red hup_eul⟩

end DeterministicExtAndRed

section ReductionStepCounterexample

/-- Explicit `6`-vertex graph witnessing that a single common neighbor per vertex pair is
insufficient to keep the intermediate graph connected during the second phase of the reduction
construction. Its edges are `{0,1}`, `{0,2}`, `{0,3}`, `{1,2}`, `{1,3}`, `{1,4}`, `{1,5}`, `{2,4}`,
and `{3,5}`. -/
def reductionStepCounterexample : SimpleGraph (Fin 6) :=
  fromEdgeSet
    (({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(3, 5)} :
        Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

/-- Definitional expansion of `Papers.arxiv_2103_00770.reductionStepCounterexample`. -/
theorem reductionStepCounterexample_def :
    reductionStepCounterexample =
      fromEdgeSet
        (({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(3, 5)} :
            Finset (Sym2 (Fin 6))) :
          Set (Sym2 (Fin 6))) :=
  rfl

/-- Adjacency characterization for `Papers.arxiv_2103_00770.reductionStepCounterexample`. -/
@[simp, grind =]
theorem reductionStepCounterexample_adj (u v : Fin 6) :
    reductionStepCounterexample.Adj u v ↔
      s(u, v) ∈
          ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(3, 5)} :
            Finset (Sym2 (Fin 6))) ∧
        u ≠ v :=
  Iff.rfl

private def reductionStepAdjBool (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 0, 2 | 2, 0 => true
  | 0, 3 | 3, 0 => true
  | 1, 2 | 2, 1 => true
  | 1, 3 | 3, 1 => true
  | 1, 4 | 4, 1 => true
  | 1, 5 | 5, 1 => true
  | 2, 4 | 4, 2 => true
  | 3, 5 | 5, 3 => true
  | _, _ => false

private lemma reductionStepCounterexample_adj_iff_bool (u v : Fin 6) :
    reductionStepCounterexample.Adj u v ↔ reductionStepAdjBool u v = true := by
  rw [reductionStepCounterexample_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  fin_cases u <;> fin_cases v <;> simp [reductionStepAdjBool]

/-- Computable decidability of adjacency in
`Papers.arxiv_2103_00770.reductionStepCounterexample`. -/
instance instDecidableRelReductionStepCounterexampleAdj :
    DecidableRel reductionStepCounterexample.Adj :=
  fun u v ↦ decidable_of_iff' _ (reductionStepCounterexample_adj u v)

private lemma reductionStepCounterexample_degree :
    reductionStepCounterexample.degree 0 = 3 ∧
    reductionStepCounterexample.degree 1 = 5 ∧
    reductionStepCounterexample.degree 2 = 3 ∧
    reductionStepCounterexample.degree 3 = 3 ∧
    reductionStepCounterexample.degree 4 = 2 ∧
    reductionStepCounterexample.degree 5 = 2 := by
  have hdeg : ∀ v : Fin 6,
      reductionStepCounterexample.degree v =
        (Finset.univ.filter fun w : Fin 6 ↦ reductionStepAdjBool v w = true).card := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact reductionStepCounterexample_adj_iff_bool v w
  simp only [hdeg]
  decide

/-- `Papers.arxiv_2103_00770.reductionStepCounterexample` satisfies `connectedEvent`,
`commonNeighborEvent`, `oddDegreeEvent` (for all `ε > 0`), and `cliqueBoundEvent` on its
complement, has odd-degree vertex set `{0, 1, 2, 3}`, admits the maximal odd-degree matching
`{{0, 1}}` leaving the independent set `{2, 3}` with common neighbor `0`, has `1 ∉ {2, 3}` as the
unique common neighbor of `0` and `2`, and disconnects `0` after removing `{2, 0}` and `{3, 0}`
from the post-matching graph because `{1, 0}` was already removed in the matching phase. -/
theorem reductionStepCounterexample_disproves_single_common_neighbor_step :
    reductionStepCounterexample ∈ connectedEvent (Fin 6) ∧
    reductionStepCounterexample ∈ commonNeighborEvent (Fin 6) ∧
    (∀ ε : ℝ, 0 < ε → reductionStepCounterexample ∈ oddDegreeEvent (Fin 6) ε) ∧
    reductionStepCounterexampleᶜ ∈ cliqueBoundEvent (Fin 6) ∧
    {v : Fin 6 | Odd (reductionStepCounterexample.degree v)} = ({0, 1, 2, 3} : Set (Fin 6)) ∧
    reductionStepCounterexample.Adj 0 1 ∧
    reductionStepCounterexample.IsIndepSet ({2, 3} : Set (Fin 6)) ∧
    (reductionStepCounterexample.Adj 2 0 ∧ reductionStepCounterexample.Adj 3 0) ∧
    ((reductionStepCounterexample.deleteEdges {s(0, 1)}).Adj 2 0 ∧
      (reductionStepCounterexample.deleteEdges {s(0, 1)}).Adj 3 0) ∧
    (∀ b : Fin 6,
      reductionStepCounterexample.Adj 0 b ∧ reductionStepCounterexample.Adj 2 b ↔ b = 1) ∧
    ¬ ((reductionStepCounterexample.deleteEdges {s(0, 1)}).deleteEdges {s(2, 0), s(3, 0)}).Adj 1 0 ∧
    ¬ ((reductionStepCounterexample.deleteEdges {s(0, 1)}).deleteEdges
        {s(2, 0), s(3, 0)}).Connected := by
  have hgood_b : ∀ u v : Fin 6, u ≠ v →
      ∃ z : Fin 6, reductionStepAdjBool u z = true ∧ reductionStepAdjBool v z = true := by
    decide
  have hgood : reductionStepCounterexample ∈ commonNeighborEvent (Fin 6) := by
    rw [mem_commonNeighborEvent_iff]
    intro u v huv
    obtain ⟨z, h1, h2⟩ := hgood_b u v huv
    exact ⟨z, (reductionStepCounterexample_adj_iff_bool u z).mpr h1,
      (reductionStepCounterexample_adj_iff_bool v z).mpr h2⟩
  have hcon : reductionStepCounterexample ∈ connectedEvent (Fin 6) :=
    commonNeighborEvent_subset_connectedEvent (Fin 6) hgood
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := reductionStepCounterexample_degree
  have hodd_iff : ∀ v : Fin 6,
      Odd (reductionStepCounterexample.degree v) ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    fin_cases v
    · dsimp; rw [hd0]; decide
    · dsimp; rw [hd1]; decide
    · dsimp; rw [hd2]; decide
    · dsimp; rw [hd3]; decide
    · dsimp; rw [hd4]; decide
    · dsimp; rw [hd5]; decide
  have hodd_set :
      {v : Fin 6 | Odd (reductionStepCounterexample.degree v)} = ({0, 1, 2, 3} : Set (Fin 6)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hodd_iff]
  have hodd_cnt : oddDegreeCount reductionStepCounterexample = 4 := by
    rw [oddDegreeCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun v : Fin 6 ↦ Odd (reductionStepCounterexample.degree v)) =
        ({0, 1, 2, 3} : Finset (Fin 6)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hodd_iff]
    rw [hfilt]
    decide
  have hodd_ev : ∀ ε : ℝ, 0 < ε → reductionStepCounterexample ∈ oddDegreeEvent (Fin 6) ε := by
    intro ε hε
    rw [mem_oddDegreeEvent_iff, hodd_cnt, Fintype.card_fin]
    have hpow_ge : Real.sqrt 6 ≤ (6 : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsq : (1 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    push_cast
    constructor <;> linarith
  have hcliq_le : reductionStepCounterexampleᶜ.cliqueNum ≤ 3 := by
    refine csSup_le' fun n ⟨s, hs⟩ ↦ ?_
    rw [← hs.card_eq]
    have hle1 : ∀ a b : Fin 6, reductionStepCounterexample.Adj a b →
        (s ∩ ({a, b} : Finset (Fin 6))).card ≤ 1 := by
      intro a b hab
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      by_contra hxy
      have hx_s : x ∈ s := (Finset.mem_inter.mp hx).1
      have hy_s : y ∈ s := (Finset.mem_inter.mp hy).1
      have hc_adj : ¬ reductionStepCounterexample.Adj x y := (hs.isClique hx_s hy_s hxy).2
      have hx_ab := Finset.mem_insert.mp (Finset.mem_inter.mp hx).2
      have hy_ab := Finset.mem_insert.mp (Finset.mem_inter.mp hy).2
      rcases hx_ab with rfl | hx_b <;> rcases hy_ab with rfl | hy_b
      · exact hxy rfl
      · rw [Finset.mem_singleton.mp hy_b] at hc_adj
        exact hc_adj hab
      · rw [Finset.mem_singleton.mp hx_b] at hc_adj
        exact hc_adj hab.symm
      · exact hxy ((Finset.mem_singleton.mp hx_b).trans (Finset.mem_singleton.mp hy_b).symm)
    have h01 : (s ∩ ({0, 1} : Finset (Fin 6))).card ≤ 1 :=
      hle1 0 1 ((reductionStepCounterexample_adj_iff_bool 0 1).mpr rfl)
    have h24 : (s ∩ ({2, 4} : Finset (Fin 6))).card ≤ 1 :=
      hle1 2 4 ((reductionStepCounterexample_adj_iff_bool 2 4).mpr rfl)
    have h35 : (s ∩ ({3, 5} : Finset (Fin 6))).card ≤ 1 :=
      hle1 3 5 ((reductionStepCounterexample_adj_iff_bool 3 5).mpr rfl)
    have hcover : s ⊆ ({0, 1} : Finset (Fin 6)) ∪ ({2, 4} ∪ {3, 5}) := by
      intro x _
      fin_cases x <;> decide
    have hsub : s ⊆ (s ∩ {0, 1}) ∪ ((s ∩ {2, 4}) ∪ (s ∩ {3, 5})) := by
      intro x hx
      have hcov := hcover hx
      simp only [Finset.mem_union, Finset.mem_inter] at hcov ⊢
      tauto
    calc
      s.card ≤ ((s ∩ {0, 1}) ∪ ((s ∩ {2, 4}) ∪ (s ∩ {3, 5}))).card := Finset.card_le_card hsub
      _ ≤ (s ∩ {0, 1}).card + ((s ∩ {2, 4}) ∪ (s ∩ {3, 5})).card := Finset.card_union_le _ _
      _ ≤ (s ∩ {0, 1}).card + ((s ∩ {2, 4}).card + (s ∩ {3, 5}).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  have hcliq_ev : reductionStepCounterexampleᶜ ∈ cliqueBoundEvent (Fin 6) := by
    rw [mem_cliqueBoundEvent_iff, Fintype.card_fin]
    have hlog6 : (1 : ℝ) ≤ Real.log 6 := by
      have hexp1 : Real.exp 1 ≤ 6 := by
        have hb := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
        linarith
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp1
    have hsqrt6 : (2 : ℝ) ≤ Real.sqrt 6 := by
      have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h4]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hprod : (4 : ℝ) ≤ 2 * Real.sqrt 6 * Real.log 6 := by
      nlinarith
    have hcast : (reductionStepCounterexampleᶜ.cliqueNum : ℝ) ≤ 3 := by exact_mod_cast hcliq_le
    push_cast
    linarith
  have hadj01 : reductionStepCounterexample.Adj 0 1 :=
    (reductionStepCounterexample_adj_iff_bool 0 1).mpr rfl
  have hindep : reductionStepCounterexample.IsIndepSet ({2, 3} : Set (Fin 6)) := by
    intro u hu v hv hne
    rcases Set.mem_insert_iff.mp hu with rfl | hu3 <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv3
    · exact (hne rfl).elim
    · rw [Set.mem_singleton_iff.mp hv3, reductionStepCounterexample_adj_iff_bool]
      decide
    · rw [Set.mem_singleton_iff.mp hu3, reductionStepCounterexample_adj_iff_bool]
      decide
    · exact (hne ((Set.mem_singleton_iff.mp hu3).trans (Set.mem_singleton_iff.mp hv3).symm)).elim
  have hadj_23_0 : reductionStepCounterexample.Adj 2 0 ∧ reductionStepCounterexample.Adj 3 0 :=
    ⟨(reductionStepCounterexample_adj_iff_bool 2 0).mpr rfl,
      (reductionStepCounterexample_adj_iff_bool 3 0).mpr rfl⟩
  let F_mod : SimpleGraph (Fin 6) := reductionStepCounterexample.deleteEdges {s(0, 1)}
  have hadj_Fmod : F_mod.Adj 2 0 ∧ F_mod.Adj 3 0 :=
    ⟨deleteEdges_adj.mpr ⟨hadj_23_0.1, by decide⟩, deleteEdges_adj.mpr ⟨hadj_23_0.2, by decide⟩⟩
  have huniq_b : ∀ b : Fin 6,
      reductionStepCounterexample.Adj 0 b ∧ reductionStepCounterexample.Adj 2 b ↔ b = 1 := by
    intro b
    simp only [reductionStepCounterexample_adj_iff_bool]
    fin_cases b <;> decide
  let F_new : SimpleGraph (Fin 6) := F_mod.deleteEdges {s(2, 0), s(3, 0)}
  have hnot_adj10 : ¬ F_new.Adj 1 0 := by
    simp only [F_new, F_mod, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      reductionStepCounterexample_adj_iff_bool]
    decide
  have hnot_con : ¬ F_new.Connected := by
    intro hFnew_con
    have hns0 : F_new.neighborSet 0 = ∅ := by
      ext x
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false, F_new, F_mod,
        deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        reductionStepCounterexample_adj_iff_bool]
      fin_cases x <;> decide
    exact not_reachable_of_neighborSet_left_eq_empty (by decide : (0 : Fin 6) ≠ 1) hns0
      (hFnew_con 0 1)
  exact ⟨hcon, hgood, hodd_ev, hcliq_ev, hodd_set, hadj01, hindep, hadj_23_0, hadj_Fmod,
    huniq_b, hnot_adj10, hnot_con⟩

end ReductionStepCounterexample

end Papers.arxiv_2103_00770
