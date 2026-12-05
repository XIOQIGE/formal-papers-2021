module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.CycleTournamentSmall

/-!
# Extremal Threshold Upper Bounds (`arXiv:2106.00212`)

This module formalizes Equation `(\ref{e2})`, Theorem `\ref{th1}`, Huang–Zhan's threshold
`z(1) = 4`, and Theorem `\ref{th2}` (`z(t) ≤ 6t + 1`) by combining incident-degree handshaking
with the cycle–cycle and cycle–tournament obstructions established in previous modules.

## Main declarations

- `arcCount_le_choose_two_of_isWalkFamilyFree`, `walkExtremalNumber_eq_choose_two`:
  Equation `(\ref{e2})` showing `ex(n', \mathscr{F}_{k, t+1}) = n'(n' - 1)/2` for
  `2 * aHalf t + 2 ≤ n'` and `max (2t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k` (with `n' - 1 ≤ k`)
- `isTransThresholdFor_max`, `walkTransThreshold_le_max`: Theorem `\ref{th1}`
  bounding `z(t) ≤ max (2t + 1) (2 * aHalf t + 3)` for every `1 ≤ t`
- `isTransThresholdFor_one_four`, `walkTransThreshold_one_eq_four`: exact
  threshold `z(1) = 4`
- `isTransThresholdFor_six_mul_add_one`, `walkTransThreshold_le_six_mul_add_one`,
  `isWalkExtremal_iff_isTransTournament_of_six_mul_add_one`: Theorem `\ref{th2}`
  characterizing `EX(n, \mathscr{F}_{k, t+1})` as transitive tournaments for `k ≥ n - 1 ≥ 6t + 1`

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 78–83): `isTransThresholdFor_one_four`,
    `walkTransThreshold_one_eq_four`, `isTransThresholdFor_six_mul_add_one`,
    `walkTransThreshold_le_six_mul_add_one`,
    `isWalkExtremal_iff_isTransTournament_of_six_mul_add_one`
  - Section 1 (``, lines 93–97): `isTransThresholdFor_max`,
    `walkTransThreshold_le_max`
  - Section 2 (``, lines 174–209): `arcCount_le_choose_two_of_isWalkFamilyFree`,
    `walkExtremalNumber_eq_choose_two`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section Helpers
variable {V : Type*}

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma choose_two_sub_pred_choose_two {n : ℕ} (hn : 1 ≤ n) :
    n.choose 2 - (n - 1).choose 2 = n - 1 := by
  have h1 : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  have h2 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := two_mul_choose_two (n - 1)
  have hring : n * (n - 1) = (n - 1) * (n - 2) + 2 * (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | h2n
    · simp
    · zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
  omega

private def loopCycle {D : Digraph V} {u : V} (hu : D.Adj u u) : D.IndexedCycle 1 where
  vertex _ := u
  injective _ _ _ := Subsingleton.elim _ _
  adj_step _ := hu

private def twoCycleOfAdj {D : Digraph V} {u v : V} (hne : u ≠ v)
    (huv : D.Adj u v) (hvu : D.Adj v u) : D.IndexedCycle 2 where
  vertex i := if i = 0 then u else v
  injective a b h := by fin_cases a <;> fin_cases b <;> simp_all [hne.symm]
  adj_step i := by fin_cases i <;> [exact huv; exact hvu]

private lemma loopCycle_ne_twoCycle {D : Digraph V} {u v w : V} (hw : w ≠ u)
    (hu : D.Adj u u) (hvw : D.Adj v w) (hwv : D.Adj w v) (hne : v ≠ w) :
    IndexedCycle.toDigraph (loopCycle hu) ≠
      IndexedCycle.toDigraph (twoCycleOfAdj hne hvw hwv) := by
  intro heq
  have ha : (IndexedCycle.toDigraph (twoCycleOfAdj hne hvw hwv)).Adj v w := ⟨0, rfl, rfl⟩
  rw [← heq] at ha
  obtain ⟨_, _, hi2⟩ := ha
  exact hw hi2.symm

private lemma twoCycle_ne_of_ne {D : Digraph V} {u v₁ v₂ : V}
    (hne₁ : u ≠ v₁) (hne₂ : u ≠ v₂) (h12 : v₁ ≠ v₂)
    (h1a : D.Adj u v₁) (h1b : D.Adj v₁ u) (h2a : D.Adj u v₂) (h2b : D.Adj v₂ u) :
    IndexedCycle.toDigraph (twoCycleOfAdj hne₁ h1a h1b) ≠
      IndexedCycle.toDigraph (twoCycleOfAdj hne₂ h2a h2b) := by
  intro heq
  have ha : (IndexedCycle.toDigraph (twoCycleOfAdj hne₁ h1a h1b)).Adj u v₁ := ⟨0, rfl, rfl⟩
  rw [heq] at ha
  obtain ⟨i, hi1, hi2⟩ := ha
  fin_cases i
  · exact h12 hi2.symm
  · exact hne₂ hi1.symm

private lemma no_twoCycle_at_loop_of_free {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * Nat.clog 2 (t + 1) ≤ k)
    {u v : V} (hu : D.Adj u u) (hne : v ≠ u) : ¬ (D.Adj u v ∧ D.Adj v u) := by
  rintro ⟨huv, hvu⟩
  let C₁ := loopCycle hu
  let C₂ := twoCycleOfAdj hne.symm huv hvu
  exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle le_rfl (by decide) C₁ C₂
    (loopCycle_ne_twoCycle hne hu huv hvu hne.symm) ⟨0, 0, rfl⟩
    (by simpa [show Nat.lcm 1 2 = 2 by decide] using hk))

private lemma no_arc_between_loops_of_free {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : t + 1 ≤ k)
    {u v : V} (hne : u ≠ v) (hu : D.Adj u u) (hv : D.Adj v v) :
    ¬ (D.Adj u v ∨ D.Adj v u) := by
  intro hadj
  let C₁ := loopCycle hu
  let C₂ := loopCycle hv
  have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact hne h.symm
  exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle le_rfl le_rfl C₁ C₂
    (IndexedCycle.toDigraph_ne_of_disjoint le_rfl C₁ C₂ hdisj) ⟨0, 0, hadj⟩
    (by simpa [show Nat.lcm 1 1 = 1 by decide] using hk))

private lemma no_twoCycle_other_at_vertex_of_free {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * Nat.clog 2 (t + 1) ≤ k)
    {u v₁ v₂ : V} (hne₁ : u ≠ v₁) (hne₂ : u ≠ v₂) (h12 : v₁ ≠ v₂)
    (h1a : D.Adj u v₁) (h1b : D.Adj v₁ u) (h2a : D.Adj u v₂) (h2b : D.Adj v₂ u) :
    False :=
  absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide)
    (twoCycleOfAdj hne₁ h1a h1b) (twoCycleOfAdj hne₂ h2a h2b)
    (twoCycle_ne_of_ne hne₁ hne₂ h12 h1a h1b h2a h2b) ⟨0, 0, rfl⟩
    (by simpa [show Nat.lcm 2 2 = 2 by decide] using hk))

private lemma no_loop_adj_loop_or_twoCycle_of_free {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * t + 1 ≤ k)
    {u w : V} (hu : D.Adj u u) (hwu : w ≠ u) (hadj : D.Adj u w ∨ D.Adj w u) :
    ¬ D.Adj w w ∧ ∀ z : V, z ≠ w → z ≠ u → ¬ (D.Adj w z ∧ D.Adj z w) := by
  refine ⟨fun hw ↦ no_arc_between_loops_of_free hfree (by omega) hwu.symm hu hw hadj, ?_⟩
  rintro z hzw hzu ⟨hwz, hzw'⟩
  let C₁ := loopCycle hu
  let C₂ := twoCycleOfAdj hzw.symm hwz hzw'
  have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨j, hj⟩
    fin_cases j
    · exact hwu hj
    · exact hzu hj
  exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle le_rfl (by decide) C₁ C₂
    (IndexedCycle.toDigraph_ne_of_disjoint le_rfl C₁ C₂ hdisj) ⟨0, 0, hadj⟩
    (by rw [show Nat.lcm 1 2 = 2 by decide]; omega))

private lemma no_twoCycle_adj_loop_or_twoCycle_of_free {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk5 : 2 * Nat.clog 2 (t + 1) ≤ k)
    (hk1 : 2 * t + 1 ≤ k) {u v w : V} (huv_ne : u ≠ v) (huv : D.Adj u v) (hvu : D.Adj v u)
    (hwu : w ≠ u) (hwv : w ≠ v) (hadj : D.Adj v w ∨ D.Adj w v) :
    ¬ D.Adj w w ∧ ∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w) := by
  let C₁ := twoCycleOfAdj huv_ne.symm hvu huv
  refine ⟨fun hw ↦ ?_, fun z hzw ⟨hwz, hzw'⟩ ↦ ?_⟩
  · let C₂ := loopCycle hw
    have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨_, hj⟩
      fin_cases i
      · exact hwv hj
      · exact hwu hj
    exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle (by decide) le_rfl C₁ C₂
      (IndexedCycle.toDigraph_ne_of_disjoint (by decide) C₁ C₂ hdisj) ⟨0, 0, hadj⟩
      (by rw [show Nat.lcm 2 1 = 2 by decide]; omega))
  · rcases eq_or_ne z v with rfl | hzv
    · exact no_twoCycle_other_at_vertex_of_free hfree hk5 huv_ne.symm hwv.symm hwu.symm
        hvu huv hzw' hwz
    · rcases eq_or_ne z u with rfl | hzu
      · exact no_twoCycle_other_at_vertex_of_free hfree hk5 huv_ne hwu.symm hwv.symm
          huv hvu hzw' hwz
      · let C₂ := twoCycleOfAdj hzw.symm hwz hzw'
        have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
          rw [Set.disjoint_left]
          rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
          fin_cases i <;> fin_cases j
          · exact hwv hj
          · exact hzv hj
          · exact hwu hj
          · exact hzu hj
        exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle (by decide)
          (by decide) C₁ C₂ (IndexedCycle.toDigraph_ne_of_disjoint (by decide) C₁ C₂ hdisj)
          ⟨0, 0, hadj⟩
          (by rw [show Nat.lcm 2 2 = 2 by decide]; omega))

private lemma incidentDegree_compl_loop_bound [Fintype V] {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk5 : 2 * Nat.clog 2 (t + 1) ≤ k) (hk1 : t + 1 ≤ k)
    (L : Finset V) (hL_mem : ∀ u : V, u ∈ L ↔ D.Adj u u) {u : V} (hu : u ∈ L) :
    incidentDegree D u ≤ 1 + (Fintype.card V - #L) ∧
      (incidentDegree D u = 1 + (Fintype.card V - #L) →
        ∀ w ∉ L, D.Adj u w ∨ D.Adj w u) := by
  classical
  have huL : D.Adj u u := (hL_mem u).mp hu
  let out' := (Finset.univ.filter fun w ↦ D.Adj u w).erase u
  let in' := (Finset.univ.filter fun w ↦ D.Adj w u).erase u
  have hout : #out' + 1 = D.outDegree u := by
    rw [outDegree_eq_card_filter]
    exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, huL⟩)
  have hin : #in' + 1 = D.inDegree u := by
    rw [inDegree_eq_card_filter]
    exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, huL⟩)
  have hdeg_def : incidentDegree D u = #out' + #in' + 1 := by
    rw [incidentDegree_def]
    split_ifs
    omega
  have hdisj : Disjoint out' in' := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw1
    have h1 : D.Adj u w := (mem_filter.mp (Finset.mem_of_mem_erase hw1)).2
    have h2 : D.Adj w u := (mem_filter.mp (Finset.mem_of_mem_erase hw2)).2
    exact no_twoCycle_at_loop_of_free hfree hk5 huL hwu ⟨h1, h2⟩
  have hsub : out' ∪ in' ⊆ Lᶜ := by
    intro w hw
    rw [mem_compl, hL_mem w]
    intro hww
    simp only [out', in', mem_union, mem_erase, ne_eq, mem_filter, mem_univ, true_and] at hw
    rcases hw with ⟨hwu, huw⟩ | ⟨hwu, hwu'⟩
    · exact no_arc_between_loops_of_free hfree hk1 (Ne.symm hwu) huL hww (.inl huw)
    · exact no_arc_between_loops_of_free hfree hk1 (Ne.symm hwu) huL hww (.inr hwu')
  have hcard_compl : #Lᶜ = Fintype.card V - #L := Finset.card_compl L
  have hle_union : #(out' ∪ in') ≤ Fintype.card V - #L :=
    (Finset.card_le_card hsub).trans_eq hcard_compl
  rw [Finset.card_union_of_disjoint hdisj] at hle_union
  refine ⟨by omega, fun heq w hw ↦ ?_⟩
  have hcard_eq : #Lᶜ ≤ #(out' ∪ in') := by
    rw [hcard_compl, Finset.card_union_of_disjoint hdisj]
    omega
  have hunion_eq : out' ∪ in' = Lᶜ := Finset.eq_of_subset_of_card_le hsub hcard_eq
  have hw' : w ∈ out' ∪ in' := hunion_eq ▸ mem_compl.mpr hw
  simp only [out', in', mem_union, mem_erase, mem_filter, mem_univ, true_and] at hw'
  rcases hw' with ⟨_, h⟩ | ⟨_, h⟩
  exacts [.inl h, .inr h]

private lemma adj_or_adj_of_incidentDegree_eq_sub_one [Fintype V] {D : Digraph V} {w : V}
    (hnoloop : ¬ D.Adj w w) (hno2 : ∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w))
    (hdeg : incidentDegree D w = Fintype.card V - 1) :
    ∀ z : V, z ≠ w → D.Adj w z ∨ D.Adj z w := by
  classical
  let outS := Finset.univ.filter fun z ↦ D.Adj w z
  let inS := Finset.univ.filter fun z ↦ D.Adj z w
  have hdisj : Disjoint outS inS := Finset.disjoint_filter.mpr fun z _ hwz hzw ↦ by
    rcases eq_or_ne z w with rfl | hne
    · exact hnoloop hwz
    · exact hno2 z hne ⟨hwz, hzw⟩
  have hsub : outS ∪ inS ⊆ Finset.univ.erase w := by
    intro z hz
    simp only [outS, inS, mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq] at hz ⊢
    rcases hz with hwz | hzw
    · exact ⟨fun h ↦ hnoloop (h ▸ hwz), trivial⟩
    · exact ⟨fun h ↦ hnoloop (h ▸ hzw), trivial⟩
  have hcard_sum : #(outS ∪ inS) = Fintype.card V - 1 := by
    rw [Finset.card_union_of_disjoint hdisj]
    rw [incidentDegree_def] at hdeg
    simpa [outS, inS, hnoloop, outDegree_eq_card_filter, inDegree_eq_card_filter] using hdeg
  have hunion_eq : outS ∪ inS = Finset.univ.erase w :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard_sum, Finset.card_erase_of_mem (mem_univ w), Finset.card_univ])
  intro z hzw
  have hz' : z ∈ outS ∪ inS := hunion_eq ▸ Finset.mem_erase.mpr ⟨hzw, mem_univ z⟩
  simp only [outS, inS, mem_union, mem_filter, mem_univ, true_and] at hz'
  exact hz'

private lemma isTournament_induce_of_compl_cond [Fintype V] {D : Digraph V} (T : Finset V)
    (hcond : ∀ w ∈ T, ¬ D.Adj w w ∧ (∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w)) ∧
      incidentDegree D w = Fintype.card V - 1) :
    (D.induce (T : Set V)).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun w hw ↦ (hcond w.1 w.2).1 (induce_adj.mp hw), fun u v hne ↦ ?_⟩
  have hne' : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
  have ⟨hnoloop, hno2, hdeg⟩ := hcond u.1 u.2
  have hor := adj_or_adj_of_incidentDegree_eq_sub_one hnoloop hno2 hdeg v.1 hne'.symm
  rw [induce_adj, induce_adj]
  exact ⟨fun huv hvu ↦ hno2 v.1 hne'.symm ⟨huv, hvu⟩, fun hnot ↦ hor.resolve_right hnot⟩

private lemma exists_obstruction_of_choose_two_lt_arcCount [Fintype V] {D : Digraph V}
    {n' k t : ℕ} (hn' : Fintype.card V = n') (hn4 : 4 ≤ n')
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk5 : 2 * Nat.clog 2 (t + 1) ≤ k)
    (hk1 : 2 * t + 1 ≤ k) (harc : n'.choose 2 + 1 ≤ D.arcCount) :
    (∃ C₁ : D.IndexedCycle 1, ∃ T : Finset V,
      #T = n' - 1 ∧ C₁.vertex 0 ∉ T ∧ (D.induce (T : Set V)).IsTournament ∧
      ∀ x ∈ T, D.Adj (C₁.vertex 0) x ∨ D.Adj x (C₁.vertex 0)) ∨
    (∃ v₁ v₂ : V, ∃ T : Finset V, v₁ ≠ v₂ ∧ #T = n' - 2 ∧ v₁ ∉ T ∧ v₂ ∉ T ∧
      D.Adj v₁ v₁ ∧ D.Adj v₂ v₂ ∧ (D.induce (T : Set V)).IsTournament ∧
      ∀ x ∈ T, (D.Adj v₁ x ∨ D.Adj x v₁) ∧ (D.Adj v₂ x ∨ D.Adj x v₂)) ∨
    (∃ C₂ : D.IndexedCycle 2, ∃ T : Finset V,
      #T = n' - 2 ∧ (∀ i : Fin 2, C₂.vertex i ∉ T) ∧ (D.induce (T : Set V)).IsTournament ∧
      ∀ (i : Fin 2) (x : V), x ∈ T → D.Adj (C₂.vertex i) x ∨ D.Adj x (C₂.vertex i)) := by
  classical
  have h2arc : n' * (n' - 1) + 2 ≤ 2 * D.arcCount := by
    have := two_mul_choose_two n'
    omega
  have hhand := two_mul_arcCount_eq_sum_incidentDegree_add_loopCount D
  by_cases hex_max : ∃ v : V, n' ≤ incidentDegree D v
  · obtain ⟨v, hv_ge⟩ := hex_max
    have hv_le := incidentDegree_le_card_of_isWalkFamilyFree hfree hk5 v
    have hv_eq : incidentDegree D v = n' := by omega
    by_cases hv_loop : D.Adj v v
    · refine .inl ?_
      let T := Finset.univ.erase v
      have hT_card : #T = n' - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, hn']
      have hno2_v : ∀ w : V, w ≠ v → ¬ (D.Adj v w ∧ D.Adj w v) :=
        fun w hw ↦ no_twoCycle_at_loop_of_free hfree hk5 hv_loop hw
      let out' := (Finset.univ.filter fun w ↦ D.Adj v w).erase v
      let in' := (Finset.univ.filter fun w ↦ D.Adj w v).erase v
      have hout : #out' + 1 = D.outDegree v := by
        rw [outDegree_eq_card_filter]
        exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ v, hv_loop⟩)
      have hin : #in' + 1 = D.inDegree v := by
        rw [inDegree_eq_card_filter]
        exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ v, hv_loop⟩)
      have hdeg_v : incidentDegree D v = #out' + #in' + 1 := by
        rw [incidentDegree_def]; split_ifs; omega
      have hdisj_oi : Disjoint out' in' := by
        refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        exact hno2_v w (Finset.ne_of_mem_erase hw1)
          ⟨(mem_filter.mp (Finset.mem_of_mem_erase hw1)).2,
           (mem_filter.mp (Finset.mem_of_mem_erase hw2)).2⟩
      have hsub_oi : out' ∪ in' ⊆ T := by
        intro w hw
        simp only [out', in', mem_union, mem_erase, ne_eq] at hw
        exact mem_erase.mpr ⟨hw.elim And.left And.left, mem_univ w⟩
      have heq_oi : out' ∪ in' = T := by
        refine Finset.eq_of_subset_of_card_le hsub_oi ?_
        rw [Finset.card_union_of_disjoint hdisj_oi, hT_card]
        omega
      have hjoin_v : ∀ w ∈ T, D.Adj v w ∨ D.Adj w v := by
        intro w hw
        have hw' : w ∈ out' ∪ in' := heq_oi ▸ hw
        simp only [out', in', mem_union, mem_erase, mem_filter, mem_univ, true_and] at hw'
        rcases hw' with ⟨_, h⟩ | ⟨_, h⟩
        exacts [.inl h, .inr h]
      have hT_cond : ∀ w ∈ T, ¬ D.Adj w w ∧ (∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w)) ∧
          incidentDegree D w ≤ n' - 1 := by
        intro w hw
        have hwv : w ≠ v := (mem_erase.mp hw).1
        obtain ⟨hnoloop, hno2_notu⟩ :=
          no_loop_adj_loop_or_twoCycle_of_free hfree hk1 hv_loop hwv (hjoin_v w hw)
        have hno2_w : ∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w) := by
          intro z hzw
          rcases eq_or_ne z v with rfl | hzv
          · exact fun h ↦ hno2_v w hwv ⟨h.2, h.1⟩
          · exact hno2_notu z hzw hzv
        have hle := incidentDegree_le_sub_one_of_no_loop_no_twoCycle D hnoloop hno2_w
        rw [hn'] at hle
        exact ⟨hnoloop, hno2_w, hle⟩
      have hloop_eq : loopCount D = 1 := by
        have hsing : {x : V | D.Adj x x} = {v} := by
          ext x
          refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hv_loop⟩
          by_contra hxv
          exact (hT_cond x (mem_erase.mpr ⟨hxv, mem_univ x⟩)).1 hx
        rw [loopCount_def D, hsing, Set.ncard_singleton]
      have hsum_compl : ∑ w ∈ T, incidentDegree D w = ∑ _w ∈ T, (n' - 1) := by
        have hle_each : ∀ w ∈ T, incidentDegree D w ≤ n' - 1 := fun w hw ↦ (hT_cond w hw).2.2
        have hsum_le : ∑ w ∈ T, incidentDegree D w ≤ (n' - 1) * (n' - 1) := by
          calc
            ∑ w ∈ T, incidentDegree D w ≤ ∑ _w ∈ T, (n' - 1) := Finset.sum_le_sum hle_each
            _ = #T * (n' - 1) := by simp
            _ = (n' - 1) * (n' - 1) := by rw [hT_card]
        have hsplit : ∑ x : V, incidentDegree D x =
            incidentDegree D v + ∑ w ∈ T, incidentDegree D w := by
          rw [← Finset.add_sum_erase Finset.univ (incidentDegree D) (mem_univ v)]
        have hring : n' + (n' - 1) * (n' - 1) + 1 = n' * (n' - 1) + 2 := by
          zify [show 1 ≤ n' by omega]; ring
        have heq_num : ∑ w ∈ T, incidentDegree D w = (n' - 1) * (n' - 1) := by omega
        rw [heq_num]
        simp [hT_card]
      have hdeg_eq : ∀ w ∈ T, incidentDegree D w = n' - 1 := fun w hw ↦
        (Finset.sum_eq_sum_iff_of_le (fun x hx ↦ (hT_cond x hx).2.2)).mp hsum_compl w hw
      refine ⟨loopCycle hv_loop, T, hT_card, Finset.notMem_erase v _,
        isTournament_induce_of_compl_cond T fun w hw ↦
          ⟨(hT_cond w hw).1, (hT_cond w hw).2.1, by rw [hn']; exact hdeg_eq w hw⟩,
        hjoin_v⟩
    · refine .inr (.inr ?_)
      obtain ⟨u, huv_ne, hvu, huv⟩ :=
        exists_twoCycle_of_not_adj_self_of_card_le_incidentDegree D hv_loop (hn'.symm ▸ hv_ge)
      have hu_noloop : ¬ D.Adj u u := fun huu ↦
        no_twoCycle_at_loop_of_free hfree hk5 huu huv_ne.symm ⟨huv, hvu⟩
      let T := (Finset.univ.erase v).erase u
      have hu_mem : u ∈ Finset.univ.erase v := mem_erase.mpr ⟨huv_ne, mem_univ u⟩
      have hT_card : #T = n' - 2 := by
        rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (mem_univ v),
          Finset.card_univ, hn']
        omega
      have hno2_v : ∀ w : V, w ≠ v → w ≠ u → ¬ (D.Adj v w ∧ D.Adj w v) :=
        fun w hwv hwu ⟨h1, h2⟩ ↦
          no_twoCycle_other_at_vertex_of_free hfree hk5 huv_ne.symm hwv.symm hwu.symm hvu huv h1 h2
      let out' := (Finset.univ.filter fun w ↦ D.Adj v w).erase u
      let in' := (Finset.univ.filter fun w ↦ D.Adj w v).erase u
      have hout : #out' + 1 = D.outDegree v := by
        rw [outDegree_eq_card_filter]
        exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, hvu⟩)
      have hin : #in' + 1 = D.inDegree v := by
        rw [inDegree_eq_card_filter]
        exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, huv⟩)
      have hdeg_v : incidentDegree D v = #out' + #in' + 2 := by
        rw [incidentDegree_def, ite_eq_right hv_loop]
        omega
      have hdisj_oi : Disjoint out' in' := by
        refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw1
        have hw1' : D.Adj v w := (mem_filter.mp (Finset.mem_of_mem_erase hw1)).2
        have hw2' : D.Adj w v := (mem_filter.mp (Finset.mem_of_mem_erase hw2)).2
        rcases eq_or_ne w v with rfl | hwv
        · exact hv_loop hw1'
        · exact hno2_v w hwv hwu ⟨hw1', hw2'⟩
      have hsub_oi : out' ∪ in' ⊆ T := by
        intro w hw
        simp only [out', in', mem_union, mem_erase, ne_eq, mem_filter, mem_univ, true_and] at hw
        have hwu : w ≠ u := hw.elim And.left And.left
        have hwv : w ≠ v := by
          rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact fun heq ↦ hv_loop (heq ▸ h)
        exact mem_erase.mpr ⟨hwu, mem_erase.mpr ⟨hwv, mem_univ w⟩⟩
      have heq_oi : out' ∪ in' = T := by
        refine Finset.eq_of_subset_of_card_le hsub_oi ?_
        rw [Finset.card_union_of_disjoint hdisj_oi, hT_card]
        omega
      have hjoin_v : ∀ w ∈ T, D.Adj v w ∨ D.Adj w v := by
        intro w hw
        have hw' : w ∈ out' ∪ in' := heq_oi ▸ hw
        simp only [out', in', mem_union, mem_erase, mem_filter, mem_univ, true_and] at hw'
        rcases hw' with ⟨_, h⟩ | ⟨_, h⟩
        exacts [.inl h, .inr h]
      have hT_cond : ∀ w ∈ T, ¬ D.Adj w w ∧ (∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w)) ∧
          incidentDegree D w ≤ n' - 1 := by
        intro w hw
        have hwu : w ≠ u := (mem_erase.mp hw).1
        have hwv : w ≠ v := (mem_erase.mp (mem_of_mem_erase hw)).1
        obtain ⟨hnoloop, hno2_w⟩ := no_twoCycle_adj_loop_or_twoCycle_of_free hfree hk5 hk1 huv_ne
          huv hvu hwu hwv (hjoin_v w hw)
        have hle := incidentDegree_le_sub_one_of_no_loop_no_twoCycle D hnoloop hno2_w
        rw [hn'] at hle
        exact ⟨hnoloop, hno2_w, hle⟩
      have hloop_eq : loopCount D = 0 := by
        have hemp : {x : V | D.Adj x x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hx
          rcases eq_or_ne x v with rfl | hxv
          · exact hv_loop hx
          · rcases eq_or_ne x u with rfl | hxu
            · exact hu_noloop hx
            · exact (hT_cond x (mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxv, mem_univ x⟩⟩)).1 hx
        rw [loopCount_def D, hemp, Set.ncard_empty]
      have hu_le : incidentDegree D u ≤ n' := by
        simpa [hn'] using incidentDegree_le_card_of_isWalkFamilyFree hfree hk5 u
      have hsplit : ∑ x : V, incidentDegree D x =
          incidentDegree D v + (incidentDegree D u + ∑ w ∈ T, incidentDegree D w) := by
        rw [← Finset.add_sum_erase Finset.univ (incidentDegree D) (mem_univ v),
          ← Finset.add_sum_erase (Finset.univ.erase v) (incidentDegree D) hu_mem]
      have hsum_le : ∑ w ∈ T, incidentDegree D w ≤ (n' - 2) * (n' - 1) := by
        calc
          ∑ w ∈ T, incidentDegree D w ≤ ∑ _w ∈ T, (n' - 1) :=
            Finset.sum_le_sum fun w hw ↦ (hT_cond w hw).2.2
          _ = #T * (n' - 1) := by simp
          _ = (n' - 2) * (n' - 1) := by rw [hT_card]
      have hring : n' + (n' + (n' - 2) * (n' - 1)) = n' * (n' - 1) + 2 := by
        zify [show 1 ≤ n' by omega, show 2 ≤ n' by omega]; ring
      have hsum_compl : ∑ w ∈ T, incidentDegree D w = ∑ _w ∈ T, (n' - 1) := by
        have : ∑ w ∈ T, incidentDegree D w = (n' - 2) * (n' - 1) := by omega
        rw [this]; simp [hT_card]
      have hdeg_eq : ∀ w ∈ T, incidentDegree D w = n' - 1 := fun w hw ↦
        (Finset.sum_eq_sum_iff_of_le (fun x hx ↦ (hT_cond x hx).2.2)).mp hsum_compl w hw
      have hjoin_all : ∀ w ∈ T, ∀ z : V, z ≠ w → D.Adj w z ∨ D.Adj z w := fun w hw z hzw ↦
        adj_or_adj_of_incidentDegree_eq_sub_one (hT_cond w hw).1 (hT_cond w hw).2.1
          (by rw [hn']; exact hdeg_eq w hw) z hzw
      refine ⟨twoCycleOfAdj huv_ne.symm hvu huv, T, hT_card, fun i hi ↦ ?_,
        isTournament_induce_of_compl_cond T fun w hw ↦
          ⟨(hT_cond w hw).1, (hT_cond w hw).2.1, by rw [hn']; exact hdeg_eq w hw⟩,
        fun i x hx ↦ ?_⟩
      · fin_cases i
        · exact (mem_erase.mp (mem_of_mem_erase hi)).1 rfl
        · exact (mem_erase.mp hi).1 rfl
      · fin_cases i
        · exact hjoin_v x hx
        · have hx' : u ≠ x := fun h ↦ (mem_erase.mp hx).1 h.symm
          exact (hjoin_all x hx u hx').symm
  · push Not at hex_max
    have hall_le : ∀ u : V, incidentDegree D u ≤ n' - 1 := fun u ↦ by
      have := hex_max u; omega
    let L := Finset.univ.filter fun u : V ↦ D.Adj u u
    have hL_mem : ∀ u : V, u ∈ L ↔ D.Adj u u := fun u ↦ by simp [L]
    have hL_card : #L = loopCount D := by
      rw [loopCount_def D, ← Set.ncard_coe_finset]
      congr 1; ext; simp [L]
    have hL_bound : ∀ u ∈ L, incidentDegree D u ≤ 1 + (n' - #L) := fun u hu ↦ by
      simpa [hn'] using (incidentDegree_compl_loop_bound hfree hk5 (by omega) L hL_mem hu).1
    have hsum_L : ∑ u ∈ L, incidentDegree D u ≤ #L * (1 + (n' - #L)) := by
      calc
        ∑ u ∈ L, incidentDegree D u ≤ ∑ _u ∈ L, (1 + (n' - #L)) := Finset.sum_le_sum hL_bound
        _ = #L * (1 + (n' - #L)) := by simp
    have hsum_Lc : ∑ w ∈ Lᶜ, incidentDegree D w ≤ (n' - #L) * (n' - 1) := by
      calc
        ∑ w ∈ Lᶜ, incidentDegree D w ≤ ∑ _w ∈ Lᶜ, (n' - 1) :=
          Finset.sum_le_sum fun w _ ↦ hall_le w
        _ = #Lᶜ * (n' - 1) := by simp
        _ = (n' - #L) * (n' - 1) := by rw [Finset.card_compl, hn']
    have hsum_split : ∑ u : V, incidentDegree D u =
        ∑ u ∈ L, incidentDegree D u + ∑ w ∈ Lᶜ, incidentDegree D w :=
      (Finset.sum_add_sum_compl L (incidentDegree D)).symm
    have hL_le_n : #L ≤ n' := hn' ▸ Finset.card_filter_le _ _
    have hquad : (#L : ℤ) ^ 2 - 3 * #L + 2 ≤ 0 := by
      have hnat : n' * (n' - 1) + 2 ≤ #L * (1 + (n' - #L)) + (n' - #L) * (n' - 1) + #L := by
        omega
      zify [show 1 ≤ n' by omega, hL_le_n] at hnat
      linarith
    have hL_two : #L = 2 := by
      have hfac : ((#L : ℤ) - 1) * ((#L : ℤ) - 2) ≤ 0 := by linarith
      have hge2 : (2 : ℤ) ≤ #L := by
        by_contra hlt
        have hle1 : (#L : ℤ) ≤ 1 := by omega
        have hsum_le : ∑ u : V, incidentDegree D u ≤ n' * (n' - 1) := by
          calc
            ∑ u : V, incidentDegree D u ≤ ∑ _u : V, (n' - 1) :=
              Finset.sum_le_sum fun u _ ↦ hall_le u
            _ = n' * (n' - 1) := by simp [hn']
        omega
      nlinarith
    have hLc_card : #Lᶜ = n' - 2 := by rw [Finset.card_compl, hn', hL_two]
    have hL_le_sub : ∀ u ∈ L, incidentDegree D u ≤ n' - 1 := fun u hu ↦ by
      have := hL_bound u hu; omega
    have hsum_eq : ∑ u ∈ L, incidentDegree D u + ∑ w ∈ Lᶜ, incidentDegree D w = n' * (n' - 1) := by
      have h1 : #L * (1 + (n' - #L)) + (n' - #L) * (n' - 1) = n' * (n' - 1) := by
        rw [hL_two]
        zify [show 1 ≤ n' by omega, show 2 ≤ n' by omega]
        ring
      omega
    have hsum_all_eq : ∑ u : V, incidentDegree D u = ∑ _u : V, (n' - 1) := by
      rw [hsum_split, hsum_eq]; simp [hn']
    have hall_eq : ∀ x : V, incidentDegree D x = n' - 1 := fun x ↦
      (Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hall_le u)).mp hsum_all_eq x (mem_univ x)
    obtain ⟨v₁, v₂, hvne, hL_pair⟩ := Finset.card_eq_two.mp hL_two
    have hv₁_mem : v₁ ∈ L := hL_pair ▸ mem_insert_self v₁ {v₂}
    have hv₂_mem : v₂ ∈ L := hL_pair ▸ mem_insert_of_mem (mem_singleton_self v₂)
    have hv₁_loop : D.Adj v₁ v₁ := (mem_filter.mp hv₁_mem).2
    have hv₂_loop : D.Adj v₂ v₂ := (mem_filter.mp hv₂_mem).2
    have hjoin₁ : ∀ w ∉ L, D.Adj v₁ w ∨ D.Adj w v₁ := fun w hw ↦
      (incidentDegree_compl_loop_bound hfree hk5 (by omega) L hL_mem hv₁_mem).2
        (by rw [hn', hL_two, show 1 + (n' - 2) = n' - 1 by omega]; exact hall_eq v₁) w hw
    have hjoin₂ : ∀ w ∉ L, D.Adj v₂ w ∨ D.Adj w v₂ := fun w hw ↦
      (incidentDegree_compl_loop_bound hfree hk5 (by omega) L hL_mem hv₂_mem).2
        (by rw [hn', hL_two, show 1 + (n' - 2) = n' - 1 by omega]; exact hall_eq v₂) w hw
    have hno2_v₁ : ∀ w : V, w ≠ v₁ → ¬ (D.Adj v₁ w ∧ D.Adj w v₁) :=
      fun w hw ↦ no_twoCycle_at_loop_of_free hfree hk5 hv₁_loop hw
    have hT_cond : ∀ w ∈ Lᶜ, ¬ D.Adj w w ∧ (∀ z : V, z ≠ w → ¬ (D.Adj w z ∧ D.Adj z w)) ∧
        incidentDegree D w = Fintype.card V - 1 := by
      intro w hw
      have hw_notL : w ∉ L := mem_compl.mp hw
      have hw_noloop : ¬ D.Adj w w := fun hww ↦ hw_notL (mem_filter.mpr ⟨mem_univ w, hww⟩)
      have hw_v₁ : w ≠ v₁ := fun h ↦ hw_notL (h ▸ hv₁_mem)
      have hno2_not1 :=
        (no_loop_adj_loop_or_twoCycle_of_free hfree hk1 hv₁_loop hw_v₁ (hjoin₁ w hw_notL)).2
      refine ⟨hw_noloop, fun z hzw ↦ ?_, by rw [hn']; exact hall_eq w⟩
      rcases eq_or_ne z v₁ with rfl | hzv₁
      · exact fun h ↦ hno2_v₁ w hw_v₁ ⟨h.2, h.1⟩
      · exact hno2_not1 z hzw hzv₁
    exact .inr (.inl ⟨v₁, v₂, Lᶜ, hvne, hLc_card, notMem_compl.mpr hv₁_mem,
      notMem_compl.mpr hv₂_mem, hv₁_loop, hv₂_loop,
      isTournament_induce_of_compl_cond Lᶜ hT_cond, fun x hx ↦
        ⟨hjoin₁ x (mem_compl.mp hx), hjoin₂ x (mem_compl.mp hx)⟩⟩)

private lemma isTransTournament_of_extremal_core [Fintype V] {D : Digraph V} {n k t : ℕ}
    (hn : Fintype.card V = n) (hn5 : 5 ≤ n)
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk5 : 2 * Nat.clog 2 (t + 1) ≤ k)
    (hk1 : 2 * t + 1 ≤ k) (harc : D.arcCount = n.choose 2)
    (hdeg_ge : ∀ u : V, n - 1 ≤ incidentDegree D u)
    (hkill3 : D.IndexedCycle 3 → D.IsTournament → False) :
    IsTransTournament D := by
  classical
  have hhand := two_mul_arcCount_eq_sum_incidentDegree_add_loopCount D
  have h2arc : 2 * D.arcCount = n * (n - 1) := by rw [harc, two_mul_choose_two]
  have hsum_ge : n * (n - 1) ≤ ∑ u : V, incidentDegree D u := by
    calc
      n * (n - 1) = ∑ _u : V, (n - 1) := by simp [hn]
      _ ≤ ∑ u : V, incidentDegree D u := Finset.sum_le_sum fun u _ ↦ hdeg_ge u
  have hloop0 : loopCount D = 0 := by omega
  have hsum_eq : ∑ _u : V, (n - 1) = ∑ u : V, incidentDegree D u := by
    rw [Finset.sum_const, Finset.card_univ, hn, smul_eq_mul]; omega
  have hall_deg : ∀ u : V, incidentDegree D u = n - 1 := fun u ↦
    ((Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hdeg_ge v)).mp hsum_eq u (mem_univ u)).symm
  have hloopless : D.IsLoopless := by
    rw [isLoopless_iff]
    intro u hu
    have hne : ({x : V | D.Adj x x} : Set V).Nonempty := ⟨u, hu⟩
    have hpos : 0 < loopCount D := by
      rw [loopCount_def D]
      exact (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega
  have hno2 : ∀ u v : V, u ≠ v → ¬ (D.Adj u v ∧ D.Adj v u) := by
    intro u v huv_ne ⟨huv, hvu⟩
    let outV := Finset.univ.filter fun w ↦ D.Adj v w
    let inV := Finset.univ.filter fun w ↦ D.Adj w v
    have hinter : outV ∩ inV = {u} := by
      ext w
      simp only [outV, inV, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨hvw, hwv⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvu, huv⟩⟩
      by_contra hwu
      have hwv_ne : w ≠ v := fun h ↦ hloopless.not_adj_self v (h ▸ hvw)
      exact no_twoCycle_other_at_vertex_of_free hfree hk5 huv_ne.symm hwv_ne.symm (Ne.symm hwu)
        hvu huv hvw hwv
    have hcard_union : #(outV ∪ inV) = n - 2 := by
      have hcu := Finset.card_union_add_card_inter outV inV
      rw [hinter, card_singleton] at hcu
      have hdv := hall_deg v
      rw [incidentDegree_def, ite_eq_right (hloopless.not_adj_self v),
        outDegree_eq_card_filter, inDegree_eq_card_filter] at hdv
      change #outV + #inV = n - 1 at hdv
      omega
    have hsub_compl : outV ∪ inV ⊂ Finset.univ.erase v := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
      · simp only [outV, inV, mem_union, mem_filter, mem_univ, true_and] at hw
        refine mem_erase.mpr ⟨fun h ↦ hloopless.not_adj_self v ?_, mem_univ w⟩
        rcases hw with hw | hw <;> exact h ▸ hw
      · have hcard := congrArg Finset.card heq
        rw [hcard_union, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, hn] at hcard
        omega
    obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := Finset.exists_of_ssubset hsub_compl
    have hv₀_ne : v₀ ≠ v := (mem_erase.mp hv₀_mem).1
    have hv₀_miss : ¬ D.Adj v v₀ ∧ ¬ D.Adj v₀ v := by
      simpa [outV, inV, mem_union, mem_filter] using hv₀_not
    have hv₀_two : ∃ v₁ : V, v₁ ≠ v₀ ∧ D.Adj v₀ v₁ ∧ D.Adj v₁ v₀ := by
      by_contra hnone
      push Not at hnone
      have hno_all : ∀ z : V, z ≠ v₀ → D.Adj v₀ z ∨ D.Adj z v₀ :=
        adj_or_adj_of_incidentDegree_eq_sub_one (hloopless.not_adj_self v₀)
          (fun z hz h ↦ hnone z hz h.1 h.2) (by rw [hn]; exact hall_deg v₀)
      rcases hno_all v hv₀_ne.symm with h | h
      · exact hv₀_miss.2 h
      · exact hv₀_miss.1 h
    obtain ⟨v₁, hv₁_ne, hv₀v₁, hv₁v₀⟩ := hv₀_two
    have hv₁_v : v₁ ≠ v := fun h ↦ hv₀_miss.1 (h ▸ hv₁v₀)
    have hv₀_u : v₀ ≠ u := fun heq ↦ by
      subst heq
      exact hv₀_miss.1 hvu
    have hv₁_u : v₁ ≠ u := fun heq ↦ by
      subst heq
      exact no_twoCycle_other_at_vertex_of_free hfree hk5 huv_ne hv₀_u.symm hv₀_ne.symm
        huv hvu hv₁v₀ hv₀v₁
    have hjoin_v : ∀ w : V, w ≠ v → w ≠ v₀ → D.Adj v w ∨ D.Adj w v := by
      have hsub_vv₀ : outV ∪ inV ⊆ (Finset.univ.erase v).erase v₀ := fun w hw ↦
        mem_erase.mpr ⟨fun h ↦ hv₀_not (h ▸ hw), hsub_compl.1 hw⟩
      have heq_vv₀ : outV ∪ inV = (Finset.univ.erase v).erase v₀ := by
        refine Finset.eq_of_subset_of_card_le hsub_vv₀ ?_
        rw [Finset.card_erase_of_mem hv₀_mem, Finset.card_erase_of_mem (mem_univ v),
          Finset.card_univ, hn, hcard_union]
        omega
      intro w hwv hwv₀
      have hw' : w ∈ outV ∪ inV := heq_vv₀ ▸ mem_erase.mpr ⟨hwv₀, mem_erase.mpr ⟨hwv, mem_univ w⟩⟩
      simpa [outV, inV, mem_union, mem_filter] using hw'
    let C₁ := twoCycleOfAdj huv_ne.symm hvu huv
    let C₂ := twoCycleOfAdj hv₁_ne.symm hv₀v₁ hv₁v₀
    have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j
      · exact hv₀_ne.symm hj.symm
      · exact hv₁_v hj
      · exact hv₀_u hj
      · exact hv₁_u hj
    exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle (by decide) (by decide)
      C₁ C₂ (IndexedCycle.toDigraph_ne_of_disjoint (by decide) C₁ C₂ hdisj)
      ⟨0, 1, hjoin_v v₁ hv₁_v hv₁_ne⟩
      (by rw [show Nat.lcm 2 2 = 2 by decide]; omega))
  have htourn : D.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hloopless, fun u v hne ↦ ⟨fun huv hvu ↦ hno2 u v hne ⟨huv, hvu⟩, fun hn' ↦ ?_⟩⟩
    exact (adj_or_adj_of_incidentDegree_eq_sub_one (hloopless.not_adj_self u)
      (fun z hz h ↦ hno2 u z hz.symm h) (by rw [hn]; exact hall_deg u) v
      hne.symm).resolve_right hn'
  rcases isTransTournament_or_egirth_le_three hloopless
      (htourn.arcCount_eq_choose_two) with htrans | heg3
  · exact htrans
  · exfalso
    have hne_top : D.egirth ≠ ⊤ := ne_top_of_le_ne_top (by decide) heg3
    obtain ⟨v, c, hc_cyc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top hne_top
    have h2_le : 2 ≤ D.egirth := hloopless.two_le_egirth
    have hc_le3 : c.length ≤ 3 := by
      have : (c.length : ℕ∞) ≤ 3 := hlen ▸ heg3
      exact_mod_cast this
    have hc_ge2 : 2 ≤ c.length := by
      have : (2 : ℕ∞) ≤ c.length := hlen ▸ h2_le
      exact_mod_cast this
    have hc_not2 : c.length ≠ 2 := by
      intro hl2
      obtain ⟨C₂⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 2)).mp
        ⟨v, c, hc_cyc, hl2⟩
      exact hno2 (C₂.vertex 0) (C₂.vertex 1) (C₂.injective.ne (by decide))
        ⟨C₂.adj_step 0, C₂.adj_step 1⟩
    have hc3 : c.length = 3 := by omega
    obtain ⟨C₃⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 3)).mp
      ⟨v, c, hc_cyc, hc3⟩
    exact hkill3 C₃ htourn

end Helpers

section MainResults

/-- Arc-count upper bound above the quadratic threshold: for `1 ≤ t`, `2 * aHalf t + 2 ≤ n'`, and
`max (2 * t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k`, every `\mathscr{F}_{k, t+1}`-free digraph on `n'`
vertices has at most `n'.choose 2` arcs. -/
theorem arcCount_le_choose_two_of_isWalkFamilyFree {V : Type*} [Fintype V] {D : Digraph V}
    {n' k t : ℕ} (hn' : Fintype.card V = n') (ht : 1 ≤ t) (hn_lo : 2 * aHalf t + 2 ≤ n')
    (hk : max (2 * t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k)
    (hfree : IsWalkFamilyFree D k (t + 1)) : D.arcCount ≤ n'.choose 2 := by
  by_contra hgt
  have ha3 : 3 ≤ aHalf t := three_le_aHalf ht
  have hk5 : 2 * Nat.clog 2 (t + 1) ≤ k := by omega
  have hk1 : 2 * t + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk13 : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k := by omega
  rcases exists_obstruction_of_choose_two_lt_arcCount hn' (by omega) hfree hk5 hk1 (by omega) with
    ⟨C₁, T, hT_card, hvT, hT, hjoin⟩ |
    ⟨v₁, _, T, _, hT_card, hv₁T, _, hv₁, _, hT, hjoin⟩ |
    ⟨C₂, T, hT_card, hdisj, hT, hjoin⟩
  · exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament le_rfl ht C₁ T
      (fun i ↦ by fin_cases i; exact hvT) hT (fun i x hx ↦ by fin_cases i; exact hjoin x hx)
      (by omega) hk13 hfree
  · exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament le_rfl ht (loopCycle hv₁) T
      (fun i ↦ by fin_cases i; exact hv₁T) hT (fun i x hx ↦ by fin_cases i; exact (hjoin x hx).1)
      (by omega) hk13 hfree
  · exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament (by decide) ht C₂ T
      hdisj hT hjoin (by omega) hk13 hfree

/-- Exact extremal number above the quadratic threshold: for `1 ≤ t`, `2 * aHalf t + 2 ≤ n'`,
`max (2 * t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k`, and `n' - 1 ≤ k`,
`walkExtremalNumber n' k (t + 1) = n'.choose 2`. -/
theorem walkExtremalNumber_eq_choose_two {n' k t : ℕ} (ht : 1 ≤ t)
    (hn_lo : 2 * aHalf t + 2 ≤ n') (hk : max (2 * t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k)
    (hkn : n' - 1 ≤ k) :
    walkExtremalNumber n' k (t + 1) = n'.choose 2 := by
  refine le_antisymm ((walkExtremalNumber_le_iff (.inl (by omega))).mpr fun D hD ↦
    arcCount_le_choose_two_of_isWalkFamilyFree (Fintype.card_fin n') ht hn_lo hk hD) ?_
  let T : Digraph (Fin n') := ofLinearOrder inferInstance
  have hTT : IsTransTournament T := isTransTournament_ofLinearOrder inferInstance
  have hfree : IsWalkFamilyFree T k (t + 1) :=
    hTT.isWalkFamilyFree_of_sub_one_le (by simpa [Fintype.card_fin] using hkn) (by omega)
  simpa [Fintype.card_fin, hTT.arcCount_eq_choose_two] using arcCount_le_walkExtremalNumber hfree

/-- Upper bound `max (2 * t + 1) (2 * aHalf t + 3)` satisfies `IsTransThresholdFor t`. -/
theorem isTransThresholdFor_max {t : ℕ} (ht : 1 ≤ t) :
    IsTransThresholdFor t (max (2 * t + 1) (2 * aHalf t + 3)) := by
  intro n k hn hk V _ hcard D
  classical
  have hn_a : 2 * aHalf t + 4 ≤ n := by omega
  have hmax_le : max (2 * t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k :=
    max_le (le_trans (le_max_left _ _) (hn.trans hk))
      ((three_mul_clog_le_max ht).trans (hn.trans hk))
  have hex : walkExtremalNumber n k (t + 1) = n.choose 2 :=
    walkExtremalNumber_eq_choose_two ht (by omega) hmax_le hk
  constructor
  · rintro ⟨hfree, harc⟩
    rw [hcard, hex] at harc
    have ha3 : 3 ≤ aHalf t := three_le_aHalf ht
    have hdeg_ge : ∀ u : V, n - 1 ≤ incidentDegree D u := fun u ↦ by
      have hcard_u : Fintype.card {x : V | x ≠ u} = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
          Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, hcard]
      have hsub := arcCount_le_choose_two_of_isWalkFamilyFree hcard_u ht (by omega) hmax_le
        (hfree.induce _)
      have hdel := incidentDegree_add_arcCount_induce_ne D u
      have hdiff := choose_two_sub_pred_choose_two (by omega : 1 ≤ n)
      omega
    refine isTransTournament_of_extremal_core hcard (by omega) hfree
      (by omega) (le_trans (le_max_left _ _) hmax_le) harc hdeg_ge fun C₃ htourn ↦ ?_
    let T := Finset.univ.filter fun x : V ↦ ∀ j : Fin 3, x ≠ C₃.vertex j
    have hcompl : #Tᶜ ≤ 3 := by
      have hsubC : Tᶜ ⊆ Finset.univ.image C₃.vertex := fun x hx ↦ by
        rw [mem_compl, mem_filter] at hx
        push Not at hx
        obtain ⟨j, hj⟩ := hx (mem_univ x)
        exact mem_image.mpr ⟨j, mem_univ j, hj.symm⟩
      exact (Finset.card_le_card hsubC).trans (Finset.card_image_le.trans (by simp))
    have hsum : #T + #Tᶜ = n := by rw [Finset.card_add_card_compl, hcard]
    exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament (by decide) ht C₃ T
      (fun i hi ↦ (mem_filter.mp hi).2 i rfl) (htourn.induce _)
      (fun i x hx ↦ htourn.adj_or_adj ((mem_filter.mp hx).2 i).symm)
      (by omega : 2 * aHalf t ≤ #T) (by omega : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) hfree
  · intro hTT
    have hfree : IsWalkFamilyFree D k (t + 1) :=
      hTT.isWalkFamilyFree_of_sub_one_le (hcard.symm ▸ hk) (by omega)
    exact ⟨hfree, by rw [hTT.arcCount_eq_choose_two, hcard, hex]⟩

/-- Upper bound on the transitive-tournament threshold: for every positive integer `t`,
`z(t) ≤ max (2 * t + 1) (2 * aHalf t + 3)`. -/
theorem walkTransThreshold_le_max {t : ℕ} (ht : 1 ≤ t) :
    walkTransThreshold t ≤ max (2 * t + 1) (2 * aHalf t + 3) :=
  walkTransThreshold_le_of_isTransThresholdFor (isTransThresholdFor_max ht)

/-- For `t = 1`, `4 ≤ n'` and `4 ≤ k`, every `\mathscr{F}_{k, 2}`-free digraph on `n'` vertices
has at most `n'.choose 2` arcs. -/
theorem arcCount_le_choose_two_of_isWalkFamilyFree_two {V : Type*} [Fintype V] {D : Digraph V}
    {n' k : ℕ} (hn' : Fintype.card V = n') (hn4 : 4 ≤ n') (hk4 : 4 ≤ k)
    (hfree : IsWalkFamilyFree D k 2) : D.arcCount ≤ n'.choose 2 := by
  classical
  by_contra hgt
  have hk5 : 2 * Nat.clog 2 2 ≤ k := by
    have : Nat.clog 2 2 = 1 := by decide
    omega
  rcases exists_obstruction_of_choose_two_lt_arcCount hn' hn4 hfree hk5 (by omega) (by omega) with
    ⟨C₁, T, hT_card, hvT, hT, hjoin⟩ |
    ⟨v₁, v₂, T, hvne, hT_card, hv₁T, hv₂T, hv₁, hv₂, hT, hjoin⟩ |
    ⟨C₂, T, hT_card, hdisj, hT, hjoin⟩
  · exact not_isWalkFamilyFree_two_of_loop_joined_tournament (C₁.adj_step 0) T hvT hT hjoin
      (by omega) (by omega) hfree
  · obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < #T)
    have hx1 : x ≠ v₁ := fun h ↦ hv₁T (h ▸ hx)
    have hx2 : x ≠ v₂ := fun h ↦ hv₂T (h ▸ hx)
    have hy1 : y ≠ v₁ := fun h ↦ hv₁T (h ▸ hy)
    have hy2 : y ≠ v₂ := fun h ↦ hv₂T (h ▸ hy)
    have hne' : (⟨x, hx⟩ : ↥(T : Set V)) ≠ ⟨y, hy⟩ := fun h ↦ hxy_ne (congrArg Subtype.val h)
    rcases hT.adj_or_adj hne' with hxy | hyx
    · exact not_isWalkFamilyFree_two_of_two_loops_joined_pair hvne hxy_ne hx1 hx2 hy1 hy2 hv₁ hv₂
        (induce_adj.mp hxy) (hjoin x hx).1 (hjoin y hy).1 (hjoin x hx).2 (hjoin y hy).2
        (by omega) hfree
    · exact not_isWalkFamilyFree_two_of_two_loops_joined_pair hvne hxy_ne.symm hy1 hy2 hx1 hx2
        hv₁ hv₂ (induce_adj.mp hyx) (hjoin y hy).1 (hjoin x hx).1 (hjoin y hy).2 (hjoin x hx).2
        (by omega) hfree
  · have h01 : C₂.vertex 0 ≠ C₂.vertex 1 := C₂.injective.ne (by decide)
    exact not_isWalkFamilyFree_two_of_twoCycle_joined_tournament h01 (C₂.adj_step 0)
      (C₂.adj_step 1) T (hdisj 0) (hdisj 1) hT
      (fun w hw ↦ ⟨hjoin 0 w hw, hjoin 1 w hw⟩) (by omega) hk4 hfree

/-- Huang–Zhan threshold upper bound at `t = 1`: `IsTransThresholdFor 1 4`. -/
theorem isTransThresholdFor_one_four : IsTransThresholdFor 1 4 := by
  intro n k hn hk V _ hcard D
  classical
  have hex : walkExtremalNumber n k 2 = n.choose 2 := by
    refine le_antisymm ((walkExtremalNumber_le_iff (.inl le_rfl)).mpr fun E hE ↦
      arcCount_le_choose_two_of_isWalkFamilyFree_two (Fintype.card_fin n)
        (by omega) (by omega) hE) ?_
    let T : Digraph (Fin n) := ofLinearOrder inferInstance
    have hTT : IsTransTournament T := isTransTournament_ofLinearOrder inferInstance
    have hfree : IsWalkFamilyFree T k 2 :=
      hTT.isWalkFamilyFree_of_sub_one_le (by simpa [Fintype.card_fin] using hk) le_rfl
    simpa [Fintype.card_fin, hTT.arcCount_eq_choose_two] using arcCount_le_walkExtremalNumber hfree
  constructor
  · rintro ⟨hfree, harc⟩
    rw [hcard, hex] at harc
    have hdeg_ge : ∀ u : V, n - 1 ≤ incidentDegree D u := fun u ↦ by
      have hcard_u : Fintype.card {x : V | x ≠ u} = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
          Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, hcard]
      have hsub := arcCount_le_choose_two_of_isWalkFamilyFree_two hcard_u (by omega) (by omega)
        (hfree.induce _)
      have hdel := incidentDegree_add_arcCount_induce_ne D u
      have hdiff := choose_two_sub_pred_choose_two (by omega : 1 ≤ n)
      omega
    have hk5 : 2 * Nat.clog 2 2 ≤ k := by
      have : Nat.clog 2 2 = 1 := by decide
      omega
    refine isTransTournament_of_extremal_core hcard (by omega) hfree hk5 (by omega) harc hdeg_ge
      fun C₃ htourn ↦ ?_
    let T := Finset.univ.filter fun x : V ↦ ∀ j : Fin 3, x ≠ C₃.vertex j
    have hcompl : #Tᶜ ≤ 3 := by
      have hsubC : Tᶜ ⊆ Finset.univ.image C₃.vertex := fun x hx ↦ by
        rw [mem_compl, mem_filter] at hx
        push Not at hx
        obtain ⟨j, hj⟩ := hx (mem_univ x)
        exact mem_image.mpr ⟨j, mem_univ j, hj.symm⟩
      exact (Finset.card_le_card hsubC).trans (Finset.card_image_le.trans (by simp))
    have hsum : #T + #Tᶜ = n := by rw [Finset.card_add_card_compl, hcard]
    exact not_isWalkFamilyFree_two_of_threeCycle_joined_tournament C₃ T
      (fun i hi ↦ (mem_filter.mp hi).2 i rfl) (htourn.induce _)
      (fun i x hx ↦ htourn.adj_or_adj ((mem_filter.mp hx).2 i).symm)
      (by omega : 2 ≤ #T) (by omega) hfree
  · intro hTT
    have hfree : IsWalkFamilyFree D k 2 :=
      hTT.isWalkFamilyFree_of_sub_one_le (hcard.symm ▸ hk) le_rfl
    exact ⟨hfree, by rw [hTT.arcCount_eq_choose_two, hcard, hex]⟩

/-- **Huang–Zhan exact threshold**: `z(1) = 4`. -/
theorem walkTransThreshold_one_eq_four : walkTransThreshold 1 = 4 :=
  le_antisymm (walkTransThreshold_le_of_isTransThresholdFor isTransThresholdFor_one_four)
    (four_le_of_isTransThresholdFor le_rfl (isTransThresholdFor_walkTransThreshold
      isTransThresholdFor_one_four))

/-- For `2 ≤ t`, `2 * aHalf t + 3 ≤ 6 * t + 1`. -/
theorem two_mul_aHalf_add_three_le_six_mul_add_one {t : ℕ} (ht : 2 ≤ t) :
    2 * aHalf t + 3 ≤ 6 * t + 1 := by
  have ha : aHalf t ≤ 3 * t - 1 := by
    rw [aHalf_le_iff (by omega : 1 ≤ 3 * t - 1)]
    have hle : 2 * (t + 1) ≤ (3 * t - 1) * (3 * t - 2) := by
      zify [show 1 ≤ 3 * t by omega, show 2 ≤ 3 * t by omega]
      have h9 : (0 : ℤ) ≤ t * (9 * t - 11) := by nlinarith
      linarith
    simpa [show 3 * t - 1 - 1 = 3 * t - 2 by omega] using hle
  omega

/-- Threshold `6 * t + 1` satisfies `IsTransThresholdFor t (6 * t + 1)` for all `1 ≤ t`. -/
theorem isTransThresholdFor_six_mul_add_one {t : ℕ} (ht : 1 ≤ t) :
    IsTransThresholdFor t (6 * t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact isTransThresholdFor_one_four.mono (by decide)
  · have hmax : max (2 * t + 1) (2 * aHalf t + 3) ≤ 6 * t + 1 :=
      max_le (by omega) (two_mul_aHalf_add_three_le_six_mul_add_one ht2)
    exact (isTransThresholdFor_max (by omega : 1 ≤ t)).mono hmax

/-- For every positive integer `t`, `z(t) ≤ 6 * t + 1`. -/
theorem walkTransThreshold_le_six_mul_add_one {t : ℕ} (ht : 1 ≤ t) :
    walkTransThreshold t ≤ 6 * t + 1 :=
  walkTransThreshold_le_of_isTransThresholdFor (isTransThresholdFor_six_mul_add_one ht)

/-- Extremal characterization under the linear threshold: for `1 ≤ t` and `6 * t + 1 ≤ n - 1 ≤ k`,
a finite digraph `D` on `n` vertices belongs to `EX(n, \mathscr{F}_{k, t+1})` if and only if `D`
is a transitive tournament. -/
theorem isWalkExtremal_iff_isTransTournament_of_six_mul_add_one {t n k : ℕ} (ht : 1 ≤ t)
    (hn : 6 * t + 1 ≤ n - 1) (hk : n - 1 ≤ k) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = n) (D : Digraph V) :
    IsWalkExtremal D k (t + 1) ↔ IsTransTournament D :=
  (isTransThresholdFor_six_mul_add_one ht).apply hn hk hcard D

end MainResults

section NonVacuity

/-- Intended-domain witness for `isTransThresholdFor_max` at `t = 2`, `n = 10`, `k = 9`:
the canonical transitive tournament on `Fin 10` lies in `EX(10, \mathscr{F}_{9, 3})`. -/
theorem exists_fin_ten_extremal_t_two :
    ∃ D : Digraph (Fin 10),
      max (2 * 2 + 1) (2 * aHalf 2 + 3) ≤ 10 - 1 ∧ 10 - 1 ≤ 9 ∧
      IsWalkExtremal D 9 (2 + 1) ∧ IsTransTournament D := by
  have ha2 : aHalf 2 = 3 := by
    refine le_antisymm ?_ (three_le_aHalf (by decide))
    exact (aHalf_le_iff (by decide : 1 ≤ 3)).mpr (by decide)
  have hmax : max (2 * 2 + 1) (2 * aHalf 2 + 3) ≤ 10 - 1 := by omega
  let D : Digraph (Fin 10) := ofLinearOrder inferInstance
  have hTT : IsTransTournament D := isTransTournament_ofLinearOrder inferInstance
  have hExt : IsWalkExtremal D 9 (2 + 1) :=
    ((isTransThresholdFor_max (by decide : 1 ≤ 2)).apply hmax (by omega)
      (Fintype.card_fin 10) D).mpr hTT
  exact ⟨D, hmax, le_rfl, hExt, hTT⟩

end NonVacuity

end Papers.arxiv_2106_00212
