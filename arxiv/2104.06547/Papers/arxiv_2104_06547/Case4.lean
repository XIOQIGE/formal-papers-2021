module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.BaseAndCases12

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Case 4 Partition, Twin-Bridge Pre-Seeding, and List-Splitting Reduction

This module formalizes Case 4 of the `Fin 3` list-coloring algorithm from
`main.tex` (`arXiv:2104.06547v1`), strictly inside
`Papers.arxiv_2104_06547` under standard Lean axioms.

When Cases 1–3 do not apply on a subproblem `(S, L)` with `HasSubgraphRelaxedCondition G S L`
and all list sizes at least `2`, every size-`3` vertex has at most `4` size-`3` neighbors, and
every size-`3` vertex with `4` size-`3` neighbors is a twin-bridge vertex (`IsTwinBridgeVertex`).
By proving that distinct twin-bridge vertex-partner pairs `{v, p(v)}` are disjoint, we pre-seed
a set `X₀` covering every twin-bridge vertex with `2 * |X₀| = |N_B(X₀)|`, greedily extend `X₀`
to `(X₁, X₂, Y₁, Y₂)` satisfying `2 * |X₁| ≤ |Y₁|` and the bipartite double-counting repair
`3 * |Y₂| ≤ |X₂|`, and reduce `HasSubgraphListColoring G S L` to `2 ^ (|X₁| + |Y₂|)` subproblems
whose lists all have size at most `2`.

## Main declarations

- **Case 4 hypothesis bundle**: `HasCase4Condition`, `hasCase4Condition_def`,
  `hasCase4Condition_iff`, `subNeighbors_subListSizeFinset_eq`,
  `HasCase4Condition.three_le_subNeighbors_two_of_not_twinBridge`,
  `hasCase4Condition_k333Graph_erase`.
- **Twin-bridge disjointness and pre-seeding**: `twinBridge_partner_unique`,
  `twinBridge_pair_eq_or_disjoint`, `exists_twinBridge_seed`.
- **Algebraic bounds and Case 4 partition**: `two_pow_le_rpow_case4_part1`,
  `two_pow_le_rpow_case4_part2`, `two_pow_add_le_branchingRoot_pow`,
  `case4_bipartite_card_bound`, `case4_exists_partition`.
- **Computable list-splitting reduction**: `pickTwoColor`, `pickTwoColor_def`,
  `pickTwoColor_mem`, `case4SubList`, `case4SubList_def`, `card_case4SubList_le_two`,
  `card_case4SubList_le_two_of_partition`, `case4_hasSubgraphListColoring_iff_exists_fn`,
  `case4_hasSubgraphListColoring_iff`, `natCard_case4_assignments`, `case4_reduction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`), Section 2,
Case 4 (`main.tex:502--534`), with the Erratum 3 repairs (`3 * y₂ ≤ x₂` and `2 ^ (x₁ + y₂)`)
and twin-bridge pre-seeding for the Erratum 2 obstruction.

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` for standalone counterexamples and repairs of the
printed inequalities `y₂ ≤ 3 x₂` (`main.tex:513, 530`) and `2^{x₁ + x₂}` (`main.tex:524`), and
the omitted twin-bridge obstruction (`main.tex:304--305`) handled here via
`exists_twinBridge_seed`.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Case 4 Hypothesis Bundle and Basic Structural Properties -/

section Case4Condition

variable {V : Type*}

/-- Case 4 structural hypothesis on an induced subproblem `(G, S, L)`: every vertex in `S` has
list size at least `2`, `HasSubgraphRelaxedCondition G S L` holds, every list-size-`3` vertex in
`S` has at most `4` list-size-`3` neighbors in `S`, and any list-size-`3` vertex in `S` with
exactly `4` list-size-`3` neighbors is a twin-bridge vertex (`IsTwinBridgeVertex`). -/
def HasCase4Condition (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) : Prop :=
  (∀ x ∈ S, 2 ≤ (L x).card) ∧ HasSubgraphRelaxedCondition G S L ∧
    (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card ≤ 4) ∧
    (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card = 4 →
      IsTwinBridgeVertex G S L v)

lemma hasCase4Condition_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    HasCase4Condition G S L = ((∀ x ∈ S, 2 ≤ (L x).card) ∧ HasSubgraphRelaxedCondition G S L ∧
      (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card ≤ 4) ∧
      (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card = 4 →
        IsTwinBridgeVertex G S L v)) := by rfl

/-- Definitional characterization of `HasCase4Condition`. -/
@[grind =] theorem hasCase4Condition_iff {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} : HasCase4Condition G S L ↔
      (∀ x ∈ S, 2 ≤ (L x).card) ∧ HasSubgraphRelaxedCondition G S L ∧
        (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card ≤ 4) ∧
        (∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card = 4 →
          IsTwinBridgeVertex G S L v) := by rfl

/-- Under `HasCase4Condition`, every vertex in `S` has list size at least `2`. -/
theorem HasCase4Condition.two_le_card {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (h : HasCase4Condition G S L) :
    ∀ x ∈ S, 2 ≤ (L x).card := h.1

/-- `HasCase4Condition` includes `HasSubgraphRelaxedCondition`. -/
theorem HasCase4Condition.toRelaxed {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (h : HasCase4Condition G S L) :
    HasSubgraphRelaxedCondition G S L := h.2.1

/-- Under `HasCase4Condition`, every list-size-`3` vertex in `S` has at most `4` list-size-`3`
neighbors in `S`. -/
theorem HasCase4Condition.card_subListSizeNeighbors_three_le_four {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (h : HasCase4Condition G S L)
    {v : V} (hv : v ∈ S) (hLv : (L v).card = 3) :
    (subListSizeNeighbors G S L 3 v).card ≤ 4 := h.2.2.1 v hv hLv

/-- Under `HasCase4Condition`, any list-size-`3` vertex in `S` with `4` list-size-`3` neighbors
is a twin-bridge vertex. -/
theorem HasCase4Condition.isTwinBridge_of_eq_four {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (h : HasCase4Condition G S L) {v : V} (hv : v ∈ S)
    (hLv : (L v).card = 3) (h4 : (subListSizeNeighbors G S L 3 v).card = 4) :
    IsTwinBridgeVertex G S L v := h.2.2.2 v hv hLv h4

/-- Neighbors of `v` inside `subListSizeFinset S L k` coincide with `subListSizeNeighbors`. -/
theorem subNeighbors_subListSizeFinset_eq (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (k : ℕ) (v : V) :
    subNeighbors G (subListSizeFinset S L k) v = subListSizeNeighbors G S L k v := by
  ext w
  simp only [mem_subNeighbors, mem_subListSizeFinset, mem_subListSizeNeighbors]
  exact ⟨fun ⟨⟨hwS, hwL⟩, hadj⟩ ↦ ⟨⟨hwS, hadj⟩, hwL⟩,
    fun ⟨⟨hwS, hadj⟩, hwL⟩ ↦ ⟨⟨hwS, hwL⟩, hadj⟩⟩

/-- Under `HasCase4Condition`, every non-twin-bridge list-size-`3` vertex in `S` has at least `3`
neighbors in `subListSizeFinset S L 2`. -/
theorem HasCase4Condition.three_le_subNeighbors_two_of_not_twinBridge {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (h : HasCase4Condition G S L) {v : V}
    (hv : v ∈ S) (hLv : (L v).card = 3) (hnot : ¬ IsTwinBridgeVertex G S L v) :
    3 ≤ (subNeighbors G (subListSizeFinset S L 2) v).card := by
  have hle4 := h.card_subListSizeNeighbors_three_le_four hv hLv
  have hne4 : (subListSizeNeighbors G S L 3 v).card ≠ 4 :=
    fun h4 ↦ hnot (h.isTwinBridge_of_eq_four hv hLv h4)
  have h3 := h.toRelaxed.three_le_subListLeTwoNeighbors_of_le_three hv hLv (by omega)
  rwa [subListLeTwoNeighbors_eq_of_two_le_card h.two_le_card,
    ← subNeighbors_subListSizeFinset_eq] at h3

/-- The empty subproblem vacuously satisfies `HasCase4Condition`. -/
@[simp] theorem hasCase4Condition_empty (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasCase4Condition G ∅ L := by
  simp [hasCase4Condition_iff]

/-- Non-vacuity witness: after removing the fixed vertex `0` from `k333Graph`, the remaining
`8`-vertex subproblem under `fixVertexList k333Graph 0` satisfies `HasCase4Condition`. -/
theorem hasCase4Condition_k333Graph_erase :
    HasCase4Condition k333Graph (Finset.univ.erase 0) (fixVertexList k333Graph 0) := by
  let S : Finset (Fin 9) := Finset.univ.erase 0
  let L := fixVertexList k333Graph 0
  let _ : DecidableRel k333Graph.Adj := fun i j ↦ decidable_of_iff' _ k333Graph_adj
  have hL2 : ∀ x ∈ S, 2 ≤ (L x).card := fun x hx ↦ by
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    by_cases hadj : k333Graph.Adj 0 x
    · simp [L, fixVertexList_of_adj hadj]
    · simp [L, fixVertexList_of_ne_of_not_adj hx0 hadj]
  have hN3_zero : ∀ v ∈ S, (L v).card = 3 →
      (subListSizeNeighbors k333Graph S L 3 v).card = 0 := fun v hv hLv ↦ by
    rw [Finset.card_eq_zero]
    ext w
    simp only [mem_subListSizeNeighbors, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hwS, hvw⟩ hwL
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hwS).1
    have hnv : ¬ k333Graph.Adj 0 v := fun h ↦ by
      dsimp only [L] at hLv; rw [fixVertexList_of_adj h] at hLv; exact absurd hLv (by decide)
    have hnw : ¬ k333Graph.Adj 0 w := fun h ↦ by
      dsimp only [L] at hwL; rw [fixVertexList_of_adj h] at hwL; exact absurd hwL (by decide)
    rw [k333Graph_adj] at hvw hnv hnw
    push Not at hnv hnw
    exact hvw (hnv.symm.trans hnw)
  have hN2_ge : ∀ v ∈ S, (L v).card = 3 →
      3 ≤ (subListLeTwoNeighbors k333Graph S L v).card := fun v hv hLv ↦ by
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hnv : ¬ k333Graph.Adj 0 v := fun h ↦ by
      dsimp only [L] at hLv; rw [fixVertexList_of_adj h] at hLv; exact absurd hLv (by decide)
    have h6 : Nat.card (k333Graph.neighborSet v) = 6 := natCard_neighborSet_k333Graph v
    rw [← card_subNeighbors_univ] at h6
    have heq_sub : subNeighbors k333Graph S v = subNeighbors k333Graph Finset.univ v := by
      ext w
      simp only [mem_subNeighbors, S, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ hnv (h0 ▸ h.symm), h⟩⟩
    have heq_add := card_subNeighbors_eq_add k333Graph S L v
    rw [heq_sub, h6, hN3_zero v hv hLv] at heq_add
    omega
  refine ⟨hL2, hasSubgraphRelaxedCondition_iff.mpr fun v hv _ hLv ↦ hN2_ge v hv hLv,
    fun v hv hLv ↦ by rw [hN3_zero v hv hLv]; decide,
    fun v hv hLv h4 ↦ by rw [hN3_zero v hv hLv] at h4; exact absurd h4 (by decide)⟩

end Case4Condition

/-! ### 2. Twin-Bridge Pair Disjointness and Pre-Seeding Lemma -/

section TwinBridgeSeed

variable {V : Type*}

private lemma twinBridge_witness_subset_partner {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v u₁ u₂ p : V}
    (hN2v : ∀ w, w ∈ subListLeTwoNeighbors G S L v ↔ w = u₁ ∨ w = u₂)
    (hNu₁ : ∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = p)
    (hNu₂ : ∀ w, w ∈ subNeighbors G S u₂ ↔ w = v ∨ w = p) :
    u₁ ∈ subListLeTwoNeighbors G S L p ∧ u₂ ∈ subListLeTwoNeighbors G S L p := by
  have hu₁ := mem_subListLeTwoNeighbors.mp ((hN2v u₁).mpr (Or.inl rfl))
  have hu₂ := mem_subListLeTwoNeighbors.mp ((hN2v u₂).mpr (Or.inr rfl))
  have hp₁ := mem_subNeighbors.mp ((hNu₁ p).mpr (Or.inr rfl))
  have hp₂ := mem_subNeighbors.mp ((hNu₂ p).mpr (Or.inr rfl))
  exact ⟨mem_subListLeTwoNeighbors.mpr ⟨⟨hu₁.1.1, hp₁.2.symm⟩, hu₁.2⟩,
    mem_subListLeTwoNeighbors.mpr ⟨⟨hu₂.1.1, hp₂.2.symm⟩, hu₂.2⟩⟩

/-- The bridge partner `p` of a twin-bridge vertex `v` is uniquely determined by `v`: any
`p ∈ S \ {v}` adjacent to some `u ∈ subListLeTwoNeighbors G S L v` coincides with every other
such bridge partner. -/
theorem twinBridge_partner_unique {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v p₁ p₂ : V} (hv : IsTwinBridgeVertex G S L v)
    (hp₁v : p₁ ≠ v) (hp₁ : ∃ u ∈ subListLeTwoNeighbors G S L v, p₁ ∈ subNeighbors G S u)
    (hp₂v : p₂ ≠ v) (hp₂ : ∃ u ∈ subListLeTwoNeighbors G S L v, p₂ ∈ subNeighbors G S u) :
    p₁ = p₂ := by
  obtain ⟨u₁, u₂, p₀, _, hN2v, _, _, _, _, _, _, hNu₁, hNu₂, _, _⟩ := hv.exists_witness_mem
  have hresolve : ∀ {p : V}, p ≠ v →
      (∃ u ∈ subListLeTwoNeighbors G S L v, p ∈ subNeighbors G S u) → p = p₀ := by
    intro p hpv ⟨u, huN2, hpu⟩
    rcases (hN2v u).mp huN2 with rfl | rfl
    · exact ((hNu₁ p).mp hpu).resolve_left hpv
    · exact ((hNu₂ p).mp hpu).resolve_left hpv
  exact (hresolve hp₁v hp₁).trans (hresolve hp₂v hp₂).symm

/-- **Twin-bridge pair disjointness**: any two twin-bridge vertices `v₁, v₂` with witness bridge
partners `p₁, p₂` determine vertex pairs `{v₁, p₁}` and `{v₂, p₂}` that are either identical or
disjoint. -/
theorem twinBridge_pair_eq_or_disjoint {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v₁ v₂ p₁ p₂ : V}
    (hv₁ : IsTwinBridgeVertex G S L v₁) (hp₁v₁ : p₁ ≠ v₁)
    (hp₁ : ∃ u ∈ subListLeTwoNeighbors G S L v₁, p₁ ∈ subNeighbors G S u)
    (hv₂ : IsTwinBridgeVertex G S L v₂) (hp₂v₂ : p₂ ≠ v₂)
    (hp₂ : ∃ u ∈ subListLeTwoNeighbors G S L v₂, p₂ ∈ subNeighbors G S u) :
    (by
      classical
      exact ({v₁, p₁} : Finset V) = {v₂, p₂} ∨
        Disjoint ({v₁, p₁} : Finset V) {v₂, p₂}) := by
  classical
  obtain ⟨u₁₁, u₁₂, p₀₁, hu₁_ne, hN2v₁, _, _, hp₀₁S, hp₀₁v₁, _, _, hNu₁₁, hNu₁₂, _, hN2p₁⟩ :=
    hv₁.exists_witness_mem
  obtain ⟨u₂₁, u₂₂, p₀₂, hu₂_ne, hN2v₂, _, _, hp₀₂S, hp₀₂v₂, _, _, hNu₂₁, hNu₂₂, _, hN2p₂⟩ :=
    hv₂.exists_witness_mem
  have hp₁_eq : p₁ = p₀₁ := twinBridge_partner_unique hv₁ hp₁v₁ hp₁ hp₀₁v₁
    ⟨u₁₁, (hN2v₁ u₁₁).mpr (Or.inl rfl), (hNu₁₁ p₀₁).mpr (Or.inr rfl)⟩
  have hp₂_eq : p₂ = p₀₂ := twinBridge_partner_unique hv₂ hp₂v₂ hp₂ hp₀₂v₂
    ⟨u₂₁, (hN2v₂ u₂₁).mpr (Or.inl rfl), (hNu₂₁ p₀₂).mpr (Or.inr rfl)⟩
  rw [hp₁_eq, hp₂_eq]
  by_cases hdisj : Disjoint ({v₁, p₀₁} : Finset V) {v₂, p₀₂}
  · exact Or.inr hdisj
  · refine Or.inl ?_
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨x, hx₁, hx₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with hxv₁ | hxp₁ <;> rcases hx₂ with hxv₂ | hxp₂
    · have hx : v₁ = v₂ := hxv₁.symm.trans hxv₂
      have hu₁₁_v₂ := (hN2v₂ u₁₁).mp (hx ▸ (hN2v₁ u₁₁).mpr (Or.inl rfl))
      have hp_eq : p₀₁ = p₀₂ := by
        rcases hu₁₁_v₂ with heq | heq
        · rw [← heq] at hNu₂₁
          exact ((hNu₂₁ p₀₁).mp ((hNu₁₁ p₀₁).mpr (Or.inr rfl))).resolve_left (hx ▸ hp₀₁v₁)
        · rw [← heq] at hNu₂₂
          exact ((hNu₂₂ p₀₁).mp ((hNu₁₁ p₀₁).mpr (Or.inr rfl))).resolve_left (hx ▸ hp₀₁v₁)
      rw [hx, hp_eq]
    · have hv₁_eq : v₁ = p₀₂ := hxv₁.symm.trans hxp₂
      have hmem : u₂₁ ∈ subListLeTwoNeighbors G S L v₁ := hv₁_eq.symm ▸
        (twinBridge_witness_subset_partner hN2v₂ hNu₂₁ hNu₂₂).1
      have hv₂_eq : v₂ = p₀₁ := by
        rcases (hN2v₁ u₂₁).mp hmem with heq | heq
        · rw [← heq] at hNu₁₁
          exact ((hNu₁₁ v₂).mp ((hNu₂₁ v₂).mpr (Or.inl rfl))).resolve_left
            (fun h ↦ hp₀₂v₂ (h.trans hv₁_eq).symm)
        · rw [← heq] at hNu₁₂
          exact ((hNu₁₂ v₂).mp ((hNu₂₁ v₂).mpr (Or.inl rfl))).resolve_left
            (fun h ↦ hp₀₂v₂ (h.trans hv₁_eq).symm)
      rw [hv₁_eq, hv₂_eq, Finset.pair_comm]
    · have hv₂_eq : v₂ = p₀₁ := hxv₂.symm.trans hxp₁
      have hmem : u₁₁ ∈ subListLeTwoNeighbors G S L v₂ := hv₂_eq.symm ▸
        (twinBridge_witness_subset_partner hN2v₁ hNu₁₁ hNu₁₂).1
      have hv₁_eq : v₁ = p₀₂ := by
        rcases (hN2v₂ u₁₁).mp hmem with heq | heq
        · rw [← heq] at hNu₂₁
          exact ((hNu₂₁ v₁).mp ((hNu₁₁ v₁).mpr (Or.inl rfl))).resolve_left
            (fun h ↦ hp₀₁v₁ (h.trans hv₂_eq).symm)
        · rw [← heq] at hNu₂₂
          exact ((hNu₂₂ v₁).mp ((hNu₁₁ v₁).mpr (Or.inl rfl))).resolve_left
            (fun h ↦ hp₀₁v₁ (h.trans hv₂_eq).symm)
      rw [hv₁_eq, hv₂_eq, Finset.pair_comm]
    · have hx : p₀₁ = p₀₂ := hxp₁.symm.trans hxp₂
      have hsub₁ : ({u₁₁, u₁₂} : Finset V) ⊆ subListLeTwoNeighbors G S L p₀₁ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (twinBridge_witness_subset_partner hN2v₁ hNu₁₁ hNu₁₂).1
        · rw [Finset.mem_singleton.mp hu']
          exact (twinBridge_witness_subset_partner hN2v₁ hNu₁₁ hNu₁₂).2
      have hsub₂ : ({u₂₁, u₂₂} : Finset V) ⊆ subListLeTwoNeighbors G S L p₀₁ := by
        intro u hu
        rw [hx]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (twinBridge_witness_subset_partner hN2v₂ hNu₂₁ hNu₂₂).1
        · rw [Finset.mem_singleton.mp hu']
          exact (twinBridge_witness_subset_partner hN2v₂ hNu₂₁ hNu₂₂).2
      have hndisj : ¬ Disjoint ({u₁₁, u₁₂} : Finset V) {u₂₁, u₂₂} := fun hd ↦ by
        have hc := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
        rw [Finset.card_union_of_disjoint hd, Finset.card_pair hu₁_ne,
          Finset.card_pair hu₂_ne] at hc
        omega
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨u, hu₁, hu₂⟩
      have hv₁_in : v₁ ∈ subNeighbors G S u := by
        rcases Finset.mem_insert.mp hu₁ with rfl | hu₁'
        · exact (hNu₁₁ v₁).mpr (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hu₁']; exact (hNu₁₂ v₁).mpr (Or.inl rfl)
      have hv₁_eq : v₁ = v₂ := by
        have hv₁_or : v₁ = v₂ ∨ v₁ = p₀₂ := by
          rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
          · exact (hNu₂₁ v₁).mp hv₁_in
          · rw [Finset.mem_singleton.mp hu₂'] at hv₁_in; exact (hNu₂₂ v₁).mp hv₁_in
        exact hv₁_or.resolve_right (hx ▸ hp₀₁v₁.symm)
      rw [hv₁_eq, hx]

/-- **Twin-bridge pre-seeding lemma**: there exists `X₀ ⊆ subListSizeFinset S L 2` such that
every twin-bridge vertex `v ∈ S` has a neighbor in `X₀` and `2 * X₀.card` equals the number of
vertices in `subListSizeFinset S L 3` having a neighbor in `X₀`. -/
theorem exists_twinBridge_seed {G : SimpleGraph V} (S : Finset V) (L : V → Finset (Fin 3)) :
    ∃ X₀ ⊆ subListSizeFinset S L 2,
      (∀ v ∈ S, IsTwinBridgeVertex G S L v → ∃ a ∈ X₀, G.Adj a v) ∧
      2 * X₀.card =
        (by classical exact ((subListSizeFinset S L 3).filter fun v ↦
          ∃ a ∈ X₀, G.Adj a v).card) := by
  classical
  let A := subListSizeFinset S L 2
  let B := subListSizeFinset S L 3
  have hind : ∀ T : Finset V, (∀ v ∈ T, IsTwinBridgeVertex G S L v) →
      ∃ X₀ ⊆ A, (∀ v ∈ T, ∃ a ∈ X₀, G.Adj a v) ∧
        (∀ a ∈ X₀, ∃ v', IsTwinBridgeVertex G S L v' ∧ G.Adj a v') ∧
        2 * X₀.card = (B.filter fun w ↦ ∃ a ∈ X₀, G.Adj a w).card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp⟩
    | @insert v T hvNot ih =>
      intro hTB
      have hvTB : IsTwinBridgeVertex G S L v := hTB v (Finset.mem_insert_self v T)
      obtain ⟨X₀, hX₀A, hcov, hanch, h2⟩ :=
        ih fun x hx ↦ hTB x (Finset.mem_insert_of_mem hx)
      by_cases hcov_v : ∃ a ∈ X₀, G.Adj a v
      · refine ⟨X₀, hX₀A, fun x hx ↦ ?_, hanch, h2⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hcov_v
        · exact hcov x hxT
      · obtain ⟨u₁, u₂, p, _, hN2v, _, hLu₁, hpS, hpv, hLp, _, hNu₁, _, _, _⟩ :=
          hvTB.exists_witness_mem
        have hu₁_mem : u₁ ∈ subListLeTwoNeighbors G S L v := (hN2v u₁).mpr (Or.inl rfl)
        have hu₁_nb := mem_subListLeTwoNeighbors.mp hu₁_mem
        have hu₁A : u₁ ∈ A := mem_subListSizeFinset.mpr ⟨hu₁_nb.1.1, hLu₁⟩
        have hu₁_adj_v : G.Adj u₁ v := hu₁_nb.1.2.symm
        have hu₁_not_X₀ : u₁ ∉ X₀ := fun h ↦ hcov_v ⟨u₁, h, hu₁_adj_v⟩
        let Y₀ := B.filter fun w ↦ ∃ a ∈ X₀, G.Adj a w
        have hv_not_Y₀ : v ∉ Y₀ := fun h ↦ hcov_v (Finset.mem_filter.mp h).2
        have hp_not_Y₀ : p ∉ Y₀ := by
          intro hpY
          rcases (Finset.mem_filter.mp hpY).2 with ⟨a, haX₀, hap⟩
          obtain ⟨v', hv'TB, hav'⟩ := hanch a haX₀
          obtain ⟨u₁', u₂', p', _, hN2v', _, _, hp'S, hp'v', _, _, hNu₁', hNu₂', _, _⟩ :=
            hv'TB.exists_witness_mem
          have ha_mem := mem_subListSizeFinset.mp (hX₀A haX₀)
          have ha_N2 : a ∈ subListLeTwoNeighbors G S L v' :=
            mem_subListLeTwoNeighbors.mpr ⟨⟨ha_mem.1, hav'.symm⟩, by omega⟩
          have ha_N_eq : ∀ w, w ∈ subNeighbors G S a ↔ w = v' ∨ w = p' := by
            rcases (hN2v' a).mp ha_N2 with rfl | rfl
            · exact hNu₁'
            · exact hNu₂'
          have hp_in_pair' : p ∈ ({v', p'} : Finset V) := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using
              (ha_N_eq p).mp (mem_subNeighbors.mpr ⟨hpS, hap⟩)
          have hpair_eq := twinBridge_pair_eq_or_disjoint hvTB hpv
            ⟨u₁, hu₁_mem, (hNu₁ p).mpr (Or.inr rfl)⟩
            hv'TB hp'v' ⟨u₁', (hN2v' u₁').mpr (Or.inl rfl), (hNu₁' p').mpr (Or.inr rfl)⟩
          have hndisj : ¬ Disjoint ({v, p} : Finset V) {v', p'} :=
            Finset.not_disjoint_iff.mpr
              ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p), hp_in_pair'⟩
          have heq_pairs := hpair_eq.resolve_right hndisj
          have hv_in_pair' : v ∈ ({v', p'} : Finset V) :=
            heq_pairs ▸ Finset.mem_insert_self v {p}
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_pair'
          have hav : G.Adj a v :=
            (mem_subNeighbors.mp ((ha_N_eq v).mpr hv_in_pair')).2
          exact hcov_v ⟨a, haX₀, hav⟩
        have hY₀_eq : (B.filter fun w ↦ ∃ a ∈ insert u₁ X₀, G.Adj a w) = Y₀ ∪ {v, p} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Y₀]
          constructor
          · rintro ⟨hwB, a, hau₁ | ha, haw⟩
            · rw [hau₁] at haw
              have hwN : w ∈ subNeighbors G S u₁ :=
                mem_subNeighbors.mpr ⟨(mem_subListSizeFinset.mp hwB).1, haw⟩
              exact Or.inr ((hNu₁ w).mp hwN)
            · exact Or.inl ⟨hwB, a, ha, haw⟩
          · rintro (⟨hwB, a, ha, haw⟩ | hwvp)
            · exact ⟨hwB, a, Or.inr ha, haw⟩
            · rcases hwvp with hwv | hwp
              · rw [hwv]
                exact ⟨mem_subListSizeFinset.mpr ⟨hvTB.mem_sub, hvTB.card_list_eq_three⟩,
                  u₁, Or.inl rfl, hu₁_adj_v⟩
              · rw [hwp]
                exact ⟨mem_subListSizeFinset.mpr ⟨hpS, hLp⟩,
                  u₁, Or.inl rfl, (mem_subNeighbors.mp ((hNu₁ p).mpr (Or.inr rfl))).2⟩
        have hdisj : Disjoint Y₀ ({v, p} : Finset V) := by
          rw [Finset.disjoint_left]
          intro w hwY hwvp
          rcases Finset.mem_insert.mp hwvp with rfl | hwp
          · exact hv_not_Y₀ hwY
          · rw [Finset.mem_singleton.mp hwp] at hwY; exact hp_not_Y₀ hwY
        refine ⟨insert u₁ X₀, Finset.insert_subset_iff.mpr ⟨hu₁A, hX₀A⟩, fun x hx ↦ ?_,
          fun a ha ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact ⟨u₁, Finset.mem_insert_self u₁ X₀, hu₁_adj_v⟩
          · rcases hcov x hxT with ⟨a, haX₀, hax⟩
            exact ⟨a, Finset.mem_insert_of_mem haX₀, hax⟩
        · rcases Finset.mem_insert.mp ha with rfl | haX₀
          · exact ⟨v, hvTB, hu₁_adj_v⟩
          · exact hanch a haX₀
        · change 2 * X₀.card = Y₀.card at h2
          rw [Finset.card_insert_of_notMem hu₁_not_X₀, hY₀_eq,
            Finset.card_union_of_disjoint hdisj, Finset.card_pair hpv.symm]
          omega
  obtain ⟨X₀, hX₀A, hcov, _, h2⟩ :=
    hind (S.filter (IsTwinBridgeVertex G S L)) fun _ hx ↦ (Finset.mem_filter.mp hx).2
  exact ⟨X₀, hX₀A, fun v hvS hvTB ↦ hcov v (Finset.mem_filter.mpr ⟨hvS, hvTB⟩), h2⟩

end TwinBridgeSeed

/-! ### 3. Algebraic Inequalities, Greedy Extension, and Case 4 Partition -/

section Case4Partition

variable {V : Type*}

private lemma two_pow_le_branchingRoot_pow_of_five_mul {k m : ℕ} (hkm : 5 * k ≤ m) :
    (2 : ℝ) ^ k ≤ branchingRoot ^ m := by
  have hbase : (2 : ℝ) ^ k ≤ (branchingRoot ^ 5) ^ k :=
    pow_le_pow_left₀ (by norm_num) two_le_branchingRoot_pow_five k
  rw [← pow_mul] at hbase
  exact hbase.trans (pow_le_pow_right₀ one_le_branchingRoot hkm)

private lemma branchingRoot_pow_le_13196_rpow {m : ℕ} :
    branchingRoot ^ m ≤ (1.3196 : ℝ) ^ ((m : ℝ) / 2) := by
  have hle := pow_le_pow_left₀ branchingRoot_nonneg branchingRoot_le_sqrt m
  have hsqrt : (Real.sqrt 1.3196) ^ m = (1.3196 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
      mul_comm, div_eq_mul_inv]
  exact hsqrt ▸ hle

/-- First part of the Case 4 complexity bound (`main.tex:526`): if `2 * x₁ ≤ y₁`, then
`2 ^ x₁ ≤ 1.3196 ^ (y₁ + 0.5 * x₁)`. -/
theorem two_pow_le_rpow_case4_part1 {x₁ y₁ : ℕ} (h : 2 * x₁ ≤ y₁) :
    (2 : ℝ) ^ x₁ ≤ (1.3196 : ℝ) ^ ((y₁ : ℝ) + 0.5 * (x₁ : ℝ)) := by
  have h5 : 5 * x₁ ≤ 2 * y₁ + x₁ := by omega
  have hbr := (two_pow_le_branchingRoot_pow_of_five_mul h5).trans
    (branchingRoot_pow_le_13196_rpow (m := 2 * y₁ + x₁))
  have hexp : ((2 * y₁ + x₁ : ℕ) : ℝ) / 2 = (y₁ : ℝ) + 0.5 * (x₁ : ℝ) := by
    push_cast; ring
  exact hexp ▸ hbr

/-- Second part of the Case 4 complexity bound (repaired `main.tex:530`): if `3 * y₂ ≤ x₂`, then
`2 ^ y₂ ≤ 1.3196 ^ (y₂ + 0.5 * x₂)`. -/
theorem two_pow_le_rpow_case4_part2 {x₂ y₂ : ℕ} (h : 3 * y₂ ≤ x₂) :
    (2 : ℝ) ^ y₂ ≤ (1.3196 : ℝ) ^ ((y₂ : ℝ) + 0.5 * (x₂ : ℝ)) := by
  have h5 : 5 * y₂ ≤ 2 * y₂ + x₂ := by omega
  have hbr := (two_pow_le_branchingRoot_pow_of_five_mul h5).trans
    (branchingRoot_pow_le_13196_rpow (m := 2 * y₂ + x₂))
  have hexp : ((2 * y₂ + x₂ : ℕ) : ℝ) / 2 = (y₂ : ℝ) + 0.5 * (x₂ : ℝ) := by
    push_cast; ring
  exact hexp ▸ hbr

/-- Combined integer-measure Case 4 complexity bound: if `2 * x₁ ≤ y₁` and `3 * y₂ ≤ x₂`, then
`2 ^ (x₁ + y₂) ≤ branchingRoot ^ (2 * (y₁ + y₂) + (x₁ + x₂))`. -/
theorem two_pow_add_le_branchingRoot_pow {x₁ y₁ x₂ y₂ : ℕ}
    (h1 : 2 * x₁ ≤ y₁) (h2 : 3 * y₂ ≤ x₂) :
    (2 : ℝ) ^ (x₁ + y₂) ≤ branchingRoot ^ (2 * (y₁ + y₂) + (x₁ + x₂)) :=
  two_pow_le_branchingRoot_pow_of_five_mul (by omega)

/-- Bipartite degree double-counting bound for the repaired Case 4 inequality (`main.tex:513`): if
every vertex in `X₂` has at most `1` neighbor in `Y₂` and every vertex in `Y₂` has at least `3`
neighbors in `X₂`, then `3 * Y₂.card ≤ X₂.card`. -/
theorem case4_bipartite_card_bound (G : SimpleGraph V) (X₂ Y₂ : Finset V)
    (hX₂ : ∀ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ 1)
    (hY₂ : ∀ y ∈ Y₂, 3 ≤ (subNeighbors G X₂ y).card) : 3 * Y₂.card ≤ X₂.card := by
  classical
  have hlow : 3 * Y₂.card ≤ ∑ y ∈ Y₂, (subNeighbors G X₂ y).card := by
    rw [show 3 * Y₂.card = ∑ _ ∈ Y₂, 3 by simp [mul_comm]]
    exact Finset.sum_le_sum hY₂
  have hswap : ∑ y ∈ Y₂, (subNeighbors G X₂ y).card = ∑ x ∈ X₂, (subNeighbors G Y₂ x).card := by
    simp only [subNeighbors_def, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      simp [G.adj_comm]
  have hup : ∑ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ X₂.card :=
    (Finset.sum_le_sum hX₂).trans (by simp)
  omega

/-- **Case 4 Greedy Partition (`main.tex:505--513`)**: under `HasCase4Condition G S L`,
the list-`2` set `A` and list-`3` set `B` partition into `(X₁, X₂)` and `(Y₁, Y₂)` satisfying
`2 * X₁.card ≤ Y₁.card`, `∀ a ∈ X₂, (subNeighbors G Y₂ a).card ≤ 1`,
`∀ v ∈ Y₂, ¬ IsTwinBridgeVertex G S L v`, `∀ v ∈ Y₂, 3 ≤ (subNeighbors G X₂ v).card`, the
repaired bound `3 * Y₂.card ≤ X₂.card`, and `2 ^ (X₁.card + Y₂.card)` bounded by both
`branchingRoot ^ subScaledMeasure S L` and `1.3196 ^ subListExponent S L`. -/
theorem case4_exists_partition {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (h4 : HasCase4Condition G S L) :
    ∃ X₁ X₂ Y₁ Y₂ : Finset V,
      X₁ ⊆ subListSizeFinset S L 2 ∧
      (by classical exact
        X₂ = subListSizeFinset S L 2 \ X₁ ∧
        Y₁ = (subListSizeFinset S L 3).filter (fun v ↦ ∃ a ∈ X₁, G.Adj a v) ∧
        Y₂ = subListSizeFinset S L 3 \ Y₁) ∧
      2 * X₁.card ≤ Y₁.card ∧
      (∀ a ∈ X₂, (subNeighbors G Y₂ a).card ≤ 1) ∧
      (∀ v ∈ Y₂, ¬ IsTwinBridgeVertex G S L v) ∧
      (∀ v ∈ Y₂, 3 ≤ (subNeighbors G X₂ v).card) ∧
      3 * Y₂.card ≤ X₂.card ∧
      (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L) ∧
      (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ (1.3196 : ℝ) ^ (subListExponent S L) := by
  classical
  let A := subListSizeFinset S L 2
  let B := subListSizeFinset S L 3
  obtain ⟨X₀, hX₀A, hX₀cov, hX₀card⟩ := exists_twinBridge_seed S L
  have hgreedy : ∀ k : ℕ, ∀ X : Finset V, X ⊆ A → X₀ ⊆ X →
      2 * X.card ≤ (B.filter fun v ↦ ∃ a ∈ X, G.Adj a v).card →
      (A \ X).card ≤ k →
      ∃ X₁ ⊆ A, X₀ ⊆ X₁ ∧
        2 * X₁.card ≤ (B.filter fun v ↦ ∃ a ∈ X₁, G.Adj a v).card ∧
        ∀ a ∈ A \ X₁,
          (subNeighbors G (B \ (B.filter fun v ↦ ∃ b ∈ X₁, G.Adj b v)) a).card ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro X hXA hX₀X h2X hrem
      have hAE : A \ X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
      exact ⟨X, hXA, hX₀X, h2X, fun a ha ↦ absurd (hAE ▸ ha) (Finset.notMem_empty a)⟩
    | succ k ih =>
      intro X hXA hX₀X h2X hrem
      let Y := B.filter fun v ↦ ∃ a ∈ X, G.Adj a v
      by_cases hex : ∃ a ∈ A \ X, 2 ≤ (subNeighbors G (B \ Y) a).card
      · rcases hex with ⟨a, haAX, ha2⟩
        have haA : a ∈ A := (Finset.mem_sdiff.mp haAX).1
        have haX : a ∉ X := (Finset.mem_sdiff.mp haAX).2
        let X' := insert a X
        let Y' := B.filter fun v ↦ ∃ b ∈ X', G.Adj b v
        have hY'_eq : Y' = Y ∪ subNeighbors G (B \ Y) a := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_union, mem_subNeighbors, Finset.mem_sdiff,
            Finset.mem_insert, Y', Y, X']
          constructor
          · rintro ⟨hvB, b, hba | hbX, hbv⟩
            · by_cases hvY : ∃ c ∈ X, G.Adj c v
              · exact Or.inl ⟨hvB, hvY⟩
              · exact Or.inr ⟨⟨hvB, fun h ↦ hvY h.2⟩, hba ▸ hbv⟩
            · exact Or.inl ⟨hvB, b, hbX, hbv⟩
          · rintro (⟨hvB, b, hbX, hbv⟩ | ⟨⟨hvB, _⟩, hav⟩)
            · exact ⟨hvB, b, Or.inr hbX, hbv⟩
            · exact ⟨hvB, a, Or.inl rfl, hav⟩
        have hdisj : Disjoint Y (subNeighbors G (B \ Y) a) := by
          rw [Finset.disjoint_left]
          intro v hvY hvN
          exact (Finset.mem_sdiff.mp (mem_subNeighbors.mp hvN).1).2 hvY
        have h2X' : 2 * X'.card ≤ Y'.card := by
          change 2 * X.card ≤ Y.card at h2X
          rw [Finset.card_insert_of_notMem haX, hY'_eq, Finset.card_union_of_disjoint hdisj]
          omega
        have hrem' : (A \ X').card ≤ k := by
          have hsub : A \ X' = (A \ X).erase a := by
            ext w; simp [X', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          rw [hsub, Finset.card_erase_of_mem haAX]
          omega
        exact ih X' (Finset.insert_subset_iff.mpr ⟨haA, hXA⟩)
          (hX₀X.trans (Finset.subset_insert a X)) h2X' hrem'
      · push Not at hex
        exact ⟨X, hXA, hX₀X, h2X, fun a ha ↦ Nat.lt_succ_iff.mp (hex a ha)⟩
  obtain ⟨X₁, hX₁A, hX₀X₁, h2X₁, hX₂_deg⟩ :=
    hgreedy (A \ X₀).card X₀ hX₀A Finset.Subset.rfl hX₀card.le le_rfl
  let X₂ := A \ X₁
  let Y₁ := B.filter fun v ↦ ∃ a ∈ X₁, G.Adj a v
  let Y₂ := B \ Y₁
  have hY₂_notTB : ∀ v ∈ Y₂, ¬ IsTwinBridgeVertex G S L v := by
    intro v hvY₂ hvTB
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvY₂).1
    have hvS : v ∈ S := (mem_subListSizeFinset.mp hvB).1
    obtain ⟨a, haX₀, hav⟩ := hX₀cov v hvS hvTB
    exact (Finset.mem_sdiff.mp hvY₂).2 (Finset.mem_filter.mpr ⟨hvB, a, hX₀X₁ haX₀, hav⟩)
  have hY₂_deg : ∀ v ∈ Y₂, 3 ≤ (subNeighbors G X₂ v).card := by
    intro v hvY₂
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvY₂).1
    have hv_not_Y₁ : v ∉ Y₁ := (Finset.mem_sdiff.mp hvY₂).2
    rcases mem_subListSizeFinset.mp hvB with ⟨hvS, hLv⟩
    have h3A := h4.three_le_subNeighbors_two_of_not_twinBridge hvS hLv (hY₂_notTB v hvY₂)
    have hsub : subNeighbors G A v ⊆ subNeighbors G X₂ v := by
      intro a ha
      rcases mem_subNeighbors.mp ha with ⟨haA, hva⟩
      have haX₁ : a ∉ X₁ := fun ha' ↦
        hv_not_Y₁ (Finset.mem_filter.mpr ⟨hvB, a, ha', hva.symm⟩)
      exact mem_subNeighbors.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, haX₁⟩, hva⟩
    exact h3A.trans (Finset.card_le_card hsub)
  have h3Y₂ : 3 * Y₂.card ≤ X₂.card := case4_bipartite_card_bound G X₂ Y₂ hX₂_deg hY₂_deg
  have hA_card : X₁.card + X₂.card = subListSizeCount S L 2 := by
    rw [← card_subListSizeFinset, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hX₁A]
  have hY₁B : Y₁ ⊆ B := Finset.filter_subset _ B
  have hB_card : Y₁.card + Y₂.card = subListSizeCount S L 3 := by
    rw [← card_subListSizeFinset, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hY₁B]
  have hroot : (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L) := by
    have hmeas : 2 * (Y₁.card + Y₂.card) + (X₁.card + X₂.card) = subScaledMeasure S L := by
      rw [hA_card, hB_card, subScaledMeasure_def]
    exact hmeas ▸ two_pow_add_le_branchingRoot_pow h2X₁ h3Y₂
  have hrpow : (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ (1.3196 : ℝ) ^ (subListExponent S L) :=
    hroot.trans (pow_subScaledMeasure_le_rpow S L)
  exact ⟨X₁, X₂, Y₁, Y₂, hX₁A, ⟨rfl, rfl, rfl⟩, h2X₁, hX₂_deg, hY₂_notTB, hY₂_deg, h3Y₂,
    hroot, hrpow⟩

end Case4Partition

/-! ### 4. Computable `Fin 3` List-Splitting Reduction (`main.tex:524--525`) -/

section ListSplitting

variable {V : Type*}

/-- Deterministic selector mapping `b : Bool` to the two elements of a `2`-element subset
`s ⊆ Fin 3` (`false` selects `0` if `0 ∈ s` else `1`; `true` selects `2` if `2 ∈ s` else `1`). -/
def pickTwoColor (s : Finset (Fin 3)) (b : Bool) : Fin 3 :=
  if b then (if (2 : Fin 3) ∈ s then 2 else 1) else (if (0 : Fin 3) ∈ s then 0 else 1)

lemma pickTwoColor_def (s : Finset (Fin 3)) (b : Bool) :
    pickTwoColor s b =
      if b then (if (2 : Fin 3) ∈ s then 2 else 1) else (if (0 : Fin 3) ∈ s then 0 else 1) :=
  by rfl

@[simp] theorem pickTwoColor_true (s : Finset (Fin 3)) :
    pickTwoColor s true = if (2 : Fin 3) ∈ s then 2 else 1 := by rfl

@[simp] theorem pickTwoColor_false (s : Finset (Fin 3)) :
    pickTwoColor s false = if (0 : Fin 3) ∈ s then 0 else 1 := by rfl

/-- On any `2`-element subset `s ⊆ Fin 3`, `pickTwoColor s` maps `Bool` onto `s`. -/
theorem pickTwoColor_mem {s : Finset (Fin 3)} (hs : s.card = 2) :
    (∀ b : Bool, pickTwoColor s b ∈ s) ∧ (∀ c ∈ s, ∃ b : Bool, pickTwoColor s b = c) := by
  rcases Finset.card_eq_two.mp hs with ⟨x, y, hxy, rfl⟩
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide

/-- For any `2`-element list `s ⊆ Fin 3` and `b : Bool`, `pickTwoColor s b ∈ s`. -/
theorem pickTwoColor_mem_of_card_eq_two {s : Finset (Fin 3)} (hs : s.card = 2) (b : Bool) :
    pickTwoColor s b ∈ s := (pickTwoColor_mem hs).1 b

/-- Every element of a `2`-element list `s ⊆ Fin 3` equals `pickTwoColor s b` for some `b`. -/
theorem exists_bool_pickTwoColor {s : Finset (Fin 3)} (hs : s.card = 2) {c : Fin 3} (hc : c ∈ s) :
    ∃ b : Bool, pickTwoColor s b = c := (pickTwoColor_mem hs).2 c hc

/-- Case 4 subproblem list assignment induced by boolean choices `φ₁` on `X₁` and `φ₂` on `Y₂`:
vertices in `X₁` are fixed to `pickTwoColor (L x) (φ₁ x)`, vertices in `Y₁` have those chosen
neighbor colors deleted from `L x`, and vertices in `Y₂` are split into `L x ∩ {0}` vs
`(L x).erase 0`. -/
noncomputable def case4SubList (G : SimpleGraph V) (X₁ Y₁ Y₂ : Finset V)
    (L : V → Finset (Fin 3)) (φ₁ φ₂ : V → Bool) (x : V) : Finset (Fin 3) := by
  classical
  exact if x ∈ X₁ then {pickTwoColor (L x) (φ₁ x)}
    else if x ∈ Y₁ then
      L x \ ((subNeighbors G X₁ x).image fun a ↦ pickTwoColor (L a) (φ₁ a))
    else if x ∈ Y₂ then
      (if φ₂ x then L x ∩ {0} else (L x).erase 0)
    else L x

lemma case4SubList_def (G : SimpleGraph V) (X₁ Y₁ Y₂ : Finset V) (L : V → Finset (Fin 3))
    (φ₁ φ₂ : V → Bool) (x : V) : case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x =
      (by
        classical
        exact if x ∈ X₁ then {pickTwoColor (L x) (φ₁ x)}
          else if x ∈ Y₁ then
            L x \ ((subNeighbors G X₁ x).image fun a ↦ pickTwoColor (L a) (φ₁ a))
          else if x ∈ Y₂ then
            (if φ₂ x then L x ∩ {0} else (L x).erase 0)
          else L x) := by rfl

@[simp, grind =] theorem case4SubList_of_mem_left {G : SimpleGraph V} {X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} {φ₁ φ₂ : V → Bool} {x : V} (hx : x ∈ X₁) :
    case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x = {pickTwoColor (L x) (φ₁ x)} := by
  classical simp [case4SubList, hx]

/-- Value of `case4SubList` on `x ∈ Y₁ \ X₁`. -/
theorem case4SubList_of_mem_mid {G : SimpleGraph V} {X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} {φ₁ φ₂ : V → Bool} {x : V} (hx1 : x ∉ X₁) (hx2 : x ∈ Y₁) :
    case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x =
      (by
        classical
        exact L x \ ((subNeighbors G X₁ x).image fun a ↦ pickTwoColor (L a) (φ₁ a))) := by
  classical simp [case4SubList, hx1, hx2]

/-- Value of `case4SubList` on `x ∈ Y₂ \ (X₁ ∪ Y₁)`. -/
theorem case4SubList_of_mem_right {G : SimpleGraph V} {X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} {φ₁ φ₂ : V → Bool} {x : V} (hx1 : x ∉ X₁) (hx2 : x ∉ Y₁)
    (hx3 : x ∈ Y₂) :
    case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x = if φ₂ x then L x ∩ {0} else (L x).erase 0 := by
  classical simp [case4SubList, hx1, hx2, hx3]

/-- On a vertex `x ∈ Y₂ \ (X₁ ∪ Y₁)` with `(L x).card = 3`, `case4SubList` equals `{0}` when
`φ₂ x = true` and `{1, 2}` when `φ₂ x = false`. -/
theorem case4SubList_of_mem_right_of_card_eq_three {G : SimpleGraph V} {X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} {φ₁ φ₂ : V → Bool} {x : V} (hx1 : x ∉ X₁) (hx2 : x ∉ Y₁)
    (hx3 : x ∈ Y₂) (hLx : (L x).card = 3) :
    case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x = if φ₂ x then {0} else {1, 2} := by
  have huniv : L x = Finset.univ := Finset.eq_univ_of_card (L x) (by simpa using hLx)
  rw [case4SubList_of_mem_right hx1 hx2 hx3, huniv]
  cases φ₂ x
  · decide
  · decide

/-- Value of `case4SubList` outside `X₁ ∪ Y₁ ∪ Y₂`. -/
theorem case4SubList_of_notMem {G : SimpleGraph V} {X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} {φ₁ φ₂ : V → Bool} {x : V} (hx1 : x ∉ X₁) (hx2 : x ∉ Y₁)
    (hx3 : x ∉ Y₂) : case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x = L x := by
  classical simp [case4SubList, hx1, hx2, hx3]

/-- Every list produced by `case4SubList` on `x ∈ S` has cardinality at most `2` whenever
list-size-`3` vertices in `Y₁` have a neighbor in `X₁` and vertices outside `X₁ ∪ Y₁ ∪ Y₂` have
list size at most `2`. -/
theorem card_case4SubList_le_two {G : SimpleGraph V} {S X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} (φ₁ φ₂ : V → Bool)
    (hY₁ : ∀ v ∈ Y₁, v ∈ S → (L v).card = 3 → ∃ a ∈ X₁, G.Adj a v)
    (hRest : ∀ x ∈ S, x ∉ X₁ → x ∉ Y₁ → x ∉ Y₂ → (L x).card ≤ 2) :
    ∀ x ∈ S, (case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x).card ≤ 2 := by
  classical
  intro x hxS
  by_cases hx1 : x ∈ X₁
  · rw [case4SubList_of_mem_left hx1, Finset.card_singleton]
    decide
  · by_cases hx2 : x ∈ Y₁
    · rw [case4SubList_of_mem_mid hx1 hx2]
      have hle3 : (L x).card ≤ 3 := by simpa using (L x).card_le_univ
      by_cases h3 : (L x).card = 3
      · obtain ⟨a, haX₁, hax⟩ := hY₁ x hx2 hxS h3
        let c := pickTwoColor (L a) (φ₁ a)
        have hcLx : c ∈ L x := by
          rw [Finset.eq_univ_of_card (L x) (by simpa using h3)]
          exact Finset.mem_univ c
        have hc_img : c ∈ (subNeighbors G X₁ x).image fun b ↦ pickTwoColor (L b) (φ₁ b) :=
          Finset.mem_image.mpr ⟨a, mem_subNeighbors.mpr ⟨haX₁, hax.symm⟩, rfl⟩
        have hsub : L x \ ((subNeighbors G X₁ x).image fun b ↦ pickTwoColor (L b) (φ₁ b)) ⊆
            (L x).erase c := fun d hd ↦ by
          rcases Finset.mem_sdiff.mp hd with ⟨hdLx, hdNot⟩
          exact Finset.mem_erase.mpr ⟨fun hdc ↦ hdNot (hdc ▸ hc_img), hdLx⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hcLx, h3] at hcard
        exact hcard
      · exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
    · by_cases hx3 : x ∈ Y₂
      · rw [case4SubList_of_mem_right hx1 hx2 hx3]
        cases φ₂ x
        · have hsub : (L x).erase 0 ⊆ ({1, 2} : Finset (Fin 3)) := fun d hd ↦ by
            have hd0 := (Finset.mem_erase.mp hd).1
            fin_cases d
            · exact absurd rfl hd0
            · exact Finset.mem_insert_self 1 {2}
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)
          exact (Finset.card_le_card hsub).trans (by decide)
        · exact (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      · rw [case4SubList_of_notMem hx1 hx2 hx3]
        exact hRest x hxS hx1 hx2 hx3

/-- Specialization of `card_case4SubList_le_two` to the Case 4 partition sets `Y₁` and `Y₂` of
`subListSizeFinset S L 3`. -/
theorem card_case4SubList_le_two_of_partition {G : SimpleGraph V} {S X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} (φ₁ φ₂ : V → Bool)
    (hY₁ : Y₁ = (by
      classical
      exact (subListSizeFinset S L 3).filter fun v ↦ ∃ a ∈ X₁, G.Adj a v))
    (hY₂ : Y₂ = (by classical exact subListSizeFinset S L 3 \ Y₁)) :
    ∀ x ∈ S, (case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂ x).card ≤ 2 := by
  classical
  refine card_case4SubList_le_two φ₁ φ₂ (fun v hv hvS _ ↦ ?_) (fun x hxS _ hxY₁ hxY₂ ↦ ?_)
  · rw [hY₁] at hv
    exact (Finset.mem_filter.mp hv).2
  · have hxNotB : x ∉ subListSizeFinset S L 3 := fun hxB ↦
      hxY₂ (hY₂ ▸ Finset.mem_sdiff.mpr ⟨hxB, hxY₁⟩)
    have hne3 : (L x).card ≠ 3 := fun h3 ↦ hxNotB (mem_subListSizeFinset.mpr ⟨hxS, h3⟩)
    have hle3 : (L x).card ≤ 3 := by simpa using (L x).card_le_univ
    omega

/-- Splitting equivalence over arbitrary boolean choice functions `φ₁, φ₂ : V → Bool`:
`(G, S, L)` is list-colorable iff some `(φ₁, φ₂)` yields a list-colorable subproblem under
`case4SubList`. -/
theorem case4_hasSubgraphListColoring_iff_exists_fn {G : SimpleGraph V} {S X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} (hX₁ : X₁ ⊆ subListSizeFinset S L 2) :
    HasSubgraphListColoring G S L ↔ ∃ (φ₁ φ₂ : V → Bool),
      HasSubgraphListColoring G S (case4SubList G X₁ Y₁ Y₂ L φ₁ φ₂) := by
  classical
  constructor
  · intro hcol
    rcases hasSubgraphListColoring_iff_exists_fn.mp hcol with ⟨f, hfL, hfAdj⟩
    have hpick : ∀ a : V, a ∈ X₁ → ∃ b : Bool, pickTwoColor (L a) b = f a := fun a ha ↦ by
      have haS := mem_subListSizeFinset.mp (hX₁ ha)
      exact exists_bool_pickTwoColor haS.2 (hfL a haS.1)
    let φ₁ : V → Bool := fun a ↦ if ha : a ∈ X₁ then (hpick a ha).choose else false
    let φ₂ : V → Bool := fun v ↦ decide (f v = 0)
    have hφ₁ : ∀ a ∈ X₁, pickTwoColor (L a) (φ₁ a) = f a := fun a ha ↦ by
      simp only [φ₁, ha, ↓reduceDIte]
      exact (hpick a ha).choose_spec
    refine ⟨φ₁, φ₂, hasSubgraphListColoring_iff_exists_fn.mpr ⟨f, fun x hxS ↦ ?_, hfAdj⟩⟩
    by_cases hx1 : x ∈ X₁
    · rw [case4SubList_of_mem_left hx1, Finset.mem_singleton, hφ₁ x hx1]
    · by_cases hx2 : x ∈ Y₁
      · rw [case4SubList_of_mem_mid hx1 hx2, Finset.mem_sdiff, Finset.mem_image]
        refine ⟨hfL x hxS, ?_⟩
        rintro ⟨a, haN, hfa⟩
        rcases mem_subNeighbors.mp haN with ⟨haX₁, hxa⟩
        have haS : a ∈ S := (mem_subListSizeFinset.mp (hX₁ haX₁)).1
        rw [hφ₁ a haX₁] at hfa
        exact hfAdj x hxS a haS hxa hfa.symm
      · by_cases hx3 : x ∈ Y₂
        · rw [case4SubList_of_mem_right hx1 hx2 hx3]
          by_cases hfx0 : f x = 0
          · simp only [φ₂, decide_eq_true hfx0, ↓reduceIte, Finset.mem_inter,
              Finset.mem_singleton]
            exact ⟨hfL x hxS, hfx0⟩
          · simp only [φ₂, decide_eq_false hfx0, Bool.false_eq_true, ↓reduceIte,
              Finset.mem_erase, ne_eq]
            exact ⟨hfx0, hfL x hxS⟩
        · rw [case4SubList_of_notMem hx1 hx2 hx3]
          exact hfL x hxS
  · rintro ⟨φ₁, φ₂, hcol⟩
    refine hcol.mono_list fun x _ ↦ ?_
    by_cases hx1 : x ∈ X₁
    · rw [case4SubList_of_mem_left hx1, Finset.singleton_subset_iff]
      exact pickTwoColor_mem_of_card_eq_two (mem_subListSizeFinset.mp (hX₁ hx1)).2 (φ₁ x)
    · by_cases hx2 : x ∈ Y₁
      · rw [case4SubList_of_mem_mid hx1 hx2]
        exact Finset.sdiff_subset
      · by_cases hx3 : x ∈ Y₂
        · rw [case4SubList_of_mem_right hx1 hx2 hx3]
          cases φ₂ x
          · exact Finset.erase_subset 0 (L x)
          · exact Finset.inter_subset_left
        · rw [case4SubList_of_notMem hx1 hx2 hx3]

/-- Finite-domain splitting equivalence (`main.tex:524`): `(G, S, L)` is list-colorable iff
some pair `(φ₁ : X₁ → Bool, φ₂ : Y₂ → Bool)` yields a list-colorable subproblem under
`case4SubList`. -/
theorem case4_hasSubgraphListColoring_iff {G : SimpleGraph V} {S X₁ Y₁ Y₂ : Finset V}
    {L : V → Finset (Fin 3)} (hX₁ : X₁ ⊆ subListSizeFinset S L 2) :
    HasSubgraphListColoring G S L ↔ ∃ (φ₁ : X₁ → Bool) (φ₂ : Y₂ → Bool),
      HasSubgraphListColoring G S (case4SubList G X₁ Y₁ Y₂ L
        (by classical exact fun v ↦ if hv : v ∈ X₁ then φ₁ ⟨v, hv⟩ else false)
        (by classical exact fun v ↦ if hv : v ∈ Y₂ then φ₂ ⟨v, hv⟩ else false)) := by
  classical
  rw [case4_hasSubgraphListColoring_iff_exists_fn (Y₁ := Y₁) (Y₂ := Y₂) hX₁]
  constructor
  · rintro ⟨φ₁, φ₂, hcol⟩
    refine ⟨fun v ↦ φ₁ v.1, fun v ↦ φ₂ v.1, (hasSubgraphListColoring_congr_list fun x _ ↦ ?_).mp
      hcol⟩
    by_cases hx1 : x ∈ X₁
    · simp [hx1]
    · by_cases hx2 : x ∈ Y₁
      · rw [case4SubList_of_mem_mid hx1 hx2, case4SubList_of_mem_mid hx1 hx2]
        refine congr_arg (L x \ ·) (Finset.image_congr fun a ha ↦ ?_)
        have haX₁ := (mem_subNeighbors.mp ha).1
        simp [haX₁]
      · by_cases hx3 : x ∈ Y₂
        · simp [case4SubList_of_mem_right hx1 hx2 hx3, hx3]
        · simp [case4SubList_of_notMem hx1 hx2 hx3]
  · rintro ⟨φ₁, φ₂, hcol⟩
    exact ⟨_, _, hcol⟩

/-- Total number of `(X₁ → Bool) × (Y₂ → Bool)` splitting assignments equals
`2 ^ (X₁.card + Y₂.card)`. -/
theorem natCard_case4_assignments (X₁ Y₂ : Finset V) :
    Nat.card ((X₁ → Bool) × (Y₂ → Bool)) = 2 ^ (X₁.card + Y₂.card) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Fintype.card_coe, pow_add]

/-- **Unified Case 4 Reduction (`main.tex:502--534`)**: under `HasCase4Condition G S L`, there
exist `X₁ ⊆ subListSizeFinset S L 2` and `Y₁, Y₂ ⊆ subListSizeFinset S L 3` such that
`(2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L)` (and hence
`≤ 1.3196 ^ subListExponent S L`), every `case4SubList` assignment has list size at most `2` on
`S`, and `HasSubgraphListColoring G S L` holds iff it holds for some `(φ₁ : X₁ → Bool)` and
`(φ₂ : Y₂ → Bool)`. -/
theorem case4_reduction {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}
    (h4 : HasCase4Condition G S L) :
    ∃ X₁ Y₁ Y₂ : Finset V,
      X₁ ⊆ subListSizeFinset S L 2 ∧
      (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L) ∧
      (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ (1.3196 : ℝ) ^ (subListExponent S L) ∧
      (∀ (φ₁ : X₁ → Bool) (φ₂ : Y₂ → Bool), ∀ x ∈ S,
        (case4SubList G X₁ Y₁ Y₂ L
          (by classical exact fun v ↦ if hv : v ∈ X₁ then φ₁ ⟨v, hv⟩ else false)
          (by classical exact fun v ↦ if hv : v ∈ Y₂ then φ₂ ⟨v, hv⟩ else false) x).card ≤ 2) ∧
      (HasSubgraphListColoring G S L ↔ ∃ (φ₁ : X₁ → Bool) (φ₂ : Y₂ → Bool),
        HasSubgraphListColoring G S (case4SubList G X₁ Y₁ Y₂ L
          (by classical exact fun v ↦ if hv : v ∈ X₁ then φ₁ ⟨v, hv⟩ else false)
          (by classical exact fun v ↦ if hv : v ∈ Y₂ then φ₂ ⟨v, hv⟩ else false))) := by
  classical
  obtain ⟨X₁, _, Y₁, Y₂, hX₁, ⟨_, hY₁, hY₂⟩, _, _, _, _, _, hroot, hrpow⟩ :=
    case4_exists_partition h4
  refine ⟨X₁, Y₁, Y₂, hX₁, hroot, hrpow, fun φ₁ φ₂ x hx ↦
    card_case4SubList_le_two_of_partition _ _ hY₁ hY₂ x hx,
    case4_hasSubgraphListColoring_iff hX₁⟩

end ListSplitting

end Papers.arxiv_2104_06547
