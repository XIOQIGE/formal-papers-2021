module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04447.CharSeq

import Mathlib.Data.Finset.Card

/-!
# Termination of the Clean Factor Series (`\label{CFSstop}`)

This module proves termination (`\label{CFSstop}`) of the clean factor series from Section 4 of
Latapy, Phan, Crespelle, and Nguyen, *Termination of Multipartite Graph Series Arising from Complex
Network Modelling* (`arXiv:2103.04447v1`):

1. If `1 ≤ n = Fintype.card V`, then `CFSLevelVertex G k` is empty for every `k ≥ n + 1`
   (`isEmpty_cfsLevelVertex_of_card_le`), so `CFS(G)` terminates at rank at most `n`.
2. On the empty vertex type (`Fintype.card V = 0`), `CFSLevelVertex G 1 = K(G) = {∅}` while
   `CFSLevelVertex G 2` is empty (`isEmpty_cfsLevelVertex_two_of_isEmpty`), so `CFS(G)` stops at
   rank `1`.
3. Consequently, `cleanFactorSeries_terminates` establishes `IsFiniteCleanFactorSeries G` for every
   finite simple graph `G`, defining the least stopping rank `cfsStopRank G`
   (`not_isEffective_cfsStopRank`, `cfsStopRank_le_card_sub_one`) and the terminal multipartite
   representation `terminalCleanFactorGraph G` (`M(G)`).

## Main declarations

- `isEmpty_cfsLevelVertex_of_card_le`
- `isEmpty_cfsLevelVertex_two_of_isEmpty`
- `isEmpty_cfsLevelVertex_iff_not_isEffective`
- `cleanFactorSeries_terminates`
- `cfsStopRank`, `not_isEffective_cfsStopRank`, `isEffective_of_lt_cfsStopRank`
- `cfsStopRank_le_card_sub_one`, `cfsStopRank_eq_zero_of_isEmpty`
- `isEmpty_cfsLevelVertex_cfsStopRank_add_two`, `terminalCleanFactorGraph`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4, `\label{CFSstop}`,
`arXiv:2103.04447v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section Termination

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma false_of_cfsLevelVertex_two_card_one (G : SimpleGraph V) (hn : Fintype.card V = 1)
    (x : CFSLevelVertex G 2) : False := by
  have h2 := two_le_card_cfsLevelNeighbors_two_zero G x
  have hle : (cfsLevelNeighbors G 2 0 (by omega) x).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

private lemma false_of_cfsLevelVertex_three_card_two (G : SimpleGraph V) (hn : Fintype.card V = 2)
    (x : CFSLevelVertex G 3) : False := by
  have inv := charSeqInvariant G 3 (by omega)
  have hO2 := inv.two_mem_O (by omega) x
  rw [mem_nontrivialCliqueIntersections_iff] at hO2
  have huniv : charSeqElem G 3 (by omega) x 1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      have hle := Finset.card_le_univ (charSeqElem G 3 (by omega) x 1)
      omega)
  have hK2 := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hO2.1
  have hK_eq := containingCliques_univ_eq_empty_of_two_le_card G
    (two_le_card_maximalCliques_of_cfsLevelVertex G (by omega) x)
  rw [huniv, hK_eq, Finset.card_empty] at hK2
  omega

private lemma false_of_cfsLevelVertex_four_card_three (G : SimpleGraph V) (hn : Fintype.card V = 3)
    (x : CFSLevelVertex G 4) : False := by
  classical
  have inv := charSeqInvariant G 4 (by omega)
  have hO2 := inv.two_mem_O (by omega) x
  have hO2_2 := (mem_nontrivialCliqueIntersections_iff G).mp hO2 |>.2
  have hO2_O' := (mem_nontrivialCliqueIntersections_iff G).mp hO2 |>.1
  have hstrict := inv.strictMono x (Fin.mk_lt_mk.mpr (by omega) :
    (⟨1, by omega⟩ : Fin 3) < ⟨2, by omega⟩)
  have hcard_lt : (charSeqElem G 4 (by omega) x 1).card <
      (charSeqElem G 4 (by omega) x 2).card := Finset.card_lt_card hstrict
  have hle3 : (charSeqElem G 4 (by omega) x 2).card ≤ 3 := by
    have := Finset.card_le_univ (charSeqElem G 4 (by omega) x 2)
    omega
  have hO2_card : (charSeqElem G 4 (by omega) x 1).card = 2 := by omega
  have hK2 := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hO2_O'
  obtain ⟨C₁, hC₁, C₂, hC₂, hC12⟩ := Finset.one_lt_card.mp hK2
  have hsub_or_univ : ∀ C ∈ (containingCliques G) (charSeqElem G 4 (by omega) x 1),
      C = charSeqElem G 4 (by omega) x 1 ∨ C = Finset.univ := by
    intro C hC
    have hCm := (mem_containingCliques_iff G).mp hC
    have hcardC := Finset.card_le_card hCm.2
    have hcardU := Finset.card_le_univ C
    by_cases h2 : C.card = 2
    · left; exact (Finset.eq_of_subset_of_card_le hCm.2 (by omega)).symm
    · right; exact Finset.eq_univ_of_card C (by omega)
  have huniv_mem : Finset.univ ∈ (containingCliques G) (charSeqElem G 4 (by omega) x 1) := by
    rcases hsub_or_univ C₁ hC₁ with h1 | h1
    · rcases hsub_or_univ C₂ hC₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hC12
      · exact h2 ▸ hC₂
    · exact h1 ▸ hC₁
  have hC1_mem : charSeqElem G 4 (by omega) x 1 ∈ G.maximalCliquesFinset := by
    rcases hsub_or_univ C₁ hC₁ with h1 | h1
    · exact ((mem_containingCliques_iff G).mp (h1 ▸ hC₁)).1
    · rcases hsub_or_univ C₂ hC₂ with h2 | h2
      · exact ((mem_containingCliques_iff G).mp (h2 ▸ hC₂)).1
      · exact absurd (h1.trans h2.symm) hC12
  have hmax1 := G.maximal_isClique_of_mem_maximalCliquesFinset hC1_mem
  have hclU := G.isClique_of_mem_maximalCliquesFinset ((mem_containingCliques_iff G).mp huniv_mem).1
  have hsubU : ((Finset.univ : Finset V) : Set V) ⊆ (charSeqElem G 4 (by omega) x 1 : Set V) :=
    hmax1.2 hclU (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  have heqU := Finset.eq_univ_iff_forall.mpr fun v ↦ hsubU (Finset.mem_coe.mpr (Finset.mem_univ v))
  have hcard_eq := congrArg Finset.card heqU
  rw [Finset.card_univ, hn, hO2_card] at hcard_eq
  omega

private lemma card_charSeqElem_eq_of_card_ge_four (G : SimpleGraph V) (n : ℕ) (hn4 : 4 ≤ n)
    (hn : Fintype.card V = n) (x : CFSLevelVertex G (n + 1)) :
    (charSeqElem G (n + 1) (by omega) x (n - 2)).card = n - 1 ∧
    (charSeqElem G (n + 1) (by omega) x (n - 3)).card = n - 2 := by
  have inv := charSeqInvariant G (n + 1) (by omega)
  have hcard_ge : ∀ j, 1 ≤ j → j ≤ n - 1 →
      j + 1 ≤ (charSeqElem G (n + 1) (by omega) x j).card := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ r ih_r =>
      by_cases hr0 : r = 0
      · subst hr0
        exact (mem_nontrivialCliqueIntersections_iff G).mp (inv.two_mem_O (by omega) x) |>.2
      · have hlt := Finset.card_lt_card
          (inv.strictMono x (by simp : (⟨r, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩))
        have ihr := ih_r (by omega) (by omega)
        change (charSeqElem G (n + 1) (by omega) x r).card <
          (charSeqElem G (n + 1) (by omega) x (r + 1)).card at hlt
        omega
  have hcard_le : ∀ d, d ≤ n - 2 →
      (charSeqElem G (n + 1) (by omega) x (n - 1 - d)).card ≤ n - d := by
    intro d hd
    induction d with
    | zero =>
      simpa [hn] using Finset.card_le_univ (charSeqElem G (n + 1) (by omega) x (n - 1))
    | succ d ihd =>
      have hlt := Finset.card_lt_card (inv.strictMono x
        (by simp; omega : (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩))
      change (charSeqElem G (n + 1) (by omega) x (n - 1 - (d + 1))).card <
        (charSeqElem G (n + 1) (by omega) x (n - 1 - d)).card at hlt
      have ih := ihd (by omega)
      omega
  have hnm2_ge := hcard_ge (n - 2) (by omega) (by omega)
  have hnm2_le : (charSeqElem G (n + 1) (by omega) x (n - 2)).card ≤ n - 1 := by
    simpa [show n - 1 - 1 = n - 2 from by omega] using hcard_le 1 (by omega)
  have hnm3_ge := hcard_ge (n - 3) (by omega) (by omega)
  have hnm3_le : (charSeqElem G (n + 1) (by omega) x (n - 3)).card ≤ n - 2 := by
    simpa [show n - 1 - 2 = n - 3 from by omega] using hcard_le 2 (by omega)
  omega

private lemma exists_unique_outside_pair_of_card_ge_four (G : SimpleGraph V) (n : ℕ)
    (hn4 : 4 ≤ n) (hn : Fintype.card V = n) (x : CFSLevelVertex G (n + 1)) :
    ∃ (C D' : Finset V) (u w : V),
      C ∈ G.maximalCliquesFinset ∧
      charSeqElem G (n + 1) (by omega) x (n - 2) = C ∧
      D' ∈ G.maximalCliquesFinset ∧
      charSeqElem G (n + 1) (by omega) x (n - 3) ⊆ D' ∧
      D' ≠ C ∧
      Finset.univ \ C = {u} ∧
      C \ charSeqElem G (n + 1) (by omega) x (n - 3) = {w} ∧
      u ∈ D' ∧ w ∉ D' ∧ ¬G.Adj u w := by
  classical
  have inv := charSeqInvariant G (n + 1) (by omega)
  obtain ⟨hcard_nm2, hcard_nm3⟩ := card_charSeqElem_eq_of_card_ge_four G n hn4 hn x
  have hOnm2_cl : charSeqElem G (n + 1) (by omega) x (n - 2) ∈ (cliqueClosureFamily G) :=
    ((mem_nontrivialCliqueClosureFamily_iff G).mp
      (inv.mid_mem x (n - 2) (by omega) (by omega)).2).1
  have hOnm3_O : charSeqElem G (n + 1) (by omega) x (n - 3) ∈
      (nontrivialCliqueIntersections G) :=
    (inv.mid_mem x (n - 3) (by omega) (by omega)).1 (by omega)
  obtain ⟨C, hC⟩ := (containingCliques_nonempty_of_mem_cliqueClosureFamily G) hOnm2_cl
  rw [mem_containingCliques_iff] at hC
  have hC_ne_univ : C ≠ Finset.univ := by
    intro hCu
    subst hCu
    have h2max := two_le_card_maximalCliques_of_cfsLevelVertex G (by omega) x
    have hsub_sing : G.maximalCliquesFinset ⊆ {Finset.univ} := by
      intro D hD
      rw [Finset.mem_singleton]
      have hDmax := G.maximal_isClique_of_mem_maximalCliquesFinset hD
      have hUcl := G.isClique_of_mem_maximalCliquesFinset hC.1
      have hDU := hDmax.2 hUcl (by simp)
      exact Finset.eq_univ_iff_forall.mpr fun v ↦ hDU (Finset.mem_coe.mpr (Finset.mem_univ v))
    have hcard1 := Finset.card_le_card hsub_sing
    rw [Finset.card_singleton] at hcard1
    omega
  have hC_eq : C = charSeqElem G (n + 1) (by omega) x (n - 2) := by
    have hltU : C.card < n := by
      have := Finset.card_le_univ C
      by_contra hge
      exact hC_ne_univ (Finset.eq_univ_of_card C (by omega))
    exact (Finset.eq_of_subset_of_card_le hC.2 (by omega)).symm
  have hK_nm3 : 2 ≤ ((containingCliques G)
      (charSeqElem G (n + 1) (by omega) x (n - 3))).card :=
    (two_le_card_containingCliques_of_mem_cliqueIntersections G)
      ((mem_nontrivialCliqueIntersections_iff G).mp hOnm3_O).1
  obtain ⟨D1, hD1, D2, hD2, hD12⟩ := Finset.one_lt_card.mp hK_nm3
  obtain ⟨D', hD'mem, hD'ne⟩ :
      ∃ D ∈ (containingCliques G) (charSeqElem G (n + 1) (by omega) x (n - 3)), D ≠ C := by
    by_cases h1 : D1 = C
    · exact ⟨D2, hD2, h1 ▸ hD12.symm⟩
    · exact ⟨D1, hD1, h1⟩
  have hD'cl := (mem_containingCliques_iff G).mp hD'mem
  have hmaxC := G.maximal_isClique_of_mem_maximalCliquesFinset hC.1
  have hmaxD' := G.maximal_isClique_of_mem_maximalCliquesFinset hD'cl.1
  have hu_ex : (Finset.univ \ C).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hn, hC_eq, hcard_nm2]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hu_ex
  have hu_not_C : u ∉ C :=
    (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
  have hsub32 : charSeqElem G (n + 1) (by omega) x (n - 3) ⊆ C :=
    ((inv.strictMono x (by simp; omega : (⟨n - 3, by omega⟩ : Fin n) <
      ⟨n - 2, by omega⟩)).subset).trans hC.2
  have hw_ex : (C \ charSeqElem G (n + 1) (by omega) x (n - 3)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub32, hC_eq, hcard_nm2, hcard_nm3]
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hw_ex
  have hu_in_D' : u ∈ D' := by
    by_contra huD'
    have hsubC : (D' : Set V) ⊆ (C : Set V) := by
      intro v hv
      by_contra hvC
      have hv_sdiff : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
      rw [hu, Finset.mem_singleton] at hv_sdiff
      exact huD' (hv_sdiff ▸ hv)
    have hDC : (C : Set V) ⊆ (D' : Set V) := hmaxD'.2 hmaxC.1 hsubC
    exact hD'ne (Finset.Subset.antisymm (Finset.coe_subset.mp hsubC) (Finset.coe_subset.mp hDC))
  have hw_not_D' : w ∉ D' := by
    intro hwD'
    have hC_sub_D' : (C : Set V) ⊆ (D' : Set V) := by
      intro v hvC
      by_cases hv3 : v ∈ charSeqElem G (n + 1) (by omega) x (n - 3)
      · exact hD'cl.2 hv3
      · have hv_sdiff : v ∈ C \ charSeqElem G (n + 1) (by omega) x (n - 3) :=
          Finset.mem_sdiff.mpr ⟨hvC, hv3⟩
        rw [hw, Finset.mem_singleton] at hv_sdiff
        exact hv_sdiff ▸ hwD'
    exact hD'ne (Finset.Subset.antisymm
      (Finset.coe_subset.mp (hmaxC.2 hmaxD'.1 hC_sub_D')) (Finset.coe_subset.mp hC_sub_D'))
  have huw_not_adj : ¬G.Adj u w := by
    intro hadj
    have mem_nm3_of_C_ne : ∀ a ∈ C, a ≠ w →
        a ∈ charSeqElem G (n + 1) (by omega) x (n - 3) := by
      intro a haC haw
      by_contra ha3
      have ha_sdiff : a ∈ C \ charSeqElem G (n + 1) (by omega) x (n - 3) :=
        Finset.mem_sdiff.mpr ⟨haC, ha3⟩
      rw [hw, Finset.mem_singleton] at ha_sdiff
      exact haw ha_sdiff
    have eq_u_of_not_C : ∀ b, b ∉ C → b = u := by
      intro b hbC
      have hb_sdiff : b ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩
      rwa [hu, Finset.mem_singleton] at hb_sdiff
    have hU_clique : G.IsClique (Set.univ : Set V) := by
      intro a _ b _ hab
      by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
      · exact hmaxC.1 haC hbC hab
      · rw [eq_u_of_not_C b hbC] at hab ⊢
        by_cases haw : a = w
        · exact haw ▸ hadj.symm
        · exact hmaxD'.1 (hD'cl.2 (mem_nm3_of_C_ne a haC haw)) hu_in_D' hab
      · rw [eq_u_of_not_C a haC] at hab ⊢
        by_cases hbw : b = w
        · exact hbw ▸ hadj
        · exact hmaxD'.1 hu_in_D' (hD'cl.2 (mem_nm3_of_C_ne b hbC hbw)) hab
      · exact absurd ((eq_u_of_not_C a haC).trans (eq_u_of_not_C b hbC).symm) hab
    exact hu_not_C (hmaxC.2 hU_clique (by simp) (Set.mem_univ u))
  exact ⟨C, D', u, w, hC.1, hC_eq.symm, hD'cl.1, hD'cl.2, hD'ne, hu, hw, hu_in_D', hw_not_D',
    huw_not_adj⟩

private lemma false_of_cfsLevelVertex_succ_of_card_ge_four (G : SimpleGraph V) (n : ℕ)
    (hn4 : 4 ≤ n) (hn : Fintype.card V = n) (x : CFSLevelVertex G (n + 1)) : False := by
  classical
  have inv := charSeqInvariant G (n + 1) (by omega)
  obtain ⟨C, D', u, w, hC, hC_eq, hD', hnm3_D', hD'ne, hu, hw, hu_in_D', hw_not_D',
    huw_not_adj⟩ := exists_unique_outside_pair_of_card_ge_four G n hn4 hn x
  have hu_not_C : u ∉ C := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
  have hw_C : w ∈ C := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
  have hw_not_nm3 : w ∉ charSeqElem G (n + 1) (by omega) x (n - 3) :=
    (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
  have hmaxC := G.maximal_isClique_of_mem_maximalCliquesFinset hC
  have hmaxD' := G.maximal_isClique_of_mem_maximalCliquesFinset hD'
  have hD'_eq_diff : D' = Finset.univ \ {w} := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · intro hvD' hvw; exact hw_not_D' (hvw ▸ hvD')
    · intro hvw
      by_cases hvC : v ∈ C
      · by_cases hv3 : v ∈ charSeqElem G (n + 1) (by omega) x (n - 3)
        · exact hnm3_D' hv3
        · exfalso
          have hv_sdiff : v ∈ C \ charSeqElem G (n + 1) (by omega) x (n - 3) :=
            Finset.mem_sdiff.mpr ⟨hvC, hv3⟩
          rw [hw, Finset.mem_singleton] at hv_sdiff
          exact hvw hv_sdiff
      · have hv_sdiff : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
        rw [hu, Finset.mem_singleton] at hv_sdiff
        exact hv_sdiff ▸ hu_in_D'
  have hK_all : G.maximalCliquesFinset = {C, D'} := by
    ext E
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hE
      have hEmax := G.maximal_isClique_of_mem_maximalCliquesFinset hE
      by_cases huE : u ∈ E
      · right
        have hwE : w ∉ E := fun hwE ↦ huw_not_adj (hEmax.1 huE hwE (by
          intro heq; exact hu_not_C (heq ▸ hw_C)))
        have hED' : (E : Set V) ⊆ (D' : Set V) := fun v hv ↦ by
          rw [Finset.mem_coe, hD'_eq_diff, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨Finset.mem_univ v, fun hvw ↦ hwE (hvw ▸ hv)⟩
        exact Finset.Subset.antisymm (Finset.coe_subset.mp hED')
          (Finset.coe_subset.mp (hEmax.2 hmaxD'.1 hED'))
      · left
        have hEC : (E : Set V) ⊆ (C : Set V) := fun v hv ↦ by
          by_contra hvC
          have hv_sdiff : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
          rw [hu, Finset.mem_singleton] at hv_sdiff
          exact huE (hv_sdiff ▸ hv)
        exact Finset.Subset.antisymm (Finset.coe_subset.mp hEC)
          (Finset.coe_subset.mp (hEmax.2 hmaxC.1 hEC))
    · rintro (rfl | rfl) <;> assumption
  have hO1_O' := inv.first_mem_O' x
  rw [mem_cliqueIntersections_iff] at hO1_O'
  obtain ⟨S, hSsub, hS2, hO1_eq⟩ := hO1_O'
  rw [hK_all] at hSsub
  have hS_eq : S = {C, D'} :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_pair hD'ne.symm]; exact hS2)
  have hsub32 : charSeqElem G (n + 1) (by omega) x (n - 3) ⊆ C := by
    rw [← hC_eq]
    exact (inv.strictMono x
      (by simp; omega : (⟨n - 3, by omega⟩ : Fin n) < ⟨n - 2, by omega⟩)).subset
  have hCD_eq : C ∩ D' = charSeqElem G (n + 1) (by omega) x (n - 3) := by
    ext v
    simp only [Finset.mem_inter, hD'_eq_diff, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨hvC, hvw⟩
      by_contra hv3
      have hv_sdiff : v ∈ C \ charSeqElem G (n + 1) (by omega) x (n - 3) :=
        Finset.mem_sdiff.mpr ⟨hvC, hv3⟩
      rw [hw, Finset.mem_singleton] at hv_sdiff
      exact hvw hv_sdiff
    · intro hv3
      exact ⟨hsub32 hv3, fun hvw ↦ hw_not_nm3 (hvw ▸ hv3)⟩
  have hO1_eq_nm3 : charSeqElem G (n + 1) (by omega) x 0 =
      charSeqElem G (n + 1) (by omega) x (n - 3) := by
    rw [hO1_eq, hS_eq, cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_singleton]
    exact hCD_eq
  exact (inv.strictMono x (by simp; omega : (⟨0, by omega⟩ : Fin n) < ⟨n - 3, by omega⟩)).ne
    hO1_eq_nm3

/-- **Empty-level termination**: if `1 ≤ Fintype.card V = n`, then
level `n + 1` (and every level `k ≥ n + 1`) of `CFS(G)` is empty. -/
theorem isEmpty_cfsLevelVertex_of_card_le (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V)
    {k : ℕ} (hk : Fintype.card V + 1 ≤ k) :
    IsEmpty (CFSLevelVertex G k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : Fintype.card V + 1 = k + 1
    · rw [← heq]
      refine ⟨fun x ↦ ?_⟩
      by_cases hn1 : Fintype.card V = 1
      · exact false_of_cfsLevelVertex_two_card_one G hn1
          (cast (congrArg (CFSLevelVertex G) (by omega)) x)
      · by_cases hn2 : Fintype.card V = 2
        · exact false_of_cfsLevelVertex_three_card_two G hn2
            (cast (congrArg (CFSLevelVertex G) (by omega)) x)
        · by_cases hn3 : Fintype.card V = 3
          · exact false_of_cfsLevelVertex_four_card_three G hn3
              (cast (congrArg (CFSLevelVertex G) (by omega)) x)
          · exact false_of_cfsLevelVertex_succ_of_card_ge_four G (Fintype.card V)
              (by omega) rfl x
    · have ihk := ih (by omega)
      refine ⟨fun x ↦ ?_⟩
      rcases k with _ | _ | r
      · omega
      · omega
      · have h2 : 2 ≤ (cfsLevelNeighbors G (r + 3) (r + 2) (by omega) x).card :=
          two_le_card_cfsLevelNeighbors_pred G (r + 1) x
        obtain ⟨y, _⟩ := Finset.card_pos.mp
          (by omega : 0 < (cfsLevelNeighbors G (r + 3) (r + 2) (by omega) x).card)
        exact ihk.false y

/-- When `V` is empty (`Fintype.card V = 0`), level `2` (and every higher level) of `CFS(G)` is
empty, while level `1` contains `{∅}`. -/
theorem isEmpty_cfsLevelVertex_two_of_isEmpty (G : SimpleGraph V) (hV : IsEmpty V) :
    IsEmpty (CFSLevelVertex G 2) := by
  refine ⟨fun x ↦ ?_⟩
  have h2 := two_le_card_cfsLevelNeighbors_two_zero G x
  have h0 : (cfsLevelNeighbors G 2 0 (by omega) x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v
    exact hV.elim v
  omega

/-- Effectiveness at step `n` of `CFS(G)` fails iff `CFSLevelVertex G (n + 2)` is empty. -/
theorem isEmpty_cfsLevelVertex_iff_not_isEffective (G : SimpleGraph V) (n : ℕ) :
    ¬MultipartiteGraph.IsEffective (cleanFactorStepCand G n) ↔
      IsEmpty (CFSLevelVertex G (n + 2)) := by
  rw [MultipartiteGraph.isEffective_iff, Finset.not_nonempty_iff_eq_empty]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    have hx := MultipartiteGraph.maximalElements_subset _ x.2
    exact (Finset.eq_empty_iff_forall_notMem.mp h x.1) hx
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro X hX
    obtain ⟨Y, hY, _⟩ := MultipartiteGraph.exists_mem_maximalElements_superset hX
    exact h.false ⟨Y, hY⟩

/-- **Clean factor series termination**: for every finite simple graph `G`,
the clean factor series `CFS(G)` terminates (`IsFiniteCleanFactorSeries G`). -/
theorem cleanFactorSeries_terminates (G : SimpleGraph V) :
    IsFiniteCleanFactorSeries G := by
  by_cases hV : Nonempty V
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have hempty := isEmpty_cfsLevelVertex_of_card_le G hn (show Fintype.card V + 1 ≤
      (Fintype.card V - 1) + 2 from by omega)
    exact ⟨Fintype.card V - 1, (isEmpty_cfsLevelVertex_iff_not_isEffective G _).mpr hempty⟩
  · rw [not_nonempty_iff] at hV
    exact ⟨0, (isEmpty_cfsLevelVertex_iff_not_isEffective G 0).mpr
      (isEmpty_cfsLevelVertex_two_of_isEmpty G hV)⟩

/-- The stopping rank `cfsStopRank G` of the clean factor series `CFS(G)`: the least stage index
`n : ℕ` at which `cleanFactorStepCand G n` is not effective. -/
noncomputable def cfsStopRank (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find (cleanFactorSeries_terminates G)

/-- At the stopping rank `cfsStopRank G`, the clean factor step candidate family is not
effective. -/
theorem not_isEffective_cfsStopRank (G : SimpleGraph V) :
    ¬MultipartiteGraph.IsEffective (cleanFactorStepCand G (cfsStopRank G)) := by
  classical exact Nat.find_spec (cleanFactorSeries_terminates G)

/-- Every stage strictly preceding `cfsStopRank G` has an effective clean factor step. -/
theorem isEffective_of_lt_cfsStopRank (G : SimpleGraph V) {n : ℕ} (hn : n < cfsStopRank G) :
    MultipartiteGraph.IsEffective (cleanFactorStepCand G n) := by
  classical exact not_not.mp (Nat.find_min (cleanFactorSeries_terminates G) hn)

/-- The clean factor series `CFS(G)` stops at stage rank at most `Fintype.card V - 1` (so its
terminal multipartite graph has at most `Fintype.card V + 1` levels when `V` is nonempty, and `2`
levels when `V` is empty). -/
theorem cfsStopRank_le_card_sub_one (G : SimpleGraph V) :
    cfsStopRank G ≤ Fintype.card V - 1 := by
  classical
  refine Nat.find_le ?_
  by_cases hV : Nonempty V
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have hempty := isEmpty_cfsLevelVertex_of_card_le G hn
      (show Fintype.card V + 1 ≤ (Fintype.card V - 1) + 2 from by omega)
    exact (isEmpty_cfsLevelVertex_iff_not_isEffective G _).mpr hempty
  · rw [not_nonempty_iff] at hV
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [hcard]
    exact (isEmpty_cfsLevelVertex_iff_not_isEffective G 0).mpr
      (isEmpty_cfsLevelVertex_two_of_isEmpty G hV)

/-- When `V` is empty, `CFS(G)` stops at rank `0`, so the terminal multipartite graph is `B(G)`. -/
theorem cfsStopRank_eq_zero_of_isEmpty (G : SimpleGraph V) (hV : IsEmpty V) :
    cfsStopRank G = 0 := by
  have hle := cfsStopRank_le_card_sub_one G
  have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
  omega

/-- Level `cfsStopRank G + 2` of `CFS(G)` is empty. -/
theorem isEmpty_cfsLevelVertex_cfsStopRank_add_two (G : SimpleGraph V) :
    IsEmpty (CFSLevelVertex G (cfsStopRank G + 2)) :=
  (isEmpty_cfsLevelVertex_iff_not_isEffective G (cfsStopRank G)).mp
    (not_isEffective_cfsStopRank G)

/-- The **terminal clean factor graph** `M(G)`: the multipartite graph
`cleanFactorSeries G (cfsStopRank G)` obtained when the clean factor series `CFS(G)` stops. -/
noncomputable def terminalCleanFactorGraph (G : SimpleGraph V) :
    MultipartiteGraph (cfsStopRank G + 2) (cleanFactorSeriesVertex G (cfsStopRank G)) :=
  cleanFactorSeries G (cfsStopRank G)

end Termination

end Papers.arxiv_2103_04447
