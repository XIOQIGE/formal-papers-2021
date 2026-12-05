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

public import Papers.arxiv_2103_04447.Termination

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Linear Size Bound for `CFS(G)` Under Bounded Clique Degree and Clique Size (`\label{th:size}`)

This module formalizes the linear size bound (`\label{th:size}`) of Latapy, Phan, Crespelle, and
Nguyen, *Termination of Multipartite Graph Series Arising from Complex Network Modelling*
(`arXiv:2103.04447v1`):

For a nonempty finite simple graph `G` on `n = Fintype.card V` vertices, if every vertex belongs to
at most `k` maximal cliques (`∀ v, G.cliqueDegree v ≤ k`) and every maximal clique
contains at most `c` vertices (`∀ C ∈ G.maximalCliquesFinset, C.card ≤ c`), then the total number
of vertices in the terminal clean factor graph `M = CFS(G)` satisfies
`cfsTotalVertexCard G ≤ 4 * min (k * 2^c * c!) (2^k * k!) * n`, and equivalently for every stage
`N`, `Fintype.card (cleanFactorSeriesVertex G N) ≤ 4 * min (k * 2^c * c!) (2^k * k!) * n`.

## Main declarations

- `cfsNormalChains`, `cfsTotalVertexCard`
- `card_cfsNormalChains_le_cliqueSizeBound`,
  `card_cfsNormalChains_le_cliqueDegreeBound`
- `card_cfsTotalVertexCard_le`, `card_cleanFactorSeriesVertex_le`,
  `card_terminalCleanFactorGraph_le`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4, `\label{th:size}`,
`arXiv:2103.04447v1`).

## Formalization notes

None. (Graphs in complex network modelling are assumed nonempty finite, matching `[Nonempty V]`.)
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section SizeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma strictMono_fin_eq_of_image_eq {α : Type*} [PartialOrder α] [DecidableEq α]
    {r : ℕ} {f g : Fin r → α} (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  classical
  have hcount : ∀ {h : Fin r → α}, StrictMono h → ∀ i : Fin r,
      ((Finset.univ.image h).filter fun y ↦ y < h i).card = i.val := by
    intro h hh i
    have hsub_eq : (Finset.univ.image h).filter (fun y ↦ y < h i) =
        (Finset.univ.filter fun j : Fin r ↦ j < i).image h := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        refine ⟨j, ?_, rfl⟩
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact hji
        · exact absurd hj (lt_irrefl _)
        · exact absurd (lt_trans hj (hh hij)) (lt_irrefl _)
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, hh hj⟩
    rw [hsub_eq, Finset.card_image_of_injective _ hh.injective]
    have hfin : (Finset.univ.filter fun j : Fin r ↦ j < i) =
        (Finset.range i.val).attach.map
          ⟨fun j ↦ ⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) i.isLt⟩,
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj
        exact ⟨j.val, Fin.lt_def.mp hj, Fin.ext rfl⟩
      · rintro ⟨k, hk, hjk⟩
        have hval : k = j.val := congrArg Fin.val hjk
        exact Fin.lt_def.mpr (hval ▸ hk)
    rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
  funext i
  have hgi_mem : g i ∈ Finset.univ.image f := himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hgi_mem
  have hj_eq : j.val = i.val := by
    have h1 := hcount hf j
    have h2 := hcount hg i
    rw [hj, himg] at h1
    rw [← h1, h2]
  have hji : j = i := Fin.ext hj_eq
  rw [← hj, hji]

private lemma extend_fin_equiv_of_subset {α : Type*} [DecidableEq α]
    {M U : Finset α} (hMU : M ⊆ U) (eM : Fin M.card ≃ M) :
    ∃ e : Fin U.card ≃ U, ∀ j : ℕ, j < M.card →
      (Finset.univ.filter fun i : Fin U.card ↦ i.val ≤ j).image (fun i ↦ (e i).1) =
        (Finset.univ.filter fun i : Fin M.card ↦ i.val ≤ j).image fun i ↦ (eM i).1 := by
  classical
  let R := U \ M
  have hMR_disj : Disjoint M R := disjoint_sdiff_self_right
  have hMR_union : M ∪ R = U := Finset.union_sdiff_of_subset hMU
  have hcard_add : M.card + R.card = U.card := by
    rw [← Finset.card_union_of_disjoint hMR_disj, hMR_union]
  have heR : Fin R.card ≃ R :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe R))).symm.trans (Fintype.equivFin R).symm
  let e : Fin U.card ≃ U :=
    { toFun := fun i ↦
        if h : i.val < M.card then
          ⟨(eM ⟨i.val, h⟩).1, hMU (eM ⟨i.val, h⟩).2⟩
        else
          ⟨(heR ⟨i.val - M.card, by have := i.isLt; omega⟩).1,
            Finset.sdiff_subset (heR ⟨i.val - M.card, by have := i.isLt; omega⟩).2⟩
      invFun := fun u ↦
        if hu : u.1 ∈ M then
          ⟨(eM.symm ⟨u.1, hu⟩).val, lt_of_lt_of_le (eM.symm ⟨u.1, hu⟩).isLt
            (Finset.card_le_card hMU)⟩
        else
          have huR : u.1 ∈ R := Finset.mem_sdiff.mpr ⟨u.2, hu⟩
          ⟨M.card + (heR.symm ⟨u.1, huR⟩).val, by
            have := (heR.symm ⟨u.1, huR⟩).isLt
            omega⟩
      left_inv := fun i ↦ by
        dsimp only
        split_ifs with h1 h2 h3
        · apply Fin.ext
          change (eM.symm (eM ⟨i.val, h1⟩)).val = i.val
          rw [Equiv.symm_apply_apply]
        · exact absurd (eM ⟨i.val, h1⟩).2 h2
        · exact absurd (Finset.mem_sdiff.mp (heR ⟨i.val - M.card, by
            have := i.isLt; omega⟩).2).2 (not_not.mpr h3)
        · apply Fin.ext
          change M.card + (heR.symm (heR ⟨i.val - M.card, _⟩)).val = i.val
          rw [Equiv.symm_apply_apply]
          dsimp only
          omega
      right_inv := fun u ↦ by
        dsimp only
        by_cases hu : u.1 ∈ M
        · rw [dite_eq_left_of_eq_true (eq_true hu)]
          have hlt : (eM.symm ⟨u.1, hu⟩).val < M.card := (eM.symm ⟨u.1, hu⟩).isLt
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          apply Subtype.ext
          change (eM ⟨(eM.symm ⟨u.1, hu⟩).val, hlt⟩).1 = u.1
          rw [Fin.eta, Equiv.apply_symm_apply]
        · rw [dite_eq_right_of_eq_false (eq_false hu)]
          have huR : u.1 ∈ R := Finset.mem_sdiff.mpr ⟨u.2, hu⟩
          have hge : ¬(M.card + (heR.symm ⟨u.1, huR⟩).val < M.card) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hge)]
          apply Subtype.ext
          change (heR ⟨M.card + (heR.symm ⟨u.1, huR⟩).val - M.card, _⟩).1 = u.1
          have heq : M.card + (heR.symm ⟨u.1, huR⟩).val - M.card =
              (heR.symm ⟨u.1, huR⟩).val := by omega
          simp only [heq, Fin.eta, Equiv.apply_symm_apply] }
  refine ⟨e, fun j hj ↦ ?_⟩
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiM : i.val < M.card := lt_of_le_of_lt hi hj
    refine ⟨⟨i.val, hiM⟩, hi, ?_⟩
    simp [e, hiM]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt (Finset.card_le_card hMU)⟩, hi, ?_⟩
    simp [e, i.isLt]

/-- Given a finite set `U` and a finset chain `S` of nonempty subsets of `U`, there exists a
bijection `e : Fin U.card ≃ U` together with a nonempty `K : Finset (Fin U.card)` whose initial
segments recover `S`. -/
private lemma exists_perm_subset_of_chain {α : Type*} [DecidableEq α]
    {U : Finset α} (S : Finset (Finset α)) (hSne : S.Nonempty)
    (hS : ∀ A ∈ S, A ⊆ U ∧ A.Nonempty)
    (htot : ∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B) :
    ∃ (e : Fin U.card ≃ U) (K : Finset (Fin U.card)),
      K.Nonempty ∧
      S = K.image fun j : Fin U.card ↦
        ((Finset.univ.filter fun i : Fin U.card ↦ i.val ≤ j.val).image fun i ↦ (e i).1) := by
  classical
  have hdisj : ∀ (m : ℕ) (U' : Finset α) (S' : Finset (Finset α)),
      S'.card = m → S'.Nonempty →
      (∀ A ∈ S', A ⊆ U' ∧ A.Nonempty) → (∀ A ∈ S', ∀ B ∈ S', A ⊂ B ∨ B ⊂ A ∨ A = B) →
      ∃ (e : Fin U'.card ≃ U') (K : Finset (Fin U'.card)),
        K.Nonempty ∧
        S' = K.image fun j : Fin U'.card ↦
          ((Finset.univ.filter fun i : Fin U'.card ↦ i.val ≤ j.val).image fun i ↦ (e i).1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U' S' hcard hS'ne hS'sub hS'tot
      obtain ⟨M, hM_in, hM_max⟩ : ∃ M ∈ S', ∀ A ∈ S', A ⊆ M := by
        obtain ⟨M, hM, hMmax⟩ := S'.exists_max_image Finset.card hS'ne
        refine ⟨M, hM, fun A hA ↦ ?_⟩
        rcases hS'tot A hA M hM with hlt | hgt | rfl
        · exact hlt.subset
        · exact absurd (Nat.lt_of_lt_of_le (Finset.card_lt_card hgt) (hMmax A hA)) (lt_irrefl _)
        · exact Finset.Subset.rfl
      have hMU := (hS'sub M hM_in).1
      have hMne := (hS'sub M hM_in).2
      let T := S'.erase M
      by_cases hT : T.Nonempty
      · have hT_card : T.card < m := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hM_in
        have hT_sub : ∀ A ∈ T, A ⊆ M ∧ A.Nonempty := fun A hA ↦
          ⟨hM_max A (Finset.mem_of_mem_erase hA), (hS'sub A (Finset.mem_of_mem_erase hA)).2⟩
        have hT_tot : ∀ A ∈ T, ∀ B ∈ T, A ⊂ B ∨ B ⊂ A ∨ A = B := fun A hA B hB ↦
          hS'tot A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)
        obtain ⟨eM, KT, hKTne, hT_eq⟩ := ih T.card hT_card M T rfl hT hT_sub hT_tot
        obtain ⟨e, he_seg⟩ := extend_fin_equiv_of_subset hMU eM
        let jM : Fin U'.card := ⟨M.card - 1, by
          have := hMne.card_pos
          have := Finset.card_le_card hMU
          omega⟩
        let K : Finset (Fin U'.card) :=
          insert jM (KT.image fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_card hMU)⟩)
        refine ⟨e, K, ⟨jM, Finset.mem_insert_self _ _⟩, ?_⟩
        have hM_seg : M = (Finset.univ.filter fun i : Fin U'.card ↦ i.val ≤ jM.val).image
            fun i ↦ (e i).1 := by
          rw [he_seg jM.val (by dsimp only [jM]; have := hMne.card_pos; omega)]
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hvM
            let iM := eM.symm ⟨v, hvM⟩
            exact ⟨iM, by dsimp only [jM]; have := iM.isLt; omega, by simp [iM]⟩
          · rintro ⟨i, _, rfl⟩
            exact (eM i).2
        ext A
        rw [← Finset.insert_erase hM_in, Finset.mem_insert, Finset.mem_image]
        simp only [K, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (rfl | hAT)
          · exact ⟨jM, Or.inl rfl, hM_seg.symm⟩
          · change A ∈ T at hAT
            rw [hT_eq, Finset.mem_image] at hAT
            obtain ⟨j, hjKT, hjA⟩ := hAT
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_card hMU)⟩,
              Or.inr ⟨j, hjKT, rfl⟩, ?_⟩
            rw [he_seg j.val j.isLt, hjA]
        · rintro ⟨k, rfl | ⟨j, hjKT, rfl⟩, rfl⟩
          · exact Or.inl hM_seg.symm
          · right
            change _ ∈ T
            rw [hT_eq, Finset.mem_image]
            exact ⟨j, hjKT, (he_seg j.val j.isLt).symm⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hSeq : S' = {M} := by
          rw [← Finset.insert_erase hM_in]
          change insert M T = {M}
          simp [hT]
        have heM : Fin M.card ≃ M :=
          (Equiv.cast (congrArg Fin (Fintype.card_coe M))).symm.trans (Fintype.equivFin M).symm
        obtain ⟨e, he_seg⟩ := extend_fin_equiv_of_subset hMU heM
        let jM : Fin U'.card := ⟨M.card - 1, by
          have := hMne.card_pos
          have := Finset.card_le_card hMU
          omega⟩
        refine ⟨e, {jM}, Finset.singleton_nonempty jM, ?_⟩
        rw [hSeq, Finset.image_singleton]
        congr 1
        rw [he_seg jM.val (by dsimp only [jM]; have := hMne.card_pos; omega)]
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hvM
          let iM := heM.symm ⟨v, hvM⟩
          exact ⟨iM, by dsimp only [jM]; have := iM.isLt; omega, by simp [iM]⟩
        · rintro ⟨i, _, rfl⟩
          exact (heM i).2
  exact hdisj S.card U S rfl hSne hS htot

private noncomputable def finsetChains {α : Type*} (U : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact (U.powerset.filter Finset.Nonempty).powerset.filter fun S ↦
    S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B

private lemma mem_finsetChains_iff {α : Type*} {U : Finset α} {S : Finset (Finset α)} :
    S ∈ finsetChains U ↔
      (∀ A ∈ S, A ⊆ U ∧ A.Nonempty) ∧
        S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B := by
  classical
  simp only [finsetChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]

/-- Number of nonempty chains of nonempty subsets inside a finite set `U` is at most
`(2 ^ U.card - 1) * U.card !`. -/
private lemma card_chains_in_finset_le {α : Type*} (U : Finset α) :
    (finsetChains U).card ≤ (2 ^ U.card - 1) * Nat.factorial U.card := by
  classical
  let Dom := (Finset.univ : Finset (Fin U.card ≃ U)) ×ˢ
    ((Finset.univ : Finset (Finset (Fin U.card))).filter Finset.Nonempty)
  let Φ : (Fin U.card ≃ U) × Finset (Fin U.card) → Finset (Finset α) := fun ⟨e, K⟩ ↦
    K.image fun j : Fin U.card ↦
      (Finset.univ.filter fun i : Fin U.card ↦ i.val ≤ j.val).image fun i ↦ (e i).1
  have hsub : finsetChains U ⊆ Dom.image Φ := by
    intro S hS
    obtain ⟨hS', hSne, hStot⟩ := mem_finsetChains_iff.mp hS
    obtain ⟨e, K, hKne, hSeq⟩ := exists_perm_subset_of_chain S hSne hS' hStot
    exact Finset.mem_image.mpr ⟨(e, K),
      Finset.mem_product.mpr ⟨Finset.mem_univ e, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKne⟩⟩,
      hSeq.symm⟩
  calc
    (finsetChains U).card ≤ (Dom.image Φ).card := Finset.card_le_card hsub
    _ ≤ Dom.card := Finset.card_image_le
    _ = Fintype.card (Fin U.card ≃ U) *
          ((Finset.univ : Finset (Finset (Fin U.card))).filter Finset.Nonempty).card := by
        rw [Finset.card_product, Finset.card_univ]
    _ = Nat.factorial U.card * (2 ^ U.card - 1) := by
        congr 1
        · have he : (Fin U.card ≃ U) ≃ Equiv.Perm (Fin U.card) :=
            Equiv.equivCongr (Equiv.refl (Fin U.card))
              ((Fintype.equivFin U).trans (Equiv.cast (congrArg Fin (Fintype.card_coe U))))
          rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
        · have hfull : (Finset.univ : Finset (Finset (Fin U.card))) =
              insert ∅ ((Finset.univ : Finset (Finset (Fin U.card))).filter Finset.Nonempty) := by
            ext K
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
            exact Finset.eq_empty_or_nonempty K
          have hnot : (∅ : Finset (Fin U.card)) ∉
              (Finset.univ : Finset (Finset (Fin U.card))).filter Finset.Nonempty := by
            simp
          have hcard := congrArg Finset.card hfull
          rw [Finset.card_insert_of_notMem hnot, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin] at hcard
          omega
    _ = (2 ^ U.card - 1) * Nat.factorial U.card := Nat.mul_comm _ _

/-- The finite set of all nonempty chains in `Ō' \ {∅}` (matching "normal sequences"). -/
noncomputable def cfsNormalChains (G : SimpleGraph V) : Finset (Finset (Finset V)) := by
  classical
  exact ((cliqueClosureFamily G).filter Finset.Nonempty).powerset.filter fun S ↦
    S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B

@[simp]
theorem mem_cfsNormalChains_iff (G : SimpleGraph V) {S : Finset (Finset V)} :
    S ∈ (cfsNormalChains G) ↔
      S.Nonempty ∧ (∀ A ∈ S, A ∈ (cliqueClosureFamily G) ∧ A.Nonempty) ∧
        (∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B) := by
  classical
  simp only [cfsNormalChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  tauto

/-- First normal-chain bound: if every vertex is in at most `k` maximal cliques and every maximal
clique has cardinality at most `c` (on `[Nonempty V]`), then
`|cfsNormalChains G| ≤ k * (2^c - 1) * c! * Fintype.card V`. -/
theorem card_cfsNormalChains_le_cliqueSizeBound (G : SimpleGraph V) [Nonempty V] {k c : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) :
    (cfsNormalChains G).card ≤ k * (2 ^ c - 1) * Nat.factorial c * Fintype.card V := by
  classical
  have hsub : (cfsNormalChains G) ⊆ G.maximalCliquesFinset.biUnion finsetChains := by
    intro S hS
    rw [mem_cfsNormalChains_iff] at hS
    obtain ⟨hSne, hScl, hStot⟩ := hS
    obtain ⟨M, hM_in, hM_max⟩ : ∃ M ∈ S, ∀ A ∈ S, A ⊆ M := by
      obtain ⟨M, hM, hMmax⟩ := S.exists_max_image Finset.card hSne
      refine ⟨M, hM, fun A hA ↦ ?_⟩
      rcases hStot A hA M hM with hlt | hgt | rfl
      · exact hlt.subset
      · exact absurd (Nat.lt_of_lt_of_le (Finset.card_lt_card hgt) (hMmax A hA)) (lt_irrefl _)
      · exact Finset.Subset.rfl
    obtain ⟨C, hC⟩ := (containingCliques_nonempty_of_mem_cliqueClosureFamily G) (hScl M hM_in).1
    rw [mem_containingCliques_iff] at hC
    refine Finset.mem_biUnion.mpr ⟨C, hC.1, mem_finsetChains_iff.mpr ?_⟩
    exact ⟨fun A hA ↦ ⟨(hM_max A hA).trans hC.2, (hScl A hA).2⟩, hSne, hStot⟩
  have hbound : ∀ C ∈ G.maximalCliquesFinset,
      (finsetChains C).card ≤ (2 ^ c - 1) * Nat.factorial c := by
    intro C hC
    have hCc : C.card ≤ c := hc C hC
    have h1 : (finsetChains C).card ≤ (2 ^ C.card - 1) * Nat.factorial C.card :=
      card_chains_in_finset_le C
    have h2 : 2 ^ C.card - 1 ≤ 2 ^ c - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hCc) 1
    have h3 : Nat.factorial C.card ≤ Nat.factorial c := Nat.factorial_le hCc
    exact h1.trans (Nat.mul_le_mul h2 h3)
  calc
    (cfsNormalChains G).card
        ≤ (G.maximalCliquesFinset.biUnion finsetChains).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ G.maximalCliquesFinset, (finsetChains C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ G.maximalCliquesFinset, (2 ^ c - 1) * Nat.factorial c :=
        Finset.sum_le_sum hbound
    _ = G.maximalCliquesFinset.card * ((2 ^ c - 1) * Nat.factorial c) := by simp
    _ ≤ (k * Fintype.card V) * ((2 ^ c - 1) * Nat.factorial c) :=
        Nat.mul_le_mul_right _ ((card_maximalCliquesFinset_le_of_cliqueDegree_le G) hk)
    _ = k * (2 ^ c - 1) * Nat.factorial c * Fintype.card V := by ring

/-- Second normal-chain bound: if every vertex belongs to at most `k` maximal cliques, then
`|cfsNormalChains G| ≤ (2^k - 1) * k! * Fintype.card V`. -/
theorem card_cfsNormalChains_le_cliqueDegreeBound (G : SimpleGraph V) {k : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k) :
    (cfsNormalChains G).card ≤ (2 ^ k - 1) * Nat.factorial k * Fintype.card V := by
  classical
  let minElems : Finset (Finset V) :=
    ((cliqueClosureFamily G).filter Finset.Nonempty).filter fun M ↦
      ∀ X ∈ (cliqueClosureFamily G), X.Nonempty → X ⊆ M → X = M
  have hmin_disj : (minElems : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hA hB
    exact (disjoint_of_minimal_mem_cliqueClosureFamily G) hA.1.1 hA.2 hB.1.1 hB.2 hAB
  have hmin_card : minElems.card ≤ Fintype.card V := by
    calc
      minElems.card
          = ∑ _M ∈ minElems, 1 := by simp
      _ ≤ ∑ M ∈ minElems, M.card := by
          refine Finset.sum_le_sum fun M hM ↦ ?_
          rw [Finset.mem_filter, Finset.mem_filter] at hM
          exact hM.1.2.card_pos
      _ = (minElems.biUnion id).card := (Finset.card_biUnion hmin_disj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  let cliqueChainsOf : Finset V → Finset (Finset (Finset V)) := fun M ↦
    (finsetChains ((containingCliques G) M)).image (Finset.image cliqueSetOfCliques)
  have hsub : (cfsNormalChains G) ⊆ minElems.biUnion cliqueChainsOf := by
    intro S hS
    rw [mem_cfsNormalChains_iff] at hS
    obtain ⟨hSne, hScl, hStot⟩ := hS
    obtain ⟨A_min, hA_min_in, hA_min_le⟩ : ∃ A ∈ S, ∀ B ∈ S, A ⊆ B := by
      obtain ⟨A, hA, hAmin⟩ := S.exists_min_image Finset.card hSne
      refine ⟨A, hA, fun B hB ↦ ?_⟩
      rcases hStot A hA B hB with hlt | hgt | rfl
      · exact hlt.subset
      · exact absurd (Nat.lt_of_lt_of_le (Finset.card_lt_card hgt) (hAmin B hB)) (lt_irrefl _)
      · exact Finset.Subset.rfl
    obtain ⟨M, hM_cl, hM_ne, hM_sub, hM_min⟩ :=
      (exists_minimal_subset_cliqueClosureFamily G) (hScl A_min hA_min_in).1
        (hScl A_min hA_min_in).2
    have hM_mem : M ∈ minElems :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM_cl, hM_ne⟩, hM_min⟩
    refine Finset.mem_biUnion.mpr ⟨M, hM_mem, ?_⟩
    dsimp only [cliqueChainsOf]
    refine Finset.mem_image.mpr ⟨S.image (containingCliques G), mem_finsetChains_iff.mpr ?_, ?_⟩
    · refine ⟨?_, hSne.image (containingCliques G), ?_⟩
      · intro Y hY
        obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hY
        exact ⟨(containingCliques_anti G) (hM_sub.trans (hA_min_le B hBS)),
          (containingCliques_nonempty_of_mem_cliqueClosureFamily G) (hScl B hBS).1⟩
      · intro X hX Y hY
        obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hY
        rcases hStot A hAS B hBS with hAB | hBA | rfl
        · right; left
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(containingCliques_anti G) hAB.subset, fun heq ↦ hAB.ne ?_⟩
          exact ((containingCliques_injOn_cliqueClosureFamily G)
            (hScl B hBS).1 (hScl A hAS).1 heq).symm
        · left
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(containingCliques_anti G) hBA.subset, fun heq ↦ hBA.ne ?_⟩
          exact ((containingCliques_injOn_cliqueClosureFamily G)
            (hScl A hAS).1 (hScl B hBS).1 heq).symm
        · right; right; rfl
    · ext B
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨Y, ⟨A, hAS, rfl⟩, rfl⟩
        rwa [(cliqueSetOfCliques_containingCliques G) (hScl A hAS).1]
      · intro hBS
        exact ⟨(containingCliques G) B, ⟨B, hBS, rfl⟩,
          (cliqueSetOfCliques_containingCliques G) (hScl B hBS).1⟩
  have hbound : ∀ M ∈ minElems, (cliqueChainsOf M).card ≤ (2 ^ k - 1) * Nat.factorial k := by
    intro M hM
    rw [Finset.mem_filter, Finset.mem_filter] at hM
    obtain ⟨v, hvM⟩ := hM.1.2
    have hK_le : ((containingCliques G) M).card ≤ k := by
      have hsubK : (containingCliques G) M ⊆ (containingCliques G) {v} :=
        (containingCliques_anti G) (Finset.singleton_subset_iff.mpr hvM)
      exact ((Finset.card_le_card hsubK).trans_eq
        (card_containingCliques_singleton_eq_cliqueDegree G v)).trans (hk v)
    have h1 : (cliqueChainsOf M).card ≤ (2 ^ ((containingCliques G) M).card - 1) *
        Nat.factorial ((containingCliques G) M).card := by
      dsimp only [cliqueChainsOf]
      exact Finset.card_image_le.trans (card_chains_in_finset_le ((containingCliques G) M))
    have h2 : 2 ^ ((containingCliques G) M).card - 1 ≤ 2 ^ k - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hK_le) 1
    have h3 : Nat.factorial ((containingCliques G) M).card ≤ Nat.factorial k :=
      Nat.factorial_le hK_le
    exact h1.trans (Nat.mul_le_mul h2 h3)
  calc
    (cfsNormalChains G).card
        ≤ (minElems.biUnion cliqueChainsOf).card := Finset.card_le_card hsub
    _ ≤ ∑ M ∈ minElems, (cliqueChainsOf M).card := Finset.card_biUnion_le
    _ ≤ ∑ _M ∈ minElems, (2 ^ k - 1) * Nat.factorial k := Finset.sum_le_sum hbound
    _ = minElems.card * ((2 ^ k - 1) * Nat.factorial k) := by simp
    _ ≤ Fintype.card V * ((2 ^ k - 1) * Nat.factorial k) := Nat.mul_le_mul_right _ hmin_card
    _ = (2 ^ k - 1) * Nat.factorial k * Fintype.card V := by ring

/-- Total number of vertices across all nonempty levels of `CFS(G)` (`m < Fintype.card V + 1`
when `V` is nonempty). -/
noncomputable def cfsTotalVertexCard (G : SimpleGraph V) : ℕ :=
  ∑ m ∈ Finset.range (Fintype.card V + 1), Fintype.card (CFSLevelVertex G m)

private lemma charSeq_filter_mem_cfsNormalChains (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (x : CFSLevelVertex G m) :
    ((Finset.univ : Finset (Fin (m - 1))).image (charSeq G m hm x) |>.filter
      fun A ↦ A.Nonempty ∧ A ≠ Finset.univ) ∈ (cfsNormalChains G) := by
  classical
  have h2max : 2 ≤ G.maximalCliquesFinset.card :=
    two_le_card_maximalCliques_of_cfsLevelVertex G hm x
  have huniv_not_cl : Finset.univ ∉ (cliqueClosureFamily G) := by
    intro hu
    have hne := (containingCliques_nonempty_of_mem_cliqueClosureFamily G) hu
    rw [containingCliques_univ_eq_empty_of_two_le_card G h2max] at hne
    exact Finset.not_nonempty_empty hne
  rw [mem_cfsNormalChains_iff]
  let img := (Finset.univ : Finset (Fin (m - 1))).image (charSeq G m hm x)
  let S := img.filter fun A ↦ A.Nonempty ∧ A ≠ Finset.univ
  have hS_elem : ∀ A ∈ S, A ∈ (cliqueClosureFamily G) ∧ A.Nonempty := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_image] at hA
    obtain ⟨⟨i, _, rfl⟩, hAne, hAnu⟩ := hA
    refine ⟨?_, hAne⟩
    by_cases hi0 : i.val = 0
    · change charSeqElem G m hm x i.val ∈ (cliqueClosureFamily G)
      rw [hi0]
      exact (cliqueIntersections_subset_cliqueClosureFamily G)
        (charSeqElem_last_mem_cliqueClosureFamily_or_univ G hm x).1
    · by_cases hitop : i.val = m - 2
      · change charSeqElem G m hm x i.val ∈ (cliqueClosureFamily G)
        rw [hitop]
        rcases (charSeqElem_last_mem_cliqueClosureFamily_or_univ G hm x).2.1 with hcl | hu
        · exact hcl
        · exfalso
          apply hAnu
          change charSeqElem G m hm x i.val = Finset.univ
          rw [hitop, hu]
      · have hi_lt : i.val < m - 2 := by
          have := i.isLt
          omega
        by_cases hm3eq : m = 3
        · exfalso; omega
        · have hm4 : 4 ≤ m := by omega
          by_cases hipred : i.val = m - 3
          · change charSeqElem G m hm x i.val ∈ (cliqueClosureFamily G)
            rw [hipred]
            exact ((mem_nontrivialCliqueClosureFamily_iff G).mp
              (charSeqElem_pred_mem_nontrivialCliqueClosureFamily G hm4 x)).1
          · have hr1 : 1 ≤ i.val := by omega
            have hrk : i.val + 2 < m - 1 := by omega
            have hO := charSeqElem_mem_nontrivialCliqueIntersections_of_lt G hm x
              (Or.inr (Or.inr ⟨hm4, hr1, hrk⟩))
            exact (cliqueIntersections_subset_cliqueClosureFamily G)
              ((mem_nontrivialCliqueIntersections_iff G).mp hO).1
  have hSne : S.Nonempty := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · let A := charSeq G 2 hm x ⟨0, by omega⟩
      have hAO : A ∈ (nontrivialCliqueIntersections G) :=
        charSeqElem_mem_nontrivialCliqueIntersections_of_lt G hm x (Or.inl ⟨rfl, rfl⟩)
      have hAO' := (mem_nontrivialCliqueIntersections_iff G).mp hAO
      have hAcl : A ∈ (cliqueClosureFamily G) :=
        (cliqueIntersections_subset_cliqueClosureFamily G) hAO'.1
      have hAne : A.Nonempty := Finset.card_pos.mp (by have := hAO'.2; omega)
      have hAnu : A ≠ Finset.univ := fun heq ↦ huniv_not_cl (heq ▸ hAcl)
      exact ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hAne, hAnu⟩⟩
    · have hm_lt : 1 < m - 1 := by omega
      let A := charSeq G m hm x ⟨1, hm_lt⟩
      have hAO : A ∈ (nontrivialCliqueClosureFamily G) := by
        by_cases hm3eq : m = 3
        · subst hm3eq
          exact (nontrivialCliqueIntersections_subset_nontrivialCliqueClosureFamily G)
            (charSeqElem_mem_nontrivialCliqueIntersections_of_lt G hm x
              (Or.inr (Or.inl ⟨le_rfl, rfl⟩)))
        · by_cases hm4 : m = 4
          · subst hm4
            exact charSeqElem_pred_mem_nontrivialCliqueClosureFamily G (by omega) x
          · have hm5 : 5 ≤ m := by omega
            have hrk : (⟨1, hm_lt⟩ : Fin (m - 1)).val + 2 < m - 1 := by simp; omega
            exact (nontrivialCliqueIntersections_subset_nontrivialCliqueClosureFamily G)
              (charSeqElem_mem_nontrivialCliqueIntersections_of_lt G hm x
                (Or.inr (Or.inr ⟨by omega, by simp, hrk⟩)))
      have hAO' := (mem_nontrivialCliqueClosureFamily_iff G).mp hAO
      have hAne : A.Nonempty := Finset.card_pos.mp (by have := hAO'.2; omega)
      have hAnu : A ≠ Finset.univ := fun heq ↦ huniv_not_cl (heq ▸ hAO'.1)
      exact ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hAne, hAnu⟩⟩
  have hStot : ∀ A ∈ S, ∀ B ∈ S, A ⊂ B ∨ B ⊂ A ∨ A = B := by
    intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (charSeq_strictMono G hm x hij)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (charSeq_strictMono G hm x hji))
  exact ⟨hSne, hS_elem, hStot⟩

private lemma image_charSeq_recover (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (x : CFSLevelVertex G m) :
    (Finset.univ : Finset (Fin (m - 1))).image (charSeq G m hm x) =
      ((if decide (charSeqElem G m hm x 0 = ∅) then {∅} else ∅) ∪
        ((Finset.univ : Finset (Fin (m - 1))).image (charSeq G m hm x) |>.filter
          fun A ↦ A.Nonempty ∧ A ≠ Finset.univ)) ∪
        (if decide (charSeqElem G m hm x (m - 2) = Finset.univ) then {Finset.univ} else ∅) := by
  classical
  ext A
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hA0 : charSeq G m hm x i = ∅
    · left; left
      have hi0 : i.val = 0 := by
        by_contra hi0
        have hlt := charSeq_strictMono G hm x (Fin.mk_lt_mk.mpr (by omega) :
          (⟨0, by omega⟩ : Fin (m - 1)) < i)
        have hcard := Finset.card_lt_card hlt
        rw [show charSeq G m hm x i = ∅ from hA0, Finset.card_empty] at hcard
        omega
      have h0eq : charSeqElem G m hm x 0 = ∅ := by
        change charSeq G m hm x ⟨0, by omega⟩ = ∅
        rw [show (⟨0, by omega⟩ : Fin (m - 1)) = i from Fin.ext hi0.symm, hA0]
      simp [hA0, h0eq]
    · by_cases hAu : charSeq G m hm x i = Finset.univ
      · right
        have hitop : i.val = m - 2 := by
          by_contra hitop
          have hi_lt : i.val < m - 2 := by have := i.isLt; omega
          have hlt := charSeq_strictMono G hm x (Fin.mk_lt_mk.mpr hi_lt :
            i < ⟨m - 2, by omega⟩)
          have hnot := (Finset.ssubset_iff_subset_ne.mp hlt).2
          have hsub := Finset.subset_univ (charSeq G m hm x ⟨m - 2, by omega⟩)
          have hsub' : charSeq G m hm x i ⊆ charSeq G m hm x ⟨m - 2, by omega⟩ := hlt.subset
          rw [hAu] at hsub'
          exact hnot (hAu.trans (Finset.Subset.antisymm hsub hsub').symm)
        have hteq : charSeqElem G m hm x (m - 2) = Finset.univ := by
          change charSeq G m hm x ⟨m - 2, by omega⟩ = Finset.univ
          rw [show (⟨m - 2, by omega⟩ : Fin (m - 1)) = i from Fin.ext hitop.symm, hAu]
        simp [hAu, hteq]
      · left; right
        exact ⟨⟨i, rfl⟩, Finset.nonempty_iff_ne_empty.mpr hA0, hAu⟩
  · rintro ((h0 | ⟨himg, _⟩) | hu)
    · split_ifs at h0 with hb0
      · rw [Finset.mem_singleton] at h0
        rw [h0, ← of_decide_eq_true hb0]
        exact ⟨⟨0, by omega⟩, rfl⟩
      · exact absurd h0 (Finset.notMem_empty _)
    · exact himg
    · split_ifs at hu with hbu
      · rw [Finset.mem_singleton] at hu
        rw [hu, ← of_decide_eq_true hbu]
        exact ⟨⟨m - 2, by omega⟩, rfl⟩
      · exact absurd hu (Finset.notMem_empty _)

/-- Every higher-level vertex (`m ≥ 2`) in `CFS(G)` injects via
`(chain(x), O_0 = ∅, O_{m-2} = univ)` into `cfsNormalChains G × Bool × Bool`, bounding
`∑_{m=2}^{n} |V_m| ≤ 4 * |cfsNormalChains G|`. -/
theorem card_cfsHigherLevels_le_four_mul_cfsNormalChains (G : SimpleGraph V) :
    (∑ m ∈ (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·),
        Fintype.card (CFSLevelVertex G m)) ≤
      4 * (cfsNormalChains G).card := by
  classical
  let higherSigma :=
    ((Finset.range (Fintype.card V + 1)).filter (2 ≤ ·)).sigma fun m ↦
      (Finset.univ : Finset (CFSLevelVertex G m))
  let targetFinset := (cfsNormalChains G) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  let encode : Sigma (fun m : ℕ ↦ CFSLevelVertex G m) →
      Finset (Finset V) × Bool × Bool := fun ⟨m, x⟩ ↦
    if hm : 2 ≤ m then
      let img := (Finset.univ : Finset (Fin (m - 1))).image (charSeq G m hm x)
      (img.filter fun A ↦ A.Nonempty ∧ A ≠ Finset.univ,
        decide (charSeqElem G m hm x 0 = ∅),
        decide (charSeqElem G m hm x (m - 2) = Finset.univ))
    else (∅, false, false)
  have hencode_mem : ∀ p ∈ higherSigma, encode p ∈ targetFinset := by
    rintro ⟨m, x⟩ hp
    have hm : 2 ≤ m := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    dsimp only [encode]
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    exact Finset.mem_product.mpr ⟨charSeq_filter_mem_cfsNormalChains G hm x,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hencode_inj : Set.InjOn encode (higherSigma : Set _) := by
    rintro ⟨m₁, x₁⟩ h1 ⟨m₂, x₂⟩ h2 heq
    have hm1 : 2 ≤ m₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).2
    have hm2 : 2 ≤ m₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).1).2
    dsimp only [encode] at heq
    rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2)] at heq
    have hS : ((Finset.univ : Finset (Fin (m₁ - 1))).image (charSeq G m₁ hm1 x₁) |>.filter
          fun A ↦ A.Nonempty ∧ A ≠ Finset.univ) =
        ((Finset.univ : Finset (Fin (m₂ - 1))).image (charSeq G m₂ hm2 x₂) |>.filter
          fun A ↦ A.Nonempty ∧ A ≠ Finset.univ) := congrArg Prod.fst heq
    have hb0 : decide (charSeqElem G m₁ hm1 x₁ 0 = ∅) =
        decide (charSeqElem G m₂ hm2 x₂ 0 = ∅) := congrArg (fun z ↦ z.2.1) heq
    have hbu : decide (charSeqElem G m₁ hm1 x₁ (m₁ - 2) = Finset.univ) =
        decide (charSeqElem G m₂ hm2 x₂ (m₂ - 2) = Finset.univ) := congrArg (fun z ↦ z.2.2) heq
    have himg_eq : (Finset.univ : Finset (Fin (m₁ - 1))).image (charSeq G m₁ hm1 x₁) =
        (Finset.univ : Finset (Fin (m₂ - 1))).image (charSeq G m₂ hm2 x₂) := by
      rw [image_charSeq_recover G hm1 x₁, image_charSeq_recover G hm2 x₂, hS, hb0, hbu]
    have hlen : m₁ - 1 = m₂ - 1 := by
      have hc := congrArg Finset.card himg_eq
      rw [Finset.card_image_of_injective _ (charSeq_strictMono G hm1 x₁).injective,
        Finset.card_image_of_injective _ (charSeq_strictMono G hm2 x₂).injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
      exact hc
    have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    have hfun_eq : charSeq G m₁ hm1 x₁ = charSeq G m₁ hm1 x₂ :=
      strictMono_fin_eq_of_image_eq (charSeq_strictMono G hm1 x₁) (charSeq_strictMono G hm1 x₂)
        himg_eq
    exact congrArg (Sigma.mk m₁) (charSeq_injective G hm1 hfun_eq)
  calc
    (∑ m ∈ (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·),
        Fintype.card (CFSLevelVertex G m))
        = higherSigma.card := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.card_univ]
    _ ≤ targetFinset.card := Finset.card_le_card_of_injOn encode hencode_mem hencode_inj
    _ = 4 * (cfsNormalChains G).card := by
          dsimp only [targetFinset]
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool]
          ring

/-- **Linear size bound**: for any nonempty finite graph `G` on
`n = Fintype.card V` vertices, if every vertex lies in at most `k` maximal cliques and every
maximal clique has size at most `c`, then the total number of vertices in `CFS(G)` satisfies
`cfsTotalVertexCard G ≤ 4 * min (k * 2^c * c!) (2^k * k!) * n`. -/
theorem card_cfsTotalVertexCard_le (G : SimpleGraph V) [Nonempty V] {k c : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) :
    (cfsTotalVertexCard G) ≤
      4 * min (k * 2 ^ c * Nat.factorial c) (2 ^ k * Nat.factorial k) * Fintype.card V := by
  classical
  have hk_pos : 1 ≤ k := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨C, hC, hvC⟩ := (exists_mem_maximalCliquesFinset_of_mem G) v
    have hmem : C ∈ (containingCliques G) {v} :=
      (mem_containingCliques_iff G).mpr ⟨hC, Finset.singleton_subset_iff.mpr hvC⟩
    exact Nat.le_trans
      ((Finset.card_pos.mpr ⟨C, hmem⟩).trans_eq
        (card_containingCliques_singleton_eq_cliqueDegree G v))
      (hk v)
  have hc_pos : 1 ≤ c := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨C, hC, hvC⟩ := (exists_mem_maximalCliquesFinset_of_mem G) v
    exact Nat.le_trans (Finset.card_pos.mpr ⟨v, hvC⟩) (hc C hC)
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsplit : (cfsTotalVertexCard G) =
      Fintype.card (CFSLevelVertex G 0) + Fintype.card (CFSLevelVertex G 1) +
        ∑ m ∈ (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·),
          Fintype.card (CFSLevelVertex G m) := by
    unfold cfsTotalVertexCard
    have hr2 : 2 ≤ Fintype.card V + 1 := by omega
    have hsub0 : 0 ∈ Finset.range (Fintype.card V + 1) := Finset.mem_range.mpr (by omega)
    have hsub1 : 1 ∈ (Finset.range (Fintype.card V + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hsub0, ← Finset.add_sum_erase _ _ hsub1]
    have hfilt : ((Finset.range (Fintype.card V + 1)).erase 0).erase 1 =
        (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
      omega
    rw [hfilt, add_assoc]
  have h01 : Fintype.card (CFSLevelVertex G 0) + Fintype.card (CFSLevelVertex G 1) ≤
      Fintype.card V + k * Fintype.card V := by
    have h0 : Fintype.card (CFSLevelVertex G 0) = Fintype.card V := rfl
    have h1 : Fintype.card (CFSLevelVertex G 1) = G.maximalCliquesFinset.card :=
      Fintype.card_coe _
    rw [h0, h1]
    exact Nat.add_le_add_left ((card_maximalCliquesFinset_le_of_cliqueDegree_le G) hk) _
  have hhigher := (card_cfsHigherLevels_le_four_mul_cfsNormalChains G)
  have hbound1 : (cfsTotalVertexCard G) ≤
      4 * (k * 2 ^ c * Nat.factorial c) * Fintype.card V := by
    have hnorm := (card_cfsNormalChains_le_cliqueSizeBound G) hk hc
    have hc_fact : 1 ≤ Nat.factorial c := Nat.factorial_pos c
    have h2c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
    have h01_slack : Fintype.card V + k * Fintype.card V ≤
        4 * k * 1 * Nat.factorial c * Fintype.card V := by
      calc
        Fintype.card V + k * Fintype.card V
            ≤ k * Fintype.card V + k * Fintype.card V :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hk_pos) _
        _ = 2 * k * Fintype.card V := by ring
        _ ≤ 4 * k * 1 * Nat.factorial c * Fintype.card V := by
            have hle : 2 * k ≤ 4 * k * 1 * Nat.factorial c := by
              calc
                2 * k ≤ 4 * k := by omega
                _ = 4 * k * 1 := by ring
                _ ≤ 4 * k * 1 * Nat.factorial c := Nat.le_mul_of_pos_right _ hc_fact
            exact Nat.mul_le_mul_right _ hle
    calc
      (cfsTotalVertexCard G)
          = Fintype.card (CFSLevelVertex G 0) + Fintype.card (CFSLevelVertex G 1) +
              ∑ m ∈ (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·),
                Fintype.card (CFSLevelVertex G m) := hsplit
      _ ≤ (Fintype.card V + k * Fintype.card V) + 4 * (cfsNormalChains G).card :=
          Nat.add_le_add h01 hhigher
      _ ≤ 4 * k * 1 * Nat.factorial c * Fintype.card V +
            4 * (k * (2 ^ c - 1) * Nat.factorial c * Fintype.card V) :=
          Nat.add_le_add h01_slack (Nat.mul_le_mul_left 4 hnorm)
      _ = 4 * k * ((2 ^ c - 1) + 1) * Nat.factorial c * Fintype.card V := by ring
      _ = 4 * (k * 2 ^ c * Nat.factorial c) * Fintype.card V := by
          rw [Nat.sub_add_cancel h2c]; ring
  have hbound2 : (cfsTotalVertexCard G) ≤
      4 * (2 ^ k * Nat.factorial k) * Fintype.card V := by
    have hnorm := (card_cfsNormalChains_le_cliqueDegreeBound G) hk
    have hk_le_fact : k ≤ Nat.factorial k := Nat.self_le_factorial k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h01_slack : Fintype.card V + k * Fintype.card V ≤
        4 * Nat.factorial k * Fintype.card V := by
      calc
        Fintype.card V + k * Fintype.card V
            ≤ k * Fintype.card V + k * Fintype.card V :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hk_pos) _
        _ = 2 * k * Fintype.card V := by ring
        _ ≤ 4 * Nat.factorial k * Fintype.card V := by
            have hle : 2 * k ≤ 4 * Nat.factorial k := by omega
            exact Nat.mul_le_mul_right _ hle
    calc
      (cfsTotalVertexCard G)
          = Fintype.card (CFSLevelVertex G 0) + Fintype.card (CFSLevelVertex G 1) +
              ∑ m ∈ (Finset.range (Fintype.card V + 1)).filter (2 ≤ ·),
                Fintype.card (CFSLevelVertex G m) := hsplit
      _ ≤ (Fintype.card V + k * Fintype.card V) + 4 * (cfsNormalChains G).card :=
          Nat.add_le_add h01 hhigher
      _ ≤ 4 * Nat.factorial k * Fintype.card V +
            4 * ((2 ^ k - 1) * Nat.factorial k * Fintype.card V) :=
          Nat.add_le_add h01_slack (Nat.mul_le_mul_left 4 hnorm)
      _ = 4 * ((2 ^ k - 1) + 1) * Nat.factorial k * Fintype.card V := by ring
      _ = 4 * (2 ^ k * Nat.factorial k) * Fintype.card V := by
          rw [Nat.sub_add_cancel h2k]; ring
  rcases min_cases (k * 2 ^ c * Nat.factorial c) (2 ^ k * Nat.factorial k) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact hbound1
  · rw [hmin]; exact hbound2

/-- Total number of vertices at stage `n` of `CFS(G)` equals the sum of level cardinalities
`∑ i ∈ Finset.range (n + 2), Fintype.card (CFSLevelVertex G i)`. -/
theorem card_cleanFactorSeriesVertex_eq_sum (G : SimpleGraph V) (n : ℕ) :
    Fintype.card (cleanFactorSeriesVertex G n) =
      ∑ i ∈ Finset.range (n + 2), Fintype.card (CFSLevelVertex G i) := by
  classical
  let M := cleanFactorSeries G n
  have hsum := M.card_vertex_eq_sum_card_level
  rw [hsum]
  calc
    (∑ i : Fin (n + 2), (M.level i).card)
        = ∑ i ∈ Finset.range (n + 2),
            if h : i < n + 2 then (M.level ⟨i, h⟩).card else 0 := by
          rw [← Fin.sum_univ_eq_sum_range fun i ↦
            if h : i < n + 2 then (M.level ⟨i, h⟩).card else 0]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dite_eq_left_of_eq_true (eq_true i.isLt), Fin.eta]
    _ = ∑ i ∈ Finset.range (n + 2), Fintype.card (CFSLevelVertex G i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlt : i < n + 2 := Finset.mem_range.mp hi
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          have himg : M.level ⟨i, hlt⟩ =
              (Finset.univ : Finset (CFSLevelVertex G i)).image
                (cfsToStage G i n (by omega)) := by
            ext w
            rw [Finset.mem_image, mem_level_cfsToStage_iff G n (by omega)]
            simp
          rw [himg, Finset.card_image_of_injective _ (cfsToStage_injective G i n (by omega)),
            Finset.card_univ]

/-- **Linear size bound, stage-level form**: for every nonempty finite graph
`G` on `n` vertices and every stage `N` of `CFS(G)`, the total number of vertices in
`cleanFactorSeries G N` is at most `4 * min (k * 2^c * c!) (2^k * k!) * n`. -/
theorem card_cleanFactorSeriesVertex_le (G : SimpleGraph V) [Nonempty V] {k c : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) (N : ℕ) :
    Fintype.card (cleanFactorSeriesVertex G N) ≤
      4 * min (k * 2 ^ c * Nat.factorial c) (2 ^ k * Nat.factorial k) * Fintype.card V := by
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle_tot : Fintype.card (cleanFactorSeriesVertex G N) ≤ (cfsTotalVertexCard G) := by
    rw [card_cleanFactorSeriesVertex_eq_sum]
    unfold cfsTotalVertexCard
    have hsplit : ∑ i ∈ Finset.range (N + 2), Fintype.card (CFSLevelVertex G i) =
        (∑ i ∈ (Finset.range (N + 2)).filter (· < Fintype.card V + 1),
          Fintype.card (CFSLevelVertex G i)) +
        (∑ i ∈ (Finset.range (N + 2)).filter (Fintype.card V + 1 ≤ ·),
          Fintype.card (CFSLevelVertex G i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 2)) (· < Fintype.card V + 1)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    rw [hsplit]
    have hzero : (∑ i ∈ (Finset.range (N + 2)).filter (Fintype.card V + 1 ≤ ·),
        Fintype.card (CFSLevelVertex G i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le := (Finset.mem_filter.mp hi).2
      have hempty := isEmpty_cfsLevelVertex_of_card_le G hn_pos hi_le
      exact Fintype.card_eq_zero
    rw [hzero, add_zero]
    refine Finset.sum_le_sum_of_subset ?_
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact hle_tot.trans ((card_cfsTotalVertexCard_le G) hk hc)

/-- **Theorem 3** (`\label{th:size}`): for every nonempty finite graph `G` on `n = Fintype.card V`
vertices, if every vertex has maximal-clique degree at most `k` (`∀ v, G.cliqueDegree v ≤ k`)
and every maximal clique has cardinality at most `c`, then the terminal clean factor graph
`terminalCleanFactorGraph G` (`M = G_{cfsStopRank G + 1}`) has at most
`4 * min (k * 2^c * c!) (2^k * k!) * n` vertices. -/
theorem card_terminalCleanFactorGraph_le (G : SimpleGraph V) [Nonempty V] {k c : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) :
    Fintype.card (cleanFactorSeriesVertex G (cfsStopRank G)) ≤
      4 * min (k * 2 ^ c * Nat.factorial c) (2 ^ k * Nat.factorial k) * Fintype.card V :=
  card_cleanFactorSeriesVertex_le G hk hc (cfsStopRank G)

end SizeBound

end Papers.arxiv_2103_04447
