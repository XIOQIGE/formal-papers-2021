module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.CliqueIntersections

/-!
# Chain-Height Bounds, Chain Counting, and Clique-Degree Bounds

This module establishes the chain-height and chain-counting bounds on intersection closures,
minimal nonempty closure elements, clique-degree bounds, and concrete graph witnesses supporting
termination and size bounds for the clean-factor multipartite graph series.

## Main declarations

- `length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters`, `strictNonemptyChains`,
  `card_strictNonemptyChains_le`.
- `minimalNonemptyClosure`, `exists_subset_minimalNonemptyClosure`,
  `pairwiseDisjoint_minimalNonemptyClosure`, `card_minimalNonemptyClosure_le`.
- `card_containing_le_of_nonempty_of_cliqueDegree_le`, `card_containing_le_of_cliqueDegree_le`,
  `card_maximalCliquesFinset_le`.
- `nonSimpleCliqueInters_diamondGraph`, `nonSimpleCliqueInters_pathGraph_three`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Chain-height bound supporting Theorem 2 (lines 734–740):
    `length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters`.
  - Chain-counting and minimal-closure bounds supporting Theorem 3
    (lines 784–794): `strictNonemptyChains`, `card_strictNonemptyChains_le`,
    `minimalNonemptyClosure`, `exists_subset_minimalNonemptyClosure`,
    `pairwiseDisjoint_minimalNonemptyClosure`, `card_minimalNonemptyClosure_le`,
    `card_containing_le_of_cliqueDegree_le`, `card_maximalCliquesFinset_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

section ChainAndMinimalBounds

/-! ### Chain-height bound, strict chain counting, and minimal nonempty closures -/

/-- Any strictly increasing sequence of length `m` in `nonSimpleFamilyInters F` satisfies
`m + 1 ≤ Fintype.card V₀`. -/
theorem length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters {V₀ V₁ : Type*}
    [Fintype V₀] [Nonempty V₀] [Fintype V₁] {F : V₁ → Finset V₀} {m : ℕ}
    {S : Fin m → Finset V₀} (hS : StrictMono S)
    (hmem : ∀ i, S i ∈ nonSimpleFamilyInters F) :
    m + 1 ≤ Fintype.card V₀ := by
  cases m with
  | zero => exact Fintype.card_pos
  | succ k =>
    have hcard_mono : StrictMono fun i : Fin (k + 1) ↦ (S i).card :=
      fun _ _ hij ↦ Finset.card_lt_card (hS hij)
    have hstep : ∀ (j : ℕ) (hj : j < k + 1),
        (S ⟨0, Nat.zero_lt_succ k⟩).card + j ≤ (S ⟨j, hj⟩).card := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hlt := hcard_mono (show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)) < ⟨j + 1, hj⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        have hprev := ih (Nat.lt_of_succ_lt hj)
        exact Nat.le_trans (Nat.succ_le_succ hprev) hlt
    have h0 : 2 ≤ (S ⟨0, Nat.zero_lt_succ k⟩).card :=
      (mem_nonSimpleFamilyInters_iff.mp (hmem ⟨0, Nat.zero_lt_succ k⟩)).2.1
    have htop : (S ⟨k, Nat.lt_succ_self k⟩).card ≤ Fintype.card V₀ := Finset.card_le_univ _
    have hk := hstep k (Nat.lt_succ_self k)
    omega

/-- The finset of all strictly increasing chains (`List.IsChain (· ⊂ ·)`) of nonempty subsets of
`U`. -/
noncomputable def strictNonemptyChains {α : Type*} (U : Finset α) : Finset (List (Finset α)) := by
  classical
  let S : Finset (Finset α) := U.powerset.filter Finset.Nonempty
  exact ((Finset.range (U.card + 1)).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ S).image List.ofFn).filter
      fun L ↦ L.IsChain (· ⊂ ·) ∧ ∀ A ∈ L, A.Nonempty ∧ A ⊆ U

private lemma length_le_of_isChain_ssubset {α : Type*} {U : Finset α} {L : List (Finset α)}
    (hchain : L.IsChain (· ⊂ ·)) (hmem : ∀ A ∈ L, A.Nonempty ∧ A ⊆ U) :
    L.length ≤ U.card := by
  have hchain_lt : (L.map Finset.card).IsChain (· < ·) :=
    List.isChain_map_of_isChain Finset.card (fun _ _ h ↦ Finset.card_lt_card h) hchain
  have hpair_lt : (L.map Finset.card).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hchain_lt
  have hnodup : (L.map Finset.card).Nodup := hpair_lt.imp ne_of_lt
  have hsub : (L.map Finset.card).toFinset ⊆ Finset.Icc 1 U.card := by
    intro c hc
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hne, hAU⟩ := hmem A hA
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, Finset.card_le_card hAU⟩
  calc
    L.length = (L.map Finset.card).length := (List.length_map _).symm
    _ = (L.map Finset.card).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.Icc 1 U.card).card := Finset.card_le_card hsub
    _ = U.card := by simp

@[simp, grind =]
theorem mem_strictNonemptyChains_iff {α : Type*} {U : Finset α} {L : List (Finset α)} :
    L ∈ strictNonemptyChains U ↔ L.IsChain (· ⊂ ·) ∧ ∀ A ∈ L, A.Nonempty ∧ A ⊆ U := by
  classical
  rw [strictNonemptyChains, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hchain, hmem⟩ ↦ ⟨?_, hchain, hmem⟩⟩
  refine Finset.mem_biUnion.mpr ⟨L.length, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (length_le_of_isChain_ssubset hchain hmem)), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i : Fin L.length ↦ L[i], ?_, List.ofFn_getElem⟩
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨hne, hAU⟩ := hmem L[i] (List.getElem_mem _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAU, hne⟩

private lemma one_add_sum_range_two_pow (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, Nat.pow_succ, mul_two]

private lemma sum_Icc_two_pow_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 2 ^ (n - k) = ∑ j ∈ Finset.range n, 2 ^ j := by
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma tail_sdiff_mem_strictNonemptyChains {α : Type*} [DecidableEq α]
    {U A : Finset α} {L' : List (Finset α)} (hchain : (A :: L').IsChain (· ⊂ ·))
    (hmem : ∀ B ∈ A :: L', B.Nonempty ∧ B ⊆ U) :
    L'.map (· \ A) ∈ strictNonemptyChains (U \ A) := by
  refine mem_strictNonemptyChains_iff.mpr ⟨?_, ?_⟩
  · rw [List.isChain_map]
    refine hchain.tail.imp_of_mem_imp fun B₁ B₂ hB₁ hB₂ h12 ↦ ?_
    have hAB₁ : A ⊆ B₁ := (hchain.rel_cons hB₁).1
    have hAB₂ : A ⊆ B₂ := (hchain.rel_cons hB₂).1
    rw [Finset.ssubset_iff_subset_ne] at h12 ⊢
    refine ⟨Finset.sdiff_subset_sdiff h12.1 le_rfl, fun heq ↦ h12.2 ?_⟩
    rw [← Finset.union_sdiff_of_subset hAB₁, ← Finset.union_sdiff_of_subset hAB₂, heq]
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
    have hAB : A ⊂ B := hchain.rel_cons hB
    have hBU : B ⊆ U := (hmem B (List.mem_cons_of_mem A hB)).2
    exact ⟨Finset.sdiff_nonempty.mpr hAB.not_subset, Finset.sdiff_subset_sdiff hBU le_rfl⟩

private lemma card_strictNonemptyChains_aux {α : Type*} (n : ℕ) :
    ∀ (U : Finset α), U.card = n → (strictNonemptyChains U).card ≤ 2 ^ n * n.factorial := by
  classical
  refine Nat.strongRecOn n ?_
  intro n ih U hUcard
  cases n with
  | zero =>
    have hsub : strictNonemptyChains U ⊆ {[]} := by
      intro L hL
      rw [mem_strictNonemptyChains_iff] at hL
      cases L with
      | nil => exact Finset.mem_singleton_self []
      | cons A _ =>
        obtain ⟨hne, hAU⟩ := hL.2 A List.mem_cons_self
        have hpos := Finset.card_pos.mpr hne
        have hle := Finset.card_le_card hAU
        omega
    simpa using Finset.card_le_card hsub
  | succ m =>
    let S : Finset (Finset α) := U.powerset.filter Finset.Nonempty
    let R : Finset (List (Finset α)) := insert [] (S.biUnion fun A ↦
      (strictNonemptyChains (U \ A)).image fun M ↦ A :: M.map (A ∪ ·))
    have hsub : strictNonemptyChains U ⊆ R := by
      intro L hL
      rw [mem_strictNonemptyChains_iff] at hL
      cases L with
      | nil => exact Finset.mem_insert_self [] _
      | cons A L' =>
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨A, ?_, ?_⟩)
        · obtain ⟨hne, hAU⟩ := hL.2 A List.mem_cons_self
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAU, hne⟩
        · refine Finset.mem_image.mpr ⟨L'.map (· \ A),
            tail_sdiff_mem_strictNonemptyChains hL.1 hL.2, ?_⟩
          rw [List.map_map]
          congr 1
          refine (List.map_congr_left fun B hB ↦ ?_).trans (List.map_id L')
          exact Finset.union_sdiff_of_subset (hL.1.rel_cons hB).1
    have hRcard : R.card ≤ 1 + ∑ A ∈ S, (strictNonemptyChains (U \ A)).card := by
      calc
        R.card ≤ (S.biUnion fun A ↦
            (strictNonemptyChains (U \ A)).image fun M ↦ A :: M.map (A ∪ ·)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (∑ A ∈ S, ((strictNonemptyChains (U \ A)).image fun M ↦
            A :: M.map (A ∪ ·)).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ A ∈ S, (strictNonemptyChains (U \ A)).card) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le) 1
        _ = 1 + ∑ A ∈ S, (strictNonemptyChains (U \ A)).card := add_comm _ _
    have hIH : ∑ A ∈ S, (strictNonemptyChains (U \ A)).card ≤
        ∑ A ∈ S, 2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      obtain ⟨hAU, hAne⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_powerset] at hAU
      have hApos : 0 < A.card := Finset.card_pos.mpr hAne
      have hAle : A.card ≤ m + 1 := hUcard ▸ Finset.card_le_card hAU
      have hsdiff_card : (U \ A).card = m + 1 - A.card := by
        rw [Finset.card_sdiff_of_subset hAU, hUcard]
      exact ih (m + 1 - A.card) (by omega) (U \ A) hsdiff_card
    have hSsub : S ⊆ (Finset.Icc 1 (m + 1)).biUnion fun k ↦ U.powersetCard k := by
      intro A hA
      obtain ⟨hAU, hAne⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_powerset] at hAU
      exact Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr hAne, hUcard ▸ Finset.card_le_card hAU⟩,
        Finset.mem_powersetCard.mpr ⟨hAU, rfl⟩⟩
    have hdisj : ((Finset.Icc 1 (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun k ↦ U.powersetCard k := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun A h₁ h₂ ↦ hne ?_
      rw [Finset.mem_powersetCard] at h₁ h₂
      exact h₁.2.symm.trans h₂.2
    have hsum_Icc : ∑ A ∈ S, 2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial ≤
        ∑ k ∈ Finset.Icc 1 (m + 1), (m + 1).factorial * 2 ^ (m + 1 - k) := by
      calc
        ∑ A ∈ S, 2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial
            ≤ ∑ A ∈ (Finset.Icc 1 (m + 1)).biUnion fun k ↦ U.powersetCard k,
                2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial :=
          Finset.sum_le_sum_of_subset hSsub
        _ = ∑ k ∈ Finset.Icc 1 (m + 1), ∑ A ∈ U.powersetCard k,
              2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial := Finset.sum_biUnion hdisj
        _ = ∑ k ∈ Finset.Icc 1 (m + 1),
              (m + 1).choose k * (2 ^ (m + 1 - k) * (m + 1 - k).factorial) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcon : ∑ A ∈ U.powersetCard k, 2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial =
              ∑ _ ∈ U.powersetCard k, 2 ^ (m + 1 - k) * (m + 1 - k).factorial :=
            Finset.sum_congr rfl fun A hA ↦ by
              rw [(Finset.mem_powersetCard.mp hA).2]
          rw [hcon, Finset.sum_const, Finset.card_powersetCard, hUcard, smul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (m + 1).factorial * 2 ^ (m + 1 - k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
          have hch : (m + 1).choose k * (m + 1 - k).factorial ≤ (m + 1).factorial := by
            have hmul := Nat.choose_mul_factorial_mul_factorial hk_le
            have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
            calc
              (m + 1).choose k * (m + 1 - k).factorial
                  ≤ (m + 1).choose k * (m + 1 - k).factorial * k.factorial :=
                Nat.le_mul_of_pos_right _ hfac_pos
              _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := by
                rw [Nat.mul_right_comm]
              _ = (m + 1).factorial := hmul
          calc
            (m + 1).choose k * (2 ^ (m + 1 - k) * (m + 1 - k).factorial)
                = (m + 1).choose k * (m + 1 - k).factorial * 2 ^ (m + 1 - k) := by
              rw [mul_comm (2 ^ (m + 1 - k)), mul_assoc]
            _ ≤ (m + 1).factorial * 2 ^ (m + 1 - k) := Nat.mul_le_mul_right _ hch
    calc
      (strictNonemptyChains U).card ≤ R.card := Finset.card_le_card hsub
      _ ≤ 1 + ∑ A ∈ S, (strictNonemptyChains (U \ A)).card := hRcard
      _ ≤ 1 + ∑ A ∈ S, 2 ^ (m + 1 - A.card) * (m + 1 - A.card).factorial :=
        Nat.add_le_add_left hIH 1
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 (m + 1), (m + 1).factorial * 2 ^ (m + 1 - k) :=
        Nat.add_le_add_left hsum_Icc 1
      _ = 1 + (m + 1).factorial * ∑ j ∈ Finset.range (m + 1), 2 ^ j := by
        rw [← Finset.mul_sum, sum_Icc_two_pow_sub]
      _ ≤ (m + 1).factorial * 1 + (m + 1).factorial * ∑ j ∈ Finset.range (m + 1), 2 ^ j :=
        Nat.add_le_add_right (by rw [mul_one]; exact Nat.factorial_pos (m + 1)) _
      _ = 2 ^ (m + 1) * (m + 1).factorial := by
        rw [← mul_add, one_add_sum_range_two_pow, mul_comm]

/-- Counting bound on strictly increasing chains of nonempty subsets of `U`: when `U.card ≤ d`,
there are at most `2 ^ d * d.factorial` such chains. -/
theorem card_strictNonemptyChains_le {α : Type*} (U : Finset α) {d : ℕ} (hd : U.card ≤ d) :
    (strictNonemptyChains U).card ≤ 2 ^ d * d.factorial := by
  calc
    (strictNonemptyChains U).card ≤ 2 ^ U.card * U.card.factorial :=
      card_strictNonemptyChains_aux U.card U rfl
    _ ≤ 2 ^ d * d.factorial :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd) (Nat.factorial_le hd)

/-- The finset of inclusion-minimal nonempty members of `familyClosure F`. -/
noncomputable def minimalNonemptyClosure {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (F : V₁ → Finset V₀) : Finset (Finset V₀) := by
  classical
  exact (familyClosure F).filter fun M ↦
    Minimal (fun O ↦ O ∈ familyClosure F ∧ O.Nonempty) M

@[simp, grind =]
theorem mem_minimalNonemptyClosure_iff {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {M : Finset V₀} :
    M ∈ minimalNonemptyClosure F ↔
      Minimal (fun O ↦ O ∈ familyClosure F ∧ O.Nonempty) M := by
  classical
  rw [minimalNonemptyClosure, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.prop.1, h⟩⟩

/-- Every nonempty set `O ∈ familyClosure F` contains an element of `minimalNonemptyClosure F`. -/
theorem exists_subset_minimalNonemptyClosure {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {O : Finset V₀} (hO : O ∈ familyClosure F) (hne : O.Nonempty) :
    ∃ M ∈ minimalNonemptyClosure F, M ⊆ O := by
  classical
  let S : Finset (Finset V₀) := (familyClosure F).filter fun A ↦ A.Nonempty ∧ A ⊆ O
  have hOmem : O ∈ S := Finset.mem_filter.mpr ⟨hO, hne, le_rfl⟩
  obtain ⟨M, hMS, hMmin⟩ := S.exists_min_image Finset.card ⟨O, hOmem⟩
  obtain ⟨hMcl, hMne, hMO⟩ := Finset.mem_filter.mp hMS
  refine ⟨M, mem_minimalNonemptyClosure_iff.mpr ⟨⟨hMcl, hMne⟩, fun A ⟨hAcl, hAne⟩ hAM ↦ ?_⟩, hMO⟩
  have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hAcl, hAne, hAM.trans hMO⟩
  exact (Finset.eq_of_subset_of_card_le hAM (hMmin A hAS)).symm.subset

/-- Distinct elements of `minimalNonemptyClosure F` are pairwise disjoint. -/
theorem pairwiseDisjoint_minimalNonemptyClosure {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (F : V₁ → Finset V₀) :
    (minimalNonemptyClosure F : Set (Finset V₀)).Pairwise Disjoint := by
  classical
  intro M₁ h₁ M₂ h₂ hne
  rw [Finset.mem_coe, mem_minimalNonemptyClosure_iff] at h₁ h₂
  by_contra hnd
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd
  have hinter : M₁ ∩ M₂ ∈ familyClosure F :=
    inter_mem_familyClosure h₁.prop.1 h₂.prop.1
  have hinter_ne : (M₁ ∩ M₂).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩
  have heq₁ : M₁ ∩ M₂ = M₁ := h₁.eq_of_le ⟨hinter, hinter_ne⟩ Finset.inter_subset_left
  have heq₂ : M₁ ∩ M₂ = M₂ := h₂.eq_of_le ⟨hinter, hinter_ne⟩ Finset.inter_subset_right
  exact hne (heq₁.symm.trans heq₂)

/-- The number of minimal nonempty elements in `familyClosure F` is at most `Fintype.card V₀`. -/
theorem card_minimalNonemptyClosure_le {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (F : V₁ → Finset V₀) :
    (minimalNonemptyClosure F).card ≤ Fintype.card V₀ := by
  classical
  have hrep : ∀ M : Finset V₀, M ∈ minimalNonemptyClosure F → ∃ v : V₀, v ∈ M :=
    fun M hM ↦ (mem_minimalNonemptyClosure_iff.mp hM).prop.2
  choose f hf using fun M (hM : M ∈ minimalNonemptyClosure F) ↦ hrep M hM
  let S : Finset V₀ := (minimalNonemptyClosure F).attach.image fun M ↦ f M.1 M.2
  have hinj : Function.Injective fun M : { M // M ∈ minimalNonemptyClosure F } ↦ f M.1 M.2 := by
    intro M₁ M₂ hfeq
    by_contra hne
    have hdisj := pairwiseDisjoint_minimalNonemptyClosure F M₁.2 M₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hm₂ := hf M₂.1 M₂.2
    change f M₁.1 M₁.2 = f M₂.1 M₂.2 at hfeq
    rw [← hfeq] at hm₂
    exact Finset.disjoint_left.mp hdisj (hf M₁.1 M₁.2) hm₂
  calc
    (minimalNonemptyClosure F).card
        = (minimalNonemptyClosure F).attach.card := (Finset.card_attach).symm
    _ = S.card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Fintype.card V₀ := Finset.card_le_univ S

/-! ### Maximal-clique degree bounds -/

/-- If `M` is nonempty and every vertex of `G` has clique degree at most `k`, then at most `k`
maximal cliques of `G` contain `M`. -/
theorem card_containing_le_of_nonempty_of_cliqueDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Finset V} {k : ℕ} (hM : M.Nonempty)
    (hk : ∀ v, G.cliqueDegree v ≤ k) :
    (containing (cliqueInterFun G) M).card ≤ k := by
  classical
  obtain ⟨v, hv⟩ := hM
  have hinj : Function.Injective (cliqueInterFun G) := Subtype.coe_injective
  have hsub : (containing (cliqueInterFun G) M).image (cliqueInterFun G) ⊆
      G.maximalCliquesFinset.filter (v ∈ ·) := by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
    rw [mem_containing_iff, cliqueInterFun_apply] at hC'
    exact Finset.mem_filter.mpr ⟨C'.2, hC' hv⟩
  calc
    (containing (cliqueInterFun G) M).card
        = ((containing (cliqueInterFun G) M).image (cliqueInterFun G)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (G.maximalCliquesFinset.filter (v ∈ ·)).card := Finset.card_le_card hsub
    _ = G.cliqueDegree v := (G.cliqueDegree_def v).symm
    _ ≤ k := hk v

/-- If `M ∈ minimalNonemptyClosure (cliqueInterFun G)` and every vertex of `G` has clique degree at
most `k`, then `(containing (cliqueInterFun G) M).card ≤ k`. -/
theorem card_containing_le_of_cliqueDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Finset V} {k : ℕ}
    (hM : M ∈ minimalNonemptyClosure (cliqueInterFun G))
    (hk : ∀ v, G.cliqueDegree v ≤ k) :
    (containing (cliqueInterFun G) M).card ≤ k :=
  card_containing_le_of_nonempty_of_cliqueDegree_le
    (mem_minimalNonemptyClosure_iff.mp hM).prop.2 hk

/-- On a nonempty finite graph `G` whose vertices all have clique degree at most `k`, the number of
maximal cliques of `G` is at most `k * Fintype.card V`. -/
theorem card_maximalCliquesFinset_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : ∀ v, G.cliqueDegree v ≤ k) :
    G.maximalCliquesFinset.card ≤ k * Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : G.maximalCliquesFinset ⊆
      Finset.univ.biUnion fun v ↦ G.maximalCliquesFinset.filter (v ∈ ·) := by
    intro C hC
    have hCne : C.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hmax := (mem_maximalCliquesFinset_iff.mp hC).le_of_ge (isClique_singleton v₀)
        (by simp [hEmpty])
      have hv₀ : v₀ ∈ (C : Set V) := hmax (Set.mem_singleton v₀)
      simp [hEmpty] at hv₀
    obtain ⟨v, hv⟩ := hCne
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hC, hv⟩⟩
  calc
    G.maximalCliquesFinset.card
        ≤ (Finset.univ.biUnion fun v ↦ G.maximalCliquesFinset.filter (v ∈ ·)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v : V, (G.maximalCliquesFinset.filter (v ∈ ·)).card := Finset.card_biUnion_le
    _ = ∑ v : V, G.cliqueDegree v := Finset.sum_congr rfl fun v _ ↦ (G.cliqueDegree_def v).symm
    _ ≤ ∑ _ : V, k := Finset.sum_le_sum fun v _ ↦ hk v
    _ = k * Fintype.card V := by simp [mul_comm]

end ChainAndMinimalBounds

section Witnesses

/-! ### Concrete witnesses -/

/-- The unique non-simple maximal-clique intersection of `diamondGraph` is `{1, 2}`. -/
theorem nonSimpleCliqueInters_diamondGraph :
    nonSimpleCliqueInters diamondGraph = {{1, 2}} := by
  classical
  have h012 : ({0, 1, 2} : Finset (Fin 4)) ∈ diamondGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_diamondGraph]; decide
  have h123 : ({1, 2, 3} : Finset (Fin 4)) ∈ diamondGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_diamondGraph]; decide
  let c₀ : { C : Finset (Fin 4) // C ∈ diamondGraph.maximalCliquesFinset } := ⟨{0, 1, 2}, h012⟩
  let c₁ : { C : Finset (Fin 4) // C ∈ diamondGraph.maximalCliquesFinset } := ⟨{1, 2, 3}, h123⟩
  have hcne : c₀ ≠ c₁ := fun h ↦ by
    have h' : ({0, 1, 2} : Finset (Fin 4)) = {1, 2, 3} := congr_arg Subtype.val h
    exact (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3}) h'
  have hall : ∀ C : { C : Finset (Fin 4) // C ∈ diamondGraph.maximalCliquesFinset },
      C = c₀ ∨ C = c₁ := by
    rintro ⟨C, hC⟩
    rw [maximalCliquesFinset_diamondGraph, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> [exact .inl rfl; exact .inr rfl]
  have huniv : (Finset.univ : Finset { C : Finset (Fin 4) //
      C ∈ diamondGraph.maximalCliquesFinset }) = {c₀, c₁} := by
    ext C; simp [hall C]
  have hmem_pair : ({1, 2} : Finset (Fin 4)) ∈ nonSimpleCliqueInters diamondGraph := by
    rw [mem_nonSimpleCliqueInters_iff, mem_nonSimpleFamilyInters_iff]
    refine ⟨mem_familyClosure_iff.mpr ⟨Finset.univ, ?_⟩, by decide, ?_⟩
    · ext v; simp only [mem_finsetInter, Finset.mem_univ, forall_true_left, cliqueInterFun_apply]
      constructor
      · intro hv C
        rcases hall C with rfl | rfl <;> fin_cases v <;> simp_all [c₀, c₁]
      · intro hv
        have h1 := hv c₀
        have h2 := hv c₁
        fin_cases v <;> simp_all [c₀, c₁]
    · have hcont : containing (cliqueInterFun diamondGraph) {1, 2} = {c₀, c₁} := by
        rw [← huniv]
        ext C
        simp only [mem_containing_iff, Finset.mem_univ, iff_true, cliqueInterFun_apply]
        rcases hall C with rfl | rfl <;> simp [c₀, c₁]
      rw [hcont, Finset.card_pair hcne]
  ext O
  rw [Finset.mem_singleton]
  refine ⟨fun hO ↦ ?_, fun hO ↦ hO ▸ hmem_pair⟩
  rw [mem_nonSimpleCliqueInters_iff, mem_nonSimpleFamilyInters_iff] at hO
  obtain ⟨-, hcard, hK⟩ := hO
  have hsub_univ : containing (cliqueInterFun diamondGraph) O ⊆ {c₀, c₁} := by
    rw [← huniv]; exact Finset.subset_univ _
  have heq_pair : containing (cliqueInterFun diamondGraph) O = {c₀, c₁} :=
    Finset.eq_of_subset_of_card_le hsub_univ (by rw [Finset.card_pair hcne]; exact hK)
  have hc₀_mem : O ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
    have := mem_containing_iff.mp (heq_pair ▸ Finset.mem_insert_self c₀ {c₁})
    simpa [c₀] using this
  have hc₁_mem : O ⊆ ({1, 2, 3} : Finset (Fin 4)) := by
    have := mem_containing_iff.mp
      (heq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁))
    simpa [c₁] using this
  have hO_sub : O ⊆ ({1, 2} : Finset (Fin 4)) := by
    intro v hv
    have hv0 := hc₀_mem hv
    have hv1 := hc₁_mem hv
    fin_cases v <;> simp_all
  exact Finset.eq_of_subset_of_card_le hO_sub (by simpa using hcard)

/-- `pathGraph 3` has no non-simple maximal-clique intersections (negative witness). -/
theorem nonSimpleCliqueInters_pathGraph_three :
    nonSimpleCliqueInters (pathGraph 3) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro O hO
  rw [mem_nonSimpleCliqueInters_iff, mem_nonSimpleFamilyInters_iff] at hO
  obtain ⟨-, hcard, hK⟩ := hO
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ (pathGraph 3).maximalCliquesFinset := by
    rw [maximalCliquesFinset_pathGraph_three]; decide
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ (pathGraph 3).maximalCliquesFinset := by
    rw [maximalCliquesFinset_pathGraph_three]; decide
  let c₀ : { C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset } := ⟨{0, 1}, h01⟩
  let c₁ : { C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset } := ⟨{1, 2}, h12⟩
  have hcne : c₀ ≠ c₁ := fun h ↦ by
    have h' : ({0, 1} : Finset (Fin 3)) = {1, 2} := congr_arg Subtype.val h
    exact (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2}) h'
  have hall : ∀ C : { C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset },
      C = c₀ ∨ C = c₁ := by
    rintro ⟨C, hC⟩
    rw [maximalCliquesFinset_pathGraph_three, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> [exact .inl rfl; exact .inr rfl]
  have huniv : (Finset.univ : Finset { C : Finset (Fin 3) //
      C ∈ (pathGraph 3).maximalCliquesFinset }) = {c₀, c₁} := by
    ext C; simp [hall C]
  have heq_pair : containing (cliqueInterFun (pathGraph 3)) O = {c₀, c₁} :=
    Finset.eq_of_subset_of_card_le (by rw [← huniv]; exact Finset.subset_univ _)
      (by rw [Finset.card_pair hcne]; exact hK)
  have hc₀_mem : O ⊆ ({0, 1} : Finset (Fin 3)) := by
    have h := mem_containing_iff.mp (heq_pair ▸ Finset.mem_insert_self c₀ {c₁})
    simpa [c₀] using h
  have hc₁_mem : O ⊆ ({1, 2} : Finset (Fin 3)) := by
    have h := mem_containing_iff.mp
      (heq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁))
    simpa [c₁] using h
  have hO_sub : O ⊆ ({1} : Finset (Fin 3)) := by
    intro v hv
    have hv0 := hc₀_mem hv
    have hv1 := hc₁_mem hv
    fin_cases v <;> simp_all
  have hle := Finset.card_le_card hO_sub
  simp at hle
  omega

end Witnesses


end Papers.arxiv_2103_04451
