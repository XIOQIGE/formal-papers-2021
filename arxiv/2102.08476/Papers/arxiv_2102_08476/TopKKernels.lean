module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-`K` Random-Subset Kernels and Streaming Maintainer (`arXiv:2102.08476`, Sections 4.1–4.2)

This module proves the top-`K` approximation kernel theorems shared across Sections 4.1 and 4.2 of
McGregor, Tench, and Vu (`arXiv:2102.08476`), together with the deterministic streaming top-`L`
maintainer `topKMaintain`:

1. **Top-`K` Lemma for `Max Coverage`** (`topK_mc_kernel`, `main.tex:397-399`, Manurangsi
   generalization): in any set family with element multiplicity at most `r`, the `⌈r k / ε⌉`
   largest sets form a `(1 - ε)`-approximation kernel for `Max Coverage`.
2. **Top-`K` `(1/2 - ε)`-Kernel for `Max Unique Coverage`** (`topK_uc_half_kernel`,
   `main.tex:454-456`): the same `⌈r k / ε⌉` largest sets form a `(1/2 - ε)`-approximation kernel
   for `Max Unique Coverage`.
3. **Top-`K` `(1 - ε)`-Kernel for `Max Unique Coverage`** (`topK_uc_kernel`): the `⌈4 k² r / ε⌉`
   largest sets form a `(1 - ε)`-approximation kernel for `Max Unique Coverage`.
4. **Streaming Top-`L` Maintainer** (`topKStep`, `topKMaintain`, `topKMaintain_spec`): maintains
   the `L` highest-weight items seen in a single pass with exact weight-maximality invariants.

## Main results

* `indexedUniquelyCovered_union_subset`, `card_indexedUniquelyCovered_union_ge`
* `topK_mc_kernel`, `topK_uc_half_kernel`, `topK_uc_kernel`
* `topKMaintain_spec`, `indexedMultiplicity_stream_le`
-/

public section

namespace Papers.arxiv_2102_08476

open Finset

/-! ### Top-`K` Random-Subset Kernel Lemmas -/

section TopKKernels

variable {β α : Type*} [DecidableEq β] [DecidableEq α]

private theorem card_powersetCard_filter_mem {K : Finset β} {s : ℕ} (hs : 1 ≤ s)
    {i : β} (hi : i ∈ K) :
    ((K.powersetCard s).filter fun Z => i ∈ Z).card = (K.card - 1).choose (s - 1) := by
  have hbij : ((K.powersetCard s).filter fun Z => i ∈ Z).card =
      ((K.erase i).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun Z _ => Z.erase i) ?_ ?_ ?_
    · intro Z hZ
      obtain ⟨hZp, hiZ⟩ := mem_filter.mp hZ
      obtain ⟨hZK, hZs⟩ := mem_powersetCard.mp hZp
      refine mem_powersetCard.mpr ⟨erase_subset_erase i hZK, ?_⟩
      rw [card_erase_of_mem hiZ, hZs]
    · intro Z₁ hZ₁ Z₂ hZ₂ hEq
      have h1 : i ∈ Z₁ := (mem_filter.mp hZ₁).2
      have h2 : i ∈ Z₂ := (mem_filter.mp hZ₂).2
      rw [← insert_erase h1, ← insert_erase h2, hEq]
    · intro Y hY
      obtain ⟨hYK, hYs⟩ := mem_powersetCard.mp hY
      have hiY : i ∉ Y := fun h => (notMem_erase i K) (hYK h)
      refine ⟨insert i Y, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self i Y⟩,
        erase_insert hiY⟩
      · exact insert_subset hi (hYK.trans (erase_subset i K))
      · rw [card_insert_of_notMem hiY, hYs]; omega
  rw [hbij, card_powersetCard, card_erase_of_mem hi]

private theorem card_powersetCard_filter_mem_two {K : Finset β} {s : ℕ} (hs : 1 ≤ s)
    {i j : β} (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) :
    ((K.powersetCard s).filter fun Z => i ∈ Z ∧ j ∈ Z).card =
      if 2 ≤ s then (K.card - 2).choose (s - 2) else 0 := by
  split_ifs with hs2
  · have hbij : ((K.powersetCard s).filter fun Z => i ∈ Z ∧ j ∈ Z).card =
        (((K.erase i).erase j).powersetCard (s - 2)).card := by
      refine Finset.card_bij (fun Z _ => (Z.erase i).erase j) ?_ ?_ ?_
      · intro Z hZ
        obtain ⟨hZp, hiZ, hjZ⟩ := mem_filter.mp hZ
        obtain ⟨hZK, hZs⟩ := mem_powersetCard.mp hZp
        have hjZ' : j ∈ Z.erase i := mem_erase.mpr ⟨hij.symm, hjZ⟩
        refine mem_powersetCard.mpr ⟨erase_subset_erase j (erase_subset_erase i hZK), ?_⟩
        rw [card_erase_of_mem hjZ', card_erase_of_mem hiZ, hZs]; omega
      · intro Z₁ hZ₁ Z₂ hZ₂ hEq
        obtain ⟨_, hi₁, hj₁⟩ := mem_filter.mp hZ₁
        obtain ⟨_, hi₂, hj₂⟩ := mem_filter.mp hZ₂
        have hj₁' : j ∈ Z₁.erase i := mem_erase.mpr ⟨hij.symm, hj₁⟩
        have hj₂' : j ∈ Z₂.erase i := mem_erase.mpr ⟨hij.symm, hj₂⟩
        have hEr : Z₁.erase i = Z₂.erase i := by
          rw [← insert_erase hj₁', ← insert_erase hj₂', hEq]
        rw [← insert_erase hi₁, ← insert_erase hi₂, hEr]
      · intro Y hY
        obtain ⟨hYK, hYs⟩ := mem_powersetCard.mp hY
        have hjY : j ∉ Y := fun h => (notMem_erase j (K.erase i)) (hYK h)
        have hiY : i ∉ insert j Y := by
          rw [mem_insert]
          rintro (rfl | hiY')
          · exact hij rfl
          · exact (notMem_erase i K) (erase_subset j _ (hYK hiY'))
        refine ⟨insert i (insert j Y), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
          mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩, ?_⟩
        · exact insert_subset hi (insert_subset hj (hYK.trans ((erase_subset _ _).trans
            (erase_subset _ _))))
        · rw [card_insert_of_notMem hiY, card_insert_of_notMem hjY, hYs]; omega
        · rw [erase_insert hiY, erase_insert hjY]
    have hjK' : j ∈ K.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
    rw [hbij, card_powersetCard, card_erase_of_mem hjK', card_erase_of_mem hi, Nat.sub_sub]
  · have hs1 : s = 1 := by omega
    rw [card_eq_zero, filter_eq_empty_iff]
    intro Z hZ ⟨hiZ, hjZ⟩
    have hZ1 : Z.card = 1 := (mem_powersetCard.mp hZ).2.trans hs1
    obtain ⟨x, rfl⟩ := card_eq_one.mp hZ1
    exact hij ((mem_singleton.mp hiZ).trans (mem_singleton.mp hjZ).symm)

private theorem choose_ratio_one {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) :
    (((N - 1).choose (s - 1) : ℕ) : ℝ) = ((s : ℝ) / N) * (N.choose s : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnat : N * (N - 1).choose (s - 1) = s * N.choose s := by
    have h1 := Nat.add_one_mul_choose_eq (N - 1) (s - 1)
    rw [show N - 1 + 1 = N by omega, show s - 1 + 1 = s by omega, mul_comm] at h1
    linarith
  have hreal : (N : ℝ) * ((N - 1).choose (s - 1) : ℝ) = (s : ℝ) * (N.choose s : ℝ) := by
    exact_mod_cast hnat
  field_simp [hNpos.ne']
  linarith

private theorem choose_ratio_two_le {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) :
    ((if 2 ≤ s then (N - 2).choose (s - 2) else 0 : ℕ) : ℝ) ≤
      ((s : ℝ) / N) ^ 2 * (N.choose s : ℝ) := by
  split_ifs with hs2
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1pos : (0 : ℝ) < (N - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hnat1 : N * (N - 1).choose (s - 1) = s * N.choose s := by
      have h1 := Nat.add_one_mul_choose_eq (N - 1) (s - 1)
      rw [show N - 1 + 1 = N by omega, show s - 1 + 1 = s by omega, mul_comm] at h1
      linarith
    have hnat2 : (N - 1) * (N - 2).choose (s - 2) = (s - 1) * (N - 1).choose (s - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (N - 2) (s - 2)
      rw [show N - 2 + 1 = N - 1 by omega, show s - 2 + 1 = s - 1 by omega, mul_comm] at h1
      linarith
    have hnat : N * (N - 1) * (N - 2).choose (s - 2) = s * (s - 1) * N.choose s := by
      calc N * (N - 1) * (N - 2).choose (s - 2)
          = N * ((N - 1) * (N - 2).choose (s - 2)) := by ring
        _ = N * ((s - 1) * (N - 1).choose (s - 1)) := by rw [hnat2]
        _ = (s - 1) * (N * (N - 1).choose (s - 1)) := by ring
        _ = (s - 1) * (s * N.choose s) := by rw [hnat1]
        _ = s * (s - 1) * N.choose s := by ring
    have hineq : N * (s - 1) ≤ s * (N - 1) := by
      have h1 : s * (N - 1) + s = s * N := by
        calc s * (N - 1) + s = s * (N - 1 + 1) := by ring
          _ = s * N := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : N * (s - 1) + N = N * s := by
        calc N * (s - 1) + N = N * (s - 1 + 1) := by ring
          _ = N * s := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    have hmul_nat : N * N * (N - 1) * (N - 2).choose (s - 2) ≤
        s * s * (N - 1) * N.choose s := by
      calc N * N * (N - 1) * (N - 2).choose (s - 2)
          = N * (N * (N - 1) * (N - 2).choose (s - 2)) := by ring
        _ = N * (s * (s - 1) * N.choose s) := by rw [hnat]
        _ = s * (N * (s - 1)) * N.choose s := by ring
        _ ≤ s * (s * (N - 1)) * N.choose s := by gcongr
        _ = s * s * (N - 1) * N.choose s := by ring
    have hmul_real : (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (s - 2) : ℝ) ≤
        (s : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) * (N.choose s : ℝ) := by
      have hcast : ((N * N * (N - 1) * (N - 2).choose (s - 2) : ℕ) : ℝ) ≤
          ((s * s * (N - 1) * N.choose s : ℕ) : ℝ) := by exact_mod_cast hmul_nat
      push_cast at hcast
      nlinarith
    have hcancel : (N : ℝ) ^ 2 * ((N - 2).choose (s - 2) : ℝ) ≤
        (s : ℝ) ^ 2 * (N.choose s : ℝ) := by nlinarith
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hNpos 2)]
    linarith
  · rw [Nat.cast_zero]; positivity

/-- Indexed version of `uniquelyCovered_union_subset`: every element uniquely covered by `I₁ ∪ I₂`
is uniquely covered by at least one of `I₁` or `I₂`. -/
theorem indexedUniquelyCovered_union_subset (S : β → Finset α) (I₁ I₂ : Finset β) :
    indexedUniquelyCovered S (I₁ ∪ I₂) ⊆
      indexedUniquelyCovered S I₁ ∪ indexedUniquelyCovered S I₂ := by
  intro x hx
  rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one] at hx
  obtain ⟨i, hi⟩ := hx
  have hi_mem : i ∈ I₁ ∪ I₂ ∧ x ∈ S i := mem_filter.mp (hi ▸ mem_singleton_self i)
  rcases mem_union.mp hi_mem.1 with h1 | h2
  · refine mem_union_left _ ?_
    rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one]
    refine ⟨i, ext fun j => ?_⟩
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hj1, hxj⟩ => mem_singleton.mp (hi ▸ mem_filter.mpr ⟨mem_union_left _ hj1, hxj⟩),
      fun hj => hj ▸ ⟨h1, hi_mem.2⟩⟩
  · refine mem_union_right _ ?_
    rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one]
    refine ⟨i, ext fun j => ?_⟩
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hj2, hxj⟩ => mem_singleton.mp (hi ▸ mem_filter.mpr ⟨mem_union_right _ hj2, hxj⟩),
      fun hj => hj ▸ ⟨h2, hi_mem.2⟩⟩

/-- Indexed version of `card_uniquelyCovered_union_ge` (holds without assuming `Disjoint I₁ I₂`). -/
theorem card_indexedUniquelyCovered_union_ge (S : β → Finset α) (I₁ I₂ : Finset β) :
    (indexedUniquelyCovered S I₁).card + (indexedUniquelyCovered S I₂).card ≤
      (indexedUniquelyCovered S (I₁ ∪ I₂)).card +
        2 * (indexedCovered S I₁ ∩ indexedCovered S I₂).card := by
  have hsub_cov (J : Finset β) : indexedUniquelyCovered S J ⊆ indexedCovered S J :=
    indexedUniquelyCovered_subset_indexedCovered S J
  have h1 : indexedUniquelyCovered S I₁ \ (indexedCovered S I₁ ∩ indexedCovered S I₂) ⊆
      indexedUniquelyCovered S (I₁ ∪ I₂) := by
    intro x hx
    obtain ⟨hx1, hnot⟩ := mem_sdiff.mp hx
    have hxnot2 : x ∉ indexedCovered S I₂ := fun hx2 =>
      hnot (mem_inter.mpr ⟨hsub_cov I₁ hx1, hx2⟩)
    rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one] at hx1 ⊢
    obtain ⟨i, hi⟩ := hx1
    have hi_mem : i ∈ I₁ ∧ x ∈ S i := mem_filter.mp (hi ▸ mem_singleton_self i)
    refine ⟨i, ext fun j => ?_⟩
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hj1 | hj2, hxj⟩
      · exact mem_singleton.mp (hi ▸ mem_filter.mpr ⟨hj1, hxj⟩)
      · exact False.elim (hxnot2 (mem_indexedCovered.mpr ⟨j, hj2, hxj⟩))
    · rintro rfl
      exact ⟨Or.inl hi_mem.1, hi_mem.2⟩
  have h2 : indexedUniquelyCovered S I₂ \ (indexedCovered S I₁ ∩ indexedCovered S I₂) ⊆
      indexedUniquelyCovered S (I₁ ∪ I₂) := by
    intro x hx
    obtain ⟨hx2, hnot⟩ := mem_sdiff.mp hx
    have hxnot1 : x ∉ indexedCovered S I₁ := fun hx1 =>
      hnot (mem_inter.mpr ⟨hx1, hsub_cov I₂ hx2⟩)
    rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one] at hx2 ⊢
    obtain ⟨i, hi⟩ := hx2
    have hi_mem : i ∈ I₂ ∧ x ∈ S i := mem_filter.mp (hi ▸ mem_singleton_self i)
    refine ⟨i, ext fun j => ?_⟩
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hj1 | hj2, hxj⟩
      · exact False.elim (hxnot1 (mem_indexedCovered.mpr ⟨j, hj1, hxj⟩))
      · exact mem_singleton.mp (hi ▸ mem_filter.mpr ⟨hj2, hxj⟩)
    · rintro rfl
      exact ⟨Or.inr hi_mem.1, hi_mem.2⟩
  have hdisj : Disjoint (indexedUniquelyCovered S I₁ \ (indexedCovered S I₁ ∩ indexedCovered S I₂))
      (indexedUniquelyCovered S I₂ \ (indexedCovered S I₁ ∩ indexedCovered S I₂)) :=
    disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨hsub_cov I₁ (mem_sdiff.mp hx1).1,
        hsub_cov I₂ (mem_sdiff.mp hx2).1⟩)
  have hcard := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hdisj] at hcard
  have hc1 := card_sdiff_add_card_inter (indexedUniquelyCovered S I₁)
    (indexedCovered S I₁ ∩ indexedCovered S I₂)
  have hc2 := card_sdiff_add_card_inter (indexedUniquelyCovered S I₂)
    (indexedCovered S I₁ ∩ indexedCovered S I₂)
  have hi1 : (indexedUniquelyCovered S I₁ ∩ (indexedCovered S I₁ ∩ indexedCovered S I₂)).card ≤
      (indexedCovered S I₁ ∩ indexedCovered S I₂).card := card_le_card inter_subset_right
  have hi2 : (indexedUniquelyCovered S I₂ ∩ (indexedCovered S I₁ ∩ indexedCovered S I₂)).card ≤
      (indexedCovered S I₁ ∩ indexedCovered S I₂).card := card_le_card inter_subset_right
  omega

private theorem card_indexedUniquelyCovered_ge_sub_inter (S : β → Finset α) (Z : Finset β) :
    ∑ i ∈ Z, (S i).card ≤
      (indexedUniquelyCovered S Z).card + ∑ i ∈ Z, ∑ j ∈ Z.erase i, (S i ∩ S j).card := by
  have hpart : (indexedUniquelyCovered S Z).card =
      ∑ i ∈ Z, ((indexedUniquelyCovered S Z).filter fun x => x ∈ S i).card := by
    have hdisj : (Z : Set β).PairwiseDisjoint fun i =>
        (indexedUniquelyCovered S Z).filter fun x => x ∈ S i := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Function.onFun, disjoint_left]
      intro x hx₁ hx₂
      have huniq := (mem_filter.mp hx₁).1
      rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter, card_eq_one] at huniq
      obtain ⟨j, hj⟩ := huniq
      have h1 : i₁ = j := mem_singleton.mp (hj ▸ mem_filter.mpr ⟨hi₁, (mem_filter.mp hx₁).2⟩)
      have h2 : i₂ = j := mem_singleton.mp (hj ▸ mem_filter.mpr ⟨hi₂, (mem_filter.mp hx₂).2⟩)
      exact hne (h1.trans h2.symm)
    have hunion : indexedUniquelyCovered S Z =
        Z.biUnion fun i => (indexedUniquelyCovered S Z).filter fun x => x ∈ S i := by
      ext x
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hx
        obtain ⟨i, hiZ, hxi⟩ :=
          mem_indexedCovered.mp (indexedUniquelyCovered_subset_indexedCovered S Z hx)
        exact ⟨i, hiZ, hx, hxi⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    conv_lhs => rw [hunion, card_biUnion hdisj]
  rw [hpart, ← sum_add_distrib]
  refine sum_le_sum fun i hiZ => ?_
  have hsub : S i ⊆ ((indexedUniquelyCovered S Z).filter fun x => x ∈ S i) ∪
      (Z.erase i).biUnion fun j => S i ∩ S j := by
    intro x hxi
    by_cases huc : x ∈ indexedUniquelyCovered S Z
    · exact mem_union_left _ (mem_filter.mpr ⟨huc, hxi⟩)
    · refine mem_union_right _ ?_
      rw [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter] at huc
      have himem : i ∈ Z.filter fun j => x ∈ S j := mem_filter.mpr ⟨hiZ, hxi⟩
      have hcard_ge : 2 ≤ (Z.filter fun j => x ∈ S j).card := by
        have hpos : 0 < (Z.filter fun j => x ∈ S j).card := card_pos.mpr ⟨i, himem⟩
        omega
      have her_pos : 0 < ((Z.filter fun j => x ∈ S j).erase i).card := by
        rw [card_erase_of_mem himem]; omega
      obtain ⟨j, hj⟩ := card_pos.mp her_pos
      obtain ⟨hne, hjf⟩ := mem_erase.mp hj
      obtain ⟨hjZ, hxj⟩ := mem_filter.mp hjf
      exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hne, hjZ⟩, mem_inter.mpr ⟨hxi, hxj⟩⟩
  calc (S i).card
      ≤ (((indexedUniquelyCovered S Z).filter fun x => x ∈ S i) ∪
          (Z.erase i).biUnion fun j => S i ∩ S j).card := card_le_card hsub
    _ ≤ ((indexedUniquelyCovered S Z).filter fun x => x ∈ S i).card +
          ((Z.erase i).biUnion fun j => S i ∩ S j).card := card_union_le _ _
    _ ≤ ((indexedUniquelyCovered S Z).filter fun x => x ∈ S i).card +
          ∑ j ∈ Z.erase i, (S i ∩ S j).card := Nat.add_le_add_left card_biUnion_le _

private theorem sum_card_inter_erase_le_indexed {S : β → Finset α} {K : Finset β} {r : ℕ}
    (hr : ∀ x, indexedMultiplicity S K x ≤ r) {i : β} (hi : i ∈ K) :
    ∑ j ∈ K.erase i, (S i ∩ S j).card ≤ (r - 1) * (S i).card := by
  have hswap : ∑ j ∈ K.erase i, (S i ∩ S j).card =
      ∑ x ∈ S i, ((K.erase i).filter fun j => x ∈ S j).card := by
    have h1 : ∀ j ∈ K.erase i, (S i ∩ S j).card = ∑ x ∈ S i, if x ∈ S j then 1 else 0 := by
      intro j _
      rw [← sum_filter, card_eq_sum_ones]; rfl
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, Nat.cast_id]
  rw [hswap]
  calc ∑ x ∈ S i, ((K.erase i).filter fun j => x ∈ S j).card
      ≤ ∑ _x ∈ S i, (r - 1) := by
        refine sum_le_sum fun x hx => ?_
        have hmem : i ∈ K.filter fun j => x ∈ S j := mem_filter.mpr ⟨hi, hx⟩
        have hfil : (K.erase i).filter (fun j => x ∈ S j) =
            (K.filter fun j => x ∈ S j).erase i := by
          ext j; simp only [mem_filter, mem_erase]; tauto
        rw [hfil, card_erase_of_mem hmem]
        have hle := hr x
        rw [indexedMultiplicity_eq_card_filter] at hle
        omega
    _ = (S i).card * (r - 1) := by simp
    _ = (r - 1) * (S i).card := mul_comm _ _

omit [DecidableEq β] in
private theorem powersetCard_avg_bounds (S : β → Finset α) {K : Finset β} {r s : ℕ}
    (hr : ∀ x, indexedMultiplicity S K x ≤ r) (hs : 1 ≤ s) (hsK : s ≤ K.card) (E : Finset α) :
    let p : ℝ := (s : ℝ) / K.card
    let Cns : ℝ := (K.card.choose s : ℝ)
    Cns * p * (1 - r * p) * (∑ i ∈ K, ((S i).card : ℝ)) ≤
      ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ) ∧
    ∑ Z ∈ K.powersetCard s, ((E ∩ indexedCovered S Z).card : ℝ) ≤ Cns * p * r * E.card := by
  classical
  set N := K.card
  set p : ℝ := (s : ℝ) / N
  set Cns : ℝ := (N.choose s : ℝ)
  have h1 : Cns * p * (1 - r * p) * (∑ i ∈ K, ((S i).card : ℝ)) ≤
      ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ) := by
    have hsum_pt :
        ∑ Z ∈ K.powersetCard s, ∑ i ∈ Z, ((S i).card : ℝ) ≤
          (∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ)) +
          ∑ Z ∈ K.powersetCard s, ∑ i ∈ Z, ∑ j ∈ Z.erase i, ((S i ∩ S j).card : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun Z _ => ?_
      exact_mod_cast card_indexedUniquelyCovered_ge_sub_inter S Z
    have hfirst : ∑ Z ∈ K.powersetCard s, ∑ i ∈ Z, ((S i).card : ℝ) =
        Cns * p * ∑ i ∈ K, ((S i).card : ℝ) := by
      have hrew : ∀ Z ∈ K.powersetCard s,
          ∑ i ∈ Z, ((S i).card : ℝ) = ∑ i ∈ K, if i ∈ Z then ((S i).card : ℝ) else 0 := by
        intro Z hZ
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hZ).1]
      rw [sum_congr rfl hrew, sum_comm]
      have hterm : ∀ i ∈ K,
          (∑ Z ∈ K.powersetCard s, if i ∈ Z then ((S i).card : ℝ) else 0) =
            Cns * p * ((S i).card : ℝ) := by
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_powersetCard_filter_mem hs hi,
          choose_ratio_one hs hsK]
        ring
      rw [sum_congr rfl hterm, ← mul_sum]
    have hsecond : ∑ Z ∈ K.powersetCard s, ∑ i ∈ Z, ∑ j ∈ Z.erase i, ((S i ∩ S j).card : ℝ) ≤
        Cns * p ^ 2 * r * ∑ i ∈ K, ((S i).card : ℝ) := by
      have hrew : ∀ Z ∈ K.powersetCard s,
          (∑ i ∈ Z, ∑ j ∈ Z.erase i, ((S i ∩ S j).card : ℝ)) =
            ∑ i ∈ K, ∑ j ∈ K.erase i,
              if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0 := by
        intro Z hZ
        have hZK : Z ⊆ K := (mem_powersetCard.mp hZ).1
        have h1' : ∀ i ∈ Z, (∑ j ∈ Z.erase i, ((S i ∩ S j).card : ℝ)) =
            ∑ j ∈ K.erase i, if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0 := by
          intro i hiZ
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext j; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hne, hjZ⟩ => ⟨⟨hne, hZK hjZ⟩, hiZ, hjZ⟩, fun ⟨⟨hne, _⟩, _, hjZ⟩ => ⟨hne, hjZ⟩⟩
        rw [sum_congr rfl h1']
        have h2' : ∑ i ∈ Z, ∑ j ∈ K.erase i,
            (if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0) =
            ∑ i ∈ K, if i ∈ Z then
              (∑ j ∈ K.erase i, if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZK]
        rw [h2']
        refine sum_congr rfl fun i _ => ?_
        by_cases hiZ : i ∈ Z <;> simp [hiZ]
      rw [sum_congr rfl hrew, sum_comm]
      have hswap2 : (∑ i ∈ K, ∑ Z ∈ K.powersetCard s, ∑ j ∈ K.erase i,
          if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0) =
          ∑ i ∈ K, ∑ j ∈ K.erase i, ∑ Z ∈ K.powersetCard s,
            if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0 :=
        sum_congr rfl fun _ _ => sum_comm
      rw [hswap2]
      calc ∑ i ∈ K, ∑ j ∈ K.erase i, ∑ Z ∈ K.powersetCard s,
              (if i ∈ Z ∧ j ∈ Z then ((S i ∩ S j).card : ℝ) else 0)
          ≤ ∑ i ∈ K, ∑ j ∈ K.erase i, (Cns * p ^ 2 * ((S i ∩ S j).card : ℝ)) := by
            refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
            have hne : i ≠ j := (ne_of_mem_erase hj).symm
            rw [← sum_filter, sum_const, nsmul_eq_mul,
              card_powersetCard_filter_mem_two hs hi (mem_of_mem_erase hj) hne]
            have hle := choose_ratio_two_le (N := N) (s := s) hs hsK
            nlinarith [Nat.cast_nonneg (α := ℝ) (S i ∩ S j).card]
        _ = Cns * p ^ 2 * ∑ i ∈ K, ∑ j ∈ K.erase i, ((S i ∩ S j).card : ℝ) := by
            simp_rw [← mul_sum]
        _ ≤ Cns * p ^ 2 * ∑ i ∈ K, ((r : ℝ) * ((S i).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
            have hnat := sum_card_inter_erase_le_indexed hr hi
            have hreal : (∑ j ∈ K.erase i, ((S i ∩ S j).card : ℝ)) ≤
                ((r - 1 : ℕ) : ℝ) * ((S i).card : ℝ) := by exact_mod_cast hnat
            have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
            nlinarith [Nat.cast_nonneg (α := ℝ) (S i).card]
        _ = Cns * p ^ 2 * r * ∑ i ∈ K, ((S i).card : ℝ) := by rw [← mul_sum]; ring
    linarith
  have h2 : ∑ Z ∈ K.powersetCard s, ((E ∩ indexedCovered S Z).card : ℝ) ≤ Cns * p * r * E.card := by
    have hpt : ∀ Z ∈ K.powersetCard s,
        ((E ∩ indexedCovered S Z).card : ℝ) ≤
          ∑ x ∈ E, ∑ i ∈ K, if x ∈ S i ∧ i ∈ Z then (1 : ℝ) else 0 := by
      intro Z hZ
      have hZK := (mem_powersetCard.mp hZ).1
      have hsub : (E ∩ indexedCovered S Z).card ≤
          ∑ x ∈ E, ((K.filter fun i => x ∈ S i ∧ i ∈ Z).card) := by
        have h1' : (E ∩ indexedCovered S Z).card =
            ∑ x ∈ E, if x ∈ indexedCovered S Z then 1 else 0 := by
          rw [← sum_filter, card_eq_sum_ones]; rfl
        rw [h1']
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx
        · obtain ⟨i, hiZ, hxi⟩ := mem_indexedCovered.mp hx
          exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hZK hiZ, hxi, hiZ⟩⟩
        · exact Nat.zero_le _
      have hcast : ((E ∩ indexedCovered S Z).card : ℝ) ≤
          ∑ x ∈ E, ((K.filter fun i => x ∈ S i ∧ i ∈ Z).card : ℝ) := by exact_mod_cast hsub
      refine hcast.trans_eq (sum_congr rfl fun x _ => ?_)
      rw [sum_boole]
    calc ∑ Z ∈ K.powersetCard s, ((E ∩ indexedCovered S Z).card : ℝ)
        ≤ ∑ Z ∈ K.powersetCard s, ∑ x ∈ E, ∑ i ∈ K, if x ∈ S i ∧ i ∈ Z then (1 : ℝ) else 0 :=
          sum_le_sum hpt
      _ = ∑ x ∈ E, ∑ i ∈ K, ∑ Z ∈ K.powersetCard s, if x ∈ S i ∧ i ∈ Z then (1 : ℝ) else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ E, ∑ i ∈ K.filter (fun i => x ∈ S i), (Cns * p) := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun i hi => ?_
          by_cases hxi : x ∈ S i
          · simp only [hxi, true_and, ↓reduceIte]
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
              card_powersetCard_filter_mem hs hi, choose_ratio_one hs hsK]
            ring
          · simp [hxi]
      _ ≤ ∑ _x ∈ E, (r * (Cns * p)) := by
          refine sum_le_sum fun x _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hrx := hr x
          rw [indexedMultiplicity_eq_card_filter] at hrx
          exact_mod_cast hrx
      _ = Cns * p * r * E.card := by rw [sum_const, nsmul_eq_mul]; ring
  exact ⟨h1, h2⟩

private theorem exists_mem_ge_of_sum_ge {γ : Type*} {F : Finset γ} (hF : F.Nonempty)
    (f : γ → ℝ) {L : ℝ} (hsum : (F.card : ℝ) * L ≤ ∑ Z ∈ F, f Z) :
    ∃ Z ∈ F, L ≤ f Z := by
  by_contra hnot
  push Not at hnot
  have hlt : ∑ Z ∈ F, f Z < ∑ _Z ∈ F, L := sum_lt_sum_of_nonempty hF hnot
  rw [sum_const, nsmul_eq_mul] at hlt
  linarith

private theorem split_inter_sdiff {γ : Type*} [DecidableEq γ] (O K : Finset γ) :
    O = (O ∩ K) ∪ (O \ K) ∧ O.card = (O ∩ K).card + (O \ K).card := by
  have h1 : O = (O ∩ K) ∪ (O \ K) := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h2 : (O ∩ K).card + (O \ K).card = O.card := by
    rw [add_comm]; exact card_sdiff_add_card_inter O K
  exact ⟨h1, h2.symm⟩

omit [DecidableEq β] in
private theorem indexedMultiplicity_mono {S : β → Finset α} {K Ω : Finset β}
    (hsub : K ⊆ Ω) (x : α) :
    indexedMultiplicity S K x ≤ indexedMultiplicity S Ω x := by
  rw [indexedMultiplicity_eq_card_filter, indexedMultiplicity_eq_card_filter]
  exact card_le_card (filter_subset_filter _ hsub)

private theorem exists_opt_split (Ω K : Finset β) (k : ℕ) (f : Finset β → ℕ) :
    ∃ O, O ⊆ Ω ∧ O.card ≤ k ∧
      (Ω.powerset.filter fun J => J.card ≤ k).sup f = f O ∧
      O = (O ∩ K) ∪ (O \ K) ∧ O.card = (O ∩ K).card + (O \ K).card := by
  have hneF : (Ω.powerset.filter fun J => J.card ≤ k).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Ω, by simp⟩⟩
  obtain ⟨O, hOF, hOeq⟩ := exists_mem_eq_sup _ hneF f
  obtain ⟨hOΩ, hOk⟩ := mem_filter.mp hOF
  rw [mem_powerset] at hOΩ
  obtain ⟨hOsplit, hOcard_split⟩ := split_inter_sdiff O K
  exact ⟨O, hOΩ, hOk, hOeq, hOsplit, hOcard_split⟩

private theorem topK_rate_mul_r_le {s k r Kcard : ℕ} {ε : ℝ} (hε : 0 < ε) (hsk : s ≤ k)
    (hKr : (r : ℝ) * k / ε ≤ Kcard) (hKpos : (0 : ℝ) < Kcard) :
    ((s : ℝ) / Kcard) * r ≤ ε := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
  have hsle : (s : ℝ) ≤ k := by exact_mod_cast hsk
  have hKr' := (div_le_iff₀ hε).mp hKr
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- **Approximate Top-`K` Lemma for `Max Coverage`**: if `K ⊆ Ω` contains `#K` sets such that
every set outside `K` has size at most `c ≥ 1` times every set in `K` (e.g., geometric bucket
factor `c = 1 + ε_b` in Section 6.2), `(r * k : ℝ) / ε ≤ #K` (or `K = Ω`), and every element
appears in at most `r` sets of `Ω`, then
`((1 - ε) / c) * indexedMaxCoverage k S Ω ≤ indexedMaxCoverage k S K`. -/
theorem topK_mc_approx_kernel (S : β → Finset α) {Ω K : Finset β} {k r : ℕ} {ε c : ℝ}
    (hε : 0 < ε) (hc : 1 ≤ c) (hKsub : K ⊆ Ω)
    (hmult : ∀ x, indexedMultiplicity S Ω x ≤ r)
    (hlarge : ∀ i ∈ K, ∀ j ∈ Ω \ K, ((S j).card : ℝ) ≤ c * (S i).card)
    (hKsize : K = Ω ∨ ((r : ℝ) * k / ε ≤ K.card ∧ k ≤ K.card)) :
    ((1 - ε) / c) * (indexedMaxCoverage k S Ω : ℝ) ≤ indexedMaxCoverage k S K := by
  have hc_pos : 0 < c := by linarith
  by_cases h1e : 0 ≤ 1 - ε
  · rcases hKsize with rfl | ⟨hKr, hKk⟩
    · have hfrac : (1 - ε) / c ≤ 1 := (div_le_one hc_pos).mpr (by linarith)
      have hnn : 0 ≤ (indexedMaxCoverage k S K : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨O, hOΩ, hOk, hOeq, hOsplit, hOcard_split⟩ :=
        exists_opt_split Ω K k (fun I => (indexedCovered S I).card)
      rw [indexedMaxCoverage_eq_sup, hOeq]
      set O_in := O ∩ K
      set O_out := O \ K
      by_cases hout0 : O_out.card = 0
      · have hOe : O_out = ∅ := card_eq_zero.mp hout0
        have hOK : O ⊆ K := by rw [hOsplit, hOe, union_empty]; exact inter_subset_right
        have hleR : ((indexedCovered S O).card : ℝ) ≤ indexedMaxCoverage k S K := by
          exact_mod_cast le_indexedMaxCoverage hOK hOk
        have hfrac : (1 - ε) / c ≤ 1 := (div_le_one hc_pos).mpr (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) (indexedCovered S O).card]
      · have hs : 1 ≤ O_out.card := Nat.pos_of_ne_zero hout0
        have hsK : O_out.card ≤ K.card := le_trans (by omega) hKk
        set s := O_out.card
        set p : ℝ := (s : ℝ) / K.card
        have hKpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsK)
        have hpr : p * r ≤ ε := topK_rate_mul_r_le hε (by omega) hKr hKpos
        have hmultK : ∀ x, indexedMultiplicity S K x ≤ r := fun x =>
          (indexedMultiplicity_mono hKsub x).trans (hmult x)
        obtain ⟨havg_uc, havg_int⟩ :=
          powersetCard_avg_bounds S hmultK hs hsK (indexedCovered S O_in)
        have hsum_ge : ((indexedCovered S O_out).card : ℝ) ≤
            c * (p * ∑ i ∈ K, ((S i).card : ℝ)) := by
          have h1 : ∀ i ∈ K, ∀ j ∈ O_out, ((S j).card : ℝ) ≤ c * (S i).card := fun i hi j hj =>
            hlarge i hi j (mem_sdiff.mpr ⟨hOΩ (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
          have h2 : (K.card : ℝ) * ∑ j ∈ O_out, ((S j).card : ℝ) ≤
              c * ((s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ)) := by
            calc (K.card : ℝ) * ∑ j ∈ O_out, ((S j).card : ℝ)
                = ∑ _i ∈ K, ∑ j ∈ O_out, ((S j).card : ℝ) := by simp
              _ ≤ ∑ i ∈ K, ∑ _j ∈ O_out, (c * (S i).card) :=
                  sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj
              _ = ∑ i ∈ K, (s : ℝ) * (c * (S i).card) := by simp [s]
              _ = c * ((s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ)) := by
                  rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
          have hcov_out : ((indexedCovered S O_out).card : ℝ) ≤ ∑ j ∈ O_out, ((S j).card : ℝ) := by
            exact_mod_cast card_indexedCovered_le_sum_card S O_out
          have h3 : (K.card : ℝ) * (indexedCovered S O_out).card ≤
              c * ((s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ)) :=
            (mul_le_mul_of_nonneg_left hcov_out hKpos.le).trans h2
          have h4 : c * (p * ∑ i ∈ K, ((S i).card : ℝ)) =
              c * ((s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ)) / K.card := by
            simp only [p]; ring
          rw [h4, le_div_iff₀ hKpos]
          linarith
        set Cns : ℝ := (K.card.choose s : ℝ)
        have hCns_pos : 0 < Cns := Nat.cast_pos.mpr (Nat.choose_pos hsK)
        have hcov_pt : ∀ Z ∈ K.powersetCard s,
            ((indexedCovered S O_in).card : ℝ) + ((indexedUniquelyCovered S Z).card : ℝ) -
              ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) ≤
              ((indexedCovered S (O_in ∪ Z)).card : ℝ) := by
          intro Z _
          have hun : indexedCovered S (O_in ∪ Z) = indexedCovered S O_in ∪ indexedCovered S Z := by
            ext x
            simp only [mem_indexedCovered, mem_union]
            exact ⟨fun ⟨i, hi, hx⟩ => hi.elim (fun h => Or.inl ⟨i, h, hx⟩)
              (fun h => Or.inr ⟨i, h, hx⟩),
              fun h => h.elim (fun ⟨i, hi, hx⟩ => ⟨i, Or.inl hi, hx⟩)
              (fun ⟨i, hi, hx⟩ => ⟨i, Or.inr hi, hx⟩)⟩
          have huc_le : (indexedUniquelyCovered S Z).card ≤ (indexedCovered S Z).card :=
            card_le_card (indexedUniquelyCovered_subset_indexedCovered S Z)
          have hincl := card_union_add_card_inter (indexedCovered S O_in) (indexedCovered S Z)
          rw [hun]
          have h1 : (indexedCovered S O_in).card + (indexedUniquelyCovered S Z).card ≤
              (indexedCovered S O_in ∪ indexedCovered S Z).card +
                (indexedCovered S O_in ∩ indexedCovered S Z).card := by omega
          have h2 : ((indexedCovered S O_in).card : ℝ) + ((indexedUniquelyCovered S Z).card : ℝ) ≤
              ((indexedCovered S O_in ∪ indexedCovered S Z).card : ℝ) +
                ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) := by exact_mod_cast h1
          linarith
        have hsum_cov :
            Cns * (((1 - ε) / c) * ((indexedCovered S O).card : ℝ)) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedCovered S (O_in ∪ Z)).card : ℝ) := by
          have hOcov_le : ((indexedCovered S O).card : ℝ) ≤
              ((indexedCovered S O_in).card : ℝ) + ((indexedCovered S O_out).card : ℝ) := by
            have hun : indexedCovered S O = indexedCovered S O_in ∪ indexedCovered S O_out := by
              rw [hOsplit]
              ext x
              simp only [mem_indexedCovered, mem_union]
              exact ⟨fun ⟨i, hi, hx⟩ => hi.elim (fun h => Or.inl ⟨i, h, hx⟩)
                (fun h => Or.inr ⟨i, h, hx⟩),
                fun h => h.elim (fun ⟨i, hi, hx⟩ => ⟨i, Or.inl hi, hx⟩)
                (fun ⟨i, hi, hx⟩ => ⟨i, Or.inr hi, hx⟩)⟩
            rw [hun]
            exact_mod_cast card_union_le _ _
          have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hKpos.le
          have hsumS_nn : 0 ≤ ∑ i ∈ K, ((S i).card : ℝ) :=
            sum_nonneg fun _ _ => Nat.cast_nonneg _
          have h1 : Cns * ((1 - ε) / c) * ((indexedCovered S O_out).card : ℝ) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ) := by
            have h1rp : 1 - ε ≤ 1 - (r : ℝ) * p := by linarith
            have hdiv_ge : ((indexedCovered S O_out).card : ℝ) / c ≤
                p * ∑ i ∈ K, ((S i).card : ℝ) := (div_le_iff₀ hc_pos).mpr (by linarith)
            calc Cns * ((1 - ε) / c) * ((indexedCovered S O_out).card : ℝ)
                = Cns * (1 - ε) * (((indexedCovered S O_out).card : ℝ) / c) := by ring
              _ ≤ Cns * (1 - ε) * (p * ∑ i ∈ K, ((S i).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdiv_ge (mul_nonneg hCns_pos.le h1e)
              _ ≤ Cns * (1 - (r : ℝ) * p) * (p * ∑ i ∈ K, ((S i).card : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1rp hCns_pos.le) (mul_nonneg hp_nn hsumS_nn)
              _ = Cns * p * (1 - (r : ℝ) * p) * ∑ i ∈ K, ((S i).card : ℝ) := by ring
              _ ≤ _ := havg_uc
          have h2 : ∑ Z ∈ K.powersetCard s,
              ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) ≤
              Cns * ε * ((indexedCovered S O_in).card : ℝ) := by
            calc _ ≤ Cns * p * r * (indexedCovered S O_in).card := havg_int
              _ = Cns * (p * r) * (indexedCovered S O_in).card := by ring
              _ ≤ Cns * ε * (indexedCovered S O_in).card :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr hCns_pos.le)
                    (Nat.cast_nonneg _)
          have h3 : (∑ _Z ∈ K.powersetCard s, ((indexedCovered S O_in).card : ℝ)) +
              (∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ)) -
              (∑ Z ∈ K.powersetCard s, ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ)) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedCovered S (O_in ∪ Z)).card : ℝ) := by
            rw [← sum_add_distrib, ← sum_sub_distrib]
            exact sum_le_sum hcov_pt
          rw [sum_const, nsmul_eq_mul, card_powersetCard,
            show ((K.card.choose s : ℕ) : ℝ) = Cns from rfl] at h3
          have hdiv_le : (1 - ε) / c ≤ 1 - ε := div_le_self h1e hc
          have hOin_le : Cns * ((1 - ε) / c) * ((indexedCovered S O_in).card : ℝ) ≤
              Cns * (1 - ε) * ((indexedCovered S O_in).card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_le hCns_pos.le) (Nat.cast_nonneg _)
          have hO' : Cns * ((1 - ε) / c) * ((indexedCovered S O).card : ℝ) ≤
              Cns * ((1 - ε) / c) * ((indexedCovered S O_in).card : ℝ) +
                Cns * ((1 - ε) / c) * ((indexedCovered S O_out).card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hOcov_le
              (mul_nonneg hCns_pos.le (div_nonneg h1e hc_pos.le))
            linarith
          linarith
        have hPne : (K.powersetCard s).Nonempty := by
          rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hsK
        rw [show Cns = ((K.powersetCard s).card : ℝ) by rw [card_powersetCard]] at hsum_cov
        obtain ⟨Z, hZP, hZge⟩ := exists_mem_ge_of_sum_ge hPne
          (fun Z => ((indexedCovered S (O_in ∪ Z)).card : ℝ)) hsum_cov
        have hZK := (mem_powersetCard.mp hZP).1
        have hZs := (mem_powersetCard.mp hZP).2
        have hsubK : O_in ∪ Z ⊆ K := union_subset inter_subset_right hZK
        have hcardK : (O_in ∪ Z).card ≤ k := by
          calc (O_in ∪ Z).card ≤ O_in.card + Z.card := card_union_le _ _
            _ = O.card := by rw [hZs, hOcard_split]
            _ ≤ k := hOk
        exact hZge.trans (by exact_mod_cast le_indexedMaxCoverage hsubK hcardK)
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)

/-- **Top-`K` Lemma for `Max Coverage` (`main.tex:397-399`, Manurangsi generalization)**:
if `K ⊆ Ω` contains the top `#K` largest sets with `(r * k : ℝ) / ε ≤ #K` (or `K = Ω`) and every
element appears in at most `r` sets of `Ω`, then
`(1 - ε) * indexedMaxCoverage k S Ω ≤ indexedMaxCoverage k S K`. -/
theorem topK_mc_kernel (S : β → Finset α) {Ω K : Finset β} {k r : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hKsub : K ⊆ Ω)
    (hmult : ∀ x, indexedMultiplicity S Ω x ≤ r)
    (hlarge : ∀ i ∈ K, ∀ j ∈ Ω \ K, (S j).card ≤ (S i).card)
    (hKsize : K = Ω ∨ ((r : ℝ) * k / ε ≤ K.card ∧ k ≤ K.card)) :
    (1 - ε) * (indexedMaxCoverage k S Ω : ℝ) ≤ indexedMaxCoverage k S K := by
  simpa using topK_mc_approx_kernel S hε le_rfl hKsub hmult
    (fun i hi j hj => by simpa using (Nat.cast_le (α := ℝ)).mpr (hlarge i hi j hj)) hKsize

/-- **Top-`K` `(1/2 - ε)`-Kernel for `Max Unique Coverage` (`main.tex:454-456`)**: using only the
top `⌈r k / ε⌉` largest sets already achieves `(1/2 - ε) * opt` for `Max Unique Coverage`. -/
theorem topK_uc_half_kernel (S : β → Finset α) {Ω K : Finset β} {k r : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hKsub : K ⊆ Ω)
    (hmult : ∀ x, indexedMultiplicity S Ω x ≤ r)
    (hlarge : ∀ i ∈ K, ∀ j ∈ Ω \ K, (S j).card ≤ (S i).card)
    (hKsize : K = Ω ∨ ((r : ℝ) * k / ε ≤ K.card ∧ k ≤ K.card)) :
    (1 / 2 - ε) * (indexedMaxUniqueCoverage k S Ω : ℝ) ≤ indexedMaxUniqueCoverage k S K := by
  rcases hKsize with rfl | ⟨hKr, hKk⟩
  · have hnn : 0 ≤ (indexedMaxUniqueCoverage k S K : ℝ) := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨O, hOΩ, hOk, hOeq, hOsplit, hOcard_split⟩ :=
      exists_opt_split Ω K k (fun I => (indexedUniquelyCovered S I).card)
    rw [indexedMaxUniqueCoverage_eq_sup, hOeq]
    set O_in := O ∩ K
    set O_out := O \ K
    have hin_le : ((indexedUniquelyCovered S O_in).card : ℝ) ≤ indexedMaxUniqueCoverage k S K := by
      exact_mod_cast le_indexedMaxUniqueCoverage (I := O_in) inter_subset_right (by omega)
    by_cases hout0 : O_out.card = 0
    · have hOe : O_out = ∅ := card_eq_zero.mp hout0
      have hOeq' : O = O_in := by rw [hOsplit, hOe, union_empty]
      rw [hOeq']
      nlinarith [Nat.cast_nonneg (α := ℝ) (indexedUniquelyCovered S O_in).card]
    · have hs : 1 ≤ O_out.card := Nat.pos_of_ne_zero hout0
      have hsK : O_out.card ≤ K.card := le_trans (by omega) hKk
      set s := O_out.card
      set p : ℝ := (s : ℝ) / K.card
      have hKpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsK)
      have hpr : p * r ≤ ε := topK_rate_mul_r_le hε (by omega) hKr hKpos
      have hmultK : ∀ x, indexedMultiplicity S K x ≤ r := fun x =>
        (indexedMultiplicity_mono hKsub x).trans (hmult x)
      obtain ⟨havg_uc, _⟩ := powersetCard_avg_bounds S hmultK hs hsK ∅
      have hsum_ge : ((indexedUniquelyCovered S O_out).card : ℝ) ≤
          p * ∑ i ∈ K, ((S i).card : ℝ) := by
        have h1 : ∀ i ∈ K, ∀ j ∈ O_out, (S j).card ≤ (S i).card := fun i hi j hj =>
          hlarge i hi j (mem_sdiff.mpr ⟨hOΩ (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
        have h2 : K.card * ∑ j ∈ O_out, (S j).card ≤ s * ∑ i ∈ K, (S i).card := by
          calc K.card * ∑ j ∈ O_out, (S j).card
              = ∑ _i ∈ K, ∑ j ∈ O_out, (S j).card := by simp
            _ ≤ ∑ i ∈ K, ∑ _j ∈ O_out, (S i).card :=
                sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj
            _ = ∑ i ∈ K, s * (S i).card := by simp [s]
            _ = s * ∑ i ∈ K, (S i).card := (mul_sum K _ s).symm
        have huc_out : (indexedUniquelyCovered S O_out).card ≤ ∑ j ∈ O_out, (S j).card :=
          (card_le_card (indexedUniquelyCovered_subset_indexedCovered S O_out)).trans
            (card_indexedCovered_le_sum_card S O_out)
        have h3 : (K.card : ℝ) * (indexedUniquelyCovered S O_out).card ≤
            (s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left K.card huc_out).trans h2
        rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]
        linarith
      set Cns : ℝ := (K.card.choose s : ℝ)
      have hCns_pos : 0 < Cns := Nat.cast_pos.mpr (Nat.choose_pos hsK)
      have hPne : (K.powersetCard s).Nonempty := by
        rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hsK
      have hout_le : (1 - ε) * ((indexedUniquelyCovered S O_out).card : ℝ) ≤
          indexedMaxUniqueCoverage k S K := by
        have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hKpos.le
        have hsumS_nn : 0 ≤ ∑ i ∈ K, ((S i).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
        by_cases h1e : 0 ≤ 1 - ε
        · have hsum_z : ((K.powersetCard s).card : ℝ) *
              ((1 - ε) * ((indexedUniquelyCovered S O_out).card : ℝ)) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ) := by
            rw [card_powersetCard]
            calc Cns * ((1 - ε) * ((indexedUniquelyCovered S O_out).card : ℝ))
                ≤ Cns * ((1 - ε) * (p * ∑ i ∈ K, ((S i).card : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge h1e) hCns_pos.le
              _ ≤ Cns * ((1 - (r : ℝ) * p) * (p * ∑ i ∈ K, ((S i).card : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hp_nn hsumS_nn))
                    hCns_pos.le
              _ = Cns * p * (1 - (r : ℝ) * p) * ∑ i ∈ K, ((S i).card : ℝ) := by ring
              _ ≤ _ := havg_uc
          obtain ⟨Z, hZP, hZge⟩ := exists_mem_ge_of_sum_ge hPne
            (fun Z => ((indexedUniquelyCovered S Z).card : ℝ)) hsum_z
          have hZK := (mem_powersetCard.mp hZP).1
          have hZs := (mem_powersetCard.mp hZP).2
          exact hZge.trans (by exact_mod_cast le_indexedMaxUniqueCoverage hZK (by omega))
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
            (Nat.cast_nonneg _)
      have hOuc_le : ((indexedUniquelyCovered S O).card : ℝ) ≤
          ((indexedUniquelyCovered S O_in).card : ℝ) +
            ((indexedUniquelyCovered S O_out).card : ℝ) := by
        have hsub : indexedUniquelyCovered S O ⊆
            indexedUniquelyCovered S O_in ∪ indexedUniquelyCovered S O_out := by
          rw [hOsplit]; exact indexedUniquelyCovered_union_subset S O_in O_out
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      by_cases hhalf : 0 ≤ 1 / 2 - ε
      · have h0in : 0 ≤ ((indexedUniquelyCovered S O_in).card : ℝ) := Nat.cast_nonneg _
        have h0out : 0 ≤ ((indexedUniquelyCovered S O_out).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
          (Nat.cast_nonneg _)

/-- **Top-`K` `(1 - ε)`-Kernel for `Max Unique Coverage`**: if `K ⊆ Ω` contains the top `#K`
largest sets with `4 * k ^ 2 * r / ε ≤ #K` (or `K = Ω`) and every element appears in at most `r`
sets of `Ω`, then `(1 - ε) * indexedMaxUniqueCoverage k S Ω ≤ indexedMaxUniqueCoverage k S K`. -/
theorem topK_uc_kernel (S : β → Finset α) {Ω K : Finset β} {k r : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hKsub : K ⊆ Ω)
    (hmult : ∀ x, indexedMultiplicity S Ω x ≤ r)
    (hlarge : ∀ i ∈ K, ∀ j ∈ Ω \ K, (S j).card ≤ (S i).card)
    (hKsize : K = Ω ∨ (4 * (k : ℝ) ^ 2 * r / ε ≤ K.card ∧ k ≤ K.card)) :
    (1 - ε) * (indexedMaxUniqueCoverage k S Ω : ℝ) ≤ indexedMaxUniqueCoverage k S K := by
  rcases hKsize with rfl | ⟨hKr, hKk⟩
  · have hnn : 0 ≤ (indexedMaxUniqueCoverage k S K : ℝ) := Nat.cast_nonneg _
    nlinarith
  · by_cases hk0 : k = 0
    · subst hk0; simp [indexedMaxUniqueCoverage_zero]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨O, hOΩ, hOk, hOeq, hOsplit, hOcard_split⟩ :=
      exists_opt_split Ω K k (fun I => (indexedUniquelyCovered S I).card)
    set opt := (indexedUniquelyCovered S O).card
    rw [indexedMaxUniqueCoverage_eq_sup, hOeq]
    set O_in := O ∩ K
    set O_out := O \ K
    by_cases hout0 : O_out.card = 0
    · have hOe : O_out = ∅ := card_eq_zero.mp hout0
      have hOK : O ⊆ K := by rw [hOsplit, hOe, union_empty]; exact inter_subset_right
      have hle : ((indexedUniquelyCovered S O).card : ℝ) ≤ indexedMaxUniqueCoverage k S K := by
        exact_mod_cast le_indexedMaxUniqueCoverage hOK hOk
      nlinarith [Nat.cast_nonneg (α := ℝ) opt]
    · have hs : 1 ≤ O_out.card := Nat.pos_of_ne_zero hout0
      have hsK : O_out.card ≤ K.card := le_trans (by omega) hKk
      set s := O_out.card
      set p : ℝ := (s : ℝ) / K.card
      have hKpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsK)
      have hprk : 4 * (k : ℝ) * r * p ≤ ε := by
        rw [show 4 * (k : ℝ) * r * p = (4 * (k : ℝ) * r * s) / K.card by ring,
          div_le_iff₀ hKpos]
        have hsle : (s : ℝ) ≤ k := by exact_mod_cast (by omega : s ≤ k)
        have hKr' := (div_le_iff₀ hε).mp hKr
        have h1 : 4 * (k : ℝ) * r * s ≤ 4 * (k : ℝ) ^ 2 * r := by
          have : 0 ≤ 4 * (k : ℝ) * r := by positivity
          nlinarith
        nlinarith
      have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hKpos.le
      have hpr : (r : ℝ) * p ≤ ε / 4 := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        have hrp_nn : 0 ≤ (r : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp_nn
        nlinarith
      have hmultK : ∀ x, indexedMultiplicity S K x ≤ r := fun x =>
        (indexedMultiplicity_mono hKsub x).trans (hmult x)
      obtain ⟨havg_uc, havg_int⟩ := powersetCard_avg_bounds S hmultK hs hsK (indexedCovered S O_in)
      have hsum_ge : ((indexedUniquelyCovered S O_out).card : ℝ) ≤
          p * ∑ i ∈ K, ((S i).card : ℝ) := by
        have h1 : ∀ i ∈ K, ∀ j ∈ O_out, (S j).card ≤ (S i).card := fun i hi j hj =>
          hlarge i hi j (mem_sdiff.mpr ⟨hOΩ (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
        have h2 : K.card * ∑ j ∈ O_out, (S j).card ≤ s * ∑ i ∈ K, (S i).card := by
          calc K.card * ∑ j ∈ O_out, (S j).card
              = ∑ _i ∈ K, ∑ j ∈ O_out, (S j).card := by simp
            _ ≤ ∑ i ∈ K, ∑ _j ∈ O_out, (S i).card :=
                sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj
            _ = ∑ i ∈ K, s * (S i).card := by simp [s]
            _ = s * ∑ i ∈ K, (S i).card := (mul_sum K _ s).symm
        have huc_out : (indexedUniquelyCovered S O_out).card ≤ ∑ j ∈ O_out, (S j).card :=
          (card_le_card (indexedUniquelyCovered_subset_indexedCovered S O_out)).trans
            (card_indexedCovered_le_sum_card S O_out)
        have h3 : (K.card : ℝ) * (indexedUniquelyCovered S O_out).card ≤
            (s : ℝ) * ∑ i ∈ K, ((S i).card : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left K.card huc_out).trans h2
        rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]
        linarith
      have hcov_in_le : (indexedCovered S O_in).card ≤ k * opt := by
        have hper_i : ∀ i ∈ O_in, (S i).card ≤ opt := by
          intro i hi
          have hiΩ : i ∈ Ω := hOΩ (mem_inter.mp hi).1
          have h1 := le_indexedMaxUniqueCoverage (k := k) (S := S) (Ω := Ω) (I := {i})
            (singleton_subset_iff.mpr hiΩ) (by simpa using hk_pos)
          rw [indexedUniquelyCovered_singleton, indexedMaxUniqueCoverage_eq_sup, hOeq] at h1
          exact h1
        calc (indexedCovered S O_in).card ≤ ∑ i ∈ O_in, (S i).card :=
              card_indexedCovered_le_sum_card S O_in
          _ ≤ ∑ _i ∈ O_in, opt := sum_le_sum hper_i
          _ = O_in.card * opt := by simp
          _ ≤ k * opt := Nat.mul_le_mul_right opt (by omega)
      set Cns : ℝ := (K.card.choose s : ℝ)
      have hCns_pos : 0 < Cns := Nat.cast_pos.mpr (Nat.choose_pos hsK)
      have hsum_uc :
          Cns * ((1 - ε) * (opt : ℝ)) ≤
            ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S (O_in ∪ Z)).card : ℝ) := by
        by_cases h1e : 0 ≤ 1 - ε
        · have hOuc_le : (opt : ℝ) ≤ ((indexedUniquelyCovered S O_in).card : ℝ) +
              ((indexedUniquelyCovered S O_out).card : ℝ) := by
            have hsub : indexedUniquelyCovered S O ⊆
                indexedUniquelyCovered S O_in ∪ indexedUniquelyCovered S O_out := by
              rw [hOsplit]; exact indexedUniquelyCovered_union_subset S O_in O_out
            exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
          have hsumS_nn : 0 ≤ ∑ i ∈ K, ((S i).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
          have h1 : Cns * (1 - ε / 4) * ((indexedUniquelyCovered S O_out).card : ℝ) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ) := by
            have h14 : 0 ≤ 1 - ε / 4 := by linarith
            calc Cns * (1 - ε / 4) * ((indexedUniquelyCovered S O_out).card : ℝ)
                ≤ Cns * (1 - ε / 4) * (p * ∑ i ∈ K, ((S i).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hCns_pos.le h14)
              _ ≤ Cns * (1 - (r : ℝ) * p) * (p * ∑ i ∈ K, ((S i).card : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by linarith) hCns_pos.le)
                    (mul_nonneg hp_nn hsumS_nn)
              _ = Cns * p * (1 - (r : ℝ) * p) * ∑ i ∈ K, ((S i).card : ℝ) := by ring
              _ ≤ _ := havg_uc
          have h2 : 2 * ∑ Z ∈ K.powersetCard s,
              ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) ≤
              Cns * (ε / 2) * (opt : ℝ) := by
            have hcinR : ((indexedCovered S O_in).card : ℝ) ≤ (k : ℝ) * opt := by
              exact_mod_cast hcov_in_le
            have hCpr_nn : 0 ≤ Cns * p * r :=
              mul_nonneg (mul_nonneg hCns_pos.le hp_nn) (Nat.cast_nonneg _)
            calc 2 * ∑ Z ∈ K.powersetCard s,
                    ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ)
                ≤ 2 * (Cns * p * r * (indexedCovered S O_in).card) :=
                  mul_le_mul_of_nonneg_left havg_int (by norm_num)
              _ ≤ 2 * (Cns * p * r * ((k : ℝ) * opt)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcinR hCpr_nn) (by norm_num)
              _ = Cns * ((4 * (k : ℝ) * r * p) / 2) * opt := by ring
              _ ≤ Cns * (ε / 2) * opt :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by linarith) hCns_pos.le) (Nat.cast_nonneg _)
          have hpt : ∀ Z ∈ K.powersetCard s,
              ((indexedUniquelyCovered S O_in).card : ℝ) + ((indexedUniquelyCovered S Z).card : ℝ) -
                2 * ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) ≤
                ((indexedUniquelyCovered S (O_in ∪ Z)).card : ℝ) := by
            intro Z _
            have hnat := card_indexedUniquelyCovered_union_ge S O_in Z
            have hreal : ((indexedUniquelyCovered S O_in).card : ℝ) +
                ((indexedUniquelyCovered S Z).card : ℝ) ≤
                ((indexedUniquelyCovered S (O_in ∪ Z)).card : ℝ) +
                  2 * ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ) := by
              exact_mod_cast hnat
            linarith
          have h3 : (∑ _Z ∈ K.powersetCard s, ((indexedUniquelyCovered S O_in).card : ℝ)) +
              (∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S Z).card : ℝ)) -
              2 * (∑ Z ∈ K.powersetCard s,
                ((indexedCovered S O_in ∩ indexedCovered S Z).card : ℝ)) ≤
              ∑ Z ∈ K.powersetCard s, ((indexedUniquelyCovered S (O_in ∪ Z)).card : ℝ) := by
            rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            exact sum_le_sum hpt
          rw [sum_const, nsmul_eq_mul, card_powersetCard,
            show ((K.card.choose s : ℕ) : ℝ) = Cns from rfl] at h3
          have h0in : 0 ≤ ((indexedUniquelyCovered S O_in).card : ℝ) := Nat.cast_nonneg _
          have h0opt : 0 ≤ (opt : ℝ) := Nat.cast_nonneg _
          have hO' : Cns * (1 - ε / 4) * (opt : ℝ) ≤
              Cns * (1 - ε / 4) * ((indexedUniquelyCovered S O_in).card : ℝ) +
                Cns * (1 - ε / 4) * ((indexedUniquelyCovered S O_out).card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hOuc_le
              (mul_nonneg hCns_pos.le (by linarith : 0 ≤ 1 - ε / 4))
            linarith
          have hin_ge : Cns * (1 - ε / 4) * ((indexedUniquelyCovered S O_in).card : ℝ) ≤
              Cns * ((indexedUniquelyCovered S O_in).card : ℝ) := by
            have := mul_nonneg (mul_nonneg hCns_pos.le hε.le) h0in
            linarith
          have heps_opt : Cns * (1 - ε) * (opt : ℝ) ≤
              Cns * (1 - ε / 4) * (opt : ℝ) - Cns * (ε / 2) * (opt : ℝ) := by
            have := mul_nonneg (mul_nonneg hCns_pos.le hε.le) h0opt
            linarith
          linarith
        · exact (mul_nonpos_of_nonneg_of_nonpos hCns_pos.le
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))).trans
            (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hPne : (K.powersetCard s).Nonempty := by
        rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hsK
      rw [show Cns = ((K.powersetCard s).card : ℝ) by rw [card_powersetCard]] at hsum_uc
      obtain ⟨Z, hZP, hZge⟩ := exists_mem_ge_of_sum_ge hPne
        (fun Z => ((indexedUniquelyCovered S (O_in ∪ Z)).card : ℝ)) hsum_uc
      have hZK := (mem_powersetCard.mp hZP).1
      have hZs := (mem_powersetCard.mp hZP).2
      have hsubK : O_in ∪ Z ⊆ K := union_subset inter_subset_right hZK
      have hcardK : (O_in ∪ Z).card ≤ k := by
        calc (O_in ∪ Z).card ≤ O_in.card + Z.card := card_union_le _ _
          _ = O.card := by rw [hZs, hOcard_split]
          _ ≤ k := hOk
      exact hZge.trans (by exact_mod_cast le_indexedMaxUniqueCoverage hsubK hcardK)

end TopKKernels

/-! ### Generic Streaming Top-`L` Maintainer & Multiplicity Helpers -/

section TopKMaintainer

/-- State of a streaming top-`L` item maintainer storing `(count_seen, kept_items)`, where each
kept item carries its stream index `i : ℕ`, weight `w : ℕ`, and payload `v : γ`. -/
abbrev TopKState (γ : Type*) : Type _ :=
  ℕ × Finset (ℕ × ℕ × γ)

/-- One-step update of the top-`L` maintainer: insert `(cnt, w, v)`, and if more than `L` items are
stored, evict an item of minimum weight. -/
noncomputable def topKStep {γ : Type*} [DecidableEq γ] (L : ℕ) (st : TopKState γ) (w : ℕ)
    (v : γ) : TopKState γ :=
  let K' := insert (st.1, w, v) st.2
  if K'.card ≤ L then (st.1 + 1, K')
  else
    have hne : K'.Nonempty := insert_nonempty _ _
    let pmin := Classical.choose (exists_min_image K' (fun p => p.2.1) hne)
    (st.1 + 1, K'.erase pmin)

/-- Run the top-`L` maintainer over a stream of `(weight, payload)` items. -/
noncomputable def topKMaintain {γ : Type*} [DecidableEq γ] (L : ℕ) (items : List (ℕ × γ)) :
    TopKState γ :=
  items.foldl (fun st x => topKStep L st x.1 x.2) (0, ∅)

/-- `topKMaintain` on the empty list returns `(0, ∅)`. -/
theorem topKMaintain_nil {γ : Type*} [DecidableEq γ] (L : ℕ) :
    topKMaintain (γ := γ) L [] = (0, ∅) := by
  rw [topKMaintain]; rfl

/-- `topKMaintain` on `xs ++ [(w, v)]` advances one `topKStep`. -/
theorem topKMaintain_append_singleton {γ : Type*} [DecidableEq γ] (L : ℕ)
    (xs : List (ℕ × γ)) (w : ℕ) (v : γ) :
    topKMaintain L (xs ++ [(w, v)]) = topKStep L (topKMaintain L xs) w v := by
  simp [topKMaintain, List.foldl_append]

/-- Full invariant of `topKMaintain`: after processing `items`,
1. `st.1 = items.length`;
2. every stored triple `(i, w, v)` satisfies `i < items.length` and `(w, v) = items[i]`;
3. stored triples have distinct indices (so `#(st.2.image Prod.fst) = #st.2`);
4. `#st.2 = min L items.length`;
5. every stored item has weight `≥` every evicted item's weight. -/
theorem topKMaintain_spec {γ : Type*} [DecidableEq γ] (L : ℕ) (items : List (ℕ × γ)) :
    let st := topKMaintain L items
    st.1 = items.length ∧
    (∀ p ∈ st.2, ∃ h : p.1 < items.length, p.2 = items[p.1]'h) ∧
    (st.2.image Prod.fst).card = st.2.card ∧
    st.2.card = min L items.length ∧
    (∀ p ∈ st.2, ∀ (i : ℕ) (hi : i < items.length),
      i ∉ st.2.image Prod.fst → (items[i]'hi).1 ≤ p.2.1) := by
  induction items using List.reverseRecOn with
  | nil => simp [topKMaintain]
  | append_singleton xs x ih =>
    rcases x with ⟨w, v⟩
    rcases ih with ⟨hlen, hmem, hinj, hcard, hmax⟩
    have hstep : topKMaintain L (xs ++ [(w, v)]) = topKStep L (topKMaintain L xs) w v := by
      simp [topKMaintain, List.foldl_append]
    set st := topKMaintain L xs
    let K' := insert (st.1, w, v) st.2
    have hnotmem : (st.1, w, v) ∉ st.2 := fun h => by
      obtain ⟨hlt, _⟩ := hmem _ h
      omega
    have hnotfst : st.1 ∉ st.2.image Prod.fst := fun h => by
      obtain ⟨p, hp, hp1⟩ := mem_image.mp h
      obtain ⟨hlt, _⟩ := hmem p hp
      omega
    have hK'card : K'.card = st.2.card + 1 := card_insert_of_notMem hnotmem
    have hK'mem : ∀ p ∈ K', ∃ h : p.1 < (xs ++ [(w, v)]).length, p.2 = (xs ++ [(w, v)])[p.1]'h := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hpst
      · refine ⟨by simp [hlen], ?_⟩
        simp [hlen]
      · obtain ⟨hlt, heq⟩ := hmem p hpst
        refine ⟨by simp; omega, ?_⟩
        rw [List.getElem_append_left hlt]; exact heq
    have hK'inj : (K'.image Prod.fst).card = K'.card := by
      rw [image_insert, card_insert_of_notMem hnotfst, hinj, hK'card]
    rw [hstep, topKStep]
    dsimp only
    split_ifs with hle
    · change st.1 + 1 = (xs ++ [(w, v)]).length ∧
        (∀ p ∈ K', ∃ h : p.1 < (xs ++ [(w, v)]).length, p.2 = (xs ++ [(w, v)])[p.1]'h) ∧
        (K'.image Prod.fst).card = K'.card ∧
        K'.card = min L (xs ++ [(w, v)]).length ∧
        (∀ p ∈ K', ∀ (i : ℕ) (hi : i < (xs ++ [(w, v)]).length),
          i ∉ K'.image Prod.fst → ((xs ++ [(w, v)])[i]'hi).1 ≤ p.2.1)
      have hK'card_eq : K'.card = min L (xs ++ [(w, v)]).length := by
        simp only [List.length_append, List.length_singleton]
        rw [hK'card, hcard] at hle ⊢
        omega
      refine ⟨by simp [hlen], hK'mem, hK'inj, hK'card_eq, ?_⟩
      intro p _ i hi hnotin
      exfalso
      have hK'eq : K'.image Prod.fst = range (xs.length + 1) := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro j hj
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
          obtain ⟨hlt, _⟩ := hK'mem q hq
          simp only [List.length_append, List.length_singleton] at hlt
          exact mem_range.mpr hlt
        · rw [hK'inj, hK'card, hcard, card_range]
          omega
      simp only [List.length_append, List.length_singleton] at hi
      exact hnotin (hK'eq ▸ mem_range.mpr hi)
    · set pmin := Classical.choose (exists_min_image K' (fun p => p.2.1) (insert_nonempty _ _))
      have hpmin_spec := Classical.choose_spec
        (exists_min_image K' (fun p => p.2.1) (insert_nonempty _ _))
      have hpmin_mem : pmin ∈ K' := hpmin_spec.1
      have hpmin_le : ∀ q ∈ K', pmin.2.1 ≤ q.2.1 := hpmin_spec.2
      have hinj_er : ((K'.erase pmin).image Prod.fst).card = (K'.erase pmin).card := by
        have hsub : (K'.erase pmin).image Prod.fst = (K'.image Prod.fst).erase pmin.1 := by
          ext j
          simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨q, ⟨hqne, hqK'⟩, rfl⟩
            refine ⟨fun hq1 => hqne ?_, q, hqK', rfl⟩
            have hcard_eq : Set.InjOn Prod.fst (K' : Set (ℕ × ℕ × γ)) :=
              Finset.injOn_of_card_image_eq hK'inj
            exact hcard_eq hqK' hpmin_mem hq1
          · rintro ⟨hjne, q, hqK', rfl⟩
            exact ⟨q, ⟨fun h => hjne (congrArg Prod.fst h), hqK'⟩, rfl⟩
        rw [hsub, card_erase_of_mem (mem_image_of_mem Prod.fst hpmin_mem),
          card_erase_of_mem hpmin_mem, hK'inj]
      change st.1 + 1 = (xs ++ [(w, v)]).length ∧
        (∀ p ∈ K'.erase pmin, ∃ h : p.1 < (xs ++ [(w, v)]).length, p.2 = (xs ++ [(w, v)])[p.1]'h) ∧
        ((K'.erase pmin).image Prod.fst).card = (K'.erase pmin).card ∧
        (K'.erase pmin).card = min L (xs ++ [(w, v)]).length ∧
        (∀ p ∈ K'.erase pmin, ∀ (i : ℕ) (hi : i < (xs ++ [(w, v)]).length),
          i ∉ (K'.erase pmin).image Prod.fst → ((xs ++ [(w, v)])[i]'hi).1 ≤ p.2.1)
      have hcard_er : (K'.erase pmin).card = min L (xs ++ [(w, v)]).length := by
        rw [card_erase_of_mem hpmin_mem, hK'card, hcard]
        simp only [List.length_append, List.length_singleton]
        rw [hK'card, hcard] at hle
        omega
      refine ⟨by simp [hlen], fun p hp => hK'mem p (mem_of_mem_erase hp), hinj_er, hcard_er, ?_⟩
      intro p hp i hi hnotin
      have hpK' : p ∈ K' := mem_of_mem_erase hp
      by_cases hip : i = pmin.1
      · subst hip
        obtain ⟨hlt, heq⟩ := hK'mem pmin hpmin_mem
        have hget : (xs ++ [(w, v)])[pmin.1]'hi = pmin.2 := heq.symm
        rw [hget]
        exact hpmin_le p hpK'
      · have hi_lt : i < xs.length := by
          simp only [List.length_append, List.length_singleton] at hi
          by_contra hge
          have hieq : i = xs.length := by omega
          have hnew_mem : (st.1, w, v) ∈ K'.erase pmin :=
            mem_erase.mpr ⟨fun h => hip (by rw [hieq, ← hlen]; exact congrArg Prod.fst h),
              mem_insert_self _ _⟩
          exact hnotin (mem_image.mpr ⟨(st.1, w, v), hnew_mem, by rw [hlen, hieq]⟩)
        have hi_not_st : i ∉ st.2.image Prod.fst := by
          intro hmem_st
          obtain ⟨q, hqst, rfl⟩ := mem_image.mp hmem_st
          have hqne : q ≠ pmin := fun h => hip (congrArg Prod.fst h)
          exact hnotin (mem_image.mpr ⟨q, mem_erase.mpr ⟨hqne, mem_insert_of_mem hqst⟩, rfl⟩)
        rw [List.getElem_append_left hi_lt]
        rcases mem_insert.mp hpmin_mem with hpmin_new | hpmin_st
        · have hp_st : p ∈ st.2 := by
            rcases mem_insert.mp hpK' with rfl | hpst
            · exact False.elim ((ne_of_mem_erase hp) hpmin_new.symm)
            · exact hpst
          exact hmax p hp_st i hi_lt hi_not_st
        · exact (hmax pmin hpmin_st i hi_lt hi_not_st).trans (hpmin_le p hpK')

/-- On any stream `s` satisfying `StreamMultLE r s`, the indexed multiplicity of
`fun i => s.getD i ∅` over `range s.length` is at most `r`. -/
theorem indexedMultiplicity_stream_le {α : Type*} [DecidableEq α] {r : ℕ} {s : List (Finset α)}
    (hs : StreamMultLE r s) (x : α) :
    indexedMultiplicity (fun i => s.getD i ∅) (range s.length) x ≤ r := by
  have hcount : ∀ l : List (Finset α),
      ((range l.length).filter fun i => x ∈ l.getD i ∅).card =
        l.countP fun S => decide (x ∈ S) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton xs S ih =>
      rw [List.length_append, List.length_singleton, range_add_one, filter_insert,
        List.countP_append, List.countP_singleton]
      have hfil : ((range xs.length).filter fun i => x ∈ (xs ++ [S]).getD i ∅) =
          (range xs.length).filter fun i => x ∈ xs.getD i ∅ := by
        refine filter_congr fun i hi => ?_
        have hlt := mem_range.mp hi
        rw [getD_eq_getElem_of_lt _ _ (by simp; omega), getD_eq_getElem_of_lt _ _ hlt,
          List.getElem_append_left hlt]
      have hlast : (xs ++ [S]).getD xs.length ∅ = S := by
        rw [getD_eq_getElem_of_lt _ _ (by simp)]; simp
      rw [hlast]
      by_cases hxS : x ∈ S
      · rw [ite_eq_left hxS, card_insert_of_notMem (by simp), hfil, ih, decide_eq_true hxS]
        simp
      · rw [ite_eq_right hxS, hfil, ih, decide_eq_false hxS]
        simp
  rw [indexedMultiplicity_eq_card_filter, hcount s]
  exact hs x

/-- Intersecting every set in an indexed family with a subset `U'` can only decrease
multiplicity. -/
theorem indexedMultiplicity_inter_le {β α : Type*} [DecidableEq α]
    (S : β → Finset α) (Ω : Finset β) (U' : Finset α) (x : α) :
    indexedMultiplicity (fun i => S i ∩ U') Ω x ≤ indexedMultiplicity S Ω x := by
  rw [indexedMultiplicity_eq_card_filter, indexedMultiplicity_eq_card_filter]
  exact card_le_card fun i hi => by
    obtain ⟨hiΩ, hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiΩ, (mem_inter.mp hx).1⟩

/-- The image of `range s.length` under `fun i => s.getD i ∅` is `s.toFinset`. -/
theorem image_range_getD_eq_toFinset {α : Type*} [DecidableEq α] (s : List (Finset α)) :
    (Finset.range s.length).image (fun i => s.getD i ∅) = s.toFinset := by
  ext T
  simp only [mem_image, mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [getD_eq_getElem_of_lt _ _ hi]
    exact List.getElem_mem hi
  · intro hT
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
    exact ⟨i, hi, getD_eq_getElem_of_lt _ _ hi⟩

end TopKMaintainer

end Papers.arxiv_2102_08476
