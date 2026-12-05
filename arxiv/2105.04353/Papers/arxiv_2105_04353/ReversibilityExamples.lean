/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04353.ReducedReversibility

import Mathlib.Tactic.FinCases

/-!
# Section 5 Counterexamples and Sharpness Examples for Reduced Reversibility

Lean 4 formalization under standard Lean axioms of all four Section 5 examples illustrating the
non-necessity and hypothesis sharpness of Theorem 5.1 (``, lines 783–829) of
Linard Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`).

## Main declarations

* **Example 5.2 (three-cycle)**: `ReactionNetwork.threeCycleRN`, `ReactionNetwork.threeCycleFast`,
  `ReactionNetwork.isReactionNetwork_threeCycleRN`, `ReactionNetwork.isIntermediate_threeCycleRN`,
  `ReactionNetwork.isEliminable_threeCycleRN`, `ReactionNetwork.nonTouching_threeCycleRN`,
  `ReactionNetwork.reducedRN_threeCycleRN`,
  `ReactionNetwork.isReversibleSet_reducedRN_threeCycleRN`,
  `ReactionNetwork.not_isWeaklyReversibleSet_nonTouching_threeCycleRN`,
  `ReactionNetwork.not_isReversibleSet_nonTouching_threeCycleRN`,
  `ReactionNetwork.rinvSet_productTouching_diff_threeCycleRN`,
  `ReactionNetwork.fast_diff_productTouching_threeCycleRN`,
  `ReactionNetwork.not_isBalancedFastSet_threeCycleRN`.
* **Example 5.3 (four-step cycle)**: `ReactionNetwork.fourStepCycleRN`,
  `ReactionNetwork.fourStepCycleFast`, `ReactionNetwork.isReactionNetwork_fourStepCycleRN`,
  `ReactionNetwork.isNonInteracting_fourStepCycleRN`,
  `ReactionNetwork.isEliminable_fourStepCycleRN`, `ReactionNetwork.nonTouching_fourStepCycleRN`,
  `ReactionNetwork.reducedRN_fourStepCycleRN`,
  `ReactionNetwork.isReversibleSet_reducedRN_fourStepCycleRN`,
  `ReactionNetwork.not_isReversibleSet_nonTouching_fourStepCycleRN`,
  `ReactionNetwork.rinvSet_productTouching_diff_fourStepCycleRN`,
  `ReactionNetwork.fast_inter_reactantTouching_diff_fourStepCycleRN`,
  `ReactionNetwork.rinvSet_ne_fast_diff_fourStepCycleRN`,
  `ReactionNetwork.not_isBalancedFastSet_fourStepCycleRN`,
  `ReactionNetwork.mem_rinvSet_diff_fourStepCycleRN`,
  `ReactionNetwork.notMem_rcl_union_rcl_fourStepCycleRN`,
  `ReactionNetwork.not_exists_isEssentialSet_union_fourStepCycleRN`,
  `ReactionNetwork.not_exists_isWeaklyReversibleSet_union_fourStepCycleRN`.
* **Example 5.4 (six-step weakly reversible network)**: `ReactionNetwork.weakRevSixStepRN`,
  `ReactionNetwork.isReactionNetwork_weakRevSixStepRN`,
  `ReactionNetwork.isNonInteracting_weakRevSixStepRN`,
  `ReactionNetwork.isEliminable_weakRevSixStepRN`,
  `ReactionNetwork.diff_union_reactantTouching_weakRevSixStepRN`,
  `ReactionNetwork.productTouching_diff_union_reactantTouching_weakRevSixStepRN`,
  `ReactionNetwork.isWeaklyReversibleSet_weakRevSixStepRN`,
  `ReactionNetwork.reducedRN_weakRevSixStepRN`,
  `ReactionNetwork.not_isWeaklyReversibleSet_reducedRN_weakRevSixStepRN`.
* **Example 5.5 (interacting species pair)**: `ReactionNetwork.interactingPairRN`,
  `ReactionNetwork.isReactionNetwork_interactingPairRN`,
  `ReactionNetwork.not_isNonInteracting_interactingPairRN`,
  `ReactionNetwork.isEliminable_interactingPairRN`,
  `ReactionNetwork.diff_union_reactantTouching_interactingPairRN`,
  `ReactionNetwork.isReversibleSet_interactingPairRN`,
  `ReactionNetwork.rinvSet_productTouching_diff_interactingPairRN`,
  `ReactionNetwork.reactantTouching_inter_productTouching_interactingPairRN`,
  `ReactionNetwork.nonTouching_interactingPairRN`,
  `ReactionNetwork.isBalancedFastSet_interactingPairRN`,
  `ReactionNetwork.reducedRN_interactingPairRN`,
  `ReactionNetwork.not_isWeaklyReversibleSet_reducedRN_interactingPairRN`.

## Source correspondence

`sum_arxiv.tex`, Section 5 (lines 783–829):
* `` (lines 785–793; line 790 writes $\cR_0 = \{S_2 \ce{->} S_3 + S_4\}$ by
  copy-paste from Example 5.3 for $\cR_0 = \{S_2 \ce{->} S_1\}$):
  `threeCycleRN`–`not_isBalancedFastSet_threeCycleRN`.
* `` (lines 797–807):
  `fourStepCycleRN`–`not_exists_isWeaklyReversibleSet_union_fourStepCycleRN`.
* Lines 812–819 (unnamed example):
  `weakRevSixStepRN`–`not_isWeaklyReversibleSet_reducedRN_weakRevSixStepRN`.
* `` (lines 824–828):
  `interactingPairRN`–`not_isWeaklyReversibleSet_reducedRN_interactingPairRN`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

private lemma ne_of_apply_ne {n : ℕ} {x y : Fin n → ℕ} (i : Fin n) (hi : x i ≠ y i) : x ≠ y :=
  fun h ↦ hi (congr_fun h i)

private lemma mem_reactantTouching_pair_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {u₁ u₂ : Fin n} {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ reactantTouching A {u₁, u₂} ↔ r ∈ A ∧ 0 < r.1 u₁ + r.1 u₂ := by
  rw [mem_reactantTouching_iff, inter_support_nonempty_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, hu, h⟩ ↦ by rcases hu with rfl | rfl <;> omega, fun h ↦
    if h₁ : 0 < r.1 u₁ then ⟨u₁, Or.inl rfl, h₁⟩ else ⟨u₂, Or.inr rfl, by omega⟩⟩

private lemma mem_productTouching_pair_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {u₁ u₂ : Fin n} {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ productTouching A {u₁, u₂} ↔ r ∈ A ∧ 0 < r.2 u₁ + r.2 u₂ := by
  rw [mem_productTouching_iff, inter_support_nonempty_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, hu, h⟩ ↦ by rcases hu with rfl | rfl <;> omega, fun h ↦
    if h₁ : 0 < r.2 u₁ then ⟨u₁, Or.inl rfl, h₁⟩ else ⟨u₂, Or.inr rfl, by omega⟩⟩

private lemma mem_nonTouching_pair_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {u₁ u₂ : Fin n} {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ nonTouching A {u₁, u₂} ↔ r ∈ A ∧ r.1 u₁ + r.1 u₂ = 0 ∧ r.2 u₁ + r.2 u₂ = 0 := by
  rw [mem_nonTouching_iff_notMem, mem_reactantTouching_pair_iff, mem_productTouching_pair_iff]
  exact ⟨fun ⟨hr, h1, h2⟩ ↦ ⟨hr, by have := mt (And.intro hr) h1; omega,
      by have := mt (And.intro hr) h2; omega⟩,
    fun ⟨hr, h1, h2⟩ ↦ ⟨hr, fun ⟨_, hp⟩ ↦ by omega, fun ⟨_, hp⟩ ↦ by omega⟩⟩

private lemma mem_diff_of_rsum_mem_nonTouching {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U : Set (Fin n)} {r₀ r₁ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr₀ : r₀ ∈ productTouching R U) (hnon : r₀ ⊕ᵣ r₁ ∈ nonTouching (rcl R) U) :
    r₀ ∈ productTouching R U \ reactantTouching R U :=
  ⟨hr₀, fun ht ↦ (mem_nonTouching_iff_notMem.1 hnon).2.1
    ⟨(mem_nonTouching_iff.1 hnon).1, inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) ht.2⟩⟩

private lemma not_isWeaklyReversibleSet_of_forall_fst_ne {n : ℕ}
    {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr : r ∈ A) (hne : ∀ s ∈ A, s.1 ≠ r.2) : ¬ IsWeaklyReversibleSet A := by
  intro hw; obtain ⟨rs, hrs_ne, hrsA, hchain, hsum⟩ := hw r hr
  have htele := rsumList_of_isChainReactionSeq hrs_ne hchain; rw [hsum] at htele
  exact hne _ (hrsA _ (List.head_mem hrs_ne)) (Prod.mk.inj htele).1.symm

private lemma not_isWeaklyReversibleSet_of_forall_snd_ne {n : ℕ}
    {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr : r ∈ A) (hne : ∀ s ∈ A, s.2 ≠ r.1) : ¬ IsWeaklyReversibleSet A := by
  intro hw; obtain ⟨rs, hrs_ne, hrsA, hchain, hsum⟩ := hw r hr
  have htele := rsumList_of_isChainReactionSeq hrs_ne hchain; rw [hsum] at htele
  exact hne _ (hrsA _ (List.getLast_mem hrs_ne)) (Prod.mk.inj htele).2.symm

private lemma hasAtMostOneUnitIn_singleton {n : ℕ} {u : Fin n} {x : Fin n → ℕ} (h : x u ≤ 1) :
    HasAtMostOneUnitIn ({u} : Set (Fin n)) x :=
  ⟨fun _ hi ↦ hi.symm ▸ h, fun _ hi _ hj hij ↦ absurd (hi.trans hj.symm) hij⟩

private lemma hasAtMostOneUnitIn_pair {n : ℕ} {u₁ u₂ : Fin n} {x : Fin n → ℕ}
    (h : x u₁ + x u₂ ≤ 1) : HasAtMostOneUnitIn ({u₁, u₂} : Set (Fin n)) x :=
  ⟨fun _ hi ↦ by rcases hi with rfl | rfl <;> omega,
   fun _ hi _ hj hij ↦ by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
     first | exact absurd rfl hij | omega⟩

private lemma productTouching_diff_union_eq_of_nonTouching_empty {n : ℕ}
    {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)} (hnon : nonTouching R U = ∅) :
    (productTouching R U \ reactantTouching R U) ∪ reactantTouching R U = R := by
  ext r; refine ⟨fun h ↦ h.elim (fun hp ↦ hp.1.1) (fun hr ↦ hr.1), fun hr ↦ ?_⟩
  by_cases ht : r ∈ reactantTouching R U
  · exact Or.inr ht
  · refine Or.inl ⟨?_, ht⟩
    by_contra hp
    exact Set.notMem_empty r (hnon ▸ mem_nonTouching_iff_notMem.2 ⟨hr, ht, hp⟩)

/-! ### Three-cycle network with one intermediate species -/

section ThreeCycle

/-- Three-cycle reaction network `R = {S₁ → U₁, U₁ → S₂, S₂ → S₁}` on `Fin 3`
(`0 = S₁, 1 = S₂, 2 = U₁`). -/
def threeCycleRN : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(speciesVec 0, speciesVec 2), (speciesVec 2, speciesVec 1), (speciesVec 1, speciesVec 0)}
lemma threeCycleRN_def : threeCycleRN = {(speciesVec 0, speciesVec 2),
    (speciesVec 2, speciesVec 1), (speciesVec 1, speciesVec 0)} := Set.ext fun _ ↦ Iff.rfl

/-- Fast reaction subset `F = {U₁ → S₂}` of `threeCycleRN`. -/
def threeCycleFast : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) := {(speciesVec 2, speciesVec 1)}
lemma threeCycleFast_def : threeCycleFast = {(speciesVec 2, speciesVec 1)} :=
  Set.ext fun _ ↦ Iff.rfl

/-- `threeCycleRN` is a reaction network. -/
theorem isReactionNetwork_threeCycleRN : IsReactionNetwork threeCycleRN := by
  rw [isReactionNetwork_iff_forall_ne, threeCycleRN_def]; rintro r (rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 1 (by simp)

/-- `{U₁}` (`{2}`) consists of intermediate species in `threeCycleRN`. -/
theorem isIntermediate_threeCycleRN : IsIntermediate threeCycleRN {2} := by
  refine ⟨fun r hr ↦ ?_, fun r hr i hi ↦ ?_⟩
  · rw [threeCycleRN_def] at hr; rcases hr with rfl | rfl | rfl <;>
      exact ⟨hasAtMostOneUnitIn_singleton (by simp), hasAtMostOneUnitIn_singleton (by simp)⟩
  · rw [Set.mem_singleton_iff] at hi; subst hi; rw [threeCycleRN_def] at hr
    rcases hr with rfl | rfl | rfl <;> simp

private lemma threeCycle_prod_diff :
    productTouching threeCycleRN {2} \ reactantTouching threeCycleRN {2} =
      {(speciesVec 0, speciesVec 2)} := by
  ext r; refine ⟨fun ⟨⟨hr, hp⟩, _⟩ ↦ ?_, ?_⟩
  · rw [threeCycleRN_def] at hr; rcases hr with rfl | rfl | rfl <;> first | rfl | simp at hp
  · rintro rfl
    exact ⟨⟨by rw [threeCycleRN_def]; simp, 2, rfl, by simp⟩, fun ⟨_, ht⟩ ↦ by simp at ht⟩

private lemma threeCycle_fast_cases {rs : List ((Fin 3 → ℕ) × (Fin 3 → ℕ))}
    (hrs : ∀ s ∈ rs, s ∈ threeCycleFast)
    (hnot : (speciesVec (n := 3) 0, speciesVec 2) ⊕ᵣ rsumList rs ∉
      reactantTouching (rcl threeCycleRN) {2}) :
    rs = [] ∨ rs = [(speciesVec 2, speciesVec 1)] := by
  have hr₀ : (speciesVec (n := 3) 0, speciesVec 2) ∈ productTouching threeCycleRN {2} :=
    ⟨by rw [threeCycleRN_def]; simp, 2, rfl, by simp⟩
  have hrs_touch : ∀ s ∈ rs, s ∈ reactantTouching threeCycleRN {2} := fun s hs ↦ by
    have hs' := hrs s hs; rw [threeCycleFast_def, Set.mem_singleton_iff] at hs'; subst hs'
    exact ⟨by rw [threeCycleRN_def]; simp, 2, rfl, by simp⟩
  have hni := isIntermediate_threeCycleRN.isNonInteracting
  obtain ⟨⟨_, hmid⟩, _, _, _⟩ :=
    hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs_touch hnot
  cases rs with
  | nil => exact Or.inl rfl
  | cons s tail =>
    have hs' := hrs s List.mem_cons_self
    rw [threeCycleFast_def, Set.mem_singleton_iff] at hs'; subst hs'
    cases tail with
    | nil => exact Or.inr rfl
    | cons _ _ => exfalso; have hm := (hmid 0 (by simp)).2.2; simp at hm

/-- `{U₁}` is eliminable in `threeCycleRN` with respect to `threeCycleFast`. -/
theorem isEliminable_threeCycleRN : IsEliminable threeCycleRN {2} threeCycleFast := by
  rw [isEliminable_iff_or_exists]
  have hsum : (speciesVec (n := 3) 0, speciesVec 2) ⊕ᵣ (speciesVec 2, speciesVec 1) =
      (speciesVec 0, speciesVec 1) := (rsum_eq_fst_snd_iff _ _).2 rfl
  have h01_non : (speciesVec (n := 3) 0, speciesVec 1) ∈ nonTouching (rcl threeCycleRN) {2} :=
    mem_nonTouching_iff.2 ⟨hsum ▸ rsum_mem_rcl (mem_rcl_of_mem (by rw [threeCycleRN_def]; simp))
      (mem_rcl_of_mem (by rw [threeCycleRN_def]; simp)), by simp, by simp⟩
  refine ⟨fun s hs ↦ ?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [threeCycleFast_def, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by rw [threeCycleRN_def]; simp, 2, rfl, by simp⟩
  · rw [threeCycle_prod_diff, Set.mem_singleton_iff] at hr₀; subst hr₀
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    rcases threeCycle_fast_cases hrs hnot with rfl | rfl
    · exact Or.inr ⟨(speciesVec 2, speciesVec 1),
        mem_rcl_of_mem (by rw [threeCycleFast_def]; rfl), by simpa [hsum] using h01_non⟩
    · exact Or.inl (by simpa [rsumList_singleton, hsum] using h01_non)

/-- The non-touching subset of `threeCycleRN` with respect to `{U₁}` is `{S₂ → S₁}`. -/
theorem nonTouching_threeCycleRN :
    nonTouching threeCycleRN {2} = {(speciesVec 1, speciesVec 0)} := by
  ext r; refine ⟨fun hr ↦ ?_, ?_⟩
  · obtain ⟨hrR, h1, h2⟩ := mem_nonTouching_iff.1 hr
    rw [threeCycleRN_def] at hrR; rcases hrR with rfl | rfl | rfl <;> first | rfl | simp at h1 h2
  · rintro rfl; exact mem_nonTouching_iff.2 ⟨by rw [threeCycleRN_def]; simp, by simp, by simp⟩

/-- The reduced reaction network `reducedRN threeCycleRN {2} threeCycleFast` is `{S₁ ⇌ S₂}`. -/
theorem reducedRN_threeCycleRN :
    reducedRN threeCycleRN {2} threeCycleFast =
      {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0)} := by
  have hsum : (speciesVec (n := 3) 0, speciesVec 2) ⊕ᵣ (speciesVec 2, speciesVec 1) =
      (speciesVec 0, speciesVec 1) := (rsum_eq_fst_snd_iff _ _).2 rfl
  have hcon :
      contractedReactions threeCycleRN {2} threeCycleFast = {(speciesVec 0, speciesVec 1)} := by
    ext r; constructor
    · rintro ⟨hnon, _, r₀, hr₀, r₁, ⟨rs, hrs, rfl⟩, rfl⟩
      have hr₀_eq := Set.mem_singleton_iff.1
        (threeCycle_prod_diff ▸ mem_diff_of_rsum_mem_nonTouching hr₀ hnon)
      subst hr₀_eq
      rcases threeCycle_fast_cases hrs (mem_nonTouching_iff_notMem.1 hnon).2.1 with rfl | rfl
      · have hsnd := (mem_nonTouching_iff.1 hnon).2.2; simp at hsnd
      · simp [hsum]
    · rintro rfl
      exact mem_contractedReactions_iff.2
        ⟨mem_nonTouching_iff.2 ⟨hsum ▸
          rsum_mem_rcl (mem_rcl_of_mem (by rw [threeCycleRN_def]; simp))
            (mem_rcl_of_mem (by rw [threeCycleRN_def]; simp)), by simp, by simp⟩,
        fun heq ↦ ne_of_apply_ne 0 (by simp) (reactionEquiv_zero_iff.1 heq),
        (speciesVec 0, speciesVec 2), ⟨by rw [threeCycleRN_def]; simp, 2, rfl, by simp⟩,
        (speciesVec 2, speciesVec 1), mem_rcl_of_mem (by rw [threeCycleFast_def]; rfl), hsum⟩
  rw [reducedRN_def, nonTouching_threeCycleRN, hcon]
  ext r; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

/-- `reducedRN threeCycleRN {2} threeCycleFast` is reversible. -/
theorem isReversibleSet_reducedRN_threeCycleRN :
    IsReversibleSet (reducedRN threeCycleRN {2} threeCycleFast) := by
  rw [reducedRN_threeCycleRN]; rintro r (rfl | rfl) <;> simp [rinv_mk]

/-- `nonTouching threeCycleRN {2}` is not weakly reversible. -/
theorem not_isWeaklyReversibleSet_nonTouching_threeCycleRN :
    ¬ IsWeaklyReversibleSet (nonTouching threeCycleRN {2}) := by
  rw [nonTouching_threeCycleRN]
  refine not_isWeaklyReversibleSet_of_forall_fst_ne (Set.mem_singleton _) fun s hs ↦ ?_
  rw [Set.mem_singleton_iff] at hs; subst hs; exact ne_of_apply_ne 0 (by simp)

/-- `nonTouching threeCycleRN {2}` is not reversible. -/
theorem not_isReversibleSet_nonTouching_threeCycleRN :
    ¬ IsReversibleSet (nonTouching threeCycleRN {2}) :=
  fun h ↦ not_isWeaklyReversibleSet_nonTouching_threeCycleRN h.isWeaklyReversibleSet

/-- Setwise inverse `(R_U' \ R_U)⁻¹ = {U₁ → S₁}` in `threeCycleRN` for `U = {2}`. -/
theorem rinvSet_productTouching_diff_threeCycleRN :
    rinvSet (productTouching threeCycleRN {2} \ reactantTouching threeCycleRN {2}) =
      {(speciesVec 2, speciesVec 0)} := by rw [threeCycle_prod_diff, rinvSet_singleton]; rfl

/-- Set difference `threeCycleFast \ productTouching threeCycleRN {2} = {U₁ → S₂}`. -/
theorem fast_diff_productTouching_threeCycleRN :
    threeCycleFast \ productTouching threeCycleRN {2} = {(speciesVec 2, speciesVec 1)} := by
  ext r; rw [Set.mem_sdiff, threeCycleFast_def, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, hp⟩ ↦ by subst h; simp at hp⟩⟩

/-- `threeCycleFast` does not satisfy `IsBalancedFastSet` for `threeCycleRN` and `{2}`. -/
theorem not_isBalancedFastSet_threeCycleRN :
    ¬ IsBalancedFastSet threeCycleRN {2} threeCycleFast := by
  intro hbal; have heq := (isBalancedFastSet_iff.1 hbal).1
  rw [rinvSet_productTouching_diff_threeCycleRN, fast_diff_productTouching_threeCycleRN] at heq
  exact ne_of_apply_ne 0 (by simp) (Prod.mk.inj (heq ▸ Set.mem_singleton _)).2

end ThreeCycle

/-! ### Four-step cycle with two non-interacting species -/

section FourStepCycle

/-- Reaction network `R = {S₁ + S₂ → S₃ + S₄, S₃ → U₁, S₄ + U₁ → S₁ + U₂, U₂ → S₂}` on `Fin 6`
(`0 = S₁, 1 = S₂, 2 = S₃, 3 = S₄, 4 = U₁, 5 = U₂`). -/
def fourStepCycleRN : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(speciesVec 0 + speciesVec 1, speciesVec 2 + speciesVec 3), (speciesVec 2, speciesVec 4),
   (speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5), (speciesVec 5, speciesVec 1)}
lemma fourStepCycleRN_def :
    fourStepCycleRN = {(speciesVec 0 + speciesVec 1, speciesVec 2 + speciesVec 3),
      (speciesVec 2, speciesVec 4), (speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5),
      (speciesVec 5, speciesVec 1)} := Set.ext fun _ ↦ Iff.rfl

/-- Fast reaction subset `F = {S₄ + U₁ → S₁ + U₂, U₂ → S₂}` of `fourStepCycleRN`. -/
def fourStepCycleFast : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5), (speciesVec 5, speciesVec 1)}
lemma fourStepCycleFast_def :
    fourStepCycleFast = {(speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5),
      (speciesVec 5, speciesVec 1)} := Set.ext fun _ ↦ Iff.rfl

/-- `fourStepCycleRN` is a reaction network. -/
theorem isReactionNetwork_fourStepCycleRN : IsReactionNetwork fourStepCycleRN := by
  rw [isReactionNetwork_iff_forall_ne, fourStepCycleRN_def]; rintro r (rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 3 (by simp)
  · exact ne_of_apply_ne 5 (by simp)

/-- `{U₁, U₂}` (`{4, 5}`) consists of non-interacting species in `fourStepCycleRN`. -/
theorem isNonInteracting_fourStepCycleRN : IsNonInteracting fourStepCycleRN {4, 5} := by
  rintro r hr; rw [fourStepCycleRN_def] at hr; rcases hr with rfl | rfl | rfl | rfl <;>
    exact ⟨hasAtMostOneUnitIn_pair (by simp), hasAtMostOneUnitIn_pair (by simp)⟩

private lemma fourStepCycle_prod_diff :
    productTouching fourStepCycleRN {4, 5} \ reactantTouching fourStepCycleRN {4, 5} =
      {(speciesVec 2, speciesVec 4)} := by
  ext r; simp only [Set.mem_sdiff, mem_productTouching_pair_iff, mem_reactantTouching_pair_iff,
    fourStepCycleRN_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨⟨rfl | rfl | rfl | rfl, hp⟩, hn⟩ <;> simp at hp hn ⊢, by rintro rfl; simp⟩

private lemma fourStepCycle_fast_cases {rs : List ((Fin 6 → ℕ) × (Fin 6 → ℕ))}
    (hrs : ∀ s ∈ rs, s ∈ fourStepCycleFast)
    (hnot : (speciesVec (n := 6) 2, speciesVec 4) ⊕ᵣ rsumList rs ∉
      reactantTouching (rcl fourStepCycleRN) {4, 5}) :
    rs = [] ∨ rs = [(speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5)] ∨
      rs = [(speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5),
        (speciesVec 5, speciesVec 1)] := by
  have hr₀ : (speciesVec (n := 6) 2, speciesVec 4) ∈ productTouching fourStepCycleRN {4, 5} := by
    rw [mem_productTouching_pair_iff, fourStepCycleRN_def]; simp
  have hrs_touch : ∀ s ∈ rs, s ∈ reactantTouching fourStepCycleRN {4, 5} := fun s hs ↦ by
    have hs' := hrs s hs; rw [fourStepCycleFast_def] at hs'
    rw [mem_reactantTouching_pair_iff, fourStepCycleRN_def]
    rcases hs' with rfl | rfl <;> simp
  obtain ⟨⟨_, hmid⟩, hchain, _, _⟩ :=
    isNonInteracting_fourStepCycleRN.mem_diff_and_support_chain_of_notMem_reactantTouching
      hr₀ hrs_touch hnot
  cases rs with
  | nil => exact Or.inl rfl
  | cons s tail =>
    have hs4 : (4 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) ∩ Function.support s.1 :=
      (hchain 0 (by simp)).1.symm ▸ (⟨Or.inl rfl, by simp⟩ :
        (4 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) ∩ Function.support (speciesVec 4))
    have hs' := hrs s List.mem_cons_self; rw [fourStepCycleFast_def] at hs'
    rcases hs' with rfl | rfl
    · cases tail with
      | nil => exact Or.inr (Or.inl rfl)
      | cons t rest =>
        have ht5 : (5 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) ∩ Function.support t.1 :=
          (hchain 1 (by simp)).1.symm ▸ (⟨Or.inr rfl, by simp⟩ :
            (5 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) ∩ Function.support (speciesVec 0 + speciesVec 5))
        have ht' := hrs t (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [fourStepCycleFast_def] at ht'; rcases ht' with rfl | rfl
        · simp at ht5
        · cases rest with
          | nil => exact Or.inr (Or.inr rfl)
          | cons _ _ =>
            have hp := (mem_productTouching_pair_iff.1 (hmid 1 (by simp)).2).2; simp at hp
    · simp at hs4

private lemma fourStepCycle_full_rsum :
    ((speciesVec (n := 6) 2, speciesVec 4) ⊕ᵣ
        (speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5)) ⊕ᵣ
      (speciesVec 5, speciesVec 1) =
      (speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 1) := by
  ext i <;> fin_cases i <;> simp

private lemma fourStepCycle_rev_mem_nonTouching :
    (speciesVec (n := 6) 2 + speciesVec 3, speciesVec 0 + speciesVec 1) ∈
      nonTouching (rcl fourStepCycleRN) {4, 5} :=
  mem_nonTouching_pair_iff.2 ⟨fourStepCycle_full_rsum ▸ rsum_mem_rcl
      (rsum_mem_rcl (mem_rcl_of_mem (by rw [fourStepCycleRN_def]; simp))
        (mem_rcl_of_mem (by rw [fourStepCycleRN_def]; simp)))
      (mem_rcl_of_mem (by rw [fourStepCycleRN_def]; simp)), by simp, by simp⟩

/-- `{U₁, U₂}` is eliminable in `fourStepCycleRN` with respect to `fourStepCycleFast`. -/
theorem isEliminable_fourStepCycleRN : IsEliminable fourStepCycleRN {4, 5} fourStepCycleFast := by
  rw [isEliminable_iff_or_exists]
  refine ⟨fun s hs ↦ ?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [fourStepCycleFast_def] at hs; rw [mem_reactantTouching_pair_iff, fourStepCycleRN_def]
    rcases hs with rfl | rfl <;> simp
  · rw [fourStepCycle_prod_diff, Set.mem_singleton_iff] at hr₀; subst hr₀
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    rcases fourStepCycle_fast_cases hrs hnot with rfl | rfl | rfl
    · exact Or.inr ⟨(speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5) ⊕ᵣ
          (speciesVec 5, speciesVec 1),
        rsum_mem_rcl (mem_rcl_of_mem (by rw [fourStepCycleFast_def]; simp))
          (mem_rcl_of_mem (by rw [fourStepCycleFast_def]; simp)),
        by simpa [← rsum_assoc, fourStepCycle_full_rsum] using fourStepCycle_rev_mem_nonTouching⟩
    · exact Or.inr ⟨(speciesVec 5, speciesVec 1),
        mem_rcl_of_mem (by rw [fourStepCycleFast_def]; simp),
        by simpa [fourStepCycle_full_rsum] using fourStepCycle_rev_mem_nonTouching⟩
    · exact Or.inl
        (by simpa [← rsum_assoc, fourStepCycle_full_rsum] using fourStepCycle_rev_mem_nonTouching)

/-- `nonTouching fourStepCycleRN {4, 5} = {S₁ + S₂ → S₃ + S₄}`. -/
theorem nonTouching_fourStepCycleRN :
    nonTouching fourStepCycleRN {4, 5} =
      {(speciesVec 0 + speciesVec 1, speciesVec 2 + speciesVec 3)} := by
  ext r
  simp only [mem_nonTouching_pair_iff, fourStepCycleRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp at h1 h2 ⊢, by rintro rfl; simp⟩

/-- The reduced reaction network `reducedRN fourStepCycleRN {4, 5} fourStepCycleFast` is
`{S₁ + S₂ ⇌ S₃ + S₄}`. -/
theorem reducedRN_fourStepCycleRN :
    reducedRN fourStepCycleRN {4, 5} fourStepCycleFast =
      {(speciesVec 0 + speciesVec 1, speciesVec 2 + speciesVec 3),
       (speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 1)} := by
  have hcon : contractedReactions fourStepCycleRN {4, 5} fourStepCycleFast =
      {(speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 1)} := by
    ext r; constructor
    · rintro ⟨hnon, _, r₀, hr₀, r₁, ⟨rs, hrs, rfl⟩, rfl⟩
      have hr₀_eq := Set.mem_singleton_iff.1
        (fourStepCycle_prod_diff ▸ mem_diff_of_rsum_mem_nonTouching hr₀ hnon)
      subst hr₀_eq
      rcases fourStepCycle_fast_cases hrs (mem_nonTouching_iff_notMem.1 hnon).2.1 with
        rfl | rfl | rfl
      · have hsnd := (mem_nonTouching_pair_iff.1 hnon).2.2; simp at hsnd
      · have hsnd := (mem_nonTouching_pair_iff.1 hnon).2.2; simp at hsnd
      · simp [rsumList_cons, ← rsum_assoc, fourStepCycle_full_rsum]
    · rintro rfl
      exact mem_contractedReactions_iff.2 ⟨fourStepCycle_rev_mem_nonTouching,
        fun heq ↦ ne_of_apply_ne 2 (by simp) (reactionEquiv_zero_iff.1 heq),
        (speciesVec 2, speciesVec 4),
        by rw [mem_productTouching_pair_iff, fourStepCycleRN_def]; simp,
        (speciesVec 3 + speciesVec 4, speciesVec 0 + speciesVec 5) ⊕ᵣ (speciesVec 5, speciesVec 1),
        rsum_mem_rcl (mem_rcl_of_mem (by rw [fourStepCycleFast_def]; simp))
          (mem_rcl_of_mem (by rw [fourStepCycleFast_def]; simp)),
        by rw [← rsum_assoc, fourStepCycle_full_rsum]⟩
  rw [reducedRN_def, nonTouching_fourStepCycleRN, hcon]
  ext r; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `reducedRN fourStepCycleRN {4, 5} fourStepCycleFast` is reversible. -/
theorem isReversibleSet_reducedRN_fourStepCycleRN :
    IsReversibleSet (reducedRN fourStepCycleRN {4, 5} fourStepCycleFast) := by
  rw [reducedRN_fourStepCycleRN]; rintro r (rfl | rfl) <;> simp [rinv_mk]

/-- `nonTouching fourStepCycleRN {4, 5}` is not reversible. -/
theorem not_isReversibleSet_nonTouching_fourStepCycleRN :
    ¬ IsReversibleSet (nonTouching fourStepCycleRN {4, 5}) := by
  rw [nonTouching_fourStepCycleRN]; intro hrev
  exact ne_of_apply_ne 0 (by simp) (Prod.mk.inj (hrev _ (Set.mem_singleton _))).1

/-- Setwise inverse `(R_U' \ R_U)⁻¹ = {U₁ → S₃}` in `fourStepCycleRN` for `U = {4, 5}`. -/
theorem rinvSet_productTouching_diff_fourStepCycleRN :
    rinvSet (productTouching fourStepCycleRN {4, 5} \ reactantTouching fourStepCycleRN {4, 5}) =
      {(speciesVec 4, speciesVec 2)} := by rw [fourStepCycle_prod_diff, rinvSet_singleton]; rfl

/-- Intersection `F ∩ (R_U \ R_U') = {U₂ → S₂}` in `fourStepCycleRN` for `U = {4, 5}` and
`F = fourStepCycleFast`. -/
theorem fast_inter_reactantTouching_diff_fourStepCycleRN :
    fourStepCycleFast ∩
        (reactantTouching fourStepCycleRN {4, 5} \ productTouching fourStepCycleRN {4, 5}) =
      {(speciesVec 5, speciesVec 1)} := by
  ext r; simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_reactantTouching_pair_iff,
    mem_productTouching_pair_iff, fourStepCycleFast_def, fourStepCycleRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl, _, hn⟩ <;> simp at hn ⊢, by rintro rfl; simp⟩

/-- `(R_U' \ R_U)⁻¹ ≠ F ∩ (R_U \ R_U')` in `fourStepCycleRN` for `U = {4, 5}` and
`F = fourStepCycleFast`. -/
theorem rinvSet_ne_fast_diff_fourStepCycleRN :
    rinvSet (productTouching fourStepCycleRN {4, 5} \ reactantTouching fourStepCycleRN {4, 5}) ≠
      fourStepCycleFast ∩
        (reactantTouching fourStepCycleRN {4, 5} \ productTouching fourStepCycleRN {4, 5}) := by
  rw [rinvSet_productTouching_diff_fourStepCycleRN,
    fast_inter_reactantTouching_diff_fourStepCycleRN]
  exact fun heq ↦ ne_of_apply_ne 4 (by simp) (Prod.mk.inj (heq ▸ Set.mem_singleton _)).1

/-- `fourStepCycleFast` does not satisfy `IsBalancedFastSet` for `fourStepCycleRN` and `{4, 5}`. -/
theorem not_isBalancedFastSet_fourStepCycleRN :
    ¬ IsBalancedFastSet fourStepCycleRN {4, 5} fourStepCycleFast := by
  intro hbal
  have heq := (isBalancedFastSet_iff.1 hbal).1
  rw [rinvSet_productTouching_diff_fourStepCycleRN] at heq
  have hF := ((heq ▸ Set.mem_singleton _) :
    (speciesVec (n := 6) 4, speciesVec 2) ∈
      fourStepCycleFast \ productTouching fourStepCycleRN {4, 5}).1
  rw [fourStepCycleFast_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with h | h
  · exact ne_of_apply_ne 3 (by simp) (Prod.mk.inj h).1
  · exact ne_of_apply_ne 4 (by simp) (Prod.mk.inj h).1

/-- `U₁ → S₃` belongs to `rinvSet (fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5})`. -/
theorem mem_rinvSet_diff_fourStepCycleRN :
    (speciesVec 4, speciesVec 2) ∈
      rinvSet (fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) := by
  rw [mem_rinvSet_iff, Set.mem_sdiff, mem_reactantTouching_pair_iff, fourStepCycleRN_def]
  simp [rinv_mk]

/-- `U₁ → S₃` does not belong to `rcl ((fourStepCycleRN \ R_U) ∪ rcl fourStepCycleFast)`. -/
theorem notMem_rcl_union_rcl_fourStepCycleRN :
    (speciesVec 4, speciesVec 2) ∉
      rcl ((fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) ∪
        rcl fourStepCycleFast) := by
  intro hmem
  have hsub : (fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) ∪
      rcl fourStepCycleFast ⊆ rcl fourStepCycleRN := by
    refine Set.union_subset (Set.sdiff_subset.trans (subset_rcl fourStepCycleRN)) (rcl_mono ?_)
    intro s hs; rw [fourStepCycleFast_def] at hs; rw [fourStepCycleRN_def]
    rcases hs with rfl | rfl <;> simp
  rcases (rcl_idem fourStepCycleRN ▸ rcl_mono hsub hmem :
      (speciesVec (n := 6) 4, speciesVec 2) ∈ rcl fourStepCycleRN) with ⟨rs, hrs, hsum⟩
  cases rs with
  | nil => exact ne_of_apply_ne 4 (by simp) (Prod.mk.inj hsum).1
  | cons s tail =>
    have hle : s.1 ≤ speciesVec 4 := by
      have hf : s.1 ≤ (rsumList (s :: tail)).1 := fst_le_rsum_fst s (rsumList tail)
      rwa [hsum] at hf
    have hs := hrs s List.mem_cons_self; rw [fourStepCycleRN_def] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd (hle 0) (by simp)
    · exact absurd (hle 2) (by simp)
    · exact absurd (hle 3) (by simp)
    · exact absurd (hle 5) (by simp)

/-- No `F₀ ⊆ rcl fourStepCycleFast` makes `(fourStepCycleRN \ R_U) ∪ F₀` essential. -/
theorem not_exists_isEssentialSet_union_fourStepCycleRN :
    ¬ ∃ F₀ ⊆ rcl fourStepCycleFast,
      IsEssentialSet ((fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) ∪ F₀) := by
  rintro ⟨F₀, hF₀, hess⟩
  have hs3u1 : (speciesVec (n := 6) 2, speciesVec 4) ∈
      (fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) ∪ F₀ :=
    Or.inl (mem_rinvSet_iff.1 mem_rinvSet_diff_fourStepCycleRN)
  exact notMem_rcl_union_rcl_fourStepCycleRN (rcl_mono (Set.union_subset_union_right _ hF₀)
    (isEssentialSet_iff_forall_mem_rinv_mem_rcl.1 hess _ hs3u1))

/-- No `F₀ ⊆ rcl fourStepCycleFast` makes `(fourStepCycleRN \ R_U) ∪ F₀` weakly reversible. -/
theorem not_exists_isWeaklyReversibleSet_union_fourStepCycleRN :
    ¬ ∃ F₀ ⊆ rcl fourStepCycleFast,
      IsWeaklyReversibleSet ((fourStepCycleRN \ reactantTouching fourStepCycleRN {4, 5}) ∪ F₀) :=
  fun ⟨F₀, hF₀, hw⟩ ↦ not_exists_isEssentialSet_union_fourStepCycleRN ⟨F₀, hF₀, hw.isEssentialSet⟩

end FourStepCycle

/-! ### Weakly reversible six-step network failing fast-set balance -/

section WeakRevSixStep

/-- Reaction network `R = {S₁ → U₁ → S₂ → U₂ → S₁, S₃ + U₂ ⇌ S₄}` on `Fin 6`
(`0 = S₁, 1 = S₂, 2 = S₃, 3 = S₄, 4 = U₁, 5 = U₂`). -/
def weakRevSixStepRN : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(speciesVec 0, speciesVec 4), (speciesVec 4, speciesVec 1), (speciesVec 1, speciesVec 5),
   (speciesVec 5, speciesVec 0), (speciesVec 2 + speciesVec 5, speciesVec 3),
   (speciesVec 3, speciesVec 2 + speciesVec 5)}
lemma weakRevSixStepRN_def :
    weakRevSixStepRN = {(speciesVec 0, speciesVec 4), (speciesVec 4, speciesVec 1),
      (speciesVec 1, speciesVec 5), (speciesVec 5, speciesVec 0),
      (speciesVec 2 + speciesVec 5, speciesVec 3),
      (speciesVec 3, speciesVec 2 + speciesVec 5)} := Set.ext fun _ ↦ Iff.rfl

/-- `weakRevSixStepRN` is a reaction network. -/
theorem isReactionNetwork_weakRevSixStepRN : IsReactionNetwork weakRevSixStepRN := by
  rw [isReactionNetwork_iff_forall_ne, weakRevSixStepRN_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 4 (by simp)
  · exact ne_of_apply_ne 1 (by simp)
  · exact ne_of_apply_ne 5 (by simp)
  · exact ne_of_apply_ne 3 (by simp)
  · exact ne_of_apply_ne 3 (by simp)

/-- `{U₁, U₂}` (`{4, 5}`) consists of non-interacting species in `weakRevSixStepRN`. -/
theorem isNonInteracting_weakRevSixStepRN : IsNonInteracting weakRevSixStepRN {4, 5} := by
  rintro r hr; rw [weakRevSixStepRN_def] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨hasAtMostOneUnitIn_pair (by simp), hasAtMostOneUnitIn_pair (by simp)⟩

private lemma weakRevSixStep_reactantTouching : reactantTouching weakRevSixStepRN {4, 5} =
    {(speciesVec 4, speciesVec 1), (speciesVec 5, speciesVec 0),
     (speciesVec 2 + speciesVec 5, speciesVec 3)} := by
  ext r; simp only [mem_reactantTouching_pair_iff, weakRevSixStepRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢,
    by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma weakRevSixStep_productTouching : productTouching weakRevSixStepRN {4, 5} =
    {(speciesVec 0, speciesVec 4), (speciesVec 1, speciesVec 5),
     (speciesVec 3, speciesVec 2 + speciesVec 5)} := by
  ext r; simp only [mem_productTouching_pair_iff, weakRevSixStepRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢,
    by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma weakRevSixStep_disjoint_touching :
    Disjoint (reactantTouching weakRevSixStepRN {4, 5})
      (productTouching weakRevSixStepRN {4, 5}) := by
  rw [Set.disjoint_left, weakRevSixStep_reactantTouching]
  rintro _ (rfl | rfl | rfl) hp <;> (have h := (mem_productTouching_pair_iff.1 hp).2; simp at h)

private lemma weakRevSixStep_nonTouching : nonTouching weakRevSixStepRN {4, 5} = ∅ := by
  ext r; simp only [mem_nonTouching_pair_iff, weakRevSixStepRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp at h1 h2

/-- For `weakRevSixStepRN` and `U = {4, 5}`, `(R \ R_U) ∪ R_U = R`. -/
theorem diff_union_reactantTouching_weakRevSixStepRN :
    (weakRevSixStepRN \ reactantTouching weakRevSixStepRN {4, 5}) ∪
      reactantTouching weakRevSixStepRN {4, 5} = weakRevSixStepRN :=
  Set.sdiff_union_of_subset (reactantTouching_subset weakRevSixStepRN {4, 5})

/-- For `weakRevSixStepRN` and `U = {4, 5}`, `(R_U' \ R_U) ∪ R_U = R`. -/
theorem productTouching_diff_union_reactantTouching_weakRevSixStepRN :
    (productTouching weakRevSixStepRN {4, 5} \ reactantTouching weakRevSixStepRN {4, 5}) ∪
      reactantTouching weakRevSixStepRN {4, 5} = weakRevSixStepRN :=
  productTouching_diff_union_eq_of_nonTouching_empty weakRevSixStep_nonTouching

private lemma weakRevSixStep_chain3 (r₁ r₂ r₃ : (Fin 6 → ℕ) × (Fin 6 → ℕ))
    (h₁ : r₁ ∈ weakRevSixStepRN) (h₂ : r₂ ∈ weakRevSixStepRN) (h₃ : r₃ ∈ weakRevSixStepRN)
    (hl₁ : r₁.2 = r₂.1) (hl₂ : r₂.2 = r₃.1) :
    IsWeaklyReversibleIn weakRevSixStepRN (r₃.2, r₁.1) := by
  refine ⟨[r₁, r₂, r₃], List.cons_ne_nil _ _, ?_,
    (isChainReactionSeq_cons_cons r₁ r₂ [r₃]).2
      ⟨hl₁, (isChainReactionSeq_cons_cons r₂ r₃ []).2 ⟨hl₂, isChainReactionSeq_singleton r₃⟩⟩, ?_⟩
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  · rw [rsumList_cons, rsumList_cons, rsumList_singleton,
      (rsum_eq_fst_snd_iff r₂ r₃).2 hl₂, (rsum_eq_fst_snd_iff r₁ (r₂.1, r₃.2)).2 hl₁]; rfl

/-- `weakRevSixStepRN` is weakly reversible. -/
theorem isWeaklyReversibleSet_weakRevSixStepRN : IsWeaklyReversibleSet weakRevSixStepRN := by
  rintro r hr; rw [weakRevSixStepRN_def] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact weakRevSixStep_chain3 (speciesVec 4, speciesVec 1) (speciesVec 1, speciesVec 5)
      (speciesVec 5, speciesVec 0) (by rw [weakRevSixStepRN_def]; simp)
      (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp) rfl rfl
  · exact weakRevSixStep_chain3 (speciesVec 1, speciesVec 5) (speciesVec 5, speciesVec 0)
      (speciesVec 0, speciesVec 4) (by rw [weakRevSixStepRN_def]; simp)
      (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp) rfl rfl
  · exact weakRevSixStep_chain3 (speciesVec 5, speciesVec 0) (speciesVec 0, speciesVec 4)
      (speciesVec 4, speciesVec 1) (by rw [weakRevSixStepRN_def]; simp)
      (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp) rfl rfl
  · exact weakRevSixStep_chain3 (speciesVec 0, speciesVec 4) (speciesVec 4, speciesVec 1)
      (speciesVec 1, speciesVec 5) (by rw [weakRevSixStepRN_def]; simp)
      (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp) rfl rfl
  · exact ⟨[(speciesVec 3, speciesVec 2 + speciesVec 5)], List.cons_ne_nil _ _,
      fun s hs ↦ List.mem_singleton.1 hs ▸ by rw [weakRevSixStepRN_def]; simp,
      isChainReactionSeq_singleton _, rsumList_singleton _⟩
  · exact ⟨[(speciesVec 2 + speciesVec 5, speciesVec 3)], List.cons_ne_nil _ _,
      fun s hs ↦ List.mem_singleton.1 hs ▸ by rw [weakRevSixStepRN_def]; simp,
      isChainReactionSeq_singleton _, rsumList_singleton _⟩

private lemma weakRevSixStep_fast_len_le_one {r₀ : (Fin 6 → ℕ) × (Fin 6 → ℕ)}
    {rs : List ((Fin 6 → ℕ) × (Fin 6 → ℕ))}
    (hr₀ : r₀ ∈ productTouching weakRevSixStepRN {4, 5})
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching weakRevSixStepRN {4, 5})
    (hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl weakRevSixStepRN) {4, 5}) :
    rs = [] ∨ ∃ s ∈ reactantTouching weakRevSixStepRN {4, 5}, rs = [s] ∧
      ({4, 5} : Set (Fin 6)) ∩ Function.support s.1 =
        ({4, 5} : Set (Fin 6)) ∩ Function.support r₀.2 := by
  obtain ⟨⟨_, hmid⟩, hchain, _, _⟩ :=
    isNonInteracting_weakRevSixStepRN.mem_diff_and_support_chain_of_notMem_reactantTouching
      hr₀ hrs hnot
  cases rs with
  | nil => exact Or.inl rfl
  | cons s tail =>
    cases tail with
    | nil =>
      exact Or.inr ⟨s, hrs s List.mem_cons_self, rfl, by simpa using (hchain 0 (by simp)).1⟩
    | cons _ _ =>
      exact False.elim (Set.disjoint_left.1 weakRevSixStep_disjoint_touching
        (hrs s List.mem_cons_self) (hmid 0 (by simp)).2)

/-- `{U₁, U₂}` is eliminable in `weakRevSixStepRN` with respect to
`reactantTouching weakRevSixStepRN {4, 5}`. -/
theorem isEliminable_weakRevSixStepRN :
    IsEliminable weakRevSixStepRN {4, 5} (reactantTouching weakRevSixStepRN {4, 5}) := by
  rw [isEliminable_iff]; refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  rcases hr₁ with ⟨rs, hrs, rfl⟩
  have hmem_non : ∀ {a b : (Fin 6 → ℕ) × (Fin 6 → ℕ)}, a ∈ weakRevSixStepRN →
      b ∈ weakRevSixStepRN → (a ⊕ᵣ b).1 4 + (a ⊕ᵣ b).1 5 = 0 →
      (a ⊕ᵣ b).2 4 + (a ⊕ᵣ b).2 5 = 0 → a ⊕ᵣ b ∈ nonTouching (rcl weakRevSixStepRN) {4, 5} :=
    fun ha hb h1 h2 ↦
      mem_nonTouching_pair_iff.2 ⟨rsum_mem_rcl (mem_rcl_of_mem ha) (mem_rcl_of_mem hb), h1, h2⟩
  rcases weakRevSixStep_fast_len_le_one hr₀ hrs hnot with rfl | ⟨s, hs, rfl, hsupp⟩
  · rw [rsumList_nil, rsum_zero]; rw [weakRevSixStep_productTouching] at hr₀
    rcases hr₀ with rfl | rfl | rfl
    · exact ⟨(speciesVec 4, speciesVec 1),
        mem_rcl_of_mem (by rw [weakRevSixStep_reactantTouching]; simp),
        hmem_non (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp)
          (by simp) (by simp)⟩
    · exact ⟨(speciesVec 5, speciesVec 0),
        mem_rcl_of_mem (by rw [weakRevSixStep_reactantTouching]; simp),
        hmem_non (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp)
          (by simp) (by simp)⟩
    · exact ⟨(speciesVec 5, speciesVec 0),
        mem_rcl_of_mem (by rw [weakRevSixStep_reactantTouching]; simp),
        hmem_non (by rw [weakRevSixStepRN_def]; simp) (by rw [weakRevSixStepRN_def]; simp)
          (by simp) (by simp)⟩
  · refine ⟨(0, 0), zero_mem_rcl _, ?_⟩; rw [rsumList_singleton, rsum_zero]
    simpa [rsumList_singleton] using
      isNonInteracting_weakRevSixStepRN.rsum_mem_nonTouching_of_support_chain (rs := [s])
        ⟨hr₀, fun ht ↦ Set.disjoint_left.1 weakRevSixStep_disjoint_touching ht hr₀⟩
        (fun t ht ↦ List.mem_singleton.1 ht ▸ hs)
        (fun k hk ↦ by rw [List.length_singleton, Nat.lt_one_iff] at hk; subst hk; exact hsupp)
        (List.cons_ne_nil _ _) ⟨hs, Set.disjoint_left.1 weakRevSixStep_disjoint_touching hs⟩

/-- The reduced reaction network
`reducedRN weakRevSixStepRN {4, 5} (reactantTouching weakRevSixStepRN {4, 5})` equals
`{S₁ ⇌ S₂, S₂ + S₃ → S₄, S₄ → S₃ + S₁}`. -/
theorem reducedRN_weakRevSixStepRN :
    reducedRN weakRevSixStepRN {4, 5} (reactantTouching weakRevSixStepRN {4, 5}) =
      {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0),
       (speciesVec 1 + speciesVec 2, speciesVec 3),
       (speciesVec 3, speciesVec 2 + speciesVec 0)} := by
  have hs12 : (speciesVec (n := 6) 0, speciesVec 4) ⊕ᵣ (speciesVec 4, speciesVec 1) =
      (speciesVec 0, speciesVec 1) := (rsum_eq_fst_snd_iff _ _).2 rfl
  have hs21 : (speciesVec (n := 6) 1, speciesVec 5) ⊕ᵣ (speciesVec 5, speciesVec 0) =
      (speciesVec 1, speciesVec 0) := (rsum_eq_fst_snd_iff _ _).2 rfl
  have hs23_4 : (speciesVec (n := 6) 1, speciesVec 5) ⊕ᵣ (speciesVec 2 + speciesVec 5, speciesVec 3)
      = (speciesVec 1 + speciesVec 2, speciesVec 3) := by ext i <;> fin_cases i <;> simp
  have hs4_31 : (speciesVec (n := 6) 3, speciesVec 2 + speciesVec 5) ⊕ᵣ (speciesVec 5, speciesVec 0)
      = (speciesVec 3, speciesVec 2 + speciesVec 0) := by ext i <;> fin_cases i <;> simp
  have hs4_4 : (speciesVec (n := 6) 3, speciesVec 2 + speciesVec 5) ⊕ᵣ
      (speciesVec 2 + speciesVec 5, speciesVec 3) = (speciesVec 3, speciesVec 3) :=
    (rsum_eq_fst_snd_iff _ _).2 rfl
  rw [reducedRN_def, weakRevSixStep_nonTouching, Set.empty_union]; ext r; constructor
  · rintro ⟨hnon, hne0, r₀, hr₀, r₁, ⟨rs, hrs, rfl⟩, rfl⟩
    rcases weakRevSixStep_fast_len_le_one hr₀ hrs (mem_nonTouching_iff_notMem.1 hnon).2.1 with
      rfl | ⟨s, hs, rfl, hsupp⟩
    · rw [rsumList_nil, rsum_zero] at hnon
      exact False.elim (hr₀.2.ne_empty (mem_nonTouching_iff.1 hnon).2.2)
    · have heq4 := (isNonInteracting_weakRevSixStepRN s hs.1).1.eq_on_of_inter_support_eq
        (isNonInteracting_weakRevSixStepRN r₀ hr₀.1).2 hsupp 4 (Or.inl rfl)
      rw [rsumList_singleton] at hne0 ⊢
      rw [weakRevSixStep_productTouching] at hr₀; rw [weakRevSixStep_reactantTouching] at hs
      rcases hr₀ with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
      · rw [hs12]; simp
      · simp at heq4
      · simp at heq4
      · simp at heq4
      · rw [hs21]; simp
      · rw [hs23_4]; simp
      · simp at heq4
      · rw [hs4_31]; simp
      · exfalso; rw [hs4_4] at hne0; exact hne0 (reactionEquiv_zero_iff.2 rfl)
  · have hmk : ∀ (r₀ s res : (Fin 6 → ℕ) × (Fin 6 → ℕ)),
        r₀ ∈ productTouching weakRevSixStepRN {4, 5} →
        s ∈ reactantTouching weakRevSixStepRN {4, 5} →
        r₀ ⊕ᵣ s = res → res.1 ≠ res.2 → res.1 4 + res.1 5 = 0 → res.2 4 + res.2 5 = 0 →
        res ∈ contractedReactions weakRevSixStepRN {4, 5}
          (reactantTouching weakRevSixStepRN {4, 5}) :=
      fun r₀ s res hr₀ hs heq hne h1 h2 ↦ mem_contractedReactions_iff.2
        ⟨mem_nonTouching_pair_iff.2
          ⟨heq ▸ rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (mem_rcl_of_mem hs.1), h1, h2⟩,
          fun h ↦ hne (reactionEquiv_zero_iff.1 h), r₀, hr₀, s, mem_rcl_of_mem hs, heq⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact hmk _ _ _ (by rw [weakRevSixStep_productTouching]; simp)
        (by rw [weakRevSixStep_reactantTouching]; simp)
        hs12 (ne_of_apply_ne 0 (by simp)) (by simp) (by simp)
    · exact hmk _ _ _ (by rw [weakRevSixStep_productTouching]; simp)
        (by rw [weakRevSixStep_reactantTouching]; simp)
        hs21 (ne_of_apply_ne 1 (by simp)) (by simp) (by simp)
    · exact hmk _ _ _ (by rw [weakRevSixStep_productTouching]; simp)
        (by rw [weakRevSixStep_reactantTouching]; simp)
        hs23_4 (ne_of_apply_ne 3 (by simp)) (by simp) (by simp)
    · exact hmk _ _ _ (by rw [weakRevSixStep_productTouching]; simp)
        (by rw [weakRevSixStep_reactantTouching]; simp)
        hs4_31 (ne_of_apply_ne 3 (by simp)) (by simp) (by simp)

/-- `reducedRN weakRevSixStepRN {4, 5} (reactantTouching weakRevSixStepRN {4, 5})` is not weakly
reversible. -/
theorem not_isWeaklyReversibleSet_reducedRN_weakRevSixStepRN :
    ¬ IsWeaklyReversibleSet
      (reducedRN weakRevSixStepRN {4, 5} (reactantTouching weakRevSixStepRN {4, 5})) := by
  rw [reducedRN_weakRevSixStepRN]
  refine not_isWeaklyReversibleSet_of_forall_snd_ne
    (r := (speciesVec 1 + speciesVec 2, speciesVec 3)) (by simp) ?_
  rintro s (rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 1 (by simp)

end WeakRevSixStep

/-! ### Reversible network with an interacting species pair -/

section InteractingPair

/-- Reaction network `R = {S₁ ⇌ U₁ + U₂, S₂ ⇌ U₁, S₃ ⇌ U₂}` on `Fin 5`
(`0 = S₁, 1 = S₂, 2 = S₃, 3 = U₁, 4 = U₂`). -/
def interactingPairRN : Set ((Fin 5 → ℕ) × (Fin 5 → ℕ)) :=
  {(speciesVec 0, speciesVec 3 + speciesVec 4), (speciesVec 3 + speciesVec 4, speciesVec 0),
   (speciesVec 1, speciesVec 3), (speciesVec 3, speciesVec 1),
   (speciesVec 2, speciesVec 4), (speciesVec 4, speciesVec 2)}
lemma interactingPairRN_def :
    interactingPairRN = {(speciesVec 0, speciesVec 3 + speciesVec 4),
      (speciesVec 3 + speciesVec 4, speciesVec 0), (speciesVec 1, speciesVec 3),
      (speciesVec 3, speciesVec 1), (speciesVec 2, speciesVec 4),
      (speciesVec 4, speciesVec 2)} := Set.ext fun _ ↦ Iff.rfl

/-- `interactingPairRN` is a reaction network. -/
theorem isReactionNetwork_interactingPairRN : IsReactionNetwork interactingPairRN := by
  rw [isReactionNetwork_iff_forall_ne, interactingPairRN_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 1 (by simp)
  · exact ne_of_apply_ne 1 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 2 (by simp)

/-- `{U₁, U₂}` (`{3, 4}`) is not a set of non-interacting species in `interactingPairRN`. -/
theorem not_isNonInteracting_interactingPairRN : ¬ IsNonInteracting interactingPairRN {3, 4} := by
  intro hni
  have hmem : (speciesVec (n := 5) 0, speciesVec 3 + speciesVec 4) ∈ interactingPairRN := by
    rw [interactingPairRN_def]; simp
  have hpair := (hni _ hmem).2.2 3 (Or.inl rfl) 4 (Or.inr rfl) (by decide); simp at hpair

/-- For `interactingPairRN` and `U = {3, 4}`, `(R \ R_U) ∪ R_U = R`. -/
theorem diff_union_reactantTouching_interactingPairRN :
    (interactingPairRN \ reactantTouching interactingPairRN {3, 4}) ∪
      reactantTouching interactingPairRN {3, 4} = interactingPairRN :=
  Set.sdiff_union_of_subset (reactantTouching_subset interactingPairRN {3, 4})

/-- `interactingPairRN` is reversible. -/
theorem isReversibleSet_interactingPairRN : IsReversibleSet interactingPairRN := by
  rw [isReversibleSet_iff, interactingPairRN_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [rinv_mk]

private lemma interactingPair_reactantTouching : reactantTouching interactingPairRN {3, 4} =
    {(speciesVec 3 + speciesVec 4, speciesVec 0),
     (speciesVec 3, speciesVec 1), (speciesVec 4, speciesVec 2)} := by
  ext r; simp only [mem_reactantTouching_pair_iff, interactingPairRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢,
    by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma interactingPair_productTouching : productTouching interactingPairRN {3, 4} =
    {(speciesVec 0, speciesVec 3 + speciesVec 4),
     (speciesVec 1, speciesVec 3), (speciesVec 2, speciesVec 4)} := by
  ext r; simp only [mem_productTouching_pair_iff, interactingPairRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢,
    by rintro (rfl | rfl | rfl) <;> simp⟩

/-- For `interactingPairRN` and `U = {3, 4}`, `R_U ∩ R_U' = ∅`. -/
theorem reactantTouching_inter_productTouching_interactingPairRN :
    reactantTouching interactingPairRN {3, 4} ∩ productTouching interactingPairRN {3, 4} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro r ⟨hr, hp⟩
  rw [interactingPair_reactantTouching] at hr
  have h := (mem_productTouching_pair_iff.1 hp).2
  rcases hr with rfl | rfl | rfl <;> simp at h

/-- `nonTouching interactingPairRN {3, 4} = ∅`. -/
theorem nonTouching_interactingPairRN : nonTouching interactingPairRN {3, 4} = ∅ := by
  ext r; simp only [mem_nonTouching_pair_iff, interactingPairRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp at h1 h2

/-- `reactantTouching interactingPairRN {3, 4}` satisfies `IsBalancedFastSet` for
`interactingPairRN` and `{3, 4}`. -/
theorem isBalancedFastSet_interactingPairRN :
    IsBalancedFastSet interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4}) := by
  refine isBalancedFastSet_of_isReversibleSet_union Set.Subset.rfl ?_
  rw [productTouching_diff_union_eq_of_nonTouching_empty nonTouching_interactingPairRN]
  exact isReversibleSet_interactingPairRN

/-- For `interactingPairRN` and `U = {3, 4}`, `(R_U' \ R_U)⁻¹ = R_U`. -/
theorem rinvSet_productTouching_diff_interactingPairRN :
    rinvSet (productTouching interactingPairRN {3, 4} \
        reactantTouching interactingPairRN {3, 4}) =
      reactantTouching interactingPairRN {3, 4} := by
  refine (isBalancedFastSet_iff.1 isBalancedFastSet_interactingPairRN).1.trans
    (Set.ext fun r ↦ ⟨And.left, ?_⟩)
  exact fun hr ↦ ⟨hr, fun hp ↦ Set.notMem_empty r
    (reactantTouching_inter_productTouching_interactingPairRN ▸ ⟨hr, hp⟩)⟩

private def interactingPairFastVec (a b c : ℕ) : (Fin 5 → ℕ) × (Fin 5 → ℕ) :=
  ((a + b) • speciesVec 3 + (a + c) • speciesVec 4,
    a • speciesVec 0 + b • speciesVec 1 + c • speciesVec 2)

private lemma interactingPairFastVec_rsum (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    interactingPairFastVec a₁ b₁ c₁ ⊕ᵣ interactingPairFastVec a₂ b₂ c₂ =
      interactingPairFastVec (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i <;> fin_cases i <;> simp [interactingPairFastVec] <;> omega

private lemma interactingPairFastVec_100 :
    (speciesVec (n := 5) 3 + speciesVec 4, speciesVec 0) = interactingPairFastVec 1 0 0 := by
  ext i <;> fin_cases i <;> simp [interactingPairFastVec]
private lemma interactingPairFastVec_010 :
    (speciesVec (n := 5) 3, speciesVec 1) = interactingPairFastVec 0 1 0 := by
  ext i <;> fin_cases i <;> simp [interactingPairFastVec]
private lemma interactingPairFastVec_001 :
    (speciesVec (n := 5) 4, speciesVec 2) = interactingPairFastVec 0 0 1 := by
  ext i <;> fin_cases i <;> simp [interactingPairFastVec]

private lemma interactingPairFastVec_mem_rcl (a b c : ℕ) :
    interactingPairFastVec a b c ∈ rcl (reactantTouching interactingPairRN {3, 4}) := by
  have h000 : interactingPairFastVec 0 0 0 = (0, 0) := by
    ext i <;> fin_cases i <;> simp [interactingPairFastVec]
  have h100 : interactingPairFastVec 1 0 0 ∈ rcl (reactantTouching interactingPairRN {3, 4}) :=
    interactingPairFastVec_100 ▸ mem_rcl_of_mem (by rw [interactingPair_reactantTouching]; simp)
  have h010 : interactingPairFastVec 0 1 0 ∈ rcl (reactantTouching interactingPairRN {3, 4}) :=
    interactingPairFastVec_010 ▸ mem_rcl_of_mem (by rw [interactingPair_reactantTouching]; simp)
  have h001 : interactingPairFastVec 0 0 1 ∈ rcl (reactantTouching interactingPairRN {3, 4}) :=
    interactingPairFastVec_001 ▸ mem_rcl_of_mem (by rw [interactingPair_reactantTouching]; simp)
  have ha : ∀ x, interactingPairFastVec x 0 0 ∈
      rcl (reactantTouching interactingPairRN {3, 4}) := fun x ↦ by
    induction x with
    | zero => exact h000 ▸ zero_mem_rcl _
    | succ _ ih => simpa [interactingPairFastVec_rsum] using rsum_mem_rcl ih h100
  have hab : ∀ y, interactingPairFastVec a y 0 ∈
      rcl (reactantTouching interactingPairRN {3, 4}) := fun y ↦ by
    induction y with
    | zero => exact ha a
    | succ _ ih => simpa [interactingPairFastVec_rsum] using rsum_mem_rcl ih h010
  induction c with
  | zero => exact hab b
  | succ _ ih => simpa [interactingPairFastVec_rsum] using rsum_mem_rcl ih h001

private lemma mem_rcl_interactingPair_iff {r : (Fin 5 → ℕ) × (Fin 5 → ℕ)} :
    r ∈ rcl (reactantTouching interactingPairRN {3, 4}) ↔
      ∃ a b c, r = interactingPairFastVec a b c := by
  refine ⟨?_, fun ⟨a, b, c, hr⟩ ↦ hr ▸ interactingPairFastVec_mem_rcl a b c⟩
  rintro ⟨rs, hrs, rfl⟩
  induction rs with
  | nil => exact ⟨0, 0, 0, by ext i <;> fin_cases i <;> simp [interactingPairFastVec]⟩
  | cons s tail ih =>
    obtain ⟨a, b, c, htail⟩ := ih fun t ht ↦ hrs t (List.mem_cons_of_mem s ht)
    rw [rsumList_cons, htail]
    have hs := hrs s List.mem_cons_self; rw [interactingPair_reactantTouching] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨1 + a, b, c, ?_⟩
      simp [interactingPairFastVec_100, interactingPairFastVec_rsum]
    · refine ⟨a, 1 + b, c, ?_⟩
      simp [interactingPairFastVec_010, interactingPairFastVec_rsum]
    · refine ⟨a, b, 1 + c, ?_⟩
      simp [interactingPairFastVec_001, interactingPairFastVec_rsum]

/-- `{U₁, U₂}` is eliminable in `interactingPairRN` with respect to
`reactantTouching interactingPairRN {3, 4}`. -/
theorem isEliminable_interactingPairRN :
    IsEliminable interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4}) := by
  rw [isEliminable_iff]; refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  obtain ⟨a, b, c, rfl⟩ := mem_rcl_interactingPair_iff.1 hr₁
  have hsum_rcl : r₀ ⊕ᵣ interactingPairFastVec a b c ∈ rcl interactingPairRN :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
      (rcl_mono (reactantTouching_subset interactingPairRN {3, 4}) hr₁)
  have hf3 : (r₀ ⊕ᵣ interactingPairFastVec a b c).1 3 = 0 := by
    by_contra hne; exact hnot ⟨hsum_rcl, 3, Or.inl rfl, hne⟩
  have hf4 : (r₀ ⊕ᵣ interactingPairFastVec a b c).1 4 = 0 := by
    by_contra hne; exact hnot ⟨hsum_rcl, 4, Or.inr rfl, hne⟩
  have hmk : ∀ (x y z : ℕ),
      (r₀ ⊕ᵣ interactingPairFastVec (a + x) (b + y) (c + z)).1 3 +
        (r₀ ⊕ᵣ interactingPairFastVec (a + x) (b + y) (c + z)).1 4 = 0 →
      (r₀ ⊕ᵣ interactingPairFastVec (a + x) (b + y) (c + z)).2 3 +
        (r₀ ⊕ᵣ interactingPairFastVec (a + x) (b + y) (c + z)).2 4 = 0 →
      r₀ ⊕ᵣ interactingPairFastVec a b c ⊕ᵣ interactingPairFastVec x y z ∈
        nonTouching (rcl interactingPairRN) {3, 4} := by
    intro x y z h1 h2
    have hr₂R := rcl_mono (reactantTouching_subset interactingPairRN {3, 4})
      (interactingPairFastVec_mem_rcl x y z)
    rw [rsum_assoc, interactingPairFastVec_rsum]
    exact mem_nonTouching_pair_iff.2 ⟨interactingPairFastVec_rsum a b c x y z ▸
      rsum_assoc r₀ (interactingPairFastVec a b c) _ ▸ rsum_mem_rcl hsum_rcl hr₂R, h1, h2⟩
  rw [interactingPair_productTouching] at hr₀; rcases hr₀ with rfl | rfl | rfl
  · have hab : a + b - 1 = 0 := by simpa [interactingPairFastVec] using hf3
    have hac : a + c - 1 = 0 := by simpa [interactingPairFastVec] using hf4
    exact ⟨interactingPairFastVec 0 (1 - a - b) (1 - a - c),
      interactingPairFastVec_mem_rcl _ _ _,
      hmk _ _ _ (by simp [interactingPairFastVec]; omega)
        (by simp [interactingPairFastVec]; omega)⟩
  · have hb1 : a + b - 1 = 0 := by simpa [interactingPairFastVec] using hf3
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by simpa [interactingPairFastVec] using hf4
    exact ⟨interactingPairFastVec 0 (1 - b) 0, interactingPairFastVec_mem_rcl _ _ _,
      hmk _ _ _ (by simp [interactingPairFastVec]; omega)
        (by simp [interactingPairFastVec]; omega)⟩
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa [interactingPairFastVec] using hf3
    have hc1 : 0 + c - 1 = 0 := by simpa [interactingPairFastVec] using hf4
    exact ⟨interactingPairFastVec 0 0 (1 - c), interactingPairFastVec_mem_rcl _ _ _,
      hmk _ _ _ (by simp [interactingPairFastVec]; omega)
        (by simp [interactingPairFastVec]; omega)⟩

/-- `reducedRN interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4}) =
{S₁ → S₂ + S₃}`. -/
theorem reducedRN_interactingPairRN :
    reducedRN interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4}) =
      {(speciesVec 0, speciesVec 1 + speciesVec 2)} := by
  rw [reducedRN_def, nonTouching_interactingPairRN, Set.empty_union]; ext r; constructor
  · rintro ⟨hnon, hne0, r₀, hr₀, r₁, hr₁, rfl⟩
    obtain ⟨a, b, c, rfl⟩ := mem_rcl_interactingPair_iff.1 hr₁
    obtain ⟨_, h1, h2⟩ := mem_nonTouching_pair_iff.1 hnon
    rw [interactingPair_productTouching] at hr₀; rcases hr₀ with rfl | rfl | rfl
    · have hf : (a + b - 1) + (a + c - 1) = 0 := by simpa [interactingPairFastVec] using h1
      have hs : (1 - (a + b)) + (1 - (a + c)) = 0 := by simpa [interactingPairFastVec] using h2
      rcases (by omega : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exfalso; apply hne0; rw [reactionEquiv_zero_iff]
        ext i; fin_cases i <;> simp [interactingPairFastVec]
      · rw [Set.mem_singleton_iff]; ext i <;> fin_cases i <;> simp [interactingPairFastVec]
    · have hf : (a + b - 1) + (a + c) = 0 := by simpa [interactingPairFastVec] using h1
      have hs : 1 - (a + b) = 0 := by simpa [interactingPairFastVec] using h2
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 0 := by omega
      exfalso; apply hne0; rw [reactionEquiv_zero_iff]
      ext i; fin_cases i <;> simp [interactingPairFastVec]
    · have hf : (a + b) + (a + c - 1) = 0 := by simpa [interactingPairFastVec] using h1
      have hs : 1 - (a + c) = 0 := by simpa [interactingPairFastVec] using h2
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 1 := by omega
      exfalso; apply hne0; rw [reactionEquiv_zero_iff]
      ext i; fin_cases i <;> simp [interactingPairFastVec]
  · rintro rfl
    have heq :
        (speciesVec (n := 5) 0, speciesVec 3 + speciesVec 4) ⊕ᵣ interactingPairFastVec 0 1 1 =
          (speciesVec 0, speciesVec 1 + speciesVec 2) := by
      ext i <;> fin_cases i <;> simp [interactingPairFastVec]
    have hr₀ : (speciesVec (n := 5) 0, speciesVec 3 + speciesVec 4) ∈
        productTouching interactingPairRN {3, 4} := by
      rw [interactingPair_productTouching]; simp
    have hr₁ := interactingPairFastVec_mem_rcl 0 1 1
    exact mem_contractedReactions_iff.2
      ⟨mem_nonTouching_pair_iff.2 ⟨heq ▸ rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
        (rcl_mono (reactantTouching_subset interactingPairRN {3, 4}) hr₁), by simp, by simp⟩,
      fun h ↦ ne_of_apply_ne 0 (by simp) (reactionEquiv_zero_iff.1 h),
      (speciesVec 0, speciesVec 3 + speciesVec 4), hr₀, interactingPairFastVec 0 1 1, hr₁, heq⟩

/-- `reducedRN interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4})` is not weakly
reversible. -/
theorem not_isWeaklyReversibleSet_reducedRN_interactingPairRN :
    ¬ IsWeaklyReversibleSet
      (reducedRN interactingPairRN {3, 4} (reactantTouching interactingPairRN {3, 4})) := by
  rw [reducedRN_interactingPairRN]
  refine not_isWeaklyReversibleSet_of_forall_fst_ne (Set.mem_singleton _) fun s hs ↦ ?_
  rw [Set.mem_singleton_iff] at hs; subst hs; exact ne_of_apply_ne 0 (by simp)

end InteractingPair

end ReactionNetwork
end Papers.arxiv_2105_04353
