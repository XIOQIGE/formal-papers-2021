module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2103_14358.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partition Profile Set-Systems and Size-Ordered Exchange

Section 4 of Frankl, Pach, and Pálvölgyi, *Exchange properties of finite set-systems*
(`main.tex`, `arXiv:2103.14358v3`), constructing atomic
downward-closed partition-profile set-systems on `Fin m × Fin k` satisfying `HasSizeExchange`
with exact rank `m + 2 ^ (k - 2)` under standard Lean axioms inside
`namespace Papers.arxiv_2103_14358`.

## Main declarations

* `sizePart`, `exactPartProfile`, `atLeastPartProfile`, `exactProfileVec`, `atLeastProfileVec`,
  `card_eq_sum_mul_exactPartProfile`, `card_eq_sum_atLeastPartProfile`, `exactPartProfile_eq_sub`.
* `sizeExchangeGridFamily`, `sizeProfileCap`, `IsProfileSaturated`,
  `atLeastPartProfile_insert_of_mem_sdiff`, `sizeExchangeExtremalSet`,
  `setSystemRank_sizeExchangeGridFamily`.
* `IsBlockedSizePair`, `IsSizeExchangeCounterexample`, `IsMaximalSizeCounterexample`,
  `exists_isMaximalSizeCounterexample_nonempty_and_card_one`,
  `exists_isBlockedSizePair_right_card_gt_one_imp_eq_one`,
  `exists_isMaximalSizeCounterexample_right_card_gt_one_imp_eq_one`,
  `sizeTruncLevel`, `truncateSizeA`, `truncateSizeB`,
  `isBlockedSizePair_truncateSize_and_card_lt`,
  `exists_isBlockedSizePair_exactPartProfile_zero_ne_atLeastPartProfile`,
  `hasSizeExchange_sizeExchangeGridFamily`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 4 (`main.tex` lines 357–495): `sizeExchangeGridFamily`,
  `setSystemRank_sizeExchangeGridFamily`, Claims 4.1–4.4
  (`exists_isMaximalSizeCounterexample_nonempty_and_card_one`,
  `exists_isBlockedSizePair_right_card_gt_one_imp_eq_one`,
  `exists_isMaximalSizeCounterexample_right_card_gt_one_imp_eq_one`,
  `isBlockedSizePair_truncateSize_and_card_lt`, with Claim 4.4(ii) at line 479 and
  `s_B(1) ≤ m - s_A(j)` at line 492), and `hasSizeExchange_sizeExchangeGridFamily`.

## Formalization notes

* **Strict inequality in Claim 4.4(ii) (`main.tex` line 479)**: In `arXiv:2103.14358v3`,
  Claim 4.4(ii) states `p_B(0) ≥ s_A(j)` (updating `p_B(0) = s_A(j)` from `v1`), and
  `isBlockedSizePair_truncateSize_and_card_lt` establishes `s_{A*}(j) ≤ p_{B*}(0)` together with
  `s_{B*}(1) ≤ m - s_{A*}(j)` (line 492), accounting for blocks with `1 < |A* ∩ X_t| < j` that
  may also be disjoint from `B*`. The witness
  `exists_isBlockedSizePair_exactPartProfile_zero_ne_atLeastPartProfile` exhibits strict
  inequality `s_A(j) < p_B(0)` (`2 < 3` at `m = 8, k = 5`, `j = 3`), showing that Claim 4.4(ii)'s
  `p_B(0) ≥ s_A(j)` in `v3` cannot be tightened to equality.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset

/-! ### 1. Partition Blocks and Profile Vectors -/

section Profiles

variable {m k : ℕ}

/-- The `t`-th partition block `{t} × Fin k` of `Fin m × Fin k`. -/
@[expose] def sizePart (m k : ℕ) (t : Fin m) : Finset (Fin m × Fin k) :=
  univ.filter fun p ↦ p.1 = t

theorem sizePart_def (m k : ℕ) (t : Fin m) :
    sizePart m k t = univ.filter fun p ↦ p.1 = t := by
  rw [sizePart]

@[simp, grind =]
theorem mem_sizePart_iff {t : Fin m} {p : Fin m × Fin k} :
    p ∈ sizePart m k t ↔ p.1 = t := by
  simp [sizePart]

private lemma card_slice_interval {a d : ℕ} (had : a + d ≤ k) (t₀ : Fin m) :
    #((sizePart m k t₀).filter fun p ↦ a ≤ p.2.1 ∧ p.2.1 < a + d) = d := by
  let emb : Fin d ↪ Fin m × Fin k := ⟨fun y ↦ (t₀, ⟨a + y.1, by omega⟩), fun y₁ y₂ h ↦ by
    injection h with _ h2
    have hv := Fin.mk.inj h2
    exact Fin.ext (by omega)⟩
  have heq :
      ((sizePart m k t₀).filter fun p ↦ a ≤ p.2.1 ∧ p.2.1 < a + d) = univ.map emb := by
    ext ⟨t, y⟩
    simp only [mem_filter, mem_sizePart_iff, mem_map, mem_univ, true_and]
    refine ⟨fun ⟨ht, hy1, _⟩ ↦ ⟨⟨y.1 - a, by omega⟩, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    · subst ht
      exact Prod.ext rfl (Fin.ext (Nat.add_sub_of_le hy1))
    · have hzy : a + z.1 = y.1 := congrArg (fun p : Fin m × Fin k ↦ p.2.1) hz
      exact ⟨(congrArg Prod.fst hz).symm, by omega, by omega⟩
  rw [heq, card_map, card_univ, Fintype.card_fin]

/-- Each partition block `sizePart m k t` has exact cardinality `k`. -/
@[simp]
theorem card_sizePart (m k : ℕ) (t : Fin m) : #(sizePart m k t) = k := by
  have h := card_slice_interval (m := m) (k := k) (a := 0) (d := k) (by omega) t
  rwa [filter_true_of_mem fun _ _ ↦ ⟨Nat.zero_le _, by simp⟩] at h

/-- Distinct partition blocks `sizePart m k t₁` and `sizePart m k t₂` are disjoint. -/
theorem disjoint_sizePart {t₁ t₂ : Fin m} (hne : t₁ ≠ t₂) :
    Disjoint (sizePart m k t₁) (sizePart m k t₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_sizePart_iff.mp h₁).symm.trans (mem_sizePart_iff.mp h₂))

/-- The partition blocks `sizePart m k t` cover `Fin m × Fin k`. -/
theorem biUnion_sizePart (m k : ℕ) :
    (univ : Finset (Fin m)).biUnion (sizePart m k) = univ := by
  ext p
  simp

private lemma biUnion_inter_sizePart (f : Fin m → Finset (Fin m × Fin k))
    (hf : ∀ t, f t ⊆ sizePart m k t) (t : Fin m) :
    univ.biUnion f ∩ sizePart m k t = f t := by
  ext x
  simp only [mem_inter, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨⟨t', hxt'⟩, hxt⟩ ↦
      ((mem_sizePart_iff.mp (hf t' hxt')).symm.trans (mem_sizePart_iff.mp hxt)) ▸ hxt',
    fun hx ↦ ⟨⟨t, hx⟩, hf t hx⟩⟩

private lemma card_inter_sizePart_le (A : Finset (Fin m × Fin k)) (t : Fin m) :
    #(A ∩ sizePart m k t) ≤ k :=
  (card_le_card inter_subset_right).trans_eq (card_sizePart m k t)

private lemma card_eq_sum_inter_sizePart (A : Finset (Fin m × Fin k)) :
    #A = ∑ t : Fin m, #(A ∩ sizePart m k t) := by
  have hunion : (univ : Finset (Fin m)).biUnion (fun t ↦ A ∩ sizePart m k t) = A := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_sizePart_iff]
    exact ⟨fun ⟨_, hpA, _⟩ ↦ hpA, fun hpA ↦ ⟨p.1, hpA, rfl⟩⟩
  exact (congrArg Finset.card hunion.symm).trans (card_biUnion fun _ _ _ _ hne ↦
    (disjoint_sizePart hne).mono inter_subset_right inter_subset_right)

/-- Exact part-intersection profile `p_A(i)`: blocks meeting `A` in precisely `i` elements. -/
@[expose] def exactPartProfile (A : Finset (Fin m × Fin k)) (i : ℕ) : ℕ :=
  #(univ.filter fun t : Fin m ↦ #(A ∩ sizePart m k t) = i)

theorem exactPartProfile_def (A : Finset (Fin m × Fin k)) (i : ℕ) :
    exactPartProfile A i = #(univ.filter fun t : Fin m ↦ #(A ∩ sizePart m k t) = i) := by
  rw [exactPartProfile]

/-- Cumulative part-intersection profile `s_A(i)`: blocks meeting `A` in at least `i` elements. -/
@[expose] def atLeastPartProfile (A : Finset (Fin m × Fin k)) (i : ℕ) : ℕ :=
  #(univ.filter fun t : Fin m ↦ i ≤ #(A ∩ sizePart m k t))

theorem atLeastPartProfile_def (A : Finset (Fin m × Fin k)) (i : ℕ) :
    atLeastPartProfile A i = #(univ.filter fun t : Fin m ↦ i ≤ #(A ∩ sizePart m k t)) := by
  rw [atLeastPartProfile]

private lemma atLeastPartProfile_eq_sum_ite (A : Finset (Fin m × Fin k)) (i : ℕ) :
    atLeastPartProfile A i = ∑ t : Fin m, if i ≤ #(A ∩ sizePart m k t) then 1 else 0 := by
  rw [atLeastPartProfile_def, card_filter]

/-- Descending `(k + 1)`-tuple exact profile vector `(p_A(k), ..., p_A(0))`. -/
@[expose] def exactProfileVec (A : Finset (Fin m × Fin k)) : Fin (k + 1) → ℕ :=
  fun r ↦ exactPartProfile A (k - r.1)

theorem exactProfileVec_def (A : Finset (Fin m × Fin k)) :
    exactProfileVec A = fun r ↦ exactPartProfile A (k - r.1) := rfl

@[simp]
theorem exactProfileVec_apply (A : Finset (Fin m × Fin k)) (r : Fin (k + 1)) :
    exactProfileVec A r = exactPartProfile A (k - r.1) := rfl

/-- Descending `(k + 1)`-tuple cumulative profile vector `(s_A(k), ..., s_A(0))`. -/
@[expose] def atLeastProfileVec (A : Finset (Fin m × Fin k)) : Fin (k + 1) → ℕ :=
  fun r ↦ atLeastPartProfile A (k - r.1)

theorem atLeastProfileVec_def (A : Finset (Fin m × Fin k)) :
    atLeastProfileVec A = fun r ↦ atLeastPartProfile A (k - r.1) := rfl

@[simp]
theorem atLeastProfileVec_apply (A : Finset (Fin m × Fin k)) (r : Fin (k + 1)) :
    atLeastProfileVec A r = atLeastPartProfile A (k - r.1) := rfl

/-- Every block intersects `A` in at least `0` elements, so `s_A(0) = m`. -/
@[simp]
theorem atLeastPartProfile_zero (A : Finset (Fin m × Fin k)) : atLeastPartProfile A 0 = m := by
  simp [atLeastPartProfile]

/-- `p_A(0)` counts the blocks `sizePart m k t` disjoint from `A`. -/
theorem exactPartProfile_zero_eq_card_disjoint (A : Finset (Fin m × Fin k)) :
    exactPartProfile A 0 = #(univ.filter fun t : Fin m ↦ Disjoint A (sizePart m k t)) := by
  simp only [exactPartProfile, card_eq_zero, disjoint_iff_inter_eq_empty]

/-- For `k < i`, no block of size `k` can meet `A` in `i` elements, so `s_A(i) = 0`. -/
theorem atLeastPartProfile_eq_zero_of_gt {i : ℕ} (A : Finset (Fin m × Fin k)) (hi : k < i) :
    atLeastPartProfile A i = 0 := by
  rw [atLeastPartProfile_def, card_eq_zero, filter_eq_empty_iff]
  exact fun t _ hle ↦ absurd (hle.trans (card_inter_sizePart_le A t)) (by omega)

private lemma atLeastPartProfile_anti (A : Finset (Fin m × Fin k)) :
    Antitone (atLeastPartProfile A) := fun _ _ hij ↦
  card_le_card fun _ ht ↦ mem_filter.mpr ⟨mem_univ _, hij.trans (mem_filter.mp ht).2⟩

private lemma atLeastPartProfile_mono {A B : Finset (Fin m × Fin k)} (hAB : A ⊆ B) (i : ℕ) :
    atLeastPartProfile A i ≤ atLeastPartProfile B i :=
  card_le_card fun t ht ↦ mem_filter.mpr
    ⟨mem_univ t, (mem_filter.mp ht).2.trans (card_le_card (inter_subset_inter_right hAB))⟩

private lemma atLeastPartProfile_le (A : Finset (Fin m × Fin k)) (i : ℕ) :
    atLeastPartProfile A i ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin m)

/-- For every `i : ℕ`, `s_A(i) = ∑ j ∈ Icc i k, p_A(j)`. -/
theorem atLeastPartProfile_eq_sum_exactPartProfile (A : Finset (Fin m × Fin k)) (i : ℕ) :
    atLeastPartProfile A i = ∑ j ∈ Icc i k, exactPartProfile A j := by
  have hunion :
      (Icc i k).biUnion (fun j ↦ univ.filter fun t : Fin m ↦ #(A ∩ sizePart m k t) = j) =
        univ.filter fun t : Fin m ↦ i ≤ #(A ∩ sizePart m k t) := by
    ext t
    simp only [mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, ⟨hij, _⟩, htj⟩ ↦ htj ▸ hij,
      fun hti ↦ ⟨#(A ∩ sizePart m k t), ⟨hti, card_inter_sizePart_le A t⟩, rfl⟩⟩
  rw [atLeastPartProfile_def, ← hunion, card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr
    fun _ h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)]
  rfl

/-- Exact cardinality decomposition `#A = ∑ i ∈ Icc 1 k, i * p_A(i)`. -/
theorem card_eq_sum_mul_exactPartProfile (A : Finset (Fin m × Fin k)) :
    #A = ∑ i ∈ Icc 1 k, i * exactPartProfile A i := by
  rw [card_eq_sum_inter_sizePart, ← sum_fiberwise_of_maps_to (s := univ) (t := Icc 0 k)
    (g := fun t : Fin m ↦ #(A ∩ sizePart m k t)) (fun t _ ↦ mem_Icc.mpr ⟨Nat.zero_le _,
      card_inter_sizePart_le A t⟩), sum_congr rfl (g := fun i ↦ i * exactPartProfile A i)
    fun i _ ↦ by rw [sum_congr rfl (g := fun _ ↦ i) fun x hx ↦ (mem_filter.mp hx).2,
      sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, exactPartProfile_def]]
  have hsplit : Icc 0 k = insert 0 (Icc 1 k) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by rw [mem_Icc]; omega), Nat.zero_mul, Nat.zero_add]

/-- Layer-cake cardinality identity `#A = ∑ i ∈ Icc 1 k, s_A(i)`. -/
theorem card_eq_sum_atLeastPartProfile (A : Finset (Fin m × Fin k)) :
    #A = ∑ i ∈ Icc 1 k, atLeastPartProfile A i := by
  simp_rw [atLeastPartProfile_eq_sum_ite]
  rw [sum_comm, card_eq_sum_inter_sizePart]
  refine sum_congr rfl fun t _ ↦ ?_
  have := card_inter_sizePart_le A t
  rw [← card_filter, show (Icc 1 k).filter (fun i ↦ i ≤ #(A ∩ sizePart m k t)) =
    Icc 1 #(A ∩ sizePart m k t) by ext i; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]
  omega

/-- Exact difference identity `p_A(i) = s_A(i) - s_A(i + 1)` for every `i : ℕ`. -/
theorem exactPartProfile_eq_sub (A : Finset (Fin m × Fin k)) (i : ℕ) :
    exactPartProfile A i = atLeastPartProfile A i - atLeastPartProfile A (i + 1) := by
  have hsub : (univ.filter fun t : Fin m ↦ i + 1 ≤ #(A ∩ sizePart m k t)) ⊆
      (univ.filter fun t : Fin m ↦ i ≤ #(A ∩ sizePart m k t)) :=
    fun t ht ↦ mem_filter.mpr ⟨mem_univ t, Nat.le_of_succ_le (mem_filter.mp ht).2⟩
  have hsdiff : (univ.filter fun t : Fin m ↦ i ≤ #(A ∩ sizePart m k t)) \
      (univ.filter fun t : Fin m ↦ i + 1 ≤ #(A ∩ sizePart m k t)) =
      (univ.filter fun t : Fin m ↦ #(A ∩ sizePart m k t) = i) := by
    ext t
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    omega
  rw [exactPartProfile_def, ← hsdiff, card_sdiff_of_subset hsub, ← atLeastPartProfile_def,
    ← atLeastPartProfile_def]

end Profiles

/-! ### 2. Profile Family `sizeExchangeGridFamily`, Saturation, and Exact Rank -/

section GridFamily

variable {m k : ℕ}

/-- The partition-profile set-system on `Fin m × Fin k`: subsets `A` with `s_A(k) ≤ 1` and
`s_A(i) ≤ 2 ^ (k - 1 - i)` for every `2 ≤ i ≤ k - 1`. -/
def sizeExchangeGridFamily (m k : ℕ) : Finset (Finset (Fin m × Fin k)) :=
  univ.filter fun A : Finset (Fin m × Fin k) ↦
    atLeastPartProfile A k ≤ 1 ∧
      ∀ i : Fin k, 2 ≤ i.1 → atLeastPartProfile A i.1 ≤ 2 ^ (k - 1 - i.1)

theorem sizeExchangeGridFamily_def (m k : ℕ) :
    sizeExchangeGridFamily m k = univ.filter fun A : Finset (Fin m × Fin k) ↦
      atLeastPartProfile A k ≤ 1 ∧
        ∀ i : Fin k, 2 ≤ i.1 → atLeastPartProfile A i.1 ≤ 2 ^ (k - 1 - i.1) := by
  rw [sizeExchangeGridFamily]

@[simp, grind =]
theorem mem_sizeExchangeGridFamily_iff {A : Finset (Fin m × Fin k)} :
    A ∈ sizeExchangeGridFamily m k ↔ atLeastPartProfile A k ≤ 1 ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → atLeastPartProfile A i ≤ 2 ^ (k - 1 - i) := by
  simp only [sizeExchangeGridFamily, mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ ↦
    ⟨fun h i hi₂ hik ↦ h ⟨i, by omega⟩ hi₂, fun h i hi₂ ↦ h i.1 hi₂ (by omega)⟩

/-- Profile capacity bound `sizeProfileCap m k i` at threshold `i`. -/
@[expose] def sizeProfileCap (m k i : ℕ) : ℕ :=
  if i ≤ 1 then m else if i ≤ k - 1 then 2 ^ (k - 1 - i) else if i = k then 1 else 0

theorem sizeProfileCap_def (m k i : ℕ) : sizeProfileCap m k i =
    if i ≤ 1 then m else if i ≤ k - 1 then 2 ^ (k - 1 - i) else if i = k then 1 else 0 := by
  rw [sizeProfileCap]

@[simp]
theorem sizeProfileCap_one (m k : ℕ) : sizeProfileCap m k 1 = m := by
  simp [sizeProfileCap]

/-- For `2 ≤ i ≤ k - 1`, `sizeProfileCap m k i = 2 ^ (k - 1 - i)`. -/
theorem sizeProfileCap_of_two_le_le_sub_one (m : ℕ) {i : ℕ} (hi₂ : 2 ≤ i) (hik : i ≤ k - 1) :
    sizeProfileCap m k i = 2 ^ (k - 1 - i) := by
  rw [sizeProfileCap_def]
  split_ifs <;> omega

/-- For `2 ≤ k`, `sizeProfileCap m k k = 1`. -/
theorem sizeProfileCap_self (m : ℕ) (hk : 2 ≤ k) : sizeProfileCap m k k = 1 := by
  rw [sizeProfileCap_def]
  split_ifs <;> omega

/-- Saturation of the cumulative profile `s_A(i)` at threshold `i`. -/
def IsProfileSaturated (m k : ℕ) (A : Finset (Fin m × Fin k)) (i : ℕ) : Prop :=
  atLeastPartProfile A i = sizeProfileCap m k i

theorem isProfileSaturated_def (m k : ℕ) (A : Finset (Fin m × Fin k)) (i : ℕ) :
    IsProfileSaturated m k A i ↔ atLeastPartProfile A i = sizeProfileCap m k i := Iff.rfl

/-- `IsProfileSaturated m k A 1` holds iff `s_A(1) = m`. -/
theorem isProfileSaturated_one_iff {A : Finset (Fin m × Fin k)} :
    IsProfileSaturated m k A 1 ↔ atLeastPartProfile A 1 = m := by
  simp [IsProfileSaturated]

/-- For `2 ≤ i ≤ k - 1`, `IsProfileSaturated m k A i` holds iff `s_A(i) = 2 ^ (k - 1 - i)`. -/
theorem isProfileSaturated_of_two_le_iff {i : ℕ} {A : Finset (Fin m × Fin k)}
    (hi₂ : 2 ≤ i) (hik : i ≤ k - 1) :
    IsProfileSaturated m k A i ↔ atLeastPartProfile A i = 2 ^ (k - 1 - i) := by
  rw [isProfileSaturated_def, sizeProfileCap_of_two_le_le_sub_one m hi₂ hik]

/-- For `2 ≤ k`, `IsProfileSaturated m k A k` holds iff `s_A(k) = 1`. -/
theorem isProfileSaturated_self_iff {A : Finset (Fin m × Fin k)} (hk : 2 ≤ k) :
    IsProfileSaturated m k A k ↔ atLeastPartProfile A k = 1 := by
  rw [isProfileSaturated_def, sizeProfileCap_self m hk]

/-- For `2 ≤ k`, `A ∈ sizeExchangeGridFamily m k` iff `s_A(i) ≤ sizeProfileCap m k i` for every
`i`. -/
theorem mem_sizeExchangeGridFamily_iff_le_cap (hk : 2 ≤ k) {A : Finset (Fin m × Fin k)} :
    A ∈ sizeExchangeGridFamily m k ↔ ∀ i, atLeastPartProfile A i ≤ sizeProfileCap m k i := by
  rw [mem_sizeExchangeGridFamily_iff]
  refine ⟨fun ⟨hk_le, hmid⟩ i ↦ ?_, fun hall ↦
    ⟨by simpa [sizeProfileCap_self m hk] using hall k,
     fun i hi₂ hik ↦ by simpa [sizeProfileCap_of_two_le_le_sub_one m hi₂ hik] using hall i⟩⟩
  by_cases hi1 : i ≤ 1
  · have hcap : sizeProfileCap m k i = m := by
      rw [sizeProfileCap_def]
      split_ifs
      omega
    rw [hcap]
    exact atLeastPartProfile_le A i
  · by_cases hik1 : i ≤ k - 1
    · rw [sizeProfileCap_of_two_le_le_sub_one m (by omega) hik1]
      exact hmid i (by omega) hik1
    · by_cases hik : i = k
      · subst hik
        rwa [sizeProfileCap_self m hk]
      · rw [atLeastPartProfile_eq_zero_of_gt A (by omega)]
        exact Nat.zero_le _

/-- Inserting `b ∈ sizePart m k t \ A` increments `atLeastPartProfile` by `1` at
`#(A ∩ sizePart m k t) + 1` and leaves `atLeastPartProfile` unchanged at all other indices. -/
theorem atLeastPartProfile_insert_of_mem_sdiff (A : Finset (Fin m × Fin k)) {t : Fin m}
    {b : Fin m × Fin k} (hb : b ∈ sizePart m k t \ A) (j : ℕ) :
    atLeastPartProfile (insert b A) j =
      atLeastPartProfile A j + if j = #(A ∩ sizePart m k t) + 1 then 1 else 0 := by
  obtain ⟨hbt, hbA⟩ := mem_sdiff.mp hb
  rw [atLeastPartProfile_eq_sum_ite, atLeastPartProfile_eq_sum_ite,
    ← add_sum_erase univ _ (mem_univ t), ← add_sum_erase univ _ (mem_univ t),
    insert_inter_of_mem hbt, card_insert_of_notMem fun h ↦ hbA (mem_inter.mp h).1]
  have hrest : ∑ x ∈ univ.erase t, (if j ≤ #(insert b A ∩ sizePart m k x) then 1 else 0) =
      ∑ x ∈ univ.erase t, (if j ≤ #(A ∩ sizePart m k x) then 1 else 0) :=
    sum_congr rfl fun x hx ↦ by
      rw [insert_inter_of_notMem fun hbx ↦ ne_of_mem_erase hx
        ((mem_sizePart_iff.mp hbx).symm.trans (mem_sizePart_iff.mp hbt))]
  rw [hrest]
  split_ifs <;> omega

/-- `sizeExchangeGridFamily m k` is downward closed (`IsLowerSet`) for all `m, k : ℕ`. -/
theorem isLowerSet_sizeExchangeGridFamily (m k : ℕ) :
    IsLowerSet ((sizeExchangeGridFamily m k) : Set (Finset (Fin m × Fin k))) :=
  fun _ _ hBA hA ↦ by
    rw [mem_coe, mem_sizeExchangeGridFamily_iff] at hA ⊢
    exact ⟨(atLeastPartProfile_mono hBA k).trans hA.1,
      fun i hi₂ hik ↦ (atLeastPartProfile_mono hBA i).trans (hA.2 i hi₂ hik)⟩

/-- Whenever `1 ≤ k`, `sizeExchangeGridFamily m k` is an atomic family on `Fin m × Fin k`. -/
theorem isAtomicFamily_sizeExchangeGridFamily (m : ℕ) (hk : 1 ≤ k) :
    IsAtomicFamily (sizeExchangeGridFamily m k) := by
  have h0 : ∀ i, 1 ≤ i → atLeastPartProfile (∅ : Finset (Fin m × Fin k)) i = 0 := fun i hi ↦ by
    rw [atLeastPartProfile_def, card_eq_zero, filter_eq_empty_iff]
    simp
    omega
  refine isAtomicFamily_iff.mpr ⟨mem_sizeExchangeGridFamily_iff.mpr ⟨by rw [h0 k hk]; omega,
    fun i hi₂ _ ↦ by rw [h0 i (by omega)]; exact Nat.zero_le _⟩, fun p ↦ ?_⟩
  have hp : ∀ j, 1 ≤ j → atLeastPartProfile ({p} : Finset (Fin m × Fin k)) j =
      if j = 1 then 1 else 0 := fun j hj ↦ by
    simpa [h0 j hj] using
      atLeastPartProfile_insert_of_mem_sdiff (m := m) (k := k) (t := p.1) (b := p) ∅ (by simp) j
  refine mem_sizeExchangeGridFamily_iff.mpr ⟨by rw [hp k hk]; split_ifs <;> omega,
    fun i hi₂ _ ↦ by rw [hp i (by omega)]; split_ifs <;> [omega; exact Nat.zero_le _]⟩

/-- Explicit maximum-cardinality member of `sizeExchangeGridFamily m k`. -/
@[expose] def sizeExchangeExtremalSet (m k : ℕ) : Finset (Fin m × Fin k) :=
  univ.filter fun p ↦ p.2.1 <
    if p.1.1 = 0 then k
    else max 1 (((Icc 2 (k - 2)).filter fun i ↦ p.1.1 < 2 ^ (k - 1 - i)).sup id)

theorem sizeExchangeExtremalSet_def (m k : ℕ) : sizeExchangeExtremalSet m k =
    univ.filter fun p ↦ p.2.1 < if p.1.1 = 0 then k else
      max 1 (((Icc 2 (k - 2)).filter fun i ↦ p.1.1 < 2 ^ (k - 1 - i)).sup id) := by
  rw [sizeExchangeExtremalSet]

private abbrev sizeQuota (k t : ℕ) : ℕ :=
  if t = 0 then k else max 1 (((Icc 2 (k - 2)).filter fun i ↦ t < 2 ^ (k - 1 - i)).sup id)

private lemma sizeQuota_le (hk : 1 ≤ k) (t : ℕ) : sizeQuota k t ≤ k := by
  dsimp only [sizeQuota]
  split_ifs
  · exact le_rfl
  · exact max_le hk (Finset.sup_le fun i hi ↦ by
      dsimp only [id]
      have := (mem_Icc.mp (mem_filter.mp hi).1).2
      omega)

private lemma le_sizeQuota_iff {i t : ℕ} (hi₂ : 2 ≤ i) (hik : i ≤ k - 1) :
    i ≤ sizeQuota k t ↔ t < 2 ^ (k - 1 - i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [sizeQuota, ↓reduceIte]
    exact ⟨fun _ ↦ Nat.pos_of_ne_zero (by positivity), fun _ ↦ by omega⟩
  · simp only [sizeQuota, ht.ne', ↓reduceIte]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hsup : i ≤ ((Icc 2 (k - 2)).filter fun r ↦ t < 2 ^ (k - 1 - r)).sup id := by omega
      have hne : ((Icc 2 (k - 2)).filter fun r ↦ t < 2 ^ (k - 1 - r)).Nonempty := by
        by_contra hemp
        simp [not_nonempty_iff_eq_empty.mp hemp] at hsup
        omega
      obtain ⟨r, hr, hreq⟩ := exists_mem_eq_sup _ hne id
      rw [hreq] at hsup
      dsimp only [id] at hsup
      exact (mem_filter.mp hr).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have hik2 : i ≤ k - 2 := by
        by_contra!
        obtain rfl : i = k - 1 := by omega
        simp at hlt
        omega
      exact (Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi₂, hik2⟩, hlt⟩)).trans
        (le_max_right _ _)

private lemma card_extremal_inter (hk : 1 ≤ k) (t : Fin m) :
    #(sizeExchangeExtremalSet m k ∩ sizePart m k t) = sizeQuota k t.1 := by
  have heq : sizeExchangeExtremalSet m k ∩ sizePart m k t =
      (sizePart m k t).filter fun p ↦ 0 ≤ p.2.1 ∧ p.2.1 < 0 + sizeQuota k t.1 := by
    ext ⟨t', y⟩
    simp only [sizeExchangeExtremalSet, sizeQuota, mem_inter, mem_filter, mem_univ,
      true_and, mem_sizePart_iff, Nat.zero_le, Nat.zero_add]
    exact ⟨fun ⟨hy, ht⟩ ↦ ⟨ht, ht ▸ hy⟩, fun ⟨ht, hy⟩ ↦ ⟨ht.symm ▸ hy, ht⟩⟩
  rw [heq, card_slice_interval (by simpa using sizeQuota_le hk t.1)]

private lemma atLeast_extremal_top (hk : 3 ≤ k) (hm : 1 ≤ m) :
    atLeastPartProfile (sizeExchangeExtremalSet m k) k = 1 := by
  have hcard := card_extremal_inter (m := m) (by omega : 1 ≤ k)
  have heq : (univ.filter fun t : Fin m ↦
      k ≤ #(sizeExchangeExtremalSet m k ∩ sizePart m k t)) = {⟨0, hm⟩} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, hcard]
    refine ⟨fun hle ↦ ?_, fun ht0 ↦ by simp [sizeQuota, ht0]⟩
    by_contra hne0
    have := Nat.pos_of_ne_zero hne0
    have hnot : ¬ (k - 1 ≤ sizeQuota k t.1) := by
      rw [le_sizeQuota_iff (by omega) le_rfl, Nat.sub_self, pow_zero]
      omega
    omega
  rw [atLeastPartProfile_def, heq, card_singleton]

private lemma atLeast_extremal_mid {i : ℕ} (hk : 3 ≤ k) (hm : 2 ^ (k - 3) ≤ m)
    (hi₂ : 2 ≤ i) (hik : i ≤ k - 1) :
    atLeastPartProfile (sizeExchangeExtremalSet m k) i = 2 ^ (k - 1 - i) := by
  have hpow_le := (Nat.pow_le_pow_right (by norm_num) (by omega : k - 1 - i ≤ k - 3)).trans hm
  have hcard := card_extremal_inter (m := m) (by omega : 1 ≤ k)
  have heq : (univ.filter fun t : Fin m ↦
      i ≤ #(sizeExchangeExtremalSet m k ∩ sizePart m k t)) = univ.map (Fin.castLEEmb hpow_le) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply, Fin.ext_iff,
      Fin.val_castLE, hcard, le_sizeQuota_iff hi₂ hik]
    exact ⟨fun h ↦ ⟨⟨t.1, h⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  rw [atLeastPartProfile_def, heq, card_map, card_univ, Fintype.card_fin]

private lemma sum_two_pow_Icc {a : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    (∑ i ∈ Icc a (k - 1), 2 ^ (k - 1 - i)) + 1 = 2 ^ (k - a) := by
  induction k, hak using Nat.le_induction with
  | base =>
    rw [show Icc a (a - 1) = ∅ by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega]
    simp
  | succ k hak ih =>
    rw [Nat.add_sub_cancel, show Icc a k = insert k (Icc a (k - 1)) by
      ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by rw [mem_Icc]; omega),
      Nat.sub_self, pow_zero, sum_congr rfl (g := fun i ↦ 2 * 2 ^ (k - 1 - i)) fun i hi ↦ by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        exact congrArg (2 ^ ·) (by have := (mem_Icc.mp hi).2; omega),
      ← mul_sum, show k + 1 - a = (k - a) + 1 by omega, Nat.pow_succ]
    omega

private lemma sum_Icc_one_split (hk : 2 ≤ k) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 k, f i = f 1 + (f k + ∑ i ∈ Icc 2 (k - 1), f i) := by
  have h1 : Icc 1 k = insert 1 (Icc 2 k) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have h2 : Icc 2 k = insert k (Icc 2 (k - 1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [h1, sum_insert (by rw [mem_Icc]; omega), h2, sum_insert (by rw [mem_Icc]; omega)]

/-- Membership `sizeExchangeExtremalSet m k ∈ sizeExchangeGridFamily m k` (`3 ≤ k`,
`2 ^ (k - 3) ≤ m`). -/
theorem sizeExchangeExtremalSet_mem (hk : 3 ≤ k) (hm : 2 ^ (k - 3) ≤ m) :
    sizeExchangeExtremalSet m k ∈ sizeExchangeGridFamily m k :=
  mem_sizeExchangeGridFamily_iff.mpr
    ⟨(atLeast_extremal_top hk ((Nat.one_le_pow _ 2 (by norm_num)).trans hm)).le,
     fun _ hi₂ hik ↦ (atLeast_extremal_mid hk hm hi₂ hik).le⟩

/-- Exact size `#(sizeExchangeExtremalSet m k) = m + 2 ^ (k - 2)` (`3 ≤ k`, `2 ^ (k - 3) ≤ m`). -/
theorem card_sizeExchangeExtremalSet (hk : 3 ≤ k) (hm : 2 ^ (k - 3) ≤ m) :
    #(sizeExchangeExtremalSet m k) = m + 2 ^ (k - 2) := by
  have hs1 : atLeastPartProfile (sizeExchangeExtremalSet m k) 1 = m := by
    rw [atLeastPartProfile_def, filter_true_of_mem fun t _ ↦ by
      rw [card_extremal_inter (by omega)]
      dsimp only [sizeQuota]
      split_ifs <;> omega, card_univ, Fintype.card_fin]
  rw [card_eq_sum_atLeastPartProfile, sum_Icc_one_split (by omega), hs1,
    atLeast_extremal_top hk ((Nat.one_le_pow _ 2 (by norm_num)).trans hm),
    sum_congr rfl fun _ hi ↦ atLeast_extremal_mid hk hm (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have := sum_two_pow_Icc (a := 2) (k := k) (by omega) (by omega)
  omega

private lemma card_le_add_two_pow_of_mem (hk : 2 ≤ k) {A : Finset (Fin m × Fin k)}
    (hA : A ∈ sizeExchangeGridFamily m k) : #A ≤ m + 2 ^ (k - 2) := by
  rw [mem_sizeExchangeGridFamily_iff] at hA
  rw [card_eq_sum_atLeastPartProfile, sum_Icc_one_split hk]
  have := atLeastPartProfile_le A 1
  have := sum_le_sum (s := Icc 2 (k - 1)) fun i hi ↦ hA.2 i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have := sum_two_pow_Icc (a := 2) (k := k) (by omega) hk
  omega

/-- Exact rank `setSystemRank (sizeExchangeGridFamily m k) = m + 2 ^ (k - 2)` for `3 ≤ k` and
`2 ^ (k - 3) ≤ m`. -/
theorem setSystemRank_sizeExchangeGridFamily (hk : 3 ≤ k) (hm : 2 ^ (k - 3) ≤ m) :
    setSystemRank (sizeExchangeGridFamily m k) = m + 2 ^ (k - 2) :=
  le_antisymm (setSystemRank_le_iff.mpr fun _ hA ↦ card_le_add_two_pow_of_mem (by omega) hA)
    ((card_sizeExchangeExtremalSet hk hm).symm.trans_le
      (card_le_setSystemRank (sizeExchangeExtremalSet_mem hk hm)))

/-- When `2 ≤ k` and `2 ^ (k - 2) ≤ m`, `setSystemRank (sizeExchangeGridFamily m k) ≤ 2 * m`. -/
theorem setSystemRank_sizeExchangeGridFamily_le_two_mul (hk : 2 ≤ k) (hm : 2 ^ (k - 2) ≤ m) :
    setSystemRank (sizeExchangeGridFamily m k) ≤ 2 * m :=
  setSystemRank_le_iff.mpr fun _ hA ↦ by
    have := card_le_add_two_pow_of_mem hk hA
    omega

end GridFamily

/-! ### 3. Blocked Pairs, Structural Reductions, Claim 4.4(ii) Sharpness, and Size Exchange -/

section SizeExchangeProof

variable {m k : ℕ}

/-- A disjoint pair `A, B ∈ sizeExchangeGridFamily m k` is *blocked* if no `b ∈ B` can be inserted
into `A` inside `sizeExchangeGridFamily m k`. -/
def IsBlockedSizePair (m k : ℕ) (A B : Finset (Fin m × Fin k)) : Prop :=
  A ∈ sizeExchangeGridFamily m k ∧ B ∈ sizeExchangeGridFamily m k ∧ Disjoint A B ∧
    ∀ b ∈ B, insert b A ∉ sizeExchangeGridFamily m k

theorem isBlockedSizePair_def (m k : ℕ) (A B : Finset (Fin m × Fin k)) :
    IsBlockedSizePair m k A B ↔ A ∈ sizeExchangeGridFamily m k ∧ B ∈ sizeExchangeGridFamily m k ∧
      Disjoint A B ∧ ∀ b ∈ B, insert b A ∉ sizeExchangeGridFamily m k := Iff.rfl

/-- A putative counterexample to `HasSizeExchange` on `sizeExchangeGridFamily m k`. -/
def IsSizeExchangeCounterexample (m k : ℕ) (A B : Finset (Fin m × Fin k)) : Prop :=
  IsBlockedSizePair m k A B ∧ B.Nonempty ∧ #A ≤ #B

theorem isSizeExchangeCounterexample_def (m k : ℕ) (A B : Finset (Fin m × Fin k)) :
    IsSizeExchangeCounterexample m k A B ↔
      IsBlockedSizePair m k A B ∧ B.Nonempty ∧ #A ≤ #B := Iff.rfl

/-- A putative counterexample maximizing `#B - #A` among all counterexamples. -/
def IsMaximalSizeCounterexample (m k : ℕ) (A B : Finset (Fin m × Fin k)) : Prop :=
  IsSizeExchangeCounterexample m k A B ∧
    ∀ A' B', IsSizeExchangeCounterexample m k A' B' → #B' - #A' ≤ #B - #A

theorem isMaximalSizeCounterexample_def (m k : ℕ) (A B : Finset (Fin m × Fin k)) :
    IsMaximalSizeCounterexample m k A B ↔ IsSizeExchangeCounterexample m k A B ∧
      ∀ A' B', IsSizeExchangeCounterexample m k A' B' → #B' - #A' ≤ #B - #A := Iff.rfl

private lemma card_inter_add_le_of_disjoint {A B : Finset (Fin m × Fin k)} (hdisj : Disjoint A B)
    (t : Fin m) : #(A ∩ sizePart m k t) + #(B ∩ sizePart m k t) ≤ k := by
  rw [← card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq
    (card_sizePart m k t)

/-- If `(B ∩ sizePart m k t).Nonempty` for a blocked pair `(A, B)` (`2 ≤ k`), then
`s_A(#(A ∩ sizePart m k t) + 1)` is saturated. -/
theorem IsBlockedSizePair.isProfileSaturated_succ (hk : 2 ≤ k) {A B : Finset (Fin m × Fin k)}
    (h : IsBlockedSizePair m k A B) {t : Fin m} (hBt : (B ∩ sizePart m k t).Nonempty) :
    IsProfileSaturated m k A (#(A ∩ sizePart m k t) + 1) := by
  obtain ⟨b, hb⟩ := hBt
  obtain ⟨hbB, hbt⟩ := mem_inter.mp hb
  have hA_cap := (mem_sizeExchangeGridFamily_iff_le_cap hk).mp h.1
  have hnot := mt (mem_sizeExchangeGridFamily_iff_le_cap hk).mpr (h.2.2.2 b hbB)
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  rw [atLeastPartProfile_insert_of_mem_sdiff A
    (mem_sdiff.mpr ⟨hbt, disjoint_right.mp h.2.2.1 hbB⟩)] at hj
  by_cases hjeq : j = #(A ∩ sizePart m k t) + 1
  · subst hjeq
    simp only [↓reduceIte] at hj
    have := hA_cap (#(A ∩ sizePart m k t) + 1)
    rw [isProfileSaturated_def]
    omega
  · simp only [hjeq, ↓reduceIte, Nat.add_zero] at hj
    exact absurd (hj.trans_le (hA_cap j)) (lt_irrefl _)

private lemma nonempty_inter_of_s1_eq {A : Finset (Fin m × Fin k)} (h : atLeastPartProfile A 1 = m)
    (t : Fin m) : (A ∩ sizePart m k t).Nonempty := by
  by_contra hemp
  have h0 : #(A ∩ sizePart m k t) = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hemp)
  have hc := card_le_card (s := univ.filter fun t' : Fin m ↦ 1 ≤ #(A ∩ sizePart m k t'))
    (t := univ.erase t) fun t' ht' ↦ mem_erase.mpr
      ⟨fun heq ↦ by rw [mem_filter, heq, h0] at ht'; omega, mem_univ t'⟩
  rw [← atLeastPartProfile_def, h, card_erase_of_mem (mem_univ t), card_univ,
    Fintype.card_fin] at hc
  have := t.2
  omega

/-- For any blocked pair `(A, B)` (`2 ≤ k`), every block meeting `B` also meets `A`. -/
theorem IsBlockedSizePair.nonempty_inter_of_nonempty_inter (hk : 2 ≤ k)
    {A B : Finset (Fin m × Fin k)} (h : IsBlockedSizePair m k A B) {t : Fin m}
    (hBt : (B ∩ sizePart m k t).Nonempty) : (A ∩ sizePart m k t).Nonempty := by
  by_contra hAemp
  have hsat := h.isProfileSaturated_succ hk hBt
  rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hAemp), Nat.zero_add,
    isProfileSaturated_one_iff] at hsat
  exact hAemp (nonempty_inter_of_s1_eq hsat t)

/-- For any blocked pair `(A, B)` (`2 ≤ k`), `s_B(k) = 0`. -/
theorem IsBlockedSizePair.atLeastPartProfile_right_self_eq_zero (hk : 2 ≤ k)
    {A B : Finset (Fin m × Fin k)} (h : IsBlockedSizePair m k A B) :
    atLeastPartProfile B k = 0 := by
  rw [atLeastPartProfile_def, card_eq_zero, filter_eq_empty_iff]
  intro t _ hBk
  have := (h.nonempty_inter_of_nonempty_inter hk
    (card_pos.mp (by omega : 0 < #(B ∩ sizePart m k t)))).card_pos
  have := card_inter_add_le_of_disjoint h.2.2.1 t
  omega

private lemma isBlockedSizePair_of_saturated (hk : 2 ≤ k) {A B : Finset (Fin m × Fin k)}
    (hA : A ∈ sizeExchangeGridFamily m k) (hB : B ∈ sizeExchangeGridFamily m k)
    (hdisj : Disjoint A B) (hsat : ∀ t, (B ∩ sizePart m k t).Nonempty →
      IsProfileSaturated m k A (#(A ∩ sizePart m k t) + 1)) : IsBlockedSizePair m k A B :=
  ⟨hA, hB, hdisj, fun b hbB ↦ by
    rw [mem_sizeExchangeGridFamily_iff_le_cap hk]
    intro hall
    have hbt : b ∈ sizePart m k b.1 := mem_sizePart_iff.mpr rfl
    have hle := hall (#(A ∩ sizePart m k b.1) + 1)
    rw [atLeastPartProfile_insert_of_mem_sdiff A (mem_sdiff.mpr ⟨hbt, disjoint_right.mp hdisj hbB⟩),
      (isProfileSaturated_def m k A _).mp (hsat b.1 ⟨b, mem_inter.mpr ⟨hbB, hbt⟩⟩)] at hle
    simp only [↓reduceIte] at hle
    omega⟩

private lemma sdiff_sizePart_counterexample {j : ℕ} (hk : 2 ≤ k)
    {A B : Finset (Fin m × Fin k)} (hce : IsSizeExchangeCounterexample m k A B)
    (hmin : ∀ t, (A ∩ sizePart m k t).Nonempty → j ≤ #(A ∩ sizePart m k t))
    {t₀ : Fin m} (ht₀A : #(A ∩ sizePart m k t₀) = j) (hj1 : 1 ≤ j)
    (ht₀B : B ∩ sizePart m k t₀ = ∅) : IsSizeExchangeCounterexample m k (A \ sizePart m k t₀) B ∧
      #B - #A < #B - #(A \ sizePart m k t₀) := by
  let A' := A \ sizePart m k t₀
  have hA'_card : #(A \ sizePart m k t₀) + j = #A :=
    ht₀A ▸ card_sdiff_add_card_inter A (sizePart m k t₀)
  have hinter : ∀ t, A' ∩ sizePart m k t = if t = t₀ then ∅ else A ∩ sizePart m k t := fun t ↦ by
    dsimp only [A']
    rw [inter_comm, ← inter_sdiff_assoc, inter_comm]
    by_cases ht : t = t₀
    · subst ht
      simp [sdiff_eq_empty_iff_subset.mpr inter_subset_right]
    · simp only [ht, ↓reduceIte]
      exact sdiff_eq_self_of_disjoint ((disjoint_sizePart ht).mono_left inter_subset_right)
  have hblk := isBlockedSizePair_of_saturated hk
    (isLowerSet_sizeExchangeGridFamily m k sdiff_subset hce.1.1) hce.1.2.1
    (hce.1.2.2.1.mono_left sdiff_subset) fun t hBt ↦ by
      have hne : t ≠ t₀ := fun heq ↦ not_nonempty_empty (ht₀B ▸ heq ▸ hBt)
      have hij := hmin t (hce.1.nonempty_inter_of_nonempty_inter hk hBt)
      rw [isProfileSaturated_def, hinter t]
      simp only [hne, ↓reduceIte]
      have hp : atLeastPartProfile A' (#(A ∩ sizePart m k t) + 1) =
          atLeastPartProfile A (#(A ∩ sizePart m k t) + 1) := by
        rw [atLeastPartProfile_def, atLeastPartProfile_def]
        congr 1
        ext t'
        simp only [mem_filter, mem_univ, true_and, hinter]
        split_ifs with ht' <;> [(subst ht'; simp only [card_empty, ht₀A]; omega); rfl]
      exact hp.trans ((isProfileSaturated_def m k A _).mp (hce.1.isProfileSaturated_succ hk hBt))
  have := hce.2.2
  exact ⟨⟨hblk, hce.2.1, by omega⟩, by omega⟩

private lemma union_empty_block_profile {d : ℕ} {X S : Finset (Fin m × Fin k)} {t₀ : Fin m}
    (hX0 : X ∩ sizePart m k t₀ = ∅) (hSs : S ⊆ sizePart m k t₀) (hSc : #S = d) :
    (∀ t, (X ∪ S) ∩ sizePart m k t = if t = t₀ then S else X ∩ sizePart m k t) ∧ ∀ r, 1 ≤ r →
        atLeastPartProfile (X ∪ S) r = atLeastPartProfile X r + if r ≤ d then 1 else 0 := by
  have hint : ∀ t, (X ∪ S) ∩ sizePart m k t = if t = t₀ then S else X ∩ sizePart m k t := fun t ↦ by
    by_cases ht : t = t₀
    · subst ht
      simp [union_inter_distrib_right, hX0, inter_eq_left.mpr hSs]
    · simp only [ht, ↓reduceIte, union_inter_distrib_right]
      rw [disjoint_iff_inter_eq_empty.mp ((disjoint_sizePart (Ne.symm ht)).mono_left hSs),
        union_empty]
  refine ⟨hint, fun r hr1 ↦ ?_⟩
  rw [atLeastPartProfile_eq_sum_ite, atLeastPartProfile_eq_sum_ite,
    ← add_sum_erase univ _ (mem_univ t₀), ← add_sum_erase univ _ (mem_univ t₀), hint t₀, hX0,
    card_empty]
  have hrest : ∑ x ∈ univ.erase t₀, (if r ≤ #((X ∪ S) ∩ sizePart m k x) then 1 else 0) =
      ∑ x ∈ univ.erase t₀, (if r ≤ #(X ∩ sizePart m k x) then 1 else 0) :=
    sum_congr rfl fun x hx ↦ by
      rw [hint x]
      simp [ne_of_mem_erase hx]
  rw [hrest]
  simp only [↓reduceIte, hSc]
  split_ifs <;> omega

private lemma augment_empty_sizePart {d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ k)
    {A B : Finset (Fin m × Fin k)} (hce : IsSizeExchangeCounterexample m k A B) {t₀ : Fin m}
    (hAt₀ : A ∩ sizePart m k t₀ = ∅) (hsat_d : IsProfileSaturated m k A (d + 1))
    (hd_cap : 2 ≤ d → atLeastPartProfile A 1 + 1 ≤ 2 ^ (k - 1 - d))
    (hB_le_A : atLeastPartProfile B 1 ≤ atLeastPartProfile A 1) :
    ∃ A' B', IsSizeExchangeCounterexample m k A' B' ∧
      #B' - #A' = #B - #A ∧ atLeastPartProfile A 1 < atLeastPartProfile A' 1 := by
  have hk2 : 2 ≤ k := by omega
  have hBt₀ : B ∩ sizePart m k t₀ = ∅ := by
    by_contra hne
    exact not_nonempty_empty
      (hAt₀ ▸ hce.1.nonempty_inter_of_nonempty_inter hk2 (nonempty_iff_ne_empty.mpr hne))
  let SA := (sizePart m k t₀).filter fun p ↦ 0 ≤ p.2.1 ∧ p.2.1 < 0 + d
  let SB := (sizePart m k t₀).filter fun p ↦ d ≤ p.2.1 ∧ p.2.1 < d + d
  have hSAc : #SA = d := card_slice_interval (by omega) t₀
  have hSBc : #SB = d := card_slice_interval (by omega) t₀
  have hSAs : SA ⊆ sizePart m k t₀ := filter_subset _ _
  have hSBs : SB ⊆ sizePart m k t₀ := filter_subset _ _
  obtain ⟨hintA, hpA'⟩ := union_empty_block_profile hAt₀ hSAs hSAc
  obtain ⟨hintB, hpB'⟩ := union_empty_block_profile hBt₀ hSBs hSBc
  have hmem_u : ∀ {X S : Finset (Fin m × Fin k)}, X ∈ sizeExchangeGridFamily m k →
      atLeastPartProfile X 1 ≤ atLeastPartProfile A 1 →
      (∀ r, 1 ≤ r → atLeastPartProfile (X ∪ S) r =
        atLeastPartProfile X r + if r ≤ d then 1 else 0) →
      X ∪ S ∈ sizeExchangeGridFamily m k := fun {X S} hX hX1 hp ↦
    mem_sizeExchangeGridFamily_iff.mpr ⟨by
      rw [hp k (by omega)]
      simp only [show ¬ k ≤ d by omega, ↓reduceIte, Nat.add_zero]
      exact (mem_sizeExchangeGridFamily_iff.mp hX).1,
      fun i hi₂ hik ↦ by
        rw [hp i (by omega)]
        split_ifs with hid
        · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k - 1 - d ≤ k - 1 - i)
          have := (atLeastPartProfile_anti X (by omega : 1 ≤ i)).trans hX1
          have := hd_cap (by omega)
          omega
        · rw [Nat.add_zero]
          exact (mem_sizeExchangeGridFamily_iff.mp hX).2 i hi₂ hik⟩
  have hA'_mem := hmem_u hce.1.1 le_rfl hpA'
  have hB'_mem := hmem_u hce.1.2.1 hB_le_A hpB'
  have hdisj_A'B' : Disjoint (A ∪ SA) (B ∪ SB) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hce.1.2.2.1, (disjoint_iff_inter_eq_empty.mpr hAt₀).mono_right hSBs⟩,
      ⟨(disjoint_iff_inter_eq_empty.mpr hBt₀).symm.mono_left hSAs,
        disjoint_left.mpr fun p h1 h2 ↦ ?_⟩⟩
    simp only [SA, SB, mem_filter] at h1 h2
    omega
  have hblk := isBlockedSizePair_of_saturated hk2 hA'_mem hB'_mem hdisj_A'B' fun t hB't ↦ by
    by_cases ht : t = t₀
    · rw [isProfileSaturated_def, hintA]
      simp only [ht, ↓reduceIte, hSAc, hpA' (d + 1) (by omega),
        show ¬ (d + 1 ≤ d) by omega, Nat.add_zero]
      exact (isProfileSaturated_def m k A (d + 1)).mp hsat_d
    · rw [hintB] at hB't
      simp only [ht, ↓reduceIte] at hB't
      have := ((isProfileSaturated_def m k A _).mp
        (hce.1.isProfileSaturated_succ hk2 hB't)).symm.trans_le
        (atLeastPartProfile_mono (B := A ∪ SA) subset_union_left _)
      have := (mem_sizeExchangeGridFamily_iff_le_cap hk2).mp hA'_mem (#(A ∩ sizePart m k t) + 1)
      rw [isProfileSaturated_def, hintA]
      simp only [ht, ↓reduceIte]
      omega
  have hcA' : #(A ∪ SA) = #A + d := by
    rw [card_union_of_disjoint ((disjoint_iff_inter_eq_empty.mpr hAt₀).mono_right hSAs), hSAc]
  have hcB' : #(B ∪ SB) = #B + d := by
    rw [card_union_of_disjoint ((disjoint_iff_inter_eq_empty.mpr hBt₀).mono_right hSBs), hSBc]
  have hprof1 : atLeastPartProfile (A ∪ SA) 1 = atLeastPartProfile A 1 + 1 := by
    rw [hpA' 1 le_rfl]
    simp [hd1]
  exact ⟨A ∪ SA, B ∪ SB, ⟨hblk, hce.2.1.mono subset_union_left, by have := hce.2.2; omega⟩,
    by omega, by omega⟩

private lemma exists_max_s1_counterexample
    (hex : ∃ A₀ B₀, IsSizeExchangeCounterexample m k A₀ B₀) :
    ∃ A B, IsMaximalSizeCounterexample m k A B ∧
      ∀ A' B', IsSizeExchangeCounterexample m k A' B' → #B' - #A' = #B - #A →
        atLeastPartProfile A' 1 ≤ atLeastPartProfile A 1 := by
  classical
  obtain ⟨A₀, B₀, hce₀⟩ := hex
  let score (p : Finset (Fin m × Fin k) × Finset (Fin m × Fin k)) : ℕ :=
    (#p.2 - #p.1) * (m + 1) + atLeastPartProfile p.1 1
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_max⟩ := exists_max_image
    (univ.filter fun p ↦ IsSizeExchangeCounterexample m k p.1 p.2) score
    ⟨(A₀, B₀), mem_filter.mpr ⟨mem_univ _, hce₀⟩⟩
  refine ⟨A, B, ⟨(mem_filter.mp hAB_mem).2, fun A' B' hce' ↦ ?_⟩, fun A' B' hce' heq ↦ ?_⟩
  · have hsc := hAB_max (A', B') (mem_filter.mpr ⟨mem_univ _, hce'⟩)
    dsimp only [score] at hsc
    have := atLeastPartProfile_le A 1
    by_contra! hgt
    have := Nat.mul_le_mul_right (m + 1) hgt
    nlinarith
  · have hsc := hAB_max (A', B') (mem_filter.mpr ⟨mem_univ _, hce'⟩)
    dsimp only [score] at hsc
    rw [heq] at hsc
    omega

/-- If `3 ≤ k`, `2 ^ (k - 2) ≤ m`, and a counterexample exists on `sizeExchangeGridFamily m k`,
then there exists a maximal counterexample `(A, B)` with `(A ∩ X_t).Nonempty` for all `t` and
`#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty`. -/
theorem exists_isMaximalSizeCounterexample_nonempty_and_card_one (hk : 3 ≤ k)
    (hm : 2 ^ (k - 2) ≤ m) (hex : ∃ A₀ B₀, IsSizeExchangeCounterexample m k A₀ B₀) :
    ∃ A B, IsMaximalSizeCounterexample m k A B ∧ (∀ t, (A ∩ sizePart m k t).Nonempty) ∧
      (∀ t, #(A ∩ sizePart m k t) = 1 → (B ∩ sizePart m k t).Nonempty) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨A, B, hmax, hmax_s1⟩ := exists_max_s1_counterexample hex
  have hce := hmax.1
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := by
    by_contra hAemp
    obtain rfl := not_nonempty_iff_eq_empty.mp hAemp
    obtain ⟨b, hbB⟩ := hce.2.1
    exact hce.1.2.2.2 b hbB
      (by simpa using (isAtomicFamily_sizeExchangeGridFamily m (by omega)).singleton_mem b)
  let posParts := univ.filter fun t : Fin m ↦ (A ∩ sizePart m k t).Nonempty
  have hpos_ne : posParts.Nonempty :=
    ⟨a₀.1, mem_filter.mpr ⟨mem_univ _, ⟨a₀, mem_inter.mpr ⟨ha₀, by simp⟩⟩⟩⟩
  let j := (posParts.image fun t ↦ #(A ∩ sizePart m k t)).min' (hpos_ne.image _)
  obtain ⟨t_min, ht_min_mem, ht_min_eq⟩ :=
    mem_image.mp (min'_mem (posParts.image fun t ↦ #(A ∩ sizePart m k t)) (hpos_ne.image _))
  change #(A ∩ sizePart m k t_min) = j at ht_min_eq
  have hj1 : 1 ≤ j := ht_min_eq ▸ (mem_filter.mp ht_min_mem).2.card_pos
  have hmin : ∀ t, (A ∩ sizePart m k t).Nonempty → j ≤ #(A ∩ sizePart m k t) := fun t ht ↦
    min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ t, ht⟩))
  have hsA_j : atLeastPartProfile A j = atLeastPartProfile A 1 := by
    rw [atLeastPartProfile_def, atLeastPartProfile_def]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hj1.trans, fun h1 ↦ hmin t (card_pos.mp (by omega))⟩
  have hsB_le_sA : atLeastPartProfile B 1 ≤ atLeastPartProfile A 1 :=
    card_le_card fun t ht ↦ mem_filter.mpr ⟨mem_univ t,
      (hce.1.nonempty_inter_of_nonempty_inter hk2 (card_pos.mp (mem_filter.mp ht).2)).card_pos⟩
  have hj_le_half : 2 * j ≤ k := by
    by_contra! hgt
    obtain ⟨b₀, hb₀⟩ := hce.2.1
    have hB_lt_A : #B < #A := by
      rw [card_eq_sum_inter_sizePart B, card_eq_sum_inter_sizePart A]
      refine sum_lt_sum (fun t _ ↦ ?_) ⟨b₀.1, mem_univ _, ?_⟩
      · by_cases hBt : (B ∩ sizePart m k t).Nonempty
        · have := hmin t (hce.1.nonempty_inter_of_nonempty_inter hk2 hBt)
          have := card_inter_add_le_of_disjoint hce.1.2.2.1 t
          omega
        · rw [not_nonempty_iff_eq_empty.mp hBt, card_empty]
          exact Nat.zero_le _
      · have := hmin b₀.1 (hce.1.nonempty_inter_of_nonempty_inter hk2
          ⟨b₀, mem_inter.mpr ⟨hb₀, by simp⟩⟩)
        have := card_inter_add_le_of_disjoint hce.1.2.2.1 b₀.1
        omega
    have := hce.2.2
    omega
  have hB_ne_at_j : ∀ t, #(A ∩ sizePart m k t) = j → (B ∩ sizePart m k t).Nonempty := fun t htA ↦ by
    by_contra hBemp
    obtain ⟨hce', hlt⟩ := sdiff_sizePart_counterexample hk2 hce hmin htA hj1
      (not_nonempty_iff_eq_empty.mp hBemp)
    exact absurd (hmax.2 _ _ hce') (by omega)
  have step : ∀ d, 1 ≤ d → 2 * d ≤ k → atLeastPartProfile A 1 < m →
      IsProfileSaturated m k A (d + 1) →
      (2 ≤ d → atLeastPartProfile A 1 + 1 ≤ 2 ^ (k - 1 - d)) → False :=
    fun d hd1 hd2 hlt hsat hcap ↦ by
      have hex_emp : ∃ t₀, A ∩ sizePart m k t₀ = ∅ := by
        by_contra! hall
        rw [atLeastPartProfile_def, filter_true_of_mem fun t _ ↦
          Nat.succ_le_of_lt (hall t).card_pos, card_univ, Fintype.card_fin] at hlt
        omega
      obtain ⟨t₀, hAt₀⟩ := hex_emp
      obtain ⟨A', B', hce', heq_diff, hs1_gt⟩ :=
        augment_empty_sizePart hk hd1 hd2 hce hAt₀ hsat hcap hsB_le_sA
      exact absurd (hmax_s1 A' B' hce' heq_diff) (by omega)
  have hsat_j : IsProfileSaturated m k A j := by
    by_contra hnot_sat
    have hlt_cap := lt_of_le_of_ne ((mem_sizeExchangeGridFamily_iff_le_cap hk2).mp hce.1.1 j)
      hnot_sat
    refine step j hj1 hj_le_half (by
      rw [← hsA_j]
      by_cases hj2 : 2 ≤ j
      · rw [sizeProfileCap_of_two_le_le_sub_one m hj2 (by omega)] at hlt_cap
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k - 1 - j ≤ k - 2)
        omega
      · have hj_one : j = 1 := by omega
        rw [hj_one] at hlt_cap ⊢
        simpa using hlt_cap)
      (ht_min_eq ▸ hce.1.isProfileSaturated_succ hk2 (hB_ne_at_j t_min ht_min_eq))
      fun hj2 ↦ by
        rw [← hsA_j]
        rw [sizeProfileCap_of_two_le_le_sub_one m hj2 (by omega)] at hlt_cap
        omega
  have hj_eq_one : j = 1 := by
    by_contra hj_ne1
    have hj2 : 2 ≤ j := by omega
    have hsj_val := (isProfileSaturated_of_two_le_iff hj2 (by omega)).mp hsat_j
    exact step (j - 1) (by omega) (by omega)
      (by rw [← hsA_j, hsj_val]
          have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : k - 1 - j < k - 2)
          omega)
      (by simpa [Nat.sub_add_cancel hj1] using hsat_j)
      fun _ ↦ by
        rw [← hsA_j, hsj_val, show k - 1 - (j - 1) = (k - 1 - j) + 1 by omega, Nat.pow_succ]
        have := Nat.one_le_pow (k - 1 - j) 2 (by norm_num)
        omega
  have hs1_eq_m : atLeastPartProfile A 1 = m := by
    rwa [hj_eq_one, isProfileSaturated_one_iff] at hsat_j
  exact ⟨A, B, hmax, nonempty_inter_of_s1_eq hs1_eq_m,
    fun t ht1 ↦ hB_ne_at_j t (hj_eq_one.symm ▸ ht1)⟩

private lemma atLeast_one_eq_of_nonempty {A : Finset (Fin m × Fin k)}
    (hA1 : ∀ t, (A ∩ sizePart m k t).Nonempty) : atLeastPartProfile A 1 = m := by
  rw [atLeastPartProfile_def,
    filter_true_of_mem fun t _ ↦ Nat.succ_le_of_lt (hA1 t).card_pos, card_univ, Fintype.card_fin]

private lemma two_pow_le_exactPartProfile_one (hk : 3 ≤ k) (hm : 2 ^ (k - 2) ≤ m)
    {A : Finset (Fin m × Fin k)} (hA : A ∈ sizeExchangeGridFamily m k)
    (hA1 : ∀ t, (A ∩ sizePart m k t).Nonempty) : 2 ^ (k - 3) ≤ exactPartProfile A 1 := by
  have hs1 := atLeast_one_eq_of_nonempty hA1
  have hs2 : atLeastPartProfile A 2 ≤ 2 ^ (k - 3) := by
    simpa [show k - 1 - 2 = k - 3 by omega] using
      (mem_sizeExchangeGridFamily_iff.mp hA).2 2 le_rfl (by omega)
  have hp1 := exactPartProfile_eq_sub A 1
  change exactPartProfile A 1 = atLeastPartProfile A 1 - atLeastPartProfile A 2 at hp1
  have hpow : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact congrArg (2 ^ ·) (by omega)
  have := atLeastPartProfile_le A 2
  omega

/-- On any blocked pair `(A, B)` (`3 ≤ k`, `2 ^ (k - 2) ≤ m`) meeting every block with
`#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty`, there exists `B'` with `#B' = #B`, identical block support,
`IsBlockedSizePair m k A B'`, and `1 < #(B' ∩ X_t) → #(A ∩ X_t) = 1`. -/
theorem exists_isBlockedSizePair_right_card_gt_one_imp_eq_one (hk : 3 ≤ k) (hm : 2 ^ (k - 2) ≤ m)
    {A B : Finset (Fin m × Fin k)} (hblk : IsBlockedSizePair m k A B)
    (hA1 : ∀ t, (A ∩ sizePart m k t).Nonempty)
    (hAB1 : ∀ t, #(A ∩ sizePart m k t) = 1 → (B ∩ sizePart m k t).Nonempty) :
    ∃ B', #B' = #B ∧ (∀ t, (B' ∩ sizePart m k t).Nonempty ↔ (B ∩ sizePart m k t).Nonempty) ∧
      IsBlockedSizePair m k A B' ∧
      (∀ t, 1 < #(B' ∩ sizePart m k t) → #(A ∩ sizePart m k t) = 1) := by
  obtain ⟨n, hbad⟩ : ∃ n,
      #(univ.filter fun t : Fin m ↦ 1 < #(A ∩ sizePart m k t) ∧ 1 < #(B ∩ sizePart m k t)) = n :=
    ⟨_, rfl⟩
  induction n generalizing B with
  | zero =>
    refine ⟨B, rfl, fun _ ↦ Iff.rfl, hblk, fun t hBt ↦ ?_⟩
    have hnot : t ∉ univ.filter (fun t : Fin m ↦
        1 < #(A ∩ sizePart m k t) ∧ 1 < #(B ∩ sizePart m k t)) :=
      (card_eq_zero.mp hbad) ▸ notMem_empty t
    simp only [mem_filter, mem_univ, true_and] at hnot
    have := (hA1 t).card_pos
    omega
  | succ n ih =>
    have hk2 : 2 ≤ k := by omega
    let bad := univ.filter fun t : Fin m ↦ 1 < #(A ∩ sizePart m k t) ∧ 1 < #(B ∩ sizePart m k t)
    obtain ⟨t₁, ht₁_mem⟩ := card_pos.mp (hbad ▸ Nat.succ_pos n : 0 < #bad)
    obtain ⟨hAt₁, hBt₁⟩ := (mem_filter.mp ht₁_mem).2
    let P₁ := univ.filter fun t : Fin m ↦ #(A ∩ sizePart m k t) = 1
    let S₂ := univ.filter fun t : Fin m ↦ 2 ≤ #(B ∩ sizePart m k t)
    have hP₁_ge : 2 ^ (k - 3) ≤ #P₁ := two_pow_le_exactPartProfile_one hk hm hblk.1 hA1
    have hS₂_le : #S₂ ≤ 2 ^ (k - 3) := by
      simpa [S₂, atLeastPartProfile_def, show k - 1 - 2 = k - 3 by omega] using
        (mem_sizeExchangeGridFamily_iff.mp hblk.2.1).2 2 le_rfl (by omega)
    have ht₁_S₂ : t₁ ∈ S₂ := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have ht₁_not_P₁ : t₁ ∉ P₁ := by
      simp only [P₁, mem_filter, mem_univ, true_and]
      omega
    obtain ⟨t₂, ht₂_mem⟩ : (P₁ \ S₂).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
      have hc := card_le_card (subset_erase.mpr ⟨hemp, ht₁_not_P₁⟩)
      rw [card_erase_of_mem ht₁_S₂] at hc
      have := card_pos.mpr ⟨t₁, ht₁_S₂⟩
      omega
    obtain ⟨ht₂_P₁, ht₂_not_S₂⟩ := mem_sdiff.mp ht₂_mem
    have hAt₂ : #(A ∩ sizePart m k t₂) = 1 := (mem_filter.mp ht₂_P₁).2
    have hBt₂ : #(B ∩ sizePart m k t₂) = 1 := by
      have := (hAB1 t₂ hAt₂).card_pos
      simp only [S₂, mem_filter, mem_univ, true_and] at ht₂_not_S₂
      omega
    have ht₁₂ : t₁ ≠ t₂ := fun heq ↦ by subst heq; omega
    let r := #(B ∩ sizePart m k t₁)
    obtain ⟨b₁, hb₁⟩ := card_pos.mp (by omega : 0 < r)
    have hr_le : r ≤ #(sizePart m k t₂ \ A) := by
      have := card_inter_add_le_of_disjoint hblk.2.2.1 t₁
      have hsdiff₂ : #(sizePart m k t₂ \ A) + #(sizePart m k t₂ ∩ A) = k := by simp [card_sizePart]
      rw [inter_comm, hAt₂] at hsdiff₂
      dsimp only [r]
      omega
    obtain ⟨C₂, hC₂_sub, hC₂_card⟩ := exists_subset_card_eq hr_le
    let f (t : Fin m) := if t = t₁ then {b₁} else if t = t₂ then C₂ else B ∩ sizePart m k t
    let B₁ := univ.biUnion f
    have hinter_B₁ : ∀ t, B₁ ∩ sizePart m k t = f t := biUnion_inter_sizePart f fun t ↦ by
      dsimp only [f]
      split_ifs with h1 h2
      · subst h1
        exact singleton_subset_iff.mpr (mem_inter.mp hb₁).2
      · subst h2
        exact hC₂_sub.trans sdiff_subset
      · exact inter_subset_right
    have hfc : ∀ t, #(B₁ ∩ sizePart m k t) =
        if t = t₁ then 1 else if t = t₂ then r else #(B ∩ sizePart m k t) := fun t ↦ by
      rw [hinter_B₁]
      dsimp only [f]
      split_ifs <;> simp [hC₂_card]
    have hprof_eq : ∀ i, atLeastPartProfile B₁ i = atLeastPartProfile B i := fun i ↦ by
      have ht₂_e : t₂ ∈ (univ : Finset (Fin m)).erase t₁ := mem_erase.mpr ⟨ht₁₂.symm, mem_univ t₂⟩
      rw [atLeastPartProfile_eq_sum_ite, atLeastPartProfile_eq_sum_ite,
        ← add_sum_erase univ _ (mem_univ t₁), ← add_sum_erase (univ.erase t₁) _ ht₂_e,
        ← add_sum_erase univ _ (mem_univ t₁), ← add_sum_erase (univ.erase t₁) _ ht₂_e,
        hfc t₁, hfc t₂]
      simp only [↓reduceIte, ht₁₂.symm, hBt₂]
      have hs : ∑ t ∈ (univ.erase t₁).erase t₂, (if i ≤ #(B₁ ∩ sizePart m k t) then 1 else 0) =
          ∑ t ∈ (univ.erase t₁).erase t₂, (if i ≤ #(B ∩ sizePart m k t) then 1 else 0) :=
        sum_congr rfl fun t ht ↦ by
          rw [hfc t]
          simp [(mem_erase.mp (mem_erase.mp ht).2).1, (mem_erase.mp ht).1]
      rw [hs]
      dsimp only [r]
      omega
    have hB₁_card : #B₁ = #B := by
      rw [card_eq_sum_atLeastPartProfile B₁, card_eq_sum_atLeastPartProfile B]
      exact sum_congr rfl fun i _ ↦ hprof_eq i
    have hB₁_mem : B₁ ∈ sizeExchangeGridFamily m k := by
      rw [mem_sizeExchangeGridFamily_iff]
      simp_rw [hprof_eq]
      exact mem_sizeExchangeGridFamily_iff.mp hblk.2.1
    have hB₁_ne_iff : ∀ t, (B₁ ∩ sizePart m k t).Nonempty ↔ (B ∩ sizePart m k t).Nonempty := by
      intro t
      rw [← card_pos, ← card_pos, hfc t]
      split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> omega
    have hdisj_AB₁ : Disjoint A B₁ := disjoint_left.mpr fun x hxA hxB₁ ↦ by
      obtain ⟨t, -, hxt⟩ := mem_biUnion.mp hxB₁
      dsimp only [f] at hxt
      split_ifs at hxt
      · exact disjoint_left.mp hblk.2.2.1 hxA (mem_singleton.mp hxt ▸ (mem_inter.mp hb₁).1)
      · exact (mem_sdiff.mp (hC₂_sub hxt)).2 hxA
      · exact disjoint_left.mp hblk.2.2.1 hxA (mem_inter.mp hxt).1
    have hblk₁ := isBlockedSizePair_of_saturated hk2 hblk.1 hB₁_mem hdisj_AB₁
      fun t hBt ↦ hblk.isProfileSaturated_succ hk2 ((hB₁_ne_iff t).mp hBt)
    have hbad_B₁ : (univ.filter fun t : Fin m ↦
        1 < #(A ∩ sizePart m k t) ∧ 1 < #(B₁ ∩ sizePart m k t)) = bad.erase t₁ := by
      ext t
      simp only [bad, mem_filter, mem_univ, true_and, mem_erase, hfc t]
      split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> simp [ht₁₂.symm, hAt₂]
      omega
    obtain ⟨B', hB'c, hB'ne, hB'blk, hB'imp⟩ := ih hblk₁
      (fun t ht ↦ (hB₁_ne_iff t).mpr (hAB1 t ht))
      (by rw [hbad_B₁, card_erase_of_mem ht₁_mem, hbad]; rfl)
    exact ⟨B', hB'c.trans hB₁_card, fun t ↦ (hB'ne t).trans (hB₁_ne_iff t), hB'blk, hB'imp⟩

/-- If `3 ≤ k`, `2 ^ (k - 2) ≤ m`, and a counterexample exists on `sizeExchangeGridFamily m k`,
then there exists a maximal counterexample `(A, B)` meeting every block with
`#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty` and `1 < #(B ∩ X_t) → #(A ∩ X_t) = 1`. -/
theorem exists_isMaximalSizeCounterexample_right_card_gt_one_imp_eq_one (hk : 3 ≤ k)
    (hm : 2 ^ (k - 2) ≤ m) (hex : ∃ A₀ B₀, IsSizeExchangeCounterexample m k A₀ B₀) :
    ∃ A B, IsMaximalSizeCounterexample m k A B ∧ (∀ t, (A ∩ sizePart m k t).Nonempty) ∧
      (∀ t, #(A ∩ sizePart m k t) = 1 → (B ∩ sizePart m k t).Nonempty) ∧
      (∀ t, 1 < #(B ∩ sizePart m k t) → #(A ∩ sizePart m k t) = 1) := by
  obtain ⟨A, B, hmax, hA1, hAB1⟩ :=
    exists_isMaximalSizeCounterexample_nonempty_and_card_one hk hm hex
  obtain ⟨B', hcard, hne_iff, hblk', hgt1⟩ :=
    exists_isBlockedSizePair_right_card_gt_one_imp_eq_one hk hm hmax.1.1 hA1 hAB1
  exact ⟨A, B', ⟨⟨hblk', card_pos.mp (hcard ▸ hmax.1.2.1.card_pos), hcard ▸ hmax.1.2.2⟩,
    fun A₁ B₁ h₁ ↦ hcard ▸ hmax.2 A₁ B₁ h₁⟩, hA1, fun t ht ↦ (hne_iff t).mpr (hAB1 t ht), hgt1⟩

/-- Minimal positive threshold `j` such that `#(A ∩ X_t) = j → B ∩ X_t = ∅` for all `t`. -/
@[expose] def sizeTruncLevel (A B : Finset (Fin m × Fin k)) : ℕ :=
  (insert (k + 1) ((Icc (1 : ℕ) k).filter fun j ↦
    ∀ t : Fin m, #(A ∩ sizePart m k t) = j → B ∩ sizePart m k t = ∅)).min' (insert_nonempty _ _)

theorem sizeTruncLevel_def (A B : Finset (Fin m × Fin k)) :
    sizeTruncLevel A B = (insert (k + 1) ((Icc (1 : ℕ) k).filter fun j ↦
      ∀ t : Fin m, #(A ∩ sizePart m k t) = j → B ∩ sizePart m k t = ∅)).min'
      (insert_nonempty _ _) := by
  rw [sizeTruncLevel]

private lemma inter_eq_empty_of_card_eq_sub_one (hk : 3 ≤ k) {A B : Finset (Fin m × Fin k)}
    (hblk : IsBlockedSizePair m k A B) {t : Fin m} (ht : #(A ∩ sizePart m k t) = k - 1) :
    B ∩ sizePart m k t = ∅ := by
  by_contra hne
  have hsat := hblk.isProfileSaturated_succ (by omega) (nonempty_iff_ne_empty.mpr hne)
  rw [ht, Nat.sub_add_cancel (by omega), isProfileSaturated_self_iff (by omega)] at hsat
  have : 1 ≤ exactPartProfile A (k - 1) := card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, ht⟩⟩
  have : atLeastPartProfile A (k - 1) ≤ 1 := by
    simpa [Nat.sub_self] using
      (mem_sizeExchangeGridFamily_iff.mp hblk.1).2 (k - 1) (by omega) le_rfl
  have hdiff := exactPartProfile_eq_sub A (k - 1)
  rw [Nat.sub_add_cancel (by omega), hsat] at hdiff
  omega

/-- Range bounds `2 ≤ sizeTruncLevel A B ≤ k - 1` and minimality on any blocked pair `(A, B)`
(`3 ≤ k`, `2 ^ (k - 2) ≤ m`) meeting every block with `#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty`. -/
theorem sizeTruncLevel_spec (hk : 3 ≤ k) (hm : 2 ^ (k - 2) ≤ m) {A B : Finset (Fin m × Fin k)}
    (hblk : IsBlockedSizePair m k A B) (hA1 : ∀ t, (A ∩ sizePart m k t).Nonempty)
    (hAB1 : ∀ t, #(A ∩ sizePart m k t) = 1 → (B ∩ sizePart m k t).Nonempty) :
    2 ≤ sizeTruncLevel A B ∧ sizeTruncLevel A B ≤ k - 1 ∧
      (∀ t, #(A ∩ sizePart m k t) = sizeTruncLevel A B → B ∩ sizePart m k t = ∅) ∧
      (∀ i, 1 ≤ i → i < sizeTruncLevel A B →
        ∃ t, #(A ∩ sizePart m k t) = i ∧ (B ∩ sizePart m k t).Nonempty) := by
  have hmem := min'_mem _ (insert_nonempty (k + 1) ((Icc (1 : ℕ) k).filter fun j ↦
    ∀ t : Fin m, #(A ∩ sizePart m k t) = j → B ∩ sizePart m k t = ∅))
  rw [← sizeTruncLevel_def, mem_insert, mem_filter, mem_Icc] at hmem
  have hle_km1 : sizeTruncLevel A B ≤ k - 1 := min'_le _ (k - 1) (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      fun _ ht ↦ inter_eq_empty_of_card_eq_sub_one hk hblk ht⟩))
  have hdisj_j : ∀ t, #(A ∩ sizePart m k t) = sizeTruncLevel A B → B ∩ sizePart m k t = ∅ :=
    (hmem.resolve_left (by omega)).2
  have hne1 : sizeTruncLevel A B ≠ 1 := fun heq1 ↦ by
    obtain ⟨t, ht⟩ := card_pos.mp ((Nat.one_le_pow _ 2 (by norm_num)).trans
      (two_pow_le_exactPartProfile_one hk hm hblk.1 hA1))
    have ht1 : #(A ∩ sizePart m k t) = 1 := (mem_filter.mp ht).2
    exact not_nonempty_empty ((hdisj_j t (heq1.symm ▸ ht1)) ▸ hAB1 t ht1)
  refine ⟨by omega, hle_km1, hdisj_j, fun i hi1 hilt ↦ ?_⟩
  by_contra! hall
  have hmin_le := min'_le (insert (k + 1) ((Icc (1 : ℕ) k).filter fun j ↦
      ∀ t : Fin m, #(A ∩ sizePart m k t) = j → B ∩ sizePart m k t = ∅)) i
    (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, by omega⟩, hall⟩))
  rw [← sizeTruncLevel_def] at hmin_le
  omega

/-- Truncation of `A` to threshold `j`: keeps `j` elements of `A ∩ X_t` when `#(A ∩ X_t) > j`. -/
noncomputable def truncateSizeA (j : ℕ) (A : Finset (Fin m × Fin k)) : Finset (Fin m × Fin k) :=
  univ.biUnion fun t : Fin m ↦
    if h : j < #(A ∩ sizePart m k t) then (exists_subset_card_eq h.le).choose
    else A ∩ sizePart m k t

theorem truncateSizeA_def (j : ℕ) (A : Finset (Fin m × Fin k)) :
    truncateSizeA j A = univ.biUnion fun t : Fin m ↦
      if h : j < #(A ∩ sizePart m k t) then (exists_subset_card_eq h.le).choose
      else A ∩ sizePart m k t := by
  rw [truncateSizeA]

/-- Truncation of `B` relative to `(j, A)`: drops `B ∩ X_t` whenever `#(A ∩ X_t) > j`. -/
def truncateSizeB (j : ℕ) (A B : Finset (Fin m × Fin k)) : Finset (Fin m × Fin k) :=
  B.filter fun p ↦ #(A ∩ sizePart m k p.1) ≤ j

theorem truncateSizeB_def (j : ℕ) (A B : Finset (Fin m × Fin k)) :
    truncateSizeB j A B = B.filter fun p ↦ #(A ∩ sizePart m k p.1) ≤ j := by
  rw [truncateSizeB]

private lemma truncateSizeA_inter {j : ℕ} (A : Finset (Fin m × Fin k)) (t : Fin m) :
    truncateSizeA j A ∩ sizePart m k t =
      if h : j < #(A ∩ sizePart m k t) then (exists_subset_card_eq h.le).choose
      else A ∩ sizePart m k t :=
  biUnion_inter_sizePart _ (fun _ ↦ by
    split_ifs with h <;>
      [exact ((exists_subset_card_eq h.le).choose_spec.1).trans inter_subset_right;
       exact inter_subset_right]) t

private lemma card_truncateSizeA_inter {j : ℕ} (A : Finset (Fin m × Fin k)) (t : Fin m) :
    #(truncateSizeA j A ∩ sizePart m k t) = min j #(A ∩ sizePart m k t) := by
  rw [truncateSizeA_inter]
  split_ifs with h
  · rw [(exists_subset_card_eq h.le).choose_spec.2, Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega)]

private lemma truncateSizeA_subset {j : ℕ} (A : Finset (Fin m × Fin k)) :
    truncateSizeA j A ⊆ A := fun x hx ↦ by
  obtain ⟨t, -, hxt⟩ := mem_biUnion.mp hx
  split_ifs at hxt with h
  · exact (mem_inter.mp ((exists_subset_card_eq h.le).choose_spec.1 hxt)).1
  · exact (mem_inter.mp hxt).1

private lemma truncateSizeB_inter {j : ℕ} (A B : Finset (Fin m × Fin k)) (t : Fin m) :
    truncateSizeB j A B ∩ sizePart m k t =
      if #(A ∩ sizePart m k t) ≤ j then B ∩ sizePart m k t else ∅ := by
  ext p
  simp only [truncateSizeB, mem_inter, mem_filter, mem_sizePart_iff]
  by_cases hp : p.1 = t
  · subst hp
    split_ifs with h <;> simp [h]
  · split_ifs <;> simp [hp]

private lemma atLeast_truncateSizeA_of_le {j i : ℕ} (A : Finset (Fin m × Fin k)) (hij : i ≤ j) :
    atLeastPartProfile (truncateSizeA j A) i = atLeastPartProfile A i := by
  rw [atLeastPartProfile_def, atLeastPartProfile_def]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, card_truncateSizeA_inter]
  omega

private lemma sum_Icc_split3 {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 k, f i = f 1 + (f k + ((∑ i ∈ Icc 2 j, f i) + ∑ i ∈ Icc (j + 1) (k - 1), f i)) := by
  rw [sum_Icc_one_split (by omega), show Icc 2 (k - 1) = Icc 2 j ∪ Icc (j + 1) (k - 1) by
    ext x; simp only [mem_Icc, mem_union]; omega,
    sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)]

/-- For any blocked pair `(A, B)` (`3 ≤ k`, `2 ^ (k - 2) ≤ m`) meeting every block with
`#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty` and `1 < #(B ∩ X_t) → #(A ∩ X_t) = 1`, truncating at
`j := sizeTruncLevel A B` yields a blocked pair `(A*, B*)` with `#B + #A* ≤ #B* + #A`,
`s_{A*}(j + 1) = 0`, `s_{A*}(j) ≤ p_{B*}(0)`, `s_{B*}(1) ≤ m - s_{A*}(j)`,
`s_{A*}(i) = 2 ^ (k - 1 - i)` for `2 ≤ i ≤ j`, `#B* + 1 ≤ #A*`, and `#B < #A`. -/
theorem isBlockedSizePair_truncateSize_and_card_lt (hk : 3 ≤ k) (hm : 2 ^ (k - 2) ≤ m)
    {A B : Finset (Fin m × Fin k)} (hblk : IsBlockedSizePair m k A B)
    (hA1 : ∀ t, (A ∩ sizePart m k t).Nonempty)
    (hAB1 : ∀ t, #(A ∩ sizePart m k t) = 1 → (B ∩ sizePart m k t).Nonempty)
    (hB1 : ∀ t, 1 < #(B ∩ sizePart m k t) → #(A ∩ sizePart m k t) = 1) :
    let j := sizeTruncLevel A B
    let Astar := truncateSizeA j A
    let Bstar := truncateSizeB j A B
    IsBlockedSizePair m k Astar Bstar ∧ #B + #Astar ≤ #Bstar + #A ∧
      atLeastPartProfile Astar (j + 1) = 0 ∧
      atLeastPartProfile Astar j ≤ exactPartProfile Bstar 0 ∧
      atLeastPartProfile Bstar 1 ≤ m - atLeastPartProfile Astar j ∧
      (∀ i, 2 ≤ i → i ≤ j → atLeastPartProfile Astar i = 2 ^ (k - 1 - i)) ∧
      #Bstar + 1 ≤ #Astar ∧ #B < #A := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hj2, hjk, hj_disj, hj_min⟩ := sizeTruncLevel_spec hk hm hblk hA1 hAB1
  let j := sizeTruncLevel A B
  let Astar := truncateSizeA j A
  let Bstar := truncateSizeB j A B
  have hBstar_sub : Bstar ⊆ B := filter_subset _ B
  have hAstar_mem : Astar ∈ sizeExchangeGridFamily m k :=
    isLowerSet_sizeExchangeGridFamily m k (truncateSizeA_subset (j := j) A) hblk.1
  have hBstar_mem : Bstar ∈ sizeExchangeGridFamily m k :=
    isLowerSet_sizeExchangeGridFamily m k hBstar_sub hblk.2.1
  have hdisj_star : Disjoint Astar Bstar :=
    hblk.2.2.1.mono (truncateSizeA_subset (j := j) A) hBstar_sub
  have hblk_star := isBlockedSizePair_of_saturated hk2 hAstar_mem hBstar_mem hdisj_star
    fun t hBstar_ne ↦ by
      rw [truncateSizeB_inter] at hBstar_ne
      have hle_j : #(A ∩ sizePart m k t) ≤ j := by
        by_contra! hgt
        simp [hgt.not_ge] at hBstar_ne
      simp only [hle_j, ↓reduceIte] at hBstar_ne
      have hne_j : #(A ∩ sizePart m k t) ≠ j := fun heq ↦
        not_nonempty_empty (hj_disj t heq ▸ hBstar_ne)
      rw [isProfileSaturated_def, card_truncateSizeA_inter, Nat.min_eq_right hle_j,
        atLeast_truncateSizeA_of_le A (by omega)]
      exact (isProfileSaturated_def m k A _).mp (hblk.isProfileSaturated_succ hk2 hBstar_ne)
  have hsurplus : #B + #Astar ≤ #Bstar + #A := by
    rw [card_eq_sum_inter_sizePart B, card_eq_sum_inter_sizePart Astar,
      card_eq_sum_inter_sizePart Bstar, card_eq_sum_inter_sizePart A, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    rw [card_truncateSizeA_inter, truncateSizeB_inter]
    split_ifs with hle
    · rw [Nat.min_eq_right hle]
    · have : #(B ∩ sizePart m k t) ≤ 1 := by
        by_contra! hBgt1
        have := hB1 t hBgt1
        omega
      rw [card_empty, Nat.min_eq_left (by omega)]
      omega
  have hc44_i : atLeastPartProfile Astar (j + 1) = 0 := by
    rw [atLeastPartProfile_def, card_eq_zero, filter_eq_empty_iff]
    intro t _ hle
    rw [card_truncateSizeA_inter] at hle
    omega
  have hc44_ii : atLeastPartProfile Astar j ≤ exactPartProfile Bstar 0 :=
    card_le_card fun t ht ↦ mem_filter.mpr ⟨mem_univ t, by
      have htj := (mem_filter.mp ht).2
      rw [card_truncateSizeA_inter] at htj
      rw [truncateSizeB_inter]
      split_ifs <;> [rw [hj_disj t (by omega), card_empty]; exact card_empty]⟩
  have hsBstar_1 : atLeastPartProfile Bstar 1 ≤ m - atLeastPartProfile Astar j := by
    have hp0 := exactPartProfile_eq_sub Bstar 0
    change exactPartProfile Bstar 0 = atLeastPartProfile Bstar 0 - atLeastPartProfile Bstar 1 at hp0
    rw [atLeastPartProfile_zero] at hp0
    have := atLeastPartProfile_le Bstar 1
    omega
  have hc44_iii : ∀ i, 2 ≤ i → i ≤ j → atLeastPartProfile Astar i = 2 ^ (k - 1 - i) :=
    fun i hi₂ hij ↦ by
      rw [atLeast_truncateSizeA_of_le A hij]
      obtain ⟨t, htA, htB⟩ := hj_min (i - 1) (by omega) (by omega)
      have hsat := hblk.isProfileSaturated_succ hk2 htB
      rwa [htA, Nat.sub_add_cancel (by omega),
        isProfileSaturated_of_two_le_iff hi₂ (hij.trans hjk)] at hsat
  have hsAstar_1 : atLeastPartProfile Astar 1 = m :=
    (atLeast_truncateSizeA_of_le A (by omega)).trans (atLeast_one_eq_of_nonempty hA1)
  have hcard_Astar : #Astar = m + ∑ i ∈ Icc 2 j, 2 ^ (k - 1 - i) := by
    rw [card_eq_sum_atLeastPartProfile, sum_Icc_split3 hj2 hjk, hsAstar_1,
      Nat.eq_zero_of_le_zero ((atLeastPartProfile_anti Astar (by omega)).trans_eq hc44_i),
      sum_congr rfl fun i hi ↦ hc44_iii i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,
      sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero
        ((atLeastPartProfile_anti Astar (mem_Icc.mp hi).1).trans_eq hc44_i)]
    omega
  have hcard_Bstar : #Bstar + 2 ^ (k - 1 - j) ≤
      m + (∑ i ∈ Icc 2 j, 2 ^ (k - 1 - i)) + ∑ i ∈ Icc (j + 1) (k - 1), 2 ^ (k - 1 - i) := by
    rw [card_eq_sum_atLeastPartProfile, sum_Icc_split3 (j := j) hj2 hjk,
      hblk_star.atLeastPartProfile_right_self_eq_zero hk2]
    have hsj_eq : atLeastPartProfile Astar j = 2 ^ (k - 1 - j) := hc44_iii j hj2 le_rfl
    have : 2 ^ (k - 1 - j) ≤ m := hsj_eq ▸ atLeastPartProfile_le Astar j
    have hsm1 : ∑ i ∈ Icc 2 j, atLeastPartProfile Bstar i ≤ ∑ i ∈ Icc 2 j, 2 ^ (k - 1 - i) :=
      sum_le_sum fun i hi ↦ (mem_sizeExchangeGridFamily_iff.mp hBstar_mem).2 i (mem_Icc.mp hi).1
        ((mem_Icc.mp hi).2.trans hjk)
    have hsm2 : ∑ i ∈ Icc (j + 1) (k - 1), atLeastPartProfile Bstar i ≤
        ∑ i ∈ Icc (j + 1) (k - 1), 2 ^ (k - 1 - i) :=
      sum_le_sum fun i hi ↦ (mem_sizeExchangeGridFamily_iff.mp hBstar_mem).2 i
        (by have := (mem_Icc.mp hi).1; omega) (mem_Icc.mp hi).2
    rw [hsj_eq] at hsBstar_1
    omega
  have htail : (∑ i ∈ Icc (j + 1) (k - 1), 2 ^ (k - 1 - i)) + 1 = 2 ^ (k - 1 - j) := by
    simpa [show k - (j + 1) = k - 1 - j by omega] using
      sum_two_pow_Icc (a := j + 1) (k := k) (by omega) (by omega)
  have hstrict_star : #Bstar + 1 ≤ #Astar := by omega
  exact ⟨hblk_star, hsurplus, hc44_i, hc44_ii, hsBstar_1, hc44_iii, hstrict_star, by omega⟩

/-- For `3 ≤ k` and `2 ^ (k - 2) ≤ m`, `sizeExchangeGridFamily m k` satisfies
`HasSizeExchange`. -/
theorem hasSizeExchange_sizeExchangeGridFamily (hk : 3 ≤ k) (hm : 2 ^ (k - 2) ≤ m) :
    HasSizeExchange (sizeExchangeGridFamily m k) := by
  rw [hasSizeExchange_iff]
  intro A₀ hA₀ B₀ hB₀ _ hB₀ne hdisj₀ hle₀
  by_contra! hno
  obtain ⟨A, B, hmax, hA1, hAB1, hB1⟩ :=
    exists_isMaximalSizeCounterexample_right_card_gt_one_imp_eq_one hk hm
      ⟨A₀, B₀, ⟨⟨hA₀, hB₀, hdisj₀, hno⟩, hB₀ne, hle₀⟩⟩
  have := (isBlockedSizePair_truncateSize_and_card_lt hk hm hmax.1.1 hA1 hAB1 hB1).2.2.2.2.2.2.2
  exact absurd hmax.1.2.2 (by omega)

private def strictExcessWitnessA : Finset (Fin 8 × Fin 5) := univ.filter fun p ↦
  if p.1.1 < 2 then p.2.1 < 3 else if p.1.1 < 4 then p.2.1 < 2 else p.2.1 < 1

private def strictExcessWitnessB : Finset (Fin 8 × Fin 5) :=
  univ.filter fun p ↦ (p.1.1 = 2 ∧ p.2.1 = 2) ∨ (4 ≤ p.1.1 ∧ p.2.1 = 1)

/-- Formalization note (Claim 4.4(ii) sharpness, `main.tex` line 479): on `Fin 8 × Fin 5`
(`m = 8, k = 5`), there exists an already-truncated blocked disjoint pair `(A, B)` in
`sizeExchangeGridFamily 8 5` meeting every block with `#(A ∩ X_t) = 1 → (B ∩ X_t).Nonempty`,
`1 < #(B ∩ X_t) → #(A ∩ X_t) = 1`, and minimal `sizeTruncLevel A B = 3`, witnessing strict
inequality `s_A(j) < p_B(0)` (`2 < 3`, so `p_B(0) ≠ s_A(3)`) and showing that Claim 4.4(ii)'s
`p_B(0) ≥ s_A(j)` in `arXiv:2103.14358v3` cannot be tightened to equality. -/
theorem exists_isBlockedSizePair_exactPartProfile_zero_ne_atLeastPartProfile :
    ∃ A B : Finset (Fin 8 × Fin 5), IsBlockedSizePair 8 5 A B ∧
      (∀ t : Fin 8, (A ∩ sizePart 8 5 t).Nonempty) ∧
      (∀ t : Fin 8, #(A ∩ sizePart 8 5 t) = 1 → (B ∩ sizePart 8 5 t).Nonempty) ∧
      (∀ t : Fin 8, 1 < #(B ∩ sizePart 8 5 t) → #(A ∩ sizePart 8 5 t) = 1) ∧
      sizeTruncLevel A B = 3 ∧ (∀ t : Fin 8, #(A ∩ sizePart 8 5 t) ≤ 3) ∧
      exactPartProfile B 0 = 3 ∧ atLeastPartProfile A 3 = 2 ∧
      exactPartProfile B 0 ≠ atLeastPartProfile A 3 := by
  have hfin : ∀ X : Finset (Fin 8 × Fin 5), X ∈ sizeExchangeGridFamily 8 5 ↔
      atLeastPartProfile X 5 ≤ 1 ∧
        ∀ i : Fin 5, 2 ≤ i.1 → atLeastPartProfile X i.1 ≤ 2 ^ (5 - 1 - i.1) :=
    fun X ↦ by simp [sizeExchangeGridFamily]
  refine ⟨strictExcessWitnessA, strictExcessWitnessB, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  rw [isBlockedSizePair_def, hfin strictExcessWitnessA, hfin strictExcessWitnessB]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp_rw [hfin]
  decide

end SizeExchangeProof

end Papers.arxiv_2103_14358
