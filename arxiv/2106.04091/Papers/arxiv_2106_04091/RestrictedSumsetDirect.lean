module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, "A Note on Sumsets and
   Restricted Sumsets", arXiv:2106.04091v1, https://arxiv.org/abs/2106.04091v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04091.Defs
public import Papers.arxiv_2106_04091.Progressions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Lower Bounds and Optimality for Restricted Sumsets in `arXiv:2106.04091`

Formalizes the direct restricted-sumset theorems of Section `\label{sec3}` and the negative /
nonpositive reductions of Section `\label{sec1}` (`main.tex:119-124`, `203-273`):

1. **Paper decomposition (`tailPrefix`, `minBotSum`, `maxTopSum`, `restrPart`)**: prefix subsets
   `A_i = {a_1, ..., a_{k - h_{i-1}}}`, extremal subset sums, and the disjoint interval partition
   `S_1, ..., S_r` inside `H \hat{} A`.
2. **Positive restricted-sumset bound (`\label{restricted-sumset-thm}`, `\label{restricted-eqn1}`,
   `\label{restricted-eqn2}`)**: `restricted_sumset_thm_lower_bound`, the equality partition
   `setRestrictedSumset_eq_biUnion_restrPart_of_card_eq`, and tightness
   `restricted_sumset_thm_optimal`.
3. **Nonnegative `0 ∈ A` corollary (`\label{restricted-sumset-nonve-cor}`,
   `\label{restricted-eqn3}`)**: the shifted-sum step `restricted_sumset_nonneg_cor_step`,
   `restricted_sumset_nonneg_cor`, and tightness `restricted_sumset_nonneg_cor_optimal`.
4. **Interval `[0, r]` corollaries (`main.tex:262-272`)**:
   `restricted_sumset_interval_not_mem_zero`, `restricted_sumset_interval_not_mem_zero_optimal`,
   `restricted_sumset_interval_mem_zero`, and `restricted_sumset_interval_mem_zero_optimal`.
5. **Negative and nonpositive counterparts (`main.tex:119-124`)**:
   `restricted_sumset_neg_lower_bound` and `restricted_sumset_nonpos_zero_mem_lower_bound`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2106_04091

/-! ### Prefix sets, extremal subset sums, and partition sets `restrPart` -/

section Decomposition

/-- Prefix consisting of the `A.card - m` smallest elements of `A : Finset ℤ`. -/
def tailPrefix (A : Finset ℤ) (m : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (A.card - m)).image (seqInt A)

lemma tailPrefix_def (A : Finset ℤ) (m : ℕ) :
    tailPrefix A m = (Finset.Icc 1 (A.card - m)).image (seqInt A) := by
  rw [tailPrefix]

@[simp]
lemma mem_tailPrefix {A : Finset ℤ} {m : ℕ} {x : ℤ} :
    x ∈ tailPrefix A m ↔ ∃ i ∈ Finset.Icc 1 (A.card - m), seqInt A i = x := by
  rw [tailPrefix_def, Finset.mem_image]

lemma tailPrefix_subset (A : Finset ℤ) (m : ℕ) : tailPrefix A m ⊆ A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_tailPrefix.mp hx
  rw [Finset.mem_Icc] at hi
  exact seqInt_mem hi.1 (hi.2.trans (Nat.sub_le _ _))

lemma card_tailPrefix (A : Finset ℤ) (m : ℕ) : (tailPrefix A m).card = A.card - m := by
  rw [tailPrefix_def, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · exact (seqInt_injective_on_Icc A).mono
      (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)))

@[simp]
lemma tailPrefix_zero (A : Finset ℤ) : tailPrefix A 0 = A := by
  rw [tailPrefix_def, Nat.sub_zero, ← eq_image_Icc_seqInt]

lemma seqInt_tailPrefix (A : Finset ℤ) (m : ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ A.card - m) : seqInt (tailPrefix A m) i = seqInt A i := by
  have hmem : ∀ j ∈ Finset.Icc 1 (A.card - m), seqInt A j ∈ tailPrefix A m := fun j hj ↦
    mem_tailPrefix.mpr ⟨j, hj, rfl⟩
  have hmono : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u < v → v ≤ A.card - m → seqInt A u < seqInt A v :=
    fun u v hu huv hv ↦ seqInt_strictMono hu huv (hv.trans (Nat.sub_le _ _))
  exact (seqInt_unique_increasing (card_tailPrefix A m).symm hmem hmono i
    (Finset.mem_Icc.mpr ⟨hi1, hi⟩)).symm

/-- Sum of the `m` smallest elements of `A : Finset ℤ`. -/
def minBotSum (A : Finset ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 m, seqInt A j

lemma minBotSum_def (A : Finset ℤ) (m : ℕ) :
    minBotSum A m = ∑ j ∈ Finset.Icc 1 m, seqInt A j := by
  rw [minBotSum]

@[simp]
lemma minBotSum_zero (A : Finset ℤ) : minBotSum A 0 = 0 := by
  simp [minBotSum_def]

lemma minBotSum_pos {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) {m : ℕ} (hm1 : 1 ≤ m)
    (hmA : m ≤ A.card) : 0 < minBotSum A m := by
  rw [minBotSum_def]
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩⟩
  rw [Finset.mem_Icc] at hj
  exact seqInt_pos_of_forall_pos hApos hj.1 (hj.2.trans hmA)

lemma minBotSum_eq_min'_val_subsumSet {A : Finset ℤ} {m : ℕ} (hmA : m ≤ A.card) :
    minBotSum A m =
      (A.val.subsumSet m).min' (Multiset.subsumSet_nonempty_iff.mpr hmA) := by
  rw [minBotSum_def, Finset.min'_val_subsumSet hmA]
  refine Finset.sum_bij (fun j hj ↦ (⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    have := Fin.mk.inj h
    omega
  · intro i _
    exact ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact seqInt_eq_iff_orderEmbOfFin hj.1 (hj.2.trans hmA) (by dsimp; omega)

/-- Sum of the `m` largest elements of `A : Finset ℤ`. -/
def maxTopSum (A : Finset ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc (A.card - m + 1) A.card, seqInt A j

lemma maxTopSum_def (A : Finset ℤ) (m : ℕ) :
    maxTopSum A m = ∑ j ∈ Finset.Icc (A.card - m + 1) A.card, seqInt A j := by
  rw [maxTopSum]

@[simp]
lemma maxTopSum_zero (A : Finset ℤ) : maxTopSum A 0 = 0 := by
  rw [maxTopSum_def, Nat.sub_zero]
  have hIcc : Finset.Icc (A.card + 1) A.card = ∅ := by
    ext x
    simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  rw [hIcc, Finset.sum_empty]

lemma maxTopSum_eq_max'_val_subsumSet {A : Finset ℤ} {m : ℕ} (hmA : m ≤ A.card) :
    maxTopSum A m =
      (A.val.subsumSet m).max' (Multiset.subsumSet_nonempty_iff.mpr hmA) := by
  rw [maxTopSum_def, Finset.max'_val_subsumSet hmA]
  refine Finset.sum_bij
    (fun j hj ↦ (⟨j - (A.card - m + 1), by rw [Finset.mem_Icc] at hj; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    have := Fin.mk.inj h
    omega
  · intro i _
    exact ⟨A.card - m + i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact seqInt_eq_iff_orderEmbOfFin (by omega) hj.2 (by simp; omega)

lemma minBotSum_tailPrefix_eq {A : Finset ℤ} {m₁ m₂ : ℕ} (hm : m₁ + m₂ ≤ A.card) :
    minBotSum (tailPrefix A m₁) m₂ = minBotSum A m₂ := by
  rw [minBotSum_def, minBotSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact seqInt_tailPrefix A m₁ hj.1 (by omega)

lemma maxTopSum_tailPrefix_add_eq (A : Finset ℤ) (m₁ m₂ : ℕ) :
    maxTopSum (tailPrefix A m₁) m₂ + maxTopSum A m₁ = maxTopSum A (m₁ + m₂) := by
  rw [maxTopSum_def, maxTopSum_def, maxTopSum_def, card_tailPrefix]
  have hsub : A.card - m₁ - m₂ = A.card - (m₁ + m₂) := Nat.sub_sub A.card m₁ m₂
  rw [hsub]
  have hsum1 :
      ∑ j ∈ Finset.Icc (A.card - (m₁ + m₂) + 1) (A.card - m₁), seqInt (tailPrefix A m₁) j =
        ∑ j ∈ Finset.Icc (A.card - (m₁ + m₂) + 1) (A.card - m₁), seqInt A j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact seqInt_tailPrefix A m₁ (by omega) hj.2
  rw [hsum1]
  have hunion :
      Finset.Icc (A.card - (m₁ + m₂) + 1) A.card =
        Finset.Icc (A.card - (m₁ + m₂) + 1) (A.card - m₁) ∪
          Finset.Icc (A.card - m₁ + 1) A.card := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj :
      Disjoint (Finset.Icc (A.card - (m₁ + m₂) + 1) (A.card - m₁))
        (Finset.Icc (A.card - m₁ + 1) A.card) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- The `i`-th partition block `S_i` inside `H \hat{} A`: `S_1 = h_1 \hat{} A`, and for `i ≥ 2`,
`S_i = (h_i - h_{i-1}) \hat{} A_i + max (h_{i-1} \hat{} A)`. -/
def restrPart (H : Finset ℕ) (A : Finset ℤ) (i : ℕ) : Finset ℤ :=
  if i = 1 then A.val.subsumSet (seqNat H 1)
  else ((tailPrefix A (seqNat H (i - 1))).val.subsumSet
    (seqNat H i - seqNat H (i - 1))).image (· + maxTopSum A (seqNat H (i - 1)))

lemma restrPart_def (H : Finset ℕ) (A : Finset ℤ) (i : ℕ) :
    restrPart H A i =
      if i = 1 then A.val.subsumSet (seqNat H 1)
      else ((tailPrefix A (seqNat H (i - 1))).val.subsumSet
        (seqNat H i - seqNat H (i - 1))).image (· + maxTopSum A (seqNat H (i - 1))) := by
  rw [restrPart]

@[simp]
lemma restrPart_one (H : Finset ℕ) (A : Finset ℤ) :
    restrPart H A 1 = A.val.subsumSet (seqNat H 1) := by
  rw [restrPart_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

lemma restrPart_of_two_le (H : Finset ℕ) (A : Finset ℤ) {i : ℕ} (hi : 2 ≤ i) :
    restrPart H A i =
      ((tailPrefix A (seqNat H (i - 1))).val.subsumSet
        (seqNat H i - seqNat H (i - 1))).image (· + maxTopSum A (seqNat H (i - 1))) := by
  rw [restrPart_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

lemma restrPart_nonempty {H : Finset ℕ} {A : Finset ℤ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    (restrPart H A i).Nonempty := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · rw [restrPart_one]
    exact Multiset.subsumSet_nonempty_iff.mpr
      ((seqNat_le_max' hH (by decide) hi).trans hHle)
  · rw [restrPart_of_two_le H A hgt]
    have hle : seqNat H i - seqNat H (i - 1) ≤ (tailPrefix A (seqNat H (i - 1))).card := by
      rw [card_tailPrefix]
      have hsi : seqNat H i ≤ A.card := (seqNat_le_max' hH hi1 hi).trans hHle
      omega
    exact (Multiset.subsumSet_nonempty_iff.mpr hle).image _

lemma restrPart_subset_val_subsumSet {H : Finset ℕ} {A : Finset ℤ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    restrPart H A i ⊆ A.val.subsumSet (seqNat H i) := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · rw [restrPart_one]
  · rw [restrPart_of_two_le H A hgt]
    set m₁ := seqNat H (i - 1)
    set m₂ := seqNat H i - m₁
    have hm1_lt : m₁ < seqNat H i := seqNat_strictMono (by omega) (by omega) hi
    have hsi_le : seqNat H i ≤ A.card := (seqNat_le_max' hH hi1 hi).trans hHle
    have hm1_le : m₁ ≤ A.card := hm1_lt.le.trans hsi_le
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B, hBsub, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hy
    let T : Finset ℤ := (Finset.Icc (A.card - m₁ + 1) A.card).image (seqInt A)
    have hBA : B ⊆ A := hBsub.trans (tailPrefix_subset A m₁)
    have hTA : T ⊆ A := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_Icc] at hj
      exact seqInt_mem (by omega) hj.2
    have hdisj : Disjoint B T := by
      rw [Finset.disjoint_left]
      intro z hzB hzT
      obtain ⟨u, hu, rfl⟩ := mem_tailPrefix.mp (hBsub hzB)
      obtain ⟨v, hv, huv⟩ := Finset.mem_image.mp hzT
      rw [Finset.mem_Icc] at hu hv
      have hlt : seqInt A u < seqInt A v := seqInt_strictMono hu.1 (by omega) hv.2
      exact hlt.ne huv.symm
    have hinjT : Set.InjOn (seqInt A) (Finset.Icc (A.card - m₁ + 1) A.card : Set ℕ) :=
      (seqInt_injective_on_Icc A).mono
        (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_left (by omega)))
    have hTc : T.card = m₁ := by
      dsimp [T]
      rw [Finset.card_image_of_injOn hinjT, Nat.card_Icc]
      omega
    have hTsum : ∑ t ∈ T, t = maxTopSum A m₁ := by
      dsimp [T]
      rw [Finset.sum_image (fun u hu v hv huv ↦ hinjT hu hv huv), maxTopSum_def]
    rw [Finset.mem_val_subsumSet_iff]
    refine ⟨B ∪ T, Finset.union_subset hBA hTA, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hBc, hTc]
      dsimp [m₂]
      omega
    · rw [Finset.sum_union hdisj, hTsum]

lemma restrPart_subset {H : Finset ℕ} {A : Finset ℤ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    restrPart H A i ⊆ H.setRestrictedSumset A := by
  intro x hx
  exact Finset.mem_setRestrictedSumset.mpr
    ⟨seqNat H i, seqNat_mem hi1 hi, restrPart_subset_val_subsumSet hH hHle hi1 hi hx⟩

private lemma min'_eq_of_eq {S T : Finset ℤ} (hST : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.min' hS = T.min' hT := by
  subst hST; rfl

private lemma max'_eq_of_eq {S T : Finset ℤ} (hST : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.max' hS = T.max' hT := by
  subst hST; rfl

private lemma min'_image_add_right {S : Finset ℤ} (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).min' (hS.image _) = S.min' hS + c := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hS))
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hle := Finset.min'_le _ _ hy
    omega

private lemma max'_image_add_right {S : Finset ℤ} (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).max' (hS.image _) = S.max' hS + c := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hle := Finset.le_max' _ _ hy
    omega
  · exact Finset.le_max' (S.image (· + c)) _
      (Finset.mem_image_of_mem (· + c) (Finset.max'_mem S hS))

lemma min'_restrPart {H : Finset ℕ} {A : Finset ℤ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    (restrPart H A i).min' (restrPart_nonempty hH hHle hi1 hi) =
      minBotSum A (seqNat H i - seqNat H (i - 1)) + maxTopSum A (seqNat H (i - 1)) := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · have h1 : seqNat H 1 ≤ A.card := (seqNat_le_max' hH (by decide) hi).trans hHle
    simp only [Nat.sub_self, seqNat_zero, Nat.sub_zero, maxTopSum_zero, add_zero]
    rw [min'_eq_of_eq (restrPart_one H A) _ (Multiset.subsumSet_nonempty_iff.mpr h1),
      minBotSum_eq_min'_val_subsumSet h1]
  · set m₁ := seqNat H (i - 1)
    set m₂ := seqNat H i - m₁
    have h1 : m₁ < seqNat H i := seqNat_strictMono (by omega) (by omega) hi
    have hsi : seqNat H i ≤ A.card := (seqNat_le_max' hH hi1 hi).trans hHle
    have hm : m₁ + m₂ ≤ A.card := by omega
    have hm2_le : m₂ ≤ (tailPrefix A m₁).card := by
      rw [card_tailPrefix]
      omega
    have hne_S : ((tailPrefix A m₁).val.subsumSet m₂).Nonempty :=
      Multiset.subsumSet_nonempty_iff.mpr hm2_le
    rw [min'_eq_of_eq (restrPart_of_two_le H A hgt) _ (hne_S.image _),
      min'_image_add_right hne_S, ← minBotSum_eq_min'_val_subsumSet hm2_le,
      minBotSum_tailPrefix_eq hm]

lemma max'_restrPart {H : Finset ℕ} {A : Finset ℤ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    (restrPart H A i).max' (restrPart_nonempty hH hHle hi1 hi) = maxTopSum A (seqNat H i) := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · have h1 : seqNat H 1 ≤ A.card := (seqNat_le_max' hH (by decide) hi).trans hHle
    rw [max'_eq_of_eq (restrPart_one H A) _ (Multiset.subsumSet_nonempty_iff.mpr h1),
      maxTopSum_eq_max'_val_subsumSet h1]
  · set m₁ := seqNat H (i - 1)
    set m₂ := seqNat H i - m₁
    have h1 : m₁ < seqNat H i := seqNat_strictMono (by omega) (by omega) hi
    have hsi : seqNat H i ≤ A.card := (seqNat_le_max' hH hi1 hi).trans hHle
    have hm2_le : m₂ ≤ (tailPrefix A m₁).card := by
      rw [card_tailPrefix]
      omega
    have hne_S : ((tailPrefix A m₁).val.subsumSet m₂).Nonempty :=
      Multiset.subsumSet_nonempty_iff.mpr hm2_le
    rw [max'_eq_of_eq (restrPart_of_two_le H A hgt) _ (hne_S.image _),
      max'_image_add_right hne_S, ← maxTopSum_eq_max'_val_subsumSet hm2_le,
      maxTopSum_tailPrefix_add_eq]
    congr 1
    omega

lemma max'_restrPart_lt_min'_restrPart_succ {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i + 1 ≤ H.card) :
    (restrPart H A i).max' (restrPart_nonempty hH hHle hi1 (by omega)) <
      (restrPart H A (i + 1)).min' (restrPart_nonempty hH hHle (by omega) hi) := by
  rw [max'_restrPart hH hHle hi1 (by omega), min'_restrPart hH hHle (by omega) hi]
  simp only [Nat.add_sub_cancel]
  have hlt : seqNat H i < seqNat H (i + 1) := seqNat_strictMono hi1 (by omega) hi
  have hle : seqNat H (i + 1) ≤ A.card := (seqNat_le_max' hH (by omega) hi).trans hHle
  have hpos := minBotSum_pos hApos (m := seqNat H (i + 1) - seqNat H i) (by omega) (by omega)
  omega

lemma max'_restrPart_lt_min'_restrPart_of_lt {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ H.card) :
    (restrPart H A i).max' (restrPart_nonempty hH hHle hi1 (hij.le.trans hj)) <
      (restrPart H A j).min' (restrPart_nonempty hH hHle (by omega) hj) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact max'_restrPart_lt_min'_restrPart_succ hApos hH hHle hi1 hj
  | succ t ih =>
    have ih' := ih (by omega) (by omega)
    have hle := Finset.min'_le_max' (restrPart H A (i + t + 1))
      (restrPart_nonempty hH hHle (by omega) (by omega))
    have hsucc := max'_restrPart_lt_min'_restrPart_succ hApos hH hHle
      (i := i + t + 1) (by omega) (by omega)
    exact lt_trans (lt_of_lt_of_le ih' hle) hsucc

lemma pairwiseDisjoint_restrPart {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card) :
    (Finset.Icc 1 H.card : Set ℕ).PairwiseDisjoint (restrPart H A) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsep := max'_restrPart_lt_min'_restrPart_of_lt hApos hH hHle hi.1 hlt hj.2
    have h1 := Finset.le_max' _ x hxi
    have h2 := Finset.min'_le _ x hxj
    omega
  · have hsep := max'_restrPart_lt_min'_restrPart_of_lt hApos hH hHle hj.1 hlt hi.2
    have h1 := Finset.le_max' _ x hxj
    have h2 := Finset.min'_le _ x hxi
    omega

lemma card_restrPart_of_two_le (H : Finset ℕ) (A : Finset ℤ) {i : ℕ} (hi : 2 ≤ i) :
    (restrPart H A i).card =
      ((tailPrefix A (seqNat H (i - 1))).val.subsumSet
        (seqNat H i - seqNat H (i - 1))).card := by
  rw [restrPart_of_two_le H A hi, Finset.card_image_of_injective _ (add_left_injective _)]

lemma card_restrPart_ge {H : Finset ℕ} (hH : H.Nonempty)
    {A : Finset ℤ} (hHle : H.max' hH ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) :
    (seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1 ≤
      (restrPart H A i).card := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · rw [restrPart_one, seqNat_zero, Nat.sub_zero]
    exact theoremII_direct ((seqNat_le_max' hH (by decide) hi).trans hHle)
  · rw [card_restrPart_of_two_le H A hgt]
    have hlt : seqNat H (i - 1) < seqNat H i := seqNat_strictMono (by omega) (by omega) hi
    have hsi : seqNat H i ≤ A.card := (seqNat_le_max' hH hi1 hi).trans hHle
    have hle : seqNat H i - seqNat H (i - 1) ≤ (tailPrefix A (seqNat H (i - 1))).card := by
      rw [card_tailPrefix]
      omega
    have hsub := theoremII_direct hle
    rw [card_tailPrefix] at hsub
    have heq : A.card - seqNat H (i - 1) - (seqNat H i - seqNat H (i - 1)) =
        A.card - seqNat H i := by omega
    rwa [heq] at hsub

lemma sum_card_restrPart_ge {H : Finset ℕ} (hH : H.Nonempty)
    {A : Finset ℤ} (hHle : H.max' hH ≤ A.card) :
    restrictedLowerBound H A.card ≤ ∑ i ∈ Finset.Icc 1 H.card, (restrPart H A i).card := by
  rw [restrictedLowerBound_def]
  have hle :
      ∑ i ∈ Finset.Icc 1 H.card,
          ((seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1) ≤
        ∑ i ∈ Finset.Icc 1 H.card, (restrPart H A i).card := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact card_restrPart_ge hH hHle hi.1 hi.2
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hle
  omega

end Decomposition

/-! ### Main direct theorem and optimality for positive integers -/

section RestrictedDirect

/-- Direct lower bound for `H \hat{} A` when `A` consists of positive integers and
`H : Finset ℕ` is nonempty with `max H ≤ |A|` (generalizing `∀ h ∈ H, 0 < h`). -/
theorem restricted_sumset_thm_lower_bound {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card) :
    restrictedLowerBound H A.card ≤ (H.setRestrictedSumset A).card := by
  have hsub : (Finset.Icc 1 H.card).biUnion (restrPart H A) ⊆ H.setRestrictedSumset A := by
    refine Finset.biUnion_subset.mpr fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact restrPart_subset hH hHle hi.1 hi.2
  calc restrictedLowerBound H A.card
      ≤ ∑ i ∈ Finset.Icc 1 H.card, (restrPart H A i).card :=
        sum_card_restrPart_ge hH hHle
    _ = ((Finset.Icc 1 H.card).biUnion (restrPart H A)).card :=
        (Finset.card_biUnion (pairwiseDisjoint_restrPart hApos hH hHle)).symm
    _ ≤ (H.setRestrictedSumset A).card := Finset.card_le_card hsub

/-- Equality partition for `H \hat{} A` when
`(H \hat{} A).card = restrictedLowerBound H A.card`. -/
lemma setRestrictedSumset_eq_biUnion_restrPart_of_card_eq {A : Finset ℤ}
    (hApos : ∀ a ∈ A, 0 < a) {H : Finset ℕ} (hH : H.Nonempty)
    (hHle : H.max' hH ≤ A.card)
    (heq : (H.setRestrictedSumset A).card = restrictedLowerBound H A.card) :
    H.setRestrictedSumset A = (Finset.Icc 1 H.card).biUnion (restrPart H A) ∧
      ∀ i ∈ Finset.Icc 1 H.card,
        (restrPart H A i).card =
          (seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1 := by
  have hsub : (Finset.Icc 1 H.card).biUnion (restrPart H A) ⊆ H.setRestrictedSumset A := by
    refine Finset.biUnion_subset.mpr fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact restrPart_subset hH hHle hi.1 hi.2
  have hsum_ge := sum_card_restrPart_ge hH hHle
  have hcard_bi :
      ((Finset.Icc 1 H.card).biUnion (restrPart H A)).card =
        ∑ i ∈ Finset.Icc 1 H.card, (restrPart H A i).card :=
    Finset.card_biUnion (pairwiseDisjoint_restrPart hApos hH hHle)
  have hcard_le : (H.setRestrictedSumset A).card ≤
      ((Finset.Icc 1 H.card).biUnion (restrPart H A)).card := by
    rw [heq, hcard_bi]
    exact hsum_ge
  have hU_eq : (Finset.Icc 1 H.card).biUnion (restrPart H A) = H.setRestrictedSumset A :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  refine ⟨hU_eq.symm, ?_⟩
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 H.card,
          ((seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1) =
        ∑ i ∈ Finset.Icc 1 H.card, (restrPart H A i).card := by
    have h1 :
        ∑ i ∈ Finset.Icc 1 H.card,
            ((seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1) =
          restrictedLowerBound H A.card := by
      rw [restrictedLowerBound_def, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        smul_eq_mul, mul_one]
      omega
    rw [h1, ← heq, ← hU_eq, hcard_bi]
  have hle_each :
      ∀ i ∈ Finset.Icc 1 H.card,
        (seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1 ≤
          (restrPart H A i).card := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    exact card_restrPart_ge hH hHle hi.1 hi.2
  intro i hi
  exact ((Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq i hi).symm

private lemma sum_le_sum_Icc_top_of_forall_le {B : Finset ℤ} {u : ℤ} (hBu : ∀ b ∈ B, b ≤ u) :
    ∑ b ∈ B, b ≤ ∑ c ∈ Finset.Icc (u - (B.card : ℤ) + 1) u, c := by
  let C : Finset ℤ := Finset.Icc (u - (B.card : ℤ) + 1) u
  have hCcard : C.card = B.card := by
    dsimp [C]
    rw [Int.card_Icc]
    omega
  have hcard_diff : (B \ C).card = (C \ B).card := by
    have h1 : (B \ C).card + (B ∩ C).card = B.card := Finset.card_sdiff_add_card_inter B C
    have h2 : (C \ B).card + (C ∩ B).card = C.card := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm C B] at h2
    omega
  have hsumB : ∑ b ∈ B, b = ∑ b ∈ B \ C, b + ∑ b ∈ B ∩ C, b := by
    have hB : B = (B \ C) ∪ (B ∩ C) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (B \ C) (B ∩ C) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    conv_lhs => rw [hB, Finset.sum_union hdisj]
  have hsumC : ∑ c ∈ C, c = ∑ c ∈ C \ B, c + ∑ c ∈ B ∩ C, c := by
    have hC : C = (C \ B) ∪ (B ∩ C) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (C \ B) (B ∩ C) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    conv_lhs => rw [hC, Finset.sum_union hdisj]
  have hle1 : ∑ b ∈ B \ C, b ≤ (B \ C).card • (u - (B.card : ℤ)) := by
    calc ∑ b ∈ B \ C, b ≤ ∑ _b ∈ B \ C, (u - (B.card : ℤ)) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          rw [Finset.mem_sdiff] at hb
          have hb_u := hBu b hb.1
          have hnot : ¬ (u - (B.card : ℤ) + 1 ≤ b ∧ b ≤ u) := by
            simpa [C, Finset.mem_Icc] using hb.2
          omega
      _ = (B \ C).card • (u - (B.card : ℤ)) := Finset.sum_const _
  have hle2 : (C \ B).card • (u - (B.card : ℤ)) ≤ ∑ c ∈ C \ B, c := by
    calc (C \ B).card • (u - (B.card : ℤ))
        = ∑ _c ∈ C \ B, (u - (B.card : ℤ)) := (Finset.sum_const _).symm
      _ ≤ ∑ c ∈ C \ B, c := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rw [Finset.mem_sdiff] at hc
          have hc_mem : u - (B.card : ℤ) + 1 ≤ c ∧ c ≤ u :=
            Finset.mem_Icc.mp hc.1
          omega
  rw [hsumB, hsumC]
  linarith [hle1, hle2, show (B \ C).card • (u - (B.card : ℤ)) =
    (C \ B).card • (u - (B.card : ℤ)) by rw [hcard_diff]]

private lemma sum_Icc_nat_top (r u : ℕ) (hru : r ≤ u) :
    ∑ j ∈ Finset.Icc (u - r + 1) u, j = r * u - r * (r - 1) / 2 := by
  have h2 : ∀ m : ℕ, m ≤ u → 2 * ∑ j ∈ Finset.Icc (u - m + 1) u, j = m * (2 * u - m + 1) := by
    intro m hm
    induction m with
    | zero =>
      have hIcc : Finset.Icc (u - 0 + 1) u = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hIcc, Finset.sum_empty]
      simp
    | succ s ih =>
      have ihs := ih (by omega)
      have hIcc : Finset.Icc (u - (s + 1) + 1) u =
          insert (u - s) (Finset.Icc (u - s + 1) u) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : u - s ∉ Finset.Icc (u - s + 1) u := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, Nat.mul_add, ihs]
      zify [hm, show s ≤ u by omega, show s ≤ 2 * u by omega, show s + 1 ≤ 2 * u by omega]
      ring
  have h2r := h2 r hru
  have hdiv : 2 ∣ r * (r - 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hmul : r * (r - 1) ≤ 2 * (r * u) := by
    calc r * (r - 1) ≤ r * (2 * u) := Nat.mul_le_mul_left r (by omega)
      _ = 2 * (r * u) := by ring
  have hident : r * (2 * u - r + 1) = 2 * (r * u) - r * (r - 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · zify [hr0, hru, show r ≤ 2 * u by omega, show r * (r - 1) ≤ 2 * (r * u) by exact hmul]
      ring
  rw [hident] at h2r
  omega

private lemma sum_Icc_int_top_cast (r u : ℕ) (hru : r ≤ u) :
    ∑ c ∈ Finset.Icc ((u : ℤ) - (r : ℤ) + 1) (u : ℤ), c =
      ((r * u - r * (r - 1) / 2 : ℕ) : ℤ) := by
  have himg :
      Finset.Icc ((u : ℤ) - (r : ℤ) + 1) (u : ℤ) =
        (Finset.Icc (u - r + 1) u).image (Nat.cast (R := ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
      exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun x _ y _ hxy ↦ Int.natCast_inj.mp hxy), ← Nat.cast_sum,
    sum_Icc_nat_top r u hru]

private lemma sum_le_top_cast_of_card_le {B : Finset ℤ} {u r : ℕ} (hBu : ∀ b ∈ B, b ≤ (u : ℤ))
    (hBr : B.card ≤ r) (hru : r ≤ u) :
    ∑ b ∈ B, b ≤ ((r * u - r * (r - 1) / 2 : ℕ) : ℤ) := by
  have h1 := sum_le_sum_Icc_top_of_forall_le hBu
  have hIcc_sub :
      Finset.Icc ((u : ℤ) - (B.card : ℤ) + 1) (u : ℤ) ⊆
        Finset.Icc ((u : ℤ) - (r : ℤ) + 1) (u : ℤ) := by
    intro c hc
    rw [Finset.mem_Icc] at hc ⊢
    omega
  have hnonneg : ∀ c ∈ Finset.Icc ((u : ℤ) - (r : ℤ) + 1) (u : ℤ), (0 : ℤ) ≤ c := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    omega
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun c hc _ ↦ hnonneg c hc
  rw [sum_Icc_int_top_cast r u hru] at h2
  exact h1.trans h2

/-- Optimality of `restricted_sumset_thm_lower_bound` via `A = [1, k]` and `H = [1, r]`. -/
theorem restricted_sumset_thm_optimal {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let A := Finset.Icc (1 : ℤ) k
    let H := Finset.Icc 1 r
    (∀ a ∈ A, 0 < a) ∧ A.card = k ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧ H.card = r ∧
      (H.setRestrictedSumset A).card = restrictedLowerBound H A.card ∧
      (H.setRestrictedSumset A).card = r * k - r * (r - 1) / 2 := by
  intro A H
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
    rw [Finset.mem_Icc] at ha; omega
  have hAc : A.card = k := by
    dsimp [A]; rw [Int.card_Icc]; omega
  have hH : H.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩⟩
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHc : H.card = r := by
    dsimp [H]; rw [Nat.card_Icc]; omega
  have hHle : H.max' hH ≤ A.card := by
    rw [hAc]
    exact Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrk
  have hlo : r * k - r * (r - 1) / 2 ≤ (H.setRestrictedSumset A).card := by
    have hlb := restricted_sumset_thm_lower_bound hApos hH hHle
    rwa [hAc, restrictedLowerBound_Icc_one hrk] at hlb
  let U : ℕ := r * k - r * (r - 1) / 2
  have hsub : H.setRestrictedSumset A ⊆ Finset.Icc (1 : ℤ) (U : ℤ) := by
    intro x hx
    obtain ⟨h, hh, hmem⟩ := Finset.mem_setRestrictedSumset.mp hx
    obtain ⟨B, hBA, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hmem
    have hhr : h ≤ r := (Finset.mem_Icc.mp hh).2
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hlo_x : 1 ≤ ∑ b ∈ B, b := by
      have hpos : ∀ b ∈ B, 1 ≤ b := fun b hb ↦ by
        have := Finset.mem_Icc.mp (hBA hb)
        omega
      calc (1 : ℤ) ≤ (B.card : ℤ) := by rw [hBc]; exact_mod_cast hh1
        _ = ∑ _b ∈ B, (1 : ℤ) := by simp [Finset.sum_const]
        _ ≤ ∑ b ∈ B, b := Finset.sum_le_sum hpos
    have hle_u : ∀ b ∈ B, b ≤ (k : ℤ) := fun b hb ↦ (Finset.mem_Icc.mp (hBA hb)).2
    exact Finset.mem_Icc.mpr ⟨hlo_x, sum_le_top_cast_of_card_le hle_u (hBc ▸ hhr) hrk⟩
  have hhi : (H.setRestrictedSumset A).card ≤ U := by
    calc (H.setRestrictedSumset A).card
        ≤ (Finset.Icc (1 : ℤ) (U : ℤ)).card := Finset.card_le_card hsub
      _ = U := by rw [Int.card_Icc]; omega
  have heq_U : (H.setRestrictedSumset A).card = U := le_antisymm hhi hlo
  have heq_lb : (H.setRestrictedSumset A).card = restrictedLowerBound H A.card := by
    rw [heq_U, hAc, restrictedLowerBound_Icc_one hrk]
  exact ⟨hApos, hAc, hH, hHpos, hHc, heq_lb, heq_U⟩

end RestrictedDirect

/-! ### Nonnegative `0 ∈ A` corollary and optimality -/

section RestrictedNonneg

/-- Shifted-sum cardinality step for `0 ∈ A`:
`|(H \hat{} (A \ {0}))| + min(H) ≤ |H \hat{} A|`. -/
lemma restricted_sumset_nonneg_cor_step {A : Finset ℤ} (hAnonneg : ∀ a ∈ A, 0 ≤ a)
    (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ} (hH : H.Nonempty) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' hH ≤ A.card - 1) :
    (H.setRestrictedSumset (A.erase 0)).card + H.min' hH ≤
      (H.setRestrictedSumset A).card := by
  let A' : Finset ℤ := A.erase 0
  have hA'pos : ∀ a ∈ A', 0 < a := fun a ha ↦ by
    have hmem := Finset.mem_erase.mp ha
    have hnn := hAnonneg a hmem.2
    omega
  have hA'c : A'.card = A.card - 1 := Finset.card_erase_of_mem h0
  let h₁ : ℕ := H.min' hH
  have hh₁_mem : h₁ ∈ H := Finset.min'_mem H hH
  have hh₁_pos : 1 ≤ h₁ := hHpos h₁ hh₁_mem
  have hh₁_le : h₁ ≤ A'.card := by
    rw [hA'c]
    exact (Finset.min'_le_max' H hH).trans hHle
  let s : ℕ → ℤ := fun i ↦
    ∑ j ∈ (Finset.Icc 1 h₁).erase (h₁ - i + 1), seqInt A' j
  let S : Finset ℤ := (Finset.Icc 1 h₁).image s
  have hs_mem : ∀ i ∈ Finset.Icc 1 h₁, s i ∈ H.setRestrictedSumset A := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    let J : Finset ℕ := (Finset.Icc 1 h₁).erase (h₁ - i + 1)
    let B' : Finset ℤ := J.image (seqInt A')
    let B : Finset ℤ := insert 0 B'
    have hJsub : J ⊆ Finset.Icc 1 A'.card :=
      (Finset.erase_subset _ _).trans (Finset.Icc_subset_Icc_right hh₁_le)
    have hB'A : B' ⊆ A' := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_Icc.mp (hJsub hj)
      exact seqInt_mem hj'.1 hj'.2
    have h0not : (0 : ℤ) ∉ B' := fun h ↦ by
      have := hA'pos 0 (hB'A h)
      omega
    have hBA : B ⊆ A := Finset.insert_subset h0 (hB'A.trans (Finset.erase_subset 0 A))
    have hinjJ : Set.InjOn (seqInt A') (J : Set ℕ) :=
      (seqInt_injective_on_Icc A').mono (Finset.coe_subset.mpr hJsub)
    have hB'c : B'.card = h₁ - 1 := by
      dsimp [B', J]
      rw [Finset.card_image_of_injOn hinjJ,
        Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
      omega
    have hBc : B.card = h₁ := by
      dsimp [B]
      rw [Finset.card_insert_of_notMem h0not, hB'c]
      omega
    have hBsum : ∑ b ∈ B, b = s i := by
      dsimp [B, B', s, J]
      rw [Finset.sum_insert h0not, zero_add,
        Finset.sum_image (fun u hu v hv huv ↦ hinjJ hu hv huv)]
    exact Finset.mem_setRestrictedSumset.mpr
      ⟨h₁, hh₁_mem, Finset.mem_val_subsumSet_iff.mpr ⟨B, hBA, hBc, hBsum⟩⟩
  have hs_strict : ∀ ⦃i₁ i₂ : ℕ⦄, 1 ≤ i₁ → i₁ < i₂ → i₂ ≤ h₁ → s i₁ < s i₂ := by
    intro i₁ i₂ hi₁ hij hi₂
    dsimp [s]
    have hm1 : h₁ - i₁ + 1 ∈ Finset.Icc 1 h₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm2 : h₁ - i₂ + 1 ∈ Finset.Icc 1 h₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := Finset.sum_erase_add (Finset.Icc 1 h₁) (seqInt A') hm1
    have h2 := Finset.sum_erase_add (Finset.Icc 1 h₁) (seqInt A') hm2
    have hlt : seqInt A' (h₁ - i₂ + 1) < seqInt A' (h₁ - i₁ + 1) :=
      seqInt_strictMono (by omega) (by omega) (by omega)
    linarith
  have hs_lt : ∀ i ∈ Finset.Icc 1 h₁, ∀ x ∈ H.setRestrictedSumset A', s i < x := by
    intro i hi x hx
    rw [Finset.mem_Icc] at hi
    obtain ⟨h, hh, hmem⟩ := Finset.mem_setRestrictedSumset.mp hx
    have hh_le : h ≤ A'.card := by
      rw [hA'c]
      exact (Finset.le_max' H h hh).trans hHle
    have hh1_le_h : h₁ ≤ h := Finset.min'_le H h hh
    have hmin_x : minBotSum A' h ≤ x := by
      rw [minBotSum_eq_min'_val_subsumSet hh_le]
      exact Finset.min'_le _ _ hmem
    have hmin_mono : minBotSum A' h₁ ≤ minBotSum A' h := by
      rw [minBotSum_def, minBotSum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hh1_le_h)
        fun j hj _ ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact (seqInt_pos_of_forall_pos hA'pos hj.1 (hj.2.trans hh_le)).le
    have hsi_lt : s i < minBotSum A' h₁ := by
      dsimp [s]
      rw [minBotSum_def]
      have hm : h₁ - i + 1 ∈ Finset.Icc 1 h₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq := Finset.sum_erase_add (Finset.Icc 1 h₁) (seqInt A') hm
      have hpos : 0 < seqInt A' (h₁ - i + 1) :=
        seqInt_pos_of_forall_pos hA'pos (by omega) (by omega)
      linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hsi_lt hmin_mono) hmin_x
  have hScard : S.card = h₁ := by
    dsimp [S]
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim ((hs_strict hi₁.1 hlt hi₂.2).ne heq)
      · rfl
      · exact False.elim ((hs_strict hi₂.1 hgt hi₁.2).ne heq.symm)
  have hSsub : S ⊆ H.setRestrictedSumset A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hs_mem i hi
  have hA'sub : H.setRestrictedSumset A' ⊆ H.setRestrictedSumset A :=
    Finset.setRestrictedSumset_subset_setRestrictedSumset_right H (Finset.erase_subset 0 A)
  have hdisj : Disjoint (H.setRestrictedSumset A') S := by
    rw [Finset.disjoint_left]
    intro x hxA' hxS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
    exact (hs_lt i hi (s i) hxA').ne rfl
  calc (H.setRestrictedSumset A').card + h₁
      = (H.setRestrictedSumset A').card + S.card := by rw [hScard]
    _ = (H.setRestrictedSumset A' ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (H.setRestrictedSumset A).card := Finset.card_le_card (Finset.union_subset hA'sub hSsub)

/-- Direct lower bound for `H \hat{} A` when `A` consists of nonnegative integers with `0 ∈ A`
and `H` consists of positive integers with `max H ≤ |A| - 1`. -/
theorem restricted_sumset_nonneg_cor {A : Finset ℤ} (hAnonneg : ∀ a ∈ A, 0 ≤ a)
    (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ} (hH : H.Nonempty) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' hH ≤ A.card - 1) :
    restrictedNonnegLowerBound H A.card ≤ (H.setRestrictedSumset A).card := by
  have hA'pos : ∀ a ∈ A.erase 0, 0 < a := fun a ha ↦ by
    have hmem := Finset.mem_erase.mp ha
    have hnn := hAnonneg a hmem.2
    omega
  have hA'c : (A.erase 0).card = A.card - 1 := Finset.card_erase_of_mem h0
  have hlb := restricted_sumset_thm_lower_bound hA'pos hH (by rwa [hA'c])
  rw [hA'c] at hlb
  have hstep := restricted_sumset_nonneg_cor_step hAnonneg h0 hH hHpos hHle
  rw [restrictedNonnegLowerBound_eq_restrictedLowerBound_sub_one hH A.card]
  omega

/-- Optimality of `restricted_sumset_nonneg_cor` via `A = [0, k - 1]` and `H = [1, r]`. -/
theorem restricted_sumset_nonneg_cor_optimal {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    let A := Finset.Icc (0 : ℤ) ((k : ℤ) - 1)
    let H := Finset.Icc 1 r
    (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧ A.card = k ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      H.card = r ∧ (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card ∧
      (H.setRestrictedSumset A).card = r * k - r * (r + 1) / 2 + 1 := by
  intro A H
  have hAnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ (Finset.mem_Icc.mp ha).1
  have h0 : (0 : ℤ) ∈ A := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hAc : A.card = k := by
    dsimp [A]; rw [Int.card_Icc]; omega
  have hH : H.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩⟩
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHc : H.card = r := by
    dsimp [H]; rw [Nat.card_Icc]; omega
  have hHle : H.max' hH ≤ A.card - 1 := by
    rw [hAc]
    exact Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrk
  have hlo : r * k - r * (r + 1) / 2 + 1 ≤ (H.setRestrictedSumset A).card := by
    have hlb := restricted_sumset_nonneg_cor hAnonneg h0 hH hHpos hHle
    rwa [hAc, restrictedNonnegLowerBound_Icc_one hr1 hrk] at hlb
  let U : ℕ := r * k - r * (r + 1) / 2
  have hsub : H.setRestrictedSumset A ⊆ Finset.Icc (0 : ℤ) (U : ℤ) := by
    intro x hx
    obtain ⟨h, hh, hmem⟩ := Finset.mem_setRestrictedSumset.mp hx
    obtain ⟨B, hBA, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hmem
    have hhr : h ≤ r := (Finset.mem_Icc.mp hh).2
    have hlo_x : 0 ≤ ∑ b ∈ B, b := Finset.sum_nonneg fun b hb ↦ hAnonneg b (hBA hb)
    have hle_u : ∀ b ∈ B, b ≤ ((k - 1 : ℕ) : ℤ) := fun b hb ↦ by
      have := (Finset.mem_Icc.mp (hBA hb)).2
      omega
    have hhi := sum_le_top_cast_of_card_le hle_u (hBc ▸ hhr) hrk
    have hUeq : r * (k - 1) - r * (r - 1) / 2 = U := by
      dsimp [U]
      have hdiv1 : 2 ∣ r * (r - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      have hdiv2 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
      have hmul1 : r * (r - 1) ≤ 2 * (r * (k - 1)) := by
        calc r * (r - 1) ≤ r * (2 * (k - 1)) := Nat.mul_le_mul_left r (by omega)
          _ = 2 * (r * (k - 1)) := by ring
      have hmul2 : r * (r + 1) ≤ 2 * (r * k) := by
        calc r * (r + 1) ≤ r * (2 * k) := Nat.mul_le_mul_left r (by omega)
          _ = 2 * (r * k) := by ring
      have hrsub : r * (k - 1) + r = r * k := by zify [show 1 ≤ k by omega]; ring
      have hrel : r * (r + 1) = r * (r - 1) + 2 * r := by zify [hr1]; ring
      omega
    rw [hUeq] at hhi
    exact Finset.mem_Icc.mpr ⟨hlo_x, hhi⟩
  have hhi : (H.setRestrictedSumset A).card ≤ U + 1 := by
    calc (H.setRestrictedSumset A).card
        ≤ (Finset.Icc (0 : ℤ) (U : ℤ)).card := Finset.card_le_card hsub
      _ = U + 1 := by rw [Int.card_Icc]; omega
  have heq_U : (H.setRestrictedSumset A).card = U + 1 := le_antisymm hhi hlo
  have heq_lb : (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card := by
    rw [heq_U, hAc, restrictedNonnegLowerBound_Icc_one hr1 hrk]
  exact ⟨hAnonneg, h0, hAc, hH, hHpos, hHc, heq_lb, heq_U⟩

end RestrictedNonneg

/-! ### Interval `[0, r]` corollaries -/

section RestrictedInterval

/-- Lower bound for `[0, r] \hat{} A` when `A` consists of nonnegative integers and `0 ∉ A`. -/
theorem restricted_sumset_interval_not_mem_zero {A : Finset ℤ} (hAnonneg : ∀ a ∈ A, 0 ≤ a)
    (h0 : (0 : ℤ) ∉ A) {r : ℕ} (hrk : r ≤ A.card) :
    r * A.card - r * (r - 1) / 2 + 1 ≤ ((Finset.Icc 0 r).setRestrictedSumset A).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hIcc : Finset.Icc 0 0 = ({0} : Finset ℕ) := by decide
    rw [hIcc, Finset.setRestrictedSumset_zero_left]
    simp
  · rw [setRestrictedSumset_Icc_zero]
    have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ lt_of_le_of_ne (hAnonneg a ha) (fun h ↦ h0 (h ▸ ha))
    have hnot : (0 : ℤ) ∉ (Finset.Icc 1 r).setRestrictedSumset A := by
      intro hmem
      obtain ⟨h, hh, hx⟩ := Finset.mem_setRestrictedSumset.mp hmem
      obtain ⟨B, hBA, hBc, hBsum⟩ := Finset.mem_val_subsumSet_iff.mp hx
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hBpos : 0 < ∑ b ∈ B, b := Finset.sum_pos (fun b hb ↦ hApos b (hBA hb))
        (Finset.card_pos.mp (by omega))
      omega
    rw [Finset.card_insert_of_notMem hnot]
    have hH : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩⟩
    have hHle : (Finset.Icc 1 r).max' hH ≤ A.card :=
      Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrk
    have hlb := restricted_sumset_thm_lower_bound hApos hH hHle
    rw [restrictedLowerBound_Icc_one hrk] at hlb
    omega

/-- Optimality of `restricted_sumset_interval_not_mem_zero` via `A = [1, k]` and `H = [0, r]`. -/
theorem restricted_sumset_interval_not_mem_zero_optimal {k r : ℕ} (hk : 1 ≤ k) (hrk : r ≤ k) :
    let A := Finset.Icc (1 : ℤ) k
    let H := Finset.Icc 0 r
    (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∉ A ∧ A.card = k ∧
      (H.setRestrictedSumset A).card = r * k - r * (r - 1) / 2 + 1 := by
  intro A H
  have hAnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ by
    rw [Finset.mem_Icc] at ha; omega
  have h0 : (0 : ℤ) ∉ A := by
    simp only [A, Finset.mem_Icc]; omega
  have hAc : A.card = k := by
    dsimp [A]; rw [Int.card_Icc]; omega
  refine ⟨hAnonneg, h0, hAc, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hIcc : H = ({0} : Finset ℕ) := by decide
    rw [hIcc, Finset.setRestrictedSumset_zero_left]
    simp
  · have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha; omega
    have hnot : (0 : ℤ) ∉ (Finset.Icc 1 r).setRestrictedSumset A := by
      intro hmem
      obtain ⟨h, hh, hx⟩ := Finset.mem_setRestrictedSumset.mp hmem
      obtain ⟨B, hBA, hBc, hBsum⟩ := Finset.mem_val_subsumSet_iff.mp hx
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hBpos : 0 < ∑ b ∈ B, b := Finset.sum_pos (fun b hb ↦ hApos b (hBA hb))
        (Finset.card_pos.mp (by omega))
      omega
    have hopt := restricted_sumset_thm_optimal hr1 hrk
    dsimp [H]
    rw [setRestrictedSumset_Icc_zero, Finset.card_insert_of_notMem hnot, hopt.2.2.2.2.2.2]

/-- Lower bound for `[0, r] \hat{} A` when `A` consists of nonnegative integers with `0 ∈ A`. -/
theorem restricted_sumset_interval_mem_zero {A : Finset ℤ} (hAnonneg : ∀ a ∈ A, 0 ≤ a)
    (h0 : (0 : ℤ) ∈ A) {r : ℕ} (hrk : r ≤ A.card - 1) :
    r * A.card - r * (r + 1) / 2 + 1 ≤ ((Finset.Icc 0 r).setRestrictedSumset A).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hIcc : Finset.Icc 0 0 = ({0} : Finset ℕ) := by decide
    rw [hIcc, Finset.setRestrictedSumset_zero_left]
    simp
  · have h0mem : (0 : ℤ) ∈ (Finset.Icc 1 r).setRestrictedSumset A := by
      refine Finset.mem_setRestrictedSumset.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩, ?_⟩
      exact Finset.mem_val_subsumSet_iff.mpr
        ⟨{0}, Finset.singleton_subset_iff.mpr h0, by simp, by simp⟩
    rw [setRestrictedSumset_Icc_zero, Finset.insert_eq_of_mem h0mem]
    have hH : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩⟩
    have hHpos : ∀ h ∈ Finset.Icc 1 r, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
    have hHle : (Finset.Icc 1 r).max' hH ≤ A.card - 1 :=
      Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrk
    have hlb := restricted_sumset_nonneg_cor hAnonneg h0 hH hHpos hHle
    rwa [restrictedNonnegLowerBound_Icc_one hr1 hrk] at hlb

/-- Optimality of `restricted_sumset_interval_mem_zero` via `A = [0, k - 1]` and `H = [0, r]`. -/
theorem restricted_sumset_interval_mem_zero_optimal {k r : ℕ} (hk : 1 ≤ k) (hrk : r ≤ k - 1) :
    let A := Finset.Icc (0 : ℤ) ((k : ℤ) - 1)
    let H := Finset.Icc 0 r
    (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧ A.card = k ∧
      (H.setRestrictedSumset A).card = r * k - r * (r + 1) / 2 + 1 := by
  intro A H
  have hAnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ (Finset.mem_Icc.mp ha).1
  have h0 : (0 : ℤ) ∈ A := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hAc : A.card = k := by
    dsimp [A]; rw [Int.card_Icc]; omega
  refine ⟨hAnonneg, h0, hAc, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hIcc : H = ({0} : Finset ℕ) := by decide
    rw [hIcc, Finset.setRestrictedSumset_zero_left]
    simp
  · have h0mem : (0 : ℤ) ∈ (Finset.Icc 1 r).setRestrictedSumset A := by
      refine Finset.mem_setRestrictedSumset.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩, ?_⟩
      exact Finset.mem_val_subsumSet_iff.mpr
        ⟨{0}, Finset.singleton_subset_iff.mpr h0, by simp, by simp⟩
    have hopt := restricted_sumset_nonneg_cor_optimal hr1 hrk
    dsimp [H]
    rw [setRestrictedSumset_Icc_zero, Finset.insert_eq_of_mem h0mem, hopt.2.2.2.2.2.2.2]

end RestrictedInterval

/-! ### Negative and nonpositive counterparts -/

section RestrictedNegNonpos

/-- Direct lower bound for `H \hat{} A` when `A` consists of negative integers and `H : Finset ℕ`
is nonempty with `max H ≤ |A|`. -/
theorem restricted_sumset_neg_lower_bound {A : Finset ℤ} (hAneg : ∀ a ∈ A, a < 0)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card) :
    restrictedLowerBound H A.card ≤ (H.setRestrictedSumset A).card := by
  have hBpos : ∀ b ∈ A.image (-·), 0 < b := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact neg_pos.mpr (hAneg a ha)
  have hBcard : (A.image (-·)).card = A.card := Finset.card_image_of_injective A neg_injective
  have hlb := restricted_sumset_thm_lower_bound hBpos hH (by rwa [hBcard])
  rwa [hBcard, card_setRestrictedSumset_neg] at hlb

/-- Direct lower bound for `H \hat{} A` when `A` consists of nonpositive integers with `0 ∈ A`. -/
theorem restricted_sumset_nonpos_zero_mem_lower_bound {A : Finset ℤ} (hAnonpos : ∀ a ∈ A, a ≤ 0)
    (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ} (hH : H.Nonempty) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' hH ≤ A.card - 1) :
    restrictedNonnegLowerBound H A.card ≤ (H.setRestrictedSumset A).card := by
  have hBnn : ∀ b ∈ A.image (-·), 0 ≤ b := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact neg_nonneg.mpr (hAnonpos a ha)
  have h0B : (0 : ℤ) ∈ A.image (-·) := Finset.mem_image.mpr ⟨0, h0, neg_zero⟩
  have hBcard : (A.image (-·)).card = A.card := Finset.card_image_of_injective A neg_injective
  have hlb := restricted_sumset_nonneg_cor hBnn h0B hH hHpos (by rwa [hBcard])
  rwa [hBcard, card_setRestrictedSumset_neg] at hlb

end RestrictedNegNonpos

end Papers.arxiv_2106_04091
