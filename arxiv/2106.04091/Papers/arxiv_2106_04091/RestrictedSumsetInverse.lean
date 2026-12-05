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
public import Papers.arxiv_2106_04091.RestrictedSumsetDirect

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse Restricted-Sumset Theorems and Counterexample for `arXiv:2106.04091`

Formalizes the inverse restricted-sumset results of Section `\label{sec3}` and the negative /
nonpositive reductions of Section `\label{sec1}` (`main.tex:119-124`, `275-351`):

1. **Counterexample to unguarded `\label{restricted-sumset-inverse-thm}` (`main.tex:277-281`)**:
   `restricted_sumset_inverse_counterexample` exhibits `A = {1, 2, 3, 4, 5, 15}` and
   `H = {1, 5}` (`H = {1, |A| - 1}`), showing why `H ≠ {1, |A| - 1}` is necessary.
2. **Repaired inverse theorem (`\label{restricted-sumset-inverse-thm}`)**:
   `restricted_sumset_inverse_thm` excludes `H = {1, |A| - 1}` and proves `H = h₁ + [0, r - 1]`
   and `A = min(A) * [1, k]` faithfully following the three-case progression proof and the gap
   argument via `lt_maxTopSum_val_subsumSet_le`.
3. **Nonnegative `0 ∈ A` inverse corollary (`\label{restricted-sumset-inverse-cor}`)**:
   `restricted_sumset_nonneg_pair_edge_lb` rules out `H = {1, k - 2}` when `0 ∈ A` and `k ≥ 7`,
   making `restricted_sumset_inverse_cor` hold unconditionally without excluding `{1, k - 2}`.
4. **Interval `[0, r]` inverse corollaries (`main.tex:347-351`)**:
   `restricted_sumset_interval_inverse_not_mem_zero` and
   `restricted_sumset_interval_inverse_mem_zero`.
5. **Negative/nonpositive counterparts and nontrivial witnesses**:
   `restricted_sumset_neg_inverse_thm`, `restricted_sumset_nonpos_inverse_cor`,
   `exists_restricted_sumset_inverse_nontrivial_witness`, and
   `exists_restricted_sumset_inverse_cor_nontrivial_witness`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2106_04091

/-! ### Helper lemmas for restricted-sumset partitions and extremal sums -/

section Helpers

private lemma val_subsumSet_one (A : Finset ℤ) : A.val.subsumSet 1 = A := by
  ext x
  simp only [Finset.mem_val_subsumSet_iff, Finset.card_eq_one]
  exact ⟨fun ⟨B, hBA, ⟨a, ha⟩, hs⟩ ↦ by subst ha hs; simpa using hBA (Finset.mem_singleton_self a),
    fun hx ↦ ⟨{x}, Finset.singleton_subset_iff.mpr hx, ⟨x, rfl⟩, Finset.sum_singleton _ _⟩⟩

private lemma minBotSum_one (A : Finset ℤ) : minBotSum A 1 = seqInt A 1 := by
  rw [minBotSum_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]

private lemma maxTopSum_one (A : Finset ℤ) (hA : 1 ≤ A.card) :
    maxTopSum A 1 = seqInt A A.card := by
  rw [maxTopSum_def]
  have h1 : Finset.Icc (A.card - 1 + 1) A.card = {A.card} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_singleton]

private lemma maxTopSum_eq_seqInt_add_pred (A : Finset ℤ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmA : m ≤ A.card) :
    maxTopSum A m = seqInt A (A.card - m + 1) + maxTopSum A (m - 1) := by
  rw [maxTopSum_def, maxTopSum_def]
  have hIcc : Finset.Icc (A.card - m + 1) A.card =
      insert (A.card - m + 1) (Finset.Icc (A.card - (m - 1) + 1) A.card) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : A.card - m + 1 ∉ Finset.Icc (A.card - (m - 1) + 1) A.card := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]

private lemma minBotSum_add_seqInt_mem {A : Finset ℤ} {m j : ℕ} (hm : m < j) (hj : j ≤ A.card) :
    minBotSum A m + seqInt A j ∈ A.val.subsumSet (m + 1) := by
  rw [Finset.mem_val_subsumSet_iff]
  let I : Finset ℕ := insert j (Finset.Icc 1 m)
  have hinj : Set.InjOn (seqInt A) (I : Set ℕ) :=
    (seqInt_injective_on_Icc A).mono (Finset.coe_subset.mpr fun u hu ↦ by
      simp only [I, Finset.mem_insert, Finset.mem_Icc] at hu ⊢
      rcases hu with rfl | ⟨hu1, hu2⟩ <;> omega)
  have hnot : j ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  refine ⟨I.image (seqInt A), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    simp only [I, Finset.mem_insert, Finset.mem_Icc] at hu
    rcases hu with rfl | ⟨hu1, hu2⟩
    · exact seqInt_mem (by omega) hj
    · exact seqInt_mem hu1 (by omega)
  · rw [Finset.card_image_of_injOn hinj]; dsimp [I]
    rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]; omega
  · rw [Finset.sum_image (fun u hu v hv huv ↦ hinj hu hv huv)]; dsimp [I]
    rw [Finset.sum_insert hnot, minBotSum_def]; ring

private lemma pair_seqInt_mem_subsumSet {A : Finset ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ A.card) : seqInt A i + seqInt A j ∈ A.val.subsumSet 2 := by
  rw [Finset.mem_val_subsumSet_iff]
  have hne : seqInt A i ≠ seqInt A j := (seqInt_strictMono hi hij hj).ne
  refine ⟨{seqInt A i, seqInt A j}, ?_, Finset.card_pair hne, Finset.sum_pair hne⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact seqInt_mem hi (by omega)
  · exact seqInt_mem (by omega) hj

private lemma lt_maxTopSum_val_subsumSet_le {A : Finset ℤ} {m : ℕ} (hm1 : 1 ≤ m)
    (hmA : m < A.card) {x : ℤ} (hx : x ∈ A.val.subsumSet m) (hxlt : x < maxTopSum A m) :
    x ≤ seqInt A (A.card - m) + maxTopSum A (m - 1) := by
  obtain ⟨B, hBA, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hx
  let T : Finset ℤ := (Finset.Icc (A.card - m + 1) A.card).image (seqInt A)
  have hinjT : Set.InjOn (seqInt A) (Finset.Icc (A.card - m + 1) A.card : Set ℕ) :=
    (seqInt_injective_on_Icc A).mono
      (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_left (by omega)))
  have hTc : T.card = m := by
    dsimp [T]; rw [Finset.card_image_of_injOn hinjT, Nat.card_Icc]; omega
  have hTsum : ∑ t ∈ T, t = maxTopSum A m := by
    dsimp [T]; rw [Finset.sum_image (fun u hu v hv huv ↦ hinjT hu hv huv), maxTopSum_def]
  have hnot_sub : ¬ B ⊆ T := fun hsub ↦ by
    rw [Finset.eq_of_subset_of_card_le hsub (by omega), hTsum] at hxlt
    exact hxlt.false
  obtain ⟨b₀, hb₀B, hb₀T⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j₀, hj₀, rfl⟩ := mem_iff_exists_seqInt.mp (hBA hb₀B)
  rw [Finset.mem_Icc] at hj₀
  have hj₀_le : j₀ ≤ A.card - m := by
    by_contra hgt
    exact hb₀T (Finset.mem_image.mpr ⟨j₀, Finset.mem_Icc.mpr ⟨by omega, hj₀.2⟩, rfl⟩)
  have hb₀_le : seqInt A j₀ ≤ seqInt A (A.card - m) :=
    seqInt_mono hj₀.1 hj₀_le (Nat.sub_le _ _)
  have hsub_mem : ∑ b ∈ B.erase (seqInt A j₀), b ∈ A.val.subsumSet (m - 1) :=
    Finset.mem_val_subsumSet_iff.mpr ⟨B.erase (seqInt A j₀), (Finset.erase_subset _ _).trans hBA,
      by rw [Finset.card_erase_of_mem hb₀B, hBc], rfl⟩
  have hrest_le : ∑ b ∈ B.erase (seqInt A j₀), b ≤ maxTopSum A (m - 1) := by
    rw [maxTopSum_eq_max'_val_subsumSet (by omega)]
    exact Finset.le_max' _ _ hsub_mem
  linarith [Finset.add_sum_erase B (fun b ↦ b) hb₀B]

private lemma mem_restrPart_of_between {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) (hHle : H.max' hH ≤ A.card)
    (hU_eq : H.setRestrictedSumset A = (Finset.Icc 1 H.card).biUnion (restrPart H A))
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ H.card) {z : ℤ} (hz : z ∈ H.setRestrictedSumset A)
    (hlo : (higt : 1 < i) →
      (restrPart H A (i - 1)).max' (restrPart_nonempty hH hHle (by omega) (by omega)) < z)
    (hhi : (hilt : i < H.card) →
      z < (restrPart H A (i + 1)).min' (restrPart_nonempty hH hHle (by omega) (by omega))) :
    z ∈ restrPart H A i := by
  rw [hU_eq] at hz
  obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz
  rw [Finset.mem_Icc] at hj
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hlow := hlo (by omega)
    have hz_le : z ≤ (restrPart H A (i - 1)).max'
        (restrPart_nonempty hH hHle (by omega) (by omega)) := by
      rcases eq_or_lt_of_le (show j ≤ i - 1 by omega) with rfl | hjlt
      · exact Finset.le_max' _ z hzj
      · have hsep := max'_restrPart_lt_min'_restrPart_of_lt hApos hH hHle hj.1 hjlt (by omega)
        have h1 := Finset.le_max' _ z hzj
        have h2 := Finset.min'_le_max' (restrPart H A (i - 1))
          (restrPart_nonempty hH hHle (by omega) (by omega))
        omega
    omega
  · exact hzj
  · have hhigh := hhi (by omega)
    have hle_z : (restrPart H A (i + 1)).min'
        (restrPart_nonempty hH hHle (by omega) (by omega)) ≤ z := by
      rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hijlt
      · exact Finset.min'_le _ z hzj
      · have hsep := max'_restrPart_lt_min'_restrPart_of_lt hApos hH hHle
          (by omega : 1 ≤ i + 1) hijlt hj.2
        have h1 := Finset.min'_le_max' (restrPart H A (i + 1))
          (restrPart_nonempty hH hHle (by omega) (by omega))
        have h2 := Finset.min'_le _ z hzj
        omega
    omega

end Helpers

/-! ### Counterexample to unguarded `\label{restricted-sumset-inverse-thm}` -/

section Counterexample

private lemma seqNat_pair {a b : ℕ} (hab : a < b) :
    seqNat ({a, b} : Finset ℕ) 1 = a ∧ seqNat ({a, b} : Finset ℕ) 2 = b := by
  have hne : ({a, b} : Finset ℕ).Nonempty := ⟨a, by simp⟩
  have hmin : ({a, b} : Finset ℕ).min' hne = a := le_antisymm
    (Finset.min'_le _ _ (by simp))
    (Finset.le_min' _ _ _ fun x hx ↦ by simp at hx; omega)
  have hmax : ({a, b} : Finset ℕ).max' hne = b := le_antisymm
    (Finset.max'_le _ _ _ fun x hx ↦ by simp at hx; omega)
    (Finset.le_max' _ _ (by simp))
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  have h1 := seqNat_one_eq_min' hne
  have h2 := seqNat_card_eq_max' hne
  rw [hmin] at h1
  rw [hcard, hmax] at h2
  exact ⟨h1, h2⟩

/-- Counterexample showing that `H ≠ {1, |A| - 1}` is necessary in
`restricted_sumset_inverse_thm`: `A = {1, 2, 3, 4, 5, 15}` and `H = {1, 5}` satisfy
`|H \hat{} A| = 11 = restrictedLowerBound H |A|`, yet neither `H` nor `A` is an arithmetic
progression. -/
theorem restricted_sumset_inverse_counterexample :
    ∃ (A : Finset ℤ) (H : Finset ℕ) (hA : A.Nonempty) (hH : H.Nonempty),
      6 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ 2 ≤ H.card ∧ (∀ h ∈ H, 0 < h) ∧
        H.max' hH ≤ A.card - 1 ∧
        (H.setRestrictedSumset A).card = restrictedLowerBound H A.card ∧
        H ≠ (Finset.Icc 0 (H.card - 1)).image (H.min' hH + ·) ∧
        ¬ A.IsArithProgression ∧
        A ≠ (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.min' hA * ·) := by
  let A : Finset ℤ := {1, 2, 3, 4, 5, 15}
  let H : Finset ℕ := {1, 5}
  have hA : A.Nonempty := ⟨1, by simp [A]⟩
  have hH : H.Nonempty := ⟨1, by simp [H]⟩
  have hAc : A.card = 6 := by decide
  have hHc : H.card = 2 := by decide
  have hApos : ∀ a ∈ A, 0 < a := by decide
  have hHpos : ∀ h ∈ H, 0 < h := by decide
  have hHmax : H.max' hH = 5 := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ by simp [H] at hh; omega)
    (Finset.le_max' _ _ (by simp [H]))
  have hHmin : H.min' hH = 1 := le_antisymm
    (Finset.min'_le _ _ (by simp [H]))
    (Finset.le_min' _ _ _ fun h hh ↦ by simp [H] at hh; omega)
  have hAmin : A.min' hA = 1 := le_antisymm
    (Finset.min'_le _ _ (by simp [A]))
    (Finset.le_min' _ _ _ fun a ha ↦ by simp [A] at ha; omega)
  have hsub5 : A.val.subsumSet 5 = A.image (30 - ·) := by
    have h5 : (5 : ℕ) = A.card - 1 := by rw [hAc]
    have hsumA : ∑ a ∈ A, a = 30 := by decide
    rw [h5, Finset.val_subsumSet_compl (by omega : 1 ≤ A.card), val_subsumSet_one, hsumA]
  have hHA_card : (H.setRestrictedSumset A).card = 11 := by
    rw [show H = insert 1 {5} from rfl, Finset.setRestrictedSumset_insert_left,
      Finset.setRestrictedSumset_singleton_left, val_subsumSet_one, hsub5]
    decide
  have hlb : restrictedLowerBound H A.card = 11 := by
    rw [restrictedLowerBound_def, hHc, hAc]
    obtain ⟨h1, h2⟩ := seqNat_pair (by decide : 1 < 5)
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.sum_Icc_succ_top (by decide : 1 ≤ 1)]
    have hIcc_empty : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc_empty, Finset.sum_empty, zero_add]
    change ((seqNat ({1, 5} : Finset ℕ) 1 - seqNat ({1, 5} : Finset ℕ) 0) *
        (6 - seqNat ({1, 5} : Finset ℕ) 1) +
      (seqNat ({1, 5} : Finset ℕ) 2 - seqNat ({1, 5} : Finset ℕ) 1) *
        (6 - seqNat ({1, 5} : Finset ℕ) 2)) + 2 = 11
    rw [seqNat_zero, h1, h2]
  have hHne_int : H ≠ (Finset.Icc 0 (H.card - 1)).image (H.min' hH + ·) := by
    intro h
    have hmem : 5 ∈ (Finset.Icc 0 (H.card - 1)).image (H.min' hH + ·) := by
      rw [← h]; simp [H]
    rw [hHc, hHmin, Finset.mem_image] at hmem
    obtain ⟨x, hx, _⟩ := hmem
    rw [Finset.mem_Icc] at hx
    omega
  have hnotAP : ¬ A.IsArithProgression := by
    intro hAP
    obtain ⟨d, hd0, hAeq⟩ := (Finset.isArithProgression_iff_eq_image_range_min' hA).mp hAP
    rw [hAc, hAmin] at hAeq
    have h2mem : (2 : ℤ) ∈ (Finset.range 6).image (fun k : ℕ ↦ (1 : ℤ) + k • d) := by
      rw [← hAeq]; simp [A]
    have h15mem : (15 : ℤ) ∈ (Finset.range 6).image (fun k : ℕ ↦ (1 : ℤ) + k • d) := by
      rw [← hAeq]; simp [A]
    obtain ⟨k₁, hk₁, hk₁eq⟩ := Finset.mem_image.mp h2mem
    obtain ⟨k₂, hk₂, hk₂eq⟩ := Finset.mem_image.mp h15mem
    rw [Finset.mem_range] at hk₁ hk₂
    simp only [nsmul_eq_mul] at hk₁eq hk₂eq
    have hk₁pos : 0 < k₁ := by
      rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
      · simp at hk₁eq
      · exact hpos
    have h1 : (1 : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk₁pos
    have h2 : (k₂ : ℤ) ≤ 5 := by omega
    have hd1 : d = 1 := by nlinarith
    rw [hd1] at hk₂eq; omega
  have hAne_int : A ≠ (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.min' hA * ·) := by
    intro h
    have hmem : (15 : ℤ) ∈ (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.min' hA * ·) := by
      rw [← h]; simp [A]
    rw [hAc, hAmin, Finset.mem_image] at hmem
    obtain ⟨x, hx, _⟩ := hmem
    rw [Finset.mem_Icc] at hx
    omega
  refine ⟨A, H, hA, hH, by omega, hApos, by omega, hHpos, by omega, ?_, hHne_int, hnotAP,
    hAne_int⟩
  rw [hHA_card, hlb]

end Counterexample

/-! ### Repaired inverse theorem for positive integer sets -/

section InversePositive

private lemma isArithProgression_of_restricted_card_eq {A : Finset ℤ} (hA6 : 6 ≤ A.card)
    (hApos : ∀ a ∈ A, 0 < a) {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' (Finset.card_pos.mp (by omega)) ≤ A.card - 1)
    (hHne : H ≠ {1, A.card - 1})
    (hU_eq : H.setRestrictedSumset A = (Finset.Icc 1 H.card).biUnion (restrPart H A))
    (hcard_each : ∀ i ∈ Finset.Icc 1 H.card,
      (restrPart H A i).card = (seqNat H i - seqNat H (i - 1)) * (A.card - seqNat H i) + 1) :
    A.IsArithProgression := by
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHle' : H.max' hH ≤ A.card := hHle.trans (by omega)
  set h₁ := seqNat H 1
  set h₂ := seqNat H 2
  have hh1_pos : 0 < h₁ := seqNat_pos_of_forall_pos hHpos (by decide) (by omega)
  have hh1_lt_h2 : h₁ < h₂ := seqNat_strictMono (by decide) (by decide) hH2
  have hh2_le : h₂ ≤ A.card - 1 := (seqNat_le_max' hH (by decide) hH2).trans hHle
  have hcard1 : (A.val.subsumSet h₁).card = h₁ * (A.card - h₁) + 1 := by
    have hc1 := hcard_each 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [restrPart_one, seqNat_zero, Nat.sub_zero] at hc1
    exact hc1
  by_cases hh1_ge2 : 2 ≤ h₁
  · exact theoremII_inverse (by omega) hh1_ge2 (by omega : h₁ ≤ A.card - 2) hcard1
  · have hh1_eq1 : h₁ = 1 := by omega
    have hh1_seq : seqNat H 1 = 1 := hh1_eq1
    by_cases hh2_ge3 : 3 ≤ h₂
    · have hh2_le_sub2 : h₂ ≤ A.card - 2 := by
        by_contra hgt
        have hh2_eq : h₂ = A.card - 1 := by omega
        have hHc2 : H.card = 2 := by
          by_contra hne2
          have hh3_gt : h₂ < seqNat H 3 := seqNat_strictMono (by decide) (by decide) (by omega)
          have hh3_le : seqNat H 3 ≤ A.card - 1 :=
            (seqNat_le_max' hH (by decide) (by omega)).trans hHle
          omega
        have hHeq : H = {1, A.card - 1} := by
          rw [eq_image_Icc_seqNat H, hHc2]
          ext x
          simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
            rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
            · exact Or.inl hh1_eq1
            · exact Or.inr hh2_eq
          · rintro (rfl | rfl)
            · exact ⟨1, ⟨le_rfl, by omega⟩, hh1_eq1⟩
            · exact ⟨2, ⟨by omega, le_rfl⟩, hh2_eq⟩
        exact hHne hHeq
      let A₂ : Finset ℤ := tailPrefix A 1
      have hA₂c : A₂.card = A.card - 1 := card_tailPrefix A 1
      have hcard2_raw := hcard_each 2 (Finset.mem_Icc.mpr ⟨by omega, hH2⟩)
      rw [card_restrPart_of_two_le H A le_rfl] at hcard2_raw
      simp only [Nat.reduceSub] at hcard2_raw
      rw [hh1_seq] at hcard2_raw
      have hcard2 : (A₂.val.subsumSet (h₂ - 1)).card =
          (h₂ - 1) * (A₂.card - (h₂ - 1)) + 1 := by
        rw [hA₂c, show A.card - 1 - (h₂ - 1) = A.card - h₂ by omega]
        exact hcard2_raw
      have hAP2 : A₂.IsArithProgression :=
        theoremII_inverse (by omega) (by omega : 2 ≤ h₂ - 1) (by omega : h₂ - 1 ≤ A₂.card - 2)
          hcard2
      obtain ⟨d, hdpos, hgap2⟩ := (isArithProgression_iff_forall_seqInt_gap_eq (by omega)).mp hAP2
      have hgap_prefix : ∀ i ∈ Finset.Icc 1 (A.card - 2),
          seqInt A (i + 1) - seqInt A i = d := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        have hpt := hgap2 i (Finset.mem_Icc.mpr ⟨hi.1, by rw [hA₂c]; omega⟩)
        rwa [seqInt_tailPrefix A 1 hi.1 (by omega), seqInt_tailPrefix A 1 (by omega) (by omega)]
          at hpt
      let x₁ : ℤ := minBotSum A (h₂ - 1) + seqInt A (A.card - 2)
      let x₂ : ℤ := minBotSum A (h₂ - 1) + seqInt A (A.card - 1)
      have hx₁_mem : x₁ ∈ H.setRestrictedSumset A := by
        refine Finset.mem_setRestrictedSumset.mpr ⟨h₂, seqNat_mem (by decide) hH2, ?_⟩
        simpa [show (h₂ - 1) + 1 = h₂ by omega] using
          minBotSum_add_seqInt_mem (A := A) (m := h₂ - 1) (j := A.card - 2) (by omega) (by omega)
      have hx₂_mem : x₂ ∈ H.setRestrictedSumset A := by
        refine Finset.mem_setRestrictedSumset.mpr ⟨h₂, seqNat_mem (by decide) hH2, ?_⟩
        simpa [show (h₂ - 1) + 1 = h₂ by omega] using
          minBotSum_add_seqInt_mem (A := A) (m := h₂ - 1) (j := A.card - 1) (by omega) (by omega)
      have hbot_pos : 0 < minBotSum A (h₂ - 1) := minBotSum_pos hApos (by omega) (by omega)
      have ha_lt1 : seqInt A (A.card - 2) < seqInt A (A.card - 1) :=
        seqInt_strictMono (by omega) (by omega) (by omega)
      have ha_lt2 : seqInt A (A.card - 1) < seqInt A A.card :=
        seqInt_strictMono (by omega) (by omega) le_rfl
      have hminS2 : (restrPart H A 2).min' (restrPart_nonempty hH hHle' (by decide) hH2) =
          minBotSum A (h₂ - 1) + seqInt A A.card := by
        rw [min'_restrPart hH hHle' (by decide) hH2]
        simp only [Nat.reduceSub]
        rw [hh1_seq, maxTopSum_one A (by omega)]
      have hx₁_lt_x₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
      have hx₂_lt_min : x₂ < (restrPart H A 2).min'
          (restrPart_nonempty hH hHle' (by decide) hH2) := by
        rw [hminS2]; dsimp [x₂]; linarith
      have hx₁_lt_min : x₁ < (restrPart H A 2).min'
          (restrPart_nonempty hH hHle' (by decide) hH2) := hx₁_lt_x₂.trans hx₂_lt_min
      have hx₁_S1 : x₁ ∈ A := by
        have hmem := mem_restrPart_of_between hApos hH hHle' hU_eq le_rfl (by omega) hx₁_mem
          (fun h ↦ absurd h (by decide)) (fun _ ↦ hx₁_lt_min)
        rwa [restrPart_one, hh1_seq, val_subsumSet_one] at hmem
      have hx₂_S1 : x₂ ∈ A := by
        have hmem := mem_restrPart_of_between hApos hH hHle' hU_eq le_rfl (by omega) hx₂_mem
          (fun h ↦ absurd h (by decide)) (fun _ ↦ hx₂_lt_min)
        rwa [restrPart_one, hh1_seq, val_subsumSet_one] at hmem
      obtain ⟨j₁, hj₁, hj₁eq⟩ := mem_iff_exists_seqInt.mp hx₁_S1
      obtain ⟨j₂, hj₂, hj₂eq⟩ := mem_iff_exists_seqInt.mp hx₂_S1
      rw [Finset.mem_Icc] at hj₁ hj₂
      have hj₁_gt : A.card - 2 < j₁ := by
        rw [← seqInt_lt_iff_lt (by omega) (by omega) hj₁.1 hj₁.2, hj₁eq]
        dsimp [x₁]; linarith
      have hj₁_lt_j₂ : j₁ < j₂ := by
        rw [← seqInt_lt_iff_lt hj₁.1 hj₁.2 hj₂.1 hj₂.2, hj₁eq, hj₂eq]
        exact hx₁_lt_x₂
      have hj₁_eq : j₁ = A.card - 1 := by omega
      have hj₂_eq : j₂ = A.card := by omega
      subst hj₁_eq; subst hj₂_eq
      have hlast : seqInt A A.card - seqInt A (A.card - 1) = d := by
        have hmid := hgap_prefix (A.card - 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        rw [show A.card - 2 + 1 = A.card - 1 by omega] at hmid
        dsimp [x₁, x₂] at hj₁eq hj₂eq
        linarith
      refine (isArithProgression_iff_forall_seqInt_gap_eq (by omega)).mpr ⟨d, hdpos, fun i hi ↦ ?_⟩
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.2 with rfl | hilt
      · rw [show A.card - 1 + 1 = A.card by omega]; exact hlast
      · exact hgap_prefix i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    · have hh2_eq2 : h₂ = 2 := by omega
      have hh2_seq : seqNat H 2 = 2 := hh2_eq2
      let f : ℕ → ℤ := fun i ↦ if i ≤ 2 then seqInt A i else seqInt A 1 + seqInt A (i - 1)
      have ha1_pos : 0 < seqInt A 1 := seqInt_pos_of_forall_pos hApos (by decide) (by omega)
      have hminS2 : (restrPart H A 2).min' (restrPart_nonempty hH hHle' (by decide) hH2) =
          seqInt A 1 + seqInt A A.card := by
        rw [min'_restrPart hH hHle' (by decide) hH2]
        simp only [Nat.reduceSub]
        rw [hh1_seq, hh2_seq]
        simp only [Nat.reduceSub]
        rw [minBotSum_one, maxTopSum_one A (by omega)]
      have hf_mem : ∀ i ∈ Finset.Icc 1 A.card, f i ∈ A := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        by_cases hi2 : i ≤ 2
        · dsimp [f]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi2).elim]
          exact seqInt_mem hi.1 hi.2
        · have hi3 : 3 ≤ i := by omega
          dsimp [f]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
          have hmem2 : seqInt A 1 + seqInt A (i - 1) ∈ H.setRestrictedSumset A :=
            Finset.mem_setRestrictedSumset.mpr ⟨2, hh2_seq ▸ seqNat_mem (by decide) hH2,
              pair_seqInt_mem_subsumSet (by decide) (by omega) (by omega)⟩
          have hlt : seqInt A 1 + seqInt A (i - 1) <
              (restrPart H A 2).min' (restrPart_nonempty hH hHle' (by decide) hH2) := by
            rw [hminS2]
            have := seqInt_strictMono (by omega : 0 < i - 1) (by omega : i - 1 < A.card) le_rfl
            linarith
          have hS1 := mem_restrPart_of_between hApos hH hHle' hU_eq le_rfl (by omega) hmem2
            (fun h ↦ absurd h (by decide)) (fun _ ↦ hlt)
          rwa [restrPart_one, hh1_seq, val_subsumSet_one] at hS1
      have hf_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ A.card → f i < f j := by
        intro i j hi1 hij hj
        by_cases hi2 : i ≤ 2 <;> by_cases hj2 : j ≤ 2
        · dsimp [f]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi2).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hj2).elim]
          exact seqInt_strictMono hi1 hij hj
        · dsimp [f]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi2).elim,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
          have hle : seqInt A i ≤ seqInt A (j - 1) := seqInt_mono hi1 (by omega) (by omega)
          linarith
        · omega
        · dsimp [f]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
          have hlt := seqInt_strictMono (by omega : 0 < i - 1) (by omega)
            (by omega : j - 1 ≤ A.card)
          linarith
      have hseq := seqInt_unique_increasing rfl hf_mem hf_mono
      have hgap_tail : ∀ i ∈ Finset.Icc 3 A.card, seqInt A i - seqInt A (i - 1) = seqInt A 1 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hpt := (hseq i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)).symm
        dsimp [f] at hpt
        rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hpt
        linarith
      let z : ℤ := seqInt A 2 + seqInt A (A.card - 1)
      have hz_mem : z ∈ H.setRestrictedSumset A :=
        Finset.mem_setRestrictedSumset.mpr ⟨2, hh2_seq ▸ seqNat_mem (by decide) hH2,
          pair_seqInt_mem_subsumSet (by decide) (by omega) (by omega)⟩
      have hz_lo : (restrPart H A 1).max' (restrPart_nonempty hH hHle' le_rfl (by omega)) < z := by
        rw [max'_restrPart hH hHle' le_rfl (by omega), hh1_seq, maxTopSum_one A (by omega)]
        have hk_gap := hgap_tail A.card (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have ha1_lt_a2 : seqInt A 1 < seqInt A 2 :=
          seqInt_strictMono (by decide) (by decide) (by omega)
        dsimp [z]; linarith
      have hz_lt_maxS2 : z < (restrPart H A 2).max'
          (restrPart_nonempty hH hHle' (by decide) hH2) := by
        rw [max'_restrPart hH hHle' (by decide) hH2, hh2_seq,
          maxTopSum_eq_seqInt_add_pred A (by decide) (by omega)]
        simp only [Nat.reduceSub]
        rw [maxTopSum_one A (by omega), show A.card - 2 + 1 = A.card - 1 by omega]
        have ha2_lt : seqInt A 2 < seqInt A A.card :=
          seqInt_strictMono (by decide) (by omega) le_rfl
        dsimp [z]; linarith
      have hz_hi : ∀ (h3 : 2 < H.card),
          z < (restrPart H A 3).min' (restrPart_nonempty hH hHle' (by decide) (by omega)) :=
        fun h3 ↦ hz_lt_maxS2.trans
          (max'_restrPart_lt_min'_restrPart_succ hApos hH hHle' (by decide : 1 ≤ 2) h3)
      have hz_S2 := mem_restrPart_of_between hApos hH hHle' hU_eq (by decide) hH2 hz_mem
        (fun _ ↦ hz_lo) hz_hi
      rw [restrPart_of_two_le H A le_rfl] at hz_S2
      simp only [Nat.reduceSub] at hz_S2
      rw [hh1_seq, hh2_seq] at hz_S2
      simp only [Nat.reduceSub] at hz_S2
      rw [val_subsumSet_one, maxTopSum_one A (by omega), Finset.mem_image] at hz_S2
      obtain ⟨y, hy, hyeq⟩ := hz_S2
      obtain ⟨j, hj, rfl⟩ := mem_tailPrefix.mp hy
      rw [Finset.mem_Icc] at hj
      have hj_lt2 : seqInt A j < seqInt A 2 := by
        dsimp [z] at hyeq
        have hlt_akm1 : seqInt A (A.card - 1) < seqInt A A.card :=
          seqInt_strictMono (by omega) (by omega) le_rfl
        linarith
      have hj_eq1 : j = 1 := by
        have := (seqInt_lt_iff_lt hj.1 (by omega) (by decide) (by omega)).mp hj_lt2
        omega
      subst hj_eq1
      have hgap1 : seqInt A 2 - seqInt A 1 = seqInt A 1 := by
        have hk_gap := hgap_tail A.card (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        dsimp [z] at hyeq
        linarith
      refine (isArithProgression_iff_forall_seqInt_gap_eq (by omega)).mpr
        ⟨seqInt A 1, ha1_pos, fun i hi ↦ ?_⟩
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hgt
      · exact hgap1
      · exact hgap_tail (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Repaired inverse theorem for `H \hat{} A`: if `A` is a set of `k ≥ 6` positive integers,
`H` is a set of `r ≥ 2` positive integers with `max(H) ≤ k - 1`, `H ≠ {1, k - 1}`, and
`|H \hat{} A| = restrictedLowerBound H k`, then `H = min(H) + [0, r - 1]` and
`A = min(A) * [1, k]`. -/
theorem restricted_sumset_inverse_thm {A : Finset ℤ} (hA6 : 6 ≤ A.card) (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' (Finset.card_pos.mp (by omega)) ≤ A.card - 1)
    (hHne : H ≠ {1, A.card - 1})
    (heq : (H.setRestrictedSumset A).card = restrictedLowerBound H A.card) :
    H = (Finset.Icc 0 (H.card - 1)).image (H.min' (Finset.card_pos.mp (by omega)) + ·) ∧
      A = (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.min' (Finset.card_pos.mp (by omega)) * ·) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHle' : H.max' hH ≤ A.card := hHle.trans (by omega)
  obtain ⟨hU_eq, hcard_each⟩ :=
    setRestrictedSumset_eq_biUnion_restrPart_of_card_eq hApos hH hHle' heq
  have hAP_A : A.IsArithProgression :=
    isArithProgression_of_restricted_card_eq hA6 hApos hH2 hHpos hHle hHne hU_eq hcard_each
  obtain ⟨D, _, hAgap⟩ := (isArithProgression_iff_forall_seqInt_gap_eq (by omega)).mp hAP_A
  have hgap_H_rel : ∀ i ∈ Finset.Icc 1 (H.card - 1),
      D = minBotSum A (seqNat H (i + 1) - seqNat H i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    set hi_v := seqNat H i
    set hip1_v := seqNat H (i + 1)
    have hhi_pos : 1 ≤ hi_v := seqNat_pos_of_forall_pos hHpos hi.1 (by omega)
    have hhi_lt : hi_v < hip1_v := seqNat_strictMono hi.1 (by omega) (by omega)
    have hhip1_le : hip1_v ≤ A.card - 1 := (seqNat_le_max' hH (by omega) (by omega)).trans hHle
    set x : ℤ := minBotSum A (hip1_v - hi_v) + seqInt A (A.card - hi_v) +
      maxTopSum A (hi_v - 1)
    have hx_mem : x ∈ H.setRestrictedSumset A := by
      refine Finset.mem_setRestrictedSumset.mpr
        ⟨hip1_v, seqNat_mem (by omega) (by omega), ?_⟩
      rw [Finset.mem_val_subsumSet_iff]
      let J₁ : Finset ℕ := Finset.Icc 1 (hip1_v - hi_v)
      let J₂ : Finset ℕ := insert (A.card - hi_v) (Finset.Icc (A.card - hi_v + 2) A.card)
      let J : Finset ℕ := J₁ ∪ J₂
      have hdisj12 : Disjoint J₁ J₂ := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [J₁, J₂, Finset.mem_Icc, Finset.mem_insert] at hu1 hu2
        rcases hu2 with rfl | ⟨hu2a, _⟩ <;> omega
      have hnotJ2 : A.card - hi_v ∉ Finset.Icc (A.card - hi_v + 2) A.card := by
        simp only [Finset.mem_Icc]; omega
      have hJsub : J ⊆ Finset.Icc 1 A.card := by
        intro u hu
        simp only [J, J₁, J₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert] at hu
        rcases hu with ⟨hu1, hu2⟩ | rfl | ⟨hu1, hu2⟩ <;>
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (seqInt A) (J : Set ℕ) :=
        (seqInt_injective_on_Icc A).mono (Finset.coe_subset.mpr hJsub)
      refine ⟨J.image (seqInt A), ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        have hu' := Finset.mem_Icc.mp (hJsub hu)
        exact seqInt_mem hu'.1 hu'.2
      · rw [Finset.card_image_of_injOn hinj]; dsimp [J]
        rw [Finset.card_union_of_disjoint hdisj12]; dsimp [J₁, J₂]
        rw [Finset.card_insert_of_notMem hnotJ2, Nat.card_Icc, Nat.card_Icc]; omega
      · rw [Finset.sum_image (fun u hu v hv huv ↦ hinj hu hv huv)]; dsimp [J]
        rw [Finset.sum_union hdisj12]; dsimp [J₁, J₂]
        rw [Finset.sum_insert hnotJ2, ← minBotSum_def]
        have htop_eq : Finset.Icc (A.card - hi_v + 2) A.card =
            Finset.Icc (A.card - (hi_v - 1) + 1) A.card := by
          ext u; simp only [Finset.mem_Icc]; omega
        rw [htop_eq, ← maxTopSum_def]; ring
    have hbot_pos : 0 < minBotSum A (hip1_v - hi_v) := minBotSum_pos hApos (by omega) (by omega)
    have hx_gt_mid : seqInt A (A.card - hi_v) + maxTopSum A (hi_v - 1) < x := by
      dsimp [x]; linarith
    have hx_lo : (higt : 1 < i) →
        (restrPart H A (i - 1)).max' (restrPart_nonempty hH hHle' (by omega) (by omega)) < x := by
      intro _
      rw [max'_restrPart hH hHle' (by omega) (by omega)]
      have hmono_top : maxTopSum A (seqNat H (i - 1)) ≤ maxTopSum A (hi_v - 1) := by
        rw [maxTopSum_def, maxTopSum_def]
        have hlt_seq : seqNat H (i - 1) < hi_v :=
          seqNat_strictMono (by omega) (by omega) (by omega)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u hu _ ↦ ?_)
        · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
        · rw [Finset.mem_Icc] at hu
          exact (seqInt_pos_of_forall_pos hApos (by omega) hu.2).le
      have ha_pos := seqInt_pos_of_forall_pos hApos (by omega : 0 < A.card - hi_v) (by omega)
      linarith
    have hx_hi : (hilt : i < H.card) →
        x < (restrPart H A (i + 1)).min' (restrPart_nonempty hH hHle' (by omega) (by omega)) := by
      intro _
      rw [min'_restrPart hH hHle' (by omega) (by omega), Nat.add_sub_cancel,
        maxTopSum_eq_seqInt_add_pred A hhi_pos (by omega)]
      have hlt_seq : seqInt A (A.card - hi_v) < seqInt A (A.card - hi_v + 1) :=
        seqInt_strictMono (A := A) (by omega) (by omega) (by omega)
      dsimp [x, hi_v, hip1_v]; linarith
    have hx_Si := mem_restrPart_of_between hApos hH hHle' hU_eq hi.1 (by omega) hx_mem hx_lo hx_hi
    have hx_sub := restrPart_subset_val_subsumSet hH hHle' hi.1 (by omega) hx_Si
    have hx_le_max : x ≤ maxTopSum A hi_v := by
      rw [← max'_restrPart hH hHle' hi.1 (by omega)]
      exact Finset.le_max' _ x hx_Si
    have hx_eq_max : x = maxTopSum A hi_v := by
      by_contra hne
      have hlt_max : x < maxTopSum A hi_v := lt_of_le_of_ne hx_le_max hne
      have hle_mid := lt_maxTopSum_val_subsumSet_le hhi_pos (by omega : hi_v < A.card) hx_sub
        hlt_max
      exact hx_gt_mid.not_ge hle_mid
    rw [maxTopSum_eq_seqInt_add_pred A hhi_pos (by omega)] at hx_eq_max
    have hgap_pt := hAgap (A.card - hi_v) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    dsimp [x] at hx_eq_max
    linarith
  have hHgap : ∀ i ∈ Finset.Icc 1 (H.card - 1), seqNat H (i + 1) - seqNat H i = 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hD1 := hgap_H_rel i (Finset.mem_Icc.mpr hi)
    have hlt : seqNat H i < seqNat H (i + 1) :=
      seqNat_strictMono (H := H) hi.1 (by omega) (by omega)
    have hle : seqNat H (i + 1) ≤ A.card - 1 :=
      (seqNat_le_max' hH (by omega) (by omega)).trans hHle
    by_contra hne1
    have hge2 : 2 ≤ seqNat H (i + 1) - seqNat H i := by omega
    have hbot_ge : seqInt A 1 + seqInt A 2 ≤ minBotSum A (seqNat H (i + 1) - seqNat H i) := by
      rw [minBotSum_def]
      have hIcc2 : Finset.Icc 1 2 ⊆ Finset.Icc 1 (seqNat H (i + 1) - seqNat H i) :=
        Finset.Icc_subset_Icc_right hge2
      have hsum2 : seqInt A 1 + seqInt A 2 = ∑ j ∈ Finset.Icc 1 2, seqInt A j := by
        rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
          Finset.sum_Icc_succ_top (by decide : 1 ≤ 1)]
        have h0 : Finset.Icc 1 0 = ∅ := by decide
        rw [h0, Finset.sum_empty, zero_add]
      rw [hsum2]
      refine Finset.sum_le_sum_of_subset_of_nonneg hIcc2 fun j hj _ ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact (seqInt_pos_of_forall_pos hApos hj.1 (by omega)).le
    have hD_eq := hAgap 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have ha1_pos : 0 < seqInt A 1 := seqInt_pos_of_forall_pos hApos (i := 1) (by decide) (by omega)
    linarith
  have hD_eq_a1 : D = seqInt A 1 := by
    have h1 := hgap_H_rel 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hdiff1 := hHgap 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rwa [hdiff1, minBotSum_one] at h1
  refine ⟨eq_image_Icc_zero_add_of_gaps hH hHgap, ?_⟩
  refine eq_image_Icc_one_mul_of_gaps hA (seqInt A 1) ?_ rfl
  intro i hi
  rw [hAgap i hi, hD_eq_a1]

end InversePositive

/-! ### Nonnegative `0 ∈ A` inverse corollary and `{1, k - 2}` exclusion -/

section InverseNonneg

/-- Lower bound `|{1, |A| - 2} \hat{} A| ≥ 3 * |A| - 7` when `|A| ≥ 7`, `A ≥ 0`, and `0 ∈ A`,
strictly exceeding `restrictedNonnegLowerBound {1, |A| - 2} |A| = 2 * |A| - 2`. -/
lemma restricted_sumset_nonneg_pair_edge_lb {A : Finset ℤ} (hA7 : 7 ≤ A.card)
    (hAnonneg : ∀ a ∈ A, 0 ≤ a) (h0 : (0 : ℤ) ∈ A) :
    3 * A.card - 7 ≤ (({1, A.card - 2} : Finset ℕ).setRestrictedSumset A).card := by
  let A' : Finset ℤ := A.erase 0
  have hA'c : A'.card = A.card - 1 := Finset.card_erase_of_mem h0
  have hA'pos : ∀ a ∈ A', 0 < a := fun a ha ↦ by
    have hm := Finset.mem_erase.mp ha
    have hnn := hAnonneg a hm.2
    omega
  let P : Finset ℤ := tailPrefix A' 1
  have hPc : P.card = A.card - 2 := by dsimp [P]; rw [card_tailPrefix, hA'c]; omega
  let akm1 : ℤ := seqInt A' (A.card - 1)
  let R : Finset ℤ := (P.val.subsumSet (A.card - 4)).image (· + akm1)
  have hRsub : R ⊆ ({1, A.card - 2} : Finset ℕ).setRestrictedSumset A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B, hBP, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hy
    refine Finset.mem_setRestrictedSumset.mpr ⟨A.card - 2, by simp, ?_⟩
    rw [Finset.mem_val_subsumSet_iff]
    have h0_not_B : (0 : ℤ) ∉ B := fun hmem ↦ by
      have := hA'pos 0 (tailPrefix_subset A' 1 (hBP hmem)); omega
    have hak_not_B : akm1 ∉ B := fun hmem ↦ by
      obtain ⟨j, hj, hjeq⟩ := mem_tailPrefix.mp (hBP hmem)
      rw [Finset.mem_Icc] at hj
      exact (seqInt_strictMono hj.1 (by omega) (by omega)).ne hjeq
    have h0_ne_ak : (0 : ℤ) ≠ akm1 :=
      (seqInt_pos_of_forall_pos hA'pos (by omega : 0 < A.card - 1) (by omega)).ne
    have hnot1 : (0 : ℤ) ∉ insert akm1 B := by
      simp only [Finset.mem_insert, h0_ne_ak, h0_not_B, or_self, not_false_eq_true]
    have hB_sub_A : B ⊆ A := (hBP.trans (tailPrefix_subset A' 1)).trans (Finset.erase_subset 0 A)
    have hak_mem_A : akm1 ∈ A :=
      Finset.erase_subset 0 A (seqInt_mem (A := A') (by omega) (by omega))
    refine ⟨insert 0 (insert akm1 B),
      Finset.insert_subset h0 (Finset.insert_subset hak_mem_A hB_sub_A), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hak_not_B, hBc]; omega
    · rw [Finset.sum_insert hnot1, Finset.sum_insert hak_not_B, zero_add, add_comm]
  have hAsub : A ⊆ ({1, A.card - 2} : Finset ℕ).setRestrictedSumset A := fun a ha ↦
    Finset.mem_setRestrictedSumset.mpr ⟨1, by simp, by rwa [val_subsumSet_one]⟩
  have hdisj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hxR
    obtain ⟨B, hBP, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hy
    have hB_pos : 0 < ∑ b ∈ B, b := Finset.sum_pos
      (fun b hb ↦ hA'pos b (tailPrefix_subset A' 1 (hBP hb))) (Finset.card_pos.mp (by omega))
    have hx_le : x ≤ akm1 := by
      by_cases hx0 : x = 0
      · have hak_pos := seqInt_pos_of_forall_pos hA'pos (by omega : 0 < A.card - 1) (by omega)
        linarith
      · have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hx0, hxA⟩
        obtain ⟨j, hj, rfl⟩ := mem_iff_exists_seqInt.mp hxA'
        rw [Finset.mem_Icc, hA'c] at hj
        exact seqInt_mono (A := A') hj.1 hj.2 (by rw [hA'c])
    linarith
  have hRcard : 2 * A.card - 7 ≤ R.card := by
    have hdir := theoremII_direct (h := A.card - 4) (by rw [hPc]; omega)
    rw [hPc] at hdir
    have hsub2 : A.card - 2 - (A.card - 4) = 2 := by omega
    rw [hsub2] at hdir
    have heq_mul : (A.card - 4) * 2 + 1 = 2 * A.card - 7 := by omega
    rw [heq_mul] at hdir
    rwa [show R.card = (P.val.subsumSet (A.card - 4)).card from
      Finset.card_image_of_injective _ (add_left_injective akm1)]
  calc 3 * A.card - 7 = A.card + (2 * A.card - 7) := by omega
    _ ≤ A.card + R.card := Nat.add_le_add_left hRcard A.card
    _ = (A ∪ R).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (({1, A.card - 2} : Finset ℕ).setRestrictedSumset A).card :=
      Finset.card_le_card (Finset.union_subset hAsub hRsub)

/-- Inverse corollary for `H \hat{} A` when `A` has `|A| ≥ 7` nonnegative integers with `0 ∈ A`,
`H` has `|H| ≥ 2` positive integers with `max(H) ≤ |A| - 2`, and equality holds in the
nonnegative restricted-sumset lower bound. -/
theorem restricted_sumset_inverse_cor {A : Finset ℤ} (hA7 : 7 ≤ A.card)
    (hAnonneg : ∀ a ∈ A, 0 ≤ a) (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ} (hH2 : 2 ≤ H.card)
    (hHpos : ∀ h ∈ H, 0 < h) (hHle : H.max' (Finset.card_pos.mp (by omega)) ≤ A.card - 2)
    (heq : (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card) :
    H = (Finset.Icc 0 (H.card - 1)).image (H.min' (Finset.card_pos.mp (by omega)) + ·) ∧
      A = (Finset.Icc (0 : ℤ) ((A.card : ℤ) - 1)).image
        ((A.erase 0).min'
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)) * ·) := by
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  let A' : Finset ℤ := A.erase 0
  have hA'c : A'.card = A.card - 1 := Finset.card_erase_of_mem h0
  have hA'pos : ∀ a ∈ A', 0 < a := fun a ha ↦ by
    have hm := Finset.mem_erase.mp ha
    have hnn := hAnonneg a hm.2
    omega
  have hA'6 : 6 ≤ A'.card := by omega
  have hHle' : H.max' hH ≤ A'.card - 1 := by omega
  have hlb' := restricted_sumset_thm_lower_bound hA'pos hH (by omega : H.max' hH ≤ A'.card)
  have hstep : (H.setRestrictedSumset A').card + H.min' hH ≤ (H.setRestrictedSumset A).card :=
    restricted_sumset_nonneg_cor_step hAnonneg h0 hH hHpos (by omega)
  have hrel := restrictedNonnegLowerBound_eq_restrictedLowerBound_sub_one hH A.card
  rw [← hA'c] at hrel
  have heq' : (H.setRestrictedSumset A').card = restrictedLowerBound H A'.card := by omega
  have hHne : H ≠ {1, A'.card - 1} := by
    intro hHeq
    have hpair_eq : H = {1, A.card - 2} := by
      rw [hA'c, show A.card - 1 - 1 = A.card - 2 by omega] at hHeq
      exact hHeq
    have hlb_edge := restricted_sumset_nonneg_pair_edge_lb hA7 hAnonneg h0
    rw [← hpair_eq] at hlb_edge
    have hrb_edge : restrictedNonnegLowerBound H A.card = 2 * A.card - 2 := by
      have hHc2 : H.card = 2 := by
        rw [hpair_eq]; exact Finset.card_pair (by omega : 1 ≠ A.card - 2)
      obtain ⟨h1, h2⟩ := seqNat_pair (by omega : 1 < A.card - 2)
      rw [← hpair_eq] at h1 h2
      rw [restrictedNonnegLowerBound_def, hHc2,
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.sum_Icc_succ_top (by decide : 1 ≤ 1)]
      have h0Icc : Finset.Icc 1 0 = ∅ := by decide
      rw [h0Icc, Finset.sum_empty, zero_add, seqNat_zero, h1, h2]
      have hs1 : A.card - (A.card - 2) - 1 = 1 := by omega
      rw [hs1]
      omega
    omega
  obtain ⟨hH_eq, hA'_eq⟩ := restricted_sumset_inverse_thm hA'6 hA'pos hH2 hHpos hHle' hHne heq'
  refine ⟨hH_eq, ?_⟩
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)
  set d : ℤ := A'.min' hA'ne
  change A = (Finset.Icc (0 : ℤ) ((A.card : ℤ) - 1)).image (d * ·)
  have hA_ins : A = insert (0 : ℤ) A' := (Finset.insert_erase h0).symm
  have hA'_eq' : A' = (Finset.Icc (1 : ℤ) ((A.card : ℤ) - 1)).image (d * ·) := by
    have hcast : (A'.card : ℤ) = (A.card : ℤ) - 1 := by omega
    simpa [d, hcast] using hA'_eq
  ext x
  have hxA : x ∈ A ↔ x = 0 ∨ x ∈ A' := by
    conv_lhs => rw [hA_ins]
    exact Finset.mem_insert
  rw [hxA, hA'_eq']
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, by omega⟩, mul_zero d⟩
    · exact ⟨j, ⟨by omega, hj2⟩, rfl⟩
  · rintro ⟨j, ⟨hj0, hj1⟩, rfl⟩
    rcases eq_or_lt_of_le hj0 with rfl | hjpos
    · exact Or.inl (mul_zero d)
    · exact Or.inr ⟨j, ⟨by omega, hj1⟩, rfl⟩

end InverseNonneg

/-! ### Interval `[0, r]` inverse corollaries -/

section InverseInterval

/-- Inverse characterization for `[0, r] \hat{} A` when `|A| ≥ 7`, `0 ∉ A`, and
`2 ≤ r ≤ |A| - 1`. -/
theorem restricted_sumset_interval_inverse_not_mem_zero {A : Finset ℤ} (hA7 : 7 ≤ A.card)
    (hAnonneg : ∀ a ∈ A, 0 ≤ a) (h0 : (0 : ℤ) ∉ A) {r : ℕ} (hr2 : 2 ≤ r)
    (hrle : r ≤ A.card - 1)
    (heq : ((Finset.Icc 0 r).setRestrictedSumset A).card = r * A.card - r * (r - 1) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (d * ·) := by
  let H : Finset ℕ := Finset.Icc 1 r
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ lt_of_le_of_ne (hAnonneg a ha) (fun h ↦ h0 (h ▸ ha))
  have hnot0 : (0 : ℤ) ∉ H.setRestrictedSumset A := by
    intro hmem
    obtain ⟨h, hh, hx⟩ := Finset.mem_setRestrictedSumset.mp hmem
    obtain ⟨B, hBA, hBc, hBsum⟩ := Finset.mem_val_subsumSet_iff.mp hx
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hpos := Finset.sum_pos (fun b hb ↦ hApos b (hBA hb)) (Finset.card_pos.mp (by omega))
    omega
  have hHcard : H.card = r := by dsimp [H]; rw [Nat.card_Icc]; omega
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHle : H.max' hH ≤ A.card - 1 :=
    Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrle
  have hHne : H ≠ {1, A.card - 1} := by
    intro hHeq
    have h2mem : 2 ∈ ({1, A.card - 1} : Finset ℕ) := by
      rw [← hHeq]; exact Finset.mem_Icc.mpr ⟨by omega, hr2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    omega
  have hcardH : (H.setRestrictedSumset A).card = restrictedLowerBound H A.card := by
    have hcard_ins : ((Finset.Icc 0 r).setRestrictedSumset A).card =
        (H.setRestrictedSumset A).card + 1 := by
      rw [setRestrictedSumset_Icc_zero, Finset.card_insert_of_notMem hnot0]
    rw [restrictedLowerBound_Icc_one (by omega : r ≤ A.card)]
    omega
  obtain ⟨_, hAeq⟩ :=
    restricted_sumset_inverse_thm (by omega) hApos (by omega) hHpos hHle hHne hcardH
  exact ⟨A.min' hA, hApos _ (Finset.min'_mem A hA), hAeq⟩

/-- Inverse characterization for `[0, r] \hat{} A` when `|A| ≥ 7`, `0 ∈ A`, and
`2 ≤ r ≤ |A| - 2`. -/
theorem restricted_sumset_interval_inverse_mem_zero {A : Finset ℤ} (hA7 : 7 ≤ A.card)
    (hAnonneg : ∀ a ∈ A, 0 ≤ a) (h0 : (0 : ℤ) ∈ A) {r : ℕ} (hr2 : 2 ≤ r)
    (hrle : r ≤ A.card - 2)
    (heq : ((Finset.Icc 0 r).setRestrictedSumset A).card = r * A.card - r * (r + 1) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (0 : ℤ) ((A.card : ℤ) - 1)).image (d * ·) := by
  let H : Finset ℕ := Finset.Icc 1 r
  have hHcard : H.card = r := by dsimp [H]; rw [Nat.card_Icc]; omega
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHle : H.max' hH ≤ A.card - 2 :=
    Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2.trans hrle
  have h0mem : (0 : ℤ) ∈ H.setRestrictedSumset A := by
    refine Finset.mem_setRestrictedSumset.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    exact Finset.mem_val_subsumSet_iff.mpr
      ⟨{0}, Finset.singleton_subset_iff.mpr h0, by simp, by simp⟩
  have hcardH : (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card := by
    rw [setRestrictedSumset_Icc_zero, Finset.insert_eq_of_mem h0mem] at heq
    rw [restrictedNonnegLowerBound_Icc_one (by omega) (by omega)]
    exact heq
  obtain ⟨_, hAeq⟩ :=
    restricted_sumset_inverse_cor hA7 hAnonneg h0 (by omega) hHpos hHle hcardH
  have hA'ne : (A.erase 0).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)
  have hd_pos : 0 < (A.erase 0).min' hA'ne := by
    have hm := Finset.mem_erase.mp (Finset.min'_mem (A.erase 0) hA'ne)
    have hnn := hAnonneg _ hm.2
    omega
  exact ⟨(A.erase 0).min' hA'ne, hd_pos, hAeq⟩

end InverseInterval

/-! ### Negative and nonpositive reductions and nontrivial witnesses -/

section NegativeAndWitness

/-- Inverse restricted-sumset theorem for negative integer sets `A` via `-A`. -/
theorem restricted_sumset_neg_inverse_thm {A : Finset ℤ} (hA6 : 6 ≤ A.card)
    (hAneg : ∀ a ∈ A, a < 0) {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (hHle : H.max' (Finset.card_pos.mp (by omega)) ≤ A.card - 1)
    (hHne : H ≠ {1, A.card - 1})
    (heq : (H.setRestrictedSumset A).card = restrictedLowerBound H A.card) :
    H = (Finset.Icc 0 (H.card - 1)).image (H.min' (Finset.card_pos.mp (by omega)) + ·) ∧
      A = (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.max' (Finset.card_pos.mp (by omega)) * ·) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let B : Finset ℤ := A.image (-·)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A neg_injective
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact neg_pos.mpr (hAneg a ha)
  have heq' : (H.setRestrictedSumset B).card = restrictedLowerBound H B.card := by
    rw [card_setRestrictedSumset_neg, hBcard, heq]
  have hBne : H ≠ {1, B.card - 1} := by rwa [hBcard]
  obtain ⟨hH_eq, hB_eq⟩ := restricted_sumset_inverse_thm (by omega) hBpos hH2 hHpos
    (by omega) hBne heq'
  rw [min'_neg_finset hA, hBcard] at hB_eq
  refine ⟨hH_eq, ?_⟩
  simpa using neg_image_eq_of_eq_image_Icc hB_eq

/-- Inverse restricted-sumset corollary for nonpositive integer sets `A` with `0 ∈ A` via `-A`. -/
theorem restricted_sumset_nonpos_inverse_cor {A : Finset ℤ} (hA7 : 7 ≤ A.card)
    (hAnonpos : ∀ a ∈ A, a ≤ 0) (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ} (hH2 : 2 ≤ H.card)
    (hHpos : ∀ h ∈ H, 0 < h) (hHle : H.max' (Finset.card_pos.mp (by omega)) ≤ A.card - 2)
    (heq : (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card) :
    H = (Finset.Icc 0 (H.card - 1)).image (H.min' (Finset.card_pos.mp (by omega)) + ·) ∧
      A = (Finset.Icc (0 : ℤ) ((A.card : ℤ) - 1)).image
        ((A.erase 0).max'
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)) * ·) := by
  let B : Finset ℤ := A.image (-·)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A neg_injective
  have hBnn : ∀ b ∈ B, 0 ≤ b := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact neg_nonneg.mpr (hAnonpos a ha)
  have h0B : (0 : ℤ) ∈ B := Finset.mem_image.mpr ⟨0, h0, neg_zero⟩
  have heq' : (H.setRestrictedSumset B).card = restrictedNonnegLowerBound H B.card := by
    rw [card_setRestrictedSumset_neg, hBcard, heq]
  obtain ⟨hH_eq, hB_eq⟩ := restricted_sumset_inverse_cor (by omega) hBnn h0B hH2 hHpos
    (by omega) heq'
  have hBerase : B.erase 0 = (A.erase 0).image (-·) := by
    ext x
    simp only [B, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hx0, a, ha, rfl⟩
      exact ⟨a, ⟨fun ha0 ↦ hx0 (by simp [ha0]), ha⟩, rfl⟩
    · rintro ⟨a, ⟨ha0, ha⟩, rfl⟩
      exact ⟨neg_ne_zero.mpr ha0, a, ha, rfl⟩
  have hA'ne : (A.erase 0).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)
  have hmin_eq : ∀ {S T : Finset ℤ} (hST : S = T) (hS : S.Nonempty) (hT : T.Nonempty),
      S.min' hS = T.min' hT := by
    intro S T hST _ _; subst hST; rfl
  have hmin_B : (B.erase 0).min'
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0B]; omega)) =
      - (A.erase 0).max' hA'ne := by
    rw [← min'_neg_finset hA'ne]
    exact hmin_eq hBerase _ _
  rw [hmin_B, hBcard] at hB_eq
  refine ⟨hH_eq, ?_⟩
  simpa using neg_image_eq_of_eq_image_Icc hB_eq

private lemma sum_ge_one_of_two_le_card_nonneg {S : Finset ℤ} (hS2 : 2 ≤ S.card)
    (hSnn : ∀ x ∈ S, (0 : ℤ) ≤ x) : (1 : ℤ) ≤ ∑ x ∈ S, x := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hE_ne : (S.erase m).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm_mem]; omega)
  let y : ℤ := (S.erase m).min' hE_ne
  have hy_mem : y ∈ S.erase m := Finset.min'_mem (S.erase m) hE_ne
  have hm_lt_y : m < y := lt_of_le_of_ne
    (Finset.min'_le S y (Finset.erase_subset m S hy_mem)) (Finset.ne_of_mem_erase hy_mem).symm
  have hrest : 0 ≤ ∑ z ∈ (S.erase m).erase y, z :=
    Finset.sum_nonneg fun z hz ↦ hSnn z (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz))
  linarith [hSnn m hm_mem, Finset.add_sum_erase S (fun x ↦ x) hm_mem,
    Finset.add_sum_erase (S.erase m) (fun x ↦ x) hy_mem]

private lemma sum_ge_three_of_two_le_card_pos {S : Finset ℤ} (hS2 : 2 ≤ S.card)
    (hSpos : ∀ x ∈ S, (1 : ℤ) ≤ x) : (3 : ℤ) ≤ ∑ x ∈ S, x := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hE_ne : (S.erase m).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm_mem]; omega)
  let y : ℤ := (S.erase m).min' hE_ne
  have hy_mem : y ∈ S.erase m := Finset.min'_mem (S.erase m) hE_ne
  have hm_lt_y : m < y := lt_of_le_of_ne
    (Finset.min'_le S y (Finset.erase_subset m S hy_mem)) (Finset.ne_of_mem_erase hy_mem).symm
  have hrest : 0 ≤ ∑ z ∈ (S.erase m).erase y, z := Finset.sum_nonneg fun z hz ↦ by
    have hzS : z ∈ S := Finset.erase_subset m S (Finset.erase_subset y (S.erase m) hz)
    linarith [hSpos z hzS]
  linarith [hSpos m hm_mem, Finset.add_sum_erase S (fun x ↦ x) hm_mem,
    Finset.add_sum_erase (S.erase m) (fun x ↦ x) hy_mem]

private lemma sum_ge_three_of_three_le_card_nonneg {S : Finset ℤ} (hS3 : 3 ≤ S.card)
    (hSnn : ∀ x ∈ S, (0 : ℤ) ≤ x) : (3 : ℤ) ≤ ∑ x ∈ S, x := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hE1_pos : ∀ y ∈ S.erase m, (1 : ℤ) ≤ y := fun y hy ↦ by
    have hm_lt : m < y := lt_of_le_of_ne
      (Finset.min'_le S y (Finset.erase_subset m S hy)) (Finset.ne_of_mem_erase hy).symm
    linarith [hSnn m hm_mem]
  have hE1_card : 2 ≤ (S.erase m).card := by rw [Finset.card_erase_of_mem hm_mem]; omega
  linarith [hSnn m hm_mem, sum_ge_three_of_two_le_card_pos hE1_card hE1_pos,
    Finset.add_sum_erase S (fun x ↦ x) hm_mem]

private lemma seqNat_triple {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    seqNat ({a, b, c} : Finset ℕ) 1 = a ∧ seqNat ({a, b, c} : Finset ℕ) 2 = b ∧
      seqNat ({a, b, c} : Finset ℕ) 3 = c := by
  let H : Finset ℕ := {a, b, c}
  have hne : H.Nonempty := ⟨a, by simp [H]⟩
  have hcard : H.card = 3 := by
    dsimp [H]; rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hbc.ne]
  have hmin : H.min' hne = a := le_antisymm
    (Finset.min'_le _ _ (by simp [H]))
    (Finset.le_min' _ _ _ fun x hx ↦ by simp [H] at hx; omega)
  have hmax : H.max' hne = c := le_antisymm
    (Finset.max'_le _ _ _ fun x hx ↦ by simp [H] at hx; omega)
    (Finset.le_max' _ _ (by simp [H]))
  have h1 : seqNat H 1 = a := by rw [seqNat_one_eq_min' hne, hmin]
  have h3 : seqNat H 3 = c := by rw [← hcard, seqNat_card_eq_max' hne, hmax]
  have hmem2 : seqNat H 2 ∈ H := seqNat_mem (H := H) (by decide) (by omega)
  have hlt12 : a < seqNat H 2 := by
    rw [← h1]
    exact seqNat_strictMono (H := H) (i := 1) (j := 2) (by decide) (by decide) (by omega)
  have hlt23 : seqNat H 2 < c := by
    rw [← h3]
    exact seqNat_strictMono (H := H) (i := 2) (j := 3) (by decide) (by decide) (by omega)
  have h2 : seqNat H 2 = b := by
    rcases (by simpa [H] using hmem2 : seqNat H 2 = a ∨ seqNat H 2 = b ∨ seqNat H 2 = c) with
      heq | heq | heq <;> omega
  exact ⟨h1, h2, h3⟩

/-- Nontrivial extremal witness `A = {3, 6, 9, 12, 15, 18}`, `H = {2, 3, 4}` for
`restricted_sumset_inverse_thm` with `1 < min(A)` and `1 < min(H)`. -/
theorem exists_restricted_sumset_inverse_nontrivial_witness :
    ∃ (A : Finset ℤ) (H : Finset ℕ) (hA : A.Nonempty) (hH : H.Nonempty),
      6 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ 2 ≤ H.card ∧ (∀ h ∈ H, 0 < h) ∧
        H.max' hH ≤ A.card - 1 ∧ H ≠ {1, A.card - 1} ∧
        1 < A.min' hA ∧ 1 < H.min' hH ∧
        (H.setRestrictedSumset A).card = restrictedLowerBound H A.card := by
  let A : Finset ℤ := {3, 6, 9, 12, 15, 18}
  let H : Finset ℕ := {2, 3, 4}
  have hA : A.Nonempty := ⟨3, by simp [A]⟩
  have hH : H.Nonempty := ⟨2, by simp [H]⟩
  have hAc : A.card = 6 := by decide
  have hHc : H.card = 3 := by decide
  have hApos : ∀ a ∈ A, 0 < a := by decide
  have hHpos : ∀ h ∈ H, 0 < h := by decide
  have hHmax : H.max' hH = 4 := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ by simp [H] at hh; omega)
    (Finset.le_max' _ _ (by simp [H]))
  have hHmin : H.min' hH = 2 := le_antisymm
    (Finset.min'_le _ _ (by simp [H]))
    (Finset.le_min' _ _ _ fun h hh ↦ by simp [H] at hh; omega)
  have hAmin : A.min' hA = 3 := le_antisymm
    (Finset.min'_le _ _ (by simp [A]))
    (Finset.le_min' _ _ _ fun a ha ↦ by simp [A] at ha; omega)
  have hA_img : A = (Finset.Icc (1 : ℤ) 6).image ((3 : ℤ) * ·) := by decide
  have hsub_16 : H.setRestrictedSumset (Finset.Icc (1 : ℤ) 6) ⊆ Finset.Icc (3 : ℤ) 18 := by
    intro x hx
    obtain ⟨h, hh, hx'⟩ := Finset.mem_setRestrictedSumset.mp hx
    obtain ⟨B, hBsub, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hx'
    have hh_bnd : 2 ≤ h ∧ h ≤ 4 := by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh; omega
    have hBpos : ∀ b ∈ B, (1 : ℤ) ≤ b := fun b hb ↦ (Finset.mem_Icc.mp (hBsub hb)).1
    have hCpos : ∀ c ∈ Finset.Icc (1 : ℤ) 6 \ B, (1 : ℤ) ≤ c := fun c hc ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset hc)).1
    have hCcard : 2 ≤ (Finset.Icc (1 : ℤ) 6 \ B).card := by
      rw [Finset.card_sdiff_of_subset hBsub]
      have hIcc_c : (Finset.Icc (1 : ℤ) 6).card = 6 := by decide
      omega
    have hsum_Icc : ∑ y ∈ Finset.Icc (1 : ℤ) 6, y = 21 := by decide
    have hsplit : ∑ c ∈ Finset.Icc (1 : ℤ) 6 \ B, c + ∑ b ∈ B, b = 21 := by
      rw [Finset.sum_sdiff hBsub, hsum_Icc]
    have hlo := sum_ge_three_of_two_le_card_pos (by omega : 2 ≤ B.card) hBpos
    have hC_lo := sum_ge_three_of_two_le_card_pos hCcard hCpos
    exact Finset.mem_Icc.mpr ⟨hlo, by linarith⟩
  have hcard_hi : (H.setRestrictedSumset A).card ≤ 16 := by
    rw [hA_img, setRestrictedSumset_dilate (by decide : (3 : ℤ) ≠ 0),
      Finset.card_image_of_injective _ (mul_right_injective₀ (by decide : (3 : ℤ) ≠ 0))]
    calc (H.setRestrictedSumset (Finset.Icc (1 : ℤ) 6)).card
        ≤ (Finset.Icc (3 : ℤ) 18).card := Finset.card_le_card hsub_16
      _ = 16 := by decide
  have hlb_eq : restrictedLowerBound H A.card = 16 := by
    obtain ⟨h1, h2, h3⟩ := seqNat_triple (by decide : 2 < 3) (by decide : 3 < 4)
    rw [restrictedLowerBound_def, hHc, hAc,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 1)]
    have h0 : Finset.Icc 1 0 = ∅ := by decide
    rw [h0, Finset.sum_empty, zero_add]
    change ((seqNat ({2, 3, 4} : Finset ℕ) 1 - seqNat ({2, 3, 4} : Finset ℕ) 0) *
        (6 - seqNat ({2, 3, 4} : Finset ℕ) 1) +
      (seqNat ({2, 3, 4} : Finset ℕ) 2 - seqNat ({2, 3, 4} : Finset ℕ) 1) *
        (6 - seqNat ({2, 3, 4} : Finset ℕ) 2) +
      (seqNat ({2, 3, 4} : Finset ℕ) 3 - seqNat ({2, 3, 4} : Finset ℕ) 2) *
        (6 - seqNat ({2, 3, 4} : Finset ℕ) 3)) + 3 = 16
    rw [seqNat_zero, h1, h2, h3]
  have hcard_lo := restricted_sumset_thm_lower_bound hApos hH (by omega : H.max' hH ≤ A.card)
  have hHne : H ≠ {1, A.card - 1} := by
    intro h
    have h2 : 2 ∈ ({1, A.card - 1} : Finset ℕ) := by rw [← h]; simp [H]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    omega
  refine ⟨A, H, hA, hH, by omega, hApos, by omega, hHpos, by omega, hHne, by omega, by omega, ?_⟩
  omega

/-- Nontrivial extremal witness `A = {0, 3, 6, 9, 12, 15, 18}`, `H = {2, 3, 4}` for
`restricted_sumset_inverse_cor` with `1 < min(A \ {0})` and `1 < min(H)`. -/
theorem exists_restricted_sumset_inverse_cor_nontrivial_witness :
    ∃ (A : Finset ℤ) (H : Finset ℕ) (hH : H.Nonempty) (hA' : (A.erase 0).Nonempty),
      7 ≤ A.card ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧ 2 ≤ H.card ∧ (∀ h ∈ H, 0 < h) ∧
        H.max' hH ≤ A.card - 2 ∧ 1 < (A.erase 0).min' hA' ∧ 1 < H.min' hH ∧
        (H.setRestrictedSumset A).card = restrictedNonnegLowerBound H A.card := by
  let A : Finset ℤ := {0, 3, 6, 9, 12, 15, 18}
  let H : Finset ℕ := {2, 3, 4}
  have hH : H.Nonempty := ⟨2, by simp [H]⟩
  have h0 : (0 : ℤ) ∈ A := by simp [A]
  have hAc : A.card = 7 := by decide
  have hHc : H.card = 3 := by decide
  have hAnonneg : ∀ a ∈ A, 0 ≤ a := by decide
  have hHpos : ∀ h ∈ H, 0 < h := by decide
  have hHmax : H.max' hH = 4 := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ by simp [H] at hh; omega)
    (Finset.le_max' _ _ (by simp [H]))
  have hHmin : H.min' hH = 2 := le_antisymm
    (Finset.min'_le _ _ (by simp [H]))
    (Finset.le_min' _ _ _ fun h hh ↦ by simp [H] at hh; omega)
  have hA7_wit : 7 ≤ A.card := by omega
  have hA'ne : (A.erase 0).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)
  have hA'min : (A.erase 0).min' hA'ne = 3 := by
    apply le_antisymm (Finset.min'_le _ _ (by decide))
    refine Finset.le_min' _ _ _ fun a ha ↦ ?_
    have : A.erase 0 = ({3, 6, 9, 12, 15, 18} : Finset ℤ) := by decide
    rw [this] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have hA_img : A = (Finset.Icc (0 : ℤ) 6).image ((3 : ℤ) * ·) := by decide
  have hsub_06 : H.setRestrictedSumset (Finset.Icc (0 : ℤ) 6) ⊆ Finset.Icc (1 : ℤ) 18 := by
    intro x hx
    obtain ⟨h, hh, hx'⟩ := Finset.mem_setRestrictedSumset.mp hx
    obtain ⟨B, hBsub, hBc, rfl⟩ := Finset.mem_val_subsumSet_iff.mp hx'
    have hh_bnd : 2 ≤ h ∧ h ≤ 4 := by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh; omega
    have hBnn : ∀ b ∈ B, (0 : ℤ) ≤ b := fun b hb ↦ (Finset.mem_Icc.mp (hBsub hb)).1
    have hCnn : ∀ c ∈ Finset.Icc (0 : ℤ) 6 \ B, (0 : ℤ) ≤ c := fun c hc ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset hc)).1
    have hCcard : 3 ≤ (Finset.Icc (0 : ℤ) 6 \ B).card := by
      rw [Finset.card_sdiff_of_subset hBsub]
      have hIcc_c : (Finset.Icc (0 : ℤ) 6).card = 7 := by decide
      omega
    have hsum_Icc : ∑ y ∈ Finset.Icc (0 : ℤ) 6, y = 21 := by decide
    have hsplit : ∑ c ∈ Finset.Icc (0 : ℤ) 6 \ B, c + ∑ b ∈ B, b = 21 := by
      rw [Finset.sum_sdiff hBsub, hsum_Icc]
    have hB_lo := sum_ge_one_of_two_le_card_nonneg (by omega : 2 ≤ B.card) hBnn
    have hC_lo := sum_ge_three_of_three_le_card_nonneg hCcard hCnn
    exact Finset.mem_Icc.mpr ⟨hB_lo, by linarith⟩
  have hcard_hi : (H.setRestrictedSumset A).card ≤ 18 := by
    rw [hA_img, setRestrictedSumset_dilate (by decide : (3 : ℤ) ≠ 0),
      Finset.card_image_of_injective _ (mul_right_injective₀ (by decide : (3 : ℤ) ≠ 0))]
    calc (H.setRestrictedSumset (Finset.Icc (0 : ℤ) 6)).card
        ≤ (Finset.Icc (1 : ℤ) 18).card := Finset.card_le_card hsub_06
      _ = 18 := by decide
  have hlb_eq : restrictedNonnegLowerBound H A.card = 18 := by
    obtain ⟨h1, h2, h3⟩ := seqNat_triple (by decide : 2 < 3) (by decide : 3 < 4)
    rw [restrictedNonnegLowerBound_def, hHc, hAc,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 1)]
    have h0Icc : Finset.Icc 1 0 = ∅ := by decide
    rw [h0Icc, Finset.sum_empty, zero_add]
    change ((seqNat ({2, 3, 4} : Finset ℕ) 1 - seqNat ({2, 3, 4} : Finset ℕ) 0) *
        (7 - seqNat ({2, 3, 4} : Finset ℕ) 1 - 1) +
      (seqNat ({2, 3, 4} : Finset ℕ) 2 - seqNat ({2, 3, 4} : Finset ℕ) 1) *
        (7 - seqNat ({2, 3, 4} : Finset ℕ) 2 - 1) +
      (seqNat ({2, 3, 4} : Finset ℕ) 3 - seqNat ({2, 3, 4} : Finset ℕ) 2) *
        (7 - seqNat ({2, 3, 4} : Finset ℕ) 3 - 1)) +
      seqNat ({2, 3, 4} : Finset ℕ) 1 + 3 = 18
    rw [seqNat_zero, h1, h2, h3]
  have hcard_lo := restricted_sumset_nonneg_cor hAnonneg h0 hH hHpos (by omega)
  refine ⟨A, H, hH, hA'ne, hA7_wit, hAnonneg, h0, by omega, hHpos, by omega,
    by rw [hA'min]; decide, by omega, by omega⟩

end NegativeAndWitness

end Papers.arxiv_2106_04091
